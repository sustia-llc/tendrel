//! A Gaussian vector on exact rationals: the type `Gaussian` holds a mean and a covariance, `Gaussian::read` conditions it on the value of one coordinate and returns a `Reading`, and `Gaussian::variance_after` gives the variance of one coordinate after a reading of another one.

use num_traits::{Signed, Zero};
use tendrel_core::Exact;
use thiserror::Error;

/// The reason for which `Gaussian::new` or `Gaussian::with_mean` builds no Gaussian, `Gaussian::read` reads no value, or `Gaussian::variance_after` gives no variance.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum GaussianError {
    /// The table `table`, which is `mean` or `covariance`, holds `found` entries, and its size is `expected`.
    #[error("the {table} holds {found} entries, and its size is {expected}")]
    Length {
        table: &'static str,
        expected: usize,
        found: usize,
    },
    /// The square of the length of the mean overflows `usize`.
    #[error("the size of the covariance overflows usize")]
    SizeOverflow,
    /// The entry of the covariance at (`row`, `column`) is not the entry at (`column`, `row`).
    #[error("the covariance is not symmetric at row {row} and column {column}")]
    NotSymmetric { row: usize, column: usize },
    /// The covariance is not positive semidefinite. After a reading of each coordinate below `index` whose variance is then positive, the variance of the coordinate `index` is negative, or it is 0 and its covariance with another coordinate is not 0.
    #[error("the covariance is not positive semidefinite, found at the coordinate {index}")]
    NotPositiveSemidefinite { index: usize },
    /// The coordinate `index` is not below `len`, the count of the coordinates.
    #[error("the coordinate {index} is not below {len}")]
    Index { index: usize, len: usize },
    /// The variance of the coordinate `index` is 0.
    #[error("the variance of the coordinate {index} is 0")]
    ZeroVariance { index: usize },
}

/// The two rational parts of the log-density of one reading. With the residual `r` and the variance `v`, which is positive, the log-density at the value read is `-(r * r / v + ln v + ln(2 * pi)) / 2`. A `Reading` holds `r` and `v`, and no logarithm.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reading {
    /// The value read minus the mean of the coordinate before the reading.
    pub residual: Exact,
    /// The variance of the coordinate before the reading.
    pub variance: Exact,
}

/// A Gaussian vector with a mean of `n` entries and a symmetric positive semidefinite covariance of `n * n` entries in row-major order: entry `i * n + j` is the covariance of the coordinates `i` and `j`. The input space of each method is the values of `Exact` whose denominator is not 0, and no method checks a denominator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Gaussian {
    mean: Vec<Exact>,
    covariance: Vec<Exact>,
}

impl Gaussian {
    /// The Gaussian with this mean and this covariance, or the first failure in the order: `SizeOverflow`; `Length` of `covariance` against the square of the length of `mean`; `NotSymmetric` with the first pair `row < column`, in row-major order, whose two entries differ; `NotPositiveSemidefinite` with the least `index` at which the check of the coordinates in ascending order fails. An empty mean with an empty covariance is accepted, and so is a singular covariance.
    pub fn new(mean: Vec<Exact>, covariance: Vec<Exact>) -> Result<Self, GaussianError> {
        let len = mean.len();
        let size = len.checked_mul(len).ok_or(GaussianError::SizeOverflow)?;
        check_length("covariance", size, covariance.len())?;
        check_symmetric(&covariance, len)?;
        check_positive_semidefinite(&covariance, len)?;
        Ok(Self { mean, covariance })
    }

    /// The Gaussian with the mean `mean` and the covariance of `self`, or `Length` of `mean` when its length is not the count of the coordinates of `self`.
    pub fn with_mean(&self, mean: Vec<Exact>) -> Result<Self, GaussianError> {
        check_length("mean", self.mean.len(), mean.len())?;
        Ok(Self {
            mean,
            covariance: self.covariance.clone(),
        })
    }

    /// The mean: one entry for each coordinate.
    pub fn mean(&self) -> &[Exact] {
        &self.mean
    }

    /// The covariance in row-major order: with `n` coordinates, entry `i * n + j` is the covariance of the coordinates `i` and `j`.
    pub fn covariance(&self) -> &[Exact] {
        &self.covariance
    }

    /// Replaces the mean and the covariance by those of the vector given that its coordinate `index` is `value`, and returns the residual and the variance of the coordinate before the reading. With the mean `m`, the covariance `S` and `s = index`, entry `i` of the new mean is `m[i] + S[i, s] / S[s, s] * (value - m[s])`, and entry `(i, j)` of the new covariance is `S[i, j] - S[i, s] / S[s, s] * S[s, j]`. It returns `Index` when `index` is not a coordinate, then `ZeroVariance` when the variance of the coordinate is 0, for each `value`. On an error `self` is unchanged.
    pub fn read(&mut self, index: usize, value: &Exact) -> Result<Reading, GaussianError> {
        let len = self.mean.len();
        let variance = self.positive_variance(index)?.clone();
        let residual = value - &self.mean[index];
        let gain = gain(&self.covariance, len, index, &variance);
        for (entry, gain) in self.mean.iter_mut().zip(&gain) {
            *entry += gain * &residual;
        }
        condition(&mut self.covariance, len, index, &gain);
        Ok(Reading { residual, variance })
    }

    /// The variance of the coordinate `target` after a reading of the coordinate `index`, which is the same for each value read, and 0 when `target` is `index`. It returns `Index` when `index` is not a coordinate, then `Index` when `target` is not a coordinate, then `ZeroVariance` when the variance of the coordinate `index` is 0.
    pub fn variance_after(&self, index: usize, target: usize) -> Result<Exact, GaussianError> {
        let len = self.mean.len();
        self.check_index(index)?;
        self.check_index(target)?;
        let variance = self.positive_variance(index)?;
        let gain = &self.covariance[target * len + index] / variance;
        Ok(&self.covariance[target * len + target] - gain * &self.covariance[index * len + target])
    }

    /// `Index` when `index` is not a coordinate.
    fn check_index(&self, index: usize) -> Result<(), GaussianError> {
        let len = self.mean.len();
        if index < len {
            Ok(())
        } else {
            Err(GaussianError::Index { index, len })
        }
    }

    /// The variance of the coordinate `index`; `Index` when `index` is not a coordinate, then `ZeroVariance` when the variance is 0.
    fn positive_variance(&self, index: usize) -> Result<&Exact, GaussianError> {
        self.check_index(index)?;
        let variance = &self.covariance[index * self.mean.len() + index];
        if variance.is_zero() {
            Err(GaussianError::ZeroVariance { index })
        } else {
            Ok(variance)
        }
    }
}

/// `Length` of the table `table` when `found` is not `expected`.
fn check_length(table: &'static str, expected: usize, found: usize) -> Result<(), GaussianError> {
    if found == expected {
        Ok(())
    } else {
        Err(GaussianError::Length {
            table,
            expected,
            found,
        })
    }
}

/// `NotSymmetric` with the first pair `row < column`, in row-major order, at which the `len` by `len` matrix `covariance` is not symmetric.
fn check_symmetric(covariance: &[Exact], len: usize) -> Result<(), GaussianError> {
    for row in 0..len {
        for column in row + 1..len {
            if covariance[row * len + column] != covariance[column * len + row] {
                return Err(GaussianError::NotSymmetric { row, column });
            }
        }
    }
    Ok(())
}

/// `NotPositiveSemidefinite` when the symmetric `len` by `len` matrix `covariance` is not positive semidefinite. The coordinates are taken in ascending order on a copy: a negative variance is an error, and so is a variance of 0 with a nonzero entry in its column; a coordinate with a zero column is skipped; at a positive variance the copy is conditioned on the coordinate.
fn check_positive_semidefinite(covariance: &[Exact], len: usize) -> Result<(), GaussianError> {
    let mut rest = covariance.to_vec();
    for index in 0..len {
        let variance = rest[index * len + index].clone();
        if variance.is_positive() {
            let gain = gain(&rest, len, index, &variance);
            condition(&mut rest, len, index, &gain);
        } else if variance.is_negative() || (0..len).any(|i| !rest[i * len + index].is_zero()) {
            return Err(GaussianError::NotPositiveSemidefinite { index });
        }
    }
    Ok(())
}

/// The column `index` of the `len` by `len` matrix `covariance` divided by `variance`, which is not 0.
fn gain(covariance: &[Exact], len: usize, index: usize, variance: &Exact) -> Vec<Exact> {
    (0..len)
        .map(|i| &covariance[i * len + index] / variance)
        .collect()
}

/// Subtracts from each entry `(i, j)` of the `len` by `len` matrix `covariance` the product of `gain[i]` and the entry `(index, j)` that the matrix holds before the call.
fn condition(covariance: &mut [Exact], len: usize, index: usize, gain: &[Exact]) {
    let row = covariance[index * len..(index + 1) * len].to_vec();
    for (i, gain) in gain.iter().enumerate() {
        for (j, entry) in row.iter().enumerate() {
            covariance[i * len + j] -= gain * entry;
        }
    }
}
