//! The fit of the hour means, of the six distance models and of the pooled covariance, on `f64`.

use std::num::NonZeroUsize;

use crate::number::dot;
use crate::{Row, SensorsError, parallel};

/// The lengths in metres of the distance models, in their order.
pub const LENGTHS: [f64; 6] = [2.0, 4.0, 8.0, 16.0, 32.0, 64.0];
/// The exponents of 2 that give the ratios of the noise variance to the field variance.
const RATIO_EXPONENTS: std::ops::RangeInclusive<i32> = -10..=4;
/// The variance in °C² added on the diagonal of the pooled covariance.
const POOLED_NOISE: f64 = 0.01;

/// The mean of each sensor at each hour of the day over some rows.
#[derive(Debug, Clone, PartialEq)]
pub struct HourMeans {
    means: Vec<Option<Vec<f64>>>,
}

impl HourMeans {
    /// The means over `rows`, whose value tables all have the size `len`. It returns `Hour` for a row whose hour is not below 24, and `Size` for a table of another size.
    pub fn new<'a>(
        rows: impl IntoIterator<Item = &'a Row>,
        len: usize,
    ) -> Result<Self, SensorsError> {
        let mut sums = vec![(vec![0.0; len], 0usize); 24];
        for row in rows {
            let (sum, count) = sums
                .get_mut(row.hour)
                .ok_or(SensorsError::Hour { hour: row.hour })?;
            check_size("the values of a row", len, row.values.len())?;
            *count += 1;
            for (entry, value) in sum.iter_mut().zip(&row.values) {
                *entry += value;
            }
        }
        let means = sums
            .into_iter()
            .map(|(sum, count)| {
                (count > 0).then(|| sum.iter().map(|entry| entry / count as f64).collect())
            })
            .collect();
        Ok(Self { means })
    }

    /// The means at `hour`, or `HourWithoutRow` when no row has this hour.
    pub fn at(&self, hour: usize) -> Result<&[f64], SensorsError> {
        self.get(hour).ok_or(SensorsError::HourWithoutRow { hour })
    }

    /// The means at `hour`, or `None` when no row has this hour.
    pub fn get(&self, hour: usize) -> Option<&[f64]> {
        self.means.get(hour)?.as_deref()
    }

    /// `HourWithoutRow` with the first hour of the day that no row has.
    pub fn check_complete(&self) -> Result<(), SensorsError> {
        (0..24).try_for_each(|hour| self.at(hour).map(|_| ()))
    }

    /// The values of each row less the means at its hour, or `HourWithoutRow`.
    pub fn residuals<'a>(
        &self,
        rows: impl IntoIterator<Item = &'a Row>,
    ) -> Result<Vec<Vec<f64>>, SensorsError> {
        rows.into_iter()
            .map(|row| {
                let means = self.at(row.hour)?;
                Ok(row.values.iter().zip(means).map(|(x, m)| x - m).collect())
            })
            .collect()
    }
}

/// A covariance that falls with the distance: a field with the variance `field` and the correlation `exp(-d / length)` at the distance `d`, plus an independent noise with the variance `ratio` times `field` at each sensor.
#[derive(Debug, Clone, PartialEq)]
pub struct DistanceModel {
    /// The length in metres.
    pub length: f64,
    /// The variance of the field in °C².
    pub field: f64,
    /// The noise variance divided by `field`.
    pub ratio: f64,
    /// The covariance of the readings, noise included, in row-major order.
    pub covariance: Vec<f64>,
}

impl DistanceModel {
    /// The noise variance in °C².
    pub fn noise(&self) -> f64 {
        self.field * self.ratio
    }
}

/// The model of each length of `LENGTHS` for sensors at `positions`, fitted on `residuals`, on at most `threads` threads. The ratio is the power of 2 from 2^-10 to 2^4 with the greatest Gaussian likelihood of the residuals with mean 0, and the least one among equal likelihoods. The field variance is the one of greatest likelihood for that ratio.
pub fn distance_models(
    residuals: &[Vec<f64>],
    positions: &[(f64, f64)],
    threads: NonZeroUsize,
) -> Result<Vec<DistanceModel>, SensorsError> {
    for row in residuals {
        check_size("a residual", positions.len(), row.len())?;
    }
    parallel::map(threads, &LENGTHS, |&length| {
        distance_model(residuals, positions, length)
    })
}

/// The fitted model of `length`.
fn distance_model(
    residuals: &[Vec<f64>],
    positions: &[(f64, f64)],
    length: f64,
) -> Result<DistanceModel, SensorsError> {
    let n = positions.len();
    let mut best: Option<(f64, DistanceModel)> = None;
    for exponent in RATIO_EXPONENTS {
        let ratio = 2.0f64.powi(exponent);
        let mut matrix = Vec::with_capacity(n * n);
        for (i, a) in positions.iter().enumerate() {
            for (j, b) in positions.iter().enumerate() {
                let distance = (a.0 - b.0).hypot(a.1 - b.1);
                let noise = if i == j { ratio } else { 0.0 };
                matrix.push((-distance / length).exp() + noise);
            }
        }
        let (quadratic, log_det) = quadratic(&matrix, residuals, n)
            .map_err(|index| SensorsError::NotPositiveDefinite { length, index })?;
        let field = quadratic / n as f64;
        let loss = n as f64 * field.ln() + log_det;
        if best.as_ref().is_none_or(|(least, _)| loss < *least) {
            for entry in &mut matrix {
                *entry *= field;
            }
            best = Some((
                loss,
                DistanceModel {
                    length,
                    field,
                    ratio,
                    covariance: matrix,
                },
            ));
        }
    }
    let (_, model) = best.expect("invariant: the range of the ratios is not empty");
    Ok(model)
}

/// The mean over `rows` of the square form of the inverse of the `n` by `n` matrix `matrix`, and the logarithm of the determinant of `matrix`. The error is the first index at which the matrix is not positive definite.
fn quadratic(matrix: &[f64], rows: &[Vec<f64>], n: usize) -> Result<(f64, f64), usize> {
    let mut lower = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..=i {
            let rest = matrix[i * n + j] - dot(&lower[i * n..i * n + j], &lower[j * n..j * n + j]);
            if i != j {
                lower[i * n + j] = rest / lower[j * n + j];
            } else if rest > 0.0 {
                lower[i * n + i] = rest.sqrt();
            } else {
                return Err(i);
            }
        }
    }
    let mut total = 0.0;
    let mut z = vec![0.0; n];
    for row in rows {
        for i in 0..n {
            z[i] = (row[i] - dot(&lower[i * n..i * n + i], &z[..i])) / lower[i * n + i];
        }
        total += dot(&z, &z) / rows.len() as f64;
    }
    let log_det = (0..n).map(|i| 2.0 * lower[i * n + i].ln()).sum();
    Ok((total, log_det))
}

/// The covariance of `residuals`, whose entries all have the size `len`, in row-major order: the sum of the products of two entries over the residuals, divided by the count of the residuals, with 0.01 °C² added on the diagonal.
pub fn pooled_covariance(residuals: &[Vec<f64>], len: usize) -> Result<Vec<f64>, SensorsError> {
    let mut covariance = vec![0.0; len * len];
    for row in residuals {
        check_size("a residual", len, row.len())?;
        for (i, a) in row.iter().enumerate() {
            for (j, b) in row.iter().enumerate() {
                covariance[i * len + j] += a * b;
            }
        }
    }
    for entry in &mut covariance {
        *entry /= residuals.len() as f64;
    }
    for i in 0..len {
        covariance[i * len + i] += POOLED_NOISE;
    }
    Ok(covariance)
}

/// `Size` of `table` when `found` is not `expected`.
pub(crate) fn check_size(
    table: &'static str,
    expected: usize,
    found: usize,
) -> Result<(), SensorsError> {
    if expected == found {
        Ok(())
    } else {
        Err(SensorsError::Size {
            table,
            expected,
            found,
        })
    }
}
