//! `Gaussian` on values of `Exact` that are not reduced or that have a negative denominator: the results are those of the reduced values.

mod common;

use tendrel_core::Exact;
use tendrel_gaussian::{Gaussian, GaussianError};

use common::{ints, q};

/// The fraction `numer / denom` as it is written, with no reduction.
fn raw(numer: i64, denom: i64) -> Exact {
    Exact::new_raw(numer.into(), denom.into())
}

#[test]
fn raw_fractions_give_the_results_of_the_reduced_ones() -> anyhow::Result<()> {
    // The mean (5, 7) and the covariance (2, 1; 1, 2).
    let mean = vec![raw(-10, -2), raw(21, 3)];
    let covariance = vec![raw(-4, -2), raw(3, 3), raw(-1, -1), raw(6, 3)];
    let mut gaussian = Gaussian::new(mean, covariance)?;
    assert_eq!(
        gaussian.variance_after(0, 1)?,
        q(3, 2),
        "the variance of the coordinate 1 after a reading of 0"
    );
    let reading = gaussian.read(0, &raw(-12, -2))?;
    assert_eq!(reading.residual, q(1, 1), "residual");
    assert_eq!(reading.variance, q(2, 1), "variance");
    assert_eq!(gaussian.mean(), [q(6, 1), q(15, 2)], "mean");
    assert_eq!(
        gaussian.covariance(),
        [q(0, 1), q(0, 1), q(0, 1), q(3, 2)],
        "covariance"
    );
    assert_eq!(
        Gaussian::new(ints(&[0]), vec![raw(1, -1)]),
        Err(GaussianError::NotPositiveSemidefinite { index: 0 }),
        "the covariance 1/-1"
    );
    Ok(())
}
