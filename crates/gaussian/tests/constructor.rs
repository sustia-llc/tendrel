//! `Gaussian::new` and `Gaussian::with_mean`: inputs that each one accepts, and the errors `Length`, `NotSymmetric` and `NotPositiveSemidefinite`.

mod common;

use tendrel_core::Exact;
use tendrel_gaussian::{Gaussian, GaussianError};

use common::{ints, q};

/// The error of `Gaussian::new` on a mean of `len` zeros and `covariance`, or `None` when it builds a Gaussian.
fn rejected(len: usize, covariance: &[Exact]) -> Option<GaussianError> {
    Gaussian::new(vec![q(0, 1); len], covariance.to_vec()).err()
}

#[test]
fn new_rejects_a_covariance_of_another_length() {
    for (len, found) in [(2, 0), (2, 3), (2, 5), (0, 1), (1, 0), (3, 3)] {
        assert_eq!(
            rejected(len, &vec![q(1, 1); found]),
            Some(GaussianError::Length {
                table: "covariance",
                expected: len * len,
                found,
            }),
            "a mean of {len} entries and a covariance of {found}"
        );
    }
}

#[test]
fn new_rejects_the_first_asymmetric_pair_in_row_major_order() {
    // The pairs (0, 3) and (1, 2) are not symmetric, and (1, 2) is the first one by columns.
    let covariance = ints(&[9, 0, 0, 1, 0, 9, 1, 0, 0, 0, 9, 0, 0, 0, 0, 9]);
    assert_eq!(
        rejected(4, &covariance),
        Some(GaussianError::NotSymmetric { row: 0, column: 3 }),
        "two asymmetric pairs"
    );
    assert_eq!(
        rejected(3, &ints(&[9, 0, 0, 0, 9, 1, 0, 2, 9])),
        Some(GaussianError::NotSymmetric { row: 1, column: 2 }),
        "an asymmetric pair below the row 0"
    );
    assert_eq!(
        rejected(2, &ints(&[-1, 1, 2, -1])),
        Some(GaussianError::NotSymmetric { row: 0, column: 1 }),
        "asymmetric and indefinite"
    );
}

#[test]
fn new_rejects_an_indefinite_covariance() {
    let cases: [(usize, Vec<Exact>, usize); 9] = [
        (3, ints(&[0, 0, 1, 0, 1, 0, 1, 0, 1]), 0),
        (
            4,
            ints(&[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1]),
            3,
        ),
        (1, ints(&[-1]), 0),
        (2, ints(&[0, 1, 1, 0]), 0),
        (2, ints(&[1, 2, 2, 1]), 1),
        (3, ints(&[1, 1, 0, 1, 1, 1, 0, 1, 5]), 1),
        (2, ints(&[0, 0, 0, -1]), 1),
        (3, ints(&[2, 1, 1, 1, 2, -2, 1, -2, 2]), 2),
        (2, vec![q(1, 4), q(1, 2), q(1, 2), q(99, 100)], 1),
    ];
    for (len, covariance, index) in &cases {
        assert_eq!(
            rejected(*len, covariance),
            Some(GaussianError::NotPositiveSemidefinite { index: *index }),
            "a covariance with the entries {}",
            show(covariance)
        );
    }
}

#[test]
fn new_accepts_a_singular_covariance_and_an_empty_model() -> anyhow::Result<()> {
    let cases: [(usize, Vec<Exact>); 6] = [
        (0, Vec::new()),
        (1, ints(&[0])),
        (2, ints(&[0, 0, 0, 0])),
        (2, ints(&[1, 1, 1, 1])),
        (3, ints(&[1, 1, 0, 1, 1, 0, 0, 0, 2])),
        (2, vec![q(1, 4), q(1, 2), q(1, 2), q(1, 1)]),
    ];
    for (len, covariance) in cases {
        let mean: Vec<Exact> = (1..).take(len).map(|i| q(i, 2)).collect();
        let gaussian = Gaussian::new(mean.clone(), covariance.clone())?;
        assert_eq!(gaussian.mean(), mean, "the mean of {len} coordinates");
        assert_eq!(
            gaussian.covariance(),
            covariance,
            "the covariance of {len} coordinates"
        );
    }
    Ok(())
}

#[test]
fn with_mean_replaces_the_mean_and_keeps_the_covariance() -> anyhow::Result<()> {
    let covariance = ints(&[2, 1, 1, 2]);
    let gaussian = Gaussian::new(ints(&[5, 7]), covariance.clone())?;
    let other = gaussian.with_mean(vec![q(1, 3), q(-4, 1)])?;
    assert_eq!(other.mean(), [q(1, 3), q(-4, 1)], "the new mean");
    assert_eq!(other.covariance(), covariance, "the covariance");
    assert_eq!(gaussian.mean(), ints(&[5, 7]), "the mean of the receiver");
    for found in [0, 1, 3, 4] {
        assert_eq!(
            gaussian.with_mean(vec![q(1, 1); found]),
            Err(GaussianError::Length {
                table: "mean",
                expected: 2,
                found,
            }),
            "a mean of {found} entries for 2 coordinates"
        );
    }
    Ok(())
}

fn show(values: &[Exact]) -> String {
    let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
    parts.join(", ")
}
