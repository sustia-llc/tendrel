//! The errors of `Gaussian::read`, with the state after each one, and the text of each variant of `GaussianError`.

mod common;

use tendrel_gaussian::{Gaussian, GaussianError};

use common::{ints, q};

#[test]
fn read_rejects_an_unknown_coordinate_and_keeps_the_state() -> anyhow::Result<()> {
    let mut gaussian = Gaussian::new(ints(&[5, 7]), ints(&[2, 1, 1, 2]))?;
    let before = gaussian.clone();
    for index in [2, 3, usize::MAX] {
        assert_eq!(
            gaussian.read(index, &q(6, 1)),
            Err(GaussianError::Index { index, len: 2 }),
            "the coordinate {index}"
        );
        assert_eq!(gaussian, before, "the state after the coordinate {index}");
    }
    let mut empty = Gaussian::new(Vec::new(), Vec::new())?;
    assert_eq!(
        empty.read(0, &q(6, 1)),
        Err(GaussianError::Index { index: 0, len: 0 }),
        "an empty model"
    );
    Ok(())
}

#[test]
fn read_rejects_a_variance_of_zero_and_keeps_the_state() -> anyhow::Result<()> {
    let mut gaussian = Gaussian::new(ints(&[5, 7]), ints(&[2, 1, 1, 2]))?;
    gaussian.read(0, &q(6, 1))?;
    let before = gaussian.clone();
    for value in [q(6, 1), q(9, 1), q(0, 1)] {
        assert_eq!(
            gaussian.read(0, &value),
            Err(GaussianError::ZeroVariance { index: 0 }),
            "a second reading of the coordinate 0, at {value}"
        );
        assert_eq!(gaussian, before, "the state after the value {value}");
    }

    let mut gaussian = Gaussian::new(ints(&[5, 7]), ints(&[2, 0, 0, 0]))?;
    let before = gaussian.clone();
    assert_eq!(
        gaussian.read(1, &q(9, 1)),
        Err(GaussianError::ZeroVariance { index: 1 }),
        "a reading of the coordinate 1, whose variance is 0"
    );
    assert_eq!(gaussian, before, "the state after the coordinate 1");
    Ok(())
}

#[test]
fn each_error_has_its_text() {
    let cases = [
        (
            GaussianError::Length {
                table: "covariance",
                expected: 4,
                found: 3,
            },
            "the covariance holds 3 entries, and its size is 4",
        ),
        (
            GaussianError::SizeOverflow,
            "the size of the covariance overflows usize",
        ),
        (
            GaussianError::NotSymmetric { row: 1, column: 2 },
            "the covariance is not symmetric at row 1 and column 2",
        ),
        (
            GaussianError::NotPositiveSemidefinite { index: 3 },
            "the covariance is not positive semidefinite, found at the coordinate 3",
        ),
        (
            GaussianError::Index { index: 5, len: 2 },
            "the coordinate 5 is not below 2",
        ),
        (
            GaussianError::ZeroVariance { index: 4 },
            "the variance of the coordinate 4 is 0",
        ),
    ];
    for (error, text) in cases {
        assert_eq!(error.to_string(), text, "{error:?}");
    }
}
