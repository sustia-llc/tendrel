//! `Gaussian::read` on a model with one coordinate, and on each of the three coordinates of a model in turn, against hand values.

mod common;

use tendrel_gaussian::{Gaussian, Reading};

use common::{ints, q};

#[test]
fn a_model_with_one_coordinate_takes_the_value_read() -> anyhow::Result<()> {
    let mut gaussian = Gaussian::new(ints(&[5]), ints(&[4]))?;
    assert_eq!(
        gaussian.read(0, &q(9, 1))?,
        Reading {
            residual: q(4, 1),
            variance: q(4, 1),
        },
        "the reading"
    );
    assert_eq!(gaussian.mean(), ints(&[9]), "mean");
    assert_eq!(gaussian.covariance(), ints(&[0]), "covariance");
    Ok(())
}

#[test]
fn three_readings_give_the_three_values() -> anyhow::Result<()> {
    let mut gaussian = Gaussian::new(ints(&[1, 2, 3]), ints(&[4, 2, 1, 2, 3, 1, 1, 1, 2]))?;
    gaussian.read(0, &q(6, 1))?;
    gaussian.read(1, &q(5, 1))?;
    assert_eq!(
        gaussian.read(2, &q(0, 1))?,
        Reading {
            residual: q(-35, 8),
            variance: q(13, 8),
        },
        "the third reading"
    );
    assert_eq!(gaussian.mean(), ints(&[6, 5, 0]), "mean");
    assert_eq!(gaussian.covariance(), ints(&[0; 9]), "covariance");
    Ok(())
}
