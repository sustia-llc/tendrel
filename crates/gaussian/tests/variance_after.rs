//! `Gaussian::variance_after`: its value against the covariance after `Gaussian::read`, and the order of its errors.

mod common;
mod generated;

use tendrel_gaussian::{Gaussian, GaussianError};

use common::{ints, q};
use generated::models;

#[test]
fn variance_after_is_the_variance_after_a_reading_of_any_value() -> anyhow::Result<()> {
    let fixed = Gaussian::new(ints(&[1, 2, 3]), ints(&[4, 2, 1, 2, 3, 1, 1, 1, 2]))?;
    for (target, hand) in [q(8, 3), q(0, 1), q(5, 3)].iter().enumerate() {
        assert_eq!(
            &fixed.variance_after(1, target)?,
            hand,
            "fixed model, coordinate {target} after a reading of 1"
        );
    }
    let known = Gaussian::new(ints(&[1, 2, 3]), ints(&[0, 0, 0, 0, 2, 1, 0, 1, 2]))?;
    assert_eq!(
        known.variance_after(1, 2)?,
        q(3, 2),
        "a model whose coordinate 0 has variance 0, coordinate 2 after a reading of 1"
    );

    let (mut checked, mut reduced) = (0, 0);
    for (k, model) in models(0).iter().enumerate() {
        let n = model.len;
        let gaussian = Gaussian::new(model.mean.clone(), model.covariance.clone())?;
        for index in 0..n {
            let ahead = (0..n)
                .map(|target| gaussian.variance_after(index, target))
                .collect::<Result<Vec<_>, _>>()?;
            assert_eq!(ahead[index], q(0, 1), "model {k}, coordinate {index}");
            for value in [
                model.values[index].clone(),
                model.mean[index].clone(),
                q(-17, 5),
            ] {
                let mut after = gaussian.clone();
                after.read(index, &value)?;
                for (target, ahead) in ahead.iter().enumerate() {
                    assert_eq!(
                        ahead,
                        &after.covariance()[target * n + target],
                        "model {k}, coordinate {target} after a reading of {index} at {value}"
                    );
                    checked += 1;
                    if target != index && ahead != &model.covariance[target * n + target] {
                        reduced += 1;
                    }
                }
            }
        }
        assert_eq!(gaussian.mean(), model.mean, "model {k}, mean");
        assert_eq!(
            gaussian.covariance(),
            model.covariance,
            "model {k}, covariance"
        );
    }
    assert_eq!(checked, 1620, "generated targets, readings and values");
    assert!(
        reduced > 0,
        "{reduced} generated targets with another variance after the reading"
    );
    Ok(())
}

#[test]
fn variance_after_checks_the_index_then_the_target_then_the_variance() -> anyhow::Result<()> {
    let gaussian = Gaussian::new(ints(&[5, 7]), ints(&[0, 0, 0, 2]))?;
    let cases = [
        (2, 3, GaussianError::Index { index: 2, len: 2 }),
        (3, 0, GaussianError::Index { index: 3, len: 2 }),
        (0, 4, GaussianError::Index { index: 4, len: 2 }),
        (1, 2, GaussianError::Index { index: 2, len: 2 }),
        (0, 1, GaussianError::ZeroVariance { index: 0 }),
        (0, 0, GaussianError::ZeroVariance { index: 0 }),
    ];
    for (index, target, error) in cases {
        assert_eq!(
            gaussian.variance_after(index, target),
            Err(error),
            "the coordinate {target} after a reading of {index}"
        );
    }
    assert_eq!(
        gaussian.variance_after(1, 0),
        Ok(q(0, 1)),
        "a target of variance 0"
    );
    Ok(())
}
