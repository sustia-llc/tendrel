//! The hour means, the distance models and the pooled covariance, against hand values. Two tests hold the greatest ratio and the ratio among equal likelihoods, on two sensors: residuals whose likelihood rises with the ratio, and residuals that are all 0.

use crate::common::{Generator, PLACES, threads};
use tendrel_sensors::{HourMeans, LENGTHS, Row, SensorsError, distance_models, pooled_covariance};

fn row(hour: usize, values: &[f64]) -> Row {
    Row {
        day: 0,
        hour,
        values: values.to_vec(),
    }
}

/// Whether `a` is within a relative `tolerance` of `b`.
fn near(a: f64, b: f64, tolerance: f64) -> bool {
    (a - b).abs() <= tolerance * b.abs()
}

#[test]
fn hour_means_and_residuals() -> anyhow::Result<()> {
    let rows = [
        row(3, &[1.0, 10.0]),
        row(3, &[4.0, 20.0]),
        row(5, &[7.0, 8.0]),
    ];
    let hours = HourMeans::new(&rows, 2)?;
    assert_eq!(hours.get(3), Some(&[2.5, 15.0][..]), "hour 3");
    assert_eq!(hours.get(5), Some(&[7.0, 8.0][..]), "hour 5");
    assert_eq!(hours.get(4), None, "an hour with no row");
    assert_eq!(
        hours.residuals(&rows)?,
        [[-1.5, -5.0], [1.5, 5.0], [0.0, 0.0]],
        "residuals"
    );
    let observed = hours.check_complete();
    assert!(
        matches!(observed, Err(SensorsError::HourWithoutRow { hour: 0 })),
        "observed {observed:?}"
    );
    let day: Vec<Row> = (0..24).map(|hour| row(hour, &[1.0])).collect();
    HourMeans::new(&day, 1)?.check_complete()?;
    let observed = HourMeans::new(&day[..23], 1)?.check_complete();
    assert!(
        matches!(observed, Err(SensorsError::HourWithoutRow { hour: 23 })),
        "observed {observed:?}"
    );
    let observed = HourMeans::new(&[row(24, &[1.0])], 1);
    assert!(
        matches!(observed, Err(SensorsError::Hour { hour: 24 })),
        "observed {observed:?}"
    );
    Ok(())
}

/// With two sensors at the distance `d`, the matrix of the length `l` and the ratio `p` has the eigenvalues `1 + p + c` and `1 + p - c`, with `c = exp(-d / l)`, on the sum and on the difference of the two residuals.
#[test]
fn two_sensors_give_the_ratio_and_the_variance_of_greatest_likelihood() -> anyhow::Result<()> {
    let c = (-1.0f64).exp();
    let (field, ratio) = (3.0, 0.125);
    let sum = field * (1.0 + ratio + c);
    let difference = field * (1.0 + ratio - c);
    let (a, b) = (sum.sqrt(), difference.sqrt());
    let residuals = [vec![a, a], vec![b, -b]];
    let models = distance_models(&residuals, &[(1.0, 2.0), (1.0, 10.0)], threads(2)?)?;
    assert_eq!(models.len(), 6, "count of the models");
    for (model, length) in models.iter().zip([2.0, 4.0, 8.0, 16.0, 32.0, 64.0]) {
        let c = (-8.0f64 / length).exp();
        let mut best = (f64::INFINITY, 0.0, 0.0);
        for power in -10..=4 {
            let p = 2.0f64.powi(power);
            let (high, low) = (1.0 + p + c, 1.0 + p - c);
            let variance = (sum / high + difference / low) / 2.0;
            let loss = 2.0 * variance.ln() + high.ln() + low.ln();
            if loss < best.0 {
                best = (loss, p, variance);
            }
        }
        let expected = (length, best.1, best.2);
        let observed = (model.length, model.ratio, model.field);
        assert!(
            observed.0 == expected.0
                && observed.1 == expected.1
                && near(observed.2, expected.2, 1e-12),
            "length, ratio and field variance: observed {observed:?}, expected {expected:?}"
        );
        for (index, entry) in [1.0 + best.1, c, c, 1.0 + best.1].into_iter().enumerate() {
            let observed = model.covariance[index];
            assert!(
                near(observed, best.2 * entry, 1e-12),
                "length {length}, entry {index}: observed {observed}, expected {}",
                best.2 * entry
            );
        }
    }
    let hand = &models[2];
    assert!(
        hand.ratio == ratio && near(hand.field, field, 1e-12),
        "length 8: observed the ratio {} and the variance {}, expected {ratio} and {field}",
        hand.ratio,
        hand.field
    );
    Ok(())
}

/// Two sensors at the distance 5, with the residuals (1, 1) and (1, -1). With `c = exp(-5 / l)` for the length `l`, the field variance of the ratio `p` is `(1 + p) / ((1 + p)^2 - c^2)`, and the likelihood rises with `1 - c^2 / (1 + p)^2`, so with `p`. Each model has the greatest ratio, 2^4, and the field variance `17 / (289 - c^2)`.
#[test]
fn a_likelihood_that_rises_with_the_ratio_gives_the_ratio_16() -> anyhow::Result<()> {
    let residuals = [vec![1.0, 1.0], vec![1.0, -1.0]];
    let models = distance_models(&residuals, &[(0.0, 0.0), (3.0, 4.0)], threads(2)?)?;
    assert_eq!(models.len(), 6, "count of the models");
    for (model, length) in models.iter().zip([2.0, 4.0, 8.0, 16.0, 32.0, 64.0]) {
        let c = (-5.0f64 / length).exp();
        let expected = (16.0, 17.0 / (289.0 - c * c));
        let observed = (model.ratio, model.field);
        assert!(
            observed.0 == expected.0 && near(observed.1, expected.1, 1e-12),
            "length {length}, ratio and field variance: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

/// The residuals are all 0. For each ratio the field variance of greatest likelihood is 0, and the 15 likelihoods are equal. Each model has the least ratio, 2^-10.
#[test]
fn equal_likelihoods_give_the_least_ratio() -> anyhow::Result<()> {
    let residuals = [vec![0.0, 0.0]];
    let models = distance_models(&residuals, &[(0.0, 0.0), (3.0, 4.0)], threads(2)?)?;
    assert_eq!(models.len(), 6, "count of the models");
    for model in &models {
        let observed = (model.ratio, model.field);
        assert_eq!(
            observed,
            (2.0f64.powi(-10), 0.0),
            "length {}, ratio and field variance",
            model.length
        );
    }
    Ok(())
}

#[test]
fn the_noise_is_on_the_diagonal_alone() -> anyhow::Result<()> {
    let mut generator = Generator(5);
    let residuals: Vec<Vec<f64>> = (0..40)
        .map(|_| (0..12).map(|_| generator.normal()).collect())
        .collect();
    let models = distance_models(&residuals, &PLACES, threads(3)?)?;
    let model = &models[2];
    assert_eq!(model.length, 8.0, "length");
    assert_eq!(LENGTHS[2], 8.0, "length of the table");
    assert_eq!(model.noise(), model.field * model.ratio, "noise");
    assert!(model.noise() > 0.0, "noise: observed {}", model.noise());
    for (i, a) in PLACES.iter().enumerate() {
        for (j, b) in PLACES.iter().enumerate() {
            let entry = model.covariance[i * 12 + j];
            let (observed, expected) = if i == j {
                (entry - model.noise(), model.field)
            } else {
                let distance = ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
                (entry, model.field * (-distance / 8.0).exp())
            };
            assert!(
                near(observed, expected, 1e-12),
                "entry ({i}, {j}) without noise: observed {observed}, expected {expected}"
            );
        }
    }
    Ok(())
}

#[test]
fn the_pooled_covariance_is_the_mean_of_the_products_plus_the_noise() -> anyhow::Result<()> {
    let residuals = [
        vec![1.0, 2.0],
        vec![3.0, -4.0],
        vec![-1.0, 0.0],
        vec![1.0, 2.0],
    ];
    let observed = pooled_covariance(&residuals, 2)?;
    let expected = [3.0 + 0.01, -2.0, -2.0, 6.0 + 0.01];
    assert_eq!(observed, expected);
    let observed = pooled_covariance(&residuals, 3);
    assert!(
        matches!(
            observed,
            Err(SensorsError::Size {
                expected: 3,
                found: 2,
                ..
            })
        ),
        "observed {observed:?}"
    );
    Ok(())
}
