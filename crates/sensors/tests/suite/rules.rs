//! The choices of each rule, the weights and the prediction of the mixture, against hand values. The coordinates 0 to 6 are readable and independent, and the coordinate 7 is the target with the variance 1. A reading of `s` lowers the variance of the target by `cuts[s]`, whatever is read before. Four tests have their own models: two scores at the relative distances 5e-13 and 3e-12, which are equal and not equal, and the error `NotFinite` of a score, of a predicted mean and of a predicted variance.

use anyhow::Context;
use num_traits::ToPrimitive;
use tendrel_core::Exact;
use tendrel_sensors::{Design, Ensemble, Layout, LineCounts, Prediction, Request, SensorsError};

const READABLE: [usize; 7] = [0, 1, 2, 3, 4, 5, 6];

/// The cuts of the two models.
const A: [f64; 7] = [0.36, 0.01, 0.02, 0.03, 0.09, 0.16, 0.25];
const B: [f64; 7] = [0.36, 0.25, 0.16, 0.09, 0.03, 0.02, 0.01];

/// The covariance with the cuts `cuts`, the variance `first` at the coordinate 0, and the variance 1 at the others.
fn covariance(cuts: [f64; 7], first: f64) -> Vec<f64> {
    let mut table = vec![0.0; 64];
    for (s, cut) in cuts.into_iter().enumerate() {
        let variance = if s == 0 { first } else { 1.0 };
        table[s * 8 + s] = variance;
        table[s * 8 + 7] = (cut * variance).sqrt();
        table[7 * 8 + s] = table[s * 8 + 7];
    }
    table[63] = 1.0;
    table
}

/// The ensemble of the covariances `tables`.
fn ensemble(tables: &[Vec<f64>]) -> Result<Ensemble, SensorsError> {
    let models = tables
        .iter()
        .map(|table| Ensemble::gaussian(table, 8))
        .collect::<Result<_, _>>()?;
    Ensemble::new(models, &READABLE, &[7])
}

/// The model of `A` with the variance 1 at the coordinate 0, and the model of `B` with the variance 100 there.
fn pair() -> Result<Ensemble, SensorsError> {
    ensemble(&[covariance(A, 1.0), covariance(B, 100.0)])
}

/// The values of a row with `first` at the coordinate 0, and 0 at the others.
fn values(first: f64) -> [f64; 8] {
    let mut values = [0.0; 8];
    values[0] = first;
    values
}

#[test]
fn the_plans_take_the_least_score_and_the_lowest_position_at_a_tie() -> anyhow::Result<()> {
    let pair = pair()?;
    // The mean cuts are 0.36, 0.13, 0.09, 0.06, 0.06, 0.09 and 0.13.
    assert_eq!(pair.fixed_plan()?, [0, 1, 6, 2, 5], "fixed");
    // The variances of the two models after the readings are (0.64, 0.64), (0.61, 0.55), (0.52, 0.52), (0.50, 0.36).
    assert_eq!(pair.worst_plan()?, [0, 3, 4, 2, 5], "worst");
    let alone = ensemble(&[covariance(A, 1.0)])?;
    assert_eq!(alone.fixed_plan()?, [0, 6, 5, 4, 3], "one model");
    Ok(())
}

#[test]
fn a_tie_is_a_relative_distance_of_1e_12() -> anyhow::Result<()> {
    for (excess, expected) in [(1e-13, 1), (1e-11, 2)] {
        let cuts = [0.01, 0.25, 0.25 + excess, 0.02, 0.03, 0.04, 0.05];
        let observed = ensemble(&[covariance(cuts, 1.0)])?.fixed_plan()?;
        assert_eq!(
            observed.first(),
            Some(&expected),
            "the first position when the cut of 2 is above that of 1 by {excess}"
        );
    }
    Ok(())
}

/// With one model the score of `s` is 1 less its cut. The scores of 1 and 2 are 0.75 and 0.75 less `excess`, at the relative distance `excess / 0.75`. At 5e-13 they are equal and 1 is taken. At 3e-12 they are not, and 2 is taken.
#[test]
fn the_tie_width_is_between_5e_13_and_3e_12() -> anyhow::Result<()> {
    for (excess, expected) in [(3.75e-13, 1), (2.25e-12, 2)] {
        let cuts = [0.01, 0.25, 0.25 + excess, 0.02, 0.03, 0.04, 0.05];
        let observed = ensemble(&[covariance(cuts, 1.0)])?.fixed_plan()?;
        assert_eq!(
            observed.first(),
            Some(&expected),
            "the first position when the cut of 2 is above that of 1 by {excess}"
        );
    }
    Ok(())
}

#[test]
fn adapt_follows_the_weights() -> anyhow::Result<()> {
    let pair = pair()?;
    let mean = [0.0; 8];
    // At the value 0 the weights are 10/11 and 1/11.
    let low = pair.read_row(Request::Adapt, &mean, &values(0.0))?;
    assert_eq!(low.read, [0, 6, 5, 4, 3], "after the value 0");
    for (observed, expected) in low.weights.iter().zip([10.0 / 11.0, 1.0 / 11.0]) {
        assert!(
            (observed - expected).abs() < 1e-12,
            "weight: observed {observed}, expected {expected}"
        );
    }
    let high = pair.read_row(Request::Adapt, &mean, &values(20.0))?;
    assert_eq!(high.read, [0, 1, 2, 3, 4], "after the value 20");
    Ok(())
}

#[test]
fn bound_follows_the_distance_of_the_means() -> anyhow::Result<()> {
    let pair = pair()?;
    let mean = [0.0; 8];
    // At the value 0 the target means are equal, and the score is the greatest variance.
    let near = pair.read_row(Request::Bound, &mean, &values(0.0))?;
    assert_eq!(near.read, [0, 3, 4, 2, 5], "after the value 0");
    // At the value 2 the squared distance is 1.08^2, and with the variances u and v the score is (u + v) / 2 + 1.1664 / 4 + (u - v)^2 / 4.6656.
    let far = pair.read_row(Request::Bound, &mean, &values(2.0))?;
    assert_eq!(far.read, [0, 1, 6, 2, 5], "after the value 2");
    Ok(())
}

#[test]
fn the_prediction_is_the_mean_and_the_variance_of_the_mixture() -> anyhow::Result<()> {
    let pair = pair()?;
    let mut mean = [0.0; 8];
    mean[0] = 5.0;
    mean[7] = 20.0;
    let belief = pair.read_row(Request::Plan(&[0]), &mean, &values(7.0))?;
    // The residual is 2, and the variances of the reading are 1 and 100. The logarithm of the odds is (4 - 4 / 100) / 2 - ln(100) / 2.
    let odds = 1.98f64.exp() / 10.0;
    let (a, b) = (1.0 / (1.0 + odds), odds / (1.0 + odds));
    // The target means are 20 + 0.6 * 2 and 20 + 0.06 * 2, and both variances are 0.64.
    let expected_mean = 20.0 + 1.2 * a + 0.12 * b;
    let expected_variance = 0.64 + a * b * 1.08 * 1.08;
    let observed = belief.predictions.first().context("no prediction")?;
    assert!(
        (observed.mean - expected_mean).abs() < 1e-12
            && (observed.variance - expected_variance).abs() < 1e-12,
        "observed {observed:?}, expected the mean {expected_mean} and the variance {expected_variance}"
    );
    assert!(
        (belief.weights[0] - a).abs() < 1e-12 && (belief.weights[1] - b).abs() < 1e-12,
        "weights: observed {:?}, expected {a} and {b}",
        belief.weights
    );
    Ok(())
}

/// The model has 6 correlated coordinates, and `Gaussian::read` conditions all of them.
#[test]
fn a_prediction_of_one_model_is_that_of_gaussian_read() -> anyhow::Result<()> {
    let places = [0.0f64, 1.0, 2.5, 4.0, 7.0, 7.5];
    let covariance: Vec<f64> = places
        .iter()
        .flat_map(|a| places.iter().map(move |b| (-(a - b).abs() / 3.0).exp()))
        .enumerate()
        .map(|(index, entry)| if index % 7 == 0 { entry + 0.1 } else { entry })
        .collect();
    let exact = |x: f64| Exact::from_float(x).context("not finite");
    let (mean, values) = (
        [20.1, 21.2, 22.3, 23.4, 24.5, 25.6],
        [19.7, 0.0, 23.9, 22.2, 0.0, 26.3],
    );
    let model = Ensemble::gaussian(&covariance, 6)?;
    let mut full = model.with_mean(mean.iter().map(|&m| exact(m)).collect::<Result<_, _>>()?)?;
    let plan = [3, 0, 5, 2];
    for position in plan {
        full.read(position, &exact(values[position])?)?;
    }
    let alone = Ensemble::new(vec![model], &[0, 2, 3, 5], &[1, 4])?;
    let observed = alone.read_row(Request::Plan(&plan), &mean, &values)?;
    for (prediction, target) in observed.predictions.iter().zip([1, 4]) {
        assert_eq!(
            (Some(prediction.mean), Some(prediction.variance)),
            (
                full.mean()[target].to_f64(),
                full.covariance()[target * 7].to_f64()
            ),
            "the mean and the variance at {target}"
        );
    }
    Ok(())
}

/// The square of the residual 20 divided by the variance 1e-310 is above each finite `f64`.
#[test]
fn a_weight_that_is_not_finite_is_an_error() -> anyhow::Result<()> {
    let model = Ensemble::gaussian(&[1e-310, 0.0, 0.0, 1.0], 2)?;
    let alone = Ensemble::new(vec![model], &[0], &[1])?;
    let observed = alone.read_row(Request::Plan(&[0]), &[0.0, 0.0], &[20.0, 0.0]);
    assert!(
        matches!(
            observed,
            Err(SensorsError::NotFinite {
                what: "weight of a model"
            })
        ),
        "observed {observed:?}"
    );
    Ok(())
}

/// The targets 5 and 6 have the variance `f64::MAX` and no covariance with a readable coordinate. The sum of their variances after a reading is above each finite `f64`.
#[test]
fn a_score_that_is_not_finite_is_an_error() -> anyhow::Result<()> {
    let mut table = vec![0.0; 49];
    for s in 0..7 {
        table[s * 8] = if s < 5 { 1.0 } else { f64::MAX };
    }
    let alone = Ensemble::new(
        vec![Ensemble::gaussian(&table, 7)?],
        &[0, 1, 2, 3, 4],
        &[5, 6],
    )?;
    for (name, observed) in [("fixed", alone.fixed_plan()), ("worst", alone.worst_plan())] {
        assert!(
            matches!(
                observed,
                Err(SensorsError::NotFinite {
                    what: "score of a sensor"
                })
            ),
            "{name}: observed {observed:?}"
        );
    }
    Ok(())
}

/// Equal models with the mean `f64::MAX` at the target, and no reading. With 2 models the weights are 1/2, and the mean of the mixture is `f64::MAX`. With 11 models, in units of 2^968, `f64::MAX` is 2^56 - 8. Each weight is the `f64` nearest to 1/11, 6550690367084358 * 2^-56, and its product with `f64::MAX` rounds to `a` = 6550690367084357 units, with 11 `a` = 2^56 - 9. The sums of 3, 4 and 5 products round to a multiple of 4 units: 3 `a` + 1, 4 `a` and 5 `a` - 1. Each sum of 6 to 10 products is 5 above a multiple of 8 units, as `a` is, and rounds up by 3 units, so the tenth is 10 `a` + 14. The eleventh is 2^56 + 5 units, above each finite `f64`.
#[test]
fn a_predicted_mean_that_is_not_finite_is_an_error() -> anyhow::Result<()> {
    let model = Ensemble::gaussian(&[1.0], 1)?;
    let two = Ensemble::new(vec![model.clone(); 2], &[], &[0])?;
    let observed = two.read_row(Request::Plan(&[]), &[f64::MAX], &[0.0])?;
    let expected = [Prediction {
        mean: f64::MAX,
        variance: 1.0,
    }];
    assert_eq!(observed.predictions, expected, "2 models");
    let eleven = Ensemble::new(vec![model; 11], &[], &[0])?;
    let observed = eleven.read_row(Request::Plan(&[]), &[f64::MAX], &[0.0]);
    assert!(
        matches!(
            observed,
            Err(SensorsError::NotFinite {
                what: "mean of a prediction"
            })
        ),
        "11 models: observed {observed:?}"
    );
    Ok(())
}

/// Two models with the variance 1 at the coordinate 0, which is read. The covariance with the target is 4 in the first one and 0 in the second. The value 2^511 leaves the weights at 1/2, since its square is finite and the two variances are equal. The target means are 2^513 and 0, and the mean of the mixture is 2^512. The square of the distance 2^512 is above each finite `f64`.
#[test]
fn a_predicted_variance_that_is_not_finite_is_an_error() -> anyhow::Result<()> {
    let models = vec![
        Ensemble::gaussian(&[1.0, 4.0, 4.0, 17.0], 2)?,
        Ensemble::gaussian(&[1.0, 0.0, 0.0, 1.0], 2)?,
    ];
    let pair = Ensemble::new(models, &[0], &[1])?;
    let value = 2.0f64.powi(511);
    let observed = pair.read_row(Request::Plan(&[0]), &[0.0, 0.0], &[value, 0.0]);
    assert!(
        matches!(
            observed,
            Err(SensorsError::NotFinite {
                what: "variance of a prediction"
            })
        ),
        "observed {observed:?}"
    );
    Ok(())
}

#[test]
fn spread_takes_the_places_3_8_13_18_and_23() -> anyhow::Result<()> {
    let (targets, readable) = (0..37).partition(|position| position % 3 == 2);
    let mut layout = Layout {
        ids: (1..=37).collect(),
        targets,
        readable,
        complete: [vec![], vec![], vec![]],
        lines: LineCounts::default(),
    };
    assert_eq!(
        Design::INTEL_LAB.spread_plan(&layout)?,
        [3, 10, 18, 25, 33],
        "positions"
    );
    layout.readable.truncate(22);
    let observed = Design::INTEL_LAB.spread_plan(&layout);
    assert!(
        matches!(
            observed,
            Err(SensorsError::Size {
                expected: 23,
                found: 22,
                ..
            })
        ),
        "observed {observed:?}"
    );
    Ok(())
}

#[test]
fn fewer_than_5_readable_sensors_are_an_error() -> anyhow::Result<()> {
    let small = Ensemble::new(
        vec![Ensemble::gaussian(&covariance(A, 1.0), 8)?],
        &[0, 1, 2, 3],
        &[7],
    )?;
    let observed = small.fixed_plan();
    assert!(
        matches!(
            observed,
            Err(SensorsError::Size {
                expected: 5,
                found: 4,
                ..
            })
        ),
        "observed {observed:?}"
    );
    Ok(())
}
