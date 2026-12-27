//! The greatest mixture variance over all weights, against closed forms and against the values at the weights of a grid. One test holds the gap at which the search ends, on two models whose gap at equal weights is 1e-8 and 1e-10 of the value.

use crate::common::Generator;
use tendrel_sensors::{SensorsError, greatest_mixture_variance};

/// The variance of the mixture with the weights `w`, summed over the targets.
fn value(w: &[f64], variances: &[f64], means: &[Vec<f64>]) -> f64 {
    let mut total: f64 = w.iter().zip(variances).map(|(w, v)| w * v).sum();
    for target in 0..means[0].len() {
        let mean: f64 = w.iter().zip(means).map(|(w, m)| w * m[target]).sum();
        total += w
            .iter()
            .zip(means)
            .map(|(w, m)| w * (m[target] - mean).powi(2))
            .sum::<f64>();
    }
    total
}

#[test]
fn closed_forms() -> anyhow::Result<()> {
    let height = 3.0f64.sqrt();
    for (name, variances, means, expected) in [
        ("one model", vec![0.7], vec![vec![3.0, 4.0]], 0.7),
        (
            "equal variances",
            vec![1.0, 1.0],
            vec![vec![0.0], vec![2.0]],
            2.0,
        ),
        ("a corner", vec![3.0, 1.0], vec![vec![0.0], vec![1.0]], 3.0),
        // (u + v) / 2 + d / 4 + (u - v)^2 / (4 d) with u = 3, v = 1 and d = 25.
        (
            "two models inside",
            vec![3.0, 1.0],
            vec![vec![1.0, 1.0], vec![4.0, 5.0]],
            8.29,
        ),
        // The corners of a triangle with the side 2: the squared radius of its circle is 4/3.
        (
            "a triangle",
            vec![0.5; 3],
            vec![vec![0.0, 0.0], vec![2.0, 0.0], vec![1.0, height]],
            0.5 + 4.0 / 3.0,
        ),
    ] {
        let observed = greatest_mixture_variance(&variances, &means)?;
        assert!(
            (observed - expected).abs() <= 1e-9 * expected,
            "{name}: observed {observed}, expected {expected}"
        );
    }
    Ok(())
}

/// Two models with the variances `v + 2` and `v` and the means 0 and 2. At equal weights the value is `v + 2` and the optimality gap is 1. The greatest value is `v + 2.25`, at the weights 0.75 and 0.25: `(a + b) / 2 + d / 4 + (a - b)^2 / (4 d)` with the variances `a` and `b` and the squared distance `d` = 4. With `v` = 1e8 the gap is 1e-8 of the value, and the search goes on to the greatest value. With `v` = 1e10 the gap is 1e-10 of the value, and the search ends at the equal weights.
#[test]
fn the_search_ends_at_a_gap_of_1e_9_of_the_value() -> anyhow::Result<()> {
    let means = [vec![0.0], vec![2.0]];
    let observed = greatest_mixture_variance(&[100_000_002.0, 1e8], &means)?;
    let expected = 100_000_002.25;
    assert!(
        (observed - expected).abs() <= 1e-9 * expected,
        "a gap of 1e-8 of the value: observed {observed}, expected {expected}"
    );
    let observed = greatest_mixture_variance(&[10_000_000_002.0, 1e10], &means)?;
    assert_eq!(
        observed, 10_000_000_002.0,
        "a gap of 1e-10 of the value: the value at the equal weights"
    );
    Ok(())
}

#[test]
fn no_weight_of_a_grid_gives_a_greater_value() -> anyhow::Result<()> {
    let mut generator = Generator(11);
    for case in 0..50 {
        let variances: Vec<f64> = (0..4).map(|_| 0.1 + 3.0 * generator.uniform()).collect();
        let means: Vec<Vec<f64>> = (0..4)
            .map(|_| (0..3).map(|_| generator.normal()).collect())
            .collect();
        let bound = greatest_mixture_variance(&variances, &means)?;
        let mut greatest: f64 = 0.0;
        for i in 0..=20u32 {
            for j in 0..=20 - i {
                for k in 0..=20 - i - j {
                    let w = [i, j, k, 20 - i - j - k].map(|part| f64::from(part) / 20.0);
                    greatest = greatest.max(value(&w, &variances, &means));
                }
            }
        }
        assert!(
            greatest <= bound * (1.0 + 1e-9) && bound <= greatest * 1.05,
            "case {case}: observed {bound}, and the greatest value of the grid is {greatest}"
        );
    }
    Ok(())
}

#[test]
fn a_search_that_does_not_end_is_an_error() {
    let observed = greatest_mixture_variance(&[-1.0, -1.0], &[vec![0.0], vec![0.0]]);
    assert!(
        matches!(observed, Err(SensorsError::BoundSteps { steps: 100_000 })),
        "observed {observed:?}"
    );
    for (variances, means) in [
        (vec![], vec![]),
        (vec![1.0], vec![]),
        (vec![1.0, 1.0], vec![vec![0.0], vec![0.0, 1.0]]),
    ] {
        let observed = greatest_mixture_variance(&variances, &means);
        assert!(
            matches!(observed, Err(SensorsError::Size { .. })),
            "{variances:?} and {means:?}: observed {observed:?}"
        );
    }
}
