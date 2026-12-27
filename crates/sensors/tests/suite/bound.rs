//! The greatest mixture variance over all weights, against closed forms and against the values at the weights of a grid. One test holds the gap at which the search ends, on two inputs of two models each, whose gap at equal weights is 2e-9 and 5e-10 of the value.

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

/// Two models with the variances `v` and `v - 2` and the means 0 and 2. At equal weights the value is `(v + v - 2) / 2 + 1` = `v` and the optimality gap is `v - (v + v - 2) / 2` = 1, which is `1 / v` of the value. The greatest value is `v + 0.25`, at the weights 0.75 and 0.25: `(a + b) / 2 + d / 4 + (a - b)^2 / (4 d)` with the variances `a` and `b` and the squared distance `d` = 4. With `v` = 5e8 the gap is 2e-9 of the value, and the search goes on to the greatest value, 500000000.25. With `v` = 2e9 the gap is 5e-10 of the value, and the search ends at the equal weights, with the value 2e9. Each of the two expected values is exact in `f64`, and the test compares with `==`.
#[test]
fn the_search_ends_at_a_gap_between_5e_10_and_2e_9_of_the_value() -> anyhow::Result<()> {
    let means = [vec![0.0], vec![2.0]];
    let observed = greatest_mixture_variance(&[5e8, 499_999_998.0], &means)?;
    let expected = 500_000_000.25;
    assert!(
        observed == expected,
        "a gap of 2e-9 of the value: observed {observed}, expected {expected}, the greatest value"
    );
    let observed = greatest_mixture_variance(&[2e9, 1_999_999_998.0], &means)?;
    let expected = 2e9;
    assert!(
        observed == expected,
        "a gap of 5e-10 of the value: observed {observed}, expected {expected}, the value at the equal weights"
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
