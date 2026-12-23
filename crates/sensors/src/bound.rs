//! The greatest variance of a mixture over all weights.

use crate::SensorsError;
use crate::fit::check_size;
use crate::number::dot;

/// The greatest count of steps of the search.
const STEPS: usize = 100_000;
/// The optimality gap at which the search ends, relative to the value.
const GAP: f64 = 1e-9;

/// The greatest value over all weight vectors `w` of the sum of `w[k] * variances[k]` plus the sum of `w[k]` times the squared distance from `means[k]` to the weighted mean of `means`, within a relative 1e-9. There is one variance and one mean vector for each model, at least one model, and the mean vectors have one size. The search moves weight between two models at a time with an exact step, and it returns `BoundSteps` when none of the first 100,000 weight vectors has an optimality gap within the relative 1e-9.
pub fn greatest_mixture_variance(
    variances: &[f64],
    means: &[Vec<f64>],
) -> Result<f64, SensorsError> {
    let k = variances.len();
    check_size("the table of the mean vectors", k, means.len())?;
    let Some(first) = means.first() else {
        return Err(SensorsError::Size {
            table: "the table of the models",
            expected: 1,
            found: 0,
        });
    };
    for mean in means {
        check_size("a mean vector", first.len(), mean.len())?;
    }
    let centred: Vec<Vec<f64>> = means
        .iter()
        .map(|mean| mean.iter().zip(first).map(|(a, b)| a - b).collect())
        .collect();
    let gram: Vec<Vec<f64>> = centred
        .iter()
        .map(|a| centred.iter().map(|b| dot(a, b)).collect())
        .collect();
    let linear: Vec<f64> = (0..k).map(|i| variances[i] + gram[i][i]).collect();
    let mut weights = vec![1.0 / k as f64; k];
    for _ in 0..STEPS {
        let product: Vec<f64> = gram.iter().map(|row| dot(row, &weights)).collect();
        let slope: Vec<f64> = (0..k).map(|i| linear[i] - 2.0 * product[i]).collect();
        let value = dot(&linear, &weights) - dot(&weights, &product);
        let mut up = 0;
        let mut down: Option<usize> = None;
        for i in 0..k {
            if slope[i] > slope[up] {
                up = i;
            }
            if weights[i] > 0.0 && down.is_none_or(|d| slope[i] < slope[d]) {
                down = Some(i);
            }
        }
        if slope[up] - dot(&slope, &weights) <= GAP * value {
            return Ok(value);
        }
        let Some(down) = down else {
            return Err(SensorsError::NotFinite {
                what: "weight of a model in the search",
            });
        };
        let curve = gram[up][up] + gram[down][down] - 2.0 * gram[up][down];
        let full = weights[down];
        let step = if curve > 0.0 {
            ((slope[up] - slope[down]) / (2.0 * curve)).min(full)
        } else {
            full
        };
        weights[down] = if step == full { 0.0 } else { full - step };
        weights[up] += step;
    }
    Err(SensorsError::BoundSteps { steps: STEPS })
}
