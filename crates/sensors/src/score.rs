//! The scores of the predictions and the bars.

use std::ops::Range;

use crate::{Prediction, Row};

/// The half width of the 90 % interval in standard deviations.
const Z90: f64 = 1.6449;
/// The least R² of the adequacy bar.
const LEAST_R2: f64 = 0.8;
/// The least and the greatest coverage of the adequacy bar.
const COVERAGE: std::ops::RangeInclusive<f64> = 0.85..=0.95;
/// The greatest error of an arm that passes, as a multiple of the error of its null.
const MARGIN: f64 = 0.98;
/// The least count of days at which a hypothesis passes.
const LEAST_DAYS: usize = 5;

/// The accuracy of the predictions at the targets over some rows.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Accuracy {
    /// One less the sum of the squared errors divided by the sum of the squared distances of the values from the mean of their target over the rows.
    pub r2: f64,
    /// The share of the values within 1.6449 standard deviations of the predicted mean, ends included.
    pub coverage: f64,
}

impl Accuracy {
    /// Whether `r2` is at or above 0.8 and `coverage` is from 0.85 to 0.95.
    pub fn is_adequate(&self) -> bool {
        self.r2 >= LEAST_R2 && COVERAGE.contains(&self.coverage)
    }
}

/// The outcome of one hypothesis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Pass,
    Miss,
    NotReadable,
}

/// The accuracy of `predictions`, one table for each row of `rows` with one entry for each position of `targets`. With no value, both scores are NaN.
pub fn accuracy(rows: &[&Row], predictions: &[&[Prediction]], targets: &[usize]) -> Accuracy {
    let means: Vec<f64> = targets
        .iter()
        .map(|&target| rows.iter().map(|row| row.values[target]).sum::<f64>() / rows.len() as f64)
        .collect();
    let (mut errors, mut total, mut inside, mut count) = (0.0, 0.0, 0usize, 0usize);
    for (row, table) in rows.iter().zip(predictions) {
        for ((&target, mean), prediction) in targets.iter().zip(&means).zip(*table) {
            let value = row.values[target];
            let error = value - prediction.mean;
            errors += error * error;
            total += (value - mean).powi(2);
            inside += usize::from(error.abs() <= Z90 * prediction.variance.sqrt());
            count += 1;
        }
    }
    Accuracy {
        r2: 1.0 - errors / total,
        coverage: inside as f64 / count as f64,
    }
}

/// For each day of `days`, the mean over the rows of the day and the targets of the squared error of the predicted mean, or `None` for a day with no row.
pub fn day_errors(
    days: Range<usize>,
    rows: &[&Row],
    predictions: &[&[Prediction]],
    targets: &[usize],
) -> Vec<Option<f64>> {
    days.map(|day| {
        let (mut sum, mut count) = (0.0, 0usize);
        for (row, table) in rows
            .iter()
            .zip(predictions)
            .filter(|(row, _)| row.day == day)
        {
            for (&target, prediction) in targets.iter().zip(*table) {
                sum += (row.values[target] - prediction.mean).powi(2);
                count += 1;
            }
        }
        (count > 0).then(|| sum / count as f64)
    })
    .collect()
}

/// The count of the days at which the error `arm` is at or below 0.98 times the error of each table of `nulls`. A day where one of the errors is `None` is not counted.
pub fn passed_days(arm: &[Option<f64>], nulls: &[&[Option<f64>]]) -> usize {
    arm.iter()
        .enumerate()
        .filter(|(day, error)| {
            error.is_some_and(|error| {
                nulls.iter().all(|null| {
                    null.get(*day)
                        .copied()
                        .flatten()
                        .is_some_and(|null| error <= MARGIN * null)
                })
            })
        })
        .count()
}

/// `Pass` when `days` is at least 5, and `Miss` for a lower count.
pub fn verdict(days: usize) -> Verdict {
    if days >= LEAST_DAYS {
        Verdict::Pass
    } else {
        Verdict::Miss
    }
}
