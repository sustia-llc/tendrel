//! The pins: the checks that end the run with an error when they fail.

use std::collections::BTreeMap;
use std::fmt::Display;
use std::io::BufRead;

use tendrel_gaussian::Gaussian;

use crate::data::{float, integer, io_error};
use crate::number::exact_table;
use crate::{
    Ensemble, Layout, Part, Prediction, READS, Request, SensorsError, greatest_mixture_variance,
};

/// The name of the check file in an error.
const CHECK_FILE: &str = "check file";
/// The greatest distance to a value of the check file, relative to the value computed here.
const CHECK_TOLERANCE: f64 = 1e-9;

/// The counts that the layout of the data must have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Counts {
    /// The kept sensors.
    pub sensors: usize,
    /// The targets.
    pub targets: usize,
    /// The complete bins of the fit part.
    pub fit: usize,
    /// The complete bins of the adequacy part.
    pub adequacy: usize,
    /// The complete bins of the decision part.
    pub decision: usize,
}

/// The values that depend on the data set.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Design {
    /// The counts of the layout.
    pub counts: Counts,
    /// The places, counted from 1 among the readable sensors in order of id, of the 5 sensors of the plan `spread`.
    pub spread: [usize; READS],
}

impl Design {
    /// The design for the Intel Berkeley Research Lab data.
    pub const INTEL_LAB: Design = Design {
        counts: Counts {
            sensors: 37,
            targets: 12,
            fit: 1273,
            adequacy: 400,
            decision: 395,
        },
        spread: [3, 8, 13, 18, 23],
    };

    /// `Pin` with the first count of `layout` that is not the one of `counts`.
    pub fn check_counts(&self, layout: &Layout) -> Result<(), SensorsError> {
        let Counts {
            sensors,
            targets,
            fit,
            adequacy,
            decision,
        } = self.counts;
        for (pin, observed, expected) in [
            ("count of the sensors", layout.ids.len(), sensors),
            ("count of the targets", layout.targets.len(), targets),
            (
                "count of the fit rows",
                layout.complete_bins(Part::Fit).len(),
                fit,
            ),
            (
                "count of the adequacy rows",
                layout.complete_bins(Part::Adequacy).len(),
                adequacy,
            ),
            (
                "count of the decision rows",
                layout.complete_bins(Part::Decision).len(),
                decision,
            ),
        ] {
            if observed != expected {
                return Err(failed(pin, observed, expected));
            }
        }
        Ok(())
    }

    /// The positions of the plan `spread` in `layout`, or `Size` when a place is not among the readable sensors.
    pub fn spread_plan(&self, layout: &Layout) -> Result<Vec<usize>, SensorsError> {
        self.spread
            .iter()
            .map(|&place| {
                place
                    .checked_sub(1)
                    .and_then(|index| layout.readable.get(index))
                    .copied()
                    .ok_or(SensorsError::Size {
                        table: "the table of the readable sensors",
                        expected: place,
                        found: layout.readable.len(),
                    })
            })
            .collect()
    }
}

/// Five numbers with known values, computed by the code of the run.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Controls {
    /// The variance of the second coordinate of a Gaussian with the mean (0, 0) and the covariance (2, 1; 1, 2) after a reading of the first one. It is 3/2.
    pub conditional_variance: f64,
    /// The mean of the second coordinate there, when the value read is 1. It is 1/2.
    pub mean_shift: f64,
    /// The logarithm of the weight ratio of the model with the mean 1 to the model with the mean 0, both with the variance 1, after the value 1 is read. It is 1/2.
    pub log_ratio: f64,
    /// The greatest mixture variance for the variances 1 and 1 and the means 0 and 2. It is 2.
    pub bound_inside: f64,
    /// The greatest mixture variance for the variances 3 and 1 and the means 0 and 1. It is 3.
    pub bound_corner: f64,
}

/// The controls: the first two are computed by `Ensemble::read_row`, `log_ratio` by `Ensemble::log_ratio`, and the last two by `greatest_mixture_variance`.
pub fn controls() -> Result<Controls, SensorsError> {
    let pair = Ensemble::new(
        vec![Ensemble::gaussian(&[2.0, 1.0, 1.0, 2.0], 2)?],
        &[0],
        &[1],
    )?;
    let second = pair.read_row(Request::Plan(&[0]), &[0.0, 0.0], &[1.0, 0.0])?;
    let Prediction { mean, variance } = second.predictions[0];
    let unit = |mean: f64| -> Result<Gaussian, SensorsError> {
        Ok(Gaussian::new(
            exact_table(&[mean], "mean")?,
            exact_table(&[1.0], "covariance")?,
        )?)
    };
    let log_ratio = Ensemble::log_ratio([unit(0.0)?, unit(1.0)?], 1.0)?;
    Ok(Controls {
        conditional_variance: variance,
        mean_shift: mean,
        log_ratio,
        bound_inside: greatest_mixture_variance(&[1.0, 1.0], &[vec![0.0], vec![2.0]])?,
        bound_corner: greatest_mixture_variance(&[3.0, 1.0], &[vec![0.0], vec![1.0]])?,
    })
}

impl Controls {
    /// `Pin` with the first control that is not within its tolerance of its known value: 1e-12 for the first three, and 1e-8 for the two greatest variances.
    pub fn check(&self) -> Result<(), SensorsError> {
        for (pin, observed, expected, tolerance) in [
            (
                "conditional variance",
                self.conditional_variance,
                1.5,
                1e-12,
            ),
            ("shift of the conditional mean", self.mean_shift, 0.5, 1e-12),
            ("logarithm of the weight ratio", self.log_ratio, 0.5, 1e-12),
            ("greatest variance inside", self.bound_inside, 2.0, 1e-8),
            (
                "greatest variance at a corner",
                self.bound_corner,
                3.0,
                1e-8,
            ),
        ] {
            if !is_near(observed, expected, tolerance) {
                return Err(failed(pin, observed, expected));
            }
        }
        Ok(())
    }
}

/// `Pin` with the name `pin` when the sets of positions `observed` and `expected` are not equal.
pub fn check_same_set(
    pin: &str,
    observed: &[usize],
    expected: &[usize],
) -> Result<(), SensorsError> {
    if is_same_set(observed, expected) {
        Ok(())
    } else {
        Err(failed(
            pin,
            format!("{observed:?}"),
            format!("{expected:?}"),
        ))
    }
}

/// Whether `a` and `b` hold the same positions, in any order.
pub(crate) fn is_same_set(a: &[usize], b: &[usize]) -> bool {
    a.len() == b.len() && a.iter().all(|position| b.contains(position))
}

/// Compares the check file `file`, which a second implementation of the conditioning writes, with `expected`: one table for each row, with one prediction for each position of `targets`. A line has the 4 fields row, target, mean and variance: the row counts from 0, and the target is one of `targets`. There is one line for each row and target, in any order. It returns `CheckFields`, `Integer`, `Number`, `CheckExtra` or `CheckDoubled` for the first bad line, then `CheckMissing`, and then `Pin` for the first number `a` of the file whose distance to the expected number `b` is not at or below 1e-9 times the absolute value of `b`.
pub fn check_reference(
    file: impl BufRead,
    expected: &[Vec<Prediction>],
    targets: &[usize],
) -> Result<(), SensorsError> {
    let mut wanted: BTreeMap<(usize, usize), (Prediction, Option<Prediction>)> = expected
        .iter()
        .enumerate()
        .flat_map(|(row, table)| {
            let entries = targets.iter().zip(table);
            entries.map(move |(&target, &prediction)| ((row, target), (prediction, None)))
        })
        .collect();
    for (index, text) in file.lines().enumerate() {
        let (text, line) = (text.map_err(|e| io_error(CHECK_FILE, e))?, index + 1);
        let fields: Vec<&str> = text.split_whitespace().collect();
        let [row, target, mean, variance] = fields[..] else {
            return Err(SensorsError::CheckFields {
                line,
                found: fields.len(),
            });
        };
        let row = integer(CHECK_FILE, line, "row", row)?;
        let target = integer(CHECK_FILE, line, "target", target)?;
        let given = Prediction {
            mean: float(CHECK_FILE, line, "mean", mean)?,
            variance: float(CHECK_FILE, line, "variance", variance)?,
        };
        let (_, slot) = wanted
            .get_mut(&(row, target))
            .ok_or(SensorsError::CheckExtra { line, row, target })?;
        if slot.replace(given).is_some() {
            return Err(SensorsError::CheckDoubled { line, row, target });
        }
    }
    for (&(row, target), (_, given)) in &wanted {
        if given.is_none() {
            return Err(SensorsError::CheckMissing { row, target });
        }
    }
    for ((row, target), (computed, given)) in wanted {
        let given = given.ok_or(SensorsError::CheckMissing { row, target })?;
        for (what, a, b) in [
            ("mean", given.mean, computed.mean),
            ("variance", given.variance, computed.variance),
        ] {
            if !is_near(a, b, CHECK_TOLERANCE * b.abs()) {
                let pin =
                    format!("second implementation, {what} of the row {row}, target {target}");
                return Err(failed(&pin, a, b));
            }
        }
    }
    Ok(())
}

/// Whether the distance from `a` to `b` is a number at or below `tolerance`.
fn is_near(a: f64, b: f64, tolerance: f64) -> bool {
    (a - b).abs() <= tolerance
}

/// The error of the pin `pin`.
fn failed(pin: &str, observed: impl Display, expected: impl Display) -> SensorsError {
    SensorsError::Pin {
        pin: pin.to_owned(),
        observed: observed.to_string(),
        expected: expected.to_string(),
    }
}
