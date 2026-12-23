//! The error type of the crate.

use std::io;
use std::num::{ParseFloatError, ParseIntError};

use tendrel_gaussian::GaussianError;
use thiserror::Error;

/// The reason for which a function of this crate gives no result.
#[derive(Debug, Error)]
pub enum SensorsError {
    /// The input or the output `what` fails.
    #[error("{what}: {source}")]
    Io { what: String, source: io::Error },
    /// The field `field` of the line `line` of the file `file` is no integer.
    #[error("{file}, line {line}: the field {field} is no integer: {source}")]
    Integer {
        file: &'static str,
        line: usize,
        field: &'static str,
        source: ParseIntError,
    },
    /// The field `field` of the line `line` of the file `file` is no number.
    #[error("{file}, line {line}: the field {field} is no number: {source}")]
    Number {
        file: &'static str,
        line: usize,
        field: &'static str,
        source: ParseFloatError,
    },
    /// The time field of the line `line` of the sensor file is no time of a day.
    #[error("sensor file, line {line}: the field time is no time of a day")]
    Time { line: usize },
    /// The bin `bin` is complete in the presence pass, and a sensor has no value there in the pass over the values.
    #[error("the bin {bin} has no value of the sensor {sensor} in the pass over the values")]
    IncompleteBin { bin: usize, sensor: usize },
    /// The sensor `sensor` has no position.
    #[error("the sensor {sensor} has no position")]
    NoPosition { sensor: usize },
    /// The hour `hour` is not below 24.
    #[error("the hour {hour} is not below 24")]
    Hour { hour: usize },
    /// No row of the fit has the hour `hour`.
    #[error("no fitted row has the hour {hour}")]
    HourWithoutRow { hour: usize },
    /// The table `table` has the size `found`, and `expected` is needed.
    #[error("the size of {table} is {found}, and {expected} is needed")]
    Size {
        table: &'static str,
        expected: usize,
        found: usize,
    },
    /// The correlation matrix of the length `length` is not positive definite.
    #[error("the matrix of the length {length} is not positive definite, found at {index}")]
    NotPositiveDefinite { length: f64, index: usize },
    /// The number `what` is not finite.
    #[error("the number {what} is not finite")]
    NotFinite { what: &'static str },
    /// A conditioning step fails.
    #[error(transparent)]
    Gaussian(#[from] GaussianError),
    /// The search for the greatest variance over all weights does not end in `steps` steps.
    #[error("the greatest variance over all weights is not found in {steps} steps")]
    BoundSteps { steps: usize },
    /// A pin fails.
    #[error("the pin {pin} fails: observed {observed}, expected {expected}")]
    Pin {
        pin: String,
        observed: String,
        expected: String,
    },
    /// The line `line` of the check file does not have 4 fields.
    #[error("check file, line {line}: observed {found} fields, expected 4")]
    CheckFields { line: usize, found: usize },
    /// The line `line` of the check file names a row and a target that are not checked.
    #[error("check file, line {line}: the row {row} and the target {target} are not checked")]
    CheckExtra {
        line: usize,
        row: usize,
        target: usize,
    },
    /// The line `line` of the check file repeats a row and a target.
    #[error("check file, line {line}: the row {row} and the target {target} are given twice")]
    CheckDoubled {
        line: usize,
        row: usize,
        target: usize,
    },
    /// The check file has no line for the row `row` and the target `target`.
    #[error("check file: no line for the row {row} and the target {target}")]
    CheckMissing { row: usize, target: usize },
}
