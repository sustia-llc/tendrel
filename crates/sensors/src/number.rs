//! Conversions between `f64` and `Exact`.

use num_traits::ToPrimitive;
use tendrel_core::Exact;

use crate::SensorsError;

/// The rational number that the finite `value` is, or `NotFinite` with `what`.
pub(crate) fn exact(value: f64, what: &'static str) -> Result<Exact, SensorsError> {
    Exact::from_float(value).ok_or(SensorsError::NotFinite { what })
}

/// `exact` of each entry of `values`.
pub(crate) fn exact_table(values: &[f64], what: &'static str) -> Result<Vec<Exact>, SensorsError> {
    values.iter().map(|&value| exact(value, what)).collect()
}

/// The `f64` of `value`, or `NotFinite` with `what` when it has no finite one.
pub(crate) fn float(value: &Exact, what: &'static str) -> Result<f64, SensorsError> {
    value
        .to_f64()
        .filter(|value| value.is_finite())
        .ok_or(SensorsError::NotFinite { what })
}

/// `value` when it is finite, or `NotFinite` with `what`.
pub(crate) fn finite(value: f64, what: &'static str) -> Result<f64, SensorsError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(SensorsError::NotFinite { what })
    }
}

/// The sum of the products of the entries of `a` and `b` at equal positions.
pub(crate) fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}
