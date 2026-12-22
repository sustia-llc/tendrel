//! The `Exact` values that the test targets of this crate share.

use tendrel_core::Exact;

pub fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

pub fn ints(values: &[i64]) -> Vec<Exact> {
    values.iter().map(|&value| q(value, 1)).collect()
}
