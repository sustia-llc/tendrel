//! The witness tests of the `THEOREM_MAP.md` rows of this crate: the three rows of one scalar reading of a Gaussian in `gaussian_tests`. Each test compares values of `Exact` with `==`, on hand values and on generated inputs, and computes its expected values from the inputs with no call of `Gaussian`.

#[path = "../common/mod.rs"]
mod common;
mod gaussian_tests;
#[path = "../generated/mod.rs"]
mod generated;
