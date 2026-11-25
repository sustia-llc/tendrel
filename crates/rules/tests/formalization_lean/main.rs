//! The witness tests of the `THEOREM_MAP.md` rows of this crate: each one calls the rules of `tendrel-rules` on a fixture, with `==` on `Exact`.

mod belief_tests;
#[path = "../common/mod.rs"]
mod common;
mod factor_graph_tests;
mod fixtures;
mod sum_product_tests;
