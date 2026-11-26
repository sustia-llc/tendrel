//! The witness tests of the `THEOREM_MAP.md` rows of this crate: the six message rows in `sum_product_tests`, the two elimination rows in `factor_graph_tests`, the seven belief rows in `belief_tests` and the three cycle rows in `cycle_tests`. `cycle_tests` also holds one test with no row.

mod belief_tests;
#[path = "../common/mod.rs"]
mod common;
mod cycle_tests;
mod factor_graph_tests;
mod fixtures;
mod sum_product_tests;
