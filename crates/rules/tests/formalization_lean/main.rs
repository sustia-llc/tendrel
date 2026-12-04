//! The witness tests of the `THEOREM_MAP.md` rows of this crate: the six message rows in `sum_product_tests`, the two elimination rows in `factor_graph_tests`, the seven belief rows in `belief_tests`, the three cycle rows in `cycle_tests`, the six joint rows in `joint_tests` and the six conditional rows in `conditional_tests`. `cycle_tests` and `conditional_tests` each hold one more test with no row.

mod belief_tests;
#[path = "../common/mod.rs"]
mod common;
mod conditional_tests;
mod cycle_tests;
mod factor_graph_tests;
mod fixtures;
mod joint_tests;
mod sum_product_tests;
