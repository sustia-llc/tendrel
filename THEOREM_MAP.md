# THEOREM_MAP

| Lean id | Rust test | anchor |
|---|---|---|
| Tendrel.FactorGraph.marginal_eliminate | crates/rules/tests/formalization_lean/factor_graph_tests.rs::marginal_eliminate_on_the_star | plan §1.2 line 2; no paper anchor |
| Tendrel.marginal_eliminate_chain_one_ne | crates/rules/tests/formalization_lean/factor_graph_tests.rs::eliminate_of_a_variable_in_two_scopes | plan §1.2 line 2; no paper anchor |
| Tendrel.toVar_step_chain_zero_one | crates/rules/tests/formalization_lean/sum_product_tests.rs::factor_rule_on_chain_factor_zero | Kschischang, Frey, Loeliger 2001, eq. (6) |
| Tendrel.toVar_step_chain_one_two | crates/rules/tests/formalization_lean/sum_product_tests.rs::factor_rule_on_chain_factor_one | Kschischang, Frey, Loeliger 2001, eq. (6) |
| Tendrel.toFactor_step_chain_one_one | crates/rules/tests/formalization_lean/sum_product_tests.rs::variable_rule_on_chain_variable_one | Kschischang, Frey, Loeliger 2001, eq. (5) |
| Tendrel.toVar_iterate_one_pair_false | crates/rules/tests/formalization_lean/sum_product_tests.rs::one_round_on_the_pair | Kschischang, Frey, Loeliger 2001, eq. (5) and eq. (6) |
| Tendrel.toVar_iterate_one_chain_two | crates/rules/tests/formalization_lean/sum_product_tests.rs::one_round_on_the_chain | Kschischang, Frey, Loeliger 2001, eq. (5) and eq. (6) |
| Tendrel.toVar_iterate_three_chain_two | crates/rules/tests/formalization_lean/sum_product_tests.rs::three_rounds_on_the_chain | Kschischang, Frey, Loeliger 2001, eq. (5) and eq. (6) |
