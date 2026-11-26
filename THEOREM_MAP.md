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
| Tendrel.FactorGraph.belief_iterate_step_eq_marginal | crates/rules/tests/formalization_lean/belief_tests.rs::beliefs_after_rounds_from_a_start_of_sevens | plan §1.2 line 3; no paper anchor |
| Tendrel.FactorGraph.belief_iterate_eq_marginal | crates/rules/tests/formalization_lean/belief_tests.rs::beliefs_after_rounds_on_the_star_and_t3 | plan §1.2 line 3; no paper anchor |
| Tendrel.belief_iterate_chain_eq_marginal | crates/rules/tests/formalization_lean/belief_tests.rs::beliefs_after_rounds_on_the_chain | plan §1.2 line 3; no paper anchor |
| Tendrel.isTree_incidence_chain | crates/rules/tests/formalization_lean/belief_tests.rs::chain_is_a_tree | plan §1.2 line 3; no paper anchor |
| Tendrel.belief_iterate_one_chain_two_ne | crates/rules/tests/formalization_lean/belief_tests.rs::belief_after_one_round_on_the_chain_with_weights | plan §1.2 line 3; no paper anchor |
| Tendrel.belief_iterate_apart_zero_ne | crates/rules/tests/formalization_lean/belief_tests.rs::belief_on_apart_with_weights | plan §1.2 line 3; no paper anchor |
| Tendrel.not_connected_incidence_apart | crates/rules/tests/formalization_lean/belief_tests.rs::apart_is_not_a_tree | plan §1.2 line 3; no paper anchor |
| Tendrel.belief_iterate_triangle_zero_ne | crates/rules/tests/formalization_lean/cycle_tests.rs::beliefs_after_rounds_on_the_triangle | plan §1.2 line 4; no paper anchor |
| Tendrel.step_zero_triangle | crates/rules/tests/formalization_lean/cycle_tests.rs::triangle_from_a_start_of_zeros | plan §1.2 line 4; no paper anchor |
| Tendrel.not_isAcyclic_incidence_triangle | crates/rules/tests/formalization_lean/cycle_tests.rs::triangle_is_not_a_tree | plan §1.2 line 4; no paper anchor |
