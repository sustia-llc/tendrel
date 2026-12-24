# THEOREM_MAP

| Lean id | Rust test | anchor |
|---|---|---|
| Tendrel.FactorGraph.marginal_eliminate | crates/rules/tests/formalization_lean/factor_graph_tests.rs::marginal_eliminate_on_the_star | Kschischang, Frey, Loeliger 2001, section II-A (p. 3) |
| Tendrel.marginal_eliminate_chain_one_ne | crates/rules/tests/formalization_lean/factor_graph_tests.rs::eliminate_of_a_variable_in_two_scopes | no paper anchor |
| Tendrel.toVar_step_chain_zero_one | crates/rules/tests/formalization_lean/sum_product_tests.rs::factor_rule_on_chain_factor_zero | Kschischang, Frey, Loeliger 2001, eq. (6) (p. 5) |
| Tendrel.toVar_step_chain_one_two | crates/rules/tests/formalization_lean/sum_product_tests.rs::factor_rule_on_chain_factor_one | Kschischang, Frey, Loeliger 2001, eq. (6) (p. 5) |
| Tendrel.toFactor_step_chain_one_one | crates/rules/tests/formalization_lean/sum_product_tests.rs::variable_rule_on_chain_variable_one | Kschischang, Frey, Loeliger 2001, eq. (5) (p. 5) |
| Tendrel.toVar_iterate_one_pair_false | crates/rules/tests/formalization_lean/sum_product_tests.rs::one_round_on_the_pair | Kschischang, Frey, Loeliger 2001, eq. (6) (p. 5) |
| Tendrel.toVar_iterate_one_chain_two | crates/rules/tests/formalization_lean/sum_product_tests.rs::one_round_on_the_chain | Kschischang, Frey, Loeliger 2001, eq. (6) (p. 5) |
| Tendrel.toVar_iterate_three_chain_two | crates/rules/tests/formalization_lean/sum_product_tests.rs::three_rounds_on_the_chain | Kschischang, Frey, Loeliger 2001, eq. (5) (p. 5) and eq. (6) (p. 5) |
| Tendrel.FactorGraph.belief_iterate_step_eq_marginal | crates/rules/tests/formalization_lean/belief_tests.rs::beliefs_after_rounds_from_a_start_of_sevens | Kschischang, Frey, Loeliger 2001, section II-C (p. 5) |
| Tendrel.FactorGraph.belief_iterate_eq_marginal | crates/rules/tests/formalization_lean/belief_tests.rs::beliefs_after_rounds_on_the_star_and_t3 | Kschischang, Frey, Loeliger 2001, section II-C (p. 5) |
| Tendrel.belief_iterate_chain_eq_marginal | crates/rules/tests/formalization_lean/belief_tests.rs::beliefs_after_rounds_on_the_chain | Kschischang, Frey, Loeliger 2001, section II-C (p. 5) |
| Tendrel.isTree_incidence_chain | crates/rules/tests/formalization_lean/belief_tests.rs::chain_is_a_tree | no paper anchor |
| Tendrel.belief_iterate_one_chain_two_ne | crates/rules/tests/formalization_lean/belief_tests.rs::belief_after_one_round_on_the_chain_with_weights | no paper anchor |
| Tendrel.belief_iterate_apart_zero_ne | crates/rules/tests/formalization_lean/belief_tests.rs::belief_on_apart_with_weights | no paper anchor |
| Tendrel.not_connected_incidence_apart | crates/rules/tests/formalization_lean/belief_tests.rs::apart_is_not_a_tree | no paper anchor |
| Tendrel.belief_iterate_triangle_zero_ne | crates/rules/tests/formalization_lean/cycle_tests.rs::beliefs_after_rounds_on_the_triangle | Kschischang, Frey, Loeliger 2001, section V (p. 13) |
| Tendrel.step_zero_triangle | crates/rules/tests/formalization_lean/cycle_tests.rs::triangle_from_a_start_of_zeros | no paper anchor |
| Tendrel.not_isAcyclic_incidence_triangle | crates/rules/tests/formalization_lean/cycle_tests.rs::triangle_is_not_a_tree | no paper anchor |
| Tendrel.FactorGraph.sum_marginal | crates/rules/tests/formalization_lean/joint_tests.rs::sum_of_each_marginal_is_the_total | no paper anchor |
| Tendrel.FactorGraph.joint_mass | crates/rules/tests/formalization_lean/joint_tests.rs::joint_of_the_chain | no paper anchor |
| Tendrel.total_chain_of_hom | crates/rules/tests/formalization_lean/joint_tests.rs::total_of_the_kernel_chain_is_one | Kschischang, Frey, Loeliger 2001, section III-B, Example 6 (pp. 9–10) |
| Tendrel.joint_chain_of_hom | crates/rules/tests/formalization_lean/joint_tests.rs::joint_of_the_kernel_chain | Kschischang, Frey, Loeliger 2001, section III-B, Example 6 (pp. 9–10) |
| Tendrel.total_chain_one_ne_one | crates/rules/tests/formalization_lean/joint_tests.rs::total_of_the_chain_of_ones | no paper anchor |
| Tendrel.total_chain_zero_eq_zero | crates/rules/tests/formalization_lean/joint_tests.rs::joint_of_a_total_of_zero | no paper anchor |
| Tendrel.FactorGraph.marginal_clamp | crates/rules/tests/formalization_lean/conditional_tests.rs::marginal_with_evidence_is_a_sum_of_the_joint | no paper anchor |
| Tendrel.FactorGraph.isTree_incidence_clamp | crates/rules/tests/formalization_lean/conditional_tests.rs::evidence_on_a_tree_gives_a_tree | no paper anchor |
| Tendrel.FactorGraph.marginal_clamp_div_eq_cond_mass | crates/rules/tests/formalization_lean/conditional_tests.rs::normalized_marginal_with_evidence_is_the_conditional_column | Kschischang, Frey, Loeliger 2001, section III-B, Example 5 (p. 9) |
| Tendrel.FactorGraph.belief_iterate_clamp_div_eq_cond_mass | crates/rules/tests/formalization_lean/conditional_tests.rs::normalized_belief_is_the_conditional_column | Kschischang, Frey, Loeliger 2001, section III-B, Example 5 (p. 9) |
| Tendrel.FactorGraph.belief_iterate_clamp_div_eq_cond_mass_of_isTree | crates/rules/tests/formalization_lean/conditional_tests.rs::normalized_belief_on_a_tree_is_the_conditional_column | Kschischang, Frey, Loeliger 2001, section III-B, Example 5 (p. 9) |
| Tendrel.marginal_clamp_div_ne_cond_mass_pairHalf | crates/rules/tests/formalization_lean/conditional_tests.rs::evidence_of_zero_mass | no paper anchor |
| Tendrel.hasCondDistrib_multivariateGaussian | crates/gaussian/tests/formalization_lean/gaussian_tests.rs::reading_gives_the_conditional_mean_and_covariance | Fritz 2020, Example 11.8 (p. 43) |
| Tendrel.hasCondDistrib_read | crates/gaussian/tests/formalization_lean/gaussian_tests.rs::two_readings_give_the_block_conditional | Fritz 2020, Example 11.8 (p. 43) |
| Tendrel.map_eval_multivariateGaussian_eq_withDensity | crates/gaussian/tests/formalization_lean/gaussian_tests.rs::residuals_and_variances_give_the_block_density | Fritz 2020, section 6 (p. 25) |
