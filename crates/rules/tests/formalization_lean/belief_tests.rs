//! The witnesses of the seven belief rows: the beliefs after fixed round counts on the chain, the star and T3, from a start of ones and from a start of sevens, the tree test of the chain and of apart with weights, and two beliefs that are not marginals.

use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, VarId};
use tendrel_rules::{brute_force_marginal, factor_to_variable};

use crate::common::{
    Report, apply, belief, chain, chain_marginals, fac, ints, q, rounds_from, star, star_marginals,
    t3, t3_marginals, var,
};
use crate::fixtures::{apart_with_weights, chain_with_weights};

/// Adds to `report` the comparison of the count of beliefs after `n` rounds from `start` on `graph` with the count of entries of `expected`. For each position of `expected`, it adds the comparison of the belief at that position with the entry of `expected`, the comparison of the position of the identifier that `variables()` of `graph` yields at that position with the position, and, with such an identifier, the comparison of the belief with `brute_force_marginal`.
fn check_rounds(
    report: &mut Report,
    name: &str,
    graph: &FactorGraph<Exact>,
    start: &Exact,
    n: usize,
    expected: &[Vec<Exact>],
) {
    let beliefs = rounds_from(graph, start, n);
    report.same(
        &format!("{name}, start {start}, {n} rounds, count of beliefs"),
        &beliefs.len(),
        &expected.len(),
    );
    for (position, hand) in expected.iter().enumerate() {
        let observed = beliefs.get(position);
        let what = format!("{name}, start {start}, variable {position}, belief after {n} rounds");
        report.belief(
            &format!("{what}, against the hand marginal"),
            observed,
            hand,
        );
        let variable = graph.variables().nth(position);
        report.same(
            &format!(
                "{name}, start {start}, variable {position}, {n} rounds, position of the identifier from `variables()`"
            ),
            &variable.map(VarId::index),
            &Some(position),
        );
        if let Some(variable) = variable {
            report.belief_is_marginal(
                &format!("{what}, against brute force"),
                observed,
                &brute_force_marginal(graph, variable),
            );
        }
    }
}

/// THEOREM_MAP: Tendrel.FactorGraph.belief_iterate_step_eq_marginal
#[test]
fn beliefs_after_rounds_from_a_start_of_sevens() -> anyhow::Result<()> {
    let seven = q(7, 1);
    let (g_chain, g_star, g_t3) = (chain()?, star()?, t3()?);
    let mut report = Report::default();
    for n in [4, 5] {
        check_rounds(
            &mut report,
            "chain",
            &g_chain,
            &seven,
            n,
            &chain_marginals(),
        );
    }
    for n in [6, 7] {
        check_rounds(&mut report, "star", &g_star, &seven, n, &star_marginals());
        check_rounds(&mut report, "T3", &g_t3, &seven, n, &t3_marginals());
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.FactorGraph.belief_iterate_eq_marginal
#[test]
fn beliefs_after_rounds_on_the_star_and_t3() -> anyhow::Result<()> {
    let one = q(1, 1);
    let (g_star, g_t3) = (star()?, t3()?);
    let mut report = Report::default();
    for n in [6, 7] {
        check_rounds(&mut report, "star", &g_star, &one, n, &star_marginals());
        check_rounds(&mut report, "T3", &g_t3, &one, n, &t3_marginals());
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.belief_iterate_chain_eq_marginal
#[test]
fn beliefs_after_rounds_on_the_chain() -> anyhow::Result<()> {
    let one = q(1, 1);
    let g = chain()?;
    let mut report = Report::default();
    for n in [4, 5] {
        check_rounds(&mut report, "chain", &g, &one, n, &chain_marginals());
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.isTree_incidence_chain
#[test]
fn chain_is_a_tree() -> anyhow::Result<()> {
    let g = chain()?;
    let mut report = Report::default();
    report.same("chain, is_tree", &g.is_tree(), &Ok(true));
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.belief_iterate_one_chain_two_ne
#[test]
fn belief_after_one_round_on_the_chain_with_weights() -> anyhow::Result<()> {
    let g = chain_with_weights()?;
    let v2 = var(&g, 2)?;
    let mut report = Report::default();
    report.belief(
        "chain with weights, variable 2, belief after 1 round",
        rounds_from(&g, &q(1, 1), 1).get(2),
        &ints(&[2, 4]),
    );
    report.value(
        "chain with weights, variable 2, brute_force_marginal",
        &brute_force_marginal(&g, v2),
        &ints(&[4, 8]),
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.belief_iterate_apart_zero_ne
#[test]
fn belief_on_apart_with_weights() -> anyhow::Result<()> {
    let g = apart_with_weights()?;
    let (v0, f0) = (var(&g, 0)?, fac(&g, 0)?);
    let mut report = Report::default();
    let f0_v0 = apply(&[], |incoming| factor_to_variable(&g, f0, v0, incoming));
    report.belief(
        "apart with weights, variable 0, belief in level order",
        Some(&belief(&g, 0, &[("f0→v0", &f0_v0)])),
        &ints(&[1, 1]),
    );
    report.belief(
        "apart with weights, start 1, variable 0, belief after 0 rounds, the product of the start messages with no call of a message rule",
        rounds_from(&g, &q(1, 1), 0).first(),
        &ints(&[1, 1]),
    );
    for n in [1, 2, 5] {
        report.belief(
            &format!("apart with weights, start 1, variable 0, belief after {n} rounds"),
            rounds_from(&g, &q(1, 1), n).first(),
            &ints(&[1, 1]),
        );
    }
    report.value(
        "apart with weights, variable 0, brute_force_marginal",
        &brute_force_marginal(&g, v0),
        &ints(&[3, 3]),
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.not_connected_incidence_apart
#[test]
fn apart_is_not_a_tree() -> anyhow::Result<()> {
    let g = apart_with_weights()?;
    let mut report = Report::default();
    report.same("apart with weights, is_tree", &g.is_tree(), &Ok(false));
    report.finish();
    Ok(())
}
