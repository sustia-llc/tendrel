//! The witnesses of the seven belief rows: the beliefs after fixed round counts on the chain, the star and T3, from a start of ones and from a start of sevens, the tree test of the chain and of apart with weights, and two beliefs that are not marginals.

use tendrel_core::Exact;
use tendrel_graph::FactorGraph;
use tendrel_rules::{brute_force_marginal, factor_to_variable};

use crate::common::{Report, apply, belief, chain, fac, ints, q, rounds_from, star, t3, var};
use crate::fixtures::{apart_with_weights, chain_with_weights};

/// The hand marginal of each variable of the chain.
fn chain_marginals() -> [Vec<Exact>; 3] {
    [
        vec![q(319, 210), q(271, 70)],
        vec![q(10, 3), q(72, 35)],
        vec![q(16, 5), q(46, 21)],
    ]
}

/// The hand marginal of each variable of the star.
fn star_marginals() -> [Vec<Exact>; 4] {
    [
        vec![q(32159, 120), q(69277, 180)],
        vec![q(4959, 40), q(4760, 9)],
        vec![q(2743, 72), q(961, 60), q(2395, 4)],
        vec![q(13493, 90), q(60353, 120)],
    ]
}

/// The hand marginal of each variable of T3.
fn t3_marginals() -> [Vec<Exact>; 4] {
    [
        ints(&[402, 1060]),
        ints(&[282, 550, 630]),
        ints(&[419, 1043]),
        ints(&[676, 786]),
    ]
}

/// Adds to `report`, for each variable of `graph`, the comparison of its belief after `n` rounds from `start` with its entry of `expected`. With `against_brute_force`, it also adds the comparison of that belief with `brute_force_marginal`.
fn check_rounds(
    report: &mut Report,
    name: &str,
    graph: &FactorGraph<Exact>,
    start: &Exact,
    n: usize,
    expected: &[Vec<Exact>],
    against_brute_force: bool,
) {
    let beliefs = rounds_from(graph, start, n);
    report.same(
        &format!("{name}, start {start}, {n} rounds, count of beliefs"),
        &beliefs.len(),
        &expected.len(),
    );
    for (variable, hand) in graph.variables().zip(expected) {
        let position = variable.index();
        let observed = beliefs.get(position);
        let what = format!("{name}, start {start}, variable {position}, belief after {n} rounds");
        report.belief(
            &format!("{what}, against the hand marginal"),
            observed,
            hand,
        );
        if against_brute_force {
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
            true,
        );
    }
    for n in [6, 7] {
        check_rounds(
            &mut report,
            "star",
            &g_star,
            &seven,
            n,
            &star_marginals(),
            true,
        );
        check_rounds(&mut report, "T3", &g_t3, &seven, n, &t3_marginals(), true);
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
        check_rounds(
            &mut report,
            "star",
            &g_star,
            &one,
            n,
            &star_marginals(),
            true,
        );
        check_rounds(&mut report, "T3", &g_t3, &one, n, &t3_marginals(), true);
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
        check_rounds(&mut report, "chain", &g, &one, n, &chain_marginals(), false);
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.isTree_incidence_chain
#[test]
fn chain_is_a_tree() -> anyhow::Result<()> {
    let g = chain()?;
    let mut report = Report::default();
    report.same("chain, is_tree", &g.is_tree(), &true);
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
    report.same("apart with weights, is_tree", &g.is_tree(), &false);
    report.finish();
    Ok(())
}
