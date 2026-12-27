//! The belief at a variable against the marginal, with `==` on `Exact`: the belief in level order on the star, the chain and T3, with the twelve messages of T3, and the first round count at which each belief is the marginal, from a start of ones and from a start of sevens, and the beliefs of the chain after 4 and 5 rounds from a start of zeros.

use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, VarId};
use tendrel_rules::{brute_force_marginal, factor_to_variable, variable_to_factor};

mod common;

use common::{
    Belief, Report, Rule, apply, belief, chain, chain_marginals, fac, ints, q, rounds_from, star,
    star_marginals, t3, t3_marginals, var,
};

/// Adds to `report` the comparison of the count of cardinalities of `graph` and of the count of entries of `beliefs`, each with the count of entries of `expected`. For each position of `expected`, it adds the comparison of the entry of `beliefs` at that position with the entry of `expected`, the comparison of the position of the identifier that `variables()` of `graph` yields at that position with the position, and, with such an identifier, the comparison of the entry of `beliefs` with `brute_force_marginal`.
fn check_beliefs(
    report: &mut Report,
    name: &str,
    graph: &FactorGraph<Exact>,
    beliefs: &[Belief],
    expected: &[Vec<Exact>],
) {
    report.same(
        &format!("{name}, count of variables"),
        &graph.cardinalities().len(),
        &expected.len(),
    );
    report.same(
        &format!("{name}, count of beliefs"),
        &beliefs.len(),
        &expected.len(),
    );
    for (position, hand) in expected.iter().enumerate() {
        let observed = beliefs.get(position);
        report.belief(
            &format!("{name}, variable {position}, belief against the hand marginal"),
            observed,
            hand,
        );
        let variable = graph.variables().nth(position);
        report.same(
            &format!("{name}, variable {position}, position of the identifier from `variables()`"),
            &variable.map(VarId::index),
            &Some(position),
        );
        if let Some(variable) = variable {
            report.belief_is_marginal(
                &format!("{name}, variable {position}, belief against brute force"),
                observed,
                &brute_force_marginal(graph, variable),
            );
        }
    }
}

/// For each position of the cardinalities of `graph`, adds to `report` the comparison of the position of the identifier that `variables()` yields at that position with the position. A position with no identifier has no marginal, and its belief counts as not equal. Adds the comparison of `expected_first` with the first round count, from 0 to `last`, at which the belief from `start` at each position is `==` to `brute_force_marginal`. It adds one line for each later round count up to `last` at which a belief is not equal. With no such first round count, it adds the comparison of each belief after `last` rounds with the marginal of its position.
fn check_first_equal_round(
    report: &mut Report,
    name: &str,
    graph: &FactorGraph<Exact>,
    start: &Exact,
    last: usize,
    expected_first: usize,
) {
    let mut marginals: Vec<Option<Rule>> = Vec::new();
    for position in 0..graph.cardinalities().len() {
        let variable = graph.variables().nth(position);
        report.same(
            &format!(
                "{name}, start {start}, variable {position}, position of the identifier from `variables()`"
            ),
            &variable.map(VarId::index),
            &Some(position),
        );
        marginals.push(variable.map(|variable| brute_force_marginal(graph, variable)));
    }
    let mut first: Option<usize> = None;
    for n in 0..=last {
        let beliefs = rounds_from(graph, start, n);
        let unequal: Vec<usize> = (0..marginals.len())
            .filter(|&position| {
                !matches!(
                    (beliefs.get(position), marginals.get(position)),
                    (Some(Ok(observed)), Some(Some(Ok(marginal)))) if observed == marginal
                )
            })
            .collect();
        if unequal.is_empty() {
            first = first.or(Some(n));
        } else if let Some(earlier) = first {
            report.same(
                &format!(
                    "{name}, start {start}, round {n}, the variables with a belief that is not the marginal, after the first equal round {earlier}"
                ),
                &unequal,
                &Vec::new(),
            );
        }
    }
    report.same(
        &format!("{name}, start {start}, first round with each belief == brute force"),
        &first,
        &Some(expected_first),
    );
    if first.is_none() {
        let beliefs = rounds_from(graph, start, last);
        for (position, marginal) in marginals.iter().enumerate() {
            if let Some(marginal) = marginal {
                report.belief_is_marginal(
                    &format!(
                        "{name}, start {start}, variable {position}, belief after {last} rounds"
                    ),
                    beliefs.get(position),
                    marginal,
                );
            }
        }
    }
}

#[test]
fn star_beliefs() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let (v0, v1, v2, v3) = (var(&g, 0)?, var(&g, 1)?, var(&g, 2)?, var(&g, 3)?);
    let (f0, f1, f2) = (fac(&g, 0)?, fac(&g, 1)?, fac(&g, 2)?);
    let v0_f0 = apply(&[], |m| variable_to_factor(&g, &gi, v0, f0, m));
    let v2_f1 = apply(&[], |m| variable_to_factor(&g, &gi, v2, f1, m));
    let v3_f2 = apply(&[], |m| variable_to_factor(&g, &gi, v3, f2, m));
    let f0_v1 = apply(&[&v0_f0], |m| factor_to_variable(&g, f0, v1, m));
    let f1_v1 = apply(&[&v2_f1], |m| factor_to_variable(&g, f1, v1, m));
    let f2_v1 = apply(&[&v3_f2], |m| factor_to_variable(&g, f2, v1, m));
    let v1_f0 = apply(&[&f1_v1, &f2_v1], |m| {
        variable_to_factor(&g, &gi, v1, f0, m)
    });
    let v1_f1 = apply(&[&f0_v1, &f2_v1], |m| {
        variable_to_factor(&g, &gi, v1, f1, m)
    });
    let v1_f2 = apply(&[&f0_v1, &f1_v1], |m| {
        variable_to_factor(&g, &gi, v1, f2, m)
    });
    let f0_v0 = apply(&[&v1_f0], |m| factor_to_variable(&g, f0, v0, m));
    let f1_v2 = apply(&[&v1_f1], |m| factor_to_variable(&g, f1, v2, m));
    let f2_v3 = apply(&[&v1_f2], |m| factor_to_variable(&g, f2, v3, m));
    let beliefs = [
        belief(&g, 0, &[("f0→v0", &f0_v0)]),
        belief(
            &g,
            1,
            &[("f0→v1", &f0_v1), ("f1→v1", &f1_v1), ("f2→v1", &f2_v1)],
        ),
        belief(&g, 2, &[("f1→v2", &f1_v2)]),
        belief(&g, 3, &[("f2→v3", &f2_v3)]),
    ];
    let mut report = Report::default();
    check_beliefs(&mut report, "star", &g, &beliefs, &star_marginals());
    report.finish();
    Ok(())
}

#[test]
fn chain_beliefs() -> anyhow::Result<()> {
    let g = chain()?;
    let gi = g.incidence()?;
    let (v0, v1, v2) = (var(&g, 0)?, var(&g, 1)?, var(&g, 2)?);
    let (f0, f1) = (fac(&g, 0)?, fac(&g, 1)?);
    let v0_f0 = apply(&[], |m| variable_to_factor(&g, &gi, v0, f0, m));
    let v2_f1 = apply(&[], |m| variable_to_factor(&g, &gi, v2, f1, m));
    let f0_v1 = apply(&[&v0_f0], |m| factor_to_variable(&g, f0, v1, m));
    let f1_v1 = apply(&[&v2_f1], |m| factor_to_variable(&g, f1, v1, m));
    let v1_f0 = apply(&[&f1_v1], |m| variable_to_factor(&g, &gi, v1, f0, m));
    let v1_f1 = apply(&[&f0_v1], |m| variable_to_factor(&g, &gi, v1, f1, m));
    let f0_v0 = apply(&[&v1_f0], |m| factor_to_variable(&g, f0, v0, m));
    let f1_v2 = apply(&[&v1_f1], |m| factor_to_variable(&g, f1, v2, m));
    let beliefs = [
        belief(&g, 0, &[("f0→v0", &f0_v0)]),
        belief(&g, 1, &[("f0→v1", &f0_v1), ("f1→v1", &f1_v1)]),
        belief(&g, 2, &[("f1→v2", &f1_v2)]),
    ];
    let mut report = Report::default();
    check_beliefs(&mut report, "chain", &g, &beliefs, &chain_marginals());
    report.finish();
    Ok(())
}

#[test]
fn t3_beliefs() -> anyhow::Result<()> {
    let g = t3()?;
    let gi = g.incidence()?;
    let (v0, v1, v2, v3) = (var(&g, 0)?, var(&g, 1)?, var(&g, 2)?, var(&g, 3)?);
    let (f0, f1, f2) = (fac(&g, 0)?, fac(&g, 1)?, fac(&g, 2)?);
    let mut report = Report::default();
    let v2_f0 = report.call("T3, v2→f0", &[], &ints(&[1, 1]), |m| {
        variable_to_factor(&g, &gi, v2, f0, m)
    });
    let v3_f1 = report.call("T3, v3→f1", &[], &ints(&[1, 1]), |m| {
        variable_to_factor(&g, &gi, v3, f1, m)
    });
    let f2_v0 = report.call("T3, f2→v0", &[], &ints(&[3, 5]), |m| {
        factor_to_variable(&g, f2, v0, m)
    });
    let v0_f0 = report.call("T3, v0→f0", &[("f2→v0", &f2_v0)], &ints(&[3, 5]), |m| {
        variable_to_factor(&g, &gi, v0, f0, m)
    });
    let f1_v1 = report.call(
        "T3, f1→v1",
        &[("v3→f1", &v3_f1)],
        &ints(&[3, 5, 5]),
        |m| factor_to_variable(&g, f1, v1, m),
    );
    let v1_f0 = report.call(
        "T3, v1→f0",
        &[("f1→v1", &f1_v1)],
        &ints(&[3, 5, 5]),
        |m| variable_to_factor(&g, &gi, v1, f0, m),
    );
    let f0_v1 = report.call(
        "T3, f0→v1",
        &[("v2→f0", &v2_f0), ("v0→f0", &v0_f0)],
        &ints(&[94, 110, 126]),
        |m| factor_to_variable(&g, f0, v1, m),
    );
    let v1_f1 = report.call(
        "T3, v1→f1",
        &[("f0→v1", &f0_v1)],
        &ints(&[94, 110, 126]),
        |m| variable_to_factor(&g, &gi, v1, f1, m),
    );
    let f0_v0 = report.call(
        "T3, f0→v0",
        &[("v2→f0", &v2_f0), ("v1→f0", &v1_f0)],
        &ints(&[134, 212]),
        |m| factor_to_variable(&g, f0, v0, m),
    );
    let f0_v2 = report.call(
        "T3, f0→v2",
        &[("v0→f0", &v0_f0), ("v1→f0", &v1_f0)],
        &ints(&[419, 1043]),
        |m| factor_to_variable(&g, f0, v2, m),
    );
    let f1_v3 = report.call(
        "T3, f1→v3",
        &[("v1→f1", &v1_f1)],
        &ints(&[676, 786]),
        |m| factor_to_variable(&g, f1, v3, m),
    );
    report.call(
        "T3, v0→f2",
        &[("f0→v0", &f0_v0)],
        &ints(&[134, 212]),
        |m| variable_to_factor(&g, &gi, v0, f2, m),
    );
    let beliefs = [
        belief(&g, 0, &[("f0→v0", &f0_v0), ("f2→v0", &f2_v0)]),
        belief(&g, 1, &[("f0→v1", &f0_v1), ("f1→v1", &f1_v1)]),
        belief(&g, 2, &[("f0→v2", &f0_v2)]),
        belief(&g, 3, &[("f1→v3", &f1_v3)]),
    ];
    check_beliefs(&mut report, "T3", &g, &beliefs, &t3_marginals());
    report.finish();
    Ok(())
}

#[test]
fn rounds_until_marginal() -> anyhow::Result<()> {
    let one = q(1, 1);
    let (g_chain, g_star, g_t3) = (chain()?, star()?, t3()?);
    let mut report = Report::default();
    check_first_equal_round(&mut report, "chain", &g_chain, &one, 7, 3);
    check_first_equal_round(&mut report, "star", &g_star, &one, 10, 3);
    check_first_equal_round(&mut report, "T3", &g_t3, &one, 10, 5);
    report.belief(
        "chain, start 1, variable 2, belief after 2 rounds",
        rounds_from(&g_chain, &one, 2).get(2),
        &[q(7, 10), q(10, 21)],
    );
    report.belief(
        "star, start 1, variable 0, belief after 2 rounds",
        rounds_from(&g_star, &one, 2).first(),
        &ints(&[4, 6]),
    );
    report.belief(
        "T3, start 1, variable 3, belief after 4 rounds",
        rounds_from(&g_t3, &one, 4).get(3),
        &ints(&[160, 186]),
    );
    report.finish();
    Ok(())
}

#[test]
fn rounds_from_a_start_of_sevens() -> anyhow::Result<()> {
    let seven = q(7, 1);
    let (g_chain, g_star, g_t3) = (chain()?, star()?, t3()?);
    let mut report = Report::default();
    check_first_equal_round(&mut report, "chain", &g_chain, &seven, 7, 4);
    check_first_equal_round(&mut report, "star", &g_star, &seven, 10, 4);
    check_first_equal_round(&mut report, "T3", &g_t3, &seven, 10, 5);
    report.belief(
        "chain, start 7, variable 2, belief after 3 rounds",
        rounds_from(&g_chain, &seven, 3).get(2),
        &[q(112, 5), q(46, 3)],
    );
    report.finish();
    Ok(())
}

#[test]
fn chain_from_a_start_of_zeros() -> anyhow::Result<()> {
    let g = chain()?;
    let zero = q(0, 1);
    let marginals = chain_marginals();
    let mut report = Report::default();
    for n in [4usize, 5] {
        let beliefs = rounds_from(&g, &zero, n);
        report.same(
            &format!("chain, start 0, count of beliefs after {n} rounds"),
            &beliefs.len(),
            &3,
        );
        for (variable, expected) in marginals.iter().enumerate() {
            report.belief(
                &format!("chain, start 0, variable {variable}, belief after {n} rounds"),
                beliefs.get(variable),
                expected,
            );
        }
    }
    report.finish();
    Ok(())
}
