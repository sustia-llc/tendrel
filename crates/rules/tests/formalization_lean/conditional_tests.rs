//! The witnesses of the six conditional rows, and one test with no row. The evidence `y` at the variable `e` of a graph is one more factor, from `clamped`. A row of a sweep is an evidence variable `e`, a value `y` whose entry of `brute_force_marginal` at `e` is not 0, and a variable `v`, and each sweep holds its count of rows. `marginal_with_evidence_is_a_sum_of_the_joint` holds, on the chain and T3, for each `e`, each value `y` and each `v`, `brute_force_marginal` at `v` of the graph with evidence against the sums of the entries of `brute_force_joint` at the assignments with `y` at `e`, and one row of the chain against hand values. `evidence_on_a_tree_gives_a_tree` holds `is_tree` of the chain, T3, the pair and the pair with a zero row, and of each of them with each evidence, against `Ok(true)`. `normalized_marginal_with_evidence_is_the_conditional_column` holds, on the chain, T3 and the triangle K, for each row, `normalize` of `brute_force_marginal` at `v` of the graph with evidence against `brute_force_conditional`, and both against three rows of hand values on the chain. `normalized_belief_is_the_conditional_column` holds, for the three rows of hand values on the chain, `normalize` of the belief at `v` after 5 rounds from a start of ones on the graph with evidence, and `brute_force_conditional`. It also holds the two against each other for each row, on the 18 rows of the chain after 5 rounds and on the 36 rows of T3 after 7 rounds, and `is_tree` of the graph with evidence against `Ok(true)`. `normalized_belief_on_a_tree_is_the_conditional_column` holds, on the chain, T3 and the pair, `is_tree` of the graph against `Ok(true)`, the count of its variables and its factors against a hand count, and for each row, `normalize` of the belief at `v` after that count of rounds on the graph with evidence against `brute_force_conditional`. `evidence_of_zero_mass` holds, on the pair with a zero row with the evidence 1 at variable 0: `brute_force_joint` and its sum, the marginal of variable 0, the marginal and the belief after 3 rounds at variable 1 of the graph with evidence, which are `[0, 0]`, `normalize` of each, which is `ZeroSum`, and `brute_force_conditional`, which is `[1/2, 1/2]`. `evidence_of_zero_mass_on_the_chain` has no row: it holds, on the chain with a zero row with the evidence 1 at variable 0, the marginal of variable 0, the belief at each variable after 5 rounds, which is `[0, 0]`, `normalize` of the belief at variable 2, which is `ZeroSum`, and `brute_force_conditional` at variable 2, which is `[1/2, 1/2]`.

use tendrel_core::{Exact, Semiring};
use tendrel_graph::{FactorGraph, VarId};
use tendrel_rules::{
    RulesError, brute_force_conditional, brute_force_joint, brute_force_marginal, normalize,
};

use crate::common::{Belief, Report, chain, ints, q, rounds_from, t3, var};
use crate::fixtures::{chain_with_a_zero_row, clamped, pair, pair_half, sum_of, triangle_k};

/// The identifier that `variables()` of `graph` yields at `position`, or a text that says that there is none.
fn id_at(graph: &FactorGraph<Exact>, position: usize) -> Result<VarId, String> {
    graph.variables().nth(position).ok_or_else(|| {
        format!("`variables()` of the graph yields no identifier for the variable {position}")
    })
}

/// `brute_force_marginal` at the variable at the position `v` of `graph` with the evidence `y` at `e`. It is `Err` of a text when `clamped` is `Err`, when the graph with evidence has no identifier at `v`, and when `brute_force_marginal` is `Err`.
fn clamped_marginal(graph: &FactorGraph<Exact>, e: usize, y: usize, v: usize) -> Belief {
    let with_evidence =
        clamped(graph, e, y).map_err(|error| format!("clamped is Err({error:#})"))?;
    brute_force_marginal(&with_evidence, id_at(&with_evidence, v)?)
        .map_err(|error| format!("brute_force_marginal is Err({error:?})"))
}

/// The belief at the variable at the position `v` of `graph` with the evidence `y` at `e`, after `n` rounds from a start of ones: the entry `v` of `rounds_from` on `clamped`. It is `Err` of a text when `clamped` is `Err`, and when `rounds_from` gives no entry `v`.
fn clamped_belief(graph: &FactorGraph<Exact>, e: usize, y: usize, v: usize, n: usize) -> Belief {
    let with_evidence =
        clamped(graph, e, y).map_err(|error| format!("clamped is Err({error:#})"))?;
    rounds_from(&with_evidence, &q(1, 1), n)
        .into_iter()
        .nth(v)
        .unwrap_or_else(|| {
            Err(format!(
                "the list of beliefs has no entry for the variable {v}"
            ))
        })
}

/// The `Ok` value of `is_tree` of `graph` with the evidence `y` at `e`, or the text of the `Err` of `clamped` or of `is_tree`.
fn clamped_is_tree(graph: &FactorGraph<Exact>, e: usize, y: usize) -> Result<bool, String> {
    clamped(graph, e, y)
        .map_err(|error| format!("clamped is Err({error:#})"))?
        .is_tree()
        .map_err(|error| format!("is_tree is Err({error:?})"))
}

/// `brute_force_conditional` of `graph` for the evidence `y` at the variable at the position `e` and the variable at the position `v`. It is `Err` of a text when `graph` has no identifier at one of the two positions, and when `brute_force_conditional` is `Err`.
fn conditional_of(graph: &FactorGraph<Exact>, e: usize, y: usize, v: usize) -> Belief {
    brute_force_conditional(graph, id_at(graph, e)?, y, id_at(graph, v)?)
        .map_err(|error| format!("brute_force_conditional is Err({error:?})"))
}

/// The rows of a sweep on `graph`: each `(e, y, v)` where `e` is a variable position, `y` is a value of that variable whose entry of `brute_force_marginal` of `graph` at `e` is not 0, and `v` is a variable position, which is not `e` when `with_equal` is `false`. It is `Err` of a text when `graph` has no identifier at a position, and when `brute_force_marginal` is `Err`.
fn rows_of(
    graph: &FactorGraph<Exact>,
    with_equal: bool,
) -> Result<Vec<(usize, usize, usize)>, String> {
    let count = graph.cardinalities().len();
    let mut rows = Vec::new();
    for e in 0..count {
        let masses = brute_force_marginal(graph, id_at(graph, e)?)
            .map_err(|error| format!("brute_force_marginal is Err({error:?})"))?;
        for (y, mass) in masses.iter().enumerate() {
            if *mass == <Exact as Semiring>::zero() {
                continue;
            }
            rows.extend(
                (0..count)
                    .filter(|&v| with_equal || v != e)
                    .map(|v| (e, y, v)),
            );
        }
    }
    Ok(rows)
}

/// Adds one line to `report` when the count of `rows` is not `Ok` of `expected`.
fn check_row_count(
    report: &mut Report,
    name: &str,
    rows: &Result<Vec<(usize, usize, usize)>, String>,
    expected: usize,
) {
    report.same(
        &format!("{name}, count of rows"),
        &rows.as_ref().map(Vec::len),
        &Ok(expected),
    );
}

/// Adds one line to `report` when `values` is `Err`, and when `normalize` of its entries is not `Ok` of `expected`.
fn check_normalized(report: &mut Report, what: &str, values: &Belief, expected: &[Exact]) {
    match values {
        Ok(entries) => report.value(&format!("{what}, normalize"), &normalize(entries), expected),
        Err(_) => report.values(what, values, expected),
    }
}

/// Adds one line to `report` when `brute_force_conditional` of `graph` for `e`, `y` and `v` is `Err`, when `values` is `Err`, and when `normalize` of the entries of `values` is not `Ok` of the entries of `brute_force_conditional`.
fn check_against_the_conditional(
    report: &mut Report,
    what: &str,
    values: &Belief,
    graph: &FactorGraph<Exact>,
    (e, y, v): (usize, usize, usize),
) {
    match conditional_of(graph, e, y, v) {
        Ok(column) => check_normalized(
            report,
            &format!("{what}, against brute_force_conditional"),
            values,
            &column,
        ),
        Err(reason) => report.same(
            &format!("{what}, brute_force_conditional"),
            &Err(reason),
            &Ok("a column"),
        ),
    }
}

/// The sums of the entries of `joint` at the assignments of `cardinalities` with the value `y` at the position `e`, with one entry for each value `x` of the variable at the position `v`: entry `x` is the sum over the assignments with `x` at `v`. Assignment `i` holds the digits of `i` in `cardinalities`, where the last variable changes fastest. `e` and `v` are positions of `cardinalities`, and no cardinality is 0.
fn sums_with_evidence(
    joint: &[Exact],
    cardinalities: &[usize],
    e: usize,
    y: usize,
    v: usize,
) -> Vec<Exact> {
    let digit = |index: usize, position: usize| {
        let stride: usize = cardinalities[position + 1..].iter().product();
        (index / stride) % cardinalities[position]
    };
    (0..cardinalities[v])
        .map(|x| {
            joint
                .iter()
                .enumerate()
                .filter(|&(index, _)| digit(index, v) == x && digit(index, e) == y)
                .fold(<Exact as Semiring>::zero(), |sum, (_, entry)| {
                    Semiring::add(&sum, entry)
                })
        })
        .collect()
}

/// The three rows of hand values on the chain: the name of the row, `e`, `y`, `v`, and `normalize` of the belief at `v` with the evidence `y` at `e`.
fn hand_rows() -> [(&'static str, usize, usize, usize, Vec<Exact>); 3] {
    [
        ("H1", 0, 0, 2, vec![q(189, 319), q(130, 319)]),
        ("H2", 2, 1, 0, vec![q(13, 46), q(33, 46)]),
        ("H3", 2, 1, 1, vec![q(14, 23), q(9, 23)]),
    ]
}

/// THEOREM_MAP: Tendrel.FactorGraph.marginal_clamp
#[test]
fn marginal_with_evidence_is_a_sum_of_the_joint() -> anyhow::Result<()> {
    let g = chain()?;
    let g_t3 = t3()?;
    let mut report = Report::default();
    report.values(
        "chain, evidence 0 at variable 0, variable 2, brute_force_marginal",
        &clamped_marginal(&g, 0, 0, 2),
        &[q(9, 10), q(13, 21)],
    );
    for (name, graph, expected_rows) in [("chain", &g, 18usize), ("T3", &g_t3, 36)] {
        let cardinalities = graph.cardinalities();
        let joint = match brute_force_joint(graph) {
            Ok(joint) => joint,
            Err(error) => {
                report.same(
                    &format!("{name}, brute_force_joint"),
                    &Err(error),
                    &Ok("a joint"),
                );
                continue;
            }
        };
        let mut rows = 0usize;
        for (e, &cardinality) in cardinalities.iter().enumerate() {
            for y in 0..cardinality {
                for v in 0..cardinalities.len() {
                    rows += 1;
                    report.values(
                        &format!(
                            "{name}, evidence {y} at variable {e}, variable {v}, brute_force_marginal, against the sums of brute_force_joint"
                        ),
                        &clamped_marginal(graph, e, y, v),
                        &sums_with_evidence(&joint, cardinalities, e, y, v),
                    );
                }
            }
        }
        report.same(&format!("{name}, count of rows"), &rows, &expected_rows);
    }
    report.values(
        "chain, evidence 0 at variable 0, variable 2, the sums of brute_force_joint",
        &brute_force_joint(&g)
            .map(|joint| sums_with_evidence(&joint, g.cardinalities(), 0, 0, 2))
            .map_err(|error| format!("brute_force_joint is Err({error:?})")),
        &[q(9, 10), q(13, 21)],
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.FactorGraph.isTree_incidence_clamp
#[test]
fn evidence_on_a_tree_gives_a_tree() -> anyhow::Result<()> {
    let fixtures = [
        ("chain", chain()?, 6usize),
        ("T3", t3()?, 9),
        ("pair", pair()?, 5),
        ("pair with a zero row", pair_half()?, 4),
    ];
    let mut report = Report::default();
    for (name, graph, expected_rows) in &fixtures {
        report.same(&format!("{name}, is_tree"), &graph.is_tree(), &Ok(true));
        let mut rows = 0usize;
        for (e, &cardinality) in graph.cardinalities().iter().enumerate() {
            for y in 0..cardinality {
                rows += 1;
                report.same(
                    &format!("{name}, evidence {y} at variable {e}, is_tree"),
                    &clamped_is_tree(graph, e, y),
                    &Ok(true),
                );
            }
        }
        report.same(&format!("{name}, count of rows"), &rows, expected_rows);
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.FactorGraph.marginal_clamp_div_eq_cond_mass
#[test]
fn normalized_marginal_with_evidence_is_the_conditional_column() -> anyhow::Result<()> {
    let g = chain()?;
    let fixtures = [
        ("chain", chain()?, 18usize),
        ("T3", t3()?, 36),
        ("triangle K", triangle_k()?, 18),
    ];
    let mut report = Report::default();
    for (row, e, y, v, hand) in &hand_rows() {
        let what = format!("chain, row {row}, evidence {y} at variable {e}, variable {v}");
        check_normalized(
            &mut report,
            &format!("{what}, brute_force_marginal"),
            &clamped_marginal(&g, *e, *y, *v),
            hand,
        );
        report.values(
            &format!("{what}, brute_force_conditional"),
            &conditional_of(&g, *e, *y, *v),
            hand,
        );
    }
    for (name, graph, expected_rows) in &fixtures {
        let rows = rows_of(graph, true);
        check_row_count(&mut report, name, &rows, *expected_rows);
        for &(e, y, v) in rows.iter().flatten() {
            check_against_the_conditional(
                &mut report,
                &format!(
                    "{name}, evidence {y} at variable {e}, variable {v}, brute_force_marginal"
                ),
                &clamped_marginal(graph, e, y, v),
                graph,
                (e, y, v),
            );
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.FactorGraph.belief_iterate_clamp_div_eq_cond_mass
#[test]
fn normalized_belief_is_the_conditional_column() -> anyhow::Result<()> {
    let g = chain()?;
    let fixtures = [("chain", chain()?, 5usize, 18usize), ("T3", t3()?, 7, 36)];
    let mut report = Report::default();
    for (row, e, y, v, hand) in &hand_rows() {
        let what = format!("chain, row {row}, evidence {y} at variable {e}, variable {v}");
        report.same(
            &format!("{what}, is_tree of the graph with evidence"),
            &clamped_is_tree(&g, *e, *y),
            &Ok(true),
        );
        check_normalized(
            &mut report,
            &format!("{what}, belief after 5 rounds"),
            &clamped_belief(&g, *e, *y, *v, 5),
            hand,
        );
        report.values(
            &format!("{what}, brute_force_conditional"),
            &conditional_of(&g, *e, *y, *v),
            hand,
        );
    }
    for (name, graph, n, expected_rows) in &fixtures {
        let rows = rows_of(graph, true);
        check_row_count(&mut report, name, &rows, *expected_rows);
        for &(e, y, v) in rows.iter().flatten() {
            let what = format!("{name}, evidence {y} at variable {e}, variable {v}");
            report.same(
                &format!("{what}, is_tree of the graph with evidence"),
                &clamped_is_tree(graph, e, y),
                &Ok(true),
            );
            check_against_the_conditional(
                &mut report,
                &format!("{what}, belief after {n} rounds"),
                &clamped_belief(graph, e, y, v, *n),
                graph,
                (e, y, v),
            );
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.FactorGraph.belief_iterate_clamp_div_eq_cond_mass_of_isTree
#[test]
fn normalized_belief_on_a_tree_is_the_conditional_column() -> anyhow::Result<()> {
    let fixtures = [
        ("chain", chain()?, 5usize, 18usize),
        ("T3", t3()?, 7, 36),
        ("pair", pair()?, 3, 10),
    ];
    let mut report = Report::default();
    for (name, graph, expected_n, expected_rows) in &fixtures {
        report.same(&format!("{name}, is_tree"), &graph.is_tree(), &Ok(true));
        let n = graph.cardinalities().len() + graph.factor_count();
        report.same(
            &format!("{name}, count of the variables and the factors"),
            &n,
            expected_n,
        );
        let rows = rows_of(graph, true);
        check_row_count(&mut report, name, &rows, *expected_rows);
        for &(e, y, v) in rows.iter().flatten() {
            check_against_the_conditional(
                &mut report,
                &format!(
                    "{name}, evidence {y} at variable {e}, variable {v}, belief after {n} rounds"
                ),
                &clamped_belief(graph, e, y, v, n),
                graph,
                (e, y, v),
            );
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.marginal_clamp_div_ne_cond_mass_pairHalf
#[test]
fn evidence_of_zero_mass() -> anyhow::Result<()> {
    let g = pair_half()?;
    let v0 = var(&g, 0)?;
    let name = "pair with a zero row";
    let evidence = "evidence 1 at variable 0, variable 1";
    let mut report = Report::default();
    let joint = brute_force_joint(&g);
    report.value(
        &format!("{name}, brute_force_joint"),
        &joint,
        &[q(1, 2), q(1, 2), q(0, 1), q(0, 1)],
    );
    report.value(
        &format!("{name}, sum of brute_force_joint, as a list of one entry"),
        &sum_of(&joint),
        &ints(&[1]),
    );
    report.value(
        &format!("{name}, variable 0, brute_force_marginal"),
        &brute_force_marginal(&g, v0),
        &ints(&[1, 0]),
    );
    let marginal = clamped_marginal(&g, 0, 1, 1);
    report.values(
        &format!("{name}, {evidence}, brute_force_marginal"),
        &marginal,
        &ints(&[0, 0]),
    );
    if let Ok(values) = &marginal {
        report.error(
            &format!("{name}, {evidence}, normalize of brute_force_marginal"),
            &normalize(values),
            &RulesError::ZeroSum,
        );
    }
    let belief = clamped_belief(&g, 0, 1, 1, 3);
    report.belief(
        &format!("{name}, {evidence}, belief after 3 rounds"),
        Some(&belief),
        &ints(&[0, 0]),
    );
    if let Ok(values) = &belief {
        report.error(
            &format!("{name}, {evidence}, normalize of the belief after 3 rounds"),
            &normalize(values),
            &RulesError::ZeroSum,
        );
    }
    report.values(
        &format!("{name}, {evidence}, brute_force_conditional"),
        &conditional_of(&g, 0, 1, 1),
        &[q(1, 2), q(1, 2)],
    );
    report.finish();
    Ok(())
}

#[test]
fn evidence_of_zero_mass_on_the_chain() -> anyhow::Result<()> {
    let g = chain_with_a_zero_row()?;
    let v0 = var(&g, 0)?;
    let with_evidence = clamped(&g, 0, 1)?;
    let name = "chain with a zero row";
    let mut report = Report::default();
    report.value(
        &format!("{name}, variable 0, brute_force_marginal"),
        &brute_force_marginal(&g, v0),
        &[q(319, 210), q(0, 1)],
    );
    let beliefs = rounds_from(&with_evidence, &q(1, 1), 5);
    report.same(
        &format!("{name}, evidence 1 at variable 0, count of beliefs after 5 rounds"),
        &beliefs.len(),
        &3,
    );
    for variable in 0..3 {
        report.belief(
            &format!(
                "{name}, evidence 1 at variable 0, variable {variable}, belief after 5 rounds"
            ),
            beliefs.get(variable),
            &ints(&[0, 0]),
        );
    }
    if let Some(Ok(values)) = beliefs.get(2) {
        report.error(
            &format!(
                "{name}, evidence 1 at variable 0, variable 2, normalize of the belief after 5 rounds"
            ),
            &normalize(values),
            &RulesError::ZeroSum,
        );
    }
    report.values(
        &format!("{name}, evidence 1 at variable 0, variable 2, brute_force_conditional"),
        &conditional_of(&g, 0, 1, 2),
        &[q(1, 2), q(1, 2)],
    );
    report.finish();
    Ok(())
}
