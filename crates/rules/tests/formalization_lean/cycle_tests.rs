//! The witnesses of the three cycle rows, and one test with no row. `beliefs_after_rounds_on_the_triangle` holds the beliefs of the triangle K after fixed round counts from a start of ones against hand values, the messages `f0→v0` and `f0→v1` of K after 1 round from a start of ones against hand values, its marginals, and, for each round count from 0 to 13, entry 0 of the belief at variable 0 against entry 0 of the marginal, where the two are not equal. The rows of entry 0 for the round counts from 0 to 13 follow from the hand values of the belief and of the marginal in the same test. `triangle_from_a_start_of_zeros` holds the beliefs of the triangles K and J from a start of zeros, and each of the twelve messages of K and of J after 1 round. The expected value of each of these message rows is `[0, 0]`, which is also the start value. In `beliefs_after_rounds_on_the_triangle`, the expected values of `f0→v0` and `f0→v1` after 1 round are not the start value. `triangle_is_not_a_tree` holds `is_tree` of K and of J, which returns `Ok(false)`. It also computes, for K and for J, the node count and the edge count of the incidence graph from `cardinalities`, `factor_count` and `scopes`, and holds each count against 6. The count rows read the fixtures, and they do not read a value of `is_tree`. `triangle_j_from_a_start_of_ones` has no row: it holds the belief of J at variable 0 from a start of ones at rounds 0 and 1, and its marginal.

use tendrel_rules::brute_force_marginal;

use crate::common::{Report, ints, messages_from, q, rounds_from, var};
use crate::fixtures::{triangle_j, triangle_k};

/// The name of the message from the factor `f` to the variable at the place `p` of its scope in the triangle, at `[f][p]`.
const TO_VARIABLE: [[&str; 2]; 3] = [["f0→v0", "f0→v1"], ["f1→v1", "f1→v2"], ["f2→v2", "f2→v0"]];

/// The name of the message from the variable at the place `p` of the scope of the factor `f` in the triangle to that factor, at `[f][p]`.
const TO_FACTOR: [[&str; 2]; 3] = [["v0→f0", "v1→f0"], ["v1→f1", "v2→f1"], ["v2→f2", "v0→f2"]];

/// The end of the label of a row for the round count `n`: a note for `n == 0`, and the empty text for each other count.
fn start_note(n: usize) -> &'static str {
    if n == 0 {
        ", the product of the start messages with no call of a message rule"
    } else {
        ""
    }
}

/// THEOREM_MAP: Tendrel.belief_iterate_triangle_zero_ne
#[test]
fn beliefs_after_rounds_on_the_triangle() -> anyhow::Result<()> {
    let k = triangle_k()?;
    let ids = [var(&k, 0)?, var(&k, 1)?, var(&k, 2)?];
    let one = q(1, 1);
    let table: [(usize, [[i64; 2]; 3]); 8] = [
        (0, [[1, 1], [1, 1], [1, 1]]),
        (1, [[3, 1], [2, 2], [1, 1]]),
        (2, [[3, 1], [2, 2], [1, 1]]),
        (3, [[3, 1], [2, 2], [6, 2]]),
        (4, [[3, 1], [2, 2], [6, 2]]),
        (5, [[6, 2], [6, 2], [6, 2]]),
        (6, [[6, 2], [6, 2], [6, 2]]),
        (7, [[14, 2], [12, 4], [6, 2]]),
    ];
    let later: [(usize, [i64; 2]); 6] = [
        (8, [14, 2]),
        (9, [14, 2]),
        (10, [14, 2]),
        (11, [28, 4]),
        (12, [28, 4]),
        (13, [60, 4]),
    ];
    let marginals: [[i64; 2]; 3] = [[2, 1], [2, 1], [2, 1]];
    let from_factor_0: [[i64; 2]; 2] = [[3, 1], [2, 2]];
    let mut report = Report::default();
    let after = messages_from(&k, &one, 1);
    for (place, (message, expected)) in TO_VARIABLE[0].iter().zip(&from_factor_0).enumerate() {
        report.message(
            &format!("K, start 1, message {message} after 1 round"),
            after.to_variable.first().and_then(|held| held.get(place)),
            &ints(expected),
        );
    }
    for (n, row) in &table {
        let beliefs = rounds_from(&k, &one, *n);
        report.same(
            &format!("K, start 1, count of beliefs after {n} rounds"),
            &beliefs.len(),
            &3,
        );
        let note = start_note(*n);
        for (variable, expected) in row.iter().enumerate() {
            report.belief(
                &format!("K, start 1, variable {variable}, belief after {n} rounds{note}"),
                beliefs.get(variable),
                &ints(expected),
            );
        }
    }
    for (n, expected) in &later {
        let beliefs = rounds_from(&k, &one, *n);
        report.same(
            &format!("K, start 1, count of beliefs after {n} rounds"),
            &beliefs.len(),
            &3,
        );
        report.belief(
            &format!("K, start 1, variable 0, belief after {n} rounds"),
            beliefs.first(),
            &ints(expected),
        );
    }
    for (variable, (expected, id)) in marginals.iter().zip(ids).enumerate() {
        report.value(
            &format!("K, variable {variable}, brute_force_marginal"),
            &brute_force_marginal(&k, id),
            &ints(expected),
        );
    }
    let marginal = brute_force_marginal(&k, ids[0]);
    for n in 0usize..=13 {
        let note = start_note(n);
        report.belief_entry_is_not_marginal(
            &format!(
                "K, start 1, variable 0, entry 0 of the belief after {n} rounds and entry 0 of brute_force_marginal{note}"
            ),
            rounds_from(&k, &one, n).first(),
            &marginal,
            0,
        );
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.step_zero_triangle
#[test]
fn triangle_from_a_start_of_zeros() -> anyhow::Result<()> {
    let graphs = [("K", triangle_k()?), ("J", triangle_j()?)];
    let zero = q(0, 1);
    let zeros: [[i64; 2]; 3] = [[0, 0], [0, 0], [0, 0]];
    let mut report = Report::default();
    for (name, graph) in &graphs {
        for n in [0usize, 1, 2, 7] {
            let beliefs = rounds_from(graph, &zero, n);
            report.same(
                &format!("{name}, start 0, count of beliefs after {n} rounds"),
                &beliefs.len(),
                &3,
            );
            let note = start_note(n);
            for (variable, expected) in zeros.iter().enumerate() {
                report.belief(
                    &format!("{name}, start 0, variable {variable}, belief after {n} rounds{note}"),
                    beliefs.get(variable),
                    &ints(expected),
                );
            }
        }
        let after = messages_from(graph, &zero, 1);
        let families = [
            ("to_variable", &TO_VARIABLE, &after.to_variable),
            ("to_factor", &TO_FACTOR, &after.to_factor),
        ];
        for (field, names, family) in families {
            report.same(
                &format!("{name}, start 0, count of rows of `{field}` after 1 round"),
                &family.len(),
                &3,
            );
            for (factor, held) in family.iter().enumerate() {
                report.same(
                    &format!(
                        "{name}, start 0, count of messages in row {factor} of `{field}` after 1 round"
                    ),
                    &held.len(),
                    &2,
                );
            }
            for (factor, row) in names.iter().enumerate() {
                for (place, message) in row.iter().enumerate() {
                    report.message(
                        &format!("{name}, start 0, message {message} after 1 round"),
                        family.get(factor).and_then(|held| held.get(place)),
                        &ints(&[0, 0]),
                    );
                }
            }
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.not_isAcyclic_incidence_triangle
#[test]
fn triangle_is_not_a_tree() -> anyhow::Result<()> {
    let k = triangle_k()?;
    let j = triangle_j()?;
    let mut report = Report::default();
    for (name, graph) in [("K", &k), ("J", &j)] {
        let node_count = graph.cardinalities().len() + graph.factor_count();
        let edge_count: usize = graph.scopes().map(|(_, scope)| scope.len()).sum();
        report.same(&format!("{name}, node count"), &node_count, &6);
        report.same(&format!("{name}, edge count"), &edge_count, &6);
    }
    report.same("K, is_tree", &k.is_tree(), &Ok(false));
    report.same("J, is_tree", &j.is_tree(), &Ok(false));
    report.finish();
    Ok(())
}

#[test]
fn triangle_j_from_a_start_of_ones() -> anyhow::Result<()> {
    let j = triangle_j()?;
    let one = q(1, 1);
    let mut report = Report::default();
    report.belief(
        "J, start 1, variable 0, belief after 0 rounds, the product of the start messages with no call of a message rule",
        rounds_from(&j, &one, 0).first(),
        &ints(&[1, 1]),
    );
    report.belief(
        "J, start 1, variable 0, belief after 1 round",
        rounds_from(&j, &one, 1).first(),
        &ints(&[2, 1]),
    );
    report.value(
        "J, variable 0, brute_force_marginal",
        &brute_force_marginal(&j, var(&j, 0)?),
        &ints(&[1, 1]),
    );
    report.finish();
    Ok(())
}
