//! The witnesses of the three cycle rows: the beliefs of the triangle K after fixed round counts from a start of ones against hand values, with its marginals, the beliefs of the triangles K and J from a start of zeros, and the tree test of K and of J.

use tendrel_rules::brute_force_marginal;

use crate::common::{Report, ints, q, rounds_from, var};
use crate::fixtures::{triangle_j, triangle_k};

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
    let mut report = Report::default();
    for (n, row) in &table {
        let beliefs = rounds_from(&k, &one, *n);
        report.same(
            &format!("K, start 1, count of beliefs after {n} rounds"),
            &beliefs.len(),
            &3,
        );
        for (variable, expected) in row.iter().enumerate() {
            report.belief(
                &format!("K, start 1, variable {variable}, belief after {n} rounds"),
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
            for (variable, expected) in zeros.iter().enumerate() {
                report.belief(
                    &format!("{name}, start 0, variable {variable}, belief after {n} rounds"),
                    beliefs.get(variable),
                    &ints(expected),
                );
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
    report.same("K, is_tree", &k.is_tree(), &false);
    report.same("J, is_tree", &j.is_tree(), &false);
    report.finish();
    Ok(())
}
