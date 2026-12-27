//! The two sum-product rules on the star and the ternary factor, with `==` on `Exact`: each message value, each input error, the count of the messages of the rule of a variable from the index of another graph, each adjacent pair of checks, a result that cannot be reserved, a variable with the cardinality 0 and an empty table. Also the text of each `RulesError` variant.

use std::collections::TryReserveError;

use tendrel_core::Exact;
use tendrel_graph::FactorGraph;
use tendrel_rules::{RulesError, factor_to_variable, variable_to_factor};

mod common;

use common::{Report, fac, q, star, var};

fn reservation_failure() -> anyhow::Result<TryReserveError> {
    match Vec::<Exact>::new().try_reserve_exact(usize::MAX) {
        Err(source) => Ok(source),
        Ok(()) => anyhow::bail!("the reservation of usize::MAX entries succeeded"),
    }
}

fn ternary() -> anyhow::Result<FactorGraph<Exact>> {
    let table = (1..=12).map(|entry| q(entry, 1)).collect();
    Ok(FactorGraph::new(
        vec![2, 3, 2],
        vec![(vec![2, 0, 1], table)],
    )?)
}

/// A graph with 10 variables and 8 factors. It gives the variable identifier 9 and the factor identifier 7, which the star and the ternary graph do not have.
fn wide() -> anyhow::Result<FactorGraph<Exact>> {
    let factors = (0..8).map(|_| (vec![], vec![q(1, 1)])).collect();
    Ok(FactorGraph::new(vec![1; 10], factors)?)
}

/// A graph where variable 0 has the cardinality `usize::MAX` and is in the scope of two factors. Variable 1 has the cardinality 0, so each table is empty.
fn huge() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![usize::MAX, 0],
        vec![(vec![0, 1], vec![]), (vec![1, 0], vec![])],
    )?)
}

/// A graph where variable 0 has the cardinality `usize::MAX` and is in the scope of one factor. Variable 1 has the cardinality 0, so the table is empty.
fn huge_one() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![usize::MAX, 0],
        vec![(vec![0, 1], vec![])],
    )?)
}

/// A graph where variable 0 has the cardinality 2 and variable 1 has the cardinality 0, with one factor on both. Its table is empty.
fn zero() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(vec![2, 0], vec![(vec![0, 1], vec![])])?)
}

#[test]
fn star_messages() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let (v0, v1, v2, v3) = (var(&g, 0)?, var(&g, 1)?, var(&g, 2)?, var(&g, 3)?);
    let (f0, f1, f2) = (fac(&g, 0)?, fac(&g, 1)?, fac(&g, 2)?);
    let v0_f0 = [q(1, 1), q(1, 1)];
    let v2_f1 = [q(1, 1), q(1, 1), q(1, 1)];
    let v3_f2 = [q(1, 1), q(1, 1)];
    let f0_v1 = [q(3, 1), q(7, 1)];
    let f1_v1 = [q(57, 10), q(136, 21)];
    let f2_v1 = [q(29, 4), q(35, 3)];
    let v1_f0 = [q(1653, 40), q(680, 9)];
    let v1_f1 = [q(87, 4), q(245, 3)];
    let v1_f2 = [q(171, 10), q(136, 3)];
    let f0_v0 = [q(32159, 120), q(69277, 180)];
    let f1_v2 = [q(2743, 72), q(961, 60), q(2395, 4)];
    let f2_v3 = [q(13493, 90), q(60353, 120)];
    let mut report = Report::default();
    report.value("v0→f0", &variable_to_factor(&g, &gi, v0, f0, &[]), &v0_f0);
    report.value("v2→f1", &variable_to_factor(&g, &gi, v2, f1, &[]), &v2_f1);
    report.value("v3→f2", &variable_to_factor(&g, &gi, v3, f2, &[]), &v3_f2);
    report.value("f0→v1", &factor_to_variable(&g, f0, v1, &[&v0_f0]), &f0_v1);
    report.value("f1→v1", &factor_to_variable(&g, f1, v1, &[&v2_f1]), &f1_v1);
    report.value("f2→v1", &factor_to_variable(&g, f2, v1, &[&v3_f2]), &f2_v1);
    report.value(
        "v1→f0",
        &variable_to_factor(&g, &gi, v1, f0, &[&f1_v1, &f2_v1]),
        &v1_f0,
    );
    report.value(
        "v1→f1",
        &variable_to_factor(&g, &gi, v1, f1, &[&f0_v1, &f2_v1]),
        &v1_f1,
    );
    report.value(
        "v1→f2",
        &variable_to_factor(&g, &gi, v1, f2, &[&f0_v1, &f1_v1]),
        &v1_f2,
    );
    report.value("f0→v0", &factor_to_variable(&g, f0, v0, &[&v1_f0]), &f0_v0);
    report.value("f1→v2", &factor_to_variable(&g, f1, v2, &[&v1_f1]), &f1_v2);
    report.value("f2→v3", &factor_to_variable(&g, f2, v3, &[&v1_f2]), &f2_v3);
    report.finish();
    Ok(())
}

#[test]
fn ternary_messages() -> anyhow::Result<()> {
    let g = ternary()?;
    let f0 = fac(&g, 0)?;
    let (v0, v1, v2) = (var(&g, 0)?, var(&g, 1)?, var(&g, 2)?);
    let m0 = [q(7, 1), q(1, 5)];
    let m1 = [q(2, 1), q(1, 3), q(5, 1)];
    let m2 = [q(1, 2), q(3, 1)];
    let mut report = Report::default();
    report.value(
        "ternary, to variable 0, incoming [m2, m1]",
        &factor_to_variable(&g, f0, v0, &[&m2, &m1]),
        &[q(1163, 6), q(1625, 6)],
    );
    report.value(
        "ternary, to variable 1, incoming [m2, m0]",
        &factor_to_variable(&g, f0, v1, &[&m2, &m0]),
        &[q(1569, 10), q(1821, 10), q(2073, 10)],
    );
    report.value(
        "ternary, to variable 2, incoming [m0, m1]",
        &factor_to_variable(&g, f0, v2, &[&m0, &m1]),
        &[q(658, 5), q(2242, 5)],
    );
    report.finish();
    Ok(())
}

#[test]
fn unit_message_of_a_leaf() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let (v0, f0) = (var(&g, 0)?, fac(&g, 0)?);
    let mut report = Report::default();
    report.value(
        "star, v0→f0, no message",
        &variable_to_factor(&g, &gi, v0, f0, &[]),
        &[q(1, 1), q(1, 1)],
    );
    report.finish();
    Ok(())
}

#[test]
fn variable_rule_errors() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let w = wide()?;
    let (v0, v1, v9) = (var(&g, 0)?, var(&g, 1)?, var(&w, 9)?);
    let (f0, f1, f7) = (fac(&g, 0)?, fac(&g, 1)?, fac(&w, 7)?);
    let f1_v1 = [q(57, 10), q(136, 21)];
    let three = [q(1, 1), q(2, 1), q(3, 1)];
    let mut report = Report::default();
    report.error(
        "star, variable 9 to factor 0, no message",
        &variable_to_factor(&g, &gi, v9, f0, &[]),
        &RulesError::UnknownVariable { variable: 9 },
    );
    report.error(
        "star, variable 1 to factor 7, no message",
        &variable_to_factor(&g, &gi, v1, f7, &[]),
        &RulesError::UnknownFactor { factor: 7 },
    );
    report.error(
        "star, variable 0 to factor 1, no message",
        &variable_to_factor(&g, &gi, v0, f1, &[]),
        &RulesError::NotInScope {
            factor: 1,
            variable: 0,
        },
    );
    report.error(
        "star, variable 1 to factor 0, one message of 2 entries",
        &variable_to_factor(&g, &gi, v1, f0, &[&f1_v1]),
        &RulesError::InputCount {
            expected: 2,
            found: 1,
        },
    );
    report.error(
        "star, variable 1 to factor 0, messages of 2 and 3 entries",
        &variable_to_factor(&g, &gi, v1, f0, &[&f1_v1, &three]),
        &RulesError::MessageLength {
            input: 1,
            expected: 2,
            found: 3,
        },
    );
    report.error(
        "star, variable 1 to factor 0, messages of 3 and 3 entries",
        &variable_to_factor(&g, &gi, v1, f0, &[&three, &three]),
        &RulesError::MessageLength {
            input: 0,
            expected: 2,
            found: 3,
        },
    );
    report.finish();
    Ok(())
}

#[test]
fn variable_rule_count_from_the_index() -> anyhow::Result<()> {
    let g = star()?;
    let lone = FactorGraph::<Exact>::new(vec![2], vec![])?;
    let lone_index = lone.incidence()?;
    let pair = FactorGraph::<Exact>::new(
        vec![2, 2],
        vec![
            (vec![0, 1], vec![q(1, 1), q(1, 1), q(1, 1), q(1, 1)]),
            (vec![1], vec![q(1, 1), q(1, 1)]),
        ],
    )?;
    let pair_index = pair.incidence()?;
    let (v1, f0) = (var(&g, 1)?, fac(&g, 0)?);
    let f1_v1 = [q(57, 10), q(136, 21)];
    let f2_v1 = [q(29, 4), q(35, 3)];
    let mut report = Report::default();
    report.value(
        "star with the index of one variable with no factor, variable 1 to factor 0, no message",
        &variable_to_factor(&g, &lone_index, v1, f0, &[]),
        &[q(1, 1), q(1, 1)],
    );
    report.error(
        "star with the index of one variable with no factor, variable 1 to factor 0, two messages",
        &variable_to_factor(&g, &lone_index, v1, f0, &[&f1_v1, &f2_v1]),
        &RulesError::InputCount {
            expected: 0,
            found: 2,
        },
    );
    report.value(
        "star with the index of a graph where two factors hold variable 1, variable 1 to factor 0, one message",
        &variable_to_factor(&g, &pair_index, v1, f0, &[&f1_v1]),
        &[q(57, 10), q(136, 21)],
    );
    report.error(
        "star with the index of a graph where two factors hold variable 1, variable 1 to factor 0, two messages",
        &variable_to_factor(&g, &pair_index, v1, f0, &[&f1_v1, &f2_v1]),
        &RulesError::InputCount {
            expected: 1,
            found: 2,
        },
    );
    report.finish();
    Ok(())
}

#[test]
fn factor_rule_errors() -> anyhow::Result<()> {
    let g = star()?;
    let t = ternary()?;
    let w = wide()?;
    let (g_v0, g_v1, v9) = (var(&g, 0)?, var(&g, 1)?, var(&w, 9)?);
    let (g_f0, g_f1, f7) = (fac(&g, 0)?, fac(&g, 1)?, fac(&w, 7)?);
    let (t_f0, t_v1) = (fac(&t, 0)?, var(&t, 1)?);
    let m2 = [q(1, 2), q(3, 1)];
    let three = [q(1, 1), q(2, 1), q(3, 1)];
    let five = [q(1, 1), q(2, 1), q(3, 1), q(4, 1), q(5, 1)];
    let mut report = Report::default();
    report.error(
        "star, factor 7 to variable 1, no message",
        &factor_to_variable(&g, f7, g_v1, &[]),
        &RulesError::UnknownFactor { factor: 7 },
    );
    report.error(
        "star, factor 0 to variable 9, no message",
        &factor_to_variable(&g, g_f0, v9, &[]),
        &RulesError::UnknownVariable { variable: 9 },
    );
    report.error(
        "star, factor 1 to variable 0, no message",
        &factor_to_variable(&g, g_f1, g_v0, &[]),
        &RulesError::NotInScope {
            factor: 1,
            variable: 0,
        },
    );
    report.error(
        "ternary, factor 0 to variable 1, one message of 2 entries",
        &factor_to_variable(&t, t_f0, t_v1, &[&m2]),
        &RulesError::InputCount {
            expected: 2,
            found: 1,
        },
    );
    report.error(
        "ternary, factor 0 to variable 1, messages of 2 and 3 entries",
        &factor_to_variable(&t, t_f0, t_v1, &[&m2, &three]),
        &RulesError::MessageLength {
            input: 1,
            expected: 2,
            found: 3,
        },
    );
    report.error(
        "ternary, factor 0 to variable 1, messages of 3 and 5 entries",
        &factor_to_variable(&t, t_f0, t_v1, &[&three, &five]),
        &RulesError::MessageLength {
            input: 0,
            expected: 2,
            found: 3,
        },
    );
    report.finish();
    Ok(())
}

#[test]
fn variable_rule_check_order() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let w = wide()?;
    let h = huge()?;
    let hi = h.incidence()?;
    let (g_v0, g_v1, v9) = (var(&g, 0)?, var(&g, 1)?, var(&w, 9)?);
    let (g_f0, g_f1, f7) = (fac(&g, 0)?, fac(&g, 1)?, fac(&w, 7)?);
    let (h_v0, h_f0) = (var(&h, 0)?, fac(&h, 0)?);
    let unit2 = [q(1, 1), q(1, 1)];
    let one = [q(1, 1)];
    let three = [q(1, 1), q(2, 1), q(3, 1)];
    let mut report = Report::default();
    report.error(
        "checks 1 and 2: star, variable 9 to factor 7",
        &variable_to_factor(&g, &gi, v9, f7, &[]),
        &RulesError::UnknownVariable { variable: 9 },
    );
    report.error(
        "checks 2 and 3: star, variable 1 to factor 7",
        &variable_to_factor(&g, &gi, g_v1, f7, &[]),
        &RulesError::UnknownFactor { factor: 7 },
    );
    report.error(
        "checks 3 and 4: star, variable 0 to factor 1, five messages",
        &variable_to_factor(
            &g,
            &gi,
            g_v0,
            g_f1,
            &[&unit2, &unit2, &unit2, &unit2, &unit2],
        ),
        &RulesError::NotInScope {
            factor: 1,
            variable: 0,
        },
    );
    report.error(
        "checks 4 and 5: star, variable 1 to factor 0, one message of 3 entries",
        &variable_to_factor(&g, &gi, g_v1, g_f0, &[&three]),
        &RulesError::InputCount {
            expected: 2,
            found: 1,
        },
    );
    report.error(
        "checks 5 and 6: cardinalities [usize::MAX, 0], two factors, variable 0 to factor 0, one message of 1 entry",
        &variable_to_factor(&h, &hi,h_v0, h_f0, &[&one]),
        &RulesError::MessageLength {
            input: 0,
            expected: usize::MAX,
            found: 1,
        },
    );
    report.finish();
    Ok(())
}

#[test]
fn factor_rule_check_order() -> anyhow::Result<()> {
    let g = star()?;
    let t = ternary()?;
    let w = wide()?;
    let h = huge()?;
    let (g_v0, v9) = (var(&g, 0)?, var(&w, 9)?);
    let (g_f0, g_f1, f7) = (fac(&g, 0)?, fac(&g, 1)?, fac(&w, 7)?);
    let (t_f0, t_v1) = (fac(&t, 0)?, var(&t, 1)?);
    let (h_f0, h_v0) = (fac(&h, 0)?, var(&h, 0)?);
    let unit2 = [q(1, 1), q(1, 1)];
    let one = [q(1, 1)];
    let five = [q(1, 1), q(2, 1), q(3, 1), q(4, 1), q(5, 1)];
    let mut report = Report::default();
    report.error(
        "checks 1 and 2: star, factor 7 to variable 9",
        &factor_to_variable(&g, f7, v9, &[]),
        &RulesError::UnknownFactor { factor: 7 },
    );
    report.error(
        "checks 2 and 3: star, factor 0 to variable 9",
        &factor_to_variable(&g, g_f0, v9, &[]),
        &RulesError::UnknownVariable { variable: 9 },
    );
    report.error(
        "checks 3 and 4: star, factor 1 to variable 0, five messages",
        &factor_to_variable(&g, g_f1, g_v0, &[&unit2, &unit2, &unit2, &unit2, &unit2]),
        &RulesError::NotInScope {
            factor: 1,
            variable: 0,
        },
    );
    report.error(
        "checks 4 and 5: ternary, factor 0 to variable 1, one message of 5 entries",
        &factor_to_variable(&t, t_f0, t_v1, &[&five]),
        &RulesError::InputCount {
            expected: 2,
            found: 1,
        },
    );
    report.error(
        "checks 5 and 6: cardinalities [usize::MAX, 0], two factors, factor 0 to variable 0, one message of 1 entry",
        &factor_to_variable(&h, h_f0, h_v0, &[&one]),
        &RulesError::MessageLength {
            input: 0,
            expected: 0,
            found: 1,
        },
    );
    report.finish();
    Ok(())
}

#[test]
fn variable_rule_allocation_failure() -> anyhow::Result<()> {
    let h = huge_one()?;
    let hi = h.incidence()?;
    let (v0, f0) = (var(&h, 0)?, fac(&h, 0)?);
    let source = reservation_failure()?;
    let mut report = Report::default();
    report.error(
        "cardinalities [usize::MAX, 0], one factor, variable 0 to factor 0, no message",
        &variable_to_factor(&h, &hi, v0, f0, &[]),
        &RulesError::Allocation {
            list: "result",
            cardinality: usize::MAX,
            source,
        },
    );
    report.finish();
    Ok(())
}

#[test]
fn factor_rule_allocation_failure() -> anyhow::Result<()> {
    let h = huge_one()?;
    let (f0, v0) = (fac(&h, 0)?, var(&h, 0)?);
    let source = reservation_failure()?;
    let empty: [Exact; 0] = [];
    let mut report = Report::default();
    report.error(
        "cardinalities [usize::MAX, 0], one factor, factor 0 to variable 0, one empty message",
        &factor_to_variable(&h, f0, v0, &[&empty]),
        &RulesError::Allocation {
            list: "result",
            cardinality: usize::MAX,
            source,
        },
    );
    report.finish();
    Ok(())
}

#[test]
fn edge_message_to_a_zero_cardinality_variable() -> anyhow::Result<()> {
    let g = zero()?;
    let gi = g.incidence()?;
    let (f0, v1) = (fac(&g, 0)?, var(&g, 1)?);
    let unit2 = [q(1, 1), q(1, 1)];
    let mut report = Report::default();
    report.value(
        "cardinalities [2, 0], factor 0 to variable 1, incoming [[1, 1]]",
        &factor_to_variable(&g, f0, v1, &[&unit2]),
        &[],
    );
    report.value(
        "cardinalities [2, 0], variable 1 to factor 0, no message",
        &variable_to_factor(&g, &gi, v1, f0, &[]),
        &[],
    );
    report.finish();
    Ok(())
}

#[test]
fn edge_message_from_an_empty_table() -> anyhow::Result<()> {
    let g = zero()?;
    let (f0, v0) = (fac(&g, 0)?, var(&g, 0)?);
    let empty: [Exact; 0] = [];
    let mut report = Report::default();
    report.value(
        "cardinalities [2, 0], factor 0 to variable 0, one empty message",
        &factor_to_variable(&g, f0, v0, &[&empty]),
        &[q(0, 1), q(0, 1)],
    );
    report.finish();
    Ok(())
}

#[test]
#[should_panic(expected = "dropped with no finish")]
fn report_dropped_with_no_finish_panics() {
    drop(Report::default());
}

#[test]
fn rules_error_texts() -> anyhow::Result<()> {
    let cases = [
        (
            RulesError::UnknownVariable { variable: 9 },
            "the graph has no variable 9",
        ),
        (
            RulesError::UnknownFactor { factor: 7 },
            "the graph has no factor 7",
        ),
        (
            RulesError::NotInScope {
                factor: 1,
                variable: 0,
            },
            "the scope of factor 1 does not hold the variable 0",
        ),
        (
            RulesError::InputCount {
                expected: 2,
                found: 1,
            },
            "1 incoming messages, expected 2",
        ),
        (
            RulesError::MessageLength {
                input: 0,
                expected: 2,
                found: 3,
            },
            "the incoming message 0 has 3 entries, expected 2",
        ),
        (
            RulesError::AssignmentCountOverflow,
            "the assignment count of the graph overflows usize",
        ),
        (
            RulesError::Allocation {
                list: "result",
                cardinality: 5,
                source: reservation_failure()?,
            },
            "no memory for the result list of 5 entries",
        ),
        (
            RulesError::Allocation {
                list: "scope",
                cardinality: 3,
                source: reservation_failure()?,
            },
            "no memory for the scope list of 3 entries",
        ),
        (
            RulesError::ZeroSum,
            "the sum of the values is zero, or a value has no quotient by the sum",
        ),
    ];
    let failures: Vec<String> = cases
        .iter()
        .filter(|(error, expected)| error.to_string() != *expected)
        .map(|(error, expected)| {
            format!(
                "{error:?}: observed {:?}, expected {expected:?}",
                error.to_string()
            )
        })
        .collect();
    assert!(
        failures.is_empty(),
        "{} mismatch(es):\n{}",
        failures.len(),
        failures.join("\n")
    );
    Ok(())
}
