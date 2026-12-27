//! The rule `belief`, with `==` on `Exact`: the belief of two variables of the star from the hand messages, the belief with no message, the belief of a variable with the cardinality 0, each error that an input reaches, the count of the messages from the index of another graph, each adjacent pair of checks, and a result that cannot be reserved.

use std::collections::TryReserveError;

use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, VarId};
use tendrel_rules::{RulesError, belief};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn var<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<VarId> {
    graph
        .variables()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {index}"))
}

fn reservation_failure() -> anyhow::Result<TryReserveError> {
    match Vec::<Exact>::new().try_reserve_exact(usize::MAX) {
        Err(source) => Ok(source),
        Ok(()) => anyhow::bail!("the reservation of usize::MAX entries succeeded"),
    }
}

/// Four variables with the cardinalities `[2, 2, 3, 2]` and three factors, each on variable 1 and one other variable.
fn star() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 3, 2],
        vec![
            (vec![1, 0], vec![q(1, 1), q(2, 1), q(3, 1), q(4, 1)]),
            (
                vec![2, 1],
                vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7), q(5, 1), q(6, 1)],
            ),
            (vec![1, 3], vec![q(7, 1), q(1, 4), q(2, 3), q(11, 1)]),
        ],
    )?)
}

/// A graph with 10 variables and no factor. It gives the variable identifier 9, which the star does not have.
fn wide() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(vec![1; 10], vec![])?)
}

/// A graph where variable 0 has the cardinality `usize::MAX` and is in the scope of one factor. Variable 1 has the cardinality 0, so the table is empty.
fn huge_one() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![usize::MAX, 0],
        vec![(vec![0, 1], vec![])],
    )?)
}

#[test]
fn belief_values() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let no_factor = FactorGraph::<Exact>::new(vec![2, 3], vec![])?;
    let no_factor_index = no_factor.incidence()?;
    let zero = FactorGraph::<Exact>::new(vec![0, 2], vec![(vec![0, 1], vec![])])?;
    let zero_index = zero.incidence()?;
    let from_f0 = [q(3, 1), q(7, 1)];
    let from_f1 = [q(57, 10), q(136, 21)];
    let from_f2 = [q(29, 4), q(35, 3)];
    let to_v0 = [q(32159, 120), q(69277, 180)];
    let cases = [
        (
            "star, variable 1, the three hand messages",
            belief(&g, &gi, var(&g, 1)?, &[&from_f0, &from_f1, &from_f2]),
            vec![q(4959, 40), q(4760, 9)],
        ),
        (
            "star, variable 0, the one hand message",
            belief(&g, &gi, var(&g, 0)?, &[&to_v0]),
            vec![q(32159, 120), q(69277, 180)],
        ),
        (
            "cardinalities [2, 3], no factor, variable 1, no message",
            belief(&no_factor, &no_factor_index, var(&no_factor, 1)?, &[]),
            vec![q(1, 1), q(1, 1), q(1, 1)],
        ),
        (
            "cardinalities [0, 2], one factor, variable 0, one message of 0 entries",
            belief(&zero, &zero_index, var(&zero, 0)?, &[&[]]),
            vec![],
        ),
    ];
    for (name, observed, expected) in cases {
        let expected = Ok(expected);
        anyhow::ensure!(
            observed == expected,
            "{name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn belief_errors() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let w = wide()?;
    let two = [q(1, 1), q(2, 1)];
    let three = [q(1, 1), q(2, 1), q(3, 1)];
    let cases = [
        (
            "star, variable 9, no message",
            belief(&g, &gi, var(&w, 9)?, &[]),
            RulesError::UnknownVariable { variable: 9 },
        ),
        (
            "star, variable 1, two messages",
            belief(&g, &gi, var(&g, 1)?, &[&two, &two]),
            RulesError::InputCount {
                expected: 3,
                found: 2,
            },
        ),
        (
            "star, variable 0, no message",
            belief(&g, &gi, var(&g, 0)?, &[]),
            RulesError::InputCount {
                expected: 1,
                found: 0,
            },
        ),
        (
            "star, variable 3, two messages",
            belief(&g, &gi, var(&g, 3)?, &[&two, &two]),
            RulesError::InputCount {
                expected: 1,
                found: 2,
            },
        ),
        (
            "star, variable 1, messages of 2, 2 and 3 entries",
            belief(&g, &gi, var(&g, 1)?, &[&two, &two, &three]),
            RulesError::MessageLength {
                input: 2,
                expected: 2,
                found: 3,
            },
        ),
        (
            "star, variable 1, messages of 2, 3 and 0 entries",
            belief(&g, &gi, var(&g, 1)?, &[&two, &three, &[]]),
            RulesError::MessageLength {
                input: 1,
                expected: 2,
                found: 3,
            },
        ),
        (
            "star, variable 2, one message of 2 entries",
            belief(&g, &gi, var(&g, 2)?, &[&two]),
            RulesError::MessageLength {
                input: 0,
                expected: 3,
                found: 2,
            },
        ),
    ];
    for (name, observed, expected) in cases {
        let expected = Err(expected);
        anyhow::ensure!(
            observed == expected,
            "{name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn belief_count_from_the_index() -> anyhow::Result<()> {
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
    let from_f0 = [q(3, 1), q(7, 1)];
    let from_f1 = [q(57, 10), q(136, 21)];
    let from_f2 = [q(29, 4), q(35, 3)];
    let to_v0 = [q(32159, 120), q(69277, 180)];
    let cases = [
        (
            "star with the index of one variable with no factor, variable 0, no message",
            belief(&g, &lone_index, var(&g, 0)?, &[]),
            Ok(vec![q(1, 1), q(1, 1)]),
        ),
        (
            "star with the index of one variable with no factor, variable 0, one message",
            belief(&g, &lone_index, var(&g, 0)?, &[&to_v0]),
            Err(RulesError::InputCount {
                expected: 0,
                found: 1,
            }),
        ),
        (
            "star with the index of one variable with no factor, variable 1, which the index does not hold, no message",
            belief(&g, &lone_index, var(&g, 1)?, &[]),
            Ok(vec![q(1, 1), q(1, 1)]),
        ),
        (
            "star with the index of a graph where two factors hold variable 1, variable 1, two messages",
            belief(&g, &pair_index, var(&g, 1)?, &[&from_f0, &from_f2]),
            Ok(vec![q(87, 4), q(245, 3)]),
        ),
        (
            "star with the index of a graph where two factors hold variable 1, variable 1, three messages",
            belief(
                &g,
                &pair_index,
                var(&g, 1)?,
                &[&from_f0, &from_f1, &from_f2],
            ),
            Err(RulesError::InputCount {
                expected: 2,
                found: 3,
            }),
        ),
    ];
    for (name, observed, expected) in cases {
        anyhow::ensure!(
            observed == expected,
            "{name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn belief_check_order() -> anyhow::Result<()> {
    let g = star()?;
    let gi = g.incidence()?;
    let w = wide()?;
    let h = huge_one()?;
    let hi = h.incidence()?;
    let one = [q(1, 1)];
    let two = [q(1, 1), q(2, 1)];
    let three = [q(1, 1), q(2, 1), q(3, 1)];
    let cases = [
        (
            "checks 1 and 2: star, variable 9, five messages",
            belief(&g, &gi, var(&w, 9)?, &[&two, &two, &two, &two, &two]),
            RulesError::UnknownVariable { variable: 9 },
        ),
        (
            "checks 2 and 3: star, variable 1, one message of 3 entries",
            belief(&g, &gi, var(&g, 1)?, &[&three]),
            RulesError::InputCount {
                expected: 3,
                found: 1,
            },
        ),
        (
            "checks 3 and 4: cardinalities [usize::MAX, 0], one factor, variable 0, one message of 1 entry",
            belief(&h, &hi, var(&h, 0)?, &[&one]),
            RulesError::MessageLength {
                input: 0,
                expected: usize::MAX,
                found: 1,
            },
        ),
    ];
    for (name, observed, expected) in cases {
        let expected = Err(expected);
        anyhow::ensure!(
            observed == expected,
            "{name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn belief_allocation_failure() -> anyhow::Result<()> {
    let lone = FactorGraph::<Exact>::new(vec![usize::MAX], vec![])?;
    let observed = belief(&lone, &lone.incidence()?, var(&lone, 0)?, &[]);
    let expected = Err(RulesError::Allocation {
        list: "result",
        cardinality: usize::MAX,
        source: reservation_failure()?,
    });
    anyhow::ensure!(
        observed == expected,
        "cardinalities [usize::MAX], no factor, variable 0, no message: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}
