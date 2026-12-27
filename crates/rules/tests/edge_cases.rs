//! The brute-force marginal on an unknown variable, a variable with the cardinality 0, an assignment count that overflows, a result that cannot be reserved, a graph with no factor, a factor with an empty scope, and two inputs that pin the order of the checks. Also the brute-force joint on an assignment count that overflows, on the cardinalities `[2, usize::MAX, 0]`, where the assignment count is 0, and on a result that cannot be reserved.

use std::collections::TryReserveError;

use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, VarId};
use tendrel_rules::{RulesError, brute_force_joint, brute_force_marginal};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn no_factor(cardinalities: Vec<usize>) -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(cardinalities, vec![])?)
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

#[test]
fn edge_unknown_variable() -> anyhow::Result<()> {
    let three = no_factor(vec![1, 1, 1])?;
    let observed = brute_force_marginal(&no_factor(vec![2, 0])?, var(&three, 2)?);
    assert!(
        observed == Err(RulesError::UnknownVariable { variable: 2 }),
        "cardinalities [2, 0], variable 2: observed {observed:?}, expected Err(UnknownVariable {{ variable: 2 }})"
    );
    let observed = brute_force_marginal(&no_factor(vec![2, 3])?, var(&three, 2)?);
    assert!(
        observed == Err(RulesError::UnknownVariable { variable: 2 }),
        "cardinalities [2, 3], variable 2: observed {observed:?}, expected Err(UnknownVariable {{ variable: 2 }})"
    );
    let observed = brute_force_marginal(&no_factor(vec![])?, var(&three, 0)?);
    assert!(
        observed == Err(RulesError::UnknownVariable { variable: 0 }),
        "no variable, variable 0: observed {observed:?}, expected Err(UnknownVariable {{ variable: 0 }})"
    );
    Ok(())
}

#[test]
fn check_order_is_pinned() -> anyhow::Result<()> {
    let three = no_factor(vec![1, 1, 1])?;
    let observed = brute_force_marginal(&no_factor(vec![2, usize::MAX])?, var(&three, 2)?);
    assert!(
        observed == Err(RulesError::UnknownVariable { variable: 2 }),
        "cardinalities [2, usize::MAX], variable 2: observed {observed:?}, expected Err(UnknownVariable {{ variable: 2 }})"
    );
    let graph = no_factor(vec![usize::MAX, 2])?;
    let observed = brute_force_marginal(&graph, var(&graph, 0)?);
    assert!(
        observed == Err(RulesError::AssignmentCountOverflow),
        "cardinalities [usize::MAX, 2], variable 0: observed {observed:?}, expected Err(AssignmentCountOverflow)"
    );
    Ok(())
}

#[test]
fn assignment_count_is_zero_with_a_zero_cardinality() -> anyhow::Result<()> {
    let graph = no_factor(vec![2, usize::MAX, 0])?;
    let observed = brute_force_marginal(&graph, var(&graph, 0)?);
    assert!(
        observed == Ok(vec![q(0, 1), q(0, 1)]),
        "cardinalities [2, usize::MAX, 0]: observed {observed:?}, expected Ok([0, 0])"
    );
    let graph = no_factor(vec![2, usize::MAX])?;
    let observed = brute_force_marginal(&graph, var(&graph, 0)?);
    assert!(
        observed == Err(RulesError::AssignmentCountOverflow),
        "cardinalities [2, usize::MAX]: observed {observed:?}, expected AssignmentCountOverflow"
    );
    Ok(())
}

#[test]
fn allocation_failure_is_an_error() -> anyhow::Result<()> {
    let graph = no_factor(vec![usize::MAX])?;
    let observed = brute_force_marginal(&graph, var(&graph, 0)?);
    let expected = Err(RulesError::Allocation {
        list: "result",
        cardinality: usize::MAX,
        source: reservation_failure()?,
    });
    assert!(
        observed == expected,
        "cardinalities [usize::MAX]: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn joint_assignment_count_overflow_is_an_error() -> anyhow::Result<()> {
    let observed = brute_force_joint(&no_factor(vec![usize::MAX, 2])?);
    assert!(
        observed == Err(RulesError::AssignmentCountOverflow),
        "brute_force_joint, cardinalities [usize::MAX, 2]: observed {observed:?}, expected Err(AssignmentCountOverflow)"
    );
    let observed = brute_force_joint(&no_factor(vec![2, usize::MAX, 0])?);
    assert!(
        observed == Ok(vec![]),
        "brute_force_joint, cardinalities [2, usize::MAX, 0]: observed {observed:?}, expected Ok([])"
    );
    Ok(())
}

#[test]
fn joint_allocation_failure_is_an_error() -> anyhow::Result<()> {
    let observed = brute_force_joint(&no_factor(vec![usize::MAX])?);
    let expected = Err(RulesError::Allocation {
        list: "result",
        cardinality: usize::MAX,
        source: reservation_failure()?,
    });
    assert!(
        observed == expected,
        "brute_force_joint, cardinalities [usize::MAX]: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn edge_graph_with_no_factor() -> anyhow::Result<()> {
    let graph = no_factor(vec![2, 3])?;
    let observed = brute_force_marginal(&graph, var(&graph, 0)?)?;
    assert!(
        observed == [q(3, 1), q(3, 1)],
        "cardinalities [2, 3], no factor, variable 0: observed {observed:?}, expected [3, 3]"
    );
    Ok(())
}

#[test]
fn edge_zero_cardinality_variable() -> anyhow::Result<()> {
    let graph = no_factor(vec![0, 2])?;
    let at_zero = brute_force_marginal(&graph, var(&graph, 0)?)?;
    assert!(
        at_zero.is_empty(),
        "cardinalities [0, 2], variable 0: observed {at_zero:?}, expected []"
    );
    let at_one = brute_force_marginal(&graph, var(&graph, 1)?)?;
    assert!(
        at_one == [q(0, 1), q(0, 1)],
        "cardinalities [0, 2], variable 1: observed {at_one:?}, expected [0, 0]"
    );
    Ok(())
}

#[test]
fn edge_factor_with_empty_scope() -> anyhow::Result<()> {
    let graph = FactorGraph::new(
        vec![2],
        vec![(vec![], vec![q(7, 2)]), (vec![0], vec![q(1, 1), q(2, 1)])],
    )?;
    let observed = brute_force_marginal(&graph, var(&graph, 0)?)?;
    assert!(
        observed == [q(7, 2), q(7, 1)],
        "constant factor 7/2 beside [1, 2]: observed {observed:?}, expected [7/2, 7]"
    );
    Ok(())
}
