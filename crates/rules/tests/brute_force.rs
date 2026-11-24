//! The brute-force marginal on the pair and on the chain, with `==` on `Exact`.

use tendrel_core::{Exact, Semiring};
use tendrel_graph::{FactorGraph, VarId};
use tendrel_rules::brute_force_marginal;

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn show(values: &[Exact]) -> String {
    let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
    format!("[{}]", parts.join(", "))
}

fn check(what: &str, observed: &[Exact], expected: &[Exact]) {
    assert!(
        observed == expected,
        "{what}: observed {}, expected {}",
        show(observed),
        show(expected)
    );
}

fn var<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<VarId> {
    graph
        .variables()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {index}"))
}

fn pair() -> anyhow::Result<FactorGraph<Exact>> {
    let table = vec![q(1, 2), q(1, 3), q(1, 5), q(2, 1), q(3, 1), q(5, 1)];
    Ok(FactorGraph::new(vec![2, 3], vec![(vec![0, 1], table)])?)
}

fn chain() -> anyhow::Result<FactorGraph<Exact>> {
    let first = vec![q(1, 1), q(2, 1), q(3, 1), q(4, 1)];
    let second = vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7)];
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], first), (vec![1, 2], second)],
    )?)
}

#[test]
fn pair_marginals() -> anyhow::Result<()> {
    let graph = pair()?;
    check(
        "pair, variable 0",
        &brute_force_marginal(&graph, var(&graph, 0)?)?,
        &[q(31, 30), q(10, 1)],
    );
    check(
        "pair, variable 1",
        &brute_force_marginal(&graph, var(&graph, 1)?)?,
        &[q(5, 2), q(10, 3), q(26, 5)],
    );
    Ok(())
}

#[test]
fn reversed_scope_marginals() -> anyhow::Result<()> {
    let table = vec![q(0, 1), q(1, 1), q(2, 1), q(3, 1), q(4, 1), q(5, 1)];
    let graph = FactorGraph::new(vec![2, 3], vec![(vec![1, 0], table)])?;
    check(
        "scope [1, 0], variable 0",
        &brute_force_marginal(&graph, var(&graph, 0)?)?,
        &[q(6, 1), q(9, 1)],
    );
    check(
        "scope [1, 0], variable 1",
        &brute_force_marginal(&graph, var(&graph, 1)?)?,
        &[q(1, 1), q(5, 1), q(9, 1)],
    );
    Ok(())
}

#[test]
fn chain_marginals() -> anyhow::Result<()> {
    let graph = chain()?;
    let expected = [
        vec![q(319, 210), q(271, 70)],
        vec![q(10, 3), q(72, 35)],
        vec![q(16, 5), q(46, 21)],
    ];
    for (variable, expected) in expected.iter().enumerate() {
        let observed = brute_force_marginal(&graph, var(&graph, variable)?)?;
        check(&format!("chain, variable {variable}"), &observed, expected);
        let total = observed.iter().fold(Exact::zero(), |sum, x| sum.add(x));
        assert!(
            total == q(566, 105),
            "chain, total of variable {variable}: observed {total}, expected 566/105"
        );
    }
    Ok(())
}
