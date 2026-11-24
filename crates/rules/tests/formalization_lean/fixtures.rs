//! The fixtures that only the witness tests use: the pair, the chain and the indicator chain over `Exact`.

use tendrel_core::Exact;
use tendrel_graph::FactorGraph;

use crate::common::q;

/// Two variables with the cardinalities `[2, 3]` and one factor on `[0, 1]`.
pub fn pair() -> anyhow::Result<FactorGraph<Exact>> {
    let table = vec![q(1, 2), q(1, 3), q(1, 5), q(2, 1), q(3, 1), q(5, 1)];
    Ok(FactorGraph::new(vec![2, 3], vec![(vec![0, 1], table)])?)
}

/// Three variables of cardinality 2, factor 0 on `[0, 1]` and factor 1 on `[1, 2]`.
pub fn chain() -> anyhow::Result<FactorGraph<Exact>> {
    let first = vec![q(1, 1), q(2, 1), q(3, 1), q(4, 1)];
    let second = vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7)];
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], first), (vec![1, 2], second)],
    )?)
}

/// The chain with the table `[1, 0, 0, 1]` at each factor: an entry is 1 when its two variables have one value, and 0 in other cases.
pub fn indicator_chain() -> anyhow::Result<FactorGraph<Exact>> {
    let indicator = vec![q(1, 1), q(0, 1), q(0, 1), q(1, 1)];
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], indicator.clone()), (vec![1, 2], indicator)],
    )?)
}
