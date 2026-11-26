//! The fixtures of the witness tests over `Exact`: the pair, the indicator chain, apart with weights, the chain with weights and the triangles K and J. The chain is the fixture of `common`.

use tendrel_core::Exact;
use tendrel_graph::FactorGraph;

pub use crate::common::chain;
use crate::common::{ints, q};

/// Two variables with the cardinalities `[2, 3]` and one factor on `[0, 1]`.
pub fn pair() -> anyhow::Result<FactorGraph<Exact>> {
    let table = vec![q(1, 2), q(1, 3), q(1, 5), q(2, 1), q(3, 1), q(5, 1)];
    Ok(FactorGraph::new(vec![2, 3], vec![(vec![0, 1], table)])?)
}

/// The chain with the table `[1, 0, 0, 1]` at each factor: an entry is 1 when its two variables have one value, and 0 in other cases.
pub fn indicator_chain() -> anyhow::Result<FactorGraph<Exact>> {
    let indicator = vec![q(1, 1), q(0, 1), q(0, 1), q(1, 1)];
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], indicator.clone()), (vec![1, 2], indicator)],
    )?)
}

/// Apart with weights: two variables of cardinality 2, factor 0 on `[0]` with the table `[1, 1]` and factor 1 on `[1]` with the table `[1, 2]`.
pub fn apart_with_weights() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2],
        vec![
            (vec![0], vec![q(1, 1), q(1, 1)]),
            (vec![1], vec![q(1, 1), q(2, 1)]),
        ],
    )?)
}

/// The chain with weights: the scopes of the chain, with the tables `[1, 1, 1, 1]` and `[1, 2, 1, 2]`.
pub fn chain_with_weights() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], vec![q(1, 1), q(1, 1), q(1, 1), q(1, 1)]),
            (vec![1, 2], vec![q(1, 1), q(2, 1), q(1, 1), q(2, 1)]),
        ],
    )?)
}

/// The triangle K: three variables of cardinality 2, factor 0 on `[0, 1]` with the table `[2, 1, 0, 1]`, factor 1 on `[1, 2]` with the table `[1, 0, 0, 1]` and factor 2 on `[2, 0]` with the table `[1, 0, 0, 1]`.
pub fn triangle_k() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], ints(&[2, 1, 0, 1])),
            (vec![1, 2], ints(&[1, 0, 0, 1])),
            (vec![2, 0], ints(&[1, 0, 0, 1])),
        ],
    )?)
}

/// The triangle J: the scopes and the tables of the triangle K, with the table `[1, 1, 0, 1]` at factor 0.
pub fn triangle_j() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], ints(&[1, 1, 0, 1])),
            (vec![1, 2], ints(&[1, 0, 0, 1])),
            (vec![2, 0], ints(&[1, 0, 0, 1])),
        ],
    )?)
}
