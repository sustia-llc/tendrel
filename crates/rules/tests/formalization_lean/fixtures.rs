//! The fixtures of the witness tests over `Exact`: the pair, the pair with a zero row, the indicator chain, apart with weights, the chain with weights, the triangles K and J, the kernel chain, the chain of ones, the chain of zeros and ones and the chain with a zero row. The chain is the fixture of `common`. Also two helpers on a graph, which are the graph with evidence at one variable and the object of peluang for its assignments, and the sum of the entries of a rule result.

use peluang::finset::FinObj;
use tendrel_core::{Exact, Semiring};
use tendrel_graph::FactorGraph;

pub use crate::common::chain;
use crate::common::{Rule, ints, q};

/// Two variables with the cardinalities `[2, 3]` and one factor on `[0, 1]`.
pub fn pair() -> anyhow::Result<FactorGraph<Exact>> {
    let table = vec![q(1, 2), q(1, 3), q(1, 5), q(2, 1), q(3, 1), q(5, 1)];
    Ok(FactorGraph::new(vec![2, 3], vec![(vec![0, 1], table)])?)
}

/// The pair with a zero row: two variables with the cardinalities `[2, 2]` and one factor on `[0, 1]` with the table `[1/2, 1/2, 0, 0]`, which sums to 1 and where each entry of the value 1 of variable 0 is 0.
pub fn pair_half() -> anyhow::Result<FactorGraph<Exact>> {
    let table = vec![q(1, 2), q(1, 2), q(0, 1), q(0, 1)];
    Ok(FactorGraph::new(vec![2, 2], vec![(vec![0, 1], table)])?)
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

/// The kernel chain: the scopes of the chain, with the table `[1/8, 1/8, 1/4, 1/2]` at factor 0, which sums to 1, and the table `[1/3, 2/3, 3/4, 1/4]` at factor 1, where the two entries of each value of variable 1 sum to 1.
pub fn kernel_chain() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], vec![q(1, 8), q(1, 8), q(1, 4), q(1, 2)]),
            (vec![1, 2], vec![q(1, 3), q(2, 3), q(3, 4), q(1, 4)]),
        ],
    )?)
}

/// The chain of ones: the scopes of the chain, with the table `[1, 1, 1, 1]` at each factor.
pub fn chain_of_ones() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], ints(&[1, 1, 1, 1])),
            (vec![1, 2], ints(&[1, 1, 1, 1])),
        ],
    )?)
}

/// The chain of zeros and ones: the scopes of the chain, with the table `[0, 0, 0, 0]` at factor 0 and the table `[1, 1, 1, 1]` at factor 1.
pub fn chain_of_zeros_and_ones() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], ints(&[0, 0, 0, 0])),
            (vec![1, 2], ints(&[1, 1, 1, 1])),
        ],
    )?)
}

/// The scopes of the chain, with the table `first` at factor 0 and the table `[1/2, 1/3, 1/5, 1/7]` of the chain at factor 1.
fn chain_with_factor_0(first: &[i64]) -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], ints(first)),
            (vec![1, 2], vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7)]),
        ],
    )?)
}

/// The chain with a zero row: the chain with the table `[1, 2, 0, 0]` at factor 0, where each entry of the value 1 of variable 0 is 0.
pub fn chain_with_a_zero_row() -> anyhow::Result<FactorGraph<Exact>> {
    chain_with_factor_0(&[1, 2, 0, 0])
}

/// `graph` with one more factor, last in the list of factors. Its scope is `[e]`, and its table holds 1 at the value `y` and 0 at each other value. The result is `Err` when `graph` has no variable at the position `e`, when `y` is not below the cardinality of that variable, and when `factor` of `graph` is `None` for an identifier of `factors()`.
pub fn clamped(
    graph: &FactorGraph<Exact>,
    e: usize,
    y: usize,
) -> anyhow::Result<FactorGraph<Exact>> {
    let cardinality = *graph
        .cardinalities()
        .get(e)
        .ok_or_else(|| anyhow::anyhow!("the graph has no variable {e}"))?;
    anyhow::ensure!(
        y < cardinality,
        "the variable {e} has {cardinality} values, and no value {y}"
    );
    let mut factors: Vec<(Vec<usize>, Vec<Exact>)> = graph
        .factors()
        .map(|factor| {
            graph
                .factor(factor)
                .map(|(scope, table)| (scope.to_vec(), table.to_vec()))
                .ok_or_else(|| {
                    anyhow::anyhow!(
                        "`factor` of the graph is None for the factor {} of `factors()`",
                        factor.index()
                    )
                })
        })
        .collect::<anyhow::Result<_>>()?;
    let indicator = (0..cardinality)
        .map(|value| q(i64::from(value == y), 1))
        .collect();
    factors.push((vec![e], indicator));
    Ok(FactorGraph::new(graph.cardinalities().to_vec(), factors)?)
}

/// The object of peluang for the assignments of `graph`: the tensor of `FinObj::new(c)` for each cardinality `c` of `graph`, in the order of the variable positions, which is `FinObj::unit()` for a graph with no variable.
pub fn joint_object<R>(graph: &FactorGraph<R>) -> anyhow::Result<FinObj> {
    let mut object = FinObj::unit();
    for &cardinality in graph.cardinalities() {
        object = object.tensor(&FinObj::new(cardinality))?;
    }
    Ok(object)
}

/// The list of one entry that holds the sum of the entries of `values`, from the zero of `Exact` with `Semiring::add`, or the `Err` of `values`.
pub fn sum_of(values: &Rule) -> Rule {
    values.clone().map(|entries| {
        vec![
            entries
                .iter()
                .fold(<Exact as Semiring>::zero(), |sum, entry| {
                    Semiring::add(&sum, entry)
                }),
        ]
    })
}
