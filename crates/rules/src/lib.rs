//! The brute-force marginal of a variable of a factor graph, over a semiring.

use std::collections::TryReserveError;

use tendrel_core::Semiring;
use tendrel_graph::{FactorGraph, VarId};
use thiserror::Error;

/// The reason for which `brute_force_marginal` rejects its input.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum RulesError {
    /// The graph has no variable at the position `variable`.
    #[error("the graph has no variable {variable}")]
    UnknownVariable { variable: usize },
    /// The product of the cardinalities of all variables of the graph overflows `usize`, and no cardinality is 0.
    #[error("the assignment count of the graph overflows usize")]
    AssignmentCountOverflow,
    /// The reservation of a result of `cardinality` entries failed with `source`.
    #[error("no memory for a marginal of {cardinality} entries")]
    Allocation {
        cardinality: usize,
        source: TryReserveError,
    },
}

/// The marginal of `variable` in `graph`, not normalised, with one entry for each value of `variable`. Entry `x` is the sum, over each assignment of all variables of the graph that gives `variable` the value `x`, of the product of the entries of all factors at that assignment. The assignment count is 0 when a variable of the graph has the cardinality 0, and the product of all cardinalities in other cases. The checks run in the order `UnknownVariable`, `AssignmentCountOverflow`, `Allocation`.
pub fn brute_force_marginal<R: Semiring>(
    graph: &FactorGraph<R>,
    variable: VarId,
) -> Result<Vec<R>, RulesError> {
    let cardinalities = graph.cardinalities();
    let position = variable.index();
    let cardinality = *cardinalities
        .get(position)
        .ok_or(RulesError::UnknownVariable { variable: position })?;
    let assignment_count = if cardinalities.contains(&0) {
        0
    } else {
        cardinalities
            .iter()
            .try_fold(1usize, |count, &c| count.checked_mul(c))
            .ok_or(RulesError::AssignmentCountOverflow)?
    };
    let mut marginal = Vec::new();
    marginal
        .try_reserve_exact(cardinality)
        .map_err(|source| RulesError::Allocation {
            cardinality,
            source,
        })?;
    marginal.resize(cardinality, R::zero());
    let mut assignment = vec![0usize; cardinalities.len()];
    for index in 0..assignment_count {
        let mut rest = index;
        for (value, &c) in assignment.iter_mut().zip(cardinalities).rev() {
            *value = rest % c;
            rest /= c;
        }
        let mut term = R::one();
        for factor in graph.factors() {
            let entry = graph.entry(factor, &assignment).expect(
                "invariant: the assignment holds one value below its cardinality for each \
                 variable of the graph, and the factor identifier comes from the same graph",
            );
            term = term.mul(entry);
        }
        let x = assignment[position];
        marginal[x] = marginal[x].add(&term);
    }
    Ok(marginal)
}
