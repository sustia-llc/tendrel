//! The brute-force marginal of a variable of a factor graph, two synchronous sum-product rules, which are the message from a variable to a factor and the message from a factor to a variable, and the belief of a variable. Each one is over a semiring. The rule of a message from a variable and the belief take the index `Incidence` of the graph.

use std::collections::TryReserveError;

use tendrel_core::Semiring;
use tendrel_graph::{FactorGraph, FactorId, Incidence, VarId};
use thiserror::Error;

/// The reason for which `brute_force_marginal`, `variable_to_factor`, `factor_to_variable` or `belief` rejects its input.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum RulesError {
    /// The graph has no variable at the position `variable`.
    #[error("the graph has no variable {variable}")]
    UnknownVariable { variable: usize },
    /// The graph has no factor at the position `factor`.
    #[error("the graph has no factor {factor}")]
    UnknownFactor { factor: usize },
    /// The scope of the factor at the position `factor` does not hold `variable`.
    #[error("the scope of factor {factor} does not hold the variable {variable}")]
    NotInScope { factor: usize, variable: usize },
    /// `incoming` holds `found` messages, and the rule takes `expected` messages.
    #[error("{found} incoming messages, expected {expected}")]
    InputCount { expected: usize, found: usize },
    /// The message at the position `input` of `incoming` holds `found` entries, and the cardinality of its variable is `expected`.
    #[error("the incoming message {input} has {found} entries, expected {expected}")]
    MessageLength {
        input: usize,
        expected: usize,
        found: usize,
    },
    /// The product of the cardinalities of all variables of the graph overflows `usize`, and no cardinality is 0.
    #[error("the assignment count of the graph overflows usize")]
    AssignmentCountOverflow,
    /// The reservation of a result of `cardinality` entries failed with `source`.
    #[error("no memory for a result of {cardinality} entries")]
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

/// The message from `variable` to `factor` in `graph`, with one entry for each value of `variable`, where `incidence` is the value of `graph.incidence()`. Entry `x` is the product of entry `x` of each message of `incoming`, and `R::one()` when `incoming` is empty. `incoming` holds one message for each factor other than `factor` with `variable` in its scope, in the order of the factor positions. The checks run in the order `UnknownVariable`, `UnknownFactor`, `NotInScope`, `InputCount`, `MessageLength` at the first position of `incoming` that fails, `Allocation`. The count that `InputCount` expects is the count of the factors other than `factor` in `incidence.factors_of(variable)`, and 0 when that is `None`.
pub fn variable_to_factor<R: Semiring>(
    graph: &FactorGraph<R>,
    incidence: &Incidence,
    variable: VarId,
    factor: FactorId,
    incoming: &[&[R]],
) -> Result<Vec<R>, RulesError> {
    let position = variable.index();
    let cardinality = *graph
        .cardinalities()
        .get(position)
        .ok_or(RulesError::UnknownVariable { variable: position })?;
    let scope = graph.scope(factor).ok_or(RulesError::UnknownFactor {
        factor: factor.index(),
    })?;
    if !scope.contains(&position) {
        return Err(RulesError::NotInScope {
            factor: factor.index(),
            variable: position,
        });
    }
    let expected = incidence.factors_of(variable).map_or(0, |factors| {
        factors.iter().filter(|&&other| other != factor).count()
    });
    if incoming.len() != expected {
        return Err(RulesError::InputCount {
            expected,
            found: incoming.len(),
        });
    }
    for (input, message) in incoming.iter().enumerate() {
        if message.len() != cardinality {
            return Err(RulesError::MessageLength {
                input,
                expected: cardinality,
                found: message.len(),
            });
        }
    }
    let mut out = Vec::new();
    out.try_reserve_exact(cardinality)
        .map_err(|source| RulesError::Allocation {
            cardinality,
            source,
        })?;
    out.resize(cardinality, R::one());
    for message in incoming {
        for (entry, other) in out.iter_mut().zip(message.iter()) {
            *entry = entry.mul(other);
        }
    }
    Ok(out)
}

/// The message from `factor` to `variable` in `graph`, with one entry for each value of `variable`. Entry `x` is the sum, over each assignment of the scope of `factor` that gives `variable` the value `x`, of the table entry times one entry of each message of `incoming`: the entry at the value that the assignment gives to the variable of that message. `incoming` holds one message for each variable of the scope other than `variable`, in the order of the scope. The checks run in the order `UnknownFactor`, `UnknownVariable`, `NotInScope`, `InputCount`, `MessageLength` at the first position of `incoming` that fails, `Allocation`.
pub fn factor_to_variable<R: Semiring>(
    graph: &FactorGraph<R>,
    factor: FactorId,
    variable: VarId,
    incoming: &[&[R]],
) -> Result<Vec<R>, RulesError> {
    let cardinalities = graph.cardinalities();
    let position = variable.index();
    let (scope, table) = graph.factor(factor).ok_or(RulesError::UnknownFactor {
        factor: factor.index(),
    })?;
    let cardinality = *cardinalities
        .get(position)
        .ok_or(RulesError::UnknownVariable { variable: position })?;
    let target =
        scope
            .iter()
            .position(|&other| other == position)
            .ok_or(RulesError::NotInScope {
                factor: factor.index(),
                variable: position,
            })?;
    if incoming.len() + 1 != scope.len() {
        return Err(RulesError::InputCount {
            expected: scope.len() - 1,
            found: incoming.len(),
        });
    }
    let others = scope
        .iter()
        .enumerate()
        .filter(|&(place, _)| place != target);
    let mut slots: Vec<(usize, &[R])> = Vec::with_capacity(incoming.len());
    for (input, ((place, &other), &message)) in others.zip(incoming.iter()).enumerate() {
        // In bounds: `FactorGraph::new` accepts a scope only when the graph has a variable at each position that it names.
        let expected = cardinalities[other];
        if message.len() != expected {
            return Err(RulesError::MessageLength {
                input,
                expected,
                found: message.len(),
            });
        }
        slots.push((place, message));
    }
    let mut out = Vec::new();
    out.try_reserve_exact(cardinality)
        .map_err(|source| RulesError::Allocation {
            cardinality,
            source,
        })?;
    out.resize(cardinality, R::zero());
    let mut values = vec![0usize; scope.len()];
    for (index, entry) in table.iter().enumerate() {
        let mut rest = index;
        for (value, &other) in values.iter_mut().zip(scope).rev() {
            // In bounds: `FactorGraph::new` accepts a scope only when the graph has a variable at each position that it names. Not zero: `FactorGraph::new` accepts only an empty table when a variable of the scope has the cardinality 0, and this loop has a table entry.
            *value = rest % cardinalities[other];
            rest /= cardinalities[other];
        }
        let mut term = entry.clone();
        for &(place, message) in &slots {
            // In bounds: `place` is a position of the scope, and `values` holds one value for each. `FactorGraph::new` accepts a table only when its length is the product of the cardinalities of the scope, so `index` is below that product and each value is below the cardinality of its variable, which is the length of `message` after the `MessageLength` check.
            term = term.mul(&message[values[place]]);
        }
        // In bounds: `target` is a position of the scope. By the table length that `FactorGraph::new` accepts, the value of `variable` is below its cardinality, which is the length of `out`.
        let x = values[target];
        out[x] = out[x].add(&term);
    }
    Ok(out)
}

/// The belief of `variable` in `graph`, with one entry for each value of `variable`, where `incidence` is the value of `graph.incidence()`. Entry `x` is the product of entry `x` of each message of `incoming`, and `R::one()` when `incoming` is empty. `incoming` holds one message for each factor with `variable` in its scope, in the order of the factor positions. The checks run in the order `UnknownVariable`, `InputCount`, `MessageLength` at the first position of `incoming` that fails, `Allocation`. The count that `InputCount` expects is the length of `incidence.factors_of(variable)`, and 0 when that is `None`.
pub fn belief<R: Semiring>(
    graph: &FactorGraph<R>,
    incidence: &Incidence,
    variable: VarId,
    incoming: &[&[R]],
) -> Result<Vec<R>, RulesError> {
    let position = variable.index();
    let cardinality = *graph
        .cardinalities()
        .get(position)
        .ok_or(RulesError::UnknownVariable { variable: position })?;
    let expected = incidence.factors_of(variable).map_or(0, <[_]>::len);
    if incoming.len() != expected {
        return Err(RulesError::InputCount {
            expected,
            found: incoming.len(),
        });
    }
    if let Some((input, message)) = incoming
        .iter()
        .enumerate()
        .find(|(_, message)| message.len() != cardinality)
    {
        return Err(RulesError::MessageLength {
            input,
            expected: cardinality,
            found: message.len(),
        });
    }
    let mut out = Vec::new();
    out.try_reserve_exact(cardinality)
        .map_err(|source| RulesError::Allocation {
            cardinality,
            source,
        })?;
    out.resize(cardinality, R::one());
    for message in incoming {
        for (entry, other) in out.iter_mut().zip(message.iter()) {
            *entry = entry.mul(other);
        }
    }
    Ok(out)
}
