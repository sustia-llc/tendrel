//! The brute-force marginal of a variable of a factor graph, the brute-force joint of a factor graph, two synchronous sum-product rules, which are the message from a variable to a factor and the message from a factor to a variable, and the belief of a variable. Each one is over a `Semiring`. The rule of a message from a variable and the belief take the index `Incidence` of the graph. Also `normalize`, which divides a list of values by its sum, over a `ProbCarrier`. Also two functions over a carrier that is a `ProbCarrier` and a `Prob` of peluang: `joint_state`, the joint of a factor graph as a state of peluang, and `brute_force_conditional`, a column of the conditional of peluang on the state of two variables.

use std::collections::TryReserveError;

use peluang::conditional::conditional;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use tendrel_core::{ProbCarrier, Semiring};
use tendrel_graph::{FactorGraph, FactorId, Incidence, VarId};
use thiserror::Error;

/// The reason for which `brute_force_marginal`, `brute_force_joint`, `variable_to_factor`, `factor_to_variable`, `belief` or `normalize` rejects its input.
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
    /// The reservation of the list that `list` names, of `cardinality` entries, failed with `source`. With the `list` value `"result"`, the list is the result of the function, and `cardinality` is the entry count of that result. With `"assignment"`, the list is the assignment of `brute_force_marginal` or of `brute_force_joint`, and `cardinality` is the count of the variables of the graph. With `"incoming"`, the list holds the messages of `incoming` of `factor_to_variable` with their places in the scope, and `cardinality` is the length of `incoming`. With `"scope"`, the list is the assignment of the scope of `factor_to_variable`, and `cardinality` is the count of the variables of the scope. For a carrier whose values take no memory, no reservation of a result fails.
    #[error("no memory for the {list} list of {cardinality} entries")]
    Allocation {
        list: &'static str,
        cardinality: usize,
        source: TryReserveError,
    },
    /// The sum of the values of `normalize` is the zero of the carrier, or the division of a value by that sum has no result.
    #[error("the sum of the values is zero, or a value has no quotient by the sum")]
    ZeroSum,
}

/// The reason for which `joint_state` or `brute_force_conditional` rejects its input.
#[derive(Debug, Error)]
pub enum ReferenceError {
    /// A check of this crate failed with the error `0`.
    #[error(transparent)]
    Rules(#[from] RulesError),
    /// A call of peluang returned the error `0`.
    #[error(transparent)]
    Peluang(#[from] peluang::error::Error),
    /// The variable at the position `variable` has no value `value`: `value` is not below its cardinality.
    #[error("the variable {variable} has no value {value}")]
    UnknownValue { variable: usize, value: usize },
}

/// The marginal of `variable` in `graph`, not normalised, with one entry for each value of `variable`. Entry `x` is the sum, over each assignment of all variables of the graph that gives `variable` the value `x`, of the product of the entries of all factors at that assignment. The assignment count is 0 when a variable of the graph has the cardinality 0, and the product of all cardinalities in other cases. The checks run in the order `UnknownVariable`, `AssignmentCountOverflow`, `Allocation` with the list `"result"`, `Allocation` with the list `"assignment"`, which holds one value for each variable of the graph.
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
            list: "result",
            cardinality,
            source,
        })?;
    marginal.resize(cardinality, R::zero());
    let mut assignment: Vec<usize> = Vec::new();
    assignment
        .try_reserve_exact(cardinalities.len())
        .map_err(|source| RulesError::Allocation {
            list: "assignment",
            cardinality: cardinalities.len(),
            source,
        })?;
    assignment.resize(cardinalities.len(), 0);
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

/// The joint of `graph`, not normalised, with one entry for each assignment of all variables of the graph. Entry `i` is the product of the entries of all factors at assignment `i`, which is `R::one()` for a graph with no factor. Assignment `i` holds the digits of `i` in the cardinalities of the graph, where the last variable changes fastest, which is the order of `brute_force_marginal`. The assignment count is 0 when a variable of the graph has the cardinality 0, and the product of all cardinalities in other cases, which is 1 for a graph with no variable. The checks run in the order `AssignmentCountOverflow`, `Allocation` with the list `"result"`, `Allocation` with the list `"assignment"`, which holds one value for each variable of the graph.
pub fn brute_force_joint<R: Semiring>(graph: &FactorGraph<R>) -> Result<Vec<R>, RulesError> {
    let cardinalities = graph.cardinalities();
    let assignment_count = if cardinalities.contains(&0) {
        0
    } else {
        cardinalities
            .iter()
            .try_fold(1usize, |count, &c| count.checked_mul(c))
            .ok_or(RulesError::AssignmentCountOverflow)?
    };
    let mut joint = Vec::new();
    joint
        .try_reserve_exact(assignment_count)
        .map_err(|source| RulesError::Allocation {
            list: "result",
            cardinality: assignment_count,
            source,
        })?;
    let mut assignment: Vec<usize> = Vec::new();
    assignment
        .try_reserve_exact(cardinalities.len())
        .map_err(|source| RulesError::Allocation {
            list: "assignment",
            cardinality: cardinalities.len(),
            source,
        })?;
    assignment.resize(cardinalities.len(), 0);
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
        joint.push(term);
    }
    Ok(joint)
}

/// The values of `values` over their sum, with one entry for each entry of `values`. The sum starts at `P::zero()` and takes each entry of `values` in order with `Semiring::add`. Entry `i` is `div_checked` of entry `i` of `values` by the sum. The result is `Err(ZeroSum)` when the sum is `P::zero()`, which holds for an empty `values`, and when `div_checked` returns `None` for an entry. The checks run in the order `ZeroSum` for the sum, `Allocation` with the list `"result"`, `ZeroSum` at the first entry with no quotient.
pub fn normalize<P: ProbCarrier>(values: &[P]) -> Result<Vec<P>, RulesError> {
    let sum = values
        .iter()
        .fold(P::zero(), |total, value| total.add(value));
    if sum == P::zero() {
        return Err(RulesError::ZeroSum);
    }
    let mut out = Vec::new();
    out.try_reserve_exact(values.len())
        .map_err(|source| RulesError::Allocation {
            list: "result",
            cardinality: values.len(),
            source,
        })?;
    for value in values {
        out.push(value.div_checked(&sum).ok_or(RulesError::ZeroSum)?);
    }
    Ok(out)
}

/// The joint of `graph` as a state of peluang: `Kernel::state` on the tensor of `FinObj::new(c)` for each cardinality `c` of `graph`, in the order of the variable positions, with `normalize` of `brute_force_joint` of `graph` as its weights. The checks run in the order of `brute_force_joint`, of `normalize`, of `FinObj::tensor` for each variable, and of `Kernel::state`. An error of the first two is `Rules`, and an error of the last two is `Peluang`.
pub fn joint_state<P: ProbCarrier + peluang::prob::Prob>(
    graph: &FactorGraph<P>,
) -> Result<Kernel<P>, ReferenceError> {
    let weights = normalize(&brute_force_joint(graph)?)?;
    let mut object = FinObj::unit();
    for &cardinality in graph.cardinalities() {
        object = object.tensor(&FinObj::new(cardinality))?;
    }
    Ok(Kernel::state(object, weights)?)
}

/// Column `value` of the conditional of peluang on the pair state of `evidence` and `variable` in `graph`, with one entry for each value of `variable`, where the state is `joint_state(graph)`. The pair state is `Kernel::select` of the state at the position of `evidence` then the position of `variable`, which for one position for both gives the zero of the carrier to each pair of two different values, and the conditional is `conditional` of the pair state. When the mass of the pair state at `value` of `evidence` is the zero of the carrier, each entry is the uniform weight of peluang, which is 1 over the cardinality of `variable`. The checks run in the order `Rules(UnknownVariable)` for `evidence`, `Rules(UnknownVariable)` for `variable`, `UnknownValue` when `value` is not below the cardinality of `evidence`, the checks of `joint_state`, and those of the calls of peluang, which give `Peluang`.
pub fn brute_force_conditional<P: ProbCarrier + peluang::prob::Prob>(
    graph: &FactorGraph<P>,
    evidence: VarId,
    value: usize,
    variable: VarId,
) -> Result<Vec<P>, ReferenceError> {
    let cardinalities = graph.cardinalities();
    let (e, v) = (evidence.index(), variable.index());
    let of_evidence = *cardinalities
        .get(e)
        .ok_or(RulesError::UnknownVariable { variable: e })?;
    let of_variable = *cardinalities
        .get(v)
        .ok_or(RulesError::UnknownVariable { variable: v })?;
    if value >= of_evidence {
        return Err(ReferenceError::UnknownValue { variable: e, value });
    }
    let state = joint_state(graph)?;
    let (x, y) = (FinObj::new(of_evidence), FinObj::new(of_variable));
    let pair = state.select(&[e, v])?;
    let cond = conditional(&pair, &x, &y)?;
    let column = cond.column(value).expect(
        "invariant: the conditional has one column for each value of `evidence`, and `value` \
         is below the cardinality of `evidence`",
    );
    Ok(column.to_vec())
}

/// The message from `variable` to `factor` in `graph`, with one entry for each value of `variable`, where `incidence` is the index in the `Ok` of `graph.incidence()`. Entry `x` is the product of entry `x` of each message of `incoming`, and `R::one()` when `incoming` is empty. `incoming` holds one message for each factor other than `factor` with `variable` in its scope, in the order of the factor positions. The checks run in the order `UnknownVariable`, `UnknownFactor`, `NotInScope`, `InputCount`, `MessageLength` at the first position of `incoming` that fails, `Allocation` with the list `"result"`. The count that `InputCount` expects is the count of the factors other than `factor` in `incidence.factors_of(variable)`, and 0 when that is `None`.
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
            list: "result",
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

/// The message from `factor` to `variable` in `graph`, with one entry for each value of `variable`. Entry `x` is the sum, over each assignment of the scope of `factor` that gives `variable` the value `x`, of the table entry times one entry of each message of `incoming`: the entry at the value that the assignment gives to the variable of that message. `incoming` holds one message for each variable of the scope other than `variable`, in the order of the scope. The checks run in the order `UnknownFactor`, `UnknownVariable`, `NotInScope`, `InputCount`, `Allocation` with the list `"incoming"`, which holds the messages of `incoming` with their places in the scope, `MessageLength` at the first position of `incoming` that fails, `Allocation` with the list `"result"`, `Allocation` with the list `"scope"`, which is the assignment of the scope and holds one value for each variable of the scope.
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
    let mut slots: Vec<(usize, &[R])> = Vec::new();
    slots
        .try_reserve_exact(incoming.len())
        .map_err(|source| RulesError::Allocation {
            list: "incoming",
            cardinality: incoming.len(),
            source,
        })?;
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
            list: "result",
            cardinality,
            source,
        })?;
    out.resize(cardinality, R::zero());
    let mut values: Vec<usize> = Vec::new();
    values
        .try_reserve_exact(scope.len())
        .map_err(|source| RulesError::Allocation {
            list: "scope",
            cardinality: scope.len(),
            source,
        })?;
    values.resize(scope.len(), 0);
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

/// The belief of `variable` in `graph`, with one entry for each value of `variable`, where `incidence` is the index in the `Ok` of `graph.incidence()`. Entry `x` is the product of entry `x` of each message of `incoming`, and `R::one()` when `incoming` is empty. `incoming` holds one message for each factor with `variable` in its scope, in the order of the factor positions. The checks run in the order `UnknownVariable`, `InputCount`, `MessageLength` at the first position of `incoming` that fails, `Allocation` with the list `"result"`. The count that `InputCount` expects is the length of `incidence.factors_of(variable)`, and 0 when that is `None`.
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
            list: "result",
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
