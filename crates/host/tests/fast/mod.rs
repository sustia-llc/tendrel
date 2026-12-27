//! The helpers of the `f64` lane, copied from the helpers of the test targets of the engine: the lift of an `Exact` value to `f64` and the exact value of an `f64`, the comparison of an `f64` value with an `Exact` value within a count of rounded operations, and that count for each belief of a tree.

#![allow(
    dead_code,
    reason = "each test target that includes this file uses a part of it"
)]

use std::collections::BTreeMap;

use num_traits::ToPrimitive;
use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, MessageId, levels};

/// The `f64` value nearest to `x`, from `to_f64` of `x`. When `to_f64` is `None`, it panics with a text that starts with `lift:` and holds the text of `x`.
pub fn lift(x: &Exact) -> f64 {
    x.to_f64()
        .unwrap_or_else(|| panic!("lift: `to_f64` of {x} is `None`"))
}

/// The exact value of `x`, or `None` when `x` is a NaN or an infinity.
pub fn to_exact(x: f64) -> Option<Exact> {
    Exact::from_float(x)
}

/// Whether `fast` is finite and the distance between its exact value and `exact` is at most `exact * bound / 2^52`. Both sides are `Exact` values. With `exact` of 0 the result is `true` only for a `fast` of zero, and with a negative `exact` it is `false`.
pub fn within(fast: f64, exact: &Exact, bound: u64) -> bool {
    let Some(found) = to_exact(fast) else {
        return false;
    };
    let distance = if &found >= exact {
        &found - exact
    } else {
        exact - &found
    };
    let scale = Exact::new(bound.into(), (1u64 << 52).into());
    distance <= exact * scale
}

/// The distance between the exact value of `fast` and `exact`, over `exact * 2^-52`, as an `f64`; `None` when `exact` is 0 or `fast` is not finite.
pub fn ratio(fast: f64, exact: &Exact) -> Option<f64> {
    let found = to_exact(fast)?;
    if *exact == Exact::from_integer(0.into()) {
        return None;
    }
    let distance = if &found >= exact {
        &found - exact
    } else {
        exact - &found
    };
    (distance * Exact::from_integer((1u64 << 52).into()) / exact).to_f64()
}

/// The count `E` of the belief of each variable of `graph`, in the order of the variable positions, where `graph` is a tree. The counts follow `levels(graph)`, with the inputs in the `Ok(Some(_))` of `FactorGraph::inputs` and of `FactorGraph::belief_inputs`. A message from a variable with `k` inputs has the sum of the counts of its inputs plus `k + extra`. A message from a factor to a variable of cardinality `c`, where the scope has `a` variables and the table has `T` entries, has the sum of the counts of its inputs plus `a + T / c + extra`. A belief with `k` inputs has the sum of the counts of its inputs plus `k`. It is `Err` when `graph` is no tree, when `levels`, `FactorGraph::inputs` or `FactorGraph::belief_inputs` returns an `Err`, when a variable of a scope has the cardinality 0, and when a sum overflows `u64`.
pub fn error_exponents<R>(graph: &FactorGraph<R>, extra: u64) -> anyhow::Result<Vec<u64>> {
    let schedule = levels(graph)?;
    let overflow = || anyhow::anyhow!("a count of rounded operations overflows u64");
    let mut held: BTreeMap<MessageId, u64> = BTreeMap::new();
    for level in schedule.levels() {
        for &message in level {
            let inputs = graph
                .inputs(message)?
                .ok_or_else(|| anyhow::anyhow!("the graph has no message {message}"))?;
            let mut count = extra;
            for input in &inputs {
                let of_input = held.get(input).ok_or_else(|| {
                    anyhow::anyhow!("{message} reads {input}, which no level before it holds")
                })?;
                count = count.checked_add(*of_input).ok_or_else(overflow)?;
            }
            let own = match message {
                MessageId::VariableToFactor { .. } => inputs.len(),
                MessageId::FactorToVariable { factor, variable } => {
                    let (scope, table) = graph
                        .factor(factor)
                        .ok_or_else(|| anyhow::anyhow!("the graph has no factor of {message}"))?;
                    let cardinality = graph
                        .cardinalities()
                        .get(variable.index())
                        .ok_or_else(|| anyhow::anyhow!("the graph has no variable of {message}"))?;
                    let terms = table.len().checked_div(*cardinality).ok_or_else(|| {
                        anyhow::anyhow!("the variable of {message} has the cardinality 0")
                    })?;
                    scope.len() + terms
                }
            };
            count = count
                .checked_add(u64::try_from(own)?)
                .ok_or_else(overflow)?;
            held.insert(message, count);
        }
    }
    let mut out = Vec::with_capacity(graph.cardinalities().len());
    for variable in graph.variables() {
        let inputs = graph
            .belief_inputs(variable)?
            .ok_or_else(|| anyhow::anyhow!("the graph has no variable {}", variable.index()))?;
        let mut count = u64::try_from(inputs.len())?;
        for input in &inputs {
            let of_input = held.get(input).ok_or_else(|| {
                anyhow::anyhow!(
                    "the belief of variable {} reads {input}, which no level holds",
                    variable.index()
                )
            })?;
            count = count.checked_add(*of_input).ok_or_else(overflow)?;
        }
        out.push(count);
    }
    Ok(out)
}
