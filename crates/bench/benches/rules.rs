//! The gungraun bench `rules` of `tendrel-bench`: the instruction counts of one call of a rule on `f64`, in six cases. `variable_to_factor` runs from variable 0 to factor 0 of `uniform_star(n, 2, &0.5)` for `n` of 257, 513 and 1025, with `n - 2` incoming messages. `belief` runs on variable 0 of that star for `n` of 1025, with `n - 1` incoming messages. `factor_to_variable` runs on factor 1, the first transition, towards variable 1 of the graph of `Family::Hmm` with `T` of 1024 and `K` of 4 and 16, with 1 incoming message. The incoming messages are those that `run_normalized` passes to the rule. The setup builds the graph, the index, the messages and the list of their slices, and the teardown checks and drops the result, so the measured function holds the call of the rule and no other work.

use gungraun::prelude::*;
use tendrel_bench::{read_hmm_cell, uniform_star};
use tendrel_graph::{FactorGraph, FactorId, Incidence, MessageId, VarId};
use tendrel_rules::{RulesError, belief, factor_to_variable, normalize, variable_to_factor};

/// The arguments of one call of a rule. Each reference is to a value that the setup leaks.
#[derive(Clone, Copy)]
pub(crate) struct Input {
    pub(crate) graph: &'static FactorGraph<f64>,
    incidence: &'static Incidence,
    pub(crate) variable: VarId,
    pub(crate) factor: FactorId,
    pub(crate) incoming: &'static [&'static [f64]],
}

/// The value of the message `id` of `graph` in a run of `run_normalized`: `normalize` of the rule of `id` on the values of the messages that `Incidence::inputs` gives for it, for a graph that is a tree and its index `incidence`.
fn message(graph: &FactorGraph<f64>, incidence: &Incidence, id: MessageId) -> Vec<f64> {
    let inputs: Vec<Vec<f64>> = incidence
        .inputs(graph, id)
        .expect("invariant: the graph holds the message")
        .into_iter()
        .map(|input| message(graph, incidence, input))
        .collect();
    let incoming: Vec<&[f64]> = inputs.iter().map(Vec::as_slice).collect();
    match id {
        MessageId::VariableToFactor { variable, factor } => {
            variable_to_factor(graph, incidence, variable, factor, &incoming)
        }
        MessageId::FactorToVariable { factor, variable } => {
            factor_to_variable(graph, factor, variable, &incoming)
        }
    }
    .and_then(|entries| normalize(&entries))
    .expect("invariant: the inputs are those of the message, and its entries have a sum above 0")
}

/// The input of a call on the variable and the factor at the positions `variable` and `factor` of `graph`, where the incoming messages are those of the list that `ids` gives for the index, the variable and the factor.
fn input(
    graph: FactorGraph<f64>,
    variable: usize,
    factor: usize,
    ids: impl Fn(&FactorGraph<f64>, &Incidence, VarId, FactorId) -> Option<Vec<MessageId>>,
) -> Input {
    let graph: &'static FactorGraph<f64> = Box::leak(Box::new(graph));
    let incidence: &'static Incidence = Box::leak(Box::new(
        graph
            .incidence()
            .expect("invariant: the lists of the index fit in memory"),
    ));
    let variable = graph
        .variables()
        .nth(variable)
        .expect("invariant: the graph has a variable at the position");
    let factor = graph
        .factors()
        .nth(factor)
        .expect("invariant: the graph has a factor at the position");
    let incoming: Vec<&'static [f64]> = ids(graph, incidence, variable, factor)
        .expect("invariant: the variable is in the scope of the factor")
        .into_iter()
        .map(|id| &*message(graph, incidence, id).leak())
        .collect();
    Input {
        graph,
        incidence,
        variable,
        factor,
        incoming: incoming.leak(),
    }
}

/// The graph of `uniform_star(n, 2, &0.5)`, for `n` of 3 or more.
fn star(n: usize) -> FactorGraph<f64> {
    uniform_star(n, 2, &0.5).expect("invariant: n is 3 or more")
}

/// The input of the message from variable 0 to factor 0 of `star(n)`.
pub(crate) fn star_message(n: usize) -> Input {
    input(star(n), 0, 0, |graph, incidence, variable, factor| {
        incidence.inputs(graph, MessageId::VariableToFactor { variable, factor })
    })
}

/// The input of the belief of variable 0 of `star(n)`.
pub(crate) fn star_belief(n: usize) -> Input {
    input(star(n), 0, 0, |_, incidence, variable, _| {
        incidence.belief_inputs(variable)
    })
}

/// The input of the message from factor 1 to variable 1 of the graph of `Family::Hmm` with `k` states and 1024 steps, for `k` of 4 and 16.
pub(crate) fn hmm_message(k: usize) -> Input {
    let data = read_hmm_cell(k, 1024).expect("invariant: the repository holds the three files");
    let graph = data
        .model
        .to_graph(&data.symbols)
        .expect("invariant: `read_hmm_cell` checked that each symbol is below k");
    input(graph, 1, 1, |graph, incidence, variable, factor| {
        incidence.inputs(graph, MessageId::FactorToVariable { factor, variable })
    })
}

/// Drops the result of a rule. It panics when the result is an error.
fn check(result: Result<Vec<f64>, RulesError>) {
    result.expect("invariant: the inputs are those that the rule reads");
}

#[library_benchmark(setup = star_message, teardown = check)]
#[bench::n257(257)]
#[bench::n513(513)]
#[bench::n1025(1025)]
fn star_variable_to_factor(input: Input) -> Result<Vec<f64>, RulesError> {
    variable_to_factor(
        input.graph,
        input.incidence,
        input.variable,
        input.factor,
        input.incoming,
    )
}

#[library_benchmark(setup = star_belief, teardown = check)]
#[bench::n1025(1025)]
fn star_variable_belief(input: Input) -> Result<Vec<f64>, RulesError> {
    belief(input.graph, input.incidence, input.variable, input.incoming)
}

#[library_benchmark(setup = hmm_message, teardown = check)]
#[bench::k4(4)]
#[bench::k16(16)]
fn hmm_factor_to_variable(input: Input) -> Result<Vec<f64>, RulesError> {
    factor_to_variable(input.graph, input.factor, input.variable, input.incoming)
}

library_benchmark_group!(
    name = rules,
    benchmarks = [
        star_variable_to_factor,
        star_variable_belief,
        hmm_factor_to_variable
    ]
);
main!(library_benchmark_groups = rules);
