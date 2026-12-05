//! The helpers that the test targets `messages`, `formalization_lean` and `beliefs` share: `Exact` values, the identifiers of a fixture graph, the star, the chain and T3 with the hand marginals of each one, the report that collects the mismatches of one test, one rule call on held messages, the belief at a variable, the beliefs after a count of rounds, and the messages after a count of rounds.

use std::fmt::Debug;

use tendrel_core::{Exact, Semiring};
use tendrel_graph::{FactorGraph, FactorId, GraphError, Incidence, VarId};
use tendrel_rules::{RulesError, factor_to_variable, variable_to_factor};

/// The result of one rule call.
pub type Rule = Result<Vec<Exact>, RulesError>;

/// The belief at one variable: its entries, or the text that says why the test has no belief.
#[allow(dead_code, reason = "the test target `messages` uses no `Belief`")]
pub type Belief = Result<Vec<Exact>, String>;

/// One message of `messages_from`: its entries, or the text that says why the round has no entries for it.
#[allow(
    dead_code,
    reason = "two of the three test targets that include this file use no `Message`"
)]
pub type Message = Belief;

pub fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

#[allow(dead_code, reason = "the test target `messages` calls no `ints`")]
pub fn ints(values: &[i64]) -> Vec<Exact> {
    values.iter().map(|&value| q(value, 1)).collect()
}

fn show(values: &[Exact]) -> String {
    let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
    format!("[{}]", parts.join(", "))
}

fn show_result(observed: &Rule) -> String {
    match observed {
        Ok(values) => format!("Ok({})", show(values)),
        Err(error) => format!("Err({error:?})"),
    }
}

#[allow(
    dead_code,
    reason = "the test target `messages` calls no `show_belief`"
)]
fn show_belief(observed: Option<&Belief>) -> String {
    match observed {
        Some(Ok(values)) => show(values),
        Some(Err(reason)) => format!("no belief ({reason})"),
        None => "no belief (the list of beliefs has no entry for the variable)".to_owned(),
    }
}

#[allow(
    dead_code,
    reason = "two of the three test targets that include this file call no `show_message`"
)]
fn show_message(observed: Option<&Message>) -> String {
    match observed {
        Some(Ok(values)) => show(values),
        Some(Err(reason)) => format!("no message ({reason})"),
        None => "no message (the family has no slot for it)".to_owned(),
    }
}

/// The mismatches of one test. `finish` fails the test with each of them. A report that is dropped with no `finish` call fails the test, except while the thread panics.
#[derive(Default)]
pub struct Report {
    failures: Vec<String>,
    finished: bool,
}

impl Report {
    pub fn value(&mut self, what: &str, observed: &Rule, expected: &[Exact]) {
        let equal = matches!(observed, Ok(values) if values.as_slice() == expected);
        if !equal {
            self.failures.push(format!(
                "{what}: observed {}, expected Ok({})",
                show_result(observed),
                show(expected)
            ));
        }
    }

    #[allow(
        dead_code,
        reason = "two of the three test targets that include this file call no `error`"
    )]
    pub fn error(&mut self, what: &str, observed: &Rule, expected: &RulesError) {
        if observed.as_ref() != Err(expected) {
            self.failures.push(format!(
                "{what}: observed {}, expected Err({expected:?})",
                show_result(observed)
            ));
        }
    }

    #[allow(
        dead_code,
        reason = "two of the three test targets that include this file call no `built`"
    )]
    pub fn built<R>(&mut self, what: &str, observed: &Result<FactorGraph<R>, GraphError>) {
        if let Err(error) = observed {
            self.failures
                .push(format!("{what}: observed Err({error:?}), expected Ok"));
        }
    }

    /// Adds one line when `observed` is not `==` to `expected`.
    #[allow(dead_code, reason = "the test target `messages` calls no `same`")]
    pub fn same<T: PartialEq + Debug>(&mut self, what: &str, observed: &T, expected: &T) {
        if observed != expected {
            self.failures.push(format!(
                "{what}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }

    /// Adds one line when `observed` is not `Ok` of the entries `expected`. The line holds `what`, the entries of `observed` or the text of its `Err`, and `expected`.
    #[allow(
        dead_code,
        reason = "two of the three test targets that include this file call no `values`"
    )]
    pub fn values(
        &mut self,
        what: &str,
        observed: &Result<Vec<Exact>, String>,
        expected: &[Exact],
    ) {
        let equal = matches!(observed, Ok(values) if values.as_slice() == expected);
        if !equal {
            let shown = match observed {
                Ok(values) => show(values),
                Err(reason) => format!("no value ({reason})"),
            };
            self.failures.push(format!(
                "{what}: observed {shown}, expected {}",
                show(expected)
            ));
        }
    }

    /// Adds one line when `observed` is not `Some(Ok(_))` of the entries `expected`.
    #[allow(dead_code, reason = "the test target `messages` calls no `belief`")]
    pub fn belief(&mut self, what: &str, observed: Option<&Belief>, expected: &[Exact]) {
        self.entries(what, observed, expected, show_belief);
    }

    /// Adds one line when `observed` is not `Some(Ok(_))` of the entries `expected`. The line holds `what`, the text that `show_observed` returns for `observed`, and `expected`.
    #[allow(dead_code, reason = "the test target `messages` calls no `entries`")]
    fn entries(
        &mut self,
        what: &str,
        observed: Option<&Belief>,
        expected: &[Exact],
        show_observed: fn(Option<&Belief>) -> String,
    ) {
        let equal = matches!(observed, Some(Ok(values)) if values.as_slice() == expected);
        if !equal {
            self.failures.push(format!(
                "{what}: observed {}, expected {}",
                show_observed(observed),
                show(expected)
            ));
        }
    }

    /// Adds one line when `belief` is not `Some(Ok(_))`, when `marginal`, a result of `brute_force_marginal`, is not `Ok(_)`, and when the two hold entries that are not `==`.
    #[allow(
        dead_code,
        reason = "the test target `messages` calls no `belief_is_marginal`"
    )]
    pub fn belief_is_marginal(&mut self, what: &str, belief: Option<&Belief>, marginal: &Rule) {
        let equal = matches!((belief, marginal), (Some(Ok(b)), Ok(m)) if b == m);
        if !equal {
            self.failures.push(format!(
                "{what}: observed belief {}, observed brute_force_marginal {}, expected the two to be equal",
                show_belief(belief),
                show_result(marginal)
            ));
        }
    }

    /// Adds one line when `belief` is not `Some(Ok(_))` with an entry at the position `entry`, when `marginal`, a result of `brute_force_marginal`, is not `Ok(_)` with an entry at that position, or when the two entries are `==`.
    #[allow(
        dead_code,
        reason = "two of the three test targets that include this file call no `belief_entry_is_not_marginal`"
    )]
    pub fn belief_entry_is_not_marginal(
        &mut self,
        what: &str,
        belief: Option<&Belief>,
        marginal: &Rule,
        entry: usize,
    ) {
        let of_belief = match belief {
            Some(Ok(values)) => values.get(entry),
            _ => None,
        };
        let of_marginal = match marginal {
            Ok(values) => values.get(entry),
            Err(_) => None,
        };
        let differ = matches!((of_belief, of_marginal), (Some(b), Some(m)) if b != m);
        if !differ {
            let shown_belief = match of_belief {
                Some(value) => value.to_string(),
                None => format!("no entry {entry} of {}", show_belief(belief)),
            };
            let shown_marginal = match of_marginal {
                Some(value) => value.to_string(),
                None => format!("no entry {entry} of {}", show_result(marginal)),
            };
            self.failures.push(format!(
                "{what}: observed belief entry {shown_belief}, observed brute_force_marginal entry {shown_marginal}, expected two entries that are not equal"
            ));
        }
    }

    /// Adds one line when `observed`, a message of `messages_from`, is not `Some(Ok(_))` of the entries `expected`.
    #[allow(
        dead_code,
        reason = "two of the three test targets that include this file call no `message`"
    )]
    pub fn message(&mut self, what: &str, observed: Option<&Message>, expected: &[Exact]) {
        self.entries(what, observed, expected, show_message);
    }

    /// One rule call of a test in level order, on inputs with their names. With each input `Some(Ok(_))`, it calls `rule` on the input messages, adds one line when the result is not `Ok(_)` of `expected`, and returns `Some` of the result. In other cases it makes no call, adds one line "not computed" that names each input that is not `Some(Ok(_))`, and returns `None`.
    #[allow(
        dead_code,
        reason = "two of the three test targets that include this file call no `call`"
    )]
    pub fn call(
        &mut self,
        name: &str,
        inputs: &[(&str, &Option<Rule>)],
        expected: &[Exact],
        rule: impl FnOnce(&[&[Exact]]) -> Rule,
    ) -> Option<Rule> {
        let messages: Vec<&Option<Rule>> = inputs.iter().map(|&(_, message)| message).collect();
        let observed = apply(&messages, rule);
        match &observed {
            Some(result) => self.value(name, result, expected),
            None => {
                let failed: Vec<&str> = inputs
                    .iter()
                    .filter(|(_, message)| !matches!(message, Some(Ok(_))))
                    .map(|&(input, _)| input)
                    .collect();
                self.failures.push(format!(
                    "{name}: not computed, with no value of the input {}, expected Ok({})",
                    failed.join(", "),
                    show(expected)
                ));
            }
        }
        observed
    }

    pub fn finish(mut self) {
        self.finished = true;
        assert!(
            self.failures.is_empty(),
            "{} mismatch(es):\n{}",
            self.failures.len(),
            self.failures.join("\n")
        );
    }
}

impl Drop for Report {
    fn drop(&mut self) {
        assert!(
            self.finished || std::thread::panicking(),
            "a Report was dropped with no finish() call, with {} mismatch(es):\n{}",
            self.failures.len(),
            self.failures.join("\n")
        );
    }
}

pub fn var<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<VarId> {
    graph
        .variables()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {index}"))
}

pub fn fac<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<FactorId> {
    graph
        .factors()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor {index}"))
}

/// Four variables with the cardinalities `[2, 2, 3, 2]` and three factors, each on variable 1 and one other variable. Variable 0 is in the scope of factor 0 only.
pub fn star() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 3, 2],
        vec![
            (vec![1, 0], vec![q(1, 1), q(2, 1), q(3, 1), q(4, 1)]),
            (
                vec![2, 1],
                vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7), q(5, 1), q(6, 1)],
            ),
            (vec![1, 3], vec![q(7, 1), q(1, 4), q(2, 3), q(11, 1)]),
        ],
    )?)
}

/// The hand marginal of each variable of the star, in the order of the variable positions.
#[allow(
    dead_code,
    reason = "the test target `messages` calls no `star_marginals`"
)]
pub fn star_marginals() -> [Vec<Exact>; 4] {
    [
        vec![q(32159, 120), q(69277, 180)],
        vec![q(4959, 40), q(4760, 9)],
        vec![q(2743, 72), q(961, 60), q(2395, 4)],
        vec![q(13493, 90), q(60353, 120)],
    ]
}

/// Three variables of cardinality 2, factor 0 on `[0, 1]` and factor 1 on `[1, 2]`.
#[allow(dead_code, reason = "the test target `messages` calls no `chain`")]
pub fn chain() -> anyhow::Result<FactorGraph<Exact>> {
    let first = vec![q(1, 1), q(2, 1), q(3, 1), q(4, 1)];
    let second = vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7)];
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], first), (vec![1, 2], second)],
    )?)
}

/// The hand marginal of each variable of the chain, in the order of the variable positions.
#[allow(
    dead_code,
    reason = "the test target `messages` calls no `chain_marginals`"
)]
pub fn chain_marginals() -> [Vec<Exact>; 3] {
    [
        vec![q(319, 210), q(271, 70)],
        vec![q(10, 3), q(72, 35)],
        vec![q(16, 5), q(46, 21)],
    ]
}

/// T3: four variables with the cardinalities `[2, 3, 2, 2]`, factor 0 on `[2, 0, 1]`, factor 1 on `[3, 1]` and factor 2 on `[0]`.
#[allow(dead_code, reason = "the test target `messages` calls no `t3`")]
pub fn t3() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 3, 2, 2],
        vec![
            (
                vec![2, 0, 1],
                ints(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
            ),
            (vec![3, 1], ints(&[2, 1, 3, 1, 4, 2])),
            (vec![0], ints(&[3, 5])),
        ],
    )?)
}

/// The hand marginal of each variable of T3, in the order of the variable positions.
#[allow(
    dead_code,
    reason = "the test target `messages` calls no `t3_marginals`"
)]
pub fn t3_marginals() -> [Vec<Exact>; 4] {
    [
        ints(&[402, 1060]),
        ints(&[282, 550, 630]),
        ints(&[419, 1043]),
        ints(&[676, 786]),
    ]
}

/// `Some` of the result of `rule` on the values of `inputs` when each input is `Some(Ok(_))`. In other cases the result is `None`, with no call of `rule`.
#[allow(dead_code, reason = "the test target `messages` calls no `apply`")]
pub fn apply(inputs: &[&Option<Rule>], rule: impl FnOnce(&[&[Exact]]) -> Rule) -> Option<Rule> {
    let mut values: Vec<&[Exact]> = Vec::with_capacity(inputs.len());
    for input in inputs {
        let Some(Ok(message)) = input else {
            return None;
        };
        values.push(message.as_slice());
    }
    Some(rule(&values))
}

/// The belief at the variable at the position `variable` of `graph`: the entry-wise product of `messages` with `Semiring::mul`, which is 1 at each entry when `messages` is empty. Each message has a name. The result is `Err` of a text with that name when a message is not `Some(Ok(_))` and when a message does not hold one entry for each value of the variable, and `Err` when the graph has no variable at that position.
#[allow(dead_code, reason = "the test target `messages` calls no `belief`")]
pub fn belief(
    graph: &FactorGraph<Exact>,
    variable: usize,
    messages: &[(&str, &Option<Rule>)],
) -> Belief {
    let entries: Vec<(&str, Result<&[Exact], String>)> = messages
        .iter()
        .map(|&(name, message)| {
            let values = match message {
                Some(Ok(values)) => Ok(values.as_slice()),
                Some(Err(error)) => Err(format!("the message {name} is Err({error:?})")),
                None => Err(format!("the message {name} was not computed")),
            };
            (name, values)
        })
        .collect();
    product(graph, variable, &entries)
}

/// The entry-wise product, with `Semiring::mul`, of `messages` at the variable at the position `variable` of `graph`, which is 1 at each entry when `messages` is empty. Each message has a name, and is `Ok` of its entries or `Err` of a text. The result is `Err` when the graph has no variable at that position, `Err` of the text of the first message that is `Err`, and `Err` of a text with the name of the first message that does not hold one entry for each value of the variable.
#[allow(dead_code, reason = "the test target `messages` calls no `product`")]
fn product(
    graph: &FactorGraph<Exact>,
    variable: usize,
    messages: &[(&str, Result<&[Exact], String>)],
) -> Belief {
    let Some(&cardinality) = graph.cardinalities().get(variable) else {
        return Err(format!("the graph has no variable {variable}"));
    };
    let mut out = vec![<Exact as Semiring>::one(); cardinality];
    for (name, message) in messages {
        let values = match message {
            Ok(values) => *values,
            Err(reason) => return Err(reason.clone()),
        };
        if values.len() != cardinality {
            return Err(format!(
                "the message {name} has {} entries, and the variable has {cardinality} values",
                values.len()
            ));
        }
        for (entry, other) in out.iter_mut().zip(values) {
            *entry = Semiring::mul(entry, other);
        }
    }
    Ok(out)
}

/// The first failure behind a message of a round that has no entries: the count of the round where it happened, and a text that says what failed.
#[allow(dead_code, reason = "the test target `messages` uses no `Cause`")]
#[derive(Clone)]
struct Cause {
    round: usize,
    text: String,
}

/// A message of a round: its entries, or the first failure behind it.
#[allow(dead_code, reason = "the test target `messages` uses no `Held`")]
type Held = Result<Vec<Exact>, Cause>;

/// The messages of the round with the count `number`, in two families. For the factor at the position `f` and the position `p` of its scope, `to_factor[f][p]` is the message from the variable at `p` to the factor, and `to_variable[f][p]` is the message from the factor to that variable. A message is `Err` from four sources. In round 0, `start_round` found no cardinality for the variable of the message. In a later round, `step` found no identifier for the variable of the message, or the rule call of the message returned `Err`, or an input of that rule call was `Err` in the round before or had no slot there. In the last case the message holds the `Cause` of that input.
#[allow(dead_code, reason = "the test target `messages` uses no `Round`")]
struct Round {
    number: usize,
    to_factor: Vec<Vec<Held>>,
    to_variable: Vec<Vec<Held>>,
}

/// The message of `family`, a family of the round with the count `round`, at the position `factor` and the place `place` of its scope: `Ok` of its entries, or `Err` of its `Cause`. When the family holds no message there, the result is `Err` of a `Cause` at `round` with a text that names `direction`, `place` and `factor`.
#[allow(dead_code, reason = "the test target `messages` calls no `slot`")]
fn slot<'a>(
    family: &'a [Vec<Held>],
    round: usize,
    direction: &str,
    factor: usize,
    place: usize,
) -> Result<&'a [Exact], Cause> {
    match family.get(factor).and_then(|row| row.get(place)) {
        Some(Ok(values)) => Ok(values),
        Some(Err(cause)) => Err(cause.clone()),
        None => Err(Cause {
            round,
            text: format!(
                "round {round} holds no message {direction} at the place {place} of the scope of factor {factor}"
            ),
        }),
    }
}

/// The message `name` of the round with the count `round`, from one rule call. With each input `Ok`, it is the result of `rule` on the inputs, and a rule result `Err` gives `Err` of a `Cause` at `round` with a text that holds `name`, `round` and the `RulesError`. With an input `Err`, it makes no call and returns `Err` of the `Cause` with the least round count among the inputs, the first one of them in the order of `inputs`.
#[allow(dead_code, reason = "the test target `messages` calls no `held`")]
fn held(
    name: &str,
    round: usize,
    inputs: Vec<Result<&[Exact], Cause>>,
    rule: impl FnOnce(&[&[Exact]]) -> Rule,
) -> Held {
    let mut values: Vec<&[Exact]> = Vec::with_capacity(inputs.len());
    let mut first: Option<Cause> = None;
    for input in inputs {
        match input {
            Ok(message) => values.push(message),
            Err(cause) => {
                if first
                    .as_ref()
                    .is_none_or(|earlier| cause.round < earlier.round)
                {
                    first = Some(cause);
                }
            }
        }
    }
    if let Some(cause) = first {
        return Err(cause);
    }
    rule(&values).map_err(|error| Cause {
        round,
        text: format!("the message {name} of round {round} is Err({error:?})"),
    })
}

/// Round 0: each message, in both families, holds `start` at each entry. A message of a variable position for which the graph has no cardinality is `Err` of a `Cause` at round 0 with a text that names the position, the factor and the place.
#[allow(
    dead_code,
    reason = "the test target `messages` calls no `start_round`"
)]
fn start_round(graph: &FactorGraph<Exact>, start: &Exact) -> Round {
    let family: Vec<Vec<Held>> = graph
        .scopes()
        .map(|(factor, scope)| {
            scope
                .iter()
                .enumerate()
                .map(|(place, &position)| {
                    graph
                        .cardinalities()
                        .get(position)
                        .map(|&cardinality| vec![start.clone(); cardinality])
                        .ok_or_else(|| Cause {
                            round: 0,
                            text: format!(
                                "round 0: the graph has no cardinality for the variable {position}, at the place {place} of the scope of factor {}",
                                factor.index()
                            ),
                        })
                })
                .collect()
        })
        .collect();
    Round {
        number: 0,
        to_factor: family.clone(),
        to_variable: family,
    }
}

/// The round after `old`, with the count of `old` plus 1, where `incidence` is the value of `graph.incidence()`: each message of the result is `held` of one call of `variable_to_factor` or of `factor_to_variable` on the messages of `old`, which `slot` reads. When `variables()` of the graph yields no identifier at a position that a scope names, the two messages of that place are `Err` of a `Cause` at the new round with a text that names the position, the factor and the place.
#[allow(dead_code, reason = "the test target `messages` calls no `step`")]
fn step(graph: &FactorGraph<Exact>, incidence: &Incidence, old: &Round) -> Round {
    let number = old.number + 1;
    let variables: Vec<VarId> = graph.variables().collect();
    let mut to_factor = Vec::new();
    let mut to_variable = Vec::new();
    for (factor, scope) in graph.scopes() {
        let mut row_to_factor = Vec::new();
        let mut row_to_variable = Vec::new();
        for (place, &position) in scope.iter().enumerate() {
            let Some(&variable) = variables.get(position) else {
                let cause = Cause {
                    round: number,
                    text: format!(
                        "round {number}: `variables()` of the graph yields no identifier for the variable {position}, at the place {place} of the scope of factor {}",
                        factor.index()
                    ),
                };
                row_to_factor.push(Err(cause.clone()));
                row_to_variable.push(Err(cause));
                continue;
            };
            let from_factors: Vec<Result<&[Exact], Cause>> = graph
                .scopes()
                .filter(|&(other, _)| other != factor)
                .filter_map(|(other, other_scope)| {
                    other_scope
                        .iter()
                        .position(|&w| w == position)
                        .map(|other_place| {
                            slot(
                                &old.to_variable,
                                old.number,
                                "from the factor",
                                other.index(),
                                other_place,
                            )
                        })
                })
                .collect();
            row_to_factor.push(held(
                &format!("v{position}→f{}", factor.index()),
                number,
                from_factors,
                |incoming| variable_to_factor(graph, incidence, variable, factor, incoming),
            ));
            let from_variables: Vec<Result<&[Exact], Cause>> = (0..scope.len())
                .filter(|&other_place| other_place != place)
                .map(|other_place| {
                    slot(
                        &old.to_factor,
                        old.number,
                        "to the factor",
                        factor.index(),
                        other_place,
                    )
                })
                .collect();
            row_to_variable.push(held(
                &format!("f{}→v{position}", factor.index()),
                number,
                from_variables,
                |incoming| factor_to_variable(graph, factor, variable, incoming),
            ));
        }
        to_factor.push(row_to_factor);
        to_variable.push(row_to_variable);
    }
    Round {
        number,
        to_factor,
        to_variable,
    }
}

/// The round with the count `n`: the result of `n` calls of `step` from round 0, where each message holds `start` at each entry.
#[allow(
    dead_code,
    reason = "the test target `messages` calls no `round_after`"
)]
fn round_after(graph: &FactorGraph<Exact>, start: &Exact, n: usize) -> Round {
    let incidence = graph.incidence();
    let mut round = start_round(graph, start);
    for _ in 0..n {
        round = step(graph, &incidence, &round);
    }
    round
}

/// The belief at each variable of `graph` after `n` rounds of `step` from round 0, where each message holds `start` at each entry. The result has one entry for each variable, in the order of the variable positions. The belief at a variable is the result of the rule `tendrel_rules::belief` with the index `graph.incidence()`, on the message of round `n` from each factor with the variable in its scope, in the order of the factor positions. For a message that is `Err` in round `n`, or that has no slot there, the belief is `Err` of a text that holds the name of the message, `n`, the round count of its `Cause` and the text of its `Cause`, with no call of the rule. For a rule result `Err`, the belief is `Err` of a text that holds the position of the variable, `n` and the debug form of the `RulesError`.
#[allow(
    dead_code,
    reason = "the test target `messages` calls no `rounds_from`"
)]
pub fn rounds_from(graph: &FactorGraph<Exact>, start: &Exact, n: usize) -> Vec<Belief> {
    let round = round_after(graph, start, n);
    let incidence = graph.incidence();
    graph
        .variables()
        .map(|variable| {
            let position = variable.index();
            let incoming: Vec<&[Exact]> = graph
                .scopes()
                .filter_map(|(factor, scope)| {
                    scope.iter().position(|&w| w == position).map(|place| {
                        slot(
                            &round.to_variable,
                            round.number,
                            "from the factor",
                            factor.index(),
                            place,
                        )
                        .map_err(|cause| {
                            format!(
                                "the message f{}→v{position} has no entries after {n} rounds; the first failure is in round {}: {}",
                                factor.index(),
                                cause.round,
                                cause.text
                            )
                        })
                    })
                })
                .collect::<Result<_, String>>()?;
            tendrel_rules::belief(graph, &incidence, variable, &incoming).map_err(|error| {
                format!("the belief at the variable {position} after {n} rounds is Err({error:?})")
            })
        })
        .collect()
}

/// The messages of one round, in two families. For the factor at the position `f` and the position `p` of its scope, `to_factor[f][p]` is the message from the variable at `p` to the factor, and `to_variable[f][p]` is the message from the factor to that variable.
#[allow(
    dead_code,
    reason = "two of the three test targets that include this file use no `Messages`"
)]
pub struct Messages {
    pub to_factor: Vec<Vec<Message>>,
    pub to_variable: Vec<Vec<Message>>,
}

/// The messages of `graph` after `n` rounds of `step` from round 0, where each message holds `start` at each entry. A message that is `Err` in round `n` is `Err` of a text that holds `n`, the round count of its `Cause` and the text of its `Cause`.
#[allow(
    dead_code,
    reason = "two of the three test targets that include this file call no `messages_from`"
)]
pub fn messages_from(graph: &FactorGraph<Exact>, start: &Exact, n: usize) -> Messages {
    let round = round_after(graph, start, n);
    let text = |family: Vec<Vec<Held>>| -> Vec<Vec<Message>> {
        family
            .into_iter()
            .map(|row| {
                row.into_iter()
                    .map(|message| {
                        message.map_err(|cause| {
                            format!(
                                "no entries after {n} rounds; the first failure is in round {}: {}",
                                cause.round, cause.text
                            )
                        })
                    })
                    .collect()
            })
            .collect()
    };
    Messages {
        to_factor: text(round.to_factor),
        to_variable: text(round.to_variable),
    }
}
