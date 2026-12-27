//! `run_normalized` with the static scheduler, on a current-thread runtime with a new pool of 4 threads for each run. On the chain, the star and T3 over `Exact`: the belief count against the variable count of the model, and each belief against `normalize` of the belief of `run`. On the chain over `Exact`: each of the 8 messages of the store against its hand value, `normalize` of the value of its rule. On `zero_pair` over `Exact`: the beliefs of `run`, and the error of `run_normalized` with its text. On `dyadic_chain(1076)` and on `skewed_chain(n)` for `n` of 536, 537, 538 and 4096 over `f64`: the bits of each belief against its hand value. On the lifts of the chain, the star and T3 to `f64`: the belief count against the variable count of the model, and each belief entry against `normalize` of the belief of `run` over `Exact`, within `2 * E + c + 1` rounded operations, with `E` of `error_exponents(graph, 1)` and `c` the cardinality of the variable. Through `Engine::spawn_run_normalized` on the chain over `Exact`: each belief against its hand value, the count of pool calls, and a second run that is spawned before a shutdown.

mod common;
mod fast;

use std::sync::Arc;

use anyhow::Context;
use common::{Failures, LIMIT, Model, chain, fv, q, show, star, t3, vf};
use fast::{dyadic_chain, error_exponents, lift, skewed_chain, to_exact, within, zero_pair};
use num_traits::ToPrimitive;
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{
    Engine, EngineError, Executor, Job, Outcome, StaticScheduler, run, run_normalized,
};
use tendrel_graph::FactorGraph;
use tendrel_rules::{RulesError, normalize};
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// The thread count of the pool of each run.
const POOL: usize = 4;

/// The result of `run` of `graph` with the static scheduler, on a new pool of `POOL` threads. It is `Err` when the pool has no build.
async fn plain<R: Semiring + 'static>(
    graph: &Arc<FactorGraph<R>>,
) -> anyhow::Result<Result<Outcome<R>, EngineError>> {
    let executor = Arc::new(Executor::with_num_threads(POOL)?);
    Ok(run(
        executor,
        Arc::clone(graph),
        StaticScheduler,
        CancellationToken::new(),
    )
    .await)
}

/// The result of `run_normalized` of `graph` with the static scheduler, on a new pool of `POOL` threads. It is `Err` when the pool has no build.
async fn normalized<P: ProbCarrier + 'static>(
    graph: &Arc<FactorGraph<P>>,
) -> anyhow::Result<Result<Outcome<P>, EngineError>> {
    let executor = Arc::new(Executor::with_num_threads(POOL)?);
    Ok(run_normalized(
        executor,
        Arc::clone(graph),
        StaticScheduler,
        CancellationToken::new(),
    )
    .await)
}

/// The outcome of `run` of the `Exact` graph of `model`, or `Err` with `what` when the run returns an error.
async fn exact_run(what: &str, model: &Model) -> anyhow::Result<Outcome<Exact>> {
    let graph = model.graph(Exact::clone)?;
    plain(&graph).await?.map_err(|error| {
        anyhow::anyhow!("{what}: run over Exact observed Err({error:?}), expected Ok")
    })
}

#[tokio::test(flavor = "current_thread")]
async fn normalized_run_on_exact() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        for model in [chain(), star(), t3()] {
            let what = model.name;
            let reference = exact_run(what, &model).await?;
            let graph = model.graph(Exact::clone)?;
            let observed = match normalized(&graph).await? {
                Ok(outcome) => outcome,
                Err(error) => {
                    failures.error(
                        &format!("{what}, run_normalized"),
                        &anyhow::anyhow!("observed Err({error:?}), expected Ok"),
                    );
                    continue;
                }
            };
            failures.same(
                &format!("{what}, belief count of run_normalized, against the variable count"),
                &observed.beliefs().len(),
                &model.cardinalities.len(),
            );
            for (position, belief) in reference.beliefs().iter().enumerate() {
                let row = format!(
                    "{what}, belief of variable {position} of run_normalized, against normalize of the belief of run"
                );
                match normalize(belief) {
                    Ok(expected) => failures.entries(
                        &row,
                        observed.beliefs().get(position).map(Vec::as_slice),
                        &expected,
                    ),
                    Err(error) => failures.error(
                        &format!("{row}: normalize of the belief of run, expected Ok"),
                        &error.into(),
                    ),
                }
            }
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn normalized_run_at_a_zero_sum() -> anyhow::Result<()> {
    let graph = zero_pair().graph(Exact::clone)?;
    let zeros = vec![q(0, 1), q(0, 1)];
    let job = Job::Message(fv(&graph, 0, 1)?);
    let mut failures = Failures::default();
    match plain(&graph).await? {
        Ok(outcome) => {
            failures.same(
                "zero_pair, belief count of run",
                &outcome.beliefs().len(),
                &2,
            );
            for position in 0..2 {
                failures.entries(
                    &format!("zero_pair, belief of variable {position} of run"),
                    outcome.beliefs().get(position).map(Vec::as_slice),
                    &zeros,
                );
            }
        }
        Err(error) => failures.error(
            "zero_pair, run",
            &anyhow::anyhow!(
                "observed Err({error:?}), expected Ok with the beliefs [0, 0] and [0, 0]"
            ),
        ),
    }
    let observed = normalized(&graph).await?.map(|outcome| {
        outcome
            .beliefs()
            .iter()
            .map(|belief| show(belief))
            .collect::<Vec<String>>()
    });
    failures.same(
        "zero_pair, run_normalized, where the message from factor 0 to variable 1 has the sum 0",
        &observed,
        &Err(EngineError::Rule {
            job,
            source: RulesError::ZeroSum,
        }),
    );
    failures.same(
        "zero_pair, run_normalized, text of the error of normalize in the job of f0→v1",
        &observed.as_ref().err().map(ToString::to_string),
        &Some("a rule or normalize returned an error in the job of the message f0→v1".to_owned()),
    );
    failures.finish()
}

/// On the chain over `Exact`, the message count of the store of `run_normalized` and each of its 8 messages against a hand value: `normalize` of the value of the rule of the message on the stored inputs. The values of the rules, in the order of the rows: `[1, 1]`, `[1, 1]`, `[2, 3]`, `[5/12, 6/35]`, `[175/247, 72/247]`, `[2/5, 3/5]`, `[319/247, 813/247]` and `[8/25, 23/105]`.
#[tokio::test(flavor = "current_thread")]
async fn normalized_run_stores_normalized_messages() -> anyhow::Result<()> {
    let graph = chain().graph(Exact::clone)?;
    let hand = [
        (vf(&graph, 0, 0)?, vec![q(1, 2), q(1, 2)]),
        (vf(&graph, 2, 1)?, vec![q(1, 2), q(1, 2)]),
        (fv(&graph, 0, 1)?, vec![q(2, 5), q(3, 5)]),
        (fv(&graph, 1, 1)?, vec![q(175, 247), q(72, 247)]),
        (vf(&graph, 1, 0)?, vec![q(175, 247), q(72, 247)]),
        (vf(&graph, 1, 1)?, vec![q(2, 5), q(3, 5)]),
        (fv(&graph, 0, 0)?, vec![q(319, 1132), q(813, 1132)]),
        (fv(&graph, 1, 2)?, vec![q(168, 283), q(115, 283)]),
    ];
    let result = timeout(LIMIT, normalized(&graph))
        .await
        .context("chain: run_normalized has no end")?
        .context("chain: the pool of run_normalized has no build")?;
    let mut failures = Failures::default();
    match result {
        Ok(outcome) => {
            failures.same(
                "chain, message count of the store of run_normalized",
                &outcome.message_count(),
                &hand.len(),
            );
            for (id, expected) in &hand {
                failures.entries(
                    &format!("chain, {id} in the store of run_normalized"),
                    outcome.message(*id),
                    expected,
                );
            }
        }
        Err(error) => failures.error(
            "chain, run_normalized",
            &anyhow::anyhow!("observed Err({error:?}), expected Ok"),
        ),
    }
    failures.finish()
}

/// The text of `values`: each value with its bits. Two lists have one text exactly when they have the same bits.
fn text(values: &[f64]) -> String {
    let parts: Vec<String> = values
        .iter()
        .map(|value| format!("{value:e} (bits {:#x})", value.to_bits()))
        .collect();
    format!("[{}]", parts.join(", "))
}

/// Adds one mismatch when the length of `beliefs` is not `n`, one when the count of the beliefs that have not the bits of `expected` is not 0, and one with the first such belief.
fn each_belief(
    failures: &mut Failures,
    what: &str,
    beliefs: &[Vec<f64>],
    n: usize,
    expected: &[f64],
) {
    failures.same(&format!("{what}, belief count"), &beliefs.len(), &n);
    let hand = text(expected);
    let differing: Vec<(usize, String)> = beliefs
        .iter()
        .enumerate()
        .map(|(position, belief)| (position, text(belief)))
        .filter(|(_, observed)| *observed != hand)
        .collect();
    failures.same(
        &format!("{what}, count of the variables whose belief has not the bits of {expected:?}"),
        &differing.len(),
        &0,
    );
    if let Some((position, observed)) = differing.first() {
        failures.same(
            &format!("{what}, belief of variable {position}, the first that is off the hand value"),
            observed,
            &hand,
        );
    }
}

#[tokio::test(flavor = "current_thread")]
async fn normalized_run_keeps_long_chains() -> anyhow::Result<()> {
    let rows: [(&str, Model, usize, [f64; 2]); 5] = [
        ("dyadic_chain(1076)", dyadic_chain(1076), 1076, [0.5, 0.5]),
        ("skewed_chain(536)", skewed_chain(536), 536, [0.25, 0.75]),
        ("skewed_chain(537)", skewed_chain(537), 537, [0.25, 0.75]),
        ("skewed_chain(538)", skewed_chain(538), 538, [0.25, 0.75]),
        ("skewed_chain(4096)", skewed_chain(4096), 4096, [0.25, 0.75]),
    ];
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        for (name, model, n, expected) in &rows {
            let what = format!("{name} over f64, run_normalized");
            let graph = model.graph(lift)?;
            match normalized(&graph).await? {
                Ok(outcome) => each_belief(&mut failures, &what, outcome.beliefs(), *n, expected),
                Err(error) => failures.error(
                    &what,
                    &anyhow::anyhow!(
                        "observed Err({error:?}), expected Ok with the belief {expected:?} at each of the {n} variables"
                    ),
                ),
            }
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

/// The value `|fast - exact| / (exact * 2^-52)` as an `f64`, or `None` when `fast` is not finite, when `exact` is 0, and when the value has no `f64`.
fn ratio(fast: f64, exact: &Exact) -> Option<f64> {
    let fast = to_exact(fast)?;
    if *exact == q(0, 1) {
        return None;
    }
    let difference = if fast >= *exact {
        &fast - exact
    } else {
        exact - &fast
    };
    (difference * q(1 << 52, 1) / exact).to_f64()
}

#[tokio::test(flavor = "current_thread")]
async fn normalized_run_agrees_on_f64() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        for model in [chain(), star(), t3()] {
            let what = model.name;
            let reference = exact_run(what, &model).await?;
            let graph = model.graph(lift)?;
            let exponents = error_exponents(&graph, 1)?;
            let observed = match normalized(&graph).await? {
                Ok(outcome) => outcome,
                Err(error) => {
                    failures.error(
                        &format!("{what}, run_normalized over f64"),
                        &anyhow::anyhow!("observed Err({error:?}), expected Ok"),
                    );
                    continue;
                }
            };
            failures.same(
                &format!(
                    "{what}, belief count of run_normalized over f64, against the variable count"
                ),
                &observed.beliefs().len(),
                &model.cardinalities.len(),
            );
            let mut greatest: Option<(f64, u64, usize, usize)> = None;
            for (position, belief) in reference.beliefs().iter().enumerate() {
                let expected = normalize(belief).map_err(|error| {
                    anyhow::anyhow!(
                        "{what}: normalize of the belief of variable {position} of run over Exact observed Err({error:?}), expected Ok"
                    )
                })?;
                let exponent = *exponents
                    .get(position)
                    .with_context(|| format!("{what}: error_exponents has no variable {position}"))?;
                let bound = 2 * exponent + u64::try_from(belief.len())? + 1;
                let entries = observed
                    .beliefs()
                    .get(position)
                    .map_or(&[][..], Vec::as_slice);
                failures.same(
                    &format!("{what}, entry count of the belief of variable {position} of run_normalized over f64"),
                    &entries.len(),
                    &expected.len(),
                );
                for (value, (&fast, exact)) in entries.iter().zip(&expected).enumerate() {
                    if !within(fast, exact, bound) {
                        failures.error(
                            &format!(
                                "{what}, entry {value} of the belief of variable {position} of run_normalized over f64"
                            ),
                            &anyhow::anyhow!(
                                "observed {fast:?}, expected within {bound} * 2^-52 * {exact} of {exact}, which lifts to {:?}",
                                lift(exact)
                            ),
                        );
                    }
                    if let Some(observed_ratio) = ratio(fast, exact)
                        && greatest.is_none_or(|(held, ..)| observed_ratio > held)
                    {
                        greatest = Some((observed_ratio, bound, position, value));
                    }
                }
            }
            match greatest {
                Some((observed_ratio, bound, position, value)) => eprintln!(
                    "normalized_run_agrees_on_f64: {what}: greatest observed |fast - exact| / (exact * 2^-52) = {observed_ratio:?}, at entry {value} of the belief of variable {position}, with the bound {bound}"
                ),
                None => failures.error(
                    &format!("{what}, count of the entries with a ratio"),
                    &anyhow::anyhow!("observed 0, expected 1 or more"),
                ),
            }
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn spawned_normalized_run_on_the_chain() -> anyhow::Result<()> {
    let graph = chain().graph(Exact::clone)?;
    let hand = [
        vec![q(319, 1132), q(813, 1132)],
        vec![q(175, 283), q(108, 283)],
        vec![q(168, 283), q(115, 283)],
    ];
    let executor = Arc::new(Executor::with_num_threads(POOL)?);
    let engine = Engine::new(Arc::clone(&executor));
    let mut failures = Failures::default();

    let handle = engine.spawn_run_normalized(Arc::clone(&graph), StaticScheduler);
    let first = timeout(LIMIT, handle)
        .await
        .context("chain: the first spawn_run_normalized has no end")?
        .context("chain: the task of the first run has no value")?;
    match first {
        Ok(outcome) => {
            failures.same(
                "chain, belief count of spawn_run_normalized",
                &outcome.beliefs().len(),
                &hand.len(),
            );
            for (position, expected) in hand.iter().enumerate() {
                failures.entries(
                    &format!("chain, belief of variable {position} of spawn_run_normalized"),
                    outcome.beliefs().get(position).map(Vec::as_slice),
                    expected,
                );
            }
        }
        Err(error) => failures.error(
            "chain, spawn_run_normalized",
            &anyhow::anyhow!("observed Err({error:?}), expected Ok"),
        ),
    }

    failures.same(
        "chain, submitted() after the first spawn_run_normalized: 1 job of the schedule and the index + 1 job of the levels and the beliefs",
        &executor.submitted(),
        &2,
    );
    let handle = engine.spawn_run_normalized(graph, StaticScheduler);
    let shutdown = timeout(LIMIT, engine.shutdown()).await;
    failures.same(
        "chain, shutdown returns after the second spawn_run_normalized",
        &shutdown.is_ok(),
        &true,
    );
    failures.same(
        "chain, the task of the second spawn_run_normalized is finished at the return of shutdown",
        &handle.is_finished(),
        &true,
    );
    let second = timeout(LIMIT, handle)
        .await
        .context("chain: the second spawn_run_normalized has no end")
        .and_then(|joined| joined.context("chain: the task of the second run has no value"));
    let second = match second {
        Ok(result) => result.map(|outcome| outcome.message_count()),
        Err(error) => return failures.finish_after(Err(error)),
    };
    failures.same(
        "chain, the second spawn_run_normalized, with no poll before the shutdown",
        &second,
        &Err(EngineError::Cancelled),
    );
    failures.same(
        "chain, submitted() after the second spawn_run_normalized: the 2 jobs of the first run + no job of the second run, whose token is cancelled before its first job",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}
