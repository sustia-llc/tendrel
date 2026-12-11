//! Runs with the static scheduler on two chains whose `f64` beliefs are subnormal or zero, with each `f64` value compared by its bits. On `dyadic_chain(n)` for `n` of 1074, 1075 and 1076: the `f64` belief of each variable and `normalize` of it, and at 1076 the `Exact` belief of each variable and `normalize` of it. On `skewed_chain(n)` for `n` of 536, 537 and 538: the `f64` belief of the variable `n - 1` and `normalize` of it, and at 537 `normalize` of the `Exact` belief of that variable.

mod common;
mod fast;

use std::sync::Arc;

use common::{Failures, q};
use fast::{dyadic_chain, lift, skewed_chain};
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{Executor, StaticScheduler, run};
use tendrel_graph::FactorGraph;
use tendrel_rules::{RulesError, normalize};
use tokio_util::sync::CancellationToken;

/// The beliefs of one `run` of `graph` with the static scheduler on the pool of `executor`, or `Err` with `what` when the run returns an error.
async fn beliefs<R: Semiring + 'static>(
    what: &str,
    executor: &Arc<Executor>,
    graph: &Arc<FactorGraph<R>>,
) -> anyhow::Result<Vec<Vec<R>>> {
    let result = run(
        Arc::clone(executor),
        Arc::clone(graph),
        StaticScheduler,
        CancellationToken::new(),
    )
    .await;
    match result {
        Ok(outcome) => Ok(outcome.beliefs().to_vec()),
        Err(error) => anyhow::bail!("{what}: observed Err({error:?}), expected Ok"),
    }
}

/// `count` times the least positive `f64` value, which is `2^-1074`.
fn ulp(count: u64) -> f64 {
    f64::from_bits(count)
}

/// The text of `values`: each value with its bits. Two lists have one text exactly when they have the same bits.
fn text(values: &[f64]) -> String {
    let parts: Vec<String> = values
        .iter()
        .map(|value| format!("{value:e} (bits {:#x})", value.to_bits()))
        .collect();
    format!("[{}]", parts.join(", "))
}

/// The text of the result of `normalize` on `f64` values, with the text of `text` for an `Ok`.
fn normalized_text(result: &Result<Vec<f64>, RulesError>) -> String {
    match result {
        Ok(values) => format!("Ok({})", text(values)),
        Err(error) => format!("Err({error:?})"),
    }
}

/// The hand value of one `f64` belief and of `normalize` of it.
type Hand = (Vec<f64>, Result<Vec<f64>, RulesError>);

/// Adds one mismatch when the count of `beliefs` is not the count of `hand`. Adds one mismatch with the count of the variables whose belief has not the bits of its hand value and the first such variable, and one with the same for `normalize` of the belief. `shown` lists variables whose two values are also printed, each with its own check.
fn check_f64(
    failures: &mut Failures,
    what: &str,
    beliefs: &[Vec<f64>],
    hand: &[Hand],
    shown: &[usize],
) {
    failures.same(&format!("{what} belief count"), &beliefs.len(), &hand.len());
    let mut off_belief: Vec<String> = Vec::new();
    let mut off_normalized: Vec<String> = Vec::new();
    for (v, (belief, (hand_belief, hand_normalized))) in beliefs.iter().zip(hand).enumerate() {
        let observed = text(belief);
        let expected = text(hand_belief);
        let normalized = normalized_text(&normalize(belief));
        let expected_normalized = normalized_text(hand_normalized);
        if shown.contains(&v) {
            failures.same(
                &format!("{what} belief of variable {v}"),
                &observed,
                &expected,
            );
            failures.same(
                &format!("{what} normalize of the belief of variable {v}"),
                &normalized,
                &expected_normalized,
            );
        }
        if observed != expected {
            off_belief.push(format!(
                "variable {v}: observed {observed}, expected {expected}"
            ));
        }
        if normalized != expected_normalized {
            off_normalized.push(format!(
                "variable {v}: observed {normalized}, expected {expected_normalized}"
            ));
        }
    }
    failures.same(
        &format!(
            "{what} count of the variables whose belief is off its hand value, with the first one"
        ),
        &(off_belief.len(), off_belief.first()),
        &(0, None),
    );
    failures.same(
        &format!(
            "{what} count of the variables whose normalize is off its hand value, with the first one"
        ),
        &(off_normalized.len(), off_normalized.first()),
        &(0, None),
    );
}

/// The hand value of the `f64` belief of the variable `v` of `dyadic_chain(n)` and of `normalize` of it, for `n` of 1074, 1075 and 1076, or `Err` for each other `n`.
fn dyadic_hand(n: usize, v: usize) -> anyhow::Result<Hand> {
    let half = Ok(vec![0.5, 0.5]);
    match n {
        1074 => Ok((vec![ulp(2), ulp(2)], half)),
        1075 if v == 0 || v == 1074 => Ok((vec![0.0, 0.0], Err(RulesError::ZeroSum))),
        1075 => Ok((vec![ulp(1), ulp(1)], half)),
        1076 => Ok((vec![0.0, 0.0], Err(RulesError::ZeroSum))),
        other => anyhow::bail!("dyadic_chain({other}) has no hand value"),
    }
}

#[tokio::test(flavor = "current_thread")]
async fn dyadic_chain_underflows() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        for n in [1074, 1075, 1076] {
            let what = format!("dyadic_chain({n}) on f64,");
            let graph = dyadic_chain(n).graph(lift)?;
            let observed = beliefs(&what, &executor, &graph).await?;
            let hand = (0..n)
                .map(|v| dyadic_hand(n, v))
                .collect::<anyhow::Result<Vec<Hand>>>()?;
            check_f64(
                &mut failures,
                &what,
                &observed,
                &hand,
                &[0, 1, n / 2, n - 1],
            );
        }
        let n = 1076;
        let what = format!("dyadic_chain({n}) on Exact,");
        let graph = dyadic_chain(n).graph(Exact::clone)?;
        let observed = beliefs(&what, &executor, &graph).await?;
        let entry = num_traits::pow(q(1, 2), 1075);
        let hand = vec![entry.clone(), entry];
        let hand_normalized = Ok(vec![q(1, 2), q(1, 2)]);
        failures.same(&format!("{what} belief count"), &observed.len(), &n);
        let off_belief: Vec<usize> = (0..observed.len())
            .filter(|&v| observed[v] != hand)
            .collect();
        let off_normalized: Vec<usize> = (0..observed.len())
            .filter(|&v| normalize(&observed[v]) != hand_normalized)
            .collect();
        failures.same(
            &format!("{what} the variables whose belief is not [2^-1075, 2^-1075]"),
            &off_belief,
            &vec![],
        );
        failures.same(
            &format!("{what} the variables whose normalize is not Ok([1/2, 1/2])"),
            &off_normalized,
            &vec![],
        );
        failures.same(
            &format!("{what} normalize of the belief of variable 0"),
            &observed.first().map(|belief| normalize(belief)),
            &Some(hand_normalized.clone()),
        );
        failures.same(
            &format!("{what} whether the belief of variable 0 is [2^-1075, 2^-1075]"),
            &observed.first().map(|belief| belief == &hand),
            &Some(true),
        );
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

/// The hand value of the `f64` belief of the variable `n - 1` of `skewed_chain(n)` and of `normalize` of it, for `n` of 536, 537 and 538, or `Err` for each other `n`.
fn skewed_hand(n: usize) -> anyhow::Result<Hand> {
    match n {
        536 => Ok((vec![ulp(2), ulp(6)], Ok(vec![0.25, 0.75]))),
        537 => Ok((vec![0.0, ulp(2)], Ok(vec![0.0, 1.0]))),
        538 => Ok((vec![0.0, 0.0], Err(RulesError::ZeroSum))),
        other => anyhow::bail!("skewed_chain({other}) has no hand value"),
    }
}

#[tokio::test(flavor = "current_thread")]
async fn skewed_chain_underflows() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        for n in [536, 537, 538] {
            let what = format!("skewed_chain({n}) on f64,");
            let graph = skewed_chain(n).graph(lift)?;
            let observed = beliefs(&what, &executor, &graph).await?;
            failures.same(&format!("{what} belief count"), &observed.len(), &n);
            let last = observed.last().map_or(&[][..], Vec::as_slice);
            let (hand, hand_normalized) = skewed_hand(n)?;
            failures.same(
                &format!("{what} belief of variable {}", n - 1),
                &text(last),
                &text(&hand),
            );
            failures.same(
                &format!("{what} normalize of the belief of variable {}", n - 1),
                &normalized_text(&normalize(last)),
                &normalized_text(&hand_normalized),
            );
        }
        let n = 537;
        let what = format!("skewed_chain({n}) on Exact,");
        let graph = skewed_chain(n).graph(Exact::clone)?;
        let observed = beliefs(&what, &executor, &graph).await?;
        failures.same(&format!("{what} belief count"), &observed.len(), &n);
        let last = observed.last().map_or(&[][..], Vec::as_slice);
        failures.same(
            &format!("{what} normalize of the belief of variable {}", n - 1),
            &normalize(last),
            &Ok(vec![q(1, 4), q(3, 4)]),
        );
        Ok(())
    }
    .await;
    failures.finish_after(early)
}
