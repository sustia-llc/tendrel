//! Runs of the engine with the static scheduler. On the chain, the star and T3 in each configuration: the beliefs against the hand marginals and against `brute_force_marginal`, the count of pool calls, the rule entries of one run over a carrier that counts its calls of `zero` and of `one`, and each message against the rounds from the unit messages. On the chain and the star in each configuration: each message against its hand value. Also the runtime and the pool of each configuration, a `run` and a `run_schedule` of the star with no tokio runtime, `spawn_run` with no tokio runtime, the count of jobs at a gate together, one variable with no factor, a variable of cardinality 0, the rule entries of one direct call of each rule on that carrier, and the rows that pin the shared helpers.

#[macro_use]
mod common;

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use anyhow::Context;
use common::{
    Failures, Gate, LIMIT, Model, block_on, block_on_within, chain, check_configuration, fac, fv,
    ints, payload_text, q, rounds, show, star, star_levels, t3, var, vf,
};
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{Engine, Executor, Outcome, StaticScheduler, run, run_schedule};
use tendrel_graph::{FactorGraph, MessageId, Schedule, levels};
use tendrel_rules::{
    RulesError, belief, brute_force_marginal, factor_to_variable, variable_to_factor,
};
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// Defines the carrier `$name` over `Exact`. Its `add` and its `mul` give the `Exact` result, and its `zero` and its `one` each add 1 to the count `$count` first.
macro_rules! carrier_with_entry_count {
    ($name:ident, $count:ident) => {
        #[derive(Debug, Clone, PartialEq)]
        struct $name(tendrel_core::Exact);

        impl tendrel_core::Semiring for $name {
            fn zero() -> Self {
                $count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::zero())
            }

            fn one() -> Self {
                $count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::one())
            }

            fn add(&self, other: &Self) -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::add(
                    &self.0, &other.0,
                ))
            }

            fn mul(&self, other: &Self) -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::mul(
                    &self.0, &other.0,
                ))
            }
        }
    };
}

/// One run of `graph` through `Engine::spawn_run` with the static scheduler, on a new pool of `pool` threads. The result is the executor and the outcome. It is `Err` when the task has no end within `LIMIT`, when the task panics, and when the run returns an error.
async fn spawned<R: Semiring + 'static>(
    what: &str,
    graph: &Arc<FactorGraph<R>>,
    pool: usize,
) -> anyhow::Result<(Arc<Executor>, Outcome<R>)> {
    let executor = Arc::new(Executor::with_num_threads(pool)?);
    let engine = Engine::new(Arc::clone(&executor));
    let handle = engine.spawn_run(Arc::clone(graph), StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .with_context(|| format!("{what}: the run has no end within {LIMIT:?}"))?
        .with_context(|| format!("{what}: the task of the run has no value"))?;
    match result {
        Ok(outcome) => Ok((executor, outcome)),
        Err(error) => anyhow::bail!(
            "{what}: observed Err({error:?}) with submitted() = {}, expected Ok",
            executor.submitted()
        ),
    }
}

/// Adds one mismatch when the length of `beliefs` is not the count of the marginals of `model`, and for each variable one mismatch when its belief is not the hand marginal and one when its belief is not `brute_force_marginal` on `graph`. For a variable with no identifier in `graph`, and for one where `brute_force_marginal` is `Err`, the second mismatch holds that error.
fn check_marginals(
    failures: &mut Failures,
    what: &str,
    model: &Model,
    graph: &FactorGraph<Exact>,
    beliefs: &[Vec<Exact>],
) {
    failures.same(
        &format!("{what} belief count"),
        &beliefs.len(),
        &model.marginals.len(),
    );
    for (position, expected) in model.marginals.iter().enumerate() {
        let observed = beliefs.get(position).map(Vec::as_slice);
        failures.entries(
            &format!("{what} belief of variable {position}, against the hand marginal"),
            observed,
            expected,
        );
        let row = format!("{what} belief of variable {position}, against brute_force_marginal");
        let brute = var(graph, position)
            .and_then(|variable| brute_force_marginal(graph, variable).map_err(Into::into));
        match brute {
            Ok(brute) => failures.entries(&row, observed, &brute),
            Err(error) => failures.error(&row, &error),
        }
    }
}

configurations!(
    configuration_ct_pool1,
    configuration_ct_pool4,
    configuration_mt_pool4,
    |config, pool| {
        let mut failures = Failures::default();
        let early = check_configuration(&mut failures, config, pool).await;
        failures.finish_after(early)
    }
);

async fn marginals(model: &Model, config: &str, pool: usize) -> anyhow::Result<()> {
    let what = format!("R1 {} {config}", model.name);
    let graph = model.graph(Exact::clone)?;
    let (_, outcome) = spawned(&what, &graph, pool).await?;
    let mut failures = Failures::default();
    check_marginals(&mut failures, &what, model, &graph, outcome.beliefs());
    failures.finish()
}

configurations!(
    chain_ct_pool1,
    chain_ct_pool4,
    chain_mt_pool4,
    |config, pool| marginals(&chain(), config, pool).await
);

configurations!(
    star_ct_pool1,
    star_ct_pool4,
    star_mt_pool4,
    |config, pool| marginals(&star(), config, pool).await
);

configurations!(t3_ct_pool1, t3_ct_pool4, t3_mt_pool4, |config, pool| {
    marginals(&t3(), config, pool).await
});

/// The rows of R2 for `model` on a pool of `pool` threads. One run over `Exact`: `submitted()`, and the sum of 1, the message count and the belief count against `sum`. One run of the graph of `model` with the lift `lift` to a carrier that adds 1 to `entries` in each call of its `zero` and of its `one`: the growth of `entries` over the run against `rule_entries`, and the message count plus the belief count of that run against `rule_entries`.
async fn submitted<R: Semiring + 'static>(
    model: &Model,
    config: &str,
    pool: usize,
    sum: usize,
    lift: impl Fn(&Exact) -> R,
    entries: &AtomicUsize,
    rule_entries: usize,
) -> anyhow::Result<()> {
    let what = format!("R2 {} {config}", model.name);
    let graph = model.graph(Exact::clone)?;
    let (executor, outcome) = spawned(&what, &graph, pool).await?;
    let counting = model.graph(lift)?;
    let before = entries.load(Ordering::SeqCst);
    let (_, counted) = spawned(
        &format!("{what}, the run over the counting carrier"),
        &counting,
        pool,
    )
    .await?;
    let grown = entries.load(Ordering::SeqCst) - before;
    let mut failures = Failures::default();
    failures.same(
        &format!(
            "{what} submitted() after one run: 1 job of the schedule and the index + 1 job of the levels and the beliefs"
        ),
        &executor.submitted(),
        &2,
    );
    failures.same(
        &format!("{what} sum of 1, message_count() and the belief count"),
        &(1 + outcome.message_count() + outcome.beliefs().len()),
        &sum,
    );
    failures.same(
        &format!(
            "{what} rule entries of one run over the counting carrier: 1 call of zero or of one in the rule of each message and of each belief"
        ),
        &grown,
        &rule_entries,
    );
    failures.same(
        &format!("{what} message_count() + the belief count of the run over the counting carrier"),
        &(counted.message_count() + counted.beliefs().len()),
        &rule_entries,
    );
    failures.finish()
}

configurations!(
    submitted_chain_ct_pool1,
    submitted_chain_ct_pool4,
    submitted_chain_mt_pool4,
    |config, pool| {
        static ENTRIES: AtomicUsize = AtomicUsize::new(0);
        carrier_with_entry_count!(Entered, ENTRIES);
        let lift = |entry: &Exact| Entered(entry.clone());
        submitted(&chain(), config, pool, 12, lift, &ENTRIES, 8 + 3).await
    }
);

configurations!(
    submitted_star_ct_pool1,
    submitted_star_ct_pool4,
    submitted_star_mt_pool4,
    |config, pool| {
        static ENTRIES: AtomicUsize = AtomicUsize::new(0);
        carrier_with_entry_count!(Entered, ENTRIES);
        let lift = |entry: &Exact| Entered(entry.clone());
        submitted(&star(), config, pool, 17, lift, &ENTRIES, 12 + 4).await
    }
);

configurations!(
    submitted_t3_ct_pool1,
    submitted_t3_ct_pool4,
    submitted_t3_mt_pool4,
    |config, pool| {
        static ENTRIES: AtomicUsize = AtomicUsize::new(0);
        carrier_with_entry_count!(Entered, ENTRIES);
        let lift = |entry: &Exact| Entered(entry.clone());
        submitted(&t3(), config, pool, 17, lift, &ENTRIES, 12 + 4).await
    }
);

/// Messages with their hand values.
type Hand = Vec<(MessageId, Vec<Exact>)>;

/// The eight hand messages of the chain, with the identifiers of `graph`.
fn chain_messages(graph: &FactorGraph<Exact>) -> anyhow::Result<Hand> {
    Ok(vec![
        (vf(graph, 0, 0)?, ints(&[1, 1])),
        (vf(graph, 2, 1)?, ints(&[1, 1])),
        (fv(graph, 0, 1)?, ints(&[4, 6])),
        (fv(graph, 1, 1)?, vec![q(5, 6), q(12, 35)]),
        (vf(graph, 1, 0)?, vec![q(5, 6), q(12, 35)]),
        (vf(graph, 1, 1)?, ints(&[4, 6])),
        (fv(graph, 0, 0)?, vec![q(319, 210), q(271, 70)]),
        (fv(graph, 1, 2)?, vec![q(16, 5), q(46, 21)]),
    ])
}

/// The twelve hand messages of the star, with the identifiers of `graph`.
fn star_messages(graph: &FactorGraph<Exact>) -> anyhow::Result<Hand> {
    Ok(vec![
        (vf(graph, 0, 0)?, ints(&[1, 1])),
        (vf(graph, 2, 1)?, ints(&[1, 1, 1])),
        (vf(graph, 3, 2)?, ints(&[1, 1])),
        (fv(graph, 0, 1)?, ints(&[3, 7])),
        (fv(graph, 1, 1)?, vec![q(57, 10), q(136, 21)]),
        (fv(graph, 2, 1)?, vec![q(29, 4), q(35, 3)]),
        (vf(graph, 1, 0)?, vec![q(1653, 40), q(680, 9)]),
        (vf(graph, 1, 1)?, vec![q(87, 4), q(245, 3)]),
        (vf(graph, 1, 2)?, vec![q(171, 10), q(136, 3)]),
        (fv(graph, 0, 0)?, vec![q(32159, 120), q(69277, 180)]),
        (fv(graph, 1, 2)?, vec![q(2743, 72), q(961, 60), q(2395, 4)]),
        (fv(graph, 2, 3)?, vec![q(13493, 90), q(60353, 120)]),
    ])
}

async fn messages(
    model: &Model,
    config: &str,
    pool: usize,
    hand: fn(&FactorGraph<Exact>) -> anyhow::Result<Hand>,
) -> anyhow::Result<()> {
    let what = format!("R3 {} {config}", model.name);
    let graph = model.graph(Exact::clone)?;
    let expected = hand(&graph)?;
    let (_, outcome) = spawned(&what, &graph, pool).await?;
    let mut failures = Failures::default();
    failures.same(
        &format!("{what} message count"),
        &outcome.message_count(),
        &expected.len(),
    );
    for (id, values) in &expected {
        failures.entries(&format!("{what} {id}"), outcome.message(*id), values);
    }
    failures.finish()
}

configurations!(
    messages_chain_ct_pool1,
    messages_chain_ct_pool4,
    messages_chain_mt_pool4,
    |config, pool| messages(&chain(), config, pool, chain_messages).await
);

configurations!(
    messages_star_ct_pool1,
    messages_star_ct_pool4,
    messages_star_mt_pool4,
    |config, pool| messages(&star(), config, pool, star_messages).await
);

async fn against_rounds(model: &Model, config: &str, pool: usize, n: usize) -> anyhow::Result<()> {
    let what = format!("R4 {} {config} n={n}", model.name);
    let graph = model.graph(Exact::clone)?;
    let expected = rounds(&graph, n)?;
    let (_, outcome) = spawned(&what, &graph, pool).await?;
    let mut failures = Failures::default();
    failures.same(
        &format!("{what} message count"),
        &outcome.message_count(),
        &expected.len(),
    );
    for (id, values) in &expected {
        failures.entries(&format!("{what} {id}"), outcome.message(*id), values);
    }
    failures.finish()
}

configurations!(
    rounds_chain_ct_pool1,
    rounds_chain_ct_pool4,
    rounds_chain_mt_pool4,
    |config, pool| against_rounds(&chain(), config, pool, 4).await
);

configurations!(
    rounds_star_ct_pool1,
    rounds_star_ct_pool4,
    rounds_star_mt_pool4,
    |config, pool| against_rounds(&star(), config, pool, 6).await
);

configurations!(
    rounds_t3_ct_pool1,
    rounds_t3_ct_pool4,
    rounds_t3_mt_pool4,
    |config, pool| against_rounds(&t3(), config, pool, 6).await
);

#[test]
fn star_with_no_runtime() -> anyhow::Result<()> {
    let model = star();
    let graph = model.graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let future = run(
        Arc::clone(&executor),
        Arc::clone(&graph),
        StaticScheduler,
        CancellationToken::new(),
    );
    let outcome = match catch_unwind(AssertUnwindSafe(|| block_on(future))) {
        Ok(Ok(outcome)) => outcome,
        Ok(Err(error)) => anyhow::bail!(
            "R5 star, run under a hand block_on: observed Err({error:?}), expected Ok"
        ),
        Err(payload) => anyhow::bail!(
            "R5 star, run under a hand block_on: observed a panic with the text `{}`, expected Ok",
            payload_text(payload.as_ref())
        ),
    };
    let mut failures = Failures::default();
    check_marginals(
        &mut failures,
        "R5 star, run under a hand block_on,",
        &model,
        &graph,
        outcome.beliefs(),
    );
    failures.same(
        "R5 star, run under a hand block_on, submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[test]
fn star_schedule_with_no_runtime() -> anyhow::Result<()> {
    let model = star();
    let graph = model.graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let future = run_schedule(
        Arc::clone(&executor),
        Arc::clone(&graph),
        Schedule::from_levels(star_levels(&graph)?),
        CancellationToken::new(),
    );
    let outcome = match catch_unwind(AssertUnwindSafe(|| block_on(future))) {
        Ok(Ok(outcome)) => outcome,
        Ok(Err(error)) => anyhow::bail!(
            "R5b star, run_schedule under a hand block_on: observed Err({error:?}), expected Ok"
        ),
        Err(payload) => anyhow::bail!(
            "R5b star, run_schedule under a hand block_on: observed a panic with the text `{}`, expected Ok",
            payload_text(payload.as_ref())
        ),
    };
    let mut failures = Failures::default();
    check_marginals(
        &mut failures,
        "R5b star, run_schedule under a hand block_on,",
        &model,
        &graph,
        outcome.beliefs(),
    );
    failures.same(
        "R5b star, run_schedule under a hand block_on, submitted(): 1 job of the index + 1 job of the levels and the beliefs",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[test]
fn spawn_run_with_no_runtime_panics() -> anyhow::Result<()> {
    let graph = star().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let caught = catch_unwind(AssertUnwindSafe(|| {
        let _handle = engine.spawn_run(graph, StaticScheduler);
    }));
    let observed = match &caught {
        Ok(()) => "the call returned".to_owned(),
        Err(payload) => format!("panic: {}", payload_text(payload.as_ref())),
    };
    println!("OBS R6 spawn_run with no tokio runtime: {observed}");
    anyhow::ensure!(
        caught.is_err() && observed.contains("there is no reactor running"),
        "R6 spawn_run with no tokio runtime: observed `{observed}`, expected a panic whose text holds `there is no reactor running`"
    );
    let mut failures = Failures::default();
    failures.same(
        "R6 submitted() after the panic of spawn_run: no run, no job",
        &executor.submitted(),
        &0,
    );
    failures.finish()
}

/// The limit of the wait of `gate_star_ct_pool4` for three jobs at the gate together.
const AT_GATE: Duration = Duration::from_secs(2);

#[tokio::test(flavor = "current_thread")]
async fn gate_star_ct_pool4() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
    });
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let handle = engine.spawn_run(graph, StaticScheduler);
    let seen = timeout(
        LIMIT,
        tokio::task::spawn_blocking(|| {
            let in_time = GATE.highest_after_wait_within(3, AT_GATE).is_ok();
            (in_time, GATE.highest_after_wait_for(0))
        }),
    )
    .await;
    GATE.open();
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let (in_time, highest) = seen
            .with_context(|| format!("R7: the wait at the gate timed out after {LIMIT:?}"))?
            .context("R7: the task of the wait at the gate gave no value")?;
        let wait = if in_time {
            String::new()
        } else {
            format!(", after a wait that timed out after {AT_GATE:?}")
        };
        failures.same(
            &format!("R7 star ct_pool4 highest count of jobs at the gate together{wait}"),
            &highest?,
            &3,
        );
        let result = timeout(LIMIT, handle)
            .await
            .with_context(|| format!("R7: the run timed out after {LIMIT:?} with the gate open"))?
            .context("R7: the task of the run has no value")?
            .map(|outcome| outcome.message_count());
        failures.same("R7 star ct_pool4 run result", &result, &Ok(12));
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn one_variable_with_no_factor() -> anyhow::Result<()> {
    let graph = Arc::new(FactorGraph::<Exact>::new(vec![2], vec![])?);
    let (executor, outcome) = spawned("R8 one variable with no factor", &graph, 4).await?;
    let brute = brute_force_marginal(&graph, var(&graph, 0)?)?;
    let observed = outcome.beliefs().first().map(Vec::as_slice);
    let mut failures = Failures::default();
    failures.same("R8 belief count", &outcome.beliefs().len(), &1);
    failures.entries("R8 belief of variable 0", observed, &ints(&[1, 1]));
    failures.entries(
        "R8 belief of variable 0, against brute_force_marginal",
        observed,
        &brute,
    );
    failures.same("R8 message count", &outcome.message_count(), &0);
    failures.same(
        "R8 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, with a schedule of no level",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn variable_of_cardinality_zero() -> anyhow::Result<()> {
    let graph = Arc::new(FactorGraph::<Exact>::new(
        vec![0, 2],
        vec![(vec![0, 1], vec![])],
    )?);
    let (executor, outcome) = spawned("R9 cardinalities [0, 2]", &graph, 4).await?;
    let hand = [vec![], ints(&[0, 0])];
    let brutes = [
        brute_force_marginal(&graph, var(&graph, 0)?)?,
        brute_force_marginal(&graph, var(&graph, 1)?)?,
    ];
    let mut failures = Failures::default();
    failures.same("R9 belief count", &outcome.beliefs().len(), &2);
    for (position, (expected, brute)) in hand.iter().zip(&brutes).enumerate() {
        let observed = outcome.beliefs().get(position).map(Vec::as_slice);
        failures.entries(
            &format!("R9 belief of variable {position}, against the hand value"),
            observed,
            expected,
        );
        failures.entries(
            &format!("R9 belief of variable {position}, against brute_force_marginal"),
            observed,
            brute,
        );
    }
    failures.same("R9 message count", &outcome.message_count(), &4);
    failures.same(
        "R9 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[test]
fn helper_rows_of_the_rule_entries() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);
    carrier_with_entry_count!(Entered, ENTRIES);
    /// The growth of `ENTRIES` over one call of `rule`, or `Err` with `what` when the rule returns an error.
    fn grown(
        what: &str,
        rule: impl FnOnce() -> Result<Vec<Entered>, RulesError>,
    ) -> anyhow::Result<usize> {
        let before = ENTRIES.load(Ordering::SeqCst);
        let entries = rule().with_context(|| format!("{what}: the rule returned an error"))?;
        let after = ENTRIES.load(Ordering::SeqCst);
        anyhow::ensure!(
            entries.len() == 2,
            "{what}: observed a result of {} entries, expected 2",
            entries.len()
        );
        Ok(after - before)
    }
    let graph = chain().graph(|entry| Entered(entry.clone()))?;
    let incidence = graph.incidence()?;
    let (v0, v1) = (var(&graph, 0)?, var(&graph, 1)?);
    let f0 = fac(&graph, 0)?;
    let unit = [Entered(q(1, 1)), Entered(q(1, 1))];
    let rows = [
        (
            "variable_to_factor on v0→f0 of the chain, with no incoming message",
            grown("variable_to_factor on v0→f0", || {
                variable_to_factor(&graph, &incidence, v0, f0, &[])
            })?,
        ),
        (
            "variable_to_factor on v1→f0 of the chain, with one incoming message",
            grown("variable_to_factor on v1→f0", || {
                variable_to_factor(&graph, &incidence, v1, f0, &[&unit])
            })?,
        ),
        (
            "factor_to_variable on f0→v1 of the chain, with one incoming message",
            grown("factor_to_variable on f0→v1", || {
                factor_to_variable(&graph, f0, v1, &[&unit])
            })?,
        ),
        (
            "belief of variable 1 of the chain, with two incoming messages",
            grown("belief of variable 1", || {
                belief(&graph, &incidence, v1, &[&unit, &unit])
            })?,
        ),
    ];
    let mut failures = Failures::default();
    for (name, observed) in &rows {
        failures.same(
            &format!("rule entries of one call of {name}: its one call of zero or of one"),
            observed,
            &1,
        );
    }
    failures.finish()
}

#[test]
fn helper_rows_of_values_and_identifiers() -> anyhow::Result<()> {
    let half = Exact::new(1.into(), 2.into());
    let three = Exact::from_integer(3.into());
    let five = Exact::from_integer(5.into());
    let g = star().graph(Exact::clone)?;
    anyhow::ensure!(
        q(1, 2) == half && q(6, 2) == three,
        "q: observed {} and {}, expected 1/2 and 3",
        q(1, 2),
        q(6, 2)
    );
    anyhow::ensure!(
        ints(&[3, 5]) == [three.clone(), five],
        "ints: observed {:?}, expected [3, 5]",
        ints(&[3, 5])
    );
    let shown = show(&[half, three]);
    anyhow::ensure!(
        shown == "[1/2, 3]",
        "show: observed `{shown}`, expected `[1/2, 3]`"
    );
    let texts = [vf(&g, 1, 2)?.to_string(), fv(&g, 2, 3)?.to_string()];
    anyhow::ensure!(
        texts == ["v1→f2", "f2→v3"],
        "vf and fv: observed {texts:?}, expected [\"v1→f2\", \"f2→v3\"]"
    );
    let observed = Schedule::from_levels(star_levels(&g)?);
    let expected = levels(&g)?;
    anyhow::ensure!(
        observed == expected,
        "star_levels: observed {observed:?}, expected {expected:?}"
    );
    let lifted = star().graph(|entry| entry + entry)?;
    let entry = lifted
        .factors()
        .nth(1)
        .and_then(|factor| lifted.table(factor))
        .and_then(|table| table.get(4).cloned());
    anyhow::ensure!(
        entry == Some(Exact::from_integer(10.into())),
        "Model::graph with a lift to the double: observed entry 4 of factor 1 {entry:?}, expected Some(10)"
    );
    let text = payload_text(&"a text");
    let string = payload_text(&String::from("a string"));
    let other = payload_text(&7u8);
    anyhow::ensure!(
        (text.as_str(), string.as_str(), other.as_str())
            == ("a text", "a string", "a payload that is not a text"),
        "payload_text: observed `{text}`, `{string}` and `{other}`, expected `a text`, `a string` and `a payload that is not a text`"
    );
    Ok(())
}

#[test]
fn helper_rows_of_the_collector() -> anyhow::Result<()> {
    let empty = Failures::default().finish();
    anyhow::ensure!(
        empty.is_ok(),
        "finish with no check: observed {empty:?}, expected Ok"
    );
    let mut equal = Failures::default();
    equal.same("row", &1, &1);
    equal.entries("row", Some(&ints(&[1, 2])), &ints(&[1, 2]));
    let equal = equal.finish();
    anyhow::ensure!(
        equal.is_ok(),
        "finish after two checks of equal values: observed {equal:?}, expected Ok"
    );
    let mut differ = Failures::default();
    differ.same("row a", &1, &2);
    let differ = differ.finish().map_err(|error| error.to_string());
    let expected = Err("1 mismatch(es):\nrow a: observed 1, expected 2".to_owned());
    anyhow::ensure!(
        differ == expected,
        "finish after same on 1 and 2: observed {differ:?}, expected {expected:?}"
    );
    let mut entries = Failures::default();
    entries.entries("row b", Some(&ints(&[1, 2])), &ints(&[1, 3]));
    entries.entries("row c", None, &ints(&[4]));
    let entries = entries.finish().map_err(|error| error.to_string());
    let expected = Err(
        "2 mismatch(es):\nrow b: observed [1, 2], expected [1, 3]\nrow c: observed no value, expected [4]"
            .to_owned(),
    );
    anyhow::ensure!(
        entries == expected,
        "finish after entries on two rows that differ: observed {entries:?}, expected {expected:?}"
    );
    let mut early = Failures::default();
    early.same("row e", &1, &2);
    let early = early
        .finish_after(Err(anyhow::anyhow!("the cause").context("the step")))
        .map_err(|error| error.to_string());
    let expected = Err(
        "2 mismatch(es):\nrow e: observed 1, expected 2\nan early error: the step: the cause"
            .to_owned(),
    );
    anyhow::ensure!(
        early == expected,
        "finish_after on one mismatch and an Err with one context: observed {early:?}, expected {expected:?}"
    );
    let mut late = Failures::default();
    late.same("row f", &1, &2);
    let late = late.finish_after(Ok(())).map_err(|error| error.to_string());
    let expected = Err("1 mismatch(es):\nrow f: observed 1, expected 2".to_owned());
    anyhow::ensure!(
        late == expected,
        "finish_after on one mismatch and Ok: observed {late:?}, expected {expected:?}"
    );
    let dropped = catch_unwind(|| {
        let mut unfinished = Failures::default();
        unfinished.same("row d", &1, &2);
    })
    .map_err(|payload| payload_text(payload.as_ref()));
    let expected = Err(
        "a collector was dropped with 1 mismatch(es) that `finish` did not report:\nrow d: observed 1, expected 2"
            .to_owned(),
    );
    anyhow::ensure!(
        dropped == expected,
        "drop of a collector with one mismatch and no finish: observed {dropped:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn helper_rows_of_block_on() -> anyhow::Result<()> {
    let value = block_on_within(Duration::from_millis(50), async { 7 });
    anyhow::ensure!(
        value == 7,
        "block_on_within on a future that is ready: observed {value}, expected 7"
    );
    let (sender, receiver) = mpsc::channel();
    thread::spawn(move || {
        let caught = catch_unwind(|| {
            block_on_within(Duration::from_millis(50), std::future::pending::<()>());
        });
        let _ = sender.send(caught.map_err(|payload| payload_text(payload.as_ref())));
    });
    let observed = receiver.recv_timeout(LIMIT);
    let expected = Ok(Err(
        "block_on timed out: the future is pending after 50ms".to_owned()
    ));
    anyhow::ensure!(
        observed == expected,
        "block_on_within with a limit of 50 ms on a future that is never ready, on a thread that reports within {LIMIT:?}: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn helper_rows_of_check_marginals() -> anyhow::Result<()> {
    let model = chain();
    let graph = model.graph(Exact::clone)?;
    let mut hand = Failures::default();
    check_marginals(&mut hand, "row", &model, &graph, &model.marginals);
    let hand = hand.finish();
    anyhow::ensure!(
        hand.is_ok(),
        "check_marginals on the hand marginals of the chain: observed {hand:?}, expected Ok"
    );
    let mut swapped = model.marginals.clone();
    swapped.swap(0, 2);
    let mut wrong = Failures::default();
    check_marginals(&mut wrong, "row", &model, &graph, &swapped);
    let wrong = wrong
        .finish()
        .map_err(|error| error.to_string().lines().next().map(str::to_owned));
    let expected = Err(Some("4 mismatch(es):".to_owned()));
    anyhow::ensure!(
        wrong == expected,
        "check_marginals on the hand marginals of the chain with variables 0 and 2 in each other's place: observed {wrong:?}, expected {expected:?}"
    );
    let mut short = Failures::default();
    check_marginals(&mut short, "row", &model, &graph, &model.marginals[..2]);
    let short = short
        .finish()
        .map_err(|error| error.to_string().lines().next().map(str::to_owned));
    let expected = Err(Some("3 mismatch(es):".to_owned()));
    anyhow::ensure!(
        short == expected,
        "check_marginals on two of the three hand marginals of the chain: observed {short:?}, expected {expected:?}"
    );
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn helper_rows_of_check_configuration() -> anyhow::Result<()> {
    let mut wrong = Failures::default();
    let early = check_configuration(&mut wrong, "mt_pool4", 1).await;
    let wrong = wrong.finish_after(early).map_err(|error| error.to_string());
    let expected = Err([
        "3 mismatch(es):",
        "mt_pool4 runtime flavor: observed CurrentThread, expected MultiThread",
        "mt_pool4 worker count of the runtime: observed 1, expected 4",
        "mt_pool4 thread count of the pool: observed 1, expected 4",
    ]
    .join("\n"));
    anyhow::ensure!(
        wrong == expected,
        "check_configuration with mt_pool4 and a pool of 1 on a current-thread runtime: observed {wrong:?}, expected {expected:?}"
    );
    let mut unknown = Failures::default();
    let named = check_configuration(&mut unknown, "ct_pool2", 1)
        .await
        .map_err(|error| error.to_string());
    let expected = Err("no configuration has the name ct_pool2".to_owned());
    let early = if named == expected {
        Ok(())
    } else {
        Err(anyhow::anyhow!(
            "check_configuration with the name ct_pool2: observed {named:?}, expected {expected:?}"
        ))
    };
    unknown.finish_after(early)
}

#[test]
fn helper_rows_of_rounds() -> anyhow::Result<()> {
    let chain_graph = chain().graph(Exact::clone)?;
    let star_graph = star().graph(Exact::clone)?;
    let start = rounds(&chain_graph, 0)?;
    let unit: BTreeMap<MessageId, Vec<Exact>> = chain_messages(&chain_graph)?
        .into_iter()
        .map(|(id, _)| (id, ints(&[1, 1])))
        .collect();
    anyhow::ensure!(
        start == unit,
        "rounds of the chain with n=0: observed {start:?}, expected the 8 unit messages"
    );
    let cases = [
        (
            "chain with n=4",
            rounds(&chain_graph, 4)?,
            chain_messages(&chain_graph)?,
        ),
        (
            "star with n=6",
            rounds(&star_graph, 6)?,
            star_messages(&star_graph)?,
        ),
    ];
    let one = rounds(&chain_graph, 1)?;
    let to_first = fv(&chain_graph, 0, 0)?;
    let mut failures = Failures::default();
    for (name, observed, hand) in &cases {
        failures.same(
            &format!("rounds of the {name}, message count"),
            &observed.len(),
            &hand.len(),
        );
        for (id, values) in hand {
            failures.entries(
                &format!("rounds of the {name}, {id}"),
                observed.get(id).map(Vec::as_slice),
                values,
            );
        }
    }
    failures.entries(
        "rounds of the chain with n=1, f0→v0",
        one.get(&to_first).map(Vec::as_slice),
        &ints(&[3, 7]),
    );
    failures.finish()
}

#[test]
fn helper_rows_of_the_gate() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    let (sender, receiver) = mpsc::channel();
    let before = GATE.highest_after_wait_for(0)?;
    let short = GATE
        .highest_after_wait_within(1, Duration::from_millis(50))
        .map_err(|error| error.to_string());
    for index in 0..2 {
        let sender = sender.clone();
        thread::spawn(move || {
            GATE.pass();
            let _ = sender.send(index);
        });
    }
    let highest = GATE.highest_after_wait_for(2)?;
    let early = receiver.try_recv();
    GATE.open();
    let mut returned = vec![receiver.recv_timeout(LIMIT), receiver.recv_timeout(LIMIT)];
    returned.sort_by_key(|value| value.as_ref().ok().copied());
    let after = GATE.highest_after_wait_for(0)?;
    let mut failures = Failures::default();
    failures.same("gate: highest count before a pass", &before, &0);
    failures.same(
        "gate: a wait of 50 ms for 1 thread before a pass",
        &short,
        &Err(
            "the wait at the gate timed out after 50ms: observed 0 thread(s) inside `pass` together, expected 1"
                .to_owned(),
        ),
    );
    failures.same("gate: highest count with two threads in pass", &highest, &2);
    failures.same(
        "gate: a pass that returned before open",
        &early,
        &Err(mpsc::TryRecvError::Empty),
    );
    failures.same(
        "gate: the passes that returned after open",
        &returned,
        &vec![Ok(0), Ok(1)],
    );
    failures.same(
        "gate: highest count after the two passes returned",
        &after,
        &2,
    );
    failures.finish()
}
