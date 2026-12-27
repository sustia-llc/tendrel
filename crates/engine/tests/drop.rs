//! A drop of a run on the star, on a pool of 1 thread, while the first `mul` of the rule of f0→v1, the first message of level 1, waits at a gate: a dropped future of `run`, of `run_schedule` and of `Session::update`, and an aborted `JoinHandle` of `Engine::spawn_run`. After the drop, each case opens the gate, awaits one job of the executor that does nothing, and reads the factors that the `mul` calls named and the token of the caller.

mod common;

use std::collections::BTreeSet;
use std::fmt::Debug;
use std::pin::pin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, LazyLock, Mutex};

use anyhow::Context;
use common::{Failures, Gate, LIMIT, fac, star, star_levels};
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{
    Engine, Executor, Outcome, ReactiveScheduler, Scheduler, Session, StaticScheduler, run,
    run_schedule,
};
use tendrel_graph::{FactorGraph, Schedule};
use tokio::task::spawn_blocking;
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// What the `mul` calls of the carrier `Named<CASE>` share: a gate, whether a call writes to the set and waits at the gate, and the set of the positions of the factors that the calls named.
struct Shared {
    gate: Gate,
    armed: AtomicBool,
    named: Mutex<BTreeSet<usize>>,
}

/// One `Shared` for each test of this file: the test of `Named<CASE>` has the position `CASE`.
static SHARED: [Shared; 4] = [const {
    Shared {
        gate: Gate::new(),
        armed: AtomicBool::new(false),
        named: Mutex::new(BTreeSet::new()),
    }
}; 4];

/// For each factor of the star, in the order of the positions, the entries of its table other than 1.
static MARKERS: LazyLock<Vec<Vec<Exact>>> = LazyLock::new(|| {
    let one = <Exact as Semiring>::one();
    star()
        .factors
        .into_iter()
        .map(|(_, table)| table.into_iter().filter(|entry| *entry != one).collect())
        .collect()
});

/// A carrier over `Exact`. While `SHARED[CASE]` is armed, its `mul` adds to the set of `SHARED[CASE]` the position of each factor whose list of `MARKERS` holds an operand, and then passes the gate of `SHARED[CASE]`.
#[derive(Debug, Clone, PartialEq)]
struct Named<const CASE: usize>(Exact);

impl<const CASE: usize> Semiring for Named<CASE> {
    fn zero() -> Self {
        Self(<Exact as Semiring>::zero())
    }

    fn one() -> Self {
        Self(<Exact as Semiring>::one())
    }

    fn add(&self, other: &Self) -> Self {
        Self(<Exact as Semiring>::add(&self.0, &other.0))
    }

    fn mul(&self, other: &Self) -> Self {
        let shared = &SHARED[CASE];
        if shared.armed.load(Ordering::SeqCst) {
            for operand in [&self.0, &other.0] {
                for (factor, entries) in MARKERS.iter().enumerate() {
                    if entries.contains(operand) {
                        shared
                            .named
                            .lock()
                            .expect(
                                "invariant: no thread panics while it holds the lock of the set",
                            )
                            .insert(factor);
                    }
                }
            }
            shared.gate.pass();
        }
        Self(<Exact as Semiring>::mul(&self.0, &other.0))
    }
}

/// The star over `Named<CASE>`. It is `Err` when a list of `MARKERS` is empty, when an entry is in two lists of `MARKERS`, and when the levels of `tendrel_graph::levels` on the graph are not the hand levels of the star.
fn named_star<const CASE: usize>() -> anyhow::Result<Arc<FactorGraph<Named<CASE>>>> {
    for (factor, entries) in MARKERS.iter().enumerate() {
        anyhow::ensure!(
            !entries.is_empty(),
            "fixture: the table of factor {factor} of the star holds no entry other than 1"
        );
        for (other, later) in MARKERS.iter().enumerate().skip(factor + 1) {
            let shared: Vec<&Exact> = entries
                .iter()
                .filter(|entry| later.contains(entry))
                .collect();
            anyhow::ensure!(
                shared.is_empty(),
                "fixture: the tables of the factors {factor} and {other} of the star both hold {shared:?}"
            );
        }
    }
    let graph = star().graph(|entry| Named::<CASE>(entry.clone()))?;
    let observed = tendrel_graph::levels(&graph)?;
    let expected = star_levels(&graph)?;
    anyhow::ensure!(
        observed.levels() == expected,
        "fixture: observed the levels {:?} of the star, expected {expected:?}",
        observed.levels()
    );
    Ok(graph)
}

/// The highest count of threads inside `pass` of `gate` together, read on a blocking thread after one thread or more was inside. It is `Err` with `row` when no thread was inside within `LIMIT`, and when the wait has no end within twice `LIMIT`.
async fn at_gate(row: &str, gate: &'static Gate) -> anyhow::Result<usize> {
    timeout(
        LIMIT + LIMIT,
        spawn_blocking(move || gate.highest_after_wait_for(1)),
    )
    .await
    .with_context(|| format!("{row}: the wait at the gate has no end"))?
    .with_context(|| format!("{row}: the task of the wait did not end with a value"))?
    .with_context(|| format!("{row}: no thread is at the gate"))
}

/// Polls `future` until one thread or more was inside `pass` of `gate`, and drops it before the return. It returns the value of `at_gate`. It is `Err` with `row` and the value of `future` when `future` ended first.
async fn drop_at_gate<F>(row: &str, future: F, gate: &'static Gate) -> anyhow::Result<usize>
where
    F: Future,
    F::Output: Debug,
{
    let mut future = pin!(future);
    tokio::select! {
        biased;
        held = at_gate(row, gate) => held,
        ended = &mut future => {
            anyhow::bail!("{row}: the future ended with {ended:?} before a thread was at the gate")
        }
    }
}

/// The steps of a case after the drop of `dropped`, with the rule of f0→v1 at the gate of `shared`: it opens the gate, awaits one job of `executor` that does nothing, and adds one mismatch when the set of `shared` is not the set with factor 0 only, and one when `token` is cancelled. It is `Err` with `row` when the job has no end within `LIMIT`, and when the lock of the set is poisoned.
async fn after_the_drop(
    failures: &mut Failures,
    row: &str,
    dropped: &str,
    shared: &Shared,
    executor: &Executor,
    token: &CancellationToken,
) -> anyhow::Result<()> {
    shared.gate.open();
    timeout(LIMIT, executor.submit(|| ()))
        .await
        .with_context(|| format!("{row}: the job after the drop has no end within {LIMIT:?}"))?;
    let named = shared
        .named
        .lock()
        .map_err(|_| anyhow::anyhow!("{row}: the lock of the set is poisoned"))?
        .clone();
    failures.same(
        &format!(
            "{row} factors that the mul calls named, after the drop of {dropped} with the rule of f0→v1 at the gate and one later job of the pool"
        ),
        &named,
        &BTreeSet::from([0]),
    );
    failures.same(
        &format!("{row} the token of the caller is cancelled after the drop of {dropped}"),
        &token.is_cancelled(),
        &false,
    );
    Ok(())
}

/// DR1: a `run` on the star over `Named<0>` with `StaticScheduler`, on a pool of 1 thread. The future is polled until the first `mul` of the rule of f0→v1 is at the gate, with 1 thread at the gate, and is then dropped. After the gate opened and one job of the executor that does nothing returned, the `mul` calls named factor 0 only, and the token of the run is not cancelled.
#[tokio::test(flavor = "current_thread")]
async fn dropped_run_calls_no_later_rule() -> anyhow::Result<()> {
    const CASE: usize = 0;
    let shared = &SHARED[CASE];
    let graph = named_star::<CASE>()?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let token = CancellationToken::new();
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        shared.armed.store(true, Ordering::SeqCst);
        let future = run(Arc::clone(&executor), graph, StaticScheduler, token.clone());
        let held = drop_at_gate(
            "DR1",
            async { future.await.map(|outcome| outcome.message_count()) },
            &shared.gate,
        )
        .await?;
        failures.same(
            "DR1 threads at the gate at the drop of the future of run",
            &held,
            &1,
        );
        after_the_drop(
            &mut failures,
            "DR1",
            "the future of run",
            shared,
            &executor,
            &token,
        )
        .await
    }
    .await;
    shared.gate.open();
    failures.finish_after(early)
}

/// DR2: a `run_schedule` on the star over `Named<1>` with the hand levels of the star, on a pool of 1 thread. The future is polled until the first `mul` of the rule of f0→v1 is at the gate, with 1 thread at the gate, and is then dropped. After the gate opened and one job of the executor that does nothing returned, the `mul` calls named factor 0 only, and the token of the run is not cancelled.
#[tokio::test(flavor = "current_thread")]
async fn dropped_run_schedule_calls_no_later_rule() -> anyhow::Result<()> {
    const CASE: usize = 1;
    let shared = &SHARED[CASE];
    let graph = named_star::<CASE>()?;
    let schedule = Schedule::from_levels(star_levels(&graph)?);
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let token = CancellationToken::new();
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        shared.armed.store(true, Ordering::SeqCst);
        let future = run_schedule(Arc::clone(&executor), graph, schedule, token.clone());
        let held = drop_at_gate(
            "DR2",
            async { future.await.map(|outcome| outcome.message_count()) },
            &shared.gate,
        )
        .await?;
        failures.same(
            "DR2 threads at the gate at the drop of the future of run_schedule",
            &held,
            &1,
        );
        after_the_drop(
            &mut failures,
            "DR2",
            "the future of run_schedule",
            shared,
            &executor,
            &token,
        )
        .await
    }
    .await;
    shared.gate.open();
    failures.finish_after(early)
}

/// DR3: an `update` of a session on the star over `Named<2>`, on a pool of 1 thread. The session starts while `SHARED[2]` is not armed, and `set_table` then gives each factor the table that it has, so the levels of `ReactiveScheduler` for the changed factors are the hand levels of the star. The future of the `update` is polled until the first `mul` of the rule of f0→v1 is at the gate, with 1 thread at the gate, and is then dropped. After the gate opened and one job of the executor that does nothing returned, the `mul` calls named factor 0 only, and the token of the `update` is not cancelled.
#[tokio::test(flavor = "current_thread")]
async fn dropped_update_calls_no_later_rule() -> anyhow::Result<()> {
    const CASE: usize = 2;
    let shared = &SHARED[CASE];
    let lift = |entry: &Exact| Named::<CASE>(entry.clone());
    let graph = named_star::<CASE>()?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let token = CancellationToken::new();
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let started = Session::start(Arc::clone(&executor), (*graph).clone(), token.clone());
        let mut session = timeout(LIMIT, started)
            .await
            .context("DR3: the start of the session has no end")?
            .context("DR3: the start of the session returned an error")?;
        for (position, (_, table)) in star().factors.iter().enumerate() {
            session
                .set_table(fac(&graph, position)?, table.iter().map(lift).collect())
                .with_context(|| {
                    format!("DR3: set_table of factor {position} returned an error")
                })?;
        }
        let observed = ReactiveScheduler
            .schedule(session.graph(), session.pending())
            .context("DR3: the reactive scheduler returned an error")?;
        let expected = star_levels(&graph)?;
        anyhow::ensure!(
            observed.levels() == expected,
            "fixture: observed the levels {:?} of the update, expected {expected:?}",
            observed.levels()
        );
        shared.armed.store(true, Ordering::SeqCst);
        let held = drop_at_gate(
            "DR3",
            async { session.update(&token).await.map(Outcome::message_count) },
            &shared.gate,
        )
        .await?;
        failures.same(
            "DR3 threads at the gate at the drop of the future of Session::update",
            &held,
            &1,
        );
        after_the_drop(
            &mut failures,
            "DR3",
            "the future of Session::update",
            shared,
            &executor,
            &token,
        )
        .await
    }
    .await;
    shared.gate.open();
    failures.finish_after(early)
}

/// DR4: a `spawn_run` of an engine on the star over `Named<3>` with `StaticScheduler`, on a pool of 1 thread. With the first `mul` of the rule of f0→v1 at the gate and 1 thread at the gate, the test aborts the `JoinHandle` and awaits it, and it holds a `JoinError` with `is_cancelled()`. After the gate opened and one job of the executor that does nothing returned, the `mul` calls named factor 0 only, and the token of the engine is not cancelled.
#[tokio::test(flavor = "current_thread")]
async fn aborted_spawn_run_calls_no_later_rule() -> anyhow::Result<()> {
    const CASE: usize = 3;
    let shared = &SHARED[CASE];
    let graph = named_star::<CASE>()?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let engine = Engine::new(Arc::clone(&executor));
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        shared.armed.store(true, Ordering::SeqCst);
        let handle = engine.spawn_run(graph, StaticScheduler);
        let held = at_gate("DR4", &shared.gate).await?;
        failures.same(
            "DR4 threads at the gate at the abort of the JoinHandle of spawn_run",
            &held,
            &1,
        );
        handle.abort();
        let joined = timeout(LIMIT, handle)
            .await
            .context("DR4: the aborted task has no end")?;
        let observed = match joined {
            Ok(result) => format!(
                "the task ended with {:?}",
                result.map(|outcome| outcome.message_count())
            ),
            Err(error) if error.is_cancelled() => "JoinError with is_cancelled()".to_owned(),
            Err(error) => format!("JoinError with no cancel: {error}"),
        };
        failures.same(
            "DR4 JoinHandle of spawn_run after abort, with the rule of f0→v1 at the gate",
            &observed.as_str(),
            &"JoinError with is_cancelled()",
        );
        after_the_drop(
            &mut failures,
            "DR4",
            "the aborted task of spawn_run",
            shared,
            &executor,
            engine.cancellation_token(),
        )
        .await
    }
    .await;
    shared.gate.open();
    failures.finish_after(early)
}
