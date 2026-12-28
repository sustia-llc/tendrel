//! The lifecycle of an engine: a shutdown with no run, a `spawn_run` after a shutdown, a shutdown while one job or more waits at a gate, in each configuration, the count of live runs and the closed state of the tracker across a held run and a shutdown, and the token of an engine with a parent. A test with a gate opens the gate after the steps that follow the start of its run, on an `Ok` and on an `Err` of those steps, and reports an `Err` of them with each mismatch that came before it.

#[macro_use]
mod common;

use std::sync::Arc;
use std::time::Duration;

use anyhow::Context;
use common::{Failures, Gate, LIMIT, star};
use tendrel_core::Exact;
use tendrel_engine::{Engine, EngineError, Executor, StaticScheduler};
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

#[tokio::test(flavor = "current_thread")]
async fn shutdown_with_no_run() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let mut failures = Failures::default();
    failures.same(
        "L1 token is cancelled before shutdown",
        &engine.cancellation_token().is_cancelled(),
        &false,
    );
    let first = timeout(LIMIT, engine.shutdown()).await;
    failures.same("L1 first shutdown returns", &first.is_ok(), &true);
    failures.same(
        "L1 token is cancelled after shutdown",
        &engine.cancellation_token().is_cancelled(),
        &true,
    );
    let second = timeout(LIMIT, engine.shutdown()).await;
    failures.same("L1 second shutdown returns", &second.is_ok(), &true);
    failures.same(
        "L1 submitted() after two shutdowns: no run, no job",
        &executor.submitted(),
        &0,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn spawn_run_after_shutdown() -> anyhow::Result<()> {
    let graph = star().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    timeout(LIMIT, engine.shutdown())
        .await
        .context("L2: shutdown has no end")?;
    let handle = engine.spawn_run(graph, StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .context("L2: spawn_run has no end")?
        .context("L2: the task of the run did not end with a value")?
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "L2 spawn_run after shutdown",
        &result,
        &Err(EngineError::Cancelled),
    );
    failures.same(
        "L2 submitted() after spawn_run: no job, the token is cancelled before the first job",
        &executor.submitted(),
        &0,
    );
    failures.finish()
}

configurations!(
    shutdown_at_the_gate_ct_pool1,
    shutdown_at_the_gate_ct_pool4,
    shutdown_at_the_gate_mt_pool4,
    |config, pool| {
        static GATE: Gate = Gate::new();
        carrier_with_mul_hook!(GateOnMul, {
            GATE.pass();
        });
        let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let engine = Engine::new(Arc::clone(&executor));
        let mut failures = Failures::default();
        let early: anyhow::Result<()> = async {
            let handle = engine.spawn_run(graph, StaticScheduler);
            let at_gate = timeout(
                LIMIT + LIMIT,
                tokio::task::spawn_blocking(|| GATE.highest_after_wait_for(1)),
            )
            .await
            .context("L3: the wait at the gate has no end")?
            .context("L3: the task of the wait at the gate did not end with a value")?
            .context("L3: no job came to the gate")?;
            failures.same(
                &format!("L3 {config} a job is at the gate before shutdown"),
                &(at_gate >= 1),
                &true,
            );
            let first = timeout(Duration::from_millis(50), engine.shutdown()).await;
            failures.same(
                &format!("L3 {config} timeout(50 ms, shutdown) is Elapsed"),
                &first.is_err(),
                &true,
            );
            failures.same(
                &format!("L3 {config} token is cancelled after the first shutdown"),
                &engine.cancellation_token().is_cancelled(),
                &true,
            );
            GATE.open();
            let second = timeout(LIMIT, engine.shutdown()).await;
            failures.same(
                &format!("L3 {config} shutdown returns after the gate opened"),
                &second.is_ok(),
                &true,
            );
            let result = timeout(LIMIT, handle)
                .await
                .context("L3: the run has no end after the gate opened")?
                .context("L3: the task of the run did not end with a value")?
                .map(|outcome| outcome.message_count());
            failures.same(
                &format!("L3 {config} run result"),
                &result,
                &Err(EngineError::Cancelled),
            );
            failures.same(
                &format!(
                    "L3 {config} submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, at the gate across the cancel"
                ),
                &executor.submitted(),
                &2,
            );
            Ok(())
        }
        .await;
        GATE.open();
        failures.finish_after(early)
    }
);

#[tokio::test(flavor = "current_thread")]
async fn running_and_is_closed() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
    });
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let engine = Engine::new(Arc::clone(&executor));
    let mut failures = Failures::default();
    failures.same("L5 running() before a run", &engine.running(), &0);
    failures.same(
        "L5 is_closed() before shutdown",
        &engine.is_closed(),
        &false,
    );
    let early: anyhow::Result<()> = async {
        let handle = engine.spawn_run(graph, StaticScheduler);
        let at_gate = timeout(
            LIMIT + LIMIT,
            tokio::task::spawn_blocking(|| GATE.highest_after_wait_for(1)),
        )
        .await
        .context("L5: the wait at the gate has no end")?
        .context("L5: the task of the wait at the gate did not end with a value")?
        .context("L5: no job came to the gate")?;
        failures.same(
            "L5 a job is at the gate before the reads",
            &(at_gate >= 1),
            &true,
        );
        failures.same(
            "L5 running() while one run is held at the gate",
            &engine.running(),
            &1,
        );
        GATE.open();
        let result = timeout(LIMIT, handle)
            .await
            .context("L5: the run has no end after the gate opened")?
            .context("L5: the task of the run did not end with a value")?
            .map(|outcome| outcome.message_count());
        failures.same("L5 error of the run result", &result.err(), &None);
        failures.same("L5 running() after the run ended", &engine.running(), &0);
        failures.same(
            "L5 is_closed() after the run ended, before shutdown",
            &engine.is_closed(),
            &false,
        );
        let shutdown = timeout(LIMIT, engine.shutdown()).await;
        failures.same("L5 shutdown returns", &shutdown.is_ok(), &true);
        failures.same("L5 is_closed() after shutdown", &engine.is_closed(), &true);
        failures.same("L5 running() after shutdown", &engine.running(), &0);
        Ok(())
    }
    .await;
    GATE.open();
    failures.finish_after(early)
}

#[test]
fn token_of_an_engine_with_a_parent() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let mut failures = Failures::default();

    let parent = CancellationToken::new();
    let engine = Engine::with_parent(Arc::clone(&executor), &parent);
    failures.same(
        "L4 token of the engine before a cancel",
        &engine.cancellation_token().is_cancelled(),
        &false,
    );
    parent.cancel();
    failures.same(
        "L4 token of the engine after a cancel of the parent",
        &engine.cancellation_token().is_cancelled(),
        &true,
    );

    let parent = CancellationToken::new();
    let engine = Engine::with_parent(Arc::clone(&executor), &parent);
    engine.cancellation_token().cancel();
    failures.same(
        "L4 token of the engine after its own cancel",
        &engine.cancellation_token().is_cancelled(),
        &true,
    );
    failures.same(
        "L4 parent after a cancel of the token of the engine",
        &parent.is_cancelled(),
        &false,
    );
    failures.finish()
}
