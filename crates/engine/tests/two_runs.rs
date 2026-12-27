//! Two runs on one executor with a pool of 2 threads: the first run has a level of two messages whose rules each wait at a gate, and each rule of the second run waits at a third gate.

#[macro_use]
mod common;

use std::sync::Arc;
use std::time::Duration;

use anyhow::Context;
use common::{Failures, Gate, LIMIT, fv, star, vf};
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{Executor, StaticScheduler, run, run_schedule};
use tendrel_graph::{FactorGraph, Schedule};
use tokio::task::spawn_blocking;
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// The highest count of threads inside `pass` of `gate` together, read on a blocking thread after one thread or more was inside. It is `Err` with `what` when no thread was inside within `LIMIT`, and when the wait has no end within twice `LIMIT`.
async fn at_gate(what: &str, gate: &'static Gate) -> anyhow::Result<usize> {
    timeout(
        LIMIT + LIMIT,
        spawn_blocking(move || gate.highest_after_wait_for(1)),
    )
    .await
    .with_context(|| format!("{what}: the wait at the gate has no end"))?
    .with_context(|| format!("{what}: the task of the wait did not end with a value"))?
    .with_context(|| format!("{what}: no thread is at the gate"))
}

/// TR1: a `run_schedule` on the tree with the variables a, h and b of cardinality 2 and the factors A on [a, h] with each entry 3 and B on [b, h] with each entry 5, whose level 1 holds A→h and B→h in that order, and a `run` on the star, both on one executor with a pool of 2 threads. The rule of A→h waits at the gate `FIRST`, the rule of B→h waits at the gate `SECOND`, and each `mul` of the star waits at the gate `OTHER`. The steps: the first run starts, and both rules of its level 1 are at their gates. `FIRST` opens. The second run starts. One thread is at `OTHER` while the rule of B→h is at `SECOND`. `SECOND` opens. The first run has no end within `PAUSE`. `OTHER` opens, and the first run returns an outcome with 8 messages and the second run one with 12.
#[tokio::test(flavor = "current_thread")]
async fn a_run_waits_for_a_job_of_another_run() -> anyhow::Result<()> {
    static FIRST: Gate = Gate::new();
    static SECOND: Gate = Gate::new();
    static OTHER: Gate = Gate::new();
    /// The time for which the first run is polled after `SECOND` opened.
    const PAUSE: Duration = Duration::from_millis(100);

    /// A carrier over `Exact`. Its `mul` with an operand 3 passes `FIRST` first, and its `mul` with an operand 5 passes `SECOND` first.
    #[derive(Debug, Clone, PartialEq)]
    struct Marked(Exact);

    impl Semiring for Marked {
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
            for operand in [&self.0, &other.0] {
                if *operand == Exact::from_integer(3.into()) {
                    FIRST.pass();
                }
                if *operand == Exact::from_integer(5.into()) {
                    SECOND.pass();
                }
            }
            Self(<Exact as Semiring>::mul(&self.0, &other.0))
        }
    }

    carrier_with_mul_hook!(GateOnMul, {
        OTHER.pass();
    });

    let marked = |value: i64| vec![Marked(Exact::from_integer(value.into())); 4];
    let graph = Arc::new(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], marked(3)), (vec![2, 1], marked(5))],
    )?);
    let levels = vec![
        vec![vf(&graph, 0, 0)?, vf(&graph, 2, 1)?],
        vec![fv(&graph, 0, 1)?, fv(&graph, 1, 1)?],
        vec![vf(&graph, 1, 0)?, vf(&graph, 1, 1)?],
        vec![fv(&graph, 0, 0)?, fv(&graph, 1, 2)?],
    ];
    let other_graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let mut first_run = tokio::spawn(run_schedule(
            Arc::clone(&executor),
            graph,
            Schedule::from_levels(levels),
            CancellationToken::new(),
        ));
        let at_gates = (
            at_gate("TR1 the rule of A→h", &FIRST).await?,
            at_gate("TR1 the rule of B→h", &SECOND).await?,
        );
        failures.same(
            "TR1 threads at FIRST and at SECOND, with both rules of level 1 of the first run at their gates",
            &at_gates,
            &(1, 1),
        );
        FIRST.open();
        let second_run = tokio::spawn(run(
            Arc::clone(&executor),
            other_graph,
            StaticScheduler,
            CancellationToken::new(),
        ));
        let nested = at_gate("TR1 a rule of the second run", &OTHER)
            .await
            .map_err(|error| format!("{error:#}"));
        failures.same(
            "TR1 threads at OTHER, with the rule of B→h of the first run at SECOND",
            &nested,
            &Ok(1),
        );
        SECOND.open();
        let held = timeout(PAUSE, &mut first_run).await;
        failures.same(
            &format!(
                "TR1 the first run has no end within {PAUSE:?} after SECOND opened, with a rule of the second run at OTHER"
            ),
            &held.is_err(),
            &true,
        );
        OTHER.open();
        let first = match held {
            Ok(joined) => joined,
            Err(_) => timeout(LIMIT, first_run)
                .await
                .context("TR1: the first run has no end after OTHER opened")?,
        }
        .context("TR1: the task of the first run did not end with a value")?
        .map(|outcome| outcome.message_count());
        failures.same("TR1 first run after OTHER opened", &first, &Ok(8));
        let second = timeout(LIMIT, second_run)
            .await
            .context("TR1: the second run has no end after OTHER opened")?
            .context("TR1: the task of the second run did not end with a value")?
            .map(|outcome| outcome.message_count());
        failures.same("TR1 second run after OTHER opened", &second, &Ok(12));
        Ok(())
    }
    .await;
    FIRST.open();
    SECOND.open();
    OTHER.open();
    failures.finish_after(early)
}
