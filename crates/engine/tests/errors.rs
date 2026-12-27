//! The errors of a run, each with its count of pool calls: a token that is cancelled before the start, in each configuration; a token that a rule cancels, in each configuration; a schedule with two levels in the wrong order; a schedule with one message left out, for an input of the belief of the first variable and of the last one; a schedule of another graph; a message of a factor whose scope does not hold the variable; a rule that cannot reserve its result, in a message job and in a belief job, with the job that the error names and the text of the error; and a graph that is not a tree, for `run` and for `run_schedule`. Five of them also hold the count of rule entries of a run: the token that a rule cancels, the two schedules with one message left out, the schedule of another graph, and the message of a factor whose scope does not hold the variable. A rule entry is one call of `zero` or of `one` of a carrier that counts them, and a rule that returns `Ok` makes one. A level with a rule that returns an error and a later job: a run and a shutdown that do not return while the later job is at a gate, and a panic of the later job at the `JoinHandle`. A level whose two rules each return an error, listed against the order of `MessageId`: the error of the run names the first job in list order. A token that a rule cancels on a pool of 1: the count of `mul` calls of a level and of the beliefs. A token that the two jobs of the last level cancel after they started. A token that the three jobs of level 1 of the star cancel after they started. Also a schedule with one level twice, and a panic in a rule, at the `JoinHandle` and on a thread with no tokio runtime. Also the text and the source of `EngineError::Graph`, built from a `GraphError::Allocation` with the error of a reservation. A test with a gate opens the gate after the steps that follow the start of its run, on an `Ok` and on an `Err` of those steps, and reports an `Err` of them with each mismatch that came before it.

#[macro_use]
mod common;

use std::collections::TryReserveError;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::Duration;

use anyhow::Context;
use common::{
    Failures, Gate, LIMIT, block_on, chain, fv, ints, payload_text, star, star_levels, triangle_k,
    var, vf,
};
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{Engine, EngineError, Executor, Job, StaticScheduler, run, run_schedule};
use tendrel_graph::{FactorGraph, GraphError, MessageId, Schedule, ScheduleError};
use tendrel_rules::RulesError;
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// Defines the carrier `$name` over `Exact`. Its `zero` and its `one` each add 1 to the counter `$entries`. Its `add` and its `mul` give the `Exact` result, and its `mul` runs `$hook` first.
macro_rules! counting_carrier {
    ($name:ident, $entries:ident, $hook:block) => {
        #[derive(Debug, Clone, PartialEq)]
        struct $name(Exact);

        impl Semiring for $name {
            fn zero() -> Self {
                $entries.fetch_add(1, Ordering::SeqCst);
                Self(<Exact as Semiring>::zero())
            }

            fn one() -> Self {
                $entries.fetch_add(1, Ordering::SeqCst);
                Self(<Exact as Semiring>::one())
            }

            fn add(&self, other: &Self) -> Self {
                Self(<Exact as Semiring>::add(&self.0, &other.0))
            }

            fn mul(&self, other: &Self) -> Self {
                $hook
                Self(<Exact as Semiring>::mul(&self.0, &other.0))
            }
        }
    };
}

configurations!(
    cancelled_before_ct_pool1,
    cancelled_before_ct_pool4,
    cancelled_before_mt_pool4,
    |config, pool| {
        let graph = star().graph(Exact::clone)?;
        let mut failures = Failures::default();
        let early: anyhow::Result<()> = async {
            let executor = Arc::new(Executor::with_num_threads(pool)?);
            let token = CancellationToken::new();
            token.cancel();
            let direct = run(
                Arc::clone(&executor),
                Arc::clone(&graph),
                StaticScheduler,
                token.clone(),
            );
            let direct = timeout(LIMIT, direct)
                .await
                .context("E1: run has no end")?
                .map(|outcome| outcome.message_count());
            failures.same(
                &format!("E1 {config} run under a cancelled token"),
                &direct,
                &Err(EngineError::Cancelled),
            );
            failures.same(
                &format!(
                    "E1 {config} submitted() after run: no job, the token is cancelled before the first job"
                ),
                &executor.submitted(),
                &0,
            );

            let executor = Arc::new(Executor::with_num_threads(pool)?);
            let scheduled = run_schedule(
                Arc::clone(&executor),
                Arc::clone(&graph),
                Schedule::from_levels(star_levels(&graph)?),
                token,
            );
            let scheduled = timeout(LIMIT, scheduled)
                .await
                .context("E1: run_schedule has no end")?
                .map(|outcome| outcome.message_count());
            failures.same(
                &format!("E1 {config} run_schedule under a cancelled token"),
                &scheduled,
                &Err(EngineError::Cancelled),
            );
            failures.same(
                &format!(
                    "E1 {config} submitted() after run_schedule: no job, the token is cancelled before the first job"
                ),
                &executor.submitted(),
                &0,
            );

            let executor = Arc::new(Executor::with_num_threads(pool)?);
            let engine = Engine::new(Arc::clone(&executor));
            engine.cancellation_token().cancel();
            let handle = engine.spawn_run(Arc::clone(&graph), StaticScheduler);
            let spawned = timeout(LIMIT, handle)
                .await
                .context("E1: spawn_run has no end")?
                .context("E1: the task of the run did not end with a value")?
                .map(|outcome| outcome.message_count());
            failures.same(
                &format!("E1 {config} spawn_run under a cancelled token"),
                &spawned,
                &Err(EngineError::Cancelled),
            );
            failures.same(
                &format!(
                    "E1 {config} submitted() after spawn_run: no job, the token is cancelled before the first job"
                ),
                &executor.submitted(),
                &0,
            );
            Ok(())
        }
        .await;
        failures.finish_after(early)
    }
);

configurations!(
    cancel_on_mul_ct_pool1,
    cancel_on_mul_ct_pool4,
    cancel_on_mul_mt_pool4,
    |config, pool| {
        static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
        static ENTRIES: AtomicUsize = AtomicUsize::new(0);
        counting_carrier!(CancelOnMul, ENTRIES, {
            if let Some(token) = TOKEN.get() {
                token.cancel();
            }
        });
        let graph = star().graph(|entry| CancelOnMul(entry.clone()))?;
        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let engine = Engine::new(Arc::clone(&executor));
        anyhow::ensure!(
            TOKEN.set(engine.cancellation_token().clone()).is_ok(),
            "fixture: the token of the test was set before"
        );
        let handle = engine.spawn_run(graph, StaticScheduler);
        let result = timeout(LIMIT, handle)
            .await
            .context("E2: spawn_run has no end")?
            .context("E2: the task of the run did not end with a value")?
            .map(|outcome| outcome.message_count());
        let entries = ENTRIES.load(Ordering::SeqCst);
        // Each rule of level 1 cancels the token in its first `mul`, so a pool thread starts one of them at most before the cancel.
        let started = pool.min(3);
        let mut failures = Failures::default();
        failures.same(
            &format!("E2 {config} run result with CancelOnMul on the star"),
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!(
                "E2 {config} submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rules of level 1 cancel"
            ),
            &executor.submitted(),
            &2,
        );
        failures.same(
            &format!(
                "E2 {config} calls of zero and one, 1 for each rule call: 3 of level 0 + the rules of level 1 that start before the cancel, from 1 to {started}; the expected value is the value of 4..={} nearest to the observed one",
                3 + started
            ),
            &entries,
            &entries.clamp(4, 3 + started),
        );
        failures.finish()
    }
);

/// The result of `run_schedule` of `graph` with the levels `levels`, on `executor` and under a new token: the message count of the outcome, or the error. It is `Err` of the test when the run has no end within `LIMIT`.
async fn scheduled<R: Semiring + 'static>(
    what: &str,
    executor: &Arc<Executor>,
    graph: &Arc<FactorGraph<R>>,
    levels: Vec<Vec<MessageId>>,
) -> anyhow::Result<Result<usize, EngineError>> {
    let result = run_schedule(
        Arc::clone(executor),
        Arc::clone(graph),
        Schedule::from_levels(levels),
        CancellationToken::new(),
    );
    Ok(timeout(LIMIT, result)
        .await
        .with_context(|| format!("{what}: run_schedule has no end within {LIMIT:?}"))?
        .map(|outcome| outcome.message_count()))
}

/// The value of `scheduled` for `graph` and `levels` on a new pool of 4 threads, with the count that the run added to `entries`.
async fn counted<R: Semiring + 'static>(
    what: &str,
    entries: &AtomicUsize,
    graph: &Arc<FactorGraph<R>>,
    levels: Vec<Vec<MessageId>>,
) -> anyhow::Result<(Result<usize, EngineError>, usize)> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let before = entries.load(Ordering::SeqCst);
    let result = scheduled(what, &executor, graph, levels).await?;
    Ok((result, entries.load(Ordering::SeqCst) - before))
}

#[tokio::test(flavor = "current_thread")]
async fn levels_in_the_wrong_order() -> anyhow::Result<()> {
    let graph = star().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut levels = star_levels(&graph)?;
    levels.swap(1, 2);
    let result = scheduled("E3", &executor, &graph, levels).await?;
    let mut failures = Failures::default();
    failures.same(
        "E3 star with the levels 0, 2, 1, 3",
        &result,
        &Err(EngineError::MissingInput {
            needed_by: vf(&graph, 1, 0)?,
            missing: fv(&graph, 1, 1)?,
        }),
    );
    failures.same(
        "E3 submitted(): 1 job of the index + 1 job of the levels and the beliefs, where the read of level 1 fails",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn message_left_out() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);
    counting_carrier!(Counted, ENTRIES, {});
    let graph = star().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let left_out = fv(&graph, 0, 0)?;
    let mut levels = star_levels(&graph)?;
    for level in &mut levels {
        level.retain(|&message| message != left_out);
    }
    let held: usize = levels.iter().map(Vec::len).sum();
    anyhow::ensure!(
        held == 11,
        "fixture: the levels hold {held} messages, expected 11"
    );
    let result = scheduled("E4", &executor, &graph, levels.clone()).await?;
    let (counted_result, entries) = counted(
        "E4 over the counting carrier",
        &ENTRIES,
        &star().graph(|entry| Counted(entry.clone()))?,
        levels,
    )
    .await?;
    let expected = Err(EngineError::MissingBeliefInput {
        variable: var(&graph, 0)?,
        missing: left_out,
    });
    let mut failures = Failures::default();
    failures.same("E4 star with no f0→v0 in the schedule", &result, &expected);
    failures.same(
        "E4 submitted(): 1 job of the index + 1 job of the levels and the beliefs, where the read of the beliefs fails",
        &executor.submitted(),
        &2,
    );
    failures.same(
        "E4 star with no f0→v0 in the schedule, over the counting carrier",
        &counted_result,
        &expected,
    );
    failures.same(
        "E4 calls of zero and one, 1 for each rule call: the 11 messages of the schedule and no belief, where the read of the belief of variable 0 fails",
        &entries,
        &11,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn schedule_of_another_graph() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);
    counting_carrier!(Counted, ENTRIES, {});
    let star_graph = star().graph(Exact::clone)?;
    let graph = chain().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let result = scheduled("E5", &executor, &graph, star_levels(&star_graph)?).await?;
    let (counted_result, entries) = counted(
        "E5 over the counting carrier",
        &ENTRIES,
        &chain().graph(|entry| Counted(entry.clone()))?,
        star_levels(&star_graph)?,
    )
    .await?;
    let expected = Err(EngineError::UnknownMessage {
        message: vf(&star_graph, 3, 2)?,
    });
    let mut failures = Failures::default();
    failures.same("E5 chain with the schedule of the star", &result, &expected);
    failures.same(
        "E5 submitted(): 1 job of the index + 1 job of the levels and the beliefs, where the read of level 0 fails",
        &executor.submitted(),
        &2,
    );
    failures.same(
        "E5 chain with the schedule of the star, over the counting carrier",
        &counted_result,
        &expected,
    );
    failures.same(
        "E5 calls of zero and one, 1 for each rule call: no rule, where the read of v3→f2, the third message of level 0, fails",
        &entries,
        &0,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn message_outside_a_scope() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);
    counting_carrier!(Counted, ENTRIES, {});
    let graph = star().graph(Exact::clone)?;
    let first = Arc::new(Executor::with_num_threads(4)?);
    let from_variable = vf(&graph, 0, 1)?;
    let one_level = vec![vec![vf(&graph, 0, 0)?, from_variable]];
    let of_variable = scheduled("v0→f1", &first, &graph, one_level.clone()).await?;
    let second = Arc::new(Executor::with_num_threads(4)?);
    let from_factor = fv(&graph, 1, 0)?;
    let two_levels = vec![vec![vf(&graph, 0, 0)?], vec![from_factor]];
    let of_factor = scheduled("f1→v0", &second, &graph, two_levels.clone()).await?;
    let counted_graph = star().graph(|entry| Counted(entry.clone()))?;
    let (counted_of_variable, entries_of_variable) = counted(
        "v0→f1 over the counting carrier",
        &ENTRIES,
        &counted_graph,
        one_level,
    )
    .await?;
    let (counted_of_factor, entries_of_factor) = counted(
        "f1→v0 over the counting carrier",
        &ENTRIES,
        &counted_graph,
        two_levels,
    )
    .await?;
    let expected_of_variable = Err(EngineError::UnknownMessage {
        message: from_variable,
    });
    let expected_of_factor = Err(EngineError::UnknownMessage {
        message: from_factor,
    });
    let mut failures = Failures::default();
    failures.same(
        "star with the one level v0→f0, v0→f1, where the scope of factor 1 does not hold variable 0",
        &of_variable,
        &expected_of_variable,
    );
    failures.same(
        "submitted() after the level v0→f0, v0→f1: 1 job of the index + 1 job of the levels and the beliefs, where the read of level 0 fails",
        &first.submitted(),
        &2,
    );
    failures.same(
        "star with the levels v0→f0 and f1→v0, where the scope of factor 1 does not hold variable 0",
        &of_factor,
        &expected_of_factor,
    );
    failures.same(
        "submitted() after the levels v0→f0 and f1→v0: 1 job of the index + 1 job of the levels and the beliefs, where the read of level 1 fails",
        &second.submitted(),
        &2,
    );
    failures.same(
        "star with the one level v0→f0, v0→f1, over the counting carrier",
        &counted_of_variable,
        &expected_of_variable,
    );
    failures.same(
        "calls of zero and one after the level v0→f0, v0→f1, 1 for each rule call: no rule, where the read of v0→f1 in level 0 fails",
        &entries_of_variable,
        &0,
    );
    failures.same(
        "star with the levels v0→f0 and f1→v0, over the counting carrier",
        &counted_of_factor,
        &expected_of_factor,
    );
    failures.same(
        "calls of zero and one after the levels v0→f0 and f1→v0, 1 for each rule call: the rule of v0→f0 in level 0, where the read of level 1 fails",
        &entries_of_factor,
        &1,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn message_in_two_levels() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);

    /// A carrier over `Exact` whose `zero` and `one` each add 1 to `ENTRIES`.
    #[derive(Debug, Clone, PartialEq)]
    struct Counted(Exact);

    impl Semiring for Counted {
        fn zero() -> Self {
            ENTRIES.fetch_add(1, Ordering::SeqCst);
            Self(<Exact as Semiring>::zero())
        }

        fn one() -> Self {
            ENTRIES.fetch_add(1, Ordering::SeqCst);
            Self(<Exact as Semiring>::one())
        }

        fn add(&self, other: &Self) -> Self {
            Self(<Exact as Semiring>::add(&self.0, &other.0))
        }

        fn mul(&self, other: &Self) -> Self {
            Self(<Exact as Semiring>::mul(&self.0, &other.0))
        }
    }

    let model = star();
    let graph = model.graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut levels = star_levels(&graph)?;
    let again = levels
        .get(1)
        .cloned()
        .context("fixture: the star has no level 1")?;
    levels.insert(2, again);
    let result = run_schedule(
        Arc::clone(&executor),
        Arc::clone(&graph),
        Schedule::from_levels(levels),
        CancellationToken::new(),
    );
    let result = timeout(LIMIT, result)
        .await
        .context("star with level 1 twice: run_schedule has no end")?
        .map(|outcome| (outcome.message_count(), outcome.beliefs().to_vec()));
    let mut failures = Failures::default();
    failures.same(
        "star with the levels 0, 1, 1, 2, 3: message count and beliefs",
        &result,
        &Ok((12, model.marginals.clone())),
    );
    failures.same(
        "star with the levels 0, 1, 1, 2, 3: submitted(), 1 job of the index + 1 job of the levels and the beliefs",
        &executor.submitted(),
        &2,
    );
    let counted = model.graph(|entry| Counted(entry.clone()))?;
    let mut counted_levels = star_levels(&counted)?;
    let again = counted_levels
        .get(1)
        .cloned()
        .context("fixture: the star over the counting carrier has no level 1")?;
    counted_levels.insert(2, again);
    let before = ENTRIES.load(Ordering::SeqCst);
    let counted_run = run_schedule(
        Arc::new(Executor::with_num_threads(4)?),
        counted,
        Schedule::from_levels(counted_levels),
        CancellationToken::new(),
    );
    let counted_result = timeout(LIMIT, counted_run)
        .await
        .context("star with level 1 twice, over the counting carrier: run_schedule has no end")?
        .map(|outcome| outcome.message_count());
    let entries = ENTRIES.load(Ordering::SeqCst) - before;
    failures.same(
        "star with the levels 0, 1, 1, 2, 3, over the counting carrier: message count",
        &counted_result,
        &Ok(12),
    );
    failures.same(
        "star with the levels 0, 1, 1, 2, 3: calls of zero and one, 1 for each rule call: 3 messages in each of the 5 listed levels + 4 beliefs",
        &entries,
        &19,
    );
    failures.finish()
}

fn reservation_failure() -> anyhow::Result<TryReserveError> {
    match Vec::<Exact>::new().try_reserve_exact(usize::MAX) {
        Err(source) => Ok(source),
        Ok(()) => anyhow::bail!("the reservation of usize::MAX entries succeeded"),
    }
}

#[tokio::test(flavor = "current_thread")]
async fn rule_error_of_a_message_job() -> anyhow::Result<()> {
    let graph = Arc::new(FactorGraph::<Exact>::new(
        vec![usize::MAX, 0],
        vec![(vec![0, 1], vec![])],
    )?);
    let failed = vf(&graph, 0, 0)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let handle = engine.spawn_run(graph, StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .context("cardinalities [usize::MAX, 0]: spawn_run has no end")?
        .context("cardinalities [usize::MAX, 0]: the task of the run did not end with a value")?
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "cardinalities [usize::MAX, 0] with one factor on [0, 1]: run result",
        &result,
        &Err(EngineError::Rule {
            job: Job::Message(failed),
            source: RulesError::Allocation {
                list: "result",
                cardinality: usize::MAX,
                source: reservation_failure()?,
            },
        }),
    );
    failures.same(
        "cardinalities [usize::MAX, 0] with one factor on [0, 1]: text of the error of the rule of v0→f0",
        &result.as_ref().err().map(ToString::to_string),
        &Some("a rule or normalize returned an error in the job of the message v0→f0".to_owned()),
    );
    failures.same(
        "cardinalities [usize::MAX, 0] with one factor on [0, 1]: submitted(), 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rule of v0→f0 in level 0 returns Err",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn rule_error_of_a_belief_job() -> anyhow::Result<()> {
    let graph = Arc::new(FactorGraph::<Exact>::new(vec![usize::MAX], vec![])?);
    let failed = var(&graph, 0)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let result = run_schedule(
        Arc::clone(&executor),
        graph,
        Schedule::from_levels(vec![]),
        CancellationToken::new(),
    );
    let result = timeout(LIMIT, result)
        .await
        .context("cardinalities [usize::MAX]: run_schedule has no end")?
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "cardinalities [usize::MAX] with no factor and a schedule of 0 levels: run result",
        &result,
        &Err(EngineError::Rule {
            job: Job::Belief(failed),
            source: RulesError::Allocation {
                list: "result",
                cardinality: usize::MAX,
                source: reservation_failure()?,
            },
        }),
    );
    failures.same(
        "cardinalities [usize::MAX] with no factor and a schedule of 0 levels: text of the error of the rule of the belief",
        &result.as_ref().err().map(ToString::to_string),
        &Some(
            "a rule or normalize returned an error in the job of the belief of variable 0"
                .to_owned(),
        ),
    );
    failures.same(
        "cardinalities [usize::MAX] with no factor and a schedule of 0 levels: submitted(), 1 job of the index + 1 job of the levels and the beliefs, where the rule of the belief returns Err",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[test]
fn graph_error_of_a_run_text_and_source() -> anyhow::Result<()> {
    let inner = GraphError::Allocation {
        list: "index",
        count: 7,
        source: reservation_failure()?,
    };
    let error = EngineError::from(inner.clone());
    let of_schedule = EngineError::from(ScheduleError::from(inner.clone()));
    let mut failures = Failures::default();
    failures.same(
        "EngineError::from of GraphError::Allocation with the count 7",
        &error,
        &EngineError::Graph(inner.clone()),
    );
    failures.same(
        "text of EngineError::Graph",
        &error.to_string(),
        &"the index of the graph was not built".to_owned(),
    );
    failures.same(
        "source() of EngineError::Graph",
        &std::error::Error::source(&error).and_then(|source| source.downcast_ref::<GraphError>()),
        &Some(&inner),
    );
    failures.same(
        "EngineError::from of ScheduleError::from of GraphError::Allocation with the count 7",
        &of_schedule,
        &EngineError::Schedule(ScheduleError::Graph(inner.clone())),
    );
    failures.same(
        "text of EngineError::Schedule of ScheduleError::Graph",
        &of_schedule.to_string(),
        &"the run has no schedule for the graph".to_owned(),
    );
    failures.finish()
}

/// A tree with the cardinalities `[usize::MAX, 0, 2, 2, 0]` and three factors: factor 0 on `[0, 1, 2]` and factor 1 on `[0, 4]`, each with an empty table, and factor 2 on `[2, 3]` with the table 1, 2, 3, 4, where each entry is `lift` of the value. It is `Err` when level 1 of `levels` is not `[f1→v0, f2→v2]`.
fn error_beside_a_product<R>(lift: impl Fn(&Exact) -> R) -> anyhow::Result<Arc<FactorGraph<R>>> {
    let table = ints(&[1, 2, 3, 4]).iter().map(lift).collect();
    let graph = Arc::new(FactorGraph::new(
        vec![usize::MAX, 0, 2, 2, 0],
        vec![
            (vec![0, 1, 2], vec![]),
            (vec![0, 4], vec![]),
            (vec![2, 3], table),
        ],
    )?);
    let schedule = tendrel_graph::levels(&graph)?;
    let observed = schedule.levels().get(1);
    let expected = vec![fv(&graph, 1, 0)?, fv(&graph, 2, 2)?];
    anyhow::ensure!(
        observed == Some(&expected),
        "fixture: observed level 1 {observed:?}, expected {expected:?}"
    );
    Ok(graph)
}

/// The `Rule` error of the message `f1→v0` of `graph`, a graph of `error_beside_a_product`.
fn error_of_the_first_job<R>(graph: &FactorGraph<R>) -> anyhow::Result<EngineError> {
    Ok(EngineError::Rule {
        job: Job::Message(fv(graph, 1, 0)?),
        source: RulesError::Allocation {
            list: "result",
            cardinality: usize::MAX,
            source: reservation_failure()?,
        },
    })
}

#[tokio::test(flavor = "current_thread")]
async fn level_awaits_a_job_at_the_gate_after_an_error() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static PASSED: AtomicUsize = AtomicUsize::new(0);
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        PASSED.fetch_add(1, Ordering::SeqCst);
    });
    let graph = error_beside_a_product(|entry| GateOnMul(entry.clone()))?;
    let expected = error_of_the_first_job(&graph)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let future = run(
            Arc::clone(&executor),
            graph,
            StaticScheduler,
            CancellationToken::new(),
        );
        let mut task = tokio::spawn(async move {
            let result = future.await.map(|outcome| outcome.message_count());
            (result, PASSED.load(Ordering::SeqCst))
        });
        timeout(
            LIMIT + LIMIT,
            tokio::task::spawn_blocking(|| GATE.highest_after_wait_for(1)),
        )
        .await
        .context("A1: the wait at the gate has no end")?
        .context("A1: the task of the wait at the gate did not end with a value")?
        .context("A1: the wait at the gate returned an error")?;
        let held = timeout(Duration::from_millis(50), &mut task).await;
        failures.same(
            "A1 the run returned within 50 ms, with the job of f2→v2 at the gate",
            &held.is_ok(),
            &false,
        );
        GATE.open();
        let (result, passed) = match held {
            Ok(joined) => joined,
            Err(_) => timeout(LIMIT, task)
                .await
                .context("A1: the run has no end after the gate opened")?,
        }
        .context("A1: the task of the run did not end with a value")?;
        failures.same("A1 run result", &result, &Err(expected));
        failures.same(
            "A1 mul calls that passed the gate when the run returned",
            &passed,
            &4,
        );
        failures.same(
            "A1 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rule of f1→v0 in level 1 returns Err",
            &executor.submitted(),
            &2,
        );
        Ok(())
    }
    .await;
    GATE.open();
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn panic_of_a_later_job_comes_before_an_error() -> anyhow::Result<()> {
    let graph = error_beside_a_product(|entry| PanicOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let handle = engine.spawn_run(graph, StaticScheduler);
    let joined = timeout(LIMIT, handle)
        .await
        .context("A2: spawn_run has no end")?;
    let observed = match joined {
        Ok(result) => format!(
            "the task ended with {:?}",
            result.map(|outcome| outcome.message_count())
        ),
        Err(error) if error.is_panic() => format!(
            "JoinError with is_panic(), payload: {}",
            payload_text(error.into_panic().as_ref())
        ),
        Err(error) => format!("JoinError with no panic: {error}"),
    };
    let mut failures = Failures::default();
    failures.same(
        "A2 JoinHandle of spawn_run, where the rule of f1→v0 returns Err and the rule of f2→v2 panics",
        &observed.as_str(),
        &"JoinError with is_panic(), payload: planted panic in mul",
    );
    failures.same(
        "A2 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rules of level 1 return Err and panic",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

/// A4: a `run_schedule` on the tree with the variables a, h, b, m, z and z2 of the cardinalities 2, 2, 2, `usize::MAX`, 0 and 0, and the factors A on [a, h] with each entry 3, C on [m, z] with an empty table, B on [b, h] with each entry 5 and D on [m, z2, h] with an empty table, whose level 1 holds A→h, C→m and B→h in that order. The rule of A→h panics with the text `planted panic in mul on 3`, the rule of C→m returns `Err`, and the rule of B→h panics with the text `planted panic in mul on 5`. The rule of A→h panics only after the rule of B→h began its panic and a pause of `A_AFTER_B` passed, so B→h panics first in time and A→h first in list order. The `JoinHandle` of the task of the run holds the panic of A→h, the first job of the level in list order whose rule panicked.
#[tokio::test(flavor = "current_thread")]
async fn first_panic_in_list_order_comes_before_a_later_one() -> anyhow::Result<()> {
    /// Whether the rule of B→h began its panic, with the condition variable that wakes the rule of A→h.
    static B_PANICKED: (Mutex<bool>, Condvar) = (Mutex::new(false), Condvar::new());
    /// The pause of the rule of A→h between the start of the panic of B→h and its own panic.
    const A_AFTER_B: Duration = Duration::from_millis(50);

    /// A carrier over `Exact`. Its `mul` with an operand 5 marks `B_PANICKED` and panics with the text `planted panic in mul on 5`. Its `mul` with an operand 3 waits up to `LIMIT` for `B_PANICKED`, then waits `A_AFTER_B` and panics with the text `planted panic in mul on 3`; when `LIMIT` passes first, it panics with a text that holds `timed out`.
    #[derive(Debug, Clone, PartialEq)]
    struct PanicOnMarker(Exact);

    impl Semiring for PanicOnMarker {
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
            let (flag, changed) = &B_PANICKED;
            for operand in [&self.0, &other.0] {
                if *operand == Exact::from_integer(5.into()) {
                    *flag.lock().expect(
                        "invariant: no thread panics while it holds the lock of the flag",
                    ) = true;
                    changed.notify_all();
                    panic!("planted panic in mul on {operand}");
                }
                if *operand == Exact::from_integer(3.into()) {
                    let (guard, waited) = changed
                        .wait_timeout_while(
                            flag.lock().expect(
                                "invariant: no thread panics while it holds the lock of the flag",
                            ),
                            LIMIT,
                            |panicked| !*panicked,
                        )
                        .expect("invariant: no thread panics while it holds the lock of the flag");
                    drop(guard);
                    assert!(
                        !waited.timed_out(),
                        "planted wait of the rule of A→h timed out after {LIMIT:?} with no panic of B→h"
                    );
                    std::thread::sleep(A_AFTER_B);
                    panic!("planted panic in mul on {operand}");
                }
            }
            Self(<Exact as Semiring>::mul(&self.0, &other.0))
        }
    }

    let marked = |value: i64| vec![PanicOnMarker(Exact::from_integer(value.into())); 4];
    let graph = Arc::new(FactorGraph::new(
        vec![2, 2, 2, usize::MAX, 0, 0],
        vec![
            (vec![0, 1], marked(3)),
            (vec![3, 4], vec![]),
            (vec![2, 1], marked(5)),
            (vec![3, 5, 1], vec![]),
        ],
    )?);
    let levels = vec![
        vec![vf(&graph, 0, 0)?, vf(&graph, 4, 1)?, vf(&graph, 2, 2)?],
        vec![fv(&graph, 0, 1)?, fv(&graph, 1, 3)?, fv(&graph, 2, 1)?],
    ];
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let task = tokio::spawn(run_schedule(
        Arc::clone(&executor),
        graph,
        Schedule::from_levels(levels),
        CancellationToken::new(),
    ));
    let joined = timeout(LIMIT, task)
        .await
        .context("A4: run_schedule has no end")?;
    let observed = match joined {
        Ok(result) => format!(
            "the task ended with {:?}",
            result.map(|outcome| outcome.message_count())
        ),
        Err(error) if error.is_panic() => format!(
            "JoinError with is_panic(), payload: {}",
            payload_text(error.into_panic().as_ref())
        ),
        Err(error) => format!("JoinError with no panic: {error}"),
    };
    let mut failures = Failures::default();
    failures.same(
        "A4 JoinHandle of run_schedule, where level 1 holds A→h (panics on 3), C→m (Err) and B→h (panics on 5) in that order",
        &observed.as_str(),
        &"JoinError with is_panic(), payload: planted panic in mul on 3",
    );
    failures.finish()
}

/// A5: a `run_schedule` on a pool of 4 threads, on the cardinalities `[usize::MAX, usize::MAX, 0]` with one factor on `[0, 1, 2]` with an empty table, with the one level `[v1→f0, v0→f0]`. The rule of each of the two messages returns `Allocation` with the list `"result"`. The error of the run names `v1→f0`, the first job of the level in list order, and `v0→f0` is the lesser `MessageId` of the two. A second run on the same graph with the one level `[v0→f0]` returns the error of `v0→f0`.
#[tokio::test(flavor = "current_thread")]
async fn first_rule_error_in_list_order_comes_before_a_later_one() -> anyhow::Result<()> {
    let graph = Arc::new(FactorGraph::<Exact>::new(
        vec![usize::MAX, usize::MAX, 0],
        vec![(vec![0, 1, 2], vec![])],
    )?);
    let first = vf(&graph, 1, 0)?;
    let later = vf(&graph, 0, 0)?;
    anyhow::ensure!(
        later < first,
        "fixture: {later} is not below {first} in the order of MessageId"
    );
    let expected = Err(EngineError::Rule {
        job: Job::Message(first),
        source: RulesError::Allocation {
            list: "result",
            cardinality: usize::MAX,
            source: reservation_failure()?,
        },
    });
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let result = scheduled("A5", &executor, &graph, vec![vec![first, later]]).await?;
    let alone = scheduled(
        "A5 the one level v0→f0",
        &Arc::new(Executor::with_num_threads(4)?),
        &graph,
        vec![vec![later]],
    )
    .await?;
    let expected_alone = Err(EngineError::Rule {
        job: Job::Message(later),
        source: RulesError::Allocation {
            list: "result",
            cardinality: usize::MAX,
            source: reservation_failure()?,
        },
    });
    let mut failures = Failures::default();
    failures.same(
        "A5 cardinalities [usize::MAX, usize::MAX, 0] with one factor on [0, 1, 2] and the one level v1→f0, v0→f0, where the rule of each message returns Err: run_schedule result",
        &result,
        &expected,
    );
    failures.same(
        "A5 text of the error of the run",
        &result.as_ref().err().map(ToString::to_string),
        &Some("a rule or normalize returned an error in the job of the message v1→f0".to_owned()),
    );
    failures.same(
        "A5 submitted(): 1 job of the index + 1 job of the levels and the beliefs, where the two rules of level 0 return Err",
        &executor.submitted(),
        &2,
    );
    failures.same(
        "A5 the same graph with the one level v0→f0: run_schedule result",
        &alone,
        &expected_alone,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn shutdown_awaits_a_job_at_the_gate_after_an_error() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
    });
    let graph = error_beside_a_product(|entry| GateOnMul(entry.clone()))?;
    let expected = error_of_the_first_job(&graph)?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let engine = Engine::new(Arc::clone(&executor));
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let handle = engine.spawn_run(graph, StaticScheduler);
        timeout(
            LIMIT + LIMIT,
            tokio::task::spawn_blocking(|| GATE.highest_after_wait_for(1)),
        )
        .await
        .context("A3: the wait at the gate has no end")?
        .context("A3: the task of the wait at the gate did not end with a value")?
        .context("A3: the wait at the gate returned an error")?;
        let first = timeout(Duration::from_millis(50), engine.shutdown()).await;
        failures.same(
            "A3 shutdown returned within 50 ms, with the job of f2→v2 at the gate",
            &first.is_ok(),
            &false,
        );
        GATE.open();
        let second = timeout(LIMIT, engine.shutdown()).await;
        failures.same(
            "A3 shutdown returns after the gate opened",
            &second.is_ok(),
            &true,
        );
        let result = timeout(LIMIT, handle)
            .await
            .context("A3: the run has no end after the gate opened")?
            .context("A3: the task of the run did not end with a value")?
            .map(|outcome| outcome.message_count());
        failures.same("A3 run result", &result, &Err(expected));
        failures.same(
            "A3 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rule of f1→v0 in level 1 returns Err",
            &executor.submitted(),
            &2,
        );
        Ok(())
    }
    .await;
    GATE.open();
    failures.finish_after(early)
}

/// The pair: two variables of cardinality 2 and one factor on `[0, 1]` with the table 1, 2, 3, 4, where each entry is `lift` of the value.
fn pair<R>(lift: impl Fn(&Exact) -> R) -> anyhow::Result<Arc<FactorGraph<R>>> {
    let table = ints(&[1, 2, 3, 4]).iter().map(lift).collect();
    Ok(Arc::new(FactorGraph::new(
        vec![2, 2],
        vec![(vec![0, 1], table)],
    )?))
}

#[tokio::test(flavor = "current_thread")]
async fn cancel_in_a_level_stops_its_later_job() -> anyhow::Result<()> {
    static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
    static MULS: AtomicUsize = AtomicUsize::new(0);
    carrier_with_mul_hook!(CancelOnMul, {
        MULS.fetch_add(1, Ordering::SeqCst);
        if let Some(token) = TOKEN.get() {
            token.cancel();
        }
    });
    let graph = pair(|entry| CancelOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let engine = Engine::new(Arc::clone(&executor));
    anyhow::ensure!(
        TOKEN.set(engine.cancellation_token().clone()).is_ok(),
        "fixture: the token of the test was set before"
    );
    let handle = engine.spawn_run(graph, StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .context("B1: spawn_run has no end")?
        .context("B1: the task of the run did not end with a value")?
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "B1 run result with CancelOnMul on the pair, on a pool of 1",
        &result,
        &Err(EngineError::Cancelled),
    );
    failures.same(
        "B1 mul calls of level 1, where each of f0→v0 and f0→v1 makes 4",
        &MULS.load(Ordering::SeqCst),
        &4,
    );
    failures.same(
        "B1 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the first rule of level 1 cancels",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn cancel_in_the_beliefs_stops_a_later_job() -> anyhow::Result<()> {
    static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
    static MULS: AtomicUsize = AtomicUsize::new(0);
    carrier_with_mul_hook!(CancelOnMul, {
        MULS.fetch_add(1, Ordering::SeqCst);
        if let Some(token) = TOKEN.get() {
            token.cancel();
        }
    });
    let graph = Arc::new(FactorGraph::<CancelOnMul>::new(
        vec![2, 2, 0],
        vec![(vec![0, 1, 2], vec![])],
    )?);
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let engine = Engine::new(Arc::clone(&executor));
    anyhow::ensure!(
        TOKEN.set(engine.cancellation_token().clone()).is_ok(),
        "fixture: the token of the test was set before"
    );
    let handle = engine.spawn_run(graph, StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .context("B2: spawn_run has no end")?
        .context("B2: the task of the run did not end with a value")?
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "B2 run result with CancelOnMul on the cardinalities [2, 2, 0] with one factor on [0, 1, 2], on a pool of 1",
        &result,
        &Err(EngineError::Cancelled),
    );
    failures.same(
        "B2 mul calls of the beliefs, where each of the beliefs of variables 0 and 1 makes 2",
        &MULS.load(Ordering::SeqCst),
        &2,
    );
    failures.same(
        "B2 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the first rule of the beliefs cancels",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn cancel_in_the_last_level_stops_before_the_beliefs() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
    carrier_with_mul_hook!(GateThenCancelOnMul, {
        GATE.pass();
        if let Some(token) = TOKEN.get() {
            token.cancel();
        }
    });
    let graph = pair(|entry| GateThenCancelOnMul(entry.clone()))?;
    let schedule = tendrel_graph::levels(&graph)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let token = CancellationToken::new();
    anyhow::ensure!(
        TOKEN.set(token.clone()).is_ok(),
        "fixture: the token of the test was set before"
    );
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let task = tokio::spawn(run_schedule(Arc::clone(&executor), graph, schedule, token));
        let at_gate = timeout(
            LIMIT + LIMIT,
            tokio::task::spawn_blocking(|| GATE.highest_after_wait_for(2)),
        )
        .await
        .context("B3: the wait at the gate has no end")?
        .context("B3: the task of the wait at the gate did not end with a value")?
        .context("B3: the wait at the gate returned an error")?;
        GATE.open();
        let result = timeout(LIMIT, task)
            .await
            .context("B3: run_schedule has no end after the gate opened")?
            .context("B3: the task of the run did not end with a value")?
            .map(|outcome| outcome.message_count());
        failures.same(
            "B3 highest count of jobs of the last level at the gate together",
            &at_gate,
            &2,
        );
        failures.same(
            "B3 run_schedule result on the pair, where the two jobs of the last level cancel the token after they started",
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            "B3 submitted(): 1 job of the index + 1 job of the levels and the beliefs, where the rules of the last level cancel",
            &executor.submitted(),
            &2,
        );
        Ok(())
    }
    .await;
    GATE.open();
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn cancel_in_a_level_stops_before_the_next_level() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
    carrier_with_mul_hook!(GateThenCancelOnMul, {
        GATE.pass();
        if let Some(token) = TOKEN.get() {
            token.cancel();
        }
    });
    let graph = star().graph(|entry| GateThenCancelOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let token = CancellationToken::new();
    anyhow::ensure!(
        TOKEN.set(token.clone()).is_ok(),
        "fixture: the token of the test was set before"
    );
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let task = tokio::spawn(run(Arc::clone(&executor), graph, StaticScheduler, token));
        let at_gate = timeout(
            LIMIT + LIMIT,
            tokio::task::spawn_blocking(|| GATE.highest_after_wait_for(3)),
        )
        .await
        .context("B4: the wait at the gate has no end")?
        .context("B4: the task of the wait at the gate did not end with a value")?
        .context("B4: the wait at the gate returned an error")?;
        GATE.open();
        let result = timeout(LIMIT, task)
            .await
            .context("B4: run has no end after the gate opened")?
            .context("B4: the task of the run did not end with a value")?
            .map(|outcome| outcome.message_count());
        failures.same(
            "B4 highest count of jobs of level 1 at the gate together",
            &at_gate,
            &3,
        );
        failures.same(
            "B4 run result on the star, where the three jobs of level 1 cancel the token after they started",
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            "B4 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rules of level 1 cancel",
            &executor.submitted(),
            &2,
        );
        Ok(())
    }
    .await;
    GATE.open();
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn last_belief_input_left_out() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);
    counting_carrier!(Counted, ENTRIES, {});
    let graph = star().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let left_out = fv(&graph, 2, 3)?;
    let mut levels = star_levels(&graph)?;
    for level in &mut levels {
        level.retain(|&message| message != left_out);
    }
    let held: usize = levels.iter().map(Vec::len).sum();
    anyhow::ensure!(
        held == 11,
        "fixture: the levels hold {held} messages, expected 11"
    );
    let result = scheduled("E4b", &executor, &graph, levels.clone()).await?;
    let (counted_result, entries) = counted(
        "E4b over the counting carrier",
        &ENTRIES,
        &star().graph(|entry| Counted(entry.clone()))?,
        levels,
    )
    .await?;
    let expected = Err(EngineError::MissingBeliefInput {
        variable: var(&graph, 3)?,
        missing: left_out,
    });
    let mut failures = Failures::default();
    failures.same("E4b star with no f2→v3 in the schedule", &result, &expected);
    failures.same(
        "E4b submitted(): 1 job of the index + 1 job of the levels and the beliefs, where the read of the beliefs fails",
        &executor.submitted(),
        &2,
    );
    failures.same(
        "E4b star with no f2→v3 in the schedule, over the counting carrier",
        &counted_result,
        &expected,
    );
    failures.same(
        "E4b calls of zero and one, 1 for each rule call: the 11 messages of the schedule and no belief, where the read of the belief of variable 3 fails after the reads of variables 0, 1 and 2",
        &entries,
        &11,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn run_schedule_on_a_graph_that_is_not_a_tree() -> anyhow::Result<()> {
    let triangle = triangle_k().graph(Exact::clone)?;
    let first = Arc::new(Executor::with_num_threads(4)?);
    let of_triangle = scheduled("triangle K", &first, &triangle, vec![]).await?;
    let after_triangle = first.submitted();

    let token = CancellationToken::new();
    token.cancel();
    let cancelled = run_schedule(
        Arc::clone(&first),
        Arc::clone(&triangle),
        Schedule::from_levels(vec![]),
        token,
    );
    let cancelled = timeout(LIMIT, cancelled)
        .await
        .context("triangle K under a cancelled token: run_schedule has no end")?
        .map(|outcome| outcome.message_count());

    let apart = Arc::new(FactorGraph::new(
        vec![2, 2],
        vec![(vec![0], ints(&[3, 5])), (vec![1], ints(&[7, 2]))],
    )?);
    let second = Arc::new(Executor::with_num_threads(4)?);
    let level = vec![fv(&apart, 0, 0)?, fv(&apart, 1, 1)?];
    let of_apart = scheduled("two variables apart", &second, &apart, vec![level]).await?;

    let mut failures = Failures::default();
    failures.same(
        "run_schedule on the triangle K with a schedule of 0 levels",
        &of_triangle,
        &Err(EngineError::Schedule(ScheduleError::NotATree)),
    );
    failures.same(
        "submitted() after run_schedule on the triangle K: 1 job of the index, where the run ends at the is_tree() check",
        &after_triangle,
        &1,
    );
    failures.same(
        "run_schedule on the triangle K under a cancelled token",
        &cancelled,
        &Err(EngineError::Cancelled),
    );
    failures.same(
        "run_schedule on the cardinalities [2, 2] with factors on [0] and on [1], with the one level f0→v0, f1→v1",
        &of_apart,
        &Err(EngineError::Schedule(ScheduleError::NotATree)),
    );
    failures.same(
        "submitted() after run_schedule on the cardinalities [2, 2] with factors on [0] and on [1]: 1 job of the index, where the run ends at the is_tree() check",
        &second.submitted(),
        &1,
    );
    failures.finish()
}

/// Panics with the text `planted panic in mul`.
fn planted_panic() {
    panic!("planted panic in mul");
}

carrier_with_mul_hook!(PanicOnMul, {
    planted_panic();
});

#[tokio::test(flavor = "current_thread")]
async fn panic_in_mul_reaches_the_join_handle() -> anyhow::Result<()> {
    let graph = star().graph(|entry| PanicOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let handle = engine.spawn_run(graph, StaticScheduler);
    let joined = timeout(LIMIT, handle)
        .await
        .context("E6: spawn_run has no end")?;
    let observed = match joined {
        Ok(result) => format!(
            "the task ended with {:?}",
            result.map(|outcome| outcome.message_count())
        ),
        Err(error) if error.is_panic() => format!(
            "JoinError with is_panic(), payload: {}",
            payload_text(error.into_panic().as_ref())
        ),
        Err(error) => format!("JoinError with no panic: {error}"),
    };
    let mut failures = Failures::default();
    failures.same(
        "E6 JoinHandle of spawn_run with PanicOnMul on the star",
        &observed.as_str(),
        &"JoinError with is_panic(), payload: planted panic in mul",
    );
    failures.same(
        "E6 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rules of level 1 panic",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[test]
fn panic_in_mul_reaches_the_calling_thread() -> anyhow::Result<()> {
    let graph = star().graph(|entry| PanicOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let future = run(
        Arc::clone(&executor),
        graph,
        StaticScheduler,
        CancellationToken::new(),
    );
    let observed = match catch_unwind(AssertUnwindSafe(|| block_on(future))) {
        Ok(result) => format!(
            "the call returned {:?}",
            result.map(|outcome| outcome.message_count())
        ),
        Err(payload) => format!("panic: {}", payload_text(payload.as_ref())),
    };
    let mut failures = Failures::default();
    failures.same(
        "E7 run under a hand block_on with PanicOnMul on the star",
        &observed.as_str(),
        &"panic: planted panic in mul",
    );
    failures.same(
        "E7 submitted(): 1 job of the schedule and the index + 1 job of the levels and the beliefs, where the rules of level 1 panic",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn triangle_is_not_a_tree() -> anyhow::Result<()> {
    let graph = triangle_k().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let handle = engine.spawn_run(graph, StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .context("E8: spawn_run has no end")?
        .context("E8: the task of the run did not end with a value")?
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "E8 run on the triangle K",
        &result,
        &Err(EngineError::Schedule(ScheduleError::NotATree)),
    );
    failures.same(
        "E8 submitted(): 1 job of the schedule and the index, where the scheduler returns Err",
        &executor.submitted(),
        &1,
    );
    failures.finish()
}
