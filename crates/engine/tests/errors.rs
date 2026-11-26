//! The errors of a run, each with its count of pool calls: a token that is cancelled before the start, in each configuration; a token that a rule cancels, in each configuration; a schedule with two levels in the wrong order; a schedule with one message left out; a schedule of another graph; a message of a factor whose scope does not hold the variable; a rule that cannot reserve its result, in a message job and in a belief job; and a graph that is not a tree. Also a schedule with one level twice, and a panic in a rule, at the `JoinHandle` and on a thread with no tokio runtime.

#[macro_use]
mod common;

use std::collections::TryReserveError;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, OnceLock};

use anyhow::Context;
use common::{
    Failures, LIMIT, block_on, chain, fv, payload_text, star, star_levels, triangle_k, var, vf,
};
use tendrel_core::Exact;
use tendrel_engine::{Engine, EngineError, Executor, StaticScheduler, run, run_schedule};
use tendrel_graph::{FactorGraph, MessageId, Schedule, ScheduleError};
use tendrel_rules::RulesError;
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

configurations!(
    cancelled_before_ct_pool1,
    cancelled_before_ct_pool4,
    cancelled_before_mt_pool4,
    |config, pool| {
        let graph = star().graph(Exact::clone)?;
        let mut failures = Failures::default();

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
            &format!("E1 {config} submitted() after run"),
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
            &format!("E1 {config} submitted() after run_schedule"),
            &executor.submitted(),
            &0,
        );

        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let engine = Engine::new(Arc::clone(&executor));
        engine.cancellation_token().cancel();
        let handle = engine.spawn_run(Arc::clone(&graph), StaticScheduler);
        let spawned = timeout(LIMIT, handle)
            .await
            .context("E1: spawn_run has no end")??
            .map(|outcome| outcome.message_count());
        failures.same(
            &format!("E1 {config} spawn_run under a cancelled token"),
            &spawned,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!("E1 {config} submitted() after spawn_run"),
            &executor.submitted(),
            &0,
        );
        failures.finish()
    }
);

configurations!(
    cancel_on_mul_ct_pool1,
    cancel_on_mul_ct_pool4,
    cancel_on_mul_mt_pool4,
    |config, pool| {
        static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
        carrier_with_mul_hook!(CancelOnMul, {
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
            .context("E2: spawn_run has no end")??
            .map(|outcome| outcome.message_count());
        let mut failures = Failures::default();
        failures.same(
            &format!("E2 {config} run result with CancelOnMul on the star"),
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!("E2 {config} submitted()"),
            &executor.submitted(),
            &7,
        );
        failures.finish()
    }
);

/// The result of `run_schedule` of `graph` with the levels `levels`, on `executor` and under a new token: the message count of the outcome, or the error. It is `Err` of the test when the run has no end within `LIMIT`.
async fn scheduled(
    what: &str,
    executor: &Arc<Executor>,
    graph: &Arc<FactorGraph<Exact>>,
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
    failures.same("E3 submitted()", &executor.submitted(), &3);
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn message_left_out() -> anyhow::Result<()> {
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
    let result = scheduled("E4", &executor, &graph, levels).await?;
    let mut failures = Failures::default();
    failures.same(
        "E4 star with no f0→v0 in the schedule",
        &result,
        &Err(EngineError::MissingBeliefInput {
            variable: var(&graph, 0)?,
            missing: left_out,
        }),
    );
    failures.same("E4 submitted()", &executor.submitted(), &11);
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn schedule_of_another_graph() -> anyhow::Result<()> {
    let star_graph = star().graph(Exact::clone)?;
    let graph = chain().graph(Exact::clone)?;
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let result = scheduled("E5", &executor, &graph, star_levels(&star_graph)?).await?;
    let mut failures = Failures::default();
    failures.same(
        "E5 chain with the schedule of the star",
        &result,
        &Err(EngineError::UnknownMessage {
            message: vf(&star_graph, 3, 2)?,
        }),
    );
    failures.same("E5 submitted()", &executor.submitted(), &0);
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn message_outside_a_scope() -> anyhow::Result<()> {
    let graph = star().graph(Exact::clone)?;
    let mut failures = Failures::default();

    let executor = Arc::new(Executor::with_num_threads(4)?);
    let from_variable = vf(&graph, 0, 1)?;
    let result = scheduled(
        "v0→f1",
        &executor,
        &graph,
        vec![vec![vf(&graph, 0, 0)?, from_variable]],
    )
    .await?;
    failures.same(
        "star with the one level v0→f0, v0→f1, where the scope of factor 1 does not hold variable 0",
        &result,
        &Err(EngineError::UnknownMessage {
            message: from_variable,
        }),
    );
    failures.same(
        "submitted() after the level v0→f0, v0→f1",
        &executor.submitted(),
        &0,
    );

    let executor = Arc::new(Executor::with_num_threads(4)?);
    let from_factor = fv(&graph, 1, 0)?;
    let result = scheduled(
        "f1→v0",
        &executor,
        &graph,
        vec![vec![vf(&graph, 0, 0)?], vec![from_factor]],
    )
    .await?;
    failures.same(
        "star with the levels v0→f0 and f1→v0, where the scope of factor 1 does not hold variable 0",
        &result,
        &Err(EngineError::UnknownMessage {
            message: from_factor,
        }),
    );
    failures.same(
        "submitted() after the levels v0→f0 and f1→v0",
        &executor.submitted(),
        &1,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn message_in_two_levels() -> anyhow::Result<()> {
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
        "star with the levels 0, 1, 1, 2, 3: submitted()",
        &executor.submitted(),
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
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let engine = Engine::new(Arc::clone(&executor));
    let handle = engine.spawn_run(graph, StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .context("cardinalities [usize::MAX, 0]: spawn_run has no end")??
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "cardinalities [usize::MAX, 0] with one factor on [0, 1]: run result",
        &result,
        &Err(EngineError::Rule(RulesError::Allocation {
            cardinality: usize::MAX,
            source: reservation_failure()?,
        })),
    );
    failures.same(
        "cardinalities [usize::MAX, 0] with one factor on [0, 1]: submitted()",
        &executor.submitted(),
        &3,
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn rule_error_of_a_belief_job() -> anyhow::Result<()> {
    let graph = Arc::new(FactorGraph::<Exact>::new(vec![2, usize::MAX], vec![])?);
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let result = run_schedule(
        Arc::clone(&executor),
        graph,
        Schedule::from_levels(vec![]),
        CancellationToken::new(),
    );
    let result = timeout(LIMIT, result)
        .await
        .context("cardinalities [2, usize::MAX]: run_schedule has no end")?
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "cardinalities [2, usize::MAX] with no factor and a schedule of 0 levels: run result",
        &result,
        &Err(EngineError::Rule(RulesError::Allocation {
            cardinality: usize::MAX,
            source: reservation_failure()?,
        })),
    );
    failures.same(
        "cardinalities [2, usize::MAX] with no factor and a schedule of 0 levels: submitted()",
        &executor.submitted(),
        &2,
    );
    failures.finish()
}

/// Panics with the text `planted panic in mul`. Its return type is `()`, so the compiler does not mark the code after a call as unreachable.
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
    failures.same("E6 submitted()", &executor.submitted(), &7);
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
    failures.same("E7 submitted()", &executor.submitted(), &7);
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
        .context("E8: spawn_run has no end")??
        .map(|outcome| outcome.message_count());
    let mut failures = Failures::default();
    failures.same(
        "E8 run on the triangle K",
        &result,
        &Err(EngineError::Schedule(ScheduleError::NotATree)),
    );
    failures.same("E8 submitted()", &executor.submitted(), &1);
    failures.finish()
}
