//! The reads of the token before a level and before the beliefs, in each configuration: a `run_schedule` on the chain whose token a rule cancels returns `Cancelled`, where the read of the store that follows would return `MissingInput` or `MissingBeliefInput`. And a token cancelled while the first job of a run waits, on a current-thread runtime with a pool of 1 thread whose thread is held by another job at a gate: a `run` with `StaticScheduler` on the star, a `run_schedule` on the star with its four hand levels, and a `Session::update` on the star with the table of factor 0 changed each return `Cancelled`, make 2 calls of `submit`, and make no call of `zero` or of `one` of a carrier that counts them.

#[macro_use]
mod common;

use std::future::poll_fn;
use std::pin::pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::task::Poll;
use std::time::Instant;

use anyhow::Context;
use common::{Failures, Gate, LIMIT, chain, fac, fv, ints, star, star_levels, vf};
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{EngineError, Executor, Outcome, Session, StaticScheduler, run, run_schedule};
use tendrel_graph::Schedule;
use tokio::task::{spawn_blocking, yield_now};
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// Defines the carrier `$name` over `Exact`. Its `add` and its `mul` give the `Exact` result, and its `mul` with an operand 4 first cancels the token of `$token`. In the chain, 4 is an entry of the table of factor 0 only.
macro_rules! carrier_that_cancels_on_four {
    ($name:ident, $token:ident) => {
        #[derive(Debug, Clone, PartialEq)]
        struct $name(tendrel_core::Exact);

        impl tendrel_core::Semiring for $name {
            fn zero() -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::zero())
            }

            fn one() -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::one())
            }

            fn add(&self, other: &Self) -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::add(
                    &self.0, &other.0,
                ))
            }

            fn mul(&self, other: &Self) -> Self {
                let four = tendrel_core::Exact::from_integer(4.into());
                if self.0 == four || other.0 == four {
                    if let Some(token) = $token.get() {
                        token.cancel();
                    }
                }
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::mul(
                    &self.0, &other.0,
                ))
            }
        }
    };
}

// TK1: the levels `v0→f0`, `f0→v1`, `v1→f0` of the chain. The rule of `f0→v1` cancels the token, and the store holds no `f1→v1`, the input of `v1→f0`. The run reads the token before it reads the inputs of the level of `v1→f0`.
configurations!(
    cancel_comes_before_a_missing_input_ct_pool1,
    cancel_comes_before_a_missing_input_ct_pool4,
    cancel_comes_before_a_missing_input_mt_pool4,
    |config, pool| {
        static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
        carrier_that_cancels_on_four!(CancelOnFour, TOKEN);
        let graph = chain().graph(|entry| CancelOnFour(entry.clone()))?;
        let levels = vec![
            vec![vf(&graph, 0, 0)?],
            vec![fv(&graph, 0, 1)?],
            vec![vf(&graph, 1, 0)?],
        ];
        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let token = CancellationToken::new();
        anyhow::ensure!(
            TOKEN.set(token.clone()).is_ok(),
            "fixture: the token of the test was set before"
        );
        let run = run_schedule(
            Arc::clone(&executor),
            Arc::clone(&graph),
            Schedule::from_levels(levels),
            token.clone(),
        );
        let result = timeout(LIMIT, run)
            .await
            .with_context(|| format!("TK1 {config}: run_schedule has no end within {LIMIT:?}"))?
            .map(|outcome| outcome.message_count());
        let mut failures = Failures::default();
        failures.same(
            &format!("TK1 {config} the token is cancelled after the run"),
            &token.is_cancelled(),
            &true,
        );
        failures.same(
            &format!(
                "TK1 {config} run_schedule on the chain with the levels v0→f0, f0→v1, v1→f0, where the rule of f0→v1 cancels the token and the store holds no f1→v1"
            ),
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!(
                "TK1 {config} submitted(): 1 job of the index + 1 job of the levels and the beliefs"
            ),
            &executor.submitted(),
            &2,
        );
        failures.finish()
    }
);

// TK2: the levels `v0→f0`, `f0→v1` of the chain. The rule of `f0→v1`, in the last level, cancels the token, and the store holds no `f0→v0`, an input of the belief of variable 0. The run reads the token before it reads the inputs of the beliefs.
configurations!(
    cancel_comes_before_a_missing_belief_input_ct_pool1,
    cancel_comes_before_a_missing_belief_input_ct_pool4,
    cancel_comes_before_a_missing_belief_input_mt_pool4,
    |config, pool| {
        static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
        carrier_that_cancels_on_four!(CancelOnFour, TOKEN);
        let graph = chain().graph(|entry| CancelOnFour(entry.clone()))?;
        let levels = vec![vec![vf(&graph, 0, 0)?], vec![fv(&graph, 0, 1)?]];
        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let token = CancellationToken::new();
        anyhow::ensure!(
            TOKEN.set(token.clone()).is_ok(),
            "fixture: the token of the test was set before"
        );
        let run = run_schedule(
            Arc::clone(&executor),
            Arc::clone(&graph),
            Schedule::from_levels(levels),
            token.clone(),
        );
        let result = timeout(LIMIT, run)
            .await
            .with_context(|| format!("TK2 {config}: run_schedule has no end within {LIMIT:?}"))?
            .map(|outcome| outcome.message_count());
        let mut failures = Failures::default();
        failures.same(
            &format!("TK2 {config} the token is cancelled after the run"),
            &token.is_cancelled(),
            &true,
        );
        failures.same(
            &format!(
                "TK2 {config} run_schedule on the chain with the levels v0→f0, f0→v1, where the rule of f0→v1 cancels the token and the store holds no f0→v0"
            ),
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!(
                "TK2 {config} submitted(): 1 job of the index + 1 job of the levels and the beliefs"
            ),
            &executor.submitted(),
            &2,
        );
        failures.finish()
    }
);

/// What one case of TK3 gave: the message count of the outcome or the error, the growth of `submitted()` from the start of the run or of the update, and the growth of the count of the rule entries over it.
struct Held {
    result: Result<usize, EngineError>,
    jobs: usize,
    entries: usize,
}

impl Held {
    /// Adds the three rows of the case `case` to `failures`: the result `Cancelled`, 2 calls of `submit`, where `first_job` names the first one, and 0 rule entries.
    fn report(&self, failures: &mut Failures, case: &str, first_job: &str) {
        failures.same(
            &format!(
                "TK3 {case}: the result, with the token cancelled while the first job waits behind the job at the gate"
            ),
            &self.result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!(
                "TK3 {case}: submitted() from the start, {first_job} + 1 job of the levels and the beliefs"
            ),
            &self.jobs,
            &2,
        );
        failures.same(
            &format!("TK3 {case}: rule entries, the calls of zero() and one() of the carrier"),
            &self.entries,
            &0,
        );
    }
}

/// One case of TK3 on `executor`, whose pool has 1 thread. It submits a job that waits at a gate, and waits until one thread is inside the gate. It then reads `submitted()` and `entries()`, and polls `work` until `submitted()` grew, where `work` is pending and the growth is 1. It cancels `token`, opens the gate, and awaits `work` within `LIMIT`. The gate opens on each path. When `work` gave its end, the function is `Err` if the job at the gate has no end within `LIMIT`. `entries` reads the count of the rule entries, and `what` names the case in an error.
async fn cancelled_behind_a_held_job<F>(
    what: &str,
    executor: &Executor,
    token: &CancellationToken,
    entries: fn() -> usize,
    work: F,
) -> anyhow::Result<Held>
where
    F: Future<Output = Result<usize, EngineError>>,
{
    let gate = Arc::new(Gate::new());
    let passing = Arc::clone(&gate);
    let blocker = executor.submit(move || passing.pass());
    let held: anyhow::Result<Held> = async {
        let waiting = Arc::clone(&gate);
        let inside = timeout(
            LIMIT + LIMIT,
            spawn_blocking(move || waiting.highest_after_wait_for(1)),
        )
        .await
        .with_context(|| format!("{what}: the wait at the gate has no end"))?
        .with_context(|| format!("{what}: the task of the wait did not end with a value"))?
        .with_context(|| format!("{what}: no thread is at the gate"))?;
        anyhow::ensure!(
            inside == 1,
            "fixture {what}: observed {inside} thread(s) inside the gate, expected 1"
        );
        let (jobs, rules) = (executor.submitted(), entries());
        let mut work = pin!(work);
        let deadline = Instant::now() + LIMIT;
        loop {
            let polled = poll_fn(|context| Poll::Ready(work.as_mut().poll(context))).await;
            if let Poll::Ready(result) = polled {
                anyhow::bail!(
                    "{what}: observed the end {result:?} with a job at the gate, expected a pending future"
                );
            }
            if executor.submitted() > jobs {
                break;
            }
            anyhow::ensure!(
                Instant::now() < deadline,
                "{what}: observed no call of submit within {LIMIT:?}, expected 1"
            );
            yield_now().await;
        }
        let first = executor.submitted() - jobs;
        anyhow::ensure!(
            first == 1,
            "fixture {what}: observed {first} calls of submit with a job at the gate, expected 1"
        );
        token.cancel();
        gate.open();
        let result = timeout(LIMIT, work)
            .await
            .with_context(|| format!("{what}: no end within {LIMIT:?} after the gate opened"))?;
        Ok(Held {
            result,
            jobs: executor.submitted() - jobs,
            entries: entries() - rules,
        })
    }
    .await;
    gate.open();
    let ended = timeout(LIMIT, blocker).await;
    let held = held?;
    ended.with_context(|| {
        format!("{what}: the job at the gate has no end within {LIMIT:?} after the gate opened")
    })?;
    Ok(held)
}

/// TK3: on a current-thread runtime and a pool of 1 thread, a job waits at a gate, a run or an update starts and its first job waits behind that job, the token is cancelled, and the gate opens. The three cases are on the star, on a carrier over `Exact` whose `zero` and `one` each add 1 to a count: `run` with `StaticScheduler`, `run_schedule` with the four hand levels, and `update` of a session whose start ended under another token and whose factor 0 then got the table `[5, 6, 7, 8]`. The rows of each case: the result `Cancelled`; the growth 2 of `submitted()` from the start of the run or of the update; and the growth 0 of the count of the carrier over it.
#[tokio::test(flavor = "current_thread")]
async fn cancel_while_the_first_job_waits_ct_pool1() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);

    /// A carrier over `Exact` whose `zero` and `one` each add 1 to the count of the rule entries.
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

    /// The value `entry` on the carrier `Counted`.
    fn counted(entry: &Exact) -> Counted {
        Counted(entry.clone())
    }

    /// The count of the rule entries.
    fn entries() -> usize {
        ENTRIES.load(Ordering::SeqCst)
    }

    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let graph = star().graph(counted)?;

        let case = "run with StaticScheduler on the star";
        let executor = Arc::new(Executor::with_num_threads(1)?);
        let token = CancellationToken::new();
        let work = run(
            Arc::clone(&executor),
            Arc::clone(&graph),
            StaticScheduler,
            token.clone(),
        );
        let held = cancelled_behind_a_held_job(
            &format!("TK3 {case}"),
            &executor,
            &token,
            entries,
            async { work.await.map(|outcome| outcome.message_count()) },
        )
        .await?;
        held.report(&mut failures, case, "1 job of the schedule and the index");

        let case = "run_schedule on the star with its four hand levels";
        let executor = Arc::new(Executor::with_num_threads(1)?);
        let token = CancellationToken::new();
        let work = run_schedule(
            Arc::clone(&executor),
            Arc::clone(&graph),
            Schedule::from_levels(star_levels(&graph)?),
            token.clone(),
        );
        let held = cancelled_behind_a_held_job(
            &format!("TK3 {case}"),
            &executor,
            &token,
            entries,
            async { work.await.map(|outcome| outcome.message_count()) },
        )
        .await?;
        held.report(&mut failures, case, "1 job of the index");

        let case = "update of a session of the star with the table of factor 0 changed";
        let executor = Arc::new(Executor::with_num_threads(1)?);
        let started = Session::start(
            Arc::clone(&executor),
            (*graph).clone(),
            CancellationToken::new(),
        );
        let mut session = timeout(LIMIT, started)
            .await
            .with_context(|| format!("TK3 {case}: the start has no end within {LIMIT:?}"))?
            .with_context(|| format!("TK3 {case}: the start of the session"))?;
        session
            .set_table(
                fac(&graph, 0)?,
                ints(&[5, 6, 7, 8]).iter().map(counted).collect(),
            )
            .with_context(|| format!("TK3 {case}: set_table of factor 0"))?;
        let token = CancellationToken::new();
        let held = cancelled_behind_a_held_job(
            &format!("TK3 {case}"),
            &executor,
            &token,
            entries,
            async { session.update(&token).await.map(Outcome::message_count) },
        )
        .await?;
        held.report(&mut failures, case, "1 job of the schedule and the index");
        Ok(())
    }
    .await;
    failures.finish_after(early)
}
