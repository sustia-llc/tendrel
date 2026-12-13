//! The shutdown of a host while a step of the filter waits at a gate in a rule; a step that starts after the wait for the engine ended, with a count of the calls of the carrier of its rules; and a panic in a rule of a step, seen through the handle of the task of the filter. Each wait is under `tokio::time::timeout`.

#[macro_use]
mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use anyhow::Context;
use common::{Failures, Flag, Gate, LIMIT, emission, filter_model};
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{EngineError, Executor};
use tendrel_host::{Filter, FilterEnd, Host, ShutdownReport, StepError};
use tokio::task::spawn_blocking;
use tokio::time::timeout;

/// The bound of a wait that a held job makes elapse.
const SHORT: Duration = Duration::from_millis(50);

/// PS1: one observation, a job of its step held at `gate`, `shutdown_within(SHORT)` under `timeout(LIMIT)`, then the gate opens.
async fn held_step<P: ProbCarrier + 'static>(
    config: &str,
    model: Arc<tendrel_host::FilterModel<P>>,
    gate: &'static Gate,
    end: &'static Flag,
) -> anyhow::Result<()> {
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 4);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PS1: the send of the observation has no end")??;
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(move || gate.highest_after_wait_for(1)),
    )
    .await
    .context("PS1: the wait at the gate has no end")???;
    let mut failures = Failures::default();
    failures.record(&format!("PS1 {config} jobs at the gate together"), &at_gate);
    let report = timeout(LIMIT, host.shutdown_within(SHORT)).await;
    let running = host.engine().running();
    gate.open();
    let Ok(report) = report else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS1 {config}: shutdown_within(SHORT) has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        &format!("PS1 {config} shutdown_within(SHORT) with a held step"),
        &report,
        &ShutdownReport {
            drained: false,
            remaining: 2,
        },
    );
    failures.record(
        &format!("PS1 {config} engine running() at the end of the bounded wait"),
        &running,
    );
    failures.same(
        &format!("PS1 {config} end flag of the held job within LIMIT after the gate opened"),
        &end.wait_within(LIMIT),
        &true,
    );
    let next = timeout(LIMIT, posteriors.recv())
        .await
        .context("PS1: the posterior receiver has no item and no end")?;
    failures.same(
        &format!("PS1 {config} posterior receiver after the gate opened"),
        &next.map(|item| item.map(|posterior| posterior.index)),
        &None,
    );
    let joined = timeout(LIMIT, task)
        .await
        .context("PS1: the task of the filter has no end")?;
    failures.same(
        &format!("PS1 {config} end of the task of the filter"),
        &joined.ok(),
        &Some(FilterEnd::Cancelled { steps: 0 }),
    );
    let second = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT))
        .await
        .context("PS1: the second shutdown_within has no end")?;
    failures.same(
        &format!("PS1 {config} second shutdown_within(LIMIT)"),
        &second,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn held_step_ct() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static END: Flag = Flag::new();
    prob_carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        END.set();
    });
    let model = filter_model(|x| GateOnMul(x.clone()), 2, &emission())?;
    held_step("ct", model, &GATE, &END).await
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn held_step_mt2() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static END: Flag = Flag::new();
    prob_carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        END.set();
    });
    let model = filter_model(|x| GateOnMul(x.clone()), 2, &emission())?;
    held_step("mt2", model, &GATE, &END).await
}

/// Issue #59 item 4: `Engine::shutdown` of the engine of the host ends first, with the root token not cancelled. Then one observation: the step starts after the wait for the engine ended. A carrier counts each call of its `zero`, `one`, `add`, `mul` and `div_checked`, so a rule of the step that runs moves the count.
#[tokio::test(flavor = "current_thread")]
async fn step_after_engine_wait() -> anyhow::Result<()> {
    static CALLS: AtomicUsize = AtomicUsize::new(0);

    /// Counts one call of the carrier.
    fn call() {
        CALLS.fetch_add(1, Ordering::SeqCst);
    }

    /// A carrier over `Exact` whose each operation counts one call.
    #[derive(Debug, Clone, PartialEq)]
    struct Counted(Exact);

    impl Semiring for Counted {
        fn zero() -> Self {
            call();
            Self(<Exact as Semiring>::zero())
        }

        fn one() -> Self {
            call();
            Self(<Exact as Semiring>::one())
        }

        fn add(&self, other: &Self) -> Self {
            call();
            Self(<Exact as Semiring>::add(&self.0, &other.0))
        }

        fn mul(&self, other: &Self) -> Self {
            call();
            Self(<Exact as Semiring>::mul(&self.0, &other.0))
        }
    }

    impl ProbCarrier for Counted {
        fn div_checked(&self, other: &Self) -> Option<Self> {
            call();
            <Exact as ProbCarrier>::div_checked(&self.0, &other.0).map(Self)
        }
    }

    let executor = Arc::new(Executor::with_num_threads(1)?);
    let host = Host::new(Arc::clone(&executor));
    let model = filter_model(|x| Counted(x.clone()), 2, &emission())?;
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 4);
    timeout(LIMIT, host.engine().shutdown())
        .await
        .context("item 4: Engine::shutdown has no end")?;
    let mut failures = Failures::default();
    failures.same(
        "item 4 engine running() after Engine::shutdown",
        &host.engine().running(),
        &0,
    );
    failures.same(
        "item 4 root token cancelled after Engine::shutdown",
        &host.cancellation_token().is_cancelled(),
        &false,
    );
    let calls_before = CALLS.load(Ordering::SeqCst);
    failures.record("item 4 carrier calls before the observation", &calls_before);
    timeout(LIMIT, observations.send(0))
        .await
        .context("item 4: the send of the observation has no end")??;
    let item = timeout(LIMIT, posteriors.recv())
        .await
        .context("item 4: the posterior receiver has no item and no end")?;
    failures.same(
        "item 4 item of a step that started after the engine wait ended",
        &item,
        &Some(Err(StepError::Run {
            index: 0,
            source: EngineError::Cancelled,
        })),
    );
    let joined = timeout(LIMIT, task)
        .await
        .context("item 4: the task of the filter has no end")?;
    failures.same(
        "item 4 end of the task of the filter",
        &joined.ok(),
        &Some(FilterEnd::StepFailed { steps: 0 }),
    );
    failures.same(
        "item 4 engine running() after the task ended",
        &host.engine().running(),
        &0,
    );
    let report = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT))
        .await
        .context("item 4: shutdown_within has no end")?;
    failures.same(
        "item 4 shutdown_within(LIMIT)",
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.record("item 4 submitted() of the executor", &executor.submitted());
    failures.same(
        "item 4 carrier calls of the rules of the step",
        &(CALLS.load(Ordering::SeqCst) - calls_before),
        &0,
    );
    failures.finish()
}

/// The text of the payload of a panic: a `&str` or a `String`, and a fixed note in other cases.
fn payload_text(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_owned()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "a payload that is not a text".to_owned()
    }
}

/// PH1: a rule of the first step panics. The handle of the task of the filter holds the panic, and the posterior receiver gets its end.
#[tokio::test(flavor = "current_thread")]
async fn panic_in_a_step() -> anyhow::Result<()> {
    prob_carrier_with_mul_hook!(PanicOnMul, {
        if std::hint::black_box(true) {
            panic!("PH1 panic in a rule");
        }
    });
    let model = filter_model(|x| PanicOnMul(x.clone()), 2, &emission())?;
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 4);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PH1: the send of the observation has no end")??;
    let mut failures = Failures::default();
    let next = timeout(LIMIT, posteriors.recv())
        .await
        .context("PH1: the posterior receiver has no item and no end")?;
    failures.same(
        "PH1 posterior receiver after the panic",
        &next.map(|item| item.map(|posterior| posterior.index)),
        &None,
    );
    let joined = timeout(LIMIT, task)
        .await
        .context("PH1: the task of the filter has no end")?;
    let observed = match joined {
        Ok(end) => format!("Ok({end:?})"),
        Err(error) if error.is_panic() => {
            format!("panic: {}", payload_text(&*error.into_panic()))
        }
        Err(error) => format!("Err({error})"),
    };
    failures.same(
        "PH1 handle of the task of the filter",
        &observed,
        &"panic: PH1 panic in a rule".to_owned(),
    );
    let report = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT))
        .await
        .context("PH1: shutdown_within has no end")?;
    failures.same(
        "PH1 shutdown_within(LIMIT) after the panic",
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.finish()
}
