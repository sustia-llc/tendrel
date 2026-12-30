//! The shutdown of a host while a step of the filter waits at a gate in a rule, with a free slot and with a full posterior stream; a cancel after a step ended with a posterior and after a step ended with an error, each with a slot freed before the task of the filter runs, and after a step ended while the posterior stream is full; a step that starts after the wait for the engine ended, with a count of the calls of the carrier of its rules; a panic in a rule of a step, seen through the handle of the task of the filter; and the shutdown of a runtime of two workers while the task of the filter waits at a gate between the read of an observation and the spawn of the run of its step, with the root token not cancelled and with the root token cancelled. Each wait is under `tokio::time::timeout`.

#[macro_use]
mod common;

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use anyhow::Context;
use common::{
    Failures, Flag, Gate, LIMIT, OpenOnDrop, emission, emission_g0, filter_model, payload_text,
    prior, transition,
};
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{EngineError, Executor};
use tendrel_host::{Filter, FilterEnd, FilterModel, Host, ShutdownReport, StepError};
use tendrel_rules::RulesError;
use tokio::runtime::Builder;
use tokio::task::{JoinError, spawn_blocking};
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
    let _open = OpenOnDrop(gate);
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 4);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PS1: the send of the observation has no end")?
        .context("PS1: the send of the observation")?;
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(move || gate.highest_after_wait_for(1)),
    )
    .await
    .context("PS1: the wait at the gate has no end")?
    .context("PS1: the wait at the gate did not end with a value")?
    .context("PS1: no job came to the gate")?;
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
    let early: anyhow::Result<()> = async {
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
            &joined_text(joined),
            &format!("Ok({:?})", FilterEnd::Cancelled { steps: 0 }),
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
        Ok(())
    }
    .await;
    failures.finish_after(early)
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

/// PS2: capacity 1. The posterior 0 fills the posterior stream and is not read; a job of the step at index 1 is held at a gate, `shutdown_within(SHORT)` runs under `timeout(LIMIT)`, then the gate opens. The task of the filter is joined before the posterior stream is read.
#[tokio::test(flavor = "current_thread")]
async fn held_step_with_a_full_output() -> anyhow::Result<()> {
    static ARMED: AtomicBool = AtomicBool::new(false);
    static GATE: Gate = Gate::new();
    prob_carrier_with_mul_hook!(GateOnMulWhenArmed, {
        if ARMED.load(Ordering::SeqCst) {
            GATE.pass();
        }
    });
    let _open = OpenOnDrop(&GATE);
    let model = filter_model(|x| GateOnMulWhenArmed(x.clone()), 2, &emission())?;
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 1);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PS2: the send of the observation 0 has no end")?
        .context("PS2: the send of the observation 0")?;
    timeout(LIMIT, async {
        while posteriors.is_empty() {
            tokio::time::sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .context("PS2: the posterior stream holds no item")?;
    ARMED.store(true, Ordering::SeqCst);
    timeout(LIMIT, observations.send(1))
        .await
        .context("PS2: the send of the observation 1 has no end")?
        .context("PS2: the send of the observation 1")?;
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(|| GATE.highest_after_wait_for(1)),
    )
    .await
    .context("PS2: the wait at the gate has no end")?
    .context("PS2: the wait at the gate did not end with a value")?
    .context("PS2: no job came to the gate")?;
    let mut failures = Failures::default();
    failures.record("PS2 jobs at the gate together", &at_gate);
    let report = timeout(LIMIT, host.shutdown_within(SHORT)).await;
    GATE.open();
    let Ok(report) = report else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS2: shutdown_within(SHORT) has no end within {LIMIT:?}"
        )));
    };
    failures.record("PS2 shutdown_within(SHORT) with a held step", &report);
    let early: anyhow::Result<()> = async {
        let joined = timeout(LIMIT, task)
            .await
            .context("PS2: the task of the filter has no end")?;
        failures.same(
            "PS2 end of the task of the filter",
            &joined_text(joined),
            &format!("Ok({:?})", FilterEnd::Cancelled { steps: 1 }),
        );
        let first = timeout(LIMIT, posteriors.recv())
            .await
            .context("PS2: the posterior receiver has no first item and no end")?;
        failures.same(
            "PS2 first item of the posterior receiver after the end of the task",
            &first.map(|item| item.map(|posterior| posterior.index)),
            &Some(Ok(0)),
        );
        let next = timeout(LIMIT, posteriors.recv())
            .await
            .context("PS2: the posterior receiver has no second item and no end")?;
        failures.same(
            "PS2 second item of the posterior receiver after the end of the task",
            &next.map(|item| item.map(|posterior| posterior.index)),
            &None,
        );
        let second = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT))
            .await
            .context("PS2: the second shutdown_within has no end")?;
        failures.same(
            "PS2 second shutdown_within(LIMIT)",
            &second,
            &ShutdownReport {
                drained: true,
                remaining: 0,
            },
        );
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

/// PS3: capacity 1 on the current-thread runtime. The posterior 0 fills the posterior stream and is not read. The run of the step at index 1 ends before the cancel: a rule of it set a flag, and then `Engine::running` is 0. With no await between them, the root token is cancelled and `try_recv` takes the posterior 0, so the slot is free when the task of the filter runs next.
#[tokio::test(flavor = "current_thread")]
async fn cancel_after_a_step_ended_with_a_freed_slot() -> anyhow::Result<()> {
    static ARMED: AtomicBool = AtomicBool::new(false);
    static STEP_ONE: Flag = Flag::new();
    prob_carrier_with_mul_hook!(FlagOnMulWhenArmed, {
        if ARMED.load(Ordering::SeqCst) {
            STEP_ONE.set();
        }
    });
    let model = filter_model(|x| FlagOnMulWhenArmed(x.clone()), 2, &emission())?;
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 1);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PS3: the send of the observation 0 has no end")?
        .context("PS3: the send of the observation 0")?;
    timeout(LIMIT, async {
        while posteriors.is_empty() {
            tokio::time::sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .context("PS3: the posterior stream holds no item")?;
    ARMED.store(true, Ordering::SeqCst);
    timeout(LIMIT, observations.send(1))
        .await
        .context("PS3: the send of the observation 1 has no end")?
        .context("PS3: the send of the observation 1")?;
    timeout(LIMIT, async {
        while !(STEP_ONE.is_set() && host.engine().running() == 0) {
            tokio::time::sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .context("PS3: the run of the step at index 1 has no end")?;
    host.cancellation_token().cancel();
    let taken = posteriors.try_recv();
    let mut failures = Failures::default();
    failures.same(
        "PS3 try_recv right after the cancel",
        &taken.map(|item| item.map(|posterior| posterior.index)),
        &Ok(Ok(0)),
    );
    let Ok(joined) = timeout(LIMIT, task).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS3: the task of the filter has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PS3 end of the task of the filter",
        &joined_text(joined),
        &format!("Ok({:?})", FilterEnd::Cancelled { steps: 2 }),
    );
    let Ok(first) = timeout(LIMIT, posteriors.recv()).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS3: the posterior receiver has no item and no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PS3 item of the posterior receiver after the end of the task",
        &first.map(|item| item.map(|posterior| posterior.index)),
        &Some(Ok(1)),
    );
    let Ok(next) = timeout(LIMIT, posteriors.recv()).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS3: the posterior receiver has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PS3 next item of the posterior receiver after the end of the task",
        &next.map(|item| item.map(|posterior| posterior.index)),
        &None,
    );
    let Ok(report) = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS3: shutdown_within(LIMIT) has no end within {:?}",
            LIMIT + LIMIT
        )));
    };
    failures.same(
        "PS3 shutdown_within(LIMIT)",
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.finish()
}

/// PS5: the PS3 pattern with no `try_recv`. The posterior 0 fills the posterior stream and is not read. The run of the step at index 1 ends before the cancel: a rule of it set a flag, and then `Engine::running` is 0. Then the root token is cancelled while the posterior stream is full.
#[tokio::test(flavor = "current_thread")]
async fn cancel_after_a_step_ended_with_a_full_output() -> anyhow::Result<()> {
    static ARMED: AtomicBool = AtomicBool::new(false);
    static STEP_ONE: Flag = Flag::new();
    prob_carrier_with_mul_hook!(FlagOnMulWhenArmed, {
        if ARMED.load(Ordering::SeqCst) {
            STEP_ONE.set();
        }
    });
    let model = filter_model(|x| FlagOnMulWhenArmed(x.clone()), 2, &emission())?;
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 1);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PS5: the send of the observation 0 has no end")?
        .context("PS5: the send of the observation 0")?;
    timeout(LIMIT, async {
        while posteriors.is_empty() {
            tokio::time::sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .context("PS5: the posterior stream holds no item")?;
    ARMED.store(true, Ordering::SeqCst);
    timeout(LIMIT, observations.send(1))
        .await
        .context("PS5: the send of the observation 1 has no end")?
        .context("PS5: the send of the observation 1")?;
    timeout(LIMIT, async {
        while !(STEP_ONE.is_set() && host.engine().running() == 0) {
            tokio::time::sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .context("PS5: the run of the step at index 1 has no end")?;
    host.cancellation_token().cancel();
    let mut failures = Failures::default();
    let Ok(joined) = timeout(LIMIT, task).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS5: the task of the filter has no end within {LIMIT:?}"
        )));
    };
    let observed = match joined {
        Ok(end) => format!("Ok({end:?})"),
        Err(error) if error.is_panic() => {
            format!("panic: {}", payload_text(&*error.into_panic()))
        }
        Err(error) => format!("Err({error})"),
    };
    failures.same(
        "PS5 end of the task of the filter",
        &observed,
        &format!("Ok({:?})", FilterEnd::Cancelled { steps: 1 }),
    );
    let Ok(first) = timeout(LIMIT, posteriors.recv()).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS5: the posterior receiver has no item and no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PS5 item of the posterior receiver after the end of the task",
        &first.map(|item| item.map(|posterior| posterior.index)),
        &Some(Ok(0)),
    );
    let Ok(next) = timeout(LIMIT, posteriors.recv()).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS5: the posterior receiver has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PS5 next item of the posterior receiver after the end of the task",
        &next.map(|item| item.map(|posterior| posterior.index)),
        &None,
    );
    let Ok(report) = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS5: shutdown_within(LIMIT) has no end within {:?}",
            LIMIT + LIMIT
        )));
    };
    failures.same(
        "PS5 shutdown_within(LIMIT)",
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.finish()
}

/// PS4: the PS3 pattern with the emission g0, where the observation 2 has mass 0. The posterior 0 fills the posterior stream and is not read. The run of the step at index 1, on the observation 2, ends with an error before the cancel: an operation of the carrier in a rule of it set a flag, and then `Engine::running` is 0. With no await between them, the root token is cancelled and `try_recv` takes the posterior 0.
#[tokio::test(flavor = "current_thread")]
async fn cancel_after_a_step_failed_with_a_freed_slot() -> anyhow::Result<()> {
    static ARMED: AtomicBool = AtomicBool::new(false);
    static STEP_ONE: Flag = Flag::new();

    /// Sets `STEP_ONE` when `ARMED` is set.
    fn mark() {
        if ARMED.load(Ordering::SeqCst) {
            STEP_ONE.set();
        }
    }

    /// A carrier over `Exact` whose each operation runs `mark` first.
    #[derive(Debug, Clone, PartialEq)]
    struct Marked(Exact);

    impl Semiring for Marked {
        fn zero() -> Self {
            mark();
            Self(<Exact as Semiring>::zero())
        }

        fn one() -> Self {
            mark();
            Self(<Exact as Semiring>::one())
        }

        fn add(&self, other: &Self) -> Self {
            mark();
            Self(<Exact as Semiring>::add(&self.0, &other.0))
        }

        fn mul(&self, other: &Self) -> Self {
            mark();
            Self(<Exact as Semiring>::mul(&self.0, &other.0))
        }
    }

    impl ProbCarrier for Marked {
        fn div_checked(&self, other: &Self) -> Option<Self> {
            mark();
            <Exact as ProbCarrier>::div_checked(&self.0, &other.0).map(Self)
        }
    }

    let model = filter_model(|x| Marked(x.clone()), 3, &emission_g0())?;
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(model, 1);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PS4: the send of the observation 0 has no end")?
        .context("PS4: the send of the observation 0")?;
    timeout(LIMIT, async {
        while posteriors.is_empty() {
            tokio::time::sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .context("PS4: the posterior stream holds no item")?;
    ARMED.store(true, Ordering::SeqCst);
    timeout(LIMIT, observations.send(2))
        .await
        .context("PS4: the send of the observation 2 has no end")?
        .context("PS4: the send of the observation 2")?;
    timeout(LIMIT, async {
        while !(STEP_ONE.is_set() && host.engine().running() == 0) {
            tokio::time::sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .context("PS4: the run of the step at index 1 has no end")?;
    host.cancellation_token().cancel();
    let taken = posteriors.try_recv();
    let mut failures = Failures::default();
    failures.same(
        "PS4 try_recv right after the cancel",
        &taken.map(|item| item.map(|posterior| posterior.index)),
        &Ok(Ok(0)),
    );
    let Ok(joined) = timeout(LIMIT, task).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS4: the task of the filter has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PS4 end of the task of the filter",
        &joined_text(joined),
        &format!("Ok({:?})", FilterEnd::Cancelled { steps: 1 }),
    );
    let Ok(first) = timeout(LIMIT, posteriors.recv()).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS4: the posterior receiver has no item and no end within {LIMIT:?}"
        )));
    };
    failures.record(
        "PS4 item of the posterior receiver after the end of the task",
        &first
            .as_ref()
            .map(|item| item.as_ref().map(|posterior| posterior.index)),
    );
    failures.same(
        "PS4 item is Some(Err(Run { index: 1, Rule { ZeroSum } }))",
        &matches!(
            first,
            Some(Err(StepError::Run {
                index: 1,
                source: EngineError::Rule {
                    source: RulesError::ZeroSum,
                    ..
                },
            }))
        ),
        &true,
    );
    let Ok(next) = timeout(LIMIT, posteriors.recv()).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS4: the posterior receiver has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PS4 next item of the posterior receiver after the end of the task",
        &next.map(|item| item.map(|posterior| posterior.index)),
        &None,
    );
    let Ok(report) = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS4: shutdown_within(LIMIT) has no end within {:?}",
            LIMIT + LIMIT
        )));
    };
    failures.same(
        "PS4 shutdown_within(LIMIT)",
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.finish()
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
    let early: anyhow::Result<()> = async {
        timeout(LIMIT, observations.send(0))
            .await
            .context("item 4: the send of the observation has no end")?
            .context("item 4: the send of the observation")?;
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
            &joined_text(joined),
            &format!("Ok({:?})", FilterEnd::StepFailed { steps: 0 }),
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
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

/// The text of the result of a join of the task of the filter: `Ok(<end>)`, `panic: <payload>` for a panic, and `Err(<error>)` in other cases.
fn joined_text(joined: Result<FilterEnd, JoinError>) -> String {
    match joined {
        Ok(end) => format!("Ok({end:?})"),
        Err(error) if error.is_panic() => {
            format!("panic: {}", payload_text(&*error.into_panic()))
        }
        Err(error) => format!("Err({error})"),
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
        .context("PH1: the send of the observation has no end")?
        .context("PH1: the send of the observation")?;
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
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
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

/// A carrier over `Exact`. A clone of a value that holds a gate passes the gate first, and the clone and the result of each operation hold no gate.
struct GateOnClone {
    value: Exact,
    gate: Option<&'static Gate>,
}

impl GateOnClone {
    /// The value `value` with no gate.
    fn free(value: Exact) -> Self {
        Self { value, gate: None }
    }
}

impl Clone for GateOnClone {
    fn clone(&self) -> Self {
        if let Some(gate) = self.gate {
            gate.pass();
        }
        Self::free(self.value.clone())
    }
}

impl PartialEq for GateOnClone {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl fmt::Debug for GateOnClone {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GateOnClone")
            .field("value", &self.value)
            .field("gate", &self.gate.is_some())
            .finish()
    }
}

impl Semiring for GateOnClone {
    fn zero() -> Self {
        Self::free(<Exact as Semiring>::zero())
    }

    fn one() -> Self {
        Self::free(<Exact as Semiring>::one())
    }

    fn add(&self, other: &Self) -> Self {
        Self::free(<Exact as Semiring>::add(&self.value, &other.value))
    }

    fn mul(&self, other: &Self) -> Self {
        Self::free(<Exact as Semiring>::mul(&self.value, &other.value))
    }
}

impl ProbCarrier for GateOnClone {
    fn div_checked(&self, other: &Self) -> Option<Self> {
        <Exact as ProbCarrier>::div_checked(&self.value, &other.value).map(Self::free)
    }
}

/// RC: one observation on a runtime of two workers, where each entry of the emission holds `gate` and no other entry holds a gate. The task of the filter waits at the gate in the graph of the step, after it read the observation and before it spawns the run. Then the root token is cancelled when `cancel` is `true`, the runtime is shut down in the background, the handle of a second task of the runtime ends as cancelled, and the gate opens. Each later wait runs on a second runtime. In each observed value, `None` at the outer level is a wait that has no end within its limit.
fn step_on_a_closed_runtime(
    config: &str,
    gate: &'static Gate,
    cancel: bool,
    expected_item: Option<Result<usize, StepError>>,
    expected_end: FilterEnd,
) -> anyhow::Result<()> {
    let lifted = |values: &[Exact], gate: Option<&'static Gate>| {
        values
            .iter()
            .map(|value| GateOnClone {
                value: value.clone(),
                gate,
            })
            .collect::<Vec<_>>()
    };
    let model = Arc::new(FilterModel::new(
        3,
        2,
        lifted(&prior(), None),
        lifted(&transition(), None),
        lifted(&emission(), Some(gate)),
    )?);
    let waits = Builder::new_current_thread().enable_time().build()?;
    let runtime = Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()?;
    let open = OpenOnDrop(gate);
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = {
        let _context = runtime.enter();
        host.spawn_filter(model, 4)
    };
    let second = runtime.spawn(std::future::pending::<()>());
    observations
        .try_send(0)
        .with_context(|| format!("{config}: the send of the observation"))?;
    let at_gate = waits
        .block_on(async {
            timeout(
                LIMIT + LIMIT,
                spawn_blocking(move || gate.highest_after_wait_for(1)),
            )
            .await
        })
        .with_context(|| format!("{config}: the wait at the gate has no end"))?
        .with_context(|| format!("{config}: the wait at the gate did not end with a value"))?
        .with_context(|| format!("{config}: no task of the filter came to the gate"))?;
    if cancel {
        host.cancellation_token().cancel();
    }
    runtime.shutdown_background();
    let second = waits.block_on(async { timeout(LIMIT, second).await });
    drop(open);
    let item = waits.block_on(async { timeout(LIMIT, posteriors.recv()).await });
    let joined = waits.block_on(async { timeout(LIMIT, task).await });
    let report =
        waits.block_on(async { timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await });
    let mut failures = Failures::default();
    failures.record(
        &format!("{config} tasks of the filter at the gate together"),
        &at_gate,
    );
    failures.same(
        &format!(
            "{config} is_cancelled() of the error of the handle of the second task after the shutdown of the runtime"
        ),
        &second
            .ok()
            .map(|joined| joined.map_err(|error| error.is_cancelled())),
        &Some(Err(true)),
    );
    failures.same(
        &format!("{config} posterior receiver after the gate opened"),
        &item
            .ok()
            .map(|item| item.map(|item| item.map(|posterior| posterior.index))),
        &Some(expected_item),
    );
    failures.same(
        &format!("{config} end of the task of the filter"),
        &joined.ok().map(joined_text),
        &Some(format!("Ok({expected_end:?})")),
    );
    failures.same(
        &format!("{config} shutdown_within(LIMIT) after the task of the filter ended"),
        &report.ok(),
        &Some(ShutdownReport {
            drained: true,
            remaining: 0,
        }),
    );
    failures.finish()
}

/// RC1: the root token is not cancelled. The handle of the run ends as cancelled, the item of the step is `Err(Run)` with the source `Cancelled`, and the task of the filter sends it and ends with `StepFailed`.
#[test]
fn step_on_a_closed_runtime_sends_run_cancelled() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    step_on_a_closed_runtime(
        "RC1",
        &GATE,
        false,
        Some(Err(StepError::Run {
            index: 0,
            source: EngineError::Cancelled,
        })),
        FilterEnd::StepFailed { steps: 0 },
    )
}

/// RC2: the root token is cancelled before the gate opens. The task of the filter sends no item for the step and ends with `Cancelled`.
#[test]
fn step_on_a_closed_runtime_after_the_cancel_sends_no_item() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    step_on_a_closed_runtime("RC2", &GATE, true, None, FilterEnd::Cancelled { steps: 0 })
}
