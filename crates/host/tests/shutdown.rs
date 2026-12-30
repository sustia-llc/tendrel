//! The shutdown of a host while a job of a run of the star waits at a gate: the bounded wait with real time on pools of 1 and 4 threads, the count `remaining` of the report, the bound under paused time, the rule entries, the factors that the `mul` calls named and the count of `submit` calls after the cancel, and a drop of each `Arc<Executor>` while the job is held. Each wait is under `tokio::time::timeout`, and a test under paused time resumes the clock before it awaits the run after the gate opened.

#[macro_use]
mod common;

use std::collections::BTreeSet;
use std::fmt::Debug;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, LazyLock, Mutex, mpsc};
use std::thread;
use std::time::Duration;

use anyhow::Context;
use common::{Failures, Flag, Gate, LIMIT, OpenOnDrop, payload_text, star};
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{EngineError, Executor, StaticScheduler};
use tendrel_graph::{FactorGraph, MessageId};
use tendrel_host::Host;
use tokio::task::{JoinError, spawn_blocking};
use tokio::time::timeout;

/// The bound of a wait that a held job makes elapse.
const SHORT: Duration = Duration::from_millis(50);

/// A run of `graph` on a host on a pool of `pool` threads: it waits until a job is at `gate`, calls `shutdown_within(SHORT)`, opens the gate and joins the run. `end` is set by a job after `gate.pass` returns.
async fn bounded_wait<C>(
    config: &str,
    pool: usize,
    graph: Arc<FactorGraph<C>>,
    gate: &'static Gate,
    end: &'static Flag,
) -> anyhow::Result<()>
where
    C: Semiring + 'static,
{
    let _open = OpenOnDrop(gate);
    let executor = Arc::new(Executor::with_num_threads(pool)?);
    let host = Host::new(Arc::clone(&executor));
    let handle = host.engine().spawn_run(graph, StaticScheduler);
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(move || gate.highest_after_wait_for(1)),
    )
    .await
    .with_context(|| format!("bounded wait {config}: the wait at the gate has no end"))?
    .with_context(|| {
        format!("bounded wait {config}: the wait at the gate did not end with a value")
    })?
    .with_context(|| format!("bounded wait {config}: no job came to the gate"))?;
    let mut failures = Failures::default();
    failures.record(&format!("{config} jobs at the gate together"), &at_gate);
    let report = timeout(LIMIT, host.shutdown_within(SHORT)).await;
    let Ok(report) = report else {
        gate.open();
        return failures.finish_after(Err(anyhow::anyhow!(
            "{config}: shutdown_within(SHORT) has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        &format!("PS2 {config} shutdown_within(SHORT).drained"),
        &report.drained,
        &false,
    );
    failures.same(
        &format!("H4 {config} shutdown_within(SHORT).remaining with one held run"),
        &report.remaining,
        &1,
    );
    failures.same(
        &format!("PJ1 {config} end flag of the held job at the end of the bounded wait"),
        &end.is_set(),
        &false,
    );
    failures.same(
        &format!("{config} token of the engine is cancelled after the bounded wait"),
        &host.engine().cancellation_token().is_cancelled(),
        &true,
    );
    gate.open();
    let joined = timeout(LIMIT, handle)
        .await
        .context("PJ2: the run has no end after the gate opened")
        .and_then(|joined| joined.context("PJ2: the task of the run did not end with a value"));
    let result = match joined {
        Ok(result) => result.map(|outcome| outcome.message_count()),
        Err(error) => return failures.finish_after(Err(error)),
    };
    failures.same(
        &format!("PJ2 {config} run result after the gate opened"),
        &result,
        &Err(EngineError::Cancelled),
    );
    failures.same(
        &format!("{config} end flag of the held job after the gate opened"),
        &end.wait_within(LIMIT),
        &true,
    );
    let Ok(second) = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "{config}: the second shutdown_within(LIMIT) has no end within {:?}",
            LIMIT + LIMIT
        )));
    };
    failures.same(
        &format!("{config} second shutdown_within(LIMIT) after the gate opened"),
        &second,
        &tendrel_host::ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.record(&format!("{config} submitted()"), &executor.submitted());
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn bounded_wait_with_a_held_job_ct_pool1() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static END: Flag = Flag::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        END.set();
    });
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    bounded_wait("ct_pool1", 1, graph, &GATE, &END).await
}

#[tokio::test(flavor = "current_thread")]
async fn bounded_wait_with_a_held_job_ct_pool4() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static END: Flag = Flag::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        END.set();
    });
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    bounded_wait("ct_pool4", 4, graph, &GATE, &END).await
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn bounded_wait_with_a_held_job_mt_pool4() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static END: Flag = Flag::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        END.set();
    });
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    bounded_wait("mt_pool4", 4, graph, &GATE, &END).await
}

#[tokio::test(flavor = "current_thread", start_paused = true)]
async fn paused_bound() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static END: Flag = Flag::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        END.set();
    });
    let _open = OpenOnDrop(&GATE);
    let bound = Duration::from_secs(30);
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let handle = host.engine().spawn_run(graph, StaticScheduler);
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(|| GATE.highest_after_wait_for(1)),
    )
    .await
    .context("PS3: the wait at the gate has no end")?
    .context("PS3: the wait at the gate did not end with a value")?
    .context("PS3: no job came to the gate")?;
    let mut failures = Failures::default();
    failures.record("PS3 jobs at the gate together", &at_gate);
    let before = tokio::time::Instant::now();
    let report = timeout(bound + LIMIT, host.shutdown_within(bound)).await;
    let elapsed = before.elapsed();
    let Ok(report) = report else {
        GATE.open();
        return failures.finish_after(Err(anyhow::anyhow!(
            "PS3: shutdown_within(bound) has no end within {:?}",
            bound + LIMIT
        )));
    };
    failures.same(
        "PS3 virtual time across shutdown_within(bound)",
        &elapsed,
        &bound,
    );
    failures.same(
        "PS3 shutdown_within(bound).drained",
        &report.drained,
        &false,
    );
    failures.same(
        "PS3 end flag of the held job at the end of the bounded wait",
        &END.is_set(),
        &false,
    );
    GATE.open();
    let ended = timeout(LIMIT + LIMIT, spawn_blocking(|| END.wait_within(LIMIT)))
        .await
        .context("PS3: the wait for the end flag has no end")
        .and_then(|joined| {
            joined.context("PS3: the wait for the end flag did not end with a value")
        });
    let ended = match ended {
        Ok(ended) => ended,
        Err(error) => return failures.finish_after(Err(error)),
    };
    failures.same("PS3 end flag after the gate opened", &ended, &true);
    tokio::time::resume();
    let joined = timeout(LIMIT, handle)
        .await
        .context("PS3: the run has no end after the gate opened")
        .and_then(|joined| joined.context("PS3: the task of the run did not end with a value"));
    let result = match joined {
        Ok(result) => result.map(|outcome| outcome.message_count()),
        Err(error) => return failures.finish_after(Err(error)),
    };
    failures.same(
        "PS3 run result after the gate opened",
        &result,
        &Err(EngineError::Cancelled),
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread", start_paused = true)]
async fn remaining_counts_a_held_run() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
    });
    let _open = OpenOnDrop(&GATE);
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let handle = host.engine().spawn_run(graph, StaticScheduler);
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(|| GATE.highest_after_wait_for(1)),
    )
    .await
    .context("H4: the wait at the gate has no end")?
    .context("H4: the wait at the gate did not end with a value")?
    .context("H4: no job came to the gate")?;
    let mut failures = Failures::default();
    failures.record("H4 jobs at the gate together", &at_gate);
    let report = timeout(SHORT + LIMIT, host.shutdown_within(SHORT)).await;
    let Ok(report) = report else {
        GATE.open();
        return failures.finish_after(Err(anyhow::anyhow!(
            "H4: shutdown_within(SHORT) has no end within {:?}",
            SHORT + LIMIT
        )));
    };
    failures.same(
        "H4 shutdown_within(SHORT) with one held run and no task of the host",
        &report,
        &tendrel_host::ShutdownReport {
            drained: false,
            remaining: 1,
        },
    );
    GATE.open();
    tokio::time::resume();
    let joined = timeout(LIMIT, handle)
        .await
        .context("H4: the run has no end after the gate opened")
        .and_then(|joined| joined.context("H4: the task of the run did not end with a value"));
    let result = match joined {
        Ok(result) => result.map(|outcome| outcome.message_count()),
        Err(error) => return failures.finish_after(Err(error)),
    };
    failures.same(
        "H4 run result after the gate opened",
        &result,
        &Err(EngineError::Cancelled),
    );
    let Ok(second) = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "H4: the second shutdown_within(LIMIT) has no end within {:?}",
            LIMIT + LIMIT
        )));
    };
    failures.same(
        "H4 second shutdown_within(LIMIT) after the run ended",
        &second,
        &tendrel_host::ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn job_after_cancel_calls_no_rule() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);
    static ARMED: AtomicBool = AtomicBool::new(false);
    static ENTRIES_AFTER: AtomicUsize = AtomicUsize::new(0);
    /// The positions of the factors that the `mul` calls of `Counted` named.
    static NAMED: Mutex<BTreeSet<usize>> = Mutex::new(BTreeSet::new());
    /// For each factor of the star, in the order of the positions, the entries of its table that are not 1 and that the table of no other factor holds.
    static MARKERS: LazyLock<Vec<Vec<Exact>>> = LazyLock::new(|| {
        let one = <Exact as Semiring>::one();
        let tables: Vec<Vec<Exact>> = star().factors.into_iter().map(|(_, table)| table).collect();
        tables
            .iter()
            .enumerate()
            .map(|(factor, table)| {
                table
                    .iter()
                    .filter(|&entry| {
                        *entry != one
                            && tables
                                .iter()
                                .enumerate()
                                .all(|(other, table)| other == factor || !table.contains(entry))
                    })
                    .cloned()
                    .collect()
            })
            .collect()
    });

    /// Counts one rule entry, which is one call of `zero` or of `one`, and one entry after the cancel when the count is armed.
    fn entry() {
        ENTRIES.fetch_add(1, Ordering::SeqCst);
        if ARMED.load(Ordering::SeqCst) {
            ENTRIES_AFTER.fetch_add(1, Ordering::SeqCst);
        }
    }

    /// A copy of the set of `NAMED`. It is `Err` when the lock of the set is poisoned.
    fn named_factors() -> anyhow::Result<BTreeSet<usize>> {
        NAMED.lock().map(|named| named.clone()).map_err(|_| {
            anyhow::anyhow!("PJ3: the lock of the set of the named factors is poisoned")
        })
    }

    /// A carrier over `Exact` whose `zero` and `one` count a rule entry. Its `mul` names each factor whose list of `MARKERS` holds an operand: with one factor or more named, it adds their positions to `NAMED` and then passes the gate, and with no factor named it does neither.
    #[derive(Debug, Clone, PartialEq)]
    struct Counted(Exact);

    impl Semiring for Counted {
        fn zero() -> Self {
            entry();
            Self(<Exact as Semiring>::zero())
        }

        fn one() -> Self {
            entry();
            Self(<Exact as Semiring>::one())
        }

        fn add(&self, other: &Self) -> Self {
            Self(<Exact as Semiring>::add(&self.0, &other.0))
        }

        fn mul(&self, other: &Self) -> Self {
            let named: Vec<usize> = MARKERS
                .iter()
                .enumerate()
                .filter(|(_, entries)| entries.contains(&self.0) || entries.contains(&other.0))
                .map(|(factor, _)| factor)
                .collect();
            if !named.is_empty() {
                NAMED
                    .lock()
                    .expect("invariant: no thread panics while it holds the lock of the set")
                    .extend(named);
                GATE.pass();
            }
            Self(<Exact as Semiring>::mul(&self.0, &other.0))
        }
    }

    for (factor, entries) in MARKERS.iter().enumerate() {
        anyhow::ensure!(
            !entries.is_empty(),
            "fixture: each entry of the table of factor {factor} of the star is 1 or an entry of the table of another factor"
        );
    }
    let _open = OpenOnDrop(&GATE);
    let graph = star().graph(|entry| Counted(entry.clone()))?;
    let schedule = tendrel_graph::levels(&graph)?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let host = Host::new(Arc::clone(&executor));
    let handle = host.engine().spawn_run(graph, StaticScheduler);
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(|| GATE.highest_after_wait_for(1)),
    )
    .await
    .context("PJ3: the wait at the gate has no end")?
    .context("PJ3: the wait at the gate did not end with a value")?
    .context("PJ3: no job came to the gate")?;
    let mut failures = Failures::default();
    failures.record("PJ3 jobs at the gate together", &at_gate);
    let report = timeout(LIMIT, host.shutdown_within(SHORT)).await;
    ARMED.store(true, Ordering::SeqCst);
    let Ok(report) = report else {
        GATE.open();
        return failures.finish_after(Err(anyhow::anyhow!(
            "PJ3: shutdown_within(SHORT) has no end within {LIMIT:?}"
        )));
    };
    failures.record("PJ3 shutdown_within(SHORT)", &report);
    let entries_at_cancel = ENTRIES.load(Ordering::SeqCst);
    let submitted_at_cancel = executor.submitted();
    let named_at_cancel = match named_factors() {
        Ok(named) => named,
        Err(error) => {
            GATE.open();
            return failures.finish_after(Err(error));
        }
    };
    failures.record("PJ3 rule entries at the cancel", &entries_at_cancel);
    failures.same(
        "PJ3 factors that the mul calls named at the cancel, with the job of a message at the gate",
        &named_at_cancel,
        &BTreeSet::from([0]),
    );
    failures.same(
        "PJ3 submitted() at the cancel (the schedule job, and the pool job of the levels and the beliefs)",
        &submitted_at_cancel,
        &2,
    );
    let held_factor = if named_at_cancel.len() == 1 {
        named_at_cancel.first().copied()
    } else {
        None
    };
    let held = held_factor.and_then(|held_factor| {
        schedule
            .levels()
            .iter()
            .enumerate()
            .find_map(|(level, messages)| {
                let place = messages.iter().position(|message| {
                    matches!(message, MessageId::FactorToVariable { factor, .. } if factor.index() == held_factor)
                })?;
                Some((
                    level,
                    messages[place].to_string(),
                    messages.len() - place - 1,
                ))
            })
    });
    failures.record(
        "PJ3 held job at the cancel (the level of the static schedule, the first message of the one named factor in the order of the schedule, the count of the messages after it in its level)",
        &held,
    );
    let queued = held.map(|(_, _, after)| after);
    failures.same(
        &format!(
            "PJ3 one message or more of the static schedule is after the message of the held job in its level (messages after it {queued:?}, factors named {named_at_cancel:?})"
        ),
        &queued.is_some_and(|queued| queued >= 1),
        &true,
    );
    GATE.open();
    let joined = timeout(LIMIT, handle)
        .await
        .context("PJ3: the run has no end after the gate opened")
        .and_then(|joined| joined.context("PJ3: the task of the run did not end with a value"));
    let result = match joined {
        Ok(result) => result.map(|outcome| outcome.message_count()),
        Err(error) => return failures.finish_after(Err(error)),
    };
    failures.same(
        "PJ3 run result after the gate opened",
        &result,
        &Err(EngineError::Cancelled),
    );
    let Ok(drained) = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PJ3: the second shutdown_within(LIMIT) has no end within {:?}",
            LIMIT + LIMIT
        )));
    };
    failures.record("PJ3 second shutdown_within(LIMIT)", &drained);
    failures.same(
        "PJ3 submitted() at the end, against the count at the cancel",
        &executor.submitted(),
        &submitted_at_cancel,
    );
    match named_factors() {
        Ok(named) => failures.same(
            "PJ3 factors that the mul calls named at the end, after the gate opened and the run ended",
            &named,
            &BTreeSet::from([0]),
        ),
        Err(error) => return failures.finish_after(Err(error)),
    }
    failures.same(
        "PJ3 rule entries of jobs that started after the cancel",
        &ENTRIES_AFTER.load(Ordering::SeqCst),
        &0,
    );
    failures.same(
        "PJ3 rule entries at the end, against the count at the cancel",
        &ENTRIES.load(Ordering::SeqCst),
        &entries_at_cancel,
    );
    failures.finish()
}

/// The text of the result of a join of a task: `Ok(<value>)`, `cancelled` for a task that was cancelled, and `panic: <payload>` for a panic.
fn joined_text<T: Debug>(joined: Result<T, JoinError>) -> String {
    match joined {
        Ok(value) => format!("Ok({value:?})"),
        Err(error) if error.is_panic() => {
            format!("panic: {}", payload_text(&*error.into_panic()))
        }
        Err(_) => "cancelled".to_owned(),
    }
}

#[tokio::test(flavor = "current_thread")]
async fn executor_drop_with_a_held_job() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static END: Flag = Flag::new();
    carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
        END.set();
    });
    let _open = OpenOnDrop(&GATE);
    let graph = star().graph(|entry| GateOnMul(entry.clone()))?;
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let host = Host::new(Arc::clone(&executor));
    let handle = host.engine().spawn_run(graph, StaticScheduler);
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(|| GATE.highest_after_wait_for(1)),
    )
    .await
    .context("PJ5: the wait at the gate has no end")?
    .context("PJ5: the wait at the gate did not end with a value")?
    .context("PJ5: no job came to the gate")?;
    let mut failures = Failures::default();
    failures.record("PJ5 jobs at the gate together", &at_gate);
    let early: anyhow::Result<()> = async {
        handle.abort();
        let joined = timeout(LIMIT, handle)
            .await
            .context("PJ5: the aborted run has no end")?;
        failures.same(
            "PJ5 the run task is cancelled by the abort",
            &joined_text(joined.map(|result| result.map(|outcome| outcome.message_count()))),
            &"cancelled".to_owned(),
        );
        failures.same(
            "PJ5 strong count of the executor before the drop (the test and the engine)",
            &Arc::strong_count(&executor),
            &2,
        );
        let (dropped, on_drop) = mpsc::channel();
        let dropper = thread::spawn(move || {
            drop(host);
            drop(executor);
            let _ = dropped.send(());
        });
        let received = on_drop.recv_timeout(LIMIT);
        failures.same(
            "PJ5 the drop of the host and of the last Arc<Executor> returned while the gate is closed",
            &received,
            &Ok(()),
        );
        failures.same(
            "PJ5 end flag of the held job after the drop, before the gate opened",
            &END.is_set(),
            &false,
        );
        GATE.open();
        failures.same(
            "PJ5 end flag of the held job within LIMIT after the gate opened",
            &END.wait_within(LIMIT),
            &true,
        );
        if received != Err(mpsc::RecvTimeoutError::Timeout) {
            let joined = timeout(LIMIT, spawn_blocking(move || dropper.join())).await;
            let ended = match joined {
                Ok(Ok(Err(payload))) => format!("panic: {}", payload_text(&*payload)),
                Ok(joined) => joined_text(joined.map(|_| ())),
                Err(_) => format!("no end within {LIMIT:?}"),
            };
            failures.same(
                "PJ5 the drop thread ended with no panic within LIMIT",
                &ended,
                &"Ok(())".to_owned(),
            );
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
}
