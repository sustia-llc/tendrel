//! The host of the engine: a root cancellation token, a tracker of the tasks of the host, and an engine whose token is a child of the root token. The host runs on the tokio runtime of its caller. Its streaming run is the Bayes filter: an observation stream in and a posterior stream out, where each step is one `run_normalized` of a graph of two variables, spawned on the engine.

use std::panic::resume_unwind;
use std::sync::Arc;
use std::time::Duration;

use tendrel_core::ProbCarrier;
use tendrel_engine::{Engine, EngineError, Executor, StaticScheduler};
use tendrel_graph::FactorGraph;
use thiserror::Error;
use tokio::sync::mpsc;
use tokio::sync::mpsc::error::TrySendError;
use tokio::task::JoinHandle;
use tokio_util::sync::CancellationToken;
use tokio_util::task::TaskTracker;

/// A root token, a tracker of the tasks that `spawn_filter` spawned, and an engine from `Engine::with_parent` with the root token.
#[derive(Debug)]
pub struct Host {
    token: CancellationToken,
    tracker: TaskTracker,
    engine: Arc<Engine>,
}

/// The reason for which `FilterModel::new` builds no model.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ModelError {
    /// The table `table` holds `found` entries, and its size is `expected`.
    #[error("the table {table} holds {found} entries, and its size is {expected}")]
    TableLength {
        table: &'static str,
        expected: usize,
        found: usize,
    },
    /// The size of the table `table` overflows `usize`.
    #[error("the size of the table {table} overflows usize")]
    TableSizeOverflow { table: &'static str },
}

/// A hidden variable with `hidden` values and an observation with `observations` values: the prior on the hidden variable, the transition `f` in row-major order of (previous value, next value), and the emission `g` in row-major order of (hidden value, observation). Entry `z * hidden + x` of the transition is the weight of `x` after `z`, and entry `x * observations + y` of the emission is the weight of `y` at `x`. `HmmModel` of `tendrel-graph` holds a transition and an emission in these two layouts with a start vector at the step of its first symbol, one transition after the prior of this model, and the posterior of the filter after the observations at the indices `0..=t` is the belief of the last variable of `HmmModel::to_graph` over those observations when that start vector is the prior times the transition.
#[derive(Debug, Clone, PartialEq)]
pub struct FilterModel<P> {
    hidden: usize,
    observations: usize,
    prior: Vec<P>,
    transition: Vec<P>,
    emission: Vec<P>,
}

impl<P: ProbCarrier> FilterModel<P> {
    /// The model with these tables, or the first failure in the order: `TableLength` of `prior` against `hidden`; `TableSizeOverflow` or `TableLength` of `transition` against `hidden * hidden`; `TableSizeOverflow` or `TableLength` of `emission` against `hidden * observations`. No entry is checked.
    pub fn new(
        hidden: usize,
        observations: usize,
        prior: Vec<P>,
        transition: Vec<P>,
        emission: Vec<P>,
    ) -> Result<Self, ModelError> {
        check_length("prior", Some(hidden), prior.len())?;
        check_length("transition", hidden.checked_mul(hidden), transition.len())?;
        check_length("emission", hidden.checked_mul(observations), emission.len())?;
        Ok(Self {
            hidden,
            observations,
            prior,
            transition,
            emission,
        })
    }

    /// The graph of one step: the variables z and x, each with `hidden` values, and three factors in this order: on z with the table `previous`, on (z, x) with the transition, and on x with column `observation` of the emission. It takes `previous` of `hidden` entries and `observation` below `observations`.
    fn step_graph(&self, previous: Vec<P>, observation: usize) -> FactorGraph<P> {
        let column = (0..self.hidden)
            .map(|x| self.emission[x * self.observations + observation].clone())
            .collect();
        FactorGraph::new(
            vec![self.hidden, self.hidden],
            vec![
                (vec![0], previous),
                (vec![0, 1], self.transition.clone()),
                (vec![1], column),
            ],
        )
        .expect("invariant: `new` checked the length of each table, and a posterior has one entry for each hidden value")
    }
}

/// `TableLength` when `found` is not `expected`, and `TableSizeOverflow` when `expected` is `None`.
fn check_length(
    table: &'static str,
    expected: Option<usize>,
    found: usize,
) -> Result<(), ModelError> {
    let expected = expected.ok_or(ModelError::TableSizeOverflow { table })?;
    if found == expected {
        Ok(())
    } else {
        Err(ModelError::TableLength {
            table,
            expected,
            found,
        })
    }
}

/// The posterior of the hidden variable after the observations at the indices `0..=index`.
#[derive(Debug, Clone, PartialEq)]
pub struct Posterior<P> {
    /// The index of the last observation of the posterior.
    pub index: usize,
    /// One weight for each hidden value.
    pub belief: Vec<P>,
}

/// The reason for which the step at `index` gives no posterior.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum StepError {
    /// The observation is not below the observation count of the model.
    #[error("the observation {observation} at index {index} is not below {observations}")]
    NoSuchObservation {
        index: usize,
        observation: usize,
        observations: usize,
    },
    /// `run_normalized` of the step returned `source`, or the handle of the task of the run ended as cancelled, where `source` is `EngineError::Cancelled`.
    #[error("the run of the step at index {index} returned an error")]
    Run {
        index: usize,
        #[source]
        source: EngineError,
    },
}

/// How the task of `spawn_filter` ended. `steps` is the count of the posteriors that it sent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FilterEnd {
    /// Each observation sender was dropped and the input was empty.
    InputClosed { steps: usize },
    /// The root token was cancelled. The task ends with it also when, after the cancel, it sent an `Err` of a step.
    Cancelled { steps: usize },
    /// The posterior receiver was dropped.
    OutputClosed { steps: usize },
    /// A step gave an error, and the task sent it before the cancel.
    StepFailed { steps: usize },
}

/// The two channel ends and the task of `spawn_filter`.
#[derive(Debug)]
pub struct Filter<P> {
    /// The sender of the observations.
    pub observations: mpsc::Sender<usize>,
    /// The receiver of the items of the task, in the order of the observations. The task sends at most one item for each observation that it read, and no item for an observation after the first `Err`.
    pub posteriors: mpsc::Receiver<Result<Posterior<P>, StepError>>,
    /// The handle of the task. A panic of a step is a panic of the task.
    pub task: JoinHandle<FilterEnd>,
}

/// The end of `Host::shutdown_within`: `drained` is `true` when the wait ended before the bound, and `remaining` is the count of the tasks of the tracker of the host plus `Engine::running` of the engine, read after the wait.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShutdownReport {
    /// The wait for the tracker of the host and for `Engine::shutdown` ended before the bound.
    pub drained: bool,
    /// The count of the tasks of the tracker of the host plus `Engine::running` of the engine, read after the wait.
    pub remaining: usize,
}

impl Host {
    /// A host with a new root token, a tracker with no task, and the engine `Engine::with_parent(executor, &root)`.
    pub fn new(executor: Arc<Executor>) -> Self {
        let token = CancellationToken::new();
        let engine = Arc::new(Engine::with_parent(executor, &token));
        Self {
            token,
            tracker: TaskTracker::new(),
            engine,
        }
    }

    /// The root token of the host.
    pub fn cancellation_token(&self) -> &CancellationToken {
        &self.token
    }

    /// The engine of the host.
    pub fn engine(&self) -> &Engine {
        &self.engine
    }

    /// Two bounded channels of `capacity` slots each, and one task of the tracker on the tokio runtime of the calling thread. For each observation that it reads, in order, the task runs one step, whose item is `Ok` with the posterior and its index, or `Err` with the error of the step. A step at index 0 starts from the prior of `model`, and a step at index `t` above 0 from the posterior `t - 1`. A step calls `Engine::spawn_run_normalized` of the engine of the host with `StaticScheduler` on the graph of `FilterModel::step_graph` and awaits the handle; its posterior is the belief of x, and a handle that ends as cancelled gives `Err(StepError::Run)` with the source `EngineError::Cancelled`. The task awaits a step that started to its end, also after the cancel. The loss rule of each stream: a sender of the observation stream waits for a free slot; before the cancel, the task reads each observation in order and waits for a free slot of the posterior stream to send the item of each observation that it read; after the cancel, the observations that the input holds are dropped, the items `Err(StepError::Run)` with the source `EngineError::Cancelled` are dropped, and each other item of a step that ended is sent when the posterior stream has a free slot and dropped otherwise. When the root token is not cancelled before the task sent it, as after `Engine::shutdown` of the engine alone, the item `Err(StepError::Run)` with the source `EngineError::Cancelled` is sent as each other `Err` is, and the task ends with `FilterEnd::StepFailed`. The task ends after it sent the first `Err`; when the root token is cancelled; when each observation sender is dropped and the input is empty; and when the posterior receiver is dropped. No item is sent for an observation after the first `Err`. The handle of the task resolves to the way in which it ended, and holds the panic of a step. It panics when `capacity` is 0 and when the calling thread has no tokio runtime.
    #[must_use = "a dropped `Filter` detaches the task, and its handle holds the end of the task and the panic of a step"]
    pub fn spawn_filter<P: ProbCarrier + 'static>(
        &self,
        model: Arc<FilterModel<P>>,
        capacity: usize,
    ) -> Filter<P> {
        let (observations, mut from_input) = mpsc::channel(capacity);
        let (to_output, posteriors) = mpsc::channel(capacity);
        let token = self.token.clone();
        let engine = Arc::clone(&self.engine);
        let task = self.tracker.spawn(async move {
            let mut previous = model.prior.clone();
            let mut steps = 0;
            loop {
                let observation = tokio::select! {
                    biased;
                    () = token.cancelled() => return FilterEnd::Cancelled { steps },
                    () = to_output.closed() => return FilterEnd::OutputClosed { steps },
                    observation = from_input.recv() => observation,
                };
                let Some(observation) = observation else {
                    return FilterEnd::InputClosed { steps };
                };
                let item = step(&engine, &model, &previous, observation, steps).await;
                let failed = match &item {
                    Ok(posterior) => {
                        previous.clone_from(&posterior.belief);
                        false
                    }
                    Err(_) => true,
                };
                let permit = tokio::select! {
                    biased;
                    () = token.cancelled() => {
                        if let Err(StepError::Run {
                            source: EngineError::Cancelled,
                            ..
                        }) = item
                        {
                            return FilterEnd::Cancelled { steps };
                        }
                        let posterior = usize::from(!failed);
                        return match to_output.try_send(item) {
                            Ok(()) => FilterEnd::Cancelled { steps: steps + posterior },
                            Err(TrySendError::Full(_) | TrySendError::Closed(_)) => {
                                FilterEnd::Cancelled { steps }
                            }
                        };
                    }
                    permit = to_output.reserve() => permit,
                };
                let Ok(permit) = permit else {
                    return FilterEnd::OutputClosed { steps };
                };
                permit.send(item);
                if failed {
                    return FilterEnd::StepFailed { steps };
                }
                steps += 1;
            }
        });
        Filter {
            observations,
            posteriors,
            task,
        }
    }

    /// Cancels the root token and closes the tracker of the host. Then it waits until each task of the tracker ended and awaits `Engine::shutdown` of the engine, the two together. The first poll of that wait closes the tracker of the engine, so each tracker is closed from the first poll of the wait on. The wait has no bound.
    pub async fn shutdown(&self) {
        self.token.cancel();
        self.tracker.close();
        tokio::join!(self.tracker.wait(), self.engine.shutdown());
    }

    /// Cancels the root token and closes the tracker of the host. Then, for at most `bound`, it waits until each task of the tracker ended and awaits `Engine::shutdown` of the engine, the two together. The first poll of that wait closes the tracker of the engine, so each tracker is closed when the wait ends, also when the bound elapses. `remaining` of the report is read after the wait. It counts the tasks of the tracker of the host and the runs of the engine that have not ended, and no job of the pool: a job that a run whose task was aborted submitted can be inside a rule when the report reads `drained: true, remaining: 0`. When the bound elapses, a job of the pool that is inside a rule has not returned, and it keeps its pool thread until the rule returns. A job that starts after the cancel calls no rule. A drop of the host and of the last `Arc<Executor>` does not wait for a job that is inside a rule. It panics when the tokio runtime of the calling thread has no time driver.
    pub async fn shutdown_within(&self, bound: Duration) -> ShutdownReport {
        self.token.cancel();
        self.tracker.close();
        let drained = tokio::time::timeout(bound, async {
            tokio::join!(self.tracker.wait(), self.engine.shutdown());
        })
        .await
        .is_ok();
        ShutdownReport {
            drained,
            remaining: self.tracker.len() + self.engine.running(),
        }
    }
}

/// The step at `index` from `previous` with `observation`: `NoSuchObservation` when `observation` is not below the observation count of `model`, and in other cases `Engine::spawn_run_normalized` of `engine` on the graph of the step, awaited to its end, with the belief of x as the posterior. An `Err` of the run is `Run` with that error, a panic of the run task resumes here, and a handle that ends as cancelled is `Run` with the source `EngineError::Cancelled`.
async fn step<P: ProbCarrier + 'static>(
    engine: &Engine,
    model: &FilterModel<P>,
    previous: &[P],
    observation: usize,
    index: usize,
) -> Result<Posterior<P>, StepError> {
    if observation >= model.observations {
        return Err(StepError::NoSuchObservation {
            index,
            observation,
            observations: model.observations,
        });
    }
    let graph = Arc::new(model.step_graph(previous.to_vec(), observation));
    let run = match engine.spawn_run_normalized(graph, StaticScheduler).await {
        Ok(run) => run,
        Err(error) if error.is_panic() => resume_unwind(error.into_panic()),
        Err(_) => {
            return Err(StepError::Run {
                index,
                source: EngineError::Cancelled,
            });
        }
    };
    let outcome = run.map_err(|source| StepError::Run { index, source })?;
    let belief = outcome
        .beliefs()
        .get(1)
        .expect("invariant: the graph of a step has the two variables z and x")
        .clone();
    Ok(Posterior { index, belief })
}

#[cfg(test)]
mod tests {
    //! The order of the cancel and the close of `shutdown` and of `shutdown_within`, read by a waker on `cancelled()` of the root token, and the closed state of the tracker of the engine after a bound of `shutdown_within`, or a timeout around `shutdown`, that elapses in the wait for a task of the host.

    use std::pin::pin;
    use std::sync::{Arc, OnceLock};
    use std::task::{Context, Wake, Waker};
    use std::time::Duration;

    use tendrel_engine::Executor;
    use tokio::sync::oneshot;
    use tokio_util::task::TaskTracker;

    use super::{Host, ShutdownReport};

    /// The limit of each wait of a test.
    const LIMIT: Duration = Duration::from_secs(5);

    /// Records, at its first wake, whether `tracker` is closed.
    struct RecordClosed {
        tracker: TaskTracker,
        closed_at_wake: OnceLock<bool>,
    }

    impl Wake for RecordClosed {
        fn wake(self: Arc<Self>) {
            self.closed_at_wake.get_or_init(|| self.tracker.is_closed());
        }
    }

    /// The value that a waker on `cancelled()` of the root token of `host` records at its first wake, across `shutdown_within(LIMIT)` when `within` is `true`, and across `shutdown` under `timeout(LIMIT)` in other cases.
    async fn closed_at_first_wake(host: &Host, within: bool) -> anyhow::Result<Option<bool>> {
        let record = Arc::new(RecordClosed {
            tracker: host.tracker.clone(),
            closed_at_wake: OnceLock::new(),
        });
        let waker = Waker::from(Arc::clone(&record));
        let mut cancelled = pin!(host.cancellation_token().cancelled());
        let first = cancelled.as_mut().poll(&mut Context::from_waker(&waker));
        anyhow::ensure!(
            first.is_pending(),
            "PS1 the root token is cancelled before the shutdown"
        );
        if within {
            let report = tokio::time::timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await?;
            println!("OBS PS1 shutdown_within report: {report:?}");
        } else {
            tokio::time::timeout(LIMIT, host.shutdown()).await?;
        }
        Ok(record.closed_at_wake.get().copied())
    }

    #[tokio::test(flavor = "current_thread")]
    async fn shutdown_cancels_before_close() -> anyhow::Result<()> {
        let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
        let observed = closed_at_first_wake(&host, false).await?;
        println!("OBS PS1 shutdown: tracker closed at the first wake of cancelled(): {observed:?}");
        anyhow::ensure!(
            observed == Some(false),
            "PS1 shutdown: tracker closed at the first wake of cancelled(): observed {observed:?}, expected Some(false)"
        );
        Ok(())
    }

    #[tokio::test(flavor = "current_thread")]
    async fn shutdown_within_cancels_before_close() -> anyhow::Result<()> {
        let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
        let observed = closed_at_first_wake(&host, true).await?;
        println!(
            "OBS PS1 shutdown_within: tracker closed at the first wake of cancelled(): {observed:?}"
        );
        anyhow::ensure!(
            observed == Some(false),
            "PS1 shutdown_within: tracker closed at the first wake of cancelled(): observed {observed:?}, expected Some(false)"
        );
        Ok(())
    }

    #[tokio::test(flavor = "current_thread", start_paused = true)]
    async fn bound_elapses_in_the_host_wait() -> anyhow::Result<()> {
        let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
        let (release, released) = oneshot::channel::<()>();
        host.tracker.spawn(async move {
            let _ = released.await;
        });
        let before = host.engine().is_closed();
        println!("OBS H5 engine is_closed() before shutdown_within: {before}");
        anyhow::ensure!(
            !before,
            "H5 engine is_closed() before shutdown_within: observed {before}, expected false"
        );
        let report = tokio::time::timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await?;
        let closed = host.engine().is_closed();
        println!("OBS H5 shutdown_within with a held task of the host: {report:?}");
        println!("OBS H5 engine is_closed() after the bound elapsed: {closed}");
        let expected = ShutdownReport {
            drained: false,
            remaining: 1,
        };
        anyhow::ensure!(
            report == expected,
            "H5 shutdown_within with a held task of the host: observed {report:?}, expected {expected:?}"
        );
        anyhow::ensure!(
            closed,
            "H5 engine is_closed() after the bound elapsed in the host wait: observed {closed}, expected true"
        );
        anyhow::ensure!(
            release.send(()).is_ok(),
            "H5 the held task of the host ended before its release"
        );
        let second = tokio::time::timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await?;
        let expected = ShutdownReport {
            drained: true,
            remaining: 0,
        };
        println!("OBS H5 second shutdown_within after the release: {second:?}");
        anyhow::ensure!(
            second == expected,
            "H5 second shutdown_within after the release: observed {second:?}, expected {expected:?}"
        );
        Ok(())
    }

    #[tokio::test(flavor = "current_thread", start_paused = true)]
    async fn timeout_elapses_in_the_host_wait_of_shutdown() -> anyhow::Result<()> {
        let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
        let (release, released) = oneshot::channel::<()>();
        host.tracker.spawn(async move {
            let _ = released.await;
        });
        let before = host.engine().is_closed();
        println!("OBS I-1 engine is_closed() before shutdown: {before}");
        anyhow::ensure!(
            !before,
            "I-1 engine is_closed() before shutdown: observed {before}, expected false"
        );
        let elapsed = tokio::time::timeout(LIMIT, host.shutdown()).await.is_err();
        let closed = host.engine().is_closed();
        println!(
            "OBS I-1 timeout(LIMIT, shutdown()) elapsed with a held task of the host: {elapsed}"
        );
        println!("OBS I-1 engine is_closed() after the timeout elapsed: {closed}");
        anyhow::ensure!(
            elapsed,
            "I-1 timeout(LIMIT, shutdown()) with a held task of the host elapsed: observed {elapsed}, expected true"
        );
        anyhow::ensure!(
            closed,
            "I-1 engine is_closed() after the timeout elapsed in the host wait of shutdown: observed {closed}, expected true"
        );
        anyhow::ensure!(
            release.send(()).is_ok(),
            "I-1 the held task of the host ended before its release"
        );
        tokio::time::timeout(LIMIT, host.shutdown()).await?;
        Ok(())
    }
}
