//! The host of the engine: a root cancellation token, a tracker of the tasks of the host, and an engine whose token is a child of the root token. The host runs on the tokio runtime of its caller.

use std::sync::Arc;
use std::time::Duration;

use tendrel_engine::{Engine, Executor};
use tokio::sync::mpsc;
use tokio_util::sync::CancellationToken;
use tokio_util::task::TaskTracker;

/// A root token, a tracker of the tasks that `spawn_echo` spawned, and an engine from `Engine::with_parent` with the root token.
#[derive(Debug)]
pub struct Host {
    token: CancellationToken,
    tracker: TaskTracker,
    engine: Engine,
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
        let engine = Engine::with_parent(executor, &token);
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

    /// Two bounded channels of `capacity` slots each, and one task of the tracker on the tokio runtime of the calling thread. The task sends each item that the input sender gives to the output receiver, unchanged and in order. It ends when the root token is cancelled, when each input sender is dropped and the input is empty, or when the output receiver is dropped. After the cancel, the items that the input holds and an item that waits for a slot of the output are dropped. It panics when `capacity` is 0 and when the calling thread has no tokio runtime.
    pub fn spawn_echo<T: Send + 'static>(
        &self,
        capacity: usize,
    ) -> (mpsc::Sender<T>, mpsc::Receiver<T>) {
        let (input, mut from_input) = mpsc::channel(capacity);
        let (to_output, output) = mpsc::channel(capacity);
        let token = self.token.clone();
        self.tracker.spawn(async move {
            loop {
                let item = tokio::select! {
                    biased;
                    () = token.cancelled() => break,
                    () = to_output.closed() => break,
                    item = from_input.recv() => item,
                };
                let Some(item) = item else {
                    break;
                };
                tokio::select! {
                    biased;
                    () = token.cancelled() => break,
                    sent = to_output.send(item) => {
                        if sent.is_err() {
                            break;
                        }
                    }
                }
            }
        });
        (input, output)
    }

    /// Cancels the root token and closes the tracker of the host. Then it waits until each task of the tracker ended and awaits `Engine::shutdown` of the engine, the two together. The first poll of that wait closes the tracker of the engine, so each tracker is closed from the first poll of the wait on. The wait has no bound.
    pub async fn shutdown(&self) {
        self.token.cancel();
        self.tracker.close();
        tokio::join!(self.tracker.wait(), self.engine.shutdown());
    }

    /// Cancels the root token and closes the tracker of the host. Then, for at most `bound`, it waits until each task of the tracker ended and awaits `Engine::shutdown` of the engine, the two together. The first poll of that wait closes the tracker of the engine, so each tracker is closed when the wait ends, also when the bound elapses. `remaining` of the report is read after the wait. When the bound elapses, a job of the pool that is inside a rule has not returned, and it keeps its pool thread until the rule returns. A job that starts after the cancel calls no rule. A drop of the host and of the last `Arc<Executor>` does not wait for a job that is inside a rule. It panics when the tokio runtime of the calling thread has no time driver.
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
            let report = host.shutdown_within(LIMIT).await;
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
        let report = host.shutdown_within(LIMIT).await;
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
        let second = host.shutdown_within(LIMIT).await;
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
