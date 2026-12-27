//! A host on a multi-thread runtime of `<workers>` workers and a pool of `<pool>` threads. It prints the `Threads:` line of `/proc/self/status` after the build of the runtime, after the build of the executor, after a stream of `<observations>` observations through `spawn_filter` on `f64`, and, with the argument `signal`, after the first poll of `tokio::signal::ctrl_c()`. The model has 3 hidden values and 2 observations, and observation `t` is 1 when `(7 t + 3) mod 5 < 2` and 0 in other cases. It prints each `Err` item of the stream, the end of the task of the filter or the panic of its handle, the last posterior and the report of `shutdown_within(BOUND)`. It exits with an error when `<workers>`, `<pool>` or `<observations>` is 0, when the count of the `Threads:` line after the build of the executor is not `1 + <workers> + <pool>`, when the send of an observation fails or the handle of the task of the filter holds no end, each after the prints of the `Err` items and of the end or the panic, when the stream does not give one `Ok` posterior for each observation with its index in order, when the task of the filter does not end with `InputClosed` after `<observations>` steps, with the argument `signal` when the first poll of `ctrl_c()` returns an error or the count of the `Threads:` line after it differs from the count before it, and when the report is not `drained: true, remaining: 0`. On a target whose OS is not Linux, it prints the line `the host example runs on Linux only` to stderr and exits with the code 1.
//!
//! Usage: `host <workers> <pool> <observations> [signal]`.

#[cfg(target_os = "linux")]
use std::sync::Arc;
#[cfg(target_os = "linux")]
use std::time::Duration;

#[cfg(target_os = "linux")]
use anyhow::Context;
#[cfg(target_os = "linux")]
use tendrel_engine::Executor;
#[cfg(target_os = "linux")]
use tendrel_host::{Filter, FilterEnd, FilterModel, Host, ShutdownReport};

/// The bound of the wait of the shutdown.
#[cfg(target_os = "linux")]
const BOUND: Duration = Duration::from_secs(5);

/// The usage line.
#[cfg(target_os = "linux")]
const USAGE: &str = "usage: host <workers> <pool> <observations> [signal]";

/// The model of the stream: the prior `(1/2, 1/3, 1/6)`, the transition with the rows `(1/2, 1/4, 1/4)`, `(1/3, 1/3, 1/3)` and `(0, 1/2, 1/2)`, and the emission with the rows `(3/4, 1/4)`, `(1/2, 1/2)` and `(1/5, 4/5)`.
#[cfg(target_os = "linux")]
fn model() -> anyhow::Result<FilterModel<f64>> {
    Ok(FilterModel::new(
        3,
        2,
        vec![1.0 / 2.0, 1.0 / 3.0, 1.0 / 6.0],
        vec![
            1.0 / 2.0,
            1.0 / 4.0,
            1.0 / 4.0,
            1.0 / 3.0,
            1.0 / 3.0,
            1.0 / 3.0,
            0.0,
            1.0 / 2.0,
            1.0 / 2.0,
        ],
        vec![
            3.0 / 4.0,
            1.0 / 4.0,
            1.0 / 2.0,
            1.0 / 2.0,
            1.0 / 5.0,
            4.0 / 5.0,
        ],
    )?)
}

/// The observation at index `t`: 1 when `(7 t + 3) mod 5 < 2` and 0 in other cases, computed from `t mod 5`.
#[cfg(target_os = "linux")]
fn observation(t: usize) -> usize {
    usize::from((7 * (t % 5) + 3) % 5 < 2)
}

/// The text of the payload of a panic: a `&str` or a `String`, and a fixed note in other cases.
#[cfg(target_os = "linux")]
fn payload_text(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_owned()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "a payload that is not a text".to_owned()
    }
}

/// The count of an argument.
#[cfg(target_os = "linux")]
fn count(arg: Option<String>, name: &str) -> anyhow::Result<usize> {
    arg.context(USAGE)?
        .parse()
        .with_context(|| format!("<{name}> is not a count"))
}

/// The `Threads:` line of `/proc/self/status`.
#[cfg(target_os = "linux")]
fn threads() -> anyhow::Result<String> {
    let status =
        std::fs::read_to_string("/proc/self/status").context("reading /proc/self/status")?;
    status
        .lines()
        .find(|line| line.starts_with("Threads:"))
        .map(str::to_owned)
        .context("/proc/self/status has no line Threads:")
}

/// The count of a `Threads:` line of `/proc/self/status`.
#[cfg(target_os = "linux")]
fn thread_count(line: &str) -> anyhow::Result<usize> {
    line.strip_prefix("Threads:")
        .context("the line does not start with Threads:")?
        .trim()
        .parse()
        .with_context(|| format!("the line `{line}` holds no count"))
}

/// Prints one line to stderr and exits with the code 1.
#[cfg(not(target_os = "linux"))]
fn main() -> std::process::ExitCode {
    eprintln!("the host example runs on Linux only");
    std::process::ExitCode::from(1)
}

#[cfg(target_os = "linux")]
fn main() -> anyhow::Result<()> {
    let mut args = std::env::args().skip(1);
    let workers = count(args.next(), "workers")?;
    let pool = count(args.next(), "pool")?;
    let observations = count(args.next(), "observations")?;
    let signal = match args.next().as_deref() {
        None => false,
        Some("signal") => true,
        Some(other) => anyhow::bail!("the fourth argument is `signal`, not `{other}`"),
    };
    println!("args: workers={workers} pool={pool} observations={observations} signal={signal}");
    anyhow::ensure!(
        workers > 0 && pool > 0 && observations > 0,
        "{USAGE}, where <workers>, <pool> and <observations> are counts above 0: observed workers={workers} pool={pool} observations={observations}"
    );
    let model = Arc::new(model()?);
    println!("start: {}", threads()?);
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(workers)
        .enable_all()
        .build()
        .context("building the tokio runtime")?;
    println!("after runtime build: {}", threads()?);
    let executor = Arc::new(Executor::with_num_threads(pool)?);
    let after_executor = threads()?;
    println!("after executor build: {after_executor}");
    let observed = thread_count(&after_executor)?;
    let expected = 1 + workers + pool;
    println!("expected after executor build: Threads:\t{expected}");
    anyhow::ensure!(
        observed == expected,
        "threads after executor build: observed {observed}, expected {expected} (1 + workers + pool)"
    );
    runtime.block_on(async {
        let host = Host::new(executor);
        let Filter {
            observations: input,
            mut posteriors,
            task,
        } = host.spawn_filter(model, 16);
        let sender = async move {
            for t in 0..observations {
                input
                    .send(observation(t))
                    .await
                    .context("the observation stream is closed")?;
            }
            drop(input);
            anyhow::Ok(())
        };
        let receiver = async {
            let mut received = Vec::new();
            while let Some(item) = posteriors.recv().await {
                received.push(item);
            }
            received
        };
        let (sent, received) = tokio::join!(sender, receiver);
        let joined = task.await;
        for (t, item) in received.iter().enumerate() {
            if let Err(error) = item {
                println!("step error at position {t}: {error}: {error:?}");
            }
        }
        let end = match joined {
            Ok(end) => {
                println!("filter end: {end:?}");
                Some(end)
            }
            Err(error) if error.is_panic() => {
                println!(
                    "filter task panic: {}",
                    payload_text(&*error.into_panic())
                );
                None
            }
            Err(error) => {
                println!("filter task: {error}");
                None
            }
        };
        sent?;
        let end = end.context("the handle of the task of the filter holds no end")?;
        let first_wrong = received
            .iter()
            .enumerate()
            .position(|(t, item)| !matches!(item, Ok(posterior) if posterior.index == t));
        println!(
            "stream: {} items, first position whose item is not Ok with its index: {first_wrong:?}, end: {end:?}",
            received.len()
        );
        if let Some(Ok(last)) = received.last() {
            println!("last posterior: index {} belief {:?}", last.index, last.belief);
        }
        println!("after stream: {}", threads()?);
        let expected_end = FilterEnd::InputClosed {
            steps: observations,
        };
        anyhow::ensure!(
            received.len() == observations && first_wrong.is_none() && end == expected_end,
            "stream: observed {} items, first position whose item is not Ok with its index {first_wrong:?}, end {end:?}; expected {observations} items, None, {expected_end:?}",
            received.len()
        );
        if signal {
            let before = thread_count(&threads()?)?;
            let first_poll = tokio::time::timeout(Duration::ZERO, tokio::signal::ctrl_c()).await;
            let state = match first_poll {
                Err(_) => "pending",
                Ok(Err(error)) => return Err(error).context("registering ctrl_c"),
                Ok(Ok(())) => "ready",
            };
            println!("ctrl_c after one poll with a zero timeout: {state}");
            let after_line = threads()?;
            println!("after ctrl_c registration: {after_line}");
            let after = thread_count(&after_line)?;
            anyhow::ensure!(
                after == before,
                "threads across the ctrl_c registration: observed {after}, expected {before} (the count before it)"
            );
        }
        let report = host.shutdown_within(BOUND).await;
        println!("shutdown_within(BOUND): {report:?}");
        let expected = ShutdownReport {
            drained: true,
            remaining: 0,
        };
        anyhow::ensure!(
            report == expected,
            "shutdown_within(BOUND): observed {report:?}, expected {expected:?}"
        );
        anyhow::Ok(())
    })?;
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    //! `observation` against `(7 t + 3) mod 5 < 2` in `u128`, at the indices `0..1000` and at the 1000 indices up to `usize::MAX`.

    use super::observation;

    #[test]
    fn observation_matches_the_formula() -> anyhow::Result<()> {
        let mut differing = Vec::new();
        for t in (0..1000).chain(usize::MAX - 999..=usize::MAX) {
            let wide = u128::try_from(t)?;
            let expected = usize::from((7 * wide + 3) % 5 < 2);
            let observed = observation(t);
            if observed != expected {
                differing.push((t, observed, expected));
            }
        }
        println!("OBS (t, observed, expected) of each differing index: {differing:?}");
        anyhow::ensure!(
            differing.is_empty(),
            "(t, observed, expected) of each index where observation differs from (7 t + 3) mod 5 < 2 in u128: {differing:?}, expected none"
        );
        Ok(())
    }
}
