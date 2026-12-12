//! A host on a multi-thread runtime of `<workers>` workers and a pool of `<pool>` threads. It prints the `Threads:` line of `/proc/self/status` after the build of the runtime, after the build of the executor, after a round trip of 1000 items through the echo task, and, with the argument `signal`, after the first poll of `tokio::signal::ctrl_c()`. Then it prints the report of `shutdown_within(BOUND)`. It exits with an error when `<workers>` or `<pool>` is 0, when the count of the `Threads:` line after the build of the executor is not `1 + <workers> + <pool>`, when the round trip does not return the 1000 items in order, with the argument `signal` when the first poll of `ctrl_c()` returns an error or the count of the `Threads:` line after it differs from the count before it, and when the report is not `drained: true, remaining: 0`.
//!
//! Usage: `host <workers> <pool> [signal]`.

use std::sync::Arc;
use std::time::Duration;

use anyhow::Context;
use tendrel_engine::Executor;
use tendrel_host::{Host, ShutdownReport};

/// The bound of the wait of the shutdown.
const BOUND: Duration = Duration::from_secs(5);

/// The `Threads:` line of `/proc/self/status`.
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
fn thread_count(line: &str) -> anyhow::Result<usize> {
    line.strip_prefix("Threads:")
        .context("the line does not start with Threads:")?
        .trim()
        .parse()
        .with_context(|| format!("the line `{line}` holds no count"))
}

fn main() -> anyhow::Result<()> {
    let mut args = std::env::args().skip(1);
    let workers: usize = args
        .next()
        .context("usage: host <workers> <pool> [signal]")?
        .parse()
        .context("<workers> is not a count")?;
    let pool: usize = args
        .next()
        .context("usage: host <workers> <pool> [signal]")?
        .parse()
        .context("<pool> is not a count")?;
    let signal = match args.next().as_deref() {
        None => false,
        Some("signal") => true,
        Some(other) => anyhow::bail!("the third argument is `signal`, not `{other}`"),
    };
    println!("args: workers={workers} pool={pool} signal={signal}");
    anyhow::ensure!(
        workers > 0 && pool > 0,
        "usage: host <workers> <pool> [signal], where <workers> and <pool> are counts above 0: observed workers={workers} pool={pool}"
    );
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
        let (input, mut output) = host.spawn_echo::<u64>(16);
        let sender = async move {
            for item in 0..1000_u64 {
                input
                    .send(item)
                    .await
                    .context("the input of the echo is closed")?;
            }
            drop(input);
            anyhow::Ok(())
        };
        let receiver = async {
            let mut received = Vec::new();
            while let Some(item) = output.recv().await {
                received.push(item);
            }
            received
        };
        let (sent, received) = tokio::join!(sender, receiver);
        sent?;
        let in_order = received.iter().copied().eq(0..1000_u64);
        println!(
            "round trip: {} items, equal and in order: {in_order}",
            received.len()
        );
        println!("after round trip: {}", threads()?);
        anyhow::ensure!(
            received.len() == 1000 && in_order,
            "round trip: observed {} items, equal and in order: {in_order}; expected 1000 items, equal and in order: true",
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
