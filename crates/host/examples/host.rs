//! A host on a multi-thread runtime of `<workers>` workers and a pool of `<pool>` threads. It prints the `Threads:` line of `/proc/self/status` after the build of the runtime, after the build of the executor, after a round trip of 1000 items through the echo task, and, with the argument `signal`, after the first poll of `tokio::signal::ctrl_c()`. Then it prints the report of `shutdown_within(BOUND)`. It exits with an error when the round trip does not return the 1000 items in order, and when the report is not `drained: true, remaining: 0`.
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
    println!("start: {}", threads()?);
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(workers)
        .enable_all()
        .build()
        .context("building the tokio runtime")?;
    println!("after runtime build: {}", threads()?);
    let executor = Arc::new(Executor::with_num_threads(pool)?);
    println!("after executor build: {}", threads()?);
    println!(
        "expected after executor build: Threads:\t{}",
        1 + workers + pool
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
            let first_poll = tokio::time::timeout(Duration::ZERO, tokio::signal::ctrl_c()).await;
            println!(
                "ctrl_c after one poll with a zero timeout: {}",
                if first_poll.is_err() {
                    "pending"
                } else {
                    "ready"
                }
            );
            println!("after ctrl_c registration: {}", threads()?);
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
