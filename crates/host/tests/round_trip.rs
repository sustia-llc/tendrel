//! The echo task of a host: 1000 items through `spawn_echo(16)` on a current-thread runtime and on a multi-thread runtime of 2 workers.

mod common;

use std::sync::Arc;

use anyhow::Context;
use common::{Failures, LIMIT};
use tendrel_engine::Executor;
use tendrel_host::{Host, ShutdownReport};
use tokio::time::timeout;

/// The count of the items of a round trip.
const ITEMS: u64 = 1000;

/// Sends the items `0..ITEMS` through `spawn_echo(16)` while it receives them, then drops the input and reads the output to its end. Each mismatch names `flavor`.
async fn round_trip(flavor: &str) -> anyhow::Result<()> {
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let (input, mut output) = host.spawn_echo::<u64>(16);
    let expected: Vec<u64> = (0..ITEMS).collect();
    let sent = expected.clone();
    let sender = async move {
        for item in sent {
            input
                .send(item)
                .await
                .context("PR1: the input of the echo is closed")?;
        }
        anyhow::Ok(())
    };
    let receiver = async {
        let mut received = Vec::new();
        while let Some(item) = output.recv().await {
            received.push(item);
        }
        received
    };
    let (sent, received) = timeout(LIMIT, async { tokio::join!(sender, receiver) })
        .await
        .context("PR1: the round trip has no end")?;
    let mut failures = Failures::default();
    if let Err(error) = sent {
        return failures.finish_after(Err(error));
    }
    failures.same(
        &format!("PR1 {flavor} count of the received items"),
        &received.len(),
        &expected.len(),
    );
    let first_difference = received
        .iter()
        .zip(&expected)
        .position(|(observed, wanted)| observed != wanted);
    failures.same(
        &format!("PR1 {flavor} first position where a received item differs"),
        &first_difference,
        &None,
    );
    let report = host.shutdown_within(LIMIT).await;
    failures.same(
        &format!("PR1 {flavor} shutdown_within after the round trip"),
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    failures.finish()
}

#[tokio::test(flavor = "current_thread")]
async fn round_trip_current_thread() -> anyhow::Result<()> {
    round_trip("current_thread").await
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn round_trip_multi_thread() -> anyhow::Result<()> {
    round_trip("multi_thread 2 workers").await
}
