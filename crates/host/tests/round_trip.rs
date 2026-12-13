//! The stream round trip of a host: 1000 observations through `spawn_filter` of 16 slots on `f64`, on a current-thread runtime and on a multi-thread runtime of 2 workers. Each observation gives one `Ok` posterior, in order.

mod common;
mod fast;

use std::sync::Arc;

use common::{Failures, LIMIT, emission, filter_model, sequence, stream};
use fast::lift;
use tendrel_engine::Executor;
use tendrel_host::{FilterEnd, Host, ShutdownReport};
use tokio::time::timeout;

/// The count of the observations of a round trip.
const ITEMS: usize = 1000;

/// Streams the observations `sequence(ITEMS)` through `spawn_filter(model, 16)` and reads the posteriors to their end. Each mismatch names `flavor`.
async fn round_trip(flavor: &str) -> anyhow::Result<()> {
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let streamed = stream(
        &host,
        filter_model(lift, 2, &emission())?,
        16,
        sequence(ITEMS),
    )
    .await?;
    let mut failures = Failures::default();
    failures.same(
        &format!("PR1 {flavor} count of the received items"),
        &streamed.items.len(),
        &ITEMS,
    );
    let first_difference = streamed
        .items
        .iter()
        .enumerate()
        .position(|(t, item)| !matches!(item, Ok(posterior) if posterior.index == t));
    failures.same(
        &format!("PR1 {flavor} first position whose item is not Ok with its index"),
        &first_difference,
        &None,
    );
    failures.same(
        &format!("PR1 {flavor} end of the task of the filter"),
        &streamed.end,
        &FilterEnd::InputClosed { steps: ITEMS },
    );
    let report = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT)).await?;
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
