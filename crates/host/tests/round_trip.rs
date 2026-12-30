//! The stream round trip of a host: 1000 observations through `spawn_filter` of 16 slots on `f64`, on a current-thread runtime and on a multi-thread runtime of 2 workers. Each observation gives one `Ok` posterior, in order. Also the rows that pin the helper `lift`: the bits of the lift of 1/3, and a panic on a value whose `to_f64` is `None`.

mod common;
mod fast;

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use anyhow::Context;
use common::{Failures, LIMIT, emission, filter_model, payload_text, q, sequence, stream};
use fast::lift;
use num_traits::ToPrimitive;
use tendrel_core::Exact;
use tendrel_engine::Executor;
use tendrel_host::{FilterEnd, Host, ShutdownReport};
use tokio::time::timeout;

/// The count of the observations of a round trip.
const ITEMS: usize = 1000;

/// The text of an `f64` value, with its bits.
fn text(value: f64) -> String {
    format!("{value:e} (bits {:#018x})", value.to_bits())
}

/// Streams the observations `sequence(ITEMS)` through `spawn_filter(model, 16)` and reads the posteriors to their end. Each mismatch names `flavor`.
async fn round_trip(flavor: &str) -> anyhow::Result<()> {
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let streamed = stream(
        &format!("PR1 {flavor}"),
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
    let early: anyhow::Result<()> = async {
        let report = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT))
            .await
            .with_context(|| format!("PR1 {flavor}: shutdown_within(LIMIT) has no end"))?;
        failures.same(
            &format!("PR1 {flavor} shutdown_within after the round trip"),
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

#[tokio::test(flavor = "current_thread")]
async fn round_trip_current_thread() -> anyhow::Result<()> {
    round_trip("current_thread").await
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn round_trip_multi_thread() -> anyhow::Result<()> {
    round_trip("multi_thread 2 workers").await
}

#[test]
fn helper_rows_of_lift() -> anyhow::Result<()> {
    let third = lift(&q(1, 3)).to_bits();
    anyhow::ensure!(
        third == 0x3fd5_5555_5555_5555,
        "lift of 1/3: observed the bits {third:#018x}, expected 0x3fd5555555555555"
    );
    let no_value = Exact::new_raw(0.into(), 0.into());
    let direct = no_value.to_f64();
    anyhow::ensure!(
        direct.is_none(),
        "fixture: to_f64 of the raw value 0/0: observed {direct:?}, expected None"
    );
    let observed = match catch_unwind(AssertUnwindSafe(|| lift(&no_value))) {
        Ok(value) => format!("the call returned {}", text(value)),
        Err(payload) => format!("panic: {}", payload_text(payload.as_ref())),
    };
    let expected = "panic: lift: `to_f64` of 0/0 is `None`";
    anyhow::ensure!(
        observed == expected,
        "lift of the raw value 0/0, whose to_f64 is None: observed `{observed}`, expected `{expected}`"
    );
    Ok(())
}
