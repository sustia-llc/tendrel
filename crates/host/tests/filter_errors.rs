//! The errors and the ends of the filter that the other test targets do not reach: an observation that is not below the observation count of the model, the drop of the posterior receiver between two steps and during a step, and the errors of `FilterModel::new`. Each wait is under `tokio::time::timeout`.

#[macro_use]
mod common;

use std::sync::Arc;

use anyhow::Context;
use common::{
    Failures, Gate, LIMIT, OpenOnDrop, emission, filter_model, prior, stream, transition,
};
use tendrel_core::Exact;
use tendrel_engine::Executor;
use tendrel_host::{Filter, FilterEnd, FilterModel, Host, ModelError, ShutdownReport, StepError};
use tokio::task::spawn_blocking;
use tokio::time::timeout;

/// `shutdown_within(LIMIT)` of `host` under `timeout(LIMIT + LIMIT)`, checked against `drained: true, remaining: 0`.
async fn drained(failures: &mut Failures, what: &str, host: &Host) -> anyhow::Result<()> {
    let report = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT))
        .await
        .with_context(|| format!("{what}: shutdown_within(LIMIT) has no end"))?;
    failures.same(
        &format!("{what} shutdown_within(LIMIT)"),
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    Ok(())
}

/// PE1: the observations `[0, 2, 1]` on a model of 2 observations. The step at index 1 gives `NoSuchObservation`, and the task ends after it.
#[tokio::test(flavor = "current_thread")]
async fn no_such_observation() -> anyhow::Result<()> {
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let streamed = stream(
        "PE1",
        &host,
        filter_model(Exact::clone, 2, &emission())?,
        4,
        vec![0, 2, 1],
    )
    .await?;
    let mut failures = Failures::default();
    let indices: Vec<Result<usize, StepError>> = streamed
        .items
        .iter()
        .map(|item| {
            item.as_ref()
                .map(|posterior| posterior.index)
                .map_err(StepError::clone)
        })
        .collect();
    failures.same(
        "PE1 items, with the index of each posterior",
        &indices,
        &vec![
            Ok(0),
            Err(StepError::NoSuchObservation {
                index: 1,
                observation: 2,
                observations: 2,
            }),
        ],
    );
    failures.same(
        "PE1 text of the item 1",
        &streamed
            .items
            .get(1)
            .and_then(|item| item.as_ref().err())
            .map(ToString::to_string),
        &Some("the observation 2 at index 1 is not below 2".to_owned()),
    );
    failures.same(
        "PE1 end of the task",
        &streamed.end,
        &FilterEnd::StepFailed { steps: 1 },
    );
    if let Err(error) = drained(&mut failures, "PE1", &host).await {
        return failures.finish_after(Err(error));
    }
    failures.finish()
}

/// PE2: one observation, its posterior read, then the posterior receiver dropped while the observation sender is kept. The task ends with `OutputClosed` at its wait for the next observation.
#[tokio::test(flavor = "current_thread")]
async fn output_closed_between_steps() -> anyhow::Result<()> {
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        mut posteriors,
        task,
    } = host.spawn_filter(filter_model(Exact::clone, 2, &emission())?, 4);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PE2: the send of the observation has no end")?
        .context("PE2: the send of the observation")?;
    let mut failures = Failures::default();
    let Ok(first) = timeout(LIMIT, posteriors.recv()).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PE2: the posterior receiver has no item and no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PE2 first item",
        &first.map(|item| item.map(|posterior| posterior.index)),
        &Some(Ok(0)),
    );
    drop(posteriors);
    let Ok(joined) = timeout(LIMIT, task).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PE2: the task of the filter has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PE2 end of the task after the drop of the posterior receiver",
        &joined.map_err(|error| error.to_string()),
        &Ok(FilterEnd::OutputClosed { steps: 1 }),
    );
    drop(observations);
    if let Err(error) = drained(&mut failures, "PE2", &host).await {
        return failures.finish_after(Err(error));
    }
    failures.finish()
}

/// PE3: one observation whose step is held at a gate in a rule; the posterior receiver is dropped, then the gate opens. The task ends with `OutputClosed` at its wait for a slot of the posterior stream.
#[tokio::test(flavor = "current_thread")]
async fn output_closed_during_a_step() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    prob_carrier_with_mul_hook!(GateOnMul, {
        GATE.pass();
    });
    let _open = OpenOnDrop(&GATE);
    let host = Host::new(Arc::new(Executor::with_num_threads(1)?));
    let Filter {
        observations,
        posteriors,
        task,
    } = host.spawn_filter(filter_model(|x| GateOnMul(x.clone()), 2, &emission())?, 4);
    timeout(LIMIT, observations.send(0))
        .await
        .context("PE3: the send of the observation has no end")?
        .context("PE3: the send of the observation")?;
    let at_gate = timeout(
        LIMIT + LIMIT,
        spawn_blocking(|| GATE.highest_after_wait_for(1)),
    )
    .await
    .context("PE3: the wait at the gate has no end")?
    .context("PE3: the wait at the gate did not end with a value")?
    .context("PE3: no job came to the gate")?;
    let mut failures = Failures::default();
    failures.record("PE3 jobs at the gate together", &at_gate);
    drop(posteriors);
    GATE.open();
    let Ok(joined) = timeout(LIMIT, task).await else {
        return failures.finish_after(Err(anyhow::anyhow!(
            "PE3: the task of the filter has no end within {LIMIT:?}"
        )));
    };
    failures.same(
        "PE3 end of the task after the drop of the posterior receiver during a step",
        &joined.map_err(|error| error.to_string()),
        &Ok(FilterEnd::OutputClosed { steps: 0 }),
    );
    drop(observations);
    if let Err(error) = drained(&mut failures, "PE3", &host).await {
        return failures.finish_after(Err(error));
    }
    failures.finish()
}

/// PE4: `FilterModel::new` on `Exact` with a prior of 2 entries for 3 hidden values, a transition of 8 entries for 3 hidden values, and 2 hidden values with `usize::MAX` observations.
#[test]
fn model_errors() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let short_prior = FilterModel::new(3, 2, prior()[..2].to_vec(), transition(), emission());
    failures.same(
        "PE4 prior of 2 entries for 3 hidden values",
        &short_prior.err(),
        &Some(ModelError::TableLength {
            table: "prior",
            expected: 3,
            found: 2,
        }),
    );
    let short_transition = FilterModel::new(3, 2, prior(), transition()[..8].to_vec(), emission());
    failures.same(
        "PE4 transition of 8 entries for 3 hidden values",
        &short_transition.err(),
        &Some(ModelError::TableLength {
            table: "transition",
            expected: 9,
            found: 8,
        }),
    );
    let one = || <Exact as tendrel_core::Semiring>::one();
    let overflow = FilterModel::new(2, usize::MAX, vec![one(); 2], vec![one(); 4], Vec::new());
    failures.same(
        "PE4 2 hidden values and usize::MAX observations",
        &overflow.err(),
        &Some(ModelError::TableSizeOverflow { table: "emission" }),
    );
    failures.finish()
}
