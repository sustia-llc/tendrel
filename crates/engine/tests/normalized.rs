//! `tendrel_rules::normalize` of a belief of a run of the engine with the static scheduler, on the chain with evidence, against three rows of hand values. The evidence `y` at the variable `e` is one more factor, last in the list of factors, with the scope `[e]` and a table that holds 1 at `y` and 0 at each other value. Each row makes one run through `Engine::spawn_run` on a current-thread runtime, with a new pool of 1 thread.

mod common;

use std::sync::Arc;

use anyhow::Context;
use common::{Failures, LIMIT, chain, q};
use tendrel_core::Exact;
use tendrel_engine::{Engine, Executor, Outcome, StaticScheduler};
use tendrel_graph::FactorGraph;
use tendrel_rules::normalize;
use tokio::time::timeout;

/// The chain with the evidence `y` at the variable at the position `e`. It is `Err` when the chain has no variable at that position, and when `y` is not below the cardinality of that variable.
fn clamped_chain(e: usize, y: usize) -> anyhow::Result<Arc<FactorGraph<Exact>>> {
    let model = chain();
    let cardinality = *model
        .cardinalities
        .get(e)
        .ok_or_else(|| anyhow::anyhow!("the chain has no variable {e}"))?;
    anyhow::ensure!(
        y < cardinality,
        "the variable {e} has {cardinality} values, and no value {y}"
    );
    let mut factors = model.factors;
    let indicator = (0..cardinality)
        .map(|value| q(i64::from(value == y), 1))
        .collect();
    factors.push((vec![e], indicator));
    Ok(Arc::new(FactorGraph::new(model.cardinalities, factors)?))
}

/// The outcome of one run of `graph` through `Engine::spawn_run` with the static scheduler, on a new pool of 1 thread. It is `Err` when the task has no end within `LIMIT`, when the task panics, and when the run returns an error.
async fn outcome_of_a_run(
    what: &str,
    graph: &Arc<FactorGraph<Exact>>,
) -> anyhow::Result<Outcome<Exact>> {
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let engine = Engine::new(executor);
    let handle = engine.spawn_run(Arc::clone(graph), StaticScheduler);
    let result = timeout(LIMIT, handle)
        .await
        .with_context(|| format!("{what}: the run has no end within {LIMIT:?}"))?
        .with_context(|| format!("{what}: the task of the run has no value"))?;
    result.map_err(|error| anyhow::anyhow!("{what}: observed Err({error:?}), expected Ok"))
}

#[tokio::test(flavor = "current_thread")]
async fn normalized_beliefs_of_a_run_on_the_clamped_chain() -> anyhow::Result<()> {
    let rows: [(&str, usize, usize, usize, Vec<Exact>); 3] = [
        ("H1", 0, 0, 2, vec![q(189, 319), q(130, 319)]),
        ("H2", 2, 1, 0, vec![q(13, 46), q(33, 46)]),
        ("H3", 2, 1, 1, vec![q(14, 23), q(9, 23)]),
    ];
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        for (row, e, y, v, hand) in &rows {
            let what = format!("chain, row {row}, evidence {y} at variable {e}, variable {v}");
            let graph = clamped_chain(*e, *y)?;
            let outcome = outcome_of_a_run(&what, &graph).await?;
            failures.same(
                &format!("{what}, belief count of the run"),
                &outcome.beliefs().len(),
                &3,
            );
            let Some(belief) = outcome.beliefs().get(*v) else {
                failures.entries(&format!("{what}, belief of the run"), None, hand);
                continue;
            };
            match normalize(belief) {
                Ok(normalized) => failures.entries(
                    &format!("{what}, normalize of the belief of the run"),
                    Some(&normalized),
                    hand,
                ),
                Err(error) => failures.error(
                    &format!("{what}, normalize of the belief of the run, expected Ok"),
                    &error.into(),
                ),
            }
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
}
