//! Runs over two more carriers: `Tropical` on the star in each configuration, against two hand beliefs and `brute_force_marginal`, and a carrier that counts its clones in one `run_schedule` on the star.

#[macro_use]
mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::Context;
use common::{Failures, LIMIT, q, star, star_levels, var};
use tendrel_core::{Exact, Semiring, Tropical};
use tendrel_engine::{Engine, Executor, StaticScheduler, run_schedule};
use tendrel_graph::Schedule;
use tendrel_rules::brute_force_marginal;
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

fn finite(numer: i64, denom: i64) -> Tropical {
    Tropical::Finite(q(numer, denom))
}

configurations!(
    tropical_star_ct_pool1,
    tropical_star_ct_pool4,
    tropical_star_mt_pool4,
    |config, pool| {
        let graph = star().graph(|entry| Tropical::Finite(entry.clone()))?;
        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let engine = Engine::new(Arc::clone(&executor));
        let handle = engine.spawn_run(Arc::clone(&graph), StaticScheduler);
        let result = timeout(LIMIT, handle)
            .await
            .context("T2: spawn_run has no end")??;
        let outcome = match result {
            Ok(outcome) => outcome,
            Err(error) => anyhow::bail!("T2 {config}: observed Err({error:?}), expected Ok"),
        };
        let beliefs = outcome.beliefs();
        let mut failures = Failures::default();
        failures.same(&format!("T2 {config} belief count"), &beliefs.len(), &4);
        failures.same(
            &format!("T2 {config} belief of variable 1"),
            &beliefs.get(1),
            &Some(&vec![finite(29, 20), finite(80, 21)]),
        );
        failures.same(
            &format!("T2 {config} belief of variable 0"),
            &beliefs.first(),
            &Some(&vec![finite(29, 20), finite(49, 20)]),
        );
        for position in 0..4 {
            let observed = beliefs.get(position);
            let brute = brute_force_marginal(&graph, var(&graph, position)?)?;
            failures.same(
                &format!("T2 {config} belief of variable {position}, against brute_force_marginal"),
                &observed,
                &Some(&brute),
            );
            let least = observed.map(|entries| {
                entries
                    .iter()
                    .filter_map(|entry| match entry {
                        Tropical::Finite(value) => Some(value),
                        Tropical::Infinity => None,
                    })
                    .min()
            });
            failures.same(
                &format!("T2 {config} least finite entry of the belief of variable {position}"),
                &least,
                &Some(Some(&q(29, 20))),
            );
        }
        failures.same(
            &format!("T2 {config} submitted()"),
            &executor.submitted(),
            &17,
        );
        failures.finish()
    }
);

static CLONES: AtomicUsize = AtomicUsize::new(0);

/// A carrier over `Exact`. Its `add` and its `mul` give the `Exact` result, and its `clone` also adds 1 to `CLONES`.
#[derive(Debug, PartialEq)]
struct Counted(Exact);

impl Clone for Counted {
    fn clone(&self) -> Self {
        CLONES.fetch_add(1, Ordering::SeqCst);
        Self(self.0.clone())
    }
}

impl Semiring for Counted {
    fn zero() -> Self {
        Self(<Exact as Semiring>::zero())
    }

    fn one() -> Self {
        Self(<Exact as Semiring>::one())
    }

    fn add(&self, other: &Self) -> Self {
        Self(<Exact as Semiring>::add(&self.0, &other.0))
    }

    fn mul(&self, other: &Self) -> Self {
        Self(<Exact as Semiring>::mul(&self.0, &other.0))
    }
}

#[tokio::test(flavor = "current_thread")]
async fn counted_clones_on_the_star() -> anyhow::Result<()> {
    let model = star();
    let graph = model.graph(|entry| Counted(entry.clone()))?;
    let schedule = Schedule::from_levels(star_levels(&graph)?);
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let before = CLONES.load(Ordering::SeqCst);
    let result = timeout(
        LIMIT,
        run_schedule(
            Arc::clone(&executor),
            Arc::clone(&graph),
            schedule,
            CancellationToken::new(),
        ),
    )
    .await
    .context("C1: run_schedule has no end")?;
    let after = CLONES.load(Ordering::SeqCst);
    let outcome = match result {
        Ok(outcome) => outcome,
        Err(error) => anyhow::bail!("C1: observed Err({error:?}), expected Ok"),
    };
    let mut failures = Failures::default();
    failures.same(
        "C1 clones of Counted in one run_schedule on the star",
        &(after - before),
        &47,
    );
    for (position, expected) in model.marginals.iter().enumerate() {
        let observed: Option<Vec<Exact>> = outcome
            .beliefs()
            .get(position)
            .map(|belief| belief.iter().map(|entry| entry.0.clone()).collect());
        failures.entries(
            &format!("C1 belief of variable {position}, against the hand marginal"),
            observed.as_deref(),
            expected,
        );
    }
    failures.same("C1 submitted()", &executor.submitted(), &16);
    failures.finish()
}
