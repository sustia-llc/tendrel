//! `ReactiveScheduler` on the star, on the trees of the seeds 0 to 199 with no zero entry and with zero entries, and on a chain of 100 000 variables: the levels of the star with factor 0 changed, each factor changed against `levels`, no factor changed, the message count with one factor changed, an affected belief input of each variable, the level count and the message count of the deep chain on the test thread, the error `UnknownFactor`, and `run` and `run_normalized` with `ReactiveScheduler` against `StaticScheduler` over `Exact` by `==` and over `f64` by the bits, with the counts of the `Ok` runs and of the `ZeroSum` runs of each scheduler.

mod common;
mod fast;

use std::collections::BTreeSet;
use std::fmt::Debug;
use std::sync::Arc;

use common::{Failures, Model, fac, fv, star, vf};
use fast::{generated_tree, lift};
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{
    EngineError, Executor, Outcome, ReactiveScheduler, Scheduler, StaticScheduler, run,
    run_normalized,
};
use tendrel_graph::{FactorGraph, FactorId, MessageId, Schedule, ScheduleError, levels};
use tendrel_rules::RulesError;
use tokio_util::sync::CancellationToken;

/// The distinct positions `(7 * seed + 3 * j) mod factor_count` for `j` below `1 + seed mod 3`, in the order of `j`.
fn changed_positions(seed: u64, factor_count: usize) -> anyhow::Result<Vec<usize>> {
    let count = u64::try_from(factor_count)?;
    anyhow::ensure!(count > 0, "seed {seed}: the tree has no factor");
    let mut out = Vec::new();
    for j in 0..1 + seed % 3 {
        let position = usize::try_from((7 * seed + 3 * j) % count)?;
        if !out.contains(&position) {
            out.push(position);
        }
    }
    Ok(out)
}

/// The identifiers of the factors of `graph` at `positions`.
fn factor_ids<R>(graph: &FactorGraph<R>, positions: &[usize]) -> anyhow::Result<Vec<FactorId>> {
    positions
        .iter()
        .map(|&position| fac(graph, position))
        .collect()
}

/// The count of the pairs of a factor and a variable of its scope.
fn edge_count<R>(graph: &FactorGraph<R>) -> usize {
    graph.scopes().map(|(_, scope)| scope.len()).sum()
}

/// The messages of `schedule` as a set.
fn message_set(schedule: &Schedule) -> BTreeSet<MessageId> {
    schedule.levels().iter().flatten().copied().collect()
}

/// The checks of one row: the count, the count of the failed ones, and the text of the first three that failed.
#[derive(Default)]
struct Row {
    checked: usize,
    failed: usize,
    first: Vec<String>,
}

impl Row {
    /// Adds one check, and one failure with the text of `detail` when `holds` is `false`.
    fn check(&mut self, holds: bool, detail: impl FnOnce() -> String) {
        self.checked += 1;
        if !holds {
            self.failed += 1;
            if self.first.len() < 3 {
                self.first.push(detail());
            }
        }
    }

    /// Adds to `failures` one mismatch when the count of checks is not `checked`, one when the count of failed checks is not 0, and one for each text that the row holds.
    fn report(self, failures: &mut Failures, what: &str, checked: usize) {
        failures.same(&format!("{what}: count of checks"), &self.checked, &checked);
        failures.same(
            &format!("{what}: failed checks of {}", self.checked),
            &self.failed,
            &0,
        );
        for detail in self.first {
            failures.error(what, &anyhow::anyhow!(detail));
        }
    }
}

/// The tree of each seed from 0 to 199 with no zero entry, then with zero entries, with its seed.
fn trees() -> impl Iterator<Item = (u64, Model)> {
    [false, true]
        .into_iter()
        .flat_map(|zeros| (0..200u64).map(move |seed| (seed, generated_tree(seed, zeros))))
}

/// PR1: the star with factor 0 changed, listed once and listed twice.
#[test]
fn pr1_star_factor_0_changed() -> anyhow::Result<()> {
    let graph = star().graph(Exact::clone)?;
    let f0 = fac(&graph, 0)?;
    let expected = Ok(Schedule::from_levels(vec![
        vec![vf(&graph, 0, 0)?, fv(&graph, 0, 0)?],
        vec![fv(&graph, 0, 1)?],
        vec![vf(&graph, 1, 1)?, vf(&graph, 1, 2)?],
        vec![fv(&graph, 1, 2)?, fv(&graph, 2, 3)?],
    ]));
    let mut failures = Failures::default();
    failures.same(
        "PR1 star, changed [f0]: levels of ReactiveScheduler",
        &ReactiveScheduler.schedule(&graph, &[f0]),
        &expected,
    );
    failures.same(
        "PR1 star, changed [f0, f0]: levels of ReactiveScheduler",
        &ReactiveScheduler.schedule(&graph, &[f0, f0]),
        &expected,
    );
    failures.finish()
}

/// PR2: with each factor changed, the schedule is `levels(graph)`, on the star and the 400 trees.
#[test]
fn pr2_each_factor_changed_is_levels() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let mut row = Row::default();
    for (seed, model) in std::iter::once((0, star())).chain(trees()) {
        let graph = model.graph(Exact::clone)?;
        let all: Vec<FactorId> = graph.factors().collect();
        let observed = ReactiveScheduler.schedule(&graph, &all);
        let expected = Ok(levels(&graph)?);
        row.check(observed == expected, || {
            format!(
                "{} seed {seed}: observed {observed:?}, expected {expected:?}",
                model.name
            )
        });
    }
    row.report(
        &mut failures,
        "PR2 ReactiveScheduler with each factor changed against levels(graph)",
        401,
    );
    failures.finish()
}

/// PR3: with no factor changed, the schedule has no level, on the star and the 400 trees.
#[test]
fn pr3_no_factor_changed_has_no_level() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let mut row = Row::default();
    for (seed, model) in std::iter::once((0, star())).chain(trees()) {
        let graph = model.graph(Exact::clone)?;
        let observed = ReactiveScheduler
            .schedule(&graph, &[])
            .map(|schedule| schedule.levels().len());
        row.check(observed == Ok(0), || {
            format!(
                "{} seed {seed}: observed {observed:?} levels, expected Ok(0)",
                model.name
            )
        });
    }
    row.report(
        &mut failures,
        "PR3 ReactiveScheduler with no factor changed: level count",
        401,
    );
    failures.finish()
}

/// PR4': with one changed factor, the message count is `E` plus the count of the variables of its scope that are in the scope of no other factor, on each factor of the 400 trees.
#[test]
fn pr4_one_changed_factor_gives_e_plus_leaf_messages() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let mut row = Row::default();
    for (seed, model) in trees() {
        let graph = model.graph(Exact::clone)?;
        let edges = edge_count(&graph);
        for factor in graph.factors() {
            let observed = ReactiveScheduler
                .schedule(&graph, &[factor])
                .map(|schedule| schedule.message_count());
            let leaves = graph.scope(factor).map_or(0, |scope| {
                scope
                    .iter()
                    .filter(|&&at| graph.scopes().filter(|(_, s)| s.contains(&at)).count() == 1)
                    .count()
            });
            row.check(observed == Ok(edges + leaves), || {
                format!(
                    "{} seed {seed} factor {}: observed {observed:?} messages, expected Ok({})",
                    model.name,
                    factor.index(),
                    edges + leaves
                )
            });
        }
    }
    row.report(
        &mut failures,
        "PR4' ReactiveScheduler message count with one changed factor against E + the variables of its scope in no other factor",
        2316,
    );
    failures.finish()
}

/// PR5: with one changed factor, and with the changed list of the seed, each variable reads an affected message in its belief, on the 400 trees.
#[test]
fn pr5_each_belief_reads_an_affected_message() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let mut row = Row::default();
    let mut expected_checks = 0usize;
    for (seed, model) in trees() {
        let graph = model.graph(Exact::clone)?;
        let mut lists: Vec<Vec<FactorId>> = graph.factors().map(|factor| vec![factor]).collect();
        lists.push(factor_ids(
            &graph,
            &changed_positions(seed, graph.factor_count())?,
        )?);
        expected_checks += lists.len() * graph.cardinalities().len();
        for changed in lists {
            let held = message_set(&ReactiveScheduler.schedule(&graph, &changed)?);
            for variable in graph.variables() {
                let inputs = graph.belief_inputs(variable)?.ok_or_else(|| {
                    anyhow::anyhow!("the graph has no variable {}", variable.index())
                })?;
                row.check(inputs.iter().any(|input| held.contains(input)), || {
                    format!(
                        "{} seed {seed} changed {:?}: variable {} reads {inputs:?}, none affected",
                        model.name,
                        changed
                            .iter()
                            .map(|factor| factor.index())
                            .collect::<Vec<_>>(),
                        variable.index()
                    )
                });
            }
        }
    }
    row.report(
        &mut failures,
        "PR5 an affected belief input of each variable",
        expected_checks,
    );
    failures.finish()
}

/// PR11: on a chain of 100 000 variables of cardinality 2 with factor 0 changed, the level count and the message count, on the default test thread.
#[test]
fn pr11_deep_chain_on_the_test_thread() -> anyhow::Result<()> {
    let n = 100_000usize;
    let factors = (0..n - 1)
        .map(|i| (vec![i, i + 1], vec![<f64 as Semiring>::one(); 4]))
        .collect();
    let graph = FactorGraph::new(vec![2; n], factors)?;
    let schedule = ReactiveScheduler.schedule(&graph, &[fac(&graph, 0)?]);
    let mut failures = Failures::default();
    failures.same(
        "PR11 deep chain of 100000 variables, factor 0 changed: level count of ReactiveScheduler",
        &schedule.as_ref().map(|schedule| schedule.levels().len()),
        &Ok(199_998),
    );
    failures.same(
        "PR11 deep chain of 100000 variables, factor 0 changed: message count of ReactiveScheduler",
        &schedule.as_ref().map(Schedule::message_count),
        &Ok(2 * n - 1),
    );
    failures.finish()
}

/// A changed list that names a factor the graph does not have gives `UnknownFactor` for the first such factor in list order.
#[test]
fn unknown_factor_in_changed() -> anyhow::Result<()> {
    let graph = star().graph(Exact::clone)?;
    let wide = FactorGraph::<Exact>::new(vec![], vec![(vec![], common::ints(&[1])); 5])?;
    let mut failures = Failures::default();
    failures.same(
        "star, changed [0, 3, 4]: ReactiveScheduler",
        &ReactiveScheduler.schedule(&graph, &[fac(&graph, 0)?, fac(&wide, 3)?, fac(&wide, 4)?]),
        &Err(ScheduleError::UnknownFactor { factor: 3 }),
    );
    failures.same(
        "star, changed [4, 3]: ReactiveScheduler",
        &ReactiveScheduler.schedule(&graph, &[fac(&wide, 4)?, fac(&wide, 3)?]),
        &Err(ScheduleError::UnknownFactor { factor: 4 }),
    );
    failures.finish()
}

/// The values of an outcome that a check compares: for each message of `ids`, its entries as `key` gives them, the count of the stored messages, and each belief as `key` gives it.
#[derive(Debug, PartialEq)]
struct Snapshot<K> {
    messages: Vec<(MessageId, Option<Vec<K>>)>,
    count: usize,
    beliefs: Vec<Vec<K>>,
}

/// The snapshot of `result`, or its error.
fn snapshot<R, K>(
    result: &Result<Outcome<R>, EngineError>,
    ids: &[MessageId],
    key: fn(&R) -> K,
) -> Result<Snapshot<K>, EngineError> {
    match result {
        Ok(outcome) => Ok(Snapshot {
            messages: ids
                .iter()
                .map(|&id| (id, outcome.message(id).map(|e| e.iter().map(key).collect())))
                .collect(),
            count: outcome.message_count(),
            beliefs: outcome
                .beliefs()
                .iter()
                .map(|belief| belief.iter().map(key).collect())
                .collect(),
        }),
        Err(error) => Err(error.clone()),
    }
}

/// `run` of `graph` with `scheduler`, or `run_normalized` with `normalized`.
async fn whole_with<P, S>(
    executor: &Arc<Executor>,
    graph: &Arc<FactorGraph<P>>,
    scheduler: S,
    normalized: bool,
) -> Result<Outcome<P>, EngineError>
where
    P: ProbCarrier + 'static,
    S: Scheduler + Send + 'static,
{
    let (executor, graph, token) = (
        Arc::clone(executor),
        Arc::clone(graph),
        CancellationToken::new(),
    );
    if normalized {
        run_normalized(executor, graph, scheduler, token).await
    } else {
        run(executor, graph, scheduler, token).await
    }
}

/// The counts of the runs of one scheduler: the `Ok` ones, the `Err(Rule)` ones with the source `ZeroSum`, and the ones with another `Err`.
#[derive(Debug, Default, PartialEq)]
struct Ends {
    ok: usize,
    zero_sum: usize,
    other_err: usize,
}

impl Ends {
    /// Adds the run `result` to its count.
    fn add<T>(&mut self, result: &Result<T, EngineError>) {
        match result {
            Ok(_) => self.ok += 1,
            Err(EngineError::Rule {
                source: RulesError::ZeroSum,
                ..
            }) => self.zero_sum += 1,
            Err(_) => self.other_err += 1,
        }
    }
}

/// On each of the 400 trees, `run` or `run_normalized` with `ReactiveScheduler` against the same with `StaticScheduler`, on the carrier that `convert` lifts and `key` compares. The rows, in order: the counts of the runs of `ReactiveScheduler`, the counts of the runs of `StaticScheduler`, and the two results of each tree by `==`. The counts of each scheduler are 400 `Ok` runs with `run`, and 370 `Ok` runs and 30 `Err(Rule)` runs with the source `ZeroSum` with `run_normalized`.
async fn reactive_run_is_static<P, K>(
    carrier: &str,
    convert: fn(&Exact) -> P,
    key: fn(&P) -> K,
    normalized: bool,
) -> anyhow::Result<()>
where
    P: ProbCarrier + 'static,
    K: PartialEq + Debug,
{
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let mut row = Row::default();
    let (mut reactive_ends, mut fixed_ends) = (Ends::default(), Ends::default());
    let kind = if normalized { "run_normalized" } else { "run" };
    let expected_ends = if normalized {
        Ends {
            ok: 370,
            zero_sum: 30,
            other_err: 0,
        }
    } else {
        Ends {
            ok: 400,
            zero_sum: 0,
            other_err: 0,
        }
    };
    let early: anyhow::Result<()> = async {
        for (seed, model) in trees() {
            let graph = model.graph(convert)?;
            let ids: Vec<MessageId> = message_set(&levels(&graph)?).into_iter().collect();
            let reactive = snapshot(
                &whole_with(&executor, &graph, ReactiveScheduler, normalized).await,
                &ids,
                key,
            );
            let fixed = snapshot(
                &whole_with(&executor, &graph, StaticScheduler, normalized).await,
                &ids,
                key,
            );
            reactive_ends.add(&reactive);
            fixed_ends.add(&fixed);
            row.check(reactive == fixed, || {
                format!(
                    "{} seed {seed}: ReactiveScheduler {reactive:?}, StaticScheduler {fixed:?}",
                    model.name
                )
            });
        }
        Ok(())
    }
    .await;
    failures.same(
        &format!(
            "{carrier} {kind}: ReactiveScheduler runs that are Ok, Err(Rule) with the source ZeroSum, and another Err"
        ),
        &reactive_ends,
        &expected_ends,
    );
    failures.same(
        &format!(
            "{carrier} {kind}: StaticScheduler runs that are Ok, Err(Rule) with the source ZeroSum, and another Err"
        ),
        &fixed_ends,
        &expected_ends,
    );
    row.report(
        &mut failures,
        &format!("{carrier} {kind}: ReactiveScheduler against StaticScheduler"),
        400,
    );
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn reactive_run_is_static_exact() -> anyhow::Result<()> {
    reactive_run_is_static("Exact", Exact::clone, Exact::clone, false).await
}

#[tokio::test(flavor = "current_thread")]
async fn reactive_run_is_static_exact_normalized() -> anyhow::Result<()> {
    reactive_run_is_static("Exact", Exact::clone, Exact::clone, true).await
}

#[tokio::test(flavor = "current_thread")]
async fn reactive_run_is_static_f64() -> anyhow::Result<()> {
    reactive_run_is_static("f64", lift, |x: &f64| x.to_bits(), false).await
}

#[tokio::test(flavor = "current_thread")]
async fn reactive_run_is_static_f64_normalized() -> anyhow::Result<()> {
    reactive_run_is_static("f64", lift, |x: &f64| x.to_bits(), true).await
}
