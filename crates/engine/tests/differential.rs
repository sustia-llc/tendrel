//! The beliefs of a run on the `f64` lift of a generated model against the beliefs of a run on its `Exact` graph, both with the static scheduler. On the trees of the seeds 0 to 199 with no zero entry and with zero entries, in each configuration, and on the chains of 2, 4, 8, 16, 32, 64, 128 and 256 variables: each `f64` belief entry within the count of rounded operations of its variable, each entry after `normalize` within twice that count plus the cardinality plus 1, and `ZeroSum` on `f64` where the exact belief has the sum 0. On the chains: no infinite entry. On the trees with zero entries, in each configuration: the count 178 of the checks of `ZeroSum`, one for each variable of the 30 trees whose total is 0. In each configuration of the trees: the runtime and the pool of the configuration, and the thread count of the pool of the runs. Also the bits of the `f64` beliefs of the trees of the seeds 0 to 49 on a pool of 1 thread and on a pool of 4 threads, with no entry that is not finite, the exact beliefs of the trees of the seeds 0 to 19 against `brute_force_marginal`, and the rows that pin the helper `lift`: the bits of the lift of 1/3, and a panic on a value whose `to_f64` is `None`.

#[macro_use]
mod common;
mod fast;

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use anyhow::Context;
use common::{Failures, LIMIT, Model, check_configuration, configuration, payload_text, q, var};
use fast::{error_exponents, generated_chain, generated_tree, lift, to_exact, within};
use num_traits::ToPrimitive;
use tendrel_core::{Exact, Semiring};
use tendrel_engine::{Executor, StaticScheduler, run};
use tendrel_graph::FactorGraph;
use tendrel_rules::{RulesError, brute_force_marginal, normalize};
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// The beliefs of one `run` of `graph` with the static scheduler on the pool of `executor`, or `Err` with `what` when the run returns an error.
async fn beliefs<R: Semiring + 'static>(
    what: &str,
    executor: &Arc<Executor>,
    graph: &Arc<FactorGraph<R>>,
) -> anyhow::Result<Vec<Vec<R>>> {
    let result = run(
        Arc::clone(executor),
        Arc::clone(graph),
        StaticScheduler,
        CancellationToken::new(),
    )
    .await;
    match result {
        Ok(outcome) => Ok(outcome.beliefs().to_vec()),
        Err(error) => anyhow::bail!("{what}: observed Err({error:?}), expected Ok"),
    }
}

/// The text of `value` with its bits.
fn text(value: f64) -> String {
    format!("{value:e} (bits {:#018x})", value.to_bits())
}

/// The text of the result of `normalize` on `f64` values.
fn normalized_text(result: &Result<Vec<f64>, RulesError>) -> String {
    match result {
        Ok(values) => {
            let parts: Vec<String> = values.iter().map(|&value| text(value)).collect();
            format!("Ok([{}])", parts.join(", "))
        }
        Err(error) => format!("Err({error:?})"),
    }
}

/// The count of the checks of one row, the count of those that failed, and the text of the first three that failed.
#[derive(Default)]
struct Row {
    checked: usize,
    failed: usize,
    first: Vec<String>,
}

/// The rows of one family of models, by the name of the row.
#[derive(Default)]
struct Tally(BTreeMap<&'static str, Row>);

impl Tally {
    /// Adds one check to the row `row`, and one failure with the text of `detail` when `holds` is `false`.
    fn check(&mut self, row: &'static str, holds: bool, detail: impl FnOnce() -> String) {
        let row = self.0.entry(row).or_default();
        row.checked += 1;
        if !holds {
            row.failed += 1;
            if row.first.len() < 3 {
                row.first.push(detail());
            }
        }
    }

    /// The count of the checks of the row `row`, which is 0 for a row with no check.
    fn checked(&self, row: &str) -> usize {
        self.0.get(row).map_or(0, |row| row.checked)
    }

    /// Adds to `failures` one mismatch for each row whose count of failed checks is not 0, and one for each text that the row holds.
    fn report(self, failures: &mut Failures, what: &str) {
        for (name, row) in self.0 {
            failures.same(
                &format!("{what} {name}: failed checks of {}", row.checked),
                &row.failed,
                &0,
            );
            for detail in row.first {
                failures.error(&format!("{what} {name}"), &anyhow::anyhow!(detail));
            }
        }
    }
}

/// The greatest value, over the entries that `see` took, of the distance between the `f64` entry and the exact entry, over the exact entry times `2^-52`, over the count of rounded operations of the variable. It holds the place of that entry, the count of the entries with a ratio, the count of the entries whose exact value is 0 or whose count is 0, and the count of the `f64` entries that are not finite.
#[derive(Default)]
struct Greatest {
    ratio: Option<Exact>,
    at: String,
    measured: usize,
    no_ratio: usize,
    not_finite: usize,
}

impl Greatest {
    /// Takes one entry: the `f64` value `fast`, the exact value `exact` and the count `bound`, with the place `at`.
    fn see(&mut self, fast: f64, exact: &Exact, bound: u64, at: impl FnOnce() -> String) {
        if bound == 0 || *exact == q(0, 1) {
            self.no_ratio += 1;
            return;
        }
        let Some(found) = to_exact(fast) else {
            self.not_finite += 1;
            return;
        };
        let distance = if &found >= exact {
            &found - exact
        } else {
            exact - &found
        };
        let ratio = distance * Exact::new((1u64 << 52).into(), bound.into()) / exact;
        self.measured += 1;
        if self.ratio.as_ref().is_none_or(|held| &ratio > held) {
            self.ratio = Some(ratio);
            self.at = at();
        }
    }

    /// Prints one line to stderr: the greatest ratio as the nearest `f64` value, its place and the three counts.
    fn print(&self, what: &str) {
        let ratio = self.ratio.as_ref().map_or_else(
            || "no ratio".to_owned(),
            |ratio| format!("{:e}", lift(ratio)),
        );
        eprintln!(
            "{what}: greatest ratio {ratio} at {}, over {} entries with a ratio, {} entries with the exact value 0, {} entries not finite",
            self.at, self.measured, self.no_ratio, self.not_finite
        );
    }
}

/// The row of the `f64` belief entries of a run.
const BELIEFS: &str = "beliefs";

/// The row of the `f64` belief entries after `normalize`.
const NORMALIZED: &str = "beliefs after normalize";

/// The row of the beliefs whose exact sum is 0.
const ZERO_SUM: &str = "beliefs with the exact sum 0";

/// The row of the entries that are not infinite.
const INFINITE: &str = "entries that are not infinite";

/// The rows that `compare` adds for one family, beside `BELIEFS` and `NORMALIZED`.
#[derive(Clone, Copy)]
struct Rows {
    /// The row `ZERO_SUM`, for a family with zero entries.
    zeros: bool,
    /// The row `INFINITE`.
    infinite: bool,
}

/// One run of `model` on `Exact` and one on its `f64` lift, on the pool of `executor`, with the checks of each belief entry in `tally` and each ratio in `greatest`. `case` names the model. The rows are `BELIEFS` for an `f64` entry within the count of its variable, and `NORMALIZED` for an entry after `normalize` within twice the count plus the cardinality plus 1. With `rows.infinite`, the row `INFINITE` is for an `f64` entry, before and after `normalize`, that is not infinite. With `rows.zeros`, the row `ZERO_SUM` is for `ZeroSum` on `f64` where `normalize` of the exact belief is `ZeroSum`. With no `rows.zeros`, a `ZeroSum` of the exact belief is a failed check of `NORMALIZED`.
async fn compare(
    tally: &mut Tally,
    greatest: &mut Greatest,
    executor: &Arc<Executor>,
    case: &str,
    model: &Model,
    rows: Rows,
) -> anyhow::Result<()> {
    let Rows { zeros, infinite } = rows;
    let exact_graph = model.graph(Exact::clone)?;
    let fast_graph = model.graph(lift)?;
    let exponents = error_exponents(&exact_graph, 0)?;
    let exact = beliefs(&format!("{case} on Exact"), executor, &exact_graph).await?;
    let fast = beliefs(&format!("{case} on f64"), executor, &fast_graph).await?;
    let count = model.cardinalities.len();
    anyhow::ensure!(
        (exact.len(), fast.len(), exponents.len()) == (count, count, count),
        "{case}: observed {} exact beliefs, {} f64 beliefs and {} counts, expected {count} of each",
        exact.len(),
        fast.len(),
        exponents.len()
    );
    for (v, ((exact, fast), &bound_raw)) in exact.iter().zip(&fast).zip(&exponents).enumerate() {
        let cardinality = u64::try_from(model.cardinalities[v])?;
        let bound_norm = 2 * bound_raw + cardinality + 1;
        anyhow::ensure!(
            exact.len() == fast.len(),
            "{case} variable {v}: observed {} f64 entries, expected {}",
            fast.len(),
            exact.len()
        );
        for (x, (&f, r)) in fast.iter().zip(exact).enumerate() {
            tally.check(BELIEFS, within(f, r, bound_raw), || {
                format!(
                    "{case} variable {v} value {x}: observed {}, expected within {bound_raw} * 2^-52 of {r}",
                    text(f)
                )
            });
            if infinite {
                tally.check(INFINITE, !f.is_infinite(), || {
                    format!(
                        "{case} variable {v} value {x}: observed {}, expected a value that is not infinite",
                        text(f)
                    )
                });
            }
            greatest.see(f, r, bound_raw, || format!("{case} variable {v} value {x}"));
        }
        let fast_normalized = normalize(fast);
        let exact_normalized = match normalize(exact) {
            Ok(values) => values,
            Err(RulesError::ZeroSum) => {
                let row = if zeros { ZERO_SUM } else { NORMALIZED };
                tally.check(
                    row,
                    zeros && fast_normalized == Err(RulesError::ZeroSum),
                    || {
                        format!(
                            "{case} variable {v}: observed Err(ZeroSum) for normalize of the exact belief and {} for normalize of the f64 belief, expected {}",
                            normalized_text(&fast_normalized),
                            if zeros {
                                "Err(ZeroSum) for both"
                            } else {
                                "Ok for both"
                            }
                        )
                    },
                );
                continue;
            }
            Err(other) => anyhow::bail!(
                "{case} variable {v}: observed Err({other:?}) for normalize of the exact belief, expected Ok or Err(ZeroSum)"
            ),
        };
        let Ok(fast_values) = &fast_normalized else {
            tally.check(NORMALIZED, false, || {
                format!(
                    "{case} variable {v}: observed {} for normalize of the f64 belief, expected Ok within {bound_norm} * 2^-52 of {exact_normalized:?}",
                    normalized_text(&fast_normalized)
                )
            });
            continue;
        };
        for (x, (&f, r)) in fast_values.iter().zip(&exact_normalized).enumerate() {
            tally.check(NORMALIZED, within(f, r, bound_norm), || {
                format!(
                    "{case} variable {v} value {x} after normalize: observed {}, expected within {bound_norm} * 2^-52 of {r}",
                    text(f)
                )
            });
            if infinite {
                tally.check(INFINITE, !f.is_infinite(), || {
                    format!(
                        "{case} variable {v} value {x} after normalize: observed {}, expected a value that is not infinite",
                        text(f)
                    )
                });
            }
        }
    }
    Ok(())
}

/// The count of the checks of the row `ZERO_SUM` on the trees of the seeds 0 to 199 with zero entries: 30 of these trees have the total 0 over all assignments, and they hold 178 variables.
const ZERO_SUM_CHECKS: usize = 178;

/// The checks of `compare` on the trees of the seeds 0 to 199, with no zero entry and then with zero entries, on a new pool of `pool` threads. Before them, the checks of `check_configuration` for `config` and `pool`, and the thread count that a job on the pool of the runs reads, against the pool thread count of `configuration(config)`. On the trees with zero entries, the count of the checks of the row `ZERO_SUM` against `ZERO_SUM_CHECKS`. It prints one line of `Greatest` for each of the two families.
async fn trees(config: &str, pool: usize) -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(pool)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        check_configuration(&mut failures, config, pool)
            .await
            .with_context(|| format!("trees {config}: the checks of the runtime and the pool"))?;
        let (_, _, threads) = configuration(config)?;
        let observed = timeout(
            LIMIT,
            executor.submit(tokio_rayon::rayon::current_num_threads),
        )
        .await
        .with_context(|| {
            format!("{config}: a job on the pool of the runs has no end within {LIMIT:?}")
        })?;
        failures.same(
            &format!("{config} thread count of the pool of the runs"),
            &observed,
            &threads,
        );
        for zeros in [false, true] {
            let mut tally = Tally::default();
            let mut greatest = Greatest::default();
            let name = if zeros { "family Z" } else { "family T" };
            let rows = Rows {
                zeros,
                infinite: false,
            };
            for seed in 0..200u64 {
                let model = generated_tree(seed, zeros);
                let case = format!("{} seed {seed} {config}", model.name);
                compare(&mut tally, &mut greatest, &executor, &case, &model, rows).await?;
            }
            greatest.print(&format!("{name} {config}"));
            if zeros {
                failures.same(
                    &format!("{name} {config} {ZERO_SUM}: count of the checks"),
                    &tally.checked(ZERO_SUM),
                    &ZERO_SUM_CHECKS,
                );
            }
            tally.report(&mut failures, &format!("{name} {config}"));
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

configurations!(
    generated_trees_agree_ct1,
    generated_trees_agree_ct4,
    generated_trees_agree_mt4,
    |config, pool| trees(config, pool).await
);

#[tokio::test(flavor = "current_thread")]
async fn generated_chains_agree() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let mut tally = Tally::default();
        let mut greatest = Greatest::default();
        let rows = Rows {
            zeros: false,
            infinite: true,
        };
        for n in [2, 4, 8, 16, 32, 64, 128, 256] {
            let model = generated_chain(n);
            let case = format!("{} n={n}", model.name);
            compare(&mut tally, &mut greatest, &executor, &case, &model, rows).await?;
        }
        greatest.print("family K");
        tally.report(&mut failures, "family K");
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn pool_size_keeps_the_bits() -> anyhow::Result<()> {
    let one = Arc::new(Executor::with_num_threads(1)?);
    let four = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        failures.same(
            "thread count of the first pool",
            &one.submit(tokio_rayon::rayon::current_num_threads).await,
            &1,
        );
        failures.same(
            "thread count of the second pool",
            &four.submit(tokio_rayon::rayon::current_num_threads).await,
            &4,
        );
        for seed in 0..50u64 {
            let model = generated_tree(seed, false);
            let graph = model.graph(lift)?;
            let case = format!("{} seed {seed}", model.name);
            let on_one = beliefs(&format!("{case} on a pool of 1 thread"), &one, &graph).await?;
            let on_four = beliefs(&format!("{case} on a pool of 4 threads"), &four, &graph).await?;
            let bits = |beliefs: &[Vec<f64>]| -> Vec<Vec<u64>> {
                beliefs
                    .iter()
                    .map(|belief| belief.iter().map(|value| value.to_bits()).collect())
                    .collect()
            };
            failures.same(
                &format!(
                    "{case}: bits of the f64 beliefs on a pool of 4 threads, against a pool of 1 thread"
                ),
                &bits(&on_four),
                &bits(&on_one),
            );
            let not_finite = on_one
                .iter()
                .chain(&on_four)
                .flatten()
                .filter(|value| !value.is_finite())
                .count();
            failures.same(
                &format!(
                    "{case}: count of the f64 belief entries that are not finite, on the two pools"
                ),
                &not_finite,
                &0,
            );
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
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

#[tokio::test(flavor = "current_thread")]
async fn exact_run_is_the_brute_force_marginal() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        for seed in 0..20u64 {
            let model = generated_tree(seed, false);
            let graph = model.graph(Exact::clone)?;
            let case = format!("{} seed {seed} on Exact", model.name);
            let observed = beliefs(&case, &executor, &graph).await?;
            failures.same(
                &format!("{case} belief count"),
                &observed.len(),
                &model.cardinalities.len(),
            );
            for v in 0..model.cardinalities.len() {
                let brute = brute_force_marginal(&graph, var(&graph, v)?)?;
                failures.entries(
                    &format!("{case} belief of variable {v}, against brute_force_marginal"),
                    observed.get(v).map(Vec::as_slice),
                    &brute,
                );
            }
        }
        Ok(())
    }
    .await;
    failures.finish_after(early)
}
