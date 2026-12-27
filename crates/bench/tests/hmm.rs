//! `measure` on the hidden Markov model of `Family::Hmm` with `T` of 8 and `K` of 4: the counts of a measurement of `run_normalized` and of `build_run_normalized`, with `spawned` and with `direct`, at pool 1 and at pool 2, whose beliefs `measure` checks against the posterior file within `HMM_BOUND`; the error of `measure` for a cell of the family with `run`, with `update`, with the carrier `exact`, with the size 0, and with a size or a `c` that has no file; the place of the check of the kind and the carrier among the checks of `measure`; and the counts of `build_run_normalized` on `uniform_chain(8, 2)`, `uniform_tree(3, 2)` and `uniform_star(9, 2)` against those of `run_normalized`. Further: `read_hmm_cell` on the cell `K 4, T 8` and on a `k` or a `t` that has no file; the text and the source of `BenchError::HmmModel`; the beliefs of `run_normalized` on `HmmModel::to_graph` over `Exact` for a model of two states and two symbols over the three symbols `[0, 1, 0]`, against values written by hand; the beliefs of the cell `K 4, T 8` over `Exact`, with each table entry the exact value of its `f64` entry, against the posterior file and against the beliefs over `f64`, within `HMM_BOUND`; and the rows that the helper `rows_outside_the_input_space` lists for a model of two states and no symbol.

use std::fmt::Debug;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use num_traits::ToPrimitive;
use tendrel_bench::{
    BenchError, Carrier, Cell, Drive, Family, Flavor, HMM_BOUND, HMM_DATA, Kind, Measurement,
    measure, read_hmm_cell,
};
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{Executor, StaticScheduler, run_normalized};
use tendrel_graph::{FactorGraph, HmmError, HmmModel};
use tokio::runtime::Builder;
use tokio_util::sync::CancellationToken;

/// The mismatches of one test. Each check prints one line `OBS` with the observed value.
#[derive(Default)]
struct Failures(Vec<String>);

impl Failures {
    /// Adds one mismatch when `observed` is not `==` to `expected`.
    fn same<T: PartialEq + Debug>(&mut self, what: &str, observed: &T, expected: &T) {
        println!("OBS {what}: {observed:?}");
        if observed != expected {
            self.0.push(format!(
                "{what}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }

    /// `Ok` with no mismatch, and `Err` with the count and the text of each mismatch in other cases.
    fn finish(self) -> anyhow::Result<()> {
        anyhow::ensure!(
            self.0.is_empty(),
            "{} mismatch(es):\n{}",
            self.0.len(),
            self.0.join("\n")
        );
        Ok(())
    }
}

/// The counts (variables, levels, messages, pool_calls, rule_calls) of a measurement, or the `Debug` text of the error.
fn counts(
    observed: Result<Measurement, BenchError>,
) -> Result<(usize, usize, usize, usize, usize), String> {
    observed
        .map(|m| {
            (
                m.variables,
                m.levels,
                m.messages,
                m.pool_calls,
                m.rule_calls,
            )
        })
        .map_err(|error| format!("Err({error:?})"))
}

/// The hand counts (variables, levels, messages, pool_calls, rule_calls) of a run, where pool_calls is 2: 1 job of the schedule and the index + 1 job of the levels and the beliefs.
const fn hand(
    variables: usize,
    levels: usize,
    messages: usize,
    rule_calls: usize,
) -> (usize, usize, usize, usize, usize) {
    (variables, levels, messages, 2, rule_calls)
}

/// For an `HmmRead`, its path and whether its source is `NotFound`, and the `Debug` text of each other result.
fn not_read<T: Debug>(observed: Result<T, BenchError>) -> Result<(PathBuf, bool), String> {
    match observed {
        Err(BenchError::HmmRead { path, source }) => {
            Ok((path, source.kind() == std::io::ErrorKind::NotFound))
        }
        other => Err(format!("{other:?}")),
    }
}

/// The cell of `family` with `size` and `c` on `f64`, with `kind`, `drive` and `pool`: on a multi-thread runtime of 2 workers with `spawned`, and on the current-thread runtime with `direct`.
fn cell(family: Family, size: usize, c: usize, kind: Kind, drive: Drive, pool: usize) -> Cell {
    let (flavor, workers) = match drive {
        Drive::Spawned => (Flavor::MultiThread, 2),
        Drive::Direct => (Flavor::CurrentThread, 1),
    };
    Cell {
        family,
        size,
        c,
        carrier: Carrier::F64,
        kind,
        drive,
        flavor,
        workers,
        pool,
    }
}

#[test]
fn hmm_cells_give_the_hand_counts() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    for kind in [Kind::RunNormalized, Kind::BuildRunNormalized] {
        for drive in [Drive::Spawned, Drive::Direct] {
            for pool in [1, 2] {
                failures.same(
                    &format!(
                        "hmm T 8, K 4, {kind}, {drive}, pool {pool}: the counts (variables, levels, messages, pool_calls = 1 job of the schedule and the index + 1 job of the levels and the beliefs, rule_calls = the 46 messages of the schedule + the 8 variables) of a measurement whose beliefs are within HMM_BOUND of the posterior file"
                    ),
                    &counts(measure(&cell(Family::Hmm, 8, 4, kind, drive, pool), 1, 2)),
                    // The graph has 23 pairs of a factor and a variable of its scope: 1 of the factor of `p0`, 2 of each of the 7 factors of `Tr` and 1 of each of the 8 factors of `Em`. The schedule holds 2 messages for each pair.
                    &Ok(hand(8, 16, 46, 46 + 8)),
                );
            }
        }
    }
    failures.finish()
}

#[test]
fn hmm_cells_reject_another_kind_or_carrier() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let good = cell(Family::Hmm, 8, 4, Kind::RunNormalized, Drive::Direct, 1);
    let rows = [
        (
            "Kind::Run",
            Cell {
                kind: Kind::Run,
                ..good
            },
            "Err(HmmCell { kind: Run, carrier: F64 })".to_owned(),
        ),
        (
            "Kind::Update",
            Cell {
                kind: Kind::Update,
                ..good
            },
            "Err(HmmCell { kind: Update, carrier: F64 })".to_owned(),
        ),
        (
            "Carrier::Exact",
            Cell {
                carrier: Carrier::Exact,
                ..good
            },
            "Err(HmmCell { kind: RunNormalized, carrier: Exact })".to_owned(),
        ),
        (
            "size 0",
            Cell { size: 0, ..good },
            "Err(Size { family: Hmm, size: 0, least: 1 })".to_owned(),
        ),
    ];
    for (what, cell, expected) in rows {
        failures.same(what, &counts(measure(&cell, 0, 1)), &Err(expected));
    }
    failures.finish()
}

#[test]
fn hmm_cells_name_a_file_that_is_not_read() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let good = cell(Family::Hmm, 8, 4, Kind::RunNormalized, Drive::Direct, 1);
    let rows = [
        ("T 5", Cell { size: 5, ..good }, "obs-K4-T5-s1.txt"),
        ("K 8", Cell { c: 8, ..good }, "model-K8-s1.txt"),
    ];
    for (what, cell, name) in rows {
        failures.same(
            &format!("{what}: HmmRead with the path and whether the source is NotFound"),
            &not_read(measure(&cell, 0, 1)),
            &Ok((Path::new(HMM_DATA).join(name), true)),
        );
    }
    failures.finish()
}

#[test]
fn hmm_cells_are_checked_after_the_counts_and_before_the_size_and_the_files() -> anyhow::Result<()>
{
    let mut failures = Failures::default();
    let run = Cell {
        kind: Kind::Run,
        ..cell(Family::Hmm, 8, 4, Kind::RunNormalized, Drive::Direct, 1)
    };
    let rows = [
        (
            "Kind::Run at pool 0",
            Cell { pool: 0, ..run },
            1,
            "Err(ZeroPool)",
        ),
        (
            "Kind::Run at c 3",
            Cell { c: 3, ..run },
            1,
            "Err(Cardinality { c: 3 })",
        ),
        (
            "Kind::Run on CurrentThread with workers 2",
            Cell { workers: 2, ..run },
            1,
            "Err(Workers { flavor: CurrentThread, workers: 2 })",
        ),
        ("Kind::Run with 0 samples", run, 0, "Err(NoSamples)"),
        (
            "Kind::Run at size 0",
            Cell { size: 0, ..run },
            1,
            "Err(HmmCell { kind: Run, carrier: F64 })",
        ),
        (
            "Kind::Run at T 5, which has no symbol file",
            Cell { size: 5, ..run },
            1,
            "Err(HmmCell { kind: Run, carrier: F64 })",
        ),
        (
            "Carrier::Exact at size 0",
            Cell {
                kind: Kind::RunNormalized,
                carrier: Carrier::Exact,
                size: 0,
                ..run
            },
            1,
            "Err(HmmCell { kind: RunNormalized, carrier: Exact })",
        ),
    ];
    for (what, cell, samples, expected) in rows {
        failures.same(
            what,
            &counts(measure(&cell, 0, samples)),
            &Err(expected.to_owned()),
        );
    }
    failures.finish()
}

/// The value `numer / denom`.
fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

/// The start vector, each row of the transition and each row of the emission of `model` that holds a negative entry, or whose sum differs from one by more than `slack`: the name of each one with its sum.
fn rows_outside_the_input_space(model: &HmmModel<Exact>, slack: &Exact) -> Vec<String> {
    let zero = <Exact as Semiring>::zero();
    let one = <Exact as Semiring>::one();
    let mut rows: Vec<(String, &[Exact])> = vec![("start".to_owned(), model.start())];
    let (states, symbols) = (model.states(), model.symbols());
    for i in 0..states {
        rows.push((
            format!("transition row {i}"),
            &model.transition()[i * states..(i + 1) * states],
        ));
    }
    for i in 0..states {
        rows.push((
            format!("emission row {i}"),
            &model.emission()[i * symbols..(i + 1) * symbols],
        ));
    }
    rows.into_iter()
        .filter_map(|(name, row)| {
            let sum: Exact = row.iter().sum();
            let distance = if sum >= one { &sum - &one } else { &one - &sum };
            (row.iter().any(|entry| *entry < zero) || distance > *slack)
                .then(|| format!("{name}: sum {sum}"))
        })
        .collect()
}

#[test]
fn a_model_of_no_symbol_has_each_emission_row_outside_the_input_space() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let model = HmmModel::new(2, 0, vec![q(1, 2); 2], vec![q(1, 2); 4], Vec::new())?;
    failures.same(
        "2 states and 0 symbols, each entry 1/2: the rows that hold a negative entry or do not sum to one",
        &rows_outside_the_input_space(&model, &q(0, 1)),
        &vec![
            "emission row 0: sum 0".to_owned(),
            "emission row 1: sum 0".to_owned(),
        ],
    );
    failures.finish()
}

/// The beliefs of one `run_normalized` of `graph` with the static scheduler, from `block_on` of a new current-thread runtime, on a new pool of 2 threads.
fn beliefs_of<P: ProbCarrier + 'static>(graph: FactorGraph<P>) -> anyhow::Result<Vec<Vec<P>>> {
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let runtime = Builder::new_current_thread().build()?;
    let outcome = runtime.block_on(run_normalized(
        executor,
        Arc::new(graph),
        StaticScheduler,
        CancellationToken::new(),
    ))?;
    Ok(outcome.beliefs().to_vec())
}

#[test]
fn to_graph_gives_the_smoothed_beliefs_on_exact() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let model = HmmModel::new(
        2,
        2,
        vec![q(3, 5), q(2, 5)],
        vec![q(7, 10), q(3, 10), q(1, 5), q(4, 5)],
        vec![q(9, 10), q(1, 10), q(3, 10), q(7, 10)],
    )?;
    failures.same(
        "the rows of the model that hold a negative entry or do not sum to one",
        &rows_outside_the_input_space(&model, &q(0, 1)),
        &vec![],
    );
    failures.same(
        "the beliefs of run_normalized on the graph of the symbols [0, 1, 0]",
        &beliefs_of(model.to_graph(&[0, 1, 0])?)?,
        &vec![
            vec![q(2079, 2911), q(832, 2911)],
            vec![q(804, 2911), q(2107, 2911)],
            vec![q(3213, 5822), q(2609, 5822)],
        ],
    );
    failures.finish()
}

/// The model of `model` over `Exact`, where each entry is the exact value of the `f64` entry. It returns an error for an entry that is a NaN or an infinity.
fn lifted(model: &HmmModel<f64>) -> anyhow::Result<HmmModel<Exact>> {
    let lift = |values: &[f64]| {
        values
            .iter()
            .map(|&value| {
                Exact::from_float(value)
                    .ok_or_else(|| anyhow::anyhow!("the entry {value:e} has no exact value"))
            })
            .collect::<anyhow::Result<Vec<Exact>>>()
    };
    Ok(HmmModel::new(
        model.states(),
        model.symbols(),
        lift(model.start())?,
        lift(model.transition())?,
        lift(model.emission())?,
    )?)
}

/// Each entry of `exact` whose `to_f64` is not within `HMM_BOUND` of the entry of `reference` at its position, or has no `to_f64` or no such entry: the position of the belief, the position of the entry, the `to_f64` and the entry of `reference`.
fn outside_the_bound(
    exact: &[Vec<Exact>],
    reference: &[Vec<f64>],
) -> Vec<(usize, usize, Option<f64>, Option<f64>)> {
    let mut outside = Vec::new();
    for (t, belief) in exact.iter().enumerate() {
        for (i, entry) in belief.iter().enumerate() {
            let value = entry.to_f64();
            let hand = reference.get(t).and_then(|row| row.get(i)).copied();
            let within = matches!((value, hand), (Some(a), Some(b)) if (a - b).abs() <= HMM_BOUND);
            if !within {
                outside.push((t, i, value, hand));
            }
        }
    }
    outside
}

#[test]
fn the_exact_run_at_k4_t8_is_within_the_bound() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let data = read_hmm_cell(4, 8)?;
    let model = lifted(&data.model)?;
    let slack = Exact::from_float(HMM_BOUND)
        .ok_or_else(|| anyhow::anyhow!("HMM_BOUND has no exact value"))?;
    failures.same(
        "the rows of the exact model that hold a negative entry or whose sum is not within HMM_BOUND of one",
        &rows_outside_the_input_space(&model, &slack),
        &vec![],
    );
    let exact = beliefs_of(model.to_graph(&data.symbols)?)?;
    let fast = beliefs_of(data.model.to_graph(&data.symbols)?)?;
    failures.same(
        "the lengths of the beliefs of the run over Exact",
        &exact.iter().map(Vec::len).collect::<Vec<usize>>(),
        &vec![4; 8],
    );
    failures.same(
        "the lengths of the beliefs of the run over f64",
        &fast.iter().map(Vec::len).collect::<Vec<usize>>(),
        &vec![4; 8],
    );
    failures.same(
        "(t, i, to_f64 of the exact entry, entry of the posterior file) of each entry not within HMM_BOUND",
        &outside_the_bound(&exact, &data.posteriors),
        &vec![],
    );
    failures.same(
        "(t, i, to_f64 of the exact entry, entry of the run over f64) of each entry not within HMM_BOUND",
        &outside_the_bound(&exact, &fast),
        &vec![],
    );
    failures.finish()
}

#[test]
fn read_hmm_cell_returns_the_cell_and_names_a_missing_file() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let data = read_hmm_cell(4, 8)?;
    let model = HmmModel::new(
        4,
        4,
        vec![
            0.32635809038671965,
            0.08446602777311031,
            0.3889598904618719,
            0.20021599137829815,
        ],
        vec![
            0.2944986850420229,
            0.13164348415099408,
            0.3166286752333293,
            0.25722915557365367,
            0.0726004818637741,
            0.16214950249835297,
            0.5025272668043295,
            0.2627227488335434,
            0.5826145138243286,
            0.1653185225247646,
            0.08170696354728901,
            0.1703600001036179,
            0.27960840362643763,
            0.2266237999055678,
            0.3321132733854838,
            0.16165452308251077,
        ],
        vec![
            0.3058193007491591,
            0.2548319220669785,
            0.2736665305622398,
            0.16568224662162256,
            0.20865136564493986,
            0.22573967479226026,
            0.19575851766329697,
            0.369850441899503,
            0.3558059204644982,
            0.3286235222071619,
            0.17066926091274218,
            0.14490129641559754,
            0.15270383557361644,
            0.08861217584433609,
            0.35330030224191866,
            0.4053836863401287,
        ],
    )?;
    failures.same("K 4, T 8: the model", &data.model, &model);
    failures.same(
        "K 4, T 8: the symbols",
        &data.symbols,
        &vec![1, 0, 2, 1, 1, 3, 0, 1],
    );
    failures.same(
        "K 4, T 8: the lengths of the posteriors",
        &data.posteriors.iter().map(Vec::len).collect::<Vec<usize>>(),
        &vec![4; 8],
    );
    failures.same(
        "K 4, T 8: the posterior of step 0",
        &data.posteriors.first(),
        &Some(&vec![
            0.3380493440354733,
            0.07991993248341141,
            0.5083558928873531,
            0.0736748305937622,
        ]),
    );
    failures.same(
        "K 4, T 8: the posterior of step 7",
        &data.posteriors.last(),
        &Some(&vec![
            0.4219766433226705,
            0.15626259148139934,
            0.34221041848231853,
            0.07955034671361161,
        ]),
    );
    let rows = [
        ("K 4, T 5", 4, 5, "obs-K4-T5-s1.txt"),
        ("K 8, T 8", 8, 8, "model-K8-s1.txt"),
        ("K 16, T 8", 16, 8, "obs-K16-T8-s1.txt"),
    ];
    for (what, k, t, name) in rows {
        failures.same(
            &format!("{what}: HmmRead with the path and whether the source is NotFound"),
            &not_read(read_hmm_cell(k, t)),
            &Ok((Path::new(HMM_DATA).join(name), true)),
        );
    }
    failures.finish()
}

#[test]
fn a_model_error_has_its_text_and_its_source() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let error = BenchError::from(HmmError::NoSymbols);
    failures.same(
        "the text of the error of HmmError::NoSymbols",
        &error.to_string(),
        &"the model of the cell was not built".to_owned(),
    );
    failures.same(
        "the text of its source",
        &std::error::Error::source(&error).map(ToString::to_string),
        &Some("the list of symbols is empty".to_owned()),
    );
    failures.same(
        "whether it is HmmModel with the source NoSymbols",
        &matches!(
            error,
            BenchError::HmmModel {
                source: HmmError::NoSymbols
            }
        ),
        &true,
    );
    failures.finish()
}

#[test]
fn build_run_normalized_gives_the_counts_of_run_normalized() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    // rule_calls is the messages of the schedule, 2 for each pair of a factor and a variable of its scope, + the variables: 14 pairs in the chain, 28 in the tree and 16 in the star.
    let models = [
        (Family::Chain, 8, hand(8, 14, 28, 28 + 8)),
        (Family::Tree, 3, hand(15, 12, 56, 56 + 15)),
        (Family::Star, 9, hand(9, 4, 32, 32 + 9)),
    ];
    for (family, size, expected) in models {
        for drive in [Drive::Spawned, Drive::Direct] {
            for kind in [Kind::RunNormalized, Kind::BuildRunNormalized] {
                failures.same(
                    &format!(
                        "uniform_{family}({size}, 2), {kind}, {drive}, pool 2: the counts (variables, levels, messages, pool_calls = 1 job of the schedule and the index + 1 job of the levels and the beliefs, rule_calls = messages of the schedule + variables) of a measurement whose beliefs hold the hand value"
                    ),
                    &counts(measure(&cell(family, size, 2, kind, drive, 2), 1, 2)),
                    &Ok(expected),
                );
            }
        }
    }
    failures.finish()
}
