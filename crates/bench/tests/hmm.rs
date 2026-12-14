//! `measure` on the hidden Markov model of `Family::Hmm` with `T` of 8 and `K` of 4: the counts of a measurement of `run_normalized` and of `build_run_normalized`, with `spawned` and with `direct`, at pool 1 and at pool 2, whose beliefs `measure` checks against the posterior file within `HMM_BOUND`; the error of `measure` for a cell of the family with `run`, with `update`, with the carrier `exact`, with the size 0, and with a size or a `c` that has no file; and the counts of `build_run_normalized` on `uniform_chain(8, 2)` and `uniform_tree(3, 2)` against those of `run_normalized`.

use std::fmt::Debug;
use std::path::Path;

use tendrel_bench::{
    BenchError, Carrier, Cell, Drive, Family, Flavor, HMM_DATA, Kind, Measurement, measure,
};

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

/// The counts (variables, levels, messages, pool_calls) of a measurement, or the `Debug` text of the error.
fn counts(
    observed: Result<Measurement, BenchError>,
) -> Result<(usize, usize, usize, usize), String> {
    observed
        .map(|m| (m.variables, m.levels, m.messages, m.pool_calls))
        .map_err(|error| format!("Err({error:?})"))
}

/// The hand counts (variables, levels, messages, pool_calls) of a run with `levels` levels, where pool_calls is levels + 2.
const fn hand(variables: usize, levels: usize, messages: usize) -> (usize, usize, usize, usize) {
    (variables, levels, messages, levels + 2)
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
                        "hmm T 8, K 4, {kind}, {drive}, pool {pool}: the counts (variables, levels, messages, pool_calls = levels + 2) of a measurement whose beliefs are within HMM_BOUND of the posterior file"
                    ),
                    &counts(measure(&cell(Family::Hmm, 8, 4, kind, drive, pool), 1, 2)),
                    &Ok(hand(8, 16, 46)),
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
        let observed = match measure(&cell, 0, 1) {
            Err(BenchError::HmmRead { path, source }) => {
                Some((path, source.kind() == std::io::ErrorKind::NotFound))
            }
            _ => None,
        };
        failures.same(
            &format!("{what}: HmmRead with the path and whether the source is NotFound"),
            &observed,
            &Some((Path::new(HMM_DATA).join(name), true)),
        );
    }
    failures.finish()
}

#[test]
fn build_run_normalized_gives_the_counts_of_run_normalized() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let models = [
        (Family::Chain, 8, hand(8, 14, 28)),
        (Family::Tree, 3, hand(15, 12, 56)),
    ];
    for (family, size, expected) in models {
        for drive in [Drive::Spawned, Drive::Direct] {
            for kind in [Kind::RunNormalized, Kind::BuildRunNormalized] {
                failures.same(
                    &format!(
                        "uniform_{family}({size}, 2), {kind}, {drive}, pool 2: the counts (variables, levels, messages, pool_calls = levels + 2) of a measurement whose beliefs hold the hand value"
                    ),
                    &counts(measure(&cell(family, size, 2, kind, drive, 2), 1, 2)),
                    &Ok(expected),
                );
            }
        }
    }
    failures.finish()
}
