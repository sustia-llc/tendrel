//! The functions of the benches `cells` and `rules`, whose files this test includes as modules: what `timed` returns and passes on for a function that returns the times 1, 2 and 4, the panic of `timed` for a measurement whose `pool_calls` is 0, 1 or 3, the 14 groups, names and cells of the bench `cells`, and the input of each of the six cases of the bench `rules`, whose incoming messages are compared by bits with those of `run_normalized`.

#[allow(dead_code)]
#[path = "../benches/cells.rs"]
mod cells;
#[allow(dead_code)]
#[path = "../benches/rules.rs"]
mod rules;

use std::fmt::Debug;
use std::panic::catch_unwind;
use std::sync::Arc;
use std::time::Duration;

use anyhow::Context;
use tendrel_bench::{
    Carrier, Cell, DEFAULT_WARMUPS, Drive, Family, Flavor, Kind, Measurement, read_hmm_cell,
    uniform_star,
};
use tendrel_engine::{Executor, Outcome, StaticScheduler, run_normalized};
use tendrel_graph::{FactorGraph, MessageId};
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

    /// When `early` is `Err`, adds one mismatch with the text `an early error` and the chain of the error. Then it returns the value of `finish`.
    fn finish_after(mut self, early: anyhow::Result<()>) -> anyhow::Result<()> {
        if let Err(error) = early {
            println!("OBS an early error: {error:#}");
            self.0.push(format!("an early error: {error:#}"));
        }
        self.finish()
    }
}

/// The cell of the bench `cells` of `family`, `size`, `c`, `kind` and `pool`: on `f64` with `spawned` and a multi-thread runtime of 2 workers.
fn cell(family: Family, size: usize, c: usize, kind: Kind, pool: usize) -> Cell {
    Cell {
        family,
        size,
        c,
        carrier: Carrier::F64,
        kind,
        drive: Drive::Spawned,
        flavor: Flavor::MultiThread,
        workers: 2,
        pool,
    }
}

/// The measurement with the times 1, 2 and 4 and with `pool_calls`. Its counts of the graph and of the messages are 0.
fn measurement(pool_calls: usize) -> Measurement {
    Measurement {
        warmups: DEFAULT_WARMUPS,
        variables: 0,
        levels: 0,
        messages: 0,
        pool_calls,
        rule_calls: 0,
        times_ns: vec![1, 2, 4],
        min_ns: 1,
        median_ns: 2,
        max_ns: 4,
    }
}

#[test]
fn timed_sums_the_times_of_the_asked_samples() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let cell = cell(Family::Tree, 9, 2, Kind::UpdateNormalized, 1);
    let rows = [
        (3, Duration::from_nanos(7), vec![(cell, DEFAULT_WARMUPS, 3)]),
        (0, Duration::ZERO, vec![]),
    ];
    for (iters, sum, calls) in rows {
        let mut seen: Vec<(Cell, usize, usize)> = Vec::new();
        let observed = cells::timed("a cell", &cell, iters, |cell, warmups, samples| {
            seen.push((*cell, warmups, samples));
            Ok(measurement(2))
        });
        failures.same(
            &format!("timed of {iters} iteration(s) with the times 1, 2 and 4"),
            &observed,
            &sum,
        );
        failures.same(
            &format!("the calls (cell, warmups, samples) of timed of {iters} iteration(s)"),
            &seen,
            &calls,
        );
    }
    failures.finish()
}

#[test]
fn timed_panics_when_the_pool_calls_are_not_two() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let cell = cell(Family::Tree, 9, 2, Kind::UpdateNormalized, 1);
    for pool_calls in [0, 1, 3] {
        let observed = catch_unwind(|| {
            cells::timed("tree-d9-c2-pool1", &cell, 3, |_, _, _| {
                Ok(measurement(pool_calls))
            })
        })
        .map_err(|payload| payload.downcast_ref::<String>().cloned());
        failures.same(
            &format!(
                "timed of a measurement with pool_calls {pool_calls}, the text of the panic as Err"
            ),
            &observed,
            &Err(Some(format!(
                "the cell tree-d9-c2-pool1 has a measurement with pool_calls {pool_calls}, expected 2"
            ))),
        );
    }
    failures.finish()
}

#[test]
fn the_bench_cells_has_its_fourteen_cells() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let hmm = |t, k, pool| cell(Family::Hmm, t, k, Kind::RunNormalized, pool);
    let update = |pool| cell(Family::Tree, 9, 2, Kind::UpdateNormalized, pool);
    let expected = [
        ("hmm", "K4-T1024-pool1", hmm(1024, 4, 1)),
        ("hmm", "K4-T1024-pool22", hmm(1024, 4, 22)),
        ("hmm", "K4-T4096-pool1", hmm(4096, 4, 1)),
        ("hmm", "K4-T4096-pool22", hmm(4096, 4, 22)),
        ("hmm", "K4-T16384-pool1", hmm(16384, 4, 1)),
        ("hmm", "K4-T16384-pool22", hmm(16384, 4, 22)),
        ("hmm", "K16-T1024-pool1", hmm(1024, 16, 1)),
        ("hmm", "K16-T1024-pool22", hmm(1024, 16, 22)),
        ("hmm", "K16-T4096-pool1", hmm(4096, 16, 1)),
        ("hmm", "K16-T4096-pool22", hmm(4096, 16, 22)),
        ("hmm", "K16-T16384-pool1", hmm(16384, 16, 1)),
        ("hmm", "K16-T16384-pool22", hmm(16384, 16, 22)),
        ("update", "tree-d9-c2-pool1", update(1)),
        ("update", "tree-d9-c2-pool22", update(22)),
    ];
    let observed = cells::cells();
    failures.same("the count of the cells", &observed.len(), &14);
    for (group, name, cell) in expected {
        let listed: Vec<Cell> = observed
            .iter()
            .filter(|(of, named, _)| *of == group && named == name)
            .map(|(_, _, cell)| *cell)
            .collect();
        failures.same(
            &format!("the cells of the name {group}/{name}"),
            &listed,
            &vec![cell],
        );
    }
    failures.finish()
}

/// The outcome of `run_normalized` on `graph` with the static scheduler, from `block_on` of a new current-thread runtime, on a new pool of 4 threads.
fn normalized_outcome(graph: &FactorGraph<f64>) -> anyhow::Result<Outcome<f64>> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let runtime = Builder::new_current_thread().build()?;
    Ok(runtime.block_on(run_normalized(
        executor,
        Arc::new(graph.clone()),
        StaticScheduler,
        CancellationToken::new(),
    ))?)
}

/// The bits of each entry of `message`.
fn bits(message: &[f64]) -> Vec<u64> {
    message.iter().map(|entry| entry.to_bits()).collect()
}

/// Adds the mismatches of `input`: one when its graph is not `graph`, one when the positions of its variable and its factor are not `positions`, one when the count of its incoming messages is not the length of `ids`, and one with the count of the incoming messages that have not the bits of the message of `run_normalized` on `graph` at the same position of `ids`, with the first such one.
fn check_input(
    failures: &mut Failures,
    what: &str,
    input: &rules::Input,
    graph: &FactorGraph<f64>,
    positions: (usize, usize),
    ids: &[MessageId],
) -> anyhow::Result<()> {
    failures.same(
        &format!("{what}, whether the graph is the one of the case"),
        &(input.graph == graph),
        &true,
    );
    failures.same(
        &format!("{what}, the positions of the variable and the factor"),
        &(input.variable.index(), input.factor.index()),
        &positions,
    );
    failures.same(
        &format!("{what}, the count of the incoming messages"),
        &input.incoming.len(),
        &ids.len(),
    );
    let outcome = normalized_outcome(graph).with_context(|| format!("{what}: run_normalized"))?;
    let mut off: Vec<String> = Vec::new();
    for (&id, &message) in ids.iter().zip(input.incoming) {
        let expected = outcome.message(id);
        if expected.map(bits) != Some(bits(message)) {
            off.push(format!(
                "the message {id}: observed {message:?}, expected {expected:?}"
            ));
        }
    }
    failures.same(
        &format!("{what}, the count of the messages off by bits, with the first one"),
        &(off.len(), off.first()),
        &(0, None),
    );
    Ok(())
}

#[test]
fn the_inputs_of_the_bench_rules_are_those_of_run_normalized() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let early = check_inputs(&mut failures);
    failures.finish_after(early)
}

/// Runs `check_input` on the input of each of the six cases of the bench `rules`, and adds one mismatch for a star whose count of expected messages is not that of the case. It is `Err` at the first case whose graph or whose run returns an error.
fn check_inputs(failures: &mut Failures) -> anyhow::Result<()> {
    for (name, n, input, skipped) in [
        ("n257", 257, rules::star_message(257), 1),
        ("n513", 513, rules::star_message(513), 1),
        ("n1025", 1025, rules::star_message(1025), 1),
        ("belief n1025", 1025, rules::star_belief(1025), 0),
    ] {
        let graph = uniform_star(n, 2, &0.5)?;
        let variable = graph
            .variables()
            .next()
            .context("the star has no variable")?;
        let ids: Vec<MessageId> = graph
            .factors()
            .skip(skipped)
            .map(|factor| MessageId::FactorToVariable { factor, variable })
            .collect();
        failures.same(
            &format!("star {name}, the count of the expected messages"),
            &ids.len(),
            &(n - 1 - skipped),
        );
        check_input(
            failures,
            &format!("star {name}"),
            &input,
            &graph,
            (0, 0),
            &ids,
        )?;
    }
    for k in [4, 16] {
        let data = read_hmm_cell(k, 1024)?;
        let graph = data.model.to_graph(&data.symbols)?;
        let variable = graph.variables().next().context("the hmm has no step")?;
        let factor = graph
            .factors()
            .nth(1)
            .context("the hmm has no transition")?;
        check_input(
            failures,
            &format!("hmm k{k}"),
            &rules::hmm_message(k),
            &graph,
            (1, 1),
            &[MessageId::VariableToFactor { variable, factor }],
        )?;
    }
    Ok(())
}
