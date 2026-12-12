//! The three uniform models and `measure` against values written by hand: the counts of `uniform_chain(8, 2)`, `uniform_tree(3, 2)` and `uniform_star(9, 2)` with the widths of the levels of the tree, each message entry and each belief entry of `run` and of `run_normalized` on `f64` and on `Exact`, the results of `run_normalized` on `uniform_star(n, 2)` for `n` of 1075, 1076 and 1077, the measurement of one cell, and the error of `measure` for a cell with pool 0, with `c` of 3, with a worker count that its flavor rejects, and with 0 samples, and `write_grid` on the rows [a valid cell, a cell with pool 0, a valid cell], which returns the error of the second row after the header line and the line of the first row, and on no rows, which writes the header line only. An `f64` value is compared by its bits.

use std::fmt::Debug;
use std::sync::Arc;

use anyhow::Context;
use tendrel_bench::{
    BenchError, COLUMNS, Carrier, Cell, Drive, Family, Flavor, Kind, Row, measure, uniform_chain,
    uniform_star, uniform_tree, write_grid,
};
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{EngineError, Executor, Outcome, StaticScheduler, run, run_normalized};
use tendrel_graph::{FactorGraph, levels};
use tokio::runtime::Builder;
use tokio_util::sync::CancellationToken;

/// The thread count of the pool of each run of `one_run`.
const POOL: usize = 4;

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

    /// Adds one mismatch when `holds` is false, with the `Debug` text of `observed` and the text `expected`.
    fn holds<T: Debug>(&mut self, what: &str, observed: &T, holds: bool, expected: &str) {
        println!("OBS {what}: {observed:?}");
        if !holds {
            self.0.push(format!(
                "{what}: observed {observed:?}, expected {expected}"
            ));
        }
    }
}

/// The text of an `f64` value with its bits. Two values have one text exactly when they have the same bits.
fn f64_text(value: &f64) -> String {
    format!("{value:e} (bits {:#x})", value.to_bits())
}

/// The text of an `Exact` value. Two values have one text exactly when they are `==`.
fn exact_text(value: &Exact) -> String {
    value.to_string()
}

/// The value of `1 / c` on `f64`.
fn f64_unit(c: usize) -> f64 {
    1.0 / c as f64
}

/// The rational `1 / c`. It panics for `c` of 0.
fn exact_unit(c: usize) -> Exact {
    Exact::new(1.into(), c.into())
}

/// One call of `run` or of `run_normalized` on `graph` with the static scheduler, from `block_on` of a new current-thread runtime, on a new pool of `POOL` threads: the result of the call, and the growth of `Executor::submitted()` over it.
fn one_run<P: ProbCarrier + 'static>(
    kind: Kind,
    graph: &Arc<FactorGraph<P>>,
) -> anyhow::Result<(Result<Outcome<P>, EngineError>, usize)> {
    let executor = Arc::new(Executor::with_num_threads(POOL)?);
    let runtime = Builder::new_current_thread().build()?;
    let before = executor.submitted();
    let result = runtime.block_on(async {
        match kind {
            Kind::Run => {
                run(
                    Arc::clone(&executor),
                    Arc::clone(graph),
                    StaticScheduler,
                    CancellationToken::new(),
                )
                .await
            }
            Kind::RunNormalized => {
                run_normalized(
                    Arc::clone(&executor),
                    Arc::clone(graph),
                    StaticScheduler,
                    CancellationToken::new(),
                )
                .await
            }
        }
    });
    Ok((result, executor.submitted() - before))
}

/// The counts of a model, and of one run of it.
#[derive(Debug, PartialEq)]
struct Counts {
    variables: usize,
    factors: usize,
    pairs: usize,
    schedule_messages: usize,
    run_messages: usize,
    levels: usize,
    pool_calls: usize,
}

/// The observed counts of `graph`: its variables, its factors, the pairs of a factor and a variable of its scope, the messages and the levels of `levels(graph)`, and the messages and the pool calls of one `run`.
fn counts(name: &str, graph: FactorGraph<f64>) -> anyhow::Result<Counts> {
    let graph = Arc::new(graph);
    let schedule = levels(&graph).with_context(|| format!("{name}: levels"))?;
    let (result, pool_calls) = one_run(Kind::Run, &graph)?;
    let outcome = result.with_context(|| format!("{name}: run"))?;
    Ok(Counts {
        variables: graph.cardinalities().len(),
        factors: graph.factor_count(),
        pairs: graph.scopes().map(|(_, scope)| scope.len()).sum(),
        schedule_messages: schedule.message_count(),
        run_messages: outcome.message_count(),
        levels: schedule.levels().len(),
        pool_calls,
    })
}

#[test]
fn uniform_models_have_the_hand_counts() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let u = 0.5_f64;
    failures.same(
        "uniform_chain(8, 2) counts",
        &counts("uniform_chain(8, 2)", uniform_chain(8, 2, &u)?)?,
        &Counts {
            variables: 8,
            factors: 7,
            pairs: 14,
            schedule_messages: 28,
            run_messages: 28,
            levels: 14,
            pool_calls: 37,
        },
    );
    failures.same(
        "uniform_tree(3, 2) counts",
        &counts("uniform_tree(3, 2)", uniform_tree(3, 2, &u)?)?,
        &Counts {
            variables: 15,
            factors: 14,
            pairs: 28,
            schedule_messages: 56,
            run_messages: 56,
            levels: 12,
            pool_calls: 72,
        },
    );
    failures.same(
        "uniform_star(9, 2) counts",
        &counts("uniform_star(9, 2)", uniform_star(9, 2, &u)?)?,
        &Counts {
            variables: 9,
            factors: 8,
            pairs: 16,
            schedule_messages: 32,
            run_messages: 32,
            levels: 4,
            pool_calls: 42,
        },
    );
    let tree = uniform_tree(3, 2, &u)?;
    let widths: Vec<usize> = levels(&tree)?.levels().iter().map(Vec::len).collect();
    failures.same(
        "uniform_tree(3, 2) widths of the levels",
        &widths,
        &vec![8, 8, 4, 4, 2, 2, 2, 2, 4, 4, 8, 8],
    );
    failures.finish()
}

/// Adds the mismatches of one run of `kind` on `graph`, whose variables have the cardinality `c`: one when the run is an `Err`, one when the count of the beliefs is not the count of the variables, and one with the count of the beliefs and of the messages of `levels(graph)` that are not `c` entries with the text of `hand`, with the first such one.
fn check_values<P: ProbCarrier + 'static>(
    failures: &mut Failures,
    what: &str,
    kind: Kind,
    graph: FactorGraph<P>,
    c: usize,
    hand: &P,
    text: fn(&P) -> String,
) -> anyhow::Result<()> {
    let graph = Arc::new(graph);
    let (result, _) = one_run(kind, &graph)?;
    let outcome = match result {
        Ok(outcome) => outcome,
        Err(error) => {
            failures.same(
                &format!("{what} result"),
                &format!("Err({error:?})"),
                &"Ok".to_owned(),
            );
            return Ok(());
        }
    };
    let expected = vec![text(hand); c];
    failures.same(
        &format!("{what} belief count"),
        &outcome.beliefs().len(),
        &graph.cardinalities().len(),
    );
    let mut off: Vec<String> = Vec::new();
    for (variable, belief) in outcome.beliefs().iter().enumerate() {
        let observed: Vec<String> = belief.iter().map(text).collect();
        if observed != expected {
            off.push(format!(
                "the belief of variable {variable}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }
    let schedule = levels(&graph).with_context(|| format!("{what}: levels"))?;
    for &id in schedule.levels().iter().flatten() {
        let observed: Option<Vec<String>> = outcome
            .message(id)
            .map(|entries| entries.iter().map(text).collect());
        if observed.as_ref() != Some(&expected) {
            off.push(format!(
                "the message {id}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }
    failures.same(
        &format!(
            "{what} count of the beliefs and the messages off the hand value, with the first one"
        ),
        &(off.len(), off.first()),
        &(0, None),
    );
    Ok(())
}

/// Adds the mismatches of `check_values` on the carrier `P` for `run` and `run_normalized` on `uniform_chain(64, 2)` and on `uniform_tree(4, 4)`, and for `run` on `uniform_star(33, 2)`. The hand value is the one of the carrier for `run` and `unit(c)` for `run_normalized`.
fn check_carrier<P: ProbCarrier + 'static>(
    failures: &mut Failures,
    carrier: &str,
    unit: fn(usize) -> P,
    text: fn(&P) -> String,
) -> anyhow::Result<()> {
    let one = <P as Semiring>::one();
    let runs = [
        (
            "run of uniform_chain(64, 2)",
            Kind::Run,
            uniform_chain(64, 2, &unit(2))?,
            2,
            one.clone(),
        ),
        (
            "run_normalized of uniform_chain(64, 2)",
            Kind::RunNormalized,
            uniform_chain(64, 2, &unit(2))?,
            2,
            unit(2),
        ),
        (
            "run of uniform_tree(4, 4)",
            Kind::Run,
            uniform_tree(4, 4, &unit(4))?,
            4,
            one.clone(),
        ),
        (
            "run_normalized of uniform_tree(4, 4)",
            Kind::RunNormalized,
            uniform_tree(4, 4, &unit(4))?,
            4,
            unit(4),
        ),
        (
            "run of uniform_star(33, 2)",
            Kind::Run,
            uniform_star(33, 2, &unit(2))?,
            2,
            one,
        ),
    ];
    for (what, kind, graph, c, hand) in runs {
        check_values(
            failures,
            &format!("{what} on {carrier},"),
            kind,
            graph,
            c,
            &hand,
            text,
        )?;
    }
    Ok(())
}

#[test]
fn uniform_runs_give_the_hand_values() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    check_carrier::<f64>(&mut failures, "f64", f64_unit, f64_text)?;
    check_carrier::<Exact>(&mut failures, "Exact", exact_unit, exact_text)?;
    failures.finish()
}

/// What one run gave: for an `Ok`, the count of the beliefs, the count of those that are not the hand belief, and the first such one; for an `Err`, the `Debug` text of the error.
#[derive(Debug, PartialEq)]
enum Seen {
    Beliefs {
        count: usize,
        off: usize,
        first_off: Option<String>,
    },
    Error(String),
}

/// The `Seen` value of one run of `kind` on `graph`, where the hand belief of each variable is `hand`.
fn seen<P: ProbCarrier + 'static>(
    kind: Kind,
    graph: FactorGraph<P>,
    hand: &[P],
    text: fn(&P) -> String,
) -> anyhow::Result<Seen> {
    let (result, _) = one_run(kind, &Arc::new(graph))?;
    Ok(match result {
        Err(error) => Seen::Error(format!("{error:?}")),
        Ok(outcome) => {
            let expected: Vec<String> = hand.iter().map(text).collect();
            let off: Vec<String> = outcome
                .beliefs()
                .iter()
                .enumerate()
                .filter_map(|(variable, belief)| {
                    let observed: Vec<String> = belief.iter().map(text).collect();
                    (observed != expected).then(|| {
                        format!("the belief of variable {variable}: observed {observed:?}, expected {expected:?}")
                    })
                })
                .collect();
            Seen::Beliefs {
                count: outcome.beliefs().len(),
                off: off.len(),
                first_off: off.into_iter().next(),
            }
        }
    })
}

/// The `Seen` value of a run that gave `count` beliefs, each one the hand belief.
fn all_hand(count: usize) -> Seen {
    Seen::Beliefs {
        count,
        off: 0,
        first_off: None,
    }
}

#[test]
fn star_underflows_under_run_normalized() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let rows = [
        (1075, all_hand(1075)),
        (
            1076,
            Seen::Error("Rule { job: Belief(VarId(0)), source: ZeroSum }".to_owned()),
        ),
        (
            1077,
            Seen::Error(
                "Rule { job: Message(VariableToFactor { variable: VarId(0), factor: FactorId(0) }), source: ZeroSum }"
                    .to_owned(),
            ),
        ),
    ];
    for (n, expected) in rows {
        failures.same(
            &format!("run_normalized of uniform_star({n}, 2) on f64, hand belief [0.5, 0.5]"),
            &seen(
                Kind::RunNormalized,
                uniform_star(n, 2, &0.5_f64)?,
                &[0.5, 0.5],
                f64_text,
            )?,
            &expected,
        );
    }
    failures.same(
        "run_normalized of uniform_star(1077, 2) on Exact, hand belief [1/2, 1/2]",
        &seen(
            Kind::RunNormalized,
            uniform_star(1077, 2, &exact_unit(2))?,
            &[exact_unit(2), exact_unit(2)],
            exact_text,
        )?,
        &all_hand(1077),
    );
    failures.same(
        "run of uniform_star(1077, 2) on f64, hand belief [1.0, 1.0]",
        &seen(
            Kind::Run,
            uniform_star(1077, 2, &0.5_f64)?,
            &[1.0, 1.0],
            f64_text,
        )?,
        &all_hand(1077),
    );
    failures.finish()
}

#[test]
fn a_cell_returns_its_samples() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let cell = Cell {
        family: Family::Tree,
        size: 3,
        c: 2,
        carrier: Carrier::F64,
        kind: Kind::RunNormalized,
        drive: Drive::Spawned,
        flavor: Flavor::MultiThread,
        workers: 2,
        pool: 2,
    };
    let measured = measure(&cell, 1, 3)?;
    failures.same(
        "uniform_tree(3, 2) at pool 2 with 1 warm-up call and 3 samples, count of the times",
        &measured.times_ns.len(),
        &3,
    );
    let mut ordered = measured.times_ns.clone();
    ordered.sort_unstable();
    failures.same(
        "min_ns against the 1st time in order",
        &Some(&measured.min_ns),
        &ordered.first(),
    );
    failures.same(
        "median_ns against the 2nd time in order",
        &Some(&measured.median_ns),
        &ordered.get(1),
    );
    failures.same(
        "max_ns against the last time in order",
        &Some(&measured.max_ns),
        &ordered.last(),
    );
    failures.same(
        "whether min_ns <= median_ns <= max_ns",
        &(measured.min_ns <= measured.median_ns && measured.median_ns <= measured.max_ns),
        &true,
    );
    failures.same(
        "the counts (variables, levels, messages, pool_calls)",
        &(
            measured.variables,
            measured.levels,
            measured.messages,
            measured.pool_calls,
        ),
        &(15, 12, 56, 72),
    );
    failures.finish()
}

#[test]
fn measure_rejects_a_bad_cell() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let good = Cell {
        family: Family::Chain,
        size: 4,
        c: 2,
        carrier: Carrier::F64,
        kind: Kind::Run,
        drive: Drive::Direct,
        flavor: Flavor::CurrentThread,
        workers: 1,
        pool: 1,
    };
    let observed = measure(&Cell { pool: 0, ..good }, 0, 1);
    failures.holds(
        "pool 0",
        &observed,
        matches!(observed, Err(BenchError::ZeroPool)),
        "Err(ZeroPool)",
    );
    let observed = measure(&Cell { c: 3, ..good }, 0, 1);
    failures.holds(
        "c 3",
        &observed,
        matches!(observed, Err(BenchError::Cardinality { c: 3 })),
        "Err(Cardinality { c: 3 })",
    );
    let observed = measure(&Cell { workers: 2, ..good }, 0, 1);
    failures.holds(
        "CurrentThread with workers 2",
        &observed,
        matches!(
            observed,
            Err(BenchError::Workers {
                flavor: Flavor::CurrentThread,
                workers: 2
            })
        ),
        "Err(Workers { flavor: CurrentThread, workers: 2 })",
    );
    let observed = measure(
        &Cell {
            flavor: Flavor::MultiThread,
            workers: 0,
            ..good
        },
        0,
        1,
    );
    failures.holds(
        "MultiThread with workers 0",
        &observed,
        matches!(
            observed,
            Err(BenchError::Workers {
                flavor: Flavor::MultiThread,
                workers: 0
            })
        ),
        "Err(Workers { flavor: MultiThread, workers: 0 })",
    );
    let observed = measure(&Cell { size: 1, ..good }, 0, 0);
    failures.holds(
        "0 samples on uniform_chain of size 1, whose graph is not built",
        &observed,
        matches!(observed, Err(BenchError::NoSamples)),
        "Err(NoSamples)",
    );
    failures.finish()
}

#[test]
fn a_grid_stops_at_its_first_failing_row() -> anyhow::Result<()> {
    let mut failures = Failures::default();
    let header = COLUMNS.join("\t");
    let good = Row {
        cell: Cell {
            family: Family::Chain,
            size: 4,
            c: 2,
            carrier: Carrier::F64,
            kind: Kind::Run,
            drive: Drive::Direct,
            flavor: Flavor::CurrentThread,
            workers: 1,
            pool: 1,
        },
        warmups: 0,
        samples: 1,
    };
    let zero_pool = Row {
        cell: Cell {
            pool: 0,
            ..good.cell
        },
        ..good
    };
    let third = Row {
        cell: Cell {
            family: Family::Tree,
            size: 2,
            ..good.cell
        },
        ..good
    };
    let mut out: Vec<u8> = Vec::new();
    let observed = write_grid(&[good, zero_pool, third], &mut out);
    failures.holds(
        "rows [chain(4, 2) at pool 1, the same at pool 0, tree(2, 2) at pool 1]",
        &observed,
        matches!(
            &observed,
            Err(BenchError::Row { row, source })
                if *row == zero_pool && matches!(**source, BenchError::ZeroPool)
        ),
        "Err(Row { row: the row at pool 0, source: ZeroPool })",
    );
    let text = String::from_utf8(out)?;
    let lines: Vec<&str> = text.lines().collect();
    failures.same("count of the lines written", &lines.len(), &2);
    failures.same(
        "the first line",
        &lines.first().copied(),
        &Some(header.as_str()),
    );
    let data: Option<Vec<&str>> = lines.get(1).map(|line| line.split('\t').collect());
    let untimed = data.as_ref().map(|columns| {
        columns
            .iter()
            .enumerate()
            .filter(|(index, _)| !(12..15).contains(index))
            .map(|(_, column)| *column)
            .collect::<Vec<&str>>()
    });
    failures.same(
        "the second line, with the columns min_ns, median_ns and max_ns cut",
        &untimed,
        &Some(vec![
            "chain", "4", "4", "2", "f64", "run", "direct", "ct", "1", "1", "0", "1", "6", "12",
            "17",
        ]),
    );
    failures.same(
        "the count of the columns of the second line",
        &data.as_ref().map(Vec::len),
        &Some(18),
    );
    failures.same(
        "whether the text ends with a newline",
        &text.ends_with('\n'),
        &true,
    );
    let mut empty: Vec<u8> = Vec::new();
    let observed = write_grid(&[], &mut empty);
    failures.holds("no rows, result", &observed, observed.is_ok(), "Ok(())");
    failures.same(
        "no rows, text written",
        &String::from_utf8(empty)?,
        &format!("{header}\n"),
    );
    failures.finish()
}
