//! The harness of the scaling measurements of the engine: the three models `uniform_chain`, `uniform_tree` and `uniform_star`, the type `Cell` of one measurement, `measure`, which times the runs of one cell with `Instant` and checks each belief of each run against its hand value, and `write_grid`, which measures the rows of a grid in order and writes the header `COLUMNS` and one line for each row.

use std::fmt;
use std::hint::black_box;
use std::io::{self, Write};
use std::iter::repeat_n;
use std::sync::Arc;
use std::time::{Duration, Instant};

use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{
    Engine, EngineError, Executor, ExecutorError, Outcome, StaticScheduler, run, run_normalized,
};
use tendrel_graph::{FactorGraph, GraphError, ScheduleError, levels};
use thiserror::Error;
use tokio::runtime::{Builder, Runtime};
use tokio::task::JoinError;
use tokio_util::sync::CancellationToken;

/// The count of the warm-up calls of a cell in each grid but `smoke`.
pub const DEFAULT_WARMUPS: usize = 2;

/// The count of the samples of a cell in each grid but `smoke`.
pub const DEFAULT_SAMPLES: usize = 15;

/// The columns of the header line of `write_grid`, in order.
pub const COLUMNS: [&str; 18] = [
    "family",
    "size",
    "variables",
    "c",
    "carrier",
    "kind",
    "drive",
    "flavor",
    "workers",
    "pool",
    "warmups",
    "samples",
    "min_ns",
    "median_ns",
    "max_ns",
    "levels",
    "messages",
    "pool_calls",
];

/// The family of a model: which of the three functions builds its graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Family {
    /// `uniform_chain`. The size is the count `n` of the variables.
    Chain,
    /// `uniform_tree`. The size is the depth `d`.
    Tree,
    /// `uniform_star`. The size is the count `n` of the variables.
    Star,
}

impl fmt::Display for Family {
    /// Writes `chain`, `tree` or `star`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Chain => "chain",
            Self::Tree => "tree",
            Self::Star => "star",
        })
    }
}

/// The carrier of the table entries of a cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Carrier {
    /// `f64`, where `u` is `1.0 / c as f64`.
    F64,
    /// `Exact`, where `u` is the rational `1 / c`.
    Exact,
}

impl fmt::Display for Carrier {
    /// Writes `f64` or `exact`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::F64 => "f64",
            Self::Exact => "exact",
        })
    }
}

/// The function of the engine that a call of a cell runs, with `StaticScheduler`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `run`. The hand value of each belief entry is the one of the carrier.
    Run,
    /// `run_normalized`. The hand value of each belief entry is `u`.
    RunNormalized,
}

impl fmt::Display for Kind {
    /// Writes `run` or `run_normalized`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Run => "run",
            Self::RunNormalized => "run_normalized",
        })
    }
}

/// The way in which a call of a cell polls the run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Drive {
    /// Inside `block_on`, the call awaits the handle of `Engine::spawn_run` or of `Engine::spawn_run_normalized`.
    Spawned,
    /// `block_on` polls the future of `run` or of `run_normalized`, with a new `CancellationToken`.
    Direct,
}

impl fmt::Display for Drive {
    /// Writes `spawned` or `direct`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Spawned => "spawned",
            Self::Direct => "direct",
        })
    }
}

/// The flavor of the tokio runtime of a cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flavor {
    /// `Builder::new_current_thread().build()`. The worker count of the cell is 1.
    CurrentThread,
    /// `Builder::new_multi_thread().worker_threads(workers).build()`, with the worker count of the cell.
    MultiThread,
}

impl fmt::Display for Flavor {
    /// Writes `ct` for the current-thread runtime and `mt` for the multi-thread runtime.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::CurrentThread => "ct",
            Self::MultiThread => "mt",
        })
    }
}

/// One cell of a grid: a model, a carrier, a function of the engine, and the runtime and the pool that run it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cell {
    /// The family of the model.
    pub family: Family,
    /// The size of the model: `n` for a chain or a star, and `d` for a tree.
    pub size: usize,
    /// The cardinality of each variable, a power of two. The table entry `u` is `1 / c`.
    pub c: usize,
    /// The carrier of the table entries.
    pub carrier: Carrier,
    /// The function of the engine that each call runs.
    pub kind: Kind,
    /// The way in which each call polls the run.
    pub drive: Drive,
    /// The flavor of the tokio runtime.
    pub flavor: Flavor,
    /// The worker count of the tokio runtime: 1 for `CurrentThread`, and 1 or more for `MultiThread`.
    pub workers: usize,
    /// The argument of `Executor::with_num_threads`. It is not 0.
    pub pool: usize,
}

/// One row of a grid: a cell with its count of warm-up calls and its count of samples, the arguments of one call of `measure`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Row {
    /// The cell that the row measures.
    pub cell: Cell,
    /// The count of the warm-up calls.
    pub warmups: usize,
    /// The count of the samples.
    pub samples: usize,
}

/// What `measure` returns for one cell: four counts and the time of each sample.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measurement {
    /// The count of the variables of the graph.
    pub variables: usize,
    /// The count of the levels of `levels(graph)`.
    pub levels: usize,
    /// `Outcome::message_count()` of the last sample.
    pub messages: usize,
    /// The growth of `Executor::submitted()` over the last sample.
    pub pool_calls: usize,
    /// The time of each sample in nanoseconds, in the order of the calls.
    pub times_ns: Vec<u128>,
    /// The least value of `times_ns`.
    pub min_ns: u128,
    /// The value at the position `(k - 1) / 2` of `times_ns` in increasing order, where `k` is the count of the samples and the division is that of integers. With 15 samples it is the 8th in order.
    pub median_ns: u128,
    /// The greatest value of `times_ns`.
    pub max_ns: u128,
}

/// The reason for which a model builds no graph, `measure` returns no measurement, or `write_grid` stops.
#[derive(Debug, Error)]
pub enum BenchError {
    /// The size `size` of a model of `family` is below `least`, the least size of that family.
    #[error("uniform_{family} has no model of size {size}: the least size is {least}")]
    Size {
        family: Family,
        size: usize,
        least: usize,
    },
    /// The variable count `2^(d+1) - 1` of `uniform_tree` overflows `usize`.
    #[error("the variable count of uniform_tree at depth {d} overflows usize")]
    VariableCount { d: usize },
    /// The table size `c * c` of a factor overflows `usize`.
    #[error("the table size {c} * {c} overflows usize")]
    TableSize { c: usize },
    /// `FactorGraph::new` rejected the factors of a model with the error `0`.
    #[error("the graph of the model was not built")]
    Graph(#[from] GraphError),
    /// The cardinality `c` of a cell is not a power of two.
    #[error("the cardinality {c} of the cell is not a power of two")]
    Cardinality { c: usize },
    /// The pool size of a cell is 0.
    #[error("the pool size of the cell is 0")]
    ZeroPool,
    /// The worker count `workers` of a cell is not 1 with the flavor `CurrentThread`, or is 0 with the flavor `MultiThread`.
    #[error("the flavor {flavor} takes no worker count of {workers}")]
    Workers { flavor: Flavor, workers: usize },
    /// The count of the samples of a call of `measure` is 0.
    #[error("the count of the samples is 0")]
    NoSamples,
    /// `levels` returned the error `0` for the graph of the cell.
    #[error("the graph of the cell has no schedule by levels")]
    Schedule(#[from] ScheduleError),
    /// `Executor::with_num_threads` returned the error `0`.
    #[error("the executor of the cell was not built")]
    Executor(#[from] ExecutorError),
    /// The build of the tokio runtime returned the error `0`.
    #[error("the tokio runtime of the cell was not built")]
    Runtime(#[source] std::io::Error),
    /// The handle of a spawned run resolved to the error `0`.
    #[error("the task of a spawned run did not return its result")]
    Join(#[source] JoinError),
    /// A run returned the error `0`.
    #[error("a run of the cell returned an error")]
    Engine(#[from] EngineError),
    /// A run gave `observed` beliefs, and the graph has `expected` variables.
    #[error("a run gave {observed} belief(s), expected {expected}")]
    BeliefCount { observed: usize, expected: usize },
    /// The belief of the variable at the position `variable` holds `observed` entries, and the cardinality is `expected`.
    #[error("the belief of variable {variable} has {observed} entries, expected {expected}")]
    BeliefLength {
        variable: usize,
        observed: usize,
        expected: usize,
    },
    /// The entry `entry` of the belief of the variable at the position `variable` has not the bits of the hand value. `observed` and `expected` hold the text of the two values.
    #[error(
        "entry {entry} of the belief of variable {variable}: observed {observed}, expected {expected}"
    )]
    BeliefEntry {
        variable: usize,
        entry: usize,
        observed: String,
        expected: String,
    },
    /// `measure` returned the error `source` for the row `row` of a grid in `write_grid`.
    #[error("the row {row:?} of the grid has no measurement")]
    Row {
        row: Row,
        #[source]
        source: Box<BenchError>,
    },
    /// A write or a flush of `write_grid` returned the error `0`.
    #[error("a line of the grid was not written")]
    Write(#[source] io::Error),
}

/// The graph of `variables` variables of cardinality `c` where, for `i` from 1 to `variables - 1`, the factor at the position `i - 1` has the scope `[parent(i), i]` and a table of `c * c` entries `u`. It returns `TableSize` when `c * c` overflows `usize`.
fn pairwise<R: Semiring>(
    variables: usize,
    c: usize,
    u: &R,
    parent: impl Fn(usize) -> usize,
) -> Result<FactorGraph<R>, BenchError> {
    let entries = c.checked_mul(c).ok_or(BenchError::TableSize { c })?;
    let factors = (1..variables)
        .map(|i| (vec![parent(i), i], vec![u.clone(); entries]))
        .collect();
    Ok(FactorGraph::new(vec![c; variables], factors)?)
}

/// The chain of `n` variables of cardinality `c`, for `n` of 2 or more: for `i` from 1 to `n - 1`, one factor on `[i - 1, i]` with `c * c` entries `u`. It returns `Size` for `n` below 2, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_chain<R: Semiring>(n: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    if n < 2 {
        return Err(BenchError::Size {
            family: Family::Chain,
            size: n,
            least: 2,
        });
    }
    pairwise(n, c, u, |i| i - 1)
}

/// The binary tree of depth `d` with `V = 2^(d+1) - 1` variables of cardinality `c`, for `d` of 1 or more: for `i` from 1 to `V - 1`, one factor on `[(i - 1) / 2, i]` with `c * c` entries `u`, where the division is that of integers. It returns `Size` for `d` of 0, `VariableCount` when `2^(d+1)` overflows `usize`, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_tree<R: Semiring>(d: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    if d < 1 {
        return Err(BenchError::Size {
            family: Family::Tree,
            size: d,
            least: 1,
        });
    }
    let variables = d
        .checked_add(1)
        .and_then(|shift| u32::try_from(shift).ok())
        .and_then(|shift| 1usize.checked_shl(shift))
        .map(|power| power - 1)
        .ok_or(BenchError::VariableCount { d })?;
    pairwise(variables, c, u, |i| (i - 1) / 2)
}

/// The star of `n` variables of cardinality `c`, for `n` of 3 or more: for `i` from 1 to `n - 1`, one factor on `[0, i]` with `c * c` entries `u`. It returns `Size` for `n` below 3, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_star<R: Semiring>(n: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    if n < 3 {
        return Err(BenchError::Size {
            family: Family::Star,
            size: n,
            least: 3,
        });
    }
    pairwise(n, c, u, |_| 0)
}

/// What `measure` needs of a carrier: the value of `1 / c`, the test of two values by bits, and the text of a value.
trait HandValue: ProbCarrier + 'static {
    /// The value of `1 / c` in the carrier, for `c` of 1 or more.
    fn unit_fraction(c: usize) -> Self;
    /// Whether `self` and `other` are one value: by bits on `f64`, and by `==` on `Exact`.
    fn same_bits(&self, other: &Self) -> bool;
    /// The text of the value. Two values have one text exactly when `same_bits` holds for them.
    fn text(&self) -> String;
}

impl HandValue for f64 {
    fn unit_fraction(c: usize) -> Self {
        1.0 / c as f64
    }

    fn same_bits(&self, other: &Self) -> bool {
        self.to_bits() == other.to_bits()
    }

    fn text(&self) -> String {
        format!("{self:e} (bits {:#x})", self.to_bits())
    }
}

impl HandValue for Exact {
    fn unit_fraction(c: usize) -> Self {
        Self::new(1.into(), c.into())
    }

    fn same_bits(&self, other: &Self) -> bool {
        self == other
    }

    fn text(&self) -> String {
        self.to_string()
    }
}

/// The measurement of `cell` from `warmups` calls with no record and then `samples` calls, for each cell and each pair of counts. The checks run in the order `ZeroPool`, `Cardinality`, `Workers`, `NoSamples`. Then it builds, once, the graph of the model in an `Arc`, the schedule `levels(graph)`, the executor with `Executor::with_num_threads(cell.pool)`, the tokio runtime of the flavor and an engine on the executor, and an error of one of them returns as `Size`, `VariableCount`, `TableSize`, `Graph`, `Schedule`, `Executor` or `Runtime`. A call is one `block_on` of the runtime. Inside it, the clock is an `Instant` that starts before the call of the engine and stops after its await and after the result went through `std::hint::black_box`, before the result is checked and dropped. After each call, warm-up or sample, the result is checked outside the clock: an error of the run returns as `Join` or `Engine`, and a list of beliefs that has not one belief for each variable, with one entry with the bits of the hand value for each value of the variable, returns as `BeliefCount`, `BeliefLength` or `BeliefEntry`. The hand value is the one of the carrier for `Kind::Run` and `1 / c` for `Kind::RunNormalized`. The measurement holds the time of each sample, and the counts `messages` and `pool_calls` of the last sample. A panic of a rule returns as `Join` with `Drive::Spawned`, and it resumes in `measure` with `Drive::Direct`.
pub fn measure(cell: &Cell, warmups: usize, samples: usize) -> Result<Measurement, BenchError> {
    match cell.carrier {
        Carrier::F64 => measure_on::<f64>(cell, warmups, samples),
        Carrier::Exact => measure_on::<Exact>(cell, warmups, samples),
    }
}

/// Writes to `out` the header line, the names of `COLUMNS`, and then, for each row of `rows` in order, the line of its measurement `measure(&row.cell, row.warmups, row.samples)`, for each list of rows and each writer. A line ends with `\n` and holds 18 columns with a tab between two columns: the family, the size, the variable count, `c`, the carrier, the kind, the drive, the flavor, the worker count and the pool size of the cell, the counts of the warm-up calls and of the samples, `min_ns`, `median_ns` and `max_ns`, and the counts of the levels, of the messages and of the pool calls. It flushes `out` after each line, and it measures a row after the line of the row before it is flushed. It returns at the first error: `Row` with the row and the error of `measure`, with no line for that row, or `Write` with the error of a write or a flush.
pub fn write_grid<W: Write>(rows: &[Row], mut out: W) -> Result<(), BenchError> {
    writeln!(out, "{}", COLUMNS.join("\t")).map_err(BenchError::Write)?;
    out.flush().map_err(BenchError::Write)?;
    for &row in rows {
        let Row {
            cell,
            warmups,
            samples,
        } = row;
        let measured = measure(&cell, warmups, samples).map_err(|source| BenchError::Row {
            row,
            source: Box::new(source),
        })?;
        let columns = [
            cell.family.to_string(),
            cell.size.to_string(),
            measured.variables.to_string(),
            cell.c.to_string(),
            cell.carrier.to_string(),
            cell.kind.to_string(),
            cell.drive.to_string(),
            cell.flavor.to_string(),
            cell.workers.to_string(),
            cell.pool.to_string(),
            warmups.to_string(),
            samples.to_string(),
            measured.min_ns.to_string(),
            measured.median_ns.to_string(),
            measured.max_ns.to_string(),
            measured.levels.to_string(),
            measured.messages.to_string(),
            measured.pool_calls.to_string(),
        ];
        writeln!(out, "{}", columns.join("\t")).map_err(BenchError::Write)?;
        out.flush().map_err(BenchError::Write)?;
    }
    Ok(())
}

/// The steps of `measure` on the carrier `P`.
fn measure_on<P: HandValue>(
    cell: &Cell,
    warmups: usize,
    samples: usize,
) -> Result<Measurement, BenchError> {
    if cell.pool == 0 {
        return Err(BenchError::ZeroPool);
    }
    if !cell.c.is_power_of_two() {
        return Err(BenchError::Cardinality { c: cell.c });
    }
    let workers_fit = match cell.flavor {
        Flavor::CurrentThread => cell.workers == 1,
        Flavor::MultiThread => cell.workers >= 1,
    };
    if !workers_fit {
        return Err(BenchError::Workers {
            flavor: cell.flavor,
            workers: cell.workers,
        });
    }
    if samples == 0 {
        return Err(BenchError::NoSamples);
    }
    let u = P::unit_fraction(cell.c);
    let graph = Arc::new(match cell.family {
        Family::Chain => uniform_chain(cell.size, cell.c, &u),
        Family::Tree => uniform_tree(cell.size, cell.c, &u),
        Family::Star => uniform_star(cell.size, cell.c, &u),
    }?);
    let variables = graph.cardinalities().len();
    let level_count = levels(&graph)?.levels().len();
    let hand = match cell.kind {
        Kind::Run => P::one(),
        Kind::RunNormalized => u,
    };
    let executor = Arc::new(Executor::with_num_threads(cell.pool)?);
    let runtime = match cell.flavor {
        Flavor::CurrentThread => Builder::new_current_thread().build(),
        Flavor::MultiThread => Builder::new_multi_thread()
            .worker_threads(cell.workers)
            .build(),
    }
    .map_err(BenchError::Runtime)?;
    let engine = Engine::new(Arc::clone(&executor));
    let mut times_ns: Vec<u128> = Vec::new();
    let mut messages = 0;
    let mut pool_calls = 0;
    for recorded in repeat_n(false, warmups).chain(repeat_n(true, samples)) {
        let before = executor.submitted();
        let (elapsed, outcome) = one_call(cell, &runtime, &engine, &executor, &graph)?;
        pool_calls = executor.submitted() - before;
        check_beliefs(variables, cell.c, outcome.beliefs(), &hand)?;
        messages = outcome.message_count();
        if recorded {
            times_ns.push(elapsed.as_nanos());
        }
    }
    let mut ordered = times_ns.clone();
    ordered.sort_unstable();
    let (Some(&min_ns), Some(&median_ns), Some(&max_ns)) = (
        ordered.first(),
        ordered.get(ordered.len().saturating_sub(1) / 2),
        ordered.last(),
    ) else {
        return Err(BenchError::NoSamples);
    };
    Ok(Measurement {
        variables,
        levels: level_count,
        messages,
        pool_calls,
        times_ns,
        min_ns,
        median_ns,
        max_ns,
    })
}

/// One call of `cell` in one `block_on` of `runtime`: the time on the clock and the outcome of the run. The clock starts inside `block_on`, before the call of `engine` for `Drive::Spawned` and before the call of `run` or of `run_normalized` on `executor` for `Drive::Direct`. It stops after the await and after the result went through `std::hint::black_box`. An error of the handle returns as `Join`, and an error of the run as `Engine`. A panic of a rule returns as `Join` with `Drive::Spawned`, and it resumes in this function with `Drive::Direct`.
fn one_call<P: HandValue>(
    cell: &Cell,
    runtime: &Runtime,
    engine: &Engine,
    executor: &Arc<Executor>,
    graph: &Arc<FactorGraph<P>>,
) -> Result<(Duration, Outcome<P>), BenchError> {
    let graph = Arc::clone(graph);
    match cell.drive {
        Drive::Spawned => {
            let (elapsed, joined) = runtime.block_on(async {
                let start = Instant::now();
                let joined = black_box(match cell.kind {
                    Kind::Run => engine.spawn_run(graph, StaticScheduler).await,
                    Kind::RunNormalized => {
                        engine.spawn_run_normalized(graph, StaticScheduler).await
                    }
                });
                (start.elapsed(), joined)
            });
            Ok((elapsed, joined.map_err(BenchError::Join)??))
        }
        Drive::Direct => {
            let executor = Arc::clone(executor);
            let token = CancellationToken::new();
            let (elapsed, result) = runtime.block_on(async {
                let start = Instant::now();
                let result = black_box(match cell.kind {
                    Kind::Run => run(executor, graph, StaticScheduler, token).await,
                    Kind::RunNormalized => {
                        run_normalized(executor, graph, StaticScheduler, token).await
                    }
                });
                (start.elapsed(), result)
            });
            Ok((elapsed, result?))
        }
    }
}

/// `Ok` when `beliefs` holds `variables` beliefs of `c` entries each, and each entry has the bits of `hand`. In other cases it returns the first failure, in the order of the variables and then of the entries: `BeliefCount`, `BeliefLength` or `BeliefEntry`.
fn check_beliefs<P: HandValue>(
    variables: usize,
    c: usize,
    beliefs: &[Vec<P>],
    hand: &P,
) -> Result<(), BenchError> {
    if beliefs.len() != variables {
        return Err(BenchError::BeliefCount {
            observed: beliefs.len(),
            expected: variables,
        });
    }
    for (variable, belief) in beliefs.iter().enumerate() {
        if belief.len() != c {
            return Err(BenchError::BeliefLength {
                variable,
                observed: belief.len(),
                expected: c,
            });
        }
        for (entry, value) in belief.iter().enumerate() {
            if !value.same_bits(hand) {
                return Err(BenchError::BeliefEntry {
                    variable,
                    entry,
                    observed: value.text(),
                    expected: hand.text(),
                });
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether a result of `check_beliefs` is the expected one.
    type Expected = fn(&Result<(), BenchError>) -> bool;

    #[test]
    fn check_beliefs_rejects_each_wrong_list() {
        let half = f64::unit_fraction(2);
        let exact_half = Exact::unit_fraction(2);
        let exact_third = Exact::unit_fraction(3);
        let rows: Vec<(&str, Result<(), BenchError>, Expected)> = vec![
            (
                "f64, 3 beliefs [0.5, 0.5], expected Ok",
                check_beliefs(
                    3,
                    2,
                    &[vec![0.5, 0.5], vec![0.5, 0.5], vec![0.5, 0.5]],
                    &half,
                ),
                |r| r.is_ok(),
            ),
            (
                "f64, 2 beliefs for 3 variables, expected BeliefCount { observed: 2, expected: 3 }",
                check_beliefs(3, 2, &[vec![0.5, 0.5], vec![0.5, 0.5]], &half),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefCount {
                            observed: 2,
                            expected: 3
                        })
                    )
                },
            ),
            (
                "f64, belief 1 of 3 entries, expected BeliefLength { variable: 1, observed: 3, expected: 2 }",
                check_beliefs(
                    3,
                    2,
                    &[vec![0.5, 0.5], vec![0.5, 0.5, 0.5], vec![0.5, 0.5]],
                    &half,
                ),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefLength {
                            variable: 1,
                            observed: 3,
                            expected: 2
                        })
                    )
                },
            ),
            (
                "f64, entry 1 of belief 2 is 0.25, expected BeliefEntry { variable: 2, entry: 1 } with the texts of 0.25 and 0.5",
                check_beliefs(
                    3,
                    2,
                    &[vec![0.5, 0.5], vec![0.5, 0.5], vec![0.5, 0.25]],
                    &half,
                ),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefEntry { variable: 2, entry: 1, observed, expected })
                            if *observed == 0.25_f64.text() && *expected == 0.5_f64.text()
                    )
                },
            ),
            (
                "f64, entry 1 of belief 0 is -0.0 against a hand 0.0, expected BeliefEntry { variable: 0, entry: 1 }",
                check_beliefs(1, 2, &[vec![0.0, -0.0]], &0.0),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefEntry {
                            variable: 0,
                            entry: 1,
                            ..
                        })
                    )
                },
            ),
            (
                "Exact, entry 0 of belief 1 is 1/3 against a hand 1/2, expected BeliefEntry { variable: 1, entry: 0 } with the texts 1/3 and 1/2",
                check_beliefs(
                    2,
                    2,
                    &[
                        vec![exact_half.clone(), exact_half.clone()],
                        vec![exact_third.clone(), exact_half.clone()],
                    ],
                    &exact_half,
                ),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefEntry { variable: 1, entry: 0, observed, expected })
                            if *observed == Exact::unit_fraction(3).text()
                                && *expected == Exact::unit_fraction(2).text()
                    )
                },
            ),
        ];
        let failures: Vec<String> = rows
            .iter()
            .filter(|(_, observed, holds)| !holds(observed))
            .map(|(what, observed, _)| format!("{what}: observed {observed:?}"))
            .collect();
        assert!(
            failures.is_empty(),
            "{} mismatch(es):\n{}",
            failures.len(),
            failures.join("\n")
        );
    }
}
