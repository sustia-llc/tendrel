//! The harness of the scaling measurements of the engine: the three models `uniform_chain`, `uniform_tree` and `uniform_star`, the type `Cell` of one measurement, `measure`, which times the runs of one cell with `Instant` and checks each belief of each run against its hand value, and `write_grid`, which measures the rows of a grid in order and writes the header `COLUMNS` and one line for each row.

use std::fmt;
use std::hint::black_box;
use std::io::{self, Write};
use std::iter::repeat_n;
use std::sync::Arc;
use std::time::{Duration, Instant};

use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{
    Engine, EngineError, Executor, ExecutorError, Outcome, Session, StaticScheduler, run,
    run_normalized,
};
use tendrel_graph::{FactorGraph, FactorId, GraphError, ScheduleError, levels};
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

/// The function of the engine that a call of a cell runs, and the graph that it runs on. The model is the graph of the family and the size of the cell, and the changed model is that graph with each entry of factor 0 set to `u + u` (`Semiring::add`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `run` with `StaticScheduler` on the model. The hand value of each belief entry is the one of the carrier.
    Run,
    /// `run_normalized` with `StaticScheduler` on the model. The hand value of each belief entry is `u`.
    RunNormalized,
    /// `run` with `StaticScheduler` on the changed model. The hand value of each belief entry is `one + one`.
    RunChanged,
    /// `run_normalized` with `StaticScheduler` on the changed model. The hand value of each belief entry is `u`.
    RunNormalizedChanged,
    /// `Session::update` of a session that `Session::start` built on the model, after `Session::set_table` gave factor 0 the table of the changed model. The hand value of each belief entry is `one + one`.
    Update,
    /// `Session::update` of a session that `Session::start_normalized` built on the model, after `Session::set_table` gave factor 0 the table of the changed model. The hand value of each belief entry is `u`.
    UpdateNormalized,
}

impl Kind {
    /// Whether the jobs of the kind return `normalize` of the result of their rule.
    fn normalized(self) -> bool {
        matches!(
            self,
            Self::RunNormalized | Self::RunNormalizedChanged | Self::UpdateNormalized
        )
    }

    /// Whether the kind runs on the changed model.
    fn changed(self) -> bool {
        !matches!(self, Self::Run | Self::RunNormalized)
    }

    /// Whether the kind runs `Session::update`.
    fn update(self) -> bool {
        matches!(self, Self::Update | Self::UpdateNormalized)
    }
}

impl fmt::Display for Kind {
    /// Writes `run`, `run_normalized`, `run_changed`, `run_normalized_changed`, `update` or `update_normalized`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Run => "run",
            Self::RunNormalized => "run_normalized",
            Self::RunChanged => "run_changed",
            Self::RunNormalizedChanged => "run_normalized_changed",
            Self::Update => "update",
            Self::UpdateNormalized => "update_normalized",
        })
    }
}

/// The way in which a call of a cell polls the run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Drive {
    /// Inside `block_on`, the call awaits the handle of `Engine::spawn_run` or of `Engine::spawn_run_normalized`. For `Kind::Update` and `Kind::UpdateNormalized` it awaits the handle of `tokio::spawn` of a future that owns the session and awaits `Session::update` with the token of the engine: that task is not on the tracker of the engine. For those two kinds, the start of the session before each call runs in a task of `tokio::spawn` too.
    Spawned,
    /// `block_on` polls the future of the function of the kind, with a new `CancellationToken`.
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

/// What `measure` returns for one cell: five counts and the time of each sample.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measurement {
    /// The count of the warm-up calls that ran, each with its result checked and with no record of its time.
    pub warmups: usize,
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
    /// The handle of a spawned task, of a run or of the start of a session, resolved to the error `0`.
    #[error("a spawned task did not return its result")]
    Join(#[source] JoinError),
    /// A run returned the error `0`.
    #[error("a run of the cell returned an error")]
    Engine(#[from] EngineError),
    /// The start of the session before a call of `Kind::Update` or of `Kind::UpdateNormalized` failed with `source`: `Join` with the error of the handle of the task of the start with `Drive::Spawned`, `Engine` with the error of `Session::start` or of `Session::start_normalized`, or `BeliefCount`, `BeliefLength` or `BeliefEntry` from the check of the beliefs of its outcome.
    #[error("the start of the session before a call of the cell failed")]
    SessionStart {
        #[source]
        source: Box<BenchError>,
    },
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
    /// `measure` returned the error `source` for the row `row` of a grid in `write_grid`. `columns` holds the columns of the row, as `GridStep::Line` does.
    #[error("the row {columns} of the grid has no measurement")]
    Row {
        row: Row,
        columns: String,
        #[source]
        source: Box<BenchError>,
    },
    /// The write or the flush `step` of `write_grid` returned the error `source`.
    #[error("the grid was not written: {step} failed")]
    Write {
        step: GridStep,
        #[source]
        source: io::Error,
    },
}

/// The step of `write_grid` that returned an error of the writer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GridStep {
    /// The write of the header line.
    Header,
    /// The write of the line of `row`. `columns` holds the family, the size, `c`, the carrier, the kind, the drive, the flavor, the worker count and the pool size of the cell, and the counts of the warm-up calls and of the samples, in that order, with a tab between two columns.
    Line { row: Row, columns: String },
    /// The flush of the writer after the header line.
    Flush,
    /// The flush of the writer after the line of `row`. `columns` holds the columns of the row, as `Line` does.
    LineFlush { row: Row, columns: String },
}

impl fmt::Display for GridStep {
    /// Writes `the write of the header line`, `the write of the line of the row ` followed by the columns of the row, `the flush after the header line`, or `the flush after the line of the row ` followed by the columns of the row.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Header => f.write_str("the write of the header line"),
            Self::Line { columns, .. } => write!(f, "the write of the line of the row {columns}"),
            Self::Flush => f.write_str("the flush after the header line"),
            Self::LineFlush { columns, .. } => {
                write!(f, "the flush after the line of the row {columns}")
            }
        }
    }
}

/// The columns of `row` that the row sets, in the order of `COLUMNS`, with a tab between two columns: the family, the size, `c`, the carrier, the kind, the drive, the flavor, the worker count and the pool size of the cell, and the counts of the warm-up calls and of the samples.
fn row_columns(row: &Row) -> String {
    let Row {
        cell,
        warmups,
        samples,
    } = row;
    [
        cell.family.to_string(),
        cell.size.to_string(),
        cell.c.to_string(),
        cell.carrier.to_string(),
        cell.kind.to_string(),
        cell.drive.to_string(),
        cell.flavor.to_string(),
        cell.workers.to_string(),
        cell.pool.to_string(),
        warmups.to_string(),
        samples.to_string(),
    ]
    .join("\t")
}

/// The graph of `variables` variables of cardinality `c` where, for `i` from 1 to `variables - 1`, the factor at the position `i - 1` has the scope `[parent(i), i]` and a table of `c * c` entries, each `first` for the factor at the position 0 and `u` for each other factor. It returns `TableSize` when `c * c` overflows `usize`.
fn pairwise<R: Semiring>(
    variables: usize,
    c: usize,
    u: &R,
    first: &R,
    parent: impl Fn(usize) -> usize,
) -> Result<FactorGraph<R>, BenchError> {
    let entries = c.checked_mul(c).ok_or(BenchError::TableSize { c })?;
    let factors = (1..variables)
        .map(|i| {
            let entry = if i == 1 { first } else { u };
            (vec![parent(i), i], vec![entry.clone(); entries])
        })
        .collect();
    Ok(FactorGraph::new(vec![c; variables], factors)?)
}

/// The graph of `uniform_chain`, `uniform_tree` or `uniform_star` for `family`, with `size`, `c` and `u`, where each entry of the factor at the position 0 is `first`. It returns the errors of that function.
fn model<R: Semiring>(
    family: Family,
    size: usize,
    c: usize,
    u: &R,
    first: &R,
) -> Result<FactorGraph<R>, BenchError> {
    let least = match family {
        Family::Chain => 2,
        Family::Tree => 1,
        Family::Star => 3,
    };
    if size < least {
        return Err(BenchError::Size {
            family,
            size,
            least,
        });
    }
    match family {
        Family::Chain => pairwise(size, c, u, first, |i| i - 1),
        Family::Tree => {
            let variables = size
                .checked_add(1)
                .and_then(|shift| u32::try_from(shift).ok())
                .and_then(|shift| 1usize.checked_shl(shift))
                .map(|power| power - 1)
                .ok_or(BenchError::VariableCount { d: size })?;
            pairwise(variables, c, u, first, |i| (i - 1) / 2)
        }
        Family::Star => pairwise(size, c, u, first, |_| 0),
    }
}

/// The chain of `n` variables of cardinality `c`, for `n` of 2 or more: for `i` from 1 to `n - 1`, one factor on `[i - 1, i]` with `c * c` entries `u`. It returns `Size` for `n` below 2, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_chain<R: Semiring>(n: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    model(Family::Chain, n, c, u, u)
}

/// The binary tree of depth `d` with `V = 2^(d+1) - 1` variables of cardinality `c`, for `d` of 1 or more: for `i` from 1 to `V - 1`, one factor on `[(i - 1) / 2, i]` with `c * c` entries `u`, where the division is that of integers. It returns `Size` for `d` of 0, `VariableCount` when `2^(d+1)` overflows `usize`, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_tree<R: Semiring>(d: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    model(Family::Tree, d, c, u, u)
}

/// The star of `n` variables of cardinality `c`, for `n` of 3 or more: for `i` from 1 to `n - 1`, one factor on `[0, i]` with `c * c` entries `u`. It returns `Size` for `n` below 3, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_star<R: Semiring>(n: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    model(Family::Star, n, c, u, u)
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

/// The measurement of `cell` from `warmups` calls with no record and then `samples` calls, for each cell and each pair of counts. The checks run in the order `ZeroPool`, `Cardinality`, `Workers`, `NoSamples`. Then it builds, once, the graph of the model, and the graph of the changed model for a kind that runs on it, the schedule `levels(graph)` of the graph that the kind runs on, the executor with `Executor::with_num_threads(cell.pool)`, the tokio runtime of the flavor and an engine on the executor, and an error of one of them returns as `Size`, `VariableCount`, `TableSize`, `Graph`, `Schedule`, `Executor` or `Runtime`. For `Kind::Update` and `Kind::UpdateNormalized`, before each call and outside the clock, it builds a session on the executor with `Session::start` or `Session::start_normalized` of the model and a new `CancellationToken`, in one `block_on`: inside a task of `tokio::spawn` with `Drive::Spawned`, whose handle the `block_on` awaits, and polled by the `block_on` with `Drive::Direct`. An error of the handle returns as `SessionStart` with the source `Join`. An error of the start returns as `SessionStart` with the source `Engine`, and the beliefs of its outcome are checked against the hand value of `Kind::Run` or of `Kind::RunNormalized` as below, where a failure returns as `SessionStart` with the source `BeliefCount`, `BeliefLength` or `BeliefEntry`. Then `Session::set_table` gives factor 0 the table of the changed model. A call is one `block_on` of the runtime. Inside it, the clock is an `Instant` that starts before the call of the engine and stops after its await and after the result went through `std::hint::black_box`, before the result is checked and dropped. After each call, warm-up or sample, the result is checked outside the clock: an error of the run returns as `Join` or `Engine`, and a list of beliefs that has not one belief for each variable, with one entry with the bits of the hand value for each value of the variable, returns as `BeliefCount`, `BeliefLength` or `BeliefEntry`. The hand value of each kind is the one that `Kind` states. The measurement holds the time of each sample, the count of the warm-up calls that ran, and the counts `messages` and `pool_calls` of the last sample. With `Drive::Spawned`, a panic of a rule in the start of a session returns as `SessionStart` with the source `Join`, and a panic of a rule in a call returns as `Join`. With `Drive::Direct`, a panic of a rule in the start of a session or in a call resumes in `measure`.
pub fn measure(cell: &Cell, warmups: usize, samples: usize) -> Result<Measurement, BenchError> {
    match cell.carrier {
        Carrier::F64 => measure_on::<f64>(cell, warmups, samples),
        Carrier::Exact => measure_on::<Exact>(cell, warmups, samples),
    }
}

/// Writes to `out` the header line, the names of `COLUMNS`, and then, for each row of `rows` in order, the line of its measurement `measure(&row.cell, row.warmups, row.samples)`, for each list of rows and each writer. A line ends with `\n` and holds 18 columns with a tab between two columns: the family, the size, the variable count, `c`, the carrier, the kind, the drive, the flavor, the worker count and the pool size of the cell, the counts of the warm-up calls and of the samples, `min_ns`, `median_ns` and `max_ns`, and the counts of the levels, of the messages and of the pool calls. It flushes `out` after each line, and it measures a row after the line of the row before it is flushed. It returns at the first error: `Row` with the row, its columns and the error of `measure`, with no line for that row, or `Write` with the step, `Header`, `Line` with the row and its columns, `Flush` for the flush after the header line, or `LineFlush` with the row and its columns, and the error of the writer.
pub fn write_grid<W: Write>(rows: &[Row], mut out: W) -> Result<(), BenchError> {
    writeln!(out, "{}", COLUMNS.join("\t")).map_err(|source| BenchError::Write {
        step: GridStep::Header,
        source,
    })?;
    out.flush().map_err(|source| BenchError::Write {
        step: GridStep::Flush,
        source,
    })?;
    for &row in rows {
        let Row {
            cell,
            warmups,
            samples,
        } = row;
        let measured = measure(&cell, warmups, samples).map_err(|source| BenchError::Row {
            row,
            columns: row_columns(&row),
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
        writeln!(out, "{}", columns.join("\t")).map_err(|source| BenchError::Write {
            step: GridStep::Line {
                row,
                columns: row_columns(&row),
            },
            source,
        })?;
        out.flush().map_err(|source| BenchError::Write {
            step: GridStep::LineFlush {
                row,
                columns: row_columns(&row),
            },
            source,
        })?;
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
    let base = model(cell.family, cell.size, cell.c, &u, &u)?;
    let changed_entry = u.add(&u);
    let graph = Arc::new(if cell.kind.changed() {
        model(cell.family, cell.size, cell.c, &u, &changed_entry)?
    } else {
        base.clone()
    });
    let variables = graph.cardinalities().len();
    let level_count = levels(&graph)?.levels().len();
    let model_hand = if cell.kind.normalized() { u } else { P::one() };
    let hand = if cell.kind.changed() && !cell.kind.normalized() {
        model_hand.add(&model_hand)
    } else {
        model_hand.clone()
    };
    let change: Option<(FactorId, Vec<P>)> = if cell.kind.update() {
        let first = graph
            .factors()
            .next()
            .expect("invariant: each model of a size that `model` accepts has a factor 0");
        let table = graph
            .table(first)
            .expect("invariant: `first` is a factor of `graph`")
            .to_vec();
        Some((first, table))
    } else {
        None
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
    let mut warmup_calls = 0;
    let mut messages = 0;
    let mut pool_calls = 0;
    for recorded in repeat_n(false, warmups).chain(repeat_n(true, samples)) {
        let start = if let Some((first, table)) = &change {
            let started = session_start(
                cell.kind.normalized(),
                Arc::clone(&executor),
                base.clone(),
                CancellationToken::new(),
            );
            let start_failed = |source| BenchError::SessionStart {
                source: Box::new(source),
            };
            let started = match cell.drive {
                Drive::Spawned => runtime
                    .block_on(async { tokio::spawn(started).await })
                    .map_err(|error| start_failed(BenchError::Join(error)))?,
                Drive::Direct => runtime.block_on(started),
            };
            let mut session = started.map_err(|error| start_failed(BenchError::Engine(error)))?;
            check_beliefs(variables, cell.c, session.outcome().beliefs(), &model_hand)
                .map_err(start_failed)?;
            session.set_table(*first, table.clone()).expect(
                "invariant: `first` is a factor of the model, and `table` has the length of its table",
            );
            Start::Session(session)
        } else {
            Start::Graph(Arc::clone(&graph))
        };
        let before = executor.submitted();
        let (elapsed, ran) = one_call(cell, &runtime, &engine, start)?;
        pool_calls = executor.submitted() - before;
        let outcome = ran.outcome();
        check_beliefs(variables, cell.c, outcome.beliefs(), &hand)?;
        messages = outcome.message_count();
        if recorded {
            times_ns.push(elapsed.as_nanos());
        } else {
            warmup_calls += 1;
        }
    }
    let Some((min_ns, median_ns, max_ns)) = order_statistics(&times_ns) else {
        return Err(BenchError::NoSamples);
    };
    Ok(Measurement {
        warmups: warmup_calls,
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

/// The least value of `times`, the value at the position `(k - 1) / 2` of `times` in increasing order, where `k` is the length of `times` and the division is that of integers, and the greatest value of `times`, for each list that is not empty. It returns `None` for an empty list.
fn order_statistics(times: &[u128]) -> Option<(u128, u128, u128)> {
    let mut ordered = times.to_vec();
    ordered.sort_unstable();
    Some((
        *ordered.first()?,
        *ordered.get(ordered.len().saturating_sub(1) / 2)?,
        *ordered.last()?,
    ))
}

/// What one call of a cell runs on: the graph of a static run, or a session whose `update` the call awaits.
enum Start<P> {
    /// The graph of `run` or of `run_normalized`.
    Graph(Arc<FactorGraph<P>>),
    /// The session of `Kind::Update` or of `Kind::UpdateNormalized`, with factor 0 changed.
    Session(Session<P>),
}

/// What one call of a cell gives: the outcome of a static run, or the session after its `update` returned `Ok`.
enum Ran<P> {
    /// The outcome of `run` or of `run_normalized`.
    Run(Outcome<P>),
    /// The session after its `update`.
    Update(Session<P>),
}

impl<P: HandValue> Ran<P> {
    /// The outcome of the static run, or the outcome that the session holds.
    fn outcome(&self) -> &Outcome<P> {
        match self {
            Self::Run(outcome) => outcome,
            Self::Update(session) => session.outcome(),
        }
    }
}

/// `run_normalized` of `graph` with `StaticScheduler` when `normalized` is `true`, and `run` in other cases.
async fn static_run<P: ProbCarrier + 'static>(
    normalized: bool,
    executor: Arc<Executor>,
    graph: Arc<FactorGraph<P>>,
    token: CancellationToken,
) -> Result<Outcome<P>, EngineError> {
    if normalized {
        run_normalized(executor, graph, StaticScheduler, token).await
    } else {
        run(executor, graph, StaticScheduler, token).await
    }
}

/// `Session::start_normalized` of `graph` on `executor` with `token` when `normalized` is `true`, and `Session::start` in other cases.
async fn session_start<P: HandValue>(
    normalized: bool,
    executor: Arc<Executor>,
    graph: FactorGraph<P>,
    token: CancellationToken,
) -> Result<Session<P>, EngineError> {
    if normalized {
        Session::start_normalized(executor, graph, token).await
    } else {
        Session::start(executor, graph, token).await
    }
}

/// `Session::update` of `session` with `token`, and then the session.
async fn session_update<P: HandValue>(
    mut session: Session<P>,
    token: CancellationToken,
) -> Result<Session<P>, EngineError> {
    session.update(&token).await?;
    Ok(session)
}

/// One call of `cell` in one `block_on` of `runtime`: the time on the clock and what the call gave. With `Start::Graph` the call runs `run` or `run_normalized` on the graph, and with `Start::Session` it runs `Session::update` of the session. The clock starts inside `block_on`, before the call of `engine` or of `tokio::spawn` for `Drive::Spawned` and before the call of the function of the kind for `Drive::Direct`. With `Drive::Spawned` an update runs in a task of `tokio::spawn` with the token of `engine`, outside the tracker of `engine`. The clock stops after the await and after the result went through `std::hint::black_box`. An error of the handle returns as `Join`, and an error of the run as `Engine`. A panic of a rule returns as `Join` with `Drive::Spawned`, and it resumes in this function with `Drive::Direct`.
fn one_call<P: HandValue>(
    cell: &Cell,
    runtime: &Runtime,
    engine: &Engine,
    start: Start<P>,
) -> Result<(Duration, Ran<P>), BenchError> {
    let normalized = cell.kind.normalized();
    match cell.drive {
        Drive::Spawned => {
            let (elapsed, joined) = runtime.block_on(async {
                let clock = Instant::now();
                let joined = black_box(match start {
                    Start::Graph(graph) if normalized => engine
                        .spawn_run_normalized(graph, StaticScheduler)
                        .await
                        .map(|result| result.map(Ran::Run)),
                    Start::Graph(graph) => engine
                        .spawn_run(graph, StaticScheduler)
                        .await
                        .map(|result| result.map(Ran::Run)),
                    Start::Session(session) => {
                        tokio::spawn(session_update(session, engine.cancellation_token().clone()))
                            .await
                            .map(|result| result.map(Ran::Update))
                    }
                });
                (clock.elapsed(), joined)
            });
            Ok((elapsed, joined.map_err(BenchError::Join)??))
        }
        Drive::Direct => {
            let executor = Arc::clone(engine.executor());
            let token = CancellationToken::new();
            let (elapsed, result) = runtime.block_on(async {
                let clock = Instant::now();
                let result = black_box(match start {
                    Start::Graph(graph) => static_run(normalized, executor, graph, token)
                        .await
                        .map(Ran::Run),
                    Start::Session(session) => {
                        session_update(session, token).await.map(Ran::Update)
                    }
                });
                (clock.elapsed(), result)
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
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::atomic::{AtomicBool, Ordering};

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

    #[test]
    fn check_beliefs_returns_the_first_failure_in_order() {
        let half = 0.5_f64;
        let rows: Vec<(&str, Result<(), BenchError>, Expected)> = vec![
            (
                "belief 0 [0.5, 0.25] and belief 1 of 1 entry, expected BeliefEntry { variable: 0, entry: 1 }",
                check_beliefs(2, 2, &[vec![0.5, 0.25], vec![0.5]], &half),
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
                "belief 0 of 1 entry and belief 1 [0.25, 0.5], expected BeliefLength { variable: 0, observed: 1, expected: 2 }",
                check_beliefs(2, 2, &[vec![0.5], vec![0.25, 0.5]], &half),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefLength {
                            variable: 0,
                            observed: 1,
                            expected: 2
                        })
                    )
                },
            ),
            (
                "belief 1 [0.25, 0.25], expected BeliefEntry { variable: 1, entry: 0 }",
                check_beliefs(2, 2, &[vec![0.5, 0.5], vec![0.25, 0.25]], &half),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefEntry {
                            variable: 1,
                            entry: 0,
                            ..
                        })
                    )
                },
            ),
            (
                "belief 0 [0.25, 0.5, 0.5] for c 2, expected BeliefLength { variable: 0, observed: 3, expected: 2 }",
                check_beliefs(1, 2, &[vec![0.25, 0.5, 0.5]], &half),
                |r| {
                    matches!(
                        r,
                        Err(BenchError::BeliefLength {
                            variable: 0,
                            observed: 3,
                            expected: 2
                        })
                    )
                },
            ),
            (
                "2 beliefs for 3 variables, belief 0 [0.25, 0.5], expected BeliefCount { observed: 2, expected: 3 }",
                check_beliefs(3, 2, &[vec![0.25, 0.5], vec![0.5, 0.5]], &half),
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

    /// What `order_statistics` returns: the least value, the value at the index of the median and the greatest value.
    type Statistics = Option<(u128, u128, u128)>;

    #[test]
    fn order_statistics_takes_the_index_of_each_count() {
        let rows: Vec<(Vec<u128>, Statistics)> = vec![
            (vec![], None),
            (vec![10], Some((10, 10, 10))),
            (vec![10, 20], Some((10, 10, 20))),
            (vec![10, 20, 30], Some((10, 20, 30))),
            (vec![10, 20, 30, 40], Some((10, 20, 40))),
            (vec![10, 20, 30, 40, 50], Some((10, 30, 50))),
            (vec![10, 20, 30, 40, 50, 60], Some((10, 30, 60))),
            ((1..=15).map(|i| i * 10).collect(), Some((10, 80, 150))),
        ];
        let failures: Vec<String> = rows
            .iter()
            .filter_map(|(times, expected)| {
                let observed = order_statistics(times);
                (observed != *expected).then(|| {
                    format!(
                        "{} time(s) {times:?}: observed {observed:?}, expected {expected:?}",
                        times.len()
                    )
                })
            })
            .collect();
        assert!(
            failures.is_empty(),
            "{} mismatch(es):\n{}",
            failures.len(),
            failures.join("\n")
        );
    }

    #[test]
    fn text_names_the_bits_of_a_value() {
        let f64_rows: Vec<(f64, &str)> = vec![
            (0.5, "5e-1 (bits 0x3fe0000000000000)"),
            (1.0, "1e0 (bits 0x3ff0000000000000)"),
            (0.1, "1e-1 (bits 0x3fb999999999999a)"),
            (0.0, "0e0 (bits 0x0)"),
            (-0.0, "-0e0 (bits 0x8000000000000000)"),
            (
                f64::from_bits(0x7ff8_0000_0000_0000),
                "NaN (bits 0x7ff8000000000000)",
            ),
            (
                f64::from_bits(0x7ff8_0000_0000_0001),
                "NaN (bits 0x7ff8000000000001)",
            ),
        ];
        let exact_rows: Vec<(Exact, &str)> = vec![
            (Exact::new(1.into(), 3.into()), "1/3"),
            (Exact::new(2.into(), 4.into()), "1/2"),
            (Exact::new((-1).into(), 2.into()), "-1/2"),
            (<Exact as Semiring>::one(), "1"),
            (<Exact as Semiring>::zero(), "0"),
        ];
        let mut failures: Vec<String> = Vec::new();
        texts_against(&mut failures, "f64", &f64_rows);
        texts_against(&mut failures, "Exact", &exact_rows);
        assert!(
            failures.is_empty(),
            "{} mismatch(es):\n{}",
            failures.len(),
            failures.join("\n")
        );
    }

    /// Adds a mismatch for each row of `rows` whose text is not the text of the row, and for each pair of rows where the equality of the two texts is not `same_bits`.
    fn texts_against<P: HandValue>(failures: &mut Vec<String>, carrier: &str, rows: &[(P, &str)]) {
        for (value, expected) in rows {
            let observed = value.text();
            if observed != *expected {
                failures.push(format!(
                    "{carrier} {value:?}: observed {observed:?}, expected {expected:?}"
                ));
            }
        }
        for (a, _) in rows {
            for (b, _) in rows {
                let same_text = a.text() == b.text();
                if same_text != a.same_bits(b) {
                    failures.push(format!(
                        "{carrier} {a:?} and {b:?}: one text {same_text}, same_bits {}",
                        a.same_bits(b)
                    ));
                }
            }
        }
    }

    /// A carrier whose `mul` panics with the payload `"bomb"`. Each other method returns `Bomb`, and no two values are one value by `==`.
    #[derive(Debug, Clone)]
    struct Bomb;

    impl PartialEq for Bomb {
        fn eq(&self, _other: &Self) -> bool {
            false
        }
    }

    impl Semiring for Bomb {
        fn zero() -> Self {
            Self
        }

        fn one() -> Self {
            Self
        }

        fn add(&self, _other: &Self) -> Self {
            Self
        }

        fn mul(&self, _other: &Self) -> Self {
            panic!("bomb")
        }
    }

    impl ProbCarrier for Bomb {
        fn div_checked(&self, _other: &Self) -> Option<Self> {
            Some(Self)
        }
    }

    impl HandValue for Bomb {
        fn unit_fraction(_c: usize) -> Self {
            Self
        }

        fn same_bits(&self, _other: &Self) -> bool {
            true
        }

        fn text(&self) -> String {
            "bomb".to_owned()
        }
    }

    /// Whether the `mul` of `Armed` panics.
    static ARMED: AtomicBool = AtomicBool::new(false);

    /// A carrier whose `mul` panics with the payload `"armed"` when `ARMED` is set, and returns `Armed` when it is not, and whose `same_bits` sets `ARMED` and returns `true`. Each other method returns `Armed`, and no two values are one value by `==`.
    #[derive(Debug, Clone)]
    struct Armed;

    impl PartialEq for Armed {
        fn eq(&self, _other: &Self) -> bool {
            false
        }
    }

    impl Semiring for Armed {
        fn zero() -> Self {
            Self
        }

        fn one() -> Self {
            Self
        }

        fn add(&self, _other: &Self) -> Self {
            Self
        }

        fn mul(&self, _other: &Self) -> Self {
            if ARMED.load(Ordering::SeqCst) {
                panic!("armed")
            }
            Self
        }
    }

    impl ProbCarrier for Armed {
        fn div_checked(&self, _other: &Self) -> Option<Self> {
            Some(Self)
        }
    }

    impl HandValue for Armed {
        fn unit_fraction(_c: usize) -> Self {
            Self
        }

        fn same_bits(&self, _other: &Self) -> bool {
            ARMED.store(true, Ordering::SeqCst);
            true
        }

        fn text(&self) -> String {
            "armed".to_owned()
        }
    }

    /// The text of a panic payload when it is a `&str` or a `String`, and a fixed note in other cases.
    fn payload_text(payload: &(dyn std::any::Any + Send)) -> String {
        payload
            .downcast_ref::<&str>()
            .map(|text| (*text).to_owned())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "a payload that is no text".to_owned())
    }

    /// The cell of `uniform_chain(2, 2)` of `kind` and `drive` on a current-thread runtime and a pool of 1 thread.
    fn small_cell(kind: Kind, drive: Drive) -> Cell {
        Cell {
            family: Family::Chain,
            size: 2,
            c: 2,
            carrier: Carrier::F64,
            kind,
            drive,
            flavor: Flavor::CurrentThread,
            workers: 1,
            pool: 1,
        }
    }

    /// A short text of `error`: `Join with the panic ` and the text of the payload for a `Join` of a panic, `SessionStart with the source ` and the text of its source, and the `Debug` text of each other error.
    fn join_text(error: BenchError) -> String {
        match error {
            BenchError::Join(error) if error.is_panic() => format!(
                "Join with the panic {:?}",
                payload_text(&*error.into_panic())
            ),
            BenchError::SessionStart { source } => {
                format!("SessionStart with the source {}", join_text(*source))
            }
            other => format!("{other:?}"),
        }
    }

    /// A short text of what `measure_on::<P>` of `cell` with no warm-up call and 1 sample gives: `the panic ` and the text of the payload for a panic that resumes, the `join_text` of an error, and the `Debug` text of a measurement.
    fn panic_text<P: HandValue>(cell: &Cell) -> String {
        match catch_unwind(AssertUnwindSafe(|| measure_on::<P>(cell, 0, 1))) {
            Err(payload) => format!("the panic {:?}", payload_text(&*payload)),
            Ok(Err(error)) => join_text(error),
            Ok(Ok(measurement)) => format!("Ok({measurement:?})"),
        }
    }

    #[test]
    fn a_panic_of_a_rule_returns_as_join_or_resumes() {
        let mut failures: Vec<String> = Vec::new();
        let mut rows: Vec<(&str, Kind, Drive, String, &str)> = Vec::new();
        for (drive, expected) in [
            (Drive::Spawned, "Join with the panic \"bomb\""),
            (Drive::Direct, "the panic \"bomb\""),
        ] {
            rows.push((
                "Bomb",
                Kind::Run,
                drive,
                panic_text::<Bomb>(&small_cell(Kind::Run, drive)),
                expected,
            ));
        }
        for kind in [Kind::Update, Kind::UpdateNormalized] {
            for (drive, expected) in [
                (
                    Drive::Spawned,
                    "SessionStart with the source Join with the panic \"bomb\"",
                ),
                (Drive::Direct, "the panic \"bomb\""),
            ] {
                rows.push((
                    "Bomb",
                    kind,
                    drive,
                    panic_text::<Bomb>(&small_cell(kind, drive)),
                    expected,
                ));
            }
            for (drive, expected) in [
                (Drive::Spawned, "Join with the panic \"armed\""),
                (Drive::Direct, "the panic \"armed\""),
            ] {
                ARMED.store(false, Ordering::SeqCst);
                rows.push((
                    "Armed",
                    kind,
                    drive,
                    panic_text::<Armed>(&small_cell(kind, drive)),
                    expected,
                ));
            }
        }
        for (carrier, kind, drive, observed, expected) in rows {
            if observed != expected {
                failures.push(format!(
                    "{carrier}, Kind::{kind:?}, Drive::{drive:?}: observed {observed}, expected {expected}"
                ));
            }
        }
        assert!(
            failures.is_empty(),
            "{} mismatch(es):\n{}",
            failures.len(),
            failures.join("\n")
        );
    }

    /// A carrier whose methods each return `Flat`, whose `div_checked` returns `None`, and whose `same_bits` is `false` for each pair. Two values are one value by `==`.
    #[derive(Debug, Clone, PartialEq)]
    struct Flat;

    impl Semiring for Flat {
        fn zero() -> Self {
            Self
        }

        fn one() -> Self {
            Self
        }

        fn add(&self, _other: &Self) -> Self {
            Self
        }

        fn mul(&self, _other: &Self) -> Self {
            Self
        }
    }

    impl ProbCarrier for Flat {
        fn div_checked(&self, _other: &Self) -> Option<Self> {
            None
        }
    }

    impl HandValue for Flat {
        fn unit_fraction(_c: usize) -> Self {
            Self
        }

        fn same_bits(&self, _other: &Self) -> bool {
            false
        }

        fn text(&self) -> String {
            "flat".to_owned()
        }
    }

    /// A short text of `error`: `Engine(Rule)`, `BeliefEntry(variable, entry)`, `SessionStart(` with the text of its source and `)`, and the `Debug` text of each other error.
    fn error_text(error: &BenchError) -> String {
        match error {
            BenchError::SessionStart { source } => format!("SessionStart({})", error_text(source)),
            BenchError::Engine(EngineError::Rule { .. }) => "Engine(Rule)".to_owned(),
            BenchError::BeliefEntry {
                variable, entry, ..
            } => format!("BeliefEntry({variable}, {entry})"),
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn a_failed_session_start_returns_as_session_start() {
        let mut failures: Vec<String> = Vec::new();
        for drive in [Drive::Spawned, Drive::Direct] {
            for (kind, expected) in [
                (Kind::Run, "BeliefEntry(0, 0)"),
                (Kind::RunNormalized, "Engine(Rule)"),
                (Kind::Update, "SessionStart(BeliefEntry(0, 0))"),
                (Kind::UpdateNormalized, "SessionStart(Engine(Rule))"),
            ] {
                let observed = match measure_on::<Flat>(&small_cell(kind, drive), 0, 1) {
                    Ok(measurement) => format!("Ok({measurement:?})"),
                    Err(error) => error_text(&error),
                };
                if observed != expected {
                    failures.push(format!(
                        "Kind::{kind:?}, Drive::{drive:?}: observed {observed}, expected {expected}"
                    ));
                }
            }
        }
        assert!(
            failures.is_empty(),
            "{} mismatch(es):\n{}",
            failures.len(),
            failures.join("\n")
        );
    }
}
