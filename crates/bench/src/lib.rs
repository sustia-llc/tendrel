//! The harness of the scaling measurements of the engine: the three models `uniform_chain`, `uniform_tree` and `uniform_star`, the hidden Markov model of the family `Family::Hmm`, read from the files under `HMM_DATA`, `read_hmm_cell`, which reads the model, the symbols and the posteriors of one cell of that family, the type `Cell` of one measurement, `measure`, which times the runs of one cell with `Instant` and checks each belief of each run against its hand value, and `write_grid`, which measures the rows of a grid in order and writes the header `COLUMNS` and one line for each row.

use std::fmt;
use std::hint::black_box;
use std::io::{self, Write};
use std::iter::repeat_n;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{
    Engine, EngineError, Executor, ExecutorError, Outcome, ReactiveScheduler, Scheduler, Session,
    StaticScheduler, run, run_normalized,
};
use tendrel_graph::{FactorGraph, FactorId, GraphError, HmmError, HmmModel, ScheduleError, levels};
use thiserror::Error;
use tokio::runtime::{Builder, Runtime};
use tokio::task::JoinError;
use tokio_util::sync::CancellationToken;

/// The count of the warm-up calls of a cell in each grid but `smoke`.
pub const DEFAULT_WARMUPS: usize = 2;

/// The count of the samples of a cell in each grid but `smoke`.
pub const DEFAULT_SAMPLES: usize = 15;

/// The seed in the names of the files of `Family::Hmm`.
pub const HMM_SEED: u64 = 1;

/// The folder of the files of `Family::Hmm`: `model-K<c>-s<HMM_SEED>.txt`, `obs-K<c>-T<size>-s<HMM_SEED>.txt` and `fb-K<c>-T<size>-s<HMM_SEED>.txt`.
pub const HMM_DATA: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/julia/data");

/// The greatest absolute difference of a belief entry of `Family::Hmm` from its hand value.
pub const HMM_BOUND: f64 = 1e-14;

/// The columns of the header line of `write_grid`, in order.
pub const COLUMNS: [&str; 19] = [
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
    "rule_calls",
];

/// The family of a model: which of the three uniform functions builds its graph, or the hidden Markov model of the files under `HMM_DATA`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Family {
    /// `uniform_chain`. The size is the count `n` of the variables.
    Chain,
    /// `uniform_tree`. The size is the depth `d`.
    Tree,
    /// `uniform_star`. The size is the count `n` of the variables.
    Star,
    /// The hidden Markov model of `K` states and `T` steps, for `T` of 1 or more. The size is `T` and `c` is `K`. The model is read from `<HMM_DATA>/model-K<c>-s<HMM_SEED>.txt`: `K` on line 1, the `K` entries of `p0` on line 2, the `K` rows of `Tr` and then the `K` rows of `Em`, where `Tr[i][j]` is `p(x' = j | x = i)` and `Em[i][o]` is `p(y = o | x = i)`. The symbols are read from `<HMM_DATA>/obs-K<c>-T<size>-s<HMM_SEED>.txt`: `T` on line 1 and the `T` symbols `y_t` below `K` on line 2. The graph is `HmmModel::to_graph` of the model of `K` states and `K` symbols over the `T` symbols: it has `T` variables of cardinality `K` and the factors, in order: `[x_0]` with `p0`; for `t` from 1 to `T - 1`, `[x_{t-1}, x_t]` with `Tr` in row-major order; for `t` from 0 to `T - 1`, `[x_t]` whose entry `i` is `Em[i][y_t]`. The hand value of the entry `i` of the belief of `x_t` is the entry `i` of the line `t + 1` of `<HMM_DATA>/fb-K<c>-T<size>-s<HMM_SEED>.txt`, and a belief entry passes when its absolute difference from the hand value is at most `HMM_BOUND`. A cell of this family takes the kind `RunNormalized` or `BuildRunNormalized` and the carrier `F64`.
    Hmm,
}

impl fmt::Display for Family {
    /// Writes `chain`, `tree`, `star` or `hmm`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Chain => "chain",
            Self::Tree => "tree",
            Self::Star => "star",
            Self::Hmm => "hmm",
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

/// The function of the engine that a call of a cell runs, and the graph that it runs on. The model is the graph of the family and the size of the cell, and the changed model is that graph with each entry of factor 0 set to `u + u` (`Semiring::add`). The hand values below are those of the three uniform families. For `Family::Hmm` the hand values are those that `Family::Hmm` states, and only `RunNormalized` and `BuildRunNormalized` run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `run` with `StaticScheduler` on the model. The hand value of each belief entry is the one of the carrier.
    Run,
    /// `run_normalized` with `StaticScheduler` on the model. The hand value of each belief entry is `u`.
    RunNormalized,
    /// `FactorGraph::new` of the cardinalities and the factors of the model, then `run_normalized` with `StaticScheduler` on that graph in an `Arc`, each inside the clock. The cardinalities and the factors are made before each call, outside the clock. The hand value of each belief entry is `u`.
    BuildRunNormalized,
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
            Self::RunNormalized
                | Self::BuildRunNormalized
                | Self::RunNormalizedChanged
                | Self::UpdateNormalized
        )
    }

    /// Whether the kind runs on the changed model.
    fn changed(self) -> bool {
        !matches!(
            self,
            Self::Run | Self::RunNormalized | Self::BuildRunNormalized
        )
    }

    /// Whether the kind builds the graph inside the clock.
    fn built(self) -> bool {
        matches!(self, Self::BuildRunNormalized)
    }

    /// Whether a cell of `Family::Hmm` takes the kind.
    fn hmm(self) -> bool {
        matches!(self, Self::RunNormalized | Self::BuildRunNormalized)
    }

    /// Whether the kind runs `Session::update`.
    fn update(self) -> bool {
        matches!(self, Self::Update | Self::UpdateNormalized)
    }
}

impl fmt::Display for Kind {
    /// Writes `run`, `run_normalized`, `build_run_normalized`, `run_changed`, `run_normalized_changed`, `update` or `update_normalized`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Run => "run",
            Self::RunNormalized => "run_normalized",
            Self::BuildRunNormalized => "build_run_normalized",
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

/// One cell of a grid: a model, a carrier, a function of the engine, and the runtime and the pool that run it. The model is one of the three uniform models or, for `Family::Hmm`, the hidden Markov model of `K = c` states and `T = size` steps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cell {
    /// The family of the model.
    pub family: Family,
    /// The size of the model: `n` for a chain or a star, `d` for a tree, and `T` for a hidden Markov model.
    pub size: usize,
    /// The cardinality of each variable, a power of two. For a uniform model the table entry `u` is `1 / c`, and for a hidden Markov model `c` is `K`.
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

/// What `measure` returns for one cell: six counts and the time of each sample.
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
    /// The count of the messages of the schedule of the kind of the cell plus the count of the variables of the graph. The schedule is `levels(graph)` of the graph that the kind runs on for a kind that runs with `StaticScheduler`, and `ReactiveScheduler.schedule` of the model with factor 0 for `Kind::Update` and `Kind::UpdateNormalized`. `measure` computes it from the scheduler before the first call, and no call is counted for it.
    pub rule_calls: usize,
    /// The time of each sample in nanoseconds, in the order of the calls.
    pub times_ns: Vec<u128>,
    /// The least value of `times_ns`.
    pub min_ns: u128,
    /// The value at the position `(k - 1) / 2` of `times_ns` in increasing order, where `k` is the count of the samples and the division is that of integers. With 15 samples it is the 8th in order.
    pub median_ns: u128,
    /// The greatest value of `times_ns`.
    pub max_ns: u128,
}

/// The reason for which a model builds no graph, `read_hmm_cell` returns no cell, `measure` returns no measurement, or `write_grid` stops.
#[derive(Debug, Error)]
pub enum BenchError {
    /// The size `size` of a model of `family` is below `least`, the least size of that family.
    #[error("the family {family} has no model of size {size}: the least size is {least}")]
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
    /// `levels` returned the error `0` for the graph of the cell, or `ReactiveScheduler.schedule` returned it for the model of a cell of `Kind::Update` or of `Kind::UpdateNormalized` with factor 0.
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
    /// A cell of `Family::Hmm` has the kind `kind` or the carrier `carrier`, and the family takes only the kinds `RunNormalized` and `BuildRunNormalized` on the carrier `F64`.
    #[error(
        "the family hmm takes run_normalized or build_run_normalized on f64, observed {kind} on {carrier}"
    )]
    HmmCell { kind: Kind, carrier: Carrier },
    /// The file `path` of a cell of `Family::Hmm` was not read, with the error `source`.
    #[error("the file {path} was not read")]
    HmmRead {
        path: PathBuf,
        #[source]
        source: io::Error,
    },
    /// The line `line`, counted from 1, of the file `path` of a cell of `Family::Hmm` has the failure `failure`.
    #[error("{path}, line {line}: {failure}")]
    HmmParse {
        path: PathBuf,
        line: usize,
        failure: HmmParseFailure,
    },
    /// `HmmModel::new` returned the error `source` for the tables of a cell of `Family::Hmm`, or `HmmModel::to_graph` returned it for the symbols of the cell.
    #[error("the model of the cell was not built")]
    HmmModel {
        #[from]
        source: HmmError,
    },
    /// The entry `entry` of the belief of the variable at the position `variable` is `observed`, and its absolute difference from the hand value `expected` is not at most `bound`, or one of the two values is NaN.
    #[error(
        "entry {entry} of the belief of variable {variable}: observed {observed:e}, expected {expected:e}, not within {bound:e}"
    )]
    BeliefBound {
        variable: usize,
        entry: usize,
        observed: f64,
        expected: f64,
        bound: f64,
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

/// What failed on one line of a file of `Family::Hmm`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HmmParseFailure {
    /// The file has no line at this position.
    MissingLine,
    /// The file holds `observed` lines and its format holds `expected` lines. The line is the first one past the `expected` lines.
    LineCount { observed: usize, expected: usize },
    /// The token `token` at the position `entry`, counted from 1, is not a number of the kind that the line holds.
    NotANumber { entry: usize, token: String },
    /// The line holds `observed` entries, and its format holds `expected` entries.
    EntryCount { observed: usize, expected: usize },
    /// The symbol `symbol` at the position `entry`, counted from 1, is not below `k`.
    Symbol {
        entry: usize,
        symbol: usize,
        k: usize,
    },
    /// The count `observed` on the line, `K` or `T`, is not the count `expected` of the cell.
    Count { observed: usize, expected: usize },
}

impl fmt::Display for HmmParseFailure {
    /// Writes one sentence that names the failure and its values.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingLine => f.write_str("the line is missing"),
            Self::LineCount { observed, expected } => {
                write!(f, "the file holds {observed} lines, expected {expected}")
            }
            Self::NotANumber { entry, token } => {
                write!(f, "the token {entry} {token:?} is not a number")
            }
            Self::EntryCount { observed, expected } => {
                write!(f, "the line holds {observed} entries, expected {expected}")
            }
            Self::Symbol { entry, symbol, k } => {
                write!(f, "the symbol {entry}, {symbol}, is not below {k}")
            }
            Self::Count { observed, expected } => {
                write!(
                    f,
                    "the count {observed} is not the count {expected} of the cell"
                )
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

/// The cardinalities and the factors of a graph, the two arguments of `FactorGraph::new`.
type Factors<R> = (Vec<usize>, Vec<(Vec<usize>, Vec<R>)>);

/// The family of a uniform model.
#[derive(Debug, Clone, Copy)]
enum Shape {
    /// `uniform_chain`.
    Chain,
    /// `uniform_tree`.
    Tree,
    /// `uniform_star`.
    Star,
}

impl Shape {
    /// The shape of `family`, and `None` for `Family::Hmm`.
    fn of(family: Family) -> Option<Self> {
        match family {
            Family::Chain => Some(Self::Chain),
            Family::Tree => Some(Self::Tree),
            Family::Star => Some(Self::Star),
            Family::Hmm => None,
        }
    }

    /// The family of the shape.
    fn family(self) -> Family {
        match self {
            Self::Chain => Family::Chain,
            Self::Tree => Family::Tree,
            Self::Star => Family::Star,
        }
    }
}

/// The cardinalities and the factors of the graph of `variables` variables of cardinality `c` where, for `i` from 1 to `variables - 1`, the factor at the position `i - 1` has the scope `[parent(i), i]` and a table of `c * c` entries, each `first` for the factor at the position 0 and `u` for each other factor. It returns `TableSize` when `c * c` overflows `usize`.
fn pairwise<R: Semiring>(
    variables: usize,
    c: usize,
    u: &R,
    first: &R,
    parent: impl Fn(usize) -> usize,
) -> Result<Factors<R>, BenchError> {
    let entries = c.checked_mul(c).ok_or(BenchError::TableSize { c })?;
    let factors = (1..variables)
        .map(|i| {
            let entry = if i == 1 { first } else { u };
            (vec![parent(i), i], vec![entry.clone(); entries])
        })
        .collect();
    Ok((vec![c; variables], factors))
}

/// The cardinalities and the factors of the graph of `uniform_chain`, `uniform_tree` or `uniform_star` for `shape`, with `size`, `c` and `u`, where each entry of the factor at the position 0 is `first`. It returns the errors of that function before `FactorGraph::new`.
fn model_factors<R: Semiring>(
    shape: Shape,
    size: usize,
    c: usize,
    u: &R,
    first: &R,
) -> Result<Factors<R>, BenchError> {
    let least = match shape {
        Shape::Chain => 2,
        Shape::Tree => 1,
        Shape::Star => 3,
    };
    if size < least {
        return Err(BenchError::Size {
            family: shape.family(),
            size,
            least,
        });
    }
    match shape {
        Shape::Chain => pairwise(size, c, u, first, |i| i - 1),
        Shape::Tree => {
            let variables = size
                .checked_add(1)
                .and_then(|shift| u32::try_from(shift).ok())
                .and_then(|shift| 1usize.checked_shl(shift))
                .map(|power| power - 1)
                .ok_or(BenchError::VariableCount { d: size })?;
            pairwise(variables, c, u, first, |i| (i - 1) / 2)
        }
        Shape::Star => pairwise(size, c, u, first, |_| 0),
    }
}

/// The graph of `uniform_chain`, `uniform_tree` or `uniform_star` for `shape`, with `size`, `c` and `u`, where each entry of the factor at the position 0 is `first`. It returns the errors of that function.
fn model<R: Semiring>(
    shape: Shape,
    size: usize,
    c: usize,
    u: &R,
    first: &R,
) -> Result<FactorGraph<R>, BenchError> {
    let (cardinalities, factors) = model_factors(shape, size, c, u, first)?;
    Ok(FactorGraph::new(cardinalities, factors)?)
}

/// The chain of `n` variables of cardinality `c`, for `n` of 2 or more: for `i` from 1 to `n - 1`, one factor on `[i - 1, i]` with `c * c` entries `u`. It returns `Size` for `n` below 2, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_chain<R: Semiring>(n: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    model(Shape::Chain, n, c, u, u)
}

/// The binary tree of depth `d` with `V = 2^(d+1) - 1` variables of cardinality `c`, for `d` of 1 or more: for `i` from 1 to `V - 1`, one factor on `[(i - 1) / 2, i]` with `c * c` entries `u`, where the division is that of integers. It returns `Size` for `d` of 0, `VariableCount` when `2^(d+1)` overflows `usize`, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_tree<R: Semiring>(d: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    model(Shape::Tree, d, c, u, u)
}

/// The star of `n` variables of cardinality `c`, for `n` of 3 or more: for `i` from 1 to `n - 1`, one factor on `[0, i]` with `c * c` entries `u`. It returns `Size` for `n` below 3, and `TableSize` when `c * c` overflows `usize`.
pub fn uniform_star<R: Semiring>(n: usize, c: usize, u: &R) -> Result<FactorGraph<R>, BenchError> {
    model(Shape::Star, n, c, u, u)
}

/// One cell of `Family::Hmm` as its three files hold it, the value of `read_hmm_cell`.
#[derive(Debug, Clone, PartialEq)]
pub struct HmmData {
    /// The model of `K` states and `K` symbols: `p0` as the start vector, the rows of `Tr` as the transition and the rows of `Em` as the emission, each in the order of the model file.
    pub model: HmmModel<f64>,
    /// The `T` symbols `y_t` of the symbol file, each below `K`, in the order of the steps.
    pub symbols: Vec<usize>,
    /// The `T` lines of the posterior file in order: the line at the position `t` holds the `K` entries of the hand value of the belief of `x_t`.
    pub posteriors: Vec<Vec<f64>>,
}

/// The cell of `Family::Hmm` with `K = k` states and `T = t` steps, read and parsed from the model file, the symbol file and the posterior file that `Family::Hmm` names, in that order, for each `k` and each `t`. It returns `HmmRead` with the first file that is not read, `HmmParse` with the first line of a file that its format rejects, and `HmmModel` for an error of `HmmModel::new` on the tables of the model file.
pub fn read_hmm_cell(k: usize, t: usize) -> Result<HmmData, BenchError> {
    read_hmm_cell_in(Path::new(HMM_DATA), k, t)
}

/// The cell of `read_hmm_cell` for `k` and `t`, where the three files are read from the folder `data` in place of `HMM_DATA`.
fn read_hmm_cell_in(data: &Path, k: usize, t: usize) -> Result<HmmData, BenchError> {
    let [model_path, obs_path, fb_path] = hmm_paths(data, k, t);
    let model = parse_hmm_model(&hmm_read(&model_path)?, &model_path, k)?;
    let symbols = parse_hmm_obs(&hmm_read(&obs_path)?, &obs_path, k, t)?;
    let posteriors = parse_hmm_posteriors(&hmm_read(&fb_path)?, &fb_path, k, t)?;
    Ok(HmmData {
        model,
        symbols,
        posteriors,
    })
}

/// The paths of the model file, the symbol file and the posterior file of a cell of `Family::Hmm` with `k` states and `t` steps, in the folder `data` with `HMM_SEED`.
fn hmm_paths(data: &Path, k: usize, t: usize) -> [PathBuf; 3] {
    [
        data.join(format!("model-K{k}-s{HMM_SEED}.txt")),
        data.join(format!("obs-K{k}-T{t}-s{HMM_SEED}.txt")),
        data.join(format!("fb-K{k}-T{t}-s{HMM_SEED}.txt")),
    ]
}

/// The text of the file `path`, or `HmmRead` with the path and the error of the read.
fn hmm_read(path: &Path) -> Result<String, BenchError> {
    std::fs::read_to_string(path).map_err(|source| BenchError::HmmRead {
        path: path.to_path_buf(),
        source,
    })
}

/// `HmmParse` with `path`, the line at the 0-based position `index`, and `failure`.
fn parse_error(path: &Path, index: usize, failure: HmmParseFailure) -> BenchError {
    BenchError::HmmParse {
        path: path.to_path_buf(),
        line: index + 1,
        failure,
    }
}

/// The lines of `text`, when it holds `expected` of them. It returns `MissingLine` for the first missing line and `LineCount` for one line or more past `expected`, each with `path`.
fn hmm_lines<'a>(text: &'a str, expected: usize, path: &Path) -> Result<Vec<&'a str>, BenchError> {
    let lines: Vec<&str> = text.lines().collect();
    if lines.len() < expected {
        return Err(parse_error(path, lines.len(), HmmParseFailure::MissingLine));
    }
    if lines.len() > expected {
        return Err(parse_error(
            path,
            expected,
            HmmParseFailure::LineCount {
                observed: lines.len(),
                expected,
            },
        ));
    }
    Ok(lines)
}

/// The count on the line at the 0-based position `index` of `lines`, when it is `expected`. It returns `MissingLine`, `NotANumber` or `Count`, each with `path` and the line.
fn hmm_count(lines: &[&str], index: usize, expected: usize, path: &Path) -> Result<(), BenchError> {
    let text = lines
        .get(index)
        .ok_or_else(|| parse_error(path, index, HmmParseFailure::MissingLine))?;
    let observed = text.parse::<usize>().map_err(|_| {
        parse_error(
            path,
            index,
            HmmParseFailure::NotANumber {
                entry: 1,
                token: (*text).to_owned(),
            },
        )
    })?;
    if observed != expected {
        return Err(parse_error(
            path,
            index,
            HmmParseFailure::Count { observed, expected },
        ));
    }
    Ok(())
}

/// The `count` numbers of the line at the 0-based position `index` of `lines`, separated by one space, each parsed with `str::parse::<T>`. It returns `NotANumber` for the first token that does not parse and `EntryCount` for another count of tokens, each with `path` and the line.
fn hmm_numbers<T: std::str::FromStr>(
    lines: &[&str],
    index: usize,
    count: usize,
    path: &Path,
) -> Result<Vec<T>, BenchError> {
    let text = lines
        .get(index)
        .ok_or_else(|| parse_error(path, index, HmmParseFailure::MissingLine))?;
    let values = text
        .split(' ')
        .enumerate()
        .map(|(position, token)| {
            token.parse::<T>().map_err(|_| {
                parse_error(
                    path,
                    index,
                    HmmParseFailure::NotANumber {
                        entry: position + 1,
                        token: token.to_owned(),
                    },
                )
            })
        })
        .collect::<Result<Vec<T>, BenchError>>()?;
    if values.len() != count {
        return Err(parse_error(
            path,
            index,
            HmmParseFailure::EntryCount {
                observed: values.len(),
                expected: count,
            },
        ));
    }
    Ok(values)
}

/// The model of the text `text` of the file `path`, with `k` states and `k` symbols: `k` on line 1, `p0` on line 2, then the `k` rows of `Tr` and the `k` rows of `Em`, each of `k` entries, and no other line. The start vector is `p0`, the transition holds the rows of `Tr` in order, and the emission holds the rows of `Em` in order. It returns `HmmParse` with `path` and the first failing line, and `HmmModel` for an error of `HmmModel::new`. After the check of line 1, a line count `2 + 2 * k` that overflows `usize` returns as `MissingLine` with the first line that the text does not hold.
fn parse_hmm_model(text: &str, path: &Path, k: usize) -> Result<HmmModel<f64>, BenchError> {
    let all: Vec<&str> = text.lines().collect();
    hmm_count(&all, 0, k, path)?;
    let line_count = k
        .checked_mul(2)
        .and_then(|rows| rows.checked_add(2))
        .ok_or_else(|| parse_error(path, all.len(), HmmParseFailure::MissingLine))?;
    let lines = hmm_lines(text, line_count, path)?;
    let p0 = hmm_numbers(&lines, 1, k, path)?;
    let mut tr: Vec<f64> = Vec::new();
    for i in 0..k {
        tr.extend(hmm_numbers::<f64>(&lines, 2 + i, k, path)?);
    }
    let mut em: Vec<f64> = Vec::new();
    for i in 0..k {
        em.extend(hmm_numbers::<f64>(&lines, 2 + k + i, k, path)?);
    }
    Ok(HmmModel::new(k, k, p0, tr, em)?)
}

/// The `t` symbols of the text `text` of the file `path`: `t` on line 1 and `t` symbols below `k` on line 2, and no other line. It returns `HmmParse` with `path` and the first failing line.
fn parse_hmm_obs(text: &str, path: &Path, k: usize, t: usize) -> Result<Vec<usize>, BenchError> {
    let all: Vec<&str> = text.lines().collect();
    hmm_count(&all, 0, t, path)?;
    let lines = hmm_lines(text, 2, path)?;
    let symbols: Vec<usize> = hmm_numbers(&lines, 1, t, path)?;
    if let Some((position, &symbol)) = symbols.iter().enumerate().find(|&(_, &s)| s >= k) {
        return Err(parse_error(
            path,
            1,
            HmmParseFailure::Symbol {
                entry: position + 1,
                symbol,
                k,
            },
        ));
    }
    Ok(symbols)
}

/// The `t` posteriors of the text `text` of the file `path`: `t` lines of `k` entries, and no other line. It returns `HmmParse` with `path` and the first failing line.
fn parse_hmm_posteriors(
    text: &str,
    path: &Path,
    k: usize,
    t: usize,
) -> Result<Vec<Vec<f64>>, BenchError> {
    let lines = hmm_lines(text, t, path)?;
    (0..t)
        .map(|index| hmm_numbers(&lines, index, k, path))
        .collect()
}

/// The cardinalities of `graph`, and the scope and the table of each factor of `graph` in the order of the factor positions.
fn factors_of<P: Clone>(graph: &FactorGraph<P>) -> Factors<P> {
    let factors = graph
        .factors()
        .map(|id| {
            let (scope, table) = graph
                .factor(id)
                .expect("invariant: `factors` gives the identifier of each factor of `graph`");
            (scope.to_vec(), table.to_vec())
        })
        .collect();
    (graph.cardinalities().to_vec(), factors)
}

/// What `measure` needs of a carrier: the value of `1 / c`, the test of two values by bits, the text of a value, and the plan of a cell of `Family::Hmm`.
trait HandValue: ProbCarrier + 'static {
    /// The value of `1 / c` in the carrier, for `c` of 1 or more.
    fn unit_fraction(c: usize) -> Self;
    /// Whether `self` and `other` are one value: by bits on `f64`, and by `==` on `Exact`.
    fn same_bits(&self, other: &Self) -> bool;
    /// The text of the value. Two values have one text exactly when `same_bits` holds for them.
    fn text(&self) -> String;
    /// The plan of `cell`, a cell of `Family::Hmm` of a size of 1 or more, whose files are in the folder `data`. On a carrier other than `f64` it returns `HmmCell` with the kind and the carrier of the cell.
    fn hmm_plan(cell: &Cell, _data: &Path) -> Result<Plan<Self>, BenchError> {
        Err(BenchError::HmmCell {
            kind: cell.kind,
            carrier: cell.carrier,
        })
    }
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

    /// Reads and parses the model file, the symbol file and the posterior file of `cell` in the folder `data`, in that order, and builds the graph of `Family::Hmm` once, with `HmmModel::to_graph`. For `Kind::BuildRunNormalized` the plan also holds the cardinalities and the factors of that graph. The check of the beliefs is `check_near` against the posteriors with `HMM_BOUND`. It returns `HmmRead`, `HmmParse` or `HmmModel`.
    fn hmm_plan(cell: &Cell, data: &Path) -> Result<Plan<Self>, BenchError> {
        let (k, t) = (cell.c, cell.size);
        let HmmData {
            model,
            symbols,
            posteriors,
        } = read_hmm_cell_in(data, k, t)?;
        let graph = model.to_graph(&symbols)?;
        let build = cell.kind.built().then(|| factors_of(&graph));
        Ok(Plan {
            graph: Arc::new(graph),
            build,
            session: None,
            check: Box::new(move |beliefs| check_near(t, k, beliefs, &posteriors, HMM_BOUND)),
        })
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

/// The measurement of `cell` from `warmups` calls with no record and then `samples` calls, for each cell and each pair of counts. The checks run in the order `ZeroPool`, `Cardinality`, `Workers`, `NoSamples`. For `Family::Hmm` the next checks are `HmmCell`, for a kind other than `Kind::RunNormalized` and `Kind::BuildRunNormalized` or a carrier other than `Carrier::F64`, and `Size`, for a size of 0. Then, for `Family::Hmm`, it reads and parses the model file, the symbol file and the posterior file that `Family::Hmm` names, in that order and once, as `read_hmm_cell` does, and an error of one of them returns as `HmmRead`, `HmmParse` or `HmmModel`. Then it builds, once, the graph of the model, for `Family::Hmm` with `HmmModel::to_graph`, and the graph of the changed model for a kind that runs on it, the schedule `levels(graph)` of the graph that the kind runs on, for `Kind::Update` and `Kind::UpdateNormalized` the schedule `ReactiveScheduler.schedule` of the model with factor 0, the executor with `Executor::with_num_threads(cell.pool)`, the tokio runtime of the flavor and an engine on the executor, and an error of one of them returns as `Size`, `VariableCount`, `TableSize`, `Graph`, `HmmModel`, `Schedule`, `Executor` or `Runtime`. For `Kind::Update` and `Kind::UpdateNormalized`, before each call and outside the clock, it builds a session on the executor with `Session::start` or `Session::start_normalized` of the model and a new `CancellationToken`, in one `block_on`: inside a task of `tokio::spawn` with `Drive::Spawned`, whose handle the `block_on` awaits, and polled by the `block_on` with `Drive::Direct`. An error of the handle returns as `SessionStart` with the source `Join`. An error of the start returns as `SessionStart` with the source `Engine`, and the beliefs of its outcome are checked against the hand value of `Kind::Run` or of `Kind::RunNormalized` as below, where a failure returns as `SessionStart` with the source `BeliefCount`, `BeliefLength` or `BeliefEntry`. Then `Session::set_table` gives factor 0 the table of the changed model. For `Kind::BuildRunNormalized`, before each call and outside the clock, it copies the cardinalities and the factors of the model. A call is one `block_on` of the runtime. Inside it, the clock is an `Instant` that starts before the call of the engine, and for `Kind::BuildRunNormalized` before `FactorGraph::new` of the copy, and stops after its await and after the result went through `std::hint::black_box`, before the result is checked and dropped. After each call, warm-up or sample, the result is checked outside the clock: an error of the run returns as `Join` or `Engine`, and a list of beliefs that has not one belief for each variable, with one entry with the bits of the hand value for each value of the variable, returns as `BeliefCount`, `BeliefLength` or `BeliefEntry`. For `Family::Hmm` an entry whose absolute difference from its hand value is not at most `HMM_BOUND`, or is NaN, returns as `BeliefBound` in place of `BeliefEntry`. The hand value of each kind is the one that `Kind` states, and for `Family::Hmm` the one that `Family::Hmm` states. The measurement holds the time of each sample, the count of the warm-up calls that ran, the counts `messages` and `pool_calls` of the last sample, and `rule_calls`: the count of the messages of `ReactiveScheduler.schedule` of the model with factor 0 for `Kind::Update` and `Kind::UpdateNormalized`, and of `levels(graph)` for each other kind, plus the count of the variables. `rule_calls` is computed once from that schedule, outside the clock, and no call is counted for it. With `Drive::Spawned`, a panic of a rule in the start of a session returns as `SessionStart` with the source `Join`, and a panic of a rule in a call returns as `Join`. With `Drive::Direct`, a panic of a rule in the start of a session or in a call resumes in `measure`.
pub fn measure(cell: &Cell, warmups: usize, samples: usize) -> Result<Measurement, BenchError> {
    measure_in(Path::new(HMM_DATA), cell, warmups, samples)
}

/// The measurement of `measure` for `cell`, `warmups` and `samples`, where a cell of `Family::Hmm` reads its three files from the folder `data` in place of `HMM_DATA`.
fn measure_in(
    data: &Path,
    cell: &Cell,
    warmups: usize,
    samples: usize,
) -> Result<Measurement, BenchError> {
    match cell.carrier {
        Carrier::F64 => measure_on::<f64>(data, cell, warmups, samples),
        Carrier::Exact => measure_on::<Exact>(data, cell, warmups, samples),
    }
}

/// Writes to `out` the header line, the names of `COLUMNS`, and then, for each row of `rows` in order, the line of its measurement `measure(&row.cell, row.warmups, row.samples)`, for each list of rows and each writer. A line ends with `\n` and holds 19 columns with a tab between two columns: the family, the size, the variable count, `c`, the carrier, the kind, the drive, the flavor, the worker count and the pool size of the cell, the counts of the warm-up calls and of the samples, `min_ns`, `median_ns` and `max_ns`, the counts of the levels, of the messages and of the pool calls, and `rule_calls`. It flushes `out` after each line, and it measures a row after the line of the row before it is flushed. It returns at the first error: `Row` with the row, its columns and the error of `measure`, with no line for that row, or `Write` with the step, `Header`, `Line` with the row and its columns, `Flush` for the flush after the header line, or `LineFlush` with the row and its columns, and the error of the writer.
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
            measured.rule_calls.to_string(),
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

/// The steps of `measure` on the carrier `P`, where a cell of `Family::Hmm` reads its three files from the folder `data`.
fn measure_on<P: HandValue>(
    data: &Path,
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
    let plan = match Shape::of(cell.family) {
        Some(shape) => uniform_plan::<P>(cell, shape)?,
        None => {
            if !cell.kind.hmm() || cell.carrier != Carrier::F64 {
                return Err(BenchError::HmmCell {
                    kind: cell.kind,
                    carrier: cell.carrier,
                });
            }
            if cell.size < 1 {
                return Err(BenchError::Size {
                    family: cell.family,
                    size: cell.size,
                    least: 1,
                });
            }
            P::hmm_plan(cell, data)?
        }
    };
    let Plan {
        graph,
        build,
        session: change,
        check,
    } = plan;
    let variables = graph.cardinalities().len();
    let schedule = levels(&graph)?;
    let level_count = schedule.levels().len();
    let scheduled = match &change {
        Some(SessionPlan { base, first, .. }) => {
            ReactiveScheduler.schedule(base, &[*first])?.message_count()
        }
        None => schedule.message_count(),
    };
    let rule_calls = scheduled + variables;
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
        let start = if let Some(SessionPlan {
            base,
            model_hand,
            first,
            table,
        }) = &change
        {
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
            check_beliefs(variables, cell.c, session.outcome().beliefs(), model_hand)
                .map_err(start_failed)?;
            session.set_table(*first, table.clone()).expect(
                "invariant: `first` is a factor of the model, and `table` has the length of its table",
            );
            Start::Session(session)
        } else if let Some(factors) = &build {
            Start::Build(factors.clone())
        } else {
            Start::Graph(Arc::clone(&graph))
        };
        let before = executor.submitted();
        let (elapsed, ran) = one_call(cell, &runtime, &engine, start)?;
        pool_calls = executor.submitted() - before;
        let outcome = ran.outcome();
        check(outcome.beliefs())?;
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
        rule_calls,
        times_ns,
        min_ns,
        median_ns,
        max_ns,
    })
}

/// The check of the beliefs of one call: `Ok`, or the first failure.
type Check<P> = Box<dyn Fn(&[Vec<P>]) -> Result<(), BenchError>>;

/// What the calls of a cell run on and how their beliefs are checked, built once by `measure_on` before the first call.
struct Plan<P> {
    /// The graph that a call of `Kind::Run`, `Kind::RunNormalized`, `Kind::RunChanged` or `Kind::RunNormalizedChanged` runs on. The measurement counts its variables and its levels, and for each of these kinds and for `Kind::BuildRunNormalized` the messages of its schedule.
    graph: Arc<FactorGraph<P>>,
    /// For `Kind::BuildRunNormalized`, the cardinalities and the factors of `graph`, of which each call gets a copy.
    build: Option<Factors<P>>,
    /// For `Kind::Update` and `Kind::UpdateNormalized`, the session that each call starts and changes.
    session: Option<SessionPlan<P>>,
    /// The check of the beliefs of each call.
    check: Check<P>,
}

/// The start of the session of an update: the model, the hand value of the beliefs of the start, and factor 0 with its table in the changed model.
struct SessionPlan<P> {
    /// The model that `Session::start` or `Session::start_normalized` takes.
    base: FactorGraph<P>,
    /// The hand value of each belief entry of the start: that of `Kind::Run` or of `Kind::RunNormalized`.
    model_hand: P,
    /// Factor 0.
    first: FactorId,
    /// The table of factor 0 in the changed model.
    table: Vec<P>,
}

/// The graph of `factors`, and for `Kind::BuildRunNormalized` the factors as well. It returns `Graph` for the error of `FactorGraph::new`.
fn graph_and_build<P: Clone>(
    kind: Kind,
    factors: Factors<P>,
) -> Result<(FactorGraph<P>, Option<Factors<P>>), BenchError> {
    if kind.built() {
        let graph = FactorGraph::new(factors.0.clone(), factors.1.clone())?;
        Ok((graph, Some(factors)))
    } else {
        Ok((FactorGraph::new(factors.0, factors.1)?, None))
    }
}

/// The plan of `cell`, a cell of the uniform family `shape`, on the carrier `P`: the graph of the model, or of the changed model for a kind that runs on it, and the check of each belief entry against the hand value that `Kind` states. It returns the errors of `uniform_chain`, `uniform_tree` or `uniform_star`.
fn uniform_plan<P: HandValue>(cell: &Cell, shape: Shape) -> Result<Plan<P>, BenchError> {
    let u = P::unit_fraction(cell.c);
    let (base, build) =
        graph_and_build(cell.kind, model_factors(shape, cell.size, cell.c, &u, &u)?)?;
    let changed_entry = u.add(&u);
    let graph = Arc::new(if cell.kind.changed() {
        model(shape, cell.size, cell.c, &u, &changed_entry)?
    } else {
        base.clone()
    });
    let model_hand = if cell.kind.normalized() { u } else { P::one() };
    let hand = if cell.kind.changed() && !cell.kind.normalized() {
        model_hand.add(&model_hand)
    } else {
        model_hand.clone()
    };
    let session = if cell.kind.update() {
        let first = graph
            .factors()
            .next()
            .expect("invariant: each model of a size that `model` accepts has a factor 0");
        let table = graph
            .table(first)
            .expect("invariant: `first` is a factor of `graph`")
            .to_vec();
        Some(SessionPlan {
            base,
            model_hand,
            first,
            table,
        })
    } else {
        None
    };
    let (variables, c) = (graph.cardinalities().len(), cell.c);
    Ok(Plan {
        graph,
        build,
        session,
        check: Box::new(move |beliefs| check_beliefs(variables, c, beliefs, &hand)),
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
    /// The cardinalities and the factors of the graph of `Kind::BuildRunNormalized`.
    Build(Factors<P>),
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

/// The graph of `FactorGraph::new` of the cardinalities and the factors `factors`, in an `Arc`, for a copy of the cardinalities and the factors from which `graph_and_build` built a graph, or of those that `factors_of` read from a graph.
fn built_graph<P>((cardinalities, factors): Factors<P>) -> Arc<FactorGraph<P>> {
    Arc::new(FactorGraph::new(cardinalities, factors).expect(
        "invariant: the cardinalities and the factors are those of a graph that `FactorGraph::new` built",
    ))
}

/// One call of `cell` in one `block_on` of `runtime`: the time on the clock and what the call gave. With `Start::Graph` the call runs `run` or `run_normalized` on the graph, with `Start::Build` it runs `FactorGraph::new` of the factors and then `run_normalized` on that graph in an `Arc`, inside the clock, and with `Start::Session` it runs `Session::update` of the session. The clock starts inside `block_on`, before the call of `engine` or of `tokio::spawn` for `Drive::Spawned` and before the call of the function of the kind for `Drive::Direct`. With `Drive::Spawned` an update runs in a task of `tokio::spawn` with the token of `engine`, outside the tracker of `engine`. The clock stops after the await and after the result went through `std::hint::black_box`. An error of the handle returns as `Join`, and an error of the run as `Engine`. A panic of a rule returns as `Join` with `Drive::Spawned`, and it resumes in this function with `Drive::Direct`.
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
                    Start::Build(factors) => engine
                        .spawn_run_normalized(built_graph(factors), StaticScheduler)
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
                    Start::Build(factors) => {
                        static_run(normalized, executor, built_graph(factors), token)
                            .await
                            .map(Ran::Run)
                    }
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

/// `Ok` when `beliefs` holds `variables` beliefs of `c` entries each, and each entry is within `bound` of the entry at the same position of `expected`: its absolute difference from it is at most `bound`, which fails when one of the two is NaN. In other cases it returns the first failure, in the order of the variables and then of the entries: `BeliefCount`, `BeliefLength` or `BeliefBound`. An entry with no entry at its position in `expected` fails as `BeliefBound` with the expected value NaN.
fn check_near(
    variables: usize,
    c: usize,
    beliefs: &[Vec<f64>],
    expected: &[Vec<f64>],
    bound: f64,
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
        for (entry, &observed) in belief.iter().enumerate() {
            let expected = expected
                .get(variable)
                .and_then(|row| row.get(entry))
                .copied()
                .unwrap_or(f64::NAN);
            let within = (observed - expected).abs() <= bound;
            if !within {
                return Err(BenchError::BeliefBound {
                    variable,
                    entry,
                    observed,
                    expected,
                    bound,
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

    /// The beliefs of two variables of cardinality 2 that hold `[0.25, 0.75]` and `[0.5, last]`.
    fn near_beliefs(last: f64) -> Vec<Vec<f64>> {
        vec![vec![0.25, 0.75], vec![0.5, last]]
    }

    /// The `Debug` text of `BeliefBound` with `variable` and `entry` and the other fields cut, `Ok` for `Ok`, and the `Debug` text of each other error.
    fn bound_text(observed: &Result<(), BenchError>) -> String {
        match observed {
            Ok(()) => "Ok".to_owned(),
            Err(BenchError::BeliefBound {
                variable,
                entry,
                bound,
                ..
            }) => format!("BeliefBound({variable}, {entry}, bound {bound:e})"),
            Err(other) => format!("{other:?}"),
        }
    }

    #[test]
    fn check_near_takes_the_bound() {
        let expected = near_beliefs(0.5);
        let rows: Vec<(&str, Result<(), BenchError>, &str)> = vec![
            (
                "entry (1, 1) at expected + 0.5e-14",
                check_near(2, 2, &near_beliefs(0.5 + 0.5e-14), &expected, HMM_BOUND),
                "Ok",
            ),
            (
                "entry (1, 1) at expected - 0.5e-14",
                check_near(2, 2, &near_beliefs(0.5 - 0.5e-14), &expected, HMM_BOUND),
                "Ok",
            ),
            (
                "entry (1, 1) at expected + 2e-14",
                check_near(2, 2, &near_beliefs(0.5 + 2e-14), &expected, HMM_BOUND),
                "BeliefBound(1, 1, bound 1e-14)",
            ),
            (
                "entry (1, 1) at expected - 2e-14",
                check_near(2, 2, &near_beliefs(0.5 - 2e-14), &expected, HMM_BOUND),
                "BeliefBound(1, 1, bound 1e-14)",
            ),
            (
                "entry (1, 1) NaN",
                check_near(2, 2, &near_beliefs(f64::NAN), &expected, HMM_BOUND),
                "BeliefBound(1, 1, bound 1e-14)",
            ),
            (
                "expected entry (1, 1) NaN",
                check_near(2, 2, &near_beliefs(0.5), &near_beliefs(f64::NAN), HMM_BOUND),
                "BeliefBound(1, 1, bound 1e-14)",
            ),
            (
                "expected with no row for variable 1",
                check_near(2, 2, &near_beliefs(0.5), &expected[..1], HMM_BOUND),
                "BeliefBound(1, 0, bound 1e-14)",
            ),
            (
                "entry (0, 0) at expected + 2e-14 and entry (1, 1) NaN",
                check_near(
                    2,
                    2,
                    &[vec![0.25 + 2e-14, 0.75], vec![0.5, f64::NAN]],
                    &expected,
                    HMM_BOUND,
                ),
                "BeliefBound(0, 0, bound 1e-14)",
            ),
            (
                "1 belief for 2 variables",
                check_near(2, 2, &expected[..1], &expected, HMM_BOUND),
                "BeliefCount { observed: 1, expected: 2 }",
            ),
            (
                "belief 1 of 3 entries",
                check_near(
                    2,
                    2,
                    &[vec![0.25, 0.75], vec![0.5, 0.5, 0.0]],
                    &expected,
                    HMM_BOUND,
                ),
                "BeliefLength { variable: 1, observed: 3, expected: 2 }",
            ),
        ];
        let failures: Vec<String> = rows
            .iter()
            .filter_map(|(what, observed, expected)| {
                let observed = bound_text(observed);
                (observed != *expected)
                    .then(|| format!("{what}: observed {observed}, expected {expected}"))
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
    fn check_near_names_the_values_of_a_failure() {
        let observed = check_near(
            2,
            2,
            &near_beliefs(0.5 + 2e-14),
            &near_beliefs(0.5),
            HMM_BOUND,
        );
        let fields = match &observed {
            Err(BenchError::BeliefBound {
                observed, expected, ..
            }) => Some((observed.to_bits(), expected.to_bits())),
            _ => None,
        };
        assert_eq!(
            fields,
            Some(((0.5 + 2e-14_f64).to_bits(), 0.5_f64.to_bits())),
            "observed {observed:?}"
        );
    }

    /// The label of the text of each parser test.
    const LABEL: &str = "/no/such/folder/label.txt";

    /// The value of `observed`, or `(line, failure)` of an `HmmParse` with the path `LABEL`, or the `Debug` text of each other error.
    fn located<T>(observed: Result<T, BenchError>) -> Result<T, String> {
        observed.map_err(|error| match error {
            BenchError::HmmParse {
                path,
                line,
                failure,
            } if path == Path::new(LABEL) => format!("line {line}: {failure:?}"),
            other => format!("{other:?}"),
        })
    }

    /// The model text of `K = 2` with each line valid.
    const MODEL: &str = "2\n0.5 0.5\n0.9 0.1\n0.2 0.8\n0.3 0.7\n0.6 0.4\n";

    #[test]
    fn parse_hmm_model_reads_the_lines_and_names_a_failure() {
        let path = Path::new(LABEL);
        let mut failures: Vec<String> = Vec::new();
        let observed = located(parse_hmm_model(MODEL, path, 2));
        let expected = Ok(HmmModel::new(
            2,
            2,
            vec![0.5, 0.5],
            vec![0.9, 0.1, 0.2, 0.8],
            vec![0.3, 0.7, 0.6, 0.4],
        )
        .unwrap());
        if observed != expected {
            failures.push(format!(
                "valid model: observed {observed:?}, expected {expected:?}"
            ));
        }
        let extra = format!("{MODEL}1\n");
        let bad_token = MODEL.replacen("0.9 0.1", "0.9 abc", 1);
        let bad_count = MODEL.replacen("0.5 0.5", "0.5 0.5 0.0", 1);
        let rows: Vec<(&str, &str, usize, &str)> = vec![
            ("empty text", "", 2, "line 1: MissingLine"),
            (
                "K 3 for a cell of c 2",
                MODEL,
                3,
                "line 1: Count { observed: 2, expected: 3 }",
            ),
            (
                "K x",
                "x\n",
                2,
                "line 1: NotANumber { entry: 1, token: \"x\" }",
            ),
            (
                "3 lines of 6",
                "2\n0.5 0.5\n0.9 0.1\n",
                2,
                "line 4: MissingLine",
            ),
            (
                "7 lines of 6",
                &extra,
                2,
                "line 7: LineCount { observed: 7, expected: 6 }",
            ),
            (
                "abc on line 3",
                &bad_token,
                2,
                "line 3: NotANumber { entry: 2, token: \"abc\" }",
            ),
            (
                "3 entries on line 2",
                &bad_count,
                2,
                "line 2: EntryCount { observed: 3, expected: 2 }",
            ),
        ];
        for (what, text, k, expected) in rows {
            let observed = located(parse_hmm_model(text, path, k));
            if observed != Err(expected.to_owned()) {
                failures.push(format!(
                    "{what}: observed {observed:?}, expected {expected}"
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

    #[test]
    fn parse_hmm_obs_reads_the_symbols_and_names_a_failure() {
        let path = Path::new(LABEL);
        let mut failures: Vec<String> = Vec::new();
        let observed = located(parse_hmm_obs("3\n0 1 1\n", path, 2, 3));
        if observed != Ok(vec![0, 1, 1]) {
            failures.push(format!(
                "valid symbols: observed {observed:?}, expected Ok([0, 1, 1])"
            ));
        }
        let rows: Vec<(&str, &str, &str)> = vec![
            (
                "T 4 for a cell of size 3",
                "4\n0 1 1 0\n",
                "line 1: Count { observed: 4, expected: 3 }",
            ),
            (
                "symbol 2 of K 2",
                "3\n0 2 1\n",
                "line 2: Symbol { entry: 2, symbol: 2, k: 2 }",
            ),
            (
                "2 symbols of 3",
                "3\n0 1\n",
                "line 2: EntryCount { observed: 2, expected: 3 }",
            ),
            ("no line 2", "3\n", "line 2: MissingLine"),
            (
                "symbol -1",
                "3\n0 -1 1\n",
                "line 2: NotANumber { entry: 2, token: \"-1\" }",
            ),
            (
                "3 lines of 2",
                "3\n0 1 1\n\n",
                "line 3: LineCount { observed: 3, expected: 2 }",
            ),
        ];
        for (what, text, expected) in rows {
            let observed = located(parse_hmm_obs(text, path, 2, 3));
            if observed != Err(expected.to_owned()) {
                failures.push(format!(
                    "{what}: observed {observed:?}, expected {expected}"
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

    #[test]
    fn parse_hmm_posteriors_reads_the_rows_and_names_a_failure() {
        let path = Path::new(LABEL);
        let mut failures: Vec<String> = Vec::new();
        let observed = located(parse_hmm_posteriors("0.25 0.75\n0.5 0.5\n", path, 2, 2));
        let expected = Ok(vec![vec![0.25, 0.75], vec![0.5, 0.5]]);
        if observed != expected {
            failures.push(format!(
                "valid posteriors: observed {observed:?}, expected {expected:?}"
            ));
        }
        let rows: Vec<(&str, &str, &str)> = vec![
            ("1 line of 2", "0.25 0.75\n", "line 2: MissingLine"),
            (
                "3 lines of 2",
                "0.25 0.75\n0.5 0.5\n0.5 0.5\n",
                "line 3: LineCount { observed: 3, expected: 2 }",
            ),
            (
                "x on line 1",
                "0.25 x\n0.5 0.5\n",
                "line 1: NotANumber { entry: 2, token: \"x\" }",
            ),
            (
                "1 entry on line 2",
                "0.25 0.75\n0.5\n",
                "line 2: EntryCount { observed: 1, expected: 2 }",
            ),
        ];
        for (what, text, expected) in rows {
            let observed = located(parse_hmm_posteriors(text, path, 2, 2));
            if observed != Err(expected.to_owned()) {
                failures.push(format!(
                    "{what}: observed {observed:?}, expected {expected}"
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

    #[test]
    fn hmm_read_names_a_file_that_is_not_read() {
        let path = std::env::temp_dir().join(format!(
            "tendrel-bench-hmm-{}-no-such-file.txt",
            std::process::id()
        ));
        let observed = match hmm_read(&path) {
            Err(BenchError::HmmRead {
                path: named,
                source,
            }) => Ok((named, source.kind())),
            other => Err(format!("{other:?}")),
        };
        assert_eq!(
            observed,
            Ok((path, io::ErrorKind::NotFound)),
            "hmm_read of a path with no file: observed on the left, expected on the right"
        );
    }

    #[test]
    fn hmm_lines_names_the_first_line_past_the_format() {
        let path = Path::new(LABEL);
        let model = located(parse_hmm_model(&format!("{MODEL}1\n1\n"), path, 2).map(|_| ()));
        let obs = located(parse_hmm_obs("3\n0 1 1\n\n\n", path, 2, 3).map(|_| ()));
        let posteriors = located(
            parse_hmm_posteriors(
                "0.25 0.75\n0.5 0.5\n0.5 0.5\n0.5 0.5\n0.5 0.5\n",
                path,
                2,
                2,
            )
            .map(|_| ()),
        );
        let rows = [
            (
                "a model of 8 lines of 6",
                model,
                "line 7: LineCount { observed: 8, expected: 6 }",
            ),
            (
                "symbols of 4 lines of 2",
                obs,
                "line 3: LineCount { observed: 4, expected: 2 }",
            ),
            (
                "posteriors of 5 lines of 2",
                posteriors,
                "line 3: LineCount { observed: 5, expected: 2 }",
            ),
        ];
        let failures: Vec<String> = rows
            .iter()
            .filter(|(_, observed, expected)| *observed != Err((*expected).to_owned()))
            .map(|(what, observed, expected)| {
                format!("{what}: observed {observed:?}, expected {expected}")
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
    fn parse_hmm_model_names_the_first_missing_line_when_the_line_count_overflows() {
        let rows = [
            (
                "k = usize::MAX / 2 + 1, where 2 * k overflows",
                usize::MAX / 2 + 1,
            ),
            (
                "k = usize::MAX / 2, where 2 * k + 2 overflows",
                usize::MAX / 2,
            ),
        ];
        let expected = "line 4: MissingLine";
        let failures: Vec<String> = rows
            .iter()
            .filter_map(|(what, k)| {
                let text = format!("{k}\nx\ny\n");
                let observed = located(parse_hmm_model(&text, Path::new(LABEL), *k).map(|_| ()));
                (observed != Err(expected.to_owned())).then(|| {
                    format!(
                        "{what}, with a text of 3 lines: observed {observed:?}, expected {expected}"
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
    fn check_near_fails_an_entry_past_a_short_expected_row() {
        let observed = check_near(
            2,
            2,
            &near_beliefs(0.5),
            &[vec![0.25, 0.75], vec![0.5]],
            HMM_BOUND,
        );
        let fields = match &observed {
            Err(BenchError::BeliefBound {
                variable,
                entry,
                observed,
                expected,
                ..
            }) => Some((*variable, *entry, observed.to_bits(), expected.is_nan())),
            _ => None,
        };
        assert_eq!(
            fields,
            Some((1, 1, 0.5_f64.to_bits(), true)),
            "expected rows of 2 entries and of 1 entry, (variable, entry, bits of observed, whether expected is NaN) of BeliefBound: observed {observed:?}"
        );
    }

    /// The cell of `Family::Hmm` with `K` of 4 and `T` of 8 on `f64`, with `run_normalized`, `direct`, the current-thread runtime and pool 1.
    fn hmm_cell() -> Cell {
        Cell {
            family: Family::Hmm,
            size: 8,
            c: 4,
            carrier: Carrier::F64,
            kind: Kind::RunNormalized,
            drive: Drive::Direct,
            flavor: Flavor::CurrentThread,
            workers: 1,
            pool: 1,
        }
    }

    /// A folder under the temporary folder of the system with a copy of the model file and of the symbol file of the cell `K 4, T 8` of `HMM_DATA`, and with a posterior file of the text `fb` when it is `Some`. A drop removes the folder.
    struct CellFolder(PathBuf);

    impl CellFolder {
        /// The folder of the name `tendrel-bench-hmm-<process id>-<name>`. A folder of that name that exists is removed first. A panic of a step after that removes the folder too.
        fn new(name: &str, fb: Option<&str>) -> Self {
            let folder = Self(
                std::env::temp_dir()
                    .join(format!("tendrel-bench-hmm-{}-{name}", std::process::id())),
            );
            if let Err(error) = std::fs::remove_dir_all(&folder.0)
                && error.kind() != io::ErrorKind::NotFound
            {
                panic!(
                    "the folder {} of an earlier run was not removed: {error}",
                    folder.0.display()
                );
            }
            std::fs::create_dir_all(&folder.0).unwrap();
            let [model, obs, _] = hmm_paths(Path::new(HMM_DATA), 4, 8);
            let [model_copy, obs_copy, fb_copy] = hmm_paths(&folder.0, 4, 8);
            std::fs::copy(model, model_copy).unwrap();
            std::fs::copy(obs, obs_copy).unwrap();
            if let Some(text) = fb {
                std::fs::write(fb_copy, text).unwrap();
            }
            folder
        }
    }

    impl Drop for CellFolder {
        fn drop(&mut self) {
            if let Err(error) = std::fs::remove_dir_all(&self.0) {
                eprintln!("the folder {} was not removed: {error}", self.0.display());
            }
        }
    }

    /// A short text of `observed`: `Ok` for `Ok`, `HmmRead` with the name of the file and the kind of the source, `HmmParse` with the name of the file, the line and the failure, and the `Debug` text of each other error. The name of a file is its path with `<folder>` in place of `folder`.
    fn file_text<T>(observed: &Result<T, BenchError>, folder: &Path) -> String {
        let name = |path: &Path| match path.strip_prefix(folder) {
            Ok(rest) => format!("<folder>/{}", rest.display()),
            Err(_) => path.display().to_string(),
        };
        match observed {
            Ok(_) => "Ok".to_owned(),
            Err(BenchError::HmmRead { path, source }) => {
                format!("HmmRead({}, {:?})", name(path), source.kind())
            }
            Err(BenchError::HmmParse {
                path,
                line,
                failure,
            }) => format!("HmmParse({}, line {line}, {failure:?})", name(path)),
            Err(other) => format!("{other:?}"),
        }
    }

    #[test]
    fn an_error_of_the_posterior_file_returns_from_the_reader_and_from_measure() {
        let [_, _, fb_path] = hmm_paths(Path::new(HMM_DATA), 4, 8);
        let fb = hmm_read(&fb_path).unwrap();
        let bad_token = fb.replacen("0.12503730875932836", "x", 1);
        let short: String = fb.lines().take(7).map(|line| format!("{line}\n")).collect();
        let rows: Vec<(&str, &str, Option<&str>, &str)> = vec![
            ("the posterior file of the cell", "whole", Some(&fb), "Ok"),
            (
                "no posterior file",
                "absent",
                None,
                "HmmRead(<folder>/fb-K4-T8-s1.txt, NotFound)",
            ),
            (
                "a posterior file with the token x at the entry 2 of line 3",
                "token",
                Some(&bad_token),
                "HmmParse(<folder>/fb-K4-T8-s1.txt, line 3, NotANumber { entry: 2, token: \"x\" })",
            ),
            (
                "a posterior file of 7 lines",
                "short",
                Some(&short),
                "HmmParse(<folder>/fb-K4-T8-s1.txt, line 8, MissingLine)",
            ),
        ];
        let mut failures: Vec<String> = Vec::new();
        for (what, name, text, expected) in rows {
            let folder = CellFolder::new(name, text);
            let observed = [
                (
                    "read_hmm_cell_in",
                    file_text(&read_hmm_cell_in(&folder.0, 4, 8), &folder.0),
                ),
                (
                    "measure_in",
                    file_text(&measure_in(&folder.0, &hmm_cell(), 0, 1), &folder.0),
                ),
            ];
            for (function, observed) in observed {
                if observed != expected {
                    failures.push(format!(
                        "{what}, {function}: observed {observed}, expected {expected}"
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

    #[test]
    fn hmm_plan_checks_the_posteriors_with_the_bound() {
        let cell = Cell {
            family: Family::Hmm,
            size: 8,
            c: 4,
            carrier: Carrier::F64,
            kind: Kind::RunNormalized,
            drive: Drive::Direct,
            flavor: Flavor::CurrentThread,
            workers: 1,
            pool: 1,
        };
        let plan = f64::hmm_plan(&cell, Path::new(HMM_DATA)).unwrap();
        let [_, _, fb_path] = hmm_paths(Path::new(HMM_DATA), 4, 8);
        let fb = parse_hmm_posteriors(&hmm_read(&fb_path).unwrap(), &fb_path, 4, 8).unwrap();
        let moved = |by: f64| {
            let mut rows = fb.clone();
            rows[3][1] += by;
            rows
        };
        let rows: Vec<(&str, Result<(), BenchError>, &str)> = vec![
            ("the fb rows unchanged", (plan.check)(&fb), "Ok"),
            (
                "entry (3, 1) at fb + 2e-14",
                (plan.check)(&moved(2e-14)),
                "BeliefBound(3, 1, bound 1e-14)",
            ),
            (
                "entry (3, 1) at fb + 0.5e-14",
                (plan.check)(&moved(0.5e-14)),
                "Ok",
            ),
        ];
        let failures: Vec<String> = rows
            .iter()
            .filter_map(|(what, observed, expected)| {
                let observed = bound_text(observed);
                (observed != *expected)
                    .then(|| format!("{what}: observed {observed}, expected {expected}"))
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
        match catch_unwind(AssertUnwindSafe(|| {
            measure_on::<P>(Path::new(HMM_DATA), cell, 0, 1)
        })) {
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
                let observed =
                    match measure_on::<Flat>(Path::new(HMM_DATA), &small_cell(kind, drive), 0, 1) {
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
