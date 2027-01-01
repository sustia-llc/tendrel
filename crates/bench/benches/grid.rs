//! The bench `grid` of `tendrel-bench`. It takes the name of a grid: `smoke`, `size`, `cores`, `workers`, `kind`, `reference`, `update` or `rxinfer`. It measures the rows of the grid in order with `measure`, and writes to stdout the header line `COLUMNS` and one line for each row. With the argument `--bench`, which `cargo bench` passes, a name is required. Without it and without a name, as in `cargo test --bench grid`, the grid is `smoke`. It returns an error for a missing name, for more than one name, for a name that is not UTF-8, for a name that is no grid, for an error of `measure` and for an error of the writer.

use std::ffi::OsString;
use std::io::Write;

use anyhow::{Context, bail};
use tendrel_bench::{
    Carrier, Cell, DEFAULT_WARMUPS, Drive, Family, Flavor, Kind, Measurement, hmm_cells, measure,
};

/// The count of the samples of a row in each grid but `smoke`.
pub(crate) const DEFAULT_SAMPLES: usize = 15;

/// The names of the grids.
pub(crate) const GRIDS: [&str; 8] = [
    "smoke",
    "size",
    "cores",
    "workers",
    "kind",
    "reference",
    "update",
    "rxinfer",
];

/// The columns of the header line, in order.
pub(crate) const COLUMNS: [&str; 19] = [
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

/// One row of a grid: the arguments of one call of `measure`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Row {
    /// The cell that the row measures.
    pub(crate) cell: Cell,
    /// The count of the warm-up calls.
    pub(crate) warmups: usize,
    /// The count of the samples.
    pub(crate) samples: usize,
}

impl Row {
    /// The columns that the row sets, in the order of `COLUMNS`, with a tab between two columns: the family, the size, `c`, the carrier, the kind, the drive, the flavor, the worker count and the pool size of the cell, and the counts of the warm-up calls and of the samples.
    pub(crate) fn columns(&self) -> String {
        let Self {
            cell,
            warmups,
            samples,
        } = self;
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
}

/// The cell of the model of `family` with `size` and `c` at the pool size `pool`, with the carrier `f64`, `run_normalized`, `spawned`, and a multi-thread runtime of 2 workers.
fn cell(family: Family, size: usize, c: usize, pool: usize) -> Cell {
    Cell {
        family,
        size,
        c,
        carrier: Carrier::F64,
        kind: Kind::RunNormalized,
        drive: Drive::Spawned,
        flavor: Flavor::MultiThread,
        workers: 2,
        pool,
    }
}

/// The row of `cell` with `DEFAULT_WARMUPS` warm-up calls and `DEFAULT_SAMPLES` samples.
fn row(cell: Cell) -> Row {
    Row {
        cell,
        warmups: DEFAULT_WARMUPS,
        samples: DEFAULT_SAMPLES,
    }
}

/// The kind of the static run on the changed model and the kind of the update of a cell of `kind`: `run_changed` and `update` for `run`, and `run_normalized_changed` and `update_normalized` for each other kind.
fn update_kinds(kind: Kind) -> [Kind; 2] {
    match kind {
        Kind::Run => [Kind::RunChanged, Kind::Update],
        _ => [Kind::RunNormalizedChanged, Kind::UpdateNormalized],
    }
}

/// The grid `smoke`: `uniform_chain(8, 2)`, `uniform_tree(3, 2)` and `uniform_star(9, 2)` at pool 2, then `uniform_tree(3, 2)` at pool 2 with `run_normalized_changed`, `update_normalized`, `run_changed` and `update`, and then the hidden Markov model with `T` of 8 and `c` of 4 at pool 2 with `run_normalized` and `build_run_normalized`, in that order, each with 1 warm-up call and 3 samples.
fn smoke() -> Vec<Row> {
    let tree = cell(Family::Tree, 3, 2, 2);
    let hmm = cell(Family::Hmm, 8, 4, 2);
    [
        cell(Family::Chain, 8, 2, 2),
        tree,
        cell(Family::Star, 9, 2, 2),
    ]
    .into_iter()
    .chain(
        [tree.kind, Kind::Run]
            .into_iter()
            .flat_map(update_kinds)
            .map(|kind| Cell { kind, ..tree }),
    )
    .chain([Kind::RunNormalized, Kind::BuildRunNormalized].map(|kind| Cell { kind, ..hmm }))
    .map(|cell| Row {
        cell,
        warmups: 1,
        samples: 3,
    })
    .collect()
}

/// The models of the grid `size`, at pool 1, in order: `uniform_chain(n, 2)` for `n` in 1024, 4096, 16384 and 65536, `uniform_tree(d, 2)` for `d` in 9, 11, 13 and 15, `uniform_tree(d, 16)` for `d` in 9, 11 and 13, `uniform_tree(d, 64)` for `d` in 7, 9 and 11, and `uniform_star(n, 2)` with `run` for `n` in 257, 513, 1025, 2049 and 4097.
fn size_models() -> Vec<Cell> {
    let mut models: Vec<Cell> = Vec::new();
    for n in [1024, 4096, 16384, 65536] {
        models.push(cell(Family::Chain, n, 2, 1));
    }
    for (c, depths) in [
        (2, &[9, 11, 13, 15][..]),
        (16, &[9, 11, 13][..]),
        (64, &[7, 9, 11][..]),
    ] {
        for &d in depths {
            models.push(cell(Family::Tree, d, c, 1));
        }
    }
    for n in [257, 513, 1025, 2049, 4097] {
        models.push(Cell {
            kind: Kind::Run,
            ..cell(Family::Star, n, 2, 1)
        });
    }
    models
}

/// The grid `size`: each model of `size_models` at pool 1 and then at pool 22.
fn size() -> Vec<Row> {
    size_models()
        .into_iter()
        .flat_map(|model| [1, 22].map(|pool| row(Cell { pool, ..model })))
        .collect()
}

/// The grid `update`: each model of `size_models` at pool 22, first with the static run on the changed model and then with the update, by `update_kinds` of the kind of the model.
fn update() -> Vec<Row> {
    size_models()
        .into_iter()
        .flat_map(|model| {
            update_kinds(model.kind).map(|kind| {
                row(Cell {
                    kind,
                    pool: 22,
                    ..model
                })
            })
        })
        .collect()
}

/// The grid `cores`: `uniform_chain(16384, 2)`, `uniform_tree(11, 2)`, `uniform_tree(11, 16)` and `uniform_tree(9, 64)`, each at the pool sizes 1, 2, 4, 8, 11, 22 and 44 in that order.
fn cores() -> Vec<Row> {
    [
        (Family::Chain, 16384, 2),
        (Family::Tree, 11, 2),
        (Family::Tree, 11, 16),
        (Family::Tree, 9, 64),
    ]
    .into_iter()
    .flat_map(|(family, size, c)| {
        [1, 2, 4, 8, 11, 22, 44].map(|pool| row(cell(family, size, c, pool)))
    })
    .collect()
}

/// The grid `workers`, on `uniform_tree(11, 16)` at pool 22: the current-thread runtime, the multi-thread runtime with 1, 2, 4 and 22 workers, each with `spawned`, and then the multi-thread runtime with 2 workers and `direct`.
fn workers() -> Vec<Row> {
    let base = cell(Family::Tree, 11, 16, 22);
    let mut rows = vec![row(Cell {
        flavor: Flavor::CurrentThread,
        workers: 1,
        ..base
    })];
    for workers in [1, 2, 4, 22] {
        rows.push(row(Cell { workers, ..base }));
    }
    rows.push(row(Cell {
        drive: Drive::Direct,
        ..base
    }));
    rows
}

/// The grid `kind`: `uniform_tree(11, 16)` at pool 1 and then at pool 22, each with `run` and then with `run_normalized`, and then `uniform_tree(9, 2)` on the carrier `exact` with `run` at pool 22.
fn kind() -> Vec<Row> {
    let mut rows = Vec::new();
    for pool in [1, 22] {
        for kind in [Kind::Run, Kind::RunNormalized] {
            rows.push(row(Cell {
                kind,
                ..cell(Family::Tree, 11, 16, pool)
            }));
        }
    }
    rows.push(row(Cell {
        carrier: Carrier::Exact,
        kind: Kind::Run,
        ..cell(Family::Tree, 9, 2, 22)
    }));
    rows
}

/// The grid `reference`: `uniform_tree(9, 64)` at pool 22, and then `uniform_chain(4096, 2)` at pool 1.
fn reference() -> Vec<Row> {
    vec![
        row(cell(Family::Tree, 9, 64, 22)),
        row(cell(Family::Chain, 4096, 2, 1)),
    ]
}

/// The grid `rxinfer`: each cell of `hmm_cells` with `run_normalized` and then with `build_run_normalized`.
fn rxinfer() -> Vec<Row> {
    hmm_cells(Kind::RunNormalized)
        .into_iter()
        .zip(hmm_cells(Kind::BuildRunNormalized))
        .flat_map(|(run, build)| [row(run), row(build)])
        .collect()
}

/// The rows of the grid `name`, or an error for a name that is not in `GRIDS`.
pub(crate) fn grid(name: &str) -> anyhow::Result<Vec<Row>> {
    match name {
        "smoke" => Ok(smoke()),
        "size" => Ok(size()),
        "cores" => Ok(cores()),
        "workers" => Ok(workers()),
        "kind" => Ok(kind()),
        "reference" => Ok(reference()),
        "update" => Ok(update()),
        "rxinfer" => Ok(rxinfer()),
        other => bail!(
            "no grid has the name {other}: the grids are {}",
            GRIDS.join(", ")
        ),
    }
}

/// The name of the grid that `arguments` asks for, the arguments of the process without its path. Each argument but `--bench` is a name. One name returns as it is. No name returns `smoke` when `--bench` is absent. It is an error when `--bench` is present and no name is, when there is more than one name, and when the name is not UTF-8.
pub(crate) fn chosen(arguments: impl IntoIterator<Item = OsString>) -> anyhow::Result<String> {
    let mut timed = false;
    let mut names = Vec::new();
    for argument in arguments {
        if argument == "--bench" {
            timed = true;
        } else {
            names.push(argument);
        }
    }
    let usage = || {
        format!(
            "usage: cargo bench -p tendrel-bench --bench grid -- <grid>, where <grid> is one of {}",
            GRIDS.join(", ")
        )
    };
    match names.as_slice() {
        [] if timed => bail!("{}", usage()),
        [] => Ok("smoke".to_owned()),
        [name] => match name.to_str() {
            Some(name) => Ok(name.to_owned()),
            None => bail!("the name of the grid is not UTF-8: {}", name.display()),
        },
        more => bail!("{}: observed {} names", usage(), more.len()),
    }
}

/// The line of `row` with the measurement `measured`, with no newline: the values of the 19 names of `COLUMNS`, in that order, with a tab between two columns.
pub(crate) fn line(row: &Row, measured: &Measurement) -> String {
    let Row {
        cell,
        warmups,
        samples,
    } = row;
    [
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
    ]
    .join("\t")
}

/// Writes to `out` the header line, the names of `COLUMNS`, and then, for each row of `rows` in order, the line of its measurement. A line ends with `\n` and holds 19 columns with a tab between two columns. It flushes `out` after each line, and it measures a row after the line of the row before it is flushed. It returns at the first error. An error of `measure` has the context `the row <columns> of the grid has no measurement`, with the value of `Row::columns`, and no line is written for that row. An error of the writer has the context `the grid was not written: <step> failed`, which names the write or the flush and the row.
pub(crate) fn write_grid<W: Write>(rows: &[Row], mut out: W) -> anyhow::Result<()> {
    writeln!(out, "{}", COLUMNS.join("\t"))
        .context("the grid was not written: the write of the header line failed")?;
    out.flush()
        .context("the grid was not written: the flush after the header line failed")?;
    for row in rows {
        let measured = measure(&row.cell, row.warmups, row.samples)
            .with_context(|| format!("the row {} of the grid has no measurement", row.columns()))?;
        writeln!(out, "{}", line(row, &measured)).with_context(|| {
            format!(
                "the grid was not written: the write of the line of the row {} failed",
                row.columns()
            )
        })?;
        out.flush().with_context(|| {
            format!(
                "the grid was not written: the flush after the line of the row {} failed",
                row.columns()
            )
        })?;
    }
    Ok(())
}

fn main() -> anyhow::Result<()> {
    let name = chosen(std::env::args_os().skip(1))?;
    write_grid(&grid(&name)?, std::io::stdout().lock()).with_context(|| format!("the grid {name}"))
}
