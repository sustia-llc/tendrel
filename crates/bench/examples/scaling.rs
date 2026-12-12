//! The example `scaling` of `tendrel-bench`. Its one argument is the name of a grid: `smoke`, `size`, `cores`, `workers`, `kind` or `reference`. It writes to stdout one header line and then one line for each cell of the grid, in the order of the grid, with a tab between two columns. It measures a cell with `tendrel_bench::measure` and writes its line before it measures the next one. It returns an error for no argument, for more than one argument, for an argument that is not UTF-8, for a name that is no grid, for a cell whose measurement is an error, and for a write that fails.

use std::io::Write;

use anyhow::{Context, bail};
use tendrel_bench::{
    Carrier, Cell, DEFAULT_SAMPLES, DEFAULT_WARMUPS, Drive, Family, Flavor, Kind, measure,
};

/// The names of the grids.
const GRIDS: [&str; 6] = ["smoke", "size", "cores", "workers", "kind", "reference"];

/// The columns of the header line, in order.
const COLUMNS: [&str; 18] = [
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

/// One row of a grid: a cell with its count of warm-up calls and its count of samples.
struct Row {
    cell: Cell,
    warmups: usize,
    samples: usize,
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

/// The grid `smoke`: `uniform_chain(8, 2)`, `uniform_tree(3, 2)` and `uniform_star(9, 2)` at pool 2, each with 1 warm-up call and 3 samples.
fn smoke() -> Vec<Row> {
    [(Family::Chain, 8), (Family::Tree, 3), (Family::Star, 9)]
        .into_iter()
        .map(|(family, size)| Row {
            cell: cell(family, size, 2, 2),
            warmups: 1,
            samples: 3,
        })
        .collect()
}

/// The grid `size`: each model at pool 1 and then at pool 22. The models, in order: `uniform_chain(n, 2)` for `n` in 1024, 4096, 16384 and 65536, `uniform_tree(d, 2)` for `d` in 9, 11, 13 and 15, `uniform_tree(d, 16)` for `d` in 9, 11 and 13, `uniform_tree(d, 64)` for `d` in 7, 9 and 11, and `uniform_star(n, 2)` with `run` for `n` in 257, 513, 1025, 2049 and 4097.
fn size() -> Vec<Row> {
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
        .into_iter()
        .flat_map(|model| [1, 22].map(|pool| row(Cell { pool, ..model })))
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

/// The rows of the grid `name`, or an error for a name that is not in `GRIDS`.
fn grid(name: &str) -> anyhow::Result<Vec<Row>> {
    match name {
        "smoke" => Ok(smoke()),
        "size" => Ok(size()),
        "cores" => Ok(cores()),
        "workers" => Ok(workers()),
        "kind" => Ok(kind()),
        "reference" => Ok(reference()),
        other => bail!(
            "no grid has the name {other}: the grids are {}",
            GRIDS.join(", ")
        ),
    }
}

fn main() -> anyhow::Result<()> {
    let mut arguments = std::env::args_os().skip(1);
    let Some(first) = arguments.next() else {
        bail!(
            "usage: cargo run -p tendrel-bench --example scaling -- <grid>, where <grid> is one of {}",
            GRIDS.join(", ")
        );
    };
    if arguments.next().is_some() {
        bail!(
            "usage: cargo run -p tendrel-bench --example scaling -- <grid>: observed more than one argument"
        );
    }
    let Some(name) = first.to_str() else {
        bail!("the name of the grid is not UTF-8: {}", first.display());
    };
    let rows = grid(name)?;
    let mut out = std::io::stdout().lock();
    writeln!(out, "{}", COLUMNS.join("\t"))?;
    out.flush()?;
    for Row {
        cell,
        warmups,
        samples,
    } in rows
    {
        let measured = measure(&cell, warmups, samples)
            .with_context(|| format!("the grid {name}, the cell {cell:?}"))?;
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
        writeln!(out, "{}", columns.join("\t"))?;
        out.flush()?;
    }
    Ok(())
}
