//! The example `scaling` of `tendrel-bench`. Its one argument is the name of a grid: `smoke`, `size`, `cores`, `workers`, `kind`, `reference`, `update` or `rxinfer`. It builds the rows of the grid and passes them, with stdout, to `tendrel_bench::write_grid`, which writes the header line and one line for each row in the order of the grid. It returns an error for no argument, for more than one argument, for an argument that is not UTF-8, for a name that is no grid, and for an error of `write_grid`, with the name of the grid.

use anyhow::{Context, bail};
use tendrel_bench::{
    Carrier, Cell, DEFAULT_SAMPLES, DEFAULT_WARMUPS, Drive, Family, Flavor, Kind, Row, write_grid,
};

/// The names of the grids.
const GRIDS: [&str; 8] = [
    "smoke",
    "size",
    "cores",
    "workers",
    "kind",
    "reference",
    "update",
    "rxinfer",
];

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

/// The grid `rxinfer`: the hidden Markov model with `c` of 4 and of 16, and for each `c` with `T` of 1024, 4096 and 16384, for each `T` at pool 1 and at pool 22, and for each pool with `run_normalized` and `build_run_normalized`, in that nesting order.
fn rxinfer() -> Vec<Row> {
    let mut rows = Vec::new();
    for c in [4, 16] {
        for t in [1024, 4096, 16384] {
            for pool in [1, 22] {
                for kind in [Kind::RunNormalized, Kind::BuildRunNormalized] {
                    rows.push(row(Cell {
                        kind,
                        ..cell(Family::Hmm, t, c, pool)
                    }));
                }
            }
        }
    }
    rows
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
        "update" => Ok(update()),
        "rxinfer" => Ok(rxinfer()),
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
    write_grid(&rows, std::io::stdout().lock()).with_context(|| format!("the grid {name}"))
}

#[cfg(test)]
mod tests {
    //! The rows of `smoke`: their count, the rows at the positions 7 and 8, and the positions before 7 of the rows of the family `Hmm`.

    use tendrel_bench::{Carrier, Cell, Drive, Family, Flavor, Kind, Row};

    use super::smoke;

    /// The row of the hidden Markov model with `T` of 8 and `c` of 4 on `f64`, with `kind`, `spawned`, a multi-thread runtime of 2 workers and pool 2, with 1 warm-up call and 3 samples.
    fn hmm_row(kind: Kind) -> Row {
        Row {
            cell: Cell {
                family: Family::Hmm,
                size: 8,
                c: 4,
                carrier: Carrier::F64,
                kind,
                drive: Drive::Spawned,
                flavor: Flavor::MultiThread,
                workers: 2,
                pool: 2,
            },
            warmups: 1,
            samples: 3,
        }
    }

    #[test]
    fn smoke_ends_with_the_two_hmm_rows() {
        let rows = smoke();
        let early: Vec<usize> = rows
            .iter()
            .take(7)
            .enumerate()
            .filter(|(_, row)| row.cell.family == Family::Hmm)
            .map(|(position, _)| position)
            .collect();
        let observed = (
            rows.len(),
            rows.get(7).copied(),
            rows.get(8).copied(),
            early,
        );
        let expected = (
            9,
            Some(hmm_row(Kind::RunNormalized)),
            Some(hmm_row(Kind::BuildRunNormalized)),
            Vec::new(),
        );
        assert!(
            observed == expected,
            "the count of the rows, the rows at the positions 7 and 8, and the positions before 7 of the rows of the family Hmm: observed {observed:?}, expected {expected:?}"
        );
    }
}
