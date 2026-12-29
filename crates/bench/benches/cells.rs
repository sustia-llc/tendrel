//! The criterion bench `cells` of `tendrel-bench`: 14 cells of `measure` on the carrier `f64`, with `spawned` and a multi-thread runtime of 2 workers. The group `hmm` holds `Family::Hmm` with `run_normalized` for `c` in 4 and 16, `T` in 1024, 4096 and 16384 and the pool sizes 1 and 22. The group `update` holds `Family::Tree` of size 9 and `c` 2 with `update_normalized` at the pool sizes 1 and 22, where the hand value of a belief entry after the update is the one before it. An error of `measure` ends the bench with a panic that names the cell and holds the text of the error and of each of its sources.

use std::time::Duration;

use criterion::measurement::WallTime;
use criterion::{BenchmarkGroup, Criterion, criterion_group, criterion_main};
use tendrel_bench::{Carrier, Cell, DEFAULT_WARMUPS, Drive, Family, Flavor, Kind, measure};

/// The pool sizes of each model.
const POOLS: [usize; 2] = [1, 22];

/// The sum of the times of `iters` samples of `measure` on `cell`, after `DEFAULT_WARMUPS` warm-up calls. For `iters` of 0 it is zero, with no call of `measure`. It panics with `name` and the text of the error, with each of its sources, when `measure` returns an error.
fn timed(name: &str, cell: &Cell, iters: u64) -> Duration {
    if iters == 0 {
        return Duration::ZERO;
    }
    let measured = usize::try_from(iters)
        .map_err(anyhow::Error::from)
        .and_then(|samples| Ok(measure(cell, DEFAULT_WARMUPS, samples)?));
    match measured {
        Ok(measured) => Duration::from_nanos_u128(measured.times_ns.iter().sum()),
        Err(error) => panic!("the cell {name} has no measurement: {error:#}"),
    }
}

/// Adds to `group` the benchmark `name` of the model of `family` with `size` and `c`, with `kind` at the pool size `pool`.
fn bench_cell(
    group: &mut BenchmarkGroup<'_, WallTime>,
    name: &str,
    (family, size, c): (Family, usize, usize),
    kind: Kind,
    pool: usize,
) {
    let cell = Cell {
        family,
        size,
        c,
        carrier: Carrier::F64,
        kind,
        drive: Drive::Spawned,
        flavor: Flavor::MultiThread,
        workers: 2,
        pool,
    };
    group.bench_function(name, |bencher| {
        bencher.iter_custom(|iters| timed(name, &cell, iters));
    });
}

/// The group `hmm`: 12 cells, named by `c` as `K`, by `T` and by the pool size.
fn hmm(criterion: &mut Criterion) {
    let mut group = criterion.benchmark_group("hmm");
    for k in [4, 16] {
        for t in [1024, 4096, 16384] {
            for pool in POOLS {
                bench_cell(
                    &mut group,
                    &format!("K{k}-T{t}-pool{pool}"),
                    (Family::Hmm, t, k),
                    Kind::RunNormalized,
                    pool,
                );
            }
        }
    }
    group.finish();
}

/// The group `update`: 2 cells, named by the family, the depth, `c` and the pool size.
fn update(criterion: &mut Criterion) {
    let mut group = criterion.benchmark_group("update");
    for pool in POOLS {
        bench_cell(
            &mut group,
            &format!("tree-d9-c2-pool{pool}"),
            (Family::Tree, 9, 2),
            Kind::UpdateNormalized,
            pool,
        );
    }
    group.finish();
}

criterion_group!(benches, hmm, update);
criterion_main!(benches);
