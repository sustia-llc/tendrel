//! The criterion bench `cells` of `tendrel-bench`: the 14 cells of `measure` that `cells` lists, on the carrier `f64`, with `spawned` and a multi-thread runtime of 2 workers. The group `hmm` holds `Family::Hmm` with `run_normalized` for `c` in 4 and 16, `T` in 1024, 4096 and 16384 and the pool sizes 1 and 22. The group `update` holds `Family::Tree` of size 9 and `c` 2 with `update_normalized` at the pool sizes 1 and 22, where the hand value of a belief entry after the update is the one before it. An error of `measure` ends the bench with a panic that names the cell and holds the text of the error and of each of its sources. A measurement whose `pool_calls` is not `POOL_CALLS` ends the bench with a panic that names the cell and holds the count.

use std::time::Duration;

use criterion::{Criterion, criterion_group, criterion_main};
use tendrel_bench::{
    BenchError, Carrier, Cell, DEFAULT_WARMUPS, Drive, Family, Flavor, Kind, Measurement,
    hmm_cells, measure,
};

/// The value of `pool_calls` of a measurement of each cell of `cells`: 1 job of the schedule and the index, and 1 job of the levels and the beliefs.
const POOL_CALLS: usize = 2;

/// The sum of the times that `sample` returns for `cell`, `DEFAULT_WARMUPS` warm-up calls and `iters` samples, where the bench passes `measure` as `sample`. For `iters` of 0 it is zero, with no call of `sample`. It panics with `name` and the text of the error, with each of its sources, when `sample` returns an error, and with `name` and the count when `pool_calls` of the measurement is not `POOL_CALLS`.
pub(crate) fn timed(
    name: &str,
    cell: &Cell,
    iters: u64,
    sample: impl FnOnce(&Cell, usize, usize) -> Result<Measurement, BenchError>,
) -> Duration {
    if iters == 0 {
        return Duration::ZERO;
    }
    let measured = usize::try_from(iters)
        .map_err(anyhow::Error::from)
        .and_then(|samples| Ok(sample(cell, DEFAULT_WARMUPS, samples)?));
    match measured {
        Ok(measured) => {
            assert!(
                measured.pool_calls == POOL_CALLS,
                "the cell {name} has a measurement with pool_calls {}, expected {POOL_CALLS}",
                measured.pool_calls
            );
            Duration::from_nanos_u128(measured.times_ns.iter().sum())
        }
        Err(error) => panic!("the cell {name} has no measurement: {error:#}"),
    }
}

/// The cells of the bench, each with its group and its name in that group: the 12 cells of `hmm_cells` with `run_normalized` in the group `hmm`, named by `c` as `K`, by `T` and by the pool size, and then 2 cells of the group `update`, named by the family, the depth, `c` and the pool size.
pub(crate) fn cells() -> Vec<(&'static str, String, Cell)> {
    let hmm = hmm_cells(Kind::RunNormalized).into_iter().map(|cell| {
        let Cell { c, size, pool, .. } = cell;
        ("hmm", format!("K{c}-T{size}-pool{pool}"), cell)
    });
    let update = [1, 22].map(|pool| {
        let cell = Cell {
            family: Family::Tree,
            size: 9,
            c: 2,
            carrier: Carrier::F64,
            kind: Kind::UpdateNormalized,
            drive: Drive::Spawned,
            flavor: Flavor::MultiThread,
            workers: 2,
            pool,
        };
        ("update", format!("tree-d9-c2-pool{pool}"), cell)
    });
    hmm.chain(update).collect()
}

/// Runs one benchmark for each cell of `cells` whose group is `name`, in the order of the list, in the criterion group `name`.
fn bench_group(criterion: &mut Criterion, name: &str) {
    let mut group = criterion.benchmark_group(name);
    for (_, name, cell) in cells().iter().filter(|(of, _, _)| *of == name) {
        group.bench_function(name.as_str(), |bencher| {
            bencher.iter_custom(|iters| timed(name, cell, iters, measure));
        });
    }
    group.finish();
}

/// The cells of the group `hmm`.
fn hmm(criterion: &mut Criterion) {
    bench_group(criterion, "hmm");
}

/// The cells of the group `update`.
fn update(criterion: &mut Criterion) {
    bench_group(criterion, "update");
}

criterion_group!(benches, hmm, update);
criterion_main!(benches);
