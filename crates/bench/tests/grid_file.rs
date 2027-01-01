//! The functions of the bench `grid`, whose file this test includes as a module: the rows of each grid but `smoke` against the rows that the files under `results/` record for the grid of that name, the nine rows of `smoke` against rows written by hand, the grid that `chosen` takes from a list of arguments, the value of `line` under each name of the header line of a recorded file, and `write_grid`: the header and the columns of the line of one cell, the order of the writes and the flushes, and the text of the error for a row with pool 0 and for a writer that fails at each of its four steps.

#[allow(dead_code)]
#[path = "../benches/grid.rs"]
mod grid;

use std::ffi::OsString;
use std::io::{self, Write};
use std::path::Path;

use anyhow::{Context, ensure};
use grid::{COLUMNS, GRIDS, Row, chosen, write_grid};
use tendrel_bench::{Carrier, Cell, Drive, Family, Flavor, Kind, Measurement};

/// The lines of `text` after the first line that starts with `family` and a tab, up to the first line that holds no tab, each cut to the columns of `Row::columns`: the first 12 columns without the third one, the count of the variables.
fn recorded_rows(text: &str) -> Vec<String> {
    text.lines()
        .skip_while(|line| !line.starts_with("family\t"))
        .skip(1)
        .take_while(|line| line.contains('\t'))
        .map(|line| {
            line.split('\t')
                .take(12)
                .enumerate()
                .filter(|(index, _)| *index != 2)
                .map(|(_, column)| column)
                .collect::<Vec<&str>>()
                .join("\t")
        })
        .collect()
}

/// The columns of each row of the grid `name`.
fn grid_rows(name: &str) -> anyhow::Result<Vec<String>> {
    Ok(grid::grid(name)?.iter().map(Row::columns).collect())
}

#[test]
fn each_grid_has_its_recorded_rows() -> anyhow::Result<()> {
    let results = Path::new(env!("CARGO_MANIFEST_DIR")).join("results");
    for (name, file, count) in [
        ("size", "2026-12-12.md", 38),
        ("cores", "2026-12-12.md", 28),
        ("workers", "2026-12-12.md", 6),
        ("kind", "2026-12-12.md", 5),
        ("reference", "2026-12-12.md", 2),
        ("update", "2026-12-13.md", 38),
        ("rxinfer", "2026-12-30-rxinfer/rxinfer-0.tsv", 24),
    ] {
        let text = std::fs::read_to_string(results.join(file))
            .with_context(|| format!("{name}: {file}"))?;
        let section = if name == "rxinfer" {
            text.as_str()
        } else {
            let heading = format!("## Grid `{name}`\n");
            text.split_once(&heading)
                .with_context(|| format!("{file} has no heading of the grid {name}"))?
                .1
        };
        let recorded = recorded_rows(section);
        let observed = grid_rows(name)?;
        ensure!(
            recorded.len() == count,
            "{file}, {name}: observed {} recorded rows, expected {count}",
            recorded.len()
        );
        ensure!(
            observed == recorded,
            "the rows of {name}: observed {observed:#?}, expected {recorded:#?}"
        );
    }
    Ok(())
}

#[test]
fn smoke_has_its_nine_rows() -> anyhow::Result<()> {
    let observed = grid_rows("smoke")?;
    let expected = [
        "chain\t8\t2\tf64\trun_normalized\tspawned\tmt\t2\t2\t1\t3",
        "tree\t3\t2\tf64\trun_normalized\tspawned\tmt\t2\t2\t1\t3",
        "star\t9\t2\tf64\trun_normalized\tspawned\tmt\t2\t2\t1\t3",
        "tree\t3\t2\tf64\trun_normalized_changed\tspawned\tmt\t2\t2\t1\t3",
        "tree\t3\t2\tf64\tupdate_normalized\tspawned\tmt\t2\t2\t1\t3",
        "tree\t3\t2\tf64\trun_changed\tspawned\tmt\t2\t2\t1\t3",
        "tree\t3\t2\tf64\tupdate\tspawned\tmt\t2\t2\t1\t3",
        "hmm\t8\t4\tf64\trun_normalized\tspawned\tmt\t2\t2\t1\t3",
        "hmm\t8\t4\tf64\tbuild_run_normalized\tspawned\tmt\t2\t2\t1\t3",
    ];
    ensure!(
        observed == expected,
        "the rows of smoke: observed {observed:#?}, expected {expected:#?}"
    );
    Ok(())
}

#[test]
fn a_name_that_is_no_grid_is_an_error() -> anyhow::Result<()> {
    let observed = grid::grid("sizes").map_err(|error| error.to_string());
    let expected = Err(
        "no grid has the name sizes: the grids are smoke, size, cores, workers, kind, reference, update, rxinfer"
            .to_owned(),
    );
    ensure!(
        observed == expected,
        "the grid sizes: observed {observed:?}, expected {expected:?}"
    );
    for name in GRIDS {
        ensure!(grid::grid(name).is_ok(), "the grid {name} is an error");
    }
    Ok(())
}

#[test]
fn chosen_takes_one_name_or_smoke() -> anyhow::Result<()> {
    let usage = "usage: cargo bench -p tendrel-bench --bench grid -- <grid>, where <grid> is one of smoke, size, cores, workers, kind, reference, update, rxinfer";
    let cases: [(&[&str], Result<&str, String>); 6] = [
        (&[], Ok("smoke")),
        (&["rxinfer"], Ok("rxinfer")),
        (&["rxinfer", "--bench"], Ok("rxinfer")),
        (&["--bench", "kind"], Ok("kind")),
        (&["--bench"], Err(usage.to_owned())),
        (
            &["size", "kind", "--bench"],
            Err(format!("{usage}: observed 2 names")),
        ),
    ];
    for (arguments, expected) in cases {
        let observed = chosen(arguments.iter().map(OsString::from)).map_err(|e| e.to_string());
        ensure!(
            observed == expected.clone().map(str::to_owned),
            "the arguments {arguments:?}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn a_line_has_each_value_under_its_recorded_name() -> anyhow::Result<()> {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("results/2026-12-30-rxinfer/rxinfer-0.tsv");
    let recorded =
        std::fs::read_to_string(&path).with_context(|| format!("the file {}", path.display()))?;
    let names: Vec<&str> = recorded
        .lines()
        .next()
        .context("the recorded file has no line")?
        .split('\t')
        .collect();
    ensure!(
        COLUMNS.as_slice() == names,
        "the names of the columns: observed {COLUMNS:?}, expected {names:?}"
    );
    let row = Row {
        cell: Cell {
            family: Family::Star,
            size: 101,
            c: 103,
            carrier: Carrier::Exact,
            kind: Kind::Update,
            drive: Drive::Direct,
            flavor: Flavor::MultiThread,
            workers: 104,
            pool: 105,
        },
        warmups: 106,
        samples: 107,
    };
    let measured = Measurement {
        warmups: 1,
        variables: 102,
        levels: 111,
        messages: 112,
        pool_calls: 113,
        rule_calls: 114,
        times_ns: vec![2],
        min_ns: 108,
        median_ns: 109,
        max_ns: 110,
    };
    let line = grid::line(&row, &measured);
    let observed: Vec<(&str, &str)> = names.iter().copied().zip(line.split('\t')).collect();
    let expected = [
        ("family", "star"),
        ("size", "101"),
        ("variables", "102"),
        ("c", "103"),
        ("carrier", "exact"),
        ("kind", "update"),
        ("drive", "direct"),
        ("flavor", "mt"),
        ("workers", "104"),
        ("pool", "105"),
        ("warmups", "106"),
        ("samples", "107"),
        ("min_ns", "108"),
        ("median_ns", "109"),
        ("max_ns", "110"),
        ("levels", "111"),
        ("messages", "112"),
        ("pool_calls", "113"),
        ("rule_calls", "114"),
    ];
    ensure!(
        observed == expected && line.split('\t').count() == 19,
        "the values of a line by the recorded names: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

/// The row of `uniform_chain(4, 2)` on `f64` with `run`, `direct`, the current-thread runtime and the pool size `pool`, with 0 warm-up calls and 1 sample.
fn small_row(pool: usize) -> Row {
    Row {
        cell: Cell {
            family: Family::Chain,
            size: 4,
            c: 2,
            carrier: Carrier::F64,
            kind: Kind::Run,
            drive: Drive::Direct,
            flavor: Flavor::CurrentThread,
            workers: 1,
            pool,
        },
        warmups: 0,
        samples: 1,
    }
}

/// A writer that keeps its text, and the text `|` for each flush. Its writes fail once the text holds `lines_ok` newlines, with the error `planted write error`, and its flushes fail once it holds `flushes_ok` flushes, with the error `planted flush error`.
struct Recorder {
    lines_ok: usize,
    flushes_ok: usize,
    text: String,
}

impl Recorder {
    /// The writer with no text.
    fn new(lines_ok: usize, flushes_ok: usize) -> Self {
        Self {
            lines_ok,
            flushes_ok,
            text: String::new(),
        }
    }
}

impl Write for Recorder {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.text.matches('\n').count() >= self.lines_ok {
            return Err(io::Error::other("planted write error"));
        }
        self.text.push_str(&String::from_utf8_lossy(buf));
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        if self.text.matches('|').count() >= self.flushes_ok {
            return Err(io::Error::other("planted flush error"));
        }
        self.text.push('|');
        Ok(())
    }
}

#[test]
fn a_grid_writes_a_flushed_line_and_stops_at_a_failing_row() -> anyhow::Result<()> {
    let mut out = Recorder::new(usize::MAX, usize::MAX);
    let observed = write_grid(&[small_row(1), small_row(0), small_row(1)], &mut out)
        .map_err(|error| format!("{error:#}"));
    let expected = Err(
        "the row chain\t4\t2\tf64\trun\tdirect\tct\t1\t0\t0\t1 of the grid has no measurement: "
            .to_owned()
            + &tendrel_bench::BenchError::ZeroPool.to_string(),
    );
    ensure!(
        observed == expected,
        "a grid whose second row has pool 0: observed {observed:?}, expected {expected:?}"
    );
    let pieces: Vec<&str> = out.text.split('|').collect();
    let [header, line, ""] = pieces.as_slice() else {
        anyhow::bail!(
            "the text between the flushes: observed {pieces:?}, expected the header, one line and no text"
        );
    };
    let expected_header = format!("{}\n", COLUMNS.join("\t"));
    ensure!(
        *header == expected_header,
        "the header: observed {header:?}, expected {expected_header:?}"
    );
    let columns: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
    ensure!(
        line.ends_with('\n') && line.matches('\n').count() == 1 && columns.len() == 19,
        "the line of the first row: observed {line:?}, expected 19 columns and a newline"
    );
    let untimed: Vec<&str> = columns
        .iter()
        .enumerate()
        .filter(|(index, _)| !(12..15).contains(index))
        .map(|(_, column)| *column)
        .collect();
    let expected_line = [
        "chain", "4", "4", "2", "f64", "run", "direct", "ct", "1", "1", "0", "1", "6", "12", "2",
        "16",
    ];
    ensure!(
        untimed == expected_line,
        "the line of the first row without its three times, where the counts are 6 levels, 12 messages, 2 pool jobs and 12 + 4 rule calls: observed {untimed:?}, expected {expected_line:?}"
    );
    let times = columns
        .iter()
        .skip(12)
        .take(3)
        .map(|column| column.parse::<u128>())
        .collect::<Result<Vec<u128>, _>>()?;
    ensure!(
        times.iter().all(|time| *time == times[0]),
        "min_ns, median_ns and max_ns of one sample: observed {times:?}, expected one value"
    );
    Ok(())
}

#[test]
fn a_failing_writer_is_named_by_its_step() -> anyhow::Result<()> {
    let columns = small_row(1).columns();
    for (lines_ok, flushes_ok, step, source) in [
        (
            0,
            usize::MAX,
            "the write of the header line".to_owned(),
            "planted write error",
        ),
        (
            usize::MAX,
            0,
            "the flush after the header line".to_owned(),
            "planted flush error",
        ),
        (
            1,
            usize::MAX,
            format!("the write of the line of the row {columns}"),
            "planted write error",
        ),
        (
            usize::MAX,
            1,
            format!("the flush after the line of the row {columns}"),
            "planted flush error",
        ),
    ] {
        let observed = write_grid(&[small_row(1)], Recorder::new(lines_ok, flushes_ok))
            .map_err(|error| format!("{error:#}"));
        let expected = Err(format!("the grid was not written: {step} failed: {source}"));
        ensure!(
            observed == expected,
            "a writer with {lines_ok} lines and {flushes_ok} flushes: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}
