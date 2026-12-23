//! The example `run` of `tendrel-sensors`, over the sensor file and the file of positions of the Intel Berkeley Research Lab data. Its first argument is a stage: `folds <data> <locs>` and `run <data> <locs> <check>` write to stdout, and `export <data> <locs> <out>` writes the file `out`. The stages are the functions of these names of the library, on one thread for each available core. It returns an error for another list of arguments and for an error of the stage.

use std::ffi::OsString;
use std::fs::File;
use std::io::{BufReader, BufWriter, Write, stdout};
use std::path::Path;
use std::thread::available_parallelism;

use anyhow::{Context, bail};
use tendrel_sensors::{Design, FileSource, export, folds, run};

/// The reader of the file at `path`.
fn open(path: impl AsRef<Path>) -> anyhow::Result<BufReader<File>> {
    let path = path.as_ref();
    let file = File::open(path).with_context(|| path.display().to_string())?;
    Ok(BufReader::new(file))
}

fn main() -> anyhow::Result<()> {
    let arguments: Vec<OsString> = std::env::args_os().skip(1).collect();
    let threads = available_parallelism().context("the count of the available cores")?;
    let design = &Design::INTEL_LAB;
    let source = |path: &OsString| FileSource { path: path.into() };
    let stage = arguments.first().and_then(|stage| stage.to_str());
    match (stage, arguments.get(1..).unwrap_or_default()) {
        (Some("folds"), [data, locs]) => {
            folds(design, &source(data), open(locs)?, threads, stdout().lock())
                .context("the stage folds")
        }
        (Some("export"), [data, locs, out]) => {
            let mut lines = Vec::new();
            export(design, &source(data), open(locs)?, threads, &mut lines)
                .context("the stage export")?;
            let path = Path::new(out).display();
            let mut file = BufWriter::new(File::create(out).with_context(|| path.to_string())?);
            file.write_all(&lines).with_context(|| path.to_string())?;
            file.flush().with_context(|| path.to_string())
        }
        (Some("run"), [data, locs, check]) => run(
            design,
            &source(data),
            open(locs)?,
            open(check)?,
            threads,
            stdout().lock(),
        )
        .context("the stage run"),
        _ => bail!(
            "usage: run folds <data> <locs> | export <data> <locs> <out> | run <data> <locs> <check>"
        ),
    }
}
