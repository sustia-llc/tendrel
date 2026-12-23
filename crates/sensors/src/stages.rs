//! The stages `folds`, `export` and `run`.

use std::io::{BufRead, Write};
use std::num::NonZeroUsize;

use crate::data::io_error;
use crate::number::finite;
use crate::pins::is_same_set;
use crate::{
    Accuracy, Belief, Design, DistanceModel, Ensemble, HourMeans, Layout, LineCounts, Part,
    Prediction, READS, Request, Row, SensorsError, Source, Verdict, accuracy, check_reference,
    check_same_set, controls, day_errors, distance_models, parallel, passed_days,
    pooled_covariance, verdict,
};

/// The index in `LENGTHS` of the model that the second implementation computes: the length 8 m.
const CHECKED_MODEL: usize = 2;
/// The count of the rows that the second implementation computes: the first ones of the adequacy part.
const CHECKED_ROWS: usize = 3;
/// The names of the rules, in the order of the beliefs of a decision row.
const RULES: [&str; 6] = ["adapt", "fixed", "pooled", "spread", "bound", "worst"];

/// The hour means and the distance models of some rows, and the ensemble of the models.
struct Fit {
    hours: HourMeans,
    residuals: Vec<Vec<f64>>,
    models: Vec<DistanceModel>,
    ensemble: Ensemble,
}

impl Fit {
    /// The fit on `rows`, for the kept sensors of `layout` at `positions`.
    fn new(
        rows: &[&Row],
        layout: &Layout,
        positions: &[(f64, f64)],
        threads: NonZeroUsize,
    ) -> Result<Self, SensorsError> {
        let len = layout.ids.len();
        let hours = HourMeans::new(rows.iter().copied(), len)?;
        let residuals = hours.residuals(rows.iter().copied())?;
        let models = distance_models(&residuals, positions, threads)?;
        let gaussians = parallel::map(threads, &models, |model| {
            Ensemble::gaussian(&model.covariance, len)
        })?;
        Ok(Self {
            ensemble: Ensemble::new(gaussians, &layout.readable, &layout.targets)?,
            hours,
            residuals,
            models,
        })
    }

    /// The belief of `ensemble` after the readings of `request` on `row`.
    fn read(
        &self,
        ensemble: &Ensemble,
        request: Request<'_>,
        row: &Row,
    ) -> Result<Belief, SensorsError> {
        ensemble.read_row(request, self.hours.at(row.hour)?, &row.values)
    }

    /// The 5 sensors that the plan `pooled` reads: those of the one Gaussian with the pooled covariance of the residuals.
    fn pooled_plan(&self, layout: &Layout) -> Result<Vec<usize>, SensorsError> {
        let len = layout.ids.len();
        let covariance = pooled_covariance(&self.residuals, len)?;
        Ensemble::new(
            vec![Ensemble::gaussian(&covariance, len)?],
            &layout.readable,
            &layout.targets,
        )?
        .fixed_plan()
    }
}

/// `Pin` when a rule and its plan read different sets in a row of `rows`, with each model of `fit` alone: `Adapt` against `fixed_plan`, and `Bound` against `worst_plan`.
fn check_one_model(fit: &Fit, rows: &[Row], threads: NonZeroUsize) -> Result<(), SensorsError> {
    for (alone, model) in fit.ensemble.split()?.iter().zip(&fit.models) {
        let (fixed, worst) = (alone.fixed_plan()?, alone.worst_plan()?);
        parallel::map(threads, rows, |row| {
            for (names, request, plan) in [
                ("adapt and fixed", Request::Adapt, &fixed),
                ("bound and worst", Request::Bound, &worst),
            ] {
                let belief = fit.read(alone, request, row)?;
                let pin = format!("{names} with the one model of the length {}", model.length);
                check_same_set(&pin, &belief.read, plan)?;
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// The accuracy of the beliefs `beliefs`, one for each row of `rows`, or `NotFinite` when R² or the coverage is not finite.
fn accuracy_of(
    rows: &[&Row],
    beliefs: &[&Belief],
    layout: &Layout,
) -> Result<Accuracy, SensorsError> {
    let tables: Vec<&[Prediction]> = beliefs.iter().map(|b| &b.predictions[..]).collect();
    let Accuracy { r2, coverage } = accuracy(rows, &tables, &layout.targets);
    Ok(Accuracy {
        r2: finite(r2, "R²")?,
        coverage: finite(coverage, "coverage")?,
    })
}

/// The line with the counts of `lines`.
fn count_line(lines: &LineCounts) -> String {
    let LineCounts {
        read,
        fields,
        id,
        temperature,
        voltage,
        unreadable_date,
        outside,
        kept,
    } = lines;
    format!(
        "lines read={read} fields_bad={fields} id_bad={id} temperature_bad={temperature} voltage_bad={voltage} date_unreadable={unreadable_date} date_outside={outside} kept={kept}"
    )
}

/// The share `count / total`.
fn share(count: usize, total: usize) -> f64 {
    count as f64 / total as f64
}

/// Leaves each day of the fit part out in turn, fits the models on the other days, and writes to `out` the counts of the lines of the whole sensor file and then one line for each day: the count of its rows, the count of the rows where the rule `adapt` and the plan `fixed` read different sets, and the count where the rule `bound` and the plan `worst` do. The last line holds R² and the coverage of `fixed` over the rows of all days, the two shares, the count of the rows, and the count of the dropped rows, whose hour no row of the other days has. It reads the values of the fit part only. It returns `Pin` when a count of the layout is not the one of `design`.
pub fn folds(
    design: &Design,
    source: &impl Source,
    positions: impl BufRead,
    threads: NonZeroUsize,
    mut out: impl Write,
) -> Result<(), SensorsError> {
    let layout = source.presence()?;
    design.check_counts(&layout)?;
    controls()?.check()?;
    let positions = crate::positions(positions, &layout.ids)?;
    let rows = source.values(Part::Fit, &layout)?;
    writeln!(out, "{}", count_line(&layout.lines)).map_err(output)?;
    let mut scored: Vec<&Row> = Vec::new();
    let mut beliefs = Vec::new();
    let (mut different, mut moved, mut dropped) = (0, 0, 0);
    for day in Part::Fit.days() {
        let (left, training): (Vec<&Row>, Vec<&Row>) = rows.iter().partition(|row| row.day == day);
        let fit = Fit::new(&training, &layout, &positions, threads)?;
        let (fixed, worst) = (fit.ensemble.fixed_plan()?, fit.ensemble.worst_plan()?);
        let all = left.len();
        let left: Vec<&Row> = left
            .into_iter()
            .filter(|row| fit.hours.get(row.hour).is_some())
            .collect();
        dropped += all - left.len();
        let read = parallel::map(threads, &left, |row| {
            Ok((
                fit.read(&fit.ensemble, Request::Plan(&fixed), row)?,
                !is_same_set(&fit.read(&fit.ensemble, Request::Adapt, row)?.read, &fixed),
                !is_same_set(&fit.read(&fit.ensemble, Request::Bound, row)?.read, &worst),
            ))
        })?;
        let day_different = read.iter().filter(|(_, differs, _)| *differs).count();
        let day_moved = read.iter().filter(|(_, _, differs)| *differs).count();
        writeln!(
            out,
            "fold={day} rows={} different={day_different} moved={day_moved}",
            left.len()
        )
        .map_err(output)?;
        different += day_different;
        moved += day_moved;
        scored.extend(left);
        beliefs.extend(read.into_iter().map(|(belief, _, _)| belief));
    }
    let beliefs: Vec<&Belief> = beliefs.iter().collect();
    let Accuracy { r2, coverage } = accuracy_of(&scored, &beliefs, &layout)?;
    writeln!(
        out,
        "R2={r2:.6} coverage90={coverage:.6} share_different={:.6} share_moved={:.6} rows={} dropped={dropped}",
        share(different, scored.len()),
        share(moved, scored.len()),
        scored.len()
    )
    .map_err(output)
}

/// The error of a write to the output.
fn output(source: std::io::Error) -> SensorsError {
    io_error("output", source)
}

/// The state of a run after the fit: what the pins and the bars read.
struct Prepared {
    layout: Layout,
    fit: Fit,
    fit_rows: Vec<Row>,
    adequacy_rows: Vec<Row>,
    pooled: Vec<usize>,
}

impl Prepared {
    /// Reads the presence and the values of the fit part and of the adequacy part, checks the counts and the controls, and fits the models on the fit part, in which each hour of the day has a row.
    fn new(
        design: &Design,
        source: &impl Source,
        positions: impl BufRead,
        threads: NonZeroUsize,
    ) -> Result<Self, SensorsError> {
        let layout = source.presence()?;
        design.check_counts(&layout)?;
        controls()?.check()?;
        let positions = crate::positions(positions, &layout.ids)?;
        let fit_rows = source.values(Part::Fit, &layout)?;
        HourMeans::new(&fit_rows, layout.ids.len())?.check_complete()?;
        let references: Vec<&Row> = fit_rows.iter().collect();
        let fit = Fit::new(&references, &layout, &positions, threads)?;
        let pooled = fit.pooled_plan(&layout)?;
        let adequacy_rows = source.values(Part::Adequacy, &layout)?;
        Ok(Self {
            layout,
            fit,
            fit_rows,
            adequacy_rows,
            pooled,
        })
    }

    /// The rows that the second implementation computes, or `Size` when the adequacy part has fewer than 3 rows.
    fn checked_rows(&self) -> Result<&[Row], SensorsError> {
        self.adequacy_rows
            .get(..CHECKED_ROWS)
            .ok_or(SensorsError::Size {
                table: "the table of the adequacy rows",
                expected: CHECKED_ROWS,
                found: self.adequacy_rows.len(),
            })
    }

    /// The predictions that the second implementation computes: those of the model of the length 8 m alone, for each checked row, after the 5 readings of `pooled`.
    fn checked_predictions(&self) -> Result<Vec<Vec<Prediction>>, SensorsError> {
        let alone = &self.fit.ensemble.split()?[CHECKED_MODEL];
        self.checked_rows()?
            .iter()
            .map(|row| {
                let belief = self.fit.read(alone, Request::Plan(&self.pooled), row)?;
                Ok(belief.predictions)
            })
            .collect()
    }
}

/// Writes to `out` the input of a second implementation of the conditioning, one table in each line: a name, for some names an index, and then the entries, with one space between two fields. The lines are, in order: `length` with the length 8 of the model in metres; `noise` with its noise variance in °C²; for each kept sensor `i`, `covariance`, `i` and the row `i` of its covariance, noise included, in °C²; `read` with the positions of the 5 sensors of the plan `pooled` in the order of the readings; `targets` with the positions of the targets; and for each of the first three rows `r` of the adequacy part, `mean`, `r` and the hour mean of each kept sensor in °C, and then `value`, `r` and the 5 values read, in the order of `read`, in °C. A position counts the kept sensors from 0 in ascending order of id, and `r` counts from 0. A number that is not an integer parses back to the same `f64`. No value of a target is written. It returns `Pin` when a count of the layout is not the one of `design` or when a control fails.
pub fn export(
    design: &Design,
    source: &impl Source,
    positions: impl BufRead,
    threads: NonZeroUsize,
    mut out: impl Write,
) -> Result<(), SensorsError> {
    let prepared = Prepared::new(design, source, positions, threads)?;
    let model = &prepared.fit.models[CHECKED_MODEL];
    let mut lines = vec![
        format!("length {}", model.length),
        format!("noise {}", model.noise()),
    ];
    let len = prepared.layout.ids.len();
    for (i, row) in model.covariance.chunks(len).enumerate() {
        lines.push(format!("covariance {i} {}", joined(row)));
    }
    lines.push(format!("read {}", joined(&prepared.pooled)));
    lines.push(format!("targets {}", joined(&prepared.layout.targets)));
    for (r, row) in prepared.checked_rows()?.iter().enumerate() {
        let read: Vec<f64> = prepared.pooled.iter().map(|&s| row.values[s]).collect();
        lines.push(format!(
            "mean {r} {}",
            joined(prepared.fit.hours.at(row.hour)?)
        ));
        lines.push(format!("value {r} {}", joined(&read)));
    }
    for line in lines {
        writeln!(out, "{line}").map_err(output)?;
    }
    Ok(())
}

/// The entries of `values` with one space between two of them.
fn joined<T: ToString>(values: &[T]) -> String {
    let texts: Vec<String> = values.iter().map(T::to_string).collect();
    texts.join(" ")
}

/// The proof that the adequacy bar is passed. `adequacy` alone makes one.
struct Adequate(());

/// The accuracy of the plan `fixed` on the adequacy rows, and `Adequate` when it passes the bar.
fn adequacy(
    prepared: &Prepared,
    fixed: &[usize],
    threads: NonZeroUsize,
) -> Result<(Accuracy, Option<Adequate>), SensorsError> {
    let Prepared { fit, layout, .. } = prepared;
    let rows: Vec<&Row> = prepared.adequacy_rows.iter().collect();
    let beliefs = parallel::map(threads, &rows, |row| {
        fit.read(&fit.ensemble, Request::Plan(fixed), row)
    })?;
    let beliefs: Vec<&Belief> = beliefs.iter().collect();
    let accuracy = accuracy_of(&rows, &beliefs, layout)?;
    let passed = accuracy.is_adequate().then_some(Adequate(()));
    Ok((accuracy, passed))
}

/// The experiment. It checks the pins: the counts of `design`, the controls, the equal sets of each model alone on the rows of the fit part and of the adequacy part, and the file `check` of the second implementation, in the form of `check_reference`, for the model of the length 8 m on the first three adequacy rows after the readings of `pooled`. It then writes to `out` the counts of the lines of the whole sensor file, the counts of the first two parts, the plans, and the adequacy line: R² and the coverage of the plan `fixed` on the adequacy part. When the values of each target are constant over the adequacy part, R² is not finite, and the run returns `NotFinite` and writes no line. When the adequacy bar is missed, it writes one more line and ends, and it asks `source` for no value of the decision part. When the bar is passed, it reads the decision part, checks the equal sets on its rows, and writes the count of the rows of each day and the three hypotheses, each with its count of passed days: `H-C`, `adapt` against `spread`; `H-B`, `adapt` against `fixed` and `pooled`; `H-A`, `bound` against `worst`. When `H-C` misses, the lines of `H-B` and `H-A` say `NOT READABLE`. The last lines are the error of each rule on each day, and the shares of the rows where `adapt` and `fixed`, and `bound` and `worst`, read different sets. A failed pin is an error, and no bar is written after it.
pub fn run(
    design: &Design,
    source: &impl Source,
    positions: impl BufRead,
    check: impl BufRead,
    threads: NonZeroUsize,
    mut out: impl Write,
) -> Result<(), SensorsError> {
    let prepared = Prepared::new(design, source, positions, threads)?;
    let Prepared { layout, fit, .. } = &prepared;
    let plans = Plans {
        fixed: fit.ensemble.fixed_plan()?,
        pooled: prepared.pooled.clone(),
        spread: design.spread_plan(layout)?,
        worst: fit.ensemble.worst_plan()?,
    };
    check_reference(check, &prepared.checked_predictions()?, &layout.targets)?;
    check_one_model(fit, &prepared.fit_rows, threads)?;
    check_one_model(fit, &prepared.adequacy_rows, threads)?;
    let (Accuracy { r2, coverage }, adequate) = adequacy(&prepared, &plans.fixed, threads)?;

    let mut lines = vec![
        count_line(&layout.lines),
        format!(
            "sensors={} targets={} readable={} fit_rows={} adequacy_rows={}",
            layout.ids.len(),
            layout.targets.len(),
            layout.readable.len(),
            prepared.fit_rows.len(),
            prepared.adequacy_rows.len()
        ),
    ];
    for (name, plan) in [
        ("fixed", &plans.fixed),
        ("pooled", &plans.pooled),
        ("spread", &plans.spread),
        ("worst", &plans.worst),
    ] {
        let ids: Vec<usize> = plan.iter().map(|&position| layout.ids[position]).collect();
        lines.push(format!("plan {name}: sensors {}", joined(&ids)));
    }
    lines.push("the pins before the adequacy bar pass".to_owned());
    lines.push(format!(
        "adequacy R2={r2:.6} coverage90={coverage:.6} {}",
        if adequate.is_some() { "PASS" } else { "MISS" }
    ));
    for line in &lines {
        writeln!(out, "{line}").map_err(output)?;
    }
    out.flush().map_err(output)?;
    let decided = match adequate {
        Some(adequate) => decide(&adequate, source, &prepared, &plans, threads)?,
        None => vec!["the adequacy bar is missed, and the run ends here".to_owned()],
    };
    for line in decided {
        writeln!(out, "{line}").map_err(output)?;
    }
    Ok(())
}

/// The positions of the four plans.
struct Plans {
    fixed: Vec<usize>,
    pooled: Vec<usize>,
    spread: Vec<usize>,
    worst: Vec<usize>,
}

/// The lines about the decision part, which `source` reads here.
fn decide(
    _: &Adequate,
    source: &impl Source,
    prepared: &Prepared,
    plans: &Plans,
    threads: NonZeroUsize,
) -> Result<Vec<String>, SensorsError> {
    let Prepared { layout, fit, .. } = prepared;
    let rows = source.values(Part::Decision, layout)?;
    check_one_model(fit, &rows, threads)?;
    let requests: [Request<'_>; RULES.len()] = [
        Request::Adapt,
        Request::Plan(&plans.fixed),
        Request::Plan(&plans.pooled),
        Request::Plan(&plans.spread),
        Request::Bound,
        Request::Plan(&plans.worst),
    ];
    let beliefs = parallel::map(threads, &rows, |row| {
        requests
            .iter()
            .map(|&request| fit.read(&fit.ensemble, request, row))
            .collect::<Result<Vec<_>, _>>()
    })?;
    let references: Vec<&Row> = rows.iter().collect();
    let errors: [Vec<Option<f64>>; RULES.len()] = std::array::from_fn(|rule| {
        let tables: Vec<&[Prediction]> = beliefs.iter().map(|b| &b[rule].predictions[..]).collect();
        day_errors(Part::Decision.days(), &references, &tables, &layout.targets)
    });
    for error in errors.iter().flatten().flatten() {
        finite(*error, "error of a day")?;
    }
    let [adapt, fixed, pooled, spread, bound, worst] = &errors;

    let mut lines = vec!["the pins on the decision rows pass".to_owned()];
    for day in Part::Decision.days() {
        let count = rows.iter().filter(|row| row.day == day).count();
        lines.push(format!("decision day={} rows={count}", date(day)));
    }
    let control = passed_days(adapt, &[spread]);
    let readable = verdict(control) == Verdict::Pass;
    lines.push(hypothesis("H-C", control, true));
    lines.push(hypothesis(
        "H-B",
        passed_days(adapt, &[fixed, pooled]),
        readable,
    ));
    lines.push(hypothesis("H-A", passed_days(bound, &[worst]), readable));
    for (name, table) in RULES.iter().zip(&errors) {
        for (day, error) in Part::Decision.days().zip(table) {
            let error = error.map_or("undefined".to_owned(), |error| format!("{error:.6}"));
            lines.push(format!("E rule={name} day={} {error}", date(day)));
        }
    }
    for (name, a, b) in [("adapt and fixed", 0, 1), ("bound and worst", 4, 5)] {
        let count = beliefs
            .iter()
            .filter(|belief| !is_same_set(&belief[a].read, &belief[b].read))
            .count();
        lines.push(format!(
            "share of the rows where {name} read different sets of {READS}: {:.6}",
            share(count, rows.len())
        ));
    }
    Ok(lines)
}

/// The line of the hypothesis `name`, which passes on `days` days.
fn hypothesis(name: &str, days: usize, readable: bool) -> String {
    let verdict = if readable {
        verdict(days)
    } else {
        Verdict::NotReadable
    };
    match verdict {
        Verdict::Pass => format!("{name} days={days} PASS"),
        Verdict::Miss => format!("{name} days={days} MISS"),
        Verdict::NotReadable => format!("{name} NOT READABLE"),
    }
}

/// The date of the day `day` of the decision part.
fn date(day: usize) -> String {
    format!("2004-03-{:02}", day - 1)
}
