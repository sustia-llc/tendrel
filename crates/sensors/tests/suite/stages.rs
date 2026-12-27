//! The stages `folds`, `export` and `run` on the synthetic network, against the lines that a second implementation gives. It takes the fitted models from the crate and computes each condition from the joint covariance of the readings. One test holds the error `NotFinite` of the error of a day, with a source that gives the value 1e200 at one target of the first decision row.

use std::cell::RefCell;
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};

use anyhow::{Context, ensure};

use crate::common::{
    FAR, NEAR, PLACES, Text, condition, count_line, date, design, entries, line, network, places,
    reference, solve, threads,
};
use tendrel_sensors::{
    Design, DistanceModel, Ensemble, HourMeans, Layout, Part, Prediction, Row, SensorsError,
    Source, distance_models, export, folds, greatest_mixture_variance, pooled_covariance, run,
};

const DAYS: [usize; 6] = [16, 17, 18, 19, 20, 21];
const SEED: u64 = 6355;

/// A rule of the second implementation.
#[derive(Clone, Copy, PartialEq)]
enum Rule {
    Adapt,
    Bound,
    Fixed,
    Worst,
}

/// The hour means and the models that `rows` give.
struct Second {
    hours: HourMeans,
    residuals: Vec<Vec<f64>>,
    models: Vec<DistanceModel>,
    layout: Layout,
}

impl Second {
    fn new(rows: &[&Row], layout: &Layout) -> anyhow::Result<Self> {
        let hours = HourMeans::new(rows.iter().copied(), 12)?;
        let residuals = hours.residuals(rows.iter().copied())?;
        let models = distance_models(&residuals, &PLACES, threads(4)?)?;
        Ok(Self {
            hours,
            residuals,
            models,
            layout: layout.clone(),
        })
    }

    /// The weights after the readings `read` of a row, from the joint density of the values.
    fn weights(&self, mean: &[f64], values: &[f64], read: &[usize]) -> Vec<f64> {
        let residual: Vec<f64> = read.iter().map(|&i| values[i] - mean[i]).collect();
        let logs: Vec<f64> = self
            .models
            .iter()
            .map(|model| {
                let joint = read
                    .iter()
                    .map(|&i| read.iter().map(|&j| model.covariance[i * 12 + j]).collect())
                    .collect();
                let (z, log_det) = solve(joint, residual.clone());
                let square: f64 = z.iter().zip(&residual).map(|(a, b)| a * b).sum();
                -0.5 * (square + log_det)
            })
            .collect();
        let top = logs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let sum: f64 = logs.iter().map(|log| (log - top).exp()).sum();
        logs.iter().map(|log| (log - top).exp() / sum).collect()
    }

    /// For each model, the predictions at the targets after the readings `read`.
    fn alone(&self, mean: &[f64], values: &[f64], read: &[usize]) -> Vec<Vec<Prediction>> {
        let given: Vec<f64> = read.iter().map(|&i| values[i]).collect();
        let targets = &self.layout.targets;
        self.models
            .iter()
            .map(|model| {
                targets
                    .iter()
                    .map(|&t| condition(&model.covariance, mean, read, &given, t))
                    .collect()
            })
            .collect()
    }

    /// The 5 positions that `rule` reads in a row.
    fn choose(&self, rule: Rule, mean: &[f64], values: &[f64]) -> anyhow::Result<Vec<usize>> {
        let mut read: Vec<usize> = Vec::new();
        for _ in 0..5 {
            let weights = match rule {
                Rule::Adapt => self.weights(mean, values, &read),
                _ => vec![1.0 / 6.0; 6],
            };
            let means: Vec<Vec<f64>> = self
                .alone(mean, values, &read)
                .iter()
                .map(|table| table.iter().map(|p| p.mean).collect())
                .collect();
            let mut best = (f64::INFINITY, 0);
            for &s in self.layout.readable.iter().filter(|s| !read.contains(s)) {
                let next = [&read[..], &[s]].concat();
                let sums: Vec<f64> = self
                    .alone(mean, values, &next)
                    .iter()
                    .map(|table| table.iter().map(|p| p.variance).sum())
                    .collect();
                let score = match rule {
                    Rule::Adapt | Rule::Fixed => {
                        sums.iter().zip(&weights).map(|(v, w)| v * w).sum()
                    }
                    Rule::Worst => sums.iter().copied().fold(0.0, f64::max),
                    Rule::Bound => greatest_mixture_variance(&sums, &means)?,
                };
                if score < best.0 {
                    best = (score, s);
                }
            }
            read.push(best.1);
        }
        Ok(read)
    }

    /// The prediction of the mixture at each target after the readings `read` of `row`.
    fn predict(&self, row: &Row, read: &[usize]) -> anyhow::Result<Vec<Prediction>> {
        let mean = self.hours.at(row.hour)?;
        let weights = self.weights(mean, &row.values, read);
        let alone = self.alone(mean, &row.values, read);
        Ok((0..self.layout.targets.len())
            .map(|t| {
                let mean: f64 = weights.iter().zip(&alone).map(|(w, p)| w * p[t].mean).sum();
                let square: f64 = weights
                    .iter()
                    .zip(&alone)
                    .map(|(w, p)| w * (p[t].variance + p[t].mean.powi(2)))
                    .sum();
                Prediction {
                    mean,
                    variance: square - mean * mean,
                }
            })
            .collect())
    }

    /// R² and the coverage of the 90 % interval over the rows and the predictions of `pairs`.
    fn scores(&self, pairs: &[(&Row, Vec<Prediction>)]) -> (f64, f64) {
        let (mut errors, mut total, mut inside) = (0.0, 0.0, 0.0);
        for (place, &target) in self.layout.targets.iter().enumerate() {
            let values: Vec<f64> = pairs.iter().map(|(row, _)| row.values[target]).collect();
            let mean = values.iter().sum::<f64>() / values.len() as f64;
            for (value, (_, table)) in values.iter().zip(pairs) {
                let error = value - table[place].mean;
                errors += error * error;
                total += (value - mean).powi(2);
                inside += f64::from(u8::from(
                    error.abs() <= 1.6449 * table[place].variance.sqrt(),
                ));
            }
        }
        let count = pairs.len() * self.layout.targets.len();
        (1.0 - errors / total, inside / count as f64)
    }
}

fn differ(a: &[usize], b: &[usize]) -> bool {
    a.iter().any(|s| !b.contains(s))
}

fn joined(ids: &[usize]) -> String {
    ids.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

/// The text that `folds` writes.
fn folds_text(design: &Design, source: &Text, count: usize) -> anyhow::Result<String> {
    let mut out = Vec::new();
    folds(
        design,
        source,
        places().as_bytes(),
        threads(count)?,
        &mut out,
    )?;
    Ok(String::from_utf8(out)?)
}

/// The text that `export` writes.
fn export_text(design: &Design, source: &Text) -> anyhow::Result<String> {
    let mut out = Vec::new();
    export(design, source, places().as_bytes(), threads(4)?, &mut out)?;
    Ok(String::from_utf8(out)?)
}

/// The text that `run` writes, and its result, with the check file `check`.
fn run_text(
    design: &Design,
    source: &impl Source,
    check: &str,
    count: usize,
) -> anyhow::Result<(String, Result<(), SensorsError>)> {
    let mut out = Vec::new();
    let result = run(
        design,
        source,
        places().as_bytes(),
        check.as_bytes(),
        threads(count)?,
        &mut out,
    );
    Ok((String::from_utf8(out)?, result))
}

#[test]
fn folds_leaves_each_day_out_in_turn() -> anyhow::Result<()> {
    let data = network(SEED, 0.2, &DAYS);
    // The hour 23 has no row on the days 1 and 2, so its row of the day 0 is dropped.
    let data: String = data
        .lines()
        .filter(|line| !["2004-02-29 23:", "2004-03-01 23:"].contains(&&line[..14]))
        .map(|line| format!("{line}\n"))
        .collect();
    let mut design = design(FAR, 24);
    design.counts.fit = 70;
    let source = Text::new(data);
    let observed = folds_text(&design, &source, 7)?;
    assert_eq!(
        *source.calls.borrow(),
        [Part::Fit],
        "the parts whose values are read"
    );

    let layout = source.presence()?;
    let rows = source.values(Part::Fit, &layout)?;
    let mut lines = vec![count_line(&source.data)];
    let mut pairs = Vec::new();
    let (mut different, mut moved) = (0, 0);
    let mut last = None;
    for day in 0..11 {
        let training: Vec<&Row> = rows.iter().filter(|row| row.day != day).collect();
        let second = Second::new(&training, &layout)?;
        let zero = [0.0; 12];
        let fixed = second.choose(Rule::Fixed, &zero, &zero)?;
        let worst = second.choose(Rule::Worst, &zero, &zero)?;
        let (mut count, mut day_different, mut day_moved) = (0, 0, 0);
        for row in rows.iter().filter(|row| row.day == day) {
            let Some(mean) = second.hours.get(row.hour) else {
                continue;
            };
            let adapt = second.choose(Rule::Adapt, mean, &row.values)?;
            let bound = second.choose(Rule::Bound, mean, &row.values)?;
            day_different += usize::from(differ(&adapt, &fixed));
            day_moved += usize::from(differ(&bound, &worst));
            pairs.push((row, second.predict(row, &fixed)?));
            count += 1;
        }
        lines.push(format!(
            "fold={day} rows={count} different={day_different} moved={day_moved}"
        ));
        different += day_different;
        moved += day_moved;
        last = Some(second);
    }
    let (r2, coverage) = last.context("no fold")?.scores(&pairs);
    lines.push(format!(
        "R2={r2:.6} coverage90={coverage:.6} share_different={:.6} share_moved={:.6} rows=69 dropped=1",
        f64::from(different as u32) / 69.0,
        f64::from(moved as u32) / 69.0
    ));
    ensure!(
        different > 0 && moved > 0,
        "the network has no row with different sets: {different} and {moved}"
    );
    assert_eq!(observed.lines().collect::<Vec<_>>(), lines);
    Ok(())
}

#[test]
fn export_writes_the_model_and_no_value_of_a_target() -> anyhow::Result<()> {
    let source = Text::new(network(SEED, 0.2, &DAYS));
    let design = design(FAR, 24);
    let text = export_text(&design, &source)?;
    assert_eq!(
        *source.calls.borrow(),
        [Part::Fit, Part::Adequacy],
        "the parts whose values are read"
    );
    let layout = source.presence()?;
    let rows = source.values(Part::Fit, &layout)?;
    let second = Second::new(&rows.iter().collect::<Vec<_>>(), &layout)?;
    let adequacy = source.values(Part::Adequacy, &layout)?;

    let model = &second.models[2];
    let pooled = pooled_covariance(&second.residuals, 12)?;
    let pooled = Ensemble::new(
        vec![Ensemble::gaussian(&pooled, 12)?],
        &layout.readable,
        &layout.targets,
    )?
    .fixed_plan()?;
    let numbers = |ids: &[usize]| -> Vec<f64> { ids.iter().map(|&id| id as f64).collect() };
    let mut expected = vec![
        ("length".to_owned(), vec![8.0]),
        ("noise".to_owned(), vec![model.field * model.ratio]),
    ];
    for i in 0..12 {
        let row = model.covariance[12 * i..12 * (i + 1)].to_vec();
        expected.push((format!("covariance {i}"), row));
    }
    expected.push(("read".to_owned(), numbers(&pooled)));
    expected.push(("targets".to_owned(), vec![2.0, 5.0, 8.0, 11.0]));
    for (r, row) in adequacy.iter().take(3).enumerate() {
        expected.push((format!("mean {r}"), second.hours.at(row.hour)?.to_vec()));
        let read = pooled.iter().map(|&s| row.values[s]).collect();
        expected.push((format!("value {r}"), read));
    }
    for (name, values) in &expected {
        assert_eq!(&entries(&text, name)?, values, "the line {name}");
    }
    assert_eq!(text.lines().count(), expected.len(), "count of the lines");
    for row in adequacy.iter().take(3) {
        for &target in &layout.targets {
            let value = row.values[target].to_string();
            ensure!(
                !text.split_whitespace().any(|field| field == value),
                "the value {value} of the target {target} is written"
            );
        }
    }
    Ok(())
}

/// The lines of `run` that the second implementation gives, with the plan of the positions `spread`, and whether the adequacy bar is passed.
fn expected_run(source: &Text, spread: [usize; 5]) -> anyhow::Result<(Vec<String>, bool)> {
    let layout = source.presence()?;
    let fit = source.values(Part::Fit, &layout)?;
    let second = Second::new(&fit.iter().collect::<Vec<_>>(), &layout)?;
    let zero = [0.0; 12];
    let mut single = Second::new(&fit.iter().collect::<Vec<_>>(), &layout)?;
    let covariance = pooled_covariance(&single.residuals, 12)?;
    for model in &mut single.models {
        model.covariance.clone_from(&covariance);
    }
    let fixed = second.choose(Rule::Fixed, &zero, &zero)?;
    let pooled = single.choose(Rule::Fixed, &zero, &zero)?;
    let spread = spread.map(|place| layout.readable[place - 1]).to_vec();
    let worst = second.choose(Rule::Worst, &zero, &zero)?;
    let mut lines = vec![
        count_line(&source.data),
        "sensors=12 targets=4 readable=8 fit_rows=72 adequacy_rows=12".to_owned(),
    ];
    for (name, plan) in [
        ("fixed", &fixed),
        ("pooled", &pooled),
        ("spread", &spread),
        ("worst", &worst),
    ] {
        let ids: Vec<usize> = plan.iter().map(|&s| layout.ids[s]).collect();
        lines.push(format!("plan {name}: sensors {}", joined(&ids)));
    }
    lines.push("the pins before the adequacy bar pass".to_owned());
    let adequacy = source.values(Part::Adequacy, &layout)?;
    let pairs = adequacy
        .iter()
        .map(|row| Ok((row, second.predict(row, &fixed)?)))
        .collect::<anyhow::Result<Vec<_>>>()?;
    let (r2, coverage) = second.scores(&pairs);
    let passes = r2 >= 0.8 && (0.85..=0.95).contains(&coverage);
    let word = if passes { "PASS" } else { "MISS" };
    lines.push(format!(
        "adequacy R2={r2:.6} coverage90={coverage:.6} {word}"
    ));
    if !passes {
        lines.push("the adequacy bar is missed, and the run ends here".to_owned());
        return Ok((lines, false));
    }

    let decision = source.values(Part::Decision, &layout)?;
    let (mut different, mut moved) = (0, 0);
    let mut errors = vec![vec![(0.0, 0usize); 6]; 6];
    for row in &decision {
        let mean = second.hours.at(row.hour)?;
        let adapt = second.choose(Rule::Adapt, mean, &row.values)?;
        let bound = second.choose(Rule::Bound, mean, &row.values)?;
        different += usize::from(differ(&adapt, &fixed));
        moved += usize::from(differ(&bound, &worst));
        for (rule, read) in [&adapt, &fixed, &pooled, &spread, &bound, &worst]
            .iter()
            .enumerate()
        {
            for (p, &target) in second.predict(row, read)?.iter().zip(&layout.targets) {
                let (sum, count) = &mut errors[rule][row.day - 16];
                *sum += (row.values[target] - p.mean).powi(2);
                *count += 1;
            }
        }
    }
    let error = |rule: usize, day: usize| {
        let (sum, count) = errors[rule][day];
        (count > 0).then(|| sum / count as f64)
    };
    let days = |arm: usize, nulls: &[usize]| {
        (0..6)
            .filter(|&day| {
                nulls
                    .iter()
                    .all(|&null| match (error(arm, day), error(null, day)) {
                        (Some(a), Some(b)) => a <= 0.98 * b,
                        _ => false,
                    })
            })
            .count()
    };
    lines.push("the pins on the decision rows pass".to_owned());
    for day in DAYS {
        let count = decision.iter().filter(|row| row.day == day).count();
        lines.push(format!("decision day={} rows={count}", date(day)));
    }
    let word = |days: usize| if days >= 5 { "PASS" } else { "MISS" };
    let control = days(0, &[3]);
    lines.push(format!("H-C days={control} {}", word(control)));
    for (name, count) in [("H-B", days(0, &[1, 2])), ("H-A", days(4, &[5]))] {
        lines.push(if control >= 5 {
            format!("{name} days={count} {}", word(count))
        } else {
            format!("{name} NOT READABLE")
        });
    }
    for (rule, name) in ["adapt", "fixed", "pooled", "spread", "bound", "worst"]
        .iter()
        .enumerate()
    {
        for day in 0..6 {
            let error = error(rule, day).map_or("undefined".to_owned(), |e| format!("{e:.6}"));
            lines.push(format!("E rule={name} day={} {error}", date(16 + day)));
        }
    }
    for (name, count) in [("adapt and fixed", different), ("bound and worst", moved)] {
        lines.push(format!(
            "share of the rows where {name} read different sets of 5: {:.6}",
            f64::from(count as u32) / decision.len() as f64
        ));
    }
    Ok((lines, true))
}

/// The lines of the hypotheses in `text`.
fn hypotheses(text: &str) -> Vec<&str> {
    text.lines().filter(|line| line.starts_with("H-")).collect()
}

#[test]
fn run_gives_the_lines_of_the_second_implementation() -> anyhow::Result<()> {
    let source = Text::new(network(SEED, 0.2, &DAYS));
    let design = design(FAR, 24);
    let check = reference(&export_text(&design, &source)?)?;
    source.calls.borrow_mut().clear();
    let (observed, result) = run_text(&design, &source, &check, 1)?;
    result?;
    assert_eq!(
        *source.calls.borrow(),
        [Part::Fit, Part::Adequacy, Part::Decision],
        "the parts whose values are read"
    );
    let (expected, passes) = expected_run(&source, FAR)?;
    ensure!(passes, "the network misses the adequacy bar: {observed}");
    assert_eq!(observed.lines().collect::<Vec<_>>(), expected);
    // On this network, `adapt` passes on 5 days against `fixed` alone and on 5 days against `pooled` alone.
    assert_eq!(
        hypotheses(&observed),
        ["H-C days=6 PASS", "H-B days=4 MISS", "H-A days=5 PASS"]
    );
    let (parallel, result) = run_text(&design, &source, &check, 7)?;
    result?;
    assert_eq!(parallel, observed, "on 7 threads");
    Ok(())
}

/// Each target has the value 20 in each row of the adequacy day, so the sum of the squared distances from the target means is 0.
#[test]
fn an_adequacy_part_with_constant_targets_is_an_error() -> anyhow::Result<()> {
    let data: String = network(SEED, 0.2, &DAYS)
        .lines()
        .map(|text| {
            let fields: Vec<&str> = text.split(' ').collect();
            match fields[..] {
                [day, time, _, id @ ("3" | "6" | "9" | "12"), ..] if day == date(11) => {
                    Ok(line(11, time, id.parse()?, 20.0, 2.5))
                }
                _ => Ok(format!("{text}\n")),
            }
        })
        .collect::<anyhow::Result<_>>()?;
    let source = Text::new(data);
    let design = design(FAR, 24);
    let check = reference(&export_text(&design, &source)?)?;
    source.calls.borrow_mut().clear();
    let (observed, result) = run_text(&design, &source, &check, 4)?;
    assert!(
        matches!(result, Err(SensorsError::NotFinite { what: "R²" })),
        "observed {result:?} after the output {observed:?}"
    );
    assert_eq!(observed, "", "the output");
    assert_eq!(
        *source.calls.borrow(),
        [Part::Fit, Part::Adequacy],
        "the parts whose values are read"
    );
    Ok(())
}

/// A source whose first row of the decision part has the value `value` at the position `position`.
struct Changed {
    text: Text,
    position: usize,
    value: f64,
}

impl Source for Changed {
    fn presence(&self) -> Result<Layout, SensorsError> {
        self.text.presence()
    }

    fn values(&self, part: Part, layout: &Layout) -> Result<Vec<Row>, SensorsError> {
        let mut rows = self.text.values(part, layout)?;
        let first = rows.first_mut().filter(|_| part == Part::Decision);
        if let Some(entry) = first.and_then(|row| row.values.get_mut(self.position)) {
            *entry = self.value;
        }
        Ok(rows)
    }
}

/// The first decision row has the value 1e200 at the first target, which no rule reads. The square of its distance from a predicted mean is above each finite `f64`, and so is the error of its day.
#[test]
fn an_error_of_a_day_that_is_not_finite_is_an_error() -> anyhow::Result<()> {
    let text = Text::new(network(SEED, 0.2, &DAYS));
    let design = design(FAR, 24);
    let check = reference(&export_text(&design, &text)?)?;
    let position = *text.presence()?.targets.first().context("no target")?;
    let source = Changed {
        text,
        position,
        value: 1e200,
    };
    let (observed, result) = run_text(&design, &source, &check, 4)?;
    let errors: Vec<&str> = observed
        .lines()
        .filter(|line| line.starts_with("E rule=") && line.ends_with(" inf"))
        .collect();
    assert!(
        matches!(
            result,
            Err(SensorsError::NotFinite {
                what: "error of a day"
            })
        ),
        "observed {result:?}, with the lines {errors:?}"
    );
    Ok(())
}

/// A source whose values of the decision part panic.
struct Panicking(Text);

impl Source for Panicking {
    fn presence(&self) -> Result<Layout, SensorsError> {
        self.0.presence()
    }

    fn values(&self, part: Part, layout: &Layout) -> Result<Vec<Row>, SensorsError> {
        assert_ne!(part, Part::Decision, "the decision part is asked for");
        self.0.values(part, layout)
    }
}

/// A writer whose bytes reach `shared` at a flush.
struct Flushed<'a> {
    pending: Vec<u8>,
    shared: &'a RefCell<Vec<u8>>,
}

impl Write for Flushed<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.pending.write(bytes)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.shared.borrow_mut().append(&mut self.pending);
        Ok(())
    }
}

#[test]
fn the_adequacy_line_is_flushed_before_the_decision_part_is_read() -> anyhow::Result<()> {
    let text = Text::new(network(SEED, 0.2, &DAYS));
    let design = design(FAR, 24);
    let check = reference(&export_text(&design, &text)?)?;
    let source = Panicking(text);
    let shared = RefCell::new(Vec::new());
    let (places, threads) = (places(), threads(4)?);
    let caught = catch_unwind(AssertUnwindSafe(|| {
        let out = Flushed {
            pending: Vec::new(),
            shared: &shared,
        };
        run(
            &design,
            &source,
            places.as_bytes(),
            check.as_bytes(),
            threads,
            out,
        )
    }));
    ensure!(caught.is_err(), "no panic: observed {caught:?}");
    let observed = String::from_utf8(shared.into_inner())?;
    let last = observed.lines().last().unwrap_or_default();
    assert!(
        last.starts_with("adequacy R2=") && last.ends_with(" PASS"),
        "the last flushed line: observed {last:?}, expected the adequacy line"
    );
    Ok(())
}

/// The last decision day has no row.
#[test]
fn a_miss_of_the_control_leaves_the_other_two_not_readable() -> anyhow::Result<()> {
    let source = Text::new(network(SEED, 0.2, &DAYS[..5]));
    let design = design(NEAR, 20);
    let check = reference(&export_text(&design, &source)?)?;
    let (observed, result) = run_text(&design, &source, &check, 4)?;
    result?;
    let lines = hypotheses(&observed);
    ensure!(
        lines.len() == 3 && lines[0].ends_with("MISS"),
        "the control: observed {lines:?}"
    );
    assert_eq!(lines[1..], ["H-B NOT READABLE", "H-A NOT READABLE"]);
    assert_eq!(
        observed.lines().collect::<Vec<_>>(),
        expected_run(&source, NEAR)?.0,
        "with the reports after the hypotheses"
    );
    for expected in [
        "decision day=2004-03-20 rows=0",
        "E rule=adapt day=2004-03-20 undefined",
    ] {
        assert!(
            observed.lines().any(|line| line == expected),
            "observed {observed}, expected the line {expected}"
        );
    }
    Ok(())
}

#[test]
fn a_miss_of_the_adequacy_bar_reads_no_decision_value() -> anyhow::Result<()> {
    let source = Text::new(network(SEED, 3.0, &DAYS));
    let design = design(FAR, 24);
    let check = reference(&export_text(&design, &source)?)?;
    let (expected, passes) = expected_run(&source, FAR)?;
    ensure!(!passes, "the noisy network passes the adequacy bar");
    source.calls.borrow_mut().clear();
    let (observed, result) = run_text(&design, &source, &check, 4)?;
    result?;
    assert_eq!(
        *source.calls.borrow(),
        [Part::Fit, Part::Adequacy],
        "the parts whose values are read"
    );
    assert_eq!(observed.lines().collect::<Vec<_>>(), expected);
    assert!(
        !observed.contains("decision") && !observed.contains("H-") && !observed.contains("E rule"),
        "observed {observed}"
    );
    Ok(())
}

#[test]
fn a_failed_pin_ends_the_run_before_each_bar() -> anyhow::Result<()> {
    let source = Text::new(network(SEED, 0.2, &DAYS));
    let good = design(FAR, 24);
    let check = reference(&export_text(&good, &source)?)?;
    let mut designs = [good; 5];
    designs[0].counts.sensors += 1;
    designs[1].counts.targets += 1;
    designs[2].counts.fit += 1;
    designs[3].counts.adequacy += 1;
    designs[4].counts.decision += 1;
    let mut cases: Vec<(Design, String, &str)> = designs
        .into_iter()
        .zip([
            "the sensors",
            "the targets",
            "the fit rows",
            "the adequacy rows",
            "the decision rows",
        ])
        .map(|(design, name)| (design, check.clone(), name))
        .collect();
    let mut fields: Vec<String> = check.split_whitespace().map(str::to_owned).collect();
    let last: f64 = fields.last().context("no field")?.parse()?;
    let end = fields.len() - 1;
    fields[end] = (last * (1.0 + 2e-9)).to_string();
    let off: String = fields
        .chunks(4)
        .map(|line| format!("{}\n", line.join(" ")))
        .collect();
    cases.push((good, off, "variance of the row 2, target 11"));
    let shorter: String = check
        .lines()
        .take(11)
        .map(|line| format!("{line}\n"))
        .collect();
    cases.push((good, shorter, "no line for the row 2 and the target 11"));
    for (design, check, name) in cases {
        source.calls.borrow_mut().clear();
        let (observed, result) = run_text(&design, &source, &check, 4)?;
        let error = result.err().with_context(|| format!("{name}: no error"))?;
        assert!(
            error.to_string().contains(name),
            "observed the error {error}, expected one with {name}"
        );
        assert_eq!(observed, "", "{name}: the output");
        assert!(
            !source.calls.borrow().contains(&Part::Decision),
            "{name}: the decision part is read"
        );
    }
    Ok(())
}

#[test]
fn a_fit_part_without_a_row_at_an_hour_is_an_error() -> anyhow::Result<()> {
    let data: String = network(SEED, 0.2, &DAYS)
        .lines()
        .filter(|line| !line.contains(" 07:"))
        .map(|line| format!("{line}\n"))
        .collect();
    let source = Text::new(data);
    let mut design = design(FAR, 24);
    design.counts.fit = 69;
    let (observed, result) = run_text(&design, &source, "", 4)?;
    assert!(
        matches!(result, Err(SensorsError::HourWithoutRow { hour: 7 })),
        "observed {result:?}"
    );
    assert_eq!(observed, "", "the output");
    Ok(())
}
