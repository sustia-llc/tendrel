//! A small synthetic network that the stage tests share: 12 sensors with the ids 1 to 12, a source over a text that records its calls, and a second implementation of the conditioning by linear solves on `f64`.

use std::cell::RefCell;
use std::fmt::Write;
use std::num::NonZeroUsize;

use anyhow::Context;
use tendrel_sensors::{
    Counts, Design, Layout, Part, Prediction, Row, SensorsError, Source, presence, values,
};

/// The positions in metres of the sensors 1 to 12. The targets are the ids 3, 6, 9 and 12.
pub const PLACES: [(f64, f64); 12] = [
    (7.0, 6.0),
    (3.5, 1.0),
    (3.0, 16.5),
    (25.5, 3.5),
    (5.0, 13.5),
    (1.0, 4.0),
    (4.0, 4.5),
    (6.5, 17.5),
    (5.0, 9.0),
    (20.0, 17.5),
    (1.0, 5.0),
    (25.5, 10.5),
];

/// The places of a plan `spread` with no sensor near the target 3.
pub const FAR: [usize; 5] = [1, 2, 5, 7, 8];
/// The places of a plan `spread` with a sensor near each target.
pub const NEAR: [usize; 5] = [1, 3, 4, 6, 8];

/// The design of `network(seed, noise, days)` with the plan `spread`.
pub fn design(spread: [usize; 5], decision: usize) -> Design {
    Design {
        counts: Counts {
            sensors: 12,
            targets: 4,
            fit: 72,
            adequacy: 12,
            decision,
        },
        spread,
    }
}

/// The count of threads `count`.
pub fn threads(count: usize) -> anyhow::Result<NonZeroUsize> {
    NonZeroUsize::new(count).context("the count of threads is 0")
}

/// The file of positions of `PLACES`.
pub fn places() -> String {
    PLACES
        .iter()
        .enumerate()
        .map(|(index, (x, y))| format!("{} {x} {y}\n", index + 1))
        .collect()
}

/// The date of the day `day`, counted from 2004-02-28.
pub fn date(day: usize) -> String {
    if day < 2 {
        format!("2004-02-{}", 28 + day)
    } else {
        format!("2004-03-{:02}", day - 1)
    }
}

/// A line of the sensor file.
pub fn line(day: usize, time: &str, id: usize, temperature: f64, voltage: f64) -> String {
    format!(
        "{} {time} 1 {id} {temperature} 40.5 100 {voltage}\n",
        date(day)
    )
}

/// A generator of numbers from a fixed seed.
pub struct Generator(pub u64);

impl Generator {
    /// A number from 0 to 1.
    pub fn uniform(&mut self) -> f64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as f64 / (1u64 << 31) as f64
    }

    /// A number with mean 0 and variance 1, close to a Gaussian one.
    pub fn normal(&mut self) -> f64 {
        (0..12).map(|_| self.uniform()).sum::<f64>() - 6.0
    }
}

/// The lower Cholesky factor of the field of variance 4 and length `length` at `PLACES`.
fn field_factor(length: f64) -> Vec<Vec<f64>> {
    let mut lower = vec![vec![0.0f64; 12]; 12];
    for i in 0..12 {
        for j in 0..=i {
            let (a, b) = (PLACES[i], PLACES[j]);
            let entry = 4.0 * (-(a.0 - b.0).hypot(a.1 - b.1) / length).exp();
            let dot: f64 = (0..j).map(|k| lower[i][k] * lower[j][k]).sum();
            lower[i][j] = if i == j {
                (entry - dot).sqrt()
            } else {
                (entry - dot) / lower[j][j]
            };
        }
    }
    lower
}

/// The last lines of the file of `network`: 1 line without 8 fields, 2 with a bad id, 3 with a bad temperature, 4 with a bad voltage, 5 with an unreadable date and 6 with a date outside the 22 days.
fn dropped_lines() -> String {
    [
        (1, "2004-02-28 01:00:00 1 1 20 40 100"),
        (2, "2004-02-28 01:00:00 1 55 20 40 100 2.5"),
        (3, "2004-03-10 01:00:00 1 1 122.153 40 100 2.5"),
        (4, "2004-03-15 01:00:00 1 1 20 40 100 2.1"),
        (5, "2004-02-30 01:00:00 1 1 20 40 100 2.5"),
        (6, "2004-04-05 01:00:00 1 1 20 40 100 2.5"),
    ]
    .into_iter()
    .map(|(count, line)| format!("{line}\n").repeat(count))
    .collect()
}

/// The line with the counts of the file `data`, which ends with `dropped_lines`.
pub fn count_line(data: &str) -> String {
    let read = data.lines().count();
    format!(
        "lines read={read} fields_bad=1 id_bad=2 temperature_bad=3 voltage_bad=4 date_unreadable=5 date_outside=6 kept={}",
        read - 21
    )
}

/// The sensor file of a network with 72 fit rows, 1 for each hour of the days 0, 1 and 2; 12 adequacy rows, on the day 11; and 4 rows on each decision day of `days`. A value is an hour mean plus a draw of a field of variance 4, whose length is 64 m and 4 m in turn, plus a noise of standard deviation 0.2, and of `noise` on the adequacy day. The file ends with `dropped_lines`.
pub fn network(seed: u64, noise: f64, days: &[usize]) -> String {
    let factors = [4.0, 64.0].map(field_factor);
    let mut generator = Generator(seed);
    let mut text = String::new();
    let mut rows = 0;
    let mut add = |day: usize, hour: usize, minute: usize, noise: f64| {
        let z: Vec<f64> = (0..12).map(|_| generator.normal()).collect();
        rows += 1;
        for (sensor, row) in factors[rows % 2].iter().enumerate() {
            let field: f64 = row.iter().zip(&z).map(|(a, b)| a * b).sum();
            let value = 20.0 + (hour % 12) as f64 + field + noise * generator.normal();
            let time = format!("{hour:02}:{minute:02}:01.5");
            text += &line(day, &time, sensor + 1, value, 2.5);
        }
    };
    for day in 0..3 {
        for hour in 0..24 {
            add(day, hour, 10, 0.2);
        }
    }
    for hour in 0..12 {
        add(11, 2 * hour, 30, noise);
    }
    for &day in days {
        for hour in 0..4 {
            add(day, 6 * hour, 50, 0.2);
        }
    }
    text + &dropped_lines()
}

/// A source over a sensor file in memory. `calls` holds the parts whose values were asked for, in order.
pub struct Text {
    pub data: String,
    pub calls: RefCell<Vec<Part>>,
}

impl Text {
    pub fn new(data: String) -> Self {
        Self {
            data,
            calls: RefCell::new(Vec::new()),
        }
    }
}

impl Source for Text {
    fn presence(&self) -> Result<Layout, SensorsError> {
        presence(self.data.as_bytes())
    }

    fn values(&self, part: Part, layout: &Layout) -> Result<Vec<Row>, SensorsError> {
        self.calls.borrow_mut().push(part);
        values(self.data.as_bytes(), part, layout)
    }
}

/// The solution of `a x = b` for a positive definite matrix `a`, and the logarithm of its determinant, by elimination.
pub fn solve(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> (Vec<f64>, f64) {
    let n = b.len();
    let mut log_det = 0.0;
    for k in 0..n {
        log_det += a[k][k].ln();
        for r in k + 1..n {
            let factor = a[r][k] / a[k][k];
            let top = a[k].clone();
            for (entry, t) in a[r].iter_mut().zip(&top) {
                *entry -= factor * t;
            }
            b[r] -= factor * b[k];
        }
    }
    for k in (0..n).rev() {
        let tail: f64 = (k + 1..n).map(|c| a[k][c] * b[c]).sum();
        b[k] = (b[k] - tail) / a[k][k];
    }
    (b, log_det)
}

/// The prediction at `target` given the values `values` at `read`, for the mean `mean` and the row-major covariance `covariance`, from the joint covariance of the readings.
pub fn condition(
    covariance: &[f64],
    mean: &[f64],
    read: &[usize],
    values: &[f64],
    target: usize,
) -> Prediction {
    let at = |i: usize, j: usize| covariance[i * mean.len() + j];
    let joint: Vec<Vec<f64>> = read
        .iter()
        .map(|&i| read.iter().map(|&j| at(i, j)).collect())
        .collect();
    let cross: Vec<f64> = read.iter().map(|&i| at(i, target)).collect();
    let (gain, _) = solve(joint, cross.clone());
    let shift: f64 = gain
        .iter()
        .zip(read.iter().zip(values))
        .map(|(g, (&i, x))| g * (x - mean[i]))
        .sum();
    let explained: f64 = gain.iter().zip(&cross).map(|(g, c)| g * c).sum();
    Prediction {
        mean: mean[target] + shift,
        variance: at(target, target) - explained,
    }
}

/// The entries of the line of `text` that starts with the fields `name`, as numbers.
pub fn entries(text: &str, name: &str) -> anyhow::Result<Vec<f64>> {
    let rest = text
        .lines()
        .find_map(|line| line.strip_prefix(name)?.strip_prefix(' '))
        .with_context(|| format!("no line {name}"))?;
    rest.split(' ').map(|field| Ok(field.parse()?)).collect()
}

/// The check file that the second implementation writes for the output `export` of the stage `export`.
pub fn reference(export: &str) -> anyhow::Result<String> {
    let index = |name: &str| -> anyhow::Result<Vec<usize>> {
        Ok(entries(export, name)?.iter().map(|&x| x as usize).collect())
    };
    let (read, targets) = (index("read")?, index("targets")?);
    let len = entries(export, "mean 0")?.len();
    let mut covariance = Vec::new();
    for i in 0..len {
        covariance.extend(entries(export, &format!("covariance {i}"))?);
    }
    let mut text = String::new();
    for row in 0..3 {
        let mean = entries(export, &format!("mean {row}"))?;
        let values = entries(export, &format!("value {row}"))?;
        for &target in &targets {
            let Prediction { mean, variance } =
                condition(&covariance, &mean, &read, &values, target);
            writeln!(text, "{row} {target} {mean} {variance}")?;
        }
    }
    Ok(text)
}
