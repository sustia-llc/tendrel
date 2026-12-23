//! The sensor file and the file of positions: the cleaning, the bins, the parts, the kept sensors and the complete rows.

use std::fs::File;
use std::io::{BufRead, BufReader};
use std::ops::Range;
use std::path::PathBuf;

use crate::SensorsError;

/// The count of the sensors of the network. Their ids are 1 to `SENSORS`.
const SENSORS: usize = 54;
/// The count of the bins of 10 minutes of a day.
const BINS: usize = 144;
/// The count of the days of the three parts. The day 0 is 2004-02-28.
pub const DAYS: usize = 22;
/// The name of the sensor file in an error.
const SENSOR_FILE: &str = "sensor file";
/// The name of the file of positions in an error.
const POSITION_FILE: &str = "file of positions";

/// A part of the data: a range of consecutive days.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Part {
    /// 2004-02-28 to 2004-03-09.
    Fit,
    /// 2004-03-10 to 2004-03-14.
    Adequacy,
    /// 2004-03-15 to 2004-03-20.
    Decision,
}

impl Part {
    /// The three parts in the order of their days.
    pub const ALL: [Part; 3] = [Part::Fit, Part::Adequacy, Part::Decision];

    /// The days of the part, counted from 2004-02-28.
    pub fn days(self) -> Range<usize> {
        match self {
            Part::Fit => 0..11,
            Part::Adequacy => 11..16,
            Part::Decision => 16..DAYS,
        }
    }
}

/// The counts of the lines of a sensor file. Each line is in one count beside `read`: the first test that it fails, in the order of the fields below, or `kept`. A line with a date outside the 22 days passes over the test of an id that is no unsigned integer, and of a temperature or a voltage that is no number.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LineCounts {
    /// The lines of the file.
    pub read: usize,
    /// The lines without 8 fields.
    pub fields: usize,
    /// The lines with an id outside 1 to 54.
    pub id: usize,
    /// The lines with a temperature that is not from 0 to 45 °C.
    pub temperature: usize,
    /// The lines with a voltage that is not at least 2.3 V.
    pub voltage: usize,
    /// The lines whose date is outside the 22 days and is no date of the calendar in the form `YYYY-MM-DD`.
    pub unreadable_date: usize,
    /// The lines with another date outside the 22 days.
    pub outside: usize,
    /// The lines that give a cleaned reading.
    pub kept: usize,
}

/// The sensors and the bins that the presence of cleaned readings fixes. A position is a place in `ids`, from 0.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layout {
    /// The ids of the kept sensors in ascending order: those with a cleaned reading in at least 80 % of the live bins of each part. A bin is live when at least one of the sensors 1 to 54 has a cleaned reading there.
    pub ids: Vec<usize>,
    /// The positions of the target sensors: each third position, from the third one.
    pub targets: Vec<usize>,
    /// The other positions, in ascending order.
    pub readable: Vec<usize>,
    /// For each part of `Part::ALL`, the bins where each kept sensor has a cleaned reading, in ascending order. The bin of a time is 144 times its day, plus the count of the whole spans of 10 minutes since midnight.
    pub complete: [Vec<usize>; 3],
    /// The counts of the lines of the whole file.
    pub lines: LineCounts,
}

impl Layout {
    /// The complete bins of `part`.
    pub fn complete_bins(&self, part: Part) -> &[usize] {
        &self.complete[part as usize]
    }
}

/// The values of the kept sensors in one complete bin.
#[derive(Debug, Clone, PartialEq)]
pub struct Row {
    /// The day, counted from 2004-02-28.
    pub day: usize,
    /// The hour of the day, from 0 to 23.
    pub hour: usize,
    /// For each kept sensor, the mean of its cleaned temperatures in the bin, in °C.
    pub values: Vec<f64>,
}

/// The place that the data come from.
pub trait Source {
    /// The layout of the data, from the presence of cleaned readings.
    fn presence(&self) -> Result<Layout, SensorsError>;
    /// The complete rows of `part`, in the order of their bins.
    fn values(&self, part: Part, layout: &Layout) -> Result<Vec<Row>, SensorsError>;
}

/// The sensor file at `path`, opened once for each call.
#[derive(Debug, Clone)]
pub struct FileSource {
    pub path: PathBuf,
}

impl FileSource {
    fn open(&self) -> Result<BufReader<File>, SensorsError> {
        File::open(&self.path)
            .map(BufReader::new)
            .map_err(|source| SensorsError::Io {
                what: self.path.display().to_string(),
                source,
            })
    }
}

impl Source for FileSource {
    fn presence(&self) -> Result<Layout, SensorsError> {
        presence(self.open()?)
    }

    fn values(&self, part: Part, layout: &Layout) -> Result<Vec<Row>, SensorsError> {
        values(self.open()?, part, layout)
    }
}

/// A cleaned reading: its bin, the id of its sensor and its temperature.
struct Reading {
    bin: usize,
    id: usize,
    temperature: f64,
}

/// The layout of the sensor file `file`. A line has the 8 fields date, time, epoch, id, temperature, humidity, light and voltage. A line with another count of fields is dropped, and so is a line with a date outside the three parts, an id outside 1 to 54, a temperature outside 0 to 45 °C, or a voltage below 2.3 V.
pub fn presence(file: impl BufRead) -> Result<Layout, SensorsError> {
    let mut seen = vec![[false; SENSORS]; DAYS * BINS];
    let mut lines = LineCounts::default();
    for_each_line(file, |line, number| {
        lines.read += 1;
        let count = match sort(line, number)? {
            Sorted::Kept(reading) => {
                seen[reading.bin][reading.id - 1] = true;
                &mut lines.kept
            }
            Sorted::Fields => &mut lines.fields,
            Sorted::Id => &mut lines.id,
            Sorted::Temperature => &mut lines.temperature,
            Sorted::Voltage => &mut lines.voltage,
            Sorted::UnreadableDate => &mut lines.unreadable_date,
            Sorted::Outside => &mut lines.outside,
        };
        *count += 1;
        Ok(())
    })?;
    let mut sensors: Vec<usize> = (0..SENSORS).collect();
    for part in Part::ALL {
        let bins = &seen[bins(part)];
        let live = bins.iter().filter(|bin| bin.contains(&true)).count();
        sensors.retain(|&sensor| {
            live > 0 && bins.iter().filter(|bin| bin[sensor]).count() * 10 >= live * 8
        });
    }
    let complete = Part::ALL.map(|part| {
        bins(part)
            .filter(|&bin| !sensors.is_empty() && sensors.iter().all(|&s| seen[bin][s]))
            .collect()
    });
    let (targets, readable) = (0..sensors.len()).partition(|position| position % 3 == 2);
    Ok(Layout {
        ids: sensors.iter().map(|sensor| sensor + 1).collect(),
        targets,
        readable,
        complete,
        lines,
    })
}

/// The rows of the sensor file `file` at the complete bins of `part`, with the cleaning of `presence`. No number of a line with a date outside `part` is parsed.
pub fn values(file: impl BufRead, part: Part, layout: &Layout) -> Result<Vec<Row>, SensorsError> {
    let first = bins(part).start;
    let mut sums = vec![[(0.0f64, 0u32); SENSORS]; bins(part).len()];
    for_each_line(file, |line, number| {
        if let Some(fields) = Fields::new(line)
            && let Some(day) = day_index(fields.date).filter(|day| part.days().contains(day))
            && let Sorted::Kept(reading) = clean(&fields, day, number)?
        {
            let (sum, count) = &mut sums[reading.bin - first][reading.id - 1];
            *sum += reading.temperature;
            *count += 1;
        }
        Ok(())
    })?;
    layout
        .complete_bins(part)
        .iter()
        .map(|&bin| {
            let values = layout
                .ids
                .iter()
                .map(|&sensor| match sums[bin - first][sensor - 1] {
                    (_, 0) => Err(SensorsError::IncompleteBin { bin, sensor }),
                    (sum, count) => Ok(sum / f64::from(count)),
                })
                .collect::<Result<_, _>>()?;
            Ok(Row {
                day: bin / BINS,
                hour: bin % BINS / 6,
                values,
            })
        })
        .collect()
}

/// The positions in metres of the sensors `ids`, in their order, from a file with the 3 fields id, x and y in each line. A line with another count of fields is dropped.
pub fn positions(file: impl BufRead, ids: &[usize]) -> Result<Vec<(f64, f64)>, SensorsError> {
    let mut found = [None; SENSORS + 1];
    for (index, line) in file.lines().enumerate() {
        let (line, number) = (line.map_err(|e| io_error(POSITION_FILE, e))?, index + 1);
        let fields: Vec<&str> = line.split_whitespace().collect();
        let [id, x, y] = fields[..] else {
            continue;
        };
        let id = integer(POSITION_FILE, number, "id", id)?;
        let place = (
            float(POSITION_FILE, number, "x", x)?,
            float(POSITION_FILE, number, "y", y)?,
        );
        if let Some(entry) = found.get_mut(id) {
            *entry = Some(place);
        }
    }
    ids.iter()
        .map(|&sensor| {
            found
                .get(sensor)
                .copied()
                .flatten()
                .ok_or(SensorsError::NoPosition { sensor })
        })
        .collect()
}

/// The bins of `part`.
fn bins(part: Part) -> Range<usize> {
    part.days().start * BINS..part.days().end * BINS
}

/// Calls `f` with each line of `file` and its number, counted from 1, up to the first error.
fn for_each_line(
    file: impl BufRead,
    mut f: impl FnMut(&str, usize) -> Result<(), SensorsError>,
) -> Result<(), SensorsError> {
    for (index, line) in file.lines().enumerate() {
        f(&line.map_err(|e| io_error(SENSOR_FILE, e))?, index + 1)?;
    }
    Ok(())
}

/// The fields of a line of the sensor file that are read.
struct Fields<'a> {
    date: &'a str,
    time: &'a str,
    id: &'a str,
    temperature: &'a str,
    voltage: &'a str,
}

impl<'a> Fields<'a> {
    /// The fields of `line`, or `None` when it does not have 8 fields.
    fn new(line: &'a str) -> Option<Self> {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let [date, time, _, id, temperature, _, _, voltage] = fields[..] else {
            return None;
        };
        Some(Self {
            date,
            time,
            id,
            temperature,
            voltage,
        })
    }
}

/// The count of `LineCounts` that a line is in, with the reading of a kept line.
enum Sorted {
    Fields,
    Id,
    Temperature,
    Voltage,
    UnreadableDate,
    Outside,
    Kept(Reading),
}

/// The count of the line `line` with the number `number`, by the rule of `LineCounts`. A line with a date in the 22 days is an error when its id, temperature or voltage is no number, or when it passes each test and its time is no time of a day.
fn sort(line: &str, number: usize) -> Result<Sorted, SensorsError> {
    let Some(fields) = Fields::new(line) else {
        return Ok(Sorted::Fields);
    };
    if let Some(day) = day_index(fields.date).filter(|day| *day < DAYS) {
        return clean(&fields, day, number);
    }
    let failed = first_failed(
        fields.id.parse().ok(),
        fields.temperature.parse().ok(),
        fields.voltage.parse().ok(),
    );
    Ok(failed.unwrap_or(if is_calendar_date(fields.date) {
        Sorted::Outside
    } else {
        Sorted::UnreadableDate
    }))
}

/// The count of the line with the number `number`, the fields `fields` and the day `day` of the 22 days.
fn clean(fields: &Fields<'_>, day: usize, number: usize) -> Result<Sorted, SensorsError> {
    let id = integer(SENSOR_FILE, number, "id", fields.id)?;
    let temperature = float(SENSOR_FILE, number, "temperature", fields.temperature)?;
    let voltage = float(SENSOR_FILE, number, "voltage", fields.voltage)?;
    if let Some(failed) = first_failed(Some(id), Some(temperature), Some(voltage)) {
        return Ok(failed);
    }
    let bin = bin_of_day(fields.time).ok_or(SensorsError::Time { line: number })?;
    Ok(Sorted::Kept(Reading {
        bin: day * BINS + bin,
        id,
        temperature,
    }))
}

/// The first of the tests of the id, the temperature and the voltage that fails. A test without a number is passed over.
fn first_failed(
    id: Option<usize>,
    temperature: Option<f64>,
    voltage: Option<f64>,
) -> Option<Sorted> {
    if id.is_some_and(|id| !(1..=SENSORS).contains(&id)) {
        Some(Sorted::Id)
    } else if temperature.is_some_and(|temperature| !(0.0..=45.0).contains(&temperature)) {
        Some(Sorted::Temperature)
    } else if voltage.is_some_and(|voltage| !at_least(voltage)) {
        Some(Sorted::Voltage)
    } else {
        None
    }
}

/// Whether `voltage` is a number of at least 2.3.
fn at_least(voltage: f64) -> bool {
    voltage >= 2.3
}

/// Whether `date` is a date of the Gregorian calendar in the form `YYYY-MM-DD`.
fn is_calendar_date(date: &str) -> bool {
    let has_form = date.len() == 10
        && date.bytes().enumerate().all(|(place, byte)| match place {
            4 | 7 => byte == b'-',
            _ => byte.is_ascii_digit(),
        });
    if !has_form {
        return false;
    }
    let number = |places: Range<usize>| -> u32 {
        date[places]
            .parse()
            .expect("invariant: at most 4 ASCII digits are a u32")
    };
    let (year, month, day) = (number(0..4), number(5..7), number(8..10));
    let is_leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if is_leap => 29,
        2 => 28,
        _ => 0,
    };
    (1..=days).contains(&day)
}

/// The day of `date`, in the form `YYYY-MM-DD`, counted from 2004-02-28, for a date from 2004-02-28 to 2004-03-31.
fn day_index(date: &str) -> Option<usize> {
    let day: usize = date.get(8..)?.parse().ok()?;
    match (date.get(..8)?, day) {
        ("2004-02-", 28..=29) => Some(day - 28),
        ("2004-03-", 1..=31) => Some(day + 1),
        _ => None,
    }
}

/// The count of the whole spans of 10 minutes from midnight to `time`, in the form `hour:minute:second`. The second is not read.
fn bin_of_day(time: &str) -> Option<usize> {
    let mut fields = time.split(':');
    let hour: usize = fields.next()?.parse().ok()?;
    let minute: usize = fields.next()?.parse().ok()?;
    (hour < 24 && minute < 60).then_some(hour * 6 + minute / 10)
}

pub(crate) fn io_error(what: &str, source: std::io::Error) -> SensorsError {
    SensorsError::Io {
        what: what.to_owned(),
        source,
    }
}

/// The integer of the field `field` of the line `line` of `file`.
pub(crate) fn integer(
    file: &'static str,
    line: usize,
    field: &'static str,
    text: &str,
) -> Result<usize, SensorsError> {
    text.parse().map_err(|source| SensorsError::Integer {
        file,
        line,
        field,
        source,
    })
}

/// The number of the field `field` of the line `line` of `file`.
pub(crate) fn float(
    file: &'static str,
    line: usize,
    field: &'static str,
    text: &str,
) -> Result<f64, SensorsError> {
    text.parse().map_err(|source| SensorsError::Number {
        file,
        line,
        field,
        source,
    })
}
