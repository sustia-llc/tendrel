//! The cleaning, the bins, the parts, the presence rule and the complete rows, on small texts.

use anyhow::Context;

use crate::common::{date, line};
use tendrel_sensors::{LineCounts, Part, Row, SensorsError, positions, presence, values};

/// One reading of the sensor 1 on each day of `days` at midnight.
fn anchor(days: impl IntoIterator<Item = usize>) -> String {
    days.into_iter()
        .map(|day| line(day, "00:00:00", 1, 20.0, 2.5))
        .collect()
}

#[test]
fn a_reading_is_kept_at_each_end_of_the_ranges() -> anyhow::Result<()> {
    let with = |text: &str| -> anyhow::Result<Vec<usize>> {
        let mut data = anchor(0..22);
        for day in 0..22 {
            data += &text.replace("DATE", &date(day));
        }
        Ok(presence(data.as_bytes())?.ids)
    };
    for (text, expected) in [
        ("DATE 00:09:59.9 1 2 0 40 100 2.3\n", vec![1, 2]),
        ("DATE 00:09:59.9 1 2 45 40 100 2.3\n", vec![1, 2]),
        ("DATE 00:09:59.9 1 54 20 40 100 2.3\n", vec![1, 54]),
        ("DATE 00:09:59.9 1 2 -0.0001 40 100 2.3\n", vec![1]),
        ("DATE 00:09:59.9 1 2 45.0001 40 100 2.3\n", vec![1]),
        ("DATE 00:09:59.9 1 2 NaN 40 100 2.3\n", vec![1]),
        ("DATE 00:09:59.9 1 2 20 40 100 2.2999\n", vec![1]),
        ("DATE 00:09:59.9 1 2 20 40 100 NaN\n", vec![1]),
        ("DATE 00:09:59.9 1 0 20 40 100 2.5\n", vec![1]),
        ("DATE 00:09:59.9 1 55 20 40 100 2.5\n", vec![1]),
        ("DATE 00:09:59.9 1 2 20 40 2.5\n", vec![1]),
        ("DATE 00:09:59.9 1 2 20 40 100 2.5 7\n", vec![1]),
    ] {
        let observed = with(text)?;
        assert_eq!(observed, expected, "the kept sensors with the line {text}");
    }
    Ok(())
}

#[test]
fn a_line_that_cannot_be_read_is_an_error() {
    for (text, expected) in [
        ("2004-02-28 00:00:00 1 x 20 40 100 2.5", "id is no integer"),
        (
            "2004-02-28 00:00:00 1 2 x 40 100 2.5",
            "temperature is no number",
        ),
        (
            "2004-02-28 00:00:00 1 2 20 40 100 x",
            "voltage is no number",
        ),
        ("2004-02-28 24:00:00 1 2 20 40 100 2.5", "no time of a day"),
        ("2004-02-28 00:60:00 1 2 20 40 100 2.5", "no time of a day"),
    ] {
        let observed = presence(text.as_bytes()).map_err(|error| error.to_string());
        assert!(
            observed.as_ref().is_err_and(|e| e.contains(expected)),
            "{text}: observed {observed:?}, expected an error with {expected}"
        );
    }
}

/// The counts of the file `text`, and the sum of all counts beside `read`.
fn counts(text: &str) -> anyhow::Result<(LineCounts, usize)> {
    let lines = presence(text.as_bytes())?.lines;
    let sum = lines.fields
        + lines.id
        + lines.temperature
        + lines.voltage
        + lines.unreadable_date
        + lines.outside
        + lines.kept;
    Ok((lines, sum))
}

#[test]
fn a_file_with_one_line_of_each_kind_gives_each_count() -> anyhow::Result<()> {
    let text = "2004-02-28 00:00:00 1 1 20 40 100\n\
        2004-02-28 00:00:00 1 55 20 40 100 2.5\n\
        2004-02-28 00:00:00 1 1 46 40 100 2.5\n\
        2004-02-28 00:00:00 1 1 20 40 100 2.2\n\
        2004-02-30 00:00:00 1 1 20 40 100 2.5\n\
        2004-04-05 00:00:00 1 1 20 40 100 2.5\n\
        2004-02-28 00:00:00 1 1 20 40 100 2.5\n";
    let expected = LineCounts {
        read: 7,
        fields: 1,
        id: 1,
        temperature: 1,
        voltage: 1,
        unreadable_date: 1,
        outside: 1,
        kept: 1,
    };
    assert_eq!(counts(text)?, (expected, 7), "the counts and their sum");
    Ok(())
}

#[test]
fn a_line_is_in_the_count_of_the_first_test_that_it_fails() -> anyhow::Result<()> {
    type Count = fn(&LineCounts) -> usize;
    let cases: [(&str, &str, Count); 20] = [
        ("2004-02-28 00:00:00 1 55 46 40 100 2.2", "id", |c| c.id),
        (
            "2004-02-28 00:00:00 1 1 46 40 100 2.2",
            "temperature",
            |c| c.temperature,
        ),
        ("2004-04-05 00:00:00 1 55 46 40 100 2.2", "id", |c| c.id),
        (
            "2004-04-05 00:00:00 1 1 46 40 100 2.2",
            "temperature",
            |c| c.temperature,
        ),
        ("2004-04-05 00:00:00 1 1 20 40 100 2.2", "voltage", |c| {
            c.voltage
        }),
        ("x 00:00:00 1 55 20 40 100 2.5", "id", |c| c.id),
        ("x 00:00:00 1 1 20 40 100 2.2", "voltage", |c| c.voltage),
        ("x 00:00:00 1 1 20 40 100 2.5", "unreadable date", |c| {
            c.unreadable_date
        }),
        (
            "2004-04-05 00:00:00 1 x 46 40 100 2.2",
            "temperature",
            |c| c.temperature,
        ),
        ("2004-04-05 00:00:00 1 x x 40 100 2.2", "voltage", |c| {
            c.voltage
        }),
        ("2004-04-05 00:00:00 1 x x 40 100 x", "outside", |c| {
            c.outside
        }),
        ("x 00:00:00 1 x x 40 100 x", "unreadable date", |c| {
            c.unreadable_date
        }),
        ("2004-04-05 99:00:00 1 1 20 40 100 2.5", "outside", |c| {
            c.outside
        }),
        ("2004-03-21 00:00:00 1 1 20 40 100 2.5", "outside", |c| {
            c.outside
        }),
        ("2004-02-27 00:00:00 1 1 20 40 100 2.5", "outside", |c| {
            c.outside
        }),
        ("2000-02-29 00:00:00 1 1 20 40 100 2.5", "outside", |c| {
            c.outside
        }),
        (
            "1900-02-29 00:00:00 1 1 20 40 100 2.5",
            "unreadable date",
            |c| c.unreadable_date,
        ),
        (
            "2004-04-31 00:00:00 1 1 20 40 100 2.5",
            "unreadable date",
            |c| c.unreadable_date,
        ),
        (
            "2004-13-01 00:00:00 1 1 20 40 100 2.5",
            "unreadable date",
            |c| c.unreadable_date,
        ),
        (
            "2004/04/05 00:00:00 1 1 20 40 100 2.5",
            "unreadable date",
            |c| c.unreadable_date,
        ),
    ];
    for (line, name, count) in cases {
        let (lines, sum) = counts(line)?;
        assert_eq!(
            (count(&lines), lines.read, sum),
            (1, 1, 1),
            "the count {name}, the lines read and the sum for {line}: observed {lines:?}"
        );
    }
    Ok(())
}

#[test]
fn the_parts_are_the_three_ranges_of_days() -> anyhow::Result<()> {
    let data = anchor(0..22)
        + "2004-02-27 00:00:00 1 1 20 40 100 2.5\n"
        + "2004-03-21 00:00:00 1 1 20 40 100 2.5\n"
        + "2003-03-01 00:00:00 1 1 20 40 100 2.5\n";
    let layout = presence(data.as_bytes())?;
    for (part, first, last, count) in [
        (Part::Fit, "2004-02-28", "2004-03-09", 11),
        (Part::Adequacy, "2004-03-10", "2004-03-14", 5),
        (Part::Decision, "2004-03-15", "2004-03-20", 6),
    ] {
        let days: Vec<String> = values(data.as_bytes(), part, &layout)?
            .iter()
            .map(|row| date(row.day))
            .collect();
        let observed = (
            days.first().map(String::as_str),
            days.last().map(String::as_str),
            days.len(),
        );
        assert_eq!(
            observed,
            (Some(first), Some(last), count),
            "the first day, the last day and the count of the rows of {part:?}"
        );
    }
    Ok(())
}

#[test]
fn a_sensor_is_kept_from_80_percent_of_the_live_bins_of_each_part() -> anyhow::Result<()> {
    let ten_bins = |day: usize, id: usize, count: usize| -> String {
        (0..count)
            .map(|bin| {
                line(
                    day,
                    &format!("{:02}:{}0:00", bin / 6, bin % 6),
                    id,
                    20.0,
                    2.5,
                )
            })
            .collect()
    };
    for (counts, expected) in [
        ([8, 8, 8], vec![1, 2]),
        ([7, 10, 10], vec![1]),
        ([10, 7, 10], vec![1]),
        ([10, 10, 7], vec![1]),
    ] {
        let mut data = String::new();
        for (day, count) in [0, 11, 16].into_iter().zip(counts) {
            data += &ten_bins(day, 1, 10);
            data += &ten_bins(day, 2, count);
        }
        let layout = presence(data.as_bytes())?;
        assert_eq!(
            layout.ids, expected,
            "the kept sensors with the sensor 2 in {counts:?} of 10 live bins"
        );
        let complete = if expected.len() == 2 { 8 } else { 10 };
        assert_eq!(
            layout.complete_bins(Part::Fit).len(),
            complete,
            "the complete bins of the fit part at {counts:?}"
        );
    }
    let layout = presence(ten_bins(0, 1, 10).as_bytes())?;
    assert_eq!(
        layout.ids,
        Vec::<usize>::new(),
        "with a part without a live bin"
    );
    Ok(())
}

#[test]
fn each_third_sensor_is_a_target() -> anyhow::Result<()> {
    let mut data = String::new();
    for day in [0, 11, 16] {
        for id in [2, 3, 5, 7, 11, 13, 17] {
            data += &line(day, "10:00:00", id, 20.0, 2.5);
        }
    }
    let layout = presence(data.as_bytes())?;
    assert_eq!(layout.ids, [2, 3, 5, 7, 11, 13, 17], "ids");
    assert_eq!(layout.targets, [2, 5], "targets");
    assert_eq!(layout.readable, [0, 1, 3, 4, 6], "readable");
    Ok(())
}

#[test]
fn a_row_holds_the_mean_of_the_readings_of_each_bin() -> anyhow::Result<()> {
    let mut data = anchor([11, 16]) + &line(11, "00:00:00", 2, 1.0, 2.5);
    data += &line(16, "00:00:00", 2, 1.0, 2.5);
    for (time, id, temperature) in [
        ("13:20:00", 1, 10.0),
        ("13:29:59.9", 1, 13.0),
        ("13:25:00", 1, 99.0),
        ("13:21:00", 2, 5.5),
        ("23:59:00", 2, 7.0),
        ("23:50:00", 1, 8.0),
    ] {
        data += &line(1, time, id, temperature, 2.5);
    }
    let layout = presence(data.as_bytes())?;
    let expected = [
        Row {
            day: 1,
            hour: 13,
            values: vec![11.5, 5.5],
        },
        Row {
            day: 1,
            hour: 23,
            values: vec![8.0, 7.0],
        },
    ];
    assert_eq!(values(data.as_bytes(), Part::Fit, &layout)?, expected);
    assert_eq!(layout.complete_bins(Part::Fit), [144 + 80, 144 + 143]);

    let shorter = data.replace("23:59:00", "23:49:00");
    let observed = values(shorter.as_bytes(), Part::Fit, &layout);
    assert!(
        matches!(
            observed,
            Err(SensorsError::IncompleteBin {
                bin: 287,
                sensor: 2
            })
        ),
        "a bin without a value of the sensor 2: observed {observed:?}"
    );
    Ok(())
}

#[test]
fn the_values_of_one_part_parse_no_number_of_another_part() -> anyhow::Result<()> {
    let data = anchor(0..22);
    let layout = presence(data.as_bytes())?;
    let broken = data.replace("2004-03-15 00:00:00 1 1 20 ", "2004-03-15 00:00:00 1 1 x ");
    anyhow::ensure!(broken != data, "the text has no line of 2004-03-15");
    for part in [Part::Fit, Part::Adequacy] {
        let observed = values(broken.as_bytes(), part, &layout)?;
        assert_eq!(observed.len(), part.days().len(), "the rows of {part:?}");
    }
    let observed = values(broken.as_bytes(), Part::Decision, &layout);
    assert!(
        matches!(observed, Err(SensorsError::Number { line: 17, .. })),
        "the decision part: observed {observed:?}"
    );
    Ok(())
}

#[test]
fn positions_are_those_of_the_ids() -> anyhow::Result<()> {
    let file = "3 1.5 2\n1 0 7\n\n60 1 1\n";
    assert_eq!(
        positions(file.as_bytes(), &[1, 3])?,
        [(0.0, 7.0), (1.5, 2.0)]
    );
    let missing = positions(file.as_bytes(), &[1, 2])
        .err()
        .context("no error")?;
    assert!(
        matches!(missing, SensorsError::NoPosition { sensor: 2 }),
        "observed {missing:?}"
    );
    Ok(())
}
