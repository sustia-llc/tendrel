//! R², the coverage, the error of a day and each bar, just inside and just outside its value.

use tendrel_sensors::{
    Accuracy, Prediction, Row, Verdict, accuracy, day_errors, passed_days, verdict,
};

/// A row of the day `day` whose targets are the positions 1 and 2.
fn row(day: usize, first: f64, second: f64) -> Row {
    Row {
        day,
        hour: 0,
        values: vec![100.0, first, second],
    }
}

/// The predictions with the means `means` and the variance `variance`.
fn table(means: [f64; 2], variance: f64) -> Vec<Prediction> {
    means
        .into_iter()
        .map(|mean| Prediction { mean, variance })
        .collect()
}

#[test]
fn accuracy_against_the_mean_of_each_target() {
    let rows = [row(0, 1.0, 10.0), row(0, 3.0, 10.0), row(1, 5.0, 16.0)];
    let rows: Vec<&Row> = rows.iter().collect();
    // The means of the targets are 3 and 12, and the sum of the squared distances is 8 + 24.
    let tables = [
        table([1.0, 11.0], 1.0),
        table([3.0, 8.0], 1.0),
        table([6.0, 16.0], 4.0),
    ];
    let tables: Vec<&[Prediction]> = tables.iter().map(|table| &table[..]).collect();
    // The squared errors are 0, 1, 0, 4, 1 and 0. The error 2 is above 1.6449.
    let observed = accuracy(&rows, &tables, &[1, 2]);
    let expected = Accuracy {
        r2: 1.0 - 6.0 / 32.0,
        coverage: 5.0 / 6.0,
    };
    assert_eq!(observed, expected);
}

#[test]
fn the_interval_has_the_half_width_1_6449() {
    for (error, expected) in [
        (1.6449, 1.0),
        (-1.6449, 1.0),
        (1.644_900_1, 0.0),
        (-1.644_900_1, 0.0),
    ] {
        let rows = [row(0, 2.0 * error, 2.0 * error)];
        let predictions = table([0.0, 0.0], 4.0);
        let observed = accuracy(&[&rows[0]], &[&predictions], &[1, 2]).coverage;
        assert_eq!(
            observed, expected,
            "the coverage at {error} standard deviations"
        );
    }
}

#[test]
fn the_adequacy_bar() {
    for (r2, coverage, expected) in [
        (0.8, 0.85, true),
        (0.8, 0.95, true),
        (1.0, 0.9, true),
        (0.799_999_999, 0.9, false),
        (0.9, 0.849_999_999, false),
        (0.9, 0.950_000_001, false),
        (f64::NAN, 0.9, false),
        (0.9, f64::NAN, false),
    ] {
        let observed = Accuracy { r2, coverage }.is_adequate();
        assert_eq!(observed, expected, "R2 {r2} and coverage {coverage}");
    }
}

#[test]
fn the_error_of_a_day_is_the_mean_over_its_rows_and_targets() {
    let rows = [row(16, 1.0, 2.0), row(18, 1.0, 1.0), row(16, 3.0, 4.0)];
    let rows: Vec<&Row> = rows.iter().collect();
    let tables = [
        table([0.0, 0.0], 1.0),
        table([1.0, 3.0], 1.0),
        table([3.0, 1.0], 1.0),
    ];
    let tables: Vec<&[Prediction]> = tables.iter().map(|table| &table[..]).collect();
    let observed = day_errors(16..19, &rows, &tables, &[1, 2]);
    assert_eq!(observed, [Some(14.0 / 4.0), None, Some(2.0)]);
}

#[test]
fn a_day_passes_at_0_98_times_each_null() {
    let null = [Some(1.0); 6];
    for (arm, expected) in [(0.98, 6), (0.980_000_001, 0)] {
        let observed = passed_days(&[Some(arm); 6], &[&null]);
        assert_eq!(observed, expected, "days with the error {arm} against 1");
    }
    let arm = [Some(0.5); 6];
    let two = [Some(1.0), Some(0.5), Some(1.0), Some(1.0), Some(1.0), None];
    assert_eq!(passed_days(&arm, &[&null, &two]), 4, "against both nulls");
    assert_eq!(passed_days(&arm, &[&two, &null]), 4, "in the other order");
    let gap = [Some(0.5), None, Some(0.5), Some(0.5), Some(0.5), Some(0.5)];
    assert_eq!(passed_days(&gap, &[&null]), 5, "a day with no row");
}

#[test]
fn a_hypothesis_passes_from_5_days() {
    for (days, expected) in [
        (6, Verdict::Pass),
        (5, Verdict::Pass),
        (4, Verdict::Miss),
        (0, Verdict::Miss),
    ] {
        assert_eq!(verdict(days), expected, "{days} days");
    }
}
