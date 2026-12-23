//! Each pin: the value that passes, and a value that fails with an error that names the pin.

use anyhow::{Context, ensure};
use tendrel_sensors::{
    Controls, Counts, Design, Layout, LineCounts, Prediction, SensorsError, check_reference,
    check_same_set, controls,
};

/// The name, the observed value and the expected value of the pin error `result`.
fn pin(result: Result<(), SensorsError>) -> anyhow::Result<[String; 3]> {
    match result {
        Err(SensorsError::Pin {
            pin,
            observed,
            expected,
        }) => Ok([pin, observed, expected]),
        other => anyhow::bail!("no pin error: observed {other:?}"),
    }
}

#[test]
fn the_controls_have_their_known_values() -> anyhow::Result<()> {
    let observed = controls()?;
    for (name, observed, expected, tolerance) in [
        (
            "conditional variance",
            observed.conditional_variance,
            1.5,
            1e-12,
        ),
        ("mean shift", observed.mean_shift, 0.5, 1e-12),
        ("log ratio", observed.log_ratio, 0.5, 1e-12),
        ("bound inside", observed.bound_inside, 2.0, 1e-8),
        ("bound at a corner", observed.bound_corner, 3.0, 1e-8),
    ] {
        assert!(
            (observed - expected).abs() <= tolerance,
            "{name}: observed {observed}, expected {expected}"
        );
    }
    observed.check()?;
    Ok(())
}

#[test]
fn a_control_outside_its_tolerance_fails() -> anyhow::Result<()> {
    let exact = Controls {
        conditional_variance: 1.5,
        mean_shift: 0.5,
        log_ratio: 0.5,
        bound_inside: 2.0,
        bound_corner: 3.0,
    };
    exact.check()?;
    type Shift = fn(&mut Controls, f64);
    let shifts: [(&str, f64, Shift); 5] = [
        ("conditional variance", 1e-12, |c, d| {
            c.conditional_variance += d
        }),
        ("shift of the conditional mean", 1e-12, |c, d| {
            c.mean_shift += d
        }),
        ("logarithm of the weight ratio", 1e-12, |c, d| {
            c.log_ratio += d
        }),
        ("greatest variance inside", 1e-8, |c, d| c.bound_inside += d),
        ("greatest variance at a corner", 1e-8, |c, d| {
            c.bound_corner += d
        }),
    ];
    for (name, tolerance, shift) in shifts {
        for sign in [1.0, -1.0] {
            let mut inside = exact;
            shift(&mut inside, sign * 0.9 * tolerance);
            inside.check().with_context(|| name)?;
            for distance in [1.1 * tolerance, f64::NAN] {
                let mut outside = exact;
                shift(&mut outside, sign * distance);
                assert_eq!(pin(outside.check())?[0], name, "the pin that fails");
            }
        }
    }
    Ok(())
}

#[test]
fn each_count_is_a_pin() -> anyhow::Result<()> {
    let expected = Counts {
        sensors: 37,
        targets: 12,
        fit: 1273,
        adequacy: 400,
        decision: 395,
    };
    assert_eq!(
        Design::INTEL_LAB.counts,
        expected,
        "the counts of the design"
    );
    let layout = Layout {
        ids: vec![0; 37],
        targets: vec![0; 12],
        readable: vec![0; 25],
        complete: [vec![0; 1273], vec![0; 400], vec![0; 395]],
        lines: LineCounts::default(),
    };
    Design::INTEL_LAB.check_counts(&layout)?;
    type Tables = fn(&mut Layout) -> &mut Vec<usize>;
    let tables: [(&str, usize, Tables); 5] = [
        ("count of the sensors", 37, |l| &mut l.ids),
        ("count of the targets", 12, |l| &mut l.targets),
        ("count of the fit rows", 1273, |l| &mut l.complete[0]),
        ("count of the adequacy rows", 400, |l| &mut l.complete[1]),
        ("count of the decision rows", 395, |l| &mut l.complete[2]),
    ];
    for (name, count, table) in tables {
        for size in [count - 1, count + 1] {
            let mut other = layout.clone();
            table(&mut other).resize(size, 0);
            let observed = pin(Design::INTEL_LAB.check_counts(&other))?;
            let expected = [name.to_owned(), size.to_string(), count.to_string()];
            assert_eq!(
                observed, expected,
                "the pin, the observed and the expected count"
            );
        }
    }
    Ok(())
}

#[test]
fn the_sets_are_compared_without_their_order() -> anyhow::Result<()> {
    check_same_set("sets", &[3, 1, 2], &[1, 2, 3])?;
    for (a, b) in [(vec![1, 2, 4], vec![1, 2, 3]), (vec![1, 2], vec![1, 2, 3])] {
        let observed = pin(check_same_set("sets", &a, &b))?;
        assert_eq!(
            observed,
            ["sets".to_owned(), format!("{a:?}"), format!("{b:?}")]
        );
    }
    Ok(())
}

/// The table of 3 rows and the targets 2 and 5. The mean is negative at one target.
fn computed() -> Vec<Vec<Prediction>> {
    let entry = |mean, variance| Prediction { mean, variance };
    vec![
        vec![entry(20.0, 0.5), entry(-21.0, 0.25)],
        vec![entry(22.0, 0.5), entry(23.0, 0.25)],
        vec![entry(24.0, 0.5), entry(25.0, 0.25)],
    ]
}

/// The lines of the check file with the values of `computed`.
fn lines() -> Vec<String> {
    let mut lines = Vec::new();
    for (row, table) in computed().iter().enumerate() {
        for (target, prediction) in [2, 5].into_iter().zip(table) {
            lines.push(format!(
                "{row} {target} {} {}",
                prediction.mean, prediction.variance
            ));
        }
    }
    lines
}

/// `check_reference` of the file with the lines `lines`.
fn check(lines: &[String]) -> Result<(), SensorsError> {
    let text: String = lines.iter().map(|line| format!("{line}\n")).collect();
    check_reference(text.as_bytes(), &computed(), &[2, 5])
}

#[test]
fn the_check_file_agrees_within_a_relative_1e_9() -> anyhow::Result<()> {
    check(&lines())?;
    let mut reversed = lines();
    reversed.reverse();
    check(&reversed).context("the lines in another order")?;
    for row in 0..3 {
        for (place, target) in [2, 5].into_iter().enumerate() {
            let computed = computed()[row][place];
            for (field, base) in [("mean", computed.mean), ("variance", computed.variance)] {
                for (shift, passes) in [
                    (0.99e-9, true),
                    (-0.99e-9, true),
                    (1.01e-9, false),
                    (-1.01e-9, false),
                    (f64::NAN, false),
                ] {
                    let value = base * (1.0 + shift);
                    let mut changed = lines();
                    changed[2 * row + place] = if field == "mean" {
                        format!("{row} {target} {value} {}", computed.variance)
                    } else {
                        format!("{row} {target} {} {value}", computed.mean)
                    };
                    let result = check(&changed);
                    if passes {
                        result.with_context(|| format!("{field} at {shift}"))?;
                    } else {
                        let [name, observed, expected] = pin(result)?;
                        let part = format!("{field} of the row {row}, target {target}");
                        ensure!(name.contains(&part), "observed {name}, expected {part}");
                        assert_eq!([observed, expected], [value.to_string(), base.to_string()]);
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_missing_a_doubled_and_an_extra_line_are_errors() {
    let missing = check(&lines()[..5]);
    assert!(
        matches!(
            missing,
            Err(SensorsError::CheckMissing { row: 2, target: 5 })
        ),
        "observed {missing:?}"
    );
    let mut doubled = lines();
    doubled.push(doubled[1].clone());
    let doubled = check(&doubled);
    assert!(
        matches!(
            doubled,
            Err(SensorsError::CheckDoubled {
                line: 7,
                row: 0,
                target: 5
            })
        ),
        "observed {doubled:?}"
    );
    for (extra, row, target) in [("3 2 24 0.5", 3, 2), ("0 3 24 0.5", 0, 3)] {
        let mut more = lines();
        more.push(extra.to_owned());
        let observed = check(&more);
        assert!(
            matches!(observed, Err(SensorsError::CheckExtra { line: 7, row: r, target: t }) if (r, t) == (row, target)),
            "{extra}: observed {observed:?}"
        );
    }
    for (text, expected) in [
        ("", "observed 0 fields"),
        ("0 2 20", "observed 3 fields"),
        ("0 2 20 0.5 1", "observed 5 fields"),
        ("x 2 20 0.5", "row is no integer"),
        ("0 x 20 0.5", "target is no integer"),
        ("0 2 x 0.5", "mean is no number"),
        ("0 2 20 x", "variance is no number"),
    ] {
        let mut changed = lines();
        changed[0] = text.to_owned();
        let observed = check(&changed).map_err(|error| error.to_string());
        assert!(
            observed.as_ref().is_err_and(|e| e.contains(expected)),
            "{text:?}: observed {observed:?}, expected an error with {expected}"
        );
    }
}
