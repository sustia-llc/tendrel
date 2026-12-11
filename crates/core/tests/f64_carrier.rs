//! `ProbCarrier::div_checked` on six pairs of `f64` values: a quotient that is exact, the divisors `0.0` and `-0.0`, the dividend `0.0`, the divisor NaN and the divisor infinity. A result that is not a NaN is compared by its bits.

use tendrel_core::ProbCarrier;

/// The text of a result: `None`, or the value with its bits.
fn show(result: Option<f64>) -> String {
    match result {
        None => "None".to_owned(),
        Some(value) => format!("Some({value:e}, bits {:#018x})", value.to_bits()),
    }
}

/// One text for the row `label` when the bits of `observed` are not those of `expected`, or when one of the two is `None` and the other is not.
fn same(label: &str, observed: Option<f64>, expected: Option<f64>) -> Option<String> {
    if observed.map(f64::to_bits) == expected.map(f64::to_bits) {
        None
    } else {
        Some(format!(
            "{label}: observed {}, expected {}",
            show(observed),
            show(expected)
        ))
    }
}

#[test]
fn div_checked_on_f64() {
    let by_nan = ProbCarrier::div_checked(&1.0_f64, &f64::NAN);
    let rows = [
        same(
            "1.0 / 4.0",
            ProbCarrier::div_checked(&1.0_f64, &4.0),
            Some(0.25),
        ),
        same("1.0 / 0.0", ProbCarrier::div_checked(&1.0_f64, &0.0), None),
        same(
            "1.0 / -0.0",
            ProbCarrier::div_checked(&1.0_f64, &-0.0),
            None,
        ),
        same(
            "0.0 / 2.0",
            ProbCarrier::div_checked(&0.0_f64, &2.0),
            Some(0.0),
        ),
        if by_nan.is_some_and(f64::is_nan) {
            None
        } else {
            Some(format!(
                "1.0 / NAN: observed {}, expected Some of a NaN",
                show(by_nan)
            ))
        },
        same(
            "1.0 / INFINITY",
            ProbCarrier::div_checked(&1.0_f64, &f64::INFINITY),
            Some(0.0),
        ),
    ];
    let mismatches: Vec<String> = rows.into_iter().flatten().collect();
    assert!(
        mismatches.is_empty(),
        "{} mismatch(es):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}
