//! `normalize` on eight lists of `f64` values: two finite values, the empty list, two lists with the sum `0.0`, a list with a NaN, a list with an infinity, two subnormal values, and two values whose sum is infinite. An entry that is not a NaN is compared by its bits.

use tendrel_rules::{RulesError, normalize};

/// What a row expects of one entry of an `Ok` result.
#[derive(Debug, Clone, Copy)]
enum Entry {
    /// The entry has the bits of this value.
    Bits(f64),
    /// The entry is a NaN.
    Nan,
}

/// The text of a result: each value of an `Ok` with its bits, or the error.
fn show(result: &Result<Vec<f64>, RulesError>) -> String {
    match result {
        Ok(values) => {
            let parts: Vec<String> = values
                .iter()
                .map(|value| format!("{value:e} (bits {:#018x})", value.to_bits()))
                .collect();
            format!("Ok([{}])", parts.join(", "))
        }
        Err(error) => format!("Err({error:?})"),
    }
}

/// Whether `observed` is `Ok` with one entry for each entry of `expected`, where each entry is what its row expects.
fn holds(observed: &Result<Vec<f64>, RulesError>, expected: &[Entry]) -> bool {
    match observed {
        Ok(values) => {
            values.len() == expected.len()
                && values
                    .iter()
                    .zip(expected)
                    .all(|(value, entry)| match entry {
                        Entry::Bits(bits) => value.to_bits() == bits.to_bits(),
                        Entry::Nan => value.is_nan(),
                    })
        }
        Err(_) => false,
    }
}

/// One text for the row `label` when `normalize` of `values` is not `Ok` with the entries `expected`.
fn ok_row(label: &str, values: &[f64], expected: &[Entry]) -> Option<String> {
    let observed = normalize(values);
    if holds(&observed, expected) {
        None
    } else {
        Some(format!(
            "normalize of {label}: observed {}, expected Ok({expected:?})",
            show(&observed)
        ))
    }
}

/// One text for the row `label` when `normalize` of `values` is not `Err(ZeroSum)`.
fn zero_sum_row(label: &str, values: &[f64]) -> Option<String> {
    let observed = normalize(values);
    if observed == Err(RulesError::ZeroSum) {
        None
    } else {
        Some(format!(
            "normalize of {label}: observed {}, expected Err(ZeroSum)",
            show(&observed)
        ))
    }
}

#[test]
fn normalize_on_f64() -> anyhow::Result<()> {
    let rows = [
        ok_row(
            "N1 [1.0, 3.0]",
            &[1.0, 3.0],
            &[Entry::Bits(0.25), Entry::Bits(0.75)],
        ),
        zero_sum_row("N2 []", &[]),
        zero_sum_row("N3 [1.0, -1.0]", &[1.0, -1.0]),
        zero_sum_row("N4 [-0.0]", &[-0.0]),
        ok_row("N5 [NAN, 1.0]", &[f64::NAN, 1.0], &[Entry::Nan, Entry::Nan]),
        ok_row(
            "N6 [INFINITY, 1.0]",
            &[f64::INFINITY, 1.0],
            &[Entry::Nan, Entry::Bits(0.0)],
        ),
        ok_row(
            "N7 [1e-320, 1e-320]",
            &[1e-320, 1e-320],
            &[Entry::Bits(0.5), Entry::Bits(0.5)],
        ),
        ok_row(
            "N8 [f64::MAX, f64::MAX]",
            &[f64::MAX, f64::MAX],
            &[Entry::Bits(0.0), Entry::Bits(0.0)],
        ),
    ];
    let mismatches: Vec<String> = rows.into_iter().flatten().collect();
    anyhow::ensure!(
        mismatches.is_empty(),
        "{} mismatch(es):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
    Ok(())
}
