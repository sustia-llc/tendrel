//! `normalize` on lists of `Exact` values, with `==` on the full result: three lists with a sum that is not 0, and three lists with the sum 0.

use tendrel_core::Exact;
use tendrel_rules::{RulesError, normalize};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn show(result: &Result<Vec<Exact>, RulesError>) -> String {
    match result {
        Ok(values) => {
            let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
            format!("Ok([{}])", parts.join(", "))
        }
        Err(error) => format!("Err({error:?})"),
    }
}

fn check(label: &str, values: &[Exact], expected: &Result<Vec<Exact>, RulesError>) {
    let observed = normalize(values);
    assert!(
        &observed == expected,
        "normalize of {label}: observed {}, expected {}",
        show(&observed),
        show(expected)
    );
}

#[test]
fn normalize_on_exact() {
    check(
        "[1, 2, 3]",
        &[q(1, 1), q(2, 1), q(3, 1)],
        &Ok(vec![q(1, 6), q(1, 3), q(1, 2)]),
    );
    check("[1/2]", &[q(1, 2)], &Ok(vec![q(1, 1)]));
    check(
        "[3, -1]",
        &[q(3, 1), q(-1, 1)],
        &Ok(vec![q(3, 2), q(-1, 2)]),
    );
    check("[0, 0]", &[q(0, 1), q(0, 1)], &Err(RulesError::ZeroSum));
    check("[]", &[], &Err(RulesError::ZeroSum));
    check("[1, -1]", &[q(1, 1), q(-1, 1)], &Err(RulesError::ZeroSum));
}
