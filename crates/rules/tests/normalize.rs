//! `normalize` on lists of values, with `==` on the full result. `normalize_on_exact` holds, on `Exact`, three lists with a sum that is not 0, and three lists with the sum 0. `normalize_at_an_entry_with_no_quotient` holds, on a carrier of this file where the value 7 has no quotient, a list with no 7, a list with a 7 and the sum 10, and a list with a 7 and the sum 0. `normalize_divides_only_after_the_sum_check` holds, on that carrier, the result and the count of the calls of `div_checked` on seven lists: 0 calls on the four lists `[7, -7]`, `[0, 0]`, `[1, -1]` and `[]`, which have the sum 0, 2 calls on `[1, 7, 2]`, and one call for each entry on `[1, 2, 3]` and on `[1, 2]`.

use std::cell::Cell;
use std::fmt;

use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_rules::{RulesError, normalize};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

thread_local! {
    /// The count of the calls of `div_checked` of `SevenHasNoQuotient` on this thread.
    static DIVISIONS: Cell<usize> = const { Cell::new(0) };
}

/// A carrier over `Exact` with `zero`, `one`, `add` and `mul` of `Exact`. `div_checked` is `None` when `other` is zero and when `self` is 7, and the quotient of `Exact` in other cases. Each call of `div_checked` adds 1 to `DIVISIONS`.
#[derive(Debug, Clone, PartialEq)]
struct SevenHasNoQuotient(Exact);

impl Semiring for SevenHasNoQuotient {
    fn zero() -> Self {
        Self(<Exact as Semiring>::zero())
    }

    fn one() -> Self {
        Self(<Exact as Semiring>::one())
    }

    fn add(&self, other: &Self) -> Self {
        Self(Semiring::add(&self.0, &other.0))
    }

    fn mul(&self, other: &Self) -> Self {
        Self(Semiring::mul(&self.0, &other.0))
    }
}

impl ProbCarrier for SevenHasNoQuotient {
    fn div_checked(&self, other: &Self) -> Option<Self> {
        DIVISIONS.set(DIVISIONS.get() + 1);
        if self.0 == q(7, 1) {
            return None;
        }
        ProbCarrier::div_checked(&self.0, &other.0).map(Self)
    }
}

impl fmt::Display for SevenHasNoQuotient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

fn sevens(values: &[Exact]) -> Vec<SevenHasNoQuotient> {
    values.iter().cloned().map(SevenHasNoQuotient).collect()
}

fn show<P: fmt::Display>(result: &Result<Vec<P>, RulesError>) -> String {
    match result {
        Ok(values) => {
            let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
            format!("Ok([{}])", parts.join(", "))
        }
        Err(error) => format!("Err({error:?})"),
    }
}

fn check<P: ProbCarrier + fmt::Display>(
    label: &str,
    values: &[P],
    expected: &Result<Vec<P>, RulesError>,
) {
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
    check::<Exact>("[]", &[], &Err(RulesError::ZeroSum));
    check("[1, -1]", &[q(1, 1), q(-1, 1)], &Err(RulesError::ZeroSum));
}

#[test]
fn normalize_at_an_entry_with_no_quotient() {
    check(
        "[1, 2], where 7 has no quotient",
        &sevens(&[q(1, 1), q(2, 1)]),
        &Ok(sevens(&[q(1, 3), q(2, 3)])),
    );
    check(
        "[1, 7, 2], where 7 has no quotient",
        &sevens(&[q(1, 1), q(7, 1), q(2, 1)]),
        &Err(RulesError::ZeroSum),
    );
    check(
        "[7, -7], where 7 has no quotient",
        &sevens(&[q(7, 1), q(-7, 1)]),
        &Err(RulesError::ZeroSum),
    );
}

#[test]
fn normalize_divides_only_after_the_sum_check() {
    let cases = [
        (
            "[1, 2, 3]",
            vec![q(1, 1), q(2, 1), q(3, 1)],
            Ok(vec![q(1, 6), q(1, 3), q(1, 2)]),
            3,
        ),
        (
            "[1, 2]",
            vec![q(1, 1), q(2, 1)],
            Ok(vec![q(1, 3), q(2, 3)]),
            2,
        ),
        (
            "[1, 7, 2]",
            vec![q(1, 1), q(7, 1), q(2, 1)],
            Err(RulesError::ZeroSum),
            2,
        ),
        (
            "[7, -7]",
            vec![q(7, 1), q(-7, 1)],
            Err(RulesError::ZeroSum),
            0,
        ),
        (
            "[0, 0]",
            vec![q(0, 1), q(0, 1)],
            Err(RulesError::ZeroSum),
            0,
        ),
        (
            "[1, -1]",
            vec![q(1, 1), q(-1, 1)],
            Err(RulesError::ZeroSum),
            0,
        ),
        ("[]", vec![], Err(RulesError::ZeroSum), 0),
    ];
    let mut failures: Vec<String> = Vec::new();
    for (label, values, expected, expected_calls) in &cases {
        let expected = expected.clone().map(|entries| sevens(&entries));
        DIVISIONS.set(0);
        let observed = normalize(&sevens(values));
        let calls = DIVISIONS.get();
        if observed != expected || calls != *expected_calls {
            failures.push(format!(
                "normalize of {label}, where 7 has no quotient: observed {} after {calls} call(s) of div_checked, expected {} after {expected_calls} call(s)",
                show(&observed),
                show(&expected)
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} mismatch(es):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
