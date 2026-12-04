//! `normalize` on lists of values, with `==` on the full result. `normalize_on_exact` holds, on `Exact`, three lists with a sum that is not 0, and three lists with the sum 0. `normalize_at_an_entry_with_no_quotient` holds, on a carrier of this file where the value 7 has no quotient, a list with no 7, a list with a 7 and the sum 10, and a list with a 7 and the sum 0.

use std::fmt;

use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_rules::{RulesError, normalize};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

/// A carrier over `Exact` with `zero`, `one`, `add` and `mul` of `Exact`. `div_checked` is `None` when `other` is zero and when `self` is 7, and the quotient of `Exact` in other cases.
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
