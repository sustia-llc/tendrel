//! `ProbCarrier::div_checked` on `Exact` values, some of them not reduced or with a negative denominator, the rows of two states on `X ⊗ Y` over their sums beside the columns of peluang's `conditional`, and peluang's `as_equal` on two kernels from `X` to `Y` that differ in column 1. `Y` is `FinObj::new(3)`. `X` is `FinObj::new(3)` in `zero_mass_row`, and `FinObj::new(2)` in each other test. The weight of a state for `(i, j)` is at index `i * 3 + j`.

use peluang::almost_sure::as_equal;
use peluang::conditional::conditional;
use peluang::error::Error;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use tendrel_core::{Exact, ProbCarrier, Semiring};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn check<T: PartialEq + core::fmt::Debug>(label: &str, observed: &T, expected: &T) {
    assert!(
        observed == expected,
        "{label}: observed {observed:?}, expected {expected:?}"
    );
}

fn sum_over<P: ProbCarrier>(a: &P, b: &P, c: &P) -> Option<P> {
    a.add(b).div_checked(c)
}

fn row_over_its_sum(weights: &[Exact], i: usize) -> Vec<Option<Exact>> {
    let row = &weights[i * 3..(i + 1) * 3];
    let mass = row
        .iter()
        .fold(Exact::zero(), |acc, weight| acc.add(weight));
    row.iter().map(|weight| weight.div_checked(&mass)).collect()
}

#[test]
fn div_checked_on_exact() {
    check("(1/2) / 0", &q(1, 2).div_checked(&q(0, 1)), &None);
    check(
        "(1/2) / (1/4)",
        &q(1, 2).div_checked(&q(1, 4)),
        &Some(q(2, 1)),
    );
    check("0 / (1/3)", &q(0, 1).div_checked(&q(1, 3)), &Some(q(0, 1)));
    check(
        "(-1/2) / (1/4)",
        &q(-1, 2).div_checked(&q(1, 4)),
        &Some(q(-2, 1)),
    );
    check(
        "(1/2) / (-1/4)",
        &q(1, 2).div_checked(&q(-1, 4)),
        &Some(q(-2, 1)),
    );
    check(
        "(1/3) / (1/2)",
        &q(1, 3).div_checked(&q(1, 2)),
        &Some(q(2, 3)),
    );
}

/// The value of `Ratio::new_raw`, which holds `numer` and `denom` as given.
fn raw(numer: i64, denom: i64) -> Exact {
    Exact::new_raw(numer.into(), denom.into())
}

#[test]
fn div_checked_on_exact_values_that_are_not_reduced() {
    check(
        "(-4/-2) / (1/3)",
        &raw(-4, -2).div_checked(&raw(1, 3)),
        &Some(q(6, 1)),
    );
    check(
        "(1/3) / (-4/-2)",
        &raw(1, 3).div_checked(&raw(-4, -2)),
        &Some(q(1, 6)),
    );
    check(
        "(0/-3) / (-4/-2)",
        &raw(0, -3).div_checked(&raw(-4, -2)),
        &Some(q(0, 1)),
    );
    check(
        "(-4/-2) / (0/-3)",
        &raw(-4, -2).div_checked(&raw(0, -3)),
        &None,
    );
}

#[test]
fn generic_over_the_carrier() {
    check(
        "(1/2 + 1/3) / (1/4)",
        &sum_over(&q(1, 2), &q(1, 3), &q(1, 4)),
        &Some(q(10, 3)),
    );
}

#[test]
fn normalized_row_is_the_conditional_column() -> Result<(), Error> {
    let (x, y) = (FinObj::new(2), FinObj::new(3));
    let weights = vec![q(1, 12), q(2, 12), q(3, 12), q(6, 12), q(0, 1), q(0, 1)];
    let state = Kernel::state(x.tensor(&y)?, weights.clone())?;
    let cond = conditional(&state, &x, &y)?;

    check(
        "row 0 over its sum",
        &row_over_its_sum(&weights, 0),
        &vec![Some(q(1, 6)), Some(q(1, 3)), Some(q(1, 2))],
    );
    check(
        "column 0 of the conditional",
        &cond.column(0),
        &Some([q(1, 6), q(1, 3), q(1, 2)].as_slice()),
    );
    check(
        "row 1 over its sum",
        &row_over_its_sum(&weights, 1),
        &vec![Some(q(1, 1)), Some(q(0, 1)), Some(q(0, 1))],
    );
    check(
        "column 1 of the conditional",
        &cond.column(1),
        &Some([q(1, 1), q(0, 1), q(0, 1)].as_slice()),
    );
    Ok(())
}

#[test]
fn zero_mass_row() -> Result<(), Error> {
    let (x, y) = (FinObj::new(3), FinObj::new(3));
    let weights = vec![
        q(1, 12),
        q(1, 6),
        q(1, 4),
        q(1, 4),
        q(1, 8),
        q(1, 8),
        q(0, 1),
        q(0, 1),
        q(0, 1),
    ];
    let state = Kernel::state(x.tensor(&y)?, weights.clone())?;
    let cond = conditional(&state, &x, &y)?;

    check(
        "row 0 over its sum",
        &row_over_its_sum(&weights, 0),
        &vec![Some(q(1, 6)), Some(q(1, 3)), Some(q(1, 2))],
    );
    check(
        "column 0 of the conditional",
        &cond.column(0),
        &Some([q(1, 6), q(1, 3), q(1, 2)].as_slice()),
    );
    check(
        "row 1 over its sum",
        &row_over_its_sum(&weights, 1),
        &vec![Some(q(1, 2)), Some(q(1, 4)), Some(q(1, 4))],
    );
    check(
        "column 1 of the conditional",
        &cond.column(1),
        &Some([q(1, 2), q(1, 4), q(1, 4)].as_slice()),
    );
    check(
        "row 2 over its sum",
        &row_over_its_sum(&weights, 2),
        &vec![None, None, None],
    );
    check(
        "column 2 of the conditional",
        &cond.column(2),
        &Some([q(1, 3), q(1, 3), q(1, 3)].as_slice()),
    );
    Ok(())
}

#[test]
fn as_equal_on_tendrel_exact() -> Result<(), Error> {
    let (x, y) = (FinObj::new(2), FinObj::new(3));
    let column_0 = [q(1, 2), q(1, 2), q(0, 1)];
    let f_weights: Vec<Exact> = [column_0.as_slice(), &[q(1, 1), q(0, 1), q(0, 1)]].concat();
    let g_weights: Vec<Exact> = [column_0.as_slice(), &[q(0, 1), q(0, 1), q(1, 1)]].concat();
    let f = Kernel::new(x.clone(), y.clone(), f_weights)?;
    let g = Kernel::new(x.clone(), y, g_weights)?;

    let on_input_0 = Kernel::state(x.clone(), vec![q(1, 1), q(0, 1)])?;
    let observed = as_equal(&on_input_0, &f, &g);
    assert!(
        matches!(observed, Ok(true)),
        "as_equal(p, f, g) with p = [1, 0]: observed {observed:?}, expected Ok(true)"
    );

    let on_both_inputs = Kernel::state(x, vec![q(1, 2), q(1, 2)])?;
    let observed = as_equal(&on_both_inputs, &f, &g);
    assert!(
        matches!(observed, Ok(false)),
        "as_equal(p, f, g) with p = [1/2, 1/2]: observed {observed:?}, expected Ok(false)"
    );
    Ok(())
}
