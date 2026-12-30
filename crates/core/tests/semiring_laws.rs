//! The semiring laws on three `Exact` samples: `1/2`, `-2/3` and `5/7`. `add` and `mul` on `Exact` values that are not reduced or have a negative denominator. The semiring laws on four `Tropical` samples: the finite values `1/2`, `-2/3` and `5/7`, and `Infinity`. Also the failure of the `Tropical` check on two values that differ.

use tendrel_core::{Exact, Semiring, Tropical};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn check(law: &str, observed: &Exact, expected: &Exact) {
    assert!(
        observed == expected,
        "{law}: observed {observed}, expected {expected}"
    );
}

#[test]
fn semiring_laws_on_exact() {
    let samples = [q(1, 2), q(-2, 3), q(5, 7)];
    let [a, b, c] = &samples;
    let zero = Exact::zero();
    let one = Exact::one();

    check("zero is 0", &zero, &q(0, 1));
    check("one is 1", &one, &q(1, 1));
    check("1/2 + -2/3", &a.add(b), &q(-1, 6));
    check("1/2 * -2/3", &a.mul(b), &q(-1, 3));
    check("(1/2 + -2/3) + 5/7", &a.add(b).add(c), &q(23, 42));
    check("(1/2 * -2/3) * 5/7", &a.mul(b).mul(c), &q(-5, 21));

    for x in &samples {
        for y in &samples {
            for z in &samples {
                check(
                    &format!("add is associative at {x}, {y}, {z}"),
                    &x.add(y).add(z),
                    &x.add(&y.add(z)),
                );
                check(
                    &format!("mul is associative at {x}, {y}, {z}"),
                    &x.mul(y).mul(z),
                    &x.mul(&y.mul(z)),
                );
                check(
                    &format!("left distributive at {x}, {y}, {z}"),
                    &x.mul(&y.add(z)),
                    &x.mul(y).add(&x.mul(z)),
                );
                check(
                    &format!("right distributive at {x}, {y}, {z}"),
                    &x.add(y).mul(z),
                    &x.mul(z).add(&y.mul(z)),
                );
            }
        }
    }

    for x in &samples {
        for y in &samples {
            check(
                &format!("add is commutative at {x}, {y}"),
                &x.add(y),
                &y.add(x),
            );
            check(
                &format!("mul is commutative at {x}, {y}"),
                &x.mul(y),
                &y.mul(x),
            );
        }
        check(&format!("{x} + 0"), &x.add(&zero), x);
        check(&format!("0 + {x}"), &zero.add(x), x);
        check(&format!("{x} * 1"), &x.mul(&one), x);
        check(&format!("1 * {x}"), &one.mul(x), x);
        check(&format!("{x} * 0"), &x.mul(&zero), &zero);
        check(&format!("0 * {x}"), &zero.mul(x), &zero);
    }
}

/// The value of `Ratio::new_raw`, which holds `numer` and `denom` as given.
fn raw(numer: i64, denom: i64) -> Exact {
    Exact::new_raw(numer.into(), denom.into())
}

#[test]
fn add_and_mul_on_exact_values_that_are_not_reduced() {
    check("-4/-2 + 1/3", &raw(-4, -2).add(&raw(1, 3)), &q(7, 3));
    check("-4/-2 + 3/-6", &raw(-4, -2).add(&raw(3, -6)), &q(3, 2));
    check("3/-6 + 5/-6", &raw(3, -6).add(&raw(5, -6)), &q(-4, 3));
    check("-4/-2 * 1/3", &raw(-4, -2).mul(&raw(1, 3)), &q(2, 3));
    check("-4/-2 * 0/-3", &raw(-4, -2).mul(&raw(0, -3)), &q(0, 1));
}

fn finite(numer: i64, denom: i64) -> Tropical {
    Tropical::Finite(q(numer, denom))
}

fn check_tropical(law: &str, observed: &Tropical, expected: &Tropical) {
    assert!(
        observed == expected,
        "{law}: observed {observed:?}, expected {expected:?}"
    );
}

#[test]
#[should_panic(
    expected = "a law: observed Infinity, expected Finite(Ratio { numer: 0, denom: 1 })"
)]
fn check_tropical_fails_on_two_values_that_differ() {
    check_tropical("a law", &Tropical::Infinity, &finite(0, 1));
}

#[test]
fn semiring_laws_on_tropical() {
    let samples = [
        finite(1, 2),
        finite(-2, 3),
        finite(5, 7),
        Tropical::Infinity,
    ];
    let [a, b, c, top] = &samples;
    let zero = Tropical::zero();
    let one = Tropical::one();

    check_tropical("zero is Infinity", &zero, &Tropical::Infinity);
    check_tropical("one is Finite(0)", &one, &finite(0, 1));
    check_tropical("1/2 + -2/3", &a.add(b), &finite(-2, 3));
    check_tropical("-2/3 + 1/2", &b.add(a), &finite(-2, 3));
    check_tropical("1/2 + 5/7", &a.add(c), &finite(1, 2));
    check_tropical("1/2 + Infinity", &a.add(top), &finite(1, 2));
    check_tropical("Infinity + 1/2", &top.add(a), &finite(1, 2));
    check_tropical("Infinity + Infinity", &top.add(top), &Tropical::Infinity);
    check_tropical("1/2 * -2/3", &a.mul(b), &finite(-1, 6));
    check_tropical("1/2 * Infinity", &a.mul(top), &Tropical::Infinity);
    check_tropical("Infinity * 1/2", &top.mul(a), &Tropical::Infinity);
    check_tropical("Infinity * Infinity", &top.mul(top), &Tropical::Infinity);
    check_tropical("(1/2 + -2/3) + 5/7", &a.add(b).add(c), &finite(-2, 3));
    check_tropical("(1/2 * -2/3) * 5/7", &a.mul(b).mul(c), &finite(23, 42));

    for x in &samples {
        for y in &samples {
            for z in &samples {
                check_tropical(
                    &format!("add is associative at {x:?}, {y:?}, {z:?}"),
                    &x.add(y).add(z),
                    &x.add(&y.add(z)),
                );
                check_tropical(
                    &format!("mul is associative at {x:?}, {y:?}, {z:?}"),
                    &x.mul(y).mul(z),
                    &x.mul(&y.mul(z)),
                );
                check_tropical(
                    &format!("left distributive at {x:?}, {y:?}, {z:?}"),
                    &x.mul(&y.add(z)),
                    &x.mul(y).add(&x.mul(z)),
                );
                check_tropical(
                    &format!("right distributive at {x:?}, {y:?}, {z:?}"),
                    &x.add(y).mul(z),
                    &x.mul(z).add(&y.mul(z)),
                );
            }
        }
    }

    for x in &samples {
        for y in &samples {
            check_tropical(
                &format!("add is commutative at {x:?}, {y:?}"),
                &x.add(y),
                &y.add(x),
            );
            check_tropical(
                &format!("mul is commutative at {x:?}, {y:?}"),
                &x.mul(y),
                &y.mul(x),
            );
        }
        check_tropical(&format!("{x:?} + zero"), &x.add(&zero), x);
        check_tropical(&format!("zero + {x:?}"), &zero.add(x), x);
        check_tropical(&format!("{x:?} * one"), &x.mul(&one), x);
        check_tropical(&format!("one * {x:?}"), &one.mul(x), x);
        check_tropical(&format!("{x:?} * zero"), &x.mul(&zero), &zero);
        check_tropical(&format!("zero * {x:?}"), &zero.mul(x), &zero);
    }
}
