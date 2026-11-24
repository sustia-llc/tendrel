//! The semiring laws on three `Exact` samples: `1/2`, `-2/3` and `5/7`.

use tendrel_core::{Exact, Semiring};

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

    check("add is associative", &a.add(b).add(c), &a.add(&b.add(c)));
    check("mul is associative", &a.mul(b).mul(c), &a.mul(&b.mul(c)));
    check(
        "left distributive",
        &a.mul(&b.add(c)),
        &a.mul(b).add(&a.mul(c)),
    );
    check(
        "right distributive",
        &a.add(b).mul(c),
        &a.mul(c).add(&b.mul(c)),
    );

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
