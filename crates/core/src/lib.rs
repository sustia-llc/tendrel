//! The core crate of a message-passing inference engine. The crate exports the traits `Semiring` and `ProbCarrier`, the exact carrier `Exact` and the min-plus carrier `Tropical`, and it implements both traits for `f64`.

use num_traits::{One, Zero};

/// The two operations `add` and `mul` of a carrier, with their identities `zero()` and `one()`.
pub trait Semiring: Clone + PartialEq + core::fmt::Debug + Send + Sync {
    /// The additive identity.
    fn zero() -> Self;
    /// The multiplicative identity.
    fn one() -> Self;
    /// The sum of `self` and `other`.
    fn add(&self, other: &Self) -> Self;
    /// The product of `self` and `other`.
    fn mul(&self, other: &Self) -> Self;
}

/// The exact carrier: a rational number, positive, zero or negative. The methods of `Semiring` and `ProbCarrier` on `Exact` take a value whose denominator is not 0. With the four methods of `Semiring`, `Exact` is a commutative semiring.
pub type Exact = num_rational::Ratio<num_bigint::BigInt>;

impl Semiring for Exact {
    fn zero() -> Self {
        <Self as Zero>::zero()
    }

    fn one() -> Self {
        <Self as One>::one()
    }

    fn add(&self, other: &Self) -> Self {
        self + other
    }

    fn mul(&self, other: &Self) -> Self {
        self * other
    }
}

/// A `Semiring` with the method `div_checked`.
pub trait ProbCarrier: Semiring {
    /// The quotient of `self` by `other`. The result is `None` when `other` is `Self::zero()`, and when the carrier has no quotient of `self` by `other`.
    fn div_checked(&self, other: &Self) -> Option<Self>;
}

impl ProbCarrier for Exact {
    fn div_checked(&self, other: &Self) -> Option<Self> {
        <Self as peluang::prob::Prob>::div_checked(self, other)
    }
}

/// `Semiring` on `f64`: `zero()` is `0.0`, `one()` is `1.0`, `add` is `self + other` and `mul` is `self * other`, each with the rounding of IEEE 754. The input space is the finite values that are not negative. Outside it, a result follows IEEE 754 with no check.
impl Semiring for f64 {
    fn zero() -> Self {
        0.0
    }

    fn one() -> Self {
        1.0
    }

    fn add(&self, other: &Self) -> Self {
        self + other
    }

    fn mul(&self, other: &Self) -> Self {
        self * other
    }
}

/// `ProbCarrier` on `f64`: `div_checked` is `None` when `*other == 0.0`, which holds for `0.0` and for `-0.0`, and `Some(self / other)` in other cases, with the rounding of IEEE 754. The input space is the finite values that are not negative. Outside it, a result follows IEEE 754 with no check.
impl ProbCarrier for f64 {
    fn div_checked(&self, other: &Self) -> Option<Self> {
        if *other == 0.0 {
            None
        } else {
            Some(self / other)
        }
    }
}

/// The min-plus carrier over `Exact`: a finite rational value, or `Infinity`, which is greater than each finite value. `zero()` is `Infinity` and `one()` is `Finite(0)`. `add` is the lesser of its two values. `mul` is the sum of two finite values, and `Infinity` when one of its two values is `Infinity`. With them, `Tropical` is a commutative semiring.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tropical {
    /// A finite value.
    Finite(Exact),
    /// The value that is greater than each finite value.
    Infinity,
}

impl Semiring for Tropical {
    fn zero() -> Self {
        Self::Infinity
    }

    fn one() -> Self {
        Self::Finite(<Exact as Zero>::zero())
    }

    fn add(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.min(b).clone()),
            (Self::Finite(a), Self::Infinity) | (Self::Infinity, Self::Finite(a)) => {
                Self::Finite(a.clone())
            }
            (Self::Infinity, Self::Infinity) => Self::Infinity,
        }
    }

    fn mul(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a + b),
            (Self::Infinity, _) | (_, Self::Infinity) => Self::Infinity,
        }
    }
}
