//! The core crate of a message-passing inference engine. The crate exports the trait `Semiring`, the exact carrier `Exact` and the min-plus carrier `Tropical`.

use num_traits::{One, Zero};

/// A commutative semiring.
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

/// The exact carrier: a rational number, positive, zero or negative.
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

/// The min-plus carrier over `Exact`: a finite rational value, or `Infinity`, which is greater than each finite value. `zero()` is `Infinity` and `one()` is `Finite(0)`. `add` is the lesser of its two values. `mul` is the sum of two finite values, and `Infinity` when one of its two values is `Infinity`.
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
