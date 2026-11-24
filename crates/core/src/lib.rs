//! The core crate of a message-passing inference engine. The crate exports the trait `Semiring` and the exact carrier `Exact`.

use num_traits::{One, Zero};

/// A commutative semiring, the type of a factor-table entry.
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

/// The exact carrier: a rational number, positive, zero or negative, with a numerator and a denominator of any size.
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
