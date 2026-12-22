//! The generated inputs that the test targets `formalization_lean` and `variance_after` share: a fixed stream of integers, and models with 2 to 5 coordinates drawn from it.

use tendrel_core::Exact;

use crate::common::q;

/// The count of the models of `models`. Each count of coordinates from 2 to 5 occurs `MODELS / 4` times.
const MODELS: usize = 40;

/// A fixed stream of integers.
struct Stream(u64);

impl Stream {
    /// The next integer of the stream, from `low` to `high`.
    fn next(&mut self, low: i64, high: i64) -> i64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        low + (self.0 >> 33) as i64 % (high - low + 1)
    }

    /// The next fraction of the stream, with a numerator from -4 to 4 and a denominator from 1 to 3.
    fn fraction(&mut self) -> Exact {
        q(self.next(-4, 4), self.next(1, 3))
    }
}

/// A mean and a covariance in row-major order, with one value to read for each coordinate.
pub struct Model {
    pub len: usize,
    pub mean: Vec<Exact>,
    pub covariance: Vec<Exact>,
    pub values: Vec<Exact>,
}

/// `MODELS` models with the covariance `B Bᵀ + diagonal * 1`, where `B` has one column fewer than rows and its first column is positive. For a `diagonal` that is not negative, each variance is positive. With `diagonal` 0 the covariance is singular, and with a positive `diagonal` it is positive definite.
pub fn models(diagonal: i64) -> Vec<Model> {
    let mut stream = Stream(0x9E37_79B9_7F4A_7C15);
    (0..MODELS)
        .map(|k| {
            let len = 2 + k % 4;
            let factor: Vec<Vec<Exact>> = (0..len)
                .map(|_| {
                    let first = q(stream.next(1, 3), stream.next(1, 2));
                    let rest = (2..len).map(|_| stream.fraction());
                    std::iter::once(first).chain(rest).collect()
                })
                .collect();
            let mut covariance = Vec::with_capacity(len * len);
            for (i, row) in factor.iter().enumerate() {
                for (j, column) in factor.iter().enumerate() {
                    let start = q(if i == j { diagonal } else { 0 }, 1);
                    covariance.push(
                        row.iter()
                            .zip(column)
                            .fold(start, |sum, (a, b)| sum + a * b),
                    );
                }
            }
            Model {
                len,
                mean: (0..len).map(|_| stream.fraction()).collect(),
                covariance,
                values: (0..len).map(|_| stream.fraction()).collect(),
            }
        })
        .collect()
}
