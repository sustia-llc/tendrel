//! The witnesses of the three rows of one scalar reading: the mean and the covariance after a reading, the block conditional after two readings, and the two rational parts of the density over two readings.

use num_traits::Zero;
use tendrel_core::Exact;
use tendrel_gaussian::{Gaussian, Reading};

use crate::common::{ints, q};
use crate::generated::{Model, models};

/// The mean, the covariance and the values of the fixed model with 3 coordinates.
fn fixed() -> Model {
    Model {
        len: 3,
        mean: ints(&[1, 2, 3]),
        covariance: ints(&[4, 2, 1, 2, 3, 1, 1, 1, 2]),
        values: ints(&[6, 5, 0]),
    }
}

/// The 2 by 2 block of the covariance of a model at two coordinates, with its determinant, its inverse by Cramer's rule and the offsets of the two values from the mean of the model.
struct Block {
    at: [usize; 2],
    determinant: Exact,
    inverse: [[Exact; 2]; 2],
    offsets: [Exact; 2],
}

impl Block {
    fn new(model: &Model, a: usize, b: usize) -> Self {
        let entry = |i: usize, j: usize| &model.covariance[i * model.len + j];
        let determinant = entry(a, a) * entry(b, b) - entry(a, b) * entry(b, a);
        let inverse = [
            [entry(b, b) / &determinant, -entry(a, b) / &determinant],
            [-entry(b, a) / &determinant, entry(a, a) / &determinant],
        ];
        Self {
            at: [a, b],
            determinant,
            inverse,
            offsets: [a, b].map(|i| &model.values[i] - &model.mean[i]),
        }
    }

    /// `left * inverse * right`.
    fn form(&self, left: [&Exact; 2], right: [&Exact; 2]) -> Exact {
        let mut sum = q(0, 1);
        for (row, l) in self.inverse.iter().zip(left) {
            for (entry, r) in row.iter().zip(right) {
                sum += l * entry * r;
            }
        }
        sum
    }

    /// The quadratic form of the inverse in the offsets.
    fn quadratic(&self) -> Exact {
        let [x, y] = &self.offsets;
        self.form([x, y], [x, y])
    }

    /// The mean and the covariance of the whole vector given the two values.
    fn conditional(&self, model: &Model) -> (Vec<Exact>, Vec<Exact>) {
        let [a, b] = self.at;
        let [x, y] = &self.offsets;
        let entry = |i: usize, j: usize| &model.covariance[i * model.len + j];
        let mean = (0..model.len)
            .map(|i| &model.mean[i] + self.form([entry(i, a), entry(i, b)], [x, y]))
            .collect();
        let mut covariance = Vec::with_capacity(model.len * model.len);
        for i in 0..model.len {
            for j in 0..model.len {
                let shift = self.form([entry(i, a), entry(i, b)], [entry(a, j), entry(b, j)]);
                covariance.push(entry(i, j) - shift);
            }
        }
        (mean, covariance)
    }
}

/// The Gaussian of `model` after the readings of the coordinates `a` and `b`, in this order, with the two results of `read`.
fn read_two(model: &Model, a: usize, b: usize) -> anyhow::Result<(Gaussian, [Reading; 2])> {
    let mut gaussian = Gaussian::new(model.mean.clone(), model.covariance.clone())?;
    let first = gaussian.read(a, &model.values[a])?;
    let second = gaussian.read(b, &model.values[b])?;
    Ok((gaussian, [first, second]))
}

/// Each ordered pair of two distinct coordinates of `model`.
fn pairs(model: &Model) -> Vec<(usize, usize)> {
    (0..model.len)
        .flat_map(|a| (0..model.len).map(move |b| (a, b)))
        .filter(|(a, b)| a != b)
        .collect()
}

/// THEOREM_MAP: Tendrel.hasCondDistrib_multivariateGaussian
#[test]
fn reading_gives_the_conditional_mean_and_covariance() -> anyhow::Result<()> {
    let mut two = Gaussian::new(ints(&[5, 7]), ints(&[2, 1, 1, 2]))?;
    let reading = two.read(0, &q(6, 1))?;
    assert_eq!(reading.residual, q(1, 1), "2 coordinates, residual");
    assert_eq!(reading.variance, q(2, 1), "2 coordinates, variance");
    assert_eq!(two.mean(), [q(6, 1), q(15, 2)], "2 coordinates, mean");
    assert_eq!(
        two.covariance(),
        [q(0, 1), q(0, 1), q(0, 1), q(3, 2)],
        "2 coordinates, covariance"
    );

    let model = fixed();
    let mut three = Gaussian::new(model.mean, model.covariance)?;
    let reading = three.read(1, &q(5, 1))?;
    assert_eq!(reading.residual, q(3, 1), "3 coordinates, residual");
    assert_eq!(reading.variance, q(3, 1), "3 coordinates, variance");
    assert_eq!(three.mean(), ints(&[3, 5, 4]), "3 coordinates, mean");
    let zero = q(0, 1);
    assert_eq!(
        three.covariance(),
        [
            q(8, 3),
            zero.clone(),
            q(1, 3),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            q(1, 3),
            zero.clone(),
            q(5, 3),
        ],
        "3 coordinates, covariance"
    );

    let (mut checked, mut moved) = (0, 0);
    for (k, model) in models(0).iter().enumerate() {
        let n = model.len;
        let old = |i: usize, j: usize| &model.covariance[i * n + j];
        for s in 0..n {
            let what = format!("model {k}, coordinate {s}");
            let mut gaussian = Gaussian::new(model.mean.clone(), model.covariance.clone())?;
            let reading = gaussian.read(s, &model.values[s])?;
            let offset = &model.values[s] - &model.mean[s];
            assert_eq!(reading.residual, offset, "{what}, residual");
            assert_eq!(&reading.variance, old(s, s), "{what}, variance");
            for (i, old_mean) in model.mean.iter().enumerate() {
                let part = old(i, s) * old(s, s).recip();
                assert_eq!(
                    old_mean,
                    &(&gaussian.mean()[i] - &part * &offset),
                    "{what}, old mean {i} from the new one"
                );
                for j in 0..n {
                    let new = &gaussian.covariance()[i * n + j];
                    assert_eq!(
                        old(i, j),
                        &(new + &part * old(s, j)),
                        "{what}, old covariance ({i}, {j}) from the new one"
                    );
                    if i == s || j == s {
                        assert_eq!(new, &zero, "{what}, new covariance ({i}, {j})");
                    }
                }
            }
            checked += 1;
            if !offset.is_zero() && (0..n).any(|i| i != s && !old(i, s).is_zero()) {
                moved += 1;
            }
        }
    }
    assert_eq!(checked, 140, "generated readings");
    assert!(
        moved > 0,
        "{moved} generated readings with a nonzero residual and a nonzero covariance"
    );
    Ok(())
}

/// THEOREM_MAP: Tendrel.hasCondDistrib_read
#[test]
fn two_readings_give_the_block_conditional() -> anyhow::Result<()> {
    let model = fixed();
    let zero = q(0, 1);
    let mut hand = vec![zero; 9];
    hand[8] = q(13, 8);
    for (a, b) in [(0, 1), (1, 0)] {
        let (gaussian, _) = read_two(&model, a, b)?;
        let what = format!("fixed model, coordinates {a} and {b}");
        assert_eq!(
            gaussian.mean(),
            [q(6, 1), q(5, 1), q(35, 8)],
            "{what}, hand mean"
        );
        assert_eq!(gaussian.covariance(), hand, "{what}, hand covariance");
        let (mean, covariance) = Block::new(&model, a, b).conditional(&model);
        assert_eq!(gaussian.mean(), mean, "{what}, mean");
        assert_eq!(gaussian.covariance(), covariance, "{what}, covariance");
    }

    // The coordinate 2 is the sum of the other two, so the covariance is singular.
    let singular = Model {
        len: 3,
        mean: ints(&[0, 0, 0]),
        covariance: ints(&[1, 0, 1, 0, 1, 1, 1, 1, 2]),
        values: ints(&[2, 3, 0]),
    };
    for (a, b) in [(0, 1), (1, 0)] {
        let (gaussian, _) = read_two(&singular, a, b)?;
        let what = format!("singular model, coordinates {a} and {b}");
        assert_eq!(gaussian.mean(), ints(&[2, 3, 5]), "{what}, mean");
        assert_eq!(gaussian.covariance(), ints(&[0; 9]), "{what}, covariance");
    }

    let (mut checked, mut moved) = (0, 0);
    for (k, model) in models(1).iter().enumerate() {
        for (a, b) in pairs(model) {
            let what = format!("model {k}, coordinates {a} and {b}");
            let (gaussian, readings) = read_two(model, a, b)?;
            let (mean, covariance) = Block::new(model, a, b).conditional(model);
            assert_eq!(gaussian.mean(), mean, "{what}, mean");
            assert_eq!(gaussian.covariance(), covariance, "{what}, covariance");
            checked += 1;
            if is_moved(model, a, b, &readings) {
                moved += 1;
            }
        }
    }
    assert_eq!(checked, 400, "generated pairs of readings");
    assert!(
        moved > 0,
        "{moved} generated pairs with nonzero residuals and a nonzero covariance"
    );
    Ok(())
}

/// THEOREM_MAP: Tendrel.map_eval_multivariateGaussian_eq_withDensity
#[test]
fn residuals_and_variances_give_the_block_density() -> anyhow::Result<()> {
    let product = |[first, second]: &[Reading; 2]| &first.variance * &second.variance;
    let squares = |readings: &[Reading; 2]| {
        readings
            .iter()
            .map(|r| &r.residual * &r.residual / &r.variance)
            .sum::<Exact>()
    };

    let model = fixed();
    for (a, b) in [(0, 1), (1, 0)] {
        let (_, readings) = read_two(&model, a, b)?;
        let what = format!("fixed model, coordinates {a} and {b}");
        assert_eq!(product(&readings), q(8, 1), "{what}, product of variances");
        assert_eq!(squares(&readings), q(51, 8), "{what}, sum of squares");
    }

    let (mut checked, mut moved) = (0, 0);
    for (k, model) in models(1).iter().enumerate() {
        for (a, b) in pairs(model) {
            let what = format!("model {k}, coordinates {a} and {b}");
            let (_, readings) = read_two(model, a, b)?;
            let block = Block::new(model, a, b);
            assert_eq!(
                product(&readings),
                block.determinant,
                "{what}, product of the variances against the determinant"
            );
            assert_eq!(
                squares(&readings),
                block.quadratic(),
                "{what}, sum of the squares against the quadratic form"
            );
            checked += 1;
            if is_moved(model, a, b, &readings) {
                moved += 1;
            }
        }
    }
    assert_eq!(checked, 400, "generated pairs of readings");
    assert!(
        moved > 0,
        "{moved} generated pairs with nonzero residuals and a nonzero covariance"
    );
    Ok(())
}

/// Whether the covariance of the coordinates `a` and `b` of `model` and the two residuals are nonzero.
fn is_moved(model: &Model, a: usize, b: usize, readings: &[Reading; 2]) -> bool {
    !model.covariance[a * model.len + b].is_zero()
        && readings.iter().all(|reading| !reading.residual.is_zero())
}
