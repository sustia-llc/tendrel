//! Gaussian models over the same sensors, the rules that choose the next sensor to read, and the prediction of the mixture.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use num_traits::Zero;
use tendrel_core::Exact;
use tendrel_gaussian::{Gaussian, Reading};

use crate::SensorsError;
use crate::bound::greatest_mixture_variance;
use crate::fit::check_size;
use crate::number::{dot, exact, exact_table, finite, float};

/// The count of the readings of a row.
pub const READS: usize = 5;
/// The relative distance to the least value at which another value is equal to it.
const TIE: f64 = 1e-12;

/// The rule that names the sensors to read. `V[k](s)` is the sum over the targets of their variances under the model `k` after the readings so far and a reading of `s`. A rule takes the readable sensor not yet read with the least score. Scores within a relative 1e-12 of the least are equal, and the lowest position is taken among them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Request<'a> {
    /// The score of `s` is the sum over the models of the current weight times `V[k](s)`.
    Adapt,
    /// The score of `s` is the greatest value, over all weight vectors `w`, of the sum of `w[k] * V[k](s)` plus the variance of the target means under `w`, summed over the targets. The target means are those before `s` is read.
    Bound,
    /// The positions to read, in this order.
    Plan(&'a [usize]),
}

/// A score of a readable sensor.
#[derive(Clone, Copy)]
enum Score<'a> {
    Mean(&'a [f64]),
    Greatest,
    Bound(&'a [Vec<f64>]),
}

/// The mean in °C and the variance in °C² of the mixture at one target.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Prediction {
    pub mean: f64,
    pub variance: f64,
}

/// The state of the mixture after the readings of one row.
#[derive(Debug, Clone, PartialEq)]
pub struct Belief {
    /// The positions read, in their order.
    pub read: Vec<usize>,
    /// The weight of each model.
    pub weights: Vec<f64>,
    /// The prediction at each target, in the order of the targets. With the weights `w`, the means `m` and the variances `v` of the models, the mean is the sum of `w * m`, and the variance is the sum of `w * (v + (m - mean)^2)`.
    pub predictions: Vec<Prediction>,
}

/// Gaussian models over the same coordinates, with the positions of the readable sensors and of the targets.
pub struct Ensemble {
    models: Vec<Gaussian>,
    readable: Vec<usize>,
    targets: Vec<usize>,
    /// The covariances after the readings of each set of positions, in ascending order. An exact conditional covariance does not depend on the values read, nor on their order.
    nodes: Mutex<HashMap<Vec<usize>, Arc<Shared<Node>>>>,
}

/// A value that the first caller of `get` computes.
struct Shared<T>(Mutex<Option<Arc<T>>>);

impl<T> Default for Shared<T> {
    fn default() -> Self {
        Self(Mutex::new(None))
    }
}

/// The invariant of each lock of this module: a poisoned lock follows a panic of another thread, which ends the map over the rows.
const LOCK: &str = "invariant: a poisoned lock follows a panic of another thread";

impl<T> Shared<T> {
    /// The value, computed by `f` when no call has done it. An error of `f` is not kept.
    fn get(&self, f: impl FnOnce() -> Result<T, SensorsError>) -> Result<Arc<T>, SensorsError> {
        let mut slot = self.0.lock().expect(LOCK);
        if let Some(value) = &*slot {
            return Ok(Arc::clone(value));
        }
        let value = Arc::new(f()?);
        *slot = Some(Arc::clone(&value));
        Ok(value)
    }
}

/// The models after the readings of a set of positions. Their means are not used.
struct Node {
    models: Vec<Gaussian>,
    /// `V[k](s)` for each readable sensor `s` in order and each model `k`, and an empty table for a sensor that is read.
    sums: Shared<Vec<Vec<f64>>>,
    /// The step of each position.
    steps: Vec<Shared<Step>>,
}

/// The marginals of the models of a node that a reading of the position `s` conditions, one for each model.
struct Step {
    /// The Gaussian of the coordinate `s`.
    own: Vec<Gaussian>,
    /// The Gaussian of the coordinates `s` and `t`, for each coordinate `t`.
    pairs: Vec<Vec<Gaussian>>,
    /// The variance of each target after the reading.
    variances: Vec<Vec<f64>>,
}

impl Ensemble {
    /// The models `models`, of which there is at least one, with the positions `readable` and `targets` in ascending order. The means of the models are not used. It returns `Size` when there is no model, when the models do not have one count of coordinates, or when a position is not a coordinate.
    pub fn new(
        models: Vec<Gaussian>,
        readable: &[usize],
        targets: &[usize],
    ) -> Result<Self, SensorsError> {
        let Some(first) = models.first() else {
            return Err(SensorsError::Size {
                table: "the table of the models",
                expected: 1,
                found: 0,
            });
        };
        let len = first.mean().len();
        for model in &models {
            check_size("a model", len, model.mean().len())?;
        }
        if let Some(position) = readable.iter().chain(targets).find(|&&p| p >= len) {
            return Err(outside(*position, len));
        }
        Ok(Self {
            models,
            readable: readable.to_vec(),
            targets: targets.to_vec(),
            nodes: Mutex::default(),
        })
    }

    /// The Gaussian with the `len` by `len` covariance `covariance`, in row-major order, each entry the rational number that it is, and with the mean 0.
    pub fn gaussian(covariance: &[f64], len: usize) -> Result<Gaussian, SensorsError> {
        let mean = vec![Exact::zero(); len];
        Ok(Gaussian::new(mean, exact_table(covariance, "covariance")?)?)
    }

    /// One ensemble for each model, which holds this model alone.
    pub fn split(&self) -> Result<Vec<Self>, SensorsError> {
        self.models
            .iter()
            .map(|model| Self::new(vec![model.clone()], &self.readable, &self.targets))
            .collect()
    }

    /// The 5 positions that the rule `Adapt` takes when the weights stay equal, for each row the same.
    pub fn fixed_plan(&self) -> Result<Vec<usize>, SensorsError> {
        let count = self.models.len();
        let equal = vec![1.0 / count as f64; count];
        self.plan(Score::Mean(&equal))
    }

    /// The 5 positions of the rule whose score of `s` is the greatest `V[k](s)` over the models `k`, for each row the same.
    pub fn worst_plan(&self) -> Result<Vec<usize>, SensorsError> {
        self.plan(Score::Greatest)
    }

    /// The 5 positions of `score`, which does not depend on the values read.
    fn plan(&self, score: Score<'_>) -> Result<Vec<usize>, SensorsError> {
        let mut read = Vec::new();
        for _ in 0..READS {
            read.push(self.choose(&read, score)?);
        }
        Ok(read)
    }

    /// The belief after 5 readings of a row by the rule `request`, or after each reading of its plan. Each model has the mean `mean`, and the weights are equal at the start. A reading of `values[s]` lowers the logarithm of the weight of each model by half of `r^2 / v + ln v`, with `r` its residual and `v` its variance under the model.
    pub fn read_row(
        &self,
        request: Request<'_>,
        mean: &[f64],
        values: &[f64],
    ) -> Result<Belief, SensorsError> {
        check_size("the mean of a row", self.len(), mean.len())?;
        check_size("the values of a row", self.len(), values.len())?;
        let mut state = State::new(self, vec![exact_table(mean, "mean")?; self.models.len()]);
        let count = match request {
            Request::Plan(plan) => plan.len(),
            Request::Adapt | Request::Bound => READS,
        };
        for step in 0..count {
            let position = match request {
                Request::Plan(plan) => plan[step],
                Request::Adapt => self.choose(&state.read, Score::Mean(&state.weights()?))?,
                Request::Bound => self.choose(&state.read, Score::Bound(&state.target_means()?))?,
            };
            let value = values
                .get(position)
                .ok_or_else(|| outside(position, self.len()))?;
            state.read(position, exact(*value, "value read")?)?;
        }
        state.belief()
    }

    /// The logarithm of the weight of the second model less that of the first one, after `value` is read at the coordinate 0 of `models`, each with its own mean.
    pub(crate) fn log_ratio(models: [Gaussian; 2], value: f64) -> Result<f64, SensorsError> {
        let means = models.iter().map(|model| model.mean().to_vec()).collect();
        let ensemble = Self::new(models.to_vec(), &[], &[])?;
        let mut state = State::new(&ensemble, means);
        state.read(0, exact(value, "value read")?)?;
        Ok(state.log_weights[1] - state.log_weights[0])
    }

    /// The count of the coordinates.
    fn len(&self) -> usize {
        self.models.first().map_or(0, |model| model.mean().len())
    }

    /// The readable position not in `read` with the least `score` after the readings of `read`, by the tie rule of `Request`.
    fn choose(&self, read: &[usize], score: Score<'_>) -> Result<usize, SensorsError> {
        let node = self.node(read)?;
        let sums = node.sums.get(|| self.sums(&node.models, read))?;
        let mut scores = Vec::with_capacity(sums.len());
        for (&position, sums) in self.readable.iter().zip(sums.iter()) {
            if sums.is_empty() {
                continue;
            }
            let value = match score {
                Score::Mean(weights) => dot(weights, sums),
                Score::Greatest => sums.iter().copied().fold(f64::NEG_INFINITY, f64::max),
                Score::Bound(means) => greatest_mixture_variance(sums, means)?,
            };
            scores.push((position, finite(value, "score of a sensor")?));
        }
        let least = scores.iter().map(|(_, x)| *x).fold(f64::INFINITY, f64::min);
        scores
            .iter()
            .find(|(_, value)| *value <= least * (1.0 + TIE))
            .map(|(position, _)| *position)
            .ok_or(SensorsError::Size {
                table: "the table of the readable sensors",
                expected: read.len() + 1,
                found: self.readable.len(),
            })
    }

    /// The table `Node::sums` of `models`, which are the models after the readings of `read`.
    fn sums(&self, models: &[Gaussian], read: &[usize]) -> Result<Vec<Vec<f64>>, SensorsError> {
        self.readable
            .iter()
            .map(|position| {
                if read.contains(position) {
                    return Ok(Vec::new());
                }
                models
                    .iter()
                    .map(|model| Ok(self.variances(model, *position)?.iter().sum()))
                    .collect()
            })
            .collect()
    }

    /// The variance of each target under `model` after a reading of `position`.
    fn variances(&self, model: &Gaussian, position: usize) -> Result<Vec<f64>, SensorsError> {
        self.targets
            .iter()
            .map(|&target| float(&model.variance_after(position, target)?, "variance"))
            .collect()
    }

    /// The node after the readings of `read`.
    fn node(&self, read: &[usize]) -> Result<Arc<Node>, SensorsError> {
        let mut key = read.to_vec();
        key.sort_unstable();
        let shared = Arc::clone(self.nodes.lock().expect(LOCK).entry(key).or_default());
        shared.get(|| {
            let models = match read.split_last() {
                None => self.models.clone(),
                Some((&last, before)) => {
                    let mut models = self.node(before)?.models.clone();
                    for model in &mut models {
                        model.read(last, &Exact::zero())?;
                    }
                    models
                }
            };
            Ok(Node {
                models,
                sums: Shared::default(),
                steps: (0..self.len()).map(|_| Shared::default()).collect(),
            })
        })
    }

    /// The step that reads `position` after the readings of `read`.
    fn step(&self, read: &[usize], position: usize) -> Result<Arc<Step>, SensorsError> {
        let node = self.node(read)?;
        let len = self.len();
        let shared = node
            .steps
            .get(position)
            .ok_or_else(|| outside(position, len))?;
        shared.get(|| {
            let marginal = |model: &Gaussian, coordinates: &[usize]| {
                let covariance = coordinates
                    .iter()
                    .flat_map(|i| coordinates.iter().map(move |j| i * len + j))
                    .map(|entry| model.covariance()[entry].clone())
                    .collect();
                Gaussian::new(vec![Exact::zero(); coordinates.len()], covariance)
            };
            let mut step = Step {
                own: Vec::new(),
                pairs: Vec::new(),
                variances: Vec::new(),
            };
            for model in &node.models {
                step.own.push(marginal(model, &[position])?);
                step.pairs.push(
                    (0..len)
                        .map(|other| marginal(model, &[position, other]))
                        .collect::<Result<_, _>>()?,
                );
                step.variances.push(self.variances(model, position)?);
            }
            Ok(step)
        })
    }
}

/// The error of a position that is not below `len`.
fn outside(position: usize, len: usize) -> SensorsError {
    SensorsError::Size {
        table: "the table of the coordinates",
        expected: position + 1,
        found: len,
    }
}

/// A reading of a row: its step, the mean of the coordinate under each model before the reading, and the value read.
struct Taken {
    step: Arc<Step>,
    before: Vec<Exact>,
    value: Exact,
}

impl Taken {
    /// The mean of the coordinate `coordinate` under the model `model` after the reading, when it is `mean` before it. The reading conditions the Gaussian of the coordinate read and of `coordinate`.
    fn mean_after(
        &self,
        model: usize,
        coordinate: usize,
        mean: Exact,
    ) -> Result<Exact, SensorsError> {
        let means = vec![self.before[model].clone(), mean];
        let mut pair = self.step.pairs[model][coordinate].with_mean(means)?;
        pair.read(0, &self.value)?;
        Ok(pair.mean()[1].clone())
    }
}

/// The models after some readings of a row.
struct State<'a> {
    ensemble: &'a Ensemble,
    /// The mean of each model before the readings.
    means: Vec<Vec<Exact>>,
    /// The means at the targets under each model after the readings so far.
    targets: Vec<Vec<Exact>>,
    log_weights: Vec<f64>,
    read: Vec<usize>,
    taken: Vec<Taken>,
}

impl<'a> State<'a> {
    /// The state before a reading, with the mean `means[k]` of the model `k` and equal weights.
    fn new(ensemble: &'a Ensemble, means: Vec<Vec<Exact>>) -> Self {
        let at_targets = |mean: &Vec<Exact>| {
            let targets = ensemble.targets.iter();
            targets.map(|&target| mean[target].clone()).collect()
        };
        Self {
            ensemble,
            targets: means.iter().map(at_targets).collect(),
            log_weights: vec![0.0; means.len()],
            means,
            read: Vec::new(),
            taken: Vec::new(),
        }
    }

    /// Reads `value` at `position` under each model, and updates the weights.
    fn read(&mut self, position: usize, value: Exact) -> Result<(), SensorsError> {
        let step = self.ensemble.step(&self.read, position)?;
        let mut before = Vec::with_capacity(self.means.len());
        for (model, own) in step.own.iter().enumerate() {
            let mean = self.mean(model, position)?;
            let Reading { residual, variance } =
                own.with_mean(vec![mean.clone()])?.read(0, &value)?;
            let (r, v) = (float(&residual, "residual")?, float(&variance, "variance")?);
            self.log_weights[model] -= 0.5 * (r * r / v + v.ln());
            before.push(mean);
        }
        let taken = Taken {
            step,
            before,
            value,
        };
        for (model, means) in self.targets.iter_mut().enumerate() {
            for (mean, &target) in means.iter_mut().zip(&self.ensemble.targets) {
                *mean = taken.mean_after(model, target, mean.clone())?;
            }
        }
        self.read.push(position);
        self.taken.push(taken);
        Ok(())
    }

    /// The mean of the coordinate `coordinate` under the model `model` after the readings so far.
    fn mean(&self, model: usize, coordinate: usize) -> Result<Exact, SensorsError> {
        self.taken
            .iter()
            .try_fold(self.means[model][coordinate].clone(), |mean, taken| {
                taken.mean_after(model, coordinate, mean)
            })
    }

    /// The weights: positive multiples of the exponentials of `log_weights`, with the sum 1.
    fn weights(&self) -> Result<Vec<f64>, SensorsError> {
        let top = self
            .log_weights
            .iter()
            .copied()
            .fold(f64::NEG_INFINITY, f64::max);
        let raw: Vec<f64> = self.log_weights.iter().map(|l| (l - top).exp()).collect();
        let sum: f64 = raw.iter().sum();
        raw.iter()
            .map(|entry| finite(entry / sum, "weight of a model"))
            .collect()
    }

    /// The means at the targets under each model.
    fn target_means(&self) -> Result<Vec<Vec<f64>>, SensorsError> {
        self.targets
            .iter()
            .map(|means| {
                means
                    .iter()
                    .map(|mean| float(mean, "mean of a target"))
                    .collect()
            })
            .collect()
    }

    /// The variances at the targets under each model.
    fn target_variances(&self) -> Result<Vec<Vec<f64>>, SensorsError> {
        if let Some(last) = self.taken.last() {
            return Ok(last.step.variances.clone());
        }
        let Ensemble {
            models, targets, ..
        } = self.ensemble;
        let len = self.ensemble.len();
        models
            .iter()
            .map(|model| {
                targets
                    .iter()
                    .map(|&t| float(&model.covariance()[t * len + t], "variance"))
                    .collect()
            })
            .collect()
    }

    /// The belief of the state.
    fn belief(self) -> Result<Belief, SensorsError> {
        let weights = self.weights()?;
        let (means, variances) = (self.target_means()?, self.target_variances()?);
        let predictions = (0..self.ensemble.targets.len())
            .map(|target| {
                let mean: f64 = weights.iter().zip(&means).map(|(w, m)| w * m[target]).sum();
                let variance = weights
                    .iter()
                    .zip(means.iter().zip(&variances))
                    .map(|(w, (m, v))| w * (v[target] + (m[target] - mean).powi(2)))
                    .sum();
                Ok(Prediction {
                    mean: finite(mean, "mean of a prediction")?,
                    variance: finite(variance, "variance of a prediction")?,
                })
            })
            .collect::<Result<_, SensorsError>>()?;
        Ok(Belief {
            read: self.read,
            weights,
            predictions,
        })
    }
}
