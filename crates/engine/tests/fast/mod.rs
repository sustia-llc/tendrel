//! The helpers that the test targets of the `f64` carrier share: the lift of an `Exact` value to `f64` and the exact value of an `f64`, the comparison of an `f64` value with an `Exact` value within a count of rounded operations, that count for each belief of a tree, the generator `SplitMix64`, the generated trees and chains, two chains whose `f64` run underflows, and a pair of variables whose run has a message with the sum 0. Each fixture is a `Model` with no hand marginal.

#![allow(
    dead_code,
    reason = "each test target that includes this file uses a part of it"
)]

use std::collections::BTreeMap;

use num_traits::ToPrimitive;
use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, MessageId, levels};

use crate::common::{Model, q};

/// The `f64` value nearest to `x`, from `to_f64` of `x`. When `to_f64` is `None`, it panics with a text that starts with `lift:` and holds the text of `x`.
pub fn lift(x: &Exact) -> f64 {
    x.to_f64()
        .unwrap_or_else(|| panic!("lift: `to_f64` of {x} is `None`"))
}

/// The exact value of `x`, or `None` when `x` is a NaN or an infinity.
pub fn to_exact(x: f64) -> Option<Exact> {
    Exact::from_float(x)
}

/// Whether `fast` is finite and the distance between its exact value and `exact` is at most `exact * bound / 2^52`. Both sides are `Exact` values. With `exact` of 0 the result is `true` only for a `fast` of zero, and with a negative `exact` it is `false`.
pub fn within(fast: f64, exact: &Exact, bound: u64) -> bool {
    let Some(found) = to_exact(fast) else {
        return false;
    };
    let distance = if &found >= exact {
        &found - exact
    } else {
        exact - &found
    };
    let scale = Exact::new(bound.into(), (1u64 << 52).into());
    distance <= exact * scale
}

/// The count `E` of the belief of each variable of `graph`, in the order of the variable positions, where `graph` is a tree. The counts follow `levels(graph)`, with the inputs in the `Ok(Some(_))` of `FactorGraph::inputs` and of `FactorGraph::belief_inputs`. A message from a variable with `k` inputs has the sum of the counts of its inputs plus `k + extra`. A message from a factor to a variable of cardinality `c`, where the scope has `a` variables and the table has `T` entries, has the sum of the counts of its inputs plus `a + T / c + extra`. A belief with `k` inputs has the sum of the counts of its inputs plus `k`. It is `Err` when `graph` is no tree, when `levels`, `FactorGraph::inputs` or `FactorGraph::belief_inputs` returns an `Err`, when a variable of a scope has the cardinality 0, and when a sum overflows `u64`.
pub fn error_exponents<R>(graph: &FactorGraph<R>, extra: u64) -> anyhow::Result<Vec<u64>> {
    let schedule = levels(graph)?;
    let overflow = || anyhow::anyhow!("a count of rounded operations overflows u64");
    let mut held: BTreeMap<MessageId, u64> = BTreeMap::new();
    for level in schedule.levels() {
        for &message in level {
            let inputs = graph
                .inputs(message)?
                .ok_or_else(|| anyhow::anyhow!("the graph has no message {message}"))?;
            let mut count = extra;
            for input in &inputs {
                let of_input = held.get(input).ok_or_else(|| {
                    anyhow::anyhow!("{message} reads {input}, which no level before it holds")
                })?;
                count = count.checked_add(*of_input).ok_or_else(overflow)?;
            }
            let own = match message {
                MessageId::VariableToFactor { .. } => inputs.len(),
                MessageId::FactorToVariable { factor, variable } => {
                    let (scope, table) = graph
                        .factor(factor)
                        .ok_or_else(|| anyhow::anyhow!("the graph has no factor of {message}"))?;
                    let cardinality = graph
                        .cardinalities()
                        .get(variable.index())
                        .ok_or_else(|| anyhow::anyhow!("the graph has no variable of {message}"))?;
                    let terms = table.len().checked_div(*cardinality).ok_or_else(|| {
                        anyhow::anyhow!("the variable of {message} has the cardinality 0")
                    })?;
                    scope.len() + terms
                }
            };
            count = count
                .checked_add(u64::try_from(own)?)
                .ok_or_else(overflow)?;
            held.insert(message, count);
        }
    }
    let mut out = Vec::with_capacity(graph.cardinalities().len());
    for variable in graph.variables() {
        let inputs = graph
            .belief_inputs(variable)?
            .ok_or_else(|| anyhow::anyhow!("the graph has no variable {}", variable.index()))?;
        let mut count = u64::try_from(inputs.len())?;
        for input in &inputs {
            let of_input = held.get(input).ok_or_else(|| {
                anyhow::anyhow!(
                    "the belief of variable {} reads {input}, which no level holds",
                    variable.index()
                )
            })?;
            count = count.checked_add(*of_input).ok_or_else(overflow)?;
        }
        out.push(count);
    }
    Ok(out)
}

/// The generator SplitMix64 with a `u64` state.
#[derive(Debug, Clone)]
pub struct SplitMix64(u64);

impl SplitMix64 {
    /// The generator whose start state is `seed`.
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    /// Adds `0x9E3779B97F4A7C15` to the state with wrapping, and returns the mix of the new state.
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// The next value modulo `modulus`, which is not 0.
    fn below(&mut self, modulus: u8) -> u8 {
        u8::try_from(self.next() % u64::from(modulus))
            .expect("invariant: a remainder by a `u8` value is below 256")
    }
}

/// `count` table entries in order. Each entry is `a / b`, from two draws in this order: `a` is `1 + next % 9`, or `next % 4` with `zeros`, and `b` is `1 + next % 9`.
fn entries(generator: &mut SplitMix64, count: usize, zeros: bool) -> Vec<Exact> {
    (0..count)
        .map(|_| {
            let a = if zeros {
                generator.below(4)
            } else {
                1 + generator.below(9)
            };
            let b = 1 + generator.below(9);
            q(a.into(), b.into())
        })
        .collect()
}

/// The tree of the seed `seed`, with the name `family T`, or `family Z` with `zeros`. The draws are in this order. The count `n` of the variables is `2 + next % 7`. The cardinality of each variable in order is `2 + next % 2`. Then `i` starts at 1, and while `i < n`: `p` is `next % i` and `w` is `next % 4`. When `w` is 0 and `i + 1 < n`, a factor has the scope `[p, i, i + 1]` and `i` grows by 2. In other cases a factor has the scope `[p, i]` and `i` grows by 1. The entries of the factor follow, as `entries` draws them. Then for each variable `v` in order: when `next % 2` is 0, one more factor has the scope `[v]`, and its entries follow.
pub fn generated_tree(seed: u64, zeros: bool) -> Model {
    let mut generator = SplitMix64::new(seed);
    let n = usize::from(2 + generator.below(7));
    let cardinalities: Vec<usize> = (0..n)
        .map(|_| usize::from(2 + generator.below(2)))
        .collect();
    let mut factors = Vec::new();
    let mut i: u8 = 1;
    while usize::from(i) < n {
        let p = usize::from(generator.below(i));
        let w = generator.below(4);
        let at = usize::from(i);
        let scope = if w == 0 && at + 1 < n {
            i += 2;
            vec![p, at, at + 1]
        } else {
            i += 1;
            vec![p, at]
        };
        let size = scope.iter().map(|&v| cardinalities[v]).product();
        let table = entries(&mut generator, size, zeros);
        factors.push((scope, table));
    }
    for (v, &cardinality) in cardinalities.iter().enumerate() {
        if generator.next().is_multiple_of(2) {
            let table = entries(&mut generator, cardinality, zeros);
            factors.push((vec![v], table));
        }
    }
    Model {
        name: if zeros { "family Z" } else { "family T" },
        cardinalities,
        factors,
        marginals: vec![],
    }
}

/// The chain of `n` variables of cardinality 2 with the name `family K`, from the seed `n`: for `i` from 0 to `n - 2` in order, a factor on `[i, i + 1]` whose four entries are those of `entries` with no zero.
pub fn generated_chain(n: usize) -> Model {
    let seed = u64::try_from(n).expect("invariant: a count of variables fits `u64`");
    let mut generator = SplitMix64::new(seed);
    let factors = (1..n)
        .map(|i| (vec![i - 1, i], entries(&mut generator, 4, false)))
        .collect();
    Model {
        name: "family K",
        cardinalities: vec![2; n],
        factors,
        marginals: vec![],
    }
}

/// The chain of `n` variables of cardinality 2 with the name `dyadic_chain`: for `i` from 0 to `n - 2`, a factor on `[i, i + 1]` with the table `[1/4, 1/4, 1/4, 1/4]`.
pub fn dyadic_chain(n: usize) -> Model {
    let factors = (1..n).map(|i| (vec![i - 1, i], vec![q(1, 4); 4])).collect();
    Model {
        name: "dyadic_chain",
        cardinalities: vec![2; n],
        factors,
        marginals: vec![],
    }
}

/// The chain of `n` variables of cardinality 2 with the name `skewed_chain`: factor 0 has the scope `[0]` and the table `[1/8, 3/8]`, and for `i` from 1 to `n - 1`, factor `i` has the scope `[i - 1, i]` and the table `[1/4, 0, 0, 1/4]`.
pub fn skewed_chain(n: usize) -> Model {
    let mut factors = vec![(vec![0], vec![q(1, 8), q(3, 8)])];
    factors.extend((1..n).map(|i| (vec![i - 1, i], vec![q(1, 4), q(0, 1), q(0, 1), q(1, 4)])));
    Model {
        name: "skewed_chain",
        cardinalities: vec![2; n],
        factors,
        marginals: vec![],
    }
}

/// Two variables of cardinality 2 with the name `zero_pair`: factor 0 has the scope `[0, 1]` and the table `[1, 2, 0, 0]`, and factor 1 has the scope `[0]` and the table `[0, 1]`.
pub fn zero_pair() -> Model {
    Model {
        name: "zero_pair",
        cardinalities: vec![2, 2],
        factors: vec![
            (vec![0, 1], vec![q(1, 1), q(2, 1), q(0, 1), q(0, 1)]),
            (vec![0], vec![q(0, 1), q(1, 1)]),
        ],
        marginals: vec![],
    }
}
