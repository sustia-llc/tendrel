//! The fixtures of the witness tests: the star, the pair, the chain and the indicator chain over `Exact`, and the report that collects the mismatches of one test.

use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, FactorId, VarId};
use tendrel_rules::RulesError;

pub fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn show(values: &[Exact]) -> String {
    let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
    format!("[{}]", parts.join(", "))
}

fn show_result(observed: &Result<Vec<Exact>, RulesError>) -> String {
    match observed {
        Ok(values) => format!("Ok({})", show(values)),
        Err(error) => format!("Err({error:?})"),
    }
}

/// The mismatches of one test. `finish` fails the test with each of them.
#[derive(Default)]
pub struct Report {
    failures: Vec<String>,
}

impl Report {
    pub fn value(
        &mut self,
        what: &str,
        observed: &Result<Vec<Exact>, RulesError>,
        expected: &[Exact],
    ) {
        let equal = matches!(observed, Ok(values) if values.as_slice() == expected);
        if !equal {
            self.failures.push(format!(
                "{what}: observed {}, expected Ok({})",
                show_result(observed),
                show(expected)
            ));
        }
    }

    pub fn finish(self) {
        assert!(
            self.failures.is_empty(),
            "{} mismatch(es):\n{}",
            self.failures.len(),
            self.failures.join("\n")
        );
    }
}

pub fn var<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<VarId> {
    graph
        .variables()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {index}"))
}

pub fn fac<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<FactorId> {
    graph
        .factors()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor {index}"))
}

/// Four variables with the cardinalities `[2, 2, 3, 2]` and three factors, each on variable 1 and one other variable. Variable 0 is in the scope of factor 0 only.
pub fn star() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 3, 2],
        vec![
            (vec![1, 0], vec![q(1, 1), q(2, 1), q(3, 1), q(4, 1)]),
            (
                vec![2, 1],
                vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7), q(5, 1), q(6, 1)],
            ),
            (vec![1, 3], vec![q(7, 1), q(1, 4), q(2, 3), q(11, 1)]),
        ],
    )?)
}

/// Two variables with the cardinalities `[2, 3]` and one factor on `[0, 1]`.
pub fn pair() -> anyhow::Result<FactorGraph<Exact>> {
    let table = vec![q(1, 2), q(1, 3), q(1, 5), q(2, 1), q(3, 1), q(5, 1)];
    Ok(FactorGraph::new(vec![2, 3], vec![(vec![0, 1], table)])?)
}

/// Three variables of cardinality 2, factor 0 on `[0, 1]` and factor 1 on `[1, 2]`.
pub fn chain() -> anyhow::Result<FactorGraph<Exact>> {
    let first = vec![q(1, 1), q(2, 1), q(3, 1), q(4, 1)];
    let second = vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7)];
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], first), (vec![1, 2], second)],
    )?)
}

/// The chain with the table `[1, 0, 0, 1]` at each factor: an entry is 1 when its two variables have one value, and 0 in other cases.
pub fn indicator_chain() -> anyhow::Result<FactorGraph<Exact>> {
    let indicator = vec![q(1, 1), q(0, 1), q(0, 1), q(1, 1)];
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![(vec![0, 1], indicator.clone()), (vec![1, 2], indicator)],
    )?)
}
