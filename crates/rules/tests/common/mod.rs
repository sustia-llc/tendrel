//! The helpers that the test targets `messages` and `formalization_lean` share: `Exact` values, the identifiers of a fixture graph, the star, and the report that collects the mismatches of one test.

use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, FactorId, GraphError, VarId};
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

/// The mismatches of one test. `finish` fails the test with each of them. A report that is dropped with no `finish` call fails the test, except while the thread panics.
#[derive(Default)]
pub struct Report {
    failures: Vec<String>,
    finished: bool,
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

    #[allow(
        dead_code,
        reason = "one of the two test targets that include this file calls no `error`"
    )]
    pub fn error(
        &mut self,
        what: &str,
        observed: &Result<Vec<Exact>, RulesError>,
        expected: &RulesError,
    ) {
        if observed.as_ref() != Err(expected) {
            self.failures.push(format!(
                "{what}: observed {}, expected Err({expected:?})",
                show_result(observed)
            ));
        }
    }

    #[allow(
        dead_code,
        reason = "one of the two test targets that include this file calls no `built`"
    )]
    pub fn built<R>(&mut self, what: &str, observed: &Result<FactorGraph<R>, GraphError>) {
        if let Err(error) = observed {
            self.failures
                .push(format!("{what}: observed Err({error:?}), expected Ok"));
        }
    }

    pub fn finish(mut self) {
        self.finished = true;
        assert!(
            self.failures.is_empty(),
            "{} mismatch(es):\n{}",
            self.failures.len(),
            self.failures.join("\n")
        );
    }
}

impl Drop for Report {
    fn drop(&mut self) {
        assert!(
            self.finished || std::thread::panicking(),
            "a Report was dropped with no finish() call, with {} mismatch(es):\n{}",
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
