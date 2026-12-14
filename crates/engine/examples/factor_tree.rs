//! One run of the engine on the factor graph of Kschischang, Frey and Loeliger 2001, Example 1, equation (2), Fig. 1: five variables of cardinality 2 and five factors with tables over `Exact`. The example prints the levels of the schedule, the belief of each variable and the count of the pool calls of the run. It returns an error when the count of the levels is not that of `LEVELS`, when the count of the entries of a level is not the count of its distinct messages, when the set of the messages of a level is not the set of `LEVELS`, when the count of the messages of the run is not `MESSAGES`, when the count of the beliefs is not that of `MARGINALS`, when a belief is not the marginal of `MARGINALS` or not the brute-force marginal of its variable, and when the count of the pool calls is not `POOL_CALLS`.

use std::collections::BTreeSet;
use std::sync::Arc;

use anyhow::{Context, ensure};
use tendrel_core::Exact;
use tendrel_engine::{Executor, StaticScheduler, run};
use tendrel_graph::{FactorGraph, levels};
use tendrel_rules::brute_force_marginal;
use tokio_util::sync::CancellationToken;

/// The cardinality of each variable. Position `i` holds the variable `x_{i+1}` of the paper.
const CARDINALITIES: [usize; 5] = [2; 5];

/// The scope and the table of each factor, in the order `f_A`, `f_B`, `f_C`, `f_D`, `f_E` of the paper. A table is in row-major order of its scope. With `a`, `b`, `c`, `d`, `e` for the values of the variables at the positions 0 to 4, the entries are `1 + a`, `1 + 2b`, `1 + a + 2b + 4c`, `1 + c + 2d` and `1 + 2c + e`.
const FACTORS: [(&[usize], &[i64]); 5] = [
    (&[0], &[1, 2]),
    (&[1], &[1, 3]),
    (&[0, 1, 2], &[1, 5, 3, 7, 2, 6, 4, 8]),
    (&[2, 3], &[1, 3, 2, 4]),
    (&[2, 4], &[1, 2, 3, 4]),
];

/// The expected levels of the schedule: the text of each message of each level.
const LEVELS: [&[&str]; 5] = [
    &["f0→v0", "f1→v1", "v3→f3", "v4→f4"],
    &["v0→f2", "v1→f2", "f3→v2", "f4→v2"],
    &["f2→v2", "v2→f2"],
    &["f2→v0", "f2→v1", "v2→f3", "v2→f4"],
    &["v0→f0", "v1→f1", "f3→v3", "f4→v4"],
];

/// The expected marginal of each variable, not normalised.
const MARGINALS: [[i64; 2]; 5] = [
    [1212, 2856],
    [774, 3294],
    [456, 3612],
    [1318, 2750],
    [1700, 2368],
];

/// The expected count of the messages of the run: 2 for each of the 9 pairs of a factor and a variable of its scope.
const MESSAGES: usize = 18;

/// The expected count of the pool calls of the run: 1 job for the schedule and the index, 1 job for each of the 5 levels and 1 job for the beliefs.
const POOL_CALLS: usize = LEVELS.len() + 2;

/// The integers `values` as `Exact` values.
fn exact(values: &[i64]) -> Vec<Exact> {
    values
        .iter()
        .map(|&value| Exact::from_integer(value.into()))
        .collect()
}

/// The text of `entries`: the text of each entry, with `, ` between two entries, in brackets.
fn show(entries: &[Exact]) -> String {
    let texts: Vec<String> = entries.iter().map(ToString::to_string).collect();
    format!("[{}]", texts.join(", "))
}

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    let factors = FACTORS
        .iter()
        .map(|&(scope, table)| (scope.to_vec(), exact(table)))
        .collect();
    let graph = Arc::new(
        FactorGraph::new(CARDINALITIES.to_vec(), factors).context("the build of the graph")?,
    );

    let schedule = levels(&graph).context("the levels")?;
    for (number, level) in schedule.levels().iter().enumerate() {
        let texts: Vec<String> = level.iter().map(ToString::to_string).collect();
        println!("level {number}: {}", texts.join(" "));
    }
    ensure!(
        schedule.levels().len() == LEVELS.len(),
        "the count of the levels: observed {}, expected {}",
        schedule.levels().len(),
        LEVELS.len()
    );
    for (number, (level, expected)) in schedule.levels().iter().zip(LEVELS).enumerate() {
        let texts: Vec<String> = level.iter().map(ToString::to_string).collect();
        let observed: BTreeSet<String> = texts.iter().cloned().collect();
        let expected: BTreeSet<String> = expected.iter().map(|&text| text.to_owned()).collect();
        ensure!(
            texts.len() == observed.len(),
            "the entries of level {number}: {} entries, {} distinct, in {texts:?}",
            texts.len(),
            observed.len()
        );
        ensure!(
            observed == expected,
            "the messages of level {number}: observed {observed:?}, expected {expected:?}"
        );
    }

    let executor = Arc::new(Executor::new().context("the build of the executor")?);
    let outcome = run(
        Arc::clone(&executor),
        Arc::clone(&graph),
        StaticScheduler,
        CancellationToken::new(),
    )
    .await
    .context("the run")?;

    let beliefs = outcome.beliefs();
    for (position, belief) in beliefs.iter().enumerate() {
        println!("belief of variable {position}: {}", show(belief));
    }
    ensure!(
        outcome.message_count() == MESSAGES,
        "the count of the messages of the run: observed {}, expected {MESSAGES}",
        outcome.message_count()
    );
    ensure!(
        beliefs.len() == MARGINALS.len(),
        "the count of the beliefs: observed {}, expected {}",
        beliefs.len(),
        MARGINALS.len()
    );
    for ((variable, belief), marginal) in graph.variables().zip(beliefs).zip(MARGINALS) {
        let position = variable.index();
        let expected = exact(&marginal);
        ensure!(
            *belief == expected,
            "the belief of variable {position} against the hand marginal: observed {}, expected {}",
            show(belief),
            show(&expected)
        );
        let brute_force = brute_force_marginal(&graph, variable)
            .with_context(|| format!("the brute-force marginal of variable {position}"))?;
        ensure!(
            *belief == brute_force,
            "the belief of variable {position} against the brute-force marginal: observed {}, expected {}",
            show(belief),
            show(&brute_force)
        );
    }

    let pool_calls = executor.submitted();
    println!("pool calls: {pool_calls}");
    ensure!(
        pool_calls == POOL_CALLS,
        "the count of the pool calls of the run: observed {pool_calls}, expected {POOL_CALLS}"
    );
    Ok(())
}
