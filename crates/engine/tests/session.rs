//! `Session`: an `update` with nothing pending; the outcome of `set_table` and `update` against `run` and `run_normalized` with `StaticScheduler` on the changed graph, over `Exact` by `==` and over `f64` by the bits, on the generated trees of the seeds 0 to 199 in two lanes of change; the errors of `set_table`; an `update` whose token is cancelled before it and during it; a drop of the future of an `update` while a job is held; and the count of the jobs that an `update` submits, on the star with factor 0 changed and on the chain, T3 and `dyadic_chain(6)` with 11 lists of changed factors, each against a hand count of the levels of the reactive schedule, and on the 400 generated trees against the count of the levels of `ReactiveScheduler`.

#[macro_use]
mod common;
mod fast;

use std::pin::pin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};
use std::task::{Context, Waker};
use std::time::{Duration, Instant};

use anyhow::Context as _;
use common::{Failures, Gate, LIMIT, Model, block_on, chain, fac, ints, star, t3};
use fast::{dyadic_chain, generated_tree, lift};
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{
    EngineError, Executor, Outcome, ReactiveScheduler, Scheduler, Session, SessionError,
    StaticScheduler, run, run_normalized,
};
use tendrel_graph::{FactorGraph, FactorId, MessageId, levels};
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// The change of the table entries of a changed factor.
#[derive(Debug, Clone, Copy)]
enum Lane {
    /// Each entry gets `+ 1`, by `Semiring::add` with `one()`.
    Plus,
    /// Each entry at an even index becomes `zero()`.
    Zero,
}

/// The positions of the changed factors of the seed `seed` on a graph of `count` factors: the distinct values `(7 * seed + 3 * j) mod count` for `j` below `1 + seed mod 3`, in the order of `j`.
fn changed_positions(seed: u64, count: usize) -> anyhow::Result<Vec<usize>> {
    let modulus = u64::try_from(count)?;
    anyhow::ensure!(modulus > 0, "fixture graph of seed {seed} has no factor");
    let mut positions = Vec::new();
    for j in 0..(1 + seed % 3) {
        let position = usize::try_from((7 * seed + 3 * j) % modulus)?;
        if !positions.contains(&position) {
            positions.push(position);
        }
    }
    Ok(positions)
}

/// The new table of `table` in `lane`.
fn changed_table(table: &[Exact], lane: Lane) -> Vec<Exact> {
    match lane {
        Lane::Plus => table
            .iter()
            .map(|entry| entry.add(&<Exact as Semiring>::one()))
            .collect(),
        Lane::Zero => table
            .iter()
            .enumerate()
            .map(|(index, entry)| {
                if index % 2 == 0 {
                    <Exact as Semiring>::zero()
                } else {
                    entry.clone()
                }
            })
            .collect(),
    }
}

/// The position and the new table of each changed factor.
type Changes = Vec<(usize, Vec<Exact>)>;

/// The update of the seed `seed` on `model`: the position and the new table of each changed factor, and the model with those tables.
fn update_of(model: &Model, seed: u64, lane: Lane) -> anyhow::Result<(Changes, Model)> {
    let positions = changed_positions(seed, model.factors.len())?;
    let mut factors = model.factors.clone();
    let mut changes = Vec::with_capacity(positions.len());
    for position in positions {
        let (_, table) = factors
            .get_mut(position)
            .ok_or_else(|| anyhow::anyhow!("fixture model has no factor {position}"))?;
        let new = changed_table(table, lane);
        table.clone_from(&new);
        changes.push((position, new));
    }
    let after = Model {
        name: model.name,
        cardinalities: model.cardinalities.clone(),
        factors,
        marginals: vec![],
    };
    Ok((changes, after))
}

/// The run of `graph` with `StaticScheduler`: `run_normalized` with `normalized`, and `run` in other cases.
async fn direct<P: ProbCarrier + 'static>(
    executor: &Arc<Executor>,
    graph: Arc<FactorGraph<P>>,
    normalized: bool,
) -> Result<Outcome<P>, EngineError> {
    let token = CancellationToken::new();
    if normalized {
        run_normalized(Arc::clone(executor), graph, StaticScheduler, token).await
    } else {
        run(Arc::clone(executor), graph, StaticScheduler, token).await
    }
}

/// What one session case gave: the error of the start, or the result of `update` after `set_table` of each change, with the list `pending()` after it.
type Through<P> = Result<(Result<Outcome<P>, EngineError>, Vec<FactorId>), EngineError>;

/// A session of `before` (`start_normalized` with `normalized`, `start` in other cases), then `set_table` of each change in order, then one `update`.
async fn through_session<P: ProbCarrier + 'static>(
    executor: &Arc<Executor>,
    before: &FactorGraph<P>,
    changes: &[(FactorId, Vec<P>)],
    normalized: bool,
) -> anyhow::Result<Through<P>> {
    let token = CancellationToken::new();
    let started = if normalized {
        Session::start_normalized(Arc::clone(executor), before.clone(), token.clone()).await
    } else {
        Session::start(Arc::clone(executor), before.clone(), token.clone()).await
    };
    let mut session = match started {
        Ok(session) => session,
        Err(error) => return Ok(Err(error)),
    };
    for (factor, table) in changes {
        session.set_table(*factor, table.clone())?;
    }
    let result = session.update(&token).await.cloned();
    Ok(Ok((result, session.pending().to_vec())))
}

/// Each message of `levels(graph)`, in level order.
fn messages<R>(graph: &FactorGraph<R>) -> anyhow::Result<Vec<MessageId>> {
    Ok(levels(graph)?.levels().iter().flatten().copied().collect())
}

/// The bits of `outcome` over `f64`: the count of its messages, the bits of each entry of each message of `ids` (`None` for a message with no value), and the bits of each entry of each belief.
type Bits = (usize, Vec<Option<Vec<u64>>>, Vec<Vec<u64>>);

fn bits(outcome: &Outcome<f64>, ids: &[MessageId]) -> Bits {
    let store = ids
        .iter()
        .map(|&id| {
            outcome
                .message(id)
                .map(|entries| entries.iter().map(|entry| entry.to_bits()).collect())
        })
        .collect();
    let beliefs = outcome
        .beliefs()
        .iter()
        .map(|belief| belief.iter().map(|entry| entry.to_bits()).collect())
        .collect();
    (outcome.message_count(), store, beliefs)
}

/// Whether two errors have one variant and, for `Rule`, one source; the job of a `Rule` is not compared.
fn same_error(found: &EngineError, wanted: &EngineError) -> bool {
    match (found, wanted) {
        (EngineError::Rule { source: x, .. }, EngineError::Rule { source: y, .. }) => x == y,
        _ => found == wanted,
    }
}

/// The counts of the cases of PR7 or PR8: both `Ok` and equal, both `Err` with one variant and source, of those the ones with another job, and a start that returned an error.
#[derive(Debug, Default, PartialEq)]
struct Counts {
    equal: usize,
    same_err: usize,
    other_job: usize,
    start_err: usize,
}

/// Adds the case `what` to `counts` and each mismatch to `mismatches`. `observed` is the session result and `expected` the static run on the changed graph, and `equal` compares two `Ok` outcomes. After an `Ok` update, `pending()` must be empty, and after an `Err` it must be `changed`. A start error is a mismatch unless `normalized`.
fn record<P>(
    what: &str,
    observed: Through<P>,
    expected: &Result<Outcome<P>, EngineError>,
    (changed, normalized): (&[FactorId], bool),
    equal: impl Fn(&Outcome<P>, &Outcome<P>) -> bool,
    counts: &mut Counts,
    mismatches: &mut Vec<String>,
) {
    let (result, pending) = match observed {
        Ok(pair) => pair,
        Err(error) => {
            counts.start_err += 1;
            if !normalized {
                mismatches.push(format!("{what}: start returned {error:?}"));
            }
            return;
        }
    };
    match (&result, expected) {
        (Ok(found), Ok(wanted)) => {
            if equal(found, wanted) {
                counts.equal += 1;
            } else {
                mismatches.push(format!("{what}: the outcome differs from the static run"));
            }
            if !pending.is_empty() {
                mismatches.push(format!(
                    "{what}: pending() after Ok is {pending:?}, expected []"
                ));
            }
        }
        (Err(found), Err(wanted)) => {
            if same_error(found, wanted) {
                counts.same_err += 1;
                if found != wanted {
                    counts.other_job += 1;
                }
            } else {
                mismatches.push(format!(
                    "{what}: update is Err({found:?}), static run is Err({wanted:?})"
                ));
            }
            if pending != changed {
                mismatches.push(format!(
                    "{what}: pending() after Err is {pending:?}, expected {changed:?}"
                ));
            }
        }
        (found, wanted) => mismatches.push(format!(
            "{what}: update is {}, static run is {}",
            found
                .as_ref()
                .map_or_else(|error| format!("Err({error:?})"), |_| "Ok".to_owned()),
            wanted
                .as_ref()
                .map_or_else(|error| format!("Err({error:?})"), |_| "Ok".to_owned()),
        )),
    }
}

/// The sorted list of the identifiers of the changes.
fn sorted_ids(changes: &[(FactorId, Vec<impl Clone>)]) -> Vec<FactorId> {
    let mut ids: Vec<FactorId> = changes.iter().map(|(factor, _)| *factor).collect();
    ids.sort_unstable();
    ids.dedup();
    ids
}

/// PR3: an `update` with nothing pending returns the outcome of the start, and `pending()` stays empty, on the chain, the star and T3.
#[tokio::test(flavor = "current_thread")]
async fn pr3_update_with_nothing_pending() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let mut failures = Failures::default();
    for model in [chain(), star(), t3()] {
        let graph = model.graph(Clone::clone)?;
        let token = CancellationToken::new();
        let mut session =
            Session::start(Arc::clone(&executor), (*graph).clone(), token.clone()).await?;
        let before = session.outcome().clone();
        let start = executor.submitted();
        let after = session.update(&token).await.cloned();
        failures.same(
            &format!(
                "PR3 {} update with nothing pending equals the start outcome",
                model.name
            ),
            &after.as_ref().map(|outcome| outcome == &before),
            &Ok(true),
        );
        failures.same(
            &format!(
                "PR3 {} submitted() of an update with nothing pending: 1 job of the schedule and the index + 0 levels + 1 job of the beliefs",
                model.name
            ),
            &(executor.submitted() - start),
            &2,
        );
        failures.same(
            &format!("PR3 {} pending() after the update", model.name),
            &session.pending().to_vec(),
            &Vec::new(),
        );
    }
    failures.finish()
}

/// PR7 over `Exact` and PR8 over `f64`: on the seeds 0 to 199, each of `generated_tree(seed, false)` and `generated_tree(seed, true)`, the lanes "plus" and "zero", and `start` and `start_normalized`, the result of `set_table` of each change and `update` equals the static run on the changed graph. Two `Err` results compare by variant and source. Over each carrier, the 800 `start` cases are equal, and of the 800 `start_normalized` cases 700 are equal, 40 have the same error and 60 have an error of the start.
#[tokio::test(flavor = "current_thread")]
async fn pr7_pr8_session_update_equals_static_run() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut exact = [Counts::default(), Counts::default()];
    let mut float = [Counts::default(), Counts::default()];
    let mut exact_mismatches = Vec::new();
    let mut float_mismatches = Vec::new();
    for seed in 0..200u64 {
        for zeros in [false, true] {
            let model = generated_tree(seed, zeros);
            for lane in [Lane::Plus, Lane::Zero] {
                let (changes, after_model) = update_of(&model, seed, lane)?;
                let before = model.graph(Clone::clone)?;
                let after = after_model.graph(Clone::clone)?;
                let before_f = model.graph(lift)?;
                let after_f = after_model.graph(lift)?;
                let mut exact_changes = Vec::new();
                let mut float_changes = Vec::new();
                for (position, table) in &changes {
                    let factor = fac(&before, *position)?;
                    float_changes.push((factor, table.iter().map(lift).collect::<Vec<f64>>()));
                    exact_changes.push((factor, table.clone()));
                }
                let changed = sorted_ids(&exact_changes);
                let ids = messages(&after_f)?;
                for (slot, normalized) in [false, true].into_iter().enumerate() {
                    let what = format!(
                        "seed {seed} {} {lane:?} normalized {normalized}",
                        model.name
                    );
                    let observed =
                        through_session(&executor, &before, &exact_changes, normalized).await?;
                    let expected = direct(&executor, Arc::clone(&after), normalized).await;
                    record(
                        &format!("PR7 {what}"),
                        observed,
                        &expected,
                        (&changed, normalized),
                        |found, wanted| found == wanted,
                        &mut exact[slot],
                        &mut exact_mismatches,
                    );
                    let observed =
                        through_session(&executor, &before_f, &float_changes, normalized).await?;
                    let expected = direct(&executor, Arc::clone(&after_f), normalized).await;
                    record(
                        &format!("PR8 {what}"),
                        observed,
                        &expected,
                        (&changed, normalized),
                        |found, wanted| bits(found, &ids) == bits(wanted, &ids),
                        &mut float[slot],
                        &mut float_mismatches,
                    );
                }
            }
        }
    }
    println!("OBS PR7 counts [run, run_normalized]: {exact:?}");
    println!("OBS PR8 counts [run, run_normalized]: {float:?}");
    let mut failures = Failures::default();
    failures.same("PR7 mismatches", &exact_mismatches, &Vec::<String>::new());
    failures.same("PR8 mismatches", &float_mismatches, &Vec::<String>::new());
    failures.same(
        "PR7 count of the `run` cases with equal outcomes",
        &exact[0].equal,
        &800,
    );
    failures.same(
        "PR8 count of the `run` cases with equal outcomes",
        &float[0].equal,
        &800,
    );
    for (row, counts) in [("PR7", &exact[1]), ("PR8", &float[1])] {
        failures.same(
            &format!("{row} counts of the `run_normalized` cases: equal, same error, start error"),
            &(counts.equal, counts.same_err, counts.start_err),
            &(700, 40, 60),
        );
    }
    failures.finish()
}

/// PR15: `set_table` with a wrong length and with an unknown factor returns its error and changes nothing; an `update` with a token cancelled before it returns `Cancelled` and changes nothing; an `update` with a new token then gives the static run on the changed graph and empties `pending()`.
#[tokio::test(flavor = "current_thread")]
async fn pr15_errors_change_nothing() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let model = star();
    let graph = model.graph(Clone::clone)?;
    let token = CancellationToken::new();
    let mut session =
        Session::start(Arc::clone(&executor), (*graph).clone(), token.clone()).await?;
    let f0 = fac(&graph, 0)?;
    let f1 = fac(&graph, 1)?;
    let new_f1 = ints(&[1, 2, 3, 4, 5, 6]);
    session.set_table(f1, new_f1.clone())?;
    let state = |session: &Session<Exact>| {
        (
            session.graph().clone(),
            session.outcome().clone(),
            session.pending().to_vec(),
        )
    };
    let snapshot = state(&session);
    let mut failures = Failures::default();
    failures.same(
        "PR15 pending() after set_table of f1",
        &snapshot.2,
        &vec![f1],
    );
    failures.same(
        "PR15 set_table of f0 with 3 entries",
        &session.set_table(f0, ints(&[1, 2, 3])),
        &Err(SessionError::TableLength {
            factor: 0,
            expected: 4,
            found: 3,
        }),
    );
    failures.same(
        "PR15 state after set_table with a wrong length is unchanged",
        &(state(&session) == snapshot),
        &true,
    );
    let four = FactorGraph::<Exact>::new(vec![], vec![(vec![], ints(&[1])); 4])?;
    let f3 = fac(&four, 3)?;
    failures.same(
        "PR15 set_table of factor 3 on the star",
        &session.set_table(f3, ints(&[1])),
        &Err(SessionError::UnknownFactor { factor: 3 }),
    );
    failures.same(
        "PR15 state after set_table of an unknown factor is unchanged",
        &(state(&session) == snapshot),
        &true,
    );
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    failures.same(
        "PR15 update with a cancelled token",
        &session.update(&cancelled).await.map(Outcome::message_count),
        &Err(EngineError::Cancelled),
    );
    failures.same(
        "PR15 state after the cancelled update is unchanged",
        &(state(&session) == snapshot),
        &true,
    );
    let mut after_model = star();
    after_model.factors[1].1 = new_f1;
    let after = after_model.graph(Clone::clone)?;
    let expected = direct(&executor, after, false).await?;
    let observed = session.update(&CancellationToken::new()).await.cloned();
    failures.same(
        "PR15 update with a new token equals the static run on the changed graph",
        &observed.map(|outcome| outcome == expected),
        &Ok(true),
    );
    failures.same(
        "PR15 pending() after the update",
        &session.pending().to_vec(),
        &Vec::new(),
    );
    failures.finish()
}

/// PR15: a token cancelled by the `mul` of a job of the first level of an `update` gives `Cancelled`, and the outcome, the graph and `pending()` stay as before the update. A later `update` with a new token gives the static run on the changed graph.
#[tokio::test(flavor = "current_thread")]
async fn pr15_cancel_during_update_changes_nothing() -> anyhow::Result<()> {
    static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
    carrier_with_mul_hook!(CancelOnMul, {
        if let Some(token) = TOKEN.get() {
            token.cancel();
        }
    });
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let lift_hook = |entry: &Exact| CancelOnMul(entry.clone());
    let graph = star().graph(lift_hook)?;
    let mut session = Session::start(
        Arc::clone(&executor),
        (*graph).clone(),
        CancellationToken::new(),
    )
    .await?;
    let f0 = fac(&graph, 0)?;
    let new_f0 = ints(&[5, 6, 7, 8]);
    session.set_table(f0, new_f0.iter().map(lift_hook).collect())?;
    let before = (
        session.graph().clone(),
        session.outcome().clone(),
        session.pending().to_vec(),
    );
    let token = CancellationToken::new();
    anyhow::ensure!(
        TOKEN.set(token.clone()).is_ok(),
        "fixture: the token of the test was set before"
    );
    let mut failures = Failures::default();
    failures.same(
        "PR15 update whose job cancels the token",
        &session.update(&token).await.map(Outcome::message_count),
        &Err(EngineError::Cancelled),
    );
    failures.same(
        "PR15 token cancelled by the hook",
        &token.is_cancelled(),
        &true,
    );
    failures.same(
        "PR15 pending() after the cancelled update",
        &session.pending().to_vec(),
        &vec![f0],
    );
    failures.same(
        "PR15 graph after the cancelled update is unchanged",
        &(session.graph() == &before.0),
        &true,
    );
    failures.same(
        "PR15 outcome after the cancelled update is unchanged",
        &(session.outcome() == &before.1),
        &true,
    );
    let mut after_model = star();
    after_model.factors[0].1 = new_f0;
    let after = after_model.graph(lift_hook)?;
    let expected = run(
        Arc::clone(&executor),
        after,
        StaticScheduler,
        CancellationToken::new(),
    )
    .await?;
    let observed = session.update(&CancellationToken::new()).await.cloned();
    failures.same(
        "PR15 update with a new token after the cancel equals the static run",
        &observed.map(|outcome| outcome == expected),
        &Ok(true),
    );
    failures.finish()
}

/// PR15: a drop of the future of an `update` while a job of a level is held at a gate in `mul` leaves the graph, the outcome and `pending()` as before the call.
#[test]
fn pr15_drop_during_update_changes_nothing() -> anyhow::Result<()> {
    static GATE: Gate = Gate::new();
    static ARMED: AtomicBool = AtomicBool::new(false);
    carrier_with_mul_hook!(GateOnMul, {
        if ARMED.load(Ordering::SeqCst) {
            GATE.pass();
        }
    });
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let lift_hook = |entry: &Exact| GateOnMul(entry.clone());
    let graph = star().graph(lift_hook)?;
    let mut session = block_on(Session::start(
        Arc::clone(&executor),
        (*graph).clone(),
        CancellationToken::new(),
    ))?;
    let f0 = fac(&graph, 0)?;
    session.set_table(f0, ints(&[5, 6, 7, 8]).iter().map(lift_hook).collect())?;
    let before = (
        session.graph().clone(),
        session.outcome().clone(),
        session.pending().to_vec(),
    );
    ARMED.store(true, Ordering::SeqCst);
    let token = CancellationToken::new();
    let held = {
        let mut update = pin!(session.update(&token));
        let mut context = Context::from_waker(Waker::noop());
        let deadline = Instant::now() + LIMIT;
        loop {
            if update.as_mut().poll(&mut context).is_ready() {
                break Err(anyhow::anyhow!(
                    "the update returned before a job was held at the gate"
                ));
            }
            if GATE
                .highest_after_wait_within(1, Duration::from_millis(10))
                .is_ok()
            {
                break Ok(());
            }
            if Instant::now() >= deadline {
                break Err(anyhow::anyhow!(
                    "no job was held at the gate after {LIMIT:?}"
                ));
            }
        }
    };
    ARMED.store(false, Ordering::SeqCst);
    GATE.open();
    held?;
    let mut failures = Failures::default();
    failures.same(
        "PR15 pending() after the drop of the update",
        &session.pending().to_vec(),
        &before.2,
    );
    failures.same(
        "PR15 graph after the drop of the update is unchanged",
        &(session.graph() == &before.0),
        &true,
    );
    failures.same(
        "PR15 outcome after the drop of the update is unchanged",
        &(session.outcome() == &before.1),
        &true,
    );
    failures.finish()
}

/// PR16: the jobs that an `update` submits, and the message count of its outcome. The jobs are 1 job of the schedule and the index, 1 job for each level of the reactive schedule and 1 job of the beliefs. The level of an affected message is 0 when it has no affected input, and else 1 plus the highest level of its affected inputs. On the star with factor 0 changed: 4 levels. On three fixed trees, for each list of changed factors in the lane "plus", the hand count of the levels, with one longest list of affected messages where each reads the one before. The chain, where factor 0 is on `[0, 1]` and factor 1 on `[1, 2]`, with 8 messages: 4 levels for `[0]` (`v0→f0`, `f0→v1`, `v1→f1`, `f1→v2`), 4 for `[1]` (`v2→f1`, `f1→v1`, `v1→f0`, `f0→v0`) and 4 for `[0, 1]` (`v0→f0`, `f0→v1`, `v1→f1`, `f1→v2`). T3, where factor 0 is on `[2, 0, 1]`, factor 1 on `[3, 1]` and factor 2 on `[0]`, with 12 messages: 4 levels for `[0]` (`v2→f0`, `f0→v1`, `v1→f1`, `f1→v3`), 5 for `[1]` (`v3→f1`, `f1→v1`, `v1→f0`, `f0→v0`, `v0→f2`), 5 for `[2]` (`f2→v0`, `v0→f0`, `f0→v1`, `v1→f1`, `f1→v3`) and 5 for `[0, 2]` (the same list). `dyadic_chain(6)`, where factor `i` is on `[i, i + 1]` for `i` from 0 to 4, with 20 messages: 10 levels for `[0]` (`v0→f0`, `f0→v1`, `v1→f1`, `f1→v2`, `v2→f2`, `f2→v3`, `v3→f3`, `f3→v4`, `v4→f4`, `f4→v5`), 7 for `[1]` (`f1→v2`, `v2→f2`, `f2→v3`, `v3→f3`, `f3→v4`, `v4→f4`, `f4→v5`), 5 for `[2]` (`f2→v3`, `v3→f3`, `f3→v4`, `v4→f4`, `f4→v5`) and 7 for `[1, 3]` (the list of `[1]`). On the 400 generated trees with the changes of the seed in the lane "plus": the job count of the `update` against the count of the levels of `ReactiveScheduler.schedule` on the changed graph + 2. This part reads the scheduler for its expected value, and the hand rows on the star and on the three fixed trees do not.
#[tokio::test(flavor = "current_thread")]
async fn pr16_jobs_of_an_update() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let star_graph = star().graph(Exact::clone)?;
        let token = CancellationToken::new();
        let mut session =
            Session::start(Arc::clone(&executor), (*star_graph).clone(), token.clone()).await?;
        session.set_table(fac(&star_graph, 0)?, ints(&[5, 6, 7, 8]))?;
        let start = executor.submitted();
        let result = session.update(&token).await.map(Outcome::message_count);
        let observed = executor.submitted() - start;
        failures.same(
            "PR16 star, factor 0 changed: update message count",
            &result,
            &Ok(12),
        );
        failures.same(
            "PR16 star, factor 0 changed: submitted() of the update, 1 job of the schedule and the index + 4 levels of the reactive schedule + 1 job of the beliefs",
            &observed,
            &6,
        );
        let rows: [(Model, &[usize], usize, usize); 11] = [
            (chain(), &[0], 4, 8),
            (chain(), &[1], 4, 8),
            (chain(), &[0, 1], 4, 8),
            (t3(), &[0], 4, 12),
            (t3(), &[1], 5, 12),
            (t3(), &[2], 5, 12),
            (t3(), &[0, 2], 5, 12),
            (dyadic_chain(6), &[0], 10, 20),
            (dyadic_chain(6), &[1], 7, 20),
            (dyadic_chain(6), &[2], 5, 20),
            (dyadic_chain(6), &[1, 3], 7, 20),
        ];
        for (model, positions, levels, messages) in &rows {
            let what = format!("PR16 {}, factors {positions:?} changed", model.name);
            let graph = model.graph(Exact::clone)?;
            let token = CancellationToken::new();
            let started = Session::start(Arc::clone(&executor), (*graph).clone(), token.clone());
            let mut session = timeout(LIMIT, started)
                .await
                .with_context(|| format!("{what}: the start has no end within {LIMIT:?}"))?
                .map_err(|error| {
                    anyhow::anyhow!("{what}: start observed Err({error:?}), expected Ok")
                })?;
            for &position in *positions {
                let (_, table) = model.factors.get(position).ok_or_else(|| {
                    anyhow::anyhow!("{what}: the fixture has no factor {position}")
                })?;
                session.set_table(fac(&graph, position)?, changed_table(table, Lane::Plus))?;
            }
            let start = executor.submitted();
            let result = timeout(LIMIT, session.update(&token))
                .await
                .with_context(|| format!("{what}: the update has no end within {LIMIT:?}"))?
                .map(Outcome::message_count);
            let observed = executor.submitted() - start;
            failures.same(
                &format!("{what}: update message count"),
                &result,
                &Ok(*messages),
            );
            failures.same(
                &format!(
                    "{what}: submitted() of the update, 1 job of the schedule and the index + {levels} levels of the reactive schedule + 1 job of the beliefs"
                ),
                &observed,
                &(levels + 2),
            );
        }
        let (mut checked, mut failed, mut first) = (0usize, 0usize, Vec::new());
        for zeros in [false, true] {
            for seed in 0..200u64 {
                let model = generated_tree(seed, zeros);
                let (changes, after_model) = update_of(&model, seed, Lane::Plus)?;
                let before = model.graph(Exact::clone)?;
                let after = after_model.graph(Exact::clone)?;
                let changed = factor_ids(&after, &changes)?;
                let expected = ReactiveScheduler
                    .schedule(&after, &changed)?
                    .levels()
                    .len()
                    + 2;
                let token = CancellationToken::new();
                let mut session =
                    Session::start(Arc::clone(&executor), (*before).clone(), token.clone())
                        .await?;
                for (position, table) in &changes {
                    session.set_table(fac(&before, *position)?, table.clone())?;
                }
                let start = executor.submitted();
                let ok = session.update(&token).await.is_ok();
                let observed = executor.submitted() - start;
                checked += 1;
                if !(ok && observed == expected) {
                    failed += 1;
                    if first.len() < 3 {
                        first.push(format!(
                            "{} seed {seed}: observed {observed} jobs, Ok {ok}, expected {expected}",
                            model.name
                        ));
                    }
                }
            }
        }
        failures.same("PR16 trees: count of checks", &checked, &400);
        failures.same(
            "PR16 trees: updates whose jobs are not levels + 2",
            &failed,
            &0,
        );
        failures.same("PR16 trees: first failures", &first, &Vec::<String>::new());
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

/// The identifiers of the factors of `graph` at the positions of `changes`, sorted with no repeat.
fn factor_ids<R>(graph: &FactorGraph<R>, changes: &Changes) -> anyhow::Result<Vec<FactorId>> {
    let mut ids = changes
        .iter()
        .map(|(position, _)| fac(graph, *position))
        .collect::<anyhow::Result<Vec<_>>>()?;
    ids.sort_unstable();
    ids.dedup();
    Ok(ids)
}
