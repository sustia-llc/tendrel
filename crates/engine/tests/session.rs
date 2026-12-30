//! `Session`: an `update` with nothing pending; the outcome of `set_table` and `update` against `run` and `run_normalized` with `StaticScheduler` on the changed graph, over `Exact` by `==` and over `f64` by the bits, on the generated trees of the seeds 0 to 199 in two lanes of change; the errors of `set_table`; an `update` whose token is cancelled before it and during it; a drop of the future of an `update` while a job is held; and one `update` on the star with factor 0 changed, on the chain, T3 and `dyadic_chain(6)` with 11 lists of changed factors, and on the 400 generated trees: the count 2 of the jobs that it submits, the count of its rule entries against a hand count of the messages that it computes plus the count of the variables, and on the trees against the message count of `ReactiveScheduler` plus the count of the variables, on the star and the 11 lists the count of the levels of `ReactiveScheduler` against a hand count, and the count 44 of the generated trees where the schedule of `ReactiveScheduler` on the changed graph holds each message of the graph.

#[macro_use]
mod common;
mod fast;

use std::pin::pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::task::{Context, Waker};
use std::time::{Duration, Instant};

use anyhow::Context as _;
use common::{Failures, Gate, LIMIT, Model, block_on, chain, fac, ints, star, t3, var};
use fast::{dyadic_chain, generated_tree, lift};
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_engine::{
    EngineError, Executor, Outcome, ReactiveScheduler, Scheduler, Session, SessionError,
    StaticScheduler, run, run_normalized,
};
use tendrel_graph::{FactorGraph, FactorId, MessageId, levels};
use tendrel_rules::{belief, factor_to_variable, variable_to_factor};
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

/// The changes of `model` in `lane` at `positions`, in their order: each position with the new table of the table of `model` there.
fn changes_at(model: &Model, positions: &[usize], lane: Lane) -> anyhow::Result<Changes> {
    positions
        .iter()
        .map(|&position| {
            let (_, table) = model
                .factors
                .get(position)
                .ok_or_else(|| anyhow::anyhow!("fixture model has no factor {position}"))?;
            Ok((position, changed_table(table, lane)))
        })
        .collect()
}

/// The model `model` with the table of each change of `changes` at its position, and with no hand marginal.
fn changed_model(model: &Model, changes: &Changes) -> anyhow::Result<Model> {
    let mut factors = model.factors.clone();
    for (position, new) in changes {
        let (_, table) = factors
            .get_mut(*position)
            .ok_or_else(|| anyhow::anyhow!("fixture model has no factor {position}"))?;
        table.clone_from(new);
    }
    Ok(Model {
        name: model.name,
        cardinalities: model.cardinalities.clone(),
        factors,
        marginals: vec![],
    })
}

/// The update of the seed `seed` on `model`: the position and the new table of each changed factor, and the model with those tables.
fn update_of(model: &Model, seed: u64, lane: Lane) -> anyhow::Result<(Changes, Model)> {
    let positions = changed_positions(seed, model.factors.len())?;
    let changes = changes_at(model, &positions, lane)?;
    let after = changed_model(model, &changes)?;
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
    let early: anyhow::Result<()> = async {
        for model in [chain(), star(), t3()] {
            let graph = model.graph(Clone::clone)?;
            let token = CancellationToken::new();
            let mut session =
                Session::start(Arc::clone(&executor), (*graph).clone(), token.clone())
                    .await
                    .with_context(|| format!("PR3 {}: the start of the session", model.name))?;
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
                    "PR3 {} submitted() of an update with nothing pending: 1 job of the schedule and the index + 1 job of the levels and the beliefs",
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
        Ok(())
    }
    .await;
    failures.finish_after(early)
}

/// PR7 over `Exact` and PR8 over `f64`: on the seeds 0 to 199, each of `generated_tree(seed, false)` and `generated_tree(seed, true)`, the lanes "plus" and "zero", and `start` and `start_normalized`, the result of `set_table` of each change and `update` equals the static run on the changed graph. Two `Err` results compare by variant and source. Over each carrier, the 800 `start` cases are equal, and of the 800 `start_normalized` cases 700 are equal, 40 have the same error and 60 have an error of the start.
#[tokio::test(flavor = "current_thread")]
async fn pr7_pr8_session_update_equals_static_run() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut exact = [Counts::default(), Counts::default()];
    let mut float = [Counts::default(), Counts::default()];
    let mut exact_mismatches = Vec::new();
    let mut float_mismatches = Vec::new();
    let early: anyhow::Result<()> = async {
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
                            through_session(&executor, &before, &exact_changes, normalized)
                                .await
                                .with_context(|| format!("PR7 {what}: set_table of a change"))?;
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
                            through_session(&executor, &before_f, &float_changes, normalized)
                                .await
                                .with_context(|| format!("PR8 {what}: set_table of a change"))?;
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
        Ok(())
    }
    .await;
    println!("OBS PR7 counts [run, run_normalized]: {exact:?}");
    println!("OBS PR8 counts [run, run_normalized]: {float:?}");
    let mut failures = Failures::default();
    failures.same("PR7 mismatches", &exact_mismatches, &Vec::<String>::new());
    failures.same("PR8 mismatches", &float_mismatches, &Vec::<String>::new());
    if early.is_err() {
        return failures.finish_after(early);
    }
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
    let mut session = Session::start(Arc::clone(&executor), (*graph).clone(), token.clone())
        .await
        .context("PR15: the start of the session on the star")?;
    let f0 = fac(&graph, 0)?;
    let f1 = fac(&graph, 1)?;
    let new_f1 = ints(&[1, 2, 3, 4, 5, 6]);
    session
        .set_table(f1, new_f1.clone())
        .context("PR15: set_table of f1 with 6 entries")?;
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
    let early: anyhow::Result<()> = async {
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
        let expected = direct(&executor, after, false)
            .await
            .context("PR15: the static run on the star with the new table of f1")?;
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
        Ok(())
    }
    .await;
    failures.finish_after(early)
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
    .await
    .context("PR15: the start of the session on the star, before the token of the hook is set")?;
    let f0 = fac(&graph, 0)?;
    let new_f0 = ints(&[5, 6, 7, 8]);
    session
        .set_table(f0, new_f0.iter().map(lift_hook).collect())
        .context("PR15: set_table of f0 before the update that the hook cancels")?;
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
    let early: anyhow::Result<()> = async {
        let mut after_model = star();
        after_model.factors[0].1 = new_f0;
        let after = after_model.graph(lift_hook)?;
        let expected = run(
            Arc::clone(&executor),
            after,
            StaticScheduler,
            CancellationToken::new(),
        )
        .await
        .context("PR15: the static run on the star with the new table of f0, after the cancel")?;
        let observed = session.update(&CancellationToken::new()).await.cloned();
        failures.same(
            "PR15 update with a new token after the cancel equals the static run",
            &observed.map(|outcome| outcome == expected),
            &Ok(true),
        );
        Ok(())
    }
    .await;
    failures.finish_after(early)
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
    ))
    .context("PR15: the start of the session on the star, before the gate is armed")?;
    let f0 = fac(&graph, 0)?;
    session
        .set_table(f0, ints(&[5, 6, 7, 8]).iter().map(lift_hook).collect())
        .context("PR15: set_table of f0 before the update that is dropped")?;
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
    held.context("PR15: the update that is dropped while a job is at the gate")?;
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

/// What one `update` of PR16 gave: the message count of its outcome or its error, the growth of `submitted()` over the call, and the growth of the count of the rule entries over the call.
struct Observed {
    result: Result<usize, EngineError>,
    jobs: usize,
    entries: usize,
}

/// A session of the graph of `model` on the carrier that `lift` gives, then `set_table` of each change of `changes` in order, then one `update`, where the start and the update each end within `LIMIT`. `entries` reads the count of the rule entries of that carrier, and `what` names the case in an error.
async fn observed_update<R: Semiring + 'static>(
    executor: &Arc<Executor>,
    model: &Model,
    changes: &Changes,
    lift: fn(&Exact) -> R,
    entries: fn() -> usize,
    what: &str,
) -> anyhow::Result<Observed> {
    let graph = model.graph(lift)?;
    let token = CancellationToken::new();
    let started = Session::start(Arc::clone(executor), (*graph).clone(), token.clone());
    let mut session = timeout(LIMIT, started)
        .await
        .with_context(|| format!("{what}: the start has no end within {LIMIT:?}"))?
        .map_err(|error| anyhow::anyhow!("{what}: start observed Err({error:?}), expected Ok"))?;
    for (position, table) in changes {
        session
            .set_table(fac(&graph, *position)?, table.iter().map(lift).collect())
            .with_context(|| format!("{what}: set_table of factor {position}"))?;
    }
    let (jobs, rules) = (executor.submitted(), entries());
    let result = timeout(LIMIT, session.update(&token))
        .await
        .with_context(|| format!("{what}: the update has no end within {LIMIT:?}"))?
        .map(Outcome::message_count);
    Ok(Observed {
        result,
        jobs: executor.submitted() - jobs,
        entries: entries() - rules,
    })
}

/// The failed checks of one row over the generated trees: their count, and the text of the first three.
#[derive(Default)]
struct Tally {
    failed: usize,
    first: Vec<String>,
}

impl Tally {
    /// Adds one failed check with the text of `detail` when `holds` is `false`.
    fn check(&mut self, holds: bool, detail: impl FnOnce() -> String) {
        if !holds {
            self.failed += 1;
            if self.first.len() < 3 {
                self.first.push(detail());
            }
        }
    }

    /// Adds to `failures` one mismatch when the count of the failed checks is not 0, and one when the row holds a text.
    fn report(self, failures: &mut Failures, what: &str) {
        failures.same(&format!("{what}: failed checks"), &self.failed, &0);
        failures.same(
            &format!("{what}: first failures"),
            &self.first,
            &Vec::<String>::new(),
        );
    }
}

/// PR16: one `update` of a session on a carrier over `Exact` whose `zero` and `one` each add 1 to a count, on the star with factor 0 changed, on three fixed trees with 11 lists of changed factors in the lane "plus", and on the 400 generated trees with the changes of the seed in the lane "plus". The rows of each update: the message count of its outcome, on the star and the fixed trees; the growth of `submitted()` over it, which is 2, for 1 job of the schedule and the index and 1 job of the levels and the beliefs; and its rule entries, the growth of the count of the carrier over it, which is the count of the messages that it computes plus the count of the variables. Three helper rows on the star pin that one call of `variable_to_factor`, of `factor_to_variable` and of `belief` adds 1 to the count. On the star and the fixed trees, one more row is the count of the levels of `ReactiveScheduler.schedule` on the changed graph with the changed factors, against a hand count. A message is affected when it goes from a changed factor, when it goes to a changed factor from a variable in the scope of no other factor, or when an input of it is affected, and the update computes the affected messages. The level of an affected message is 0 when it has no affected input, and else 1 plus the highest level of its affected inputs. Each hand count of the levels has one longest list of affected messages where each reads the one before, and each hand count of the messages has their list. The star, where factor 0 is on `[1, 0]`, factor 1 on `[2, 1]` and factor 2 on `[1, 3]`, with 12 messages and 4 variables, for `[0]`: 4 levels (`v0→f0`, `f0→v1`, `v1→f1`, `f1→v2`), and 7 messages (`f0→v1`, `f0→v0`, `v0→f0`, `v1→f1`, `v1→f2`, `f1→v2`, `f2→v3`), 7 + 4 = 11 rule entries. The chain, where factor 0 is on `[0, 1]` and factor 1 on `[1, 2]`, with 8 messages and 3 variables: for `[0]`, 4 levels (`v0→f0`, `f0→v1`, `v1→f1`, `f1→v2`), and 5 messages (that list and `f0→v0`), 5 + 3 = 8 rule entries; for `[1]`, 4 levels (`v2→f1`, `f1→v1`, `v1→f0`, `f0→v0`), and 5 messages (that list and `f1→v2`), 5 + 3 = 8; for `[0, 1]`, 4 levels (`v0→f0`, `f0→v1`, `v1→f1`, `f1→v2`), and each of the 8 messages, 8 + 3 = 11. T3, where factor 0 is on `[2, 0, 1]`, factor 1 on `[3, 1]` and factor 2 on `[0]`, with 12 messages and 4 variables: for `[0]`, 4 levels (`v2→f0`, `f0→v1`, `v1→f1`, `f1→v3`), and 7 messages (that list, `f0→v2`, `f0→v0` and `v0→f2`), 7 + 4 = 11; for `[1]`, 5 levels (`v3→f1`, `f1→v1`, `v1→f0`, `f0→v0`, `v0→f2`), and 7 messages (that list, `f1→v3` and `f0→v2`), 7 + 4 = 11; for `[2]`, 5 levels (`f2→v0`, `v0→f0`, `f0→v1`, `v1→f1`, `f1→v3`), and 6 messages (that list and `f0→v2`), 6 + 4 = 10; for `[0, 2]`, 5 levels (the list of `[2]`), and 9 messages (the 12 without `v3→f1`, `f1→v1` and `v1→f0`), 9 + 4 = 13. `dyadic_chain(6)`, where factor `i` is on `[i, i + 1]` for `i` from 0 to 4, with 20 messages and 6 variables: for `[0]`, 10 levels (`v0→f0`, `f0→v1`, `v1→f1`, `f1→v2`, `v2→f2`, `f2→v3`, `v3→f3`, `f3→v4`, `v4→f4`, `f4→v5`), and 11 messages (that list and `f0→v0`), 11 + 6 = 17; for `[1]`, 7 levels (`f1→v2`, `v2→f2`, `f2→v3`, `v3→f3`, `f3→v4`, `v4→f4`, `f4→v5`), and 10 messages (that list, `f1→v1`, `v1→f0` and `f0→v0`), 10 + 6 = 16; for `[2]`, 5 levels (`f2→v3`, `v3→f3`, `f3→v4`, `v4→f4`, `f4→v5`), and 10 messages (that list, `f2→v2`, `v2→f1`, `f1→v1`, `v1→f0` and `f0→v0`), 10 + 6 = 16; for `[1, 3]`, 7 levels (the list of `[1]`), and 14 messages (the 20 without `v0→f0`, `f0→v1`, `v1→f1`, `v5→f4`, `f4→v4` and `v4→f3`), 14 + 6 = 20. On the 400 generated trees, the rule entries are against the message count of `ReactiveScheduler.schedule` on the changed graph with the changed factors plus the count of the variables. That row reads the scheduler for its expected value, and each expected value of the star and of the three fixed trees is a hand count. One more row is the count of the trees where the schedule of `ReactiveScheduler` on the changed graph holds each message of the graph, which is 44, and one line of the output holds that count.
#[tokio::test(flavor = "current_thread")]
async fn pr16_jobs_of_an_update() -> anyhow::Result<()> {
    static ENTRIES: AtomicUsize = AtomicUsize::new(0);

    /// A carrier over `Exact` whose `zero` and `one` each add 1 to the count of the rule entries.
    #[derive(Debug, Clone, PartialEq)]
    struct Counted(Exact);

    impl Semiring for Counted {
        fn zero() -> Self {
            ENTRIES.fetch_add(1, Ordering::SeqCst);
            Self(<Exact as Semiring>::zero())
        }

        fn one() -> Self {
            ENTRIES.fetch_add(1, Ordering::SeqCst);
            Self(<Exact as Semiring>::one())
        }

        fn add(&self, other: &Self) -> Self {
            Self(<Exact as Semiring>::add(&self.0, &other.0))
        }

        fn mul(&self, other: &Self) -> Self {
            Self(<Exact as Semiring>::mul(&self.0, &other.0))
        }
    }

    /// The value `entry` on the carrier `Counted`.
    fn counted(entry: &Exact) -> Counted {
        Counted(entry.clone())
    }

    /// The count of the rule entries.
    fn entries() -> usize {
        ENTRIES.load(Ordering::SeqCst)
    }

    let executor = Arc::new(Executor::with_num_threads(4)?);
    let mut failures = Failures::default();
    let early: anyhow::Result<()> = async {
        let star_graph = star().graph(counted)?;
        let incidence = star_graph.incidence()?;
        let (v1, v2) = (var(&star_graph, 1)?, var(&star_graph, 2)?);
        let (f0, f1) = (fac(&star_graph, 0)?, fac(&star_graph, 1)?);
        let pair: Vec<Counted> = ints(&[2, 3]).iter().map(counted).collect();
        let pair = pair.as_slice();
        let before = entries();
        let message = variable_to_factor(&star_graph, &incidence, v1, f0, &[pair, pair]);
        failures.same(
            "PR16 helper: one variable_to_factor of the star, from variable 1 to factor 0 with 2 inputs: the length of its message, and its calls of zero() and one()",
            &(message.map(|values| values.len()), entries() - before),
            &(Ok(2), 1),
        );
        let before = entries();
        let message = factor_to_variable(&star_graph, f1, v2, &[pair]);
        failures.same(
            "PR16 helper: one factor_to_variable of the star, from factor 1 to variable 2 with 1 input: the length of its message, and its calls of zero() and one()",
            &(message.map(|values| values.len()), entries() - before),
            &(Ok(3), 1),
        );
        let before = entries();
        let marginal = belief(&star_graph, &incidence, v1, &[pair, pair, pair]);
        failures.same(
            "PR16 helper: one belief of the star, of variable 1 with 3 inputs: its length, and its calls of zero() and one()",
            &(marginal.map(|values| values.len()), entries() - before),
            &(Ok(2), 1),
        );
        let plus = |model: Model, positions: &[usize], counts: (usize, usize, usize)| {
            changes_at(&model, positions, Lane::Plus).map(|changes| (model, changes, counts))
        };
        let rows: [(Model, Changes, (usize, usize, usize)); 12] = [
            (star(), vec![(0, ints(&[5, 6, 7, 8]))], (4, 7, 12)),
            plus(chain(), &[0], (4, 5, 8))?,
            plus(chain(), &[1], (4, 5, 8))?,
            plus(chain(), &[0, 1], (4, 8, 8))?,
            plus(t3(), &[0], (4, 7, 12))?,
            plus(t3(), &[1], (5, 7, 12))?,
            plus(t3(), &[2], (5, 6, 12))?,
            plus(t3(), &[0, 2], (5, 9, 12))?,
            plus(dyadic_chain(6), &[0], (10, 11, 20))?,
            plus(dyadic_chain(6), &[1], (7, 10, 20))?,
            plus(dyadic_chain(6), &[2], (5, 10, 20))?,
            plus(dyadic_chain(6), &[1, 3], (7, 14, 20))?,
        ];
        for (model, changes, (levels, computed, messages)) in &rows {
            let positions: Vec<usize> = changes.iter().map(|(position, _)| *position).collect();
            let what = format!("PR16 {}, factors {positions:?} changed", model.name);
            let after = changed_model(model, changes)?.graph(Exact::clone)?;
            let schedule = ReactiveScheduler.schedule(&after, &factor_ids(&after, changes)?);
            let observed =
                observed_update(&executor, model, changes, counted, entries, &what).await?;
            failures.same(
                &format!("{what}: update message count"),
                &observed.result,
                &Ok(*messages),
            );
            failures.same(
                &format!(
                    "{what}: submitted() of the update, 1 job of the schedule and the index + 1 job of the levels and the beliefs"
                ),
                &observed.jobs,
                &2,
            );
            failures.same(
                &format!(
                    "{what}: level count of ReactiveScheduler.schedule on the changed graph with the changed factors"
                ),
                &schedule.as_ref().map(|schedule| schedule.levels().len()),
                &Ok(*levels),
            );
            let variables = model.cardinalities.len();
            failures.same(
                &format!(
                    "{what}: rule entries of the update, {computed} messages that it computes + {variables} variables"
                ),
                &observed.entries,
                &(computed + variables),
            );
        }
        let (mut checked, mut whole) = (0usize, 0usize);
        let (mut jobs, mut rules) = (Tally::default(), Tally::default());
        for zeros in [false, true] {
            for seed in 0..200u64 {
                let model = generated_tree(seed, zeros);
                let (changes, after_model) = update_of(&model, seed, Lane::Plus)?;
                let after = after_model.graph(Exact::clone)?;
                let changed = factor_ids(&after, &changes)?;
                let computed = ReactiveScheduler
                    .schedule(&after, &changed)?
                    .message_count();
                let expected = computed + model.cardinalities.len();
                let edges: usize = model.factors.iter().map(|(scope, _)| scope.len()).sum();
                let what = format!("PR16 {} seed {seed}", model.name);
                let observed =
                    observed_update(&executor, &model, &changes, counted, entries, &what).await?;
                checked += 1;
                if computed == 2 * edges {
                    whole += 1;
                }
                jobs.check(observed.result.is_ok() && observed.jobs == 2, || {
                    format!(
                        "{} seed {seed}: observed {} jobs and the result {:?}, expected 2 jobs and Ok",
                        model.name, observed.jobs, observed.result
                    )
                });
                rules.check(observed.entries == expected, || {
                    format!(
                        "{} seed {seed}: observed {} rule entries, expected {expected}, {computed} messages of ReactiveScheduler.schedule + {} variables, on a graph of {} messages",
                        model.name,
                        observed.entries,
                        model.cardinalities.len(),
                        2 * edges
                    )
                });
            }
        }
        println!(
            "OBS PR16 trees: trees where ReactiveScheduler.schedule on the changed graph holds each message of the graph: {whole} of {checked}"
        );
        failures.same("PR16 trees: count of checks", &checked, &400);
        failures.same(
            "PR16 trees: count of the trees where ReactiveScheduler.schedule on the changed graph holds each message of the graph",
            &whole,
            &44,
        );
        jobs.report(
            &mut failures,
            "PR16 trees: updates that are not Ok or whose submitted() is not 2, for 1 job of the schedule and the index + 1 job of the levels and the beliefs",
        );
        rules.report(
            &mut failures,
            "PR16 trees: updates whose rule entries are not the message count of ReactiveScheduler.schedule on the changed graph + the variables",
        );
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
