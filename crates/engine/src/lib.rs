//! The async engine of the inference engine: an executor on a rayon thread pool, the trait `Scheduler` with the static scheduler, the run of a factor graph by a schedule with the index `Incidence` of the graph from a job of the pool, the run `run_normalized`, where each job returns `normalize` of the result of its rule, and an engine that spawns runs on a tokio runtime and shuts them down.

use std::any::Any;
use std::collections::BTreeMap;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use tendrel_core::{ProbCarrier, Semiring};
use tendrel_graph::{
    FactorGraph, FactorId, Incidence, MessageId, Schedule, ScheduleError, VarId, levels,
};
use tendrel_rules::{RulesError, belief, factor_to_variable, normalize, variable_to_factor};
use thiserror::Error;
use tokio::task::JoinHandle;
use tokio_rayon::{AsyncThreadPool, rayon};
use tokio_util::sync::CancellationToken;
use tokio_util::task::TaskTracker;

/// The reason for which `Executor::new` or `Executor::with_num_threads` builds no executor.
#[derive(Debug, Error)]
pub enum ExecutorError {
    /// rayon did not build the thread pool.
    #[error("rayon did not build the thread pool")]
    Build(#[from] rayon::ThreadPoolBuildError),
}

/// A rayon thread pool whose threads have the names `tendrel-exec-{i}`, with the count of the jobs that `submit` gave to it.
#[derive(Debug)]
pub struct Executor {
    pool: rayon::ThreadPool,
    submitted: AtomicUsize,
}

impl Executor {
    /// Builds an executor with the default thread count of rayon and a count of 0, or returns `Build` when rayon does not build the pool.
    pub fn new() -> Result<Self, ExecutorError> {
        Self::build(rayon::ThreadPoolBuilder::new())
    }

    /// Builds an executor with `num_threads` threads and a count of 0, or returns `Build` when rayon does not build the pool. With `num_threads` of 0, the pool has the default thread count of rayon.
    pub fn with_num_threads(num_threads: usize) -> Result<Self, ExecutorError> {
        Self::build(rayon::ThreadPoolBuilder::new().num_threads(num_threads))
    }

    fn build(builder: rayon::ThreadPoolBuilder) -> Result<Self, ExecutorError> {
        let pool = builder
            .thread_name(|index| format!("tendrel-exec-{index}"))
            .build()?;
        Ok(Self {
            pool,
            submitted: AtomicUsize::new(0),
        })
    }

    /// Adds 1 to the count and gives `job` to the pool, both before it returns. The future that it returns resolves to the value of `job`. A panic of `job` resumes on the thread that polls the future.
    pub fn submit<F, T>(&self, job: F) -> impl Future<Output = T> + Send + 'static
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        self.submitted.fetch_add(1, Ordering::SeqCst);
        self.pool.spawn_async(job)
    }

    /// Calls `submit` with `job` at its first poll, and resolves to the value of `job`. A panic of `job` resumes on the thread that polls the future.
    pub async fn run<F, T>(&self, job: F) -> T
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        self.submit(job).await
    }

    /// The count of the `submit` calls on this executor since its build.
    pub fn submitted(&self) -> usize {
        self.submitted.load(Ordering::SeqCst)
    }
}

/// A job of a run that calls a rule: the job of a message, which calls `variable_to_factor` or `factor_to_variable`, or the job of the belief of a variable, which calls `belief`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Job {
    /// The job of this message.
    Message(MessageId),
    /// The job of the belief of this variable.
    Belief(VarId),
}

impl fmt::Display for Job {
    /// Writes `the message {id}` with the text of the identifier for the job of a message, and `the belief of variable {position}` for the job of a belief.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Message(message) => write!(f, "the message {message}"),
            Self::Belief(variable) => write!(f, "the belief of variable {}", variable.index()),
        }
    }
}

/// The reason for which `run`, `run_normalized` or `run_schedule` returns no outcome.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EngineError {
    /// The scheduler of `run` or of `run_normalized` returned this error, or `is_tree()` of the index of the graph of `run_schedule` is `false`.
    #[error("the run has no schedule for the graph")]
    Schedule(#[from] ScheduleError),
    /// `Incidence::inputs` of the index of the graph returns `None` for `message`, a message of the schedule.
    #[error("the graph has no message {message}")]
    UnknownMessage { message: MessageId },
    /// At the level of `needed_by`, the store holds no value for `missing`, an input of `needed_by`.
    #[error("the message {needed_by} reads {missing}, which no level before it holds")]
    MissingInput {
        needed_by: MessageId,
        missing: MessageId,
    },
    /// After the last level, the store holds no value for `missing`, an input of the belief of `variable`.
    #[error("the belief of variable {} reads {missing}, which no level holds", .variable.index())]
    MissingBeliefInput { variable: VarId, missing: MessageId },
    /// A check of the run found the token cancelled, or a job of a level or of the beliefs found the token cancelled at its start, where no job of that level or of the beliefs panicked or returned an error.
    #[error("the run was cancelled")]
    Cancelled,
    /// The rule of `job` returned `source`, or `normalize` returned it in that job of `run_normalized`. `job` is the first job in list order with an error, among the jobs of its level or of the beliefs, and no job among them panicked.
    #[error("a rule returned an error in the job of {job}")]
    Rule {
        job: Job,
        #[source]
        source: RulesError,
    },
}

mod sealed {
    pub trait Sealed {}
}

/// A source of a schedule for a factor graph. Its supertrait `Sealed` is in a private module of this crate.
pub trait Scheduler: sealed::Sealed {
    /// A schedule for `graph`, with a list `changed` of factors of the graph.
    fn schedule<R>(
        &self,
        graph: &FactorGraph<R>,
        changed: &[FactorId],
    ) -> Result<Schedule, ScheduleError>;
}

/// The scheduler that returns `levels(graph)`. It does not read `changed`.
#[derive(Debug, Clone, Copy, Default)]
pub struct StaticScheduler;

impl sealed::Sealed for StaticScheduler {}

impl Scheduler for StaticScheduler {
    fn schedule<R>(
        &self,
        graph: &FactorGraph<R>,
        _changed: &[FactorId],
    ) -> Result<Schedule, ScheduleError> {
        levels(graph)
    }
}

/// The value that the store of a run holds for one message.
type Slot<R> = Arc<[R]>;

/// The result of one run: the entries of each message that the run computed, and one belief for each variable of the graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome<R> {
    store: BTreeMap<MessageId, Slot<R>>,
    beliefs: Vec<Vec<R>>,
}

impl<R> Outcome<R> {
    /// One belief for each variable of the graph, in the order of the variable positions. In an outcome of `run` or of `run_schedule`, the belief of a variable is the value of `belief` on the stored messages that `FactorGraph::belief_inputs` names for it: entry `x` is the product of entry `x` of each of them. In an outcome of `run_normalized`, it is `normalize` of that value.
    pub fn beliefs(&self) -> &[Vec<R>] {
        &self.beliefs
    }

    /// The entries of the message `id`, or `None` when the run computed no message `id`.
    pub fn message(&self, id: MessageId) -> Option<&[R]> {
        self.store.get(&id).map(|slot| &**slot)
    }

    /// The count of the distinct messages that the run computed.
    pub fn message_count(&self) -> usize {
        self.store.len()
    }
}

/// One run of `graph` with the schedule of `scheduler`, on the pool of `executor`. The steps, in order: when `token` is cancelled, it returns `Cancelled`. It submits one job and awaits it. The job calls `scheduler.schedule` with `graph` and a list of each factor of `graph`, and after an `Ok` it calls `graph.incidence()`. An `Err` of the scheduler returns as `Schedule`. Then it does the steps of `run_schedule` after the first three, with the schedule and the index of the job. A drop of the future before its end leaves the jobs that it submitted on the pool.
pub async fn run<R, S>(
    executor: Arc<Executor>,
    graph: Arc<FactorGraph<R>>,
    scheduler: S,
    token: CancellationToken,
) -> Result<Outcome<R>, EngineError>
where
    R: Semiring + 'static,
    S: Scheduler + Send + 'static,
{
    run_with(executor, graph, scheduler, token, Ok).await
}

/// One run of `graph` with the schedule of `scheduler`, on the pool of `executor`, where each job returns `normalize` of the result of its rule. It does the steps of `run`, with one change in the job of a message and in the job of a belief: after an `Ok` of `variable_to_factor`, of `factor_to_variable` or of `belief`, the job calls `normalize` on the entries, and the result of `normalize` is the result of the job. The store holds the result of `normalize` for each message, and each belief of the outcome is a result of `normalize`. An `Err` of `normalize` returns as `Rule` with that job, as an `Err` of a rule does. `normalize` returns `ZeroSum` when the sum of the entries of a message or of a belief is `P::zero()`, and when `div_checked` returns `None` for an entry.
pub async fn run_normalized<P, S>(
    executor: Arc<Executor>,
    graph: Arc<FactorGraph<P>>,
    scheduler: S,
    token: CancellationToken,
) -> Result<Outcome<P>, EngineError>
where
    P: ProbCarrier + 'static,
    S: Scheduler + Send + 'static,
{
    run_with(executor, graph, scheduler, token, |entries| {
        normalize(&entries)
    })
    .await
}

/// What a job does with the `Ok` entries of its rule: the result is the result of the job.
type Finish<R> = fn(Vec<R>) -> Result<Vec<R>, RulesError>;

/// The steps of `run`, where each job of a message and of a belief returns `finish` of the `Ok` entries of its rule.
async fn run_with<R, S>(
    executor: Arc<Executor>,
    graph: Arc<FactorGraph<R>>,
    scheduler: S,
    token: CancellationToken,
    finish: Finish<R>,
) -> Result<Outcome<R>, EngineError>
where
    R: Semiring + 'static,
    S: Scheduler + Send + 'static,
{
    if token.is_cancelled() {
        return Err(EngineError::Cancelled);
    }
    let job_graph = Arc::clone(&graph);
    let (schedule, incidence) = executor
        .submit(move || {
            let changed: Vec<FactorId> = job_graph.factors().collect();
            scheduler
                .schedule(&job_graph, &changed)
                .map(|schedule| (schedule, job_graph.incidence()))
        })
        .await?;
    run_levels(&executor, &graph, incidence, &schedule, &token, finish).await
}

/// One run of `graph` with `schedule`, on the pool of `executor`. The steps, in order: when `token` is cancelled, it returns `Cancelled`. It submits one job that calls `graph.incidence()`, and awaits it. When `is_tree()` of that index is `false`, it returns `Schedule(NotATree)`. The store starts with no value. For each level in order: when `token` is cancelled, it returns `Cancelled`. For each message of the level in list order, it reads from the store the value of each message that `Incidence::inputs` of the index gives, where `None` from `inputs` returns `UnknownMessage` and the first input with no value returns `MissingInput`. It submits one job for each message of the level in list order. A job reads a clone of `token` at its start: when the token is cancelled, the job calls no rule, and in other cases it calls `variable_to_factor` with the index or `factor_to_variable`. It awaits each job of the level in list order, and it goes on only after each one ended. Then, when a rule panicked, it resumes the panic of the first such job in list order. Else, when a rule returned an `Err`, it returns `Rule` with the first such job in list order. Else, when a job called no rule, it returns `Cancelled`. Else it writes the value of each message of the level to the store. After the last level: when `token` is cancelled, it returns `Cancelled`. For each variable in the order of the positions, it reads from the store the value of each message that `Incidence::belief_inputs` of the index gives, and the first input with no value returns `MissingBeliefInput`. It submits one job for each variable in the order of the positions, which reads the token as the job of a message does and calls `belief` with the index. It awaits each of these jobs, and then it resumes a panic, returns `Rule` or returns `Cancelled` as a level does. Each read of a level is before the first submit of that level, and each read of a belief is before the first submit of a belief. A drop of the future before its end leaves the jobs that it submitted on the pool.
pub async fn run_schedule<R>(
    executor: Arc<Executor>,
    graph: Arc<FactorGraph<R>>,
    schedule: Schedule,
    token: CancellationToken,
) -> Result<Outcome<R>, EngineError>
where
    R: Semiring + 'static,
{
    if token.is_cancelled() {
        return Err(EngineError::Cancelled);
    }
    let job_graph = Arc::clone(&graph);
    let incidence = executor.submit(move || job_graph.incidence()).await;
    if !incidence.is_tree() {
        return Err(EngineError::Schedule(ScheduleError::NotATree));
    }
    run_levels(&executor, &graph, incidence, &schedule, &token, Ok).await
}

/// How one job of a level or of the beliefs ended: `Err` with the payload when its rule panicked, `Ok(None)` when it found the token cancelled and called no rule, and `Ok(Some(_))` with the result of its rule in other cases.
type Ended<T> = std::thread::Result<Option<Result<T, RulesError>>>;

/// Submits one job to `executor`. The job reads a clone of `token`: when the token is cancelled, it calls nothing, and in other cases it calls `rule` and catches a panic of it. The future resolves to the way in which the job ended.
fn submit_rule<F, T>(
    executor: &Executor,
    token: &CancellationToken,
    rule: F,
) -> impl Future<Output = Ended<T>> + Send + 'static
where
    F: FnOnce() -> Result<T, RulesError> + Send + 'static,
    T: Send + 'static,
{
    let token = token.clone();
    executor.submit(move || {
        catch_unwind(AssertUnwindSafe(|| {
            if token.is_cancelled() {
                None
            } else {
                Some(rule())
            }
        }))
    })
}

/// Awaits each future of `jobs` in list order. After each one resolved: when a rule panicked, it resumes the panic of the first such job in list order. Else, when a rule returned an `Err`, it returns `Rule` with the first such job in list order. Else, when a job called no rule, it returns `Cancelled`. Else it returns the value of each job in list order.
async fn drain<F, T>(jobs: Vec<(Job, F)>) -> Result<Vec<T>, EngineError>
where
    F: Future<Output = Ended<T>>,
{
    let mut ended = Vec::with_capacity(jobs.len());
    for (job, future) in jobs {
        ended.push((job, future.await));
    }
    let mut values = Vec::with_capacity(ended.len());
    let mut panic: Option<Box<dyn Any + Send>> = None;
    let mut error: Option<EngineError> = None;
    let mut cancelled = false;
    for (job, end) in ended {
        match end {
            Err(payload) => {
                panic.get_or_insert(payload);
            }
            Ok(None) => cancelled = true,
            Ok(Some(Err(source))) => {
                error.get_or_insert(EngineError::Rule { job, source });
            }
            Ok(Some(Ok(value))) => values.push(value),
        }
    }
    if let Some(payload) = panic {
        resume_unwind(payload);
    }
    if let Some(error) = error {
        return Err(error);
    }
    if cancelled {
        return Err(EngineError::Cancelled);
    }
    Ok(values)
}

/// The steps of `run_schedule` after its first three, where `incidence` is the value of `graph.incidence()`, and where each job of a message and of a belief returns `finish` of the `Ok` entries of its rule.
async fn run_levels<R>(
    executor: &Executor,
    graph: &Arc<FactorGraph<R>>,
    incidence: Incidence,
    schedule: &Schedule,
    token: &CancellationToken,
    finish: Finish<R>,
) -> Result<Outcome<R>, EngineError>
where
    R: Semiring + 'static,
{
    let incidence = Arc::new(incidence);
    let mut store: BTreeMap<MessageId, Slot<R>> = BTreeMap::new();
    for level in schedule.levels() {
        if token.is_cancelled() {
            return Err(EngineError::Cancelled);
        }
        let mut read = Vec::with_capacity(level.len());
        for &message in level {
            let ids = incidence
                .inputs(graph, message)
                .ok_or(EngineError::UnknownMessage { message })?;
            let mut inputs: Vec<Slot<R>> = Vec::with_capacity(ids.len());
            for missing in ids {
                let slot = store.get(&missing).ok_or(EngineError::MissingInput {
                    needed_by: message,
                    missing,
                })?;
                inputs.push(Arc::clone(slot));
            }
            read.push((message, inputs));
        }
        let mut jobs = Vec::with_capacity(read.len());
        for (message, inputs) in read {
            let job_graph = Arc::clone(graph);
            let job_incidence = Arc::clone(&incidence);
            let job = submit_rule(executor, token, move || {
                let incoming: Vec<&[R]> = inputs.iter().map(|slot| &**slot).collect();
                match message {
                    MessageId::VariableToFactor { variable, factor } => {
                        variable_to_factor(&job_graph, &job_incidence, variable, factor, &incoming)
                    }
                    MessageId::FactorToVariable { factor, variable } => {
                        factor_to_variable(&job_graph, factor, variable, &incoming)
                    }
                }
                .and_then(finish)
            });
            jobs.push((Job::Message(message), job));
        }
        let computed = drain(jobs).await?;
        for (&message, entries) in level.iter().zip(computed) {
            store.insert(message, Slot::from(entries));
        }
    }
    if token.is_cancelled() {
        return Err(EngineError::Cancelled);
    }
    let mut read = Vec::with_capacity(graph.cardinalities().len());
    for variable in graph.variables() {
        let ids = incidence
            .belief_inputs(variable)
            .expect("invariant: the index is of this graph, which gave the variable");
        let mut inputs: Vec<Slot<R>> = Vec::with_capacity(ids.len());
        for missing in ids {
            let slot = store
                .get(&missing)
                .ok_or(EngineError::MissingBeliefInput { variable, missing })?;
            inputs.push(Arc::clone(slot));
        }
        read.push((variable, inputs));
    }
    let mut jobs = Vec::with_capacity(read.len());
    for (variable, inputs) in read {
        let job_graph = Arc::clone(graph);
        let job_incidence = Arc::clone(&incidence);
        let job = submit_rule(executor, token, move || {
            let incoming: Vec<&[R]> = inputs.iter().map(|slot| &**slot).collect();
            belief(&job_graph, &job_incidence, variable, &incoming).and_then(finish)
        });
        jobs.push((Job::Belief(variable), job));
    }
    let beliefs = drain(jobs).await?;
    Ok(Outcome { store, beliefs })
}

/// An executor, a cancellation token, and a tracker of the tasks that `spawn_run` and `spawn_run_normalized` spawned. A drop of an engine does not cancel its token and does not end its runs.
#[derive(Debug)]
pub struct Engine {
    executor: Arc<Executor>,
    token: CancellationToken,
    tracker: TaskTracker,
}

impl Engine {
    /// An engine on `executor` with a token from `CancellationToken::new()` and with no task.
    pub fn new(executor: Arc<Executor>) -> Self {
        Self {
            executor,
            token: CancellationToken::new(),
            tracker: TaskTracker::new(),
        }
    }

    /// An engine on `executor` with the token `parent.child_token()` and with no task.
    pub fn with_parent(executor: Arc<Executor>, parent: &CancellationToken) -> Self {
        Self {
            executor,
            token: parent.child_token(),
            tracker: TaskTracker::new(),
        }
    }

    /// The token of the engine.
    pub fn cancellation_token(&self) -> &CancellationToken {
        &self.token
    }

    /// The executor of the engine.
    pub fn executor(&self) -> &Arc<Executor> {
        &self.executor
    }

    /// Spawns `run` of `graph` with `scheduler` as a task of the tracker, on the tokio runtime of the calling thread, with the executor of the engine and a clone of its token. The handle that it returns holds the result of the run, and the panic of the run when a rule panicked. It panics when the calling thread has no tokio runtime.
    #[must_use = "the handle holds the result and the panic of the run"]
    pub fn spawn_run<R, S>(
        &self,
        graph: Arc<FactorGraph<R>>,
        scheduler: S,
    ) -> JoinHandle<Result<Outcome<R>, EngineError>>
    where
        R: Semiring + 'static,
        S: Scheduler + Send + 'static,
    {
        self.tracker.spawn(run(
            Arc::clone(&self.executor),
            graph,
            scheduler,
            self.token.clone(),
        ))
    }

    /// Spawns `run_normalized` of `graph` with `scheduler` as a task of the tracker, on the tokio runtime of the calling thread, with the executor of the engine and a clone of its token. The handle that it returns holds the result of the run, and the panic of the run when a rule panicked. It panics when the calling thread has no tokio runtime.
    #[must_use = "the handle holds the result and the panic of the run"]
    pub fn spawn_run_normalized<P, S>(
        &self,
        graph: Arc<FactorGraph<P>>,
        scheduler: S,
    ) -> JoinHandle<Result<Outcome<P>, EngineError>>
    where
        P: ProbCarrier + 'static,
        S: Scheduler + Send + 'static,
    {
        self.tracker.spawn(run_normalized(
            Arc::clone(&self.executor),
            graph,
            scheduler,
            self.token.clone(),
        ))
    }

    /// The count of the tasks of the tracker that have not ended: the runs that `spawn_run` and `spawn_run_normalized` spawned and whose futures were not dropped.
    pub fn running(&self) -> usize {
        self.tracker.len()
    }

    /// Whether the tracker is closed. It is `true` from the first poll of `shutdown` on.
    pub fn is_closed(&self) -> bool {
        self.tracker.is_closed()
    }

    /// Cancels the token of the engine, closes the tracker, and waits until each task of the tracker ended. A task whose run is polled to its end ends after each job that the run submitted ended. A task that is aborted leaves the jobs that its run submitted on the pool.
    pub async fn shutdown(&self) {
        self.token.cancel();
        self.tracker.close();
        self.tracker.wait().await;
    }
}

#[cfg(test)]
mod tests {
    //! The private `drain` on lists of jobs of beliefs whose futures are ready, from one poll with a waker that does nothing: an error after a value, two errors, a panic after an error, a job that called no rule between two values, and three values.

    use std::any::Any;
    use std::future::{Ready, ready};
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::pin::pin;
    use std::task::{Context, Poll, Waker};

    use tendrel_graph::{FactorGraph, VarId};
    use tendrel_rules::RulesError;

    use super::{Ended, EngineError, Job, drain};

    /// What one poll of `drain` gave: the value of the future, the text of the payload of a panic, or a pending future.
    #[derive(Debug, PartialEq)]
    enum Polled {
        Value(Result<Vec<u8>, EngineError>),
        Panic(String),
        Pending,
    }

    /// One poll of `drain` on `jobs`, with a waker that does nothing. The payload of a panic gives its text when it is a `&str` or a `String`, and a fixed note in other cases.
    fn poll_drain(jobs: Vec<(Job, Ready<Ended<u8>>)>) -> Polled {
        let mut context = Context::from_waker(Waker::noop());
        let caught = catch_unwind(AssertUnwindSafe(|| {
            let mut future = pin!(drain(jobs));
            future.as_mut().poll(&mut context)
        }));
        match caught {
            Ok(Poll::Ready(value)) => Polled::Value(value),
            Ok(Poll::Pending) => Polled::Pending,
            Err(payload) => {
                if let Some(text) = payload.downcast_ref::<&str>() {
                    Polled::Panic((*text).to_owned())
                } else if let Some(text) = payload.downcast_ref::<String>() {
                    Polled::Panic(text.clone())
                } else {
                    Polled::Panic("a payload that is not a text".to_owned())
                }
            }
        }
    }

    /// The identifiers of the variables of a graph with three variables and no factor, in the order of the positions.
    fn variables() -> anyhow::Result<[VarId; 3]> {
        let graph = FactorGraph::<u8>::new(vec![1, 1, 1], vec![])?;
        let ids: Vec<VarId> = graph.variables().collect();
        <[VarId; 3]>::try_from(ids).map_err(|ids| {
            anyhow::anyhow!(
                "fixture graph: observed {} variables, expected 3",
                ids.len()
            )
        })
    }

    /// The future of a job whose rule returned `value`.
    fn value(value: u8) -> Ready<Ended<u8>> {
        ready(Ok(Some(Ok(value))))
    }

    /// The future of a job whose rule returned the error `source`.
    fn error(source: RulesError) -> Ready<Ended<u8>> {
        ready(Ok(Some(Err(source))))
    }

    /// The future of a job that called no rule.
    fn no_rule() -> Ready<Ended<u8>> {
        ready(Ok(None))
    }

    /// The future of a job whose rule panicked with the payload `text`.
    fn panicked(text: &'static str) -> Ready<Ended<u8>> {
        let payload: Box<dyn Any + Send> = Box::new(text);
        ready(Err(payload))
    }

    /// `Err` with `what`, `observed` and `expected` when the two are not `==`.
    fn same(what: &str, observed: &Polled, expected: &Polled) -> anyhow::Result<()> {
        anyhow::ensure!(
            observed == expected,
            "{what}: observed {observed:?}, expected {expected:?}"
        );
        Ok(())
    }

    #[test]
    fn drain_error_after_a_value() -> anyhow::Result<()> {
        let [v0, v1, _] = variables()?;
        let observed = poll_drain(vec![
            (Job::Belief(v0), value(1)),
            (
                Job::Belief(v1),
                error(RulesError::InputCount {
                    expected: 3,
                    found: 2,
                }),
            ),
        ]);
        let expected = Polled::Value(Err(EngineError::Rule {
            job: Job::Belief(v1),
            source: RulesError::InputCount {
                expected: 3,
                found: 2,
            },
        }));
        same(
            "drain of [the value 1 for the belief of variable 0, InputCount for the belief of variable 1]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn drain_first_of_two_errors() -> anyhow::Result<()> {
        let [v0, _, v2] = variables()?;
        let observed = poll_drain(vec![
            (
                Job::Belief(v2),
                error(RulesError::UnknownVariable { variable: 7 }),
            ),
            (
                Job::Belief(v0),
                error(RulesError::InputCount {
                    expected: 3,
                    found: 2,
                }),
            ),
        ]);
        let expected = Polled::Value(Err(EngineError::Rule {
            job: Job::Belief(v2),
            source: RulesError::UnknownVariable { variable: 7 },
        }));
        same(
            "drain of [UnknownVariable for the belief of variable 2, InputCount for the belief of variable 0]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn drain_panic_after_an_error() -> anyhow::Result<()> {
        let [v0, v1, _] = variables()?;
        let observed = poll_drain(vec![
            (
                Job::Belief(v0),
                error(RulesError::InputCount {
                    expected: 3,
                    found: 2,
                }),
            ),
            (Job::Belief(v1), panicked("the rule of variable 1 panicked")),
        ]);
        let expected = Polled::Panic("the rule of variable 1 panicked".to_owned());
        same(
            "drain of [InputCount for the belief of variable 0, a panic for the belief of variable 1]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn drain_job_with_no_rule_between_values() -> anyhow::Result<()> {
        let [v0, v1, v2] = variables()?;
        let observed = poll_drain(vec![
            (Job::Belief(v0), value(1)),
            (Job::Belief(v1), no_rule()),
            (Job::Belief(v2), value(3)),
        ]);
        let expected = Polled::Value(Err(EngineError::Cancelled));
        same(
            "drain of [the value 1, a job that called no rule, the value 3]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn drain_values_in_list_order() -> anyhow::Result<()> {
        let [v0, v1, v2] = variables()?;
        let observed = poll_drain(vec![
            (Job::Belief(v0), value(5)),
            (Job::Belief(v1), value(3)),
            (Job::Belief(v2), value(9)),
        ]);
        let expected = Polled::Value(Ok(vec![5, 3, 9]));
        same("drain of [the values 5, 3 and 9]", &observed, &expected)
    }
}
