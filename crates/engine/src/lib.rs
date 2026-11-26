//! The async engine of the inference engine: an executor on a rayon thread pool, the trait `Scheduler` with the static scheduler, the run of a factor graph by a schedule, and an engine that spawns runs on a tokio runtime and shuts them down.

use std::any::Any;
use std::collections::BTreeMap;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use tendrel_core::Semiring;
use tendrel_graph::{FactorGraph, FactorId, MessageId, Schedule, ScheduleError, VarId, levels};
use tendrel_rules::{RulesError, belief, factor_to_variable, variable_to_factor};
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

/// The reason for which `run` or `run_schedule` returns no outcome.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EngineError {
    /// The scheduler of `run` returned this error, or `is_tree()` of the graph of `run_schedule` is `false`.
    #[error("the scheduler gave no schedule")]
    Schedule(#[from] ScheduleError),
    /// `FactorGraph::inputs` of the graph returns `None` for `message`, a message of the schedule.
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
    /// The rule of `job` returned `source`. `job` is the first job in list order with an error, among the jobs of its level or of the beliefs, and no job among them panicked.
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
    /// One belief for each variable of the graph, in the order of the variable positions. The belief of a variable is the value of `belief` on the stored messages that `FactorGraph::belief_inputs` names for it: entry `x` is the product of entry `x` of each of them.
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

/// One run of `graph` with the schedule of `scheduler`, on the pool of `executor`. The steps, in order: when `token` is cancelled, it returns `Cancelled`. It submits one job that calls `scheduler.schedule` with `graph` and a list of each factor of `graph`, and awaits it, and an `Err` of the job returns as `Schedule`. Then it does the steps of `run_schedule` after the first two, with the schedule of the job.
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
    if token.is_cancelled() {
        return Err(EngineError::Cancelled);
    }
    let job_graph = Arc::clone(&graph);
    let schedule = executor
        .submit(move || {
            let changed: Vec<FactorId> = job_graph.factors().collect();
            scheduler.schedule(&job_graph, &changed)
        })
        .await?;
    run_levels(&executor, &graph, &schedule, &token).await
}

/// One run of `graph` with `schedule`, on the pool of `executor`. The steps, in order: when `token` is cancelled, it returns `Cancelled`. When `is_tree()` of `graph` is `false`, it returns `Schedule(NotATree)`. In one pass over the scopes of `graph`, it lists for each variable the factors whose scope holds it, and each later read takes the messages of `FactorGraph::inputs` and of `FactorGraph::belief_inputs` from these lists. The store starts with no value. For each level in order: when `token` is cancelled, it returns `Cancelled`. For each message of the level in list order, it reads from the store the value of each message that `FactorGraph::inputs` gives, where `None` from `inputs` returns `UnknownMessage` and the first input with no value returns `MissingInput`. It submits one job for each message of the level in list order. A job reads a clone of `token` at its start: when the token is cancelled, the job calls no rule, and in other cases it calls `variable_to_factor` or `factor_to_variable`. It awaits each job of the level in list order, and it goes on only after each one ended. Then, when a rule panicked, it resumes the panic of the first such job in list order. Else, when a rule returned an `Err`, it returns `Rule` with the first such job in list order. Else, when a job called no rule, it returns `Cancelled`. Else it writes the value of each message of the level to the store. After the last level: when `token` is cancelled, it returns `Cancelled`. For each variable in the order of the positions, it reads from the store the value of each message that `FactorGraph::belief_inputs` gives, and the first input with no value returns `MissingBeliefInput`. It submits one job for each variable in the order of the positions, which reads the token as the job of a message does and calls `belief`. It awaits each of these jobs, and then it resumes a panic, returns `Rule` or returns `Cancelled` as a level does. Each read of a level is before the first submit of that level, and each read of a belief is before the first submit of a belief.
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
    if !graph.is_tree() {
        return Err(EngineError::Schedule(ScheduleError::NotATree));
    }
    run_levels(&executor, &graph, &schedule, &token).await
}

/// The lists that a run reads the inputs of its jobs from: the identifier of each variable of a graph in the order of the positions, and for each variable the identifier of each factor whose scope holds it, in the order of the factor positions.
struct Incidence {
    variables: Vec<VarId>,
    factors_at: Vec<Vec<FactorId>>,
}

impl Incidence {
    /// The lists of `graph`, from one pass over its scopes.
    fn new<R>(graph: &FactorGraph<R>) -> Self {
        let variables: Vec<VarId> = graph.variables().collect();
        let mut factors_at: Vec<Vec<FactorId>> = vec![Vec::new(); variables.len()];
        for (factor, scope) in graph.scopes() {
            for &at in scope {
                // In bounds: `FactorGraph::new` accepts a scope only when the graph has a variable at each position that it names.
                factors_at[at].push(factor);
            }
        }
        Self {
            variables,
            factors_at,
        }
    }

    /// The value of `graph.inputs(message)`, where `self` holds the lists of `graph`.
    fn inputs<R>(&self, graph: &FactorGraph<R>, message: MessageId) -> Option<Vec<MessageId>> {
        let (variable, factor) = match message {
            MessageId::VariableToFactor { variable, factor }
            | MessageId::FactorToVariable { factor, variable } => (variable, factor),
        };
        let factors = self.factors_at.get(variable.index())?;
        let scope = graph.scope(factor)?;
        if !scope.contains(&variable.index()) {
            return None;
        }
        let inputs = match message {
            MessageId::VariableToFactor { .. } => factors
                .iter()
                .filter(|&&other| other != factor)
                .map(|&other| MessageId::FactorToVariable {
                    factor: other,
                    variable,
                })
                .collect(),
            MessageId::FactorToVariable { .. } => scope
                .iter()
                .filter(|&&other| other != variable.index())
                .map(|&other| MessageId::VariableToFactor {
                    // In bounds: `FactorGraph::new` accepts a scope only when the graph has a variable at each position that it names.
                    variable: self.variables[other],
                    factor,
                })
                .collect(),
        };
        Some(inputs)
    }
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

/// The steps of `run_schedule` after its first two.
async fn run_levels<R>(
    executor: &Executor,
    graph: &Arc<FactorGraph<R>>,
    schedule: &Schedule,
    token: &CancellationToken,
) -> Result<Outcome<R>, EngineError>
where
    R: Semiring + 'static,
{
    let incidence = Incidence::new(graph);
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
            let job = submit_rule(executor, token, move || {
                let incoming: Vec<&[R]> = inputs.iter().map(|slot| &**slot).collect();
                match message {
                    MessageId::VariableToFactor { variable, factor } => {
                        variable_to_factor(&job_graph, variable, factor, &incoming)
                    }
                    MessageId::FactorToVariable { factor, variable } => {
                        factor_to_variable(&job_graph, factor, variable, &incoming)
                    }
                }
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
    let mut read = Vec::with_capacity(incidence.variables.len());
    for (&variable, factors) in incidence.variables.iter().zip(&incidence.factors_at) {
        let mut inputs: Vec<Slot<R>> = Vec::with_capacity(factors.len());
        for &factor in factors {
            let missing = MessageId::FactorToVariable { factor, variable };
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
        let job = submit_rule(executor, token, move || {
            let incoming: Vec<&[R]> = inputs.iter().map(|slot| &**slot).collect();
            belief(&job_graph, variable, &incoming)
        });
        jobs.push((Job::Belief(variable), job));
    }
    let beliefs = drain(jobs).await?;
    Ok(Outcome { store, beliefs })
}

/// An executor, a cancellation token, and a tracker of the tasks that `spawn_run` spawned. A drop of an engine does not cancel its token and does not end its runs.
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

    /// Cancels the token of the engine, closes the tracker, and waits until each task of the tracker ended. A run returns after each job that it submitted ended.
    pub async fn shutdown(&self) {
        self.token.cancel();
        self.tracker.close();
        self.tracker.wait().await;
    }
}
