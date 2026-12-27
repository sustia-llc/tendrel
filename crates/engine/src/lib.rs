//! The async engine of the inference engine: an executor on a rayon thread pool, the trait `Scheduler` with the static scheduler and the reactive scheduler, the run of a factor graph by a schedule with the index `Incidence` of the graph from a job of the pool, the run `run_normalized`, where each job returns `normalize` of the result of its rule, a session that holds a graph with the outcome of its last run and recomputes the messages that a change of tables affects, and an engine that spawns runs on a tokio runtime and shuts them down.

use std::any::Any;
use std::collections::{BTreeMap, TryReserveError, VecDeque};
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use tendrel_core::{ProbCarrier, Semiring};
use tendrel_graph::{
    FactorGraph, FactorId, GraphError, Incidence, MessageId, Schedule, ScheduleError, VarId, levels,
};
use tendrel_rules::{RulesError, belief, factor_to_variable, normalize, variable_to_factor};
use thiserror::Error;
use tokio::task::JoinHandle;
use tokio_rayon::rayon::iter::{IntoParallelIterator, ParallelIterator};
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

/// The reason for which `run`, `run_normalized`, `run_schedule`, `Session::start`, `Session::start_normalized` or `Session::update` returns no outcome.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EngineError {
    /// The scheduler of `run`, of `run_normalized` or of `Session::update` returned this error, or `is_tree()` of the index of the graph of `run_schedule` is `false`.
    #[error("the run has no schedule for the graph")]
    Schedule(#[from] ScheduleError),
    /// `graph.incidence()` returned this error in the job of `run`, of `run_normalized`, of `run_schedule` or of `Session::update` that calls it.
    #[error("the index of the graph was not built")]
    Graph(#[from] GraphError),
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
    /// `job` returned `source`. In a job of `run`, of `run_schedule`, of `Session::start` or of an `update` of such a session, `source` is the error of the rule of `job`. In a job of `run_normalized`, of `Session::start_normalized` or of an `update` of such a session, `source` is the error of the rule of `job`, or the error of `normalize` on the `Ok` entries of that rule. `job` is the first job in list order with an error, among the jobs of its level or of the beliefs, and no job among them panicked.
    #[error("a rule or normalize returned an error in the job of {job}")]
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
    /// A schedule for `graph`, with a list `changed` of factors of the graph, or the reason for which the scheduler has none, which is `Graph` when `is_tree()` of the graph is an `Err`, and `Graph` of `Allocation` with the list `"schedule"` when the scheduler does not reserve a list of the schedule.
    fn schedule<R>(
        &self,
        graph: &FactorGraph<R>,
        changed: &[FactorId],
    ) -> Result<Schedule, ScheduleError>;
}

/// The scheduler that returns `levels(graph)`, the schedule or the `Err`. It does not read `changed`.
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

/// The scheduler that returns the levels of the messages that `changed` affects, by the level rule of the affected inputs. A message is affected when it goes from a factor of `changed`, when it goes from a variable to a factor of `changed` and has no input (`Incidence::inputs`), or when an input of it is affected. An affected message with no affected input has the level 0, and each other affected message has 1 plus the highest level of its affected inputs. The levels are in order from level 0, and the messages of one level are in the order of `MessageId`. A factor that `changed` names more than once counts once. It returns `Graph` when `is_tree()` of the graph is an `Err`, `NotATree` when it is `Ok(false)`, else `UnknownFactor` for the first factor of `changed` in list order at a position with no factor of the graph, and else `Graph` of `Allocation` with the list `"schedule"` and the first reservation of a list of the schedule that fails. A schedule for a `changed` with no factor has no level.
#[derive(Debug, Clone, Copy, Default)]
pub struct ReactiveScheduler;

impl sealed::Sealed for ReactiveScheduler {}

impl Scheduler for ReactiveScheduler {
    fn schedule<R>(
        &self,
        graph: &FactorGraph<R>,
        changed: &[FactorId],
    ) -> Result<Schedule, ScheduleError> {
        Affected::of(graph, changed)?.reactive_levels()
    }
}

/// `Ok(())` when `reservation`, the result of a reservation of a list, is `Ok`, and else `Allocation` with `list`, `count` and the error of `reservation`.
fn reserved(
    list: &'static str,
    count: usize,
    reservation: Result<(), TryReserveError>,
) -> Result<(), GraphError> {
    reservation.map_err(|source| GraphError::Allocation {
        list,
        count,
        source,
    })
}

/// The messages of a tree by number, with the messages that read each one and the messages that a list of changed factors affects. An edge is a pair of a factor and a place of its scope, numbered in the order of the factors and of the places. Message `2 * e` goes from the variable of edge `e` to its factor, and message `2 * e + 1` goes the other way.
struct Affected {
    ids: Vec<MessageId>,
    readers: Vec<Vec<usize>>,
    affected: Vec<bool>,
}

impl Affected {
    /// The messages of `graph` and those that `changed` affects, found with an explicit queue. The queue starts with each message from a factor of `changed`, and each message to a factor of `changed` from a variable that is in the scope of no other factor. It returns `Graph` when `is_tree()` of the graph is an `Err`, `NotATree` when it is `Ok(false)`, else `UnknownFactor` for the first factor of `changed` in list order at a position with no factor of the graph, and else `Graph` of `Allocation` with the list `"schedule"` and the first reservation of one of its lists that fails.
    fn of<R>(graph: &FactorGraph<R>, changed: &[FactorId]) -> Result<Self, ScheduleError> {
        if !graph.is_tree()? {
            return Err(ScheduleError::NotATree);
        }
        let factor_count = graph.factor_count();
        if let Some(unknown) = changed.iter().find(|factor| factor.index() >= factor_count) {
            return Err(ScheduleError::UnknownFactor {
                factor: unknown.index(),
            });
        }
        let variable_count = graph.cardinalities().len();
        let mut variables: Vec<VarId> = Vec::new();
        reserved(
            "schedule",
            variable_count,
            variables.try_reserve_exact(variable_count),
        )?;
        variables.extend(graph.variables());
        let mut first_edge: Vec<usize> = Vec::new();
        reserved(
            "schedule",
            factor_count,
            first_edge.try_reserve_exact(factor_count),
        )?;
        let mut edges_at: Vec<Vec<usize>> = Vec::new();
        reserved(
            "schedule",
            variable_count,
            edges_at.try_reserve_exact(variable_count),
        )?;
        edges_at.resize_with(variable_count, Vec::new);
        let mut ids: Vec<MessageId> = Vec::new();
        for (factor, scope) in graph.scopes() {
            first_edge.push(ids.len() / 2);
            for &at in scope {
                let variable = variables[at];
                let edges = &mut edges_at[at];
                reserved("schedule", edges.len() + 1, edges.try_reserve(1))?;
                edges.push(ids.len() / 2);
                reserved("schedule", ids.len() + 2, ids.try_reserve(2))?;
                ids.push(MessageId::VariableToFactor { variable, factor });
                ids.push(MessageId::FactorToVariable { factor, variable });
            }
        }
        let message_count = ids.len();
        let mut readers: Vec<Vec<usize>> = Vec::new();
        reserved(
            "schedule",
            message_count,
            readers.try_reserve_exact(message_count),
        )?;
        readers.resize_with(message_count, Vec::new);
        for ((_, scope), &first) in graph.scopes().zip(&first_edge) {
            for (place, &at) in scope.iter().enumerate() {
                let edge = first + place;
                for &other in edges_at[at].iter().filter(|&&other| other != edge) {
                    let read_by = &mut readers[2 * other + 1];
                    reserved("schedule", read_by.len() + 1, read_by.try_reserve(1))?;
                    read_by.push(2 * edge);
                }
                for other in (first..first + scope.len()).filter(|&other| other != edge) {
                    let read_by = &mut readers[2 * other];
                    reserved("schedule", read_by.len() + 1, read_by.try_reserve(1))?;
                    read_by.push(2 * edge + 1);
                }
            }
        }
        let mut affected: Vec<bool> = Vec::new();
        reserved(
            "schedule",
            message_count,
            affected.try_reserve_exact(message_count),
        )?;
        affected.resize(message_count, false);
        let mut queue: VecDeque<usize> = VecDeque::new();
        for factor in changed {
            let first = first_edge[factor.index()];
            let scope = graph
                .scope(*factor)
                .expect("invariant: each factor of `changed` is below the factor count");
            for (place, &at) in scope.iter().enumerate() {
                let edge = first + place;
                let seeds = [
                    Some(2 * edge + 1),
                    (edges_at[at].len() == 1).then_some(2 * edge),
                ];
                for message in seeds.into_iter().flatten() {
                    if !affected[message] {
                        affected[message] = true;
                        reserved("schedule", queue.len() + 1, queue.try_reserve(1))?;
                        queue.push_back(message);
                    }
                }
            }
        }
        while let Some(message) = queue.pop_front() {
            for &reader in &readers[message] {
                if !affected[reader] {
                    affected[reader] = true;
                    reserved("schedule", queue.len() + 1, queue.try_reserve(1))?;
                    queue.push_back(reader);
                }
            }
        }
        Ok(Self {
            ids,
            readers,
            affected,
        })
    }

    /// The schedule of the affected messages by the level rule of `ReactiveScheduler`, found with an explicit queue, or `Graph` of `Allocation` with the list `"schedule"` and the first reservation of one of its lists that fails.
    fn reactive_levels(&self) -> Result<Schedule, ScheduleError> {
        let message_count = self.ids.len();
        let mut unread: Vec<usize> = Vec::new();
        reserved(
            "schedule",
            message_count,
            unread.try_reserve_exact(message_count),
        )?;
        unread.resize(message_count, 0);
        for (message, readers) in self.readers.iter().enumerate() {
            if self.affected[message] {
                for &reader in readers {
                    unread[reader] += 1;
                }
            }
        }
        let mut level_of: Vec<usize> = Vec::new();
        reserved(
            "schedule",
            message_count,
            level_of.try_reserve_exact(message_count),
        )?;
        level_of.resize(message_count, 0);
        let mut ready: VecDeque<usize> = VecDeque::new();
        for message in
            (0..message_count).filter(|&message| self.affected[message] && unread[message] == 0)
        {
            reserved("schedule", ready.len() + 1, ready.try_reserve(1))?;
            ready.push_back(message);
        }
        let mut placed: Vec<(usize, MessageId)> = Vec::new();
        while let Some(message) = ready.pop_front() {
            reserved("schedule", placed.len() + 1, placed.try_reserve(1))?;
            placed.push((level_of[message], self.ids[message]));
            for &reader in &self.readers[message] {
                level_of[reader] = level_of[reader].max(level_of[message] + 1);
                unread[reader] -= 1;
                if unread[reader] == 0 {
                    reserved("schedule", ready.len() + 1, ready.try_reserve(1))?;
                    ready.push_back(reader);
                }
            }
        }
        assert_eq!(
            placed.len(),
            self.affected.iter().filter(|&&affected| affected).count(),
            "invariant: each affected message of a tree gets a level"
        );
        placed.sort_unstable();
        let mut out: Vec<Vec<MessageId>> = Vec::new();
        for (level, id) in placed {
            if level == out.len() {
                reserved("schedule", out.len() + 1, out.try_reserve(1))?;
                out.push(Vec::new());
            }
            // In bounds: the list is in the order of the level, and each level from 0 to the highest one holds a message.
            let messages = &mut out[level];
            reserved("schedule", messages.len() + 1, messages.try_reserve(1))?;
            messages.push(id);
        }
        Ok(Schedule::from_levels(out))
    }
}

/// The value that the store of a run holds for one message.
type Slot<R> = Arc<[R]>;

/// The result of one run: a store with the entries of each message that the run computed, and one belief for each variable of the graph. The store of an outcome of `Session::update` also holds each message of the outcome before the update that the update did not compute.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome<R> {
    store: BTreeMap<MessageId, Slot<R>>,
    beliefs: Vec<Vec<R>>,
}

impl<R> Outcome<R> {
    /// One belief for each variable of the graph, in the order of the variable positions. In an outcome of `run` or of `run_schedule`, the belief of a variable is the value of `belief` on the stored messages of the list that `FactorGraph::belief_inputs` returns for it as `Ok(Some(_))`: entry `x` is the product of entry `x` of each of them. In an outcome of `run_normalized`, it is `normalize` of that value. In an outcome of `Session::update`, it is that value, or `normalize` of it, as for the run that started the session.
    pub fn beliefs(&self) -> &[Vec<R>] {
        &self.beliefs
    }

    /// The entries of the message `id` in the store, or `None` when the store holds no message `id`. In an outcome of `run` or of `run_schedule`, the entries of a message are the value of `variable_to_factor` or of `factor_to_variable` on the stored messages of the list that `FactorGraph::inputs` returns for it as `Ok(Some(_))`. In an outcome of `run_normalized`, they are `normalize` of that value. In an outcome of `Session::update`, they are that value, or `normalize` of it, as for the run that started the session.
    pub fn message(&self, id: MessageId) -> Option<&[R]> {
        self.store.get(&id).map(|slot| &**slot)
    }

    /// The count of the distinct messages in the store.
    pub fn message_count(&self) -> usize {
        self.store.len()
    }
}

/// One run of `graph` with the schedule of `scheduler`, on the pool of `executor`. The steps, in order: when `token` is cancelled, it returns `Cancelled`. It submits one job and awaits it. The job calls `scheduler.schedule` with `graph` and a list of each factor of `graph`, and after an `Ok` it calls `graph.incidence()`. An `Err` of the scheduler returns as `Schedule`, and an `Err` of `graph.incidence()` returns as `Graph`. Then it does the steps of `run_schedule` after the first three, with the schedule and the index of the job: it makes a child of `token`, submits the pool job of the levels and the beliefs, and awaits it. Each later read of the cancel state is a read of the child in that pool job. A run that returns an outcome makes 2 calls of `submit`. A drop of the future before its end leaves the jobs that it submitted on the pool. A drop while it awaits the pool job of the levels and the beliefs cancels the child and not `token`: a rule that started goes on to its end, that pool job calls no rule for a job of a message or of a variable that starts after the drop, and its end, an outcome, an error or the payload of a caught panic, is dropped with no resume. On a pool of 2 or more threads, a thread that waits for the jobs of a level or of the beliefs can run another job of the same executor, and the run then ends only after that job returns; that job can be the pool job of the levels and the beliefs of another run.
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
        .submit(move || -> Result<(Schedule, Incidence), EngineError> {
            let changed: Vec<FactorId> = job_graph.factors().collect();
            let schedule = scheduler.schedule(&job_graph, &changed)?;
            Ok((schedule, job_graph.incidence()?))
        })
        .await?;
    run_levels(
        &executor,
        &graph,
        incidence,
        schedule,
        BTreeMap::new(),
        &token,
        finish,
    )
    .await
}

/// One run of `graph` with `schedule`, on the pool of `executor`. The steps, in order: when `token` is cancelled, it returns `Cancelled`. It submits one job that calls `graph.incidence()`, and awaits it, and an `Err` of that call returns as `Graph`. When `is_tree()` of that index is `false`, it returns `Schedule(NotATree)`. It makes a child of `token`, submits one pool job for the levels and the beliefs, and awaits it. That pool job does the steps that follow on its thread of the pool, and its end is the end of the run: an outcome, an error, or the payload of the panic of a rule, which the run resumes on the thread that polls it. The store starts with no value. For each level in order: when the child is cancelled, the run returns `Cancelled`. For each message of the level in list order, the pool job reads from the store the value of each message that `Incidence::inputs` of the index gives, where `None` from `inputs` returns `UnknownMessage` and the first input with no value returns `MissingInput`. It runs the job of each message of the level under `into_par_iter` of the pool, and goes on after each of them ended. The job of a message reads the child at its start: when the child is cancelled, it calls no rule, and in other cases it calls `variable_to_factor` with the index or `factor_to_variable`, and it catches a panic of the rule. Then, when a rule panicked, the run resumes the panic of the first such job in list order. Else, when a rule returned an `Err`, the run returns `Rule` with the first such job in list order. Else, when a job called no rule, the run returns `Cancelled`. Else the pool job writes the value of each message of the level to the store. After the last level: when the child is cancelled, the run returns `Cancelled`. For each variable in the order of the positions, the pool job reads from the store the value of each message that `Incidence::belief_inputs` of the index gives, and the first input with no value returns `MissingBeliefInput`. It runs the job of each variable in the order of the positions under `into_par_iter` of the pool. The job of a variable reads the child as the job of a message does and calls `belief` with the index. Then the run resumes a panic, returns `Rule` or returns `Cancelled` as for a level. A cancel of `token` cancels the child. Each read of a level and of a belief, and each read of the child, is in the pool job of the levels and the beliefs. A run that returns an outcome makes 2 calls of `submit`, with a schedule of each count of levels. A drop of the future before its end leaves the jobs that it submitted on the pool. A drop while it awaits the pool job of the levels and the beliefs cancels the child and not `token`: a rule that started goes on to its end, that pool job calls no rule for a job of a message or of a variable that starts after the drop, and its end, an outcome, an error or the payload of a caught panic, is dropped with no resume. On a pool of 2 or more threads, a thread that waits for the jobs of a level or of the beliefs can run another job of the same executor, and the run then ends only after that job returns; that job can be the pool job of the levels and the beliefs of another run.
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
    let incidence = executor.submit(move || job_graph.incidence()).await?;
    if !incidence.is_tree() {
        return Err(EngineError::Schedule(ScheduleError::NotATree));
    }
    run_levels(
        &executor,
        &graph,
        incidence,
        schedule,
        BTreeMap::new(),
        &token,
        Ok,
    )
    .await
}

/// How one job of a level or of the beliefs ended: `Err` with the payload when its rule panicked, `Ok(None)` when it found the token cancelled and called no rule, and `Ok(Some(_))` with the result of its rule in other cases.
type Ended<T> = std::thread::Result<Option<Result<T, RulesError>>>;

/// Why the pool job of the levels and the beliefs of a run returned no outcome: the payload of the panic of a rule, or the error of the run.
enum Stop {
    /// The payload of the panic of the first job in list order whose rule panicked, among the jobs of its level or of the beliefs.
    Panic(Box<dyn Any + Send>),
    /// The error of the run.
    Error(EngineError),
}

impl From<EngineError> for Stop {
    fn from(error: EngineError) -> Self {
        Self::Error(error)
    }
}

/// Runs one job of a level or of the beliefs for each item of `items`, under `into_par_iter` of the pool of the calling thread: each one reads `token` at its start, and when the token is cancelled it calls nothing, and in other cases it calls `rule` on the item and catches a panic of it. It returns the way in which each of them ended, in list order.
fn run_items<I, F, T>(token: &CancellationToken, items: Vec<I>, rule: F) -> Vec<Ended<T>>
where
    I: Send,
    F: Fn(I) -> Result<T, RulesError> + Send + Sync,
    T: Send,
{
    items
        .into_par_iter()
        .map(|item| {
            catch_unwind(AssertUnwindSafe(|| {
                if token.is_cancelled() {
                    None
                } else {
                    Some(rule(item))
                }
            }))
        })
        .collect()
}

/// The ends `ended` of the jobs of a level or of the beliefs, each with its job, in list order: when a rule panicked, `Panic` with the payload of the first such job in list order. Else, when a rule returned an `Err`, `Error` with `Rule` of the first such job in list order. Else, when a job called no rule, `Error` with `Cancelled`. Else the value of each job in list order.
fn settle<T>(ended: Vec<(Job, Ended<T>)>) -> Result<Vec<T>, Stop> {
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
        return Err(Stop::Panic(payload));
    }
    if let Some(error) = error {
        return Err(Stop::Error(error));
    }
    if cancelled {
        return Err(Stop::Error(EngineError::Cancelled));
    }
    Ok(values)
}

/// The steps of `run_schedule` after its first three, where `incidence` is the index in the `Ok` of `graph.incidence()`, where the store starts as `store` in place of no value, and where each job of a message and of a belief returns `finish` of the `Ok` entries of its rule. It makes the child `token.child_token()` and holds a drop guard on it, submits one pool job that calls `run_in_job` with a clone of the child, and awaits it. On `Panic` it resumes the payload on the thread that polls it, and on `Error` it returns the error. A drop of the future while it awaits the pool job drops the guard, which cancels the child and not `token`.
async fn run_levels<R>(
    executor: &Executor,
    graph: &Arc<FactorGraph<R>>,
    incidence: Incidence,
    schedule: Schedule,
    store: BTreeMap<MessageId, Slot<R>>,
    token: &CancellationToken,
    finish: Finish<R>,
) -> Result<Outcome<R>, EngineError>
where
    R: Semiring + 'static,
{
    let job_graph = Arc::clone(graph);
    let child = token.child_token();
    let job_token = child.clone();
    let _guard = child.drop_guard();
    let ended = executor
        .submit(move || run_in_job(&job_graph, &incidence, &schedule, store, &job_token, finish))
        .await;
    match ended {
        Ok(outcome) => Ok(outcome),
        Err(Stop::Panic(payload)) => resume_unwind(payload),
        Err(Stop::Error(error)) => Err(error),
    }
}

/// The levels of `schedule` and the beliefs of `graph`, on the calling thread, which is a thread of the pool: the steps of `run_schedule` from its first level on, with `store`, `finish` and the index `incidence` as for `run_levels`, where `token` is the child of the token of the run. It reads `token` before each level, at the start of the job of each message and of each variable, and before the beliefs. The panic of a rule returns as `Panic`, and each error of those steps returns as `Error`.
fn run_in_job<R>(
    graph: &Arc<FactorGraph<R>>,
    incidence: &Incidence,
    schedule: &Schedule,
    mut store: BTreeMap<MessageId, Slot<R>>,
    token: &CancellationToken,
    finish: Finish<R>,
) -> Result<Outcome<R>, Stop>
where
    R: Semiring + 'static,
{
    for level in schedule.levels() {
        if token.is_cancelled() {
            return Err(Stop::Error(EngineError::Cancelled));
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
        let ids: Vec<Job> = read
            .iter()
            .map(|(message, _)| Job::Message(*message))
            .collect();
        let ended = run_items(
            token,
            read,
            |(message, inputs): (MessageId, Vec<Slot<R>>)| {
                let incoming: Vec<&[R]> = inputs.iter().map(|slot| &**slot).collect();
                match message {
                    MessageId::VariableToFactor { variable, factor } => {
                        variable_to_factor(graph, incidence, variable, factor, &incoming)
                    }
                    MessageId::FactorToVariable { factor, variable } => {
                        factor_to_variable(graph, factor, variable, &incoming)
                    }
                }
                .and_then(finish)
            },
        );
        let computed = settle(ids.into_iter().zip(ended).collect())?;
        for (&message, entries) in level.iter().zip(computed) {
            store.insert(message, Slot::from(entries));
        }
    }
    if token.is_cancelled() {
        return Err(Stop::Error(EngineError::Cancelled));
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
    let ids: Vec<Job> = read
        .iter()
        .map(|(variable, _)| Job::Belief(*variable))
        .collect();
    let ended = run_items(token, read, |(variable, inputs): (VarId, Vec<Slot<R>>)| {
        let incoming: Vec<&[R]> = inputs.iter().map(|slot| &**slot).collect();
        belief(graph, incidence, variable, &incoming).and_then(finish)
    });
    let beliefs = settle(ids.into_iter().zip(ended).collect())?;
    Ok(Outcome { store, beliefs })
}

/// The reason for which `Session::set_table` changes nothing.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum SessionError {
    /// The graph of the session has no factor at position `factor`.
    #[error("the graph has no factor {factor}")]
    UnknownFactor { factor: usize },
    /// The new table of the factor at position `factor` holds `found` entries, and its table size is `expected`.
    #[error("factor {factor} has a table of {found} entries, expected {expected}")]
    TableLength {
        factor: usize,
        expected: usize,
        found: usize,
    },
}

/// A factor graph with the outcome of its last run, on the pool of an executor, and the list of the factors whose table changed after that run, in the order of `FactorId` with no repeat. A session that `start_normalized` built makes each job return `normalize` of the result of its rule, as `run_normalized` does.
#[derive(Debug)]
pub struct Session<R> {
    executor: Arc<Executor>,
    graph: Arc<FactorGraph<R>>,
    outcome: Outcome<R>,
    finish: Finish<R>,
    pending: Vec<FactorId>,
}

impl<R> Session<R>
where
    R: Semiring + 'static,
{
    /// The session of `graph` on `executor`, with the outcome of `run` of `graph` with `StaticScheduler` and `token`, and with no changed factor. It returns the error of that run.
    pub async fn start(
        executor: Arc<Executor>,
        graph: FactorGraph<R>,
        token: CancellationToken,
    ) -> Result<Self, EngineError> {
        let graph = Arc::new(graph);
        let outcome = run(
            Arc::clone(&executor),
            Arc::clone(&graph),
            StaticScheduler,
            token,
        )
        .await?;
        Ok(Self {
            executor,
            graph,
            outcome,
            finish: Ok,
            pending: Vec::new(),
        })
    }

    /// Gives `factor` the table `table` and adds `factor` to the list of changed factors. It returns `UnknownFactor` when the graph has no factor at the position of `factor`, and `TableLength` when the length of `table` is not the length of the table of `factor`, in that order. On an error the session does not change.
    pub fn set_table(&mut self, factor: FactorId, table: Vec<R>) -> Result<(), SessionError> {
        let graph = self
            .graph
            .with_table(factor, table)
            .map_err(|error| match error {
                GraphError::UnknownFactor { factor } => SessionError::UnknownFactor { factor },
                GraphError::TableLength {
                    factor,
                    expected,
                    found,
                } => SessionError::TableLength {
                    factor,
                    expected,
                    found,
                },
                GraphError::UnknownVariable { .. }
                | GraphError::RepeatedVariable { .. }
                | GraphError::TableSizeOverflow { .. }
                | GraphError::Allocation { .. } => unreachable!(
                    "invariant: `with_table` returns only `UnknownFactor` and `TableLength`"
                ),
            })?;
        self.graph = Arc::new(graph);
        if let Err(at) = self.pending.binary_search(&factor) {
            self.pending.insert(at, factor);
        }
        Ok(())
    }

    /// Recomputes the messages that the changed factors affect, and each belief. The steps, in order: when `token` is cancelled, it returns `Cancelled`. It submits one job and awaits it. The job calls `ReactiveScheduler.schedule` with the graph and the list of changed factors, and after an `Ok` it calls `graph.incidence()`. An `Err` of the scheduler returns as `Schedule`, and an `Err` of `graph.incidence()` returns as `Graph`. Then it does the steps of `run_schedule` after the first three, with that schedule and index, where the store starts with each message of the last outcome, and where each job returns `normalize` of the result of its rule for a session of `start_normalized`: it makes a child of `token`, submits the pool job of the levels and the beliefs, and awaits it. Each later read of the cancel state is a read of the child in that pool job. On `Ok` the session holds the new outcome, and the list of changed factors is empty. An update that returns an outcome makes 2 calls of `submit`. On an `Err`, and on a drop of the future before its end, the outcome and the list stay as before the call. A drop of the future before its end leaves the jobs that it submitted on the pool. A drop while it awaits the pool job of the levels and the beliefs cancels the child and not `token`: a rule that started goes on to its end, that pool job calls no rule for a job of a message or of a variable that starts after the drop, and its end, an outcome, an error or the payload of a caught panic, is dropped with no resume. On a pool of 2 or more threads, a thread that waits for the jobs of a level or of the beliefs can run another job of the same executor, and the update then ends only after that job returns; that job can be the pool job of the levels and the beliefs of another run.
    pub async fn update(&mut self, token: &CancellationToken) -> Result<&Outcome<R>, EngineError> {
        if token.is_cancelled() {
            return Err(EngineError::Cancelled);
        }
        let job_graph = Arc::clone(&self.graph);
        let changed = self.pending.clone();
        let (schedule, incidence) = self
            .executor
            .submit(move || -> Result<(Schedule, Incidence), EngineError> {
                let schedule = ReactiveScheduler.schedule(&job_graph, &changed)?;
                Ok((schedule, job_graph.incidence()?))
            })
            .await?;
        let outcome = run_levels(
            &self.executor,
            &self.graph,
            incidence,
            schedule,
            self.outcome.store.clone(),
            token,
            self.finish,
        )
        .await?;
        self.outcome = outcome;
        self.pending.clear();
        Ok(&self.outcome)
    }

    /// The outcome of the last run of the session.
    pub fn outcome(&self) -> &Outcome<R> {
        &self.outcome
    }

    /// The graph of the session, with each table that `set_table` gave.
    pub fn graph(&self) -> &FactorGraph<R> {
        &self.graph
    }

    /// The factors whose table `set_table` changed after the last run, in the order of `FactorId` with no repeat.
    pub fn pending(&self) -> &[FactorId] {
        &self.pending
    }
}

impl<P> Session<P>
where
    P: ProbCarrier + 'static,
{
    /// The session of `graph` on `executor`, with the outcome of `run_normalized` of `graph` with `StaticScheduler` and `token`, and with no changed factor. Each `update` of it makes each job return `normalize` of the result of its rule. It returns the error of that run.
    pub async fn start_normalized(
        executor: Arc<Executor>,
        graph: FactorGraph<P>,
        token: CancellationToken,
    ) -> Result<Self, EngineError> {
        let graph = Arc::new(graph);
        let outcome = run_normalized(
            Arc::clone(&executor),
            Arc::clone(&graph),
            StaticScheduler,
            token,
        )
        .await?;
        Ok(Self {
            executor,
            graph,
            outcome,
            finish: |entries| normalize(&entries),
            pending: Vec::new(),
        })
    }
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

    /// Cancels the token of the engine, closes the tracker, and waits until each task of the tracker ended. A task whose run is polled to its end ends after each job that the run submitted ended. A task that is aborted leaves the jobs that its run submitted on the pool, and the pool job of the levels and the beliefs of its run stops as `run` states for a drop of the future.
    pub async fn shutdown(&self) {
        self.token.cancel();
        self.tracker.close();
        self.tracker.wait().await;
    }
}

#[cfg(test)]
mod tests {
    //! The private `settle` on lists of ends of jobs of beliefs: an error after a value, two errors, a panic after an error, a job that called no rule between two values, and three values. Also the private `reserved` on the result of a reservation of `usize::MAX` entries of `usize`: the error value, with the error of the reservation as its source, and its text, under the list names `"schedule"` and `"index"` with the count `usize::MAX`, and under `"tree test"` with the count 7. Also `reserved` on the result of a reservation of 3 entries.

    use std::any::Any;

    use tendrel_graph::{FactorGraph, GraphError, VarId};
    use tendrel_rules::RulesError;

    use super::{Ended, EngineError, Job, Stop, reserved, settle};

    /// What `settle` gave: `Value` with the values of its `Ok` or with the error of its `Error`, or `Panic` with the text of the payload of its `Panic`.
    #[derive(Debug, PartialEq)]
    enum Settled {
        Value(Result<Vec<u8>, EngineError>),
        Panic(String),
    }

    /// `settle` of `ended`. The payload of a `Panic` gives its text when it is a `&str` or a `String`, and a fixed note in other cases.
    fn settled(ended: Vec<(Job, Ended<u8>)>) -> Settled {
        match settle(ended) {
            Ok(values) => Settled::Value(Ok(values)),
            Err(Stop::Error(error)) => Settled::Value(Err(error)),
            Err(Stop::Panic(payload)) => {
                if let Some(text) = payload.downcast_ref::<&str>() {
                    Settled::Panic((*text).to_owned())
                } else if let Some(text) = payload.downcast_ref::<String>() {
                    Settled::Panic(text.clone())
                } else {
                    Settled::Panic("a payload that is not a text".to_owned())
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

    /// The end of a job whose rule returned `value`.
    fn value(value: u8) -> Ended<u8> {
        Ok(Some(Ok(value)))
    }

    /// The end of a job whose rule returned the error `source`.
    fn error(source: RulesError) -> Ended<u8> {
        Ok(Some(Err(source)))
    }

    /// The end of a job that called no rule.
    fn no_rule() -> Ended<u8> {
        Ok(None)
    }

    /// The end of a job whose rule panicked with the payload `text`.
    fn panicked(text: &'static str) -> Ended<u8> {
        let payload: Box<dyn Any + Send> = Box::new(text);
        Err(payload)
    }

    /// `Err` with `what`, `observed` and `expected` when the two are not `==`.
    fn same(what: &str, observed: &Settled, expected: &Settled) -> anyhow::Result<()> {
        anyhow::ensure!(
            observed == expected,
            "{what}: observed {observed:?}, expected {expected:?}"
        );
        Ok(())
    }

    #[test]
    fn settle_error_after_a_value() -> anyhow::Result<()> {
        let [v0, v1, _] = variables()?;
        let observed = settled(vec![
            (Job::Belief(v0), value(1)),
            (
                Job::Belief(v1),
                error(RulesError::InputCount {
                    expected: 3,
                    found: 2,
                }),
            ),
        ]);
        let expected = Settled::Value(Err(EngineError::Rule {
            job: Job::Belief(v1),
            source: RulesError::InputCount {
                expected: 3,
                found: 2,
            },
        }));
        same(
            "settle of [the value 1 for the belief of variable 0, InputCount for the belief of variable 1]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn settle_first_of_two_errors() -> anyhow::Result<()> {
        let [v0, _, v2] = variables()?;
        let observed = settled(vec![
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
        let expected = Settled::Value(Err(EngineError::Rule {
            job: Job::Belief(v2),
            source: RulesError::UnknownVariable { variable: 7 },
        }));
        same(
            "settle of [UnknownVariable for the belief of variable 2, InputCount for the belief of variable 0]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn settle_panic_after_an_error() -> anyhow::Result<()> {
        let [v0, v1, _] = variables()?;
        let observed = settled(vec![
            (
                Job::Belief(v0),
                error(RulesError::InputCount {
                    expected: 3,
                    found: 2,
                }),
            ),
            (Job::Belief(v1), panicked("the rule of variable 1 panicked")),
        ]);
        let expected = Settled::Panic("the rule of variable 1 panicked".to_owned());
        same(
            "settle of [InputCount for the belief of variable 0, a panic for the belief of variable 1]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn settle_job_with_no_rule_between_values() -> anyhow::Result<()> {
        let [v0, v1, v2] = variables()?;
        let observed = settled(vec![
            (Job::Belief(v0), value(1)),
            (Job::Belief(v1), no_rule()),
            (Job::Belief(v2), value(3)),
        ]);
        let expected = Settled::Value(Err(EngineError::Cancelled));
        same(
            "settle of [the value 1, a job that called no rule, the value 3]",
            &observed,
            &expected,
        )
    }

    #[test]
    fn settle_values_in_list_order() -> anyhow::Result<()> {
        let [v0, v1, v2] = variables()?;
        let observed = settled(vec![
            (Job::Belief(v0), value(5)),
            (Job::Belief(v1), value(3)),
            (Job::Belief(v2), value(9)),
        ]);
        let expected = Settled::Value(Ok(vec![5, 3, 9]));
        same("settle of [the values 5, 3 and 9]", &observed, &expected)
    }

    #[test]
    fn reserved_names_the_list_the_count_and_the_error() -> anyhow::Result<()> {
        let source = match Vec::<usize>::new().try_reserve_exact(usize::MAX) {
            Err(source) => source,
            Ok(()) => anyhow::bail!("the reservation of usize::MAX entries of usize succeeded"),
        };
        let rows = [
            (
                "schedule",
                usize::MAX,
                "no memory for the schedule list of 18446744073709551615 entries",
            ),
            (
                "index",
                usize::MAX,
                "no memory for the index list of 18446744073709551615 entries",
            ),
            (
                "tree test",
                7,
                "no memory for the tree test list of 7 entries",
            ),
        ];
        for (list, count, expected_text) in rows {
            let observed = reserved(
                list,
                count,
                Vec::<usize>::new().try_reserve_exact(usize::MAX),
            );
            let expected = Err(GraphError::Allocation {
                list,
                count,
                source: source.clone(),
            });
            anyhow::ensure!(
                observed == expected,
                "reserved for the list {list:?} with the count {count}: observed {observed:?}, expected {expected:?}"
            );
            let text = observed.map_err(|error| error.to_string());
            anyhow::ensure!(
                text == Err(expected_text.to_owned()),
                "text of reserved for the list {list:?} with the count {count}: observed {text:?}, expected Err({expected_text:?})"
            );
        }
        let observed = reserved("index", 3, Vec::<usize>::new().try_reserve_exact(3));
        anyhow::ensure!(
            observed == Ok(()),
            "reserved for the list \"index\" with a reservation of 3 entries: observed {observed:?}, expected Ok(())"
        );
        Ok(())
    }
}
