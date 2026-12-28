//! The helpers that the test targets of the engine share: the limit of a wait, `Exact` values and their text, the chain, the star, T3 and the triangle K with the hand marginals of the three trees, message identifiers by position, the hand levels of the star, the messages after a count of rounds from the unit messages, a `block_on` with no tokio runtime and with a limit, a gate for pool threads, the text of a panic payload, the collector of the mismatches of one test, the runtime and the pool of a configuration, and two macros: a carrier with a hook in `mul`, and one test for each configuration.

#![allow(
    dead_code,
    reason = "each test target that includes this file uses a part of it"
)]

use std::any::Any;
use std::collections::BTreeMap;
use std::fmt::Debug;
use std::pin::pin;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::{Duration, Instant};

use anyhow::Context as _;
use tendrel_core::{Exact, Semiring};
use tendrel_engine::Executor;
use tendrel_graph::{FactorGraph, FactorId, MessageId, VarId};
use tendrel_rules::{factor_to_variable, variable_to_factor};
use tokio::runtime::{Handle, RuntimeFlavor};

/// The limit of each wait of a test.
pub const LIMIT: Duration = Duration::from_secs(5);

/// The value `numer / denom`.
pub fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

/// The integer values `values`, in order.
pub fn ints(values: &[i64]) -> Vec<Exact> {
    values.iter().map(|&value| q(value, 1)).collect()
}

/// The text of `values`: the text of each value between `[` and `]`, with `, ` between two values.
pub fn show(values: &[Exact]) -> String {
    let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
    format!("[{}]", parts.join(", "))
}

/// A fixture: a name, the cardinalities, the scope and the table of each factor over `Exact`, and the hand marginal of each variable.
pub struct Model {
    pub name: &'static str,
    pub cardinalities: Vec<usize>,
    pub factors: Vec<(Vec<usize>, Vec<Exact>)>,
    pub marginals: Vec<Vec<Exact>>,
}

impl Model {
    /// The graph of the fixture, where each table entry is `lift` of the entry of the fixture.
    pub fn graph<R>(&self, lift: impl Fn(&Exact) -> R) -> anyhow::Result<Arc<FactorGraph<R>>> {
        let factors = self
            .factors
            .iter()
            .map(|(scope, table)| (scope.clone(), table.iter().map(&lift).collect()))
            .collect();
        Ok(Arc::new(FactorGraph::new(
            self.cardinalities.clone(),
            factors,
        )?))
    }
}

/// The chain: three variables of cardinality 2, factor 0 on `[0, 1]` and factor 1 on `[1, 2]`.
pub fn chain() -> Model {
    Model {
        name: "chain",
        cardinalities: vec![2, 2, 2],
        factors: vec![
            (vec![0, 1], ints(&[1, 2, 3, 4])),
            (vec![1, 2], vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7)]),
        ],
        marginals: vec![
            vec![q(319, 210), q(271, 70)],
            vec![q(10, 3), q(72, 35)],
            vec![q(16, 5), q(46, 21)],
        ],
    }
}

/// The star: four variables with the cardinalities `[2, 2, 3, 2]` and three factors, on `[1, 0]`, `[2, 1]` and `[1, 3]`.
pub fn star() -> Model {
    Model {
        name: "star",
        cardinalities: vec![2, 2, 3, 2],
        factors: vec![
            (vec![1, 0], ints(&[1, 2, 3, 4])),
            (
                vec![2, 1],
                vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7), q(5, 1), q(6, 1)],
            ),
            (vec![1, 3], vec![q(7, 1), q(1, 4), q(2, 3), q(11, 1)]),
        ],
        marginals: vec![
            vec![q(32159, 120), q(69277, 180)],
            vec![q(4959, 40), q(4760, 9)],
            vec![q(2743, 72), q(961, 60), q(2395, 4)],
            vec![q(13493, 90), q(60353, 120)],
        ],
    }
}

/// T3: four variables with the cardinalities `[2, 3, 2, 2]`, factor 0 on `[2, 0, 1]`, factor 1 on `[3, 1]` and factor 2 on `[0]`.
pub fn t3() -> Model {
    Model {
        name: "T3",
        cardinalities: vec![2, 3, 2, 2],
        factors: vec![
            (
                vec![2, 0, 1],
                ints(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
            ),
            (vec![3, 1], ints(&[2, 1, 3, 1, 4, 2])),
            (vec![0], ints(&[3, 5])),
        ],
        marginals: vec![
            ints(&[402, 1060]),
            ints(&[282, 550, 630]),
            ints(&[419, 1043]),
            ints(&[676, 786]),
        ],
    }
}

/// The triangle K: three variables of cardinality 2 and three factors, on `[0, 1]`, `[1, 2]` and `[2, 0]`. It is not a tree, and the fixture holds no marginal.
pub fn triangle_k() -> Model {
    Model {
        name: "triangle K",
        cardinalities: vec![2, 2, 2],
        factors: vec![
            (vec![0, 1], ints(&[2, 1, 0, 1])),
            (vec![1, 2], ints(&[1, 0, 0, 1])),
            (vec![2, 0], ints(&[1, 0, 0, 1])),
        ],
        marginals: vec![],
    }
}

/// The identifier of the variable at the position `index` of `graph`.
pub fn var<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<VarId> {
    graph
        .variables()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {index}"))
}

/// The identifier of the factor at the position `index` of `graph`.
pub fn fac<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<FactorId> {
    graph
        .factors()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor {index}"))
}

/// The message from the variable at the position `variable` of `graph` to the factor at the position `factor`.
pub fn vf<R>(graph: &FactorGraph<R>, variable: usize, factor: usize) -> anyhow::Result<MessageId> {
    Ok(MessageId::VariableToFactor {
        variable: var(graph, variable)?,
        factor: fac(graph, factor)?,
    })
}

/// The message from the factor at the position `factor` of `graph` to the variable at the position `variable`.
pub fn fv<R>(graph: &FactorGraph<R>, factor: usize, variable: usize) -> anyhow::Result<MessageId> {
    Ok(MessageId::FactorToVariable {
        factor: fac(graph, factor)?,
        variable: var(graph, variable)?,
    })
}

/// The four hand levels of the star, with the identifiers of `graph`.
pub fn star_levels<R>(graph: &FactorGraph<R>) -> anyhow::Result<Vec<Vec<MessageId>>> {
    Ok(vec![
        vec![vf(graph, 0, 0)?, vf(graph, 2, 1)?, vf(graph, 3, 2)?],
        vec![fv(graph, 0, 1)?, fv(graph, 1, 1)?, fv(graph, 2, 1)?],
        vec![vf(graph, 1, 0)?, vf(graph, 1, 1)?, vf(graph, 1, 2)?],
        vec![fv(graph, 0, 0)?, fv(graph, 1, 2)?, fv(graph, 2, 3)?],
    ])
}

/// Each message of `graph` after `n` rounds from the unit messages, where each entry is 1. One round makes one call of `variable_to_factor` or of `factor_to_variable` for each message, on the messages of the round before. The function reads the inputs of a call from the scopes of the graph, and it does not call `FactorGraph::inputs`. It passes the index in the `Ok` of `graph.incidence()` to `variable_to_factor`, and it is `Err` when `graph.incidence()` is.
pub fn rounds(
    graph: &FactorGraph<Exact>,
    n: usize,
) -> anyhow::Result<BTreeMap<MessageId, Vec<Exact>>> {
    let scopes: Vec<Vec<usize>> = graph.scopes().map(|(_, scope)| scope.to_vec()).collect();
    let incidence = graph.incidence()?;
    let mut held: BTreeMap<MessageId, Vec<Exact>> = BTreeMap::new();
    for (factor, scope) in scopes.iter().enumerate() {
        for &variable in scope {
            let cardinality = *graph
                .cardinalities()
                .get(variable)
                .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {variable}"))?;
            let unit = vec![<Exact as Semiring>::one(); cardinality];
            held.insert(vf(graph, variable, factor)?, unit.clone());
            held.insert(fv(graph, factor, variable)?, unit);
        }
    }
    for round in 1..=n {
        let mut next = BTreeMap::new();
        for &id in held.keys() {
            let mut reads = Vec::new();
            match id {
                MessageId::VariableToFactor { variable, factor } => {
                    for (other, scope) in scopes.iter().enumerate() {
                        if other != factor.index() && scope.contains(&variable.index()) {
                            reads.push(fv(graph, other, variable.index())?);
                        }
                    }
                }
                MessageId::FactorToVariable { factor, variable } => {
                    let scope = scopes
                        .get(factor.index())
                        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor of {id}"))?;
                    for &other in scope {
                        if other != variable.index() {
                            reads.push(vf(graph, other, factor.index())?);
                        }
                    }
                }
            }
            let mut incoming: Vec<&[Exact]> = Vec::with_capacity(reads.len());
            for read in &reads {
                let message = held.get(read).ok_or_else(|| {
                    anyhow::anyhow!(
                        "round {round}: {id} reads {read}, which the round before does not hold"
                    )
                })?;
                incoming.push(message);
            }
            let value = match id {
                MessageId::VariableToFactor { variable, factor } => {
                    variable_to_factor(graph, &incidence, variable, factor, &incoming)
                }
                MessageId::FactorToVariable { factor, variable } => {
                    factor_to_variable(graph, factor, variable, &incoming)
                }
            }
            .map_err(|error| anyhow::anyhow!("round {round}: {id} is Err({error:?})"))?;
            next.insert(id, value);
        }
        held = next;
    }
    Ok(held)
}

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

/// The value of `block_on_within` with the limit `LIMIT`.
pub fn block_on<F: Future>(future: F) -> F::Output {
    block_on_within(LIMIT, future)
}

/// The value of `future`, from polls on the calling thread with no tokio runtime. After a poll that is pending, the thread parks until the waker of the poll runs or until `limit` passed since the call. It panics with a text that holds `timed out` when a poll is pending after `limit` passed since the call.
pub fn block_on_within<F: Future>(limit: Duration, future: F) -> F::Output {
    let deadline = Instant::now() + limit;
    let waker = Waker::from(Arc::new(Unpark(thread::current())));
    let mut context = Context::from_waker(&waker);
    let mut future = pin!(future);
    loop {
        if let Poll::Ready(value) = future.as_mut().poll(&mut context) {
            return value;
        }
        let now = Instant::now();
        assert!(
            now < deadline,
            "block_on timed out: the future is pending after {limit:?}"
        );
        thread::park_timeout(deadline - now);
    }
}

struct GateState {
    open: bool,
    inside: usize,
    highest: usize,
}

/// A gate for pool threads. A call of `pass` returns after `open` ran. The gate holds the highest count of threads that were inside `pass` together.
pub struct Gate {
    state: Mutex<GateState>,
    changed: Condvar,
}

impl Gate {
    pub const fn new() -> Self {
        Self {
            state: Mutex::new(GateState {
                open: false,
                inside: 0,
                highest: 0,
            }),
            changed: Condvar::new(),
        }
    }

    /// The state of the gate. It panics when the lock is poisoned.
    fn state(&self) -> MutexGuard<'_, GateState> {
        self.state
            .lock()
            .expect("invariant: no thread panics while it holds the lock of the gate")
    }

    /// Blocks the calling thread until `open` ran. It panics when the lock is poisoned.
    pub fn pass(&self) {
        let mut state = self.state();
        state.inside += 1;
        state.highest = state.highest.max(state.inside);
        self.changed.notify_all();
        let mut state = self
            .changed
            .wait_while(state, |state| !state.open)
            .expect("invariant: no thread panics while it holds the lock of the gate");
        state.inside -= 1;
    }

    /// Opens the gate for each call of `pass`, before and after this call. It panics when the lock is poisoned.
    pub fn open(&self) {
        self.state().open = true;
        self.changed.notify_all();
    }

    /// The value of `highest_after_wait_within` with the limit `LIMIT`.
    pub fn highest_after_wait_for(&self, count: usize) -> anyhow::Result<usize> {
        self.highest_after_wait_within(count, LIMIT)
    }

    /// Blocks the calling thread until `count` threads or more were inside `pass` together, and returns the highest count of threads inside `pass` together at that time. It is `Err` with a text that holds `timed out` when `limit` passed first. It panics when the lock is poisoned.
    pub fn highest_after_wait_within(
        &self,
        count: usize,
        limit: Duration,
    ) -> anyhow::Result<usize> {
        let (state, result) = self
            .changed
            .wait_timeout_while(self.state(), limit, |state| state.highest < count)
            .expect("invariant: no thread panics while it holds the lock of the gate");
        anyhow::ensure!(
            !result.timed_out(),
            "the wait at the gate timed out after {limit:?}: observed {} thread(s) inside `pass` together, expected {count}",
            state.highest
        );
        Ok(state.highest)
    }
}

/// The text of a panic payload that is a `&str` or a `String`, and a fixed note for each other payload.
pub fn payload_text(payload: &(dyn Any + Send)) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_owned()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "a payload that is not a text".to_owned()
    }
}

/// The mismatches of one test. Each check prints one line `OBS` with the observed value, and `finish` is `Err` with each mismatch. `finish_after` also reports an error that ended the checks early. A drop of a collector panics when it holds a mismatch that `finish` did not report and the thread is not panicking.
#[derive(Default)]
#[must_use]
pub struct Failures(Vec<String>);

impl Drop for Failures {
    fn drop(&mut self) {
        if !self.0.is_empty() && !thread::panicking() {
            panic!(
                "a collector was dropped with {} mismatch(es) that `finish` did not report:\n{}",
                self.0.len(),
                self.0.join("\n")
            );
        }
    }
}

impl Failures {
    /// Adds one mismatch when `observed` is not `==` to `expected`.
    pub fn same<T: PartialEq + Debug>(&mut self, what: &str, observed: &T, expected: &T) {
        println!("OBS {what}: {observed:?}");
        if observed != expected {
            self.0.push(format!(
                "{what}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }

    /// Adds one mismatch when `observed` is not `Some` of the entries `expected`.
    pub fn entries(&mut self, what: &str, observed: Option<&[Exact]>, expected: &[Exact]) {
        let shown = observed.map_or_else(|| "no value".to_owned(), show);
        println!("OBS {what}: {shown}");
        if observed != Some(expected) {
            self.0.push(format!(
                "{what}: observed {shown}, expected {}",
                show(expected)
            ));
        }
    }

    /// `Ok` with no mismatch, and `Err` with the count and the text of each mismatch in other cases.
    pub fn finish(mut self) -> anyhow::Result<()> {
        let mismatches = std::mem::take(&mut self.0);
        anyhow::ensure!(
            mismatches.is_empty(),
            "{} mismatch(es):\n{}",
            mismatches.len(),
            mismatches.join("\n")
        );
        Ok(())
    }

    /// Adds one mismatch with `what` and the chain of `error`.
    pub fn error(&mut self, what: &str, error: &anyhow::Error) {
        println!("OBS {what}: {error:#}");
        self.0.push(format!("{what}: {error:#}"));
    }

    /// When `early` is `Err`, adds one mismatch with the text `an early error` and the chain of the error. Then it returns the value of `finish`.
    pub fn finish_after(mut self, early: anyhow::Result<()>) -> anyhow::Result<()> {
        if let Err(error) = early {
            self.error("an early error", &error);
        }
        self.finish()
    }
}

/// The runtime flavor, the worker count and the pool thread count of the configuration `config`, or `Err` for a name that is not `ct_pool1`, `ct_pool4` or `mt_pool4`.
pub fn configuration(config: &str) -> anyhow::Result<(RuntimeFlavor, usize, usize)> {
    match config {
        "ct_pool1" => Ok((RuntimeFlavor::CurrentThread, 1, 1)),
        "ct_pool4" => Ok((RuntimeFlavor::CurrentThread, 1, 4)),
        "mt_pool4" => Ok((RuntimeFlavor::MultiThread, 4, 4)),
        other => anyhow::bail!("no configuration has the name {other}"),
    }
}

/// Adds one mismatch for each of three values that is not the value of `configuration(config)`: the flavor of the tokio runtime of the calling task, its worker count, and the thread count that a job on a pool from `Executor::with_num_threads(pool)` reads.
pub async fn check_configuration(
    failures: &mut Failures,
    config: &str,
    pool: usize,
) -> anyhow::Result<()> {
    let (flavor, workers, threads) = configuration(config)?;
    let handle = Handle::current();
    failures.same(
        &format!("{config} runtime flavor"),
        &handle.runtime_flavor(),
        &flavor,
    );
    failures.same(
        &format!("{config} worker count of the runtime"),
        &handle.metrics().num_workers(),
        &workers,
    );
    let executor = Executor::with_num_threads(pool)?;
    let observed = tokio::time::timeout(
        LIMIT,
        executor.submit(tokio_rayon::rayon::current_num_threads),
    )
    .await
    .with_context(|| {
        format!(
            "check_configuration {config}: a job on a pool of {pool} thread(s) has no end within {LIMIT:?}"
        )
    })?;
    failures.same(
        &format!("{config} thread count of the pool"),
        &observed,
        &threads,
    );
    Ok(())
}

/// Defines the carrier `$name` over `Exact`. Its `add` and its `mul` give the `Exact` result, and its `mul` runs `$hook` first.
#[allow(
    unused_macros,
    reason = "each test target that includes this file uses a part of it"
)]
macro_rules! carrier_with_mul_hook {
    ($name:ident, $hook:block) => {
        #[derive(Debug, Clone, PartialEq)]
        struct $name(tendrel_core::Exact);

        impl tendrel_core::Semiring for $name {
            fn zero() -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::zero())
            }

            fn one() -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::one())
            }

            fn add(&self, other: &Self) -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::add(
                    &self.0, &other.0,
                ))
            }

            fn mul(&self, other: &Self) -> Self {
                $hook
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::mul(
                    &self.0, &other.0,
                ))
            }
        }
    };
}

/// Emits three tests with the body `$body`: `$ct1` on a current-thread runtime with `$config` of `ct_pool1` and `$pool` of 1, `$ct4` on a current-thread runtime with `ct_pool4` and 4, and `$mt4` on a multi-thread runtime of 4 workers with `mt_pool4` and 4.
#[allow(
    unused_macros,
    reason = "each test target that includes this file uses a part of it"
)]
macro_rules! configurations {
    ($ct1:ident, $ct4:ident, $mt4:ident, |$config:ident, $pool:ident| $body:expr) => {
        #[tokio::test(flavor = "current_thread")]
        async fn $ct1() -> anyhow::Result<()> {
            let ($config, $pool): (&str, usize) = ("ct_pool1", 1);
            $body
        }

        #[tokio::test(flavor = "current_thread")]
        async fn $ct4() -> anyhow::Result<()> {
            let ($config, $pool): (&str, usize) = ("ct_pool4", 4);
            $body
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
        async fn $mt4() -> anyhow::Result<()> {
            let ($config, $pool): (&str, usize) = ("mt_pool4", 4);
            $body
        }
    };
}
