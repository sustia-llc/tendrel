//! The helpers that the test targets of the host share, copied from the helpers of the test targets of the engine: the limit of a wait, `Exact` values, the star, a gate for pool threads, the text of the payload of a panic, the collector of the mismatches of one test and a macro for a carrier with a hook in `mul`. A guard that opens a gate when it is dropped and a flag that a thread sets and another thread waits for are added, and so are the fixtures of the filter, its reference chain of `peluang::filter::step`, a streamed run of `spawn_filter` and a macro for a probability carrier with a hook in `mul`.

#![allow(
    dead_code,
    reason = "each test target that includes this file uses a part of it"
)]

use std::any::Any;
use std::fmt::Debug;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread;
use std::time::Duration;

use anyhow::Context;
use tendrel_core::Exact;
use tendrel_graph::FactorGraph;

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

/// A fixture: the cardinalities and the scope and the table of each factor over `Exact`.
pub struct Model {
    pub cardinalities: Vec<usize>,
    pub factors: Vec<(Vec<usize>, Vec<Exact>)>,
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

/// The star: four variables with the cardinalities `[2, 2, 3, 2]` and three factors, on `[1, 0]`, `[2, 1]` and `[1, 3]`.
pub fn star() -> Model {
    Model {
        cardinalities: vec![2, 2, 3, 2],
        factors: vec![
            (vec![1, 0], ints(&[1, 2, 3, 4])),
            (
                vec![2, 1],
                vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7), q(5, 1), q(6, 1)],
            ),
            (vec![1, 3], vec![q(7, 1), q(1, 4), q(2, 3), q(11, 1)]),
        ],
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

    /// Blocks the calling thread until `count` threads or more were inside `pass` together, and returns the highest count of threads inside `pass` together at that time. It is `Err` with a text that holds `timed out` when `LIMIT` passed first. It panics when the lock is poisoned.
    pub fn highest_after_wait_for(&self, count: usize) -> anyhow::Result<usize> {
        let (state, result) = self
            .changed
            .wait_timeout_while(self.state(), LIMIT, |state| state.highest < count)
            .expect("invariant: no thread panics while it holds the lock of the gate");
        anyhow::ensure!(
            !result.timed_out(),
            "the wait at the gate timed out after {LIMIT:?}: observed {} thread(s) inside `pass` together, expected {count}",
            state.highest
        );
        Ok(state.highest)
    }
}

/// Opens its gate when it is dropped.
#[must_use = "a guard that is not bound to a variable opens its gate at once"]
pub struct OpenOnDrop(pub &'static Gate);

impl Drop for OpenOnDrop {
    fn drop(&mut self) {
        self.0.open();
    }
}

/// A flag that one thread sets and another thread waits for.
pub struct Flag {
    set: Mutex<bool>,
    changed: Condvar,
}

impl Flag {
    pub const fn new() -> Self {
        Self {
            set: Mutex::new(false),
            changed: Condvar::new(),
        }
    }

    /// Sets the flag. It panics when the lock is poisoned.
    pub fn set(&self) {
        *self
            .set
            .lock()
            .expect("invariant: no thread panics while it holds the lock of the flag") = true;
        self.changed.notify_all();
    }

    /// Whether the flag is set. It panics when the lock is poisoned.
    pub fn is_set(&self) -> bool {
        *self
            .set
            .lock()
            .expect("invariant: no thread panics while it holds the lock of the flag")
    }

    /// Blocks the calling thread until the flag is set or `limit` passed, and returns whether the flag is set. It panics when the lock is poisoned.
    pub fn wait_within(&self, limit: Duration) -> bool {
        let guard = self
            .set
            .lock()
            .expect("invariant: no thread panics while it holds the lock of the flag");
        let (guard, _) = self
            .changed
            .wait_timeout_while(guard, limit, |set| !*set)
            .expect("invariant: no thread panics while it holds the lock of the flag");
        *guard
    }
}

/// The text of the payload of a panic: a `&str` or a `String`, and a fixed note in other cases.
pub fn payload_text(payload: &(dyn Any + Send)) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_owned()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "a payload that is not a text".to_owned()
    }
}

/// The mismatches of one test. Each check prints one line `OBS` with the observed value, and `finish` is `Err` with each mismatch. A drop of a collector panics when it holds a mismatch that `finish` did not report and the thread is not panicking.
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

    /// Prints one line `OBS` with `observed` and adds no mismatch.
    pub fn record<T: Debug>(&mut self, what: &str, observed: &T) {
        println!("OBS {what}: {observed:?}");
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

/// The prior of the filter model: `(1/2, 1/3, 1/6)`.
pub fn prior() -> Vec<Exact> {
    vec![q(1, 2), q(1, 3), q(1, 6)]
}

/// The transition `f` of the filter model, one row for each previous value `z`.
pub fn transition() -> Vec<Exact> {
    vec![
        q(1, 2),
        q(1, 4),
        q(1, 4),
        q(1, 3),
        q(1, 3),
        q(1, 3),
        q(0, 1),
        q(1, 2),
        q(1, 2),
    ]
}

/// The emission `g` of the filter model, one row of 2 observations for each hidden value `x`.
pub fn emission() -> Vec<Exact> {
    vec![q(3, 4), q(1, 4), q(1, 2), q(1, 2), q(1, 5), q(4, 5)]
}

/// The emission `g0`: the rows of `g` with a third observation of weight 0.
pub fn emission_g0() -> Vec<Exact> {
    vec![
        q(3, 4),
        q(1, 4),
        q(0, 1),
        q(1, 2),
        q(1, 2),
        q(0, 1),
        q(1, 5),
        q(4, 5),
        q(0, 1),
    ]
}

/// The observation sequence of length `n`: `1` at `t` when `(7 t + 3) mod 5 < 2`, and `0` in other cases.
pub fn sequence(n: usize) -> Vec<usize> {
    (0..n).map(|t| usize::from((7 * t + 3) % 5 < 2)).collect()
}

/// The filter model with 3 hidden values, `observations` observations, and each entry `lift` of the entry of the fixture.
pub fn filter_model<R: tendrel_core::ProbCarrier>(
    lift: impl Fn(&Exact) -> R,
    observations: usize,
    emission: &[Exact],
) -> anyhow::Result<Arc<tendrel_host::FilterModel<R>>> {
    let lifted = |values: &[Exact]| values.iter().map(&lift).collect::<Vec<R>>();
    Ok(Arc::new(tendrel_host::FilterModel::new(
        3,
        observations,
        lifted(&prior()),
        lifted(&transition()),
        lifted(emission),
    )?))
}

/// The peluang kernels of the filter model over `Exact`: the prior state, `f : 3 → 3` and `g : 3 → observations`.
pub fn kernels(
    observations: usize,
    emission: Vec<Exact>,
) -> anyhow::Result<(
    peluang::kernel::Kernel<Exact>,
    peluang::kernel::Kernel<Exact>,
    peluang::kernel::Kernel<Exact>,
)> {
    use peluang::finset::FinObj;
    use peluang::kernel::Kernel;
    let prior = Kernel::state(FinObj::new(3), prior())?;
    let f = Kernel::new(FinObj::new(3), FinObj::new(3), transition())?;
    let g = Kernel::new(FinObj::new(3), FinObj::new(observations), emission)?;
    Ok((prior, f, g))
}

/// The chain of `peluang::filter::step` from the prior over `Exact` with `g`: entry `t` is the column of the state after the observations `0..=t`.
pub fn reference_chain(observations: &[usize]) -> anyhow::Result<Vec<Vec<Exact>>> {
    let (mut state, f, g) = kernels(2, emission())?;
    let mut out = Vec::with_capacity(observations.len());
    for &y in observations {
        state = peluang::filter::step(&state, &f, &g, y)?;
        let column = state
            .column(0)
            .ok_or_else(|| anyhow::anyhow!("a state has no column 0"))?;
        out.push(column.to_vec());
    }
    Ok(out)
}

/// What a streamed run gave: each item in order, and the end of the task.
pub struct Streamed<P> {
    pub items: Vec<Result<tendrel_host::Posterior<P>, tendrel_host::StepError>>,
    pub end: tendrel_host::FilterEnd,
}

/// Sends `observations` through `spawn_filter(model, capacity)` from a second task while it reads the posteriors to their end, then joins the task of the filter and the sender task. Each wait is under `tokio::time::timeout` with `LIMIT`. The text of an error starts with `what`.
pub async fn stream<P: tendrel_core::ProbCarrier + 'static>(
    what: &str,
    host: &tendrel_host::Host,
    model: Arc<tendrel_host::FilterModel<P>>,
    capacity: usize,
    observations: Vec<usize>,
) -> anyhow::Result<Streamed<P>> {
    let tendrel_host::Filter {
        observations: input,
        mut posteriors,
        task,
    } = host.spawn_filter(model, capacity);
    let sender = tokio::spawn(async move {
        for y in observations {
            if input.send(y).await.is_err() {
                break;
            }
        }
    });
    let mut items = Vec::new();
    while let Some(item) = tokio::time::timeout(LIMIT, posteriors.recv())
        .await
        .with_context(|| {
            format!(
                "{what}: the stream has no item and no end within {LIMIT:?} after {} item(s)",
                items.len()
            )
        })?
    {
        items.push(item);
    }
    let end = tokio::time::timeout(LIMIT, task)
        .await
        .with_context(|| format!("{what}: the task of the filter has no end within {LIMIT:?}"))?
        .with_context(|| format!("{what}: the task of the filter did not end with a value"))?;
    tokio::time::timeout(LIMIT, sender)
        .await
        .with_context(|| format!("{what}: the sender task has no end within {LIMIT:?}"))?
        .with_context(|| format!("{what}: the sender task did not end with a value"))?;
    Ok(Streamed { items, end })
}

/// Defines the carrier `$name` over `Exact` with `Semiring` and `ProbCarrier`. Its `add`, `mul` and `div_checked` give the `Exact` result, and its `mul` runs `$hook` first.
#[allow(
    unused_macros,
    reason = "each test target that includes this file uses a part of it"
)]
macro_rules! prob_carrier_with_mul_hook {
    ($name:ident, $hook:block) => {
        carrier_with_mul_hook!($name, $hook);

        impl tendrel_core::ProbCarrier for $name {
            fn div_checked(&self, other: &Self) -> Option<Self> {
                <tendrel_core::Exact as tendrel_core::ProbCarrier>::div_checked(&self.0, &other.0)
                    .map(Self)
            }
        }
    };
}
