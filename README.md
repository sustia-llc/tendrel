# tendrel

A message-passing inference engine in Rust, beside a Lean 4 library over
Mathlib under `lean/`. The engine computes the beliefs of a factor graph with
the sum-product rules, over a carrier of the trait `Semiring`. The Lean
library states and proves what those rules give. `THEOREM_MAP.md` is the
bridge: it pairs a Lean theorem of the library with a Rust witness test. A
theorem with no row has the line `-- WITNESS: none (<reason>)` above it.

Anchor of record: F. R. Kschischang, B. J. Frey and H.-A. Loeliger, *Factor
graphs and the sum-product algorithm*, IEEE Trans. Inf. Theory 47(2), 2001,
DOI 10.1109/18.910572. Citations use its equation, section, example and
figure numbers.

## Status

The repo is parked since 2027-01-01: no further phase is scheduled, and the
open issues stay open. What is proved is the Lean library, and
`THEOREM_MAP.md` pairs 30 of its theorems with a Rust test. The engine is
tested and not proved: the map has no row for a test of `tendrel-engine` or
of `tendrel-host`.

## Results

Release `v0.6.18` proves these statements under `lean/Tendrel/`. The gate
`scripts/check_lean_source.py` fails on a `sorry` term in the Lean sources.
The gate `scripts/print_axioms.py` fails on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

- `FactorGraph V F R` is a factor graph on variables `V` and factors `F` with
  values in `R`. `marginal` is the sum, over the full assignments with one
  fixed value, of the product of the factors.
- `eliminate v` is the graph without the variable `v`. With `v` in the scope
  of one factor only, the marginals of the smaller graph are the marginals of
  the graph (`FactorGraph.marginal_eliminate`). On the graph `chain` over
  `ℕ`, with `v` in two scopes, one marginal differs
  (`marginal_eliminate_chain_one_ne`).
- `step` is one round of the two sum-product rules on all messages, and
  `iterate n` is `n` rounds from the unit messages. On `chain`, one round
  gives the message from a factor as a sum over the other variable (equation
  (6)). It gives the message from a variable as the message of its other
  factor (equation (5)). Three more theorems give the messages after one
  round and after three rounds on `pair` and `chain`.
- On a graph whose incidence graph is a tree, the belief after `n` rounds is
  the marginal, for `n + 1` the count of the nodes or more
  (`FactorGraph.belief_iterate_eq_marginal`). The statement also holds from
  each start in place of the unit messages
  (`FactorGraph.belief_iterate_step_eq_marginal`).
- The incidence graph of `chain` is a tree, and the belief on `chain` after
  four or more rounds is the marginal.
- Two countermodels give a belief that is not the marginal. One is in a chain
  after one round. One is in the graph `apart` after each count of rounds:
  its incidence graph has no cycle, and it is not connected.
- `triangle` is a graph of three factors on three variables. Its incidence
  graph is connected, and it has a cycle. One round from the zero messages
  gives the zero messages. `triangleK` is a triangle over `ℕ`. Its belief at
  the variable `0` is not the marginal, after each count of rounds from the
  unit messages (`belief_iterate_triangle_zero_ne`).

`THEOREM_MAP.md` has rows for the joint state of a factor graph over the
nonnegative rationals, and for the normalised belief with evidence at one
variable. On a tree, with evidence of mass that is not 0, and after a count
of rounds that is not less than the count of the variables and the factors,
the belief over its sum is the mass of peluang's `FinStoch.cond` on the state
of the evidence variable and the query variable. At evidence of mass 0,
`normalize` returns the error `ZeroSum`, and peluang's `conditional` returns
the uniform column.

At `v0.6.18`, the Lean library holds 83 theorems in seven modules, and
`THEOREM_MAP.md` has 30 rows. Each row pairs one theorem with a Rust test.
Fifty-three theorems have an opt-out line and no row. Twelve are scope facts
of a Lean fixture, two are graph facts of a Lean fixture, one is the total of
a Lean fixture, and thirty-eight are proof steps. `cargo nextest run` runs
368 tests.

![The modules of the Lean library](docs/diagrams/lean-modules.svg)

![A Lean theorem, its row, its witness](docs/diagrams/bridge.svg)

## Timing against RxInfer

On 2027-01-01, tendrel at `v0.6.18` (commit `1679fcb`) and RxInfer `6.2.0`
computed the smoothed beliefs of the same hidden Markov models, with `K`
hidden states, `K` symbols and `T` steps. On each of the six cells the median
of tendrel is below the median of RxInfer, by a factor of 1.6 to 4.2.

![The time of one call on six cells](docs/diagrams/rxinfer-times.svg)

| K | T | tendrel, ms | RxInfer, ms | ratio | tendrel, µs per step | RxInfer, µs per step |
|---|---|---|---|---|---|---|
| 4 | 1024 | 5.47 (5.39 to 5.53) | 14.8 (14.7 to 15.1) | 2.7 | 5.3 | 14.5 |
| 4 | 4096 | 20.4 (20.1 to 21.4) | 82.0 (81.6 to 86.0) | 4.0 | 5.0 | 20.0 |
| 4 | 16384 | 88.0 (87.4 to 88.3) | 372 (367 to 380) | 4.2 | 5.4 | 22.7 |
| 16 | 1024 | 12.3 (12.2 to 12.4) | 19.6 (19.5 to 20.3) | 1.6 | 12.0 | 19.2 |
| 16 | 4096 | 49.6 (49.1 to 49.8) | 101 (101 to 103) | 2.0 | 12.1 | 24.7 |
| 16 | 16384 | 205 (203 to 206) | 459 (444 to 469) | 2.2 | 12.5 | 28.0 |

A time is the median of five run medians, with the lowest and the highest run
median in parentheses. A run median is over 15 calls, after 2 warm-up calls.
The ratio is the time of RxInfer over the time of tendrel. The time per step
is the median over `T`.

The time of tendrel is that of `run_normalized` on a built graph, on a pool
of one thread. The time of RxInfer is the inference span of `infer`, on one
Julia thread. Neither holds the build of the model. tendrel's process also
has a tokio runtime of two workers, which run no rule, and the BLAS thread
count of Julia is not set. Each call on each side was checked against the
forward-backward posteriors within `1e-14`.

What the numbers do not show:

- Another model: the six cells are one model family at one seed.
- Another machine: each run was on one Intel Xeon Gold 6238 at 2.10 GHz,
  with the governor `powersave`.
- A gain from threads: on each cell tendrel is slower on a pool of 22 threads
  than on a pool of one, and RxInfer ran on one thread only.

The source of the run, at that tag:
[`crates/bench/benches/grid.rs`](https://github.com/sustia-llc/tendrel/blob/v0.6.18/crates/bench/benches/grid.rs)
for tendrel, and
[`crates/bench/julia/hmm.jl`](https://github.com/sustia-llc/tendrel/blob/v0.6.18/crates/bench/julia/hmm.jl)
for RxInfer. The commands, from the root of the workspace, each run five
times by `hyperfine`:

```sh
cargo bench --locked -p tendrel-bench --bench grid -- rxinfer
LOG_USING_RXINFER=false julia --project=crates/bench/julia -t 1 crates/bench/julia/hmm.jl time <K> <T> 1
```

[`crates/bench/results/2027-01-01-rxinfer.md`](crates/bench/results/2027-01-01-rxinfer.md)
holds the full commands, the machine and the five run medians of each cell.
The files beside it also hold the time of the whole call on each side, with
the build of the model.

## The engine

The crate `tendrel-engine` runs the two rules on a factor graph by a
schedule. A schedule is a list of levels, and a level is a list of messages.
`levels` of `tendrel-graph` gives the schedule of a tree: a message with no
input is in level 0, and each other message is one level after the highest
level of its inputs.

The function `run` submits two jobs. The first job asks the scheduler for
the schedule. The second job does the levels and the beliefs. For each
level in order, it reads the inputs of the level and runs the rule of each
message of the level on the pool. After the last level, it runs the rule
of each belief. A job runs on the rayon thread pool of an `Executor`. A
run that returns an `Outcome` submits 2 jobs. The run returns an
`Outcome`, with the beliefs and with each message.

The first job of `run` also builds an `Incidence`, an index of the graph.
The index lists the factors of each variable and holds the result of the
tree test. A run reads the inputs of each message and of each belief from
it. The rules `variable_to_factor` and `belief` read from it the count of
their inputs.

The function `run_schedule` takes a schedule from its caller. It submits
one job that builds the index, and then the second job of `run`. It returns
`NotATree` for a graph that is not a tree. The index, the tree test,
`levels` and `ReactiveScheduler` reserve the lists that they build. A
refused reservation is `GraphError::Allocation`, which names its list as
`"index"`, `"tree test"` or `"schedule"`: `run_schedule` returns it in
`EngineError::Graph`, and a scheduler returns it in `ScheduleError::Graph`.

A run whose future is polled to its end awaits its second job. That job
goes on to the next level after the rule of each message of a level ended.
Then the first panic of a rule of the level, in list order, resumes in the
run. If no rule panicked, the first error of a rule returns as
`EngineError::Rule`, with the message or the variable that failed. A task
that is aborted, and a future that is dropped, leave their submitted jobs
on the pool.

A run reads its cancellation token before the schedule. The second job
reads a child of that token before each level and before the beliefs. It
also reads the child before the rule of each message and of each belief,
and calls no rule for one when it finds the child cancelled. If no rule of
that level panicked or returned an error, the run then returns `Cancelled`.
A drop of the future while it awaits the second job cancels the child and
not the token. The job then calls no rule for a message or a belief that
it starts after the drop, and its result is dropped.

On a pool of 2 or more threads, a thread that waits for the rules of a
level or of the beliefs can run another job of the same `Executor`. The
run then ends only after that job returns, and that job can be the second
job of another run. The test `a_run_waits_for_a_job_of_another_run` holds
this case.

`run` and `run_schedule` are async functions. The tests
`star_with_no_runtime` and `star_schedule_with_no_runtime` drive them with
no tokio runtime. `Engine::spawn_run` spawns one run as a task on a tokio
runtime. `Engine::shutdown` cancels the token of the engine and waits for
each spawned run.

`f64` implements `Semiring` and `ProbCarrier`, so each rule and `run`
take a graph over `f64`. No row of `THEOREM_MAP.md` is on `f64`: each
witness test runs on `Exact`. `run_normalized` does the steps of `run`,
and each job divides its message or its belief by its sum. It returns
`EngineError::Rule` with `ZeroSum` when a message or a belief has the
sum zero. The test target `differential` compares a run on `f64` with a
run on `Exact`, on 400 generated trees and on 8 chains of up to 256
variables. The bound of a belief entry is `E * 2^-52` times the exact
value, where `E` counts the rounded operations of that belief. The
bound is for table entries that are not negative, in a run with no
subnormal and no infinite value. On a long chain, `run` on `f64` loses
its values to underflow. The test `skewed_chain_underflows` holds a
chain of 537 variables where `normalize` of the `f64` belief of variable
536 is `[0, 1]`, and the exact value is `[1/4, 3/4]`. `run_normalized` returns
`[0.25, 0.75]` on the chains of that test.

The Lean library has no theorem about a schedule of levels:
`rg -i 'level|schedul' lean/Tendrel` prints nothing. The engine tests compare
a run on three trees with hand values and with the brute-force marginal.
They also compare each message of a run with the message after `n` rounds of
the two rules. One test runs the engine on a chain with evidence at one
variable, and compares `normalize` of a belief with hand values.
`THEOREM_MAP.md` has no row for a test of the engine:
`rg 'crates/engine' THEOREM_MAP.md` prints nothing.

`ReactiveScheduler` is the second scheduler. For a list of changed
factors, it schedules the messages that the change affects. A message is
affected when it goes from a changed factor, or when an input of it is
affected. A message to a changed factor from a variable in no other factor
is affected too. A message with no affected input is in level 0. Each
other message is one level after its highest affected input.

`Session` holds a graph and the outcome of its last run. `set_table` gives
a factor a new table and adds it to the list of changed factors. `update`
runs the reactive schedule from the stored messages, and computes each
belief again. It keeps the new outcome on `Ok` only. After an error or a
cancel, the graph, the outcome and the list are as before the call.

The test targets `reactive` and `session` compare these runs with the
static run, on generated trees. The comparison is `==` on `Exact` and bit
for bit on `f64`. They also pin the levels and the job count of an update.
No row of `THEOREM_MAP.md` is on these tests.

![The four crates and the steps of one engine run](docs/diagrams/engine-run.svg)

## The hidden Markov model

`HmmModel` of `tendrel-graph` is a hidden Markov model over a carrier. It
holds a start vector, a transition and an emission, each a flat table in
row-major order. `HmmModel::new` checks the three table lengths and no
entry. `HmmModel::to_graph` builds the factor graph of the model over a
list of symbols. Variable `t` is the hidden state at step `t`. Variable 0
carries the start vector and the emission of the first symbol.

A run of `run_normalized` on that graph gives the smoothed belief of each
step. The filtered posterior of step `t` is the belief of the last variable
of the graph over the symbols `0..=t`. `to_graph` returns `NoSymbols` for
an empty list. It returns `Symbol` for the first symbol that is not below
the symbol count of the model.

`FilterModel` of `tendrel-host` starts one transition earlier: its prior is
on the step before the first observation. The test
`orders_are_one_transition_apart` compares the two on `Exact`. With a prior
whose product with the transition is the start vector, each posterior of
the filter is that last belief.

The test `the_exact_run_at_k4_t8_is_within_the_bound` runs the cell
`K = 4`, `T = 8` of `tendrel-bench` on `Exact` and on `f64`. Each exact
belief entry is within `HMM_BOUND` of the posterior file and of the `f64`
run. `to_f64` of `num_traits::ToPrimitive` gives the `f64` value of an
`Exact` entry. `THEOREM_MAP.md` has no row for a test of `HmmModel`:
`rg -i 'hmm' THEOREM_MAP.md` prints nothing.

## Scaling measurements

`crates/bench` holds the package `tendrel-bench`. Its library has
three uniform models: `uniform_chain`, `uniform_tree` and `uniform_star`. Each
table entry of a model is `1 / c`, where the cardinality `c` is a power
of two. On each model, each belief entry of `run` is 1. On the chain
and on the tree, each belief entry of `run_normalized` is `1 / c`.
`measure` times the calls of one cell with `Instant`. A cell names a
model, a carrier, `run` or `run_normalized`, the flavor and the worker
count of a tokio runtime, and the thread count of the pool. After each
call, `measure` compares each belief entry with its value above, by
bits on `f64`. The kind `build_run_normalized` is `run_normalized` with
the build of the graph inside the clock.

The fourth model, `Family::Hmm`, is a hidden Markov model with known
parameters. The script `crates/bench/julia/hmm.jl` draws it, writes it to
`crates/bench/julia/data/`, and writes the forward-backward posteriors
beside it. `measure` reads those files and checks each belief entry
within `HMM_BOUND` (`1e-14`) of its posterior. It builds the graph with
`HmmModel::to_graph`. `read_hmm_cell` returns the model, the symbols and
the posteriors of one cell as `HmmData`. The same script times
RxInfer `6.2.0` on those files; it needs Julia and the manifest of
`crates/bench/julia/`.

A cell of the kind `update` or `update_normalized` times a `Session` update
from the outcome of the model before a change of the table of factor 0. Its
beliefs are checked against hand values. With `Drive::Spawned` it runs on
`tokio::spawn`, not on the tracker of an engine.

The bench `cells` runs criterion over `measure`: the time of an iteration
is the time that `measure` records for one call of the engine. A belief that
fails its check fails the bench, and so does a last sample whose count of
pool jobs is not 2. It has 14 cells. 12 are
`run_normalized` on the hidden Markov model, at `K` in 4 and 16, `T` in
1024, 4096 and 16384, and a pool of 1 and of 22 threads. Two are
`update_normalized` on `uniform_tree(9, 2)`, at the same two pools.
`cargo bench --bench cells` compares a run with the saved one under
`target/criterion/`. `cargo test --bench cells` calls `measure` once for
each cell, with two warm-up calls and one sample, and prints no time.

The bench `grid` runs the rows of one grid in order and writes a header line
and one line for each row: the cell, the least, the median and the greatest
time of its samples, and the counts of the levels, the messages, the pool
jobs and the rule calls. Its grid `rxinfer` takes the 12 cells of the hidden
Markov model of the bench `cells`. A belief that fails its check ends the
bench with an error that names the row. The command is
`cargo bench --locked -p tendrel-bench --bench grid -- <grid>`, where
`<grid>` is one of these:

- `smoke`: nine small cells, with 1 warm-up call and 3 samples. Each other
  grid has 2 warm-up calls and 15 samples. `cargo test --bench grid` runs
  `smoke`, and so does CI.
- `size`: 19 models of growing size, at a pool of 1 and of 22 threads.
- `update`: the 19 models of `size` at a pool of 22 threads, each with a run
  after the change of a table and with the update of a `Session`.
- `cores`: four models, each at seven pool sizes from 1 to 44.
- `workers`: one tree, at five tokio runtimes and with no spawn.
- `kind`: `run` and `run_normalized` on one tree, and `run` on `Exact`.
- `reference`: one tree and one chain.
- `rxinfer`: the 12 cells of the hidden Markov model, each on a built graph
  and with the build of the graph inside the clock.

The bench `rules` counts the instructions of one call of a rule with
gungraun: `variable_to_factor` and `belief` on `uniform_star`, and
`factor_to_variable` on a transition of the hidden Markov model. It needs
`valgrind` and the binary `gungraun-runner` of the version of `gungraun` in
`Cargo.lock`. CI checks this bench with clippy and does not run it.

`crates/bench/results/` holds the lines of earlier timing runs, each with
its command, its commit and its machine. A time in that folder is for
that commit on that machine. The commands of the tendrel lines up to
2026-12-30 use the example `scaling`, which the commit of each file holds.
The bench `grid` has the grids of that example, and the lines of 2027-01-01
are from it. The commands of the files
`jl-*` use `crates/bench/julia/hmm.jl`. No row of `THEOREM_MAP.md` is on a test of
this crate.

On `f64`, `run_normalized` returns `EngineError::Rule` with `ZeroSum`
on `uniform_star(1076, 2)` and on `uniform_star(1077, 2)`. On `Exact`,
it gives `[1/2, 1/2]` at each variable of `uniform_star(1077, 2)`. The
test `star_underflows_under_run_normalized` holds these rows. Variable
0 of that model is in each factor, and a product of 1075 entries `0.5`
is 0 on `f64`.

## The host

`crates/host` holds the package `tendrel-host`. Its `Host` runs on the
tokio runtime of its caller, and it builds no runtime and no pool. It
holds a root token, a tracker of its own tasks, and an `Engine` whose
token is a child of the root. `spawn_filter` is the streaming run, the
Bayes filter of a `FilterModel`. Observations come in and posteriors go
out, each through a bounded `mpsc` channel. Before the cancel, a sender
and the task wait for a free slot. Each step is one `run_normalized` of
a graph of two variables, spawned on the engine. The stream ends after
the first error item; an observation of mass 0 fails with `ZeroSum`.
After the cancel of the root token, the queued observations are
dropped, and so are the items `Err(Run)` with the source `Cancelled`.
A run whose task handle ends as cancelled gives that item too. Any other
item of a step that ended is sent when a slot is free, and dropped
otherwise.
`shutdown_within(bound)` cancels the root, closes both trackers, and
then waits at most `bound`. Its report gives `drained` and
`remaining`, the count of the live tasks of the host and of the runs of
the engine. It counts no pool job. When the bound elapses, a pool job
inside a rule has not returned. Its result goes nowhere. The tests of the
filter compare each posterior with `peluang::filter::step`. No row of
`THEOREM_MAP.md` is on a test of this crate.

The caller sets both counts. After the build of a multi-thread runtime of
`w` workers and a pool of `p` threads, the example `host` asserts that the
process has `1 + w + p` threads. With the argument `signal`, it asserts
that the registration of `ctrl_c` adds none. The jobs of a run go to the pool, so the pool count sets
how many jobs run at once.

## The dependency on peluang

tendrel takes `sustia-llc/peluang` at the tag `v0.5.26`, for Lake and for
Cargo. peluang states and proves almost-sure equality, the conditional
`cond` of `FinStoch` and the uniqueness of a conditional up to almost-sure
equality. Its `THEOREM_MAP.md` at that tag pairs each one with a Rust test.
`THEOREM_MAP.md` of tendrel has no row for a theorem of peluang. The Lean
library imports two modules of `Peluang`:
`Peluang.Instances.FinStoch.Markov` and
`Peluang.Instances.FinStoch.Conditional`. `tendrel-core` and `tendrel-rules`
take the Cargo dependency.

The Gaussian code of the releases `v0.6.9` to `v0.6.15` is in peluang since
its tag `v0.5.24`: the module `gaussian`, the Lean module `Peluang.Gaussian`
and the crate `peluang-sensors`.

## Architecture

- `Cargo.toml`: the workspace root, with no package.
- `crates/core`: the package `tendrel-core`, with the traits `Semiring` and
  `ProbCarrier`, the exact rational carrier `Exact` and the min-plus carrier
  `Tropical`, and the `impl` blocks of `Semiring` and `ProbCarrier` for
  `f64`. `ProbCarrier` is a `Semiring` with the method `div_checked`.
  `Exact` and `f64` implement it, and `Tropical` does not.
- `crates/graph`: the package `tendrel-graph`.
  - `FactorGraph` and its tree test `is_tree`, with the error type
    `GraphError`.
  - `MessageId`, `Schedule` and `levels`.
  - `FactorGraph::inputs` and `FactorGraph::belief_inputs`, the messages that
    a message or a belief reads.
  - `Incidence`, an index of a graph from `FactorGraph::incidence`.
  - `FactorGraph::with_table`, a copy of a graph with one new table.
  - `HmmModel`, `HmmError` and `HmmModel::to_graph`: a hidden Markov model
    and its graph over a list of symbols.
- `crates/rules`: the package `tendrel-rules`.
  - `brute_force_marginal` and `brute_force_joint`.
  - The two rules `variable_to_factor` and `factor_to_variable`, and
    `belief`.
  - `normalize`: a list of values over its sum, with the error `ZeroSum` at
    a sum of zero and at a value with no quotient by the sum.
  - `joint_state`: the joint of a graph as a state of peluang.
  - `brute_force_conditional`: a column of peluang's `conditional` for
    evidence at one variable.
  - The error types `RulesError` and `ReferenceError`.
- `crates/engine`: the package `tendrel-engine`.
  - `Executor`: a rayon thread pool with a count of the submitted jobs.
  - `Scheduler`: a sealed trait, with the implementations `StaticScheduler`
    and `ReactiveScheduler`.
  - `Session` and `SessionError`: a graph with the outcome of its last run,
    and its update after a change of tables.
  - `run`, `run_schedule`, `run_normalized`, `Outcome`, `EngineError` and
    `Job`.
  - `Engine`: a cancellation token and a tracker of the spawned runs, with
    the count `running` and the state `is_closed`.
  - `examples/factor_tree.rs`: one run on the factor graph of Example 1 of
    the paper.
- `crates/bench`: the package `tendrel-bench`.
  - The models `uniform_chain`, `uniform_tree` and `uniform_star`, and
    the hidden Markov model `Family::Hmm`.
  - `Cell`, `Measurement`, `measure` and `BenchError`.
  - `hmm_cells`: the 12 cells of `Family::Hmm` of the bench `cells` and of
    the grid `rxinfer`.
  - `read_hmm_cell` and `HmmData`: the model, the symbols and the
    posteriors of one cell of `Family::Hmm`.
  - `benches/cells.rs`: 14 cells of `measure` under criterion.
  - `benches/grid.rs`: eight grids of `measure`, one line for each row.
  - `benches/rules.rs`: six calls of a rule under gungraun.
  - `julia/`: the script `hmm.jl`, its Julia project, and the model files.
  - `results/`: the lines of the timing runs.
- `crates/host`: the package `tendrel-host`.
  - `Host`: a root token, a tracker, an engine, `spawn_filter`, `shutdown`
    and `shutdown_within`.
  - `FilterModel`, `Filter`, `Posterior`, `StepError` and `FilterEnd`: the
    model, the channel ends, the items and the end of the filter.
  - `ShutdownReport`: `drained` and `remaining`.
  - `examples/host.rs`: a runtime of `<workers>` workers, a pool of
    `<pool>` threads, a filter stream of `<observations>` observations,
    the report of the shutdown, and `ctrl_c` with the argument `signal`.
- `crates/rules/tests/formalization_lean/`: the witness tests, each with the
  line `/// THEOREM_MAP: <id>`.
- `lean/`: the Lake project, pinned by `lean/lean-toolchain`,
  `lean/lakefile.lean` and `lean/lake-manifest.json`. `lean/Tendrel.lean` is
  the library root, and `lean/Tendrel/` holds the modules `Belief`,
  `Conditional`, `Cycle`, `FactorGraph`, `Fixtures`, `Joint` and
  `SumProduct`.
  `lean/TendrelLint.lean` is a build-time linter for the test library
  `lean/TendrelTest/`.
- `THEOREM_MAP.md`: Lean theorem, Rust test, anchor.
- `scripts/check_theorem_map.py`: the coverage rule between the library, the
  map and the folder `crates/<dir>/tests/formalization_lean/` of each
  workspace member.
- `scripts/print_axioms.py`: the axioms of each constant of the library,
  against the allowlist `propext`, `Classical.choice`, `Quot.sound`. It also
  fails on a constant of the library that has a declaration range and one
  of the kinds `opaque`, `unsafe`, `partial`, `implemented_by` and `extern`.
- `scripts/probe_selftest.py`: `print_axioms.py` against a planted module of
  `sorry` and `native_decide` constants and of `opaque`, `partial`,
  `unsafe`, `implemented_by` and `extern` declarations.
- `scripts/check_lean_source.py`: `sorry`, `admit`, `native_decide` and
  `sorryAx` terms, the words `native`, `opaque`, `unsafe`, `partial`,
  `implemented_by` and `extern`, and `axiom` declarations in the sources
  under `lean/`. `partial` is allowed in `lean/TendrelLint.lean`.
- `scripts/check_lake_log.py`: `warning:` lines, `error:` lines and the
  count of audit lines in a `lake build` log. A log in which the audit
  module was replayed counts no audit line.
- `THEOREM_MAP.lock`: one line per statement of the closure of the
  `THEOREM_MAP.md` rows, with its id, its kind, a hash of the statement and
  its print, under a header with the Lean, Mathlib and peluang pins.
- `lean-bridge.toml`: names the package `Peluang` in `stack_libraries`, so
  its constants are in the scope of the closure.
- `scripts/check_fingerprints.py`: the lines of the closure, computed from
  the built library, against `THEOREM_MAP.lock`. A difference is one
  failure line in the state `no tracked line`, `changed`, `stale`,
  `no statement` or `malformed`. A Mathlib tag of `lean/lakefile.lean` that
  is not the `inputRev` of `lean/lake-manifest.json` is a failure. `--init`, `--accept <id>[,<id>…]` and
  `--refresh` write the file; `--show <id>[,<id>…]` prints a statement.
  Its hash functions are from CausalSmith, under Apache-2.0
  (`THIRD-PARTY.md`).
- `scripts/fingerprint_selftest.py`: `check_fingerprints.py` against a
  planted module whose hypothesis, binder kind and definition value are
  changed, each a `changed` line, and whose binder name is changed, no
  line.
- `scripts/lakefile_names.py`: the module that reads the three library names
  from `lean/lakefile.lean` for the other scripts.
- `scripts/check_copies.py`: each file that `scripts/lean-bridge.sha256`
  lists, against the sha256 hash of its line.
- `scripts/check_model.py`, `scripts/model_files.py`,
  `scripts/model_selftest.py` and `scripts/regenerate_model.py`: the gates
  of a model root. This repo has none.
- `scripts/lean-bridge.sha256`: the list of the files that the plugin
  `lean-bridge` writes, each with its sha256 hash. They are the files
  `scripts/*.py`, `lean/TendrelLint.lean`, `Audit.lean`, `Lint.lean` and
  `Plant/*.lean` under `lean/TendrelTest/`, and the workflow files
  `.github/workflows/lean.yml` and `.github/workflows/theorem-map.yml`. Its
  first line holds the plugin version.

## WebAssembly

CI checks the library of `tendrel-core` on `wasm32-unknown-unknown` and on
`wasm32-wasip1`, with `cargo check --lib`. The other five crates have no
wasm check.

## Requirements

- Rust per `rust-toolchain.toml`, and `cargo-nextest`.
- Lean 4 through `elan`. elan reads the toolchain from `lean/lean-toolchain`.
- Python 3.12 or later for the scripts.

## Test

```sh
# Rust
cargo fmt --all --check
cargo clippy --all-targets -- -D warnings
cargo nextest run
cargo run --locked -p tendrel-engine --example factor_tree
cargo test --locked -p tendrel-bench --bench cells
cargo test --locked -p tendrel-bench --bench grid
cargo run --locked -p tendrel-host --example host -- 2 4 1000 signal
cargo check --locked --lib -p tendrel-core --target wasm32-unknown-unknown
cargo check --locked --lib -p tendrel-core --target wasm32-wasip1
# scripts and bridge (no Lean needed)
python3 -I scripts/check_copies.py
sha256sum --check --strict scripts/lean-bridge.sha256
python3 -I scripts/test_lakefile_names.py
python3 -I scripts/test_check_copies.py
python3 -I scripts/test_check_theorem_map.py
python3 -I scripts/test_print_axioms.py
python3 -I scripts/test_check_lean_source.py
python3 -I scripts/test_probe_selftest.py
python3 -I scripts/test_check_lake_log.py
python3 -I scripts/test_check_fingerprints.py
python3 -I scripts/test_fingerprint_selftest.py
python3 -I scripts/test_model_files.py
python3 -I scripts/test_regenerate_model.py
python3 -I scripts/test_check_model.py
python3 -I scripts/test_model_selftest.py
python3 -I scripts/check_lean_source.py
python3 -I scripts/check_theorem_map.py
# Lean (each lake command runs with lean/ as the working directory)
env -C lean lake exe cache get
env -C lean lake build --no-build Mathlib
rm -f lean/.lake/build/lib/lean/TendrelTest/Audit.trace
env -C lean lake build > lean/.lake/lake-build.log 2>&1   # must exit 0
python3 -I scripts/check_lake_log.py lean/.lake/lake-build.log   # must exit 0
python3 -I scripts/print_axioms.py
python3 -I scripts/probe_selftest.py
python3 -I scripts/check_fingerprints.py
python3 -I scripts/fingerprint_selftest.py
```

## Examples

`crates/engine/examples/factor_tree.rs` runs the engine on the factor graph
of Example 1 of the paper (equation (2), Fig. 1), on `Exact` values through
the public API. The file holds the tables of the five factors. The example
prints the levels that `levels` gives for the graph, the belief of each
variable in a run with `StaticScheduler`, and the count of the pool calls.
Level `k` holds the messages of step `k + 1` of Fig. 7 of the paper. The
example returns an error when a level, a belief, the count of the messages
of the run or the count of the pool calls is not the expected value in the
file, and when a belief is not the `brute_force_marginal` of its variable.
CI runs it.

```sh
cargo run --locked -p tendrel-engine --example factor_tree
```

## Documentation

`cargo doc --no-deps --open`. `THEOREM_MAP.md` says which test pins which
theorem.

## Acknowledgments

`tendrel-core`, `tendrel-rules` and the Lake project depend on
[`sustia-llc/peluang`](https://github.com/sustia-llc/peluang) (MIT) at the
tag `v0.5.26`. The Lake project files, the trait shape of `Semiring`, the
signature of `div_checked` and the type `Executor` are adapted from it. The
gate scripts, the lint, the test shell and the `lean` and `theorem-map`
workflows come from the plugin `lean-bridge` (MIT). See `THIRD-PARTY.md`.
Mathlib's `SimpleGraph`, with `IsTree` and `IsAcyclic`, is
the foundation of the tree statement.

## License

MIT. See `LICENSE` and `THIRD-PARTY.md`.
