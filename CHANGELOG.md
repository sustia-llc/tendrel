# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

## [0.6.18] - 2027-01-01

### Added

- The bench `grid` of `tendrel-bench`, with the eight grids of the former
  example `scaling`: `smoke`, `size`, `cores`, `workers`, `kind`,
  `reference`, `update` and `rxinfer`. It writes the header line and the 19
  columns of that example. `cargo test --bench grid` runs `smoke`.
- `hmm_cells` of `tendrel-bench`: the 12 cells of `Family::Hmm` that the
  bench `cells` and the grid `rxinfer` measure.
- The workflow `rust` runs `cargo test --bench grid`.

### Changed

- The pin of peluang moves to `v0.5.26`, for Lake and for Cargo. No
  statement line of `THEOREM_MAP.lock` changes.
- `Cargo.lock` holds `thiserror` `2.0.31` and `anyhow` `1.0.106`.

## [0.6.17] - 2026-12-29

### Added

- Tests of `add`, `mul` and `div_checked` on `Exact` values that are not
  reduced or have a negative denominator.
- Tests of the two benches of `tendrel-bench`: the time that `cells` gives
  to criterion, its 14 cells, and the inputs of `rules` against the messages
  of `run_normalized`.
- A test of the text of each value of `Family`, `Carrier`, `Kind`, `Drive`
  and `Flavor`.

### Changed

- The bench `cells` panics when the last sample of a measurement did not
  make 2 pool jobs.
- In tests of the engine and of the host, an early error is reported beside
  an earlier mismatch, and a host test that holds a job at a gate opens the
  gate when it returns early.
- The caption of `Conditional` in the diagram of the Lean modules is on two
  lines.
- `Cargo.lock` holds `tokio` `1.55.1` and `thiserror` `2.0.27`.

## [0.6.16] - 2026-12-29

### Removed

- The crate `tendrel-gaussian`. `sustia-llc/peluang` holds its code since the
  tag `v0.5.24`, in the module `peluang::gaussian`. The cases of
  `GaussianError` are variants of `peluang::error::Error` there: `Length`,
  `SizeOverflow` and `Index` are `DataLength`, `TooLarge` and
  `NoSuchCoordinate`, and the other three keep their names.
- The crate `tendrel-sensors`. It is the crate `peluang-sensors` of
  `sustia-llc/peluang`, under `crates/sensors`, since the same tag. The
  variant `SensorsError::Gaussian` is `SensorsError::Peluang` there.
- The Lean module `Tendrel.Gaussian` and its three rows of `THEOREM_MAP.md`.
  At the same tag of peluang it is `Peluang.Gaussian`, and the three
  theorems keep their names in the namespace `ProbabilityTheory.Gaussian`.

## [0.6.15] - 2026-12-29

### Added

- The bench `cells` of `tendrel-bench`: criterion `0.8.2` over `measure`,
  on 12 cells of `Family::Hmm` and two cells of `Kind::UpdateNormalized`.
- The bench `rules` of `tendrel-bench`: the instruction counts of six calls
  of a rule, with gungraun `0.20.2`.
- The profile `bench` has debug symbols.

### Changed

- The duplicate guard of the workflow `rust` reads no dev-dependency
  (`-e no-dev`).
- The two docstring guards of that workflow follow a symlink and read a
  file with a NUL byte (`-L -a`).
- The workflow `rust` runs `cargo test --bench cells`, which calls
  `measure` once for each cell, in place of the grid `smoke`.

### Removed

- The example `scaling` of `tendrel-bench`, with `write_grid`, `Row`,
  `GridStep`, `COLUMNS`, `DEFAULT_SAMPLES` and the variants `Row` and
  `Write` of `BenchError`.

## [0.6.14] - 2026-12-27

### Changed

- `GraphError::Allocation` gains the field `list`, with the value
  `"index"`, `"tree test"` or `"schedule"`. Its text is "no memory for the
  {list} list of {count} entries".
- `FactorGraph::incidence`, `levels` and `ReactiveScheduler` return
  `GraphError::Allocation` for a refused reservation of a list that they
  build. `levels` and a scheduler return it in `ScheduleError::Graph`.
- The text of `ScheduleError::Graph` is "the index of the graph or a list
  of the schedule was not built".
- The docstring code-block guard of the workflow `rust` also fails on a
  doc line that starts, after its marker, with five spaces or more, or
  with a tab after its spaces.
- Tests: the count of the rule calls in five error tests of the engine; a
  cancel while the first job of a run waits; two `Rule` errors in one
  level; a carrier with no uniform weight; the host copy of `lift`; and
  contexts with the row name on waits, task handles and runs in the tests
  of the engine and of the host.

## [0.6.13] - 2026-12-27

### Changed

- `run`, `run_normalized`, `run_schedule` and `Session::update` submit one
  pool job for the levels and the beliefs, after the job of the schedule
  or of the index. A run that returns an outcome makes 2 calls of
  `Executor::submit`, for a schedule of each count of levels.
- That pool job reads a child of the token of the run. A drop of the
  future while it awaits the job cancels the child and not the token. The
  job then calls no rule for a message or a belief that it starts after
  the drop, and its result is dropped.
- The docstrings of `run`, `run_schedule` and `Session::update` state that,
  on a pool of 2 or more threads, a thread that waits for the jobs of a
  level or of the beliefs can run another job of the same executor, such
  as the pool job of another run. The run then ends only after that job
  returns.
- `tendrel-bench`: `Measurement` gains the field `rule_calls`, and
  `COLUMNS` gains the name `rule_calls` after `pool_calls`. The value is
  the count of the messages of the schedule that the kind runs plus the
  count of the variables. `pool_calls` is 2 on each row.
  `BenchError::Schedule` also holds an error of `ReactiveScheduler` for a
  cell of `Kind::Update` or of `Kind::UpdateNormalized`.
- The example `factor_tree` expects 2 pool calls.

## [0.6.12] - 2026-12-26

### Changed

- `FactorGraph::incidence` returns `Result<Incidence, GraphError>`, and
  `FactorGraph::is_tree` returns `Result<bool, GraphError>`.
  `FactorGraph::inputs` and `FactorGraph::belief_inputs` return a `Result`
  of their `Option`. The error is the new variant `GraphError::Allocation`,
  for a refused reservation of the list of the tree test.
- `ScheduleError` and `EngineError` each gain the variant `Graph`, which
  holds a `GraphError`.
- `brute_force_marginal`, `brute_force_joint` and `factor_to_variable`
  return `RulesError::Allocation` for a refused reservation of a list of
  one entry for each variable or each incoming message. The variant gains
  the field `list`, which names the list: `result`, `assignment`,
  `incoming` or `scope`. Its text is "no memory for the {list} list of
  {cardinality} entries".
- The text of `EngineError::Rule` is "a rule or normalize returned an error
  in the job of {job}".
- The docstring of `ProbCarrier::div_checked` states both cases of `None`,
  and the docstring of `Outcome::message` states the entries of a message
  of `run_normalized`.
- The example `host` of `tendrel-host` prints one line and exits 1 on a
  system other than Linux.
- `.github/workflows/rust.yml`: the code-block guard also fails on a `~~~`
  fence, a new guard fails on a block doc at the start of a line and on an
  attribute with `doc =` under `crates/`, and the wasm job also runs with
  `--all-features`. No package of the wasm job has a feature.

### Removed

- `StepError::RunAborted`. A run whose task handle ends as cancelled gives
  `StepError::Run` with the source `EngineError::Cancelled`.

## [0.6.11] - 2026-12-26

### Changed

- `THEOREM_MAP.md`: each anchor in Kschischang, Frey, Loeliger 2001 has the
  PDF page of its passage. The rows of `toVar_iterate_one_pair_false` and
  `toVar_iterate_one_chain_two` cite eq. (6).
- `docs/diagrams/bridge.svg`: the anchor of its row has the page.
- The copies of the plugin `lean-bridge` are those of `0.14.0`:
  `scripts/lean-bridge.sha256` lists 34 files. `scripts/probe_selftest.py`
  runs `lake build --no-build Mathlib` before its first build.
- A gate script prints `<path>: cannot be read (<class>)`, with the class
  of the error, for these paths when it cannot examine them:
  - `scripts/check_theorem_map.py`: `THEOREM_MAP.md`, `lean/`,
    `lean-bridge.toml`, a `Cargo.toml`, `crates/` and a path directly under
    it, a witness folder, the `tests/` folder of a member, and a folder, a
    file or a symlink that one of its two searches lists and does not skip.
  - `scripts/check_lean_source.py`: `lean/`, and a folder, a file or a
    symlink that its walk lists below `lean/` outside `.lake`.
  - `scripts/check_fingerprints.py`: `THEOREM_MAP.md`, `lean-bridge.toml`
    and, in each mode but `--show`, `THEOREM_MAP.lock`.
  - `scripts/print_axioms.py`: `THEOREM_MAP.md`, the file of a module of
    the probe, and a path that the walk of `lean/` lists. It then runs no
    `lake`.
  - `scripts/probe_selftest.py` and `scripts/fingerprint_selftest.py`: the
    planted path and `lean/Tendrel.lean`. They then write no file.
- `.github/workflows/theorem-map.yml` runs its job under Python 3.12 and
  3.14. The three workflow files use `actions/checkout@v7`. `lean.yml` and
  `theorem-map.yml` use `actions/setup-python@v7`, and `lean.yml` uses
  `actions/cache@v6`.

### Added

- Four scripts of the plugin for a model root, with their test files:
  `scripts/check_model.py`, `scripts/model_files.py`,
  `scripts/model_selftest.py` and `scripts/regenerate_model.py`. This repo
  has no model root.

## [0.6.10] - 2026-12-22

### Added

- The crate `tendrel-sensors`: an experiment on the choice of the next sensor
  to read, on the temperatures of the Intel Berkeley Research Lab data. It
  fits six Gaussian models of the distance between sensors. Each conditional
  mean and variance is computed by `tendrel-gaussian`.
- The example `run` of `tendrel-sensors`, with the stages `folds`, `export`
  and `run`. The data are not in the repository.

### Changed

- The dev profile builds `num-bigint` with `opt-level = 3`.

## [0.6.9] - 2026-12-22

### Added

- The crate `tendrel-gaussian`. Its type `Gaussian` holds a mean and a
  covariance on `Exact`. `Gaussian::new` checks the length, the symmetry and
  the positive semidefiniteness of the covariance, and `GaussianError` names
  each failure.
- `Gaussian::read`: the mean and the covariance given the value of one
  coordinate. It returns a `Reading` with the residual and the variance, and
  `ZeroVariance` at a variance of 0.
- `Gaussian::variance_after`: the variance of one coordinate after a reading
  of another one. `Gaussian::with_mean`: another mean on the same covariance.
- The Lean module `Tendrel.Gaussian`, with three theorems that have a row in
  `THEOREM_MAP.md`: `hasCondDistrib_multivariateGaussian`,
  `hasCondDistrib_read` and `map_eval_multivariateGaussian_eq_withDensity`.
  The anchor is Fritz 2020, Example 11.8 and section 6.

### Changed

- The diagram of the Lean modules shows the module `Gaussian`.

## [0.6.8] - 2026-12-22

### Changed

- The Lean and Mathlib pair moves to `v4.37.1`. The three pin files and
  the header of `THEOREM_MAP.lock` name it, and no statement line of the
  lock changed.
- The pin of peluang moves to `v0.5.16`, for Lake and for Cargo.
- The listed files are those of lean-bridge `0.10.0`.
  `check_fingerprints.py` fails when the Mathlib tag of
  `lean/lakefile.lean` is not the `inputRev` of `lean/lake-manifest.json`.
  `check_lean_source.py` reports `«implemented_by»`.
  `check_theorem_map.py` fails on a witness folder that is a symlink.

## [0.6.7] - 2026-12-16

### Changed

- The Lean and Mathlib pair moves to `v4.37.0`. The three pin files and
  the header of `THEOREM_MAP.lock` name it, and no statement line of the
  lock changed.
- The pin of peluang moves to `v0.5.14`, for Lake and for Cargo.
- The listed files are those of lean-bridge `0.9.0`. The lint line is
  `#lint checkType in Tendrel`, `check_lake_log.py` counts no audit line
  of a log with a replayed audit, and the Lean workflow removes the audit
  trace before its build.
- Each numeric projection that the linter of the standard set reports is
  written as its named field, in five files of `lean/Tendrel/`.

## [0.6.6] - 2026-12-16

### Added

- `HmmModel<P>` of `tendrel-graph`: a hidden Markov model with a start
  vector, a transition and an emission, each in row-major order.
  `HmmModel::new` checks the three table lengths and no entry, and
  `HmmError` names each failure.
- `HmmModel::to_graph`: the factor graph of the model over a list of
  symbols, with one variable for each symbol. Variable 0 carries the start
  vector and the emission of the first symbol. It returns `NoSymbols` for
  an empty list and `Symbol` for the first symbol that is not below the
  symbol count.
- `read_hmm_cell` and `HmmData` of `tendrel-bench`: the model, the symbols
  and the posteriors of one cell of `Family::Hmm`. `BenchError::HmmModel`
  holds an `HmmError`.
- `crates/graph/tests/hmm.rs`: the length checks of `new`, the symbol
  checks and the factor order of `to_graph`, and the texts of `HmmError`.
- `crates/bench/tests/hmm.rs`: the beliefs of `to_graph` on `Exact` for a
  model of two states; the cell `K = 4`, `T = 8` on `Exact`, within
  `HMM_BOUND` of the posterior file and of the `f64` run; `read_hmm_cell`;
  and the place of `HmmCell` among the checks of `measure`.
- The test `orders_are_one_transition_apart` of `tendrel-host`: with a
  prior whose product with the transition is the start vector, each
  posterior of the filter is the last belief of `to_graph` on the same
  observations.
- Tests of `FactorGraph::with_table`, of a table longer than its size, and
  of a scope with one variable at two positions in a row.
- Tests of `tendrel-bench`: the errors of the posterior file,
  `build_run_normalized` on a star, a short row in `check_near`, the line
  of `LineCount`, and the texts of `BenchError::SessionStart` and
  `BenchError::HmmModel`.
- The example `scaling` has `test = true`, and one test reads the two
  `hmm` rows of the grid `smoke`.

### Changed

- `tendrel-bench` builds the graph of `Family::Hmm` with
  `HmmModel::to_graph`, in place of a private builder.
- `num-traits` is a dev-dependency of `tendrel-bench`.

### Fixed

- A model file whose count `K` makes the line total `2 + 2 * K` overflow
  `usize` returns `HmmParse` with `MissingLine`.

## [0.6.5] - 2026-12-14

### Changed

- A run submits one pool job for each level, which runs the rule of each
  message of the level under `into_par_iter` of the pool, and one pool job
  for the beliefs, in place of one job for each message and each belief. A
  run that returns an outcome for a schedule of `n` levels makes `n + 2`
  calls of `submit`. Outcomes, error variants and error jobs are as before.
- The count pins of the engine, bench and host tests and the
  `POOL_CALLS` of the example `factor_tree` state the new count.

### Added

- The test `first_panic_in_list_order_comes_before_a_later_one`: of two
  rules of a level that panic, the run resumes the panic of the first in
  list order.

## [0.6.4] - 2026-12-14

### Changed

- The pin of peluang moves to `v0.5.13`.
- `brute_force_conditional` takes the pair state of `evidence` and
  `variable` with `Kernel::select`, and its conditional with
  `conditional`, at each order of the two positions.

## [0.6.3] - 2026-12-13

### Added

- `crates/bench/julia/`: a Julia project on RxInfer `6.2.0` with its
  manifest, and the script `hmm.jl`. `hmm.jl data K T seed` draws a hidden
  Markov model with `StableRNG(seed)` and writes the model, the symbols
  and the forward-backward posteriors to `data/`. `hmm.jl time K T seed`
  times `infer` on those files, as the whole call and as the span from
  `BeforeInferenceEvent` to `AfterInferenceEvent`. Each RxInfer result is
  checked against the forward-backward file within `1e-14`.
- `crates/bench/julia/data/`: the files of `K` in 4 and 16 and `T` in
  1024, 4096 and 16384, and of `K = 4`, `T = 8`, at seed 1.
- `Family::Hmm` of `tendrel-bench`: the model of those files, with `size`
  as `T` and `c` as `K`. `measure` checks each belief entry against the
  forward-backward file within `HMM_BOUND` (`1e-14`). `HMM_DATA` is the
  folder of the files, and `HMM_SEED` the seed in their names.
- `Kind::BuildRunNormalized`: `run_normalized` with the build of the
  graph inside the clock.
- `BenchError::HmmCell`, `HmmRead`, `HmmParse` and `BeliefBound`, and
  `HmmParseFailure`.
- The grid `rxinfer` of the example `scaling`: `Family::Hmm` at `K` in 4
  and 16, `T` in 1024, 4096 and 16384, pool 1 and 22, with
  `run_normalized` and `build_run_normalized`. The grid `smoke` has the
  two kinds at `K = 4`, `T = 8`.
- `crates/bench/tests/hmm.rs`: the cells at `T = 8` against the
  forward-backward file, with the counts of the levels, the messages and
  the pool calls.
- `crates/bench/results/2026-12-13-rxinfer.md` and its folder: five runs
  of the grid `rxinfer` and of `hmm.jl time` at each cell, and the
  decision rule of P12 on them.

### Changed

- The text of `BenchError::Size` names the family without `uniform_`.

## [0.6.2] - 2026-12-13

### Added

- `ReactiveScheduler`, the second scheduler behind `Scheduler`. For a list
  of changed factors, it schedules the messages that the change affects,
  by the level rule of the affected inputs.
- `Session` and `SessionError`: a graph with the outcome of its last run.
  `set_table` records a new table, and `update` runs the reactive
  schedule from the stored messages. It keeps the new outcome on `Ok`
  only.
- `FactorGraph::with_table`, `GraphError::UnknownFactor` and
  `ScheduleError::UnknownFactor`.
- `crates/engine/tests/reactive.rs` and `session.rs`: a reactive run and
  an update against the static run, `==` on `Exact` and bit for bit on
  `f64`. Pins of the levels, the message count and the job count of an
  update. No row of `THEOREM_MAP.md` is on them.
- The grid `update` of the example `scaling`, with the kinds
  `RunChanged`, `RunNormalizedChanged`, `Update` and `UpdateNormalized`.
  The grid `smoke` has one cell of each of the four kinds.
- `crates/bench/results/2026-12-13.md`: the runs of the grids `size`,
  `cores` and `update`.
- `Measurement.warmups` and `GridStep`. `GridStep::LineFlush` names the
  row of a flush that failed after the line of that row.
- `BenchError::SessionStart`: an error of the start of a session before a
  call of an update cell, of the check of its beliefs, or of the handle of
  its task under `Drive::Spawned`.
- Tests of `tendrel-bench`: the order of the checks of `measure`, a
  panic of a rule, the order of the failures of `check_beliefs`, the
  median, the text of a value, and the order of a write and a flush.
- `crates/host/tests/filter_errors.rs`: `NoSuchObservation`,
  `OutputClosed` and the `ModelError` of `FilterModel::new`.

### Changed

- `BenchError::Row` holds the columns of the row, and `BenchError::Write`
  names the step of the grid that failed.
- The docs of `Outcome`: the store of an outcome of `Session::update` also
  holds each message that the update did not compute.
- `Host::spawn_filter` is `#[must_use]`.
- The example `host` prints the step error, the end and the panic of the
  filter task. It computes each observation from `t % 5`.
- In three shutdown tests of the host, a timeout of a later wait is
  reported beside an earlier mismatch.

## [0.6.1] - 2026-12-13

### Added

- `Host::spawn_filter`, the streaming run: the Bayes filter of a
  `FilterModel`. An observation stream and a posterior stream, each a
  bounded `mpsc` channel. Before the cancel, a sender and the task wait
  for a free slot. After the cancel of the root token, the queued
  observations and the items `Err(Run)` with the source `Cancelled` and
  `Err(RunAborted)` are dropped. Any other item of a step that ended is
  sent only to a free slot. Each
  step is one
  `run_normalized` of a graph of two variables, through
  `Engine::spawn_run_normalized`.
- `FilterModel`, `ModelError`, `Filter`, `Posterior`, `StepError` and
  `FilterEnd`. An item is `Ok` with the posterior or `Err` with the error,
  each with its index. The task ends after the first `Err`.
- `Engine::executor`, the executor of the engine.
- `crates/host/tests/filter.rs` and `filter_shutdown.rs`: each posterior
  against `peluang::filter::step`, on `Exact` and on `f64`, the unrolled
  chain, an observation of mass 0, a held step, a cancel after a step
  ended with a free slot and with a full posterior stream, a step after
  the engine wait, and a panic in a step. No row of `THEOREM_MAP.md` is
  on them.

### Changed

- The pin of peluang moves to `v0.5.10`.
- `Host` holds its engine as `Arc<Engine>`.
- The docstring of `shutdown_within`: `remaining` counts tasks and runs,
  not pool jobs.
- Each wait of a host test is under `timeout`.
- The example `host` streams `<observations>` observations through
  `spawn_filter`. CI runs it with `-- 2 4 1000 signal`.

### Removed

- `Host::spawn_echo`.

## [0.6.0] - 2026-12-12

### Added

- `crates/host`, the package `tendrel-host`: `Host`, with a root token, a
  tracker of its tasks and an engine whose token is a child of the root.
  `spawn_echo` is a round trip through two bounded `mpsc` channels.
  `shutdown` cancels, closes and waits with no bound.
  `shutdown_within(bound)` cancels the root, closes both trackers and waits
  at most `bound`. Its `ShutdownReport` gives `drained` and `remaining`.
  The host builds no runtime and no pool.
- `crates/host/examples/host.rs`: a runtime of `<workers>` workers, a pool
  of `<pool>` threads, a round trip of 1000 items and the report of the
  shutdown. It asserts `1 + <workers> + <pool>` threads after the build
  of the runtime and the pool. The argument `signal` registers `ctrl_c`
  and asserts that it adds no thread. CI runs it with `-- 2 4 signal`.
- `Engine::running`, the count of the live runs, and `Engine::is_closed`,
  the state of the tracker of the engine.

- `THEOREM_MAP.lock`: 79 lines, one per statement of the closure of the
  `THEOREM_MAP.md` rows, each with its id, its kind, a hash of the
  statement and its print, under a header with the Lean, Mathlib and
  peluang pins. Its first write is `scripts/check_fingerprints.py --init`,
  and each line is accepted as found.
- `lean-bridge.toml`: `stack_libraries = ["Peluang"]`, so the constants of
  the package `Peluang` are in the scope of the closure.
- `scripts/check_fingerprints.py`: compares the lines of the closure, from
  the built library, with `THEOREM_MAP.lock`. Its ok line is
  `check_fingerprints: ok (<n> line(s))`. `--init`, `--accept` and
  `--refresh` write the file, and `--show` prints a statement.
  `scripts/test_check_fingerprints.py` has 80 tests.
- `scripts/fingerprint_selftest.py`: a planted module with a changed
  hypothesis, binder kind and definition value gives three `changed`
  lines, and a changed binder name none. Its ok line is
  `fingerprint_selftest: ok (3 changed plants reported, 1 control kept)`.
  `scripts/test_fingerprint_selftest.py` has 58 tests.
- `THIRD-PARTY.md`: a row for the hash functions of CausalSmith in the
  probe text of `scripts/check_fingerprints.py`, under Apache-2.0.

### Changed

- The 26 files that the plugin `lean-bridge` writes are those of version
  0.8.0 (`scripts/lean-bridge.sha256`), from 22 files of 0.6.0.
- `.github/workflows/lean.yml` runs `check_fingerprints.py` and
  `fingerprint_selftest.py` after the self-test of the axioms probe, and
  both of its `paths:` lists hold `THEOREM_MAP.lock`, `lean-bridge.toml`
  and the two scripts. Each `run` body with a pipe or more than one
  command has `shell: bash` and starts with `set -eo pipefail`.
- `.github/workflows/theorem-map.yml` runs the two new test files.
- `scripts/check_theorem_map.py` accepts the key `stack_libraries` of
  `lean-bridge.toml`. `scripts/test_check_theorem_map.py` has 193 tests.
- `CLAUDE.md`: Lean gate 6, the two new test files of the Bridge gate,
  step 6 of the lifecycle of a proof and witness change, the two new
  scripts in Gotchas, and `check_fingerprints.py --refresh` in the commit
  of a move of the Lean, Mathlib or peluang pin.
- `README.md`: the tracked file, `lean-bridge.toml` and the two new
  scripts in "Architecture", and their commands in "Test".
- `README.md`: the section "The host" with the count of threads,
  `crates/host` in "Architecture", and the command of the example in
  "Test".
- `CLAUDE.md`: the sixth member, and the gate of the example `host`.
- `.github/workflows/rust.yml` runs the example `host`.
- The version of each member is 0.6.0.

## [0.5.1] - 2026-12-12

### Added

- `crates/bench`: the package `tendrel-bench`, a workspace member with no
  binary. Its library holds the models `uniform_chain`, `uniform_tree` and
  `uniform_star` over a `Semiring`, with each table entry `1 / c`. `measure`
  times the calls of one cell with `Instant` and checks each belief entry
  against its hand value after each call. `write_grid` writes the header
  and one line for each `Row` of a list, and returns at its first row with
  no measurement. `BenchError` is its error type.
- `crates/bench/tests/models.rs`: six tests, on the counts of the three
  models, on the beliefs and messages of `run` and `run_normalized` over
  `f64` and `Exact`, on `run_normalized` of `uniform_star(n, 2)` at 1075,
  1076 and 1077 variables, on the samples of `measure`, and on the errors
  of `measure` for a cell with pool 0, `c` of 3, a bad worker count or 0
  samples, and on the lines and the error of `write_grid` at a failing row.
- `crates/bench/src/lib.rs`: one unit test of the belief check, on a list
  with too few beliefs, a belief of the wrong length and a wrong entry.
- `crates/bench/examples/scaling.rs`: the grids `smoke`, `size`, `cores`,
  `workers`, `kind` and `reference`, written by `write_grid`.
- `crates/bench/results/`: the lines of the timing runs, with each command,
  the commit and the machine.
- The `rust` workflow, `CLAUDE.md` and `README.md` run the grid `smoke`.
- `README.md`: the section "Scaling measurements", and the bullet of
  `crates/bench` in "Architecture".

### Changed

- `README.md`, "Architecture": `tendrel-core` names the `impl` blocks for
  `f64`, and `tendrel-engine` names `run_normalized`.
- `README.md`, "The engine": the sentence on `skewed_chain_underflows` names
  variable 536.

## [0.5.0] - 2026-12-11

### Added

- `tendrel-core`: `Semiring` and `ProbCarrier` for `f64`. `div_checked` is
  `None` for a divisor that equals `0.0`. The input space is the finite
  values that are not negative. Outside it, a result follows IEEE 754 with
  no check.
- `tendrel-engine`: `run_normalized`, over a `ProbCarrier`. It does the
  steps of `run`, and each job returns `normalize` of the result of its
  rule. An `Err` of `normalize` returns as `EngineError::Rule` with the job.
- `tendrel-engine`: `Engine::spawn_run_normalized`, which spawns
  `run_normalized` as a task of the tracker.
- `crates/core/tests/peluang_pin.rs`: one test. It compares the rev of
  `Peluang` in `lean/lake-manifest.json` with the commit of `peluang` in
  `Cargo.lock`.
- `crates/core/tests/f64_carrier.rs`: one test, on `div_checked` of `f64`
  at six pairs of values.
- `crates/rules/tests/normalize_f64.rs`: one test, on `normalize` of eight
  lists of `f64` values.
- `crates/engine/tests/differential.rs`: six tests. Four compare a run on
  `f64` with a run on `Exact`, on 400 generated trees in three
  configurations and on 8 chains of up to 256 variables. The bound of a
  belief entry is its count of rounded operations times `2^-52` times the
  exact value. One compares the bits of the `f64` beliefs on pools of 1 and
  of 4 threads. One compares the exact run with `brute_force_marginal`.
- `crates/engine/tests/underflow.rs`: two tests, on the `f64` run of two
  chains whose beliefs are subnormal or zero.
- `crates/engine/tests/run_normalized.rs`: five tests. They run
  `run_normalized` on `Exact`, at a sum of zero, on five long chains over
  `f64` and on three `f64` lifts. One runs `Engine::spawn_run_normalized`.
- `crates/engine/tests/fast/mod.rs`: the helpers of these three test
  targets.
- `tendrel-engine`: the dev-dependency `num-traits`.
- `README.md`: one paragraph on `f64` and on `run_normalized`, in the
  section "The engine".

### Changed

- The pin of peluang is the tag `v0.5.9`, commit
  `e3cac18f26a93558d52e994268347cc2fe7f4999`, in the seven places that
  `CLAUDE.md` names.
- `lean/Tendrel/Conditional.lean`: the proofs of
  `FactorGraph.marginal_clamp_div_eq_cond_mass` and of
  `marginal_clamp_div_ne_cond_mass_pairHalf` rewrite with peluang's
  `FinStoch.cond_mass_of_sum_ne_zero` and `FinStoch.cond_mass_of_sum_eq_zero`.
  No statement changes.
- The docstrings of `EngineError` and of its variants `Schedule` and `Rule`
  name `run_normalized`. The docstring of `Engine` names
  `spawn_run_normalized`.
- The docstring of `Outcome::beliefs` states the belief of an outcome of
  `run_normalized`: `normalize` of the value of `belief`.
- The docstring of the trait `Semiring` names its two operations and their
  identities. The docstrings of `Exact` and `Tropical` say that each is a
  commutative semiring. The docstring of `ProbCarrier`, the module docstring
  of `tendrel-rules` and the first paragraph of `README.md` name the traits
  `Semiring` and `ProbCarrier` in place of "a semiring".
- The workspace has 222 tests.
- The 22 files that `scripts/lean-bridge.sha256` lists have the bytes of
  the plugin `lean-bridge` 0.6.0. Eleven files `scripts/*.py` and the list
  changed. `scripts/test_check_copies.py` has 44 tests,
  `scripts/test_check_lake_log.py` 60, `scripts/test_check_lean_source.py`
  92, `scripts/test_check_theorem_map.py` 189, `scripts/test_print_axioms.py`
  91 and `scripts/test_probe_selftest.py` 55. The changes of the gates, per
  script:
- `scripts/check_lake_log.py`:
  - It fails on a line that contains `error:`.
  - Its ok line is
    `check_lake_log: ok (1 audit line, 0 warning lines, 0 error lines)`.
  - The last line of a run that fails on the counts is
    `check_lake_log: failed (<n> warning line(s), <n> error line(s), <n> audit line(s))`.
- `scripts/check_lean_source.py`:
  - The words `opaque`, `unsafe`, `partial`, `implemented_by` and `extern`
    are hits. `partial` is no hit in `lean/TendrelLint.lean`.
  - The last line of a failed run is `check_lean_source: <n> failure(s)`.
- `scripts/check_theorem_map.py`: the ok line holds the number of theorems,
  the number of rows and the number of forbidden texts.
- `scripts/print_axioms.py`:
  - It fails a constant of a module `Tendrel` or `Tendrel.*` that has a
    declaration range and a kind. The kinds are `opaque`, `unsafe`,
    `partial`, `implemented_by` and `extern`.
  - The `CONST` row of the probe has a seventh field.
- `scripts/probe_selftest.py`:
  - It plants six kind plants: an `opaque` declaration, two `partial def`,
    an `unsafe def`, a definition with `@[implemented_by]` and a definition
    with `@[extern]`.
  - It also plants two recursive definitions and two inductive types, which
    are no kind plants.
  - Its ok line is
    `probe_selftest: ok (6 axiom plants, 6 kind plants reported)`.
- `CLAUDE.md` and `README.md`: the five scan words, the kind check of
  `scripts/print_axioms.py` and the `error:` lines of
  `scripts/check_lake_log.py`.

## [0.4.1] - 2026-12-04

### Added

- `lean/Tendrel/Joint.lean`: `FactorGraph.total`, `FactorGraph.jointObj` and
  `FactorGraph.joint`, the state of `FinStoch` of a factor graph over `ℚ≥0`
  with a total that is not 0. Seven theorems: `FactorGraph.sum_marginal`,
  `FactorGraph.joint_mass`, `total_chain`, `total_chain_of_hom`,
  `joint_chain_of_hom`, `total_chain_one_ne_one` and
  `total_chain_zero_eq_zero`. The module imports
  `Peluang.Instances.FinStoch.Markov`.
- `lean/Tendrel/Conditional.lean`: `FactorGraph.clamp`, the graph with one
  more factor for evidence at one variable, `FactorGraph.pairState` and the
  fixture `pairHalf`. Twelve theorems. Three give the marginal and the
  belief of the clamped graph, over their sums, as the mass of
  `FinStoch.cond`: `FactorGraph.marginal_clamp_div_eq_cond_mass`,
  `FactorGraph.belief_iterate_clamp_div_eq_cond_mass` and
  `FactorGraph.belief_iterate_clamp_div_eq_cond_mass_of_isTree`.
  `FactorGraph.isTree_incidence_clamp` states that the clamped graph of a
  tree is a tree. `marginal_clamp_div_ne_cond_mass_pairHalf` gives evidence
  of mass 0 where the two sides differ. The module imports
  `Peluang.Instances.FinStoch.Conditional`.
- `THEOREM_MAP.md`: 12 rows, for six theorems of each new module. The map
  has 30 rows, and the library has 83 theorems.
- `tendrel-rules`: `brute_force_joint`, the product of the factors at each
  assignment of a graph.
- `tendrel-rules`: `normalize`, the values of a list over their sum, over a
  `ProbCarrier`. It returns `ZeroSum` when the sum is the zero of the
  carrier, and when a value has no quotient by the sum.
- `tendrel-rules`: `joint_state`, the joint of a graph as a state of
  peluang, and `brute_force_conditional`, a column of peluang's conditional
  for evidence at one variable. Both take a carrier with the bounds
  `ProbCarrier` and peluang's `Prob`. At evidence of mass 0,
  `brute_force_conditional` returns peluang's uniform column.
- `tendrel-rules`: the error enum `ReferenceError`, with the variants
  `Rules`, `Peluang` and `UnknownValue`.
- `tendrel-rules`: the dependency `peluang` at the tag `v0.5.8`.
- `crates/rules/tests/`: 17 tests. Twelve are the witness tests of the new
  rows, in `formalization_lean/joint_tests.rs` and
  `formalization_lean/conditional_tests.rs`. One more test of
  `conditional_tests.rs` has no row. `normalize.rs` has two tests, and
  `reference.rs` has two.
- `crates/engine/tests/normalized.rs`: one test. It runs the engine on a
  chain with evidence at one variable, and compares `normalize` of a belief
  with hand values.
- `lean/TendrelTest/Instances.lean`: two `example` commands for the
  instances of `FactorGraph.clamp`, and two on `pairHalf.clamp false true`.

### Changed

- `RulesError` has the new variant `ZeroSum`. A `match` on each variant of
  the enum needs one more arm.
- `crates/core/tests/prob_carrier.rs`: `zero_mass_row` runs on a state on a
  3 by 3 product, with the row masses 1/2, 1/2 and 0.
- `crates/rules/tests/common/mod.rs`: the helper `rounds_from` builds each
  belief with a call of `tendrel_rules::belief`, in place of a product in
  the test file.
- The docstring of `Exact` states the input of the methods of `Semiring`
  and `ProbCarrier`: a value whose denominator is not 0.
- `README.md`: the results on the joint state and on the normalised belief
  with evidence, the counts, the exports of `tendrel-rules`, and the two
  modules of `Peluang` that the library imports.
- `docs/diagrams/lean-modules.svg`: the modules `Joint` and `Conditional`,
  and the two modules of `Peluang` that they import.

## [0.4.0] - 2026-12-04

### Added

- `lean/lakefile.lean` and `lean/lake-manifest.json`: the package `Peluang`
  of `sustia-llc/peluang` at the tag `v0.5.8`, subfolder `lean`, rev
  `128f5276db44e5ca7faaa81fdea0a13c66752b02`.
- `lean/TendrelTest/Peluang.lean`: three `example` commands, on
  `FinStoch.isConditional_cond`,
  `CategoryTheory.CopyDiscardCategory.isConditional_unique_as` and
  `Tendrel.FactorGraph.marginal_eliminate`. The root file
  `lean/TendrelTest.lean` imports it.
- `tendrel-core`: the dependency `peluang` at the tag `v0.5.8`, and the
  trait `ProbCarrier`. The trait has the supertrait `Semiring` and the
  method `div_checked`. `Exact` implements it with a call of peluang's
  `Prob::div_checked`. `Tropical` does not implement it.
- `crates/core/tests/prob_carrier.rs`: five tests. Two are on `div_checked`
  of `Exact`, with a zero, a positive and a negative divisor. Two compare
  each row of a state over its sum with a column of peluang's
  `conditional`. The state of the second one has a row of zero mass. One
  calls peluang's `as_equal` on two kernels that differ in one column.
- `README.md`: the section "The dependency on peluang".
- `CLAUDE.md`: the pin of peluang, two commands that print its commit, two
  commands that compare its Lean pin with the pin of this repo, and the
  rule for a move of the pin.
- `scripts/lean-bridge.sha256`: the list of the 22 files that the plugin
  `lean-bridge` writes, each with its sha256 hash. They are the 14 files
  `scripts/*.py`, `lean/TendrelLint.lean`, `Audit.lean`, `Lint.lean` and
  the three files of `Plant/` under `lean/TendrelTest/`, and the workflow
  files `.github/workflows/lean.yml` and
  `.github/workflows/theorem-map.yml`. Its first line holds the plugin
  version.
- `scripts/check_copies.py`: exits 1 when a file that
  `scripts/lean-bridge.sha256` lists is missing, is a symlink or does not
  have the hash of its line. `scripts/test_check_copies.py` has 43 tests.
- `scripts/lakefile_names.py`: the module that reads the three library names
  from `lean/lakefile.lean` for the other scripts.
  `scripts/test_lakefile_names.py` has 34 tests.
- `.gitattributes`: the `text` attribute is unset for
  `scripts/lean-bridge.sha256` and for each file that it lists.

### Changed

- The two wasm checks of `tendrel-core` compile `peluang`.
- `THIRD-PARTY.md`: a row for the signature of `div_checked`.
- `docs/diagrams/engine-run.svg`: `ProbCarrier` in the box of
  `tendrel-core`, `Incidence` in the box of `tendrel-graph`, and
  `graph.incidence()` in step 1 of the run.
- The `theorem-map` workflow runs `scripts/check_copies.py`,
  `sha256sum --check --strict scripts/lean-bridge.sha256`,
  `scripts/test_lakefile_names.py` and `scripts/test_check_copies.py`. The
  `lean` workflow also starts on a change of `scripts/lakefile_names.py`.
  In that workflow, a failure of `scripts/check_lake_log.py` prints an
  `::error::` line that names the script.
- `lean/TendrelTest/Instances.lean` is a `module` file with
  `public import Tendrel` and a `public section`. The root file
  `lean/TendrelTest.lean` imports it, and `lean/TendrelTest/Audit.lean` does
  not import it directly.
- The files `scripts/*.py` are copies of the gate scripts and their test
  files of the plugin `lean-bridge` 0.5.0.
  `scripts/test_check_lake_log.py` has 49 tests,
  `scripts/test_check_lean_source.py` 78, `scripts/test_check_theorem_map.py`
  187, `scripts/test_print_axioms.py` 78 and `scripts/test_probe_selftest.py`
  38. The changes of the gates, per script:
- `scripts/check_lean_source.py`, `scripts/check_theorem_map.py`,
  `scripts/print_axioms.py` and `scripts/probe_selftest.py`:
  - Each exits 2 with its usage line on a wrong argument count.
  - Each reads the library names from `lean/lakefile.lean`. The test library
    is the one `lean_lib` name that ends in `Test`. The library is that name
    without `Test`, and the linter is the library name with `Lint`. Each
    script fails with one line that names the lakefile when the file is
    missing, when the count of names that end in `Test` is not 1, and when
    the count of `lean_lib` lines for the library, or for the linter, is
    not 1.
  - The default root is the parent of the folder of the script, with
    symbolic links not resolved.
- `scripts/check_lake_log.py`:
  - It takes the repo root as an optional second argument.
  - It reads the library names from `lean/lakefile.lean` before it reads the
    log. It fails with one line that names the lakefile on each lakefile
    that fails the four scripts above.
  - An audit line starts with
    `info: TendrelTest/Audit.lean:<n>:<n>: tendrelTest audit: <n> files, <n> imported`.
  - It removes each control sequence that starts with `ESC [` from a line,
    and then splits the line at `"\r"`. Each piece that contains `warning:`
    is one warning, and each piece that starts as an audit line is counted.
  - The last line of a run that fails is
    `check_lake_log: failed (<n> warning line(s), <n> audit line(s))`,
    `check_lake_log: failed (log not read)` or
    `check_lake_log: failed (library names not read)`.
- `scripts/check_lake_log.py`, `scripts/check_lean_source.py`,
  `scripts/print_axioms.py` and `scripts/probe_selftest.py`: a `lean/` that
  is a symlink to a folder is one failure line.
- These five scripts: a character that stdout cannot encode is printed as a
  backslash escape.
- `scripts/check_lean_source.py`:
  - `sorryAx` is a hit, also written `«sorryAx»` or `_root_.sorryAx`. It is
    no hit under `lean/TendrelTest/Plant/`.
  - `axiom` is a hit where it starts a command, also after other text on
    its line. It is no hit with a bracket open before it in the file.
  - A file that ends with a bracket open is one failure line.
  - A symlink to a folder under `lean/`, a folder that cannot be listed and
    a file that cannot be read or is not UTF-8 are each one failure line.
  - The lines of a file are split at `"\n"` only.
- `scripts/check_theorem_map.py`:
  - A root `Cargo.toml` with a `[package]` table and no `[workspace]` table
    gives the one witness folder `tests/formalization_lean/`, and the
    `[lints]` rule does not run.
  - It reads the optional file `lean-bridge.toml` of the repo root. Each
    string of its key `witness_forbidden_text` is a forbidden text of a
    witness file. A `lean-bridge.toml` that is not valid, or that holds
    another key, is one failure.
  - `theorem` and `lemma` are read where they start a command, also after
    other text on their line. A name can start with a letter outside ASCII.
    A `theorem` or `lemma` with no name after it, or with a scan keyword as
    its name, is one failure.
  - A library file that ends with a bracket open is one failure line, and no
    declaration after that bracket is read.
  - A tag with no row fails. A tag in a file that its row does not name
    fails.
  - The lines of a library file, of `THEOREM_MAP.md` and of a `.rs` file are
    split at `"\n"` only.
  - A library file and a `THEOREM_MAP.md` that cannot be read or is not
    UTF-8 are each one failure line.
- `scripts/print_axioms.py`:
  - A missing `Tendrel.Linter.allowedAxioms` gives one line that names
    `lean/TendrelLint.lean` and the constant.
  - A library file that cannot be read, is not UTF-8 or ends with a bracket
    open is one failure line, and so is a `theorem` or `lemma` with no name
    after it. With such a line, no `lake` command runs.
- `scripts/probe_selftest.py`:
  - It fails with one line, and writes no file, when `lean/Tendrel.lean` is
    missing, cannot be read, is not UTF-8, or has no `public import` line
    and no `module` line.
  - It writes `lean/Tendrel.lean` with each `"\r"` and each `"\n"` as it
    read them.
  - A failure line of `print_axioms.py` that holds `: depends on ` and names
    no constant is reported as unexpected.

## [0.3.4] - 2026-12-02

### Added

- `crates/engine/examples/factor_tree.rs`: one run of the engine on the
  factor graph of Kschischang, Frey, Loeliger 2001, Example 1, with a check
  of the levels, the count of the messages of the run, the beliefs and the
  count of pool calls.
- `README.md`: the section Examples.
- `.github/workflows/rust.yml`: a step that runs the example.

### Changed

- `THEOREM_MAP.md`: the anchors of twelve rows. Five cite a section of
  Kschischang, Frey, Loeliger 2001, and seven read `no paper anchor`.
- `README.md`: the sentence on the anchor of record.

## [0.3.3] - 2026-11-26

### Added

- `crates/engine`: the package `tendrel-engine`.
  - `Executor` is a rayon thread pool with `submit`, `run` and the count
    `submitted`. Its error type is `ExecutorError`.
  - `Scheduler` is a sealed trait. `StaticScheduler` returns `levels(graph)`.
  - `run` and `run_schedule` are one run of a factor graph by a schedule.
    Each one returns an `Outcome`, with `beliefs`, `message` and
    `message_count`, or an `EngineError`. `Job` names the job of an
    `EngineError::Rule`. `run_schedule` returns `NotATree` for a graph that
    is not a tree.
  - `Engine` has `new`, `with_parent`, `cancellation_token`, `spawn_run` and
    `shutdown`.
- `crates/graph`: `MessageId`, `Schedule`, `ScheduleError`, the function
  `levels`, and the methods `FactorGraph::inputs` and
  `FactorGraph::belief_inputs`. `Incidence` is an index of a graph, from
  `FactorGraph::incidence`, with `is_tree`, `factors_of`, `inputs` and
  `belief_inputs`.
- `crates/rules`: the function `belief`.
- `crates/core`: the min-plus carrier `Tropical`.
- `crates/engine/tests/`: the test files `run.rs`, `errors.rs`,
  `lifecycle.rs`, `carrier.rs` and `executor.rs`, with the helper module
  `common/`.
- `crates/graph/tests/schedule.rs`, `crates/graph/tests/incidence.rs` and
  `crates/rules/tests/belief_rule.rs`.
- `crates/core/tests/semiring_laws.rs`: the laws on `Tropical`.
- `docs/diagrams/`: the diagrams `lean-modules.svg`, `bridge.svg` and
  `engine-run.svg`.
- `README.md`: the sections Results, The engine, WebAssembly, Documentation
  and Acknowledgments, with the three diagrams.

### Changed

- `Cargo.toml`: the member `crates/engine`, and the workspace dependencies
  `tendrel-rules`, `tokio`, `tokio-rayon` and `tokio-util`.
- `crates/rules`: `variable_to_factor` takes an `Incidence` as its second
  argument.
- `THIRD-PARTY.md`: one row for `Executor`.
- `CLAUDE.md` names four members.
- `README.md`: the section Layout has the name Architecture, with the items
  of the four crates. The section Results has the text of the section
  State at `v0.3.2`, which went.

## [0.3.2] - 2026-11-26

### Added

- `lean/Tendrel/Cycle.lean`: 5 definitions, 1 `abbrev`, 2 instances and 25
  theorems. The definitions are the graph `triangle`,
  `incidenceTriangleIso` and three scope equivalences. `triangleK` is a
  triangle over `ℕ`.
  `connected_incidence_triangle` and `not_isAcyclic_incidence_triangle` are
  graph facts of `triangle`. `step_zero_triangle` states that one round
  from the zero messages gives the zero messages.
  `belief_iterate_triangle_zero_ne` gives a belief of `triangleK` that is
  not the marginal, after each count of rounds from the unit messages.
- `lean/TendrelTest/Instances.lean`: one `example` for each of the two
  instances of `Cycle.lean`.
- `crates/rules/tests/formalization_lean/cycle_tests.rs`: three witness
  tests, and the test `triangle_j_from_a_start_of_ones` with no row.
- `crates/rules/tests/common/mod.rs`: the test helper `messages_from`, with
  the types `Message` and `Messages`. `Report` gains `message` and
  `belief_entry_is_not_marginal`.
- `crates/rules/tests/formalization_lean/fixtures.rs`: the fixtures
  `triangle_k` and `triangle_j`.
- `crates/rules/tests/beliefs.rs`: the test `chain_from_a_start_of_zeros`.
- `THEOREM_MAP.md`: 3 rows, for 18 rows in total.

### Changed

- `lean/Tendrel.lean` imports `Tendrel.Cycle`.

## [0.3.1] - 2026-11-25

### Added

- `lean/Tendrel/Belief.lean`: 14 definitions, 6 instances and 26 theorems.
  Thirteen definitions are in `FactorGraph`, and the graph `apart` is the
  other one.
  - The graph and the belief: `incidence` and `Messages.belief`.
  - With weights: `stepWith`, `Messages.beliefWith`, `marginalWith` and
    `weightErase`.
  - Smaller graphs: `eliminateWith`, `erase`, `Messages.eliminate` and
    `Messages.erase`.
  - Scopes: `extendScope`, `scopeSplitEquiv` and `scopeSubtypeEquiv`.

  `FactorGraph.belief_iterate_step_eq_marginal` and
  `FactorGraph.belief_iterate_eq_marginal` are about a graph whose incidence
  graph is a tree.
  `belief_iterate_chain_eq_marginal` and `isTree_incidence_chain` are about
  `chain`. `belief_iterate_one_chain_two_ne` and
  `belief_iterate_apart_zero_ne` give a belief that is not the marginal.
  `isAcyclic_incidence_apart` and `not_connected_incidence_apart` are graph
  facts of `apart`.
- `lean/TendrelTest/Instances.lean`: one `example` for each of the six
  instances of `Belief.lean`.
- `crates/rules/tests/formalization_lean/belief_tests.rs`: seven witness
  tests.
- `crates/rules/tests/beliefs.rs`: five tests of the belief in level order
  and after a count of rounds.
- `crates/rules/tests/common/mod.rs`: the test helpers `rounds_from`,
  `belief`, `apply` and `ints`, and the types `Rule` and `Belief`.
  `Report` gains `same`, `belief`, `belief_is_marginal` and `call`.
  The fixture `t3` is new, with the hand marginals `star_marginals`,
  `chain_marginals` and `t3_marginals`.
- `crates/rules/tests/formalization_lean/fixtures.rs`: the fixtures
  `apart_with_weights` and `chain_with_weights`.
- `THEOREM_MAP.md`: 7 rows, for 15 rows in total.

### Changed

- `lean/Tendrel.lean` imports `Tendrel.Belief`.
- The test fixture `chain` is in `crates/rules/tests/common/mod.rs`.
  `formalization_lean/fixtures.rs` exports it again.

## [0.3.0] - 2026-11-24

### Added

- `lean/Tendrel/FactorGraph.lean`: `FactorGraph`, `FactorGraph.marginal`,
  `FactorGraph.eliminate`, the theorem `FactorGraph.marginal_eliminate`,
  the graph `chain` and the theorem `marginal_eliminate_chain_one_ne`.
- `lean/Tendrel/SumProduct.lean`: `FactorGraph.Messages`, `FactorGraph.step`
  and `FactorGraph.iterate`.
- `lean/Tendrel/Fixtures.lean`: the graph `pair`, three scope equivalences,
  five scope theorems on `chain`, three theorems on `step` and three on
  `iterate`.
- `lean/TendrelTest/Instances.lean`: one `example` for each of the six
  instances of the library.
- `tendrel-rules`: `variable_to_factor` and `factor_to_variable`.
- `tendrel-graph`: `FactorGraph::factor` and `FactorGraph::scopes`.
- `crates/rules/tests/messages.rs`, the helper module
  `crates/rules/tests/common/` and the witness folder
  `crates/rules/tests/formalization_lean/`.
- `THEOREM_MAP.md`: 8 rows.

### Changed

- `RulesError` gains the variants `UnknownFactor`, `NotInScope`,
  `InputCount` and `MessageLength`. The text of `Allocation` names "a
  result" in place of "a marginal".
- `lean/Tendrel.lean` imports the three modules of `lean/Tendrel/`.

## [0.2.0] - 2026-11-24

### Added

- `tendrel-core`: the trait `Semiring` and the carrier `Exact`, an alias of
  `num_rational::Ratio<num_bigint::BigInt>`.
- `crates/graph`: the package `tendrel-graph`, with `FactorGraph`, `VarId`,
  `FactorId`, `GraphError` and the tree test `FactorGraph::is_tree`.
- `crates/rules`: the package `tendrel-rules`, with `brute_force_marginal`
  and `RulesError`.
- Integration tests under `crates/core/tests/`, `crates/graph/tests/` and
  `crates/rules/tests/`.
- `Cargo.toml`: the table `[workspace.dependencies]`, with one entry for
  each dependency and for each member that another member takes.
- `.github/workflows/rust.yml`: a step that fails when a clippy log holds
  `unused dependency`.
- `THIRD-PARTY.md`: a row for `crates/core/src/lib.rs`.

### Changed

- The two `cargo nextest run` gates carry no `--no-tests=warn` flag.

## [0.1.1] - 2026-11-23

### Added

- `crates/core`: the package `tendrel-core`, with a crate docstring and no
  item.
- `clippy.toml` with `allow-unwrap-in-tests = true`.
- `rust-toolchain.toml`: the targets `wasm32-unknown-unknown` and
  `wasm32-wasip1`.
- `.github/workflows/rust.yml`: the job `wasm-check`, and a step that fails
  when a clippy log holds `missing_lints_inheritance`.

### Changed

- `Cargo.toml` is a workspace root with no package: `resolver = "3"`, the
  member `crates/core`, `rust-version = "1.100.0"`, and
  `[workspace.lints.clippy] unwrap_used = "deny"`.
- The test column of a `THEOREM_MAP.md` row is
  `crates/<dir>/tests/formalization_lean/<file>.rs::<fn>`.
- `scripts/check_theorem_map.py` reads the `members` list of the root
  `Cargo.toml` and the witness folder of each member. It fails on a
  `members` entry that is not `crates/<dir>` or `crates/*`. It fails on an `exclude` key, on a `default-members` key and
  on a root `[package]` table. It fails on a member with no
  `[lints] workspace = true`. It fails on a tagged `.rs` file outside the
  witness folders.
- The docstring guard reads `crates/`, hidden and ignored files included.
- `.github/workflows/lean.yml`: the path filter of the witness tests is
  `crates/*/tests/formalization_lean/**`.

### Removed

- The root package `tendrel` and `src/lib.rs`.

## [0.1.0] - 2026-11-22

### Added

- `lean/`: the Lake project at `leanprover/lean4:v4.36.0` and Mathlib
  `v4.36.0`, with the library root `lean/Tendrel.lean` and no declaration.
- `lean/TendrelLint.lean`, `lean/TendrelTest.lean` and `lean/TendrelTest/`:
  the linter, the `#lint` file, the audit file and three plant modules.
- `scripts/`: `check_lean_source.py`, `check_theorem_map.py`,
  `print_axioms.py`, `probe_selftest.py`, `check_lake_log.py` and a unit
  test file for each.
- `.github/workflows/`: `lean.yml`, `rust.yml` and `theorem-map.yml`.
- `THEOREM_MAP.md` with no row.
- `rust-toolchain.toml` at channel `1.100.0`.
- `LICENSE` (MIT) and `THIRD-PARTY.md`.
- `CLAUDE.md` and `README.md`.

### Changed

- `Cargo.toml`: `license = "MIT"`, `publish = false` and
  `[lib] doctest = false`.
- `src/lib.rs` holds a crate docstring and no item.
