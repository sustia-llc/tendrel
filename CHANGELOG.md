# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Changed

- `docs/diagrams/engine-run.svg`: `Incidence` in the box of `tendrel-graph`,
  and `graph.incidence()` in step 1 of the run.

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
