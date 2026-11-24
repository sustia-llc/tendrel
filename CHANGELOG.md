# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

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
