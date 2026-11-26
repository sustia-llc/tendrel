# tendrel

A message-passing inference engine in Rust, beside a Lean 4 library over
Mathlib under `lean/`. `THEOREM_MAP.md` pairs a Lean theorem of the
library with a Rust witness test. A theorem with no row has the line
`-- WITNESS: none (<reason>)` above it.

## State at `v0.3.2`

This release holds a semiring trait with an exact rational carrier and a
factor graph with a tree test. It also holds a brute-force marginal and two
synchronous sum-product rules. The Lean library `Tendrel` holds 64 theorems.

Two are about the elimination of a variable. One is an equality for a
variable in the scope of one factor, and one is a countermodel on the graph
`chain`. Eleven are about the graphs `pair` and `chain`. Five of them are
scope facts, and three are about one round of messages. Three are about the
messages after one round and after three rounds.

Twenty-six are in the module `Belief`. Two are about a graph whose incidence
graph is a tree. They state that the belief after `n` rounds is the
marginal, for `n + 1` the count of the nodes or more. One states it for the
graph `chain` after four or more rounds. One states that the incidence graph
of `chain` is a tree.

Two give a belief that is not the marginal. One is in a chain after one
round, and one is in the graph `apart` after each count of rounds. Two are
graph facts of `apart`: its incidence graph has no cycle, and it is not
connected. Eighteen are steps of the proof of the tree statement.

Twenty-five are in the module `Cycle`, about the graph `triangle` of three
factors on three variables. Two are graph facts: its incidence graph is
connected, and it has a cycle. One states that one round from the zero
messages gives the zero messages. One is about `triangleK`, a triangle over
`ℕ`. It states that the belief at the variable `0` is not the marginal,
after each count of rounds from the unit messages. Seven are scope facts,
and fourteen are steps of a proof.

`THEOREM_MAP.md` has 18 rows. Each row pairs one theorem with a Rust test.
Forty-six theorems have an opt-out line and no row. Twelve are scope facts
of a Lean fixture, two are graph facts of a Lean fixture, and thirty-two are
proof steps.

## Layout

- `Cargo.toml`: the workspace root, with no package.
- `crates/core`: the package `tendrel-core`, with the trait `Semiring` and
  the carrier `Exact`.
- `crates/graph`: the package `tendrel-graph`, with `FactorGraph` and its
  tree test `is_tree`.
- `crates/rules`: the package `tendrel-rules`, with `brute_force_marginal`,
  `variable_to_factor` and `factor_to_variable`.
- `lean/`: the Lake project. `lean/Tendrel.lean` is the library root, and
  `lean/Tendrel/` holds the modules `Belief`, `Cycle`, `FactorGraph`,
  `Fixtures` and `SumProduct`.
  `lean/TendrelLint.lean` is a build-time linter for the test library
  `lean/TendrelTest/`.
- `THEOREM_MAP.md`: Lean theorem, Rust test, anchor.
- `scripts/check_theorem_map.py`: the coverage rule between the library, the
  map and the folder `crates/<dir>/tests/formalization_lean/` of each
  workspace member.
- `scripts/print_axioms.py`: the axioms of each constant of the library,
  against the allowlist `propext`, `Classical.choice`, `Quot.sound`.
- `scripts/probe_selftest.py`: `print_axioms.py` against a planted module of
  `sorry` and `native_decide` constants.
- `scripts/check_lean_source.py`: `sorry`, `admit` and `native_decide` terms
  and `axiom` declarations in the sources under `lean/`.
- `scripts/check_lake_log.py`: `warning:` lines and the count of audit lines
  in a `lake build` log.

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
cargo check --locked --lib -p tendrel-core --target wasm32-unknown-unknown
cargo check --locked --lib -p tendrel-core --target wasm32-wasip1
# scripts and bridge (no Lean needed)
python3 -I scripts/test_check_theorem_map.py
python3 -I scripts/test_print_axioms.py
python3 -I scripts/test_check_lean_source.py
python3 -I scripts/test_probe_selftest.py
python3 -I scripts/test_check_lake_log.py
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
```

## License

MIT. See `LICENSE` and `THIRD-PARTY.md`.
