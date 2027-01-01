# CLAUDE.md

`tendrel` is a Cargo workspace for a message-passing inference engine,
beside a Lean 4 library under `lean/`. The root `Cargo.toml` has no
package. Its members are `crates/core` (the package `tendrel-core`),
`crates/graph` (`tendrel-graph`), `crates/rules` (`tendrel-rules`),
`crates/engine` (`tendrel-engine`), `crates/bench` (`tendrel-bench`) and
`crates/host` (`tendrel-host`).
`THEOREM_MAP.md` pairs a Lean theorem of the library with a Rust witness
test. A theorem with no row has the line `-- WITNESS: none (<reason>)`
above it. At `v0.6.18` the Lean library holds 83 theorems, and
`THEOREM_MAP.md` has 30 rows.

## Build & Test

Run each command in its own shell call, with its output in a log file.

- Rust gates:
  `cargo metadata --locked --format-version 1`,
  `cargo fmt --all --check`,
  `cargo clippy --all-targets -- -D warnings > <log1> 2>&1`,
  `cargo clippy --all-targets --all-features -- -D warnings > <log2> 2>&1`,
  `rg -n 'missing_lints_inheritance' <log1> <log2>` (must print nothing
  and exit 1),
  `rg -n 'unused dependency' <log1> <log2>` (must print nothing and
  exit 1),
  `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features`,
  ``rg -n -L -a --hidden --no-ignore '^\s*(///|//!)(.*(`{3}|~{3})| *\t| {5,})' crates/``
  (must print nothing and exit 1),
  `rg -U -n -L -a --hidden --no-ignore '^[ \t]*/\*[*!]|#\s*!?\s*\[[^\]]*\bdoc\s*=' crates/`
  (must print nothing and exit 1),
  `cargo tree --duplicates --all-features -e no-dev` (must exit 0 and
  print nothing on stdout),
  `cargo nextest run`, `cargo nextest run --all-features`,
  `cargo run --locked -p tendrel-engine --example factor_tree` (must
  exit 0),
  `cargo test --locked -p tendrel-bench --bench cells` (must exit 0),
  `cargo test --locked -p tendrel-bench --bench grid` (must exit 0) and
  `cargo run --locked -p tendrel-host --example host -- 2 4 1000 signal`
  (must exit 0 on Linux; on another system it prints one line and
  exits 1).
- Benches, outside the gates: `cargo bench -p tendrel-bench --bench cells`
  times each cell and compares it with the run saved under
  `target/criterion/`. `cargo bench -p tendrel-bench --bench grid -- <grid>`
  writes one line of times and counts for each row of a grid. With no grid
  name it exits 1. `cargo bench -p tendrel-bench --bench rules` counts
  instructions. It needs `valgrind`, and `gungraun-runner` on `PATH` or
  named by `GUNGRAUN_RUNNER`, of the version of `gungraun` in `Cargo.lock`.
  `cargo test --benches` runs that bench too, so it fails with no runner.
- Wasm gate:
  `cargo check --locked --lib -p tendrel-core --target wasm32-unknown-unknown`,
  `cargo check --locked --lib -p tendrel-core --target wasm32-wasip1`,
  and the same two commands with `--all-features`.
- Bridge gate: `python3 -I scripts/check_copies.py`,
  `sha256sum --check --strict scripts/lean-bridge.sha256`,
  `python3 -I scripts/test_lakefile_names.py`,
  `python3 -I scripts/test_check_copies.py`,
  `python3 -I scripts/test_check_theorem_map.py`,
  `python3 -I scripts/test_print_axioms.py`,
  `python3 -I scripts/test_check_lean_source.py`,
  `python3 -I scripts/test_probe_selftest.py`,
  `python3 -I scripts/test_check_lake_log.py`,
  `python3 -I scripts/test_check_fingerprints.py`,
  `python3 -I scripts/test_fingerprint_selftest.py`,
  `python3 -I scripts/test_model_files.py`,
  `python3 -I scripts/test_regenerate_model.py`,
  `python3 -I scripts/test_check_model.py`,
  `python3 -I scripts/test_model_selftest.py`,
  `python3 -I scripts/check_lean_source.py`, then
  `python3 -I scripts/check_theorem_map.py`.
  These are the steps of `.github/workflows/theorem-map.yml`, in its order.
  The plugin `lean-bridge` writes these files: the files `scripts/*.py`,
  the linter `lean/TendrelLint.lean`, `Audit.lean`, `Lint.lean` and
  `Plant/*.lean` under `lean/TendrelTest/`, and the workflow files
  `.github/workflows/lean.yml` and `.github/workflows/theorem-map.yml`.
  `scripts/lean-bridge.sha256` lists each one with its sha256 hash, and its
  first line holds the plugin version. The first two commands compare the
  files with that list. No listed file is edited in this repo. A new module
  of `TendrelTest` gets a `public import` line in the root file
  `lean/TendrelTest.lean`.
- Lean gates, in order:
  1. `env -C lean lake exe cache get`, then
     `env -C lean lake build --no-build Mathlib`. If one of the two exits
     non-zero, stop. Do not start a cold build of Mathlib.
  2. `rm -f lean/.lake/build/lib/lean/TendrelTest/Audit.trace`, then
     `env -C lean lake build > <log> 2>&1`, which must exit 0. Then
     `python3 -I scripts/check_lake_log.py <log>` must exit 0. It fails on
     a line with `warning:`, on a line with `error:`, and when the log does
     not hold exactly one audit line. An audit line starts with
     `info: TendrelTest/Audit.lean:`, a position, and
     `tendrelTest audit: <n> files, <n> imported`. A log that holds
     `Replayed TendrelTest.Audit` counts no audit line. The
     script reads the `lean_lib` lines of `lean/lakefile.lean`. The test
     library is the one name that ends in `Test`, here `TendrelTest`. The
     library is that name without `Test`, and the linter is the library
     name with `Lint`. The script fails when the count of names that end in
     `Test` is not 1, and when the count of lines for the library, or for
     the linter, is not 1.
  3. `python3 -I scripts/check_lean_source.py`.
  4. `python3 -I scripts/print_axioms.py`. It needs the build of step 2.
  5. `python3 -I scripts/probe_selftest.py`.
  6. `python3 -I scripts/check_fingerprints.py`, then
     `python3 -I scripts/fingerprint_selftest.py`. Both need the build of
     step 2. The first computes one line per statement of the closure of
     the `THEOREM_MAP.md` rows (the id, the kind, a hash of the statement
     and its print), with the constants of `Tendrel` and of the package
     `Peluang` (`stack_libraries` of `lean-bridge.toml`) in scope, and
     compares the lines with the tracked file `THEOREM_MAP.lock`. Its ok
     line is `check_fingerprints: ok (<n> line(s))`. It fails when the
     Mathlib tag of `lean/lakefile.lean` is not the `inputRev` of `mathlib`
     in `lean/lake-manifest.json`. The second plants a
     module with a changed hypothesis, binder kind and definition value,
     which give three `changed` lines, and a changed binder name, which
     gives none. It restores the tree afterwards. `THEOREM_MAP.lock` is not
     edited by hand. A new or changed statement is written with
     `python3 -I scripts/check_fingerprints.py --accept <id>[,<id>…]` after
     its row is read against its anchor and its witness is falsified.
     `--refresh` rewrites the stale lines and the header.
- Pin: `lean/lean-toolchain` is `leanprover/lean4:v4.37.1`.
  `lean/lakefile.lean` requires Mathlib at `v4.37.1`.
  `lean/lake-manifest.json` holds the Mathlib rev
  `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The header of
  `THEOREM_MAP.lock` holds the same pins (gate 6).
- Pin of peluang: `lean/lakefile.lean` requires `Peluang` from
  `sustia-llc/peluang` at the tag `v0.5.26`, subfolder `lean`. The root
  `Cargo.toml` takes `peluang` at the same tag. The commit is
  `9219ce10466b93cd3d38936cad046dad7c6798d3`. The `inputRev` of `Peluang`
  in `lean/lake-manifest.json` is the tag. Two commands print the commit, and
  the two outputs must hold the same commit:
  `jq -r '.packages[] | select(.name == "Peluang") | .rev' lean/lake-manifest.json`
  and `rg -o 'sustia-llc/peluang\?tag=.*' Cargo.lock`.
  After the first `lake` command, the clone of peluang is the folder
  `lean/.lake/packages/Peluang`. Two more commands compare its Lean pin
  with the pin of this repo. The first must print one rev twice, and the
  second must print nothing:
  `jq -r '.packages[] | select(.name == "mathlib") | .rev' lean/lake-manifest.json lean/.lake/packages/Peluang/lean/lake-manifest.json`
  and `diff lean/lean-toolchain lean/.lake/packages/Peluang/lean/lean-toolchain`.
- Rust toolchain: `rust-toolchain.toml`, channel `1.100.0`, with the
  targets `wasm32-unknown-unknown` and `wasm32-wasip1`.

## What each Lean gate inspects

- `lean/TendrelLint.lean` is a linter for the modules `TendrelTest` and
  `TendrelTest.*` that import it. Its module docstring states Check A,
  Check B, the plant list and the command `#tendrel_test_audit`.
- `lean/TendrelTest/Lint.lean` runs `#lint checkType in Tendrel`.
- `lean/TendrelTest/Audit.lean` runs `#tendrel_test_audit`.
- `lean/TendrelTest/Instances.lean` is a `module` file. It holds one
  `example` for each instance of the library, and two more on
  `pairHalf.clamp false true`. It imports `TendrelLint`, so
  Check A and Check B run on it. The root file `lean/TendrelTest.lean`
  imports it.
- `lean/TendrelTest/Peluang.lean` is a `module` file with three `example`
  commands. Two apply a theorem of the package `Peluang`, and one names a
  theorem of the library. It imports `TendrelLint`, and the root file
  imports it.
- `lean/TendrelTest/Plant/` holds three plant modules. Each one holds a
  linter error under `#guard_msgs`.
- The module docstring of each of these scripts of `scripts/` states its
  exit rule: `check_copies.py`, `check_fingerprints.py`,
  `check_lake_log.py`, `check_lean_source.py`, `check_theorem_map.py`,
  `fingerprint_selftest.py`, `print_axioms.py` and `probe_selftest.py`.

## Lifecycle of a proof and witness change

1. Write the Lean statement and proof under `lean/Tendrel/`, and import the
   file from `lean/Tendrel.lean`.
2. Add a `THEOREM_MAP.md` row: the fully qualified Lean id, then
   `crates/<dir>/tests/formalization_lean/<file>.rs::<fn>`, then the
   anchor. `crates/<dir>` is a member of the workspace.
3. Write the Rust test in that file, with `/// THEOREM_MAP: <id>` on the
   line above `#[test]`.
4. Falsify the witness: change the engine, see the test fail, restore.
5. Run the bridge gate and the Lean gates 1 to 5.
6. Run `python3 -I scripts/check_fingerprints.py --accept <id>` for each
   new or changed statement, then Lean gate 6.

## Conventions

- Library code returns a `thiserror` error type. `anyhow` is for examples and
  tests. `[workspace.lints.clippy]` denies `unwrap_used` in each target.
  With `clippy.toml`, clippy accepts `unwrap()` in a `#[test]` fn and in a
  `#[cfg(test)]` module. It rejects `unwrap()` in a helper fn of an
  integration test and in an example.
- Each package has `[lints] workspace = true`
  (`scripts/check_theorem_map.py`).
- Each dependency that a member takes has one entry in
  `[workspace.dependencies]`, also when it is another member. A member
  takes it with `workspace = true`.
- Docstrings hold no code block (`[lib] doctest = false`). A docstring is a
  line doc: the crates hold no block doc at the start of a line and no
  attribute with `doc =`. After its marker, a doc line starts with fewer
  than five spaces, and then with no tab.
- Lean and Mathlib move as a pair, pinned in `lean/lean-toolchain`,
  `lean/lakefile.lean` and `lean/lake-manifest.json`. Do not run
  `lake update`. The header of `THEOREM_MAP.lock` holds the pair too, so
  the commit of a bump also runs
  `python3 -I scripts/check_fingerprints.py --refresh`.
- The pin of peluang is one commit of peluang. Four places hold it for
  Lake and Cargo: the tag in `lean/lakefile.lean`, the rev and the
  `inputRev` in `lean/lake-manifest.json`, the tag in the root `Cargo.toml` and the block
  in `Cargo.lock`. Three places name it in text: the two sentences of
  `README.md` with the tag, and the pin line of this file. The header line
  `# Peluang` of `THEOREM_MAP.lock` holds the tag and the commit. A move of
  the pin changes the seven places in one commit of this repo, and the same
  commit runs `python3 -I scripts/check_fingerprints.py --refresh` for the
  header line. A `changed` line that gate 6 still reports is written with
  `--accept` after its rows are read again. The rev of the
  manifest is the commit of the lock block. At the new tag, the
  `lean/lean-toolchain` file of peluang and the Mathlib rev of its
  `lean/lake-manifest.json` equal those of this repo.
- Lean sources hold no `sorry`, `admit` or `native_decide` term, no word
  `native`, no `axiom` command and, outside `lean/TendrelTest/Plant/`, no
  `sorryAx` term. They hold none of the words `opaque`, `unsafe`,
  `partial`, `implemented_by` and `extern`, except `partial` in
  `lean/TendrelLint.lean` (`scripts/check_lean_source.py`).
- A constant of a module `Tendrel` or `Tendrel.*` with a declaration range
  has none of the kinds `opaque`, `unsafe`, `partial`, `implemented_by` and
  `extern` (`scripts/print_axioms.py`).
- Tags `vX.Y.Z` are pins. `CHANGELOG.md` follows Keep a Changelog.

## Gotchas

- Run each `lake` command as `env -C lean lake …`, with `lake` on `PATH`.
  elan reads the toolchain from the `lean-toolchain` file of the working
  directory.
- `scripts/print_axioms.py`, `scripts/probe_selftest.py`,
  `scripts/check_fingerprints.py` and `scripts/fingerprint_selftest.py`
  call `lake`, so they need `lake` on `PATH` too.
- `scripts/probe_selftest.py` writes `lean/Tendrel/ProbeSelfTest.lean`, and
  `scripts/fingerprint_selftest.py` writes
  `lean/Tendrel/FingerprintSelfTest.lean`. Each edits `lean/Tendrel.lean`
  and restores the tree, also on an exception and on SIGTERM. Run one
  `lake` command at a time in a checkout.
