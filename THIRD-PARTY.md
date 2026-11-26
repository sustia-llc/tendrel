# Third-party material

Items copied or adapted into this repository, with their licenses. This file
does not list the dependencies that `Cargo.toml` and `lean/lakefile.lean`
declare. Their licenses travel with the packages (Mathlib: Apache-2.0).

| item | from | license | where |
|---|---|---|---|
| the Lake project files, the lint, the test shell, the gate scripts and the workflows | `sustia-llc/peluang` at `v0.5.0` | MIT | `lean/lakefile.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/Tendrel.lean`, `lean/TendrelLint.lean`, `lean/TendrelTest.lean`, `lean/TendrelTest/`, `scripts/`, `.github/workflows/`, `rust-toolchain.toml` |
| the trait `Semiring` (its supertrait list and its four method signatures), the alias `Exact`, and the `impl` of the trait for `Exact` | `sustia-llc/peluang` at `v0.5.1`, `src/prob.rs`, the trait `Prob` | MIT | `crates/core/src/lib.rs` |
| the type `Executor`, with `new`, `with_num_threads` and `run` | `sustia-llc/peluang` at `v0.5.5`, `src/exec.rs` | MIT | `crates/engine/src/lib.rs` |

Changes to the copied files:

- the rename of `Peluang` to `Tendrel`;
- the pin at Lean `v4.36.0`, Mathlib `v4.36.0` and Rust `1.100.0`;
- library roots that hold imports and no declaration;
- changes to the audit of `lean/TendrelLint.lean`;
- changes to each copied file under `scripts/` and to each workflow;
- the rename of the trait `Prob` to `Semiring`, without its methods
  `div_checked`, `is_nonneg`, `approx_eq` and `is_normalized`, and with
  new docstrings;
- in `Executor`: the thread names `tendrel-exec-{i}`, the error type
  `ExecutorError`, the method `submit`, the count `submitted`, and a `run`
  that calls `submit`.

`scripts/check_lake_log.py` and `scripts/test_check_lake_log.py` are not
copied files.
