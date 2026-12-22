# Third-party material

Items copied or adapted into this repository, with their licenses. This file
does not list the dependencies that `Cargo.toml` and `lean/lakefile.lean`
declare. Their licenses travel with the packages (Mathlib: Apache-2.0,
peluang: MIT).

| item | from | license | where |
|---|---|---|---|
| the Lake project files, the two library roots and the `rust` workflow | `sustia-llc/peluang` at `v0.5.0` | MIT | `lean/lakefile.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/Tendrel.lean`, `lean/TendrelTest.lean`, `.github/workflows/rust.yml`, `rust-toolchain.toml` |
| the gate scripts and their test files, the lint, the test shell and the `lean` and `theorem-map` workflows | the plugin `lean-bridge`, at the version in line 1 of `scripts/lean-bridge.sha256` | MIT | each file that `scripts/lean-bridge.sha256` lists |
| the trait `Semiring` (its supertrait list and its four method signatures), the alias `Exact`, and the `impl` of the trait for `Exact` | `sustia-llc/peluang` at `v0.5.1`, `src/prob.rs`, the trait `Prob` | MIT | `crates/core/src/lib.rs` |
| the method `div_checked` of the trait `ProbCarrier` (its signature) | `sustia-llc/peluang` at `v0.5.8`, `src/prob.rs`, the trait `Prob` | MIT | `crates/core/src/lib.rs` |
| the type `Executor`, with `new`, `with_num_threads` and `run` | `sustia-llc/peluang` at `v0.5.5`, `src/exec.rs` | MIT | `crates/engine/src/lib.rs` |
| 16 Lean declarations of the statement hash (`exprHash`, `constHash`, `declHash` and their helpers), changed as the notice states | [`Jiyuan-Tan/CausalSmith`](https://github.com/Jiyuan-Tan/CausalSmith) at `a7085d88d2e4b30003db7097ca374f4718da0f01`, `StatementScan.lean` and `LibraryIndexCore.lean` (Causalean, Copyright 2026 Jiyuan Tan) | Apache-2.0 | the probe text of `scripts/check_fingerprints.py`, a copy of the plugin `lean-bridge`; the notice is at its head and the license text at its end |

Changes to the copied files:

- the rename of `Peluang` to `Tendrel`;
- the pin at Lean `v4.37.1`, Mathlib `v4.37.1` and Rust `1.100.0`;
- library roots that hold imports and no declaration;
- changes to the `rust` workflow;
- the rename of the trait `Prob` to `Semiring`, without its methods
  `div_checked`, `is_nonneg`, `approx_eq` and `is_normalized`, and with
  new docstrings;
- the method `div_checked` in the trait `ProbCarrier`, which has
  `Semiring` as its supertrait, with a new docstring;
- in `Executor`: the thread names `tendrel-exec-{i}`, the error type
  `ExecutorError`, the method `submit`, the count `submitted`, and a `run`
  that calls `submit`.
