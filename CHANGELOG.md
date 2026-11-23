# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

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
