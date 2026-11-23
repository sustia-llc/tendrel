/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
import Batteries.Tactic.Lint
import Tendrel
import TendrelLint

/-!
# Lint

Runs the Batteries declaration linters, `simpNF` among them, over every declaration of the
`Tendrel` modules; a linter failure is an error of this file.
-/

#lint in Tendrel
