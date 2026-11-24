/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
import TendrelLint
import TendrelTest
import TendrelTest.Instances
import TendrelTest.Lint
import TendrelTest.Plant.Axiom
import TendrelTest.Plant.ModuleTheorem
import TendrelTest.Plant.PlainTheorem

/-!
# Audit

Runs `#tendrel_test_audit` over the `.lean` files of the `TendrelTest` library and the imported
`TendrelTest` modules; an audit finding is an error of this file.
-/

#tendrel_test_audit
