/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
import TendrelLint

/-!
# Declaration plant, plain form

A `theorem` in a plain (non-`module`) file. The `#guard_msgs` docstring holds the `TendrelLint`
Check B error for the constant it adds to the module.
-/

/--
error: tendrelTest: the command adds constants to the module: [TendrelTest.Plant.plainTheorem]
-/
#guard_msgs in
theorem TendrelTest.Plant.plainTheorem : True := trivial
