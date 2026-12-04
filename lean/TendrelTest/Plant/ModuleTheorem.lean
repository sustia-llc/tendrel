/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

import TendrelLint

/-!
# Declaration plant, `module` form

A `theorem` in a `public section` of a `module` file. The `#guard_msgs` docstring holds the
`TendrelLint` Check B error for the constant it adds to the module.
-/

public section

/--
error: tendrelTest: the command adds constants to the module:
[TendrelTest.Plant.moduleTheorem]
-/
#guard_msgs in
theorem TendrelTest.Plant.moduleTheorem : True := trivial

end
