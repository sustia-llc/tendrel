import Lake
open Lake DSL

package «Tendrel» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩]

require "leanprover-community" / "mathlib" @ git "v4.36.0"

@[default_target]
lean_lib «Tendrel»

lean_lib «TendrelLint»

@[default_target]
lean_lib «TendrelTest» where
  globs := #[.andSubmodules `TendrelTest]
