import Lake
open Lake DSL

package «Tendrel» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩]

require "leanprover-community" / "mathlib" @ git "v4.36.0"
require «Peluang» from git "https://github.com/sustia-llc/peluang" @ "v0.5.10" / "lean"

@[default_target]
lean_lib «Tendrel»

lean_lib «TendrelLint»

@[default_target]
lean_lib «TendrelTest» where
  globs := #[.andSubmodules `TendrelTest]
