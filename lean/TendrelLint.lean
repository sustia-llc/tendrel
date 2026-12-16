/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Linter.Basic
public meta import Lean.Parser.Module
public import Mathlib.Init

/-!
# TendrelTest linter

Two command linters, active in every `TendrelTest` module
(`TendrelTest` or `TendrelTest.*`) that imports this module:

* Check A (`exampleAxiomsLinter`): for every `commandCtx` environment in the command's info trees,
  each constant of the current module that is absent from the post-command environment is an error
  if it depends on an axiom outside `allowedAxioms`, and an error if its name, without a private
  prefix, has no `_example` component.
* Check B (a stateful linter): a command after which the current module holds a constant
  (`env.constants.map₂`) that it did not hold before the command is an error.

With `linter.tendrelTest.verbose` set to `true` by a top-level `set_option`
(`linter.all` does not set it), Check A logs one info message per inspected hidden constant.

In every `TendrelTest` module that imports this module, `#guard_msgs` and
`#guard_panic` are errors unless the module is in the plant list `plants`.

The command `#tendrel_test_audit` checks the `.lean` files of the
`TendrelTest` library, the module data of the imported
`TendrelTest` modules, the commands of the file that runs it, and the import and the
commands of the lint module `TendrelTest.Lint`.
-/

meta section

open Lean Elab Command Linter

namespace Tendrel.Linter

/-- Logs one info message per hidden constant that Check A inspects. -/
public register_option linter.tendrelTest.verbose : Bool := {
  defValue := false
  descr :=
    "log one info message per hidden constant inspected by the TendrelTest linter"
}

/-- The axioms an inspected constant may depend on: the elements of `allowedAxioms.ordered`. -/
public def allowedAxioms : NameSet :=
  ordered.foldl (·.insert ·) {}
where
  /-- The allowed axioms, in the order that `allowedAxiomsText` prints. -/
  ordered : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `allowedAxioms.ordered` as `[a, b, c]`. -/
def allowedAxiomsText : String :=
  "[" ++ ", ".intercalate (allowedAxioms.ordered.map (·.toString)) ++ "]"

/-- Pushes onto `acc` the environment of every `commandCtx` node of `t`. -/
partial def ctxEnvs : InfoTree → Array Environment → Array Environment
  | .context (.commandCtx ci) t, acc => ctxEnvs t (acc.push ci.env)
  | .context _ t, acc => ctxEnvs t acc
  | .node _ cs, acc => cs.foldl (fun acc c => ctxEnvs c acc) acc
  | .hole _, acc => acc

/-- The axioms `n` depends on, computed in the environment `env`. -/
def axiomsIn (env : Environment) (n : Name) : CommandElabM (Array Name) :=
  withoutModifyingEnv do
    setEnv env
    collectAxioms n

/-- Whether `n`, without a private prefix, has a component `_example`. -/
def hasExampleComponent (n : Name) : Bool :=
  (privateToUserName n).components.contains `_example

/-- Whether the current module is `TendrelTest` or `TendrelTest.*`. -/
def inTestLibrary : CommandElabM Bool :=
  return (← getEnv).header.mainModule.getRoot == `TendrelTest

/-- Check A, in every `TendrelTest` module that imports this module: every constant of
the current module that is present in an info-tree command-context environment but absent from the
post-command environment depends only on axioms in `allowedAxioms`, and has an `_example` name
component. -/
def exampleAxiomsLinter : Linter where run stx := do
  unless ← inTestLibrary do return
  let verbose := linter.tendrelTest.verbose.get (← getOptions)
  let post ← getEnv
  let mut seen : NameSet := {}
  for tree in (← getInfoTrees) do
    for env in ctxEnvs tree #[] do
      for (n, _) in env.constants.map₂ do
        if post.contains n || seen.contains n then continue
        seen := seen.insert n
        let axs ← axiomsIn env n
        if verbose then
          logInfoAt stx m!"tendrelTest: hidden constant {n} axioms {axs}"
        unless hasExampleComponent n do
          logErrorAt stx
            m!"tendrelTest: hidden constant {n} has no `_example` name component"
        let bad := axs.filter (!allowedAxioms.contains ·)
        unless bad.isEmpty do
          logErrorAt stx m!"tendrelTest: hidden constant {n} depends on axioms \
            outside {allowedAxiomsText}: {bad}"

initialize addLinter exampleAxiomsLinter

/-- Check B, in every `TendrelTest` module that imports this module: the `post` phase
of a stateful linter whose state is the set of constants of the current module after the previous
command; a constant not in that set is an error. -/
def newConstantsPost (stx : Syntax) (prev : NameSet) (_ : Option Unit) (_ : PrevStateFn)
    (_ : PreStateFn) : CommandElabM NameSet := do
  unless ← inTestLibrary do return prev
  let mut cur : NameSet := {}
  let mut added : Array Name := #[]
  for (n, _) in (← getEnv).constants.map₂ do
    cur := cur.insert n
    unless prev.contains n do added := added.push n
  unless added.isEmpty do
    logErrorAt stx m!"tendrelTest: the command adds constants to the module: {added}"
  return cur

initialize
  discard <| registerStatefulLinter (σ := NameSet) (τ := Unit) {} (post := newConstantsPost)

/-- The linter module that every `TendrelTest` module imports directly. -/
def linterModule : Name := `TendrelLint

public section

/-- `#tendrel_test_audit` runs `audit` in the environment of the current file. -/
syntax (name := tendrelTestAudit) "#tendrel_test_audit" : command

end

/-- The extensions in which a `TendrelTest` module may hold entries. -/
def allowedExtensions : NameSet :=
  ({} : NameSet) |>.insert `Lean.moduleDocExt |>.insert `Lean.modPkgExt
    |>.insert `Lean.extraModUses |>.insert `Lean.deprecatedModuleExt

/-- A plant module, the constant it holds (if any), and the extension entries it adds:
extension name without a private prefix, and entry count. -/
structure Plant where
  /-- The plant module. -/
  module : Name
  /-- The one constant the plant module holds, if any. -/
  const : Option Name := none
  /-- The extensions in which the plant module holds entries, each with its entry count. -/
  entries : List (Name × Nat) := []

/-- The plants: the axiom plant, and the declaration plants in `module` form and plain form.
Only these modules may run `#guard_msgs` and `#guard_panic`. -/
def plants : List Plant := [
  { module := `TendrelTest.Plant.Axiom },
  { module := `TendrelTest.Plant.ModuleTheorem
    const := `TendrelTest.Plant.moduleTheorem
    entries := [(`Lean.declRangeExt, 1), (`Lean.namespacesExt, 2),
      (`Lean.exportedAxiomsExt, 1), (`Lean.privateConstKindsExt, 1)] },
  { module := `TendrelTest.Plant.PlainTheorem
    const := `TendrelTest.Plant.plainTheorem
    entries := [(`Lean.declRangeExt, 1), (`Lean.namespacesExt, 2),
      (`Lean.exportedAxiomsExt, 1)] }]

/-- Whether `m` is a module of `plants`. -/
def isPlant (m : Name) : Bool :=
  plants.any (·.module == m)

/-- The commands of the source file `path` after its header up to the end of input, `#exit`
included, parsed with Lean's parser in `env`, and the parser messages. -/
def parseCommands (env : Environment) (path : System.FilePath) :
    IO (Parser.InputContext × Array Syntax × MessageLog) := do
  let ictx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (_, st, msgs) ← Parser.parseHeader ictx
  let mut st := st
  let mut msgs := msgs
  let mut cmds : Array Syntax := #[]
  repeat
    let (cmd, st', msgs') := Parser.parseCommand ictx { env, options := {} } st msgs
    st := st'
    msgs := msgs'
    if cmd.isOfKind ``Lean.Parser.Command.eoi then break
    cmds := cmds.push cmd
  return (ictx, cmds, msgs)

/-- The module whose file runs `#lint`; the file that runs the audit imports it directly. -/
def lintModule : Name := `TendrelTest.Lint

/-- Whether the command `c` is `#lint checkType in Tendrel`: the Batteries `#lint`
command with no `+` or `-` modifier, no `*`, no `only`, exactly one linter name, which is
`checkType`, and the project `Tendrel`. It is `false` for each other syntax,
`#lint in Tendrel` included. -/
def isLintCommand (c : Syntax) : Bool :=
  match c with
  | `(command| #lint $linter:ident in $project:ident) =>
    linter.getId.eraseMacroScopes == `checkType
      && project.getId.eraseMacroScopes == `Tendrel
  | _ => false

-- `isLintCommand` on the one form that it accepts and on nine other forms of `#lint`.
run_cmd do
  let cases : List (Syntax × Bool) := [
    (← `(command| #lint checkType in Tendrel), true),
    (← `(command| #lint in Tendrel), false),
    (← `(command| #lint only checkType in Tendrel), false),
    (← `(command| #lint simpNF in Tendrel), false),
    (← `(command| #lint checkType simpNF in Tendrel), false),
    (← `(command| #lint checkType in TendrelTest), false),
    (← `(command| #lint checkType), false),
    (← `(command| #lint + checkType in Tendrel), false),
    (← `(command| #lint - checkType in Tendrel), false),
    (← `(command| #lint * checkType in Tendrel), false)]
  for (c, want) in cases do
    unless isLintCommand c == want do
      throwError "tendrelTest: isLintCommand is {!want} for `{c}`, expected {want}"

/-- Parses the source file `path` with `parseCommands` in `env` and logs an error at `stx` for
each parser message and for each command after the header that is neither a module docstring
nor accepted by `counted`; `what` names the file in the error for such a command. Returns the
number of commands that `counted` accepts. -/
def countCommands (stx : Syntax) (env : Environment) (path : System.FilePath) (what : String)
    (counted : Syntax → Bool) : CommandElabM Nat := do
  let (ictx, cmds, msgs) ← parseCommands env path
  for msg in msgs.toList do
    logErrorAt stx m!"tendrelTest audit: {path}: parse error: {← msg.toString}"
  let mut count : Nat := 0
  for c in cmds do
    if counted c then
      count := count + 1
    else unless c.isOfKind ``Lean.Parser.Command.moduleDoc do
      let line := (ictx.fileMap.toPosition (c.getPos?.getD 0)).line
      logErrorAt stx
        m!"tendrelTest audit: {path}:{line}: command {c.getKind} in {what}"
  return count

/-- The audit: every `.lean` file of the `TendrelTest` library is a loaded module;
every loaded `TendrelTest` module imports the linter module directly,
holds no constant and no extension entry outside `allowedExtensions`, except that a module of
`plants` holds exactly its constant and its listed entries; every `.lean` file under
`TendrelTest/Plant/` is a module of `plants`, and every module of `plants` is imported;
the running file imports the linter module, parses without a parser message, and holds,
after its header, only module docstrings and exactly one `#tendrel_test_audit` command;
the running file imports `lintModule` directly, and the file of `lintModule` exists,
parses without a parser message, and holds, after its header, only module docstrings and
exactly one command that `isLintCommand` accepts, `#lint checkType in Tendrel`;
any other form of `#lint` there is an error. Each violation is an error; one info message states
the number of files and of audited modules. -/
def audit (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let main := env.header.mainModule
  let root := main.getRoot
  unless env.header.imports.any (·.module == linterModule) do
    logErrorAt stx m!"tendrelTest audit: {main} does not import {linterModule}"
  let file ← IO.FS.realPath (← getFileName)
  let some srcRoot := (List.range main.components.length).foldlM
      (fun (p : System.FilePath) _ => p.parent) file
    | throwErrorAt stx
        m!"tendrelTest audit: no source root for {file} and module {main}"
  let dir := srcRoot / root.toString
  let files := (← dir.walkDir).filter (·.extension == some "lean") |>.push (dir.addExtension "lean")
  let plantDir := (dir / "Plant").toString ++ "/"
  for f in files do
    let some m ← try pure (some (← moduleNameOfFileName f srcRoot))
        catch e => do
          logErrorAt stx
            m!"tendrelTest audit: no module name for {f}: {e.toMessageData}"
          pure none
      | continue
    if m != main && (env.header.moduleNames.contains m).not then
      logErrorAt stx m!"tendrelTest audit: {f} (module {m}) is not imported by {main}"
    if f.toString.startsWith plantDir && !isPlant m then
      logErrorAt stx m!"tendrelTest audit: {f} (module {m}) is not a listed plant"
  for p in plants do
    unless env.header.moduleNames.contains p.module do
      logErrorAt stx m!"tendrelTest audit: plant {p.module} is not imported by {main}"
  let audits ← countCommands stx env file "the audit file"
    (·.isOfKind ``tendrelTestAudit)
  unless audits == 1 do
    logErrorAt stx m!"tendrelTest audit: {file}: {audits} \
      `#tendrel_test_audit` commands, not 1"
  unless env.header.imports.any (·.module == lintModule) do
    logErrorAt stx m!"tendrelTest audit: {main} does not import {lintModule}"
  let lintFile := modToFilePath srcRoot lintModule "lean"
  if ← lintFile.pathExists then
    let lints ← countCommands stx env lintFile "the lint file" isLintCommand
    unless lints == 1 do
      logErrorAt stx m!"tendrelTest audit: {lintFile}: {lints} \
        `#lint checkType in Tendrel` commands, not 1"
  else
    logErrorAt stx m!"tendrelTest audit: {lintFile} does not exist"
  let mut audited : Nat := 0
  for h : i in [:env.header.modules.size] do
    let m := env.header.modules[i].module
    unless root.isPrefixOf m do continue
    audited := audited + 1
    let some d := env.header.moduleData[i]?
      | logErrorAt stx m!"tendrelTest audit: no module data for {m}"
    unless d.imports.any (·.module == linterModule) do
      logErrorAt stx m!"tendrelTest audit: {m} does not import {linterModule}"
    let plant := plants.find? (·.module == m)
    let plantConst (n : Name) : Bool := plant.any (·.const == some n)
    for n in d.constNames do
      unless plantConst n do
        logErrorAt stx m!"tendrelTest audit: {m} defines constant {n}"
    for n in d.extraConstNames do
      unless plantConst n do
        logErrorAt stx m!"tendrelTest audit: {m} defines extra constant {n}"
    for (ext, es) in d.entries do
      let e := privateToUserName ext
      let plantEntry := plant.any (·.entries.contains (e, es.size))
      if es.size > 0 && !allowedExtensions.contains e && !plantEntry then
        logErrorAt stx
          m!"tendrelTest audit: {m} adds {es.size} entries to extension {ext}"
    if let some p := plant then
      if let some c := p.const then
        unless d.constNames.contains c do
          logErrorAt stx m!"tendrelTest audit: plant {m} does not define {c}"
      for (e, c) in p.entries do
        unless d.entries.any fun (ext, es) => privateToUserName ext == e && es.size == c do
          logErrorAt stx
            m!"tendrelTest audit: plant {m} does not add {c} entries to {e}"
  logInfoAt stx m!"tendrelTest audit: {files.size} files, {audited} imported \
    {root} modules"

public section

/-- The elaborator of `#tendrel_test_audit`. -/
@[command_elab tendrelTestAudit]
def elabTendrelTestAudit : CommandElab := audit

/-- In a `TendrelTest` module that is not in `plants`, an error naming the command
`cmd` and the module; in every other module, defers to the builtin elaborator of `cmd`. -/
def plantOnly (cmd : String) : CommandElab := fun _ => do
  let m := (← getEnv).header.mainModule
  unless (← inTestLibrary) && !isPlant m do throwUnsupportedSyntax
  throwError m!"tendrelTest: `{cmd}` in {m}, which is not a listed plant"

/-- In a `TendrelTest` module, `#guard_msgs` runs only in a module of `plants`. -/
@[command_elab Lean.guardMsgsCmd]
def elabGuardMsgsPlantOnly : CommandElab := plantOnly "#guard_msgs"

/-- In a `TendrelTest` module, `#guard_panic` runs only in a module of `plants`. -/
@[command_elab Lean.guardPanicCmd]
def elabGuardPanicPlantOnly : CommandElab := plantOnly "#guard_panic"

end

end Tendrel.Linter
