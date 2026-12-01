/-
# Axiom audit

Run `lake env lean Audit.lean` after `lake build`.

The command below first checks that `AgentHarness.lean` imports every Lean file
under `AgentHarness/`, since `lake build` compiles only the imported modules.
Then, for every declaration of the library, it computes the axioms on which
the declaration depends, as `#print axioms` does.  It fails if some
declaration depends on an axiom other than `propext`, `Quot.sound` and
`Classical.choice`.  An unfinished proof would show here as a dependence on
`sorryAx`.  It also fails if a declaration outside the module
`AgentHarness.Harn.Universal` depends on `Classical.choice`, and it prints the
declarations of that module that do.

The audit trusts the compiled library.  A declaration added with kernel
checking switched off (the option `debug.skipKernelTC`) could prove `False`
from no axiom, and the audit would not see it.  The sources under
`AgentHarness/` contain no `set_option`, `run_cmd`, `#eval` or `elab` command.
-/
import AgentHarness

open Lean Elab Command

namespace AgentHarness.Audit

/-- The module in which a constant is declared, if it is imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

/-- The only module whose declarations may depend on `Classical.choice`. -/
def choiceModule : Name := `AgentHarness.Harn.Universal

/-- Whether the audit examines a constant.  It examines every safe constant and
every constant with an ordinary name.  It skips only the unsafe constants with
internal names, which the compiler generates and which no safe declaration can
use.  The prefix that Lean gives to a private declaration is set aside first. -/
def examined (n : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe || !((privateToUserName? n).getD n).isInternal

/-- The modules on disk: the Lean files under `AgentHarness/`. -/
def moduleFiles : IO (Array Name) := do
  let files ← System.FilePath.walkDir "AgentHarness"
  return files.filterMap fun f =>
    if f.extension == some "lean" then
      some <| (f.withExtension "").components.foldl Name.str .anonymous
    else none

/-- Audit the axioms of every declaration of the library. -/
elab "#audit_axioms" : command => do
  let env ← getEnv
  let missing := (← moduleFiles).filter (!env.header.moduleNames.contains ·)
  unless missing.isEmpty do
    throwError "modules not imported by AgentHarness.lean: {missing}"
  let decls := env.constants.fold (init := (#[] : Array (Name × Name))) fun acc n ci =>
    match moduleOf? env n with
    | some m => if (`AgentHarness).isPrefixOf m && examined n ci then acc.push (n, m) else acc
    | none => acc
  let decls := decls.qsort fun a b => a.1.toString < b.1.toString
  let mut unexpected : Array MessageData := #[]
  let mut misplaced : Array MessageData := #[]
  let mut choice : Array Name := #[]
  for (n, m) in decls do
    let axioms ← collectAxioms n
    for a in axioms do
      if a == ``Classical.choice then
        if m == choiceModule then
          choice := choice.push n
        else
          misplaced := misplaced.push m!"{n} (in {m})"
      else if a != ``propext && a != ``Quot.sound then
        unexpected := unexpected.push m!"{n} depends on {a}"
  unless unexpected.isEmpty do
    throwError "unexpected axioms:{indentD (MessageData.joinSep unexpected.toList Format.line)}"
  unless misplaced.isEmpty do
    throwError "declarations outside {choiceModule} that depend on Classical.choice:{
      indentD (MessageData.joinSep misplaced.toList Format.line)}"
  logInfo m!"{decls.size} declarations audited. Every one depends on no axiom beyond {
    ""}propext, Quot.sound and Classical.choice. The {choice.size} that depend on {
    ""}Classical.choice are all in {choiceModule}:{
    indentD (MessageData.joinSep (choice.toList.map fun n => m!"{n}") Format.line)}"

end AgentHarness.Audit

#audit_axioms
