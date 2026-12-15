import Boffa
import Lean.Util.CollectAxioms

/-!
Dependency audit of all kernel-safe declarations in the Boffa and Berkeley namespaces.
This checks the formal dependencies of the statements actually present; it
does not claim that those statements imply the manuscript's main theorem.
Lean's compiler also creates unsafe implementation artifacts. They are counted
separately, not accepted as logical axioms; all dependencies of every safe
declaration are still traversed and must belong to the three-name allowlist.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theoremCount : Nat := 0
  let mut declarationCount : Nat := 0
  let mut safeCount : Nat := 0
  let mut compilerCount : Nat := 0
  let mut used : Array Name := #[]
  for (name, info) in env.constants.toList do
    let key := privateToUserName name
    if (`Boffa).isPrefixOf key || (`Berkeley).isPrefixOf key then
      declarationCount := declarationCount + 1
      if info.isUnsafe || info.isPartial then
        compilerCount := compilerCount + 1
        continue
      safeCount := safeCount + 1
      match info with
      | .axiomInfo _ => throwError "Custom axiom in project namespace: {name}"
      | _ => pure ()
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unapproved axiom {ax} in declaration {name}"
        unless used.contains ax do
          used := used.push ax
      if info.isTheorem then
        theoremCount := theoremCount + 1
        logInfo m!"SIGNATURE {name} {info.type}"
        logInfo m!"AUDIT {name}: {axioms.qsort Name.lt |>.toList}"
  logInfo m!"BOFFA_DECLARATIONS={declarationCount}"
  logInfo m!"BOFFA_SAFE_DECLARATIONS={safeCount}"
  logInfo m!"BOFFA_COMPILER_ARTIFACTS={compilerCount}"
  logInfo m!"BOFFA_THEOREM_CONSTANTS={theoremCount}"
  logInfo m!"BOFFA_AXIOMS={used.qsort Name.lt |>.toList}"
  logInfo "AXIOM_AUDIT_PASS"
