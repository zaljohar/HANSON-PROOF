import Boffa
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-!
Extract the dependency graph of the namespace audit and its external dependencies.
Run with Lean 4.36 in the built Berkeley-Five project, redirecting stdout to NDJSON.
-/

open Lean Elab Command Meta

namespace ProofGraph

private def isProject (name : Name) : Bool :=
  let key := privateToUserName name
  (`Boffa).isPrefixOf key || (`Berkeley).isPrefixOf key

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

/-- The structural part of Lean's ConstantInfo.getUsedConstantsAsSet, including the
constructor self-reference, augmented by recursor rules as in Routes.lean. -/
private def structural (info : ConstantInfo) : NameSet := Id.run do
  match info with
  | .inductInfo v => return .ofList v.ctors
  | .ctorInfo v => return ({} : NameSet).insert v.name
  | .recInfo v =>
    let mut deps : NameSet := .ofList v.all
    for rule in v.rules do
      deps := deps.insert rule.ctor
      for dep in rule.rhs.getUsedConstants do
        deps := deps.insert dep
    return deps
  | _ => return {}

private def prettyType (type : Expr) : MetaM String := do
  return (← ppExpr type).pretty 120

/-- Explicit proof arguments, in binder order. For example, a binder (p : Prop)
is a parameter, while a binder (h : p) is a hypothesis. -/
private def hypotheses (type : Expr) : MetaM (Array Json) :=
  forallTelescope type fun args _ => do
    let mut out := #[]
    for arg in args do
      let d ← arg.fvarId!.getDecl
      if d.binderInfo.isExplicit && (← isProp d.type) then
        out := out.push <| Json.mkObj [
          ("name", toJson d.userName.eraseMacroScopes.toString),
          ("type", toJson (← prettyType d.type))]
    return out

private def namesJson (names : Array Name) : Json :=
  toJson <| (names.qsort Name.lt).map Name.toString

private def rootAxioms (env : Environment) (root : Name) : MetaM (Array Name) := do
  let kernel := env.checked.get
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut result := #[]
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := kernel.find? name | throwError "Unknown declaration {name}"
    if let .axiomInfo _ := info then result := result.push name
    for dep in info.getUsedConstantsAsSet do todo := dep :: todo
  return result

private def emit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let mut roots := #[]
  for (name, info) in env.constants.toList do
    if isProject name && !(info.isUnsafe || info.isPartial) then
      roots := roots.push name
  let mut pending := (roots.qsort Name.lt).toList
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := kernel.find? name
      | throwError "Missing checked declaration {name}"
    let typeDeps := info.type.getUsedConstants
    let valueDeps := match info.value? (allowOpaque := true) with
      | some value => value.getUsedConstants
      | none => #[]
    let extraDeps := (structural info).toArray
    for dep in typeDeps ++ valueDeps ++ extraDeps do
      unless seen.contains dep do pending := dep :: pending
    let project := isProject name
    let modName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx]!.toString
      | none => ""
    let line := match ← findDeclarationRanges? name with
      | some range => range.selectionRange.pos.line
      | none => 0
    let axs ← if project then Lean.collectAxioms name else pure #[]
    -- The imported cache may record only a partial set for a constructor
    -- encountered inside its own inductive block. Walk each constructor as
    -- a fresh root too. Preserve both answers for inspection.
    let rootAxs ← match info with
      | .ctorInfo _ => if project then rootAxioms env name else pure axs
      | _ => pure axs
    let hyps ← if project && info.isTheorem then hypotheses info.type else pure #[]
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("display", toJson (privateToUserName name).toString),
      ("kind", toJson (kind info)),
      ("module", toJson modName),
      ("line", toJson line),
      ("project", toJson project),
      ("typeDeps", namesJson typeDeps),
      ("valueDeps", namesJson valueDeps),
      ("extraDeps", namesJson extraDeps),
      ("axioms", namesJson rootAxs),
      ("cachedAxioms", namesJson axs),
      ("signature", toJson (← prettyType info.type)),
      ("hypotheses", toJson hyps)]
    -- Report rows individually. A single run_cmd stdout message would force
    -- Lean to reformat the entire file as one diagnostic.
    logInfo row.compress

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do emit

end ProofGraph
