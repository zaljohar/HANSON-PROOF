import Boffa
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Follow constants in both the types and values of kernel declarations.
For each endpoint, require the substantive intermediate results. -/
open Lean Elab Command

/-- The cached axiom lists in imported modules do not record the intermediate
lemmas. Walk the checked kernel environment with a work list and a visited set.
`getUsedConstantsAsSet` reads the type and the value (including theorem proofs)
and follows inductive declarations to their constructors. -/
private def kernelClosure (env : Environment) (root : Name) : CommandElabM NameSet := do
  let kernel := (env.setExporting false).checked.get
  let mut visited : NameSet := {}
  let mut pending := [root]
  while let n :: rest := pending do
    pending := rest
    if visited.contains n then continue
    visited := visited.insert n
    let some info := kernel.find? n
      | throwError "Missing kernel declaration {n} while auditing {root}"
    for dep in info.getUsedConstantsAsSet do
      pending := dep :: pending
    if let .recInfo v := info then
      for rule in v.rules do
        pending := rule.ctor :: pending
        for dep in rule.rhs.getUsedConstants do
          pending := dep :: pending
  return visited

run_cmd do
  let env ← getEnv
  let direct ← kernelClosure env ``Berkeley.main
  let build ← kernelClosure env ``Berkeley.construction
  for n in [`Boffa.BoffaTheory.conBoffa_of_conZF, `Boffa.BoffaTheory.countableShift_of_countableZF,
      `Berkeley.countableShift_via_ZF, `Berkeley.consistency_via_ZF] do
    if env.contains n then throwError "Forbidden theorem was imported {n}"
    logInfo m!"ABSENT {n}"
  for n in [`Boffa.BoffaForward, `Boffa.BerkeleyCorollary, `Boffa.BerkeleyScope] do
    if env.header.moduleNames.contains n then throwError "Unexpected module {n}"
    logInfo m!"ABSENT MODULE {n}"
  for n in [`Berkeley.forgetTwo, `Boffa.BoffaTheory.ConZF, `Boffa.BoffaTheory.ConZFC,
      `Boffa.InternalChoice.Choice, `Boffa.LemmaTwo.ground_pullback_finite_support,
      `Boffa.BackAndForth.extension, `Berkeley.smaller, `Berkeley.larger] do
    if direct.contains n || build.contains n then throwError "Unexpected dependency {n}"
    logInfo m!"NO DEPENDENCY {n}"
  for n in [``Berkeley.construction, ``Berkeley.manuscript, ``Berkeley.ready,
      ``Berkeley.smaller_level, ``Berkeley.larger_level, ``Berkeley.fixed_below_critical,
      ``Berkeley.Ranks.theta_plus_omega_lt, ``Berkeley.lemma_one, ``Berkeley.Diagram.extension,
      ``Berkeley.Diagram.point, ``Berkeley.Diagram.union_spec, ``Berkeley.compact,
      ``Berkeley.Henkin.compact_claims, ``Berkeley.Symmetric.System.zfModel,
      ``Berkeley.Support.ground_pullback, ``Berkeley.Support.uniform_of_presented,
      ``Berkeley.Three.thin_colors, ``Berkeley.uniform_three,
      ``Berkeley.preserve_colors, ``Berkeley.recover] do
    unless direct.contains n do throwError "Missing direct dependency {n}"
    logInfo m!"MAIN USES {n}"
  for n in [``Berkeley.WGraph.construct, ``Berkeley.WGraph.Data.family,
      ``Berkeley.WMarginal.exists_diagram, ``Berkeley.WForce.Diagram.projection,
      ``Berkeley.WForce.Diagram.amalgamate, ``Berkeley.WGroup.presentation,
      ``Berkeley.WGroup.displace, ``Berkeley.WGroup.Move.proj, ``Berkeley.WNames.rows,
      ``Berkeley.WNames.copies, ``Berkeley.WNames.family_in_model, ``Berkeley.WNames.incidence,
      ``Berkeley.WTest.read_positives, ``Berkeley.WNames.realize] do
    unless direct.contains n && build.contains n do throwError "Missing construction lemma {n}"
    logInfo m!"CONSTRUCTION AND MAIN USE {n}"
  logInfo "ROUTE_AUDIT_PASS"
