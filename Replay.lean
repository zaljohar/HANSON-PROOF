import Lean
import Lean.Replay

open Lean

/-- Replay the project and its transitive Boffa imports over the library environment. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `ZFBridge}] {} 0
  let selected := fun (n : Name) =>
    [`Bridge, `Theory, `ZFBridge].contains n || n.getRoot == `Boffa
  let libs := full.header.moduleNames.filter (!selected ·)
  let base ← importModules (libs.map fun n => {module := n}) {} 0
  let mut checked := base
  let mut total := 0
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  for n in full.header.moduleNames, data in full.header.moduleData do
    if selected n then
      modules := modules + 1
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if !ci.isUnsafe && !ci.isPartial then
          if ci matches .axiomInfo _ then throw <| IO.userError s!"unexpected axiom {ci.name}"
          -- Some imports regenerate the same equation theorem.
          if let some old := seen[ci.name]? then
            unless old.type == ci.type && (old matches .thmInfo _) && (ci matches .thmInfo _) do
              throw <| IO.userError s!"incompatible duplicate {ci.name}"
            continue
          decls := decls.insert ci.name ci
          seen := seen.insert ci.name ci
      -- Private proof names are scoped to one module. Retain the checked
      -- kernel environment but start a fresh elaborator name index each time.
      let next ← checked.replay decls
      checked := Environment.ofKernelEnv next.toKernelEnv
      total := total + decls.size
  IO.println s!"Replayed {total} safe total entries from {modules} modules"
  for n in [`Boffa.BoffaTheory.conBoffa_of_conZF, `ZFBridge.expansion,
      `ZFBridge.same_carrier, `ZFBridge.equiconsistency] do
    unless !base.contains n && (checked.toKernelEnv.find? n matches some (.thmInfo _)) do
      throw <| IO.userError s!"missing or pre-existing theorem {n}"
    IO.println s!"PASS {n}"
