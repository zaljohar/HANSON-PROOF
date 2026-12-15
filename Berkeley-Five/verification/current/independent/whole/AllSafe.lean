import LeanExport.Basic

/- Export all safe declarations selected by the namespace audit, including
private and generated declarations, through the official Lean 4.36 writer. -/
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Boffa}] {}
  let mut selected : Array Name := #[]
  for (name, info) in env.constants.toList do
    let key := privateToUserName name
    if ((`Boffa).isPrefixOf key || (`Berkeley).isPrefixOf key) &&
       !(info.isUnsafe || info.isPartial) then
      selected := selected.push name
  IO.eprintln s!"Safe namespace declarations: {selected.size}"
  LeanExport.dumpEnv env (some (selected.qsort Name.lt).toList)
