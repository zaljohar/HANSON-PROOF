import Export419

/-!
Drive the repository's Lean 4.19 NDJSON exporter with the entire safe Boffa
namespace. Enumerate the roots from the compiled environment, independently of
Extract.lean, including private and generated declarations. Passing Lean Names
directly preserves numeric components that a command-line name can lose.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Boffa }] {}
  let mut roots := #[]
  for (name, info) in env.constants do
    if (`Boffa).isPrefixOf (privateToUserName name) && !info.isUnsafe && !info.isPartial then
      roots := roots.push name
  if roots.isEmpty then
    throw <| IO.userError "No safe Boffa declarations to export"
  LeanExport.dumpEnv env (some (roots.qsort Name.lt).toList)
