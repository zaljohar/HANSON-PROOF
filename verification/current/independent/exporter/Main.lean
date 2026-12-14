import Export419
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (imports, constants) := args.span (· != "--")
  let imports := imports.toArray.map fun mod => { module := Syntax.decodeNameLit ("`" ++ mod) |>.get! }
  let env ← importModules imports {}
  let cs := constants.tail?.map (List.map fun c => Syntax.decodeNameLit ("`" ++ c) |>.get!)
  LeanExport.dumpEnv env cs
