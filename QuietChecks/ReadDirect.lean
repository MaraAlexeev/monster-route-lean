import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for a in args do
    let file ← findOLean a.toName
    let (md, _) ← readModuleData file
    IO.println (String.intercalate " " (a :: md.imports.toList.map (fun i => toString i.module)))
