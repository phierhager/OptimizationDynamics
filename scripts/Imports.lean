/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Lean

/-!
# Read the library import graph

`lean --run scripts/Imports.lean ROOT` reads Lean source headers. It needs no compiled project
modules, so it can also check an isolated release candidate before building it.
-/

open Lean System

/-- Read imports and enforce the module layout alongside the separate SPDX check. -/
private def checkedImports (file : FilePath) : IO (Array Import) := do
  let source ← IO.FS.readFile file
  let (header, parsed, messages) ← Parser.parseHeader (Parser.mkInputContext source file.toString)
  if messages.hasErrors then
    let errors ← messages.toList.mapM (·.toString)
    throw <| IO.userError ("\n".intercalate errors)
  let rest := String.Pos.Raw.extract source parsed.pos source.rawEndPos
  let firstToken := (rest.takeWhile (fun c => !c.isWhitespace)).toString
  unless rest.isEmpty || rest.startsWith "/-!" || firstToken == "deprecated_module" do
    throw <| IO.userError s!"{file}: expected a module docstring immediately after imports"
  let mut seen : Std.HashSet Import := {}
  for imp in Elab.HeaderSyntax.imports header false do
    if seen.contains imp then
      throw <| IO.userError s!"{file}: duplicate {imp}"
    seen := seen.insert imp
  return Elab.HeaderSyntax.imports header

/-- List library modules and their direct imports using Lean's own header parser. -/
def main (args : List String) : IO UInt32 := do
  let [root] := args | throw <| IO.userError "usage: lean --run scripts/Imports.lean ROOT"
  let root : FilePath := root
  let files ← (root / "OptimizationDynamics").walkDir
  let stock ← files.filter (·.extension == some "lean") |>.push (root / "OptimizationDynamics.lean")
    |>.filterM (·.pathExists)
  let entries ← stock.mapM fun file => do
    let name ← moduleNameOfFileName file (some root)
    let imports ← checkedImports file
    return (name.toString, toJson (imports.map (·.module.toString)))
  for dir in ["OptimizationDynamicsExamples", "OptimizationDynamicsTest"] do
    let path := root / dir
    if ← path.isDir then
      for file in ← path.walkDir do
        if file.extension == some "lean" then
          discard <| checkedImports file
  IO.println (Json.mkObj entries.toList).compress
  return 0
