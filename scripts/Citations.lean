/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# `lake exe citations`: export provenance records

Usage: `lake exe citations [Root.Module ...]` (default: `OptimizationDynamics.All`).

Prints a JSON object with
* `provenance`: one object per provenance record (`@[cite]`, `@[original]`, `@[folklore]`),
  augmented by the module of the declaration and the first paragraph of its docstring;
* `taxonomy`: one object per `@[convergence]` classification;
* `vocabulary`: the controlled vocabularies of problem classes, algorithm classes and modes;
* `main_results`: declarations bearing `@[main_result]`, collected independently of provenance;
* `declarations` and `aliases`: defining modules and the exact Lean aliases or former names
  used by the literature index.

`scripts/check_citations.py` consumes this output.
The selected modules must be built first (`lake build +OptimizationDynamics.All` for the whole
library).
-/

open Lean OptimizationDynamics

/-- The first paragraph of a docstring, on one line. -/
def summary (doc : String) : String :=
  let para := (doc.trimAscii.toString.splitOn "\n\n").headD ""
  " ".intercalate (para.splitOn "\n" |>.map (·.trimAscii.toString))

private def declarationModule? (env : Environment) (decl : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? decl
  env.header.moduleNames[idx.toNat]?

private def aliasRow (name target : Name) (deprecated : Bool) : Json :=
  Json.mkObj [("name", toJson name.toString), ("target", toJson target.toString),
    ("deprecated", toJson deprecated)]

/-- Entry point: prints the provenance records as JSON. -/
unsafe def main (args : List String) : IO UInt32 := do
  let roots := if args.isEmpty then [`OptimizationDynamics.All] else args.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.map ({ module := · })).toArray {} (trustLevel := 1024)
    (loadExts := true)
  let mut out : Array Json := #[]
  for e in Provenance.allEntries env do
    let mod := declarationModule? env e.declName
    let doc := (← findDocString? env e.declName).getD ""
    out := out.push <| e.toJsonObj.mergeObj <| Json.mkObj
      [("module", toJson ((mod.map Name.toString).getD "")), ("summary", toJson (summary doc))]
  let vocab (l : List (String × String)) : Json :=
    Json.arr (l.map fun (n, d) ↦ Json.mkObj [("name", toJson n), ("description", toJson d)]).toArray
  let taxonomy := (Taxonomy.allEntries env).map (·.toJsonObj)
  let mut mainResults : Array String := #[]
  let mut declarations : List (String × Json) := []
  let mut aliases : Array Json := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless (`OptimizationDynamics).isPrefixOf mod do continue
    for decl in env.header.moduleData[i]!.constNames do
      if Provenance.mainResultAttr.hasTag env decl then
        mainResults := mainResults.push decl.toString
      if isPrivateName decl || decl.isInternalDetail then continue
      declarations := (decl.toString, toJson mod.toString) :: declarations
      if let some (.plain target) := Batteries.Tactic.Alias.aliasExt.find? env decl then
        aliases := aliases.push (aliasRow decl target (Linter.isDeprecated env decl))
      else if let some target := Linter.getDeprecatedNewName env decl then
        aliases := aliases.push (aliasRow decl target true)
  -- `export` creates a Lean name without introducing another constant.
  aliases := (getAliasState env).fold (fun rows name targets => Id.run do
    let [target] := targets | return rows
    let some mod := declarationModule? env target | return rows
    if !(`OptimizationDynamics).isPrefixOf mod || env.contains name || isPrivateName name then
      return rows
    return rows.push (aliasRow name target (Linter.isDeprecated env target))) aliases
  IO.println <| (Json.mkObj [("provenance", Json.arr out), ("taxonomy", Json.arr taxonomy),
    ("vocabulary", Json.mkObj [("problem", vocab Taxonomy.problemClasses),
      ("algorithm", vocab Taxonomy.algorithmClasses), ("mode", vocab Taxonomy.modes)]),
    ("main_results", toJson mainResults), ("declarations", Json.mkObj declarations),
    ("aliases", Json.arr aliases)]).pretty
  return 0
