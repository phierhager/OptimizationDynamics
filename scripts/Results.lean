/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Meta.Provenance
import Lean

/-!
# Result registry extraction

Read the compiled provenance extension, full theorem types, source ranges and transitive axioms.
This executable does not infer mathematical novelty. `scripts/result_registry.py` builds and
runs the axiom audit before accepting its output as fresh verification evidence.
-/

open Lean OptimizationDynamics

namespace ResultRegistry

private def array (xs : List Json) : Json := Json.arr xs.toArray

private def levelKey (params : List Name) : Level → Json
  | .zero => array [toJson "zero"]
  | .succ u => array [toJson "succ", levelKey params u]
  | .max u v => array [toJson "max", levelKey params u, levelKey params v]
  | .imax u v => array [toJson "imax", levelKey params u, levelKey params v]
  | .param n => array [toJson "param", toJson (params.idxOf n)]
  | .mvar n => array [toJson "mvar", toJson n.name.toString]

/-- A versioned structural representation: ignore binder names and metadata, retain constants,
implicitness, universe structure and de Bruijn indices. Not a semantic equivalence test. -/
def expressionKey (params : List Name) : Expr → Json
  | .bvar i => array [toJson "bvar", toJson i]
  | .fvar n => array [toJson "fvar", toJson n.name.toString]
  | .mvar n => array [toJson "mvar", toJson n.name.toString]
  | .sort u => array [toJson "sort", levelKey params u]
  | .const n us => array [toJson "const", toJson n.toString, array (us.map (levelKey params))]
  | .app f a => array [toJson "app", expressionKey params f, expressionKey params a]
  | .lam _ t b bi => array [toJson "lam", toJson (reprStr bi),
      expressionKey params t, expressionKey params b]
  | .forallE _ t b bi => array [toJson "forall", toJson (reprStr bi),
      expressionKey params t, expressionKey params b]
  | .letE _ t v b _ => array [toJson "let", expressionKey params t,
      expressionKey params v, expressionKey params b]
  | .lit l => array [toJson "lit", toJson (reprStr l)]
  | .mdata _ e => expressionKey params e
  | .proj n i e => array [toJson "proj", toJson n.toString, toJson i, expressionKey params e]

end ResultRegistry

/-- Export theorem candidates from the complete library, never examples or imported mathlib. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `OptimizationDynamics.All }] {} (trustLevel := 1024)
    (loadExts := true)
  let opts := Options.empty |>.setBool `pp.universes true |>.setBool `pp.explicit true
    |>.setBool `pp.fullNames true |>.set `pp.width (100 : Nat)
  let ctx : Core.Context := { fileName := "<results>", fileMap := default, options := opts }
  let (rows, _) ← (Core.CoreM.toIO · ctx { env }) do
    let mut rows : Array Json := #[]
    for entry in Provenance.allEntries env do
      let some (.thmInfo info) := env.find? entry.declName | continue
      if isPrivateName entry.declName || entry.declName.isInternalDetail then continue
      let some idx := env.getModuleIdxFor? entry.declName | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`OptimizationDynamics).isPrefixOf mod do continue
      let ranges ← findDeclarationRanges? entry.declName
      let statement ← Meta.MetaM.run' <| Meta.ppExpr info.type
      let axioms ← collectAxioms entry.declName
      let doc := (← findDocString? env entry.declName).getD ""
      rows := rows.push <| entry.toJsonObj.mergeObj <| Json.mkObj [
        ("module", toJson mod.toString), ("docstring", toJson doc),
        ("formal_statement", toJson statement.pretty),
        ("expression", ResultRegistry.expressionKey info.levelParams info.type),
        ("axioms", toJson (axioms.map Name.toString)),
        ("line", toJson ((ranges.map (·.range.pos.line)).getD 1)),
        ("end_line", toJson ((ranges.map (·.range.endPos.line)).getD 1))]
    return rows
  IO.println <| (Json.mkObj [("format", toJson "lean-expr-v1"),
    ("lean_version", toJson Lean.versionString), ("results", toJson rows)]).compress
  return 0
