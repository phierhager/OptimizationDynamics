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

private def projectModule? (env : Environment) (decl : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? decl
  let mod ← env.header.moduleNames[idx.toNat]?
  if (`OptimizationDynamics).isPrefixOf mod then some mod else none

/-- Declaration semantics used by statement dependency fingerprints. Theorem proof terms are
excluded by proof irrelevance; definition values and inductive reduction rules are retained. -/
def semanticPayload (info : ConstantInfo) : Json × Array Name := Id.run do
  let mut dependencies := info.type.getUsedConstants
  let mut values : Array Expr := #[]
  let mut extra : Json := Json.null
  match info with
  | .defnInfo val =>
    values := #[val.value]
    extra := toJson (reprStr val.safety)
  | .opaqueInfo val => values := #[val.value]
  | .inductInfo val =>
    dependencies := dependencies ++ (val.all ++ val.ctors).toArray
    extra := array [toJson "inductive", toJson val.numParams, toJson val.numIndices,
      toJson (val.ctors.map Name.toString), toJson val.numNested, toJson val.isRec]
  | .ctorInfo val =>
    dependencies := dependencies.push val.induct
    extra := array [toJson "constructor", toJson val.induct.toString, toJson val.cidx,
      toJson val.numParams, toJson val.numFields]
  | .recInfo val =>
    dependencies := dependencies ++ val.all.toArray ++ (val.rules.map (·.ctor)).toArray
    values := (val.rules.map (·.rhs)).toArray
    extra := array [toJson "recursor", toJson val.numParams, toJson val.numIndices,
      toJson val.numMotives, toJson val.numMinors, toJson val.k,
      toJson (val.rules.map fun rule => (rule.ctor.toString, rule.nfields))]
  | .thmInfo _ => extra := toJson "theorem-type-only"
  | .axiomInfo _ => extra := toJson "axiom"
  | .quotInfo val => extra := toJson <| match val.kind with
      | .type => "quot-type"
      | .ctor => "quot-constructor"
      | .lift => "quot-lift"
      | .ind => "quot-induction"
  for value in values do
    dependencies := dependencies ++ value.getUsedConstants
  return (Json.mkObj [("type", expressionKey info.levelParams info.type),
    ("values", toJson (values.map (expressionKey info.levelParams))), ("extra", extra)],
    dependencies)

/-- Collect a deduplicated graph of project definitions reachable from theorem statements. -/
def semanticGraph (env : Environment) (roots : Array Name) : Array Json := Id.run do
  let mut pending := roots.toList
  let mut visited : NameHashSet := {}
  let mut rows : Array Json := #[]
  while let decl :: remaining := pending do
    pending := remaining
    if visited.contains decl then continue
    visited := visited.insert decl
    let some mod := projectModule? env decl | continue
    let some info := env.find? decl | continue
    let (payload, dependencies) := semanticPayload info
    let project := dependencies.filter (fun name => (projectModule? env name).isSome)
    pending := project.toList ++ pending
    rows := rows.push <| Json.mkObj [("decl", toJson decl.toString),
      ("module", toJson mod.toString), ("payload", payload),
      ("dependencies", toJson (project.map Name.toString))]
  return rows

end ResultRegistry

/-- Export theorem candidates from the complete library, never examples or imported mathlib. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `OptimizationDynamics.All }] {} (trustLevel := 1024)
    (loadExts := true)
  let opts := Options.empty |>.setBool `pp.universes true |>.setBool `pp.explicit true
    |>.setBool `pp.fullNames true |>.set `pp.width (100 : Nat)
    |>.set `maxHeartbeats (10000000 : Nat)
  let ctx : Core.Context := { fileName := "<results>", fileMap := default, options := opts }
  let ((rows, graph), _) ← (Core.CoreM.toIO · ctx { env }) do
    let mut rows : Array Json := #[]
    let mut statementRoots : Array Name := #[]
    for entry in Provenance.allEntries env do
      let some (.thmInfo info) := env.find? entry.declName | continue
      if isPrivateName entry.declName || entry.declName.isInternalDetail then continue
      let some idx := env.getModuleIdxFor? entry.declName | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`OptimizationDynamics).isPrefixOf mod do continue
      let ranges ← findDeclarationRanges? entry.declName
      let (statement, parameters, conclusion) ← Meta.MetaM.run' do
        let statement ← Meta.ppExpr info.type
        withOptions (fun options => options.setBool `pp.explicit false |>.setBool `pp.universes false
            |>.setBool `pp.fullNames false) do
          Meta.forallTelescope info.type fun binders conclusion => do
            let mut parameters : Array Json := #[]
            for binder in binders do
              let localDecl ← binder.fvarId!.getDecl
              let role ← if ← Meta.isProp localDecl.type then pure "hypothesis"
                else pure (if localDecl.binderInfo == .instImplicit then "instance" else "parameter")
              parameters := parameters.push <| Json.mkObj [
                ("name", toJson localDecl.userName.toString),
                ("type", toJson (← Meta.ppExpr localDecl.type).pretty), ("role", toJson role)]
            return (statement.pretty, parameters, (← Meta.ppExpr conclusion).pretty)
      let axioms ← collectAxioms entry.declName
      let constants := info.type.getUsedConstants
      statementRoots := statementRoots ++ constants
      let doc := (← findDocString? env entry.declName).getD ""
      rows := rows.push <| entry.toJsonObj.mergeObj <| Json.mkObj [
        ("module", toJson mod.toString), ("docstring", toJson doc),
        ("formal_statement", toJson statement),
        ("parameters", toJson parameters), ("conclusion", toJson conclusion),
        ("expression", ResultRegistry.expressionKey info.levelParams info.type),
        ("type_constants", toJson (constants.map Name.toString)),
        ("axioms", toJson (axioms.map Name.toString)),
        ("line", toJson ((ranges.map (·.range.pos.line)).getD 1)),
        ("end_line", toJson ((ranges.map (·.range.endPos.line)).getD 1))]
    return (rows, ResultRegistry.semanticGraph env statementRoots)
  IO.println <| (Json.mkObj [("format", toJson "lean-expr-v1"),
    ("lean_version", toJson Lean.versionString), ("results", toJson rows),
    ("semantic_graph", toJson graph)]).compress
  return 0
