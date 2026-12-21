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

/-- Wrapper comparing `Expr` by strict equality (including binder names, binder info, and
metadata) for memoization caches. -/
private structure RawExpr where
  val : Expr

private instance : BEq RawExpr := ⟨fun a b => a.val.equal b.val⟩
private instance : Hashable RawExpr := ⟨fun a => a.val.hash⟩

/-- Unshared tree-node threshold above which `expressionKey` emits a canonical hash-consed DAG
(`["dag-v2", root, nodes]`). Expressions at or below this threshold keep the exact `lean-expr-v1`
JSON tree representation. -/
def dagThreshold : Nat := 1000000

private def cappedUnsharedSize (cap : Nat) (e : Expr) : Nat := Id.run do
  let rec go (x : Expr) : StateM (Std.HashMap RawExpr Nat) Nat := do
    let key : RawExpr := ⟨x⟩
    if let some v := (← get).get? key then return v
    let res ← match x with
      | .app f a => pure (min cap (1 + (← go f) + (← go a)))
      | .lam _ t b _ => pure (min cap (1 + (← go t) + (← go b)))
      | .forallE _ t b _ => pure (min cap (1 + (← go t) + (← go b)))
      | .letE _ t v b _ => pure (min cap (1 + (← go t) + (← go v) + (← go b)))
      | .mdata _ inner => go inner
      | .proj _ _ inner => pure (min cap (1 + (← go inner)))
      | _ => pure 1
    modify (·.insert key res)
    return res
  return (go e).run' {}

private def expressionTreeKey (params : List Name) : Expr → Json
  | .bvar i => array [toJson "bvar", toJson i]
  | .fvar n => array [toJson "fvar", toJson n.name.toString]
  | .mvar n => array [toJson "mvar", toJson n.name.toString]
  | .sort u => array [toJson "sort", levelKey params u]
  | .const n us => array [toJson "const", toJson n.toString, array (us.map (levelKey params))]
  | .app f a => array [toJson "app", expressionTreeKey params f, expressionTreeKey params a]
  | .lam _ t b bi => array [toJson "lam", toJson (reprStr bi),
      expressionTreeKey params t, expressionTreeKey params b]
  | .forallE _ t b bi => array [toJson "forall", toJson (reprStr bi),
      expressionTreeKey params t, expressionTreeKey params b]
  | .letE _ t v b _ => array [toJson "let", expressionTreeKey params t,
      expressionTreeKey params v, expressionTreeKey params b]
  | .lit l => array [toJson "lit", toJson (reprStr l)]
  | .mdata _ e => expressionTreeKey params e
  | .proj n i e => array [toJson "proj", toJson n.toString, toJson i, expressionTreeKey params e]

private structure DagState where
  nodes : Array Json := #[]
  nodeCache : Std.HashMap String Nat := {}
  exprCache : Std.HashMap RawExpr Nat := {}

/-- Canonical deterministic post-order hash-consed DAG representation (`O(shared_size)`).
Invariant to binder names, metadata, universe parameter names, and pointer sharing vs unshared
allocation while preserving constants, implicitness, universe structure, and de Bruijn indices. -/
def expressionDagKey (params : List Name) (e : Expr) : Json :=
  let intern (node : Json) : StateM DagState Nat := do
    let key := node.compress
    if let some id := (← get).nodeCache.get? key then return id
    let st ← get
    let id := st.nodes.size
    set { st with nodes := st.nodes.push node, nodeCache := st.nodeCache.insert key id }
    return id
  let rec go (x : Expr) : StateM DagState Nat := do
    let key : RawExpr := ⟨x⟩
    if let some id := (← get).exprCache.get? key then return id
    let id ← match x with
      | .bvar i => intern (array [toJson "bvar", toJson i])
      | .fvar n => intern (array [toJson "fvar", toJson n.name.toString])
      | .mvar n => intern (array [toJson "mvar", toJson n.name.toString])
      | .sort u => intern (array [toJson "sort", levelKey params u])
      | .const n us =>
        intern (array [toJson "const", toJson n.toString, array (us.map (levelKey params))])
      | .app f a =>
        let fi ← go f
        let ai ← go a
        intern (array [toJson "app", toJson fi, toJson ai])
      | .lam _ t b bi =>
        let ti ← go t
        let bi' ← go b
        intern (array [toJson "lam", toJson (reprStr bi), toJson ti, toJson bi'])
      | .forallE _ t b bi =>
        let ti ← go t
        let bi' ← go b
        intern (array [toJson "forall", toJson (reprStr bi), toJson ti, toJson bi'])
      | .letE _ t v b _ =>
        let ti ← go t
        let vi ← go v
        let bi' ← go b
        intern (array [toJson "let", toJson ti, toJson vi, toJson bi'])
      | .lit l => intern (array [toJson "lit", toJson (reprStr l)])
      | .mdata _ inner => go inner
      | .proj n i inner =>
        let ii ← go inner
        intern (array [toJson "proj", toJson n.toString, toJson i, toJson ii])
    modify (fun st => { st with exprCache := st.exprCache.insert key id })
    return id
  let (root, st) := (go e).run {}
  array [toJson "dag-v2", toJson root, Json.arr st.nodes]

/-- A versioned structural representation: ignore binder names and metadata, retain constants,
implicitness, universe structure and de Bruijn indices. Not a semantic equivalence test.
Uses the exact `lean-expr-v1` tree representation up to `dagThreshold`, and switches to the
canonical `O(shared_size)` hash-consed DAG (`["dag-v2", root, nodes]`) above it. -/
def expressionKey (params : List Name) (e : Expr) : Json :=
  if cappedUnsharedSize (dagThreshold + 1) e > dagThreshold then
    expressionDagKey params e
  else
    expressionTreeKey params e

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
