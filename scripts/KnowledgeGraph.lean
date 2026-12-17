/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Lean

/-!
# `lake exe knowledgegraph`: export the compiled declaration graph

Usage:
```
lake exe knowledgegraph --out FILE [--root Module]... [--include Prefix]... [--exclude Prefix]...
  [--detail Prefix]... [--signatures Prefix]... [--meta-root Name]...
```

The executable imports the given root modules (default: `Mathlib` and `OptimizationDynamics.All`)
and writes one JSON object per line for every mathematical declaration whose module starts with an
`--include` prefix and with no `--exclude` prefix. Nothing is maintained by hand: every edge is
read from the elaborated, kernel-checked constants.

* `t` lists the declarations used by the *statement* (the type, and the constructor types of an
  inductive type or structure);
* `v` lists the further declarations used by the *proof* or definition body.

Edges are reported between graph nodes only. Constructors, projections and recursors are attributed
to their inductive type. Compiler- and elaborator-generated auxiliaries (`_proof_i`, `match_i`,
equation lemmas, ...) are transparent: their own dependencies are attributed to the declarations
that use them. Declarations whose statements mention a `--meta-root` (by default the Lean
metaprogramming framework, `IO` and tactic namespaces) are omitted as non-mathematical.

For modules under a `--detail` prefix the export also contains pretty-printed hypotheses and the
conclusion, the transitive axioms, provenance records and convergence classifications. Modules under
a `--signatures` prefix receive a pretty-printed signature. `scripts/knowledge_graph.py` consumes the
output; it never infers a dependency that is reported here as formally verified.
-/

open Lean Meta OptimizationDynamics

namespace KnowledgeGraph

/-- Command-line configuration. -/
structure Config where
  /-- Output file (JSON lines). -/
  out : System.FilePath := ".lake/knowledge-graph/declarations.jsonl"
  /-- Modules to import. -/
  roots : Array Name := #[]
  /-- Module prefixes whose declarations become graph nodes. -/
  includes : Array Name := #[]
  /-- Module prefixes excluded from the graph. -/
  excludes : Array Name := #[]
  /-- Module prefixes with hypotheses, conclusion, axioms and provenance. -/
  detail : Array Name := #[]
  /-- Module prefixes with pretty-printed signatures. -/
  signatures : Array Name := #[]
  /-- Namespaces marking metaprogramming declarations (in names or statements). -/
  metaRoots : Array Name := #[]
  /-- Heartbeat budget (in thousands) for pretty-printing one declaration. -/
  heartbeats : Nat := 20000
  /-- Number of parallel export tasks. -/
  jobs : Nat := 4

/-- Parse the command line; flags may be repeated. -/
def parseArgs : List String → Config → Except String Config
  | [], c => .ok c
  | "--out" :: v :: rest, c => parseArgs rest { c with out := v }
  | "--root" :: v :: rest, c => parseArgs rest { c with roots := c.roots.push v.toName }
  | "--include" :: v :: rest, c => parseArgs rest { c with includes := c.includes.push v.toName }
  | "--exclude" :: v :: rest, c => parseArgs rest { c with excludes := c.excludes.push v.toName }
  | "--detail" :: v :: rest, c => parseArgs rest { c with detail := c.detail.push v.toName }
  | "--signatures" :: v :: rest, c =>
    parseArgs rest { c with signatures := c.signatures.push v.toName }
  | "--meta-root" :: v :: rest, c =>
    parseArgs rest { c with metaRoots := c.metaRoots.push v.toName }
  | "--heartbeats" :: v :: rest, c => match v.toNat? with
    | some n => parseArgs rest { c with heartbeats := n }
    | none => .error s!"--heartbeats expects a number, got {v}"
  | "--jobs" :: v :: rest, c => match v.toNat? with
    | some n => parseArgs rest { c with jobs := n }
    | none => .error s!"--jobs expects a number, got {v}"
  | arg :: _, _ => .error s!"unknown or incomplete argument: {arg}"

/-- Fill in the documented defaults for options that were not given. -/
def Config.withDefaults (c : Config) : Config :=
  { c with
    roots := if c.roots.isEmpty then #[`Mathlib, `OptimizationDynamics.All] else c.roots
    includes := if c.includes.isEmpty then #[`Mathlib, `OptimizationDynamics, `FixedPointTheorems]
      else c.includes
    detail := if c.detail.isEmpty then #[`OptimizationDynamics, `FixedPointTheorems] else c.detail
    metaRoots := if c.metaRoots.isEmpty then
      #[`Lean, `Lake, `IO, `EIO, `BaseIO, `Mathlib.Tactic, `Mathlib.Meta, `Mathlib.Linter,
        `Mathlib.Notation, `Aesop, `Qq, `ProofWidgets, `Plausible, `Batteries.Tactic]
      else c.metaRoots }

/-- Whether `n` lies under one of the prefixes. -/
def under (prefixes : Array Name) (n : Name) : Bool := prefixes.any (·.isPrefixOf n)

/-- The defining module of an imported constant. -/
def moduleOf? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- Human-facing name of a constant (private prefixes removed). -/
def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- How a constant enters the graph. -/
inductive Role where
  /-- A graph node. -/
  | node
  /-- Part of another declaration (constructor, projection, recursor, generated lemma). -/
  | owner (decl : Name)
  /-- Generated auxiliary; its dependencies are attributed to its users. -/
  | transparent
  /-- Outside the graph. -/
  | external

/-- Final name components of lemmas generated automatically for inductive types. -/
def generatedSuffixes : List String :=
  ["sizeOf_spec", "injEq", "inj", "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim",
    "ctorElimType", "sizeOf", "below", "brecOn", "binductionOn", "recOn", "casesOn"]

/-- Classify a constant. -/
def role (env : Environment) (cfg : Config) (n : Name) : Role := Id.run do
  let some info := env.find? n | return .external
  let some mod := moduleOf? env n | return .external
  unless under cfg.includes mod && !under cfg.excludes mod do return .external
  match info with
  | .ctorInfo v => return .owner v.induct
  | .recInfo _ => return .owner n.getPrefix
  | .quotInfo _ => return .external
  | _ => pure ()
  if isAuxRecursor env n || isNoConfusion env n then return .owner n.getPrefix
  if let some p := env.getProjectionFnInfo? n then return .owner p.ctorName.getPrefix
  if let .str parent last := n then
    if generatedSuffixes.contains last then
      if let some (.inductInfo _) := env.find? parent then return .owner parent
      if let some (.ctorInfo v) := env.find? parent then return .owner v.induct
  let user := userName n
  -- Equation lemmas, congruence lemmas and other names realized on demand.
  if user.isInternalDetail || isReservedName env user then return .transparent
  if under cfg.metaRoots user then return .external
  if info.type.getUsedConstants.any (under cfg.metaRoots) then return .external
  return .node

/-- The node kind shown in the graph. -/
def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => if isInstanceCore env n then "instance" else "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
    if isInstanceCore env n then "instance"
    else if getReducibilityStatusCore env n matches .reducible then "abbrev"
    else "definition"
  | _ => "other"

/-- Constants occurring in the statement of a declaration (for inductive types, also in the
constructor types, so that a structure depends on its fields and parents). -/
def statementConstants (env : Environment) : ConstantInfo → Array Name
  | .inductInfo v => v.ctors.foldl (init := v.type.getUsedConstants) fun acc ctor =>
      match env.find? ctor with
      | some info => acc ++ info.type.getUsedConstants
      | none => acc
  | info => info.type.getUsedConstants

/-- Constants occurring in the proof or definition body. -/
def valueConstants : ConstantInfo → Array Name
  | .thmInfo v => v.value.getUsedConstants
  | .defnInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | _ => #[]

/-- Memo tables of the dependency resolution. -/
structure Memo where
  /-- Classification of every constant seen so far. -/
  roles : Std.HashMap Name Role := {}
  /-- Graph nodes standing for each transparent auxiliary. -/
  expansions : Std.HashMap Name (Array Name) := {}

/-- Memoized resolution of non-node constants to graph nodes. -/
abbrev ResolveM := StateT Memo (ReaderT (Environment × Config) Id)

/-- Memoized `role`. -/
def roleM (n : Name) : ResolveM Role := do
  if let some r := (← get).roles[n]? then return r
  let (env, cfg) ← read
  let r := role env cfg n
  modify fun m => { m with roles := m.roles.insert n r }
  return r

/-- Graph nodes a used constant stands for. -/
partial def resolve (n : Name) (fuel : Nat := 64) : ResolveM (Array Name) := do
  match ← roleM n with
  | .node => return #[n]
  | .external => return #[]
  | .owner o => if fuel == 0 then return #[] else resolve o (fuel - 1)
  | .transparent =>
    if let some cached := (← get).expansions[n]? then return cached
    -- The provisional empty entry guards against cycles through generated auxiliaries.
    modify fun m => { m with expansions := m.expansions.insert n #[] }
    let (env, _) ← read
    let some info := env.find? n | return #[]
    let mut out : Array Name := #[]
    let mut seen : NameSet := {}
    for c in statementConstants env info ++ valueConstants info do
      for r in ← resolve c fuel do
        unless seen.contains r do
          seen := seen.insert r
          out := out.push r
    modify fun m => { m with expansions := m.expansions.insert n out }
    return out

/-- Resolve and deduplicate a list of used constants, excluding `self`. -/
def resolveAll (self : Name) (cs : Array Name) (skip : NameSet := {}) :
    ResolveM (Array Name) := do
  let mut seen := skip.insert self
  let mut out := #[]
  for c in cs do
    for r in ← resolve c do
      unless seen.contains r do
        seen := seen.insert r
        out := out.push r
  return out

/-- Pretty-print with a fresh heartbeat budget; failures yield `none`. -/
def safely {α} (x : MetaM α) : CoreM (Option α) :=
  withCurrHeartbeats <| tryCatchRuntimeEx (some <$> x.run') fun _ => pure none

/-- Hypotheses and parameters of a declaration with its conclusion. -/
def binders (type : Expr) : MetaM (Array Json × String) :=
  forallTelescope type fun xs conclusion => do
    let mut rows := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let role ← if ← isProp decl.type then pure "hypothesis"
        else pure (if decl.binderInfo.isInstImplicit then "instance" else "parameter")
      rows := rows.push <| Json.arr #[toJson role, toJson decl.userName.eraseMacroScopes.toString,
        toJson (← ppExpr decl.type).pretty]
    return (rows, (← ppExpr conclusion).pretty)

/-- One JSON line for a node. -/
def nodeJson (env : Environment) (cfg : Config) (n : Name) (info : ConstantInfo) (mod : Name)
    (taxonomy : Std.HashMap Name Taxonomy.Entry) (t v : Array Name) : CoreM Json := do
  let mut fields : List (String × Json) := [
    ("n", toJson n.toString), ("k", toJson (kindOf env n info)), ("m", toJson mod.toString),
    ("t", toJson (t.map Name.toString)), ("v", toJson (v.map Name.toString))]
  if isPrivateName n then fields := ("p", toJson true) :: fields
  if Linter.isDeprecated env n then fields := ("dep", toJson true) :: fields
  if let some ranges ← findDeclarationRanges? n then
    fields := ("r", toJson #[ranges.range.pos.line, ranges.range.endPos.line]) :: fields
  if let some doc ← findDocString? env n then
    unless doc.isEmpty do fields := ("doc", toJson doc) :: fields
  let maxHeartbeats := cfg.heartbeats * 1000
  let opts := ({} : Options) |>.set `pp.width (100 : Nat) |>.setBool `pp.proofs false
    |>.set `maxHeartbeats cfg.heartbeats
  if under cfg.signatures mod || under cfg.detail mod then
    let sig ← withOptions (fun _ => opts) <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats }) <|
      safely do return (← PrettyPrinter.ppSignature n).fmt.pretty 100
    if let some sig := sig then fields := ("sig", toJson sig) :: fields
  if under cfg.detail mod then
    let parts ← withOptions (fun _ => opts) <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats }) <| safely (binders info.type)
    if let some (rows, conclusion) := parts then
      fields := ("hyp", toJson rows) :: ("concl", toJson conclusion) :: fields
    let axioms ← collectAxioms n
    fields := ("ax", toJson (axioms.map Name.toString)) :: fields
    if let some entry := Provenance.find? env n then
      fields := ("prov", entry.toJsonObj) :: fields
    if let some entry := taxonomy[n]? then
      fields := ("tax", Json.mkObj [("problem", toJson entry.problem),
        ("algorithm", toJson entry.algorithm), ("mode", toJson entry.mode),
        ("rate", toJson entry.rate)]) :: fields
    if Provenance.mainResultAttr.hasTag env n then fields := ("main", toJson true) :: fields
  return Json.mkObj fields


/-- Export the nodes of the given modules to `out`; returns the number of nodes. -/
def exportModules (env : Environment) (cfg : Config) (modules : Array Nat)
    (taxonomy : Std.HashMap Name Taxonomy.Entry) (out : System.FilePath) : IO Nat := do
  let handle ← IO.FS.Handle.mk out .write
  let ctx : Core.Context := {
    fileName := "<knowledge-graph>"
    fileMap := default
    maxHeartbeats := cfg.heartbeats * 1000 }
  let (count, _) ← (Core.CoreM.toIO · ctx { env }) do
    let mut memo : Memo := {}
    let mut count := 0
    for idx in modules do
      let mod := env.header.moduleNames[idx]!
      for n in env.header.moduleData[idx]!.constNames do
        -- Names realized on demand can be stored by several modules; keep the home module.
        unless (env.getModuleIdxFor? n).map (·.toNat) == some idx do continue
        let (r, memo') := (roleM n).run memo |>.run (env, cfg)
        memo := memo'
        unless r matches .node do continue
        let some info := env.find? n | continue
        let ((t, v), memo') := (do
            let t ← resolveAll n (statementConstants env info)
            let v ← resolveAll n (valueConstants info) (t.foldl (·.insert ·) {})
            return (t, v) : ResolveM _).run memo |>.run (env, cfg)
        memo := memo'
        let row ← nodeJson env cfg n info mod taxonomy t v
        handle.putStrLn row.compress
        count := count + 1
    return count
  handle.flush
  return count

end KnowledgeGraph

open KnowledgeGraph in
/-- Entry point: stream the graph as JSON lines, exporting module groups in parallel. -/
unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args {} with
    | .ok cfg => pure cfg.withDefaults
    | .error msg => IO.eprintln msg; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (cfg.roots.map ({ module := · })) {} (trustLevel := 1024)
    (loadExts := true)
  if let some dir := cfg.out.parent then IO.FS.createDirAll dir
  let taxonomy : Std.HashMap Name Taxonomy.Entry :=
    (Taxonomy.allEntries env).foldl (fun m e => m.insert e.declName e) {}
  let selected := (Array.range env.header.moduleNames.size).filter fun idx =>
    let mod := env.header.moduleNames[idx]!
    under cfg.includes mod && !under cfg.excludes mod
  let jobs := max 1 cfg.jobs
  let groups := (Array.range jobs).map fun j =>
    (selected.zipIdx.filter (·.2 % jobs == j)).map (·.1)
  let parts := (Array.range jobs).map fun j => cfg.out.addExtension s!"part{j}"
  let tasks ← (Array.range jobs).mapM fun j =>
    IO.asTask (prio := .dedicated) (exportModules env cfg groups[j]! taxonomy parts[j]!)
  let mut total := 0
  for task in tasks do
    match task.get with
    | .ok n => total := total + n
    | .error e => throw e
  let handle ← IO.FS.Handle.mk cfg.out .write
  for part in parts do
    handle.write (← IO.FS.readBinFile part)
    IO.FS.removeFile part
  handle.flush
  IO.eprintln s!"knowledgegraph: wrote {total} declarations from {selected.size} modules to {cfg.out}"
  return 0
