/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public meta import Lean.Meta.CongrTheorems
public import Batteries.Tactic.Alias
public import Batteries.Tactic.Lint.Basic
import Lean.Exception

/-!
# Provenance attributes

Every headline result of `OptimizationDynamics` records where it comes from. This file provides
three mutually exclusive attributes:

* `@[cite key "locator" (relation := r)]` — the result is taken from the literature. `key` is a
  BibTeX key of `docs/references.bib`, `locator` pins the statement inside the source
  (e.g. `"Theorem 3.1"`), and `r` records how the formal statement relates to the source:
  `exact` (default), `generalizes`, `specializes` or `adapted`.
* `@[original "note"]` — the result is new to this library (with an optional pointer to an
  internal note or draft).
* `@[folklore]` — a standard fact without a canonical source.

In addition, `@[main_result]` marks a declaration as a headline result, which obliges it to carry
a provenance attribute.

The attributes store their data in `provenanceExt` and are checked by the `provenance` environment
linter (`lake lint`), which also requires the docstring of a cited declaration to mention the
citation in mathlib's `[key]` format (which `doc-gen4` links to the bibliography). The docstring
is thus the human-readable record and the attribute the machine-readable one; the linter keeps them
in sync. `lake exe citations` exports
the extension as JSON; `scripts/check_citations.py` validates every key against
`docs/references.bib`.

The *label* of a cited result is its fully qualified declaration name. Renames must leave a
compatibility name behind so labels used in external documents keep resolving. A plain theorem
`alias` of a recorded declaration shares its provenance without adding a second index entry.
-/

public meta section

open Lean Elab

namespace OptimizationDynamics.Provenance

/-- How the formal statement relates to the statement in the cited source. -/
inductive Relation where
  /-- The formal statement is the source's statement. -/
  | exact
  /-- The formal statement implies the source's statement (weaker hypotheses or stronger
  conclusion). -/
  | generalizes
  /-- The formal statement is a special case of the source's statement. -/
  | specializes
  /-- The formal statement is a variant whose relation to the source is neither of the above;
  the docstring must explain the difference. -/
  | adapted
  deriving BEq, Hashable, Repr, Inhabited

/-- The lowercase name of a relation, as written in the attribute and in exported JSON. -/
def Relation.toString : Relation → String
  | .exact => "exact"
  | .generalizes => "generalizes"
  | .specializes => "specializes"
  | .adapted => "adapted"

instance : ToString Relation := ⟨Relation.toString⟩

/-- Parse the lowercase name of a relation. -/
def Relation.ofString? : String → Option Relation
  | "exact" => some .exact
  | "generalizes" => some .generalizes
  | "specializes" => some .specializes
  | "adapted" => some .adapted
  | _ => none

/-- The provenance of a single declaration. -/
inductive Source where
  /-- A result from the literature: BibTeX key, locator inside the source, and relation. -/
  | cite (key : String) (locator : String) (relation : Relation)
  /-- A result original to this library, with an optional note. -/
  | original (note : String)
  /-- A standard fact without a canonical source. -/
  | folklore
  deriving BEq, Hashable, Repr, Inhabited

/-- The kind of a provenance record, as a lowercase string. -/
def Source.kind : Source → String
  | .cite .. => "cite"
  | .original .. => "original"
  | .folklore => "folklore"

/-- A provenance record attached to a declaration. -/
structure Entry where
  /-- The declaration carrying the record. -/
  declName : Name
  /-- Where the declaration comes from. -/
  source : Source
  deriving BEq, Hashable, Repr, Inhabited

/-- Serialize a provenance record to JSON (consumed by `scripts/check_citations.py`). -/
def Entry.toJsonObj (e : Entry) : Json :=
  let base : List (String × Json) := [("decl", toJson e.declName.toString),
    ("kind", toJson e.source.kind)]
  match e.source with
  | .cite key loc rel => Json.mkObj <| base ++
      [("key", toJson key), ("locator", toJson loc), ("relation", toJson rel.toString)]
  | .original note => Json.mkObj <| base ++ [("note", toJson note)]
  | .folklore => Json.mkObj base

/-- The environment extension storing all provenance records.
`addImportedFn` is a constant function to avoid overhead during initialization. -/
initialize provenanceExt : SimplePersistentEnvExtension Entry (Array (Array Entry)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn entries := entries
    addEntryFn entries _ := entries
  }

/-- All provenance records visible in the environment: imported ones and those of the current
module. -/
def allEntries (env : Environment) : Array Entry :=
  (provenanceExt.getState env).flatten ++ (provenanceExt.getEntries env).toArray

/-- The provenance record of `declName`, if any. -/
def find? (env : Environment) (declName : Name) : Option Entry :=
  (allEntries env).find? (·.declName == declName)

/-- Record `src` for `decl`, failing if `decl` already carries a provenance record. -/
def addSource (decl : Name) (src : Source) : CoreM Unit := do
  if let some e := find? (← getEnv) decl then
    throwError "`{decl}` already carries provenance `{e.source.kind}`; \
      a declaration has exactly one source"
  modifyEnv (provenanceExt.addEntry · { declName := decl, source := src })

/-- `@[cite key "locator" (relation := r)]` records that a declaration formalizes a result from the
literature. `key` must be a BibTeX key of `docs/references.bib`; the locator (e.g. `"Theorem 3.1"`)
is optional; the relation is one of `exact` (default), `generalizes`, `specializes`, `adapted`. -/
syntax (name := cite) "cite " ident (ppSpace str)? (" (" &"relation" " := " ident ")")? : attr

/-- `@[original "note"]` records that a declaration is a result original to this library. -/
syntax (name := original) "original" (ppSpace str)? : attr

/-- `@[folklore]` records that a declaration is a standard fact without a canonical source. -/
syntax (name := folklore) "folklore" : attr

initialize registerBuiltinAttribute {
  name := `cite
  descr := "Record the literature source of a declaration."
  add := fun decl stx _kind => do
    let `(attr| cite $key $[$loc]? $[(relation := $rel)]?) := stx | throwUnsupportedSyntax
    let relation ← match rel with
      | none => pure Relation.exact
      | some r => match Relation.ofString? r.getId.toString with
        | some r' => pure r'
        | none => throwErrorAt r "unknown relation `{r.getId}`; expected one of \
            `exact`, `generalizes`, `specializes`, `adapted`"
    addSource decl (.cite key.getId.toString ((loc.map (·.getString)).getD "") relation)
  applicationTime := .afterTypeChecking
}

initialize registerBuiltinAttribute {
  name := `original
  descr := "Record that a declaration is original to this library."
  add := fun decl stx _kind => do
    let `(attr| original $[$note]?) := stx | throwUnsupportedSyntax
    addSource decl (.original ((note.map (·.getString)).getD ""))
  applicationTime := .afterTypeChecking
}

initialize registerBuiltinAttribute {
  name := `folklore
  descr := "Record that a declaration is a standard fact without a canonical source."
  add := fun decl _stx _kind => addSource decl .folklore
  applicationTime := .afterTypeChecking
}

/-- `@[main_result]` marks a headline result; the `provenance` linter requires it to carry one of
`@[cite]`, `@[original]`, `@[folklore]`. -/
initialize mainResultAttr : TagAttribute ←
  registerTagAttribute `main_result
    "Mark a declaration as a headline result that must carry a provenance attribute."

/-- Module prefixes whose public theorems are results (not API) and therefore must carry a
provenance attribute. -/
def resultModulePrefixes : List Name :=
  [`OptimizationDynamics.Convergence]

/-- Whether `declName` is required to carry a provenance attribute. -/
def requiresProvenance (env : Environment) (declName : Name) : Bool := Id.run do
  if mainResultAttr.hasTag env declName then return true
  let some info := env.find? declName | return false
  unless info matches .thmInfo _ do return false
  if declName.isInternalDetail || isPrivateName declName then return false
  -- The simplifier can materialize an imported definition's congruence proof in this module.
  if (Lean.Meta.congrKindsExt.find? env declName).isSome then return false
  if let some (.plain target) := Batteries.Tactic.Alias.aliasExt.find? env declName then
    if (find? env target).isSome then return false
  let some modIdx := env.getModuleIdxFor? declName | return false
  let some modName := env.header.moduleNames[modIdx.toNat]? | return false
  return resultModulePrefixes.any (·.isPrefixOf modName)


/-- Check a single declaration: results must carry a provenance record; a cited declaration's
docstring must mention every citation key as `[key]`; an `adapted` citation's docstring must
explain the difference to the source (it must contain the phrase "differs from"). -/
def checkDecl (declName : Name) : CoreM (Option MessageData) := do
  let env ← getEnv
  match find? env declName with
  | none =>
    if requiresProvenance env declName then
      return some "missing provenance attribute (`@[cite]`, `@[original]` or `@[folklore]`)"
    return none
  | some { source := .cite key _ rel, .. } =>
    let doc := (← findDocString? env declName).getD ""
    unless (doc.splitOn s!"[{key}]").length > 1 do
      return some m!"cites `{key}` but its docstring does not mention `[{key}]`"
    if rel == .adapted && (doc.splitOn "differs from").length ≤ 1 then
      return some m!"is cited with `(relation := adapted)` but its docstring does not explain \
        how it differs from the source"
    return none
  | some _ => return none

/-- A linter checking that every result (a public theorem in a results module, or a declaration
tagged `@[main_result]`) records its provenance with `@[cite]`, `@[original]` or `@[folklore]`,
and that cited declarations mention their citation in the docstring. -/
@[env_linter] def _root_.Batteries.Tactic.Lint.provenance : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "All results record their provenance consistently."
  errorsFound := "PROVENANCE PROBLEMS:"
  test declName := checkDecl declName

end OptimizationDynamics.Provenance
