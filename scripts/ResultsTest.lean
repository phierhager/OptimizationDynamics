/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Results

open Lean
open ResultRegistry

-- Binder renaming and metadata must not change the structural statement representation.
#guard expressionKey [] (.forallE `x (.sort .zero) (.bvar 0) .default) ==
  expressionKey [] (.forallE `y (.sort .zero) (.bvar 0) .default)
#guard expressionKey [] (.mdata {} (.const `Nat [])) ==
  expressionKey [] (.const `Nat [])
#guard expressionKey [`u] (.sort (.param `u)) ==
  expressionKey [`v] (.sort (.param `v))
-- Mathematical constants and implicitness remain visible to the fingerprint.
#guard expressionKey [] (.const `Nat []) != expressionKey [] (.const `Int [])
#guard expressionKey [] (.forallE `x (.sort .zero) (.bvar 0) .default) !=
  expressionKey [] (.forallE `x (.sort .zero) (.bvar 0) .implicit)

-- Hash-consed DAG representation preserves invariance, sensitivity, and sharing independence.
#guard expressionDagKey [] (.forallE `x (.sort .zero) (.bvar 0) .default) ==
  expressionDagKey [] (.forallE `y (.sort .zero) (.bvar 0) .default)
#guard expressionDagKey [] (.mdata {} (.const `Nat [])) ==
  expressionDagKey [] (.const `Nat [])
#guard expressionDagKey [`u] (.sort (.param `u)) ==
  expressionDagKey [`v] (.sort (.param `v))
#guard expressionDagKey [] (.const `Nat []) != expressionDagKey [] (.const `Int [])
#guard expressionDagKey [] (.forallE `x (.sort .zero) (.bvar 0) .default) !=
  expressionDagKey [] (.forallE `x (.sort .zero) (.bvar 0) .implicit)
#guard
  let s := Expr.app (.const `Nat.succ []) (.const `Nat.zero [])
  expressionDagKey [] (.app s s) ==
    expressionDagKey [] (.app (.app (.const `Nat.succ []) (.const `Nat.zero []))
      (.app (.const `Nat.succ []) (.const `Nat.zero [])))

-- Deeply shared DAGs (2^30 unshared nodes) switch to `dag-v2` and finish instantaneously.
private def sharedDag : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let child := sharedDag n e
    .app child child

#guard
  let key := expressionKey [] (sharedDag 30 (.const `Nat []))
  match key with
  | .arr #[.str "dag-v2", .num _, .arr nodes] => nodes.size == 31
  | _ => false

private def definition (value : Expr) : ConstantInfo := .defnInfo {
  name := `OptimizationDynamics.fixture
  levelParams := []
  type := .const `Nat []
  value := value
  hints := .abbrev
  safety := .safe
}

-- A definition can change meaning while its name and type remain unchanged.
#guard (semanticPayload (definition (.lit (.natVal 0)))).1 !=
  (semanticPayload (definition (.lit (.natVal 1)))).1

private def proof (value : Expr) : ConstantInfo := .thmInfo {
  name := `OptimizationDynamics.fixtureProof
  levelParams := []
  type := .const `True []
  value := value
}

-- Proof refactoring alone does not change statement semantics (Lean proof irrelevance).
#guard (semanticPayload (proof (.const `True.intro []))).1 ==
  (semanticPayload (proof (.mdata {} (.const `True.intro [])))).1
-- References hidden inside definition bodies must enter the dependency closure.
#guard (semanticPayload (definition (.const `OptimizationDynamics.hidden []))).2.contains
  `OptimizationDynamics.hidden

-- A proposition-valued instance is a kernel theorem, unlike a data-valued instance.
private class VerifiedProposition : Prop where
  evidence : (0 : Nat) = 0

private instance verifiedPropositionInstance : VerifiedProposition := ⟨rfl⟩

run_meta do
  let env ← getEnv
  match env.find? ``verifiedPropositionInstance with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Proposition-valued instance was not exported as a theorem"
