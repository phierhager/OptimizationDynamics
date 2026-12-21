/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Aesop.BuiltinRules
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Attr.Core
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike

/-!
# Soundness of theorem dependency graphs (`27.19`)

Formalizes the abstract graph-theoretic soundness invariants enforced by the repository's
theorem dependency graph generator (`scripts/theorem_dep_graph.py`) and axiom audit:

1. `DepGraph`: directed dependency graph on arbitrary declaration/module vertex type `V` with
   edge relation `dependsOn u v` (`u` depends on `v`).
2. `dep_dag_acyclic_of_topo_rank`: existence of a strict topological ranking `rank : V → ℕ`
   (`dependsOn u v → rank v < rank u`) guarantees acyclicity (no non-empty proof cycle exists in
   `Relation.TransGen`).
3. `dep_dag_well_founded_induction`: strong soundness induction over any finite-rank dependency
   DAG — if every declaration satisfies property `P` whenever all of its direct dependencies do,
   then `P` holds globally for every declaration `u : V`.
4. `dep_dag_axiom_closure_sound`: transitive axiom-footprint propagation — if every declaration
   introduces only local axioms contained in a permitted whitelist `A₀` (e.g.,
   `{propext, Classical.choice, Quot.sound}`), then the cumulative axiom closure of every
   declaration remains strictly inside `A₀`.
-/

@[expose] public section

namespace OptimizationDynamics.Unification

/-- Abstract directed theorem/module dependency graph (`dependsOn u v` means `u` uses `v`). -/
structure DepGraph (V : Type*) where
  /-- Direct dependency relation: `dependsOn u v` means declaration `u` depends on `v`. -/
  dependsOn : V → V → Prop

/-- A strict topological ranking certifies that every dependency strictly lowers the rank. -/
def DepGraph.HasTopoRank {V : Type*} (G : DepGraph V) (rank : V → ℕ) : Prop :=
  ∀ u v, G.dependsOn u v → rank v < rank u

/-- **Topological ranking guarantees acyclicity of dependency graphs (`27.19`).**
For any (possibly infinite) declaration graph `G : DepGraph V`, if `rank : V → ℕ` strictly
decreases along every dependency edge, then `rank v < rank u` along every transitive dependency
path `Relation.TransGen G.dependsOn u v`, and in particular no declaration can depend
transitively on itself (zero circular proof dependencies). -/
@[main_result, folklore]
theorem dep_dag_acyclic_of_topo_rank {V : Type*} (G : DepGraph V) {rank : V → ℕ}
    (hr : G.HasTopoRank rank) :
    (∀ u v, Relation.TransGen G.dependsOn u v → rank v < rank u) ∧
    (∀ u, ¬Relation.TransGen G.dependsOn u u) := by
  have hlt : ∀ u v, Relation.TransGen G.dependsOn u v → rank v < rank u := by
    intro u v h
    induction h with
    | single huv => exact hr _ _ huv
    | tail _ hbc ih => exact lt_trans (hr _ _ hbc) ih
  exact ⟨hlt, fun u hu ↦ Nat.lt_irrefl (rank u) (hlt u u hu)⟩

/-- **Well-founded soundness induction on theorem dependency DAGs (`27.19`).**
If `G : DepGraph V` admits a strict topological ranking `rank : V → ℕ` and property `P : V → Prop`
is locally sound (`∀ u, (∀ v, G.dependsOn u v → P v) → P u`), then `P u` holds for every node
`u : V` (including every leaf node with no dependencies). -/
@[main_result, folklore]
theorem dep_dag_well_founded_induction {V : Type*} (G : DepGraph V) {rank : V → ℕ}
    (hr : G.HasTopoRank rank) {P : V → Prop}
    (hstep : ∀ u, (∀ v, G.dependsOn u v → P v) → P u) :
    ∀ u : V, P u := by
  have hstrong : ∀ k : ℕ, ∀ u : V, rank u ≤ k → P u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      refine hstep u fun v huv ↦ ?_
      have := hr u v huv
      omega
    | succ k ih =>
      intro u hu
      refine hstep u fun v huv ↦ ih v ?_
      have := hr u v huv
      omega
  exact fun u ↦ hstrong (rank u) u le_rfl

/-- **Transitive axiom-closure soundness along dependency DAGs (`27.19`).**
Let `localAxioms : V → Set Ax` assign each declaration the axioms it introduces directly, and let
`closure u : Set Ax` be any cumulative axiom assignment containing `localAxioms u` and every
dependency's axioms (minimal closure: `a ∈ closure u ↔ a ∈ localAxioms u ∨ ∃ v, TransGen u v ∧
a ∈ localAxioms v`). If every declaration introduces only axioms from a permitted whitelist `A₀`,
then the transitive axiom closure of every declaration stays strictly inside `A₀`. -/
@[main_result, folklore]
theorem dep_dag_axiom_closure_sound {V Ax : Type*} (G : DepGraph V) {rank : V → ℕ}
    (hr : G.HasTopoRank rank) (localAxioms : V → Set Ax) (A₀ : Set Ax)
    (hlocal : ∀ u, localAxioms u ⊆ A₀) :
    let transAxioms : V → Set Ax := fun u ↦
      {a | a ∈ localAxioms u ∨ ∃ v, Relation.TransGen G.dependsOn u v ∧ a ∈ localAxioms v}
    (∀ u, transAxioms u ⊆ A₀) ∧
    (∀ u v, G.dependsOn u v → transAxioms v ⊆ transAxioms u) ∧
    (∀ u, localAxioms u ⊆ transAxioms u) := by
  intro transAxioms
  have hsub : ∀ u, transAxioms u ⊆ A₀ := by
    refine dep_dag_well_founded_induction G hr fun u ih a ha ↦ ?_
    rcases ha with hl | ⟨v, huv, hv⟩
    · exact hlocal u hl
    · cases huv with
      | single h => exact ih _ h (Or.inl hv)
      | tail h1 h2 => exact hlocal v hv
  have hmono : ∀ u v, G.dependsOn u v → transAxioms v ⊆ transAxioms u := by
    intro u v huv a ha
    rcases ha with hl | ⟨w, hvw, hw⟩
    · exact Or.inr ⟨v, Relation.TransGen.single huv, hl⟩
    · exact Or.inr ⟨w, Relation.TransGen.head huv hvw, hw⟩
  exact ⟨hsub, hmono, fun u a ha ↦ Or.inl ha⟩

end OptimizationDynamics.Unification
