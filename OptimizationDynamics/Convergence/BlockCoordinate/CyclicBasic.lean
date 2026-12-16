/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/BlockCoordinateDescent/Convergence.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026s]).
Changes: shared trajectory limit sets, ordinary coordinate injections and set indicators,
constructed paths from compact initial sublevels, and explicit IsMinOn slice conditions.
-/

module

public import OptimizationDynamics.Dynamics.CyclicBlockCoordinate
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Semicontinuity.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Constructed exact finite block cycles from a compact initial sublevel -/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics

private lemma phi_prefix_step_le {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBlockCoordinateSequence X Φ x)
    (k : ℕ) (i : Fin (m + 1)) :
    Φ (cyclicBlockPrefix (x k) (x (k + 1)) (i.1 + 1)) ≤ Φ (cyclicBlockPrefix (x k) (x (k + 1))
      i.1) := by
  have hmin := hx.isMinOn_step k i
  rw [isMinOn_iff] at hmin
  have hle := hmin (x k i) (hx.mem_coord k i)
  rwa [update_cyclicBlockPrefix, update_cyclicBlockPrefix_self] at hle

private lemma phi_prefix_antitone {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBlockCoordinateSequence X Φ x)
    (k : ℕ) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ m + 1) :
    Φ (cyclicBlockPrefix (x k) (x (k + 1)) s) ≤ Φ (cyclicBlockPrefix (x k) (x (k + 1)) r) := by
  induction s with
  | zero => obtain rfl : r = 0 := Nat.le_zero.1 hrs; exact le_rfl
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · have hs_lt : s < m + 1 := Nat.lt_of_succ_le hs
      exact (phi_prefix_step_le hx k ⟨s, hs_lt⟩).trans (ih (Nat.lt_succ_iff.1 hlt) hs_lt.le)

/-- Every intermediate objective lies between the old and new sweep objectives.
This differs from [paperlib2026s] by using the shared cyclic dynamics. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Intermediate objectives between consecutive cyclic sweep values")]
theorem IsCyclicBlockCoordinateSequence.prefix_bounds
    {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBlockCoordinateSequence X Φ x)
    (k : ℕ) {r : ℕ} (hr : r ≤ m + 1) :
    Φ (x (k + 1)) ≤ Φ (cyclicBlockPrefix (x k) (x (k + 1)) r) ∧
      Φ (cyclicBlockPrefix (x k) (x (k + 1)) r) ≤ Φ (x k) :=
  ⟨by simpa only [cyclicBlockPrefix_succ] using phi_prefix_antitone hx k hr le_rfl,
   by simpa only [cyclicBlockPrefix_zero] using phi_prefix_antitone hx k (Nat.zero_le r) hr⟩

/-- Exact cyclic coordinate sweeps have nonincreasing objective values.
This differs from [paperlib2026s] by using the shared cyclic dynamics. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Monotone nonincreasing exact cyclic objective values")]
theorem IsCyclicBlockCoordinateSequence.antitone_obj
    {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {Φ : (∀ i, E i) → EReal} {x : ℕ → ∀ i, E i} (hx : IsCyclicBlockCoordinateSequence X Φ x) :
    Antitone (fun k ↦ Φ (x k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    simpa only [cyclicBlockPrefix_zero] using (IsCyclicBlockCoordinateSequence.prefix_bounds hx k
      (Nat.zero_le (m + 1))).1

section Construction

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)]

private lemma compact_coordinate_min {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {c : EReal} (hlsc : LowerSemicontinuous Φ)
    (hK : IsCompact {z | z ∈ pi univ X ∧ Φ z ≤ c})
    (p : ∀ i, E i) (hp : p ∈ pi univ X ∧ Φ p ≤ c) (i : Fin (m + 1)) :
    ∃ u ∈ X i, (Function.update p i u ∈ pi univ X ∧ Φ (Function.update p i u) ≤ c) ∧
      IsMinOn (fun v ↦ Φ (Function.update p i v)) (X i) u := by
  let s := {z | z ∈ pi univ X ∧ Φ z ≤ c} ∩ {z : ∀ i, E i | ∀ j, j ≠ i → z j = p j}
  have hs : IsCompact s := hK.inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply j) continuous_const)
  have hne : s.Nonempty := ⟨p, hp, fun _ _ ↦ rfl⟩
  obtain ⟨q, hq, hmin⟩ := (hlsc.lowerSemicontinuousOn s).exists_isMinOn hne hs
  have heq : Function.update p i (q i) = q := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, hq.2 j hji]
  refine ⟨q i, hq.1.1 i (mem_univ i), by rw [heq]; exact hq.1, fun v hv ↦ ?_⟩
  change Φ (Function.update p i (q i)) ≤ Φ (Function.update p i v)
  rw [heq]
  have hvpi : Function.update p i v ∈ pi univ X := by
    intro j _
    by_cases hji : j = i
    · subst hji; simpa using hv
    · simpa [Function.update_of_ne hji] using hp.1 j (mem_univ j)
  by_cases hvK : Φ (Function.update p i v) ≤ c
  · exact hmin ⟨⟨hvpi, hvK⟩, fun j hj ↦ Function.update_of_ne hj _ _⟩
  · exact hq.1.2.trans (lt_of_not_ge hvK).le

/-- **Constructed finite cyclic coordinate sweep.** Lower semicontinuity and one compact
feasible sublevel construct successive global slice minima over all the coordinate constraints.
This differs from [paperlib2026s] by constructing every minimum from the compact initial
sublevel rather than assuming a sequence or supplied slice-attainment witnesses. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed exact finite cyclic coordinate sweep")]
theorem cyclicBlockCoordinate_sweep_exists
    {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal} {c : EReal}
    (hlsc : LowerSemicontinuous Φ) (hK : IsCompact {z | z ∈ pi univ X ∧ Φ z ≤ c})
    (p : ∀ i, E i) (hp : p ∈ pi univ X ∧ Φ p ≤ c) :
    ∃ q, (q ∈ pi univ X ∧ Φ q ≤ c) ∧
      ∀ i : Fin (m + 1), IsMinOn
        (fun y ↦ Φ (Function.update (cyclicBlockPrefix p q i.val) i y)) (X i) (q i) := by
  have hsweep : ∀ r : ℕ, r ≤ m + 1 →
      ∃ q, (q ∈ pi univ X ∧ Φ q ≤ c) ∧
        (∀ i : Fin (m + 1), r ≤ i.val → q i = p i) ∧
        ∀ i : Fin (m + 1), i.val < r → IsMinOn
          (fun y ↦ Φ (Function.update (cyclicBlockPrefix p q i.val) i y)) (X i) (q i) := by
    intro r
    induction r with
    | zero => exact fun _ ↦ ⟨p, hp, fun _ _ ↦ rfl, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ r ih =>
      intro hr
      obtain ⟨q, hq, htail, hmins⟩ := ih (Nat.le_of_succ_le hr)
      let i : Fin (m + 1) := ⟨r, hr⟩
      obtain ⟨u, _, hqu, hmin⟩ := compact_coordinate_min hlsc hK q hq i
      refine ⟨Function.update q i u, hqu, ?_, ?_⟩
      · intro j hj
        have hji : j ≠ i := by intro h; subst h; dsimp [i] at hj; omega
        rw [Function.update_of_ne hji, htail j (by omega)]
      · intro j hj
        by_cases hji : j = i
        · subst hji
          have hpref : cyclicBlockPrefix p (Function.update q i u) i.val = q :=
            (cyclicBlockPrefix_update_of_le p q i u le_rfl).trans
              (cyclicBlockPrefix_eq_of_tail p q htail)
          simpa only [hpref, Function.update_self] using hmin
        · have hjr : j.val < r := by
            have hne : j.val ≠ r := fun h ↦ hji (Fin.ext h)
            omega
          rw [cyclicBlockPrefix_update_of_le p q i u (by dsimp [i]; omega),
            Function.update_of_ne hji]
          exact hmins j hjr
  obtain ⟨q, hq, _, hmin⟩ := hsweep (m + 1) le_rfl
  exact ⟨q, hq, fun i ↦ hmin i i.isLt⟩

/-- **Constructed infinite finite-block coordinate path.** One compact initial feasible
sublevel and joint lower semicontinuity construct every cyclic sweep and all its intermediate
states, without supplied block minima, choices, trajectory, or limit.
This differs from [paperlib2026s] by deriving existence on Hausdorff topological blocks
from one compact initial sublevel. The blocks may be heterogeneous and constrained. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed finite cyclic path and intermediate sublevel containment")]
theorem cyclicBlockCoordinate_trajectory_exists
    {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    (p₀ : ∀ i, E i) (hp₀ : p₀ ∈ pi univ X) (hlsc : LowerSemicontinuous Φ)
    (hK : IsCompact {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀}) :
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧ IsCyclicBlockCoordinateSequence X Φ x ∧
      ∀ n r, r ≤ m + 1 →
        cyclicBlockPrefix (x n) (x (n + 1)) r ∈ pi univ X ∧
          Φ (cyclicBlockPrefix (x n) (x (n + 1)) r) ≤ Φ p₀ := by
  classical
  let K := {p : ∀ i, E i // p ∈ pi univ X ∧ Φ p ≤ Φ p₀}
  choose next hnext hmin using fun p : K ↦ cyclicBlockCoordinate_sweep_exists hlsc hK p.val
    p.property
  let T : K → K := fun p ↦ ⟨next p, hnext p⟩
  let u : ℕ → K := fun n ↦ T^[n] ⟨p₀, hp₀, le_rfl⟩
  let x : ℕ → ∀ i, E i := fun n ↦ (u n).val
  have hsucc : ∀ n, u (n + 1) = T (u n) :=
    fun n ↦ Function.iterate_succ_apply' T n ⟨p₀, hp₀, le_rfl⟩
  have hseq : IsCyclicBlockCoordinateSequence X Φ x := by
    refine ⟨hp₀, fun n ↦ (u (n + 1)).property.1, fun n i ↦ ?_⟩
    change IsMinOn
      (fun y ↦ Φ (Function.update (cyclicBlockPrefix (u n).val (u (n + 1)).val i.val) i y))
      (X i) ((u (n + 1)).val i)
    rw [hsucc n]
    exact hmin (u n) i
  refine ⟨x, rfl, hseq, fun n r hr ↦ ?_⟩
  exact ⟨cyclicBlockPrefix_mem_pi (hseq.mem_pi n) (hseq.mem_pi (n + 1)) r,
    ((hseq.prefix_bounds n hr).2.trans (u n).property.2)⟩

end Construction

end OptimizationDynamics
