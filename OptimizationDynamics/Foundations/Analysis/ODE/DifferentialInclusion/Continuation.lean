/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/CaratheodoryMarchaud.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ae]).
Changes: standard absolute continuity, derived finite-prefix Lipschitz bounds,
and the actual raw-correspondence existence engine.
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Bounded

/-! # Forward continuation of constructed differential-inclusion solutions

Unit-interval solutions are joined at their actual endpoints. Finite-prefix
Lipschitz bounds give native absolute continuity, and a countable interval cover
transfers the original a.e. inclusion to the full forward half-line.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ODE

private theorem lipschitzOnWith_glue_Icc {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {K : NNReal} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : LipschitzOnWith K γ (Icc a b)) (hr : LipschitzOnWith K γ (Icc b c)) :
    LipschitzOnWith K γ (Icc a c) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  suffices hh : ∀ {p q : ℝ}, p ∈ Icc a c → q ∈ Icc a c → p ≤ q →
      dist (γ p) (γ q) ≤ (K : ℝ) * dist p q by
    rcases le_total u v with huv | hvu
    · exact hh hu hv huv
    · simpa only [dist_comm] using hh hv hu hvu
  intro p q hp hq hpq
  by_cases hqb : q ≤ b
  · exact hl.dist_le_mul p ⟨hp.1, hpq.trans hqb⟩ q ⟨hq.1, hqb⟩
  by_cases hbp : b ≤ p
  · exact hr.dist_le_mul p ⟨hbp, hp.2⟩ q ⟨hbp.trans hpq, hq.2⟩
  have hpb : p ≤ b := le_of_not_ge hbp
  have hbq : b ≤ q := le_of_not_ge hqb
  have hd : dist p b + dist b q = dist p q := by
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hpb), abs_of_nonpos (sub_nonpos.mpr hbq),
      abs_of_nonpos (sub_nonpos.mpr hpq)]
    ring
  calc dist (γ p) (γ q)
    _ ≤ dist (γ p) (γ b) + dist (γ b) (γ q) := dist_triangle _ _ _
    _ ≤ (K : ℝ) * dist p b + (K : ℝ) * dist b q :=
      add_le_add (hl.dist_le_mul p ⟨hp.1, hpb⟩ b ⟨hab, le_rfl⟩)
        (hr.dist_le_mul b ⟨le_rfl, hbc⟩ q ⟨hbq, hq.2⟩)
    _ = (K : ℝ) * dist p q := by rw [← mul_add, hd]

private theorem exists_joined_unit_curves {E : Type*} [NormedAddCommGroup E]
    (R : ℕ → (ℝ → E) → Prop) (s : ℝ) (x₀ : E)
    (hex : ∀ k : ℕ, ∀ y : E, ∃ σ : ℝ → E, σ (s + k) = y ∧
      (∃ K : NNReal, LipschitzWith K σ) ∧ R k σ) :
    ∃ γ : ℝ → E, γ s = x₀ ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ k : ℕ, ∃ σ : ℝ → E, R k σ ∧ EqOn γ σ (Icc (s + k) (s + (k + 1 : ℕ))) := by
  classical
  let step : ℕ → E × (ℝ → E) := Nat.rec (x₀, (hex 0 x₀).choose) fun k p ↦
    let y := p.2 (s + (k + 1 : ℕ))
    (y, (hex (k + 1) y).choose)
  let σ := fun k ↦ (step k).2
  have hσ (k : ℕ) : (∃ K : NNReal, LipschitzWith K (σ k)) ∧ R k (σ k) := by
    cases k with
    | zero => exact (hex 0 x₀).choose_spec.2
    | succ k => exact (hex (k + 1) _).choose_spec.2
  let K := fun k ↦ (hσ k).1.choose
  have hσLip (k : ℕ) : LipschitzWith (K k) (σ k) := (hσ k).1.choose_spec
  have hσ0 : σ 0 s = x₀ := by
    change (hex 0 x₀).choose s = x₀
    simpa only [Nat.cast_zero, add_zero] using (hex 0 x₀).choose_spec.1
  have hmatch (k : ℕ) : σ (k + 1) (s + (k + 1 : ℕ)) = σ k (s + (k + 1 : ℕ)) :=
    (hex (k + 1) ((step k).2 (s + (k + 1 : ℕ)))).choose_spec.1
  let γ := fun t : ℝ ↦ if t ≤ s then x₀ else σ ⌊t - s⌋₊ t
  have hγs : γ s = x₀ := ite_eq_left le_rfl
  have hγ_nat (k : ℕ) : γ (s + (k + 1 : ℕ)) = σ (k + 1) (s + (k + 1 : ℕ)) := by
    have hgt : s < s + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [γ]
    rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hγcell : ∀ k : ℕ, EqOn γ (σ k) (Icc (s + k) (s + (k + 1 : ℕ))) := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · cases k with
      | zero => simp [γ, hσ0]
      | succ k => exact hγ_nat k
    · have hgt : s < t := lt_of_le_of_lt (by linarith) hlt
      rcases eq_or_lt_of_le ht.2 with rfl | hlt'
      · rw [hγ_nat k, hmatch k]
      · have hfl : ⌊t - s⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt'; linarith⟩
        dsimp only [γ]
        rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hprefix : ∀ N : ℕ, ∃ C : NNReal, LipschitzOnWith C γ (Icc s (s + N)) := by
    intro N
    induction N with
    | zero =>
      refine ⟨0, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
      have hp' : p = s := by simpa using hp
      have hq' : q = s := by simpa using hq
      simp only [hp', hq', dist_self, mul_zero]
      exact le_rfl
    | succ N ih =>
      obtain ⟨C, hC⟩ := ih
      let D := C + K N
      have hl : LipschitzOnWith D γ (Icc s (s + N)) :=
        hC.weaken (le_add_of_nonneg_right (by positivity))
      have hr : LipschitzOnWith D γ (Icc (s + N) (s + (N + 1 : ℕ))) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro p hp q hq
        rw [hγcell N hp, hγcell N hq]
        exact ((hσLip N).weaken (le_add_of_nonneg_left (by positivity))).dist_le_mul p q
      refine ⟨D, lipschitzOnWith_glue_Icc ?_ ?_ hl hr⟩
      · linarith [Nat.cast_nonneg (α := ℝ) N]
      · push_cast
        linarith
  refine ⟨γ, hγs, ?_, fun k ↦ ⟨σ k, (hσ k).2, hγcell k⟩⟩
  intro T hT
  obtain ⟨N, hN⟩ := exists_nat_gt (T - s)
  obtain ⟨C, hC⟩ := hprefix N
  exact ⟨C, hC.mono (Icc_subset_Icc_right (by linarith))⟩

/-- Already proved unit-interval solvers join to a global forward inclusion trajectory.
This differs from [paperlib2026ae] by deriving finite-prefix Lipschitz bounds and using
native absolute continuity and explicit a.e. derivatives on the full forward half-line. -/
@[cite paperlib2026ae "exists_isNonautDiffInclusionSolFrom_of_unit_step" (relation := adapted)]
theorem global_differential_inclusion_existence_of_unit_existence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → Set E) (s : ℝ) (x₀ : E)
    (hex : ∀ k : ℕ, ∀ y : E, ∃ σ : ℝ → E, σ (s + k) = y ∧
      (∃ K : NNReal, LipschitzWith K σ) ∧
      ∀ᵐ t ∂volume.restrict (Icc (s + k) (s + (k + 1 : ℕ))),
        ∃ v, HasDerivAt σ v t ∧ v ∈ F t (σ t)) :
    ∃ γ : ℝ → E, γ s = x₀ ∧
      (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
  obtain ⟨γ, hγs, hLip, hpieces⟩ := exists_joined_unit_curves
    (fun k σ ↦ ∀ᵐ t ∂volume.restrict (Icc (s + k) (s + (k + 1 : ℕ))),
      ∃ v, HasDerivAt σ v t ∧ v ∈ F t (σ t)) s x₀ hex
  refine ⟨γ, hγs, ?_, hLip, ?_⟩
  · intro T hT
    obtain ⟨K, hK⟩ := hLip T hT
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hT] using hK
  · have hcell (k : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (s + k) (s + (k + 1 : ℕ))),
        ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
      obtain ⟨σ, hσ, heq⟩ := hpieces k
      have hne₁ : ∀ᵐ t : ℝ, t ≠ s + k := by simp [ae_iff, measure_singleton]
      have hne₂ : ∀ᵐ t : ℝ, t ≠ s + (k + 1 : ℕ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hσ, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hne₁, ae_restrict_of_ae hne₂] with t ⟨v, hv, hmem⟩ ht ht₁ ht₂
      refine ⟨v, hv.congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' ht₁) (ht.2.lt_of_ne ht₂)] with r hr
        exact heq (Ioo_subset_Icc_self hr)
      · simpa only [heq ht] using hmem
    have hcover : (⋃ k : ℕ, Icc (s + k) (s + (k + 1 : ℕ))) = Ici s := by
      ext t
      constructor
      · intro ht
        obtain ⟨k, hk⟩ := mem_iUnion.mp ht
        exact (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans hk.1
      · intro ht
        refine mem_iUnion.mpr ⟨⌊t - s⌋₊, ?_, ?_⟩
        · linarith [Nat.floor_le (sub_nonneg.mpr ht)]
        · push_cast
          linarith [Nat.lt_floor_add_one (t - s)]
    have hh := (ae_restrict_iUnion_iff (fun k : ℕ ↦ Icc (s + k) (s + (k + 1 : ℕ)))
      (fun t ↦ ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t))).mpr hcell
    simpa only [hcover] using hh

/-- **Constructed global forward existence for bounded differential inclusions.**
The original upper-hemicontinuous, nonempty closed convex and bounded-value data construct
a locally Lipschitz, locally absolutely continuous forward trajectory satisfying the
original inclusion a.e. This differs from [paperlib2026ae] by using native curve predicates
and the public proved finite-interval engine, with no input solution family or trapping set. -/
@[main_result, cite paperlib2026ae "CaratheodoryMarchaudExistence" (relation := adapted)]
theorem exists_global_bounded_differential_inclusion_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {M : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ M) (s : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ s = x₀ ∧
      (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
  apply global_differential_inclusion_existence_of_unit_existence (fun _ ↦ F) s x₀
  intro k y
  obtain ⟨σ, hσ, hLip, _, hmem⟩ := exists_bounded_differential_inclusion_solution
    hF hne hclosed hconv hbound (a := s + k) (b := s + (k + 1 : ℕ))
    (by push_cast; linarith) y
  exact ⟨σ, hσ, ⟨M, hLip⟩, hmem⟩

/-- A global bounded-inclusion trajectory selected from public proved raw-data existence.
This differs from [paperlib2026ae] by exposing an actual native curve only after the
global existence proof, without supplying a solution or a local solution family. -/
@[expose, cite paperlib2026ae "CaratheodoryMarchaudExistence" (relation := adapted)]
noncomputable def globalBoundedDifferentialInclusionSolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {M : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ M) (s : ℝ) (x₀ : E) : ℝ → E :=
  (exists_global_bounded_differential_inclusion_solution hF hne hclosed hconv hbound s x₀).choose

/-- The actual selected global trajectory has the initial value, native local absolute
continuity, finite-horizon Lipschitz bounds and the original a.e. forward inclusion. -/
theorem globalBoundedDifferentialInclusionSolution_spec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {M : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ M) (s : ℝ) (x₀ : E) :
    let γ := globalBoundedDifferentialInclusionSolution hF hne hclosed hconv hbound s x₀
    γ s = x₀ ∧ (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) :=
  (exists_global_bounded_differential_inclusion_solution
    hF hne hclosed hconv hbound s x₀).choose_spec

end ODE
