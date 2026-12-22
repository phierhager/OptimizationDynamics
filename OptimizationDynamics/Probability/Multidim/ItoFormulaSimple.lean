/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Probability.Independence.Integration
public import OptimizationDynamics.Probability.Multidim.ItoIntegral
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess
import OptimizationDynamics.Foundations.Probability.Ito.GaussianMoments
import OptimizationDynamics.Foundations.Probability.Ito.QuadraticVariationL2
import OptimizationDynamics.Probability.Multidim.StepGrid

/-! # Multidimensional `C^{1,2}` Itô Formula for Simple Coefficients

This module proves the multidimensional time-dependent `C^{1,2}` Itô formula for bounded simple
predictable integrands (`TBoundedSP T ℱ`) on `[0, T]`, providing the dense-core theorem used by
`OptimizationDynamics.Probability.Multidim.ItoFormula` to extend to general `PredictableL2`
coefficients.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section SmoothDataAndTaylor

/-- Smooth `C^{1,2}_b` data for the multidimensional time-dependent Itô formula. -/
structure MultiItoSmoothData (d : ℕ) where
  /-- Scalar test function `f(t, x)`. -/
  f : ℝ → MultiState d → ℝ
  /-- Continuous bounded time partial derivative `∂_t f`. -/
  ft : ℝ → MultiState d → ℝ
  /-- Continuous bounded spatial Fréchet derivative `D_x f`. -/
  fx : ℝ → MultiState d → (MultiState d →L[ℝ] ℝ)
  /-- Continuous bounded spatial second Fréchet derivative `D²_x f`. -/
  fxx : ℝ → MultiState d → (MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ))
  hasDerivAt_t : ∀ t x, HasDerivAt (fun s ↦ f s x) (ft t x) t
  hasFDerivAt_x : ∀ t x, HasFDerivAt (fun y ↦ f t y) (fx t x) x
  hasFDerivAt_xx : ∀ t x, HasFDerivAt (fun y ↦ fx t y) (fxx t x) x
  continuous_ft : Continuous (Function.uncurry ft)
  continuous_fx : Continuous (Function.uncurry fx)
  continuous_fxx : Continuous (Function.uncurry fxx)
  /-- Uniform bound on `∂_t f`, `D_x f`, and `D²_x f`. -/
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  ft_bound : ∀ t x, |ft t x| ≤ bound
  fx_bound : ∀ t x, ‖fx t x‖ ≤ bound
  fxx_bound : ∀ t x, ‖fxx t x‖ ≤ bound

lemma MultiItoSmoothData.continuous_f {d : ℕ} (F : MultiItoSmoothData d) :
    Continuous (Function.uncurry F.f) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ 2 * (F.bound + 1) * r < ε :=
    ⟨ε / (4 * (F.bound + 1)), by have := F.bound_nonneg; positivity, by
      have : 0 < F.bound + 1 := by linarith [F.bound_nonneg]
      field_simp; linarith⟩
  refine ⟨min r 1, lt_min hr0 (by norm_num), fun q hq ↦ ?_⟩
  rw [Prod.dist_eq] at hq
  have hq1 : |q.1 - p.1| < min r 1 := (max_lt_iff.mp hq).1
  have hq2 : ‖q.2 - p.2‖ < min r 1 := (max_lt_iff.mp hq).2
  have h_diff_t : |F.f q.1 q.2 - F.f p.1 q.2| ≤ F.bound * |q.1 - p.1| := by
    have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun s _ ↦ (F.hasDerivAt_t s q.2).differentiableAt)
      (fun s _ ↦ by
        rw [(F.hasDerivAt_t s q.2).deriv]
        simpa [Real.norm_eq_abs] using F.ft_bound s q.2)
      convex_univ (Set.mem_univ p.1) (Set.mem_univ q.1)
    simpa [Real.norm_eq_abs] using h_mvt
  have h_diff_x : |F.f p.1 q.2 - F.f p.1 p.2| ≤ F.bound * ‖q.2 - p.2‖ := by
    have h_mvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun x _ ↦ (F.hasFDerivAt_x p.1 x).differentiableAt)
      (fun x _ ↦ by
        rw [(F.hasFDerivAt_x p.1 x).fderiv]
        exact F.fx_bound p.1 x)
      convex_univ (Set.mem_univ p.2) (Set.mem_univ q.2)
    simpa [Real.norm_eq_abs] using h_mvt
  calc dist (F.f q.1 q.2) (F.f p.1 p.2)
      = |F.f q.1 q.2 - F.f p.1 p.2| := Real.dist_eq _ _
    _ ≤ |F.f q.1 q.2 - F.f p.1 q.2| + |F.f p.1 q.2 - F.f p.1 p.2| := abs_sub_le _ _ _
    _ ≤ F.bound * |q.1 - p.1| + F.bound * ‖q.2 - p.2‖ := add_le_add h_diff_t h_diff_x
    _ ≤ (F.bound + 1) * min r 1 + (F.bound + 1) * min r 1 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (by linarith) hq1.le (abs_nonneg _) (by linarith [F.bound_nonneg])
        · exact mul_le_mul (by linarith) hq2.le (norm_nonneg _) (by linarith [F.bound_nonneg])
    _ = 2 * (F.bound + 1) * min r 1 := by ring
    _ ≤ 2 * (F.bound + 1) * r := by
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by have := F.bound_nonneg; positivity)
    _ < ε := hr

/-- Standard `a`-th basis vector in `MultiState d = EuclideanSpace ℝ (Fin d)`. -/
def basisVec (d : ℕ) (a : Fin d) : MultiState d := PiLp.single 2 a (1 : ℝ)

lemma multiState_eq_sum_basis {d : ℕ} (v : MultiState d) :
    v = ∑ a : Fin d, (v a) • basisVec d a := by
  have hsum : ∀ (S : Finset (Fin d)) (g : Fin d → MultiState d) (b : Fin d),
      (∑ a ∈ S, g a) b = ∑ a ∈ S, g a b := by
    intro S g b
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  ext b
  change v b = (∑ a : Fin d, (v a) • basisVec d a) b
  rw [hsum]
  simp only [basisVec, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [hab.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma clm_eq_sum_basis {d : ℕ} (L : MultiState d →L[ℝ] ℝ) (v : MultiState d) :
    L v = ∑ a : Fin d, v a * L (basisVec d a) := by
  conv_lhs => rw [multiState_eq_sum_basis v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul]

lemma bilin_eq_sum_basis {d : ℕ} (B : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ))
    (u v : MultiState d) :
    B u v = ∑ a : Fin d, ∑ b : Fin d, u a * v b * B (basisVec d a) (basisVec d b) := by
  conv_lhs => rw [multiState_eq_sum_basis u]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, clm_eq_sum_basis _ v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Deterministic second-order space-time Taylor formula with integral remainders. -/
theorem taylor2_space_time {d : ℕ} (F : MultiItoSmoothData d) (u v : ℝ) (x y : MultiState d) :
    F.f v y - F.f u x =
      (∫ θ in (0 : ℝ)..1, F.ft (u + θ * (v - u)) y * (v - u)) +
      F.fx u x (y - x) +
      ∫ θ in (0 : ℝ)..1,
        (1 - θ) * F.fxx u (x + θ • (y - x)) (y - x) (y - x) := by
  have h_time : F.f v y - F.f u y =
      ∫ θ in (0 : ℝ)..1, F.ft (u + θ * (v - u)) y * (v - u) := by
    let φ : ℝ → ℝ := fun θ ↦ F.f (u + θ * (v - u)) y
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt φ (F.ft (u + θ * (v - u)) y * (v - u)) θ := by
      intro θ _
      have hg : HasDerivAt (fun s : ℝ ↦ u + s * (v - u)) (v - u) θ := by
        simpa using ((hasDerivAt_id θ).mul_const (v - u)).const_add u
      exact (F.hasDerivAt_t (u + θ * (v - u)) y).comp θ hg
    have hcont : Continuous (fun θ : ℝ ↦ F.ft (u + θ * (v - u)) y * (v - u)) :=
      (F.continuous_ft.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
        continuous_const)).mul continuous_const
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simpa [φ] using hftc.symm
  have h_space : F.f u y - F.f u x - F.fx u x (y - x) =
      ∫ θ in (0 : ℝ)..1, (1 - θ) * F.fxx u (x + θ • (y - x)) (y - x) (y - x) := by
    let h := y - x
    let γ : ℝ → MultiState d := fun θ ↦ x + θ • h
    have hγ : ∀ θ : ℝ, HasDerivAt γ h θ := fun θ ↦ by
      simpa [γ] using (hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).smul_const h)
    let ψ : ℝ → ℝ := fun θ ↦ F.f u (γ θ)
    let ψ' : ℝ → ℝ := fun θ ↦ F.fx u (γ θ) h
    have hψ : ∀ θ : ℝ, HasDerivAt ψ (ψ' θ) θ :=
      fun θ ↦ (F.hasFDerivAt_x u (γ θ)).comp_hasDerivAt θ (hγ θ)
    have hψ' : ∀ θ : ℝ, HasDerivAt ψ' (F.fxx u (γ θ) h h) θ := by
      intro θ
      have h1 : HasDerivAt (fun s ↦ F.fx u (γ s)) (F.fxx u (γ θ) h) θ :=
        (F.hasFDerivAt_xx u (γ θ)).comp_hasDerivAt θ (hγ θ)
      simpa using h1.clm_apply (hasDerivAt_const θ h)
    let G : ℝ → ℝ := fun θ ↦ ψ θ + (1 - θ) * ψ' θ
    have hG : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G ((1 - θ) * F.fxx u (γ θ) h h) θ := by
      intro θ _
      have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) θ := by
        simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
      have hprod := h1t.mul (hψ' θ)
      have hsum := (hψ θ).add hprod
      convert hsum using 1
      ring
    have hcont : Continuous (fun θ : ℝ ↦ (1 - θ) * F.fxx u (γ θ) h h) := by
      have hfxx_cont : Continuous (fun θ ↦ F.fxx u (γ θ)) :=
        F.continuous_fxx.comp (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const)))
      exact (continuous_const.sub continuous_id).mul
        ((hfxx_cont.clm_apply continuous_const).clm_apply continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 1)
    have hG1 : G 1 = F.f u y := by simp [G, ψ, γ, h]
    have hG0 : G 0 = F.f u x + F.fx u x (y - x) := by simp [G, ψ, ψ', γ, h]
    rw [hftc, hG1, hG0]
    ring
  linarith

end SmoothDataAndTaylor

section GridIntegrals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

lemma simple_eq_stepCoeff_on_Ioc (W : SimpleProcess ℝ ℱ) {t : ℝ≥0} {K : ℕ}
    {u : Fin (K + 1) → ℝ≥0} (hu : StrictMono u) (hut : u (Fin.last K) = t)
    (h_grid : ∀ p ∈ W.value.support, (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))
    (k : Fin K) {s : ℝ≥0} (hs : s ∈ Set.Ioc (u k.castSucc) (u k.succ)) (ω : Ω) :
    ⇑W s ω = stepCoeff W u t k ω := by
  have hs0 : s ≠ 0 := by
    have h0 : 0 ≤ u k.castSucc := bot_le
    exact ne_of_gt (lt_of_le_of_lt h0 hs.1)
  have hs_le_t : s ≤ t := hs.2.trans (hut ▸ hu.monotone (Fin.le_last k.succ))
  have hns : s ∉ ({⊥} : Set ℝ≥0) := by
    simp only [Set.mem_singleton_iff, bot_eq_zero']
    exact hs0
  rw [SimpleProcess.apply_eq, Set.indicator_of_notMem hns, zero_add]
  unfold stepCoeff
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := h_grid p hp
  have h_iff : s ∈ Set.Ioc p.1 p.2 ↔ min p.1 t ≤ u k.castSucc ∧ u k.succ ≤ min p.2 t := by
    constructor
    · intro hsp
      have hp1_le_t : p.1 ≤ t := hsp.1.le.trans hs_le_t
      have h_min1 : min p.1 t = p.1 := min_eq_left hp1_le_t
      have hlt1 : u k₁ < u k.succ := by rw [hk₁, h_min1]; exact hsp.1.trans_le hs.2
      have hk1_le : k₁ ≤ k.castSucc := by
        have hlt_nat : k₁.1 < k.1 + 1 := Fin.lt_def.mp (hu.lt_iff_lt.mp hlt1)
        exact Fin.le_def.mpr (Nat.lt_succ_iff.mp hlt_nat)
      have hle2 : u k.castSucc < u k₂ := by
        rw [hk₂]
        exact hs.1.trans_le (le_min hsp.2 hs_le_t)
      have hk2_le : k.succ ≤ k₂ := by
        have hlt_nat : k.1 < k₂.1 := Fin.lt_def.mp (hu.lt_iff_lt.mp hle2)
        exact Fin.le_def.mpr (Nat.succ_le_of_lt hlt_nat)
      exact ⟨hk₁ ▸ hu.monotone hk1_le, hk₂ ▸ hu.monotone hk2_le⟩
    · rintro ⟨h1, h2⟩
      have hu_lt_t : u k.castSucc < t :=
        lt_of_lt_of_le (hu k.castSucc_lt_succ) (hut ▸ hu.monotone (Fin.le_last k.succ))
      have hp1_eq : min p.1 t = p.1 := by
        by_contra hne
        have hmin : min p.1 t = t := min_eq_right (le_of_not_ge fun hle ↦ hne (min_eq_left hle))
        rw [hmin] at h1
        exact absurd (h1.trans_lt hu_lt_t) (lt_irrefl _)
      rw [hp1_eq] at h1
      exact ⟨h1.trans_lt hs.1, hs.2.trans (h2.trans (min_le_left _ _))⟩
  by_cases hsp : s ∈ Set.Ioc p.1 p.2
  · rw [Set.indicator_of_mem hsp, ite_eq_left (h_iff.mp hsp)]
  · rw [Set.indicator_of_notMem hsp, ite_eq_right (fun h ↦ hsp (h_iff.mpr h))]

lemma setIntegral_Ioc_eq_sum_grid {t : ℝ≥0} {K : ℕ} {u : Fin (K + 1) → ℝ≥0}
    (hu : StrictMono u) (hu0 : u 0 = 0) (hut : u (Fin.last K) = t)
    {φ : ℝ≥0 → ℝ} (hφ : IntegrableOn φ (Set.Ioc 0 t) timeMeasure) :
    ∫ s in Set.Ioc 0 t, φ s ∂timeMeasure =
      ∑ k : Fin K, ∫ s in Set.Ioc (u k.castSucc) (u k.succ), φ s ∂timeMeasure := by
  have hind : ∀ i : ℕ, (hi : i ≤ K) →
      ∫ s in Set.Ioc (u 0) (u ⟨i, Nat.lt_succ_of_le hi⟩), φ s ∂timeMeasure =
        ∑ k ∈ Finset.range i,
          if hk : k < K then
            ∫ s in Set.Ioc (u ⟨k, hk.trans (Nat.lt_succ_self K)⟩)
              (u ⟨k + 1, Nat.succ_lt_succ hk⟩), φ s ∂timeMeasure
          else 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp
    | succ i ih =>
      intro hi
      have hi_le : i ≤ K := Nat.le_of_succ_le hi
      have h0i : u 0 ≤ u ⟨i, Nat.lt_succ_of_le hi_le⟩ := hu.monotone (Fin.zero_le _)
      have hii : u ⟨i, Nat.lt_succ_of_le hi_le⟩ ≤ u ⟨i + 1, Nat.lt_succ_of_le hi⟩ :=
        hu.monotone (Fin.le_def.mpr (Nat.le_succ i))
      have h_sub1 : Set.Ioc (u 0) (u ⟨i, Nat.lt_succ_of_le hi_le⟩) ⊆ Set.Ioc 0 t := by
        rw [hu0]
        exact Set.Ioc_subset_Ioc_right (hut ▸ hu.monotone (Fin.le_last _))
      have h_sub2 : Set.Ioc (u ⟨i, Nat.lt_succ_of_le hi_le⟩)
          (u ⟨i + 1, Nat.lt_succ_of_le hi⟩) ⊆ Set.Ioc 0 t := by
        intro x hx
        exact ⟨lt_of_le_of_lt (hu0 ▸ hu.monotone (Fin.zero_le _)) hx.1,
          hx.2.trans (hut ▸ hu.monotone (Fin.le_last _))⟩
      have h_union : Set.Ioc (u 0) (u ⟨i + 1, Nat.lt_succ_of_le hi⟩) =
          Set.Ioc (u 0) (u ⟨i, Nat.lt_succ_of_le hi_le⟩) ∪
            Set.Ioc (u ⟨i, Nat.lt_succ_of_le hi_le⟩) (u ⟨i + 1, Nat.lt_succ_of_le hi⟩) :=
        (Set.Ioc_union_Ioc_eq_Ioc h0i hii).symm
      rw [h_union, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hφ.mono_set h_sub1) (hφ.mono_set h_sub2), ih hi_le, Finset.sum_range_succ,
        dite_eq_left (Nat.lt_of_succ_le hi)]
  have hK := hind K le_rfl
  rw [hu0, show (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K from rfl, hut] at hK
  rw [hK, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dite_eq_left k.isLt]
  rfl

end GridIntegrals

section PredictableCoeffs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Boundedness and strong predictability of `multiItoProcess`. -/
lemma multiItoProcess_isStronglyPredictable (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    IsStronglyPredictable ℱ (multiItoProcess hW T X₀ b H) := by
  have h0_adapt : StronglyAdapted ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω) :=
    fun t ↦ hX₀.mono (ℱ.mono bot_le)
  have h0_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω) :=
    h0_adapt.isStronglyPredictable_of_leftContinuous fun ω _ ↦ continuousWithinAt_const
  have hb_pred : IsStronglyPredictable ℱ (multiDriftProcess T ℱ b) := by
    rw [IsStronglyPredictable]
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hpi : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ fun a : Fin d ↦ scalarDriftMod T ℱ (b a) z.1 z.2) :=
      (measurable_pi_iff.mpr fun a ↦
        (scalarDriftMod_isStronglyPredictable T ℱ (b a)).measurable).stronglyMeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi
  have hH_pred : IsStronglyPredictable ℱ (multiItoIntegralAt hW T H) := by
    rw [IsStronglyPredictable]
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hpi : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ fun a : Fin d ↦
        ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (H a j) z.1 z.2) :=
      (measurable_pi_iff.mpr fun a ↦
        (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) (H a j)).measurable).stronglyMeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi
  rw [IsStronglyPredictable] at h0_pred hb_pred hH_pred ⊢
  exact (h0_pred.add hb_pred).add hH_pred

omit [IsProbabilityMeasure μ] in
lemma multiItoDiffTerm_memLp (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (F : MultiItoSmoothData d) {X : ℝ≥0 → Ω → MultiState d}
    (hX : IsStronglyPredictable ℱ X) (a : Fin d) (φ : PredictableL2 μ ℱ T) :
    MemLp (fun z : ℝ≥0 × Ω ↦ F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * (φ : ℝ≥0 × Ω → ℝ) z) 2
      (trimMeasureT (μ := μ) T ℱ) := by
  rw [IsStronglyPredictable] at hX
  have ht_adapt : StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
    fun _ ↦ stronglyMeasurable_const
  have hfst : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
    ht_adapt.isStronglyPredictable_of_leftContinuous fun _ _ ↦
      NNReal.continuous_coe.continuousWithinAt
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hpair : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ ((z.1 : ℝ), X z.1 z.2)) :=
    hfst.prodMk hX
  have hc_sm : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) :=
    (F.continuous_fx.clm_apply continuous_const).comp_stronglyMeasurable hpair
  have hc_bdd : ∀ z : ℝ≥0 × Ω, |F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| ≤ F.bound := fun z ↦ by
    have h1 : ‖basisVec d a‖ ≤ 1 := by
      rw [basisVec, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    calc |F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)|
        ≤ ‖F.fx (z.1 : ℝ) (X z.1 z.2)‖ * ‖basisVec d a‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (F.fx (z.1 : ℝ) (X z.1 z.2)) (basisVec d a)
      _ ≤ F.bound * 1 := mul_le_mul (F.fx_bound _ _) h1 (norm_nonneg _) F.bound_nonneg
      _ = F.bound := mul_one _
  exact ((Lp.memLp φ).const_mul F.bound).mono
    (hc_sm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ))
    (ae_of_all _ fun z ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg F.bound_nonneg]
      exact mul_le_mul_of_nonneg_right (hc_bdd z) (abs_nonneg _))

/-- The predictable `L²` diffusion integrand `∑_a ∂_a f(s, X_s) · H_{a, j}(s)` for coordinate
`j : Fin m`. -/
noncomputable def multiItoDiffCoeff (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d m : ℕ}
    (F : MultiItoSmoothData d) {X : ℝ≥0 → Ω → MultiState d}
    (hX : IsStronglyPredictable ℱ X) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    (j : Fin m) : PredictableL2 μ ℱ T :=
  ∑ a : Fin d, (multiItoDiffTerm_memLp (μ := μ) T ℱ F hX a (H a j)).toLp _

omit [IsProbabilityMeasure μ] in
lemma multiItoDiffCoeff_ae_eq (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d m : ℕ}
    (F : MultiItoSmoothData d) {X : ℝ≥0 → Ω → MultiState d}
    (hX : IsStronglyPredictable ℱ X) (H : Fin d → Fin m → PredictableL2 μ ℱ T) (j : Fin m) :
    (⇑(multiItoDiffCoeff (μ := μ) T ℱ F hX H j) : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ ∑ a : Fin d, F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) *
        (H a j : ℝ≥0 × Ω → ℝ) z := by
  classical
  have hsum : ∀ (S : Finset (Fin d)) (g : Fin d → PredictableL2 μ ℱ T),
      (⇑(∑ a ∈ S, g a) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun z ↦ ∑ a ∈ S, (g a : ℝ≥0 × Ω → ℝ) z := by
    intro S g
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ b ∈ s, g b), ih] with z hz1 hz2
      simp only [Pi.add_apply] at hz1
      rw [hz1, hz2, Finset.sum_insert ha]
  have hterm : ∀ a : Fin d,
      (⇑((multiItoDiffTerm_memLp (μ := μ) T ℱ F hX a (H a j)).toLp _) : ℝ≥0 × Ω → ℝ)
        =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun z ↦ F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * (H a j : ℝ≥0 × Ω → ℝ) z :=
    fun a ↦ MemLp.coeFn_toLp _
  unfold multiItoDiffCoeff
  filter_upwards [hsum Finset.univ _, ae_all_iff.mpr hterm] with z hz1 hz2
  rw [hz1]
  refine Finset.sum_congr rfl fun a _ ↦ hz2 a

end PredictableCoeffs

section SimpleProcessAndEq

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Explicit continuous multidimensional simple Itô process. -/
noncomputable def stepMultiProcess (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (X₀ : Ω → MultiState d) (U : Fin d → SimpleProcess ℝ ℱ)
    (V : Fin d → Fin m → SimpleProcess ℝ ℱ) (s : ℝ≥0) (ω : Ω) : MultiState d :=
  X₀ ω + (WithLp.toLp 2 fun a : Fin d ↦ scalarDriftSimple (U a) s ω) +
    (WithLp.toLp 2 fun a : Fin d ↦ ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j) s ω)

omit [IsProbabilityMeasure μ] in
lemma stepMultiProcess_zero (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (X₀ : Ω → MultiState d) (U : Fin d → SimpleProcess ℝ ℱ)
    (V : Fin d → Fin m → SimpleProcess ℝ ℱ) (ω : Ω) :
    stepMultiProcess hW X₀ U V 0 ω = X₀ ω := by
  ext a
  simp [stepMultiProcess, scalarDriftSimple_zero, itoSimpleProcess_apply, Finsupp.sum]

omit [IsProbabilityMeasure μ] in
lemma stepMultiProcess_continuous (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (X₀ : Ω → MultiState d) (U : Fin d → SimpleProcess ℝ ℱ)
    (V : Fin d → Fin m → SimpleProcess ℝ ℱ) (ω : Ω) :
    Continuous (fun s : ℝ≥0 ↦ stepMultiProcess hW X₀ U V s ω) := by
  have h1 : Continuous (fun s : ℝ≥0 ↦ fun a : Fin d ↦ scalarDriftSimple (U a) s ω) :=
    continuous_pi fun a ↦ scalarDriftSimple_continuous (U a) ω
  have h_ito_cont : ∀ a j,
      Continuous (fun s : ℝ≥0 ↦ itoSimpleProcess (hW.measurable j) (V a j) s ω) := by
    intro a j
    simp_rw [itoSimpleProcess_apply, Finsupp.sum]
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.mul
        (((hW.continuous_eval j ω).comp (continuous_const.min continuous_id)).sub
          ((hW.continuous_eval j ω).comp (continuous_const.min continuous_id)))
  have h2 : Continuous (fun s : ℝ≥0 ↦ fun a : Fin d ↦
      ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j) s ω) :=
    continuous_pi fun a ↦ continuous_finsetSum _ fun j _ ↦ h_ito_cont a j
  exact (continuous_const.add ((PiLp.continuous_toLp 2 _).comp h1)).add
    ((PiLp.continuous_toLp 2 _).comp h2)

omit [IsProbabilityMeasure μ] in
lemma stepMultiProcess_stronglyAdapted (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → SimpleProcess ℝ ℱ) (V : Fin d → Fin m → SimpleProcess ℝ ℱ) :
    StronglyAdapted ℱ (stepMultiProcess hW X₀ U V) := by
  intro t
  let _ : MeasurableSpace Ω := (ℱ t : MeasurableSpace Ω)
  have h0 : StronglyMeasurable[ℱ t] X₀ := hX₀.mono (ℱ.mono bot_le)
  have h1 : StronglyMeasurable[ℱ t]
      (WithLp.toLp 2 fun a : Fin d ↦ scalarDriftSimple (U a) t ·) := by
    have hpi : StronglyMeasurable[ℱ t] (fun ω (a : Fin d) ↦ scalarDriftSimple (U a) t ω) :=
      (measurable_pi_iff.mpr fun a ↦
        (scalarDriftSimple_stronglyAdapted (U a) t).measurable).stronglyMeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi
  have h_ito_sm : ∀ a j, StronglyMeasurable[ℱ t]
      (fun ω ↦ itoSimpleProcess (hW.measurable j) (V a j) t ω) := by
    intro a j
    simp_rw [itoSimpleProcess_apply, Finsupp.sum]
    refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
    by_cases hp1 : p.1 ≤ t
    · have hval : StronglyMeasurable[ℱ t] ((V a j).value p) :=
        ((V a j).measurable_value' p hp).mono (ℱ.mono hp1) le_rfl |>.stronglyMeasurable
      have hB2 : StronglyMeasurable[ℱ t] (W j (min p.2 t)) :=
        ((hW.brownian j).stronglyAdapted (min p.2 t)).mono (ℱ.mono (min_le_right _ _))
      have hB1 : StronglyMeasurable[ℱ t] (W j (min p.1 t)) :=
        ((hW.brownian j).stronglyAdapted (min p.1 t)).mono (ℱ.mono (min_le_right _ _))
      exact hval.mul (hB2.sub hB1)
    · have hle : t ≤ p.2 := (le_of_not_ge hp1).trans ((V a j).le_of_mem_support_value p hp)
      have hzero : (fun ω ↦ (V a j).value p ω *
          (W j (min p.2 t) ω - W j (min p.1 t) ω)) = 0 := by
        ext ω
        simp [min_eq_right hle, min_eq_right (le_of_not_ge hp1)]
      rw [hzero]
      exact stronglyMeasurable_zero
  have h2 : StronglyMeasurable[ℱ t]
      (WithLp.toLp 2 fun a : Fin d ↦
        ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j) t ·) := by
    have hpi : StronglyMeasurable[ℱ t] (fun ω (a : Fin d) ↦
        ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j) t ω) :=
      (measurable_pi_iff.mpr fun a ↦
        (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ h_ito_sm a j).measurable).stronglyMeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi
  exact (h0.add h1).add h2

omit [IsProbabilityMeasure μ] in
lemma stepMultiProcess_isStronglyPredictable (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → SimpleProcess ℝ ℱ) (V : Fin d → Fin m → SimpleProcess ℝ ℱ) :
    IsStronglyPredictable ℱ (stepMultiProcess hW X₀ U V) :=
  (stepMultiProcess_stronglyAdapted hW hX₀ U V).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (stepMultiProcess_continuous hW X₀ U V ω).continuousWithinAt

lemma stepMultiProcess_ae_eq_multiItoProcess (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (T : ℝ≥0) (X₀ : Ω → MultiState d) (U : Fin d → TBoundedSP T ℱ)
    (V : Fin d → Fin m → TBoundedSP T ℱ) :
    ∀ᵐ ω ∂μ, ∀ s ≤ T,
      stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) s ω =
        multiItoProcess hW T X₀ (fun a ↦ simpleAssemblyT T ℱ (U a))
          (fun a j ↦ simpleAssemblyT T ℱ (V a j)) s ω := by
  have hcoord : ∀ a : Fin d, ∀ᵐ ω ∂μ, ∀ s ≤ T,
      stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) s ω a =
        multiItoProcess hW T X₀ (fun a ↦ simpleAssemblyT T ℱ (U a))
          (fun a j ↦ simpleAssemblyT T ℱ (V a j)) s ω a := by
    intro a
    refine MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
      (ae_of_all _ fun ω ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp
        (stepMultiProcess_continuous hW X₀ _ _ ω)).continuousOn)
      ((multiItoProcess_continuousOn hW T X₀ _ _).mono fun ω hω ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_continuousOn hω)
      fun s hsT ↦ ?_
    have h_drift : (fun ω ↦ scalarDriftSimple (U a).val s ω) =ᵐ[μ]
        fun ω ↦ scalarDriftMod T ℱ (simpleAssemblyT (μ := μ) T ℱ (U a)) s ω := by
      have h_ae : (⇑(simpleAssemblyT (μ := μ) T ℱ (U a)) : ℝ≥0 × Ω → ℝ)
          =ᵐ[(timeMeasureT T).prod μ] Function.uncurry ⇑(U a).val :=
        ae_eq_of_ae_eq_trim (coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := μ) T ℱ) (U a))
      have h_swap : (fun p : Ω × ℝ≥0 ↦ ⇑(simpleAssemblyT (μ := μ) T ℱ (U a)) p.swap)
          =ᵐ[μ.prod (timeMeasureT T)] fun p : Ω × ℝ≥0 ↦ ⇑(U a).val p.2 p.1 :=
        (Measure.measurePreserving_swap (μ := μ)
          (ν := timeMeasureT T)).quasiMeasurePreserving.ae_eq_comp h_ae
      have h_slice : ∀ᵐ ω ∂μ, ∀ᵐ r ∂(timeMeasureT T),
          ⇑(simpleAssemblyT (μ := μ) T ℱ (U a)) (r, ω) = ⇑(U a).val r ω :=
        Measure.ae_ae_of_ae_prod h_swap
      filter_upwards
        [scalarDriftMod_eq_setIntegral_all (μ := μ) T ℱ (simpleAssemblyT (μ := μ) T ℱ (U a)),
        h_slice] with ω hω1 hω2
      rw [hω1 s hsT, scalarDriftSimple_eq_setIntegral]
      have h_sub : ∀ᵐ r ∂(timeMeasure.restrict (Set.Ioc 0 s)),
          ⇑(U a).val r ω = ⇑(simpleAssemblyT (μ := μ) T ℱ (U a)) (r, ω) :=
        ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl)
          (Eventually.mono hω2 fun r hr ↦ hr.symm)
      exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp h_sub)
    have h_diff : ∀ j : Fin m,
        (fun ω ↦ itoSimpleProcess (hW.measurable j) (V a j).val s ω) =ᵐ[μ]
          fun ω ↦ itoContinuousMod T (hW.measurable j)
            (simpleAssemblyT (μ := μ) T ℱ (V a j)) s ω := by
      intro j
      have h1 := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (simpleAssemblyT (μ := μ) T ℱ (V a j)) hsT
      have h2 : (itoProcessCLM (hW.brownian j) T s (hW.measurable j)
          (simpleAssemblyT (μ := μ) T ℱ (V a j)) : Ω → ℝ) =ᵐ[μ]
          itoSimpleProcess (hW.measurable j) (V a j).val s := by
        rw [itoProcessCLM_simpleAssemblyT (hW.brownian j) T s (hW.measurable j) (V a j)]
        exact (memLp_itoSimpleProcess (hW.brownian j) (hW.measurable j) (V a j).val s).coeFn_toLp
      exact (h1.trans h2).symm
    filter_upwards [h_drift, ae_all_iff.mpr h_diff] with ω hd hf
    simp only [stepMultiProcess, multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
      PiLp.add_apply, hd]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hf j
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω s hsT
  ext a
  exact hω a s hsT

end SimpleProcessAndEq

section MartingaleAndRemainderBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma integral_sq_sum_eq_sum_of_ortho {K : ℕ} {Z : Fin K → Ω → ℝ}
    (hZ : ∀ k, MemLp (Z k) 2 μ) (hortho : ∀ k l : Fin K, k < l → ∫ ω, Z k ω * Z l ω ∂μ = 0) :
    ∫ ω, (∑ k : Fin K, Z k ω) ^ 2 ∂μ = ∑ k : Fin K, ∫ ω, (Z k ω) ^ 2 ∂μ := by
  have hint_prod : ∀ k l : Fin K, Integrable (fun ω ↦ Z k ω * Z l ω) μ :=
    fun k l ↦ (hZ k).integrable_mul (hZ l)
  have hexp : ∀ ω, (∑ k : Fin K, Z k ω) ^ 2 =
      ∑ k : Fin K, ∑ l : Fin K, Z k ω * Z l ω := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_prod k l]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint_prod k l, Finset.sum_eq_single k]
  · simp_rw [sq]
  · intro l _ hlk
    rcases lt_or_gt_of_ne hlk.symm with hkl | hlk_lt
    · exact hortho k l hkl
    · simp_rw [mul_comm (Z k _) (Z l _)]
      exact hortho l k hlk_lt
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma integral_diag_qv_sum_le (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (j : Fin m) {K : ℕ} {u : Fin (K + 1) → ℝ≥0} (hu : StrictMono u)
    {c : Fin K → Ω → ℝ} (hc_m : ∀ k, StronglyMeasurable[ℱ (u k.castSucc)] (c k))
    {C : ℝ} (hC : 0 ≤ C) (hc_b : ∀ k ω, |c k ω| ≤ C) :
    ∫ ω, (∑ k : Fin K,
        c k ω * ((W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2 -
          ((u k.succ : ℝ) - u k.castSucc))) ^ 2 ∂μ ≤
      2 * C ^ 2 * ∑ k : Fin K, ((u k.succ : ℝ) - u k.castSucc) ^ 2 := by
  let Δsq : Fin K → Ω → ℝ := fun k ω ↦
    (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2 - ((u k.succ : ℝ) - u k.castSucc)
  let Z : Fin K → Ω → ℝ := fun k ω ↦ c k ω * Δsq k ω
  have hΔ_mem : ∀ k, MemLp (Δsq k) 2 μ := fun k ↦
    MathFin.QuadraticVariationL2.memLp_increment_sq_centered_two (hW.brownian j).toIsPreBrownianReal
      (u k.castSucc) (u k.succ) ((u k.succ : ℝ) - u k.castSucc)
  have hZ_mem : ∀ k, MemLp (Z k) 2 μ := fun k ↦
    ((hΔ_mem k).const_mul C).mono
      (((hc_m k).mono (ℱ.le _)).aestronglyMeasurable.mul (hΔ_mem k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        dsimp [Z]
        simp only [abs_mul, abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hc_b k ω) (abs_nonneg _))
  have hortho : ∀ k l : Fin K, k < l → ∫ ω, Z k ω * Z l ω ∂μ = 0 := by
    intro k l hkl
    have h_eq : (fun ω ↦ Z k ω * Z l ω) = fun ω ↦ (Z k ω * c l ω) * Δsq l ω := by
      ext ω; simp [Z]; ring
    rw [h_eq]
    have hkl_le : u k.succ ≤ u l.castSucc := hu.monotone (Fin.le_def.mpr hkl)
    have hk0_le : u k.castSucc ≤ u l.castSucc :=
      (hu k.castSucc_lt_succ).le.trans hkl_le
    have h_adapt : Measurable[ℱ (u l.castSucc)] (fun ω ↦ Z k ω * c l ω) := by
      have hZk : Measurable[ℱ (u l.castSucc)] (Z k) := by
        have hc_l := (hc_m k).measurable.mono (ℱ.mono hk0_le) le_rfl
        have hW1 := (hW.brownian j).stronglyAdapted (u k.succ) |>.measurable.mono
          (ℱ.mono hkl_le) le_rfl
        have hW0 := (hW.brownian j).stronglyAdapted (u k.castSucc) |>.measurable.mono
          (ℱ.mono hk0_le) le_rfl
        exact hc_l.mul (((hW1.sub hW0).pow_const 2).sub_const _)
      exact hZk.mul (hc_m l).measurable
    have hindep : IndepFun (fun ω ↦ Z k ω * c l ω) (Δsq l) μ := by
      have h := (MathFin.ItoIsometryAdapted.adapted_indepFun_increment (hW.brownian j)
        (hu l.castSucc_lt_succ).le h_adapt).comp measurable_id
        (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2 - ((u l.succ : ℝ) - u l.castSucc)))
      simpa [Function.comp_def, Δsq] using h
    have h_int_left : Integrable (fun ω ↦ Z k ω * c l ω) μ :=
      ((hZ_mem k).const_mul C).integrable one_le_two |>.mono
        (((hZ_mem k).aestronglyMeasurable.mul ((hc_m l).mono (ℱ.le _)).aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (hc_b l ω) (abs_nonneg _))
    rw [hindep.integral_fun_mul_eq_mul_integral h_int_left.aestronglyMeasurable
      (hΔ_mem l).aestronglyMeasurable]
    have h0 := MathFin.QuadraticVariationL2.integral_increment_centered_mean
      (hW.brownian j).toIsPreBrownianReal (hu l.castSucc_lt_succ).le
    change (∫ ω, Z k ω * c l ω ∂μ) *
        ∫ ω, ((W j (u l.succ) ω - W j (u l.castSucc) ω) ^ 2 -
          ((u l.succ : ℝ) - u l.castSucc)) ∂μ = 0
    rw [h0, mul_zero]
  rw [integral_sq_sum_eq_sum_of_ortho hZ_mem hortho, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle : ∀ ω, (Z k ω) ^ 2 ≤ C ^ 2 * (Δsq k ω) ^ 2 := fun ω ↦ by
    dsimp [Z]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hc_b k ω))
      (sq_nonneg _)
  have hint1 : Integrable (fun ω ↦ (Z k ω) ^ 2) μ := (hZ_mem k).integrable_sq
  have hint2 : Integrable (fun ω ↦ C ^ 2 * (Δsq k ω) ^ 2) μ :=
    (hΔ_mem k).integrable_sq.const_mul _
  refine (integral_mono hint1 hint2 hle).trans ?_
  rw [integral_const_mul]
  have hlaw := MathFin.hasLaw_increment (hW.brownian j).toIsPreBrownianReal
    (hu k.castSucc_lt_succ).le
  have hcomp := hlaw.integral_comp
    (f := fun y : ℝ ↦ (y ^ 2 - ((u k.succ - u k.castSucc : ℝ≥0) : ℝ)) ^ 2) (by fun_prop)
  simp only [Function.comp_def] at hcomp
  rw [MathFin.integral_sq_sub_var_sq_gaussianReal,
    NNReal.coe_sub (hu k.castSucc_lt_succ).le] at hcomp
  have h_eq : ∫ ω, (Δsq k ω) ^ 2 ∂μ = 2 * ((u k.succ : ℝ) - u k.castSucc) ^ 2 := by
    simpa [Δsq] using hcomp
  rw [h_eq]
  ring_nf
  exact le_rfl

lemma integral_cross_qv_sum_le (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {i j : Fin m} (hij : i ≠ j) {K : ℕ} {u : Fin (K + 1) → ℝ≥0} (hu : StrictMono u)
    {c : Fin K → Ω → ℝ} (hc_m : ∀ k, StronglyMeasurable[ℱ (u k.castSucc)] (c k))
    {C : ℝ} (hC : 0 ≤ C) (hc_b : ∀ k ω, |c k ω| ≤ C) :
    ∫ ω, (∑ k : Fin K,
        c k ω * ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
          (W j (u k.succ) ω - W j (u k.castSucc) ω))) ^ 2 ∂μ ≤
      3 * C ^ 2 * ∑ k : Fin K, ((u k.succ : ℝ) - u k.castSucc) ^ 2 := by
  let ψ : Fin K → Ω → ℝ := fun k ω ↦
    (W i (u k.succ) ω - W i (u k.castSucc) ω) * (W j (u k.succ) ω - W j (u k.castSucc) ω)
  let Z : Fin K → Ω → ℝ := fun k ω ↦ c k ω * ψ k ω
  have h42 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨h42⟩
  have hψ_mem : ∀ k, MemLp (ψ k) 2 μ := fun k ↦
    (hW.increment_memLp_four i (hu k.castSucc_lt_succ).le).mul
      (hW.increment_memLp_four j (hu k.castSucc_lt_succ).le)
  have hZ_mem : ∀ k, MemLp (Z k) 2 μ := fun k ↦
    ((hψ_mem k).const_mul C).mono
      (((hc_m k).mono (ℱ.le _)).aestronglyMeasurable.mul (hψ_mem k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        dsimp [Z]
        simp only [abs_mul, abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hc_b k ω) (abs_nonneg _))
  have hortho : ∀ k l : Fin K, k < l → ∫ ω, Z k ω * Z l ω ∂μ = 0 := by
    intro k l hkl
    have h_eq : (fun ω ↦ Z k ω * Z l ω) = fun ω ↦ (Z k ω * c l ω) * ψ l ω := by
      ext ω; simp [Z]; ring
    rw [h_eq]
    have hkl_le : u k.succ ≤ u l.castSucc := hu.monotone (Fin.le_def.mpr hkl)
    have hk0_le : u k.castSucc ≤ u l.castSucc := (hu k.castSucc_lt_succ).le.trans hkl_le
    have hsm : StronglyMeasurable[ℱ (u l.castSucc)] (fun ω ↦ Z k ω * c l ω) := by
      have hc_l := (hc_m k).mono (ℱ.mono hk0_le)
      have hWi1 := ((hW.brownian i).stronglyAdapted (u k.succ)).mono (ℱ.mono hkl_le)
      have hWi0 := ((hW.brownian i).stronglyAdapted (u k.castSucc)).mono (ℱ.mono hk0_le)
      have hWj1 := ((hW.brownian j).stronglyAdapted (u k.succ)).mono (ℱ.mono hkl_le)
      have hWj0 := ((hW.brownian j).stronglyAdapted (u k.castSucc)).mono (ℱ.mono hk0_le)
      exact (hc_l.mul ((hWi1.sub hWi0).mul (hWj1.sub hWj0))).mul (hc_m l)
    have hmem : MemLp (fun ω ↦ Z k ω * c l ω) 2 μ :=
      ((hZ_mem k).const_mul C).mono
        (hsm.mono (ℱ.le _) |>.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (hc_b l ω) (abs_nonneg _))
    exact hW.cross_orthog_mul hij (hu l.castSucc_lt_succ).le hsm hmem
  rw [integral_sq_sum_eq_sum_of_ortho hZ_mem hortho, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle : ∀ ω, (Z k ω) ^ 2 ≤
      C ^ 2 / 2 * ((W i (u k.succ) ω - W i (u k.castSucc) ω) ^ 4 +
        (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4) := fun ω ↦ by
    have hc2 : (c k ω) ^ 2 ≤ C ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hc_b k ω)
    have hψ2 : (ψ k ω) ^ 2 ≤
        ((W i (u k.succ) ω - W i (u k.castSucc) ω) ^ 4 +
          (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4) / 2 := by
      dsimp [ψ]
      nlinarith [sq_nonneg ((W i (u k.succ) ω - W i (u k.castSucc) ω) ^ 2 -
        (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2)]
    calc (Z k ω) ^ 2 = (c k ω) ^ 2 * (ψ k ω) ^ 2 := by dsimp [Z]; ring
      _ ≤ C ^ 2 * (((W i (u k.succ) ω - W i (u k.castSucc) ω) ^ 4 +
            (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4) / 2) :=
          mul_le_mul hc2 hψ2 (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h4i := (hW.increment_memLp_four i (hu k.castSucc_lt_succ).le)
  have h4j := (hW.increment_memLp_four j (hu k.castSucc_lt_succ).le)
  have hint4i : Integrable (fun ω ↦ (W i (u k.succ) ω - W i (u k.castSucc) ω) ^ 4) μ := by
    have h4eq : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    refine (h4i.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only [h4eq, Real.rpow_natCast, Real.norm_eq_abs]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hint4j : Integrable (fun ω ↦ (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4) μ := by
    have h4eq : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    refine (h4j.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only [h4eq, Real.rpow_natCast, Real.norm_eq_abs]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  refine (integral_mono (hZ_mem k).integrable_sq ((hint4i.add hint4j).const_mul _) hle).trans ?_
  rw [integral_const_mul]
  change C ^ 2 / 2 * ∫ ω, ((W i (u k.succ) ω - W i (u k.castSucc) ω) ^ 4 +
      (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4) ∂μ ≤ _
  rw [integral_add hint4i hint4j]
  have hpow4 : ∀ idx : Fin m,
      ∫ ω, (W idx (u k.succ) ω - W idx (u k.castSucc) ω) ^ 4 ∂μ =
        3 * ((u k.succ : ℝ) - u k.castSucc) ^ 2 := fun idx ↦ by
    have hlaw := MathFin.hasLaw_increment (hW.brownian idx).toIsPreBrownianReal
      (hu k.castSucc_lt_succ).le
    have hcomp := hlaw.integral_comp (f := fun y : ℝ ↦ y ^ 4) (by fun_prop)
    simp only [Function.comp_def] at hcomp
    rw [MathFin.integral_pow4_gaussianReal, NNReal.coe_sub (hu k.castSucc_lt_succ).le] at hcomp
    exact hcomp
  rw [hpow4 i, hpow4 j]
  ring_nf
  exact le_rfl

lemma simple_uniform_bound (V : SimpleProcess ℝ ℱ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (ts : Fin (N + 1) → ℝ≥0) (t : ℝ≥0) (k : Fin N) (ω : Ω),
      |stepCoeff V ts t k ω| ≤ C := by
  refine ⟨(V.value.support.card : ℝ) * max 0 V.bounded_value.choose, by positivity,
    fun ts t k ω ↦ ?_⟩
  unfold stepCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ V.value.support,
        |if min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t then V.value p ω else 0|
      ≤ ∑ _p ∈ V.value.support, max 0 V.bounded_value.choose := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        by_cases hcond : min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t
        · rw [ite_eq_left hcond]
          exact (V.bounded_value.choose_spec p hp ω).trans (le_max_right _ _)
        · rw [ite_eq_right hcond, abs_zero]
          exact le_max_left _ _
    _ = (V.value.support.card : ℝ) * max 0 V.bounded_value.choose := by
        rw [Finset.sum_const, nsmul_eq_mul]

end MartingaleAndRemainderBounds

section SimpleItoConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

lemma sq_sum_fin_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have h2 : 2 * f a * ∑ i ∈ t, f i ≤
        (t.card : ℝ) * (f a) ^ 2 + ∑ i ∈ t, (f i) ^ 2 := by
      have hsum : 2 * f a * ∑ i ∈ t, f i = ∑ i ∈ t, 2 * f a * f i := by
        rw [Finset.mul_sum]
      rw [hsum, show (t.card : ℝ) * (f a) ^ 2 = ∑ _i ∈ t, (f a) ^ 2 by
          rw [Finset.sum_const, nsmul_eq_mul], ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (f a - f i)]
    nlinarith

omit [IsProbabilityMeasure μ] in
lemma stepMultiProcess_grid_increment (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (X₀ : Ω → MultiState d) (U : Fin d → SimpleProcess ℝ ℱ)
    (V : Fin d → Fin m → SimpleProcess ℝ ℱ) {t : ℝ≥0} {K : ℕ}
    {u : Fin (K + 1) → ℝ≥0} (hu : StrictMono u) (hut : u (Fin.last K) = t)
    (hU : ∀ a, ∀ p ∈ (U a).value.support, (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))
    (hV : ∀ a j, ∀ p ∈ (V a j).value.support, (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))
    (k : Fin K) (ω : Ω) (a : Fin d) :
    stepMultiProcess hW X₀ U V (u k.succ) ω a - stepMultiProcess hW X₀ U V (u k.castSucc) ω a =
      stepCoeff (U a) u t k ω * ((u k.succ : ℝ) - u k.castSucc) +
        ∑ j : Fin m, stepCoeff (V a j) u t k ω *
          (W j (u k.succ) ω - W j (u k.castSucc) ω) := by
  have hdrift : scalarDriftSimple (U a) (u k.succ) ω -
      scalarDriftSimple (U a) (u k.castSucc) ω =
      stepCoeff (U a) u t k ω * ((u k.succ : ℝ) - u k.castSucc) := by
    rw [scalarDriftSimple_at_grid (U a) hu hut (hU a) k.succ ω,
      scalarDriftSimple_at_grid (U a) hu hut (hU a) k.castSucc ω, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single k]
    · simp [Fin.val_succ]
    · intro r _ hrk
      by_cases hr1 : r.1 < k.1 + 1
      · have hr0 : r.1 < k.1 :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr1) (fun h ↦ hrk (Fin.ext h))
        simp [Fin.val_succ, hr1, hr0]
      · have hr0 : ¬ (r.1 < k.1) := fun h ↦ hr1 (Nat.lt_succ_of_lt h)
        simp [Fin.val_succ, hr1, hr0]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hito : ∀ j : Fin m,
      itoSimpleProcess (hW.measurable j) (V a j) (u k.succ) ω -
        itoSimpleProcess (hW.measurable j) (V a j) (u k.castSucc) ω =
        stepCoeff (V a j) u t k ω * (W j (u k.succ) ω - W j (u k.castSucc) ω) := by
    intro j
    rw [itoSimpleProcess_at_grid (hW.measurable j) (V a j) hu hut (hV a j) k.succ ω,
      itoSimpleProcess_at_grid (hW.measurable j) (V a j) hu hut (hV a j) k.castSucc ω,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [Fin.val_succ]
    · intro r _ hrk
      by_cases hr1 : r.1 < k.1 + 1
      · have hr0 : r.1 < k.1 :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr1) (fun h ↦ hrk (Fin.ext h))
        simp [Fin.val_succ, hr1, hr0]
      · have hr0 : ¬ (r.1 < k.1) := fun h ↦ hr1 (Nat.lt_succ_of_lt h)
        simp [Fin.val_succ, hr1, hr0]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp only [stepMultiProcess, PiLp.add_apply]
  have h_rearr : (X₀ ω a + scalarDriftSimple (U a) (u k.succ) ω +
        ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j) (u k.succ) ω) -
      (X₀ ω a + scalarDriftSimple (U a) (u k.castSucc) ω +
        ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j) (u k.castSucc) ω) =
      (scalarDriftSimple (U a) (u k.succ) ω - scalarDriftSimple (U a) (u k.castSucc) ω) +
        ∑ j : Fin m, (itoSimpleProcess (hW.measurable j) (V a j) (u k.succ) ω -
          itoSimpleProcess (hW.measurable j) (V a j) (u k.castSucc) ω) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [h_rearr, hdrift]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hito j

lemma stepMultiProcess_dx_fourth_moment (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → SimpleProcess ℝ ℱ) (V : Fin d → Fin m → SimpleProcess ℝ ℱ)
    {CU CV : ℝ} (hCU0 : 0 ≤ CU) (hCV0 : 0 ≤ CV)
    (hCU : ∀ a {N : ℕ} (ts : Fin (N + 1) → ℝ≥0) (t : ℝ≥0) (k : Fin N) (ω : Ω),
      |stepCoeff (U a) ts t k ω| ≤ CU)
    (hCV : ∀ a j {N : ℕ} (ts : Fin (N + 1) → ℝ≥0) (t : ℝ≥0) (k : Fin N) (ω : Ω),
      |stepCoeff (V a j) ts t k ω| ≤ CV)
    {t : ℝ≥0} {K : ℕ} {u : Fin (K + 1) → ℝ≥0} (hu : StrictMono u) (hut : u (Fin.last K) = t)
    (hU : ∀ a, ∀ p ∈ (U a).value.support, (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))
    (hV : ∀ a j, ∀ p ∈ (V a j).value.support, (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))
    (k : Fin K) :
    MemLp (fun ω ↦ ‖stepMultiProcess hW X₀ U V (u k.succ) ω -
        stepMultiProcess hW X₀ U V (u k.castSucc) ω‖ ^ 2) 2 μ ∧
      ∫ ω, ‖stepMultiProcess hW X₀ U V (u k.succ) ω -
          stepMultiProcess hW X₀ U V (u k.castSucc) ω‖ ^ 4 ∂μ ≤
        8 * (d : ℝ) ^ 2 * (CU ^ 4 * (t : ℝ) ^ 2 + 3 * (m : ℝ) ^ 4 * CV ^ 4) *
          ((u k.succ : ℝ) - u k.castSucc) ^ 2 := by
  let X := stepMultiProcess hW X₀ U V
  let du : ℝ := (u k.succ : ℝ) - u k.castSucc
  have hdu0 : 0 ≤ du := sub_nonneg.mpr (by exact_mod_cast (hu k.castSucc_lt_succ).le)
  have hdu_t : du ≤ t := by
    have h1 : u k.succ ≤ t := hut ▸ hu.monotone (Fin.le_last _)
    have h0 : (0 : ℝ) ≤ u k.castSucc := (u _).coe_nonneg
    dsimp [du]
    linarith [show (u k.succ : ℝ) ≤ t from h1]
  have hsm_dX : StronglyMeasurable (fun ω ↦ X (u k.succ) ω - X (u k.castSucc) ω) :=
    ((stepMultiProcess_stronglyAdapted hW hX₀ U V (u k.succ)).mono (ℱ.le _)).sub
      ((stepMultiProcess_stronglyAdapted hW hX₀ U V (u k.castSucc)).mono (ℱ.le _))
  have h_pt : ∀ ω, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 ≤
      2 * (d : ℝ) * CU ^ 2 * du ^ 2 +
        2 * (d : ℝ) * (m : ℝ) * CV ^ 2 *
          ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2 := by
    intro ω
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a : Fin d, ((X (u k.succ) ω - X (u k.castSucc) ω) a) ^ 2
        ≤ ∑ _a : Fin d, (2 * CU ^ 2 * du ^ 2 + 2 * (m : ℝ) * CV ^ 2 *
            ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          change (X (u k.succ) ω a - X (u k.castSucc) ω a) ^ 2 ≤ _
          rw [stepMultiProcess_grid_increment hW X₀ U V hu hut hU hV k ω a]
          have h2ab : (stepCoeff (U a) u t k ω * du +
              ∑ j : Fin m, stepCoeff (V a j) u t k ω *
                (W j (u k.succ) ω - W j (u k.castSucc) ω)) ^ 2 ≤
              2 * (stepCoeff (U a) u t k ω * du) ^ 2 +
                2 * (∑ j : Fin m, stepCoeff (V a j) u t k ω *
                  (W j (u k.succ) ω - W j (u k.castSucc) ω)) ^ 2 := by
            nlinarith [sq_nonneg (stepCoeff (U a) u t k ω * du -
              ∑ j : Fin m, stepCoeff (V a j) u t k ω *
                (W j (u k.succ) ω - W j (u k.castSucc) ω))]
          have h_u : (stepCoeff (U a) u t k ω * du) ^ 2 ≤ CU ^ 2 * du ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq.mpr (by simpa [abs_of_nonneg hCU0] using hCU a u t k ω)) (sq_nonneg _)
          have h_v : (∑ j : Fin m, stepCoeff (V a j) u t k ω *
              (W j (u k.succ) ω - W j (u k.castSucc) ω)) ^ 2 ≤
              (m : ℝ) * CV ^ 2 * ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2 := by
            calc (∑ j : Fin m, stepCoeff (V a j) u t k ω *
                  (W j (u k.succ) ω - W j (u k.castSucc) ω)) ^ 2
                ≤ (Finset.univ : Finset (Fin m)).card * ∑ j : Fin m,
                    (stepCoeff (V a j) u t k ω *
                      (W j (u k.succ) ω - W j (u k.castSucc) ω)) ^ 2 :=
                  sq_sum_fin_le Finset.univ _
              _ ≤ (m : ℝ) * ∑ j : Fin m,
                    CV ^ 2 * (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2 := by
                  simp only [Finset.card_univ, Fintype.card_fin]
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
                  rw [mul_pow]
                  exact mul_le_mul_of_nonneg_right
                    (sq_le_sq.mpr (by simpa [abs_of_nonneg hCV0] using hCV a j u t k ω))
                    (sq_nonneg _)
              _ = _ := by rw [← Finset.mul_sum]; ring
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_pt4 : ∀ ω, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4 ≤
      8 * (d : ℝ) ^ 2 * CU ^ 4 * (t : ℝ) ^ 2 * du ^ 2 +
        8 * (d : ℝ) ^ 2 * (m : ℝ) ^ 3 * CV ^ 4 *
          ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4 := by
    intro ω
    have h4 : ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4 =
        (‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) ^ 2 := by ring
    rw [h4]
    have hsq := pow_le_pow_left₀ (sq_nonneg _) (h_pt ω) 2
    have h2ab : (2 * (d : ℝ) * CU ^ 2 * du ^ 2 +
        2 * (d : ℝ) * (m : ℝ) * CV ^ 2 *
          ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2) ^ 2 ≤
        2 * (2 * (d : ℝ) * CU ^ 2 * du ^ 2) ^ 2 +
          2 * (2 * (d : ℝ) * (m : ℝ) * CV ^ 2 *
            ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (2 * (d : ℝ) * CU ^ 2 * du ^ 2 -
        2 * (d : ℝ) * (m : ℝ) * CV ^ 2 *
          ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2)]
    have h_cs : (∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2) ^ 2 ≤
        (m : ℝ) * ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4 := by
      have h := sq_sum_fin_le (Finset.univ : Finset (Fin m))
        (fun j ↦ (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      refine h.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h_du4 : du ^ 4 ≤ (t : ℝ) ^ 2 * du ^ 2 := by
      have hdu2 : du ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ hdu0 hdu_t 2
      calc du ^ 4 = du ^ 2 * du ^ 2 := by ring
        _ ≤ (t : ℝ) ^ 2 * du ^ 2 := mul_le_mul_of_nonneg_right hdu2 (sq_nonneg _)
    calc (‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) ^ 2
        ≤ (2 * (d : ℝ) * CU ^ 2 * du ^ 2 + 2 * (d : ℝ) * (m : ℝ) * CV ^ 2 *
            ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2) ^ 2 := hsq
      _ ≤ 2 * (2 * (d : ℝ) * CU ^ 2 * du ^ 2) ^ 2 +
            2 * (2 * (d : ℝ) * (m : ℝ) * CV ^ 2) ^ 2 *
              (∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2) ^ 2 := by
          refine h2ab.trans_eq ?_; ring
      _ ≤ 8 * (d : ℝ) ^ 2 * CU ^ 4 * du ^ 4 +
            8 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * CV ^ 4 *
              ((m : ℝ) * ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4) := by
          refine add_le_add (le_of_eq (by ring)) ?_
          rw [show 2 * (2 * (d : ℝ) * (m : ℝ) * CV ^ 2) ^ 2 =
            8 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * CV ^ 4 by ring]
          exact mul_le_mul_of_nonneg_left h_cs (by positivity)
      _ ≤ 8 * (d : ℝ) ^ 2 * CU ^ 4 * (t : ℝ) ^ 2 * du ^ 2 +
            8 * (d : ℝ) ^ 2 * (m : ℝ) ^ 3 * CV ^ 4 *
              ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4 := by
          refine add_le_add ?_ (le_of_eq (by ring))
          calc 8 * (d : ℝ) ^ 2 * CU ^ 4 * du ^ 4
              ≤ 8 * (d : ℝ) ^ 2 * CU ^ 4 * ((t : ℝ) ^ 2 * du ^ 2) :=
                mul_le_mul_of_nonneg_left h_du4 (by positivity)
            _ = _ := by ring
  have hint4 : ∀ idx : Fin m,
      Integrable (fun ω ↦ (W idx (u k.succ) ω - W idx (u k.castSucc) ω) ^ 4) μ := fun idx ↦ by
    have h4eq : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    refine ((hW.increment_memLp_four idx (hu k.castSucc_lt_succ).le).integrable_norm_rpow
      (by norm_num) (by norm_num)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [h4eq, Real.rpow_natCast, Real.norm_eq_abs]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hint_rhs : Integrable (fun ω ↦ 8 * (d : ℝ) ^ 2 * CU ^ 4 * (t : ℝ) ^ 2 * du ^ 2 +
      8 * (d : ℝ) ^ 2 * (m : ℝ) ^ 3 * CV ^ 4 *
        ∑ j : Fin m, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 4) μ :=
    (integrable_const _).add ((integrable_finsetSum _ fun j _ ↦ hint4 j).const_mul _)
  have hint_dx4 : Integrable (fun ω ↦ ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4) μ :=
    hint_rhs.mono' ((hsm_dX.norm.pow 4).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        exact h_pt4 ω)
  refine ⟨?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq (hsm_dX.norm.pow 2).aestronglyMeasurable).mpr ?_
    exact hint_dx4.congr (ae_of_all _ fun ω ↦ by dsimp only [Pi.pow_apply]; ring)
  · refine (integral_mono hint_dx4 hint_rhs h_pt4).trans ?_
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ ↦ hint4 j).const_mul _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_finsetSum _ fun j _ ↦ hint4 j]
    have hpow4 : ∀ idx : Fin m,
        ∫ ω, (W idx (u k.succ) ω - W idx (u k.castSucc) ω) ^ 4 ∂μ =
          3 * du ^ 2 := fun idx ↦ by
      have hlaw := MathFin.hasLaw_increment (hW.brownian idx).toIsPreBrownianReal
        (hu k.castSucc_lt_succ).le
      have hcomp := hlaw.integral_comp (f := fun y : ℝ ↦ y ^ 4) (by fun_prop)
      simp only [Function.comp_def] at hcomp
      rw [MathFin.integral_pow4_gaussianReal, NNReal.coe_sub (hu k.castSucc_lt_succ).le] at hcomp
      exact hcomp
    simp_rw [hpow4]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [du]
    ring_nf
    exact le_rfl

lemma stepMultiProcess_sub_zero_l2_le (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (T : ℝ≥0) (X₀ : Ω → MultiState d) (U : Fin d → TBoundedSP T ℱ)
    (V : Fin d → Fin m → TBoundedSP T ℱ) {CU : ℝ} (hCU0 : 0 ≤ CU)
    (hCU : ∀ a s ω, |⇑(U a).val s ω| ≤ CU) {t : ℝ≥0} (htT : t ≤ T) {s : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) s ω -
        X₀ ω‖ ^ 2 ∂μ ≤
      2 * (d : ℝ) * ((t : ℝ) * CU) ^ 2 +
        2 * (m : ℝ) * ∑ a : Fin d, ∑ j : Fin m,
          ‖simpleAssemblyT (μ := μ) T ℱ (V a j)‖ ^ 2 := by
  let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val)
  have hsT : s ≤ T := hst.trans htT
  have hdrift : ∀ a ω, (scalarDriftSimple (U a).val s ω) ^ 2 ≤ ((t : ℝ) * CU) ^ 2 := fun a ω ↦ by
    have h_abs : |scalarDriftSimple (U a).val s ω| ≤ (t : ℝ) * CU := by
      rw [scalarDriftSimple_eq_setIntegral]
      have h_sm : StronglyMeasurable (fun r ↦ ⇑(U a).val r ω) := by
        have h_eq : (fun r ↦ ⇑(U a).val r ω) = fun r ↦
            ({(⊥ : ℝ≥0)} : Set ℝ≥0).indicator (fun _ ↦ (U a).val.valueBot ω) r +
              (U a).val.value.sum (fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) r) := by
          ext r; exact SimpleProcess.apply_eq (U a).val r ω
        rw [h_eq]
        refine StronglyMeasurable.add ?_ (Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ?_)
        · exact stronglyMeasurable_const.indicator (measurableSet_singleton _)
        · exact stronglyMeasurable_const.indicator measurableSet_Ioc
      have h_int : IntegrableOn (fun r ↦ ⇑(U a).val r ω) (Set.Ioc 0 s) timeMeasure := by
        have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc 0 s)) :=
          ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
        refine (MemLp.of_bound h_sm.aestronglyMeasurable.restrict CU
          (ae_of_all _ fun r ↦ by simpa [Real.norm_eq_abs] using hCU a r ω)).integrable
          one_le_two
      calc |∫ r in Set.Ioc (0 : ℝ≥0) s, ⇑(U a).val r ω ∂timeMeasure|
          ≤ ∫ r in Set.Ioc (0 : ℝ≥0) s, |⇑(U a).val r ω| ∂timeMeasure :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _r in Set.Ioc (0 : ℝ≥0) s, CU ∂timeMeasure :=
            setIntegral_mono_on h_int.abs (integrableOn_const (hs := by
              rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
              (fun r _ ↦ hCU a r ω)
        _ = (s : ℝ) * CU := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
              NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal s.coe_nonneg]
        _ ≤ (t : ℝ) * CU := mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hCU0
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg (mul_nonneg t.coe_nonneg hCU0)] using h_abs)
  have hito_mem : ∀ a j, MemLp (fun ω ↦ itoSimpleProcess (hW.measurable j) (V a j).val s ω)
      2 μ :=
    fun a j ↦ memLp_itoSimpleProcess (hW.brownian j) (hW.measurable j) (V a j).val s
  have hito_norm : ∀ a j,
      ∫ ω, (itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 ∂μ ≤
        ‖simpleAssemblyT (μ := μ) T ℱ (V a j)‖ ^ 2 := by
    intro a j
    have hae : (itoProcessCLM (hW.brownian j) T s (hW.measurable j)
        (simpleAssemblyT (μ := μ) T ℱ (V a j)) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ itoSimpleProcess (hW.measurable j) (V a j).val s ω := by
      rw [itoProcessCLM_simpleAssemblyT (hW.brownian j) T s (hW.measurable j) (V a j)]
      exact (hito_mem a j).coeFn_toLp
    have h_eq : ∫ ω, (itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 ∂μ =
        ‖itoProcessCLM (hW.brownian j) T s (hW.measurable j)
          (simpleAssemblyT (μ := μ) T ℱ (V a j))‖ ^ 2 := by
      have h_inner : ‖itoProcessCLM (hW.brownian j) T s (hW.measurable j)
            (simpleAssemblyT (μ := μ) T ℱ (V a j))‖ ^ 2 =
          ∫ ω, (itoProcessCLM (hW.brownian j) T s (hW.measurable j)
            (simpleAssemblyT (μ := μ) T ℱ (V a j)) ω) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
      rw [h_inner]
      exact integral_congr_ae (hae.mono fun ω hω ↦ by simp [hω])
    rw [h_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (itoProcessCLM_norm_le (hW.brownian j) T s (hW.measurable j) _) 2
  have hpt : ∀ ω, ‖X s ω - X₀ ω‖ ^ 2 ≤
      2 * (d : ℝ) * ((t : ℝ) * CU) ^ 2 +
        2 * (m : ℝ) * ∑ a : Fin d, ∑ j : Fin m,
          (itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 := by
    intro ω
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a : Fin d, ((X s ω - X₀ ω) a) ^ 2
        = ∑ a : Fin d, (scalarDriftSimple (U a).val s ω +
            ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (X s ω a - X₀ ω a) ^ 2 = _
          simp only [X, stepMultiProcess, PiLp.add_apply]
          ring
      _ ≤ ∑ a : Fin d, (2 * ((t : ℝ) * CU) ^ 2 +
            2 * (m : ℝ) * ∑ j : Fin m,
              (itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h2ab : (scalarDriftSimple (U a).val s ω +
              ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 ≤
              2 * (scalarDriftSimple (U a).val s ω) ^ 2 +
                2 * (∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 := by
            nlinarith [sq_nonneg (scalarDriftSimple (U a).val s ω -
              ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω)]
          have h_cs : (∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 ≤
              (m : ℝ) * ∑ j : Fin m,
                (itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 := by
            have h := sq_sum_fin_le (Finset.univ : Finset (Fin m))
              (fun j ↦ itoSimpleProcess (hW.measurable j) (V a j).val s ω)
            simpa only [Finset.card_univ, Fintype.card_fin] using h
          linarith [hdrift a ω]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hint_lhs : Integrable (fun ω ↦ ‖X s ω - X₀ ω‖ ^ 2) μ := by
    have h_eq : (fun ω ↦ ‖X s ω - X₀ ω‖ ^ 2) = fun ω ↦ ∑ a : Fin d,
        (scalarDriftSimple (U a).val s ω +
          ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2 := by
      ext ω
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change (X s ω a - X₀ ω a) ^ 2 = _
      simp only [X, stepMultiProcess, PiLp.add_apply]
      ring
    rw [h_eq]
    refine integrable_finsetSum _ fun a _ ↦ ?_
    have hdm : MemLp (fun ω ↦ scalarDriftSimple (U a).val s ω) 2 μ :=
      MemLp.of_bound
        ((scalarDriftSimple_stronglyAdapted (U a).val s).mono (ℱ.le s)).aestronglyMeasurable
        ((t : ℝ) * CU) (ae_of_all _ fun ω ↦ by
          have := hdrift a ω
          rw [Real.norm_eq_abs, ← Real.sqrt_sq (mul_nonneg t.coe_nonneg hCU0),
            ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt this)
    have him : MemLp (fun ω ↦ ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω)
        2 μ := by
      have hsum_eq : (fun ω ↦ ∑ j : Fin m, itoSimpleProcess (hW.measurable j) (V a j).val s ω) =
          ∑ j : Fin m, fun ω ↦ itoSimpleProcess (hW.measurable j) (V a j).val s ω := by
        ext ω; simp
      rw [hsum_eq]
      exact memLp_finsetSum' Finset.univ fun j _ ↦ hito_mem a j
    exact (hdm.add him).integrable_sq
  have hint_rhs : Integrable (fun ω ↦ 2 * (d : ℝ) * ((t : ℝ) * CU) ^ 2 +
      2 * (m : ℝ) * ∑ a : Fin d, ∑ j : Fin m,
        (itoSimpleProcess (hW.measurable j) (V a j).val s ω) ^ 2) μ :=
    (integrable_const _).add ((integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun j _ ↦ (hito_mem a j).integrable_sq).const_mul _)
  refine (integral_mono hint_lhs hint_rhs hpt).trans ?_
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun j _ ↦ (hito_mem a j).integrable_sq).const_mul _),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun j _ ↦ (hito_mem a j).integrable_sq]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity))
  rw [integral_finsetSum _ fun j _ ↦ (hito_mem a j).integrable_sq]
  exact Finset.sum_le_sum fun j _ ↦ hito_norm a j

lemma existsUnique_grid_Ioc_mem {t : ℝ≥0} {K : ℕ} (hK : 0 < K)
    {u : Fin (K + 1) → ℝ≥0} (hu : StrictMono u) (hu0 : u 0 = 0) (hut : u (Fin.last K) = t)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) :
    ∃! k : Fin K, s ∈ Set.Ioc (u k.castSucc) (u k.succ) := by
  have hs_le : s ≤ u ⟨K, Nat.lt_succ_self K⟩ := by
    change s ≤ u (Fin.last K); rw [hut]; exact hs.2
  have hex : ∃ k : Fin K, s ∈ Set.Ioc (u k.castSucc) (u k.succ) := by
    have hind : ∀ i : ℕ, (hi : 0 < i) → (hiK : i ≤ K) →
        s ≤ u ⟨i, Nat.lt_succ_of_le hiK⟩ →
        ∃ k : Fin K, s ∈ Set.Ioc (u k.castSucc) (u k.succ) := by
      intro i
      induction i with
      | zero => intro hi; exact absurd hi (lt_irrefl 0)
      | succ i ih =>
        intro _ hiK hsi
        by_cases hi0 : i = 0
        · subst hi0
          refine ⟨⟨0, hK⟩, ?_, hsi⟩
          simpa [hu0] using hs.1
        · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
          have hi_le : i ≤ K := Nat.le_of_succ_le hiK
          by_cases hprev : s ≤ u ⟨i, Nat.lt_succ_of_le hi_le⟩
          · exact ih hi_pos hi_le hprev
          · exact ⟨⟨i, hiK⟩, lt_of_not_ge hprev, hsi⟩
    exact hind K hK le_rfl hs_le
  obtain ⟨k₀, hk₀⟩ := hex
  refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hle : u k₁.succ ≤ u k₀.castSucc := hu.monotone (Fin.le_def.mpr hlt)
    exact absurd (hk₁.2.trans hle) (not_le_of_gt hk₀.1)
  · have hle : u k₀.succ ≤ u k₁.castSucc := hu.monotone (Fin.le_def.mpr hlt)
    exact absurd (hk₀.2.trans hle) (not_le_of_gt hk₁.1)

end SimpleItoConvergence

end OptimizationDynamics.Probability.Multidim
