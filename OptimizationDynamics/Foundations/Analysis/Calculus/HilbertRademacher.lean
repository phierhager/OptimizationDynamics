/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import OptimizationDynamics.Meta.Provenance

/-! # Hilbert-valued Lipschitz curves and their integral velocities

Bounded moving difference quotients have a weakly convergent subsequence in the
existing Hilbert-valued L² space. Testing against native indicator functions identifies
the curve's primitive velocity, before applying the native Bochner differentiation theorem.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace

noncomputable section

section MovingAverages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def movingVelocity (γ : ℝ → E) (h s : ℝ) : E := h⁻¹ • (γ (s + h) - γ s)

private lemma norm_movingVelocity_le {γ : ℝ → E} {K : NNReal} (hγ : LipschitzWith K γ)
    {h : ℝ} (hh : 0 < h) (s : ℝ) : ‖movingVelocity γ h s‖ ≤ K := by
  have hd : ‖γ (s + h) - γ s‖ ≤ (K : ℝ) * h := by
    simpa only [add_sub_cancel_left, Real.norm_of_nonneg hh.le] using hγ.norm_sub_le (s + h) s
  calc ‖movingVelocity γ h s‖ = h⁻¹ * ‖γ (s + h) - γ s‖ := by
        rw [movingVelocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    _ ≤ h⁻¹ * ((K : ℝ) * h) := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)
    _ = K := by rw [mul_left_comm, inv_mul_cancel₀ hh.ne', mul_one]

private lemma continuous_movingVelocity {γ : ℝ → E} (hγ : Continuous γ) (h : ℝ) :
    Continuous (movingVelocity γ h) :=
  ((hγ.comp (continuous_id.add continuous_const)).sub hγ).const_smul h⁻¹

private lemma integral_movingVelocity {γ : ℝ → E} (hγ : Continuous γ) (a t h : ℝ) :
    (∫ s in a..t, movingVelocity γ h s) =
      h⁻¹ • ((∫ s in t..t + h, γ s) - ∫ s in a..a + h, γ s) := by
  have hshift : IntervalIntegrable (fun s : ℝ ↦ γ (s + h)) volume a t :=
    (show Continuous (fun s : ℝ ↦ γ (s + h)) by fun_prop).intervalIntegrable a t
  simp_rw [movingVelocity]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_sub hshift (hγ.intervalIntegrable (μ := volume) a t),
    intervalIntegral.integral_comp_add_right]
  congr 1
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hγ.intervalIntegrable (μ := volume) a t) (hγ.intervalIntegrable (μ := volume) t (t + h))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hγ.intervalIntegrable (μ := volume) a (a + h))
    (hγ.intervalIntegrable (μ := volume) (a + h) (t + h))
  rw [← h₁] at h₂
  rw [eq_sub_of_add_eq' h₂]
  abel

variable [CompleteSpace E]

private lemma tendsto_integral_movingVelocity {γ : ℝ → E} (hγ : Continuous γ) (a t : ℝ) :
    Tendsto (fun h : ℝ ↦ ∫ s in a..t, movingVelocity γ h s) (𝓝[>] 0) (𝓝 (γ t - γ a)) := by
  let P := fun x : ℝ ↦ ∫ s in a..x, γ s
  have hP (x : ℝ) : HasDerivAt P (γ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable (μ := volume) a x)
      (hγ.stronglyMeasurableAtFilter volume (𝓝 x)) hγ.continuousAt
  have ht := (hP t).tendsto_slope_zero_right
  have ha := (hP a).tendsto_slope_zero_right
  apply (ht.sub ha).congr
  intro h
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hγ.intervalIntegrable (μ := volume) a t) (hγ.intervalIntegrable (μ := volume) t (t + h))
  have htP : P (t + h) - P t = ∫ s in t..t + h, γ s := by
    dsimp only [P]
    rw [← h₁]
    abel
  have haP : P (a + h) - P a = ∫ s in a..a + h, γ s := by
    simp only [P, intervalIntegral.integral_same, sub_zero]
  rw [htP, haP, integral_movingVelocity hγ a t h, smul_sub]

end MovingAverages

section HilbertVelocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Constructed integral velocities of arbitrary Hilbert-valued Lipschitz curves.**
Weak compactness of the native Hilbert-valued L² space identifies an actual integrable
velocity representing the original curve at every time in the interval. No finite
dimension, target separability or supplied integral representation is required. -/
@[main_result, folklore]
theorem LipschitzWith.exists_integral_velocity_hilbert {γ : ℝ → H} {K : NNReal}
    (hγ : LipschitzWith K γ) {a b : ℝ} (hab : a ≤ b) :
    ∃ v : ℝ → H, IntervalIntegrable v volume a b ∧
      ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let h := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  let v := fun n : ℕ ↦ movingVelocity γ (h n)
  have hmem (n : ℕ) : MemLp (v n) 2 μ :=
    MemLp.of_bound ((continuous_movingVelocity hγ.continuous (h n)).aestronglyMeasurable)
      K (.of_forall (norm_movingVelocity_le hγ (hh n)))
  let V := fun n : ℕ ↦ (hmem n).toLp (v n)
  let R : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * (K : ℝ)
  have hnorm (n : ℕ) : ‖V n‖ ≤ R := by
    apply Lp.norm_le_of_ae_bound K.coe_nonneg
    filter_upwards [(hmem n).coeFn_toLp] with s hs
    rw [hs]
    exact norm_movingVelocity_le hγ (hh n) s
  have hbdd : IsBounded (range V) :=
    isBounded_closedBall.subset (show range V ⊆ closedBall 0 R from by
      rintro _ ⟨n, rfl⟩
      simpa only [mem_closedBall, dist_zero_right] using hnorm n)
  obtain ⟨w, φ, hφ, hw⟩ :=
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd
  have hwi : Integrable (w : ℝ → H) μ :=
    MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp w)
  refine ⟨w, (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hwi, ?_⟩
  intro t ht
  have hsub : Ioc a t ⊆ Icc a b := fun _ hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hμ : μ.restrict (Ioc a t) = volume.restrict (Ioc a t) := by
    change (volume.restrict (Icc a b)).restrict (Ioc a t) = volume.restrict (Ioc a t)
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  have hInt (f : ℝ → H) : (∫ s in Ioc a t, f s ∂μ) = ∫ s in a..t, f s := by
    rw [hμ, intervalIntegral.integral_of_le ht.1]
  have hRaw (n : ℕ) : (∫ s in a..t, V n s) = ∫ s in a..t, v n s := by
    rw [← hInt, ← hInt]
    exact integral_congr_ae (ae_restrict_of_ae (hmem n).coeFn_toLp)
  have hδ : Tendsto (fun n : ℕ ↦ h (φ n)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (.of_forall fun n ↦ hh (φ n))
  have hStrong := (tendsto_integral_movingVelocity hγ.continuous a t).comp hδ
  have hdiff : γ t - γ a = ∫ s in a..t, w s := by
    apply ext_inner_left ℝ
    intro c
    let ψ := indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ (Ioc a t)) c
    have hweak := (tendsto_toWeakSpace_iff.mp hw) (innerSL ℝ ψ)
    have hpair (f : Lp H 2 μ) : ⟪ψ, f⟫_ℝ = ⟪c, ∫ s in a..t, f s⟫_ℝ := by
      dsimp only [ψ]
      rw [L2.inner_indicatorConstLp_eq_inner_setIntegral, hInt]
    have hWeak' : Tendsto (fun n ↦ ⟪c, ∫ s in a..t, v (φ n) s⟫_ℝ) atTop
        (𝓝 ⟪c, ∫ s in a..t, w s⟫_ℝ) := by
      simpa only [innerSL_apply_apply, hpair, hRaw] using hweak
    have hStrong' := (innerSL ℝ c).continuous.continuousAt.tendsto.comp hStrong
    exact tendsto_nhds_unique hStrong' hWeak'
  rw [← hdiff, add_sub_cancel]

/-- An actual Hilbert-valued Lipschitz curve has its native derivative a.e. on a finite
interval. This is derived from a constructed integral velocity and native differentiation. -/
theorem LipschitzWith.ae_hasDerivAt_hilbert_Icc {γ : ℝ → H} {K : NNReal}
    (hγ : LipschitzWith K γ) {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (deriv γ t) t := by
  obtain ⟨v, hv, hrep⟩ := hγ.exists_integral_velocity_hilbert hab
  filter_upwards [ae_restrict_of_ae hv.ae_hasDerivAt_integral,
    ae_restrict_mem (μ := volume) measurableSet_Icc,
    ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff]),
    ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff])] with t ht htI hta htb
  have ht' : t ∈ Ioo a b := ⟨htI.1.lt_of_ne' hta, htI.2.lt_of_ne htb⟩
  have hd := (ht (by simpa only [uIcc_of_le hab] using htI) a left_mem_uIcc).const_add (γ a)
  have heq : γ =ᶠ[𝓝 t] fun r ↦ γ a + ∫ s in a..r, v s := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
    exact hrep r (Ioo_subset_Icc_self hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableAt.hasDerivAt

/-- **Hilbert-valued Rademacher differentiation of real-parameter Lipschitz curves.**
The target may be infinite dimensional and nonseparable. The actual integral velocity
is constructed first, so no representation or a.e. differentiability is assumed. -/
@[main_result, folklore]
theorem LipschitzWith.hilbert_rademacher {γ : ℝ → H} {K : NNReal}
    (hγ : LipschitzWith K γ) : ∀ᵐ t : ℝ, HasDerivAt γ (deriv γ t) t := by
  have hloc : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Icc (-(n : ℝ)) (n : ℝ) →
      HasDerivAt γ (deriv γ t) t := by
    apply ae_all_iff.mpr
    intro n
    exact (ae_restrict_iff' measurableSet_Icc).mp
      (hγ.ae_hasDerivAt_hilbert_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  filter_upwards [hloc] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact ht n (abs_le.mp hn.le)

/-- Half-line Lipschitz curves have their native derivatives a.e. in the strict interior.
Clamping time at the initial endpoint gives a global Lipschitz extension, and the original
curve agrees locally with that extension at every interior point. -/
theorem LipschitzOnWith.ae_hasDerivAt_hilbert_Ioi {γ : ℝ → H} {K : NNReal} {a : ℝ}
    (hγ : LipschitzOnWith K γ (Ici a)) :
    ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt γ (deriv γ t) t := by
  let g := fun t : ℝ ↦ γ (max a t)
  have hg : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hh := hγ.dist_le_mul (max a s) (le_max_left _ _) (max a t) (le_max_left _ _)
    have hmax := (LipschitzWith.id.const_max a).dist_le_mul s t
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul, id_eq] using hmax) K.coe_nonneg)
  filter_upwards [ae_restrict_of_ae hg.hilbert_rademacher,
    ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht htI
  have heq : γ =ᶠ[𝓝 t] g := by
    filter_upwards [Ioi_mem_nhds htI] with r hr
    change γ r = γ (max a r)
    rw [max_eq_right hr.le]
  exact (ht.congr_of_eventuallyEq heq).differentiableAt.hasDerivAt

end HilbertVelocity
