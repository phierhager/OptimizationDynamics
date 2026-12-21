/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.Evolution
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-!
# Semilinear monotone parabolic PDEs, linearized sensitivity, and backward adjoints

For any coercive variational semigroup `(ι, a)` on a real Hilbert space `H` and
time horizon `T ≥ 0`, we solve time-dependent Lipschitz semilinear parabolic
evolution equations `y' + A y = F(t, y)` (`y(0) = y₀`) globally in time by weighted
Banach fixed-point iteration on `C([0, T], H)`.

Specializing this global fixed-point solver gives:
1. Existence, uniqueness, continuous dependence, and weak parabolic PDE satisfaction
   (`IsWeakParabolicSolution`) for `y' + A y + N(y) = g`.
2. When `N ∈ C¹(H, H)` has uniformly bounded derivative `‖DN x‖ ≤ L`:
   - the linearized forward sensitivity equation `w' + A w + DN(y) w = h` (`w(0) = 0`),
   - Fréchet differentiability `HasFDerivAt` of the semilinear control-to-state map
     `u ↦ y(u) ∈ C([0, T], H)`,
   - the time-reversed semilinear backward adjoint `p' - A^* p - DN(y)^* p = -r`
     (`p(T) = p_T`), and exact space–time duality `⟪p_T, w(T)⟫ + ∫ ⟪r, w⟫ = ∫ ⟪p, h⟫`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open OptimizationDynamics.PDE.Elliptic
open scoped BoundedContinuousFunction InnerProductSpace NNReal

namespace OptimizationDynamics.PDE.Parabolic

section TimeDepWeightedFixedPoint

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
  (hι_dense : DenseRange ι) (ha : IsCoercive a)

/-- Continuous extension of `z : Icc 0 T →ᵇ H` scaled by `exp (lam * s)`. -/
def unweightFun {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (z : Icc 0 T →ᵇ H) (s : ℝ) : H :=
  Real.exp (lam * s) • z (projIcc 0 T hT s)

omit [InnerProductSpace ℝ V] [CompleteSpace V] [CompleteSpace H] in
lemma continuous_unweightFun {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (z : Icc 0 T →ᵇ H) :
    Continuous (unweightFun hT lam z) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (z.continuous.comp continuous_projIcc)

omit [InnerProductSpace ℝ V] [CompleteSpace V] [CompleteSpace H] in
lemma norm_unweightFun_sub_le {T : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    (z₁ z₂ : Icc 0 T →ᵇ H) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖unweightFun hT lam z₁ s - unweightFun hT lam z₂ s‖ ≤
      Real.exp (lam * s) * ‖z₁ - z₂‖ := by
  dsimp only [unweightFun]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpr : projIcc 0 T hT s = ⟨s, hs⟩ := projIcc_of_mem hT hs
  rw [hpr]
  exact mul_le_mul_of_nonneg_left ((z₁ - z₂).norm_coe_le_norm ⟨s, hs⟩) (Real.exp_pos _).le

omit [InnerProductSpace ℝ V] [CompleteSpace V] [CompleteSpace H] in
lemma integrableOn_timeDep {T L : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    {F : ℝ → H → H}
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T)))
    (z : Icc 0 T →ᵇ H) :
    IntegrableOn (fun s ↦ F s (unweightFun hT lam z s)) (Icc 0 T) := by
  have hm : AEStronglyMeasurable (fun s ↦ F s (unweightFun hT lam z s))
      (volume.restrict (Icc 0 T)) :=
    hFmeas (unweightFun hT lam z) (continuous_unweightFun hT lam z)
  have hcu : IntegrableOn (fun s ↦ L * ‖unweightFun hT lam z s‖) (Icc 0 T) :=
    (continuousOn_const.mul (continuous_unweightFun hT lam z).norm.continuousOn).integrableOn_Icc
  refine (hF0.norm.add hcu).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := hFlip s hs (unweightFun hT lam z s) 0
  rw [sub_zero] at h1
  calc ‖F s (unweightFun hT lam z s)‖
      ≤ ‖F s (unweightFun hT lam z s) - F s 0‖ + ‖F s 0‖ := norm_le_norm_sub_add _ _
    _ ≤ L * ‖unweightFun hT lam z s‖ + ‖F s 0‖ := add_le_add h1 le_rfl
    _ = ‖F s 0‖ + L * ‖unweightFun hT lam z s‖ := add_comm _ _

omit [InnerProductSpace ℝ V] [CompleteSpace V] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma intervalIntegral_exp_mul {lam t : ℝ} (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ Real.exp (lam * x) / lam) (Real.exp (lam * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x ↦ lam * x) lam s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul lam
    convert! (h1.exp.div_const lam) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Weighted Duhamel fixed-point operator on `Icc 0 T →ᵇ H`. -/
def weightedTimeDepMap {T L : ℝ} (hT : 0 ≤ T) (_hL : 0 ≤ L) (y₀ : H) (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) :
    (Icc 0 T →ᵇ H) → (Icc 0 T →ᵇ H) := fun z ↦
  let lam := 2 * L + 1
  have hcont : Continuous fun t : Icc 0 T ↦ Real.exp (-lam * t.1) •
      mildSolution ι a hι_dense ha y₀ (fun s ↦ F s (unweightFun hT lam z s)) t.1 := by
    have h1 : Continuous fun t : Icc 0 T ↦ Real.exp (-lam * t.1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))
    have h2 : Continuous fun t : Icc 0 T ↦
        mildSolution ι a hι_dense ha y₀ (fun s ↦ F s (unweightFun hT lam z s)) t.1 :=
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_mildSolution ι a hι_dense ha y₀
          (integrableOn_timeDep hT lam hF0 hFlip hFmeas z))
    exact h1.smul h2
  BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩

theorem weightedTimeDepMap_contracting {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (y₀ : H) (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) :
    ContractingWith (1 / 2 : ℝ≥0)
      (weightedTimeDepMap ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  let lam := 2 * L + 1
  have hlam : 0 < lam := by positivity
  rw [dist_eq_norm, dist_eq_norm]
  norm_num
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (by norm_num) (norm_nonneg _))]
  intro t
  have ht0 : 0 ≤ t.1 := t.2.1
  have htT : t.1 ≤ T := t.2.2
  have hg1 := integrableOn_timeDep hT lam hF0 hFlip hFmeas z₁
  have hg2 := integrableOn_timeDep hT lam hF0 hFlip hFmeas z₂
  have hstab := mildSolution_stability ι a hι_dense ha y₀ y₀ ht0 htT hg1 hg2
  rw [sub_self, norm_zero, zero_add] at hstab
  have hi_f : IntervalIntegrable (fun s ↦ ‖F s (unweightFun hT lam z₁ s) -
      F s (unweightFun hT lam z₂ s)‖) volume 0 t.1 :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      ((hg1.sub hg2).mono_set (Icc_subset_Icc_right htT))).norm
  have hi_exp : IntervalIntegrable (fun s ↦ L * ‖z₁ - z₂‖ * Real.exp (lam * s)) volume 0 t.1 :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint : ∫ s in (0 : ℝ)..t.1, ‖F s (unweightFun hT lam z₁ s) -
        F s (unweightFun hT lam z₂ s)‖ ≤
      ∫ s in (0 : ℝ)..t.1, L * ‖z₁ - z₂‖ * Real.exp (lam * s) := by
    refine intervalIntegral.integral_mono_on ht0 hi_f hi_exp fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
    calc ‖F s (unweightFun hT lam z₁ s) - F s (unweightFun hT lam z₂ s)‖
        ≤ L * ‖unweightFun hT lam z₁ s - unweightFun hT lam z₂ s‖ := hFlip s hsT _ _
      _ ≤ L * (Real.exp (lam * s) * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left (norm_unweightFun_sub_le hT lam z₁ z₂ hsT) hL
      _ = L * ‖z₁ - z₂‖ * Real.exp (lam * s) := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul hlam.ne'] at hint
  have hbound : Real.exp (-lam * t.1) * (L * ‖z₁ - z₂‖ * ((Real.exp (lam * t.1) - 1) / lam)) ≤
      (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    have hexp_mul : Real.exp (-lam * t.1) * (Real.exp (lam * t.1) - 1) =
        1 - Real.exp (-lam * t.1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      simp
    have h1 : Real.exp (-lam * t.1) * ((Real.exp (lam * t.1) - 1) / lam) =
        (1 - Real.exp (-lam * t.1)) / lam := by
      rw [mul_div_assoc', hexp_mul]
    have h2 : (1 - Real.exp (-lam * t.1)) / lam ≤ 1 / lam :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * t.1)]) hlam.le
    have h3 : L / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam zero_lt_two]
      dsimp [lam]
      linarith
    calc Real.exp (-lam * t.1) * (L * ‖z₁ - z₂‖ * ((Real.exp (lam * t.1) - 1) / lam))
        = L * ‖z₁ - z₂‖ * (Real.exp (-lam * t.1) * ((Real.exp (lam * t.1) - 1) / lam)) := by
            ring
      _ = L * ‖z₁ - z₂‖ * ((1 - Real.exp (-lam * t.1)) / lam) := by rw [h1]
      _ ≤ L * ‖z₁ - z₂‖ * (1 / lam) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hL (norm_nonneg _))
      _ = (L / lam) * ‖z₁ - z₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  change ‖Real.exp (-lam * t.1) • mildSolution ι a hι_dense ha y₀ _ t.1 -
      Real.exp (-lam * t.1) • mildSolution ι a hι_dense ha y₀ _ t.1‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (hstab.trans hint) (Real.exp_pos _).le).trans hbound

/-- Fixed point of `weightedTimeDepMap` on `Icc 0 T →ᵇ H`. -/
def timeDepFixedPoint {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (y₀ : H) (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) :
    Icc 0 T →ᵇ H :=
  let : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  (weightedTimeDepMap_contracting ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas).fixedPoint
    (weightedTimeDepMap ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas)

/-- Unique global-in-time mild solution on `[0, T]` to `y' + A y = F(t, y)`, `y(0) = y₀`,
constructed by weighted Banach contraction. -/
def timeDepMildSolution {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (y₀ : H) (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) (t : ℝ) : H :=
  let z := timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  mildSolution ι a hι_dense ha y₀ (fun s ↦ F s (unweightFun hT (2 * L + 1) z s)) t

private lemma timeDepMildSolution_eq_unweightFun {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (y₀ : H)
    (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) :
    EqOn (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas)
      (unweightFun hT (2 * L + 1)
        (timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas))
      (Icc 0 T) := by
  let : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  let Φ := weightedTimeDepMap ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  let hc := weightedTimeDepMap_contracting ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  let z := timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  have hfix : Φ z = z := hc.fixedPoint_isFixedPt
  intro t ht
  have hpt := congrFun (congrArg DFunLike.coe hfix) ⟨t, ht⟩
  change Real.exp (-(2 * L + 1) * t) •
      mildSolution ι a hι_dense ha y₀ (fun s ↦ F s (unweightFun hT (2 * L + 1) z s)) t =
    z ⟨t, ht⟩ at hpt
  have hexp : Real.exp ((2 * L + 1) * t) * Real.exp (-(2 * L + 1) * t) = 1 := by
    rw [← Real.exp_add, show (2 * L + 1) * t + -(2 * L + 1) * t = 0 by ring, Real.exp_zero]
  have hdef : timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas t =
      mildSolution ι a hι_dense ha y₀ (fun s ↦ F s (unweightFun hT (2 * L + 1) z s)) t := rfl
  calc timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas t
      = (Real.exp ((2 * L + 1) * t) * Real.exp (-(2 * L + 1) * t)) •
          mildSolution ι a hι_dense ha y₀ (fun s ↦ F s (unweightFun hT (2 * L + 1) z s)) t := by
          rw [hexp, one_smul, hdef]
    _ = Real.exp ((2 * L + 1) * t) • z ⟨t, ht⟩ := by rw [mul_smul, hpt]
    _ = unweightFun hT (2 * L + 1) z t := by
          simp only [unweightFun, projIcc_of_mem hT ht]

theorem continuousOn_timeDepMildSolution {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (y₀ : H)
    (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) :
    ContinuousOn (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas)
      (Icc 0 T) :=
  continuousOn_mildSolution ι a hι_dense ha y₀
    (integrableOn_timeDep hT (2 * L + 1) hF0 hFlip hFmeas
      (timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas))

theorem timeDepMildSolution_eq_mildSolution {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (y₀ : H)
    (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T)))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas t =
      mildSolution ι a hι_dense ha y₀
        (fun s ↦ F s (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas s)) t := by
  change mildSolution ι a hι_dense ha y₀
      (fun s ↦ F s (unweightFun hT (2 * L + 1)
        (timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas) s)) t = _
  dsimp only [mildSolution]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have heq := timeDepMildSolution_eq_unweightFun ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  filter_upwards with s hs
  rw [uIoc_of_le ht0] at hs
  have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans htT⟩
  rw [heq hsIcc]

theorem integrableOn_timeDepMildSolution {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (y₀ : H)
    (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun s ↦ F s (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas s))
      (Icc 0 T) := by
  have h1 := integrableOn_timeDep hT (2 * L + 1) hF0 hFlip hFmeas
    (timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas)
  have heq := timeDepMildSolution_eq_unweightFun ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
  exact congrArg (F s) (heq hs).symm

theorem timeDepMildSolution_isWeakParabolicSolution {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (y₀ : H) (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T))) :
    IsWeakParabolicSolution ι a T y₀
      (fun s ↦ F s (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas s))
      (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas) := by
  have hweak := mildSolution_isWeakParabolicSolution ι a hι_dense ha hT y₀
    (integrableOn_timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas)
  have heq : EqOn
      (mildSolution ι a hι_dense ha y₀ (fun s ↦
        F s (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas s)))
      (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas) (Icc 0 T) :=
    fun t ht ↦ (timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT hL y₀ F
      hF0 hFlip hFmeas ht.1 ht.2).symm
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  · simpa only [heq (left_mem_Icc.mpr hT)] using hweak.2.1
  · intro t ht v₀ w₀ hw
    have hspec := hweak.2.2 t ht v₀ w₀ hw
    rw [heq ht] at hspec
    rw [← hspec]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le ht.1] at hs
    rw [heq ⟨hs.1.le, hs.2.trans ht.2⟩]

theorem eqOn_timeDepMildSolution {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (y₀ : H)
    (F : ℝ → H → H)
    (hF0 : IntegrableOn (fun s ↦ F s 0) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    (hFmeas : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 T)))
    {y : ℝ → H} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mild : ∀ t ∈ Icc 0 T,
      y t = mildSolution ι a hι_dense ha y₀ (fun s ↦ F s (y s)) t) :
    EqOn y (timeDepMildSolution ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas) (Icc 0 T) := by
  let : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  let lam := 2 * L + 1
  let w : Icc 0 T →ᵇ H := BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Icc 0 T ↦ Real.exp (-lam * t.1) • y t.1,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (continuousOn_iff_continuous_domRestrict.mp hy_cont)⟩
  let Φ := weightedTimeDepMap ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  let hc := weightedTimeDepMap_contracting ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  have hfix : Φ w = w := by
    ext t
    change Real.exp (-lam * t.1) • mildSolution ι a hι_dense ha y₀
        (fun s ↦ F s (unweightFun hT lam w s)) t.1 = Real.exp (-lam * t.1) • y t.1
    rw [hy_mild t.1 t.2]
    congr 1
    dsimp only [mildSolution]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le t.2.1] at hs
    have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hunw : unweightFun hT lam w s = y s := by
      simp only [unweightFun, projIcc_of_mem hT hsIcc]
      change Real.exp (lam * s) • (Real.exp (-lam * s) • y s) = y s
      rw [← mul_smul, ← Real.exp_add]
      simp
    rw [hunw]
  have hw_eq : w = timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas :=
    hc.fixedPoint_unique hfix
  have heq := timeDepMildSolution_eq_unweightFun ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas
  intro t ht
  rw [heq ht]
  have hpt : w ⟨t, ht⟩ = timeDepFixedPoint ι a hι_dense ha hT hL y₀ F hF0 hFlip hFmeas ⟨t, ht⟩ :=
    congrFun (congrArg DFunLike.coe hw_eq) ⟨t, ht⟩
  simp only [unweightFun, projIcc_of_mem hT ht]
  rw [← hpt]
  change y t = Real.exp (lam * t) • (Real.exp (-lam * t) • y t)
  rw [← mul_smul, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_smul]

theorem timeDepMildSolution_stability {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (y₀₁ y₀₂ : H) {F₁ F₂ : ℝ → H → H}
    (hF0₁ : IntegrableOn (fun s ↦ F₁ s 0) (Icc 0 T))
    (hFlip₁ : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F₁ s x - F₁ s y‖ ≤ L * ‖x - y‖)
    (hFmeas₁ : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F₁ s (u s)) (volume.restrict (Icc 0 T)))
    (hF0₂ : IntegrableOn (fun s ↦ F₂ s 0) (Icc 0 T))
    (hFlip₂ : ∀ s ∈ Icc 0 T, ∀ x y : H, ‖F₂ s x - F₂ s y‖ ≤ L * ‖x - y‖)
    (hFmeas₂ : ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ F₂ s (u s)) (volume.restrict (Icc 0 T)))
    {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ‖y₀₁ - y₀₂‖ +
        ∫ s in (0 : ℝ)..t, ‖F₁ s (timeDepMildSolution ι a hι_dense ha hT hL y₀₂ F₂
          hF0₂ hFlip₂ hFmeas₂ s) -
        F₂ s (timeDepMildSolution ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂ s)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖timeDepMildSolution ι a hι_dense ha hT hL y₀₁ F₁ hF0₁ hFlip₁ hFmeas₁ t -
        timeDepMildSolution ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂ t‖ ≤
      2 * Real.exp ((2 * L + 1) * t) * C := by
  let : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  let lam := 2 * L + 1
  let Φ₁ := weightedTimeDepMap ι a hι_dense ha hT hL y₀₁ F₁ hF0₁ hFlip₁ hFmeas₁
  let hc₁ := weightedTimeDepMap_contracting ι a hι_dense ha hT hL y₀₁ F₁ hF0₁ hFlip₁ hFmeas₁
  let Φ₂ := weightedTimeDepMap ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂
  let hc₂ := weightedTimeDepMap_contracting ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂
  let z₁ := timeDepFixedPoint ι a hι_dense ha hT hL y₀₁ F₁ hF0₁ hFlip₁ hFmeas₁
  let z₂ := timeDepFixedPoint ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂
  have heq₁ := timeDepMildSolution_eq_unweightFun ι a hι_dense ha hT hL y₀₁ F₁ hF0₁ hFlip₁ hFmeas₁
  have heq₂ := timeDepMildSolution_eq_unweightFun ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂
  have hC0 : 0 ≤ C := (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hT
    fun _ _ ↦ norm_nonneg _)).trans (hC T (right_mem_Icc.mpr hT))
  have hdiff : dist (Φ₁ z₂) (Φ₂ z₂) ≤ C := by
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le hC0]
    intro s
    have hs0 := s.2.1
    have hsT := s.2.2
    have h1 := integrableOn_timeDep hT lam hF0₁ hFlip₁ hFmeas₁ z₂
    have h2 := integrableOn_timeDep hT lam hF0₂ hFlip₂ hFmeas₂ z₂
    have hstab := mildSolution_stability ι a hι_dense ha y₀₁ y₀₂ hs0 hsT h1 h2
    change ‖Real.exp (-lam * s.1) • mildSolution ι a hι_dense ha y₀₁ _ s.1 -
        Real.exp (-lam * s.1) • mildSolution ι a hι_dense ha y₀₂ _ s.1‖ ≤ C
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (-lam * s.1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by dsimp [lam]; linarith) hs0)
    have hint_eq : ∫ r in (0 : ℝ)..s.1,
          ‖F₁ r (unweightFun hT lam z₂ r) - F₂ r (unweightFun hT lam z₂ r)‖ =
        ∫ r in (0 : ℝ)..s.1,
          ‖F₁ r (timeDepMildSolution ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂ r) -
            F₂ r (timeDepMildSolution ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂ r)‖ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with r hr
      rw [uIoc_of_le hs0] at hr
      rw [heq₂ ⟨hr.1.le, hr.2.trans hsT⟩]
    calc Real.exp (-lam * s.1) *
          ‖mildSolution ι a hι_dense ha y₀₁ _ s.1 - mildSolution ι a hι_dense ha y₀₂ _ s.1‖
        ≤ 1 * ‖mildSolution ι a hι_dense ha y₀₁ _ s.1 - mildSolution ι a hι_dense ha y₀₂ _ s.1‖ :=
          mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ ≤ ‖y₀₁ - y₀₂‖ + ∫ r in (0 : ℝ)..s.1,
            ‖F₁ r (unweightFun hT lam z₂ r) - F₂ r (unweightFun hT lam z₂ r)‖ := by
          rw [one_mul]; exact hstab
      _ = ‖y₀₁ - y₀₂‖ + ∫ r in (0 : ℝ)..s.1,
            ‖F₁ r (timeDepMildSolution ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂ r) -
              F₂ r (timeDepMildSolution ι a hι_dense ha hT hL y₀₂ F₂ hF0₂ hFlip₂ hFmeas₂ r)‖ := by
          rw [hint_eq]
      _ ≤ C := hC s.1 s.2
  have hz_dist : dist z₁ z₂ ≤ 2 * C := by
    have hle := hc₁.dist_le_of_fixedPoint z₂ hc₁.fixedPoint_isFixedPt
    have hfix2 : Φ₂ z₂ = z₂ := hc₂.fixedPoint_isFixedPt
    rw [dist_comm z₁ z₂]
    calc dist z₂ z₁ ≤ dist z₂ (Φ₁ z₂) / (1 - ((1 / 2 : ℝ≥0) : ℝ)) := hle
      _ = 2 * dist (Φ₁ z₂) (Φ₂ z₂) := by
          have h12 : (1 - ((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
          rw [h12, div_div_eq_mul_div, div_one, mul_comm, dist_comm z₂ (Φ₁ z₂)]
          exact congrArg (fun x ↦ 2 * dist (Φ₁ z₂) x) hfix2.symm
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left hdiff (by norm_num)
  rw [heq₁ ht, heq₂ ht]
  have hpt := norm_unweightFun_sub_le hT lam z₁ z₂ ht
  calc ‖unweightFun hT lam z₁ t - unweightFun hT lam z₂ t‖
      ≤ Real.exp (lam * t) * ‖z₁ - z₂‖ := hpt
    _ ≤ Real.exp (lam * t) * (2 * C) :=
        mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz_dist) (Real.exp_pos _).le
    _ = 2 * Real.exp ((2 * L + 1) * t) * C := by dsimp [lam]; ring

end TimeDepWeightedFixedPoint

section SemilinearEvolution

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
  (hι_dense : DenseRange ι) (ha : IsCoercive a)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
lemma forcingSub_integrable {T : ℝ} {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T))
    {N : H → H} : IntegrableOn (fun s ↦ g s - N 0) (Icc 0 T) :=
  hg.sub (continuousOn_const.integrableOn_Icc)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
lemma forcingSub_lip {T : ℝ} {L : ℝ≥0} {g : ℝ → H} {N : H → H} (hN : LipschitzWith L N) :
    ∀ s ∈ Icc 0 T, ∀ x y : H, ‖(g s - N x) - (g s - N y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
  intro s _ x y
  rw [show (g s - N x) - (g s - N y) = N y - N x by abel]
  have h := hN.dist_le_mul y x
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at h
  exact h

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
lemma forcingSub_meas {T : ℝ} {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T))
    {N : H → H} (hN : Continuous N) :
    ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ g s - N (u s)) (volume.restrict (Icc 0 T)) :=
  fun _ hu ↦ hg.aestronglyMeasurable.sub (hN.comp hu).aestronglyMeasurable

/-- Unique global-in-time mild solution on `[0, T]` to the semilinear parabolic equation
`y' + A y + N(y) = g`, `y(0) = y₀`. -/
def semilinearMildSolution {T : ℝ} (hT : 0 ≤ T) (y₀ : H) {g : ℝ → H}
    (hg : IntegrableOn g (Icc 0 T)) {L : ℝ≥0} {N : H → H} (hN : LipschitzWith L N) (t : ℝ) : H :=
  timeDepMildSolution ι a hι_dense ha hT L.2 y₀ (fun s x ↦ g s - N x)
    (forcingSub_integrable hg) (forcingSub_lip hN) (forcingSub_meas hg hN.continuous) t

/-- **Semilinear parabolic state well-posedness**: `semilinearMildSolution` is continuous on
`[0, T]` and solves the weak variational semilinear parabolic PDE
`y' + A y = g - N(y)`, `y(0) = y₀`. -/
@[main_result, folklore]
theorem semilinearMildSolution_isWeakParabolicSolution {T : ℝ} (hT : 0 ≤ T) (y₀ : H)
    {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T)) {L : ℝ≥0} {N : H → H}
    (hN : LipschitzWith L N) :
    IsWeakParabolicSolution ι a T y₀
      (fun s ↦ g s - N (semilinearMildSolution ι a hι_dense ha hT y₀ hg hN s))
      (semilinearMildSolution ι a hι_dense ha hT y₀ hg hN) :=
  timeDepMildSolution_isWeakParabolicSolution ι a hι_dense ha hT L.2 y₀ _
    (forcingSub_integrable hg) (forcingSub_lip hN) (forcingSub_meas hg hN.continuous)

/-- **Uniqueness of continuous mild semilinear parabolic solutions** on `[0, T]`. -/
@[main_result, folklore]
theorem semilinearMildSolution_unique {T : ℝ} (hT : 0 ≤ T) (y₀ : H)
    {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T)) {L : ℝ≥0} {N : H → H}
    (hN : LipschitzWith L N) {y : ℝ → H} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mild : ∀ t ∈ Icc 0 T,
      y t = mildSolution ι a hι_dense ha y₀ (fun s ↦ g s - N (y s)) t) :
    EqOn y (semilinearMildSolution ι a hι_dense ha hT y₀ hg hN) (Icc 0 T) :=
  eqOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
    (forcingSub_integrable hg) (forcingSub_lip hN) (forcingSub_meas hg hN.continuous)
    hy_cont hy_mild

/-- **Global stability of semilinear parabolic states** wrt initial data and forcing. -/
theorem semilinearMildSolution_stability {T : ℝ} (hT : 0 ≤ T) (y₀₁ y₀₂ : H)
    {g₁ g₂ : ℝ → H} (hg₁ : IntegrableOn g₁ (Icc 0 T)) (hg₂ : IntegrableOn g₂ (Icc 0 T))
    {L : ℝ≥0} {N : H → H} (hN : LipschitzWith L N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖semilinearMildSolution ι a hι_dense ha hT y₀₁ hg₁ hN t -
        semilinearMildSolution ι a hι_dense ha hT y₀₂ hg₂ hN t‖ ≤
      2 * Real.exp ((2 * (L : ℝ) + 1) * t) *
        (‖y₀₁ - y₀₂‖ + ∫ s in (0 : ℝ)..T, ‖g₁ s - g₂ s‖) := by
  refine timeDepMildSolution_stability ι a hι_dense ha hT L.2 y₀₁ y₀₂
    (forcingSub_integrable hg₁) (forcingSub_lip hN) (forcingSub_meas hg₁ hN.continuous)
    (forcingSub_integrable hg₂) (forcingSub_lip hN) (forcingSub_meas hg₂ hN.continuous)
    (fun s hs ↦ ?_) ht
  have hi : IntervalIntegrable (fun r ↦ ‖g₁ r - g₂ r‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hg₁.sub hg₂).norm
  have hmono : ∫ r in (0 : ℝ)..s, ‖g₁ r - g₂ r‖ ≤ ∫ r in (0 : ℝ)..T, ‖g₁ r - g₂ r‖ :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hi
  have heq : ∫ r in (0 : ℝ)..s,
      ‖(g₁ r - N (timeDepMildSolution ι a hι_dense ha hT L.2 y₀₂ (fun s x ↦ g₂ s - N x)
          (forcingSub_integrable hg₂) (forcingSub_lip hN) (forcingSub_meas hg₂ hN.continuous) r)) -
        (g₂ r - N (timeDepMildSolution ι a hι_dense ha hT L.2 y₀₂ (fun s x ↦ g₂ s - N x)
          (forcingSub_integrable hg₂) (forcingSub_lip hN) (forcingSub_meas hg₂ hN.continuous) r))‖ =
      ∫ r in (0 : ℝ)..s, ‖g₁ r - g₂ r‖ := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [show (g₁ r - N _) - (g₂ r - N _) = g₁ r - g₂ r by abel]
  rw [heq]
  exact add_le_add le_rfl hmono

section DifferentiabilityAndAdjoint

omit [CompleteSpace H] in
lemma linForcing_integrable {T : ℝ} {h : ℝ → H} (hh : IntegrableOn h (Icc 0 T))
    (DN : ℝ → H →L[ℝ] H) : IntegrableOn (fun s ↦ h s - DN s 0) (Icc 0 T) := by
  simpa only [map_zero, sub_zero] using hh

omit [CompleteSpace H] in
lemma linForcing_lip {T L : ℝ} {h : ℝ → H} (DN : ℝ → H →L[ℝ] H)
    (hDN : ∀ s ∈ Icc 0 T, ‖DN s‖ ≤ L) :
    ∀ s ∈ Icc 0 T, ∀ x y : H, ‖(h s - DN s x) - (h s - DN s y)‖ ≤ L * ‖x - y‖ := by
  intro s hs x y
  rw [show (h s - DN s x) - (h s - DN s y) = -(DN s (x - y)) by rw [map_sub]; abel, norm_neg]
  exact (DN s).le_opNorm (x - y) |>.trans (mul_le_mul_of_nonneg_right (hDN s hs) (norm_nonneg _))

omit [CompleteSpace H] in
lemma linForcing_meas {T : ℝ} {h : ℝ → H} (hh : IntegrableOn h (Icc 0 T))
    (DN : ℝ → H →L[ℝ] H) (hDN_cont : ContinuousOn DN (Icc 0 T)) :
    ∀ u : ℝ → H, Continuous u →
      AEStronglyMeasurable (fun s ↦ h s - DN s (u s)) (volume.restrict (Icc 0 T)) := by
  intro u hu
  have hc : ContinuousOn (fun s ↦ DN s (u s)) (Icc 0 T) :=
    hDN_cont.clm_apply hu.continuousOn
  exact hh.aestronglyMeasurable.sub (hc.aestronglyMeasurable measurableSet_Icc)

/-- Linearized forward parabolic sensitivity `w' + A w + DN(s) w = h`, `w(0) = 0`. -/
def linearizedParabolic {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (DN : ℝ → H →L[ℝ] H)
    (hDN : ∀ s ∈ Icc 0 T, ‖DN s‖ ≤ L) (hDN_cont : ContinuousOn DN (Icc 0 T))
    {h : ℝ → H} (hh : IntegrableOn h (Icc 0 T)) (t : ℝ) : H :=
  timeDepMildSolution ι a hι_dense ha hT hL 0 (fun s w ↦ h s - DN s w)
    (linForcing_integrable hh DN) (linForcing_lip DN hDN) (linForcing_meas hh DN hDN_cont) t

theorem linearizedParabolic_eqOn_add {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (DN : ℝ → H →L[ℝ] H)
    (hDN : ∀ s ∈ Icc 0 T, ‖DN s‖ ≤ L) (hDN_cont : ContinuousOn DN (Icc 0 T))
    {h₁ h₂ : ℝ → H} (hh₁ : IntegrableOn h₁ (Icc 0 T)) (hh₂ : IntegrableOn h₂ (Icc 0 T)) :
    EqOn (linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont (hh₁.add hh₂))
      (fun t ↦ linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh₁ t +
        linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh₂ t) (Icc 0 T) := by
  let w₁ := linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh₁
  let w₂ := linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh₂
  have hc₁ := continuousOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh₁ DN) (linForcing_lip DN hDN) (linForcing_meas hh₁ DN hDN_cont)
  have hc₂ := continuousOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh₂ DN) (linForcing_lip DN hDN) (linForcing_meas hh₂ DN hDN_cont)
  refine (eqOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable (hh₁.add hh₂) DN) (linForcing_lip DN hDN)
    (linForcing_meas (hh₁.add hh₂) DN hDN_cont) (hc₁.add hc₂) fun t ht ↦ ?_).symm
  have hi₁ := integrableOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh₁ DN) (linForcing_lip DN hDN) (linForcing_meas hh₁ DN hDN_cont)
  have hi₂ := integrableOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh₂ DN) (linForcing_lip DN hDN) (linForcing_meas hh₂ DN hDN_cont)
  have hm₁ := timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh₁ DN) (linForcing_lip DN hDN) (linForcing_meas hh₁ DN hDN_cont)
    ht.1 ht.2
  have hm₂ := timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh₂ DN) (linForcing_lip DN hDN) (linForcing_meas hh₂ DN hDN_cont)
    ht.1 ht.2
  have hadd := mildSolution_add ι a hι_dense ha 0 0 _ _ ht.1 ht.2 hi₁ hi₂
  rw [add_zero] at hadd
  change w₁ t + w₂ t = _
  dsimp only [w₁, w₂, linearizedParabolic]
  rw [hm₁, hm₂, ← hadd]
  dsimp only [mildSolution]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  simp only [Pi.add_apply, map_add]
  abel

theorem linearizedParabolic_eqOn_smul {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (DN : ℝ → H →L[ℝ] H)
    (hDN : ∀ s ∈ Icc 0 T, ‖DN s‖ ≤ L) (hDN_cont : ContinuousOn DN (Icc 0 T))
    (c : ℝ) {h : ℝ → H} (hh : IntegrableOn h (Icc 0 T)) :
    EqOn (linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont
        (show Integrable (c • h) (volume.restrict (Icc 0 T)) from hh.smul c))
      (fun t ↦ c • linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh t) (Icc 0 T) := by
  let w := linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh
  have hch : IntegrableOn (c • h) (Icc 0 T) := hh.smul c
  have hc := continuousOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh DN) (linForcing_lip DN hDN) (linForcing_meas hh DN hDN_cont)
  refine (eqOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hch DN) (linForcing_lip DN hDN)
    (linForcing_meas hch DN hDN_cont) (continuousOn_const.smul hc) fun t ht ↦ ?_).symm
  have hm := timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT hL 0 _
    (linForcing_integrable hh DN) (linForcing_lip DN hDN) (linForcing_meas hh DN hDN_cont)
    ht.1 ht.2
  have hsm := mildSolution_smul ι a hι_dense ha c 0 (fun s ↦ h s - DN s (w s)) t
  rw [smul_zero] at hsm
  change c • w t = _
  dsimp only [w, linearizedParabolic] at hsm ⊢
  rw [hm, ← hsm]
  dsimp only [mildSolution]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  simp only [Pi.smul_apply, smul_sub]
  exact congrArg (c • h s - ·) (map_smul (DN s) c _).symm

theorem linearizedParabolic_norm_le {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (DN : ℝ → H →L[ℝ] H)
    (hDN : ∀ s ∈ Icc 0 T, ‖DN s‖ ≤ L) (hDN_cont : ContinuousOn DN (Icc 0 T))
    {h : ℝ → H} (hh : IntegrableOn h (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh t‖ ≤
      2 * Real.exp ((2 * L + 1) * t) * ∫ s in (0 : ℝ)..T, ‖h s‖ := by
  have hz_int : IntegrableOn (0 : ℝ → H) (Icc 0 T) := integrableOn_zero
  have hzero : EqOn (fun _ : ℝ ↦ (0 : H))
      (timeDepMildSolution ι a hι_dense ha hT hL 0 (fun s w ↦ (0 : ℝ → H) s - DN s w)
        (linForcing_integrable hz_int DN) (linForcing_lip DN hDN)
        (linForcing_meas hz_int DN hDN_cont)) (Icc 0 T) :=
    eqOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
      (linForcing_integrable hz_int DN) (linForcing_lip DN hDN)
      (linForcing_meas hz_int DN hDN_cont) continuousOn_const
      fun s _ ↦ by simp [mildSolution]
  have hstab := timeDepMildSolution_stability ι a hι_dense ha hT hL 0 0
    (linForcing_integrable hh DN) (linForcing_lip DN hDN) (linForcing_meas hh DN hDN_cont)
    (linForcing_integrable hz_int DN) (linForcing_lip DN hDN)
    (linForcing_meas hz_int DN hDN_cont) (C := ∫ s in (0 : ℝ)..T, ‖h s‖) (fun s hs ↦ ?_) ht
  · rw [← hzero ht, sub_zero] at hstab
    exact hstab
  · rw [sub_self, norm_zero, zero_add]
    have hcongr : ∫ r in (0 : ℝ)..s,
          ‖(h r - DN r (timeDepMildSolution ι a hι_dense ha hT hL 0 _
              (linForcing_integrable hz_int DN) (linForcing_lip DN hDN)
              (linForcing_meas hz_int DN hDN_cont) r)) -
            ((0 : ℝ → H) r - DN r (timeDepMildSolution ι a hι_dense ha hT hL 0 _
              (linForcing_integrable hz_int DN) (linForcing_lip DN hDN)
              (linForcing_meas hz_int DN hDN_cont) r))‖ =
        ∫ r in (0 : ℝ)..s, ‖h r‖ := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [show (h r - DN r _) - ((0 : ℝ → H) r - DN r _) = h r by simp]
    rw [hcongr]
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hh.norm)

/-- Backward semilinear adjoint `p' - A^* p - DN(s)^* p = -r`, `p(T) = p_T`,
realized via time reversal `τ ↦ T - τ` and the transposed coercive form `a.flip`. -/
def semilinearBackwardAdjoint {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (DN : ℝ → H →L[ℝ] H)
    (hDN : ∀ s ∈ Icc 0 T, ‖DN s‖ ≤ L) (hDN_cont : ContinuousOn DN (Icc 0 T))
    (pT : H) {r : ℝ → H} (hr : IntegrableOn r (Icc 0 T)) (t : ℝ) : H :=
  let DNrev : ℝ → H →L[ℝ] H := fun τ ↦ (DN (T - τ)).adjoint
  have hDNrev_norm : ∀ τ ∈ Icc 0 T, ‖DNrev τ‖ ≤ L := fun τ hτ ↦ by
    dsimp only [DNrev]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hDN (T - τ) ⟨sub_nonneg.mpr hτ.2, sub_le_self T hτ.1⟩
  have hDNrev_cont : ContinuousOn DNrev (Icc 0 T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hDN_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.2, sub_le_self T hτ.1⟩)
  have hr_rev : IntegrableOn (fun τ ↦ r (T - τ)) (Icc 0 T) := by
    have heqv := (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr).comp_sub_left T).symm
    rw [sub_self, sub_zero] at heqv
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp heqv
  timeDepMildSolution ι a.flip hι_dense (isCoercive_flip a ha) hT hL pT
    (fun τ p ↦ r (T - τ) - DNrev τ p)
    (linForcing_integrable hr_rev DNrev) (linForcing_lip DNrev hDNrev_norm)
    (linForcing_meas hr_rev DNrev hDNrev_cont) (T - t)

/-- **Space–time duality between linearized semilinear parabolic sensitivity and its
backward adjoint**:
`⟪p_T, w(T)⟫ + ∫₀ᵀ ⟪r(t), w(t)⟫ dt = ∫₀ᵀ ⟪p(t), h(t)⟫ dt`. -/
@[main_result, folklore]
theorem semilinear_linearized_adjoint_duality {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (DN : ℝ → H →L[ℝ] H) (hDN : ∀ s ∈ Icc 0 T, ‖DN s‖ ≤ L)
    (hDN_cont : ContinuousOn DN (Icc 0 T)) (pT : H) {h r : ℝ → H}
    (hh : IntegrableOn h (Icc 0 T)) (hr : IntegrableOn r (Icc 0 T)) :
    ⟪pT, linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh T⟫_ℝ +
        ∫ t in (0 : ℝ)..T,
          ⟪r t, linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh t⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪semilinearBackwardAdjoint ι a hι_dense ha hT hL DN hDN hDN_cont pT hr t, h t⟫_ℝ := by
  let w := linearizedParabolic ι a hι_dense ha hT hL DN hDN hDN_cont hh
  let p := semilinearBackwardAdjoint ι a hι_dense ha hT hL DN hDN hDN_cont pT hr
  let DNrev : ℝ → H →L[ℝ] H := fun τ ↦ (DN (T - τ)).adjoint
  have hDNrev_norm : ∀ τ ∈ Icc 0 T, ‖DNrev τ‖ ≤ L := fun τ hτ ↦ by
    dsimp only [DNrev]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hDN (T - τ) ⟨sub_nonneg.mpr hτ.2, sub_le_self T hτ.1⟩
  have hDNrev_cont : ContinuousOn DNrev (Icc 0 T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hDN_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.2, sub_le_self T hτ.1⟩)
  have hr_rev : IntegrableOn (fun τ ↦ r (T - τ)) (Icc 0 T) := by
    have heqv := (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr).comp_sub_left T).symm
    rw [sub_self, sub_zero] at heqv
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp heqv
  let q := timeDepMildSolution ι a.flip hι_dense (isCoercive_flip a ha) hT hL pT
    (fun τ x ↦ r (T - τ) - DNrev τ x)
    (linForcing_integrable hr_rev DNrev) (linForcing_lip DNrev hDNrev_norm)
    (linForcing_meas hr_rev DNrev hDNrev_cont)
  have hw_int : IntegrableOn (fun s ↦ h s - DN s (w s)) (Icc 0 T) :=
    integrableOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
      (linForcing_integrable hh DN) (linForcing_lip DN hDN) (linForcing_meas hh DN hDN_cont)
  have hq_int_rev : IntegrableOn (fun τ ↦ r (T - τ) - DNrev τ (q τ)) (Icc 0 T) :=
    integrableOn_timeDepMildSolution ι a.flip hι_dense (isCoercive_flip a ha) hT hL pT _
      (linForcing_integrable hr_rev DNrev) (linForcing_lip DNrev hDNrev_norm)
      (linForcing_meas hr_rev DNrev hDNrev_cont)
  have hp_int : IntegrableOn (fun s ↦ r s - (DN s).adjoint (p s)) (Icc 0 T) := by
    have heqv :=
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hq_int_rev).comp_sub_left T).symm
    rw [sub_self, sub_zero] at heqv
    have heqv2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp heqv
    exact heqv2.congr_fun (fun s _ ↦ by
      dsimp only [DNrev, p, q, semilinearBackwardAdjoint]
      rw [sub_sub_cancel]) measurableSet_Icc
  have hw_mild : EqOn w (mildSolution ι a hι_dense ha 0 (fun s ↦ h s - DN s (w s))) (Icc 0 T) :=
    fun t ht ↦ timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT hL 0 _
      (linForcing_integrable hh DN) (linForcing_lip DN hDN) (linForcing_meas hh DN hDN_cont)
      ht.1 ht.2
  have hp_back : EqOn p
      (backwardAdjoint ι a hι_dense ha T pT (fun s ↦ r s - (DN s).adjoint (p s))) (Icc 0 T) := by
    intro t ht
    rw [backwardAdjoint_eq_mildSolution_reverse]
    have ht_rev : T - t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
    change q (T - t) = mildSolution ι a.flip hι_dense (isCoercive_flip a ha) pT _ (T - t)
    dsimp only [q]
    rw [timeDepMildSolution_eq_mildSolution ι a.flip hι_dense (isCoercive_flip a ha) hT hL pT _
      (linForcing_integrable hr_rev DNrev) (linForcing_lip DNrev hDNrev_norm)
      (linForcing_meas hr_rev DNrev hDNrev_cont) ht_rev.1 ht_rev.2]
    dsimp only [mildSolution]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [DNrev, p, semilinearBackwardAdjoint, sub_sub_cancel]
  have hdual := parabolic_state_adjoint_duality ι a hι_dense ha hT 0 pT hw_int hp_int
  rw [inner_zero_right, sub_zero, ← hw_mild (right_mem_Icc.mpr hT)] at hdual
  have hlhs_int : ∫ t in (0 : ℝ)..T,
        ⟪r t - (DN t).adjoint (p t),
          mildSolution ι a hι_dense ha 0 (fun s ↦ h s - DN s (w s)) t⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪r t - (DN t).adjoint (p t), w t⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le hT] at ht
    rw [hw_mild ⟨ht.1.le, ht.2⟩]
  have hrhs_int : ∫ t in (0 : ℝ)..T,
        ⟪backwardAdjoint ι a hι_dense ha T pT (fun s ↦ r s - (DN s).adjoint (p s)) t,
          h t - DN t (w t)⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪p t, h t - DN t (w t)⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le hT] at ht
    rw [hp_back ⟨ht.1.le, ht.2⟩]
  rw [hlhs_int, hrhs_int] at hdual
  have hwc : ContinuousOn w (Icc 0 T) :=
    continuousOn_timeDepMildSolution ι a hι_dense ha hT hL 0 _
      (linForcing_integrable hh DN) (linForcing_lip DN hDN) (linForcing_meas hh DN hDN_cont)
  have hpc : ContinuousOn p (Icc 0 T) := by
    have hqc := continuousOn_timeDepMildSolution ι a.flip hι_dense (isCoercive_flip a ha) hT hL pT
      (fun τ x ↦ r (T - τ) - DNrev τ x)
      (linForcing_integrable hr_rev DNrev) (linForcing_lip DNrev hDNrev_norm)
      (linForcing_meas hr_rev DNrev hDNrev_cont)
    exact hqc.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hi_rw : IntervalIntegrable (fun t ↦ ⟪r t, w t⟫_ℝ) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
    obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
    refine (hr.norm.mul_const Cw).mono'
      (hr.aestronglyMeasurable.inner (hwc.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hCw t ht) (norm_nonneg _))
  have hi_ph : IntervalIntegrable (fun t ↦ ⟪p t, h t⟫_ℝ) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
    obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
    refine (hh.norm.mul_const Cp).mono'
      ((hpc.aestronglyMeasurable measurableSet_Icc).inner hh.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [real_inner_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hCp t ht) (norm_nonneg _))
  have hcont_adj : ContinuousOn (fun t ↦ ⟪(DN t).adjoint (p t), w t⟫_ℝ) (Icc 0 T) :=
    ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hDN_cont).clm_apply hpc).inner hwc
  have hi_adj : IntervalIntegrable (fun t ↦ ⟪(DN t).adjoint (p t), w t⟫_ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hcont_adj.integrableOn_Icc
  have h_adj_eq : ∫ t in (0 : ℝ)..T, ⟪(DN t).adjoint (p t), w t⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪p t, DN t (w t)⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ ContinuousLinearMap.adjoint_inner_left _ _ _
  have h1 : ∫ t in (0 : ℝ)..T, ⟪r t - (DN t).adjoint (p t), w t⟫_ℝ =
      (∫ t in (0 : ℝ)..T, ⟪r t, w t⟫_ℝ) - ∫ t in (0 : ℝ)..T, ⟪(DN t).adjoint (p t), w t⟫_ℝ := by
    rw [← intervalIntegral.integral_sub hi_rw hi_adj]
    refine intervalIntegral.integral_congr fun t _ ↦ inner_sub_left _ _ _
  have h2 : ∫ t in (0 : ℝ)..T, ⟪p t, h t - DN t (w t)⟫_ℝ =
      (∫ t in (0 : ℝ)..T, ⟪p t, h t⟫_ℝ) - ∫ t in (0 : ℝ)..T, ⟪p t, DN t (w t)⟫_ℝ := by
    have hi_pDN : IntervalIntegrable (fun t ↦ ⟪p t, DN t (w t)⟫_ℝ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        ((hpc.inner (hDN_cont.clm_apply hwc)).integrableOn_Icc)
    rw [← intervalIntegral.integral_sub hi_ph hi_pDN]
    refine intervalIntegral.integral_congr fun t _ ↦ inner_sub_right _ _ _
  rw [h1, h2, h_adj_eq] at hdual
  linarith

section FrechetDerivative

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {T : ℝ} (hT : 0 ≤ T) (y₀ : H)
  (B : U →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T))) (f : Lp H 2 (volume.restrict (Icc 0 T)))
  {L : ℝ≥0} {N : H → H} (hN : LipschitzWith L N)
  (DN : H → H →L[ℝ] H) (hDN_cont : Continuous DN) (hDN_bound : ∀ x : H, ‖DN x‖ ≤ (L : ℝ))

/-- Semilinear parabolic state as a continuous path in `Icc 0 T →ᵇ H`. -/
def semilinearStateBCF (u : U) : Icc 0 T →ᵇ H :=
  let : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Icc 0 T ↦ semilinearMildSolution ι a hι_dense ha hT y₀
        (integrableOn_of_lp (B u + f)) hN t.1,
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
          (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
          (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous))⟩

/-- Linearized sensitivity of `semilinearStateBCF` in `U →L[ℝ] (Icc 0 T →ᵇ H)`. -/
def semilinearStateDeriv (u : U) : U →L[ℝ] (Icc 0 T →ᵇ H) :=
  let : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let y := semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B u + f)) hN
  let DNt : ℝ → H →L[ℝ] H := fun s ↦ DN (y s)
  have hDNt_b : ∀ s ∈ Icc 0 T, ‖DNt s‖ ≤ (L : ℝ) := fun s _ ↦ hDN_bound (y s)
  have hDNt_c : ContinuousOn DNt (Icc 0 T) :=
    hDN_cont.comp_continuousOn (continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
      (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
      (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous))
  LinearMap.mkContinuous
    { toFun := fun h ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun t : Icc 0 T ↦ linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
            (integrableOn_of_lp (B h)) t.1,
          continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
              (linForcing_integrable (integrableOn_of_lp (B h)) DNt)
              (linForcing_lip DNt hDNt_b)
              (linForcing_meas (integrableOn_of_lp (B h)) DNt hDNt_c))⟩
      map_add' := fun h₁ h₂ ↦ by
        ext t
        have heq := linearizedParabolic_eqOn_add ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
          (integrableOn_of_lp (B h₁)) (integrableOn_of_lp (B h₂)) t.2
        have hcongr : linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
              (integrableOn_of_lp (B (h₁ + h₂))) t.1 =
            linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
              ((integrableOn_of_lp (B h₁)).add (integrableOn_of_lp (B h₂))) t.1 := by
          refine (eqOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
            (linForcing_integrable ((integrableOn_of_lp (B h₁)).add
              (integrableOn_of_lp (B h₂))) DNt)
            (linForcing_lip DNt hDNt_b)
            (linForcing_meas ((integrableOn_of_lp (B h₁)).add
              (integrableOn_of_lp (B h₂))) DNt hDNt_c)
            (continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
              (linForcing_integrable (integrableOn_of_lp (B (h₁ + h₂))) DNt)
              (linForcing_lip DNt hDNt_b)
              (linForcing_meas (integrableOn_of_lp (B (h₁ + h₂))) DNt hDNt_c))
            fun s hs ↦ ?_) t.2
          rw [timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT L.2 0 _
            (linForcing_integrable (integrableOn_of_lp (B (h₁ + h₂))) DNt)
            (linForcing_lip DNt hDNt_b)
            (linForcing_meas (integrableOn_of_lp (B (h₁ + h₂))) DNt hDNt_c) hs.1 hs.2]
          dsimp only [mildSolution]
          congr 1
          refine intervalIntegral.integral_congr_ae ?_
          have hadd_lp := Lp.coeFn_add (B h₁) (B h₂)
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
            (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hadd_lp)] with r hr_ae hr
          rw [uIoc_of_le hs.1] at hr
          simp only [map_add, Pi.add_apply, hr_ae hr]
        exact hcongr.trans heq
      map_smul' := fun c h ↦ by
        ext t
        have heq := linearizedParabolic_eqOn_smul ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c c
          (integrableOn_of_lp (B h)) t.2
        have hcongr : linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
              (integrableOn_of_lp (B (c • h))) t.1 =
            linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
              ((integrableOn_of_lp (B h)).smul c) t.1 := by
          refine (eqOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
            (linForcing_integrable ((integrableOn_of_lp (B h)).smul c) DNt)
            (linForcing_lip DNt hDNt_b)
            (linForcing_meas ((integrableOn_of_lp (B h)).smul c) DNt hDNt_c)
            (continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
              (linForcing_integrable (integrableOn_of_lp (B (c • h))) DNt)
              (linForcing_lip DNt hDNt_b)
              (linForcing_meas (integrableOn_of_lp (B (c • h))) DNt hDNt_c))
            fun s hs ↦ ?_) t.2
          rw [timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT L.2 0 _
            (linForcing_integrable (integrableOn_of_lp (B (c • h))) DNt)
            (linForcing_lip DNt hDNt_b)
            (linForcing_meas (integrableOn_of_lp (B (c • h))) DNt hDNt_c) hs.1 hs.2]
          dsimp only [mildSolution]
          congr 1
          refine intervalIntegral.integral_congr_ae ?_
          have hsm_lp := Lp.coeFn_smul c (B h)
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
            (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hsm_lp)] with r hr_ae hr
          rw [uIoc_of_le hs.1] at hr
          simp only [map_smul, Pi.smul_apply, hr_ae hr]
        exact hcongr.trans heq }
    (2 * Real.exp ((2 * (L : ℝ) + 1) * T) * Real.sqrt T * ‖B‖) fun h ↦ by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro t
      have hnb := linearizedParabolic_norm_le ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
        (integrableOn_of_lp (B h)) t.2
      have hexp : Real.exp ((2 * (L : ℝ) + 1) * t.1) ≤ Real.exp ((2 * (L : ℝ) + 1) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 (by positivity))
      have hint : ∫ s in (0 : ℝ)..T, ‖(B h : ℝ → H) s‖ ≤ Real.sqrt T * ‖B‖ * ‖h‖ := by
        rw [mul_assoc]
        exact (norm_integral_lp_le hT (B h)).trans
          (mul_le_mul_of_nonneg_left (B.le_opNorm h) (Real.sqrt_nonneg T))
      calc ‖linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
              (integrableOn_of_lp (B h)) t.1‖
          ≤ 2 * Real.exp ((2 * (L : ℝ) + 1) * t.1) * ∫ s in (0 : ℝ)..T, ‖(B h : ℝ → H) s‖ := hnb
        _ ≤ 2 * Real.exp ((2 * (L : ℝ) + 1) * T) * (Real.sqrt T * ‖B‖ * ‖h‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hint
              (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = 2 * Real.exp ((2 * (L : ℝ) + 1) * T) * Real.sqrt T * ‖B‖ * ‖h‖ := by ring

/-- **Fréchet differentiability of the semilinear parabolic control-to-state map** into
`C([0, T], H)`, with derivative solved by the linearized parabolic equation. -/
@[main_result, folklore]
theorem hasFDerivAt_semilinearStateBCF
    (hN_fderiv : ∀ x : H, HasFDerivAt N (DN x) x) (u : U) :
    HasFDerivAt (semilinearStateBCF ι a hι_dense ha hT y₀ B f hN)
      (semilinearStateDeriv ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let y := semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B u + f)) hN
  let DNt : ℝ → H →L[ℝ] H := fun s ↦ DN (y s)
  have hDNt_b : ∀ s ∈ Icc 0 T, ‖DNt s‖ ≤ (L : ℝ) := fun s _ ↦ hDN_bound (y s)
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
      (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
      (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous)
  have hDNt_c : ContinuousOn DNt (Icc 0 T) := hDN_cont.comp_continuousOn hy_cont
  let C_st := 2 * Real.exp ((2 * (L : ℝ) + 1) * T) * Real.sqrt T * ‖B‖ + 1
  have hC_st : 0 < C_st := by positivity
  let C_rem := 2 * Real.exp ((2 * (L : ℝ) + 1) * T) * (T + 1) * C_st
  have hC_rem : 0 < C_rem := by positivity
  let ε := c / C_rem
  have hε : 0 < ε := div_pos hc hC_rem
  have hK : IsCompact (y '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hy_cont
  have huc : ∃ δ > 0, ∀ s ∈ Icc 0 T, ∀ z : H, ‖z - y s‖ ≤ δ → ‖DN z - DN (y s)‖ ≤ ε := by
    have hcont_unif : ∀ x : H, ∃ ρ > 0, ∀ z : H, dist z x < ρ →
        ‖DN z - DN x‖ ≤ ε / 2 := fun x ↦ by
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hDN_cont.continuousAt (x := x)) (ε / 2)
        (half_pos hε)
      exact ⟨ρ, hρ_pos, fun z hz ↦ (by simpa [dist_eq_norm] using (hρ hz).le)⟩
    choose ρ hρ_pos hρ using hcont_unif
    obtain ⟨t_fin, _, ht_cov⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (ρ x / 2))
      fun x _ ↦ ball_mem_nhds x (half_pos (hρ_pos x))
    by_cases hne : t_fin.Nonempty
    · let δ := t_fin.inf' hne (fun x ↦ ρ x / 2)
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ half_pos (hρ_pos x)
      refine ⟨δ / 2, half_pos hδ, fun s hs z hz ↦ ?_⟩
      obtain ⟨x, hx_mem, hy_ball⟩ := mem_iUnion₂.mp (ht_cov ⟨s, hs, rfl⟩)
      have hdx : dist (y s) x < ρ x / 2 := hy_ball
      have hdz : dist z x < ρ x := by
        calc dist z x ≤ dist z (y s) + dist (y s) x := dist_triangle z (y s) x
          _ ≤ δ / 2 + dist (y s) x := by rw [dist_eq_norm]; linarith [hz]
          _ < ρ x / 2 + ρ x / 2 :=
              add_lt_add_of_le_of_lt ((half_le_self hδ.le).trans (Finset.inf'_le _ hx_mem)) hdx
          _ = ρ x := add_halves _
      calc ‖DN z - DN (y s)‖
          = ‖(DN z - DN x) + (DN x - DN (y s))‖ := by congr 1; abel
        _ ≤ ‖DN z - DN x‖ + ‖DN x - DN (y s)‖ := norm_add_le _ _
        _ = ‖DN z - DN x‖ + ‖DN (y s) - DN x‖ := by rw [norm_sub_rev (DN x) (DN (y s))]
        _ ≤ ε / 2 + ε / 2 := add_le_add (hρ x z hdz)
            (hρ x (y s) (hdx.trans (half_lt_self (hρ_pos x))))
        _ = ε := add_halves ε
    · obtain ⟨x₀, hx₀, _⟩ := mem_iUnion₂.mp (ht_cov ⟨0, left_mem_Icc.mpr hT, rfl⟩)
      exact False.elim (hne ⟨x₀, hx₀⟩)
  rcases huc with ⟨δ, hδ, hδ_spec⟩
  filter_upwards [Metric.ball_mem_nhds (0 : U) (div_pos hδ hC_st)] with h hh_ball
  rw [mem_ball_zero_iff] at hh_ball
  have hnorm_y_diff : ∀ s ∈ Icc 0 T,
      ‖semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B (u + h) + f)) hN s -
          y s‖ ≤ C_st * ‖h‖ := fun s hs ↦ by
    have hstab := semilinearMildSolution_stability ι a hι_dense ha hT y₀ y₀
      (integrableOn_of_lp (B (u + h) + f)) (integrableOn_of_lp (B u + f)) hN hs
    rw [sub_self, norm_zero, zero_add] at hstab
    have hdiff_ae : (fun r ↦ ⇑(B (u + h) + f) r - ⇑(B u + f) r) =ᵐ[
        volume.restrict (Icc 0 T)] ⇑(B h) := by
      filter_upwards [Lp.coeFn_add (B (u + h)) f, Lp.coeFn_add (B u) f,
        Lp.coeFn_add (B u) (B h)] with r hr1 hr2 hr3
      rw [hr1, hr2, Pi.add_apply, Pi.add_apply, map_add, hr3, Pi.add_apply]
      abel
    have hint : ∫ s in (0 : ℝ)..T, ‖⇑(B (u + h) + f) s - ⇑(B u + f) s‖ =
        ∫ s in (0 : ℝ)..T, ‖⇑(B h) s‖ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdiff_ae)] with r hr_ae hr
      rw [uIoc_of_le hT] at hr
      rw [hr_ae hr]
    change ‖semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B (u + h) + f)) hN s -
        y s‖ ≤ _
    rw [hint] at hstab
    have hcs : ∫ r in (0 : ℝ)..T, ‖⇑(B h) r‖ ≤ Real.sqrt T * ‖B‖ * ‖h‖ := by
      rw [mul_assoc]
      exact (norm_integral_lp_le hT (B h)).trans
        (mul_le_mul_of_nonneg_left (B.le_opNorm h) (Real.sqrt_nonneg T))
    have hexp : Real.exp ((2 * (L : ℝ) + 1) * s) ≤ Real.exp ((2 * (L : ℝ) + 1) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    calc ‖semilinearMildSolution ι a hι_dense ha hT y₀
            (integrableOn_of_lp (B (u + h) + f)) hN s - y s‖
        ≤ 2 * Real.exp ((2 * (L : ℝ) + 1) * s) * ∫ r in (0 : ℝ)..T, ‖⇑(B h) r‖ := hstab
      _ ≤ 2 * Real.exp ((2 * (L : ℝ) + 1) * T) * (Real.sqrt T * ‖B‖ * ‖h‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hcs
            (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _) (by positivity)
      _ ≤ C_st * ‖h‖ := by
          dsimp [C_st]; nlinarith [norm_nonneg h]
  have hrem_pt : ∀ s ∈ Icc 0 T,
      ‖N (semilinearMildSolution ι a hι_dense ha hT y₀
            (integrableOn_of_lp (B (u + h) + f)) hN s) -
          N (y s) -
          DNt s (semilinearMildSolution ι a hι_dense ha hT y₀
            (integrableOn_of_lp (B (u + h) + f)) hN s - y s)‖ ≤
        ε * C_st * ‖h‖ := by
    intro s hs
    let yh := semilinearMildSolution ι a hι_dense ha hT y₀
      (integrableOn_of_lp (B (u + h) + f)) hN s
    have hdist : ‖yh - y s‖ ≤ δ := by
      have h1 := hnorm_y_diff s hs
      have h2 : C_st * ‖h‖ < δ := (lt_div_iff₀' hC_st).mp hh_ball
      exact h1.trans h2.le
    have hmv : ‖N yh - N (y s) - DN (y s) (yh - y s)‖ ≤ ε * ‖yh - y s‖ := by
      have hd : ∀ z ∈ convexHull ℝ {y s, yh},
          HasFDerivWithinAt (fun x ↦ N x - DN (y s) x) (DN z - DN (y s))
            (convexHull ℝ {y s, yh}) z := fun z _ ↦
        ((hN_fderiv z).sub (DN (y s)).hasFDerivAt).hasFDerivWithinAt
      have hbound : ∀ z ∈ convexHull ℝ {y s, yh}, ‖DN z - DN (y s)‖ ≤ ε := by
        intro z hz
        have hsub : convexHull ℝ {y s, yh} ⊆ closedBall (y s) δ :=
          convexHull_min (fun w hw ↦ by
            rcases hw with rfl | rfl
            · exact mem_closedBall_self hδ.le
            · simpa [mem_closedBall, dist_eq_norm] using hdist) (convex_closedBall (y s) δ)
        exact hδ_spec s hs z (by simpa [mem_closedBall, dist_eq_norm] using hsub hz)
      have hres := (convex_convexHull ℝ {y s, yh}).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hd hbound (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ rfl))
      have hdiff_eq : (N yh - DN (y s) yh) - (N (y s) - DN (y s) (y s)) =
          N yh - N (y s) - DN (y s) (yh - y s) := by
        rw [map_sub]
        abel
      rwa [hdiff_eq] at hres
    calc ‖N yh - N (y s) - DNt s (yh - y s)‖
        ≤ ε * ‖yh - y s‖ := hmv
      _ ≤ ε * (C_st * ‖h‖) := mul_le_mul_of_nonneg_left (hnorm_y_diff s hs) hε.le
      _ = ε * C_st * ‖h‖ := by ring
  let yh_fun := semilinearMildSolution ι a hι_dense ha hT y₀
    (integrableOn_of_lp (B (u + h) + f)) hN
  let w_fun := linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
    (integrableOn_of_lp (B h))
  let diff_fun : ℝ → H := fun t ↦ yh_fun t - y t - w_fun t
  let rem_fun : ℝ → H := fun s ↦ N (y s) - N (yh_fun s) + DNt s (yh_fun s - y s)
  have hyh_c : ContinuousOn yh_fun (Icc 0 T) :=
    continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
      (forcingSub_integrable (integrableOn_of_lp (B (u + h) + f))) (forcingSub_lip hN)
      (forcingSub_meas (integrableOn_of_lp (B (u + h) + f)) hN.continuous)
  have hw_c : ContinuousOn w_fun (Icc 0 T) :=
    continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
      (linForcing_integrable (integrableOn_of_lp (B h)) DNt)
      (linForcing_lip DNt hDNt_b)
      (linForcing_meas (integrableOn_of_lp (B h)) DNt hDNt_c)
  have hdiff_c : ContinuousOn diff_fun (Icc 0 T) := (hyh_c.sub hy_cont).sub hw_c
  have hrem_c : ContinuousOn rem_fun (Icc 0 T) :=
    ((hN.continuous.comp_continuousOn hy_cont).sub
      (hN.continuous.comp_continuousOn hyh_c)).add
      (hDNt_c.clm_apply (hyh_c.sub hy_cont))
  have hrem_int : IntegrableOn rem_fun (Icc 0 T) := hrem_c.integrableOn_Icc
  have hdiff_sol : EqOn diff_fun (timeDepMildSolution ι a hι_dense ha hT L.2 0
      (fun s x ↦ rem_fun s - DNt s x) (linForcing_integrable hrem_int DNt)
      (linForcing_lip DNt hDNt_b) (linForcing_meas hrem_int DNt hDNt_c)) (Icc 0 T) := by
    refine eqOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
      (linForcing_integrable hrem_int DNt) (linForcing_lip DNt hDNt_b)
      (linForcing_meas hrem_int DNt hDNt_c) hdiff_c fun t ht ↦ ?_
    have hyh_m := timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT L.2 y₀ _
      (forcingSub_integrable (integrableOn_of_lp (B (u + h) + f))) (forcingSub_lip hN)
      (forcingSub_meas (integrableOn_of_lp (B (u + h) + f)) hN.continuous) ht.1 ht.2
    have hy_m := timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT L.2 y₀ _
      (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
      (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous) ht.1 ht.2
    have hw_m := timeDepMildSolution_eq_mildSolution ι a hι_dense ha hT L.2 0 _
      (linForcing_integrable (integrableOn_of_lp (B h)) DNt)
      (linForcing_lip DNt hDNt_b) (linForcing_meas (integrableOn_of_lp (B h)) DNt hDNt_c)
      ht.1 ht.2
    change yh_fun t - y t - w_fun t = _
    dsimp only [yh_fun, y, w_fun, semilinearMildSolution, linearizedParabolic]
    rw [hyh_m, hy_m, hw_m]
    unfold mildSolution
    have hi1 := intervalIntegrable_duhamelIntegrand ι a hι_dense ha ht.1 ht.2
      (integrableOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
        (forcingSub_integrable (integrableOn_of_lp (B (u + h) + f))) (forcingSub_lip hN)
        (forcingSub_meas (integrableOn_of_lp (B (u + h) + f)) hN.continuous))
    have hi2 := intervalIntegrable_duhamelIntegrand ι a hι_dense ha ht.1 ht.2
      (integrableOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
        (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
        (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous))
    have hi3 := intervalIntegrable_duhamelIntegrand ι a hι_dense ha ht.1 ht.2
      (integrableOn_timeDepMildSolution ι a hι_dense ha hT L.2 0 _
        (linForcing_integrable (integrableOn_of_lp (B h)) DNt)
        (linForcing_lip DNt hDNt_b) (linForcing_meas (integrableOn_of_lp (B h)) DNt hDNt_c))
    rw [map_zero, zero_add, zero_add, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    refine intervalIntegral.integral_congr_ae ?_
    have hdiff_lp : (fun s ↦ ⇑(B (u + h) + f) s - ⇑(B u + f) s -
        ⇑(B h) s) =ᵐ[volume.restrict (Icc 0 T)] 0 := by
      filter_upwards [Lp.coeFn_add (B (u + h)) f, Lp.coeFn_add (B u) f,
        Lp.coeFn_add (B u) (B h)] with s hs1 hs2 hs3
      rw [hs1, hs2, Pi.add_apply, Pi.add_apply, map_add, hs3, Pi.add_apply]
      change (B u : ℝ → H) s + (B h : ℝ → H) s + (f : ℝ → H) s -
          ((B u : ℝ → H) s + (f : ℝ → H) s) - (B h : ℝ → H) s = 0
      abel
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hdiff_lp)] with s hs_ae hs
    rw [uIoc_of_le ht.1] at hs
    have hzero : ⇑(B (u + h) + f) s - ⇑(B u + f) s - ⇑(B h) s = 0 := hs_ae hs
    rw [← map_sub, ← map_sub]
    congr 1
    have hlin : ⇑(B (u + h) + f) s - N (yh_fun s) -
          (⇑(B u + f) s - N (y s)) - (⇑(B h) s - DNt s (w_fun s)) =
        ⇑(B (u + h) + f) s - ⇑(B u + f) s - ⇑(B h) s +
          (N (y s) - N (yh_fun s) + DNt s (w_fun s)) := by abel
    change ⇑(B (u + h) + f) s - N (yh_fun s) -
        (⇑(B u + f) s - N (y s)) - (⇑(B h) s - DNt s (w_fun s)) =
      rem_fun s - DNt s (diff_fun s)
    rw [hlin, hzero, zero_add]
    dsimp only [rem_fun, diff_fun]
    rw [map_sub, map_sub, map_sub]
    abel
  have hdiff_bound : ∀ t ∈ Icc 0 T, ‖diff_fun t‖ ≤ c * ‖h‖ := fun t ht ↦ by
    have hnb := linearizedParabolic_norm_le ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
      hrem_int ht
    change ‖timeDepMildSolution ι a hι_dense ha hT L.2 0 _ _ _ _ t‖ ≤ _ at hnb
    rw [← hdiff_sol ht] at hnb
    have hexp : Real.exp ((2 * (L : ℝ) + 1) * t) ≤ Real.exp ((2 * (L : ℝ) + 1) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have hi_rem : IntervalIntegrable (fun s ↦ ‖rem_fun s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hrem_int.norm
    have hint_rem : ∫ s in (0 : ℝ)..T, ‖rem_fun s‖ ≤ ∫ _ in (0 : ℝ)..T, ε * C_st * ‖h‖ := by
      refine intervalIntegral.integral_mono_on hT hi_rem intervalIntegrable_const fun s hs ↦ ?_
      have hs_bound := hrem_pt s hs
      rwa [show rem_fun s = -(N (yh_fun s) - N (y s) - DNt s (yh_fun s - y s)) by
        dsimp [rem_fun]; abel, norm_neg]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_rem
    calc ‖diff_fun t‖
        ≤ 2 * Real.exp ((2 * (L : ℝ) + 1) * t) * ∫ s in (0 : ℝ)..T, ‖rem_fun s‖ := hnb
      _ ≤ 2 * Real.exp ((2 * (L : ℝ) + 1) * T) * (T * (ε * C_st * ‖h‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hint_rem
            (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _) (by positivity)
      _ ≤ 2 * Real.exp ((2 * (L : ℝ) + 1) * T) * ((T + 1) * (ε * C_st * ‖h‖)) := by
          gcongr; linarith
      _ = C_rem * ε * ‖h‖ := by dsimp [C_rem]; ring
      _ = c * ‖h‖ := by dsimp [ε]; field_simp
  let : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  change ‖semilinearStateBCF ι a hι_dense ha hT y₀ B f hN (u + h) -
      semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u -
      semilinearStateDeriv ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound u h‖ ≤ c * ‖h‖
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg h))]
  intro t
  exact hdiff_bound t.1 t.2

end FrechetDerivative

end DifferentiabilityAndAdjoint

end SemilinearEvolution

end OptimizationDynamics.PDE.Parabolic
