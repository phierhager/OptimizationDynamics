/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.RieszThorinInterpolation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Sharp `L^p` Hardy, `d`-D Nash Ultracontractive Decay, and Gagliardo–Nirenberg Interpolation

Formalizes three cornerstone functional inequalities of elliptic and parabolic PDE theory:

1. **Sharp 1D and `d`-D `L^p` Hardy Inequalities**:
   - `hardy_1d_lp`: for all `p > 1`, `R > 0`, and `u ∈ C¹(ℝ)` with `u 0 = 0` and `u x = 0` for
     `x ≥ R`, proves
     `∫ x in Ioo 0 R, |u x| ^ p / x ^ p ≤ (p / (p - 1)) ^ p * ∫ x in Ioo 0 R, |deriv u x| ^ p`.
   - `hardy_dd_lp`: for all `d ≥ 1`, `p > 1` with `p ≠ d`, and `u ∈ C¹_c(ℝ^d)` vanishing on
     `euclidNorm x < ε₀` (`ε₀ > 0`), proves
     `∫ x, |u x| ^ p / euclidNorm x ^ p ≤ (p / |d - p|) ^ p * ∫ x, euclidNorm (gradVec u x) ^ p`.
   - `hardy_dd_l2`: sharp `p = 2, d ≥ 3` Leray–Hardy corollary (`((d - 2) / 2)²`, i.e., `1 / 4`
     in `d = 3`).
2. **Unconditional `d`-D Nash Inequalities (all `d ≥ 1`) and `t^{-d/2}` Ultracontractive Decay**:
   - `nash_d1`: sharp constant `1`: `(∫ u²)³ ≤ (∫ |u|)⁴ * (∫ (u')²)`.
   - `nash_d2`: constant `1 / 2`: `(∫ u²)² ≤ (1 / 2) * (∫ |u|)² * (∫ ‖∇u‖₂²)` via
     `GagliardoNirenbergSobolev.gns_p1_sum_le` on `u²` and `eLpNorm_interp_le`.
   - `nash_ge3`: all `d = n + 3` via `eLpNorm_interp_le` and `gns_lp_lintegral`.
   - `nash_ode_decay`: `y' ≤ -c y^(1 + 2/d) / M^(2/d)` implies
     `y t ≤ (d / (2 c))^(d / 2) * M * t^(-d / 2)` for all `t ∈ (0, T]`, independent of `y 0`.
3. **Multiplicative Gagliardo–Nirenberg Interpolation (`gagliardo_nirenberg_interp`)**:
   for all `d = n + 2`, `1 < p < d`, `r ≥ 1`, `θ ∈ [0, 1]`, and `1 / q = θ / p* + (1 - θ) / r`.

Background references: [evans2010] and [brezis2011].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
open OptimizationDynamics.Foundations.MeasureTheory.RieszThorinInterpolation

namespace OptimizationDynamics.PDE.Elliptic.HardyNashInterpolation

section Helpers

/-- Euclidean `ℓ²` norm on `Fin d → ℝ`. -/
def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, x i ^ 2)

/-- Coordinate gradient vector `i ↦ partialDeriv u i x`. -/
def gradVec {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ partialDeriv u i x

lemma euclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNorm x := Real.sqrt_nonneg _

lemma euclidNorm_sq {d : ℕ} (x : Fin d → ℝ) : euclidNorm x ^ 2 = ∑ i : Fin d, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma continuous_euclidNorm {d : ℕ} : Continuous (euclidNorm : (Fin d → ℝ) → ℝ) :=
  Continuous.sqrt (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2)

lemma continuous_partialDeriv {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin d) :
    Continuous (partialDeriv u i) :=
  (hu.continuous_fderiv (by decide)).clm_apply continuous_const

lemma continuous_euclidNorm_grad {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun x : Fin d → ℝ ↦ euclidNorm (gradVec u x)) :=
  Continuous.sqrt (continuous_finsetSum _ fun i _ ↦ (continuous_partialDeriv hu i).pow 2)

lemma abs_inner_le_euclidNorm_mul {d : ℕ} (x y : Fin d → ℝ) :
    |∑ i : Fin d, x i * y i| ≤ euclidNorm x * euclidNorm y := by
  have h := Real.sqrt_le_sqrt
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x y)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h

lemma euclidNorm_sum_le {d : ℕ} (x : Fin d → ℝ) :
    ∑ i : Fin d, |x i| ≤ Real.sqrt d * euclidNorm x := by
  have h := abs_inner_le_euclidNorm_mul (fun _ : Fin d ↦ (1 : ℝ)) (fun i ↦ |x i|)
  have h1 : euclidNorm (fun _ : Fin d ↦ (1 : ℝ)) = Real.sqrt d := by
    simp [euclidNorm, Finset.sum_const]
  have h2 : euclidNorm (fun i : Fin d ↦ |x i|) = euclidNorm x := by simp [euclidNorm, sq_abs]
  rw [h1, h2] at h
  simpa [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))] using h

private lemma hcs_of_vanish {α β : Type*} [TopologicalSpace α] [R1Space α] [Zero β]
    {f : α → β} {g : α → ℝ} (hcs : HasCompactSupport f) (h : ∀ x, f x = 0 → g x = 0) :
    HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦
    subset_tsupport f fun hf0 ↦ hx (h x hf0)

private lemma hcs_pd {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hcs : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialDeriv f i) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
    by_contra hnot
    have h0 : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (by unfold partialDeriv; simp [h0.fderiv_eq])

private lemma hardy_cancel_pow {c p A B : ℝ} (hc : 0 < c) (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcomb : c * A ≤ p * (A ^ ((p - 1) / p) * B ^ (1 / p))) :
    A ≤ (p / c) ^ p * B := by
  have hp_pos : 0 < p := by linarith
  by_cases hA0 : A = 0
  · rw [hA0]; positivity
  have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hsplit : A = A ^ (1 / p) * A ^ ((p - 1) / p) := by
    rw [← Real.rpow_add hA_pos, show 1 / p + (p - 1) / p = 1 by field_simp [hp_pos.ne']; ring,
      Real.rpow_one]
  nth_rw 1 [hsplit] at hcomb
  have hcancel : c * A ^ (1 / p) ≤ p * B ^ (1 / p) :=
    le_of_mul_le_mul_right (by
      calc c * A ^ (1 / p) * A ^ ((p - 1) / p)
          = c * (A ^ (1 / p) * A ^ ((p - 1) / p)) := by ring
        _ ≤ p * (A ^ ((p - 1) / p) * B ^ (1 / p)) := by simpa [mul_assoc] using hcomb
        _ = p * B ^ (1 / p) * A ^ ((p - 1) / p) := by ring)
      (Real.rpow_pos_of_pos hA_pos ((p - 1) / p))
  have hdiv : A ^ (1 / p) ≤ (p / c) * B ^ (1 / p) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hdiv hp_pos.le
  rw [← Real.rpow_mul hA, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hB, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- For `p > 1`, `t ↦ |t| ^ p` is differentiable everywhere with derivative
`p * |t| ^ (p - 2) * t`. -/
lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 2) * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ p :=
      (gt_mem_nhds ht).mono fun s hs ↦ by simp [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (by linarith))).comp t (hasDerivAt_neg t)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (by linarith)]; ring
  · rw [hasDerivAt_iff_tendsto_slope]
    simp only [abs_zero, mul_zero]
    have hcont : Continuous (fun s : ℝ ↦ |s| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 (|0| ^ (p - 1))) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] at h0
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hpos : 0 < |s| := abs_pos.mpr hs
    rw [slope_def_field, Real.norm_eq_abs, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
      sub_zero, sub_zero, abs_div, abs_of_nonneg (Real.rpow_nonneg hpos.le p),
      ← Real.rpow_sub_one hpos.ne']
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ p :=
      (lt_mem_nhds ht).mono fun s hs ↦ by simp [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ht.ne']; ring

lemma abs_deriv_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |p * |t| ^ (p - 2) * t| = p * |t| ^ (p - 1) := by
  by_cases ht : t = 0
  · simp [ht, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hpos : 0 < |t| := abs_pos.mpr ht
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
    abs_of_nonneg (Real.rpow_nonneg hpos.le _), mul_assoc, ← Real.rpow_add_one hpos.ne']
  congr 2; ring

lemma continuous_deriv_abs_rpow {p : ℝ} (hp : 1 < p) :
    Continuous (fun t : ℝ ↦ p * |t| ^ (p - 2) * t) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, mul_zero, tendsto_iff_norm_sub_tendsto_zero]
    have hcont : Continuous (fun s : ℝ ↦ p * |s| ^ (p - 1)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1))
    have hlim : Tendsto (fun s : ℝ ↦ p * |s| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have h0 := hcont.tendsto 0
      rwa [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at h0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hlim
    rw [sub_zero, Real.norm_eq_abs, abs_deriv_abs_rpow hp]
  · exact (continuousAt_const.mul
      (continuous_abs.continuousAt.rpow_const (Or.inl (abs_pos.mpr ht).ne'))).mul continuousAt_id

lemma contDiff_abs_rpow {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_abs_rpow hp t).differentiableAt,
     by
       have heq : deriv (fun t : ℝ ↦ |t| ^ p) = fun t ↦ p * |t| ^ (p - 2) * t :=
         funext fun t ↦ (hasDerivAt_abs_rpow hp t).deriv
       rw [heq]; exact continuous_deriv_abs_rpow hp⟩

/-- For any `C¹_c(ℝ^d)` function `f`, every coordinate partial derivative integrates to `0`. -/
lemma integral_partialDeriv_eq_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (i : Fin d) :
    ∫ x : Fin d → ℝ, partialDeriv f i x = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℝ)).mp
      hcs.isCompact.isBounded
    set M : ℝ := max R 1 + 1
    have hM_pos : 0 < M := by positivity
    have hzero_out : ∀ x : Fin (n + 1) → ℝ, M ≤ |x i| → f x = 0 := fun x hx ↦ by
      by_contra hne
      have hmem := hR (subset_tsupport f hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hi : |x i| ≤ R := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hmem
      linarith [le_max_left R 1]
    have hfd_int : Integrable (fun x : Fin (n + 1) → ℝ ↦ partialDeriv f i x) volume :=
      (continuous_partialDeriv hf i).integrable_of_hasCompactSupport (hcs_pd hcs i)
    have hcomp := hmp.symm.integral_comp' (g := fun x ↦ partialDeriv f i x)
    rw [← hcomp]
    have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        partialDeriv f i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm p))
        (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm.measurableEmbedding).mpr hfd_int
    change ∫ p : ℝ × (Fin n → ℝ),
      partialDeriv f i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm p)
      ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hprod_int]
    refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans (integral_zero _ _)
    have hline_d : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y) (Pi.single i 1) t :=
      fun t ↦ hasDerivAt_pi.mpr fun j ↦ by
        by_cases hji : j = i
        · rw [hji]
          have heq : (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y i) = id :=
            funext fun s ↦ by simp [Fin.insertNth_apply_same]
          rw [heq, Pi.single_eq_same]; exact hasDerivAt_id t
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          have heq : (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y (i.succAbove k)) =
              fun _ ↦ y k := funext fun s ↦ by simp [Fin.insertNth_apply_succAbove]
          rw [heq, Pi.single_eq_of_ne (Fin.succAbove_ne i k)]
          exact hasDerivAt_const t (y k)
    have hpd_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (i.insertNth s y))
        (partialDeriv f i (i.insertNth t y)) t := fun t ↦
      ((hf.differentiable (by decide) (i.insertNth t y)).hasFDerivAt).comp_hasDerivAt t (hline_d t)
    have hcont_d : Continuous (fun s : ℝ ↦ partialDeriv f i (i.insertNth s y)) :=
      (continuous_partialDeriv hf i).comp (continuous_pi fun j ↦ by
        by_cases hji : j = i
        · rw [hji]
          have heq : (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y i) = id :=
            funext fun s ↦ by simp [Fin.insertNth_apply_same]
          rw [heq]; exact continuous_id
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          have heq : (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y (i.succAbove k)) =
              fun _ ↦ y k := funext fun s ↦ by simp [Fin.insertNth_apply_succAbove]
          rw [heq]; exact continuous_const)
    have hzero_s : ∀ s : ℝ, s ∉ Ioc (-M) M → partialDeriv f i (i.insertNth s y) = 0 := by
      intro s hs
      have hfar : M < |s| ∨ s = -M := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with h1 | h2
        · rcases h1.eq_or_lt with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl (by rw [abs_of_neg (by linarith)]; linarith)
        · exact Or.inl (by rw [abs_of_pos (by linarith)]; linarith)
      rcases hfar with hgt | rfl
      · have h0 : (fun r : ℝ ↦ f (i.insertNth r y)) =ᶠ[𝓝 s] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with r hr
          exact hzero_out (i.insertNth r y) (by simpa [Fin.insertNth_apply_same] using hr.le)
        have h1 := (hpd_d s).deriv
        rw [h0.deriv_eq] at h1; simpa using h1.symm
      · have hdl : HasDerivWithinAt (fun r : ℝ ↦ f (i.insertNth r y)) 0 (Iio (-M)) (-M) :=
          (hasDerivWithinAt_const (-M) (Iio (-M)) (0 : ℝ)).congr
            (fun r hr ↦ hzero_out (i.insertNth r y) (by
              rw [Fin.insertNth_apply_same, abs_of_neg (by linarith [mem_Iio.mp hr])]
              linarith [mem_Iio.mp hr]))
            (hzero_out (i.insertNth (-M) y) (by simp [Fin.insertNth_apply_same, abs_of_pos hM_pos]))
        exact (hpd_d (-M)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (-M)) |>.symm.trans
          (hdl.derivWithin (uniqueDiffWithinAt_Iio (-M)))
    change ∫ t : ℝ, partialDeriv f i (i.insertNth t y) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_s,
      ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hpd_d t)
        (hcont_d.intervalIntegrable (-M) M),
      hzero_out (i.insertNth M y) (by simp [Fin.insertNth_apply_same, abs_of_pos hM_pos]),
      hzero_out (i.insertNth (-M) y) (by simp [Fin.insertNth_apply_same, abs_of_pos hM_pos]),
      sub_self]

end Helpers

section HardyInequalities

/-- **Sharp 1D `L^p` Hardy Inequality (`∀ p > 1`)**: for any `R > 0` and `u ∈ C¹(ℝ)` with `u 0 = 0`
and `u x = 0` for `x ≥ R`:
`∫ x in Ioo 0 R, |u x| ^ p / x ^ p ≤ (p / (p - 1)) ^ p * ∫ x in Ioo 0 R, |deriv u x| ^ p`. -/
@[main_result, cite brezis2011 "Section 9.1, Sobolev and Hardy inequalities" (relation := adapted)]
theorem hardy_1d_lp {p R : ℝ} (hp : 1 < p) (hR : 0 < R) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) (huR : ∀ x, R ≤ x → u x = 0) :
    ∫ x in Ioo (0 : ℝ) R, |u x| ^ p / x ^ p ≤
      (p / (p - 1)) ^ p * ∫ x in Ioo (0 : ℝ) R, |deriv u x| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hdu_c : Continuous (deriv u) := hu.continuous_deriv (by decide)
  have hu_c : Continuous u := hu.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv u) (s := Icc 0 R) hdu_c.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg (deriv u 0)).trans (hM 0 ⟨le_rfl, hR.le⟩)
  have hu_lin : ∀ x ∈ Icc (0 : ℝ) R, |u x| ≤ M * x := fun x hx ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (f' := deriv u)
      (s := Icc 0 R) (C := M)
      (fun t _ ↦ (hu.differentiable (by decide) t).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ hM t ht) (convex_Icc 0 R) ⟨le_rfl, hR.le⟩ hx
    simpa [hu0, Real.norm_eq_abs, abs_of_nonneg hx.1] using hmvt
  have hdu_int : IntegrableOn (fun x : ℝ ↦ |deriv u x| ^ p) (Ioo 0 R) volume :=
    ((continuous_abs.comp hdu_c).rpow_const fun _ ↦ Or.inr hp_pos.le).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hA_int : IntegrableOn (fun x : ℝ ↦ |u x| ^ p / x ^ p) (Ioo 0 R) volume := by
    refine Integrable.mono' (integrableOn_const (hs := by rw [Real.volume_Ioo]; simp) (C := M ^ p))
      ((((continuous_abs.comp hu_c).rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.div
        (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg hx.1.le _)), div_le_iff₀ (Real.rpow_pos_of_pos hx.1 p),
          ← Real.mul_rpow hM_nn hx.1.le]
        exact Real.rpow_le_rpow (abs_nonneg _) (hu_lin x ⟨hx.1.le, hx.2.le⟩) hp_pos.le))
  have hmid_int : IntegrableOn (fun x : ℝ ↦ (|u x| / x) ^ (p - 1) * |deriv u x|)
      (Ioo 0 R) volume := by
    refine Integrable.mono' (hA_int.add hdu_int)
      ((((continuous_abs.comp hu_c).measurable.div measurable_id).pow_const (p - 1)).mul
        (continuous_abs.comp hdu_c).measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
          (div_nonneg (abs_nonneg _) hx.1.le) _) (abs_nonneg _))]
        have hy := Real.geom_mean_le_arith_mean2_weighted
          (show 0 ≤ (p - 1) / p by positivity) (show 0 ≤ 1 / p by positivity)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg (u x)) hx.1.le) p)
          (Real.rpow_nonneg (abs_nonneg (deriv u x)) p)
          (by field_simp [hp_pos.ne']; ring)
        have h1 : ((|u x| / x) ^ p) ^ ((p - 1) / p) = (|u x| / x) ^ (p - 1) := by
          rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hx.1.le), mul_div_cancel₀ _ hp_pos.ne']
        have h2 : (|deriv u x| ^ p) ^ (1 / p) = |deriv u x| := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        rw [h1, h2] at hy
        have hw1 : (p - 1) / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
        have hw2 : 1 / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
        have ha_nn : 0 ≤ |u x| ^ p / x ^ p :=
          div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hx.1.le _)
        have hb_nn : 0 ≤ |deriv u x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
        rw [Real.div_rpow (abs_nonneg (u x)) hx.1.le p] at hy
        exact hy.trans (add_le_add
          (by simpa [one_mul] using mul_le_mul_of_nonneg_right hw1 ha_nn)
          (by simpa [one_mul] using mul_le_mul_of_nonneg_right hw2 hb_nn))))
  set A : ℝ := ∫ x in Ioo (0 : ℝ) R, |u x| ^ p / x ^ p
  set B : ℝ := ∫ x in Ioo (0 : ℝ) R, |deriv u x| ^ p
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun x hx ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hx.1.le _)
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hε_bd : ∀ ε ∈ Ioo (0 : ℝ) R,
      (p - 1) * (∫ x in Ioo ε R, |u x| ^ p / x ^ p) ≤
        M ^ p * ε + p * ∫ x in Ioo ε R, (|u x| / x) ^ (p - 1) * |deriv u x| := fun ε hε ↦ by
    let F : ℝ → ℝ := fun x ↦ x ^ (1 - p) * |u x| ^ p
    let g1 : ℝ → ℝ := fun x ↦ (1 - p) * (|u x| ^ p / x ^ p)
    let g2 : ℝ → ℝ := fun x ↦ x ^ (1 - p) * (p * |u x| ^ (p - 2) * u x * deriv u x)
    have hF_d : ∀ x ∈ uIcc ε R, HasDerivAt F (g1 x + g2 x) x := fun x hx ↦ by
      rw [uIcc_of_le hε.2.le] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hε.1 hx.1
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (1 - p)) ((1 - p) * x ^ (-p)) x :=
        (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx_pos.ne')).congr_deriv
          (by congr 2; ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ |u s| ^ p) (p * |u x| ^ (p - 2) * u x * deriv u x) x :=
        (hasDerivAt_abs_rpow hp (u x)).comp x (hu.differentiable (by decide) x).hasDerivAt
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g1, g2]; rw [Real.rpow_neg hx_pos.le, div_eq_mul_inv]; ring
    have hg1_c : ContinuousOn g1 (Icc ε R) :=
      continuousOn_const.mul (((continuous_abs.comp hu_c).rpow_const
        fun _ ↦ Or.inr hp_pos.le).continuousOn.div
        (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn
        fun x hx ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le hε.1 hx.1) p).ne')
    have hg2_c : ContinuousOn g2 (Icc ε R) :=
      (continuous_id.continuousOn.rpow_const fun x hx ↦
        Or.inl (lt_of_lt_of_le hε.1 hx.1).ne').mul
        (((continuous_deriv_abs_rpow hp).comp hu_c).mul hdu_c).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
      ((hg1_c.add hg2_c).intervalIntegrable_of_Icc hε.2.le)
    rw [intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo] at hftc
    have hFR : F R = 0 := by simp [F, huR R le_rfl, Real.zero_rpow hp_pos.ne']
    rw [hFR, zero_sub] at hftc
    have hg1_int : IntegrableOn g1 (Ioo ε R) volume :=
      hg1_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hg2_int : IntegrableOn g2 (Ioo ε R) volume :=
      hg2_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [integral_add hg1_int hg2_int] at hftc
    have hg1_eq : ∫ x in Ioo ε R, g1 x = -(p - 1) * ∫ x in Ioo ε R, |u x| ^ p / x ^ p := by
      dsimp only [g1]; rw [integral_const_mul]; ring
    have hg2_le : ∫ x in Ioo ε R, g2 x ≤
        p * ∫ x in Ioo ε R, (|u x| / x) ^ (p - 1) * |deriv u x| := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hg2_int
        ((hmid_int.mono_set (Ioo_subset_Ioo_left hε.1.le)).const_mul p) measurableSet_Ioo
        fun x hx ↦ ?_
      have hx_pos : 0 < x := hε.1.trans hx.1
      calc g2 x ≤ |g2 x| := le_abs_self _
        _ = x ^ (1 - p) * (p * |u x| ^ (p - 1) * |deriv u x|) := by
            dsimp only [g2]
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _),
              abs_deriv_abs_rpow hp]
        _ = p * ((|u x| / x) ^ (p - 1) * |deriv u x|) := by
            rw [Real.div_rpow (abs_nonneg _) hx_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hx_pos.le, show -(p - 1) = 1 - p by ring]; ring
    have hFε : F ε ≤ M ^ p * ε := by
      calc ε ^ (1 - p) * |u ε| ^ p
          ≤ ε ^ (1 - p) * (M * ε) ^ p :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) (hu_lin ε ⟨hε.1.le, hε.2.le⟩) hp_pos.le)
              (Real.rpow_nonneg hε.1.le _)
        _ = M ^ p * (ε ^ (1 - p) * ε ^ p) := by rw [Real.mul_rpow hM_nn hε.1.le]; ring
        _ = M ^ p * ε := by rw [← Real.rpow_add hε.1, show 1 - p + p = 1 by ring, Real.rpow_one]
    linarith
  have hmain_int : (p - 1) * A ≤
      p * ∫ x in Ioo (0 : ℝ) R, (|u x| / x) ^ (p - 1) * |deriv u x| := by
    let εn : ℕ → ℝ := fun n ↦ R / ((n + 2 : ℕ) : ℝ)
    have hεn_mem : ∀ n, εn n ∈ Ioo (0 : ℝ) R := fun n ↦
      ⟨by dsimp [εn]; positivity, by
        dsimp [εn]; rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
        nlinarith⟩
    have hdom_conv : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioo 0 R) volume →
        (∀ x ∈ Ioo (0 : ℝ) R, 0 ≤ g x) →
        Tendsto (fun n : ℕ ↦ ∫ x in Ioo (εn n) R, g x) atTop (𝓝 (∫ x in Ioo (0 : ℝ) R, g x)) :=
      fun {g} hg hnn ↦ by
        have hconv := tendsto_integral_of_dominated_convergence g
          (F := fun n x ↦ (Ioo (εn n) R).indicator g x)
          (fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioo) hg
          (fun n ↦ (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
            by_cases hm : x ∈ Ioo (εn n) R
            · simp [Set.indicator_of_mem hm, Real.norm_of_nonneg (hnn x hx)]
            · simp [Set.indicator_of_notMem hm, hnn x hx]))
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨N, hN⟩ := exists_nat_gt (R / x)
            refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            have hlt : εn n < x := by
              dsimp [εn]; rw [div_lt_iff₀ (by positivity)]
              have h1 : R < (N : ℝ) * x := (div_lt_iff₀ hx.1).mp hN
              have h2 : (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 2)
              nlinarith [hx.1]
            exact (Set.indicator_of_mem (show x ∈ Ioo (εn n) R from ⟨hlt, hx.2⟩) g).symm))
        have hsimp : ∀ n, ∫ x in Ioo (0 : ℝ) R, (Ioo (εn n) R).indicator g x =
            ∫ x in Ioo (εn n) R, g x := fun n ↦ by
          rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_self_of_subset_left (Ioo_subset_Ioo_left (hεn_mem n).1.le)]
        simpa only [hsimp] using hconv
    have ht1 := hdom_conv hA_int fun x hx ↦
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hx.1.le _)
    have ht2 := hdom_conv hmid_int fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hx.1.le) _) (abs_nonneg _)
    have h0 : Tendsto (fun n : ℕ ↦ M ^ p * εn n) atTop (𝓝 0) := by
      have hdiv0 : Tendsto εn atTop (𝓝 0) := by
        simpa [εn, Function.comp_def] using
          (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 2)
      simpa using hdiv0.const_mul (M ^ p)
    exact le_of_tendsto_of_tendsto (ht1.const_mul (p - 1)) (by simpa using h0.add (ht2.const_mul p))
      (Eventually.of_forall fun n ↦ hε_bd (εn n) (hεn_mem n))
  have hholder : ∫ x in Ioo (0 : ℝ) R, (|u x| / x) ^ (p - 1) * |deriv u x| ≤
      A ^ ((p - 1) / p) * B ^ (1 / p) := by
    let q : ℝ := p / (p - 1)
    have hpq : q.HolderConjugate p := Real.holderConjugate_iff.mpr
      ⟨by dsimp [q]; rw [one_lt_div hp1_pos]; linarith,
       by dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring⟩
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 R)) hpq
      (f := fun x : ℝ ↦ ENNReal.ofReal ((|u x| / x) ^ (p - 1)))
      (g := fun x : ℝ ↦ ENNReal.ofReal |deriv u x|)
      (ENNReal.measurable_ofReal.comp
        (((continuous_abs.comp hu_c).measurable.div measurable_id).pow_const (p - 1))).aemeasurable
      (ENNReal.measurable_ofReal.comp (continuous_abs.comp hdu_c).measurable).aemeasurable
    have hL : ∫⁻ x in Ioo (0 : ℝ) R, ENNReal.ofReal ((|u x| / x) ^ (p - 1)) *
        ENNReal.ofReal |deriv u x| =
        ENNReal.ofReal (∫ x in Ioo (0 : ℝ) R, (|u x| / x) ^ (p - 1) * |deriv u x|) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        (ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hx.1.le) _)).symm]
      exact (ofReal_integral_eq_lintegral_ofReal hmid_int
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
          mul_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hx.1.le) _)
            (abs_nonneg _)))).symm
    have hR1 : (∫⁻ x in Ioo (0 : ℝ) R, (ENNReal.ofReal ((|u x| / x) ^ (p - 1))) ^ q) ^ (1 / q) =
        ENNReal.ofReal (A ^ ((p - 1) / p)) := by
      have hcon : ∫⁻ x in Ioo (0 : ℝ) R, (ENNReal.ofReal ((|u x| / x) ^ (p - 1))) ^ q =
          ENNReal.ofReal A := by
        rw [setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hx.1.le) _)
            (by dsimp [q]; positivity),
            ← Real.rpow_mul (div_nonneg (abs_nonneg _) hx.1.le),
            show (p - 1) * q = p by dsimp [q]; field_simp [hp1_pos.ne'],
            Real.div_rpow (abs_nonneg _) hx.1.le]]
        exact (ofReal_integral_eq_lintegral_ofReal hA_int
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
            div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hx.1.le _)))).symm
      rw [hcon, ENNReal.ofReal_rpow_of_nonneg hA_nn (by dsimp [q]; positivity)]
      congr 2; dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']
    have hR2 : (∫⁻ x in Ioo (0 : ℝ) R, (ENNReal.ofReal |deriv u x|) ^ p) ^ (1 / p) =
        ENNReal.ofReal (B ^ (1 / p)) := by
      have hcon : ∫⁻ x in Ioo (0 : ℝ) R, (ENNReal.ofReal |deriv u x|) ^ p = ENNReal.ofReal B := by
        rw [setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        exact (ofReal_integral_eq_lintegral_ofReal hdu_int
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
      rw [hcon, ENNReal.ofReal_rpow_of_nonneg hB_nn (by positivity)]
    dsimp only [Pi.mul_apply] at hH
    rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA_nn _)] at hH
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hH
  exact hardy_cancel_pow hp1_pos hp hA_nn hB_nn
    (hmain_int.trans (mul_le_mul_of_nonneg_left hholder hp_pos.le))

/-- **Sharp `d`-D `L^p` Hardy Inequality (`∀ d ≥ 1, ∀ p > 1, p ≠ d`)**: for any `u ∈ C¹_c(ℝ^d)`
vanishing on `euclidNorm x < ε₀` (`ε₀ > 0`):
`∫ x, |u x| ^ p / euclidNorm x ^ p ≤ (p / |d - p|) ^ p * ∫ x, euclidNorm (gradVec u x) ^ p`. -/
@[main_result, cite brezis2011 "Section 9.1, Sobolev and Hardy inequalities" (relation := adapted)]
theorem hardy_dd_lp {d : ℕ} (_hd : 0 < d) {p ε₀ : ℝ} (hp : 1 < p) (hpd : p ≠ (d : ℝ))
    (hε₀ : 0 < ε₀) {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u)
    (hvan : ∀ x, euclidNorm x < ε₀ → u x = 0) :
    ∫ x : Fin d → ℝ, |u x| ^ p / euclidNorm x ^ p ≤
      (p / |(d : ℝ) - p|) ^ p * ∫ x : Fin d → ℝ, euclidNorm (gradVec u x) ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hdp_pos : 0 < |(d : ℝ) - p| := abs_pos.mpr (sub_ne_zero.mpr hpd.symm)
  let V : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    if x = 0 then 0 else (x i / euclidNorm x ^ p) * |u x| ^ p
  have hpow_eq : ∀ y : Fin d → ℝ, euclidNorm y ^ p = (∑ j : Fin d, y j ^ 2) ^ (p / 2) := fun y ↦ by
    unfold euclidNorm
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    congr 1; ring
  have hV_c1 : ∀ i : Fin d, ContDiff ℝ 1 (V i) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : euclidNorm x < ε₀
    · have hev : V i =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_euclidNorm continuous_const).mem_nhds hx] with y hy
        dsimp only [V]; split_ifs <;> simp [hvan y hy, Real.zero_rpow hp_pos.ne']
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · have hne_pos : 0 < euclidNorm x := lt_of_lt_of_le hε₀ (not_lt.mp hx)
      have hne0 : x ≠ 0 := fun h0 ↦ by simp [h0, euclidNorm] at hne_pos
      have hev : V i =ᶠ[𝓝 x] fun y ↦ (y i / (∑ j : Fin d, y j ^ 2) ^ (p / 2)) * |u y| ^ p := by
        filter_upwards [isOpen_ne.mem_nhds hne0] with y hy; simp [V, hy, hpow_eq y]
      have hsum_cd : ContDiffAt ℝ 1 (fun y : Fin d → ℝ ↦ ∑ j : Fin d, y j ^ 2) x :=
        ContDiffAt.sum fun j _ ↦ (contDiff_apply ℝ ℝ j).contDiffAt.pow 2
      have hsum_pos : 0 < ∑ j : Fin d, x j ^ 2 := by have := euclidNorm_sq x; nlinarith
      have hden_cd : ContDiffAt ℝ 1 (fun y : Fin d → ℝ ↦ (∑ j : Fin d, y j ^ 2) ^ (p / 2)) x :=
        hsum_cd.rpow_const_of_ne hsum_pos.ne'
      have hdiv_cd : ContDiffAt ℝ 1
          (fun y : Fin d → ℝ ↦ y i / (∑ j : Fin d, y j ^ 2) ^ (p / 2)) x :=
        (contDiff_apply ℝ ℝ i).contDiffAt.div hden_cd (Real.rpow_pos_of_pos hsum_pos _).ne'
      have habs_cd : ContDiffAt ℝ 1 (fun y : Fin d → ℝ ↦ |u y| ^ p) x :=
        (contDiff_abs_rpow hp).contDiffAt.comp x hu.contDiffAt
      exact (hdiv_cd.mul habs_cd).congr_of_eventuallyEq hev
  have hV_cs : ∀ i : Fin d, HasCompactSupport (V i) := fun i ↦
    hcs_of_vanish hcs fun x hux ↦ by
      dsimp only [V]; split_ifs <;> simp [hux, Real.zero_rpow hp_pos.ne']
  have hdiv_id : ∀ x : Fin d → ℝ,
      ∑ i : Fin d, partialDeriv (V i) i x =
        ((d : ℝ) - p) * (|u x| ^ p / euclidNorm x ^ p) +
        p * |u x| ^ (p - 2) * u x *
          ∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x := fun x ↦ by
    by_cases hx : euclidNorm x < ε₀
    · have h0 : ∀ i : Fin d, partialDeriv (V i) i x = 0 := fun i ↦ by
        have hev : V i =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_euclidNorm continuous_const).mem_nhds hx] with y hy
          dsimp only [V]; split_ifs <;> simp [hvan y hy, Real.zero_rpow hp_pos.ne']
        unfold partialDeriv; simp [hev.fderiv_eq]
      simp [h0, hvan x hx, Real.zero_rpow hp_pos.ne']
    · have hr_pos : 0 < euclidNorm x := lt_of_lt_of_le hε₀ (not_lt.mp hx)
      have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0, euclidNorm] at hr_pos
      have hS_pos : 0 < ∑ j : Fin d, x j ^ 2 := by have := euclidNorm_sq x; nlinarith
      have hterm : ∀ i : Fin d, partialDeriv (V i) i x =
          (1 / euclidNorm x ^ p - p * x i ^ 2 / euclidNorm x ^ (p + 2)) * |u x| ^ p +
          (x i / euclidNorm x ^ p) * (p * |u x| ^ (p - 2) * u x * partialDeriv u i x) := fun i ↦ by
        have hev : V i =ᶠ[𝓝 x] fun y ↦ (y i * (∑ j : Fin d, y j ^ 2) ^ (-p / 2)) * |u y| ^ p := by
          filter_upwards [isOpen_ne.mem_nhds hx_ne] with y hy
          have hsy_nn : 0 ≤ ∑ j : Fin d, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          dsimp only [V]; rw [ite_eq_right hy, hpow_eq y, div_eq_mul_inv, ← Real.rpow_neg hsy_nn]
          rw [show -(p / 2) = -p / 2 by ring]
        let e_i : Fin d → ℝ := Pi.single i 1
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • e_i) e_i 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add x
        have hpd_eq : partialDeriv (V i) i x = deriv (fun s : ℝ ↦ V i (x + s • e_i)) 0 := by
          have hf0 : HasFDerivAt (V i) (fderiv ℝ (V i) x) (x + (0 : ℝ) • e_i) := by
            simpa using ((hV_c1 i).differentiable (by decide) x).hasFDerivAt
          exact (hf0.comp_hasDerivAt (0 : ℝ) hline).deriv.symm
        have hline_ev : (fun s : ℝ ↦ V i (x + s • e_i)) =ᶠ[𝓝 (0 : ℝ)]
            fun s : ℝ ↦ (x i + s) * ((∑ j : Fin d, x j ^ 2) + 2 * x i * s + s ^ 2) ^ (-p / 2) *
              |u (x + s • e_i)| ^ p := by
          have hcont_l : Continuous (fun s : ℝ ↦ x + s • e_i) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hx0 : x + (0 : ℝ) • e_i = x := by simp
          have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), V i (x + s • e_i) =
              ((x + s • e_i) i * (∑ j : Fin d, (x + s • e_i) j ^ 2) ^ (-p / 2)) *
                |u (x + s • e_i)| ^ p := by
            have hev' : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • e_i), V i y =
                (y i * (∑ j : Fin d, y j ^ 2) ^ (-p / 2)) * |u y| ^ p := by
              rw [hx0]; exact hev
            exact hcont_l.continuousAt.tendsto.eventually hev'
          filter_upwards [hmem] with s hs
          rw [hs]; congr 2
          · simp [e_i]
          · congr 1
            have h1 : ∀ j : Fin d, (x + s • e_i) j ^ 2 =
                x j ^ 2 + (if j = i then 2 * x i * s + s ^ 2 else 0) := fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp [e_i]; ring
              · simp [e_i, hji]
            calc ∑ j : Fin d, (x + s • e_i) j ^ 2
                = ∑ j : Fin d, (x j ^ 2 + (if j = i then 2 * x i * s + s ^ 2 else 0)) :=
                  Finset.sum_congr rfl fun j _ ↦ h1 j
              _ = (∑ j : Fin d, x j ^ 2) + (2 * x i * s + s ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
              _ = (∑ j : Fin d, x j ^ 2) + 2 * x i * s + s ^ 2 := by ring
        have hq_d : HasDerivAt (fun s : ℝ ↦ (x i + s) *
              ((∑ j : Fin d, x j ^ 2) + 2 * x i * s + s ^ 2) ^ (-p / 2))
            (1 / euclidNorm x ^ p - p * x i ^ 2 / euclidNorm x ^ (p + 2)) 0 := by
          have hlin1 : HasDerivAt (fun s : ℝ ↦ x i + s) 1 0 := (hasDerivAt_id 0).const_add (x i)
          have hquad : HasDerivAt (fun s : ℝ ↦ (∑ j : Fin d, x j ^ 2) + 2 * x i * s + s ^ 2)
              (2 * x i) 0 := by
            have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x i)).const_add
              (∑ j : Fin d, x j ^ 2)
            exact (h1.add ((hasDerivAt_id (0 : ℝ)).pow 2)).congr_deriv (by norm_num)
          have hrp := (Real.hasDerivAt_rpow_const (p := -p / 2)
            (Or.inl (by simpa using hS_pos.ne'))).comp 0 hquad
          refine (hlin1.mul hrp).congr_deriv ?_
          have hS_eq : ∑ j : Fin d, x j ^ 2 = euclidNorm x ^ 2 := (euclidNorm_sq x).symm
          rw [hS_eq]
          simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_mul]
          have hr1 : (euclidNorm x ^ 2) ^ (-p / 2) = (euclidNorm x ^ p)⁻¹ := by
            rw [← Real.rpow_natCast (euclidNorm x) 2, ← Real.rpow_mul hr_pos.le,
              show ((2 : ℕ) : ℝ) * (-p / 2) = -p by push_cast; ring, Real.rpow_neg hr_pos.le]
          have hr2 : (euclidNorm x ^ 2) ^ (-p / 2 - 1) = (euclidNorm x ^ (p + 2))⁻¹ := by
            rw [← Real.rpow_natCast (euclidNorm x) 2, ← Real.rpow_mul hr_pos.le,
              show ((2 : ℕ) : ℝ) * (-p / 2 - 1) = -(p + 2) by push_cast; ring,
              Real.rpow_neg hr_pos.le]
          dsimp only [Function.comp_apply]
          simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
          rw [hr1, hr2]
          field_simp [(Real.rpow_pos_of_pos hr_pos p).ne',
            (Real.rpow_pos_of_pos hr_pos (p + 2)).ne']
          ring
        have hu_d : HasDerivAt (fun s : ℝ ↦ |u (x + s • e_i)| ^ p)
            (p * |u x| ^ (p - 2) * u x * partialDeriv u i x) 0 := by
          have hf0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e_i) := by
            simpa using (hu.differentiable (by decide) x).hasFDerivAt
          have hud := hf0.comp_hasDerivAt (0 : ℝ) hline
          have ha0 : HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |u x| ^ (p - 2) * u x)
              (u (x + (0 : ℝ) • e_i)) := by
            have hz : x + (0 : ℝ) • e_i = x := by simp
            rw [hz]; exact hasDerivAt_abs_rpow hp (u x)
          exact (ha0.comp (0 : ℝ) hud).congr_deriv rfl
        rw [hpd_eq, hline_ev.deriv_eq]
        refine ((hq_d.mul hu_d).deriv).trans ?_
        have hS_eq : ∑ j : Fin d, x j ^ 2 = euclidNorm x ^ 2 := (euclidNorm_sq x).symm
        have hz : x + (0 : ℝ) • e_i = x := by simp
        rw [hS_eq, hz]
        simp only [add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
        have hr1 : (euclidNorm x ^ 2) ^ (-p / 2) = (euclidNorm x ^ p)⁻¹ := by
          rw [← Real.rpow_natCast (euclidNorm x) 2, ← Real.rpow_mul hr_pos.le,
            show ((2 : ℕ) : ℝ) * (-p / 2) = -p by push_cast; ring, Real.rpow_neg hr_pos.le]
        rw [hr1]; ring
      have hsum_eq : ∑ i : Fin d, partialDeriv (V i) i x =
          (∑ i : Fin d, (1 / euclidNorm x ^ p - p * x i ^ 2 / euclidNorm x ^ (p + 2))) *
            |u x| ^ p +
          ∑ i : Fin d, (x i / euclidNorm x ^ p) *
            (p * |u x| ^ (p - 2) * u x * partialDeriv u i x) := by
        simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_mul]
      have hdiv : (∑ i : Fin d, (1 / euclidNorm x ^ p - p * x i ^ 2 / euclidNorm x ^ (p + 2))) *
            |u x| ^ p = ((d : ℝ) - p) * (|u x| ^ p / euclidNorm x ^ p) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← euclidNorm_sq x,
          show euclidNorm x ^ (p + 2) = euclidNorm x ^ p * euclidNorm x ^ 2 by
            rw [Real.rpow_add hr_pos, Real.rpow_two]]
        field_simp [hr_pos.ne', (Real.rpow_pos_of_pos hr_pos p).ne']
      rw [hsum_eq, hdiv, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hV_int : ∀ i : Fin d, Integrable (fun x ↦ partialDeriv (V i) i x) volume := fun i ↦
    (continuous_partialDeriv (hV_c1 i) i).integrable_of_hasCompactSupport (hcs_pd (hV_cs i) i)
  have hA_cont : Continuous (fun x : Fin d → ℝ ↦ |u x| ^ p / euclidNorm x ^ p) := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : euclidNorm x < ε₀
    · have hev : (fun y ↦ |u y| ^ p / euclidNorm y ^ p) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_euclidNorm continuous_const).mem_nhds hx] with y hy
        simp [hvan y hy, Real.zero_rpow hp_pos.ne']
      exact continuousAt_const.congr hev.symm
    · have hr_pos : 0 < euclidNorm x := lt_of_lt_of_le hε₀ (not_lt.mp hx)
      exact ((continuous_abs.comp hu.continuous).rpow_const fun _ ↦ Or.inr hp_pos.le
        ).continuousAt.div (continuous_euclidNorm.continuousAt.rpow_const (Or.inl hr_pos.ne'))
        (Real.rpow_pos_of_pos hr_pos p).ne'
  have hA_int : Integrable (fun x : Fin d → ℝ ↦ |u x| ^ p / euclidNorm x ^ p) volume :=
    hA_cont.integrable_of_hasCompactSupport (hcs_of_vanish hcs fun x hx ↦ by
      simp [hx, Real.zero_rpow hp_pos.ne'])
  have hB_int : Integrable (fun x : Fin d → ℝ ↦ euclidNorm (gradVec u x) ^ p) volume :=
    ((continuous_euclidNorm_grad hu).rpow_const fun _ ↦ Or.inr hp_pos.le
      ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
        by_contra hnot
        have h0 : u =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hg0 : gradVec u x = 0 := funext fun i ↦ by
          unfold gradVec partialDeriv; simp [h0.fderiv_eq]
        exact hx (by simp [hg0, euclidNorm, Real.zero_rpow hp_pos.ne']))
  have hrhs_int : Integrable (fun x : Fin d → ℝ ↦ p * |u x| ^ (p - 2) * u x *
      ∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x) volume := by
    have heq : (fun x : Fin d → ℝ ↦ p * |u x| ^ (p - 2) * u x *
        ∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x) =
        fun x ↦ (∑ i : Fin d, partialDeriv (V i) i x) -
          ((d : ℝ) - p) * (|u x| ^ p / euclidNorm x ^ p) :=
      funext fun x ↦ by linarith [hdiv_id x]
    rw [heq]; exact (integrable_finsetSum _ fun i _ ↦ hV_int i).sub (hA_int.const_mul _)
  have hint_eq : ((d : ℝ) - p) * ∫ x, |u x| ^ p / euclidNorm x ^ p =
      -(∫ x, p * |u x| ^ (p - 2) * u x *
        ∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x) := by
    have h0 : ∫ x : Fin d → ℝ, ∑ i : Fin d, partialDeriv (V i) i x = 0 := by
      rw [integral_finsetSum _ fun i _ ↦ hV_int i]
      exact Finset.sum_eq_zero fun i _ ↦ integral_partialDeriv_eq_zero (hV_c1 i) (hV_cs i) i
    have h1 := integral_congr_ae (μ := volume) (Eventually.of_forall hdiv_id)
    rw [h0, integral_add (hA_int.const_mul _) hrhs_int, integral_const_mul] at h1
    linarith
  have hmid_int : Integrable (fun x : Fin d → ℝ ↦
      (|u x| / euclidNorm x) ^ (p - 1) * euclidNorm (gradVec u x)) volume := by
    have hmc : Continuous (fun x : Fin d → ℝ ↦
        (|u x| / euclidNorm x) ^ (p - 1) * euclidNorm (gradVec u x)) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : euclidNorm x < ε₀
      · have hev : (fun y ↦ (|u y| / euclidNorm y) ^ (p - 1) * euclidNorm (gradVec u y)) =ᶠ[𝓝 x]
            0 := by
          filter_upwards [(isOpen_lt continuous_euclidNorm continuous_const).mem_nhds hx] with y hy
          simp [hvan y hy, Real.zero_rpow hp1_pos.ne']
        exact continuousAt_const.congr hev.symm
      · have hr_pos : 0 < euclidNorm x := lt_of_lt_of_le hε₀ (not_lt.mp hx)
        exact (((continuous_abs.comp hu.continuous).continuousAt.div
          continuous_euclidNorm.continuousAt hr_pos.ne').rpow_const (Or.inr hp1_pos.le)).mul
          (continuous_euclidNorm_grad hu).continuousAt
    exact hmc.integrable_of_hasCompactSupport (hcs_of_vanish hcs fun x hx ↦ by
      simp [hx, Real.zero_rpow hp1_pos.ne'])
  set A : ℝ := ∫ x : Fin d → ℝ, |u x| ^ p / euclidNorm x ^ p
  set B : ℝ := ∫ x : Fin d → ℝ, euclidNorm (gradVec u x) ^ p
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (euclidNorm_nonneg _) _)
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ Real.rpow_nonneg (euclidNorm_nonneg _) _
  have hmain : |(d : ℝ) - p| * A ≤
      p * ∫ x : Fin d → ℝ, (|u x| / euclidNorm x) ^ (p - 1) * euclidNorm (gradVec u x) := by
    calc |(d : ℝ) - p| * A
        = |((d : ℝ) - p) * A| := by rw [abs_mul, abs_of_nonneg hA_nn]
      _ = |∫ x, p * |u x| ^ (p - 2) * u x *
            ∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x| := by
          rw [hint_eq, abs_neg]
      _ ≤ ∫ x, |p * |u x| ^ (p - 2) * u x *
            ∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, p * ((|u x| / euclidNorm x) ^ (p - 1) * euclidNorm (gradVec u x)) :=
          integral_mono hrhs_int.norm (hmid_int.const_mul p) fun x ↦ by
            by_cases hx : euclidNorm x < ε₀
            · simp [hvan x hx, Real.zero_rpow hp1_pos.ne']
            have hr_pos : 0 < euclidNorm x := lt_of_lt_of_le hε₀ (not_lt.mp hx)
            rw [abs_mul, abs_deriv_abs_rpow hp]
            have hcs_x : |∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x| ≤
                euclidNorm (gradVec u x) / euclidNorm x ^ (p - 1) := by
              rw [show ∑ i : Fin d, (x i / euclidNorm x ^ p) * partialDeriv u i x =
                (∑ i : Fin d, x i * partialDeriv u i x) / euclidNorm x ^ p by
                  rw [Finset.sum_div]; congr 1; funext i; ring,
                abs_div, abs_of_pos (Real.rpow_pos_of_pos hr_pos p)]
              exact (div_le_div_of_nonneg_right (abs_inner_le_euclidNorm_mul x (gradVec u x))
                (Real.rpow_nonneg hr_pos.le _)).trans_eq (by
                  rw [Real.rpow_sub_one hr_pos.ne']; field_simp [hr_pos.ne'])
            exact (mul_le_mul_of_nonneg_left hcs_x (by positivity)).trans_eq (by
              rw [Real.div_rpow (abs_nonneg _) hr_pos.le]; ring)
      _ = _ := integral_const_mul _ _
  have hholder : ∫ x : Fin d → ℝ, (|u x| / euclidNorm x) ^ (p - 1) * euclidNorm (gradVec u x) ≤
      A ^ ((p - 1) / p) * B ^ (1 / p) := by
    let q : ℝ := p / (p - 1)
    have hpq : q.HolderConjugate p := Real.holderConjugate_iff.mpr
      ⟨by dsimp [q]; rw [one_lt_div hp1_pos]; linarith,
       by dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring⟩
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (f := fun x : Fin d → ℝ ↦ ENNReal.ofReal ((|u x| / euclidNorm x) ^ (p - 1)))
      (g := fun x : Fin d → ℝ ↦ ENNReal.ofReal (euclidNorm (gradVec u x)))
      (ENNReal.measurable_ofReal.comp
        (((continuous_abs.comp hu.continuous).measurable.div
          continuous_euclidNorm.measurable).pow_const (p - 1))).aemeasurable
      (ENNReal.measurable_ofReal.comp (continuous_euclidNorm_grad hu).measurable).aemeasurable
    have hL : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((|u x| / euclidNorm x) ^ (p - 1)) *
        ENNReal.ofReal (euclidNorm (gradVec u x)) =
        ENNReal.ofReal (∫ x, (|u x| / euclidNorm x) ^ (p - 1) * euclidNorm (gradVec u x)) := by
      simp_rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
        (div_nonneg (abs_nonneg _) (euclidNorm_nonneg _)) _)]
      exact (ofReal_integral_eq_lintegral_ofReal hmid_int (Eventually.of_forall fun _ ↦
        mul_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (euclidNorm_nonneg _)) _)
          (euclidNorm_nonneg _))).symm
    have hR1 : (∫⁻ x : Fin d → ℝ, (ENNReal.ofReal ((|u x| / euclidNorm x) ^ (p - 1))) ^ q) ^
        (1 / q) = ENNReal.ofReal (A ^ ((p - 1) / p)) := by
      have hcon : ∫⁻ x : Fin d → ℝ, (ENNReal.ofReal ((|u x| / euclidNorm x) ^ (p - 1))) ^ q =
          ENNReal.ofReal A := by
        simp_rw [ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (euclidNorm_nonneg _)) _)
            (by dsimp [q]; positivity : 0 ≤ q),
          ← Real.rpow_mul (div_nonneg (abs_nonneg _) (euclidNorm_nonneg _)),
          show (p - 1) * q = p by dsimp [q]; field_simp [hp1_pos.ne'],
          Real.div_rpow (abs_nonneg _) (euclidNorm_nonneg _)]
        exact (ofReal_integral_eq_lintegral_ofReal hA_int (Eventually.of_forall fun _ ↦
          div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (euclidNorm_nonneg _) _))).symm
      rw [hcon, ENNReal.ofReal_rpow_of_nonneg hA_nn (by dsimp [q]; positivity)]
      congr 2; dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']
    have hR2 : (∫⁻ x : Fin d → ℝ, (ENNReal.ofReal (euclidNorm (gradVec u x))) ^ p) ^ (1 / p) =
        ENNReal.ofReal (B ^ (1 / p)) := by
      have hcon : ∫⁻ x : Fin d → ℝ, (ENNReal.ofReal (euclidNorm (gradVec u x))) ^ p =
          ENNReal.ofReal B := by
        simp_rw [ENNReal.ofReal_rpow_of_nonneg (euclidNorm_nonneg _) hp_pos.le]
        exact (ofReal_integral_eq_lintegral_ofReal hB_int
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (euclidNorm_nonneg _) _)).symm
      rw [hcon, ENNReal.ofReal_rpow_of_nonneg hB_nn (by positivity)]
    dsimp only [Pi.mul_apply] at hH
    rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA_nn _)] at hH
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hH
  exact hardy_cancel_pow hdp_pos hp hA_nn hB_nn
    (hmain.trans (mul_le_mul_of_nonneg_left hholder hp_pos.le))

/-- **Sharp `L²` Leray–Hardy Inequality (`∀ d ≥ 3`)**: exact constant `((d - 2) / 2)²`
(`1 / 4` in `d = 3`). -/
@[main_result, cite brezis2011 "Section 9.1, Sobolev and Hardy inequalities" (relation := adapted)]
theorem hardy_dd_l2 {d : ℕ} (hd : 3 ≤ d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u)
    (hvan : ∀ x, euclidNorm x < ε₀ → u x = 0) :
    (((d : ℝ) - 2) / 2) ^ 2 * ∫ x : Fin d → ℝ, u x ^ 2 / euclidNorm x ^ 2 ≤
      ∫ x : Fin d → ℝ, euclidNorm (gradVec u x) ^ 2 := by
  have hd_gt : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < d)
  have h := hardy_dd_lp (by omega : 0 < d) (p := 2) (by norm_num) (ne_of_lt hd_gt) hε₀ hu hcs hvan
  simp only [Real.rpow_two, sq_abs, abs_of_pos (sub_pos.mpr hd_gt)] at h
  calc (((d : ℝ) - 2) / 2) ^ 2 * ∫ x, u x ^ 2 / euclidNorm x ^ 2
      ≤ (((d : ℝ) - 2) / 2) ^ 2 *
          ((2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, euclidNorm (gradVec u x) ^ 2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ∫ x, euclidNorm (gradVec u x) ^ 2 := by
        rw [← mul_assoc, ← mul_pow, show ((d : ℝ) - 2) / 2 * (2 / ((d : ℝ) - 2)) = 1 by
          field_simp [(sub_pos.mpr hd_gt).ne'], one_pow, one_mul]

end HardyInequalities

section NashAndGN

/-- **Sharp 1D Nash Inequality (exact constant `1`)**:
`(∫ x, u x ^ 2) ^ 3 ≤ (∫ x, |u x|) ^ 4 * (∫ x, deriv u x ^ 2)` for all `u ∈ C¹_c(ℝ)`. -/
@[main_result, cite evans2010 "Section 5.6, Sobolev inequalities" (relation := adapted)]
theorem nash_d1 {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (∫ x : ℝ, u x ^ 2) ^ 3 ≤ (∫ x : ℝ, |u x|) ^ 4 * (∫ x : ℝ, deriv u x ^ 2) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hcs.isCompact.isBounded
  set M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by positivity
  have hzero : ∀ x : ℝ, M ≤ |x| → u x = 0 := fun x hx ↦ by
    by_contra hne
    have hm := hR (subset_tsupport u hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    linarith [le_max_left R 1]
  have hdu_c : Continuous (deriv u) := hu.continuous_deriv (by decide)
  have hu2_int : Integrable (fun x : ℝ ↦ u x ^ 2) volume :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (hcs_of_vanish hcs fun _ h ↦ by simp [h])
  have hu1_int : Integrable (fun x : ℝ ↦ |u x|) volume :=
    (continuous_abs.comp hu.continuous).integrable_of_hasCompactSupport
      (hcs_of_vanish hcs fun _ h ↦ by simp [h])
  have hdu2_int : Integrable (fun x : ℝ ↦ deriv u x ^ 2) volume :=
    (hdu_c.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
        by_contra hnot
        have h0 : u =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact hx (by simp [h0.deriv_eq]))
  have hprod_int : Integrable (fun x : ℝ ↦ |u x * deriv u x|) volume :=
    (continuous_abs.comp (hu.continuous.mul hdu_c)).integrable_of_hasCompactSupport
      (hcs_of_vanish hcs fun _ h ↦ by simp [h])
  have hsup : ∀ x : ℝ, u x ^ 2 ≤ ∫ t : ℝ, |u t * deriv u t| := fun x ↦ by
    by_cases hx : M ≤ |x|
    · rw [hzero x hx, zero_pow (by norm_num)]; exact integral_nonneg fun _ ↦ abs_nonneg _
    have hx_lt : -M < x ∧ x < M := abs_lt.mp (not_le.mp hx)
    have hftc_l : u x ^ 2 = ∫ t in Ioc (-M) x, 2 * (u t * deriv u t) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ u t ^ 2) (f' := fun t ↦ 2 * (u t * deriv u t))
        (fun t _ ↦ ((hu.differentiable (by decide) t).hasDerivAt.pow 2).congr_deriv (by ring))
        ((continuous_const.mul (hu.continuous.mul hdu_c)).intervalIntegrable (-M) x)
      rw [intervalIntegral.integral_of_le hx_lt.1.le,
        hzero (-M) (by simp [abs_of_pos hM_pos]), zero_pow (by norm_num), sub_zero] at h
      exact h.symm
    have hftc_r : u x ^ 2 = -∫ t in Ioc x M, 2 * (u t * deriv u t) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ u t ^ 2) (f' := fun t ↦ 2 * (u t * deriv u t))
        (fun t _ ↦ ((hu.differentiable (by decide) t).hasDerivAt.pow 2).congr_deriv (by ring))
        ((continuous_const.mul (hu.continuous.mul hdu_c)).intervalIntegrable x M)
      rw [intervalIntegral.integral_of_le hx_lt.2.le,
        hzero M (by simp [abs_of_pos hM_pos]), zero_pow (by norm_num), zero_sub] at h
      linarith
    have h1 : u x ^ 2 ≤ 2 * ∫ t in Ioc (-M) x, |u t * deriv u t| := by
      calc u x ^ 2 = |u x ^ 2| := (abs_of_nonneg (sq_nonneg _)).symm
        _ = |∫ t in Ioc (-M) x, 2 * (u t * deriv u t)| := by rw [hftc_l]
        _ ≤ ∫ t in Ioc (-M) x, |2 * (u t * deriv u t)| := abs_integral_le_integral_abs
        _ = 2 * ∫ t in Ioc (-M) x, |u t * deriv u t| := by
            simp_rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), integral_const_mul]
    have h2 : u x ^ 2 ≤ 2 * ∫ t in Ioc x M, |u t * deriv u t| := by
      calc u x ^ 2 = |u x ^ 2| := (abs_of_nonneg (sq_nonneg _)).symm
        _ = |∫ t in Ioc x M, 2 * (u t * deriv u t)| := by rw [hftc_r, abs_neg]
        _ ≤ ∫ t in Ioc x M, |2 * (u t * deriv u t)| := abs_integral_le_integral_abs
        _ = 2 * ∫ t in Ioc x M, |u t * deriv u t| := by
            simp_rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), integral_const_mul]
    have hsum : (∫ t in Ioc (-M) x, |u t * deriv u t|) + (∫ t in Ioc x M, |u t * deriv u t|) =
        ∫ t in Ioc (-M) M, |u t * deriv u t| := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hprod_int.integrableOn hprod_int.integrableOn,
        Ioc_union_Ioc_eq_Ioc hx_lt.1.le hx_lt.2.le]
    have hle_all := setIntegral_le_integral (s := Ioc (-M) M) hprod_int
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
    linarith
  have hcs_sq : (∫ t : ℝ, |u t * deriv u t|) ^ 2 ≤
      (∫ t : ℝ, u t ^ 2) * (∫ t : ℝ, deriv u t ^ 2) := by
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := fun t : ℝ ↦ ENNReal.ofReal |u t|)
      (g := fun t : ℝ ↦ ENNReal.ofReal |deriv u t|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.comp hu.continuous).measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp (continuous_abs.comp hdu_c).measurable).aemeasurable
    have hL : ∫⁻ t, ENNReal.ofReal |u t| * ENNReal.ofReal |deriv u t| =
        ENNReal.ofReal (∫ t, |u t * deriv u t|) := by
      simp_rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
      exact (ofReal_integral_eq_lintegral_ofReal hprod_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
    have hR : ∀ {w : ℝ → ℝ}, Integrable (fun t ↦ w t ^ 2) volume →
        (∫⁻ t, ENNReal.ofReal |w t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          ENNReal.ofReal ((∫ t, w t ^ 2) ^ (1 / (2 : ℝ))) := fun {w} hw ↦ by
      simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hw (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
    dsimp only [Pi.mul_apply] at hH
    rw [hL, hR hu2_int, hR hdu2_int, ← ENNReal.ofReal_mul (by positivity)] at hH
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hH
    have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hreal 2
    have hcancel_sq : ∀ {a : ℝ}, 0 ≤ a → (a ^ (1 / (2 : ℝ))) ^ 2 = a := fun {a} ha ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    rwa [mul_pow, hcancel_sq (integral_nonneg fun _ ↦ sq_nonneg _),
      hcancel_sq (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  have hI2_nn : 0 ≤ ∫ x : ℝ, u x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  set K : ℝ := ∫ t : ℝ, |u t * deriv u t|
  have hK_nn : 0 ≤ K := integral_nonneg fun _ ↦ abs_nonneg _
  have hstep1 : (∫ x : ℝ, u x ^ 2) ≤ Real.sqrt K * (∫ x : ℝ, |u x|) := by
    calc ∫ x : ℝ, u x ^ 2
        ≤ ∫ x : ℝ, Real.sqrt K * |u x| :=
          integral_mono hu2_int (hu1_int.const_mul _) fun x ↦ by
            have hle : |u x| ≤ Real.sqrt K := by
              have := Real.sqrt_le_sqrt (hsup x); rwa [Real.sqrt_sq_eq_abs] at this
            calc u x ^ 2 = |u x| * |u x| := by rw [← sq, sq_abs]
              _ ≤ Real.sqrt K * |u x| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = Real.sqrt K * (∫ x : ℝ, |u x|) := integral_const_mul _ _
  have hstep2 : (∫ x : ℝ, u x ^ 2) ^ 4 ≤ K ^ 2 * (∫ x : ℝ, |u x|) ^ 4 := by
    have h1 := pow_le_pow_left₀ hI2_nn hstep1 4
    have hsq4 : (Real.sqrt K) ^ 4 = K ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hK_nn]
    rwa [mul_pow, hsq4] at h1
  have hstep3 : (∫ x : ℝ, u x ^ 2) ^ 4 ≤
      (∫ x : ℝ, u x ^ 2) * ((∫ x : ℝ, |u x|) ^ 4 * (∫ x : ℝ, deriv u x ^ 2)) :=
    (hstep2.trans (mul_le_mul_of_nonneg_right hcs_sq (by positivity))).trans_eq (by ring)
  by_cases h0 : ∫ x : ℝ, u x ^ 2 = 0
  · rw [h0, zero_pow (by norm_num)]; positivity
  exact le_of_mul_le_mul_left (by rwa [← pow_succ']) (lt_of_le_of_ne hI2_nn (Ne.symm h0))

/-- **2D Nash Inequality (constant `1 / 2`)**:
`(∫ u²)² ≤ (1 / 2) * (∫ |u|)² * (∫ ‖∇u‖₂²)` for all `u ∈ C¹_c(ℝ²)`. -/
@[main_result, cite evans2010 "Section 5.6, Sobolev inequalities" (relation := adapted)]
theorem nash_d2 {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (∫ x : Fin 2 → ℝ, u x ^ 2) ^ 2 ≤
      (1 / 2 : ℝ) * (∫ x : Fin 2 → ℝ, |u x|) ^ 2 *
        (∫ x : Fin 2 → ℝ, euclidNorm (gradVec u x) ^ 2) := by
  have hu2_cd : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ u x ^ 2) := hu.pow 2
  have hu2_cs : HasCompactSupport (fun x : Fin 2 → ℝ ↦ u x ^ 2) :=
    hcs_of_vanish hcs fun _ h ↦ by simp [h]
  have hgns := gns_p1_sum_le (n := 0) hu2_cd hu2_cs
  have hpd_u2 : ∀ i : Fin 2, ∀ x : Fin 2 → ℝ,
      partialDeriv (fun y ↦ u y ^ 2) i x = 2 * u x * partialDeriv u i x := fun i x ↦ by
    unfold partialDeriv
    rw [((hu.differentiable (by decide) x).hasFDerivAt.pow 2).fderiv]
    simp [smul_eq_mul]
  have hI4 : (∫⁻ x : Fin 2 → ℝ, ‖u x ^ 2‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∑ i : Fin 2, ∫⁻ x : Fin 2 → ℝ, ‖u x‖ₑ * ‖partialDeriv u i x‖ₑ := by
    have hnorm_g : (∫⁻ x : Fin 2 → ℝ, ‖u x ^ 2‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (1 / 4 : ℝ) *
          ∑ i : Fin 2, ∫⁻ x : Fin 2 → ℝ, ‖partialDeriv (fun y ↦ u y ^ 2) i x‖ₑ := by
      have h := hgns
      dsimp only at h
      simp only [show ((0 + 2 : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ) = 2 by norm_num,
        show ((0 + 1 : ℕ) : ℝ) / ((0 + 2 : ℕ) : ℝ) = 1 / 2 by norm_num,
        show (1 : ℝ) / (2 * ((0 + 2 : ℕ) : ℝ)) = 1 / 4 by norm_num,
        Nat.zero_add, enorm_pow] at h
      have hcon : ∫⁻ x : Fin 2 → ℝ, ‖u x ^ 2‖ₑ ^ (2 : ℝ) =
          ∫⁻ x : Fin 2 → ℝ, (‖u x‖ₑ ^ 2) ^ (2 : ℝ) :=
        lintegral_congr fun x ↦ by rw [enorm_pow]
      rw [hcon]
      simpa only [one_div] using h
    refine hnorm_g.trans_eq ?_
    have h1 : ∀ i : Fin 2, ∫⁻ x : Fin 2 → ℝ, ‖partialDeriv (fun y ↦ u y ^ 2) i x‖ₑ =
        2 * ∫⁻ x : Fin 2 → ℝ, ‖u x‖ₑ * ‖partialDeriv u i x‖ₑ := fun i ↦ by
      have hrew : (fun x : Fin 2 → ℝ ↦ ‖partialDeriv (fun y ↦ u y ^ 2) i x‖ₑ) =
          fun x ↦ 2 * (‖u x‖ₑ * ‖partialDeriv u i x‖ₑ) := funext fun x ↦ by
        rw [hpd_u2 i x, enorm_mul, enorm_mul,
          show ‖(2 : ℝ)‖ₑ = 2 by
            rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num, mul_assoc]
      rw [hrew, lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp)]
    simp_rw [h1, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hcs_e : ∀ i : Fin 2, ∫⁻ x : Fin 2 → ℝ, ‖u x‖ₑ * ‖partialDeriv u i x‖ₑ ≤
      eLpNorm u 2 volume * eLpNorm (partialDeriv u i) 2 volume := fun i ↦ by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hu.continuous.aestronglyMeasurable.enorm
      (continuous_partialDeriv hu i).aestronglyMeasurable.enorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
          hu.continuous.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
          (continuous_partialDeriv hu i).aestronglyMeasurable]
    simpa using h
  have hpd_sq_int : ∀ i : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ partialDeriv u i x ^ 2) volume :=
    fun i ↦ ((continuous_partialDeriv hu i).pow 2).integrable_of_hasCompactSupport
      (hcs_of_vanish (hcs_pd hcs i) fun _ h ↦ by simp [h])
  have hgrad_int : Integrable (fun x : Fin 2 → ℝ ↦ euclidNorm (gradVec u x) ^ 2) volume := by
    simp_rw [euclidNorm_sq]; exact integrable_finsetSum _ fun i _ ↦ hpd_sq_int i
  have hsum_bd : ∑ i : Fin 2, eLpNorm (partialDeriv u i) 2 volume ≤
      ENNReal.ofReal (Real.sqrt 2) *
        (∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2)) ^ (1 / (2 : ℝ)) := by
    have hsq_eq : ∀ i : Fin 2, eLpNorm (partialDeriv u i) 2 volume =
        ENNReal.ofReal ((∫ x : Fin 2 → ℝ, partialDeriv u i x ^ 2) ^ (1 / (2 : ℝ))) := fun i ↦ by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
        (continuous_partialDeriv hu i).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      have hcon : ∫⁻ x : Fin 2 → ℝ, ‖partialDeriv u i x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x, partialDeriv u i x ^ 2) := by
        have hp_rw : (fun x : Fin 2 → ℝ ↦ ‖partialDeriv u i x‖ₑ ^ (2 : ℝ)) =
            fun x ↦ ENNReal.ofReal (partialDeriv u i x ^ 2) := funext fun x ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [hp_rw]
        exact (ofReal_integral_eq_lintegral_ofReal (hpd_sq_int i)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      rw [hcon, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
    simp_rw [hsq_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _]
    have hR : (∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2)) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal ((∫ x, euclidNorm (gradVec u x) ^ 2) ^ (1 / (2 : ℝ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgrad_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
    rw [hR, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_sq : ∑ i : Fin 2, ∫ x : Fin 2 → ℝ, partialDeriv u i x ^ 2 =
        ∫ x : Fin 2 → ℝ, euclidNorm (gradVec u x) ^ 2 := by
      simp_rw [euclidNorm_sq]; exact (integral_finsetSum _ fun i _ ↦ hpd_sq_int i).symm
    have hvec := euclidNorm_sum_le (fun i : Fin 2 ↦
      (∫ x : Fin 2 → ℝ, partialDeriv u i x ^ 2) ^ (1 / (2 : ℝ)))
    have heq_rhs : euclidNorm (fun i : Fin 2 ↦
        (∫ x : Fin 2 → ℝ, partialDeriv u i x ^ 2) ^ (1 / (2 : ℝ))) =
        (∫ x : Fin 2 → ℝ, euclidNorm (gradVec u x) ^ 2) ^ (1 / (2 : ℝ)) := by
      have hsq_sum : ∑ i : Fin 2, ((∫ x : Fin 2 → ℝ, partialDeriv u i x ^ 2) ^ (1 / (2 : ℝ))) ^ 2 =
          ∫ x : Fin 2 → ℝ, euclidNorm (gradVec u x) ^ 2 := by
        rw [← hsum_sq]; congr 1; funext i
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num
      dsimp only [euclidNorm] at hvec ⊢
      rw [hsq_sum, Real.sqrt_eq_rpow]
      rfl
    rw [heq_rhs] at hvec
    have hnn : ∀ i : Fin 2,
        |(∫ x : Fin 2 → ℝ, partialDeriv u i x ^ 2) ^ (1 / (2 : ℝ))| =
          (∫ x : Fin 2 → ℝ, partialDeriv u i x ^ 2) ^ (1 / (2 : ℝ)) := fun i ↦
      abs_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
    simp_rw [hnn] at hvec
    exact hvec
  have hu4_le : eLpNorm u 4 volume ^ 2 ≤
      ENNReal.ofReal (Real.sqrt 2 / 2) * eLpNorm u 2 volume *
        (∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2)) ^ (1 / (2 : ℝ)) := by
    have hL : eLpNorm u 4 volume ^ 2 =
        (∫⁻ x : Fin 2 → ℝ, ‖u x ^ 2‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
        hu.continuous.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      have hcon : ∫⁻ x : Fin 2 → ℝ, ‖u x‖ₑ ^ (4 : ℝ) =
          ∫⁻ x : Fin 2 → ℝ, ‖u x ^ 2‖ₑ ^ (2 : ℝ) := lintegral_congr fun x ↦ by
        rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [hcon]; norm_num
    rw [hL]
    calc (∫⁻ x : Fin 2 → ℝ, ‖u x ^ 2‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal (1 / 2 : ℝ) *
            ∑ i : Fin 2, eLpNorm u 2 volume * eLpNorm (partialDeriv u i) 2 volume :=
          hI4.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ hcs_e i))
      _ = ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm u 2 volume *
            ∑ i : Fin 2, eLpNorm (partialDeriv u i) 2 volume := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm u 2 volume *
            (ENNReal.ofReal (Real.sqrt 2) *
              (∫⁻ x, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2)) ^ (1 / (2 : ℝ))) :=
          mul_le_mul' le_rfl hsum_bd
      _ = _ := by
          rw [show (Real.sqrt 2 / 2 : ℝ) = (1 / 2) * Real.sqrt 2 by ring,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          ring
  have hinterp := eLpNorm_interp_le (μ := volume) hu.continuous.aestronglyMeasurable
    (p₀ := 1) (p₁ := 4) (p := 2) (θ := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by
      rw [show (1 - (2 / 3 : ℝ)) = 1 / 3 by norm_num,
        show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
        show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
        inv_one, mul_one, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  have hu6 := ENNReal.rpow_le_rpow hinterp (by norm_num : (0 : ℝ) ≤ 6)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 - (2 / 3 : ℝ)) * 6 = 2 by norm_num,
    show (2 / 3 : ℝ) * 6 = 4 by norm_num,
    show eLpNorm u 4 volume ^ (4 : ℝ) = (eLpNorm u 4 volume ^ 2) ^ 2 by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num,
    show eLpNorm u 2 volume ^ (6 : ℝ) = eLpNorm u 2 volume ^ 2 * eLpNorm u 2 volume ^ 4 by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num] at hu6
  have hu4_sq := pow_le_pow_left' hu4_le 2
  rw [mul_pow, mul_pow,
    show ENNReal.ofReal (Real.sqrt 2 / 2) ^ 2 = ENNReal.ofReal (1 / 2) by
      rw [← ENNReal.ofReal_pow (by positivity), div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    show ((∫⁻ x, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2)) ^ (1 / (2 : ℝ))) ^ 2 =
      ∫⁻ x, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2) by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num] at hu4_sq
  have hcomb : eLpNorm u 2 volume ^ 2 * (eLpNorm u 2 volume ^ 2) ^ 2 ≤
      eLpNorm u 2 volume ^ 2 * (ENNReal.ofReal (1 / 2) * eLpNorm u 1 volume ^ 2 *
        ∫⁻ x, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2)) := by
    calc eLpNorm u 2 volume ^ 2 * (eLpNorm u 2 volume ^ 2) ^ 2
        = eLpNorm u 2 volume ^ 2 * eLpNorm u 2 volume ^ 4 := by ring
      _ ≤ eLpNorm u 1 volume ^ (2 : ℝ) * (ENNReal.ofReal (1 / 2) * eLpNorm u 2 volume ^ 2 *
            ∫⁻ x, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2)) :=
          hu6.trans (mul_le_mul' le_rfl hu4_sq)
      _ = _ := by
          rw [show eLpNorm u 1 volume ^ (2 : ℝ) = eLpNorm u 1 volume ^ 2 by
            rw [← ENNReal.rpow_natCast]; norm_num]; ring
  have hI2_eq : eLpNorm u 2 volume ^ 2 = ENNReal.ofReal (∫ x : Fin 2 → ℝ, u x ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      hu.continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    refine (lintegral_congr fun x ↦ ?_).trans
      (ofReal_integral_eq_lintegral_ofReal
        ((hu.continuous.pow 2).integrable_of_hasCompactSupport
          (hcs_of_vanish hcs fun _ h ↦ by simp [h]))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]; rfl
  have hI1_eq : eLpNorm u 1 volume = ENNReal.ofReal (∫ x : Fin 2 → ℝ, |u x|) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    · refine (lintegral_congr fun x ↦ ?_).trans
        (ofReal_integral_eq_lintegral_ofReal
          ((continuous_abs.comp hu.continuous).integrable_of_hasCompactSupport
            (hcs_of_vanish hcs fun _ h ↦ by simp [h]))
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
      rw [← ofReal_norm, Real.norm_eq_abs]; rfl
    · exact hu.continuous.aestronglyMeasurable
  have hG_eq : ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (euclidNorm (gradVec u x) ^ 2) =
      ENNReal.ofReal (∫ x : Fin 2 → ℝ, euclidNorm (gradVec u x) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hgrad_int (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  by_cases h0 : ∫ x : Fin 2 → ℝ, u x ^ 2 = 0
  · rw [h0, zero_pow (by norm_num)]; positivity
  have hpos : 0 < ∫ x : Fin 2 → ℝ, u x ^ 2 :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h0)
  rw [hI2_eq, hI1_eq, hG_eq] at hcomb
  set c_u := ENNReal.ofReal (∫ x : Fin 2 → ℝ, u x ^ 2)
  have hc0 : c_u ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hcT : c_u ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancel : c_u ^ 2 ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ x : Fin 2 → ℝ, |u x|) ^ 2 *
        ENNReal.ofReal (∫ x : Fin 2 → ℝ, euclidNorm (gradVec u x) ^ 2) := by
    have hm := mul_le_mul' (le_refl c_u⁻¹) hcomb
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul] at hm
  rw [← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)] at hcancel
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel

/-- **Multiplicative Gagliardo–Nirenberg Interpolation (`∀ d = n + 2, 1 < p < d`)**:
chains `RieszThorinInterpolation.eLpNorm_interp_le` and `GagliardoNirenbergSobolev.gns_lp_lintegral`
for any `r ≥ 1`, `θ ∈ [0, 1]`, and `q` with `1 / q = θ / p* + (1 - θ) / r`. -/
@[main_result, cite evans2010 "Section 5.6, Sobolev inequalities" (relation := adapted)]
theorem gagliardo_nirenberg_interp {n : ℕ} {p r q θ : ℝ}
    (hp1 : 1 < p) (hpd : p < ((n + 2 : ℕ) : ℝ)) (hr : 1 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hq : q⁻¹ = θ / sobolevConj (n + 2) p + (1 - θ) / r)
    {u : (Fin (n + 2) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    let d := n + 2
    eLpNorm u (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((gnsGamma d p / (2 * (d : ℝ))) ^ θ) *
        (∑ i : Fin d, eLpNorm (partialDeriv u i) (ENNReal.ofReal p) volume) ^ θ *
        eLpNorm u (ENNReal.ofReal r) volume ^ (1 - θ) := by
  intro d
  have hp_pos : 0 < p := by linarith
  have hr_pos : 0 < r := by linarith
  have hd_sub : 0 < (d : ℝ) - p := sub_pos.mpr hpd
  have hpS_gt1 : 1 < sobolevConj d p := by
    dsimp [sobolevConj]; rw [one_lt_div hd_sub]
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    nlinarith
  have hpS_pos : 0 < sobolevConj d p := by linarith
  have hinterp := eLpNorm_interp_le (μ := volume) hu.continuous.aestronglyMeasurable
    (p₀ := ENNReal.ofReal r) (p₁ := ENNReal.ofReal (sobolevConj d p))
    (p := ENNReal.ofReal q) (θ := θ)
    (by simpa using ENNReal.ofReal_le_ofReal hr)
    (by simpa using ENNReal.ofReal_le_ofReal hpS_gt1.le)
    hθ0 hθ1
    (by
      have hq_pos : 0 < q := inv_pos.mp (by
        rw [hq]
        rcases hθ0.eq_or_lt with rfl | htp
        · simpa using inv_pos.mpr hr_pos
        · exact add_pos_of_pos_of_nonneg (div_pos htp hpS_pos) (by positivity))
      rw [← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
        ← ENNReal.ofReal_inv_of_pos hpS_pos,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [hq]; ring)
  have hgns := gns_lp_lintegral hp1 hpd hu hcs
  have hgns_e : eLpNorm u (ENNReal.ofReal (sobolevConj d p)) volume ≤
      ENNReal.ofReal (gnsGamma d p / (2 * (d : ℝ))) *
        ∑ i : Fin d, eLpNorm (partialDeriv u i) (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpS_pos).ne'
      ENNReal.ofReal_ne_top hu.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpS_pos.le, one_div]
    have hpd_eq : ∀ i : Fin d, eLpNorm (partialDeriv u i) (ENNReal.ofReal p) volume =
        (∫⁻ x : Fin d → ℝ, ‖partialDeriv u i x‖ₑ ^ p) ^ p⁻¹ := fun i ↦ by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (continuous_partialDeriv hu i).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le, one_div]
    simp_rw [hpd_eq]; exact hgns
  have hgam_nn : 0 ≤ gnsGamma d p := by
    dsimp [gnsGamma]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    exact div_nonneg (mul_nonneg hp_pos.le (by linarith)) hd_sub.le
  calc eLpNorm u (ENNReal.ofReal q) volume
      ≤ eLpNorm u (ENNReal.ofReal r) volume ^ (1 - θ) *
          eLpNorm u (ENNReal.ofReal (sobolevConj d p)) volume ^ θ := hinterp
    _ ≤ eLpNorm u (ENNReal.ofReal r) volume ^ (1 - θ) *
          (ENNReal.ofReal (gnsGamma d p / (2 * (d : ℝ))) *
            ∑ i : Fin d, eLpNorm (partialDeriv u i) (ENNReal.ofReal p) volume) ^ θ :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hgns_e hθ0)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg hgam_nn (by positivity)) hθ0]; ring

/-- **Higher-Dimensional Nash Inequality (`∀ n : ℕ`, `d = n + 3`)**:
`eLpNorm u 2 ^ (1 + 2 / d) ≤ C_d * eLpNorm u 1 ^ (2 / d) * (∑ i, eLpNorm (∂_i u) 2)`. -/
@[main_result, cite evans2010 "Section 5.6, Sobolev inequalities" (relation := adapted)]
theorem nash_ge3 {n : ℕ} {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    let d := n + 3
    eLpNorm u 2 volume ^ (1 + 2 / (d : ℝ)) ≤
      ENNReal.ofReal (gnsGamma d 2 / (2 * (d : ℝ))) *
        eLpNorm u 1 volume ^ (2 / (d : ℝ)) *
        ∑ i : Fin d, eLpNorm (partialDeriv u i) 2 volume := by
  intro d
  have hd_pos : (0 : ℝ) < d := by positivity
  have h2d : (2 : ℝ) < ((n + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < n + 1 + 2)
  have hd_gt2 : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < n + 3)
  have hgam_nn : 0 ≤ gnsGamma d 2 := by
    dsimp [gnsGamma]; exact div_nonneg (by linarith) (by linarith)
  have hθ_eq : (2 : ℝ)⁻¹ = ((d : ℝ) / ((d : ℝ) + 2)) / sobolevConj d 2 +
      (1 - (d : ℝ) / ((d : ℝ) + 2)) / 1 := by
    dsimp [sobolevConj]
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have hdp2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hd_pos.ne', hd2, hdp2]; ring
  have hgn := gagliardo_nirenberg_interp (n := n + 1) (p := 2) (r := 1) (q := 2)
    (θ := (d : ℝ) / ((d : ℝ) + 2)) (by norm_num) h2d le_rfl (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) hθ_eq hu hcs
  have hpow := ENNReal.rpow_le_rpow hgn (show (0 : ℝ) ≤ ((d : ℝ) + 2) / (d : ℝ) by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),
    ← Real.rpow_mul (div_nonneg hgam_nn (by positivity)),
    show (d : ℝ) / ((d : ℝ) + 2) * (((d : ℝ) + 2) / (d : ℝ)) = 1 by
      field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 ≠ 0)],
    show (1 - (d : ℝ) / ((d : ℝ) + 2)) * (((d : ℝ) + 2) / (d : ℝ)) = 2 / (d : ℝ) by
      field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 ≠ 0)]; ring,
    Real.rpow_one, ENNReal.rpow_one] at hpow
  have h1 : 1 + 2 / (d : ℝ) = ((d : ℝ) + 2) / (d : ℝ) := by field_simp [hd_pos.ne']
  rw [h1]
  simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one] at hpow
  refine hpow.trans_eq ?_
  ring

/-- **Nash Ultracontractive `t^{-d/2}` ODE Decay (`∀ d > 0, c > 0, M > 0`)**:
any positive differentiable function `y` on `[0, T]` obeying
`y' t ≤ -c * y t ^ (1 + 2 / d) / M ^ (2 / d)` satisfies
`y t ≤ (d / (2 * c)) ^ (d / 2) * M * t ^ (-(d / 2))` for all `t ∈ (0, T]` (independent of `y 0`). -/
@[main_result, cite evans2010 "Section 5.6, Sobolev inequalities" (relation := adapted)]
theorem nash_ode_decay {d c M T : ℝ} (hd : 0 < d) (hc : 0 < c) (hM : 0 < M)
    {y : ℝ → ℝ} (hy_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < y t)
    (hy_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hy_ineq : ∀ t ∈ Icc (0 : ℝ) T, deriv y t ≤ -c * y t ^ (1 + 2 / d) / M ^ (2 / d))
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    y t ≤ (d / (2 * c)) ^ (d / 2) * M * t ^ (-(d / 2)) := by
  let φ : ℝ → ℝ := fun s ↦ y s ^ (-(2 / d))
  have hφ_d : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt φ (-(2 / d) * y s ^ (-(2 / d) - 1) * deriv y s) s := fun s hs ↦
    (Real.hasDerivAt_rpow_const (p := -(2 / d)) (Or.inl (hy_pos s hs).ne')).comp s
      (hy_diff s hs).hasDerivAt
  have hφ_lb : ∀ s ∈ Icc (0 : ℝ) T, 2 * c / (d * M ^ (2 / d)) ≤ deriv φ s := fun s hs ↦ by
    rw [(hφ_d s hs).deriv]
    have hneg : -(2 / d) * y s ^ (-(2 / d) - 1) ≤ 0 := by
      have := Real.rpow_pos_of_pos (hy_pos s hs) (-(2 / d) - 1)
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hd]
    have hy_c : y s ^ (-(2 / d) - 1) * y s ^ (1 + 2 / d) = 1 := by
      rw [← Real.rpow_add (hy_pos s hs), show -(2 / d) - 1 + (1 + 2 / d) = 0 by ring,
        Real.rpow_zero]
    have heq : 2 * c / (d * M ^ (2 / d)) =
        (-(2 / d) * y s ^ (-(2 / d) - 1)) * (-c * y s ^ (1 + 2 / d) / M ^ (2 / d)) := by
      have h1 : (-(2 / d) * y s ^ (-(2 / d) - 1)) * (-c * y s ^ (1 + 2 / d) / M ^ (2 / d)) =
          (2 * c / (d * M ^ (2 / d))) * (y s ^ (-(2 / d) - 1) * y s ^ (1 + 2 / d)) := by ring
      rw [h1, hy_c, mul_one]
    rw [heq]
    exact mul_le_mul_of_nonpos_left (hy_ineq s hs) hneg
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (D := Icc 0 T) (f := φ)
    (C := 2 * c / (d * M ^ (2 / d))) (x := (0 : ℝ)) (y := t) (convex_Icc 0 T)
    (fun s hs ↦ (hφ_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ hφ_lb s (interior_subset hs))
    ⟨le_rfl, ht0.le.trans htT⟩ ⟨ht0.le, htT⟩ ht0.le
  have hφ0_pos : 0 < φ 0 := Real.rpow_pos_of_pos (hy_pos 0 ⟨le_rfl, ht0.le.trans htT⟩) _
  have hφt_lb : (2 * c / (d * M ^ (2 / d))) * t ≤ φ t := by linarith
  have hyt_eq : y t = (φ t) ^ (-(d / 2)) := by
    dsimp only [φ]
    rw [← Real.rpow_mul (hy_pos t ⟨ht0.le, htT⟩).le,
      show -(2 / d) * -(d / 2) = 1 by field_simp [hd.ne'], Real.rpow_one]
  rw [hyt_eq]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hφt_lb
    (by linarith [div_pos hd (by norm_num : (0 : ℝ) < 2)] : -(d / 2) ≤ 0)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) ht0.le,
    Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow hd.le (Real.rpow_nonneg hM.le _),
    ← Real.rpow_mul hM.le,
    show 2 / d * -(d / 2) = -1 by field_simp [hd.ne'],
    Real.rpow_neg_one, Real.rpow_neg (by positivity), Real.rpow_neg hd.le,
    Real.div_rpow hd.le (by positivity)]
  field_simp [(Real.rpow_pos_of_pos hd (d / 2)).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < 2 * c) (d / 2)).ne', hM.ne']

end NashAndGN

end OptimizationDynamics.PDE.Elliptic.HardyNashInterpolation
