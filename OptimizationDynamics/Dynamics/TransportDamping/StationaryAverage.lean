/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar

/-!
# Integrating factors and terminal stationary profiles

The weight integrates the ratio of the damping and transport coefficients.
The resulting average solves the terminal ODE under continuous coefficients,
including cases where the coefficient ratio is unbounded at the terminal endpoint.
-/

@[expose] public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

open MeasureTheory intervalIntegral

/-- The integrating factor for the terminal stationary equation. -/
noncomputable def integratingFactor (A B : ℝ → ℝ) (c : ℝ) : ℝ :=
  if c < 1 then Real.exp (-(∫ x in (0 : ℝ)..c, B x / A x)) else 0

theorem integratingFactor_nonneg (A B : ℝ → ℝ) (c : ℝ) : 0 ≤ integratingFactor A B c := by
  unfold integratingFactor
  split_ifs <;> positivity

theorem integratingFactor_pos (A B : ℝ → ℝ) {c : ℝ} (hc : c < 1) :
    0 < integratingFactor A B c := by
  simp only [integratingFactor, ite_eq_left hc]
  exact Real.exp_pos _

@[simp] theorem integratingFactor_one (A B : ℝ → ℝ) : integratingFactor A B 1 = 0 := by
  simp [integratingFactor]

theorem integratingFactor_hasDerivAt {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) {c : ℝ} (hc : c < 1) :
    HasDerivAt (integratingFactor A B) (-(B c / A c) * integratingFactor A B c) c := by
  have hint : IntervalIntegrable (fun x ↦ B x / A x) volume 0 c := by
    have hq : ContinuousOn (fun x ↦ B x / A x) (uIcc 0 c) :=
      hB.continuousOn.div hA.continuousOn (fun x hx ↦
        (hApos x (lt_of_le_of_lt hx.2 (max_lt zero_lt_one hc))).ne')
    exact hq.intervalIntegrable
  have hmeas := (hB.measurable.div hA.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
    (μ := volume) (l := 𝓝 c)
  have hI := integral_hasDerivAt_right hint hmeas
    (hB.continuousAt.div hA.continuousAt (hApos c hc).ne')
  have hW := hI.neg.exp
  have heq : integratingFactor A B =ᶠ[𝓝 c]
      (fun t : ℝ ↦ Real.exp (-(∫ x in (0 : ℝ)..t, B x / A x))) := by
    filter_upwards [eventually_lt_nhds hc] with t ht
    simp [integratingFactor, ht]
  have h := hW.congr_of_eventuallyEq heq
  simpa only [integratingFactor, ite_eq_left hc, Pi.neg_apply, mul_comm] using! h

theorem integratingFactor_antitoneOn {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c)
    (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) :
    AntitoneOn (integratingFactor A B) (Icc 0 1) := by
  have hder := fun c (hc : c ∈ Ico (0 : ℝ) 1) ↦
    integratingFactor_hasDerivAt hA hB hApos (c := c) hc.2
  have hanti : AntitoneOn (integratingFactor A B) (Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun c hc ↦ (hder c hc).continuousAt.continuousWithinAt)
      (fun c hc ↦ (hder c (interior_subset hc)).differentiableAt.differentiableWithinAt)
    intro c hc
    have hc' : c ∈ Ico (0 : ℝ) 1 := interior_subset hc
    rw [(hder c hc').deriv]
    have hq := div_pos (hBpos c hc') (hApos c hc'.2)
    have hW := integratingFactor_nonneg A B c
    nlinarith
  intro a ha b hb hab
  rcases eq_or_lt_of_le hb.2 with h1 | hb1
  · rw [h1, integratingFactor_one]
    exact integratingFactor_nonneg A B a
  · exact hanti ⟨ha.1, hab.trans_lt hb1⟩ ⟨hb.1, hb1⟩ hab

theorem integratingFactor_continuousOn {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hApos : ∀ c < (1 : ℝ), 0 < A c) :
    ContinuousOn (integratingFactor A B) (Iio 1) :=
  fun _ hc ↦ (integratingFactor_hasDerivAt hA hB hApos hc).continuousAt.continuousWithinAt

/-- The nonnegative interior kernel associated with the negative derivative of the
integrating factor. -/
noncomputable def stationaryKernel (A B : ℝ → ℝ) (c : ℝ) : ℝ :=
  B c / A c * integratingFactor A B c

/-- The tail integral of the deficit of the source from its terminal value. -/
noncomputable def stationaryDeficitIntegral (A B S : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ s in c..1, stationaryKernel A B s * (S 1 - S s)

/-- The stationary weighted average, extended by the terminal source at and above the
endpoint. -/
noncomputable def stationaryAverage (A B S : ℝ → ℝ) (c : ℝ) : ℝ :=
  if c < 1 then S 1 - stationaryDeficitIntegral A B S c / integratingFactor A B c else S 1

section Kernel

variable {A B S : ℝ → ℝ}

theorem stationaryKernel_eq_deriv (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) {c : ℝ} (hc : c < 1) :
    stationaryKernel A B c = deriv (fun x ↦ -integratingFactor A B x) c := by
  simpa only [Pi.neg_apply, stationaryKernel, neg_mul, neg_neg] using!
    (integratingFactor_hasDerivAt hA hB hApos hc).neg.deriv.symm

theorem stationaryKernel_continuousOn (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) :
    ContinuousOn (stationaryKernel A B) (Iio 1) :=
  (hB.continuousOn.div hA.continuousOn (fun c hc ↦ (hApos c hc).ne')).mul
    (integratingFactor_continuousOn hA hB hApos)

theorem stationaryKernel_nonneg (hApos : ∀ c < (1 : ℝ), 0 < A c)
    (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ stationaryKernel A B c := by
  rcases eq_or_lt_of_le hc.2 with h1 | hc1
  · subst c
    simp [stationaryKernel]
  · exact mul_nonneg (div_pos (hBpos c ⟨hc.1, hc1⟩) (hApos c hc1)).le
      (integratingFactor_nonneg A B c)

theorem stationaryKernel_integrable (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    {c : ℝ} (hc : c < 1) : IntervalIntegrable (stationaryKernel A B) volume c 1 := by
  have hmono : MonotoneOn (fun x ↦ -integratingFactor A B x) (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (integratingFactor_antitoneOn hA hB hApos hBpos).neg
  have h01 : IntervalIntegrable (stationaryKernel A B) volume 0 1 := by
    apply hmono.intervalIntegrable_deriv.congr_uIoo
    intro x hx
    rw [uIoo_of_le zero_le_one] at hx
    exact (stationaryKernel_eq_deriv hA hB hApos hx.2).symm
  have h0c : IntervalIntegrable (stationaryKernel A B) volume 0 c :=
    ((stationaryKernel_continuousOn hA hB hApos).mono
      (fun x hx ↦ lt_of_le_of_lt hx.2 (max_lt zero_lt_one hc))).intervalIntegrable
  exact h0c.symm.trans h01

theorem stationaryKernel_mass_le (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    (∫ s in c..1, stationaryKernel A B s) ≤ integratingFactor A B c := by
  have hmono : MonotoneOn (fun x ↦ -integratingFactor A B x) (uIcc c 1) := by
    rw [uIcc_of_le hc.2.le]
    exact ((integratingFactor_antitoneOn hA hB hApos hBpos).mono
      (Icc_subset_Icc_left hc.1)).neg
  have h := hmono.intervalIntegral_deriv_mem_uIcc
  have hW := integratingFactor_nonneg A B c
  simp only [integratingFactor_one, neg_zero, zero_sub, neg_neg, uIcc_of_le hW] at h
  have heq : (∫ s in c..1, stationaryKernel A B s) =
      ∫ s in c..1, deriv (fun x ↦ -integratingFactor A B x) s :=
    integral_congr_Ioo_of_le hc.2.le (fun x hx ↦ stationaryKernel_eq_deriv hA hB hApos hx.2)
  rw [heq]
  exact h.2

theorem stationaryDeficitIntegral_integrable (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hS : Continuous S) {c : ℝ} (hc : c < 1) :
    IntervalIntegrable (fun s ↦ stationaryKernel A B s * (S 1 - S s)) volume c 1 :=
  (stationaryKernel_integrable hA hB hApos hBpos hc).mul_continuousOn
    (continuous_const.sub hS).continuousOn

theorem stationaryDeficitIntegral_hasDerivAt (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hS : Continuous S) {c : ℝ} (hc : c < 1) :
    HasDerivAt (stationaryDeficitIntegral A B S) (-(stationaryKernel A B c * (S 1 - S c))) c := by
  have hcont : ContinuousOn (fun s ↦ stationaryKernel A B s * (S 1 - S s)) (Iio 1) :=
    (stationaryKernel_continuousOn hA hB hApos).mul
    (continuous_const.sub hS).continuousOn
  exact integral_hasDerivAt_left (stationaryDeficitIntegral_integrable hA hB hApos hBpos hS hc)
    (hcont.stronglyMeasurableAtFilter isOpen_Iio c hc)
    (hcont.continuousAt (Iio_mem_nhds hc))

theorem stationaryAverage_hasDerivAt (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hS : Continuous S) {c : ℝ} (hc : c < 1) :
    HasDerivAt (stationaryAverage A B S)
      (B c / A c * (stationaryAverage A B S c - S c)) c := by
  have hW := integratingFactor_hasDerivAt hA hB hApos hc
  have hI := stationaryDeficitIntegral_hasDerivAt hA hB hApos hBpos hS hc
  have h := (hasDerivAt_const c (S 1)).sub
    (hI.div hW (integratingFactor_pos A B hc).ne')
  have heq : stationaryAverage A B S =ᶠ[𝓝 c]
      (fun x ↦ S 1 - stationaryDeficitIntegral A B S x / integratingFactor A B x) := by
    filter_upwards [eventually_lt_nhds hc] with x hx
    simp [stationaryAverage, hx]
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  dsimp [stationaryAverage, stationaryKernel]
  rw [ite_eq_left hc]
  field_simp [(integratingFactor_pos A B hc).ne', (hApos c hc).ne']
  ring

theorem stationaryAverage_bounds (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hS : Continuous S) (hmono : MonotoneOn S (Icc 0 1))
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    S c ≤ stationaryAverage A B S c ∧ stationaryAverage A B S c ≤ S 1 := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.le⟩
  have hW := integratingFactor_pos A B hc.2
  have hSc := hmono hcI ⟨zero_le_one, le_rfl⟩ hc.2.le
  have hI0 : 0 ≤ stationaryDeficitIntegral A B S c := by
    apply intervalIntegral.integral_nonneg hc.2.le
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hs.1, hs.2⟩
    exact mul_nonneg (stationaryKernel_nonneg hApos hBpos hsI)
      (sub_nonneg.mpr (hmono hsI ⟨zero_le_one, le_rfl⟩ hs.2))
  have hIle : stationaryDeficitIntegral A B S c ≤ integratingFactor A B c * (S 1 - S c) := by
    calc
      _ ≤ ∫ s in c..1, stationaryKernel A B s * (S 1 - S c) := by
        apply integral_mono_on hc.2.le
          (stationaryDeficitIntegral_integrable hA hB hApos hBpos hS hc.2)
          ((stationaryKernel_integrable hA hB hApos hBpos hc.2).mul_const _)
        intro s hs
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hs.1, hs.2⟩
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hmono hcI hsI hs.1) _)
          (stationaryKernel_nonneg hApos hBpos hsI)
      _ = (∫ s in c..1, stationaryKernel A B s) * (S 1 - S c) := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (stationaryKernel_mass_le hA hB hApos hBpos hc)
        (sub_nonneg.mpr hSc)
  simp only [stationaryAverage, ite_eq_left hc.2]
  constructor
  · have h := (div_le_iff₀ hW).mpr (by nlinarith [hIle] :
      stationaryDeficitIntegral A B S c ≤ (S 1 - S c) * integratingFactor A B c)
    linarith
  · exact sub_le_self _ (div_nonneg hI0 hW.le)

theorem stationaryAverage_continuous (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hS : Continuous S) (hmono : MonotoneOn S (Icc 0 1)) :
    Continuous (stationaryAverage A B S) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  rcases lt_trichotomy c 1 with hc | rfl | hc
  · exact (stationaryAverage_hasDerivAt hA hB hApos hBpos hS hc).continuousAt
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · have hlim := (hS.tendsto 1).mono_left (inf_le_left : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      have hsq : Tendsto (stationaryAverage A B S) (𝓝[<] 1) (𝓝 (S 1)) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
        · filter_upwards [self_mem_nhdsWithin,
            ((eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono inf_le_left)] with x
              hx1 hx0
          exact (stationaryAverage_bounds hA hB hApos hBpos hS hmono ⟨hx0.le, hx1⟩).1
        · filter_upwards [self_mem_nhdsWithin,
            ((eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono inf_le_left)] with x
              hx1 hx0
          exact (stationaryAverage_bounds hA hB hApos hBpos hS hmono ⟨hx0.le, hx1⟩).2
      simpa [ContinuousWithinAt, stationaryAverage] using hsq
    · have heq : stationaryAverage A B S =ᶠ[𝓝[>] 1] (fun _ ↦ S 1) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [stationaryAverage, not_lt.mpr (show (1 : ℝ) < x from hx).le]
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ S 1) (𝓝[>] 1) (𝓝 (S 1))).congr' heq.symm
      simpa [ContinuousWithinAt, stationaryAverage] using h
  · have heq : stationaryAverage A B S =ᶠ[𝓝 c] (fun _ ↦ S 1) := by
      filter_upwards [eventually_gt_nhds hc] with x hx
      simp [stationaryAverage, not_lt.mpr hx.le]
    simpa [stationaryAverage, not_lt.mpr hc.le] using continuousAt_const.congr_of_eventuallyEq heq

end Kernel

/-- The stationary first-order equation and terminal condition on the unit interval. -/
def IsTerminalStationaryProfile (A B μ f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 1 = μ 1 ∧
    ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt f (B c / A c * (f c - μ c)) c

theorem IsTerminalStationaryProfile.unique {A B μ f g : ℝ → ℝ}
    (hA : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c)
    (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (hf : IsTerminalStationaryProfile A B μ f) (hg : IsTerminalStationaryProfile A B μ g) :
    EqOn f g (Icc 0 1) := by
  have hmono : MonotoneOn (fun c ↦ (f c - g c) ^ 2) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun c ↦ 2 * (B c / A c) * (f c - g c) ^ 2)
      (convex_Icc 0 1) ((hf.1.sub hg.1).pow 2)
    · intro c hc
      rw [interior_Icc] at hc
      have hc' : c ∈ Ico (0 : ℝ) 1 := ⟨hc.1.le, hc.2⟩
      convert! ((hf.2.2 c hc').sub (hg.2.2 c hc')).pow 2 |>.hasDerivWithinAt using 1
      dsimp
      ring
    · intro c hc
      rw [interior_Icc] at hc
      exact mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (hB c ⟨hc.1.le, hc.2⟩) (hA c ⟨hc.1.le, hc.2⟩).le)) (sq_nonneg _)
  intro c hc
  have h := hmono hc ⟨zero_le_one, le_rfl⟩ hc.2
  change (f c - g c) ^ 2 ≤ (f 1 - g 1) ^ 2 at h
  rw [hf.2.1, hg.2.1] at h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  have hz : (f c - g c) ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem stationaryAverage_add_const (A B S : ℝ → ℝ) (δ c : ℝ) :
    stationaryAverage A B (fun x ↦ S x + δ) c = stationaryAverage A B S c + δ := by
  have hI : stationaryDeficitIntegral A B (fun x ↦ S x + δ) c =
      stationaryDeficitIntegral A B S c := by
    simp [stationaryDeficitIntegral]
  unfold stationaryAverage
  split_ifs
  · rw [hI]
    ring
  · ring

theorem stationaryAverage_mono {A B S T : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hS : Continuous S) (hT : Continuous T)
    (hST : ∀ c ∈ Icc (0 : ℝ) 1, S c ≤ T c) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    stationaryAverage A B S c ≤ stationaryAverage A B T c := by
  rcases eq_or_lt_of_le hc.2 with h1 | hc1
  · subst c
    simpa [stationaryAverage] using hST 1 ⟨zero_le_one, le_rfl⟩
  have hW := integratingFactor_pos A B hc1
  have hd : 0 ≤ T 1 - S 1 := sub_nonneg.mpr (hST 1 ⟨zero_le_one, le_rfl⟩)
  have hI : stationaryDeficitIntegral A B T c ≤ stationaryDeficitIntegral A B S c +
      (T 1 - S 1) * integratingFactor A B c := by
    calc
      _ ≤ ∫ x in c..1, stationaryKernel A B x * (S 1 - S x) +
          stationaryKernel A B x * (T 1 - S 1) := by
        apply integral_mono_on hc1.le
          (stationaryDeficitIntegral_integrable hA hB hApos hBpos hT hc1)
          ((stationaryDeficitIntegral_integrable hA hB hApos hBpos hS hc1).add
            ((stationaryKernel_integrable hA hB hApos hBpos hc1).mul_const _))
        intro x hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hx.1, hx.2⟩
        nlinarith [mul_nonneg (stationaryKernel_nonneg hApos hBpos hxI)
          (sub_nonneg.mpr (hST x hxI))]
      _ = stationaryDeficitIntegral A B S c +
          (T 1 - S 1) * (∫ x in c..1, stationaryKernel A B x) := by
        rw [integral_add (stationaryDeficitIntegral_integrable hA hB hApos hBpos hS hc1)
          ((stationaryKernel_integrable hA hB hApos hBpos hc1).mul_const _),
          intervalIntegral.integral_mul_const]
        dsimp [stationaryDeficitIntegral]
        ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
        (stationaryKernel_mass_le hA hB hApos hBpos ⟨hc.1, hc1⟩) hd) _
  have hdiv : stationaryDeficitIntegral A B T c / integratingFactor A B c ≤
      stationaryDeficitIntegral A B S c / integratingFactor A B c + (T 1 - S 1) := by
    apply (div_le_iff₀ hW).mpr
    have heq : (stationaryDeficitIntegral A B S c / integratingFactor A B c + (T 1 - S 1)) *
        integratingFactor A B c =
        stationaryDeficitIntegral A B S c + (T 1 - S 1) * integratingFactor A B c := by
      field_simp
    rw [heq]
    exact hI
  simp only [stationaryAverage, ite_eq_left hc1]
  linarith

theorem stationaryAverage_stability {A B S T : ℝ → ℝ} {δ : ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hApos : ∀ c < (1 : ℝ), 0 < A c) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hS : Continuous S) (hT : Continuous T)
    (hST : ∀ c ∈ Icc (0 : ℝ) 1, |S c - T c| ≤ δ) :
    ∀ c ∈ Icc (0 : ℝ) 1, |stationaryAverage A B S c - stationaryAverage A B T c| ≤ δ := by
  intro c hc
  have hTc : Continuous (fun x ↦ T x + δ) := hT.add continuous_const
  have hSc : Continuous (fun x ↦ S x + δ) := hS.add continuous_const
  have hu := stationaryAverage_mono hA hB hApos hBpos hS hTc
    (fun x hx ↦ by linarith [(abs_le.mp (hST x hx)).2]) hc
  have hl := stationaryAverage_mono hA hB hApos hBpos hT hSc
    (fun x hx ↦ by linarith [(abs_le.mp (hST x hx)).1]) hc
  rw [stationaryAverage_add_const] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OptimizationDynamics.TransportDamping
