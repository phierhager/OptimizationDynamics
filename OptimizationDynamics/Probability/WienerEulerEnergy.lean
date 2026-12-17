/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEulerIntegrals
import Mathlib.Tactic.NormNum.RealSqrt
public import OptimizationDynamics.Probability.WienerIntervals

/-! # Original Euler coefficient-error energies

The original filtered stochastic-calculus components are the attributed
proved [mathfin2026calculus] ports; all finite Euler classes and comparisons
are formed on the original Wiener probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The original initial-band class is the exact sum of its consecutive original grid-band classes.
-/
theorem wienerBandIntegrand_grid_sum (T h : ℝ≥0) (N : ℕ)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerBandIntegrand T 0 (wienerEulerTime h N) φ =
      ∑ k : Fin N, wienerBandIntegrand T (wienerEulerTime h k.val)
        (wienerEulerTime h (k.val + 1)) φ := by
  induction N with
  | zero => simp [wienerEulerTime, wienerBandIntegrand, MathFin.FilteredIto.CommonStopping.band]
  | succ N hn =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← hn]
    dsimp [wienerBandIntegrand, MathFin.FilteredIto.CommonStopping.band]
    abel

/-- Finite L2 energies add exactly for original representatives with pairwise almost-everywhere
disjoint support.
-/
theorem lp_two_norm_sum_sq_of_ae_disjoint {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (s : Finset ι) (φ : ι → Lp ℝ 2 μ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ᵐ z ∂μ, φ i z = 0 ∨ φ j z = 0) :
    ‖∑ i ∈ s, φ i‖ ^ 2 = ∑ i ∈ s, ‖φ i‖ ^ 2 := by
  classical
  have horth (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hne : i ≠ j) :
      inner ℝ (φ i) (φ j) = 0 := by
    rw [L2.inner_def]
    have heq : (fun z ↦ inner ℝ (φ i z) (φ j z)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdisj i hi j hj hne] with z hz
      rcases hz with hi | hj
      · rw [hi, inner_zero_left]
      · rw [hj, inner_zero_right]
    rw [integral_congr_ae heq, integral_zero]
  clear hdisj
  revert horth
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s hi ih =>
    intro ho
    have his : inner ℝ (φ i) (∑ j ∈ s, φ j) = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j hj
      exact ho i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun hij ↦ hi (hij ▸ hj))
    have hpy : ‖φ i + ∑ j ∈ s, φ j‖ ^ 2 = ‖φ i‖ ^ 2 + ‖∑ j ∈ s, φ j‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (φ i) (∑ j ∈ s, φ j) his
    rw [Finset.sum_insert hi, hpy,
      ih (fun j hj k hk hne ↦ ho j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hne), Finset.sum_insert hi]

/-- A raw original band representative gives the actual native predictable class energy. -/
theorem predictable_band_rep_norm_sq (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (ψ : PredictableL2 wienerMeasure wienerFiltration T)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hψ : ⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      (Set.Ioc a b ×ˢ Set.univ).indicator (Function.uncurry f)) :
    ‖ψ‖ ^ 2 = ∫ s in Set.Ioc a b, ∫ ω, f s ω ^ 2 ∂wienerMeasure ∂brownianTimeMeasure := by
  let S := Set.Ioc a b ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
  have hBand : wienerBandIntegrand T a b ψ = ψ := by
    apply Lp.ext
    filter_upwards [wienerBandIntegrand_ae T a b hab ψ, hψ] with z hz hψz
    change wienerBandIntegrand T a b ψ z = S.indicator (fun z ↦ ψ z) z at hz
    change ψ z = S.indicator (Function.uncurry f) z at hψz
    by_cases hm : z ∈ S
    · simpa only [Set.indicator_of_mem hm] using hz
    · rw [Set.indicator_of_notMem hm] at hz hψz
      exact hz.trans hψz.symm
  let F := fun s ω ↦ S.indicator (Function.uncurry f) (s, ω)
  have hrep : ⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] Function.uncurry F := hψ
  calc
    _ = ‖wienerBandIntegrand T a b ψ‖ ^ 2 := congrArg (fun x ↦ ‖x‖ ^ 2) hBand.symm
    _ = ∫ s in Set.Ioc a b, ∫ ω, F s ω ^ 2 ∂wienerMeasure ∂brownianTimeMeasure :=
      wienerBandIntegrand_norm_sq_of_ae T a b hab hbT ψ F hrep
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      have hm : (s, ω) ∈ S := ⟨hs, Set.mem_univ ω⟩
      change (S.indicator (Function.uncurry f) (s, ω)) ^ 2 = _
      rw [Set.indicator_of_mem hm]
      rfl

/-- The actual local coefficient-error class between the original coefficient and its frozen Euler
step.
-/
noncomputable def wienerEulerDefectStep (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  wienerBandIntegrand T (wienerEulerTime h n) (wienerEulerTime h (n + 1)) φ -
    wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg

/-- The actual cumulative original coefficient error up to the final grid time. -/
noncomputable def wienerEulerDefectIntegrand (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  wienerBandIntegrand T 0 (wienerEulerTime h N) φ - wienerEulerIntegrand T hb hσ h x₀ N hNT hg

/-- The local class has its original time-band coefficient-difference representative. -/
theorem wienerEulerDefectStep_ae (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hφ : ⇑φ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] Function.uncurry f) :
    ⇑(wienerEulerDefectStep T hb hσ h x₀ n hnT hg φ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
      (Set.Ioc (wienerEulerTime h n) (wienerEulerTime h (n + 1)) ×ˢ Set.univ).indicator
        (fun z ↦ f z.1 z.2 - g (wienerEulerState b σ h x₀ n z.2)) := by
  let S := Set.Ioc (wienerEulerTime h n) (wienerEulerTime h (n + 1)) ×ˢ
    (Set.univ : Set C(ℝ≥0, ℝ))
  filter_upwards [Lp.coeFn_sub
      (wienerBandIntegrand T (wienerEulerTime h n) (wienerEulerTime h (n + 1)) φ)
      (wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg),
    wienerBandIntegrand_ae T (wienerEulerTime h n) (wienerEulerTime h (n + 1))
      (wienerEulerTime_mono h (Nat.le_succ n)) φ,
    wienerEulerCoefficientStep_ae T hb hσ h x₀ n hnT hg, hφ] with z hsub hband hs hφz
  change wienerEulerDefectStep T hb hσ h x₀ n hnT hg φ z =
    S.indicator (fun z ↦ f z.1 z.2 - g (wienerEulerState b σ h x₀ n z.2)) z
  change wienerBandIntegrand T (wienerEulerTime h n) (wienerEulerTime h (n + 1)) φ z =
    S.indicator (fun z ↦ φ z) z at hband
  change wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg z =
    S.indicator (fun z ↦ g (wienerEulerState b σ h x₀ n z.2)) z at hs
  rw [show wienerEulerDefectStep T hb hσ h x₀ n hnT hg φ z =
    wienerBandIntegrand T (wienerEulerTime h n) (wienerEulerTime h (n + 1)) φ z -
      wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg z from hsub, hband, hs]
  by_cases hm : z ∈ S
  · simp only [Set.indicator_of_mem hm]
    exact congrArg (fun x : ℝ ↦ x - g (wienerEulerState b σ h x₀ n z.2)) hφz
  · simp only [Set.indicator_of_notMem hm, sub_self]

/-- Every actual local Euler coefficient error vanishes outside its own original time cell. -/
theorem wienerEulerDefectStep_support (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∀ᵐ z ∂MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration,
      z.1 ∉ Set.Ioc (wienerEulerTime h n) (wienerEulerTime h (n + 1)) →
        wienerEulerDefectStep T hb hσ h x₀ n hnT hg φ z = 0 := by
  have hr := wienerEulerDefectStep_ae T hb hσ h x₀ n hnT hg φ
    (fun s ω ↦ φ (s, ω)) (Filter.EventuallyEq.refl _ _)
  filter_upwards [hr] with z hz hnot
  have hm : z ∉ Set.Ioc (wienerEulerTime h n) (wienerEulerTime h (n + 1)) ×ˢ Set.univ :=
    fun hmem ↦ hnot hmem.1
  rw [hz, Set.indicator_of_notMem hm]

/-- The actual cumulative coefficient error is the sum of its original local error classes. -/
theorem wienerEulerDefectIntegrand_eq_sum (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hg φ =
      ∑ k : Fin N, wienerEulerDefectStep T hb hσ h x₀ k.val
        ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg φ := by
  unfold wienerEulerDefectIntegrand wienerEulerIntegrand wienerEulerDefectStep
  rw [Finset.sum_sub_distrib, ← wienerBandIntegrand_grid_sum]

/-- The original cumulative coefficient-error energy is exactly the sum of disjoint local energies.
-/
theorem wienerEulerDefectIntegrand_norm_sq (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hg φ‖ ^ 2 =
      ∑ k : Fin N, ‖wienerEulerDefectStep T hb hσ h x₀ k.val
        ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg φ‖ ^ 2 := by
  rw [wienerEulerDefectIntegrand_eq_sum]
  apply lp_two_norm_sum_sq_of_ae_disjoint
  intro i _hi j _hj hne
  filter_upwards [wienerEulerDefectStep_support T hb hσ h x₀ i.val
      ((wienerEulerTime_mono h (Nat.succ_le_of_lt i.isLt)).trans hNT) hg φ,
    wienerEulerDefectStep_support T hb hσ h x₀ j.val
      ((wienerEulerTime_mono h (Nat.succ_le_of_lt j.isLt)).trans hNT) hg φ] with z hi hj
  by_cases hzi : z.1 ∈ Set.Ioc (wienerEulerTime h i.val) (wienerEulerTime h (i.val + 1))
  · right
    apply hj
    intro hzj
    have hval : i.val ≠ j.val := fun hij ↦ hne (Fin.ext hij)
    rcases lt_or_gt_of_ne hval with hij | hji
    · exact not_lt_of_ge
        (hzi.2.trans (wienerEulerTime_mono h (Nat.succ_le_of_lt hij))) hzj.1
    · exact not_lt_of_ge
        (hzj.2.trans (wienerEulerTime_mono h (Nat.succ_le_of_lt hji))) hzi.1
  · exact Or.inl (hi hzi)

/-- A bound on actual original slice moments bounds the native supported-class energy by band
length. The required time-mean integrability is derived from the actual predictable L2 class.
-/
theorem predictable_band_rep_norm_sq_le (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (ψ : PredictableL2 wienerMeasure wienerFiltration T)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hψ : ⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      (Set.Ioc a b ×ˢ Set.univ).indicator (Function.uncurry f))
    (C : ℝ) (hC : ∀ s ∈ Set.Ioc a b, (∫ ω, f s ω ^ 2 ∂wienerMeasure) ≤ C) :
    ‖ψ‖ ^ 2 ≤ C * ((b : ℝ) - a) := by
  let S := Set.Ioc a b ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
  have hBand : wienerBandIntegrand T a b ψ = ψ := by
    apply Lp.ext
    filter_upwards [wienerBandIntegrand_ae T a b hab ψ, hψ] with z hz hψz
    change wienerBandIntegrand T a b ψ z = S.indicator (fun z ↦ ψ z) z at hz
    change ψ z = S.indicator (Function.uncurry f) z at hψz
    by_cases hm : z ∈ S
    · simpa only [Set.indicator_of_mem hm] using hz
    · rw [Set.indicator_of_notMem hm] at hz hψz
      exact hz.trans hψz.symm
  let F := fun s ω ↦ S.indicator (Function.uncurry f) (s, ω)
  have hrep : ⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] Function.uncurry F := hψ
  have hCF (s : ℝ≥0) (hs : s ∈ Set.Ioc a b) : (∫ ω, F s ω ^ 2 ∂wienerMeasure) ≤ C := by
    calc
      _ = ∫ ω, f s ω ^ 2 ∂wienerMeasure := by
        apply integral_congr_ae
        apply ae_of_all
        intro ω
        have hm : (s, ω) ∈ S := ⟨hs, Set.mem_univ ω⟩
        change (S.indicator (Function.uncurry f) (s, ω)) ^ 2 = _
        rw [Set.indicator_of_mem hm]
        rfl
      _ ≤ C := hC s hs
  have hbound := wienerBandIntegrand_norm_sq_le T a b hab hbT ψ F hrep C hCF
  rw [hBand] at hbound
  exact hbound

/-- A Lipschitz coefficient difference is controlled by two original state differences. -/
private theorem lipschitz_sq_sub_split_le {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (x u z : ℝ) :
    (g x - g z) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * ((x - u) ^ 2 + (u - z) ^ 2) := by
  have hd : |g x - g z| ≤ (L : ℝ) * |x - z| := by
    simpa only [Real.dist_eq] using hg.dist_le_mul x z
  have hsq : (g x - g z) ^ 2 ≤ (L : ℝ) ^ 2 * (x - z) ^ 2 := by
    calc
      _ = |g x - g z| ^ 2 := (sq_abs _).symm
      _ ≤ ((L : ℝ) * |x - z|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = _ := by rw [mul_pow, sq_abs]
  have hsplit : (x - z) ^ 2 ≤ 2 * ((x - u) ^ 2 + (u - z) ^ 2) := by
    nlinarith [sq_nonneg ((x - u) - (u - z))]
  exact hsq.trans ((mul_le_mul_of_nonneg_left hsplit (sq_nonneg (L : ℝ))).trans_eq (by ring))

/-- Original L2 state data give the coefficient-error second moment bound, with all integrability
derived.
-/
theorem wiener_lipschitz_split_second_moment_le {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {Y U Z : C(ℝ≥0, ℝ) → ℝ}
    (hYm : StronglyMeasurable Y) (hZm : StronglyMeasurable Z)
    (hY : MemLp Y 2 wienerMeasure) (hU : MemLp U 2 wienerMeasure)
    (hZ : MemLp Z 2 wienerMeasure) :
    (∫ ω, (g (Y ω) - g (Z ω)) ^ 2 ∂wienerMeasure) ≤
      2 * (L : ℝ) ^ 2 * ((∫ ω, (Y ω - U ω) ^ 2 ∂wienerMeasure) +
        ∫ ω, (U ω - Z ω) ^ 2 ∂wienerMeasure) := by
  have hDiff := (wiener_lipschitz_comp_moments hg hYm hY).1.sub
    (wiener_lipschitz_comp_moments hg hZm hZ).1
  have hA := hY.sub hU
  have hB := hU.sub hZ
  have hR : Integrable (fun ω ↦ (2 * (L : ℝ) ^ 2) *
      ((Y ω - U ω) ^ 2 + (U ω - Z ω) ^ 2)) wienerMeasure :=
    (hA.integrable_sq.add hB.integrable_sq).const_mul _
  calc
    _ ≤ ∫ ω, (2 * (L : ℝ) ^ 2) * ((Y ω - U ω) ^ 2 + (U ω - Z ω) ^ 2)
        ∂wienerMeasure :=
      integral_mono_ae hDiff.integrable_sq hR
        (ae_of_all _ fun ω ↦ lipschitz_sq_sub_split_le hg (Y ω) (U ω) (Z ω))
    _ = (2 * (L : ℝ) ^ 2) * ∫ ω, (Y ω - U ω) ^ 2 + (U ω - Z ω) ^ 2 ∂wienerMeasure :=
      integral_const_mul _ _
    _ = _ := congrArg (fun x : ℝ ↦ (2 * (L : ℝ) ^ 2) * x)
      (integral_add hA.integrable_sq hB.integrable_sq)

/-- Original solution time regularity and raw Lipschitz data give the actual local Euler
coefficient-error energy. The solution and original Euler state moments used in the estimate are
derived.
-/
theorem wienerEulerDefectStep_energy_le (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T)
    (hφ : ⇑φ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun z ↦ g (X z.1 z.2))
    (C : ℝ) (hC : 0 ≤ C)
    (hinc : ∀ a d : ℝ≥0, a ≤ d → d ≤ T →
      (∫ ω, (X d ω - X a ω) ^ 2 ∂wienerMeasure) ≤ C * ((d : ℝ) - a)) :
    ‖wienerEulerDefectStep T hb hσ h x₀ n hnT hg φ‖ ^ 2 ≤
      2 * (Lg : ℝ) ^ 2 * (C * (h : ℝ) ^ 2 + (h : ℝ) *
        ∫ ω, (X (wienerEulerTime h n) ω - wienerEulerState b σ h x₀ n ω) ^ 2 ∂wienerMeasure) := by
  obtain ⟨K, _hK, hXbounds⟩ := hX.exists_uniform_second_moment hb
  have htnT : wienerEulerTime h n ≤ T := (wienerEulerTime_mono h (Nat.le_succ n)).trans hnT
  have hXm (s : ℝ≥0) : StronglyMeasurable (X s) :=
    (hX.predictable.stronglyAdapted s).mono (wienerFiltration.le s)
  have hZm : StronglyMeasurable (wienerEulerState b σ h x₀ n) :=
    (wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
      h x₀ n).stronglyMeasurable.mono (wienerFiltration.le _)
  let e := ∫ ω, (X (wienerEulerTime h n) ω - wienerEulerState b σ h x₀ n ω) ^ 2 ∂wienerMeasure
  have hpoint (s : ℝ≥0)
      (hs : s ∈ Set.Ioc (wienerEulerTime h n) (wienerEulerTime h (n + 1))) :
      (∫ ω, (g (X s ω) - g (wienerEulerState b σ h x₀ n ω)) ^ 2 ∂wienerMeasure) ≤
        2 * (Lg : ℝ) ^ 2 * (C * (h : ℝ) + e) := by
    have hsT := hs.2.trans hnT
    have hsplit := wiener_lipschitz_split_second_moment_le hg (hXm s) hZm
      (hXbounds s hsT).1 (hXbounds (wienerEulerTime h n) htnT).1
      (wienerEulerState_memLp hb hσ h x₀ n)
    have hstep : (s : ℝ) - wienerEulerTime h n ≤ (h : ℝ) := by
      have hs' : (s : ℝ) ≤ (wienerEulerTime h (n + 1) : ℝ) := hs.2
      rw [wienerEulerTime_succ, NNReal.coe_add] at hs'
      linarith
    have htime : (∫ ω, (X s ω - X (wienerEulerTime h n) ω) ^ 2 ∂wienerMeasure) ≤
        C * (h : ℝ) :=
      (hinc (wienerEulerTime h n) s hs.1.le hsT).trans
        (mul_le_mul_of_nonneg_left hstep hC)
    exact hsplit.trans (mul_le_mul_of_nonneg_left (add_le_add htime le_rfl)
      (show 0 ≤ (2 : ℝ) * (Lg : ℝ) ^ 2 by positivity))
  have hrepr := wienerEulerDefectStep_ae T hb hσ h x₀ n hnT hg φ
    (fun s ω ↦ g (X s ω)) hφ
  have hnorm := predictable_band_rep_norm_sq_le T (wienerEulerTime h n)
    (wienerEulerTime h (n + 1)) (wienerEulerTime_mono h (Nat.le_succ n)) hnT
    (wienerEulerDefectStep T hb hσ h x₀ n hnT hg φ)
    (fun s ω ↦ g (X s ω) - g (wienerEulerState b σ h x₀ n ω)) hrepr
    (2 * (Lg : ℝ) ^ 2 * (C * (h : ℝ) + e)) hpoint
  calc
    _ ≤ (2 * (Lg : ℝ) ^ 2 * (C * (h : ℝ) + e)) *
        ((wienerEulerTime h (n + 1) : ℝ) - wienerEulerTime h n) := hnorm
    _ = _ := by
      rw [wienerEulerTime_succ, NNReal.coe_add]
      dsimp [e]
      ring

/-- Disjoint original local error energies give the cumulative coefficient-error bound. -/
theorem wienerEulerDefectIntegrand_energy_le (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (φ : PredictableL2 wienerMeasure wienerFiltration T)
    (hφ : ⇑φ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun z ↦ g (X z.1 z.2))
    (C : ℝ) (hC : 0 ≤ C)
    (hinc : ∀ a d : ℝ≥0, a ≤ d → d ≤ T →
      (∫ ω, (X d ω - X a ω) ^ 2 ∂wienerMeasure) ≤ C * ((d : ℝ) - a)) :
    ‖wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hg φ‖ ^ 2 ≤
      2 * (Lg : ℝ) ^ 2 * (C * (N : ℝ) * (h : ℝ) ^ 2 + (h : ℝ) *
        ∑ k : Fin N, ∫ ω, (X (wienerEulerTime h k.val) ω -
          wienerEulerState b σ h x₀ k.val ω) ^ 2 ∂wienerMeasure) := by
  let e := fun k : Fin N ↦ ∫ ω, (X (wienerEulerTime h k.val) ω -
    wienerEulerState b σ h x₀ k.val ω) ^ 2 ∂wienerMeasure
  calc
    _ = ∑ k : Fin N, ‖wienerEulerDefectStep T hb hσ h x₀ k.val
        ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg φ‖ ^ 2 :=
      wienerEulerDefectIntegrand_norm_sq T hb hσ h x₀ N hNT hg φ
    _ ≤ ∑ k : Fin N, 2 * (Lg : ℝ) ^ 2 * (C * (h : ℝ) ^ 2 + (h : ℝ) * e k) := by
      apply Finset.sum_le_sum
      intro k _hk
      exact wienerEulerDefectStep_energy_le T hb hσ h x₀ k.val
        ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT)
        hX hg φ hφ C hC hinc
    _ = ∑ k : Fin N, ((2 * (Lg : ℝ) ^ 2 * C * (h : ℝ) ^ 2) +
        (2 * (Lg : ℝ) ^ 2 * (h : ℝ)) * e k) := by
      apply Finset.sum_congr rfl
      intro k _hk
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      dsimp [e]
      ring

end OptimizationDynamics
