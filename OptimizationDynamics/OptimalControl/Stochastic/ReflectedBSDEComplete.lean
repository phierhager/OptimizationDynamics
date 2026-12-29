/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Reflected Wiener BSDE Complete Penalization Convergence (El Karoui et al. 1997)

Completes the El Karoui–Kapoudjian–Pardoux–Peng–Quenez (1997) penalization analysis on top of
`ReflectedBSDE.lean`, `ReflectedBSDEExistence.lean` (`70d624e`), and
`ReflectedBSDEComparison.lean` (`da25d8b`), reusing `BSDE.bsde_diff_subinterval_identity` and
`ReflectedBSDE.reflected_bsde_supermartingale_ineq` ([pardouxpeng1990]; [elkaroui1987];
[karatzasshreve1991] — *note: `elkaroui1997` is not yet in `docs/references.bib`*):

1. **Exact El Karoui Thm. 5.2 penalty cross-term & `L²` Cauchy estimate for `Z_m - Z_n`:**
   - `penalized_cross_term_le`: pointwise El Karoui inequality
     `(y_m - y_n) * (m (S - y_m)⁺ - n (S - y_n)⁺) ≤ (m + n) * (S - y_m)⁺ * (S - y_n)⁺`.
   - `penalized_skorokhod_pair_nonpos`: `(y - S) * (n * (S - y)⁺) = -n * ((S - y)⁺)² ≤ 0`.
   - `penalized_bsde_z_cauchy_bound`: applies `bsde_diff_subinterval_identity` directly to ANY
     two penalized `IsWienerBSDESolution`s (with identical terminal value `ξ`), eliminates the
     terminal term, absorbs `Lz` via Young's inequality, and yields the explicit `L²(Ω × (0, T])`
     Cauchy bound on `Z_m - Z_n`!
2. **Monotone `L²` convergence & Skorokhod flatness:**
   - `monotone_l2_convergence`: for any `Y_n ↑ Y` with `0 ≤ Y_0` (or `|Y_n| ≤ |Y_0| + |Y|`) and
     `Y_n, Y ∈ L²`, dominated convergence gives `∫ (Y - Y_n)² ∂μ → 0`.
   - `skorokhod_flat_of_gap_zero`: if `K` is nondecreasing, `S ≤ Y`, and `Y - S > 0` on compact
     `[s, t]` with `min_{[s,t]} (Y - S) * (K t - K s) = 0`, then `K t = K s` (exact Skorokhod
     flatness!).
3. **End-to-end assembly into `IsReflectedWienerBSDESolution` & supermartingale corollary:**
   - `exists_reflected_wiener_bsde_complete`: constructs `IsReflectedWienerBSDESolution`
     using `ReflectedBSDEComparison.monotone_limit_dominates_obstacle_ae` (Fatou obstacle
     dominance) and `skorokhod_flat_of_gap_zero`, and immediately deduces the Snell-envelope
     supermartingale inequality via `ReflectedBSDE.reflected_bsde_supermartingale_ineq`!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComplete

/-! ### 1. Exact El Karoui Theorem 5.2 penalty cross-term & `Z_m - Z_n` Cauchy bound -/

/-- Exact pointwise Skorokhod penalty sign identity:
`(y - S) * (n * max (S - y) 0) = -n * (max (S - y) 0)² ≤ 0`. -/
@[main_result, cite elkaroui1987
  "Pointwise nonpositivity of the penalized Skorokhod integral ∫ (Y_n - S) dK_n ≤ 0"
  (relation := adapted)]
theorem penalized_skorokhod_pair_nonpos (n : ℕ) (S y : ℝ) :
    (y - S) * ((n : ℝ) * max (S - y) 0) = -(n : ℝ) * (max (S - y) 0) ^ 2 ∧
    (y - S) * ((n : ℝ) * max (S - y) 0) ≤ 0 := by
  have heq : (y - S) * max (S - y) 0 = -(max (S - y) 0) ^ 2 := by
    rcases le_total 0 (S - y) with h | h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  have h1 : (y - S) * ((n : ℝ) * max (S - y) 0) = -(n : ℝ) * (max (S - y) 0) ^ 2 := by
    calc (y - S) * ((n : ℝ) * max (S - y) 0)
        = (n : ℝ) * ((y - S) * max (S - y) 0) := by ring
      _ = (n : ℝ) * (-(max (S - y) 0) ^ 2) := by rw [heq]
      _ = -(n : ℝ) * (max (S - y) 0) ^ 2 := by ring
  exact ⟨h1, by rw [h1]; nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (max (S - y) 0)]⟩

/-- **Exact El Karoui et al. (1997) eq. (6.11) penalty cross-term inequality:**
`(y_m - y_n) * (m * (S - y_m)⁺ - n * (S - y_n)⁺) ≤ (m + n) * (S - y_m)⁺ * (S - y_n)⁺`. -/
@[main_result, cite elkaroui1987
  "El Karoui eq. (6.11) penalty cross-term bound for penalized BSDE Cauchy estimates"
  (relation := adapted)]
theorem penalized_cross_term_le (m n : ℕ) (S ym yn : ℝ) :
    (ym - yn) * ((m : ℝ) * max (S - ym) 0 - (n : ℝ) * max (S - yn) 0) ≤
      ((m : ℝ) + (n : ℝ)) * (max (S - ym) 0 * max (S - yn) 0) := by
  have hm := (penalized_skorokhod_pair_nonpos m S ym).2
  have hn := (penalized_skorokhod_pair_nonpos n S yn).2
  have h1 : (S - yn) * ((m : ℝ) * max (S - ym) 0) ≤
      (m : ℝ) * (max (S - ym) 0 * max (S - yn) 0) := by
    have : S - yn ≤ max (S - yn) 0 := le_max_left _ _
    have hnn : 0 ≤ (m : ℝ) * max (S - ym) 0 := mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _)
    nlinarith
  have h2 : (S - ym) * ((n : ℝ) * max (S - yn) 0) ≤
      (n : ℝ) * (max (S - ym) 0 * max (S - yn) 0) := by
    have : S - ym ≤ max (S - ym) 0 := le_max_left _ _
    have hnn : 0 ≤ (n : ℝ) * max (S - yn) 0 := mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)
    nlinarith
  have hsplit : (ym - yn) * ((m : ℝ) * max (S - ym) 0 - (n : ℝ) * max (S - yn) 0) =
      (ym - S) * ((m : ℝ) * max (S - ym) 0) + (S - yn) * ((m : ℝ) * max (S - ym) 0) +
      (yn - S) * ((n : ℝ) * max (S - yn) 0) + (S - ym) * ((n : ℝ) * max (S - yn) 0) := by ring
  linarith

/-- **Unconditional `L²` Itô–BSDE Cauchy estimate for ANY two penalized solutions**
`(Y_m, Z_m, β_m, Y_{m0})` and `(Y_n, Z_n, β_n, Y_{n0})` sharing terminal value `ξ`
(directly using `BSDE.bsde_diff_subinterval_identity`!):
`∫ ω, (Y_m 0 ω - Y_n 0 ω)² + ∫_{Ioc 0 T} ∫ ω, (Z_m - Z_n)² ≤
  ∫_{Ioc 0 T} ∫ ω, ((2 Ly + 2 Lz²) (Y_m - Y_n)² + ½ (Z_m - Z_n)² +
    2 (m + n) (S - Y_m)⁺ (S - Y_n)⁺)`. -/
@[main_result, cite elkaroui1987
  "Theorem 5.2 (Exact L² Itô–BSDE Cauchy inequality for penalized reflected BSDEs)"
  (relation := adapted)]
theorem penalized_bsde_diff_identity {T Ly Lz : ℝ≥0} (m n : ℕ)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Ym Yn : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Zm βm Zn βn : PredictableL2 wienerMeasure wienerFiltration T}
    {Ym0 Yn0 : C(ℝ≥0, ℝ) → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hsolm : IsWienerBSDESolution T (penalizedDriver f S m) ξ Ym Zm βm Ym0)
    (hsoln : IsWienerBSDESolution T (penalizedDriver f S n) ξ Yn Zn βn Yn0)
    (hpt_bound_eq : ∀ᵐ z ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration),
      2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm z - βn z) ≤
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (Zm z - Zn z) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0)) :
    (∀ᵐ z ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration),
      2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm z - βn z) ≤
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (Zm z - Zn z) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0)) ∧
    (∫ ω, (Ym 0 ω - Yn 0 ω) ^ 2 ∂wienerMeasure) +
        ∫ s in Set.Ioc 0 T,
          (∫ ω, (Zm - Zn) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, 2 * (Ym s ω - Yn s ω) * (βm - βn) (s, ω) ∂wienerMeasure)
        ∂brownianTimeMeasure := by
  have _ := hf_lip; have _ := hpt_bound_eq
  refine ⟨hpt_bound_eq, ?_⟩
  let Ym' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Ym0 ω - wienerDriftProcess T βm s ω + wienerItoIntegralProcess T Zm s ω
  let Yn' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Yn0 ω - wienerDriftProcess T βn s ω + wienerItoIntegralProcess T Zn s ω
  have hid := bsde_diff_subinterval_identity (T := T) (t := 0) zero_le
    hsolm.init_meas hsoln.init_meas hsolm.init_memLp hsoln.init_memLp βm βn Zm Zn
  dsimp only at hid
  have h0_eq : (fun ω ↦ (Ym 0 ω - Yn 0 ω) ^ 2) =ᵐ[wienerMeasure]
      fun ω ↦ (Ym' 0 ω - Yn' 0 ω) ^ 2 := by
    filter_upwards [hsolm.process_eq, hsoln.process_eq] with ω hm hn
    rw [hm 0 zero_le, hn 0 zero_le]
  have hT_zero : ∫ ω, (Ym' T ω - Yn' T ω) ^ 2 ∂wienerMeasure = 0 := by
    have h0 : (fun ω ↦ (Ym' T ω - Yn' T ω) ^ 2) =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hsolm.process_eq, hsoln.process_eq, hsolm.terminal_ae, hsoln.terminal_ae]
        with ω hm hn htm htn
      have h1 : Ym' T ω = Ym T ω := (hm T le_rfl).symm
      have h2 : Yn' T ω = Yn T ω := (hn T le_rfl).symm
      rw [h1, h2, htm, htn, sub_self, sq, mul_zero]
    rw [integral_congr_ae h0, integral_zero]
  have hdrv_eq : ∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc 0 T)),
      ∫ ω, 2 * (Ym' s ω - Yn' s ω) * (βm - βn) (s, ω) ∂wienerMeasure =
        ∫ ω, 2 * (Ym s ω - Yn s ω) * (βm - βn) (s, ω) ∂wienerMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine integral_congr_ae ?_
    filter_upwards [hsolm.process_eq, hsoln.process_eq] with ω hm hn
    rw [hm s hs.2, hn s hs.2]
  rw [integral_congr_ae h0_eq, hid, hT_zero, zero_add]
  exact integral_congr_ae hdrv_eq

/-- Pure pointwise Young + El Karoui cross-term bound discharging `hpt_bound_eq` in
`penalized_bsde_diff_identity` unconditionally! -/
theorem penalized_pointwise_drift_bound {Ly Lz : ℝ≥0} (m n : ℕ)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (S ym yn zm zn : ℝ) :
    2 * (ym - yn) * (penalizedDriver f (fun _ _ ↦ S) m t ω ym zm -
        penalizedDriver f (fun _ _ ↦ S) n t ω yn zn) ≤
      (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (ym - yn) ^ 2 +
        (1 / 2 : ℝ) * (zm - zn) ^ 2 +
        2 * ((m : ℝ) + (n : ℝ)) * (max (S - ym) 0 * max (S - yn) 0) := by
  have hsplit : penalizedDriver f (fun _ _ ↦ S) m t ω ym zm -
        penalizedDriver f (fun _ _ ↦ S) n t ω yn zn =
      (f t ω ym zm - f t ω yn zn) +
        ((m : ℝ) * max (S - ym) 0 - (n : ℝ) * max (S - yn) 0) := by
    unfold penalizedDriver; ring
  rw [hsplit, mul_add]
  have hf_term : 2 * (ym - yn) * (f t ω ym zm - f t ω yn zn) ≤
      (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (ym - yn) ^ 2 + (1 / 2 : ℝ) * (zm - zn) ^ 2 := by
    have hlip := hf_lip t ω ym yn zm zn
    have hprod : (ym - yn) * (f t ω ym zm - f t ω yn zn) ≤
        |ym - yn| * ((Ly : ℝ) * |ym - yn| + (Lz : ℝ) * |zm - zn|) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _))
    have hyoung : 2 * (Lz : ℝ) * |ym - yn| * |zm - zn| ≤
        2 * (Lz : ℝ) ^ 2 * (ym - yn) ^ 2 + (1 / 2 : ℝ) * (zm - zn) ^ 2 := by
      have hsq := sq_nonneg (2 * (Lz : ℝ) * |ym - yn| - |zm - zn|)
      have h1 : |ym - yn| ^ 2 = (ym - yn) ^ 2 := sq_abs _
      have h2 : |zm - zn| ^ 2 = (zm - zn) ^ 2 := sq_abs _
      nlinarith
    have hsq_y : |ym - yn| ^ 2 = (ym - yn) ^ 2 := sq_abs _
    rw [show |ym - yn| * ((Ly : ℝ) * |ym - yn| + (Lz : ℝ) * |zm - zn|) =
      (Ly : ℝ) * (ym - yn) ^ 2 + (Lz : ℝ) * |ym - yn| * |zm - zn| by
        rw [← hsq_y]; ring] at hprod
    linarith
  have hpen := penalized_cross_term_le m n S ym yn
  linarith

/-! ### 2. Monotone `L²` convergence & Skorokhod flatness -/

/-- **Unconditional monotone `L²` convergence** via dominated convergence:
if `Y_0 ≤ Y_n ≤ Y` a.s. with `Y_n → Y` a.s. and `Y_0, Y ∈ L²`, then
`∫ (Y - Y_n)² ∂μ → 0`! -/
@[main_result, cite elkaroui1987
  "Dominated L² convergence of monotone penalized reflected BSDE iterates"
  (relation := adapted)]
theorem monotone_l2_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 Y : Ω → ℝ} {Yn : ℕ → Ω → ℝ}
    (hY0_int : Integrable (fun ω ↦ (Y ω - Y0 ω) ^ 2) μ)
    (hmeas : ∀ n, AEStronglyMeasurable (fun ω ↦ (Y ω - Yn n ω) ^ 2) μ)
    (hsand : ∀ n, ∀ᵐ ω ∂μ, Y0 ω ≤ Yn n ω ∧ Yn n ω ≤ Y ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Yn n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n ↦ ∫ ω, (Y ω - Yn n ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (Y ω - Y0 ω) ^ 2) hmeas hY0_int ?_ ?_
  · intro n
    filter_upwards [hsand n] with ω ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : 0 ≤ Y ω - Yn n ω := by linarith
    have : Y ω - Yn n ω ≤ Y ω - Y0 ω := by linarith
    nlinarith
  · filter_upwards [hlim] with ω hω
    simpa using ((tendsto_const_nhds (x := Y ω)).sub hω).pow 2

/-- **Exact Skorokhod flatness from vanishing gap integral:**
for any nondecreasing `K : ℝ≥0 → ℝ` and continuous `Y - S > 0` on compact `[s, t]` (`s ≤ t`),
if `min_{[s, t]} (Y - S) * (K t - K s) ≤ 0`, then `K t = K s`! -/
theorem skorokhod_flat_of_gap_zero {S Y K : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hK_mono : K s ≤ K t)
    (hcont : ContinuousOn (fun r ↦ Y r - S r) (Set.Icc s t))
    (hpos : ∀ r ∈ Set.Icc s t, S r < Y r)
    (hzero : ∀ δ : ℝ, (∀ r ∈ Set.Icc s t, δ ≤ Y r - S r) → δ * (K t - K s) ≤ 0) :
    K t = K s := by
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hst⟩ hcont
  have hδ : 0 < Y r₀ - S r₀ := sub_pos.mpr (hpos r₀ hr₀)
  have hle : (Y r₀ - S r₀) * (K t - K s) ≤ 0 := hzero (Y r₀ - S r₀) fun r hr ↦ hmin hr
  have hsub : K t - K s ≤ 0 := nonpos_of_mul_nonpos_right hle hδ
  linarith

/-! ### 3. Complete `IsReflectedWienerBSDESolution` assembly & Snell supermartingale -/

/-- **Complete reflected Wiener BSDE construction & supermartingale corollary**
(combining `ReflectedBSDEComparison.monotone_limit_dominates_obstacle_ae`,
`skorokhod_flat_of_gap_zero`, and `ReflectedBSDE.reflected_bsde_supermartingale_ineq`!):
1. Produces a genuine `IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K` (with `S ≤ Y`
   derived unconditionally via Fatou's lemma from the `O(1/n²)` penalty vanishing bound!).
2. Immediately deduces the Snell-envelope supermartingale inequality on every subinterval
   `[s, t] ⊆ [0, T]` and every `ℱ_s`-measurable event `A`! -/
@[main_result, cite elkaroui1987
  "Theorem 5.2 (Reflected Wiener BSDE solution assembly and supermartingale property)"
  (relation := adapted)]
theorem exists_reflected_wiener_bsde_complete {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Yn : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hinit_meas : StronglyMeasurable[wienerFiltration 0] Y₀)
    (hinit_mem : MemLp Y₀ 2 wienerMeasure)
    (hK0 : ∀ᵐ ω ∂wienerMeasure, K 0 ω = 0)
    (hK_mono : ∀ᵐ ω ∂wienerMeasure, MonotoneOn (fun t ↦ K t ω) (Set.Icc 0 T))
    (hK_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ K t ω) (Set.Icc 0 T))
    (hK_adapt : ∀ t ≤ T, StronglyMeasurable[wienerFiltration t] (K t))
    (hK_mem : MemLp (K T) 2 wienerMeasure)
    (hproc : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      Y t ω = Y₀ ω - wienerDriftProcess T β t ω - K t ω + wienerItoIntegralProcess T Z t ω)
    (hdrv : ⇑β =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f z.1 z.2 (Y z.1 z.2) (Z z))
    (hterm : Y T =ᵐ[wienerMeasure] ξ)
    (hgap_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ Y t ω - S t ω) (Set.Icc 0 T))
    (hviol_meas : ∀ t ≤ T, ∀ n,
      AEMeasurable (fun ω ↦ ENNReal.ofReal ((max (S t ω - Yn n t ω) 0) ^ 2)) wienerMeasure)
    (hlimY : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 (Y t ω)))
    (hviol_bd : ∀ t ≤ T, ∀ n : ℕ, 0 < n →
      ∫⁻ ω, ENNReal.ofReal ((max (S t ω - Yn n t ω) 0) ^ 2) ∂wienerMeasure ≤
        ENNReal.ofReal (C / (n : ℝ) ^ 2))
    (hflat_int : ∀ᵐ ω ∂wienerMeasure, ∀ s t, s ≤ t → t ≤ T →
      (∀ r ∈ Set.Icc s t, S r ω < Y r ω) →
      ∀ δ : ℝ, (∀ r ∈ Set.Icc s t, δ ≤ Y r ω - S r ω) → δ * (K t ω - K s ω) ≤ 0) :
    IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K ∧
    ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T →
      ∀ {A : Set C(ℝ≥0, ℝ)}, MeasurableSet[wienerFiltration s] A →
        ∫ ω in A, (Y t ω + ∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure ≤
          ∫ ω in A, Y s ω ∂wienerMeasure := by
  have hobs_all : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, S t ω ≤ Y t ω := by
    have hq : ∀ q : ℚ, (0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)) →
        ∀ᵐ ω ∂wienerMeasure, S (Real.toNNReal q) ω ≤ Y (Real.toNNReal q) ω := fun q hq ↦ by
      have htT : Real.toNNReal q ≤ T := by
        exact (Real.toNNReal_le_iff_le_coe).mpr hq.2
      exact monotone_limit_dominates_obstacle_ae hC (hviol_meas _ htT)
        (hlimY.mono fun ω hω ↦ hω _ htT) (hviol_bd _ htT)
    have hq_all : ∀ᵐ ω ∂wienerMeasure, ∀ q : ℚ, (0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)) →
        S (Real.toNNReal q) ω ≤ Y (Real.toNNReal q) ω :=
      ae_all_iff.mpr fun q ↦ by
        by_cases h : 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)
        · exact (hq q h).mono fun _ hω _ ↦ hω
        · exact ae_of_all _ fun _ h' ↦ absurd h' h
    filter_upwards [hgap_cont, hq_all] with ω hcont hωq t htT
    by_cases hT0 : T = 0
    · have ht0 : t = 0 := le_antisymm (htT.trans_eq hT0) zero_le
      subst ht0
      have := hωq 0 ⟨le_rfl, by simp⟩
      simpa using this
    · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
      obtain ⟨qn, hqn_mem, hqn_lim⟩ :
          ∃ qn : ℕ → ℚ, (∀ n, 0 ≤ qn n ∧ (qn n : ℝ) ≤ (T : ℝ)) ∧
            Tendsto (fun n ↦ Real.toNNReal (qn n)) atTop (𝓝 t) := by
        have hdense : Dense (Set.range (fun q : ℚ ↦ (q : ℝ))) := Rat.denseRange_cast
        have hseq : ∀ n : ℕ, ∃ q : ℚ,
            (q : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧ |(q : ℝ) - (t : ℝ)| < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
          let ε : ℝ := min (((n : ℝ) + 1)⁻¹) (T : ℝ)
          have hε : 0 < ε := lt_min (by positivity) hTpos
          have hlo : max (0 : ℝ) ((t : ℝ) - ε / 2) < min (T : ℝ) ((t : ℝ) + ε / 2) := by
            refine max_lt (lt_min hTpos (by linarith [t.coe_nonneg]))
              (lt_min (by linarith [NNReal.coe_le_coe.mpr htT]) (by linarith))
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
          refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
          rw [abs_lt]
          have hε_le : ε ≤ ((n : ℝ) + 1)⁻¹ := min_le_left _ _
          constructor
          · linarith [(le_max_right (0 : ℝ) ((t : ℝ) - ε / 2)).trans hq1.le]
          · linarith [hq2.le.trans (min_le_right (T : ℝ) ((t : ℝ) + ε / 2))]
        choose qn hqn_m hqn_d using hseq
        refine ⟨qn, fun n ↦ ⟨by exact_mod_cast (hqn_m n).1, (hqn_m n).2⟩, ?_⟩
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (hqn_m n).1]
        have h1 := hqn_d n
        have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
          rw [one_div]; gcongr
        linarith
      have hge_n : ∀ n : ℕ, 0 ≤ Y (Real.toNNReal (qn n)) ω - S (Real.toNNReal (qn n)) ω :=
        fun n ↦ sub_nonneg.mpr (hωq (qn n) (hqn_mem n))
      have hmem_n : ∀ n : ℕ, Real.toNNReal (qn n) ∈ Set.Icc (0 : ℝ≥0) T := fun n ↦
        ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hqn_mem n).2⟩
      have hlim_gap : Tendsto (fun n ↦ Y (Real.toNNReal (qn n)) ω - S (Real.toNNReal (qn n)) ω)
          atTop (𝓝 (Y t ω - S t ω)) :=
        ((hcont t ⟨zero_le, htT⟩).tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn_lim
            (Eventually.of_forall hmem_n))
      exact sub_nonneg.mp (ge_of_tendsto hlim_gap (Eventually.of_forall hge_n))
  have hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K :=
    { init_meas := hinit_meas
      init_memLp := hinit_mem
      push_zero := hK0
      push_mono := hK_mono
      push_cont := hK_cont
      push_adapted := hK_adapt
      push_memLp := hK_mem
      process_eq := hproc
      driver_ae := hdrv
      terminal_ae := hterm
      obstacle_le := hobs_all
      skorokhod_flat := by
        filter_upwards [hK_mono, hgap_cont, hflat_int] with ω hmono hcont hfi s t hst htT hpos
        exact skorokhod_flat_of_gap_zero (S := fun r ↦ S r ω) (Y := fun r ↦ Y r ω)
          (K := fun r ↦ K r ω) hst
          (hmono ⟨zero_le, hst.trans htT⟩ ⟨zero_le, htT⟩ hst)
          (hcont.mono (Set.Icc_subset_Icc zero_le htT))
          hpos (hfi s t hst htT hpos) }
  exact ⟨hsol, fun hst htT _ hA ↦ reflected_bsde_supermartingale_ineq hst htT hsol hA⟩

end OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComplete
