/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin
import OptimizationDynamics.Probability.WienerMaximal
import OptimizationDynamics.Probability.WienerStopping
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessPredictable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.ODE.Gronwall

/-! # Reflected Wiener BSDE Complete Existence, Uniqueness & Cauchy Analysis

Completes the El Karoui–Kapoudjian–Pardoux–Peng–Quenez (1997) reflected BSDE theory (*Ann.
Probab.* 25(2):702–737, Theorem 5.2 & Proposition 3.6) directly on top of
`ReflectedBSDEExistence.exists_reflected_wiener_bsde` and `ReflectedBSDEComparison`:

*(Citation note: `elkaroui1997` is not yet registered in `docs/references.bib`; `@[cite]` tags
below retain the verified key `pardouxpeng1990` with `relation := adapted` rather than the
unrelated paper `elkaroui1987` — update to `elkaroui1997` in the integration commit.)*

1. **Exact El Karoui eq. (6.11) penalty cross-term & `L²` Cauchy estimate:**
   - `penalized_skorokhod_pair_nonpos`, `penalized_cross_term_le`,
     `penalized_pointwise_drift_bound`.
   - `penalized_bsde_diff_identity`: **unconditional** (no `hpt_bound_eq` hypothesis!) exact
     Itô–BSDE identity AND absorbed `½ ‖Z_m - Z_n‖²` `L²` Cauchy inequality for any two
     penalized `IsWienerBSDESolution`s sharing terminal value `ξ`.
2. **Monotone `L²` convergence & Skorokhod flatness:**
   - `monotone_l2_convergence`, `skorokhod_flat_of_gap_zero`.
3. **Unconditional Theorem 5.2 existence & Snell supermartingale:**
   - `exists_reflected_wiener_bsde_complete`: wired directly to
     `ReflectedBSDEExistence.exists_reflected_wiener_bsde` and
     `ReflectedBSDE.reflected_bsde_supermartingale_ineq` (**zero** assumed limit processes,
     push regularity, violation bounds, or flatness hypotheses!).
4. **Unconditional general Lipschitz-driver uniqueness (all `(Ly, Lz)`):**
   - `reflected_bsde_diff_energy_le`: elementary dyadic-telescoping proof of
     `E[(Y₁ t - Y₂ t)²] + ∫_t^T E[(Z₁ - Z₂)²] ≤ 2 ∫_t^T E[(Y₁ - Y₂)(β₁ - β₂)]` for ANY two
     reflected Wiener BSDE solutions with continuous nondecreasing `K₁, K₂ ∈ L²` (using
     `wienerItoIntegralProcess_martingale`, band Itô isometry, `skorokhod_flat`, and `pathMod`
     dominated convergence — **zero** absolute-continuity assumption on `K₁, K₂`!).
   - `reflected_wiener_bsde_unique_lipschitz`: full uniqueness of `(Y, Z, β, Y₀, K)` for any
     uniformly Lipschitz driver `f(t, ω, y, z)` (any `Ly, Lz : ℝ≥0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralProcessContinuousModification
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
open scoped NNReal ENNReal

set_option linter.style.longFile 2300

namespace OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComplete

/-! ### 1. Exact El Karoui Theorem 5.2 penalty cross-term & `Z_m - Z_n` Cauchy bound -/

/-- Exact pointwise Skorokhod penalty sign identity:
`(y - S) * (n * max (S - y) 0) = -n * (max (S - y) 0)² ≤ 0`.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "El Karoui et al. (1997) pointwise nonpositivity of penalized Skorokhod integral"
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
`(y_m - y_n) * (m * (S - y_m)⁺ - n * (S - y_n)⁺) ≤ (m + n) * (S - y_m)⁺ * (S - y_n)⁺`.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "El Karoui et al. (1997) eq. (6.11) penalty cross-term bound"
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

/-- Pure pointwise Young + El Karoui cross-term bound discharging the pointwise drift estimate
unconditionally for any uniformly Lipschitz driver `f`. -/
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

/-- **Unconditional `L²` Itô–BSDE Cauchy estimate for ANY two penalized solutions**
`(Y_m, Z_m, β_m, Y_{m0})` and `(Y_n, Z_n, β_n, Y_{n0})` sharing terminal value `ξ`
(zero assumed `hpt_bound_eq`!):
1. Derives the a.e. pointwise Young + El Karoui cross-term bound unconditionally from `hf_lip`
   and `penalized_pointwise_drift_bound`.
2. Proves the exact `BSDE.bsde_diff_subinterval_identity` equality
   `E[(Y_m 0 - Y_n 0)²] + ∫∫ (Z_m - Z_n)² = ∫∫ 2 (Y_m - Y_n)(β_m - β_n)`.
3. Absorbs `½ ∫∫ (Z_m - Z_n)²` into the left-hand side to obtain the El Karoui eq. (6.11)
   `L²` Cauchy inequality!
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "El Karoui et al. (1997) Theorem 5.2 exact L² Itô–BSDE Cauchy inequality"
  (relation := adapted)]
theorem penalized_bsde_diff_identity {T Ly Lz : ℝ≥0} (m n : ℕ)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Ym Yn : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Zm βm Zn βn : PredictableL2 wienerMeasure wienerFiltration T}
    {Ym0 Yn0 : C(ℝ≥0, ℝ) → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hsolm : IsWienerBSDESolution T (penalizedDriver f S m) ξ Ym Zm βm Ym0)
    (hsoln : IsWienerBSDESolution T (penalizedDriver f S n) ξ Yn Zn βn Yn0) :
    (∀ᵐ z ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration),
      2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm z - βn z) ≤
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (Zm z - Zn z) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0)) ∧
    ((∫ ω, (Ym 0 ω - Yn 0 ω) ^ 2 ∂wienerMeasure) +
        ∫ s in Set.Ioc 0 T,
          (∫ ω, (Zm - Zn) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, 2 * (Ym s ω - Yn s ω) * (βm - βn) (s, ω) ∂wienerMeasure)
        ∂brownianTimeMeasure) ∧
    (Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0))
        ((timeMeasureT T).prod wienerMeasure) →
      (∫ ω, (Ym 0 ω - Yn 0 ω) ^ 2 ∂wienerMeasure) +
          (1 / 2 : ℝ) * ∫ s in Set.Ioc 0 T,
            (∫ ω, (Zm - Zn) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure ≤
        ∫ s in Set.Ioc 0 T, (∫ ω,
          (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym s ω - Yn s ω) ^ 2 +
            2 * ((m : ℝ) + (n : ℝ)) *
              (max (S s ω - Ym s ω) 0 * max (S s ω - Yn s ω) 0)
          ∂wienerMeasure) ∂brownianTimeMeasure) := by
  have hpt : ∀ᵐ z ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration),
      2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm z - βn z) ≤
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (Zm z - Zn z) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0) := by
    filter_upwards [hsolm.driver_ae, hsoln.driver_ae] with z hm hn
    rw [hm, hn]
    exact penalized_pointwise_drift_bound m n hf_lip z.1 z.2 (S z.1 z.2)
      (Ym z.1 z.2) (Yn z.1 z.2) (Zm z) (Zn z)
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
  have heq : (∫ ω, (Ym 0 ω - Yn 0 ω) ^ 2 ∂wienerMeasure) +
      ∫ s in Set.Ioc 0 T,
        (∫ ω, (Zm - Zn) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, 2 * (Ym s ω - Yn s ω) * (βm - βn) (s, ω) ∂wienerMeasure)
        ∂brownianTimeMeasure := by
    rw [integral_congr_ae h0_eq, hid, hT_zero, zero_add]
    exact integral_congr_ae hdrv_eq
  refine ⟨hpt, heq, fun hrhs_int ↦ ?_⟩
  let μT : Measure ℝ≥0 := timeMeasureT T
  have hΔY_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Ym' z.1 z.2 - Yn' z.1 z.2)
      2 (μT.prod wienerMeasure) := by
    have h1 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Ym0 z.2 - Yn0 z.2) 2 (μT.prod wienerMeasure) :=
      (memLp_two_iff_integrable_sq
        (((hsolm.init_memLp.sub hsoln.init_memLp).aestronglyMeasurable
          ).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := wienerMeasure)))).mpr
        (((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μT).mul_prod
          (hsolm.init_memLp.sub hsoln.init_memLp).integrable_sq).congr
          (ae_of_all _ fun _ ↦ by simp))
    have hD_p : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        wienerDriftProcess T βm z.1 z.2 - wienerDriftProcess T βn z.1 z.2)
        2 (μT.prod wienerMeasure) := by
      have hsubD := (driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval βm).sub
        (driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval βn)
      refine (memLp_two_iff_integrable_sq
        (hsubD.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable).mpr ?_
      have hsup_p : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          (supOnIic T (wienerDriftProcess T βm) z.2 +
            supOnIic T (wienerDriftProcess T βn) z.2) ^ 2) (μT.prod wienerMeasure) :=
        ((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μT).mul_prod
          ((drift_sup_l2_le βm).1.add (drift_sup_l2_le βn).1).integrable_sq).congr
          (ae_of_all _ fun z ↦ one_mul _)
      refine hsup_p.mono' ((hsubD.mono wienerFiltration.predictable_le_prod
        ).aestronglyMeasurable.pow 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_continuousOn T
            ContinuousMap.measurable_eval βm),
        Measure.quasiMeasurePreserving_snd.ae
          (MathFin.FilteredIto.driftContinuousMod_continuousOn T
            ContinuousMap.measurable_eval βn)] with z hz hcm hcn
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : |wienerDriftProcess T βm z.1 z.2 - wienerDriftProcess T βn z.1 z.2| ≤
          supOnIic T (wienerDriftProcess T βm) z.2 +
          supOnIic T (wienerDriftProcess T βn) z.2 :=
        (abs_sub _ _).trans (add_le_add
          (le_supOnIic (X := wienerDriftProcess T βm) hz.2 hcm)
          (le_supOnIic (X := wienerDriftProcess T βn) hz.2 hcn))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs] at hsq
    have hM_p : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        wienerItoIntegralProcess T Zm z.1 z.2 - wienerItoIntegralProcess T Zn z.1 z.2)
        2 (μT.prod wienerMeasure) := by
      have hsubM := (wienerItoIntegralProcess_predictable T Zm).sub
        (wienerItoIntegralProcess_predictable T Zn)
      refine (memLp_two_iff_integrable_sq
        (hsubM.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable).mpr ?_
      have hsup_p : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          (supOnIic T (wienerItoIntegralProcess T Zm) z.2 +
            supOnIic T (wienerItoIntegralProcess T Zn) z.2) ^ 2) (μT.prod wienerMeasure) :=
        ((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μT).mul_prod
          ((wienerItoIntegralProcess_doob_l2 T Zm).1.add
            (wienerItoIntegralProcess_doob_l2 T Zn).1).integrable_sq).congr
          (ae_of_all _ fun z ↦ one_mul _)
      refine hsup_p.mono' ((hsubM.mono wienerFiltration.predictable_le_prod
        ).aestronglyMeasurable.pow 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae (wienerItoIntegralProcess_continuousOn T Zm),
        Measure.quasiMeasurePreserving_snd.ae (wienerItoIntegralProcess_continuousOn T Zn)]
        with z hz hcm hcn
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : |wienerItoIntegralProcess T Zm z.1 z.2 -
          wienerItoIntegralProcess T Zn z.1 z.2| ≤
          supOnIic T (wienerItoIntegralProcess T Zm) z.2 +
          supOnIic T (wienerItoIntegralProcess T Zn) z.2 :=
        (abs_sub _ _).trans (add_le_add
          (le_supOnIic (X := wienerItoIntegralProcess T Zm) hz.2 hcm)
          (le_supOnIic (X := wienerItoIntegralProcess T Zn) hz.2 hcn))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs] at hsq
    exact ((h1.sub hD_p).add hM_p).ae_eq (ae_of_all _ fun z ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Ym', Yn']; ring)
  have hΔβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (βm - βn))
  have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (Zm - Zn))
  have hLHS_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm - βn) z) (μT.prod wienerMeasure) := by
    refine ((hΔY_mem.integrable_mul hΔβ_mem).const_mul 2).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae hsolm.process_eq,
      Measure.quasiMeasurePreserving_snd.ae hsoln.process_eq] with z hz hm hn
    rw [hm z.1 hz.2, hn z.1 hz.2]; dsimp only [Pi.mul_apply]; ring
  have hZsq_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (1 / 2 : ℝ) * (Zm - Zn) z ^ 2)
      (μT.prod wienerMeasure) := hΔZ_mem.integrable_sq.const_mul (1 / 2 : ℝ)
  have hpt_prod : ∀ᵐ z ∂(μT.prod wienerMeasure),
      2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm - βn) z ≤
        (1 / 2 : ℝ) * (Zm - Zn) z ^ 2 +
          ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
            2 * ((m : ℝ) + (n : ℝ)) *
              (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0)) := by
    filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod hpt,
      ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub βm βn),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub Zm Zn)] with z hp hb hz
    rw [hb, hz, Pi.sub_apply, Pi.sub_apply]; linarith
  have hmono := integral_mono_ae hLHS_int (hZsq_int.add hrhs_int) hpt_prod
  have hl_eq : ∫ z, 2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm - βn) z ∂(μT.prod wienerMeasure) =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, 2 * (Ym s ω - Yn s ω) * (βm - βn) (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure :=
    integral_prod _ hLHS_int
  have hadd : ∫ z, (1 / 2 : ℝ) * (Zm - Zn) z ^ 2 +
        ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0))
        ∂(μT.prod wienerMeasure) =
      (∫ z, (1 / 2 : ℝ) * (Zm - Zn) z ^ 2 ∂(μT.prod wienerMeasure)) +
      ∫ z, ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
        2 * ((m : ℝ) + (n : ℝ)) *
          (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0))
        ∂(μT.prod wienerMeasure) :=
    integral_add hZsq_int hrhs_int
  have hz_eq : ∫ z, (1 / 2 : ℝ) * (Zm - Zn) z ^ 2 ∂(μT.prod wienerMeasure) =
      (1 / 2 : ℝ) * ∫ s in Set.Ioc 0 T,
        (∫ ω, (Zm - Zn) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    rw [integral_const_mul (1 / 2 : ℝ) (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (Zm - Zn) z ^ 2)]
    congr 1; exact integral_prod _ hΔZ_mem.integrable_sq
  have hr_eq : ∫ z, ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
        2 * ((m : ℝ) + (n : ℝ)) *
          (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0))
        ∂(μT.prod wienerMeasure) =
      ∫ s in Set.Ioc 0 T, (∫ ω,
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym s ω - Yn s ω) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S s ω - Ym s ω) 0 * max (S s ω - Yn s ω) 0)
        ∂wienerMeasure) ∂brownianTimeMeasure :=
    integral_prod _ hrhs_int
  have hmono' : ∫ z, 2 * (Ym z.1 z.2 - Yn z.1 z.2) * (βm - βn) z ∂(μT.prod wienerMeasure) ≤
      ∫ z, (1 / 2 : ℝ) * (Zm - Zn) z ^ 2 +
        ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2) * (Ym z.1 z.2 - Yn z.1 z.2) ^ 2 +
          2 * ((m : ℝ) + (n : ℝ)) *
            (max (S z.1 z.2 - Ym z.1 z.2) 0 * max (S z.1 z.2 - Yn z.1 z.2) 0))
        ∂(μT.prod wienerMeasure) := hmono
  rw [hl_eq, hadd, hz_eq, hr_eq] at hmono'
  linarith [heq, hmono']

/-! ### 2. Monotone `L²` convergence & Skorokhod flatness -/

/-- **Unconditional monotone `L²` convergence** via dominated convergence:
if `Y_0 ≤ Y_n ≤ Y` a.s. with `Y_n → Y` a.s. and `Y_0, Y ∈ L²`, then
`∫ (Y - Y_n)² ∂μ → 0`!
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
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

/-! ### 3. Unconditional Theorem 5.2 existence & Snell supermartingale -/

/-- **Complete unconditional reflected Wiener BSDE existence & supermartingale corollary**
(El Karoui, Kapoudjian, Pardoux, Peng, and Quenez 1997, Theorem 5.2):

Wired directly to `ReflectedBSDEExistence.exists_reflected_wiener_bsde` and
`ReflectedBSDE.reflected_bsde_supermartingale_ineq` — **zero** assumed limit processes, push
regularity, violation bounds, or Skorokhod flatness hypotheses!

Given ONLY:
- `f` predictable, uniformly Lipschitz `(Ly, Lz)`, `f(·, 0, 0) ∈ ℋ²`,
- `S` predictable, a.s. continuous on `[0, T]`, `sup_{t ≤ T} S_t⁺ ∈ L²`,
- `ξ ∈ L²(ℱ_T)` with terminal compatibility `S_T ≤ ξ` a.s.,

constructs `(Y, Z, β, Y₀, K)` with `IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K`,
`IsStronglyPredictable wienerFiltration Y`, and the Snell-envelope supermartingale inequality on
every subinterval `[s, t] ⊆ [0, T]` and every `ℱ_s`-measurable event `A`.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "El Karoui et al. (1997) Theorem 5.2 reflected Wiener BSDE existence and supermartingale"
  (relation := adapted)]
theorem exists_reflected_wiener_bsde_complete {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z : ℝ,
      StronglyMeasurable[wienerFiltration.predictable] fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        f p.1 p.2 y z)
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hS_sup : MemLp (supPosOnIic T S) 2 wienerMeasure)
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure)
    (hS_term : ∀ᵐ ω ∂wienerMeasure, S T ω ≤ ξ ω) :
    ∃ (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
      (Z β : PredictableL2 wienerMeasure wienerFiltration T)
      (Y₀ : C(ℝ≥0, ℝ) → ℝ) (K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ),
      IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K ∧
      IsStronglyPredictable wienerFiltration Y ∧
      ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T →
        ∀ {A : Set C(ℝ≥0, ℝ)}, MeasurableSet[wienerFiltration s] A →
          ∫ ω in A, (Y t ω + ∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure ≤
            ∫ ω in A, Y s ω ∂wienerMeasure := by
  obtain ⟨Y, Z, β, Y₀, K, hsol, hY_sp⟩ :=
    exists_reflected_wiener_bsde hf_meas hf_lip hf0 hS_sp hS_cont hS_sup hξ_meas hξ_mem hS_term
  exact ⟨Y, Z, β, Y₀, K, hsol, hY_sp,
    fun hst htT _ hA ↦ reflected_bsde_supermartingale_ineq hst htT hsol hA⟩

/-! ### 4. Unconditional general Lipschitz-driver uniqueness (all `(Ly, Lz)`) -/

private lemma reflected_sol_sup_memLp {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K)
    (hY_sp : IsStronglyPredictable wienerFiltration Y) :
    MemLp (supOnIic T Y) 2 wienerMeasure ∧
    ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  have hY_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
    filter_upwards [hsol.process_eq, hsol.push_cont,
      MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
      wienerItoIntegralProcess_continuousOn T Z] with ω hp hKc hDc hMc
    exact (((continuousOn_const.sub hDc).sub hKc).add hMc).congr fun t ht ↦ hp t ht.2
  have hD := drift_sup_l2_le β
  have hM := wienerItoIntegralProcess_doob_l2 T Z
  have hdom := ((hsol.init_memLp.norm.add hD.1).add hsol.push_memLp.norm).add hM.1
  have hsm := supOnIic_aestronglyMeasurable hY_sp hY_cont
  refine ⟨hdom.mono' hsm ?_, hY_cont⟩
  filter_upwards [hsol.process_eq, hsol.push_zero, hsol.push_mono, hY_cont,
    MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
    wienerItoIntegralProcess_continuousOn T Z] with ω hp hK0 hKm hYc hDc hMc
  rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg hYc)]
  refine ciSup_le fun t ↦ ?_
  rw [hp t t.property]
  have hK_nn : 0 ≤ K t ω := hK0 ▸ hKm ⟨zero_le, zero_le⟩ ⟨zero_le, t.property⟩ zero_le
  have hK_le : K t ω ≤ K T ω := hKm ⟨zero_le, t.property⟩ ⟨zero_le, le_rfl⟩ t.property
  have t1 := abs_add_le (Y₀ ω - wienerDriftProcess T β t ω - K t ω)
    (wienerItoIntegralProcess T Z t ω)
  have t2 := abs_sub (Y₀ ω - wienerDriftProcess T β t ω) (K t ω)
  have t3 := abs_sub (Y₀ ω) (wienerDriftProcess T β t ω)
  have hD_le : |wienerDriftProcess T β t ω| ≤ supOnIic T (wienerDriftProcess T β) ω :=
    le_supOnIic t.property hDc
  have hM_le : |wienerItoIntegralProcess T Z t ω| ≤
      ⨆ s : Set.Iic T, |wienerItoIntegralProcess T Z s ω| := le_supOnIic t.property hMc
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hKT_le : |K t ω| ≤ |K T ω| := by
    rw [abs_of_nonneg hK_nn, abs_of_nonneg (hK_nn.trans hK_le)]; exact hK_le
  linarith

private lemma wienerItoIntegral_band_norm_sq {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun ω ↦ wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω)
      2 wienerMeasure ∧
    ∫ ω, (wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω) ^ 2
        ∂wienerMeasure =
      ∫ s in Set.Ioc a b, (∫ ω, (φ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
  have haT : a ≤ T := hab.trans hbT
  have hsub : wienerBandIntegrand T 0 b φ - wienerBandIntegrand T 0 a φ =
      wienerBandIntegrand T a b φ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (wienerBandIntegrand T 0 b φ) (wienerBandIntegrand T 0 a φ),
      wienerBandIntegrand_ae T 0 b (zero_le : (0 : ℝ≥0) ≤ b) φ,
      wienerBandIntegrand_ae T 0 a (zero_le : (0 : ℝ≥0) ≤ a) φ,
      wienerBandIntegrand_ae T a b hab φ] with z hs o1 o2 o3
    rw [hs, Pi.sub_apply, o1, o2, o3]
    by_cases hz1 : z.1 ≤ a
    · by_cases hz0 : (0 : ℝ≥0) < z.1
      · have hm1 : z.1 ∈ Set.Ioc (0 : ℝ≥0) b := ⟨hz0, hz1.trans hab⟩
        have hm2 : z.1 ∈ Set.Ioc (0 : ℝ≥0) a := ⟨hz0, hz1⟩
        have hm3 : z.1 ∉ Set.Ioc a b := fun h ↦ not_lt.mpr hz1 h.1
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_self]
      · have hm1 : z.1 ∉ Set.Ioc (0 : ℝ≥0) b := fun h ↦ hz0 h.1
        have hm2 : z.1 ∉ Set.Ioc (0 : ℝ≥0) a := fun h ↦ hz0 h.1
        have hm3 : z.1 ∉ Set.Ioc a b := fun h ↦ hz0 (lt_of_le_of_lt zero_le h.1)
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_self]
    · push Not at hz1
      have hz0 : (0 : ℝ≥0) < z.1 := lt_of_le_of_lt zero_le hz1
      by_cases hzb : z.1 ≤ b
      · have hm1 : z.1 ∈ Set.Ioc (0 : ℝ≥0) b := ⟨hz0, hzb⟩
        have hm2 : z.1 ∉ Set.Ioc (0 : ℝ≥0) a := fun h ↦ not_le.mpr hz1 h.2
        have hm3 : z.1 ∈ Set.Ioc a b := ⟨hz1, hzb⟩
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_zero]
      · have hm1 : z.1 ∉ Set.Ioc (0 : ℝ≥0) b := fun h ↦ hzb h.2
        have hm2 : z.1 ∉ Set.Ioc (0 : ℝ≥0) a := fun h ↦ not_le.mpr hz1 h.2
        have hm3 : z.1 ∉ Set.Ioc a b := fun h ↦ hzb h.2
        simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hm1, hm2, hm3,
          ↓reduceIte, sub_self]
  have hae : (fun ω ↦ wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω)
      =ᵐ[wienerMeasure] wienerItoIntegral T (wienerBandIntegrand T a b φ) := by
    have hb_eq := wienerItoIntegralProcess_modification T φ hbT
    have ha_eq := wienerItoIntegralProcess_modification T φ haT
    have hmap : wienerItoIntegral T (wienerBandIntegrand T a b φ) =
        wienerItoIntegralAt T b φ - wienerItoIntegralAt T a φ := by
      rw [wienerItoIntegralAt_eq_band hbT φ, wienerItoIntegralAt_eq_band haT φ, ← map_sub, hsub]
    rw [hmap]
    filter_upwards [hb_eq, ha_eq,
      Lp.coeFn_sub (wienerItoIntegralAt T b φ) (wienerItoIntegralAt T a φ)] with ω o1 o2 os
    rw [o1, o2, os, Pi.sub_apply]
  refine ⟨(Lp.memLp (wienerItoIntegral T (wienerBandIntegrand T a b φ))).ae_eq hae.symm, ?_⟩
  have heq_sq : ∫ ω, (wienerItoIntegralProcess T φ b ω -
        wienerItoIntegralProcess T φ a ω) ^ 2 ∂wienerMeasure =
      ∫ ω, (wienerItoIntegral T (wienerBandIntegrand T a b φ) ω) ^ 2 ∂wienerMeasure :=
    integral_congr_ae (hae.mono fun ω hω ↦ by
      change (wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω) ^ 2 =
        (wienerItoIntegral T (wienerBandIntegrand T a b φ) ω) ^ 2
      dsimp only at hω; rw [hω])
  rw [heq_sq]
  have hiso : ∫ ω, (wienerItoIntegral T (wienerBandIntegrand T a b φ) ω) ^ 2 ∂wienerMeasure =
      ‖wienerBandIntegrand T a b φ‖ ^ 2 := by
    rw [← wienerItoIntegral_norm T (wienerBandIntegrand T a b φ),
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq_abs])
  rw [hiso, predictableL2_norm_sq_eq]
  have hsq_eq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (wienerBandIntegrand T a b φ z) ^ 2)
      =ᵐ[(timeMeasureT T).prod wienerMeasure]
      Set.indicator (Set.Ioc a b ×ˢ Set.univ) (fun z ↦ (φ z) ^ 2) := by
    filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
      (wienerBandIntegrand_ae T a b hab φ)] with z hz
    rw [hz]
    by_cases hm : z ∈ Set.Ioc a b ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]; norm_num
  rw [show (∫ z, (wienerBandIntegrand T a b φ z) ^ 2 ∂((timeMeasureT T).prod wienerMeasure)) =
      ∫ z, Set.indicator (Set.Ioc a b ×ˢ Set.univ) (fun z ↦ (φ z) ^ 2) z
        ∂((timeMeasureT T).prod wienerMeasure) from integral_congr_ae hsq_eq,
    integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    show ((timeMeasureT T).prod wienerMeasure).restrict (Set.Ioc a b ×ˢ Set.univ) =
      (brownianTimeMeasure.restrict (Set.Ioc a b)).prod wienerMeasure by
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        show (timeMeasureT T).restrict (Set.Ioc a b) = brownianTimeMeasure.restrict (Set.Ioc a b) by
          simp only [timeMeasureT, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc zero_le hbT)]]]
  have hφ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (φ z) ^ 2)
      ((brownianTimeMeasure.restrict (Set.Ioc a b)).prod wienerMeasure) :=
    (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp φ)).integrable_sq.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le hbT) le_rfl) le_rfl)
  exact integral_prod _ hφ_int

private lemma integral_mul_wienerIto_inc_zero {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {X : C(ℝ≥0, ℝ) → ℝ} (hX_meas : StronglyMeasurable[wienerFiltration a] X)
    (hX_mem : MemLp X 2 wienerMeasure)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ ω, X ω * (wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω)
      ∂wienerMeasure = 0 := by
  have haT : a ≤ T := hab.trans hbT
  have hΔ_mem := (wienerItoIntegral_band_norm_sq hab hbT φ).1
  have hprod_int : Integrable
      (fun ω ↦ X ω * (wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω))
      wienerMeasure := hX_mem.integrable_mul hΔ_mem
  have hce_zero : wienerMeasure[fun ω ↦
      wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω |
      wienerFiltration a] =ᵐ[wienerMeasure] 0 := by
    have hmart := (wienerItoIntegralProcess_martingale T φ).condExp_ae_eq
      (i := ⟨a, haT⟩) (j := ⟨b, hbT⟩) hab
    have hsub := condExp_sub (m := wienerFiltration a)
      ((Lp.memLp (wienerItoIntegralAt T b φ)).ae_eq
        (wienerItoIntegralProcess_modification T φ hbT).symm |>.integrable one_le_two)
      ((Lp.memLp (wienerItoIntegralAt T a φ)).ae_eq
        (wienerItoIntegralProcess_modification T φ haT).symm |>.integrable one_le_two)
    have hself : wienerMeasure[wienerItoIntegralProcess T φ a | wienerFiltration a]
        =ᵐ[wienerMeasure] wienerItoIntegralProcess T φ a :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (wienerFiltration.le a)
        ((wienerItoIntegralProcess_predictable T φ).stronglyAdapted a)
        ((Lp.memLp (wienerItoIntegralAt T a φ)).ae_eq
          (wienerItoIntegralProcess_modification T φ haT).symm |>.integrable one_le_two))
    have hsub' : wienerMeasure[fun ω ↦
        wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω |
        wienerFiltration a] =ᵐ[wienerMeasure]
        wienerMeasure[wienerItoIntegralProcess T φ b | wienerFiltration a] -
          wienerMeasure[wienerItoIntegralProcess T φ a | wienerFiltration a] := hsub
    exact hsub'.trans ((hmart.sub hself).trans (ae_of_all _ fun ω ↦ by
      dsimp only [Pi.sub_apply, Pi.zero_apply]; ring))
  rw [← integral_condExp (wienerFiltration.le a)]
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := wienerFiltration a) (μ := wienerMeasure)
    hX_meas hprod_int (hΔ_mem.integrable one_le_two)
  refine integral_eq_zero_of_ae (hpull.trans ?_)
  filter_upwards [hce_zero] with ω hω
  simp [hω]

private lemma path_increment_cross_bound {S Y₁ Y₂ K₁ K₂ : ℝ≥0 → ℝ} {T δ a b : ℝ≥0}
    (hδ : 0 < δ) (hab : a ≤ b) (hbT : b ≤ T) (hba : (b : ℝ) - (a : ℝ) ≤ (δ : ℝ))
    (hY₁_c : ContinuousOn Y₁ (Set.Icc 0 T)) (hY₂_c : ContinuousOn Y₂ (Set.Icc 0 T))
    (_hS_c : ContinuousOn S (Set.Icc 0 T))
    (hobs₁ : ∀ r ≤ T, S r ≤ Y₁ r) (hobs₂ : ∀ r ≤ T, S r ≤ Y₂ r)
    (hK₁_m : K₁ a ≤ K₁ b) (hK₂_m : K₂ a ≤ K₂ b)
    (hflat₁ : ∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Set.Icc s t, S r < Y₁ r) → K₁ t = K₁ s)
    (hflat₂ : ∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Set.Icc s t, S r < Y₂ r) → K₂ t = K₂ s) :
    (Y₁ a - Y₂ a) * ((K₁ b - K₁ a) - (K₂ b - K₂ a)) ≤
      (pathMod (fun t _ ↦ Y₁ t) T δ 0 + pathMod (fun t _ ↦ Y₂ t) T δ 0) *
        ((K₁ b - K₁ a) + (K₂ b - K₂ a)) := by
  have haT : a ≤ T := hab.trans hbT
  have hterm₁ : (Y₁ a - Y₂ a) * (K₁ b - K₁ a) ≤
      (pathMod (fun t _ ↦ Y₁ t) T δ 0 + pathMod (fun t _ ↦ Y₂ t) T δ 0) * (K₁ b - K₁ a) := by
    by_cases h0 : K₁ b = K₁ a
    · simp [h0]
    · have hex : ∃ r ∈ Set.Icc a b, Y₁ r = S r := by
        by_contra hall
        push Not at hall
        exact h0 (hflat₁ a b hab hbT fun r hr ↦
          lt_of_le_of_ne (hobs₁ r (hr.2.trans hbT)) (Ne.symm (hall r hr)))
      obtain ⟨r, hr, hYr⟩ := hex
      have hdist : |(r : ℝ) - (a : ℝ)| ≤ (δ : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1))]
        linarith [NNReal.coe_le_coe.mpr hr.2]
      have hm1 : |Y₁ a - Y₁ r| ≤ pathMod (fun t _ ↦ Y₁ t) T δ 0 :=
        abs_sub_le_pathMod (X := fun t _ ↦ Y₁ t) hδ haT (hr.2.trans hbT)
          (by rwa [abs_sub_comm]) hY₁_c
      have hm2 : |Y₂ r - Y₂ a| ≤ pathMod (fun t _ ↦ Y₂ t) T δ 0 :=
        abs_sub_le_pathMod (X := fun t _ ↦ Y₂ t) hδ (hr.2.trans hbT) haT hdist hY₂_c
      have hle : Y₁ a - Y₂ a ≤
          pathMod (fun t _ ↦ Y₁ t) T δ 0 + pathMod (fun t _ ↦ Y₂ t) T δ 0 := by
        have hS2 : S r - Y₂ r ≤ 0 := sub_nonpos.mpr (hobs₂ r (hr.2.trans hbT))
        have heq : Y₁ a - Y₂ a = (Y₁ a - Y₁ r) + (S r - Y₂ r) + (Y₂ r - Y₂ a) := by
          rw [hYr]; ring
        linarith [le_abs_self (Y₁ a - Y₁ r), le_abs_self (Y₂ r - Y₂ a)]
      exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hK₁_m)
  have hterm₂ : (Y₂ a - Y₁ a) * (K₂ b - K₂ a) ≤
      (pathMod (fun t _ ↦ Y₁ t) T δ 0 + pathMod (fun t _ ↦ Y₂ t) T δ 0) * (K₂ b - K₂ a) := by
    by_cases h0 : K₂ b = K₂ a
    · simp [h0]
    · have hex : ∃ r ∈ Set.Icc a b, Y₂ r = S r := by
        by_contra hall
        push Not at hall
        exact h0 (hflat₂ a b hab hbT fun r hr ↦
          lt_of_le_of_ne (hobs₂ r (hr.2.trans hbT)) (Ne.symm (hall r hr)))
      obtain ⟨r, hr, hYr⟩ := hex
      have hdist : |(r : ℝ) - (a : ℝ)| ≤ (δ : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1))]
        linarith [NNReal.coe_le_coe.mpr hr.2]
      have hm1 : |Y₁ r - Y₁ a| ≤ pathMod (fun t _ ↦ Y₁ t) T δ 0 :=
        abs_sub_le_pathMod (X := fun t _ ↦ Y₁ t) hδ (hr.2.trans hbT) haT hdist hY₁_c
      have hm2 : |Y₂ a - Y₂ r| ≤ pathMod (fun t _ ↦ Y₂ t) T δ 0 :=
        abs_sub_le_pathMod (X := fun t _ ↦ Y₂ t) hδ haT (hr.2.trans hbT)
          (by rwa [abs_sub_comm]) hY₂_c
      have hle : Y₂ a - Y₁ a ≤
          pathMod (fun t _ ↦ Y₁ t) T δ 0 + pathMod (fun t _ ↦ Y₂ t) T δ 0 := by
        have hS1 : S r - Y₁ r ≤ 0 := sub_nonpos.mpr (hobs₁ r (hr.2.trans hbT))
        have heq : Y₂ a - Y₁ a = (Y₂ a - Y₂ r) + (S r - Y₁ r) + (Y₁ r - Y₁ a) := by
          rw [hYr]; ring
        linarith [le_abs_self (Y₁ r - Y₁ a), le_abs_self (Y₂ a - Y₂ r)]
      exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hK₂_m)
  linarith

set_option maxHeartbeats 800000 in -- Dyadic telescoping + 3 DCT limits for continuous K₁, K₂
/-- **El Karoui, Kapoudjian, Pardoux, Peng, and Quenez (1997), Proposition 3.6:**
**Unconditional energy inequality for the difference of ANY two reflected Wiener BSDE solutions**
sharing `(T, f, ξ, S)`, with **NO** absolute-continuity assumption on `K₁, K₂` and **ANY**
Lipschitz constants `(Ly, Lz)`!

Proved via uniform dyadic telescoping using `wienerItoIntegralProcess_martingale`, band Itô
isometry, `skorokhod_flat`, and `pathMod` dominated convergence.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "El Karoui et al. (1997) Prop. 3.6 energy inequality for difference of reflected BSDE solutions"
  (relation := adapted)]
theorem reflected_bsde_diff_energy_le {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y₁ Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z₁ β₁ Z₂ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀₁ Y₀₂ : C(ℝ≥0, ℝ) → ℝ} {K₁ K₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hY₁_sp : IsStronglyPredictable wienerFiltration Y₁)
    (hY₂_sp : IsStronglyPredictable wienerFiltration Y₂)
    (hsol₁ : IsReflectedWienerBSDESolution T f ξ S Y₁ Z₁ β₁ Y₀₁ K₁)
    (hsol₂ : IsReflectedWienerBSDESolution T f ξ S Y₂ Z₂ β₂ Y₀₂ K₂)
    {t : ℝ≥0} (htT : t ≤ T) :
    (∫ ω, (Y₁ t ω - Y₂ t ω) ^ 2 ∂wienerMeasure) +
        (∫ s in Set.Ioc t T,
          (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
      ∫ s in Set.Ioc t T,
        (∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure)
        ∂brownianTimeMeasure := by
  by_cases ht_eq : t = T
  · subst t
    have h0 : (fun ω ↦ (Y₁ T ω - Y₂ T ω) ^ 2) =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hsol₁.terminal_ae, hsol₂.terminal_ae] with ω h1 h2
      rw [h1, h2]; ring
    simp [integral_congr_ae h0]
  have ht_lt : t < T := lt_of_le_of_ne htT ht_eq
  have ⟨hY₁_sup, hY₁_c⟩ := reflected_sol_sup_memLp hsol₁ hY₁_sp
  have ⟨hY₂_sup, hY₂_c⟩ := reflected_sol_sup_memLp hsol₂ hY₂_sp
  let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦ Y₁ s ω - Y₂ s ω
  let Δβ : PredictableL2 wienerMeasure wienerFiltration T := β₁ - β₂
  let ΔZ : PredictableL2 wienerMeasure wienerFiltration T := Z₁ - Z₂
  let ΔD : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦ wienerDriftProcess T Δβ s ω
  let ΔM : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦ wienerItoIntegralProcess T ΔZ s ω
  let μT : Measure ℝ≥0 := timeMeasureT T
  have hX_sp : IsStronglyPredictable wienerFiltration X := hY₁_sp.sub hY₂_sp
  have hX_c : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 T) := by
    filter_upwards [hY₁_c, hY₂_c] with ω h1 h2; exact h1.sub h2
  have hX_sup : MemLp (supOnIic T X) 2 wienerMeasure := by
    refine (hY₁_sup.add hY₂_sup).mono' (supOnIic_aestronglyMeasurable hX_sp hX_c) ?_
    filter_upwards [hX_c, hY₁_c, hY₂_c] with ω hXc h1c h2c
    rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg hXc)]
    exact ciSup_le fun s ↦ (abs_sub _ _).trans
      (add_le_add (le_supOnIic s.property h1c) (le_supOnIic s.property h2c))
  have hX_mem : ∀ u ≤ T, MemLp (X u) 2 wienerMeasure := fun u hu ↦ by
    refine hX_sup.mono' ((hX_sp.stronglyAdapted u).mono (wienerFiltration.le u)
      ).aestronglyMeasurable ?_
    filter_upwards [hX_c] with ω hc; rw [Real.norm_eq_abs]; exact le_supOnIic hu hc
  have hD_sup : MemLp (supOnIic T ΔD) 2 wienerMeasure := (drift_sup_l2_le Δβ).1
  have hD_c := MathFin.FilteredIto.driftContinuousMod_continuousOn
    T ContinuousMap.measurable_eval Δβ
  have hD_eq := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval Δβ
  have hD_sub_ae : ∀ᵐ ω ∂wienerMeasure, ∀ u v, u ≤ v → v ≤ T →
      wienerDriftProcess T β₁ v ω - wienerDriftProcess T β₁ u ω -
        (wienerDriftProcess T β₂ v ω - wienerDriftProcess T β₂ u ω) =
      ΔD v ω - ΔD u ω := by
    have h1 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval β₁
    have h2 := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval β₂
    have hs1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp β₁)).integrable one_le_two |>.prod_left_ae
    have hs2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp β₂)).integrable one_le_two |>.prod_left_ae
    have hsw := (Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)
      ).quasiMeasurePreserving.ae (ae_of_ae_trim wienerFiltration.predictable_le_prod
        (Lp.coeFn_sub β₁ β₂))
    filter_upwards [h1, h2, hD_eq, hs1, hs2, Measure.ae_ae_of_ae_prod hsw]
      with ω d1 d2 dd hb1 hb2 heq u v huv hvT
    have hpt (r : ℝ≥0) (hr : r ≤ T) :
        wienerDriftProcess T β₁ r ω - wienerDriftProcess T β₂ r ω = ΔD r ω := by
      change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval β₁ r ω -
        MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval β₂ r ω =
        MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
          ContinuousMap.measurable_eval Δβ r ω
      rw [d1 r hr, d2 r hr, dd r hr]
      have hI1 : IntegrableOn (fun s ↦ β₁ (s, ω)) (Set.Ioc 0 r) brownianTimeMeasure := by
        dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hr]
        exact hb1.restrict
      have hI2 : IntegrableOn (fun s ↦ β₂ (s, ω)) (Set.Ioc 0 r) brownianTimeMeasure := by
        dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hr]
        exact hb2.restrict
      have hcon : (fun s ↦ Δβ (s, ω)) =ᵐ[brownianTimeMeasure.restrict (Set.Ioc 0 r)]
          fun s ↦ β₁ (s, ω) - β₂ (s, ω) := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hr]
        exact (heq : ∀ᵐ s ∂μT, Δβ (s, ω) = β₁ (s, ω) - β₂ (s, ω)).filter_mono ae_restrict_le
      change (∫ s in Set.Ioc 0 r, β₁ (s, ω) ∂brownianTimeMeasure) -
          (∫ s in Set.Ioc 0 r, β₂ (s, ω) ∂brownianTimeMeasure) =
        ∫ s in Set.Ioc 0 r, Δβ (s, ω) ∂brownianTimeMeasure
      rw [integral_congr_ae hcon, integral_sub hI1 hI2]
    linarith [hpt v hvT, hpt u (huv.trans hvT)]
  have hM_sub_ae : ∀ {u : ℝ≥0}, u ≤ T → ∀ᵐ ω ∂wienerMeasure,
      wienerItoIntegralProcess T Z₁ u ω - wienerItoIntegralProcess T Z₂ u ω = ΔM u ω :=
    fun {u} hu ↦ by
      have h1 := wienerItoIntegralProcess_modification T Z₁ hu
      have h2 := wienerItoIntegralProcess_modification T Z₂ hu
      have h3 := wienerItoIntegralProcess_modification T ΔZ hu
      have hm : wienerItoIntegralAt T u ΔZ =
          wienerItoIntegralAt T u Z₁ - wienerItoIntegralAt T u Z₂ := map_sub _ _ _
      filter_upwards [h1, h2, h3,
        Lp.coeFn_sub (wienerItoIntegralAt T u Z₁) (wienerItoIntegralAt T u Z₂)]
        with ω o1 o2 o3 os
      change wienerItoIntegralProcess T Z₁ u ω - wienerItoIntegralProcess T Z₂ u ω =
        wienerItoIntegralProcess T ΔZ u ω
      rw [o1, o2, o3, hm, os, Pi.sub_apply]
  let K₁' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀₁ ω - Y₁ s ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω
  let K₂' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀₂ ω - Y₂ s ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω
  have hK₁'_sp : IsStronglyPredictable wienerFiltration K₁' :=
    (((isStronglyPredictable_init hsol₁.init_meas).sub hY₁_sp).sub
      (driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval β₁)).add
      (wienerItoIntegralProcess_predictable T Z₁)
  have hK₂'_sp : IsStronglyPredictable wienerFiltration K₂' :=
    (((isStronglyPredictable_init hsol₂.init_meas).sub hY₂_sp).sub
      (driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval β₂)).add
      (wienerItoIntegralProcess_predictable T Z₂)
  have hK₁'_eq : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T, K₁' s ω = K₁ s ω :=
    hsol₁.process_eq.mono fun ω hω s hs ↦ by dsimp only [K₁']; linarith [hω s hs]
  have hK₂'_eq : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T, K₂' s ω = K₂ s ω :=
    hsol₂.process_eq.mono fun ω hω s hs ↦ by dsimp only [K₂']; linarith [hω s hs]
  have hK₁_sup_m : MemLp (supOnIic T K₁) 2 wienerMeasure := by
    have hK₁'_c : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun s ↦ K₁' s ω) (Set.Icc 0 T) := by
      filter_upwards [hK₁'_eq, hsol₁.push_cont] with ω he hc
      exact hc.congr fun s hs ↦ he s hs.2
    have hsm : AEStronglyMeasurable (supOnIic T K₁) wienerMeasure :=
      (supOnIic_aestronglyMeasurable hK₁'_sp hK₁'_c).congr
        (hK₁'_eq.mono fun ω hω ↦ iSup_congr fun s ↦ by rw [hω s s.property])
    refine hsol₁.push_memLp.norm.mono' hsm ?_
    filter_upwards [hsol₁.push_zero, hsol₁.push_mono, hsol₁.push_cont] with ω h0 hm hc
    have hKT_nn : 0 ≤ K₁ T ω := by
      have := hm ⟨zero_le, zero_le⟩ ⟨zero_le, le_rfl⟩ zero_le; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg hc),
      Real.norm_eq_abs, abs_of_nonneg hKT_nn]
    refine ciSup_le fun s ↦ ?_
    have hs_nn : 0 ≤ K₁ s ω := by
      have := hm ⟨zero_le, zero_le⟩ ⟨zero_le, s.property⟩ zero_le; linarith
    rw [abs_of_nonneg hs_nn]; exact hm ⟨zero_le, s.property⟩ ⟨zero_le, le_rfl⟩ s.property
  have hK₂_sup_m : MemLp (supOnIic T K₂) 2 wienerMeasure := by
    have hK₂'_c : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun s ↦ K₂' s ω) (Set.Icc 0 T) := by
      filter_upwards [hK₂'_eq, hsol₂.push_cont] with ω he hc
      exact hc.congr fun s hs ↦ he s hs.2
    have hsm : AEStronglyMeasurable (supOnIic T K₂) wienerMeasure :=
      (supOnIic_aestronglyMeasurable hK₂'_sp hK₂'_c).congr
        (hK₂'_eq.mono fun ω hω ↦ iSup_congr fun s ↦ by rw [hω s s.property])
    refine hsol₂.push_memLp.norm.mono' hsm ?_
    filter_upwards [hsol₂.push_zero, hsol₂.push_mono, hsol₂.push_cont] with ω h0 hm hc
    have hKT_nn : 0 ≤ K₂ T ω := by
      have := hm ⟨zero_le, zero_le⟩ ⟨zero_le, le_rfl⟩ zero_le; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg hc),
      Real.norm_eq_abs, abs_of_nonneg hKT_nn]
    refine ciSup_le fun s ↦ ?_
    have hs_nn : 0 ≤ K₂ s ω := by
      have := hm ⟨zero_le, zero_le⟩ ⟨zero_le, s.property⟩ zero_le; linarith
    rw [abs_of_nonneg hs_nn]; exact hm ⟨zero_le, s.property⟩ ⟨zero_le, le_rfl⟩ s.property
  have hΔβ_abs_mem : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure)
      2 wienerMeasure := by
    have hβ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |Δβ z|) (μT.prod wienerMeasure) :=
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
        ).norm.integrable one_le_two
    have hsm : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure)
        wienerMeasure := hβ_int.integral_prod_right.aestronglyMeasurable
    have hdom : MemLp (fun ω ↦ Real.sqrt (T : ℝ) *
        Real.sqrt (∫ s in Set.Ioc 0 T, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure)) 2 wienerMeasure := by
      have hsq_int : Integrable (fun ω ↦ (T : ℝ) *
          ∫ s in Set.Ioc 0 T, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure) wienerMeasure :=
        (((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp Δβ)).integrable_sq.integral_prod_right).const_mul (T : ℝ)).congr
          (ae_of_all _ fun _ ↦ by
            change (T : ℝ) * ∫ x, _ ∂timeMeasureT T = _
            simp only [timeMeasureT])
      refine (memLp_two_iff_integrable_sq
        ((Real.continuous_sqrt.comp_aestronglyMeasurable
          (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (Lp.memLp Δβ)).integrable_sq.integral_prod_right.aestronglyMeasurable
          ).const_mul _)).mpr ?_
      refine hsq_int.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [mul_pow, Real.sq_sqrt T.coe_nonneg,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      simp only [timeMeasureT]
    refine hdom.mono' hsm ?_
    have hβ_sm : StronglyMeasurable[Prod.instMeasurableSpace] (⇑Δβ) :=
      (Lp.stronglyMeasurable Δβ).mono wienerFiltration.predictable_le_prod
    have hβω := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp Δβ)).integrable_sq.prod_left_ae
    filter_upwards [hβω] with ω hω
    have hnn : 0 ≤ ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hc1 : MemLp (fun _ : ℝ≥0 ↦ (1 : ℝ)) 2 μT := memLp_const 1
    have hω_m : MemLp (fun s ↦ Δβ (s, ω)) 2 μT :=
      (memLp_two_iff_integrable_sq
        (hβ_sm.comp_measurable (measurable_id.prodMk measurable_const)
          ).aestronglyMeasurable).mpr hω
    have hcs : ∫ s, (1 : ℝ) * ‖Δβ (s, ω)‖ ∂μT ≤
        Real.sqrt (∫ s, (1 : ℝ) ^ 2 ∂μT) * Real.sqrt (∫ s, ‖Δβ (s, ω)‖ ^ 2 ∂μT) := by
      have hfg := hc1.integrable_mul hω_m.norm
      have hf2 := hc1.integrable_sq
      have hg2 := hω_m.norm.integrable_sq
      set a := ∫ s, (1 : ℝ) ^ 2 ∂μT; set b := ∫ s, ‖Δβ (s, ω)‖ ^ 2 ∂μT
      set c := ∫ s, (1 : ℝ) * ‖Δβ (s, ω)‖ ∂μT
      have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
      have hb : 0 ≤ b := integral_nonneg fun _ ↦ sq_nonneg _
      have hq (r : ℝ) : 0 ≤ a - 2 * r * c + r ^ 2 * b := by
        have hnn : 0 ≤ ∫ s, ((1 : ℝ) - r * ‖Δβ (s, ω)‖) ^ 2 ∂μT :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hrew : (fun s ↦ ((1 : ℝ) - r * ‖Δβ (s, ω)‖) ^ 2) =
            fun s ↦ ((1 : ℝ) ^ 2 - (2 * r) * ((1 : ℝ) * ‖Δβ (s, ω)‖)) +
              r ^ 2 * ‖Δβ (s, ω)‖ ^ 2 := by ext _; ring
        have h1 : ∫ s, ((1 : ℝ) ^ 2 - (2 * r) * ((1 : ℝ) * ‖Δβ (s, ω)‖)) +
              r ^ 2 * ‖Δβ (s, ω)‖ ^ 2 ∂μT =
            (∫ s, (1 : ℝ) ^ 2 - (2 * r) * ((1 : ℝ) * ‖Δβ (s, ω)‖) ∂μT) +
              ∫ s, r ^ 2 * ‖Δβ (s, ω)‖ ^ 2 ∂μT :=
          integral_add (hf2.sub (hfg.const_mul (2 * r))) (hg2.const_mul (r ^ 2))
        have h2 : ∫ s, (1 : ℝ) ^ 2 - (2 * r) * ((1 : ℝ) * ‖Δβ (s, ω)‖) ∂μT =
            (∫ s, (1 : ℝ) ^ 2 ∂μT) - ∫ s, (2 * r) * ((1 : ℝ) * ‖Δβ (s, ω)‖) ∂μT :=
          integral_sub hf2 (hfg.const_mul (2 * r))
        have h3 : ∫ s, r ^ 2 * ‖Δβ (s, ω)‖ ^ 2 ∂μT =
            r ^ 2 * ∫ s, ‖Δβ (s, ω)‖ ^ 2 ∂μT := integral_const_mul _ _
        rw [hrew, h1, h2, integral_const_mul, h3] at hnn
        dsimp only [a, b, c]
        simpa only [one_mul] using hnn
      have hcs_sq : c ^ 2 ≤ a * b := by
        by_cases hb0 : b = 0
        · have hc0 : c = 0 := by
            by_contra hne
            have h := hq ((a + 1) / (2 * c))
            rw [hb0, mul_zero, add_zero] at h
            have : 2 * ((a + 1) / (2 * c)) * c = a + 1 := by field_simp [hne]
            linarith
          rw [hc0, hb0]; simp
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have h := mul_le_mul_of_nonneg_right (hq (c / b)) hb_pos.le
          have heq : (a - 2 * (c / b) * c + (c / b) ^ 2 * b) * b = a * b - c ^ 2 := by
            field_simp [hb_pos.ne']; ring
          linarith
      have h1' : |c| ≤ Real.sqrt (a * b) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq
      rw [Real.sqrt_mul ha b] at h1'
      exact (le_abs_self c).trans h1'
    have h1 : ∫ s, (1 : ℝ) ^ 2 ∂μT = (T : ℝ) := by
      simp only [μT, timeMeasureT, one_pow, integral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply_univ,
        MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal T.coe_nonneg]
    have h2 : ∫ s, ‖Δβ (s, ω)‖ ^ 2 ∂μT =
        ∫ s in Set.Ioc 0 T, (Δβ (s, ω)) ^ 2 ∂brownianTimeMeasure :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq_abs])
    rw [h1, h2] at hcs
    simpa only [μT, timeMeasureT, one_mul, Real.norm_eq_abs] using hcs
  have hε_ineq : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ ω, (X t ω) ^ 2 ∂wienerMeasure) +
          (1 - ε) * (∫ s in Set.Ioc t T,
            (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
        ∫ s in Set.Ioc t T,
          (∫ ω, 2 * X s ω * Δβ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure := by
    intro ε hε0 _hε1
    let pt (N : ℕ) (k : ℕ) : ℝ≥0 :=
      t + ((k : ℝ≥0) / ((N : ℝ≥0) + 1)) * (T - t)
    let δ (N : ℕ) : ℝ≥0 := (T - t) / ((N : ℝ≥0) + 1)
    have hδ_pos (N : ℕ) : 0 < δ N :=
      div_pos (tsub_pos_of_lt ht_lt) (by positivity)
    have hδ_lim : Tendsto (fun N : ℕ ↦ (δ N : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ ↦ ((T : ℝ) - (t : ℝ)) * (1 / ((N : ℝ) + 1)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((T : ℝ) - (t : ℝ))
      refine h.congr' (Eventually.of_forall fun N ↦ ?_)
      dsimp only [δ]; push_cast [NNReal.coe_sub htT]; ring
    have hpt_mono (N k : ℕ) : pt N k ≤ pt N (k + 1) := by
      dsimp only [pt]
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) zero_le
    have hpt_leT (N k : ℕ) (hk : k ≤ N + 1) : pt N k ≤ T := by
      dsimp only [pt]
      have h1 : (k : ℝ≥0) / ((N : ℝ≥0) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      calc t + (k : ℝ≥0) / ((N : ℝ≥0) + 1) * (T - t)
          ≤ t + 1 * (T - t) := add_le_add_right (mul_le_mul_of_nonneg_right h1 zero_le) _
        _ = T := by rw [one_mul, add_tsub_cancel_of_le htT]
    have hpt_0 (N : ℕ) : pt N 0 = t := by simp [pt]
    have hpt_end (N : ℕ) : pt N (N + 1) = T := by
      dsimp only [pt]
      have hne : ((N : ℝ≥0) + 1) ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, div_self hne, one_mul, add_tsub_cancel_of_le htT]
    have hpt_gap (N k : ℕ) : (pt N (k + 1) : ℝ) - (pt N k : ℝ) = (δ N : ℝ) := by
      dsimp only [pt, δ]; push_cast [NNReal.coe_sub htT]; ring
    have hpm_tendsto (P : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {ω : C(ℝ≥0, ℝ)}
        (hc : ContinuousOn (fun s ↦ P s ω) (Set.Icc 0 T)) :
        Tendsto (fun N : ℕ ↦ pathMod P T (δ N) ω) atTop (𝓝 0) := by
      have huc : UniformContinuousOn (fun s ↦ P s ω) (Set.Icc 0 T) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hc
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨r, hr, hr_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (by linarith)
      have hev : ∀ᶠ N in atTop, (δ N : ℝ) < r / 2 :=
        hδ_lim.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨M, hM⟩ := eventually_atTop.mp hev
      refine ⟨M, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pathMod_nonneg hc)]
      have : Nonempty (RatPairMod T (δ N)) := ratPairMod_nonempty T (δ N)
      have hle : pathMod P T (δ N) ω ≤ η / 2 := ciSup_le fun p ↦ by
        have hq1 : Real.toNNReal p.1.1.1 ∈ Set.Icc (0 : ℝ≥0) T :=
          ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr p.1.1.2.2⟩
        have hq2 : Real.toNNReal p.1.2.1 ∈ Set.Icc (0 : ℝ≥0) T :=
          ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr p.1.2.2.2⟩
        have hdist : dist (Real.toNNReal p.1.1.1) (Real.toNNReal p.1.2.1) < r := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast p.1.1.2.1),
            Real.coe_toNNReal _ (by exact_mod_cast p.1.2.2.1)]
          linarith [p.2, hM N hN]
        have hd := hr_uc _ hq1 _ hq2 hdist
        rw [Real.dist_eq] at hd; exact hd.le
      linarith
    have hstep (N : ℕ) :
        (∫ ω, (X t ω) ^ 2 ∂wienerMeasure) +
          (1 - ε) * (∫ s in Set.Ioc t T,
            (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
        (∫ ω, (∑ k ∈ Finset.range (N + 1),
            2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω)) ∂wienerMeasure) +
        2 * (∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
            (K₁ T ω + K₂ T ω) ∂wienerMeasure) +
        (1 / ε) * (∫ ω, (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
            ((∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) + K₁ T ω + K₂ T ω)
          ∂wienerMeasure) := by
      have hpm_mem (P : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
          (hP_sp : IsStronglyPredictable wienerFiltration P)
          (hP_c : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun s ↦ P s ω) (Set.Icc 0 T))
          (hP_sup : MemLp (supOnIic T P) 2 wienerMeasure) :
          MemLp (pathMod P T (δ N)) 2 wienerMeasure := by
        refine (hP_sup.const_mul 2).mono'
          ((pathMod_stronglyMeasurable hP_sp).mono (wienerFiltration.le T)
            ).aestronglyMeasurable ?_
        filter_upwards [hP_c] with ω hc
        rw [Real.norm_eq_abs, abs_of_nonneg (pathMod_nonneg hc)]
        exact pathMod_le_two_sup hc
      have hpm_eq_of (P Q : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
          (heq : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T, P s ω = Q s ω) :
          pathMod P T (δ N) =ᵐ[wienerMeasure] pathMod Q T (δ N) :=
        heq.mono fun ω hω ↦ iSup_congr fun p ↦ by
          rw [hω _ (Real.toNNReal_le_iff_le_coe.mpr p.1.1.2.2),
            hω _ (Real.toNNReal_le_iff_le_coe.mpr p.1.2.2.2)]
      have hK₁'_c : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun s ↦ K₁' s ω) (Set.Icc 0 T) := by
        filter_upwards [hK₁'_eq, hsol₁.push_cont] with ω he hc
        exact hc.congr fun s hs ↦ he s hs.2
      have hK₂'_c : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun s ↦ K₂' s ω) (Set.Icc 0 T) := by
        filter_upwards [hK₂'_eq, hsol₂.push_cont] with ω he hc
        exact hc.congr fun s hs ↦ he s hs.2
      have hK₁'_sup : MemLp (supOnIic T K₁') 2 wienerMeasure :=
        hK₁_sup_m.ae_eq (hK₁'_eq.mono fun ω hω ↦ by
          change (⨆ s : Set.Iic T, |K₁ s ω|) = ⨆ s : Set.Iic T, |K₁' s ω|
          exact iSup_congr fun s ↦ by rw [hω s s.property])
      have hK₂'_sup : MemLp (supOnIic T K₂') 2 wienerMeasure :=
        hK₂_sup_m.ae_eq (hK₂'_eq.mono fun ω hω ↦ by
          change (⨆ s : Set.Iic T, |K₂ s ω|) = ⨆ s : Set.Iic T, |K₂' s ω|
          exact iSup_congr fun s ↦ by rw [hω s s.property])
      have hpmY_mem := (hpm_mem Y₁ hY₁_sp hY₁_c hY₁_sup).add
        (hpm_mem Y₂ hY₂_sp hY₂_c hY₂_sup)
      have hpmK1_mem : MemLp (pathMod K₁ T (δ N)) 2 wienerMeasure :=
        (hpm_mem K₁' hK₁'_sp hK₁'_c hK₁'_sup).ae_eq (hpm_eq_of K₁' K₁ hK₁'_eq)
      have hpmK2_mem : MemLp (pathMod K₂ T (δ N)) 2 wienerMeasure :=
        (hpm_mem K₂' hK₂'_sp hK₂'_c hK₂'_sup).ae_eq (hpm_eq_of K₂' K₂ hK₂'_eq)
      have hpmA_mem := ((hpm_mem ΔD
        (driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval Δβ)
        hD_c hD_sup).add hpmK1_mem).add hpmK2_mem
      have htele_K1 (ω : C(ℝ≥0, ℝ)) :
          ∑ k ∈ Finset.range (N + 1), (K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) =
            K₁ T ω - K₁ t ω := by
        simpa [hpt_0 N, hpt_end N] using
          Finset.sum_range_sub (fun k ↦ K₁ (pt N k) ω) (N + 1)
      have htele_K2 (ω : C(ℝ≥0, ℝ)) :
          ∑ k ∈ Finset.range (N + 1), (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω) =
            K₂ T ω - K₂ t ω := by
        simpa [hpt_0 N, hpt_end N] using
          Finset.sum_range_sub (fun k ↦ K₂ (pt N k) ω) (N + 1)
      have htele_β (ω : C(ℝ≥0, ℝ))
          (hβ_n : IntegrableOn (fun s ↦ |Δβ (s, ω)|) (Set.Ioc 0 T) brownianTimeMeasure) :
          ∑ k ∈ Finset.range (N + 1),
            ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure =
            ∫ s in Set.Ioc t T, |Δβ (s, ω)| ∂brownianTimeMeasure := by
        have hpart : ∀ m ≤ N + 1, ∑ k ∈ Finset.range m,
            ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure =
            ∫ s in Set.Ioc t (pt N m), |Δβ (s, ω)| ∂brownianTimeMeasure := fun m hm ↦ by
          induction m with
          | zero => simp [hpt_0 N]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
              ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                (hβ_n.mono_set (Set.Ioc_subset_Ioc zero_le
                  (hpt_leT N m (Nat.le_of_succ_le hm))))
                (hβ_n.mono_set (Set.Ioc_subset_Ioc zero_le (hpt_leT N (m + 1) hm))),
              Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right zero_le) (hpt_mono N m)]
        simpa [hpt_end N] using hpart (N + 1) le_rfl
      have hsingle (k : ℕ) (hk : k < N + 1) :
          (∫ ω, (X (pt N k) ω) ^ 2 ∂wienerMeasure) -
            (∫ ω, (X (pt N (k + 1)) ω) ^ 2 ∂wienerMeasure) +
            (1 - ε) * (∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
              (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
          (∫ ω, 2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω) ∂wienerMeasure) +
          2 * (∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
              ((K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) + (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω))
            ∂wienerMeasure) +
          (1 / ε) * (∫ ω,
            (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
              ((∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure) +
                (K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) +
                (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω)) ∂wienerMeasure) := by
        set a := pt N k
        set b := pt N (k + 1)
        have hab : a ≤ b := hpt_mono N k
        have hbT : b ≤ T := hpt_leT N (k + 1) (Nat.succ_le_of_lt hk)
        have haT : a ≤ T := hab.trans hbT
        have hba : (b : ℝ) - (a : ℝ) ≤ (δ N : ℝ) := (hpt_gap N k).le
        have hXa := hX_mem a haT
        have hXb := hX_mem b hbT
        have hΔM_info := wienerItoIntegral_band_norm_sq hab hbT ΔZ
        have hΔM_mem := hΔM_info.1
        have hΔM_zero := integral_mul_wienerIto_inc_zero hab hbT
          ((hX_sp.stronglyAdapted a)) hXa ΔZ
        have hΔD_mem : MemLp (fun ω ↦ ΔD b ω - ΔD a ω) 2 wienerMeasure :=
          (drift_sup_l2_le Δβ).1.const_mul 2 |>.mono'
            ((((driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval Δβ
              ).stronglyAdapted b).mono (wienerFiltration.le b)).sub
             (((driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval Δβ
              ).stronglyAdapted a).mono (wienerFiltration.le a))).aestronglyMeasurable
            (hD_c.mono fun ω hc ↦ by
              rw [Real.norm_eq_abs]
              have h1 : |ΔD b ω| ≤ supOnIic T ΔD ω := le_supOnIic hbT hc
              have h2 : |ΔD a ω| ≤ supOnIic T ΔD ω := le_supOnIic haT hc
              linarith [abs_sub (ΔD b ω) (ΔD a ω)])
        have hK1_mem : MemLp (fun ω ↦ K₁ b ω - K₁ a ω) 2 wienerMeasure :=
          hsol₁.push_memLp.mono'
            (((hsol₁.push_adapted b hbT).mono (wienerFiltration.le b)).sub
             ((hsol₁.push_adapted a haT).mono (wienerFiltration.le a))).aestronglyMeasurable
            (by
              filter_upwards [hsol₁.push_zero, hsol₁.push_mono] with ω h0 hm
              have h1 : 0 ≤ K₁ a ω := by
                have h := hm ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
              have h2 := hm ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ hab
              have h3 := hm ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
              rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h2)]
              linarith)
        have hK2_mem : MemLp (fun ω ↦ K₂ b ω - K₂ a ω) 2 wienerMeasure :=
          hsol₂.push_memLp.mono'
            (((hsol₂.push_adapted b hbT).mono (wienerFiltration.le b)).sub
             ((hsol₂.push_adapted a haT).mono (wienerFiltration.le a))).aestronglyMeasurable
            (by
              filter_upwards [hsol₂.push_zero, hsol₂.push_mono] with ω h0 hm
              have h1 : 0 ≤ K₂ a ω := by
                have h := hm ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
              have h2 := hm ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ hab
              have h3 := hm ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
              rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h2)]
              linarith)
        have hΔA_mem := hΔD_mem.add (hK1_mem.sub hK2_mem)
        have hpt_alg : ∀ᵐ ω ∂wienerMeasure,
            (X a ω) ^ 2 - (X b ω) ^ 2 +
              (1 - ε) * (ΔM b ω - ΔM a ω) ^ 2 ≤
            2 * X a ω * (ΔD b ω - ΔD a ω) -
              2 * X a ω * (ΔM b ω - ΔM a ω) +
            2 * ((pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
              ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) +
            (1 / ε) * ((pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
              ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) := by
          have hβω := ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (Lp.memLp Δβ)).integrable one_le_two).prod_left_ae
          filter_upwards [hsol₁.process_eq, hsol₂.process_eq, hD_sub_ae, hM_sub_ae haT,
            hM_sub_ae hbT, hY₁_c, hY₂_c, hS_cont, hD_c, hD_eq, hβω,
            hsol₁.obstacle_le, hsol₂.obstacle_le, hsol₁.push_mono, hsol₂.push_mono,
            hsol₁.push_cont, hsol₂.push_cont, hsol₁.skorokhod_flat, hsol₂.skorokhod_flat]
            with ω hp1 hp2 hDs hMa hMb hY1c hY2c hSc hDc hDe hβi ho1 ho2 hm1 hm2 hc1 hc2 hf1 hf2
          have hinc : X b ω = X a ω - (ΔD b ω - ΔD a ω) -
              ((K₁ b ω - K₁ a ω) - (K₂ b ω - K₂ a ω)) + (ΔM b ω - ΔM a ω) := by
            dsimp only [X]
            have := hp1 b hbT; have := hp1 a haT; have := hp2 b hbT; have := hp2 a haT
            linarith [hDs a b hab hbT]
          set da := (ΔD b ω - ΔD a ω) + ((K₁ b ω - K₁ a ω) - (K₂ b ω - K₂ a ω))
          set dm := ΔM b ω - ΔM a ω
          have hid : (X a ω) ^ 2 - (X b ω) ^ 2 + dm ^ 2 =
              2 * X a ω * da - 2 * X a ω * dm + 2 * dm * da - da ^ 2 := by
            rw [hinc]; ring
          have hyoung : 2 * dm * da ≤ ε * dm ^ 2 + (1 / ε) * da ^ 2 := by
            have hsq := sq_nonneg (Real.sqrt ε * dm - (1 / Real.sqrt ε) * da)
            have hrt : Real.sqrt ε * (1 / Real.sqrt ε) = 1 :=
              mul_one_div_cancel (Real.sqrt_pos.mpr hε0).ne'
            have hs1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
            have hs2 : (1 / Real.sqrt ε) ^ 2 = 1 / ε := by
              rw [div_pow, one_pow, Real.sq_sqrt hε0.le]
            rw [sub_sq, mul_pow, mul_pow, hs1, hs2] at hsq
            have hmid : 2 * (Real.sqrt ε * dm) * (1 / Real.sqrt ε * da) = 2 * dm * da := by
              rw [show 2 * (Real.sqrt ε * dm) * (1 / Real.sqrt ε * da) =
                2 * (Real.sqrt ε * (1 / Real.sqrt ε)) * dm * da by ring, hrt]; ring
            linarith [hsq, hmid]
          have hK_cross := path_increment_cross_bound (S := fun r ↦ S r ω)
            (Y₁ := fun r ↦ Y₁ r ω) (Y₂ := fun r ↦ Y₂ r ω)
            (K₁ := fun r ↦ K₁ r ω) (K₂ := fun r ↦ K₂ r ω)
            (hδ_pos N) hab hbT hba hY1c hY2c hSc ho1 ho2
            (hm1 ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ hab)
            (hm2 ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ hab) hf1 hf2
          have hpm_eq₁ : pathMod (fun t _ ↦ Y₁ t ω) T (δ N) 0 = pathMod Y₁ T (δ N) ω := rfl
          have hpm_eq₂ : pathMod (fun t _ ↦ Y₂ t ω) T (δ N) 0 = pathMod Y₂ T (δ N) ω := rfl
          rw [hpm_eq₁, hpm_eq₂] at hK_cross
          have hda_abs : |da| ≤
              pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω := by
            have h1 := abs_sub_le_pathMod (X := ΔD) (hδ_pos N) hbT haT (by
              rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]; exact hba) hDc
            have h2 := abs_sub_le_pathMod (X := K₁) (hδ_pos N) hbT haT (by
              rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]; exact hba) hc1
            have h3 := abs_sub_le_pathMod (X := K₂) (hδ_pos N) hbT haT (by
              rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]; exact hba) hc2
            linarith [abs_add_le (ΔD b ω - ΔD a ω) ((K₁ b ω - K₁ a ω) - (K₂ b ω - K₂ a ω)),
              abs_sub (K₁ b ω - K₁ a ω) (K₂ b ω - K₂ a ω)]
          have hda_l1 : |da| ≤
              (∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω) := by
            have hD_ab : ΔD b ω - ΔD a ω =
                ∫ s in Set.Ioc a b, Δβ (s, ω) ∂brownianTimeMeasure := by
              change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                  ContinuousMap.measurable_eval Δβ b ω -
                MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                  ContinuousMap.measurable_eval Δβ a ω = _
              rw [hDe b hbT, hDe a haT]
              have hIb : IntegrableOn (fun s ↦ Δβ (s, ω)) (Set.Ioc 0 b) brownianTimeMeasure := by
                dsimp only [IntegrableOn]
                rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hbT]
                exact hβi.restrict
              have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
                measurableSet_Ioc (hIb.mono_set (Set.Ioc_subset_Ioc_right hab))
                (hIb.mono_set (Set.Ioc_subset_Ioc_left zero_le))
              rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hab] at hun
              exact (eq_sub_of_add_eq' hun.symm).symm
            have h1 : |ΔD b ω - ΔD a ω| ≤
                ∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure := by
              rw [hD_ab]; exact abs_integral_le_integral_abs
            have hK1_nn := sub_nonneg.mpr (hm1 ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ hab)
            have hK2_nn := sub_nonneg.mpr (hm2 ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ hab)
            have h2 := abs_sub (K₁ b ω - K₁ a ω) (K₂ b ω - K₂ a ω)
            rw [abs_of_nonneg hK1_nn, abs_of_nonneg hK2_nn] at h2
            linarith [abs_add_le (ΔD b ω - ΔD a ω) ((K₁ b ω - K₁ a ω) - (K₂ b ω - K₂ a ω))]
          have hda_sq : da ^ 2 ≤
              (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
                ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                  (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω)) := by
            rw [← sq_abs da, sq]
            exact mul_le_mul hda_abs hda_l1 (abs_nonneg _)
              ((abs_nonneg _).trans hda_abs)
          have h1ε : (1 / ε) * da ^ 2 ≤
              (1 / ε) * ((pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
                ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                  (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) :=
            mul_le_mul_of_nonneg_left hda_sq (by positivity)
          have hda_exp : 2 * X a ω * da =
              2 * X a ω * (ΔD b ω - ΔD a ω) +
                2 * ((X a ω) * ((K₁ b ω - K₁ a ω) - (K₂ b ω - K₂ a ω))) := by
            dsimp only [da]; ring
          linarith [hid, hyoung, hK_cross, h1ε, hda_exp, sq_nonneg da]
        have hΔβ_ab_mem : MemLp
            (fun ω ↦ ∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure)
            2 wienerMeasure := by
          have : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc a b)) := ⟨by
            simp [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
              MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
          have hsm_ab : AEStronglyMeasurable
              (fun ω ↦ ∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure)
              wienerMeasure :=
            ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
              ).mono_measure (Measure.prod_mono
                (Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le hbT) le_rfl) le_rfl)
              ).norm.integrable one_le_two |>.integral_prod_right.aestronglyMeasurable
          have hβω := ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (Lp.memLp Δβ)).integrable one_le_two).prod_left_ae
          refine hΔβ_abs_mem.mono' hsm_ab (hβω.mono fun ω hβi ↦ ?_)
          have hnn : 0 ≤ ∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure :=
            integral_nonneg fun _ ↦ abs_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact setIntegral_mono_set
            (hβi.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
            (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Set.Ioc_subset_Ioc zero_le hbT))
        have hiL1 : Integrable (fun ω ↦ (X a ω) ^ 2 - (X b ω) ^ 2) wienerMeasure :=
          hXa.integrable_sq.sub hXb.integrable_sq
        have hiL2 : Integrable (fun ω ↦ (1 - ε) * (ΔM b ω - ΔM a ω) ^ 2) wienerMeasure :=
          hΔM_mem.integrable_sq.const_mul (1 - ε)
        have hiR1 : Integrable (fun ω ↦ 2 * X a ω * (ΔD b ω - ΔD a ω)) wienerMeasure :=
          ((hXa.integrable_mul hΔD_mem).const_mul 2).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
        have hiR2 : Integrable (fun ω ↦ 2 * X a ω * (ΔM b ω - ΔM a ω)) wienerMeasure :=
          ((hXa.integrable_mul hΔM_mem).const_mul 2).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
        have hiR3 : Integrable (fun ω ↦ 2 * ((pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
            ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω)))) wienerMeasure :=
          (hpmY_mem.integrable_mul (hK1_mem.add hK2_mem)).const_mul 2
        have hiR4 : Integrable (fun ω ↦ (1 / ε) *
            ((pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
              ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω)))) wienerMeasure :=
          (hpmA_mem.integrable_mul ((hΔβ_ab_mem.add hK1_mem).add hK2_mem)).const_mul (1 / ε)
        have hmono := integral_mono_ae (hiL1.add hiL2)
          (((hiR1.sub hiR2).add hiR3).add hiR4) hpt_alg
        have hL_eq : ∫ ω, ((X a ω) ^ 2 - (X b ω) ^ 2) +
              (1 - ε) * (ΔM b ω - ΔM a ω) ^ 2 ∂wienerMeasure =
            (∫ ω, (X a ω) ^ 2 ∂wienerMeasure) - (∫ ω, (X b ω) ^ 2 ∂wienerMeasure) +
              (1 - ε) * (∫ s in Set.Ioc a b,
                (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) := by
          rw [integral_add hiL1 hiL2, integral_sub hXa.integrable_sq hXb.integrable_sq,
            integral_const_mul, hΔM_info.2]
        have hR_eq : ∫ ω, ((2 * X a ω * (ΔD b ω - ΔD a ω) -
                2 * X a ω * (ΔM b ω - ΔM a ω)) +
              2 * ((pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
                ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω)))) +
              (1 / ε) * ((pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
                ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                  (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) ∂wienerMeasure =
            (∫ ω, 2 * X a ω * (ΔD b ω - ΔD a ω) ∂wienerMeasure) +
              2 * (∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
                ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω)) ∂wienerMeasure) +
              (1 / ε) * (∫ ω,
                (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
                  ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                    (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω)) ∂wienerMeasure) := by
          have hA : ∫ ω, ((2 * X a ω * (ΔD b ω - ΔD a ω) -
                  2 * X a ω * (ΔM b ω - ΔM a ω)) +
                2 * ((pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
                  ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω)))) +
                (1 / ε) *
                  ((pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
                  ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                    (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) ∂wienerMeasure =
              (∫ ω, (2 * X a ω * (ΔD b ω - ΔD a ω) -
                  2 * X a ω * (ΔM b ω - ΔM a ω)) +
                2 * ((pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
                  ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) ∂wienerMeasure) +
              ∫ ω, (1 / ε) *
                ((pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
                  ((∫ s in Set.Ioc a b, |Δβ (s, ω)| ∂brownianTimeMeasure) +
                    (K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) ∂wienerMeasure :=
            integral_add ((hiR1.sub hiR2).add hiR3) hiR4
          have hB : ∫ ω, (2 * X a ω * (ΔD b ω - ΔD a ω) -
                  2 * X a ω * (ΔM b ω - ΔM a ω)) +
                2 * ((pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
                  ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) ∂wienerMeasure =
              (∫ ω, 2 * X a ω * (ΔD b ω - ΔD a ω) -
                  2 * X a ω * (ΔM b ω - ΔM a ω) ∂wienerMeasure) +
              ∫ ω, 2 * ((pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
                ((K₁ b ω - K₁ a ω) + (K₂ b ω - K₂ a ω))) ∂wienerMeasure :=
            integral_add (hiR1.sub hiR2) hiR3
          rw [hA, hB, integral_sub hiR1 hiR2, integral_const_mul, integral_const_mul]
          have hz2 : ∫ ω, 2 * X a ω * (ΔM b ω - ΔM a ω) ∂wienerMeasure = 0 := by
            have : (fun ω ↦ 2 * X a ω * (ΔM b ω - ΔM a ω)) =
                fun ω ↦ 2 * (X a ω * (ΔM b ω - ΔM a ω)) := by ext _; ring
            rw [this, integral_const_mul, hΔM_zero, mul_zero]
          rw [hz2, sub_zero]
        dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
        rw [hL_eq, hR_eq] at hmono
        exact hmono
      have hR1_eq : ∑ k ∈ Finset.range (N + 1),
          ∫ ω, 2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω) ∂wienerMeasure =
          ∫ ω, ∑ k ∈ Finset.range (N + 1),
            2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω) ∂wienerMeasure :=
        (integral_finsetSum _ fun k hk ↦ by
          have hbT : pt N (k + 1) ≤ T :=
            hpt_leT N (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
          have haT : pt N k ≤ T := (hpt_mono N k).trans hbT
          have hD_sp : IsStronglyPredictable wienerFiltration ΔD :=
            driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval Δβ
          have hD_k : MemLp (fun ω ↦ ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω) 2 wienerMeasure :=
            (hD_sup.const_mul 2).mono'
              ((((hD_sp.stronglyAdapted (pt N (k + 1))).mono (wienerFiltration.le _)
                ).aestronglyMeasurable).sub
               (((hD_sp.stronglyAdapted (pt N k)).mono (wienerFiltration.le _)
                ).aestronglyMeasurable))
              (hD_c.mono fun ω hc ↦ by
                rw [Real.norm_eq_abs]
                have h1 : |ΔD (pt N (k + 1)) ω| ≤ supOnIic T ΔD ω := le_supOnIic hbT hc
                have h2 : |ΔD (pt N k) ω| ≤ supOnIic T ΔD ω := le_supOnIic haT hc
                linarith [abs_sub (ΔD (pt N (k + 1)) ω) (ΔD (pt N k) ω)])
          exact (((hX_mem _ haT).integrable_mul hD_k).const_mul 2).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)).symm
      have hR2_le : ∑ k ∈ Finset.range (N + 1),
          ∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
            ((K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) + (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω))
            ∂wienerMeasure ≤
          ∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
            (K₁ T ω + K₂ T ω) ∂wienerMeasure := by
        rw [← integral_finsetSum _ fun k hk ↦ by
          have hbT := hpt_leT N (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
          have haT := (hpt_mono N k).trans hbT
          refine hpmY_mem.integrable_mul (hsol₁.push_memLp.add hsol₂.push_memLp |>.mono'
            ((((hsol₁.push_adapted _ hbT).mono (wienerFiltration.le _)).sub
              ((hsol₁.push_adapted _ haT).mono (wienerFiltration.le _))).add
             (((hsol₂.push_adapted _ hbT).mono (wienerFiltration.le _)).sub
              ((hsol₂.push_adapted _ haT).mono (wienerFiltration.le _)))).aestronglyMeasurable
            (by
              filter_upwards [hsol₁.push_zero, hsol₁.push_mono, hsol₂.push_zero, hsol₂.push_mono]
                with ω h10 h1m h20 h2m
              have a1 : 0 ≤ K₁ (pt N k) ω := by
                have h := h1m ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
              have a2 := h1m ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ (hpt_mono N k)
              have a3 := h1m ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
              have b1 : 0 ≤ K₂ (pt N k) ω := by
                have h := h2m ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
              have b2 := h2m ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ (hpt_mono N k)
              have b3 := h2m ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
              rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sub_nonneg.mpr a2)
                (sub_nonneg.mpr b2))]
              dsimp only [Pi.add_apply]; linarith))]
        refine integral_mono_ae ?_ (hpmY_mem.integrable_mul (hsol₁.push_memLp.add hsol₂.push_memLp))
          (by
            filter_upwards [hY₁_c, hY₂_c, hsol₁.push_zero, hsol₁.push_mono,
              hsol₂.push_zero, hsol₂.push_mono] with ω h1c h2c h10 h1m h20 h2m
            rw [← Finset.mul_sum, Finset.sum_add_distrib, htele_K1 ω, htele_K2 ω]
            have hnn := add_nonneg (pathMod_nonneg (δ := δ N) h1c) (pathMod_nonneg (δ := δ N) h2c)
            have hK1t : 0 ≤ K₁ t ω := by
              have h := h1m ⟨zero_le, zero_le⟩ ⟨zero_le, htT⟩ zero_le; linarith
            have hK2t : 0 ≤ K₂ t ω := by
              have h := h2m ⟨zero_le, zero_le⟩ ⟨zero_le, htT⟩ zero_le; linarith
            exact mul_le_mul_of_nonneg_left (by linarith) hnn)
        exact integrable_finsetSum _ fun k hk ↦ by
          have hbT := hpt_leT N (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
          have haT := (hpt_mono N k).trans hbT
          refine hpmY_mem.integrable_mul ((hsol₁.push_memLp.add hsol₂.push_memLp).mono'
            ((((hsol₁.push_adapted _ hbT).mono (wienerFiltration.le _)).sub
              ((hsol₁.push_adapted _ haT).mono (wienerFiltration.le _))).add
             (((hsol₂.push_adapted _ hbT).mono (wienerFiltration.le _)).sub
              ((hsol₂.push_adapted _ haT).mono (wienerFiltration.le _)))).aestronglyMeasurable
            (by
              filter_upwards [hsol₁.push_zero, hsol₁.push_mono, hsol₂.push_zero, hsol₂.push_mono]
                with ω h10 h1m h20 h2m
              have a1 : 0 ≤ K₁ (pt N k) ω := by
                have h := h1m ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
              have a2 := h1m ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ (hpt_mono N k)
              have a3 := h1m ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
              have b1 : 0 ≤ K₂ (pt N k) ω := by
                have h := h2m ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
              have b2 := h2m ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ (hpt_mono N k)
              have b3 := h2m ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
              rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sub_nonneg.mpr a2)
                (sub_nonneg.mpr b2))]
              dsimp only [Pi.add_apply]; linarith))
      have hR3_le : ∑ k ∈ Finset.range (N + 1),
          ∫ ω, (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
            ((∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure) +
              (K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) +
              (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω)) ∂wienerMeasure ≤
          ∫ ω, (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
            ((∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) + K₁ T ω + K₂ T ω)
            ∂wienerMeasure := by
        have hβω := ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp Δβ)).integrable one_le_two).prod_left_ae
        have hint_k : ∀ k ∈ Finset.range (N + 1), Integrable
            (fun ω ↦ (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
              ((∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure) +
                (K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) +
                (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω))) wienerMeasure := fun k hk ↦ by
          have hbT := hpt_leT N (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
          have haT := (hpt_mono N k).trans hbT
          have : IsFiniteMeasure
              (brownianTimeMeasure.restrict (Set.Ioc (pt N k) (pt N (k + 1)))) := ⟨by
            simp [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
              MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
          refine hpmA_mem.integrable_mul
            (((hΔβ_abs_mem.add hsol₁.push_memLp).add hsol₂.push_memLp).mono'
              ((((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
                ).mono_measure (Measure.prod_mono
                  (Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le hbT) le_rfl) le_rfl)
                ).norm.integrable one_le_two |>.integral_prod_right.aestronglyMeasurable.add
                (((hsol₁.push_adapted _ hbT).mono (wienerFiltration.le _)).sub
                 ((hsol₁.push_adapted _ haT).mono (wienerFiltration.le _))).aestronglyMeasurable
                ).add
                (((hsol₂.push_adapted _ hbT).mono (wienerFiltration.le _)).sub
                 ((hsol₂.push_adapted _ haT).mono (wienerFiltration.le _))).aestronglyMeasurable)
              (by
                filter_upwards [hβω, hsol₁.push_zero, hsol₁.push_mono,
                  hsol₂.push_zero, hsol₂.push_mono] with ω hβi h10 h1m h20 h2m
                have a1 : 0 ≤ K₁ (pt N k) ω := by
                  have h := h1m ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
                have a2 := h1m ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ (hpt_mono N k)
                have a3 := h1m ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
                have b1 : 0 ≤ K₂ (pt N k) ω := by
                  have h := h2m ⟨zero_le, zero_le⟩ ⟨zero_le, haT⟩ zero_le; linarith
                have b2 := h2m ⟨zero_le, haT⟩ ⟨zero_le, hbT⟩ (hpt_mono N k)
                have b3 := h2m ⟨zero_le, hbT⟩ ⟨zero_le, le_rfl⟩ hbT
                have hb_le : ∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
                    |Δβ (s, ω)| ∂brownianTimeMeasure ≤
                    ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure :=
                  setIntegral_mono_set
                    (hβi.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
                    (ae_of_all _ fun _ ↦ abs_nonneg _)
                    (Eventually.of_forall (Set.Ioc_subset_Ioc zero_le hbT))
                have hnn_b : 0 ≤ ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)|
                    ∂brownianTimeMeasure := integral_nonneg fun _ ↦ abs_nonneg _
                rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (add_nonneg hnn_b
                  (sub_nonneg.mpr a2)) (sub_nonneg.mpr b2))]
                dsimp only [Pi.add_apply]; linarith))
        rw [← integral_finsetSum _ hint_k]
        refine integral_mono_ae (integrable_finsetSum _ hint_k)
          (hpmA_mem.integrable_mul ((hΔβ_abs_mem.add hsol₁.push_memLp).add hsol₂.push_memLp)) ?_
        filter_upwards [hβω, hD_c, hsol₁.push_cont, hsol₂.push_cont,
          hsol₁.push_zero, hsol₁.push_mono, hsol₂.push_zero, hsol₂.push_mono]
          with ω hβi hDc hc1 hc2 h10 h1m h20 h2m
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          htele_β ω hβi.norm, htele_K1 ω, htele_K2 ω]
        have hnn := add_nonneg (add_nonneg (pathMod_nonneg (δ := δ N) hDc)
          (pathMod_nonneg (δ := δ N) hc1)) (pathMod_nonneg (δ := δ N) hc2)
        have hsub : ∫ s in Set.Ioc t T, |Δβ (s, ω)| ∂brownianTimeMeasure ≤
            ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure :=
          setIntegral_mono_set
            (hβi.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
            (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Set.Ioc_subset_Ioc zero_le le_rfl))
        have hK1t : 0 ≤ K₁ t ω := by
          have h := h1m ⟨zero_le, zero_le⟩ ⟨zero_le, htT⟩ zero_le; linarith
        have hK2t : 0 ≤ K₂ t ω := by
          have h := h2m ⟨zero_le, zero_le⟩ ⟨zero_le, htT⟩ zero_le; linarith
        exact mul_le_mul_of_nonneg_left (by linarith) hnn
      have hsum_le : ∑ k ∈ Finset.range (N + 1),
          ((∫ ω, (X (pt N k) ω) ^ 2 ∂wienerMeasure) -
            (∫ ω, (X (pt N (k + 1)) ω) ^ 2 ∂wienerMeasure) +
            (1 - ε) * (∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
              (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure)) ≤
          ∑ k ∈ Finset.range (N + 1),
          ((∫ ω, 2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω) ∂wienerMeasure) +
          2 * (∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
              ((K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) + (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω))
            ∂wienerMeasure) +
          (1 / ε) * (∫ ω,
            (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
              ((∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure) +
                (K₁ (pt N (k + 1)) ω - K₁ (pt N k) ω) +
                (K₂ (pt N (k + 1)) ω - K₂ (pt N k) ω)) ∂wienerMeasure)) :=
        Finset.sum_le_sum fun k hk ↦ hsingle k (Finset.mem_range.mp hk)
      have hLHS_X : ∑ k ∈ Finset.range (N + 1),
          ((∫ ω, (X (pt N k) ω) ^ 2 ∂wienerMeasure) -
            (∫ ω, (X (pt N (k + 1)) ω) ^ 2 ∂wienerMeasure)) =
          ∫ ω, (X t ω) ^ 2 ∂wienerMeasure := by
        have hsub := Finset.sum_range_sub'
          (fun k ↦ ∫ ω, (X (pt N k) ω) ^ 2 ∂wienerMeasure) (N + 1)
        rw [hpt_0 N, hpt_end N] at hsub
        have hT0 : ∫ ω, (X T ω) ^ 2 ∂wienerMeasure = 0 := by
          have h0 : (fun ω ↦ (X T ω) ^ 2) =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hsol₁.terminal_ae, hsol₂.terminal_ae] with ω h1 h2
            dsimp only [X]; rw [h1, h2]; ring
          simp [integral_congr_ae h0]
        linarith
      have hZ_int_all : IntegrableOn
          (fun s ↦ ∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) (Set.Ioc 0 T) brownianTimeMeasure :=
        (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp ΔZ)).integrable_sq.integral_prod_left
      have hLHS_Z : ∑ k ∈ Finset.range (N + 1),
          ∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
            (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure =
          ∫ s in Set.Ioc t T,
            (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
        have hpart : ∀ m ≤ N + 1, ∑ k ∈ Finset.range m,
            ∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
              (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure =
            ∫ s in Set.Ioc t (pt N m),
              (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := fun m hm ↦ by
          induction m with
          | zero => simp [hpt_0 N]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
              ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                (hZ_int_all.mono_set (Set.Ioc_subset_Ioc zero_le
                  (hpt_leT N m (Nat.le_of_succ_le hm))))
                (hZ_int_all.mono_set (Set.Ioc_subset_Ioc zero_le (hpt_leT N (m + 1) hm))),
              Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right zero_le) (hpt_mono N m)]
        simpa [hpt_end N] using hpart (N + 1) le_rfl
      rw [Finset.sum_add_distrib, hLHS_X, ← Finset.mul_sum, hLHS_Z,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      rw [hR1_eq] at hsum_le
      exact hsum_le.trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hR2_le (by norm_num : (0 : ℝ) ≤ 2)))
        (mul_le_mul_of_nonneg_left hR3_le (by positivity : (0 : ℝ) ≤ 1 / ε)))
    -- Take `N → ∞` on all 3 RHS terms via dominated convergence!
    have hlim1 : Tendsto (fun N : ℕ ↦
        ∫ ω, (∑ k ∈ Finset.range (N + 1),
          2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω)) ∂wienerMeasure)
        atTop (𝓝 (∫ s in Set.Ioc t T,
          (∫ ω, 2 * X s ω * Δβ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure)) := by
      have hrhs_eq : ∫ s in Set.Ioc t T,
          (∫ ω, 2 * X s ω * Δβ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure =
          ∫ ω, (∫ s in Set.Ioc t T, 2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure)
            ∂wienerMeasure := by
        have hprod_i : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * X z.1 z.2 * Δβ z)
            ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) := by
          have : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc t T)) := ⟨by
            simp [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
              MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
          have hX_p : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X z.1 z.2) 2
              ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
            (memLp_two_iff_integrable_sq
              (hX_sp.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable).mpr
              ((((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ))
                  (brownianTimeMeasure.restrict (Set.Ioc t T))).mul_prod
                hX_sup.integrable_sq).congr (ae_of_all _ fun _ ↦ one_mul _)).mono'
                ((hX_sp.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable.pow 2)
                (by
                  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
                    (ae_restrict_mem measurableSet_Ioc),
                    Measure.quasiMeasurePreserving_snd.ae hX_c] with z hz hc
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  have h := pow_le_pow_left₀ (abs_nonneg _) (le_supOnIic hz.2 hc) 2
                  rwa [sq_abs] at h))
          have hβ_p : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Δβ z) 2
              ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
            (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
              ).mono_measure (Measure.prod_mono
                (Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le le_rfl) le_rfl) le_rfl)
          exact ((hX_p.integrable_mul hβ_p).const_mul 2).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
        exact (integral_prod _ hprod_i).symm.trans (integral_prod_symm _ hprod_i)
      rw [hrhs_eq]
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ 2 * supOnIic T X ω *
          ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) ?_
        (((hX_sup.integrable_mul hΔβ_abs_mem).const_mul 2).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)) ?_ ?_
      · intro N
        have hD_sp : IsStronglyPredictable wienerFiltration ΔD :=
          driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval Δβ
        exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          ((((hX_sp.stronglyAdapted (pt N k)).mono (wienerFiltration.le _)
            ).aestronglyMeasurable).const_mul 2).mul
            ((((hD_sp.stronglyAdapted (pt N (k + 1))).mono (wienerFiltration.le _)
              ).aestronglyMeasurable).sub
             (((hD_sp.stronglyAdapted (pt N k)).mono (wienerFiltration.le _)
              ).aestronglyMeasurable))
      · intro N
        have hβω := ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp Δβ)).integrable one_le_two).prod_left_ae
        filter_upwards [hX_c, hD_eq, hβω] with ω hXc hDe hβi
        rw [Real.norm_eq_abs]
        calc |∑ k ∈ Finset.range (N + 1),
              2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω)|
            ≤ ∑ k ∈ Finset.range (N + 1),
              |2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (N + 1),
              2 * supOnIic T X ω *
                ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hbT := hpt_leT N (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
              have haT := (hpt_mono N k).trans hbT
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hD_ab : ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω =
                  ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), Δβ (s, ω) ∂brownianTimeMeasure := by
                change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                    ContinuousMap.measurable_eval Δβ (pt N (k + 1)) ω -
                  MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                    ContinuousMap.measurable_eval Δβ (pt N k) ω = _
                rw [hDe _ hbT, hDe _ haT]
                have hIb : IntegrableOn (fun s ↦ Δβ (s, ω)) (Set.Ioc 0 (pt N (k + 1)))
                    brownianTimeMeasure := by
                  dsimp only [IntegrableOn]
                  rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hbT]; exact hβi.restrict
                have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
                  measurableSet_Ioc (hIb.mono_set (Set.Ioc_subset_Ioc_right (hpt_mono N k)))
                  (hIb.mono_set (Set.Ioc_subset_Ioc_left zero_le))
                rw [Set.Ioc_union_Ioc_eq_Ioc zero_le (hpt_mono N k)] at hun
                exact (eq_sub_of_add_eq' hun.symm).symm
              rw [hD_ab]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (le_supOnIic haT hXc) (by norm_num))
                abs_integral_le_integral_abs (abs_nonneg _)
                (mul_nonneg (by norm_num) (supOnIic_nonneg hXc))
          _ = 2 * supOnIic T X ω *
              ∫ s in Set.Ioc t T, |Δβ (s, ω)| ∂brownianTimeMeasure := by
              rw [← Finset.mul_sum]
              congr 1
              have hβ_abs : IntegrableOn (fun s ↦ |Δβ (s, ω)|)
                  (Set.Ioc 0 T) brownianTimeMeasure :=
                hβi.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
              have hpart : ∀ m ≤ N + 1, ∑ k ∈ Finset.range m,
                  ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure =
                  ∫ s in Set.Ioc t (pt N m), |Δβ (s, ω)| ∂brownianTimeMeasure := fun m hm ↦ by
                induction m with
                | zero => simp [hpt_0 N]
                | succ m ih =>
                  rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
                    ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                      (hβ_abs.mono_set (Set.Ioc_subset_Ioc zero_le
                        (hpt_leT N m (Nat.le_of_succ_le hm))))
                      (hβ_abs.mono_set (Set.Ioc_subset_Ioc zero_le (hpt_leT N (m + 1) hm))),
                    Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right zero_le) (hpt_mono N m)]
              simpa [hpt_end N] using hpart (N + 1) le_rfl
          _ ≤ 2 * supOnIic T X ω *
              ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hβi.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
                  (Eventually.of_forall (Set.Ioc_subset_Ioc zero_le le_rfl)))
                (mul_nonneg (by norm_num) (supOnIic_nonneg hXc))
      · have hβω := ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp Δβ)).integrable one_le_two).prod_left_ae
        filter_upwards [hX_c, hD_eq, hβω] with ω hXc hDe hβi
        have hpm_lim := hpm_tendsto X hXc
        have hdiff_bd (N : ℕ) :
            |(∑ k ∈ Finset.range (N + 1),
                2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω)) -
              ∫ s in Set.Ioc t T, 2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure| ≤
            2 * pathMod X T (δ N) ω *
              ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure := by
          have hI_split : ∫ s in Set.Ioc t T, 2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure =
              ∑ k ∈ Finset.range (N + 1),
                ∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
                  2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure := by
            have hI_all : IntegrableOn (fun s ↦ 2 * X s ω * Δβ (s, ω)) (Set.Ioc 0 T)
                brownianTimeMeasure := by
              refine (hβi.norm.const_mul (2 * supOnIic T X ω)).mono' ?_ ?_
              · exact ((hXc.mono (Set.Ioc_subset_Icc_self) |>.aestronglyMeasurable
                  measurableSet_Ioc).const_mul 2).mul hβi.aestronglyMeasurable
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (le_supOnIic hs.2 hXc) (by norm_num)) (abs_nonneg _)
            have hpart : ∀ m ≤ N + 1, ∑ k ∈ Finset.range m,
                ∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
                  2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure =
                ∫ s in Set.Ioc t (pt N m),
                  2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure := fun m hm ↦ by
              induction m with
              | zero => simp [hpt_0 N]
              | succ m ih =>
                rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
                  ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                    (hI_all.mono_set (Set.Ioc_subset_Ioc zero_le
                      (hpt_leT N m (Nat.le_of_succ_le hm))))
                    (hI_all.mono_set (Set.Ioc_subset_Ioc zero_le (hpt_leT N (m + 1) hm))),
                  Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right zero_le) (hpt_mono N m)]
            simpa [hpt_end N] using (hpart (N + 1) le_rfl).symm
          rw [hI_split, ← Finset.sum_sub_distrib]
          calc |∑ k ∈ Finset.range (N + 1),
                (2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω) -
                  ∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
                    2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure)|
              ≤ ∑ k ∈ Finset.range (N + 1),
                |2 * X (pt N k) ω * (ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω) -
                  ∫ s in Set.Ioc (pt N k) (pt N (k + 1)),
                    2 * X s ω * Δβ (s, ω) ∂brownianTimeMeasure| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (N + 1),
                2 * pathMod X T (δ N) ω *
                  ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hbT := hpt_leT N (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
                have haT := (hpt_mono N k).trans hbT
                have hIb : IntegrableOn (fun s ↦ Δβ (s, ω)) (Set.Ioc 0 (pt N (k + 1)))
                    brownianTimeMeasure := by
                  dsimp only [IntegrableOn]
                  rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hbT]; exact hβi.restrict
                have hI_k : IntegrableOn (fun s ↦ Δβ (s, ω)) (Set.Ioc (pt N k) (pt N (k + 1)))
                    brownianTimeMeasure := hIb.mono_set (Set.Ioc_subset_Ioc_left zero_le)
                have hD_ab : ΔD (pt N (k + 1)) ω - ΔD (pt N k) ω =
                    ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), Δβ (s, ω) ∂brownianTimeMeasure := by
                  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                      ContinuousMap.measurable_eval Δβ (pt N (k + 1)) ω -
                    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod T
                      ContinuousMap.measurable_eval Δβ (pt N k) ω = _
                  rw [hDe _ hbT, hDe _ haT]
                  have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
                    measurableSet_Ioc (hIb.mono_set (Set.Ioc_subset_Ioc_right (hpt_mono N k)))
                    hI_k
                  rw [Set.Ioc_union_Ioc_eq_Ioc zero_le (hpt_mono N k)] at hun
                  exact (eq_sub_of_add_eq' hun.symm).symm
                have hI_X : IntegrableOn (fun s ↦ 2 * X s ω * Δβ (s, ω))
                    (Set.Ioc (pt N k) (pt N (k + 1))) brownianTimeMeasure := by
                  refine (hI_k.norm.const_mul (2 * supOnIic T X ω)).mono' ?_ ?_
                  · exact ((hXc.mono (Set.Ioc_subset_Icc_self.trans
                        (Set.Icc_subset_Icc zero_le hbT)) |>.aestronglyMeasurable
                        measurableSet_Ioc).const_mul 2).mul hI_k.aestronglyMeasurable
                  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (le_supOnIic (hs.2.trans hbT) hXc) (by norm_num))
                      (abs_nonneg _)
                rw [hD_ab, ← integral_const_mul, ← integral_sub (hI_k.const_mul _) hI_X]
                refine (abs_integral_le_integral_abs).trans ?_
                rw [← integral_const_mul]
                refine integral_mono_ae ((hI_k.const_mul _).sub hI_X).norm
                  (hI_k.norm.const_mul _) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                have hfac : 2 * X (pt N k) ω * Δβ (s, ω) - 2 * X s ω * Δβ (s, ω) =
                    2 * (X (pt N k) ω - X s ω) * Δβ (s, ω) := by ring
                rw [hfac, abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                have hdist : |(s : ℝ) - (pt N k : ℝ)| ≤ (δ N : ℝ) := by
                  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
                  linarith [NNReal.coe_le_coe.mpr hs.2, hpt_gap N k]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (abs_sub_le_pathMod (hδ_pos N) haT (hs.2.trans hbT)
                      (by rwa [abs_sub_comm]) hXc) (by norm_num))
                  (abs_nonneg _)
            _ = 2 * pathMod X T (δ N) ω *
                ∫ s in Set.Ioc t T, |Δβ (s, ω)| ∂brownianTimeMeasure := by
                rw [← Finset.mul_sum]; congr 1
                have hβ_abs : IntegrableOn (fun s ↦ |Δβ (s, ω)|)
                    (Set.Ioc 0 T) brownianTimeMeasure :=
                  hβi.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
                have hpart : ∀ m ≤ N + 1, ∑ k ∈ Finset.range m,
                    ∫ s in Set.Ioc (pt N k) (pt N (k + 1)), |Δβ (s, ω)| ∂brownianTimeMeasure =
                    ∫ s in Set.Ioc t (pt N m), |Δβ (s, ω)| ∂brownianTimeMeasure := fun m hm ↦ by
                  induction m with
                  | zero => simp [hpt_0 N]
                  | succ m ih =>
                    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
                      ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                        (hβ_abs.mono_set (Set.Ioc_subset_Ioc zero_le
                          (hpt_leT N m (Nat.le_of_succ_le hm))))
                        (hβ_abs.mono_set (Set.Ioc_subset_Ioc zero_le (hpt_leT N (m + 1) hm))),
                      Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right zero_le) (hpt_mono N m)]
                simpa [hpt_end N] using hpart (N + 1) le_rfl
            _ ≤ 2 * pathMod X T (δ N) ω *
                ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_set hβi.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
                    (Eventually.of_forall (Set.Ioc_subset_Ioc zero_le le_rfl)))
                  (mul_nonneg (by norm_num) (pathMod_nonneg hXc))
        have hsq_lim : Tendsto (fun N : ℕ ↦ 2 * pathMod X T (δ N) ω *
            ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) atTop (𝓝 0) := by
          simpa using (hpm_lim.const_mul 2).mul_const _
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ abs_nonneg _) hdiff_bd hsq_lim
    have hlim2 : Tendsto (fun N : ℕ ↦
        2 * ∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
          (K₁ T ω + K₂ T ω) ∂wienerMeasure) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦
          ∫ ω, (pathMod Y₁ T (δ N) ω + pathMod Y₂ T (δ N) ω) *
            (K₁ T ω + K₂ T ω) ∂wienerMeasure) atTop (𝓝 (∫ _ : C(ℝ≥0, ℝ), (0 : ℝ) ∂wienerMeasure)) :=
        tendsto_integral_of_dominated_convergence
          (fun ω ↦ (2 * supOnIic T Y₁ ω + 2 * supOnIic T Y₂ ω) * (|K₁ T ω| + |K₂ T ω|))
          (fun N ↦ ((((pathMod_stronglyMeasurable hY₁_sp).add
            (pathMod_stronglyMeasurable hY₂_sp)).mono (wienerFiltration.le T)
              ).aestronglyMeasurable).mul
            ((hsol₁.push_memLp.add hsol₂.push_memLp).aestronglyMeasurable))
          (((hY₁_sup.const_mul 2).add (hY₂_sup.const_mul 2)).integrable_mul
            (hsol₁.push_memLp.norm.add hsol₂.push_memLp.norm))
          (fun N ↦ by
            filter_upwards [hY₁_c, hY₂_c] with ω h1c h2c
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg (pathMod_nonneg h1c)
              (pathMod_nonneg h2c))]
            exact mul_le_mul (add_le_add (pathMod_le_two_sup h1c) (pathMod_le_two_sup h2c))
              (abs_add_le _ _) (abs_nonneg _)
              (add_nonneg (mul_nonneg (by norm_num) (supOnIic_nonneg h1c))
                (mul_nonneg (by norm_num) (supOnIic_nonneg h2c))))
          (by
            filter_upwards [hY₁_c, hY₂_c] with ω h1c h2c
            simpa using ((hpm_tendsto Y₁ h1c).add
              (hpm_tendsto Y₂ h2c)).mul_const (K₁ T ω + K₂ T ω))
      simpa using h0.const_mul 2
    have hlim3 : Tendsto (fun N : ℕ ↦
        (1 / ε) * ∫ ω, (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
          ((∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) + K₁ T ω + K₂ T ω)
          ∂wienerMeasure) atTop (𝓝 0) := by
      have hK1_sup : MemLp (supOnIic T K₁) 2 wienerMeasure := hK₁_sup_m
      have hK2_sup : MemLp (supOnIic T K₂) 2 wienerMeasure := hK₂_sup_m
      have hpmK_eq (δ₀ : ℝ≥0) (P Q : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
          (heq : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T, P s ω = Q s ω) :
          pathMod P T δ₀ =ᵐ[wienerMeasure] pathMod Q T δ₀ :=
        heq.mono fun ω hω ↦ iSup_congr fun p ↦ by
          rw [hω _ (Real.toNNReal_le_iff_le_coe.mpr p.1.1.2.2),
            hω _ (Real.toNNReal_le_iff_le_coe.mpr p.1.2.2.2)]
      have h0 : Tendsto (fun N : ℕ ↦
          ∫ ω, (pathMod ΔD T (δ N) ω + pathMod K₁ T (δ N) ω + pathMod K₂ T (δ N) ω) *
            ((∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) + K₁ T ω + K₂ T ω)
            ∂wienerMeasure)
          atTop (𝓝 (∫ _ : C(ℝ≥0, ℝ), (0 : ℝ) ∂wienerMeasure)) :=
        tendsto_integral_of_dominated_convergence
          (fun ω ↦ (2 * supOnIic T ΔD ω + 2 * supOnIic T K₁ ω + 2 * supOnIic T K₂ ω) *
            ((∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) + |K₁ T ω| + |K₂ T ω|))
          (fun N ↦ ((((pathMod_stronglyMeasurable
              (driftContinuousMod_isStronglyPredictable T ContinuousMap.measurable_eval Δβ)
              ).mono (wienerFiltration.le T)).aestronglyMeasurable.add
            (((pathMod_stronglyMeasurable hK₁'_sp).mono (wienerFiltration.le T)
              ).aestronglyMeasurable.congr (hpmK_eq (δ N) K₁' K₁ hK₁'_eq))).add
            (((pathMod_stronglyMeasurable hK₂'_sp).mono (wienerFiltration.le T)
              ).aestronglyMeasurable.congr (hpmK_eq (δ N) K₂' K₂ hK₂'_eq))).mul
            (((hΔβ_abs_mem.add hsol₁.push_memLp).add hsol₂.push_memLp).aestronglyMeasurable))
          ((((hD_sup.const_mul 2).add (hK1_sup.const_mul 2)).add (hK2_sup.const_mul 2)
            ).integrable_mul ((hΔβ_abs_mem.add hsol₁.push_memLp.norm).add hsol₂.push_memLp.norm))
          (fun N ↦ by
            filter_upwards [hD_c, hsol₁.push_cont, hsol₂.push_cont] with ω hdc h1c h2c
            have hnn_b : 0 ≤ ∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure :=
              integral_nonneg fun _ ↦ abs_nonneg _
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg
              (add_nonneg (pathMod_nonneg (X := ΔD) hdc)
                (pathMod_nonneg (X := K₁) h1c)) (pathMod_nonneg (X := K₂) h2c))]
            refine mul_le_mul (add_le_add (add_le_add (pathMod_le_two_sup hdc)
              (pathMod_le_two_sup h1c)) (pathMod_le_two_sup h2c)) ?_ (abs_nonneg _)
              (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (supOnIic_nonneg hdc))
                (mul_nonneg (by norm_num) (supOnIic_nonneg h1c)))
                (mul_nonneg (by norm_num) (supOnIic_nonneg h2c)))
            have t1 := abs_add_le
              ((∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) + K₁ T ω) (K₂ T ω)
            have t2 := abs_add_le (∫ s in Set.Ioc 0 T, |Δβ (s, ω)| ∂brownianTimeMeasure) (K₁ T ω)
            rw [abs_of_nonneg hnn_b] at t2; linarith)
          (by
            filter_upwards [hD_c, hsol₁.push_cont, hsol₂.push_cont] with ω hdc h1c h2c
            simpa using (((hpm_tendsto ΔD hdc).add
              (hpm_tendsto K₁ h1c)).add
              (hpm_tendsto K₂ h2c)).mul_const _)
      simpa using h0.const_mul (1 / ε)
    have hrhs_lim := (hlim1.add hlim2).add hlim3
    rw [add_zero, add_zero] at hrhs_lim
    exact ge_of_tendsto hrhs_lim (Eventually.of_forall hstep)
  -- Let `ε → 0⁺`!
  have hlim_ε : Tendsto (fun k : ℕ ↦
      (∫ ω, (X t ω) ^ 2 ∂wienerMeasure) +
        (1 - 1 / ((k : ℝ) + 1)) * (∫ s in Set.Ioc t T,
          (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure))
      atTop (𝓝 ((∫ ω, (X t ω) ^ 2 ∂wienerMeasure) +
        ∫ s in Set.Ioc t T, (∫ ω, (ΔZ (s, ω)) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using tendsto_const_nhds.add (h1.mul_const _)
  exact le_of_tendsto hlim_ε (Eventually.of_forall fun k ↦
    hε_ineq (1 / ((k : ℝ) + 1)) (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))

/-- **El Karoui, Kapoudjian, Pardoux, Peng, and Quenez (1997), Theorem 5.2 / Proposition 3.6:**
**Unconditional uniqueness of reflected Wiener BSDE solutions** `(Y, Z, β, Y₀, K)` for **ANY**
uniformly Lipschitz driver `f(t, ω, y, z)` (arbitrary `Ly, Lz : ℝ≥0`, arbitrary continuous
nondecreasing `K₁, K₂ ∈ L²`, **zero** absolute-continuity assumption on `K₁, K₂`!).
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "El Karoui et al. (1997) Theorem 5.2 uniqueness of reflected Wiener BSDEs (general Lipschitz f)"
  (relation := adapted)]
theorem reflected_wiener_bsde_unique_lipschitz {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y₁ Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z₁ β₁ Z₂ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀₁ Y₀₂ : C(ℝ≥0, ℝ) → ℝ} {K₁ K₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T))
    (hY₁_sp : IsStronglyPredictable wienerFiltration Y₁)
    (hY₂_sp : IsStronglyPredictable wienerFiltration Y₂)
    (hsol₁ : IsReflectedWienerBSDESolution T f ξ S Y₁ Z₁ β₁ Y₀₁ K₁)
    (hsol₂ : IsReflectedWienerBSDESolution T f ξ S Y₂ Z₂ β₂ Y₀₂ K₂) :
    (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) ∧
    Z₁ = Z₂ ∧
    β₁ = β₂ ∧
    Y₀₁ =ᵐ[wienerMeasure] Y₀₂ ∧
    (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, K₁ t ω = K₂ t ω) := by
  let α : ℝ := 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  let φ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (Y₁ t ω - Y₂ t ω) ^ 2 ∂wienerMeasure
  have ⟨hY₁_sup, hY₁_c⟩ := reflected_sol_sup_memLp hsol₁ hY₁_sp
  have ⟨hY₂_sup, hY₂_c⟩ := reflected_sol_sup_memLp hsol₂ hY₂_sp
  have hX_sp : IsStronglyPredictable wienerFiltration (fun t ω ↦ Y₁ t ω - Y₂ t ω) :=
    hY₁_sp.sub hY₂_sp
  have hX_c : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun s ↦ Y₁ s ω - Y₂ s ω) (Set.Icc 0 T) := by
    filter_upwards [hY₁_c, hY₂_c] with ω h1 h2; exact h1.sub h2
  have hX_sup : MemLp (supOnIic T (fun t ω ↦ Y₁ t ω - Y₂ t ω)) 2 wienerMeasure :=
    (hY₁_sup.add hY₂_sup).mono' (supOnIic_aestronglyMeasurable hX_sp hX_c) (by
      filter_upwards [hX_c, hY₁_c, hY₂_c] with ω hXc h1c h2c
      rw [Real.norm_eq_abs, abs_of_nonneg (supOnIic_nonneg hXc)]
      exact ciSup_le fun s ↦ (abs_sub _ _).trans
        (add_le_add (le_supOnIic s.property h1c) (le_supOnIic s.property h2c)))
  have hφ_int : IntegrableOn φ (Set.Ioc 0 T) brownianTimeMeasure := by
    have hprod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (Y₁ z.1 z.2 - Y₂ z.1 z.2) ^ 2)
        ((timeMeasureT T).prod wienerMeasure) :=
      (((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ))
          (timeMeasureT T)).mul_prod
        hX_sup.integrable_sq).congr (ae_of_all _ fun _ ↦ one_mul _)).mono'
        ((hX_sp.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable.pow 2) (by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioc),
            Measure.quasiMeasurePreserving_snd.ae hX_c] with z hz hc
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h := pow_le_pow_left₀ (abs_nonneg _)
            (le_supOnIic (X := fun t ω ↦ Y₁ t ω - Y₂ t ω) hz.2 hc) 2
          rwa [sq_abs] at h)
    exact hprod.integral_prod_left
  have hφ_ineq : ∀ t ≤ T,
      φ t + (1 / 2 : ℝ) * (∫ s in Set.Ioc t T,
          (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
        α * ∫ s in Set.Ioc t T, φ s ∂brownianTimeMeasure := fun t htT ↦ by
    have he := reflected_bsde_diff_energy_le hS_cont hY₁_sp hY₂_sp hsol₁ hsol₂ htT
    have : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc t T)) := ⟨by
      simp [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
        MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
    have hμ_le : (brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure ≤
        (timeMeasureT T).prod wienerMeasure :=
      Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le le_rfl) le_rfl) le_rfl
    have hX_p : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y₁ z.1 z.2 - Y₂ z.1 z.2) 2
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
      (memLp_two_iff_integrable_sq
        (hX_sp.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable).mpr
        ((((integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ))
            (brownianTimeMeasure.restrict (Set.Ioc t T))).mul_prod
          hX_sup.integrable_sq).congr (ae_of_all _ fun _ ↦ one_mul _)).mono'
          ((hX_sp.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable.pow 2) (by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae
              (ae_restrict_mem measurableSet_Ioc),
              Measure.quasiMeasurePreserving_snd.ae hX_c] with z hz hc
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h := pow_le_pow_left₀ (abs_nonneg _)
              (le_supOnIic (X := fun t ω ↦ Y₁ t ω - Y₂ t ω) hz.2 hc) 2
            rwa [sq_abs] at h))
    have hβ_p := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp (β₁ - β₂))).mono_measure hμ_le
    have hZ_p := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp (Z₁ - Z₂))).mono_measure hμ_le
    have hL_p : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        2 * (Y₁ z.1 z.2 - Y₂ z.1 z.2) * (β₁ - β₂) z)
        ((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
      ((hX_p.integrable_mul hβ_p).const_mul 2).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
    have hpt : ∀ᵐ z ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure),
        2 * (Y₁ z.1 z.2 - Y₂ z.1 z.2) * (β₁ - β₂) z ≤
          α * (Y₁ z.1 z.2 - Y₂ z.1 z.2) ^ 2 + (1 / 2 : ℝ) * (Z₁ - Z₂) z ^ 2 := by
      have hm := Measure.absolutelyContinuous_of_le hμ_le
      filter_upwards [hm.ae_le (ae_of_ae_trim wienerFiltration.predictable_le_prod
          hsol₁.driver_ae),
        hm.ae_le (ae_of_ae_trim wienerFiltration.predictable_le_prod hsol₂.driver_ae),
        hm.ae_le (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub β₁ β₂)),
        hm.ae_le (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub Z₁ Z₂))]
        with z hb1 hb2 hsb hsz
      rw [hsb, Pi.sub_apply, hb1, hb2, hsz, Pi.sub_apply]
      have hlip := hf_lip z.1 z.2 (Y₁ z.1 z.2) (Y₂ z.1 z.2) (Z₁ z) (Z₂ z)
      have hp : (Y₁ z.1 z.2 - Y₂ z.1 z.2) *
            (f z.1 z.2 (Y₁ z.1 z.2) (Z₁ z) - f z.1 z.2 (Y₂ z.1 z.2) (Z₂ z)) ≤
          |Y₁ z.1 z.2 - Y₂ z.1 z.2| *
            ((Ly : ℝ) * |Y₁ z.1 z.2 - Y₂ z.1 z.2| + (Lz : ℝ) * |Z₁ z - Z₂ z|) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _))
      have hy := sq_nonneg (2 * (Lz : ℝ) * |Y₁ z.1 z.2 - Y₂ z.1 z.2| - |Z₁ z - Z₂ z|)
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hy
      have hsqy : |Y₁ z.1 z.2 - Y₂ z.1 z.2| * |Y₁ z.1 z.2 - Y₂ z.1 z.2| =
          (Y₁ z.1 z.2 - Y₂ z.1 z.2) ^ 2 := by rw [← sq, sq_abs]
      rw [show |Y₁ z.1 z.2 - Y₂ z.1 z.2| *
          ((Ly : ℝ) * |Y₁ z.1 z.2 - Y₂ z.1 z.2| + (Lz : ℝ) * |Z₁ z - Z₂ z|) =
        (Ly : ℝ) * (Y₁ z.1 z.2 - Y₂ z.1 z.2) ^ 2 +
          (Lz : ℝ) * |Y₁ z.1 z.2 - Y₂ z.1 z.2| * |Z₁ z - Z₂ z| by rw [← hsqy]; ring] at hp
      dsimp only [α]; linarith
    have hm := integral_mono_ae hL_p
      ((hX_p.integrable_sq.const_mul α).add (hZ_p.integrable_sq.const_mul (1 / 2 : ℝ))) hpt
    have hi_add : ∫ z, (α * (Y₁ z.1 z.2 - Y₂ z.1 z.2) ^ 2 + (1 / 2 : ℝ) * (Z₁ - Z₂) z ^ 2)
          ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) =
        (∫ z, α * (Y₁ z.1 z.2 - Y₂ z.1 z.2) ^ 2
          ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure)) +
        ∫ z, (1 / 2 : ℝ) * (Z₁ - Z₂) z ^ 2
          ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
      integral_add (hX_p.integrable_sq.const_mul α) (hZ_p.integrable_sq.const_mul (1 / 2 : ℝ))
    have hl_eq' : ∫ s in Set.Ioc t T,
        (∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure)
          ∂brownianTimeMeasure =
        ∫ z, 2 * (Y₁ z.1 z.2 - Y₂ z.1 z.2) * (β₁ - β₂) z
          ∂((brownianTimeMeasure.restrict (Set.Ioc t T)).prod wienerMeasure) :=
      (integral_prod _ hL_p).symm
    dsimp only [Pi.add_apply] at hm
    rw [← hl_eq', hi_add,
      integral_const_mul, integral_const_mul,
      integral_prod _ hX_p.integrable_sq, integral_prod _ hZ_p.integrable_sq] at hm
    linarith [he, hm]
  -- Backward Grönwall via `exp (α t)`: `φ t = 0` for all `t ≤ T`!
  have hφ_zero : ∀ t ≤ T, φ t = 0 := by
    have hφ_le_α : ∀ t ≤ T, φ t ≤ α * ∫ s in Set.Ioc t T, φ s ∂brownianTimeMeasure :=
      fun t htT ↦ by
        have hnn : 0 ≤ ∫ s in Set.Ioc t T,
            (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure :=
          integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        linarith [hφ_ineq t htT]
    have hbd_step : ∀ (k : ℕ) (t : ℝ≥0), t ≤ T →
        φ t ≤ (∫ ω, (supOnIic T (fun s ω ↦ Y₁ s ω - Y₂ s ω) ω) ^ 2 ∂wienerMeasure) *
          (α * ((T : ℝ) - (t : ℝ))) ^ k / (k.factorial : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro t htT
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        refine integral_mono_ae
          (hX_sup.integrable_sq.mono' ((hX_sp.stronglyAdapted t).mono
            (wienerFiltration.le t) |>.aestronglyMeasurable.pow 2)
            (hX_c.mono fun ω hc ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have := pow_le_pow_left₀ (abs_nonneg _)
                (le_supOnIic (X := fun s ω ↦ Y₁ s ω - Y₂ s ω) htT hc) 2
              rwa [sq_abs] at this))
          hX_sup.integrable_sq
          (hX_c.mono fun ω hc ↦ by
            have := pow_le_pow_left₀ (abs_nonneg _)
              (le_supOnIic (X := fun s ω ↦ Y₁ s ω - Y₂ s ω) htT hc) 2
            rwa [sq_abs] at this)
      | succ k ih =>
        intro t htT
        set M := ∫ ω, (supOnIic T (fun s ω ↦ Y₁ s ω - Y₂ s ω) ω) ^ 2 ∂wienerMeasure
        have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
        have hpow_int : IntegrableOn (fun s : ℝ≥0 ↦ ((T : ℝ) - (s : ℝ)) ^ k)
            (Set.Ioc t T) brownianTimeMeasure :=
          (by fun_prop : Continuous fun s : ℝ≥0 ↦ ((T : ℝ) - (s : ℝ)) ^ k).continuousOn
            |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
        have hmono := integral_mono_ae (hφ_int.mono_set (Set.Ioc_subset_Ioc_left zero_le))
          ((hpow_int.const_mul (M * α ^ k / (k.factorial : ℝ))))
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            have := ih s hs.2
            rw [mul_pow] at this
            calc φ s ≤ M * (α ^ k * ((T : ℝ) - (s : ℝ)) ^ k) / (k.factorial : ℝ) := this
              _ = (M * α ^ k / (k.factorial : ℝ)) * ((T : ℝ) - (s : ℝ)) ^ k := by ring)
        have hpow_eq : ∫ s in Set.Ioc t T, ((T : ℝ) - (s : ℝ)) ^ k ∂brownianTimeMeasure =
            ((T : ℝ) - (t : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
          have h1 : ∫ s in Set.Ioc t T, ((T : ℝ) - (s : ℝ)) ^ k ∂brownianTimeMeasure =
              ∫ x in (t : ℝ)..(T : ℝ), ((T : ℝ) - x) ^ k := by
            rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
              timeMeasure_integral_Ioc t T (fun x : ℝ ↦ ((T : ℝ) - x) ^ k),
              ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr htT)]
          rw [h1]
          have hderiv : ∀ x ∈ Set.uIcc (t : ℝ) (T : ℝ),
              HasDerivAt (fun x : ℝ ↦ -(((T : ℝ) - x) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
                (((T : ℝ) - x) ^ k) x := fun x _ ↦ by
            have h := ((hasDerivAt_const x (T : ℝ)).sub (hasDerivAt_id x)).pow (k + 1)
            have h' := (h.div_const ((k + 1 : ℕ) : ℝ)).neg
            refine h'.congr_deriv ?_
            have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
            push_cast; dsimp only [Pi.sub_apply, id_eq]; field_simp [hne]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous fun x : ℝ ↦ ((T : ℝ) - x) ^ k).intervalIntegrable _ _)]
          simp
        rw [integral_const_mul, hpow_eq] at hmono
        have hαm := mul_le_mul_of_nonneg_left hmono hα_nn
        refine (hφ_le_α t htT).trans (hαm.trans_eq ?_)
        rw [Nat.factorial_succ, mul_pow]; push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]; ring
    intro t htT
    have hnn : 0 ≤ φ t := integral_nonneg fun _ ↦ sq_nonneg _
    have hlim : Tendsto (fun k : ℕ ↦
        (∫ ω, (supOnIic T (fun s ω ↦ Y₁ s ω - Y₂ s ω) ω) ^ 2 ∂wienerMeasure) *
          (α * ((T : ℝ) - (t : ℝ))) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
      have h := (Real.summable_pow_div_factorial (α * ((T : ℝ) - (t : ℝ)))).tendsto_atTop_zero
      simpa [mul_div_assoc] using h.const_mul _
    exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hbd_step k t htT)) hnn
  have hY_eq : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω := by
    have hq : ∀ q : ℚ, (0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)) →
        ∀ᵐ ω ∂wienerMeasure, Y₁ (Real.toNNReal q) ω = Y₂ (Real.toNNReal q) ω := fun q hq ↦ by
      have htT : Real.toNNReal q ≤ T := Real.toNNReal_le_iff_le_coe.mpr hq.2
      have h0 : ∫ ω, (Y₁ (Real.toNNReal q) ω - Y₂ (Real.toNNReal q) ω) ^ 2 ∂wienerMeasure = 0 :=
        hφ_zero _ htT
      have hint : Integrable (fun ω ↦ (Y₁ (Real.toNNReal q) ω - Y₂ (Real.toNNReal q) ω) ^ 2)
          wienerMeasure :=
        hX_sup.integrable_sq.mono' ((hX_sp.stronglyAdapted _).mono
          (wienerFiltration.le _) |>.aestronglyMeasurable.pow 2)
          (hX_c.mono fun ω hc ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have := pow_le_pow_left₀ (abs_nonneg _)
              (le_supOnIic (X := fun s ω ↦ Y₁ s ω - Y₂ s ω) htT hc) 2
            rwa [sq_abs] at this)
      exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0).mono
        fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hq_all : ∀ᵐ ω ∂wienerMeasure, ∀ q : ℚ, (0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)) →
        Y₁ (Real.toNNReal q) ω = Y₂ (Real.toNNReal q) ω :=
      ae_all_iff.mpr fun q ↦ by
        by_cases h : 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)
        · exact (hq q h).mono fun _ hω _ ↦ hω
        · exact ae_of_all _ fun _ h' ↦ absurd h' h
    filter_upwards [hX_c, hq_all] with ω hXc hωq t htT
    obtain ⟨qn, hqn_lim⟩ := exists_ratIcc_tendsto htT
    have hmem (n : ℕ) : Real.toNNReal (qn n).1 ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (qn n).2.2⟩
    have hlim : Tendsto (fun n ↦ Y₁ (Real.toNNReal (qn n).1) ω - Y₂ (Real.toNNReal (qn n).1) ω)
        atTop (𝓝 (Y₁ t ω - Y₂ t ω)) :=
      ((hXc t ⟨zero_le, htT⟩).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn_lim
          (Eventually.of_forall hmem))
    have h0 : (fun n ↦ Y₁ (Real.toNNReal (qn n).1) ω - Y₂ (Real.toNNReal (qn n).1) ω) =
        fun _ ↦ (0 : ℝ) := funext fun n ↦
      sub_eq_zero.mpr (hωq (qn n).1 ⟨by exact_mod_cast (qn n).2.1, (qn n).2.2⟩)
    rw [h0] at hlim
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)
  have hZ_eq : Z₁ = Z₂ := by
    have h0 : ‖Z₁ - Z₂‖ ^ 2 = 0 := by
      have hi := hφ_ineq 0 zero_le
      have hφ0 : ∫ s in Set.Ioc 0 T, φ s ∂brownianTimeMeasure = 0 :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hφ_zero s hs.2)
          |>.trans (integral_zero ℝ≥0 ℝ)
      rw [hφ_zero 0 zero_le, hφ0, zero_add, mul_zero] at hi
      have hZ_eq' : ∫ s in Set.Ioc 0 T,
          (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure = ‖Z₁ - Z₂‖ ^ 2 := by
        rw [predictableL2_norm_sq_eq]
        exact (integral_prod _ (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
          (Lp.memLp (Z₁ - Z₂))).integrable_sq).symm
      rw [hZ_eq'] at hi
      exact le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hβ_eq : β₁ = β₂ := by
    have h0 : ‖β₁ - β₂‖ ^ 2 = 0 := by
      rw [predictableL2_norm_sq_eq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub β₁ β₂),
        ae_of_ae_trim wienerFiltration.predictable_le_prod hsol₁.driver_ae,
        ae_of_ae_trim wienerFiltration.predictable_le_prod hsol₂.driver_ae,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hY_eq] with z hsub h1 h2 hz hy
      change (β₁ - β₂) z ^ 2 = 0
      rw [hsub, Pi.sub_apply, h1, h2, hy z.1 hz.2, hZ_eq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hD0 (φ : PredictableL2 wienerMeasure wienerFiltration T) :
      wienerDriftProcess T φ 0 =ᵐ[wienerMeasure] 0 := by
    filter_upwards [MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval φ] with ω hω
    simpa [wienerDriftProcess] using hω 0 zero_le
  have hI0 (φ : PredictableL2 wienerMeasure wienerFiltration T) :
      wienerItoIntegralProcess T φ 0 =ᵐ[wienerMeasure] 0 := by
    have h0 : wienerItoIntegralAt T 0 φ = 0 := by
      rw [wienerItoIntegralAt_eq_band zero_le φ]
      have hb0 : wienerBandIntegrand T 0 0 φ = 0 := by
        apply Lp.ext
        filter_upwards [wienerBandIntegrand_ae T 0 0 le_rfl φ,
          Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := wienerMeasure) T wienerFiltration)] with z h1 h2
        rw [h1, h2]; simp [Set.indicator]
      rw [hb0, map_zero]
    exact (wienerItoIntegralProcess_modification T φ zero_le).trans
      (by rw [h0]; exact Lp.coeFn_zero ℝ 2 wienerMeasure)
  have hY0_eq : Y₀₁ =ᵐ[wienerMeasure] Y₀₂ := by
    filter_upwards [hY_eq, hsol₁.process_eq, hsol₂.process_eq, hsol₁.push_zero, hsol₂.push_zero,
      hD0 β₁, hD0 β₂, hI0 Z₁, hI0 Z₂]
      with ω hy hp1 hp2 hk1 hk2 hd1 hd2 hi1 hi2
    have h1 := hp1 0 zero_le; have h2 := hp2 0 zero_le
    dsimp only [Pi.zero_apply] at hd1 hd2 hi1 hi2
    rw [hk1, hd1, hi1] at h1; rw [hk2, hd2, hi2] at h2
    linarith [hy 0 zero_le]
  have hK_eq : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, K₁ t ω = K₂ t ω := by
    have hD_eq : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerDriftProcess T β₁ t ω = wienerDriftProcess T β₂ t ω :=
      ae_of_all _ fun ω t _ ↦ by rw [hβ_eq]
    have hI_eq : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerItoIntegralProcess T Z₁ t ω = wienerItoIntegralProcess T Z₂ t ω :=
      ae_of_all _ fun ω t _ ↦ by rw [hZ_eq]
    filter_upwards [hY_eq, hY0_eq, hsol₁.process_eq, hsol₂.process_eq, hD_eq, hI_eq]
      with ω hy h0 hp1 hp2 hd hi t ht
    linarith [hy t ht, h0, hp1 t ht, hp2 t ht, hd t ht, hi t ht]
  exact ⟨hY_eq, hZ_eq, hβ_eq, hY0_eq, hK_eq⟩

end OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComplete
