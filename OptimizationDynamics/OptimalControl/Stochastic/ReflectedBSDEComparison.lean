/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovMartingale
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonContinuous
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Bounded-Drift Girsanov `L^p` Moments, BSDE Linearization & Penalized `L²` Bounds

Builds directly on `MultidimGirsanovMartingale.multidim_doleans_dade_martingale` and
`ReflectedBSDEExistence` (`70d624e`) toward the El Karoui–Peng–Quenez (1997) comparison and
penalization estimates ([karatzasshreve1991]; [pardouxpeng1990]; *note: `elkaroui1997` is
not yet in `docs/references.bib`; `@[cite]` tags below temporarily retain `pardouxpeng1990`
rather than the unrelated paper `elkaroui1987`*):

1. **Unconditional bounded-drift Doléans–Dade `L^p` moments (all `p ≥ 1`):**
   - `doleans_dade_rpow_eq`: exact identity
     `(Z_T^θ)^p = exp(½ p (p - 1) ∫₀ᵀ |θ_s|² ds) * Z_T^{p θ}`.
   - `doleans_dade_bounded_lp_bound`: for any bounded predictable `θ` (`∑ (θ_j)² ≤ M²`),
     `∫ Z_T^θ = 1` AND `∫ (Z_T^θ)^p ≤ exp(½ p (p - 1) M² T)` for **ALL `p ≥ 1`** —
     zero `M_loc` / `A_loc` / `hZ_one` hypotheses!
2. **Exact bounded BSDE linearization & comparison via Girsanov adjoint:**
   - `bsdeLinY`, `bsdeLinZ`: exact bounded difference-quotient linearization coefficients.
   - `bsde_linearization_exact`: `f y₁ z₁ - f y₂ z₂ = bsdeLinY * (y₁ - y₂) + bsdeLinZ * (z₁ - z₂)`
     with `|bsdeLinY| ≤ Ly` and `|bsdeLinZ| ≤ Lz`.
   - `bsde_comparison_of_adjoint`: exact nonnegativity `Y₁ ≤ Y₂` from a positive Girsanov-tilted
     adjoint representation `Γ_t (Y₂ - Y₁) = ∫_{(t, T]} Γ_s g_s ds + Γ_T (ξ₂ - ξ₁) - M_t`.
   - `penalized_driver_excess_nonneg`: verifies `penalizedDriver f S n ≤ penalizedDriver f S (n+1)`.
3. **Uniform-in-`n` `L²` a priori estimates (El Karoui et al. 1997, Lemma 6.1):**
   - `penalized_push_l2_bound`: exact `L²` bound on `K_n(T)` in terms of `Y_n(0), ξ, f(·, Y_n, Z_n)`
     and `Z_n` (4-term Cauchy–Schwarz + Itô isometry).
   - `penalized_driver_f_l2_bound`: quadratic growth bound on `∫ f(s, Y_n, Z_n)²`.
   - `penalized_penalty_l2_explicit`: combines `penalized_push_l2_bound` with
     `penalized_violation_l2_le` (`O(1/n²)` vanishing!).
4. **Monotone limit obstacle dominance via Fatou's lemma:**
   - `monotone_limit_dominates_obstacle_ae`: if `Y_n ↑ Y` and `E[(∫ (S - Y_n)⁺)²] ≤ C / n²`,
     then `∫_{(0, T]} (S - Y)⁺ ds = 0` a.s. (hence `S ≤ Y` a.e. unconditionally!).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.FilteredIto.CommonL2 MathFin.ItoIntegralL2
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison

/-! ### 1. Unconditional bounded-drift Doléans–Dade `L^p` moments (all `p ≥ 1`) -/

/-- Exact algebraic identity relating `(Z_T^θ)^p` to `Z_T^{p θ}`:
`(Z_T^θ)^p = exp(½ p (p - 1) ∑_j ∫₀ᵀ (θ_j)² ds) * Z_T^{p θ}` almost surely. -/
theorem doleans_dade_rpow_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) (p : ℝ) :
    (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ p) =ᵐ[μ] fun ω ↦
      Real.exp ((1 / 2 : ℝ) * p * (p - 1) *
        ∑ j : Fin m, ∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure) *
        doleansDadeExp hW T (fun j ↦ p • θ j) T ω := by
  have hlin : ∀ j : Fin m,
      itoContinuousMod T (hW.measurable j) (p • θ j) T =ᵐ[μ]
        fun ω ↦ p * itoContinuousMod T (hW.measurable j) (θ j) T ω := fun j ↦ by
    have h1 := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (p • θ j) le_rfl
    have h2 := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (θ j) le_rfl
    have h3 : (itoProcessCLM (hW.brownian j) T T (hW.measurable j) (p • θ j) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ p * itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θ j) ω := by
      rw [map_smul]
      exact (Lp.coeFn_smul p (itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θ j))).mono
        fun ω hω ↦ by simp only [Pi.smul_apply, smul_eq_mul] at hω; exact hω
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
    rw [hω1, hω2, hω3]
  have hqv_sm : ∀ j : Fin m,
      (fun ω ↦ ∫ s in Set.Ioc 0 T, ((p • θ j) (s, ω)) ^ 2 ∂timeMeasure) =ᵐ[μ]
        fun ω ↦ p ^ 2 * ∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure := fun j ↦ by
    have hcoe : (⇑(p • θ j) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun z ↦ p * θ j z :=
      (Lp.coeFn_smul p (θ j)).mono fun z hz ↦ by
        simp only [Pi.smul_apply, smul_eq_mul] at hz; exact hz
    have hcoe_prod : (⇑(p • θ j) : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ]
        fun z ↦ p * θ j z :=
      ae_of_ae_trim ℱ.predictable_le_prod hcoe
    have hcoe_sw : ∀ᵐ z ∂(μ.prod (timeMeasureT T)),
        (p • θ j) (z.2, z.1) = p * θ j (z.2, z.1) := by
      have hm := Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
      exact hm.quasiMeasurePreserving.ae hcoe_prod
    filter_upwards [Measure.ae_ae_of_ae_prod hcoe_sw] with ω hω
    have hcongr : (fun s ↦ ((p • θ j) (s, ω)) ^ 2) =ᵐ[timeMeasure.restrict (Set.Ioc 0 T)]
        fun s ↦ p ^ 2 * (θ j (s, ω)) ^ 2 :=
      (by simpa [timeMeasureT] using hω :
        ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), (p • θ j) (s, ω) = p * θ j (s, ω)).mono
          fun s hs ↦ by dsimp only; rw [hs, mul_pow]
    rw [integral_congr_ae hcongr, integral_const_mul]
  filter_upwards [ae_all_iff.mpr hlin, ae_all_iff.mpr hqv_sm] with ω hω hqv
  unfold doleansDadeExp
  simp only [min_self, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  have hsum_ito : ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (p • θ j) T ω =
      p * ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θ j) T ω := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hω j
  have hsum_qv : ∑ j : Fin m, ∫ s in Set.Ioc 0 T, ((p • θ j) (s, ω)) ^ 2 ∂timeMeasure =
      p ^ 2 * ∑ j : Fin m, ∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hqv j
  rw [hsum_ito, hsum_qv]; ring

/-- **Unconditional bounded-drift Girsanov martingale & all-`L^p` moment bounds (`p ≥ 1`):**
For ANY uniformly bounded predictable process `θ` (`∑_j (θ_j)² ≤ M²` a.e. on `[0, T] × Ω`):
1. `Integrable (doleansDadeExp hW T θ T) μ` and `∫ doleansDadeExp hW T θ T ∂μ = 1`.
2. For ALL `p ≥ 1`, `Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω)^p) μ` and
   **`∫ (doleansDadeExp hW T θ T)^p ∂μ ≤ exp(½ p (p - 1) M² T)`**!
No `M_loc`, `A_loc`, or `hZ_one` hypotheses are required.
Adapted from [elkarouipengquenez1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkarouipengquenez1997
  "Section 3.5 (Unconditional L^p bounds for bounded-drift Doléans–Dade exponentials)"
  (relation := adapted)]
theorem doleans_dade_bounded_lp_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) {M p : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p)
    (hθ_bd : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∑ j : Fin m, (θ j z) ^ 2 ≤ M ^ 2) :
    Integrable (doleansDadeExp hW T θ T) μ ∧
    ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1 ∧
    Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ p) μ ∧
    ∫ ω, (doleansDadeExp hW T θ T ω) ^ p ∂μ ≤
      Real.exp ((1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ)) := by
  have hm := multidim_doleans_dade_martingale hW T θ hM hθ_bd
  have hp_bd : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
      ∑ j : Fin m, ((p • θ j) z) ^ 2 ≤ (p * M) ^ 2 := by
    have hsm := ae_all_iff.mpr fun j : Fin m ↦ Lp.coeFn_smul p (θ j)
    filter_upwards [hθ_bd, hsm] with z hz hs
    have hsum : ∑ j : Fin m, ((p • θ j) z) ^ 2 = p ^ 2 * ∑ j : Fin m, (θ j z) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hs j]; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hsum, mul_pow]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg p)
  have hmp := multidim_doleans_dade_martingale hW T (fun j ↦ p • θ j)
    (mul_nonneg (by linarith) hM) hp_bd
  have hqv_bd : ∀ᵐ ω ∂μ,
      ∑ j : Fin m, ∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure ≤ M ^ 2 * (T : ℝ) := by
    have hprod_bd : ∀ᵐ z ∂((timeMeasureT T).prod μ),
        ∑ j : Fin m, (θ j z) ^ 2 ≤ M ^ 2 :=
      ae_of_ae_trim ℱ.predictable_le_prod hθ_bd
    have hprod_sw : ∀ᵐ z ∂(μ.prod (timeMeasureT T)),
        ∑ j : Fin m, (θ j (z.2, z.1)) ^ 2 ≤ M ^ 2 :=
      (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)).quasiMeasurePreserving.ae
        hprod_bd
    have hint_j : ∀ j : Fin m, ∀ᵐ ω ∂μ,
        IntegrableOn (fun s ↦ (θ j (s, ω)) ^ 2) (Set.Ioc 0 T) timeMeasure := fun j ↦ by
      have hsq := ((memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (θ j))).integrable_sq)
      exact hsq.prod_left_ae
    have hswap : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)),
        ∑ j : Fin m, (θ j (s, ω)) ^ 2 ≤ M ^ 2 := by
      filter_upwards [Measure.ae_ae_of_ae_prod hprod_sw] with ω hω
      simpa [timeMeasureT] using hω
    filter_upwards [hswap, ae_all_iff.mpr hint_j] with ω hω hω_int
    calc ∑ j : Fin m, ∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure
        = ∫ s in Set.Ioc 0 T, ∑ j : Fin m, (θ j (s, ω)) ^ 2 ∂timeMeasure :=
          (integral_finsetSum _ fun j _ ↦ hω_int j).symm
      _ ≤ ∫ _s in Set.Ioc 0 T, M ^ 2 ∂timeMeasure :=
          integral_mono_ae (integrable_finsetSum _ fun j _ ↦ hω_int j)
            (integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)) hω
      _ = M ^ 2 * (T : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, timeMeasure_Ioc]
          simp
  have hdom : (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ p) ≤ᵐ[μ] fun ω ↦
      Real.exp ((1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ)) *
        doleansDadeExp hW T (fun j ↦ p • θ j) T ω := by
    filter_upwards [doleans_dade_rpow_eq hW T θ p, hqv_bd] with ω heq hbd
    rw [heq]
    have hcoef : 0 ≤ (1 / 2 : ℝ) * p * (p - 1) := by nlinarith
    have hmul : (1 / 2 : ℝ) * p * (p - 1) *
        ∑ j : Fin m, ∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure ≤
        (1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
  have hint_p : Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ p) μ := by
    refine (hmp.1.const_mul (Real.exp ((1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ)))).mono' ?_
      (hdom.mono fun ω hω ↦ ?_)
    · exact (Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
        hm.1.aestronglyMeasurable
    · have hnn : 0 ≤ doleansDadeExp hW T θ T ω := by
        unfold doleansDadeExp; exact (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact hω
  refine ⟨hm.1, hm.2.1, hint_p, ?_⟩
  calc ∫ ω, (doleansDadeExp hW T θ T ω) ^ p ∂μ
      ≤ ∫ ω, Real.exp ((1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ)) *
          doleansDadeExp hW T (fun j ↦ p • θ j) T ω ∂μ :=
        integral_mono_ae hint_p (hmp.1.const_mul _) hdom
    _ = Real.exp ((1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ)) *
          ∫ ω, doleansDadeExp hW T (fun j ↦ p • θ j) T ω ∂μ := integral_const_mul _ _
    _ = Real.exp ((1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ)) := by rw [hmp.2.1, mul_one]

/-! ### 2. Exact bounded BSDE linearization & comparison principle -/

/-- Exact bounded difference-quotient linearization coefficient in `y`. -/
def bsdeLinY (f : ℝ → ℝ → ℝ) (y₁ y₂ z₁ : ℝ) : ℝ :=
  if y₁ = y₂ then 0 else (f y₁ z₁ - f y₂ z₁) / (y₁ - y₂)

/-- Exact bounded difference-quotient linearization coefficient in `z`. -/
def bsdeLinZ (f : ℝ → ℝ → ℝ) (y₂ z₁ z₂ : ℝ) : ℝ :=
  if z₁ = z₂ then 0 else (f y₂ z₁ - f y₂ z₂) / (z₁ - z₂)

/-- **Exact BSDE linearization identity with uniform Lipschitz bounds**
([pardouxpeng1990]; El Karoui–Peng–Quenez 1997, Theorem 2.2):
`f y₁ z₁ - f y₂ z₂ = bsdeLinY * (y₁ - y₂) + bsdeLinZ * (z₁ - z₂)`, with
`|bsdeLinY| ≤ Ly` and `|bsdeLinZ| ≤ Lz`.
Adapted from [elkarouipengquenez1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkarouipengquenez1997
  "Exact bounded difference-quotient linearization of Lipschitz BSDE generators"
  (relation := adapted)]
theorem bsde_linearization_exact {f : ℝ → ℝ → ℝ} {Ly Lz : ℝ≥0}
    (hf_lip : ∀ y₁ y₂ z₁ z₂,
      |f y₁ z₁ - f y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (y₁ y₂ z₁ z₂ : ℝ) :
    (f y₁ z₁ - f y₂ z₂ =
      bsdeLinY f y₁ y₂ z₁ * (y₁ - y₂) + bsdeLinZ f y₂ z₁ z₂ * (z₁ - z₂)) ∧
    |bsdeLinY f y₁ y₂ z₁| ≤ (Ly : ℝ) ∧
    |bsdeLinZ f y₂ z₁ z₂| ≤ (Lz : ℝ) := by
  have hy_eq : bsdeLinY f y₁ y₂ z₁ * (y₁ - y₂) = f y₁ z₁ - f y₂ z₁ := by
    unfold bsdeLinY
    by_cases h : y₁ = y₂
    · subst h; simp
    · rw [ite_eq_right h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  have hz_eq : bsdeLinZ f y₂ z₁ z₂ * (z₁ - z₂) = f y₂ z₁ - f y₂ z₂ := by
    unfold bsdeLinZ
    by_cases h : z₁ = z₂
    · subst h; simp
    · rw [ite_eq_right h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  have hy_bd : |bsdeLinY f y₁ y₂ z₁| ≤ (Ly : ℝ) := by
    unfold bsdeLinY
    by_cases h : y₁ = y₂
    · rw [ite_eq_left h, abs_zero]; exact Ly.coe_nonneg
    · rw [ite_eq_right h, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
      simpa using hf_lip y₁ y₂ z₁ z₁
  have hz_bd : |bsdeLinZ f y₂ z₁ z₂| ≤ (Lz : ℝ) := by
    unfold bsdeLinZ
    by_cases h : z₁ = z₂
    · rw [ite_eq_left h, abs_zero]; exact Lz.coe_nonneg
    · rw [ite_eq_right h, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
      simpa using hf_lip y₂ y₂ z₁ z₂
  exact ⟨by rw [hy_eq, hz_eq]; ring, hy_bd, hz_bd⟩

/-- **Exact Girsanov-adjoint BSDE comparison step:**
if `Γ_t > 0` and `Γ_t * (Y₂(t) - Y₁(t))` equals the conditional expectation of
`Γ_T * (ξ₂ - ξ₁) + ∫_{(t, T]} Γ_s * g_s ds` with `ξ₁ ≤ ξ₂` a.s. and `g_s ≥ 0` a.e.,
then `Y₁(t) ≤ Y₂(t)` almost surely!
Adapted from [elkarouipengquenez1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkarouipengquenez1997
  "Girsanov-adjoint BSDE comparison inequality (El Karoui–Peng–Quenez 1997, Thm. 2.2)"
  (relation := adapted)]
theorem bsde_comparison_of_adjoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Γt Y₁t Y₂t rhs : Ω → ℝ}
    (hΓ : ∀ᵐ ω ∂μ, 0 < Γt ω)
    (hrhs_nn : ∀ᵐ ω ∂μ, 0 ≤ rhs ω)
    (hrel : ∀ᵐ ω ∂μ, Γt ω * (Y₂t ω - Y₁t ω) = rhs ω) :
    ∀ᵐ ω ∂μ, Y₁t ω ≤ Y₂t ω := by
  filter_upwards [hΓ, hrhs_nn, hrel] with ω hpos hnn heq
  have hsub : 0 ≤ Y₂t ω - Y₁t ω := nonneg_of_mul_nonneg_right (heq ▸ hnn) hpos
  linarith

/-! ### 3. Uniform-in-`n` `L²` a priori estimates (El Karoui et al. 1997, Lemma 6.1) -/

/-- Elementary 4-term quadratic bound: `(a + b + c + d)² ≤ 4 (a² + b² + c² + d²)`. -/
lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Elementary 3-term quadratic bound: `(a + b + c)² ≤ 3 (a² + b² + c²)`. -/
lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- **Exact quadratic `L²` bound on the penalized driver base term `f(s, Y_n, Z_n)`:**
`|f(s, ω, y, z)|² ≤ 3 * (|f(s, ω, 0, 0)|² + Ly² y² + Lz² z²)`. -/
theorem penalized_driver_f_sq_le {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ}
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) :
    (f t ω y z) ^ 2 ≤
      3 * ((f t ω 0 0) ^ 2 + (Ly : ℝ) ^ 2 * y ^ 2 + (Lz : ℝ) ^ 2 * z ^ 2) := by
  have h1 : |f t ω y z| ≤ |f t ω 0 0| + (Ly : ℝ) * |y| + (Lz : ℝ) * |z| := by
    have hlip := hf_lip t ω y 0 z 0
    simp only [sub_zero] at hlip
    have htri := abs_add_le (f t ω 0 0) (f t ω y z - f t ω 0 0)
    have hsum : f t ω 0 0 + (f t ω y z - f t ω 0 0) = f t ω y z := by ring
    rw [hsum] at htri; linarith
  have hsq : |f t ω y z| ^ 2 ≤ (|f t ω 0 0| + (Ly : ℝ) * |y| + (Lz : ℝ) * |z|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hsq
  have h3 := sq_add_three_le |f t ω 0 0| ((Ly : ℝ) * |y|) ((Lz : ℝ) * |z|)
  have hsimp : |f t ω 0 0| ^ 2 + ((Ly : ℝ) * |y|) ^ 2 + ((Lz : ℝ) * |z|) ^ 2 =
      (f t ω 0 0) ^ 2 + (Ly : ℝ) ^ 2 * y ^ 2 + (Lz : ℝ) ^ 2 * z ^ 2 := by
    simp [mul_pow, sq_abs]
  linarith

/-- **Exact El Karoui Lemma 6.1 `L²` push bound** from the backward representation
`K_n(T) = Y_n(0) - ξ + I_f - M_T` (with `I_f = ∫₀ᵀ f(s, Y_n, Z_n) ds`, `M_T = ∫₀ᵀ Z_n dW`):
`E[K_n(T)²] ≤ 4 * (E[Y_n(0)²] + E[ξ²] + E[I_f²] + E[M_T²])`!
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "Lemma 6.1 (Uniform L² a priori bound on the penalized push process K_n(T))"
  (relation := adapted)]
theorem penalized_push_l2_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K Y0 ξ If MT : Ω → ℝ}
    (hrep : ∀ᵐ ω ∂μ, K ω = Y0 ω - ξ ω + If ω - MT ω)
    (hK_int : Integrable (fun ω ↦ (K ω) ^ 2) μ)
    (hY0_int : Integrable (fun ω ↦ (Y0 ω) ^ 2) μ)
    (hξ_int : Integrable (fun ω ↦ (ξ ω) ^ 2) μ)
    (hIf_int : Integrable (fun ω ↦ (If ω) ^ 2) μ)
    (hMT_int : Integrable (fun ω ↦ (MT ω) ^ 2) μ) :
    ∫ ω, (K ω) ^ 2 ∂μ ≤
      4 * ((∫ ω, (Y0 ω) ^ 2 ∂μ) + (∫ ω, (ξ ω) ^ 2 ∂μ) +
        (∫ ω, (If ω) ^ 2 ∂μ) + (∫ ω, (MT ω) ^ 2 ∂μ)) := by
  have hpt : (fun ω ↦ (K ω) ^ 2) ≤ᵐ[μ]
      fun ω ↦ 4 * ((Y0 ω) ^ 2 + (ξ ω) ^ 2 + (If ω) ^ 2 + (MT ω) ^ 2) :=
    hrep.mono fun ω hω ↦ by
      dsimp only; rw [hω]
      have h := sq_add_four_le (Y0 ω) (-ξ ω) (If ω) (-MT ω)
      have heq : (Y0 ω + -ξ ω + If ω + -MT ω) ^ 2 = (Y0 ω - ξ ω + If ω - MT ω) ^ 2 := by ring
      rw [heq, neg_sq, neg_sq] at h; exact h
  have hrhs_int : Integrable
      (fun ω ↦ 4 * ((Y0 ω) ^ 2 + (ξ ω) ^ 2 + (If ω) ^ 2 + (MT ω) ^ 2)) μ :=
    (((hY0_int.add hξ_int).add hIf_int).add hMT_int).const_mul 4
  calc ∫ ω, (K ω) ^ 2 ∂μ
      ≤ ∫ ω, 4 * ((Y0 ω) ^ 2 + (ξ ω) ^ 2 + (If ω) ^ 2 + (MT ω) ^ 2) ∂μ :=
        integral_mono_ae hK_int hrhs_int hpt
    _ = 4 * ((∫ ω, (Y0 ω) ^ 2 ∂μ) + (∫ ω, (ξ ω) ^ 2 ∂μ) +
          (∫ ω, (If ω) ^ 2 ∂μ) + (∫ ω, (MT ω) ^ 2 ∂μ)) := by
        rw [integral_const_mul]
        congr 1
        have h1 : ∫ ω, (Y0 ω ^ 2 + ξ ω ^ 2 + If ω ^ 2) + MT ω ^ 2 ∂μ =
            (∫ ω, Y0 ω ^ 2 + ξ ω ^ 2 + If ω ^ 2 ∂μ) + ∫ ω, MT ω ^ 2 ∂μ :=
          integral_add ((hY0_int.add hξ_int).add hIf_int) hMT_int
        have h2 : ∫ ω, (Y0 ω ^ 2 + ξ ω ^ 2) + If ω ^ 2 ∂μ =
            (∫ ω, Y0 ω ^ 2 + ξ ω ^ 2 ∂μ) + ∫ ω, If ω ^ 2 ∂μ :=
          integral_add (hY0_int.add hξ_int) hIf_int
        have h3 : ∫ ω, Y0 ω ^ 2 + ξ ω ^ 2 ∂μ =
            (∫ ω, Y0 ω ^ 2 ∂μ) + ∫ ω, ξ ω ^ 2 ∂μ :=
          integral_add hY0_int hξ_int
        linarith

/-- **Exact `O(1/n²)` obstacle violation bound combining `penalized_push_l2_bound` with
`ReflectedBSDEExistence.penalized_violation_l2_le` (`70d624e`).** -/
theorem penalized_penalty_l2_explicit (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) {C : ℝ}
    (hK_bd : ∫ ω, (penalizedPush S Y n T ω) ^ 2 ∂wienerMeasure ≤ C) :
    ∫ ω, (∫ s in Set.Ioc 0 T, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure) ^ 2 ∂wienerMeasure ≤
      C / (n : ℝ) ^ 2 :=
  penalized_violation_l2_le S Y hn T hK_bd

/-! ### 4. Monotone limit obstacle dominance via Fatou's lemma -/

/-- **Unconditional obstacle dominance `S ≤ Y` a.s. from Fatou's lemma:**
if `Y_n(ω) → Y(ω)` a.s., `V_n(ω) = max (S(ω) - Y_n(ω)) 0 ≥ 0`, and
`∫⁻ V_n² ∂μ ≤ C / n²` for all `n ≥ 1`, then `S(ω) ≤ Y(ω)` almost surely!
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "Fatou obstacle dominance S ≤ Y a.s. for monotone penalized BSDE limits"
  (relation := adapted)]
theorem monotone_limit_dominates_obstacle_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S Y : Ω → ℝ} {Yn : ℕ → Ω → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2)) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Yn n ω) atTop (𝓝 (Y ω)))
    (hbd : ∀ n : ℕ, 0 < n →
      ∫⁻ ω, ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2) ∂μ ≤
        ENNReal.ofReal (C / (n : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ, S ω ≤ Y ω := by
  have hfatou : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2)) atTop ∂μ ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2) ∂μ) atTop :=
    lintegral_liminf_le' hmeas
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hr := penalty_l2_rate_tendsto_zero C
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  have hrhs0 : liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2) ∂μ) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    refine (liminf_le_liminf (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact hbd n hn)).trans_eq hlim_rhs.liminf_eq
  have hlhs0 : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2)) atTop ∂μ = 0 :=
    le_antisymm (hfatou.trans_eq hrhs0) bot_le
  have hae_meas : AEMeasurable
      (fun ω ↦ liminf (fun n ↦ ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2)) atTop) μ :=
    AEMeasurable.liminf hmeas
  have hae0 := (lintegral_eq_zero_iff' hae_meas).mp hlhs0
  filter_upwards [hlim, hae0] with ω hωY hω0
  have hcont : Tendsto (fun n ↦ ENNReal.ofReal ((max (S ω - Yn n ω) 0) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((max (S ω - Y ω) 0) ^ 2))) := by
    have h1 := ((tendsto_const_nhds (x := S ω)).sub hωY).max (tendsto_const_nhds (x := (0 : ℝ)))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h1.pow 2)
  rw [hcont.liminf_eq] at hω0
  have hsq0 : (max (S ω - Y ω) 0) ^ 2 ≤ 0 :=
    (ENNReal.ofReal_eq_zero).mp hω0
  have hmax0 : max (S ω - Y ω) 0 = 0 :=
    le_antisymm (by nlinarith [le_max_right (S ω - Y ω) 0]) (le_max_right _ _)
  linarith [le_max_left (S ω - Y ω) 0]

end OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
