/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry
import OptimizationDynamics.Probability.Multidim.ItoFormulaCore
import OptimizationDynamics.Probability.Multidim.ItoFormulaLift
import OptimizationDynamics.Probability.Multidim.ItoFormulaMain

/-! # Multidimensional Time-Dependent `C^{1,2}` Itô Formula (`4.20`)

This module lifts the simple-coefficient multidimensional Itô formula (`multi_ito_formula_simple`)
to general square-integrable predictable coefficients `b : Fin d → PredictableL2 μ ℱ T` and
`H : Fin d → Fin m → PredictableL2 μ ℱ T` on an arbitrary filtered probability space
`(Ω, mΩ, ℱ, μ)` carrying an `m`-dimensional orthogonal filtered Brownian system `W` and an
arbitrary `ℱ_0`-measurable initial state `X₀`.

## Main definitions

* `multiDiffMatrix`: the `d × m` diffusion coefficient matrix `σ(s, ω)_{a,j} = H_{a,j}(s, ω)`.
* `MultiItoSmoothData.hessianMatrix`: the `d × d` coordinate Hessian matrix
  `D²f(t, x)_{a,b} = ∂²_{a,b} f(t, x)`.

## Main results

* `multi_ito_formula`: full `L²` multidimensional `C^{1,2}` time-dependent Itô formula,
  holding `μ`-a.s. simultaneously for all `t ∈ [0, T]`.
* `multi_ito_formula_expectation`: expectation identity for `𝔼[F.f t (X_t) - F.f 0 (X₀)]`.
* `multi_ito_formula_expectation_of_memLp`: split expectation identity `𝔼[F.f t (X_t)] = ...`
  when `X₀ ∈ L²(μ)`.
* `multi_ito_formula_trace`: covariance-Hessian trace form `½ ∫₀ᵗ Tr(D²f (σ σᵀ)) ds`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace Matrix

namespace OptimizationDynamics.Probability.Multidim

section GeneralItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

private lemma multi_ito_approx_err_integrable
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (htT : t ≤ T) :
    let X := multiItoProcess hW T X₀ b H
    let X_u := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val)
    have hX_pred : IsStronglyPredictable ℱ X :=
      multiItoProcess_isStronglyPredictable hW T hX₀ b H
    have hX_u_pred : IsStronglyPredictable ℱ X_u :=
      stepMultiProcess_isStronglyPredictable hW hX₀ _ _
    Integrable (fun ω ↦ |F.f (t : ℝ) (X_u t ω) - F.f (t : ℝ) (X t ω)|) μ ∧
    Integrable (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X_u s ω) ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)|) μ ∧
    (∀ a : Fin d, Integrable (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X_u s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)|) μ) ∧
    (∀ j : Fin m, Integrable (fun ω ↦
      |itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_u_pred
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω -
        itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred H j) t ω|) μ) ∧
    (∀ j a b', Integrable (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X_u s ω) (basisVec d a) (basisVec d b') *
            ⇑(V a j).val s ω * ⇑(V b' j).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)|) μ) := by
  intro X X_u hX_pred hX_u_pred
  obtain ⟨hf_diff_int, hft_int, hfx_int, hito_int, hfxx_int⟩ :=
    multi_ito_terms_integrable hW T F hX₀ b H htT
  have hle_meas : (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)).prod μ ≤ (timeMeasureT T).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl
  have h_ae_xu : (fun ω ↦ X_u t ω) =ᵐ[μ] fun ω ↦
      multiItoProcess hW T X₀ (fun a ↦ simpleAssemblyT (μ := μ) T ℱ (U a))
        (fun a j ↦ simpleAssemblyT (μ := μ) T ℱ (V a j)) t ω := by
    filter_upwards [stepMultiProcess_ae_eq_multiItoProcess hW T X₀ U V] with ω hω
    exact hω t htT
  have h1 : Integrable (fun ω ↦ |F.f (t : ℝ) (X_u t ω) - F.f (t : ℝ) (X t ω)|) μ := by
    have hf_diff_n := (multi_ito_terms_integrable hW T F hX₀
      (fun a ↦ simpleAssemblyT (μ := μ) T ℱ (U a))
      (fun a j ↦ simpleAssemblyT (μ := μ) T ℱ (V a j)) htT).1
    have heq_n : (fun ω ↦ F.f (t : ℝ) (X_u t ω) - F.f (t : ℝ) (X t ω)) =ᵐ[μ] fun ω ↦
        (F.f (t : ℝ) (multiItoProcess hW T X₀ (fun a ↦ simpleAssemblyT (μ := μ) T ℱ (U a))
          (fun a j ↦ simpleAssemblyT (μ := μ) T ℱ (V a j)) t ω) - F.f 0 (X₀ ω)) -
        (F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) := by
      filter_upwards [h_ae_xu] with ω hω
      rw [hω]; ring
    exact ((hf_diff_n.sub hf_diff_int).congr heq_n.symm).abs
  have h2 : Integrable (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X_u s ω) ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)|) μ := by
    have h_prod : Integrable (fun z : ℝ≥0 × Ω ↦ F.ft (z.1 : ℝ) (X_u z.1 z.2))
        ((timeMeasure.restrict (Set.Ioc 0 t)).prod μ) :=
      ((integrable_const F.bound).mono'
        (F.continuous_ft.comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            (hX_u_pred.mono ℱ.predictable_le_prod))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using F.ft_bound _ _)).mono_measure hle_meas
    exact (h_prod.integral_prod_right.sub hft_int).abs
  have h3 : ∀ a : Fin d, Integrable (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X_u s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)|) μ := by
    intro a
    have hU_prod : MemLp (Function.uncurry ⇑(U a).val) 2 ((timeMeasureT T).prod μ) := by
      obtain ⟨C, hC⟩ := (U a).val.coe_bounded
      exact MemLp.of_bound
        ((U a).val.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
        C (ae_of_all _ fun z ↦ hC z.1 z.2)
    have hsm_fx : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (X_u z.1 z.2) (basisVec d a)) :=
      (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
        continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          (hX_u_pred.mono ℱ.predictable_le_prod))
    have h_prod : Integrable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (X_u z.1 z.2) (basisVec d a) * ⇑(U a).val z.1 z.2)
        ((timeMeasure.restrict (Set.Ioc 0 t)).prod μ) :=
      ((hU_prod.integrable one_le_two).bdd_mul hsm_fx.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using fx_basis_abs_le F _ _ a)).mono_measure hle_meas
    exact (h_prod.integral_prod_right.sub (hfx_int a)).abs
  have h4 : ∀ j : Fin m, Integrable (fun ω ↦
      |itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_u_pred
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω -
        itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred H j) t ω|) μ := by
    intro j
    have hmod := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (multiItoDiffCoeff T ℱ F hX_u_pred
        (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) htT
    exact (((Lp.memLp _).integrable one_le_two).congr hmod.symm |>.sub (hito_int j)).abs
  have h5 : ∀ j a b', Integrable (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X_u s ω) (basisVec d a) (basisVec d b') *
            ⇑(V a j).val s ω * ⇑(V b' j).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)|) μ := by
    intro j a b'
    have hV_mem : ∀ c, MemLp (Function.uncurry ⇑(V c j).val) 2 ((timeMeasureT T).prod μ) :=
      fun c ↦ by
        obtain ⟨C, hC⟩ := (V c j).val.coe_bounded
        exact MemLp.of_bound
          ((V c j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
          C (ae_of_all _ fun z ↦ hC z.1 z.2)
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (X_u z.1 z.2) (basisVec d a) (basisVec d b')) :=
      (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
        continuous_const) continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          (hX_u_pred.mono ℱ.predictable_le_prod))
    have h_mul := (hV_mem a).integrable_mul (hV_mem b')
    have hi : Integrable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (X_u z.1 z.2) (basisVec d a) (basisVec d b') *
          ⇑(V a j).val z.1 z.2 * ⇑(V b' j).val z.1 z.2)
        ((timeMeasureT T).prod μ) :=
      (h_mul.bdd_mul hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        simpa [Real.norm_eq_abs] using fxx_basis_abs_le F _ _ a b')).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.mul_apply, Function.uncurry]; ring)
    have h_prod : Integrable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (X_u z.1 z.2) (basisVec d a) (basisVec d b') *
          ⇑(V a j).val z.1 z.2 * ⇑(V b' j).val z.1 z.2)
        ((timeMeasure.restrict (Set.Ioc 0 t)).prod μ) :=
      hi.mono_measure hle_meas
    exact (h_prod.integral_prod_right.sub (hfxx_int j a b')).abs
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Multidimensional Time-Dependent `C^{1,2}` Itô Formula (`4.20`):**
For any `F ∈ C^{1,2}_b([0,T] × ℝ^d → ℝ)`, `ℱ_0`-measurable `X₀`, predictable `L²` drift
`b : Fin d → PredictableL2 μ ℱ T` and diffusion `H : Fin d → Fin m → PredictableL2 μ ℱ T` on an
arbitrary orthogonal filtered Brownian system `(W, ℱ, μ)`, `μ`-a.s. simultaneously for all
`t ≤ T`:
`F.f t (X t) = F.f 0 X₀ + ∫₀^t ∂_t F(s, X_s) ds + ∑ a ∫₀^t ∂_a F(s, X_s) b_a(s) ds`
`  + ∑ j (∑ a ∂_a F(·, X) H_{a,j} ● W^j)_t + (1/2) ∑ j ∑ a ∑ b' ∫₀^t ∂²_{a,b'} F H_{a,j} H_{b',j}`.

Adapted from [mathfin2026calculus]: differs from scalar Itô's formula by treating
`d`-dimensional `C^{1,2}_b` observables of `m`-noise `L²` Itô processes with `ℱ_0`-measurable
initial states. -/
@[main_result, cite mathfin2026calculus "ItoFormulaL2: scalar time-dependent Ito formula"
  (relation := adapted)]
theorem multi_ito_formula
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let X := multiItoProcess hW T X₀ b H
    have hX_pred : IsStronglyPredictable ℱ X :=
      multiItoProcess_isStronglyPredictable hW T hX₀ b H
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      F.f (t : ℝ) (X t ω) = F.f 0 (X₀ ω) +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred H j) t ω) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure := by
  intro X hX_pred
  have h_ex_U : ∀ a : Fin d, ∃ Ua : ℕ → TBoundedSP T ℱ,
      ∀ n, ‖simpleAssemblyT (μ := μ) T ℱ (Ua n) - b a‖ ≤ (2⁻¹ : ℝ) ^ n := by
    intro a
    have h_each : ∀ n : ℕ, ∃ u : TBoundedSP T ℱ,
        ‖simpleAssemblyT (μ := μ) T ℱ u - b a‖ ≤ (2⁻¹ : ℝ) ^ n := by
      intro n
      obtain ⟨u, hu⟩ := (simpleAssemblyT_denseRange (μ := μ) T ℱ).exists_dist_lt (b a)
        (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ n)
      exact ⟨u, by rw [dist_comm, dist_eq_norm] at hu; exact hu.le⟩
    exact Classical.axiomOfChoice h_each
  choose U hU using fun a ↦ h_ex_U a
  have h_ex_V : ∀ a j, ∃ Va : ℕ → TBoundedSP T ℱ,
      ∀ n, ‖simpleAssemblyT (μ := μ) T ℱ (Va n) - H a j‖ ≤ (2⁻¹ : ℝ) ^ n := fun a j ↦
    approxSeq T (hW.measurable j) (H a j)
  choose V hV using fun a j ↦ h_ex_V a j
  let Uₙ : ℕ → Fin d → TBoundedSP T ℱ := fun n a ↦ U a n
  let Vₙ : ℕ → Fin d → Fin m → TBoundedSP T ℱ := fun n a j ↦ V a j n
  have hUₙ : ∀ n a, ‖simpleAssemblyT (μ := μ) T ℱ (Uₙ n a) - b a‖ ≤ (2⁻¹ : ℝ) ^ n :=
    fun n a ↦ hU a n
  have hVₙ : ∀ n a j, ‖simpleAssemblyT (μ := μ) T ℱ (Vₙ n a j) - H a j‖ ≤ (2⁻¹ : ℝ) ^ n :=
    fun n a j ↦ hV a j n
  let Xₙ : ℕ → ℝ≥0 → Ω → MultiState d := fun n ↦
    stepMultiProcess hW X₀ (fun a ↦ (Uₙ n a).val) (fun a j ↦ (Vₙ n a j).val)
  have hXₙ_pred : ∀ n, IsStronglyPredictable ℱ (Xₙ n) := fun n ↦
    stepMultiProcess_isStronglyPredictable hW hX₀ _ _
  have hX_ae_conv : ∀ᵐ z ∂((timeMeasureT T).prod μ),
      Tendsto (fun n ↦ Xₙ n z.1 z.2) atTop (𝓝 (X z.1 z.2)) :=
    stepMultiProcess_prod_ae_tendsto hW T hX₀ Uₙ Vₙ b H hUₙ hVₙ
  let RHS : ℝ≥0 → Ω → ℝ := fun t ω ↦ F.f 0 (X₀ ω) +
    (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
    (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
    (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
      (multiItoDiffCoeff T ℱ F hX_pred H j) t ω) +
    (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
          ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure
  let RHSₙ : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ F.f 0 (X₀ ω) +
    (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) +
    (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) +
    (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
      (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
        (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω) +
    (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
          ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure
  have h_simple : ∀ n, ∀ᵐ ω ∂μ, ∀ t ≤ T, F.f (t : ℝ) (Xₙ n t ω) = RHSₙ n t ω :=
    fun n ↦ multi_ito_formula_simple hW T F hX₀ (Uₙ n) (Vₙ n)
  have h_pt_ae : ∀ t ≤ T, (fun ω ↦ F.f (t : ℝ) (X t ω)) =ᵐ[μ] RHS t := by
    intro t htT
    have h_l1_lhs : Tendsto (fun n ↦ ∫ ω, |F.f (t : ℝ) (Xₙ n t ω) - F.f (t : ℝ) (X t ω)| ∂μ)
        atTop (𝓝 0) := by
      have h_le : ∀ n, ∫ ω, |F.f (t : ℝ) (Xₙ n t ω) - F.f (t : ℝ) (X t ω)| ∂μ ≤
          F.bound * Real.sqrt ((2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) *
            (4⁻¹ : ℝ) ^ n) := by
        intro n
        have hmem : MemLp (fun ω ↦ Xₙ n t ω - X t ω) 2 μ :=
          stepMultiProcess_sub_memLp hW T X₀ (Uₙ n) (Vₙ n) b H htT
        have hint := (hmem.integrable one_le_two).norm
        have h_f_int : Integrable (fun ω ↦ |F.f (t : ℝ) (Xₙ n t ω) - F.f (t : ℝ) (X t ω)|) μ := by
          refine (hint.const_mul F.bound).mono' ?_ (ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using F.abs_sub_le (t : ℝ) (Xₙ n t ω) (X t ω))
          have hsm1 : StronglyMeasurable (fun ω ↦ Xₙ n t ω) :=
            (stepMultiProcess_stronglyAdapted hW hX₀ _ _ t).mono (ℱ.le t)
          have hsm2 : StronglyMeasurable (fun ω ↦ X t ω) :=
            (multiItoProcess_stronglyAdapted hW T hX₀ b H t).mono (ℱ.le t)
          have hf1 : StronglyMeasurable (fun ω ↦ F.f (t : ℝ) (Xₙ n t ω)) :=
            (F.continuous_f.comp ((continuous_const (y := (t : ℝ))).prodMk
              continuous_id)).comp_stronglyMeasurable hsm1
          have hf2 : StronglyMeasurable (fun ω ↦ F.f (t : ℝ) (X t ω)) :=
            (F.continuous_f.comp ((continuous_const (y := (t : ℝ))).prodMk
              continuous_id)).comp_stronglyMeasurable hsm2
          exact (continuous_abs.comp_stronglyMeasurable (hf1.sub hf2)).aestronglyMeasurable
        calc ∫ ω, |F.f (t : ℝ) (Xₙ n t ω) - F.f (t : ℝ) (X t ω)| ∂μ
            ≤ ∫ ω, F.bound * ‖Xₙ n t ω - X t ω‖ ∂μ :=
              integral_mono h_f_int (hint.const_mul F.bound) fun ω ↦
                F.abs_sub_le (t : ℝ) (Xₙ n t ω) (X t ω)
          _ = F.bound * ∫ ω, ‖Xₙ n t ω - X t ω‖ ∂μ := integral_const_mul _ _
          _ ≤ F.bound * Real.sqrt (∫ ω, ‖Xₙ n t ω - X t ω‖ ^ 2 ∂μ) := by
              refine mul_le_mul_of_nonneg_left ?_ F.bound_nonneg
              simpa [abs_of_nonneg (norm_nonneg _)] using
                MathFin.integral_abs_le_sqrt_integral_sq hmem.norm
          _ ≤ F.bound * Real.sqrt ((2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) *
                (4⁻¹ : ℝ) ^ n) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) F.bound_nonneg
              calc ∫ ω, ‖Xₙ n t ω - X t ω‖ ^ 2 ∂μ
                  ≤ (2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) * ((2⁻¹ : ℝ) ^ n) ^ 2 :=
                    stepMultiProcess_sub_multiItoProcess_l2_le hW T (X₀ := X₀)
                      (Uₙ n) (Vₙ n) b H (by positivity) (hUₙ n) (hVₙ n) htT
                _ = (2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) * (4⁻¹ : ℝ) ^ n := by
                    congr 1
                    rw [← pow_mul, mul_comm n 2, pow_mul]
                    norm_num
      refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_le ?_
      have h0 : Tendsto (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h_in : Tendsto (fun n : ℕ ↦
          (2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) * (4⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := 2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ))).mul h0
      have h_sq : Tendsto (fun n : ℕ ↦ Real.sqrt
          ((2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) * (4⁻¹ : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp h_in
      simpa only [mul_zero] using (tendsto_const_nhds (x := F.bound)).mul h_sq
    have h_l1_ft := ft_integral_l1_tendsto T F hXₙ_pred hX_pred hX_ae_conv htT
    have h_l1_fx : ∀ a, Tendsto (fun n ↦ ∫ ω,
        |(∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)| ∂μ)
        atTop (𝓝 0) := fun a ↦
      fx_drift_l1_tendsto T F hXₙ_pred hX_pred Uₙ b hUₙ hX_ae_conv htT a
    have h_l1_ito : ∀ j, Tendsto (fun n ↦ ∫ ω,
        |itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
          itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred H j) t ω| ∂μ) atTop (𝓝 0) := fun j ↦
      ito_diff_l1_tendsto hW T F hXₙ_pred hX_pred Vₙ H hVₙ hX_ae_conv htT j
    have h_l1_fxx : ∀ j a b', Tendsto (fun n ↦ ∫ ω,
        |(∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
              ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)| ∂μ) atTop (𝓝 0) :=
      fun j a b' ↦ fxx_trace_l1_tendsto T F hXₙ_pred hX_pred Vₙ H hVₙ hX_ae_conv htT j a b'
    have h_err_pw : ∀ n, ∀ᵐ ω ∂μ, |F.f (t : ℝ) (X t ω) - RHS t ω| ≤
        |F.f (t : ℝ) (Xₙ n t ω) - F.f (t : ℝ) (X t ω)| +
        |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)| +
        (∑ a : Fin d, |(∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)|) +
        (∑ j : Fin m, |itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
          itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred H j) t ω|) +
        ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          |(∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
            (∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)|) := by
      intro n
      filter_upwards [h_simple n] with ω hω
      have heq := hω t htT
      have hsplit : F.f (t : ℝ) (X t ω) - RHS t ω =
          (F.f (t : ℝ) (X t ω) - F.f (t : ℝ) (Xₙ n t ω)) + (RHSₙ n t ω - RHS t ω) := by
        rw [heq]; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm (F.f (t : ℝ) (X t ω)) (F.f (t : ℝ) (Xₙ n t ω))]
      have h_rhs_diff : |RHSₙ n t ω - RHS t ω| ≤
          |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
            (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)| +
          (∑ a : Fin d, |(∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) -
            (∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)|) +
          (∑ j : Fin m, |itoContinuousMod T (hW.measurable j)
              (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
                (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
            itoContinuousMod T (hW.measurable j)
              (multiItoDiffCoeff T ℱ F hX_pred H j) t ω|) +
          ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            |(∫ s in Set.Ioc (0 : ℝ≥0) t,
                F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                  ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
              (∫ s in Set.Ioc (0 : ℝ≥0) t,
                F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                  ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)|) := by
        dsimp only [RHSₙ, RHS]
        have hsum_eq :
            (F.f 0 (X₀ ω) + ∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure +
                ∑ a, ∫ s in Set.Ioc 0 t,
                  F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure +
                ∑ j, itoContinuousMod T (hW.measurable j) (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
                  (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω +
                1 / 2 * ∑ j, ∑ a, ∑ b', ∫ s in Set.Ioc 0 t,
                  F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                    ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
              (F.f 0 (X₀ ω) + ∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (X s ω) ∂timeMeasure +
                ∑ a, ∫ s in Set.Ioc 0 t,
                  F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure +
                ∑ j, itoContinuousMod T (hW.measurable j)
                  (multiItoDiffCoeff T ℱ F hX_pred H j) t ω +
                1 / 2 * ∑ j, ∑ a, ∑ b', ∫ s in Set.Ioc 0 t,
                  F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                    ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) =
            ((∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
              (∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)) +
            (∑ a, ((∫ s in Set.Ioc 0 t, F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) *
                ⇑(Uₙ n a).val s ω ∂timeMeasure) -
              (∫ s in Set.Ioc 0 t, F.fx (s : ℝ) (X s ω) (basisVec d a) *
                ⇑(b a) (s, ω) ∂timeMeasure))) +
            (∑ j, (itoContinuousMod T (hW.measurable j) (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
                (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
              itoContinuousMod T (hW.measurable j) (multiItoDiffCoeff T ℱ F hX_pred H j) t ω)) +
            ((1 / 2 : ℝ) * ∑ j, ∑ a, ∑ b',
              ((∫ s in Set.Ioc 0 t, F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                  ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
                (∫ s in Set.Ioc 0 t, F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                  ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure))) := by
          simp only [Finset.sum_sub_distrib, mul_sub]; ring
        rw [hsum_eq]
        have h_123 : |((∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
              (∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)) +
            (∑ a, ((∫ s in Set.Ioc 0 t, F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) *
                ⇑(Uₙ n a).val s ω ∂timeMeasure) -
              (∫ s in Set.Ioc 0 t, F.fx (s : ℝ) (X s ω) (basisVec d a) *
                ⇑(b a) (s, ω) ∂timeMeasure))) +
            (∑ j, (itoContinuousMod T (hW.measurable j) (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
                (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
              itoContinuousMod T (hW.measurable j)
                (multiItoDiffCoeff T ℱ F hX_pred H j) t ω))| ≤
            |(∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
              (∫ s in Set.Ioc 0 t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)| +
            (∑ a, |(∫ s in Set.Ioc 0 t, F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) *
                ⇑(Uₙ n a).val s ω ∂timeMeasure) -
              (∫ s in Set.Ioc 0 t, F.fx (s : ℝ) (X s ω) (basisVec d a) *
                ⇑(b a) (s, ω) ∂timeMeasure)|) +
            (∑ j, |itoContinuousMod T (hW.measurable j) (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
                (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
              itoContinuousMod T (hW.measurable j)
                (multiItoDiffCoeff T ℱ F hX_pred H j) t ω|) :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)))
            (Finset.abs_sum_le_sum_abs _ _))
        have h_4 : |(1 / 2 : ℝ) * ∑ j, ∑ a, ∑ b',
              ((∫ s in Set.Ioc 0 t, F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                  ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
                (∫ s in Set.Ioc 0 t, F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                  ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure))| ≤
            (1 / 2 : ℝ) * ∑ j, ∑ a, ∑ b',
              |(∫ s in Set.Ioc 0 t, F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                  ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
                (∫ s in Set.Ioc 0 t, F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                  ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
          exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add h_123 h_4)
      linarith
    obtain ⟨hf_diff_int, hft_int, hfx_int, hito_int, hfxx_int⟩ :=
      multi_ito_terms_integrable hW T F hX₀ b H htT
    have h_diff_0 : Integrable (fun ω ↦ F.f (t : ℝ) (X t ω) - RHS t ω) μ := by
      have h_eq : (fun ω ↦ F.f (t : ℝ) (X t ω) - RHS t ω) = fun ω ↦
          (F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) -
            ((∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
              (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
                F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
              (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
                (multiItoDiffCoeff T ℱ F hX_pred H j) t ω) +
              (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
                ∫ s in Set.Ioc (0 : ℝ≥0) t,
                  F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                    ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) := by
        ext ω; dsimp only [RHS]; ring
      rw [h_eq]
      exact hf_diff_int.sub (((hft_int.add (integrable_finsetSum Finset.univ fun a _ ↦
        hfx_int a)).add (integrable_finsetSum Finset.univ fun j _ ↦ hito_int j)).add
        ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦ hfxx_int j a b').const_mul (1 / 2 : ℝ)))
    let errNorm : ℕ → ℝ := fun n ↦
      (∫ ω, |F.f (t : ℝ) (Xₙ n t ω) - F.f (t : ℝ) (X t ω)| ∂μ) +
      (∫ ω, |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)| ∂μ) +
      (∑ a : Fin d, ∫ ω, |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)| ∂μ) +
      (∑ j : Fin m, ∫ ω, |itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
        itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred H j) t ω| ∂μ) +
      ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d, ∫ ω,
        |(∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
              ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)| ∂μ)
    have ht_err : Tendsto errNorm atTop (𝓝 0) := by
      have h_s3 : Tendsto (fun n ↦ ∑ a : Fin d, ∫ ω, |(∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)| ∂μ)
          atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun a _ ↦ h_l1_fx a
      have h_s4 : Tendsto (fun n ↦ ∑ j : Fin m, ∫ ω, |itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
          itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred H j) t ω| ∂μ) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ h_l1_ito j
      have h_s5 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d, ∫ ω,
          |(∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
            (∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)| ∂μ) atTop (𝓝 0) := by
        have hs := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          (tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
            tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun a _ ↦
              tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun b' _ ↦ h_l1_fxx j a b')
        simpa only [Finset.sum_const_zero, mul_zero] using hs
      simpa only [add_zero] using (((h_l1_lhs.add h_l1_ft).add h_s3).add h_s4).add h_s5
    have h_le_err : ∀ n, ∫ ω, |F.f (t : ℝ) (X t ω) - RHS t ω| ∂μ ≤ errNorm n := by
      intro n
      obtain ⟨h_sub_1, h_sub_2, h_sub_3, h_sub_4, h_sub_5⟩ :=
        multi_ito_approx_err_integrable hW T F hX₀ b H (Uₙ n) (Vₙ n) htT
      have hs3 : Integrable (fun ω ↦ ∑ a : Fin d, |(∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)|) μ :=
        integrable_finsetSum Finset.univ fun a _ ↦ h_sub_3 a
      have hs4 : Integrable (fun ω ↦ ∑ j : Fin m, |itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
          itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred H j) t ω|) μ :=
        integrable_finsetSum Finset.univ fun j _ ↦ h_sub_4 j
      have hs5 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          |(∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
            (∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)|) μ :=
        (integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b' _ ↦ h_sub_5 j a b').const_mul (1 / 2 : ℝ)
      have h_err_int : Integrable (fun ω ↦
          |F.f (t : ℝ) (Xₙ n t ω) - F.f (t : ℝ) (X t ω)| +
          |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
            (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)| +
          (∑ a : Fin d, |(∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(Uₙ n a).val s ω ∂timeMeasure) -
            (∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)|) +
          (∑ j : Fin m, |itoContinuousMod T (hW.measurable j)
              (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
                (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (Vₙ n a i)) j) t ω -
            itoContinuousMod T (hW.measurable j)
              (multiItoDiffCoeff T ℱ F hX_pred H j) t ω|) +
          ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            |(∫ s in Set.Ioc (0 : ℝ≥0) t,
                F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
                  ⇑(Vₙ n a j).val s ω * ⇑(Vₙ n b' j).val s ω ∂timeMeasure) -
              (∫ s in Set.Ioc (0 : ℝ≥0) t,
                F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
                  ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)|)) μ :=
        ((((h_sub_1.add h_sub_2).add hs3).add hs4).add hs5).congr (ae_of_all _ fun _ ↦ rfl)
      refine (integral_mono_ae h_diff_0.abs h_err_int (h_err_pw n)).trans_eq ?_
      have he4 := integral_add (((h_sub_1.add h_sub_2).add hs3).add hs4) hs5
      have he3 := integral_add ((h_sub_1.add h_sub_2).add hs3) hs4
      have he2 := integral_add (h_sub_1.add h_sub_2) hs3
      have he1 := integral_add h_sub_1 h_sub_2
      dsimp only [Pi.add_apply] at he4 he3 he2 he1
      rw [he4, he3, he2, he1]
      rw [integral_finsetSum Finset.univ fun a _ ↦ h_sub_3 a,
        integral_finsetSum Finset.univ fun j _ ↦ h_sub_4 j, integral_const_mul,
        integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦ h_sub_5 j a b']
      dsimp only [errNorm]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ h_sub_5 j a b']
      exact Finset.sum_congr rfl fun a _ ↦
        integral_finsetSum Finset.univ fun b' _ ↦ h_sub_5 j a b'
    have h_int_zero : ∫ ω, |F.f (t : ℝ) (X t ω) - RHS t ω| ∂μ = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht_err
        (Eventually.of_forall h_le_err)) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae_abs : (fun ω ↦ |F.f (t : ℝ) (X t ω) - RHS t ω|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) h_diff_0.abs).mp
        h_int_zero
    filter_upwards [hae_abs] with ω hω
    exact sub_eq_zero.mp (abs_eq_zero.mp hω)
  have hX_cont := multiItoProcess_continuousOn hW T X₀ b H
  have hLHS_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun (t : ℝ≥0) ↦ F.f (t : ℝ) (X t ω)) (Set.Icc 0 T) := by
    filter_upwards [hX_cont] with ω hω
    exact F.continuous_f.comp_continuousOn (NNReal.continuous_coe.continuousOn.prodMk hω)
  have h_ito_cont : ∀ᵐ ω ∂μ, ∀ j : Fin m, ContinuousOn (fun t ↦
      itoContinuousMod T (hW.measurable j) (multiItoDiffCoeff T ℱ F hX_pred H j) t ω)
      (Set.Icc 0 T) :=
    ae_all_iff.mpr fun j ↦ itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) _
  have h_b_slice : ∀ᵐ ω ∂μ, ∀ a : Fin d, MemLp (fun s ↦ ⇑(b a) (s, ω)) 2 (timeMeasureT T) := by
    refine ae_all_iff.mpr fun a ↦ ?_
    have hp := memLp_prod_of_lp T ℱ (b a)
    filter_upwards [hp.aestronglyMeasurable.prodMk_right, hp.integrable_sq.prod_left_ae]
      with ω hm hi
    exact (memLp_two_iff_integrable_sq hm).mpr hi
  have h_H_slice : ∀ᵐ ω ∂μ, ∀ a j, MemLp (fun s ↦ ⇑(H a j) (s, ω)) 2 (timeMeasureT T) := by
    refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ ?_
    have hp := memLp_prod_of_lp T ℱ (H a j)
    filter_upwards [hp.aestronglyMeasurable.prodMk_right, hp.integrable_sq.prod_left_ae]
      with ω hm hi
    exact (memLp_two_iff_integrable_sq hm).mpr hi
  have hRHS_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ RHS t ω) (Set.Icc 0 T) := by
    filter_upwards [hX_cont, h_ito_cont, h_b_slice, h_H_slice] with ω hXc hω hb_s hH_s
    have hc0 : ContinuousOn (fun _ : ℝ≥0 ↦ F.f 0 (X₀ ω)) (Set.Icc 0 T) := continuousOn_const
    have hc_ft : ContinuousOn (fun t ↦
        ∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) (Set.Icc 0 T) := by
      have hint : IntegrableOn (fun (s : ℝ≥0) ↦ F.ft (s : ℝ) (X s ω))
          (Set.Ioc 0 T) timeMeasure := by
        have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound) (Set.Ioc 0 T) timeMeasure := by
          rw [IntegrableOn, integrable_const_iff]
          exact Or.inr ⟨by
            rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hcont : ContinuousOn (fun (s : ℝ≥0) ↦ F.ft (s : ℝ) (X s ω)) (Set.Icc 0 T) :=
          F.continuous_ft.comp_continuousOn (NNReal.continuous_coe.continuousOn.prodMk hXc)
        exact hconst.mono' ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
            simpa [Real.norm_eq_abs] using F.ft_bound _ _)
      exact continuousOn_setIntegral_Ioc_of_integrableOn T hint
    have hc_fx : ContinuousOn (fun t ↦ ∑ a : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) (Set.Icc 0 T) := by
      refine continuousOn_finsetSum _ fun a _ ↦ ?_
      have hint : IntegrableOn (fun s : ℝ≥0 ↦
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω)) (Set.Ioc 0 T) timeMeasure := by
        have hcont : ContinuousOn (fun s : ℝ≥0 ↦
            F.fx (s : ℝ) (X s ω) (basisVec d a)) (Set.Icc 0 T) :=
          (F.continuous_fx.comp_continuousOn
            (NNReal.continuous_coe.continuousOn.prodMk hXc)).clm_apply continuousOn_const
        exact ((hb_s a).integrable one_le_two).bdd_mul
          ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
            simpa [Real.norm_eq_abs] using fx_basis_abs_le F _ _ a)
      exact continuousOn_setIntegral_Ioc_of_integrableOn T hint
    have hc_fxx : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) (Set.Icc 0 T) := by
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_finsetSum _ fun a _ ↦ continuousOn_finsetSum _ fun b' _ ↦ ?_)
      have hint : IntegrableOn (fun s : ℝ≥0 ↦
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω)) (Set.Ioc 0 T) timeMeasure := by
        have hcont : ContinuousOn (fun s : ℝ≥0 ↦
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b')) (Set.Icc 0 T) :=
          ((F.continuous_fxx.comp_continuousOn
            (NNReal.continuous_coe.continuousOn.prodMk hXc)).clm_apply
            continuousOn_const).clm_apply continuousOn_const
        have h_mul := (hH_s a j).integrable_mul (hH_s b' j)
        have hi := h_mul.bdd_mul
          ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
            simpa [Real.norm_eq_abs] using fxx_basis_abs_le F _ _ a b')
        exact hi.congr (ae_of_all _ fun s ↦ by dsimp only [Pi.mul_apply]; ring)
      exact continuousOn_setIntegral_Ioc_of_integrableOn T hint
    exact (((hc0.add hc_ft).add hc_fx).add
      (continuousOn_finsetSum _ fun j _ ↦ hω j)).add hc_fxx
  exact MathFin.FilteredIto.ae_forall_eq_of_continuousOn T hLHS_cont hRHS_cont h_pt_ae

/-- Expectation of any continuous predictable `L²` Itô integral vanishes at every `t ≤ T`. -/
lemma itoContinuousMod_integral_eq_zero
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (j : Fin m) (φ : PredictableL2 μ ℱ T) {t : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, itoContinuousMod T (hW.measurable j) φ t ω ∂μ = 0 := by
  have hmod := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
    (hW.continuous_eval j) φ htT
  rw [integral_congr_ae hmod]
  have hce := itoIntegralProcessGen_isMartingale (hW.brownian j) T (hW.measurable j) φ
    (zero_le (a := t))
  have hint : ∫ ω, (itoProcessCLM (hW.brownian j) T t (hW.measurable j) φ : Ω → ℝ) ω ∂μ =
      ∫ ω, (itoProcessCLM (hW.brownian j) T 0 (hW.measurable j) φ : Ω → ℝ) ω ∂μ := by
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae hce]
  have h0 : (itoProcessCLM (hW.brownian j) T 0 (hW.measurable j) φ) = 0 := by
    have hsq := itoProcessCLM_norm_sq (hW.brownian j) (zero_le (a := T)) (hW.measurable j) φ
    have hzero : Set.Ioc (0 : ℝ≥0) 0 ×ˢ (Set.univ : Set Ω) = ∅ := by ext ⟨s, ω⟩; simp
    rw [hzero, setIntegral_empty, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq
  rw [h0] at hint
  simpa using hint

/-- **Expectation form of the multidimensional Itô formula:**
`𝔼[F.f t (X_t) - F.f 0 (X₀)]` equals the expectation of the drift + trace integrals. -/
theorem multi_ito_formula_expectation
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {t : ℝ≥0} (htT : t ≤ T) :
    let X := multiItoProcess hW T X₀ b H
    ∫ ω, (F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) ∂μ =
      ∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) ∂μ := by
  intro X
  have hX_pred : IsStronglyPredictable ℱ X :=
    multiItoProcess_isStronglyPredictable hW T hX₀ b H
  obtain ⟨_, hft, hfx, hito, hfxx⟩ := multi_ito_terms_integrable hW T F hX₀ b H htT
  have h_ae : (fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) =ᵐ[μ] fun ω ↦
      ((∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) +
      ∑ j : Fin m, itoContinuousMod T (hW.measurable j)
        (multiItoDiffCoeff T ℱ F hX_pred H j) t ω := by
    filter_upwards [multi_ito_formula hW T F hX₀ b H] with ω hω
    have ht_eq := hω t htT
    change F.f (t : ℝ) (X t ω) = _ at ht_eq
    linarith
  have hi_main : Integrable (fun ω ↦
      (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) μ :=
    (hft.add (integrable_finsetSum Finset.univ fun a _ ↦ hfx a)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hfxx j a b').const_mul (1 / 2 : ℝ))
  have hi_ito : Integrable (fun ω ↦ ∑ j : Fin m, itoContinuousMod T (hW.measurable j)
      (multiItoDiffCoeff T ℱ F hX_pred H j) t ω) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ hito j
  rw [integral_congr_ae h_ae, integral_add hi_main hi_ito,
    integral_finsetSum Finset.univ fun j _ ↦ hito j]
  have hz : (∑ j : Fin m, ∫ ω, itoContinuousMod T (hW.measurable j)
      (multiItoDiffCoeff T ℱ F hX_pred H j) t ω ∂μ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ itoContinuousMod_integral_eq_zero hW T j _ htT
  rw [hz, add_zero]

/-- **Split expectation form of the multidimensional Itô formula when `X₀ ∈ L²(μ)`:**
`𝔼[F.f t (X_t)] = 𝔼[F.f 0 (X₀)] + ...`. -/
theorem multi_ito_formula_expectation_of_memLp
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {t : ℝ≥0} (htT : t ≤ T) :
    let X := multiItoProcess hW T X₀ b H
    ∫ ω, F.f (t : ℝ) (X t ω) ∂μ = ∫ ω, F.f 0 (X₀ ω) ∂μ +
      ∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) ∂μ := by
  intro X
  have hf0 : Integrable (fun ω ↦ F.f 0 (X₀ ω)) μ := by
    have hsm : StronglyMeasurable (fun ω ↦ F.f 0 (X₀ ω)) :=
      (F.continuous_f.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
        (hX₀.mono (ℱ.le 0))
    have hdom : Integrable (fun ω ↦ |F.f 0 0| + F.bound * ‖X₀ ω‖) μ :=
      (integrable_const _).add ((hX₀_mem.integrable one_le_two).norm.const_mul F.bound)
    refine hdom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := F.abs_sub_le 0 (X₀ ω) 0
    simp only [sub_zero] at h1
    calc |F.f 0 (X₀ ω)| = |F.f 0 0 + (F.f 0 (X₀ ω) - F.f 0 0)| := by congr 1; ring
      _ ≤ |F.f 0 0| + |F.f 0 (X₀ ω) - F.f 0 0| := abs_add_le _ _
      _ ≤ |F.f 0 0| + F.bound * ‖X₀ ω‖ := add_le_add le_rfl h1
  have hdiff := (multi_ito_terms_integrable hW T F hX₀ b H htT).1
  have hft : Integrable (fun ω ↦ F.f (t : ℝ) (X t ω)) μ :=
    (hdiff.add hf0).congr (ae_of_all _ fun ω ↦ by dsimp only [X, Pi.add_apply]; ring)
  have hex := multi_ito_formula_expectation hW T F hX₀ b H htT
  dsimp only at hex
  rw [integral_sub hft hf0] at hex
  linarith

/-- Diffusion coefficient matrix `σ(s, ω) ∈ ℝ^{d × m}` associated with predictable kernels
`H : Fin d → Fin m → PredictableL2 μ ℱ T`. -/
def multiDiffMatrix {T : ℝ≥0} (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    (s : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun a j ↦ ⇑(H a j) (s, ω)

/-- Spatial coordinate Hessian matrix `D²f(t, x) ∈ ℝ^{d × d}` with `(a, b)` entry
`F.fxx t x (basisVec d a) (basisVec d b)`. -/
def MultiItoSmoothData.hessianMatrix {d : ℕ} (F : MultiItoSmoothData d)
    (t : ℝ) (x : MultiState d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ F.fxx t x (basisVec d a) (basisVec d b)

/-- **Trace form of the multidimensional Itô formula:** rewrites the second-order correction as
`½ ∫₀^t Tr(D²f(s, X_s) (σ(s) σ(s)ᵀ)) ds` simultaneously for all `t ∈ [0, T]`.

Adapted from [mathfin2026calculus]: differs from scalar Itô's formula by expressing the
quadratic-variation correction via the matrix trace `½ ∫₀^t Tr(D²f (σ σᵀ)) ds`. -/
@[main_result, cite mathfin2026calculus "ItoFormulaL2: scalar time-dependent Ito formula"
  (relation := adapted)]
theorem multi_ito_formula_trace
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let X := multiItoProcess hW T X₀ b H
    have hX_pred : IsStronglyPredictable ℱ X :=
      multiItoProcess_isStronglyPredictable hW T hX₀ b H
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      F.f (t : ℝ) (X t ω) = F.f 0 (X₀ ω) +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) +
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred H j) t ω) +
        (1 / 2 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t,
          Matrix.trace (F.hessianMatrix (s : ℝ) (X s ω) *
            (multiDiffMatrix H s ω * (multiDiffMatrix H s ω)ᵀ)) ∂timeMeasure := by
  intro X hX_pred
  have h_H_slice : ∀ᵐ ω ∂μ, ∀ a j, MemLp (fun s ↦ ⇑(H a j) (s, ω)) 2 (timeMeasureT T) := by
    refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ ?_
    have hp := memLp_prod_of_lp T ℱ (H a j)
    filter_upwards [hp.aestronglyMeasurable.prodMk_right, hp.integrable_sq.prod_left_ae]
      with ω hm hi
    exact (memLp_two_iff_integrable_sq hm).mpr hi
  have hX_cont := multiItoProcess_continuousOn hW T X₀ b H
  filter_upwards [multi_ito_formula hW T F hX₀ b H, h_H_slice, hX_cont] with ω hω hH_s hXc t htT
  have hform := hω t htT
  change F.f (t : ℝ) (X t ω) = _ at hform
  rw [hform]
  congr 1
  congr 1
  have hint : ∀ j a b', Integrable (fun s : ℝ≥0 ↦
      F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
        ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω)) (timeMeasure.restrict (Set.Ioc 0 t)) := by
    intro j a b'
    have hcont : ContinuousOn (fun s : ℝ≥0 ↦
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b')) (Set.Icc 0 T) :=
      ((F.continuous_fxx.comp_continuousOn
        (NNReal.continuous_coe.continuousOn.prodMk hXc)).clm_apply
        continuousOn_const).clm_apply continuousOn_const
    have hi := ((hH_s a j).integrable_mul (hH_s b' j)).bdd_mul
      ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
        simpa [Real.norm_eq_abs] using fxx_basis_abs_le F _ _ a b')
    exact (hi.congr (ae_of_all _ fun s ↦ by dsimp only [Pi.mul_apply]; ring)).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  change ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
        ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure =
    ∫ s in Set.Ioc (0 : ℝ≥0) t, Matrix.trace (F.hessianMatrix (s : ℝ) (X s ω) *
      (multiDiffMatrix H s ω * (multiDiffMatrix H s ω)ᵀ)) ∂timeMeasure
  simp_rw [← integral_finsetSum Finset.univ fun b' _ ↦ hint _ _ b']
  simp_rw [← integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b' _ ↦ hint _ a b']
  rw [← integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hint j a b']
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have htr : Matrix.trace (F.hessianMatrix (s : ℝ) (X s ω) *
      (multiDiffMatrix H s ω * (multiDiffMatrix H s ω)ᵀ)) =
      ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
          (∑ j : Fin m, ⇑(H b' j) (s, ω) * ⇑(H a j) (s, ω)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      MultiItoSmoothData.hessianMatrix, multiDiffMatrix, Matrix.of_apply]
  rw [htr]
  calc ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
          ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω)
      = ∑ a : Fin d, ∑ j : Fin m, ∑ b' : Fin d,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) := Finset.sum_comm
    _ = ∑ a : Fin d, ∑ b' : Fin d, ∑ j : Fin m,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : Fin d, ∑ b' : Fin d,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ∑ j : Fin m, ⇑(H b' j) (s, ω) * ⇑(H a j) (s, ω) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

end GeneralItoFormula

end OptimizationDynamics.Probability.Multidim
