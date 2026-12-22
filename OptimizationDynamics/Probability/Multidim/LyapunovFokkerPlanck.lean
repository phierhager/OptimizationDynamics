/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonStopping
public import OptimizationDynamics.Probability.Multidim.ItoFormula
public import OptimizationDynamics.Probability.Multidim.NonautonomousSDE

/-! # Multidimensional Generator, Dynkin Identity, Lyapunov & Fokker–Planck (`4.23`, `4.24`)

This module develops the infinitesimal generator calculus, Dynkin formulas (deterministic and
stopped), Lyapunov stability (nonincrease, exponential decay, exit-probability bounds), and the
weak multidimensional Fokker–Planck / Kolmogorov forward equation for multidimensional
nonautonomous Lipschitz SDEs starting from general `ℱ₀`-measurable `L²` initial data.

## Main definitions

* `multiGenerator`, `NonautonomousMultiSDEData.generator`: time-dependent multidimensional
  diffusion generator `(L_t f)(x) = ∂_t f(t,x) + D_x f(t,x)(b) + ½ ∑_j D²_x f(t,x)(σ_j, σ_j)`.
* `multiProcessLaw`: marginal pushforward law `t ↦ (X_t)_# μ` on `ℝ^d`.
* `IsMultiForwardLaw`: weak solution certificate for the multidimensional Kolmogorov forward /
  Fokker–Planck PDE `∂_t μ_t = L_t^* μ_t`.

## Main results

* `multi_sde_dynkin`, `multi_sde_dynkin_trace`: Dynkin identity on `[0, T]`.
* `multi_sde_dynkin_stopped`: stopped Dynkin identity at arbitrary bounded stopping times `τ ∧ T`.
* `multi_sde_lyapunov_nonincrease`, `multi_sde_lyapunov_stopped_le`,
  `multi_sde_lyapunov_exp_decay_homogeneous`, `multi_sde_lyapunov_exp_decay`,
  `multi_sde_lyapunov_exit_prob`: Lyapunov stability and exit probability estimates.
* `multi_sde_weak_fokker_planck_general`, `multi_sde_weak_fokker_planck`,
  `multi_sde_weak_fokker_planck_trace`: multidimensional weak Fokker–Planck equation from general
  `L²` initial law `μ₀ = (X₀)_# μ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.FilteredIto.CommonStopping
open MathFin.FilteredIto.CommonIntegral
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace Matrix

namespace OptimizationDynamics.Probability.Multidim

section GeneratorAndAlgebra

/-- Nonautonomous multidimensional diffusion generator applied to `F : MultiItoSmoothData d` at
`(t, x)` with drift `b ∈ ℝ^d` and diffusion columns `σ : Fin m → ℝ^d`. -/
def multiGenerator {d m : ℕ} (F : MultiItoSmoothData d) (b : MultiState d)
    (σ : Fin m → MultiState d) (t : ℝ) (x : MultiState d) : ℝ :=
  F.ft t x + F.fx t x b + (1 / 2 : ℝ) * ∑ j : Fin m, F.fxx t x (σ j) (σ j)

/-- Nonautonomous generator induced by `S : NonautonomousMultiSDEData ℱ μ d m`. -/
def NonautonomousMultiSDEData.generator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ}
    (S : NonautonomousMultiSDEData ℱ μ d m) (F : MultiItoSmoothData d)
    (t : ℝ≥0) (ω : Ω) (x : MultiState d) : ℝ :=
  multiGenerator F (S.drift t ω x) (fun j ↦ S.diff t ω x j) (t : ℝ) x

private lemma sum_smul_basisVec {d : ℕ} (v : MultiState d) :
    ∑ a : Fin d, v a • basisVec d a = v := by
  ext b
  change (Finset.univ.sum fun a : Fin d ↦ v a • basisVec d a) b = v b
  have h_apply : ∀ s : Finset (Fin d),
      (∑ a ∈ s, v a • basisVec d a) b = ∑ a ∈ s, (v a • basisVec d a) b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [h_apply]
  simp [basisVec]

private lemma norm_basisVec {d : ℕ} (a : Fin d) : ‖basisVec d a‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ b : Fin d, ‖basisVec d a b‖ ^ 2 = 1 := by
    simp [basisVec]
  rw [hsq, Real.sqrt_one]

private lemma fx_eq_sum_coords {d : ℕ} (F : MultiItoSmoothData d) (t : ℝ) (x v : MultiState d) :
    F.fx t x v = ∑ a : Fin d, F.fx t x (basisVec d a) * v a := by
  conv_lhs => rw [← sum_smul_basisVec v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma fxx_eq_sum_coords {d : ℕ} (F : MultiItoSmoothData d) (t : ℝ) (x u v : MultiState d) :
    F.fxx t x u v =
      ∑ a : Fin d, ∑ b : Fin d, F.fxx t x (basisVec d a) (basisVec d b) * u a * v b := by
  have h1 : ∀ w : MultiState d, F.fxx t x u w =
      ∑ b : Fin d, F.fxx t x u (basisVec d b) * w b := by
    intro w
    conv_lhs => rw [← sum_smul_basisVec w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h2 : ∀ b : Fin d, F.fxx t x u (basisVec d b) =
      ∑ a : Fin d, F.fxx t x (basisVec d a) (basisVec d b) * u a := by
    intro b
    have hL : (F.fxx t x).flip (basisVec d b) u = F.fxx t x u (basisVec d b) := rfl
    rw [← hL]
    conv_lhs => rw [← sum_smul_basisVec u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply, mul_comm]
  rw [h1 v]
  simp_rw [h2, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma multiGenerator_eq_coords {d m : ℕ} (F : MultiItoSmoothData d) (b : MultiState d)
    (σ : Fin m → MultiState d) (t : ℝ) (x : MultiState d) :
    multiGenerator F b σ t x =
      F.ft t x + (∑ a : Fin d, F.fx t x (basisVec d a) * b a) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          F.fxx t x (basisVec d a) (basisVec d b') * σ j a * σ j b' := by
  rw [multiGenerator, fx_eq_sum_coords F t x b]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ fxx_eq_sum_coords F t x (σ j) (σ j)

lemma multiGenerator_eq_trace {d m : ℕ} (F : MultiItoSmoothData d) (b : MultiState d)
    (σ : Fin m → MultiState d) (t : ℝ) (x : MultiState d) :
    multiGenerator F b σ t x =
      F.ft t x + F.fx t x b +
        (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix t x *
          ((Matrix.of fun a j ↦ σ j a) * (Matrix.of fun a j ↦ σ j a)ᵀ)) := by
  rw [multiGenerator]
  congr 1
  congr 1
  have htr : Matrix.trace (F.hessianMatrix t x *
      ((Matrix.of fun a j ↦ σ j a) * (Matrix.of fun a j ↦ σ j a)ᵀ)) =
      ∑ j : Fin m, F.fxx t x (σ j) (σ j) := by
    rw [Matrix.trace_mul_comm, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      MultiItoSmoothData.hessianMatrix]
    calc ∑ i : Fin d, ∑ k : Fin d,
          (∑ j : Fin m, σ j i * σ j k) * F.fxx t x (basisVec d k) (basisVec d i)
        = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin m,
            F.fxx t x (basisVec d k) (basisVec d i) * σ j k * σ j i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin d,
            F.fxx t x (basisVec d k) (basisVec d i) * σ j k * σ j i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
            F.fxx t x (basisVec d k) (basisVec d i) * σ j k * σ j i := by
          exact Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin d, ∑ i : Fin d,
            F.fxx t x (basisVec d k) (basisVec d i) * σ j k * σ j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact Finset.sum_comm
      _ = ∑ j : Fin m, F.fxx t x (σ j) (σ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ (fxx_eq_sum_coords F t x (σ j) (σ j)).symm
  rw [htr]

lemma MultiItoSmoothData.f_abs_le {d : ℕ} (F : MultiItoSmoothData d) (t : ℝ) (x : MultiState d) :
    |F.f t x| ≤ |F.f 0 0| + F.bound * |t| + F.bound * ‖x‖ := by
  have h_diff_t : |F.f t x - F.f 0 x| ≤ F.bound * |t| := by
    have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun s _ ↦ (F.hasDerivAt_t s x).differentiableAt)
      (fun s _ ↦ by
        rw [(F.hasDerivAt_t s x).deriv]
        simpa [Real.norm_eq_abs] using F.ft_bound s x)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    simpa [Real.norm_eq_abs, sub_zero] using h_mvt
  have h_diff_x : |F.f 0 x - F.f 0 0| ≤ F.bound * ‖x‖ := by
    have h_mvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun y _ ↦ (F.hasFDerivAt_x 0 y).differentiableAt)
      (fun y _ ↦ by
        rw [(F.hasFDerivAt_x 0 y).fderiv]
        exact F.fx_bound 0 y)
      convex_univ (Set.mem_univ 0) (Set.mem_univ x)
    simpa [Real.norm_eq_abs, sub_zero] using h_mvt
  calc |F.f t x|
      = |(F.f t x - F.f 0 x) + (F.f 0 x - F.f 0 0) + F.f 0 0| := by ring_nf
    _ ≤ |F.f t x - F.f 0 x| + |F.f 0 x - F.f 0 0| + |F.f 0 0| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ F.bound * |t| + F.bound * ‖x‖ + |F.f 0 0| :=
        add_le_add (add_le_add h_diff_t h_diff_x) le_rfl
    _ = |F.f 0 0| + F.bound * |t| + F.bound * ‖x‖ := by ring

end GeneratorAndAlgebra

section DynkinFormulas

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

private lemma solution_memLp_at (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀_mem : MemLp X₀ 2 μ) {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    MemLp (X t) 2 μ := by
  have h_ae : (fun ω ↦ multiItoProcess hW T X₀ bZ HZ t ω) =ᵐ[μ] X t :=
    hX.equation.mono fun ω hω ↦ (hω t htT).symm
  exact (multiItoProcess_memLp hW T hX₀_mem bZ HZ htT).ae_eq h_ae

private lemma f_initial_integrable (F : MultiItoSmoothData d) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    Integrable (fun ω ↦ F.f 0 (X₀ ω)) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ F.f 0 (X₀ ω)) :=
    (F.continuous_f.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable
      (hX₀.mono (ℱ.le 0)).measurable
  have hdom : Integrable (fun ω ↦ |F.f 0 0| + F.bound * ‖X₀ ω‖) μ :=
    (integrable_const _).add ((hX₀_mem.integrable one_le_two).norm.const_mul F.bound)
  exact hdom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]
    simpa using F.f_abs_le 0 (X₀ ω))

private lemma solution_f_integrable (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (F : MultiItoSmoothData d) {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀_mem : MemLp X₀ 2 μ) {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    Integrable (fun ω ↦ F.f (t : ℝ) (X t ω)) μ := by
  have hX_mem := solution_memLp_at hW hX₀_mem hX htT
  have hsm : StronglyMeasurable (fun ω ↦ F.f (t : ℝ) (X t ω)) :=
    (F.continuous_f.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable
      ((hX.predictable.stronglyAdapted t).mono (ℱ.le t)).measurable
  have h_dom : Integrable (fun ω ↦ |F.f 0 0| + F.bound * (t : ℝ) + F.bound * ‖X t ω‖) μ :=
    (integrable_const _).add ((hX_mem.integrable one_le_two).norm.const_mul F.bound)
  refine h_dom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simpa [abs_of_nonneg t.coe_nonneg] using F.f_abs_le (t : ℝ) (X t ω)

private lemma ito_generator_terms_integrable (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {T : ℝ≥0} (F : MultiItoSmoothData d) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let Y := multiItoProcess hW T X₀ bZ HZ
    Integrable (fun z : ℝ≥0 × Ω ↦
        F.ft (z.1 : ℝ) (Y z.1 z.2) +
          (∑ a : Fin d, F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) * bZ a z) +
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b') * HZ a j z * HZ b' j z)
        ((timeMeasureT T).prod μ) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T,
        ((∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Y s ω) ∂timeMeasure) +
          (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω) ∂timeMeasure) +
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            ∫ s in Set.Ioc (0 : ℝ≥0) t,
              F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
                ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω) ∂timeMeasure) =
        ∫ s in Set.Ioc (0 : ℝ≥0) t, (F.ft (s : ℝ) (Y s ω) +
          (∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * bZ a (s, ω)) +
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              HZ a j (s, ω) * HZ b' j (s, ω)) ∂timeMeasure := by
  intro Y
  have hY_pred : IsStronglyPredictable ℱ Y := multiItoProcess_isStronglyPredictable hW T hX₀ bZ HZ
  have hY_sm : StronglyMeasurable (Function.uncurry Y) := hY_pred.mono ℱ.predictable_le_prod
  have hsm_tY : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ((z.1 : ℝ), Y z.1 z.2)) :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
      hY_sm.measurable |>.stronglyMeasurable
  have h_prod_pred : ∀ {φ : PredictableL2 μ ℱ T},
      StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ φ z) :=
    fun {φ} ↦ (Lp.stronglyMeasurable φ).mono ℱ.predictable_le_prod
  have h_ft_prod : Integrable (fun z : ℝ≥0 × Ω ↦ F.ft (z.1 : ℝ) (Y z.1 z.2))
      ((timeMeasureT T).prod μ) :=
    Integrable.of_bound
      (F.continuous_ft.stronglyMeasurable.comp_measurable hsm_tY.measurable).aestronglyMeasurable
      F.bound (ae_of_all _ fun z ↦ by
        simpa [Real.norm_eq_abs] using F.ft_bound (z.1 : ℝ) (Y z.1 z.2))
  have h_fx_prod : ∀ a : Fin d, Integrable (fun z : ℝ≥0 × Ω ↦
      F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) * bZ a z) ((timeMeasureT T).prod μ) := by
    intro a
    have hsm1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec d a)).continuous.comp
        F.continuous_fx).stronglyMeasurable.comp_measurable hsm_tY.measurable
    have hb : MemLp (fun z ↦ bZ a z) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (bZ a))
    refine ((hb.integrable one_le_two).norm.const_mul F.bound).mono'
      (hsm1.mul h_prod_pred).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := (F.fx (z.1 : ℝ) (Y z.1 z.2)).le_opNorm (basisVec d a)
    rw [Real.norm_eq_abs, norm_basisVec, mul_one] at h1
    exact mul_le_mul (h1.trans (F.fx_bound (z.1 : ℝ) (Y z.1 z.2))) le_rfl (abs_nonneg _)
      F.bound_nonneg
  have h_fxx_prod : ∀ (j : Fin m) (a b' : Fin d), Integrable (fun z : ℝ≥0 × Ω ↦
      F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b') * HZ a j z * HZ b' j z)
      ((timeMeasureT T).prod μ) := by
    intro j a b'
    have hsm2 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b')) :=
      (((ContinuousLinearMap.apply ℝ ℝ (basisVec d b')).continuous.comp
        ((ContinuousLinearMap.apply ℝ (MultiState d →L[ℝ] ℝ) (basisVec d a)).continuous.comp
          F.continuous_fxx))).stronglyMeasurable.comp_measurable hsm_tY.measurable
    have ha : MemLp (fun z ↦ HZ a j z) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (HZ a j))
    have hb : MemLp (fun z ↦ HZ b' j z) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (HZ b' j))
    refine ((ha.norm.integrable_mul hb.norm).const_mul F.bound).mono'
      ((hsm2.mul h_prod_pred).mul h_prod_pred).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    have h1 := (F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a)).le_opNorm (basisVec d b')
    have h2 := (F.fxx (z.1 : ℝ) (Y z.1 z.2)).le_opNorm (basisVec d a)
    rw [Real.norm_eq_abs, norm_basisVec, mul_one] at h1
    rw [norm_basisVec, mul_one] at h2
    exact mul_le_mul (h1.trans (h2.trans (F.fxx_bound (z.1 : ℝ) (Y z.1 z.2)))) le_rfl
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) F.bound_nonneg
  have hG_int := (h_ft_prod.add (integrable_finsetSum Finset.univ fun a _ ↦ h_fx_prod a)).add
    ((integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ h_fxx_prod j a b').const_mul (1 / 2 : ℝ))
  refine ⟨hG_int, ?_⟩
  have h_ft_s : ∀ᵐ ω ∂μ, IntegrableOn (fun s : ℝ≥0 ↦ F.ft (s : ℝ) (Y s ω))
      (Set.Ioc 0 T) timeMeasure :=
    h_ft_prod.prod_left_ae
  have h_fx_s : ∀ᵐ ω ∂μ, ∀ a, IntegrableOn (fun s : ℝ≥0 ↦
      F.fx (s : ℝ) (Y s ω) (basisVec d a) * bZ a (s, ω)) (Set.Ioc 0 T) timeMeasure :=
    ae_all_iff.mpr fun a ↦ (h_fx_prod a).prod_left_ae
  have h_fxx_s : ∀ᵐ ω ∂μ, ∀ j a b', IntegrableOn (fun s : ℝ≥0 ↦
      F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') * HZ a j (s, ω) * HZ b' j (s, ω))
      (Set.Ioc 0 T) timeMeasure :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b' ↦
      (h_fxx_prod j a b').prod_left_ae
  filter_upwards [h_ft_s, h_fx_s, h_fxx_s] with ω hftω hfxω hfxxω t htT
  have hsub_t : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT
  have hsum1 : (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fx (s : ℝ) (Y s ω) (basisVec d a) * bZ a (s, ω) ∂timeMeasure) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑ a : Fin d,
        F.fx (s : ℝ) (Y s ω) (basisVec d a) * bZ a (s, ω) ∂timeMeasure :=
    (integral_finsetSum Finset.univ fun a _ ↦ (hfxω a).mono_set hsub_t).symm
  have hsum2 : (1 / 2 : ℝ) * (∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t, F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
          HZ a j (s, ω) * HZ b' j (s, ω) ∂timeMeasure) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (1 / 2 : ℝ) * (∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
          HZ a j (s, ω) * HZ b' j (s, ω)) ∂timeMeasure := by
    rw [integral_const_mul (1 / 2 : ℝ)]
    congr 1
    calc (∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            ∫ s in Set.Ioc (0 : ℝ≥0) t, F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              HZ a j (s, ω) * HZ b' j (s, ω) ∂timeMeasure)
        = ∑ j : Fin m, ∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑ b' : Fin d,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              HZ a j (s, ω) * HZ b' j (s, ω) ∂timeMeasure :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
            (integral_finsetSum Finset.univ fun b' _ ↦ (hfxxω j a b').mono_set hsub_t).symm
      _ = ∑ j : Fin m, ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              HZ a j (s, ω) * HZ b' j (s, ω) ∂timeMeasure :=
          Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b' _ ↦ (hfxxω j a b').mono_set hsub_t).symm
      _ = ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              HZ a j (s, ω) * HZ b' j (s, ω) ∂timeMeasure :=
          (integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b' _ ↦ (hfxxω j a b').mono_set hsub_t).symm
  rw [hsum1, hsum2,
    ← integral_add (f := fun s : ℝ≥0 ↦ F.ft (s : ℝ) (Y s ω))
      (g := fun s : ℝ≥0 ↦ ∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * bZ a (s, ω))
      (hftω.mono_set hsub_t)
      (integrable_finsetSum Finset.univ fun a _ ↦ (hfxω a).mono_set hsub_t),
    ← integral_add
      (f := fun s : ℝ≥0 ↦ F.ft (s : ℝ) (Y s ω) +
        ∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * bZ a (s, ω))
      (g := fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') * HZ a j (s, ω) * HZ b' j (s, ω))
      ((hftω.mono_set hsub_t).add (integrable_finsetSum Finset.univ
        fun a _ ↦ (hfxω a).mono_set hsub_t))
      ((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦ (hfxxω j a b').mono_set hsub_t).const_mul
        (1 / 2 : ℝ))]

private lemma solution_generator_eq_ito_terms
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) :
    let Y := multiItoProcess hW T X₀ bZ HZ
    (fun z : ℝ≥0 × Ω ↦ S.generator F z.1 z.2 (X z.1 z.2)) =ᵐ[(timeMeasureT T).prod μ] fun z ↦
      F.ft (z.1 : ℝ) (Y z.1 z.2) +
        (∑ a : Fin d, F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) * bZ a z) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b') * HZ a j z * HZ b' j z := by
  intro Y
  have hb_prod : ∀ a, ⇑(bZ a) =ᵐ[(timeMeasureT T).prod μ]
      fun z ↦ S.drift z.1 z.2 (X z.1 z.2) a :=
    fun a ↦ ae_eq_of_ae_eq_trim (hX.drift_ae a)
  have hH_prod : ∀ a j, ⇑(HZ a j) =ᵐ[(timeMeasureT T).prod μ]
      fun z ↦ S.diff z.1 z.2 (X z.1 z.2) j a :=
    fun a j ↦ ae_eq_of_ae_eq_trim (hX.diff_ae a j)
  have hXY_prod : (fun z : ℝ≥0 × Ω ↦ X z.1 z.2) =ᵐ[(timeMeasureT T).prod μ]
      fun z ↦ Y z.1 z.2 := by
    have h_swap : (fun p : Ω × ℝ≥0 ↦ X p.2 p.1) =ᵐ[μ.prod (timeMeasureT T)]
        fun p ↦ Y p.2 p.1 := by
      refine (Measure.ae_prod_iff_ae_ae ?_).mpr
        (hX.equation.mono fun ω hω ↦ ae_restrict_of_forall_mem measurableSet_Ioc
          fun s hs ↦ hω s hs.2)
      exact (measurableSet_eq_fun (hX.predictable.mono ℱ.predictable_le_prod).measurable
        ((multiItoProcess_isStronglyPredictable hW T hX₀ bZ HZ).mono
          ℱ.predictable_le_prod).measurable).preimage measurable_swap
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_swap
  have hb_all := ae_all_iff.mpr hb_prod
  have hH_all := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ hH_prod a j
  filter_upwards [hXY_prod, hb_all, hH_all] with z hxy hbz hHz
  rw [NonautonomousMultiSDEData.generator, multiGenerator_eq_coords, hxy]
  have h1 : (∑ a : Fin d, F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) *
        S.drift z.1 z.2 (Y z.1 z.2) a) =
      ∑ a : Fin d, F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) * bZ a z :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hbz a, hxy]
  have h2 : (∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b') *
          S.diff z.1 z.2 (Y z.1 z.2) j a * S.diff z.1 z.2 (Y z.1 z.2) j b') =
      ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b') * HZ a j z * HZ b' j z :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b' _ ↦ by rw [hHz a j, hHz b' j, hxy]
  rw [h1, h2]

private lemma solution_generator_integrable
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) :
    Integrable (fun z : ℝ≥0 × Ω ↦ S.generator F z.1 z.2 (X z.1 z.2))
      ((timeMeasureT T).prod μ) :=
  (ito_generator_terms_integrable hW F hX₀ bZ HZ).1.congr
    (solution_generator_eq_ito_terms hW F hX₀ hX).symm

/-- **Multidimensional Dynkin identity (`4.23`):**
For any strong solution `(X, bZ, HZ)` of `S` on `[0, T]` with `X₀ ∈ L²(μ)`, any
`F : MultiItoSmoothData d`, and any `t ≤ T`,
`𝔼[F(t, X_t)] = 𝔼[F(0, X₀)] + ∫₀ᵗ 𝔼[(L_s F)(s, X_s)] ds`.

Adapted from [mathfin2026calculus]: differs from `WienerForwardEquation` by establishing the
nonautonomous multidimensional generator identity on arbitrary filtered Brownian spaces with `L²`
initial state `X₀`. -/
@[main_result, cite mathfin2026calculus "WienerForwardEquation: scalar Dynkin identity"
  (relation := adapted)]
theorem multi_sde_dynkin
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    Integrable (fun ω ↦ F.f (t : ℝ) (X t ω)) μ ∧
      Integrable (fun z : ℝ≥0 × Ω ↦ S.generator F z.1 z.2 (X z.1 z.2))
        ((timeMeasureT T).prod μ) ∧
      (∫ ω, F.f (t : ℝ) (X t ω) ∂μ) = (∫ ω, F.f 0 (X₀ ω) ∂μ) +
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ ω, S.generator F s ω (X s ω) ∂μ) ∂timeMeasure := by
  have hf_int := solution_f_integrable hW F hX₀_mem hX htT
  have hgen_int := solution_generator_integrable hW F hX₀ hX
  refine ⟨hf_int, hgen_int, ?_⟩
  let Y := multiItoProcess hW T X₀ bZ HZ
  have hIto := multi_ito_formula_expectation_of_memLp hW T F hX₀ hX₀_mem bZ HZ htT
  dsimp only at hIto
  have h_term : (fun ω ↦ F.f (t : ℝ) (X t ω)) =ᵐ[μ] fun ω ↦ F.f (t : ℝ) (Y t ω) :=
    hX.equation.mono fun ω hω ↦ congrArg (F.f (t : ℝ)) (hω t htT)
  have hsub : (timeMeasureT t).prod μ ≤ (timeMeasureT T).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl
  have hterms := ito_generator_terms_integrable hW F hX₀ bZ HZ
  have h_ito_prod := hterms.1.mono_measure hsub
  have h_gen_eq := ae_mono hsub (solution_generator_eq_ito_terms hW F hX₀ hX)
  have h_ito_swap : (∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Y s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω) ∂timeMeasure) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω) ∂timeMeasure) ∂μ) =
      ∫ z : ℝ≥0 × Ω, (F.ft (z.1 : ℝ) (Y z.1 z.2) +
        (∑ a : Fin d, F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) * bZ a z) +
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
          F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b') *
            HZ a j z * HZ b' j z) ∂((timeMeasureT t).prod μ) := by
    rw [integral_congr_ae (hterms.2.mono fun ω hω ↦ hω t htT)]
    exact (integral_prod_symm _ h_ito_prod).symm
  have hf_eq : (∫ ω, F.f (t : ℝ) (X t ω) ∂μ) = ∫ ω, F.f (t : ℝ) (Y t ω) ∂μ :=
    integral_congr_ae h_term
  have hRHS : ∫ z : ℝ≥0 × Ω, S.generator F z.1 z.2 (X z.1 z.2) ∂((timeMeasureT t).prod μ) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ∫ ω, S.generator F s ω (X s ω) ∂μ ∂timeMeasure :=
    integral_prod _ (hgen_int.mono_measure hsub)
  have heq_int := (integral_congr_ae h_gen_eq).trans h_ito_swap.symm
  rw [hRHS] at heq_int
  dsimp only [Y] at hf_eq heq_int
  rw [hf_eq, hIto, ← heq_int]

/-- **Trace form of the multidimensional Dynkin identity (`4.23`).** -/
theorem multi_sde_dynkin_trace
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    (∫ ω, F.f (t : ℝ) (X t ω) ∂μ) = (∫ ω, F.f 0 (X₀ ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ∫ ω,
        (F.ft (s : ℝ) (X s ω) + F.fx (s : ℝ) (X s ω) (S.drift s ω (X s ω)) +
          (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix (s : ℝ) (X s ω) *
            ((Matrix.of fun a j ↦ S.diff s ω (X s ω) j a) *
              (Matrix.of fun a j ↦ S.diff s ω (X s ω) j a)ᵀ))) ∂μ ∂timeMeasure := by
  have hd := (multi_sde_dynkin hW F hX₀ hX₀_mem hX htT).2.2
  refine hd.trans ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact multiGenerator_eq_trace F _ _ (s : ℝ) (X s ω)

/-- **Stopped multidimensional Dynkin identity (`4.23`):**
For any strong solution `(X, bZ, HZ)` on `[0, T]` with `X₀ ∈ L²(μ)`, any `F : MultiItoSmoothData d`,
and any `ℱ`-stopping time `τ : Ω → ℝ≥0` (`IsStop ℱ τ`),
`𝔼[F(T ∧ τ, X_{T ∧ τ})] = 𝔼[F(0, X₀)] + 𝔼[∫₀^{T ∧ τ} (L_s F)(s, X_s) ds]`.

Adapted from [mathfin2026calculus]: differs from `WienerLyapunov` by treating arbitrary bounded
stopping times for nonautonomous `d`-dimensional `m`-noise SDEs via `CommonStopping`. -/
@[main_result, cite mathfin2026calculus "WienerLyapunov: stopped scalar Dynkin identity"
  (relation := adapted)]
theorem multi_sde_dynkin_stopped
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    Integrable (fun ω ↦ F.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω)) μ ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)),
        S.generator F s ω (X s ω) ∂timeMeasure) μ ∧
      (∫ ω, F.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω) ∂μ) = (∫ ω, F.f 0 (X₀ ω) ∂μ) +
        ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)),
          S.generator F s ω (X s ω) ∂timeMeasure) ∂μ := by
  let Y := multiItoProcess hW T X₀ bZ HZ
  let hY_pred : IsStronglyPredictable ℱ Y := multiItoProcess_isStronglyPredictable hW T hX₀ bZ HZ
  have hgen_int := solution_generator_integrable hW F hX₀ hX
  have h_stop_ind_int : Integrable (fun z : ℝ≥0 × Ω ↦
      (stochInterval τ).indicator (fun z ↦ S.generator F z.1 z.2 (X z.1 z.2)) z)
      ((timeMeasureT T).prod μ) :=
    hgen_int.indicator (ℱ.predictable_le_prod _ (measurableSet_stochInterval hτ))
  have h_stop_gen_eq : ∀ ω, (∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)),
        S.generator F s ω (X s ω) ∂timeMeasure) =
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (stochInterval τ).indicator (fun z ↦ S.generator F z.1 z.2 (X z.1 z.2)) (s, ω)
        ∂timeMeasure := by
    intro ω
    have hind : (Set.Ioc (0 : ℝ≥0) (min T (τ ω))).indicator (fun s ↦ S.generator F s ω (X s ω)) =
        (Set.Ioc (0 : ℝ≥0) T).indicator (fun s ↦
          (stochInterval τ).indicator (fun z ↦ S.generator F z.1 z.2 (X z.1 z.2)) (s, ω)) := by
      ext s
      by_cases hT : s ∈ Set.Ioc (0 : ℝ≥0) T
      · by_cases hτs : s ≤ τ ω
        · have hm : s ∈ Set.Ioc (0 : ℝ≥0) (min T (τ ω)) := ⟨hT.1, le_min hT.2 hτs⟩
          have hs_mem : (s, ω) ∈ stochInterval τ := hτs
          simp [Set.indicator_of_mem hm, Set.indicator_of_mem hT, Set.indicator_of_mem hs_mem]
        · have hm : s ∉ Set.Ioc (0 : ℝ≥0) (min T (τ ω)) :=
            fun h ↦ hτs (h.2.trans (min_le_right _ _))
          have hs_mem : (s, ω) ∉ stochInterval τ := hτs
          simp [Set.indicator_of_notMem hm, Set.indicator_of_mem hT, Set.indicator_of_notMem hs_mem]
      · have hm : s ∉ Set.Ioc (0 : ℝ≥0) (min T (τ ω)) :=
          fun h ↦ hT ⟨h.1, h.2.trans (min_le_left _ _)⟩
        simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem hT]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, hind]
  have hint_stop_gen : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)),
      S.generator F s ω (X s ω) ∂timeMeasure) μ := by
    simp_rw [h_stop_gen_eq]
    exact h_stop_ind_int.integral_prod_right
  have h_gen_eq_prod := solution_generator_eq_ito_terms hW F hX₀ hX
  have h_gen_swap : (fun p : Ω × ℝ≥0 ↦ S.generator F p.2 p.1 (X p.2 p.1))
      =ᵐ[μ.prod (timeMeasureT T)] fun p ↦
        F.ft (p.2 : ℝ) (Y p.2 p.1) +
          (∑ a : Fin d, F.fx (p.2 : ℝ) (Y p.2 p.1) (basisVec d a) * bZ a (p.2, p.1)) +
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (p.2 : ℝ) (Y p.2 p.1) (basisVec d a) (basisVec d b') *
              HZ a j (p.2, p.1) * HZ b' j (p.2, p.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_gen_eq_prod
  have h_gen_fub := Measure.ae_ae_of_ae_prod h_gen_swap
  have h_ito := multi_ito_formula hW T F hX₀ bZ HZ
  have hterms := ito_generator_terms_integrable hW F hX₀ bZ HZ
  have h_stop_mart : ∀ j : Fin m,
      (fun ω ↦ itoContinuousMod T (hW.measurable j)
        (multiItoDiffCoeff T ℱ F hY_pred HZ j) (min T (τ ω)) ω) =ᵐ[μ]
      (itoIntegralCLMT (hW.brownian j) T
        (stopKernel T hτ (multiItoDiffCoeff T ℱ F hY_pred HZ j)) : Ω → ℝ) :=
    fun j ↦ (itoIntegralCLMT_stopKernel (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) hτ (multiItoDiffCoeff T ℱ F hY_pred HZ j)).symm
  let M_stop : Ω → ℝ := fun ω ↦ ∑ j : Fin m,
    itoContinuousMod T (hW.measurable j) (multiItoDiffCoeff T ℱ F hY_pred HZ j) (min T (τ ω)) ω
  have hM_int : Integrable M_stop μ := by
    have heq : M_stop =ᵐ[μ] fun ω ↦ ∑ j : Fin m,
        (itoIntegralCLMT (hW.brownian j) T
          (stopKernel T hτ (multiItoDiffCoeff T ℱ F hY_pred HZ j)) : Ω → ℝ) ω :=
      (ae_all_iff.mpr h_stop_mart).mono fun ω hω ↦ Finset.sum_congr rfl fun j _ ↦ hω j
    have hint : Integrable (fun ω ↦ ∑ j : Fin m,
        (itoIntegralCLMT (hW.brownian j) T
          (stopKernel T hτ (multiItoDiffCoeff T ℱ F hY_pred HZ j)) : Ω → ℝ) ω) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memLp _).integrable one_le_two
    exact hint.congr heq.symm
  have hM_exp : ∫ ω, M_stop ω ∂μ = 0 := by
    have heq : M_stop =ᵐ[μ] fun ω ↦ ∑ j : Fin m,
        (itoIntegralCLMT (hW.brownian j) T
          (stopKernel T hτ (multiItoDiffCoeff T ℱ F hY_pred HZ j)) : Ω → ℝ) ω :=
      (ae_all_iff.mpr h_stop_mart).mono fun ω hω ↦ Finset.sum_congr rfl fun j _ ↦ hω j
    rw [integral_congr_ae heq, integral_finsetSum Finset.univ fun j _ ↦
      (Lp.memLp _).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ integral_itoIntegralCLMT (hW.brownian j) T
      (hW.measurable j) _
  have h_path_eq : (fun ω ↦ F.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω)) =ᵐ[μ]
      fun ω ↦ F.f 0 (X₀ ω) +
        (∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)), S.generator F s ω (X s ω) ∂timeMeasure) +
        M_stop ω := by
    filter_upwards [hX.equation, h_ito, hterms.2, h_gen_fub] with ω hωX hωI hωT hωG
    have ht_le : min T (τ ω) ≤ T := min_le_left T (τ ω)
    have h1 := hωI (min T (τ ω)) ht_le
    simp only [NNReal.coe_min] at h1
    rw [hωX (min T (τ ω)) ht_le]
    rw [h1]
    have h_mono : timeMeasure.restrict (Set.Ioc 0 (min T (τ ω))) ≤
        timeMeasure.restrict (Set.Ioc 0 T) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht_le) le_rfl
    have h_int_eq : ∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)), S.generator F s ω (X s ω) ∂timeMeasure =
        ∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)), (F.ft (s : ℝ) (Y s ω) +
          (∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * bZ a (s, ω)) +
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              HZ a j (s, ω) * HZ b' j (s, ω)) ∂timeMeasure :=
      setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_mono h_mono hωG))
    have h_sum_t := hωT (min T (τ ω)) ht_le
    rw [h_int_eq, ← h_sum_t]
    dsimp only [M_stop]
    ring
  have hf0_int := f_initial_integrable F hX₀ hX₀_mem
  have hf_stop_int : Integrable (fun ω ↦ F.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω)) μ :=
    ((hf0_int.add hint_stop_gen).add hM_int).congr h_path_eq.symm
  refine ⟨hf_stop_int, hint_stop_gen, ?_⟩
  rw [integral_congr_ae h_path_eq,
    integral_add (f := fun ω ↦ F.f 0 (X₀ ω) +
      ∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)), S.generator F s ω (X s ω) ∂timeMeasure)
      (g := M_stop) (hf0_int.add hint_stop_gen) hM_int,
    integral_add (f := fun ω ↦ F.f 0 (X₀ ω))
      (g := fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)), S.generator F s ω (X s ω) ∂timeMeasure)
      hf0_int hint_stop_gen, hM_exp, add_zero]

end DynkinFormulas

section LyapunovStability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- **Lyapunov nonincrease (`4.23`):** If `S.generator V ≤ 0` on `[0, T]`, then
`t ↦ 𝔼[V(t, X_t)]` is nonincreasing on `[0, T]`. -/
theorem multi_sde_lyapunov_nonincrease
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (V : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hgen : ∀ s ≤ T, ∀ ω, S.generator V s ω (X s ω) ≤ 0) :
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T →
      (∫ ω, V.f (t : ℝ) (X t ω) ∂μ) ≤ ∫ ω, V.f (s : ℝ) (X s ω) ∂μ := by
  intro s t hst htT
  have hds := multi_sde_dynkin hW V hX₀ hX₀_mem hX (hst.trans htT)
  have hdt := multi_sde_dynkin hW V hX₀ hX₀_mem hX htT
  rw [hdt.2.2, hds.2.2]
  have hgen_prod_s : Integrable (fun z : ℝ≥0 × Ω ↦ S.generator V z.1 z.2 (X z.1 z.2))
      ((timeMeasureT s).prod μ) :=
    hdt.2.1.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (hst.trans htT)) le_rfl) le_rfl)
  have hgen_prod_t : Integrable (fun z : ℝ≥0 × Ω ↦ S.generator V z.1 z.2 (X z.1 z.2))
      ((timeMeasureT t).prod μ) :=
    hdt.2.1.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have h_time_t : IntegrableOn (fun u ↦ ∫ ω, S.generator V u ω (X u ω) ∂μ) (Set.Ioc 0 t)
      timeMeasure := hgen_prod_t.integral_prod_left
  have hIoc_eq : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 s ∪ Set.Ioc s t := by
    ext u
    simp only [Set.mem_Ioc, Set.mem_union]
    exact ⟨fun hu ↦ if hus : u ≤ s then Or.inl ⟨hu.1, hus⟩ else
      Or.inr ⟨lt_of_not_ge hus, hu.2⟩,
      fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans hst⟩) (fun h2 ↦ ⟨zero_le.trans_lt h2.1, h2.2⟩)⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) :=
    Set.disjoint_left.mpr fun u h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have h_split : (∫ u in Set.Ioc (0 : ℝ≥0) t,
        ∫ ω, S.generator V u ω (X u ω) ∂μ ∂timeMeasure) =
      (∫ u in Set.Ioc (0 : ℝ≥0) s, ∫ ω, S.generator V u ω (X u ω) ∂μ ∂timeMeasure) +
        ∫ u in Set.Ioc s t, ∫ ω, S.generator V u ω (X u ω) ∂μ ∂timeMeasure := by
    rw [hIoc_eq, setIntegral_union hdisj measurableSet_Ioc
      (h_time_t.mono_set (Set.Ioc_subset_Ioc_right hst))
      (h_time_t.mono_set fun u hu ↦ ⟨zero_le.trans_lt hu.1, hu.2⟩)]
  change (∫ ω, V.f 0 (X₀ ω) ∂μ) + (∫ u in Set.Ioc (0 : ℝ≥0) t,
      ∫ ω, S.generator V u ω (X u ω) ∂μ ∂timeMeasure) ≤
    (∫ ω, V.f 0 (X₀ ω) ∂μ) + ∫ u in Set.Ioc (0 : ℝ≥0) s,
      ∫ ω, S.generator V u ω (X u ω) ∂μ ∂timeMeasure
  have h_neg : (∫ u in Set.Ioc s t, ∫ ω, S.generator V u ω (X u ω) ∂μ ∂timeMeasure) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun u hu ↦ ?_
    exact integral_nonpos fun ω ↦ hgen u (hu.2.trans htT) ω
  linarith [h_split]

/-- **Stopped Lyapunov expectation inequality (`4.23`):** If `S.generator V ≤ 0` on `[0, T]`,
then `𝔼[V(T ∧ τ, X_{T ∧ τ})] ≤ 𝔼[V(0, X₀)]` for every stopping time `hτ : IsStop ℱ τ`. -/
theorem multi_sde_lyapunov_stopped_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (V : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hgen : ∀ s ≤ T, ∀ ω, S.generator V s ω (X s ω) ≤ 0)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    (∫ ω, V.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω) ∂μ) ≤ ∫ ω, V.f 0 (X₀ ω) ∂μ := by
  have hd := multi_sde_dynkin_stopped hW V hX₀ hX₀_mem hX hτ
  rw [hd.2.2]
  refine add_le_of_nonpos_right (integral_nonpos fun ω ↦ ?_)
  exact setIntegral_nonpos measurableSet_Ioc fun s hs ↦
    hgen s (hs.2.trans (min_le_left T (τ ω))) ω

private lemma setIntegral_timeMeasure_eq_volume' {f : ℝ → ℝ} (t : ℝ≥0) :
    (∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂timeMeasure) = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
  have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
    fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
    ext r; simp
  calc ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂timeMeasure
      = ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ), f s ∂timeMeasure := by rw [hpre]
    _ = ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) :=
        (measurableEmbedding_nnrealCoe.setIntegral_map (s := Set.Ioc (0 : ℝ) (t : ℝ)) f).symm
    _ = ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x := by
        rw [hmap, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]

private lemma integrableOn_volume_of_timeMeasure' {f : ℝ → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn (fun s : ℝ≥0 ↦ f s) (Set.Ioc 0 T) timeMeasure) :
    IntegrableOn f (Set.Ioc (0 : ℝ) (T : ℝ)) volume := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasureT T) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    ext s hs
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs, Measure.restrict_apply hs,
      timeMeasureT, Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
      timeMeasure, measurableEmbedding_nnrealCoe.comap_apply]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨r, ⟨hr, hrT⟩, rfl⟩; exact ⟨hr, hrT.1, hrT.2⟩
    · rintro ⟨hxs, hx0, hxT⟩; exact ⟨⟨x, hx0.le⟩, ⟨hxs, hx0, hxT⟩, rfl⟩
  rw [IntegrableOn, ← hmap, measurableEmbedding_nnrealCoe.integrable_map_iff]
  exact hf

private lemma exp_dynkin_gronwall {T : ℝ} (hT : 0 ≤ T) {c r : ℝ}
    {φ g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioc 0 T) volume)
    (hφ_eq : ∀ u ∈ Set.Icc 0 T, φ u = φ 0 + ∫ s in Set.Ioc 0 u, g s)
    (h_ineq : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), g s ≤ -c * φ s + r) :
    Real.exp (c * T) * φ T - φ 0 ≤ ∫ s in Set.Ioc 0 T, Real.exp (c * s) * r := by
  let S_lt : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  have hS_meas : MeasurableSet S_lt := measurableSet_lt measurable_snd measurable_fst
  let K : ℝ × ℝ → ℝ := fun q ↦ (c * Real.exp (c * q.1)) * g q.2
  have hu_int : Integrable (fun u ↦ c * Real.exp (c * u)) (volume.restrict (Set.Ioc 0 T)) :=
    (Continuous.integrableOn_Ioc (by fun_prop))
  have h_prod_int : Integrable (S_lt.indicator K)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) :=
    (hu_int.mul_prod hg_int).indicator hS_meas
  have h_exp_Ioc_all : ∀ a b : ℝ, a ≤ b →
      ∫ u in Set.Ioc a b, c * Real.exp (c * u) = Real.exp (c * b) - Real.exp (c * a) := by
    intro a b hab
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ by
        simpa [mul_comm] using ((Real.hasDerivAt_exp (c * u)).comp u
          ((hasDerivAt_id u).const_mul c)))
      (Continuous.intervalIntegrable (by fun_prop) a b)
  have h_exp_0T : ∫ u in Set.Ioc 0 T, c * Real.exp (c * u) = Real.exp (c * T) - 1 := by
    simpa only [mul_zero, Real.exp_zero] using h_exp_Ioc_all 0 T hT
  have h_lhs_eq : ∀ u ∈ Set.Ioc 0 T,
      (c * Real.exp (c * u)) * (φ u - φ 0) =
        ∫ s in Set.Ioc 0 T, S_lt.indicator K (u, s) := by
    intro u hu
    have hφu : φ u - φ 0 = ∫ s in Set.Ioo 0 u, g s := by
      rw [hφ_eq u ⟨hu.1.le, hu.2⟩, add_sub_cancel_left]
      exact (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
    rw [hφu, ← integral_const_mul, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioo 0 u
    · have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.le.trans hu.2⟩
      have hm : (u, s) ∈ S_lt := hs.2
      simp [Set.indicator_of_mem hs, Set.indicator_of_mem hsT, Set.indicator_of_mem hm, K]
    · simp only [Set.mem_Ioo, not_and, not_lt] at hs
      have hs_not : s ∉ Set.Ioo 0 u := fun h : s ∈ Set.Ioo 0 u ↦ (hs h.1).not_gt h.2
      by_cases hsT : s ∈ Set.Ioc 0 T
      · have hm : (u, s) ∉ S_lt := fun hlt ↦ (hs hsT.1).not_gt hlt
        rw [Set.indicator_of_mem hsT, Set.indicator_of_notMem hm,
          Set.indicator_of_notMem hs_not]
      · rw [Set.indicator_of_notMem hsT, Set.indicator_of_notMem hs_not]
  have h_rhs_eq : ∀ s ∈ Set.Ioc 0 T,
      g s * (Real.exp (c * T) - Real.exp (c * s)) =
        ∫ u in Set.Ioc 0 T, S_lt.indicator K (u, s) := by
    intro s hs
    have h_exp_Ioc : ∫ u in Set.Ioc s T, c * Real.exp (c * u) =
        Real.exp (c * T) - Real.exp (c * s) := h_exp_Ioc_all s T hs.2
    rw [← h_exp_Ioc, mul_comm (g s), ← integral_mul_const,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioc s T
    · have huT : u ∈ Set.Ioc 0 T := ⟨hs.1.trans hu.1, hu.2⟩
      have hm : (u, s) ∈ S_lt := hu.1
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem huT, Set.indicator_of_mem hm]
    · simp only [Set.mem_Ioc, not_and, not_le] at hu
      have hu_not : u ∉ Set.Ioc s T := fun h : u ∈ Set.Ioc s T ↦ (hu h.1).not_ge h.2
      by_cases huT : u ∈ Set.Ioc 0 T
      · have hm : (u, s) ∉ S_lt := fun hlt ↦ (hu hlt).not_ge huT.2
        rw [Set.indicator_of_mem huT, Set.indicator_of_notMem hm,
          Set.indicator_of_notMem hu_not]
      · rw [Set.indicator_of_notMem huT, Set.indicator_of_notMem hu_not]
  have h_swap : (∫ u in Set.Ioc 0 T, ∫ s in Set.Ioc 0 T, S_lt.indicator K (u, s)) =
      ∫ s in Set.Ioc 0 T, ∫ u in Set.Ioc 0 T, S_lt.indicator K (u, s) :=
    integral_integral_swap h_prod_int
  have hint_lhs_diff : IntegrableOn (fun u ↦ (c * Real.exp (c * u)) * (φ u - φ 0))
      (Set.Ioc 0 T) volume :=
    IntegrableOn.congr_fun h_prod_int.integral_prod_left
      (fun u hu ↦ (h_lhs_eq u hu).symm) measurableSet_Ioc
  have hint_cφ : IntegrableOn (fun u ↦ (c * Real.exp (c * u)) * φ u) (Set.Ioc 0 T) volume := by
    have h_eq : (fun u ↦ (c * Real.exp (c * u)) * φ u) =
        fun u ↦ (c * Real.exp (c * u)) * (φ u - φ 0) + (c * Real.exp (c * u)) * φ 0 := by
      ext u; ring
    rw [h_eq]
    exact hint_lhs_diff.add (hu_int.mul_const (φ 0))
  have hexp_g : IntegrableOn (fun s ↦ Real.exp (c * s) * g s) (Set.Ioc 0 T) volume := by
    have hb : ∀ s ∈ Set.Ioc 0 T, ‖Real.exp (c * s)‖ ≤ Real.exp (|c| * T) := fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by
        calc c * s ≤ |c| * s := mul_le_mul_of_nonneg_right (le_abs_self c) hs.1.le
          _ ≤ |c| * T := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg c))
    exact hg_int.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hb))
  have h_lhs_split : ∫ u in Set.Ioc 0 T, (c * Real.exp (c * u)) * (φ u - φ 0) =
      (∫ u in Set.Ioc 0 T, (c * Real.exp (c * u)) * φ u) - φ 0 * (Real.exp (c * T) - 1) := by
    have h_sub_eq : (fun u ↦ (c * Real.exp (c * u)) * (φ u - φ 0)) =
        fun u ↦ (c * Real.exp (c * u)) * φ u - (c * Real.exp (c * u)) * φ 0 := by
      ext u; ring
    rw [h_sub_eq, integral_sub hint_cφ (hu_int.mul_const (φ 0)), integral_mul_const, h_exp_0T,
      mul_comm (Real.exp (c * T) - 1) (φ 0)]
  have h_rhs_split : ∫ s in Set.Ioc 0 T, g s * (Real.exp (c * T) - Real.exp (c * s)) =
      Real.exp (c * T) * (φ T - φ 0) - ∫ s in Set.Ioc 0 T, Real.exp (c * s) * g s := by
    have h_sub_eq : (fun s ↦ g s * (Real.exp (c * T) - Real.exp (c * s))) =
        fun s ↦ Real.exp (c * T) * g s - Real.exp (c * s) * g s := by
      ext s; ring
    have hφT : ∫ s in Set.Ioc 0 T, g s = φ T - φ 0 := by
      linarith [hφ_eq T ⟨hT, le_rfl⟩]
    rw [h_sub_eq, integral_sub (hg_int.const_mul _) hexp_g, integral_const_mul, hφT]
  have h_exact : Real.exp (c * T) * φ T - φ 0 =
      ∫ s in Set.Ioc 0 T, Real.exp (c * s) * (c * φ s + g s) := by
    have heq_l : ∫ u in Set.Ioc 0 T, (c * Real.exp (c * u)) * (φ u - φ 0) =
        ∫ u in Set.Ioc 0 T, ∫ s in Set.Ioc 0 T, S_lt.indicator K (u, s) :=
      setIntegral_congr_fun measurableSet_Ioc h_lhs_eq
    have heq_r : ∫ s in Set.Ioc 0 T, g s * (Real.exp (c * T) - Real.exp (c * s)) =
        ∫ s in Set.Ioc 0 T, ∫ u in Set.Ioc 0 T, S_lt.indicator K (u, s) :=
      setIntegral_congr_fun measurableSet_Ioc h_rhs_eq
    have h_comb := (heq_l.trans h_swap).trans heq_r.symm
    rw [h_lhs_split, h_rhs_split] at h_comb
    have hint_comb : ∫ s in Set.Ioc 0 T, Real.exp (c * s) * (c * φ s + g s) =
        (∫ s in Set.Ioc 0 T, (c * Real.exp (c * s)) * φ s) +
          ∫ s in Set.Ioc 0 T, Real.exp (c * s) * g s := by
      have heq_fun : (fun s ↦ Real.exp (c * s) * (c * φ s + g s)) =
          fun s ↦ (c * Real.exp (c * s)) * φ s + Real.exp (c * s) * g s := by
        ext s; ring
      rw [heq_fun, integral_add hint_cφ hexp_g]
    rw [hint_comb]
    linarith [h_comb]
  rw [h_exact]
  have hint_l : IntegrableOn (fun s ↦ Real.exp (c * s) * (c * φ s + g s)) (Set.Ioc 0 T) volume := by
    have heq_fun : (fun s ↦ Real.exp (c * s) * (c * φ s + g s)) =
        fun s ↦ (c * Real.exp (c * s)) * φ s + Real.exp (c * s) * g s := by
      ext s; ring
    rw [heq_fun]
    exact hint_cφ.add hexp_g
  have hint_r : IntegrableOn (fun s ↦ Real.exp (c * s) * r) (Set.Ioc 0 T) volume :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (c * s)).integrableOn_Ioc.mul_const r
  refine setIntegral_mono_ae_restrict hint_l hint_r ?_
  filter_upwards [h_ineq] with s hs
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith

private lemma ae_volume_of_ae_timeMeasureT {t : ℝ≥0} {P : ℝ≥0 → Prop}
    (hP : ∀ᵐ s ∂(timeMeasureT t), P s) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))), P (Real.toNNReal s) := by
  obtain ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have h_img_m : MeasurableSet (((↑) : ℝ≥0 → ℝ) '' B) :=
    measurableEmbedding_nnrealCoe.measurableSet_image.mpr hBm
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasureT t) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    ext s hs
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs, Measure.restrict_apply hs,
      timeMeasureT, Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
      timeMeasure, measurableEmbedding_nnrealCoe.comap_apply]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨r, ⟨hr, hrT⟩, rfl⟩; exact ⟨hr, hrT.1, hrT.2⟩
    · rintro ⟨hxs, hx0, hxT⟩; exact ⟨⟨x, hx0.le⟩, ⟨hxs, hx0, hxT⟩, rfl⟩
  have h_vol0 : (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) (((↑) : ℝ≥0 → ℝ) '' B) = 0 := by
    rw [← hmap, Measure.map_apply NNReal.continuous_coe.measurable h_img_m,
      measurableEmbedding_nnrealCoe.injective.preimage_image]
    exact hB0
  have h_not_mem : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))),
      s ∉ ((↑) : ℝ≥0 → ℝ) '' B :=
    ae_iff.mpr (by simpa [Set.image] using h_vol0)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h_not_mem] with s hs hnotB
  by_contra hnotP
  apply hnotB
  refine ⟨Real.toNNReal s, hAB ?_, Real.coe_toNNReal s hs.1.le⟩
  exact hnotP

private lemma lyapunov_exp_decay_raw
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (V : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {c r : ℝ}
    (hgen : ∀ s ≤ T, ∀ ω, S.generator V s ω (X s ω) ≤ -c * V.f (s : ℝ) (X s ω) + r)
    {t : ℝ≥0} (htT : t ≤ T) :
    Real.exp (c * t) * (∫ ω, V.f (t : ℝ) (X t ω) ∂μ) - (∫ ω, V.f 0 (X₀ ω) ∂μ) ≤
      ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (c * s) * r := by
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, V.f (Real.toNNReal s : ℝ) (X (Real.toNNReal s) ω) ∂μ
  let g : ℝ → ℝ := fun s ↦ ∫ ω, S.generator V (Real.toNNReal s) ω (X (Real.toNNReal s) ω) ∂μ
  have hgen_t : Integrable (fun z : ℝ≥0 × Ω ↦ S.generator V z.1 z.2 (X z.1 z.2))
      ((timeMeasureT t).prod μ) :=
    (multi_sde_dynkin hW V hX₀ hX₀_mem hX htT).2.1.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have hg_tm : IntegrableOn (fun s : ℝ≥0 ↦ g s) (Set.Ioc 0 t) timeMeasure :=
    IntegrableOn.congr_fun hgen_t.integral_prod_left
      (fun s _ ↦ by simp only [g, Real.toNNReal_coe]) measurableSet_Ioc
  have hφ0 : φ 0 = ∫ ω, V.f 0 (X₀ ω) ∂μ := by
    have h0eq : X 0 =ᵐ[μ] X₀ := hX.equation.mono fun ω hω ↦ by
      simpa [multiItoProcess, multiDriftProcess_zero, multiItoIntegralAt_zero] using hω 0 zero_le
    simp only [φ, Real.toNNReal_zero, NNReal.coe_zero]
    exact integral_congr_ae (h0eq.mono fun ω hω ↦ congrArg (V.f 0) hω)
  have hφ_eq : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), φ u = φ 0 + ∫ s in Set.Ioc 0 u, g s := by
    intro u hu
    let u' : ℝ≥0 := ⟨u, hu.1⟩
    have huT : u' ≤ T := hu.2.trans htT
    have hd := (multi_sde_dynkin hW V hX₀ hX₀_mem hX huT).2.2
    have h_int_g : (∫ s in Set.Ioc (0 : ℝ≥0) u',
          ∫ ω, S.generator V s ω (X s ω) ∂μ ∂timeMeasure) =
        ∫ s in Set.Ioc 0 u, g s := by
      change (∫ s in Set.Ioc (0 : ℝ≥0) u', ∫ ω, S.generator V s ω (X s ω) ∂μ ∂timeMeasure) =
        ∫ s in Set.Ioc (0 : ℝ) (u' : ℝ), g s
      rw [← setIntegral_timeMeasure_eq_volume' (f := g) u']
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [g]
    have hφ_u : φ u = ∫ ω, V.f (u' : ℝ) (X u' ω) ∂μ := by
      have h_u : Real.toNNReal u = u' := Real.toNNReal_of_nonneg hu.1
      dsimp only [φ]
      simp_rw [h_u]
    rw [hφ_u, hd, ← hφ0, h_int_g]
  have h_ae_int : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))),
      Integrable (fun ω ↦ S.generator V (Real.toNNReal s) ω (X (Real.toNNReal s) ω)) μ :=
    ae_volume_of_ae_timeMeasureT hgen_t.prod_right_ae
  have h_ineq : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))), g s ≤ -c * φ s + r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae_int] with s hs hs_int
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans htT)
    have hf_int := solution_f_integrable hW V hX₀_mem hX hsT
    have h_rhs_int : Integrable
        (fun ω ↦ -c * V.f (Real.toNNReal s : ℝ) (X (Real.toNNReal s) ω) + r) μ :=
      (hf_int.const_mul (-c)).add (integrable_const r)
    have h_int_le := integral_mono hs_int h_rhs_int (fun ω ↦ hgen (Real.toNNReal s) hsT ω)
    rw [integral_add (hf_int.const_mul (-c)) (integrable_const r), integral_const_mul,
      integral_const, smul_eq_mul, show μ.real Set.univ = 1 by simp [Measure.real]] at h_int_le
    simpa [g, φ] using h_int_le
  have hgr := exp_dynkin_gronwall t.coe_nonneg (integrableOn_volume_of_timeMeasure' hg_tm)
    hφ_eq h_ineq
  have hφ_t : φ (t : ℝ) = ∫ ω, V.f (t : ℝ) (X t ω) ∂μ := by
    dsimp only [φ]
    rw [Real.toNNReal_coe]
  rw [hφ_t, hφ0] at hgr
  exact hgr

/-- **Homogeneous exponential Lyapunov decay under `L_t V ≤ -c V` (`4.23`):**
For any `c : ℝ`, if `S.generator V s ω (X s ω) ≤ -c * V.f s (X s ω)` for all `s ≤ T` and `ω`,
then `𝔼[V(t, X_t)] ≤ exp(-c * t) * 𝔼[V(0, X₀)]` for all `t ≤ T`. -/
theorem multi_sde_lyapunov_exp_decay_homogeneous
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (V : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) (c : ℝ)
    (hgen : ∀ s ≤ T, ∀ ω, S.generator V s ω (X s ω) ≤ -c * V.f (s : ℝ) (X s ω)) :
    ∀ t ≤ T, (∫ ω, V.f (t : ℝ) (X t ω) ∂μ) ≤
      Real.exp (-c * t) * (∫ ω, V.f 0 (X₀ ω) ∂μ) := by
  intro t htT
  have hraw := lyapunov_exp_decay_raw hW V hX₀ hX₀_mem hX (c := c) (r := 0)
    (fun s hs ω ↦ by simpa using hgen s hs ω) htT
  simp only [mul_zero, integral_zero] at hraw
  have hle : Real.exp (c * t) * (∫ ω, V.f (t : ℝ) (X t ω) ∂μ) ≤ ∫ ω, V.f 0 (X₀ ω) ∂μ := by
    linarith
  calc ∫ ω, V.f (t : ℝ) (X t ω) ∂μ
      = Real.exp (-c * t) * (Real.exp (c * t) * ∫ ω, V.f (t : ℝ) (X t ω) ∂μ) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
    _ ≤ Real.exp (-c * t) * ∫ ω, V.f 0 (X₀ ω) ∂μ :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **Exponential Lyapunov decay under `L_t V ≤ -c V + r` (`4.23`):**
For `c > 0` and `r : ℝ`, if `S.generator V s ω (X s ω) ≤ -c * V.f s (X s ω) + r` for all
`s ≤ T` and `ω`, then
`𝔼[V(t, X_t)] ≤ exp(-c * t) * 𝔼[V(0, X₀)] + (r / c) * (1 - exp(-c * t))` for all `t ≤ T`.

Adapted from [mathfin2026calculus]: differs from `WienerLyapunov` by deriving quantitative
exponential decay for time-dependent multidimensional Lyapunov functions via Dynkin's identity. -/
@[main_result, cite mathfin2026calculus "WienerLyapunov: scalar Lyapunov stability"
  (relation := adapted)]
theorem multi_sde_lyapunov_exp_decay
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (V : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {c r : ℝ} (hc : 0 < c)
    (hgen : ∀ s ≤ T, ∀ ω, S.generator V s ω (X s ω) ≤ -c * V.f (s : ℝ) (X s ω) + r) :
    ∀ t ≤ T, (∫ ω, V.f (t : ℝ) (X t ω) ∂μ) ≤
      Real.exp (-c * t) * (∫ ω, V.f 0 (X₀ ω) ∂μ) + (r / c) * (1 - Real.exp (-c * t)) := by
  intro t htT
  have hraw := lyapunov_exp_decay_raw hW V hX₀ hX₀_mem hX (c := c) (r := r) hgen htT
  have hr_int : (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (c * s) * r) =
      (r / c) * (Real.exp (c * t) - 1) := by
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    have hd : ∀ s ∈ Set.uIcc 0 (t : ℝ),
        HasDerivAt (fun u ↦ (r / c) * Real.exp (c * u)) (Real.exp (c * s) * r) s := by
      intro s _
      have h1 := ((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)).const_mul
        (r / c)
      refine h1.congr_deriv ?_
      field_simp [hc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [hr_int] at hraw
  have hle : Real.exp (c * t) * (∫ ω, V.f (t : ℝ) (X t ω) ∂μ) ≤
      (∫ ω, V.f 0 (X₀ ω) ∂μ) + (r / c) * (Real.exp (c * t) - 1) := by linarith
  calc ∫ ω, V.f (t : ℝ) (X t ω) ∂μ
      = Real.exp (-c * t) * (Real.exp (c * t) * ∫ ω, V.f (t : ℝ) (X t ω) ∂μ) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-c * t) * ((∫ ω, V.f 0 (X₀ ω) ∂μ) + (r / c) * (Real.exp (c * t) - 1)) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-c * t) * (∫ ω, V.f 0 (X₀ ω) ∂μ) + (r / c) * (1 - Real.exp (-c * t)) := by
          have hexp : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
          linear_combination (r / c) * hexp

/-- **Lyapunov exit probability bound (`4.23`):**
For a nonnegative Lyapunov function `V` with `S.generator V ≤ 0` on `[0, T]`, any stopping time
`hτ : IsStop ℱ τ`, and threshold `a > 0`,
`μ.real {ω | τ ω ≤ T ∧ a ≤ V(τ ω, X_{τ ω})} ≤ 𝔼[V(0, X₀)] / a`. -/
theorem multi_sde_lyapunov_exit_prob
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (V : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hV_nn : ∀ s ≤ T, ∀ x, 0 ≤ V.f (s : ℝ) x)
    (hgen : ∀ s ≤ T, ∀ ω, S.generator V s ω (X s ω) ≤ 0)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | τ ω ≤ T ∧ a ≤ V.f (τ ω : ℝ) (X (τ ω) ω)} ≤
      (∫ ω, V.f 0 (X₀ ω) ∂μ) / a := by
  have hd := multi_sde_dynkin_stopped hW V hX₀ hX₀_mem hX hτ
  have hstop_le := multi_sde_lyapunov_stopped_le hW V hX₀ hX₀_mem hX hgen hτ
  let f_stop : Ω → ℝ := fun ω ↦ V.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω)
  have hf_nn : ∀ ω, 0 ≤ f_stop ω := fun ω ↦ hV_nn (min T (τ ω)) (min_le_left T (τ ω)) _
  have hsub : {ω | τ ω ≤ T ∧ a ≤ V.f (τ ω : ℝ) (X (τ ω) ω)} ⊆ {ω | a ≤ f_stop ω} := by
    intro ω ⟨hτT, haV⟩
    change a ≤ V.f (min (T : ℝ) (τ ω : ℝ)) (X (min T (τ ω)) ω)
    rw [min_eq_right (NNReal.coe_le_coe.mpr hτT), min_eq_right hτT]
    exact haV
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nn) hd.1 a
  have hmeas_le : a * μ.real {ω | τ ω ≤ T ∧ a ≤ V.f (τ ω : ℝ) (X (τ ω) ω)} ≤
      a * μ.real {ω | a ≤ f_stop ω} :=
    mul_le_mul_of_nonneg_left (measureReal_mono hsub) ha.le
  rw [le_div_iff₀ ha, mul_comm]
  exact hmeas_le.trans (hmarkov.trans hstop_le)

end LyapunovStability

section FokkerPlanck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Marginal pushforward law `t ↦ (X_t)_# μ` on `MultiState d`. -/
def multiProcessLaw (μ : Measure Ω) (X : ℝ≥0 → Ω → MultiState d) (t : ℝ≥0) :
    Measure (MultiState d) :=
  μ.map (X t)

lemma multiProcessLaw_isProbabilityMeasure {X : ℝ≥0 → Ω → MultiState d}
    (hX : IsStronglyPredictable ℱ X) (t : ℝ≥0) :
    IsProbabilityMeasure (multiProcessLaw μ X t) :=
  ⟨by
    have hm : AEMeasurable (X t) μ := ((hX.stronglyAdapted t).mono (ℱ.le t)).measurable.aemeasurable
    rw [multiProcessLaw, Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- General weak forward identity for multidimensional nonautonomous SDEs (`4.24`):
for any strong solution `(X, bZ, HZ)` with `X₀ ∈ L²(μ)`, the pushforward marginal laws
`ν t = (X_t)_# μ` satisfy `𝔼_ν_t[F(t,·)] = 𝔼_μ₀[F(0,·)] + ∫₀ᵗ 𝔼[(L_s F)(s, X_s)] ds`. -/
theorem multi_sde_weak_fokker_planck_general
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    Integrable (F.f (t : ℝ)) (multiProcessLaw μ X t) ∧
      (∫ x, F.f (t : ℝ) x ∂(multiProcessLaw μ X t)) =
        (∫ x, F.f 0 x ∂(μ.map X₀)) +
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, S.generator F s ω (X s ω) ∂μ) ∂timeMeasure := by
  have hd := multi_sde_dynkin hW F hX₀ hX₀_mem hX htT
  have hm_t : AEMeasurable (X t) μ :=
    ((hX.predictable.stronglyAdapted t).mono (ℱ.le t)).measurable.aemeasurable
  have hm_0 : AEMeasurable X₀ μ := (hX₀.mono (ℱ.le 0)).measurable.aemeasurable
  have hF_t : AEStronglyMeasurable (F.f (t : ℝ)) (multiProcessLaw μ X t) :=
    (F.continuous_f.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_0 : AEStronglyMeasurable (F.f 0) (μ.map X₀) :=
    (F.continuous_f.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine ⟨(integrable_map_measure hF_t hm_t).mpr hd.1, ?_⟩
  rw [multiProcessLaw, integral_map hm_t hF_t, integral_map hm_0 hF_0]
  exact hd.2.2

/-- Weak solution certificate for the multidimensional Kolmogorov forward / Fokker–Planck PDE
`∂_t ν_t = L_t^* ν_t` associated with deterministic time-dependent drift `b(t, x)` and diffusion
`σ(t, x)` starting from general initial law `μ₀`. -/
structure IsMultiForwardLaw (T : ℝ≥0) (b : ℝ → MultiState d → MultiState d)
    (σ : ℝ → MultiState d → Fin m → MultiState d) (μ₀ : Measure (MultiState d))
    (ν : ℝ≥0 → Measure (MultiState d)) : Prop where
  /-- Each marginal law on `[0, T]` is a probability measure. -/
  probability : ∀ t ≤ T, IsProbabilityMeasure (ν t)
  /-- Initial law equals `μ₀`. -/
  initial : ν 0 = μ₀
  /-- Weak forward PDE for every smooth test function `F : MultiItoSmoothData d`. -/
  test_function : ∀ F : MultiItoSmoothData d,
    (∀ᵐ (s : ℝ≥0) ∂(timeMeasureT T), Integrable (fun x ↦ multiGenerator F (b (s : ℝ) x)
        (σ (s : ℝ) x) (s : ℝ) x) (ν s)) ∧
      (∀ t ≤ T, Integrable (F.f (t : ℝ)) (ν t) ∧
        (∫ x, F.f (t : ℝ) x ∂(ν t)) = (∫ x, F.f 0 x ∂μ₀) +
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            (∫ x, multiGenerator F (b (s : ℝ) x) (σ (s : ℝ) x) (s : ℝ) x ∂(ν s)) ∂timeMeasure)

/-- **Multidimensional weak Fokker–Planck / Kolmogorov forward equation (`4.24`):**
For any deterministic continuous time-dependent Lipschitz coefficients `(b, σ)` and any strong
solution `(X, bZ, HZ)` starting from `X₀ ∈ L²(μ)` with initial law `μ₀ = (X₀)_# μ`, the
pushforward marginal laws `t ↦ (X_t)_# μ` satisfy `IsMultiForwardLaw`.

Adapted from [mathfin2026calculus]: differs from `WienerForwardEquation` by proving the
nonautonomous `d`-dimensional `m`-noise weak Fokker–Planck PDE from general `L²` initial law. -/
@[main_result, cite mathfin2026calculus "WienerForwardEquation: scalar weak forward equation"
  (relation := adapted)]
theorem multi_sde_weak_fokker_planck
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (hb_cont : Continuous (fun p : ℝ × MultiState d ↦ b p.1 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : ℝ × MultiState d ↦ σ p.1 p.2 j))
    {Lb Lσ : ℝ≥0} (hb_lip : ∀ t, LipschitzWith Lb (b t))
    (hσ_lip : ∀ t j, LipschitzWith Lσ (fun x ↦ σ t x j))
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T
      (NonautonomousMultiSDEData.ofDeterministic b σ hb_cont hσ_cont hb_lip hσ_lip) X₀ X bZ HZ) :
    IsMultiForwardLaw T b σ (μ.map X₀) (multiProcessLaw μ X) := by
  let S := NonautonomousMultiSDEData.ofDeterministic (ℱ := ℱ) (μ := μ) b σ hb_cont hσ_cont
    hb_lip hσ_lip
  refine ⟨fun t _ ↦ multiProcessLaw_isProbabilityMeasure hX.predictable t, ?_, fun F ↦ ?_⟩
  · have h0eq : X 0 =ᵐ[μ] X₀ := hX.equation.mono fun ω hω ↦ by
      simpa [multiItoProcess, multiDriftProcess_zero, multiItoIntegralAt_zero] using hω 0 zero_le
    exact Measure.map_congr h0eq
  · have hgen_T : Integrable (fun z : ℝ≥0 × Ω ↦ S.generator F z.1 z.2 (X z.1 z.2))
        ((timeMeasureT T).prod μ) :=
      solution_generator_integrable hW F hX₀ hX
    have hcont_gen : ∀ s : ℝ≥0, Continuous (fun x : MultiState d ↦
        multiGenerator F (b (s : ℝ) x) (σ (s : ℝ) x) (s : ℝ) x) := by
      intro s
      have heq : (fun x : MultiState d ↦ multiGenerator F (b (s : ℝ) x) (σ (s : ℝ) x) (s : ℝ) x) =
          fun x ↦ F.ft (s : ℝ) x +
            (∑ a : Fin d, F.fx (s : ℝ) x (basisVec d a) * b (s : ℝ) x a) +
            (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
              F.fxx (s : ℝ) x (basisVec d a) (basisVec d b') *
                σ (s : ℝ) x j a * σ (s : ℝ) x j b' := by
        ext x; exact multiGenerator_eq_coords F _ _ (s : ℝ) x
      rw [heq]
      have hc_ft : Continuous (fun x : MultiState d ↦ F.ft (s : ℝ) x) :=
        F.continuous_ft.comp (continuous_const.prodMk continuous_id)
      have hc_fx : ∀ a : Fin d, Continuous (fun x : MultiState d ↦ F.fx (s : ℝ) x (basisVec d a)) :=
        fun a ↦ ((ContinuousLinearMap.apply ℝ ℝ (basisVec d a)).continuous.comp
          F.continuous_fx).comp (continuous_const.prodMk continuous_id)
      have hc_b : ∀ a : Fin d, Continuous (fun x : MultiState d ↦ b (s : ℝ) x a) :=
        fun a ↦ (EuclideanSpace.proj a).continuous.comp
          (hb_cont.comp (continuous_const.prodMk continuous_id))
      have hc_fxx : ∀ a b' : Fin d, Continuous (fun x : MultiState d ↦
          F.fxx (s : ℝ) x (basisVec d a) (basisVec d b')) := fun a b' ↦
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec d b')).continuous.comp
          ((ContinuousLinearMap.apply ℝ (MultiState d →L[ℝ] ℝ) (basisVec d a)).continuous.comp
            F.continuous_fxx)).comp (continuous_const.prodMk continuous_id)
      have hc_σ : ∀ (j : Fin m) (a : Fin d), Continuous (fun x : MultiState d ↦ σ (s : ℝ) x j a) :=
        fun j a ↦ (EuclideanSpace.proj a).continuous.comp
          ((hσ_cont j).comp (continuous_const.prodMk continuous_id))
      exact (hc_ft.add (continuous_finsetSum Finset.univ fun a _ ↦
          (hc_fx a).mul (hc_b a))).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_finsetSum Finset.univ fun a _ ↦
            continuous_finsetSum Finset.univ fun b' _ ↦
              ((hc_fxx a b').mul (hc_σ j a)).mul (hc_σ j b')))
    refine ⟨?_, fun t htT ↦ ?_⟩
    · filter_upwards [hgen_T.prod_right_ae] with s hs
      have hm_s : AEMeasurable (X s) μ :=
        ((hX.predictable.stronglyAdapted s).mono (ℱ.le s)).measurable.aemeasurable
      exact (integrable_map_measure (hcont_gen s).aestronglyMeasurable hm_s).mpr hs
    · have hfp := multi_sde_weak_fokker_planck_general hW F hX₀ hX₀_mem hX htT
      refine ⟨hfp.1, hfp.2.trans ?_⟩
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hm_s : AEMeasurable (X s) μ :=
        ((hX.predictable.stronglyAdapted s).mono (ℱ.le s)).measurable.aemeasurable
      exact (integral_map hm_s (hcont_gen s).aestronglyMeasurable).symm

/-- **Trace form of the multidimensional weak Fokker–Planck equation (`4.24`).** -/
theorem multi_sde_weak_fokker_planck_trace
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (hb_cont : Continuous (fun p : ℝ × MultiState d ↦ b p.1 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : ℝ × MultiState d ↦ σ p.1 p.2 j))
    {Lb Lσ : ℝ≥0} (hb_lip : ∀ t, LipschitzWith Lb (b t))
    (hσ_lip : ∀ t j, LipschitzWith Lσ (fun x ↦ σ t x j))
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T
      (NonautonomousMultiSDEData.ofDeterministic b σ hb_cont hσ_cont hb_lip hσ_lip) X₀ X bZ HZ)
    (F : MultiItoSmoothData d) {t : ℝ≥0} (htT : t ≤ T) :
    (∫ x, F.f (t : ℝ) x ∂(multiProcessLaw μ X t)) =
      (∫ x, F.f 0 x ∂(μ.map X₀)) +
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x, (F.ft (s : ℝ) x + F.fx (s : ℝ) x (b (s : ℝ) x) +
            (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix (s : ℝ) x *
              ((Matrix.of fun a j ↦ σ (s : ℝ) x j a) *
                (Matrix.of fun a j ↦ σ (s : ℝ) x j a)ᵀ)))
            ∂(multiProcessLaw μ X s)) ∂timeMeasure := by
  have hfp := ((multi_sde_weak_fokker_planck hW T b σ hb_cont hσ_cont hb_lip hσ_lip hX₀ hX₀_mem
    hX).test_function F).2 t htT |>.2
  refine hfp.trans ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact multiGenerator_eq_trace F _ _ (s : ℝ) x

end FokkerPlanck

end OptimizationDynamics.Probability.Multidim

