/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.LangevinDiffusion
public import OptimizationDynamics.Dynamics.Langevin
public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoTriangle
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling
import OptimizationDynamics.Probability.MarkovMarginal

/-!
# Euler–Maruyama discretization and Wasserstein-2 bias for Langevin sampling

We construct the unadjusted Langevin algorithm (ULA) Markov transition kernel
`ulaKernel m s h` directly from `OptimizationDynamics.langevinStep` driven by
independent standard normal increments `gaussianReal 0 1` on the quadratic potential
`GaussianSampling.potential m s`.

For `0 < h < 2 * s²`, we construct the exact invariant Gaussian measure
`ulaInvariant m s h`, prove geometric `W₂` convergence of the ULA trajectory marginals
toward `ulaInvariant m s h`, compute the exact `W₂²` discretization bias between
`ulaInvariant m s h` and the continuous-time invariant Gibbs measure
`GaussianSampling.gibbs m s`, prove an `O(h)` `W₂` bias upper bound for `0 < h ≤ s²`
(vanishing as `h → 0⁺`) alongside a strict positive bias lower bound at fixed `h > 0`,
and derive nonasymptotic `n`-step `W₂` bounds against both `gibbs m s` and the
continuous-time Langevin marginal `langevinKernel m s (n * h) x₀`.

No invariant measure, ergodicity assumption, or continuous-time limit is supplied.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Function Set Filter
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.Transport.Langevin

/-- Gradient `∇U(x) = (x - m) / s²` of the quadratic potential `GaussianSampling.potential m s`,
matching `langevinDrift m s x`. -/
def langevinGrad (m : ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  langevinDrift m s x

theorem langevinGrad_eq (m : ℝ) (s : ℝ≥0) (x : ℝ) :
    langevinGrad m s x = (x - m) / (s : ℝ) ^ 2 := rfl

/-- `langevinGrad m s` is the exact derivative of `GaussianSampling.potential m s`. -/
@[folklore]
theorem hasDerivAt_potential_eq_grad (m : ℝ) (s : ℝ≥0) (x : ℝ) :
    HasDerivAt (GaussianSampling.potential m s) (langevinGrad m s x) x :=
  hasDerivAt_potential m s x

/-- Discrete-time ULA Markov kernel built directly from `OptimizationDynamics.langevinStep`
and independent standard normal increments `gaussianReal 0 1`. -/
def ulaKernel (m : ℝ) (s h : ℝ≥0) : Kernel ℝ ℝ :=
  randomMap (gaussianReal 0 1).toProbabilityMeasure
    (fun p : ℝ × ℝ ↦ OptimizationDynamics.langevinStep (h : ℝ) (langevinGrad m s) p.1 p.2)

/-- Measurability of the single-step ULA map `(x, ξ) ↦ langevinStep h (langevinGrad m s) x ξ`. -/
@[folklore]
theorem measurable_ulaStep (m : ℝ) (s h : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ ↦
      OptimizationDynamics.langevinStep (h : ℝ) (langevinGrad m s) p.1 p.2) := by
  unfold OptimizationDynamics.langevinStep gradientStep langevinGrad langevinDrift
  fun_prop

/-- Every ULA transition kernel is a Markov probability kernel. -/
@[folklore]
instance isMarkovKernel_ulaKernel (m : ℝ) (s h : ℝ≥0) : IsMarkovKernel (ulaKernel m s h) :=
  isMarkovKernel_randomMap _ (measurable_ulaStep m s h)

/-- Rewriting `ulaKernel` as affine drift plus fresh Gaussian noise of variance `2 * h`. -/
theorem ulaKernel_eq_affine_noise (m : ℝ) (s h : ℝ≥0) :
    let r : ℝ := 1 - (h : ℝ) / (s : ℝ) ^ 2
    ulaKernel m s h =
      randomMap (gaussianReal 0 (2 * h)).toProbabilityMeasure
        (fun p : ℝ × ℝ ↦ Transport.Gaussian.affine r (m - r * m) p.1 + p.2) := by
  intro r
  refine Kernel.ext fun x ↦ ?_
  rw [ulaKernel, randomMap_apply _ (measurable_ulaStep m s h),
    randomMap_apply _ (by unfold Transport.Gaussian.affine; fun_prop),
    Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  have hcomp :
      (fun ξ : ℝ ↦ OptimizationDynamics.langevinStep (h : ℝ) (langevinGrad m s) x ξ) =
        (fun y : ℝ ↦ Transport.Gaussian.affine r (m - r * m) x + y) ∘
          (fun ξ : ℝ ↦ Real.sqrt (2 * (h : ℝ)) * ξ) := by
    funext ξ
    simp only [Function.comp_def, OptimizationDynamics.langevinStep, gradientStep,
      langevinGrad_eq, Transport.Gaussian.affine, r, smul_eq_mul]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul]
  congr 2
  · simp
  · apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * h), NNReal.coe_mul, NNReal.coe_ofNat]

/-- Exact Gaussian pushforward under one ULA step from any Gaussian law. -/
@[folklore]
theorem ulaKernel_gaussian_comp (m a : ℝ) (s h v : ℝ≥0) :
    let r : ℝ := 1 - (h : ℝ) / (s : ℝ) ^ 2
    ulaKernel m s h ∘ₘ gaussianReal a v =
      gaussianReal (m + r * (a - m)) (NNReal.mk (r ^ 2) (sq_nonneg r) * v + 2 * h) := by
  intro r
  rw [ulaKernel_eq_affine_noise m s h, GaussianSampling.gaussian_affine_noise_comp]
  congr 1
  ring

/-- Evaluating `ulaKernel m s h` at a point `x` produces `N(m + (1 - h/s²)(x - m), 2h)`. -/
@[folklore]
theorem ulaKernel_apply (m : ℝ) (s h : ℝ≥0) (x : ℝ) :
    ulaKernel m s h x =
      gaussianReal (m + (1 - (h : ℝ) / (s : ℝ) ^ 2) * (x - m)) (2 * h) := by
  rw [ulaKernel, randomMap_apply _ (measurable_ulaStep m s h), Measure.coe_toProbabilityMeasure]
  have hcomp :
      (fun ξ : ℝ ↦ OptimizationDynamics.langevinStep (h : ℝ) (langevinGrad m s) x ξ) =
        (fun y : ℝ ↦ (m + (1 - (h : ℝ) / (s : ℝ) ^ 2) * (x - m)) + y) ∘
          (fun ξ : ℝ ↦ Real.sqrt (2 * (h : ℝ)) * ξ) := by
    funext ξ
    simp only [Function.comp_def, OptimizationDynamics.langevinStep, gradientStep,
      langevinGrad_eq, smul_eq_mul]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · simp
  · apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * h)]
    simp [mul_comm]

/-- Variance `s² / (1 - h / (2s²))` of the exact invariant Gaussian measure of ULA. -/
def ulaVar (s h : ℝ≥0) : ℝ≥0 :=
  s ^ 2 / Real.toNNReal (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2))

/-- Standard deviation `√(ulaVar s h)` of the ULA invariant Gaussian measure. -/
def ulaStd (s h : ℝ≥0) : ℝ≥0 :=
  NNReal.sqrt (ulaVar s h)

/-- Exact invariant Gaussian measure of the ULA Markov chain for `0 < h < 2s²`. -/
def ulaInvariant (m : ℝ) (s h : ℝ≥0) : Measure ℝ :=
  gaussianReal m (ulaVar s h)

instance isProbabilityMeasure_ulaInvariant (m : ℝ) (s h : ℝ≥0) :
    IsProbabilityMeasure (ulaInvariant m s h) := by
  unfold ulaInvariant
  infer_instance

theorem ulaVar_pos {s h : ℝ≥0} (hs : s ≠ 0) (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) :
    0 < ulaVar s h := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hden : 0 < 1 - (h : ℝ) / (2 * (s : ℝ) ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hh
  unfold ulaVar
  exact div_pos (pow_pos (pos_iff_ne_zero.mpr hs) 2) (Real.toNNReal_pos.mpr hden)

theorem ulaStd_ne_zero {s h : ℝ≥0} (hs : s ≠ 0) (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) :
    ulaStd s h ≠ 0 := by
  unfold ulaStd
  exact (NNReal.sqrt_pos.mpr (ulaVar_pos hs hh)).ne'

theorem ulaStd_sq (s h : ℝ≥0) : ulaStd s h ^ 2 = ulaVar s h := by
  unfold ulaStd
  exact NNReal.sq_sqrt _

theorem coe_ulaVar {s h : ℝ≥0} (hs : s ≠ 0) (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) :
    (ulaVar s h : ℝ) = (s : ℝ) ^ 2 / (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hden : 0 ≤ 1 - (h : ℝ) / (2 * (s : ℝ) ^ 2) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hh.le)
  unfold ulaVar
  rw [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal _ hden]

theorem coe_ulaStd {s h : ℝ≥0} (hs : s ≠ 0) (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) :
    (ulaStd s h : ℝ) = (s : ℝ) / Real.sqrt (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) := by
  have hsq : (ulaStd s h : ℝ) ^ 2 = (ulaVar s h : ℝ) := by exact_mod_cast ulaStd_sq s h
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hden : 0 < 1 - (h : ℝ) / (2 * (s : ℝ) ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hh
  rw [← Real.sqrt_sq (ulaStd s h).coe_nonneg, hsq, coe_ulaVar hs hh,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hspos.le]

/-- **Invariant Gaussian measure for discrete-time ULA (`23.19`).**
For any step size `h < 2s²`, `ulaInvariant m s h = N(m, s² / (1 - h/(2s²)))` is
strictly invariant under `ulaKernel m s h`. -/
@[main_result, folklore]
theorem ulaKernel_invariant (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0) (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) :
    (ulaKernel m s h).Invariant (ulaInvariant m s h) := by
  change ulaKernel m s h ∘ₘ gaussianReal m (ulaVar s h) = gaussianReal m (ulaVar s h)
  rw [ulaKernel_gaussian_comp]
  simp only [sub_self, mul_zero, add_zero]
  congr 1
  apply NNReal.coe_injective
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hden : 1 - (h : ℝ) / (2 * (s : ℝ) ^ 2) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, div_lt_one (by positivity)]
    exact hh
  have hs2 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hspos.ne'
  have hden2 : 2 * (s : ℝ) ^ 2 - (h : ℝ) ≠ 0 := by linarith
  have hden3 : (s : ℝ) ^ 2 * 2 - (h : ℝ) ≠ 0 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_ofNat,
    coe_ulaVar hs hh]
  field_simp
  ring

/-- Canonical infinite Markov trajectory measure of ULA from initial measure `μ`. -/
def ulaTrajectory (m : ℝ) (s h : ℝ≥0) (μ : Measure ℝ) :
    Measure (ℕ → ℝ) :=
  markovTrajectoryMeasure (ulaKernel m s h) μ

/-- Marginal law of ULA at discrete step `n`. -/
def ulaMarginal (m : ℝ) (s h : ℝ≥0) (μ : Measure ℝ) (n : ℕ) :
    Measure ℝ :=
  (ulaTrajectory m s h μ).map (fun ω ↦ ω n)

instance isProbabilityMeasure_ulaMarginal (m : ℝ) (s h : ℝ≥0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (ulaMarginal m s h μ n) := by
  unfold ulaMarginal ulaTrajectory
  exact ⟨by
    have _ : IsProbabilityMeasure (markovTrajectoryMeasure (ulaKernel m s h) μ) := inferInstance
    rw [Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

@[simp]
theorem ulaMarginal_zero (m : ℝ) (s h : ℝ≥0) (μ : Measure ℝ) :
    ulaMarginal m s h μ 0 = μ := by
  unfold ulaMarginal ulaTrajectory
  exact markovTrajectoryMeasure_initial (ulaKernel m s h) μ

theorem ulaMarginal_succ (m : ℝ) (s h : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ulaMarginal m s h μ (n + 1) = ulaKernel m s h ∘ₘ ulaMarginal m s h μ n := by
  unfold ulaMarginal ulaTrajectory
  exact markovTrajectoryMeasure_marginal_succ (ulaKernel m s h) μ n

/-- Exact Gaussian marginal law of `n`-step ULA starting from deterministic `x₀`. -/
@[folklore]
theorem ulaMarginal_dirac_gaussian (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) (x₀ : ℝ) (n : ℕ) :
    let r : ℝ := 1 - (h : ℝ) / (s : ℝ) ^ 2
    ulaMarginal m s h (Measure.dirac x₀) n =
      gaussianReal (m + r ^ n * (x₀ - m))
        (ulaVar s h * Real.toNNReal (1 - r ^ (2 * n))) := by
  intro r
  have hr_abs : |r| ≤ 1 := by
    have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
    have hdiv_nonneg : 0 ≤ (h : ℝ) / (s : ℝ) ^ 2 := by positivity
    have hdiv_le : (h : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hspos)]
      exact hh.le
    rw [abs_le]
    constructor <;> dsimp [r] <;> linarith
  have hpow_le (k : ℕ) : r ^ (2 * k) ≤ 1 := by
    rw [pow_mul]
    have hsq : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_le.mp hr_abs]
    exact pow_le_one₀ (sq_nonneg r) hsq
  induction n with
  | zero =>
    simp only [ulaMarginal_zero, pow_zero, one_mul, add_sub_cancel, mul_zero, sub_self,
      Real.toNNReal_zero, mul_zero, gaussianReal_zero_var]
  | succ n ih =>
    rw [ulaMarginal_succ, ih, ulaKernel_gaussian_comp]
    congr 1
    · rw [pow_succ']
      ring
    · apply NNReal.coe_injective
      have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
      have hden : 1 - (h : ℝ) / (2 * (s : ℝ) ^ 2) ≠ 0 := by
        apply ne_of_gt
        rw [sub_pos, div_lt_one (by positivity)]
        exact hh
      have hs2 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hspos.ne'
      have hden2 : 2 * (s : ℝ) ^ 2 - (h : ℝ) ≠ 0 := by linarith
      have hden3 : (s : ℝ) ^ 2 * 2 - (h : ℝ) ≠ 0 := by linarith
      have h1n : 0 ≤ 1 - r ^ (2 * n) := sub_nonneg.mpr (hpow_le n)
      have h1s : 0 ≤ 1 - r ^ (2 * (n + 1)) := sub_nonneg.mpr (hpow_le (n + 1))
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_ofNat,
        Real.coe_toNNReal _ h1n, Real.coe_toNNReal _ h1s, coe_ulaVar hs hh]
      have hpow_succ : r ^ (2 * (n + 1)) = r ^ (2 * n) * r ^ 2 := by
        rw [mul_add, mul_one, _root_.pow_add]
      rw [hpow_succ]
      dsimp [r]
      field_simp
      ring

/-- One-step `W₂²` contraction of `ulaKernel` toward its invariant measure `ulaInvariant`
via synchronous noise coupling of `OptimizationDynamics.langevinStep`. -/
@[folklore]
theorem ulaKernel_wassersteinTwoCost_le (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    wassersteinTwoCost (ulaKernel m s h ∘ₘ μ) (ulaInvariant m s h) ≤
      ENNReal.ofReal ((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2) *
        wassersteinTwoCost μ (ulaInvariant m s h) := by
  let r : ℝ := 1 - (h : ℝ) / (s : ℝ) ^ 2
  by_cases hr0 : r = 0
  · have hstep : ∀ x ξ : ℝ,
        OptimizationDynamics.langevinStep (h : ℝ) (langevinGrad m s) x ξ =
          m + Real.sqrt (2 * (h : ℝ)) * ξ := by
      intro x ξ
      have hx : x - (h : ℝ) * ((x - m) / (s : ℝ) ^ 2) = m + r * (x - m) := by
        dsimp [r]; ring
      simp only [OptimizationDynamics.langevinStep, gradientStep, langevinGrad_eq,
        smul_eq_mul, hx, hr0, zero_mul, add_zero]
    have heq : ulaKernel m s h ∘ₘ μ = ulaInvariant m s h := by
      have hinv := ulaKernel_invariant m hs hh
      have hconst (x : ℝ) : ulaKernel m s h x = ulaKernel m s h m := by
        rw [ulaKernel_apply, ulaKernel_apply]
        have hx : 1 - (h : ℝ) / (s : ℝ) ^ 2 = 0 := hr0
        simp [hx]
      have hbind (ν : Measure ℝ) [IsProbabilityMeasure ν] :
          ulaKernel m s h ∘ₘ ν = ulaKernel m s h m := by
        calc
          ulaKernel m s h ∘ₘ ν = (fun _ ↦ ulaKernel m s h m) ∘ₘ ν :=
            Measure.bind_congr_right (ae_of_all _ hconst)
          _ = ulaKernel m s h m := by
            rw [Measure.bind_const, measure_univ, one_smul]
      rw [hbind μ, ← hbind (ulaInvariant m s h)]
      exact hinv
    rw [heq, wassersteinTwoCost_self]
    exact zero_le
  · have hne : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hr0)).ne'
    rw [wassersteinTwoCost, wassersteinTwoCost, mul_comm (ENNReal.ofReal (r ^ 2)),
      ← ENNReal.div_le_iff hne ENNReal.ofReal_ne_top]
    refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
    rw [ENNReal.div_le_iff hne ENNReal.ofReal_ne_top, mul_comm _ (ENNReal.ofReal (r ^ 2))]
    have _ : IsProbabilityMeasure γ := ⟨by
      rw [← Set.preimage_univ (f := Prod.fst),
        ← Measure.map_apply measurable_fst MeasurableSet.univ, hγ.1, measure_univ]⟩
    let F : ℝ × ℝ → ℝ := fun p ↦
      OptimizationDynamics.langevinStep (h : ℝ) (langevinGrad m s) p.1 p.2
    have hF : Measurable F := measurable_ulaStep m s h
    let S : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
      synchronousKernel (gaussianReal 0 1).toProbabilityMeasure F
    have _ : IsMarkovKernel S := isMarkovKernel_synchronousKernel _ hF
    let ρ : Measure (ℝ × ℝ) := S ∘ₘ γ
    have hC : IsCoupling ρ (ulaKernel m s h ∘ₘ μ) (ulaInvariant m s h) := by
      have hcomp := hγ.comp_kernel (ulaKernel m s h) (ulaKernel m s h) S fun p ↦ by
        have hp := isCoupling_synchronousKernel (gaussianReal 0 1).toProbabilityMeasure hF p
        simpa only [ulaKernel] using hp
      rwa [ulaKernel_invariant m hs hh] at hcomp
    have hsync (p : ℝ × ℝ) (ξ : ℝ) :
        edist (F (p.1, ξ)) (F (p.2, ξ)) ^ 2 = ENNReal.ofReal (r ^ 2) * edist p.1 p.2 ^ 2 := by
      have hdiff : F (p.1, ξ) - F (p.2, ξ) = r * (p.1 - p.2) := by
        dsimp [F]
        rw [OptimizationDynamics.langevinStep_sub_same_noise]
        simp only [gradientStep, langevinGrad_eq, smul_eq_mul, r]
        ring
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
        ← ENNReal.ofReal_pow dist_nonneg, Real.dist_eq, Real.dist_eq, hdiff, abs_mul,
        mul_pow, sq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
    have hS_int (p : ℝ × ℝ) :
        ∫⁻ q, edist q.1 q.2 ^ 2 ∂S p = ENNReal.ofReal (r ^ 2) * edist p.1 p.2 ^ 2 := by
      have hm : Measurable (fun z : (ℝ × ℝ) × ℝ ↦ (F (z.1.1, z.2), F (z.1.2, z.2))) :=
        (hF.comp (by fun_prop)).prodMk (hF.comp (by fun_prop))
      have hp : Measurable (fun ξ : ℝ ↦ (F (p.1, ξ), F (p.2, ξ))) :=
        (hF.comp (measurable_const.prodMk measurable_id)).prodMk
          (hF.comp (measurable_const.prodMk measurable_id))
      dsimp only [S, synchronousKernel]
      rw [randomMap_apply _ hm, Measure.coe_toProbabilityMeasure,
        MeasureTheory.lintegral_map (by fun_prop) hp]
      simp_rw [hsync]
      rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
    calc
      ⨅ γ', ⨅ (_ : IsCoupling γ' (ulaKernel m s h ∘ₘ μ) (ulaInvariant m s h)),
          ∫⁻ q, edist q.1 q.2 ^ 2 ∂γ' ≤
          ∫⁻ q, edist q.1 q.2 ^ 2 ∂ρ :=
        iInf_le_of_le ρ (iInf_le _ hC)
      _ = ∫⁻ p, ∫⁻ q, edist q.1 q.2 ^ 2 ∂S p ∂γ :=
        Measure.lintegral_bind S.aemeasurable (by fun_prop)
      _ = ∫⁻ p, ENNReal.ofReal (r ^ 2) * edist p.1 p.2 ^ 2 ∂γ :=
        lintegral_congr hS_int
      _ = ENNReal.ofReal (r ^ 2) * ∫⁻ p, edist p.1 p.2 ^ 2 ∂γ :=
        lintegral_const_mul _ (by fun_prop)

/-- Geometric `W₂` mixing of the `n`-step ULA marginal toward `ulaInvariant m s h`
for every initial probability measure `μ` and step size `0 < h < 2s²`. -/
@[main_result, folklore]
theorem ulaMarginal_wassersteinTwoEDist_ulaInvariant_le (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    wassersteinTwoEDist (ulaMarginal m s h μ n) (ulaInvariant m s h) ≤
      ENNReal.ofReal (|1 - (h : ℝ) / (s : ℝ) ^ 2| ^ n) *
        wassersteinTwoEDist μ (ulaInvariant m s h) := by
  have hcost : wassersteinTwoCost (ulaMarginal m s h μ n) (ulaInvariant m s h) ≤
      ENNReal.ofReal (((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2) ^ n) *
        wassersteinTwoCost μ (ulaInvariant m s h) := by
    induction n with
    | zero => simp [ulaMarginal_zero]
    | succ n ih =>
      rw [ulaMarginal_succ]
      calc
        wassersteinTwoCost (ulaKernel m s h ∘ₘ ulaMarginal m s h μ n) (ulaInvariant m s h) ≤
            ENNReal.ofReal ((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2) *
              wassersteinTwoCost (ulaMarginal m s h μ n) (ulaInvariant m s h) :=
          ulaKernel_wassersteinTwoCost_le m hs hh _
        _ ≤ ENNReal.ofReal ((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2) *
              (ENNReal.ofReal (((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2) ^ n) *
                wassersteinTwoCost μ (ulaInvariant m s h)) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = ENNReal.ofReal (((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2) ^ (n + 1)) *
              wassersteinTwoCost μ (ulaInvariant m s h) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← pow_succ']
  unfold wassersteinTwoEDist
  have hroot := ENNReal.rpow_le_rpow hcost (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hroot
  refine hroot.trans_eq ?_
  congr 1
  have hsq : (1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2 = |1 - (h : ℝ) / (s : ℝ) ^ 2| ^ 2 := by
    rw [sq, sq, ← abs_mul_abs_self]
    ring
  have hpow : (((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ 2) ^ n) =
      (|1 - (h : ℝ) / (s : ℝ) ^ 2| ^ n) ^ 2 := by
    rw [hsq, ← pow_mul, ← pow_mul, mul_comm 2 n]
  rw [hpow, ENNReal.ofReal_pow (by positivity),
    show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    ENNReal.pow_rpow_inv_natCast (by norm_num)]

/-- Exact closed-form `W₂²` discretization bias between the ULA invariant measure and the
continuous-time invariant Gibbs measure `GaussianSampling.gibbs m s`. -/
@[folklore]
theorem ulaInvariant_gibbs_wassersteinTwoCost_eq (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) :
    wassersteinTwoCost (ulaInvariant m s h) (GaussianSampling.gibbs m s) =
      ENNReal.ofReal ((s : ℝ) ^ 2 *
        (1 / Real.sqrt (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) - 1) ^ 2) := by
  unfold ulaInvariant
  rw [← ulaStd_sq s h, GaussianSampling.gibbs_eq_gaussian m s hs,
    Transport.Gaussian.wassersteinTwoCost_gaussian (ulaStd_ne_zero hs hh)]
  congr 1
  rw [coe_ulaStd hs hh]
  ring

/-- **Quantified `O(h²)` `W₂²` discretization bias (`23.19`).**
For `0 < h ≤ s²`, the squared Wasserstein-2 distance between the ULA stationary law
and the true continuous-time Gibbs measure `GaussianSampling.gibbs m s` is bounded
explicitly by `h² / (2s²)`. -/
@[main_result, folklore]
theorem ulaInvariant_gibbs_wassersteinTwoCost_le (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) ≤ (s : ℝ) ^ 2) :
    wassersteinTwoCost (ulaInvariant m s h) (GaussianSampling.gibbs m s) ≤
      ENNReal.ofReal ((h : ℝ) ^ 2 / (2 * (s : ℝ) ^ 2)) := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hh2 : (h : ℝ) < 2 * (s : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hspos]
  rw [ulaInvariant_gibbs_wassersteinTwoCost_eq m hs hh2]
  apply ENNReal.ofReal_le_ofReal
  let u : ℝ := (h : ℝ) / (2 * (s : ℝ) ^ 2)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_half : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hr_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  have hr2 : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have h1r : 1 - Real.sqrt (1 - u) ≤ u := by
    have hmul : (1 + Real.sqrt (1 - u)) * (1 - Real.sqrt (1 - u)) = u := by nlinarith [hr2]
    have hge1 : 1 ≤ 1 + Real.sqrt (1 - u) := by linarith [hr_pos]
    have h0 : 0 ≤ 1 - Real.sqrt (1 - u) := by
      have : Real.sqrt (1 - u) ≤ 1 := by nlinarith [hr2, hr_pos]
      linarith
    nlinarith
  have hsq : (1 / Real.sqrt (1 - u) - 1) ^ 2 ≤ 2 * u ^ 2 := by
    have h1u : 1 - u ≠ 0 := by linarith
    have hid : (1 / Real.sqrt (1 - u) - 1) ^ 2 = (1 - Real.sqrt (1 - u)) ^ 2 / (1 - u) := by
      have hne : Real.sqrt (1 - u) ≠ 0 := hr_pos.ne'
      field_simp
      rw [hr2]
    rw [hid, div_le_iff₀ (by linarith)]
    have hpow : (1 - Real.sqrt (1 - u)) ^ 2 ≤ u ^ 2 := by
      have h0 : 0 ≤ 1 - Real.sqrt (1 - u) := by
        have : Real.sqrt (1 - u) ≤ 1 := by nlinarith [hr2, hr_pos]
        linarith
      nlinarith
    nlinarith
  calc
    (s : ℝ) ^ 2 * (1 / Real.sqrt (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) - 1) ^ 2 ≤
        (s : ℝ) ^ 2 * (2 * u ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (h : ℝ) ^ 2 / (2 * (s : ℝ) ^ 2) := by
      dsimp [u]
      have hs2 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hspos.ne'
      field_simp

/-- **Quantified `O(h)` `W₂` discretization bias (`23.19`).**
For `0 < h ≤ s²`, `W₂(ulaInvariant m s h, gibbs m s) ≤ h / (√2 * s)`. -/
@[main_result, folklore]
theorem ulaInvariant_gibbs_wassersteinTwoEDist_le (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) ≤ (s : ℝ) ^ 2) :
    wassersteinTwoEDist (ulaInvariant m s h) (GaussianSampling.gibbs m s) ≤
      ENNReal.ofReal ((h : ℝ) / (Real.sqrt 2 * (s : ℝ))) := by
  unfold wassersteinTwoEDist
  have hroot := ENNReal.rpow_le_rpow (ulaInvariant_gibbs_wassersteinTwoCost_le m hs hh)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hroot.trans_eq ?_
  have hsq : (h : ℝ) ^ 2 / (2 * (s : ℝ) ^ 2) = ((h : ℝ) / (Real.sqrt 2 * (s : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  rw [hsq, ENNReal.ofReal_pow (by positivity),
    show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    ENNReal.pow_rpow_inv_natCast (by norm_num)]

/-- As step size `h → 0⁺`, the `W₂` discretization bias of ULA vanishes to `0`. -/
@[main_result, folklore]
theorem ulaInvariant_gibbs_wassersteinTwoEDist_tendsto_zero (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    Tendsto (fun h : ℝ≥0 ↦ wassersteinTwoEDist (ulaInvariant m s h) (GaussianSampling.gibbs m s))
      (𝓝 0) (𝓝 0) := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hlin : Tendsto (fun h : ℝ≥0 ↦ ENNReal.ofReal ((h : ℝ) / (Real.sqrt 2 * (s : ℝ))))
      (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ) / (Real.sqrt 2 * (s : ℝ))) (𝓝 0) (𝓝 0) := by
      simpa using (NNReal.continuous_coe.tendsto 0).div_const (Real.sqrt 2 * (s : ℝ))
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  have hnhds : ∀ᶠ h : ℝ≥0 in 𝓝 0, (h : ℝ) < (s : ℝ) ^ 2 := by
    exact (NNReal.continuous_coe.tendsto 0).eventually (Iio_mem_nhds (sq_pos_of_pos hspos))
  filter_upwards [hnhds] with h hh
  exact ulaInvariant_gibbs_wassersteinTwoEDist_le m hs hh.le

/-- **Strict positive ULA discretization bias lower bound (`23.19`).**
At any fixed step size `0 < h < 2s²`, the ULA stationary distribution has strictly positive
`W₂` discrepancy `≥ h / (4s)` from the continuous-time invariant Gibbs measure, and therefore
does not equal `GaussianSampling.gibbs m s`. -/
@[main_result, folklore]
theorem ulaInvariant_gibbs_wassersteinTwoEDist_pos (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh0 : 0 < h) (hh : (h : ℝ) < 2 * (s : ℝ) ^ 2) :
    ENNReal.ofReal ((h : ℝ) / (4 * (s : ℝ))) ≤
        wassersteinTwoEDist (ulaInvariant m s h) (GaussianSampling.gibbs m s) ∧
      ulaInvariant m s h ≠ GaussianSampling.gibbs m s := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hhpos : (0 : ℝ) < h := NNReal.coe_pos.mpr hh0
  let u : ℝ := (h : ℝ) / (2 * (s : ℝ) ^ 2)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one (by positivity)]
    exact hh
  have hr_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  have hr2 : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hr_lt1 : Real.sqrt (1 - u) < 1 := by nlinarith [hr2, hr_pos]
  have h1r_ge : u / 2 ≤ 1 - Real.sqrt (1 - u) := by
    have hmul : (1 + Real.sqrt (1 - u)) * (1 - Real.sqrt (1 - u)) = u := by nlinarith [hr2]
    have hle2 : 1 + Real.sqrt (1 - u) ≤ 2 := by linarith
    nlinarith [show 0 < 1 - Real.sqrt (1 - u) by linarith]
  have hinv_ge : u / 2 ≤ 1 / Real.sqrt (1 - u) - 1 := by
    have h1 : 1 - Real.sqrt (1 - u) ≤ 1 / Real.sqrt (1 - u) - 1 := by
      have hid : 1 / Real.sqrt (1 - u) - 1 = (1 - Real.sqrt (1 - u)) / Real.sqrt (1 - u) := by
        have hne : Real.sqrt (1 - u) ≠ 0 := hr_pos.ne'
        field_simp
      rw [hid, le_div_iff₀ hr_pos]
      nlinarith [hr_lt1]
    exact h1r_ge.trans h1
  have hcost : ENNReal.ofReal (((h : ℝ) / (4 * (s : ℝ))) ^ 2) ≤
      wassersteinTwoCost (ulaInvariant m s h) (GaussianSampling.gibbs m s) := by
    rw [ulaInvariant_gibbs_wassersteinTwoCost_eq m hs hh]
    apply ENNReal.ofReal_le_ofReal
    have hsq : (u / 2) ^ 2 ≤ (1 / Real.sqrt (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) - 1) ^ 2 := by
      change (u / 2) ^ 2 ≤ (1 / Real.sqrt (1 - u) - 1) ^ 2
      nlinarith
    calc
      ((h : ℝ) / (4 * (s : ℝ))) ^ 2 = (s : ℝ) ^ 2 * (u / 2) ^ 2 := by
        dsimp [u]
        have hs2 : (s : ℝ) ≠ 0 := hspos.ne'
        field_simp
        ring
      _ ≤ (s : ℝ) ^ 2 * (1 / Real.sqrt (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hed : ENNReal.ofReal ((h : ℝ) / (4 * (s : ℝ))) ≤
      wassersteinTwoEDist (ulaInvariant m s h) (GaussianSampling.gibbs m s) := by
    unfold wassersteinTwoEDist
    have hroot := ENNReal.rpow_le_rpow hcost (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine hroot.trans_eq' ?_
    rw [ENNReal.ofReal_pow (by positivity),
      show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      ENNReal.pow_rpow_inv_natCast (by norm_num)]
  refine ⟨hed, ?_⟩
  intro heq
  rw [heq, wassersteinTwoEDist_self] at hed
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((h : ℝ) / (4 * (s : ℝ))) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact not_le_of_gt hpos hed

/-- **Nonasymptotic ULA-to-Gibbs `W₂` bound (`23.19`).**
Combines geometric `n`-step ULA mixing with the `O(h)` discretization bias bound:
for any initial probability `μ` and `0 < h ≤ s²`,
`W₂(ulaMarginal m s h μ n, gibbs m s) ≤ (1 - h/s²)^n W₂(μ, ulaInvariant) + h / (√2 * s)`. -/
@[main_result, folklore]
theorem ula_gibbs_wassersteinTwoEDist_le (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) ≤ (s : ℝ) ^ 2) (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    wassersteinTwoEDist (ulaMarginal m s h μ n) (GaussianSampling.gibbs m s) ≤
      ENNReal.ofReal ((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ n) *
        wassersteinTwoEDist μ (ulaInvariant m s h) +
      ENNReal.ofReal ((h : ℝ) / (Real.sqrt 2 * (s : ℝ))) := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hh2 : (h : ℝ) < 2 * (s : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hspos]
  have hr_nonneg : 0 ≤ 1 - (h : ℝ) / (s : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hspos)]
    exact hh
  calc
    wassersteinTwoEDist (ulaMarginal m s h μ n) (GaussianSampling.gibbs m s) ≤
        wassersteinTwoEDist (ulaMarginal m s h μ n) (ulaInvariant m s h) +
          wassersteinTwoEDist (ulaInvariant m s h) (GaussianSampling.gibbs m s) :=
      wassersteinTwoEDist_triangle
    _ ≤ ENNReal.ofReal (|1 - (h : ℝ) / (s : ℝ) ^ 2| ^ n) *
          wassersteinTwoEDist μ (ulaInvariant m s h) +
          ENNReal.ofReal ((h : ℝ) / (Real.sqrt 2 * (s : ℝ))) :=
      add_le_add (ulaMarginal_wassersteinTwoEDist_ulaInvariant_le m hs hh2 μ n)
        (ulaInvariant_gibbs_wassersteinTwoEDist_le m hs hh)
    _ = ENNReal.ofReal ((1 - (h : ℝ) / (s : ℝ) ^ 2) ^ n) *
          wassersteinTwoEDist μ (ulaInvariant m s h) +
        ENNReal.ofReal ((h : ℝ) / (Real.sqrt 2 * (s : ℝ))) := by
      rw [abs_of_nonneg hr_nonneg]

/-- **Finite-horizon `W₂` discretization bias between ULA and continuous-time Langevin (`23.19`).**
Compares the `n`-step ULA marginal from `x₀` against the constructed continuous-time
Langevin marginal `langevinKernel m s (n * h) x₀` uniformly over all `n : ℕ` for `0 < h ≤ s²`:
the mean error is `O(h)` uniformly in `n`, and the total `W₂` error is `O(√h)` uniformly in `n`. -/
@[main_result, folklore]
theorem ula_vs_langevinDiffusion_wassersteinTwoEDist_le (m : ℝ) {s h : ℝ≥0} (hs : s ≠ 0)
    (hh : (h : ℝ) ≤ (s : ℝ) ^ 2) (x₀ : ℝ) (n : ℕ) :
    wassersteinTwoEDist (ulaMarginal m s h (Measure.dirac x₀) n)
        (langevinKernel m s (n * h) x₀) ≤
      ENNReal.ofReal (Real.sqrt
        (((h : ℝ) / (s : ℝ) ^ 2) ^ 2 * (x₀ - m) ^ 2 + 4 * (h : ℝ))) := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hh2 : (h : ℝ) < 2 * (s : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hspos]
  let u : ℝ := (h : ℝ) / (s : ℝ) ^ 2
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_one (sq_pos_of_pos hspos)]
    exact hh
  have hexp_ge (x : ℝ) (hx0 : 0 ≤ x) (_ : x ≤ 1) :
      0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
    constructor
    · linarith [Real.add_one_le_exp (-x)]
    · let g (t : ℝ) : ℝ := 1 - t + t ^ 2 / 2 - Real.exp (-t)
      have hg0 : g 0 = 0 := by simp [g]
      have hg_deriv (t : ℝ) : HasDerivAt g (t + Real.exp (-t) - 1) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
          convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)) using 1
          · ext s
            simp
          · norm_num
        have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        convert h1.sub h2 using 1
        ring
      have hnonneg : 0 ≤ g x := by
        have hmono_g := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (by fun_prop : Continuous g).continuousOn
          (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
          (fun t _ ↦ by
            rw [(hg_deriv t).deriv]
            linarith [Real.add_one_le_exp (-t)])
        rw [← hg0]
        exact hmono_g (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
      dsimp [g] at hnonneg
      linarith
  have hexp_le_half (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      Real.exp (-x) ≤ 1 - x / 2 := by
    have h2 := (hexp_ge x hx0 hx1).2
    nlinarith
  have hpow_diff_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
      |Real.exp (-x * (k : ℝ)) - (1 - x) ^ k| ≤ x := by
    have h1mx0 : 0 ≤ 1 - x := by linarith
    have hexp_ge_1mx : 1 - x ≤ Real.exp (-x) := (hexp_ge x hx0 hx1).1 |> fun h ↦ by linarith
    have hpow_mono : (1 - x) ^ k ≤ Real.exp (-x) ^ k := pow_le_pow_left₀ h1mx0 hexp_ge_1mx k
    have hexp_k : Real.exp (-x * (k : ℝ)) = Real.exp (-x) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_k, abs_of_nonneg (sub_nonneg.mpr hpow_mono)]
    cases k with
    | zero => simp [hx0]
    | succ k =>
      have hhalf0 : 0 ≤ 1 - x / 2 := by linarith
      have hx2 : 0 ≤ x / 2 := by linarith
      have hfactor : Real.exp (-x) ^ (k + 1) - (1 - x) ^ (k + 1) =
          (Real.exp (-x) - (1 - x)) *
            ∑ i ∈ Finset.range (k + 1), Real.exp (-x) ^ i * (1 - x) ^ (k - i) := by
        have hgen (a b : ℝ) (m : ℕ) : a ^ (m + 1) - b ^ (m + 1) =
            (a - b) * ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i) := by
          induction m with
          | zero => simp
          | succ m ihm =>
            have hsub (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
                m + 1 - i = (m - i) + 1 := by
              have : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              omega
            calc
              a ^ (m + 1 + 1) - b ^ (m + 1 + 1) =
                  b * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * (a ^ (m + 1) * 1) := by ring
              _ = b * ((a - b) * ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i)) +
                    (a - b) * (a ^ (m + 1) * b ^ (m + 1 - (m + 1))) := by
                  rw [ihm, Nat.sub_self, pow_zero]
              _ = (a - b) * ∑ i ∈ Finset.range (m + 1), a ^ i * (b * b ^ (m - i)) +
                    (a - b) * (a ^ (m + 1) * b ^ (m + 1 - (m + 1))) := by
                  congr 1
                  rw [← mul_assoc, mul_comm b (a - b), mul_assoc, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  ring
              _ = (a - b) * ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m + 1 - i) +
                    (a - b) * (a ^ (m + 1) * b ^ (m + 1 - (m + 1))) := by
                  congr 2
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  rw [hsub i hi, pow_succ']
              _ = (a - b) * ∑ i ∈ Finset.range (m + 1 + 1), a ^ i * b ^ (m + 1 - i) := by
                  conv_rhs => rw [Finset.sum_range_succ, mul_add]
        exact hgen (Real.exp (-x)) (1 - x) k
      have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
          Real.exp (-x) ^ i * (1 - x) ^ (k - i) ≤ (1 - x / 2) ^ k := by
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : Real.exp (-x) ^ i ≤ (1 - x / 2) ^ i :=
          pow_le_pow_left₀ (Real.exp_pos _).le (hexp_le_half x hx0 hx1) i
        have h2 : (1 - x) ^ (k - i) ≤ (1 - x / 2) ^ (k - i) :=
          pow_le_pow_left₀ h1mx0 (by linarith) (k - i)
        calc
          Real.exp (-x) ^ i * (1 - x) ^ (k - i) ≤
              (1 - x / 2) ^ i * (1 - x / 2) ^ (k - i) :=
            mul_le_mul h1 h2 (pow_nonneg h1mx0 _) (pow_nonneg hhalf0 _)
          _ = (1 - x / 2) ^ (i + (k - i)) := (_root_.pow_add _ _ _).symm
          _ = (1 - x / 2) ^ k := by rw [Nat.add_sub_of_le hi_le]
      have hsum_le :
          ∑ i ∈ Finset.range (k + 1), Real.exp (-x) ^ i * (1 - x) ^ (k - i) ≤
            (k + 1 : ℝ) * (1 - x / 2) ^ k := by
        calc
          ∑ i ∈ Finset.range (k + 1), Real.exp (-x) ^ i * (1 - x) ^ (k - i) ≤
              ∑ _ ∈ Finset.range (k + 1), (1 - x / 2) ^ k := Finset.sum_le_sum hterm
          _ = (k + 1 : ℝ) * (1 - x / 2) ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
      have hbinom : ((k + 1 : ℝ)) * (x / 2) * (1 - x / 2) ^ k ≤ 1 := by
        have hadd := add_pow (x / 2) (1 - x / 2) (k + 1)
        have hsum1 : x / 2 + (1 - x / 2) = 1 := by ring
        rw [hsum1, one_pow] at hadd
        have hk_mem : 1 ∈ Finset.range (k + 2) := by simp
        have hnonneg : ∀ j ∈ Finset.range (k + 2),
            0 ≤ (x / 2) ^ j * (1 - x / 2) ^ (k + 1 - j) * ((k + 1).choose j : ℝ) :=
          fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hx2 _) (pow_nonneg hhalf0 _))
            (Nat.cast_nonneg _)
        have hsingle := Finset.single_le_sum hnonneg hk_mem
        simp only [pow_one, Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_add,
          Nat.cast_one] at hsingle
        nlinarith [hadd, hsingle]
      rw [hfactor]
      have hdiff_le := (hexp_ge x hx0 hx1).2
      have hdiff_nn : 0 ≤ Real.exp (-x) - (1 - x) := sub_nonneg.mpr hexp_ge_1mx
      calc
        (Real.exp (-x) - (1 - x)) *
            ∑ i ∈ Finset.range (k + 1), Real.exp (-x) ^ i * (1 - x) ^ (k - i) ≤
            (x ^ 2 / 2) * ((k + 1 : ℝ) * (1 - x / 2) ^ k) :=
          mul_le_mul hdiff_le hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = x * ((k + 1 : ℝ) * (x / 2) * (1 - x / 2) ^ k) := by ring
        _ ≤ x * 1 := mul_le_mul_of_nonneg_left hbinom hx0
        _ = x := mul_one x
  have hmean_diff :
      |(m + (1 - u) ^ n * (x₀ - m)) -
          (m + Real.exp (-((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) * (x₀ - m))| ≤
        u * |x₀ - m| := by
    have hpow := hpow_diff_le u hu0 hu1 n
    have hexp_eq : Real.exp (-((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) = Real.exp (-u * (n : ℝ)) := by
      congr 1
      dsimp [u]
      push_cast
      ring
    rw [hexp_eq]
    have hrew : (m + (1 - u) ^ n * (x₀ - m)) - (m + Real.exp (-u * (n : ℝ)) * (x₀ - m)) =
        ((1 - u) ^ n - Real.exp (-u * (n : ℝ))) * (x₀ - m) := by ring
    rw [hrew, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  let σ₁ : ℝ≥0 := ulaStd s h * NNReal.sqrt (Real.toNNReal (1 - (1 - u) ^ (2 * n)))
  let σ₂ : ℝ≥0 :=
    s * NNReal.sqrt (Real.toNNReal (1 - Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2)))
  have hvar1 : ulaVar s h * Real.toNNReal (1 - (1 - u) ^ (2 * n)) = σ₁ ^ 2 := by
    dsimp [σ₁]
    rw [mul_pow, ulaStd_sq, NNReal.sq_sqrt]
  have hvar2 :
      s ^ 2 * Real.toNNReal (1 - Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2)) = σ₂ ^ 2 := by
    dsimp [σ₂]
    rw [mul_pow, NNReal.sq_sqrt]
  have hσ_diff : ((σ₁ : ℝ) - (σ₂ : ℝ)) ^ 2 ≤ |(σ₁ : ℝ) ^ 2 - (σ₂ : ℝ) ^ 2| := by
    have hle : |(σ₁ : ℝ) - (σ₂ : ℝ)| ≤ (σ₁ : ℝ) + (σ₂ : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [σ₁.coe_nonneg, σ₂.coe_nonneg]
    calc
      ((σ₁ : ℝ) - (σ₂ : ℝ)) ^ 2 = |(σ₁ : ℝ) - (σ₂ : ℝ)| * |(σ₁ : ℝ) - (σ₂ : ℝ)| := by
        rw [← sq_abs, sq]
      _ ≤ |(σ₁ : ℝ) - (σ₂ : ℝ)| * ((σ₁ : ℝ) + (σ₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = |((σ₁ : ℝ) - (σ₂ : ℝ)) * ((σ₁ : ℝ) + (σ₂ : ℝ))| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg σ₁.coe_nonneg σ₂.coe_nonneg)]
      _ = |(σ₁ : ℝ) ^ 2 - (σ₂ : ℝ) ^ 2| := by ring_nf
  have hσ_bound : ((σ₁ : ℝ) - (σ₂ : ℝ)) ^ 2 ≤ 4 * (h : ℝ) := by
    have hpow2n : (1 - u) ^ (2 * n) ≤ 1 := by
      have : 0 ≤ 1 - u := by linarith
      exact pow_le_one₀ this (by linarith)
    have h1u2n : 0 ≤ 1 - (1 - u) ^ (2 * n) := sub_nonneg.mpr hpow2n
    have hexp2 : 0 ≤ 1 - Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (NNReal.coe_nonneg _)) (sq_nonneg _)))
    have h1 : (σ₁ : ℝ) ^ 2 = (ulaVar s h : ℝ) * (1 - (1 - u) ^ (2 * n)) := by
      have := congrArg (NNReal.toReal) hvar1.symm
      rw [NNReal.coe_mul, Real.coe_toNNReal _ h1u2n] at this
      simpa [NNReal.coe_pow] using this
    have h2 :
        (σ₂ : ℝ) ^ 2 =
          (s : ℝ) ^ 2 * (1 - Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2)) := by
      have := congrArg (NNReal.toReal) hvar2.symm
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hexp2] at this
      simpa [NNReal.coe_pow] using this
    have hula_diff : |(ulaVar s h : ℝ) - (s : ℝ) ^ 2| ≤ (h : ℝ) := by
      rw [coe_ulaVar hs hh2]
      have hden : 1 / 2 ≤ 1 - (h : ℝ) / (2 * (s : ℝ) ^ 2) := by
        have : (h : ℝ) / (2 * (s : ℝ) ^ 2) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      have hid : (s : ℝ) ^ 2 / (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) - (s : ℝ) ^ 2 =
          ((h : ℝ) / 2) / (1 - (h : ℝ) / (2 * (s : ℝ) ^ 2)) := by
        have hs2 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hspos.ne'
        have hne : 1 - (h : ℝ) / (2 * (s : ℝ) ^ 2) ≠ 0 := by linarith
        have hne2 : (s : ℝ) ^ 2 * 2 - (h : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [hid, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
        div_le_iff₀ (by linarith)]
      nlinarith [hden, h.coe_nonneg]
    have htail : |Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) - (1 - u) ^ (2 * n)| ≤
        2 * u := by
      have h2n_exp : Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) =
          Real.exp (-u * ((2 * n : ℕ) : ℝ)) := by
        congr 1
        dsimp [u]
        push_cast
        ring
      rw [h2n_exp]
      have h1 := hpow_diff_le u hu0 hu1 (2 * n)
      linarith
    have h2s2 : (s : ℝ) ^ 2 * (2 * u) = 2 * (h : ℝ) := by
      dsimp [u]
      have hs2 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hspos.ne'
      field_simp
    have hsplit : (σ₁ : ℝ) ^ 2 - (σ₂ : ℝ) ^ 2 =
        ((ulaVar s h : ℝ) - (s : ℝ) ^ 2) * (1 - (1 - u) ^ (2 * n)) +
          (s : ℝ) ^ 2 *
            (Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) - (1 - u) ^ (2 * n)) := by
      rw [h1, h2]
      ring
    calc
      ((σ₁ : ℝ) - (σ₂ : ℝ)) ^ 2 ≤ |(σ₁ : ℝ) ^ 2 - (σ₂ : ℝ) ^ 2| := hσ_diff
      _ ≤ |(ulaVar s h : ℝ) - (s : ℝ) ^ 2| * |1 - (1 - u) ^ (2 * n)| +
            (s : ℝ) ^ 2 *
              |Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) - (1 - u) ^ (2 * n)| := by
          rw [hsplit]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (s : ℝ))]
      _ ≤ (h : ℝ) * 1 + (s : ℝ) ^ 2 * (2 * u) := by
          have h1le : |1 - (1 - u) ^ (2 * n)| ≤ 1 := by
            rw [abs_of_nonneg h1u2n]
            have : 0 ≤ (1 - u) ^ (2 * n) := pow_nonneg (by linarith) _
            linarith
          exact add_le_add (mul_le_mul hula_diff h1le (abs_nonneg _) (h.coe_nonneg))
            (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
      _ ≤ 4 * (h : ℝ) := by
          rw [mul_one, h2s2]
          linarith [h.coe_nonneg]
  have hcost : wassersteinTwoCost (ulaMarginal m s h (Measure.dirac x₀) n)
      (langevinKernel m s (n * h) x₀) ≤
      ENNReal.ofReal (u ^ 2 * (x₀ - m) ^ 2 + 4 * (h : ℝ)) := by
    rw [ulaMarginal_dirac_gaussian m hs hh2 x₀ n, hvar1, langevinKernel_apply m hs (n * h) x₀,
      GaussianSampling.sampler_apply]
    have hq2 : langevinContraction s (n * h) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (langevinContraction_le_one s (n * h))
    have hvar_match : s ^ 2 * (1 - langevinContraction s (n * h) ^ 2) = σ₂ ^ 2 := by
      rw [← hvar2]
      congr 1
      apply NNReal.coe_injective
      have hexp2 : 0 ≤ 1 - Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (NNReal.coe_nonneg _)) (sq_nonneg _)))
      simp only [NNReal.coe_sub hq2, NNReal.coe_one, NNReal.coe_pow,
        Real.coe_toNNReal _ hexp2, coe_langevinContraction]
      have hexp_sq : Real.exp (-((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) ^ 2 =
          Real.exp (-2 * ((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp_sq]
    rw [hvar_match]
    have hmean_sq : ((m + (1 - u) ^ n * (x₀ - m)) -
        (m + (langevinContraction s (n * h) : ℝ) * (x₀ - m))) ^ 2 ≤ u ^ 2 * (x₀ - m) ^ 2 := by
      rw [coe_langevinContraction]
      have hsq : |((m + (1 - u) ^ n * (x₀ - m)) -
          (m + Real.exp (-((n * h : ℝ≥0) : ℝ) / (s : ℝ) ^ 2) * (x₀ - m)))| ^ 2 ≤
          (u * |x₀ - m|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmean_diff 2
      simpa [sq_abs, mul_pow] using hsq
    by_cases hσ1 : σ₁ = 0
    · by_cases hσ2 : σ₂ = 0
      · simp only [hσ1, hσ2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          gaussianReal_zero_var]
        rw [wassersteinTwoCost_dirac, edist_dist, Real.dist_eq,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [sq_abs]
        linarith [hmean_sq, h.coe_nonneg]
      · rw [wassersteinTwoCost_comm, Transport.Gaussian.wassersteinTwoCost_gaussian hσ2]
        apply ENNReal.ofReal_le_ofReal
        have hswap : ((m + (langevinContraction s (n * h) : ℝ) * (x₀ - m)) -
            (m + (1 - u) ^ n * (x₀ - m))) ^ 2 =
            ((m + (1 - u) ^ n * (x₀ - m)) -
              (m + (langevinContraction s (n * h) : ℝ) * (x₀ - m))) ^ 2 := by ring
        rw [hswap]
        linarith [hσ_bound, hmean_sq]
    · rw [Transport.Gaussian.wassersteinTwoCost_gaussian hσ1]
      apply ENNReal.ofReal_le_ofReal
      exact add_le_add hmean_sq hσ_bound
  unfold wassersteinTwoEDist
  have hroot := ENNReal.rpow_le_rpow hcost (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hroot.trans_eq ?_
  have hnn : 0 ≤ u ^ 2 * (x₀ - m) ^ 2 + 4 * (h : ℝ) := by positivity
  conv_lhs =>
    rw [← Real.sq_sqrt hnn, ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      ENNReal.pow_rpow_inv_natCast (by norm_num)]

end OptimizationDynamics.Transport.Langevin
