/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.GaussianBrenier
public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Probability.MarkovMarginal
public import OptimizationDynamics.Foundations.Probability.Kernel.RandomMap
import OptimizationDynamics.Meta.Provenance

/-!
# Original Gaussian Gibbs target and fresh-noise sampler

Original mean, positive standard deviation and contraction parameters define a
quadratic point potential, its Boltzmann weight and the actual fresh-noise Markov
transition. Native Gaussian integration computes the normalizer and identifies
the prescribed target. Native Ionescu–Tulcea consistency and Gaussian convolution
derive every actual sampled coordinate law from the deterministic initial state.

No normalization, invariant-law, Gaussianity, marginal or recurrence certificate
is supplied. These are classical Gaussian integration and autoregressive identities.
The model supports calibrated real Gaussian sampling at inverse temperature one;
it does not construct a continuous-time Langevin diffusion or Euler approximation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Function Set Filter
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.GaussianSampling

/-- Native kernel composition with fresh Gaussian noise is the original affine Gaussian
convolution. The source and noise variances may vanish; no law certificate is supplied. -/
@[folklore]
theorem gaussian_affine_noise_comp (m r b : ℝ) (v w : ℝ≥0) :
    randomMap (gaussianReal 0 w).toProbabilityMeasure
      (fun p : ℝ × ℝ ↦ Transport.Gaussian.affine r b p.1 + p.2) ∘ₘ gaussianReal m v =
      gaussianReal (r * m + b) (NNReal.mk (r ^ 2) (sq_nonneg r) * v + w) := by
  have hF : Measurable (fun p : ℝ × ℝ ↦ Transport.Gaussian.affine r b p.1 + p.2) := by
    unfold Transport.Gaussian.affine; fun_prop
  rw [randomMap, ← Measure.map_comp _ _ hF, ← Measure.compProd_eq_comp_prod,
    Measure.coe_toProbabilityMeasure, Measure.compProd_const]
  have hp := Measure.map_prod_map (gaussianReal m v) (gaussianReal 0 w)
    (Transport.Gaussian.measurable_affine r b) measurable_id
  simp only [Measure.map_id] at hp
  have he : (gaussianReal m v |>.prod (gaussianReal 0 w)).map
      (fun p : ℝ × ℝ ↦ Transport.Gaussian.affine r b p.1 + p.2) =
      ((gaussianReal m v).map (Transport.Gaussian.affine r b)) ∗ gaussianReal 0 w := by
    rw [Measure.conv, hp, Measure.map_map (by fun_prop)
      ((Transport.Gaussian.measurable_affine r b).prodMap measurable_id)]
    rfl
  rw [he, Transport.Gaussian.map_affine, gaussianReal_conv_gaussianReal, add_zero]

/-- The actual affine update with a fresh additive noise sample. -/
def update (m : ℝ) (q : ℝ≥0) (p : ℝ × ℝ) : ℝ := m + q * (p.1 - m) + p.2

/-- The original Markov transition with calibrated Gaussian noise. For `q ≤ 1`, its
noise variance is exactly `s²(1-q²)`; no invariant probability is an input. -/
def sampler (m : ℝ) (s q : ℝ≥0) : Kernel ℝ ℝ :=
  randomMap (gaussianReal 0 (s ^ 2 * (1 - q ^ 2))).toProbabilityMeasure (update m q)

/-- The original update is jointly measurable in the state and noise. -/
@[folklore]
theorem measurable_update (m : ℝ) (q : ℝ≥0) : Measurable (update m q) := by
  unfold update; fun_prop

/-- The original fresh-noise transition has probability rows. -/
@[folklore]
instance sampler_isMarkovKernel (m : ℝ) (s q : ℝ≥0) : IsMarkovKernel (sampler m s q) :=
  isMarkovKernel_randomMap _ (measurable_update m q)

/-- Applying the original kernel to any native Gaussian derives its actual next mean
and variance from native product composition and Gaussian convolution. -/
@[folklore]
theorem sampler_gaussian_comp (m a : ℝ) (s q v : ℝ≥0) :
    sampler m s q ∘ₘ gaussianReal a v =
      gaussianReal (m + q * (a - m)) (q ^ 2 * v + s ^ 2 * (1 - q ^ 2)) := by
  have he : update m q = (fun p : ℝ × ℝ ↦
      Transport.Gaussian.affine q (m - q * m) p.1 + p.2) := by
    funext p; simp only [update, Transport.Gaussian.affine]; ring
  rw [sampler, he, gaussian_affine_noise_comp]
  congr 1
  ring

/-- The calibrated original kernel preserves the given native Gaussian when `q ≤ 1`.
This includes the nonmixing threshold `q = 1` and zero variance. -/
@[folklore]
theorem sampler_gaussian_invariant (m : ℝ) (s q : ℝ≥0) (hq : q ≤ 1) :
    (sampler m s q).Invariant (gaussianReal m (s ^ 2)) := by
  change sampler m s q ∘ₘ gaussianReal m (s ^ 2) = _
  rw [sampler_gaussian_comp]
  simp only [sub_self, mul_zero, add_zero]
  congr 1
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hq
  rw [mul_comm (q ^ 2), ← mul_add, add_tsub_cancel_of_le hq2, mul_one]

/-- The closed-form original sampled variance obeys the actual Gaussian transition
recurrence, with nonnegative-real subtraction justified by `q ≤ 1`. -/
@[folklore]
theorem variance_succ (s q : ℝ≥0) (hq : q ≤ 1) (n : ℕ) :
    q ^ 2 * (s ^ 2 * (1 - q ^ (2 * n))) + s ^ 2 * (1 - q ^ 2) =
      s ^ 2 * (1 - q ^ (2 * (n + 1))) := by
  have hp (k : ℕ) : q ^ k ≤ 1 := pow_le_one₀ (by positivity) hq
  apply NNReal.coe_injective
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub (hp (2 * n)),
    NNReal.coe_sub (hp 2), NNReal.coe_sub (hp (2 * (n + 1))), NNReal.coe_one,
    NNReal.coe_pow]
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, _root_.pow_add (q : ℝ)]
  ring

/-- Every coordinate of the original constructed infinite Markov trajectory has this
computed native Gaussian law. Original finite-prefix consistency supplies the recurrence;
no marginal sequence, Gaussianity or independence certificate is assumed. -/
@[folklore, main_result]
theorem sampler_marginal_gaussian (m x₀ : ℝ) (s q : ℝ≥0) (hq : q ≤ 1) (n : ℕ) :
    (markovTrajectoryMeasure (sampler m s q) (Measure.dirac x₀)).map (fun ω ↦ ω n) =
      gaussianReal (m + (q : ℝ) ^ n * (x₀ - m)) (s ^ 2 * (1 - q ^ (2 * n))) := by
  induction n with
  | zero =>
    simpa using markovTrajectoryMeasure_initial (sampler m s q) (Measure.dirac x₀)
  | succ n ih =>
    rw [markovTrajectoryMeasure_marginal_succ, ih, sampler_gaussian_comp, variance_succ s q hq n]
    congr 1
    rw [pow_succ]
    ring

/-- The original quadratic point potential at inverse temperature one. -/
def potential (m : ℝ) (s : ℝ≥0) (x : ℝ) : ℝ := (x - m) ^ 2 / (2 * (s : ℝ) ^ 2)

/-- The explicit candidate Lebesgue normalizer of the original quadratic potential.
Its equality with the actual integral is proved by `integral_gibbs_weight`. -/
def normalizer (s : ℝ≥0) : ℝ := Real.sqrt (2 * Real.pi * (s : ℝ) ^ 2)

/-- Positive original standard deviation makes the computed normalizer strictly positive. -/
@[folklore]
theorem normalizer_pos (s : ℝ≥0) (hs : s ≠ 0) : 0 < normalizer s := by
  unfold normalizer
  apply Real.sqrt_pos.mpr
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  positivity

/-- The native Gaussian density is the computed normalized original Gibbs weight. -/
@[folklore]
theorem gaussian_pdf_eq (m : ℝ) (s : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m (s ^ 2) x = (normalizer s)⁻¹ * Real.exp (-potential m s x) := by
  simp only [gaussianPDFReal, potential, normalizer, NNReal.coe_pow, neg_div]

/-- The original unnormalized Gibbs weight is the normalizer times the native density. -/
@[folklore]
theorem gibbs_weight_eq (m : ℝ) (s : ℝ≥0) (hs : s ≠ 0) (x : ℝ) :
    Real.exp (-potential m s x) = normalizer s * gaussianPDFReal m (s ^ 2) x := by
  rw [gaussian_pdf_eq, ← mul_assoc, mul_inv_cancel₀ (normalizer_pos s hs).ne', one_mul]

/-- Native Gaussian integrability derives integrability of the original Gibbs weight. -/
@[folklore]
theorem integrable_gibbs_weight (m : ℝ) (s : ℝ≥0) (hs : s ≠ 0) :
    Integrable (fun x ↦ Real.exp (-potential m s x)) := by
  simp_rw [gibbs_weight_eq m s hs]
  exact (integrable_gaussianPDFReal m (s ^ 2)).const_mul _

/-- The actual Lebesgue integral of the original Gibbs weight equals the explicit
normalizer. Neither integrability nor a normalization certificate is supplied. -/
@[folklore, main_result]
theorem integral_gibbs_weight (m : ℝ) (s : ℝ≥0) (hs : s ≠ 0) :
    (∫ x, Real.exp (-potential m s x)) = normalizer s := by
  simp_rw [gibbs_weight_eq m s hs]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one m (pow_ne_zero 2 hs), mul_one]

/-- The original normalized Boltzmann measure defined from the quadratic potential
and its explicit normalizer, with Lebesgue reference measure. -/
def gibbs (m : ℝ) (s : ℝ≥0) : Measure ℝ := volume.withDensity
  (fun x ↦ ENNReal.ofReal ((normalizer s)⁻¹ * Real.exp (-potential m s x)))

/-- The original normalized potential-defined Gibbs measure is the given native
Gaussian, with its mean and variance determined by the original parameters. -/
@[folklore]
theorem gibbs_eq_gaussian (m : ℝ) (s : ℝ≥0) (hs : s ≠ 0) :
    gibbs m s = gaussianReal m (s ^ 2) := by
  rw [gaussianReal_of_var_ne_zero m (pow_ne_zero 2 hs)]
  unfold gibbs
  congr 1
  funext x
  simp only [gaussianPDF_def, gaussian_pdf_eq]

/-- The identified original Gibbs measure has mass one; positivity of `s` is essential. -/
@[folklore]
theorem gibbs_isProbabilityMeasure (m : ℝ) (s : ℝ≥0) (hs : s ≠ 0) :
    IsProbabilityMeasure (gibbs m s) := by
  rw [gibbs_eq_gaussian m s hs]
  infer_instance

/-- The native probability associated with the original normalized Gibbs measure. -/
def gibbsProbability (m : ℝ) (s : ℝ≥0) (hs : s ≠ 0) : ProbabilityMeasure ℝ :=
  ⟨gibbs m s, gibbs_isProbabilityMeasure m s hs⟩

/-- The square-root variance deficit is bounded by the original parameter on `[0,1]`. -/
@[folklore]
theorem sqrt_defect_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - Real.sqrt (1 - u)) ^ 2 ≤ u := by
  have hv0 := Real.sqrt_nonneg (1 - u)
  have hv2 := Real.sq_sqrt (sub_nonneg.mpr hu1)
  have hv1 : Real.sqrt (1 - u) ≤ 1 := by nlinarith
  nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hv1)]

/-- Every actual transition row has its original state-dependent Gaussian mean
and calibrated variance. -/
@[folklore]
theorem sampler_apply (m x : ℝ) (s q : ℝ≥0) :
    sampler m s q x = gaussianReal (m + q * (x - m)) (s ^ 2 * (1 - q ^ 2)) := by
  rw [sampler, randomMap_apply _ (measurable_update m q)]
  simpa only [Measure.coe_toProbabilityMeasure, update, zero_add] using
    gaussianReal_map_const_add (μ := 0) (v := s ^ 2 * (1 - q ^ 2)) (m + q * (x - m))

/-- The actual calibrated kernel preserves the original potential-defined Gibbs
measure. Normalization and Gaussian identification are derived from the original potential. -/
@[folklore]
theorem sampler_gibbs_invariant (m : ℝ) (s q : ℝ≥0) (hs : s ≠ 0) (hq : q ≤ 1) :
    (sampler m s q).Invariant (gibbs m s) := by
  rw [gibbs_eq_gaussian m s hs]
  exact sampler_gaussian_invariant m s q hq

end OptimizationDynamics.GaussianSampling
