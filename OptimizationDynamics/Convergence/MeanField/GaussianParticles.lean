/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MeanField.GaussianParticles
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Quantitative chaos for the original Gaussian mean-feedback particles

The model module identifies the original native interacting-particle marginals
with the computed common-shift mixture and proves that the target Gaussian solves
the original nonlinear population update from its stationary initial law. The
actual synchronous coupling bounds the original W1 infimum by the error standard
deviation, and strict feedback gives a uniform-in-time `O(N⁻¹ᐟ²)` estimate in the
native finite-product maximum metric. Fixed-coordinate W1 and native weak chaos
hold along every time schedule, always on the same fixed coordinate space.

No interacting-particle independence, supplied coupling or error certificate is
assumed. The results do not assert path-space chaos, continuous-time dynamics,
controlled-game equilibria or arbitrary nonstationary initial populations.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Function Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace OptimizationDynamics.GaussianParticles

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

/-- For any finite coordinate injection, the original interacting-particle marginal
has native W1 distance to the intended product population at most the computed
common-shift standard deviation. The original coupling infimum is unrestricted. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "actual common-shift standard deviation")]
theorem particle_projection_wasserstein_le (m : ℝ) (s b : ℝ≥0) (n : ℕ) (e : J ↪ I) :
    wassersteinOneEDist ((particleLaw (I := I) m s b n).map (fun x j ↦ x (e j)))
      (product (I := J) m s) ≤ ENNReal.ofReal (Real.sqrt (errorVariance (I := I) s b n)) := by
  let v := errorVariance (I := I) s b n
  let ρ := (gaussianReal 0 v).prod (product (I := I) m s)
  let F : (ℝ × (I → ℝ)) → (J → ℝ) × (J → ℝ) :=
    fun z ↦ (fun j ↦ z.1 + z.2 (e j), fun j ↦ z.2 (e j))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hproj : Measurable (fun x : I → ℝ ↦ fun j ↦ x (e j)) := by fun_prop
  have hC : IsCoupling (ρ.map F)
      ((particleLaw (I := I) m s b n).map (fun x j ↦ x (e j))) (product (I := J) m s) := by
    constructor
    · rw [Measure.map_map measurable_fst hF, particle_law,
        Measure.map_map hproj measurable_project]
      rfl
    · rw [Measure.map_map measurable_snd hF]
      have he : Prod.snd ∘ F = (fun x : I → ℝ ↦ fun j ↦ x (e j)) ∘ Prod.snd := rfl
      rw [he, ← Measure.map_map hproj measurable_snd]
      change (Measure.map Prod.snd ((gaussianReal 0 v).prod (product m s))).map _ = _
      rw [Measure.map_snd_prod]
      simpa using product_projection m s e
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂ρ.map F := wassersteinOneEDist_le_lintegral hC
    _ = ∫⁻ z, edist (F z).1 (F z).2 ∂ρ := lintegral_map (by fun_prop) hF
    _ ≤ ∫⁻ z, ENNReal.ofReal |z.1| ∂ρ := lintegral_mono fun z ↦ by
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      apply (dist_pi_le_iff (abs_nonneg _)).2
      intro j
      simp [F]
    _ = ∫⁻ d : ℝ, ENNReal.ofReal |d| ∂gaussianReal 0 v := by
      rw [MeasureTheory.lintegral_prod _ (by fun_prop)]
      simp only [MeasureTheory.lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (∫ d : ℝ, |d| ∂gaussianReal 0 v) := by
      exact (ofReal_integral_eq_lintegral_ofReal
        ((memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).integrable (by norm_num)).norm
        (ae_of_all _ (fun x ↦ norm_nonneg x))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (gaussian_abs_moment_le v)

/-- For strict feedback, the original interacting-particle W1 error is bounded
uniformly in time by `sqrt(b²s²/(N(1-b²)))` in the native finite-product maximum metric.
The same bound applies to every injected coordinate set, including the full population. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "uniform-in-time sqrt(b²s²/(N(1-b²)))")]
theorem particle_projection_uniform_bound (m : ℝ) (s b : ℝ≥0) (hb : b < 1) (n : ℕ) (e : J ↪ I) :
    wassersteinOneEDist ((particleLaw (I := I) m s b n).map (fun x j ↦ x (e j)))
      (product (I := J) m s) ≤ ENNReal.ofReal
        (Real.sqrt ((b : ℝ) ^ 2 * (s : ℝ) ^ 2 / (1 - (b : ℝ) ^ 2) / Fintype.card I)) := by
  apply (particle_projection_wasserstein_le m s b n e).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have h := errorVariance_bound (I := I) s b hb n
  have hb2 : b ^ 2 ≤ 1 := le_of_lt (pow_lt_one₀ (by positivity) hb (by norm_num))
  have hc : (errorVariance (I := I) s b n : ℝ) ≤
      (b : ℝ) ^ 2 * ((s : ℝ) ^ 2 / Fintype.card I) / (1 - (b : ℝ) ^ 2) := by
    have hc := (NNReal.coe_le_coe).2 h
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_sub hb2,
      NNReal.coe_one, NNReal.coe_natCast] using hc
  convert hc using 1
  ring

/-- For every fixed number of coordinates and every time schedule, the original
interacting-particle W1 error to the intended product law vanishes as population size
grows. Strict feedback and the derived uniform time bound establish quantitative chaos. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "fixed-coordinate W1 chaos for every time schedule")]
theorem particle_chaos (m : ℝ) (s b : ℝ≥0) (hb : b < 1) (k : ℕ) (time : ℕ → ℕ) :
    Tendsto (fun N ↦ wassersteinOneEDist
      ((particleLaw (I := Fin (k + N + 1)) m s b (time N)).map
        (fun x j ↦ x (firstCoordinates k N j)))
      (product (I := Fin k) m s)) atTop (𝓝 0) := by
  have hdiv := (tendsto_const_div_atTop_nhds_zero_nat
      ((b : ℝ) ^ 2 * (s : ℝ) ^ 2 / (1 - (b : ℝ) ^ 2))).comp
    (show Tendsto (fun N : ℕ ↦ k + N + 1) atTop atTop by
      exact tendsto_atTop_mono (fun N ↦ by dsimp; omega) tendsto_id)
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (Real.sqrt
      ((b : ℝ) ^ 2 * (s : ℝ) ^ 2 / (1 - (b : ℝ) ^ 2) / (k + N + 1)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Real.sqrt_zero,
      ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    (fun N ↦ by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      particle_projection_uniform_bound m s b hb (time N) (firstCoordinates k N))

/-- The actual original fixed-coordinate native probabilities converge weakly to
the independent Gaussian population for every time schedule as population size grows.
All projected laws inhabit the same fixed finite-coordinate space. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "native weak fixed-coordinate chaos for every time schedule")]
theorem particle_weak_chaos (m : ℝ) (s b : ℝ≥0) (hb : b < 1) (k : ℕ) (time : ℕ → ℕ) :
    Tendsto (fun N ↦ ((particleLaw (I := Fin (k + N + 1)) m s b (time N)).map
        (fun x j ↦ x (firstCoordinates k N j))).toProbabilityMeasure)
      atTop (𝓝 (product (I := Fin k) m s).toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_of_wassersteinOneEDist
  simpa only [Measure.coe_toProbabilityMeasure] using particle_chaos m s b hb k time

end OptimizationDynamics.GaussianParticles
