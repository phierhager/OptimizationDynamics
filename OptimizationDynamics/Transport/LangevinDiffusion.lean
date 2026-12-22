/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Sampling.GaussianGibbs
public import OptimizationDynamics.Probability.BrownianMotion
import Mathlib.Probability.Independence.CharacteristicFunction
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoTriangle
import OptimizationDynamics.Meta.Provenance

/-!
# Continuous-time overdamped Langevin diffusion and invariant Gibbs measure

Original quadratic potential parameters `(m, s)` define the overdamped Langevin
drift `-∇U(x) = -(x - m) / s²`. On the canonical continuous-path Wiener space
`(C(ℝ≥0, ℝ), wienerMeasure)`, the explicit Duhamel Ornstein–Uhlenbeck path
construction gives an adapted continuous process solving the pathwise Langevin
integral equation at every time and uniquely among continuous paths.

Riemann-sum approximations and Brownian increment independence identify its exact
Gaussian transition laws via characteristic functions. The resulting Markov
transition semigroup obeys Chapman–Kolmogorov composition, preserves the original
normalized Gibbs measure `GaussianSampling.gibbs m s` at every time `t ≥ 0`, and
contracts `W₂²` exponentially at rate `exp(-2t/s²)` from every initial measure.

This treats the continuous-time one-dimensional overdamped Langevin diffusion
for quadratic potentials; general nonquadratic diffusions require separate stochastic
integration machinery.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Function Set
open scoped ENNReal NNReal Topology BigOperators

namespace OptimizationDynamics.Transport.Langevin

/-- The gradient `∇U(x) = (x - m) / s²` of the original quadratic potential
`GaussianSampling.potential m s`. -/
def langevinDrift (m : ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  (x - m) / (s : ℝ) ^ 2

/-- The gradient drift is indeed the derivative of `GaussianSampling.potential m s`. -/
@[folklore]
theorem hasDerivAt_potential (m : ℝ) (s : ℝ≥0) (x : ℝ) :
    HasDerivAt (GaussianSampling.potential m s) (langevinDrift m s x) x := by
  unfold GaussianSampling.potential langevinDrift
  have h : HasDerivAt (fun y : ℝ ↦ (y - m) ^ 2 / (2 * (s : ℝ) ^ 2))
      ((2 : ℕ) * (x - m) ^ (2 - 1) * 1 / (2 * (s : ℝ) ^ 2)) x :=
    (((hasDerivAt_id x).sub_const m).pow 2).div_const (2 * (s : ℝ) ^ 2)
  convert h using 1
  ring

/-- The Duhamel exponential-weighted Brownian integral `∫₀ᵗ exp(-θ(t - u)) ω(u) du`. -/
def ouNoiseIntegral (θ : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-θ * ((t : ℝ) - u)) * ω u.toNNReal

/-- The stochastic convolution `ω(t) - θ ∫₀ᵗ exp(-θ(t - u)) ω(u) du`, equal to the
stochastic integral `∫₀ᵗ exp(-θ(t - u)) dω(u)` by integration by parts. -/
def ouNoiseTerm (θ : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ω t - θ * ouNoiseIntegral θ t ω

/-- The constructed continuous-time overdamped Langevin diffusion driven by the
canonical Wiener path `ω`, starting at `x₀` for potential `GaussianSampling.potential m s`. -/
def langevinDiffusion (m : ℝ) (s : ℝ≥0) (x₀ : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  m + Real.exp (-((s : ℝ) ^ 2)⁻¹ * (t : ℝ)) * (x₀ - m) +
    Real.sqrt 2 * ouNoiseTerm ((s : ℝ) ^ 2)⁻¹ t ω

private lemma riemann_sum_tendsto {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Tendsto (fun n : ℕ ↦ (T / (n + 1 : ℕ)) *
        ∑ k : Fin (n + 1), f (((k : ℝ) / (n + 1 : ℕ)) * T))
      atTop (𝓝 (∫ u in (0 : ℝ)..T, f u)) := by
  have hf_uc : UniformContinuousOn f (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2T : 0 < ε / (2 * T) := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / (2 * T)) hε2T
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδpos hT)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep_lt : T / (n + 1 : ℕ) < δ := by
    have h1 : (1 : ℝ) / (n + 1 : ℕ) ≤ 1 / (N + 1 : ℕ) := by gcongr
    have h2 : (1 : ℝ) / (n + 1 : ℕ) < δ / T := h1.trans_lt (by simpa using hN)
    calc
      T / (n + 1 : ℕ) = (1 / (n + 1 : ℕ)) * T := by ring
      _ < (δ / T) * T := mul_lt_mul_of_pos_right h2 hT
      _ = δ := div_mul_cancel₀ _ hT.ne'
  let grid (k : ℕ) : ℝ := ((k : ℝ) / (n + 1 : ℕ)) * T
  have hgrid_mem {u : ℝ} {k : ℕ} (hk : k < n + 1)
      (hu : u ∈ Set.Icc (grid k) (grid (k + 1))) :
      u ∈ Set.Icc 0 T := by
    refine ⟨le_trans ?_ hu.1, le_trans hu.2 ?_⟩
    · dsimp [grid]; positivity
    · dsimp [grid]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      calc
        (((k + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) * T ≤ 1 * T := by
          gcongr
          exact div_le_one_of_le₀ hk1 (by positivity)
        _ = T := one_mul _
  have hgridk_mem (k : ℕ) (hk : k < n + 1) : grid k ∈ Set.Icc 0 T :=
    hgrid_mem hk ⟨le_rfl, by dsimp [grid]; gcongr; linarith⟩
  have hgrid_int (k : ℕ) (hk : k < n + 1) : IntervalIntegrable f volume (grid k) (grid (k + 1)) :=
    (hf.mono fun u hu ↦ by
      rw [Set.uIcc_of_le (by dsimp [grid]; gcongr; linarith)] at hu
      exact hgrid_mem hk hu).intervalIntegrable
  have hsplit : (∫ u in (0 : ℝ)..T, f u) =
      ∑ k : Fin (n + 1), ∫ u in grid k.val..grid (k.val + 1), f u := by
    have hsum_int : (∑ k ∈ Finset.range (n + 1), ∫ u in grid k..grid (k + 1), f u) =
        ∫ u in grid 0..grid (n + 1), f u :=
      intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        hgrid_int k hk
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ u in grid k..grid (k + 1), f u), hsum_int]
    have hg0 : grid 0 = 0 := by simp [grid]
    have hgN : grid (n + 1) = T := by dsimp [grid]; field_simp
    rw [hg0, hgN]
  have hsum_eq : (T / (n + 1 : ℕ)) * ∑ k : Fin (n + 1), f (grid k.val) =
      ∑ k : Fin (n + 1), ∫ _u in grid k.val..grid (k.val + 1), f (grid k.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (T / _)]
    have hdiff : grid (k.val + 1) - grid k.val = T / (n + 1 : ℕ) := by
      dsimp [grid]; push_cast; ring
    rw [hdiff, mul_comm]
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  calc
    |∑ k : Fin (n + 1), ((∫ u in grid k.val..grid (k.val + 1), f (grid k.val)) -
        ∫ u in grid k.val..grid (k.val + 1), f u)| ≤
        ∑ k : Fin (n + 1), |(∫ u in grid k.val..grid (k.val + 1), f (grid k.val)) -
          ∫ u in grid k.val..grid (k.val + 1), f u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (n + 1), (ε / (2 * T)) * (T / (n + 1 : ℕ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk_le : grid k.val ≤ grid (k.val + 1) := by dsimp [grid]; gcongr; linarith
        rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hgrid_int k.val k.isLt)]
        have hbound : ∀ u ∈ Set.uIoc (grid k.val) (grid (k.val + 1)),
            ‖f (grid k.val) - f u‖ ≤ ε / (2 * T) := by
          intro u hu
          rw [Set.uIoc_of_le hk_le] at hu
          have hud : dist (grid k.val) u < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le), neg_sub]
            calc
              u - grid k.val ≤ grid (k.val + 1) - grid k.val := sub_le_sub_right hu.2 _
              _ = T / (n + 1 : ℕ) := by dsimp [grid]; push_cast; ring
              _ < δ := hstep_lt
          exact (hδ (grid k.val) (hgridk_mem k.val k.isLt) u
            (hgrid_mem k.isLt ⟨hu.1.le, hu.2⟩) hud).le
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        have hdiff : |grid (k.val + 1) - grid k.val| = T / (n + 1 : ℕ) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hk_le)]
          dsimp [grid]; push_cast; ring
        rwa [Real.norm_eq_abs, hdiff] at hle
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp
    _ < ε := half_lt_self hε

private lemma continuous_ouKernel_integrand (θ : ℝ) (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun u : ℝ ↦ Real.exp (θ * u) * ω u.toNNReal) := by
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
  exact ω.continuous.comp continuous_real_toNNReal

private lemma ouNoiseIntegral_eq_mul (θ : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    ouNoiseIntegral θ t ω =
      Real.exp (-θ * (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (θ * u) * ω u.toNNReal := by
  unfold ouNoiseIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma hasDerivAt_ouNoiseIntegral (θ : ℝ) (ω : C(ℝ≥0, ℝ)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (-θ * r) *
        ∫ u in (0 : ℝ)..r, Real.exp (θ * u) * ω u.toNNReal)
      (ω t.toNNReal - θ * (Real.exp (-θ * t) *
        ∫ u in (0 : ℝ)..t, Real.exp (θ * u) * ω u.toNNReal)) t := by
  have hcont := continuous_ouKernel_integrand θ ω
  have hI : HasDerivAt (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, Real.exp (θ * u) * ω u.toNNReal)
      (Real.exp (θ * t) * ω t.toNNReal) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  have hE : HasDerivAt (fun r : ℝ ↦ Real.exp (-θ * r)) (Real.exp (-θ * t) * (-θ)) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -θ * r) (-θ) t := by
      simpa using (hasDerivAt_id t).const_mul (-θ)
    exact hlin.exp
  convert hE.mul hI using 1
  rw [← mul_assoc (Real.exp (-θ * t)), ← Real.exp_add]
  have hzero : -θ * t + θ * t = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]
  ring

/-- Sample paths of the constructed Langevin diffusion are continuous on `[0, ∞)`
for every starting point and every continuous Wiener path. -/
@[folklore]
theorem langevinDiffusion_continuous (m : ℝ) (s : ℝ≥0) (x₀ : ℝ) (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ langevinDiffusion m s x₀ t ω) := by
  unfold langevinDiffusion ouNoiseTerm
  refine Continuous.add ?_ (continuous_const.mul ?_)
  · refine continuous_const.add ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val)).mul continuous_const
  · refine ω.continuous.sub (continuous_const.mul ?_)
    have hEq : (fun t : ℝ≥0 ↦ ouNoiseIntegral ((s : ℝ) ^ 2)⁻¹ t ω) =
        fun t : ℝ≥0 ↦ Real.exp (-((s : ℝ) ^ 2)⁻¹ * (t : ℝ)) *
          ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (((s : ℝ) ^ 2)⁻¹ * u) * ω u.toNNReal :=
      funext fun t ↦ ouNoiseIntegral_eq_mul _ t ω
    rw [hEq]
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul ?_
    exact (intervalIntegral.continuous_primitive (fun a b ↦
      (continuous_ouKernel_integrand _ ω).intervalIntegrable a b) 0).comp
      continuous_subtype_val

/-- The constructed Langevin diffusion is adapted to `wienerFiltration` at every time `t`. -/
@[folklore]
theorem langevinDiffusion_stronglyAdapted (m : ℝ) (s : ℝ≥0) (x₀ : ℝ) :
    StronglyAdapted wienerFiltration (langevinDiffusion m s x₀) := by
  intro t
  let θ : ℝ := ((s : ℝ) ^ 2)⁻¹
  have hω_eval (u : ℝ≥0) (hu : u ≤ t) :
      StronglyMeasurable[wienerFiltration t] (fun ω : C(ℝ≥0, ℝ) ↦ ω u) :=
    (wiener_coordinates_martingale.stronglyAdapted u).mono (wienerFiltration.mono hu)
  have hint_sm : StronglyMeasurable[wienerFiltration t]
      (fun ω : C(ℝ≥0, ℝ) ↦ ouNoiseIntegral θ t ω) := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [ouNoiseIntegral, NNReal.coe_zero, intervalIntegral.integral_same]
      exact stronglyMeasurable_const
    · have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      let approx (n : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
        ((t : ℝ) / (n + 1 : ℕ)) * ∑ k : Fin (n + 1),
          Real.exp (-θ * ((t : ℝ) - ((k : ℝ) / (n + 1 : ℕ)) * (t : ℝ))) *
            ω (((k : ℝ≥0) / (n + 1 : ℕ)) * t)
      have happrox_sm (n : ℕ) : StronglyMeasurable[wienerFiltration t] (approx n) := by
        refine StronglyMeasurable.const_mul ?_ _
        refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ StronglyMeasurable.const_mul ?_ _
        apply hω_eval
        have hk : (k : ℝ≥0) ≤ ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast (Nat.le_of_lt k.isLt)
        calc
          ((k : ℝ≥0) / (n + 1 : ℕ)) * t ≤ 1 * t := by
            gcongr
            exact div_le_one_of_le₀ hk (by positivity)
          _ = t := one_mul t
      have hlim : Tendsto approx atTop (𝓝 (fun ω ↦ ouNoiseIntegral θ t ω)) := by
        rw [tendsto_pi_nhds]
        intro ω
        let f (u : ℝ) : ℝ := Real.exp (-θ * ((t : ℝ) - u)) * ω u.toNNReal
        have hf : Continuous f :=
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
            (ω.continuous.comp continuous_real_toNNReal)
        have hrie := riemann_sum_tendsto htpos hf.continuousOn
        have hint_eq : (∫ u in (0 : ℝ)..(t : ℝ), f u) = ouNoiseIntegral θ t ω := rfl
        rw [hint_eq] at hrie
        refine hrie.congr fun n ↦ ?_
        dsimp [approx, f]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 2
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal']
        rw [max_eq_left (by positivity)]
      exact stronglyMeasurable_of_tendsto atTop happrox_sm hlim
  unfold langevinDiffusion ouNoiseTerm
  refine StronglyMeasurable.add ?_ (StronglyMeasurable.const_mul ?_ _)
  · exact stronglyMeasurable_const
  · exact (hω_eval t le_rfl).sub (hint_sm.const_mul _)

/-- Exact pathwise Langevin integral equation for every Wiener path with `ω 0 = 0`,
proved via the Fundamental Theorem of Calculus on the Duhamel convolution. -/
@[folklore]
theorem langevinDiffusion_sde_of_zero {m : ℝ} {s : ℝ≥0} {x₀ : ℝ} {ω : C(ℝ≥0, ℝ)}
    (hω0 : ω 0 = 0) (t : ℝ≥0) :
    langevinDiffusion m s x₀ t ω =
      x₀ - (∫ u in (0 : ℝ)..(t : ℝ),
          langevinDrift m s (langevinDiffusion m s x₀ u.toNNReal ω)) +
        Real.sqrt 2 * ω t := by
  let θ : ℝ := ((s : ℝ) ^ 2)⁻¹
  let J (r : ℝ) : ℝ :=
    Real.exp (-θ * r) * ∫ u in (0 : ℝ)..r, Real.exp (θ * u) * ω u.toNNReal
  have hJ0 : J 0 = 0 := by simp [J]
  have hJ_cont : Continuous J :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (intervalIntegral.continuous_primitive (fun a b ↦
        (continuous_ouKernel_integrand θ ω).intervalIntegrable a b) 0)
  have hJ_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt J (ω r.toNNReal - θ * J r) r :=
    fun r _ ↦ hasDerivAt_ouNoiseIntegral θ ω r
  have hJ_int : IntervalIntegrable (fun r ↦ ω r.toNNReal - θ * J r) volume 0 (t : ℝ) :=
    ((ω.continuous.comp continuous_real_toNNReal).sub (hJ_cont.const_mul θ)).intervalIntegrable
      0 (t : ℝ)
  have hJ_ftc : (∫ r in (0 : ℝ)..(t : ℝ), (ω r.toNNReal - θ * J r)) = J (t : ℝ) - J 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ hJ_deriv r hr) hJ_int
  have hE_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-θ * u) * (x₀ - m))
        (Real.exp (-θ * r) * (-θ) * (x₀ - m)) r := by
    intro r _
    have hlin : HasDerivAt (fun u : ℝ ↦ -θ * u) (-θ) r := by
      simpa using (hasDerivAt_id r).const_mul (-θ)
    exact (hlin.exp).mul_const (x₀ - m)
  have hE_int : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-θ * r) * (-θ) * (x₀ - m))
      volume 0 (t : ℝ) := by
    have hc : Continuous (fun r : ℝ ↦ Real.exp (-θ * r) * (-θ) * (x₀ - m)) := by fun_prop
    exact hc.intervalIntegrable 0 (t : ℝ)
  have hE_ftc : (∫ r in (0 : ℝ)..(t : ℝ), (Real.exp (-θ * r) * (-θ) * (x₀ - m))) =
      Real.exp (-θ * (t : ℝ)) * (x₀ - m) - (x₀ - m) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv hE_int
  have hI_eq : (∫ u in (0 : ℝ)..(t : ℝ),
      langevinDrift m s (langevinDiffusion m s x₀ u.toNNReal ω)) =
      (x₀ - m) * (1 - Real.exp (-θ * (t : ℝ))) +
        θ * Real.sqrt 2 * J (t : ℝ) := by
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ),
        langevinDrift m s (langevinDiffusion m s x₀ u.toNNReal ω) =
          -(Real.exp (-θ * u) * (-θ) * (x₀ - m)) +
            (θ * Real.sqrt 2) * (ω u.toNNReal - θ * J u) := by
      intro u hu
      unfold langevinDrift langevinDiffusion ouNoiseTerm
      change (m + Real.exp (-θ * (u.toNNReal : ℝ)) * (x₀ - m) +
          Real.sqrt 2 * (ω u.toNNReal - θ * ouNoiseIntegral θ u.toNNReal ω) - m) * θ = _
      rw [ouNoiseIntegral_eq_mul, Real.coe_toNNReal _ hu.1]
      dsimp only [J]
      ring
    have hcongr : (∫ u in (0 : ℝ)..(t : ℝ),
        langevinDrift m s (langevinDiffusion m s x₀ u.toNNReal ω)) =
        ∫ u in (0 : ℝ)..(t : ℝ),
          (-(Real.exp (-θ * u) * (-θ) * (x₀ - m)) +
            (θ * Real.sqrt 2) * (ω u.toNNReal - θ * J u)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu
      exact hpt u hu
    rw [hcongr, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hE_ftc, hJ_ftc, hJ0]
      ring
    · exact hE_int.neg
    · exact hJ_int.const_mul (θ * Real.sqrt 2)
  rw [hI_eq]
  unfold langevinDiffusion ouNoiseTerm
  change m + Real.exp (-θ * (t : ℝ)) * (x₀ - m) +
      Real.sqrt 2 * (ω t - θ * ouNoiseIntegral θ t ω) = _
  rw [ouNoiseIntegral_eq_mul]
  dsimp only [J]
  have _ := hω0
  ring

/-- Almost surely under `wienerMeasure`, the constructed Langevin diffusion solves the
exact continuous-time overdamped Langevin SDE integral equation at all times `t ≥ 0`. -/
@[main_result, folklore]
theorem langevinDiffusion_sde (m : ℝ) (s : ℝ≥0) (x₀ : ℝ) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t : ℝ≥0,
      langevinDiffusion m s x₀ t ω =
        x₀ - (∫ u in (0 : ℝ)..(t : ℝ),
            langevinDrift m s (langevinDiffusion m s x₀ u.toNNReal ω)) +
          Real.sqrt 2 * ω t := by
  filter_upwards [isBrownianReal_wienerMeasure.toIsPreBrownianReal.eval_zero_ae_eq_zero]
    with ω hω0 t
  exact langevinDiffusion_sde_of_zero hω0 t

/-- Any continuous path satisfying the same overdamped Langevin integral equation driven by `ω`
must coincide identically with `langevinDiffusion m s x₀ · ω`. -/
@[folklore]
theorem langevinDiffusion_unique {m : ℝ} {s : ℝ≥0} {x₀ : ℝ} {ω : C(ℝ≥0, ℝ)}
    (hω0 : ω 0 = 0) {Y : ℝ≥0 → ℝ} (hYc : Continuous Y)
    (hYsde : ∀ t : ℝ≥0, Y t =
      x₀ - (∫ u in (0 : ℝ)..(t : ℝ), langevinDrift m s (Y u.toNNReal)) + Real.sqrt 2 * ω t) :
    Y = fun t ↦ langevinDiffusion m s x₀ t ω := by
  let θ : ℝ := ((s : ℝ) ^ 2)⁻¹
  let Z (r : ℝ) : ℝ := Y r.toNNReal - langevinDiffusion m s x₀ r.toNNReal ω
  have hZc : Continuous Z :=
    (hYc.comp continuous_real_toNNReal).sub
      ((langevinDiffusion_continuous m s x₀ ω).comp continuous_real_toNNReal)
  have hZeq (r : ℝ) (hr : 0 ≤ r) :
      Z r = -θ * ∫ u in (0 : ℝ)..r, Z u := by
    have hY := hYsde r.toNNReal
    have hX := langevinDiffusion_sde_of_zero (m := m) (s := s) (x₀ := x₀) hω0 r.toNNReal
    rw [Real.coe_toNNReal r hr] at hY hX
    dsimp only [Z]
    rw [hY, hX]
    have hsub : (∫ u in (0 : ℝ)..r, langevinDrift m s (Y u.toNNReal)) -
        (∫ u in (0 : ℝ)..r, langevinDrift m s (langevinDiffusion m s x₀ u.toNNReal ω)) =
        ∫ u in (0 : ℝ)..r, θ * (Y u.toNNReal - langevinDiffusion m s x₀ u.toNNReal ω) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun u _ ↦ ?_
        unfold langevinDrift
        change (Y u.toNNReal - m) * θ - (langevinDiffusion m s x₀ u.toNNReal ω - m) * θ = _
        ring
      · have hc1 : Continuous (fun u : ℝ ↦ (Y u.toNNReal - m) / (s : ℝ) ^ 2) := by fun_prop
        exact hc1.intervalIntegrable _ _
      · have hc2 : Continuous (fun u : ℝ ↦
            (langevinDiffusion m s x₀ u.toNNReal ω - m) / (s : ℝ) ^ 2) := by
          have := langevinDiffusion_continuous m s x₀ ω
          fun_prop
        exact hc2.intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  let W (r : ℝ) : ℝ := -θ * ∫ u in (0 : ℝ)..r, Z u
  have hW0 : W 0 = 0 := by simp [W]
  have hW_deriv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasFDerivWithinAt (fun u ↦ Real.exp (θ * u) * W u) (0 : ℝ →L[ℝ] ℝ) (Set.Ici 0) r := by
    intro r hr
    have hI : HasDerivAt (fun t : ℝ ↦ -θ * ∫ u in (0 : ℝ)..t, Z u) (-θ * Z r) r :=
      (intervalIntegral.integral_hasDerivAt_right (hZc.intervalIntegrable 0 r)
        (hZc.stronglyMeasurableAtFilter volume (𝓝 r)) hZc.continuousAt).const_mul (-θ)
    have hW_at : HasDerivWithinAt W (-θ * W r) (Set.Ici 0) r := by
      rw [hZeq r hr] at hI
      exact hI.hasDerivWithinAt
    have hE : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (θ * u)) (Real.exp (θ * r) * θ)
        (Set.Ici 0) r := by
      have hlin : HasDerivAt (fun u : ℝ ↦ θ * u) θ r := by
        simpa using (hasDerivAt_id r).const_mul θ
      exact hlin.exp.hasDerivWithinAt
    have hmul : HasDerivWithinAt (fun u ↦ Real.exp (θ * u) * W u) 0 (Set.Ici 0) r := by
      convert hE.mul hW_at using 1
      ring
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hmul.hasFDerivWithinAt
  funext t
  have hbound : ‖Real.exp (θ * (t : ℝ)) * W (t : ℝ) - Real.exp (θ * 0) * W 0‖ ≤
      0 * ‖(t : ℝ) - 0‖ :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hW_deriv
      (fun _ _ ↦ by simp) (Set.mem_Ici.mpr le_rfl) (NNReal.coe_nonneg t)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hW0, mul_zero, mul_eq_zero] at hbound
  have hWzero : W (t : ℝ) = 0 := hbound.resolve_left (Real.exp_ne_zero _)
  have hZt := hZeq (t : ℝ) (NNReal.coe_nonneg t)
  change Z (t : ℝ) = W (t : ℝ) at hZt
  rw [hWzero] at hZt
  dsimp only [Z] at hZt
  rw [Real.toNNReal_coe] at hZt
  exact sub_eq_zero.mp hZt

private lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have hderiv : ∀ x ∈ Set.Iic (0 : ℝ),
      HasFDerivWithinAt Real.exp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))
        (Set.Iic 0) x := by
    intro x _
    exact (Real.hasDerivAt_exp x).hasDerivWithinAt.hasFDerivWithinAt
  have hbound : ∀ x ∈ Set.Iic (0 : ℝ),
      ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x)‖ ≤ 1 := by
    intro x hx
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro v
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos x).le]
    simpa only [one_mul] using mul_le_of_le_one_right (abs_nonneg v) (Real.exp_le_one_iff.mpr hx)
  have h := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hb ha
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma ouNoiseTerm_hasLaw_pos {θ : ℝ} (hθ : 0 < θ) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (ouNoiseTerm θ t)
      (gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-2 * θ * (t : ℝ))) / (2 * θ))))
      wienerMeasure := by
  have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hvar_nn : 0 ≤ (1 - Real.exp (-2 * θ * (t : ℝ))) / (2 * θ) :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
      nlinarith))) (by positivity)
  let T : ℝ := t
  let grid (n k : ℕ) : ℝ≥0 := ((k : ℝ≥0) / (n + 1 : ℕ)) * t
  let weight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
    1 - θ * (T / (n + 1 : ℕ)) * ∑ k : Fin (n + 1),
      if j.val < k.val then Real.exp (-θ * (T - ((k.val : ℝ) / (n + 1 : ℕ)) * T)) else 0
  let approxSum (n : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
    ∑ j : Fin (n + 1), weight n j * (ω (grid n (j.val + 1)) - ω (grid n j.val))
  have hgrid_mono (n : ℕ) : Monotone (fun k : Fin (n + 2) ↦ grid n k.val) := by
    intro a b hab
    dsimp [grid]
    gcongr
    exact Nat.cast_le.mpr hab
  have hsum_eq (n : ℕ) (ω : C(ℝ≥0, ℝ)) (hω0 : ω 0 = 0) :
      approxSum n ω = ω t - θ * ((T / (n + 1 : ℕ)) * ∑ k : Fin (n + 1),
        Real.exp (-θ * (T - ((k.val : ℝ) / (n + 1 : ℕ)) * T)) * ω (grid n k.val)) := by
    let Δ (j : Fin (n + 1)) : ℝ := ω (grid n (j.val + 1)) - ω (grid n j.val)
    let e (k : Fin (n + 1)) : ℝ := Real.exp (-θ * (T - ((k.val : ℝ) / (n + 1 : ℕ)) * T))
    have htele (m : ℕ) (_hm : m ≤ n + 1) :
        (∑ j ∈ Finset.range m, (ω (grid n (j + 1)) - ω (grid n j))) = ω (grid n m) := by
      have hsub := Finset.sum_range_sub (fun j ↦ ω (grid n j)) m
      have hg0 : grid n 0 = 0 := by simp [grid]
      rw [hg0, hω0, sub_zero] at hsub
      exact hsub
    have hfull : (∑ j : Fin (n + 1), Δ j) = ω t := by
      have hf' : (∑ j : Fin (n + 1), Δ j) =
          ∑ j ∈ Finset.range (n + 1), (ω (grid n (j + 1)) - ω (grid n j)) :=
        Fin.sum_univ_eq_sum_range (fun j ↦ ω (grid n (j + 1)) - ω (grid n j)) (n + 1)
      rw [hf']
      have h := htele (n + 1) le_rfl
      have hgn : grid n (n + 1) = t := by
        apply NNReal.coe_injective
        dsimp [grid]
        field_simp
      rwa [hgn] at h
    have hpartial (k : Fin (n + 1)) :
        (∑ j : Fin (n + 1), if j.val < k.val then Δ j else 0) = ω (grid n k.val) := by
      have h1 : (∑ j : Fin (n + 1), if j.val < k.val then Δ j else 0) =
          ∑ j ∈ Finset.range k.val, (ω (grid n (j + 1)) - ω (grid n j)) := by
        have hf' : (∑ j : Fin (n + 1), if j.val < k.val then Δ j else 0) =
            ∑ j ∈ Finset.range (n + 1),
              (if j < k.val then ω (grid n (j + 1)) - ω (grid n j) else 0) :=
          Fin.sum_univ_eq_sum_range
            (fun j ↦ if j < k.val then ω (grid n (j + 1)) - ω (grid n j) else 0) (n + 1)
        rw [hf', ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans k.isLt, h⟩⟩
      rw [h1]
      exact htele k.val k.isLt.le
    calc
      approxSum n ω = ∑ j : Fin (n + 1), (Δ j - θ * (T / (n + 1 : ℕ)) *
          ∑ k : Fin (n + 1), (if j.val < k.val then e k else 0) * Δ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [weight, Δ, e]
        rw [sub_mul, one_mul, Finset.mul_sum]
        congr 1
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      _ = (∑ j : Fin (n + 1), Δ j) - θ * (T / (n + 1 : ℕ)) *
          ∑ k : Fin (n + 1), e k * ∑ j : Fin (n + 1),
            (if j.val < k.val then Δ j else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      _ = ω t - θ * ((T / (n + 1 : ℕ)) * ∑ k : Fin (n + 1), e k * ω (grid n k.val)) := by
        rw [hfull]
        simp_rw [hpartial]
        ring
  have hpointwise : ∀ᵐ ω ∂wienerMeasure,
      Tendsto (fun n ↦ approxSum n ω) atTop (𝓝 (ouNoiseTerm θ t ω)) := by
    filter_upwards [isBrownianReal_wienerMeasure.toIsPreBrownianReal.eval_zero_ae_eq_zero]
      with ω hω0
    let f (u : ℝ) : ℝ := Real.exp (-θ * (T - u)) * ω u.toNNReal
    have hf : Continuous f :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (ω.continuous.comp continuous_real_toNNReal)
    have hrie := riemann_sum_tendsto htpos hf.continuousOn
    have hint_eq : (∫ u in (0 : ℝ)..T, f u) = ouNoiseIntegral θ t ω := rfl
    rw [hint_eq] at hrie
    have hlim := (tendsto_const_nhds (x := ω t)).sub (hrie.const_mul θ)
    refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [hsum_eq n ω hω0]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [f, grid]
    congr 2
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal']
    rw [max_eq_left (by positivity)]
  have hchar_approx (n : ℕ) (ξ : ℝ) :
      charFun (wienerMeasure.map (approxSum n)) ξ =
        Complex.exp (- ↑((T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), weight n j ^ 2) *
          (ξ : ℂ) ^ 2 / 2) := by
    let g : Fin (n + 2) → ℝ≥0 := fun k ↦ grid n k.val
    let inc (j : Fin (n + 1)) (ω : C(ℝ≥0, ℝ)) : ℝ :=
      ω (g j.succ) - ω (g j.castSucc)
    have hIndep : iIndepFun inc wienerMeasure :=
      isBrownianReal_wienerMeasure.hasIndepIncrements (n + 1) g (hgrid_mono n)
    have hIndepW : iIndepFun (fun j ω ↦ weight n j * inc j ω) wienerMeasure :=
      hIndep.comp (fun j x ↦ weight n j * x) (fun _ ↦ by fun_prop)
    have hmW (j : Fin (n + 1)) : AEMeasurable (fun ω : C(ℝ≥0, ℝ) ↦ weight n j * inc j ω)
        wienerMeasure := by
      dsimp [inc]
      fun_prop
    have hcf := congrFun (hIndepW.charFun_map_fun_sum_eq_prod hmW) ξ
    have happrox_fun : approxSum n = fun ω ↦ ∑ j : Fin (n + 1), weight n j * inc j ω := rfl
    rw [← happrox_fun] at hcf
    rw [hcf]
    have hfactor (j : Fin (n + 1)) :
        charFun (wienerMeasure.map (fun ω ↦ weight n j * inc j ω)) ξ =
          Complex.exp (- ↑(weight n j ^ 2 * (T / (n + 1 : ℕ))) * (ξ : ℂ) ^ 2 / 2) := by
      have hlaw_inc : HasLaw (inc j) (gaussianReal 0 (t / (n + 1 : ℕ))) wienerMeasure := by
        have hsub := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub
          (g j.succ) (g j.castSucc)
        convert hsub using 2
        apply NNReal.coe_injective
        have hle : g j.castSucc ≤ g j.succ := hgrid_mono n (Fin.castSucc_le_succ j)
        rw [NNReal.coe_div, NNReal.coe_natCast, coe_nndist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
        dsimp [g, grid, T]
        push_cast
        ring
      have hlaw_w : HasLaw (fun ω ↦ weight n j * inc j ω)
          (gaussianReal 0 (Real.toNNReal (weight n j ^ 2) * (t / (n + 1 : ℕ)))) wienerMeasure := by
        refine ⟨hmW j, ?_⟩
        have hcomp : (fun ω : C(ℝ≥0, ℝ) ↦ weight n j * inc j ω) =
            (fun x : ℝ ↦ weight n j * x) ∘ inc j := rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) (by dsimp [inc]; fun_prop),
          hlaw_inc.map_eq, gaussianReal_map_const_mul]
        congr 1
        · ring
        · apply NNReal.coe_injective
          simp only [NNReal.coe_mul, NNReal.coe_mk,
            Real.coe_toNNReal (weight n j ^ 2) (sq_nonneg _)]
      rw [hlaw_w.map_eq, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero]
      congr 2
      have hv : ((Real.toNNReal (weight n j ^ 2) * (t / (n + 1 : ℕ)) : ℝ≥0) : ℝ) =
          weight n j ^ 2 * (T / (n + 1 : ℕ)) := by
        simp [Real.coe_toNNReal _ (sq_nonneg _), T]
      rw [hv]
      push_cast
      ring
    rw [Finset.prod_apply, Finset.prod_congr rfl fun j _ ↦ hfactor j, ← Complex.exp_sum]
    congr 1
    simp_rw [← Finset.sum_div, ← Finset.sum_mul]
    congr 2
    simp_rw [← Complex.ofReal_neg]
    rw [← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, mul_comm]
  have hweight_err (n : ℕ) (j : Fin (n + 1)) :
      |weight n j - Real.exp (-θ * (T - ((j.val : ℝ) / (n + 1 : ℕ)) * T))| ≤
        (θ * T + θ ^ 2 * T ^ 2) / (n + 1 : ℕ) := by
    let tj : ℝ := ((j.val : ℝ) / (n + 1 : ℕ)) * T
    let step : ℝ := T / (n + 1 : ℕ)
    have hstep0 : 0 ≤ step := by dsimp [step]; positivity
    have htj_le : tj ≤ T := by
      dsimp [tj]
      have hj1 : (j.val : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt.le
      calc
        ((j.val : ℝ) / (n + 1 : ℕ)) * T ≤ 1 * T := by
          gcongr; exact div_le_one_of_le₀ hj1 (by positivity)
        _ = T := one_mul T
    have hI_val : 1 - Real.exp (-θ * (T - tj)) =
        ∫ u in tj..T, θ * Real.exp (-θ * (T - u)) := by
      have hderiv : ∀ u ∈ Set.uIcc tj T,
          HasDerivAt (fun r : ℝ ↦ Real.exp (-θ * (T - r))) (Real.exp (-θ * (T - u)) * θ) u := by
        intro u _
        have hlin : HasDerivAt (fun r : ℝ ↦ -θ * (T - r)) θ u := by
          have hd : HasDerivAt (fun r : ℝ ↦ T - r) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub T
          convert hd.const_mul (-θ) using 1
          ring
        exact hlin.exp
      have hcont_d : Continuous (fun u : ℝ ↦ θ * Real.exp (-θ * (T - u))) := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ by simpa only [mul_comm _ θ] using hderiv u hu)
        (hcont_d.intervalIntegrable _ _)
      rw [hftc]
      simp [sub_self]
    let gridR (k : ℕ) : ℝ := ((k : ℝ) / (n + 1 : ℕ)) * T
    have hI_split : (∫ u in tj..T, θ * Real.exp (-θ * (T - u))) =
        ∑ k ∈ Finset.Ico j.val (n + 1),
          ∫ u in gridR k..gridR (k + 1), θ * Real.exp (-θ * (T - u)) := by
      have hcont : Continuous (fun u ↦ θ * Real.exp (-θ * (T - u))) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id)))
      have h0j : (∫ u in (0 : ℝ)..tj, θ * Real.exp (-θ * (T - u))) +
          (∫ u in tj..T, θ * Real.exp (-θ * (T - u))) =
          ∫ u in (0 : ℝ)..T, θ * Real.exp (-θ * (T - u)) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have hfull := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := gridR)
        (f := fun u ↦ θ * Real.exp (-θ * (T - u))) (n := n + 1)
        (fun k _ ↦ hcont.intervalIntegrable _ _)
      have hj_sum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := gridR)
        (f := fun u ↦ θ * Real.exp (-θ * (T - u))) (n := j.val)
        (fun k _ ↦ hcont.intervalIntegrable _ _)
      have hg0 : gridR 0 = 0 := by simp [gridR]
      have hgj : gridR j.val = tj := rfl
      have hgn : gridR (n + 1) = T := by dsimp [gridR]; field_simp
      rw [hg0, hgj] at hj_sum
      rw [hg0, hgn] at hfull
      have hsplit_range : (∑ k ∈ Finset.range (n + 1),
            ∫ u in gridR k..gridR (k + 1), θ * Real.exp (-θ * (T - u))) =
          (∑ k ∈ Finset.range j.val,
            ∫ u in gridR k..gridR (k + 1), θ * Real.exp (-θ * (T - u))) +
          ∑ k ∈ Finset.Ico j.val (n + 1),
            ∫ u in gridR k..gridR (k + 1), θ * Real.exp (-θ * (T - u)) :=
        (Finset.sum_range_add_sum_Ico _ j.isLt.le).symm
      linarith
    have hI_tail : (∫ u in tj..T, θ * Real.exp (-θ * (T - u))) =
        (∫ u in gridR j.val..gridR (j.val + 1), θ * Real.exp (-θ * (T - u))) +
        ∑ k : Fin (n + 1), if j.val < k.val then
          ∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u)) else 0 := by
      rw [hI_split]
      have hico : Finset.Ico j.val (n + 1) = insert j.val (Finset.Ico (j.val + 1) (n + 1)) :=
        (Finset.insert_Ico_succ_left_eq_Ico j.isLt).symm
      rw [hico, Finset.sum_insert (by simp)]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if j.val < k then
        ∫ u in gridR k..gridR (k + 1), θ * Real.exp (-θ * (T - u)) else 0), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    have hhead : |∫ u in gridR j.val..gridR (j.val + 1), θ * Real.exp (-θ * (T - u))| ≤
        θ * step := by
      have hj_le : gridR j.val ≤ gridR (j.val + 1) := by dsimp [gridR]; gcongr; linarith
      have hle : ‖∫ u in gridR j.val..gridR (j.val + 1), θ * Real.exp (-θ * (T - u))‖ ≤
          θ * |gridR (j.val + 1) - gridR j.val| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        rw [Set.uIoc_of_le hj_le] at hu
        have hu_le : u ≤ T := by
          have hk1 : ((j.val + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
          calc
            u ≤ gridR (j.val + 1) := hu.2
            _ = (((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) * T := rfl
            _ ≤ 1 * T := by gcongr; exact div_le_one_of_le₀ hk1 (by positivity)
            _ = T := one_mul T
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ,
          abs_of_pos (Real.exp_pos (-θ * (T - u)))]
        exact mul_le_of_le_one_right hθ.le (Real.exp_le_one_iff.mpr (by nlinarith))
      have hdiff : |gridR (j.val + 1) - gridR j.val| = step := by
        rw [abs_of_nonneg (sub_nonneg.mpr hj_le)]
        dsimp [gridR, step]; push_cast; ring
      rwa [Real.norm_eq_abs, hdiff] at hle
    have hsum_err : |∑ k : Fin (n + 1), (if j.val < k.val then
          ((∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u))) -
            step * (θ * Real.exp (-θ * (T - gridR k.val)))) else 0)| ≤
        θ ^ 2 * T * step := by
      have hterm (k : Fin (n + 1)) (hk : j.val < k.val) :
          |(∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u))) -
            step * (θ * Real.exp (-θ * (T - gridR k.val)))| ≤ θ ^ 2 * step * step := by
        have hk_le : gridR k.val ≤ gridR (k.val + 1) := by dsimp [gridR]; gcongr; linarith
        have hconst : step * (θ * Real.exp (-θ * (T - gridR k.val))) =
            ∫ _u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - gridR k.val)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hdiff : gridR (k.val + 1) - gridR k.val = step := by
            dsimp [gridR, step]; push_cast; ring
          rw [hdiff]
        rw [hconst, ← intervalIntegral.integral_sub]
        · have hle : ‖∫ u in gridR k.val..gridR (k.val + 1),
              (θ * Real.exp (-θ * (T - u)) - θ * Real.exp (-θ * (T - gridR k.val)))‖ ≤
              (θ ^ 2 * step) * |gridR (k.val + 1) - gridR k.val| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
            rw [Set.uIoc_of_le hk_le] at hu
            have hu_le : u ≤ T := by
              have hk1 : ((k.val + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
              calc
                u ≤ gridR (k.val + 1) := hu.2
                _ = (((k.val + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) * T := rfl
                _ ≤ 1 * T := by gcongr; exact div_le_one_of_le₀ hk1 (by positivity)
                _ = T := one_mul T
            have hgk_le : gridR k.val ≤ T := by
              have hk1 : (k.val : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
              calc
                gridR k.val ≤ 1 * T := by
                  dsimp [gridR]; gcongr; exact div_le_one_of_le₀ hk1 (by positivity)
                _ = T := one_mul T
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hθ]
            have hexp := abs_exp_sub_exp_le_of_nonpos
              (a := -θ * (T - u)) (b := -θ * (T - gridR k.val))
              (by nlinarith) (by nlinarith)
            have harg : |-θ * (T - u) - (-θ * (T - gridR k.val))| = θ * (u - gridR k.val) := by
              rw [show -θ * (T - u) - (-θ * (T - gridR k.val)) = θ * (u - gridR k.val) by ring,
                abs_of_nonneg (mul_nonneg hθ.le (sub_nonneg.mpr hu.1.le))]
            rw [harg] at hexp
            have hudiff : u - gridR k.val ≤ step := by
              calc
                u - gridR k.val ≤ gridR (k.val + 1) - gridR k.val := sub_le_sub_right hu.2 _
                _ = step := by dsimp [gridR, step]; push_cast; ring
            calc
              θ * |Real.exp (-θ * (T - u)) - Real.exp (-θ * (T - gridR k.val))| ≤
                  θ * (θ * (u - gridR k.val)) := mul_le_mul_of_nonneg_left hexp hθ.le
              _ ≤ θ * (θ * step) := by gcongr
              _ = θ ^ 2 * step := by ring
          have hdiff : |gridR (k.val + 1) - gridR k.val| = step := by
            rw [abs_of_nonneg (sub_nonneg.mpr hk_le)]
            dsimp [gridR, step]; push_cast; ring
          rwa [Real.norm_eq_abs, hdiff] at hle
        · have hc : Continuous (fun u ↦ θ * Real.exp (-θ * (T - u))) := by fun_prop
          exact hc.intervalIntegrable _ _
        · exact continuous_const.intervalIntegrable _ _
      calc
        |∑ k : Fin (n + 1), (if j.val < k.val then
              ((∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u))) -
                step * (θ * Real.exp (-θ * (T - gridR k.val)))) else 0)| ≤
            ∑ k : Fin (n + 1), |if j.val < k.val then
              ((∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u))) -
                step * (θ * Real.exp (-θ * (T - gridR k.val)))) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (n + 1), θ ^ 2 * step * step := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs with hk
            · exact hterm k hk
            · rw [abs_zero]; positivity
        _ = θ ^ 2 * T * step := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            dsimp [step]; field_simp
    have hdiff_eq : weight n j - Real.exp (-θ * (T - tj)) =
        (∫ u in gridR j.val..gridR (j.val + 1), θ * Real.exp (-θ * (T - u))) +
        ∑ k : Fin (n + 1), (if j.val < k.val then
          ((∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u))) -
            step * (θ * Real.exp (-θ * (T - gridR k.val)))) else 0) := by
      have h1 : weight n j = 1 - ∑ k : Fin (n + 1),
          (if j.val < k.val then step * (θ * Real.exp (-θ * (T - gridR k.val))) else 0) := by
        dsimp [weight, step, gridR]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      rw [h1, show Real.exp (-θ * (T - tj)) = 1 - (1 - Real.exp (-θ * (T - tj))) by ring,
        hI_val, hI_tail]
      have hsub_if : (∑ k : Fin (n + 1), if j.val < k.val then
            ∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u)) else 0) -
            (∑ k : Fin (n + 1), if j.val < k.val then
            step * (θ * Real.exp (-θ * (T - gridR k.val))) else 0) =
          ∑ k : Fin (n + 1), if j.val < k.val then
            ((∫ u in gridR k.val..gridR (k.val + 1), θ * Real.exp (-θ * (T - u))) -
              step * (θ * Real.exp (-θ * (T - gridR k.val)))) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      linarith
    rw [hdiff_eq]
    calc
      |(∫ u in gridR j.val..gridR (j.val + 1), θ * Real.exp (-θ * (T - u))) + _| ≤
          |∫ u in gridR j.val..gridR (j.val + 1), θ * Real.exp (-θ * (T - u))| +
          |∑ k : Fin (n + 1), if j.val < k.val then _ else 0| := abs_add_le _ _
      _ ≤ θ * step + θ ^ 2 * T * step := add_le_add hhead hsum_err
      _ = (θ * T + θ ^ 2 * T ^ 2) / (n + 1 : ℕ) := by dsimp [step]; ring
  have hvar_lim : Tendsto (fun n : ℕ ↦ (T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), weight n j ^ 2)
      atTop (𝓝 ((1 - Real.exp (-2 * θ * T)) / (2 * θ))) := by
    let e (n : ℕ) (j : Fin (n + 1)) : ℝ :=
      Real.exp (-θ * (T - ((j.val : ℝ) / (n + 1 : ℕ)) * T))
    have hrie_sq : Tendsto (fun n : ℕ ↦ (T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), e n j ^ 2)
        atTop (𝓝 ((1 - Real.exp (-2 * θ * T)) / (2 * θ))) := by
      have hf : Continuous (fun u : ℝ ↦ Real.exp (-2 * θ * (T - u))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      have hrie := riemann_sum_tendsto htpos hf.continuousOn
      have hint_val : (∫ u in (0 : ℝ)..T, Real.exp (-2 * θ * (T - u))) =
          (1 - Real.exp (-2 * θ * T)) / (2 * θ) := by
        have hderiv : ∀ u ∈ Set.uIcc 0 T,
            HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * θ * (T - r)) / (2 * θ))
              (Real.exp (-2 * θ * (T - u))) u := by
          intro u _
          have hlin : HasDerivAt (fun r : ℝ ↦ -2 * θ * (T - r)) (2 * θ) u := by
            have hd : HasDerivAt (fun r : ℝ ↦ T - r) (-1) u := by
              simpa using (hasDerivAt_id u).const_sub T
            convert hd.const_mul (-2 * θ) using 1
            ring
          convert (hlin.exp).div_const (2 * θ) using 1
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf.intervalIntegrable _ _)]
        simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
        ring
      rw [hint_val] at hrie
      refine hrie.congr fun n ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [e]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        (T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), (weight n j ^ 2 - e n j ^ 2))
        atTop (𝓝 0) := by
      let C : ℝ := (2 + θ * T) * (θ * T + θ ^ 2 * T ^ 2) * T
      have hC0 : 0 ≤ C := by dsimp [C]; positivity
      refine squeeze_zero_norm (a := fun n : ℕ ↦ C / (n + 1 : ℕ)) ?_ ?_
      · intro n
        have hw_bd (j : Fin (n + 1)) : |weight n j| ≤ 1 + θ * T := by
          have he_bd (k : Fin (n + 1)) :
              Real.exp (-θ * (T - ((k.val : ℝ) / (n + 1 : ℕ)) * T)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hk1 : (k.val : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
            have hle : ((k.val : ℝ) / (n + 1 : ℕ)) * T ≤ T := by
              calc
                ((k.val : ℝ) / (n + 1 : ℕ)) * T ≤ 1 * T := by
                  gcongr; exact div_le_one_of_le₀ hk1 (by positivity)
                _ = T := one_mul T
            nlinarith
          have hs_bd : |∑ k : Fin (n + 1), if j.val < k.val then
              Real.exp (-θ * (T - ((k.val : ℝ) / (n + 1 : ℕ)) * T)) else 0| ≤
              (n + 1 : ℕ) := by
            calc
              |∑ k : Fin (n + 1), _| ≤ ∑ k : Fin (n + 1), |if j.val < k.val then
                  Real.exp (-θ * (T - ((k.val : ℝ) / (n + 1 : ℕ)) * T)) else 0| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : Fin (n + 1), (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                split_ifs
                · rw [abs_of_pos (Real.exp_pos _)]; exact he_bd k
                · rw [abs_zero]; exact zero_le_one
              _ = (n + 1 : ℕ) := by simp
          dsimp [weight]
          calc
            |1 - θ * (T / (n + 1 : ℕ)) * ∑ k : Fin (n + 1), _| ≤
                |1| + |θ * (T / (n + 1 : ℕ)) * ∑ k : Fin (n + 1), _| := abs_sub _ _
            _ = 1 + θ * (T / (n + 1 : ℕ)) * |∑ k : Fin (n + 1), _| := by
                rw [abs_one, abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ 1 + θ * (T / (n + 1 : ℕ)) * (n + 1 : ℕ) := by gcongr
            _ = 1 + θ * T := by field_simp
        have he_bd (j : Fin (n + 1)) : |e n j| ≤ 1 := by
          dsimp [e]
          rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          have hj1 : (j.val : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt.le
          have hle : ((j.val : ℝ) / (n + 1 : ℕ)) * T ≤ T := by
            calc
              ((j.val : ℝ) / (n + 1 : ℕ)) * T ≤ 1 * T := by
                gcongr; exact div_le_one_of_le₀ hj1 (by positivity)
              _ = T := one_mul T
          nlinarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        calc
          (T / (n + 1 : ℕ)) * |∑ j : Fin (n + 1), (weight n j ^ 2 - e n j ^ 2)| ≤
              (T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), |weight n j ^ 2 - e n j ^ 2| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (T / (n + 1 : ℕ)) * ∑ _j : Fin (n + 1),
              ((2 + θ * T) * ((θ * T + θ ^ 2 * T ^ 2) / (n + 1 : ℕ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
            rw [show weight n j ^ 2 - e n j ^ 2 = (weight n j + e n j) * (weight n j - e n j)
              by ring, abs_mul]
            refine mul_le_mul ((abs_add_le _ _).trans (by linarith [hw_bd j, he_bd j]))
              (hweight_err n j) (abs_nonneg _) (by positivity)
          _ = C / (n + 1 : ℕ) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            dsimp [C]
            field_simp
      · exact ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp
    have hsum_add : (fun n : ℕ ↦ (T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), weight n j ^ 2) =
        fun n : ℕ ↦ (T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), e n j ^ 2 +
          (T / (n + 1 : ℕ)) * ∑ j : Fin (n + 1), (weight n j ^ 2 - e n j ^ 2) := by
      ext n
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_add]
    simpa only [add_zero] using hrie_sq.add hdiff_lim
  have hmeas_approx (n : ℕ) : Measurable (approxSum n) := by
    dsimp [approxSum]
    fun_prop
  have hm_ou : AEMeasurable (ouNoiseTerm θ t) wienerMeasure :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hmeas_approx n).aemeasurable) hpointwise
  refine ⟨hm_ou, ?_⟩
  apply Measure.ext_of_charFun
  ext ξ
  have hcf_approx_int (n : ℕ) :
      charFun (wienerMeasure.map (approxSum n)) ξ =
        ∫ ω, Complex.exp (↑(approxSum n ω * ξ) * Complex.I) ∂wienerMeasure := by
    rw [charFun_apply_real, integral_map (hmeas_approx n).aemeasurable (by fun_prop)]
    congr 1; funext ω; simp [mul_comm]
  have hcf_ou_int :
      charFun (wienerMeasure.map (ouNoiseTerm θ t)) ξ =
        ∫ ω, Complex.exp (↑(ouNoiseTerm θ t ω * ξ) * Complex.I) ∂wienerMeasure := by
    rw [charFun_apply_real, integral_map hm_ou (by fun_prop)]
    congr 1; funext ω; simp [mul_comm]
  have hcf_tendsto_ou :
      Tendsto (fun n ↦ charFun (wienerMeasure.map (approxSum n)) ξ) atTop
        (𝓝 (charFun (wienerMeasure.map (ouNoiseTerm θ t)) ξ)) := by
    simp_rw [hcf_approx_int, hcf_ou_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (Measurable.aestronglyMeasurable (by have := hmeas_approx n; fun_prop))
    · intro n
      exact ae_of_all _ fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hpointwise] with ω hω
      exact ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
          continuous_const))).tendsto _).comp hω
  have hcf_tendsto_gauss :
      Tendsto (fun n ↦ charFun (wienerMeasure.map (approxSum n)) ξ) atTop
        (𝓝 (charFun (gaussianReal 0
          (Real.toNNReal ((1 - Real.exp (-2 * θ * (t : ℝ))) / (2 * θ)))) ξ)) := by
    simp_rw [hchar_approx, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
      zero_mul, zero_sub]
    rw [Real.coe_toNNReal _ hvar_nn]
    have hcont : Continuous (fun v : ℝ ↦ Complex.exp (-(↑v * (ξ : ℂ) ^ 2 / 2))) := by
      fun_prop
    simpa only [Function.comp_def, neg_mul, neg_div] using (hcont.tendsto _).comp hvar_lim
  exact tendsto_nhds_unique hcf_tendsto_ou hcf_tendsto_gauss

/-- Exact Gaussian transition law of the constructed continuous-time Langevin diffusion
starting from `x₀`, without any supplied law or transition formula. -/
@[main_result, folklore]
theorem langevinDiffusion_hasLaw (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (x₀ : ℝ) (t : ℝ≥0) :
    HasLaw (langevinDiffusion m s x₀ t)
      (gaussianReal (m + Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) * (x₀ - m))
        (s ^ 2 * Real.toNNReal (1 - Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2))))
      wienerMeasure := by
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  let θ : ℝ := ((s : ℝ) ^ 2)⁻¹
  have hθ : 0 < θ := by dsimp [θ]; positivity
  by_cases ht : t = 0
  · subst ht
    have hzero : langevinDiffusion m s x₀ 0 =ᵐ[wienerMeasure] fun _ ↦ x₀ := by
      filter_upwards [isBrownianReal_wienerMeasure.toIsPreBrownianReal.eval_zero_ae_eq_zero]
        with ω hω0
      unfold langevinDiffusion ouNoiseTerm ouNoiseIntegral
      simp [hω0]
    have hmeas : AEMeasurable (langevinDiffusion m s x₀ 0) wienerMeasure :=
      (aemeasurable_const).congr hzero.symm
    refine ⟨hmeas, ?_⟩
    rw [Measure.map_congr hzero, Measure.map_const, measure_univ, one_smul]
    simp only [NNReal.coe_zero, neg_zero, zero_div, Real.exp_zero, one_mul, add_sub_cancel,
      sub_self, Real.toNNReal_zero, mul_zero, gaussianReal_zero_var]
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hou := ouNoiseTerm_hasLaw_pos hθ htpos
    let μ := m + Real.exp (-θ * (t : ℝ)) * (x₀ - m)
    have hcomp : langevinDiffusion m s x₀ t =
        (fun y : ℝ ↦ μ + Real.sqrt 2 * y) ∘ ouNoiseTerm θ t := rfl
    have hc : Continuous (fun y : ℝ ↦ μ + Real.sqrt 2 * y) := by fun_prop
    refine ⟨hc.aemeasurable.comp_aemeasurable hou.aemeasurable, ?_⟩
    have hlin : (fun y : ℝ ↦ μ + Real.sqrt 2 * y) =
        (fun y : ℝ ↦ μ + y) ∘ (fun y : ℝ ↦ Real.sqrt 2 * y) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hou.aemeasurable, hou.map_eq,
      hlin, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp only [mul_zero, zero_add]
      dsimp [μ, θ]
      rw [show -((s : ℝ) ^ 2)⁻¹ * (t : ℝ) = -(t : ℝ) / (s : ℝ) ^ 2 by ring]
    · apply NNReal.coe_injective
      have hvar_nn : 0 ≤ (1 - Real.exp (-2 * θ * (t : ℝ))) / (2 * θ) :=
        div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
          have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
          nlinarith))) (by positivity)
      have h1e : 0 ≤ 1 - Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
          have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk,
        Real.coe_toNNReal _ hvar_nn, Real.coe_toNNReal _ h1e, Real.sq_sqrt zero_le_two]
      rw [show -2 * θ * (t : ℝ) = -2 * (t : ℝ) / (s : ℝ) ^ 2 by dsimp [θ]; ring]
      dsimp [θ]
      have hs2 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hspos.ne'
      field_simp

private lemma measurable_ouNoiseIntegral (θ : ℝ) (t : ℝ≥0) :
    Measurable (ouNoiseIntegral θ t) := by
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : ouNoiseIntegral θ 0 = fun _ ↦ 0 := by
      funext ω
      simp [ouNoiseIntegral]
    rw [h0]
    exact measurable_const
  · have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    let approx (n : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
      ((t : ℝ) / (n + 1 : ℕ)) * ∑ k : Fin (n + 1),
        Real.exp (-θ * ((t : ℝ) - ((k : ℝ) / (n + 1 : ℕ)) * (t : ℝ))) *
          ω (((k : ℝ≥0) / (n + 1 : ℕ)) * t)
    have hmeas (n : ℕ) : Measurable (approx n) := by
      dsimp [approx]
      refine Measurable.const_mul ?_ _
      refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
      exact ContinuousMap.measurable_eval _
    refine measurable_of_tendsto_metrizable' atTop hmeas ?_
    rw [tendsto_pi_nhds]
    intro ω
    let f (u : ℝ) : ℝ := Real.exp (-θ * ((t : ℝ) - u)) * ω u.toNNReal
    have hf : Continuous f :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (ω.continuous.comp continuous_real_toNNReal)
    have hrie := riemann_sum_tendsto htpos hf.continuousOn
    have hint_eq : (∫ u in (0 : ℝ)..(t : ℝ), f u) = ouNoiseIntegral θ t ω := rfl
    rw [hint_eq] at hrie
    refine hrie.congr fun n ↦ ?_
    dsimp [approx, f]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal']
    rw [max_eq_left (by positivity)]

/-- Joint measurability of the constructed continuous-time Langevin flow in `(x₀, ω)`. -/
@[folklore]
theorem measurable_langevinDiffusion_pair (m : ℝ) (s t : ℝ≥0) :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ langevinDiffusion m s p.1 t p.2) := by
  unfold langevinDiffusion ouNoiseTerm
  refine Measurable.add ?_ (Measurable.const_mul ?_ _)
  · exact measurable_const.add (measurable_const.mul (measurable_fst.sub measurable_const))
  · exact ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
      (Measurable.const_mul ((measurable_ouNoiseIntegral _ t).comp measurable_snd) _)

/-- The contraction factor `exp(-t/s²)` as a nonnegative real. -/
def langevinContraction (s t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-(t : ℝ) / (s : ℝ) ^ 2))

theorem coe_langevinContraction (s t : ℝ≥0) :
    (langevinContraction s t : ℝ) = Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem langevinContraction_le_one (s t : ℝ≥0) :
    langevinContraction s t ≤ 1 := by
  change Real.toNNReal (Real.exp (-(t : ℝ) / (s : ℝ) ^ 2)) ≤ 1
  exact Real.toNNReal_le_iff_le_coe.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) (sq_nonneg _)))

/-- The Markov transition semigroup of the constructed continuous-time overdamped Langevin
diffusion driven by `wienerMeasure`. -/
def langevinKernel (m : ℝ) (s t : ℝ≥0) : Kernel ℝ ℝ :=
  randomMap wienerMeasure.toProbabilityMeasure
    (fun p : ℝ × C(ℝ≥0, ℝ) ↦ langevinDiffusion m s p.1 t p.2)

/-- Every continuous-time Langevin transition kernel is a Markov probability kernel. -/
@[folklore]
instance isMarkovKernel_langevinKernel (m : ℝ) (s t : ℝ≥0) :
    IsMarkovKernel (langevinKernel m s t) :=
  isMarkovKernel_randomMap _ (measurable_langevinDiffusion_pair m s t)

/-- Evaluating `langevinKernel m s t` at `x₀` gives the pushforward law of the constructed
Langevin diffusion on `wienerMeasure`. -/
theorem langevinKernel_apply_eq_map (m : ℝ) (s t : ℝ≥0) (x₀ : ℝ) :
    langevinKernel m s t x₀ = wienerMeasure.map (fun ω ↦ langevinDiffusion m s x₀ t ω) := by
  rw [langevinKernel, randomMap_apply _ (measurable_langevinDiffusion_pair m s t),
    Measure.coe_toProbabilityMeasure]

/-- Evaluating `langevinKernel m s t` at `x₀` yields the exact Ornstein–Uhlenbeck Gaussian law
and matches `GaussianSampling.sampler` at contraction factor `q = exp(-t/s²)`. -/
@[folklore]
theorem langevinKernel_apply (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (t : ℝ≥0) (x₀ : ℝ) :
    langevinKernel m s t x₀ =
      GaussianSampling.sampler m s (langevinContraction s t) x₀ := by
  rw [langevinKernel_apply_eq_map, (langevinDiffusion_hasLaw m hs x₀ t).map_eq,
    GaussianSampling.sampler_apply, coe_langevinContraction]
  congr 1
  apply NNReal.coe_injective
  have hq2 : langevinContraction s t ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (langevinContraction_le_one s t)
  have h1e : 0 ≤ 1 - Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith [t.coe_nonneg]) (sq_nonneg _)))
  simp only [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ h1e,
    NNReal.coe_sub hq2, NNReal.coe_one, coe_langevinContraction]
  have hexp : Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) ^ 2 = Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp]

/-- At time `t = 0`, the constructed Langevin transition kernel is the identity kernel. -/
@[folklore]
theorem langevinKernel_zero (m : ℝ) (s : ℝ≥0) :
    langevinKernel m s 0 = Kernel.id := by
  ext x₀
  rw [langevinKernel_apply_eq_map, Kernel.id_apply]
  have hzero : (fun ω : C(ℝ≥0, ℝ) ↦ langevinDiffusion m s x₀ 0 ω) =ᵐ[wienerMeasure] fun _ ↦ x₀ := by
    filter_upwards [isBrownianReal_wienerMeasure.toIsPreBrownianReal.eval_zero_ae_eq_zero]
      with ω hω0
    unfold langevinDiffusion ouNoiseTerm ouNoiseIntegral
    simp [hω0]
  rw [Measure.map_congr hzero, Measure.map_const, measure_univ, one_smul]

/-- The constructed Langevin kernels satisfy the Chapman–Kolmogorov Markov semigroup property
`P_{t₁} ∘ₖ P_{t₂} = P_{t₁ + t₂}`. -/
@[main_result, folklore]
theorem langevinKernel_comp (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (t₁ t₂ : ℝ≥0) :
    langevinKernel m s t₁ ∘ₖ langevinKernel m s t₂ = langevinKernel m s (t₁ + t₂) := by
  refine Kernel.ext fun x₀ ↦ ?_
  rw [Kernel.comp_apply, langevinKernel_apply m hs t₂ x₀,
    GaussianSampling.sampler_apply]
  have hcomp : langevinKernel m s t₁ ∘ₘ
      gaussianReal (m + (langevinContraction s t₂ : ℝ) * (x₀ - m))
        (s ^ 2 * (1 - langevinContraction s t₂ ^ 2)) =
      GaussianSampling.sampler m s (langevinContraction s t₁) ∘ₘ
      gaussianReal (m + (langevinContraction s t₂ : ℝ) * (x₀ - m))
        (s ^ 2 * (1 - langevinContraction s t₂ ^ 2)) := by
    refine Measure.bind_congr_right ?_
    exact ae_of_all _ fun x ↦ langevinKernel_apply m hs t₁ x
  rw [hcomp, GaussianSampling.sampler_gaussian_comp, langevinKernel_apply m hs (t₁ + t₂) x₀,
    GaussianSampling.sampler_apply]
  have hexp : Real.exp (-((t₁ : ℝ) + (t₂ : ℝ)) / (s : ℝ) ^ 2) =
      Real.exp (-(t₁ : ℝ) / (s : ℝ) ^ 2) * Real.exp (-(t₂ : ℝ) / (s : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hq1 : langevinContraction s t₁ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (langevinContraction_le_one s t₁)
  have hq2 : langevinContraction s t₂ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (langevinContraction_le_one s t₂)
  have hq12 : langevinContraction s (t₁ + t₂) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (langevinContraction_le_one s (t₁ + t₂))
  congr 1
  · simp only [coe_langevinContraction, NNReal.coe_add, hexp]
    ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_sub hq1, NNReal.coe_sub hq2, NNReal.coe_sub hq12, NNReal.coe_one,
      coe_langevinContraction]
    have hexp2 : Real.exp (-((t₁ : ℝ) + (t₂ : ℝ)) / (s : ℝ) ^ 2) ^ 2 =
        Real.exp (-(t₁ : ℝ) / (s : ℝ) ^ 2) ^ 2 * Real.exp (-(t₂ : ℝ) / (s : ℝ) ^ 2) ^ 2 := by
      rw [← mul_pow, ← Real.exp_add]
      congr 2
      ring
    rw [hexp2]
    ring

/-- **Invariant Gibbs measure for continuous-time Langevin diffusion (`23.18`).**
The normalized Boltzmann-Gibbs measure `GaussianSampling.gibbs m s` of the quadratic
potential `GaussianSampling.potential m s` is invariant under the constructed
continuous-time Langevin Markov semigroup `langevinKernel m s t` at every time `t ≥ 0`. -/
@[main_result, folklore]
theorem langevinKernel_gibbs_invariant (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (t : ℝ≥0) :
    (langevinKernel m s t).Invariant (GaussianSampling.gibbs m s) := by
  change langevinKernel m s t ∘ₘ GaussianSampling.gibbs m s = GaussianSampling.gibbs m s
  have hcomp : langevinKernel m s t ∘ₘ GaussianSampling.gibbs m s =
      GaussianSampling.sampler m s (langevinContraction s t) ∘ₘ GaussianSampling.gibbs m s := by
    refine Measure.bind_congr_right ?_
    exact ae_of_all _ fun x ↦ langevinKernel_apply m hs t x
  rw [hcomp]
  exact GaussianSampling.sampler_gibbs_invariant m s _ hs (langevinContraction_le_one s t)

/-- Synchronous coupling of the constructed continuous-time Langevin diffusion gives
exponential `W₂²` contraction at rate `exp(-2t/s²)` toward the invariant Gibbs measure
from every initial measure `μ`, without assuming finite moments or Gaussian initial laws. -/
@[main_result, folklore]
theorem langevinKernel_wassersteinTwoCost_le (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (t : ℝ≥0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    wassersteinTwoCost (langevinKernel m s t ∘ₘ μ) (GaussianSampling.gibbs m s) ≤
      ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2)) *
        wassersteinTwoCost μ (GaussianSampling.gibbs m s) := by
  have _ : IsProbabilityMeasure (GaussianSampling.gibbs m s) :=
    GaussianSampling.gibbs_isProbabilityMeasure m s hs
  have hne : ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [wassersteinTwoCost, wassersteinTwoCost, mul_comm (ENNReal.ofReal _),
    ← ENNReal.div_le_iff hne ENNReal.ofReal_ne_top]
  refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
  rw [ENNReal.div_le_iff hne ENNReal.ofReal_ne_top, mul_comm _ (ENNReal.ofReal _)]
  have _ : IsProbabilityMeasure γ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      hγ.1, measure_univ]⟩
  let F : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦ langevinDiffusion m s p.1 t p.2
  have hF : Measurable F := measurable_langevinDiffusion_pair m s t
  let S : Kernel (ℝ × ℝ) (ℝ × ℝ) := synchronousKernel wienerMeasure.toProbabilityMeasure F
  have _ : IsMarkovKernel S := isMarkovKernel_synchronousKernel _ hF
  let ρ : Measure (ℝ × ℝ) := S ∘ₘ γ
  have hC : IsCoupling ρ (langevinKernel m s t ∘ₘ μ) (GaussianSampling.gibbs m s) := by
    have hcomp := hγ.comp_kernel (langevinKernel m s t) (langevinKernel m s t) S fun p ↦ by
      have hp := isCoupling_synchronousKernel wienerMeasure.toProbabilityMeasure hF p
      simpa only [langevinKernel] using hp
    rwa [langevinKernel_gibbs_invariant m hs t] at hcomp
  have hsync (p : ℝ × ℝ) (ω : C(ℝ≥0, ℝ)) :
      edist (F (p.1, ω)) (F (p.2, ω)) ^ 2 =
        ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2)) * edist p.1 p.2 ^ 2 := by
    have hdiff : F (p.1, ω) - F (p.2, ω) =
        Real.exp (-((s : ℝ) ^ 2)⁻¹ * (t : ℝ)) * (p.1 - p.2) := by
      dsimp [F, langevinDiffusion]
      ring
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_pow dist_nonneg, Real.dist_eq, Real.dist_eq, hdiff, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    have hexp_eq : Real.exp ((2 : ℕ) * (-((s : ℝ) ^ 2)⁻¹ * (t : ℝ))) =
        Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) := by
      congr 1; push_cast; ring
    rw [hexp_eq, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hS_int (p : ℝ × ℝ) :
      ∫⁻ q, edist q.1 q.2 ^ 2 ∂S p =
        ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2)) * edist p.1 p.2 ^ 2 := by
    have hm : Measurable (fun z : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ (F (z.1.1, z.2), F (z.1.2, z.2))) :=
      (hF.comp (by fun_prop)).prodMk (hF.comp (by fun_prop))
    have hp : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ (F (p.1, ω), F (p.2, ω))) :=
      (hF.comp (measurable_const.prodMk measurable_id)).prodMk
        (hF.comp (measurable_const.prodMk measurable_id))
    dsimp only [S, synchronousKernel]
    rw [randomMap_apply _ hm, Measure.coe_toProbabilityMeasure,
      MeasureTheory.lintegral_map (by fun_prop) hp]
    simp_rw [hsync]
    rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
  calc
    ⨅ γ', ⨅ (_ : IsCoupling γ' (langevinKernel m s t ∘ₘ μ) (GaussianSampling.gibbs m s)),
        ∫⁻ q, edist q.1 q.2 ^ 2 ∂γ' ≤
        ∫⁻ q, edist q.1 q.2 ^ 2 ∂ρ :=
      iInf_le_of_le ρ (iInf_le _ hC)
    _ = ∫⁻ p, ∫⁻ q, edist q.1 q.2 ^ 2 ∂S p ∂γ :=
      Measure.lintegral_bind S.aemeasurable (by fun_prop)
    _ = ∫⁻ p, ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2)) *
          edist p.1 p.2 ^ 2 ∂γ :=
      lintegral_congr hS_int
    _ = ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2)) *
          ∫⁻ p, edist p.1 p.2 ^ 2 ∂γ :=
      lintegral_const_mul _ (by fun_prop)

/-- Exact squared `W₂` distance between the continuous-time Langevin law at time `t`
starting from `x₀` and the invariant Gibbs measure `GaussianSampling.gibbs m s`. -/
@[folklore]
theorem langevinKernel_dirac_wassersteinTwoCost_eq (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0)
    (t : ℝ≥0) (x₀ : ℝ) :
    wassersteinTwoCost (langevinKernel m s t x₀) (GaussianSampling.gibbs m s) =
      ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) * (x₀ - m) ^ 2 +
        (s : ℝ) ^ 2 * (1 - Real.sqrt (1 - Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2))) ^ 2) := by
  let q := langevinContraction s t
  have hq : q ≤ 1 := langevinContraction_le_one s t
  have ht : (s * NNReal.sqrt (1 - q ^ 2)) ^ 2 = s ^ 2 * (1 - q ^ 2) := by
    rw [mul_pow, NNReal.sq_sqrt]
  rw [langevinKernel_apply m hs t x₀, GaussianSampling.sampler_apply,
    GaussianSampling.gibbs_eq_gaussian m s hs, wassersteinTwoCost_comm, ← ht,
    Transport.Gaussian.wassersteinTwoCost_gaussian hs]
  congr 1
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hq
  simp only [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_sub hq2, NNReal.coe_one,
    NNReal.coe_pow, q, coe_langevinContraction]
  have hexp : Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) ^ 2 = Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    (m - (m + Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) * (x₀ - m))) ^ 2 +
        ((s : ℝ) - (s : ℝ) * Real.sqrt (1 - Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) ^ 2)) ^ 2 =
      Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) ^ 2 * (x₀ - m) ^ 2 +
        (s : ℝ) ^ 2 * (1 - Real.sqrt (1 - Real.exp (-(t : ℝ) / (s : ℝ) ^ 2) ^ 2)) ^ 2 := by
      ring
    _ = Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) * (x₀ - m) ^ 2 +
        (s : ℝ) ^ 2 * (1 - Real.sqrt (1 - Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2))) ^ 2 := by
      rw [hexp]

/-- Nonasymptotic exponential `W₂²` bound for the continuous-time Langevin diffusion
starting from `x₀` toward the invariant Gibbs measure `GaussianSampling.gibbs m s`. -/
@[main_result, folklore]
theorem langevinKernel_dirac_wassersteinTwoCost_le (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0)
    (t : ℝ≥0) (x₀ : ℝ) :
    wassersteinTwoCost (langevinKernel m s t x₀) (GaussianSampling.gibbs m s) ≤
      ENNReal.ofReal (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2) * ((x₀ - m) ^ 2 + (s : ℝ) ^ 2)) := by
  rw [langevinKernel_dirac_wassersteinTwoCost_eq m hs t x₀]
  apply ENNReal.ofReal_le_ofReal
  have hd := GaussianSampling.sqrt_defect_le (Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith [t.coe_nonneg]) (sq_nonneg _)))
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (s : ℝ))]

/-- As `t → ∞`, the continuous-time Langevin marginal laws converge weakly to the
invariant Gibbs probability `GaussianSampling.gibbsProbability m s`. -/
@[main_result, folklore]
theorem langevinKernel_weak_convergence (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (x₀ : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ (langevinKernel m s t x₀).toProbabilityMeasure)
      atTop (𝓝 (GaussianSampling.gibbsProbability m s hs)) := by
  apply ProbabilityMeasure.tendsto_of_wassersteinOneEDist
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hneg : -2 / (s : ℝ) ^ 2 < 0 := by
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hspos)
  have hco : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * (t : ℝ) / (s : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ≥0 ↦ (-2 / (s : ℝ) ^ 2) * (t : ℝ)) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hneg hco
    exact (Real.tendsto_exp_atBot.comp hmul).congr fun t ↦ by
      dsimp only [Function.comp_def]
      congr 1
      ring
  have hcost : Tendsto (fun t : ℝ≥0 ↦
      wassersteinTwoCost (langevinKernel m s t x₀) (GaussianSampling.gibbs m s)) atTop (𝓝 0) := by
    have hb := (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa only [zero_mul] using hexp.mul_const ((x₀ - m) ^ 2 + (s : ℝ) ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using hb)
      (fun _ ↦ zero_le) (fun t ↦ langevinKernel_dirac_wassersteinTwoCost_le m hs t x₀)
  have htwo : Tendsto (fun t : ℝ≥0 ↦
      wassersteinTwoEDist (langevinKernel m s t x₀) (GaussianSampling.gibbs m s)) atTop (𝓝 0) := by
    have hr : Continuous (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) := ENNReal.continuous_rpow_const
    simpa only [Function.comp_def, wassersteinTwoEDist,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using (hr.tendsto 0).comp hcost
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwo
    (fun _ ↦ zero_le) (fun t ↦ ?_)
  change wassersteinOneEDist (langevinKernel m s t x₀) (GaussianSampling.gibbs m s) ≤
    wassersteinTwoEDist (langevinKernel m s t x₀) (GaussianSampling.gibbs m s)
  exact wassersteinOneEDist_le_wassersteinTwoEDist

end OptimizationDynamics.Transport.Langevin
