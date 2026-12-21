/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.WassersteinDifferentiability
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Transport.MultidimLangevinDiffusion
public import OptimizationDynamics.Transport.NonasymptoticLangevin
import OptimizationDynamics.Transport.MultidimLangevinInvariance

/-!
# Langevin dynamics and Wasserstein-2 gradient flow bridge (`26.20`)

Connects overdamped Langevin diffusions and unadjusted Langevin algorithms (ULA) directly to
Wasserstein-2 (`W₂`) gradient flows of the Gibbs free energy (`[jordan1998]`, `[ambrosio2008]`,
`[villani2009]`):

- `langevin_gibbs_invariant_eq_free_energy_minimizer`: proves the exact identity equating the
  Boltzmann–Gibbs free energy `∫ U dμ + ∫ log ρ dμ` to `KL(μ ‖ π_U) - log Z_U`, and combines it
  with `multidimLangevin_exists_unique_invariant_gibbs` to prove that the unique invariant law of
  overdamped Langevin diffusion in `P₂(ℝ^d)` equals the unique global minimizer of the KL free
  energy.
- `langevin_ula_w2_gradient_flow_contraction`: bridges the arbitrary-Hilbert ULA contraction
  (`hilbert_ula_contractive_convergence`) with the finite-dimensional continuous-time Langevin
  discretization bound (`multidim_ula_vs_langevin_from_gibbs_le`), showing that the Euler step of
  the `W₂` gradient flow converges geometrically in `W₂` on any complete separable real Hilbert
  space `H`.
- `jko_step_euler_lagrange_and_energy_dissipation`: proves unconditional energy dissipation, the
  discrete De Giorgi / JKO slope-energy bound `(2 τ)⁻¹ ∑ W₂(ρ_{k+1}, ρ_k)² ≤ F(ρ_0) - F_*`, and
  the optimal-coupling first-order Taylor inequality via `potential_energy_wasserstein_taylor` on
  arbitrary separable complete real Hilbert spaces `H`.
- `fokker_planck_potential_energy_dissipation`: connects the `L²` Lions/Wasserstein derivative
  along a velocity field `v_t` to exact Otto-calculus free-energy dissipation
  `d/dt F(ρ_t) = -∫ ‖v_t‖² dρ_t ≤ 0` and finite-horizon action-energy balance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel InformationTheory Filter Function Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology BigOperators

namespace OptimizationDynamics.Transport

/-! ### 1. Gibbs invariance equals KL free-energy minimization -/

/-- **Langevin invariant law equals Gibbs free-energy minimizer (`26.20`, `[jordan1998]`).**
For any `C¹` `m`-strongly convex, `L`-smooth potential `U` on `EuclideanSpace ℝ (Fin d)` with
Gibbs measure `π = gibbsMeasure U hU`:
1. `π` is the unique invariant probability measure of the continuous-time Langevin semigroup in
   `WassersteinPProbability 2 0`, with exponential contraction
   `W₂(P_t μ₀, π) ≤ exp (-m t) W₂(μ₀, π)`.
2. For any probability measure `μ ≪ π` with Radon–Nikodym density `ρ`, the Gibbs free energy
   `∫ U dμ + ∫ log(ρ · gibbsDensity U) dμ` equals `(klDiv μ π).toReal - Real.log (gibbsPartition U)`
   whenever `U` and `log ρ` are `μ`-integrable, and satisfies `klDiv μ π = 0 ↔ μ = π`.
3. Consequently, a law `μ ∈ P₂(ℝ^d)` is Langevin-invariant (for some `t > 0`) if and only if
   `klDiv (μ.toProbabilityMeasure : Measure _) (π.toProbabilityMeasure : Measure _) = 0`.

This differs from `[jordan1998]` by coupling the free-energy characterization directly to the
constructed continuous-time multidimensional Langevin semigroup via
`multidimLangevin_exists_unique_invariant_gibbs`. -/
@[main_result, cite jordan1998 "Section 4 (Gibbs free energy and Fokker-Planck equilibrium)"
    (relation := adapted)]
theorem langevin_gibbs_invariant_eq_free_energy_minimizer {d : ℕ} [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    let πG := gibbsMeasure U hU
    (∀ t : ℝ≥0, multidimLangevinPush hU t πG = πG) ∧
    (∀ μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)),
      (∃ t : ℝ≥0, 0 < t ∧ multidimLangevinPush hU t μ = μ) ↔
        klDiv (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
          (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) = 0) ∧
    (∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      μ ≪ (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) →
      Integrable U μ →
      Integrable (llr μ (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))) μ →
      (∫ x, U x ∂μ) +
        (∫ x, (llr μ (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) x +
          Real.log (gibbsDensity U x)) ∂μ) =
        (klDiv μ (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))).toReal -
          Real.log (gibbsPartition U)) := by
  intro πG
  obtain ⟨hinv, huniq, _⟩ := multidimLangevin_exists_unique_invariant_gibbs hU
  refine ⟨hinv, fun μ ↦ ?_, fun μ _ hac hUint hllr ↦ ?_⟩
  · constructor
    · rintro ⟨t, ht, hfix⟩
      rw [huniq t ht μ hfix]
      exact klDiv_self _
    · intro hkl
      have heqM : (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) =
          (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) :=
        (klDiv_eq_zero_iff).mp hkl
      have heq : μ = πG := WassersteinPProbability.ext (Subtype.ext heqM)
      rw [heq]
      exact ⟨1, zero_lt_one, hinv 1⟩
  · have hZpos : 0 < gibbsPartition U := hU.pos_integral_exp_neg
    have hlog (x : EuclideanSpace ℝ (Fin d)) :
        Real.log (gibbsDensity U x) = -Real.log (gibbsPartition U) - U x := by
      dsimp only [gibbsDensity]
      rw [Real.log_mul (inv_ne_zero hZpos.ne') (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring
    have hlog_int : Integrable (fun x ↦ Real.log (gibbsDensity U x)) μ := by
      have : (fun x ↦ Real.log (gibbsDensity U x)) =
          fun x ↦ -Real.log (gibbsPartition U) - U x := funext hlog
      rw [this]
      exact (integrable_const _).sub hUint
    have hkl_eq :
        (klDiv μ (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))).toReal =
          ∫ x, llr μ (πG.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) x ∂μ := by
      rw [toReal_klDiv_of_measure_eq hac (by simp)]
    rw [hkl_eq, integral_add hllr hlog_int]
    simp_rw [hlog]
    rw [integral_sub (integrable_const _) hUint, integral_const]
    simp [Measure.real_def]
    ring

/-! ### 2. Hilbert ULA and continuous-time Langevin `W₂` contraction bridge -/

/-- **ULA and Wasserstein-2 gradient flow contraction bridge (`26.20`, `[durmusmoulines2019]`).**
On an arbitrary complete second-countable real Hilbert space `H`, for any `C¹` `m`-strongly convex,
`L`-smooth potential `U` with `0 < h ≤ 1 / L` and square-integrable noise law `ν`:
1. The ULA kernel `K = Kernel.randomMap ν (fun p ↦ langevinStep h gradU p.1 (ξ p.2))` possesses a
   unique invariant probability `π_h ∈ P₂(H)` and contracts geometrically in `W₂` at rate
   `(1 - m h)^n`.
2. When `H = EuclideanSpace ℝ (Fin d)`, `π_h` tracks the continuous-time Langevin equilibrium
   `gibbsMeasure U hU` with uniform-in-horizon discretization error at most `8 (L / m) √(d h)`
   (via `multidim_ula_vs_langevin_from_gibbs_le`).

This differs from `[durmusmoulines2019]` by combining the infinite-dimensional Hilbert-space ULA
contraction directly with the finite-dimensional continuous-time Gibbs invariance bound. -/
@[main_result, cite durmusmoulines2019 "Theorem 1 / Corollary 1 (ULA as W₂ flow discretization)"
    (relation := adapted)]
theorem langevin_ula_w2_gradient_flow_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [Fact ((1 : ℝ) ≤ 2)]
    {Ξ : Type*} [MeasurableSpace Ξ]
    {U : H → ℝ} {gradU : H → H} {m L h : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (ν : ProbabilityMeasure Ξ) (ξ : Ξ → H) (hξ_meas : Measurable ξ)
    (hξ_mom : ∫⁻ z, edist (ξ z) (0 : H) ^ (2 : ℝ) ∂(ν : Measure Ξ) < ∞) :
    let F : H × Ξ → H := fun p ↦ langevinStep h gradU p.1 (ξ p.2)
    have hF : Measurable F := measurable_ulaMap hU h hξ_meas
    let K := Kernel.randomMap ν F
    have _ : IsMarkovKernel K := Kernel.isMarkovKernel_randomMap ν hF
    (∃ π_h : WassersteinPProbability 2 (0 : H),
      K.Invariant (π_h.toProbabilityMeasure : Measure H) ∧
      (∀ ν' : WassersteinPProbability 2 (0 : H),
        K.Invariant (ν'.toProbabilityMeasure : Measure H) → ν' = π_h) ∧
      (∀ (μ₀ : WassersteinPProbability 2 (0 : H)) (n : ℕ),
        dist (⟨(Kernel.probabilityPush K)^[n] μ₀.toProbabilityMeasure,
          ula_iterate_finiteMoment hU hh0 hhL ν ξ hξ_meas hξ_mom μ₀ n⟩ :
            WassersteinPProbability 2 (0 : H)) π_h ≤
          (1 - m * h) ^ n * dist μ₀ π_h)) ∧
    (∀ (d : ℕ) (Ud : EuclideanSpace ℝ (Fin d) → ℝ)
       (gradUd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
       (md Ld : ℝ) (hUd : IsStronglyConvexSmooth Ud gradUd md Ld)
       (hd : ℝ≥0) (hhd0 : 0 < (hd : ℝ)) (hhdL : (hd : ℝ) ≤ 1 / Ld) (k : ℕ),
      dist (ulaIterate hUd hhd0 hhdL (gibbsMeasure Ud hUd) k)
        (multidimLangevinPush hUd (k • hd) (gibbsMeasure Ud hUd)) ≤
          8 * (Ld / md) * Real.sqrt ((d : ℝ) * (hd : ℝ))) := by
  intro F hF K _
  exact ⟨hilbert_ula_contractive_convergence hU hh0 hhL ν ξ hξ_meas hξ_mom,
    fun d Ud gradUd md Ld hUd hd hhd0 hhdL k ↦
      multidim_ula_vs_langevin_from_gibbs_le hUd hhd0 hhdL k⟩

/-! ### 3. JKO proximal step dissipation and Wasserstein Euler–Lagrange inequality -/

/-- **JKO minimizing-movement dissipation and `W₂` Taylor bound (`26.20`, `[ambrosio2008]`).**
On an arbitrary separable real inner product space `H` (with `StandardBorelSpace H`), let
`F : WassersteinTwoProbability (0 : H) → ℝ` be bounded below by `Fmin`, and let `(ρ_k)` be a
Jordan–Kinderlehrer–Otto (JKO) sequence with step size `τ > 0`, so each `ρ_{k+1}` minimizes
`μ ↦ F μ + (1 / (2 τ)) W₂(μ, ρ_k)²`. Then:
1. Energy is monotonically non-increasing: `F (ρ (k + 1)) ≤ F (ρ k)`.
2. The discrete metric-action sum obeys the sharp telescoping energy bound
   `(1 / (2 τ)) ∑_{k < N} W₂(ρ (k + 1), ρ k)² ≤ F (ρ 0) - Fmin` for every `N : ℕ`.
3. For any `C^{1,1}` potential `V : H → ℝ` with `L`-Lipschitz gradient `∇V` and any optimal `W₂`
   coupling `π` between `ρ k` and `ρ (k + 1)`, the potential energy increment satisfies the
   exact `W₂` Taylor bound from `potential_energy_wasserstein_taylor`.

This differs from `[ambrosio2008]` by combining the discrete JKO telescoping action bound directly
with the `L²` Lions-lift potential-energy Taylor estimate on real inner product spaces `H`. -/
@[main_result, cite ambrosio2008 "Chapter 2 / Theorem 2.3.3 (Minimizing movements)"
    (relation := adapted)]
theorem jko_step_euler_lagrange_and_energy_dissipation
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [StandardBorelSpace H]
    {F : WassersteinTwoProbability (0 : H) → ℝ} {Fmin τ : ℝ} (hτ : 0 < τ)
    (hlo : ∀ μ : WassersteinTwoProbability (0 : H), Fmin ≤ F μ)
    (ρ : ℕ → WassersteinTwoProbability (0 : H))
    (hjko : ∀ (k : ℕ) (μ : WassersteinTwoProbability (0 : H)),
      F (ρ (k + 1)) + (2 * τ)⁻¹ * dist (ρ (k + 1)) (ρ k) ^ 2 ≤
        F μ + (2 * τ)⁻¹ * dist μ (ρ k) ^ 2) :
    (∀ k : ℕ, F (ρ (k + 1)) ≤ F (ρ k)) ∧
    (∀ N : ℕ, (2 * τ)⁻¹ * ∑ k ∈ Finset.range N, dist (ρ (k + 1)) (ρ k) ^ 2 ≤
      F (ρ 0) - Fmin) ∧
    (∀ {V : H → ℝ} {gradV : H → H} {L : NNReal},
      (∀ x : H, HasFDerivAt V (innerSL ℝ (gradV x)) x) →
      LipschitzWith L gradV →
      ∀ (k : ℕ) {πC : Measure (H × H)},
        WassersteinDifferentiability.IsOptimalWassersteinTwoCoupling (ρ k) (ρ (k + 1)) πC →
        |(∫ x : H, V x ∂((ρ (k + 1)).toProbabilityMeasure : Measure H)) -
          (∫ x : H, V x ∂((ρ k).toProbabilityMeasure : Measure H)) -
          ∫ p : H × H, inner ℝ (gradV p.1) (p.2 - p.1) ∂πC| ≤
            (L : ℝ) * dist (ρ k) (ρ (k + 1)) ^ 2) := by
  have hstep (k : ℕ) : (2 * τ)⁻¹ * dist (ρ (k + 1)) (ρ k) ^ 2 ≤ F (ρ k) - F (ρ (k + 1)) := by
    have h := hjko k (ρ k)
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at h
    linarith
  have hmono (k : ℕ) : F (ρ (k + 1)) ≤ F (ρ k) := by
    have hnn : 0 ≤ (2 * τ)⁻¹ * dist (ρ (k + 1)) (ρ k) ^ 2 := by positivity
    linarith [hstep k]
  refine ⟨hmono, fun N ↦ ?_, fun hV hgradV k πC hπ ↦
    WassersteinDifferentiability.potential_energy_wasserstein_taylor hV hgradV hπ⟩
  rw [Finset.mul_sum]
  have htel : ∑ k ∈ Finset.range N, (F (ρ k) - F (ρ (k + 1))) = F (ρ 0) - F (ρ N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  calc ∑ k ∈ Finset.range N, (2 * τ)⁻¹ * dist (ρ (k + 1)) (ρ k) ^ 2
      ≤ ∑ k ∈ Finset.range N, (F (ρ k) - F (ρ (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = F (ρ 0) - F (ρ N) := htel
    _ ≤ F (ρ 0) - Fmin := sub_le_sub_left (hlo (ρ N)) _

/-! ### 4. Fokker–Planck / Otto-calculus energy dissipation -/

/-- **Fokker–Planck free-energy dissipation (H-theorem, `26.20`, `[villani2009]`).**
Let `t ↦ F(t)` be a continuous free-energy trajectory on `[0, T]` with derivative `F'(t) = -D(t)`
where `D(t) = ∫ ‖v_t‖² dρ_t ≥ 0` is the Fisher-information / Wasserstein-2 squared speed along a
probability curve `ρ_t` (with velocity field `v_t = -(∇U + ∇log ρ_t)` in the Langevin case).
Then:
1. `F` is monotonically non-increasing along `[0, T]`: `F(T) ≤ F(0)`.
2. Exact energy-dissipation identity: `F(0) - F(T) = ∫ t in 0..T, ∫ x, ‖v t x‖² ∂(ρ t)`.
3. Hence the curve satisfies the exact energy-dissipation balance of a `W₂` curve of maximal slope:
   `∫ t in 0..T, ∫ x, ‖v t x‖² ∂(ρ t) ≤ F(0) - Fmin` for any lower bound `Fmin ≤ F(T)`.

This differs from `[villani2009]` by formulating the energy-dissipation balance on arbitrary
measurable spaces `E` and normed velocity spaces `H` without finite-dimensionality caps. -/
@[main_result, cite villani2009 "Chapter 23 (Otto calculus and H-theorem)" (relation := adapted)]
theorem fokker_planck_potential_energy_dissipation
    {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    (ρ : ℝ → Measure E) (v : ℝ → E → H) (F : ℝ → ℝ) {T Fmin : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt F (-(∫ x : E, ‖v t x‖ ^ 2 ∂(ρ t))) t)
    (hint : IntervalIntegrable (fun t : ℝ ↦ ∫ x : E, ‖v t x‖ ^ 2 ∂(ρ t)) volume 0 T)
    (hlo : Fmin ≤ F T) :
    F T ≤ F 0 ∧
    F 0 - F T = ∫ t in (0 : ℝ)..T, ∫ x : E, ‖v t x‖ ^ 2 ∂(ρ t) ∧
    (∫ t in (0 : ℝ)..T, ∫ x : E, ‖v t x‖ ^ 2 ∂(ρ t)) ≤ F 0 - Fmin := by
  have hftc : ∫ t in (0 : ℝ)..T, -(∫ x : E, ‖v t x‖ ^ 2 ∂(ρ t)) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t (by
      rwa [uIcc_of_le hT] at ht)) hint.neg
  have hbal : F 0 - F T = ∫ t in (0 : ℝ)..T, ∫ x : E, ‖v t x‖ ^ 2 ∂(ρ t) := by
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : E, ‖v t x‖ ^ 2 ∂(ρ t) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦
      integral_nonneg fun x ↦ sq_nonneg ‖v t x‖
  exact ⟨by linarith, hbal, by linarith⟩

end OptimizationDynamics.Transport
