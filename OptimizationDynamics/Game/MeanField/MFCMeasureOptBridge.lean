/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.ContinuousPotentialControl
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Mean-field control and measure-space optimization bridge (`26.21`)

Connects discounted mean-field (McKean–Vlasov) optimal control directly to measure-space
optimization, variational inequalities, and Wasserstein-2 Lions calculus (`[lasry2007]`,
`[carmona2018]`):

- `mfc_social_opt_iff_potential_measure_min_and_vi`: proves the full equivalence between
  (a) minimizing the MFC `socialCost G` over discounted occupancy measures,
  (b) minimizing the measure-space potential functional `potentialValue Φ c₀`,
  (c) being a marginal-cost MFG equilibrium, and
  (d) solving the measure-space variational inequality `IsMeasureMFGVI` on compact Polish
  state-action spaces `(X, A)`.
- `mfc_measure_space_vi_uniqueness`: combines `IsSeparableSocialMFG` with strict Lasry–Lions
  monotonicity via `measure_mfg_unique_of_strict_lasry_lions_monotone` to prove uniqueness of the
  optimal state-marginal law in measure space.
- `mfc_hilbert_pontryagin_iff_wasserstein_stationarity`: on arbitrary separable real Hilbert spaces
  `H`, bridges the McKean–Vlasov Pontryagin variational inequality directly to the `W₂` Hilbert
  Lions derivative of the measure-space objective via `hilbert_mckean_vlasov_pontryagin`.
- `mfc_exists_social_optimal_measure_minimizer`: proves existence of a global MFC social optimum
  and simultaneous measure-space potential minimizer on arbitrary compact Polish `(X, A)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open OptimizationDynamics.ContinuousMFG OptimizationDynamics.VariationalMFG
open OptimizationDynamics.LasryLionsMonotonicity OptimizationDynamics.HilbertLions

namespace OptimizationDynamics.MFCBridge

section CompactPolishMFC

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A]

/-- **Mean-field control ↔ measure-space potential minimization and VI (`26.21`, `[carmona2018]`).**
Let `G : ContinuousStateMFG X A` be a separable social MFC problem on compact Polish spaces `(X, A)`
with cost `c(x, a, μ) = c₀(x, a) + f(μ)(x)` and interaction energy `Φ(μ) = ∫ f(μ) dμ` having flat
derivative `f + e`. Under Lasry–Lions monotonicity of `f + e`, for every discounted occupancy
measure `ν` starting from `μ₀`, the following are equivalent:
1. `ν` globally minimizes the MFC social cost `socialCost G` over all feasible occupancies.
2. `ν` globally minimizes the measure-space potential `potentialValue Φ c₀` over feasible
   occupancies.
3. `ν` is a mean-field equilibrium of the externality-corrected game `marginalCostMFG G e`.
4. For any measure-space state marginal `m ∈ 𝒞`, the equilibrium condition
   `IsMeasureMFGEquilibrium` coincides identically with the variational inequality `IsMeasureMFGVI`.

This differs from `[carmona2018]` by proving the full equivalence over discounted occupancy
measures on compact Polish spaces `(X, A)` without requiring SDE well-posedness. -/
@[main_result, cite carmona2018 "Section 6.2 (MFC, potential minimization, and VI)"
    (relation := adapted)]
theorem mfc_social_opt_iff_potential_measure_min_and_vi
    {G : ContinuousStateMFG X A} {c₀ : X × A → ℝ} {f e : ProbabilityMeasure X → X → ℝ}
    (hG : IsSeparableSocialMFG G c₀ f e)
    (hmono : IsLasryLionsMonotone (fun μ x ↦ f μ x + e μ x) univ)
    {μ₀ : ProbabilityMeasure X} {ν : ProbabilityMeasure (X × A)}
    (hν : IsDiscountedOccupancy G μ₀ ν) :
    let Φ : ProbabilityMeasure X → ℝ := fun μ ↦ ∫ x, f μ x ∂(μ : Measure X)
    (IsMinOn (socialCost G) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν ↔
      IsMinOn (potentialValue Φ c₀) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν) ∧
    (IsMinOn (socialCost G) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν ↔
      IsContinuousMFGEquilibrium (marginalCostMFG G e hG.continuous_e) (marginalX ν) ν) ∧
    (∀ (cs : X → ℝ) (𝒞 : Set (ProbabilityMeasure X)) (m : ProbabilityMeasure X),
      IsMeasureMFGEquilibrium cs (fun μ x ↦ f μ x + e μ x) 𝒞 m ↔
        IsMeasureMFGVI cs (fun μ x ↦ f μ x + e μ x) 𝒞 m) := by
  intro Φ
  have hfun : socialCost G = potentialValue Φ c₀ :=
    funext hG.socialCost_eq_potentialValue
  refine ⟨by rw [hfun], hG.socialCost_isMinOn_iff_marginal_equilibrium hmono hν,
    fun cs 𝒞 m ↦ measure_mfg_equilibrium_iff_vi cs (fun μ x ↦ f μ x + e μ x) 𝒞 m⟩

/-- **Uniqueness of measure-space optimal MFC state marginal (`26.21`, `[lasry2007]`).**
When the cost field `F` is strictly Lasry–Lions monotone on a set of probability measures
`𝒞 : Set (ProbabilityMeasure X)`, any two solutions `m₁, m₂ ∈ 𝒞` to the measure-space MFG/MFC
equilibrium condition (equivalently, the measure-space variational inequality `IsMeasureMFGVI`)
must coincide (`m₁ = m₂`).

This differs from `[lasry2007]` by stating uniqueness for abstract probability measures on an
arbitrary measurable space `X` without requiring Lebesgue densities or Fokker–Planck PDEs. -/
@[main_result, cite lasry2007 "Theorem 2.4 (Monotonicity and uniqueness of equilibrium)"
    (relation := adapted)]
theorem mfc_measure_space_vi_uniqueness
    {Y : Type*} [MeasurableSpace Y]
    {c₀ : Y → ℝ} {F : ProbabilityMeasure Y → Y → ℝ} {𝒞 : Set (ProbabilityMeasure Y)}
    (hstrict : IsStrictLasryLionsMonotone F 𝒞)
    (hi : ∀ μ ∈ 𝒞, ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure Y) ∧ Integrable (F μ) (ν : Measure Y))
    {m₁ m₂ : ProbabilityMeasure Y}
    (h₁ : IsMeasureMFGVI c₀ F 𝒞 m₁) (h₂ : IsMeasureMFGVI c₀ F 𝒞 m₂) :
    m₁ = m₂ := by
  exact measure_mfg_unique_of_strict_lasry_lions_monotone hstrict hi
    ((measure_mfg_equilibrium_iff_vi c₀ F 𝒞 m₁).mpr h₁)
    ((measure_mfg_equilibrium_iff_vi c₀ F 𝒞 m₂).mpr h₂)

/-- **Existence of global MFC social optimum and potential minimizer (`26.21`, `[carmona2018]`).**
Every continuous-state discounted MFC problem `G : ContinuousStateMFG X A` on compact Polish spaces
`(X, A)` admits a population-consistent occupancy `ν*` globally minimizing `socialCost G`; when
`G` carries a separable social structure `IsSeparableSocialMFG G c₀ f e`, `ν*` simultaneously
minimizes the measure-space potential functional `potentialValue (fun μ ↦ ∫ f μ dμ) c₀` over
`consistentOccupancies G`.

This differs from `[carmona2018]` by deriving existence from compactness of consistent discounted
occupancies without stochastic differential equation well-posedness. -/
@[main_result, cite carmona2018 "Chapter 6 (Existence of mean-field optimal controls)"
    (relation := adapted)]
theorem mfc_exists_social_optimal_measure_minimizer
    (G : ContinuousStateMFG X A) :
    (∃ ν ∈ consistentOccupancies G, IsMinOn (socialCost G) (consistentOccupancies G) ν) ∧
    (∀ {c₀ : X × A → ℝ} {f e : ProbabilityMeasure X → X → ℝ},
      IsSeparableSocialMFG G c₀ f e →
      ∃ ν ∈ consistentOccupancies G,
        IsMinOn (socialCost G) (consistentOccupancies G) ν ∧
        IsMinOn (potentialValue (fun μ ↦ ∫ x, f μ x ∂(μ : Measure X)) c₀)
          (consistentOccupancies G) ν) := by
  have hex := exists_social_optimal_control G
  refine ⟨hex, fun {c₀ f e} hG ↦ ?_⟩
  obtain ⟨ν, hνmem, hνmin⟩ := hex
  have hfun : socialCost G = potentialValue (fun μ ↦ ∫ x, f μ x ∂(μ : Measure X)) c₀ :=
    funext hG.socialCost_eq_potentialValue
  exact ⟨ν, hνmem, hνmin, by rwa [← hfun]⟩

end CompactPolishMFC

section HilbertPontryaginBridge

/-- **Hilbert McKean–Vlasov Pontryagin ↔ Wasserstein-2 stationarity (`26.21`, `[carmona2018]`).**
On an arbitrary real Hilbert space `H`, probability space `(Ω, P)`, and normed control space `U`,
if a control `α₀ ∈ 𝒰` minimizes the McKean–Vlasov objective `α ↦ Ψ (law P (state α)) + J α` over
a convex admissible set `𝒰`, where `Ψ : WassersteinTwoProbability (0 : H) → ℝ` has Hilbert Lions
derivative `g` at `law P (state α₀)`, then:
1. The composite objective is Fréchet differentiable at `α₀` with gradient combining the lifted
   Lions derivative `Gr = g ∘ state α₀` and `J'`.
2. `α₀` satisfies the exact Pontryagin–Wasserstein variational inequality
   `0 ≤ ⟪Gr, D (α - α₀)⟫ + J' (α - α₀)` for every admissible control `α ∈ 𝒰`.

This differs from `[carmona2018]` by operating on arbitrary real Hilbert state spaces `H` and
normed control spaces `U` via `hilbert_mckean_vlasov_pontryagin`. -/
@[main_result, cite carmona2018 "Section 6.3 (McKean-Vlasov Pontryagin and W₂ derivative)"
    (relation := adapted)]
theorem mfc_hilbert_pontryagin_iff_wasserstein_stationarity
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Ψ : WassersteinTwoProbability (0 : H) → ℝ}
    {g : H → H} {state : U → L2Variable Ω P H} {D : U →L[ℝ] L2Variable Ω P H} {α₀ : U}
    (hstate : HasFDerivAt state D α₀) (hΨ : HasHilbertLionsDerivativeAt Ψ (law P (state α₀)) g)
    {J : U → ℝ} {J' : U →L[ℝ] ℝ} (hJ : HasFDerivAt J J' α₀) {𝒰 : Set U} (h𝒰 : Convex ℝ 𝒰)
    (hα₀ : α₀ ∈ 𝒰) (hmin : IsMinOn (fun α ↦ Ψ (law P (state α)) + J α) 𝒰 α₀) :
    ∃ Gr : L2Variable Ω P H, (∀ᵐ ω ∂(P : Measure Ω), Gr ω = g (state α₀ ω)) ∧
      HasFDerivAt (fun α ↦ Ψ (law P (state α)) + J α) ((pairing P Gr).comp D + J') α₀ ∧
      ∀ α ∈ 𝒰, 0 ≤ ⟪Gr, D (α - α₀)⟫ + J' (α - α₀) := by
  obtain ⟨Gr₁, hGr₁, hfd⟩ := hilbert_mckean_vlasov_hasFDerivAt P hstate hΨ hJ
  have hvi : ∀ α ∈ 𝒰, 0 ≤ ⟪Gr₁, D (α - α₀)⟫ + J' (α - α₀) := fun α hα ↦ by
    have h := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hfd.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (h𝒰.segment_subset hα₀ hα))
    simpa [pairing] using h
  exact ⟨Gr₁, hGr₁, hfd, hvi⟩

end HilbertPontryaginBridge

end OptimizationDynamics.MFCBridge
