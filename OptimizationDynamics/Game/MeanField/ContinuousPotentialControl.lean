/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.ContinuousStateMFGEquilibrium
public import OptimizationDynamics.Game.MeanField.VariationalMFG
public import OptimizationDynamics.Game.MeanField.HilbertLions
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance

/-!
# Continuous-state potential MFGs and mean-field optimal control (`20.13`, `20.14`)

Builds on the continuous-state discounted mean-field games of `ContinuousStateMFG` and
`ContinuousStateMFGEquilibrium` on compact Polish state-action spaces `(X, A)`.

- **`20.13` (Potential MFGs)**: `IsContinuousPotentialMFG G c₀ Φ F` (population-independent
  dynamics and cost `c(x, a, μ) = c₀(x, a) + F(μ)(x)` with `F` the flat derivative of a potential
  `Φ` on `ProbabilityMeasure X`). Global minimizers of the occupancy potential
  `ν ↦ Φ(marginalX ν) + ∫ c₀ dν` are mean-field equilibria without any convexity
  (`IsContinuousPotentialMFG.equilibrium_of_isMinOn`), the converse holds under Lasry-Lions
  monotonicity (`IsContinuousPotentialMFG.equilibrium_iff_isMinOn`), and weakly continuous
  potentials always admit an equilibrium (`IsContinuousPotentialMFG.exists_equilibrium`).
- **`20.14` (Mean-field optimal control)**: on the set of population-consistent occupancies
  (McKean-Vlasov feasible set, nonempty by Kakutani-Fan-Glicksberg) the social cost
  `ν ↦ ∫ c(x, a, marginalX ν) dν` attains its minimum for arbitrary population-dependent
  costs and transitions (`exists_social_optimal_control`). For separable costs the social
  optimum is exactly an equilibrium of the externality-corrected marginal-cost game
  (`socialCost_isMinOn_iff_marginal_equilibrium`). On separable Hilbert spaces, the
  McKean-Vlasov objective `α ↦ Ψ(law (X α)) + J α` has the Lions chain-rule derivative
  (`hilbert_mckean_vlasov_hasFDerivAt`) and constrained optima satisfy the Pontryagin
  variational inequality (`hilbert_mckean_vlasov_pontryagin`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open OptimizationDynamics.LasryLionsMonotonicity OptimizationDynamics.VariationalMFG
open ProbabilityTheory

namespace OptimizationDynamics.ContinuousMFG

section MixtureBridge

theorem probMix_eq_probCombo {Z : Type*} [MeasurableSpace Z] (μ ν : ProbabilityMeasure Z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : probMix μ ν t = probCombo μ ν ht0 ht1 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [probMix_toMeasure_of_mem_Icc μ ν ⟨ht0, ht1⟩]
  rfl

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

theorem marginalX_probMix (ν₁ ν₂ : ProbabilityMeasure (X × A)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    marginalX (probMix ν₁ ν₂ t) = probMix (marginalX ν₁) (marginalX ν₂) t := by
  rw [probMix_eq_probCombo _ _ ht.1 ht.2, probMix_eq_probCombo _ _ ht.1 ht.2,
    marginalX_probCombo]

/-- Lift of a population-dependent state field `F(μ)(x)` to the state-action space, evaluated
at the state marginal of a state-action distribution. -/
def liftField (F : ProbabilityMeasure X → X → ℝ) :
    ProbabilityMeasure (X × A) → X × A → ℝ :=
  fun ν p ↦ F (marginalX ν) p.1

theorem integral_comp_fst_eq (ν : ProbabilityMeasure (X × A)) {f : X → ℝ}
    (hf : Measurable f) :
    ∫ p, f p.1 ∂(ν : Measure (X × A)) = ∫ x, f x ∂(marginalX ν : Measure X) :=
  (marginalX_integral ν hf.aestronglyMeasurable).symm

/-- Flat (mixture) differentiability of a potential on `ProbabilityMeasure X` lifts to the
state-action space through the state marginal. -/
theorem hasMixtureDerivative_liftField {Φ : ProbabilityMeasure X → ℝ}
    {F : ProbabilityMeasure X → X → ℝ} (hΦ : HasMixtureDerivative Φ F univ)
    (𝒞 : Set (ProbabilityMeasure (X × A))) :
    HasMixtureDerivative (fun ν ↦ Φ (marginalX ν)) (liftField (A := A) F) 𝒞 := by
  intro ν₁ ν₂ _ _
  obtain ⟨hint, hder⟩ := hΦ (mem_univ (marginalX ν₁)) (mem_univ (marginalX ν₂))
  have hint' : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (F (marginalX (probMix ν₁ ν₂ t))) (marginalX ν₁ : Measure X) ∧
        Integrable (F (marginalX (probMix ν₁ ν₂ t))) (marginalX ν₂ : Measure X) := by
    intro t ht
    rw [marginalX_probMix ν₁ ν₂ ht]
    exact hint t ht
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hint' t ht
    exact ⟨(show Integrable _ ((ν₁ : Measure (X × A)).map Prod.fst) from h1).comp_measurable
        measurable_fst,
      (show Integrable _ ((ν₂ : Measure (X × A)).map Prod.fst) from h2).comp_measurable
        measurable_fst⟩
  · obtain ⟨h1, h2⟩ := hint' t ht
    have e1 : ∫ p, liftField F (probMix ν₁ ν₂ t) p ∂(ν₁ : Measure (X × A)) =
        ∫ x, F (marginalX (probMix ν₁ ν₂ t)) x ∂(marginalX ν₁ : Measure X) :=
      (marginalX_integral ν₁ h1.aestronglyMeasurable).symm
    have e2 : ∫ p, liftField F (probMix ν₁ ν₂ t) p ∂(ν₂ : Measure (X × A)) =
        ∫ x, F (marginalX (probMix ν₁ ν₂ t)) x ∂(marginalX ν₂ : Measure X) :=
      (marginalX_integral ν₂ h2.aestronglyMeasurable).symm
    rw [e1, e2, marginalX_probMix ν₁ ν₂ ht]
    exact (hder t ht).congr (fun s hs ↦ by simp only [marginalX_probMix ν₁ ν₂ hs])
      (by simp only [marginalX_probMix ν₁ ν₂ ht])

/-- The Lasry-Lions pairing of a lifted field equals the pairing of the state marginals. -/
theorem llPairing_liftField {F : ProbabilityMeasure X → X → ℝ} (hF : ∀ μ, Measurable (F μ))
    (ν₁ ν₂ : ProbabilityMeasure (X × A)) :
    llPairing (liftField (A := A) F) ν₁ ν₂ = llPairing F (marginalX ν₁) (marginalX ν₂) := by
  simp only [llPairing, liftField, integral_comp_fst_eq _ (hF _)]

theorem isLasryLionsMonotone_liftField {F : ProbabilityMeasure X → X → ℝ}
    (hF : ∀ μ, Measurable (F μ)) (hmono : IsLasryLionsMonotone F univ)
    (𝒞 : Set (ProbabilityMeasure (X × A))) :
    IsLasryLionsMonotone (liftField (A := A) F) 𝒞 := by
  intro ν₁ ν₂ _ _
  rw [llPairing_liftField hF]
  exact hmono (mem_univ _) (mem_univ _)

end MixtureBridge

section Potential

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [Nonempty A] [MeasurableSpace A] [BorelSpace A]

theorem isDiscountedOccupancy_congr (G : ContinuousStateMFG X A)
    (hP : ∀ x a μ μ', G.transition x a μ = G.transition x a μ') (μ μ' : ProbabilityMeasure X)
    (ν : ProbabilityMeasure (X × A)) :
    IsDiscountedOccupancy G μ ν ↔ IsDiscountedOccupancy G μ' ν := by
  simp only [IsDiscountedOccupancy, hP _ _ μ μ']

theorem isMixtureConvex_occupancy (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) :
    IsMixtureConvex {ν : ProbabilityMeasure (X × A) | IsDiscountedOccupancy G μ ν} := by
  intro ν₁ ν₂ h1 h2 t ht
  rw [mem_ofPred_eq, probMix_eq_probCombo _ _ ht.1 ht.2]
  exact isMixtureConvex_isDiscountedOccupancy G μ ν₁ ν₂ h1 h2 t ht.1 ht.2

theorem occupancy_nonempty (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) :
    {ν : ProbabilityMeasure (X × A) | IsDiscountedOccupancy G μ ν}.Nonempty :=
  ⟨_, policyOccupancy_isDiscountedOccupancy G μ (fun _ ↦ Classical.arbitrary A)
    measurable_const⟩

theorem integrable_of_continuous_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {f : Z → ℝ} (hf : Continuous f)
    (ν : ProbabilityMeasure Z) : Integrable f (ν : Measure Z) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun z ↦ hC z (mem_univ z))

/-- Potential structure of a continuous-state discounted MFG: population-independent dynamics
and running cost `c(x, a, μ) = c₀(x, a) + F(μ)(x)`, where `F` is the flat derivative of a
population potential `Φ`. -/
structure IsContinuousPotentialMFG (G : ContinuousStateMFG X A) (c₀ : X × A → ℝ)
    (Φ : ProbabilityMeasure X → ℝ) (F : ProbabilityMeasure X → X → ℝ) : Prop where
  transition_indep : ∀ x a μ μ', G.transition x a μ = G.transition x a μ'
  cost_eq : ∀ x a μ, G.cost x a μ = c₀ (x, a) + F μ x
  continuous_c₀ : Continuous c₀
  hasMixtureDerivative : HasMixtureDerivative Φ F univ

/-- Occupancy potential `ν ↦ Φ(marginalX ν) + ∫ c₀ dν` of a potential MFG. -/
def potentialValue (Φ : ProbabilityMeasure X → ℝ) (c₀ : X × A → ℝ)
    (ν : ProbabilityMeasure (X × A)) : ℝ :=
  Φ (marginalX ν) + ∫ p, c₀ p ∂(ν : Measure (X × A))

namespace IsContinuousPotentialMFG

variable {G : ContinuousStateMFG X A} {c₀ : X × A → ℝ} {Φ : ProbabilityMeasure X → ℝ}
  {F : ProbabilityMeasure X → X → ℝ}

theorem continuous_field (hG : IsContinuousPotentialMFG G c₀ Φ F) (μ : ProbabilityMeasure X) :
    Continuous (F μ) := by
  let a₀ : A := Classical.arbitrary A
  have hc : Continuous fun x : X ↦ G.cost x a₀ μ - c₀ (x, a₀) :=
    (G.cost_continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)).sub
      (hG.continuous_c₀.comp (continuous_id.prodMk continuous_const))
  convert hc using 1
  ext x
  rw [hG.cost_eq]
  ring

theorem measurable_field (hG : IsContinuousPotentialMFG G c₀ Φ F) (μ : ProbabilityMeasure X) :
    Measurable (F μ) :=
  (hG.continuous_field μ).measurable

/-- A continuous-state equilibrium of a potential MFG is exactly a measure-space MFG equilibrium
of the lifted linear-plus-field cost on the (population-independent) occupancy set. -/
theorem equilibrium_iff_measure_equilibrium (hG : IsContinuousPotentialMFG G c₀ Φ F)
    (μ₀ : ProbabilityMeasure X) (ν : ProbabilityMeasure (X × A)) :
    IsContinuousMFGEquilibrium G (marginalX ν) ν ↔
      IsMeasureMFGEquilibrium c₀ (liftField F)
        {ν' : ProbabilityMeasure (X × A) | IsDiscountedOccupancy G μ₀ ν'} ν := by
  have hcongr := isDiscountedOccupancy_congr G hG.transition_indep (marginalX ν) μ₀
  have hc : ∀ ν' : ProbabilityMeasure (X × A),
      ∫ p, G.cost p.1 p.2 (marginalX ν) ∂(ν' : Measure (X × A)) =
        ∫ p, (c₀ p + liftField F ν p) ∂(ν' : Measure (X × A)) := by
    intro ν'
    simp only [hG.cost_eq, liftField, Prod.mk.eta]
  simp only [IsContinuousMFGEquilibrium, IsMeasureMFGEquilibrium, mem_ofPred_eq, hcongr, hc,
    true_and]

/-- **Potential minimizers are continuous-state MFG equilibria (`20.13`, `[lasry2007]`).**
For a continuous-state discounted potential MFG, every global minimizer of the occupancy
potential `ν ↦ Φ(marginalX ν) + ∫ c₀ dν` over the discounted occupancy set is a mean-field
equilibrium; no convexity or monotonicity is required.
This differs from `[lasry2007]` by working with discounted state-action occupancy measures on
compact Polish spaces instead of a PDE potential. -/
@[main_result, cite lasry2007 "Section 2.6 (Potential mean-field games)" (relation := adapted)]
theorem equilibrium_of_isMinOn (hG : IsContinuousPotentialMFG G c₀ Φ F)
    {μ₀ : ProbabilityMeasure X} {ν : ProbabilityMeasure (X × A)}
    (hν : IsDiscountedOccupancy G μ₀ ν)
    (hmin : IsMinOn (potentialValue Φ c₀) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν) :
    IsContinuousMFGEquilibrium G (marginalX ν) ν := by
  rw [hG.equilibrium_iff_measure_equilibrium μ₀]
  exact measure_mfg_equilibrium_of_isMinOn_potential (isMixtureConvex_occupancy G μ₀)
    (hasMixtureDerivative_liftField hG.hasMixtureDerivative _)
    (fun ν' _ ↦ integrable_of_continuous_compact hG.continuous_c₀ ν') hν hmin

/-- **Variational characterization of monotone continuous-state potential MFGs (`20.13`,
`[lasry2007]`).** If the flat derivative `F` of the potential is Lasry-Lions monotone, then a
discounted occupancy `ν` is a continuous-state mean-field equilibrium if and only if it minimizes
the occupancy potential `ν ↦ Φ(marginalX ν) + ∫ c₀ dν`.
This differs from `[lasry2007]` by lifting monotonicity from `ProbabilityMeasure X` to
state-action occupancies through the state marginal. -/
@[main_result, cite lasry2007 "Section 2.6 (Potential mean-field games)" (relation := adapted)]
theorem equilibrium_iff_isMinOn (hG : IsContinuousPotentialMFG G c₀ Φ F)
    (hmono : IsLasryLionsMonotone F univ) {μ₀ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure (X × A)} (hν : IsDiscountedOccupancy G μ₀ ν) :
    IsContinuousMFGEquilibrium G (marginalX ν) ν ↔
      IsMinOn (potentialValue Φ c₀) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν := by
  rw [hG.equilibrium_iff_measure_equilibrium μ₀]
  exact measure_mfg_equilibrium_iff_potential_minimizer (isMixtureConvex_occupancy G μ₀)
    (hasMixtureDerivative_liftField hG.hasMixtureDerivative _)
    (isLasryLionsMonotone_liftField hG.measurable_field hmono _)
    (fun ν' _ ↦ integrable_of_continuous_compact hG.continuous_c₀ ν') hν

/-- **Existence of continuous-state potential MFG equilibria (`20.13`, `[lasry2007]`).**
If the potential `Φ` is weakly continuous, the occupancy potential attains its minimum on the
compact convex discounted occupancy set, and every minimizer is a mean-field equilibrium.
This differs from `[lasry2007]` by obtaining the minimizer from weak compactness of discounted
occupancy measures on compact Polish state-action spaces. -/
@[main_result, cite lasry2007 "Section 2.6 (Potential mean-field games)" (relation := adapted)]
theorem exists_equilibrium (hG : IsContinuousPotentialMFG G c₀ Φ F) (hΦ : Continuous Φ)
    (μ₀ : ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure (X × A), IsDiscountedOccupancy G μ₀ ν ∧
      IsMinOn (potentialValue Φ c₀) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν ∧
      IsContinuousMFGEquilibrium G (marginalX ν) ν := by
  have hcont : Continuous (potentialValue Φ c₀ (A := A)) :=
    (hΦ.comp continuous_marginalX).add
      (ProbabilityMeasure.continuous_integral_continuousMap
        (⟨c₀, hG.continuous_c₀⟩ : C(X × A, ℝ)))
  obtain ⟨ν, hν, hmin⟩ := (isCompact_isDiscountedOccupancy G μ₀).exists_isMinOn
    (occupancy_nonempty G μ₀) hcont.continuousOn
  exact ⟨ν, hν, hmin, hG.equilibrium_of_isMinOn hν hmin⟩

end IsContinuousPotentialMFG

end Potential

section SocialOptimum

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [Nonempty A] [MeasurableSpace A] [BorelSpace A]

/-- Social (planner) cost of a state-action occupancy measured with its own state marginal. -/
def socialCost (G : ContinuousStateMFG X A) (ν : ProbabilityMeasure (X × A)) : ℝ :=
  ∫ p, G.cost p.1 p.2 (marginalX ν) ∂(ν : Measure (X × A))

/-- Population-consistent discounted occupancies: the McKean-Vlasov feasible set. -/
def consistentOccupancies (G : ContinuousStateMFG X A) : Set (ProbabilityMeasure (X × A)) :=
  {ν | IsDiscountedOccupancy G (marginalX ν) ν}

theorem continuous_socialCost (G : ContinuousStateMFG X A) : Continuous (socialCost G) :=
  (continuous_cost_integral G).comp (continuous_marginalX.prodMk continuous_id)

theorem isCompact_consistentOccupancies (G : ContinuousStateMFG X A) :
    IsCompact (consistentOccupancies G) :=
  ((occupancy_closedGraph G).preimage (continuous_marginalX.prodMk continuous_id)).isCompact

theorem consistentOccupancies_nonempty (G : ContinuousStateMFG X A) :
    (consistentOccupancies G).Nonempty := by
  let Ψ : ProbabilityMeasure (X × A) → Set (ProbabilityMeasure (X × A)) := fun ν ↦
    {ν' | IsDiscountedOccupancy G (marginalX ν) ν'}
  have hne : ∀ ν, (Ψ ν).Nonempty := fun ν ↦ occupancy_nonempty G (marginalX ν)
  have hconv : ∀ ν ν₁ ν₂, ν₁ ∈ Ψ ν → ν₂ ∈ Ψ ν →
      ∀ t (ht0 : 0 ≤ t) (ht1 : t ≤ 1), probCombo ν₁ ν₂ ht0 ht1 ∈ Ψ ν :=
    fun ν ν₁ ν₂ h1 h2 t ht0 ht1 ↦
      isMixtureConvex_isDiscountedOccupancy G (marginalX ν) ν₁ ν₂ h1 h2 t ht0 ht1
  have hclosed : IsClosed {p : ProbabilityMeasure (X × A) × ProbabilityMeasure (X × A) |
      p.2 ∈ Ψ p.1} :=
    (occupancy_closedGraph G).preimage
      ((continuous_marginalX.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨ν, hν⟩ := exists_fixed_point_probabilityMeasure hne hconv hclosed
  exact ⟨ν, hν⟩

/-- **Existence of mean-field (McKean-Vlasov) optimal controls (`20.14`, `[carmona2018]`).**
For an arbitrary continuous-state discounted MFG on compact Polish spaces, with jointly continuous
population-dependent costs and transition kernels, the social cost
`ν ↦ ∫ c(x, a, marginalX ν) dν` attains its minimum over the nonempty compact set of
population-consistent discounted occupancies.
This differs from `[carmona2018]` by working with discounted occupancy measures and obtaining
feasibility from the Kakutani-Fan-Glicksberg theorem rather than from SDE well-posedness. -/
@[main_result, cite carmona2018 "Chapter 6 (Optimal control of McKean-Vlasov dynamics)"
    (relation := adapted)]
theorem exists_social_optimal_control (G : ContinuousStateMFG X A) :
    ∃ ν ∈ consistentOccupancies G, IsMinOn (socialCost G) (consistentOccupancies G) ν :=
  (isCompact_consistentOccupancies G).exists_isMinOn (consistentOccupancies_nonempty G)
    (continuous_socialCost G).continuousOn

/-- Externality-corrected (marginal-cost) game: running cost `c(x, a, μ) + e(μ)(x)`. -/
def marginalCostMFG (G : ContinuousStateMFG X A) (e : ProbabilityMeasure X → X → ℝ)
    (he : Continuous fun p : X × ProbabilityMeasure X ↦ e p.2 p.1) : ContinuousStateMFG X A :=
  { G with
    cost := fun x a μ ↦ G.cost x a μ + e μ x
    cost_continuous := G.cost_continuous.add
      (he.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) }

/-- Separable social structure: population-independent dynamics, cost
`c(x, a, μ) = c₀(x, a) + f(μ)(x)`, and the interaction energy `Ψ(μ) = ∫ f(μ) dμ` has flat
derivative `f + e` (the externality `e` is the effect of `μ` on everybody else's cost). -/
structure IsSeparableSocialMFG (G : ContinuousStateMFG X A) (c₀ : X × A → ℝ)
    (f e : ProbabilityMeasure X → X → ℝ) : Prop where
  transition_indep : ∀ x a μ μ', G.transition x a μ = G.transition x a μ'
  cost_eq : ∀ x a μ, G.cost x a μ = c₀ (x, a) + f μ x
  continuous_c₀ : Continuous c₀
  continuous_e : Continuous fun p : X × ProbabilityMeasure X ↦ e p.2 p.1
  hasMixtureDerivative : HasMixtureDerivative (fun μ ↦ ∫ x, f μ x ∂(μ : Measure X))
    (fun μ x ↦ f μ x + e μ x) univ

namespace IsSeparableSocialMFG

variable {G : ContinuousStateMFG X A} {c₀ : X × A → ℝ} {f e : ProbabilityMeasure X → X → ℝ}

theorem continuous_f (hG : IsSeparableSocialMFG G c₀ f e) (μ : ProbabilityMeasure X) :
    Continuous (f μ) := by
  let a₀ : A := Classical.arbitrary A
  have hc : Continuous fun x : X ↦ G.cost x a₀ μ - c₀ (x, a₀) :=
    (G.cost_continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)).sub
      (hG.continuous_c₀.comp (continuous_id.prodMk continuous_const))
  convert hc using 1
  ext x
  rw [hG.cost_eq]
  ring

/-- The marginal-cost game of a separable social MFG is a continuous potential MFG whose
occupancy potential is the social cost. -/
theorem isContinuousPotentialMFG (hG : IsSeparableSocialMFG G c₀ f e) :
    IsContinuousPotentialMFG (marginalCostMFG G e hG.continuous_e) c₀
      (fun μ ↦ ∫ x, f μ x ∂(μ : Measure X)) (fun μ x ↦ f μ x + e μ x) where
  transition_indep := hG.transition_indep
  cost_eq x a μ := by
    change G.cost x a μ + e μ x = _
    rw [hG.cost_eq]
    ring
  continuous_c₀ := hG.continuous_c₀
  hasMixtureDerivative := hG.hasMixtureDerivative

theorem socialCost_eq_potentialValue (hG : IsSeparableSocialMFG G c₀ f e)
    (ν : ProbabilityMeasure (X × A)) :
    socialCost G ν = potentialValue (fun μ ↦ ∫ x, f μ x ∂(μ : Measure X)) c₀ ν := by
  have hi1 : Integrable (fun p : X × A ↦ c₀ p) (ν : Measure (X × A)) :=
    integrable_of_continuous_compact hG.continuous_c₀ ν
  have hi2 : Integrable (fun p : X × A ↦ f (marginalX ν) p.1) (ν : Measure (X × A)) :=
    integrable_of_continuous_compact ((hG.continuous_f _).comp continuous_fst) ν
  simp only [socialCost, potentialValue, hG.cost_eq, Prod.mk.eta]
  rw [integral_add hi1 hi2, integral_comp_fst_eq ν (hG.continuous_f _).measurable]
  ring

theorem occupancy_marginal_iff (hG : IsSeparableSocialMFG G c₀ f e)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure (X × A)) :
    IsDiscountedOccupancy (marginalCostMFG G e hG.continuous_e) μ ν ↔
      IsDiscountedOccupancy G μ ν :=
  Iff.rfl

/-- **Social optima are equilibria of the externality-corrected game (`20.14`,
`[carmona2018]`).** For a separable social MFG, every minimizer of the social cost over the
discounted occupancy set is a mean-field equilibrium of the marginal-cost game with running cost
`c(x, a, μ) + e(μ)(x)`; no convexity is required.
This differs from `[carmona2018]` by deriving the Lions-derivative externality correction from
the flat derivative of the interaction energy on discounted occupancy measures. -/
@[main_result, cite carmona2018 "Section 6.2 (Mean-field games versus McKean-Vlasov control)"
    (relation := adapted)]
theorem marginal_equilibrium_of_socialCost_isMinOn (hG : IsSeparableSocialMFG G c₀ f e)
    {μ₀ : ProbabilityMeasure X} {ν : ProbabilityMeasure (X × A)}
    (hν : IsDiscountedOccupancy G μ₀ ν)
    (hmin : IsMinOn (socialCost G) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν) :
    IsContinuousMFGEquilibrium (marginalCostMFG G e hG.continuous_e) (marginalX ν) ν := by
  refine hG.isContinuousPotentialMFG.equilibrium_of_isMinOn (μ₀ := μ₀) hν ?_
  intro ν' hν'
  have h := hmin hν'
  simp only [mem_ofPred_eq, hG.socialCost_eq_potentialValue] at h
  exact h

/-- **Social optimum versus marginal-cost equilibrium (`20.14`, `[carmona2018]`).** If moreover
the marginal field `f + e` is Lasry-Lions monotone, a discounted occupancy minimizes the social
cost if and only if it is a mean-field equilibrium of the externality-corrected game.
This differs from `[carmona2018]` by establishing the converse through mixture convexity of the
interaction energy instead of a Pontryagin forward-backward system. -/
@[main_result, cite carmona2018 "Section 6.2 (Mean-field games versus McKean-Vlasov control)"
    (relation := adapted)]
theorem socialCost_isMinOn_iff_marginal_equilibrium (hG : IsSeparableSocialMFG G c₀ f e)
    (hmono : IsLasryLionsMonotone (fun μ x ↦ f μ x + e μ x) univ)
    {μ₀ : ProbabilityMeasure X} {ν : ProbabilityMeasure (X × A)}
    (hν : IsDiscountedOccupancy G μ₀ ν) :
    IsMinOn (socialCost G) {ν' | IsDiscountedOccupancy G μ₀ ν'} ν ↔
      IsContinuousMFGEquilibrium (marginalCostMFG G e hG.continuous_e) (marginalX ν) ν := by
  rw [hG.isContinuousPotentialMFG.equilibrium_iff_isMinOn hmono (μ₀ := μ₀) hν]
  have hfun : socialCost G = potentialValue (fun μ ↦ ∫ x, f μ x ∂(μ : Measure X)) c₀ :=
    funext hG.socialCost_eq_potentialValue
  rw [hfun]
  rfl

end IsSeparableSocialMFG

end SocialOptimum

section HilbertMcKeanVlasov

open HilbertLions

variable {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Lions chain rule for McKean-Vlasov control on Hilbert spaces (`20.14`,
`[carmona2018]`).** Let the controlled state `α ↦ X α ∈ L²(Ω, P; H)` be Fréchet differentiable
at `α₀` with derivative `D`, let `Ψ` have Hilbert Lions derivative `g` at `law (X α₀)`, and let the
running cost `J` be Fréchet differentiable. Then the McKean-Vlasov objective
`α ↦ Ψ(law (X α)) + J α` is Fréchet differentiable at `α₀` with derivative
`β ↦ ⟪g(X α₀), D β⟫_{L²} + J' β`.
This differs from `[carmona2018]` by working with coherent Hilbert Lions derivatives on arbitrary
probability spaces and arbitrary normed control spaces. -/
@[main_result, cite carmona2018 "Section 6.3 (Pontryagin principle for McKean-Vlasov control)"
    (relation := adapted)]
theorem hilbert_mckean_vlasov_hasFDerivAt {Ψ : WassersteinTwoProbability (0 : H) → ℝ}
    {g : H → H} {state : U → L2Variable Ω P H} {D : U →L[ℝ] L2Variable Ω P H} {α₀ : U}
    (hstate : HasFDerivAt state D α₀) (hΨ : HasHilbertLionsDerivativeAt Ψ (law P (state α₀)) g)
    {J : U → ℝ} {J' : U →L[ℝ] ℝ} (hJ : HasFDerivAt J J' α₀) :
    ∃ Gr : L2Variable Ω P H, (∀ᵐ ω ∂(P : Measure Ω), Gr ω = g (state α₀ ω)) ∧
      HasFDerivAt (fun α ↦ Ψ (law P (state α)) + J α) ((pairing P Gr).comp D + J') α₀ := by
  obtain ⟨Gr, hGr, hlift⟩ := hΨ.lift P (state α₀) rfl
  exact ⟨Gr, hGr, (HasFDerivAt.comp α₀ hlift hstate).add hJ⟩

/-- **Pontryagin variational inequality for Hilbert McKean-Vlasov control (`20.14`,
`[carmona2018]`).** If `α₀` minimizes the McKean-Vlasov objective `α ↦ Ψ(law (X α)) + J α` over
a convex set of admissible controls, then the Lions gradient `g(X α₀)` satisfies
`0 ≤ ⟪g(X α₀), D(α - α₀)⟫_{L²} + J'(α - α₀)` for every admissible `α`.
This differs from `[carmona2018]` by stating the first-order condition for an abstract
differentiable state map instead of a controlled SDE with adjoint BSDE. -/
@[main_result, cite carmona2018 "Section 6.3 (Pontryagin principle for McKean-Vlasov control)"
    (relation := adapted)]
theorem hilbert_mckean_vlasov_pontryagin {Ψ : WassersteinTwoProbability (0 : H) → ℝ}
    {g : H → H} {state : U → L2Variable Ω P H} {D : U →L[ℝ] L2Variable Ω P H} {α₀ : U}
    (hstate : HasFDerivAt state D α₀) (hΨ : HasHilbertLionsDerivativeAt Ψ (law P (state α₀)) g)
    {J : U → ℝ} {J' : U →L[ℝ] ℝ} (hJ : HasFDerivAt J J' α₀) {𝒰 : Set U} (h𝒰 : Convex ℝ 𝒰)
    (hα₀ : α₀ ∈ 𝒰) (hmin : IsMinOn (fun α ↦ Ψ (law P (state α)) + J α) 𝒰 α₀) :
    ∃ Gr : L2Variable Ω P H, (∀ᵐ ω ∂(P : Measure Ω), Gr ω = g (state α₀ ω)) ∧
      ∀ α ∈ 𝒰, 0 ≤ ⟪Gr, D (α - α₀)⟫ + J' (α - α₀) := by
  obtain ⟨Gr, hGr, hD⟩ := hilbert_mckean_vlasov_hasFDerivAt P hstate hΨ hJ
  refine ⟨Gr, hGr, fun α hα ↦ ?_⟩
  have h := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hD.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (h𝒰.segment_subset hα₀ hα))
  simpa [pairing] using h

end HilbertMcKeanVlasov

end OptimizationDynamics.ContinuousMFG
