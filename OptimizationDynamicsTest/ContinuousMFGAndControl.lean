/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.ContinuousPotentialControl
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# Regression tests for continuous-state MFGs, potential MFGs and mean-field control

Non-vacuous witnesses on the continuous state-action space `[0, 1] × [0, 1]` with a genuinely
population-dependent running cost, a two-dimensional Hilbert-space McKean-Vlasov control problem,
and axiom audits for every new `@[main_result]`:
- `20.08` Kakutani-Fan-Glicksberg on locally convex spaces and on `ProbabilityMeasure`
- `20.05` Bellman value continuity, measurable optimal policies, full-history verification
- `20.06`-`20.08` occupancy closed graph, Bellman characterization and equilibrium existence
- `20.13` continuous-state potential MFG minimizer equivalence and existence
- `20.14` social optimum existence, marginal-cost equilibria, Hilbert Lions chain rule and
  Pontryagin variational inequality
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open OptimizationDynamics OptimizationDynamics.ContinuousMFG
open OptimizationDynamics.LasryLionsMonotonicity OptimizationDynamics.HilbertLions
open scoped ENNReal RealInnerProductSpace

namespace OptimizationDynamicsTest.ContinuousMFGAndControl

private abbrev UnitDom := Icc (0 : ℝ) 1

private def x₀ : UnitDom := ⟨0, by simp⟩

private def mean (μ : ProbabilityMeasure UnitDom) : ℝ :=
  ∫ y : UnitDom, (y : ℝ) ∂(μ : Measure UnitDom)

private lemma continuous_mean : Continuous mean :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨Subtype.val, continuous_subtype_val⟩ : C(UnitDom, ℝ))

private lemma integrable_val (μ : ProbabilityMeasure UnitDom) :
    Integrable (fun y : UnitDom ↦ (y : ℝ)) (μ : Measure UnitDom) :=
  (integrable_const (1 : ℝ)).mono' continuous_subtype_val.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      have hy := y.2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hy.1], hy.2⟩)

/-- A continuous-state discounted MFG on `[0, 1] × [0, 1]`: quadratic tracking cost
`(x - a)²` plus the population interaction `x · mean(μ)`, constant restart dynamics. -/
private def G₀ : ContinuousStateMFG UnitDom UnitDom where
  init := ⟨Measure.dirac x₀, inferInstance⟩
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost x a μ := ((x : ℝ) - a) ^ 2 + (x : ℝ) * mean μ
  cost_continuous :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).pow 2).add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_mean.comp continuous_snd))
  transition _ _ _ := ⟨Measure.dirac x₀, inferInstance⟩
  transition_continuous := continuous_const

/-- `μ ↦ (k / 2) · mean(μ)²` has flat derivative `x ↦ k · x · mean(μ)`. -/
private lemma hasMixtureDerivative_sq_mean (k : ℝ) :
    HasMixtureDerivative (fun μ ↦ k / 2 * mean μ ^ 2) (fun μ x ↦ k * ((x : ℝ) * mean μ))
      univ := by
  intro μ ν _ _
  refine ⟨fun t _ ↦ ⟨((integrable_val μ).mul_const _).const_mul _,
    ((integrable_val ν).mul_const _).const_mul _⟩, fun t ht ↦ ?_⟩
  have hmean : ∀ s ∈ Icc (0 : ℝ) 1, mean (probMix μ ν s) = (1 - s) * mean μ + s * mean ν :=
    fun s hs ↦ integral_probMix hs (integrable_val μ) (integrable_val ν)
  have hderiv : HasDerivAt (fun s : ℝ ↦ k / 2 * ((1 - s) * mean μ + s * mean ν) ^ 2)
      (k * (((1 - t) * mean μ + t * mean ν) * (mean ν - mean μ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * mean μ + s * mean ν) (mean ν - mean μ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * mean μ) ((-1) * mean μ) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).mul_const (mean μ)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * mean ν) (1 * mean ν) t :=
        (hasDerivAt_id t).mul_const (mean ν)
      convert h1.add h2 using 1
      ring
    convert (hlin.pow 2).const_mul (k / 2) using 1
    ring
  have hdiff : ∫ x : UnitDom, k * ((x : ℝ) * mean (probMix μ ν t)) ∂(ν : Measure UnitDom) -
      ∫ x : UnitDom, k * ((x : ℝ) * mean (probMix μ ν t)) ∂(μ : Measure UnitDom) =
      k * (((1 - t) * mean μ + t * mean ν) * (mean ν - mean μ)) := by
    rw [integral_const_mul, integral_const_mul, integral_mul_const, integral_mul_const,
      hmean t ht]
    change k * (mean ν * _) - k * (mean μ * _) = _
    ring
  rw [hdiff]
  exact hderiv.hasDerivWithinAt.congr (fun s hs ↦ by simp only [hmean s hs]) (by
    simp only [hmean t ht])

private lemma isLasryLionsMonotone_mean :
    IsLasryLionsMonotone (fun (μ : ProbabilityMeasure UnitDom) (x : UnitDom) ↦
      1 * ((x : ℝ) * mean μ)) univ := by
  have hk := hilbert_kernel_lasry_lions_monotone (fun x : UnitDom ↦ (x : ℝ)) integrable_val
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm, one_mul, mean] using hk

/-- The interaction cost of `G₀` is a potential game with potential `mean(μ)² / 2`. -/
private lemma G₀_potential :
    IsContinuousPotentialMFG G₀ (fun p ↦ ((p.1 : ℝ) - p.2) ^ 2) (fun μ ↦ 1 / 2 * mean μ ^ 2)
      (fun μ x ↦ 1 * ((x : ℝ) * mean μ)) where
  transition_indep _ _ _ _ := rfl
  cost_eq x a μ := by
    change ((x : ℝ) - a) ^ 2 + (x : ℝ) * mean μ = _
    ring
  continuous_c₀ :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).pow 2
  hasMixtureDerivative := hasMixtureDerivative_sq_mean 1

/-- `20.05`-`20.08`: the population-dependent game `G₀` has a continuous Bellman value, an
equilibrium together with a measurable Bellman-optimal policy, and every equilibrium beats every
measurable full-history strategy. -/
example :
    Continuous (representativeValue G₀) ∧
    (∃ (μ : ProbabilityMeasure UnitDom) (ν : ProbabilityMeasure (UnitDom × UnitDom)),
      IsContinuousMFGEquilibrium G₀ μ ν ∧
        ∃ π : UnitDom → UnitDom, Measurable π ∧
          ∀ x, bellmanQ G₀ μ (representativeValue G₀ μ) x (π x) =
            representativeValue G₀ μ x) ∧
    (∀ (μ : ProbabilityMeasure UnitDom) (ν : ProbabilityMeasure (UnitDom × UnitDom)),
      IsContinuousMFGEquilibrium G₀ μ ν → ∀ σ : HistoryPolicy UnitDom UnitDom,
        ∫ p, G₀.cost p.1 p.2 μ ∂(ν : Measure (UnitDom × UnitDom)) ≤ historyReturn G₀ μ σ) :=
  ⟨continuous_representativeValue G₀, exists_continuous_mfg_equilibrium G₀,
    fun _ _ h σ ↦ h.historyReturn_le G₀ σ⟩

/-- `20.13`: equilibria of the monotone potential game `G₀` are exactly the occupancy-potential
minimizers, and such an equilibrium exists. -/
example :
    (∀ ν : ProbabilityMeasure (UnitDom × UnitDom), IsDiscountedOccupancy G₀ G₀.init ν →
      (IsContinuousMFGEquilibrium G₀ (marginalX ν) ν ↔
        IsMinOn (potentialValue (fun μ ↦ 1 / 2 * mean μ ^ 2)
            (fun p : UnitDom × UnitDom ↦ ((p.1 : ℝ) - p.2) ^ 2))
          {ν' : ProbabilityMeasure (UnitDom × UnitDom) | IsDiscountedOccupancy G₀ G₀.init ν'} ν)) ∧
    ∃ ν : ProbabilityMeasure (UnitDom × UnitDom), IsDiscountedOccupancy G₀ G₀.init ν ∧
      IsContinuousMFGEquilibrium G₀ (marginalX ν) ν :=
  ⟨fun _ hν ↦ G₀_potential.equilibrium_iff_isMinOn isLasryLionsMonotone_mean hν,
    let ⟨ν, hν, _, heq⟩ := G₀_potential.exists_equilibrium
      ((continuous_mean.pow 2).const_mul _) G₀.init
    ⟨ν, hν, heq⟩⟩

/-- `20.14`: the social cost of `G₀` attains its minimum on population-consistent occupancies,
and social optima are equilibria of the externality-corrected game with doubled interaction. -/
example :
    (∃ ν ∈ consistentOccupancies G₀, IsMinOn (socialCost G₀) (consistentOccupancies G₀) ν) ∧
    ∃ hG : IsSeparableSocialMFG G₀ (fun p ↦ ((p.1 : ℝ) - p.2) ^ 2)
        (fun μ x ↦ (x : ℝ) * mean μ) (fun μ x ↦ (x : ℝ) * mean μ),
      ∀ ν : ProbabilityMeasure (UnitDom × UnitDom), IsDiscountedOccupancy G₀ G₀.init ν →
        IsMinOn (socialCost G₀)
          {ν' : ProbabilityMeasure (UnitDom × UnitDom) | IsDiscountedOccupancy G₀ G₀.init ν'} ν →
        IsContinuousMFGEquilibrium
          (marginalCostMFG G₀ (fun μ x ↦ (x : ℝ) * mean μ) hG.continuous_e) (marginalX ν) ν := by
  refine ⟨exists_social_optimal_control G₀, ?_⟩
  have he : Continuous fun p : UnitDom × ProbabilityMeasure UnitDom ↦ (p.1 : ℝ) * mean p.2 :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_mean.comp continuous_snd)
  have hΨ : (fun μ : ProbabilityMeasure UnitDom ↦
      ∫ x : UnitDom, (x : ℝ) * mean μ ∂(μ : Measure UnitDom)) =
      fun μ ↦ 2 / 2 * mean μ ^ 2 := by
    funext μ
    rw [integral_mul_const]
    change mean μ * mean μ = _
    ring
  have hF : (fun (μ : ProbabilityMeasure UnitDom) (x : UnitDom) ↦
      (x : ℝ) * mean μ + (x : ℝ) * mean μ) =
      fun μ (x : UnitDom) ↦ 2 * ((x : ℝ) * mean μ) := by
    funext μ x
    ring
  let hG : IsSeparableSocialMFG G₀ (fun p ↦ ((p.1 : ℝ) - p.2) ^ 2)
      (fun μ x ↦ (x : ℝ) * mean μ) (fun μ x ↦ (x : ℝ) * mean μ) :=
    { transition_indep := fun _ _ _ _ ↦ rfl
      cost_eq := fun _ _ _ ↦ rfl
      continuous_c₀ := G₀_potential.continuous_c₀
      continuous_e := he
      hasMixtureDerivative := by
        rw [hΨ, hF]
        exact hasMixtureDerivative_sq_mean 2 }
  exact ⟨hG, fun _ hν hmin ↦ hG.marginal_equilibrium_of_socialCost_isMinOn hν hmin⟩

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

local instance : MeasurableSpace E2 := borel E2
local instance : BorelSpace E2 := ⟨rfl⟩

/-- `20.14`: a scalar-controlled McKean-Vlasov problem on `L²(Ω, P; ℝ²)` with variance cost:
the Lions chain rule identifies the derivative of `α ↦ Var(law (α • Y)) + α²`. -/
example {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (Y : L2Variable Ω P E2)
    (α₀ : ℝ) :
    ∃ Gr : L2Variable Ω P E2,
      (∀ᵐ ω ∂(P : Measure Ω), Gr ω = (2 : ℝ) • ((α₀ • Y) ω - meanVec (law P (α₀ • Y)))) ∧
      HasFDerivAt (fun α : ℝ ↦ variance (law P (α • Y)) + α ^ 2)
        ((pairing P Gr).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight Y) +
          (2 * α₀) • ContinuousLinearMap.id ℝ ℝ) α₀ := by
  have hstate : HasFDerivAt (fun α : ℝ ↦ α • Y) ((ContinuousLinearMap.id ℝ ℝ).smulRight Y) α₀ :=
    (hasFDerivAt_id α₀).smul_const Y
  have hJ : HasFDerivAt (fun α : ℝ ↦ α ^ 2) ((2 * α₀) • ContinuousLinearMap.id ℝ ℝ) α₀ := by
    have h := (hasDerivAt_pow 2 α₀).hasFDerivAt
    convert h using 1
    ext
    simp
  exact hilbert_mckean_vlasov_hasFDerivAt P hstate
    (hasHilbertLionsDerivativeAt_variance (law P (α₀ • Y))) hJ

#print axioms kakutani_fan_glicksberg
#print axioms exists_fixed_point_probabilityMeasure
#print axioms continuous_representativeValue
#print axioms exists_measurable_optimal_policy
#print axioms bellman_verification_history
#print axioms occupancy_closedGraph
#print axioms continuous_mfg_equilibrium_iff_bellman
#print axioms exists_continuous_mfg_equilibrium
#print axioms IsContinuousPotentialMFG.equilibrium_of_isMinOn
#print axioms IsContinuousPotentialMFG.equilibrium_iff_isMinOn
#print axioms IsContinuousPotentialMFG.exists_equilibrium
#print axioms exists_social_optimal_control
#print axioms IsSeparableSocialMFG.marginal_equilibrium_of_socialCost_isMinOn
#print axioms IsSeparableSocialMFG.socialCost_isMinOn_iff_marginal_equilibrium
#print axioms hilbert_mckean_vlasov_hasFDerivAt
#print axioms hilbert_mckean_vlasov_pontryagin

end OptimizationDynamicsTest.ContinuousMFGAndControl
