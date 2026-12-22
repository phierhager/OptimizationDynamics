/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.McKeanVlasovFlow
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Invariance
import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoComplete
public import OptimizationDynamics.Game.MeanField.ContinuousStateMFG -- shake: keep

/-!
# McKean–Vlasov law stability, Hilbert dissipativity and Polish Markov semigroups (`20.01`, `20.02`)

Builds on the continuous-time `L²(P; E)` McKean–Vlasov flows of `McKeanVlasovFlow` to prove:

- **Canonical measure evolutions (`mvFlow`, `brownianMvFlow`)**: measure-preserving invariance,
  weak uniqueness (`mckeanVlasov_law_eq_mvFlow`), `W₂`-continuity and weak continuity in time,
  and exponential `W₂` stability in the initial distribution (`mvFlow_dist_le`,
  `brownianMvFlow_dist_le`) via optimal `W₂` couplings.
- **Hilbert-space dissipativity (`IsDissipativeDrift`)**: exponential `W₂` contraction
  (`mvFlow_dissipative_dist_le`, `brownianMvFlow_dissipative_dist_le`), the autonomous cocycle
  property, and global existence and uniqueness of a stationary `P₂(H)` distribution
  (`mvFlow_existsUnique_stationary`).
- **Polish probability-measure evolutions (`MarkovSemigroup`)**: continuous-time `P(X)`-valued
  Feller/Chapman–Kolmogorov Markov semigroups on arbitrary Polish/metrizable Borel spaces `X`
  (without compactness), weak continuity in time and initial distribution, and weak ergodic
  convergence (`markovSemigroup_ergodic_weak`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open ProbabilityTheory OptimizationDynamics.HilbertLions OptimizationDynamics.McKeanVlasovFlow

namespace OptimizationDynamics.McKeanVlasovFlow

section CanonicalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] [StandardBorelSpace E] in
/-- Pullback along a measure-preserving map leaves the `L²`-pushforward law invariant. -/
theorem law_compMeasurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : ProbabilityMeasure Ω₁) (P₂ : ProbabilityMeasure Ω₂) (f : Ω₁ → Ω₂)
    (hf : MeasurePreserving f (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)) (Y : L2Variable Ω₂ P₂ E) :
    law P₁ ((Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ f hf).toContinuousLinearMap Y) =
      law P₂ Y := by
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [law_toMeasure, law_toMeasure]
  have hcoe :
      ((Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ f hf).toContinuousLinearMap Y : Ω₁ → E)
        =ᵐ[(P₁ : Measure Ω₁)] (Y : Ω₂ → E) ∘ f :=
    Lp.coeFn_compMeasurePreserving Y hf
  rw [Measure.map_congr hcoe, ← Measure.map_map (Lp.stronglyMeasurable Y).measurable
    hf.measurable, hf.map_eq]

/-- Pulling back a McKean–Vlasov solution along a measure-preserving map yields the solution
for the pulled-back initial data and forcing. -/
theorem compMeasurePreserving_solution {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : ProbabilityMeasure Ω₁) (P₂ : ProbabilityMeasure Ω₂) (f : Ω₁ → Ω₂)
    (hf : MeasurePreserving f (P₁ : Measure Ω₁) (P₂ : Measure Ω₂))
    (b : LipschitzDrift E) (N : ℝ → L2Variable Ω₂ P₂ E) (hN : Continuous N)
    (ξ : L2Variable Ω₂ P₂ E) :
    let T := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ f hf).toContinuousLinearMap
    solution P₁ b (fun t ↦ T (N t)) (T.continuous.comp hN) (T ξ) =
      fun t ↦ T (solution P₂ b N hN ξ t) := by
  intro T
  refine ((mckeanVlasov_existsUnique P₁ b (fun t ↦ T (N t)) (T.continuous.comp hN) (T ξ)).unique
    ⟨continuous_solution P₁ _ _ _ _, solution_eq P₁ _ _ _ _⟩
    ⟨T.continuous.comp (continuous_solution P₂ b N hN ξ), fun t ↦ ?_⟩)
  have hTlift : ∀ s, b.lift P₁ s (T (solution P₂ b N hN ξ s)) =
      T (b.lift P₂ s (solution P₂ b N hN ξ s)) := by
    intro s
    ext1
    have hlaw := law_compMeasurePreserving P₁ P₂ f hf (solution P₂ b N hN ξ s)
    have h2 : (T (b.lift P₂ s (solution P₂ b N hN ξ s)) : Ω₁ → E) =ᵐ[(P₁ : Measure Ω₁)]
        ((b.lift P₂ s (solution P₂ b N hN ξ s)) : Ω₂ → E) ∘ f :=
      Lp.coeFn_compMeasurePreserving (b.lift P₂ s (solution P₂ b N hN ξ s)) hf
    have h4 : (T (solution P₂ b N hN ξ s) : Ω₁ → E) =ᵐ[(P₁ : Measure Ω₁)]
        (solution P₂ b N hN ξ s : Ω₂ → E) ∘ f :=
      Lp.coeFn_compMeasurePreserving (solution P₂ b N hN ξ s) hf
    filter_upwards [b.lift_ae P₁ s (T (solution P₂ b N hN ξ s)), h2,
      hf.quasiMeasurePreserving.ae (b.lift_ae P₂ s (solution P₂ b N hN ξ s)), h4]
      with ω w1 w2 w3 w4
    rw [w1, w2, Function.comp_apply, w3, hlaw]
    exact congrArg (fun x ↦ b.toFun s x (law P₂ (solution P₂ b N hN ξ s))) w4
  simp_rw [hTlift]
  have hint := T.intervalIntegral_comp_comm
    ((b.continuous_lift_comp P₂ (continuous_solution P₂ b N hN ξ)).intervalIntegrable
      (μ := volume) 0 t)
  rw [hint]
  have heq := congrArg T (solution_eq P₂ b N hN ξ t)
  simpa [map_add] using heq

/-- Canonical deterministic continuous-time **McKean–Vlasov measure flow**
`mvFlow b μ₀ : ℝ → P₂(E)`, defined as the law of the canonical `(E, μ₀)` McKean–Vlasov trajectory
started at `identityVariable μ₀`. -/
def mvFlow (b : LipschitzDrift E) (μ₀ : WassersteinTwoProbability (0 : E)) (t : ℝ) :
    WassersteinTwoProbability (0 : E) :=
  law μ₀.toProbabilityMeasure
    (solution μ₀.toProbabilityMeasure b 0 continuous_const (identityVariable μ₀) t)

/-- Canonical **Brownian McKean–Vlasov measure flow** `brownianMvFlow b σ μ₀ : ℝ → P₂(E)`,
defined on the constructed product Wiener space `μ₀ ⊗ wienerMeasure`. -/
def brownianMvFlow (b : LipschitzDrift E) (σ : E) (μ₀ : WassersteinTwoProbability (0 : E))
    (t : ℝ) : WassersteinTwoProbability (0 : E) :=
  law (prodWienerProb μ₀.toProbabilityMeasure)
    (solution (prodWienerProb μ₀.toProbabilityMeasure) b
      (brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
        (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ)
      (continuous_brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
        (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ)
      (prodWienerInit μ₀) t)

theorem mvFlow_zero (b : LipschitzDrift E) (μ₀ : WassersteinTwoProbability (0 : E)) :
    mvFlow b μ₀ 0 = μ₀ := by
  have h0 : solution μ₀.toProbabilityMeasure b 0 continuous_const (identityVariable μ₀) 0 =
      identityVariable μ₀ := by
    rw [solution_eq]
    simp
  rw [mvFlow, h0, law_identityVariable]

theorem continuous_mvFlow (b : LipschitzDrift E) (μ₀ : WassersteinTwoProbability (0 : E)) :
    Continuous (mvFlow b μ₀) :=
  (lipschitz_law μ₀.toProbabilityMeasure (H := E)).continuous.comp
    (continuous_solution μ₀.toProbabilityMeasure b 0 continuous_const (identityVariable μ₀))

/-- Every continuous-time `P₂(E)` McKean–Vlasov curve yields a weakly continuous
`ProbabilityMeasure E` trajectory (`20.01`). -/
theorem continuous_toProbabilityMeasure_mvFlow (b : LipschitzDrift E)
    (μ₀ : WassersteinTwoProbability (0 : E)) :
    Continuous fun t ↦ (mvFlow b μ₀ t).toProbabilityMeasure :=
  (WassersteinTwoProbability.continuous_toProbabilityMeasure (0 : E)).comp
    (continuous_mvFlow b μ₀)

theorem continuous_brownianMvFlow (b : LipschitzDrift E) (σ : E)
    (μ₀ : WassersteinTwoProbability (0 : E)) : Continuous (brownianMvFlow b σ μ₀) :=
  (lipschitz_law (prodWienerProb μ₀.toProbabilityMeasure) (H := E)).continuous.comp
    (continuous_solution _ b _ _ _)

/-- **Weak (law) uniqueness of McKean–Vlasov dynamics (`20.02`, `[sznitman1991]`).**
On any probability space `(Ω, P)` and for any `L²(P; E)` initial variable `ξ`, the law curve
`t ↦ law P (X_t)` of the `N = 0` McKean–Vlasov solution coincides with `mvFlow b (law P ξ) t`. -/
theorem mckeanVlasov_law_eq_mvFlow {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (b : LipschitzDrift E) (ξ : L2Variable Ω P E) (t : ℝ) :
    law P (solution P b 0 continuous_const ξ t) = mvFlow b (law P ξ) t := by
  have hmp : MeasurePreserving (ξ : Ω → E) (P : Measure Ω)
      ((law P ξ).toProbabilityMeasure : Measure E) :=
    ⟨(Lp.stronglyMeasurable ξ).measurable, rfl⟩
  let T := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ (ξ : Ω → E) hmp).toContinuousLinearMap
  have hTξ : T (identityVariable (law P ξ)) = ξ := by
    ext1
    have h1 : (T (identityVariable (law P ξ)) : Ω → E) =ᵐ[(P : Measure Ω)]
        (identityVariable (law P ξ) : E → E) ∘ (ξ : Ω → E) :=
      Lp.coeFn_compMeasurePreserving (identityVariable (law P ξ)) hmp
    filter_upwards [h1, hmp.quasiMeasurePreserving.ae (identityVariable_ae (law P ξ))]
      with ω w1 w2
    rw [w1, Function.comp_apply, w2]; rfl
  have hsol := compMeasurePreserving_solution P (law P ξ).toProbabilityMeasure (ξ : Ω → E) hmp
    b (0 : ℝ → L2Variable E (law P ξ).toProbabilityMeasure E) continuous_const
    (identityVariable (law P ξ))
  have hN0 : (fun t ↦ T ((0 : ℝ → L2Variable E (law P ξ).toProbabilityMeasure E) t)) = 0 := by
    funext s; simp
  have hsol_congr : solution P b
      (fun t ↦ T ((0 : ℝ → L2Variable E (law P ξ).toProbabilityMeasure E) t))
      (T.continuous.comp continuous_const) (T (identityVariable (law P ξ))) =
      solution P b 0 continuous_const ξ :=
    solution_congr P b (T.continuous.comp continuous_const) continuous_const hN0 hTξ
  have hsol' : solution P b 0 continuous_const ξ t =
      T (solution (law P ξ).toProbabilityMeasure b 0 continuous_const
        (identityVariable (law P ξ)) t) := by
    rw [← hsol_congr]
    exact congrFun hsol t
  rw [hsol']
  exact law_compMeasurePreserving P (law P ξ).toProbabilityMeasure (ξ : Ω → E) hmp _

omit [CompleteSpace E] in
/-- Helper: optimal coupling `(ξ, η)` of `μ₀, ν₀` on `E × E` satisfies `‖ξ - η‖ = dist μ₀ ν₀`. -/
private theorem optimalCoupling_norm_sub (Q : ProbabilityMeasure (E × E))
    {μ₀ ν₀ : WassersteinTwoProbability (0 : E)}
    (hopt : (∫⁻ z, edist z.1 z.2 ^ 2 ∂(Q : Measure (E × E))) =
      wassersteinTwoCost (μ₀.toProbabilityMeasure : Measure E)
        (ν₀.toProbabilityMeasure : Measure E))
    (hfst : MeasurePreserving Prod.fst (Q : Measure (E × E))
      (μ₀.toProbabilityMeasure : Measure E))
    (hsnd : MeasurePreserving Prod.snd (Q : Measure (E × E))
      (ν₀.toProbabilityMeasure : Measure E)) :
    ‖(Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.fst hfst).toContinuousLinearMap
        (identityVariable μ₀) -
      (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.snd hsnd).toContinuousLinearMap
        (identityVariable ν₀)‖ = dist μ₀ ν₀ := by
  let ξ := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.fst hfst).toContinuousLinearMap
    (identityVariable μ₀)
  let η := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.snd hsnd).toContinuousLinearMap
    (identityVariable ν₀)
  have h1 : (ξ : E × E → E) =ᵐ[(Q : Measure (E × E))]
      (identityVariable μ₀ : E → E) ∘ Prod.fst :=
    Lp.coeFn_compMeasurePreserving (identityVariable μ₀) hfst
  have h2 : (η : E × E → E) =ᵐ[(Q : Measure (E × E))]
      (identityVariable ν₀ : E → E) ∘ Prod.snd :=
    Lp.coeFn_compMeasurePreserving (identityVariable ν₀) hsnd
  have hcoe : (fun z : E × E ↦ (ξ - η) z) =ᵐ[(Q : Measure (E × E))] fun z : E × E ↦ z.1 - z.2 := by
    filter_upwards [Lp.coeFn_sub ξ η, h1, hfst.quasiMeasurePreserving.ae (identityVariable_ae μ₀),
      h2, hsnd.quasiMeasurePreserving.ae (identityVariable_ae ν₀)] with z w1 w2 w3 w4 w5
    rw [w1, Pi.sub_apply, w2, Function.comp_apply, w3, w4, Function.comp_apply, w5]; rfl
  have hm : MemLp (fun z : E × E ↦ z.1 - z.2) 2 (Q : Measure (E × E)) :=
    (Lp.memLp (ξ - η)).ae_eq hcoe
  have hsq1 : ‖ξ - η‖ ^ 2 = ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(Q : Measure (E × E)) := by
    have he := hm.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at he
    have hnn : 0 ≤ ∫ z : E × E, ‖z.1 - z.2‖ ^ (2 : ℝ) ∂(Q : Measure (E × E)) :=
      integral_nonneg fun _ ↦ by positivity
    have heqLp : ‖ξ - η‖ =
        (eLpNorm (fun z : E × E ↦ z.1 - z.2) 2 (Q : Measure (E × E))).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae hcoe
    rw [heqLp, he, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
      ← Real.rpow_mul hnn]
    norm_num
  have hsq2 : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(Q : Measure (E × E)) = dist μ₀ ν₀ ^ 2 := by
    rw [WassersteinTwoProbability.dist_sq_eq_cost, ← hopt]
    have hl : ∫⁻ z : E × E, edist z.1 z.2 ^ 2 ∂(Q : Measure (E × E)) =
        ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂(Q : Measure (E × E)) := by
      congr 1; funext z
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hl, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (by fun_prop)]
  exact (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).1 (hsq1.trans hsq2)

/-- **Continuous `W₂` dependence on the initial distribution (`20.01`, `20.02`, `[sznitman1991]`).**
Using an optimal `W₂` coupling `(ξ, η)` of `(μ₀, ν₀)` on `E × E`, the McKean–Vlasov measure
evolution satisfies `W₂(mvFlow b μ₀ t, mvFlow b ν₀ t) ≤ exp(2 L |t|) W₂(μ₀, ν₀)` for all `t : ℝ`.
This differs from `[sznitman1991]` by working over arbitrary separable Banach spaces `E` via
constructed optimal quadratic couplings. -/
@[main_result, cite sznitman1991 "Theorem 1.1 (Continuous W₂ dependence on initial law)"
    (relation := adapted)]
theorem mvFlow_dist_le (b : LipschitzDrift E) (μ₀ ν₀ : WassersteinTwoProbability (0 : E))
    (t : ℝ) : dist (mvFlow b μ₀ t) (mvFlow b ν₀ t) ≤ dist μ₀ ν₀ * Real.exp (2 * b.lip * |t|) := by
  obtain ⟨π, hπ, hopt⟩ := exists_optimal_wassersteinTwoCoupling
    (μ₀.toProbabilityMeasure : Measure E) (ν₀.toProbabilityMeasure : Measure E)
  let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let Q : ProbabilityMeasure (E × E) := ⟨π, hπ.isProbabilityMeasure⟩
  have hfst : MeasurePreserving Prod.fst (Q : Measure (E × E))
      (μ₀.toProbabilityMeasure : Measure E) := ⟨measurable_fst, hπ.map_fst⟩
  have hsnd : MeasurePreserving Prod.snd (Q : Measure (E × E))
      (ν₀.toProbabilityMeasure : Measure E) := ⟨measurable_snd, hπ.map_snd⟩
  let ξ := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.fst hfst).toContinuousLinearMap
    (identityVariable μ₀)
  let η := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.snd hsnd).toContinuousLinearMap
    (identityVariable ν₀)
  have hlawξ : law Q ξ = μ₀ := by rw [law_compMeasurePreserving, law_identityVariable]
  have hlawη : law Q η = ν₀ := by rw [law_compMeasurePreserving, law_identityVariable]
  have hnorm : ‖ξ - η‖ = dist μ₀ ν₀ := optimalCoupling_norm_sub Q hopt hfst hsnd
  rw [← hnorm, ← hlawξ, ← hlawη, ← mckeanVlasov_law_eq_mvFlow Q b ξ t,
    ← mckeanVlasov_law_eq_mvFlow Q b η t]
  exact solution_law_dist_le Q b 0 continuous_const ξ η t

/-- **Continuous `W₂` dependence on the initial law for Brownian McKean–Vlasov SDEs (`20.02`,
`[sznitman1991]`).** Coupling two initial laws optimally on `(E × E) × C(ℝ≥0, ℝ)` with a shared
Wiener process yields
`W₂(brownianMvFlow b σ μ₀ t, brownianMvFlow b σ ν₀ t) ≤ exp(2 L |t|) W₂(μ₀, ν₀)`.
This differs from `[sznitman1991]` by using synchronous Wiener coupling on the optimal initial
product space. -/
@[main_result, cite sznitman1991 "Theorem 1.1 (Initial-law W₂ stability for Brownian SDE)"
    (relation := adapted)]
theorem brownianMvFlow_dist_le (b : LipschitzDrift E) (σ : E)
    (μ₀ ν₀ : WassersteinTwoProbability (0 : E)) (t : ℝ) :
    dist (brownianMvFlow b σ μ₀ t) (brownianMvFlow b σ ν₀ t) ≤
      dist μ₀ ν₀ * Real.exp (2 * b.lip * |t|) := by
  obtain ⟨π, hπ, hopt⟩ := exists_optimal_wassersteinTwoCoupling
    (μ₀.toProbabilityMeasure : Measure E) (ν₀.toProbabilityMeasure : Measure E)
  let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let Q : ProbabilityMeasure (E × E) := ⟨π, hπ.isProbabilityMeasure⟩
  let Ω := (E × E) × C(ℝ≥0, ℝ)
  let P := prodWienerProb Q
  have hfst : MeasurePreserving Prod.fst (Q : Measure (E × E))
      (μ₀.toProbabilityMeasure : Measure E) := ⟨measurable_fst, hπ.map_fst⟩
  have hsnd : MeasurePreserving Prod.snd (Q : Measure (E × E))
      (ν₀.toProbabilityMeasure : Measure E) := ⟨measurable_snd, hπ.map_snd⟩
  have hp1 : MeasurePreserving (Prod.map Prod.fst (id : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)))
      (P : Measure Ω) (prodWienerProb μ₀.toProbabilityMeasure : Measure (E × C(ℝ≥0, ℝ))) :=
    hfst.prod (MeasurePreserving.id wienerMeasure)
  have hp2 : MeasurePreserving (Prod.map Prod.snd (id : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)))
      (P : Measure Ω) (prodWienerProb ν₀.toProbabilityMeasure : Measure (E × C(ℝ≥0, ℝ))) :=
    hsnd.prod (MeasurePreserving.id wienerMeasure)
  let T1 := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ _ hp1).toContinuousLinearMap
  let T2 := (Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ _ hp2).toContinuousLinearMap
  let ξ := T1 (prodWienerInit μ₀)
  let η := T2 (prodWienerInit ν₀)
  let N := brownianForcing P (isBrownianReal_prodWiener Q) σ
  have hN := continuous_brownianForcing P (isBrownianReal_prodWiener Q) σ
  have hN1 : (fun s ↦ T1 (brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ s)) = N := by
    funext s; ext1
    have h1 : (T1 (brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
        (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ s) : Ω → E) =ᵐ[(P : Measure Ω)]
        (brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
          (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ s : E × C(ℝ≥0, ℝ) → E) ∘
          Prod.map Prod.fst id :=
      Lp.coeFn_compMeasurePreserving _ hp1
    filter_upwards [h1,
      hp1.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (memLp_smul_const_brownian
        (prodWienerProb μ₀.toProbabilityMeasure)
        (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ s.toNNReal)),
      MemLp.coeFn_toLp (memLp_smul_const_brownian P
        (isBrownianReal_prodWiener Q) σ s.toNNReal)] with ω w1 w2 w3
    dsimp only [T1, N, brownianForcing] at w1 w3 ⊢
    rw [w1, Function.comp_apply, w2, w3]; rfl
  have hN2 : (fun s ↦ T2 (brownianForcing (prodWienerProb ν₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener ν₀.toProbabilityMeasure) σ s)) = N := by
    funext s; ext1
    have h1 : (T2 (brownianForcing (prodWienerProb ν₀.toProbabilityMeasure)
        (isBrownianReal_prodWiener ν₀.toProbabilityMeasure) σ s) : Ω → E) =ᵐ[(P : Measure Ω)]
        (brownianForcing (prodWienerProb ν₀.toProbabilityMeasure)
          (isBrownianReal_prodWiener ν₀.toProbabilityMeasure) σ s : E × C(ℝ≥0, ℝ) → E) ∘
          Prod.map Prod.snd id :=
      Lp.coeFn_compMeasurePreserving _ hp2
    filter_upwards [h1,
      hp2.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (memLp_smul_const_brownian
        (prodWienerProb ν₀.toProbabilityMeasure)
        (isBrownianReal_prodWiener ν₀.toProbabilityMeasure) σ s.toNNReal)),
      MemLp.coeFn_toLp (memLp_smul_const_brownian P
        (isBrownianReal_prodWiener Q) σ s.toNNReal)] with ω w1 w2 w3
    dsimp only [T2, N, brownianForcing] at w1 w3 ⊢
    rw [w1, Function.comp_apply, w2, w3]; rfl
  have hsol1 := compMeasurePreserving_solution P (prodWienerProb μ₀.toProbabilityMeasure) _ hp1
    b _ (continuous_brownianForcing (prodWienerProb μ₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ) (prodWienerInit μ₀)
  have hsol2 := compMeasurePreserving_solution P (prodWienerProb ν₀.toProbabilityMeasure) _ hp2
    b _ (continuous_brownianForcing (prodWienerProb ν₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener ν₀.toProbabilityMeasure) σ) (prodWienerInit ν₀)
  have hlaw1 : law P (solution P b N hN ξ t) = brownianMvFlow b σ μ₀ t := by
    have ht := congrFun hsol1 t
    have hcon := solution_congr P b (T1.continuous.comp (continuous_brownianForcing
      (prodWienerProb μ₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener μ₀.toProbabilityMeasure) σ)) hN hN1 (rfl : ξ = ξ)
    rw [← congrFun hcon t]
    exact (congrArg (law P) ht).trans (law_compMeasurePreserving P _ _ hp1 _)
  have hlaw2 : law P (solution P b N hN η t) = brownianMvFlow b σ ν₀ t := by
    have ht := congrFun hsol2 t
    have hcon := solution_congr P b (T2.continuous.comp (continuous_brownianForcing
      (prodWienerProb ν₀.toProbabilityMeasure)
      (isBrownianReal_prodWiener ν₀.toProbabilityMeasure) σ)) hN hN2 (rfl : η = η)
    rw [← congrFun hcon t]
    exact (congrArg (law P) ht).trans (law_compMeasurePreserving P _ _ hp2 _)
  have hP_fst : MeasurePreserving (Prod.fst : Ω → E × E) (P : Measure Ω) (Q : Measure (E × E)) :=
    ⟨measurable_fst, by
      change (π.prod wienerMeasure).map Prod.fst = π
      rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h1' : (ξ : Ω → E) =ᵐ[(P : Measure Ω)]
      (prodWienerInit μ₀ : E × C(ℝ≥0, ℝ) → E) ∘ Prod.map Prod.fst id :=
    Lp.coeFn_compMeasurePreserving (prodWienerInit μ₀) hp1
  have h2' : (η : Ω → E) =ᵐ[(P : Measure Ω)]
      (prodWienerInit ν₀ : E × C(ℝ≥0, ℝ) → E) ∘ Prod.map Prod.snd id :=
    Lp.coeFn_compMeasurePreserving (prodWienerInit ν₀) hp2
  have hcoe : (fun z : Ω ↦ (ξ - η) z) =ᵐ[(P : Measure Ω)] fun z : Ω ↦ z.1.1 - z.1.2 := by
    filter_upwards [Lp.coeFn_sub ξ η, h1',
      hp1.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (memLp_prodWiener_fst μ₀)),
      h2', hp2.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (memLp_prodWiener_fst ν₀))]
      with z w1 w2 w3 w4 w5
    dsimp only [prodWienerInit] at w2 w4
    rw [w1, Pi.sub_apply, w2, Function.comp_apply, w3, w4, Function.comp_apply, w5]; rfl
  have hm : MemLp (fun z : Ω ↦ z.1.1 - z.1.2) 2 (P : Measure Ω) :=
    (Lp.memLp (ξ - η)).ae_eq hcoe
  have hsq1 : ‖ξ - η‖ ^ 2 = ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π := by
    have he := hm.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at he
    have hnn : 0 ≤ ∫ z : Ω, ‖z.1.1 - z.1.2‖ ^ (2 : ℝ) ∂(P : Measure Ω) :=
      integral_nonneg fun _ ↦ by positivity
    have heqLp : ‖ξ - η‖ =
        (eLpNorm (fun z : Ω ↦ z.1.1 - z.1.2) 2 (P : Measure Ω)).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae hcoe
    have hint_eq : ∫ z : Ω, ‖z.1.1 - z.1.2‖ ^ (2 : ℕ) ∂(P : Measure Ω) =
        ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π := by
      have hi := integral_map (μ := (P : Measure Ω)) (φ := (Prod.fst : Ω → E × E))
        measurable_fst.aemeasurable
        (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ (2 : ℕ)) (by fun_prop)
      rw [hP_fst.map_eq] at hi
      exact hi.symm
    rw [heqLp, he, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
      ← Real.rpow_mul hnn]
    norm_num
    simpa only [← Real.rpow_natCast] using hint_eq
  have hsq2 : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π = dist μ₀ ν₀ ^ 2 := by
    rw [WassersteinTwoProbability.dist_sq_eq_cost, ← hopt]
    have hl : ∫⁻ z : E × E, edist z.1 z.2 ^ 2 ∂π =
        ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π := by
      congr 1; funext z
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hl, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (by fun_prop)]
  have hnorm : ‖ξ - η‖ = dist μ₀ ν₀ :=
    (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).1 (hsq1.trans hsq2)
  rw [← hlaw1, ← hlaw2, ← hnorm]
  exact solution_law_dist_le P b N hN ξ η t

end CanonicalFlow

section HilbertDissipative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [StandardBorelSpace H]

/-- **Dissipative (one-sided Lipschitz) McKean–Vlasov drift** on a separable real Hilbert space
`H`: `⟪x - y, b(t, x, μ) - b(t, y, ν)⟫ ≤ -α ‖x - y‖² + β ‖x - y‖ W₂(μ, ν)` with `0 ≤ β < α`. -/
structure IsDissipativeDrift (b : LipschitzDrift H) (α β : ℝ) : Prop where
  /-- Lower bound `0 ≤ β`. -/
  beta_nonneg : 0 ≤ β
  /-- Strict contraction condition `β < α`. -/
  beta_lt_alpha : β < α
  /-- Joint one-sided dissipativity in state and `W₂` law. -/
  inner_le : ∀ (t : ℝ) (x y : H) (μ ν : WassersteinTwoProbability (0 : H)),
    ⟪x - y, b.toFun t x μ - b.toFun t y ν⟫ ≤ -α * ‖x - y‖ ^ 2 + β * ‖x - y‖ * dist μ ν

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [StandardBorelSpace H] in
/-- Integral `L¹ ≤ L²` inequality on a probability space: `(∫ ω, ‖Z ω‖ ∂P) ≤ ‖Z‖_{L²}`. -/
private theorem integral_norm_le_l2_norm {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (Z : L2Variable Ω P H) : ∫ ω, ‖Z ω‖ ∂(P : Measure Ω) ≤ ‖Z‖ := by
  let f : Lp ℝ 2 (P : Measure Ω) := ((Lp.memLp Z).norm).toLp (fun ω ↦ ‖Z ω‖)
  let one : Lp ℝ 2 (P : Measure Ω) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hf_eq : ‖f‖ = ‖Z‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable Z)]
  have hone_eq : ‖one‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) (by norm_num) (NeZero.ne _), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal (by norm_num)]
    simp
  have hint : ∫ ω, ‖Z ω‖ ∂(P : Measure Ω) = ⟪f, one⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp Z).norm),
      MemLp.coeFn_toLp (memLp_const (1 : ℝ))] with ω w1 w2
    change ‖Z ω‖ = (one ω) * (f ω)
    rw [w1, w2, one_mul]
  rw [hint]
  calc ⟪f, one⟫ ≤ ‖f‖ * ‖one‖ := real_inner_le_norm _ _
    _ ≤ ‖Z‖ * 1 := mul_le_mul (le_of_eq hf_eq) hone_eq (norm_nonneg _) (norm_nonneg _)
    _ = ‖Z‖ := mul_one _

/-- **Exponential `L²` contraction for dissipative McKean–Vlasov equations.** -/
theorem solution_dissipative_norm_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {b : LipschitzDrift H} {α β : ℝ} (hdiss : IsDissipativeDrift b α β)
    (N : ℝ → L2Variable Ω P H) (hN : Continuous N) (ξ η : L2Variable Ω P H) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖solution P b N hN ξ t - solution P b N hN η t‖ ≤
      Real.exp (-(α - β) * t) * ‖ξ - η‖ := by
  let X := solution P b N hN ξ
  let Y := solution P b N hN η
  let D : ℝ → L2Variable Ω P H := fun s ↦ X s - Y s
  let hf := isLocallyCaratheodoryLipschitz_shiftedField P b N hN
  have hXc : Continuous X := continuous_solution P b N hN ξ
  have hYc : Continuous Y := continuous_solution P b N hN η
  have hDc : Continuous D := hXc.sub hYc
  have hD_eq : ∀ s, D s = hf.evolution 0 ξ s - hf.evolution 0 η s := fun s ↦ by
    simp only [D, X, Y, solution]
    abel
  have hD_ac : AbsolutelyContinuousOnInterval D 0 t := by
    have h1 := hf.absolutelyContinuousOnInterval_evolution 0 ξ 0 t
    have h2 := hf.absolutelyContinuousOnInterval_evolution 0 η 0 t
    exact (h1.sub h2).congr fun s _ ↦ (hD_eq s).symm
  have hsq_ac : AbsolutelyContinuousOnInterval (fun s ↦ ‖D s‖ ^ 2) 0 t := by
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc.norm.continuousOn
    have hD_norm : AbsolutelyContinuousOnInterval (fun s ↦ ‖D s‖) 0 t :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        simpa [one_mul, Real.dist_eq, dist_eq_norm] using
          abs_norm_sub_norm_le x y).comp_absolutelyContinuousOnInterval hD_ac
    let K : ℝ≥0 := ⟨2 * max R 0, by positivity⟩
    have hsq_lip : LipschitzOnWith K (fun x : ℝ ↦ x ^ 2) (Metric.closedBall 0 (max R 0)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
      rw [Real.dist_eq, show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le x y).trans (by change _ ≤ 2 * max R 0; linarith))
        dist_nonneg
    refine hsq_lip.comp_absolutelyContinuousOnInterval (fun s hs ↦ ?_) hD_norm
    rw [uIcc_of_le ht] at hs
    simpa [Metric.mem_closedBall, dist_zero_right] using (hR s hs).trans (le_max_left R 0)
  have hD_deriv : ∀ s, HasDerivAt D (b.lift P s (X s) - b.lift P s (Y s)) s := by
    intro s
    have hsc : Continuous fun r ↦ b.lift P r (X r) - b.lift P r (Y r) :=
      (b.continuous_lift_comp P hXc).sub (b.continuous_lift_comp P hYc)
    have hint_eq : ∀ r, D r = D 0 + ∫ τ in (0 : ℝ)..r, (b.lift P τ (X τ) - b.lift P τ (Y τ)) := by
      intro r
      have hX_eq := solution_eq P b N hN ξ r
      have hY_eq := solution_eq P b N hN η r
      have hX0 : X 0 = ξ + N 0 := by
        dsimp only [X]; rw [solution_eq P b N hN ξ 0]; simp
      have hY0 : Y 0 = η + N 0 := by
        dsimp only [Y]; rw [solution_eq P b N hN η 0]; simp
      have hc1 := (b.continuous_lift_comp P hXc).intervalIntegrable (μ := volume) 0 r
      have hc2 := (b.continuous_lift_comp P hYc).intervalIntegrable (μ := volume) 0 r
      dsimp only [D, X, Y] at hX0 hY0 hc1 hc2 ⊢
      rw [hX_eq, hY_eq, hX0, hY0, intervalIntegral.integral_sub hc1 hc2]
      abel
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hsc.intervalIntegrable (μ := volume) 0 s)
      (hsc.stronglyMeasurableAtFilter volume (𝓝 s)) hsc.continuousAt
    have heq' : D = fun r ↦ D 0 + ∫ τ in (0 : ℝ)..r, (b.lift P τ (X τ) - b.lift P τ (Y τ)) :=
      funext hint_eq
    rw [heq']
    simpa using hftc.const_add (D 0)
  have hinner_bound : ∀ s, ⟪D s, b.lift P s (X s) - b.lift P s (Y s)⟫ ≤ -(α - β) * ‖D s‖ ^ 2 := by
    intro s
    have hL : Integrable (fun ω ↦ ⟪(D s) ω, (b.lift P s (X s) - b.lift P s (Y s)) ω⟫)
        (P : Measure Ω) :=
      L2.integrable_inner _ _
    have hR1 : Integrable (fun ω ↦ ‖(D s) ω‖ ^ 2) (P : Measure Ω) :=
      (L2.integrable_inner (D s) (D s)).congr (ae_of_all _ fun ω ↦ by
        simp)
    have hR2 : Integrable (fun ω ↦ ‖(D s) ω‖) (P : Measure Ω) :=
      ((Lp.memLp (D s)).norm).integrable one_le_two
    have hae : ∀ᵐ ω ∂(P : Measure Ω),
        ⟪(D s) ω, (b.lift P s (X s) - b.lift P s (Y s)) ω⟫ ≤
          (-α) * ‖(D s) ω‖ ^ 2 + (β * dist (law P (X s)) (law P (Y s))) * ‖(D s) ω‖ := by
      filter_upwards [Lp.coeFn_sub (X s) (Y s), Lp.coeFn_sub (b.lift P s (X s)) (b.lift P s (Y s)),
        b.lift_ae P s (X s), b.lift_ae P s (Y s)] with ω w1 w2 w3 w4
      dsimp only [D] at *
      rw [w1, Pi.sub_apply, w2, Pi.sub_apply, w3, w4]
      have h1 := hdiss.inner_le s (X s ω) (Y s ω) (law P (X s)) (law P (Y s))
      linarith
    have hint : ⟪D s, b.lift P s (X s) - b.lift P s (Y s)⟫ ≤
        (-α) * ∫ ω, ‖(D s) ω‖ ^ 2 ∂(P : Measure Ω) +
          (β * dist (law P (X s)) (law P (Y s))) * ∫ ω, ‖(D s) ω‖ ∂(P : Measure Ω) := by
      have hrhs : ∫ ω, ((-α) * ‖(D s) ω‖ ^ 2 +
            (β * dist (law P (X s)) (law P (Y s))) * ‖(D s) ω‖) ∂(P : Measure Ω) =
          (-α) * ∫ ω, ‖(D s) ω‖ ^ 2 ∂(P : Measure Ω) +
            (β * dist (law P (X s)) (law P (Y s))) * ∫ ω, ‖(D s) ω‖ ∂(P : Measure Ω) := by
        rw [integral_add (hR1.const_mul (-α))
            (hR2.const_mul (β * dist (law P (X s)) (law P (Y s)))),
          integral_const_mul, integral_const_mul]
      rw [L2.inner_def, ← hrhs]
      exact integral_mono_ae hL ((hR1.const_mul (-α)).add
        (hR2.const_mul (β * dist (law P (X s)) (law P (Y s))))) hae
    have hsq_eq : ∫ ω, ‖(D s) ω‖ ^ 2 ∂(P : Measure Ω) = ‖D s‖ ^ 2 := by
      have hi : ∫ ω, ⟪(D s) ω, (D s) ω⟫ ∂(P : Measure Ω) = ‖D s‖ ^ 2 := by
        rw [← L2.inner_def, real_inner_self_eq_norm_sq]
      simpa only [real_inner_self_eq_norm_sq] using hi
    have hdist_le : dist (law P (X s)) (law P (Y s)) ≤ ‖D s‖ := by
      simpa [D, dist_eq_norm] using (lipschitz_law P (H := H)).dist_le_mul (X s) (Y s)
    have hl1 := integral_norm_le_l2_norm P (D s)
    have hnn1 : 0 ≤ ∫ ω, ‖(D s) ω‖ ∂(P : Measure Ω) := integral_nonneg fun _ ↦ norm_nonneg _
    have hcross : (β * dist (law P (X s)) (law P (Y s))) * ∫ ω, ‖(D s) ω‖ ∂(P : Measure Ω) ≤
        β * ‖D s‖ ^ 2 := by
      calc (β * dist (law P (X s)) (law P (Y s))) * ∫ ω, ‖(D s) ω‖ ∂(P : Measure Ω)
          ≤ (β * ‖D s‖) * ‖D s‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdist_le hdiss.beta_nonneg) hl1 hnn1
              (mul_nonneg hdiss.beta_nonneg (norm_nonneg _))
        _ = β * ‖D s‖ ^ 2 := by ring
    rw [hsq_eq] at hint
    linarith
  have hdiff_le : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      deriv (fun r ↦ ‖D r‖ ^ 2) s ≤ -(2 * (α - β)) * ‖D s‖ ^ 2 + 0 := by
    refine ae_of_all _ fun s ↦ ?_
    have hnsq := (hD_deriv s).norm_sq
    rw [hnsq.deriv, add_zero]
    have hb := hinner_bound s
    linarith
  have hpos : 0 < 2 * (α - β) := by linarith [hdiss.beta_lt_alpha]
  have hgr := ODE.le_affine_exp_of_absolutelyContinuousOnInterval_ae_deriv_le hpos hsq_ac hdiff_le t
    (right_mem_Icc.mpr ht)
  simp only [zero_div, zero_mul, add_zero] at hgr
  have hD0 : D 0 = ξ - η := by
    dsimp only [D, X, Y]
    rw [solution_eq P b N hN ξ 0, solution_eq P b N hN η 0]
    simp
  rw [hD0, show -(2 * (α - β)) * (t - 0) = (-(α - β) * t) * 2 by ring, Real.exp_mul,
    Real.rpow_two, mul_comm (‖ξ - η‖ ^ 2), ← mul_pow] at hgr
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).1 hgr

/-- **Exponential `W₂` contraction for dissipative deterministic McKean–Vlasov flows (`20.02`,
`[carmona2018]`).** Under joint dissipativity `0 ≤ β < α`,
`W₂(mvFlow b μ₀ t, mvFlow b ν₀ t) ≤ exp(-(α - β) t) W₂(μ₀, ν₀)` for all `t ≥ 0`.
This differs from `[carmona2018]` by proving the contraction on arbitrary separable real Hilbert
spaces via optimal `W₂` initial couplings and `L²` inner-product dissipation. -/
@[main_result, cite carmona2018 "Section 4.3 (Contraction of dissipative McKean–Vlasov flows)"
    (relation := adapted)]
theorem mvFlow_dissipative_dist_le {b : LipschitzDrift H} {α β : ℝ}
    (hdiss : IsDissipativeDrift b α β) (μ₀ ν₀ : WassersteinTwoProbability (0 : H)) {t : ℝ}
    (ht : 0 ≤ t) :
    dist (mvFlow b μ₀ t) (mvFlow b ν₀ t) ≤ Real.exp (-(α - β) * t) * dist μ₀ ν₀ := by
  obtain ⟨π, hπ, hopt⟩ := exists_optimal_wassersteinTwoCoupling
    (μ₀.toProbabilityMeasure : Measure H) (ν₀.toProbabilityMeasure : Measure H)
  let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let Q : ProbabilityMeasure (H × H) := ⟨π, hπ.isProbabilityMeasure⟩
  have hfst : MeasurePreserving Prod.fst (Q : Measure (H × H))
      (μ₀.toProbabilityMeasure : Measure H) := ⟨measurable_fst, hπ.map_fst⟩
  have hsnd : MeasurePreserving Prod.snd (Q : Measure (H × H))
      (ν₀.toProbabilityMeasure : Measure H) := ⟨measurable_snd, hπ.map_snd⟩
  let ξ := (Lp.compMeasurePreservingₗᵢ (E := H) (p := 2) ℝ Prod.fst hfst).toContinuousLinearMap
    (identityVariable μ₀)
  let η := (Lp.compMeasurePreservingₗᵢ (E := H) (p := 2) ℝ Prod.snd hsnd).toContinuousLinearMap
    (identityVariable ν₀)
  have hlawξ : law Q ξ = μ₀ := by rw [law_compMeasurePreserving, law_identityVariable]
  have hlawη : law Q η = ν₀ := by rw [law_compMeasurePreserving, law_identityVariable]
  have hnorm : ‖ξ - η‖ = dist μ₀ ν₀ := optimalCoupling_norm_sub Q hopt hfst hsnd
  rw [← hnorm, ← hlawξ, ← hlawη, ← mckeanVlasov_law_eq_mvFlow Q b ξ t,
    ← mckeanVlasov_law_eq_mvFlow Q b η t]
  exact ((lipschitz_law Q (H := H)).dist_le_mul _ _).trans (by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      solution_dissipative_norm_sub_le Q hdiss 0 continuous_const ξ η ht)

/-- **Autonomous cocycle (semigroup) property for deterministic McKean–Vlasov flows (`20.01`,
`20.02`).** If the drift is time-homogeneous (`b(t, x, μ) = b(s, x, μ)`), then
`mvFlow b μ₀ (s + t) = mvFlow b (mvFlow b μ₀ s) t` for all `s, t : ℝ`. -/
theorem mvFlow_autonomous_cocycle (b : LipschitzDrift H)
    (haut : ∀ t r x μ, b.toFun t x μ = b.toFun r x μ)
    (μ₀ : WassersteinTwoProbability (0 : H)) (s t : ℝ) :
    mvFlow b μ₀ (s + t) = mvFlow b (mvFlow b μ₀ s) t := by
  let P := μ₀.toProbabilityMeasure
  let X := solution P b 0 continuous_const (identityVariable μ₀)
  let Y : ℝ → L2Variable H P H := fun r ↦ X (s + r)
  have hYc : Continuous Y := (continuous_solution P b 0 continuous_const (identityVariable μ₀)).comp
    (continuous_const.add continuous_id)
  have hlift_eq : ∀ u Z, b.lift P (s + u) Z = b.lift P u Z := by
    intro u Z; ext1
    filter_upwards [b.lift_ae P (s + u) Z, b.lift_ae P u Z] with ω w1 w2
    rw [w1, w2, haut (s + u) u]
  have hY_eq : ∀ r, Y r = X s + (∫ u in (0 : ℝ)..r, b.lift P u (Y u)) + 0 := by
    intro r
    dsimp only [Y]
    have hXs := solution_eq P b 0 continuous_const (identityVariable μ₀) s
    have hXsr := solution_eq P b 0 continuous_const (identityVariable μ₀) (s + r)
    have hc := b.continuous_lift_comp P (continuous_solution P b 0 continuous_const
      (identityVariable μ₀))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 s)
      (hc.intervalIntegrable (μ := volume) s (s + r))
    have hshift : ∫ u in s..(s + r), b.lift P u (X u) =
        ∫ u in (0 : ℝ)..r, b.lift P (s + u) (X (s + u)) := by
      simpa using (intervalIntegral.integral_comp_add_left (fun u ↦ b.lift P u (X u)) s (a := 0)
        (b := r)).symm
    simp_rw [hlift_eq] at hshift
    dsimp only [X] at hXs hXsr ⊢
    dsimp only [X] at hshift
    rw [hXsr, hXs, ← hadj, hshift]
    simp [add_assoc]
  have hY_sol : Y = solution P b 0 continuous_const (X s) :=
    ((mckeanVlasov_existsUnique P b 0 continuous_const (X s)).unique
      ⟨hYc, hY_eq⟩ ⟨continuous_solution P b 0 continuous_const (X s),
        solution_eq P b 0 continuous_const (X s)⟩)
  change law P (Y t) = mvFlow b (law P (X s)) t
  rw [hY_sol]
  exact mckeanVlasov_law_eq_mvFlow P b (X s) t

/-- **Existence, uniqueness and global exponential attraction of stationary `P₂(H)` distributions
(`20.01`, `20.02`, `[carmona2018]`).** For an autonomous dissipative Lipschitz drift (`0 ≤ β < α`)
on an arbitrary separable real Hilbert space `H`, `mvFlow b` admits a unique invariant distribution
`μ* ∈ P₂(H)` (`∀ t ≥ 0, mvFlow b μ* t = μ*`), and every trajectory converges exponentially to `μ*`:
`W₂(mvFlow b μ₀ t, μ*) ≤ exp(-(α - β) t) W₂(μ₀, μ*)` for all `t ≥ 0`.
This differs from `[carmona2018]` by constructing `μ*` via Banach's fixed-point theorem on the
complete `W₂` space `P₂(H)` over arbitrary separable Hilbert spaces `H`. -/
@[main_result, cite carmona2018 "Section 4.3 (Stationary McKean–Vlasov measure)"
    (relation := adapted)]
theorem mvFlow_existsUnique_stationary {b : LipschitzDrift H} {α β : ℝ}
    (hdiss : IsDissipativeDrift b α β) (haut : ∀ t r x μ, b.toFun t x μ = b.toFun r x μ) :
    ∃! μstar : WassersteinTwoProbability (0 : H),
      (∀ t : ℝ, 0 ≤ t → mvFlow b μstar t = μstar) ∧
        ∀ (μ₀ : WassersteinTwoProbability (0 : H)) {t : ℝ}, 0 ≤ t →
          dist (mvFlow b μ₀ t) μstar ≤ Real.exp (-(α - β) * t) * dist μ₀ μstar := by
  let : Nonempty (WassersteinTwoProbability (0 : H)) := ⟨WassersteinTwoProbability.dirac 0 0⟩
  have hpos : 0 < α - β := sub_pos.2 hdiss.beta_lt_alpha
  let K : ℝ≥0 := ⟨Real.exp (-(α - β)), (Real.exp_pos _).le⟩
  have hK : K < 1 := by
    change Real.exp (-(α - β)) < 1
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hpos)
  have hcon : ContractingWith K (fun μ ↦ mvFlow b μ 1) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_⟩
    have h := mvFlow_dissipative_dist_le hdiss μ ν (by norm_num : (0 : ℝ) ≤ 1)
    rw [mul_one] at h
    exact h
  let μstar := hcon.fixedPoint (fun μ ↦ mvFlow b μ 1)
  have hfix1 : mvFlow b μstar 1 = μstar := hcon.fixedPoint_isFixedPt
  have hfix_all : ∀ t : ℝ, 0 ≤ t → mvFlow b μstar t = μstar := by
    intro t ht
    have hcomm : mvFlow b (mvFlow b μstar t) 1 = mvFlow b μstar t := by
      rw [← mvFlow_autonomous_cocycle b haut μstar t 1, add_comm t 1,
        mvFlow_autonomous_cocycle b haut μstar 1 t, hfix1]
    exact hcon.fixedPoint_unique hcomm
  refine ⟨μstar, ⟨hfix_all, fun μ₀ t ht ↦ ?_⟩, fun ν ⟨hν, _⟩ ↦ ?_⟩
  · have := mvFlow_dissipative_dist_le hdiss μ₀ μstar ht
    rwa [hfix_all t ht] at this
  · exact hcon.fixedPoint_unique (hν 1 zero_le_one)

end HilbertDissipative

section PolishMarkovSemigroup

/-- **Continuous-time `P(X)`-valued Feller Markov semigroup (`20.01`, `[kallenberg2021]`).**
On an arbitrary metrizable Borel space `X` (noncompact allowed), a transition kernel family
`κ : ℝ≥0 → X → ProbabilityMeasure X` satisfying identity at `0`, Chapman–Kolmogorov, and joint
weak continuity `(t, x) ↦ κ t x`. -/
structure MarkovSemigroup (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] where
  /-- The transition probability kernel `κ(t, x) ∈ P(X)`. -/
  kernel : ℝ≥0 → X → ProbabilityMeasure X
  /-- Initial Dirac law at time `0`. -/
  kernel_zero : ∀ x : X, (kernel 0 x : Measure X) = Measure.dirac x
  /-- Chapman–Kolmogorov semigroup identity. -/
  chapman_kolmogorov : ∀ (s t : ℝ≥0) (x : X),
    ((kernel s x : Measure X).bind fun y ↦ (kernel t y : Measure X)) =
      (kernel (s + t) x : Measure X)
  /-- Joint weak continuity in time and state (Feller + stochastic continuity). -/
  continuous_kernel : Continuous (Function.uncurry kernel)

namespace MarkovSemigroup

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] (S : MarkovSemigroup X)

omit [TopologicalSpace.PseudoMetrizableSpace X] in
private theorem abs_integral_bcf_le (m : ProbabilityMeasure X)
    (f : BoundedContinuousFunction X ℝ) : |∫ y, f y ∂(m : Measure X)| ≤ ‖f‖ :=
  (norm_integral_le_integral_norm _).trans
    ((integral_mono (f.integrable (m : Measure X)).norm
      (integrable_const (μ := (m : Measure X)) ‖f‖) fun y ↦ f.norm_coe_le_norm y).trans
      (by simp))

/-- Measure-valued state evolution `μ ↦ μ · κ_t` on `ProbabilityMeasure X`. -/
def evolve (μ : ProbabilityMeasure X) (t : ℝ≥0) : ProbabilityMeasure X :=
  ⟨(μ : Measure X).bind fun x ↦ (S.kernel t x : Measure X),
    ContinuousMFG.isProbabilityMeasure_bind (μ : Measure X)
      (fun x ↦ (S.kernel t x : Measure X))
      (ContinuousMFG.measurable_toMeasure_of_continuous
        (S.continuous_kernel.comp (continuous_const.prodMk continuous_id)))
      fun _ ↦ inferInstance⟩

@[simp]
theorem evolve_zero (μ : ProbabilityMeasure X) : S.evolve μ 0 = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure X).bind (fun x ↦ (S.kernel 0 x : Measure X)) = (μ : Measure X)
  simp_rw [S.kernel_zero]
  exact Measure.bind_dirac

/-- **Chapman–Kolmogorov semigroup law on `ProbabilityMeasure X` (`20.01`).** -/
theorem evolve_add (μ : ProbabilityMeasure X) (s t : ℝ≥0) :
    S.evolve (S.evolve μ s) t = S.evolve μ (s + t) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure X).bind fun x ↦ (S.kernel s x : Measure X)).bind
      (fun y ↦ (S.kernel t y : Measure X)) =
      (μ : Measure X).bind fun x ↦ (S.kernel (s + t) x : Measure X)
  have hms : Measurable fun x : X ↦ (S.kernel s x : Measure X) :=
    ContinuousMFG.measurable_toMeasure_of_continuous
      (S.continuous_kernel.comp (continuous_const.prodMk continuous_id))
  have hmt : Measurable fun y : X ↦ (S.kernel t y : Measure X) :=
    ContinuousMFG.measurable_toMeasure_of_continuous
      (S.continuous_kernel.comp (continuous_const.prodMk continuous_id))
  rw [Measure.bind_bind hms.aemeasurable hmt.aemeasurable]
  congr 1
  funext x
  exact S.chapman_kolmogorov s t x

/-- Continuity in time `t ↦ S.evolve μ t` in `ProbabilityMeasure X` (without compactness of `X`). -/
theorem continuous_evolve_time (μ : ProbabilityMeasure X) : Continuous fun t ↦ S.evolve μ t := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hrew : (fun t : ℝ≥0 ↦ ∫ y, f y ∂(S.evolve μ t : Measure X)) =
      fun t : ℝ≥0 ↦ ∫ x, (∫ y, f y ∂(S.kernel t x : Measure X)) ∂(μ : Measure X) := by
    funext t
    have hm : Measurable fun x : X ↦ (S.kernel t x : Measure X) :=
      ContinuousMFG.measurable_toMeasure_of_continuous
        (S.continuous_kernel.comp (continuous_const.prodMk continuous_id))
    exact ContinuousMFG.integral_bind_of_bounded (μ : Measure X)
      (fun x ↦ (S.kernel t x : Measure X)) hm (fun _ ↦ inferInstance)
      f.continuous.measurable (C := ‖f‖) fun y ↦ by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
  rw [hrew]
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t x ↦ ∫ y, f y ∂(S.kernel t x : Measure X))
    (fun _ ↦ ‖f‖) ?_ ?_ (integrable_const (μ := (μ : Measure X)) _) ?_
  · exact Eventually.of_forall fun t ↦
      ((ProbabilityMeasure.continuous_iff_forall_continuous_integral.1
      (S.continuous_kernel.comp (continuous_const.prodMk continuous_id)) f).aestronglyMeasurable)
  · exact Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_bcf_le (S.kernel t x) f
  · refine ae_of_all _ fun x ↦ ?_
    have hc := ProbabilityMeasure.continuous_iff_forall_continuous_integral.1
      (S.continuous_kernel.comp (continuous_id.prodMk continuous_const :
        Continuous fun t : ℝ≥0 ↦ (t, x))) f
    exact hc.tendsto t₀

/-- Feller weak continuity `μ ↦ S.evolve μ t` in `ProbabilityMeasure X` (without compactness). -/
theorem continuous_evolve_measure (t : ℝ≥0) : Continuous fun μ ↦ S.evolve μ t := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  let g : BoundedContinuousFunction X ℝ :=
    { toFun := fun x ↦ ∫ y, f y ∂(S.kernel t x : Measure X)
      continuous_toFun := ProbabilityMeasure.continuous_iff_forall_continuous_integral.1
        (S.continuous_kernel.comp (continuous_const.prodMk continuous_id)) f
      map_bounded' := ⟨2 * ‖f‖, fun x x' ↦ by
        have hb : ∀ z, |∫ y, f y ∂(S.kernel t z : Measure X)| ≤ ‖f‖ := fun z ↦
          abs_integral_bcf_le (S.kernel t z) f
        calc dist (∫ y, f y ∂(S.kernel t x : Measure X))
              (∫ y, f y ∂(S.kernel t x' : Measure X))
            ≤ |∫ y, f y ∂(S.kernel t x : Measure X)| +
                |∫ y, f y ∂(S.kernel t x' : Measure X)| := by
              rw [Real.dist_eq]; exact abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (hb x) (hb x')
          _ = 2 * ‖f‖ := by ring⟩ }
  have hrew : (fun μ : ProbabilityMeasure X ↦ ∫ y, f y ∂(S.evolve μ t : Measure X)) =
      fun μ : ProbabilityMeasure X ↦ ∫ x, g x ∂(μ : Measure X) := by
    funext μ
    have hm : Measurable fun x : X ↦ (S.kernel t x : Measure X) :=
      ContinuousMFG.measurable_toMeasure_of_continuous
        (S.continuous_kernel.comp (continuous_const.prodMk continuous_id))
    exact ContinuousMFG.integral_bind_of_bounded (μ : Measure X)
      (fun x ↦ (S.kernel t x : Measure X)) hm (fun _ ↦ inferInstance)
      f.continuous.measurable (C := ‖f‖) fun y ↦ by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
  rw [hrew]
  exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 continuous_id g

/-- **Weak ergodic convergence and invariance on arbitrary metrizable Borel spaces (`20.01`,
`[kallenberg2021]`).** If `S.kernel t x → μ_stat` weakly as `t → ∞` for every starting point
`x : X`, then `S.evolve μ t → μ_stat` weakly for every initial law `μ ∈ P(X)` and `μ_stat` is
invariant (`S.evolve μ_stat s = μ_stat` for all `s`).
This differs from `[kallenberg2021]` by formulating weak convergence on `ProbabilityMeasure X`
via `BoundedContinuousFunction` dominated convergence without locally compact assumptions. -/
@[main_result, cite kallenberg2021 "Chapter 19 (Feller semigroups and ergodic convergence)"
    (relation := adapted)]
theorem markovSemigroup_ergodic_weak (μ_stat : ProbabilityMeasure X)
    (hlim : ∀ x : X, Tendsto (fun t ↦ S.kernel t x) atTop (𝓝 μ_stat)) :
    (∀ μ : ProbabilityMeasure X, Tendsto (fun t ↦ S.evolve μ t) atTop (𝓝 μ_stat)) ∧
      ∀ s : ℝ≥0, S.evolve μ_stat s = μ_stat := by
  have hconv : ∀ μ : ProbabilityMeasure X, Tendsto (fun t ↦ S.evolve μ t) atTop (𝓝 μ_stat) := by
    intro μ
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hrew : (fun t : ℝ≥0 ↦ ∫ y, f y ∂(S.evolve μ t : Measure X)) =
        fun t : ℝ≥0 ↦ ∫ x, (∫ y, f y ∂(S.kernel t x : Measure X)) ∂(μ : Measure X) := by
      funext t
      have hm : Measurable fun x : X ↦ (S.kernel t x : Measure X) :=
        ContinuousMFG.measurable_toMeasure_of_continuous
          (S.continuous_kernel.comp (continuous_const.prodMk continuous_id))
      exact ContinuousMFG.integral_bind_of_bounded (μ : Measure X)
        (fun x ↦ (S.kernel t x : Measure X)) hm (fun _ ↦ inferInstance)
        f.continuous.measurable (C := ‖f‖) fun y ↦ by
          simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
    rw [hrew]
    have hconst : ∫ x, (∫ y, f y ∂(μ_stat : Measure X)) ∂(μ : Measure X) =
        ∫ y, f y ∂(μ_stat : Measure X) := by simp
    rw [← hconst]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun t x ↦ ∫ y, f y ∂(S.kernel t x : Measure X))
      (fun _ ↦ ‖f‖) ?_ ?_ (integrable_const (μ := (μ : Measure X)) _) ?_
    · exact Eventually.of_forall fun t ↦
        ((ProbabilityMeasure.continuous_iff_forall_continuous_integral.1
        (S.continuous_kernel.comp (continuous_const.prodMk continuous_id)) f).aestronglyMeasurable)
    · exact Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_integral_bcf_le (S.kernel t x) f
    · refine ae_of_all _ fun x ↦ ?_
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hlim x) f)
  refine ⟨hconv, fun s ↦ ?_⟩
  have h1 : Tendsto (fun t ↦ S.evolve (S.evolve μ_stat t) s) atTop (𝓝 (S.evolve μ_stat s)) :=
    (S.continuous_evolve_measure s).continuousAt.tendsto.comp (hconv μ_stat)
  have h2 : Tendsto (fun t ↦ S.evolve μ_stat (t + s)) atTop (𝓝 μ_stat) :=
    (hconv μ_stat).comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ le_trans ha le_self_add⟩)
  have heq : (fun t ↦ S.evolve (S.evolve μ_stat t) s) = fun t ↦ S.evolve μ_stat (t + s) :=
    funext fun t ↦ S.evolve_add μ_stat t s
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end MarkovSemigroup

end PolishMarkovSemigroup


end OptimizationDynamics.McKeanVlasovFlow
