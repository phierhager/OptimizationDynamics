/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ControlledSDE
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.ItoIntegral
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Multidimensional strong and weak stochastic control formulations (`16.05`, `Partial`)

This module extends the scalar `16.05` strong/weak control interface to arbitrary dimensions
`(d, m)` and arbitrary normed control spaces `U`:

* `MultiStochasticControlProblem T d m U U_set`: finite-horizon multidimensional stochastic optimal
  control problem with controlled drift `b : ℝ≥0 → MultiState d → U → MultiState d`, diffusion
  columns `σ : ℝ≥0 → MultiState d → U → Fin m → MultiState d`, running cost `L`, terminal cost
  `g`, and deterministic initial state `x₀`.
* `MultiStrongControlledSystem` & `MultiWeakControlledSystem`: fixed filtered Brownian space
  versus arbitrary filtered probability space `(Ω, mΩ, ℱ, μ, W, u, X)`.
* `multi_weak_value_le_strong_value`: canonical embedding preserving trajectories, controls, and
  costs, yielding `V_weak ≤ V_strong`.
* `isMinOn_continuous_probabilityMeasure_compact` and
  `isMinOn_integral_bcf_probabilityMeasure_compact`: auxiliary weak-* attainment lemmas on
  compact Young probability-measure spaces `ProbabilityMeasure U`.

Path-space Prokhorov tightness for controlled SDE trajectories and Yamada–Watanabe weak = strong
value equality remain open, so roadmap entry `16.05` stays `Partial`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2 (timeMeasure)
open OptimizationDynamics.Probability.Multidim
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace OptimizationDynamics.OptimalControl.Stochastic

section MultiStrongWeak

/-- **16.05 Multidimensional finite-horizon stochastic optimal control problem.** -/
structure MultiStochasticControlProblem (T : ℝ≥0) (d m : ℕ) (U : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U] (U_set : Set U) where
  /-- Controlled drift `b(t, x, u)`. -/
  drift : ℝ≥0 → MultiState d → U → MultiState d
  /-- Controlled diffusion columns `σ_j(t, x, u)`. -/
  diff : ℝ≥0 → MultiState d → U → Fin m → MultiState d
  /-- Running cost `ℓ(t, x, u)`. -/
  runningCost : ℝ≥0 → MultiState d → U → ℝ
  /-- Terminal cost `g(x)`. -/
  terminalCost : MultiState d → ℝ
  /-- Deterministic initial state `x₀ ∈ ℝ^d`. -/
  x₀ : MultiState d

/-- Expected finite-horizon multidimensional objective
`E[ ∫₀ᵀ ℓ(t, X_t, u_t) dt + g(X_T) ]`. -/
noncomputable def multiExpectedHorizonCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℝ≥0) {d : ℕ} {U : Type*}
    (ℓ : ℝ≥0 → MultiState d → U → ℝ) (g : MultiState d → ℝ)
    (X : ℝ≥0 → Ω → MultiState d) (u : ℝ≥0 → Ω → U) : ℝ :=
  (∫ ω, (∫ t in Set.Ioc 0 T, ℓ t (X t ω) (u t ω) ∂timeMeasure) ∂μ) + ∫ ω, g (X T ω) ∂μ

/-- **16.05 Multidimensional strong admissible control system.**
Defined on a fixed filtered probability space `(Ω₀, mΩ₀, ℱ₀, μ₀)` with fixed `m`-dimensional
orthogonal Brownian motion `W₀`. -/
structure MultiStrongControlledSystem
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {W₀ : Fin m → ℝ≥0 → Ω₀ → ℝ} (hW₀ : IsOrthogonalFilteredBrownian W₀ ℱ₀ μ₀)
    (P : MultiStochasticControlProblem T d m U U_set) where
  /-- Controlled Lipschitz SDE data matching `P.drift`, `P.diff` on `(Ω₀, ℱ₀, μ₀)`. -/
  sdeData : ControlledMultiSDEData ℱ₀ μ₀ d m U
  drift_eq : ∀ t ω x u, sdeData.drift t ω x u = P.drift t x u
  diff_eq : ∀ t ω x u j, sdeData.diff t ω x u j = P.diff t x u j
  /-- Strongly predictable `U_set`-valued control. -/
  control : Probability.Multidim.AdmissibleControl ℱ₀ U (fun _ _ ↦ U_set)
  /-- State trajectory solving the controlled SDE. -/
  state : ℝ≥0 → Ω₀ → MultiState d
  /-- Drift integrand in `PredictableL2`. -/
  driftIntegrand : Fin d → PredictableL2 μ₀ ℱ₀ T
  /-- Diffusion integrand in `PredictableL2`. -/
  diffIntegrand : Fin d → Fin m → PredictableL2 μ₀ ℱ₀ T
  /-- Strong solution certificate. -/
  isSolution : IsMultiSDESolution hW₀ T (sdeData.toNonautonomousData control.predictable)
    (fun _ ↦ P.x₀) state driftIntegrand diffIntegrand

/-- **16.05 Multidimensional weak admissible control system.**
A tuple `(Ω, mΩ, μ, ℱ, W, u, X)` over an arbitrary filtered probability space carrying an
`m`-dimensional orthogonal Brownian motion `W`, a predictable `U_set`-valued control `u`, and a
solution `X` of the controlled SDE. -/
structure MultiWeakControlledSystem
    {T : ℝ≥0} {d m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    (P : MultiStochasticControlProblem T d m U U_set) where
  /-- Underlying sample space. -/
  Ω : Type
  /-- Measurable space structure. -/
  mΩ : MeasurableSpace Ω
  /-- Probability measure. -/
  μ : Measure Ω
  /-- Probability measure instance. -/
  isProbability : IsProbabilityMeasure μ
  /-- Reference filtration. -/
  ℱ : Filtration ℝ≥0 mΩ
  /-- Driving `m`-dimensional Brownian motion. -/
  W : Fin m → ℝ≥0 → Ω → ℝ
  /-- Orthogonal filtered Brownian motion certificate. -/
  hW : IsOrthogonalFilteredBrownian W ℱ μ
  /-- Controlled Lipschitz SDE data matching `P.drift`, `P.diff` on `(Ω, ℱ, μ)`. -/
  sdeData : ControlledMultiSDEData ℱ μ d m U
  drift_eq : ∀ t ω x u, sdeData.drift t ω x u = P.drift t x u
  diff_eq : ∀ t ω x u j, sdeData.diff t ω x u j = P.diff t x u j
  /-- Predictable `U_set`-valued control. -/
  control : Probability.Multidim.AdmissibleControl ℱ U (fun _ _ ↦ U_set)
  /-- Controlled state trajectory. -/
  state : ℝ≥0 → Ω → MultiState d
  /-- Drift integrand in `PredictableL2`. -/
  driftIntegrand : Fin d → PredictableL2 μ ℱ T
  /-- Diffusion integrand in `PredictableL2`. -/
  diffIntegrand : Fin d → Fin m → PredictableL2 μ ℱ T
  /-- Solution certificate. -/
  isSolution : IsMultiSDESolution hW T (sdeData.toNonautonomousData control.predictable)
    (fun _ ↦ P.x₀) state driftIntegrand diffIntegrand

/-- Objective cost of a multidimensional strong controlled system. -/
noncomputable def MultiStrongControlledSystem.cost
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {ℱ₀ : Filtration ℝ≥0 ‹MeasurableSpace Ω₀›} {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {W₀ : Fin m → ℝ≥0 → Ω₀ → ℝ} {hW₀ : IsOrthogonalFilteredBrownian W₀ ℱ₀ μ₀}
    {P : MultiStochasticControlProblem T d m U U_set}
    (S : MultiStrongControlledSystem hW₀ P) : ℝ :=
  multiExpectedHorizonCost μ₀ T P.runningCost P.terminalCost S.state S.control.control

/-- Objective cost of a multidimensional weak controlled system. -/
noncomputable def MultiWeakControlledSystem.cost
    {T : ℝ≥0} {d m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {P : MultiStochasticControlProblem T d m U U_set}
    (S : MultiWeakControlledSystem P) : ℝ :=
  @multiExpectedHorizonCost S.Ω S.mΩ S.μ T d U P.runningCost P.terminalCost
    S.state S.control.control

/-- Canonical embedding of a multidimensional strong system into the weak formulation. -/
def MultiStrongControlledSystem.toWeak
    {Ω₀ : Type} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {W₀ : Fin m → ℝ≥0 → Ω₀ → ℝ} {hW₀ : IsOrthogonalFilteredBrownian W₀ ℱ₀ μ₀}
    {P : MultiStochasticControlProblem T d m U U_set}
    (S : MultiStrongControlledSystem hW₀ P) : MultiWeakControlledSystem P where
  Ω := Ω₀
  mΩ := mΩ₀
  μ := μ₀
  isProbability := inferInstance
  ℱ := ℱ₀
  W := W₀
  hW := hW₀
  sdeData := S.sdeData
  drift_eq := S.drift_eq
  diff_eq := S.diff_eq
  control := S.control
  state := S.state
  driftIntegrand := S.driftIntegrand
  diffIntegrand := S.diffIntegrand
  isSolution := S.isSolution

theorem MultiStrongControlledSystem.toWeak_cost
    {Ω₀ : Type} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {W₀ : Fin m → ℝ≥0 → Ω₀ → ℝ} {hW₀ : IsOrthogonalFilteredBrownian W₀ ℱ₀ μ₀}
    {P : MultiStochasticControlProblem T d m U U_set}
    (S : MultiStrongControlledSystem hW₀ P) :
    S.toWeak.cost = S.cost :=
  rfl

/-- **Multidimensional weak value is bounded above by strong value (`V_weak ≤ V_strong`).**
This differs from Chapter 2, Section 4 of [yongzhou1999] by lifting the canonical embedding to
arbitrary finite dimensions `(d, m)` and arbitrary normed control spaces `U`. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 4, Strong vs. weak formulations"
  (relation := adapted)]
theorem multi_weak_value_le_strong_value
    {Ω₀ : Type} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    (W₀ : Fin m → ℝ≥0 → Ω₀ → ℝ) (hW₀ : IsOrthogonalFilteredBrownian W₀ ℱ₀ μ₀)
    (P : MultiStochasticControlProblem T d m U U_set)
    (hstrong_ne : Nonempty (MultiStrongControlledSystem hW₀ P))
    (hweak_bdd : BddBelow (Set.range (MultiWeakControlledSystem.cost (P := P)))) :
    ⨅ W : MultiWeakControlledSystem P, W.cost ≤
      ⨅ S : MultiStrongControlledSystem hW₀ P, S.cost := by
  have := hstrong_ne
  refine le_ciInf fun S ↦ ?_
  calc ⨅ W : MultiWeakControlledSystem P, W.cost
      ≤ S.toWeak.cost := ciInf_le hweak_bdd S.toWeak
    _ = S.cost := S.toWeak_cost

end MultiStrongWeak

section CompactRelaxedWeakControls

/-- Helper lemma: on any compact Hausdorff Borel control space `U`, `ProbabilityMeasure U` is
compact, so any continuous functional `J : ProbabilityMeasure U → ℝ` attains its minimum. (This is
an auxiliary weak-* compactness step on the control space alone, not yet lifted to controlled SDE
path spaces.) -/
theorem isMinOn_continuous_probabilityMeasure_compact {U : Type*}
    [TopologicalSpace U] [T2Space U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U]
    {J : ProbabilityMeasure U → ℝ} (hJ : Continuous J) :
    ∃ νStar : ProbabilityMeasure U, ∀ ν : ProbabilityMeasure U, J νStar ≤ J ν := by
  have hne : (Set.univ : Set (ProbabilityMeasure U)).Nonempty :=
    ⟨⟨Measure.dirac (Classical.arbitrary U), inferInstance⟩, Set.mem_univ _⟩
  obtain ⟨νStar, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hJ.continuousOn
  exact ⟨νStar, fun ν ↦ hmin (Set.mem_univ ν)⟩

/-- Helper lemma: for any bounded continuous integrand `f : U →ᵇ ℝ`, the linear functional
`ν ↦ ∫ u, f u ∂(ν : Measure U)` attains its minimum on `ProbabilityMeasure U` for compact `U`. -/
theorem isMinOn_integral_bcf_probabilityMeasure_compact {U : Type*}
    [TopologicalSpace U] [T2Space U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U]
    (f : U →ᵇ ℝ) :
    ∃ νStar : ProbabilityMeasure U,
      ∀ ν : ProbabilityMeasure U,
        ∫ u, f u ∂(νStar : Measure U) ≤ ∫ u, f u ∂(ν : Measure U) := by
  exact isMinOn_continuous_probabilityMeasure_compact
    (J := fun ν : ProbabilityMeasure U ↦ ∫ u, f u ∂ν)
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)

/-- Embedding of a deterministic strict control `u : U` as a Dirac Young measure `δ_u`. -/
noncomputable def diracYoungMeasure {U : Type*} [MeasurableSpace U] (u : U) :
    ProbabilityMeasure U :=
  ⟨Measure.dirac u, inferInstance⟩

/-- Dirac relaxed evaluation recovers the exact strict integrand value. -/
theorem integral_diracYoungMeasure {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U]
    [TopologicalSpace U] (f : U →ᵇ ℝ) (u : U) :
    ∫ x, f x ∂(diracYoungMeasure u : Measure U) = f u := by
  simp [diracYoungMeasure]

end CompactRelaxedWeakControls

end OptimizationDynamics.OptimalControl.Stochastic
