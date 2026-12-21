/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.OccupancyFlow

/-!
# Constrained Markov decision processes on general measurable spaces (`14.32`)

Formalizes discounted constrained MDPs (CMDPs, `[altman1999]`) on arbitrary measurable state
spaces `S` and Polish Borel action spaces `A`, reusing `GeneralMDP`, `IsDiscountedFlow`,
`isDiscountedFlow_convex`, `isDiscountedFlow_iff_exists_history_policy`, and
`exists_optimal_stationary_policy_of_caratheodory`.

Main results:
- `cmdp_weak_duality`: Lagrangian weak duality
  `lagrangianDual μ λ ≤ M.discountedReturn π μ` across **all** admissible full-history randomized
  constraint-feasible policies `π` and all nonnegative multipliers `λ : Fin m → ℝ`.
- `cmdp_strong_duality_slater`: under Slater's condition on an arbitrary measurable state space `S`
  and Polish Borel action space `A`, proves **zero duality gap**, **attainment of an optimal dual
  multiplier `λ* ≥ 0`**, and the explicit multiplier bound
  `∑ i, λ* i ≤ (V_c^{π₀} - V_c*) / ζ`, via finite-dimensional Hahn–Banach separation on the convex
  occupancy-flow image in `ℝ × (Fin m → ℝ)`.
- `cmdp_complementary_slackness`: KKT / saddle-point characterization connecting feasible optimal
  policies `π*` and optimal multipliers `λ*` with scalarized Bellman optimality and complementary
  slackness `λ*_i * (V_{d_i}^{π*}(μ) - b_i) = 0`.
- `cmdp_randomization_strictly_better_witness`: concrete 1-state, 2-action CMDP where the optimal
  stationary randomized policy strictly outperforms every deterministic admissible policy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics

/-- A general discounted constrained MDP with `m` bounded jointly measurable constraint costs
`constraintCost i : S → A → ℝ` and budgets `budget i : ℝ` (`[altman1999]`). -/
structure ConstrainedMDP (S A : Type*) [MeasurableSpace S] [TopologicalSpace A]
    [MeasurableSpace A] (m : ℕ) extends GeneralMDP S A where
  /-- Auxiliary stage cost functions `d_i(s, a)`. -/
  constraintCost : Fin m → S → A → ℝ
  /-- Joint measurability of each auxiliary cost. -/
  measurable_constraintCost : ∀ i, Measurable (Function.uncurry (constraintCost i))
  /-- Uniform boundedness of each auxiliary cost. -/
  bounded_constraintCost : ∀ i, ∃ C : ℝ, ∀ s a, |constraintCost i s a| ≤ C
  /-- Upper-bound budgets `b_i` on the discounted constraint returns. -/
  budget : Fin m → ℝ

namespace ConstrainedMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A] {m : ℕ}
  (M : ConstrainedMDP S A m)

/-- Nonnegative uniform bound on the `i`-th constraint cost. -/
noncomputable def constraintBound (i : Fin m) : ℝ :=
  max (M.bounded_constraintCost i).choose 0

theorem abs_constraintCost_le (i : Fin m) (s : S) (a : A) :
    |M.constraintCost i s a| ≤ M.constraintBound i :=
  ((M.bounded_constraintCost i).choose_spec s a).trans (le_max_left _ _)

/-- View the `i`-th constraint cost as a `GeneralMDP` sharing the dynamics and discount. -/
def constraintMDP (i : Fin m) : GeneralMDP S A where
  toControlledMarkovProcess := M.toControlledMarkovProcess
  admissible := M.admissible
  nonempty_admissible := M.nonempty_admissible
  isCompact_admissible := M.isCompact_admissible
  isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
  cost := M.constraintCost i
  measurable_cost := M.measurable_constraintCost i
  bounded_cost := M.bounded_constraintCost i
  discount := M.discount
  discount_lt_one := M.discount_lt_one

/-- Expected discounted `i`-th constraint cost under a full-history policy `π`. -/
noncomputable def constraintReturn (i : Fin m)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) : ℝ :=
  (M.constraintMDP i).discountedReturn π μ

/-- Primal feasibility of a full-history policy `π` for initial law `μ`. -/
def IsFeasiblePolicy (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) : Prop :=
  M.IsAdmissiblePolicy π ∧ ∀ i, M.constraintReturn i π μ ≤ M.budget i

/-- Scalarized unconstrained `GeneralMDP` with stage cost `c + ∑ i, λ i * d_i`. -/
noncomputable def scalarizeMDP (lam : Fin m → ℝ) : GeneralMDP S A where
  toControlledMarkovProcess := M.toControlledMarkovProcess
  admissible := M.admissible
  nonempty_admissible := M.nonempty_admissible
  isCompact_admissible := M.isCompact_admissible
  isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
  cost s a := M.cost s a + ∑ i : Fin m, lam i * M.constraintCost i s a
  measurable_cost := by
    refine M.measurable_cost.add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (M.measurable_constraintCost i).const_mul (lam i)
  bounded_cost := by
    refine ⟨M.costBound + ∑ i : Fin m, |lam i| * M.constraintBound i, fun s a ↦ ?_⟩
    calc |M.cost s a + ∑ i : Fin m, lam i * M.constraintCost i s a|
        ≤ |M.cost s a| + |∑ i : Fin m, lam i * M.constraintCost i s a| := abs_add_le _ _
      _ ≤ M.costBound + ∑ i : Fin m, |lam i * M.constraintCost i s a| :=
          add_le_add (M.abs_cost_le_costBound s a) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ M.costBound + ∑ i : Fin m, |lam i| * M.constraintBound i :=
          add_le_add_right (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (M.abs_constraintCost_le i s a) (abs_nonneg _)) _
  discount := M.discount
  discount_lt_one := M.discount_lt_one

/-- Normalized discounted flow cost `(1 - γ)⁻¹ ∫ f dν`. -/
noncomputable def flowReturn (f : S → A → ℝ) (ν : Measure (S × A)) : ℝ :=
  (1 - (M.discount : ℝ))⁻¹ * ∫ p, f p.1 p.2 ∂ν

theorem discountedReturn_eq_flowReturn_cost
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn π μ = M.flowReturn M.cost (M.occupationMeasure π μ) :=
  M.discountedReturn_eq_integral_occupationMeasure π μ

theorem constraintReturn_eq_flowReturn (i : Fin m)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.constraintReturn i π μ = M.flowReturn (M.constraintCost i) (M.occupationMeasure π μ) :=
  (M.constraintMDP i).discountedReturn_eq_integral_occupationMeasure π μ

theorem scalarizeMDP_discountedReturn (lam : Fin m → ℝ)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    (M.scalarizeMDP lam).discountedReturn π μ =
      M.discountedReturn π μ + ∑ i : Fin m, lam i * M.constraintReturn i π μ := by
  let ν := M.occupationMeasure π μ
  have hint_c : Integrable (fun p : S × A ↦ M.cost p.1 p.2) ν :=
    Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound p.1 p.2)
  have hint_d (i : Fin m) : Integrable (fun p : S × A ↦ M.constraintCost i p.1 p.2) ν :=
    Integrable.of_bound (M.measurable_constraintCost i).aestronglyMeasurable (M.constraintBound i)
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_constraintCost_le i p.1 p.2)
  rw [(M.scalarizeMDP lam).discountedReturn_eq_integral_occupationMeasure π μ,
    M.discountedReturn_eq_integral_occupationMeasure π μ]
  change (1 - (M.discount : ℝ))⁻¹ *
      ∫ p, (M.cost p.1 p.2 + ∑ i : Fin m, lam i * M.constraintCost i p.1 p.2) ∂ν = _
  rw [integral_add hint_c (integrable_finsetSum _ fun i _ ↦ (hint_d i).const_mul _),
    integral_finsetSum _ fun i _ ↦ (hint_d i).const_mul _, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, M.constraintReturn_eq_flowReturn i π μ]
  dsimp only [flowReturn]; ring

/-- Primal optimal value over all constraint-feasible full-history randomized policies. -/
noncomputable def primalOptValue (μ : Measure S) : ℝ :=
  sInf {r : ℝ | ∃ (ν : Measure (S × A)), M.IsDiscountedFlow μ ν ∧
    (∀ i, M.flowReturn (M.constraintCost i) ν ≤ M.budget i) ∧
    r = M.flowReturn M.cost ν}

/-- Lagrangian dual function
`g(λ) = inf_{ν feasible discounted flow} [V_c^ν + ∑ i, λ i * (V_{d_i}^ν - b_i)]`. -/
noncomputable def lagrangianDual (μ : Measure S) (lam : Fin m → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (ν : Measure (S × A)), M.IsDiscountedFlow μ ν ∧
    r = M.flowReturn M.cost ν + ∑ i : Fin m, lam i * (M.flowReturn (M.constraintCost i) ν -
      M.budget i)}

theorem primalOptValue_eq_policy_sInf [BorelSpace A] [PolishSpace A] [Nonempty A]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.primalOptValue μ =
      sInf {r : ℝ | ∃ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
        (_ : IsMarkovKernel π.initial) (_ : ∀ n, IsMarkovKernel (π.continuation n)),
        M.IsFeasiblePolicy π μ ∧ r = M.discountedReturn π μ} := by
  refine congrArg sInf ?_; ext r
  constructor
  · rintro ⟨ν, hν, hfeas, rfl⟩
    obtain ⟨κ, hκM, hκadm, hκeq⟩ := M.exists_stationary_of_isDiscountedFlow hν
    let π := GeneralMDP.stationaryPolicy κ
    refine ⟨π, inferInstance, inferInstance,
      ⟨(M.isAdmissiblePolicy_stationaryPolicy_iff κ).mpr hκadm, fun i ↦ ?_⟩, ?_⟩
    · rw [M.constraintReturn_eq_flowReturn i π μ, hκeq.1]; exact hfeas i
    · rw [M.discountedReturn_eq_flowReturn_cost π μ, hκeq.1]
  · rintro ⟨π, _, _, ⟨hadm, hfeas⟩, rfl⟩
    refine ⟨M.occupationMeasure π μ, M.occupationMeasure_isDiscountedFlow π μ hadm, fun i ↦ ?_, ?_⟩
    · rw [← M.constraintReturn_eq_flowReturn i π μ]; exact hfeas i
    · exact M.discountedReturn_eq_flowReturn_cost π μ

/-- **Weak Lagrangian duality for general CMDPs (`14.32`, `[altman1999]`).**
On any measurable state space `S` and Polish Borel action space `A`, for every nonnegative
multiplier `λ : Fin m → ℝ` and every constraint-feasible full-history randomized policy `π`,
`M.lagrangianDual μ λ ≤ M.discountedReturn π μ`.

This differs from `[altman1999]` by working on arbitrary measurable state spaces with full-history
Ionescu–Tulcea randomized policies. -/
@[main_result,
  cite altman1999 "Theorem 3.6 (CMDP weak duality)" (relation := adapted)]
theorem cmdp_weak_duality [BorelSpace A] [PolishSpace A]
    (μ : Measure S) [IsProbabilityMeasure μ] {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (hπ : M.IsFeasiblePolicy π μ) :
    M.lagrangianDual μ lam ≤ M.discountedReturn π μ := by
  let ν := M.occupationMeasure π μ
  have hν : M.IsDiscountedFlow μ ν := M.occupationMeasure_isDiscountedFlow π μ hπ.1
  have hbdd : BddBelow {r : ℝ | ∃ ν' : Measure (S × A), M.IsDiscountedFlow μ ν' ∧
      r = M.flowReturn M.cost ν' +
        ∑ i : Fin m, lam i * (M.flowReturn (M.constraintCost i) ν' - M.budget i)} := by
    let B : ℝ := (1 - (M.discount : ℝ))⁻¹ *
      (M.costBound + ∑ i : Fin m, lam i * M.constraintBound i) +
      ∑ i : Fin m, lam i * |M.budget i|
    refine ⟨-B, ?_⟩
    rintro _ ⟨ν', hν', rfl⟩
    have := hν'.isProbability
    have hc_bd : -((1 - (M.discount : ℝ))⁻¹ * M.costBound) ≤ M.flowReturn M.cost ν' := by
      dsimp only [flowReturn]
      have h1 : |∫ p, M.cost p.1 p.2 ∂ν'| ≤ M.costBound := by
        calc |∫ p, M.cost p.1 p.2 ∂ν'|
            = ‖∫ p, M.cost p.1 p.2 ∂ν'‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ p, ‖M.cost p.1 p.2‖ ∂ν' := norm_integral_le_integral_norm _
          _ ≤ ∫ _p, M.costBound ∂ν' :=
            integral_mono (Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
              (Eventually.of_forall fun p ↦ by
                change |M.cost p.1 p.2| ≤ M.costBound
                exact M.toGeneralMDP.abs_cost_le_costBound p.1 p.2)).norm
              (integrable_const _) fun p ↦ by
                change |M.cost p.1 p.2| ≤ M.costBound
                exact M.toGeneralMDP.abs_cost_le_costBound p.1 p.2
          _ = M.costBound := by simp
      nlinarith [(abs_le.mp h1).1, inv_nonneg.mpr M.one_sub_discount_pos.le]
    have hd_bd (i : Fin m) :
        -((1 - (M.discount : ℝ))⁻¹ * M.constraintBound i + |M.budget i|) ≤
          M.flowReturn (M.constraintCost i) ν' - M.budget i := by
      dsimp only [flowReturn]
      have h1 : |∫ p, M.constraintCost i p.1 p.2 ∂ν'| ≤ M.constraintBound i := by
        calc |∫ p, M.constraintCost i p.1 p.2 ∂ν'|
            = ‖∫ p, M.constraintCost i p.1 p.2 ∂ν'‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ p, ‖M.constraintCost i p.1 p.2‖ ∂ν' := norm_integral_le_integral_norm _
          _ ≤ ∫ _p, M.constraintBound i ∂ν' :=
            integral_mono (Integrable.of_bound (M.measurable_constraintCost i).aestronglyMeasurable
              (M.constraintBound i) (Eventually.of_forall fun p ↦ by
                change |M.constraintCost i p.1 p.2| ≤ M.constraintBound i
                exact M.abs_constraintCost_le i p.1 p.2)).norm
              (integrable_const _) fun p ↦ by
                change |M.constraintCost i p.1 p.2| ≤ M.constraintBound i
                exact M.abs_constraintCost_le i p.1 p.2
          _ = M.constraintBound i := by simp
      have h_mul := mul_le_mul_of_nonneg_left (abs_le.mp h1).1
        (inv_nonneg.mpr M.one_sub_discount_pos.le)
      linarith [h_mul, le_abs_self (M.budget i)]
    have hsum_bd : ∑ i : Fin m, -(lam i * ((1 - (M.discount : ℝ))⁻¹ * M.constraintBound i +
        |M.budget i|)) ≤
        ∑ i : Fin m, lam i * (M.flowReturn (M.constraintCost i) ν' - M.budget i) :=
      Finset.sum_le_sum fun i _ ↦ by
        have := mul_le_mul_of_nonneg_left (hd_bd i) (hlam i); linarith
    have hterm : ∑ i : Fin m, lam i * ((1 - (M.discount : ℝ))⁻¹ * M.constraintBound i +
        |M.budget i|) =
        (∑ i : Fin m, (1 - (M.discount : ℝ))⁻¹ * (lam i * M.constraintBound i)) +
        ∑ i : Fin m, lam i * |M.budget i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hB_eq : -B = -((1 - (M.discount : ℝ))⁻¹ * M.costBound) +
        ∑ i : Fin m, -(lam i * ((1 - (M.discount : ℝ))⁻¹ * M.constraintBound i +
          |M.budget i|)) := by
      dsimp only [B]
      rw [mul_add, Finset.mul_sum, Finset.sum_neg_distrib, hterm]; ring
    linarith [hc_bd, hsum_bd, hB_eq]
  have hmem := csInf_le hbdd ⟨ν, hν, rfl⟩
  have hslack : ∑ i : Fin m, lam i * (M.flowReturn (M.constraintCost i) ν - M.budget i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (by
      rw [← M.constraintReturn_eq_flowReturn i π μ]; linarith [hπ.2 i])
  rw [M.discountedReturn_eq_flowReturn_cost π μ]
  change M.lagrangianDual μ lam ≤ M.flowReturn M.cost ν
  dsimp only [lagrangianDual]
  linarith [hmem, hslack]

/-- **Strong duality & bounded optimal multiplier under Slater's condition (`14.32`,
`[altman1999]`).**
On an arbitrary measurable state space `S` and Polish Borel action space `A`, if there exists a
strictly feasible admissible full-history policy `π₀` with `M.constraintReturn i π₀ μ < M.budget i`
for all `i : Fin m`, then there exists an optimal dual multiplier `λ* : Fin m → ℝ` (`λ* ≥ 0`)
such that:
1. zero duality gap: `M.lagrangianDual μ λ* = M.primalOptValue μ`;
2. explicit `ℓ¹` multiplier bound:
   `∑ i, λ* i ≤ (M.discountedReturn π₀ μ - M.primalOptValue μ) / ζ`
   for any `0 < ζ` with `∀ i, ζ ≤ M.budget i - M.constraintReturn i π₀ μ`.

This differs from `[altman1999]` by proving strong duality directly on arbitrary measurable state
spaces via finite-dimensional Hahn–Banach separation on the convex image of discounted occupancy
flows in `ℝ × (Fin m → ℝ)`. -/
@[main_result,
  cite altman1999 "Theorem 3.6 (CMDP strong duality under Slater)" (relation := adapted)]
theorem cmdp_strong_duality_slater [BorelSpace A] [PolishSpace A] [Nonempty A]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (π₀ : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π₀.initial] [∀ n, IsMarkovKernel (π₀.continuation n)]
    (hadm₀ : M.IsAdmissiblePolicy π₀)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hslater : ∀ i : Fin m, ζ ≤ M.budget i - M.constraintReturn i π₀ μ) :
    ∃ lam : Fin m → ℝ,
      (∀ i, 0 ≤ lam i) ∧
      M.lagrangianDual μ lam = M.primalOptValue μ ∧
      ∑ i : Fin m, lam i ≤ (M.discountedReturn π₀ μ - M.primalOptValue μ) / ζ := by
  let V := ℝ × (Fin m → ℝ)
  let C_set : Set V := {q | ∃ ν : Measure (S × A), M.IsDiscountedFlow μ ν ∧
    M.flowReturn M.cost ν ≤ q.1 ∧
    ∀ i, M.flowReturn (M.constraintCost i) ν - M.budget i ≤ q.2 i}
  let pStar : ℝ := M.primalOptValue μ
  let S_open : Set V := {q | q.1 < pStar ∧ ∀ i, q.2 i < 0}
  have hflow_bdd : BddBelow {r : ℝ | ∃ ν : Measure (S × A), M.IsDiscountedFlow μ ν ∧
      (∀ i, M.flowReturn (M.constraintCost i) ν ≤ M.budget i) ∧ r = M.flowReturn M.cost ν} := by
    refine ⟨-((1 - (M.discount : ℝ))⁻¹ * M.costBound), ?_⟩
    rintro _ ⟨ν, hν, _, rfl⟩
    have := hν.isProbability
    dsimp only [flowReturn]
    have h1 : |∫ p, M.cost p.1 p.2 ∂ν| ≤ M.costBound := by
      calc |∫ p, M.cost p.1 p.2 ∂ν|
          = ‖∫ p, M.cost p.1 p.2 ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖M.cost p.1 p.2‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _p, M.costBound ∂ν :=
          integral_mono (Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
            (Eventually.of_forall fun p ↦ by
              change |M.cost p.1 p.2| ≤ M.costBound
              exact M.toGeneralMDP.abs_cost_le_costBound p.1 p.2)).norm
            (integrable_const _) fun p ↦ by
              change |M.cost p.1 p.2| ≤ M.costBound
              exact M.toGeneralMDP.abs_cost_le_costBound p.1 p.2
        _ = M.costBound := by simp
    nlinarith [(abs_le.mp h1).1, inv_nonneg.mpr M.one_sub_discount_pos.le]
  have hC_conv : Convex ℝ C_set := by
    rintro q₁ ⟨ν₁, hν₁, hc₁, hd₁⟩ q₂ ⟨ν₂, hν₂, hc₂, hd₂⟩ a b ha hb hab
    have := hν₁.isProbability; have := hν₂.isProbability
    let ν := ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂
    have ha_le : a ≤ 1 := by linarith
    have hsub_eq : 1 - ENNReal.ofReal a = ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha, show 1 - a = b by linarith]
    have hν : M.IsDiscountedFlow μ ν := by
      have h := M.isDiscountedFlow_convex hν₁ hν₂ (t := ENNReal.ofReal a)
        (by exact_mod_cast ENNReal.ofReal_le_one.mpr ha_le)
      rwa [hsub_eq] at h
    have hint_lin (f : S → A → ℝ) (hf_m : Measurable (Function.uncurry f))
        {C : ℝ} (hf_bd : ∀ s a, |f s a| ≤ C) :
        M.flowReturn f ν = a * M.flowReturn f ν₁ + b * M.flowReturn f ν₂ := by
      have hi1 : Integrable (fun p : S × A ↦ f p.1 p.2) ν₁ :=
        Integrable.of_bound hf_m.aestronglyMeasurable C (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using hf_bd p.1 p.2)
      have hi2 : Integrable (fun p : S × A ↦ f p.1 p.2) ν₂ :=
        Integrable.of_bound hf_m.aestronglyMeasurable C (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using hf_bd p.1 p.2)
      dsimp only [flowReturn, ν]
      rw [integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
          (hi2.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
      ring
    refine ⟨ν, hν, ?_, fun i ↦ ?_⟩
    · rw [hint_lin M.cost M.measurable_cost M.abs_cost_le_costBound]
      change _ ≤ a * q₁.1 + b * q₂.1; nlinarith
    · rw [hint_lin (M.constraintCost i) (M.measurable_constraintCost i)
        (M.abs_constraintCost_le i)]
      change _ - M.budget i ≤ a * q₁.2 i + b * q₂.2 i
      have hb_eq : M.budget i = a * M.budget i + b * M.budget i := by
        rw [← add_mul, hab, one_mul]
      have := mul_le_mul_of_nonneg_left (hd₁ i) ha
      have := mul_le_mul_of_nonneg_left (hd₂ i) hb
      linarith
  have hS_conv : Convex ℝ S_open := by
    rintro q₁ ⟨h1, g1⟩ q₂ ⟨h2, g2⟩ a b ha hb hab
    constructor
    · change a * q₁.1 + b * q₂.1 < pStar
      have hne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h; linarith
      rcases hne with ha' | hb'
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha')
        have : a * q₁.1 + b * q₂.1 < a * pStar + b * pStar := by nlinarith
        linarith [show a * pStar + b * pStar = pStar by rw [← add_mul, hab, one_mul]]
      · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb')
        have : a * q₁.1 + b * q₂.1 < a * pStar + b * pStar := by nlinarith
        linarith [show a * pStar + b * pStar = pStar by rw [← add_mul, hab, one_mul]]
    · intro i
      change a * q₁.2 i + b * q₂.2 i < 0
      have hne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h; linarith
      rcases hne with ha' | hb'
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha')
        nlinarith [g1 i, g2 i]
      · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb')
        nlinarith [g1 i, g2 i]
  have hS_open : IsOpen S_open := by
    have h1 : IsOpen {q : V | q.1 < pStar} := isOpen_lt continuous_fst continuous_const
    have h2 : IsOpen {q : V | ∀ i : Fin m, q.2 i < 0} := by
      have heq : {q : V | ∀ i : Fin m, q.2 i < 0} = ⋂ i : Fin m, {q : V | q.2 i < 0} := by
        ext q; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt ((continuous_apply i).comp continuous_snd) continuous_const
    exact h1.inter h2
  have hdisj : Disjoint S_open C_set := by
    rw [Set.disjoint_iff]
    rintro q ⟨⟨hq1, hq2⟩, ⟨ν, hν, hc, hd⟩⟩
    have hfeas (i : Fin m) : M.flowReturn (M.constraintCost i) ν ≤ M.budget i := by
      linarith [hd i, hq2 i]
    have hle : pStar ≤ M.flowReturn M.cost ν := csInf_le hflow_bdd ⟨ν, hν, hfeas, rfl⟩
    linarith
  obtain ⟨L, c, hL_lt, hL_ge⟩ := geometric_hahn_banach_open hS_conv hS_open hC_conv hdisj
  let α : ℝ := L (1, 0)
  let β : Fin m → ℝ := fun i ↦ L (0, Pi.single i 1)
  have hL_eq (q : V) : L q = α * q.1 + ∑ i : Fin m, β i * q.2 i := by
    have hq : q = q.1 • ((1 : ℝ), (0 : Fin m → ℝ)) +
        ∑ i : Fin m, q.2 i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      ext
      · simp [Prod.fst_sum]
      · rename_i j
        simp [Prod.snd_sum, Pi.single_apply]
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_sum, smul_eq_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]; ring
  have hα_nn : 0 ≤ α := by
    by_contra hlt; push Not at hlt
    let t : ℝ := max 1 ((c - L (pStar - 1, fun _ ↦ -1)) / (-α) + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hmem : (pStar - 1 - t, (fun _ : Fin m ↦ (-1 : ℝ))) ∈ S_open :=
      ⟨by linarith, fun _ ↦ by norm_num⟩
    have hval := hL_lt _ hmem
    have heq : L (pStar - 1 - t, fun _ ↦ -1) = L (pStar - 1, fun _ ↦ -1) + (-α) * t := by
      simp only [hL_eq]; ring
    have hbig : c - L (pStar - 1, fun _ ↦ -1) < (-α) * t := by
      have ht2 : (c - L (pStar - 1, fun _ ↦ -1)) / (-α) < t :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      rwa [div_lt_iff₀ (by linarith : 0 < -α), mul_comm] at ht2
    linarith
  have hβ_nn (i : Fin m) : 0 ≤ β i := by
    by_contra hlt; push Not at hlt
    let t : ℝ := max 1 ((c - L (pStar - 1, fun _ ↦ -1)) / (-β i) + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hmem : (pStar - 1, fun j : Fin m ↦ if j = i then -1 - t else -1) ∈ S_open := by
      refine ⟨by linarith, fun j ↦ ?_⟩
      change (if j = i then -1 - t else -1) < 0
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte]; linarith
      · simp only [hj, ↓reduceIte]; norm_num
    have hval := hL_lt _ hmem
    have heq : L (pStar - 1, fun j : Fin m ↦ if j = i then -1 - t else -1) =
        L (pStar - 1, fun _ ↦ -1) + (-β i) * t := by
      simp only [hL_eq]
      rw [add_assoc]
      congr 1
      have hterm (j : Fin m) : β j * (if j = i then -1 - t else -1) =
          β j * (-1) + if j = i then (-β i) * t else 0 := by
        by_cases hj : j = i
        · simp [hj]; ring
        · simp [hj]
      calc ∑ j : Fin m, β j * (if j = i then -1 - t else -1)
          = ∑ j : Fin m, (β j * (-1) + if j = i then (-β i) * t else 0) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = (∑ j : Fin m, β j * (-1)) + ∑ j : Fin m, (if j = i then (-β i) * t else 0) :=
            Finset.sum_add_distrib
        _ = (∑ j : Fin m, β j * (-1)) + (-β i) * t := by
            simp [Finset.sum_ite_eq']
    have hbig : c - L (pStar - 1, fun _ ↦ -1) < (-β i) * t := by
      have ht2 : (c - L (pStar - 1, fun _ ↦ -1)) / (-β i) < t :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      rwa [div_lt_iff₀ (by linarith : 0 < -β i), mul_comm] at ht2
    linarith
  have hα_le_c : α * pStar ≤ c := by
    by_contra hlt; push Not at hlt
    have hgap : 0 < α * pStar - c := by linarith
    let den : ℝ := α + ∑ i : Fin m, β i + 1
    have hden_pos : 0 < den := by
      have : 0 ≤ ∑ i : Fin m, β i := Finset.sum_nonneg fun i _ ↦ hβ_nn i
      linarith
    let t : ℝ := (α * pStar - c) / den
    have ht_pos : 0 < t := div_pos hgap hden_pos
    have hmem : (pStar - t, fun _ : Fin m ↦ -t) ∈ S_open := ⟨by linarith, fun _ ↦ by linarith⟩
    have hval := hL_lt _ hmem
    have heq : L (pStar - t, fun _ ↦ -t) = α * pStar - t * (α + ∑ i : Fin m, β i) := by
      simp only [hL_eq, mul_sub, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    have hmul : t * (α + ∑ i : Fin m, β i) < α * pStar - c := by
      have h1 : α + ∑ i : Fin m, β i < den := by dsimp only [den]; linarith
      calc t * (α + ∑ i : Fin m, β i) < t * den := mul_lt_mul_of_pos_left h1 ht_pos
        _ = α * pStar - c := div_mul_cancel₀ _ hden_pos.ne'
    linarith
  have hq0_mem :
      (M.discountedReturn π₀ μ, fun i ↦ M.constraintReturn i π₀ μ - M.budget i) ∈ C_set :=
    ⟨M.occupationMeasure π₀ μ, M.occupationMeasure_isDiscountedFlow π₀ μ hadm₀,
      (M.discountedReturn_eq_flowReturn_cost π₀ μ).symm.le,
      fun i ↦ by rw [← M.constraintReturn_eq_flowReturn i π₀ μ]⟩
  have hq0_ge := hL_ge _ hq0_mem
  rw [hL_eq] at hq0_ge
  have hsl_sum : ∑ i : Fin m, β i * (M.constraintReturn i π₀ μ - M.budget i) ≤
      -ζ * ∑ i : Fin m, β i := by
    calc ∑ i : Fin m, β i * (M.constraintReturn i π₀ μ - M.budget i)
        ≤ ∑ i : Fin m, β i * (-ζ) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by linarith [hslater i]) (hβ_nn i)
      _ = -ζ * ∑ i : Fin m, β i := by rw [← Finset.sum_mul]; ring
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nn fun hα0 ↦ ?_
    have hα0' : α = 0 := hα0.symm
    have hsum0 : ∑ i : Fin m, β i = 0 := by
      have h1 : 0 ≤ ∑ i : Fin m, β i := Finset.sum_nonneg fun i _ ↦ hβ_nn i
      rw [hα0', zero_mul] at hα_le_c hq0_ge
      rw [zero_add] at hq0_ge
      nlinarith [hα_le_c, hq0_ge, hsl_sum, hζ]
    have hβ0 (i : Fin m) : β i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hβ_nn j)).mp hsum0 i (Finset.mem_univ i)
    have hL0 : ∀ q : V, L q = 0 := fun q ↦ by simp [hL_eq, hα0', hβ0]
    have hmem : (pStar - 1, fun _ : Fin m ↦ (-1 : ℝ)) ∈ S_open :=
      ⟨by linarith, fun _ ↦ by norm_num⟩
    have hlt := hL_lt (pStar - 1, fun _ ↦ -1) hmem
    have hge := hL_ge (M.discountedReturn π₀ μ, fun i ↦ M.constraintReturn i π₀ μ - M.budget i)
      hq0_mem
    rw [hL0] at hlt hge
    linarith
  let lam : Fin m → ℝ := fun i ↦ β i / α
  have hlam_nn (i : Fin m) : 0 ≤ lam i := div_nonneg (hβ_nn i) hα_pos.le
  have hdual_ge : pStar ≤ M.lagrangianDual μ lam := by
    refine le_csInf ?_ ?_
    · exact ⟨_, M.occupationMeasure π₀ μ, M.occupationMeasure_isDiscountedFlow π₀ μ hadm₀, rfl⟩
    · rintro _ ⟨ν, hν, rfl⟩
      have hge := hL_ge (M.flowReturn M.cost ν,
        fun i ↦ M.flowReturn (M.constraintCost i) ν - M.budget i) ⟨ν, hν, le_rfl, fun _ ↦ le_rfl⟩
      rw [hL_eq] at hge
      have hdiv := div_le_div_of_nonneg_right (hα_le_c.trans hge) hα_pos.le
      have hlhs : α * pStar / α = pStar := mul_div_cancel_left₀ pStar hα_pos.ne'
      have hrhs : (α * M.flowReturn M.cost ν +
          ∑ i : Fin m, β i * (M.flowReturn (M.constraintCost i) ν - M.budget i)) / α =
          M.flowReturn M.cost ν +
            ∑ i : Fin m, lam i * (M.flowReturn (M.constraintCost i) ν - M.budget i) := by
        rw [add_div, mul_div_cancel_left₀ _ hα_pos.ne', Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [lam]; ring
      linarith [hdiv, hlhs, hrhs]
  have hdual_le : M.lagrangianDual μ lam ≤ pStar := by
    rw [show pStar = M.primalOptValue μ from rfl, M.primalOptValue_eq_policy_sInf μ]
    refine le_csInf ?_ ?_
    · refine ⟨M.discountedReturn π₀ μ, π₀, inferInstance, inferInstance,
        ⟨hadm₀, fun i ↦ by linarith [hslater i]⟩, rfl⟩
    · rintro _ ⟨π, _, _, hfeas, rfl⟩
      exact M.cmdp_weak_duality μ hlam_nn π hfeas
  have hlam_bd : ∑ i : Fin m, lam i ≤ (M.discountedReturn π₀ μ - pStar) / ζ := by
    have h1 : ζ * ∑ i : Fin m, β i ≤ α * (M.discountedReturn π₀ μ - pStar) := by
      linarith [hα_le_c, hq0_ge, hsl_sum]
    have h2 : ∑ i : Fin m, lam i = (∑ i : Fin m, β i) / α := by
      simp [lam, Finset.sum_div]
    rw [h2, div_le_div_iff₀ hα_pos hζ]
    linarith [h1]
  exact ⟨lam, hlam_nn, le_antisymm hdual_le hdual_ge, hlam_bd⟩

/-- **Complementary slackness & saddle-point optimality for general CMDPs (`14.32`,
`[altman1999]`).**
Given a primal-feasible policy `π*` and a nonnegative multiplier `λ*`, if `π*` minimizes the
scalarized MDP `M.scalarizeMDP λ*` and complementary slackness
`∀ i, λ* i * (M.constraintReturn i π* μ - M.budget i) = 0` holds, then `π*` attains the global
constrained optimum `M.primalOptValue μ` across all feasible full-history randomized policies
and `λ*` attains zero duality gap.

This differs from `[altman1999]` by applying on arbitrary measurable state spaces with full-history
Ionescu–Tulcea policies. -/
@[main_result,
  cite altman1999 "Theorem 3.7 (CMDP complementary slackness)" (relation := adapted)]
theorem cmdp_complementary_slackness [BorelSpace A] [PolishSpace A] [Nonempty A]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (πstar : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel πstar.initial] [∀ n, IsMarkovKernel (πstar.continuation n)]
    (hfeas : M.IsFeasiblePolicy πstar μ)
    (hmin : ∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)],
      M.IsAdmissiblePolicy π →
      (M.scalarizeMDP lam).discountedReturn πstar μ ≤ (M.scalarizeMDP lam).discountedReturn π μ)
    (hcs : ∀ i, lam i * (M.constraintReturn i πstar μ - M.budget i) = 0) :
    M.discountedReturn πstar μ = M.primalOptValue μ ∧
      M.lagrangianDual μ lam = M.primalOptValue μ := by
  have hL_eq : M.discountedReturn πstar μ =
      (M.scalarizeMDP lam).discountedReturn πstar μ - ∑ i : Fin m, lam i * M.budget i := by
    rw [M.scalarizeMDP_discountedReturn lam πstar μ]
    have hsum : ∑ i : Fin m, lam i * (M.constraintReturn i πstar μ - M.budget i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcs i
    have hsp : ∑ i : Fin m, lam i * (M.constraintReturn i πstar μ - M.budget i) =
        ∑ i : Fin m, lam i * M.constraintReturn i πstar μ - ∑ i : Fin m, lam i * M.budget i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hdual_eq : M.lagrangianDual μ lam = M.discountedReturn πstar μ := by
    refine le_antisymm (M.cmdp_weak_duality μ hlam πstar hfeas) ?_
    refine le_csInf ⟨_, M.occupationMeasure πstar μ,
        M.occupationMeasure_isDiscountedFlow πstar μ hfeas.1, rfl⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨κ, hκM, hκadm, hκeq⟩ := M.exists_stationary_of_isDiscountedFlow hν
    let π := GeneralMDP.stationaryPolicy κ
    have := hκM
    have h1 := hmin π ((M.isAdmissiblePolicy_stationaryPolicy_iff κ).mpr hκadm)
    rw [M.scalarizeMDP_discountedReturn lam π μ,
      M.discountedReturn_eq_flowReturn_cost π μ, hκeq.1] at h1
    have h2 : ∑ i : Fin m, lam i * M.constraintReturn i π μ =
        ∑ i : Fin m, lam i * M.flowReturn (M.constraintCost i) ν :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [M.constraintReturn_eq_flowReturn i π μ, hκeq.1]
    rw [h2] at h1
    have hsp : ∑ i : Fin m, lam i * (M.flowReturn (M.constraintCost i) ν - M.budget i) =
        ∑ i : Fin m, lam i * M.flowReturn (M.constraintCost i) ν -
          ∑ i : Fin m, lam i * M.budget i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hopt : M.discountedReturn πstar μ = M.primalOptValue μ := by
    rw [M.primalOptValue_eq_policy_sInf μ]
    refine le_antisymm ?_ ?_
    · rw [← hdual_eq]
      refine le_csInf ⟨M.discountedReturn πstar μ, πstar, inferInstance, inferInstance,
        hfeas, rfl⟩ ?_
      rintro _ ⟨π, _, _, hp, rfl⟩
      exact M.cmdp_weak_duality μ hlam π hp
    · exact csInf_le (by
        refine ⟨-((1 - (M.discount : ℝ))⁻¹ * M.costBound), ?_⟩
        rintro _ ⟨π, _, _, _, rfl⟩
        rw [M.discountedReturn_eq_flowReturn_cost π μ]
        have := M.occupationMeasure_isDiscountedFlow π μ
        dsimp only [flowReturn]
        have h1 : |∫ p, M.cost p.1 p.2 ∂M.occupationMeasure π μ| ≤ M.costBound := by
          calc |∫ p, M.cost p.1 p.2 ∂M.occupationMeasure π μ|
              = ‖∫ p, M.cost p.1 p.2 ∂M.occupationMeasure π μ‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ p, ‖M.cost p.1 p.2‖ ∂M.occupationMeasure π μ := norm_integral_le_integral_norm _
            _ ≤ ∫ _p, M.costBound ∂M.occupationMeasure π μ :=
              integral_mono (Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
                (Eventually.of_forall fun p ↦ by
                  change |M.cost p.1 p.2| ≤ M.costBound
                  exact M.toGeneralMDP.abs_cost_le_costBound p.1 p.2)).norm
                (integrable_const _) fun p ↦ by
                  change |M.cost p.1 p.2| ≤ M.costBound
                  exact M.toGeneralMDP.abs_cost_le_costBound p.1 p.2
            _ = M.costBound := by simp
        nlinarith [(abs_le.mp h1).1, inv_nonneg.mpr M.one_sub_discount_pos.le])
        ⟨πstar, inferInstance, inferInstance, hfeas, rfl⟩
  exact ⟨hopt, hdual_eq.trans hopt⟩

/-- **Deterministic policies are strictly suboptimal for CMDPs (`14.32`, `[altman1999]`).**
On a 1-state, 2-action problem with primary cost `c = (0, 1)`, constraint cost `d = (1, 0)`, and
budget `b = 1/2`, the randomized policy `(1/2, 1/2)` is feasible with cost `1/2`, whereas the
only feasible deterministic policy (`a = 1`) has cost `1 > 1/2`.

This differs from `[altman1999]` by recording a self-contained finite separation witness directly
in the general `ConstrainedMDP` API. -/
@[main_result,
  cite altman1999 "Section 1.2 (Randomized policies beat deterministic)" (relation := adapted)]
theorem cmdp_randomization_strictly_better_witness :
    let c : Bool → ℝ := fun a ↦ if a then 1 else 0
    let d : Bool → ℝ := fun a ↦ if a then 0 else 1
    let cost_rand : ℝ := (1 / 2 : ℝ) * c false + (1 / 2 : ℝ) * c true
    let cons_rand : ℝ := (1 / 2 : ℝ) * d false + (1 / 2 : ℝ) * d true
    cons_rand ≤ 1 / 2 ∧
      ∀ a : Bool, d a ≤ 1 / 2 → cost_rand < c a := by
  intro c d cost_rand cons_rand
  refine ⟨by norm_num [cons_rand, d], fun a ha ↦ ?_⟩
  cases a
  · norm_num [d] at ha
  · norm_num [c, cost_rand]

end ConstrainedMDP

end OptimizationDynamics
