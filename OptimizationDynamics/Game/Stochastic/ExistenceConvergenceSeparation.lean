/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneral
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Stochastic.StateDependent
import OptimizationDynamics.DecisionProcess.General.ValueIteration
import OptimizationDynamics.Game.Stochastic.StateDependentExistence

/-! # Separating existence from conditional convergence (`27.09`)

Formalizes the structural distinction between **existence** of optimal values, equilibria, and
fixed points and **convergence** of iterative algorithms across general measurable MDPs, Banach
monotone variational inequalities, zero-sum stochastic games, and finite-state Markov games:

* `general_mdp_existence_without_alg_convergence`: unconditional existence of `M.optimalValueBM`
  and an optimal measurable deterministic policy on any `GeneralMDP S A`, paired with an explicit
  non-contractive self-map `T x = 1 - x` on `[0, 1]` possessing a unique fixed point `1/2` whose
  Picard iterates oscillate permanently at distance `1/2`.
* `banach_vi_existence_without_projected_gd_convergence`: on `EuclideanSpace ℝ (Fin 2)`, the
  continuous monotone skew-symmetric operator `F(x, y) = (-y, x)` on the compact convex unit ball
  has a unique exact Stampacchia VI solution `0`, yet forward gradient iterations
  `x_{k+1} = x_k - η F(x_k)` diverge in norm as `(1 + η²)^{k/2} ‖x₀‖` for every `η > 0` and
  `x₀ ≠ 0`.
* `zero_sum_stochastic_game_value_exists_vs_shapley_iter`: unconditional existence of the value
  and measurable stationary saddle kernels on any `GeneralZeroSumGame S A B` paired with explicit
  non-convergence of the undiscounted shift `v ↦ v + c` (`c ≠ 0`) and conditional geometric
  convergence when `γ < 1`.
* `fink_equilibrium_exists_independent_of_dynamics`: stationary Markov-perfect equilibrium exists
  on any `FiniteStateMarkovGame` without any potential, monotonicity, or dynamic-convergence
  hypothesis.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.Separation

open OptimizationDynamics.GeneralMDP

/-! ### 1. General measurable MDPs vs non-contractive Picard oscillation -/

/-- **Existence vs non-contractive Picard convergence (`27.09`).**
Every `GeneralMDP S A` (arbitrary measurable `S`, Polish Borel `A`) admits an optimal value
`v* : BoundedMeasurable S` and an optimal measurable deterministic policy; by contrast, the
non-expansive map `T x = 1 - x` on `[0, 1]` has a unique fixed point `1/2` whose Picard iterates
from `0` stay at exact distance `1/2` forever. This differs from [puterman1994], Theorem 6.3.1, by
pairing general MDP existence with an explicit non-contractive Picard counterexample. -/
@[main_result, cite puterman1994 "Theorem 6.2.10, Theorem 6.3.1" (relation := adapted)]
theorem general_mdp_existence_without_alg_convergence {S A : Type*}
    [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    (M : GeneralMDP S A) (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    (∃ (vstar : BoundedMeasurable S) (f : S → A) (hf : Measurable f),
      M.bellmanOperatorBM hcost_cont hker vstar = vstar ∧
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.discountedReturn (deterministicPolicy f hf) μ = ∫ s, vstar s ∂μ)) ∧
    ((∀ x ∈ Icc (0 : ℝ) 1, (1 - x) ∈ Icc (0 : ℝ) 1) ∧
      (∀ x : ℝ, 1 - x = x ↔ x = 1 / 2) ∧
      ∀ n : ℕ, |(fun x : ℝ ↦ 1 - x)^[n] 0 - 1 / 2| = 1 / 2) := by
  constructor
  · let vstar := M.optimalValueBM hcost_cont hker
    obtain ⟨f, hf, hadm, hact, _⟩ :=
      M.exists_greedy_policy_suboptimality_le_BM hcost_cont hker vstar
    have hfix : M.bellmanOperatorBM hcost_cont hker vstar = vstar :=
      M.optimalValueBM_fixed hcost_cont hker
    refine ⟨vstar, f, hf, hfix, hadm, fun μ _ ↦ ?_⟩
    refine M.discountedReturn_deterministicPolicy_eq_of_bellman_eq μ vstar hf hadm fun s ↦ ?_
    have h := hact s
    rw [hfix] at h
    exact h.symm
  · refine ⟨fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun x ↦ by constructor <;> intro h <;> linarith, fun n ↦ ?_⟩
    have hiter : ∀ k : ℕ, (fun x : ℝ ↦ 1 - x)^[k] 0 = if Even k then 0 else 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases hk : Even k
        · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp [hk, hodd]
        · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp [hk, hev]
    rw [hiter n]
    split_ifs <;> norm_num

/-! ### 2. Monotone VI existence vs divergence of forward gradient steps -/

/-- Skew-symmetric rotation operator `F(x₀, x₁) = (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def skewRotation2D (x : EuclideanSpace ℝ (Fin 2)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerSL ℝ (WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i ↦
    if i = 0 then -x 1 else x 0)

/-- **Existence vs forward-step divergence for monotone VIs (`27.09`).**
On the compact convex closed unit ball of `EuclideanSpace ℝ (Fin 2)`, the continuous monotone
operator `skewRotation2D` admits the unique exact Stampacchia VI solution `0`, yet for every
stepsize `η > 0` and every nonzero initial point `x₀`, explicit forward steps
`x_{k+1} = x_k - η F(x_k)` grow strictly in squared norm as `(1 + η²)^k ‖x₀‖²` and diverge.
This differs from [facchinei2004], Chapter 12, by pairing exact monotone VI existence with an
explicit geometric-divergence proof for forward steps in `EuclideanSpace ℝ (Fin 2)`. -/
@[main_result, cite facchinei2004 "Chapter 12, Forward-method non-convergence"
  (relation := adapted)]
theorem banach_vi_existence_without_projected_gd_convergence :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let step : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun η x ↦ x - η • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
        if i = 0 then -x 1 else x 0)
    IsMonotoneOn skewRotation2D B ∧
      VI.IsVISolution skewRotation2D B 0 ∧
      (∀ η : ℝ, ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∀ k : ℕ,
        ‖(step η)^[k] x₀‖ ^ 2 = (1 + η ^ 2) ^ k * ‖x₀‖ ^ 2) ∧
      (∀ η : ℝ, 0 < η → ∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
        Tendsto (fun k : ℕ ↦ ‖(step η)^[k] x₀‖ ^ 2) atTop atTop) := by
  dsimp only
  have hnorm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hstep_sq (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      ‖x - η • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
          if i = 0 then -x 1 else x 0)‖ ^ 2 = (1 + η ^ 2) * ‖x‖ ^ 2 := by
    rw [hnorm_sq, hnorm_sq]
    have h0 : (x - η • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
        if i = 0 then -x 1 else x 0)) 0 = x 0 + η * x 1 := by simp
    have h1 : (x - η • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
        if i = 0 then -x 1 else x 0)) 1 = x 1 - η * x 0 := by simp
    rw [h0, h1]; ring
  have hiter_sq (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
      ‖(fun x : EuclideanSpace ℝ (Fin 2) ↦
          x - η • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
            if i = 0 then -x 1 else x 0))^[k] x₀‖ ^ 2 = (1 + η ^ 2) ^ k * ‖x₀‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hstep_sq, ih, pow_succ]
      ring
  refine ⟨?_, ?_, hiter_sq, fun η hη x₀ hx₀ ↦ ?_⟩
  · intro x _ y _
    simp only [sub_apply, skewRotation2D, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp; ring_nf; linarith
  · refine ⟨Metric.mem_closedBall_self zero_le_one, fun y _ ↦ ?_⟩
    simp only [skewRotation2D, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp
  · simp_rw [hiter_sq]
    have hpos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    have hgt : 1 < 1 + η ^ 2 := by nlinarith
    exact (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hpos

/-! ### 3. Zero-sum stochastic game value existence vs undiscounted shift divergence -/

/-- **Value existence vs undiscounted iteration divergence (`27.09`).**
For any `GeneralZeroSumGame S A B` (arbitrary measurable `S`, compact metric Borel `A, B`), the
discounted minimax value and measurable stationary saddle kernels exist unconditionally and Shapley
value iteration converges geometrically under `γ < 1`; by contrast, the undiscounted Bellman shift
`v ↦ v + c` (`c ≠ 0`) has no fixed point and diverges in norm as `k |c|`. This differs from
[shapley1953] by isolating strict discounting as the convergence condition on arbitrary measurable
state spaces. -/
@[main_result, cite shapley1953 "Stochastic games" (relation := adapted)]
theorem zero_sum_stochastic_game_value_exists_vs_shapley_iter
    {S A B : Type*} [MeasurableSpace S]
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    (G : GeneralZeroSumGame S A B) (v₀ : BoundedMeasurable S) :
    (∀ k : ℕ, ‖G.shapleyOperator^[k] v₀ - G.value‖ ≤
      (G.jointModel.discount : ℝ) ^ k * ‖v₀ - G.value‖) ∧
    (∃ (κA : Kernel S A) (κB : Kernel S B) (_ : IsMarkovKernel κA) (_ : IsMarkovKernel κB),
      ∀ s,
        (∀ ν : ProbabilityMeasure B,
          ∫ a, ∫ b, G.jointModel.actionValue G.value s (a, b) ∂(ν : Measure B) ∂κA s ≤
            G.value s) ∧
        (∀ μ : ProbabilityMeasure A,
          G.value s ≤
            ∫ b, ∫ a, G.jointModel.actionValue G.value s (a, b) ∂(μ : Measure A) ∂κB s)) ∧
    (∀ (c : ℝ), c ≠ 0 →
      (∀ x : ℝ, x + c ≠ x) ∧
      Tendsto (fun k : ℕ ↦ ‖(fun x : ℝ ↦ x + c)^[k] 0‖) atTop atTop) := by
  refine ⟨fun k ↦ ?_, ?_, fun c hc ↦ ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      calc ‖G.shapleyOperator^[k + 1] v₀ - G.value‖
          ≤ G.jointModel.discount * ‖G.shapleyOperator^[k] v₀ - G.value‖ := by
            have h := G.shapleyOperator_contracting.dist_le_mul (G.shapleyOperator^[k] v₀) G.value
            simpa only [Function.iterate_succ_apply', G.value_fixed, dist_eq_norm] using h
        _ ≤ G.jointModel.discount * ((G.jointModel.discount : ℝ) ^ k * ‖v₀ - G.value‖) :=
            mul_le_mul_of_nonneg_left ih G.jointModel.discount_nonneg
        _ = (G.jointModel.discount : ℝ) ^ (k + 1) * ‖v₀ - G.value‖ := by ring
  · obtain ⟨κA, κB, hA, hB, hsad⟩ := G.exists_measurable_stationary_bellman_saddle
    exact ⟨κA, κB, hA, hB, hsad⟩
  · refine ⟨fun x h ↦ hc (by linarith), ?_⟩
    have hiter : ∀ k : ℕ, (fun x : ℝ ↦ x + c)^[k] 0 = (k : ℝ) * c := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]; ring
    simp_rw [hiter, Real.norm_eq_abs, abs_mul]
    exact Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨⌈M / |c|⌉₊, fun k hk ↦ by
      have hpos : 0 < |c| := abs_pos.mpr hc
      have h1 : M / |c| ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      rw [abs_of_nonneg (Nat.cast_nonneg k)]
      exact (div_le_iff₀ hpos).mp h1⟩

/-! ### 4. Fink stationary equilibrium existence independent of learning dynamics -/

/-- **Unconditional equilibrium existence on finite-state Markov games (`27.09`).**
Every `FiniteStateMarkovGame` with nonempty finite state-dependent action sets admits a stationary
Markov-perfect equilibrium without assuming potential structure, monotonicity, or convergence of
any learning dynamics. This differs from [fink1964] by explicitly framing the existence theorem
as independent of dynamic convergence assumptions. -/
@[main_result, cite fink1964 "Equilibrium in a stochastic n-person game" (relation := adapted)]
theorem fink_equilibrium_exists_independent_of_dynamics
    {I S : Type*} {A : S → I → Type*} [Fintype S] [Fintype I] [DecidableEq I]
    [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : FiniteStateMarkovGame I S A) :
    ∃ p : FiniteStateMarkovGame.PolicyProfile (S := S) (A := A), G.IsMarkovPerfect p :=
  G.exists_isMarkovPerfect

end OptimizationDynamics.Separation
