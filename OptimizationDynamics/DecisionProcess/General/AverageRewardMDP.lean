/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.Bellman
import OptimizationDynamics.DecisionProcess.General.LinearProgramming

/-!
# Average-reward Markov decision processes on general measurable state spaces (`14.11`)

Defines the general measurable-state average-reward MDP interface `AverageRewardMDP S A` (with no
discount factor required, plus the forgetful bridge `GeneralMDP.toAverageRewardMDP`), long-run
average cost `avgCostLimInf` / `avgCostLimSup` computed from the full-history Ionescu–Tulcea
trajectory measure, and the average-cost optimality equation (ACOE):
`g + h(s) = inf_{a ∈ Γ(s)} [c(s, a) + ∫ h(s') dP(s' | s, a)]`.

Main results:
- `average_reward_verification_le`: any bounded measurable ACOE subsolution `(g, h)` lower-bounds
  `avgCostLimInf π μ` for **every** admissible full-history randomized policy `π` and every initial
  probability measure `μ` (`[puterman1994]`).
- `average_reward_stationary_optimal`: given an ACOE solution `(g, h)` under Carathéodory cost and
  setwise continuity on arbitrary measurable `S` and Polish Borel `A`, measurable Berge selection
  extracts a deterministic stationary policy `f*` attaining exact long-run average cost `g` and
  beating every admissible full-history randomized policy simultaneously.
- `span_contraction_of_minorization`: under a uniform one-step Doeblin minorization
  `α • ν ≤ P(s, a)` (`0 < α ≤ 1`), the relative Bellman optimality operator contracts the span
  seminorm `spanNorm v = sSup v - sInf v` by `1 - α`.
- `exists_acoe_solution_of_minorization`: unconditional existence of a bounded measurable ACOE
  solution `(g, h)` (with unique gain `g`) and optimal stationary policy under uniform Doeblin
  minorization.
- `vanishing_discount_gain_convergence`: Abelian/Tauberian convergence
  `|(1 - γ) * V_γ(s) - g| ≤ (1 - γ) * ‖h‖` uniformly over all states `s` as `γ → 1⁻` whenever
  `(g, h)` solves the ACOE (`[puterman1994]`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics

/-- A general average-reward Markov decision process on a measurable state space `S` and
topological measurable action space `A`, with nonempty compact Effros-measurable admissible
action correspondence and bounded jointly measurable stage cost (no discount factor required). -/
structure AverageRewardMDP (S A : Type*) [MeasurableSpace S] [TopologicalSpace A]
    [MeasurableSpace A] extends ControlledMarkovProcess S A where
  /-- State-dependent admissible action set `Γ(s)`. -/
  admissible : S → Set A
  /-- Every state has at least one admissible action. -/
  nonempty_admissible : ∀ s, (admissible s).Nonempty
  /-- Every admissible action fiber is compact. -/
  isCompact_admissible : ∀ s, IsCompact (admissible s)
  /-- The admissible action correspondence is Effros measurable. -/
  isEffrosMeasurable_admissible : Correspondence.IsEffrosMeasurable admissible
  /-- One-step cost function `c(s, a)`. -/
  cost : S → A → ℝ
  /-- Joint measurability of the cost in `(s, a)`. -/
  measurable_cost : Measurable (Function.uncurry cost)
  /-- Uniform boundedness of the cost function. -/
  bounded_cost : ∃ C : ℝ, ∀ s a, |cost s a| ≤ C

/-- Forget the discount factor of a `GeneralMDP` to obtain its underlying `AverageRewardMDP`. -/
def GeneralMDP.toAverageRewardMDP {S A : Type*} [MeasurableSpace S] [TopologicalSpace A]
    [MeasurableSpace A] (M : GeneralMDP S A) : AverageRewardMDP S A where
  toControlledMarkovProcess := M.toControlledMarkovProcess
  admissible := M.admissible
  nonempty_admissible := M.nonempty_admissible
  isCompact_admissible := M.isCompact_admissible
  isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
  cost := M.cost
  measurable_cost := M.measurable_cost
  bounded_cost := M.bounded_cost

namespace AverageRewardMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : AverageRewardMDP S A)

/-- Nonnegative uniform cost bound extracted from `M.bounded_cost`. -/
noncomputable def costBound : ℝ := max M.bounded_cost.choose 0

theorem costBound_nonneg : 0 ≤ M.costBound := le_max_right _ _

theorem abs_cost_le_costBound (s : S) (a : A) : |M.cost s a| ≤ M.costBound :=
  (M.bounded_cost.choose_spec s a).trans (le_max_left _ _)

/-- A full-history randomized policy is admissible if every action kernel puts mass `1` on
`M.admissible s`. -/
def IsAdmissiblePolicy (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A)) :
    Prop :=
  (∀ s, π.initial s (M.admissible s) = 1) ∧
    ∀ n h s, π.continuation n (h, s) (M.admissible s) = 1

/-- Embed a `GeneralMDP` with a chosen discount `γ ∈ [0, 1)` on the same data. -/
def withDiscount (γ : NNReal) (hγ : γ < 1) : GeneralMDP S A where
  toControlledMarkovProcess := M.toControlledMarkovProcess
  admissible := M.admissible
  nonempty_admissible := M.nonempty_admissible
  isCompact_admissible := M.isCompact_admissible
  isEffrosMeasurable_admissible := M.isEffrosMeasurable_admissible
  cost := M.cost
  measurable_cost := M.measurable_cost
  bounded_cost := M.bounded_cost
  discount := γ
  discount_lt_one := hγ

/-- Setwise continuity of the transition kernel in the action variable. -/
def SetwiseContinuousInAction : Prop :=
  ∀ (v : BoundedMeasurable S) (s : S), Continuous (fun a ↦ ∫ s', v s' ∂M.transition (s, a))

section Trajectory

variable (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
  [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S)

/-- Expected stage-`n` cost under the full-history Ionescu–Tulcea trajectory measure. -/
noncomputable def stageCost (n : ℕ) : ℝ :=
  ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ

/-- Cesàro average cost over the first `T` stages (`T ≥ 1`). -/
noncomputable def cesaroCost (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, M.stageCost π μ n

/-- Long-run `liminf` average cost of a full-history randomized policy `π` from initial law `μ`. -/
noncomputable def avgCostLimInf : ℝ :=
  liminf (M.cesaroCost π μ) atTop

/-- Long-run `limsup` average cost of a full-history randomized policy `π` from initial law `μ`. -/
noncomputable def avgCostLimSup : ℝ :=
  limsup (M.cesaroCost π μ) atTop

theorem abs_stageCost_le [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (n : ℕ) :
    |M.stageCost π μ n| ≤ M.costBound := by
  have hint : Integrable (fun ω : ℕ → S × A ↦ M.cost (ω n).1 (ω n).2)
      (M.stateActionTrajectoryMeasure π μ) :=
    Integrable.of_bound
      (M.measurable_cost.comp (measurable_pi_apply n)).aestronglyMeasurable M.costBound
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2)
  calc
    |M.stageCost π μ n|
        = ‖∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖M.cost (ω n).1 (ω n).2‖ ∂M.stateActionTrajectoryMeasure π μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, M.costBound ∂M.stateActionTrajectoryMeasure π μ :=
      integral_mono hint.norm (integrable_const _) fun ω ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2
    _ = M.costBound := by simp

theorem abs_cesaroCost_le [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (T : ℕ) :
    |M.cesaroCost π μ T| ≤ M.costBound := by
  by_cases hT : T = 0
  · simp [cesaroCost, hT, M.costBound_nonneg]
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    dsimp only [cesaroCost]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hTpos.le)]
    calc
      (T : ℝ)⁻¹ * |∑ n ∈ Finset.range T, M.stageCost π μ n|
          ≤ (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, |M.stageCost π μ n| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hTpos.le)
      _ ≤ (T : ℝ)⁻¹ * ∑ _n ∈ Finset.range T, M.costBound :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ M.abs_stageCost_le π μ n)
          (inv_nonneg.mpr hTpos.le)
      _ = M.costBound := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hTpos.ne']

theorem isBoundedUnder_cesaroCost [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] :
    IsBoundedUnder (· ≤ ·) atTop (M.cesaroCost π μ) ∧
      IsBoundedUnder (· ≥ ·) atTop (M.cesaroCost π μ) :=
  ⟨⟨M.costBound, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
      (abs_le.mp (M.abs_cesaroCost_le π μ n)).2)⟩,
   ⟨-M.costBound, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
      (abs_le.mp (M.abs_cesaroCost_le π μ n)).1)⟩⟩

/-- Time-`n` state-action admissibility a.e. along the trajectory. -/
theorem ae_admissible_of_policy [BorelSpace A] [PolishSpace A]
    [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) (n : ℕ) :
    ∀ᵐ ω ∂M.stateActionTrajectoryMeasure π μ, (ω n).2 ∈ M.admissible (ω n).1 := by
  let M0 := M.withDiscount 0 (by norm_num)
  exact M0.ae_admissible_trajectoryMeasure π μ hπ n

/-- One-step Markov expectation identity along the trajectory measure for any bounded measurable
potential `h : BoundedMeasurable S`. -/
theorem integral_next_eq_transition [IsMarkovKernel π.initial] [IsProbabilityMeasure μ]
    (h : BoundedMeasurable S) (n : ℕ) :
    ∫ ω, h (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ =
      ∫ ω, (∫ s', h s' ∂M.transition (ω n)) ∂M.stateActionTrajectoryMeasure π μ := by
  let M0 := M.withDiscount 0 (by norm_num)
  have h1 : ∫ ω, h (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ =
      ∫ s', h s' ∂M0.stateMarginal π μ (n + 1) := by
    have hm : AEMeasurable (fun ω : ℕ → S × A ↦ (ω (n + 1)).1)
        (M.stateActionTrajectoryMeasure π μ) :=
      (measurable_fst.comp (measurable_pi_apply (n + 1))).aemeasurable
    exact (integral_map hm h.stronglyMeasurable.aestronglyMeasurable).symm
  have h2 : ∫ ω, (∫ s', h s' ∂M.transition (ω n)) ∂M.stateActionTrajectoryMeasure π μ =
      ∫ p, (∫ s', h s' ∂M.transition p) ∂M0.jointMarginal π μ n := by
    have hm : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
      ((h.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
    exact (integral_map (μ := M.stateActionTrajectoryMeasure π μ)
      (φ := fun ω : ℕ → S × A ↦ ω n) (measurable_pi_apply n).aemeasurable
      hm.aestronglyMeasurable).symm
  rw [h1, h2, M0.stateMarginal_succ π μ n]
  exact GeneralMDP.integral_bind_kernel M.transition (M0.jointMarginal π μ n) (h.integrable _)

end Trajectory

/-! ### Undiscounted action value, ACOE, and verification -/

/-- Undiscounted one-step Bellman action value `c(s, a) + ∫ h(s') dP(s' | s, a)`. -/
noncomputable def avgActionValue (h : S → ℝ) (s : S) (a : A) : ℝ :=
  M.cost s a + ∫ s', h s' ∂M.transition (s, a)

/-- Undiscounted Bellman optimality operator `T_0 h(s) = inf_{a ∈ Γ(s)} avgActionValue h s a`. -/
noncomputable def avgBellmanFun (h : S → ℝ) (s : S) : ℝ :=
  ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.avgActionValue h)) s

/-- Subsolution of the average-cost optimality equation (ACOE):
`g + h(s) ≤ c(s, a) + ∫ h(s') dP(s' | s, a)` for all `s` and `a ∈ M.admissible s`. -/
def IsACOESubsolution (g : ℝ) (h : BoundedMeasurable S) : Prop :=
  ∀ s, ∀ a ∈ M.admissible s, g + h s ≤ M.avgActionValue h s a

/-- Exact solution of the average-cost optimality equation (ACOE):
`g + h(s) = inf_{a ∈ Γ(s)} [c(s, a) + ∫ h(s') dP(s' | s, a)]` for every state `s`. -/
def IsACOESolution (g : ℝ) (h : BoundedMeasurable S) : Prop :=
  ∀ s, g + h s = M.avgBellmanFun h s

/-- **Average-reward Bellman verification inequality (`14.11`, `[puterman1994]`).**
On any measurable state space `S` and Hausdorff action space `A`, if `(g, h)` is a bounded
measurable ACOE subsolution, then **every** admissible full-history randomized policy `π` and
every initial probability measure `μ` satisfy `g ≤ M.avgCostLimInf π μ`.

This differs from `[puterman1994]` by proving the bound directly from the full-history
Ionescu–Tulcea trajectory measure on arbitrary measurable state spaces. -/
@[main_result,
  cite puterman1994 "Theorem 8.4.1 (Average-cost optimality inequality)" (relation := adapted)]
theorem average_reward_verification_le [BorelSpace A] [PolishSpace A]
    {g : ℝ} {h : BoundedMeasurable S} (hsub : M.IsACOESubsolution g h)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) :
    g ≤ M.avgCostLimInf π μ := by
  let P := M.stateActionTrajectoryMeasure π μ
  have hint_h (n : ℕ) : Integrable (fun ω : ℕ → S × A ↦ h (ω n).1) P :=
    Integrable.of_bound
      (h.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable ‖h‖
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω n).1)
  have hint_c (n : ℕ) : Integrable (fun ω : ℕ → S × A ↦ M.cost (ω n).1 (ω n).2) P :=
    Integrable.of_bound
      (M.measurable_cost.comp (measurable_pi_apply n)).aestronglyMeasurable M.costBound
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2)
  have hq_m : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
    ((h.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hint_q (n : ℕ) : Integrable (fun ω : ℕ → S × A ↦ ∫ s', h s' ∂M.transition (ω n)) P :=
    Integrable.of_bound (hq_m.comp (measurable_pi_apply n)).aestronglyMeasurable ‖h‖
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using h.abs_integral_le_norm (M.transition (ω n)))
  have hstep (n : ℕ) :
      g + ∫ ω, h (ω n).1 ∂P ≤ M.stageCost π μ n + ∫ ω, h (ω (n + 1)).1 ∂P := by
    have hae := M.ae_admissible_of_policy π μ hπ n
    have hpt : ∀ᵐ ω ∂P, g + h (ω n).1 ≤
        M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n) := by
      filter_upwards [hae] with ω hω
      exact hsub (ω n).1 (ω n).2 hω
    have hi := integral_mono_ae ((integrable_const g).add (hint_h n)) ((hint_c n).add (hint_q n))
      hpt
    have hL : ∫ ω, (g + h (ω n).1) ∂P = g + ∫ ω, h (ω n).1 ∂P := by
      rw [integral_add (integrable_const g) (hint_h n), integral_const]; simp
    have hR : ∫ ω, (M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n)) ∂P =
        M.stageCost π μ n + ∫ ω, h (ω (n + 1)).1 ∂P := by
      rw [integral_add (hint_c n) (hint_q n)]
      exact congrArg (M.stageCost π μ n + ·) (M.integral_next_eq_transition π μ h n).symm
    exact hL.symm.le.trans (hi.trans_eq hR)
  have hces (T : ℕ) (hT : 0 < T) :
      g - 2 * ‖h‖ / (T : ℝ) ≤ M.cesaroCost π μ T := by
    have htele (k : ℕ) : (k : ℝ) * g + ∫ ω, h (ω 0).1 ∂P ≤
        (∑ n ∈ Finset.range k, M.stageCost π μ n) + ∫ ω, h (ω k).1 ∂P := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk := hstep k
        rw [Nat.cast_succ, Finset.sum_range_succ]
        linarith
    have hteleT := htele T
    have hbd0 : |∫ ω, h (ω 0).1 ∂P| ≤ ‖h‖ := by
      calc |∫ ω, h (ω 0).1 ∂P|
          = ‖∫ ω, h (ω 0).1 ∂P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖h (ω 0).1‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, ‖h‖ ∂P := integral_mono (hint_h 0).norm (integrable_const _) fun ω ↦ by
            simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω 0).1
        _ = ‖h‖ := by simp
    have hbdT : |∫ ω, h (ω T).1 ∂P| ≤ ‖h‖ := by
      calc |∫ ω, h (ω T).1 ∂P|
          = ‖∫ ω, h (ω T).1 ∂P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖h (ω T).1‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, ‖h‖ ∂P := integral_mono (hint_h T).norm (integrable_const _) fun ω ↦ by
            simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω T).1
        _ = ‖h‖ := by simp
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsum : (T : ℝ) * g - 2 * ‖h‖ ≤ ∑ n ∈ Finset.range T, M.stageCost π μ n := by
      linarith [(abs_le.mp hbd0).1, (abs_le.mp hbdT).2, hteleT]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
    dsimp only [cesaroCost]
    have hlhs : (T : ℝ)⁻¹ * ((T : ℝ) * g - 2 * ‖h‖) = g - 2 * ‖h‖ / (T : ℝ) := by
      field_simp [hTpos.ne']
    linarith [hmul, hlhs]
  have htend : Tendsto (fun T : ℕ ↦ g - 2 * ‖h‖ / (T : ℝ)) atTop (𝓝 g) := by
    have hdiv : Tendsto (fun T : ℕ ↦ 2 * ‖h‖ / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  calc
    g = liminf (fun T : ℕ ↦ g - 2 * ‖h‖ / (T : ℝ)) atTop := htend.liminf_eq.symm
    _ ≤ liminf (M.cesaroCost π μ) atTop :=
      liminf_le_liminf
        (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ hces T hT⟩)
        htend.isBoundedUnder_ge
        (M.isBoundedUnder_cesaroCost π μ).1.isCoboundedUnder_ge

/-- Helper: exact average cost of a deterministic stationary policy satisfying the Poisson
equation `g + h s = avgActionValue h s (f s)`. -/
theorem avgCost_deterministic_eq_of_poisson [BorelSpace A] [PolishSpace A]
    {g : ℝ} {h : BoundedMeasurable S} {f : S → A} (hf : Measurable f)
    (_hmem : ∀ s, f s ∈ M.admissible s)
    (hpois : ∀ s, g + h s = M.avgActionValue h s (f s))
    (μ : Measure S) [IsProbabilityMeasure μ] :
    let π := GeneralMDP.deterministicPolicy f hf
    Tendsto (M.cesaroCost π μ) atTop (𝓝 g) ∧
      M.avgCostLimInf π μ = g ∧ M.avgCostLimSup π μ = g := by
  intro π
  let P := M.stateActionTrajectoryMeasure π μ
  let M0 := M.withDiscount 0 (by norm_num)
  have hint_h (n : ℕ) : Integrable (fun ω : ℕ → S × A ↦ h (ω n).1) P :=
    Integrable.of_bound
      (h.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable ‖h‖
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω n).1)
  have hint_c (n : ℕ) : Integrable (fun ω : ℕ → S × A ↦ M.cost (ω n).1 (ω n).2) P :=
    Integrable.of_bound
      (M.measurable_cost.comp (measurable_pi_apply n)).aestronglyMeasurable M.costBound
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2)
  have hq_m : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
    ((h.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hint_q (n : ℕ) : Integrable (fun ω : ℕ → S × A ↦ ∫ s', h s' ∂M.transition (ω n)) P :=
    Integrable.of_bound (hq_m.comp (measurable_pi_apply n)).aestronglyMeasurable ‖h‖
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using h.abs_integral_le_norm (M.transition (ω n)))
  have hact_eq (n : ℕ) : ∀ᵐ ω ∂P, (ω n).2 = f (ω n).1 := by
    have hlaw : M0.jointMarginal π μ n =
        M0.stateMarginal π μ n ⊗ₘ Kernel.deterministic f hf :=
      M0.jointMarginal_stationary_eq_compProd μ (Kernel.deterministic f hf) n
    have hmeas_set : MeasurableSet {p : S × A | p.2 = f p.1} :=
      measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
    have hprob : M0.jointMarginal π μ n {p : S × A | p.2 = f p.1} = 1 := by
      rw [hlaw, Measure.compProd_apply hmeas_set]
      have hsec (s : S) : Kernel.deterministic f hf s (Prod.mk s ⁻¹' {p : S × A | p.2 = f p.1}) =
          1 := by
        rw [Kernel.deterministic_apply]
        have hm' : MeasurableSet (Prod.mk s ⁻¹' {p : S × A | p.2 = f p.1}) :=
          (measurable_prodMk_left hmeas_set)
        rw [Measure.dirac_apply' _ hm']
        exact Set.indicator_of_mem (show f s = f s from rfl) (fun _ ↦ (1 : ℝ≥0∞))
      simp_rw [hsec]; simp
    have hcomp : P {ω : ℕ → S × A | (ω n).2 ≠ f (ω n).1} = 0 := by
      have hm : P ((fun ω ↦ ω n) ⁻¹' {p : S × A | p.2 = f p.1}ᶜ) =
          (M0.jointMarginal π μ n) {p : S × A | p.2 = f p.1}ᶜ := by
        rw [GeneralMDP.jointMarginal, Measure.map_apply (measurable_pi_apply n) hmeas_set.compl]
        rfl
      have hset : {ω : ℕ → S × A | (ω n).2 ≠ f (ω n).1} =
          (fun ω ↦ ω n) ⁻¹' {p : S × A | p.2 = f p.1}ᶜ := rfl
      rw [hset, hm, measure_compl hmeas_set (measure_ne_top _ _),
        show (M0.jointMarginal π μ n) Set.univ = 1 from measure_univ, hprob, tsub_self]
    exact ae_iff.mpr (by simpa only [Classical.not_not] using hcomp)
  have hstep (n : ℕ) :
      g + ∫ ω, h (ω n).1 ∂P = M.stageCost π μ n + ∫ ω, h (ω (n + 1)).1 ∂P := by
    have hpt : ∀ᵐ ω ∂P, g + h (ω n).1 =
        M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n) := by
      filter_upwards [hact_eq n] with ω hω
      have h1 := hpois (ω n).1
      simpa only [avgActionValue, ← hω] using h1
    have hi := integral_congr_ae hpt
    have hL : ∫ ω, (g + h (ω n).1) ∂P = g + ∫ ω, h (ω n).1 ∂P := by
      rw [integral_add (integrable_const g) (hint_h n), integral_const]; simp
    have hR : ∫ ω, (M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n)) ∂P =
        M.stageCost π μ n + ∫ ω, h (ω (n + 1)).1 ∂P := by
      rw [integral_add (hint_c n) (hint_q n)]
      exact congrArg (M.stageCost π μ n + ·) (M.integral_next_eq_transition π μ h n).symm
    exact hL.symm.trans (hi.trans hR)
  have htele (T : ℕ) :
      (T : ℝ) * g + ∫ ω, h (ω 0).1 ∂P =
        (∑ n ∈ Finset.range T, M.stageCost π μ n) + ∫ ω, h (ω T).1 ∂P := by
    induction T with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      rw [Nat.cast_succ, Finset.sum_range_succ]
      linarith
  have htend : Tendsto (M.cesaroCost π μ) atTop (𝓝 g) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' (a := fun T : ℕ ↦ 2 * ‖h‖ / (T : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hbd (k : ℕ) : |∫ ω, h (ω k).1 ∂P| ≤ ‖h‖ := by
      calc |∫ ω, h (ω k).1 ∂P|
          = ‖∫ ω, h (ω k).1 ∂P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖h (ω k).1‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, ‖h‖ ∂P := integral_mono (hint_h k).norm (integrable_const _) fun ω ↦ by
            simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω k).1
        _ = ‖h‖ := by simp
    have hdiff : M.cesaroCost π μ T - g =
        ((∫ ω, h (ω 0).1 ∂P) - ∫ ω, h (ω T).1 ∂P) / (T : ℝ) := by
      dsimp only [cesaroCost]
      have hsum : ∑ n ∈ Finset.range T, M.stageCost π μ n =
          (T : ℝ) * g + ∫ ω, h (ω 0).1 ∂P - ∫ ω, h (ω T).1 ∂P := by linarith [htele T]
      rw [hsum]; field_simp [hTpos.ne']; ring
    rw [norm_norm, Real.norm_eq_abs, hdiff, abs_div,
      show |(T : ℝ)| = (T : ℝ) from abs_of_pos hTpos]
    refine div_le_div_of_nonneg_right ?_ hTpos.le
    calc |(∫ ω, h (ω 0).1 ∂P) - ∫ ω, h (ω T).1 ∂P|
        ≤ |∫ ω, h (ω 0).1 ∂P| + |∫ ω, h (ω T).1 ∂P| := abs_sub _ _
      _ ≤ ‖h‖ + ‖h‖ := add_le_add (hbd 0) (hbd T)
      _ = 2 * ‖h‖ := by ring
  exact ⟨htend, htend.liminf_eq, htend.limsup_eq⟩

/-! ### Stationary optimality from ACOE via measurable Berge selection -/

/-- **Optimal deterministic stationary policy from ACOE on general measurable spaces (`14.11`,
`[puterman1994]`).**
Given a bounded measurable ACOE solution `(g, h)` under Carathéodory cost and setwise continuity
on an arbitrary measurable state space `S` and Polish Borel action space `A`, measurable Berge
selection constructs a deterministic stationary policy `f*` attaining exact long-run average cost
`g` for every initial law `μ` and beating every admissible full-history randomized policy.

This differs from `[puterman1994]` by constructing the selector directly from Castaing
representations and Kuratowski–Ryll-Nardzewski on arbitrary measurable state spaces. -/
@[main_result,
  cite puterman1994 "Theorem 8.4.3 (ACOE stationary optimal policy)" (relation := adapted)]
theorem average_reward_stationary_optimal [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {g : ℝ} {h : BoundedMeasurable S} (hsol : M.IsACOESolution g h) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, g + h s = M.avgActionValue h s (f s)) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        Tendsto (M.cesaroCost (GeneralMDP.deterministicPolicy f hf) μ) atTop (𝓝 g)) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure S) [IsProbabilityMeasure μ],
        M.IsAdmissiblePolicy π →
        M.avgCostLimSup (GeneralMDP.deterministicPolicy f hf) μ ≤ M.avgCostLimInf π μ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hQ_m (a : A) : Measurable (fun s ↦ M.avgActionValue h s a) :=
    (M.measurable_cost.comp (measurable_id.prodMk measurable_const)).add
      (((h.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp (measurable_id.prodMk measurable_const))
  have hQ_c (s : S) : Continuous (M.avgActionValue h s) :=
    (hcost_cont s).add (hker h s)
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible hQ_m hQ_c
  have hmem : ∀ s, f s ∈ M.admissible s := fun s ↦ (hmin s).1
  have hpois : ∀ s, g + h s = M.avgActionValue h s (f s) := fun s ↦
    (hsol s).trans (hmin s).2.symm
  have hsub : M.IsACOESubsolution g h := by
    intro s a ha
    rw [hsol s]
    exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
      (hQ_c s).continuousOn).bddBelow ⟨a, ha, rfl⟩
  refine ⟨f, hf, hmem, hpois, fun μ _ ↦ (M.avgCost_deterministic_eq_of_poisson hf hmem hpois μ).1,
    fun π _ _ μ _ hπ ↦ ?_⟩
  rw [(M.avgCost_deterministic_eq_of_poisson hf hmem hpois μ).2.2]
  exact M.average_reward_verification_le hsub π μ hπ

/-! ### Span-seminorm contraction under Doeblin minorization & vanishing discount -/

/-- Span seminorm `spanNorm v = ⨆ s, v s - ⨅ s, v s` of a bounded measurable function. -/
noncomputable def spanNorm (v : BoundedMeasurable S) : ℝ :=
  (⨆ s, v s) - ⨅ s, v s

theorem spanNorm_nonneg [Nonempty S] (v : BoundedMeasurable S) : 0 ≤ spanNorm v := by
  have hbddA : BddAbove (Set.range v) :=
    ⟨‖v‖, by rintro _ ⟨s, rfl⟩; exact (le_abs_self _).trans (v.abs_apply_le_norm s)⟩
  have hbddB : BddBelow (Set.range v) :=
    ⟨-‖v‖, by rintro _ ⟨s, rfl⟩; exact (abs_le.mp (v.abs_apply_le_norm s)).1⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact sub_nonneg.mpr ((ciInf_le hbddB s₀).trans (le_ciSup hbddA s₀))

theorem sub_le_spanNorm (v : BoundedMeasurable S) (s₁ s₂ : S) :
    v s₁ - v s₂ ≤ spanNorm v := by
  have hbddA : BddAbove (Set.range v) :=
    ⟨‖v‖, by rintro _ ⟨s, rfl⟩; exact (le_abs_self _).trans (v.abs_apply_le_norm s)⟩
  have hbddB : BddBelow (Set.range v) :=
    ⟨-‖v‖, by rintro _ ⟨s, rfl⟩; exact (abs_le.mp (v.abs_apply_le_norm s)).1⟩
  exact sub_le_sub (le_ciSup hbddA s₁) (ciInf_le hbddB s₂)

/-- Uniform one-step Doeblin minorization: there exists `α ∈ (0, 1]` and a probability measure `ν`
such that `α • ν ≤ M.transition (s, a)` for all `(s, a)`. -/
def HasDoeblinMinorization (α : ℝ) (ν : Measure S) : Prop :=
  0 < α ∧ α ≤ 1 ∧ IsProbabilityMeasure ν ∧
    ∀ s a, ENNReal.ofReal α • ν ≤ M.transition (s, a)

/-- Undiscounted Bellman operator on `BoundedMeasurable S`. -/
noncomputable def avgBellmanOperatorBM [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun := M.avgBellmanFun v
  measurable_toFun := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    exact ParametricOptimization.measurable_minimumValue M.isCompact_admissible
      M.nonempty_admissible M.isEffrosMeasurable_admissible
      (fun a ↦ (M.measurable_cost.comp (measurable_id.prodMk measurable_const)).add
        (((v.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp (measurable_id.prodMk measurable_const)))
      (fun s ↦ (hcost_cont s).add (hker v s))
  exists_bound := by
    refine ⟨M.costBound + ‖v‖, fun s ↦ ?_⟩
    have hc : Continuous (M.avgActionValue v s) := (hcost_cont s).add (hker v s)
    have hbd (a : A) : |M.avgActionValue v s a| ≤ M.costBound + ‖v‖ :=
      (abs_add_le _ _).trans (add_le_add (M.abs_cost_le_costBound s a)
        (v.abs_integral_le_norm (M.transition (s, a))))
    rw [abs_le]
    refine ⟨le_csInf ((M.nonempty_admissible s).image _) ?_, ?_⟩
    · rintro _ ⟨a, _, rfl⟩; exact (abs_le.mp (hbd a)).1
    · obtain ⟨a, ha⟩ := M.nonempty_admissible s
      exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc.continuousOn).bddBelow
        ⟨a, ha, rfl⟩).trans (abs_le.mp (hbd a)).2

/-- **Span-seminorm contraction under uniform Doeblin minorization (`14.11`, `[puterman1994]`).**
If `α • ν ≤ M.transition (s, a)` for all `(s, a)` with `0 < α ≤ 1`, then the undiscounted Bellman
operator `T_0` satisfies `spanNorm (T_0 v - T_0 w) ≤ (1 - α) * spanNorm (v - w)`.

This differs from `[puterman1994]` by proving the contraction on arbitrary measurable state spaces
via the residual probability kernel `(P(s, a) - α ν) / (1 - α)`. -/
@[main_result,
  cite puterman1994 "Theorem 8.5.2 (Span contraction under minorization)" (relation := adapted)]
theorem span_contraction_of_minorization [Nonempty S] [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {α : ℝ} {ν : Measure S} (hmin : M.HasDoeblinMinorization α ν)
    (v w : BoundedMeasurable S) :
    let T₀ := M.avgBellmanOperatorBM hcost_cont hker
    spanNorm (T₀ v - T₀ w) ≤ (1 - α) * spanNorm (v - w) := by
  intro T₀
  obtain ⟨hα_pos, hα_le, hν_prob, hle_ker⟩ := hmin
  have hQ_sub (s : S) (a : A) :
      ∫ s', (v - w) s' ∂M.transition (s, a) - α * ∫ s', (v - w) s' ∂ν ≤
        (1 - α) * (⨆ s', (v - w) s') ∧
      (1 - α) * (⨅ s', (v - w) s') ≤
        ∫ s', (v - w) s' ∂M.transition (s, a) - α * ∫ s', (v - w) s' ∂ν := by
    let u := v - w
    have hbddA : BddAbove (Set.range u) :=
      ⟨‖u‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (u.abs_apply_le_norm x)⟩
    have hbddB : BddBelow (Set.range u) :=
      ⟨-‖u‖, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (u.abs_apply_le_norm x)).1⟩
    have hP_pos (g : BoundedMeasurable S) (hg : ∀ x, 0 ≤ g x) :
        α * ∫ x, g x ∂ν ≤ ∫ x, g x ∂M.transition (s, a) := by
      have h1 : ∫ x, g x ∂(ENNReal.ofReal α • ν) ≤ ∫ x, g x ∂M.transition (s, a) :=
        integral_mono_measure (hle_ker s a) (Eventually.of_forall hg) (g.integrable _)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hα_pos.le, smul_eq_mul] at h1
      exact h1
    constructor
    · let g : BoundedMeasurable S := BoundedMeasurable.const S (⨆ x, u x) - u
      have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (le_ciSup hbddA x)
      have h1 := hP_pos g hg_nn
      have hlg : ∫ x, g x ∂ν = (⨆ x, u x) - ∫ x, u x ∂ν := by
        change ∫ x, ((⨆ x, u x) - u x) ∂ν = _
        rw [integral_sub (integrable_const _) (u.integrable _)]; simp
      have hrg : ∫ x, g x ∂M.transition (s, a) = (⨆ x, u x) - ∫ x, u x ∂M.transition (s, a) := by
        change ∫ x, ((⨆ x, u x) - u x) ∂M.transition (s, a) = _
        rw [integral_sub (integrable_const _) (u.integrable _)]; simp
      rw [hlg, hrg] at h1; linarith
    · let g : BoundedMeasurable S := u - BoundedMeasurable.const S (⨅ x, u x)
      have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (ciInf_le hbddB x)
      have h1 := hP_pos g hg_nn
      have hlg : ∫ x, g x ∂ν = (∫ x, u x ∂ν) - ⨅ x, u x := by
        change ∫ x, (u x - ⨅ x, u x) ∂ν = _
        rw [integral_sub (u.integrable _) (integrable_const _)]; simp
      have hrg : ∫ x, g x ∂M.transition (s, a) = (∫ x, u x ∂M.transition (s, a)) - ⨅ x, u x := by
        change ∫ x, (u x - ⨅ x, u x) ∂M.transition (s, a) = _
        rw [integral_sub (u.integrable _) (integrable_const _)]; simp
      rw [hlg, hrg] at h1; linarith
  have hpt (s : S) :
      α * (∫ s', (v - w) s' ∂ν) + (1 - α) * (⨅ s', (v - w) s') ≤ T₀ v s - T₀ w s ∧
      T₀ v s - T₀ w s ≤ α * (∫ s', (v - w) s' ∂ν) + (1 - α) * (⨆ s', (v - w) s') := by
    have hcv : Continuous (M.avgActionValue v s) := (hcost_cont s).add (hker v s)
    have hcw : Continuous (M.avgActionValue w s) := (hcost_cont s).add (hker w s)
    obtain ⟨av, hav, hmv⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s)
      hcv.continuousOn
    obtain ⟨aw, haw, hmw⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s)
      hcw.continuousOn
    have hTv : T₀ v s = M.avgActionValue v s av :=
      (show IsLeast ((fun a ↦ M.avgActionValue v s a) '' M.admissible s)
          (M.avgActionValue v s av) from
        ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmv hb⟩).csInf_eq
    have hTw : T₀ w s = M.avgActionValue w s aw :=
      (show IsLeast ((fun a ↦ M.avgActionValue w s a) '' M.admissible s)
          (M.avgActionValue w s aw) from
        ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmw hb⟩).csInf_eq
    have hdiff_eq (a : A) :
        M.avgActionValue v s a - M.avgActionValue w s a =
          ∫ s', (v - w) s' ∂M.transition (s, a) := by
      dsimp only [avgActionValue]
      rw [show (fun s' ↦ (v - w) s') = (fun s' ↦ v s' - w s') from rfl,
        integral_sub (v.integrable _) (w.integrable _)]
      ring
    constructor
    · have hle : M.avgActionValue w s av ≥ T₀ w s :=
        csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcw.continuousOn).bddBelow
          ⟨av, hav, rfl⟩
      linarith [(hQ_sub s av).2, hdiff_eq av, hTv, hle]
    · have hle : M.avgActionValue v s aw ≥ T₀ v s :=
        csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv.continuousOn).bddBelow
          ⟨aw, haw, rfl⟩
      linarith [(hQ_sub s aw).1, hdiff_eq aw, hTw, hle]
  have hsup : (⨆ s, (T₀ v - T₀ w) s) ≤
      α * (∫ s', (v - w) s' ∂ν) + (1 - α) * (⨆ s', (v - w) s') :=
    ciSup_le fun s ↦ (hpt s).2
  have hinf : α * (∫ s', (v - w) s' ∂ν) + (1 - α) * (⨅ s', (v - w) s') ≤
      ⨅ s, (T₀ v - T₀ w) s :=
    le_ciInf fun s ↦ (hpt s).1
  dsimp only [spanNorm]
  linarith [hsup, hinf]

/-- **Vanishing-discount Abelian convergence to the average-reward gain (`14.11`,
`[puterman1994]`).**
If `(g, h)` is a bounded measurable solution of the ACOE, then for every discount factor
`γ ∈ [0, 1)`, the discounted optimal value `V_γ` satisfies
`|(1 - γ) * V_γ(s) - g| ≤ (1 - γ) * ‖h‖` uniformly over all states `s`, hence
`(1 - γ) * V_γ(s) → g` uniformly as `γ → 1⁻`.

This differs from `[puterman1994]` by proving the explicit finite-`γ` uniform rate on arbitrary
measurable state spaces and Polish Borel action spaces. -/
@[main_result,
  cite puterman1994 "Theorem 8.2.4 (Vanishing-discount limit)" (relation := adapted)]
theorem vanishing_discount_gain_convergence [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {g : ℝ} {h : BoundedMeasurable S} (hsol : M.IsACOESolution g h)
    (γ : NNReal) (hγ : γ < 1) :
    let Mγ := M.withDiscount γ hγ
    ∀ s, |(1 - (γ : ℝ)) * Mγ.optimalValueBM hcost_cont hker s - g| ≤
      2 * (1 - (γ : ℝ)) * ‖h‖ := by
  intro Mγ s
  set Vγ := Mγ.optimalValueBM hcost_cont hker
  have hpos : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγ
  have hT_shift (c : ℝ) (u : BoundedMeasurable S) :
      Mγ.bellmanOperatorBM hcost_cont hker (u + BoundedMeasurable.const S c) =
        Mγ.bellmanOperatorBM hcost_cont hker u + BoundedMeasurable.const S ((γ : ℝ) * c) := by
    ext x
    have hact (a : A) : Mγ.actionValue (u + BoundedMeasurable.const S c) x a =
        Mγ.actionValue u x a + (γ : ℝ) * c := by
      dsimp only [GeneralMDP.actionValue, Mγ, withDiscount]
      have hfn : ∫ s', ((u : S → ℝ) + (BoundedMeasurable.const S c : S → ℝ)) s'
          ∂M.transition (x, a) = ∫ s', (u s' + c) ∂M.transition (x, a) := rfl
      rw [hfn, integral_add (u.integrable _) (integrable_const c)]
      simp [mul_add, add_assoc]
    have hcu := Mγ.continuous_actionValue_right hcost_cont hker u x
    have hcu' := Mγ.continuous_actionValue_right hcost_cont hker
      (u + BoundedMeasurable.const S c) x
    obtain ⟨a₀, ha₀, hm₀⟩ := (Mγ.isCompact_admissible x).exists_isMinOn
      (Mγ.nonempty_admissible x) hcu.continuousOn
    have h1 : Mγ.bellmanOperatorBM hcost_cont hker (u + BoundedMeasurable.const S c) x ≤
        Mγ.bellmanOperatorBM hcost_cont hker u x + (γ : ℝ) * c := by
      have h0 : Mγ.bellmanOperatorBM hcost_cont hker u x = Mγ.actionValue u x a₀ :=
        (show IsLeast ((fun a ↦ Mγ.actionValue u x a) '' Mγ.admissible x)
            (Mγ.actionValue u x a₀) from
          ⟨⟨a₀, ha₀, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm₀ hb⟩).csInf_eq
      rw [h0, ← hact a₀]
      exact csInf_le ((Mγ.isCompact_admissible x).image_of_continuousOn hcu'.continuousOn).bddBelow
        ⟨a₀, ha₀, rfl⟩
    have h2 : Mγ.bellmanOperatorBM hcost_cont hker u x + (γ : ℝ) * c ≤
        Mγ.bellmanOperatorBM hcost_cont hker (u + BoundedMeasurable.const S c) x := by
      refine le_csInf ((Mγ.nonempty_admissible x).image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      have ha_eq : Mγ.actionValue (u + BoundedMeasurable.const S c) x a =
          Mγ.actionValue u x a + (γ : ℝ) * c := hact a
      change Mγ.bellmanOperatorBM hcost_cont hker u x + (γ : ℝ) * c ≤
        Mγ.actionValue (u + BoundedMeasurable.const S c) x a
      rw [ha_eq]
      have hl : Mγ.bellmanOperatorBM hcost_cont hker u x ≤ Mγ.actionValue u x a :=
        csInf_le ((Mγ.isCompact_admissible x).image_of_continuousOn hcu.continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      linarith
    exact le_antisymm h1 h2
  have hQ_cmp (x : S) (a : A) :
      |Mγ.actionValue h x a - M.avgActionValue h x a| ≤ (1 - (γ : ℝ)) * ‖h‖ := by
    have hd : Mγ.actionValue h x a - M.avgActionValue h x a =
        -(1 - (γ : ℝ)) * ∫ s', h s' ∂M.transition (x, a) := by
      dsimp only [GeneralMDP.actionValue, avgActionValue, Mγ, withDiscount]; ring
    rw [hd, abs_mul, abs_neg, abs_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left (h.abs_integral_le_norm _) hpos.le
  have hTγ_h (x : S) : |Mγ.bellmanOperatorBM hcost_cont hker h x - (g + h x)| ≤
      (1 - (γ : ℝ)) * ‖h‖ := by
    rw [hsol x]
    have hc1 := Mγ.continuous_actionValue_right hcost_cont hker h x
    have hc2 : Continuous (M.avgActionValue h x) := (hcost_cont x).add (hker h x)
    obtain ⟨a1, ha1, hm1⟩ := (M.isCompact_admissible x).exists_isMinOn
      (M.nonempty_admissible x) hc1.continuousOn
    obtain ⟨a2, ha2, hm2⟩ := (M.isCompact_admissible x).exists_isMinOn
      (M.nonempty_admissible x) hc2.continuousOn
    have he1 : Mγ.bellmanOperatorBM hcost_cont hker h x = Mγ.actionValue h x a1 :=
      (show IsLeast ((fun a ↦ Mγ.actionValue h x a) '' M.admissible x)
          (Mγ.actionValue h x a1) from
        ⟨⟨a1, ha1, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm1 hb⟩).csInf_eq
    have he2 : M.avgBellmanFun h x = M.avgActionValue h x a2 :=
      (show IsLeast ((fun a ↦ M.avgActionValue h x a) '' M.admissible x)
          (M.avgActionValue h x a2) from
        ⟨⟨a2, ha2, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm2 hb⟩).csInf_eq
    have hl1 : Mγ.bellmanOperatorBM hcost_cont hker h x ≤ Mγ.actionValue h x a2 :=
      csInf_le ((M.isCompact_admissible x).image_of_continuousOn hc1.continuousOn).bddBelow
        ⟨a2, ha2, rfl⟩
    have hl2 : M.avgBellmanFun h x ≤ M.avgActionValue h x a1 :=
      csInf_le ((M.isCompact_admissible x).image_of_continuousOn hc2.continuousOn).bddBelow
        ⟨a1, ha1, rfl⟩
    rw [abs_sub_le_iff]
    constructor
    · linarith [(abs_sub_le_iff.mp (hQ_cmp x a2)).1, hl1, he2]
    · linarith [(abs_sub_le_iff.mp (hQ_cmp x a1)).2, hl2, he1]
  have hup_sub : Mγ.bellmanOperatorBM hcost_cont hker
      (h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) + ‖h‖)) ≤
      h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) + ‖h‖) := by
    rw [hT_shift]
    intro x
    have hbd := (abs_sub_le_iff.mp (hTγ_h x)).1
    have heq : g + (γ : ℝ) * (g / (1 - (γ : ℝ)) + ‖h‖) + (1 - (γ : ℝ)) * ‖h‖ =
        g / (1 - (γ : ℝ)) + ‖h‖ := by
      field_simp [hpos.ne']; ring
    change Mγ.bellmanOperatorBM hcost_cont hker h x + (γ : ℝ) * (g / (1 - (γ : ℝ)) + ‖h‖) ≤
      h x + (g / (1 - (γ : ℝ)) + ‖h‖)
    linarith [hbd, heq]
  have hlo_sub : h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) - ‖h‖) ≤
      Mγ.bellmanOperatorBM hcost_cont hker
        (h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) - ‖h‖)) := by
    rw [hT_shift]
    intro x
    have hbd := (abs_sub_le_iff.mp (hTγ_h x)).2
    have heq : g + (γ : ℝ) * (g / (1 - (γ : ℝ)) - ‖h‖) - (1 - (γ : ℝ)) * ‖h‖ =
        g / (1 - (γ : ℝ)) - ‖h‖ := by
      field_simp [hpos.ne']; ring
    change h x + (g / (1 - (γ : ℝ)) - ‖h‖) ≤
      Mγ.bellmanOperatorBM hcost_cont hker h x + (γ : ℝ) * (g / (1 - (γ : ℝ)) - ‖h‖)
    linarith [hbd, heq]
  have hV_le : Vγ s ≤ h s + (g / (1 - (γ : ℝ)) + ‖h‖) := by
    have hle : Vγ ≤ h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) + ‖h‖) := by
      have hiter (k : ℕ) : (Mγ.bellmanOperatorBM hcost_cont hker)^[k]
          (h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) + ‖h‖)) ≤
          h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) + ‖h‖) := by
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (Mγ.bellmanOperatorBM_mono hcost_cont hker ih).trans hup_sub
      intro x
      have ht := (Mγ.bellmanOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint
        (h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) + ‖h‖))
      have ht_x : Tendsto (fun k ↦ ((Mγ.bellmanOperatorBM hcost_cont hker)^[k]
          (h + BoundedMeasurable.const S (g / (1 - (γ : ℝ)) + ‖h‖))) x) atTop (𝓝 (Vγ x)) := by
        rw [Metric.tendsto_atTop] at ht ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := ht ε hε
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq]
        exact lt_of_le_of_lt
          (((Mγ.bellmanOperatorBM hcost_cont hker)^[k] _ - Vγ).abs_apply_le_norm x)
          (by simpa only [dist_eq_norm, Vγ, GeneralMDP.optimalValueBM] using hN k hk)
      exact le_of_tendsto ht_x (Eventually.of_forall fun k ↦ hiter k x)
    exact hle s
  have hV_ge : h s + (g / (1 - (γ : ℝ)) - ‖h‖) ≤ Vγ s := by
    have hle := Mγ.le_optimalValueBM_of_le_bellman hcost_cont hker hlo_sub
    exact hle s
  have hhs := abs_le.mp (h.abs_apply_le_norm s)
  have hup_mul := mul_le_mul_of_nonneg_left hV_le hpos.le
  have hlo_mul := mul_le_mul_of_nonneg_left hV_ge hpos.le
  have hr1 : (1 - (γ : ℝ)) * (g / (1 - (γ : ℝ)) + ‖h‖) = g + (1 - (γ : ℝ)) * ‖h‖ := by
    field_simp [hpos.ne']
  have hr2 : (1 - (γ : ℝ)) * (g / (1 - (γ : ℝ)) - ‖h‖) = g - (1 - (γ : ℝ)) * ‖h‖ := by
    field_simp [hpos.ne']
  rw [abs_le]
  constructor
  · have h_lhs : (1 - (γ : ℝ)) * (h s + (g / (1 - (γ : ℝ)) - ‖h‖)) =
        (1 - (γ : ℝ)) * h s + g - (1 - (γ : ℝ)) * ‖h‖ := by
      rw [mul_add, hr2]; ring
    linarith [hlo_mul, h_lhs, mul_le_mul_of_nonneg_left hhs.1 hpos.le]
  · have h_rhs : (1 - (γ : ℝ)) * (h s + (g / (1 - (γ : ℝ)) + ‖h‖)) =
        (1 - (γ : ℝ)) * h s + g + (1 - (γ : ℝ)) * ‖h‖ := by
      rw [mul_add, hr1]; ring
    linarith [hup_mul, h_rhs, mul_le_mul_of_nonneg_left hhs.2 hpos.le]

/-- **Unconditional existence of an ACOE solution under uniform Doeblin minorization (`14.11`,
`[puterman1994]`).**
On any nonempty measurable state space `S` and Polish Borel action space `A` under Carathéodory
cost, setwise continuity, and uniform one-step minorization `α • ν ≤ P(s, a)` (`0 < α ≤ 1`),
relative value iteration converges in supremum norm to a bounded measurable solution `(g, h)`
of the ACOE (`g + h(s) = avgBellmanFun h s`), with `g` unique and equal to the optimal long-run
average cost against all admissible full-history randomized policies.

This differs from `[puterman1994]` by proving existence directly on arbitrary measurable state
spaces via Cauchy completeness of `BoundedMeasurable S`. -/
@[main_result,
  cite puterman1994 "Theorem 8.5.2 (Existence of ACOE solution)" (relation := adapted)]
theorem exists_acoe_solution_of_minorization [Nonempty S] [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {α : ℝ} {ν : Measure S} (hmin : M.HasDoeblinMinorization α ν) :
    ∃ (g : ℝ) (h : BoundedMeasurable S),
      M.IsACOESolution g h ∧
      (∀ (g' : ℝ) (h' : BoundedMeasurable S), M.IsACOESolution g' h' → g' = g) := by
  let T₀ := M.avgBellmanOperatorBM hcost_cont hker
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hT_shift (u : BoundedMeasurable S) (c : ℝ) :
      T₀ (u + BoundedMeasurable.const S c) = T₀ u + BoundedMeasurable.const S c := by
    ext x
    have hact (a : A) : M.avgActionValue (u + BoundedMeasurable.const S c) x a =
        M.avgActionValue u x a + c := by
      dsimp only [avgActionValue]
      have hfn : ∫ s', ((u : S → ℝ) + (BoundedMeasurable.const S c : S → ℝ)) s'
          ∂M.transition (x, a) = ∫ s', (u s' + c) ∂M.transition (x, a) := rfl
      rw [hfn, integral_add (u.integrable _) (integrable_const c)]
      simp [add_assoc]
    have hcu : Continuous (M.avgActionValue u x) := (hcost_cont x).add (hker u x)
    have hcu' : Continuous (M.avgActionValue (u + BoundedMeasurable.const S c) x) :=
      (hcost_cont x).add (hker (u + BoundedMeasurable.const S c) x)
    obtain ⟨a₀, ha₀, hm₀⟩ := (M.isCompact_admissible x).exists_isMinOn
      (M.nonempty_admissible x) hcu.continuousOn
    have h1 : T₀ (u + BoundedMeasurable.const S c) x ≤ T₀ u x + c := by
      have h0 : T₀ u x = M.avgActionValue u x a₀ :=
        (show IsLeast ((fun a ↦ M.avgActionValue u x a) '' M.admissible x)
            (M.avgActionValue u x a₀) from
          ⟨⟨a₀, ha₀, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm₀ hb⟩).csInf_eq
      rw [h0, ← hact a₀]
      exact csInf_le ((M.isCompact_admissible x).image_of_continuousOn hcu'.continuousOn).bddBelow
        ⟨a₀, ha₀, rfl⟩
    have h2 : T₀ u x + c ≤ T₀ (u + BoundedMeasurable.const S c) x := by
      refine le_csInf ((M.nonempty_admissible x).image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      have ha_eq : M.avgActionValue (u + BoundedMeasurable.const S c) x a =
          M.avgActionValue u x a + c := hact a
      change T₀ u x + c ≤ M.avgActionValue (u + BoundedMeasurable.const S c) x a
      rw [ha_eq]
      have hl : T₀ u x ≤ M.avgActionValue u x a :=
        csInf_le ((M.isCompact_admissible x).image_of_continuousOn hcu.continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      linarith
    exact le_antisymm h1 h2
  have hT_lip (u w : BoundedMeasurable S) : ‖T₀ u - T₀ w‖ ≤ ‖u - w‖ := by
    rw [BoundedMeasurable.norm_le_iff (norm_nonneg _)]
    intro x
    have hcu : Continuous (M.avgActionValue u x) := (hcost_cont x).add (hker u x)
    have hcw : Continuous (M.avgActionValue w x) := (hcost_cont x).add (hker w x)
    obtain ⟨au, hau, hmu⟩ := (M.isCompact_admissible x).exists_isMinOn
      (M.nonempty_admissible x) hcu.continuousOn
    obtain ⟨aw, haw, hmw⟩ := (M.isCompact_admissible x).exists_isMinOn
      (M.nonempty_admissible x) hcw.continuousOn
    have heu : T₀ u x = M.avgActionValue u x au :=
      (show IsLeast ((fun a ↦ M.avgActionValue u x a) '' M.admissible x)
          (M.avgActionValue u x au) from
        ⟨⟨au, hau, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmu hb⟩).csInf_eq
    have hew : T₀ w x = M.avgActionValue w x aw :=
      (show IsLeast ((fun a ↦ M.avgActionValue w x a) '' M.admissible x)
          (M.avgActionValue w x aw) from
        ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmw hb⟩).csInf_eq
    have hdiff (a : A) : |M.avgActionValue u x a - M.avgActionValue w x a| ≤ ‖u - w‖ := by
      have hd : M.avgActionValue u x a - M.avgActionValue w x a =
          ∫ s', (u - w) s' ∂M.transition (x, a) := by
        dsimp only [avgActionValue]
        rw [show (fun s' ↦ (u - w) s') = (fun s' ↦ u s' - w s') from rfl,
          integral_sub (u.integrable _) (w.integrable _)]
        ring
      rw [hd]
      exact (u - w).abs_integral_le_norm _
    change |M.avgBellmanFun u x - M.avgBellmanFun w x| ≤ ‖u - w‖
    change |T₀ u x - T₀ w x| ≤ ‖u - w‖
    rw [abs_sub_le_iff]
    constructor
    · have hl : T₀ u x ≤ M.avgActionValue u x aw :=
        csInf_le ((M.isCompact_admissible x).image_of_continuousOn hcu.continuousOn).bddBelow
          ⟨aw, haw, rfl⟩
      linarith [(abs_sub_le_iff.mp (hdiff aw)).1, hew, hl]
    · have hl : T₀ w x ≤ M.avgActionValue w x au :=
        csInf_le ((M.isCompact_admissible x).image_of_continuousOn hcw.continuousOn).bddBelow
          ⟨au, hau, rfl⟩
      linarith [(abs_sub_le_iff.mp (hdiff au)).2, heu, hl]
  let vseq : ℕ → BoundedMeasurable S := fun k ↦ T₀^[k] (BoundedMeasurable.const S 0)
  let hseq : ℕ → BoundedMeasurable S := fun k ↦ vseq k - BoundedMeasurable.const S (vseq k s₀)
  have hspan_step (k : ℕ) :
      spanNorm (vseq (k + 1) - vseq k) ≤ (1 - α) ^ k * spanNorm (vseq 1 - vseq 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : vseq (k + 2) - vseq (k + 1) = T₀ (vseq (k + 1)) - T₀ (vseq k) := by
        simp [vseq, Function.iterate_succ_apply']
      rw [heq]
      have hsc := M.span_contraction_of_minorization hcost_cont hker hmin (vseq (k + 1)) (vseq k)
      have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hmin.2.1
      calc spanNorm (T₀ (vseq (k + 1)) - T₀ (vseq k))
          ≤ (1 - α) * spanNorm (vseq (k + 1) - vseq k) := hsc
        _ ≤ (1 - α) * ((1 - α) ^ k * spanNorm (vseq 1 - vseq 0)) :=
          mul_le_mul_of_nonneg_left ih h1a
        _ = (1 - α) ^ (k + 1) * spanNorm (vseq 1 - vseq 0) := by ring
  have hdist_step (k : ℕ) :
      ‖hseq (k + 1) - hseq k‖ ≤ (1 - α) ^ k * spanNorm (vseq 1 - vseq 0) := by
    rw [BoundedMeasurable.norm_le_iff
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hmin.2.1) k) (spanNorm_nonneg _))]
    intro s
    have hval : (hseq (k + 1) - hseq k) s =
        (vseq (k + 1) - vseq k) s - (vseq (k + 1) - vseq k) s₀ := by
      change (vseq (k + 1) s - vseq (k + 1) s₀) - (vseq k s - vseq k s₀) =
        (vseq (k + 1) s - vseq k s) - (vseq (k + 1) s₀ - vseq k s₀)
      ring
    rw [hval, abs_le]
    have h1 := sub_le_spanNorm (vseq (k + 1) - vseq k) s s₀
    have h2 := sub_le_spanNorm (vseq (k + 1) - vseq k) s₀ s
    have h3 := hspan_step k
    constructor <;> linarith
  have hcauchy : CauchySeq hseq := by
    refine cauchySeq_of_le_geometric (1 - α) (spanNorm (vseq 1 - vseq 0)) (by linarith [hmin.1])
      fun k ↦ ?_
    rw [dist_comm, dist_eq_norm]
    exact by
      have h := hdist_step k
      rw [mul_comm] at h
      exact h
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hT_tend : Tendsto (fun k ↦ T₀ (hseq k)) atTop (𝓝 (T₀ h)) := by
    rw [Metric.tendsto_atTop] at hh ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hh ε hε
    exact ⟨N, fun k hk ↦ lt_of_le_of_lt (by simpa only [dist_eq_norm] using hT_lip _ _) (hN k hk)⟩
  let g : ℝ := T₀ h s₀
  have hrec (k : ℕ) (s : S) : hseq (k + 1) s + T₀ (hseq k) s₀ = T₀ (hseq k) s := by
    have h1 : T₀ (hseq k) = T₀ (vseq k) + BoundedMeasurable.const S (-vseq k s₀) := by
      change T₀ (vseq k + BoundedMeasurable.const S (-vseq k s₀)) = _
      exact hT_shift (vseq k) (-vseq k s₀)
    have h2 : T₀ (vseq k) = vseq (k + 1) := (Function.iterate_succ_apply' T₀ k _).symm
    have hs := congrArg (fun u : BoundedMeasurable S ↦ u s) h1
    have h0 := congrArg (fun u : BoundedMeasurable S ↦ u s₀) h1
    rw [h2] at hs h0
    change (vseq (k + 1) s - vseq (k + 1) s₀) + T₀ (hseq k) s₀ = T₀ (hseq k) s
    change T₀ (hseq k) s = vseq (k + 1) s + -vseq k s₀ at hs
    change T₀ (hseq k) s₀ = vseq (k + 1) s₀ + -vseq k s₀ at h0
    linarith
  have hsol : M.IsACOESolution g h := by
    intro s
    have hpt_h : Tendsto (fun k ↦ hseq (k + 1) s) atTop (𝓝 (h s)) := by
      have ht : Tendsto (fun k ↦ hseq k s) atTop (𝓝 (h s)) := by
        rw [Metric.tendsto_atTop] at hh ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hh ε hε
        exact ⟨N, fun k hk ↦ lt_of_le_of_lt ((hseq k - h).abs_apply_le_norm s)
          (by simpa only [dist_eq_norm] using hN k hk)⟩
      exact ht.comp (tendsto_add_atTop_nat 1)
    have hpt_T (x : S) : Tendsto (fun k ↦ T₀ (hseq k) x) atTop (𝓝 (T₀ h x)) := by
      rw [Metric.tendsto_atTop] at hT_tend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hT_tend ε hε
      exact ⟨N, fun k hk ↦ lt_of_le_of_lt ((T₀ (hseq k) - T₀ h).abs_apply_le_norm x)
        (by simpa only [dist_eq_norm] using hN k hk)⟩
    have hlhs : Tendsto (fun k ↦ hseq (k + 1) s + T₀ (hseq k) s₀) atTop (𝓝 (h s + g)) :=
      hpt_h.add (hpt_T s₀)
    have hrhs : Tendsto (fun k ↦ T₀ (hseq k) s) atTop (𝓝 (T₀ h s)) := hpt_T s
    have heq : h s + g = T₀ h s := tendsto_nhds_unique
      (hlhs.congr fun k ↦ hrec k s) hrhs
    change g + h s = T₀ h s
    linarith [heq]
  refine ⟨g, h, hsol, fun g' h' hsol' ↦ ?_⟩
  obtain ⟨f, hf, hmem, hpois, ht1, hopt1⟩ :=
    M.average_reward_stationary_optimal hcost_cont hker hsol
  obtain ⟨f', hf', hmem', hpois', ht2, hopt2⟩ :=
    M.average_reward_stationary_optimal hcost_cont hker hsol'
  let μ : Measure S := Measure.dirac s₀
  have h1 : g ≤ g' := by
    calc g = M.avgCostLimSup (GeneralMDP.deterministicPolicy f hf) μ :=
          (ht1 μ).limsup_eq.symm
      _ ≤ M.avgCostLimInf (GeneralMDP.deterministicPolicy f' hf') μ :=
          hopt1 _ μ (GeneralMDP.isAdmissiblePolicy_deterministicPolicy
            (M.withDiscount 0 (by norm_num)) hf' hmem')
      _ = g' := (ht2 μ).liminf_eq
  have h2 : g' ≤ g := by
    calc g' = M.avgCostLimSup (GeneralMDP.deterministicPolicy f' hf') μ :=
          (ht2 μ).limsup_eq.symm
      _ ≤ M.avgCostLimInf (GeneralMDP.deterministicPolicy f hf) μ :=
          hopt2 _ μ (GeneralMDP.isAdmissiblePolicy_deterministicPolicy
            (M.withDiscount 0 (by norm_num)) hf hmem)
      _ = g := (ht1 μ).liminf_eq
  exact le_antisymm h2 h1

end AverageRewardMDP

end OptimizationDynamics
