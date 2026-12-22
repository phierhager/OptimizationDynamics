/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.PerformanceDifference
public import OptimizationDynamics.DecisionProcess.General.WeightedBellman
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Graph
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance

/-!
# Finite-horizon return, value regularity, and advantage identities (`14.10`, `14.12`, `14.14`)

This module extends the `GeneralMDP S A` and `WeightedMDP S A` theory with:

1. **Finite-horizon stochastic return & backward DP (`14.10`, `[puterman1994]` Ch. 4)**:
   * `GeneralMDP.finiteHorizonReturn N g π μ`: exact `N`-stage discounted expected running cost
     plus discounted terminal cost `g : BoundedMeasurable S` for any full-history randomized
     policy `π` and initial probability measure `μ`.
   * `GeneralMDP.finiteHorizon_advantage_telescoping`: exact finite-horizon advantage telescoping
     identity relating `V_N^π(μ) - ∫ v_0 dμ` to the discounted sum of expected one-step Bellman
     advantages `Q_{v_{t+1}}(s, a) - v_t(s)` along the Ionescu–Tulcea trajectory marginals.
   * `GeneralMDP.finiteHorizon_backward_dp_optimal`: backward DP induction `T^[k] g` and
     measurable optimal nonstationary deterministic Markov policy `f* : ℕ → S → A` beating
     every admissible full-history randomized policy simultaneously.

2. **Value functions, truncation, Neumann series, and Lipschitz regularity (`14.12`)**:
   * `GeneralMDP.finiteHorizonReturn_sub_discountedReturn_le`: uniform `O(γ^N)` truncation error
     against all full-history policies (`[puterman1994]`).
   * `GeneralMDP.finiteHorizonOptimalValue_sub_optimalValue_le`:
     `‖T^[N] g - v*‖ ≤ γ^N ‖g - v*‖`.
   * `WeightedMDP.weightedPolicyValue_eq_tsum`: exact absolutely summable Neumann series
     `v^κ(s) = ∑ γ^n (P_κ^n c_κ)(s)` in Puterman §6.10 unbounded `V`-weighted spaces.
   * `GeneralMDP.optimalValue_lipschitz_of_wasserstein`: `(L_c / (1 - γ L_P))`-Lipschitz
     regularity of `v*` on any metric measurable state space `(S, d)` under Lipschitz cost and
     `L_P`-Lipschitz transitions in the `1`-Lipschitz dual (Kantorovich–Rubinstein) distance.

3. **Advantage function identities & optimality characterization (`14.14`, `[puterman1994]`)**:
   * `GeneralMDP.optimal_iff_policyAdvantage_nonneg`: a stationary admissible policy `κ` attains
     `v*` if and only if `A^κ(s, a) ≥ 0` for all `s, a ∈ Γ(s)`.
   * `GeneralMDP.optimal_policy_iff_optimalAdvantage_zero_ae`: `v^κ = v*` iff
     `∀ s, ∫ A*(s, a) ∂κ(s) = 0`.
   * `GeneralMDP.one_step_policy_improvement_advantage_le`: quantitative one-step improvement
     bound `V^{κ'}(μ) - V^κ(μ) ≤ -(1 - γ)⁻¹ ε` from `∫ A^κ(s, a) ∂κ'(s) ≤ -ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Part 1: Finite-horizon return, advantage telescoping, and backward DP (`14.10`) -/

/-- Exact `N`-stage discounted finite-horizon expected return (running cost plus terminal cost `g`)
of an arbitrary full-history randomized policy `π` starting from probability law `μ`. -/
noncomputable def finiteHorizonReturn (N : ℕ) (g : BoundedMeasurable S)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) : ℝ :=
  (∑ k ∈ Finset.range N, (M.discount : ℝ) ^ k *
    ∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ k) +
  (M.discount : ℝ) ^ N * ∫ s, g s ∂M.stateMarginal π μ N

@[simp] theorem finiteHorizonReturn_zero (g : BoundedMeasurable S)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.finiteHorizonReturn 0 g π μ = ∫ s, g s ∂μ := by
  simp [finiteHorizonReturn, M.stateMarginal_zero]

/-- Embed a nonstationary sequence of measurable deterministic actions `f : ℕ → S → A`
into the full-history policy API `StateActionPolicy`. -/
noncomputable def nonstationaryDeterministicPolicy
    (f : ℕ → S → A) (hf : ∀ t, Measurable (f t)) :
    ControlledMarkovProcess.StateActionPolicy (S := S) (A := A) where
  initial := Kernel.deterministic (f 0) (hf 0)
  continuation n :=
    (Kernel.deterministic (f (n + 1)) (hf (n + 1))).comap Prod.snd measurable_snd

instance (f : ℕ → S → A) (hf : ∀ t, Measurable (f t)) :
    IsMarkovKernel (nonstationaryDeterministicPolicy f hf).initial := by
  dsimp only [nonstationaryDeterministicPolicy]; infer_instance

instance (f : ℕ → S → A) (hf : ∀ t, Measurable (f t)) (n : ℕ) :
    IsMarkovKernel ((nonstationaryDeterministicPolicy f hf).continuation n) := by
  dsimp only [nonstationaryDeterministicPolicy]; infer_instance

theorem isAdmissiblePolicy_nonstationaryDeterministic
    {f : ℕ → S → A} (hf : ∀ t, Measurable (f t)) [BorelSpace A] [PolishSpace A]
    (hmem : ∀ t s, f t s ∈ M.admissible s) :
    M.IsAdmissiblePolicy (nonstationaryDeterministicPolicy f hf) := by
  refine ⟨fun s ↦ ?_, fun n _ s ↦ ?_⟩
  · dsimp only [nonstationaryDeterministicPolicy]
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (M.isCompact_admissible s).isClosed.measurableSet,
      Set.indicator_of_mem (hmem 0 s)]
    rfl
  · dsimp only [nonstationaryDeterministicPolicy]
    rw [Kernel.comap_apply, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (M.isCompact_admissible s).isClosed.measurableSet,
      Set.indicator_of_mem (hmem (n + 1) s)]
    rfl

theorem jointMarginal_nonstationary_eq_compProd
    (f : ℕ → S → A) (hf : ∀ t, Measurable (f t))
    (μ : Measure S) [IsProbabilityMeasure μ] (t : ℕ) :
    M.jointMarginal (nonstationaryDeterministicPolicy f hf) μ t =
      M.stateMarginal (nonstationaryDeterministicPolicy f hf) μ t ⊗ₘ
        Kernel.deterministic (f t) (hf t) := by
  let π := nonstationaryDeterministicPolicy f hf
  cases t with
  | zero =>
    rw [M.jointMarginal_zero, M.stateMarginal_zero,
      ControlledMarkovProcess.initialStateActionLaw]
    rfl
  | succ t =>
    rw [M.jointMarginal_succ, M.stateMarginal_succ]
    ext E hE
    rw [Measure.bind_apply hE (M.stateActionTransition π t).aemeasurable,
      Measure.compProd_apply hE]
    have hRHS :
        ∫⁻ s, (Kernel.deterministic (f (t + 1)) (hf (t + 1))) s (Prod.mk s ⁻¹' E)
            ∂(M.transition ∘ₘ M.jointMarginal π μ t) =
          ∫⁻ p, ∫⁻ s, (Kernel.deterministic (f (t + 1)) (hf (t + 1))) s (Prod.mk s ⁻¹' E)
              ∂M.transition p ∂M.jointMarginal π μ t :=
      Measure.lintegral_bind M.transition.aemeasurable
        (Kernel.measurable_kernel_prodMk_left hE).aemeasurable
    have hmeas_g : Measurable (fun p : S × A ↦
        ∫⁻ s, (Kernel.deterministic (f (t + 1)) (hf (t + 1))) s (Prod.mk s ⁻¹' E)
          ∂M.transition p) :=
      ((Kernel.measurable_kernel_prodMk_left hE).comp measurable_snd).lintegral_kernel_prod_right'
        (κ := M.transition)
    have hL :
        ∫⁻ h : ControlledMarkovProcess.StateActionHistory (S := S) (A := A) t,
            M.stateActionTransition π t h E
              ∂(M.stateActionTrajectoryMeasure π μ).map (Preorder.frestrictLe t) =
          ∫⁻ ω, M.stateActionTransition π t (Preorder.frestrictLe t ω) E
            ∂M.stateActionTrajectoryMeasure π μ :=
      lintegral_map ((M.stateActionTransition π t).measurable_coe hE)
        (Preorder.measurable_frestrictLe t)
    rw [hRHS, jointMarginal,
      lintegral_map (f := fun p : S × A ↦
          ∫⁻ s, (Kernel.deterministic (f (t + 1)) (hf (t + 1))) s (Prod.mk s ⁻¹' E)
            ∂M.transition p)
        (g := fun ω : ℕ → S × A ↦ ω t) hmeas_g (measurable_pi_apply t),
      hL]
    refine lintegral_congr fun ω ↦ ?_
    rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hE,
      M.stateActionStateTransition_apply]
    rfl

/-- **Finite-horizon advantage telescoping identity (`14.10`, `14.14`).** For any full-history
randomized policy `π`, any horizon `N : ℕ`, and any sequence of bounded measurable functions
`v : ℕ → BoundedMeasurable S`:
`V_N^π(μ) - ∫ v_0 dμ = ∑_{t < N} γ^t ∫ (Q_{v_{t+1}}(s, a) - v_t(s)) dρ_t^π(s, a)`
[puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 4, finite-horizon dynamic programming"
  (relation := generalizes)]
theorem finiteHorizon_advantage_telescoping
    (N : ℕ) (v : ℕ → BoundedMeasurable S)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.finiteHorizonReturn N (v N) π μ - ∫ s, v 0 s ∂μ =
      ∑ t ∈ Finset.range N, (M.discount : ℝ) ^ t *
        ∫ p, (M.actionValue (v (t + 1)) p.1 p.2 - v t p.1) ∂M.jointMarginal π μ t := by
  have hstep (t : ℕ) :
      ∫ p, (M.actionValue (v (t + 1)) p.1 p.2 - v t p.1) ∂M.jointMarginal π μ t =
        ∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ t +
          (M.discount : ℝ) * ∫ s, v (t + 1) s ∂M.stateMarginal π μ (t + 1) -
          ∫ s, v t s ∂M.stateMarginal π μ t := by
    have hcost_int : Integrable (fun p : S × A ↦ M.cost p.1 p.2) (M.jointMarginal π μ t) :=
      Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound p.1 p.2)
    have htr_m : Measurable (fun p : S × A ↦ ∫ s', v (t + 1) s' ∂M.transition p) :=
      ((v (t + 1)).stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition) |>.measurable
    have htr_int : Integrable (fun p : S × A ↦
        ∫ s', v (t + 1) s' ∂M.transition p) (M.jointMarginal π μ t) :=
      Integrable.of_bound htr_m.aestronglyMeasurable ‖v (t + 1)‖
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using
            (v (t + 1)).abs_integral_le_norm (M.transition p))
    have hv_int : Integrable (fun p : S × A ↦ v t p.1) (M.jointMarginal π μ t) :=
      Integrable.of_bound ((v t).measurable.comp measurable_fst).aestronglyMeasurable ‖v t‖
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using (v t).abs_apply_le_norm p.1)
    have hfst : ∫ p, v t p.1 ∂M.jointMarginal π μ t =
        ∫ s, v t s ∂M.stateMarginal π μ t := by
      rw [M.stateMarginal_eq_fst π μ t, Measure.fst,
        integral_map measurable_fst.aemeasurable (v t).stronglyMeasurable.aestronglyMeasurable]
    have hnext : ∫ p, (∫ s', v (t + 1) s' ∂M.transition p) ∂M.jointMarginal π μ t =
        ∫ s', v (t + 1) s' ∂M.stateMarginal π μ (t + 1) := by
      rw [M.stateMarginal_succ π μ t]
      exact (integral_bind_kernel M.transition (M.jointMarginal π μ t)
        ((v (t + 1)).integrable _)).symm
    have hsum_int : Integrable (fun p : S × A ↦
        M.cost p.1 p.2 + (M.discount : ℝ) * ∫ s', v (t + 1) s' ∂M.transition p)
        (M.jointMarginal π μ t) := hcost_int.add (htr_int.const_mul _)
    change ∫ p, (M.cost p.1 p.2 +
        (M.discount : ℝ) * (∫ s', v (t + 1) s' ∂M.transition p) - v t p.1)
        ∂M.jointMarginal π μ t = _
    rw [integral_sub hsum_int hv_int,
      integral_add hcost_int (htr_int.const_mul _),
      integral_const_mul, hfst, hnext]
  have htel :
      ∑ t ∈ Finset.range N, (M.discount : ℝ) ^ t *
          ((M.discount : ℝ) * ∫ s, v (t + 1) s ∂M.stateMarginal π μ (t + 1) -
            ∫ s, v t s ∂M.stateMarginal π μ t) =
        (M.discount : ℝ) ^ N * ∫ s, v N s ∂M.stateMarginal π μ N -
          ∫ s, v 0 s ∂M.stateMarginal π μ 0 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum :
      ∑ t ∈ Finset.range N, (M.discount : ℝ) ^ t *
          ∫ p, (M.actionValue (v (t + 1)) p.1 p.2 - v t p.1) ∂M.jointMarginal π μ t =
        (∑ t ∈ Finset.range N, (M.discount : ℝ) ^ t *
          ∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ t) +
        ∑ t ∈ Finset.range N, (M.discount : ℝ) ^ t *
          ((M.discount : ℝ) * ∫ s, v (t + 1) s ∂M.stateMarginal π μ (t + 1) -
            ∫ s, v t s ∂M.stateMarginal π μ t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hstep t]; ring
  rw [hsum, htel, M.stateMarginal_zero π μ]
  dsimp only [finiteHorizonReturn]
  ring

/-- **Finite-horizon Bellman verification inequality** against every admissible full-history
randomized policy `π`. -/
theorem finiteHorizon_integral_le_return_of_bellman_le [BorelSpace A] [PolishSpace A]
    (N : ℕ) (v : ℕ → BoundedMeasurable S)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hπ : M.IsAdmissiblePolicy π)
    (hbell : ∀ t, t < N → ∀ s a, a ∈ M.admissible s →
      v t s ≤ M.actionValue (v (t + 1)) s a) :
    ∫ s, v 0 s ∂μ ≤ M.finiteHorizonReturn N (v N) π μ := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hG : MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} :=
    M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
      (fun s ↦ (M.isCompact_admissible s).isClosed)
  have htel := M.finiteHorizon_advantage_telescoping N v π μ
  have hnonneg : 0 ≤ ∑ t ∈ Finset.range N, (M.discount : ℝ) ^ t *
      ∫ p, (M.actionValue (v (t + 1)) p.1 p.2 - v t p.1) ∂M.jointMarginal π μ t := by
    refine Finset.sum_nonneg fun t ht ↦ mul_nonneg (pow_nonneg M.discount_nonneg t) ?_
    have hae : ∀ᵐ p ∂M.jointMarginal π μ t, p.2 ∈ M.admissible p.1 := by
      rw [jointMarginal]
      exact (ae_map_iff (f := fun ω : ℕ → S × A ↦ ω t)
        (p := fun p : S × A ↦ p.2 ∈ M.admissible p.1)
        (measurable_pi_apply t).aemeasurable hG).mpr
        (M.ae_admissible_trajectoryMeasure π μ hπ t)
    exact integral_nonneg_of_ae (hae.mono fun p hp ↦
      sub_nonneg.mpr (hbell t (Finset.mem_range.mp ht) p.1 p.2 hp))
  linarith

/-- Exact finite-horizon return evaluation for a nonstationary deterministic Markov policy whose
actions attain the Bellman recursion `Q_{v_{t+1}}(s, f t s) = v t s`. -/
theorem finiteHorizon_return_eq_integral_of_bellman_eq
    (N : ℕ) (v : ℕ → BoundedMeasurable S)
    {f : ℕ → S → A} (hf : ∀ t, Measurable (f t))
    (μ : Measure S) [IsProbabilityMeasure μ]
    (heq : ∀ t, t < N → ∀ s, M.actionValue (v (t + 1)) s (f t s) = v t s) :
    M.finiteHorizonReturn N (v N) (nonstationaryDeterministicPolicy f hf) μ =
      ∫ s, v 0 s ∂μ := by
  let π := nonstationaryDeterministicPolicy f hf
  have htel := M.finiteHorizon_advantage_telescoping N v π μ
  have hzero : ∑ t ∈ Finset.range N, (M.discount : ℝ) ^ t *
      ∫ p, (M.actionValue (v (t + 1)) p.1 p.2 - v t p.1) ∂M.jointMarginal π μ t = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hjm := M.jointMarginal_nonstationary_eq_compProd f hf μ t
    have htr_m : Measurable (fun p : S × A ↦ ∫ s', v (t + 1) s' ∂M.transition p) :=
      ((v (t + 1)).stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition) |>.measurable
    have hm : Measurable (fun p : S × A ↦
        M.actionValue (v (t + 1)) p.1 p.2 - v t p.1) :=
      (M.measurable_cost.add (htr_m.const_mul _)).sub ((v t).measurable.comp measurable_fst)
    have hint : Integrable (fun p : S × A ↦
        M.actionValue (v (t + 1)) p.1 p.2 - v t p.1) (M.jointMarginal π μ t) :=
      Integrable.of_bound hm.aestronglyMeasurable
        (M.costBound + (M.discount : ℝ) * ‖v (t + 1)‖ + ‖v t‖)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (add_le_add
            (M.abs_actionValue_le (v (t + 1)) p.1 p.2) ((v t).abs_apply_le_norm p.1)))
    have hcomp : ∫ p, (M.actionValue (v (t + 1)) p.1 p.2 - v t p.1)
        ∂M.jointMarginal π μ t = 0 := by
      rw [hjm] at hint ⊢
      rw [Measure.integral_compProd hint]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hma : Measurable (fun b : A ↦ M.actionValue (v (t + 1)) s b - v t s) :=
        hm.comp (measurable_const.prodMk measurable_id)
      rw [Kernel.deterministic_apply,
        integral_dirac' (fun b : A ↦ M.actionValue (v (t + 1)) s b - v t s) (f t s)
          hma.stronglyMeasurable]
      simp [heq t (Finset.mem_range.mp ht) s]
    rw [hcomp, mul_zero]
  linarith

section CaratheodoryFinite

variable [BorelSpace A] [PolishSpace A]

/-- Backward-DP optimal value function with `k` stages remaining and terminal cost `g`:
`finiteHorizonOptimalValue hcost_cont hker g k = T^[k] g`. -/
noncomputable def finiteHorizonOptimalValue
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (g : BoundedMeasurable S) (k : ℕ) : BoundedMeasurable S :=
  (M.bellmanOperatorBM hcost_cont hker)^[k] g

/-- **Finite-horizon backward DP optimality & measurable policy existence (`14.10`).** On an
arbitrary measurable state space `S` and Polish Borel action space `A`, for every horizon `N` and
terminal cost `g : BoundedMeasurable S`, there exists a measurable admissible nonstationary
deterministic Markov policy `f* : ℕ → S → A` attaining `∫ (T^[N] g) dμ` and beating
**every** admissible full-history randomized policy `π` for every initial probability measure `μ`
[puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 4.4.2" (relation := generalizes)]
theorem finiteHorizon_backward_dp_optimal
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (N : ℕ) (g : BoundedMeasurable S) :
    ∃ (f : ℕ → S → A) (hf : ∀ t, Measurable (f t)),
      (∀ t s, f t s ∈ M.admissible s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.finiteHorizonReturn N g (nonstationaryDeterministicPolicy f hf) μ =
          ∫ s, M.finiteHorizonOptimalValue hcost_cont hker g N s ∂μ) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure S) [IsProbabilityMeasure μ],
        M.IsAdmissiblePolicy π →
        M.finiteHorizonReturn N g (nonstationaryDeterministicPolicy f hf) μ ≤
          M.finiteHorizonReturn N g π μ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  let T := M.bellmanOperatorBM hcost_cont hker
  let v : ℕ → BoundedMeasurable S := fun t ↦ T^[N - t] g
  have hvN : v N = g := by dsimp only [v]; simp
  have hstep_eq (t : ℕ) (ht : t < N) : v t = T (v (t + 1)) := by
    dsimp only [v]
    have hsub : N - t = (N - (t + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply']
  have hex (t : ℕ) : ∃ (ft : S → A), Measurable ft ∧
      (∀ s, ft s ∈ M.admissible s) ∧
      (t < N → ∀ s, M.actionValue (v (t + 1)) s (ft s) = v t s) := by
    by_cases ht : t < N
    · obtain ⟨ft, hft, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
        M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
        (M.actionValue_measurable_left (v (t + 1)))
        (M.continuous_actionValue_right hcost_cont hker (v (t + 1)))
      refine ⟨ft, hft, fun s ↦ (hmin s).1, fun _ s ↦ (hmin s).2.trans ?_⟩
      exact (congrArg (fun u : BoundedMeasurable S ↦ u s) (hstep_eq t ht)).symm
    · obtain ⟨ft, hft, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
        M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
        (fun _ ↦ measurable_const : ∀ a : A, Measurable fun _ : S ↦ (0 : ℝ))
        (fun _ ↦ continuous_const)
      exact ⟨ft, hft, fun s ↦ (hmin s).1, fun h ↦ absurd h ht⟩
  choose f hf hmem hsel using hex
  have hret (μ : Measure S) [IsProbabilityMeasure μ] :
      M.finiteHorizonReturn N g (nonstationaryDeterministicPolicy f hf) μ =
        ∫ s, M.finiteHorizonOptimalValue hcost_cont hker g N s ∂μ := by
    have h := M.finiteHorizon_return_eq_integral_of_bellman_eq N v hf μ
      (fun t ht s ↦ hsel t ht s)
    rw [hvN] at h
    exact h
  refine ⟨f, hf, hmem, hret, ?_⟩
  intro π _ _ μ _ hπ
  rw [hret μ]
  have hbell : ∀ t, t < N → ∀ s a, a ∈ M.admissible s →
      v t s ≤ M.actionValue (v (t + 1)) s a := by
    intro t ht s a ha
    have hv_eq := congrArg (fun u : BoundedMeasurable S ↦ u s) (hstep_eq t ht)
    rw [hv_eq]
    exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
      (M.continuous_actionValue_right hcost_cont hker (v (t + 1)) s).continuousOn).bddBelow
      ⟨a, ha, rfl⟩
  have h := M.finiteHorizon_integral_le_return_of_bellman_le N v π μ hπ hbell
  rw [hvN] at h
  exact h

/-! ### Part 2: Finite-horizon truncation & Lipschitz value regularity (`14.12`) -/

/-- **Optimal finite-horizon value truncation bound (`14.12`)**:
`‖T^[N] g - v*‖ ≤ γ^N ‖g - v*‖` [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.3.1" (relation := generalizes)]
theorem finiteHorizonOptimalValue_sub_optimalValue_le
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (g : BoundedMeasurable S) (N : ℕ) :
    ‖M.finiteHorizonOptimalValue hcost_cont hker g N - M.optimalValueBM hcost_cont hker‖ ≤
      (M.discount : ℝ) ^ N * ‖g - M.optimalValueBM hcost_cont hker‖ := by
  induction N with
  | zero => simp [finiteHorizonOptimalValue]
  | succ n ih =>
    have hstep : M.finiteHorizonOptimalValue hcost_cont hker g (n + 1) -
        M.optimalValueBM hcost_cont hker =
        M.bellmanOperatorBM hcost_cont hker (M.finiteHorizonOptimalValue hcost_cont hker g n) -
          M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker) := by
      simp [finiteHorizonOptimalValue, Function.iterate_succ_apply',
        M.optimalValueBM_fixed hcost_cont hker]
    have hc := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul
      (M.finiteHorizonOptimalValue hcost_cont hker g n) (M.optimalValueBM hcost_cont hker)
    rw [dist_eq_norm, dist_eq_norm] at hc
    rw [hstep]
    calc
      ‖M.bellmanOperatorBM hcost_cont hker (M.finiteHorizonOptimalValue hcost_cont hker g n) -
          M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker)‖
          ≤ (M.discount : ℝ) * ‖M.finiteHorizonOptimalValue hcost_cont hker g n -
              M.optimalValueBM hcost_cont hker‖ := hc
      _ ≤ (M.discount : ℝ) *
            ((M.discount : ℝ) ^ n * ‖g - M.optimalValueBM hcost_cont hker‖) :=
        mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = (M.discount : ℝ) ^ (n + 1) * ‖g - M.optimalValueBM hcost_cont hker‖ := by ring

end CaratheodoryFinite

/-- **Uniform `O(γ^N)` finite-horizon truncation error (`14.12`)** against **every** full-history
randomized policy `π` and every terminal cost `g : BoundedMeasurable S` [puterman1994]. -/
@[main_result, cite puterman1994 "Section 4.1 and Chapter 6" (relation := generalizes)]
theorem finiteHorizonReturn_sub_discountedReturn_le
    (N : ℕ) (g : BoundedMeasurable S)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    |M.finiteHorizonReturn N g π μ - M.discountedReturn π μ| ≤
      (M.discount : ℝ) ^ N * (‖g‖ + M.costBound / (1 - (M.discount : ℝ))) := by
  let term : ℕ → ℝ := fun k ↦
    (M.discount : ℝ) ^ k * ∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ k
  have hbound (k : ℕ) : |term k| ≤ (M.discount : ℝ) ^ k * M.costBound := by
    dsimp only [term]
    rw [abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg k)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.discount_nonneg k)
    calc
      |∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ k|
          = ‖∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p, ‖M.cost p.1 p.2‖ ∂M.jointMarginal π μ k :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _p, M.costBound ∂M.jointMarginal π μ k :=
        integral_mono
          (Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
            (Eventually.of_forall fun p ↦ by
              change ‖M.cost p.1 p.2‖ ≤ M.costBound
              rw [Real.norm_eq_abs]
              exact M.abs_cost_le_costBound p.1 p.2)).norm
          (integrable_const _)
          (fun p ↦ by simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound p.1 p.2)
      _ = M.costBound := by simp
  have hs_abs : Summable (fun k : ℕ ↦ (M.discount : ℝ) ^ k * M.costBound) :=
    (summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_right M.costBound
  have hs_term : Summable term :=
    Summable.of_norm_bounded hs_abs fun k ↦ by simpa only [Real.norm_eq_abs] using hbound k
  have hstage (k : ℕ) :
      M.stageCost π μ k = ∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ k := by
    rw [stageCost, jointMarginal,
      integral_map (measurable_pi_apply k).aemeasurable M.measurable_cost.aestronglyMeasurable]
  have hsplit : M.discountedReturn π μ =
      (∑ k ∈ Finset.range N, term k) + ∑' k : ℕ, term (k + N) := by
    rw [discountedReturn]
    simp_rw [hstage]
    exact (hs_term.sum_add_tsum_nat_add N).symm
  have hdiff : M.finiteHorizonReturn N g π μ - M.discountedReturn π μ =
      (M.discount : ℝ) ^ N * ∫ s, g s ∂M.stateMarginal π μ N -
        ∑' k : ℕ, term (k + N) := by
    rw [hsplit]
    dsimp only [finiteHorizonReturn, term]
    ring
  have htail_le : |∑' k : ℕ, term (k + N)| ≤
      (M.discount : ℝ) ^ N * (M.costBound / (1 - (M.discount : ℝ))) := by
    have h1 : ‖∑' k : ℕ, term (k + N)‖ ≤
        ∑' k : ℕ, (M.discount : ℝ) ^ (k + N) * M.costBound :=
      norm_tsum_le_tsum_norm (hs_term.comp_injective (add_left_injective N)).norm |>.trans
        (Summable.tsum_le_tsum
          (fun k ↦ by
            change ‖term (k + N)‖ ≤ (M.discount : ℝ) ^ (k + N) * M.costBound
            rw [Real.norm_eq_abs]
            exact hbound (k + N))
          (hs_term.comp_injective (add_left_injective N)).norm
          (hs_abs.comp_injective (add_left_injective N)))
    have h2 : ∑' k : ℕ, (M.discount : ℝ) ^ (k + N) * M.costBound =
        (M.discount : ℝ) ^ N * (M.costBound / (1 - (M.discount : ℝ))) := by
      have hfac (k : ℕ) : (M.discount : ℝ) ^ (k + N) * M.costBound =
          ((M.discount : ℝ) ^ N * M.costBound) * (M.discount : ℝ) ^ k := by
        rw [pow_add]; ring
      simp_rw [hfac]
      rw [tsum_mul_left,
        tsum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real]
      ring
    simpa only [Real.norm_eq_abs, h2] using h1
  have hg_le : |(M.discount : ℝ) ^ N * ∫ s, g s ∂M.stateMarginal π μ N| ≤
      (M.discount : ℝ) ^ N * ‖g‖ := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    exact mul_le_mul_of_nonneg_left (g.abs_integral_le_norm _) (pow_nonneg M.discount_nonneg N)
  rw [hdiff]
  calc
    |(M.discount : ℝ) ^ N * ∫ s, g s ∂M.stateMarginal π μ N - ∑' k : ℕ, term (k + N)|
        ≤ |(M.discount : ℝ) ^ N * ∫ s, g s ∂M.stateMarginal π μ N| +
            |∑' k : ℕ, term (k + N)| := abs_sub _ _
    _ ≤ (M.discount : ℝ) ^ N * ‖g‖ +
          (M.discount : ℝ) ^ N * (M.costBound / (1 - (M.discount : ℝ))) :=
      add_le_add hg_le htail_le
    _ = (M.discount : ℝ) ^ N * (‖g‖ + M.costBound / (1 - (M.discount : ℝ))) := by ring

/-- **Lipschitz regularity of the optimal value function (`14.12`)** on any metric measurable
state space `(S, d)` with constant compact action correspondence `Γ(s) ≡ Γ₀`, under
`L_c`-Lipschitz cost and `L_P`-Lipschitz transitions in the `1`-Lipschitz dual
(Kantorovich–Rubinstein) distance satisfying `γ L_P < 1`: `v*` is
`(L_c / (1 - γ L_P))`-Lipschitz [puterman1994]. This differs from [puterman1994] by
formulating transition Lipschitzness directly via the `1`-Lipschitz dual expectation inequality
over arbitrary metric measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.11.6" (relation := adapted)]
theorem optimalValue_lipschitz_of_wasserstein
    [MetricSpace S] [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {Γ₀ : Set A} (hΓ : ∀ s, M.admissible s = Γ₀)
    {Lc LP : ℝ} (hLc : 0 ≤ Lc) (hβ : (M.discount : ℝ) * LP < 1)
    (hcost_lip : ∀ s s' a, a ∈ Γ₀ → |M.cost s a - M.cost s' a| ≤ Lc * dist s s')
    (hker_lip : ∀ (v : BoundedMeasurable S) (L : ℝ), 0 ≤ L →
      (∀ s s', |v s - v s'| ≤ L * dist s s') →
      ∀ s s' a, a ∈ Γ₀ →
        |∫ y, v y ∂M.transition (s, a) - ∫ y, v y ∂M.transition (s', a)| ≤
          LP * L * dist s s') :
    ∀ s s',
      |M.optimalValueBM hcost_cont hker s - M.optimalValueBM hcost_cont hker s'| ≤
        (Lc / (1 - (M.discount : ℝ) * LP)) * dist s s' := by
  let L := Lc / (1 - (M.discount : ℝ) * LP)
  have hpos : 0 < 1 - (M.discount : ℝ) * LP := sub_pos.mpr hβ
  have hL_nn : 0 ≤ L := div_nonneg hLc hpos.le
  let T := M.bellmanOperatorBM hcost_cont hker
  have hpres : ∀ v : BoundedMeasurable S,
      (∀ s s', |v s - v s'| ≤ L * dist s s') →
      ∀ s s', |T v s - T v s'| ≤ L * dist s s' := by
    intro v hv s s'
    have hcoeff : Lc + (M.discount : ℝ) * (LP * L) = L := by
      dsimp only [L]; field_simp [hpos.ne']; ring
    have hQ (a : A) (ha : a ∈ Γ₀) :
        |M.actionValue v s a - M.actionValue v s' a| ≤ L * dist s s' := by
      have hdiff : M.actionValue v s a - M.actionValue v s' a =
          (M.cost s a - M.cost s' a) +
            (M.discount : ℝ) *
              (∫ y, v y ∂M.transition (s, a) - ∫ y, v y ∂M.transition (s', a)) := by
        dsimp only [actionValue]; ring
      rw [hdiff]
      calc
        |(M.cost s a - M.cost s' a) +
            (M.discount : ℝ) *
              (∫ y, v y ∂M.transition (s, a) - ∫ y, v y ∂M.transition (s', a))|
            ≤ |M.cost s a - M.cost s' a| +
                (M.discount : ℝ) *
                  |∫ y, v y ∂M.transition (s, a) - ∫ y, v y ∂M.transition (s', a)| := by
              have h := abs_add_le (M.cost s a - M.cost s' a)
                ((M.discount : ℝ) *
                  (∫ y, v y ∂M.transition (s, a) - ∫ y, v y ∂M.transition (s', a)))
              rwa [abs_mul, abs_of_nonneg M.discount_nonneg] at h
        _ ≤ Lc * dist s s' + (M.discount : ℝ) * (LP * L * dist s s') :=
          add_le_add (hcost_lip s s' a ha)
            (mul_le_mul_of_nonneg_left (hker_lip v L hL_nn hv s s' a ha) M.discount_nonneg)
        _ = (Lc + (M.discount : ℝ) * (LP * L)) * dist s s' := by ring
        _ = L * dist s s' := by rw [hcoeff]
    have hcs : ContinuousOn (M.actionValue v s) Γ₀ :=
      (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
    have hcs' : ContinuousOn (M.actionValue v s') Γ₀ :=
      (M.continuous_actionValue_right hcost_cont hker v s').continuousOn
    have hne : Γ₀.Nonempty := by
      have ⟨a, ha⟩ := M.nonempty_admissible s
      exact ⟨a, by rwa [← hΓ s]⟩
    have hcp : IsCompact Γ₀ := by rw [← hΓ s]; exact M.isCompact_admissible s
    obtain ⟨a, ha, hmina⟩ := hcp.exists_isMinOn hne hcs
    obtain ⟨a', ha', hmina'⟩ := hcp.exists_isMinOn hne hcs'
    have hTs : T v s = M.actionValue v s a := by
      change sInf (M.actionValue v s '' M.admissible s) = M.actionValue v s a
      rw [hΓ s]
      exact (show IsLeast (M.actionValue v s '' Γ₀) (M.actionValue v s a) from
        ⟨⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmina hb⟩).csInf_eq
    have hTs' : T v s' = M.actionValue v s' a' := by
      change sInf (M.actionValue v s' '' M.admissible s') = M.actionValue v s' a'
      rw [hΓ s']
      exact (show IsLeast (M.actionValue v s' '' Γ₀) (M.actionValue v s' a') from
        ⟨⟨a', ha', rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmina' hb⟩).csInf_eq
    have hle1 : T v s ≤ M.actionValue v s a' := by
      change sInf (M.actionValue v s '' M.admissible s) ≤ _
      rw [hΓ s]
      exact csInf_le (hcp.image_of_continuousOn hcs).bddBelow ⟨a', ha', rfl⟩
    have hle2 : T v s' ≤ M.actionValue v s' a := by
      change sInf (M.actionValue v s' '' M.admissible s') ≤ _
      rw [hΓ s']
      exact csInf_le (hcp.image_of_continuousOn hcs').bddBelow ⟨a, ha, rfl⟩
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(abs_sub_le_iff.mp (hQ a' ha')).1],
           by linarith [(abs_sub_le_iff.mp (hQ a ha)).2]⟩
  have hind : ∀ n : ℕ, ∀ s s', |T^[n] 0 s - T^[n] 0 s'| ≤ L * dist s s' := by
    intro n
    induction n with
    | zero => intro s s'; simp [mul_nonneg hL_nn dist_nonneg]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hpres (T^[n] 0) ih
  have htend : Tendsto (fun n ↦ T^[n] 0) atTop (𝓝 (M.optimalValueBM hcost_cont hker)) :=
    (M.bellmanOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint 0
  have hpt (x : S) :
      Tendsto (fun n ↦ T^[n] 0 x) atTop (𝓝 (M.optimalValueBM hcost_cont hker x)) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend ε hε
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq]
      have h1 := (T^[n] 0 - M.optimalValueBM hcost_cont hker).abs_apply_le_norm x
      exact lt_of_le_of_lt h1 (by simpa only [dist_eq_norm] using hN n hn)⟩
  intro s s'
  have hsub : Tendsto (fun n ↦ |T^[n] 0 s - T^[n] 0 s'|) atTop
      (𝓝 |M.optimalValueBM hcost_cont hker s - M.optimalValueBM hcost_cont hker s'|) :=
    ((hpt s).sub (hpt s')).abs
  exact le_of_tendsto hsub (Eventually.of_forall fun n ↦ hind n s s')

/-! ### Part 3: Advantage function identities and optimality characterization (`14.14`) -/

section AdvantageCharacterization

variable [BorelSpace A] [PolishSpace A]

/-- Optimal advantage function `A*(s, a) = Q_{v*}(s, a) - v*(s)` under cost minimization. -/
noncomputable def optimalAdvantageBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (s : S) (a : A) : ℝ :=
  M.actionValue (M.optimalValueBM hcost_cont hker) s a - M.optimalValueBM hcost_cont hker s

/-- **Optimality characterization via nonnegativity of the policy advantage (`14.14`).**
Under cost minimization, an admissible stationary randomized policy `κ` attains `v*` if and only
if its advantage function satisfies `0 ≤ A^κ(s, a)` for every state `s` and admissible action
`a ∈ M.admissible s` [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.6" (relation := generalizes)]
theorem optimal_iff_policyAdvantage_nonneg
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (κ : Kernel S A) [IsMarkovKernel κ] (hκ : M.IsAdmissibleStationary κ) :
    M.policyValueBM κ = M.optimalValueBM hcost_cont hker ↔
      ∀ s a, a ∈ M.admissible s → 0 ≤ M.policyAdvantageBM κ s a := by
  constructor
  · intro heq s a ha
    dsimp only [policyAdvantageBM]
    rw [heq]
    have hfix : M.bellmanFun (M.optimalValueBM hcost_cont hker) s =
        M.optimalValueBM hcost_cont hker s :=
      congrArg (fun u : BoundedMeasurable S ↦ u s) (M.optimalValueBM_fixed hcost_cont hker)
    have hle : M.bellmanFun (M.optimalValueBM hcost_cont hker) s ≤
        M.actionValue (M.optimalValueBM hcost_cont hker) s a :=
      csInf_le ((M.isCompact_admissible s).image_of_continuousOn
        (M.continuous_actionValue_right hcost_cont hker
          (M.optimalValueBM hcost_cont hker) s).continuousOn).bddBelow ⟨a, ha, rfl⟩
    linarith
  · intro hnn
    have hle_T : M.policyValueBM κ ≤
        M.bellmanOperatorBM hcost_cont hker (M.policyValueBM κ) := by
      intro s
      refine le_csInf ((M.nonempty_admissible s).image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact sub_nonneg.mp (hnn s a ha)
    have hT_le : M.bellmanOperatorBM hcost_cont hker (M.policyValueBM κ) ≤
        M.policyValueBM κ := by
      intro s
      have hfix : M.policyValueBM κ s =
          ∫ a, M.actionValue (M.policyValueBM κ) s a ∂κ s :=
        (congrArg (fun u : BoundedMeasurable S ↦ u s) (M.policyValueBM_fixed κ)).symm
      have hae : ∀ᵐ a ∂κ s, a ∈ M.admissible s := by
        rw [ae_iff]
        have hcomp : {a : A | a ∉ M.admissible s} = (M.admissible s)ᶜ := rfl
        rw [hcomp, measure_compl (M.isCompact_admissible s).isClosed.measurableSet
          (measure_ne_top _ _), hκ s, measure_univ, tsub_self]
      rw [hfix]
      calc
        M.bellmanOperatorBM hcost_cont hker (M.policyValueBM κ) s
            = ∫ _a, M.bellmanOperatorBM hcost_cont hker (M.policyValueBM κ) s ∂κ s := by simp
        _ ≤ ∫ a, M.actionValue (M.policyValueBM κ) s a ∂κ s :=
          integral_mono_ae (integrable_const _)
            (M.integrable_actionValue_kernel κ (M.policyValueBM κ) s)
            (hae.mono fun a ha ↦ csInf_le ((M.isCompact_admissible s).image_of_continuousOn
              (M.continuous_actionValue_right hcost_cont hker
                (M.policyValueBM κ) s).continuousOn).bddBelow ⟨a, ha, rfl⟩)
    exact (M.bellmanOperatorBM_contracting hcost_cont hker).fixedPoint_unique
      (le_antisymm hT_le hle_T)

/-- **Optimality characterization via vanishing expected optimal advantage (`14.14`).**
An admissible stationary randomized policy `κ` attains `v*` if and only if
`∀ s, ∫ a, A*(s, a) ∂κ s = 0` [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.6" (relation := generalizes)]
theorem optimal_policy_iff_optimalAdvantage_zero_ae
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (κ : Kernel S A) [IsMarkovKernel κ] :
    M.policyValueBM κ = M.optimalValueBM hcost_cont hker ↔
      ∀ s, ∫ a, M.optimalAdvantageBM hcost_cont hker s a ∂κ s = 0 := by
  set vstar := M.optimalValueBM hcost_cont hker
  have heq_iff : (∀ s, ∫ a, M.optimalAdvantageBM hcost_cont hker s a ∂κ s = 0) ↔
      M.policyOperatorBM κ vstar = vstar := by
    constructor
    · intro h
      ext s
      have hs := h s
      dsimp only [optimalAdvantageBM] at hs
      rw [integral_sub (M.integrable_actionValue_kernel κ vstar s) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_eq_zero] at hs
      exact hs
    · intro h s
      have hs := congrArg (fun u : BoundedMeasurable S ↦ u s) h
      dsimp only [optimalAdvantageBM]
      rw [integral_sub (M.integrable_actionValue_kernel κ vstar s) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_eq_zero]
      exact hs
  rw [heq_iff]
  constructor
  · intro h; rw [← h]; exact M.policyValueBM_fixed κ
  · intro h; exact ((M.policyOperatorBM_contracting κ).fixedPoint_unique h).symm

end AdvantageCharacterization

/-- **Quantitative one-step policy improvement bound (`14.14`).** If an alternative stationary
policy `κ'` improves expected advantage pointwise by at least `ε`
(`∫ A^κ(s, a) ∂κ'(s) ≤ -ε`), then `V^{κ'}(μ) - V^κ(μ) ≤ -(1 - γ)⁻¹ ε` for every
initial law `μ` [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, policy evaluation and improvement"
  (relation := generalizes)]
theorem one_step_policy_improvement_advantage_le
    (κ κ' : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (μ : Measure S) [IsProbabilityMeasure μ] {ε : ℝ}
    (hadv : ∀ s, ∫ a, M.policyAdvantageBM κ s a ∂κ' s ≤ -ε) :
    M.discountedReturn (stationaryPolicy κ') μ - M.discountedReturn (stationaryPolicy κ) μ ≤
      -(1 - (M.discount : ℝ))⁻¹ * ε := by
  rw [M.performance_difference_stationary κ κ' μ]
  have hint_m : Measurable (fun s ↦ ∫ a, M.policyAdvantageBM κ s a ∂κ' s) :=
    ((M.measurable_policyAdvantageBM κ).stronglyMeasurable.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).integral_kernel_prod_right'
        (κ := κ'.comap Prod.fst measurable_fst) |>.measurable.comp
          ((measurable_id (α := S)).prodMk (measurable_id (α := S)))
  let hbound := M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖
  have hint : Integrable (fun s ↦ ∫ a, M.policyAdvantageBM κ s a ∂κ' s)
      (M.stateOccupationMeasure (stationaryPolicy κ') μ) :=
    Integrable.of_bound hint_m.aestronglyMeasurable hbound
      (Eventually.of_forall fun s ↦ by
        calc
          ‖∫ a, M.policyAdvantageBM κ s a ∂κ' s‖
              ≤ ∫ a, ‖M.policyAdvantageBM κ s a‖ ∂κ' s :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _a, hbound ∂κ' s :=
            integral_mono
              (Integrable.of_bound
                ((M.measurable_policyAdvantageBM κ).comp
                  (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                hbound (Eventually.of_forall fun a ↦ by
                  change ‖M.policyAdvantageBM κ s a‖ ≤ hbound
                  rw [Real.norm_eq_abs]
                  exact M.abs_policyAdvantageBM_le κ s a)).norm
              (integrable_const _)
              (fun a ↦ by
                change ‖M.policyAdvantageBM κ s a‖ ≤ hbound
                rw [Real.norm_eq_abs]
                exact M.abs_policyAdvantageBM_le κ s a)
          _ = hbound := by simp)
  have hle : ∫ s, (∫ a, M.policyAdvantageBM κ s a ∂κ' s)
        ∂M.stateOccupationMeasure (stationaryPolicy κ') μ ≤ -ε := by
    calc
      ∫ s, (∫ a, M.policyAdvantageBM κ s a ∂κ' s)
          ∂M.stateOccupationMeasure (stationaryPolicy κ') μ
          ≤ ∫ _s, (-ε) ∂M.stateOccupationMeasure (stationaryPolicy κ') μ :=
        integral_mono hint (integrable_const _) hadv
      _ = -ε := by simp
  have hpos := inv_nonneg.mpr M.one_sub_discount_pos.le
  calc
    (1 - (M.discount : ℝ))⁻¹ * ∫ s, (∫ a, M.policyAdvantageBM κ s a ∂κ' s)
        ∂M.stateOccupationMeasure (stationaryPolicy κ') μ
        ≤ (1 - (M.discount : ℝ))⁻¹ * (-ε) := mul_le_mul_of_nonneg_left hle hpos
    _ = -(1 - (M.discount : ℝ))⁻¹ * ε := by ring

end OptimizationDynamics.GeneralMDP

namespace OptimizationDynamics.WeightedMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : WeightedMDP S A)

private lemma measurable_integral_kernel_gen {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (K : Kernel α β) [IsMarkovKernel K] {f : β → ℝ}
    (hf : Measurable f) :
    Measurable (fun x : α ↦ ∫ y, f y ∂K x) :=
  ((hf.stronglyMeasurable.comp_measurable
    (measurable_snd (α := α × α))).integral_kernel_prod_right'
    (κ := K.comap Prod.fst measurable_fst)).measurable.comp
      ((measurable_id (α := α)).prodMk (measurable_id (α := α)))

private lemma measurable_cost_kernel_gen {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {c : α → β → ℝ}
    (hc : Measurable (Function.uncurry c)) :
    Measurable (fun x : α ↦ ∫ y, c x y ∂κ x) :=
  (hc.stronglyMeasurable.comp_measurable
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).integral_kernel_prod_right'
      (κ := κ.comap Prod.fst measurable_fst) |>.measurable.comp
        ((measurable_id (α := α)).prodMk (measurable_id (α := α)))

private lemma weighted_policyTransition_eq_bind (M : WeightedMDP S A) (κ : Kernel S A)
    [IsMarkovKernel κ] (s : S) :
    M.policyTransition κ s =
      (M.transition.comap (Prod.mk s) measurable_prodMk_left) ∘ₘ κ s := by
  ext B hB
  rw [WeightedMDP.policyTransition, Kernel.comp_apply' _ _ _ hB, Kernel.prod_apply,
    Measure.bind_apply hB (M.transition.comap _ _).aemeasurable,
    Kernel.id_apply, lintegral_prod _ (M.transition.measurable_coe hB).aemeasurable,
    lintegral_dirac' s ((M.transition.measurable_coe hB).lintegral_prod_right')]
  rfl

/-- **Exact Neumann series representation of `v^κ` in unbounded `V`-weighted spaces (`14.12`).**
For any Markov kernel `κ : Kernel S A`, defining the linear transition operator
`(P_κ v)(s) = ∫ v(s') dP_κ(s)(s')` and stage-cost function `c_κ(s) = ∫ c(s, a) dκ(s)(a)`,
the weighted policy value satisfies `v^κ(s) = ∑_{n=0}^∞ γ^n (P_κ^n c_κ)(s)` with absolute
summability `∑_{n=0}^∞ γ^n |(P_κ^n c_κ)(s)| ≤ (C / (1 - γ α)) w(s)` [puterman1994].
This differs from [puterman1994] by establishing the Neumann series over arbitrary measurable
state and action spaces. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := adapted)]
theorem weightedPolicyValue_eq_tsum (κ : Kernel S A) [IsMarkovKernel κ] :
    ∃ (cκ : WeightedMeasurable M.weight)
      (Pκ : WeightedMeasurable M.weight → WeightedMeasurable M.weight),
      (∀ s, cκ s = ∫ a, M.cost s a ∂κ s) ∧
      (∀ v s, Pκ v s = ∫ s', v s' ∂M.policyTransition κ s) ∧
      (∀ s, Summable (fun n : ℕ ↦ (M.discount : ℝ) ^ n * |(Pκ^[n] cκ) s|)) ∧
      (∀ s, M.weightedPolicyValue κ s =
        ∑' n : ℕ, (M.discount : ℝ) ^ n * (Pκ^[n] cκ) s) := by
  let cκ : WeightedMeasurable M.weight :=
    { toFun := fun s ↦ ∫ a, M.cost s a ∂κ s
      measurable_toFun := measurable_cost_kernel_gen κ M.measurable_cost
      exists_bound := ⟨M.costBound, fun s ↦ by
        have hint : Integrable (fun a ↦ M.cost s a) (κ s) :=
          Integrable.of_bound
            (M.measurable_cost.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (M.costBound * M.weight s)
            (Eventually.of_forall fun a ↦ by
              simpa only [Real.norm_eq_abs] using M.abs_cost_le s a)
        calc
          |∫ a, M.cost s a ∂κ s| = ‖∫ a, M.cost s a ∂κ s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.cost s a‖ ∂κ s := norm_integral_le_integral_norm _
          _ ≤ ∫ _a, M.costBound * M.weight s ∂κ s :=
            integral_mono hint.norm (integrable_const _)
              (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_cost_le s a)
          _ = M.costBound * M.weight s := by simp⟩ }
  have hcomp_eq (s : S) := weighted_policyTransition_eq_bind M κ s
  have hint_w (s : S) : Integrable (M.weight : S → ℝ) (M.policyTransition κ s) := by
    let Ks : Kernel A S := M.transition.comap (Prod.mk s) measurable_prodMk_left
    have hcomp : M.policyTransition κ s = Ks ∘ₘ κ s := hcomp_eq s
    rw [hcomp]
    refine ⟨M.weight.measurable.aestronglyMeasurable, ?_⟩
    change ∫⁻ s', ‖M.weight s'‖ₑ ∂(Ks ∘ₘ κ s) < ∞
    rw [Measure.lintegral_bind Ks.aemeasurable M.weight.measurable.enorm.aemeasurable]
    calc
      ∫⁻ a, (∫⁻ s', ‖M.weight s'‖ₑ ∂Ks a) ∂κ s
          ≤ ∫⁻ _a, ENNReal.ofReal ((M.drift : ℝ) * M.weight s) ∂κ s := by
        refine lintegral_mono fun a ↦ ?_
        have h1 := M.integral_weight_le s a
        have heq : ∫⁻ s', ‖M.weight s'‖ₑ ∂M.transition (s, a) =
            ENNReal.ofReal (∫ s', M.weight s' ∂M.transition (s, a)) := by
          rw [ofReal_integral_eq_lintegral_ofReal (M.integrable_weight s a)
            (Eventually.of_forall fun s' ↦ M.weight.nonneg s')]
          refine lintegral_congr fun s' ↦ ?_
          rw [Real.enorm_eq_ofReal (M.weight.nonneg s')]
        change ∫⁻ s', ‖M.weight s'‖ₑ ∂M.transition (s, a) ≤ _
        rw [heq]
        exact ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal ((M.drift : ℝ) * M.weight s) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hdrift_w (s : S) :
      ∫ s', M.weight s' ∂M.policyTransition κ s ≤ (M.drift : ℝ) * M.weight s := by
    let Ks : Kernel A S := M.transition.comap (Prod.mk s) measurable_prodMk_left
    have hcomp : M.policyTransition κ s = Ks ∘ₘ κ s := hcomp_eq s
    have hi : Integrable (M.weight : S → ℝ) (Ks ∘ₘ κ s) := by
      rw [← hcomp]; exact hint_w s
    rw [hcomp, GeneralMDP.integral_bind_kernel Ks (κ s) hi]
    have hm_int : Measurable (fun a ↦ ∫ s', M.weight s' ∂Ks a) :=
      ((M.weight.measurable.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp (measurable_const.prodMk measurable_id)
    have haint : Integrable (fun a ↦ ∫ s', M.weight s' ∂Ks a) (κ s) :=
      Integrable.of_bound hm_int.aestronglyMeasurable ((M.drift : ℝ) * M.weight s)
        (Eventually.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s' ↦ M.weight.nonneg s')]
          exact M.integral_weight_le s a)
    calc
      ∫ a, (∫ s', M.weight s' ∂Ks a) ∂κ s
          ≤ ∫ _a, (M.drift : ℝ) * M.weight s ∂κ s :=
        integral_mono haint (integrable_const _) (fun a ↦ M.integral_weight_le s a)
      _ = (M.drift : ℝ) * M.weight s := by simp
  let Pκ : WeightedMeasurable M.weight → WeightedMeasurable M.weight := fun v ↦
    { toFun := fun s ↦ ∫ s', v s' ∂M.policyTransition κ s
      measurable_toFun := measurable_integral_kernel_gen (M.policyTransition κ) v.measurable
      exists_bound := ⟨‖v‖ * (M.drift : ℝ), fun s ↦
        (v.abs_integral_le_norm_mul_integral_weight (hint_w s)).trans <|
          (mul_le_mul_of_nonneg_left (hdrift_w s) (norm_nonneg v)).trans_eq (by ring)⟩ }
  have hPκ_lin (u v : WeightedMeasurable M.weight) : Pκ (u + v) = Pκ u + Pκ v := by
    ext s
    exact integral_add (u.integrable_of_weight_integrable (hint_w s))
      (v.integrable_of_weight_integrable (hint_w s))
  have hPκ_smul (r : ℝ) (v : WeightedMeasurable M.weight) : Pκ (r • v) = r • Pκ v := by
    ext s
    exact integral_const_mul r (fun s' ↦ v s')
  have hT_eq (v : WeightedMeasurable M.weight) :
      M.weightedPolicyOperator κ v = cκ + (M.discount : ℝ) • Pκ v := by
    ext s
    let Ks : Kernel A S := M.transition.comap (Prod.mk s) measurable_prodMk_left
    have hcomp : M.policyTransition κ s = Ks ∘ₘ κ s := hcomp_eq s
    have hc_m : Measurable (fun a : A ↦ M.cost s a) :=
      M.measurable_cost.comp (measurable_const.prodMk measurable_id)
    have hc_int : Integrable (fun a ↦ M.cost s a) (κ s) :=
      Integrable.of_bound hc_m.aestronglyMeasurable
        (M.costBound * M.weight s)
        (Eventually.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le s a)
    have htr_m : Measurable (fun a ↦ ∫ s', v s' ∂M.transition (s, a)) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp (measurable_const.prodMk measurable_id)
    have htr_int : Integrable (fun a ↦ ∫ s', v s' ∂M.transition (s, a)) (κ s) :=
      Integrable.of_bound htr_m.aestronglyMeasurable (‖v‖ * (M.drift : ℝ) * M.weight s)
        (Eventually.of_forall fun a ↦ by
          rw [Real.norm_eq_abs]
          exact (v.abs_integral_le_norm_mul_integral_weight (M.integrable_weight s a)).trans <|
            (mul_le_mul_of_nonneg_left (M.integral_weight_le s a) (norm_nonneg v)).trans_eq
              (by ring))
    have hbind : ∫ s', v s' ∂M.policyTransition κ s =
        ∫ a, (∫ s', v s' ∂M.transition (s, a)) ∂κ s := by
      rw [hcomp]
      exact GeneralMDP.integral_bind_kernel Ks (κ s)
        (by rw [← hcomp]; exact v.integrable_of_weight_integrable (hint_w s))
    have hcκ_eq : cκ s = ∫ a, M.cost s a ∂κ s := rfl
    have hPκ_eq : Pκ v s = ∫ a, (∫ s', v s' ∂M.transition (s, a)) ∂κ s := hbind
    rw [weightedPolicyOperator_apply, WeightedMeasurable.add_apply,
      WeightedMeasurable.smul_apply, hcκ_eq, hPκ_eq]
    dsimp only [actionValue]
    rw [integral_add hc_int (htr_int.const_mul _), integral_const_mul]
  have hnorm_Pκ (v : WeightedMeasurable M.weight) : ‖Pκ v‖ ≤ (M.drift : ℝ) * ‖v‖ := by
    rw [WeightedMeasurable.norm_le_iff (mul_nonneg M.drift_nonneg (norm_nonneg v))]
    intro s
    exact (v.abs_integral_le_norm_mul_integral_weight (hint_w s)).trans <|
      (mul_le_mul_of_nonneg_left (hdrift_w s) (norm_nonneg v)).trans_eq (by ring)
  have hnorm_iter (n : ℕ) :
      ‖Pκ^[n] cκ‖ ≤ (M.drift : ℝ) ^ n * M.costBound := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, Function.iterate_zero_apply]
      rw [WeightedMeasurable.norm_le_iff M.costBound_nonneg]
      intro s
      have hint : Integrable (fun a ↦ M.cost s a) (κ s) :=
        Integrable.of_bound
          (M.measurable_cost.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (M.costBound * M.weight s)
          (Eventually.of_forall fun a ↦ by
            simpa only [Real.norm_eq_abs] using M.abs_cost_le s a)
      calc
        |∫ a, M.cost s a ∂κ s| = ‖∫ a, M.cost s a ∂κ s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖M.cost s a‖ ∂κ s := norm_integral_le_integral_norm _
        _ ≤ ∫ _a, M.costBound * M.weight s ∂κ s :=
          integral_mono hint.norm (integrable_const _)
            (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_cost_le s a)
        _ = M.costBound * M.weight s := by simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hnorm_Pκ _).trans <|
        (mul_le_mul_of_nonneg_left ih M.drift_nonneg).trans_eq (by ring)
  have hiter_eq (N : ℕ) :
      (M.weightedPolicyOperator κ)^[N] 0 =
        ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n • Pκ^[n] cκ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Function.iterate_succ_apply', ih, hT_eq]
      have hlin_sum (s : Finset ℕ) (g : ℕ → WeightedMeasurable M.weight) :
          Pκ (∑ n ∈ s, g n) = ∑ n ∈ s, Pκ (g n) := by
        classical
        induction s using Finset.induction_on with
        | empty =>
          ext x
          change ∫ s', (0 : ℝ) ∂M.policyTransition κ x = 0
          simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hPκ_lin, ihs]
      rw [hlin_sum, Finset.smul_sum, Finset.sum_range_succ']
      simp only [pow_zero, one_smul, Function.iterate_zero_apply]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hPκ_smul, smul_smul, pow_succ', Function.iterate_succ_apply']
  have hsum_abs (s : S) :
      Summable (fun n : ℕ ↦ (M.discount : ℝ) ^ n * |(Pκ^[n] cκ) s|) := by
    have hgeom : Summable (fun n : ℕ ↦
        ((M.discount : ℝ) * (M.drift : ℝ)) ^ n * (M.costBound * M.weight s)) :=
      (summable_geometric_of_lt_one M.mul_drift_nonneg M.mul_drift_lt_one_real).mul_right _
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg M.discount_nonneg n) (abs_nonneg _))
      (fun n ↦ ?_) hgeom
    calc
      (M.discount : ℝ) ^ n * |(Pκ^[n] cκ) s|
          ≤ (M.discount : ℝ) ^ n * (‖Pκ^[n] cκ‖ * M.weight s) :=
        mul_le_mul_of_nonneg_left ((Pκ^[n] cκ).abs_apply_le_norm_mul_weight s)
          (pow_nonneg M.discount_nonneg n)
      _ ≤ (M.discount : ℝ) ^ n * (((M.drift : ℝ) ^ n * M.costBound) * M.weight s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hnorm_iter n) (M.weight.nonneg s))
          (pow_nonneg M.discount_nonneg n)
      _ = ((M.discount : ℝ) * (M.drift : ℝ)) ^ n * (M.costBound * M.weight s) := by
        rw [mul_pow]; ring
  refine ⟨cκ, Pκ, fun _ ↦ rfl, fun _ _ ↦ rfl, hsum_abs, fun s ↦ ?_⟩
  have htend : Tendsto (fun N ↦ (M.weightedPolicyOperator κ)^[N] 0) atTop
      (𝓝 (M.weightedPolicyValue κ)) :=
    (M.weightedPolicyOperator_contracting κ).tendsto_iterate_fixedPoint 0
  have hpt : Tendsto (fun N ↦ (M.weightedPolicyOperator κ)^[N] 0 s) atTop
      (𝓝 (M.weightedPolicyValue κ s)) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend (ε / M.weight s) (div_pos hε (M.weight.pos s))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := WeightedMeasurable.abs_apply_le_norm_mul_weight
      ((M.weightedPolicyOperator κ)^[n] 0 - M.weightedPolicyValue κ) s
    have h2 : ‖(M.weightedPolicyOperator κ)^[n] 0 - M.weightedPolicyValue κ‖ <
        ε / M.weight s := by simpa only [dist_eq_norm] using hN n hn
    have hlt := lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 (M.weight.pos s))
    rwa [div_mul_cancel₀ _ (M.weight.ne_zero s)] at hlt
  have hsum_eval (N : ℕ) : (M.weightedPolicyOperator κ)^[N] 0 s =
      ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * (Pκ^[n] cκ) s := by
    rw [hiter_eq N]
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, WeightedMeasurable.add_apply,
        WeightedMeasurable.smul_apply, ih]
  have hs_real : Summable (fun n : ℕ ↦ (M.discount : ℝ) ^ n * (Pκ^[n] cκ) s) :=
    Summable.of_norm_bounded (hsum_abs s) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg n)]
  have htend_sum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      (M.discount : ℝ) ^ n * (Pκ^[n] cκ) s) atTop
      (𝓝 (∑' n : ℕ, (M.discount : ℝ) ^ n * (Pκ^[n] cκ) s)) :=
    hs_real.hasSum.tendsto_sum_nat
  simp_rw [hsum_eval] at hpt
  exact tendsto_nhds_unique hpt htend_sum

end OptimizationDynamics.WeightedMDP
