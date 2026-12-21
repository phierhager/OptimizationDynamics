/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.DecisionProcess.General.ValueIteration

/-! # Separating environment time from algorithm time (`27.08`)

On arbitrary measurable state spaces `S` and Polish Borel action spaces `A`, this module formally
decouples **environment visitation time** `t : ℕ` (steps along the Ionescu–Tulcea trajectory law
`M.stateActionTrajectoryMeasure π μ`) from **algorithm iteration time** `k : ℕ` (sweeps of Bellman
value iteration or Howard policy iteration):

* `truncatedReturn M π μ H`: finite-horizon environment return truncated at environment time `H`.
* `env_time_vs_alg_time_vi_bound`: extracting a measurable greedy policy `f_k` after `k` sweeps of
  value iteration yields an infinite-horizon suboptimality bound controlled strictly by algorithm
  time `k`, while the environment marginal at any visitation time `t` obeys exact `t`-step
  Chapman–Kolmogorov pushforward `((M.policyTransition κ_k) ^ t) ∘ₘ μ`.
* `env_time_alg_time_truncation_bound`: additive decomposition separating environment-horizon
  truncation error `γ^H M.costBound / (1 - γ)` from algorithm-iteration error
  `2 γ^{k+1} (1 + γ) ‖v₀ - v*‖ / (1 - γ)`.
* `env_alg_time_policy_iter_independent`: in Howard policy iteration, algorithm-time convergence
  `γ^k ‖v^{κ₀} - v*‖` holds independently of environment visitation time `t`, while each iterate
  `κ_k` drives its own exact `t`-step Markov state-marginal law.
* `env_time_alg_time_zero_init_unrolling`: starting value iteration at `0` equates `k` sweeps of
  algorithm time to the `k`-step environment-horizon error `γ^k M.costBound / (1 - γ)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Finite-horizon environment return truncated at environment visitation time `H : ℕ`. -/
noncomputable def truncatedReturn (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) (H : ℕ) : ℝ :=
  ∑ t ∈ Finset.range H, (M.discount : ℝ) ^ t * M.stageCost π μ t

/-- Environment-horizon truncation error between `truncatedReturn` at time `H` and the
infinite-horizon `discountedReturn`, independent of any algorithm clock. -/
@[folklore]
theorem abs_truncatedReturn_sub_discountedReturn_le
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (H : ℕ) :
    |M.truncatedReturn π μ H - M.discountedReturn π μ| ≤
      (M.discount : ℝ) ^ H * M.costBound / (1 - (M.discount : ℝ)) := by
  have hsum : Summable (fun t : ℕ ↦ (M.discount : ℝ) ^ t * M.stageCost π μ t) :=
    M.summable_discounted_stageCost π μ
  have htail : M.discountedReturn π μ - M.truncatedReturn π μ H =
      ∑' t : ℕ, (M.discount : ℝ) ^ (t + H) * M.stageCost π μ (t + H) := by
    have hsplit := hsum.sum_add_tsum_nat_add H
    unfold discountedReturn truncatedReturn
    linarith
  rw [abs_sub_comm, htail]
  have hgeom : Summable (fun t : ℕ ↦ (M.discount : ℝ) ^ (t + H) * M.costBound) := by
    have h0 : Summable (fun t : ℕ ↦ (M.discount : ℝ) ^ t) :=
      summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real
    have := h0.mul_right ((M.discount : ℝ) ^ H * M.costBound)
    refine this.congr fun t ↦ ?_
    rw [pow_add]; ring
  have hbound_norm : ∀ t : ℕ,
      ‖(M.discount : ℝ) ^ (t + H) * M.stageCost π μ (t + H)‖ ≤
        (M.discount : ℝ) ^ (t + H) * M.costBound := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg _)]
    exact mul_le_mul_of_nonneg_left (M.abs_stageCost_le π μ (t + H))
      (pow_nonneg M.discount_nonneg _)
  calc |∑' t : ℕ, (M.discount : ℝ) ^ (t + H) * M.stageCost π μ (t + H)|
      = ‖∑' t : ℕ, (M.discount : ℝ) ^ (t + H) * M.stageCost π μ (t + H)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, (M.discount : ℝ) ^ (t + H) * M.costBound :=
        norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_norm) |>.trans
          (Summable.tsum_le_tsum hbound_norm
            (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_norm) hgeom)
    _ = ((M.discount : ℝ) ^ H * M.costBound) * ∑' t : ℕ, (M.discount : ℝ) ^ t := by
        have heq : (fun t : ℕ ↦ (M.discount : ℝ) ^ (t + H) * M.costBound) =
            fun t : ℕ ↦ ((M.discount : ℝ) ^ H * M.costBound) * (M.discount : ℝ) ^ t := by
          funext t; rw [pow_add]; ring
        rw [heq, tsum_mul_left]
    _ = (M.discount : ℝ) ^ H * M.costBound / (1 - (M.discount : ℝ)) := by
        rw [tsum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real]
        ring

/-- Exact `t`-step environment marginal recursion under any stationary Markov kernel `κ`. -/
@[folklore]
theorem stateMarginal_stationary_eq_pow (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] (t : ℕ) :
    M.stateMarginal (stationaryPolicy κ) μ t =
      ((M.policyTransition κ) ^ t : Kernel S S) ∘ₘ μ := by
  induction t with
  | zero =>
    rw [M.stateMarginal_zero, pow_zero]
    ext B hB
    change μ B = ((Kernel.id : Kernel S S) ∘ₘ μ) B
    rw [Measure.bind_apply hB (Kernel.id : Kernel S S).aemeasurable]
    change μ B = ∫⁻ s, (Measure.dirac s) B ∂μ
    simp_rw [Measure.dirac_apply' _ hB]
    rw [lintegral_indicator_one hB]
  | succ t ih =>
    rw [M.stateMarginal_stationary_succ μ κ t, ih, pow_succ']
    have hcomp : ∀ (η : Kernel S S),
        ((M.policyTransition κ) ∘ₖ η) ∘ₘ μ = (M.policyTransition κ) ∘ₘ (η ∘ₘ μ) := fun η ↦ by
      ext C hC
      rw [Measure.bind_apply hC ((M.policyTransition κ) ∘ₖ η).aemeasurable,
        Measure.bind_apply hC (M.policyTransition κ).aemeasurable,
        Measure.lintegral_bind η.aemeasurable
          ((M.policyTransition κ).measurable_coe hC).aemeasurable]
      refine lintegral_congr fun s ↦ ?_
      exact Kernel.comp_apply' (M.policyTransition κ) η s hC
    exact (hcomp ((M.policyTransition κ) ^ t)).symm

section CaratheodorySeparation

variable [BorelSpace A] [PolishSpace A]

/-- **Dual-clock separation for value iteration (`27.08`).**
After `k` algorithm iterations starting from `v₀ : BoundedMeasurable S`, measurable Berge selection
extracts a deterministic policy `f_k` whose infinite-horizon suboptimality depends strictly on the
algorithm clock `k` (`2 γ^{k+1} (1 + γ) ‖v₀ - v*‖ / (1 - γ)`), while for every environment
visitation time `t : ℕ` its state marginal equals the exact `t`-step Markov pushforward
`((M.policyTransition (Kernel.deterministic f_k hf_k)) ^ t) ∘ₘ μ`. This differs from
[puterman1994], Theorem 6.3.1, by explicitly coupling the trajectory marginal recursion with the
algorithm-time error bound on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.3.1, Theorem 6.3.3" (relation := adapted)]
theorem env_time_vs_alg_time_vi_bound (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v₀ : BoundedMeasurable S) (k : ℕ) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        (∀ t : ℕ, M.stateMarginal (deterministicPolicy f hf) μ t =
          ((M.policyTransition (Kernel.deterministic f hf)) ^ t : Kernel S S) ∘ₘ μ) ∧
        M.discountedReturn (deterministicPolicy f hf) μ ≤
          ∫ s, M.optimalValueBM hcost_cont hker s ∂μ +
            2 * (M.discount : ℝ) ^ (k + 1) * (1 + (M.discount : ℝ)) *
              ‖v₀ - M.optimalValueBM hcost_cont hker‖ / (1 - (M.discount : ℝ))) := by
  let T := M.bellmanOperatorBM hcost_cont hker
  let vstar := M.optimalValueBM hcost_cont hker
  let vk := T^[k] v₀
  obtain ⟨f, hf, hadm, _, hsub⟩ := M.exists_greedy_policy_suboptimality_le_BM hcost_cont hker vk
  refine ⟨f, hf, hadm, fun μ _ ↦ ⟨fun t ↦ M.stateMarginal_stationary_eq_pow _ μ t, ?_⟩⟩
  have hres : ‖T vk - vk‖ ≤ (1 + (M.discount : ℝ)) * ((M.discount : ℝ) ^ k * ‖v₀ - vstar‖) := by
    have hstep : ‖T vk - vstar‖ ≤ (M.discount : ℝ) * ‖vk - vstar‖ := by
      have h := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul vk vstar
      simpa only [M.optimalValueBM_fixed hcost_cont hker, dist_eq_norm, T, vstar] using h
    have htri : ‖T vk - vk‖ ≤ ‖T vk - vstar‖ + ‖vk - vstar‖ := by
      calc ‖T vk - vk‖ = ‖(T vk - vstar) - (vk - vstar)‖ := by abel_nf
        _ ≤ ‖T vk - vstar‖ + ‖vk - vstar‖ := norm_sub_le _ _
    have hk := M.valueIterationBM_error_le hcost_cont hker v₀ k
    calc ‖T vk - vk‖ ≤ ‖T vk - vstar‖ + ‖vk - vstar‖ := htri
      _ ≤ (1 + (M.discount : ℝ)) * ‖vk - vstar‖ := by linarith
      _ ≤ (1 + (M.discount : ℝ)) * ((M.discount : ℝ) ^ k * ‖v₀ - vstar‖) :=
        mul_le_mul_of_nonneg_left hk (by linarith [M.discount_nonneg])
  have hfac_nn : 0 ≤ 2 * (M.discount : ℝ) / (1 - (M.discount : ℝ)) :=
    div_nonneg (mul_nonneg (by norm_num) M.discount_nonneg) M.one_sub_discount_pos.le
  calc M.discountedReturn (deterministicPolicy f hf) μ
      ≤ ∫ s, vstar s ∂μ +
          2 * (M.discount : ℝ) * ‖T vk - vk‖ / (1 - (M.discount : ℝ)) := hsub μ
    _ = ∫ s, vstar s ∂μ +
          (2 * (M.discount : ℝ) / (1 - (M.discount : ℝ))) * ‖T vk - vk‖ := by ring
    _ ≤ ∫ s, vstar s ∂μ +
          (2 * (M.discount : ℝ) / (1 - (M.discount : ℝ))) *
            ((1 + (M.discount : ℝ)) * ((M.discount : ℝ) ^ k * ‖v₀ - vstar‖)) := by
        linarith [mul_le_mul_of_nonneg_left hres hfac_nn]
    _ = ∫ s, vstar s ∂μ +
          2 * (M.discount : ℝ) ^ (k + 1) * (1 + (M.discount : ℝ)) *
            ‖v₀ - vstar‖ / (1 - (M.discount : ℝ)) := by
        rw [pow_succ]; ring

/-- **Joint environment-horizon and algorithm-iteration error decomposition (`27.08`).**
For any algorithm iteration `k` and environment truncation horizon `H`, the `H`-step truncated
return of the `k`-th VI greedy policy satisfies an additive error bound separating the environment
tail `γ^H M.costBound / (1 - γ)` from the algorithm error
`2 γ^{k+1} (1 + γ) ‖v₀ - v*‖ / (1 - γ)`. This differs from [puterman1994], Theorem 6.3.1, by
making both clocks explicit in one inequality on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.3.1" (relation := adapted)]
theorem env_time_alg_time_truncation_bound (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v₀ : BoundedMeasurable S) (k H : ℕ) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      ∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.truncatedReturn (deterministicPolicy f hf) μ H ≤
          ∫ s, M.optimalValueBM hcost_cont hker s ∂μ +
            (M.discount : ℝ) ^ H * M.costBound / (1 - (M.discount : ℝ)) +
            2 * (M.discount : ℝ) ^ (k + 1) * (1 + (M.discount : ℝ)) *
              ‖v₀ - M.optimalValueBM hcost_cont hker‖ / (1 - (M.discount : ℝ)) := by
  obtain ⟨f, hf, hadm, hmain⟩ := M.env_time_vs_alg_time_vi_bound hcost_cont hker v₀ k
  refine ⟨f, hf, hadm, fun μ _ ↦ ?_⟩
  have htrunc := M.abs_truncatedReturn_sub_discountedReturn_le (deterministicPolicy f hf) μ H
  have hret := (hmain μ).2
  have hle : M.truncatedReturn (deterministicPolicy f hf) μ H -
      M.discountedReturn (deterministicPolicy f hf) μ ≤
        (M.discount : ℝ) ^ H * M.costBound / (1 - (M.discount : ℝ)) :=
    (le_abs_self _).trans htrunc
  linarith

/-- **Dual-clock separation for Howard policy iteration (`27.08`).**
At every algorithm step `k : ℕ`, the policy iterate `κ_k = policyIterationBM p₀ k` drives an exact
`t`-step Markov state marginal at every environment visitation time `t : ℕ`, while its value error
relative to `v*` shrinks at the `t`-independent geometric rate `γ^k ‖v^{κ₀} - v*‖`.
This differs from [puterman1994], Theorem 6.4.6, by explicitly coupling the trajectory marginal
recursion with the algorithm-time contraction bound on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.4.6" (relation := adapted)]
theorem env_alg_time_policy_iter_independent (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p₀ : M.AdmissiblePolicyKernel) (k t : ℕ)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    let κk := (M.policyIterationBM hcost_cont hker p₀ k).kernel
    M.stateMarginal (stationaryPolicy κk) μ t =
        ((M.policyTransition κk) ^ t : Kernel S S) ∘ₘ μ ∧
      ‖M.policyValueBM κk - M.optimalValueBM hcost_cont hker‖ ≤
        (M.discount : ℝ) ^ k *
          ‖M.policyValueBM p₀.kernel - M.optimalValueBM hcost_cont hker‖ :=
  ⟨M.stateMarginal_stationary_eq_pow _ μ t, M.policyIterationBM_error_le hcost_cont hker p₀ k⟩

/-- **Zero-initialized value-iteration bound across algorithm sweeps (`27.08`).**
Starting value iteration at `0 : BoundedMeasurable S`, the supremum-norm error after `k` sweeps
is bounded by `γ^k M.costBound / (1 - γ)`, matching the exact `k`-step environment truncation tail.
This differs from [puterman1994], Theorem 6.3.1, by equating the zero-initialized iteration bound
with the discounted tail bound on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.3.1" (relation := adapted)]
theorem env_time_alg_time_zero_init_unrolling (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (k : ℕ) :
    ‖(M.bellmanOperatorBM hcost_cont hker)^[k] 0 - M.optimalValueBM hcost_cont hker‖ ≤
      (M.discount : ℝ) ^ k * M.costBound / (1 - (M.discount : ℝ)) := by
  have hnorm_vstar : ‖M.optimalValueBM hcost_cont hker‖ ≤ M.costBound / (1 - (M.discount : ℝ)) := by
    have h1 : ‖(0 : BoundedMeasurable S) - M.optimalValueBM hcost_cont hker‖ ≤
        ‖M.bellmanOperatorBM hcost_cont hker 0 - 0‖ / (1 - (M.discount : ℝ)) := by
      have h := (M.bellmanOperatorBM_contracting hcost_cont hker
        ).aposteriori_dist_iterate_fixedPoint_le 0 0
      rw [dist_eq_norm, dist_eq_norm] at h
      simpa only [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one,
        GeneralMDP.optimalValueBM, norm_sub_rev (0 : BoundedMeasurable S)] using h
    have hres : ‖M.bellmanOperatorBM hcost_cont hker 0‖ ≤ M.costBound := by
      refine (BoundedMeasurable.norm_le_iff M.costBound_nonneg).mpr fun s ↦ ?_
      change |ParametricOptimization.minimumValue M.admissible
        (Function.uncurry (M.actionValue 0)) s| ≤ M.costBound
      have hc := M.continuous_actionValue_right hcost_cont hker 0 s
      have hne := (M.nonempty_admissible s).image (M.actionValue 0 s)
      have hbdd := (M.isCompact_admissible s).image_of_continuousOn hc.continuousOn
      have hbound : ∀ a ∈ M.admissible s, |M.actionValue 0 s a| ≤ M.costBound := fun a _ ↦ by
        have hcost_eq : M.actionValue 0 s a = M.cost s a := by
          dsimp only [actionValue]
          simp
        rw [hcost_eq]
        exact M.abs_cost_le_costBound s a
      rw [abs_le]
      constructor
      · refine le_csInf hne ?_
        rintro _ ⟨a, ha, rfl⟩
        exact (abs_le.mp (hbound a ha)).1
      · obtain ⟨a, ha⟩ := M.nonempty_admissible s
        exact (csInf_le hbdd.bddBelow ⟨a, ha, rfl⟩).trans (abs_le.mp (hbound a ha)).2
    have h0 : ‖(0 : BoundedMeasurable S) - M.optimalValueBM hcost_cont hker‖ =
        ‖M.optimalValueBM hcost_cont hker‖ := by rw [zero_sub, norm_neg]
    rw [h0, sub_zero] at h1
    exact h1.trans (div_le_div_of_nonneg_right hres M.one_sub_discount_pos.le)
  calc ‖(M.bellmanOperatorBM hcost_cont hker)^[k] 0 - M.optimalValueBM hcost_cont hker‖
      ≤ (M.discount : ℝ) ^ k * ‖(0 : BoundedMeasurable S) - M.optimalValueBM hcost_cont hker‖ :=
        M.valueIterationBM_error_le hcost_cont hker 0 k
    _ = (M.discount : ℝ) ^ k * ‖M.optimalValueBM hcost_cont hker‖ := by rw [zero_sub, norm_neg]
    _ ≤ (M.discount : ℝ) ^ k * (M.costBound / (1 - (M.discount : ℝ))) :=
        mul_le_mul_of_nonneg_left hnorm_vstar (pow_nonneg M.discount_nonneg k)
    _ = (M.discount : ℝ) ^ k * M.costBound / (1 - (M.discount : ℝ)) := by ring

end CaratheodorySeparation

end OptimizationDynamics.GeneralMDP
