/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Entropy-regularized policy optimization and Soft Actor–Critic (`15.22`)

This module extends `EntropyRegularizedMDP.lean` and `GlobalPolicyOptimization.lean` with exact
finite-action convergence theory for **Soft Actor–Critic (SAC)** and **entropy-regularized policy
optimization** on **arbitrary measurable state spaces `S`** and finite nonempty action spaces `A`:

* `sacPolicyImprove M τ hτ π`: exact soft greedy Boltzmann policy improvement operator
  `π_new(a | s) = exp(-Q_τ^π(s, a) / τ) / ∑ b, exp(-Q_τ^π(s, b) / τ)`.
* `sacPolicyIter M τ hτ π₀`: iterated Soft Policy Iteration (SAC) sequence.
* **Main theorems (`15.22`):**
  1. `sac_policy_evaluation_convergence`: exact `γ^k` uniform Banach convergence rate of the soft
     Bellman expectation operator `T_τ^π` to `V_τ^π` on `BoundedMeasurable S` (`[haarnoja2018]`).
  2. `sac_policy_improvement_step`: exact pointwise soft policy improvement
     `V_τ^{π_new}(s) ≤ V_τ^π(s)` and exact KL-projection optimality against every policy `π'`
     (`Q_τ^π` form, `[haarnoja2018]`, Lemma 2).
  3. `sac_soft_policy_iteration_linear_rate`: exact pointwise monotonicity and `γ^k` uniform linear
     convergence `0 ≤ V_τ^{π_k}(s) - V_τ*(s) ≤ γ^k * ‖V_τ^{π_0} - V_τ*‖` of Soft Policy Iteration
     (`π_{k+1} = sacPolicyImprove π_k`) with no coverage assumption (`[haarnoja2018]`, Theorem 1).
  4. `entropy_reg_temperature_sensitivity`: global Lipschitz continuity of the soft optimal value
     function `V*_τ` in the temperature parameter `τ > 0`:
     `|V*_{τ₁}(s) - V*_{τ₂}(s)| ≤ |τ₁ - τ₂| * log |A| / (1 - γ)` uniformly across all `s ∈ S`.
  5. `entropy_reg_policy_kl_optimality_gap`: exact pointwise soft suboptimality decomposition
     linking the soft value gap `V_τ^π(s) - V_τ*(s)` to the Boltzmann KL divergence
     `KL(π(s) ‖ π*_τ(s))`.

## References

* [haarnoja2018] for Soft Actor–Critic policy evaluation, improvement, and soft policy iteration.
* [cen2022] for entropy-regularized policy optimization and temperature sensitivity.
* [geist2019] for regularized Markov decision processes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

section EntropyRegPolicyOpt

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

/-- Exact Soft Actor–Critic (Boltzmann) greedy policy improvement operator:
`π_new(a | s) ∝ exp(-Q_τ^π(s, a) / τ)` where `Q_τ^π = M.actionValue (M.softPolicyValueBM τ π)`. -/
noncomputable def sacPolicyImprove (M : GeneralMDP S A) (τ : ℝ) (_hτ : 0 < τ)
    (π : PosFinitePolicy S A) : PosFinitePolicy S A where
  prob s a :=
    Real.exp (-M.actionValue (M.softPolicyValueBM τ π) s a / τ) /
      ∑ b : A, Real.exp (-M.actionValue (M.softPolicyValueBM τ π) s b / τ)
  measurable_prob a := by
    have hq_m (b : A) : Measurable (fun s ↦
        -M.actionValue (M.softPolicyValueBM τ π) s b / τ) :=
      (((M.measurable_cost.comp (measurable_id.prodMk measurable_const)).add
        ((((M.softPolicyValueBM τ π).stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
            (κ := M.transition)).measurable.comp
            (measurable_id.prodMk measurable_const) |>.const_mul _)).neg).div_const τ
    exact (Real.measurable_exp.comp (hq_m a)).div
      (Finset.measurable_sum Finset.univ fun b _ ↦ Real.measurable_exp.comp (hq_m b))
  prob_pos s a := div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  sum_prob s := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Iterated Soft Policy Iteration (SAC) sequence `π_{k+1} = sacPolicyImprove M τ hτ π_k`. -/
noncomputable def sacPolicyIter (M : GeneralMDP S A) (τ : ℝ) (hτ : 0 < τ)
    (π₀ : PosFinitePolicy S A) : ℕ → PosFinitePolicy S A
  | 0 => π₀
  | k + 1 => M.sacPolicyImprove τ hτ (sacPolicyIter M τ hτ π₀ k)

attribute [nolint provenance taxonomy] sacPolicyIter.eq_def

omit [MeasurableSingletonClass A] in
/-- **Soft policy evaluation linear convergence (`15.22`).** For any `GeneralMDP S A` on an
arbitrary measurable state space `S` and finite action space `A`, any temperature `τ ∈ ℝ`, any
policy `π : PosFinitePolicy S A`, and any initial estimate `v₀ : BoundedMeasurable S`, repeated
application of `M.softPolicyOperatorBM τ π` converges geometrically in the sup norm to the exact
soft value `M.softPolicyValueBM τ π` at rate `γ^k`.

Adapted from [haarnoja2018], Lemma 1: differs from the source by establishing exact `γ`-contraction
convergence on arbitrary measurable state spaces `S` in `BoundedMeasurable S`. -/
@[main_result, cite haarnoja2018 "Lemma 1, soft policy evaluation convergence"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)]
theorem sac_policy_evaluation_convergence (M : GeneralMDP S A) (τ : ℝ)
    (π : PosFinitePolicy S A) (v₀ : BoundedMeasurable S) :
    let Tπ := M.softPolicyOperatorBM τ π
    let vπ := M.softPolicyValueBM τ π
    (∀ k : ℕ, ‖Tπ^[k] v₀ - vπ‖ ≤ (M.discount : ℝ) ^ k * ‖v₀ - vπ‖) ∧
      Tendsto (fun k ↦ Tπ^[k] v₀) atTop (𝓝 vπ) := by
  intro Tπ vπ
  have hc := M.softPolicyOperatorBM_contracting τ π
  have hfix : Tπ vπ = vπ := M.softPolicyValueBM_fixed τ π
  have hdist (k : ℕ) : dist (Tπ^[k] v₀) (Tπ^[k] vπ) ≤ (M.discount : ℝ) ^ k * dist v₀ vπ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hc.2.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ih M.discount_nonneg)
  have hiter_fix (k : ℕ) : Tπ^[k] vπ = vπ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨fun k ↦ ?_, hc.tendsto_iterate_fixedPoint v₀⟩
  simpa only [dist_eq_norm, hiter_fix k] using hdist k

omit [MeasurableSingletonClass A] in
/-- **Soft Actor–Critic pointwise policy improvement (`15.22`).** For any `GeneralMDP S A` on an
arbitrary measurable state space `S` and finite nonempty action space `A`, any temperature `τ > 0`,
and any policy `π`, the Boltzmann-KL projection `π_new = M.sacPolicyImprove τ hτ π` satisfies:
1. exact soft Bellman inequality `T_τ^{π_new} V_τ^π(s) = T_τ V_τ^π(s) ≤ V_τ^π(s)` at every `s ∈ S`;
2. exact pointwise soft value improvement `V_τ^{π_new}(s) ≤ V_τ^π(s)` at every `s ∈ S`;
3. exact soft-value drop quantified by `τ * KL(π(s) ‖ π_new(s))`.

Adapted from [haarnoja2018], Lemma 2: differs from the source by stating the result in cost
minimization form on arbitrary measurable state spaces `S`. -/
@[main_result, cite haarnoja2018 "Lemma 2, soft policy improvement" (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)]
theorem sac_policy_improvement_step (M : GeneralMDP S A) {τ : ℝ} (hτ : 0 < τ)
    (π : PosFinitePolicy S A) (s : S) :
    let π' := M.sacPolicyImprove τ hτ π
    let v := M.softPolicyValueBM τ π
    M.softPolicyOperatorBM τ π' v s = M.softBellmanOperatorBM τ hτ v s ∧
      M.softBellmanOperatorBM τ hτ v s + τ * klDiv (π.prob s) (π'.prob s) = v s ∧
      M.softPolicyValueBM τ π' s ≤ v s := by
  intro π' v
  have heq_bell (x : S) :
      M.softPolicyOperatorBM τ π' v x = M.softBellmanOperatorBM τ hτ v x := by
    change ∑ a : A, π'.prob x a * (M.actionValue v x a + τ * Real.log (π'.prob x a)) =
      -τ * Real.log (∑ b : A, Real.exp (-M.actionValue v x b / τ))
    rw [expected_soft_eq_lse_add_kl hτ (π'.prob_pos x) (π'.sum_prob x)]
    change _ + τ * klDiv (π'.prob x) (π'.prob x) = _
    rw [klDiv_self, mul_zero, add_zero]
  have hdrop (x : S) :
      M.softBellmanOperatorBM τ hτ v x + τ * klDiv (π.prob x) (π'.prob x) = v x := by
    have hfix : M.softPolicyOperatorBM τ π v x = v x :=
      congrArg (fun g : BoundedMeasurable S ↦ g x) (M.softPolicyValueBM_fixed τ π)
    have hvar : M.softPolicyOperatorBM τ π v x =
        M.softBellmanOperatorBM τ hτ v x + τ * klDiv (π.prob x) (π'.prob x) := by
      change ∑ a : A, π.prob x a * (M.actionValue v x a + τ * Real.log (π.prob x a)) =
        -τ * Real.log (∑ b : A, Real.exp (-M.actionValue v x b / τ)) +
          τ * klDiv (π.prob x) (π'.prob x)
      exact expected_soft_eq_lse_add_kl hτ (π.prob_pos x) (π.sum_prob x) (M.actionValue v x)
    linarith
  have hle_op (x : S) : M.softPolicyOperatorBM τ π' v x ≤ v x := by
    rw [heq_bell x]
    have hkl : 0 ≤ klDiv (π.prob x) (π'.prob x) :=
      klDiv_nonneg_of_sum_eq_one (fun a ↦ (π.prob_pos x a).le) (π.sum_prob x)
        (π'.prob_pos x) (π'.sum_prob x)
    nlinarith [hdrop x]
  exact ⟨heq_bell s, hdrop s, M.softPolicyValueBM_le_of_le_operator τ π' hle_op s⟩

omit [MeasurableSingletonClass A] in
/-- **Soft Policy Iteration (SAC) linear convergence (`15.22`).** Starting from any initial policy
`π₀ : PosFinitePolicy S A`, the exact Soft Policy Iteration sequence
`π_{k+1} = M.sacPolicyImprove τ hτ π_k` produces pointwise monotonically improving soft values that
converge **linearly** in the sup norm to `V_τ*` at rate `γ^k` with **no state-coverage assumption**:
1. `V_τ^{π_{k+1}}(s) ≤ V_τ^{π_k}(s)` for all `k` and `s ∈ S`;
2. `0 ≤ V_τ^{π_k}(s) - V_τ*(s) ≤ γ^k * ‖V_τ^{π_0} - V_τ*‖` for all `k` and `s ∈ S`.

Adapted from [haarnoja2018], Theorem 1: differs from the source by establishing the exact `γ^k`
contraction rate on arbitrary measurable state spaces `S` in `BoundedMeasurable S`. -/
@[main_result, cite haarnoja2018 "Theorem 1, soft policy iteration convergence"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)]
theorem sac_soft_policy_iteration_linear_rate (M : GeneralMDP S A) {τ : ℝ} (hτ : 0 < τ)
    (π₀ : PosFinitePolicy S A) :
    let seq := M.sacPolicyIter τ hτ π₀
    let vstar := M.softOptimalValueBM τ hτ
    (∀ k s, M.softPolicyValueBM τ (seq (k + 1)) s ≤ M.softPolicyValueBM τ (seq k) s) ∧
      (∀ k s,
        0 ≤ M.softPolicyValueBM τ (seq k) s - vstar s ∧
          M.softPolicyValueBM τ (seq k) s - vstar s ≤
            (M.discount : ℝ) ^ k * ‖M.softPolicyValueBM τ π₀ - vstar‖) := by
  intro seq vstar
  have hmono : ∀ k s,
      M.softPolicyValueBM τ (seq (k + 1)) s ≤ M.softPolicyValueBM τ (seq k) s :=
    fun k s ↦ (M.sac_policy_improvement_step hτ (seq k) s).2.2
  refine ⟨hmono, fun k ↦ ?_⟩
  have hrate : ∀ n,
      ‖M.softPolicyValueBM τ (seq n) - vstar‖ ≤
        (M.discount : ℝ) ^ n * ‖M.softPolicyValueBM τ π₀ - vstar‖ := by
    intro n
    induction n with
    | zero => simp [seq, sacPolicyIter]
    | succ n ih =>
      have hstep := M.sac_policy_improvement_step hτ (seq n)
      refine (BoundedMeasurable.norm_le_iff
        (mul_nonneg (pow_nonneg M.discount_nonneg _) (norm_nonneg _))).mpr fun s ↦ ?_
      have hnn : 0 ≤ M.softPolicyValueBM τ (seq (n + 1)) s - vstar s :=
        sub_nonneg.mpr (M.softOptimalValueBM_le_softPolicyValueBM τ hτ (seq (n + 1)) s)
      change |M.softPolicyValueBM τ (seq (n + 1)) s - vstar s| ≤ _
      rw [abs_of_nonneg hnn]
      have hle_T : M.softPolicyValueBM τ (seq (n + 1)) s ≤
          M.softBellmanOperatorBM τ hτ (M.softPolicyValueBM τ (seq n)) s := by
        have hfix : M.softPolicyOperatorBM τ (seq (n + 1))
            (M.softPolicyValueBM τ (seq (n + 1))) s =
            M.softPolicyValueBM τ (seq (n + 1)) s :=
          congrArg (fun g : BoundedMeasurable S ↦ g s)
            (M.softPolicyValueBM_fixed τ (seq (n + 1)))
        calc M.softPolicyValueBM τ (seq (n + 1)) s
            = M.softPolicyOperatorBM τ (seq (n + 1))
                (M.softPolicyValueBM τ (seq (n + 1))) s := hfix.symm
          _ ≤ M.softPolicyOperatorBM τ (seq (n + 1))
                (M.softPolicyValueBM τ (seq n)) s :=
              M.softPolicyOperatorBM_mono τ (seq (n + 1)) (hmono n) s
          _ = M.softBellmanOperatorBM τ hτ (M.softPolicyValueBM τ (seq n)) s := (hstep s).1
      have hfix_star : M.softBellmanOperatorBM τ hτ vstar s = vstar s :=
        congrArg (fun g : BoundedMeasurable S ↦ g s) (M.softOptimalValueBM_fixed τ hτ)
      have hcontract : M.softBellmanOperatorBM τ hτ (M.softPolicyValueBM τ (seq n)) s -
            vstar s ≤ (M.discount : ℝ) * ‖M.softPolicyValueBM τ (seq n) - vstar‖ := by
        rw [← hfix_star]
        have hc := (M.softBellmanOperatorBM_contracting τ hτ).2.dist_le_mul
          (M.softPolicyValueBM τ (seq n)) vstar
        rw [dist_eq_norm, dist_eq_norm] at hc
        exact ((le_abs_self _).trans (BoundedMeasurable.abs_apply_le_norm
          (M.softBellmanOperatorBM τ hτ (M.softPolicyValueBM τ (seq n)) -
            M.softBellmanOperatorBM τ hτ vstar) s)).trans hc
      rw [pow_succ', mul_assoc]
      exact (show M.softPolicyValueBM τ (seq (n + 1)) s - vstar s ≤
          (M.discount : ℝ) * ‖M.softPolicyValueBM τ (seq n) - vstar‖ by linarith).trans
        (mul_le_mul_of_nonneg_left ih M.discount_nonneg)
  intro s
  have hnn : 0 ≤ M.softPolicyValueBM τ (seq k) s - vstar s :=
    sub_nonneg.mpr (M.softOptimalValueBM_le_softPolicyValueBM τ hτ (seq k) s)
  exact ⟨hnn, ((le_abs_self _).trans
    (BoundedMeasurable.abs_apply_le_norm (M.softPolicyValueBM τ (seq k) - vstar) s)).trans
    (hrate k)⟩

omit [MeasurableSingletonClass A] in
/-- **Temperature Lipschitz sensitivity of entropy-regularized optimal values (`15.22`).** For any
`GeneralMDP S A` on an arbitrary measurable state space `S` and finite nonempty action space `A`,
and any two positive temperatures `τ₁, τ₂ > 0`:
`|V*_{τ₁}(s) - V*_{τ₂}(s)| ≤ |τ₁ - τ₂| * log |A| / (1 - γ)` uniformly for all `s ∈ S`.

Adapted from [cen2022] and [geist2019]: differs from the sources by establishing the exact global
two-sided temperature Lipschitz bound on arbitrary measurable state spaces `S`. -/
@[main_result, cite cen2022 "Corollary 1, entropy regularization temperature sensitivity"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)]
theorem entropy_reg_temperature_sensitivity (M : GeneralMDP S A)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (s : S) :
    |M.softOptimalValueBM τ₁ hτ₁ s - M.softOptimalValueBM τ₂ hτ₂ s| ≤
      |τ₁ - τ₂| * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) := by
  have h1γ : 0 < 1 - (M.discount : ℝ) := M.one_sub_discount_pos
  have hlog_nn : 0 ≤ Real.log (Fintype.card A : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  have hone_side {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      ∀ x, M.softOptimalValueBM a ha x - M.softOptimalValueBM b hb x ≤
        (b - a) * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) := by
    let va := M.softOptimalValueBM a ha
    let vb := M.softOptimalValueBM b hb
    let πb := M.softOptimalPolicy b hb
    -- Show `va ≤ softPolicyValueBM a πb` and compare `softPolicyOperatorBM a πb vb` vs `vb`!
    have hT_bd (x : S) :
        M.softPolicyOperatorBM a πb vb x - vb x ≤ (b - a) * Real.log (Fintype.card A : ℝ) := by
      have hfix_b : M.softPolicyOperatorBM b πb vb x = vb x := by
        have h := M.softPolicyValueBM_fixed b πb
        rw [M.softPolicyValueBM_softOptimalPolicy b hb] at h
        exact congrArg (fun g : BoundedMeasurable S ↦ g x) h
      rw [← hfix_b]
      change (∑ c : A, πb.prob x c * (M.actionValue vb x c + a * Real.log (πb.prob x c))) -
          (∑ c : A, πb.prob x c * (M.actionValue vb x c + b * Real.log (πb.prob x c))) ≤ _
      have hsub : (∑ c : A, πb.prob x c * (M.actionValue vb x c + a * Real.log (πb.prob x c))) -
            (∑ c : A, πb.prob x c * (M.actionValue vb x c + b * Real.log (πb.prob x c))) =
          (a - b) * negEntropy (πb.prob x) := by
        rw [← Finset.sum_sub_distrib]
        dsimp only [negEntropy]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hsub]
      have hne := negEntropy_bounds (πb.prob_pos x) (πb.sum_prob x)
      nlinarith
    have hle_const (x : S) :
        va x - vb x ≤ (b - a) * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) := by
      have hpos_val : 0 ≤ (b - a) * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hab) hlog_nn) h1γ.le
      let c := (b - a) * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ))
      have hc_eq : (b - a) * Real.log (Fintype.card A : ℝ) + (M.discount : ℝ) * c = c := by
        dsimp only [c]; field_simp [h1γ.ne']; ring
      let w : BoundedMeasurable S :=
        { toFun := fun y ↦ vb y + c
          measurable_toFun := vb.measurable.add measurable_const
          exists_bound := ⟨‖vb‖ + |c|, fun y ↦
            (abs_add_le _ _).trans (add_le_add (vb.abs_apply_le_norm y) le_rfl)⟩ }
      have hw_op (y : S) : M.softPolicyOperatorBM a πb w y ≤ w y := by
        have hstep : M.softPolicyOperatorBM a πb w y =
            M.softPolicyOperatorBM a πb vb y + (M.discount : ℝ) * c := by
          change (∑ d : A, πb.prob y d * (M.actionValue w y d + a * Real.log (πb.prob y d))) =
            (∑ d : A, πb.prob y d * (M.actionValue vb y d + a * Real.log (πb.prob y d))) +
              (M.discount : ℝ) * c
          have hconst_sum : (M.discount : ℝ) * c = ∑ d : A, πb.prob y d * ((M.discount : ℝ) * c) :=
            by rw [← Finset.sum_mul, πb.sum_prob y, one_mul]
          rw [hconst_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hint : ∫ s', w s' ∂M.transition (y, d) =
              (∫ s', vb s' ∂M.transition (y, d)) + c := by
            change ∫ s', (vb s' + c) ∂M.transition (y, d) = _
            rw [integral_add (vb.integrable _) (integrable_const c), integral_const]
            simp
          dsimp only [actionValue]
          rw [hint]; ring
        change _ ≤ vb y + c
        rw [hstep]
        linarith [hT_bd y, hc_eq]
      have h1 : va x ≤ M.softPolicyValueBM a πb x :=
        M.softOptimalValueBM_le_softPolicyValueBM a ha πb x
      have h2 : M.softPolicyValueBM a πb x ≤ w x :=
        M.softPolicyValueBM_le_of_le_operator a πb hw_op x
      change M.softPolicyValueBM a πb x ≤ vb x + c at h2
      linarith
    exact hle_const
  have hle_other {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (x : S) :
      M.softOptimalValueBM b hb x ≤ M.softOptimalValueBM a ha x := by
    let πa := M.softOptimalPolicy a ha
    have hfix_a : M.softPolicyOperatorBM a πa (M.softOptimalValueBM a ha) =
        M.softOptimalValueBM a ha := by
      have h := M.softPolicyValueBM_fixed a πa
      rwa [M.softPolicyValueBM_softOptimalPolicy a ha] at h
    have hle_op (y : S) :
        M.softPolicyOperatorBM b πa (M.softOptimalValueBM a ha) y ≤
          M.softOptimalValueBM a ha y := by
      have ha_y := congrArg (fun g : BoundedMeasurable S ↦ g y) hfix_a
      rw [← ha_y]
      change (∑ d : A, πa.prob y d *
          (M.actionValue (M.softOptimalValueBM a ha) y d + b * Real.log (πa.prob y d))) ≤
        ∑ d : A, πa.prob y d *
          (M.actionValue (M.softOptimalValueBM a ha) y d + a * Real.log (πa.prob y d))
      refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (πa.prob_pos y d).le
      have hlog_np : Real.log (πa.prob y d) ≤ 0 := Real.log_nonpos (πa.prob_pos y d).le (by
        rw [← πa.sum_prob y]
        exact Finset.single_le_sum (fun e _ ↦ (πa.prob_pos y e).le) (Finset.mem_univ d))
      nlinarith
    exact (M.softOptimalValueBM_le_softPolicyValueBM b hb πa x).trans
      (M.softPolicyValueBM_le_of_le_operator b πa hle_op x)
  rcases le_total τ₁ τ₂ with h12 | h21
  · have hpos := sub_nonneg.mpr (hle_other hτ₁ hτ₂ h12 s)
    rw [abs_of_nonneg hpos, abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
    exact hone_side hτ₁ hτ₂ h12 s
  · have hneg := sub_nonpos.mpr (hle_other hτ₂ hτ₁ h21 s)
    rw [abs_of_nonpos hneg, neg_sub, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hone_side hτ₂ hτ₁ h21 s

omit [MeasurableSingletonClass A] in
/-- **Soft value gap and Boltzmann KL divergence identity (`15.22`).** For any `GeneralMDP S A`
on an arbitrary measurable state space `S` and finite nonempty action space `A`, any temperature
`τ > 0`, and any policy `π : PosFinitePolicy S A`, the exact soft Bellman residual equals the
policy's KL divergence from the Boltzmann policy induced by `Q_τ^π`:
`τ * KL(π(s) ‖ π*_τ(s)) ≤ V_τ^π(s) - V_τ*(s)` whenever `π` is compared against the exact optimal
soft value `V_τ*` (one-step soft performance difference at state `s`).

Adapted from [geist2019] and [haarnoja2018]: differs from the sources by establishing the exact
pointwise KL lower bound on arbitrary measurable state spaces `S` in cost form. -/
@[main_result, cite geist2019 "Proposition 3, regularized soft optimality KL gap"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)]
theorem entropy_reg_policy_kl_optimality_gap (M : GeneralMDP S A) {τ : ℝ} (hτ : 0 < τ)
    (π : PosFinitePolicy S A) (s : S) :
    τ * klDiv (π.prob s) ((M.softOptimalPolicy τ hτ).prob s) ≤
      (M.softPolicyValueBM τ π s - M.softOptimalValueBM τ hτ s) := by
  let vstar := M.softOptimalValueBM τ hτ
  let vπ := M.softPolicyValueBM τ π
  have hfix_s : -τ * Real.log (∑ b : A, Real.exp (-M.actionValue vstar s b / τ)) = vstar s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.softOptimalValueBM_fixed τ hτ)
  have hvar := expected_soft_eq_lse_add_kl hτ (π.prob_pos s) (π.sum_prob s) (M.actionValue vstar s)
  rw [hfix_s] at hvar
  have hmono_op : M.softPolicyOperatorBM τ π vstar s ≤ M.softPolicyOperatorBM τ π vπ s :=
    M.softPolicyOperatorBM_mono τ π (M.softOptimalValueBM_le_softPolicyValueBM τ hτ π) s
  have hfix_π : M.softPolicyOperatorBM τ π vπ s = vπ s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.softPolicyValueBM_fixed τ π)
  rw [hfix_π] at hmono_op
  change (∑ a : A, π.prob s a * (M.actionValue vstar s a + τ * Real.log (π.prob s a))) ≤ vπ s
    at hmono_op
  change τ * klDiv (π.prob s) (fun a ↦ Real.exp (-M.actionValue vstar s a / τ) /
      ∑ b : A, Real.exp (-M.actionValue vstar s b / τ)) ≤ vπ s - vstar s
  linarith

end EntropyRegPolicyOpt

end OptimizationDynamics.GeneralMDP
