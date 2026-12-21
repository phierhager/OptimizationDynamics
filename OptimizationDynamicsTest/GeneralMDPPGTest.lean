/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
public import OptimizationDynamics.DecisionProcess.General.PolicyGradient
public import OptimizationDynamics.DecisionProcess.General.PolicyGradientDomination

/-!
# Verification tests for general-state policy gradient theory (`15.13`, `15.18`, `15.19`)

Tests `PolicyGradient.lean`, `PolicyGradientDomination.lean`, and
`GlobalPolicyOptimization.lean` with concrete non-vacuous witnesses on a continuous-state (`ℝ`)
two-action (`Bool`) `GeneralMDP` (`γ = 1/2`), verifying `npg_mirror_descent_rate_inv_steps`,
`entropy_npg_exact_spi_rate`, `pg_smooth_pl_rate_inv_steps`, and `#print axioms` on all 16
`@[main_result]` declarations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralMDPPG

open OptimizationDynamics OptimizationDynamics.GeneralMDP

/-- Concrete continuous-state (`ℝ`), two-action (`Bool`) MDP with deterministic transition to `0`,
action cost `0` for `true` and `1` for `false`, and discount factor `γ = 1/2`. -/
noncomputable def twoActionMDP : GeneralMDP ℝ Bool where
  transition := Kernel.deterministic (fun _ : ℝ × Bool ↦ (0 : ℝ)) measurable_const
  isMarkov_transition := by infer_instance
  admissible _ := Set.univ
  nonempty_admissible _ := Set.univ_nonempty
  isCompact_admissible _ := isCompact_univ
  isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
  cost _ a := if a then 0 else 1
  measurable_cost := measurable_of_countable (fun a : Bool ↦ if a then (0 : ℝ) else 1) |>.comp
    measurable_snd
  bounded_cost := ⟨1, fun _ a ↦ by cases a <;> norm_num⟩
  discount := ⟨1 / 2, by norm_num⟩
  discount_lt_one := by change (1 / 2 : ℝ) < 1; norm_num

/-- Uniform strictly positive policy `(1/2, 1/2)` on `Bool`. -/
noncomputable def uniformPolicy : PosFinitePolicy ℝ Bool where
  prob _ _ := 1 / 2
  measurable_prob _ := measurable_const
  prob_pos _ _ := by norm_num
  sum_prob _ := by rw [Fintype.sum_bool]; norm_num

/-- Non-vacuous instantiation of `npg_mirror_descent_rate_inv_steps` on `twoActionMDP`. -/
theorem test_npg_mirror_descent_rate_inv_steps :
    let πT := PosFinitePolicy.npgSeq twoActionMDP 1 uniformPolicy 2
    twoActionMDP.discountedReturn (stationaryPolicy πT.toKernel) (Measure.dirac (0 : ℝ)) -
      twoActionMDP.discountedReturn (stationaryPolicy uniformPolicy.toKernel)
        (Measure.dirac (0 : ℝ)) ≤ 4 * twoActionMDP.costBound := by
  have hkl : Integrable (fun s : ℝ ↦ klDiv (uniformPolicy.prob s) (uniformPolicy.prob s))
      (twoActionMDP.stateOccupationMeasure (stationaryPolicy uniformPolicy.toKernel)
        (Measure.dirac (0 : ℝ))) := by
    simp [klDiv_self]
  have h := PosFinitePolicy.npg_mirror_descent_rate_inv_steps twoActionMDP uniformPolicy
    uniformPolicy (Measure.dirac (0 : ℝ)) (η := 1) (by norm_num) (T := 2) (by norm_num) hkl
  have hkl_zero : ∫ s, klDiv (uniformPolicy.prob s) (uniformPolicy.prob s)
      ∂twoActionMDP.stateOccupationMeasure (stationaryPolicy uniformPolicy.toKernel)
        (Measure.dirac (0 : ℝ)) = 0 := by
    simp [klDiv_self]
  have hγ : (twoActionMDP.discount : ℝ) = 1 / 2 := rfl
  dsimp only at h ⊢
  rw [hkl_zero, hγ] at h
  norm_num at h
  linarith

/-- Constant bounded measurable function on `ℝ`. -/
noncomputable def constBM (c : ℝ) : BoundedMeasurable ℝ where
  toFun _ := c
  measurable_toFun := measurable_const
  exists_bound := ⟨|c|, fun _ ↦ le_rfl⟩

/-- Non-vacuous instantiation of `entropy_npg_exact_spi_rate` on `twoActionMDP` at `τ = 1`. -/
theorem test_entropy_npg_exact_spi_rate (t : ℕ) (s : ℝ) :
    twoActionMDP.softPolicyValueBM 1 (twoActionMDP.entropyNpgSeq 1 1⁻¹ uniformPolicy t) s -
      twoActionMDP.softOptimalValueBM 1 (by norm_num) s ≤
      (1 / 2 : ℝ) ^ t * (2 + 3 * Real.log 2) := by
  have hv_le (x : ℝ) : twoActionMDP.softPolicyValueBM 1 uniformPolicy x ≤ 2 := by
    refine twoActionMDP.softPolicyValueBM_le_of_le_operator 1 uniformPolicy (v := constBM 2)
      (fun y ↦ ?_) x
    have hlog_neg : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    change ∑ a : Bool, (1 / 2 : ℝ) *
        ((if a then (0 : ℝ) else 1) + (1 / 2 : ℝ) * (∫ _ : ℝ, (2 : ℝ) ∂Measure.dirac 0) +
          1 * Real.log (1 / 2 : ℝ)) ≤ 2
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, integral_const, probReal_univ,
      one_smul]
    linarith
  have hopt_ge (x : ℝ) : -2 * Real.log 2 ≤ twoActionMDP.softOptimalValueBM 1 (by norm_num) x := by
    have hpol := twoActionMDP.softPolicyValueBM_softOptimalPolicy 1 (by norm_num)
    rw [← congrArg (fun g : BoundedMeasurable ℝ ↦ g x) hpol]
    refine twoActionMDP.le_softPolicyValueBM_of_operator_le 1
      (twoActionMDP.softOptimalPolicy 1 (by norm_num)) (v := constBM (-2 * Real.log 2))
      (fun y ↦ ?_) x
    set π := twoActionMDP.softOptimalPolicy 1 (by norm_num)
    have hne := (negEntropy_bounds (π.prob_pos y) (π.sum_prob y)).1
    have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
    rw [hcard] at hne
    change -2 * Real.log 2 ≤ ∑ a : Bool, π.prob y a *
        ((if a then (0 : ℝ) else 1) + (1 / 2 : ℝ) *
            (∫ _ : ℝ, (-2 * Real.log 2 : ℝ) ∂Measure.dirac 0) +
          1 * Real.log (π.prob y a))
    have hcost_nn (a : Bool) : 0 ≤ π.prob y a * (if a then (0 : ℝ) else 1) := by
      cases a <;> simp [(π.prob_pos y _).le]
    have hrew : ∑ a : Bool, π.prob y a *
          ((if a then (0 : ℝ) else 1) + (1 / 2 : ℝ) *
              (∫ _ : ℝ, (-2 * Real.log 2 : ℝ) ∂Measure.dirac 0) +
            1 * Real.log (π.prob y a)) =
        (∑ a : Bool, π.prob y a * (if a then (0 : ℝ) else 1)) +
          (-Real.log 2) * (∑ a : Bool, π.prob y a) + negEntropy (π.prob y) := by
      dsimp only [negEntropy]
      simp only [integral_const, probReal_univ, one_smul, mul_add, Finset.sum_add_distrib,
        one_mul, Finset.mul_sum]
      simp only [Fintype.sum_bool]
      ring
    rw [hrew, π.sum_prob y, mul_one]
    have hcs := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ hcost_nn a
    linarith
  have hΨ₀ (x : ℝ) :
      (twoActionMDP.softPolicyValueBM 1 uniformPolicy x -
        twoActionMDP.softOptimalValueBM 1 (by norm_num) x) +
        (1 : ℝ) * klDiv ((twoActionMDP.softOptimalPolicy 1 (by norm_num)).prob x)
          (uniformPolicy.prob x) ≤ 2 + 3 * Real.log 2 := by
    have hkl : klDiv ((twoActionMDP.softOptimalPolicy 1 (by norm_num)).prob x)
        (uniformPolicy.prob x) ≤ Real.log 2 := by
      have h := klDiv_uniform_le_log_card
        (fun a ↦ ((twoActionMDP.softOptimalPolicy 1 (by norm_num)).prob_pos x a).le)
        ((twoActionMDP.softOptimalPolicy 1 (by norm_num)).sum_prob x)
      simpa [uniformPolicy] using h
    linarith [hv_le x, hopt_ge x]
  exact twoActionMDP.entropy_npg_exact_spi_rate 1 (by norm_num) uniformPolicy
    (Ψ₀ := 2 + 3 * Real.log 2) hΨ₀ t s

/-- Non-vacuous instantiation of `pg_smooth_pl_rate_inv_steps` on `Δ t = 1 / (t + 2)`. -/
theorem test_pg_smooth_pl_rate_inv_steps {t : ℕ} (ht : 0 < t) :
    (1 : ℝ) / ((t : ℝ) + 2) ≤ ((1 / 2 : ℝ) * (t : ℝ))⁻¹ := by
  have h := pg_smooth_pl_rate_inv_steps (Δ := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2))
    (α := 1 / 2) (by norm_num) (fun n ↦ by positivity) (fun n ↦ by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      have h2 : (0 : ℝ) < (n : ℝ) + 3 := by linarith
      change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 2) ≤
        (1 : ℝ) / ((n : ℝ) + 2) - (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 2)) ^ 2
      push_cast
      rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring]
      have hdiff : (1 : ℝ) / ((n : ℝ) + 2) - (1 : ℝ) / ((n : ℝ) + 3) =
          1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
        field_simp; ring
      have hcmp : (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 2)) ^ 2 ≤
          1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
        rw [show (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 2)) ^ 2 =
            1 / (2 * ((n : ℝ) + 2) ^ 2) by field_simp]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith) ht
  exact h

-- Axiom checks for all 16 `@[main_result]` declarations (`15.13`, `15.18`, `15.19`)
#print axioms DiffPolicyDensity.policy_gradient_general_density
#print axioms DiffPolicyDensity.policy_gradient_general_score
#print axioms DiffPolicyDensity.policy_gradient_general_advantage_baseline
#print axioms DiffPolicyDensity.policy_gradient_general_bochner
#print axioms OptimizationDynamics.GeneralMDP.average_cost_policy_gradient_general
#print axioms OptimizationDynamics.GeneralMDP.policyValue_sub_le_advantage_concentrability
#print axioms OptimizationDynamics.GeneralMDP.policyValue_sub_optimal_le_bellman_residual
#print axioms OptimizationDynamics.GeneralMDP.compatible_fa_transfer_error_domination
#print axioms OptimizationDynamics.GeneralMDP.compatible_fa_concentrability_domination
#print axioms OptimizationDynamics.GeneralMDP.compatible_fa_stationary_subopt_le
#print axioms OptimizationDynamics.GeneralMDP.softmax_gradient_domination_general
#print axioms OptimizationDynamics.GeneralMDP.PosFinitePolicy.npg_mirror_descent_rate_inv_steps
#print axioms OptimizationDynamics.GeneralMDP.entropy_npg_linear_convergence
#print axioms OptimizationDynamics.GeneralMDP.entropy_npg_exact_spi_rate
#print axioms OptimizationDynamics.GeneralMDP.unregularized_value_gap_of_entropy_npg
#print axioms OptimizationDynamics.GeneralMDP.pg_smooth_pl_rate_inv_steps

end OptimizationDynamicsTest.GeneralMDPPG
