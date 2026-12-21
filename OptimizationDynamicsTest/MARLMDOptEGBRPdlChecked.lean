/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MARL.MultiAgentPerformanceDiff
import OptimizationDynamics.Convergence.MARL.PolicySpaceMirrorDescent
import OptimizationDynamics.Convergence.MARL.OptimisticPolicyOpt
import OptimizationDynamics.Convergence.MARL.ExtragradientPolicyOpt
import OptimizationDynamics.Convergence.MARL.RegularizedBestResponse

/-!
# Checked tests for MARL PMD, Optimistic PO, EG, Reg-BR, and PDL (`18.08–18.12`)

Concrete non-vacuous witnesses for roadmap entries `18.08`, `18.09`, `18.10`, `18.11`, and `18.12`,
together with `#print axioms` checks on all 20 `@[main_result]` declarations.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace OptimizationDynamicsTest.MARLMDOptEGBRPdlChecked

open OptimizationDynamics
open OptimizationDynamics.GeneralMDP
open OptimizationDynamics.GeneralMarkovGame
open OptimizationDynamics.MARL

/-! ### `18.08`: Concrete KL multiplicative-weights PMD three-point witness -/

noncomputable def pol0 : PosFinitePolicy Unit Bool where
  prob _ _ := 1 / 2
  measurable_prob _ := measurable_const
  prob_pos _ _ := by norm_num
  sum_prob _ := by norm_num [Fintype.sum_bool]

noncomputable def pol1 : PosFinitePolicy Unit Bool where
  prob s a := mirrorStep (pol0.prob s) (fun b ↦ if b then 1 else 0) 1 a
  measurable_prob _ := measurable_of_finite _
  prob_pos s a := mirrorStep_pos (pol0.prob_pos s) _ 1 a
  sum_prob s := sum_mirrorStep_eq_one (pol0.prob_pos s) _ 1

example :
    IsPMDStep (klSimplexBregman Bool) 1 (fun _ b ↦ if b then 1 else 0) pol0 pol1 :=
  ma_pmd_kl_multiplicative_weights_step 1 _ pol0 pol1 (fun _ _ ↦ rfl)

/-! ### `18.09`: Concrete OGDA Hilbert-space witness on `ℝ` -/

noncomputable def ogdaPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := ogdaPair k
    let zNext := p.2 - (1 / 4 : ℝ) * p.1
    (zNext - (1 / 4 : ℝ) * p.1, zNext)

example :
    (3 : ℝ)⁻¹ * ∑ t ∈ range 3, ⟪(fun x : ℝ ↦ x) (ogdaPair t).1, (ogdaPair t).1 - 0⟫_ℝ ≤
      (‖(0 : ℝ) - (ogdaPair 0).2‖ ^ 2 / (2 * (1 / 4 : ℝ)) +
        (1 / 4 : ℝ) * ‖(ogdaPair 0).1‖ ^ 2) / 3 :=
  optimistic_ogda_hilbert_fast_saddle_rate (E := ℝ)
    (F := fun x : ℝ ↦ x) (L := 1) (η := 1 / 4) (by norm_num) zero_le_one (by norm_num)
    (fun a b ↦ by simp)
    (fun t ↦ (ogdaPair t).1) (fun t ↦ (ogdaPair t).2)
    rfl (fun _ ↦ by rfl) (fun _ ↦ by rfl)
    0 (by norm_num)

/-! ### `18.10`: Concrete extragradient contraction witness on `ℝ` -/

example :
    ‖(fun t : ℕ ↦ ((3 / 4 : ℝ) ^ t : ℝ)) 4 - 0‖ ^ 2 ≤
      (1 - (1 / 2 : ℝ) * 1 / 2) ^ 4 * ‖(1 : ℝ) - 0‖ ^ 2 := by
  exact extragradient_hilbert_last_iterate_contract (E := ℝ)
    (F := fun x : ℝ ↦ x) (xStar := 0) (κ := 1) (L := 1) (η := 1 / 2)
    zero_lt_one zero_le_one (by norm_num) (by norm_num) rfl
    (fun a ↦ by simp [sq]) (fun a b ↦ by simp)
    (fun t ↦ (3 / 4 : ℝ) ^ t) (fun t ↦ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ t)
    (fun t ↦ by ring) (fun t ↦ by rw [pow_succ]; ring) 4

/-! ### `18.11`: Concrete softmax best-response Lipschitz & QRE witness on `Bool` -/

example :
    ∑ a : Bool, |softmaxBR (fun b : Bool ↦ if b then 1 else 0) 2 a -
        softmaxBR (fun _ : Bool ↦ 0) 2 a| ≤ (1 / 2 : ℝ) * 1 :=
  reg_br_softmax_l1_lipschitz (A := Bool) (τ := 2) (ε := 1) (by norm_num) zero_le_one
    (fun b ↦ if b then 1 else 0) (fun _ ↦ 0) (fun a ↦ by cases a <;> norm_num)

example :
    let q : Bool → ℝ := fun b ↦ if b then 1 else 0
    ∑ a : Bool, softmaxBR q 1 a * q a + 1 * negEntropy (softmaxBR q 1) =
      -1 * Real.log (∑ b : Bool, Real.exp (-q b / 1)) := by
  let q : Bool → ℝ := fun b ↦ if b then 1 else 0
  exact (reg_br_softmax_optimality_and_uniqueness (A := Bool) (τ := 1) zero_lt_one q
    (p := softmaxBR q 1) (softmaxBR_pos q 1) (sum_softmaxBR q 1)).2.1

example :
    let br := softmaxBR (fun _ : Bool ↦ (0 : ℝ)) 2
    ∀ k : ℕ, ∑ a : Bool, |(fun _ : ℕ ↦ br) k a - br a| ≤
      (1 - 1 * (1 - 0 / 2)) ^ k * ∑ a : Bool, |br a - br a| :=
  fun k ↦ reg_br_fictitious_play_linear_convergence (A := Bool)
    (F := fun _ _ ↦ (0 : ℝ)) (τ := 2) (L := 0) (α := 1)
    (by norm_num) le_rfl (by norm_num) zero_lt_one le_rfl
    (fun _ _ _ ↦ by simp)
    (softmaxBR (fun _ : Bool ↦ (0 : ℝ)) 2) (fun _ ↦ rfl)
    (fun _ ↦ softmaxBR (fun _ : Bool ↦ (0 : ℝ)) 2) (fun _ _ ↦ by ring) k

/-! ### `18.12`: Concrete 2-player `GeneralMarkovGame` witness -/

private abbrev DemoAct := Set.Icc (0 : ℝ) 1

private instance : Nonempty DemoAct := ⟨⟨0, by constructor <;> norm_num⟩⟩

private def demoZero : DemoAct := ⟨0, by constructor <;> norm_num⟩

noncomputable def demoGame : GeneralMarkovGame (Fin 2) Unit (fun _ ↦ DemoAct) where
  transition := Kernel.const (Unit × (∀ _ : Fin 2, DemoAct)) (Measure.dirac ())
  isMarkov_transition := inferInstance
  admissible _ _ := Set.univ
  nonempty_admissible _ _ := Set.univ_nonempty
  isCompact_admissible _ _ := isCompact_univ
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const Set.univ
  cost i _ a := (a i : ℝ)
  measurable_cost i :=
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).measurable
  bounded_cost i := ⟨1, fun _ a ↦ by
    rw [abs_of_nonneg (a i).2.1]; exact (a i).2.2⟩
  continuous_cost_right i _ := continuous_subtype_val.comp (continuous_apply i)
  setwiseContinuous_transition v _ := by
    simp only [Kernel.const_apply]; exact continuous_const
  discount _ := ⟨1 / 2, by norm_num⟩
  discount_lt_one _ := by change (1 / 2 : ℝ) < 1; norm_num

noncomputable def demoProf : StationaryProfile (Fin 2) Unit (fun _ ↦ DemoAct) where
  kernel _ := Kernel.const Unit (Measure.dirac demoZero)
  isMarkov _ := inferInstance

example :
    demoGame.playerReturn (stationaryHistoryProfile demoProf) 0 (Measure.dirac ()) -
        demoGame.playerReturn (stationaryHistoryProfile demoProf) 0 (Measure.dirac ()) =
      (1 - (demoGame.discount 0 : ℝ))⁻¹ *
        ∫ s, (∫ ai, demoGame.playerAdvantage demoProf 0 s ai ∂demoProf.kernel 0 s)
          ∂(demoGame.bestResponseMDP demoProf 0).stateOccupationMeasure
            (stationaryPolicy (demoProf.kernel 0)) (Measure.dirac ()) := by
  have h := ma_unilateral_performance_difference demoGame demoProf 0 (demoProf.kernel 0)
    (Measure.dirac ())
  rwa [updateStationary_self' demoProf 0] at h

lemma demoGame_stationaryValue_eq_zero (i : Fin 2) :
    demoGame.stationaryValue demoProf i = 0 := by
  have hfix : demoGame.playerEvalOperator demoProf i 0 = 0 := by
    ext s
    change ∫ a_all, (demoGame.cost i s a_all +
        (demoGame.discount i : ℝ) * ∫ s', (0 : BoundedMeasurable Unit) s'
          ∂demoGame.transition (s, a_all))
        ∂jointStationaryKernel demoProf s = 0
    have hzero_int : ∀ a_all : ∀ _ : Fin 2, DemoAct,
        (∫ s', (0 : BoundedMeasurable Unit) s' ∂demoGame.transition (s, a_all)) = 0 :=
      fun _ ↦ by simp
    simp_rw [hzero_int, mul_zero, add_zero]
    have hdirac : jointStationaryKernel demoProf s = Measure.dirac (fun _ ↦ demoZero) := by
      have h1 : ∀ j : Fin 2, demoProf.kernel j s = Measure.dirac demoZero := fun _ ↦ rfl
      refine Measure.pi_eq fun E _ ↦ ?_
      simp only [h1]
      by_cases h0 : demoZero ∈ E 0 <;> by_cases h2 : demoZero ∈ E 1 <;>
        simp [Fin.forall_fin_two, h0, h2]
    rw [hdirac]
    change (∫ a_all : ∀ _ : Fin 2, DemoAct, (a_all i : ℝ) ∂Measure.dirac (fun _ ↦ demoZero)) = 0
    exact (integral_dirac' (fun a_all : ∀ _ : Fin 2, DemoAct ↦ (a_all i : ℝ))
      (fun _ ↦ demoZero)
      (continuous_subtype_val.comp (continuous_apply i)).stronglyMeasurable).trans
      (rfl : (demoZero : ℝ) = 0)
  exact (demoGame.stationaryValue_unique demoProf i hfix).symm

example :
    demoGame.playerNashGap (Measure.dirac ()) demoProf 0 ≤
      0 / (1 - (demoGame.discount 0 : ℝ)) :=
  (ma_advantage_nash_gap_upper_bound demoGame (Measure.dirac ()) demoProf (fun _ ↦ 0)
    (fun _ ↦ le_rfl) (by
      intro i s ai _
      have hv : demoGame.stationaryValue demoProf i = 0 := demoGame_stationaryValue_eq_zero i
      change -0 ≤ (demoGame.bestResponseMDP demoProf i).actionValue
        (demoGame.stationaryValue demoProf i) s ai - demoGame.stationaryValue demoProf i s
      rw [hv]
      have hz : (0 : BoundedMeasurable Unit) s = 0 := rfl
      simp only [neg_zero, hz, GeneralMDP.actionValue, integral_zero, mul_zero, add_zero,
        sub_zero]
      exact integral_nonneg fun a_all ↦ show (0 : ℝ) ≤ (a_all i : ℝ) from (a_all i).2.1)).1 0

/-! ### `#print axioms` verification for all 20 `@[main_result]` theorems -/

#print axioms OptimizationDynamics.MARL.ma_unilateral_performance_difference
#print axioms OptimizationDynamics.MARL.ma_joint_performance_difference
#print axioms OptimizationDynamics.MARL.ma_telescoping_player_swap_difference
#print axioms OptimizationDynamics.MARL.ma_advantage_nash_gap_upper_bound
#print axioms OptimizationDynamics.MARL.ma_pmd_kl_multiplicative_weights_step
#print axioms OptimizationDynamics.MARL.ma_pmd_unilateral_improvement
#print axioms OptimizationDynamics.MARL.ma_pmd_potential_game_sublinear_rate
#print axioms OptimizationDynamics.MARL.ma_pmd_zero_sum_saddle_regret
#print axioms OptimizationDynamics.MARL.optimistic_pmd_rvu_regret_bound
#print axioms OptimizationDynamics.MARL.optimistic_pmd_zero_sum_fast_rate
#print axioms OptimizationDynamics.MARL.optimistic_gradient_hilbert_rvu_bound
#print axioms OptimizationDynamics.MARL.optimistic_ogda_hilbert_fast_saddle_rate
#print axioms OptimizationDynamics.MARL.mirror_prox_policy_one_step_descent
#print axioms OptimizationDynamics.MARL.mirror_prox_policy_saddle_rate
#print axioms OptimizationDynamics.MARL.extragradient_hilbert_saddle_rate
#print axioms OptimizationDynamics.MARL.extragradient_hilbert_last_iterate_contract
#print axioms OptimizationDynamics.MARL.reg_br_softmax_optimality_and_uniqueness
#print axioms OptimizationDynamics.MARL.reg_br_softmax_l1_lipschitz
#print axioms OptimizationDynamics.MARL.reg_br_fictitious_play_linear_convergence
#print axioms OptimizationDynamics.MARL.reg_br_zero_sum_qre_approx_nash

end OptimizationDynamicsTest.MARLMDOptEGBRPdlChecked
