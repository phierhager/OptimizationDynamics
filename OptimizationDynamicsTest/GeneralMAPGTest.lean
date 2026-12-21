/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralMAPGConvergence
public import OptimizationDynamics.Game.Stochastic.GeneralPolicyGradient

/-!
# Verification tests for general-state multi-agent policy gradients (`18.05`)

Tests `GeneralPolicyGradient.lean` and `GeneralMAPGConvergence.lean` on:
* a concrete 2-player (`Bool`), continuous-state (`ℝ`), two-action (`Bool`) identical-interest
  Markov potential game (`γ = 1/2`);
* exact Matching Pennies entropy-regularized policy extragradient linear convergence
  (`(1 - 1/4)^t`);
* unregularized symmetric MWU duality-gap rate on Matching Pennies;
* `#print axioms` on all 13 `@[main_result]` declarations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralMAPG

open OptimizationDynamics OptimizationDynamics.GeneralMDP
open OptimizationDynamics.FiniteActionMarkovGame

/-- Concrete 2-player, continuous-state (`ℝ`), 2-action (`Bool`) team Markov potential game. -/
noncomputable def teamGame : FiniteActionMarkovGame Bool ℝ (fun _ ↦ Bool) where
  transition := Kernel.deterministic (fun _ : ℝ × (Bool → Bool) ↦ (0 : ℝ)) measurable_const
  isMarkov_transition := by infer_instance
  cost _ _ a := if a true = a false then 0 else 1
  measurable_cost _ :=
    (measurable_of_countable (fun a : Bool → Bool ↦ if a true = a false then (0 : ℝ) else 1)).comp
      measurable_snd
  bounded_cost _ := ⟨1, fun _ a ↦ by by_cases h : a true = a false <;> simp [h]⟩
  discount := ⟨1 / 2, by norm_num⟩
  discount_lt_one := by change (1 / 2 : ℝ) < 1; norm_num

/-- Uniform strictly positive policy `(1/2, 1/2)` on `Bool`. -/
noncomputable def unifBool : PosFinitePolicy ℝ Bool where
  prob _ _ := 1 / 2
  measurable_prob _ := measurable_const
  prob_pos _ _ := by norm_num
  sum_prob _ := by rw [Fintype.sum_bool]; norm_num

/-- `teamGame` is an exact Markov potential game with potential `Φ π = V_true^π(δ_0)`. -/
theorem teamGame_isMarkovPotential :
    teamGame.IsMarkovPotential
      (fun π ↦ teamGame.playerReturn π true (Measure.dirac (0 : ℝ)))
      (Measure.dirac (0 : ℝ)) := by
  intro π i σ
  have hsame : teamGame.playerMDP i = teamGame.playerMDP true := by
    cases i <;> rfl
  have hdev_eq : deviateKernel π i σ.toKernel = jointProfileKernel (Function.update π i σ) := by
    ext s B hB
    have h1 : (deviateKernel π i σ.toKernel s B).toReal =
        (jointProfileKernel (Function.update π i σ) s B).toReal := by
      have hL := integral_deviateKernel π i σ.toKernel s (B.indicator (1 : (Bool → Bool) → ℝ))
      have hR := integral_jointProfileKernel (Function.update π i σ) s
        (B.indicator (1 : (Bool → Bool) → ℝ))
      rw [integral_indicator_one hB] at hL hR
      change (deviateKernel π i σ.toKernel s B).toReal = _ at hL
      change (jointProfileKernel (Function.update π i σ) s B).toReal = _ at hR
      rw [hL, hR, σ.integral_toKernel s]
      have hsplit := sum_jointWeight_mul_eq_player_sum (Function.update π i σ) i s
        (Classical.arbitrary Bool) (B.indicator (1 : (Bool → Bool) → ℝ))
      rw [hsplit]
      refine Finset.sum_congr rfl fun ai _ ↦ ?_
      rw [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hopp : oppWeight (Function.update π i σ) i s a = oppWeight π i s a :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hopp]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  have hret_eq : teamGame.playerReturn π i (Measure.dirac (0 : ℝ)) =
      teamGame.playerReturn π true (Measure.dirac (0 : ℝ)) := by
    dsimp only [playerReturn]; rw [hsame]
  have hdev_ret : teamGame.playerDeviateReturn π i σ.toKernel (Measure.dirac (0 : ℝ)) =
      teamGame.playerReturn (Function.update π i σ) true (Measure.dirac (0 : ℝ)) := by
    have hcongr {κ₁ κ₂ : Kernel ℝ (Bool → Bool)} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
        (h : κ₁ = κ₂) :
        (teamGame.playerMDP true).discountedReturn (stationaryPolicy κ₁) (Measure.dirac 0) =
          (teamGame.playerMDP true).discountedReturn (stationaryPolicy κ₂) (Measure.dirac 0) := by
      subst h; rfl
    dsimp only [playerDeviateReturn, playerReturn]
    rw [hsame]
    exact hcongr hdev_eq
  rw [hret_eq, hdev_ret]

/-- Matching Pennies payoff matrix on `Bool`: `+1` if equal, `-1` if unequal. -/
def mpPayoff (a b : Bool) : ℝ := if a = b then 1 else -1

/-- Non-vacuous exact linear convergence `(3/4)^t` of entropy-regularized PEG on Matching Pennies
from the non-uniform initial profile `p₀ = (3/4, 1/4)`, `q₀ = (1/4, 3/4)`
(`τ = 1`, `Bq = 1`, `η = 1/4`, `η * (Bq + τ) = 1/2 ≤ 1`). -/
theorem test_mp_peg_linear_convergence (t : ℕ) :
    let u : Bool → ℝ := fun _ ↦ 1 / 2
    let p₀ : Bool → ℝ := fun a ↦ if a then 3 / 4 else 1 / 4
    let q₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
    klDiv u (pegSeq mpPayoff 1 (1 / 4) p₀ q₀ t).1 +
      klDiv u (pegSeq mpPayoff 1 (1 / 4) p₀ q₀ t).2 ≤
      (3 / 4 : ℝ) ^ t * (klDiv u p₀ + klDiv u q₀) := by
  intro u p₀ q₀
  have h := zero_sum_regularized_peg_linear_convergence mpPayoff
    (Bq := 1) (τ := 1) (η := 1 / 4) (by norm_num)
    (fun a b ↦ by cases a <;> cases b <;> norm_num [mpPayoff])
    (by norm_num) (by norm_num) (by norm_num)
    (p₀ := p₀) (pstar := u) (q₀ := q₀) (qstar := u)
    (fun a ↦ by cases a <;> norm_num [p₀]) (by rw [Fintype.sum_bool]; norm_num [p₀])
    (fun b ↦ by cases b <;> norm_num [q₀]) (by rw [Fintype.sum_bool]; norm_num [q₀])
    (fun _ ↦ by norm_num [u]) (by rw [Fintype.sum_bool]; norm_num [u])
    (fun _ ↦ by norm_num [u]) (by rw [Fintype.sum_bool]; norm_num [u])
    (fun p q hp_pos hp_sum hq_pos hq_sum ↦ by
      have hp_b : bilinearPayoff mpPayoff u q = 0 := by
        dsimp only [bilinearPayoff, mpPayoff, u]
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring
      have hq_b : bilinearPayoff mpPayoff p u = 0 := by
        dsimp only [bilinearPayoff, mpPayoff, u]
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring
      have he_p : negEntropy u ≤ negEntropy p := by
        have hkl := klDiv_nonneg_of_sum_eq_one (p := p) (q := u)
          (fun a ↦ (hp_pos a).le) hp_sum
          (fun _ ↦ by norm_num [u]) (by rw [Fintype.sum_bool]; norm_num [u])
        have heq : klDiv p u = negEntropy p - negEntropy u := by
          dsimp only [klDiv, negEntropy, u]
          simp only [Fintype.sum_bool]
          rw [Real.log_div (hp_pos true).ne' (by norm_num),
            Real.log_div (hp_pos false).ne' (by norm_num)]
          have hp_s : p true + p false = 1 := by rwa [Fintype.sum_bool] at hp_sum
          linear_combination -hp_s * Real.log (1 / 2 : ℝ)
        linarith
      have he_q : negEntropy u ≤ negEntropy q := by
        have hkl := klDiv_nonneg_of_sum_eq_one (p := q) (q := u)
          (fun b ↦ (hq_pos b).le) hq_sum
          (fun _ ↦ by norm_num [u]) (by rw [Fintype.sum_bool]; norm_num [u])
        have heq : klDiv q u = negEntropy q - negEntropy u := by
          dsimp only [klDiv, negEntropy, u]
          simp only [Fintype.sum_bool]
          rw [Real.log_div (hq_pos true).ne' (by norm_num),
            Real.log_div (hq_pos false).ne' (by norm_num)]
          have hq_s : q true + q false = 1 := by rwa [Fintype.sum_bool] at hq_sum
          linear_combination -hq_s * Real.log (1 / 2 : ℝ)
        linarith
      linarith) t
  have hrate : (1 : ℝ) - 1 / 4 * 1 = 3 / 4 := by norm_num
  rwa [hrate] at h

/-- Non-vacuous instantiation of `zero_sum_unregularized_mwu_duality_gap_le` on Matching Pennies
(`Bq = 1`, `η = 1/4`, `T = 4`, pure comparators `(1, 0)` vs `(0, 1)`). -/
theorem test_mp_unregularized_mwu_duality_gap :
    let pairSeq : ℕ → (Bool → ℝ) × (Bool → ℝ) := fun t ↦
      Nat.rec (fun _ ↦ (Fintype.card Bool : ℝ)⁻¹, fun _ ↦ (Fintype.card Bool : ℝ)⁻¹)
        (fun _ pq ↦
          (mirrorStep pq.1 (rowPayoff mpPayoff pq.2) (1 / 4),
           mirrorStep pq.2 (fun b ↦ -colPayoff mpPayoff pq.1 b) (1 / 4))) t
    let pBar : Bool → ℝ := fun a ↦ (4 : ℝ)⁻¹ * ∑ t ∈ Finset.range 4, (pairSeq t).1 a
    let qBar : Bool → ℝ := fun b ↦ (4 : ℝ)⁻¹ * ∑ t ∈ Finset.range 4, (pairSeq t).2 b
    bilinearPayoff mpPayoff pBar (fun b ↦ if b then 1 else 0) -
      bilinearPayoff mpPayoff (fun a ↦ if a then 0 else 1) qBar ≤
      2 * Real.log 2 + 1 / 2 := by
  have h := zero_sum_unregularized_mwu_duality_gap_le mpPayoff
    (Bq := 1) (η := 1 / 4) (by norm_num)
    (fun a b ↦ by cases a <;> cases b <;> norm_num [mpPayoff])
    (by norm_num) (by norm_num) (T := 4) (by norm_num)
    (fun a ↦ if a then 0 else 1) (fun b ↦ if b then 1 else 0)
    (fun a ↦ by cases a <;> norm_num) (by rw [Fintype.sum_bool]; norm_num)
    (fun b ↦ by cases b <;> norm_num) (by rw [Fintype.sum_bool]; norm_num)
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [hcard] at h ⊢
  dsimp only at h ⊢
  norm_num at h ⊢
  linarith

-- Axiom checks for all 13 `@[main_result]` declarations (`18.05`)
#print axioms OptimizationDynamics.FiniteActionMarkovGame.general_player_policy_gradient_density
#print axioms OptimizationDynamics.FiniteActionMarkovGame.general_player_policy_gradient_score
#print axioms
  OptimizationDynamics.FiniteActionMarkovGame.general_player_policy_gradient_advantage_baseline
#print axioms OptimizationDynamics.FiniteActionMarkovGame.general_player_policy_gradient_bochner
#print axioms OptimizationDynamics.FiniteActionMarkovGame.general_player_nash_gap_le_concentrability
#print axioms OptimizationDynamics.FiniteActionMarkovGame.general_softmax_nash_gap_le_grad_norm
#print axioms OptimizationDynamics.FiniteActionMarkovGame.markov_potential_nash_gap_eq_potential_gap
#print axioms
  OptimizationDynamics.FiniteActionMarkovGame.markov_potential_pg_average_grad_norm_sq_le
#print axioms OptimizationDynamics.FiniteActionMarkovGame.markov_potential_pg_nash_gap_rate_inv_sqrt
#print axioms
  OptimizationDynamics.FiniteActionMarkovGame.markov_potential_npg_nash_gap_rate_inv_steps
#print axioms OptimizationDynamics.FiniteActionMarkovGame.zero_sum_unregularized_mwu_duality_gap_le
#print axioms
  OptimizationDynamics.FiniteActionMarkovGame.zero_sum_regularized_peg_linear_convergence
#print axioms OptimizationDynamics.FiniteActionMarkovGame.soft_shapley_operator_contracting

end OptimizationDynamicsTest.GeneralMAPG
