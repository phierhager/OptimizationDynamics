/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.QuantitativeFictitiousPlay

/-!
# Regression tests for quantitative, smooth, and stochastic fictitious play (`11.02`–`11.04`)
-/

open Set Finset Matrix OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.QuantitativeFictitiousPlay

/-- Matching pennies payoff matrix. -/
def matchingPennies : Matrix Bool Bool ℝ :=
  fun i j ↦ if i = j then 1 else -1

example {x : ℝ → Bool → ℝ} {y : ℝ → Bool → ℝ}
    (h : IsZeroSumFictitiousPlayODE matchingPennies x y) {t : ℝ} (ht : 0 ≤ t) :
    dualityGap (simplex Bool) (simplex Bool) (fun u v ↦ u ⬝ᵥ matchingPennies *ᵥ v) (x t) (y t) =
      dualityGap (simplex Bool) (simplex Bool) (fun u v ↦ u ⬝ᵥ matchingPennies *ᵥ v) (x 0) (y 0) /
        (1 + t) :=
  zeroSumFictitiousPlay_continuous_inv_time_rate matchingPennies h ht

example {τ : ℝ} {x : ℝ → Bool → ℝ} {y : ℝ → Bool → ℝ}
    (h : IsSmoothZeroSumSolution matchingPennies τ x y) {t : ℝ} (ht : 0 ≤ t) :
    entropyRegGap matchingPennies τ (x t) (y t) ≤
        Real.exp (-t) * entropyRegGap matchingPennies τ (x 0) (y 0) ∧
      dualityGap (simplex Bool) (simplex Bool) (fun u v ↦ u ⬝ᵥ matchingPennies *ᵥ v) (x t) (y t) ≤
        Real.exp (-t) * entropyRegGap matchingPennies τ (x 0) (y 0) +
          τ * (Real.log (Fintype.card Bool : ℝ) + Real.log (Fintype.card Bool : ℝ)) :=
  smoothFictitiousPlay_continuous_reg_gap_decay matchingPennies h ht

/-- Concrete two-player normal-form game with `K = 1/4` coupling for logit QRE / smooth FP. -/
noncomputable def mildGameLoss (i : Bool) (a : Bool → Bool) : ℝ :=
  (if i then 1 / 8 else -1 / 8) * (if a false = a true then 1 else -1)

private lemma mildGameLoss_lip (i : Bool) (x y : ∀ _j : Bool, Bool → ℝ) :
    ‖lossVector mildGameLoss i x - lossVector mildGameLoss i y‖ ≤ (1 / 4) * ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro b
  simp only [Pi.sub_apply]
  have hj : ‖x (!i) - y (!i)‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) (!i)
  have hb : ∀ c : Bool, |x (!i) c - y (!i) c| ≤ ‖x - y‖ := fun c ↦
    (norm_le_pi_norm (x (!i) - y (!i)) c).trans hj
  have hsum_eq : ∀ z : ∀ _j : Bool, Bool → ℝ,
      lossVector mildGameLoss i z b =
        ∑ p : Bool × Bool,
          (if i = false then (if p.1 = b then 1 else 0) else z false p.1) *
          (if i = true then (if p.2 = b then 1 else 0) else z true p.2) *
          ((if i then 1 / 8 else -1 / 8) * (if p.1 = p.2 then 1 else -1)) := by
    intro z
    unfold lossVector expectedLoss mildGameLoss
    rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd Bool).symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨p0, p1⟩
    rcases i with _ | _ <;> rcases p0 with _ | _ <;> rcases p1 with _ | _ <;>
      simp [deviate, Equiv.boolArrowEquivProd, Pi.single_apply]
  rw [hsum_eq x, hsum_eq y]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Real.norm_eq_abs]
  rcases i with _ | _ <;> rcases b with _ | _ <;>
    simp only [Bool.not_false, Bool.not_true] at hb <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, one_mul, zero_mul,
      mul_one, mul_zero, zero_add, add_zero] <;>
    exact abs_le.mpr ⟨by linarith [abs_le.mp (hb false), abs_le.mp (hb true)],
      by linarith [abs_le.mp (hb false), abs_le.mp (hb true)]⟩

example {xStar : ∀ _j : Bool, Bool → ℝ} (hqre : IsLogitQRE mildGameLoss 1 xStar) :
    (∀ n : ℕ, ‖dampedLogitFictitiousPlay mildGameLoss 1 (fun _ ↦ 1 / 2)
        (fun _ ↦ simplexBarycenter Bool) n - xStar‖ ≤
      (∏ _k ∈ range n, (1 - (1 / 2 : ℝ) * (1 - 2 * (1 / 4) / 1))) *
        ‖(fun _ ↦ simplexBarycenter Bool) - xStar‖) ∧
    (Filter.Tendsto (dampedLogitFictitiousPlay mildGameLoss 1 (fun _ ↦ 1 / 2)
        (fun _ ↦ simplexBarycenter Bool)) Filter.atTop (nhds xStar)) := by
  have hconv := dampedLogitFictitiousPlay_converges_to_qre mildGameLoss (K := 1 / 4) (τ := 1)
    (by norm_num) (by norm_num) mildGameLoss_lip hqre
    (η := fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ simplexBarycenter Bool)
  refine ⟨hconv.1, hconv.2 ?_⟩
  have hsum : (fun n : ℕ ↦ ∑ _k ∈ range n, (1 / 2 : ℝ)) = fun n : ℕ ↦ (n : ℝ) * (1 / 2) := by
    ext n
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  exact Filter.Tendsto.atTop_mul_const (by norm_num) tendsto_natCast_atTop_atTop

example {xStar : ∀ _j : Bool, Bool → ℝ} (hqre : IsLogitQRE mildGameLoss 1 xStar)
    (i : Bool) {y : Bool → ℝ} (hy : y ∈ simplex Bool) :
    expectedLoss mildGameLoss i xStar - expectedLoss mildGameLoss i (deviate xStar i y) ≤
      1 * Real.log (Fintype.card Bool : ℝ) :=
  isLogitQRE_approx_nash mildGameLoss hqre i hy

end OptimizationDynamicsTest.QuantitativeFictitiousPlay
