/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.RegretMatchingPlusExtensions
import OptimizationDynamics.Convergence.Game.BanditRegretMatching

/-!
# Verification tests for Section 11 checked theorems (`11.05`, `11.06`, `11.08`)

Concrete Matching Pennies (`Fin 2`) instantiations for linear-averaging RM+, two-sided
`DCFR(3/2, 0)`, bandit importance-weighted regret matching, and bandit Hart–Mas-Colell
internal/swap regret, plus `#print axioms` on all 7 `@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.RegretMatchingChecked

open Finset MeasureTheory Set OptimizationDynamics.Game

noncomputable section

private def matchingPennies (i j : Fin 2) : ℝ := if i = j then 1 else 0

private def ℓMP (t : ℕ) (a : Fin 2) : ℝ := if (t + a.val) % 2 = 0 then 1 else 0

private lemma ℓMP_mem (t : ℕ) (a : Fin 2) : ℓMP t a ∈ Icc (0 : ℝ) 1 := by
  dsimp [ℓMP]; split_ifs <;> norm_num

private lemma ℓMP_diff (t : ℕ) (a b : Fin 2) : |ℓMP t a - ℓMP t b| ≤ 1 := by
  dsimp [ℓMP]; split_ifs <;> norm_num

/-! ### 1. Linear-Averaging RM+ and Two-Sided DCFR (`11.06`) -/

example (x y : ℕ → Fin 2 → ℝ)
    (hx : ∀ t, x t ∈ OptimizationDynamics.simplex (Fin 2))
    (hy : ∀ t, y t ∈ OptimizationDynamics.simplex (Fin 2))
    (hx_alg : ∀ t, x t = weightedRegretMatchingPlusStrategy (fun s ↦ (s : ℝ) + 1)
      (fun s i ↦ ∑ j, matchingPennies i j * y s j) t)
    (hy_alg : ∀ t, y t = weightedRegretMatchingPlusStrategy (fun s ↦ (s : ℝ) + 1)
      (fun s j ↦ -(∑ i, x s i * matchingPennies i j)) t)
    {T : ℕ} (hT : 0 < T) (iStar jStar : Fin 2) :
    let w (t : ℕ) : ℝ := (t : ℝ) + 1
    let W := ∑ t ∈ range T, w t
    let xBar : Fin 2 → ℝ := fun i ↦ W⁻¹ * ∑ t ∈ range T, w t * x t i
    let yBar : Fin 2 → ℝ := fun j ↦ W⁻¹ * ∑ t ∈ range T, w t * y t j
    let ε := (1 : ℝ) * Real.sqrt (4 * (Fintype.card (Fin 2) : ℝ) / (3 * (T : ℝ))) +
      (1 : ℝ) * Real.sqrt (4 * (Fintype.card (Fin 2) : ℝ) / (3 * (T : ℝ)))
    (∑ i, xBar i * ∑ j, matchingPennies i j * yBar j) -
        (∑ j, matchingPennies iStar j * yBar j) ≤ ε ∧
    (∑ i, xBar i * matchingPennies i jStar) -
        (∑ i, xBar i * ∑ j, matchingPennies i j * yBar j) ≤ ε :=
  linearWeightedRMPlus_zerosum_approx_nash matchingPennies (a₀ := 0) zero_le_one
    (fun i j ↦ by dsimp [matchingPennies]; split_ifs <;> norm_num)
    x y hx hy hx_alg hy_alg hT iStar jStar

example {T : ℕ} (hT : 0 < T) (a : Fin 2) :
    let w (t : ℕ) : ℝ := (t : ℝ) + 1
    let W := ∑ t ∈ range T, w t
    W⁻¹ * ∑ t ∈ range T,
        w t * ((∑ b, weightedRegretMatchingPlusStrategy w ℓMP t b * ℓMP t b) - ℓMP t a) ≤
      (1 : ℝ) * Real.sqrt (2 * (Fintype.card (Fin 2) : ℝ) * (2 * (T : ℝ) + 1) /
        (3 * (T : ℝ) * ((T : ℝ) + 1))) ∧
    (1 : ℝ) * Real.sqrt (2 * (Fintype.card (Fin 2) : ℝ) * (2 * (T : ℝ) + 1) /
        (3 * (T : ℝ) * ((T : ℝ) + 1))) ≤
      (1 : ℝ) * Real.sqrt (4 * (Fintype.card (Fin 2) : ℝ) / (3 * (T : ℝ))) :=
  linearWeightedRMPlus_avg_regret_le ℓMP zero_le_one ℓMP_diff hT a

example (T : ℕ) (a : Fin 2) :
    let dp (t : ℕ) : ℝ := ((t : ℝ) + 1) ^ ((3 : ℝ) / 2) / (((t : ℝ) + 1) ^ ((3 : ℝ) / 2) + 1)
    let dm (_ : ℕ) : ℝ := 1 / 2
    ∑ t ∈ range T,
        discountProd dp (t + 1) T *
          ((∑ b, dcfrStrategy dp dm ℓMP t b * ℓMP t b) - ℓMP t a) ≤
      (1 : ℝ) * Real.sqrt ((Fintype.card (Fin 2) : ℝ) *
        ∑ t ∈ range T, discountProd dp (t + 1) T ^ 2) := by
  refine dcfr_discounted_regret_le _ _ (fun _ ↦ by norm_num) (fun t ↦ ?_)
    ℓMP zero_le_one ℓMP_diff T a
  have hge1 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by norm_num)
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

example {T : ℕ} (hT : 0 < T) (a : Fin 2) :
    let δ (t : ℕ) : ℝ := (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ 1
    let w (t : ℕ) : ℝ := ((t : ℝ) + 2) ^ 1
    let W := ∑ t ∈ range T, w t
    W⁻¹ * ∑ t ∈ range T,
        w t * ((∑ b, discountedRMPlusStrategy δ ℓMP t b * ℓMP t b) - ℓMP t a) ≤
      (1 : ℝ) * (2 : ℝ) ^ (1 + 1) * Real.sqrt ((Fintype.card (Fin 2) : ℝ) / (T : ℝ)) :=
  drmPlus_polynomial_avg_regret_le 1 ℓMP zero_le_one ℓMP_diff hT a

/-! ### 2. Bandit Regret Matching & Bandit Internal Regret (`11.05`, `11.08`) -/

example (a : Fin 2) :
    let x : Fin 2 → ℝ := posPartSimplexNormalize 0
    let p := exploreMix (1 / 2) x
    (∫ u : ℝ, importanceWeightedLoss p (ℓMP 0) (sampleSimplex p u) a ∂uniformIco = ℓMP 0 a) ∧
    (∫ u : ℝ, (importanceWeightedLoss p (ℓMP 0) (sampleSimplex p u) a - ℓMP 0 a) ^ 2 ∂uniformIco ≤
      (1 : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2)) :=
  banditEstimator_unbiased_and_variance (by norm_num) (by norm_num) zero_le_one
    (posPartSimplexNormalize_mem 0) (ℓMP_mem 0) a

example (T : ℕ) (a : Fin 2) :
    let R := banditState (0 : Fin 2 → ℝ) (banditRMMix (1 / 4)) (banditRMUpdate (1 / 4) ℓMP)
    let x (ω : ℕ → ℝ) (t : ℕ) := posPartSimplexNormalize (R ω t)
    let I := banditAction (0 : Fin 2 → ℝ) (banditRMMix (1 / 4)) (banditRMUpdate (1 / 4) ℓMP)
    (∫ ω, ∑ t ∈ range T, ((∑ b, x ω t b * ℓMP t b) - ℓMP t a) ∂uniformSeqMeasure ≤
      (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * Real.sqrt (2 * (T : ℝ) / (1 / 4))) ∧
    (∫ ω, ∑ t ∈ range T, (ℓMP t (I ω t) - ℓMP t a) ∂uniformSeqMeasure ≤
      (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * Real.sqrt (2 * (T : ℝ) / (1 / 4)) +
        (1 / 4) * 1 * (T : ℝ)) :=
  banditRegretMatching_expected_regret_le (by norm_num) (by norm_num) zero_le_one ℓMP ℓMP_mem T a

example (T : ℕ) :
    let R := banditState (fun _ _ ↦ (0 : ℝ)) (banditHMCMix (1 / 4)) (banditHMCUpdate (1 / 4) ℓMP)
    let x (ω : ℕ → ℝ) (t : ℕ) := stationarySimplex (hartMasColellRowKernel (R ω t))
    let I := banditAction (fun _ _ ↦ (0 : ℝ)) (banditHMCMix (1 / 4)) (banditHMCUpdate (1 / 4) ℓMP)
    (∀ i j : Fin 2,
      ∫ ω, ∑ t ∈ range T, x ω t i * (ℓMP t i - ℓMP t j) ∂uniformSeqMeasure ≤
        (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * Real.sqrt (2 * (T : ℝ) / (1 / 4))) ∧
    (∀ φ : Fin 2 → Fin 2,
      ∫ ω, ∑ t ∈ range T, ∑ i : Fin 2, x ω t i * (ℓMP t i - ℓMP t (φ i)) ∂uniformSeqMeasure ≤
        (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.sqrt (2 * (Fintype.card (Fin 2) : ℝ) * (T : ℝ) / (1 / 4))) ∧
    (∀ φ : Fin 2 → Fin 2,
      ∫ ω, ∑ t ∈ range T, (ℓMP t (I ω t) - ℓMP t (φ (I ω t))) ∂uniformSeqMeasure ≤
        (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          Real.sqrt (2 * (Fintype.card (Fin 2) : ℝ) * (T : ℝ) / (1 / 4)) +
          2 * (1 / 4) * 1 * (T : ℝ)) :=
  banditHartMasColell_expected_internal_and_swap_regret_le
    (by norm_num) (by norm_num) zero_le_one ℓMP ℓMP_mem T

end

#print axioms OptimizationDynamics.Game.linearWeightedRMPlus_avg_regret_le
#print axioms OptimizationDynamics.Game.linearWeightedRMPlus_zerosum_approx_nash
#print axioms OptimizationDynamics.Game.discountedRMPlus_regret_le
#print axioms OptimizationDynamics.Game.dcfr_discounted_regret_le
#print axioms OptimizationDynamics.Game.banditEstimator_unbiased_and_variance
#print axioms OptimizationDynamics.Game.banditRegretMatching_expected_regret_le
#print axioms OptimizationDynamics.Game.banditHartMasColell_expected_internal_and_swap_regret_le

end OptimizationDynamicsTest.RegretMatchingChecked
