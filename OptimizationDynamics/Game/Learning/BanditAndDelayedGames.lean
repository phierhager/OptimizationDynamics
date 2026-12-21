/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.Exp3

/-!
# Bandit and Delayed Feedback Learning Definitions (`11.24`–`11.25`)

This module defines the dynamics and structural bounds needed for:
* `11.24` Learning under bandit feedback (`EXP3` with affine loss rescaling, importance-weighted
  estimator variance identity, and multi-player bandit game regret).
* `11.25` Learning with delayed observations on **arbitrary real normed spaces `E`**, convex
  strategy sets `K ⊆ E`, `c`-strongly convex mirror maps `M : MirrorMapOn E K`, and **arbitrary
  time-varying adversarial delay functions `d : ℕ → ℕ`** (`[quanrud2015]`).
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

section Bandit

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Affine loss rescaling from an arbitrary bounded range `[a, a + B]` (`B > 0`) to `[0, 1]`. -/
noncomputable def scaledBanditLoss (a B : ℝ) (ℓ : List I → I → ℝ) (h : List I) (j : I) : ℝ :=
  (ℓ h j - a) / B

omit [Fintype I] [DecidableEq I] in
theorem scaledBanditLoss_mem_unit {a B : ℝ} (hB : 0 < B) {ℓ : List I → I → ℝ}
    (hℓ : ∀ h j, ℓ h j ∈ Set.Icc a (a + B)) (h : List I) (j : I) :
    scaledBanditLoss a B ℓ h j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hℓ h j with ⟨hlo, hhi⟩
  dsimp only [scaledBanditLoss]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) hB.le
  · rw [div_le_one hB]
    linarith

/-- Unscaled EXP3 expected regret from history `h` using an affine-rescaled policy with scale
`B > 0` and offset `a : ℝ` (`11.24`). -/
noncomputable def scaledExp3ExpectedRegretFrom (η a B : ℝ) (ℓ : List I → I → ℝ) (i : I) :
    ℕ → List I → ℝ
  | 0, _ => 0
  | T + 1, h =>
    ∑ j, exp3Policy η (scaledBanditLoss a B ℓ) h j *
      (ℓ h j - ℓ h i + scaledExp3ExpectedRegretFrom η a B ℓ i T (j :: h))

theorem scaledExp3ExpectedRegretFrom_eq (η a B : ℝ) (hB : B ≠ 0) (ℓ : List I → I → ℝ)
    (i : I) (T : ℕ) (h : List I) :
    scaledExp3ExpectedRegretFrom η a B ℓ i T h =
      B * exp3ExpectedRegretFrom η (scaledBanditLoss a B ℓ) i T h := by
  induction T generalizing h with
  | zero => simp [scaledExp3ExpectedRegretFrom, exp3ExpectedRegretFrom]
  | succ T ih =>
    simp only [scaledExp3ExpectedRegretFrom, exp3ExpectedRegretFrom, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [ih (j :: h)]
    have hdiff : scaledBanditLoss a B ℓ h j - scaledBanditLoss a B ℓ h i =
        (ℓ h j - ℓ h i) / B := by
      simp only [scaledBanditLoss]
      ring
    rw [hdiff]
    field_simp [hB]

/-- **Unbiasedness and second-moment identity for importance-weighted bandit estimators
(`11.24`).** For any strictly positive distribution `p ∈ positiveSimplex I` and loss vector
`r : I → ℝ`, the importance-weighted estimator is unbiased for every arm and its expected squared
norm over a draw from `p` equals `∑ j, r j ^ 2` ([auer2002], [bubeck2012]). -/
@[main_result,
  cite bubeck2012 "Section 3.1 (Importance-weighted bandit estimator)"
    (relation := exact)]
theorem importanceWeighted_unbiased_secondMoment {p : I → ℝ} (hp : p ∈ positiveSimplex I)
    (r : I → ℝ) :
    (∀ j, (∑ i, p i * importanceWeightedEstimate p r i j) = r j) ∧
      (∑ j, p j * ∑ i, p i * importanceWeightedEstimate p r i j ^ 2) = ∑ j, r j ^ 2 := by
  constructor
  · intro j
    rw [sum_eq_single j]
    · rw [importanceWeightedEstimate_self, mul_div_cancel₀ _ (hp.1 j).ne']
    · intro i _ hi
      rw [importanceWeightedEstimate_of_ne _ _ hi.symm, mul_zero]
    · simp
  · refine sum_congr rfl fun j _ ↦ ?_
    have hpj : p j ≠ 0 := (hp.1 j).ne'
    have hsec : (∑ i, p i * importanceWeightedEstimate p r i j ^ 2) = r j ^ 2 / p j := by
      rw [sum_eq_single j]
      · rw [importanceWeightedEstimate_self]
        field_simp [hpj]
      · intro i _ hi
        rw [importanceWeightedEstimate_of_ne _ _ hi.symm, zero_pow two_ne_zero, mul_zero]
      · simp
    rw [hsec, mul_div_cancel₀ _ hpj]

end Bandit

section DelayedFTRL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Dual score under arbitrary time-varying feedback delays `d : ℕ → ℕ`: at decision round `t`,
only past gradients `g s` (`s < t`) whose feedback arrived strictly before `t` (`s + d s < t`) are
present in the score (`11.25`, `[quanrud2015]`). -/
def delayedDualScore (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E)
    (d : ℕ → ℕ) (η : ℝ) (t : ℕ) : StrongDual ℝ E :=
  y₀ - ∑ s ∈ (range t).filter (fun s ↦ s + d s < t), η • g s

/-- Delayed linearized FTRL / dual averaging on an arbitrary normed space `E` and convex set
`K ⊆ E` with mirror map `M` and arbitrary delay sequence `d : ℕ → ℕ` (`11.25`). -/
def delayedFTRL (M : MirrorMapOn E K) (y₀ : StrongDual ℝ E)
    (g : ℕ → StrongDual ℝ E) (d : ℕ → ℕ) (η : ℝ) (t : ℕ) : E :=
  M.choice (delayedDualScore y₀ g d η t)

/-- Delayed linearized FTRL with constant integer feedback delay `τ : ℕ` (`11.25`). -/
def constDelayedFTRL (M : MirrorMapOn E K) (y₀ : StrongDual ℝ E)
    (g : ℕ → StrongDual ℝ E) (τ : ℕ) (η : ℝ) (t : ℕ) : E :=
  delayedFTRL M y₀ g (fun _ ↦ τ) η t

theorem delayedFTRL_mem (M : MirrorMapOn E K) (y₀ : StrongDual ℝ E)
    (g : ℕ → StrongDual ℝ E) (d : ℕ → ℕ) (η : ℝ) (t : ℕ) :
    delayedFTRL M y₀ g d η t ∈ K :=
  M.choice_mem _

/-- Exact score discrepancy between delayed FTRL and undelayed FTRL equals the sum of outstanding
in-flight gradients `{s < t | t ≤ s + d s}`. -/
theorem delayedDualScore_sub_dualAveragingScore (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E)
    (d : ℕ → ℕ) (η : ℝ) (t : ℕ) :
    delayedDualScore y₀ g d η t - dualAveragingScore y₀ (fun k ↦ η • g k) t =
      ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), η • g s := by
  have hpart := sum_filter_add_sum_filter_not (range t) (fun s ↦ s + d s < t)
    (fun s ↦ η • g s)
  have hnot : (range t).filter (fun s ↦ ¬ (s + d s < t)) =
      (range t).filter (fun s ↦ t ≤ s + d s) := by
    ext s
    simp
  rw [hnot] at hpart
  simp only [delayedDualScore, dualAveragingScore, ← hpart]
  abel

/-- Drift bound between delayed and undelayed primal iterates in any `c`-strongly convex mirror
geometry (`11.25`). -/
theorem delayedFTRL_norm_drift_le {M : MirrorMapOn E K} {c : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c)
    (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E) (d : ℕ → ℕ)
    {η : ℝ} (hη : 0 < η) (t : ℕ) :
    ‖delayedFTRL M y₀ g d η t - linearizedFTRL M y₀ (fun k ↦ η • g k) t‖ ≤
      (η / (2 * c)) * ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖ := by
  have hq := norm_choice_sub_le_of_isQuadratic hM hc
    (delayedDualScore y₀ g d η t) (dualAveragingScore y₀ (fun k ↦ η • g k) t)
  rw [delayedDualScore_sub_dualAveragingScore] at hq
  have hnorm : ‖∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), η • g s‖ ≤
      η * ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖ := by
    calc ‖∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), η • g s‖
        ≤ ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖η • g s‖ := norm_sum_le _ _
      _ = ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), η * ‖g s‖ := by
          refine sum_congr rfl fun s _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg hη.le]
      _ = η * ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖ := by rw [← mul_sum]
  calc ‖delayedFTRL M y₀ g d η t - linearizedFTRL M y₀ (fun k ↦ η • g k) t‖
      ≤ ‖∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), η • g s‖ / (2 * c) := hq
    _ ≤ (η * ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖) / (2 * c) :=
        div_le_div_of_nonneg_right hnorm (by positivity)
    _ = (η / (2 * c)) * ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖ := by ring

/-- Combinatorial double-sum bound for total outstanding feedback delays over horizon `T`:
`∑_{t < T} |{s < t | t ≤ s + d s}| ≤ ∑_{s < T} d s`. -/
theorem sum_filter_delay_card_le (d : ℕ → ℕ) (T : ℕ) :
    ∑ t ∈ range T, ((range t).filter (fun s ↦ t ≤ s + d s)).card ≤ ∑ s ∈ range T, d s := by
  have hlhs : ∀ t ∈ range T,
      ((range t).filter (fun s ↦ t ≤ s + d s)).card =
        ∑ s ∈ range T, if s < t ∧ t ≤ s + d s then 1 else 0 := fun t ht ↦ by
    have hfilt : (range t).filter (fun s ↦ t ≤ s + d s) =
        (range T).filter (fun s ↦ s < t ∧ t ≤ s + d s) := by
      ext s
      simp only [mem_filter, mem_range]
      exact ⟨fun h ↦ ⟨h.1.trans (mem_range.mp ht), h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩
    rw [hfilt, card_filter]
  rw [sum_congr rfl hlhs, sum_comm]
  refine sum_le_sum fun s _ ↦ ?_
  have hsub : (range T).filter (fun t ↦ s < t ∧ t ≤ s + d s) ⊆ Ioc s (s + d s) := by
    intro t ht
    rw [mem_filter] at ht
    exact mem_Ioc.mpr ht.2
  calc ∑ t ∈ range T, (if s < t ∧ t ≤ s + d s then 1 else 0)
      = ((range T).filter (fun t ↦ s < t ∧ t ≤ s + d s)).card := by rw [card_filter]
    _ ≤ (Ioc s (s + d s)).card := card_le_card hsub
    _ = d s := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]

end DelayedFTRL

end OptimizationDynamics.Game
