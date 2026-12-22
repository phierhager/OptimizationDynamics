/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.BanditAndDelayedGames

/-!
# Regression tests for bandit and delayed feedback learning in games (`11.24`–`11.25`)
-/

open Finset OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.BanditAndDelayedGames

example {p : Bool → ℝ} (hp : p ∈ positiveSimplex Bool) (r : Bool → ℝ) :
    (∀ j, (∑ i, p i * importanceWeightedEstimate p r i j) = r j) ∧
      (∑ j, p j * ∑ i, p i * importanceWeightedEstimate p r i j ^ 2) = ∑ j, r j ^ 2 :=
  importanceWeighted_unbiased_secondMoment hp r

example {a B : ℝ} (hB : 0 < B) {ℓ : List Bool → Bool → ℝ}
    (hℓ : ∀ h j, ℓ h j ∈ Set.Icc a (a + B)) {T : ℕ} (hT : 0 < T) (i : Bool) :
    let η := Real.sqrt (2 * Real.log (Fintype.card Bool) / ((T : ℝ) * Fintype.card Bool))
    scaledExp3ExpectedRegretFrom η a B ℓ i T [] ≤
      B * Real.sqrt (2 * (T : ℝ) * Fintype.card Bool * Real.log (Fintype.card Bool)) :=
  exp3_bounded_sqrt_expected_regret_le (by simp) hB hℓ hT i

example {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (ℓ : ι → (∀ j, A j) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (x : ℕ → ∀ i, A i → ℝ) (hx : ∀ t i, x t i ∈ simplex (A i))
    (Kmax : ℕ) (hKmax : 1 ≤ Kmax) (hK : ∀ i, Fintype.card (A i) ≤ Kmax)
    (hreg : ∀ i (T : ℕ) (b : A i),
      ∑ t ∈ range T, (expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b) ≤
        C * Real.sqrt ((Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) * T))
    {T : ℕ} (hT : 0 < T) :
    IsApproxCoarseCorrelatedEquilibrium ℓ
      (C * Real.sqrt ((Kmax : ℝ) * Real.log Kmax / T))
      (averageDistribution (fun t ↦ productDistribution (x t)) T) :=
  multiPlayerBandit_approx_coarse_correlated_equilibrium ℓ hC x hx Kmax hKmax hK hreg hT

example {D G : ℝ} (hD : 0 < D) (hG : 0 < G)
    (f : ℕ → (Bool → ℝ) → ℝ) (g : ℕ → StrongDual ℝ (Bool → ℝ)) (d : ℕ → ℕ)
    {T : ℕ} (hT : 0 < T) {u : Bool → ℝ} (hu : u ∈ simplex Bool)
    (hsub : ∀ t < T, f t (delayedFTRL (entropyMirrorMap Bool) 0 g d
        (Real.sqrt (2 * (1 / 4) * D / (G ^ 2 * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))))) t) -
        f t u ≤
      g t (delayedFTRL (entropyMirrorMap Bool) 0 g d
        (Real.sqrt (2 * (1 / 4) * D / (G ^ 2 * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))))) t - u))
    (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hbound : (entropyMirrorMap Bool).fenchelCoupling u 0 ≤ D) :
    let η := Real.sqrt (2 * (1 / 4) * D / (G ^ 2 * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))))
    ∑ t ∈ range T, (f t (delayedFTRL (entropyMirrorMap Bool) 0 g d η t) - f t u) ≤
      G * Real.sqrt (2 * D * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) / (1 / 4)) :=
  delayedFTRL_adversarial_delay_sqrt_regret_le
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool) (by norm_num) hD hG 0 f g d hT hu
    hsub hg hbound

example {D G : ℝ} (hD : 0 < D) (hG : 0 < G)
    (f : ℕ → (Bool → ℝ) → ℝ) (g : ℕ → StrongDual ℝ (Bool → ℝ)) (τ : ℕ)
    {T : ℕ} (hT : 0 < T) {u : Bool → ℝ} (hu : u ∈ simplex Bool)
    (hsub : ∀ t < T, f t (constDelayedFTRL (entropyMirrorMap Bool) 0 g τ
        (Real.sqrt (2 * (1 / 4) * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))) t) - f t u ≤
      g t (constDelayedFTRL (entropyMirrorMap Bool) 0 g τ
        (Real.sqrt (2 * (1 / 4) * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))) t - u))
    (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hbound : (entropyMirrorMap Bool).fenchelCoupling u 0 ≤ D) :
    let η := Real.sqrt (2 * (1 / 4) * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))
    ∑ t ∈ range T, (f t (constDelayedFTRL (entropyMirrorMap Bool) 0 g τ η t) - f t u) ≤
      G * Real.sqrt (2 * D * ((τ : ℝ) + 1) * T / (1 / 4)) :=
  constDelayedFTRL_sqrt_regret_le
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool) (by norm_num) hD hG 0 f g τ hT hu
    hsub hg hbound

example {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (ℓ : ι → (∀ j, A j) → ℝ)
    {G : ℝ} (hG : 0 < G) (τ : ℕ) {T : ℕ} (hT : 0 < T) (Kmax : ℕ)
    (hK : ∀ i, Fintype.card (A i) ≤ Kmax)
    (hKpos : 0 < Real.log (Kmax : ℝ))
    (g : ∀ i, ℕ → StrongDual ℝ (A i → ℝ)) (x : ℕ → ∀ i, A i → ℝ)
    (hx : ∀ t i, x t i = constDelayedFTRL (entropyMirrorMap (A i)) 0 (g i) τ
      (Real.sqrt (2 * (1 / 4) * Real.log Kmax / (G ^ 2 * (((τ : ℝ) + 1) * T)))) t)
    (hgrad : ∀ t < T, ∀ i (b : A i),
      expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b ≤ g i t (x t i - Pi.single b 1))
    (hg : ∀ i, ∀ t < T, ‖g i t‖ ≤ G) :
    IsApproxCoarseCorrelatedEquilibrium ℓ
      (G * Real.sqrt (2 * Real.log Kmax * ((τ : ℝ) + 1) / ((1 / 4 : ℝ) * T)))
      (averageDistribution (fun t ↦ productDistribution (x t)) T) :=
  delayedFTRL_approx_coarse_correlated_equilibrium ℓ
    (fun i ↦ entropyMirrorMap (A i)) (fun i ↦ isQuadraticFenchelCoupling_entropyMirrorMap (A i))
    (by norm_num) hKpos hG τ hT (fun _ ↦ 0) g x hx hgrad hg fun i b ↦ by
      have hb : (Pi.single b (1 : ℝ)) ∈ simplex (A i) := ⟨fun j ↦ by
        by_cases hjb : j = b <;> simp [hjb], by simp⟩
      have h1 := entropyMirrorMap_fenchelCoupling_zero_le (A i) hb
      have hle : (Fintype.card (A i) : ℝ) ≤ Kmax := by exact_mod_cast hK i
      exact h1.trans (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hle)

end OptimizationDynamicsTest.BanditAndDelayedGames
