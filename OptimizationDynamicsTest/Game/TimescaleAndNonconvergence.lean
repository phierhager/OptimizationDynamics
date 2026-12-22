/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.TimescaleAndNonconvergence

/-!
# Regression tests for heterogeneous timescales, nonconvergence, and chaos (`11.26`–`11.27`)
-/

open Finset Set Filter Topology OptimizationDynamics OptimizationDynamics.Game
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.TimescaleAndNonconvergence

example {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, Set (E i)} (M : ∀ i, MirrorMapOn (E i) (K i))
    (hM : ∀ i, (M i).HasConjugateGradient) {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (q : ∀ i, E i) (y : (i : ι) → ℝ → StrongDual ℝ (E i))
    (g : (i : ι) → ℝ → StrongDual ℝ (E i))
    (hy : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i) (-(η i • g i t)) (Ici 0) t)
    (hbal : ∀ t, 0 ≤ t → (∑ i, (g i t) ((M i).choice (y i t) - q i)) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    weightedFenchelEnergy M η q y t = weightedFenchelEnergy M η q y 0 :=
  heterogeneousFTRL_weighted_energy_conserved M hM hη q y g hy hbal ht

example {B : (Bool → ℝ) →L[ℝ] (Bool → ℝ) →L[ℝ] ℝ} {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hstep : 2 * η₁ * η₂ * ‖B‖ ^ 2 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ))
    {T : ℕ} (hT : 0 < T) :
    let M := entropyMirrorMap Bool
    let D := Real.log (Fintype.card Bool)
    let x := asymOptimisticBilinearX M M B 0 0 η₁ η₂
    let y := asymOptimisticBilinearY M M B 0 0 η₁ η₂
    dualityGap (simplex Bool) (simplex Bool) (fun a b ↦ B a b)
        ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤
      (D / η₁ + D / η₂ +
        (η₁ * ‖B.flip (y 0)‖ ^ 2 / (2 * (1 / 4)) + η₂ * ‖B (x 0)‖ ^ 2 / (2 * (1 / 4)))) / T :=
  asymOptimisticFTRL_bilinear_ergodic_rate
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (by norm_num) (by norm_num) hη₁ hη₂ B hstep 0 0
    ⟨simplexBarycenter Bool, simplexBarycenter_mem_simplex⟩
    ⟨simplexBarycenter Bool, simplexBarycenter_mem_simplex⟩
    (fun _ hu ↦ entropyMirrorMap_fenchelCoupling_zero_le Bool hu)
    (fun _ hv ↦ entropyMirrorMap_fenchelCoupling_zero_le Bool hv) hT

example {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (F₁ : H₁ → H₁) (F₂ : H₂ → H₂) (M : H₁ →L[ℝ] H₂)
    {xStar : H₁} {yStar : H₂}
    (heq₁ : F₁ xStar + M.adjoint yStar = 0) (heq₂ : F₂ yStar - M xStar = 0)
    {μ₁ μ₂ L₁ L₂ η₁ η₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmono₁ : ∀ x, μ₁ * ‖x - xStar‖ ^ 2 ≤ ⟪F₁ x - F₁ xStar, x - xStar⟫_ℝ)
    (hmono₂ : ∀ y, μ₂ * ‖y - yStar‖ ^ 2 ≤ ⟪F₂ y - F₂ yStar, y - yStar⟫_ℝ)
    (hlip₁ : ∀ x, ‖F₁ x - F₁ xStar‖ ≤ L₁ * ‖x - xStar‖)
    (hlip₂ : ∀ y, ‖F₂ y - F₂ yStar‖ ≤ L₂ * ‖y - yStar‖)
    (hstep₁ : 2 * η₁ * L₁ ^ 2 + 2 * η₂ * ‖M‖ ^ 2 ≤ μ₁)
    (hstep₂ : 2 * η₂ * L₂ ^ 2 + 2 * η₁ * ‖M‖ ^ 2 ≤ μ₂)
    (hq₁ : η₁ * μ₁ ≤ 1) (z₀ : H₁ × H₂) :
    let z := fun n ↦ (twoTimescaleGDAStep F₁ F₂ M η₁ η₂)^[n] z₀
    let q := max (1 - η₁ * μ₁) (1 - η₂ * μ₂)
    q < 1 ∧ 0 ≤ q ∧
      (∀ n : ℕ, (1 / η₁) * ‖(z n).1 - xStar‖ ^ 2 + (1 / η₂) * ‖(z n).2 - yStar‖ ^ 2 ≤
        q ^ n * ((1 / η₁) * ‖z₀.1 - xStar‖ ^ 2 + (1 / η₂) * ‖z₀.2 - yStar‖ ^ 2)) ∧
      Tendsto (fun n ↦ (z n).1) atTop (𝓝 xStar) ∧
      Tendsto (fun n ↦ (z n).2) atTop (𝓝 yStar) :=
  twoTimescaleGDA_strongly_monotone_convergence F₁ F₂ M heq₁ heq₂ hμ₁ hμ₂ hη₁ hη₂
    hmono₁ hmono₂ hlip₁ hlip₂ hstep₁ hstep₂ hq₁ z₀

example (g : (Bool → ℝ) → StrongDual ℝ (Bool → ℝ)) {η : ℝ} (hη : 0 ≤ η)
    {u : Bool → ℝ} (hminty : ∀ z ∈ simplex Bool, (g z) (z - u) ≤ 0)
    {y : ℕ → StrongDual ℝ (Bool → ℝ)}
    (hstep : ∀ t, y (t + 1) = y t - η • g ((entropyMirrorMap Bool).choice (y t))) :
    let x := fun t ↦ (entropyMirrorMap Bool).choice (y t)
    (∀ t : ℕ, (entropyMirrorMap Bool).fenchelCoupling u (y t) +
        (1 / 4 : ℝ) * ‖x (t + 1) - x t‖ ^ 2 ≤
      (entropyMirrorMap Bool).fenchelCoupling u (y (t + 1))) ∧
    (Monotone (fun t ↦ (entropyMirrorMap Bool).fenchelCoupling u (y t))) :=
  ⟨(simultaneousFTRL_zerosum_fenchel_divergence (entropyMirrorMap Bool)
      (isQuadraticFenchelCoupling_entropyMirrorMap Bool) g hη hminty hstep).1,
    (simultaneousFTRL_zerosum_fenchel_divergence (entropyMirrorMap Bool)
      (isQuadraticFenchelCoupling_entropyMirrorMap Bool) g hη hminty hstep).2.1
      (by norm_num)⟩

example {y : (i : Fin 2) → ℝ → StrongDual ℝ (Fin 3 → ℝ)}
    (hy : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i)
      (-simplexPairing (lossVector rpsLoss i (entropicProfile y t))) (Ici 0) t)
    (hinit : entropicProfile y 0 ≠ fun _ _ ↦ (1 / 3 : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 ≤ t → ε ≤ dist (entropicProfile y t) (fun _ _ ↦ (1 / 3 : ℝ)) :=
  rpsContinuousFTRL_nonconvergence hy hinit

example :
    ∃ p₀ ∈ Set.Icc (0 : ℝ) 1,
      logisticMap^[3] p₀ = p₀ ∧ p₀ ≠ logisticMap p₀ ∧
        logisticMap p₀ ≠ logisticMap^[2] p₀ ∧ p₀ ≠ logisticMap^[2] p₀ :=
  ⟨Real.sin (Real.pi / 7) ^ 2, logisticMap_period_three_and_sensitive_dependence.1⟩

end OptimizationDynamicsTest.TimescaleAndNonconvergence
