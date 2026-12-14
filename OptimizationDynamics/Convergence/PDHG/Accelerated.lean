/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.PDHGAccelerated
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Prox.SmoothPerturbation
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Accelerated PDHG with one strongly convex block

After division by the primal stepsize, the strong-convexity term in the
one-step estimate is exactly the change caused by the accelerated schedule.
The inverse primal steps grow at least linearly, giving a reciprocal-square
last-primal-iterate distance estimate.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

private theorem acceleratedPrimalStep_inv_le {μ τ₀ : ℝ} (hμ : 0 ≤ μ) (hτ₀ : 0 < τ₀) (n : ℕ) :
    τ₀⁻¹ + (n : ℝ) * (2 * μ / (1 + Real.sqrt (1 + 2 * μ * τ₀))) ≤
      (acceleratedPrimalStep μ τ₀ n)⁻¹ := by
  let τ := acceleratedPrimalStep μ τ₀
  let c := 2 * μ / (1 + Real.sqrt (1 + 2 * μ * τ₀))
  have hs (j : ℕ) : c ≤ (τ (j + 1))⁻¹ - (τ j)⁻¹ := by
    let r := Real.sqrt (1 + 2 * μ * τ j)
    have ht := acceleratedPrimalStep_pos hμ hτ₀ j
    have hR : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr : r ^ 2 = 1 + 2 * μ * τ j := Real.sq_sqrt (by positivity)
    have hRle : r ≤ Real.sqrt (1 + 2 * μ * τ₀) := by
      apply Real.sqrt_le_sqrt
      have hh := acceleratedPrimalStep_le_initial hμ hτ₀ j
      dsimp only [τ] at *
      gcongr
    have heq : (τ (j + 1))⁻¹ - (τ j)⁻¹ = 2 * μ / (1 + r) := by
      change (τ j / r)⁻¹ - (τ j)⁻¹ = _
      rw [inv_div, ← one_div (τ j), ← sub_div,
        div_eq_div_iff ht.ne' (by positivity : 0 < 1 + r).ne']
      nlinarith only [hr]
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  change τ₀⁻¹ + (n : ℝ) * c ≤ (τ n)⁻¹
  induction n with
  | zero => simp [τ, acceleratedPrimalStep]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih, hs n]

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
  {K : X →L[ℝ] Y} {G : X → ℝ} {H : Y → ℝ} {s : Set X} {t : Set Y}
  {u : X} {v : Y} {μ τ σ : ℝ} {JG : X → X} {JH : Y → Y}

private theorem pdhgStepEnergy_strong_primal_le
    (hτ : 0 < τ) (hσ : 0 < σ) (hprod : τ * σ * ‖K‖ ^ 2 ≤ 1)
    (hG : (subdifferentialOn G s).IsStronglyMonotone μ)
    (hJG : (subdifferentialOn G s).IsResolvent τ JG)
    (hJH : (subdifferentialOn H t).IsResolvent σ JH)
    (hu : -(K.adjoint v) ∈ subdifferentialOn G s u)
    (hv : K u ∈ subdifferentialOn H t v) (x : X) (y : Y) (d : X) :
    let p := chambollePockStep K τ σ JG JH (x, y, d)
    pdhgStepEnergy K τ σ u v p + μ * ‖p.1 - u‖ ^ 2 ≤ pdhgStepEnergy K τ σ u v (x, y, d) := by
  let b := JH (y + σ • K (x + d))
  let a := JG (x - τ • K.adjoint b)
  have hg := hG (hJG.yosida_mem hτ.ne' (x - τ • K.adjoint b)) hu
  have hh := isMonotone_subdifferentialOn H t
    (hJH.yosida_mem hσ.ne' (y + σ • K (x + d))) hv
  change μ * ‖a - u‖ ^ 2 ≤
    ⟪τ⁻¹ • (x - τ • K.adjoint b - a) - (-K.adjoint v), a - u⟫_ℝ at hg
  change 0 ≤ ⟪σ⁻¹ • (y + σ • K (x + d) - b) - K u, b - v⟫_ℝ at hh
  rw [show τ⁻¹ • (x - τ • K.adjoint b - a) - (-K.adjoint v) =
    τ⁻¹ • (x - a) - K.adjoint (b - v) by
      rw [show x - τ • K.adjoint b - a = (x - a) - τ • K.adjoint b by abel,
        smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, map_sub]
      abel,
    inner_sub_left, real_inner_smul_left, K.adjoint_inner_left,
    real_inner_comm (K (a - u)) (b - v)] at hg
  rw [show σ⁻¹ • (y + σ • K (x + d) - b) - K u =
    σ⁻¹ • (y - b) + K (x + d - u) by
      rw [show y + σ • K (x + d) - b = (y - b) + σ • K (x + d) by abel,
        smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, map_sub]
      abel,
    inner_add_left, real_inner_smul_left] at hh
  have hc := (le_abs_self ⟪K d, b - y⟫_ℝ).trans
    (abs_inner_apply_le_pdhg_weights hτ hσ hprod d (b - y))
  have hx : ‖x - u‖ ^ 2 = ‖a - x‖ ^ 2 + 2 * ⟪x - a, a - u⟫_ℝ + ‖a - u‖ ^ 2 := by
    rw [show x - u = (x - a) + (a - u) by abel, norm_add_sq_real, norm_sub_rev x a]
  have hy : ‖y - v‖ ^ 2 = ‖b - y‖ ^ 2 + 2 * ⟪y - b, b - v⟫_ℝ + ‖b - v‖ ^ 2 := by
    rw [show y - v = (y - b) + (b - v) by abel, norm_add_sq_real, norm_sub_rev y b]
  change pdhgStepEnergy K τ σ u v (a, b, a - x) + μ * ‖a - u‖ ^ 2 ≤
    pdhgStepEnergy K τ σ u v (x, y, d)
  simp only [pdhgStepEnergy, map_sub, inner_sub_left, inner_sub_right]
  simp only [map_sub, map_add, inner_sub_left, inner_add_left, inner_sub_right] at hh hg
  simp only [inner_sub_left, inner_sub_right] at hx hy hc
  nlinarith only [hg, hh, hc, congrArg (fun z ↦ τ⁻¹ * z / 2) hx, congrArg (fun z ↦ σ⁻¹ * z / 2) hy]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem pdhgStepEnergy_div_rescale {θ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (h : θ⁻¹ ^ 2 = 1 + 2 * μ * τ) (x : X) (y : Y) (d : X) :
    pdhgStepEnergy K (τ * θ) (σ / θ) u v (x, y, θ • d) / (τ * θ) =
      (pdhgStepEnergy K τ σ u v (x, y, d) + μ * ‖x - u‖ ^ 2) / τ := by
  have hp : (τ * θ)⁻¹ / (τ * θ) = (τ⁻¹ + 2 * μ) / τ := by
    calc
      _ = τ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by field_simp
      _ = _ := by rw [h]; field_simp
  have hy : (σ / θ)⁻¹ / (τ * θ) = σ⁻¹ / τ := by field_simp
  have hc : θ / (τ * θ) = τ⁻¹ := by field_simp
  have hd : (τ * θ)⁻¹ * θ ^ 2 / (τ * θ) = τ⁻¹ / τ := by field_simp
  simp only [pdhgStepEnergy, norm_smul, Real.norm_of_nonneg hθ.le, mul_pow, map_smul,
    real_inner_smul_left]
  linear_combination (‖x - u‖ ^ 2 / 2) * hp + (‖y - v‖ ^ 2 / 2) * hy +
    ⟪K d, y - v⟫_ℝ * hc + (‖d‖ ^ 2 / 2) * hd

/-- With one strongly convex primal block, the exact variable-step algorithm
of [chambolle2011] has an inverse-square last-primal-iterate squared-distance
bound. The estimate uses explicit constants and supplied resolvents. -/
@[main_result, cite chambolle2011 "Algorithm 2 and Theorem 2, one uniformly convex block"
  (relation := specializes),
  convergence (problem := convexConcave) (algorithm := chambollePock) (mode := lastIterate)
    (rate := "O(1/n²) squared primal distance with the accelerated steps")]
theorem acceleratedPDHG_primal_rate {τ₀ σ₀ : ℝ}
    (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hprod : τ₀ * σ₀ * ‖K‖ ^ 2 ≤ 1)
    (hG : StrongConvexOn s μ G) {JG : ℕ → X → X} {JH : ℕ → Y → Y}
    (hJG : ∀ n, (subdifferentialOn G s).IsResolvent (acceleratedPrimalStep μ τ₀ n) (JG n))
    (hJH : ∀ n, (subdifferentialOn H t).IsResolvent (τ₀ * σ₀ / acceleratedPrimalStep μ τ₀ n) (JH n))
    (hu : u ∈ s) (hv : v ∈ t) (hs : IsSaddlePointOn s t (primalDualSaddle K G H) u v)
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    let p := acceleratedChambollePock K μ τ₀ σ₀ JG JH x₀ y₀
    ‖(p n).1 - u‖ ^ 2 ≤ (τ₀⁻¹ + (n : ℝ) * (2 * μ / (1 + Real.sqrt (1 + 2 * μ * τ₀))))⁻¹ ^ 2 *
      (‖x₀ - u‖ ^ 2 / τ₀ ^ 2 + ‖y₀ - v‖ ^ 2 / (τ₀ * σ₀)) := by
  let τ := acceleratedPrimalStep μ τ₀
  let σ := fun n ↦ τ₀ * σ₀ / τ n
  let θ := fun n ↦ (Real.sqrt (1 + 2 * μ * τ n))⁻¹
  let p := chambollePockWithSteps K τ σ θ JG JH x₀ y₀
  let E := fun n ↦ pdhgStepEnergy K (τ n) (σ n) u v (p n) / τ n
  have ht (n : ℕ) : 0 < τ n := acceleratedPrimalStep_pos hμ.le hτ₀ n
  have hσ (n : ℕ) : 0 < σ n := div_pos (mul_pos hτ₀ hσ₀) (ht n)
  have hroot (n : ℕ) : 0 < 1 + 2 * μ * τ n :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (ht n).le)
  have hθ (n : ℕ) : 0 < θ n := inv_pos.mpr (Real.sqrt_pos.mpr (hroot n))
  have hτ' (n : ℕ) : τ (n + 1) = τ n * θ n := div_eq_mul_inv _ _
  have hσ' (n : ℕ) : σ (n + 1) = σ n / θ n := by dsimp [σ]; rw [hτ']; ring
  have hprod' (n : ℕ) : τ n * σ n * ‖K‖ ^ 2 ≤ 1 := by
    have h : τ n * σ n = τ₀ * σ₀ := by dsimp [σ]; field_simp [(ht n).ne']
    rwa [h]
  have hh := (isSaddlePointOn_primalDualSaddle_iff K hu hv).mp hs
  have hG' := isStronglyMonotone_subdifferentialOn_of_strongConvexOn hμ.le hG
  have hdec (j : ℕ) : E (j + 1) ≤ E j := by
    let q := chambollePockStep K (τ j) (σ j) (JG j) (JH j) (p j)
    have hθ' : (θ j)⁻¹ ^ 2 = 1 + 2 * μ * τ j := by
      dsimp [θ]
      rw [inv_inv, Real.sq_sqrt (hroot j).le]
    change pdhgStepEnergy K (τ (j + 1)) (σ (j + 1)) u v (q.1, q.2.1, θ j • q.2.2) /
      τ (j + 1) ≤ E j
    rw [hτ', hσ', pdhgStepEnergy_div_rescale (hθ j) (ht j) (hσ j) hθ']
    exact div_le_div_of_nonneg_right
      (pdhgStepEnergy_strong_primal_le (ht j) (hσ j) (hprod' j) hG' (hJG j) (hJH j)
        hh.1 hh.2 (p j).1 (p j).2.1 (p j).2.2) (ht j).le
  have hE := (antitone_nat_of_succ_le hdec) (Nat.zero_le n)
  have hdist := (div_le_div_of_nonneg_right
    (pdhgStepEnergy_primal_le (ht n) (hσ n) (hprod' n) u v (p n)) (ht n).le).trans hE
  have hσz : σ 0 = σ₀ := by dsimp [σ, τ, acceleratedPrimalStep]; field_simp
  let R := ‖x₀ - u‖ ^ 2 / τ₀ ^ 2 + ‖y₀ - v‖ ^ 2 / (τ₀ * σ₀)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hEz : E 0 = R / 2 := by
    dsimp only [E, R]
    rw [hσz]
    simp only [p, τ, chambollePockWithSteps, acceleratedPrimalStep, pdhgStepEnergy,
      map_zero, inner_zero_left, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
    field_simp
  rw [hEz] at hdist
  have hn : ‖(p n).1 - u‖ ^ 2 ≤ (τ n) ^ 2 * R := by
    have heq : (τ n)⁻¹ * ‖(p n).1 - u‖ ^ 2 / 2 / τ n =
        ‖(p n).1 - u‖ ^ 2 / (2 * (τ n) ^ 2) := by field_simp
    rw [heq, div_le_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos (ht n)))] at hdist
    linarith
  let a := τ₀⁻¹ + (n : ℝ) * (2 * μ / (1 + Real.sqrt (1 + 2 * μ * τ₀)))
  have ha : 0 < a := by dsimp [a]; positivity
  have hInv : τ n ≤ a⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ ha (acceleratedPrimalStep_inv_le hμ.le hτ₀ n)
  exact hn.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (ht n).le hInv 2) hR)

@[deprecated (since := "2026-12-13")]
alias acceleratedChambollePock_primal_norm_sub_sq_le :=
  acceleratedPDHG_primal_rate

alias acceleratedChambollePock_primalRate := acceleratedPDHG_primal_rate

@[deprecated (since := "2026-12-13")]
alias acceleratedPDHG_primalRate := OptimizationDynamics.acceleratedPDHG_primal_rate

end OptimizationDynamics
