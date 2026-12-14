/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Probability.OracleNoise
import OptimizationDynamics.Probability.MartingaleDifference
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# A last-iterate mean-square rate for stochastic gradient descent

A strongly coercive mean field and a conditionally centered error give the exact
mean-square distance recursion. With squared oracle directions bounded in
expectation, inverse-linear steps give a reciprocal decay bound. Strongly
convex differentiable objectives supply the coercivity through their
subdifferential graph.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics

/-- Inverse-linear steps for a coercive drift, indexed to keep the multiplicative
coefficient in the squared-distance recursion nonnegative from the first step. -/
noncomputable def robbinsMonroStrongStep (κ : ℝ) (n : ℕ) : ℝ :=
  (κ * ((n : ℝ) + 2))⁻¹

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {F : E → E} {ξ : ℕ → Ω → E}
  {p x₀ : E} {κ B C : ℝ}

/-- The last-iterate squared-distance estimate for inverse-linear Robbins–Monro steps.
This differs from [bottou2018] by using a strongly coercive drift at a fixed point and
bounding squared distance directly under a uniform second moment of the sampled
directions. -/
@[main_result, cite bottou2018 "Section 4, convergence with diminishing step sizes"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "last iterate: expected squared distance ≤ C/(n+1)")]
theorem robbinsMonro_mean_square_rate
    (hκ : 0 < κ) (hF : ∀ v, κ * ‖v - p‖ ^ 2 ≤ ⟪F v, v - p⟫_ℝ)
    (hC : ‖x₀ - p‖ ^ 2 ≤ C) (hB : B ≤ κ ^ 2 * C)
    (hnoise : IsCenteredOracleNoise μ ℱ (robbinsMonro F (robbinsMonroStrongStep κ) ξ (fun _ ↦ x₀))
      (fun n ω ↦ innerSL ℝ (ξ n ω)))
    (hx : ∀ n, MemLp (robbinsMonro F (robbinsMonroStrongStep κ) ξ (fun _ ↦ x₀) n) 2 μ)
    (hpair : ∀ n, Integrable (fun ω ↦
      ⟪ξ n ω, robbinsMonro F (robbinsMonroStrongStep κ) ξ (fun _ ↦ x₀) n ω - p⟫_ℝ) μ)
    (hmom : ∀ n, Integrable (fun ω ↦
      ‖F (robbinsMonro F (robbinsMonroStrongStep κ) ξ (fun _ ↦ x₀) n ω) + ξ n ω‖ ^ 2) μ)
    (hbound : ∀ n, (∫ ω,
      ‖F (robbinsMonro F (robbinsMonroStrongStep κ) ξ (fun _ ↦ x₀) n ω) + ξ n ω‖ ^ 2 ∂μ) ≤ B)
    (n : ℕ) :
    (∫ ω, ‖robbinsMonro F (robbinsMonroStrongStep κ) ξ (fun _ ↦ x₀) n ω - p‖ ^ 2 ∂μ) ≤
      C / ((n : ℝ) + 1) := by
  let η := robbinsMonroStrongStep κ
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let V := fun k ω ↦ ‖x k ω - p‖ ^ 2
  let M := fun k ω ↦ ‖F (x k ω) + ξ k ω‖ ^ 2
  let I := fun k ω ↦ ⟪ξ k ω, x k ω - p⟫_ℝ
  have hV k : Integrable (V k) μ := ((hx k).sub (memLp_const p)).norm.integrable_sq
  have hIint k : Integrable (I k) μ := hpair k
  have hMint k : Integrable (M k) μ := hmom k
  have hI k : (∫ ω, I k ω ∂μ) = 0 :=
    integral_apply_eq_zero (ℱ.le k) ((hnoise.query_adapted k).sub stronglyMeasurable_const)
      (hpair k) (hnoise.integrable k) (hnoise.condExp_eq_zero k)
  have heq k : 2 * κ * η k = 2 / ((k : ℝ) + 2) := by
    dsimp [η, robbinsMonroStrongStep]
    field_simp
  have hη k : 0 ≤ η k := by dsimp [η, robbinsMonroStrongStep]; positivity
  have hrec (k : ℕ) : (∫ ω, V (k + 1) ω ∂μ) ≤
      (1 - 2 * κ * η k) * (∫ ω, V k ω ∂μ) + η k ^ 2 * B := by
    let a := 1 - 2 * κ * η k
    let b := -(2 * η k)
    have hpt (ω : Ω) : V (k + 1) ω ≤ a * V k ω + b * I k ω + η k ^ 2 * M k ω := by
      change ‖x (k + 1) ω - p‖ ^ 2 ≤ _
      rw [show x (k + 1) ω = x k ω - η k • (F (x k ω) + ξ k ω) from
        robbinsMonro_succ F η ξ (fun _ ↦ x₀) k ω,
        show x k ω - η k • (F (x k ω) + ξ k ω) - p =
        (x k ω - p) - η k • (F (x k ω) + ξ k ω) by abel,
        norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        inner_add_right, real_inner_comm (F (x k ω)), real_inner_comm (ξ k ω)]
      dsimp [a, b, I, V, M]
      nlinarith only [mul_le_mul_of_nonneg_left (hF (x k ω)) (hη k)]
    have hi := integral_mono (hV (k + 1))
      ((((hV k).const_mul a).add ((hIint k).const_mul b)).add
        ((hMint k).const_mul (η k ^ 2))) hpt
    change (∫ ω, V (k + 1) ω ∂μ) ≤
      ∫ ω, a * V k ω + b * I k ω + η k ^ 2 * M k ω ∂μ at hi
    have hsum : (∫ ω, a * V k ω + b * I k ω + η k ^ 2 * M k ω ∂μ) =
        ((∫ ω, a * V k ω ∂μ) + (∫ ω, b * I k ω ∂μ)) + (∫ ω, η k ^ 2 * M k ω ∂μ) := by
      calc
        _ = (∫ ω, a * V k ω + b * I k ω ∂μ) + (∫ ω, η k ^ 2 * M k ω ∂μ) :=
          integral_add (((hV k).const_mul a).add ((hIint k).const_mul b))
            ((hMint k).const_mul (η k ^ 2))
        _ = _ := congrArg (· + (∫ ω, η k ^ 2 * M k ω ∂μ))
          (integral_add ((hV k).const_mul a) ((hIint k).const_mul b))
    rw [hsum, integral_const_mul, integral_const_mul, integral_const_mul, hI, mul_zero,
      add_zero] at hi
    exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hbound k) (sq_nonneg _)) _)
  change (∫ ω, V n ω ∂μ) ≤ C / ((n : ℝ) + 1)
  induction n with
  | zero => simpa [V, x] using hC
  | succ k ih =>
    let j : ℝ := k
    have hj : 0 ≤ j := Nat.cast_nonneg _
    have hj₁ : 0 < j + 1 := by positivity
    have hj₂ : 0 < j + 2 := by positivity
    have hstep := hrec k
    rw [heq k] at hstep
    have ha : 0 ≤ 1 - 2 / (j + 2) := by
      rw [sub_nonneg, div_le_one hj₂]
      linarith
    have hb : η k ^ 2 * B ≤ C / (j + 2) ^ 2 := by
      have hh : η k ^ 2 * κ ^ 2 = ((j + 2) ^ 2)⁻¹ := by
        dsimp only [η, robbinsMonroStrongStep, j]
        field_simp
      calc
        η k ^ 2 * B ≤ η k ^ 2 * (κ ^ 2 * C) :=
          mul_le_mul_of_nonneg_left hB (sq_nonneg _)
        _ = C / (j + 2) ^ 2 := by rw [← mul_assoc, hh, div_eq_inv_mul]
    have h₁ := add_le_add (mul_le_mul_of_nonneg_left ih ha) hb
    have h₂ : (1 - 2 / (j + 2)) * (C / (j + 1)) + C / (j + 2) ^ 2 ≤ C / (j + 2) := by
      have hC0 := (sq_nonneg ‖x₀ - p‖).trans hC
      field_simp
      nlinarith only [mul_nonneg hC0 hj, hC0]
    simpa only [Nat.cast_succ, j, add_assoc, one_add_one_eq_two] using hstep.trans (h₁.trans h₂)

@[deprecated (since := "2026-12-13")]
alias robbinsMonro_expected_norm_sub_sq_le := robbinsMonro_mean_square_rate

@[deprecated (since := "2026-12-13")]
alias robbinsMonro_meanSquareRate := OptimizationDynamics.robbinsMonro_mean_square_rate

end OptimizationDynamics
