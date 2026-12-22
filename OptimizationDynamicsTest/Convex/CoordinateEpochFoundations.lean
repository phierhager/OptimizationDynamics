/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.BlockSmoothGradient
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Full-gradient constants and independent fresh-epoch regressions -/

noncomputable section

open MeasureTheory ProbabilityTheory Set OptimizationDynamics
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.CoordinateEpochFoundations

private abbrev V := EuclideanSpace ℝ (Fin 2)
private def P (i : Fin 2) : V →L[ℝ] ℝ := EuclideanSpace.proj i
private def Q (p : V) : ℝ := (p 0 + p 1) ^ 2 / 2
private def D (p : V) : V := WithLp.toLp 2 ![p 0 + p 1, p 0 + p 1]

private lemma Q_derivative (p : V) : HasFDerivAt Q (innerSL ℝ (D p)) p := by
  have hp := ((P 0).hasFDerivAt (x := p)).add ((P 1).hasFDerivAt (x := p))
  convert! (hp.pow 2).const_mul (1 / 2 : ℝ) using 1
  · funext v
    simp only [Q, P, EuclideanSpace.proj, Pi.add_apply, PiLp.proj_apply]
    ring
  · ext v
    simp [D, P, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring

private lemma Q_regular (i : Fin 2) (x : V) (h : ℝ) :
    ‖D (x + PiLp.single 2 i h) i - D x i‖ ≤ (1 : ℝ) * ‖h‖ := by
  have heq : D (x + PiLp.single 2 i h) i - D x i = h := by
    fin_cases i <;> simp [D]
  rw [heq, one_mul]

private lemma Q_convex : ConvexOn ℝ univ Q := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change ((a * x 0 + b * y 0) + (a * x 1 + b * y 1)) ^ 2 / 2 ≤
    a * ((x 0 + x 1) ^ 2 / 2) + b * ((y 0 + y 1) ^ 2 / 2)
  have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 0 + x 1) - (y 0 + y 1)))
  obtain rfl := eq_sub_of_add_eq hab
  nlinarith only [hh]

-- Unit coordinate regularity derives full-gradient constant 2. Convexity supplies
-- the missing control of cross-coordinate changes, without assuming that control.
example : LipschitzWith 2 D := by
  have hh := lipschitzWith_gradient_of_convex_block_regular (L := fun _ ↦ 1)
    Q_derivative (by norm_num) Q_regular Q_convex (B := 1) (by norm_num)
      (by intro i; norm_num)
  have hc : (⟨(Fintype.card (Fin 2) : ℝ) * 1, by positivity⟩ : NNReal) = (2 : NNReal) := by
    ext
    norm_num
  rw [hc] at hh
  exact hh

example (x d : V) : Q (x + d) ≤ Q x + ⟪D x, d⟫_ℝ + ‖d‖ ^ 2 := by
  have hh := blockGradient_global_objective_le_of_convex (L := fun _ ↦ 1)
    Q_derivative (by norm_num) Q_regular Q_convex (B := 1) (by intro i; norm_num) x d
  norm_num only [Fintype.card_fin] at hh
  linarith only [hh]

-- Replacing the derived full constant 2 by the largest block constant 1 is false.
example : ¬ LipschitzWith 1 D := by
  intro h
  have hh := h.dist_le_mul (WithLp.toLp 2 ![1, 1]) 0
  simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hh
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  norm_num [D, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hs

private def C (p : V) : ℝ := p 0 * p 1
private def DC (p : V) : V := WithLp.toLp 2 ![p 1, p 0]

private lemma C_derivative (p : V) : HasFDerivAt C (innerSL ℝ (DC p)) p := by
  convert! ((P 0).hasFDerivAt (x := p)).mul ((P 1).hasFDerivAt (x := p)) using 1
  ext v
  simp [P, DC, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

-- Without convexity, zero same-coordinate regularity and an actual derivative
-- cannot imply a zero full-gradient Lipschitz constant: the cross term is invisible.
example : (∀ p, HasFDerivAt C (innerSL ℝ (DC p)) p) ∧
    (∀ (i : Fin 2) (x : V) (h : ℝ),
      ‖DC (x + PiLp.single 2 i h) i - DC x i‖ ≤ (0 : ℝ) * ‖h‖) ∧
    ¬ LipschitzWith 0 DC := by
  refine ⟨C_derivative, ?_, ?_⟩
  · intro i x h
    fin_cases i <;> simp [DC]
  · intro h
    have hh := h.dist_le_mul (WithLp.toLp 2 ![1, 0]) 0
    simp only [dist_eq_norm, NNReal.coe_zero, zero_mul] at hh
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    norm_num [DC, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hs

private def e₂ : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun := fun u ↦ ![u.1, u.2]
  invFun := fun u ↦ (u 0, u 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun u ↦ by ext i; fin_cases i <;> rfl

private lemma fresh_equal_probability (a : Fin 2) :
    (∫ η : ℕ → Fin 2, (if a = η 0 ∧ a = η 1 then (1 : ℝ) else 0)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) = 1 / 4 := by
  let F : (Fin 2 → Fin 2) → ℝ := fun u ↦ if a = u 0 ∧ a = u 1 then 1 else 0
  change (∫ η : ℕ → Fin 2, F (η ∘ Fin.val) ∂_) = _
  rw [integral_infinitePi_finPrefix, ← Equiv.sum_comp e₂]
  fin_cases a <;> norm_num [e₂, F, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.prod_univ_two]

-- Two independent new draws both match the previous draw with probability 1/4.
-- Reusing that preceding draw for both new samples gives the incorrect answer 1.
example :
    (∫ ω : ℕ → Fin 2, (if ω 0 = ω 1 ∧ ω 0 = ω 2 then (1 : ℝ) else 0)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) = 1 / 4 ∧
    (∫ ω : ℕ → Fin 2, (if ω 0 = ω 0 ∧ ω 0 = ω 0 then (1 : ℝ) else 0)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) = 1 := by
  constructor
  · have hh := integral_infinitePi_finPrefix_block_iid (PMF.uniformOfFintype (Fin 2)) 1 2
      (fun (u : Fin 1 → Fin 2) (v : Fin 2 → Fin 2) ↦
        if u 0 = v 0 ∧ u 0 = v 1 then (1 : ℝ) else 0)
    change (∫ ω : ℕ → Fin 2, (if ω 0 = ω 1 ∧ ω 0 = ω 2 then (1 : ℝ) else 0)
        ∂_) = (∫ ω : ℕ → Fin 2, (∫ η : ℕ → Fin 2,
          (if ω 0 = η 0 ∧ ω 0 = η 1 then (1 : ℝ) else 0) ∂_) ∂_) at hh
    rw [hh]
    simp_rw [fresh_equal_probability]
    simp
  · simp

private def nonidentical (n : ℕ) : PMF (Fin 2) := PMF.pure (if n = 0 then 0 else 1)

private def e₁ : Fin 2 ≃ (Fin 1 → Fin 2) where
  toFun := fun i _ ↦ i
  invFun := fun u ↦ u 0
  left_inv := fun _ ↦ rfl
  right_inv := fun u ↦ by ext i; fin_cases i; rfl

-- The fresh epoch starts after the preceding history and uses its own marginals.
-- Using the old draw as the epoch's first sample would make this event impossible.
example :
    (∫ ω : ℕ → Fin 2, (if ω 0 = 0 ∧ ω 1 = 1 ∧ ω 2 = 1 then (1 : ℝ) else 0)
      ∂Measure.infinitePi (fun n ↦ (nonidentical n).toMeasure)) = 1 := by
  let F : (Fin 1 → Fin 2) → (Fin 2 → Fin 2) → ℝ :=
    fun u v ↦ if u 0 = 0 ∧ v 0 = 1 ∧ v 1 = 1 then 1 else 0
  have ht := integral_infinitePi_finPrefix_block nonidentical 1 2 F
  change (∫ ω : ℕ → Fin 2, (if ω 0 = 0 ∧ ω 1 = 1 ∧ ω 2 = 1 then (1 : ℝ) else 0)
      ∂_) = (∫ ω : ℕ → Fin 2,
        (∑ v : Fin 2 → Fin 2, (∏ j : Fin 2, (nonidentical (1 + j.1) (v j)).toReal) •
          F (ω ∘ Fin.val) v) ∂_) at ht
  rw [ht]
  let FPrev : (Fin 1 → Fin 2) → ℝ := fun u ↦ ∑ v : Fin 2 → Fin 2,
    (∏ j : Fin 2, (nonidentical (1 + j.1) (v j)).toReal) • F u v
  change (∫ ω : ℕ → Fin 2, FPrev (ω ∘ Fin.val) ∂_) = _
  rw [integral_infinitePi_finPrefix, ← Equiv.sum_comp e₁]
  dsimp only [FPrev]
  simp_rw [← Equiv.sum_comp e₂]
  norm_num [F, e₁, e₂, nonidentical, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_one]

end OptimizationDynamicsTest.CoordinateEpochFoundations
