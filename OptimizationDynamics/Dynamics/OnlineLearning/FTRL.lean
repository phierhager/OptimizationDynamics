/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorDescent.On
public import OptimizationDynamics.Dynamics.MirrorFlow.FenchelCoupling
import OptimizationDynamics.Meta.Provenance

/-!
# Dual averaging, linearized FTRL, and mirror descent

Losses have the minimization sign. The dual score starts at `y₀` and subtracts each
linear loss, with any learning-rate weights absorbed in the loss sequence. Applying
one regularized choice map to the score gives dual averaging and selects an FTRL
minimizer. A gradient represents a score on the feasible affine hull when their
difference annihilates feasible displacements. This is the compatibility used to
identify mirror descent and FTRL, including negative entropy on the simplex.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- The dual-averaging score after the first `n` linear losses. -/
def dualAveragingScore (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E) (n : ℕ) : StrongDual ℝ E :=
  y₀ - ∑ k ∈ range n, g k

@[simp]
theorem dualAveragingScore_zero (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E) :
    dualAveragingScore y₀ g 0 = y₀ := by simp [dualAveragingScore]

theorem dualAveragingScore_succ (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E) (n : ℕ) :
    dualAveragingScore y₀ g (n + 1) = dualAveragingScore y₀ g n - g n := by
  rw [dualAveragingScore, sum_range_succ, sub_add_eq_sub_sub, dualAveragingScore]

/-- Linearized follow-the-regularized-leader, also written as dual averaging. -/
def linearizedFTRL (M : MirrorMapOn E K) (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E)
    (n : ℕ) : E :=
  M.choice (dualAveragingScore y₀ g n)

/-- Optimistic FTRL adds the current predicted loss to the cumulative past losses. -/
def optimisticFTRL (M : MirrorMapOn E K) (y₀ : StrongDual ℝ E)
    (g m : ℕ → StrongDual ℝ E) (n : ℕ) : E :=
  M.choice (dualAveragingScore y₀ g n - m n)

/-- The dual-averaging iterate minimizes the regularizer plus cumulative linear loss minus
    the initial score. This is the constant-regularizer formulation in [xiao2010]. -/
@[main_result, cite xiao2010 "Section 2, regularized dual averaging" (relation := specializes)]
theorem dualAveraging_update_isArgmin (M : MirrorMapOn E K) (y₀ : StrongDual ℝ E)
    (g : ℕ → StrongDual ℝ E) (n : ℕ) :
    IsMinOn (fun u ↦ M.regularizer u + (∑ k ∈ range n, g k u) - y₀ u) K
      (linearizedFTRL M y₀ g n) := by
  intro u hu
  have h := M.le_choice (dualAveragingScore y₀ g n) u hu
  change M.regularizer (linearizedFTRL M y₀ g n) + _ - _ ≤ M.regularizer u + _ - _
  simp only [linearizedFTRL, dualAveragingScore, sub_apply, _root_.sum_apply] at h ⊢
  linarith

section MirrorDescent

variable {P : ProxOracleOn E} (M : MirrorMapOn E P.feasible)

/-- A Bregman step is a regularized choice at the shifted score if the center gradient
    represents the score on feasible displacements. This differs from [mcmahan2011] by using
    the set-relative Bregman oracle and allowing equality only on the feasible affine hull. -/
@[main_result, cite mcmahan2011 "Mirror Descent–FTRL relationship" (relation := adapted)]
theorem prox_eq_choice_sub_of_gradient_pairing
    (hreg : ∀ u ∈ P.feasible, M.regularizer u = P.regularizer.potential u)
    (hstrict : M.IsStrict) {x : E} (hx : x ∈ P.domain) {y : StrongDual ℝ E}
    (hpair : ∀ u ∈ P.feasible, P.regularizer.gradient x (u - x) = y (u - x))
    (d : StrongDual ℝ E) : P.prox x d = M.choice (y - d) := by
  let p := P.prox x d
  let q := M.choice (y - d)
  have hp := P.prox_mem_feasible hx d
  have hq := M.choice_mem (y - d)
  have hmin := P.prox_le hx d hq
  change d p + P.regularizer.divergence p x ≤ d q + P.regularizer.divergence q x at hmin
  simp only [BregmanRegularizerOn.divergence, hpair p hp, hpair q hq, map_sub] at hmin
  have hchoose := M.le_choice (y - d) p hp
  change (y - d) p - M.regularizer p ≤ (y - d) q - M.regularizer q at hchoose
  refine hstrict (y - d) p hp (le_antisymm hchoose ?_)
  change (y - d) q - M.regularizer q ≤ (y - d) p - M.regularizer p
  simp only [sub_apply, hreg p hp, hreg q hq]
  linarith only [hmin]

/-- For linear losses, mirror descent and fixed-regularizer FTRL give the same entire sequence
    whenever the choice lies in the prox domain and its gradient represents the score there.
    This differs from [mcmahan2011] by stating the compatibility pointwise on the feasible
    affine hull. Learning-rate weights are part of the linear losses `g`. -/
@[main_result, cite mcmahan2011 "Mirror Descent–FTRL relationship" (relation := adapted)]
theorem mirrorDescent_eq_ftrl
    (hreg : ∀ u ∈ P.feasible, M.regularizer u = P.regularizer.potential u)
    (hstrict : M.IsStrict) (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E)
    (hdom : ∀ y, M.choice y ∈ P.domain)
    (hpair : ∀ y, ∀ u ∈ P.feasible,
      P.regularizer.gradient (M.choice y) (u - M.choice y) = y (u - M.choice y)) (n : ℕ) :
    mirrorDescentOn P (fun k _ ↦ g k) (fun _ ↦ 1) (M.choice y₀) n =
      linearizedFTRL M y₀ g n := by
  induction n with
  | zero => simp [linearizedFTRL]
  | succ n ih =>
    rw [mirrorDescentOn_succ, ih, one_smul, linearizedFTRL, linearizedFTRL, dualAveragingScore_succ]
    exact prox_eq_choice_sub_of_gradient_pairing M hreg hstrict (hdom _) (hpair _) (g n)

/-- Two-sequence optimistic mirror descent for linear losses. A prediction step is taken from
    the current anchor. The next anchor uses the observed linear loss at the same old anchor. -/
def optimisticMirrorDescentOn (P : ProxOracleOn E) (x₀ : E)
    (g m : ℕ → StrongDual ℝ E) (n : ℕ) : E :=
  P.prox (mirrorDescentOn P (fun k _ ↦ g k) (fun _ ↦ 1) x₀ n) (m n)

/-- Optimistic FTRL and two-sequence optimistic mirror descent agree under the same affine
    score compatibility as ordinary FTRL. This differs from [rakhlin2013] by making the
    sufficient compatibility for their equality explicit. -/
@[main_result, cite rakhlin2013 "Optimistic FTRL and optimistic mirror descent"
  (relation := adapted)]
theorem optimisticMirrorDescent_eq_optimisticFTRL
    (hreg : ∀ u ∈ P.feasible, M.regularizer u = P.regularizer.potential u)
    (hstrict : M.IsStrict) (y₀ : StrongDual ℝ E) (g m : ℕ → StrongDual ℝ E)
    (hdom : ∀ y, M.choice y ∈ P.domain)
    (hpair : ∀ y, ∀ u ∈ P.feasible,
      P.regularizer.gradient (M.choice y) (u - M.choice y) = y (u - M.choice y)) (n : ℕ) :
    optimisticMirrorDescentOn P (M.choice y₀) g m n = optimisticFTRL M y₀ g m n := by
  rw [optimisticMirrorDescentOn, mirrorDescent_eq_ftrl M hreg hstrict y₀ g hdom hpair,
    linearizedFTRL, optimisticFTRL]
  exact prox_eq_choice_sub_of_gradient_pairing M hreg hstrict (hdom _) (hpair _) (m n)

end MirrorDescent

@[deprecated (since := "2026-12-13")]
alias mirrorDescentOn_eq_linearizedFTRL := mirrorDescent_eq_ftrl

@[deprecated (since := "2026-12-13")]
alias linearizedFTRL_isMinOn := dualAveraging_update_isArgmin

@[deprecated (since := "2026-12-13")]
alias optimisticMirrorDescentOn_eq_optimisticFTRL :=
  optimisticMirrorDescent_eq_optimisticFTRL

end OptimizationDynamics
