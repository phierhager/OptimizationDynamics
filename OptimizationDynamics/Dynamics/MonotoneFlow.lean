/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientFlow
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Prox.SmoothPerturbation

/-!
# Differentiable monotone differential inclusions

A forward classical solution of x' + A(x) ∋ 0 admits a graph selection equal to
the negative velocity. Monotonicity gives uniqueness on forward time, hence the
semigroup identity for any family of global classical solutions. The pointwise
derivative formulation is appropriate for classical solutions and includes the
right derivative at t = 0.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A classical forward solution of a set-valued differential inclusion on the half-line. -/
def IsMonotoneInclusionFlow (A : SetValuedOperator H) (x : ℝ → H) : Prop :=
  ∃ v : ℝ → H, ∀ t, 0 ≤ t → v t ∈ A (x t) ∧ HasDerivWithinAt x (-v t) (Ici 0) t

namespace IsMonotoneInclusionFlow

variable {A : SetValuedOperator H} {x y : ℝ → H} {μ : ℝ}

/-- Restarting a classical trajectory at any nonnegative time gives the same inclusion. -/
theorem timeShift (hx : IsMonotoneInclusionFlow A x) {a : ℝ} (ha : 0 ≤ a) :
    IsMonotoneInclusionFlow A (fun t ↦ x (a + t)) := by
  obtain ⟨v, h⟩ := hx
  refine ⟨fun t ↦ v (a + t), fun t ht ↦ ⟨(h _ (add_nonneg ha ht)).1, ?_⟩⟩
  have hadd := ((hasDerivAt_id' t).const_add a).hasDerivWithinAt (s := Ici 0)
  have hc := (h _ (add_nonneg ha ht)).2.scomp t hadd
    (fun s hs ↦ show 0 ≤ a + s from add_nonneg ha hs)
  have heq : (fun s ↦ x (a + s)) = x ∘ (fun s ↦ a + s) := rfl
  rw [heq]
  simpa only [one_smul] using hc

/-- Two classical inclusion trajectories for an m-strongly monotone graph contract
with exponent m. This is the differentiable specialization of contractivity for
monotone evolutions in [brezis1973]. -/
@[main_result, cite brezis1973 "Evolution equations governed by a maximal monotone operator"
  (relation := specializes)]
theorem exponential_contraction (hx : IsMonotoneInclusionFlow A x)
    (hy : IsMonotoneInclusionFlow A y)
    (hA : A.IsStronglyMonotone μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - y t‖ ^ 2 ≤ Real.exp (-2 * μ * t) * ‖x 0 - y 0‖ ^ 2 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  let V := fun s ↦ Real.exp (2 * μ * s) * ‖x s - y s‖ ^ 2
  let D := fun s ↦ Real.exp (2 * μ * s) *
    (2 * μ * ‖x s - y s‖ ^ 2 - 2 * ⟪u s - v s, x s - y s⟫_ℝ)
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt V (D s) (Ici 0) s := by
    have hexp := ((hasDerivAt_id' s).const_mul (2 * μ)).exp
    have hnorm := ((hu s hs).2.sub (hv s hs).2).norm_sq
    convert hexp.hasDerivWithinAt.mul hnorm using 1
    simp only [Pi.sub_apply]
    rw [show -u s - (-v s) = -(u s - v s) by abel,
      inner_neg_right, real_inner_comm (u s - v s) (x s - y s)]
    dsimp [D]
    ring
  have hD (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : D s ≤ 0 := by
    have hm := hA (hu s hs).1 (hv s hs).1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hdec : AntitoneOn V (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hd s hs).continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hD s (interior_subset hs))
  have h := hdec (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [V, mul_zero, Real.exp_zero, one_mul] at h
  rw [show -2 * μ * t = -(2 * μ * t) by ring, Real.exp_neg, inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

/-- Classical trajectories of a monotone inclusion are nonexpansive in their initial states. -/
theorem norm_sub_le (hx : IsMonotoneInclusionFlow A x) (hy : IsMonotoneInclusionFlow A y)
    (hA : A.IsMonotone) {t : ℝ} (ht : 0 ≤ t) : ‖x t - y t‖ ≤ ‖x 0 - y 0‖ := by
  have hs : A.IsStronglyMonotone 0 := by
    intro x y u v hu hv
    simpa only [zero_mul] using hA hu hv
  have h := hx.exponential_contraction hy hs ht
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- A zero of the graph is a stationary classical trajectory. -/
theorem const {p : H} (hp : 0 ∈ A p) : IsMonotoneInclusionFlow A (fun _ ↦ p) :=
  ⟨fun _ ↦ 0, fun t _ ↦ ⟨hp, by simpa only [neg_zero] using hasDerivWithinAt_const t (Ici 0) p⟩⟩

/-- Two classical trajectories starting at the same point agree at every forward time. -/
theorem eq_of_initial_eq (hx : IsMonotoneInclusionFlow A x) (hy : IsMonotoneInclusionFlow A y)
    (hA : A.IsMonotone) (h₀ : x 0 = y 0) {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  have h := hx.norm_sub_le hy hA ht
  rw [h₀, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end IsMonotoneInclusionFlow

/-- Any family of global classical trajectories of a monotone inclusion satisfies the
semigroup law by uniqueness of the shifted trajectory. -/
theorem monotoneInclusionFlow_semigroup
    {A : SetValuedOperator H} (hA : A.IsMonotone) {S : H → ℝ → H}
    (hS : ∀ p, IsMonotoneInclusionFlow A (S p)) (h₀ : ∀ p, S p 0 = p)
    (p : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S p (a + b) = S (S p a) b :=
  ((hS p).timeShift ha).eq_of_initial_eq (hS _) hA (by simp only [add_zero, h₀]) hb

/-- For differentiable convex objectives the classical subgradient inclusion is their
gradient flow, using the singleton convex subdifferential. -/
theorem isMonotoneInclusionFlow_subdifferentialOn_univ_iff
    {f : H → ℝ} {F : H → H} {x : ℝ → H} (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) :
    IsMonotoneInclusionFlow (subdifferentialOn f univ) x ↔ IsGradientFlow F x := by
  have hs (z : H) : subdifferentialOn f univ z = {F z} :=
    subdifferentialOn_univ_eq_singleton_of_hasFDerivAt hf (hF z)
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h
    intro t ht
    obtain ⟨hmem, hder⟩ := hv t ht
    rw [hs, mem_singleton_iff] at hmem
    rwa [hmem] at hder
  · intro h
    refine ⟨fun t ↦ F (x t), fun t ht ↦ ⟨?_, h t ht⟩⟩
    rw [hs, mem_singleton_iff]

@[deprecated (since := "2026-12-13")]
alias IsMonotoneInclusionFlow.norm_sub_sq_le_exp :=
  IsMonotoneInclusionFlow.exponential_contraction

@[deprecated (since := "2026-12-13")]
alias IsMonotoneInclusionFlow.exponentialContraction :=
  OptimizationDynamics.IsMonotoneInclusionFlow.exponential_contraction

end OptimizationDynamics
