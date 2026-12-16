/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.Transport.Compact
public import OptimizationDynamics.Game.Transport.Finite
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed gluing of finite couplings

The array `π(a,b) ρ(b,c) / q(b)` glues two nonnegative finite couplings with
common marginal `q`. Zero intermediate masses are handled using the proved
vanishing rows and columns. Its endpoint marginal is a genuine coupling, and
pointwise triangular ground costs give a triangular optimal transport value.
These are finite real arrays; general measure disintegration and the extended
Wasserstein metric are separate developments.
-/

@[expose] public section

noncomputable section

open Finset

namespace OptimizationDynamics.Transport

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  {p : α → ℝ} {q : β → ℝ} {r : γ → ℝ}
  {π : α → β → ℝ} {ρ : β → γ → ℝ}

/-- The actual joint array obtained by gluing over the shared marginal.
Real division by zero is harmless only because coupling rows/columns then vanish. -/
def gluingPlan (q : β → ℝ) (π : α → β → ℝ) (ρ : β → γ → ℝ)
    (a : α) (b : β) (c : γ) : ℝ := π a b * ρ b c / q b

/-- The constructed joint array is nonnegative. -/
theorem gluingPlan_nonneg (hπ : IsCoupling p q π) (hρ : IsCoupling q r ρ)
    (a : α) (b : β) (c : γ) : 0 ≤ gluingPlan q π ρ a b c :=
  div_nonneg (mul_nonneg (hπ.1 a b) (hρ.1 b c)) (hπ.nonneg_right b)

/-- Marginalizing the last coordinate recovers the first coupling, even at zero mass. -/
theorem gluingPlan_sum_right (hπ : IsCoupling p q π) (hρ : IsCoupling q r ρ)
    (a : α) (b : β) : (∑ c, gluingPlan q π ρ a b c) = π a b := by
  by_cases hb : q b = 0
  · simp [gluingPlan, hb, hπ.eq_zero_of_right hb a]
  · simp only [gluingPlan, ← sum_div, ← mul_sum, hρ.2.1]
    exact mul_div_cancel_right₀ _ hb

/-- Marginalizing the first coordinate recovers the second coupling. -/
theorem gluingPlan_sum_left (hπ : IsCoupling p q π) (hρ : IsCoupling q r ρ)
    (b : β) (c : γ) : (∑ a, gluingPlan q π ρ a b c) = ρ b c := by
  by_cases hb : q b = 0
  · simp [gluingPlan, hb, hρ.eq_zero_of_left hb c]
  · simp only [gluingPlan, ← sum_div, ← sum_mul, hπ.2.2]
    exact mul_div_cancel_left₀ _ hb

/-- Two finite couplings with a common marginal have a constructed nonnegative
joint array with both prescribed pair marginals. No positive-support assumption
or pre-existing joint law is needed. -/
@[main_result, folklore]
theorem exists_gluingPlan (hπ : IsCoupling p q π) (hρ : IsCoupling q r ρ) :
    ∃ Γ : α → β → γ → ℝ, (∀ a b c, 0 ≤ Γ a b c) ∧
      (∀ a b, (∑ c, Γ a b c) = π a b) ∧ ∀ b c, (∑ a, Γ a b c) = ρ b c :=
  ⟨gluingPlan q π ρ, gluingPlan_nonneg hπ hρ,
    gluingPlan_sum_right hπ hρ, gluingPlan_sum_left hπ hρ⟩

/-- The endpoint marginal of the constructed joint array. -/
def gluedCoupling (q : β → ℝ) (π : α → β → ℝ) (ρ : β → γ → ℝ)
    (a : α) (c : γ) : ℝ := ∑ b, gluingPlan q π ρ a b c

/-- The endpoint marginal is an actual coupling of the endpoint weights. -/
@[main_result, folklore]
theorem IsCoupling.gluedCoupling (hπ : IsCoupling p q π) (hρ : IsCoupling q r ρ) :
    IsCoupling p r (gluedCoupling q π ρ) := by
  refine ⟨fun a c ↦ sum_nonneg fun b _ ↦ gluingPlan_nonneg hπ hρ a b c,
    fun a ↦ ?_, fun c ↦ ?_⟩
  · change (∑ c, ∑ b, gluingPlan q π ρ a b c) = p a
    rw [sum_comm]
    simp only [gluingPlan_sum_right hπ hρ]
    exact hπ.2.1 a
  · change (∑ a, ∑ b, gluingPlan q π ρ a b c) = r c
    rw [sum_comm]
    simp only [gluingPlan_sum_left hπ hρ]
    exact hρ.2.2 c

/-- Endpoint transport cost is the joint cost marginalized over the intermediate coordinate. -/
theorem transportCost_gluedCoupling (q : β → ℝ) (π : α → β → ℝ) (ρ : β → γ → ℝ)
    (E : α → γ → ℝ) :
    transportCost E (gluedCoupling q π ρ) = ∑ a, ∑ b, ∑ c, gluingPlan q π ρ a b c * E a c := by
  simp only [transportCost, gluedCoupling, sum_mul]
  exact sum_congr rfl fun a _ ↦ sum_comm

/-- Ground-cost triangle inequalities give a cost bound for the actual glued
coupling. Costs may have either sign. -/
@[main_result, folklore]
theorem transportCost_gluedCoupling_le (hπ : IsCoupling p q π) (hρ : IsCoupling q r ρ)
    {C : α → β → ℝ} {D : β → γ → ℝ} {E : α → γ → ℝ}
    (htri : ∀ a b c, E a c ≤ C a b + D b c) :
    transportCost E (gluedCoupling q π ρ) ≤ transportCost C π + transportCost D ρ := by
  have hleft : (∑ a, ∑ b, ∑ c, gluingPlan q π ρ a b c * C a b) = transportCost C π := by
    simp only [← sum_mul, gluingPlan_sum_right hπ hρ, transportCost]
  have hright : (∑ a, ∑ b, ∑ c, gluingPlan q π ρ a b c * D b c) = transportCost D ρ := by
    rw [sum_comm]
    unfold transportCost
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm]
    simp only [← sum_mul, gluingPlan_sum_left hπ hρ]
  rw [transportCost_gluedCoupling]
  calc
    _ ≤ ∑ a, ∑ b, ∑ c, gluingPlan q π ρ a b c * (C a b + D b c) := by
      refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun c _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (htri a b c) (gluingPlan_nonneg hπ hρ a b c)
    _ = transportCost C π + transportCost D ρ := by
      simp only [mul_add, sum_add_distrib]
      rw [hleft, hright]

/-- Finite optimal transport values satisfy a triangle inequality for compatible
ground costs. Both leg problems are genuinely feasible, so no empty-infimum junk
value or assumed optimizer enters the proof. -/
@[main_result, folklore]
theorem optimalTransportCost_triangle (hPQ : ∃ π, IsCoupling p q π)
    (hQR : ∃ ρ, IsCoupling q r ρ) {C : α → β → ℝ} {D : β → γ → ℝ} {E : α → γ → ℝ}
    (htri : ∀ a b c, E a c ≤ C a b + D b c) :
    optimalTransportCost p r E ≤ optimalTransportCost p q C + optimalTransportCost q r D := by
  obtain ⟨π, hπ, hcπ⟩ := exists_optimalCoupling_of_feasible hPQ C
  obtain ⟨ρ, hρ, hcρ⟩ := exists_optimalCoupling_of_feasible hQR D
  calc
    _ ≤ transportCost E (gluedCoupling q π ρ) := optimalTransportCost_le (hπ.gluedCoupling hρ) E
    _ ≤ transportCost C π + transportCost D ρ := transportCost_gluedCoupling_le hπ hρ htri
    _ = _ := by rw [hcπ, hcρ]

end OptimizationDynamics.Transport
