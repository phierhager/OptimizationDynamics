/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.Scaling

/-!
# Actual alternating finite Sinkhorn scalings

Each full step computes original row factors and then original column factors.
The row-normalized and column-normalized plans are the actual intermediate matrices;
their respective prescribed marginals hold at every iteration from positive input.
-/

@[expose] public section

noncomputable section

open Finset Set Filter Topology
open OptimizationDynamics

namespace OptimizationDynamics.Transport.Scaling

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

/-- The actual repeated full Sinkhorn scaling from the original initial column factors. -/
def iterate (K : α → β → ℝ) (p : α → ℝ) (q : β → ℝ)
    (b₀ : β → ℝ) (n : ℕ) : β → ℝ := (step K p q)^[n] b₀

/-- Every actual scaling iterate from strictly positive original input stays positive. -/
theorem iterate_pos (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j)
    {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) (n : ℕ) : ∀ j, 0 < iterate K p q b₀ n j := by
  induction n with
  | zero => exact hb₀
  | succ n ih =>
    rw [iterate, Function.iterate_succ_apply']
    exact step_pos K hK p hp q hq (fun j ↦ (ih j).le)
      (sum_pos (fun j _ ↦ ih j) univ_nonempty)

/-- The actual matrix immediately after original row normalization. -/
def rowPlan (K : α → β → ℝ) (p : α → ℝ) (q : β → ℝ) (b₀ : β → ℝ) (n : ℕ) :
    α → β → ℝ := plan K p (iterate K p q b₀ n)

/-- The actual matrix immediately after the following original column normalization. -/
def columnPlan (K : α → β → ℝ) (p : α → ℝ) (q : β → ℝ) (b₀ : β → ℝ) (n : ℕ) :
    α → β → ℝ := mixedPlan K p (iterate K p q b₀ n) (iterate K p q b₀ (n + 1))

/-- Every actual row normalization has the prescribed original left marginal. -/
theorem rowPlan_rowSum (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j)
    {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) (n : ℕ) (i : α) :
    ∑ j, rowPlan K p q b₀ n i j = p i := by
  have hpos := iterate_pos K hK p hp q hq hb₀ n
  exact plan_row K hK p (fun j ↦ (hpos j).le) (sum_pos (fun j _ ↦ hpos j) univ_nonempty) i

/-- Every actual column normalization has the prescribed original right marginal. -/
theorem columnPlan_columnSum (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j)
    {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) (n : ℕ) (j : β) :
    ∑ i, columnPlan K p q b₀ n i j = q j := by
  have he : iterate K p q b₀ (n + 1) = step K p q (iterate K p q b₀ n) :=
    Function.iterate_succ_apply' _ _ _
  rw [columnPlan, he]
  exact mixedPlan_column K hK p hp q (iterate_pos K hK p hp q hq hb₀ n) j

end OptimizationDynamics.Transport.Scaling
