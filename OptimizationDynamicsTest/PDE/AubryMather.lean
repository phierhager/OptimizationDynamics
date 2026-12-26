/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.HamiltonJacobi.AubryMather

/-!
Smoke tests for Weak KAM theory (Mañé potential, Peierls barrier, Aubry set, and static classes):
1. **Cosine mechanical system `V(x) = cos(2π x)` (`c = 1`):**
   - `x* = 0` (`V(0) = 1`) has zero loop action (lies in the projected Aubry set `𝒜`).
   - `x₀ = 1/2` (`V(1/2) = -1 < 1`) has strictly positive uniform lower bound `ε₀ > 0` for
     ALL `C¹` trajectories starting at `1/2` of duration `T ≥ 1` (strictly outside `𝒜`).
2. **Sharp non-uniqueness counterexample (`two_static_class_nonuniqueness`):**
   - Symmetric two-class barrier `b = 3 > 0`: both `0, 1 ∈ 𝒜`, `δ(0, 1) = 6 > 0`, and
     `u₀ = (0, -2)` and `u₁ = (0, 2)` are TWO DISTINCT weak KAM solutions!
3. **Static-class rigidity (`dominated_agree_on_static_class`)** on a trivial single-class
   zero-action semigroup: any two dominated functions agreeing at one point coincide globally.
-/

open OptimizationDynamics.PDE.HamiltonJacobi
open Set

/-- **Cosine mechanical potential `V(x) = cos(2π x)`:** zero action at `x* = 0`, strictly positive
action starting at `x₀ = 1/2` for all `T ≥ 1`. -/
example :
    (∀ T : ℝ, mechLoopAction (fun x ↦ Real.cos (2 * Real.pi * x)) 1
      (fun _ ↦ 0) (fun _ ↦ 0) T = 0) ∧
    ∃ ε₀ > 0, ∀ (T : ℝ) (γ γ' : ℝ → ℝ),
      1 ≤ T → Continuous γ' → (∀ s, HasDerivAt γ (γ' s) s) → γ 0 = 1 / 2 →
      ε₀ ≤ mechLoopAction (fun x ↦ Real.cos (2 * Real.pi * x)) 1 γ γ' T := by
  refine ⟨fun T ↦ mechLoopAction_eq_zero_of_max (by simp [Real.cos_zero]) T, ?_⟩
  exact mechAction_loop_pos_of_lt_max (by fun_prop)
    (fun x ↦ Real.cos_le_one _)
    (by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      norm_num)

/-- **Two distinct static classes produce distinct weak KAM solutions** (`b = 3`). -/
example :
    let S := twoClassSemigroup 3 (by norm_num)
    (0 : Fin 2) ∈ aubrySet S 0 ∧ (1 : Fin 2) ∈ aubrySet S 0 ∧
    aubryDist S 0 0 1 = 6 ∧
    IsWeakKAMSol S 0 (fun i ↦ if i = 0 then (0 : ℝ) else -2) ∧
    IsWeakKAMSol S 0 (fun i ↦ if i = 0 then (0 : ℝ) else 2) := by
  intro S
  obtain ⟨h0, h1, hd, hfam⟩ := two_static_class_nonuniqueness (b := 3) (by norm_num)
  refine ⟨h0, h1, by linarith, ?_, ?_⟩
  · exact hfam (-2) ⟨by norm_num, by norm_num⟩
  · exact hfam 2 ⟨by norm_num, by norm_num⟩
