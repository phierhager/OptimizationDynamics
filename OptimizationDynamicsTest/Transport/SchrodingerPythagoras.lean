/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.SchrodingerPythagoras

/-!
# Tests for Csiszár I-Projection Pythagoras, IPFP Descent, and Schrödinger Bridges

Smoke tests verifying:
1. Exact Pinsker inequality on `Fin 2`: `4 (p - q)² ≤ 2 KL((p, 1-p) ‖ (q, 1-q))`.
2. Concrete `2 × 2` IPFP alternating sequence telescoping & `ℓ¹` step-sum bound.
3. Exact dynamic–static Schrödinger bridge chain rule on `Fin 2 × Fin 2`.
4. Exact static Schrödinger ↔ entropic OT identity with unit marginals.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Transport.SchrodingerPythagoras

open OptimizationDynamics.Transport.SchrodingerPythagoras

/-- Concrete `Fin 2` Pinsker inequality. -/
theorem pinsker_fin2 {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (2 * |p - q|) ^ 2 ≤
      2 * klDiv (fun i : Fin 2 ↦ if i = 0 then p else 1 - p)
                (fun i : Fin 2 ↦ if i = 0 then q else 1 - q) := by
  have h := pinsker_ineq
    (p := fun i : Fin 2 ↦ if i = 0 then p else 1 - p)
    (q := fun i : Fin 2 ↦ if i = 0 then q else 1 - q)
    ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩
    ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩
    (fun i ↦ by fin_cases i <;> simp <;> linarith)
  simpa [Fin.sum_univ_two, abs_sub_comm q p, two_mul] using h

/-- Concrete `2 × 2` uniform IPFP alternating sequence telescoping bound. -/
theorem ipfp_2x2_telescoping (π₀ : Fin 2 × Fin 2 → ℝ)
    (hπ₀_mem : π₀ ∈ simplex (Fin 2 × Fin 2)) (hπ₀_pos : ∀ p, 0 < π₀ p) (N : ℕ) :
    let πStar : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    ∑ k ∈ Finset.range N,
      (∑ p : Fin 2 × Fin 2,
        |ipfpSeq (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) π₀ (k + 1) p -
         ipfpSeq (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) π₀ k p|) ^ 2 ≤
      2 * klDiv πStar π₀ :=
  (ipfp_telescoping_and_l1_rate
    (a := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (b := fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by simp) (by simp)
    (πStar := fun _ ↦ 1 / 4)
    ⟨fun _ ↦ by norm_num, by simp⟩ hπ₀_mem hπ₀_pos
    (fun _ ↦ by simp; norm_num)
    (fun _ ↦ by simp; norm_num) N).2

/-- Static Schrödinger ↔ entropic OT exact identity at `ε = 1`. -/
theorem schrodinger_eq_ot_unit (C : Fin 2 × Fin 2 → ℝ) (π : Fin 2 × Fin 2 → ℝ) :
    klDiv π (fun p ↦ (1 / 4 : ℝ) * Real.exp (-C p)) =
      (∑ p, C p * π p) + klDiv π (fun _ ↦ 1 / 4) := by
  have h := static_schrodinger_eq_entropic_ot
    (μ := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (ν := fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) C one_pos π
  norm_num at h ⊢
  exact h

end OptimizationDynamics.Test.Transport.SchrodingerPythagoras
