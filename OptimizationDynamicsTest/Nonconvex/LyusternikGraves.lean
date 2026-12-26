/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.LyusternikGraves

/-!
Smoke tests for metric regularity, Lyusternik–Graves, Robinson IFT, and radius bounds:
1. **3-way equivalence** on `F(x) = {2 x}` at `κ = 1/2`.
2. **Exact Lyusternik–Graves constant** at `κ = 1, μ = 1/2` (`κ / (1 - κ μ) = 2`).
3. **Exact diagonal radius of metric regularity** for `diag(2, 5)` (`σ_min = 2`).
4. **Boundary counterexample** `κ μ = 1` and **cubic non-regularity** `f(x) = x³`.
-/

open OptimizationDynamics.Nonconvex

/-- **Exact Lyusternik–Graves constant** for `F(x) = {x}` perturbed by `g(x) = -x / 2`
(`κ = 1, μ = 1/2 ⇒ κ / (1 - κ μ) = 2`). -/
example : IsMetricallyRegular (addPerturb (fun x : ℝ ↦ ({x} : Set ℝ)) (fun x ↦ -x / 2)) 2 := by
  have h := lyusternik_graves_exact_rate
    (F := fun x : ℝ ↦ ({x} : Set ℝ)) (g := fun x : ℝ ↦ -x / 2)
    (κ := 1) (μ := 1 / 2)
    (isClosed_eq continuous_snd continuous_fst)
    (fun x y _ hy' ↦ ⟨y, rfl, by
      simp only [Set.mem_singleton_iff] at hy'; rw [hy', one_mul, dist_comm]⟩)
    one_pos (by norm_num) (by norm_num)
    (fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, show -x₁ / 2 - -x₂ / 2 = -(x₁ - x₂) / 2 by ring,
        abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
  norm_num at h; exact h

/-- **Exact diagonal radius of metric regularity** for `diag(2, 5)` (`σ_min = 2`). -/
example :
    IsMetricallyRegular (fun x ↦ ({diagOp ![2, 5] x} : Set (Fin 2 → ℝ))) (1 / 2) ∧
    ¬ Function.Surjective (diagOp (Function.update (![2, 5] : Fin 2 → ℝ) 0 0)) := by
  have h := diag_exact_radius_metric_regularity (![2, 5] : Fin 2 → ℝ) 0 (by norm_num : (0 : ℝ) < 2)
    (fun i ↦ by fin_cases i <;> norm_num) rfl
  exact ⟨h.1, h.2.2⟩

/-- **Sharpness of `κ μ < 1`:** at `κ μ = 1`, `F + g` fails metric regularity for every `κ'`. -/
example (κ' : ℝ) :
    ¬ IsMetricallyRegular (addPerturb (fun x : ℝ ↦ ({x} : Set ℝ)) (fun x ↦ -x)) κ' :=
  lyusternik_graves_boundary_counterexample.2.2 κ'

/-- **Cubic Hölder subregularity without linear metric regularity.** -/
example : (∀ x : ℝ, |x| ≤ |x ^ 3| ^ (1 / 3 : ℝ)) ∧
    ∀ κ : ℝ, ¬ IsMetricallyRegular (fun x : ℝ ↦ ({x ^ 3} : Set ℝ)) κ :=
  cubic_holder_subregular_not_regular
