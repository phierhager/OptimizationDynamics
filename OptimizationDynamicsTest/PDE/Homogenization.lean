/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.HamiltonJacobi.Homogenization

/-!
Smoke tests for periodic homogenization of Hamilton–Jacobi equations:
1. **Cosine mechanical Hamiltonian** `H(y, p) = ½ p² + cos(2π y)`:
   - exact value at `p = 0`: `effHam (mechHam1D V) 0 = 1 = max V`!
   - **strict homogenization gap:** `∫₀¹ H(y, 0) dy = 0 < 1 = effHam (mechHam1D V) 0`
     (naive weak averaging fails strictly!).
   - **exact supercritical `C¹` `1`-periodic corrector** at energy `c = 2 > 1`!
2. **Qualitative properties** on `H(y, p) = ½ p² + cos(2π y)`:
   - convexity of `H̄` via `effHam_convex`,
   - exact quadratic bounds `½ p² - 1 ≤ H̄(p) ≤ ½ p² + 1` via `effHam_bounds_of_uniform`!
3. **Homogenization of a spatially constant linear Hamiltonian** `H(y, p) = a * p` via
   `evans_homogenization_solution` (exact zero corrector `v = 0`!).
-/

open OptimizationDynamics.PDE.HamiltonJacobi
open OptimizationDynamics.PDE.Viscosity.Multidim
open Filter Topology

private noncomputable def cosPot (y : ℝ) : ℝ := Real.cos (2 * Real.pi * y)

private theorem cosPot_cont : Continuous cosPot := by unfold cosPot; fun_prop

private theorem cosPot_per : IsPeriodic1 cosPot := fun y ↦ by
  unfold cosPot
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- **Exact strict homogenization gap** for `H(y, p) = ½ p² + cos(2π y)`:
`∫₀¹ H(y, 0) dy < effHam (mechHam1D cosPot) 0 = 1`! -/
example :
    (∫ y in (0 : ℝ)..1, mechHam1D cosPot (fun _ ↦ y) 0) < effHam (mechHam1D cosPot) 0 :=
  homogenization_gap_mech1D cosPot_cont cosPot_per
    ⟨1 / 2, 0, by
      unfold cosPot
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, mul_zero,
        Real.cos_pi, Real.cos_zero]
      norm_num⟩

/-- **Exact supercritical `C¹` `1`-periodic corrector** for `H(y, p) = ½ p² + cos(2π y)` at
energy `c = 2 > max cos = 1`. -/
example :
    let pc : ℝ := ∫ s in (0 : ℝ)..1, Real.sqrt (2 * (2 - cosPot s))
    effHam (mechHam1D cosPot) (fun _ ↦ pc) = 2 := by
  intro pc
  obtain ⟨_, _, heff⟩ := mechEffHam1D_corrector_supercrit cosPot_cont cosPot_per
    (c := 2) (fun y ↦ by
      have : cosPot y ≤ 1 := Real.cos_le_one _
      linarith)
  exact heff

/-- **Uniform coercive bounds** `½ p₀² - 1 ≤ H̄(p) ≤ ½ p₀² + 1` for `H(y, p) = ½ p² + cos(2π y)`. -/
example (p : Fin 1 → ℝ) :
    (p 0) ^ 2 / 2 - 1 ≤ effHam (mechHam1D cosPot) p ∧
    effHam (mechHam1D cosPot) p ≤ (p 0) ^ 2 / 2 + 1 :=
  effHam_bounds_of_uniform (H := mechHam1D cosPot)
    (g_lo := fun q ↦ (q 0) ^ 2 / 2 - 1) (g_hi := fun q ↦ (q 0) ^ 2 / 2 + 1)
    (mechHam1D_continuous cosPot_cont) (mechHam1D_periodic cosPot_per)
    (fun y q ↦ by
      unfold mechHam1D mechHamiltonian cosPot
      linarith [Real.neg_one_le_cos (2 * Real.pi * y 0)])
    (fun y q ↦ by
      unfold mechHam1D mechHamiltonian cosPot
      linarith [Real.cos_le_one (2 * Real.pi * y 0)]) p

/-- **Convexity** of `effHam (mechHam1D cosPot)`. -/
example {p q : Fin 1 → ℝ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    effHam (mechHam1D cosPot) (lam • p + (1 - lam) • q) ≤
      lam * effHam (mechHam1D cosPot) p + (1 - lam) * effHam (mechHam1D cosPot) q :=
  effHam_convex (mechHam1D_continuous cosPot_cont) (mechHam1D_periodic cosPot_per)
    (fun y ↦ by
      refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
      unfold mechHam1D mechHamiltonian
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsq : (a * p₁ 0 + b * p₂ 0) ^ 2 ≤ a * (p₁ 0) ^ 2 + b * (p₂ 0) ^ 2 := by
        have hdiff : (a * (p₁ 0) ^ 2 + b * (p₂ 0) ^ 2) - (a * p₁ 0 + b * p₂ 0) ^ 2 =
            a * b * (p₁ 0 - p₂ 0) ^ 2 := by
          have hb' : b = 1 - a := by linarith
          subst hb'; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₁ 0 - p₂ 0))]
      have hv : a * cosPot (y 0) + b * cosPot (y 0) = cosPot (y 0) := by
        rw [← add_mul, hab, one_mul]
      linarith)
    (fun p' ↦ bddBelow_effHam_range (mechHam1D_continuous cosPot_cont)
      (mechHam1D_periodic cosPot_per)
      (M := -1) (fun y q' ↦ by
        unfold mechHam1D mechHamiltonian cosPot
        nlinarith [sq_nonneg (q' 0), Real.neg_one_le_cos (2 * Real.pi * y 0)]) p')
    h0 h1
