/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.DavisDrusvyatskiyStochastic

/-!
# Tests for extended-real weakly convex Moreau envelopes and Davis–Drusvyatskiy complexity

Exercises:
- `IsWeaklyConvexEReal` on the nonconvex function `x ↦ |x| - x² / 2` and composite `f + δ_[0, ∞)`,
- `existsUnique_prox_proper_lsc_weaklyConvex` on arbitrary complete real Hilbert spaces,
- `hasGradientAt_erealMoreauEnv_weaklyConvex`,
  `lipschitz_gradient_erealMoreauEnv_weaklyConvex` (`max λ⁻¹ (ρ / (1 - λρ))`),
  `contDiff_erealMoreauEnv_weaklyConvex`, and `erealProx_near_stationary`,
- `davis_drusvyatskiy_const_step_rate` (`O(T^{-1/4})`),
  `davis_drusvyatskiy_eps_complexity` (`O(ε^{-4})`), and `diminishing_step_sum_bounds`.
-/

open Filter Finset Set Topology
open OptimizationDynamics.Nonconvex

namespace OptimizationDynamicsTest.ERealMoreauAndStochastic

/-- The nonconvex function `x ↦ |x| - x² / 2` on `ℝ` is proper, lower semicontinuous, and
`1`-weakly convex (not convex!). -/
theorem abs_sub_half_sq_weaklyConvex :
    let f : ℝ → EReal := fun x ↦ ((|x| - x ^ 2 / 2 : ℝ) : EReal)
    IsProperEReal f ∧ LowerSemicontinuous f ∧ IsWeaklyConvexEReal 1 f := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ ↦ ((|x| - x ^ 2 / 2 : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (continuous_abs.sub ((continuous_pow 2).div_const 2))
    exact hcont.lowerSemicontinuous
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change ((|p₁.1| - p₁.1 ^ 2 / 2 : ℝ) : EReal) + ((1 / 2 * ‖p₁.1‖ ^ 2 : ℝ) : EReal) ≤
      (p₁.2 : EReal) at hp₁
    change ((|p₂.1| - p₂.1 ^ 2 / 2 : ℝ) : EReal) + ((1 / 2 * ‖p₂.1‖ ^ 2 : ℝ) : EReal) ≤
      (p₂.2 : EReal) at hp₂
    change ((|a • p₁.1 + b • p₂.1| - (a • p₁.1 + b • p₂.1) ^ 2 / 2 : ℝ) : EReal) +
      ((1 / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hp₁ hp₂ ⊢
    have habs : |a * p₁.1 + b * p₂.1| ≤ a * |p₁.1| + b * |p₂.1| := by
      calc |a * p₁.1 + b * p₂.1| ≤ |a * p₁.1| + |b * p₂.1| := abs_add_le _ _
        _ = a * |p₁.1| + b * |p₂.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith

/-- On `ℝ`, the composite function `(|x| - x²/2) + δ_[0, ∞)` is proper, lsc, `1`-weakly convex,
and admits a unique proximal point and `C¹` Moreau envelope for `lam = 1 / 2`
(`lam * ρ = 1 / 2 < 1`). -/
example :
    let f : ℝ → EReal := fun x ↦ ((|x| - x ^ 2 / 2 : ℝ) : EReal)
    let r : ℝ → EReal := erealIndicator (Ici (0 : ℝ))
    let Φ : ℝ → EReal := fun x ↦ f x + r x
    ContDiff ℝ 1 (erealMoreauEnv (1 / 2) Φ) ∧
      ∀ x y : ℝ,
        ‖(1 / 2 : ℝ)⁻¹ • (x - erealProx (1 / 2) Φ x) -
          (1 / 2 : ℝ)⁻¹ • (y - erealProx (1 / 2) Φ y)‖ ≤ 2 * ‖x - y‖ := by
  obtain ⟨hpf, hlscf, hwf⟩ := abs_sub_half_sq_weaklyConvex
  have hpr := isProperEReal_erealIndicator (C := Ici (0 : ℝ)) ⟨0, by simp⟩
  have hrlsc := lowerSemicontinuous_erealIndicator (C := Ici (0 : ℝ)) isClosed_Ici
  have hrconv := isConvexEReal_erealIndicator (C := Ici (0 : ℝ)) (convex_Ici 0)
  have hΦ_prop : IsProperEReal
      (fun x ↦ ((|x| - x ^ 2 / 2 : ℝ) : EReal) + erealIndicator (Ici 0) x) :=
    ⟨fun x ↦ by
      by_cases hx : x ∈ Ici (0 : ℝ)
      · simp only [erealIndicator, hx, ite_true, add_zero]; exact EReal.coe_ne_bot _
      · simp only [erealIndicator, hx, ite_false,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact by simp,
     ⟨0, by simp [erealIndicator]⟩⟩
  have hΦ_lsc : LowerSemicontinuous
      (fun x ↦ ((|x| - x ^ 2 / 2 : ℝ) : EReal) + erealIndicator (Ici 0) x) := by
    intro x a ha
    by_cases hx : x ∈ Ici (0 : ℝ)
    · have hlt : a < ((|x| - x ^ 2 / 2 : ℝ) : EReal) := by
        simpa [erealIndicator, hx] using ha
      filter_upwards [hlscf x a hlt] with z hz
      by_cases hzc : z ∈ Ici (0 : ℝ)
      · simpa [erealIndicator, hzc] using hz
      · simp only [erealIndicator, hzc, ite_false, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          gt_iff_lt]
        exact lt_top_of_lt hlt
    · filter_upwards [isClosed_Ici.isOpen_compl.mem_nhds hx] with z hz
      have hzn : z ∉ Ici (0 : ℝ) := hz
      simp only [erealIndicator, hzn, ite_false, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp only [erealIndicator, hx, ite_false, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at ha
      exact ha
  have hΦ_wc := isWeaklyConvexEReal_composite hwf hrconv hpf.1 hpr.1
  refine ⟨contDiff_erealMoreauEnv_weaklyConvex hΦ_prop hΦ_lsc hΦ_wc (by norm_num) (by norm_num),
    fun x y ↦ ?_⟩
  have h := lipschitz_gradient_erealMoreauEnv_weaklyConvex hΦ_prop hΦ_lsc hΦ_wc
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * 1 < 1) x y
  have hc : max (1 / 2 : ℝ)⁻¹ (1 / (1 - (1 / 2 : ℝ) * 1)) = 2 := by norm_num
  rwa [hc] at h

/-- Exact check of the `max(λ⁻¹, ρ / (1 - λρ))` constant in the high-weak-convexity regime
`1 / 2 < λρ < 1` (here `ρ = 1`, `lam = 3 / 4`, so `λ⁻¹ = 4/3 < 4 = ρ / (1 - λρ)`). -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f)
    (hf : IsWeaklyConvexEReal 1 f) (x y : H) :
    ‖(3 / 4 : ℝ)⁻¹ • (x - erealProx (3 / 4) f x) -
      (3 / 4 : ℝ)⁻¹ • (y - erealProx (3 / 4) f y)‖ ≤ 4 * ‖x - y‖ := by
  have h := lipschitz_gradient_erealMoreauEnv_weaklyConvex hp hlsc hf
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) * 1 < 1) x y
  have hc : max (3 / 4 : ℝ)⁻¹ (1 / (1 - (3 / 4 : ℝ) * 1)) = 4 := by norm_num
  rwa [hc] at h

/-- Exact `O(T^{-1/4})` rate and `O(ε^{-4})` complexity sanity check for
`davis_drusvyatskiy_eps_complexity`. -/
example {Egrad b : ℕ → ℝ} {ε : ℝ} {T : ℕ}
    (hε : 0 < ε) (hT : 0 < T)
    (hT_ge : (((b 0 - 0) / 1 + ((1 / 2 : ℝ)⁻¹ / 2) * 1 ^ 2 * 1) /
      (1 - (1 / 2 : ℝ) * 1)) ^ 2 / ε ^ 4 ≤ (T : ℝ))
    (hstep : ∀ k < T, b (k + 1) ≤ b k - (1 / √(T : ℝ)) * (1 - (1 / 2 : ℝ) * 1) * (Egrad k) ^ 2 +
      ((1 / 2 : ℝ)⁻¹ / 2) * (1 / √(T : ℝ)) ^ 2 * 1 ^ 2)
    (hlb : 0 ≤ b T) :
    (1 / (T : ℝ)) * ∑ k ∈ range T, Egrad k ≤ ε ∧ ∃ k < T, Egrad k ≤ ε :=
  davis_drusvyatskiy_eps_complexity hε hT (by norm_num) (by norm_num) (by norm_num)
    hT_ge hstep hlb (fun _ _ ↦ le_rfl)

/-- Check harmonic and square-root partial sum bounds for `T = 4`. -/
example : (∑ k ∈ range 4, 1 / ((k : ℝ) + 1)) ≤ 1 + Real.log 4 ∧
    (2 : ℝ) ≤ ∑ k ∈ range 4, 1 / √((k : ℝ) + 1) := by
  have h := diminishing_step_sum_bounds (T := 4) (by norm_num)
  have hsq : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [hsq] using h

#print axioms OptimizationDynamics.Nonconvex.exists_affine_minorant_of_proper_lsc_convex
#print axioms OptimizationDynamics.Nonconvex.existsUnique_prox_proper_lsc_convex
#print axioms OptimizationDynamics.Nonconvex.existsUnique_prox_proper_lsc_weaklyConvex
#print axioms OptimizationDynamics.Nonconvex.inner_erealProx_weaklyConvex_ge
#print axioms OptimizationDynamics.Nonconvex.hasGradientAt_erealMoreauEnv_weaklyConvex
#print axioms OptimizationDynamics.Nonconvex.lipschitz_gradient_erealMoreauEnv_weaklyConvex
#print axioms OptimizationDynamics.Nonconvex.erealProx_near_stationary
#print axioms OptimizationDynamics.Nonconvex.proxSubgrad_erealMoreau_one_step
#print axioms OptimizationDynamics.Nonconvex.stochProjSubgrad_erealMoreau_one_step_expected
#print axioms OptimizationDynamics.Nonconvex.davis_drusvyatskiy_const_step_rate
#print axioms OptimizationDynamics.Nonconvex.davis_drusvyatskiy_eps_complexity

end OptimizationDynamicsTest.ERealMoreauAndStochastic
