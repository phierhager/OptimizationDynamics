/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.LowerBound.UnrestrictedFirstOrder
import OptimizationDynamics.LowerBound.UnrestrictedStronglyConvex
import OptimizationDynamics.LowerBound.RandomizedOracle
import OptimizationDynamics.LowerBound.StochasticOracle

/-!
# Oracle Lower Bounds Checked Tests (`9.13`, `9.14`, `9.15`)

Concrete non-vacuous witnesses and `#print axioms` checks for all `@[main_result]` declarations
introduced for Section 9 entries `9.13`, `9.14`, and `9.15`.
-/

open OptimizationDynamics InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section Witnesses

/-- Concrete witness for `unrestricted_smooth_convex_lower_bound` on `ℝ⁴` (`T = 1`, `L = 4`,
`R = 2`) against a constant-query deterministic algorithm. -/
example :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (p : EuclideanSpace ℝ (Fin 4))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 4)),
      ConvexOn ℝ Set.univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      LipschitzWith 4 g ∧
      IsMinOn f Set.univ p ∧
      ‖p‖ = 2 ∧
      (4 : ℝ) * 2 ^ 2 / (8 * ((1 : ℝ) + 1) ^ 2) ≤ f (x ⟨1, by omega⟩) - f p := by
  let alg : DeterministicFirstOrderAlg (EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨fun _ _ _ ↦ 0⟩
  have hdim : 2 * 1 + 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) ∨
      ¬ FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)) := by
    left; simp
  obtain ⟨f, g, p, x, hc, hd, hl, hmin, hpn, _, hlb⟩ :=
    unrestricted_smooth_convex_lower_bound 1 hdim (L := 4) (R := 2) (by norm_num) (by norm_num) alg
  exact ⟨f, g, p, x, hc, hd, hl, hmin, hpn, by simpa using hlb⟩

/-- Concrete witness for `unrestricted_strongly_convex_lower_bound` on `ℝ⁴` (`T = 1`, `μ = 1`,
`L = 9`, `R = 2`, so `q = 1 / 2`). -/
example :
    let q : ℝ := (Real.sqrt ((9 : ℝ) / 1) - 1) / (Real.sqrt ((9 : ℝ) / 1) + 1)
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (p : EuclideanSpace ℝ (Fin 4))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 4)),
      StrongConvexOn Set.univ 1 f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      LipschitzWith 9 g ∧
      IsMinOn f Set.univ p ∧
      ‖p‖ = 2 ∧
      (1 : ℝ) * 2 ^ 2 / 2 * (1 - q ^ 2) * q ^ (2 * 1) ≤ f (x ⟨1, by omega⟩) - f p := by
  intro q
  let alg : DeterministicFirstOrderAlg (EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨fun _ _ _ ↦ 0⟩
  have hdim : 2 * 1 + 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) ∨
      ¬ FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)) := by
    left; simp
  obtain ⟨f, g, p, x, hsc, hd, hl, hmin, hpn, _, hlb⟩ :=
    unrestricted_strongly_convex_lower_bound 1 hdim (L := 9) (μ := 1) (R := 2)
      (by norm_num) (by norm_num) (by norm_num) alg
  exact ⟨f, g, p, x, hsc, hd, hl, hmin, hpn, by simpa [q] using hlb⟩

/-- Concrete witness for `pinsker_tv_le_sqrt_two_kl` on two equal-variance Gaussians. -/
example :
    (tvDist (gaussianReal (0 : ℝ) 1) (gaussianReal (1 : ℝ) 1)).toReal ≤
      Real.sqrt (2 * (klDiv (gaussianReal (0 : ℝ) 1) (gaussianReal (1 : ℝ) 1)).toReal) := by
  have hkl : klDiv (gaussianReal (0 : ℝ) 1) (gaussianReal (1 : ℝ) 1) ≠ ∞ := by
    rw [klDiv_gaussianReal_same_var 0 1 one_ne_zero]
    exact ENNReal.ofReal_ne_top
  exact pinsker_tv_le_sqrt_two_kl _ _ hkl

/-- Concrete witness for `stochastic_convex_lipschitz_lower_bound` against the zero algorithm. -/
example :
    let v : ℝ≥0 := ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
    let q : ∀ k : ℕ, (Fin k → ℝ) → ℝ := fun _ _ ↦ 0
    let hq : ∀ k, Measurable (q k) := fun _ ↦ measurable_const
    ∃ (f g : ℝ → ℝ) (hg : Measurable g) (p : ℝ),
      ConvexOn ℝ (Icc (-1) 1) f ∧
      (∀ x, HasDerivAt f (g x) x) ∧
      (∀ x, |g x| ≤ 1) ∧
      IsMinOn f (Icc (-1) 1) p ∧
      ((1 : ℝ) / 4) * min 1 (1 / (2 * Real.sqrt (1 : ℝ))) ≤
        ∫ _, (f (0 : ℝ) - f p) ∂adaptiveTranscript (gaussGradOracle g hg v) q hq 1 := by
  intro v q hq
  simpa using stochastic_convex_lipschitz_lower_bound (L₀ := 1) (R := 1) (σ := 1) (T := 1)
    one_pos one_pos one_pos le_rfl q hq
    (fun _ ↦ 0) measurable_const (fun _ ↦ ⟨by norm_num, by norm_num⟩)

end Witnesses

#print axioms OptimizationDynamics.unrestricted_smooth_convex_lower_bound
#print axioms OptimizationDynamics.unrestricted_strongly_convex_lower_bound
#print axioms OptimizationDynamics.yao_minimax_principle
#print axioms OptimizationDynamics.randomized_nonconvex_zero_chain_lower_bound
#print axioms OptimizationDynamics.pinsker_tv_le_sqrt_two_kl
#print axioms OptimizationDynamics.le_cam_two_point_lower_bound
#print axioms OptimizationDynamics.klDiv_adaptive_oracle_le
#print axioms OptimizationDynamics.stochastic_convex_lipschitz_lower_bound
#print axioms OptimizationDynamics.stochastic_strongly_convex_lower_bound
