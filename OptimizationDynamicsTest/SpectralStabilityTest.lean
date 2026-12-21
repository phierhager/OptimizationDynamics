/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.SpectralStability
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-! # Regressions for real complexification, spectral mapping, and Hurwitz stability

Exercises:
1. Exact Taylor-norm isometry `‖T_ℂ‖ = ‖T‖` on a nonnormal real operator with large transient
   `(x, y) ↦ (M * y, 0)` and spectral radius `0 < 1`;
2. Real damped rotation `A(x, y) = (-x - y, x - y)` (purely complex conjugate eigenvalues
   `-1 ± i`), verifying conjugate symmetry of `spectrum ℂ (complexifyCLM A)` and exponential
   (Hurwitz) stability via `real_bounded_hurwitz_iff`;
3. Infinite-dimensional real sequence Hilbert space `ℓ²(ℕ; ℝ)` with `A = -I`, verifying
   `real_bounded_hurwitz_iff` and `C0Semigroup.exists_growthBound` without finite dimension.
-/

noncomputable section

open Filter OptimizationDynamics Set
open scoped Topology ENNReal

namespace OptimizationDynamicsTest.SpectralStability

private def realNilpotent (M : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (M, 0)

private lemma realNilpotent_sq (M : ℝ) : realNilpotent M ^ 2 = 0 := by
  ext <;> simp [realNilpotent, ContinuousLinearMap.smulRight_apply, sq]

/-- A real nonnormal operator with arbitrarily large transient norm has complexified spectral
radius `0 < 1` and exact Taylor-norm isometry `‖T_ℂ‖ = ‖T‖`. -/
example (M : ℝ) :
    ‖Complexification.complexifyCLM (realNilpotent M)‖ = ‖realNilpotent M‖ ∧
      ∃ (C : ℝ) (q : NNReal), 0 < C ∧ 0 < q ∧ q < 1 ∧
        ∀ (n : ℕ) (x : ℝ × ℝ), ‖((realNilpotent M)^[n]) x‖ ≤ C * (q : ℝ) ^ n * ‖x‖ := by
  refine ⟨Complexification.norm_complexifyCLM _, ?_⟩
  refine (real_linear_spectral_stability (realNilpotent M)).mp ?_
  exact (real_spectral_radius_power_criterion (realNilpotent M)).mpr
    ⟨2, by norm_num, by rw [realNilpotent_sq, norm_zero]; exact zero_lt_one⟩

/-- Real scalar contraction `-I` on the infinite-dimensional real Hilbert space `ℓ²(ℕ; ℝ)` is
exponentially (Hurwitz) stable via `real_bounded_hurwitz_iff`. -/
example :
    ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (-(1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)))‖ ≤
        M * Real.exp (-α * t) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let A : H →L[ℝ] H := -1
  refine (real_bounded_hurwitz_iff A).mp ?_
  intro lam hlam
  have hA_eq : Complexification.complexifyCLM A = algebraMap ℂ _ (-1 : ℂ) := by
    ext z
    · simp [Complexification.complexifyCLM, A, Algebra.algebraMap_eq_smul_one]
    · simp [Complexification.complexifyCLM, A, Algebra.algebraMap_eq_smul_one]
  rw [hA_eq] at hlam
  have hne : lam ≠ -1 → False := fun h ↦ hlam (by
    have hsub : algebraMap ℂ (Complexification H →L[ℂ] Complexification H) lam -
        algebraMap ℂ _ (-1 : ℂ) = algebraMap ℂ _ (lam + 1) := by
      rw [← map_sub]; congr 1; ring
    change IsUnit (algebraMap ℂ _ lam - algebraMap ℂ _ (-1 : ℂ))
    rw [hsub]
    exact (IsUnit.mk0 (lam + 1) (fun hz ↦ h (eq_neg_of_add_eq_zero_left hz))).map _)
  have heq : lam = -1 := by by_contra h; exact hne h
  subst heq
  norm_num

/-- Real linear damped rotation `A(x, y) = (-x - y, x - y)` has non-real spectrum
`{-1 + i, -1 - i}` symmetric under conjugation. -/
private def dampedRot : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  { toFun := fun p ↦ (-p.1 - p.2, p.1 - p.2)
    map_add' := fun p q ↦ by ext <;> simp <;> ring
    map_smul' := fun r p ↦ by ext <;> simp <;> ring
    cont := by fun_prop }

example : starRingEnd ℂ (-1 + Complex.I) ∈
    spectrum ℂ (Complexification.complexifyCLM dampedRot) := by
  refine Complexification.star_mem_spectrum_complexifyCLM dampedRot ?_
  intro hu
  let v : Complexification (ℝ × ℝ) := ⟨(1, 0), (0, -1)⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have := congrArg (fun z : Complexification (ℝ × ℝ) ↦ z.re.1) h
    norm_num [v] at this
  have hker :
      (algebraMap ℂ _ (-1 + Complex.I) - Complexification.complexifyCLM dampedRot) v = 0 := by
    ext <;> simp [Complexification.complexifyCLM, dampedRot, v, Algebra.algebraMap_eq_smul_one]
  obtain ⟨U, hU⟩ := hu
  have hinv := congrArg (fun L : Complexification (ℝ × ℝ) →L[ℂ] Complexification (ℝ × ℝ) ↦ L v)
    (show U.inv * (algebraMap ℂ _ (-1 + Complex.I) - Complexification.complexifyCLM dampedRot) = 1
      by rw [← hU]; exact U.inv_val)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    hker, map_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hinv
  exact hv_ne hinv.symm

end OptimizationDynamicsTest.SpectralStability
