/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.FreidlinWentzellLDP

/-! # Tests for Schilder's Theorem, Contraction Principle & Freidlin–Wentzell LDP

Instantiates:
1. `cmEnergy_sublevel_isCompact` in dimension `d = 3` on `[0, 1]` (`α = 2`).
2. `fw_gradient_quasipotential` for the 2D quadratic potential `U(x) = ½ ‖x‖²`
   with exact time-reversed ascent path `γ(t) = e^t x₀` attaining `V = ‖x₀‖² (e^{2T} - 1)`.
3. `ou_quasipotential_upper_exact` at `λ = 2, a = 1`.
4. `mills_ratio_lower_bound` at `x = 1`: `½ e^{-1/2} ≤ ∫₁^∞ e^{-t²/2} dt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.FreidlinWentzellLDP
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamicsTest.OptimalControl.FreidlinWentzellLDP

/-- Unconditional Arzelà–Ascoli compactness of the Schilder sublevel set in `ℝ³`. -/
theorem schilder_sublevel_compact_3d :
    IsCompact {φ : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) |
      φ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 ∧ cmEnergy φ ≤ ENNReal.ofReal 2} :=
  cmEnergy_sublevel_isCompact 3 zero_le_one (by norm_num)

/-- Exact Freidlin–Wentzell quasi-potential attainment for `U(x) = ½ ‖x‖²` in ANY dimension `d`
along the time-reversed gradient ascent path `γ(t) = exp(t) • x₀`. -/
theorem quadratic_quasipotential_attainment_nd (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 ≤ T) :
    let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Real.exp t • x₀
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ t + γ t‖ ^ 2) =
      2 * (U (γ T) - U (γ 0)) := by
  intro U γ
  have hcomp : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s ↦ U (γ s)) ⟪γ t, γ t⟫ t := fun t _ ↦ by
    have heq : (fun s ↦ U (γ s)) = fun s ↦ (1 / 2 : ℝ) * (Real.exp (2 * s) * ‖x₀‖ ^ 2) := by
      ext s; dsimp only [U, γ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), mul_pow,
        ← Real.exp_nat_mul]; congr 3
    rw [heq]
    have hd := ((((hasDerivAt_id t).const_mul 2).exp).mul_const (‖x₀‖ ^ 2)).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    dsimp only [γ, id_eq]
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
      mul_pow, ← Real.exp_nat_mul]
    push_cast; ring
  exact (fw_gradient_quasipotential hT hcomp (by dsimp [γ]; fun_prop)
    (by dsimp [γ]; fun_prop)).2 (fun _ _ ↦ rfl)

/-- Exact OU Chernoff tail bound at `λ = 2, a = 1`: matches `-V(0, 1) = -2`. -/
theorem ou_tail_matches_quasipotential {ε : ℝ} (hε : 0 < ε) :
    (gaussianReal 0 ⟨(4 : ℝ)⁻¹, by norm_num⟩).real {z | 1 ≤ ε * z} ≤
      Real.exp (-(2 / ε ^ 2)) := by
  have h := ou_quasipotential_upper_exact (lam := 2) (a := 1) (by norm_num) zero_le_one hε
  dsimp only at h
  have hσ : (⟨(2 * (2 : ℝ))⁻¹, by positivity⟩ : ℝ≥0) = ⟨(4 : ℝ)⁻¹, by norm_num⟩ := by
    apply Subtype.ext; norm_num
  have he : 2 * ((1 / 2 : ℝ) * 2 * (1 : ℝ) ^ 2) = 2 := by norm_num
  rwa [hσ, he] at h

/-- Mills' ratio lower bound at `x = 1`. -/
theorem mills_lower_unit :
    (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t ^ 2 / 2) := by
  have h := mills_ratio_lower_bound (x := 1) zero_lt_one
  convert h using 2 <;> norm_num

end OptimizationDynamicsTest.OptimalControl.FreidlinWentzellLDP
