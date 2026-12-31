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

/-- Small-noise exponential deviation bound for the 2D Ornstein–Uhlenbeck SDE
`dX_ε = -X_ε dt + ε dW` on actual `wienerPi 2` over `[0, 1]`. -/
theorem fw_2d_ou_deviation_check {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let wOf (ω : Fin 2 → C(NNReal, ℝ)) : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun t ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ε * ω i (Real.toNNReal t.1)),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          continuous_const.mul ((ω i).continuous.comp (continuous_real_toNNReal.comp
            continuous_subtype_val)))⟩
    let hb : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖(-x) - (-y)‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
      rw [one_mul, show (-x) - (-y) = -(x - y) by abel, norm_neg]
    (OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity.wienerPi 2).real
      {ω | ∃ t : Set.Icc (0 : ℝ) 1,
        δ ≤ ‖sdeFlow zero_le_one zero_le_one hb 0 (wOf ω) t -
          sdeFlow zero_le_one zero_le_one hb 0 0 t‖} ≤
      4 * Real.exp (-δ ^ 2 / (4 * Real.exp 2 * ε ^ 2)) := by
  intro wOf hb
  have h := fw_sde_small_noise_deviation_bound (d := 2) (by norm_num) zero_lt_one zero_le_one
    hb 0 hδ hε
  norm_num at h ⊢
  exact h

end OptimizationDynamicsTest.OptimalControl.FreidlinWentzellLDP
