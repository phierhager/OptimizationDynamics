/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.HamiltonJacobi.WeakKAMMultidim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tests for `d`-Dimensional Fathi Weak KAM Theory (`𝕋²` Coupled Double Pendulum)

Non-separable `2`-dimensional mechanical Hamiltonian on `𝕋²`:
`L₂(x, v) = ½ hjNormSq v - V₂(x)`, `H₂(x, p) = ½ hjNormSq p + V₂(x)`,
with coupled potential
`V₂(x) = cos(2π x₀) + cos(2π x₁) + ½ cos(2π(x₀ - x₁))`.

We verify:
1. `L₂` satisfies `IsQuadTonelliLag` and `legendreHam L₂ = H₂`.
2. `fathi_weakKAM_multidim` yields a continuous, `ℤ²`-periodic, uniformly Lipschitz backward
   weak KAM solution `u_-` on `𝕋²` satisfying `T_t u_- + c * t = u_-` for all `t ≥ 0`.
3. `weakKAM_isViscSol` proves `u_-` is a viscosity solution of `H₂(x, Du_-) - c = 0` on `𝕋²`.
4. `mane_const_eq_lpvEffHam` proves `c = lpvEffHam H₂ 0`.
5. Exact closed-form evaluation **`c = 5 / 2`** and **`lpvEffHam H₂ 0 = 5 / 2`**.
-/

@[expose] public section

namespace OptimizationDynamicsTest.PDE.WeakKAM

open Set Filter Topology MeasureTheory
open OptimizationDynamics.PDE.HamiltonJacobi
open OptimizationDynamics.PDE.HamiltonJacobi.WeakKAM

/-- Non-separable coupled 2D double-pendulum potential on `𝕋²`. -/
noncomputable def V2 (x : Fin 2 → ℝ) : ℝ :=
  Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1) +
    (1 / 2) * Real.cos (2 * Real.pi * (x 0 - x 1))

/-- Coupled 2D mechanical Tonelli Lagrangian `L₂(x, v) = ½ |v|² - V₂(x)`. -/
noncomputable def L2 (x v : Fin 2 → ℝ) : ℝ := hjNormSq v / 2 - V2 x

/-- Coupled 2D mechanical Hamiltonian `H₂(x, p) = ½ |p|² + V₂(x)`. -/
noncomputable def H2 (x p : Fin 2 → ℝ) : ℝ := hjNormSq p / 2 + V2 x

theorem V2_continuous : Continuous V2 :=
  ((Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0))).add
    (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 1)))).add
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul ((continuous_apply 0).sub (continuous_apply 1)))))

theorem V2_isPeriodicZd : IsPeriodicZd V2 := fun x m ↦ by
  dsimp only [V2, Pi.add_apply]
  have h0 : 2 * Real.pi * (x 0 + (m 0 : ℝ)) = 2 * Real.pi * x 0 + (m 0 : ℤ) * (2 * Real.pi) := by
    ring
  have h1 : 2 * Real.pi * (x 1 + (m 1 : ℝ)) = 2 * Real.pi * x 1 + (m 1 : ℤ) * (2 * Real.pi) := by
    ring
  have h01 : 2 * Real.pi * (x 0 + (m 0 : ℝ) - (x 1 + (m 1 : ℝ))) =
      2 * Real.pi * (x 0 - x 1) + ((m 0 - m 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h0, h1, h01, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]

theorem V2_abs_le (x : Fin 2 → ℝ) : |V2 x| ≤ 5 / 2 := by
  dsimp only [V2]
  have h0 := Real.abs_cos_le_one (2 * Real.pi * x 0)
  have h1 := Real.abs_cos_le_one (2 * Real.pi * x 1)
  have h01 := Real.abs_cos_le_one (2 * Real.pi * (x 0 - x 1))
  have ht1 := abs_add_le (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1))
    ((1 / 2) * Real.cos (2 * Real.pi * (x 0 - x 1)))
  have ht2 := abs_add_le (Real.cos (2 * Real.pi * x 0)) (Real.cos (2 * Real.pi * x 1))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht1
  linarith

theorem V2_lip (x y : Fin 2 → ℝ) : |V2 x - V2 y| ≤ 6 * Real.pi * hjNorm (x - y) := by
  have hcos : ∀ a b : ℝ, |Real.cos a - Real.cos b| ≤ |a - b| := Real.abs_cos_sub_cos_le
  have h0 : |Real.cos (2 * Real.pi * x 0) - Real.cos (2 * Real.pi * y 0)| ≤
      2 * Real.pi * hjNorm (x - y) := by
    refine (hcos _ _).trans ?_
    rw [show 2 * Real.pi * x 0 - 2 * Real.pi * y 0 = 2 * Real.pi * (x 0 - y 0) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left
      ((abs_le_norm_pi (x - y) 0).trans (norm_le_hjNorm _)) (by positivity)
  have h1 : |Real.cos (2 * Real.pi * x 1) - Real.cos (2 * Real.pi * y 1)| ≤
      2 * Real.pi * hjNorm (x - y) := by
    refine (hcos _ _).trans ?_
    rw [show 2 * Real.pi * x 1 - 2 * Real.pi * y 1 = 2 * Real.pi * (x 1 - y 1) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left
      ((abs_le_norm_pi (x - y) 1).trans (norm_le_hjNorm _)) (by positivity)
  have h01 : |(1 / 2) * Real.cos (2 * Real.pi * (x 0 - x 1)) -
        (1 / 2) * Real.cos (2 * Real.pi * (y 0 - y 1))| ≤ 2 * Real.pi * hjNorm (x - y) := by
    rw [show (1 / 2) * Real.cos (2 * Real.pi * (x 0 - x 1)) -
          (1 / 2) * Real.cos (2 * Real.pi * (y 0 - y 1)) =
        (1 / 2) * (Real.cos (2 * Real.pi * (x 0 - x 1)) -
          Real.cos (2 * Real.pi * (y 0 - y 1))) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hc := hcos (2 * Real.pi * (x 0 - x 1)) (2 * Real.pi * (y 0 - y 1))
    rw [show 2 * Real.pi * (x 0 - x 1) - 2 * Real.pi * (y 0 - y 1) =
          2 * Real.pi * ((x 0 - y 0) - (x 1 - y 1)) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hc
    have hsub := (abs_sub (x 0 - y 0) (x 1 - y 1)).trans (add_le_add
      ((abs_le_norm_pi (x - y) 0).trans (norm_le_hjNorm _))
      ((abs_le_norm_pi (x - y) 1).trans (norm_le_hjNorm _)))
    have hm := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * Real.pi)
    linarith
  dsimp only [V2]
  have heq : (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1) +
        1 / 2 * Real.cos (2 * Real.pi * (x 0 - x 1))) -
      (Real.cos (2 * Real.pi * y 0) + Real.cos (2 * Real.pi * y 1) +
        1 / 2 * Real.cos (2 * Real.pi * (y 0 - y 1))) =
      (Real.cos (2 * Real.pi * x 0) - Real.cos (2 * Real.pi * y 0)) +
      (Real.cos (2 * Real.pi * x 1) - Real.cos (2 * Real.pi * y 1)) +
      ((1 / 2) * Real.cos (2 * Real.pi * (x 0 - x 1)) -
        (1 / 2) * Real.cos (2 * Real.pi * (y 0 - y 1))) := by ring
  rw [heq]
  have ht1 := abs_add_le
    ((Real.cos (2 * Real.pi * x 0) - Real.cos (2 * Real.pi * y 0)) +
      (Real.cos (2 * Real.pi * x 1) - Real.cos (2 * Real.pi * y 1)))
    ((1 / 2) * Real.cos (2 * Real.pi * (x 0 - x 1)) -
      (1 / 2) * Real.cos (2 * Real.pi * (y 0 - y 1)))
  have ht2 := abs_add_le
    (Real.cos (2 * Real.pi * x 0) - Real.cos (2 * Real.pi * y 0))
    (Real.cos (2 * Real.pi * x 1) - Real.cos (2 * Real.pi * y 1))
  linarith

theorem L2_isQuadTonelli :
    IsQuadTonelliLag L2 (1 / 2) (1 / 2) (5 / 2) (5 / 2) (6 * Real.pi) 1 :=
  isQuadTonelliLag_mechanical (by norm_num) (by positivity)
    V2_continuous V2_isPeriodicZd V2_abs_le V2_lip

theorem legendreHam_L2 (x p : Fin 2 → ℝ) : legendreHam L2 x p = H2 x p :=
  legendreHam_mechanical V2 x p

/-- **End-to-End 2D Coupled Pendulum Weak KAM Verification on `𝕋²`:**
produces a continuous, `ℤ²`-periodic, uniformly Lipschitz backward weak KAM solution `u_-`
solving `T_t u_- + 5 / 2 * t = u_-` for all `t ≥ 0` and `H₂(x, Du_-) = 5 / 2` in the viscosity
sense, with exact Mañé critical value **`lpvEffHam H₂ 0 = 5 / 2`**. -/
theorem pendulum2D_weakKAM :
    ∃ (K C₀ : ℝ) (u : (Fin 2 → ℝ) → ℝ),
      0 ≤ K ∧ 0 ≤ C₀ ∧ Continuous u ∧ IsPeriodicZd u ∧
      (∀ x, |u x| ≤ C₀) ∧
      (∀ x y, |u x - u y| ≤ K * hjNorm (x - y)) ∧
      (∀ t ≥ (0 : ℝ), ∀ x : Fin 2 → ℝ, laxOleinik L2 t u x + (5 / 2) * t = u x) ∧
      IsViscSol (fun x _ q ↦ H2 x q - 5 / 2) u ∧
      lpvEffHam H2 0 = 5 / 2 := by
  obtain ⟨c, K, C₀, u, hK, hC₀, hu_cont, hu_per, hu_bdd, hu_lip, hfix⟩ :=
    fathi_weakKAM_multidim L2_isQuadTonelli
  -- Exact evaluation `c = 5 / 2`!
  have hc_ge : 5 / 2 ≤ c := by
    have h1 := hfix 1 zero_le_one 0
    have hT_le : laxOleinik L2 1 u 0 ≤ u 0 - 5 / 2 := by
      unfold WeakKAM.laxOleinik; rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
      have hle1 := csInf_le (bddBelow_laxOleinik L2_isQuadTonelli hu_bdd zero_lt_one 0) ⟨0, rfl⟩
      have hline : minAction L2 1 0 0 ≤ -5 / 2 := by
        let const0 : PWC1Curve 1 (0 : Fin 2 → ℝ) 0 := PWC1Curve.line zero_lt_one 0 0
        have hact : curveAction L2 const0 = -5 / 2 := by
          have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, L2 (const0.γ s) (const0.v s) = -5 / 2 := fun s _ ↦ by
            simp [const0, PWC1Curve.line, L2, V2, hjNormSq_zero]; norm_num
          unfold curveAction
          rw [setIntegral_congr_fun measurableSet_Ioc hpt, setIntegral_const, Measure.real,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
        exact (csInf_le (bddBelow_minAction L2_isQuadTonelli zero_le_one 0 0)
          ⟨const0, mem_univ _, rfl⟩).trans_eq hact
      linarith only [hle1, hline]
    linarith only [h1, hT_le]
  have hc_le : c ≤ 5 / 2 := by
    by_contra hgt; push Not at hgt
    let t : ℝ := max 1 ((4 * C₀ + 1) / (c - 5 / 2))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 := hfix t ht_pos.le 0
    have hT_ge : u 0 - 2 * C₀ - (5 / 2) * t ≤ laxOleinik L2 t u 0 := by
      unfold WeakKAM.laxOleinik; rw [ite_eq_right (not_le.mpr ht_pos)]
      refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      have hm := minAction_ge_quad L2_isQuadTonelli ht_pos y 0
      have hnn : 0 ≤ (1 / 2) * hjNormSq (0 - y) / t :=
        div_nonneg (mul_nonneg (by norm_num) (hjNormSq_nonneg _)) ht_pos.le
      linarith [(abs_le.mp (hu_bdd y)).1, (abs_le.mp (hu_bdd 0)).2]
    have hmul : (c - 5 / 2) * t ≥ 4 * C₀ + 1 := by
      have hm := (div_le_iff₀ (sub_pos.mpr hgt)).mp (le_max_right 1 ((4 * C₀ + 1) / (c - 5 / 2)))
      linarith only [hm]
    linarith only [h1, hT_ge, hmul, hC₀]
  have hc_eq : c = 5 / 2 := le_antisymm hc_le hc_ge
  subst hc_eq
  have hsol : IsViscSol (fun x _ q ↦ H2 x q - 5 / 2) u := by
    have h := weakKAM_isViscSol L2_isQuadTonelli hK hu_cont hu_bdd hu_lip hfix
    have hham : (fun x (_ : ℝ) q ↦ legendreHam L2 x q - 5 / 2) = fun x _ q ↦ H2 x q - 5 / 2 := by
      funext x _ q; rw [legendreHam_L2]
    rwa [hham] at h
  have hlpv : lpvEffHam H2 0 = 5 / 2 := by
    have h := mane_const_eq_lpvEffHam L2_isQuadTonelli hK hu_cont hu_per hu_bdd hu_lip hfix
    have hham : legendreHam L2 = H2 := funext fun x ↦ funext fun p ↦ legendreHam_L2 x p
    rwa [hham] at h
  exact ⟨K, C₀, u, hK, hC₀, hu_cont, hu_per, hu_bdd, hu_lip, hfix, hsol, hlpv⟩

/-- **Unconditional 2D Coupled Pendulum Backward Calibrated Orbit:**
exercises `weakKAM_backward_calibrated_orbit` with **zero `hmin_att` hypothesis**. -/
theorem pendulum2D_backward_calibrated_orbit (x₀ : Fin 2 → ℝ) :
    ∃ (u : (Fin 2 → ℝ) → ℝ) (γ : ℕ → Fin 2 → ℝ),
      Continuous u ∧ IsPeriodicZd u ∧ γ 0 = x₀ ∧
      (∀ k : ℕ, u (γ k) = u (γ (k + 1)) + minAction L2 1 (γ (k + 1)) (γ k) + 5 / 2) ∧
      (∀ n : ℕ, u (γ 0) - u (γ n) =
        (∑ k ∈ Finset.range n, minAction L2 1 (γ (k + 1)) (γ k)) + (n : ℝ) * (5 / 2)) := by
  obtain ⟨_, _, u, _, _, hu_cont, hu_per, hu_bdd, _, hfix, _, _⟩ := pendulum2D_weakKAM
  obtain ⟨γ, hγ0, hstep, htel⟩ := weakKAM_backward_calibrated_orbit
    L2_isQuadTonelli hu_cont hu_bdd (fun x ↦ by simpa using hfix 1 zero_le_one x) x₀
  exact ⟨u, γ, hu_cont, hu_per, hγ0, hstep, htel⟩

end OptimizationDynamicsTest.PDE.WeakKAM
