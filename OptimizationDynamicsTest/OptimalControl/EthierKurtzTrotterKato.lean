/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzTrotterKato

/-! # Tests for Ethier–Kurtz via Trotter–Kato (No `hyosida`)

Instantiates `discreteResolvent_norm_le`, `discreteResolvent_inv_eq`, and
`discrete_resolvent_strong_conv` on the damped Euler contraction family
`P_h = (1 + a * h)⁻¹ • id` (`a > 0`) on ANY real Banach space `E`, proving exact
resolvent convergence `R_{lam, h_n} → (lam + a)⁻¹ • id` with zero `hyosida` hypothesis.
-/

@[expose] public section

noncomputable section

open Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzTrotterKato

namespace OptimizationDynamicsTest.OptimalControl.EthierKurtzTrotterKato

/-- Exact uniform Hille–Yosida resolvent bound and two-sided inverse on the damped Euler
contraction `P_h = (1 + 2 h)⁻¹ • id` on any real Banach space `E`. -/
theorem damped_euler_resolvent_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    let P : E →L[ℝ] E := (1 + 2 * h)⁻¹ • ContinuousLinearMap.id ℝ E
    ‖discreteResolvent P h lam‖ ≤ lam⁻¹ ∧
    (lam • ContinuousLinearMap.id ℝ E - discreteGen P h) * discreteResolvent P h lam = 1 := by
  intro P
  have hP : ‖P‖ ≤ 1 := by
    dsimp only [P]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
      (inv_le_one_of_one_le₀ (by linarith))
  exact ⟨discreteResolvent_norm_le hP hh hlam, (discreteResolvent_inv_eq hP hh hlam).2.2.1⟩

/-- Strong resolvent convergence `R_{1, 1/(n+1)} y → (1/3) • y` for `P_n = (1 + 2/(n+1))⁻¹ • id`
on any real Banach space `E` via `discrete_resolvent_strong_conv`. -/
theorem damped_euler_strong_resolvent_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (y : E) :
    let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let P : ℕ → E →L[ℝ] E := fun n ↦ (1 + 2 * h n)⁻¹ • ContinuousLinearMap.id ℝ E
    Tendsto (fun n ↦ discreteResolvent (P n) (h n) 1 y) atTop
      (𝓝 ((3 : ℝ)⁻¹ • y)) := by
  intro h P
  have hh : ∀ n, 0 < h n := fun n ↦ by dsimp only [h]; positivity
  have hP : ∀ n, ‖P n‖ ≤ 1 := fun n ↦ by
    dsimp only [P]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := hh n; positivity)]
    exact (mul_le_of_le_one_right (by have := hh n; positivity)
      ContinuousLinearMap.norm_id_le).trans
      (inv_le_one_of_one_le₀ (by linarith [hh n]))
  let Rlim : E →L[ℝ] E := (3 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E
  have hR_bd : ‖Rlim‖ ≤ (1 : ℝ)⁻¹ := by
    dsimp only [Rlim]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), inv_one]
    exact (mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le).trans
      (by norm_num)
  have hgen : ∀ u : E, Tendsto (fun n ↦ discreteGen (P n) (h n) u) atTop (𝓝 ((-2 : ℝ) • u)) := by
    intro u
    have hcoeff : ∀ n : ℕ, discreteGen (P n) (h n) u = (-2 / (1 + 2 * h n)) • u := fun n ↦ by
      have hhn : h n ≠ 0 := (hh n).ne'
      have hd : 1 + 2 * h n ≠ 0 := by linarith [hh n]
      simp only [discreteGen, P, smul_apply, sub_apply, ContinuousLinearMap.id_apply]
      have : (1 + 2 * h n)⁻¹ • u - u = ((1 + 2 * h n)⁻¹ - 1) • u := by
        rw [sub_smul, one_smul]
      rw [this, smul_smul, show (h n)⁻¹ * ((1 + 2 * h n)⁻¹ - 1) = -2 / (1 + 2 * h n) by
        have h1 : (1 + 2 * h n)⁻¹ - 1 = (-2 * h n) * (1 + 2 * h n)⁻¹ := by
          have := mul_inv_cancel₀ hd; linarith
        rw [h1]; field_simp [hhn, hd]]
    simp_rw [hcoeff]
    have h0 : Tendsto h atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by dsimp [h]; ring
    have hc : Tendsto (fun n ↦ (-2 : ℝ) / (1 + 2 * h n)) atTop (𝓝 (-2)) := by
      have := (tendsto_const_nhds (x := (-2 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (h0.const_mul 2)) (by norm_num)
      change Tendsto (fun n ↦ (-2 : ℝ) / (1 + 2 * h n)) atTop (𝓝 ((-2 : ℝ) / (1 + 2 * 0))) at this
      simpa using this
    exact hc.smul_const u
  have hdense : Dense ((fun u : E ↦ (1 : ℝ) • u - (-2 : ℝ) • u) '' Set.univ) := by
    have heq : ((fun u : E ↦ (1 : ℝ) • u - (-2 : ℝ) • u) '' Set.univ) = Set.univ := by
      ext z; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨(3 : ℝ)⁻¹ • z, ?_⟩
      simp only [smul_smul, ← sub_smul]; norm_num
    rw [heq]; exact dense_univ
  exact discrete_resolvent_strong_conv (hlam := one_pos) hh hP hR_bd hdense
    (fun u _ ↦ by
      simp only [Rlim, smul_apply, ContinuousLinearMap.id_apply, one_smul, neg_smul, sub_neg_eq_add]
      rw [show u + (2 : ℝ) • u = (3 : ℝ) • u by
        rw [show (3 : ℝ) = 1 + 2 by norm_num, add_smul, one_smul], smul_smul]; norm_num)
    (fun u _ ↦ hgen u) y

end OptimizationDynamicsTest.OptimalControl.EthierKurtzTrotterKato
