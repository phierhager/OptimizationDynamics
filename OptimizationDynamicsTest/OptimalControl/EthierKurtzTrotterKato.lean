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

/-- End-to-end instantiation of `ethierKurtz_via_trotterKato_uncond` on any real Banach space `E`:
`P n = (1 + 2 h n)⁻¹ • id` converges uniformly on `[0, T₀]` to `T(t) = exp(-2 t) • id` with
ZERO assumed `hduh`, `hR_comm`, `hRT_comm`, `hduh_cont`, `hS_eq`, `hsemi`, `hR_inv`, `hR_dense`! -/
theorem decay_ethierKurtz_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : E) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let P : ℕ → E →L[ℝ] E := fun n ↦ (1 + 2 * h n)⁻¹ • ContinuousLinearMap.id ℝ E
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T₀,
      ‖((P n) ^ Nat.floor (t / h n)) x - Real.exp (-2 * t) • x‖ < ε := by
  intro h P
  have hh : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hh0 : Tendsto h atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by dsimp [h]; ring
  have hP : ∀ n, ‖P n‖ ≤ 1 := fun n ↦ by
    dsimp [P]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
      (inv_le_one_of_one_le₀ (by linarith [hh n]))
  let T : OptimizationDynamics.C0Semigroup ℝ E :=
    { op := fun t ↦ Real.exp (-2 * t) • ContinuousLinearMap.id ℝ E
      op_zero := by simp; rfl
      op_add := fun s r _ _ ↦ by
        ext v; change Real.exp (-2 * (s + r)) • v = Real.exp (-2 * s) • (Real.exp (-2 * r) • v)
        rw [smul_smul, ← Real.exp_add]; congr 2; ring
      strong_continuous := fun v ↦
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          continuous_const).continuousOn }
  have hT_gb : T.HasGrowthBound 1 0 :=
    ⟨one_pos, fun t ht ↦ by
      dsimp [T]; rw [zero_mul, Real.exp_zero, mul_one, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le).trans
        (Real.exp_le_one_iff.mpr (by linarith))⟩
  have hT_der : ∀ u : E, ∀ t : ℝ,
      HasDerivAt (fun s ↦ T.op s u) (T.op t ((-2 : ℝ) • u)) t := fun u t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    exact (hl.exp.smul_const u).congr_deriv (by
      simp [T, smul_smul, mul_comm])
  have hR_eq : ∀ w : E, laplaceResolvent T hT_gb one_pos w = (3 : ℝ)⁻¹ • w := fun w ↦ by
    have hinv := laplaceResolvent_left_inv T hT_gb one_pos (u := (3 : ℝ)⁻¹ • w)
      (Au := (-2 : ℝ) • ((3 : ℝ)⁻¹ • w)) (fun t _ ↦ hT_der _ t)
    have harg : (1 : ℝ) • ((3 : ℝ)⁻¹ • w) - (-2 : ℝ) • ((3 : ℝ)⁻¹ • w) = w := by module
    rwa [harg] at hinv
  have hgen : ∀ u : E, Tendsto (fun n ↦ discreteGen (P n) (h n) u) atTop (𝓝 ((-2 : ℝ) • u)) := by
    intro u
    have hcoeff : ∀ n : ℕ, discreteGen (P n) (h n) u = (-2 / (1 + 2 * h n)) • u := fun n ↦ by
      have hhn : h n ≠ 0 := (hh n).ne'
      have hd : 1 + 2 * h n ≠ 0 := by linarith [hh n]
      simp only [discreteGen, P, smul_apply, sub_apply, ContinuousLinearMap.id_apply]
      rw [show (1 + 2 * h n)⁻¹ • u - u = ((1 + 2 * h n)⁻¹ - 1) • u by rw [sub_smul, one_smul],
        smul_smul, show (h n)⁻¹ * ((1 + 2 * h n)⁻¹ - 1) = -2 / (1 + 2 * h n) by
          have hsub : (1 + 2 * h n)⁻¹ - 1 = -(2 * h n) / (1 + 2 * h n) := by
            rw [eq_div_iff hd]; linear_combination inv_mul_cancel₀ hd
          rw [hsub]; field_simp [hhn]]
    simp_rw [hcoeff]
    have hc : Tendsto (fun n ↦ (-2 : ℝ) / (1 + 2 * h n)) atTop (𝓝 (-2)) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (-2 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hh0.const_mul 2)) (by norm_num)
    exact hc.smul_const u
  have hdense_ran : Dense ((fun u : E ↦ (1 : ℝ) • u - (-2 : ℝ) • u) '' Set.univ) := by
    have heq : ((fun u : E ↦ (1 : ℝ) • u - (-2 : ℝ) • u) '' Set.univ) = Set.univ := by
      ext z; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨(3 : ℝ)⁻¹ • z, by simp [neg_smul, smul_smul, ← add_smul]; norm_num⟩
    rw [heq]; exact dense_univ
  have hgen_bd : ∀ n, ‖(P n) x - x‖ ≤ (2 * ‖x‖) * h n := fun n ↦ by
    have hd : 0 < 1 + 2 * h n := by linarith [hh n]
    have heq : (P n) x - x = (-2 * h n / (1 + 2 * h n)) • x := by
      dsimp [P]; rw [smul_apply, ContinuousLinearMap.id_apply]
      rw [show (1 + 2 * h n)⁻¹ • x - x = ((1 + 2 * h n)⁻¹ - 1) • x by rw [sub_smul, one_smul]]
      congr 1; field_simp [hd.ne']; ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (hh n), abs_of_pos hd]
    calc 2 * h n / (1 + 2 * h n) * ‖x‖
        ≤ 2 * h n * ‖x‖ := mul_le_mul_of_nonneg_right
          (div_le_self (by positivity) (by linarith [hh n])) (norm_nonneg x)
      _ = 2 * ‖x‖ * h n := by ring
  exact ethierKurtz_via_trotterKato_uncond one_pos hh hP hh0 T hT_gb (D := Set.univ)
    (A := fun u ↦ (-2 : ℝ) • u) dense_univ (fun u _ t _ ↦ hT_der u t) hdense_ran
    (fun u _ ↦ hgen u)
    (fun w ↦ by
      have heq : (1 : ℝ) • laplaceResolvent T hT_gb one_pos w - w =
          (-2 : ℝ) • laplaceResolvent T hT_gb one_pos w := by
        rw [hR_eq w, one_smul, smul_smul]
        rw [show (3 : ℝ)⁻¹ • w - w = ((3 : ℝ)⁻¹ - 1) • w by rw [sub_smul, one_smul]]
        congr 1; norm_num
      exact ⟨by rw [heq]; exact hT_der _ 0, fun t _ ↦ by rw [heq]; exact hT_der _ t⟩)
    x (by positivity) hT₀ hgen_bd

end OptimizationDynamicsTest.OptimalControl.EthierKurtzTrotterKato
