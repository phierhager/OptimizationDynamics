/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.IndirectLyapunov
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Regressions for discrete and continuous-time indirect Lyapunov stability and instability

Exercises:
1. Real nonlinear discrete asymptotic stability under non-real eigenvalues
   (`nonlinear_real_spectral_stability`);
2. Real continuous-time nonlinear exponential stability on `ℝ × ℝ` with damped rotation linear part
   (`real_continuous_linearization_exp_stability`);
3. Infinite-dimensional Hilbert quadratic instability on `ℓ²(ℕ; ℝ)` with `A = I` and `P = I`
   (`hilbert_lyapunov_quadratic_instability`);
4. Finite-dimensional discrete & continuous spectral instability with a center eigenvalue and a
   complex-conjugate unstable pair (no spectral-gap assumption):
   `finiteDim_discrete_spectral_instability`, `finiteDim_continuous_spectral_instability`.
-/

noncomputable section

open Filter OptimizationDynamics Set
open scoped Topology InnerProductSpace ENNReal

namespace OptimizationDynamicsTest.IndirectLyapunov

/-- Real linear damped rotation `A(x, y) = (-x - y, x - y)` has spectrum `{-1 ± i}`. -/
private def dampedRot : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  { toFun := fun p ↦ (-p.1 - p.2, p.1 - p.2)
    map_add' := fun p q ↦ by ext <;> simp <;> ring
    map_smul' := fun r p ↦ by ext <;> simp <;> ring
    cont := by fun_prop }

private lemma dampedRot_hurwitz :
    ∀ lam ∈ spectrum ℂ (Complexification.complexifyCLM dampedRot), lam.re < 0 := by
  intro lam hlam
  by_contra hge
  push Not at hge
  apply hlam
  let d : ℂ := (lam + 1) ^ 2 + 1
  have hd_ne : d ≠ 0 := by
    intro h0
    have hsq : (lam + 1) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have h1 : (lam + 1).re = 0 := by
      have hre := congrArg Complex.re hsq
      have him := congrArg Complex.im hsq
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im] at hre him
      nlinarith [sq_nonneg (lam + 1).re, sq_nonneg (lam + 1).im]
    simp only [Complex.add_re, Complex.one_re] at h1
    linarith
  let J : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    { toFun := fun p ↦ (-p.2, p.1)
      map_add' := fun p q ↦ by ext <;> simp [add_comm]
      map_smul' := fun r p ↦ by ext <;> simp
      cont := by fun_prop }
  have hA_eq : dampedRot = J - 1 := by
    ext <;> simp [dampedRot, J]
  have hJ_sq : Complexification.complexifyCLM J * Complexification.complexifyCLM J = -1 := by
    ext z <;> simp [J]
  let JC := Complexification.complexifyCLM J
  let c : ℂ := lam + 1
  have hsub : algebraMap ℂ _ lam - Complexification.complexifyCLM dampedRot =
      algebraMap ℂ _ c - JC := by
    have hmap : Complexification.complexifyCLM dampedRot = JC - 1 := by
      rw [hA_eq]; ext z <;> simp [JC]
    rw [hmap]
    ext z
    · change (lam.re * z.re.1 - lam.im * z.im.1) - (JC z - z).re.1 =
        (c.re * z.re.1 - c.im * z.im.1) - (JC z).re.1
      simp [c]; ring
    · change (lam.re * z.re.2 - lam.im * z.im.2) - (JC z - z).re.2 =
        (c.re * z.re.2 - c.im * z.im.2) - (JC z).re.2
      simp [c]; ring
    · change (lam.re * z.im.1 + lam.im * z.re.1) - (JC z - z).im.1 =
        (c.re * z.im.1 + c.im * z.re.1) - (JC z).im.1
      simp [c]; ring
    · change (lam.re * z.im.2 + lam.im * z.re.2) - (JC z - z).im.2 =
        (c.re * z.im.2 + c.im * z.re.2) - (JC z).im.2
      simp [c]; ring
  have hmul_eq : (algebraMap ℂ _ c - JC) * (algebraMap ℂ _ c + JC) = algebraMap ℂ _ d := by
    calc (algebraMap ℂ _ c - JC) * (algebraMap ℂ _ c + JC)
        = algebraMap ℂ _ c * algebraMap ℂ _ c + algebraMap ℂ _ c * JC -
            JC * algebraMap ℂ _ c - JC * JC := by noncomm_ring
      _ = algebraMap ℂ _ (c ^ 2) - (-1) := by
            rw [← map_mul, ← sq, Algebra.commutes c JC, add_sub_cancel_right, hJ_sq]
      _ = algebraMap ℂ _ d := by simp [d, c, map_add, map_one]
  have hcomm_eq : (algebraMap ℂ _ c + JC) * (algebraMap ℂ _ c - JC) = algebraMap ℂ _ d := by
    calc (algebraMap ℂ _ c + JC) * (algebraMap ℂ _ c - JC)
        = algebraMap ℂ _ c * algebraMap ℂ _ c - algebraMap ℂ _ c * JC +
            JC * algebraMap ℂ _ c - JC * JC := by noncomm_ring
      _ = algebraMap ℂ _ (c ^ 2) - (-1) := by
            rw [← map_mul, ← sq, Algebra.commutes c JC, sub_add_cancel, hJ_sq]
      _ = algebraMap ℂ _ d := by simp [d, c, map_add, map_one]
  have hinv_l : (algebraMap ℂ _ c - JC) * (d⁻¹ • (algebraMap ℂ _ c + JC)) = 1 := by
    rw [mul_smul_comm, hmul_eq, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hd_ne, one_smul]
  have hinv_r : (d⁻¹ • (algebraMap ℂ _ c + JC)) * (algebraMap ℂ _ c - JC) = 1 := by
    rw [smul_mul_assoc, hcomm_eq, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hd_ne, one_smul]
  change IsUnit (algebraMap ℂ _ lam - Complexification.complexifyCLM dampedRot)
  rw [hsub]
  exact ⟨⟨algebraMap ℂ _ c - JC, d⁻¹ • (algebraMap ℂ _ c + JC), hinv_l, hinv_r⟩, rfl⟩

/-- Nonlinear damped rotation `x' = A x + ‖x‖² • x` is exponentially stable near `0`. -/
example :
    ∃ δ M α : ℝ, 0 < δ ∧ 0 < M ∧ 0 < α ∧
      ∀ x : ℝ → ℝ × ℝ, ‖x 0‖ < δ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (dampedRot (x t) + (‖x t‖ ^ 2) • x t) t) →
        (∀ t : ℝ, 0 ≤ t → ContinuousOn (fun s ↦ (‖x s‖ ^ 2) • x s) (Icc 0 t)) →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * Real.exp (-α * t) * ‖x 0‖ := by
  have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ (‖p‖ ^ 2) • p) (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
      sub_zero, zero_add, zero_apply]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (Real.sqrt_pos.mpr hc)] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : ‖p‖ ^ 2 ≤ c := by
      calc ‖p‖ ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp.le 2
        _ = c := Real.sq_sqrt hc.le
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  exact real_continuous_linearization_exp_stability dampedRot_hurwitz (by simp) hg

/-- On the infinite-dimensional real Hilbert space `ℓ²(ℕ; ℝ)`, the equilibrium `0` of
`x' = x` is Lyapunov unstable via `hilbert_lyapunov_quadratic_instability`. -/
example :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, ‖x‖ < δ ∧
      ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖Real.exp t • x‖ := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let I : H →L[ℝ] H := 1
  have hu : 0 < ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1,
      I (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1)⟫_ℝ := by
    change 0 < ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1⟫_ℝ
    rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  exact hilbert_lyapunov_quadratic_instability (A := I) (P := I) (g := fun _ ↦ 0)
    (by simp [I, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric])
    (c := 2) (by norm_num) ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, hu⟩
    (fun x ↦ by
      simp only [I, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
        add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        inner_add_right, real_inner_self_eq_norm_sq]
      linarith)
    rfl (hasFDerivAt_const 0 0) (fun x t ↦ Real.exp t • x) (fun x ↦ by simp)
    (fun x t _ ↦ by
      simpa only [I, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, add_zero] using
        (Real.hasDerivAt_exp t).smul_const x)

/-- Finite-dimensional discrete instability for `f(x, y) = (2x + x², y)` (one unstable eigenvalue
`2` and one center eigenvalue `1`, so NO spectral-gap-to-contracting assumption holds). -/
example :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ p : ℝ × ℝ, ‖p‖ < δ ∧
      ∃ n : ℕ, ε ≤ ‖((fun q : ℝ × ℝ ↦ (2 * q.1 + q.1 ^ 2, q.2))^[n]) p‖ := by
  let T : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    { toFun := fun p ↦ (2 * p.1, p.2)
      map_add' := fun p q ↦ by ext <;> simp [mul_add]
      map_smul' := fun r p ↦ by ext <;> simp [mul_left_comm]
      cont := by fun_prop }
  have hf : HasFDerivAt (fun q : ℝ × ℝ ↦ (2 * q.1 + q.1 ^ 2, q.2)) T 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    have heq : (2 * p.1 + p.1 ^ 2, p.2) - (0, 0) - T p = (p.1 ^ 2, 0) := by
      ext <;> simp [T]
    simp only [zero_add, Prod.fst_zero, Prod.snd_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    change ‖(2 * p.1 + p.1 ^ 2, p.2) - (0, 0) - T p‖ ≤ c * ‖p‖
    rw [heq]
    calc ‖(p.1 ^ 2, (0 : ℝ))‖ = |p.1| ^ 2 := by
          simp [Prod.norm_def, Real.norm_eq_abs, sq_abs, sq_nonneg]
      _ ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      _ ≤ c * ‖p‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)
  have hunst : ∃ lam ∈ spectrum ℂ (Complexification.complexifyCLM T), 1 < ‖lam‖ := by
    refine ⟨2, ?_, by norm_num⟩
    intro hu
    obtain ⟨U, hU⟩ := hu
    let v : Complexification (ℝ × ℝ) := ⟨(1, 0), (0, 0)⟩
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrArg (fun z : Complexification (ℝ × ℝ) ↦ z.re.1) h
      norm_num [v] at this
    have hker : (algebraMap ℂ _ (2 : ℂ) - Complexification.complexifyCLM T) v = 0 := by
      ext <;> simp [v, T, Algebra.algebraMap_eq_smul_one]
    have hinv := congrArg (fun L : Complexification (ℝ × ℝ) →L[ℂ] Complexification (ℝ × ℝ) ↦ L v)
      (show U.inv * (algebraMap ℂ _ (2 : ℂ) - Complexification.complexifyCLM T) = 1
        by rw [← hU]; exact U.inv_val)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hker, map_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hinv
    exact hv_ne hinv.symm
  simpa only [sub_zero] using
    finiteDim_discrete_spectral_instability hf (by simp) hunst

end OptimizationDynamicsTest.IndirectLyapunov
