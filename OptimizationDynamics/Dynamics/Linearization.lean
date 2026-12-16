/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Comp
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import OptimizationDynamics.Dynamics.LinearStability

/-! # Local nonlinear stability from the derivative at a fixed point

A strict norm contraction of one positive derivative power gives geometric bounds
for the actual nonlinear iterates, including all intermediate steps. The trapping
neighborhood is derived from differentiability at the fixed point. Native Gelfand
convergence supplies the derivative-power condition from complex spectral radius
below one. No neighborhood derivative continuity or supplied invariant set is assumed.
-/

public section

open Filter Function Metric Set Topology

namespace OptimizationDynamics

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → E} {T : E →L[𝕜] E} {p : E}

private lemma radial_bound_of_hasFDerivAt (hf : HasFDerivAt f T p) (hfp : f p = p)
    {r : ℝ} (hr : ‖T‖ < r) : ∀ᶠ x in 𝓝 p, ‖f x - p‖ ≤ r * ‖x - p‖ := by
  filter_upwards [hf.isLittleO.def (sub_pos.mpr hr)] with x hx
  have heq : f x - p = (f x - f p - T (x - p)) + T (x - p) := by rw [hfp]; abel
  calc ‖f x - p‖ = ‖(f x - f p - T (x - p)) + T (x - p)‖ := congrArg norm heq
    _ ≤ ‖f x - f p - T (x - p)‖ + ‖T (x - p)‖ := norm_add_le _ _
    _ ≤ (r - ‖T‖) * ‖x - p‖ + ‖T‖ * ‖x - p‖ := add_le_add hx (T.le_opNorm _)
    _ = r * ‖x - p‖ := by ring

/-- **Nonlinear stability from a contracting derivative power.** Differentiability
at the fixed point and strict norm contraction of one positive derivative power
construct a neighborhood and a geometric bound on every actual nonlinear iterate.
The quotient exponent records completed blocks; the constant controls every prefix. -/
@[main_result, folklore]
theorem nonlinear_power_stability (hf : HasFDerivAt f T p) (hfp : f p = p)
    {N : ℕ} (hN : 0 < N) (hpower : ‖T ^ N‖ < 1) :
    ∃ R C q : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < q ∧ q < 1 ∧
      ∀ x, ‖x - p‖ < R → ∀ n : ℕ, ‖(f^[n]) x - p‖ ≤ C * q ^ (n / N) * ‖x - p‖ := by
  let q := (‖T ^ N‖ + 1) / 2
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hTq : ‖T ^ N‖ < q := by dsimp only [q]; linarith
  let C := 1 + ∑ j ∈ Finset.range N, (‖T ^ j‖ + 1)
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, (‖T ^ j‖ + 1) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hblock := radial_bound_of_hasFDerivAt (hf.iterate hfp N) (iterate_fixed hfp N) hTq
  have hprefix : ∀ᶠ x in 𝓝 p,
      ∀ j ∈ Finset.range N, ‖(f^[j]) x - p‖ ≤ C * ‖x - p‖ := by
    apply (Finset.eventually_all _).mpr
    intro j hj
    have hterm : ‖T ^ j‖ + 1 ≤ C := by
      have hs := Finset.single_le_sum (fun i (_ : i ∈ Finset.range N) ↦
        show 0 ≤ ‖T ^ i‖ + 1 by positivity) hj
      dsimp only [C]
      linarith
    filter_upwards [radial_bound_of_hasFDerivAt (hf.iterate hfp j) (iterate_fixed hfp j)
      (lt_add_one ‖T ^ j‖)] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right hterm (norm_nonneg _))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hblock.and hprefix)
  have hdata {x : E} (hx : ‖x - p‖ < R) :
      ‖(f^[N]) x - p‖ ≤ q * ‖x - p‖ ∧
        ∀ j ∈ Finset.range N, ‖(f^[j]) x - p‖ ≤ C * ‖x - p‖ :=
    hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  refine ⟨R, C, q, hR, hC, hq0, hq1, fun x hx n ↦ ?_⟩
  have hblocks (k : ℕ) : ‖((f^[N])^[k]) x - p‖ ≤ q ^ k * ‖x - p‖ := by
    induction k with
    | zero => simp only [iterate_zero_apply, pow_zero, one_mul, le_refl]
    | succ k ih =>
      have hin : ‖((f^[N])^[k]) x - p‖ < R :=
        (ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0.le hq1.le))).trans_lt hx
      rw [iterate_succ_apply', pow_succ]
      calc ‖(f^[N]) (((f^[N])^[k]) x) - p‖
          ≤ q * ‖((f^[N])^[k]) x - p‖ := (hdata hin).1
        _ ≤ q * (q ^ k * ‖x - p‖) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ k * q * ‖x - p‖ := by ring
  have hin : ‖((f^[N])^[n / N]) x - p‖ < R :=
    ((hblocks _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0.le hq1.le))).trans_lt hx
  have hdecomp : (f^[n]) x = (f^[n % N]) (((f^[N])^[n / N]) x) := by
    conv_lhs => rw [← Nat.mod_add_div n N]
    rw [iterate_add_apply, iterate_mul]
  rw [hdecomp]
  exact ((hdata hin).2 _ (Finset.mem_range.mpr (Nat.mod_lt _ hN))).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left (hblocks (n / N)) (zero_le_one.trans hC)])

/-- **Local asymptotic stability from the original derivative.** A contracting
positive derivative power derives both attraction of a whole neighborhood and
Lyapunov neighborhood stability for all actual nonlinear iterates. -/
@[main_result, folklore]
theorem nonlinear_power_asymptotic_stability (hf : HasFDerivAt f T p) (hfp : f p = p)
    {N : ℕ} (hN : 0 < N) (hpower : ‖T ^ N‖ < 1) :
    (∃ R : ℝ, 0 < R ∧ ∀ x, ‖x - p‖ < R →
      Tendsto (fun n : ℕ ↦ (f^[n]) x) atTop (𝓝 p)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ x, ‖x - p‖ < η → ∀ n : ℕ, ‖(f^[n]) x - p‖ < ε := by
  obtain ⟨R, C, q, hR, hC, hq0, hq1, hb⟩ := nonlinear_power_stability hf hfp hN hpower
  constructor
  · refine ⟨R, hR, fun x hx ↦ ?_⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
      (Nat.tendsto_div_const_atTop hN.ne')
    exact squeeze_zero (fun n ↦ norm_nonneg _) (hb x hx)
      (by simpa only [Function.comp_def, mul_zero, zero_mul] using
        (hgeo.const_mul C).mul_const ‖x - p‖)
  · intro ε hε
    refine ⟨min R (ε / (C + 1)), lt_min hR (div_pos hε (by linarith)), fun x hx n ↦ ?_⟩
    have hxR : ‖x - p‖ < R := hx.trans_le (min_le_left _ _)
    have hxε : (C + 1) * ‖x - p‖ < ε := by
      have hh := hx.trans_le (min_le_right R (ε / (C + 1)))
      have hd := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hh
      nlinarith only [hd]
    have hqpow : C * q ^ (n / N) * ‖x - p‖ ≤ C * ‖x - p‖ := by
      nlinarith only [mul_le_mul_of_nonneg_left
        (pow_le_one₀ hq0.le hq1.le : q ^ (n / N) ≤ 1) (zero_le_one.trans hC),
        norm_nonneg (x - p)]
    exact ((hb x hxR n).trans hqpow).trans_lt (by nlinarith only [hxε, norm_nonneg (x - p)])

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {g : H → H} {L : H →L[ℂ] H} {z : H}

/-- **Nonlinear geometric stability from spectral radius.** Original differentiability
at a fixed point and spectral radius below one construct a positive block length,
a neighborhood and bounds for every actual nonlinear iterate. -/
@[main_result, folklore]
theorem nonlinear_spectral_stability (hg : HasFDerivAt g L z) (hgz : g z = z)
    (hρ : spectralRadius ℂ L < 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ R C q : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < q ∧ q < 1 ∧
      ∀ x, ‖x - z‖ < R → ∀ n : ℕ, ‖(g^[n]) x - z‖ ≤ C * q ^ (n / N) * ‖x - z‖ := by
  obtain ⟨N, hN, hpower⟩ := (spectral_radius_power_criterion L).mp hρ
  exact ⟨N, hN, nonlinear_power_stability hg hgz hN hpower⟩

/-- Original spectral-radius data derive attraction of a whole neighborhood and
Lyapunov neighborhood stability of the actual nonlinear iteration. -/
@[folklore]
theorem nonlinear_spectral_asymptotic_stability (hg : HasFDerivAt g L z) (hgz : g z = z)
    (hρ : spectralRadius ℂ L < 1) :
    (∃ R : ℝ, 0 < R ∧ ∀ x, ‖x - z‖ < R →
      Tendsto (fun n : ℕ ↦ (g^[n]) x) atTop (𝓝 z)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ x, ‖x - z‖ < η → ∀ n : ℕ, ‖(g^[n]) x - z‖ < ε := by
  obtain ⟨N, hN, hpower⟩ := (spectral_radius_power_criterion L).mp hρ
  exact nonlinear_power_asymptotic_stability hg hgz hN hpower

end OptimizationDynamics
