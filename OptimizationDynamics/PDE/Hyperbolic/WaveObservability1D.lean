/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Exact boundary observability and HUM controllability of the 1D Dirichlet wave equation

For the 1D wave equation `u_tt - u_xx = 0` on `(0, π)` with homogeneous Dirichlet boundary
conditions `u(t, 0) = u(t, π) = 0`, we represent initial data `(u₀, u₁) ∈ H¹₀(0, π) × L²(0, π)`
in the complex Fourier sine energy coordinates
`c k = (k + 1) * a k - i * b k` inside `WaveState1D := lp (fun _ : ℕ ↦ ℂ) 2`:

- The energy norm is exact: `‖c‖² = ∑' k, ((k + 1)² * (a k)² + (b k)²) = 2 E(u₀, u₁)`.
- The wave group acts diagonally: `waveGroup1D t c k = exp(i (k + 1) t) * c k`.
- It is an exact unitary `C₀`-group conserving energy: `‖waveGroup1D t c‖ = ‖c‖`.
- For the boundary normal-derivative trace `u_x(t, 0) = Re (∑' k, exp(i (k + 1) t) * c k)`,
  Fourier orthogonality on `[0, 2π]` gives the **exact observability identity**
  `∫ t in 0..(2π), (waveRealTraceFin s c t)² = π * ∑_{k ∈ s} ‖c k‖²`, yielding exact
  observability `π * ∑_{k ∈ s} ‖c k‖² ≤ ∫ t in 0..T, (waveRealTraceFin s c t)²` for every `T ≥ 2π`.
- By Lions' Hilbert Uniqueness Method (HUM), because the boundary observation Gramian at
  `T = 2π` is exactly `π • id`, every finite-mode target state is steered **exactly** with
  explicit minimum-energy boundary control `u*(t) = π⁻¹ * waveRealTraceFin s c_target t`
  satisfying `∫ t in 0..(2π), (u*(t))² = π⁻¹ * ∑_{k ∈ s} ‖c_target k‖²`.

## References

* [lions1979] provides classical PDE control context; [lions1988] and [komornik1994] are the
  canonical references for 1D wave observability and HUM (`tucsnak2009`, `ingham1936` are pending
  addition to `docs/references.bib`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Real

namespace OptimizationDynamics.PDE.Hyperbolic

/-- Energy Hilbert space `ℓ²(ℕ; ℂ)` encoding 1D Dirichlet wave modes
`c k = (k + 1) * a k - i * b k`, with `‖c‖² = 2 E(u₀, u₁)`. -/
abbrev WaveState1D := lp (fun _ : ℕ ↦ ℂ) 2

/-- Real wave energy `E(c) = ½ ‖c‖²`. -/
def waveEnergy1D (c : WaveState1D) : ℝ := (1 / 2 : ℝ) * ‖c‖ ^ 2

/-- Exact energy formula in mode coordinates: `‖c‖² = ∑' k, ‖c k‖²`. -/
theorem waveState1D_norm_sq_eq_tsum (c : WaveState1D) :
    ‖c‖ ^ 2 = ∑' k : ℕ, ‖c k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
  simpa using h

/-- Underlying function of the unitary 1D wave evolution group on `ℓ²(ℕ; ℂ)`. -/
def waveGroupFun (t : ℝ) (c : WaveState1D) : WaveState1D :=
  ⟨fun k ↦ Complex.exp (Complex.I * (((k : ℝ) + 1) * t)) * c k, by
    refine memℓp_gen ?_
    have hc := (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine hc.congr fun k ↦ ?_
    have hnorm : ‖Complex.exp (Complex.I * (((k : ℝ) + 1) * t))‖ = 1 := by
      rw [show Complex.I * (((k : ℝ) + 1) * t) = ((((k : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, hnorm, one_mul]⟩

@[simp]
lemma waveGroupFun_apply (t : ℝ) (c : WaveState1D) (k : ℕ) :
    waveGroupFun t c k = Complex.exp (Complex.I * (((k : ℝ) + 1) * t)) * c k := rfl

/-- The unitary 1D wave evolution group `S(t) c k = exp(i (k + 1) t) * c k`. -/
def waveGroup1D (t : ℝ) : WaveState1D →ₗᵢ[ℂ] WaveState1D where
  toFun := waveGroupFun t
  map_add' c d := by
    ext k
    simp only [waveGroupFun_apply, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' α c := by
    ext k
    simp only [waveGroupFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' c := by
    have hsq : ‖waveGroupFun t c‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [waveState1D_norm_sq_eq_tsum, waveState1D_norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [waveGroupFun_apply, norm_mul]
      have hnorm : ‖Complex.exp (Complex.I * (((k : ℝ) + 1) * t))‖ = 1 := by
        rw [show Complex.I * (((k : ℝ) + 1) * t) = ((((k : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [hnorm, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem waveGroup1D_apply (t : ℝ) (c : WaveState1D) (k : ℕ) :
    waveGroup1D t c k = Complex.exp (Complex.I * (((k : ℝ) + 1) * t)) * c k := rfl

theorem waveGroup1D_zero (c : WaveState1D) : waveGroup1D 0 c = c := by
  ext k; simp [waveGroup1D_apply]

theorem waveGroup1D_add (s t : ℝ) (c : WaveState1D) :
    waveGroup1D (s + t) c = waveGroup1D s (waveGroup1D t c) := by
  ext k
  simp only [waveGroup1D_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Exact energy conservation along the 1D Dirichlet wave group. -/
@[main_result, folklore]
theorem waveEnergy1D_conserved (t : ℝ) (c : WaveState1D) :
    waveEnergy1D (waveGroup1D t c) = waveEnergy1D c := by
  simp only [waveEnergy1D, LinearIsometry.norm_map]

/-- Finite-mode complex boundary trace `∑_{k ∈ s} c k * exp(i (k + 1) t)`. -/
def waveComplexTraceFin (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ s, c k * Complex.exp (Complex.I * ((k + 1 : ℝ) * t))

/-- Finite-mode real boundary normal-derivative trace
`u_x(t, 0) = Re (∑_{k ∈ s} c k * exp(i (k + 1) t))`. -/
def waveRealTraceFin (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  (waveComplexTraceFin s c t).re

private lemma continuous_waveComplexTraceFin (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (waveComplexTraceFin s c) := by
  unfold waveComplexTraceFin
  fun_prop

private lemma continuous_waveRealTraceFin (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (waveRealTraceFin s c) :=
  Complex.continuous_re.comp (continuous_waveComplexTraceFin s c)

private lemma exp_ortho_two_pi (m n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
        Complex.exp (-Complex.I * ((n : ℂ) * (t : ℂ))) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
  have heq : (fun t : ℝ ↦
      Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
        Complex.exp (-Complex.I * ((n : ℂ) * (t : ℂ)))) =
      fun t : ℝ ↦ Complex.exp ((Complex.I * ((m - n : ℤ) : ℂ)) * (t : ℂ)) := by
    ext t
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [heq]
  by_cases hmn : m = n
  · subst hmn
    simp [intervalIntegral.integral_const]
  · have hne : (m - n : ℤ) ≠ 0 := sub_ne_zero.mpr hmn
    have hcoeff : Complex.I * ((m - n : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hne)
    rw [ite_eq_right hmn, integral_exp_mul_complex hcoeff]
    have hper : Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * ((m - n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hper, sub_self, zero_div]

/-- Exact complex-mode Parseval identity on `[0, 2π]` for the 1D wave boundary trace. -/
theorem waveComplexTraceFin_parseval (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖waveComplexTraceFin s c t‖ ^ 2 =
      (2 * Real.pi) * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hcast : ∀ t : ℝ, ((‖waveComplexTraceFin s c t‖ ^ 2 : ℝ) : ℂ) =
      waveComplexTraceFin s c t * starRingEnd ℂ (waveComplexTraceFin s c t) := fun t ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint_c : ∫ t in (0 : ℝ)..(2 * Real.pi),
      waveComplexTraceFin s c t * starRingEnd ℂ (waveComplexTraceFin s c t) =
      (2 * Real.pi : ℂ) * ∑ k ∈ s, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ t : ℝ,
        waveComplexTraceFin s c t * starRingEnd ℂ (waveComplexTraceFin s c t) =
        ∑ k ∈ s, ∑ j ∈ s,
          (c k * starRingEnd ℂ (c j)) *
            (Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))) *
              Complex.exp (-Complex.I * ((((j + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ)))) := by
      intro t
      simp only [waveComplexTraceFin, map_sum, map_mul, ← Complex.exp_conj,
        Complex.conj_I, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : Complex.exp (Complex.I * (↑((k : ℝ) + 1) * ↑t)) =
          Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))) := by
        congr 1; push_cast; ring
      have h2 : Complex.exp (-Complex.I * (↑((j : ℝ) + 1) * ↑t)) =
          Complex.exp (-Complex.I * ((((j + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))) := by
        congr 1; push_cast; ring
      rw [h1, h2]; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · calc ∑ k ∈ s, ∫ t in (0 : ℝ)..(2 * Real.pi),
              ∑ j ∈ s, (c k * starRingEnd ℂ (c j)) *
                (Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))) *
                  Complex.exp (-Complex.I * ((((j + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))))
          = ∑ k ∈ s, ∑ j ∈ s, (c k * starRingEnd ℂ (c j)) *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                (Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))) *
                  Complex.exp (-Complex.I * ((((j + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ)))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [intervalIntegral.integral_finsetSum]
            · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
            · intro j _
              exact (by fun_prop : Continuous _).intervalIntegrable _ _
        _ = ∑ k ∈ s, (c k * starRingEnd ℂ (c k)) * (2 * Real.pi : ℂ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.sum_eq_single k]
            · rw [exp_ortho_two_pi, ite_eq_left rfl]
            · intro j _ hjk
              have hne : ((k + 1 : ℕ) : ℤ) ≠ ((j + 1 : ℕ) : ℤ) := by omega
              rw [exp_ortho_two_pi, ite_eq_right hne, mul_zero]
            · intro h; exact (h hk).elim
        _ = (2 * Real.pi : ℂ) * ∑ k ∈ s, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    · intro k _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hre := congrArg Complex.re hint_c
  have hcomm : (∫ t in (0 : ℝ)..(2 * Real.pi),
      waveComplexTraceFin s c t * starRingEnd ℂ (waveComplexTraceFin s c t)).re =
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖waveComplexTraceFin s c t‖ ^ 2 := by
    simp_rw [← hcast]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hcomm] at hre
  have hrhs : ((2 * Real.pi : ℂ) * ∑ k ∈ s, ((‖c k‖ ^ 2 : ℝ) : ℂ)).re =
      (2 * Real.pi) * ∑ k ∈ s, ‖c k‖ ^ 2 := by
    rw [show ((2 * Real.pi : ℂ) * ∑ k ∈ s, ((‖c k‖ ^ 2 : ℝ) : ℂ)) =
        (((2 * Real.pi) * ∑ k ∈ s, ‖c k‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  exact hre.trans hrhs

/-- **Exact real-trace boundary observability identity at `T = 2π` for the 1D Dirichlet wave
equation**: `∫ t in 0..(2π), (u_x(t, 0))² = π * ∑_{k ∈ s} ‖c k‖² = 2π * E(u₀, u₁)`.
Positive frequencies `+(k + 1)` and negative frequencies `-(k + 1)` are disjoint in `ℤ`,
so `Re(z)² = ½ |z|² + ½ Re(z²)` has zero `z²` integral over `[0, 2π]`. -/
@[main_result, folklore]
theorem waveRealTraceFin_parseval (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (waveRealTraceFin s c t) ^ 2 =
      Real.pi * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hsq_id : ∀ t : ℝ, (waveRealTraceFin s c t) ^ 2 =
      (1 / 2 : ℝ) * ‖waveComplexTraceFin s c t‖ ^ 2 +
        (1 / 2 : ℝ) * (waveComplexTraceFin s c t ^ 2).re := by
    intro t
    dsimp only [waveRealTraceFin]
    have h1 : (waveComplexTraceFin s c t ^ 2).re =
        (waveComplexTraceFin s c t).re ^ 2 - (waveComplexTraceFin s c t).im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have h2 : ‖waveComplexTraceFin s c t‖ ^ 2 =
        (waveComplexTraceFin s c t).re ^ 2 + (waveComplexTraceFin s c t).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  have hzero_sq : ∫ t in (0 : ℝ)..(2 * Real.pi), (waveComplexTraceFin s c t ^ 2).re = 0 := by
    have hc : ∫ t in (0 : ℝ)..(2 * Real.pi), waveComplexTraceFin s c t ^ 2 = 0 := by
      have hexp : ∀ t : ℝ, waveComplexTraceFin s c t ^ 2 =
          ∑ k ∈ s, ∑ j ∈ s,
            (c k * c j) *
              (Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))) *
                Complex.exp (-Complex.I * (((-((j + 1 : ℕ) : ℤ)) : ℂ) * (t : ℂ)))) := by
        intro t
        rw [sq, waveComplexTraceFin, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : Complex.exp (Complex.I * ((↑k + 1 : ℝ) * ↑t)) =
            Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ))) := by
          congr 1; push_cast; ring
        have h2 : Complex.exp (Complex.I * ((↑j + 1 : ℝ) * ↑t)) =
            Complex.exp (-Complex.I * (((-((j + 1 : ℕ) : ℤ)) : ℂ) * (t : ℂ))) := by
          congr 1; push_cast; ring
        rw [h1, h2]; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
          have horth := exp_ortho_two_pi ((k + 1 : ℕ) : ℤ) (-((j + 1 : ℕ) : ℤ))
          have hne : ((k + 1 : ℕ) : ℤ) ≠ -((j + 1 : ℕ) : ℤ) := by omega
          rw [ite_eq_right hne] at horth
          push_cast at horth ⊢
          rw [horth, mul_zero]
        · intro j _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      · intro k _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    have hre := congrArg Complex.re hc
    have hcont2 : Continuous (fun t : ℝ ↦ waveComplexTraceFin s c t ^ 2) :=
      (continuous_waveComplexTraceFin s c).pow 2
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hcont2.intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi))
    have hcomm' : ∫ t in (0 : ℝ)..(2 * Real.pi), (waveComplexTraceFin s c t ^ 2).re =
        (∫ t in (0 : ℝ)..(2 * Real.pi), waveComplexTraceFin s c t ^ 2).re := by
      simpa using hcomm
    rw [hcomm', hre, Complex.zero_re]
  have hcont_c := continuous_waveComplexTraceFin s c
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖waveComplexTraceFin s c t‖ ^ 2)
      volume 0 (2 * Real.pi) :=
    ((hcont_c.norm.pow 2).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * (waveComplexTraceFin s c t ^ 2).re)
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_re.comp (hcont_c.pow 2)).const_mul _).intervalIntegrable _ _
  simp_rw [hsq_id]
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    waveComplexTraceFin_parseval, hzero_sq]
  ring

/-- **Exact observability inequality for the 1D Dirichlet wave equation on `[0, T]`** for every
`T ≥ 2π`: `π * ∑_{k ∈ s} ‖c k‖² ≤ ∫ t in 0..T, (u_x(t, 0))²`. -/
@[main_result, folklore]
theorem waveRealTraceFin_exact_observability (s : Finset ℕ) (c : ℕ → ℂ)
    {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    Real.pi * ∑ k ∈ s, ‖c k‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, (waveRealTraceFin s c t) ^ 2 := by
  rw [← waveRealTraceFin_parseval s c]
  have hcont := (continuous_waveRealTraceFin s c).pow 2
  have h1 : IntervalIntegrable (fun t ↦ (waveRealTraceFin s c t) ^ 2) volume 0 (2 * Real.pi) :=
    hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t ↦ (waveRealTraceFin s c t) ^ 2) volume (2 * Real.pi) T :=
    hcont.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ t in (2 * Real.pi)..T, (waveRealTraceFin s c t) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _
  linarith

/-- Polarization identity giving the exact `L²([0, 2π])` inner product of two finite-mode real
wave boundary traces: `∫₀^{2π} u_x(t, 0) v_x(t, 0) dt = π * ∑_{k ∈ s} Re(c k * conj(d k))`. -/
theorem waveRealTraceFin_inner_eq (s : Finset ℕ) (c d : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), waveRealTraceFin s c t * waveRealTraceFin s d t =
      Real.pi * ∑ k ∈ s, (c k * starRingEnd ℂ (d k)).re := by
  have hpol : ∀ t : ℝ,
      waveRealTraceFin s c t * waveRealTraceFin s d t =
      (1 / 4 : ℝ) * (waveRealTraceFin s (c + d) t ^ 2 - waveRealTraceFin s (c - d) t ^ 2) := by
    intro t
    have hadd : waveRealTraceFin s (c + d) t = waveRealTraceFin s c t + waveRealTraceFin s d t := by
      simp [waveRealTraceFin, waveComplexTraceFin, add_mul, Finset.sum_add_distrib]
    have hsub : waveRealTraceFin s (c - d) t = waveRealTraceFin s c t - waveRealTraceFin s d t := by
      simp [waveRealTraceFin, waveComplexTraceFin, sub_mul, Finset.sum_sub_distrib]
    rw [hadd, hsub]; ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ waveRealTraceFin s (c + d) t ^ 2)
      volume 0 (2 * Real.pi) :=
    ((continuous_waveRealTraceFin s (c + d)).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ waveRealTraceFin s (c - d) t ^ 2)
      volume 0 (2 * Real.pi) :=
    ((continuous_waveRealTraceFin s (c - d)).pow 2).intervalIntegrable _ _
  simp_rw [hpol]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
    waveRealTraceFin_parseval, waveRealTraceFin_parseval]
  have hsum : ∑ k ∈ s, ‖(c + d) k‖ ^ 2 - ∑ k ∈ s, ‖(c - d) k‖ ^ 2 =
      4 * ∑ k ∈ s, (c k * starRingEnd ℂ (d k)).re := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖c k + d k‖ ^ 2 - ‖c k - d k‖ ^ 2 = 4 * (c k * starRingEnd ℂ (d k)).re
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  calc (1 / 4 : ℝ) * (Real.pi * ∑ k ∈ s, ‖(c + d) k‖ ^ 2 -
          Real.pi * ∑ k ∈ s, ‖(c - d) k‖ ^ 2)
      = (1 / 4 : ℝ) * (Real.pi * (∑ k ∈ s, ‖(c + d) k‖ ^ 2 -
          ∑ k ∈ s, ‖(c - d) k‖ ^ 2)) := by ring
    _ = (1 / 4 : ℝ) * (Real.pi * (4 * ∑ k ∈ s, (c k * starRingEnd ℂ (d k)).re)) := by rw [hsum]
    _ = Real.pi * ∑ k ∈ s, (c k * starRingEnd ℂ (d k)).re := by ring

/-- **Explicit minimum-energy HUM boundary control for the 1D Dirichlet wave equation at
`T = 2π`**: steering from rest to any finite-mode target `c_target` in time `T = 2π` is
achieved exactly in weak form by `u*(t) = π⁻¹ * waveRealTraceFin s c_target t`, with exact
`L²([0, 2π])` energy `π⁻¹ * ∑_{k ∈ s} ‖c_target k‖²` — minimal among all controls achieving
the same weak steering identity. -/
@[main_result, folklore]
theorem wave1D_hum_exact_control_two_pi (s : Finset ℕ) (c_target : ℕ → ℂ) :
    let u_star : ℝ → ℝ := fun t ↦ Real.pi⁻¹ * waveRealTraceFin s c_target t
    (∀ d : ℕ → ℂ,
      ∫ t in (0 : ℝ)..(2 * Real.pi), u_star t * waveRealTraceFin s d t =
        ∑ k ∈ s, (c_target k * starRingEnd ℂ (d k)).re) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), (u_star t) ^ 2 =
      Real.pi⁻¹ * ∑ k ∈ s, ‖c_target k‖ ^ 2) ∧
    (∀ u : ℝ → ℝ,
      IntervalIntegrable u volume 0 (2 * Real.pi) →
      IntervalIntegrable (fun t ↦ u t ^ 2) volume 0 (2 * Real.pi) →
      (∫ t in (0 : ℝ)..(2 * Real.pi), u t * waveRealTraceFin s c_target t =
        ∑ k ∈ s, ‖c_target k‖ ^ 2) →
      ∫ t in (0 : ℝ)..(2 * Real.pi), (u_star t) ^ 2 ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), (u t) ^ 2) := by
  intro u_star
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsteer : ∀ d : ℕ → ℂ,
      ∫ t in (0 : ℝ)..(2 * Real.pi), u_star t * waveRealTraceFin s d t =
        ∑ k ∈ s, (c_target k * starRingEnd ℂ (d k)).re := by
    intro d
    dsimp only [u_star]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, waveRealTraceFin_inner_eq, ← mul_assoc,
      inv_mul_cancel₀ hpi, one_mul]
  have henergy : ∫ t in (0 : ℝ)..(2 * Real.pi), (u_star t) ^ 2 =
      Real.pi⁻¹ * ∑ k ∈ s, ‖c_target k‖ ^ 2 := by
    dsimp only [u_star]
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, waveRealTraceFin_parseval]
    field_simp [hpi]
  refine ⟨hsteer, henergy, fun u hu hu2 hweak ↦ ?_⟩
  have hdiff_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (u t - u_star t) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun t _ ↦ sq_nonneg _
  have hcross : ∫ t in (0 : ℝ)..(2 * Real.pi), u t * u_star t =
      Real.pi⁻¹ * ∑ k ∈ s, ‖c_target k‖ ^ 2 := by
    dsimp only [u_star]
    simp_rw [show ∀ t, u t * (Real.pi⁻¹ * waveRealTraceFin s c_target t) =
        Real.pi⁻¹ * (u t * waveRealTraceFin s c_target t) by intro t; ring]
    rw [intervalIntegral.integral_const_mul, hweak]
  have htr_cont : Continuous (waveRealTraceFin s c_target) := continuous_waveRealTraceFin s c_target
  have hu_star_cont : Continuous u_star := continuous_const.mul htr_cont
  have hu_star_sq : IntervalIntegrable (fun t ↦ u_star t ^ 2) volume 0 (2 * Real.pi) :=
    (hu_star_cont.pow 2).intervalIntegrable _ _
  have hpt_le (t : ℝ) : ‖u t * u_star t‖ ≤ u t ^ 2 + u_star t ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|u t| - |u_star t|), sq_abs (u t), sq_abs (u_star t)]
  have hprod_int : IntervalIntegrable (fun t ↦ u t * u_star t) volume 0 (2 * Real.pi) :=
    ⟨(hu2.1.add hu_star_sq.1).mono'
        (hu.1.aestronglyMeasurable.mul hu_star_cont.aestronglyMeasurable)
        (Eventually.of_forall hpt_le),
     (hu2.2.add hu_star_sq.2).mono'
        (hu.2.aestronglyMeasurable.mul hu_star_cont.aestronglyMeasurable)
        (Eventually.of_forall hpt_le)⟩
  have hexpand : ∫ t in (0 : ℝ)..(2 * Real.pi), (u t - u_star t) ^ 2 =
      (∫ t in (0 : ℝ)..(2 * Real.pi), u t ^ 2) -
        2 * (∫ t in (0 : ℝ)..(2 * Real.pi), u t * u_star t) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), u_star t ^ 2) := by
    simp_rw [show ∀ t, (u t - u_star t) ^ 2 = u t ^ 2 - 2 * (u t * u_star t) + u_star t ^ 2 by
      intro t; ring]
    rw [intervalIntegral.integral_add (hu2.sub (hprod_int.const_mul 2)) hu_star_sq,
      intervalIntegral.integral_sub hu2 (hprod_int.const_mul 2),
      intervalIntegral.integral_const_mul]
  linarith [hdiff_nn, hexpand, hcross, henergy]

end OptimizationDynamics.PDE.Hyperbolic
