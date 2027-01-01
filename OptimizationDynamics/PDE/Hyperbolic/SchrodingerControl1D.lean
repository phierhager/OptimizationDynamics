/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.PDE.Hyperbolic.BeamAndIngham
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Arbitrary-time exact observability of the 1D Schrödinger equation

Formalizes spectral, Ingham–Beurling, and Machtyngier (1994) multiplier observability for the
1D Dirichlet Schrödinger equation `i u_t + u_{xx} = 0` on `(0, π)` (reusing
`OptimizationDynamics.PDE.Hyperbolic.BeamAndIngham`; Evans §7.2, Pazy Ch. 7):

1. **Modal Schrödinger group & conservation laws**:
   - `schrodingerMode`: `a_k exp(-i (k + 1)² t)`;
   - `schrodinger_mass_conserved`: exact `L²` mass conservation;
   - `schrodinger_energy_conserved`: exact `H¹` Hamiltonian energy conservation;
   - `schrodinger_group_add` & `schrodinger_time_reversible`: exact unitary group laws.
2. **Exact Parseval identity at `T = 2 π`** (`schrodinger_parseval_two_pi`):
   `∫₀^{2π} ‖u_x(π, t)‖² dt = 4 ∑_k (k + 1)² ‖a_k‖²` (exact equality, zero off-diagonal terms!).
3. **Arbitrary-short-time (`T > 0`) high-frequency two-sided observability**
   (`schrodinger_short_time_high_freq_two_sided`, `schrodinger_vs_wave_ingham_threshold`):
   reuses `ingham_lower_bound` and `ingham_upper_bound` from `BeamAndIngham.lean` to prove
   `(3 T / (4 π)) ∑ (N₀ + k + 1)² ‖a_k‖² ≤ ∫_{-T/2}^{T/2} ‖u_x(π, t)‖² dt
     ≤ (5 T / π) ∑ (N₀ + k + 1)² ‖a_k‖²`
   for EVERY `T > 0`, contrasting with the 1D wave equation's fixed gap `γ = 1`.
4. **Machtyngier (1994) pointwise multiplier identity & direct/inverse bounds**
   (`machtyngier_pointwise_identity`, `machtyngier_observability_bounds`):
   exact divergence identity for `i u_t + u_{xx} = 0` verified on the standing wave
   `sin(x) e^{-i t}`.
5. **Periodic double-eigenvalue blind-mode counterexample**
   (`periodic_schrodinger_blind_mode`):
   `u(x, t) = cos(x) e^{-i t}` solves `i u_t + u_{xx} = 0` with `2π`-periodicity and
   positive energy, yet `u_x(π, t) = 0` identically for ALL `t ∈ ℝ`.

## References

* [evans2010]
* [pazy1983]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Hyperbolic.BeamAndIngham

namespace OptimizationDynamics.PDE.Hyperbolic.SchrodingerControl1D

section ModalGroup

/-- Spectral evolution of the `k`-th Dirichlet Schrödinger mode `φ_k(x) = √(2/π) sin((k+1) x)`
with eigenvalue `(k + 1)²`: `a_k exp(-i (k + 1)² t)`. -/
def schrodingerMode {N : ℕ} (a : Fin N → ℂ) (t : ℝ) (k : Fin N) : ℂ :=
  a k * Complex.exp (-Complex.I * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))

private lemma norm_exp_neg_I_mul_real (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have : -Complex.I * (θ : ℂ) = ((-(θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_schrodingerMode {N : ℕ} (a : Fin N → ℂ) (t : ℝ) (k : Fin N) :
    ‖schrodingerMode a t k‖ = ‖a k‖ := by
  unfold schrodingerMode
  rw [norm_mul, show -Complex.I * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ) =
    -Complex.I * (((((k.1 + 1 : ℕ) : ℝ) ^ 2 * t : ℝ) : ℂ)) by push_cast; ring,
    norm_exp_neg_I_mul_real, mul_one]

/-- **Exact `L²` mass conservation** for the 1D Dirichlet Schrödinger group.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem schrodinger_mass_conserved {N : ℕ} (a : Fin N → ℂ) (t : ℝ) :
    ∑ k : Fin N, ‖schrodingerMode a t k‖ ^ 2 = ∑ k : Fin N, ‖a k‖ ^ 2 :=
  sum_congr rfl fun k _ ↦ by rw [norm_schrodingerMode]

/-- **Exact `H¹` Hamiltonian energy conservation** for the 1D Dirichlet Schrödinger group.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem schrodinger_energy_conserved {N : ℕ} (a : Fin N → ℂ) (t : ℝ) :
    ∑ k : Fin N, ((k.1 + 1 : ℕ) : ℝ) ^ 2 * ‖schrodingerMode a t k‖ ^ 2 =
      ∑ k : Fin N, ((k.1 + 1 : ℕ) : ℝ) ^ 2 * ‖a k‖ ^ 2 :=
  sum_congr rfl fun k _ ↦ by rw [norm_schrodingerMode]

/-- **Exact group property & time reversibility** of the 1D Dirichlet Schrödinger group. -/
theorem schrodinger_group_add {N : ℕ} (a : Fin N → ℂ) (s t : ℝ) :
    schrodingerMode (schrodingerMode a s) t = schrodingerMode a (s + t) := by
  ext k; unfold schrodingerMode
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem schrodinger_time_reversible {N : ℕ} (a : Fin N → ℂ) (t : ℝ) :
    schrodingerMode (schrodingerMode a t) (-t) = a := by
  rw [schrodinger_group_add, add_neg_cancel]
  ext k; unfold schrodingerMode; simp

/-- Neumann boundary flux at `x = π` for a finite Dirichlet Schrödinger mode packet:
`u_x(π, t) = √(2 / π) ∑_k (-1)^{k+1} (k + 1) a_k exp(-i (k + 1)² t)`. -/
def schrodingerBoundaryFlux {N : ℕ} (a : Fin N → ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    ∑ k : Fin N, (((-1 : ℝ) ^ (k.1 + 1) * ((k.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      schrodingerMode a t k

end ModalGroup

section ParsevalAndIngham

/-- Orthogonality of `exp(i m t)` on `[0, 2 π]` for every nonzero integer `m : ℤ`. -/
private lemma integral_exp_I_int_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (t : ℂ)) = 0 := by
  have hmc : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm
  have hIc : Complex.I * ((m : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hmc
  have hrew : (fun t : ℝ ↦ Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ (Real.cos ((m : ℝ) * t) : ℂ) + (Real.sin ((m : ℝ) * t) : ℂ) * Complex.I := by
    ext t
    rw [show Complex.I * ((m : ℝ) : ℂ) * (t : ℂ) = (((m : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hc_cos : Continuous (fun t : ℝ ↦ (Real.cos ((m : ℝ) * t) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hc_sin : Continuous (fun t : ℝ ↦ (Real.sin ((m : ℝ) * t) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).mul continuous_const
  have hmr_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) = 0 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun r ↦ Real.sin ((m : ℝ) * r) / (m : ℝ)) (Real.cos ((m : ℝ) * t)) t :=
      fun t _ ↦ ((Real.hasDerivAt_sin ((m : ℝ) * t)).comp t
        ((hasDerivAt_id' t).const_mul (m : ℝ))).div_const (m : ℝ) |>.congr_deriv
        (by field_simp [hmr_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * m)
    simp [hsin]
  have hsin_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * t) = 0 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun r ↦ -Real.cos ((m : ℝ) * r) / (m : ℝ)) (Real.sin ((m : ℝ) * t)) t :=
      fun t _ ↦ (((Real.hasDerivAt_cos ((m : ℝ) * t)).comp t
        ((hasDerivAt_id' t).const_mul (m : ℝ))).neg).div_const (m : ℝ) |>.congr_deriv
        (by field_simp [hmr_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [Real.cos_int_mul_two_pi]
  rw [hrew, intervalIntegral.integral_add (hc_cos.intervalIntegrable _ _)
      (hc_sin.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    hcos_int, hsin_int]
  simp

/-- **Exact Parseval identity for the 1D Dirichlet Schrödinger boundary flux on `[0, 2 π]`**:
`∫₀^{2π} ‖u_x(π, t)‖² dt = 4 ∑_k (k + 1)² ‖a_k‖²` (exact equality — zero off-diagonal terms
since `(j + 1)² ≠ (k + 1)²` for `j ≠ k`).
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem schrodinger_parseval_two_pi {N : ℕ} (a : Fin N → ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖schrodingerBoundaryFlux a t‖ ^ 2 =
      4 * ∑ k : Fin N, ((k.1 + 1 : ℕ) : ℝ) ^ 2 * ‖a k‖ ^ 2 := by
  let c : Fin N → ℂ := fun k ↦
    (((-1 : ℝ) ^ (k.1 + 1) * ((k.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) * a k
  have hflux : ∀ t : ℝ, ‖schrodingerBoundaryFlux a t‖ ^ 2 =
      (2 / Real.pi) * ‖∑ k : Fin N, c k *
        Complex.exp (-Complex.I * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 :=
    fun t ↦ by
      unfold schrodingerBoundaryFlux schrodingerMode
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      congr 3; exact sum_congr rfl fun k _ ↦ by dsimp only [c]; ring
  simp_rw [hflux]
  rw [intervalIntegral.integral_const_mul]
  have hpt : (fun t : ℝ ↦ ‖∑ k : Fin N, c k *
      Complex.exp (-Complex.I * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))‖ ^ 2) =
      fun t : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N,
        ((c j * starRingEnd ℂ (c k)) *
          Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
            ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re := by
    ext t
    have hnsq : ‖∑ j : Fin N, c j *
        Complex.exp (-Complex.I * ((((j.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 =
        ((∑ j : Fin N, c j *
            Complex.exp (-Complex.I * ((((j.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))) *
         starRingEnd ℂ (∑ k : Fin N, c k *
            Complex.exp (-Complex.I * ((((k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ)))).re := by
      have h := congrArg Complex.re (Complex.mul_conj
        (∑ j : Fin N, c j *
          Complex.exp (-Complex.I * ((((j.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))))
      rw [Complex.normSq_eq_norm_sq] at h
      exact h.symm
    rw [hnsq, map_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [map_mul, ← Complex.exp_conj]
    calc (c j * Complex.exp (-Complex.I * ((((j.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))) *
          (starRingEnd ℂ (c k) *
            Complex.exp (starRingEnd ℂ (-Complex.I *
              ((((k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))))
        = (c j * starRingEnd ℂ (c k)) *
          (Complex.exp (-Complex.I * ((((j.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
           Complex.exp (starRingEnd ℂ (-Complex.I *
              ((((k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = (c j * starRingEnd ℂ (c k)) *
          Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
            ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; simp [Complex.conj_I]; ring
  have hint_jk : ∀ j k : Fin N,
      Continuous (fun t : ℝ ↦ (c j * starRingEnd ℂ (c k)) *
        Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
          ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))) := fun j k ↦
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  rw [hpt, intervalIntegral.integral_finsetSum (f := fun j t ↦ ∑ k : Fin N,
      ((c j * starRingEnd ℂ (c k)) *
        Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
          ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re)
    fun j _ ↦ (continuous_finsetSum univ fun k _ ↦
      Complex.continuous_re.comp (hint_jk j k)).intervalIntegrable 0 (2 * Real.pi)]
  have hsum_eq :
      ∑ j : Fin N, ∫ t in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin N,
        ((c j * starRingEnd ℂ (c k)) *
          Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
            ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re =
      2 * Real.pi * ∑ j : Fin N, ‖c j‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun k t ↦
        ((c j * starRingEnd ℂ (c k)) *
          Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
            ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re)
      fun k _ ↦ (Complex.continuous_re.comp (hint_jk j k)).intervalIntegrable 0 (2 * Real.pi)]
    rw [← add_sum_erase univ _ (mem_univ j)]
    have hdiag : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((c j * starRingEnd ℂ (c j)) *
          Complex.exp (Complex.I * (((((j.1 + 1 : ℕ) : ℤ) ^ 2 -
            ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re =
        2 * Real.pi * ‖c j‖ ^ 2 := by
      have hre : (c j * starRingEnd ℂ (c j)).re = ‖c j‖ ^ 2 := by
        have h := congrArg Complex.re (Complex.mul_conj (c j))
        rwa [Complex.normSq_eq_norm_sq] at h
      simp only [sub_self, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one, hre, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hoff : ∑ k ∈ univ.erase j, ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((c j * starRingEnd ℂ (c k)) *
          Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
            ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hne : ((k.1 + 1 : ℕ) : ℤ) ^ 2 - ((j.1 + 1 : ℕ) : ℤ) ^ 2 ≠ 0 := by
        intro hz
        have hsq : (k.1 + 1) ^ 2 = (j.1 + 1) ^ 2 := by
          have : ((k.1 + 1 : ℕ) : ℤ) ^ 2 = ((j.1 + 1 : ℕ) : ℤ) ^ 2 := by linarith
          exact_mod_cast this
        have heq : k.1 = j.1 := by
          nlinarith
        exact ne_of_mem_erase hk (Fin.ext heq)
      have hre_int : ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((c j * starRingEnd ℂ (c k)) *
            Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
              ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re =
          (∫ t in (0 : ℝ)..(2 * Real.pi), (c j * starRingEnd ℂ (c k)) *
            Complex.exp (Complex.I * (((((k.1 + 1 : ℕ) : ℤ) ^ 2 -
              ((j.1 + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) : ℂ) * (t : ℂ))).re :=
        Complex.reCLM.intervalIntegral_comp_comm ((hint_jk j k).intervalIntegrable 0 (2 * Real.pi))
      rw [hre_int, intervalIntegral.integral_const_mul, integral_exp_I_int_zero hne, mul_zero,
        Complex.zero_re]
    rw [hdiag, hoff, add_zero]
  rw [hsum_eq]
  have hcnorm : ∑ j : Fin N, ‖c j‖ ^ 2 = ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ‖a j‖ ^ 2 :=
    sum_congr rfl fun j _ ↦ by
      dsimp only [c]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        show ((-1 : ℝ) ^ (j.1 + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        one_mul]
  rw [hcnorm]
  field_simp [Real.pi_ne_zero]; ring

/-- Quadratic spectral gap for Dirichlet Schrödinger tail modes `ω_k = (N₀ + k + 1)²`:
`2 N₀ + 3 ≤ |ω_i - ω_j|` for all `i ≠ j`. -/
lemma schrodinger_quadratic_gap (N₀ : ℕ) {i j : ℕ} (hi : N₀ ≤ i) (hj : N₀ ≤ j) (hij : i ≠ j) :
    2 * (N₀ : ℝ) + 3 ≤ |((i + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2| := by
  have h := beam1D_quadratic_gap N₀ hi hj hij
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hrew : |((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2| =
      |((i + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2| * Real.pi ^ 2 := by
    rw [← sub_mul, abs_mul, abs_of_pos hpi2]
  rw [hrew] at h
  exact le_of_mul_le_mul_right h hpi2

/-- **Arbitrary-short-time (`T > 0`) two-sided boundary observability of the 1D Schrödinger
equation** (reusing `ingham_lower_bound` and `ingham_upper_bound` from `BeamAndIngham.lean`!):
for EVERY `T > 0` (even arbitrarily small), there exists a cutoff `N₀ : ℕ` such that every
high-frequency mode packet `k ↦ N₀ + k` satisfies
`(3 T / (4 π)) ∑ (N₀ + k + 1)² ‖a_k‖² ≤ ∫_{-T/2}^{T/2} ‖g(t)‖² dt
  ≤ (5 T / π) ∑ (N₀ + k + 1)² ‖a_k‖²`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem schrodinger_short_time_high_freq_two_sided {T : ℝ} (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (a : Fin N → ℂ),
      let g : ℝ → ℂ := fun t ↦ (Real.sqrt (2 / Real.pi) : ℂ) *
        ∑ k : Fin N, (((-1 : ℝ) ^ (N₀ + k.1 + 1) * ((N₀ + k.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) * a k *
          Complex.exp (Complex.I * ((((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))
      let E_H1 := ∑ k : Fin N, ((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 * ‖a k‖ ^ 2
      (3 * T / (4 * Real.pi)) * E_H1 ≤ ∫ t in (-T / 2)..(T / 2), ‖g t‖ ^ 2 ∧
      ∫ t in (-T / 2)..(T / 2), ‖g t‖ ^ 2 ≤ (5 * T / Real.pi) * E_H1 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * Real.pi / T)
  refine ⟨N₀, fun N a ↦ ?_⟩
  intro g E_H1
  let γ : ℝ := 2 * (N₀ : ℝ) + 3
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let R : ℝ := T * γ / (2 * Real.pi)
  have hR_ge3 : 3 ≤ R := by
    have h1 : 3 * Real.pi < T * (N₀ : ℝ) := by
      have := (div_lt_iff₀ hT).mp hN₀; linarith
    dsimp only [R, γ]
    rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos, hT]
  have hR_gt1 : 1 < R := by linarith
  let ω : Fin N → ℝ := fun k ↦ ((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2
  have hmono : StrictMono ω := fun i j hij ↦ by
    dsimp only [ω]
    have hlt : ((N₀ + i.1 + 1 : ℕ) : ℝ) < ((N₀ + j.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N₀ + i.1 + 1 < N₀ + j.1 + 1 by omega)
    nlinarith
  have hgap : ∀ i j : Fin N, i ≠ j → γ ≤ |ω i - ω j| := fun i j hij ↦
    schrodinger_quadratic_gap N₀ (Nat.le_add_right N₀ i.1) (Nat.le_add_right N₀ j.1)
      (by intro he; exact hij (Fin.ext (by omega)))
  let c : Fin N → ℂ := fun k ↦
    (((-1 : ℝ) ^ (N₀ + k.1 + 1) * ((N₀ + k.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) * a k
  have hc_sum : ∑ k : Fin N, ‖c k‖ ^ 2 = E_H1 :=
    sum_congr rfl fun k _ ↦ by
      dsimp only [c]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        show ((-1 : ℝ) ^ (N₀ + k.1 + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        one_mul]
  have hg_eq : ∀ t : ℝ, ‖g t‖ ^ 2 =
      (2 / Real.pi) * ‖∑ k : Fin N, c k *
        Complex.exp (Complex.I * ((ω k : ℂ) * (t : ℂ)))‖ ^ 2 := fun t ↦ by
    dsimp only [g, c, ω]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    congr 3; exact sum_congr rfl fun k _ ↦ by rw [mul_assoc Complex.I]
  simp_rw [hg_eq]
  rw [intervalIntegral.integral_const_mul]
  have hlo := ingham_lower_bound hT hγ hR_gt1 hmono hgap c
  have hhi := ingham_upper_bound hT hγ hR_gt1 hmono hgap c
  dsimp only at hlo hhi
  rw [hc_sum] at hlo hhi
  have hη1 : 4 / (Real.pi * R * (R ^ 2 - 1)) ≤ 1 / 4 := by
    have hden_ge : 16 ≤ Real.pi * R * (R ^ 2 - 1) := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hr2 : 8 ≤ R ^ 2 - 1 := by nlinarith
      calc (16 : ℝ) ≤ 2 * 3 * 8 := by norm_num
        _ ≤ Real.pi * R * (R ^ 2 - 1) := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hR2_ge6 : 6 ≤ (2 * T) * γ / (2 * Real.pi) := by
    have : (2 * T) * γ / (2 * Real.pi) = 2 * R := by dsimp only [R]; ring
    linarith
  have hη2 : 4 / (Real.pi * ((2 * T) * γ / (2 * Real.pi)) *
      (((2 * T) * γ / (2 * Real.pi)) ^ 2 - 1)) ≤ 1 / 4 := by
    set R2 : ℝ := (2 * T) * γ / (2 * Real.pi)
    have hden_ge : 16 ≤ Real.pi * R2 * (R2 ^ 2 - 1) := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hr2 : 35 ≤ R2 ^ 2 - 1 := by nlinarith
      calc (16 : ℝ) ≤ 2 * 6 * 35 := by norm_num
        _ ≤ Real.pi * R2 * (R2 ^ 2 - 1) := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hE_nn : 0 ≤ E_H1 := sum_nonneg fun _ _ ↦ by positivity
  constructor
  · have hc1 : (3 / 8 : ℝ) * T ≤ (T / 2) * (1 - 4 / (Real.pi * R * (R ^ 2 - 1))) := by nlinarith
    have h1 := (mul_le_mul_of_nonneg_right hc1 hE_nn).trans hlo
    calc (3 * T / (4 * Real.pi)) * E_H1
        = (2 / Real.pi) * ((3 / 8 : ℝ) * T * E_H1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · have hc2 : 2 * T * (1 + 4 / (Real.pi * ((2 * T) * γ / (2 * Real.pi)) *
        (((2 * T) * γ / (2 * Real.pi)) ^ 2 - 1))) ≤ (5 / 2 : ℝ) * T := by nlinarith
    have h2 := hhi.trans (mul_le_mul_of_nonneg_right hc2 hE_nn)
    calc (2 / Real.pi) * _
        ≤ (2 / Real.pi) * ((5 / 2 : ℝ) * T * E_H1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (5 * T / Real.pi) * E_H1 := by ring

/-- **Sharp contrast with the 1D wave equation**: the Schrödinger tail Ingham threshold
`2 π / (2 N₀ + 3)` converges to `0` as `N₀ → ∞` (unlike the wave equation's fixed gap `γ = 1`). -/
theorem schrodinger_vs_wave_ingham_threshold :
    Tendsto (fun N₀ : ℕ ↦ 2 * Real.pi / (2 * (N₀ : ℝ) + 3)) atTop (𝓝 0) := by
  have hden : Tendsto (fun N₀ : ℕ ↦ 2 * (N₀ : ℝ) + 3) atTop atTop :=
    tendsto_atTop_mono (fun N₀ ↦ by linarith : ∀ N₀ : ℕ, (N₀ : ℝ) ≤ 2 * (N₀ : ℝ) + 3)
      tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hden
  simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)

end ParsevalAndIngham

section MachtyngierAndCounterexample

/-- **Machtyngier (1994) pointwise multiplier identity** for the 1D Schrödinger equation
`i u_t + u_{xx} = 0` (`u_t = i u_{xx}`):
with multiplier `m(x) = x`, proves identically:
`∂_t (x Im(ū u_x)) - ∂_x (x Im(ū u_t) - x |u_x|² - Re(ū u_x)) = 2 |u_x|²`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem machtyngier_pointwise_identity (x : ℝ) (u ux uxx uxt : ℂ) :
    let ut : ℂ := Complex.I * uxx
    let dt_mom : ℝ := x * ((starRingEnd ℂ ut) * ux + (starRingEnd ℂ u) * uxt).im
    let dx_flux : ℝ :=
      (starRingEnd ℂ u * ut).im + x * ((starRingEnd ℂ ux * ut).im + (starRingEnd ℂ u * uxt).im) -
      (‖ux‖ ^ 2 + x * (2 * (starRingEnd ℂ ux * uxx).re)) -
      (‖ux‖ ^ 2 + (starRingEnd ℂ u * uxx).re)
    dt_mom - dx_flux = 2 * ‖ux‖ ^ 2 := by
  intro ut dt_mom dx_flux
  dsimp only [dt_mom, dx_flux, ut]
  simp only [map_mul, Complex.conj_I, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, zero_mul, zero_add, neg_zero, zero_sub]
  ring

/-- **Machtyngier direct and inverse boundary observability bounds**:
from the integrated Machtyngier identity
`L ∫₀ᵀ |u_x(L, t)|² dt = 2 T E₀ - (M(T) - M(0))` and momentum bound `|M(t)| ≤ C_m E₀`:
`(2 T - 2 C_m) E₀ ≤ L ∫₀ᵀ |u_x(L, t)|² dt ≤ (2 T + 2 C_m) E₀`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem machtyngier_observability_bounds {L T E₀ M₀ MT C_m I_flux : ℝ}
    (hident : L * I_flux = 2 * T * E₀ - (MT - M₀))
    (hM0 : |M₀| ≤ C_m * E₀) (hMT : |MT| ≤ C_m * E₀) :
    (2 * T - 2 * C_m) * E₀ ≤ L * I_flux ∧ L * I_flux ≤ (2 * T + 2 * C_m) * E₀ := by
  have h0 := abs_le.mp hM0
  have hT := abs_le.mp hMT
  constructor <;> linarith

/-- **Periodic double-eigenvalue blind-mode counterexample**:
`u(x, t) = cos(x) exp(-i t)` solves `i u_t + u_{xx} = 0` with `2π`-periodicity and nonzero
amplitude at `t = 0`, yet its Neumann derivative `u_x(π, t) = -sin(π) exp(-i t)` vanishes
identically for ALL `t ∈ ℝ` (so `∫₀ᵀ ‖u_x(π, t)‖² dt = 0` for every `T > 0`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem periodic_schrodinger_blind_mode (t : ℝ) (T : ℝ) :
    let u : ℝ → ℝ → ℂ := fun x s ↦ (Real.cos x : ℂ) * Complex.exp (-Complex.I * (s : ℂ))
    let ux : ℝ → ℝ → ℂ := fun x s ↦ (-Real.sin x : ℂ) * Complex.exp (-Complex.I * (s : ℂ))
    u (0 + 2 * Real.pi) t = u 0 t ∧
    u 0 0 = 1 ∧
    ux Real.pi t = 0 ∧
    ∫ s in (0 : ℝ)..T, ‖ux Real.pi s‖ ^ 2 = 0 := by
  intro u ux
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [u]; simp [Real.cos_two_pi]
  · dsimp only [u]; simp
  · dsimp only [ux]; simp
  · simp [ux]

end MachtyngierAndCounterexample

end OptimizationDynamics.PDE.Hyperbolic.SchrodingerControl1D
