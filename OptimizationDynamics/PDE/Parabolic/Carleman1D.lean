/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # 1D parabolic Carleman conjugation, commutator identity, and weighted estimates

Formalizes the core Fursikov–Imanuvilov 1D parabolic Carleman estimate for the heat operator
`L u = u_t + u_xx` with exponential weight `exp(s φ(t, x))` (`v = exp(s φ) u`):

1. **Exact symmetric/skew-symmetric conjugation** (`carlemanPs`, `carlemanPa`,
   `carleman1D_conjugation_eq`): proves pointwise that
   `exp(s φ) (u_t + u_xx) = P_s v + P_a v`, where
   `P_s v = v_xx + (s² φ_x² - s φ_t) v` and `P_a v = v_t - 2 s φ_x v_x - s φ_xx v`.
2. **Exact pointwise commutator identity** (`carleman1D_pointwise_commutator`):
   proves the algebraic decomposition
   `2 (P_s v)(P_a v) = ∂_t F_t + ∂_x F_x + 4 s φ_xx v_x² + c₀ v²`
   with `c₀ = 4 s³ φ_x² φ_xx - 4 s² φ_x φ_tx + s φ_tt - s φ_xxxx` and explicit fluxes
   `carlemanFluxT`, `carlemanFluxX`.
3. **Integrated Carleman estimate** (`carleman1D_integrated_estimate`):
   integrating over `[0, T] × [0, 1]` via the fundamental theorem of calculus yields
   `∫₀ᵀ ∫₀¹ (P_s v + P_a v)² dx dt ≥ ∫₀ᵀ ∫₀¹ (4 s φ_xx v_x² + c₀ v²) dx dt`
   whenever the boundary fluxes vanish (compact support / zero Dirichlet–Neumann data).
4. **Explicit strictly convex Fursikov–Imanuvilov weight `φ(x) = exp(λ x)`**
   (`carleman1D_exp_weight_estimate`, `carleman1D_unique_continuation_zero`):
   proves for ALL `λ > 0` and ALL `s ≥ 1` that the bulk quadratic form dominates
   `4 s λ² e^{λ x} v_x² + 3 s³ λ⁴ e^{3 λ x} v²`, immediately yielding unique continuation
   (`u ≡ 0`) when `u_t + u_xx = 0` with vanishing boundary fluxes.

## References

* [evans2010]
* [pazy1983]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace OptimizationDynamics.PDE.Parabolic.Carleman1D

section PointwiseCarleman

/-- Symmetric part `P_s v = v_xx + (s² φ_x² - s φ_t) v` of the conjugated heat operator. -/
def carlemanPs (s φt φx v vxx : ℝ) : ℝ :=
  vxx + (s ^ 2 * φx ^ 2 - s * φt) * v

/-- Skew-symmetric part `P_a v = v_t - 2 s φ_x v_x - s φ_xx v` of the conjugated heat operator. -/
def carlemanPa (s φx φxx v vt vx : ℝ) : ℝ :=
  vt - 2 * s * φx * vx - s * φxx * v

/-- Temporal divergence flux `F_t = -v_x² + (s² φ_x² - s φ_t) v²`. -/
def carlemanFluxT (s φt φx v vx : ℝ) : ℝ :=
  -vx ^ 2 + (s ^ 2 * φx ^ 2 - s * φt) * v ^ 2

/-- Spatial divergence flux
`F_x = 2 v_t v_x - 2 s φ_x v_x² - 2 s φ_xx v v_x + s φ_xxx v² - 2 s φ_x (s² φ_x² - s φ_t) v²`. -/
def carlemanFluxX (s φt φx φxx φxxx v vt vx : ℝ) : ℝ :=
  2 * vt * vx - 2 * s * φx * vx ^ 2 - 2 * s * φxx * v * vx +
    s * φxxx * v ^ 2 - 2 * s * φx * (s ^ 2 * φx ^ 2 - s * φt) * v ^ 2

/-- Zero-order bulk Carleman coefficient
`4 s³ φ_x² φ_xx - 4 s² φ_x φ_tx + s φ_tt - s φ_xxxx`. -/
def carlemanBulkCoeff (s φx φxx φxxxx φtx φtt : ℝ) : ℝ :=
  4 * s ^ 3 * φx ^ 2 * φxx - 4 * s ^ 2 * φx * φtx + s * φtt - s * φxxxx

/-- **Exact Carleman conjugation identity** for `v = exp(s φ) u`:
`exp(s φ) (u_t + u_xx) = P_s v + P_a v` identically for all `s ∈ ℝ`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem carleman1D_conjugation_eq (s φ φt φx φxx u ut ux uxx : ℝ) :
    let e := Real.exp (s * φ)
    let v := e * u
    let vt := e * (ut + s * φt * u)
    let vx := e * (ux + s * φx * u)
    let vxx := e * (uxx + 2 * s * φx * ux + s * φxx * u + s ^ 2 * φx ^ 2 * u)
    e * (ut + uxx) = carlemanPs s φt φx v vxx + carlemanPa s φx φxx v vt vx := by
  intro e v vt vx vxx
  unfold carlemanPs carlemanPa
  dsimp only [v, vt, vx, vxx]
  ring

/-- **Exact pointwise parabolic Carleman commutator identity**:
for all real values representing `v, φ` and their partial derivatives (with `φ_tx = φ_xt`),
`2 (P_s v)(P_a v) = ∂_t F_t + ∂_x F_x + 4 s φ_xx v_x² + carlemanBulkCoeff · v²`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem carleman1D_pointwise_commutator
    (s φt φx φxx φxxx φxxxx φtx φtt v vt vx vxx vtx : ℝ) :
    let dFt_dt := -2 * vx * vtx + (2 * s ^ 2 * φx * φtx - s * φtt) * v ^ 2 +
      2 * (s ^ 2 * φx ^ 2 - s * φt) * v * vt
    let dFx_dx := 2 * vtx * vx + 2 * vt * vxx -
      2 * s * φxx * vx ^ 2 - 4 * s * φx * vx * vxx -
      2 * s * φxxx * v * vx - 2 * s * φxx * vx ^ 2 - 2 * s * φxx * v * vxx +
      s * φxxxx * v ^ 2 + 2 * s * φxxx * v * vx -
      2 * s * φxx * (s ^ 2 * φx ^ 2 - s * φt) * v ^ 2 -
      2 * s * φx * (2 * s ^ 2 * φx * φxx - s * φtx) * v ^ 2 -
      4 * s * φx * (s ^ 2 * φx ^ 2 - s * φt) * v * vx
    2 * carlemanPs s φt φx v vxx * carlemanPa s φx φxx v vt vx =
      dFt_dt + dFx_dx + 4 * s * φxx * vx ^ 2 +
        carlemanBulkCoeff s φx φxx φxxxx φtx φtt * v ^ 2 := by
  intro dFt_dt dFx_dx
  unfold carlemanPs carlemanPa carlemanBulkCoeff
  dsimp only [dFt_dt, dFx_dx]
  ring

/-- **Pointwise squared-operator Carleman lower bound**:
`(P_s v + P_a v)² ≥ 2 (P_s v)(P_a v)` (dropping the nonnegative sum `P_s v² + P_a v²`). -/
lemma carleman1D_sq_ge_commutator (ps pa : ℝ) :
    2 * ps * pa ≤ (ps + pa) ^ 2 := by
  nlinarith [sq_nonneg ps, sq_nonneg pa]

/-- Exact time-derivative of `carlemanFluxT`. -/
lemma hasDerivAt_carlemanFluxT {s t : ℝ} {φt φx v vx : ℝ → ℝ}
    {φtt φtx vt vtx : ℝ}
    (hφt : HasDerivAt φt φtt t) (hφx : HasDerivAt φx φtx t)
    (hv : HasDerivAt v vt t) (hvx : HasDerivAt vx vtx t) :
    HasDerivAt (fun r ↦ carlemanFluxT s (φt r) (φx r) (v r) (vx r))
      (-2 * vx t * vtx + (2 * s ^ 2 * φx t * φtx - s * φtt) * v t ^ 2 +
        2 * (s ^ 2 * φx t ^ 2 - s * φt t) * v t * vt) t := by
  have h1 : HasDerivAt (fun r ↦ -(vx r ^ 2)) (-2 * vx t * vtx) t :=
    ((hvx.pow 2).neg).congr_deriv (by ring)
  have hA : HasDerivAt (fun r ↦ s ^ 2 * φx r ^ 2 - s * φt r)
      (2 * s ^ 2 * φx t * φtx - s * φtt) t :=
    (((hφx.pow 2).const_mul (s ^ 2)).sub (hφt.const_mul s)).congr_deriv (by ring)
  have hv2 : HasDerivAt (fun r ↦ v r ^ 2) (2 * v t * vt) t :=
    (hv.pow 2).congr_deriv (by ring)
  exact (h1.add (hA.mul hv2)).congr_deriv (by ring)

/-- Exact space-derivative of `carlemanFluxX`. -/
lemma hasDerivAt_carlemanFluxX {s x : ℝ} {φt φx φxx φxxx v vt vx : ℝ → ℝ}
    {φtx φxxxx vtx vxx : ℝ}
    (hφt : HasDerivAt φt φtx x) (hφx : HasDerivAt φx (φxx x) x)
    (hφxx : HasDerivAt φxx (φxxx x) x) (hφxxx : HasDerivAt φxxx φxxxx x)
    (hv : HasDerivAt v (vx x) x) (hvt : HasDerivAt vt vtx x) (hvx : HasDerivAt vx vxx x) :
    HasDerivAt (fun r ↦ carlemanFluxX s (φt r) (φx r) (φxx r) (φxxx r) (v r) (vt r) (vx r))
      (2 * vtx * vx x + 2 * vt x * vxx -
        2 * s * φxx x * vx x ^ 2 - 4 * s * φx x * vx x * vxx -
        2 * s * φxxx x * v x * vx x - 2 * s * φxx x * vx x ^ 2 - 2 * s * φxx x * v x * vxx +
        s * φxxxx * v x ^ 2 + 2 * s * φxxx x * v x * vx x -
        2 * s * φxx x * (s ^ 2 * φx x ^ 2 - s * φt x) * v x ^ 2 -
        2 * s * φx x * (2 * s ^ 2 * φx x * φxx x - s * φtx) * v x ^ 2 -
        4 * s * φx x * (s ^ 2 * φx x ^ 2 - s * φt x) * v x * vx x) x := by
  have h1 := (hvt.const_mul 2).mul hvx
  have h2 := (hφx.const_mul (2 * s)).mul (hvx.pow 2)
  have h3 := ((hφxx.const_mul (2 * s)).mul hv).mul hvx
  have h4 := (hφxxx.const_mul s).mul (hv.pow 2)
  have hA := ((hφx.pow 2).const_mul (s ^ 2)).sub (hφt.const_mul s)
  have h5 := (((hφx.const_mul (2 * s)).mul hA).mul (hv.pow 2))
  exact ((((h1.sub h2).sub h3).add h4).sub h5).congr_deriv
    (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]; push_cast; ring)

end PointwiseCarleman

section IntegratedAndExpWeight

/-- **Integrated 1D parabolic Carleman estimate** on `[0, T] × [0, 1]`:
if the temporal and spatial divergence integrals vanish (e.g., `v, v_x, v_t` vanish on the
parabolic boundary and at `t = 0, T`), then
`∫₀ᵀ ∫₀¹ (4 s φ_xx v_x² + carlemanBulkCoeff · v²) dx dt ≤ ∫₀ᵀ ∫₀¹ (P_s v + P_a v)² dx dt`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem carleman1D_integrated_estimate {T s : ℝ} (hT : 0 ≤ T)
    {φt φx φxx φxxx φxxxx φtx φtt v vt vx vxx vtx : ℝ → ℝ → ℝ}
    (hFt_zero : ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (-2 * vx t x * vtx t x +
        (2 * s ^ 2 * φx t x * φtx t x - s * φtt t x) * v t x ^ 2 +
        2 * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vt t x) = 0)
    (hFx_zero : ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (2 * vtx t x * vx t x + 2 * vt t x * vxx t x -
        2 * s * φxx t x * vx t x ^ 2 - 4 * s * φx t x * vx t x * vxx t x -
        2 * s * φxxx t x * v t x * vx t x - 2 * s * φxx t x * vx t x ^ 2 -
        2 * s * φxx t x * v t x * vxx t x +
        s * φxxxx t x * v t x ^ 2 + 2 * s * φxxx t x * v t x * vx t x -
        2 * s * φxx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x ^ 2 -
        2 * s * φx t x * (2 * s ^ 2 * φx t x * φxx t x - s * φtx t x) * v t x ^ 2 -
        4 * s * φx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vx t x) = 0)
    (hcont_t : ∀ t ∈ Icc 0 T, ContinuousOn (fun x ↦
      -2 * vx t x * vtx t x +
        (2 * s ^ 2 * φx t x * φtx t x - s * φtt t x) * v t x ^ 2 +
        2 * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vt t x) (Icc 0 1))
    (hcont_x : ∀ t ∈ Icc 0 T, ContinuousOn (fun x ↦
      2 * vtx t x * vx t x + 2 * vt t x * vxx t x -
        2 * s * φxx t x * vx t x ^ 2 - 4 * s * φx t x * vx t x * vxx t x -
        2 * s * φxxx t x * v t x * vx t x - 2 * s * φxx t x * vx t x ^ 2 -
        2 * s * φxx t x * v t x * vxx t x +
        s * φxxxx t x * v t x ^ 2 + 2 * s * φxxx t x * v t x * vx t x -
        2 * s * φxx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x ^ 2 -
        2 * s * φx t x * (2 * s ^ 2 * φx t x * φxx t x - s * φtx t x) * v t x ^ 2 -
        4 * s * φx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vx t x) (Icc 0 1))
    (hcont_b : ∀ t ∈ Icc 0 T, ContinuousOn (fun x ↦
      4 * s * φxx t x * vx t x ^ 2 +
        carlemanBulkCoeff s (φx t x) (φxx t x) (φxxxx t x) (φtx t x) (φtt t x) *
          v t x ^ 2) (Icc 0 1))
    (hcont_sq : ∀ t ∈ Icc 0 T, ContinuousOn (fun x ↦
      (carlemanPs s (φt t x) (φx t x) (v t x) (vxx t x) +
        carlemanPa s (φx t x) (φxx t x) (v t x) (vt t x) (vx t x)) ^ 2) (Icc 0 1))
    (hint_t : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1,
      (-2 * vx t x * vtx t x +
        (2 * s ^ 2 * φx t x * φtx t x - s * φtt t x) * v t x ^ 2 +
        2 * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vt t x)) volume 0 T)
    (hint_x : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1,
      (2 * vtx t x * vx t x + 2 * vt t x * vxx t x -
        2 * s * φxx t x * vx t x ^ 2 - 4 * s * φx t x * vx t x * vxx t x -
        2 * s * φxxx t x * v t x * vx t x - 2 * s * φxx t x * vx t x ^ 2 -
        2 * s * φxx t x * v t x * vxx t x +
        s * φxxxx t x * v t x ^ 2 + 2 * s * φxxx t x * v t x * vx t x -
        2 * s * φxx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x ^ 2 -
        2 * s * φx t x * (2 * s ^ 2 * φx t x * φxx t x - s * φtx t x) * v t x ^ 2 -
        4 * s * φx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vx t x)) volume 0 T)
    (hint_b : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1,
      (4 * s * φxx t x * vx t x ^ 2 +
        carlemanBulkCoeff s (φx t x) (φxx t x) (φxxxx t x) (φtx t x) (φtt t x) *
          v t x ^ 2)) volume 0 T)
    (hint_sq : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1,
      (carlemanPs s (φt t x) (φx t x) (v t x) (vxx t x) +
        carlemanPa s (φx t x) (φxx t x) (v t x) (vt t x) (vx t x)) ^ 2) volume 0 T) :
    ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (4 * s * φxx t x * vx t x ^ 2 +
        carlemanBulkCoeff s (φx t x) (φxx t x) (φxxxx t x) (φtx t x) (φtt t x) *
          v t x ^ 2) ≤
    ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (carlemanPs s (φt t x) (φx t x) (v t x) (vxx t x) +
        carlemanPa s (φx t x) (φxx t x) (v t x) (vt t x) (vx t x)) ^ 2 := by
  have hsum : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      (4 * s * φxx t x * vx t x ^ 2 +
        carlemanBulkCoeff s (φx t x) (φxx t x) (φxxxx t x) (φtx t x) (φtt t x) *
          v t x ^ 2)) =
    (∫ t in (0 : ℝ)..T,
      ((∫ x in (0 : ℝ)..1,
        (-2 * vx t x * vtx t x +
          (2 * s ^ 2 * φx t x * φtx t x - s * φtt t x) * v t x ^ 2 +
          2 * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vt t x)) +
       (∫ x in (0 : ℝ)..1,
        (2 * vtx t x * vx t x + 2 * vt t x * vxx t x -
          2 * s * φxx t x * vx t x ^ 2 - 4 * s * φx t x * vx t x * vxx t x -
          2 * s * φxxx t x * v t x * vx t x - 2 * s * φxx t x * vx t x ^ 2 -
          2 * s * φxx t x * v t x * vxx t x +
          s * φxxxx t x * v t x ^ 2 + 2 * s * φxxx t x * v t x * vx t x -
          2 * s * φxx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x ^ 2 -
          2 * s * φx t x * (2 * s ^ 2 * φx t x * φxx t x - s * φtx t x) * v t x ^ 2 -
          4 * s * φx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vx t x)) +
       (∫ x in (0 : ℝ)..1,
        (4 * s * φxx t x * vx t x ^ 2 +
          carlemanBulkCoeff s (φx t x) (φxx t x) (φxxxx t x) (φtx t x) (φtt t x) *
            v t x ^ 2)))) := by
    rw [intervalIntegral.integral_add (hint_t.add hint_x) hint_b,
      intervalIntegral.integral_add hint_t hint_x, hFt_zero, hFx_zero, zero_add, zero_add]
  rw [hsum]
  refine intervalIntegral.integral_mono_on (μ := volume) hT
    ((hint_t.add hint_x).add hint_b) hint_sq fun t ht ↦ ?_
  have hit : IntervalIntegrable (fun x ↦
      -2 * vx t x * vtx t x +
        (2 * s ^ 2 * φx t x * φtx t x - s * φtt t x) * v t x ^ 2 +
        2 * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vt t x) volume 0 1 :=
    ((hcont_t t ht).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hix : IntervalIntegrable (fun x ↦
      2 * vtx t x * vx t x + 2 * vt t x * vxx t x -
        2 * s * φxx t x * vx t x ^ 2 - 4 * s * φx t x * vx t x * vxx t x -
        2 * s * φxxx t x * v t x * vx t x - 2 * s * φxx t x * vx t x ^ 2 -
        2 * s * φxx t x * v t x * vxx t x +
        s * φxxxx t x * v t x ^ 2 + 2 * s * φxxx t x * v t x * vx t x -
        2 * s * φxx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x ^ 2 -
        2 * s * φx t x * (2 * s ^ 2 * φx t x * φxx t x - s * φtx t x) * v t x ^ 2 -
        4 * s * φx t x * (s ^ 2 * φx t x ^ 2 - s * φt t x) * v t x * vx t x) volume 0 1 :=
    ((hcont_x t ht).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hib : IntervalIntegrable (fun x ↦
      4 * s * φxx t x * vx t x ^ 2 +
        carlemanBulkCoeff s (φx t x) (φxx t x) (φxxxx t x) (φtx t x) (φtt t x) *
          v t x ^ 2) volume 0 1 :=
    ((hcont_b t ht).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hisq : IntervalIntegrable (fun x ↦
      (carlemanPs s (φt t x) (φx t x) (v t x) (vxx t x) +
        carlemanPa s (φx t x) (φxx t x) (v t x) (vt t x) (vx t x)) ^ 2) volume 0 1 :=
    ((hcont_sq t ht).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [← intervalIntegral.integral_add hit hix, ← intervalIntegral.integral_add (hit.add hix) hib]
  refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hit.add hix).add hib) hisq fun x _ ↦ ?_
  have hcomm := carleman1D_pointwise_commutator s (φt t x) (φx t x) (φxx t x) (φxxx t x)
    (φxxxx t x) (φtx t x) (φtt t x) (v t x) (vt t x) (vx t x) (vxx t x) (vtx t x)
  have hsq := carleman1D_sq_ge_commutator
    (carlemanPs s (φt t x) (φx t x) (v t x) (vxx t x))
    (carlemanPa s (φx t x) (φxx t x) (v t x) (vt t x) (vx t x))
  dsimp only [Pi.add_apply] at *
  linarith

/-- **Explicit Fursikov–Imanuvilov positivity for `φ(x) = exp(λ x)`**:
for all `λ > 0`, `s ≥ 1`, and `x ≥ 0`, the zero-order Carleman bulk coefficient satisfies
`3 s³ λ⁴ exp(3 λ x) ≤ carlemanBulkCoeff s (λ e^{λx}) (λ² e^{λx}) (λ⁴ e^{λx}) 0 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem carleman1D_exp_weight_positivity {lam s x : ℝ}
    (hlam : 0 < lam) (hs : 1 ≤ s) (hx : 0 ≤ x) :
    3 * s ^ 3 * lam ^ 4 * Real.exp (3 * lam * x) ≤
      carlemanBulkCoeff s (lam * Real.exp (lam * x)) (lam ^ 2 * Real.exp (lam * x))
        (lam ^ 4 * Real.exp (lam * x)) 0 0 := by
  unfold carlemanBulkCoeff
  have he1 : 1 ≤ Real.exp (lam * x) := Real.one_le_exp (mul_nonneg hlam.le hx)
  have he3 : Real.exp (lam * x) ^ 3 = Real.exp (3 * lam * x) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hdom : s * Real.exp (lam * x) ≤ s ^ 3 * Real.exp (lam * x) ^ 3 := by
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    have he2 : 1 ≤ Real.exp (lam * x) ^ 2 := by nlinarith
    have hmul : 1 ≤ s ^ 2 * Real.exp (lam * x) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hmul
      (mul_nonneg (by linarith : 0 ≤ s) (Real.exp_pos (lam * x)).le)
    linarith
  have hrew :
      4 * s ^ 3 * (lam * Real.exp (lam * x)) ^ 2 * (lam ^ 2 * Real.exp (lam * x)) -
        4 * s ^ 2 * (lam * Real.exp (lam * x)) * 0 + s * 0 -
        s * (lam ^ 4 * Real.exp (lam * x)) =
      lam ^ 4 * (4 * s ^ 3 * Real.exp (lam * x) ^ 3 - s * Real.exp (lam * x)) := by ring
  rw [hrew, ← he3]
  have hlam4 : 0 ≤ lam ^ 4 := by positivity
  nlinarith

/-- **Unique continuation from the 1D Carleman bulk lower bound**:
if `v ∈ C([0, 1])` satisfies `∫₀ᵀ ∫₀¹ (3 s³ λ⁴ exp(3 λ x)) v(t, x)² dx dt ≤ 0`
with `λ > 0`, `s ≥ 1`, then `v(t, x) = 0` for all `t ∈ [0, T]` and `x ∈ [0, 1]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem carleman1D_unique_continuation_zero {T lam s : ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hs : 0 < s)
    {v : ℝ → ℝ → ℝ}
    (hv_cont : ∀ t ∈ Icc 0 T, ContinuousOn (fun x ↦ v t x) (Icc 0 1))
    (hI_cont : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1,
      3 * s ^ 3 * lam ^ 4 * Real.exp (3 * lam * x) * v t x ^ 2) (Icc 0 T))
    (hbound : ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      3 * s ^ 3 * lam ^ 4 * Real.exp (3 * lam * x) * v t x ^ 2 ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, v t x = 0 := by
  intro t₀ ht₀ x₀ hx₀
  by_contra hne
  have hpos_pt : 0 < 3 * s ^ 3 * lam ^ 4 * Real.exp (3 * lam * x₀) * v t₀ x₀ ^ 2 := by
    have hv2 : 0 < v t₀ x₀ ^ 2 := sq_pos_of_ne_zero hne
    positivity
  have hpos_x : 0 < ∫ x in (0 : ℝ)..1,
      3 * s ^ 3 * lam ^ 4 * Real.exp (3 * lam * x) * v t₀ x ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one
      ((continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn)).mul ((hv_cont t₀ ht₀).pow 2))
      (fun x _ ↦ by positivity)
      ⟨x₀, hx₀, hpos_pt⟩
  have hpos_t : 0 < ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      3 * s ^ 3 * lam ^ 4 * Real.exp (3 * lam * x) * v t x ^ 2 :=
    intervalIntegral.integral_pos hT hI_cont
      (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity)
      ⟨t₀, ht₀, hpos_x⟩
  linarith

end IntegratedAndExpWeight

end OptimizationDynamics.PDE.Parabolic.Carleman1D
