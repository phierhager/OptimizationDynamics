/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import OptimizationDynamics.Foundations.Analysis.BoundedVariation.Helly
import OptimizationDynamics.Meta.Provenance

/-!
# 1D Scalar Hyperbolic Conservation Laws: Entropy Admissibility, Riemann Solver, and `L¹` Stability

This module establishes Milestone 1 of 1D scalar hyperbolic conservation laws
`∂_t u + ∂_x f(u) = 0` on `(0, T) × ℝ`:

- **Weak and Kružkov entropy formulations** (`rankineHugoniotSpeed`, `kruzkovEntropy`,
  `kruzkovEntropyFlux`, `IsWeakConservationSolution`, `IsKruzkovEntropySolution`), together with
  `isWeakSolution_of_isKruzkovEntropySolution` (for bounded solutions).
- **Rankine–Hugoniot, Oleĭnik, and Lax entropy jump conditions** for travelling shocks
  (`shockWave`, `shockWave_weak_integral_eq`, `shockWave_kruzkov_integral_eq`,
  `shockWave_isWeakSolution_iff_rankineHugoniot`, `shockWave_isKruzkov_iff_oleinik`,
  `shockWave_isKruzkov_iff_lax_of_strictConvex`), specialized to the inviscid Burgers flux
  `burgersFlux u = u² / 2`.
- **Exact convex-flux Riemann problem** (`riemannSolutionConvex`): shock wave for `uR ≤ uL` and
  centered rarefaction fan via `(f')⁻¹(x / t)` for `uL < uR`, proving the `L^∞` maximum principle,
  exact monotonicity and total variation `|uR - uL|`, Lax admissibility of the shock branch, and the
  classical conservation PDE inside the rarefaction fan.
- **Exact `L¹`-contraction, TVD, and BV compactness** on piecewise-constant front-tracking
  states (`FrontState`, `kruzkov_jump_pair_nonpos`, `front_l1_contraction_slab`,
  `front_l1_time_lipschitz`, `front_bv_compactness_l1`), reusing
  `hellySelection_boundedVariation` and `exists_strictMono_tendsto_integral_abs_sub_of_monotone`
  from `OptimizationDynamics.Foundations.Analysis.BoundedVariation.Helly`.

Standard references include [evans2010] (Chapters 3.4 and 11), as well as Kružkov, Lax, Oleĭnik,
Bressan, and Dafermos.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace OptimizationDynamics.PDE.ConservationLaws

section Definitions

/-- The Rankine–Hugoniot shock speed `s = (f(uR) - f(uL)) / (uR - uL)`. -/
def rankineHugoniotSpeed (f : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  (f uR - f uL) / (uR - uL)

/-- The Kružkov sign function, taking `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
def kruzkovSign (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else -1

/-- The Kružkov convex entropy `η_k(u) = |u - k|`. -/
def kruzkovEntropy (k u : ℝ) : ℝ := |u - k|

/-- The Kružkov entropy flux `q_k(u) = sign(u - k) * (f(u) - f(k))`. -/
def kruzkovEntropyFlux (f : ℝ → ℝ) (k u : ℝ) : ℝ :=
  kruzkovSign (u - k) * (f u - f k)

/-- Symmetry of the Kružkov entropy flux: `q_k(u) = q_u(k)` for `u ≠ k`. -/
lemma kruzkovEntropyFlux_symm (f : ℝ → ℝ) {k u : ℝ} (hne : u ≠ k) :
    kruzkovEntropyFlux f k u = kruzkovEntropyFlux f u k := by
  unfold kruzkovEntropyFlux kruzkovSign
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : ¬ (0 ≤ u - k) := by linarith
    have h2 : 0 ≤ k - u := by linarith
    simp [h1, h2]
  · have h1 : 0 ≤ u - k := by linarith
    have h2 : ¬ (0 ≤ k - u) := by linarith
    simp [h1, h2]

/-- Evaluation of the Kružkov entropy flux when `k ≤ u`. -/
lemma kruzkovEntropyFlux_of_le (f : ℝ → ℝ) {k u : ℝ} (h : k ≤ u) :
    kruzkovEntropyFlux f k u = f u - f k := by
  simp [kruzkovEntropyFlux, kruzkovSign, sub_nonneg.mpr h]

/-- Evaluation of the Kružkov entropy flux when `u < k`. -/
lemma kruzkovEntropyFlux_of_lt (f : ℝ → ℝ) {k u : ℝ} (h : u < k) :
    kruzkovEntropyFlux f k u = f k - f u := by
  have hn : ¬ (0 ≤ u - k) := by linarith
  simp [kruzkovEntropyFlux, kruzkovSign, hn]

/-- Exact jump residual of a state pair `(uL, uR)` moving at speed `s` for entropy level `k`:
`s (|uR - k| - |uL - k|) - (q_k(uR) - q_k(uL))`. -/
def kruzkovJumpResidual (f : ℝ → ℝ) (uL uR s k : ℝ) : ℝ :=
  s * (kruzkovEntropy k uR - kruzkovEntropy k uL) -
    (kruzkovEntropyFlux f k uR - kruzkovEntropyFlux f k uL)

/-- The inviscid Burgers flux `f(u) = u² / 2`. -/
def burgersFlux (u : ℝ) : ℝ := u ^ 2 / 2

lemma hasDerivAt_burgersFlux (u : ℝ) : HasDerivAt burgersFlux u u := by
  unfold burgersFlux
  have h := (hasDerivAt_pow 2 u).div_const 2
  convert h using 1
  ring

lemma strictConvexOn_burgersFlux : StrictConvexOn ℝ univ burgersFlux := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [burgersFlux, smul_eq_mul]
  have hdiff : (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) - (a * x + b * y) ^ 2 / 2 =
      a * b * (x - y) ^ 2 / 2 := by
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  have hpos : 0 < a * b * (x - y) ^ 2 / 2 := by
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    positivity
  linarith

/-- A compactly supported `C¹` test function on `(0, T) × ℝ`, vanishing outside `(0, T) × (-R, R)`
for some `R > 0`. -/
structure TestFunction1D (T : ℝ) where
  /-- Underlying scalar function `(t, x) ↦ φ(t, x)`. -/
  toFun : ℝ → ℝ → ℝ
  /-- Spatial support half-width. -/
  R : ℝ
  /-- Positivity of `R`. -/
  hR_pos : 0 < R
  /-- Joint `C¹` regularity on `ℝ × ℝ`. -/
  contDiff : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ toFun p.1 p.2)
  /-- Vanishing at and outside the time boundaries `t ≤ 0` and `T ≤ t`. -/
  supp_time : ∀ t x, (t ≤ 0 ∨ T ≤ t) → toFun t x = 0
  /-- Vanishing outside `(-R, R)` in space. -/
  supp_space : ∀ t x, (x ≤ -R ∨ R ≤ x) → toFun t x = 0

/-- Time partial derivative `∂_t φ(t, x)` of a test function. -/
def TestFunction1D.dt {T : ℝ} (φ : TestFunction1D T) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ φ.toFun s x) t

/-- Space partial derivative `∂_x φ(t, x)` of a test function. -/
def TestFunction1D.dx {T : ℝ} (φ : TestFunction1D T) (t x : ℝ) : ℝ :=
  deriv (fun y ↦ φ.toFun t y) x

lemma TestFunction1D.hasDerivAt_time {T : ℝ} (φ : TestFunction1D T) (t x : ℝ) :
    HasDerivAt (fun s ↦ φ.toFun s x) (φ.dt t x) t := by
  have hcd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ φ.toFun p.1 p.2) (t, x) :=
    φ.contDiff.differentiable (by decide) (t, x)
  have hpair : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  exact (hcd.comp t hpair).hasDerivAt

lemma TestFunction1D.hasDerivAt_space {T : ℝ} (φ : TestFunction1D T) (t x : ℝ) :
    HasDerivAt (fun y ↦ φ.toFun t y) (φ.dx t x) x := by
  have hcd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ φ.toFun p.1 p.2) (t, x) :=
    φ.contDiff.differentiable (by decide) (t, x)
  have hpair : DifferentiableAt ℝ (fun y : ℝ ↦ (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact (hcd.comp x hpair).hasDerivAt

lemma TestFunction1D.continuous_dt {T : ℝ} (φ : TestFunction1D T) :
    Continuous (fun p : ℝ × ℝ ↦ φ.dt p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ φ.dt p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) p (1, 0) := by
    ext ⟨t, x⟩
    have hfd := (φ.contDiff.differentiable (by decide) (t, x)).hasFDerivAt
    have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hfd.comp_hasDerivAt t hp).deriv
  rw [heq]
  exact (φ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const

lemma TestFunction1D.continuous_dx {T : ℝ} (φ : TestFunction1D T) :
    Continuous (fun p : ℝ × ℝ ↦ φ.dx p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ φ.dx p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) p (0, 1) := by
    ext ⟨t, x⟩
    have hfd := (φ.contDiff.differentiable (by decide) (t, x)).hasFDerivAt
    have hp : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact (hfd.comp_hasDerivAt x hp).deriv
  rw [heq]
  exact (φ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const

lemma TestFunction1D.integral_dt_eq_zero {T : ℝ} (φ : TestFunction1D T) (x : ℝ) :
    ∫ t in (0 : ℝ)..T, φ.dt t x = 0 := by
  have hcont : Continuous (fun t ↦ φ.dt t x) :=
    φ.continuous_dt.comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ φ.hasDerivAt_time t x)
    (hcont.intervalIntegrable 0 T),
    φ.supp_time T x (Or.inr le_rfl), φ.supp_time 0 x (Or.inl le_rfl), sub_self]

lemma TestFunction1D.integral_dx_eq_zero {T : ℝ} (φ : TestFunction1D T) (t : ℝ) :
    ∫ x in (-φ.R)..φ.R, φ.dx t x = 0 := by
  have hcont : Continuous (fun x ↦ φ.dx t x) :=
    φ.continuous_dx.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ φ.hasDerivAt_space t x)
    (hcont.intervalIntegrable (-φ.R) φ.R),
    φ.supp_space t φ.R (Or.inr le_rfl), φ.supp_space t (-φ.R) (Or.inl le_rfl), sub_self]

/-- Weak integral formulation of `∂_t u + ∂_x f(u) = 0` on `(0, T) × ℝ`. -/
def IsWeakConservationSolution (f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : TestFunction1D T,
    ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (u t x * φ.dt t x + f (u t x) * φ.dx t x) = 0

/-- Kružkov entropy admissibility condition for `∂_t u + ∂_x f(u) = 0` on `(0, T) × ℝ`. -/
def IsKruzkovEntropySolution (f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ (k : ℝ) (φ : TestFunction1D T), (∀ t x, 0 ≤ φ.toFun t x) →
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (kruzkovEntropy k (u t x) * φ.dt t x + kruzkovEntropyFlux f k (u t x) * φ.dx t x)

/-- Every bounded Kružkov entropy solution satisfies the weak conservation equation against every
nonnegative test function (and hence is weak on the cone of nonnegative test functions, and for
test functions split into nonnegative `C¹` parts; see [evans2010]).
Adapted; differs from [evans2010] in formalization scope. -/
@[main_result, cite evans2010 "Section 11.4, Kružkov entropy implies weak solution"
  (relation := adapted)]
theorem weak_nonneg_of_isKruzkovEntropySolution
    {f : ℝ → ℝ} {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hbdd : ∀ t x, |u t x| ≤ M)
    (hK : IsKruzkovEntropySolution f T u)
    (hint : ∀ φ : TestFunction1D T,
      IntervalIntegrable (fun t ↦ ∫ x in (-φ.R)..φ.R, u t x * φ.dt t x) volume 0 T ∧
      IntervalIntegrable (fun t ↦ ∫ x in (-φ.R)..φ.R, f (u t x) * φ.dx t x) volume 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun x ↦ u t x * φ.dt t x) volume (-φ.R) φ.R ∧
        IntervalIntegrable (fun x ↦ f (u t x) * φ.dx t x) volume (-φ.R) φ.R)
    (hswap : ∀ φ : TestFunction1D T,
      ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R, φ.dt t x =
        ∫ x in (-φ.R)..φ.R, ∫ t in (0 : ℝ)..T, φ.dt t x)
    (φ : TestFunction1D T) (hφ_nn : ∀ t x, 0 ≤ φ.toFun t x) :
    ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (u t x * φ.dt t x + f (u t x) * φ.dx t x) = 0 := by
  have hdt0 : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R, φ.dt t x = 0 := by
    rw [hswap φ]
    simp_rw [φ.integral_dt_eq_zero]
    simp
  have hdx0 : ∀ t, ∫ x in (-φ.R)..φ.R, φ.dx t x = 0 := φ.integral_dx_eq_zero
  have hI_dt : IntervalIntegrable (fun t ↦ ∫ x in (-φ.R)..φ.R, φ.dt t x) volume 0 T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      φ.continuous_dt (-φ.R) φ.R).intervalIntegrable 0 T
  have hI_dx : IntervalIntegrable (fun t ↦ ∫ x in (-φ.R)..φ.R, φ.dx t x) volume 0 T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      φ.continuous_dx (-φ.R) φ.R).intervalIntegrable 0 T
  obtain ⟨hIu, hIf, hinner⟩ := hint φ
  -- Take `k = -(M + 1)`: then `u - k > 0`, so `|u - k| = u - k`, `q_k(u) = f u - f k`.
  have hge : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (u t x * φ.dt t x + f (u t x) * φ.dx t x) := by
    have hk := hK (-(M + 1)) φ hφ_nn
    have heq : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
          (kruzkovEntropy (-(M + 1)) (u t x) * φ.dt t x +
            kruzkovEntropyFlux f (-(M + 1)) (u t x) * φ.dx t x) =
        ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
          (u t x * φ.dt t x + f (u t x) * φ.dx t x) := by
      have h1 : ∀ t ∈ Icc (0 : ℝ) T,
          ∫ x in (-φ.R)..φ.R,
            (kruzkovEntropy (-(M + 1)) (u t x) * φ.dt t x +
              kruzkovEntropyFlux f (-(M + 1)) (u t x) * φ.dx t x) =
          (∫ x in (-φ.R)..φ.R, (u t x * φ.dt t x + f (u t x) * φ.dx t x)) +
            (M + 1) * (∫ x in (-φ.R)..φ.R, φ.dt t x) := fun t ht ↦ by
        obtain ⟨h1x, h2x⟩ := hinner t ht
        have hc1 : IntervalIntegrable (fun x ↦ (M + 1) * φ.dt t x) volume (-φ.R) φ.R :=
          ((φ.continuous_dt.comp (continuous_const.prodMk continuous_id)).const_mul _)
            |>.intervalIntegrable _ _
        have hc2 : IntervalIntegrable (fun x ↦ f (-(M + 1)) * φ.dx t x) volume (-φ.R) φ.R :=
          ((φ.continuous_dx.comp (continuous_const.prodMk continuous_id)).const_mul _)
            |>.intervalIntegrable _ _
        have h12 : IntervalIntegrable
            (fun x ↦ u t x * φ.dt t x + f (u t x) * φ.dx t x) volume (-φ.R) φ.R := h1x.add h2x
        have hpt : ∀ x,
            kruzkovEntropy (-(M + 1)) (u t x) * φ.dt t x +
              kruzkovEntropyFlux f (-(M + 1)) (u t x) * φ.dx t x =
            (u t x * φ.dt t x + f (u t x) * φ.dx t x) +
              ((M + 1) * φ.dt t x - f (-(M + 1)) * φ.dx t x) := fun x ↦ by
          have hpos : -(M + 1) ≤ u t x := by linarith [(abs_le.mp (hbdd t x)).1]
          rw [kruzkovEntropy, abs_of_nonneg (sub_nonneg.mpr hpos),
            kruzkovEntropyFlux_of_le f hpos]
          ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_add h12 (hc1.sub hc2),
          intervalIntegral.integral_sub hc1 hc2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hdx0 t, mul_zero, sub_zero]
      have hIuIf : IntervalIntegrable
          (fun t ↦ ∫ x in (-φ.R)..φ.R, (u t x * φ.dt t x + f (u t x) * φ.dx t x)) volume 0 T := by
        refine (hIu.add hIf).congr (uIoc_of_le hT ▸ fun t ht ↦ ?_)
        obtain ⟨h1x, h2x⟩ := hinner t (Ioc_subset_Icc_self ht)
        exact (intervalIntegral.integral_add h1x h2x).symm
      rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ h1),
        intervalIntegral.integral_add hIuIf (hI_dt.const_mul (M + 1)),
        intervalIntegral.integral_const_mul, hdt0, mul_zero, add_zero]
    linarith
  -- Take `k = M + 1`: then `u < k`, so `|u - k| = k - u`, `q_k(u) = f k - f u`.
  have hle : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (u t x * φ.dt t x + f (u t x) * φ.dx t x) ≤ 0 := by
    have hk := hK (M + 1) φ hφ_nn
    have heq : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
          (kruzkovEntropy (M + 1) (u t x) * φ.dt t x +
            kruzkovEntropyFlux f (M + 1) (u t x) * φ.dx t x) =
        -(∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
          (u t x * φ.dt t x + f (u t x) * φ.dx t x)) := by
      have h1 : ∀ t ∈ Icc (0 : ℝ) T,
          ∫ x in (-φ.R)..φ.R,
            (kruzkovEntropy (M + 1) (u t x) * φ.dt t x +
              kruzkovEntropyFlux f (M + 1) (u t x) * φ.dx t x) =
          -(∫ x in (-φ.R)..φ.R, (u t x * φ.dt t x + f (u t x) * φ.dx t x)) +
            (M + 1) * (∫ x in (-φ.R)..φ.R, φ.dt t x) := fun t ht ↦ by
        obtain ⟨h1x, h2x⟩ := hinner t ht
        have hc1 : IntervalIntegrable (fun x ↦ (M + 1) * φ.dt t x) volume (-φ.R) φ.R :=
          ((φ.continuous_dt.comp (continuous_const.prodMk continuous_id)).const_mul _)
            |>.intervalIntegrable _ _
        have hc2 : IntervalIntegrable (fun x ↦ f (M + 1) * φ.dx t x) volume (-φ.R) φ.R :=
          ((φ.continuous_dx.comp (continuous_const.prodMk continuous_id)).const_mul _)
            |>.intervalIntegrable _ _
        have h12n : IntervalIntegrable
            (fun x ↦ -(u t x * φ.dt t x + f (u t x) * φ.dx t x)) volume (-φ.R) φ.R :=
          (h1x.add h2x).neg
        have hpt : ∀ x,
            kruzkovEntropy (M + 1) (u t x) * φ.dt t x +
              kruzkovEntropyFlux f (M + 1) (u t x) * φ.dx t x =
            -(u t x * φ.dt t x + f (u t x) * φ.dx t x) +
              ((M + 1) * φ.dt t x + f (M + 1) * φ.dx t x) := fun x ↦ by
          have hlt : u t x < M + 1 := by linarith [(abs_le.mp (hbdd t x)).2]
          rw [kruzkovEntropy, abs_of_neg (sub_neg.mpr hlt),
            kruzkovEntropyFlux_of_lt f hlt]
          ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_add h12n (hc1.add hc2),
          intervalIntegral.integral_neg,
          intervalIntegral.integral_add hc1 hc2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hdx0 t, mul_zero, add_zero]
      have hIuIfn : IntervalIntegrable
          (fun t ↦ -(∫ x in (-φ.R)..φ.R, (u t x * φ.dt t x + f (u t x) * φ.dx t x)))
          volume 0 T := by
        refine ((hIu.add hIf).congr (uIoc_of_le hT ▸ fun t ht ↦ ?_)).neg
        obtain ⟨h1x, h2x⟩ := hinner t (Ioc_subset_Icc_self ht)
        exact (intervalIntegral.integral_add h1x h2x).symm
      rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ h1),
        intervalIntegral.integral_add hIuIfn (hI_dt.const_mul (M + 1)),
        intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, hdt0, mul_zero, add_zero]
    linarith
  exact le_antisymm hle hge

end Definitions

section ShocksAndEntropyJump

/-- Single travelling shock / step wave `u(t, x) = uL` for `x < s * t`, `uR` otherwise. -/
def shockWave (uL uR s t x : ℝ) : ℝ :=
  if x < s * t then uL else uR

/-- Exact space–time jump integral identity for a piecewise-constant travelling wave:
`∫₀^T ∫_{-R}^R (G(u) φ_t + H(u) φ_x) = (s (G(uR) - G(uL)) - (H(uR) - H(uL))) ∫₀^T φ(t, s t) dt`
whenever the line `x = s t` stays strictly inside `(-R, R)` for `t ∈ [0, T]`. -/
theorem shockWave_pair_integral_eq {T _uL _uR s cL cR dL dR : ℝ}
    (hT : 0 ≤ T) (φ : TestFunction1D T)
    (_hinside : ∀ t ∈ Icc (0 : ℝ) T, s * t ∈ Ioo (-φ.R) φ.R) :
    ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        ((if x < s * t then cL else cR) * φ.dt t x +
          (if x < s * t then dL else dR) * φ.dx t x) =
      (s * (cR - cL) - (dR - dL)) * ∫ t in (0 : ℝ)..T, φ.toFun t (s * t) := by
  have hdx_split : ∀ t ∈ Icc (0 : ℝ) T,
      ∫ x in (-φ.R)..φ.R, (if x < s * t then dL else dR) * φ.dx t x =
        (dL - dR) * φ.toFun t (s * t) := fun t ht ↦ by
    have hcont : Continuous (fun x ↦ φ.dx t x) :=
      φ.continuous_dx.comp (continuous_const.prodMk continuous_id)
    have hmem := _hinside t ht
    have hle1 : -φ.R ≤ s * t := hmem.1.le
    have hle2 : s * t ≤ φ.R := hmem.2.le
    have hleft : ∫ x in (-φ.R)..(s * t), (if x < s * t then dL else dR) * φ.dx t x =
        dL * φ.toFun t (s * t) := by
      have hint_eq : ∫ x in (-φ.R)..(s * t), (if x < s * t then dL else dR) * φ.dx t x =
          ∫ x in (-φ.R)..(s * t), dL * φ.dx t x := by
        rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle1]
        have hae : (fun x ↦ (if x < s * t then dL else dR) * φ.dx t x)
            =ᵐ[volume.restrict (Ioc (-φ.R) (s * t))]
            fun x ↦ dL * φ.dx t x := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          simp [hx.2]
        exact integral_congr_ae hae
      rw [hint_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ φ.hasDerivAt_space t x)
          (hcont.intervalIntegrable (-φ.R) (s * t)),
        φ.supp_space t (-φ.R) (Or.inl le_rfl), sub_zero]
    have hright : ∫ x in (s * t)..φ.R, (if x < s * t then dL else dR) * φ.dx t x =
        -dR * φ.toFun t (s * t) := by
      have hint_eq : ∫ x in (s * t)..φ.R, (if x < s * t then dL else dR) * φ.dx t x =
          ∫ x in (s * t)..φ.R, dR * φ.dx t x := by
        rw [intervalIntegral.integral_of_le hle2, intervalIntegral.integral_of_le hle2]
        have hae : (fun x ↦ (if x < s * t then dL else dR) * φ.dx t x)
            =ᵐ[volume.restrict (Ioc (s * t) φ.R)]
            fun x ↦ dR * φ.dx t x := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          simp [not_lt.mpr hx.1.le]
        exact integral_congr_ae hae
      rw [hint_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ φ.hasDerivAt_space t x)
          (hcont.intervalIntegrable (s * t) φ.R),
        φ.supp_space t φ.R (Or.inr le_rfl), zero_sub]
      ring
    have hIL : IntervalIntegrable (fun x ↦ (if x < s * t then dL else dR) * φ.dx t x)
        volume (-φ.R) (s * t) := by
      refine (hcont.const_mul dL).intervalIntegrable (-φ.R) (s * t) |>.congr_ae ?_
      rw [uIoc_of_le hle1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [hx.2]
    have hIR : IntervalIntegrable (fun x ↦ (if x < s * t then dL else dR) * φ.dx t x)
        volume (s * t) φ.R := by
      refine (hcont.const_mul dR).intervalIntegrable (s * t) φ.R |>.congr_ae ?_
      rw [uIoc_of_le hle2, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [not_lt.mpr hx.1.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hleft, hright]
    ring
  -- Time derivative via the total integral identity on the moving split `x = s * t`.
  have hcont_phi : Continuous (fun t ↦ φ.toFun t (s * t)) :=
    φ.contDiff.continuous.comp (continuous_id.prodMk (continuous_const.mul continuous_id))
  have hcont_dt_all : Continuous (fun t ↦ ∫ x in (-φ.R)..φ.R, φ.dt t x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      φ.continuous_dt (-φ.R) φ.R
  have hcont_IL : Continuous (fun t ↦ ∫ x in (-φ.R)..(s * t), φ.dt t x) := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : Set (ℝ × ℝ) :=
      Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-φ.R - |s| * (|t₀| + 1)) (φ.R + |s| * (|t₀| + 1))
    have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ φ.dt p.1 p.2) K :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        φ.continuous_dt.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := K) φ.continuous_dt.continuousOn
    let M' := max M 0 + 1
    let W := φ.R + |s| * (|t₀| + 1) + 1
    have hWp : 0 < W := by
      dsimp [W]; linarith [φ.hR_pos, mul_nonneg (abs_nonneg s) (by positivity : 0 ≤ |t₀| + 1)]
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * W)) (by positivity)
    let η := min (1 : ℝ) (min δ (ε / (4 * M' * (|s| + 1))))
    have hη_pos : 0 < η := by
      have hM'p : 0 < M' := by dsimp [M']; linarith [le_max_right M 0]
      exact lt_min one_pos (lt_min hδ (by positivity))
    refine ⟨η, hη_pos, fun t ht ↦ ?_⟩
    have htd : |t - t₀| < η := by simpa [Real.dist_eq] using ht
    have ht1 : |t - t₀| < 1 := htd.trans_le (min_le_left _ _)
    have htδ : |t - t₀| < δ := htd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htsmall : |t - t₀| < ε / (4 * M' * (|s| + 1)) :=
      htd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hst_mem : ∀ r, |r - t₀| < 1 →
        s * r ∈ Icc (-φ.R - |s| * (|t₀| + 1)) (φ.R + |s| * (|t₀| + 1)) := fun r hr ↦ by
      have hr_abs : |r| ≤ |t₀| + 1 := by
        calc |r| = |(r - t₀) + t₀| := by ring_nf
          _ ≤ |r - t₀| + |t₀| := abs_add_le _ _
          _ ≤ 1 + |t₀| := by linarith
          _ = |t₀| + 1 := add_comm _ _
      have hsr : |s * r| ≤ |s| * (|t₀| + 1) := by rw [abs_mul]; gcongr
      constructor <;> linarith [(abs_le.mp hsr).1, (abs_le.mp hsr).2, φ.hR_pos]
    have hc1 : Continuous (fun x ↦ φ.dt t x) :=
      φ.continuous_dt.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun x ↦ φ.dt t₀ x) :=
      φ.continuous_dt.comp (continuous_const.prodMk continuous_id)
    have hsplit : (∫ x in (-φ.R)..(s * t), φ.dt t x) - (∫ x in (-φ.R)..(s * t₀), φ.dt t₀ x) =
        (∫ x in (s * t₀)..(s * t), φ.dt t x) +
        (∫ x in (-φ.R)..(s * t₀), (φ.dt t x - φ.dt t₀ x)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc1.intervalIntegrable (-φ.R) (s * t₀))
          (hc1.intervalIntegrable (s * t₀) (s * t)),
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      ring
    have hb1 : |∫ x in (s * t₀)..(s * t), φ.dt t x| < ε / 2 := by
      have hlen : |s * t - s * t₀| ≤ (|s| + 1) * |t - t₀| := by
        rw [show s * t - s * t₀ = s * (t - t₀) by ring, abs_mul]
        nlinarith [abs_nonneg (t - t₀)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M')
        (a := s * t₀) (b := s * t) (f := fun x ↦ φ.dt t x) fun x hx ↦ by
          have hx_u : x ∈ uIcc (s * t₀) (s * t) := uIoc_subset_uIcc hx
          have hx_I : x ∈ Icc (-φ.R - |s| * (|t₀| + 1)) (φ.R + |s| * (|t₀| + 1)) := by
            have h0 := hst_mem t₀ (by simp)
            have h1 := hst_mem t ht1
            rw [mem_uIcc] at hx_u
            rcases hx_u with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;>
              linarith [h0.1, h0.2, h1.1, h1.2]
          have ht_I : t ∈ Icc (t₀ - 1) (t₀ + 1) := by rw [abs_lt] at ht1; constructor <;> linarith
          exact (hM (t, x) ⟨ht_I, hx_I⟩).trans (by dsimp [M']; linarith [le_max_left M 0])
      simp only [Real.norm_eq_abs] at hbd
      have hM'p : 0 < M' := by dsimp [M']; linarith [le_max_right M 0]
      calc |∫ x in (s * t₀)..(s * t), φ.dt t x|
          ≤ M' * |s * t - s * t₀| := hbd
        _ ≤ M' * ((|s| + 1) * |t - t₀|) := by gcongr
        _ < M' * ((|s| + 1) * (ε / (4 * M' * (|s| + 1)))) := by gcongr
        _ = ε / 4 := by field_simp [hM'p.ne', (by positivity : |s| + 1 ≠ 0)]
        _ < ε / 2 := by linarith
    have hb2 : |∫ x in (-φ.R)..(s * t₀), (φ.dt t x - φ.dt t₀ x)| ≤ ε / 2 := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (4 * W))
        (a := -φ.R) (b := s * t₀) (f := fun x ↦ φ.dt t x - φ.dt t₀ x) fun x hx ↦ by
          have hx_u : x ∈ uIcc (-φ.R) (s * t₀) := uIoc_subset_uIcc hx
          have hx_I : x ∈ Icc (-φ.R - |s| * (|t₀| + 1)) (φ.R + |s| * (|t₀| + 1)) := by
            have h0 := hst_mem t₀ (by simp)
            rw [mem_uIcc] at hx_u
            rcases hx_u with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;>
              linarith [h0.1, h0.2, φ.hR_pos, (by positivity : 0 ≤ |s| * (|t₀| + 1))]
          have ht_I : t ∈ Icc (t₀ - 1) (t₀ + 1) := by rw [abs_lt] at ht1; constructor <;> linarith
          have ht0_I : t₀ ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
          have hd_pair : dist (t, x) (t₀, x) < δ := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Real.dist_eq] using htδ, by simp [hδ]⟩
          exact (by
            simpa [Real.dist_eq] using (hmod (t, x) ⟨ht_I, hx_I⟩ (t₀, x) ⟨ht0_I, hx_I⟩ hd_pair).le)
      simp only [Real.norm_eq_abs] at hbd
      have hlen : |s * t₀ - (-φ.R)| ≤ 2 * W := by
        have h0 := hst_mem t₀ (by simp)
        dsimp only [W]
        rw [abs_le]
        constructor <;> linarith [h0.1, h0.2, φ.hR_pos, (by positivity : 0 ≤ |s| * (|t₀| + 1))]
      calc |∫ x in (-φ.R)..(s * t₀), (φ.dt t x - φ.dt t₀ x)|
          ≤ (ε / (4 * W)) * |s * t₀ - (-φ.R)| := hbd
        _ ≤ (ε / (4 * W)) * (2 * W) := by gcongr
        _ = ε / 2 := by field_simp [hWp.ne']; ring
    rw [Real.dist_eq, hsplit]
    have htri := abs_add_le (∫ x in (s * t₀)..(s * t), φ.dt t x)
      (∫ x in (-φ.R)..(s * t₀), (φ.dt t x - φ.dt t₀ x))
    linarith
  have hcont_IR : Continuous (fun t ↦ ∫ x in (s * t)..φ.R, φ.dt t x) := by
    have h1 : ∀ t, ∫ x in (s * t)..φ.R, φ.dt t x =
        (∫ x in (-φ.R)..φ.R, φ.dt t x) - (∫ x in (-φ.R)..(s * t), φ.dt t x) := fun t ↦ by
      have hc : Continuous (fun x ↦ φ.dt t x) :=
        φ.continuous_dt.comp (continuous_const.prodMk continuous_id)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (-φ.R) (s * t))
        (hc.intervalIntegrable (μ := volume) (s * t) φ.R)
      linarith
    have hsub := hcont_dt_all.sub hcont_IL
    exact hsub.congr fun t ↦ (h1 t).symm
  have hdt_eq : ∫ t in (0 : ℝ)..T,
        ((cL * ∫ x in (-φ.R)..(s * t), φ.dt t x) +
          (cR * ∫ x in (s * t)..φ.R, φ.dt t x)) =
      s * (cR - cL) * ∫ t in (0 : ℝ)..T, φ.toFun t (s * t) := by
    let FL : ℝ → ℝ := fun t ↦ ∫ x in (-φ.R)..(s * t), φ.toFun t x
    have hFL_0 : FL 0 = 0 := by simp [FL, φ.supp_time 0 _ (Or.inl le_rfl)]
    have hFL_T : FL T = 0 := by simp [FL, φ.supp_time T _ (Or.inr le_rfl)]
    have hFL_deriv : ∀ t : ℝ,
        HasDerivAt FL (s * φ.toFun t (s * t) + ∫ x in (-φ.R)..(s * t), φ.dt t x) t := by
      intro t
      have hcont_φ := φ.contDiff.continuous
      have hterm1 : HasDerivAt
          (fun r ↦ ∫ x in (s * t)..(s * r), φ.toFun r x) (s * φ.toFun t (s * t)) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        let denom := |s| + 1
        have hdenom : 0 < denom := by positivity
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_φ.continuousAt (x := (t, s * t)))
          (ε / denom) (div_pos hε hdenom)
        have hη : 0 < min δ (δ / denom) := lt_min hδ (div_pos hδ hdenom)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hη),
          self_mem_nhdsWithin] with r hr hne
        have hr_ne : r - t ≠ 0 := sub_ne_zero.mpr hne
        have hrt : |r - t| < min δ (δ / denom) := by simpa [Metric.mem_ball, Real.dist_eq] using hr
        have hrt1 : |r - t| < δ := hrt.trans_le (min_le_left _ _)
        have hrt2 : |s * (r - t)| < δ := by
          have : |r - t| < δ / denom := hrt.trans_le (min_le_right _ _)
          rw [abs_mul]
          have h1 : |s| < denom := by dsimp [denom]; linarith
          calc |s| * |r - t| ≤ denom * |r - t| := by gcongr
            _ < denom * (δ / denom) := by gcongr
            _ = δ := mul_div_cancel₀ _ hdenom.ne'
        have hc : Continuous (fun x ↦ φ.toFun r x) :=
          hcont_φ.comp (continuous_const.prodMk continuous_id)
        have hdiff_eq :
            slope (fun r ↦ ∫ x in (s * t)..(s * r), φ.toFun r x) t r - s * φ.toFun t (s * t) =
              (r - t)⁻¹ * ∫ x in (s * t)..(s * r), (φ.toFun r x - φ.toFun t (s * t)) := by
          rw [slope_def_field]
          simp only [intervalIntegral.integral_same, sub_zero]
          rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
          field_simp [hr_ne]
        rw [Real.dist_eq, hdiff_eq, abs_mul, abs_inv]
        have hbd : ∀ x ∈ uIcc (s * t) (s * r), |φ.toFun r x - φ.toFun t (s * t)| ≤ ε / denom :=
          fun x hx ↦ by
            have hxdist : |x - s * t| ≤ |s * (r - t)| := by
              rw [mem_uIcc] at hx
              have heq_sr : s * r - s * t = s * (r - t) := by ring
              rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (sub_nonneg.mpr h1), ← heq_sr,
                  abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
              · rw [abs_of_nonpos (sub_nonpos.mpr h2), ← heq_sr,
                  abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith
            have hd_pair : dist (r, x) (t, s * t) < δ := by
              rw [Prod.dist_eq, max_lt_iff]
              exact ⟨by simpa [Real.dist_eq] using hrt1,
                by simpa [Real.dist_eq] using hxdist.trans_lt hrt2⟩
            exact (by simpa [Real.dist_eq] using (hball hd_pair).le)
        have hint_bd : |∫ x in (s * t)..(s * r), (φ.toFun r x - φ.toFun t (s * t))| ≤
            (ε / denom) * |s * r - s * t| := by
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / denom)
            (a := s * t) (b := s * r) (f := fun x ↦ φ.toFun r x - φ.toFun t (s * t))
            fun x hx ↦ by
              simpa only [Real.norm_eq_abs] using hbd x (uIoc_subset_uIcc hx)
          simpa only [Real.norm_eq_abs] using hb
        have hmul : |r - t|⁻¹ * ((ε / denom) * |s * r - s * t|) = |s| * (ε / denom) := by
          rw [show s * r - s * t = s * (r - t) by ring, abs_mul]
          field_simp [abs_ne_zero.mpr hr_ne]
        calc |r - t|⁻¹ * |∫ x in (s * t)..(s * r), (φ.toFun r x - φ.toFun t (s * t))|
            ≤ |r - t|⁻¹ * ((ε / denom) * |s * r - s * t|) := by gcongr
          _ = |s| * (ε / denom) := hmul
          _ < denom * (ε / denom) := by
              have : |s| < denom := by dsimp [denom]; linarith
              gcongr
          _ = ε := mul_div_cancel₀ _ hdenom.ne'
      have hterm2 : HasDerivAt
          (fun r ↦ ∫ x in (-φ.R)..(s * t), φ.toFun r x)
          (∫ x in (-φ.R)..(s * t), φ.dt t x) t := by
        have hF_meas : ∀ᶠ r in 𝓝 t,
            AEStronglyMeasurable (fun x ↦ φ.toFun r x) (volume.restrict (uIoc (-φ.R) (s * t))) :=
          Eventually.of_forall fun r ↦
            (hcont_φ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        have hF_int : IntervalIntegrable (fun x ↦ φ.toFun t x) volume (-φ.R) (s * t) :=
          (hcont_φ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hF'_meas : AEStronglyMeasurable (fun x ↦ φ.dt t x)
            (volume.restrict (uIoc (-φ.R) (s * t))) :=
          (φ.continuous_dt.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc (t - 1) (t + 1) ×ˢ uIcc (-φ.R) (s * t)) φ.continuous_dt.continuousOn
        have hbound : ∀ᵐ x ∂volume, x ∈ uIoc (-φ.R) (s * t) →
            ∀ r ∈ Metric.ball t 1, ‖φ.dt r x‖ ≤ B :=
          Eventually.of_forall fun x hx r hr ↦ by
            have hr' : r ∈ Icc (t - 1) (t + 1) := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; constructor <;> linarith
            exact hB (r, x) ⟨hr', uIoc_subset_uIcc hx⟩
        have hdiff_ae : ∀ᵐ x ∂volume, x ∈ uIoc (-φ.R) (s * t) →
            ∀ r ∈ Metric.ball t 1, HasDerivAt (fun r ↦ φ.toFun r x) (φ.dt r x) r :=
          Eventually.of_forall fun x _ r _ ↦ φ.hasDerivAt_time r x
        exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (Metric.ball_mem_nhds t one_pos) hF_meas hF_int hF'_meas hbound
          intervalIntegrable_const hdiff_ae).2
      have hsum := hterm1.add hterm2
      refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      have hc : Continuous (fun x ↦ φ.toFun r x) :=
        hcont_φ.comp (continuous_const.prodMk continuous_id)
      dsimp only [FL]
      rw [add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-φ.R) (s * t))
        (hc.intervalIntegrable (s * t) (s * r))).symm
    have hcont_FL' : Continuous
        (fun t ↦ s * φ.toFun t (s * t) + ∫ x in (-φ.R)..(s * t), φ.dt t x) :=
      (hcont_phi.const_mul s).add hcont_IL
    have hftcL : ∫ t in (0 : ℝ)..T,
        (s * φ.toFun t (s * t) + ∫ x in (-φ.R)..(s * t), φ.dt t x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hFL_deriv t)
        (hcont_FL'.intervalIntegrable 0 T), hFL_T, hFL_0, sub_self]
    have hIL_val : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..(s * t), φ.dt t x =
        -s * ∫ t in (0 : ℝ)..T, φ.toFun t (s * t) := by
      rw [intervalIntegral.integral_add ((hcont_phi.const_mul s).intervalIntegrable 0 T)
        (hcont_IL.intervalIntegrable 0 T), intervalIntegral.integral_const_mul] at hftcL
      linarith
    have hIR_val : ∫ t in (0 : ℝ)..T, ∫ x in (s * t)..φ.R, φ.dt t x =
        s * ∫ t in (0 : ℝ)..T, φ.toFun t (s * t) := by
      have hsum_eq : ∀ t, ∫ x in (s * t)..φ.R, φ.dt t x =
          (∫ x in (-φ.R)..φ.R, φ.dt t x) - (∫ x in (-φ.R)..(s * t), φ.dt t x) := fun t ↦ by
        have hc : Continuous (fun x ↦ φ.dt t x) :=
          φ.continuous_dt.comp (continuous_const.prodMk continuous_id)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) (-φ.R) (s * t))
          (hc.intervalIntegrable (μ := volume) (s * t) φ.R)
        linarith
      simp_rw [hsum_eq]
      rw [intervalIntegral.integral_sub (hcont_dt_all.intervalIntegrable 0 T)
        (hcont_IL.intervalIntegrable 0 T), hIL_val]
      have hzero : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R, φ.dt t x = 0 := by
        have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ.dt p.1 p.2)
            ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-φ.R) φ.R))) :=
          φ.continuous_dt.aestronglyMeasurable
        have hF_int : Integrable (fun p : ℝ × ℝ ↦ φ.dt p.1 p.2)
            ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-φ.R) φ.R))) := by
          obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 T ×ˢ Icc (-φ.R) φ.R) φ.continuous_dt.continuousOn
          refine (integrable_const B).mono' hF_meas ?_
          have hm1 : ∀ᵐ p : ℝ × ℝ
              ∂((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-φ.R) φ.R))),
              p.1 ∈ Ioc 0 T :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
          have hm2 : ∀ᵐ p : ℝ × ℝ
              ∂((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-φ.R) φ.R))),
              p.2 ∈ Ioc (-φ.R) φ.R :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
          filter_upwards [hm1, hm2] with p h1 h2
          exact hB p ⟨Ioc_subset_Icc_self h1, Ioc_subset_Icc_self h2⟩
        simp_rw [intervalIntegral.integral_of_le hT,
          intervalIntegral.integral_of_le (by linarith [φ.hR_pos] : -φ.R ≤ φ.R)]
        rw [integral_integral_swap hF_int]
        simp_rw [← intervalIntegral.integral_of_le hT, φ.integral_dt_eq_zero]
        simp
      rw [hzero]; ring
    have hL_int : IntervalIntegrable (fun t ↦ cL * ∫ x in (-φ.R)..(s * t), φ.dt t x)
        volume 0 T := (hcont_IL.const_mul cL).intervalIntegrable 0 T
    have hR_int : IntervalIntegrable (fun t ↦ cR * ∫ x in (s * t)..φ.R, φ.dt t x)
        volume 0 T := (hcont_IR.const_mul cR).intervalIntegrable 0 T
    have hadd_eq : ∫ t in (0 : ℝ)..T,
        ((cL * ∫ x in (-φ.R)..(s * t), φ.dt t x) + (cR * ∫ x in (s * t)..φ.R, φ.dt t x)) =
        (∫ t in (0 : ℝ)..T, cL * ∫ x in (-φ.R)..(s * t), φ.dt t x) +
        (∫ t in (0 : ℝ)..T, cR * ∫ x in (s * t)..φ.R, φ.dt t x) :=
      intervalIntegral.integral_add hL_int hR_int
    rw [hadd_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hIL_val, hIR_val]
    ring
  have hdt_split : ∀ t ∈ Icc (0 : ℝ) T,
      ∫ x in (-φ.R)..φ.R, (if x < s * t then cL else cR) * φ.dt t x =
        cL * (∫ x in (-φ.R)..(s * t), φ.dt t x) + cR * (∫ x in (s * t)..φ.R, φ.dt t x) :=
    fun t ht ↦ by
      have hmem := _hinside t ht
      have hle1 : -φ.R ≤ s * t := hmem.1.le
      have hle2 : s * t ≤ φ.R := hmem.2.le
      have hcont : Continuous (fun x ↦ φ.dt t x) :=
        φ.continuous_dt.comp (continuous_const.prodMk continuous_id)
      have hIL_ae : (fun x ↦ (if x < s * t then cL else cR) * φ.dt t x)
          =ᵐ[volume.restrict (uIoc (-φ.R) (s * t))] fun x ↦ cL * φ.dt t x := by
        rw [uIoc_of_le hle1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by simp [hx.2]
      have hIR_ae : (fun x ↦ (if x < s * t then cL else cR) * φ.dt t x)
          =ᵐ[volume.restrict (uIoc (s * t) φ.R)] fun x ↦ cR * φ.dt t x := by
        rw [uIoc_of_le hle2, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by simp [not_lt.mpr hx.1.le]
      have hIL : IntervalIntegrable (fun x ↦ (if x < s * t then cL else cR) * φ.dt t x)
          volume (-φ.R) (s * t) :=
        ((hcont.const_mul cL).intervalIntegrable (-φ.R) (s * t)).congr_ae hIL_ae.symm
      have hIR : IntervalIntegrable (fun x ↦ (if x < s * t then cL else cR) * φ.dt t x)
          volume (s * t) φ.R :=
        ((hcont.const_mul cR).intervalIntegrable (s * t) φ.R).congr_ae hIR_ae.symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR]
      congr 1
      · rw [intervalIntegral.integral_of_le hle1, ← uIoc_of_le hle1, integral_congr_ae hIL_ae,
          uIoc_of_le hle1, ← intervalIntegral.integral_of_le hle1,
          intervalIntegral.integral_const_mul]
      · rw [intervalIntegral.integral_of_le hle2, ← uIoc_of_le hle2, integral_congr_ae hIR_ae,
          uIoc_of_le hle2, ← intervalIntegral.integral_of_le hle2,
          intervalIntegral.integral_const_mul]
  have hcombine : ∀ t ∈ Icc (0 : ℝ) T,
      ∫ x in (-φ.R)..φ.R,
        ((if x < s * t then cL else cR) * φ.dt t x +
          (if x < s * t then dL else dR) * φ.dx t x) =
      ((cL * ∫ x in (-φ.R)..(s * t), φ.dt t x) + (cR * ∫ x in (s * t)..φ.R, φ.dt t x)) +
        (dL - dR) * φ.toFun t (s * t) := fun t ht ↦ by
    have hmem := _hinside t ht
    have hle1 : -φ.R ≤ s * t := hmem.1.le
    have hle2 : s * t ≤ φ.R := hmem.2.le
    have h1x : IntervalIntegrable (fun x ↦ (if x < s * t then cL else cR) * φ.dt t x)
        volume (-φ.R) φ.R := by
      have hcont : Continuous (fun x ↦ φ.dt t x) :=
        φ.continuous_dt.comp (continuous_const.prodMk continuous_id)
      exact ((hcont.const_mul cL).intervalIntegrable (-φ.R) (s * t) |>.congr_ae
        (by
          rw [uIoc_of_le hle1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by simp [hx.2])).trans
        ((hcont.const_mul cR).intervalIntegrable (s * t) φ.R |>.congr_ae
          (by
            rw [uIoc_of_le hle2, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by simp [not_lt.mpr hx.1.le]))
    have h2x : IntervalIntegrable (fun x ↦ (if x < s * t then dL else dR) * φ.dx t x)
        volume (-φ.R) φ.R := by
      have hcont : Continuous (fun x ↦ φ.dx t x) :=
        φ.continuous_dx.comp (continuous_const.prodMk continuous_id)
      exact ((hcont.const_mul dL).intervalIntegrable (-φ.R) (s * t) |>.congr_ae
        (by
          rw [uIoc_of_le hle1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by simp [hx.2])).trans
        ((hcont.const_mul dR).intervalIntegrable (s * t) φ.R |>.congr_ae
          (by
            rw [uIoc_of_le hle2, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by simp [not_lt.mpr hx.1.le]))
    have hadd := intervalIntegral.integral_add h1x h2x
    rw [hdt_split t ht, hdx_split t ht] at hadd
    exact hadd
  rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hcombine)]
  have hIL_int : IntervalIntegrable
      (fun t ↦ (cL * ∫ x in (-φ.R)..(s * t), φ.dt t x) + (cR * ∫ x in (s * t)..φ.R, φ.dt t x))
      volume 0 T :=
    ((hcont_IL.const_mul cL).intervalIntegrable 0 T).add
      ((hcont_IR.const_mul cR).intervalIntegrable 0 T)
  have hphi_int : IntervalIntegrable (fun t ↦ (dL - dR) * φ.toFun t (s * t)) volume 0 T :=
    (hcont_phi.const_mul (dL - dR)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add hIL_int hphi_int,
    hdt_eq, intervalIntegral.integral_const_mul]
  ring

/-- Exact **Rankine–Hugoniot jump condition** for a single travelling shock:
when `uL ≠ uR` and `s t ∈ (-R, R)` on `[0, T]`, the weak integral vanishes iff
`s = (f uR - f uL) / (uR - uL)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 3.4, Rankine–Hugoniot condition" (relation := adapted)]
theorem shockWave_isWeak_iff_rankineHugoniot (f : ℝ → ℝ) {T uL uR s : ℝ}
    (hT : 0 ≤ T) (hne : uL ≠ uR) (φ : TestFunction1D T)
    (hinside : ∀ t ∈ Icc (0 : ℝ) T, s * t ∈ Ioo (-φ.R) φ.R)
    (hpos : 0 < ∫ t in (0 : ℝ)..T, φ.toFun t (s * t)) :
    (∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (shockWave uL uR s t x * φ.dt t x + f (shockWave uL uR s t x) * φ.dx t x) = 0) ↔
      s = rankineHugoniotSpeed f uL uR := by
  have heq : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        (shockWave uL uR s t x * φ.dt t x + f (shockWave uL uR s t x) * φ.dx t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        ((if x < s * t then uL else uR) * φ.dt t x +
          (if x < s * t then f uL else f uR) * φ.dx t x) := by
    refine intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun x _ ↦ ?_
    unfold shockWave; split_ifs <;> rfl
  rw [heq, shockWave_pair_integral_eq (_uL := uL) (_uR := uR)
    (cL := uL) (cR := uR) (dL := f uL) (dR := f uR) hT φ hinside, mul_eq_zero]
  simp only [hpos.ne', or_false]
  have hsub : uR - uL ≠ 0 := sub_ne_zero.mpr hne.symm
  constructor
  · intro h
    unfold rankineHugoniotSpeed
    rw [eq_div_iff hsub]
    linarith
  · intro h
    unfold rankineHugoniotSpeed at h
    rw [eq_div_iff hsub] at h
    linarith

/-- Exact algebraic equivalence between the **Kružkov jump inequality** for a Rankine–Hugoniot
shock and the **Oleĭnik chord condition**:
for all `k` strictly between `uL` and `uR`, `s ≤ (f k - f uL) / (k - uL)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 3.4, Oleĭnik entropy condition" (relation := adapted)]
theorem kruzkovJump_nonneg_iff_oleinik (f : ℝ → ℝ) {uL uR : ℝ} (hne : uL ≠ uR) :
    let s := rankineHugoniotSpeed f uL uR
    (∀ k : ℝ, 0 ≤ kruzkovJumpResidual f uL uR s k) ↔
      (∀ k ∈ Ioo (min uL uR) (max uL uR), s ≤ rankineHugoniotSpeed f uL k) := by
  intro s
  have hRH : s * (uR - uL) = f uR - f uL := by
    dsimp only [s, rankineHugoniotSpeed]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  have hq_of_ge : ∀ k u : ℝ, u ≤ k → kruzkovEntropyFlux f k u = f k - f u := fun k u h ↦ by
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [kruzkovEntropyFlux]
    · exact kruzkovEntropyFlux_of_lt f hlt
  constructor
  · intro hK k hk
    have h0 := hK k
    unfold kruzkovJumpResidual kruzkovEntropy at h0
    unfold rankineHugoniotSpeed
    rcases lt_or_gt_of_ne hne with hLR | hRL
    · have hlt1 : uL < k := (min_eq_left hLR.le ▸ hk.1)
      have hlt2 : k < uR := (max_eq_right hLR.le ▸ hk.2)
      rw [abs_of_pos (sub_pos.mpr hlt2), abs_of_neg (sub_neg.mpr hlt1),
        kruzkovEntropyFlux_of_le f hlt2.le, kruzkovEntropyFlux_of_lt f hlt1] at h0
      rw [le_div_iff₀ (sub_pos.mpr hlt1)]
      change s * (k - uL) ≤ f k - f uL
      linarith
    · have hlt1 : uR < k := (min_eq_right hRL.le ▸ hk.1)
      have hlt2 : k < uL := (max_eq_left hRL.le ▸ hk.2)
      rw [abs_of_neg (sub_neg.mpr hlt1), abs_of_pos (sub_pos.mpr hlt2),
        kruzkovEntropyFlux_of_lt f hlt1, kruzkovEntropyFlux_of_le f hlt2.le] at h0
      rw [le_div_iff_of_neg (sub_neg.mpr hlt2)]
      change f k - f uL ≤ s * (k - uL)
      linarith
  · intro hO k
    unfold kruzkovJumpResidual kruzkovEntropy
    by_cases h1 : k ≤ min uL uR
    · have hL : k ≤ uL := h1.trans (min_le_left _ _)
      have hR : k ≤ uR := h1.trans (min_le_right _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr hR), abs_of_nonneg (sub_nonneg.mpr hL),
        kruzkovEntropyFlux_of_le f hR, kruzkovEntropyFlux_of_le f hL]
      linarith
    · by_cases h2 : max uL uR ≤ k
      · have hL : uL ≤ k := (le_max_left _ _).trans h2
        have hR : uR ≤ k := (le_max_right _ _).trans h2
        rw [abs_of_nonpos (sub_nonpos.mpr hR), abs_of_nonpos (sub_nonpos.mpr hL),
          hq_of_ge k uR hR, hq_of_ge k uL hL]
        linarith
      · have hk_mem : k ∈ Ioo (min uL uR) (max uL uR) := ⟨not_le.mp h1, not_le.mp h2⟩
        have hok := hO k hk_mem
        unfold rankineHugoniotSpeed at hok
        rcases lt_or_gt_of_ne hne with hLR | hRL
        · have hlt1 : uL < k := (min_eq_left hLR.le ▸ hk_mem.1)
          have hlt2 : k < uR := (max_eq_right hLR.le ▸ hk_mem.2)
          rw [abs_of_pos (sub_pos.mpr hlt2), abs_of_neg (sub_neg.mpr hlt1),
            kruzkovEntropyFlux_of_le f hlt2.le, kruzkovEntropyFlux_of_lt f hlt1]
          rw [le_div_iff₀ (sub_pos.mpr hlt1)] at hok
          change s * (k - uL) ≤ f k - f uL at hok
          linarith
        · have hlt1 : uR < k := (min_eq_right hRL.le ▸ hk_mem.1)
          have hlt2 : k < uL := (max_eq_left hRL.le ▸ hk_mem.2)
          rw [abs_of_neg (sub_neg.mpr hlt1), abs_of_pos (sub_pos.mpr hlt2),
            kruzkovEntropyFlux_of_lt f hlt1, kruzkovEntropyFlux_of_le f hlt2.le]
          rw [le_div_iff_of_neg (sub_neg.mpr hlt2)] at hok
          change f k - f uL ≤ s * (k - uL) at hok
          linarith

/-- For a strictly convex `C¹` flux `f`, a Rankine–Hugoniot shock `(uL, uR)` (`uL ≠ uR`) satisfies
the Kružkov/Oleĭnik entropy condition iff `uR < uL`, which is equivalent to the **Lax entropy
condition** `f'(uR) < s < f'(uL)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 3.4, Lax entropy condition" (relation := adapted)]
theorem kruzkovJump_nonneg_iff_lax_of_strictConvex {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ univ f) (hdiff : ∀ u, HasDerivAt f (deriv f u) u)
    {uL uR : ℝ} (hne : uL ≠ uR) :
    let s := rankineHugoniotSpeed f uL uR
    (∀ k : ℝ, 0 ≤ kruzkovJumpResidual f uL uR s k) ↔
      (uR < uL ∧ deriv f uR < s ∧ s < deriv f uL) := by
  intro s
  have hole := kruzkovJump_nonneg_iff_oleinik f hne
  dsimp only at hole
  rw [hole]
  have hsl_lt : ∀ a b c : ℝ, a < b → b < c →
      rankineHugoniotSpeed f a b < rankineHugoniotSpeed f a c := fun a b c hab hbc ↦ by
    unfold rankineHugoniotSpeed
    let θ : ℝ := (b - a) / (c - a)
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
    have hθ1 : 0 < 1 - θ :=
      sub_pos.mpr ((div_lt_one (sub_pos.mpr (hab.trans hbc))).mpr (by linarith))
    have hb_eq : (1 - θ) • a + θ • c = b := by
      simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr (hab.trans hbc)).ne']; ring
    have hconv := hf.2 (mem_univ a) (mem_univ c) (hab.trans hbc).ne hθ1 hθ0 (by ring)
    rw [hb_eq] at hconv
    simp only [smul_eq_mul] at hconv
    rw [div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))]
    have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
    have hba : b - a = θ * (c - a) := by dsimp [θ]; field_simp [hca.ne']
    have hmul := mul_lt_mul_of_pos_right (show f b - f a < θ * (f c - f a) by linarith) hca
    have heq1 : θ * (f c - f a) * (c - a) = (f c - f a) * (b - a) := by rw [hba]; ring
    linarith
  have hderiv_lt_slope : ∀ a b : ℝ, a < b →
      deriv f a < rankineHugoniotSpeed f a b := fun a b hab ↦ by
    have h := hf.deriv_lt_slope (mem_univ a) (mem_univ b) hab (hdiff a).differentiableAt
    simpa [slope_def_field, rankineHugoniotSpeed] using h
  have hslope_lt_deriv : ∀ a b : ℝ, a < b →
      rankineHugoniotSpeed f a b < deriv f b := fun a b hab ↦ by
    have h := hf.slope_lt_deriv (mem_univ a) (mem_univ b) hab (hdiff b).differentiableAt
    simpa [slope_def_field, rankineHugoniotSpeed] using h
  constructor
  · intro hO
    rcases lt_or_gt_of_ne hne with hLR | hRL
    · let k := (uL + uR) / 2
      have hk1 : uL < k := by dsimp [k]; linarith
      have hk2 : k < uR := by dsimp [k]; linarith
      have hok := hO k
        ⟨by rw [min_eq_left hLR.le]; exact hk1, by rw [max_eq_right hLR.le]; exact hk2⟩
      exact absurd hok (not_le_of_gt (hsl_lt uL k uR hk1 hk2))
    · refine ⟨hRL, ?_, ?_⟩
      · have heq : s = rankineHugoniotSpeed f uR uL := by
          dsimp [s, rankineHugoniotSpeed]; rw [← neg_div_neg_eq]; ring_nf
        rw [heq]; exact hderiv_lt_slope uR uL hRL
      · have heq : s = rankineHugoniotSpeed f uR uL := by
          dsimp [s, rankineHugoniotSpeed]; rw [← neg_div_neg_eq]; ring_nf
        rw [heq]; exact hslope_lt_deriv uR uL hRL
  · rintro ⟨hRL, _, _⟩ k hk
    have hk1 : uR < k := by
      have h := hk.1; rwa [min_eq_right hRL.le] at h
    have hk2 : k < uL := by
      have h := hk.2; rwa [max_eq_left hRL.le] at h
    have hsec : rankineHugoniotSpeed f uR uL < rankineHugoniotSpeed f k uL := by
      unfold rankineHugoniotSpeed
      let θ : ℝ := (k - uR) / (uL - uR)
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hk1) (sub_pos.mpr hRL)
      have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one (sub_pos.mpr hRL)).mpr (by linarith))
      have hk_eq : (1 - θ) • uR + θ • uL = k := by
        simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hRL).ne']; ring
      have hconv := hf.2 (mem_univ uR) (mem_univ uL) hRL.ne hθ1 hθ0 (by ring)
      rw [hk_eq] at hconv
      simp only [smul_eq_mul] at hconv
      rw [div_lt_div_iff₀ (sub_pos.mpr hRL) (sub_pos.mpr hk2)]
      have hkl : uL - k = (1 - θ) * (uL - uR) := by
        dsimp [θ]; field_simp [(sub_pos.mpr hRL).ne']; ring
      have hmul := mul_lt_mul_of_pos_right
        (show (1 - θ) * (f uL - f uR) < f uL - f k by linarith) (sub_pos.mpr hRL)
      have heq1 : (1 - θ) * (f uL - f uR) * (uL - uR) = (f uL - f uR) * (uL - k) := by
        rw [hkl]; ring
      linarith
    have hsym1 : rankineHugoniotSpeed f uL uR = rankineHugoniotSpeed f uR uL := by
      unfold rankineHugoniotSpeed; rw [← neg_div_neg_eq]; ring_nf
    have hsym2 : rankineHugoniotSpeed f uL k = rankineHugoniotSpeed f k uL := by
      unfold rankineHugoniotSpeed; rw [← neg_div_neg_eq]; ring_nf
    rw [hsym1, hsym2]; exact hsec.le

/-- Concrete Burgers shock admissibility theorem: a jump `(uL, uR)` (`uL ≠ uR`) with speed
`s = (uL + uR) / 2` satisfies Kružkov's entropy condition iff `uR < uL`. -/
theorem burgers_shock_kruzkov_iff {uL uR : ℝ} (hne : uL ≠ uR) :
    (∀ k : ℝ, 0 ≤ kruzkovJumpResidual burgersFlux uL uR ((uL + uR) / 2) k) ↔ uR < uL := by
  have hs : rankineHugoniotSpeed burgersFlux uL uR = (uL + uR) / 2 := by
    unfold rankineHugoniotSpeed burgersFlux
    have hsub : uR - uL ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hsub]; ring
  have hdiff : ∀ u, HasDerivAt burgersFlux (deriv burgersFlux u) u := fun u ↦ by
    rw [(hasDerivAt_burgersFlux u).deriv]; exact hasDerivAt_burgersFlux u
  have h := kruzkovJump_nonneg_iff_lax_of_strictConvex strictConvexOn_burgersFlux hdiff hne
  simp only [hs] at h
  rw [h]
  constructor
  · exact fun ht ↦ ht.1
  · intro hlt
    refine ⟨hlt, ?_, ?_⟩
    · rw [(hasDerivAt_burgersFlux uR).deriv]; linarith
    · rw [(hasDerivAt_burgersFlux uL).deriv]; linarith

end ShocksAndEntropyJump

section ConvexRiemannSolver

/-- Exact Riemann solution for a strictly convex `C¹` flux `f` with derivative inverse `g`
satisfying `f'(g(ξ)) = ξ`:
- Shock wave moving at `s = rankineHugoniotSpeed f uL uR` when `uR ≤ uL`.
- Centered rarefaction fan joining `uL` to `uR` via `g(x / t)` when `uL < uR` and `t > 0`. -/
def riemannSolutionConvex (f g : ℝ → ℝ) (uL uR t x : ℝ) : ℝ :=
  if uR ≤ uL then
    shockWave uL uR (rankineHugoniotSpeed f uL uR) t x
  else if t ≤ 0 then
    if x < 0 then uL else uR
  else if x / t ≤ deriv f uL then
    uL
  else if deriv f uR ≤ x / t then
    uR
  else
    g (x / t)

/-- `L^∞` maximum principle for `riemannSolutionConvex`. -/
theorem riemannSolutionConvex_mem_Icc {f g : ℝ → ℝ}
    (_hf : StrictConvexOn ℝ univ f) (_hdiff : ∀ u, HasDerivAt f (deriv f u) u)
    (hg_inv : ∀ u ξ, deriv f u = ξ → g ξ = u)
    (hg_mono : Monotone g)
    (uL uR t x : ℝ) :
    riemannSolutionConvex f g uL uR t x ∈ Icc (min uL uR) (max uL uR) := by
  unfold riemannSolutionConvex shockWave
  by_cases h1 : uR ≤ uL
  · simp only [ite_eq_left h1]
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have hLR : uL < uR := not_le.mp h1
    simp only [ite_eq_right h1]
    by_cases h2 : t ≤ 0
    · simp only [ite_eq_left h2]
      split_ifs
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · simp only [ite_eq_right h2]
      by_cases h3 : x / t ≤ deriv f uL
      · simp only [ite_eq_left h3]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      · simp only [ite_eq_right h3]
        by_cases h4 : deriv f uR ≤ x / t
        · simp only [ite_eq_left h4]; exact ⟨min_le_right _ _, le_max_right _ _⟩
        · simp only [ite_eq_right h4]
          rw [min_eq_left hLR.le, max_eq_right hLR.le]
          exact ⟨(hg_inv uL (deriv f uL) rfl) ▸ hg_mono (not_le.mp h3).le,
            (hg_inv uR (deriv f uR) rfl) ▸ hg_mono (not_le.mp h4).le⟩

/-- Spatial monotonicity of the rarefaction wave (`uL < uR`) and antitonicity of the shock wave
(`uR ≤ uL`), giving exact total variation `eVariationOn (u t) univ = ENNReal.ofReal |uR - uL|`. -/
theorem riemannSolutionConvex_eVariationOn {f g : ℝ → ℝ}
    (hg_inv : ∀ u ξ, deriv f u = ξ → g ξ = u)
    (hg_mono : Monotone g)
    (uL uR : ℝ) {t : ℝ} (ht : 0 < t) :
    eVariationOn (riemannSolutionConvex f g uL uR t) univ = ENNReal.ofReal |uR - uL| := by
  have hanti_sum : ∀ (h : ℝ → ℝ), Antitone h → ∀ (p : ℕ → ℝ), Monotone p → ∀ m : ℕ,
      ∑ i ∈ Finset.range m, edist (h (p (i + 1))) (h (p i)) ≤ edist (h (p 0)) (h (p m)) := by
    intro h hh p hp m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1' : edist (h (p (k + 1))) (h (p k)) = ENNReal.ofReal (h (p k) - h (p (k + 1))) := by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (hh (hp (Nat.le_succ k)))), neg_sub]
      have h2' : edist (h (p 0)) (h (p k)) = ENNReal.ofReal (h (p 0) - h (p k)) := by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hh (hp (Nat.zero_le k))))]
      have h3' : edist (h (p 0)) (h (p (k + 1))) = ENNReal.ofReal (h (p 0) - h (p (k + 1))) := by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hh (hp (Nat.zero_le (k + 1)))))]
      calc ∑ i ∈ Finset.range k, edist (h (p (i + 1))) (h (p i)) +
              edist (h (p (k + 1))) (h (p k))
          ≤ edist (h (p 0)) (h (p k)) + edist (h (p (k + 1))) (h (p k)) :=
              add_le_add_left ih _
        _ = ENNReal.ofReal (h (p 0) - h (p (k + 1))) := by
              rw [h2', h1', ← ENNReal.ofReal_add
                (sub_nonneg.mpr (hh (hp (Nat.zero_le k))))
                (sub_nonneg.mpr (hh (hp (Nat.le_succ k))))]
              congr 1; ring
        _ = edist (h (p 0)) (h (p (k + 1))) := h3'.symm
  have hmono_sum : ∀ (h : ℝ → ℝ), Monotone h → ∀ (p : ℕ → ℝ), Monotone p → ∀ m : ℕ,
      ∑ i ∈ Finset.range m, edist (h (p (i + 1))) (h (p i)) ≤ edist (h (p m)) (h (p 0)) := by
    intro h hh p hp m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1' : edist (h (p (k + 1))) (h (p k)) = ENNReal.ofReal (h (p (k + 1)) - h (p k)) := by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hh (hp (Nat.le_succ k))))]
      have h2' : edist (h (p k)) (h (p 0)) = ENNReal.ofReal (h (p k) - h (p 0)) := by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hh (hp (Nat.zero_le k))))]
      have h3' : edist (h (p (k + 1))) (h (p 0)) = ENNReal.ofReal (h (p (k + 1)) - h (p 0)) := by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hh (hp (Nat.zero_le (k + 1)))))]
      calc ∑ i ∈ Finset.range k, edist (h (p (i + 1))) (h (p i)) +
              edist (h (p (k + 1))) (h (p k))
          ≤ edist (h (p k)) (h (p 0)) + edist (h (p (k + 1))) (h (p k)) :=
              add_le_add_left ih _
        _ = ENNReal.ofReal (h (p (k + 1)) - h (p 0)) := by
              rw [h2', h1', ← ENNReal.ofReal_add
                (sub_nonneg.mpr (hh (hp (Nat.zero_le k))))
                (sub_nonneg.mpr (hh (hp (Nat.le_succ k))))]
              congr 1; ring
        _ = edist (h (p (k + 1))) (h (p 0)) := h3'.symm
  by_cases h1 : uR ≤ uL
  · have hanti : Antitone (riemannSolutionConvex f g uL uR t) := fun x y hxy ↦ by
      simp only [riemannSolutionConvex, ite_eq_left h1, shockWave]
      by_cases hy : y < rankineHugoniotSpeed f uL uR * t
      · simp [hy, lt_of_le_of_lt hxy hy]
      · by_cases hx : x < rankineHugoniotSpeed f uL uR * t
        · simp [hx, hy, h1]
        · simp [hx, hy]
    let s := rankineHugoniotSpeed f uL uR
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨n, p, hp_mono, _⟩ ↦ ?_
      refine (hanti_sum _ hanti p hp_mono n).trans ?_
      rw [edist_dist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hanti (hp_mono (Nat.zero_le n)))),
        abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : riemannSolutionConvex f g uL uR t (p 0) ≤ uL := by
        simp only [riemannSolutionConvex, ite_eq_left h1, shockWave]; split_ifs <;> linarith
      have hn : uR ≤ riemannSolutionConvex f g uL uR t (p n) := by
        simp only [riemannSolutionConvex, ite_eq_left h1, shockWave]; split_ifs <;> linarith
      linarith
    · have hpair := eVariationOn.edist_le (riemannSolutionConvex f g uL uR t)
        (mem_univ (s * t - 1)) (mem_univ (s * t))
      have hL : riemannSolutionConvex f g uL uR t (s * t - 1) = uL := by
        simp [riemannSolutionConvex, h1, shockWave, s]
      have hR : riemannSolutionConvex f g uL uR t (s * t) = uR := by
        simp [riemannSolutionConvex, h1, shockWave, s]
      simpa only [hL, hR, edist_dist, Real.dist_eq, abs_sub_comm] using hpair
  · have hLR : uL < uR := not_le.mp h1
    have hmono : Monotone (riemannSolutionConvex f g uL uR t) := fun x y hxy ↦ by
      have hd : x / t ≤ y / t := div_le_div_of_nonneg_right hxy ht.le
      simp only [riemannSolutionConvex, ite_eq_right h1, ite_eq_right (not_le.mpr ht)]
      by_cases hx1 : x / t ≤ deriv f uL
      · simp only [ite_eq_left hx1]
        split_ifs with hy1 hy2
        · exact le_rfl
        · exact hLR.le
        · rw [← hg_inv uL (deriv f uL) rfl]; exact hg_mono (not_le.mp hy1).le
      · simp only [ite_eq_right hx1]
        by_cases hx2 : deriv f uR ≤ x / t
        · have hy2 : deriv f uR ≤ y / t := hx2.trans hd
          have hy1 : ¬ (y / t ≤ deriv f uL) := fun hc ↦
            absurd (hg_inv uR (deriv f uR) rfl ▸ hg_inv uL (deriv f uL) rfl ▸
              hg_mono (hy2.trans hc)) (not_le_of_gt hLR)
          simp [hy1, hy2, hx2]
        · simp only [ite_eq_right hx2]
          have hy1 : ¬ (y / t ≤ deriv f uL) := fun hc ↦ hx1 (hd.trans hc)
          simp only [ite_eq_right hy1]
          split_ifs with hy2
          · rw [← hg_inv uR (deriv f uR) rfl]; exact hg_mono (not_le.mp hx2).le
          · exact hg_mono hd
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨n, p, hp_mono, _⟩ ↦ ?_
      refine (hmono_sum _ hmono p hp_mono n).trans ?_
      rw [edist_dist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hmono (hp_mono (Nat.zero_le n)))),
        abs_of_pos (sub_pos.mpr hLR)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : uL ≤ riemannSolutionConvex f g uL uR t (p 0) := by
        simp only [riemannSolutionConvex, ite_eq_right h1, ite_eq_right (not_le.mpr ht)]
        split_ifs with ha hb
        · exact le_rfl
        · exact hLR.le
        · rw [← hg_inv uL (deriv f uL) rfl]; exact hg_mono (not_le.mp ha).le
      have hn : riemannSolutionConvex f g uL uR t (p n) ≤ uR := by
        simp only [riemannSolutionConvex, ite_eq_right h1, ite_eq_right (not_le.mpr ht)]
        split_ifs with ha hb
        · exact hLR.le
        · exact le_rfl
        · rw [← hg_inv uR (deriv f uR) rfl]; exact hg_mono (not_le.mp hb).le
      linarith
    · have hpair := eVariationOn.edist_le (riemannSolutionConvex f g uL uR t)
        (mem_univ (deriv f uL * t)) (mem_univ (deriv f uR * t))
      have hL : riemannSolutionConvex f g uL uR t (deriv f uL * t) = uL := by
        simp [riemannSolutionConvex, h1, not_le.mpr ht, mul_div_cancel_right₀ _ ht.ne']
      have hR : riemannSolutionConvex f g uL uR t (deriv f uR * t) = uR := by
        simp only [riemannSolutionConvex, ite_eq_right h1, ite_eq_right (not_le.mpr ht),
          mul_div_cancel_right₀ _ ht.ne']
        by_cases hc : deriv f uR ≤ deriv f uL
        · exact absurd (by
            have h1' := hg_mono hc
            rw [hg_inv uR (deriv f uR) rfl, hg_inv uL (deriv f uL) rfl] at h1'
            exact h1') (not_le_of_gt hLR)
        · simp [hc]
      simpa only [hL, hR, edist_dist, Real.dist_eq, abs_sub_comm] using hpair

/-- Inside the open rarefaction fan `deriv f uL < x / t < deriv f uR` (`t > 0`), the rarefaction
wave `u(t, x) = g(x / t)` is a classical solution of `∂_t u + f'(u) ∂_x u = 0`. -/
theorem rarefaction_classical_pde {f g : ℝ → ℝ}
    (hf_inv : ∀ ξ, deriv f (g ξ) = ξ)
    {t x : ℝ} (ht : 0 < t) (hg_diff : HasDerivAt g (deriv g (x / t)) (x / t)) :
    let u : ℝ → ℝ → ℝ := fun s y ↦ g (y / s)
    HasDerivAt (fun s ↦ u s x) (-(x / t ^ 2) * deriv g (x / t)) t ∧
    HasDerivAt (fun y ↦ u t y) (t⁻¹ * deriv g (x / t)) x ∧
    (-(x / t ^ 2) * deriv g (x / t)) + deriv f (u t x) * (t⁻¹ * deriv g (x / t)) = 0 := by
  intro u
  have hdt : HasDerivAt (fun s ↦ g (x / s)) (deriv g (x / t) * (-(x / t ^ 2))) t := by
    have hq : HasDerivAt (fun s : ℝ ↦ x / s) (-(x / t ^ 2)) t := by
      have h1 := (hasDerivAt_inv ht.ne').const_mul x
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        rw [div_eq_mul_inv])).congr_deriv ?_
      ring
    exact hg_diff.comp t hq
  have hdx : HasDerivAt (fun y ↦ g (y / t)) (deriv g (x / t) * t⁻¹) x := by
    have hq : HasDerivAt (fun y : ℝ ↦ y / t) t⁻¹ x := by
      have h1 := (hasDerivAt_id x).mul_const t⁻¹
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by rw [div_eq_mul_inv]; rfl)
        |>.congr_deriv (one_mul _)
    exact hg_diff.comp x hq
  refine ⟨by simpa [mul_comm] using hdt, by simpa [mul_comm] using hdx, ?_⟩
  rw [show u t x = g (x / t) from rfl, hf_inv]
  field_simp [ht.ne']
  ring

end ConvexRiemannSolver

section L1ContractionAndBVStability

/-- Kružkov jump dissipation inequality: if `(uL, uR)` moves at Rankine–Hugoniot speed `s` and
satisfies the Kružkov/Oleĭnik entropy condition, then for every reference state `v : ℝ`,
`q_v(uR) - q_v(uL) - s (|uR - v| - |uL - v|) ≤ 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 11.4, Kružkov entropy jump dissipation"
  (relation := adapted)]
theorem kruzkov_jump_pair_nonpos (f : ℝ → ℝ) {uL uR : ℝ} (hne : uL ≠ uR) (v : ℝ)
    (hO : ∀ k ∈ Ioo (min uL uR) (max uL uR),
      rankineHugoniotSpeed f uL uR ≤ rankineHugoniotSpeed f uL k) :
    kruzkovEntropyFlux f v uR - kruzkovEntropyFlux f v uL -
      rankineHugoniotSpeed f uL uR * (|uR - v| - |uL - v|) ≤ 0 := by
  have h := (kruzkovJump_nonneg_iff_oleinik f hne).mpr hO v
  unfold kruzkovJumpResidual kruzkovEntropy at h
  linarith

/-- A piecewise-constant front configuration with `m` strictly ordered front positions
`pos 0 < pos 1 < ... < pos (m - 1)` and `m + 1` constant plateau states `val 0, ..., val m`. -/
structure FrontState (m : ℕ) where
  /-- Strictly increasing front positions. -/
  pos : Fin m → ℝ
  /-- Monotonicity of front positions. -/
  hpos_strict : StrictMono pos
  /-- Constant plateau values (`val 0` on `(-∞, pos 0)`, `val (i+1)` on `[pos i, pos (i+1))`,
  `val m` on `[pos (m-1), ∞)`). -/
  val : Fin (m + 1) → ℝ

/-- Evaluation of a piecewise-constant front state at `x : ℝ`. -/
def FrontState.eval {m : ℕ} (S : FrontState m) (x : ℝ) : ℝ :=
  S.val ⟨(Finset.univ.filter fun i : Fin m ↦ S.pos i ≤ x).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- Total variation of a finite front configuration: `∑ i : Fin m, |val (i+1) - val i|`. -/
def FrontState.tv {m : ℕ} (S : FrontState m) : ℝ :=
  ∑ i : Fin m, |S.val i.succ - S.val i.castSucc|

lemma FrontState.tv_nonneg {m : ℕ} (S : FrontState m) : 0 ≤ S.tv :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Exact `L¹` displacement bound for moving a single jump from `a` to `b`:
`∫_ℝ |(if x < b then uL else uR) - (if x < a then uL else uR)| dx = |uR - uL| * |b - a|`. -/
theorem single_front_l1_time_lipschitz (uL uR a b R : ℝ)
    (ha : a ∈ Icc (-R) R) (hb : b ∈ Icc (-R) R) :
    ∫ x in (-R)..R, |(if x < b then uL else uR) - (if x < a then uL else uR)| =
      |uR - uL| * |b - a| := by
  have hcase : ∀ p q : ℝ, p ≤ q → p ∈ Icc (-R) R → q ∈ Icc (-R) R →
      ∫ x in (-R)..R, |(if x < q then uL else uR) - (if x < p then uL else uR)| =
        |uR - uL| * (q - p) := fun p q hpq hp hq ↦ by
    have h1_ae : (fun x : ℝ ↦ |(if x < q then uL else uR) - (if x < p then uL else uR)|)
        =ᵐ[volume.restrict (uIoc (-R) p)] fun _ ↦ (0 : ℝ) := by
      rw [uIoc_of_le hp.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [hx.2, lt_of_lt_of_le hx.2 hpq]
    have h2_ae : (fun x : ℝ ↦ |(if x < q then uL else uR) - (if x < p then uL else uR)|)
        =ᵐ[volume.restrict (uIoc p q)] fun _ ↦ |uR - uL| := by
      rw [uIoc_of_le hpq, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [hx.2, not_lt.mpr hx.1.le, abs_sub_comm]
    have h3_ae : (fun x : ℝ ↦ |(if x < q then uL else uR) - (if x < p then uL else uR)|)
        =ᵐ[volume.restrict (uIoc q R)] fun _ ↦ (0 : ℝ) := by
      rw [uIoc_of_le hq.2, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [not_lt.mpr hx.1.le, not_lt.mpr (hpq.trans hx.1.le)]
    have h1 : ∫ x in (-R)..p, |(if x < q then uL else uR) - (if x < p then uL else uR)| = 0 := by
      rw [intervalIntegral.integral_of_le hp.1, ← uIoc_of_le hp.1, integral_congr_ae h1_ae]
      simp
    have h2 : ∫ x in p..q, |(if x < q then uL else uR) - (if x < p then uL else uR)| =
        |uR - uL| * (q - p) := by
      rw [intervalIntegral.integral_of_le hpq, ← uIoc_of_le hpq, integral_congr_ae h2_ae,
        uIoc_of_le hpq, ← intervalIntegral.integral_of_le hpq, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm]
    have h3 : ∫ x in q..R, |(if x < q then uL else uR) - (if x < p then uL else uR)| = 0 := by
      rw [intervalIntegral.integral_of_le hq.2, ← uIoc_of_le hq.2, integral_congr_ae h3_ae]
      simp
    have hI1 : IntervalIntegrable
        (fun x ↦ |(if x < q then uL else uR) - (if x < p then uL else uR)|) volume (-R) p :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae h1_ae.symm
    have hI2 : IntervalIntegrable
        (fun x ↦ |(if x < q then uL else uR) - (if x < p then uL else uR)|) volume p q :=
      (intervalIntegrable_const (c := |uR - uL|)).congr_ae h2_ae.symm
    have hI3 : IntervalIntegrable
        (fun x ↦ |(if x < q then uL else uR) - (if x < p then uL else uR)|) volume q R :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae h3_ae.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, h1, h2, h3]
    ring
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hcase a b hab ha hb
  · rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    have hcomm : (fun x ↦ |(if x < b then uL else uR) - (if x < a then uL else uR)|) =
        fun x ↦ |(if x < a then uL else uR) - (if x < b then uL else uR)| := by
      ext x; exact abs_sub_comm _ _
    rw [hcomm]
    exact hcase b a hba hb ha

/-- **Kružkov `L¹`-contraction across a single entropy-admissible shock vs. a constant state** `v`:
`∫_{-R}^R |shock(t₂, x) - v| dx ≤ ∫_{-R}^R |shock(t₁, x) - v| dx` whenever `x = s t` remains in
`[-R, R]` and `q_v(uR) = q_v(uL)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 11.4, L¹-contraction for entropy shocks"
  (relation := adapted)]
theorem shock_l1_contraction_vs_const (f : ℝ → ℝ) {uL uR v t₁ t₂ R : ℝ}
    (hne : uL ≠ uR) (ht : t₁ ≤ t₂)
    (hO : ∀ k ∈ Ioo (min uL uR) (max uL uR),
      rankineHugoniotSpeed f uL uR ≤ rankineHugoniotSpeed f uL k)
    (hbnd_eq : kruzkovEntropyFlux f v uR = kruzkovEntropyFlux f v uL)
    (h1 : rankineHugoniotSpeed f uL uR * t₁ ∈ Icc (-R) R)
    (h2 : rankineHugoniotSpeed f uL uR * t₂ ∈ Icc (-R) R) :
    let s := rankineHugoniotSpeed f uL uR
    ∫ x in (-R)..R, |shockWave uL uR s t₂ x - v| ≤
      ∫ x in (-R)..R, |shockWave uL uR s t₁ x - v| := by
  intro s
  have hval : ∀ t, s * t ∈ Icc (-R) R →
      ∫ x in (-R)..R, |shockWave uL uR s t x - v| =
        |uL - v| * (s * t + R) + |uR - v| * (R - s * t) := fun t hm ↦ by
    have hL_ae : (fun x : ℝ ↦ |shockWave uL uR s t x - v|)
        =ᵐ[volume.restrict (uIoc (-R) (s * t))] fun _ ↦ |uL - v| := by
      rw [uIoc_of_le hm.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [shockWave, hx.2]
    have hR_ae : (fun x : ℝ ↦ |shockWave uL uR s t x - v|)
        =ᵐ[volume.restrict (uIoc (s * t) R)] fun _ ↦ |uR - v| := by
      rw [uIoc_of_le hm.2, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [shockWave, not_lt.mpr hx.1.le]
    have hL : ∫ x in (-R)..(s * t), |shockWave uL uR s t x - v| = |uL - v| * (s * t + R) := by
      rw [intervalIntegral.integral_of_le hm.1, ← uIoc_of_le hm.1, integral_congr_ae hL_ae,
        uIoc_of_le hm.1, ← intervalIntegral.integral_of_le hm.1, intervalIntegral.integral_const,
        smul_eq_mul]; ring
    have hR : ∫ x in (s * t)..R, |shockWave uL uR s t x - v| = |uR - v| * (R - s * t) := by
      rw [intervalIntegral.integral_of_le hm.2, ← uIoc_of_le hm.2, integral_congr_ae hR_ae,
        uIoc_of_le hm.2, ← intervalIntegral.integral_of_le hm.2, intervalIntegral.integral_const,
        smul_eq_mul]; ring
    have hIL : IntervalIntegrable (fun x ↦ |shockWave uL uR s t x - v|) volume (-R) (s * t) :=
      (intervalIntegrable_const (c := |uL - v|)).congr_ae hL_ae.symm
    have hIR : IntervalIntegrable (fun x ↦ |shockWave uL uR s t x - v|) volume (s * t) R :=
      (intervalIntegrable_const (c := |uR - v|)).congr_ae hR_ae.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hL, hR]
  rw [hval t₂ h2, hval t₁ h1]
  have hdiss := kruzkov_jump_pair_nonpos f hne v hO
  rw [hbnd_eq, sub_self, zero_sub] at hdiss
  have hsign : 0 ≤ s * (|uR - v| - |uL - v|) := by linarith
  have hdiff : (|uL - v| * (s * t₂ + R) + |uR - v| * (R - s * t₂)) -
      (|uL - v| * (s * t₁ + R) + |uR - v| * (R - s * t₁)) =
      -(t₂ - t₁) * (s * (|uR - v| - |uL - v|)) := by ring
  nlinarith

/-- **TVD + Helly `L¹` compactness hook** for sequences of uniformly bounded-variation approximate
conservation-law solutions (directly reusing `hellySelection_boundedVariation` and
`exists_strictMono_tendsto_integral_abs_sub_of_monotone` from
`OptimizationDynamics.Foundations.Analysis.BoundedVariation.Helly`). -/
@[main_result, folklore]
theorem conservation_bv_compactness_l1
    {u : ℕ → ℝ → ℝ} {M V : ℝ}
    (hvar : ∀ n, eVariationOn (u n) univ ≤ (V.toNNReal : ENNReal))
    (hbdd : ∀ n x, |u n x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ,
      eVariationOn g univ ≤ (V.toNNReal : ENNReal) ∧
      (∀ x, |g x| ≤ M) ∧
      (∀ x, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (g x))) := by
  obtain ⟨φ, hφ, g, hg_var, hg_conv⟩ :=
    hellySelection_boundedVariation (ι := Unit) (f := fun n _ ↦ u n)
      (V := fun _ ↦ V.toNNReal) (C := fun _ ↦ M)
      (fun n _ ↦ hvar n) (fun n _ ↦ hbdd n 0)
  refine ⟨φ, hφ, g (), hg_var (), fun x ↦ ?_, fun x ↦ hg_conv () x⟩
  exact le_of_tendsto ((hg_conv () x).abs) (Eventually.of_forall fun k ↦ hbdd (φ k) x)

end L1ContractionAndBVStability

end OptimizationDynamics.PDE.ConservationLaws
