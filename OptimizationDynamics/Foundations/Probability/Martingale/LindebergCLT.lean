/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.LevyConvergence
import OptimizationDynamics.Meta.Provenance

/-! # Triangular-array Lindeberg–Feller martingale central limit theorem

We prove the general triangular-array Lindeberg–Feller martingale central limit theorem
(Brown [brown1971]; Dvoretzky 1972; Hall & Heyde 1980, Theorem 3.2) without uniform boundedness:
for a triangular array of square-integrable martingale differences `ξ n j` (`j < k n`) on
arbitrary filtered probability spaces `(Ω n, mΩ n, μ n, ℱ n)`, if

1. the conditional variance sum `V n = ∑_{j < k n} E[(ξ n j)² | ℱ n j]` converges in probability
   to a deterministic `v : ℝ≥0` (zero variance `v = 0` is included), and
2. for every `ε > 0`, the **conditional Lindeberg sum**
   `L n ε = ∑_{j < k n} E[(ξ n j)² 1_{|ξ n j| > ε} | ℱ n j]` converges in probability to `0`
   (which is implied by the unconditional Lindeberg condition `E[L n ε] → 0`),

then `∑_{j < k n} ξ n j` converges in distribution to `gaussianReal 0 v`.

## Proof outline

For `a = v + 1`, stop the conditional variance predictably using
`I_{n,j} = 1_{∑_{i ≤ j} σ_{n,i}² ≤ a}` and set `η_{n,j} = I_{n,j} · ξ_{n,j}`.
Then `Ṽ_n = ∑_j E[η_{n,j}² | ℱ_{n,j}] ≤ a` deterministically, `P(S_n ≠ S̃_n) ≤ P(V_n > a) → 0`,
and bounded convergence converts conditional Lindeberg in probability into `E[L̃_n(ε)] → 0`.
The characteristic compensator `Z_{n,m} = exp(i t S̃_{n,m} + t² Ṽ_{n,m} / 2)` is uniformly bounded
by `exp(t² a / 2)`. Using the global quadratic-plus-cubic imaginary exponential bound and
`0 ≤ 1 - exp(q)(1 - q) ≤ (q² / 2) exp(q)` for all `q ≥ 0`, we show `E[Z_{n, k_n}] → 1`, replace
`exp(t² Ṽ_n / 2)` by `exp(t² v / 2)`, and conclude via Lévy's continuity theorem.

## References

* Brown, *Martingale Central Limit Theorems*, Ann. Math. Statist. 42(1), 1971.
* Hall & Heyde, *Martingale Limit Theory and Its Application*, Theorem 3.2, 1980.
* Dvoretzky, *Asymptotic Normality for Sums of Dependent Random Variables*, 1972.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Set
open scoped NNReal

namespace OptimizationDynamics

/-- Global imaginary exponential quadratic remainder:
for all `x ∈ ℝ`, `‖exp(i x) - (1 + i x - x² / 2)‖ ≤ 4 x²`. -/
theorem norm_exp_mul_I_sub_quadratic_global (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤
      4 * x ^ 2 := by
  by_cases hx : |x| ≤ 1
  · have hz : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by simpa using hx
    have h := Complex.exp_bound hz (n := 3) (by norm_num)
    have hp : (∑ k ∈ range 3, ((x : ℂ) * Complex.I) ^ k / k.factorial) =
        1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2 := by
      norm_num [sum_range_succ, mul_pow, Complex.I_sq, sub_eq_add_neg, neg_div]
    rw [hp] at h
    norm_num at h
    have hsq : |x| ^ 3 ≤ x ^ 2 := by
      have h1 : |x| ^ 3 = |x| ^ 2 * |x| := by ring
      have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg x, abs_nonneg x]
    nlinarith [sq_nonneg x]
  · have hx1 : 1 < |x| := lt_of_not_ge hx
    have h1 : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
    have h2 : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((x : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [h1]; norm_num
    have h3 : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
    have h4 : ‖(x : ℂ) ^ 2 / 2‖ = x ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      norm_num
    have htri : ‖Complex.exp ((x : ℂ) * Complex.I) -
        (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤ 2 + |x| + x ^ 2 / 2 := by
      calc ‖Complex.exp ((x : ℂ) * Complex.I) -
              (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖
          = ‖(Complex.exp ((x : ℂ) * Complex.I) - 1) - (x : ℂ) * Complex.I +
              (x : ℂ) ^ 2 / 2‖ := by congr 1; ring
        _ ≤ ‖(Complex.exp ((x : ℂ) * Complex.I) - 1) - (x : ℂ) * Complex.I‖ +
              ‖(x : ℂ) ^ 2 / 2‖ := norm_add_le _ _
        _ ≤ (‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ + ‖(x : ℂ) * Complex.I‖) +
              ‖(x : ℂ) ^ 2 / 2‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ 2 + |x| + x ^ 2 / 2 := by rw [h3, h4]; linarith
    have hx_le : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
    have h1_le : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
    linarith

/-- Lindeberg splitting bound for the imaginary exponential: for all `t, x ∈ ℝ` and `ε > 0`
with `|t| * ε ≤ 1`,
`‖exp(i t x) - (1 + i t x - t² x² / 2)‖ ≤ |t|³ ε x² + 4 t² x² · 1_{|x| > ε}`. -/
theorem norm_exp_mul_I_sub_quadratic_lindeberg {t ε : ℝ} (hε : 0 < ε) (htε : |t| * ε ≤ 1)
    (x : ℝ) :
    ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
        (1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2)‖ ≤
      |t| ^ 3 * ε * x ^ 2 + 4 * t ^ 2 * ({y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) x) := by
  by_cases hx : |x| ≤ ε
  · have htx : |t * x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hx (abs_nonneg t)).trans htε
    have hz : ‖((t * x : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by simpa using htx
    have h := Complex.exp_bound hz (n := 3) (by norm_num)
    have hp : (∑ k ∈ range 3, (((t * x : ℝ) : ℂ) * Complex.I) ^ k / k.factorial) =
        1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2 := by
      norm_num [sum_range_succ, mul_pow, Complex.I_sq, sub_eq_add_neg, neg_div]
    rw [hp] at h
    norm_num at h
    have hnot : x ∉ {y : ℝ | ε < |y|} := by simpa using hx
    simp only [Set.indicator_of_notMem hnot, mul_zero, add_zero]
    have hcube : |t * x| ^ 3 ≤ |t| ^ 3 * ε * x ^ 2 := by
      rw [abs_mul, mul_pow]
      have : |x| ^ 3 ≤ ε * x ^ 2 := by
        have h1 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
        rw [h1, sq_abs]
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      nlinarith [pow_nonneg (abs_nonneg t) 3]
    rw [show |t * x| = |t| * |x| from abs_mul t x] at hcube
    have h' : ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
        (1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2)‖ ≤
        (|t| * |x|) ^ 3 * (2 / 9) := by
      simpa only [Complex.ofReal_mul] using h
    linarith [show 0 ≤ (|t| * |x|) ^ 3 by positivity]
  · have hmem : x ∈ {y : ℝ | ε < |y|} := lt_of_not_ge hx
    simp only [Set.indicator_of_mem hmem]
    have hg := norm_exp_mul_I_sub_quadratic_global (t * x)
    have hpos : 0 ≤ |t| ^ 3 * ε * x ^ 2 := by positivity
    nlinarith [show (t * x) ^ 2 = t ^ 2 * x ^ 2 by ring]

/-- Global real compensation error bound: for all `q ≥ 0`,
`0 ≤ 1 - exp(q) (1 - q) ≤ (q² / 2) exp(q)`. -/
theorem abs_exp_mul_one_sub_sub_one_le_global {q : ℝ} (hq : 0 ≤ q) :
    |Real.exp q * (1 - q) - 1| ≤ q ^ 2 / 2 * Real.exp q := by
  let f : ℝ → ℝ := fun x ↦ 1 - Real.exp x * (1 - x)
  have hf_d : ∀ x, HasDerivAt f (x * Real.exp x) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y * (1 - y))
        (Real.exp x * (1 - x) + Real.exp x * (-1)) x :=
      (Real.hasDerivAt_exp x).mul hsub
    exact ((hasDerivAt_const x (1 : ℝ)).sub h1).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_d x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hf_d x).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        positivity)
  have hf_nn : 0 ≤ f q := by
    have h0 : f 0 = 0 := by simp [f]
    simpa [h0] using hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hq) hq
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 * Real.exp x - f x
  have hg_d : ∀ x, HasDerivAt g (x ^ 2 / 2 * Real.exp x) x := fun x ↦ by
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 * Real.exp y)
        (x * Real.exp x + x ^ 2 / 2 * Real.exp x) x :=
      hpow.mul (Real.hasDerivAt_exp x)
    exact (h1.sub (hf_d x)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_d x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by
        rw [(hg_d x).deriv]; positivity)
  have hg_nn : 0 ≤ g q := by
    have h0 : g 0 = 0 := by simp [g, f]
    simpa [h0] using hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hq) hq
  rw [show Real.exp q * (1 - q) - 1 = -f q by dsimp [f]; ring, abs_neg, abs_of_nonneg hf_nn]
  dsimp only [g] at hg_nn
  linarith

/-- One-step compensated characteristic bound for a single `L²`, conditionally centered increment
`X` with conditional variance `w = μ[X² | m]` and truncated conditional tail
`l ε = μ[X² 1_{|X| > ε} | m]`. -/
theorem condExp_compensated_characteristic_lindeberg {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {X : Ω → ℝ} (hX : StronglyMeasurable[mΩ] X) (hL2 : MemLp X 2 μ)
    (hc : μ[X | m] =ᵐ[μ] 0) {t ε : ℝ} (hε : 0 < ε) (htε : |t| * ε ≤ 1)
    {a : ℝ} (hw_le : ∀ᵐ ω ∂μ, μ[fun ω' ↦ (X ω') ^ 2 | m] ω ≤ a) :
    let w := μ[fun ω' ↦ (X ω') ^ 2 | m]
    let l := μ[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (X ω') | m]
    let q := fun ω ↦ t ^ 2 * w ω / 2
    ∀ᵐ ω ∂μ,
      ‖Complex.exp ((q ω : ℝ) : ℂ) *
          μ[fun ω' ↦ Complex.exp (((t * X ω' : ℝ) : ℂ) * Complex.I) | m] ω - 1‖ ≤
        Real.exp (t ^ 2 * a / 2) *
          (|t| ^ 3 * ε * w ω + 4 * t ^ 2 * l ω +
            t ^ 4 / 4 * ε ^ 2 * w ω + t ^ 4 * a / 4 * l ω) := by
  intro w l q
  have hX_int : Integrable X μ := hL2.integrable one_le_two
  have hX2_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := hL2.integrable_sq
  let tail : Ω → ℝ := fun ω ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (X ω)
  have htail_m : StronglyMeasurable[mΩ] tail := by
    have hs : MeasurableSet {y : ℝ | ε < |y|} :=
      measurableSet_lt measurable_const measurable_norm
    exact (((continuous_pow 2).measurable.indicator hs).comp hX.measurable).stronglyMeasurable
  have htail_int : Integrable tail μ :=
    hX2_int.mono' htail_m.aestronglyMeasurable (.of_forall fun ω ↦ by
      dsimp only [tail]
      by_cases h : |X ω| > ε
      · simp [Set.indicator_of_mem (show X ω ∈ {y : ℝ | ε < |y|} from h)]
      · simp [Set.indicator_of_notMem (show X ω ∉ {y : ℝ | ε < |y|} from h), sq_nonneg])
  let ψ : Ω → ℂ := fun ω ↦ Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I)
  let poly : Ω → ℂ := fun ω ↦
    1 + ((t * X ω : ℝ) : ℂ) * Complex.I - ((t * X ω : ℝ) : ℂ) ^ 2 / 2
  have hψ_int : Integrable ψ μ :=
    Integrable.of_bound
      ((Complex.continuous_exp.comp_stronglyMeasurable
        ((Complex.continuous_ofReal.comp_stronglyMeasurable (hX.const_mul t)).mul_const
          Complex.I)).aestronglyMeasurable) 1
      (.of_forall fun ω ↦ by simp [ψ, Complex.norm_exp])
  have hlin_int : Integrable (fun ω ↦ ((t * X ω : ℝ) : ℂ) * Complex.I) μ :=
    ((Complex.ofRealCLM.integrable_comp (hX_int.const_mul t)).mul_const Complex.I)
  have hquad_int : Integrable (fun ω ↦ ((t * X ω : ℝ) : ℂ) ^ 2 / 2) μ := by
    have h1 : Integrable (fun ω ↦ ((t ^ 2 / 2 * (X ω) ^ 2 : ℝ) : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (hX2_int.const_mul (t ^ 2 / 2))
    exact h1.congr (.of_forall fun ω ↦ by push_cast; ring)
  have hpoly_int : Integrable poly μ :=
    ((integrable_const (1 : ℂ)).add hlin_int).sub hquad_int
  let err : Ω → ℝ := fun ω ↦ |t| ^ 3 * ε * (X ω) ^ 2 + 4 * t ^ 2 * tail ω
  have herr_int : Integrable err μ :=
    (hX2_int.const_mul (|t| ^ 3 * ε)).add (htail_int.const_mul (4 * t ^ 2))
  -- Conditional expectation of `poly` equals `1 - q`.
  have hce_poly : μ[poly | m] =ᵐ[μ] fun ω ↦ 1 - (q ω : ℂ) := by
    have hsub := condExp_sub ((integrable_const (1 : ℂ)).add hlin_int) hquad_int m
    have hadd := condExp_add (integrable_const (1 : ℂ)) hlin_int m
    have hone := condExp_const (μ := μ) hm (1 : ℂ)
    have hce_lin : μ[fun ω ↦ ((t * X ω : ℝ) : ℂ) * Complex.I | m] =ᵐ[μ] 0 := by
      have hof : μ[fun ω ↦ ((t * X ω : ℝ) : ℂ) | m] =ᵐ[μ]
          fun ω ↦ ((μ[fun ω' ↦ t * X ω' | m] ω : ℝ) : ℂ) := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.comp_condExp_comm (m := m) (hX_int.const_mul t)).symm
      have hI := condExp_bilin_of_stronglyMeasurable_right (μ := μ) (m := m)
        (ContinuousLinearMap.mul ℝ ℂ) (stronglyMeasurable_const (b := Complex.I))
        hlin_int (Complex.ofRealCLM.integrable_comp (hX_int.const_mul t))
      have h3 := condExp_smul (μ := μ) t X m
      filter_upwards [hI, hof, h3, hc] with ω h1w h2w h3w hcw
      change μ[fun ω' ↦ ((t * X ω' : ℝ) : ℂ) * Complex.I | m] ω = 0
      change μ[fun ω' ↦ ((t * X ω' : ℝ) : ℂ) * Complex.I | m] ω =
        μ[fun ω' ↦ ((t * X ω' : ℝ) : ℂ) | m] ω * Complex.I at h1w
      rw [h1w, h2w]
      change μ[fun ω' ↦ t * X ω' | m] ω = t * μ[X | m] ω at h3w
      rw [h3w, hcw]; simp
    have hce_quad : μ[fun ω ↦ ((t * X ω : ℝ) : ℂ) ^ 2 / 2 | m] =ᵐ[μ] fun ω ↦ (q ω : ℂ) := by
      have hre : (fun ω ↦ ((t * X ω : ℝ) : ℂ) ^ 2 / 2) =
          fun ω ↦ ((t ^ 2 / 2 * (X ω) ^ 2 : ℝ) : ℂ) := by ext ω; push_cast; ring
      rw [hre]
      have hof : μ[fun ω ↦ ((t ^ 2 / 2 * (X ω) ^ 2 : ℝ) : ℂ) | m] =ᵐ[μ]
          fun ω ↦ ((μ[fun ω' ↦ t ^ 2 / 2 * (X ω') ^ 2 | m] ω : ℝ) : ℂ) := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.comp_condExp_comm (m := m) (hX2_int.const_mul (t ^ 2 / 2))).symm
      have hsm := condExp_smul (μ := μ) (t ^ 2 / 2) (fun ω ↦ (X ω) ^ 2) m
      filter_upwards [hof, hsm] with ω h1w h2w
      change μ[fun ω' ↦ ((t ^ 2 / 2 * (X ω') ^ 2 : ℝ) : ℂ) | m] ω = (q ω : ℂ)
      rw [h1w]
      change μ[fun ω' ↦ t ^ 2 / 2 * (X ω') ^ 2 | m] ω = t ^ 2 / 2 * w ω at h2w
      rw [h2w]; dsimp only [q]; push_cast; ring
    filter_upwards [hsub, hadd, hce_lin, hce_quad] with ω hs ha hl hq'
    change μ[((fun _ ↦ (1 : ℂ)) + fun ω' ↦ ((t * X ω' : ℝ) : ℂ) * Complex.I) -
      fun ω' ↦ ((t * X ω' : ℝ) : ℂ) ^ 2 / 2 | m] ω = 1 - (q ω : ℂ)
    rw [hs]
    change μ[(fun _ ↦ (1 : ℂ)) + fun ω' ↦ ((t * X ω' : ℝ) : ℂ) * Complex.I | m] ω -
      μ[fun ω' ↦ ((t * X ω' : ℝ) : ℂ) ^ 2 / 2 | m] ω = 1 - (q ω : ℂ)
    rw [ha]
    change μ[fun _ : Ω ↦ (1 : ℂ) | m] ω +
      μ[fun ω' ↦ ((t * X ω' : ℝ) : ℂ) * Complex.I | m] ω -
      μ[fun ω' ↦ ((t * X ω' : ℝ) : ℂ) ^ 2 / 2 | m] ω = 1 - (q ω : ℂ)
    rw [hone, hl, hq']
    simp
  -- Conditional expectation norm bound on `ψ - poly` via dense rational rotations.
  have hce_diff : ∀ᵐ ω ∂μ, ‖μ[ψ | m] ω - (1 - (q ω : ℂ))‖ ≤
      |t| ^ 3 * ε * w ω + 4 * t ^ 2 * l ω := by
    have hnorm : ∀ᵐ ω ∂μ, ‖μ[ψ - poly | m] ω‖ ≤ μ[fun ω' ↦ ‖(ψ - poly) ω'‖ | m] ω := by
      have hf_int : Integrable (ψ - poly) μ := hψ_int.sub hpoly_int
      have hrat (r : ℚ) : ∀ᵐ ω ∂μ,
          (Complex.exp (-(r : ℂ) * Complex.I) * μ[ψ - poly | m] ω).re ≤
            μ[fun ω' ↦ ‖(ψ - poly) ω'‖ | m] ω := by
        let φr : ℂ →L[ℝ] ℝ :=
          Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-(r : ℂ) * Complex.I)))
        have hcomm : (fun ω ↦ φr (μ[ψ - poly | m] ω)) =ᵐ[μ] μ[fun ω ↦ φr ((ψ - poly) ω) | m] :=
          φr.comp_condExp_comm (m := m) hf_int
        have hmono := condExp_mono (m := m) (φr.integrable_comp hf_int) hf_int.norm
          (.of_forall fun ω ↦ by
            change (Complex.exp (-(r : ℂ) * Complex.I) * (ψ - poly) ω).re ≤ ‖(ψ - poly) ω‖
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, show ‖Complex.exp (-(r : ℂ) * Complex.I)‖ = 1 by
              simp [Complex.norm_exp], one_mul])
        filter_upwards [hcomm, hmono] with ω h1 h2
        exact h1.trans_le h2
      filter_upwards [ae_all_iff.mpr hrat] with ω hω
      let z : ℂ := μ[ψ - poly | m] ω
      let θ : ℝ := Complex.arg z
      have hcont : Continuous (fun x : ℝ ↦ (Complex.exp (-(x : ℂ) * Complex.I) * z).re) := by
        fun_prop
      have hall : ∀ x : ℝ, (Complex.exp (-(x : ℂ) * Complex.I) * z).re ≤
          μ[fun ω' ↦ ‖(ψ - poly) ω'‖ | m] ω := by
        intro x
        exact Rat.denseRange_cast.induction_on x
          (isClosed_le hcont continuous_const) hω
      have hval := hall θ
      have hre_eq : (Complex.exp (-(θ : ℂ) * Complex.I) * z).re = ‖z‖ := by
        have hz : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
        conv_lhs => rw [hz]
        have : Complex.exp (-(θ : ℂ) * Complex.I) *
            ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (‖z‖ : ℂ) := by
          rw [mul_left_comm, ← Complex.exp_add]
          simp
        rw [this, Complex.ofReal_re]
      linarith
    have hmono := condExp_mono (m := m) (hψ_int.sub hpoly_int).norm herr_int
      (.of_forall fun ω ↦ norm_exp_mul_I_sub_quadratic_lindeberg hε htε (X ω))
    have hsub := condExp_sub hψ_int hpoly_int m
    have hadd := condExp_add (hX2_int.const_mul (|t| ^ 3 * ε)) (htail_int.const_mul (4 * t ^ 2)) m
    have hsm1 := condExp_smul (μ := μ) (|t| ^ 3 * ε) (fun ω ↦ (X ω) ^ 2) m
    have hsm2 := condExp_smul (μ := μ) (4 * t ^ 2) tail m
    filter_upwards [hnorm, hmono, hsub, hce_poly, hadd, hsm1, hsm2]
      with ω hn hmn hsb hp ha hs1 hs2
    have heq : μ[ψ - poly | m] ω = μ[ψ | m] ω - (1 - (q ω : ℂ)) := by
      rw [hsb]; change μ[ψ | m] ω - μ[poly | m] ω = _; rw [hp]
    rw [← heq]
    refine hn.trans (hmn.trans ?_)
    change μ[(fun x ↦ |t| ^ 3 * ε * (X x) ^ 2) + fun x ↦ 4 * t ^ 2 * tail x | m] ω ≤ _
    rw [ha]
    change μ[(|t| ^ 3 * ε) • fun x ↦ (X x) ^ 2 | m] ω + μ[(4 * t ^ 2) • tail | m] ω ≤ _
    rw [hs1, hs2]
    rfl
  -- Pointwise split of `w ≤ ε² + l`.
  have hw_split : ∀ᵐ ω ∂μ, w ω ≤ ε ^ 2 + l ω := by
    have hpw : ∀ ω, (X ω) ^ 2 ≤ ε ^ 2 + tail ω := by
      intro ω; dsimp only [tail]
      by_cases h : |X ω| > ε
      · simp [Set.indicator_of_mem (show X ω ∈ {y : ℝ | ε < |y|} from h), sq_nonneg]
      · simp [Set.indicator_of_notMem (show X ω ∉ {y : ℝ | ε < |y|} from h)]
        nlinarith [sq_abs (X ω), not_lt.mp h, abs_nonneg (X ω)]
    have hmono := condExp_mono (m := m) hX2_int ((integrable_const (ε ^ 2)).add htail_int)
      (.of_forall hpw)
    have hadd := condExp_add (integrable_const (ε ^ 2)) htail_int m
    have hcst := condExp_const (μ := μ) hm (ε ^ 2)
    filter_upwards [hmono, hadd] with ω h1 h2
    rw [h2] at h1
    simpa [hcst] using h1
  have hw_nn : ∀ᵐ ω ∂μ, 0 ≤ w ω := condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (X ω))
  have hl_nn : ∀ᵐ ω ∂μ, 0 ≤ l ω := condExp_nonneg (.of_forall fun ω ↦ by
    dsimp only [tail]
    by_cases h : |X ω| > ε
    · simp [Set.indicator_of_mem (show X ω ∈ {y : ℝ | ε < |y|} from h), sq_nonneg]
    · simp [Set.indicator_of_notMem (show X ω ∉ {y : ℝ | ε < |y|} from h)])
  filter_upwards [hce_diff, hw_le, hw_split, hw_nn, hl_nn] with ω hdω hwa hws hw0 hl0
  have hq0 : 0 ≤ q ω := by dsimp [q]; positivity
  have hqa : q ω ≤ t ^ 2 * a / 2 := by dsimp [q]; gcongr
  have hq_sq : q ω ^ 2 / 2 ≤ t ^ 4 / 4 * ε ^ 2 * w ω + t ^ 4 * a / 4 * l ω := by
    have h1 : q ω ^ 2 / 2 = (t ^ 2 / 2 * w ω) * (q ω / 2) := by dsimp [q]; ring
    have h2 : q ω / 2 ≤ t ^ 2 * (ε ^ 2 + l ω) / 4 := by dsimp [q]; nlinarith [sq_nonneg t]
    have h3 : q ω / 2 ≤ t ^ 2 * a / 4 := by linarith
    have h5 : w ω * (q ω / 2) ≤ ε ^ 2 * (q ω / 2) + l ω * (q ω / 2) := by
      nlinarith [hws]
    have h6 : ε ^ 2 * (q ω / 2) ≤ ε ^ 2 * (t ^ 2 * w ω / 4) := by dsimp [q]; nlinarith
    have h7 : l ω * (q ω / 2) ≤ l ω * (t ^ 2 * a / 4) := mul_le_mul_of_nonneg_left h3 hl0
    nlinarith [sq_nonneg t]
  have hreal : ‖Complex.exp (q ω : ℂ) * (1 - (q ω : ℂ)) - 1‖ ≤
      q ω ^ 2 / 2 * Real.exp (q ω) := by
    have heq : Complex.exp (q ω : ℂ) * (1 - (q ω : ℂ)) - 1 =
        ((Real.exp (q ω) * (1 - q ω) - 1 : ℝ) : ℂ) := by
      simp [Complex.ofReal_exp]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_exp_mul_one_sub_sub_one_le_global hq0
  have hexp_le : Real.exp (q ω) ≤ Real.exp (t ^ 2 * a / 2) := Real.exp_le_exp.mpr hqa
  calc
    ‖Complex.exp (q ω : ℂ) * μ[ψ | m] ω - 1‖
        = ‖Complex.exp (q ω : ℂ) * (μ[ψ | m] ω - (1 - (q ω : ℂ))) +
            (Complex.exp (q ω : ℂ) * (1 - (q ω : ℂ)) - 1)‖ := by congr 1; ring
    _ ≤ ‖Complex.exp (q ω : ℂ) * (μ[ψ | m] ω - (1 - (q ω : ℂ)))‖ +
          ‖Complex.exp (q ω : ℂ) * (1 - (q ω : ℂ)) - 1‖ := norm_add_le _ _
    _ ≤ Real.exp (q ω) * (|t| ^ 3 * ε * w ω + 4 * t ^ 2 * l ω) +
          Real.exp (q ω) * (q ω ^ 2 / 2) := by
        refine add_le_add ?_ (by linarith)
        rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_left hdω (Real.exp_pos _).le
    _ = Real.exp (q ω) * (|t| ^ 3 * ε * w ω + 4 * t ^ 2 * l ω + q ω ^ 2 / 2) := by ring
    _ ≤ Real.exp (t ^ 2 * a / 2) *
          (|t| ^ 3 * ε * w ω + 4 * t ^ 2 * l ω +
            (t ^ 4 / 4 * ε ^ 2 * w ω + t ^ 4 * a / 4 * l ω)) := by
        refine mul_le_mul hexp_le (by linarith) ?_ (Real.exp_pos _).le
        positivity
    _ = Real.exp (t ^ 2 * a / 2) *
          (|t| ^ 3 * ε * w ω + 4 * t ^ 2 * l ω +
            t ^ 4 / 4 * ε ^ 2 * w ω + t ^ 4 * a / 4 * l ω) := by ring

/-- **Row-wise compensator error bound** for a finite sequence of `L²` martingale differences
with deterministically bounded total predictable variance `V_k ≤ a`. -/
theorem martingale_compensator_error_lindeberg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {η : ℕ → Ω → ℝ} {k : ℕ} {a : ℝ} (_ha : 0 ≤ a)
    (hη : ∀ j < k, StronglyMeasurable[ℱ (j + 1)] (η j))
    (hL2 : ∀ j < k, MemLp (η j) 2 μ)
    (hc : ∀ j < k, μ[η j | ℱ j] =ᵐ[μ] 0)
    (hV_bdd : ∀ᵐ ω ∂μ, ∑ j ∈ range k, μ[fun ω' ↦ (η j ω') ^ 2 | ℱ j] ω ≤ a)
    {t ε : ℝ} (hε : 0 < ε) (htε : |t| * ε ≤ 1) :
    let V := fun ω ↦ ∑ j ∈ range k, μ[fun ω' ↦ (η j ω') ^ 2 | ℱ j] ω
    let L := fun ω ↦ ∑ j ∈ range k,
      μ[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η j ω') | ℱ j] ω
    ‖(∫ ω, Complex.exp (((t * ∑ j ∈ range k, η j ω : ℝ) : ℂ) * Complex.I +
        ((t ^ 2 * V ω / 2 : ℝ) : ℂ)) ∂μ) - 1‖ ≤
      Real.exp (t ^ 2 * a) *
        ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * a +
          (4 * t ^ 2 + t ^ 4 * a / 4) * ∫ ω, L ω ∂μ) := by
  intro V L
  let w : ℕ → Ω → ℝ := fun j ω ↦ μ[fun ω' ↦ (η j ω') ^ 2 | ℱ j] ω
  let l : ℕ → Ω → ℝ := fun j ω ↦
    μ[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η j ω') | ℱ j] ω
  let Z : ℕ → Ω → ℂ := fun m ω ↦
    Complex.exp (((t * ∑ j ∈ range m, η j ω : ℝ) : ℂ) * Complex.I +
      ((t ^ 2 * (∑ j ∈ range m, w j ω) / 2 : ℝ) : ℂ))
  have hw_nn (j : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ w j ω :=
    condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (η j ω))
  have hV_mono (m : ℕ) (hm : m ≤ k) : ∀ᵐ ω ∂μ, ∑ j ∈ range m, w j ω ≤ a := by
    filter_upwards [hV_bdd, ae_all_iff.mpr hw_nn] with ω hω hnn
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      fun j _ _ ↦ hnn j).trans hω
  have hZ_norm (m : ℕ) (hm : m ≤ k) : ∀ᵐ ω ∂μ, ‖Z m ω‖ ≤ Real.exp (t ^ 2 * a / 2) := by
    filter_upwards [hV_mono m hm] with ω hω
    change ‖Complex.exp _‖ ≤ _
    rw [Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add]
    exact Real.exp_le_exp.mpr (by gcongr)
  have hZ_sm (m : ℕ) (hm : m ≤ k) : StronglyMeasurable[ℱ m] (Z m) := by
    have hS : StronglyMeasurable[ℱ m] (fun ω ↦ ∑ j ∈ range m, η j ω) :=
      (range m).stronglyMeasurable_fun_sum fun j hj ↦
        (hη j (lt_of_lt_of_le (mem_range.mp hj) hm)).mono (ℱ.mono (mem_range.mp hj))
    have hVm : StronglyMeasurable[ℱ m] (fun ω ↦ ∑ j ∈ range m, w j ω) :=
      (range m).stronglyMeasurable_fun_sum fun j hj ↦
        (stronglyMeasurable_condExp (μ := μ) (m := ℱ j)
          (f := fun ω' ↦ (η j ω') ^ 2)).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hj)))
    exact Complex.continuous_exp.comp_stronglyMeasurable
      (((Complex.continuous_ofReal.comp_stronglyMeasurable (hS.const_mul t)).mul_const
          Complex.I).add
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          ((hVm.const_mul (t ^ 2)).div stronglyMeasurable_const)))
  have hZ_int (m : ℕ) (hm : m ≤ k) : Integrable (Z m) μ :=
    Integrable.of_bound ((hZ_sm m hm).mono (ℱ.le m)).aestronglyMeasurable
      (Real.exp (t ^ 2 * a / 2)) (hZ_norm m hm)
  have hstep (j : ℕ) (hj : j < k) :
      ‖(∫ ω, Z (j + 1) ω ∂μ) - (∫ ω, Z j ω ∂μ)‖ ≤
        Real.exp (t ^ 2 * a) *
          ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * ∫ ω, w j ω ∂μ +
            (4 * t ^ 2 + t ^ 4 * a / 4) * ∫ ω, l j ω ∂μ) := by
    let ψ : Ω → ℂ := fun ω ↦ Complex.exp (((t * η j ω : ℝ) : ℂ) * Complex.I)
    let q : Ω → ℝ := fun ω ↦ t ^ 2 * w j ω / 2
    let H : Ω → ℂ := fun ω ↦ Z j ω * Complex.exp (q ω : ℂ)
    have hH_sm : StronglyMeasurable[ℱ j] H :=
      (hZ_sm j hj.le).mul (Complex.continuous_exp.comp_stronglyMeasurable
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          (((stronglyMeasurable_condExp (μ := μ) (m := ℱ j)
            (f := fun ω' ↦ (η j ω') ^ 2)).const_mul (t ^ 2)).div stronglyMeasurable_const)))
    have hsucc : ∀ ω, Z (j + 1) ω = H ω * ψ ω := fun ω ↦ by
      dsimp only [Z, H, ψ, q]
      rw [sum_range_succ, sum_range_succ, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hψ_int : Integrable ψ μ :=
      Integrable.of_bound
        ((Complex.continuous_exp.comp_stronglyMeasurable
          ((Complex.continuous_ofReal.comp_stronglyMeasurable
            (((hη j hj).mono (ℱ.le (j + 1))).const_mul t)).mul_const
              Complex.I)).aestronglyMeasurable)
        1 (.of_forall fun ω ↦ by simp [ψ, Complex.norm_exp])
    have hHP_int : Integrable (fun ω ↦ H ω * ψ ω) μ :=
      (hZ_int (j + 1) hj).congr (.of_forall hsucc)
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (μ := μ) (m := ℱ j)
      (ContinuousLinearMap.mul ℝ ℂ) hH_sm.aestronglyMeasurable hHP_int hψ_int
    have hIc : Integrable (fun ω ↦ H ω * μ[ψ | ℱ j] ω) μ :=
      integrable_condExp.congr hpull
    have hdiff : (∫ ω, Z (j + 1) ω ∂μ) - (∫ ω, Z j ω ∂μ) =
        ∫ ω, Z j ω * (Complex.exp (q ω : ℂ) * μ[ψ | ℱ j] ω - 1) ∂μ := by
      have hnext : ∫ ω, Z (j + 1) ω ∂μ = ∫ ω, H ω * μ[ψ | ℱ j] ω ∂μ := by
        calc ∫ ω, Z (j + 1) ω ∂μ
            = ∫ ω, H ω * ψ ω ∂μ := integral_congr_ae (.of_forall hsucc)
          _ = ∫ ω, μ[fun ω' ↦ H ω' * ψ ω' | ℱ j] ω ∂μ := (integral_condExp (ℱ.le j)).symm
          _ = ∫ ω, H ω * μ[ψ | ℱ j] ω ∂μ := integral_congr_ae hpull
      rw [hnext, ← integral_sub hIc (hZ_int j hj.le)]
      congr 1; funext ω; dsimp only [H]; ring
    rw [hdiff]
    have hwj_le : ∀ᵐ ω ∂μ, w j ω ≤ a := by
      filter_upwards [hV_bdd, ae_all_iff.mpr hw_nn] with ω hω hnn
      exact (Finset.single_le_sum (fun i _ ↦ hnn i) (mem_range.mpr hj)).trans hω
    have hlocal := condExp_compensated_characteristic_lindeberg (ℱ.le j)
      ((hη j hj).mono (ℱ.le (j + 1))) (hL2 j hj) (hc j hj) hε htε hwj_le
    let rhs : Ω → ℝ := fun ω ↦
      Real.exp (t ^ 2 * a) *
        ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * w j ω +
          (4 * t ^ 2 + t ^ 4 * a / 4) * l j ω)
    have hrhs_int : Integrable rhs μ :=
      ((integrable_condExp.const_mul (|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2)).add
        (integrable_condExp.const_mul (4 * t ^ 2 + t ^ 4 * a / 4))).const_mul _
    have hpt : ∀ᵐ ω ∂μ, ‖Z j ω * (Complex.exp (q ω : ℂ) * μ[ψ | ℱ j] ω - 1)‖ ≤ rhs ω := by
      filter_upwards [hZ_norm j hj.le, hlocal] with ω hZω hlω
      rw [norm_mul]
      calc ‖Z j ω‖ * ‖Complex.exp (q ω : ℂ) * μ[ψ | ℱ j] ω - 1‖
          ≤ Real.exp (t ^ 2 * a / 2) *
              (Real.exp (t ^ 2 * a / 2) *
                (|t| ^ 3 * ε * w j ω + 4 * t ^ 2 * l j ω +
                  t ^ 4 / 4 * ε ^ 2 * w j ω + t ^ 4 * a / 4 * l j ω)) :=
            mul_le_mul hZω hlω (norm_nonneg _) (Real.exp_pos _).le
        _ = rhs ω := by
            dsimp only [rhs]
            rw [← mul_assoc, ← Real.exp_add]
            have : t ^ 2 * a / 2 + t ^ 2 * a / 2 = t ^ 2 * a := by ring
            rw [this]; ring
    calc ‖∫ ω, Z j ω * (Complex.exp (q ω : ℂ) * μ[ψ | ℱ j] ω - 1) ∂μ‖
        ≤ ∫ ω, ‖Z j ω * (Complex.exp (q ω : ℂ) * μ[ψ | ℱ j] ω - 1)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, rhs ω ∂μ :=
          integral_mono_ae ((hIc.sub (hZ_int j hj.le)).congr (.of_forall fun ω ↦ by
            dsimp only [H, Pi.sub_apply]; ring)).norm hrhs_int hpt
      _ = Real.exp (t ^ 2 * a) *
            ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * ∫ ω, w j ω ∂μ +
              (4 * t ^ 2 + t ^ 4 * a / 4) * ∫ ω, l j ω ∂μ) := by
          dsimp only [rhs]
          rw [integral_const_mul,
              integral_add (integrable_condExp.const_mul _) (integrable_condExp.const_mul _),
              integral_const_mul, integral_const_mul]
  -- Telescope over `j < k`.
  have htel : (∫ ω, Z k ω ∂μ) - 1 = ∑ j ∈ range k, ((∫ ω, Z (j + 1) ω ∂μ) - (∫ ω, Z j ω ∂μ)) := by
    rw [Finset.sum_range_sub (fun j ↦ ∫ ω, Z j ω ∂μ) k]
    simp [Z]
  change ‖(∫ ω, Z k ω ∂μ) - 1‖ ≤ _
  rw [htel]
  calc ‖∑ j ∈ range k, ((∫ ω, Z (j + 1) ω ∂μ) - (∫ ω, Z j ω ∂μ))‖
      ≤ ∑ j ∈ range k, ‖(∫ ω, Z (j + 1) ω ∂μ) - (∫ ω, Z j ω ∂μ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range k, Real.exp (t ^ 2 * a) *
          ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * ∫ ω, w j ω ∂μ +
            (4 * t ^ 2 + t ^ 4 * a / 4) * ∫ ω, l j ω ∂μ) :=
        Finset.sum_le_sum fun j hj ↦ hstep j (mem_range.mp hj)
    _ = Real.exp (t ^ 2 * a) *
          ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * (∑ j ∈ range k, ∫ ω, w j ω ∂μ) +
            (4 * t ^ 2 + t ^ 4 * a / 4) * (∑ j ∈ range k, ∫ ω, l j ω ∂μ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = Real.exp (t ^ 2 * a) *
          ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * (∫ ω, V ω ∂μ) +
            (4 * t ^ 2 + t ^ 4 * a / 4) * (∫ ω, L ω ∂μ)) := by
        congr 1; congr 1
        · congr 1; exact (integral_finsetSum _ fun j _ ↦ integrable_condExp).symm
        · congr 1; exact (integral_finsetSum _ fun j _ ↦ integrable_condExp).symm
    _ ≤ Real.exp (t ^ 2 * a) *
          ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * a +
            (4 * t ^ 2 + t ^ 4 * a / 4) * ∫ ω, L ω ∂μ) := by
        have hV_int : ∫ ω, V ω ∂μ ≤ a :=
          (integral_mono_ae (integrable_finsetSum _ fun j _ ↦ integrable_condExp)
            (integrable_const a) hV_bdd).trans_eq (by simp)
        gcongr

/-- **Triangular-array Lindeberg–Feller martingale central limit theorem.**
For a sequence of filtered probability spaces `(Ω n, mΩ n, μ n, ℱ n)`, row lengths `k n`,
and `L²` conditionally centered martingale differences `ξ n j` (`j < k n`):
if the actual conditional variance sum `V n = ∑_{j < k n} E[(ξ n j)² | ℱ n j]` converges in
probability to `v : ℝ≥0` (including `v = 0`) and the **conditional Lindeberg sum**
`∑_{j < k n} E[(ξ n j)² 1_{|ξ n j| > ε} | ℱ n j]` converges in probability to `0` for every
`ε > 0`, then `∑_{j < k n} ξ n j` converges in distribution to `gaussianReal 0 v`.
No uniform boundedness of increments is required. -/
@[main_result, folklore]
theorem triangular_martingale_lindeberg_clt
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ℱ : ∀ n, Filtration ℕ (mΩ n))
    (k : ℕ → ℕ)
    (ξ : ∀ n, ℕ → Ω n → ℝ)
    (hmeas : ∀ n j, j < k n → StronglyMeasurable[ℱ n (j + 1)] (ξ n j))
    (hL2 : ∀ n j, j < k n → MemLp (ξ n j) 2 (μ n))
    (hc : ∀ n j, j < k n → (μ n)[ξ n j | ℱ n j] =ᵐ[μ n] 0)
    (v : ℝ≥0)
    (hvar : ∀ δ > 0, Tendsto (fun n ↦ (μ n).real
      {ω | δ ≤ |(∑ j ∈ range (k n), (μ n)[fun ω' ↦ (ξ n j ω') ^ 2 | ℱ n j] ω) - (v : ℝ)|})
      atTop (𝓝 0))
    (hlind : ∀ ε > 0, ∀ δ > 0, Tendsto (fun n ↦ (μ n).real
      {ω | δ ≤ ∑ j ∈ range (k n),
        (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω') | ℱ n j] ω})
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ ∑ j ∈ range (k n), ξ n j ω)
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 v) := by
  let S : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ j ∈ range (k n), ξ n j ω
  let σ2 : ∀ n, ℕ → Ω n → ℝ := fun n j ω ↦ (μ n)[fun ω' ↦ (ξ n j ω') ^ 2 | ℱ n j] ω
  let V : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ j ∈ range (k n), σ2 n j ω
  have hSm (n : ℕ) : AEMeasurable (S n) (μ n) :=
    ((range (k n)).stronglyMeasurable_fun_sum fun j hj ↦
      (hmeas n j (mem_range.mp hj)).mono ((ℱ n).le (j + 1))).measurable.aemeasurable
  apply TendstoInDistribution.of_tendsto_charFun hSm (by fun_prop)
  intro t
  let a : ℝ := (v : ℝ) + 1
  have ha_pos : 0 < a := by dsimp [a]; positivity
  -- Predictably stopped increments `η n j = I n j * ξ n j`.
  let I : ∀ n, ℕ → Ω n → ℝ := fun n j ω ↦
    if ∑ i ∈ range (j + 1), σ2 n i ω ≤ a then 1 else 0
  let η : ∀ n, ℕ → Ω n → ℝ := fun n j ω ↦ I n j ω * ξ n j ω
  have hI_sm (n j : ℕ) : StronglyMeasurable[ℱ n j] (I n j) := by
    have hsum : StronglyMeasurable[ℱ n j] (fun ω ↦ ∑ i ∈ range (j + 1), σ2 n i ω) :=
      (range (j + 1)).stronglyMeasurable_fun_sum fun i hi ↦
        (stronglyMeasurable_condExp (μ := μ n) (m := ℱ n i)
          (f := fun ω' ↦ (ξ n i ω') ^ 2)).mono
          ((ℱ n).mono (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    exact (Measurable.ite (measurableSet_le hsum.measurable measurable_const)
      measurable_const measurable_const).stronglyMeasurable
  have hI_bdd (n j : ℕ) (ω : Ω n) : ‖I n j ω‖ ≤ 1 := by
    dsimp only [I]; split_ifs <;> norm_num
  have hη_sm (n j : ℕ) (hj : j < k n) : StronglyMeasurable[ℱ n (j + 1)] (η n j) :=
    ((hI_sm n j).mono ((ℱ n).mono (Nat.le_succ j))).mul (hmeas n j hj)
  have hη_L2 (n j : ℕ) (hj : j < k n) : MemLp (η n j) 2 (μ n) :=
    (hL2 n j hj).norm.mono' ((hη_sm n j hj).mono ((ℱ n).le (j + 1))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |I n j ω| * |ξ n j ω| ≤ 1 * |ξ n j ω| :=
              mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hI_bdd n j ω)
                (abs_nonneg _)
          _ = |ξ n j ω| := one_mul _
          _ = ‖ξ n j ω‖ := (Real.norm_eq_abs _).symm)
  have hη_c (n j : ℕ) (hj : j < k n) : (μ n)[η n j | ℱ n j] =ᵐ[μ n] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hI_sm n j)
      ((hη_L2 n j hj).integrable one_le_two) ((hL2 n j hj).integrable one_le_two)
    filter_upwards [hpull, hc n j hj] with ω h1 h2
    change (μ n)[I n j * ξ n j | ℱ n j] ω = 0
    rw [h1]
    change I n j ω * (μ n)[ξ n j | ℱ n j] ω = 0
    rw [h2]; simp
  have hη_var (n j : ℕ) (hj : j < k n) :
      (μ n)[fun ω' ↦ (η n j ω') ^ 2 | ℱ n j] =ᵐ[μ n] fun ω ↦ I n j ω * σ2 n j ω := by
    have hsq : (fun ω ↦ (η n j ω) ^ 2) = I n j * fun ω ↦ (ξ n j ω) ^ 2 := by
      ext ω; dsimp only [η, I, Pi.mul_apply]; split_ifs <;> simp
    rw [hsq]
    exact condExp_mul_of_stronglyMeasurable_left (hI_sm n j)
      ((hη_L2 n j hj).integrable_sq.congr (.of_forall fun ω ↦ by
        dsimp only [η, I, Pi.mul_apply]; split_ifs <;> simp))
      (hL2 n j hj).integrable_sq
  let S' : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ j ∈ range (k n), η n j ω
  let V' : ∀ n, Ω n → ℝ := fun n ω ↦
    ∑ j ∈ range (k n), (μ n)[fun ω' ↦ (η n j ω') ^ 2 | ℱ n j] ω
  have hσ2_nn (n j : ℕ) : ∀ᵐ ω ∂(μ n), 0 ≤ σ2 n j ω :=
    condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (ξ n j ω))
  have hV'_bdd (n : ℕ) : ∀ᵐ ω ∂(μ n), V' n ω ≤ a := by
    have hvar_all (j : ℕ) : ∀ᵐ ω ∂(μ n),
        j < k n → (μ n)[fun ω' ↦ (η n j ω') ^ 2 | ℱ n j] ω = I n j ω * σ2 n j ω := by
      by_cases hj : j < k n
      · exact (hη_var n j hj).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ (hj h).elim
    filter_upwards [ae_all_iff.mpr hvar_all, ae_all_iff.mpr (hσ2_nn n)] with ω hvar_eq hnn
    have hsum_eq : V' n ω = ∑ j ∈ range (k n), I n j ω * σ2 n j ω :=
      Finset.sum_congr rfl fun j hj ↦ hvar_eq j (mem_range.mp hj)
    rw [hsum_eq]
    by_cases hex : ∃ j ∈ range (k n), a < ∑ i ∈ range (j + 1), σ2 n i ω
    · classical
      let j0 := Nat.find (show ∃ j, a < ∑ i ∈ range (j + 1), σ2 n i ω from
        let ⟨j, _, hj⟩ := hex; ⟨j, hj⟩)
      have hj0_spec : a < ∑ i ∈ range (j0 + 1), σ2 n i ω :=
        Nat.find_spec (show ∃ j, a < ∑ i ∈ range (j + 1), σ2 n i ω from
          let ⟨j, _, hj⟩ := hex; ⟨j, hj⟩)
      have hsum_le : ∑ j ∈ range (k n), I n j ω * σ2 n j ω =
          ∑ j ∈ range (min j0 (k n)), σ2 n j ω := by
        calc ∑ j ∈ range (k n), I n j ω * σ2 n j ω
            = ∑ j ∈ range (k n), if j < j0 then σ2 n j ω else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hlt : j < j0
              · have hle : ∑ i ∈ range (j + 1), σ2 n i ω ≤ a :=
                  le_of_not_gt (Nat.find_min _ hlt)
                simp [I, hle, hlt]
              · have hgt : a < ∑ i ∈ range (j + 1), σ2 n i ω :=
                  lt_of_lt_of_le hj0_spec (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.range_mono (by omega)) fun i _ _ ↦ hnn i)
                simp [I, not_le_of_gt hgt, hlt]
          _ = ∑ j ∈ (range (k n)).filter (· < j0), σ2 n j ω := by
              rw [Finset.sum_filter]
          _ = ∑ j ∈ range (min j0 (k n)), σ2 n j ω := by
              congr 1; ext j; simp [Finset.mem_range, lt_min_iff, and_comm]
      rw [hsum_le]
      cases hj0 : j0 with
      | zero => simpa using ha_pos.le
      | succ m =>
        have hle_m : ∑ i ∈ range (m + 1), σ2 n i ω ≤ a :=
          le_of_not_gt (Nat.find_min _ (by omega : m < j0))
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : min (m + 1) (k n) ≤ m + 1)) fun i _ _ ↦ hnn i).trans hle_m
    · push Not at hex
      have hsum_eq' : ∑ j ∈ range (k n), I n j ω * σ2 n j ω = V n ω :=
        Finset.sum_congr rfl fun j hj ↦ by simp [I, hex j hj]
      rw [hsum_eq']
      by_cases hk0 : k n = 0
      · simp [V, hk0, ha_pos.le]
      · exact hex (k n - 1) (mem_range.mpr (by omega)) |> fun h ↦ by
          simpa [V, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using h
  -- On `{V n ≤ a}`, both `S' n = S n` and `V' n = V n` a.e.
  have hagree (n : ℕ) : ∀ᵐ ω ∂(μ n), V n ω ≤ a → S' n ω = S n ω ∧ V' n ω = V n ω := by
    have hvar_all (j : ℕ) : ∀ᵐ ω ∂(μ n),
        j < k n → (μ n)[fun ω' ↦ (η n j ω') ^ 2 | ℱ n j] ω = I n j ω * σ2 n j ω := by
      by_cases hj : j < k n
      · exact (hη_var n j hj).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ (hj h).elim
    filter_upwards [ae_all_iff.mpr hvar_all, ae_all_iff.mpr (hσ2_nn n)] with ω hvar_eq hnn hVa
    have htr : ∀ j ∈ range (k n), I n j ω = 1 := fun j hj ↦ by
      have hle : ∑ i ∈ range (j + 1), σ2 n i ω ≤ V n ω :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (mem_range.mp hj)) fun i _ _ ↦ hnn i
      simp [I, hle.trans hVa]
    refine ⟨Finset.sum_congr rfl fun j hj ↦ by simp [η, htr j hj],
      Finset.sum_congr rfl fun j hj ↦ by rw [hvar_eq j (mem_range.mp hj), htr j hj, one_mul]⟩
  -- Tail probability `P(V n > a) → 0`.
  have hVa_tail : Tendsto (fun n ↦ (μ n).real {ω | a < V n ω}) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
      measureReal_mono fun ω hω ↦ by
        change 1 ≤ |V n ω - (v : ℝ)|
        have hlt : 1 < V n ω - (v : ℝ) := by
          change (v : ℝ) + 1 < V n ω at hω
          linarith
        rw [abs_of_pos (by linarith)]; exact hlt.le) (hvar 1 zero_lt_one)
  -- Helper: `E[L̃ n ε] → 0` for every `ε > 0` by splitting on `{L n ε < δ}` and `{L n ε ≥ δ}`.
  have hL'_tendsto (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ ∫ ω, ∑ j ∈ range (k n),
        (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η n j ω') | ℱ n j] ω ∂(μ n))
        atTop (𝓝 0) := by
    let L' : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ j ∈ range (k n),
      (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η n j ω') | ℱ n j] ω
    let L : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ j ∈ range (k n),
      (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω') | ℱ n j] ω
    rw [Metric.tendsto_atTop]
    intro γ hγ
    have hδ_pos : 0 < γ / 2 := half_pos hγ
    have hprob := (hlind ε hε (γ / 2) hδ_pos).eventually
      (gt_mem_nhds (div_pos hδ_pos ha_pos))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hprob
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hL'_nn : ∀ᵐ ω ∂(μ n), 0 ≤ L' n ω := by
      have hj (j : ℕ) : ∀ᵐ ω ∂(μ n),
          0 ≤ (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η n j ω') | ℱ n j] ω :=
        condExp_nonneg (.of_forall fun ω ↦ by
          by_cases h : |η n j ω| > ε
          · simp [Set.indicator_of_mem (show η n j ω ∈ {y : ℝ | ε < |y|} from h), sq_nonneg]
          · simp [Set.indicator_of_notMem (show η n j ω ∉ {y : ℝ | ε < |y|} from h)])
      filter_upwards [ae_all_iff.mpr hj] with ω hω
      exact Finset.sum_nonneg fun j _ ↦ hω j
    have hL'_le_V' : ∀ᵐ ω ∂(μ n), L' n ω ≤ V' n ω := by
      have hj (j : ℕ) : ∀ᵐ ω ∂(μ n), j < k n →
          (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η n j ω') | ℱ n j] ω ≤
          (μ n)[fun ω' ↦ (η n j ω') ^ 2 | ℱ n j] ω := by
        by_cases hjk : j < k n
        · refine (condExp_mono
            ((hη_L2 n j hjk).integrable_sq.mono'
              ((((continuous_pow 2).measurable.indicator
                (measurableSet_lt measurable_const measurable_norm)).comp
                ((hη_sm n j hjk).mono ((ℱ n).le (j + 1))).measurable).aestronglyMeasurable)
              (.of_forall fun ω ↦ by
                by_cases h : |η n j ω| > ε
                · simp [Set.indicator_of_mem (show η n j ω ∈ {y : ℝ | ε < |y|} from h)]
                · simp [Set.indicator_of_notMem (show η n j ω ∉ {y : ℝ | ε < |y|} from h),
                    sq_nonneg]))
            (hη_L2 n j hjk).integrable_sq
            (.of_forall fun ω ↦ by
              by_cases h : |η n j ω| > ε
              · simp [Set.indicator_of_mem (show η n j ω ∈ {y : ℝ | ε < |y|} from h)]
              · simp [Set.indicator_of_notMem (show η n j ω ∉ {y : ℝ | ε < |y|} from h),
                  sq_nonneg])).mono
            fun _ h _ ↦ h
        · exact .of_forall fun _ h ↦ (hjk h).elim
      filter_upwards [ae_all_iff.mpr hj] with ω hω
      exact Finset.sum_le_sum fun j hjm ↦ hω j (mem_range.mp hjm)
    have hL'_le_L : ∀ᵐ ω ∂(μ n), L' n ω ≤ L n ω := by
      have hj (j : ℕ) : ∀ᵐ ω ∂(μ n), j < k n →
          (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η n j ω') | ℱ n j] ω ≤
          (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω') | ℱ n j] ω := by
        by_cases hjk : j < k n
        · have hpw : ∀ ω, {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (η n j ω) ≤
              {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω) := fun ω ↦ by
            dsimp only [η, I]
            split_ifs
            · simp
            · simp only [zero_mul]
              have h0not : (0 : ℝ) ∉ {y : ℝ | ε < |y|} := by
                change ¬ε < |(0 : ℝ)|; simp [hε.le]
              rw [Set.indicator_of_notMem h0not]
              by_cases h2 : ξ n j ω ∈ {y : ℝ | ε < |y|}
              · simp [Set.indicator_of_mem h2, sq_nonneg]
              · simp [Set.indicator_of_notMem h2]
          refine (condExp_mono
            ((hη_L2 n j hjk).integrable_sq.mono'
              ((((continuous_pow 2).measurable.indicator
                (measurableSet_lt measurable_const measurable_norm)).comp
                ((hη_sm n j hjk).mono ((ℱ n).le (j + 1))).measurable).aestronglyMeasurable)
              (.of_forall fun ω ↦ by
                by_cases h : |η n j ω| > ε
                · simp [Set.indicator_of_mem (show η n j ω ∈ {y : ℝ | ε < |y|} from h)]
                · simp [Set.indicator_of_notMem (show η n j ω ∉ {y : ℝ | ε < |y|} from h),
                    sq_nonneg]))
            ((hL2 n j hjk).integrable_sq.mono'
              ((((continuous_pow 2).measurable.indicator
                (measurableSet_lt measurable_const measurable_norm)).comp
                ((hmeas n j hjk).mono ((ℱ n).le (j + 1))).measurable).aestronglyMeasurable)
              (.of_forall fun ω ↦ by
                by_cases h : |ξ n j ω| > ε
                · simp [Set.indicator_of_mem (show ξ n j ω ∈ {y : ℝ | ε < |y|} from h)]
                · simp [Set.indicator_of_notMem (show ξ n j ω ∉ {y : ℝ | ε < |y|} from h),
                    sq_nonneg]))
            (.of_forall hpw)).mono fun _ h _ ↦ h
        · exact .of_forall fun _ h ↦ (hjk h).elim
      filter_upwards [ae_all_iff.mpr hj] with ω hω
      exact Finset.sum_le_sum fun j hjm ↦ hω j (mem_range.mp hjm)
    let B : Set (Ω n) := {ω | γ / 2 ≤ L n ω}
    have hBm : MeasurableSet B :=
      measurableSet_le measurable_const
        (Finset.measurable_sum (range (k n)) fun j _ ↦
          (stronglyMeasurable_condExp (μ := μ n) (m := ℱ n j)).measurable.mono
            ((ℱ n).le j) le_rfl)
    have hpw_dom : ∀ᵐ ω ∂(μ n), L' n ω ≤ γ / 2 + B.indicator (fun _ ↦ a) ω := by
      filter_upwards [hL'_le_V', hV'_bdd n, hL'_le_L] with ω h1 h2 h3
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]; linarith
      · simp only [Set.indicator_of_notMem hω, add_zero]
        have : L n ω < γ / 2 := lt_of_not_ge hω
        linarith
    have hL'_int : Integrable (L' n) (μ n) :=
      integrable_finsetSum _ fun j _ ↦ integrable_condExp
    have hdom_int : Integrable (fun ω ↦ γ / 2 + B.indicator (fun _ ↦ a) ω) (μ n) :=
      (integrable_const _).add ((integrable_const a).indicator hBm)
    rw [abs_of_nonneg (integral_nonneg_of_ae hL'_nn)]
    calc ∫ ω, L' n ω ∂(μ n)
        ≤ ∫ ω, (γ / 2 + B.indicator (fun _ ↦ a) ω) ∂(μ n) :=
          integral_mono_ae hL'_int hdom_int hpw_dom
      _ = γ / 2 + a * (μ n).real B := by
          rw [integral_add (integrable_const _) ((integrable_const a).indicator hBm),
              integral_indicator hBm, setIntegral_const]
          simp [mul_comm]
      _ < γ / 2 + a * (γ / 2 / a) := by
          have := hN n hn
          nlinarith
      _ = γ := by field_simp [ha_pos.ne']; ring
  -- Step 1: Compensated characteristic expectation `E[Z n] → 1`.
  let g : ∀ n, Ω n → ℂ := fun n ω ↦ Complex.exp (((t * S' n ω : ℝ) : ℂ) * Complex.I)
  let φ : ℝ → ℂ := fun x ↦ Complex.exp ((t ^ 2 * x / 2 : ℝ) : ℂ)
  let Z : ∀ n, Ω n → ℂ := fun n ω ↦ g n ω * φ (V' n ω)
  have hcomp_tendsto : Tendsto (fun n ↦ ∫ ω, Z n ω ∂(μ n)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro γ hγ
    let C1 : ℝ := Real.exp (t ^ 2 * a) * (|t| ^ 3 + t ^ 4 / 4) * a
    let C2 : ℝ := Real.exp (t ^ 2 * a) * (4 * t ^ 2 + t ^ 4 * a / 4)
    let ε : ℝ := min (1 / (|t| + 1)) (γ / (2 * (C1 + 1)))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le1 : ε ≤ 1 := by
      have : 1 / (|t| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [abs_nonneg t]) (by positivity)
      exact (min_le_left _ _).trans this
    have htε : |t| * ε ≤ 1 := by
      calc |t| * ε ≤ |t| * (1 / (|t| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg t)
        _ = |t| / (|t| + 1) := by ring
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hC1ε : Real.exp (t ^ 2 * a) * ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * a) < γ / 2 := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      have h1 : Real.exp (t ^ 2 * a) * ((|t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * a) ≤ C1 * ε := by
        dsimp only [C1]
        have : |t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2 ≤ (|t| ^ 3 + t ^ 4 / 4) * ε := by
          nlinarith [pow_nonneg (sq_nonneg t) 2]
        have heq_r : Real.exp (t ^ 2 * a) * (|t| ^ 3 + t ^ 4 / 4) * a * ε =
            Real.exp (t ^ 2 * a) * (((|t| ^ 3 + t ^ 4 / 4) * ε) * a) := by ring
        rw [heq_r]
        gcongr
      have h2 : ε ≤ γ / (2 * (C1 + 1)) := min_le_right _ _
      have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
      have h3 : C1 * ε < (C1 + 1) * (γ / (2 * (C1 + 1))) := by
        calc C1 * ε ≤ C1 * (γ / (2 * (C1 + 1))) := mul_le_mul_of_nonneg_left h2 hC1_nn
          _ < (C1 + 1) * (γ / (2 * (C1 + 1))) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have h4 : (C1 + 1) * (γ / (2 * (C1 + 1))) = γ / 2 := by
        field_simp [show C1 + 1 ≠ 0 by linarith]
      linarith
    have hL_ev := ((hL'_tendsto ε hε_pos).const_mul C2).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using half_pos hγ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hL_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hZeq : Z n = fun ω ↦ Complex.exp (((t * S' n ω : ℝ) : ℂ) * Complex.I +
        ((t ^ 2 * V' n ω / 2 : ℝ) : ℂ)) := by
      ext ω; simp [Z, g, φ, Complex.exp_add]
    rw [hZeq]
    have hbd := martingale_compensator_error_lindeberg ha_pos.le (hη_sm n) (hη_L2 n) (hη_c n)
      (hV'_bdd n) hε_pos htε
    have hL_lt := hN n hn
    dsimp only [C2] at hL_lt
    linarith
  -- Step 2: Replace `φ (V' n ω)` by `φ (v : ℝ)` using `V' n → v` in probability.
  have hreplace : Tendsto (fun n ↦ ∫ ω, g n ω * (φ (V' n ω) - φ (v : ℝ)) ∂(μ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro γ hγ
    have hcont : ContinuousAt φ (v : ℝ) := (by dsimp [φ]; fun_prop : Continuous φ).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (γ / 2) (half_pos hγ)
    let M : ℝ := Real.exp (t ^ 2 * a / 2) + ‖φ (v : ℝ)‖
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hprob_v :=
      (hvar δ hδ_pos).eventually (gt_mem_nhds (div_pos (half_pos hγ) (mul_pos two_pos hM_pos)))
    have hprob_a :=
      hVa_tail.eventually (gt_mem_nhds (div_pos (half_pos hγ) (mul_pos two_pos hM_pos)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hprob_v.and hprob_a)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, sub_zero]
    obtain ⟨hv_lt, ha_lt⟩ := hN n hn
    let B1 : Set (Ω n) := {ω | δ ≤ |V n ω - (v : ℝ)|}
    let B2 : Set (Ω n) := {ω | a < V n ω}
    have hB1m : MeasurableSet B1 :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((Finset.measurable_sum (range (k n)) fun j _ ↦
            (stronglyMeasurable_condExp (μ := μ n) (m := ℱ n j)).measurable.mono
              ((ℱ n).le j) le_rfl).sub measurable_const))
    have hB2m : MeasurableSet B2 :=
      measurableSet_lt measurable_const
        (Finset.measurable_sum (range (k n)) fun j _ ↦
          (stronglyMeasurable_condExp (μ := μ n) (m := ℱ n j)).measurable.mono
            ((ℱ n).le j) le_rfl)
    have hdom_int : Integrable (fun ω ↦ γ / 2 + (B1 ∪ B2).indicator (fun _ ↦ M) ω) (μ n) :=
      (integrable_const _).add ((integrable_const M).indicator (hB1m.union hB2m))
    have hpt : ∀ᵐ ω ∂(μ n), ‖g n ω * (φ (V' n ω) - φ (v : ℝ))‖ ≤
        γ / 2 + (B1 ∪ B2).indicator (fun _ ↦ M) ω := by
      filter_upwards [hagree n, hV'_bdd n] with ω hag hVb
      rw [norm_mul, show ‖g n ω‖ = 1 by simp [g, Complex.norm_exp], one_mul]
      by_cases hω : ω ∈ B1 ∪ B2
      · simp only [Set.indicator_of_mem hω]
        have hφ_le : ‖φ (V' n ω)‖ ≤ Real.exp (t ^ 2 * a / 2) := by
          dsimp only [φ]; rw [Complex.norm_exp, Complex.ofReal_re]
          exact Real.exp_le_exp.mpr (by gcongr)
        have hsub : ‖φ (V' n ω) - φ (v : ℝ)‖ ≤ M :=
          (norm_sub_le _ _).trans (by dsimp [M]; linarith)
        linarith
      · simp only [Set.indicator_of_notMem hω, add_zero]
        have hnot1 : |V n ω - (v : ℝ)| < δ := lt_of_not_ge (fun h ↦ hω (Or.inl h))
        have hnot2 : V n ω ≤ a := le_of_not_gt (fun h ↦ hω (Or.inr h))
        rw [(hag hnot2).2]
        simpa [dist_eq_norm] using (hδ (by simpa [Real.dist_eq] using hnot1)).le
    have hmeas_union : (μ n).real (B1 ∪ B2) ≤ (μ n).real B1 + (μ n).real B2 :=
      measureReal_union_le B1 B2
    calc ‖∫ ω, g n ω * (φ (V' n ω) - φ (v : ℝ)) ∂(μ n)‖
        ≤ ∫ ω, ‖g n ω * (φ (V' n ω) - φ (v : ℝ))‖ ∂(μ n) := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (γ / 2 + (B1 ∪ B2).indicator (fun _ ↦ M) ω) ∂(μ n) :=
          integral_mono_ae
            (Integrable.of_bound
              (((Complex.continuous_exp.comp_stronglyMeasurable
                ((Complex.continuous_ofReal.comp_stronglyMeasurable
                  (((range (k n)).stronglyMeasurable_fun_sum fun j hj ↦
                    (hη_sm n j (mem_range.mp hj)).mono ((ℱ n).le (j + 1))).const_mul t)).mul_const
                    Complex.I)).mul
                (((by dsimp [φ]; fun_prop : Continuous φ).comp_stronglyMeasurable
                  ((range (k n)).stronglyMeasurable_fun_sum fun j _ ↦
                    (stronglyMeasurable_condExp (μ := μ n) (m := ℱ n j)).mono
                      ((ℱ n).le j))).sub stronglyMeasurable_const)).aestronglyMeasurable)
              M (by
                filter_upwards [hV'_bdd n] with ω hVb
                change ‖g n ω * (φ (V' n ω) - φ (v : ℝ))‖ ≤ M
                rw [norm_mul, show ‖g n ω‖ = 1 by simp [g, Complex.norm_exp], one_mul]
                have hφ_le : ‖φ (V' n ω)‖ ≤ Real.exp (t ^ 2 * a / 2) := by
                  dsimp only [φ]; rw [Complex.norm_exp, Complex.ofReal_re]
                  exact Real.exp_le_exp.mpr (by gcongr)
                exact (norm_sub_le _ _).trans (by dsimp [M]; linarith))).norm
            hdom_int hpt
      _ = γ / 2 + M * (μ n).real (B1 ∪ B2) := by
          rw [integral_add (integrable_const _) ((integrable_const M).indicator (hB1m.union hB2m)),
              integral_indicator (hB1m.union hB2m), setIntegral_const]
          simp [mul_comm]
      _ < γ := by
          have : M * (μ n).real (B1 ∪ B2) < γ / 2 := by
            calc M * (μ n).real (B1 ∪ B2)
                ≤ M * ((μ n).real B1 + (μ n).real B2) :=
                  mul_le_mul_of_nonneg_left hmeas_union hM_pos.le
              _ < M * (γ / 2 / (2 * M) + γ / 2 / (2 * M)) := by
                  gcongr
              _ = γ / 2 := by field_simp [hM_pos.ne']; ring
          linarith
  -- Step 3: Conclude `E[g n] → exp(-v t² / 2)`.
  have hg_int (n : ℕ) : Integrable (g n) (μ n) :=
    Integrable.of_bound
      ((Complex.continuous_exp.comp_stronglyMeasurable
        ((Complex.continuous_ofReal.comp_stronglyMeasurable
          (((range (k n)).stronglyMeasurable_fun_sum fun j hj ↦
            (hη_sm n j (mem_range.mp hj)).mono ((ℱ n).le (j + 1))).const_mul t)).mul_const
            Complex.I)).aestronglyMeasurable)
      1 (.of_forall fun ω ↦ by simp [g, Complex.norm_exp])
  have hZ_int (n : ℕ) : Integrable (Z n) (μ n) :=
    Integrable.of_bound
      (((Complex.continuous_exp.comp_stronglyMeasurable
        ((Complex.continuous_ofReal.comp_stronglyMeasurable
          (((range (k n)).stronglyMeasurable_fun_sum fun j hj ↦
            (hη_sm n j (mem_range.mp hj)).mono ((ℱ n).le (j + 1))).const_mul t)).mul_const
            Complex.I)).mul
        ((by dsimp [φ]; fun_prop : Continuous φ).comp_stronglyMeasurable
          ((range (k n)).stronglyMeasurable_fun_sum fun j _ ↦
            (stronglyMeasurable_condExp (μ := μ n) (m := ℱ n j)).mono
              ((ℱ n).le j)))).aestronglyMeasurable)
      (Real.exp (t ^ 2 * a / 2)) (by
        filter_upwards [hV'_bdd n] with ω hVb
        rw [norm_mul, show ‖g n ω‖ = 1 by simp [g, Complex.norm_exp], one_mul]
        dsimp only [φ]; rw [Complex.norm_exp, Complex.ofReal_re]
        exact Real.exp_le_exp.mpr (by gcongr))
  have heq (n : ℕ) : ∫ ω, g n ω * (φ (V' n ω) - φ (v : ℝ)) ∂(μ n) =
      (∫ ω, Z n ω ∂(μ n)) - φ (v : ℝ) * ∫ ω, g n ω ∂(μ n) := by
    calc ∫ ω, g n ω * (φ (V' n ω) - φ (v : ℝ)) ∂(μ n)
        = ∫ ω, Z n ω - φ (v : ℝ) * g n ω ∂(μ n) := by
          congr 1; funext ω; dsimp only [Z]; ring
      _ = (∫ ω, Z n ω ∂(μ n)) - φ (v : ℝ) * ∫ ω, g n ω ∂(μ n) := by
          rw [integral_sub (hZ_int n) ((hg_int n).const_mul _), integral_const_mul]
  have hweighted : Tendsto (fun n ↦ φ (v : ℝ) * ∫ ω, g n ω ∂(μ n)) atTop (𝓝 1) := by
    simpa only [heq, sub_sub_cancel, sub_zero] using hcomp_tendsto.sub hreplace
  have hg_lim : Tendsto (fun n ↦ ∫ ω, g n ω ∂(μ n)) atTop (𝓝 (φ (v : ℝ))⁻¹) := by
    have hne : φ (v : ℝ) ≠ 0 := Complex.exp_ne_zero _
    simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] using
      hweighted.const_mul (φ (v : ℝ))⁻¹
  -- Step 4: Replace `S' n` by `S n` using `P(S' n ≠ S n) ≤ P(V n > a) → 0`.
  have hswap : Tendsto (fun n ↦
      (∫ ω, Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) ∂(μ n)) - ∫ ω, g n ω ∂(μ n))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using hVa_tail.const_mul 2)
    have hS_int : Integrable (fun ω ↦ Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I)) (μ n) :=
      Integrable.of_bound
        ((Complex.continuous_exp.comp_stronglyMeasurable
          ((Complex.continuous_ofReal.comp_stronglyMeasurable
            (((range (k n)).stronglyMeasurable_fun_sum fun j hj ↦
              (hmeas n j (mem_range.mp hj)).mono ((ℱ n).le (j + 1))).const_mul t)).mul_const
              Complex.I)).aestronglyMeasurable)
        1 (.of_forall fun ω ↦ by simp [Complex.norm_exp])
    rw [← integral_sub hS_int (hg_int n)]
    let B : Set (Ω n) := {ω | a < V n ω}
    have hBm : MeasurableSet B :=
      measurableSet_lt measurable_const
        (Finset.measurable_sum (range (k n)) fun j _ ↦
          (stronglyMeasurable_condExp (μ := μ n) (m := ℱ n j)).measurable.mono
            ((ℱ n).le j) le_rfl)
    calc ‖∫ ω, (Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) - g n ω) ∂(μ n)‖
        ≤ ∫ ω, ‖Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) - g n ω‖ ∂(μ n) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, B.indicator (fun _ ↦ (2 : ℝ)) ω ∂(μ n) := by
          refine integral_mono_ae (hS_int.sub (hg_int n)).norm
            ((integrable_const 2).indicator hBm) ?_
          filter_upwards [hagree n] with ω hag
          by_cases hω : ω ∈ B
          · simp only [Set.indicator_of_mem hω]
            exact (norm_sub_le _ _).trans (by simp [g, Complex.norm_exp]; norm_num)
          · simp only [Set.indicator_of_notMem hω]
            have : S' n ω = S n ω := (hag (le_of_not_gt hω)).1
            simp [g, this]
      _ = 2 * (μ n).real B := by rw [integral_indicator hBm, setIntegral_const]; simp [mul_comm]
  have hS_lim : Tendsto (fun n ↦ ∫ ω, Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) ∂(μ n))
      atTop (𝓝 (φ (v : ℝ))⁻¹) := by
    simpa only [sub_add_cancel, zero_add] using hswap.add hg_lim
  have htarget : (φ (v : ℝ))⁻¹ = Complex.exp (-((v : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    dsimp [φ]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hchar (n : ℕ) : charFun ((μ n).map (S n)) t =
      ∫ ω, Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) ∂(μ n) := by
    rw [charFun_apply_real, integral_map (hSm n) (by fun_prop)]
    congr 1; funext ω; push_cast; ring
  simpa only [hchar, Measure.map_id, charFun_gaussianReal, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub, htarget] using hS_lim

/-- Corollary: the **unconditional Lindeberg condition**
`∑_{j < k n} E[(ξ n j)² 1_{|ξ n j| > ε}] → 0` implies the conditional Lindeberg condition in
probability (by Markov's inequality and the tower property), hence yields the same Gaussian
limit. -/
@[folklore]
theorem triangular_martingale_lindeberg_clt_of_integral
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ℱ : ∀ n, Filtration ℕ (mΩ n))
    (k : ℕ → ℕ)
    (ξ : ∀ n, ℕ → Ω n → ℝ)
    (hmeas : ∀ n j, j < k n → StronglyMeasurable[ℱ n (j + 1)] (ξ n j))
    (hL2 : ∀ n j, j < k n → MemLp (ξ n j) 2 (μ n))
    (hc : ∀ n j, j < k n → (μ n)[ξ n j | ℱ n j] =ᵐ[μ n] 0)
    (v : ℝ≥0)
    (hvar : ∀ δ > 0, Tendsto (fun n ↦ (μ n).real
      {ω | δ ≤ |(∑ j ∈ range (k n), (μ n)[fun ω' ↦ (ξ n j ω') ^ 2 | ℱ n j] ω) - (v : ℝ)|})
      atTop (𝓝 0))
    (hlind : ∀ ε > 0, Tendsto (fun n ↦ ∑ j ∈ range (k n),
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω) ∂(μ n))
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ ∑ j ∈ range (k n), ξ n j ω)
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 v) := by
  refine triangular_martingale_lindeberg_clt μ ℱ k ξ hmeas hL2 hc v hvar fun ε hε δ hδ ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [zero_div] using (hlind ε hε).div_const δ)
  let L : Ω n → ℝ := fun ω ↦ ∑ j ∈ range (k n),
    (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω') | ℱ n j] ω
  have hL_nn : ∀ᵐ ω ∂(μ n), 0 ≤ L ω := by
    have hj (j : ℕ) : ∀ᵐ ω ∂(μ n),
        0 ≤ (μ n)[fun ω' ↦ {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω') | ℱ n j] ω :=
      condExp_nonneg (.of_forall fun ω ↦ by
        by_cases h : |ξ n j ω| > ε
        · simp [Set.indicator_of_mem (show ξ n j ω ∈ {y : ℝ | ε < |y|} from h), sq_nonneg]
        · simp [Set.indicator_of_notMem (show ξ n j ω ∉ {y : ℝ | ε < |y|} from h)])
    filter_upwards [ae_all_iff.mpr hj] with ω hω
    exact Finset.sum_nonneg fun j _ ↦ hω j
  have hL_int : Integrable L (μ n) :=
    integrable_finsetSum _ fun j _ ↦ integrable_condExp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hL_nn hL_int δ
  have htower : ∫ ω, L ω ∂(μ n) = ∑ j ∈ range (k n),
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y ↦ y ^ 2) (ξ n j ω) ∂(μ n) := by
    dsimp only [L]
    rw [integral_finsetSum _ fun j _ ↦ integrable_condExp]
    exact Finset.sum_congr rfl fun j _ ↦ integral_condExp ((ℱ n).le j)
  rw [le_div_iff₀ hδ, mul_comm, ← htower]
  exact hmarkov

end OptimizationDynamics
