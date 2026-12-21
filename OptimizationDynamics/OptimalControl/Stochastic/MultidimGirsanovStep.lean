/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimIndepBrownian
public import OptimizationDynamics.Probability.Multidim.ItoIntegral

/-! # Girsanov Step Processes and Doléans–Dade Definitions (`16.08`)

This module proves the multidimensional Cameron–Martin–Girsanov measure-change theorem on arbitrary
finite horizons `[0, T]` and arbitrary Brownian dimension `m : ℕ`.

## Main definitions

* `clampBall`: radial `1`-Lipschitz projection onto the closed Euclidean ball of radius `M`.
* `doleansDadeExp`: the multidimensional Doléans–Dade stochastic exponential
  `Z^θ_t = exp(∑_j ∫₀^{t ∧ T} θ_j dW^j - ½ ∫₀^{t ∧ T} ‖θ_s‖² ds)`.
* `girsanovMeasure`: the tilted probability measure `ℚ = μ.withDensity (ENNReal.ofReal ∘ Z^θ_T)`.
* `girsanovDriftW`: the drifted Brownian motion `W̃^j_t = W^j_t - ∫₀^{t ∧ T} θ_j(s) ds`.
* `GridPredictableStep`: elementary finite-partition uniformly bounded predictable step process.

## Main results

* `multidim_doleans_dade_martingale`: for uniformly bounded strongly predictable `θ`, the
  Doléans–Dade exponential `Z^θ` is a true `L²`-bounded martingale with `𝔼[Z^θ_T] = 1` and
  `𝔼[(Z^θ_T)²] ≤ exp(M² T)`.
* `multidim_girsanov_brownian`: `girsanovMeasure` is a probability measure equivalent to `μ`, and
  `girsanovDriftW` satisfies `IsIndepCexpFilteredBrownian` on `[0, ∞)` under `girsanovMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.FilteredIto.CommonL2
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

/-! ### Part 2: Radial clamp, Doléans–Dade exponential, and elementary step processes -/

section GirsanovCore

variable {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- Radial projection onto the closed Euclidean ball of radius `M`. -/
def clampBall (M : ℝ) (v : Fin m → ℝ) : Fin m → ℝ :=
  if _h : ∑ j : Fin m, (v j) ^ 2 ≤ M ^ 2 then v
  else fun j ↦ (M / Real.sqrt (∑ k : Fin m, (v k) ^ 2)) * v j

theorem clampBall_sq_le {M : ℝ} (v : Fin m → ℝ) :
    ∑ j : Fin m, (clampBall M v j) ^ 2 ≤ M ^ 2 := by
  unfold clampBall
  split_ifs with h
  · exact h
  · have hpos : 0 < ∑ k : Fin m, (v k) ^ 2 := by
      have : 0 ≤ ∑ k : Fin m, (v k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have hsq : ∑ j : Fin m, ((M / Real.sqrt (∑ k : Fin m, (v k) ^ 2)) * v j) ^ 2 =
        (M / Real.sqrt (∑ k : Fin m, (v k) ^ 2)) ^ 2 * ∑ j : Fin m, (v j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq, div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']

/-- `clampBall M` is `1`-Lipschitz in the Euclidean norm, and fixes every point in the ball. -/
theorem clampBall_dist_sq_le {M : ℝ} (hM : 0 ≤ M) (v w : Fin m → ℝ)
    (hw : ∑ j : Fin m, (w j) ^ 2 ≤ M ^ 2) :
    ∑ j : Fin m, (clampBall M v j - w j) ^ 2 ≤ ∑ j : Fin m, (v j - w j) ^ 2 := by
  unfold clampBall
  split_ifs with h
  · exact le_rfl
  · let r : ℝ := Real.sqrt (∑ k : Fin m, (v k) ^ 2)
    have hpos : 0 ≤ ∑ k : Fin m, (v k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hr_gt : M < r := by
      have hgt : M ^ 2 < ∑ k : Fin m, (v k) ^ 2 := not_le.mp h
      nlinarith [Real.sq_sqrt hpos, Real.sqrt_nonneg (∑ k : Fin m, (v k) ^ 2)]
    have hr_pos : 0 < r := hM.trans_lt hr_gt
    let s : ℝ := M / r
    have hs_le : s ≤ 1 := (div_le_one hr_pos).mpr hr_gt.le
    have hcs : ∑ j : Fin m, v j * w j ≤ r * M := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
      have h2 : (∑ j : Fin m, v j * w j) ^ 2 ≤ r ^ 2 * M ^ 2 := by
        calc (∑ j : Fin m, v j * w j) ^ 2
            ≤ (∑ j : Fin m, (v j) ^ 2) * (∑ j : Fin m, (w j) ^ 2) := h1
          _ = r ^ 2 * (∑ j : Fin m, (w j) ^ 2) := by rw [Real.sq_sqrt hpos]
          _ ≤ r ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hw (sq_nonneg r)
      nlinarith [mul_nonneg hr_pos.le hM]
    have hdiff : ∑ j : Fin m, (v j - w j) ^ 2 - ∑ j : Fin m, (s * v j - w j) ^ 2 =
        (1 - s) * ((1 + s) * r ^ 2 - 2 * ∑ j : Fin m, v j * w j) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (j : Fin m) : (v j - w j) ^ 2 - (s * v j - w j) ^ 2 =
          (1 - s) * ((1 + s) * (v j) ^ 2 - 2 * (v j * w j)) := by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ j : Fin m, (v j) ^ 2 = r ^ 2 from (Real.sq_sqrt hpos).symm]
    have hnn : 0 ≤ (1 - s) * ((1 + s) * r ^ 2 - 2 * ∑ j : Fin m, v j * w j) := by
      refine mul_nonneg (sub_nonneg.mpr hs_le) ?_
      have hsM : s * r = M := div_mul_cancel₀ M hr_pos.ne'
      nlinarith [div_nonneg hM hr_pos.le]
    linarith

/-- Measurability of `clampBall M` on `Fin m → ℝ`. -/
theorem measurable_clampBall (M : ℝ) : Measurable (clampBall (m := m) M) := by
  refine Measurable.of_eval fun j ↦ ?_
  have hsum : Measurable (fun v : Fin m → ℝ ↦ ∑ k : Fin m, (v k) ^ 2) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2
  have hm_set : MeasurableSet {v : Fin m → ℝ | ∑ k : Fin m, (v k) ^ 2 ≤ M ^ 2} :=
    measurableSet_le hsum measurable_const
  have hres : Measurable (fun v : Fin m → ℝ ↦
      if ∑ k : Fin m, (v k) ^ 2 ≤ M ^ 2 then v j
      else (M / Real.sqrt (∑ k : Fin m, (v k) ^ 2)) * v j) :=
    Measurable.ite hm_set (measurable_pi_apply j)
      (((measurable_const (a := M)).div (Real.continuous_sqrt.measurable.comp hsum)).mul
        (measurable_pi_apply j))
  have heq : (fun v : Fin m → ℝ ↦ clampBall M v j) = fun v ↦
      if ∑ k : Fin m, (v k) ^ 2 ≤ M ^ 2 then v j
      else (M / Real.sqrt (∑ k : Fin m, (v k) ^ 2)) * v j := by
    ext v; unfold clampBall; split_ifs <;> rfl
  rw [heq]; exact hres

/-- The multidimensional Doléans–Dade stochastic exponential of `θ` truncated at horizon `T`. -/
def doleansDadeExp (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp ((∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θ j) (min t T) ω) -
    (1 / 2 : ℝ) * ∑ j : Fin m, ∫ s in Ioc 0 (min t T), (θ j (s, ω)) ^ 2 ∂timeMeasure)

/-- The tilted Girsanov measure `ℚ := μ.withDensity (ENNReal.ofReal ∘ Z^θ_T)`. -/
def girsanovMeasure (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (doleansDadeExp hW T θ T ω))

/-- The Girsanov-shifted Brownian motion `W̃^j_t = W^j_t - ∫₀^{t ∧ T} θ_j(s) ds`. -/
def girsanovDriftW (W : Fin m → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (θ : Fin m → ℝ≥0 → Ω → ℝ) (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W j t ω - ∫ s in Ioc 0 (min t T), θ j s ω ∂timeMeasure

/-- Elementary finite-partition predictable step process in `ℝ^m` on `[0, T]`. -/
structure GridPredictableStep (m : ℕ) (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) where
  /-- Number of time cells. -/
  steps : ℕ
  /-- Nondecreasing partition points `0 = grid 0 ≤ grid 1 ≤ ... ≤ grid steps = T`. -/
  grid : Fin (steps + 1) → ℝ≥0
  grid_mono : Monotone grid
  grid_zero : grid 0 = 0
  grid_last : grid (Fin.last steps) = T
  /-- Cell coefficients `c k ω j`, `ℱ (grid k)`-measurable. -/
  coeff : Fin steps → Ω → Fin m → ℝ
  coeff_meas : ∀ (k : Fin steps) (j : Fin m), Measurable[ℱ (grid k.castSucc)] (fun ω ↦ coeff k ω j)
  /-- Uniform Euclidean bound on all cell coefficients. -/
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  coeff_bound : ∀ (k : Fin steps) (ω : Ω), ∑ j : Fin m, (coeff k ω j) ^ 2 ≤ bound ^ 2

namespace GridPredictableStep

/-- Pointwise evaluation of a `GridPredictableStep` as a predictable process. -/
def eval {T : ℝ≥0} (S : GridPredictableStep m ℱ T) (j : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k : Fin S.steps,
    (Ioc (S.grid k.castSucc) (S.grid k.succ)).indicator (fun _ ↦ S.coeff k ω j) t

/-- Single-cell complex exponential expectation identity for a uniformly bounded `ℱ u`-measurable
coefficient `c : Ω → Fin m → ℂ`, proved by countable grid rounding and dominated convergence. -/
theorem setIntegral_cexp_cell (hW : IsIndepCexpFilteredBrownian W ℱ μ)
    {T u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T)
    {c : Ω → Fin m → ℂ} (hc_meas : ∀ j : Fin m, Measurable[ℱ u] (fun ω ↦ c ω j))
    {M L : ℝ} (hM_nn : 0 ≤ M) (hL_nn : 0 ≤ L)
    (hc_re : ∀ ω, ∑ j : Fin m, (c ω j).re ^ 2 ≤ M ^ 2)
    (hc_im : ∀ ω, ∑ j : Fin m, (c ω j).im ^ 2 ≤ L ^ 2)
    {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
    ∫ ω in A, Complex.exp
      ((∑ j : Fin m, c ω j * ((W j v ω - W j u ω : ℝ) : ℂ)) -
        ((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c ω j) ^ 2) / 2) ∂μ =
      ((μ.real A : ℝ) : ℂ) := by
  let ΔW (j : Fin m) (ω : Ω) : ℝ := W j v ω - W j u ω
  let mkΔ (f : Ω → Fin m → ℂ) (ω : Ω) : ℂ :=
    (∑ j : Fin m, f ω j * ((ΔW j ω : ℝ) : ℂ)) -
      ((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (f ω j) ^ 2) / 2
  have hdt_le : ((v - u : ℝ≥0) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (tsub_le_self : v - u ≤ v).trans hvT
  -- Dominating function for mesh-1-bounded complex coefficients
  let M' : ℝ := M + 1
  let L' : ℝ := L + 1
  let dom (ω : Ω) : ℝ :=
    Real.exp ((T : ℝ) * (L' ^ 2 * (m : ℝ)) / 2) *
      ∑ s : Fin m → Bool, Real.exp (∑ j : Fin m, (if s j then M' else -M') * ΔW j ω)
  have hdom_int : Integrable dom μ := by
    refine Integrable.const_mul (integrable_finsetSum _ fun s _ ↦ ?_) _
    have h_law := map_increment_pi_gaussian_of_cexp hW.measurable hW.setIntegral_cexp_increment
      huv MeasurableSet.univ
    simp only [Measure.restrict_univ, measure_univ, one_smul] at h_law
    have hm_pi : Measurable (fun ω (j : Fin m) ↦ ΔW j ω) :=
      Measurable.of_eval fun j ↦ (hW.measurable j v).sub (hW.measurable j u)
    have hprod_int : Integrable (fun x : Fin m → ℝ ↦
        ∏ j : Fin m, Real.exp ((if s j then M' else -M') * x j))
        (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (v - u))) :=
      Integrable.fintype_prod (fun j ↦ integrable_exp_mul_gaussianReal (if s j then M' else -M'))
    rw [← h_law] at hprod_int
    have hm_f : Continuous (fun x : Fin m → ℝ ↦
        ∏ j : Fin m, Real.exp ((if s j then M' else -M') * x j)) :=
      continuous_finsetProd _ fun j _ ↦ Real.continuous_exp.comp
        (continuous_const.mul (continuous_apply j))
    exact ((integrable_map_measure hm_f.aestronglyMeasurable hm_pi.aemeasurable).mp hprod_int).congr
      (ae_of_all _ fun ω ↦ (Real.exp_sum _ _).symm)
  have hnorm_le_dom (f : Ω → Fin m → ℂ)
      (hre_j : ∀ ω j, |(f ω j).re| ≤ M') (him_j : ∀ ω j, |(f ω j).im| ≤ L') (ω : Ω) :
      ‖Complex.exp (mkΔ f ω)‖ ≤ dom ω := by
    rw [Complex.norm_exp]; dsimp only [dom]
    have hre : (mkΔ f ω).re =
        (∑ j : Fin m, (f ω j).re * ΔW j ω) -
          ((v - u : ℝ≥0) : ℝ) * (∑ j : Fin m, ((f ω j).re ^ 2 - (f ω j).im ^ 2)) / 2 := by
      dsimp only [mkΔ]
      simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, Complex.div_ofNat_re, sq]
    let s₀ : Fin m → Bool := fun j ↦ decide (0 ≤ ΔW j ω)
    have hexp_le : Real.exp (∑ j : Fin m, (f ω j).re * ΔW j ω) ≤
        ∑ s : Fin m → Bool, Real.exp (∑ j : Fin m, (if s j then M' else -M') * ΔW j ω) := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s₀))
      refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦ ?_)
      have habs := abs_le.mp (hre_j ω j)
      by_cases hp : 0 ≤ ΔW j ω
      · simp only [s₀, decide_eq_true hp, ite_true]; nlinarith
      · simp only [s₀, decide_eq_false hp, Bool.false_eq_true, ite_false]; nlinarith
    have hsum_im : ∑ j : Fin m, (f ω j).im ^ 2 ≤ L' ^ 2 * (m : ℝ) := by
      calc ∑ j : Fin m, (f ω j).im ^ 2
          ≤ ∑ _j : Fin m, L' ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have := him_j ω j; nlinarith [abs_nonneg (f ω j).im, sq_abs (f ω j).im]
        _ = L' ^ 2 * (m : ℝ) := by simp [mul_comm]
    have hsum_re_nn : 0 ≤ ∑ j : Fin m, (f ω j).re ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsplit : ∑ j : Fin m, ((f ω j).re ^ 2 - (f ω j).im ^ 2) =
        (∑ j : Fin m, (f ω j).re ^ 2) - (∑ j : Fin m, (f ω j).im ^ 2) :=
      Finset.sum_sub_distrib _ _
    have hquad : - (((v - u : ℝ≥0) : ℝ) *
        (∑ j : Fin m, ((f ω j).re ^ 2 - (f ω j).im ^ 2)) / 2) ≤
        (T : ℝ) * (L' ^ 2 * (m : ℝ)) / 2 := by
      have hmul := mul_le_mul hdt_le hsum_im (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (NNReal.coe_nonneg T)
      rw [hsplit]; linarith [mul_nonneg (NNReal.coe_nonneg (v - u)) hsum_re_nn]
    calc Real.exp (mkΔ f ω).re
        = Real.exp (∑ j : Fin m, (f ω j).re * ΔW j ω) *
            Real.exp (- (((v - u : ℝ≥0) : ℝ) *
              (∑ j : Fin m, ((f ω j).re ^ 2 - (f ω j).im ^ 2)) / 2)) := by
          rw [hre, sub_eq_add_neg, Real.exp_add]
      _ ≤ (∑ s : Fin m → Bool, Real.exp (∑ j : Fin m, (if s j then M' else -M') * ΔW j ω)) *
            Real.exp ((T : ℝ) * (L' ^ 2 * (m : ℝ)) / 2) :=
          mul_le_mul hexp_le (Real.exp_le_exp.mpr hquad) (Real.exp_pos _).le
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      _ = Real.exp ((T : ℝ) * (L' ^ 2 * (m : ℝ)) / 2) *
            ∑ s : Fin m → Bool,
              Real.exp (∑ j : Fin m, (if s j then M' else -M') * ΔW j ω) := mul_comm _ _
  -- Countable mesh-`1/(n+1)` rounding approximation
  let mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hmesh_pos (n : ℕ) : 0 < mesh n := by dsimp [mesh]; positivity
  let idx (n : ℕ) (ω : Ω) (j : Fin m) : ℤ × ℤ :=
    (⌊((n : ℝ) + 1) * (c ω j).re⌋, ⌊((n : ℝ) + 1) * (c ω j).im⌋)
  let val (n : ℕ) (q : Fin m → ℤ × ℤ) (j : Fin m) : ℂ :=
    (((q j).1 : ℝ) * mesh n : ℝ) + Complex.I * (((q j).2 : ℝ) * mesh n : ℝ)
  let approx (n : ℕ) (ω : Ω) : Fin m → ℂ := val n (idx n ω)
  have h_re_bd (ω : Ω) (j : Fin m) : |(c ω j).re| ≤ M := by
    have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c ω i).re) (Finset.mem_univ j)).trans
      (hc_re ω)
    nlinarith [abs_nonneg (c ω j).re, sq_abs (c ω j).re]
  have h_im_bd (ω : Ω) (j : Fin m) : |(c ω j).im| ≤ L := by
    have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c ω i).im) (Finset.mem_univ j)).trans
      (hc_im ω)
    nlinarith [abs_nonneg (c ω j).im, sq_abs (c ω j).im]
  have h_floor_err (n : ℕ) (x : ℝ) : |((⌊((n : ℝ) + 1) * x⌋ : ℝ) * mesh n) - x| ≤ mesh n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (⌊((n : ℝ) + 1) * x⌋ : ℝ) ≤ ((n : ℝ) + 1) * x := Int.floor_le _
    have h2 : ((n : ℝ) + 1) * x < (⌊((n : ℝ) + 1) * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm_mul : ((n : ℝ) + 1) * mesh n = 1 := by dsimp [mesh]; field_simp [hn_pos.ne']
    rw [abs_le]
    have h1' : (⌊((n : ℝ) + 1) * x⌋ : ℝ) * mesh n ≤ (((n : ℝ) + 1) * x) * mesh n :=
      mul_le_mul_of_nonneg_right h1 (hmesh_pos n).le
    have h2' : (((n : ℝ) + 1) * x) * mesh n < ((⌊((n : ℝ) + 1) * x⌋ : ℝ) + 1) * mesh n :=
      mul_lt_mul_of_pos_right h2 (hmesh_pos n)
    have hx_eq : (((n : ℝ) + 1) * x) * mesh n = x := by
      rw [mul_comm _ x, mul_assoc, hm_mul, mul_one]
    constructor <;> linarith
  have h_mesh_le (n : ℕ) : mesh n ≤ 1 := by
    dsimp [mesh]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have h_approx_re (n : ℕ) (ω : Ω) (j : Fin m) : |(approx n ω j).re| ≤ M' := by
    have hre : (approx n ω j).re = ((⌊((n : ℝ) + 1) * (c ω j).re⌋ : ℝ) * mesh n) := by
      simp [approx, val, idx]
    rw [hre]
    have h1 := h_floor_err n (c ω j).re
    have h2 := h_re_bd ω j
    have h3 := h_mesh_le n
    dsimp only [M']
    linarith [abs_sub_abs_le_abs_sub ((⌊((n : ℝ) + 1) * (c ω j).re⌋ : ℝ) * mesh n) (c ω j).re]
  have h_approx_im (n : ℕ) (ω : Ω) (j : Fin m) : |(approx n ω j).im| ≤ L' := by
    have him : (approx n ω j).im = ((⌊((n : ℝ) + 1) * (c ω j).im⌋ : ℝ) * mesh n) := by
      simp [approx, val, idx]
    rw [him]
    have h1 := h_floor_err n (c ω j).im
    have h2 := h_im_bd ω j
    have h3 := h_mesh_le n
    dsimp only [L']
    linarith [abs_sub_abs_le_abs_sub ((⌊((n : ℝ) + 1) * (c ω j).im⌋ : ℝ) * mesh n) (c ω j).im]
  have h_approx_meas (n : ℕ) (j : Fin m) : Measurable (fun ω ↦ approx n ω j) := by
    have hre_m : Measurable (fun ω ↦ (c ω j).re) :=
      Complex.continuous_re.measurable.comp ((hc_meas j).mono (ℱ.le u) le_rfl)
    have him_m : Measurable (fun ω ↦ (c ω j).im) :=
      Complex.continuous_im.measurable.comp ((hc_meas j).mono (ℱ.le u) le_rfl)
    have hfl : Measurable (Int.floor : ℝ → ℤ) :=
      measurable_to_countable' fun z ↦ by
        have : (Int.floor : ℝ → ℤ) ⁻¹' {z} = Ico (z : ℝ) ((z : ℝ) + 1) := by
          ext x; simp
        rw [this]; exact measurableSet_Ico
    have hf1 : Measurable (fun ω ↦ (⌊((n : ℝ) + 1) * (c ω j).re⌋ : ℝ) * mesh n) :=
      ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp
        (hfl.comp (measurable_const.mul hre_m))).mul_const _
    have hf2 : Measurable (fun ω ↦ (⌊((n : ℝ) + 1) * (c ω j).im⌋ : ℝ) * mesh n) :=
      ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp
        (hfl.comp (measurable_const.mul him_m))).mul_const _
    exact (Complex.continuous_ofReal.measurable.comp hf1).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf2))
  have h_mkΔ_meas (f : Ω → Fin m → ℂ) (hf : ∀ j, Measurable (fun ω ↦ f ω j)) :
      Measurable (fun ω ↦ Complex.exp (mkΔ f ω)) :=
    Complex.continuous_exp.measurable.comp <|
      (Finset.measurable_sum _ fun j _ ↦
        (hf j).mul (Complex.continuous_ofReal.measurable.comp
          ((hW.measurable j v).sub (hW.measurable j u)))).sub <|
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hf j).pow_const 2)).div_const _
  -- For each `n`, partition `A` over countable `q : Fin m → ℤ × ℤ`
  have h_step_eq (n : ℕ) :
      ∫ ω in A, Complex.exp (mkΔ (approx n) ω) ∂μ = ((μ.real A : ℝ) : ℂ) := by
    let B (q : Fin m → ℤ × ℤ) : Set Ω := A ∩ {ω | idx n ω = q}
    have hB_fu (q : Fin m → ℤ × ℤ) : MeasurableSet[ℱ u] (B q) := by
      refine hA.inter ?_
      have heq : {ω | idx n ω = q} = ⋂ j : Fin m,
          ({ω | ⌊((n : ℝ) + 1) * (c ω j).re⌋ = (q j).1} ∩
           {ω | ⌊((n : ℝ) + 1) * (c ω j).im⌋ = (q j).2}) := by
        ext ω; simp [funext_iff, Prod.ext_iff, idx]
      rw [heq]
      have hfl : Measurable (Int.floor : ℝ → ℤ) :=
        measurable_to_countable' fun z ↦ by
          have : (Int.floor : ℝ → ℤ) ⁻¹' {z} = Ico (z : ℝ) ((z : ℝ) + 1) := by
            ext x; simp
          rw [this]; exact measurableSet_Ico
      refine MeasurableSet.iInter fun j ↦ MeasurableSet.inter ?_ ?_
      · exact (hfl.comp (measurable_const.mul
          (Complex.continuous_re.measurable.comp (hc_meas j)))) (MeasurableSet.singleton _)
      · exact (hfl.comp (measurable_const.mul
          (Complex.continuous_im.measurable.comp (hc_meas j)))) (MeasurableSet.singleton _)
    have hB_m (q : Fin m → ℤ × ℤ) : MeasurableSet (B q) := ℱ.le u _ (hB_fu q)
    have hB_disj : Pairwise fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂) := fun q₁ q₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hB_union : (⋃ q : Fin m → ℤ × ℤ, B q) = A := by
      ext ω; simp only [mem_iUnion, B, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨idx n ω, h, rfl⟩⟩
    have h_int_a : Integrable (fun ω ↦ Complex.exp (mkΔ (approx n) ω)) μ :=
      hdom_int.mono' (h_mkΔ_meas _ (h_approx_meas n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hnorm_le_dom _ (h_approx_re n) (h_approx_im n) ω)
    rw [← hB_union, integral_iUnion hB_m hB_disj h_int_a.integrableOn]
    have h_piece (q : Fin m → ℤ × ℤ) :
        ∫ ω in B q, Complex.exp (mkΔ (approx n) ω) ∂μ = ((μ.real (B q) : ℝ) : ℂ) := by
      have hcongr : ∫ ω in B q, Complex.exp (mkΔ (approx n) ω) ∂μ =
          ∫ ω in B q,
            Complex.exp (∑ j : Fin m, val n q j * ((ΔW j ω : ℝ) : ℂ)) *
            Complex.exp (- (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (val n q j) ^ 2) / 2)) ∂μ :=
        setIntegral_congr_fun (hB_m q) fun ω hω ↦ by
          rw [← Complex.exp_add]; congr 1
          dsimp only [mkΔ, approx]; rw [hω.2]; ring
      rw [hcongr, integral_mul_const, hW.setIntegral_cexp_increment huv (hB_fu q) (val n q),
        mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    simp_rw [h_piece]
    have hsumm : Summable fun q : Fin m → ℤ × ℤ ↦ μ.real (B q) := by
      refine summable_of_sum_le (c := 1) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
      rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hB_disj hij) (fun i _ ↦ hB_m i)]
      calc μ.real (⋃ i ∈ s, B i) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real]
    rw [← Complex.ofReal_tsum]
    congr 1
    have h_eq_enn : μ (⋃ q, B q) = ∑' q, μ (B q) := measure_iUnion hB_disj hB_m
    have h_toR := congrArg ENNReal.toReal h_eq_enn
    rw [ENNReal.tsum_toReal_eq (fun q ↦ measure_ne_top μ (B q))] at h_toR
    exact h_toR.symm
  -- Dominated convergence as `n → ∞`
  have h_tend : Tendsto (fun n ↦ ∫ ω in A, Complex.exp (mkΔ (approx n) ω) ∂μ) atTop
      (𝓝 (∫ ω in A, Complex.exp (mkΔ c ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence dom
      (fun n ↦ (h_mkΔ_meas _ (h_approx_meas n)).aestronglyMeasurable)
      hdom_int.integrableOn
      (fun n ↦ ae_of_all _ fun ω ↦ hnorm_le_dom _ (h_approx_re n) (h_approx_im n) ω)
      (ae_of_all _ fun ω ↦ ?_)
    have h_pt (j : Fin m) : Tendsto (fun n ↦ approx n ω j) atTop (𝓝 (c ω j)) := by
      have h_mesh_t : Tendsto mesh atTop (𝓝 (0 : ℝ)) := by
        dsimp [mesh]; exact tendsto_one_div_add_atTop_nhds_zero_nat
      have h_re_t : Tendsto (fun n ↦ (approx n ω j).re) atTop (𝓝 (c ω j).re) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_mesh_t) ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := h_floor_err n (c ω j).re
        have h2 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hmesh_pos n)] at h2
        simpa [approx, val, idx, Real.dist_eq] using h1.trans_lt h2
      have h_im_t : Tendsto (fun n ↦ (approx n ω j).im) atTop (𝓝 (c ω j).im) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_mesh_t) ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := h_floor_err n (c ω j).im
        have h2 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hmesh_pos n)] at h2
        simpa [approx, val, idx, Real.dist_eq] using h1.trans_lt h2
      rw [show c ω j = ((c ω j).re : ℂ) + ((c ω j).im : ℂ) * Complex.I from
        (Complex.re_add_im _).symm]
      refine (((Complex.continuous_ofReal.tendsto _).comp h_re_t).add
        (((Complex.continuous_ofReal.tendsto _).comp h_im_t).mul_const _)).congr fun n ↦ by
          exact (Complex.re_add_im (approx n ω j))
    refine (Complex.continuous_exp.tendsto _).comp ?_
    refine (tendsto_finsetSum _ fun j _ ↦ (h_pt j).mul_const _).sub ?_
    exact ((tendsto_finsetSum _ fun j _ ↦ (h_pt j).pow 2).const_mul _).div_const _
  exact tendsto_nhds_unique h_tend (by simpa only [h_step_eq] using tendsto_const_nhds)

omit [IsProbabilityMeasure μ] in
/-- Nonnegative `lintegral` tower property: if `∫⁻ ω in B, h ω = μ B` for every `B ∈ 𝒢`, then
`∫⁻ ω, g ω * h ω = ∫⁻ ω, g ω` for every `𝒢`-measurable `g : Ω → ℝ≥0∞`. -/
theorem lintegral_mul_eq_of_setLIntegral_eq {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {g h : Ω → ℝ≥0∞} (hg : Measurable[𝒢] g) (hh : @Measurable Ω ℝ≥0∞ mΩ _ h)
    (hset : ∀ {B : Set Ω}, MeasurableSet[𝒢] B → ∫⁻ ω in B, h ω ∂μ = μ B) :
    ∫⁻ ω, g ω * h ω ∂μ = ∫⁻ ω, g ω ∂μ := by
  let s : ℕ → @SimpleFunc Ω 𝒢 ℝ≥0∞ := @SimpleFunc.eapprox Ω 𝒢 g
  have hmono : Monotone fun n ω ↦ s n ω := fun i j hij ω ↦
    @SimpleFunc.monotone_eapprox Ω 𝒢 g i j hij ω
  have hsup (ω : Ω) : ⨆ n, s n ω = g ω :=
    @SimpleFunc.iSup_eapprox_apply Ω 𝒢 g hg ω
  have h_sf (φ : @SimpleFunc Ω 𝒢 ℝ≥0∞) : ∫⁻ ω, φ ω * h ω ∂μ = ∫⁻ ω, φ ω ∂μ := by
    have hsum_eq (ω : Ω) : φ ω = ∑ c ∈ φ.range, (φ ⁻¹' {c}).indicator (fun _ ↦ c) ω := by
      have hm : φ ω ∈ φ.range := SimpleFunc.mem_range_self φ ω
      rw [Finset.sum_eq_single (φ ω)]
      · simp
      · intro c _ hc; exact Set.indicator_of_notMem (by simp [hc.symm]) _
      · intro h'; exact (h' hm).elim
    have hprod_eq (ω : Ω) :
        φ ω * h ω = ∑ c ∈ φ.range, (φ ⁻¹' {c}).indicator (fun ω ↦ c * h ω) ω := by
      rw [hsum_eq ω, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : φ ω = c <;> simp [Set.indicator, hc]
    simp_rw [hprod_eq, hsum_eq]
    rw [lintegral_finsetSum (f := fun c ω ↦ (φ ⁻¹' {c}).indicator (fun ω ↦ c * h ω) ω) _
        fun c _ ↦
          (measurable_const.mul hh).indicator
            (h𝒢 _ (@SimpleFunc.measurableSet_fiber Ω ℝ≥0∞ 𝒢 φ c)),
      lintegral_finsetSum (f := fun c ω ↦ (φ ⁻¹' {c}).indicator (fun _ ↦ c) ω) _
        fun c _ ↦
          measurable_const.indicator (h𝒢 _ (@SimpleFunc.measurableSet_fiber Ω ℝ≥0∞ 𝒢 φ c))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcg : MeasurableSet[𝒢] (φ ⁻¹' {c}) := @SimpleFunc.measurableSet_fiber Ω ℝ≥0∞ 𝒢 φ c
    rw [lintegral_indicator (h𝒢 _ hcg), lintegral_indicator (h𝒢 _ hcg),
      lintegral_const_mul _ hh, lintegral_const, Measure.restrict_apply_univ, hset hcg]
  have h1 : ∫⁻ ω, g ω * h ω ∂μ = ⨆ n, ∫⁻ ω, s n ω * h ω ∂μ := by
    calc ∫⁻ ω, g ω * h ω ∂μ
        = ∫⁻ ω, ⨆ n, s n ω * h ω ∂μ :=
          lintegral_congr fun ω ↦ by rw [← ENNReal.iSup_mul, hsup ω]
      _ = ⨆ n, ∫⁻ ω, s n ω * h ω ∂μ :=
          lintegral_iSup (fun n ↦ ((SimpleFunc.measurable (s n)).mono h𝒢 le_rfl).mul hh)
            (fun i j hij ω ↦ mul_le_mul_left (hmono hij ω) (h ω))
  have h2 : ∫⁻ ω, g ω ∂μ = ⨆ n, ∫⁻ ω, s n ω ∂μ := by
    calc ∫⁻ ω, g ω ∂μ
        = ∫⁻ ω, ⨆ n, s n ω ∂μ := lintegral_congr fun ω ↦ (hsup ω).symm
      _ = ⨆ n, ∫⁻ ω, s n ω ∂μ :=
          lintegral_iSup (fun n ↦ (SimpleFunc.measurable (s n)).mono h𝒢 le_rfl) hmono
  rw [h1, h2]; exact iSup_congr fun n ↦ h_sf (s n)

/-- Full forward complex exponential martingale identity for a `GridPredictableStep` with
bounded `ℱ (grid k)`-measurable complex coefficients `c k ω j`. -/
theorem setIntegral_cexp_eq (hW : IsIndepCexpFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (S : GridPredictableStep m ℱ T) (c : Fin S.steps → Ω → Fin m → ℂ)
    (hc_meas : ∀ (k : Fin S.steps) (j : Fin m),
      Measurable[ℱ (S.grid k.castSucc)] (fun ω ↦ c k ω j))
    {M L : ℝ} (hM_nn : 0 ≤ M) (hL_nn : 0 ≤ L)
    (hc_re : ∀ k ω, ∑ j : Fin m, (c k ω j).re ^ 2 ≤ M ^ 2)
    (hc_im : ∀ k ω, ∑ j : Fin m, (c k ω j).im ^ 2 ≤ L ^ 2)
    (k₀ : ℕ) (hk₀ : k₀ ≤ S.steps)
    {A : Set Ω} (hA : MeasurableSet[ℱ (S.grid ⟨k₀, by omega⟩)] A) :
    ∫ ω in A, Complex.exp (∑ k : Fin S.steps, if k₀ ≤ k.val then
      (∑ j : Fin m, c k ω j * ((W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω : ℝ) : ℂ)) -
        ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℂ) * (∑ j : Fin m, (c k ω j) ^ 2) / 2
      else 0) ∂μ = ((μ.real A : ℝ) : ℂ) := by
  let Δ (k : Fin S.steps) (ω : Ω) : ℂ :=
    (∑ j : Fin m, c k ω j * ((W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω : ℝ) : ℂ)) -
      ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℂ) * (∑ j : Fin m, (c k ω j) ^ 2) / 2
  have hgrid_le_T (k : Fin (S.steps + 1)) : S.grid k ≤ T :=
    calc S.grid k ≤ S.grid (Fin.last S.steps) := S.grid_mono (Fin.le_last k)
      _ = T := S.grid_last
  have hΔ_meas (k : Fin S.steps) : Measurable (Δ k) :=
    (Finset.measurable_sum _ fun j _ ↦
      ((hc_meas k j).mono (ℱ.le _) le_rfl).mul (Complex.continuous_ofReal.measurable.comp
        ((hW.measurable j (S.grid k.succ)).sub (hW.measurable j (S.grid k.castSucc))))).sub <|
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      ((hc_meas k j).mono (ℱ.le _) le_rfl).pow_const 2)).div_const _
  have hΔ_adapted (k : Fin S.steps) : Measurable[ℱ (S.grid k.succ)] (Δ k) := by
    have hle : S.grid k.castSucc ≤ S.grid k.succ := S.grid_mono k.castSucc_le_succ
    exact (Finset.measurable_sum _ fun j _ ↦
      ((hc_meas k j).mono (ℱ.mono hle) le_rfl).mul (Complex.continuous_ofReal.measurable.comp
        ((((hW.brownian j).stronglyAdapted (S.grid k.succ)).measurable).sub
          (((hW.brownian j).stronglyAdapted (S.grid k.castSucc)).measurable.mono
            (ℱ.mono hle) le_rfl)))).sub <|
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        ((hc_meas k j).mono (ℱ.mono hle) le_rfl).pow_const 2)).div_const _
  -- Real exponential bound for `‖exp(Δ k ω)‖`
  let Δ_re (k : Fin S.steps) (ω : Ω) : ℝ :=
    (∑ j : Fin m, (c k ω j).re * (W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω)) -
      ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) * (∑ j : Fin m, (c k ω j).re ^ 2) / 2
  have hnorm_Δ_le (k : Fin S.steps) (ω : Ω) :
      ‖Complex.exp (Δ k ω)‖ ≤
        Real.exp (((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) * L ^ 2 / 2) *
          Real.exp (Δ_re k ω) := by
    rw [Complex.norm_exp, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hre : (Δ k ω).re = Δ_re k ω +
        ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) * (∑ j : Fin m, (c k ω j).im ^ 2) / 2 := by
      dsimp only [Δ, Δ_re]
      simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_re, sq, Finset.sum_sub_distrib]
      ring
    rw [hre]; nlinarith [hc_im k ω, NNReal.coe_nonneg (S.grid k.succ - S.grid k.castSucc)]
  have h_re_setL (k : Fin S.steps) {B : Set Ω} (hB : MeasurableSet[ℱ (S.grid k.castSucc)] B) :
      ∫⁻ ω in B, ENNReal.ofReal (Real.exp (Δ_re k ω)) ∂μ = μ B := by
    have h_cexp := setIntegral_cexp_cell hW (S.grid_mono k.castSucc_le_succ) (hgrid_le_T k.succ)
      (c := fun ω j ↦ ((c k ω j).re : ℂ))
      (fun j ↦ Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp (hc_meas k j)))
      hM_nn le_rfl
      (fun ω ↦ by simpa using hc_re k ω)
      (fun _ ↦ by simp)
      hB
    have h_eq : (fun ω ↦ Complex.exp
        ((∑ j : Fin m, ((c k ω j).re : ℂ) *
          ((W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω : ℝ) : ℂ)) -
          ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℂ) *
            (∑ j : Fin m, ((c k ω j).re : ℂ) ^ 2) / 2)) =
        fun ω ↦ (Real.exp (Δ_re k ω) : ℂ) := by
      ext ω; rw [Complex.ofReal_exp]; congr 1; dsimp only [Δ_re]; push_cast; rfl
    rw [h_eq] at h_cexp
    have h_int_r : IntegrableOn (fun ω ↦ Real.exp (Δ_re k ω)) B μ := by
      -- Use real domination from `norm_exp`
      let dom (ω : Ω) : ℝ := ∑ s : Fin m → Bool,
        Real.exp (∑ j : Fin m, (if s j then M else -M) *
          (W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω))
      have hdom_i : Integrable dom μ := by
        refine integrable_finsetSum _ fun s _ ↦ ?_
        have h_law := map_increment_pi_gaussian_of_cexp hW.measurable hW.setIntegral_cexp_increment
          (S.grid_mono k.castSucc_le_succ) MeasurableSet.univ
        simp only [Measure.restrict_univ, measure_univ, one_smul] at h_law
        have hm_pi : Measurable (fun ω (j : Fin m) ↦
            W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω) :=
          Measurable.of_eval fun j ↦
            (hW.measurable j (S.grid k.succ)).sub (hW.measurable j (S.grid k.castSucc))
        have hprod_i : Integrable (fun x : Fin m → ℝ ↦
            ∏ j : Fin m, Real.exp ((if s j then M else -M) * x j))
            (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (S.grid k.succ - S.grid k.castSucc))) :=
          Integrable.fintype_prod fun j ↦ integrable_exp_mul_gaussianReal (if s j then M else -M)
        rw [← h_law] at hprod_i
        have hm_f : Continuous (fun x : Fin m → ℝ ↦
            ∏ j : Fin m, Real.exp ((if s j then M else -M) * x j)) :=
          continuous_finsetProd _ fun j _ ↦ Real.continuous_exp.comp
            (continuous_const.mul (continuous_apply j))
        exact ((integrable_map_measure hm_f.aestronglyMeasurable hm_pi.aemeasurable).mp
          hprod_i).congr (ae_of_all _ fun ω ↦ (Real.exp_sum _ _).symm)
      refine hdom_i.integrableOn.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact (Real.continuous_exp.measurable.comp
          ((Finset.measurable_sum _ fun j _ ↦
            (Complex.continuous_re.measurable.comp
              ((hc_meas k j).mono (ℱ.le _) le_rfl)).mul
              ((hW.measurable j (S.grid k.succ)).sub (hW.measurable j (S.grid k.castSucc)))).sub
          ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
            (Complex.continuous_re.measurable.comp
              ((hc_meas k j).mono (ℱ.le _) le_rfl)).pow_const 2)).div_const
                _))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        let s₀ : Fin m → Bool := fun j ↦
          decide (0 ≤ W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω)
        refine le_trans ?_
          (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s₀))
        refine Real.exp_le_exp.mpr ?_
        have hdrop : Δ_re k ω ≤ ∑ j : Fin m, (c k ω j).re *
            (W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω) := by
          dsimp only [Δ_re]
          have : 0 ≤ ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, (c k ω j).re ^ 2) / 2 :=
            div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              (by norm_num)
          linarith
        refine hdrop.trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have hcj : |(c k ω j).re| ≤ M := by
          have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c k ω i).re)
            (Finset.mem_univ j)).trans (hc_re k ω)
          nlinarith [abs_nonneg (c k ω j).re, sq_abs (c k ω j).re]
        have habs := abs_le.mp hcj
        by_cases hp : 0 ≤ W j (S.grid k.succ) ω - W j (S.grid k.castSucc) ω
        · simp only [s₀, decide_eq_true hp, ite_true]; nlinarith
        · simp only [s₀, decide_eq_false hp, Bool.false_eq_true, ite_false]; nlinarith
    have h_ofR : ∫ ω in B, (Real.exp (Δ_re k ω) : ℂ) ∂μ =
        ((∫ ω in B, Real.exp (Δ_re k ω) ∂μ : ℝ) : ℂ) := by
      rw [← Complex.ofRealCLM_apply]
      exact (Complex.ofRealCLM.integral_comp_comm h_int_r)
    rw [h_ofR] at h_cexp
    have h_real : ∫ ω in B, Real.exp (Δ_re k ω) ∂μ = μ.real B := by exact_mod_cast h_cexp
    have h_lint : ∫⁻ ω in B, ENNReal.ofReal (Real.exp (Δ_re k ω)) ∂μ =
        ENNReal.ofReal (∫ ω in B, Real.exp (Δ_re k ω) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal h_int_r (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    rw [h_lint, h_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ B)]
  -- Forward induction on `K` (`k₀ ≤ K ≤ S.steps`) proving both integrability and exact expectation
  have hind : ∀ K : ℕ, k₀ ≤ K → K ≤ S.steps →
      Integrable (fun ω ↦ Complex.exp (∑ k : Fin S.steps,
        if k₀ ≤ k.val ∧ k.val < K then Δ k ω else 0)) μ ∧
      ∫ ω in A, Complex.exp (∑ k : Fin S.steps,
        if k₀ ≤ k.val ∧ k.val < K then Δ k ω else 0) ∂μ = ((μ.real A : ℝ) : ℂ) := by
    intro K hk0K hKS
    have hlin : ∀ K' : ℕ, k₀ ≤ K' → K' ≤ S.steps →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin S.steps,
          if k₀ ≤ k.val ∧ k.val < K' then Δ_re k ω else 0)) ∂μ = 1 := by
      intro K' hk0K' hK'S
      induction K' with
      | zero => simp [measure_univ]
      | succ d ih =>
        by_cases hd : k₀ ≤ d
        · let idx : Fin S.steps := ⟨d, hK'S⟩
          have h_split (ω : Ω) :
              ENNReal.ofReal (Real.exp (∑ k : Fin S.steps,
                if k₀ ≤ k.val ∧ k.val < d + 1 then Δ_re k ω else 0)) =
              ENNReal.ofReal (Real.exp (∑ k : Fin S.steps,
                if k₀ ≤ k.val ∧ k.val < d then Δ_re k ω else 0)) *
              ENNReal.ofReal (Real.exp (Δ_re idx ω)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine congrArg ENNReal.ofReal (congrArg Real.exp ?_)
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
            have h1 : k₀ ≤ idx.val ∧ idx.val < d + 1 := ⟨hd, Nat.lt_succ_self d⟩
            have h2 : ¬ (k₀ ≤ idx.val ∧ idx.val < d) := by simp [idx]
            rw [ite_eq_left h1, ite_eq_right h2, zero_add]
            have hrest :
                ∑ k ∈ Finset.univ.erase idx,
                  (if k₀ ≤ k.val ∧ k.val < d + 1 then Δ_re k ω else 0) =
                ∑ k ∈ Finset.univ.erase idx,
                  (if k₀ ≤ k.val ∧ k.val < d then Δ_re k ω else 0) :=
              Finset.sum_congr rfl fun k hk ↦ by
                have hne : k.val ≠ d := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
                simp only [show (k₀ ≤ k.val ∧ k.val < d + 1) ↔ (k₀ ≤ k.val ∧ k.val < d) by omega]
            rw [hrest, add_comm]
          have hg_m : Measurable[ℱ (S.grid idx.castSucc)] (fun ω ↦
              ENNReal.ofReal (Real.exp (∑ k : Fin S.steps,
                if k₀ ≤ k.val ∧ k.val < d then Δ_re k ω else 0))) := by
            refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
            refine Finset.measurable_sum _ fun k _ ↦ ?_
            split_ifs with hk
            · have hle : S.grid k.succ ≤ S.grid idx.castSucc :=
                S.grid_mono (show k.val + 1 ≤ d by omega)
              have hle0 : S.grid k.castSucc ≤ S.grid idx.castSucc :=
                (S.grid_mono k.castSucc_le_succ).trans hle
              exact ((Finset.measurable_sum _ fun j _ ↦
                (Complex.continuous_re.measurable.comp
                  ((hc_meas k j).mono (ℱ.mono hle0) le_rfl)).mul
                  ((((hW.brownian j).stronglyAdapted _).measurable.mono (ℱ.mono hle) le_rfl).sub
                    (((hW.brownian j).stronglyAdapted _).measurable.mono
                      (ℱ.mono hle0) le_rfl))).sub
                ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                  (Complex.continuous_re.measurable.comp
                    ((hc_meas k j).mono (ℱ.mono hle0) le_rfl)).pow_const 2)).div_const _))
            · exact measurable_const
          have hh_m : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (Δ_re idx ω))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              ((Finset.measurable_sum _ fun j _ ↦
                (Complex.continuous_re.measurable.comp
                  ((hc_meas idx j).mono (ℱ.le _) le_rfl)).mul
                  ((hW.measurable j (S.grid idx.succ)).sub
                    (hW.measurable j (S.grid idx.castSucc)))).sub
                ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                  (Complex.continuous_re.measurable.comp
                    ((hc_meas idx j).mono (ℱ.le _) le_rfl)).pow_const 2)).div_const _)))
          simp_rw [h_split]
          rw [lintegral_mul_eq_of_setLIntegral_eq (ℱ.le _) hg_m hh_m (h_re_setL idx)]
          exact ih hd (by omega)
        · have heq : d + 1 = k₀ := by omega
          have hzero (ω : Ω) : (∑ k : Fin S.steps,
              if k₀ ≤ k.val ∧ k.val < d + 1 then Δ_re k ω else 0) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [heq]
          simp_rw [hzero]; simp
    have h_int_of (K' : ℕ) (hk0K' : k₀ ≤ K') (hK'S : K' ≤ S.steps) :
        Integrable (fun ω ↦ Complex.exp (∑ k : Fin S.steps,
          if k₀ ≤ k.val ∧ k.val < K' then Δ k ω else 0)) μ := by
      have hm : Measurable (fun ω ↦ Complex.exp (∑ k : Fin S.steps,
          if k₀ ≤ k.val ∧ k.val < K' then Δ k ω else 0)) :=
        Complex.continuous_exp.measurable.comp
          (Finset.measurable_sum _ fun k _ ↦ by
            split_ifs
            · exact hΔ_meas k
            · exact measurable_const)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      have hbd (ω : Ω) :
          ‖Complex.exp (∑ k : Fin S.steps, if k₀ ≤ k.val ∧ k.val < K' then Δ k ω else 0)‖ₑ ≤
            ENNReal.ofReal (Real.exp ((T : ℝ) * L ^ 2 / 2)) *
              ENNReal.ofReal (Real.exp (∑ k : Fin S.steps,
                if k₀ ≤ k.val ∧ k.val < K' then Δ_re k ω else 0)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ofReal_norm, Complex.norm_exp]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hsum_re : (∑ k : Fin S.steps, if k₀ ≤ k.val ∧ k.val < K' then Δ k ω else 0).re =
            ∑ k : Fin S.steps, if k₀ ≤ k.val ∧ k.val < K' then (Δ k ω).re else 0 := by
          rw [Complex.re_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
        rw [hsum_re]
        have hstep (k : Fin S.steps) :
            (if k₀ ≤ k.val ∧ k.val < K' then (Δ k ω).re else 0) ≤
              (if k₀ ≤ k.val ∧ k.val < K' then Δ_re k ω else 0) +
                ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) * L ^ 2 / 2 := by
          split_ifs
          · have := hnorm_Δ_le k ω
            rw [Complex.norm_exp, ← Real.exp_add] at this
            linarith [Real.exp_le_exp.mp this]
          · have : 0 ≤ ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) * L ^ 2 / 2 := by
              positivity
            linarith
        have htel_grid : ∑ k : Fin S.steps, ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) =
            (T : ℝ) := by
          have : ∀ j : ℕ, (hj : j ≤ S.steps) →
              ∑ k ∈ Finset.univ.filter (fun k : Fin S.steps ↦ k.val < j),
                ((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) =
              (S.grid ⟨j, by omega⟩ : ℝ) := by
            intro j hj
            induction j with
            | zero => simp [S.grid_zero]
            | succ d ih =>
              let idx : Fin S.steps := ⟨d, hj⟩
              have hf : Finset.univ.filter (fun k : Fin S.steps ↦ k.val < d + 1) =
                  insert idx (Finset.univ.filter (fun k : Fin S.steps ↦ k.val < d)) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hk; by_cases heq : k.val = d
                  · exact Or.inl (Fin.ext heq)
                  · exact Or.inr (by omega)
                · rintro (rfl | hk)
                  · change d < d + 1; omega
                  · omega
              have hni : idx ∉ Finset.univ.filter (fun k : Fin S.steps ↦ k.val < d) := by
                simp [idx]
              rw [hf, Finset.sum_insert hni, ih (by omega),
                NNReal.coe_sub (S.grid_mono idx.castSucc_le_succ)]
              change (S.grid ⟨d + 1, _⟩ : ℝ) - (S.grid ⟨d, _⟩ : ℝ) + (S.grid ⟨d, _⟩ : ℝ) = _
              ring
          have hfull := this S.steps le_rfl
          have hlast : (S.grid ⟨S.steps, by omega⟩ : ℝ) = (T : ℝ) := by
            have := S.grid_last; exact congrArg NNReal.toReal this
          simpa [Fin.is_lt, hlast] using hfull
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstep k
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, htel_grid] at hsum_le
        linarith
      calc ∫⁻ ω, ‖Complex.exp (∑ k : Fin S.steps,
              if k₀ ≤ k.val ∧ k.val < K' then Δ k ω else 0)‖ₑ ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((T : ℝ) * L ^ 2 / 2)) *
              ENNReal.ofReal (Real.exp (∑ k : Fin S.steps,
                if k₀ ≤ k.val ∧ k.val < K' then Δ_re k ω else 0)) ∂μ :=
            lintegral_mono hbd
        _ = ENNReal.ofReal (Real.exp ((T : ℝ) * L ^ 2 / 2)) * 1 := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlin K' hk0K' hK'S]
        _ < ⊤ := by simp [ENNReal.ofReal_lt_top]
    induction K with
    | zero =>
      have hk00 : k₀ = 0 := by omega
      subst hk00
      refine ⟨h_int_of 0 le_rfl hKS, ?_⟩
      simp
    | succ d ih =>
      by_cases hd : k₀ ≤ d
      · let idx : Fin S.steps := ⟨d, hKS⟩
        let past : Ω → ℂ := A.indicator fun ω ↦ Complex.exp (∑ k : Fin S.steps,
          if k₀ ≤ k.val ∧ k.val < d then Δ k ω else 0)
        let curr : Ω → ℂ := fun ω ↦ Complex.exp (Δ idx ω)
        have hle_A : S.grid ⟨k₀, by omega⟩ ≤ S.grid idx.castSucc :=
          S.grid_mono (show k₀ ≤ d by omega)
        have hpast_meas : StronglyMeasurable[ℱ (S.grid idx.castSucc)] past := by
          refine (Complex.continuous_exp.comp_stronglyMeasurable ?_).indicator
            (ℱ.mono hle_A A hA)
          refine (Finset.measurable_sum _ fun k _ ↦ ?_).stronglyMeasurable
          split_ifs with hk
          · exact (hΔ_adapted k).mono (ℱ.mono (S.grid_mono (show k.val + 1 ≤ d by omega))) le_rfl
          · exact measurable_const
        have hcurr_int : Integrable curr μ := by
          refine ⟨(Complex.continuous_exp.measurable.comp (hΔ_meas idx)).aestronglyMeasurable, ?_⟩
          calc ∫⁻ ω, ‖curr ω‖ₑ ∂μ
              ≤ ∫⁻ ω, ENNReal.ofReal
                  (Real.exp (((S.grid idx.succ - S.grid idx.castSucc : ℝ≥0) : ℝ) * L ^ 2 / 2)) *
                  ENNReal.ofReal (Real.exp (Δ_re idx ω)) ∂μ :=
                lintegral_mono fun ω ↦ by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm]
                  exact ENNReal.ofReal_le_ofReal (hnorm_Δ_le idx ω)
            _ = ENNReal.ofReal
                  (Real.exp (((S.grid idx.succ - S.grid idx.castSucc : ℝ≥0) : ℝ) * L ^ 2 / 2)) *
                  μ Set.univ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  ← setLIntegral_univ, h_re_setL idx MeasurableSet.univ]
            _ < ⊤ := by simp [measure_univ, ENNReal.ofReal_lt_top]
        have h_next_int := h_int_of (d + 1) hk0K hKS
        have hsplit (ω : Ω) : A.indicator (fun ω ↦ Complex.exp (∑ k : Fin S.steps,
            if k₀ ≤ k.val ∧ k.val < d + 1 then Δ k ω else 0)) ω = past ω * curr ω := by
          by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω, past, curr, ← Complex.exp_add]
            refine congrArg Complex.exp ?_
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
            have h1 : k₀ ≤ idx.val ∧ idx.val < d + 1 := ⟨hd, Nat.lt_succ_self d⟩
            have h2 : ¬ (k₀ ≤ idx.val ∧ idx.val < d) := by simp [idx]
            rw [ite_eq_left h1, ite_eq_right h2, zero_add]
            have hrest :
                ∑ k ∈ Finset.univ.erase idx, (if k₀ ≤ k.val ∧ k.val < d + 1 then Δ k ω else 0) =
                ∑ k ∈ Finset.univ.erase idx, (if k₀ ≤ k.val ∧ k.val < d then Δ k ω else 0) :=
              Finset.sum_congr rfl fun k hk ↦ by
                have hne : k.val ≠ d := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
                simp only [show (k₀ ≤ k.val ∧ k.val < d + 1) ↔ (k₀ ≤ k.val ∧ k.val < d) by omega]
            rw [hrest, add_comm]
          · simp [Set.indicator_of_notMem hω, past]
        have hprod_int : Integrable (fun ω ↦ past ω * curr ω) μ :=
          (h_next_int.indicator (ℱ.le _ A hA)).congr (ae_of_all _ hsplit)
        have hpast_int : Integrable past μ :=
          ((h_int_of d (by omega) (by omega)).indicator (ℱ.le _ A hA)).congr
            (ae_of_all _ fun ω ↦ by
              by_cases hω : ω ∈ A <;> simp [past, hω])
        have hce_re : μ[fun ω ↦ (curr ω).re | ℱ (S.grid idx.castSucc)] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
          refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
            (Complex.reCLM.integrable_comp hcurr_int)
            (fun _ _ _ ↦ integrableOn_const (by simp)) ?_
            stronglyMeasurable_const.aestronglyMeasurable).symm
          intro B hB _
          have h1 := congrArg Complex.re
            (setIntegral_cexp_cell hW (S.grid_mono idx.castSucc_le_succ) (hgrid_le_T idx.succ)
              (hc_meas idx) hM_nn hL_nn (hc_re idx) (hc_im idx) hB)
          rw [Complex.ofReal_re] at h1
          have h2 : (∫ ω in B, curr ω ∂μ).re = ∫ ω in B, (curr ω).re ∂μ := by
            rw [← Complex.reCLM_apply]
            exact (Complex.reCLM.integral_comp_comm hcurr_int.integrableOn).symm
          exact (h2.symm.trans (h1.trans (show μ.real B = ∫ _ in B, (1 : ℝ) ∂μ by
            rw [setIntegral_const, smul_eq_mul, mul_one]))).symm
        have hce_im : μ[fun ω ↦ (curr ω).im | ℱ (S.grid idx.castSucc)] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
          refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
            (Complex.imCLM.integrable_comp hcurr_int)
            (fun _ _ _ ↦ integrableOn_const (by simp)) ?_
            stronglyMeasurable_const.aestronglyMeasurable).symm
          intro B hB _
          have h1 := congrArg Complex.im
            (setIntegral_cexp_cell hW (S.grid_mono idx.castSucc_le_succ) (hgrid_le_T idx.succ)
              (hc_meas idx) hM_nn hL_nn (hc_re idx) (hc_im idx) hB)
          rw [Complex.ofReal_im] at h1
          have h2 : (∫ ω in B, curr ω ∂μ).im = ∫ ω in B, (curr ω).im ∂μ := by
            rw [← Complex.imCLM_apply]
            exact (Complex.imCLM.integral_comp_comm hcurr_int.integrableOn).symm
          exact (h2.symm.trans (h1.trans (show (0 : ℝ) = ∫ _ in B, (0 : ℝ) ∂μ by
            rw [setIntegral_const, smul_eq_mul, mul_zero]))).symm
        have hpr_sm : StronglyMeasurable[ℱ (S.grid idx.castSucc)] (fun ω ↦ (past ω).re) :=
          Complex.continuous_re.comp_stronglyMeasurable hpast_meas
        have hpi_sm : StronglyMeasurable[ℱ (S.grid idx.castSucc)] (fun ω ↦ (past ω).im) :=
          Complex.continuous_im.comp_stronglyMeasurable hpast_meas
        have hcr_sm : StronglyMeasurable (fun ω ↦ (curr ω).re) :=
          Complex.continuous_re.comp_stronglyMeasurable
            (Complex.continuous_exp.comp_stronglyMeasurable (hΔ_meas idx).stronglyMeasurable)
        have hci_sm : StronglyMeasurable (fun ω ↦ (curr ω).im) :=
          Complex.continuous_im.comp_stronglyMeasurable
            (Complex.continuous_exp.comp_stronglyMeasurable (hΔ_meas idx).stronglyMeasurable)
        have hi_rr : Integrable (fun ω ↦ (past ω).re * (curr ω).re) μ :=
          hprod_int.norm.mono'
            ((hpr_sm.mono (ℱ.le _)).mul hcr_sm).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, norm_mul]
              exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
                (abs_nonneg _) (norm_nonneg _))
        have hi_ii : Integrable (fun ω ↦ (past ω).im * (curr ω).im) μ :=
          hprod_int.norm.mono'
            ((hpi_sm.mono (ℱ.le _)).mul hci_sm).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, norm_mul]
              exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
                (abs_nonneg _) (norm_nonneg _))
        have hi_ri : Integrable (fun ω ↦ (past ω).re * (curr ω).im) μ :=
          hprod_int.norm.mono'
            ((hpr_sm.mono (ℱ.le _)).mul hci_sm).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, norm_mul]
              exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
                (abs_nonneg _) (norm_nonneg _))
        have hi_ir : Integrable (fun ω ↦ (past ω).im * (curr ω).re) μ :=
          hprod_int.norm.mono'
            ((hpi_sm.mono (ℱ.le _)).mul hcr_sm).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, norm_mul]
              exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)
                (abs_nonneg _) (norm_nonneg _))
        have hpull : ∫ ω, past ω * curr ω ∂μ = ∫ ω, past ω ∂μ := by
          apply Complex.ext
          · have h1 : (∫ ω, past ω * curr ω ∂μ).re =
                ∫ ω, ((past ω).re * (curr ω).re - (past ω).im * (curr ω).im) ∂μ := by
              rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hprod_int]
              exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_re _ _)
            rw [h1, integral_sub hi_rr hi_ii,
              ← integral_condExp (ℱ.le (S.grid idx.castSucc))
                (f := fun ω ↦ (past ω).re * (curr ω).re),
              ← integral_condExp (ℱ.le (S.grid idx.castSucc))
                (f := fun ω ↦ (past ω).im * (curr ω).im)]
            have hp_rr : ∫ ω, μ[fun ω ↦ (past ω).re * (curr ω).re | ℱ (S.grid idx.castSucc)] ω ∂μ =
                ∫ ω, (past ω).re ∂μ := by
              have hpull_eq := condExp_mul_of_stronglyMeasurable_left (m := ℱ (S.grid idx.castSucc))
                hpr_sm
                (show Integrable ((fun ω ↦ (past ω).re) * fun ω ↦ (curr ω).re) μ from hi_rr)
                (Complex.reCLM.integrable_comp hcurr_int)
              exact (integral_congr_ae hpull_eq).trans
                (integral_congr_ae (hce_re.mono fun ω hω ↦ by simp [hω]))
            have hp_ii : ∫ ω, μ[fun ω ↦ (past ω).im * (curr ω).im | ℱ (S.grid idx.castSucc)] ω ∂μ =
                0 := by
              have hpull_eq := condExp_mul_of_stronglyMeasurable_left (m := ℱ (S.grid idx.castSucc))
                hpi_sm
                (show Integrable ((fun ω ↦ (past ω).im) * fun ω ↦ (curr ω).im) μ from hi_ii)
                (Complex.imCLM.integrable_comp hcurr_int)
              have h_z : ∫ ω, ((past ω).im *
                  μ[fun ω ↦ (curr ω).im | ℱ (S.grid idx.castSucc)] ω) ∂μ = 0 := by
                rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hce_im.mono fun ω hω ↦ by simp [hω])]
                simp
              exact (integral_congr_ae hpull_eq).trans h_z
            rw [hp_rr, hp_ii, sub_zero, ← Complex.reCLM_apply,
              ← Complex.reCLM.integral_comp_comm hpast_int]
            rfl
          · have h1 : (∫ ω, past ω * curr ω ∂μ).im =
                ∫ ω, ((past ω).re * (curr ω).im + (past ω).im * (curr ω).re) ∂μ := by
              rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hprod_int]
              exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_im _ _)
            rw [h1, integral_add hi_ri hi_ir,
              ← integral_condExp (ℱ.le (S.grid idx.castSucc))
                (f := fun ω ↦ (past ω).re * (curr ω).im),
              ← integral_condExp (ℱ.le (S.grid idx.castSucc))
                (f := fun ω ↦ (past ω).im * (curr ω).re)]
            have hp_ri : ∫ ω, μ[fun ω ↦ (past ω).re * (curr ω).im | ℱ (S.grid idx.castSucc)] ω ∂μ =
                0 := by
              have hpull_eq := condExp_mul_of_stronglyMeasurable_left (m := ℱ (S.grid idx.castSucc))
                hpr_sm
                (show Integrable ((fun ω ↦ (past ω).re) * fun ω ↦ (curr ω).im) μ from hi_ri)
                (Complex.imCLM.integrable_comp hcurr_int)
              have h_z : ∫ ω, ((past ω).re *
                  μ[fun ω ↦ (curr ω).im | ℱ (S.grid idx.castSucc)] ω) ∂μ = 0 := by
                rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hce_im.mono fun ω hω ↦ by simp [hω])]
                simp
              exact (integral_congr_ae hpull_eq).trans h_z
            have hp_ir : ∫ ω, μ[fun ω ↦ (past ω).im * (curr ω).re | ℱ (S.grid idx.castSucc)] ω ∂μ =
                ∫ ω, (past ω).im ∂μ := by
              have hpull_eq := condExp_mul_of_stronglyMeasurable_left (m := ℱ (S.grid idx.castSucc))
                hpi_sm
                (show Integrable ((fun ω ↦ (past ω).im) * fun ω ↦ (curr ω).re) μ from hi_ir)
                (Complex.reCLM.integrable_comp hcurr_int)
              exact (integral_congr_ae hpull_eq).trans
                (integral_congr_ae (hce_re.mono fun ω hω ↦ by simp [hω]))
            rw [hp_ri, hp_ir, zero_add, ← Complex.imCLM_apply,
              ← Complex.imCLM.integral_comp_comm hpast_int]
            rfl
        refine ⟨h_next_int, ?_⟩
        calc ∫ ω in A, Complex.exp (∑ k : Fin S.steps,
                if k₀ ≤ k.val ∧ k.val < d + 1 then Δ k ω else 0) ∂μ
            = ∫ ω, past ω * curr ω ∂μ := by
                rw [← integral_indicator (ℱ.le _ A hA)]
                exact integral_congr_ae (ae_of_all _ hsplit)
          _ = ∫ ω, past ω ∂μ := hpull
          _ = ∫ ω in A, Complex.exp (∑ k : Fin S.steps,
                if k₀ ≤ k.val ∧ k.val < d then Δ k ω else 0) ∂μ :=
                integral_indicator (ℱ.le _ A hA)
          _ = ((μ.real A : ℝ) : ℂ) := (ih hd (by omega)).2
      · have heq : d + 1 = k₀ := by omega
        refine ⟨h_int_of (d + 1) hk0K hKS, ?_⟩
        have hz (ω : Ω) : (∑ k : Fin S.steps,
            if k₀ ≤ k.val ∧ k.val < d + 1 then Δ k ω else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [heq]
        simp_rw [hz]; simp
  simpa [Fin.is_lt, Δ] using (hind S.steps hk₀ le_rfl).2

end GridPredictableStep

/-- Elementary Vitali-type `L¹` convergence from a.e. convergence and a uniform `L²` bound on a
probability space. -/
theorem tendsto_integral_norm_sub_of_l2_bound
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : ℕ → α → ℂ} {g : α → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf_m : ∀ n, AEStronglyMeasurable (f n) ν) (hg_m : AEStronglyMeasurable g ν)
    (hf_sq : ∀ n, Integrable (fun a ↦ ‖f n a‖ ^ 2) ν)
    (h_l2 : ∀ n, ∫ a, ‖f n a‖ ^ 2 ∂ν ≤ C)
    (h_ae : ∀ᵐ a ∂ν, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a))) :
    Integrable g ν ∧ Integrable (fun a ↦ ‖g a‖ ^ 2) ν ∧ ∫ a, ‖g a‖ ^ 2 ∂ν ≤ C ∧
    Tendsto (fun n ↦ ∫ a, ‖f n a - g a‖ ∂ν) atTop (𝓝 0) := by
  have hg_sq : Integrable (fun a ↦ ‖g a‖ ^ 2) ν ∧ ∫ a, ‖g a‖ ^ 2 ∂ν ≤ C := by
    have hfatou : ∫⁻ a, ‖g a‖ₑ ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal C := by
      calc ∫⁻ a, ‖g a‖ₑ ^ (2 : ℝ) ∂ν
          = ∫⁻ a, liminf (fun n ↦ ‖f n a‖ₑ ^ (2 : ℝ)) atTop ∂ν :=
            lintegral_congr_ae (h_ae.mono fun a ha ↦ by
              symm
              exact ((ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp
                ha.enorm).liminf_eq)
        _ ≤ liminf (fun n ↦ ∫⁻ a, ‖f n a‖ₑ ^ (2 : ℝ) ∂ν) atTop :=
            lintegral_liminf_le' fun n ↦ (hf_m n).enorm.pow_const _
        _ ≤ ENNReal.ofReal C := by
            refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
            have heq : (fun a ↦ ‖f n a‖ₑ ^ (2 : ℝ)) =
                fun a ↦ ENNReal.ofReal (‖f n a‖ ^ 2) := by
              ext a
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
                (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
            rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hf_sq n)
              (ae_of_all _ fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (h_l2 n)
    have hmem : MemLp g 2 ν := by
      rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg_m]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
    have hgi : Integrable (fun a ↦ ‖g a‖ ^ 2) ν := hmem.norm.integrable_sq
    refine ⟨hgi, ?_⟩
    have heq : (fun a ↦ ‖g a‖ₑ ^ (2 : ℝ)) = fun a ↦ ENNReal.ofReal (‖g a‖ ^ 2) := by
      ext a
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ ↦ sq_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hfatou
  have hf_int (n : ℕ) : Integrable (f n) ν :=
    (((memLp_two_iff_integrable_sq (hf_m n).norm).mpr (hf_sq n)).integrable one_le_two).mono'
      (hf_m n) (ae_of_all _ fun _ ↦ le_rfl)
  have hg_int : Integrable g ν :=
    (((memLp_two_iff_integrable_sq hg_m.norm).mpr hg_sq.1).integrable one_le_two).mono'
      hg_m (ae_of_all _ fun _ ↦ le_rfl)
  refine ⟨hg_int, hg_sq.1, hg_sq.2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let R : ℝ := 3 * (C + 1) / ε
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hCR_lt : C / R < ε / 3 := by
    dsimp [R]; field_simp [hε.ne']; nlinarith
  have htail (u : α → ℂ) (hu_i : Integrable u ν) (hu_sq : Integrable (fun a ↦ ‖u a‖ ^ 2) ν)
      (hu_l2 : ∫ a, ‖u a‖ ^ 2 ∂ν ≤ C) :
      ∫ a, (if R < ‖u a‖ then ‖u a‖ else 0) ∂ν ≤ C / R := by
    have hpt (a : α) : (if R < ‖u a‖ then ‖u a‖ else 0) ≤ ‖u a‖ ^ 2 / R := by
      split_ifs with h
      · rw [le_div_iff₀ hR_pos]; nlinarith
      · exact div_nonneg (sq_nonneg _) hR_pos.le
    have h_m : AEStronglyMeasurable (fun a ↦ if R < ‖u a‖ then ‖u a‖ else 0) ν := by
      have hs : NullMeasurableSet {a | R < ‖u a‖} ν :=
        aestronglyMeasurable_const.nullMeasurableSet_lt hu_i.aestronglyMeasurable.norm
      exact (hu_i.aestronglyMeasurable.norm.indicator₀ hs).congr (ae_of_all _ fun a ↦ by
        by_cases h : R < ‖u a‖ <;> simp [h])
    calc ∫ a, (if R < ‖u a‖ then ‖u a‖ else 0) ∂ν
        ≤ ∫ a, ‖u a‖ ^ 2 / R ∂ν :=
          integral_mono ((hu_sq.div_const R).mono' h_m (ae_of_all _ fun a ↦ by
            rw [Real.norm_of_nonneg (by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl)]
            exact hpt a)) (hu_sq.div_const R) hpt
      _ = (∫ a, ‖u a‖ ^ 2 ∂ν) / R := integral_div _ _
      _ ≤ C / R := div_le_div_of_nonneg_right hu_l2 hR_pos.le
  have htrunc_t : Tendsto (fun n ↦ ∫ a, min ‖f n a - g a‖ (2 * R) ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R)
      (fun n ↦ ((hf_m n).sub hg_m).norm.inf aestronglyMeasurable_const)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun a ↦ by
        change ‖min ‖f n a - g a‖ (2 * R)‖ ≤ 2 * R
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (by positivity))]
        exact min_le_right _ _)
      (h_ae.mono fun a ha ↦ by
        change Tendsto (fun n ↦ min ‖f n a - g a‖ (2 * R)) atTop (𝓝 0)
        simpa [sub_self, min_eq_left (by positivity : (0 : ℝ) ≤ 2 * R)] using
          (ha.sub (tendsto_const_nhds (x := g a))).norm.min
            (tendsto_const_nhds (x := 2 * R)))
    simpa using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htrunc_t (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpt (a : α) : ‖f n a - g a‖ ≤ min ‖f n a - g a‖ (2 * R) +
      (if R < ‖f n a‖ then ‖f n a‖ else 0) + (if R < ‖g a‖ then ‖g a‖ else 0) := by
    by_cases h1 : R < ‖f n a‖
    · by_cases h2 : R < ‖g a‖
      · simp only [h1, h2, ite_true]
        linarith [norm_sub_le (f n a) (g a), le_min (norm_nonneg (f n a - g a)) (by positivity :
          0 ≤ 2 * R)]
      · simp only [h1, h2, ite_true, ite_false, add_zero]
        have hle := norm_sub_le (f n a) (g a)
        by_cases hmin : ‖f n a - g a‖ ≤ 2 * R
        · rw [min_eq_left hmin]; linarith
        · rw [min_eq_right (not_le.mp hmin).le]; linarith
    · by_cases h2 : R < ‖g a‖
      · simp only [h1, h2, ite_true, ite_false, add_zero]
        have hle := norm_sub_le (f n a) (g a)
        by_cases hmin : ‖f n a - g a‖ ≤ 2 * R
        · rw [min_eq_left hmin]; linarith
        · rw [min_eq_right (not_le.mp hmin).le]; linarith
      · simp only [h1, h2, ite_false, add_zero]
        rw [min_eq_left (by linarith [norm_sub_le (f n a) (g a)])]
  have hi_min : Integrable (fun a ↦ min ‖f n a - g a‖ (2 * R)) ν :=
    Integrable.of_bound (((hf_m n).sub hg_m).norm.inf aestronglyMeasurable_const) (2 * R)
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (by positivity))]
        exact min_le_right _ _)
  have hi_t (u : α → ℂ) (hu_i : Integrable u ν) (hu_sq : Integrable (fun a ↦ ‖u a‖ ^ 2) ν) :
      Integrable (fun a ↦ if R < ‖u a‖ then ‖u a‖ else 0) ν := by
    have h_m : AEStronglyMeasurable (fun a ↦ if R < ‖u a‖ then ‖u a‖ else 0) ν := by
      have hs : NullMeasurableSet {a | R < ‖u a‖} ν :=
        aestronglyMeasurable_const.nullMeasurableSet_lt hu_i.aestronglyMeasurable.norm
      exact (hu_i.aestronglyMeasurable.norm.indicator₀ hs).congr (ae_of_all _ fun a ↦ by
        by_cases h : R < ‖u a‖ <;> simp [h])
    refine (hu_sq.div_const R).mono' h_m (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl)]
    split_ifs with h
    · rw [le_div_iff₀ hR_pos]; nlinarith
    · exact div_nonneg (sq_nonneg _) hR_pos.le
  have hle := integral_mono ((hf_int n).sub hg_int).norm
    ((hi_min.add (hi_t (f n) (hf_int n) (hf_sq n))).add (hi_t g hg_int hg_sq.1)) hpt
  have h_add1 : ∫ a, ((min ‖f n a - g a‖ (2 * R) + if R < ‖f n a‖ then ‖f n a‖ else 0) +
      if R < ‖g a‖ then ‖g a‖ else 0) ∂ν =
      (∫ a, (min ‖f n a - g a‖ (2 * R) + if R < ‖f n a‖ then ‖f n a‖ else 0) ∂ν) +
      ∫ a, (if R < ‖g a‖ then ‖g a‖ else 0) ∂ν :=
    integral_add (hi_min.add (hi_t (f n) (hf_int n) (hf_sq n))) (hi_t g hg_int hg_sq.1)
  have h_add2 : ∫ a, (min ‖f n a - g a‖ (2 * R) + if R < ‖f n a‖ then ‖f n a‖ else 0) ∂ν =
      (∫ a, min ‖f n a - g a‖ (2 * R) ∂ν) +
      ∫ a, (if R < ‖f n a‖ then ‖f n a‖ else 0) ∂ν :=
    integral_add hi_min (hi_t (f n) (hf_int n) (hf_sq n))
  have hle' : ∫ a, ‖f n a - g a‖ ∂ν ≤
      (∫ a, min ‖f n a - g a‖ (2 * R) ∂ν) +
      (∫ a, (if R < ‖f n a‖ then ‖f n a‖ else 0) ∂ν) +
      ∫ a, (if R < ‖g a‖ then ‖g a‖ else 0) ∂ν := by
    calc ∫ a, ‖f n a - g a‖ ∂ν
        ≤ ∫ a, ((min ‖f n a - g a‖ (2 * R) + if R < ‖f n a‖ then ‖f n a‖ else 0) +
            if R < ‖g a‖ then ‖g a‖ else 0) ∂ν := hle
      _ = _ := by rw [h_add1, h_add2]
  have htn := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ le_min (norm_nonneg _) (by positivity))] at htn
  have hdist : dist (∫ a, ‖f n a - g a‖ ∂ν) 0 = ∫ a, ‖f n a - g a‖ ∂ν := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [hdist]
  linarith [hle', htail (f n) (hf_int n) (hf_sq n) (h_l2 n), htail g hg_int hg_sq.1 hg_sq.2]


end GirsanovCore


section GridStepApprox

variable {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- Construct a uniformly `M`-bounded `GridPredictableStep` approximating `V : Fin m → TBoundedSP`
by refining onto the sorted union of all interval endpoints plus `E ⊆ [0, T]` and radially
clamping onto the closed Euclidean ball of radius `M`. -/
def GridPredictableStep.ofTBoundedSP (T : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (V : Fin m → TBoundedSP T ℱ) (E : Finset ℝ≥0) (hE : ∀ t ∈ E, t ≤ T) :
    GridPredictableStep m ℱ T :=
  let rawPts : Finset ℝ≥0 :=
    ({0, T} ∪ E) ∪ Finset.univ.biUnion fun j ↦
      (V j).val.value.support.biUnion fun p ↦ {min p.1 T, min p.2 T}
  let eFin := rawPts.orderIsoOfFin rfl
  have hcard_pos : 1 ≤ rawPts.card :=
    Finset.card_pos.mpr ⟨0, by simp [rawPts]⟩
  let N : ℕ := rawPts.card - 1
  have hN_eq : N + 1 = rawPts.card := Nat.sub_add_cancel hcard_pos
  let grid : Fin (N + 1) → ℝ≥0 := fun k ↦ (eFin ⟨k.val, by omega⟩).val
  have hgrid_mono : Monotone grid := fun a b hab ↦
    eFin.monotone (show (⟨a.val, by omega⟩ : Fin rawPts.card) ≤ ⟨b.val, by omega⟩ from hab)
  have hgrid_zero : grid 0 = 0 := by
    have h0_mem : (0 : ℝ≥0) ∈ rawPts := by simp [rawPts]
    refine le_antisymm ?_ bot_le
    have : NeZero rawPts.card := ⟨by omega⟩
    let k0 := eFin.symm ⟨0, h0_mem⟩
    have : grid 0 ≤ (eFin k0).val :=
      eFin.monotone (Fin.zero_le k0)
    simpa [k0] using this
  have hgrid_last : grid (Fin.last N) = T := by
    have hT_mem : T ∈ rawPts := by simp [rawPts]
    have hle_all : ∀ x ∈ rawPts, x ≤ T := by
      intro x hx
      simp only [rawPts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with ((rfl | rfl) | hx) | ⟨j, p, _, (rfl | rfl)⟩
      · exact bot_le
      · exact le_rfl
      · exact hE x hx
      · exact min_le_right _ _
      · exact min_le_right _ _
    refine le_antisymm (hle_all _ (eFin _).property) ?_
    let kT := eFin.symm ⟨T, hT_mem⟩
    have : (eFin kT).val ≤ grid (Fin.last N) :=
      eFin.monotone (show kT ≤ ⟨N, by omega⟩ by change kT.val ≤ N; omega)
    simpa [kT] using this
  let rawCoeff (k : Fin N) (ω : Ω) (j : Fin m) : ℝ :=
    ∑ p ∈ (V j).val.value.support.filter (fun p ↦ p.1 ≤ grid k.castSucc ∧ grid k.succ ≤ p.2),
      (V j).val.value p ω
  let coeff (k : Fin N) (ω : Ω) : Fin m → ℝ := clampBall M (rawCoeff k ω)
  { steps := N
    grid := grid
    grid_mono := hgrid_mono
    grid_zero := hgrid_zero
    grid_last := hgrid_last
    coeff := coeff
    coeff_meas := fun k j ↦ by
      have hraw (i : Fin m) : Measurable[ℱ (grid k.castSucc)] (fun ω ↦ rawCoeff k ω i) := by
        refine Finset.measurable_sum _ fun p hp ↦ ?_
        have hp1 : p.1 ≤ grid k.castSucc := (Finset.mem_filter.mp hp).2.1
        exact ((V i).val.measurable_value p).mono (ℱ.mono hp1) le_rfl
      have hpi : Measurable[ℱ (grid k.castSucc)] (fun ω ↦ rawCoeff k ω) :=
        @measurable_pi_iff Ω (Fin m) (fun _ ↦ ℝ) (ℱ (grid k.castSucc)) _ (fun ω ↦ rawCoeff k ω)
          |>.mpr hraw
      exact (measurable_pi_apply j).comp ((measurable_clampBall M).comp hpi)
    bound := M
    bound_nonneg := hM
    coeff_bound := fun k ω ↦ clampBall_sq_le (rawCoeff k ω) }

/-- Every point `x ∈ E` belongs to the range of
`(GridPredictableStep.ofTBoundedSP T hM V E hE).grid`. -/
theorem GridPredictableStep.mem_range_grid_ofTBoundedSP (T : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (V : Fin m → TBoundedSP T ℱ) (E : Finset ℝ≥0) (hE : ∀ t ∈ E, t ≤ T)
    {x : ℝ≥0} (hx : x ∈ E) :
    ∃ k : Fin ((GridPredictableStep.ofTBoundedSP T hM V E hE).steps + 1),
      (GridPredictableStep.ofTBoundedSP T hM V E hE).grid k = x := by
  let rawPts : Finset ℝ≥0 :=
    ({0, T} ∪ E) ∪ Finset.univ.biUnion fun j ↦
      (V j).val.value.support.biUnion fun p ↦ {min p.1 T, min p.2 T}
  have hx_mem : x ∈ rawPts := by simp [rawPts, hx]
  let k := (rawPts.orderIsoOfFin rfl).symm ⟨x, hx_mem⟩
  have hcard_pos : 1 ≤ rawPts.card := Finset.card_pos.mpr ⟨0, by simp [rawPts]⟩
  refine ⟨⟨k.val, by change k.val < rawPts.card - 1 + 1; omega⟩, ?_⟩
  change ((rawPts.orderIsoOfFin rfl) k).val = x
  simp [k]

/-- Pointwise `1`-Lipschitz domination: on `(0, T]`, `clampBall M` never increases Euclidean
distance to any vector in the closed `M`-ball. -/
theorem GridPredictableStep.ofTBoundedSP_eval_dist_le (T : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (V : Fin m → TBoundedSP T ℱ) (E : Finset ℝ≥0) (hE : ∀ t ∈ E, t ≤ T)
    {t : ℝ≥0} (ht : t ∈ Ioc (0 : ℝ≥0) T) (ω : Ω)
    (v : Fin m → ℝ) (hv : ∑ j : Fin m, (v j) ^ 2 ≤ M ^ 2) :
    let S := GridPredictableStep.ofTBoundedSP T hM V E hE
    ∑ j : Fin m, (S.eval j t ω - v j) ^ 2 ≤ ∑ j : Fin m, ((V j).val t ω - v j) ^ 2 := by
  intro S
  let rawPts : Finset ℝ≥0 :=
    ({0, T} ∪ E) ∪ Finset.univ.biUnion fun j ↦
      (V j).val.value.support.biUnion fun p ↦ {min p.1 T, min p.2 T}
  -- Find the unique cell `(S.grid k.castSucc, S.grid k.succ]` containing `t`
  have hex : ∃ n : ℕ, ∃ h : n < S.steps,
      t ∈ Ioc (S.grid ⟨n, by omega⟩) (S.grid ⟨n + 1, by omega⟩) := by
    have hge : ∃ n : ℕ, ∃ h : n < S.steps + 1, t ≤ S.grid ⟨n, h⟩ :=
      ⟨S.steps, Nat.lt_succ_self _, by
        change t ≤ S.grid (Fin.last S.steps); rw [S.grid_last]; exact ht.2⟩
    let n₁ := Nat.find hge
    obtain ⟨hn1_lt, hn1_le⟩ := Nat.find_spec hge
    have hn1_pos : 0 < n₁ := by
      by_contra h0
      have h0eq : n₁ = 0 := by omega
      have hzero : S.grid ⟨n₁, hn1_lt⟩ = 0 := by
        have : (⟨n₁, hn1_lt⟩ : Fin (S.steps + 1)) = 0 := Fin.ext h0eq
        rw [this, S.grid_zero]
      rw [hzero] at hn1_le
      exact not_lt.mpr hn1_le ht.1
    have hprev := Nat.find_min hge (show n₁ - 1 < n₁ by omega)
    push Not at hprev
    refine ⟨n₁ - 1, by omega, hprev (by omega), ?_⟩
    have heq : (⟨n₁ - 1 + 1, by omega⟩ : Fin (S.steps + 1)) = ⟨n₁, hn1_lt⟩ :=
      Fin.ext (by change n₁ - 1 + 1 = n₁; omega)
    rwa [heq]
  obtain ⟨n₀, hn₀, hmem₀⟩ := hex
  let k₀ : Fin S.steps := ⟨n₀, hn₀⟩
  have hdisj (k : Fin S.steps) (hk : k ≠ k₀) : t ∉ Ioc (S.grid k.castSucc) (S.grid k.succ) := by
    intro hm
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hle : S.grid k.succ ≤ S.grid k₀.castSucc :=
        S.grid_mono (show k.val + 1 ≤ k₀.val by omega)
      exact not_lt.mpr (hm.2.trans hle) hmem₀.1
    · have hle : S.grid k₀.succ ≤ S.grid k.castSucc :=
        S.grid_mono (show k₀.val + 1 ≤ k.val by omega)
      exact not_lt.mpr (hmem₀.2.trans hle) hm.1
  have heval (j : Fin m) : S.eval j t ω = S.coeff k₀ ω j := by
    dsimp only [GridPredictableStep.eval]
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem (hdisj k hk) _)
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    exact Set.indicator_of_mem (show t ∈ Ioc (S.grid k₀.castSucc) (S.grid k₀.succ) from hmem₀) _
  have hk_lt : k₀.val < rawPts.card := lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)
  have hks_lt : k₀.val + 1 < rawPts.card := by
    have hstep : S.steps = rawPts.card - 1 := rfl
    have hcard : 2 ≤ rawPts.card :=
      Finset.one_lt_card.mpr ⟨0, by simp [rawPts], T, by simp [rawPts], by
        intro h0T; have : 0 < T := lt_of_lt_of_le ht.1 ht.2; exact this.ne h0T⟩
    have := k₀.isLt; omega
  have hV_eq (j : Fin m) :
      (V j).val t ω =
        ∑ p ∈ (V j).val.value.support.filter
            (fun p ↦ p.1 ≤ S.grid k₀.castSucc ∧ S.grid k₀.succ ≤ p.2),
          (V j).val.value p ω := by
    rw [SimpleProcess.apply_eq, Finset.sum_filter]
    have hbot0 : ({⊥} : Set ℝ≥0).indicator (fun _ ↦ (V j).val.valueBot ω) t = 0 :=
      Set.indicator_of_notMem (by simp [ht.1.ne']) _
    rw [hbot0, zero_add, Finsupp.sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_no_mid (x : ℝ≥0) (hx : x ∈ rawPts) :
        ¬ (S.grid k₀.castSucc < x ∧ x < S.grid k₀.succ) := by
      rintro ⟨h1, h2⟩
      let m_idx := (rawPts.orderIsoOfFin rfl).symm ⟨x, hx⟩
      have h_l : k₀.val < m_idx.val := by
        by_contra hge; push Not at hge
        have : x ≤ S.grid k₀.castSucc := by
          have hle := (rawPts.orderIsoOfFin rfl).monotone
            (show (m_idx : Fin rawPts.card) ≤ ⟨k₀.val, hk_lt⟩ from hge)
          have h1' : (⟨x, hx⟩ : rawPts) ≤ (rawPts.orderIsoOfFin rfl) ⟨k₀.val, hk_lt⟩ := by
            simpa [m_idx] using hle
          exact h1'
        exact not_lt.mpr this h1
      have h_r : m_idx.val < k₀.val + 1 := by
        by_contra hge; push Not at hge
        have : S.grid k₀.succ ≤ x := by
          have hle := (rawPts.orderIsoOfFin rfl).monotone
            (show (⟨k₀.val + 1, hks_lt⟩ : Fin rawPts.card) ≤ m_idx from hge)
          have h2' : (rawPts.orderIsoOfFin rfl) ⟨k₀.val + 1, hks_lt⟩ ≤ (⟨x, hx⟩ : rawPts) := by
            simpa [m_idx] using hle
          exact h2'
        exact not_lt.mpr this h2
      omega
    have hp1_mem : min p.1 T ∈ rawPts := by
      simp only [rawPts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr ⟨j, p, hp, Or.inl rfl⟩
    have hp2_mem : min p.2 T ∈ rawPts := by
      simp only [rawPts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr ⟨j, p, hp, Or.inr rfl⟩
    have hiff : t ∈ Ioc p.1 p.2 ↔ (p.1 ≤ S.grid k₀.castSucc ∧ S.grid k₀.succ ≤ p.2) := by
      constructor
      · rintro ⟨ht1, ht2⟩
        have h1 : p.1 ≤ S.grid k₀.castSucc := by
          by_contra hgt; push Not at hgt
          have hp1T : min p.1 T = p.1 := min_eq_left (ht1.le.trans ht.2)
          exact hp_no_mid p.1 (hp1T ▸ hp1_mem) ⟨hgt, ht1.trans_le hmem₀.2⟩
        have h2 : S.grid k₀.succ ≤ p.2 := by
          by_contra hlt; push Not at hlt
          have hT_le : S.grid k₀.succ ≤ T :=
            calc S.grid k₀.succ ≤ S.grid (Fin.last S.steps) := S.grid_mono (Fin.le_last _)
              _ = T := S.grid_last
          have hp2T : min p.2 T = p.2 := min_eq_left (hlt.le.trans hT_le)
          exact hp_no_mid p.2 (hp2T ▸ hp2_mem) ⟨hmem₀.1.trans_le ht2, hlt⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans_lt hmem₀.1, hmem₀.2.trans h2⟩
    by_cases hm : t ∈ Ioc p.1 p.2
    · rw [Set.indicator_of_mem hm, ite_eq_left (hiff.mp hm)]
    · rw [Set.indicator_of_notMem hm, ite_eq_right (mt hiff.mpr hm)]
  simp_rw [heval]
  have hcl := clampBall_dist_sq_le hM (fun j ↦ (V j).val t ω) v hv
  refine le_trans ?_ hcl
  refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  dsimp only [S, GridPredictableStep.ofTBoundedSP]
  have hfun : (fun i : Fin m ↦
      ∑ p ∈ (V i).val.value.support.filter
        (fun p ↦ p.1 ≤ ((rawPts.orderIsoOfFin rfl) ⟨k₀.val, hk_lt⟩).val ∧
          ((rawPts.orderIsoOfFin rfl) ⟨k₀.val + 1, hks_lt⟩).val ≤ p.2),
        (V i).val.value p ω) = fun i : Fin m ↦ (V i).val t ω :=
    funext fun i ↦ (hV_eq i).symm
  congr 3

/-- Converts a `GridPredictableStep` into a `TBoundedSP T ℱ` componentwise. -/
def GridPredictableStep.toTBoundedSP {T : ℝ≥0} (S : GridPredictableStep m ℱ T) (j : Fin m) :
    TBoundedSP T ℱ :=
  ⟨Finset.univ.sum fun k : Fin S.steps ↦
      ⟨0, Finsupp.single (S.grid k.castSucc, S.grid k.succ) (S.coeff k · j),
        fun p hp ↦ by
          have hp_eq : p = (S.grid k.castSucc, S.grid k.succ) := by
            by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
          subst hp_eq
          exact S.grid_mono k.castSucc_le_succ,
        measurable_const,
        fun p hp ↦ by
          have hp_eq : p = (S.grid k.castSucc, S.grid k.succ) := by
            by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
          subst hp_eq
          rw [Finsupp.single_eq_same]
          exact S.coeff_meas k j,
        ⟨0, fun _ ↦ by simp⟩,
        ⟨S.bound, fun p hp ω ↦ by
          have hp_eq : p = (S.grid k.castSucc, S.grid k.succ) := by
            by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
          subst hp_eq
          rw [Finsupp.single_eq_same, Real.norm_eq_abs]
          have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (S.coeff k ω i))
            (Finset.mem_univ j)).trans (S.coeff_bound k ω)
          nlinarith [abs_nonneg (S.coeff k ω j), sq_abs (S.coeff k ω j), S.bound_nonneg]⟩⟩,
    fun p hp ↦ by
      have hex : ∃ k : Fin S.steps, p = (S.grid k.castSucc, S.grid k.succ) := by
        by_contra hall; push Not at hall
        apply Finsupp.mem_support_iff.mp hp
        have hsum_val : ∀ (s : Finset (Fin S.steps)) (g : Fin S.steps → SimpleProcess ℝ ℱ),
            (s.sum g).value = s.sum fun k ↦ (g k).value := by
          intro s g; classical
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (g a).value + (s.sum g).value = _; rw [ih]
        rw [hsum_val, Finset.sum_apply']
        exact Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne (hall k)
      obtain ⟨k, rfl⟩ := hex
      calc S.grid k.succ ≤ S.grid (Fin.last S.steps) := S.grid_mono (Fin.le_last _)
        _ = T := S.grid_last⟩


end GridStepApprox

end OptimizationDynamics.OptimalControl.Stochastic
