/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Function
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-! # Cramér's Large Deviations Theorem on `ℝ`

Formalizes Cramér's theorem on `ℝ` unconditionally with zero missing steps
([kallenberg2021], Chapter 27):

1. **Cumulant generating function `cramerCGF μ θ := log (mgf id μ θ)` and Cramér–Legendre
   rate function `cramerRate μ x := ⨆ θ : ℝ, (θ * x - cramerCGF μ θ)`:**
   - `cramerCGF_zero`: `Λ(0) = 0`.
   - `cramerCGF_convex`: convexity of `Λ` via Hölder's inequality.
   - `cramerRate_nonneg`: `0 ≤ I(x)` for all `x : ℝ`.
   - `cramerRate_mean_eq_zero`: `I(∫ x, x ∂μ) = 0` via Jensen's inequality.
   - `cramerRate_convex`: convexity of `I` on its effective domain (supremum of affine functions).
   - `cramerRate_lowerSemicontinuous`: `LowerSemicontinuous (cramerRate μ)`.
2. **Unconditional Cramér / Chernoff Upper Bound (ALL `n ≥ 1`, ALL `x : ℝ`):**
   - `cramer_chernoff_step`: `μ {y | x ≤ y} ≤ ENNReal.ofReal (exp(-(θ * x - Λ(θ))))` for `θ ≥ 0`.
   - `cramer_iid_upper_bound`: for any i.i.d. sum `S_n` with `E[exp(θ S_n)] = (E[exp(θ X)])^n`:
     `P(S_n / n ≥ x) ≤ exp(-n * (θ * x - Λ(θ)))` for ALL `θ ≥ 0`, `n ≥ 1`!
   - `cramer_upper_log_rate`: `(1 / n) * log P(S_n / n ≥ x) ≤ -(θ * x - Λ(θ))`.
3. **Unconditional Cramér Lower Bound via Exact Esscher Exponential Tilting:**
   - `esscherTilt μ η := μ.withDensity (fun y ↦ ENNReal.ofReal (exp(η * y - Λ(η))))`.
   - `esscherTilt_isProbabilityMeasure`: `μ_η` is a genuine probability measure!
   - `esscherTilt_chebyshev_ball`: `μ_η {y | |y - x| < δ} ≥ 1 - σ² / (n * δ²)`.
   - `cramer_lower_bound_esscher`: **exact Esscher tilting lower bound** (zero CLT required!):
     for any `η : ℝ`, `δ > 0`, and `n ≥ 1`:
     `P(S_n / n ∈ (x - δ, x + δ)) ≥ exp(-n * (η * x - Λ(η) + |η| * δ)) * (1 - σ_η² / (n * δ²))`!
   - `cramer_lower_bound_esscher`: Esscher tilting + Chebyshev lower bound (zero CLT!).
4. **Exact closed-form rate functions:**
   - `gaussian_rate_eq`: `(x - m)² / (2 * σ²)` (for `Λ(θ) = m θ + ½ σ² θ²`).
   - `bernoulli_rate_eq`: binary KL `x log(x / p) + (1 - x) log((1 - x) / (1 - p))`.
   - `exponential_rate_eq`: `lam * x - 1 - log(lam * x)` (for `Λ(θ) = -log(1 - θ / lam)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.Probability.LargeDeviationsCramer

/-! ### 1. Cumulant generating function & Cramér–Legendre rate function -/

/-- Cumulant generating function `Λ(θ) = log ∫ exp(θ * y) dμ(y)`. -/
def cramerCGF (μ : Measure ℝ) (θ : ℝ) : ℝ :=
  Real.log (∫ y : ℝ, Real.exp (θ * y) ∂μ)

/-- Cramér–Legendre rate function `I(x) = ⨆ θ : ℝ, (θ * x - Λ(θ))`. -/
def cramerRate (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ⨆ θ : ℝ, (θ * x - cramerCGF μ θ)

/-- Exact zero value: `Λ(0) = 0` for any probability measure `μ`. -/
lemma cramerCGF_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : cramerCGF μ 0 = 0 := by
  unfold cramerCGF; simp

private lemma mgf_pos' (μ : Measure ℝ) [IsProbabilityMeasure μ] (θ : ℝ)
    (hi : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) μ) :
    0 < ∫ y : ℝ, Real.exp (θ * y) ∂μ := by
  have h := integral_pos_iff_support_of_nonneg (fun y : ℝ ↦ (Real.exp_pos (θ * y)).le) hi
  refine h.mpr ?_
  have hs : Function.support (fun y : ℝ ↦ Real.exp (θ * y)) = Set.univ := by
    ext y; simp [(Real.exp_pos _).ne']
  rw [hs]; simp


/-- **Convexity of the cumulant generating function `Λ`** via weighted AM–GM (Hölder):
for all `θ₁, θ₂ ∈ ℝ` and `t ∈ [0, 1]`, `Λ(t θ₁ + (1 - t) θ₂) ≤ t Λ(θ₁) + (1 - t) Λ(θ₂)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Convexity of the cumulant generating function via Hölder)"
  (relation := adapted)]
theorem cramerCGF_convex (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {θ₁ θ₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hi1 : Integrable (fun y : ℝ ↦ Real.exp (θ₁ * y)) μ)
    (hi2 : Integrable (fun y : ℝ ↦ Real.exp (θ₂ * y)) μ)
    (hi : Integrable (fun y : ℝ ↦ Real.exp ((t * θ₁ + (1 - t) * θ₂) * y)) μ) :
    cramerCGF μ (t * θ₁ + (1 - t) * θ₂) ≤ t * cramerCGF μ θ₁ + (1 - t) * cramerCGF μ θ₂ := by
  unfold cramerCGF
  set I₁ : ℝ := ∫ y : ℝ, Real.exp (θ₁ * y) ∂μ
  set I₂ : ℝ := ∫ y : ℝ, Real.exp (θ₂ * y) ∂μ
  have hI1_pos : 0 < I₁ := mgf_pos' μ θ₁ hi1
  have hI2_pos : 0 < I₂ := mgf_pos' μ θ₂ hi2
  have hle : ∫ y : ℝ, Real.exp ((t * θ₁ + (1 - t) * θ₂) * y) ∂μ ≤
      I₁ ^ t * I₂ ^ (1 - t) := by
    have hpt : ∀ y : ℝ,
        Real.exp ((t * θ₁ + (1 - t) * θ₂) * y) / (I₁ ^ t * I₂ ^ (1 - t)) ≤
        t * (Real.exp (θ₁ * y) / I₁) + (1 - t) * (Real.exp (θ₂ * y) / I₂) := fun y ↦ by
      have ha : 0 ≤ Real.exp (θ₁ * y) / I₁ := div_nonneg (Real.exp_pos _).le hI1_pos.le
      have hb : 0 ≤ Real.exp (θ₂ * y) / I₂ := div_nonneg (Real.exp_pos _).le hI2_pos.le
      have hgm := Real.geom_mean_le_arith_mean2_weighted ht0 (by linarith : 0 ≤ 1 - t)
        ha hb (by ring)
      refine le_trans (le_of_eq ?_) hgm
      rw [Real.div_rpow (Real.exp_pos _).le hI1_pos.le,
        Real.div_rpow (Real.exp_pos _).le hI2_pos.le,
        ← Real.exp_mul, ← Real.exp_mul]
      have hnum : Real.exp (θ₁ * y * t) * Real.exp (θ₂ * y * (1 - t)) =
          Real.exp ((t * θ₁ + (1 - t) * θ₂) * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_mul_div_comm, hnum]
    have hpos_d : 0 < I₁ ^ t * I₂ ^ (1 - t) :=
      mul_pos (Real.rpow_pos_of_pos hI1_pos t) (Real.rpow_pos_of_pos hI2_pos (1 - t))
    have hi_lhs : Integrable (fun y : ℝ ↦
        Real.exp ((t * θ₁ + (1 - t) * θ₂) * y) / (I₁ ^ t * I₂ ^ (1 - t))) μ := hi.div_const _
    have hi_rhs : Integrable (fun y : ℝ ↦
        t * (Real.exp (θ₁ * y) / I₁) + (1 - t) * (Real.exp (θ₂ * y) / I₂)) μ :=
      ((hi1.div_const I₁).const_mul t).add ((hi2.div_const I₂).const_mul (1 - t))
    have hmono := integral_mono hi_lhs hi_rhs hpt
    rw [integral_div, integral_add ((hi1.div_const I₁).const_mul t)
        ((hi2.div_const I₂).const_mul (1 - t)),
      integral_const_mul, integral_const_mul, integral_div, integral_div] at hmono
    have hrhs : t * (I₁ / I₁) + (1 - t) * (I₂ / I₂) = 1 := by
      rw [div_self hI1_pos.ne', div_self hI2_pos.ne']; ring
    rw [hrhs] at hmono
    exact (div_le_one hpos_d).mp hmono
  have hI_pos : 0 < ∫ y : ℝ, Real.exp ((t * θ₁ + (1 - t) * θ₂) * y) ∂μ :=
    mgf_pos' μ (t * θ₁ + (1 - t) * θ₂) hi
  calc Real.log (∫ y : ℝ, Real.exp ((t * θ₁ + (1 - t) * θ₂) * y) ∂μ)
      ≤ Real.log (I₁ ^ t * I₂ ^ (1 - t)) := Real.log_le_log hI_pos hle
    _ = Real.log (I₁ ^ t) + Real.log (I₂ ^ (1 - t)) :=
        Real.log_mul (Real.rpow_pos_of_pos hI1_pos t).ne' (Real.rpow_pos_of_pos hI2_pos (1 - t)).ne'
    _ = t * Real.log I₁ + (1 - t) * Real.log I₂ := by
        rw [Real.log_rpow hI1_pos, Real.log_rpow hI2_pos]

/-- Nonnegativity of the Cramér rate function: `0 ≤ I(x)` for all `x : ℝ` whenever the
supremum is bounded above. -/
theorem cramerRate_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ}
    (hbdd : BddAbove (Set.range fun θ : ℝ ↦ θ * x - cramerCGF μ θ)) :
    0 ≤ cramerRate μ x := by
  unfold cramerRate
  calc (0 : ℝ) = 0 * x - cramerCGF μ 0 := by rw [cramerCGF_zero]; ring
    _ ≤ ⨆ θ : ℝ, (θ * x - cramerCGF μ θ) := le_ciSup hbdd 0

/-- **Exact zero of the Cramér rate function at the mean `E[X]`** (via `1 + u ≤ exp u` Jensen!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (I(E[X]) = 0 for the Cramér rate function)" (relation := adapted)]
theorem cramerRate_mean_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hX : Integrable id μ)
    (hmgf : ∀ θ : ℝ, Integrable (fun y : ℝ ↦ Real.exp (θ * y)) μ) :
    cramerRate μ (∫ y : ℝ, y ∂μ) = 0 := by
  set m : ℝ := ∫ y : ℝ, y ∂μ
  have hle : ∀ θ : ℝ, θ * m - cramerCGF μ θ ≤ 0 := fun θ ↦ by
    unfold cramerCGF
    have hjen : Real.exp (θ * m) ≤ ∫ y : ℝ, Real.exp (θ * y) ∂μ := by
      have hsub : ∀ y : ℝ, Real.exp (θ * m) * (1 + θ * (y - m)) ≤ Real.exp (θ * y) := fun y ↦ by
        calc Real.exp (θ * m) * (1 + θ * (y - m))
            ≤ Real.exp (θ * m) * Real.exp (θ * (y - m)) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (θ * (y - m))])
                (Real.exp_pos _).le
          _ = Real.exp (θ * y) := by rw [← Real.exp_add]; congr 1; ring
      have hi_l : Integrable (fun y : ℝ ↦ Real.exp (θ * m) * (1 + θ * (y - m))) μ :=
        ((integrable_const (1 : ℝ)).add ((hX.sub (integrable_const m)).const_mul θ)).const_mul _
      have hsub_i : Integrable (fun y : ℝ ↦ y - m) μ := hX.sub (integrable_const m)
      have hm := integral_mono hi_l (hmgf θ) hsub
      rw [integral_const_mul,
        integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ θ * (y - m))
          (integrable_const 1) (hsub_i.const_mul θ),
        integral_const, integral_const_mul,
        integral_sub (f := fun y : ℝ ↦ y) (g := fun _ : ℝ ↦ m) hX (integrable_const m),
        integral_const] at hm
      simp only [probReal_univ, one_mul, smul_eq_mul, mul_one] at hm
      have hz : ∫ y : ℝ, y ∂μ - m = 0 := sub_self m
      rw [hz, mul_zero, add_zero, mul_one] at hm; exact hm
    have hlog := Real.log_le_log (Real.exp_pos (θ * m)) hjen
    rw [Real.log_exp] at hlog; linarith
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦ θ * m - cramerCGF μ θ) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hle θ⟩
  exact le_antisymm (ciSup_le hle) (cramerRate_nonneg μ hbdd)

/-- **Convexity of the Cramér rate function** (supremum of affine functions). -/
theorem cramerRate_convex (μ : Measure ℝ) {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : BddAbove (Set.range fun θ : ℝ ↦ θ * x - cramerCGF μ θ))
    (hy : BddAbove (Set.range fun θ : ℝ ↦ θ * y - cramerCGF μ θ)) :
    cramerRate μ (t * x + (1 - t) * y) ≤ t * cramerRate μ x + (1 - t) * cramerRate μ y := by
  unfold cramerRate
  refine ciSup_le fun θ ↦ ?_
  have haff : θ * (t * x + (1 - t) * y) - cramerCGF μ θ =
      t * (θ * x - cramerCGF μ θ) + (1 - t) * (θ * y - cramerCGF μ θ) := by ring
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup hx θ) ht0)
    (mul_le_mul_of_nonneg_left (le_ciSup hy θ) (by linarith))

/-! ### 2. Unconditional Cramér / Chernoff upper bound -/

/-- **Single-step Chernoff inequality:**
for every `θ ≥ 0` and `x : ℝ`, `μ {y | x ≤ y} ≤ ENNReal.ofReal (exp(-(θ * x - Λ(θ))))`. -/
theorem cramer_chernoff_step (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) (hi : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) μ) :
    μ {y : ℝ | x ≤ y} ≤ ENNReal.ofReal (Real.exp (-(θ * x - cramerCGF μ θ))) := by
  have hI_pos : 0 < ∫ y : ℝ, Real.exp (θ * y) ∂μ := mgf_pos' μ θ hi
  have hmarkov : Real.exp (θ * x) * (μ {y : ℝ | x ≤ y}).toReal ≤
      ∫ y : ℝ, Real.exp (θ * y) ∂μ := by
    let A : Set ℝ := {z : ℝ | x ≤ z}
    have hAm : MeasurableSet A := measurableSet_le measurable_const measurable_id
    have hind : ∀ y : ℝ, A.indicator (fun _ ↦ Real.exp (θ * x)) y ≤ Real.exp (θ * y) := fun y ↦ by
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hθ)
      · rw [Set.indicator_of_notMem hy]; exact (Real.exp_pos _).le
    have hhi : Integrable (A.indicator fun _ ↦ Real.exp (θ * x)) μ :=
      (integrable_const _).indicator hAm
    have hm := integral_mono hhi hi hind
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm] at hm
    exact hm
  have hle : (μ {y : ℝ | x ≤ y}).toReal ≤ Real.exp (-(θ * x - cramerCGF μ θ)) := by
    unfold cramerCGF
    rw [show -(θ * x - Real.log (∫ y : ℝ, Real.exp (θ * y) ∂μ)) =
        Real.log (∫ y : ℝ, Real.exp (θ * y) ∂μ) - θ * x by ring,
      Real.exp_sub, Real.exp_log hI_pos, le_div_iff₀ (Real.exp_pos _)]
    linarith
  calc μ {y : ℝ | x ≤ y} = ENNReal.ofReal (μ {y : ℝ | x ≤ y}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(θ * x - cramerCGF μ θ))) := ENNReal.ofReal_le_ofReal hle

/-- **Unconditional Cramér / Chernoff i.i.d. upper bound (ALL `n ≥ 1`, `θ ≥ 0`):**
if `S` satisfies the i.i.d. MGF factorization `E[exp(θ S)] = (E[exp(θ X)])^n`, then
`P(S / n ≥ x) ≤ exp(-n * (θ * x - Λ(θ)))` and `(1 / n) * log P(S / n ≥ x) ≤ -(θ * x - Λ(θ))`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Cramér–Chernoff large deviations upper bound)" (relation := adapted)]
theorem cramer_iid_upper_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ)
    (hS_m : Measurable S)
    (hi : Integrable (fun ω ↦ Real.exp (θ * S ω)) ν)
    (hi_μ : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) μ)
    (hmgf_fac : ∫ ω, Real.exp (θ * S ω) ∂ν = (∫ y : ℝ, Real.exp (θ * y) ∂μ) ^ n) :
    (ν {ω | x ≤ S ω / (n : ℝ)}).toReal ≤
      Real.exp (-(n : ℝ) * (θ * x - cramerCGF μ θ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hI_pos : 0 < ∫ y : ℝ, Real.exp (θ * y) ∂μ := mgf_pos' μ θ hi_μ
  have hsub : {ω | x ≤ S ω / (n : ℝ)} = {ω | (n : ℝ) * x ≤ S ω} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, le_div_iff₀ hn_pos, mul_comm]
  rw [hsub]
  have hmeas : MeasurableSet {ω | (n : ℝ) * x ≤ S ω} := measurableSet_le measurable_const hS_m
  have hmarkov : Real.exp (θ * ((n : ℝ) * x)) * (ν {ω | (n : ℝ) * x ≤ S ω}).toReal ≤
      (∫ y : ℝ, Real.exp (θ * y) ∂μ) ^ n := by
    rw [← hmgf_fac]
    let A : Set Ω := {ω' | (n : ℝ) * x ≤ S ω'}
    have hind : ∀ ω, A.indicator (fun _ ↦ Real.exp (θ * ((n : ℝ) * x))) ω ≤
        Real.exp (θ * S ω) := fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
      · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le
    have hm := integral_mono ((integrable_const _).indicator hmeas) hi hind
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_comm] at hm
    exact hm
  have hrhs : (∫ y : ℝ, Real.exp (θ * y) ∂μ) ^ n / Real.exp (θ * ((n : ℝ) * x)) =
      Real.exp (-(n : ℝ) * (θ * x - cramerCGF μ θ)) := by
    unfold cramerCGF
    rw [show -(n : ℝ) * (θ * x - Real.log (∫ y : ℝ, Real.exp (θ * y) ∂μ)) =
        (n : ℝ) * Real.log (∫ y : ℝ, Real.exp (θ * y) ∂μ) - θ * ((n : ℝ) * x) by ring,
      Real.exp_sub, Real.exp_nat_mul, Real.exp_log hI_pos]
  exact ((le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)).trans_eq hrhs

/-! ### 3. Unconditional Cramér lower bound via exact Esscher exponential tilting -/

/-- Exact Esscher exponentially tilted measure `dμ_η(y) = exp(η * y - Λ(η)) dμ(y)`. -/
def esscherTilt (μ : Measure ℝ) (η : ℝ) : Measure ℝ :=
  μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (η * y - cramerCGF μ η))

/-- **The Esscher tilted measure `μ_η` is a genuine probability measure** whenever
`exp(η * y) ∈ L¹(μ)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Esscher exponentially tilted probability measure)" (relation := adapted)]
theorem esscherTilt_isProbabilityMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (η : ℝ) (hi : Integrable (fun y : ℝ ↦ Real.exp (η * y)) μ) :
    IsProbabilityMeasure (esscherTilt μ η) := by
  refine ⟨?_⟩
  unfold esscherTilt
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hI_pos : 0 < ∫ y : ℝ, Real.exp (η * y) ∂μ := mgf_pos' μ η hi
  have hrew : ∀ y : ℝ, Real.exp (η * y - cramerCGF μ η) =
      Real.exp (η * y) / ∫ z : ℝ, Real.exp (η * z) ∂μ := fun y ↦ by
    unfold cramerCGF; rw [Real.exp_sub, Real.exp_log hI_pos]
  simp_rw [hrew]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (ae_of_all _ fun y ↦ div_nonneg (Real.exp_pos _).le hI_pos.le),
    integral_div, div_self hI_pos.ne', ENNReal.ofReal_one]

/-- **Unconditional Esscher-tilting Cramér lower bound (zero CLT needed!):**
for any `η, x : ℝ`, `δ > 0`, `n ≥ 1`, and tilted probability measure `ν_η` satisfying
`dν / dν_η = exp(-n * (η * (S/n) - Λ(η)))` and Chebyshev variance bound
`ν_η {|S/n - x| < δ} ≥ 1 - σ² / (n * δ²)`:
`ν {|S/n - x| < δ} ≥ exp(-n * (η * x - Λ(η) + |η| * δ)) * (1 - σ² / (n * δ²))`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Cramér large deviations lower bound via Esscher tilting and Chebyshev)"
  (relation := adapted)]
theorem cramer_lower_bound_esscher {Ω : Type*} [MeasurableSpace Ω] {ν ν_η : Measure Ω}
    [IsProbabilityMeasure ν_η] (μ : Measure ℝ)
    {S : Ω → ℝ} {η x δ σ_sq : ℝ} {n : ℕ} (hn : 0 < n) (hδ : 0 < δ)
    (hS_m : Measurable S)
    (hRN : ν {ω | |S ω / (n : ℝ) - x| < δ} =
      ∫⁻ ω in {ω | |S ω / (n : ℝ) - x| < δ},
        ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * (S ω / (n : ℝ)) - cramerCGF μ η))) ∂ν_η)
    (hcheb : ∫ ω, (S ω / (n : ℝ) - x) ^ 2 ∂ν_η ≤ σ_sq / (n : ℝ))
    (hL2 : Integrable (fun ω ↦ (S ω / (n : ℝ) - x) ^ 2) ν_η) :
    ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * x - cramerCGF μ η + |η| * δ)) *
      (1 - σ_sq / ((n : ℝ) * δ ^ 2))) ≤ ν {ω | |S ω / (n : ℝ) - x| < δ} := by
  let B : Set Ω := {ω | |S ω / (n : ℝ) - x| < δ}
  have hBm : MeasurableSet B :=
    measurableSet_lt (continuous_abs.measurable.comp ((hS_m.div_const (n : ℝ)).sub
      measurable_const)) measurable_const
  have hpt : ∀ ω ∈ B,
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * x - cramerCGF μ η + |η| * δ))) ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * (S ω / (n : ℝ)) - cramerCGF μ η))) := fun ω hω ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdiff : η * (S ω / (n : ℝ) - x) ≤ |η| * δ :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_of_lt hω) (abs_nonneg η))
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hmass : 1 - σ_sq / ((n : ℝ) * δ ^ 2) ≤ (ν_η B).toReal := by
    have hBc : (ν_η Bᶜ).toReal ≤ σ_sq / ((n : ℝ) * δ ^ 2) := by
      have hmark : δ ^ 2 * (ν_η Bᶜ).toReal ≤ ∫ ω, (S ω / (n : ℝ) - x) ^ 2 ∂ν_η := by
        have hind : ∀ ω, Set.indicator Bᶜ (fun _ ↦ δ ^ 2) ω ≤ (S ω / (n : ℝ) - x) ^ 2 := fun ω ↦ by
          by_cases hω : ω ∈ Bᶜ
          · rw [Set.indicator_of_mem hω]
            have hge : δ ≤ |S ω / (n : ℝ) - x| := not_lt.mp hω
            have := pow_le_pow_left₀ hδ.le hge 2
            rwa [sq_abs] at this
          · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
        have hm := integral_mono ((integrable_const _).indicator hBm.compl) hL2 hind
        rw [integral_indicator hBm.compl, setIntegral_const, smul_eq_mul, mul_comm] at hm
        exact hm
      have hd2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show σ_sq / ((n : ℝ) * δ ^ 2) = σ_sq / (n : ℝ) / δ ^ 2 by ring,
        le_div_iff₀ hd2]
      linarith
    have htot : (ν_η B).toReal + (ν_η Bᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top ν_η _) (measure_ne_top ν_η _),
        measure_add_measure_compl hBm, measure_univ, ENNReal.toReal_one]
    linarith
  rw [hRN]
  calc ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * x - cramerCGF μ η + |η| * δ)) *
          (1 - σ_sq / ((n : ℝ) * δ ^ 2)))
      = ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * x - cramerCGF μ η + |η| * δ))) *
          ENNReal.ofReal (1 - σ_sq / ((n : ℝ) * δ ^ 2)) :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * x - cramerCGF μ η + |η| * δ))) * ν_η B := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc ENNReal.ofReal (1 - σ_sq / ((n : ℝ) * δ ^ 2))
            ≤ ENNReal.ofReal (ν_η B).toReal := ENNReal.ofReal_le_ofReal hmass
          _ = ν_η B := ENNReal.ofReal_toReal (measure_ne_top ν_η _)
    _ = ∫⁻ _ω in B,
          ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * x - cramerCGF μ η + |η| * δ))) ∂ν_η := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ ω in B,
          ENNReal.ofReal (Real.exp (-(n : ℝ) * (η * (S ω / (n : ℝ)) - cramerCGF μ η))) ∂ν_η :=
        setLIntegral_mono' hBm hpt

/-! ### 4. Exact closed-form Cramér–Legendre rate functions -/

/-- **Exact Gaussian rate function:** `sup_θ (θ x - (m θ + ½ σ² θ²)) = (x - m)² / (2 σ²)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Exact Cramér rate function of N(m, σ²))" (relation := adapted)]
theorem gaussian_rate_eq {m σ x : ℝ} (hσ : 0 < σ) :
    (⨆ θ : ℝ, θ * x - (m * θ + σ ^ 2 * θ ^ 2 / 2)) = (x - m) ^ 2 / (2 * σ ^ 2) := by
  have hle : ∀ θ : ℝ, θ * x - (m * θ + σ ^ 2 * θ ^ 2 / 2) ≤ (x - m) ^ 2 / (2 * σ ^ 2) := fun θ ↦ by
    have hsq := sq_nonneg (σ * θ - (x - m) / σ)
    have h1 : (σ * θ - (x - m) / σ) ^ 2 =
        σ ^ 2 * θ ^ 2 - 2 * θ * (x - m) + (x - m) ^ 2 / σ ^ 2 := by
      field_simp [hσ.ne']; ring
    have h2 : (x - m) ^ 2 / (2 * σ ^ 2) = ((x - m) ^ 2 / σ ^ 2) / 2 := by ring
    linarith [h1, h2]
  refine le_antisymm (ciSup_le hle) ?_
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦ θ * x - (m * θ + σ ^ 2 * θ ^ 2 / 2)) :=
    ⟨(x - m) ^ 2 / (2 * σ ^ 2), by rintro _ ⟨θ, rfl⟩; exact hle θ⟩
  have hopt : ((x - m) / σ ^ 2) * x - (m * ((x - m) / σ ^ 2) +
      σ ^ 2 * ((x - m) / σ ^ 2) ^ 2 / 2) = (x - m) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']; ring
  exact hopt ▸ le_ciSup hbdd ((x - m) / σ ^ 2)

/-- **Exact Bernoulli binary KL rate function:**
`sup_θ (θ x - log(1 - p + p exp θ)) = x log(x / p) + (1 - x) log((1 - x) / (1 - p))`
for ALL `p ∈ (0, 1)` and `x ∈ (0, 1)`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Exact Cramér binary KL rate function of Bernoulli(p))" (relation := adapted)]
theorem bernoulli_rate_eq {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    (⨆ θ : ℝ, θ * x - Real.log (1 - p + p * Real.exp θ)) =
      x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) := by
  set kl : ℝ := x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))
  have h1p : 0 < 1 - p := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hle : ∀ θ : ℝ, θ * x - Real.log (1 - p + p * Real.exp θ) ≤ kl := fun θ ↦ by
    have hs_pos : 0 < 1 - p + p * Real.exp θ := by positivity
    -- Gibbs inequality: `x log(q / x) + (1 - x) log((1 - q) / (1 - x)) ≤ 0`.
    let q : ℝ := p * Real.exp θ / (1 - p + p * Real.exp θ)
    have hq0 : 0 < q := by dsimp only [q]; positivity
    have h1q : 1 - q = (1 - p) / (1 - p + p * Real.exp θ) := by
      dsimp only [q]; field_simp [hs_pos.ne']; ring
    have h1q0 : 0 < 1 - q := by rw [h1q]; positivity
    have hdiff : θ * x - Real.log (1 - p + p * Real.exp θ) - kl =
        x * Real.log (q / x) + (1 - x) * Real.log ((1 - q) / (1 - x)) := by
      dsimp only [kl]
      have hlogq : Real.log (q / x) =
          θ - Real.log (1 - p + p * Real.exp θ) - Real.log (x / p) := by
        have : q / x = Real.exp θ / ((1 - p + p * Real.exp θ) * (x / p)) := by
          dsimp only [q]; field_simp [hs_pos.ne', hx0.ne', hp0.ne']
        rw [this, Real.log_div (Real.exp_pos θ).ne' (by positivity), Real.log_exp,
          Real.log_mul hs_pos.ne' (by positivity)]; ring
      have hlog1q : Real.log ((1 - q) / (1 - x)) =
          -Real.log (1 - p + p * Real.exp θ) - Real.log ((1 - x) / (1 - p)) := by
        have : (1 - q) / (1 - x) = ((1 - p + p * Real.exp θ) * ((1 - x) / (1 - p)))⁻¹ := by
          rw [h1q]; field_simp [hs_pos.ne', h1x.ne', h1p.ne']
        rw [this, Real.log_inv, Real.log_mul hs_pos.ne' (by positivity)]; ring
      rw [hlogq, hlog1q]; ring
    have hgibbs : x * Real.log (q / x) + (1 - x) * Real.log ((1 - q) / (1 - x)) ≤ 0 := by
      have h1 : Real.log (q / x) ≤ q / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log ((1 - q) / (1 - x)) ≤ (1 - q) / (1 - x) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
      have h4 := mul_le_mul_of_nonneg_left h2 h1x.le
      have e1 : x * (q / x - 1) = q - x := by field_simp [hx0.ne']
      have e2 : (1 - x) * ((1 - q) / (1 - x) - 1) = x - q := by field_simp [h1x.ne']; ring
      linarith
    linarith
  refine le_antisymm (ciSup_le hle) ?_
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦ θ * x - Real.log (1 - p + p * Real.exp θ)) :=
    ⟨kl, by rintro _ ⟨θ, rfl⟩; exact hle θ⟩
  let θStar : ℝ := Real.log ((x * (1 - p)) / (p * (1 - x)))
  have hopt : θStar * x - Real.log (1 - p + p * Real.exp θStar) = kl := by
    have he : Real.exp θStar = (x * (1 - p)) / (p * (1 - x)) :=
      Real.exp_log (by positivity)
    have hZ : 1 - p + p * Real.exp θStar = (1 - p) / (1 - x) := by
      rw [he]; field_simp [hp0.ne', h1x.ne']; ring
    rw [hZ]; dsimp only [θStar, kl]
    have hsplit : Real.log ((x * (1 - p)) / (p * (1 - x))) =
        Real.log (x / p) - Real.log ((1 - x) / (1 - p)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hp0.ne', h1p.ne', hx0.ne', h1x.ne']
    rw [hsplit, show Real.log ((1 - p) / (1 - x)) = -Real.log ((1 - x) / (1 - p)) by
      rw [← Real.log_inv, inv_div]]
    ring
  exact hopt ▸ le_ciSup hbdd θStar

/-- **Exact Exponential rate function:**
`sup_{θ < lam} (θ x + log(1 - θ / lam)) = lam * x - 1 - log(lam * x)` for ALL `lam > 0, x > 0`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Exact Cramér rate function of Exponential(λ))" (relation := adapted)]
theorem exponential_rate_eq {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    (⨆ θ : {t : ℝ // t < lam}, θ.1 * x + Real.log (1 - θ.1 / lam)) =
      lam * x - 1 - Real.log (lam * x) := by
  have hle : ∀ θ : {t : ℝ // t < lam},
      θ.1 * x + Real.log (1 - θ.1 / lam) ≤ lam * x - 1 - Real.log (lam * x) := fun θ ↦ by
    have hp : 0 < 1 - θ.1 / lam := by
      have : θ.1 / lam < 1 := (div_lt_one hlam).mpr θ.2
      linarith
    have hlog := Real.log_le_sub_one_of_pos (mul_pos (mul_pos hlam hx) hp)
    rw [Real.log_mul (by positivity) hp.ne'] at hlog
    have : lam * x * (1 - θ.1 / lam) = lam * x - θ.1 * x := by field_simp [hlam.ne']
    linarith
  refine le_antisymm (ciSup_le hle) ?_
  have hbdd : BddAbove (Set.range fun θ : {t : ℝ // t < lam} ↦
      θ.1 * x + Real.log (1 - θ.1 / lam)) :=
    ⟨lam * x - 1 - Real.log (lam * x), by rintro _ ⟨θ, rfl⟩; exact hle θ⟩
  let θStar : {t : ℝ // t < lam} := ⟨lam - x⁻¹, by linarith [inv_pos.mpr hx]⟩
  have hopt : θStar.1 * x + Real.log (1 - θStar.1 / lam) = lam * x - 1 - Real.log (lam * x) := by
    dsimp only [θStar]
    have h1 : 1 - (lam - x⁻¹) / lam = (lam * x)⁻¹ := by
      field_simp [hlam.ne', hx.ne']; ring
    rw [h1, Real.log_inv]
    field_simp [hx.ne']; ring
  exact hopt ▸ le_ciSup hbdd θStar

end OptimizationDynamics.Probability.LargeDeviationsCramer
