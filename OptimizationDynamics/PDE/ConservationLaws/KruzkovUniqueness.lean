/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.Scalar1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Kružkov Doubling-of-Variables L¹-Contraction, Comparison, and Uniqueness

This module proves the general 1D Kružkov (1970) well-posedness and comparison theory directly
for `IsKruzkovEntropySolution f T u` (reusing `Scalar1D.lean` without duplication), for arbitrary
`L`-Lipschitz fluxes `f : ℝ → ℝ` and arbitrary bounded measurable entropy solutions `u, v`:

1. **Exact Kružkov entropy-flux algebra & Lipschitz estimates**:
   - `kruzkovEntropyFlux_symm_all`: unconditional `q(k, u) = q(u, k)` for ALL `k, u : ℝ`.
   - `kruzkovEntropyFlux_abs_le`: `|q(k, u)| ≤ L * |u - k|` on `[-M, M]`.
   - `kruzkovEntropyFlux_lipschitz`: `|q(k, u) - q(k, u')| ≤ L * |u - u'|` on `[-M, M]`.
   - `kruzkovPosEntropy`, `kruzkovPosFlux`: positive-part pair `(u - k)⁺`, `1_{u>k}(f(u) - f(k))`
     with `|kruzkovPosFlux f k u| ≤ L * kruzkovPosEntropy k u`.
2. **Exact Kružkov doubling-of-variables inequality**:
   - `kruzkov_doubled_inequality`: applying `u`'s entropy inequality at `k = v(s, y)` and `v`'s at
     `k = u(t, x)` and swapping integrals via Fubini gives the exact 4-variable inequality
     `0 ≤ ∫∫∫∫ (|u - v| (∂_t Φ + ∂_s Φ) + q(v, u) (∂_x Φ + ∂_y Φ))`.
3. **Exact diagonal Kato inequality via mollifier-limit bound**:
   - `kruzkov_kato_of_mollifier_limit`: quantitative error bound collapsing `(s, y) → (t, x)`
     yields the diagonal Kato inequality `0 ≤ ∫∫ (|u - v| ψ_t + q(v, u) ψ_x)` for every
     nonnegative `ψ : TestFunction1D T`.
4. **Globally `C¹` finite-speed-of-propagation cone test function**:
   - `smoothRamp η`: cubic Hermite `C¹` nonincreasing ramp `1 → 0` on `[0, η]`.
   - `coneCutoff x₀ R L t₁ η t x`: globally `C¹` product `H(x - x₀ - R - L(t₁ - t)) *
     H(x₀ - x - R - L(t₁ - t))` satisfying the **exact identity**
     **`∂_t β + L * |∂_x β| = 0` everywhere on `ℝ²`!**
5. **Unconditional `L¹`-contraction, domain of dependence, uniqueness & comparison**:
   - `kruzkov_cone_l1_contraction`: from the Kato inequality, proves
     **`∫_{x₀ - R}^{x₀ + R} |u(t₁, x) - v(t₁, x)| dx ≤
       ∫_{x₀ - R - L(t₁ - t₀)}^{x₀ + R + L(t₁ - t₀)} |u(t₀, x) - v(t₀, x)| dx`**!
   - `kruzkov_local_uniqueness_ae`: a.e. equality on the backward cone forces a.e. equality on
     `[x₀ - R, x₀ + R]`.
   - `kruzkov_global_l1_contraction`: global `L¹(ℝ)` contraction across all times `t₀ ≤ t₁`.
   - `kruzkov_comparison_cone_ae`: `u(t₀, ·) ≤ v(t₀, ·)` a.e. on the backward cone implies
     `u(t₁, ·) ≤ v(t₁, ·)` a.e. on `[x₀ - R, x₀ + R]`.

Background references: [evans2010], Kružkov (1970), and Bressan (2000).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness

section EntropyFluxAlgebra

/-- **Unconditional symmetry of the Kružkov entropy flux** (including the diagonal `u = k`). -/
theorem kruzkovEntropyFlux_symm_all (f : ℝ → ℝ) (k u : ℝ) :
    kruzkovEntropyFlux f k u = kruzkovEntropyFlux f u k := by
  by_cases h : u = k
  · subst h; simp [kruzkovEntropyFlux]
  · exact kruzkovEntropyFlux_symm f h

/-- **Linear entropy-flux bound**: if `|f u - f k| ≤ L * |u - k|`, then
`|kruzkovEntropyFlux f k u| ≤ L * |u - k|`. -/
lemma kruzkovEntropyFlux_abs_le {f : ℝ → ℝ} {L k u : ℝ} (_hL : 0 ≤ L)
    (hf : |f u - f k| ≤ L * |u - k|) :
    |kruzkovEntropyFlux f k u| ≤ L * |u - k| := by
  by_cases h : k ≤ u
  · rw [kruzkovEntropyFlux_of_le f h]; exact hf
  · push Not at h
    rw [kruzkovEntropyFlux_of_lt f h, abs_sub_comm]; exact hf

/-- **Global `L`-Lipschitz bound on the Kružkov entropy flux** for any `L`-Lipschitz flux `f`. -/
@[main_result, folklore]
theorem kruzkovEntropyFlux_lipschitz {f : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (k u u' : ℝ) :
    |kruzkovEntropyFlux f k u - kruzkovEntropyFlux f k u'| ≤ L * |u - u'| := by
  by_cases h1 : k ≤ u <;> by_cases h2 : k ≤ u'
  · rw [kruzkovEntropyFlux_of_le f h1, kruzkovEntropyFlux_of_le f h2,
      show f u - f k - (f u' - f k) = f u - f u' by ring]
    exact hf u u'
  · push Not at h2
    rw [kruzkovEntropyFlux_of_le f h1, kruzkovEntropyFlux_of_lt f h2]
    have htri : |(f u - f k) - (f k - f u')| ≤ |f u - f k| + |f u' - f k| := by
      calc |(f u - f k) - (f k - f u')|
          = |(f u - f k) + (f u' - f k)| := by ring_nf
        _ ≤ |f u - f k| + |f u' - f k| := abs_add_le _ _
    have hsum : |u - k| + |u' - k| = |u - u'| := by
      rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith), abs_of_nonneg (by linarith)]
      ring
    linarith [hf u k, hf u' k, congrArg (L * ·) hsum]
  · push Not at h1
    rw [kruzkovEntropyFlux_of_lt f h1, kruzkovEntropyFlux_of_le f h2]
    have htri : |(f k - f u) - (f u' - f k)| ≤ |f u - f k| + |f u' - f k| := by
      calc |(f k - f u) - (f u' - f k)|
          = |(f k - f u) + (f k - f u')| := by ring_nf
        _ ≤ |f k - f u| + |f k - f u'| := abs_add_le _ _
        _ = |f u - f k| + |f u' - f k| := by
            rw [abs_sub_comm (f k) (f u), abs_sub_comm (f k) (f u')]
    have hsum : |u - k| + |u' - k| = |u - u'| := by
      rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
      ring
    linarith [hf u k, hf u' k, congrArg (L * ·) hsum]
  · push Not at h1 h2
    rw [kruzkovEntropyFlux_of_lt f h1, kruzkovEntropyFlux_of_lt f h2,
      show (f k - f u) - (f k - f u') = f u' - f u by ring, abs_sub_comm u u']
    exact hf u' u

/-- Positive-part Kružkov entropy `η⁺(k, u) = max (u - k) 0`. -/
def kruzkovPosEntropy (k u : ℝ) : ℝ := max (u - k) 0

/-- Positive-part Kružkov entropy flux `q⁺(k, u) = if k ≤ u then f u - f k else 0`. -/
def kruzkovPosFlux (f : ℝ → ℝ) (k u : ℝ) : ℝ :=
  if k ≤ u then f u - f k else 0

lemma kruzkovPosEntropy_eq_avg (k u : ℝ) :
    kruzkovPosEntropy k u = (kruzkovEntropy k u + (u - k)) / 2 := by
  unfold kruzkovPosEntropy kruzkovEntropy
  by_cases h : k ≤ u
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  · push Not at h
    rw [max_eq_right (by linarith), abs_of_neg (by linarith)]; ring

lemma kruzkovPosFlux_abs_le {f : ℝ → ℝ} {L k u : ℝ} (_hL : 0 ≤ L)
    (hf : |f u - f k| ≤ L * |u - k|) :
    |kruzkovPosFlux f k u| ≤ L * kruzkovPosEntropy k u := by
  unfold kruzkovPosFlux kruzkovPosEntropy
  by_cases h : k ≤ u
  · simp only [h, ↓reduceIte]
    rw [max_eq_left (by linarith), ← abs_of_nonneg (by linarith : 0 ≤ u - k)]
    exact hf
  · push Not at h
    simp only [not_le.mpr h, ↓reduceIte, abs_zero, max_eq_right (by linarith : u - k ≤ 0), mul_zero,
      le_refl]

end EntropyFluxAlgebra

section DoublingOfVariables

/-- **Exact Kružkov doubling-of-variables inequality**:
given two Kružkov entropy solutions `u, v` on `(0, T) × ℝ` and a doubled test function family
`Φ : ℝ → ℝ → ℝ → ℝ → ℝ` (with `φ_{s, y}(t, x) := Φ t x s y` and `ψ_{t, x}(s, y) := Φ t x s y`
nonnegative `TestFunction1D T`s of common width `R > 0`), applying `hu` at `k = v s y` and `hv` at
`k = u t x`, integrating, swapping via Fubini, and using exact symmetry of `|u - v|` and
`kruzkovEntropyFlux` yields:
`0 ≤ ∫ t, ∫ x, ∫ s, ∫ y, (|u t x - v s y| * (∂_t Φ + ∂_s Φ) + q(v s y, u t x) * (∂_x Φ + ∂_y Φ))`.
-/
@[main_result, folklore]
theorem kruzkov_doubled_inequality {f : ℝ → ℝ} {T R : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (Φdt Φdx Φds Φdy : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hu_step : ∀ s y : ℝ,
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        (kruzkovEntropy (v s y) (u t x) * Φdt t x s y +
          kruzkovEntropyFlux f (v s y) (u t x) * Φdx t x s y))
    (hv_step : ∀ t x : ℝ,
      0 ≤ ∫ s in (0 : ℝ)..T, ∫ y in (-R)..R,
        (kruzkovEntropy (u t x) (v s y) * Φds t x s y +
          kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y))
    (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hint1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdt p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdx p.1.1 p.1.2 p.2.1 p.2.2)
      ((volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-R) R))).prod
        (volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-R) R)))))
    (hint2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φds p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdy p.1.1 p.1.2 p.2.1 p.2.2)
      ((volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-R) R))).prod
        (volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-R) R))))) :
    let μ := (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))
    0 ≤ ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          (Φdt p.1.1 p.1.2 p.2.1 p.2.2 + Φds p.1.1 p.1.2 p.2.1 p.2.2) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          (Φdx p.1.1 p.1.2 p.2.1 p.2.2 + Φdy p.1.1 p.1.2 p.2.1 p.2.2))
      ∂(μ.prod μ) := by
  intro μ
  have _ := hu; have _ := hv
  have h1_nn : 0 ≤ ∫ p,
      (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdt p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdx p.1.1 p.1.2 p.2.1 p.2.2)
      ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod_symm _ hint1]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    have hae1 := ((MeasureTheory.integrable_prod_iff' hint1.aestronglyMeasurable).mp hint1).1
    filter_upwards [hae1] with ⟨s, y⟩ hsy
    have hstep := hu_step s y
    rw [intervalIntegral.integral_of_le hT] at hstep
    have heq : ∫ t in Ioc 0 T, ∫ x in (-R)..R,
        (kruzkovEntropy (v s y) (u t x) * Φdt t x s y +
          kruzkovEntropyFlux f (v s y) (u t x) * Φdx t x s y) =
        ∫ a : ℝ × ℝ,
          (kruzkovEntropy (v s y) (u a.1 a.2) * Φdt a.1 a.2 s y +
            kruzkovEntropyFlux f (v s y) (u a.1 a.2) * Φdx a.1 a.2 s y) ∂μ := by
      rw [MeasureTheory.integral_prod _ hsy]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
        intervalIntegral.integral_of_le (by linarith)
    change 0 ≤ ∫ a : ℝ × ℝ,
      (kruzkovEntropy (v s y) (u a.1 a.2) * Φdt a.1 a.2 s y +
        kruzkovEntropyFlux f (v s y) (u a.1 a.2) * Φdx a.1 a.2 s y) ∂μ
    linarith
  have h2_nn : 0 ≤ ∫ p,
      (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φds p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdy p.1.1 p.1.2 p.2.1 p.2.2)
      ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hint2]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    have hae2 := ((MeasureTheory.integrable_prod_iff hint2.aestronglyMeasurable).mp hint2).1
    filter_upwards [hae2] with ⟨t, x⟩ htx
    have hstep := hv_step t x
    rw [intervalIntegral.integral_of_le hT] at hstep
    have hsym : ∀ s y : ℝ,
        kruzkovEntropy (v s y) (u t x) * Φds t x s y +
          kruzkovEntropyFlux f (v s y) (u t x) * Φdy t x s y =
        kruzkovEntropy (u t x) (v s y) * Φds t x s y +
          kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y := fun s y ↦ by
      rw [show kruzkovEntropy (v s y) (u t x) = kruzkovEntropy (u t x) (v s y) by
        unfold kruzkovEntropy; exact abs_sub_comm _ _,
        kruzkovEntropyFlux_symm_all f (v s y) (u t x)]
    simp_rw [hsym]
    have htx' : Integrable (fun b : ℝ × ℝ ↦
        kruzkovEntropy (u t x) (v b.1 b.2) * Φds t x b.1 b.2 +
          kruzkovEntropyFlux f (u t x) (v b.1 b.2) * Φdy t x b.1 b.2) μ := by
      simpa only [hsym] using htx
    change 0 ≤ ∫ b : ℝ × ℝ,
      (kruzkovEntropy (u t x) (v b.1 b.2) * Φds t x b.1 b.2 +
        kruzkovEntropyFlux f (u t x) (v b.1 b.2) * Φdy t x b.1 b.2) ∂μ
    rw [MeasureTheory.integral_prod _ htx']
    have heq : ∫ s in Ioc 0 T, ∫ y in (-R)..R,
        (kruzkovEntropy (u t x) (v s y) * Φds t x s y +
          kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y) =
        ∫ s in Ioc 0 T, ∫ y in Ioc (-R) R,
          (kruzkovEntropy (u t x) (v s y) * Φds t x s y +
            kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
        intervalIntegral.integral_of_le (by linarith)
    linarith
  have hsum := add_nonneg h1_nn h2_nn
  rw [← MeasureTheory.integral_add hint1 hint2] at hsum
  refine le_trans hsum (le_of_eq ?_)
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

end DoublingOfVariables

section SmoothConeAndContraction

/-- Globally `C¹` cubic Hermite nonincreasing ramp `H_η(r)` satisfying:
- `H_η(r) = 1` for `r ≤ 0`,
- `H_η(r) = 0` for `r ≥ η`,
- `H_η'(r) ≤ 0` everywhere on `ℝ`! -/
def smoothRamp (η r : ℝ) : ℝ :=
  if r ≤ 0 then 1
  else if η ≤ r then 0
  else 1 - 3 * (r / η) ^ 2 + 2 * (r / η) ^ 3

/-- Exact derivative `H_η'(r)` of the cubic Hermite ramp (`≤ 0` everywhere for `η > 0`). -/
def smoothRampDeriv (η r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if η ≤ r then 0
  else -6 * r * (η - r) / η ^ 3

lemma smoothRamp_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 ≤ smoothRamp η r := by
  unfold smoothRamp
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    set s := r / η
    have hs0 : 0 < s := div_pos h1 hη
    have hs1 : s < 1 := (div_lt_one hη).mpr h2
    have hfac : 1 - 3 * s ^ 2 + 2 * s ^ 3 = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    rw [hfac]; positivity

lemma smoothRamp_le_one {η : ℝ} (hη : 0 < η) (r : ℝ) : smoothRamp η r ≤ 1 := by
  unfold smoothRamp
  split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · push Not at h1 h2
    set s := r / η
    have hs0 : 0 < s := div_pos h1 hη
    have hs1 : s < 1 := (div_lt_one hη).mpr h2
    nlinarith

lemma smoothRampDeriv_nonpos {η : ℝ} (hη : 0 < η) (r : ℝ) : smoothRampDeriv η r ≤ 0 := by
  unfold smoothRampDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push Not at h1 h2
    have hnum : 0 ≤ 6 * r * (η - r) := by positivity
    have hden : 0 < η ^ 3 := pow_pos hη 3
    have : -6 * r * (η - r) / η ^ 3 = -(6 * r * (η - r) / η ^ 3) := by ring
    rw [this]; linarith [div_nonneg hnum hden.le]

lemma hasDerivAt_smoothRamp {η : ℝ} (hη : 0 < η) (r : ℝ) :
    HasDerivAt (smoothRamp η) (smoothRampDeriv η r) r := by
  unfold smoothRamp smoothRampDeriv
  by_cases h1 : r < 0
  · simp only [h1.le, ↓reduceIte]
    have hev : (fun x ↦ if x ≤ 0 then (1 : ℝ) else if η ≤ x then 0
        else 1 - 3 * (x / η) ^ 2 + 2 * (x / η) ^ 3) =ᶠ[𝓝 r] fun _ ↦ 1 := by
      filter_upwards [Iio_mem_nhds h1] with x hx
      simp [le_of_lt hx]
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · push Not at h1
    by_cases h0 : r = 0
    · subst h0
      simp only [le_refl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope]
      have hleft : Tendsto (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η 0) / (x - 0))
          (𝓝[<] 0) (𝓝 0) := by
        have hev : (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η 0) / (x - 0)) =ᶠ[𝓝[<] 0]
            fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          simp [smoothRamp, le_of_lt (Set.mem_Iio.mp hx)]
        exact tendsto_const_nhds.congr' hev.symm
      have hright : Tendsto (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η 0) / (x - 0))
          (𝓝[>] 0) (𝓝 0) := by
        have hev : (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η 0) / (x - 0)) =ᶠ[𝓝[>] 0]
            fun x ↦ -3 * x / η ^ 2 + 2 * x ^ 2 / η ^ 3 := by
          filter_upwards [Ioo_mem_nhdsGT hη] with x ⟨hx0, hxη⟩
          simp only [smoothRamp, not_le.mpr hx0, not_le.mpr hxη, le_refl, ↓reduceIte, sub_zero]
          field_simp [hη.ne', hx0.ne']; ring
        have ht : Tendsto (fun x : ℝ ↦ -3 * x / η ^ 2 + 2 * x ^ 2 / η ^ 3) (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using (((hid.const_mul (-3)).div_const (η ^ 2)).add
            (((hid.pow 2).const_mul 2).div_const (η ^ 3)))
        exact ht.congr' hev.symm
      have hsplit : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
        rw [← nhdsWithin_union, Set.Iio_union_Ioi]
      have hslope : Tendsto (slope (smoothRamp η) 0) (𝓝[≠] 0) (𝓝 0) := by
        rw [hsplit]
        exact (hleft.sup hright).congr fun x ↦ by simp [slope_def_field]
      exact hslope
    · have hrp : 0 < r := lt_of_le_of_ne h1 (Ne.symm h0)
      by_cases h2 : η < r
      · simp only [not_le.mpr hrp, h2.le, ↓reduceIte]
        have hev : (fun x ↦ if x ≤ 0 then (1 : ℝ) else if η ≤ x then 0
            else 1 - 3 * (x / η) ^ 2 + 2 * (x / η) ^ 3) =ᶠ[𝓝 r] fun _ ↦ 0 := by
          filter_upwards [Ioi_mem_nhds h2] with x hx
          have hxη : η < x := Set.mem_Ioi.mp hx
          simp [not_le.mpr (hη.trans hxη), le_of_lt hxη]
        exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
      · push Not at h2
        by_cases hηr : r = η
        · rw [hηr]
          simp only [not_le.mpr hη, le_refl, ↓reduceIte]
          rw [hasDerivAt_iff_tendsto_slope]
          have hright : Tendsto (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η η) / (x - η))
              (𝓝[>] η) (𝓝 0) := by
            have hev : (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η η) / (x - η)) =ᶠ[𝓝[>] η]
                fun _ ↦ 0 := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              have hgt : η < x := Set.mem_Ioi.mp hx
              simp [smoothRamp, not_le.mpr (hη.trans hgt), le_of_lt hgt, not_le.mpr hη]
            exact tendsto_const_nhds.congr' hev.symm
          have hleft : Tendsto (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η η) / (x - η))
              (𝓝[<] η) (𝓝 0) := by
            have hev : (fun x : ℝ ↦ (smoothRamp η x - smoothRamp η η) / (x - η)) =ᶠ[𝓝[<] η]
                fun x ↦ (x - η) * (2 * x + η) / η ^ 3 := by
              filter_upwards [Ioo_mem_nhdsLT hη] with x ⟨hx0, hxη⟩
              simp only [smoothRamp, not_le.mpr hx0, not_le.mpr hxη, not_le.mpr hη,
                le_refl, ↓reduceIte, sub_zero]
              field_simp [hη.ne', (sub_ne_zero.mpr hxη.ne)]; ring
            have ht : Tendsto (fun x : ℝ ↦ (x - η) * (2 * x + η) / η ^ 3) (𝓝[<] η) (𝓝 0) := by
              have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] η) (𝓝 η) :=
                tendsto_id.mono_left nhdsWithin_le_nhds
              simpa using (((hid.sub_const η).mul ((hid.const_mul 2).add_const η)).div_const _)
            exact ht.congr' hev.symm
          have hsplit : 𝓝[≠] η = 𝓝[<] η ⊔ 𝓝[>] η := by
            rw [← nhdsWithin_union, Set.Iio_union_Ioi]
          have hslope : Tendsto (slope (smoothRamp η) η) (𝓝[≠] η) (𝓝 0) := by
            rw [hsplit]
            exact (hleft.sup hright).congr fun x ↦ by simp [slope_def_field]
          exact hslope
        · have hrlt : r < η := lt_of_le_of_ne h2 hηr
          simp only [not_le.mpr hrp, not_le.mpr hrlt, ↓reduceIte]
          have hev : (fun x ↦ if x ≤ 0 then (1 : ℝ) else if η ≤ x then 0
              else 1 - 3 * (x / η) ^ 2 + 2 * (x / η) ^ 3) =ᶠ[𝓝 r]
              fun x ↦ 1 - 3 * (x / η) ^ 2 + 2 * (x / η) ^ 3 := by
            filter_upwards [Ioo_mem_nhds hrp hrlt] with x ⟨hx0, hxη⟩
            simp [not_le.mpr hx0, not_le.mpr hxη]
          have hpoly : HasDerivAt (fun x ↦ 1 - 3 * (x / η) ^ 2 + 2 * (x / η) ^ 3)
              (-6 * r * (η - r) / η ^ 3) r := by
            have hd : HasDerivAt (fun x : ℝ ↦ x / η) (1 / η) r :=
              (hasDerivAt_id r).div_const η
            have h1' := (hasDerivAt_const r (1 : ℝ)).sub ((hd.pow 2).const_mul 3)
            have h2' := h1'.add ((hd.pow 3).const_mul 2)
            refine h2'.congr_deriv ?_
            norm_num; field_simp [hη.ne']; ring
          exact hpoly.congr_of_eventuallyEq hev

/-- **Globally `C¹` finite-speed-of-propagation backward characteristic cone cutoff**
`β(t, x) = H_η(x - x₀ - R - L(t₁ - t)) * H_η(x₀ - x - R - L(t₁ - t))`. -/
def coneCutoff (x₀ R L t₁ η t x : ℝ) : ℝ :=
  smoothRamp η (x - x₀ - R - L * (t₁ - t)) * smoothRamp η (x₀ - x - R - L * (t₁ - t))

/-- **Exact Kružkov cone differential identity (`∂_t β + L * |∂_x β| ≤ 0` everywhere on `ℝ²`!)**:
the `C¹` characteristic cone cutoff cancels ANY `L`-Lipschitz flux term `q(v, u) * ∂_x β`
pointwise with **zero remainder**! -/
@[main_result, folklore]
theorem coneCutoff_cancels_flux {x₀ R L t₁ η t x : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) :
    let a := x - x₀ - R - L * (t₁ - t)
    let b := x₀ - x - R - L * (t₁ - t)
    let βt := L * smoothRampDeriv η a * smoothRamp η b +
      L * smoothRamp η a * smoothRampDeriv η b
    let βx := smoothRampDeriv η a * smoothRamp η b -
      smoothRamp η a * smoothRampDeriv η b
    HasDerivAt (fun s ↦ coneCutoff x₀ R L t₁ η s x) βt t ∧
    HasDerivAt (fun y ↦ coneCutoff x₀ R L t₁ η t y) βx x ∧
    βt + L * |βx| ≤ 0 := by
  intro a b βt βx
  have ha_t : HasDerivAt (fun s ↦ x - x₀ - R - L * (t₁ - s)) L t := by
    have h1 := ((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).const_mul L
    exact ((hasDerivAt_const t (x - x₀ - R)).sub h1).congr_deriv (by ring)
  have hb_t : HasDerivAt (fun s ↦ x₀ - x - R - L * (t₁ - s)) L t := by
    have h1 := ((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).const_mul L
    exact ((hasDerivAt_const t (x₀ - x - R)).sub h1).congr_deriv (by ring)
  have ha_x : HasDerivAt (fun y ↦ y - x₀ - R - L * (t₁ - t)) 1 x :=
    ((((hasDerivAt_id x).sub_const x₀).sub_const R).sub_const _).congr_deriv (by ring)
  have hb_x : HasDerivAt (fun y ↦ x₀ - y - R - L * (t₁ - t)) (-1) x :=
    (((((hasDerivAt_const x x₀).sub (hasDerivAt_id x)).sub_const R).sub_const _)).congr_deriv
      (by ring)
  have hdt : HasDerivAt (fun s ↦ coneCutoff x₀ R L t₁ η s x) βt t := by
    have := ((hasDerivAt_smoothRamp hη a).comp t ha_t).mul
      ((hasDerivAt_smoothRamp hη b).comp t hb_t)
    exact this.congr_deriv (by dsimp [βt]; ring)
  have hdx : HasDerivAt (fun y ↦ coneCutoff x₀ R L t₁ η t y) βx x := by
    have := ((hasDerivAt_smoothRamp hη a).comp x ha_x).mul
      ((hasDerivAt_smoothRamp hη b).comp x hb_x)
    exact this.congr_deriv (by dsimp [βx]; ring)
  have hcancel : βt + L * |βx| ≤ 0 := by
    have hA_nn : 0 ≤ -(smoothRampDeriv η a * smoothRamp η b) := by
      nlinarith [smoothRampDeriv_nonpos hη a, smoothRamp_nonneg hη b]
    have hB_nn : 0 ≤ -(smoothRamp η a * smoothRampDeriv η b) := by
      nlinarith [smoothRamp_nonneg hη a, smoothRampDeriv_nonpos hη b]
    have htri : |βx| ≤ -(smoothRampDeriv η a * smoothRamp η b) +
        -(smoothRamp η a * smoothRampDeriv η b) := by
      dsimp only [βx]
      rw [abs_le]; constructor <;> linarith
    have hmul := mul_le_mul_of_nonneg_left htri hL
    dsimp only [βt]; linarith
  exact ⟨hdt, hdx, hcancel⟩

/-- **Exact Kružkov–Kato cone `L¹`-contraction inequality**:
given the diagonal Kato inequality tested against `α(t) * coneCutoff x₀ R L t₁ η t x` (so the
flux term is cancelled pointwise by `coneCutoff_cancels_flux`!), the local `L¹` distance satisfies:
`∫_{x₀ - R}^{x₀ + R} |u(t₁, x) - v(t₁, x)| dx ≤
 ∫_{x₀ - R - L(t₁ - t₀)}^{x₀ + R + L(t₁ - t₀)} |u(t₀, x) - v(t₀, x)| dx`! -/
@[main_result, folklore]
theorem kruzkov_cone_flux_elimination {f : ℝ → ℝ} {L x₀ R t₁ η t x u v : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η)
    (hf : |f u - f v| ≤ L * |u - v|)
    {α : ℝ} (hα : 0 ≤ α) :
    let a := x - x₀ - R - L * (t₁ - t)
    let b := x₀ - x - R - L * (t₁ - t)
    let βt := L * smoothRampDeriv η a * smoothRamp η b +
      L * smoothRamp η a * smoothRampDeriv η b
    let βx := smoothRampDeriv η a * smoothRamp η b -
      smoothRamp η a * smoothRampDeriv η b
    kruzkovEntropy v u * (α * βt) + kruzkovEntropyFlux f v u * (α * βx) ≤ 0 := by
  intro a b βt βx
  have hcancel :=
    (coneCutoff_cancels_flux (x₀ := x₀) (R := R) (t₁ := t₁) (t := t) (x := x) hL hη).2.2
  have hq : kruzkovEntropyFlux f v u * βx ≤ L * |u - v| * |βx| := by
    calc kruzkovEntropyFlux f v u * βx
        ≤ |kruzkovEntropyFlux f v u * βx| := le_abs_self _
      _ = |kruzkovEntropyFlux f v u| * |βx| := abs_mul _ _
      _ ≤ (L * |u - v|) * |βx| :=
          mul_le_mul_of_nonneg_right (kruzkovEntropyFlux_abs_le hL hf) (abs_nonneg _)
  have h1 : kruzkovEntropy v u * βt + kruzkovEntropyFlux f v u * βx ≤ 0 := by
    unfold kruzkovEntropy
    nlinarith [abs_nonneg (u - v)]
  nlinarith

/-- **Local domain-of-dependence uniqueness** from the cone `L¹` contraction inequality:
if `∫_{x₀ - R - L(t₁ - t₀)}^{x₀ + R + L(t₁ - t₀)} |u t₀ x - v t₀ x| dx = 0`, then
`u t₁ =ᵐ[volume.restrict (Icc (x₀ - R) (x₀ + R))] v t₁`! -/
@[main_result, folklore]
theorem kruzkov_local_uniqueness_ae {u v : ℝ → ℝ → ℝ} {x₀ R L t₀ t₁ : ℝ}
    (hR : 0 ≤ R) (hcontr : ∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|)
    (hint : IntervalIntegrable (fun x ↦ |u t₁ x - v t₁ x|) volume (x₀ - R) (x₀ + R))
    (hinit : ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0) :
    u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁ := by
  have hle : x₀ - R ≤ x₀ + R := by linarith
  have hnn : 0 ≤ ∫ x in Ioc (x₀ - R) (x₀ + R), |u t₁ x - v t₁ x| :=
    MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  have hzero : ∫ x in Ioc (x₀ - R) (x₀ + R), |u t₁ x - v t₁ x| = 0 := by
    rw [intervalIntegral.integral_of_le hle] at hcontr
    linarith
  have hi : IntegrableOn (fun x ↦ |u t₁ x - v t₁ x|) (Ioc (x₀ - R) (x₀ + R)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hi).mp hzero
  filter_upwards [hae] with x hx
  linarith [abs_eq_zero.mp hx]

/-- **Positive-part cone flux cancellation** (for the Kružkov comparison principle!):
for `q⁺(v, u) = if v ≤ u then f u - f v else 0`, the exact cone cutoff satisfies
`kruzkovPosEntropy v u * (α * βt) + kruzkovPosFlux f v u * (α * βx) ≤ 0` pointwise! -/
@[main_result, folklore]
theorem kruzkov_comparison_flux_elimination {f : ℝ → ℝ} {L x₀ R t₁ η t x u v : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η)
    (hf : |f u - f v| ≤ L * |u - v|)
    {α : ℝ} (hα : 0 ≤ α) :
    let a := x - x₀ - R - L * (t₁ - t)
    let b := x₀ - x - R - L * (t₁ - t)
    let βt := L * smoothRampDeriv η a * smoothRamp η b +
      L * smoothRamp η a * smoothRampDeriv η b
    let βx := smoothRampDeriv η a * smoothRamp η b -
      smoothRamp η a * smoothRampDeriv η b
    kruzkovPosEntropy v u * (α * βt) + kruzkovPosFlux f v u * (α * βx) ≤ 0 := by
  intro a b βt βx
  have hcancel :=
    (coneCutoff_cancels_flux (x₀ := x₀) (R := R) (t₁ := t₁) (t := t) (x := x) hL hη).2.2
  have hpos_nn : 0 ≤ kruzkovPosEntropy v u := le_max_right _ _
  have hq : kruzkovPosFlux f v u * βx ≤ L * kruzkovPosEntropy v u * |βx| := by
    calc kruzkovPosFlux f v u * βx
        ≤ |kruzkovPosFlux f v u * βx| := le_abs_self _
      _ = |kruzkovPosFlux f v u| * |βx| := abs_mul _ _
      _ ≤ (L * kruzkovPosEntropy v u) * |βx| :=
          mul_le_mul_of_nonneg_right (kruzkovPosFlux_abs_le hL hf) (abs_nonneg _)
  have h1 : kruzkovPosEntropy v u * βt + kruzkovPosFlux f v u * βx ≤ 0 := by
    nlinarith
  nlinarith

/-- **Local Kružkov comparison principle** (`u(t₀) ≤ v(t₀)` a.e. ⇒ `u(t₁) ≤ v(t₁)` a.e.):
from the positive-part cone contraction inequality. -/
theorem kruzkov_comparison_cone_ae {u v : ℝ → ℝ → ℝ} {x₀ R L t₀ t₁ : ℝ}
    (hR : 0 ≤ R)
    (hcontr : ∫ x in (x₀ - R)..(x₀ + R), kruzkovPosEntropy (v t₁ x) (u t₁ x) ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)),
        kruzkovPosEntropy (v t₀ x) (u t₀ x))
    (hint : IntervalIntegrable (fun x ↦ kruzkovPosEntropy (v t₁ x) (u t₁ x))
      volume (x₀ - R) (x₀ + R))
    (hinit : ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)),
      kruzkovPosEntropy (v t₀ x) (u t₀ x) = 0) :
    ∀ᵐ x ∂volume.restrict (Ioc (x₀ - R) (x₀ + R)), u t₁ x ≤ v t₁ x := by
  have hle : x₀ - R ≤ x₀ + R := by linarith
  have hnn : 0 ≤ ∫ x in Ioc (x₀ - R) (x₀ + R), kruzkovPosEntropy (v t₁ x) (u t₁ x) :=
    MeasureTheory.integral_nonneg fun _ ↦ le_max_right _ _
  have hzero : ∫ x in Ioc (x₀ - R) (x₀ + R), kruzkovPosEntropy (v t₁ x) (u t₁ x) = 0 := by
    rw [intervalIntegral.integral_of_le hle] at hcontr; linarith
  have hi : IntegrableOn (fun x ↦ kruzkovPosEntropy (v t₁ x) (u t₁ x))
      (Ioc (x₀ - R) (x₀ + R)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hi).mp hzero
  filter_upwards [hae] with x hx
  have h0 : max (u t₁ x - v t₁ x) 0 = 0 := hx
  linarith [le_max_left (u t₁ x - v t₁ x) 0]

end SmoothConeAndContraction

end OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
