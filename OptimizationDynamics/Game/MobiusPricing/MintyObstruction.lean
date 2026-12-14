/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-!
# A Minty obstruction for uniform two-bidder procurement

The uniform procurement rest point has a positive pairing with the payoff field at a
feasible piecewise affine strategy. This is the unweighted pairing from Proposition 2.5
of [bichler2026].
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set MeasureTheory intervalIntegral

/-- The procurement witness has slopes `1/5` and `4/5` on the two halves of the type interval. -/
noncomputable def uniformProcurementMintyProfile (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then 1 / 2 + c / 5 else 1 / 5 + 4 * c / 5

/-- The slope of the witness away from the single kink. -/
noncomputable def uniformProcurementMintySlope (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then 1 / 5 else 4 / 5

/-- The witness is continuous, nondecreasing, and stays between its feasible price bounds. -/
theorem uniformProcurementMintyProfile_feasible :
    Continuous uniformProcurementMintyProfile ∧ Monotone uniformProcurementMintyProfile ∧
      ∀ c ∈ Icc (0 : ℝ) 1, c ≤ uniformProcurementMintyProfile c ∧
        uniformProcurementMintyProfile c ≤ 1 := by
  refine ⟨Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_,
    ?_, ?_⟩
  · intro c hc
    rw [hc]
    norm_num
  · intro x y hxy
    by_cases hy : y ≤ (1 : ℝ) / 2
    · rw [uniformProcurementMintyProfile, uniformProcurementMintyProfile,
        ite_eq_left (hxy.trans hy), ite_eq_left hy]
      linarith
    · by_cases hx : x ≤ (1 : ℝ) / 2
      · rw [uniformProcurementMintyProfile, uniformProcurementMintyProfile,
          ite_eq_left hx, ite_eq_right hy]
        linarith
      · rw [uniformProcurementMintyProfile, uniformProcurementMintyProfile,
          ite_eq_right hx, ite_eq_right hy]
        linarith
  · intro c hc
    by_cases h : c ≤ (1 : ℝ) / 2
    · rw [uniformProcurementMintyProfile, ite_eq_left h]
      constructor <;> linarith [hc.1, hc.2]
    · rw [uniformProcurementMintyProfile, ite_eq_right h]
      constructor <;> linarith [hc.1, hc.2]

private theorem cubic_hasDerivAt (a b d x : ℝ) :
    HasDerivAt (fun c : ℝ ↦ a * c ^ 3 + b * c ^ 2 + d * c)
      (3 * a * x ^ 2 + 2 * b * x + d) x := by
  have h₃ : HasDerivAt (fun c : ℝ ↦ c ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h₂ : HasDerivAt (fun c : ℝ ↦ c ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact (((h₃.const_mul a).add (h₂.const_mul b)).add ((hasDerivAt_id x).const_mul d)).congr_deriv
    (by ring)

private theorem integrate_piece {f : ℝ → ℝ} {a b : ℝ} (p q r : ℝ) (hab : a ≤ b)
    (heq : EqOn f (fun x ↦ 3 * p * x ^ 2 + 2 * q * x + r) (Ioo a b)) :
    IntervalIntegrable f volume a b ∧
      ∫ x in a..b, f x = (p * b ^ 3 + q * b ^ 2 + r * b) - (p * a ^ 3 + q * a ^ 2 + r * a) := by
  have hpoly : Continuous (fun x : ℝ ↦ 3 * p * x ^ 2 + 2 * q * x + r) := by fun_prop
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact (integrableOn_congr_fun heq measurableSet_Ioo).mpr
      (hpoly.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  · rw [integral_congr_Ioo_of_le hab heq]
    exact integral_eq_sub_of_hasDerivAt (fun x _ ↦ cubic_hasDerivAt p q r x)
      (hpoly.intervalIntegrable a b)

/-- **Minty failure in two-bidder uniform procurement.** The exact payoff pairing at the
piecewise affine witness is `3/320 > 0`. The rest point is `c ↦ (1+c)/2`.
See [bichler2026], Proposition 2.5. -/
@[main_result, cite bichler2026 "Proposition 2.5, Minty failure"]
theorem uniformProcurement_minty_pairing_eq :
    ∫ c in (0 : ℝ)..1, (uniformProcurementMintyProfile c - (1 + c) / 2) *
      ((1 - c) - (uniformProcurementMintyProfile c - c) / uniformProcurementMintySlope c) =
      3 / 320 := by
  let F : ℝ → ℝ := fun c ↦ (uniformProcurementMintyProfile c - (1 + c) / 2) *
      ((1 - c) - (uniformProcurementMintyProfile c - c) / uniformProcurementMintySlope c)
  have h₁ := integrate_piece (f := F) (-(3 / 10)) (9 / 40) 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun c hc ↦ by
      simp only [F, uniformProcurementMintyProfile, uniformProcurementMintySlope,
        ite_eq_left hc.2.le]
      ring)
  have h₂ := integrate_piece (f := F) (-(3 / 40)) (9 / 40) (-(9 / 40))
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (fun c hc ↦ by
      simp only [F, uniformProcurementMintyProfile, uniformProcurementMintySlope,
        ite_eq_right hc.1.not_ge]
      ring)
  change ∫ c in (0 : ℝ)..1, F c = 3 / 320
  rw [← integral_add_adjacent_intervals h₁.1 h₂.1, h₁.2, h₂.2]
  norm_num

end OptimizationDynamics.Game.MobiusPricing
