/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# Finite length from a Kurdyka–Łojasiewicz inequality

The estimate uses the positive objective gap and a concave desingularizing
function along the trajectory. The relative-error bound is evaluated at the
new iterate, with the length of the step that led to it.
-/

public section

open Filter Set Topology

namespace OptimizationDynamics

variable {X : Type*} [MetricSpace X]

/-- **Two-step KL estimate**, including the zero-gap case. The derivative is used
only at a strictly positive new energy gap.
This differs from [attouch2013], Theorem 2.9, by exposing the pointwise length recurrence
on arbitrary metric trajectories with scalar energy, slope, and derivative data. -/
@[main_result, cite attouch2013 "Theorem 2.9, two-step estimate" (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Two-step KL descent estimate")]
theorem kurdykaLojasiewicz_step_bound {x : ℕ → X} {E slope : ℕ → ℝ} {a b ε : ℝ}
    {φ φ' : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b) (hE : ∀ n, 0 ≤ E n)
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1))
    (herr : ∀ n, slope (n + 1) ≤ b * dist (x n) (x (n + 1)))
    (hφ : ConcaveOn ℝ (Ico 0 ε) φ)
    (hder : ∀ r ∈ Ioo 0 ε, HasDerivAt φ (φ' r) r)
    (hder₀ : ∀ r ∈ Ioo 0 ε, 0 ≤ φ' r) (n : ℕ)
    (hkl : E (n + 1) < ε ∧ (0 < E (n + 1) → 1 ≤ φ' (E (n + 1)) * slope (n + 1))) :
    2 * dist (x (n + 1)) (x (n + 2)) ≤ dist (x n) (x (n + 1)) +
      b / a * (φ (E (n + 1)) - φ (E (n + 2))) := by
  let d := fun n ↦ dist (x n) (x (n + 1))
  have hnoninc (n : ℕ) : E (n + 1) ≤ E n :=
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  change 2 * d (n + 1) ≤ d n + b / a * (φ (E (n + 1)) - φ (E (n + 2)))
  rcases (hE (n + 1)).eq_or_lt with hz | hp
  · have hnext : E (n + 2) = 0 := le_antisymm ((hnoninc (n + 1)).trans hz.ge) (hE _)
    have h := hdec (n + 1)
    rw [← hz, hnext, sub_self] at h
    have hd : d (n + 1) = 0 := sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h ha) (sq_nonneg _))
    simpa only [hd, ← hz, hnext, sub_self, mul_zero, add_zero] using dist_nonneg (x := x n)
  · have hn₁ : E (n + 1) ∈ Ioo 0 ε := ⟨hp, hkl.1⟩
    have hn₂ : E (n + 2) ∈ Ico 0 ε := ⟨hE _, (hnoninc (n + 1)).trans_lt hn₁.2⟩
    have hφ' := hder₀ _ hn₁
    have htan := hφ.neg.fderiv_apply_sub_le (show E (n + 1) ∈ Ico 0 ε from ⟨hp.le, hn₁.2⟩)
      hn₂ (hder _ hn₁).neg.hasFDerivAt
    have hc : φ' (E (n + 1)) * (E (n + 1) - E (n + 2)) ≤ φ (E (n + 1)) - φ (E (n + 2)) := by
      change (E (n + 2) - E (n + 1)) * (-φ' (E (n + 1))) ≤
        -φ (E (n + 2)) - -φ (E (n + 1)) at htan
      nlinarith only [htan]
    let Δ := φ (E (n + 1)) - φ (E (n + 2))
    have hΔ : 0 ≤ Δ := (mul_nonneg hφ' (sub_nonneg.mpr (hnoninc (n + 1)))).trans hc
    have hprod : 1 ≤ φ' (E (n + 1)) * (b * d n) :=
      (hkl.2 hp).trans (mul_le_mul_of_nonneg_left (herr n) hφ')
    have hde : a * d (n + 1) ^ 2 ≤ E (n + 1) - E (n + 2) := hdec (n + 1)
    have hmul : a * d (n + 1) ^ 2 ≤ (b * d n) * Δ := by
      calc
        _ ≤ (φ' (E (n + 1)) * (b * d n)) * (a * d (n + 1) ^ 2) :=
          le_mul_of_one_le_left (by positivity) hprod
        _ = (b * d n) * (φ' (E (n + 1)) * (a * d (n + 1) ^ 2)) := by ring
        _ ≤ (b * d n) * Δ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hde hφ').trans hc) (mul_nonneg hb.le dist_nonneg)
    have hsq : d (n + 1) ^ 2 ≤ d n * (b / a * Δ) := by
      rw [← mul_le_mul_iff_right₀ ha]
      calc
        _ ≤ b * d n * Δ := hmul
        _ = a * (d n * (b / a * Δ)) := by field_simp
    have hB : 0 ≤ b / a * Δ := mul_nonneg (div_nonneg hb.le ha.le) hΔ
    change 2 * d (n + 1) ≤ d n + b / a * Δ
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) dist_nonneg) (add_nonneg dist_nonneg hB)).mp
    nlinarith only [hsq, sq_nonneg (d n - b / a * Δ)]

/-- **KL finite-length estimate.** This differs from [attouch2013], Theorem 2.9, by taking a
    uniform KL inequality along the tail as a hypothesis. The real sequence `E` is the objective
    gap, and `slope` is a nonnegative criticality measure, such as a subgradient norm. -/
@[main_result, cite attouch2013 "Theorem 2.9, finite length" (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate)
    (rate := "Finite length")]
theorem kurdykaLojasiewicz_finite_length {x : ℕ → X} {E slope : ℕ → ℝ} {a b ε : ℝ} {φ φ' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : ∀ n, 0 ≤ E n)
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1))
    (herr : ∀ n, slope (n + 1) ≤ b * dist (x n) (x (n + 1)))
    (hφ : ConcaveOn ℝ (Ico 0 ε) φ) (hφ₀ : ∀ r ∈ Ico 0 ε, 0 ≤ φ r)
    (hder : ∀ r ∈ Ioo 0 ε, HasDerivAt φ (φ' r) r) (hder₀ : ∀ r ∈ Ioo 0 ε, 0 ≤ φ' r)
    (hkl : ∀ᶠ n in atTop, E (n + 1) < ε ∧ (0 < E (n + 1) → 1 ≤ φ' (E (n + 1)) * slope (n + 1))) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧ CauchySeq x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hkl
  let d := fun n ↦ dist (x n) (x (n + 1))
  have hstep (n : ℕ) (hn : N ≤ n) :
      2 * d (n + 1) ≤ d n + b / a * (φ (E (n + 1)) - φ (E (n + 2))) :=
    kurdykaLojasiewicz_step_bound ha hb hE hdec herr hφ hder hder₀ n (hN n hn)
  let V := fun n ↦ d (N + n) + b / a * φ (E (N + n + 1))
  have hV (n : ℕ) : 0 ≤ V n :=
    add_nonneg dist_nonneg (mul_nonneg (div_nonneg hb.le ha.le)
      (hφ₀ _ ⟨hE _, (hN (N + n) (Nat.le_add_right ..)).1⟩))
  have htail : Summable (fun n ↦ d ((N + 1) + n)) := by
    refine summable_of_le_sub_mul (a := fun n ↦ d ((N + 1) + n)) one_pos hV
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    have h := hstep (N + n) (Nat.le_add_right ..)
    rw [show N + 1 + n = N + n + 1 by omega, one_mul]
    change d (N + (n + 1)) + b / a * φ (E (N + (n + 1) + 1)) ≤
      d (N + n) + b / a * φ (E (N + n + 1)) - d (N + n + 1)
    rw [← Nat.add_assoc]
    linarith only [h]
  have hsum : Summable d := (summable_nat_add_iff (N + 1)).mp (by
    simpa only [Nat.add_comm (N + 1)] using htail)
  exact ⟨hsum, cauchySeq_of_summable_dist hsum⟩

@[deprecated (since := "2026-12-13")]
alias summable_dist_of_kl := kurdykaLojasiewicz_finite_length

@[deprecated (since := "2026-12-13")]
alias kurdykaLojasiewicz_finiteLength := OptimizationDynamics.kurdykaLojasiewicz_finite_length

end OptimizationDynamics
