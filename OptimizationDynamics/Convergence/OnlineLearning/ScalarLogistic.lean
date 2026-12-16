/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.SharedPerturbation
public import OptimizationDynamics.Geometry.OrderedSimplex.LogPartition
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Logistic-potential upper bound for finite scalar FPL

Binary log-partition smoothness telescopes to the classical two-action
logistic FPL/FTRL guarantee. A uniform finite-law CDF error adds total signed
variation times that error. The result concerns the actual finite-law regret
model, not an assumed contraction or an abstract regret premise.
-/

public section

open OptimizationDynamics.OrderedSimplex

namespace OptimizationDynamics.ScalarPerturbation

variable {ι : Type*} [Fintype ι]

private theorem logistic_step (w z : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (D s d : ℝ) (hCDF : ∀ r, |cdf w z r - Real.sigmoid r| ≤ D) :
    η * (roundLoss w z η s d - max (-d) 0) ≤
      logPartition (-η * s) - logPartition (-η * (s + d)) +
        η ^ 2 * d ^ 2 / 8 + η * D * |d| := by
  have hend : max d 0 - max (-d) 0 = d := by
    simp
  have hround : roundLoss w z η s d - max (-d) 0 =
      d * (Real.sigmoid (-η * s) + (Real.sigmoid (η * s) - cdf w z (η * s))) := by
    rw [show -η * s = -(η * s) by ring, Real.sigmoid_neg]
    unfold roundLoss
    calc
      _ = (1 - cdf w z (η * s)) * (max d 0 - max (-d) 0) := by ring
      _ = _ := by rw [hend]; ring
  have herr : d * (Real.sigmoid (η * s) - cdf w z (η * s)) ≤ D * |d| := by
    calc
      _ ≤ |d * (Real.sigmoid (η * s) - cdf w z (η * s))| := le_abs_self _
      _ = |Real.sigmoid (η * s) - cdf w z (η * s)| * |d| := by rw [abs_mul, mul_comm]
      _ ≤ D * |d| := mul_le_mul_of_nonneg_right (by simpa [abs_sub_comm] using hCDF (η * s))
        (abs_nonneg d)
  have he := mul_le_mul_of_nonneg_left herr hη
  have hs := logitGap_le_sq (-η * (s + d)) (-η * s)
  unfold logitGap at hs
  rw [hround]
  nlinarith

private theorem logistic_telescope (w z : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (D : ℝ) (hCDF : ∀ r, |cdf w z r - Real.sigmoid r| ≤ D) (s : ℝ) (ds : List ℝ) :
    η * (expectedLossFrom w z η s ds - leftTotal ds) ≤
      logPartition (-η * s) - logPartition (-η * (s + ds.sum)) +
        η ^ 2 / 8 * (ds.map fun d ↦ d ^ 2).sum + η * D * (ds.map fun d ↦ |d|).sum := by
  induction ds generalizing s with
  | nil => simp [expectedLossFrom, leftTotal]
  | cons d ds ih =>
    have hstep := logistic_step w z hη D s d hCDF
    have hrest := ih (s + d)
    simp only [expectedLossFrom, leftTotal, List.map_cons, List.sum_cons]
    simp only [leftTotal] at hrest
    simp only [add_assoc] at hrest
    nlinarith

/-- Classical logistic upper bound plus a finite-law discrepancy penalty.
No density assumption, atom-free hypothesis, or bounded-loss premise is needed. -/
@[folklore,
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "log(2)/η + η sum(d²)/8 + D sum(|d|)")]
theorem logistic_expected_regret_le (w z : ι → ℝ) {η : ℝ} (hη : 0 < η)
    (D : ℝ) (hCDF : ∀ r, |cdf w z r - Real.sigmoid r| ≤ D) (ds : List ℝ) :
    expectedRegret w z η ds ≤ Real.log 2 / η +
      η / 8 * (ds.map fun d ↦ d ^ 2).sum + D * (ds.map fun d ↦ |d|).sum := by
  have ht := logistic_telescope w z hη.le D hCDF 0 ds
  have hnonneg : 0 ≤ logPartition (-η * ds.sum) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-η * ds.sum)])
  have hlinear : -η * ds.sum ≤ logPartition (-η * ds.sum) := by
    simpa [logPartition] using Real.log_le_log (Real.exp_pos (-η * ds.sum))
      (show Real.exp (-η * ds.sum) ≤ 1 + Real.exp (-η * ds.sum) by linarith)
  have hmin : min (leftTotal ds) (rightTotal ds) = leftTotal ds + min 0 ds.sum := by
    have hr := rightTotal_sub_leftTotal ds
    by_cases h : 0 ≤ ds.sum
    · rw [min_eq_left h, min_eq_left (by linarith : leftTotal ds ≤ rightTotal ds)]
      ring
    · rw [min_eq_right (le_of_not_ge h),
        min_eq_right (by linarith : rightTotal ds ≤ leftTotal ds)]
      linarith
  have hterminal : -logPartition (-η * ds.sum) ≤ η * min 0 ds.sum := by
    by_cases h : 0 ≤ ds.sum
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right (le_of_not_ge h)]
      linarith
  have hz : logPartition 0 = Real.log 2 := by norm_num [logPartition]
  simp only [mul_zero, zero_add, hz] at ht
  rw [expectedRegret, hmin]
  calc
    _ ≤ (Real.log 2 + η ^ 2 / 8 * (ds.map fun d ↦ d ^ 2).sum +
        η * D * (ds.map fun d ↦ |d|).sum) / η := (le_div_iff₀ hη).mpr (by nlinarith)
    _ = _ := by field_simp

/-- A single total-bit draw satisfies the same upper bound on oblivious losses. -/
@[folklore,
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "one-time draw: log(2)/η + η sum(d²)/8 + D sum(|d|)")]
theorem shared_logistic_expected_regret_le (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 < η) (D : ℝ)
    (hCDF : ∀ r, |cdf w z r - Real.sigmoid r| ≤ D) (ds : List ℝ) :
    (∑ i, w i * pathRegret (z i) η ds) ≤ Real.log 2 / η +
      η / 8 * (ds.map fun d ↦ d ^ 2).sum + D * (ds.map fun d ↦ |d|).sum := by
  rw [← expectedRegret_eq_sum_pathRegret w z hw]
  exact logistic_expected_regret_le w z hη D hCDF ds

/-- Unit-bounded endpoint losses give the usual horizon-dependent guarantee. -/
@[folklore,
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "log(2)/η + (η/8 + D) T")]
theorem logistic_bounded_regret_le (w z : ι → ℝ) {η : ℝ} (hη : 0 < η)
    (D : ℝ) (hCDF : ∀ r, |cdf w z r - Real.sigmoid r| ≤ D)
    (ds : List ℝ) (hb : ∀ d ∈ ds, |d| ≤ 1) :
    expectedRegret w z η ds ≤ Real.log 2 / η + (η / 8 + D) * ds.length := by
  have hsums : ∀ as : List ℝ, (∀ d ∈ as, |d| ≤ 1) →
      (as.map fun d ↦ d ^ 2).sum ≤ (as.length : ℝ) ∧
        (as.map fun d ↦ |d|).sum ≤ (as.length : ℝ) := by
    intro as
    induction as with
    | nil => simp
    | cons d as ih =>
      intro ha
      have hd := ha d (by simp)
      have hrest := ih (fun e he ↦ ha e (by simp [he]))
      obtain ⟨hlo, hhi⟩ := abs_le.mp hd
      have hsq : d ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (show 0 ≤ 1 - d by linarith) (show 0 ≤ 1 + d by linarith)]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hrest.1, hrest.2]
  have hs := hsums ds hb
  have hD : 0 ≤ D := (abs_nonneg _).trans (hCDF 0)
  have he := mul_le_mul_of_nonneg_left hs.1 (show 0 ≤ η / 8 by positivity)
  have hv := mul_le_mul_of_nonneg_left hs.2 hD
  have hr := logistic_expected_regret_le w z hη D hCDF ds
  linarith

end OptimizationDynamics.ScalarPerturbation
