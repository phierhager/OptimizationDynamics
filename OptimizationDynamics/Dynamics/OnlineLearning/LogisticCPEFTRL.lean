/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.CDFTransfer
public import OptimizationDynamics.Geometry.OrderedSimplex.LogPartition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Common logistic scalar, exact CPE-FTRL, and discrepancy regret transfer

For strictly increasing sites `x 0 < x 1 < ... < x n` with span `S = x n - x 0`,
define the cumulative paired entropy (CPE) regularizer
`R_x(p) = - ∑_{i < n} (x (i + 1) - x i) * H(P_i)` where `P_i = ∑_{j ≤ i} p_j` and
`H(u) = -u log u - (1 - u) log (1 - u)`.

This module formalizes:
- **Exact scalar-policy identification (L-01)**: the unique maximizer `cpePolicy`
  of `t · p - R_x(p)` over the simplex has cumulative probabilities
  `P*_i = Real.sigmoid (upperThreshold x t n i)`, which are identically the
  cumulative probabilities of the lowest-index argmax `argmaxLowest x t n Z`
  under a single common logistic scalar `Z` with `Pr(Z ≤ z) = Real.sigmoid z`.
- **Upper-envelope hull & expected-max identity (L-01)**: constructs the
  certified upper convex hull via Jarvis march, proves prefix-residual
  optimality, the pointwise max identity, and the logistic CDF integral
  `∫ z in Set.Iic r, logisticPDF z = Real.sigmoid r`.
- **Policy transport & finite-randomness CPE-FTRL regret (L-01, L-14)**:
  replaces the ideal logistic scalar at each round `s` by an arbitrary finite law
  `(w s, z s)` with CDF discrepancy at most `D s`, obtaining
  `Regret_T ≤ S log 2 / η + (η / 8) ∑_s E(g_s) + ∑_s D_s V(g_s)` for arbitrary
  finite horizons `T` and varying discrepancies `D_s`, together with the
  `L`-Lipschitz corollary and a varying-discrepancy generalization of
  `CDFTransfer.abs_expectedRegret_sub_le`.

See `docs/research/ordered_learning.md` and `docs/research/ordered_prox.md`
(roadmap items L-01, L-14).
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped BigOperators Topology

namespace OptimizationDynamics.LogisticCPEFTRL

open ScalarPerturbation CDFTransfer OrderedSimplex

/-- Spatial loss energy `E(g) = ∑_{i < n} (g (i+1) - g i)^2 / (x (i+1) - x i)`. -/
noncomputable def spatialEnergy (x g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (g (i + 1) - g i) ^ 2 / (x (i + 1) - x i)

theorem spatialEnergy_nonneg {x : ℕ → ℝ} (g : ℕ → ℝ) {n : ℕ}
    (hx : ∀ i < n, x i < x (i + 1)) : 0 ≤ spatialEnergy x g n :=
  sum_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (sub_pos.mpr (hx i (mem_range.mp hi))).le

/-- Span telescoping: `∑_{i < n} (x (i + 1) - x i) = x n - x 0`. -/
theorem sum_gaps (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (x (i + 1) - x i) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- For `L`-Lipschitz losses, `E(g) ≤ L^2 * (x n - x 0)`. -/
theorem spatialEnergy_le_of_lipschitz {x g : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (hx : ∀ i < n, x i < x (i + 1)) (hL : 0 ≤ L)
    (hlip : ∀ i < n, |g (i + 1) - g i| ≤ L * (x (i + 1) - x i)) :
    spatialEnergy x g n ≤ L ^ 2 * (x n - x 0) := by
  rw [← sum_gaps x n, mul_sum]
  apply sum_le_sum
  intro i hi
  have hin : i < n := mem_range.mp hi
  have hd : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hin)
  rw [div_le_iff₀ hd]
  have hsq : (g (i + 1) - g i) ^ 2 ≤ (L * (x (i + 1) - x i)) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hL hd.le)]; exact hlip i hin)
  linarith

/-- For `L`-Lipschitz losses, `V(g) ≤ L * (x n - x 0)`. -/
theorem spatialVariation_le_of_lipschitz {x g : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (hlip : ∀ i < n, |g (i + 1) - g i| ≤ L * (x (i + 1) - x i)) :
    spatialVariation g n ≤ L * (x n - x 0) := by
  rw [← sum_gaps x n, mul_sum, spatialVariation]
  apply sum_le_sum
  intro i hi
  rw [abs_sub_comm]
  exact hlip i (mem_range.mp hi)

/-- Binary Shannon entropy in natural-log units (`0 log 0 = 0` via `Real.log 0 = 0`). -/
noncomputable def binaryEntropy (u : ℝ) : ℝ :=
  -u * Real.log u - (1 - u) * Real.log (1 - u)

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy]

@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by simp [binaryEntropy]

theorem binaryEntropy_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ binaryEntropy u := by
  unfold binaryEntropy
  have h1 : u * Real.log u ≤ 0 := by
    by_cases h : u = 0
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos hu0 (Real.log_nonpos hu0 hu1)
  have h2 : (1 - u) * Real.log (1 - u) ≤ 0 := by
    by_cases h : 1 - u = 0
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1)
        (Real.log_nonpos (sub_nonneg.mpr hu1) (by linarith))
  linarith

private theorem hasDerivAt_binaryEntropy {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt binaryEntropy (Real.log (1 - u) - Real.log u) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1 : HasDerivAt (fun x : ℝ ↦ -x * Real.log x) (-1 * Real.log u + -u * u⁻¹) u :=
    (hasDerivAt_id u).neg.mul (Real.hasDerivAt_log hu0.ne')
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      (-1 * Real.log (1 - u) + (1 - u) * ((1 - u)⁻¹ * -1)) u :=
    hsub.mul ((Real.hasDerivAt_log h1u.ne').comp u hsub)
  refine (h1.fun_sub h2).congr_deriv ?_
  field_simp [hu0.ne', h1u.ne']
  ring

private theorem sigmoid_pos_lt_one (r : ℝ) : 0 < Real.sigmoid r ∧ Real.sigmoid r < 1 := by
  rw [sigmoid_eq_exp_div]
  have hp : 0 < Real.exp r := Real.exp_pos r
  exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem one_sub_sigmoid (r : ℝ) : 1 - Real.sigmoid r = (1 + Real.exp r)⁻¹ := by
  rw [sigmoid_eq_exp_div]
  field_simp
  ring

private theorem log_sigmoid_ratio (r : ℝ) :
    Real.log (Real.sigmoid r) - Real.log (1 - Real.sigmoid r) = r := by
  have ⟨hs0, hs1⟩ := sigmoid_pos_lt_one r
  rw [← Real.log_div hs0.ne' (sub_pos.mpr hs1).ne', one_sub_sigmoid, sigmoid_eq_exp_div]
  have h : Real.exp r / (1 + Real.exp r) / (1 + Real.exp r)⁻¹ = Real.exp r := by field_simp
  rw [h, Real.log_exp]

private theorem log_one_sub_sigmoid (r : ℝ) :
    Real.log (1 - Real.sigmoid r) = -logPartition r := by
  rw [one_sub_sigmoid, Real.log_inv, logPartition]

/-- Binary Gibbs equality at `u = Real.sigmoid r`. -/
theorem binaryEntropy_gibbs_eq (r : ℝ) :
    r * Real.sigmoid r + binaryEntropy (Real.sigmoid r) = logPartition r := by
  have hrat := log_sigmoid_ratio r
  have hl := log_one_sub_sigmoid r
  unfold binaryEntropy
  have : Real.sigmoid r * (Real.log (Real.sigmoid r) - Real.log (1 - Real.sigmoid r)) =
      Real.sigmoid r * r := by rw [hrat]
  linarith

/-- Strong-convexity form of the binary Gibbs inequality: for all `u ∈ [0, 1]` and
all `r : ℝ`, `2 * (u - Real.sigmoid r)^2 ≤ logPartition r - r * u - binaryEntropy u`. -/
theorem binaryEntropy_kl_ge_two_sq {r u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 * (u - Real.sigmoid r) ^ 2 ≤ logPartition r - r * u - binaryEntropy u := by
  let s := Real.sigmoid r
  have ⟨hs0, hs1⟩ := sigmoid_pos_lt_one r
  let φ : ℝ → ℝ := fun x ↦ logPartition r - r * x - binaryEntropy x - 2 * (x - s) ^ 2
  suffices h : 0 ≤ φ u by dsimp [φ, s] at h; linarith
  have hφs : φ s = 0 := by dsimp [φ, s]; linarith [binaryEntropy_gibbs_eq r]
  have hcont : ContinuousOn φ (Set.Icc 0 1) := by
    have hcH : Continuous binaryEntropy := by
      have : binaryEntropy = fun x ↦ -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
        ext x; unfold binaryEntropy; ring
      rw [this]
      exact (Continuous.neg Real.continuous_mul_log).sub
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).sub hcH).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
  have hderiv_φ (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      HasDerivAt φ (Real.log x - Real.log (1 - x) - r - 4 * (x - s)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ logPartition r - r * y) (-r) x := by
      simpa using (hasDerivAt_const x (logPartition r)).fun_sub ((hasDerivAt_id x).const_mul r)
    have h2 := hasDerivAt_binaryEntropy hx0 hx1
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * (y - s) ^ 2) (4 * (x - s)) x :=
      ((((hasDerivAt_id x).sub_const s).pow 2).const_mul (2 : ℝ)).congr_deriv (by norm_num; ring)
    exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by ring)
  let g : ℝ → ℝ := fun x ↦ Real.log x - Real.log (1 - x) - r - 4 * (x - s)
  have hgs : g s = 0 := by dsimp [g, s]; linarith [log_sigmoid_ratio r]
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro x hx
      exact (((Real.continuousAt_log hx.1.ne').sub
        ((Real.continuousAt_log (sub_pos.mpr hx.2).ne').comp
          (continuous_const.sub continuous_id).continuousAt)).sub continuousAt_const
        |>.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo 0 1 := by simpa [interior_Ioo] using hx
      have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx'.1.ne'
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - x)⁻¹) x := by
        have hc := (Real.hasDerivAt_log (sub_pos.mpr hx'.2).ne').comp x hsub
        exact hc.congr_deriv (by ring)
      have hd1 := ((h1.fun_sub h2).sub_const r).fun_sub
        (((hasDerivAt_id x).sub_const s).const_mul (4 : ℝ))
      exact hd1.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo 0 1 := by simpa [interior_Ioo] using hx
      have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx'.1.ne'
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - x)⁻¹) x := by
        have hc := (Real.hasDerivAt_log (sub_pos.mpr hx'.2).ne').comp x hsub
        exact hc.congr_deriv (by ring)
      have hd : HasDerivAt g (x⁻¹ + (1 - x)⁻¹ - 4) x :=
        (((h1.fun_sub h2).sub_const r).fun_sub
          (((hasDerivAt_id x).sub_const s).const_mul (4 : ℝ))).congr_deriv (by ring)
      rw [hd.deriv]
      have hx1p : 0 < 1 - x := sub_pos.mpr hx'.2
      have : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp [hx'.1.ne', hx1p.ne']; ring
      rw [this]
      exact div_nonneg (sq_nonneg _) (mul_pos hx'.1 hx1p).le
  rw [← hφs]
  by_cases hus : u ≤ s
  · have hanti : AntitoneOn φ (Set.Icc 0 s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
      · exact hcont.mono (Set.Icc_subset_Icc_right hs1.le)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv_φ x hx.1 (hx.2.trans hs1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_φ x hx.1 (hx.2.trans hs1)).deriv]
        linarith [hg_mono ⟨hx.1, hx.2.trans hs1⟩ ⟨hs0, hs1⟩ hx.2.le]
    exact hanti ⟨hu0, hus⟩ ⟨hs0.le, le_rfl⟩ hus
  · push Not at hus
    have hmono : MonotoneOn φ (Set.Icc s 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s 1)
      · exact hcont.mono (Set.Icc_subset_Icc_left hs0.le)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv_φ x (hs0.trans hx.1) hx.2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_φ x (hs0.trans hx.1) hx.2).deriv]
        linarith [hg_mono ⟨hs0, hs1⟩ ⟨hs0.trans hx.1, hx.2⟩ hx.1.le]
    exact hmono ⟨le_rfl, hs1.le⟩ ⟨hus.le, hu1⟩ hus.le

/-- Binary Gibbs inequality: `r * u + H(u) ≤ log (1 + exp r)` for `u ∈ [0, 1]`. -/
theorem binaryEntropy_gibbs {r u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    r * u + binaryEntropy u ≤ logPartition r := by
  nlinarith [binaryEntropy_kl_ge_two_sq (r := r) hu0 hu1, sq_nonneg (u - Real.sigmoid r)]

theorem binaryEntropy_le_log_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binaryEntropy u ≤ Real.log 2 := by
  simpa [logPartition, show (1 : ℝ) + 1 = 2 by norm_num] using binaryEntropy_gibbs (r := 0) hu0 hu1

/-- Cumulative paired Shannon entropy (CPE) regularizer on ordered sites `x 0 < ... < x n`. -/
noncomputable def cpeReg (x p : ℕ → ℝ) (n : ℕ) : ℝ :=
  - ∑ i ∈ range n, (x (i + 1) - x i) * binaryEntropy (cumulativeMass p i)

theorem cumulativeMass_mem_Icc {p : ℕ → ℝ} {n i : ℕ}
    (hp0 : ∀ j ≤ n, 0 ≤ p j) (hp1 : ∑ j ∈ range (n + 1), p j = 1) (hi : i < n) :
    cumulativeMass p i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sum_nonneg fun j hj ↦ hp0 j (by have := mem_range.mp hj; omega)
  · rw [← hp1]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : i + 1 ≤ n + 1))
      (fun j hj _ ↦ hp0 j (Nat.lt_succ_iff.mp (mem_range.mp hj)))

theorem cumulativeMass_mono {p : ℕ → ℝ} {n i j : ℕ}
    (hp0 : ∀ k ≤ n, 0 ≤ p k) (hij : i ≤ j) (hjn : j < n) :
    cumulativeMass p i ≤ cumulativeMass p j :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : i + 1 ≤ j + 1))
    (fun k hk _ ↦ hp0 k (by have := mem_range.mp hk; omega))

theorem cpeReg_nonpos {x p : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i < n, x i < x (i + 1))
    (hp0 : ∀ j ≤ n, 0 ≤ p j) (hp1 : ∑ j ∈ range (n + 1), p j = 1) :
    cpeReg x p n ≤ 0 := by
  unfold cpeReg
  have hsum : 0 ≤ ∑ i ∈ range n, (x (i + 1) - x i) * binaryEntropy (cumulativeMass p i) :=
    sum_nonneg fun i hi ↦ by
      have hin := mem_range.mp hi
      have hmem := cumulativeMass_mem_Icc hp0 hp1 hin
      exact mul_nonneg (sub_pos.mpr (hx i hin)).le (binaryEntropy_nonneg hmem.1 hmem.2)
  linarith

/-- Summation by parts writing `∑_{i ≤ n} t i * p i` in terms of `t n` and cumulative masses. -/
theorem dot_eq_last_add_sum_cumulative (t p : ℕ → ℝ) (n : ℕ)
    (hp1 : ∑ i ∈ range (n + 1), p i = 1) :
    ∑ i ∈ range (n + 1), t i * p i =
      t n + ∑ i ∈ range n, (t i - t (i + 1)) * cumulativeMass p i := by
  have hparts := Finset.sum_range_by_parts' p t (n + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul, hp1, one_mul] at hparts
  have hcomm : ∑ i ∈ range (n + 1), t i * p i = ∑ i ∈ range (n + 1), p i * t i :=
    sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, hparts, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by dsimp [cumulativeMass]; ring

theorem strictMono_of_step {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) : x i < x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h; exact hx i (by omega)
    · exact (ih (by omega) (by omega)).trans (hx j (by omega))

theorem mono_of_step {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : x i ≤ x j := by
  by_cases h : i = j
  · subst h; exact le_rfl
  · exact (strictMono_of_step hx (lt_of_le_of_ne hij h) hjn).le

/-- The lowest-index maximizer of `t i + x i * z` over `i ∈ {0, ..., n}`. -/
noncomputable def argmaxLowest (x t : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℕ :=
  let s := range (n + 1)
  let hs : s.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos n)⟩
  let m := s.sup' hs (fun i ↦ t i + x i * z)
  (s.filter fun i ↦ t i + x i * z = m).min' (by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ t i + x i * z)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩)

theorem argmaxLowest_le (x t : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    argmaxLowest x t n z ≤ n := by
  unfold argmaxLowest
  set s := range (n + 1)
  set hs : s.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos n)⟩
  set m := s.sup' hs (fun i ↦ t i + x i * z)
  have hmem := Finset.min'_mem (s.filter fun i ↦ t i + x i * z = m) (by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ t i + x i * z)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩)
  exact Nat.lt_succ_iff.mp (mem_range.mp (Finset.mem_filter.mp hmem).1)

theorem score_le_argmaxLowest (x t : ℕ → ℝ) (n : ℕ) (z : ℝ) {k : ℕ} (hk : k ≤ n) :
    t k + x k * z ≤ t (argmaxLowest x t n z) + x (argmaxLowest x t n z) * z := by
  unfold argmaxLowest
  set s := range (n + 1)
  set hs : s.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos n)⟩
  set m := s.sup' hs (fun i ↦ t i + x i * z)
  have hmem := Finset.min'_mem (s.filter fun i ↦ t i + x i * z = m) (by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ t i + x i * z)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩)
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.le_sup' (fun i ↦ t i + x i * z) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem score_lt_argmaxLowest_of_lt (x t : ℕ → ℝ) (n : ℕ) (z : ℝ) {k : ℕ}
    (hk : k < argmaxLowest x t n z) :
    t k + x k * z < t (argmaxLowest x t n z) + x (argmaxLowest x t n z) * z := by
  have hk_le : k ≤ n := le_of_lt (lt_of_lt_of_le hk (argmaxLowest_le x t n z))
  refine lt_of_le_of_ne (score_le_argmaxLowest x t n z hk_le) ?_
  intro heq
  unfold argmaxLowest at hk heq
  set s := range (n + 1)
  set hs : s.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos n)⟩
  set m := s.sup' hs (fun i ↦ t i + x i * z)
  have hne : (s.filter fun i ↦ t i + x i * z = m).Nonempty := by
    obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ t i + x i * z)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, h.symm⟩⟩
  have hmin := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hk_mem : k ∈ s.filter fun i ↦ t i + x i * z = m :=
    Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk_le), heq.trans hmin⟩
  have hmin_le : (s.filter fun i ↦ t i + x i * z = m).min' hne ≤ k :=
    Finset.min'_le _ k hk_mem
  exact (not_lt_of_ge hmin_le) hk

theorem argmaxLowest_le_of_dominates (x t : ℕ → ℝ) (n : ℕ) (z : ℝ) {i : ℕ}
    (hi : ∃ j ≤ i, j ≤ n ∧ ∀ k ≤ n, i < k → t k + x k * z ≤ t j + x j * z) :
    argmaxLowest x t n z ≤ i := by
  obtain ⟨j, hji, _, hdom⟩ := hi
  by_contra hgt
  push Not at hgt
  linarith [score_lt_argmaxLowest_of_lt x t n z (lt_of_le_of_lt hji hgt),
    hdom (argmaxLowest x t n z) (argmaxLowest_le x t n z) hgt]

/-- Monotonicity of the selected action in the scalar perturbation `z`. -/
theorem argmaxLowest_mono {x : ℕ → ℝ} (t : ℕ → ℝ) {n : ℕ}
    (hx : ∀ i < n, x i < x (i + 1)) : Monotone (argmaxLowest x t n) := by
  intro z₁ z₂ hz
  by_contra hgt
  push Not at hgt
  have h1 := score_lt_argmaxLowest_of_lt x t n z₁ hgt
  have h2 := score_le_argmaxLowest x t n z₂ (argmaxLowest_le x t n z₁)
  have hxlt := strictMono_of_step hx hgt (argmaxLowest_le x t n z₁)
  nlinarith

/-- Explicit upper-envelope crossing threshold at index `i < n`:
`max_{0 ≤ j ≤ i} min_{i + 1 ≤ k ≤ n} (t j - t k) / (x k - x j)`. -/
noncomputable def upperThreshold (x t : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if h : i < n then
    (Icc 0 i).sup' ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le i⟩⟩ fun j ↦
      (Icc (i + 1) n).inf' ⟨n, mem_Icc.mpr ⟨h, le_rfl⟩⟩ fun k ↦
        (t j - t k) / (x k - x j)
  else 0

/-- Exact equivalence between lowest-index argmax comparison and the crossing threshold. -/
theorem argmaxLowest_le_iff {x : ℕ → ℝ} (t : ℕ → ℝ) {n i : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) (hi : i < n) (z : ℝ) :
    argmaxLowest x t n z ≤ i ↔ z ≤ upperThreshold x t n i := by
  simp only [upperThreshold, hi, ↓reduceDIte]
  constructor
  · intro hle
    exact (Finset.le_sup'_iff _).mpr ⟨argmaxLowest x t n z, mem_Icc.mpr ⟨Nat.zero_le _, hle⟩,
      (Finset.le_inf'_iff _ _).mpr fun k hk ↦ by
        have hk' := mem_Icc.mp hk
        have hxlt := strictMono_of_step hx (by omega : argmaxLowest x t n z < k) hk'.2
        rw [le_div_iff₀ (sub_pos.mpr hxlt)]
        linarith [score_le_argmaxLowest x t n z hk'.2]⟩
  · intro hz
    obtain ⟨j, hj, hinf⟩ := (Finset.le_sup'_iff _).mp hz
    have hj' := mem_Icc.mp hj
    have hinf' := (Finset.le_inf'_iff _ _).mp hinf
    apply argmaxLowest_le_of_dominates
    refine ⟨j, hj'.2, by omega, fun k hkn hik ↦ ?_⟩
    have hxlt := strictMono_of_step hx (by omega : j < k) hkn
    have hzk := hinf' k (mem_Icc.mpr ⟨by omega, hkn⟩)
    rw [le_div_iff₀ (sub_pos.mpr hxlt)] at hzk
    linarith

theorem upperThreshold_mono {x : ℕ → ℝ} (t : ℕ → ℝ) {n i j : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) (hij : i ≤ j) (hjn : j < n) :
    upperThreshold x t n i ≤ upperThreshold x t n j := by
  have hi : i < n := lt_of_le_of_lt hij hjn
  exact (argmaxLowest_le_iff t hx hjn _).mp
    (((argmaxLowest_le_iff t hx hi _).mpr le_rfl).trans hij)

/-- Pairwise crossing slope `(t a - t b) / (x b - x a)`. -/
noncomputable def slope (x t : ℕ → ℝ) (a b : ℕ) : ℝ :=
  (t a - t b) / (x b - x a)

private theorem slope_endpoint_eq {x t : ℕ → ℝ} {a b : ℕ} (h : x a ≠ x b) :
    t b + x b * slope x t a b = t a + x a * slope x t a b := by
  unfold slope
  have hd : x b - x a ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp [hd]
  ring

private theorem slope_lt_right_of_lt {x t : ℕ → ℝ} {a b c : ℕ}
    (hab : x a < x b) (hbc : x b < x c) (hlt : slope x t a b < slope x t a c) :
    slope x t a b < slope x t b c := by
  have hac : x a < x c := hab.trans hbc
  unfold slope at hlt ⊢
  rw [div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  rw [div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hac)] at hlt
  nlinarith

/-- Jarvis-march next vertex from `a < n`: largest `b ∈ [a + 1, n]` minimizing `slope a b`. -/
private noncomputable def nextVertex (x t : ℕ → ℝ) (n a : ℕ) (ha : a < n) : ℕ :=
  let s := Icc (a + 1) n
  let hs : s.Nonempty := ⟨n, mem_Icc.mpr ⟨ha, le_rfl⟩⟩
  let m := s.inf' hs (slope x t a)
  (s.filter fun b ↦ slope x t a b = m).max' (by
    obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_inf' hs (slope x t a)
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, heq.symm⟩⟩)

private theorem nextVertex_spec {x t : ℕ → ℝ} {n a : ℕ} (ha : a < n) :
    let b := nextVertex x t n a ha
    a < b ∧ b ≤ n ∧
    (∀ k, a < k → k ≤ n → slope x t a b ≤ slope x t a k) ∧
    (∀ k, b < k → k ≤ n → slope x t a b < slope x t a k) := by
  intro b
  set s := Icc (a + 1) n
  set hs : s.Nonempty := ⟨n, mem_Icc.mpr ⟨ha, le_rfl⟩⟩
  set m := s.inf' hs (slope x t a)
  have hne : (s.filter fun j ↦ slope x t a j = m).Nonempty := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hs (slope x t a)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  have hb_icc := mem_Icc.mp hmem.1
  have hab : a < b := Nat.lt_of_succ_le hb_icc.1
  refine ⟨hab, hb_icc.2, ?_, ?_⟩
  · intro k hak hkn
    change slope x t a ((s.filter fun j ↦ slope x t a j = m).max' hne) ≤ slope x t a k
    rw [hmem.2]
    exact Finset.inf'_le _ (mem_Icc.mpr ⟨Nat.succ_le_of_lt hak, hkn⟩)
  · intro k hbk hkn
    have hle : slope x t a b ≤ slope x t a k := by
      change slope x t a ((s.filter fun j ↦ slope x t a j = m).max' hne) ≤ slope x t a k
      rw [hmem.2]
      exact Finset.inf'_le _ (mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_trans hab hbk), hkn⟩)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hk_mem : k ∈ s.filter fun j ↦ slope x t a j = m :=
      Finset.mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_trans hab hbk), hkn⟩,
        heq.symm.trans hmem.2⟩
    exact (not_lt_of_ge (Finset.le_max' _ k hk_mem)) hbk

/-- A certified segment sequence representing the upper convex hull from vertex `a` to `n`. -/
inductive HullSeg (x t : ℕ → ℝ) (n : ℕ) : ℕ → Type where
  | done : HullSeg x t n n
  | step {a b : ℕ} (hab : a < b) (hbn : b ≤ n)
      (hsupp : ∀ k ≤ n, t k + x k * slope x t a b ≤ t a + x a * slope x t a b)
      (hrest : HullSeg x t n b) : HullSeg x t n a

/-- Predicate asserting that the first segment (if any) has slope strictly greater than `ρ`. -/
def HullSeg.FirstSlopeGt {x t : ℕ → ℝ} {n : ℕ} (ρ : ℝ) :
    ∀ {a : ℕ}, HullSeg x t n a → Prop
  | _, .done => True
  | _, .step (a := a') (b := b') _ _ _ _ => ρ < slope x t a' b'

/-- Monotonicity of consecutive slopes along a `HullSeg`. -/
def HullSeg.SlopesInc {x t : ℕ → ℝ} {n : ℕ} : ∀ {a : ℕ}, HullSeg x t n a → Prop
  | _, .done => True
  | _, .step (a := a) (b := _b) _ _ _ rest =>
      rest.SlopesInc ∧ rest.FirstSlopeGt (slope x t a _b)

private noncomputable def buildHullAux {x : ℕ → ℝ} (t : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n, x i < x (i + 1)) (a : ℕ) (han : a ≤ n) (ρ : ℝ)
    (hρsupp : ∀ k ≤ n, t k + x k * ρ ≤ t a + x a * ρ)
    (hρlt : ∀ k, a < k → k ≤ n → ρ < slope x t a k) :
    { S : HullSeg x t n a // S.SlopesInc ∧ S.FirstSlopeGt ρ } := by
  by_cases ha : a = n
  · subst ha
    exact ⟨.done, trivial, trivial⟩
  · have halt : a < n := lt_of_le_of_ne han ha
    let b := nextVertex x t n a halt
    have ⟨hab, hbn, hmin, hstrict⟩ := nextVertex_spec (x := x) (t := t) halt
    have hρ_lt_ab : ρ < slope x t a b := hρlt b hab hbn
    have hxab : x a < x b := strictMono_of_step hx hab hbn
    have hsupp : ∀ k ≤ n, t k + x k * slope x t a b ≤ t a + x a * slope x t a b := by
      intro k hkn
      by_cases hka : k ≤ a
      · have hxk := mono_of_step hx hka han
        nlinarith [hρsupp k hkn]
      · have hxa := strictMono_of_step hx (Nat.lt_of_not_ge hka) hkn
        have hsl : slope x t a b ≤ (t a - t k) / (x k - x a) :=
          hmin k (Nat.lt_of_not_ge hka) hkn
        linarith [(le_div_iff₀ (sub_pos.mpr hxa)).mp hsl]
    have ⟨Srest, hincR, hfirstR⟩ := buildHullAux t n hx b hbn (slope x t a b)
      (fun k hkn ↦ by linarith [hsupp k hkn, slope_endpoint_eq (t := t) hxab.ne])
      (fun k hbk hkn ↦
        slope_lt_right_of_lt hxab (strictMono_of_step hx hbk hkn) (hstrict k hbk hkn))
    exact ⟨.step hab hbn hsupp Srest, ⟨hincR, hfirstR⟩, hρ_lt_ab⟩
termination_by n - a

private noncomputable def buildHull {x : ℕ → ℝ} (t : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n, x i < x (i + 1)) : { S : HullSeg x t n 0 // S.SlopesInc } := by
  by_cases hn : n = 0
  · subst hn; exact ⟨.done, trivial⟩
  · have h0lt : 0 < n := Nat.pos_of_ne_zero hn
    let b := nextVertex x t n 0 h0lt
    have ⟨h0b, hbn, hmin, hstrict⟩ := nextVertex_spec (x := x) (t := t) h0lt
    have hx0b : x 0 < x b := strictMono_of_step hx h0b hbn
    have hsupp : ∀ k ≤ n, t k + x k * slope x t 0 b ≤ t 0 + x 0 * slope x t 0 b := by
      intro k hkn
      by_cases hk0 : k = 0
      · subst hk0; exact le_rfl
      · have hx0 := strictMono_of_step hx (Nat.pos_of_ne_zero hk0) hkn
        have hsl : slope x t 0 b ≤ (t 0 - t k) / (x k - x 0) :=
          hmin k (Nat.pos_of_ne_zero hk0) hkn
        linarith [(le_div_iff₀ (sub_pos.mpr hx0)).mp hsl]
    have ⟨Srest, hincR, hfirstR⟩ := buildHullAux t n hx b hbn (slope x t 0 b)
      (fun k hkn ↦ by linarith [hsupp k hkn, slope_endpoint_eq (t := t) hx0b.ne])
      (fun k hbk hkn ↦
        slope_lt_right_of_lt hx0b (strictMono_of_step hx hbk hkn) (hstrict k hbk hkn))
    exact ⟨.step h0b hbn hsupp Srest, ⟨hincR, hfirstR⟩⟩

/-- Piecewise-constant slope function defined by a `HullSeg`. -/
noncomputable def HullSeg.slopeAt {x t : ℕ → ℝ} {n : ℕ} :
    ∀ {a : ℕ}, HullSeg x t n a → ℕ → ℝ
  | _, .done, _ => 0
  | _, .step (a := a) (b := b) _ _ _ rest, i =>
      if i < b then slope x t a b else rest.slopeAt i

private theorem HullSeg.exists_seg {x t : ℕ → ℝ} {n a i : ℕ} (S : HullSeg x t n a)
    (hai : a ≤ i) (hin : i < n) :
    ∃ u v : ℕ, u ≤ i ∧ i < v ∧ v ≤ n ∧ S.slopeAt i = slope x t u v ∧
      ∀ k ≤ n, t k + x k * slope x t u v ≤ t u + x u * slope x t u v := by
  induction S with
  | done => omega
  | step hab hbn hsupp rest ih =>
    rename_i a b
    by_cases hib : i < b
    · exact ⟨a, b, hai, hib, hbn, by simp [HullSeg.slopeAt, hib], hsupp⟩
    · obtain ⟨u, v, hui, hiv, hvn, heq, hsu⟩ := ih (Nat.le_of_not_lt hib)
      exact ⟨u, v, hui, hiv, hvn, by simp [HullSeg.slopeAt, hib, heq], hsu⟩

private theorem HullSeg.slopeAt_eq_upperThreshold {x t : ℕ → ℝ} {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) (S : HullSeg x t n 0) {i : ℕ} (hi : i < n) :
    S.slopeAt i = upperThreshold x t n i := by
  obtain ⟨u, v, hui, hiv, hvn, hslope, hsupp⟩ := S.exists_seg (Nat.zero_le i) hi
  have hiff (z : ℝ) : z ≤ S.slopeAt i ↔ z ≤ upperThreshold x t n i := by
    rw [← argmaxLowest_le_iff t hx hi z, hslope]
    have hxuv : x u < x v := strictMono_of_step hx (lt_of_le_of_lt hui hiv) hvn
    have hveq := slope_endpoint_eq (t := t) hxuv.ne
    constructor
    · intro hz
      apply argmaxLowest_le_of_dominates
      refine ⟨u, hui, by omega, fun k hkn hik ↦ ?_⟩
      have hxuk := strictMono_of_step hx (by omega : u < k) hkn
      nlinarith [hsupp k hkn]
    · intro hle
      by_contra hgt
      push Not at hgt
      have hxv := strictMono_of_step hx (lt_of_le_of_lt hle hiv) hvn
      have hsm := hsupp (argmaxLowest x t n z) (argmaxLowest_le x t n z)
      have hopt := score_le_argmaxLowest x t n z hvn
      nlinarith
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private theorem sum_Ico_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (f (i + 1) - f i) = f b - f a := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h (m : ℕ) : ∑ k ∈ range m, (f (a + k + 1) - f (a + k)) = f (a + m) - f a := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; rw [show a + (m + 1) = a + m + 1 by omega]; ring
  have := h (b - a)
  simpa [Nat.add_sub_of_le hab, Nat.add_assoc] using this

private theorem HullSeg.prefix_residual_le {x t : ℕ → ℝ} {n a : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) (S : HullSeg x t n a) {P : ℕ → ℝ}
    (hPmono : ∀ i j, a ≤ i → i ≤ j → j < n → P i ≤ P j) :
    ∑ i ∈ Ico a n, ((t i - t (i + 1)) - (x (i + 1) - x i) * S.slopeAt i) * P i ≤ 0 := by
  induction S with
  | done => simp
  | step hab hbn hsupp rest ih =>
    rename_i a b
    have hsplit : Ico a n = Ico a b ∪ Ico b n := (Finset.Ico_union_Ico_eq_Ico hab.le hbn).symm
    have hdisj : Disjoint (Ico a b) (Ico b n) := Finset.Ico_disjoint_Ico_consecutive a b n
    rw [hsplit, Finset.sum_union hdisj]
    have hseg :
        ∑ i ∈ Ico a b, ((t i - t (i + 1)) - (x (i + 1) - x i) * slope x t a b) * P i ≤ 0 := by
      let m := b - a
      have hm : 0 < m := by omega
      let c : ℕ → ℝ := fun j ↦
        (t (a + j) - t (a + j + 1)) - (x (a + j + 1) - x (a + j)) * slope x t a b
      let q : ℕ → ℝ := fun j ↦ P (a + j)
      have hpref (k : ℕ) :
          ∑ j ∈ range (k + 1), c j =
            (t a + x a * slope x t a b) - (t (a + k + 1) + x (a + k + 1) * slope x t a b) := by
        induction k with
        | zero => simp only [zero_add, range_one, sum_singleton, c, add_zero]; ring
        | succ k ihk =>
          rw [sum_range_succ, ihk]
          dsimp [c]
          rw [show a + (k + 1) = a + k + 1 by omega]
          ring
      have htot0 : ∑ j ∈ range m, c j = 0 := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        rw [hm', hpref m', show a + m' + 1 = b by omega]
        linarith [slope_endpoint_eq (t := t) (strictMono_of_step hx hab hbn).ne]
      have hparts := Finset.sum_range_by_parts' c q m
      simp only [smul_eq_mul, htot0, zero_mul, zero_sub] at hparts
      have hrew :
          ∑ i ∈ Ico a b, ((t i - t (i + 1)) - (x (i + 1) - x i) * slope x t a b) * P i =
            ∑ j ∈ range m, c j * q j := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [hrew, hparts]
      have hnn : 0 ≤ ∑ j ∈ range (m - 1), (∑ k ∈ range (j + 1), c k) * (q (j + 1) - q j) :=
        sum_nonneg fun j hj ↦ by
          have hjm := mem_range.mp hj
          exact mul_nonneg (by rw [hpref j]; linarith [hsupp (a + j + 1) (by omega)])
            (sub_nonneg.mpr (hPmono (a + j) (a + (j + 1)) (by omega) (by omega) (by omega)))
      linarith
    have h1 :
        ∑ i ∈ Ico a b,
          ((t i - t (i + 1)) - (x (i + 1) - x i) *
            (HullSeg.step hab hbn hsupp rest).slopeAt i) * P i =
          ∑ i ∈ Ico a b, ((t i - t (i + 1)) - (x (i + 1) - x i) * slope x t a b) * P i :=
      sum_congr rfl fun i hi ↦ by simp [HullSeg.slopeAt, (mem_Ico.mp hi).2]
    have h2 :
        ∑ i ∈ Ico b n,
          ((t i - t (i + 1)) - (x (i + 1) - x i) *
            (HullSeg.step hab hbn hsupp rest).slopeAt i) * P i =
          ∑ i ∈ Ico b n, ((t i - t (i + 1)) - (x (i + 1) - x i) * rest.slopeAt i) * P i :=
      sum_congr rfl fun i hi ↦ by
        simp [HullSeg.slopeAt, show ¬i < b by have := (mem_Ico.mp hi).1; omega]
    rw [h1, h2]
    exact add_nonpos hseg (ih fun i j hbi hij hjn ↦ hPmono i j (by omega) hij hjn)

private theorem HullSeg.prefix_residual_eq {x t : ℕ → ℝ} {n a : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) (S : HullSeg x t n a) (f : ℝ → ℝ) :
    ∑ i ∈ Ico a n,
      ((t i - t (i + 1)) - (x (i + 1) - x i) * S.slopeAt i) * f (S.slopeAt i) = 0 := by
  induction S with
  | done => simp
  | step hab hbn hsupp rest ih =>
    rename_i a b
    rw [(Finset.Ico_union_Ico_eq_Ico hab.le hbn).symm,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b n)]
    have h1 :
        ∑ i ∈ Ico a b,
          ((t i - t (i + 1)) - (x (i + 1) - x i) * (HullSeg.step hab hbn hsupp rest).slopeAt i) *
            f ((HullSeg.step hab hbn hsupp rest).slopeAt i) =
          (∑ i ∈ Ico a b, ((t i - t (i + 1)) - (x (i + 1) - x i) * slope x t a b)) *
            f (slope x t a b) := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi ↦ by simp [HullSeg.slopeAt, (mem_Ico.mp hi).2]
    have htel : ∑ i ∈ Ico a b, ((t i - t (i + 1)) - (x (i + 1) - x i) * slope x t a b) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have ht : ∑ i ∈ Ico a b, (t i - t (i + 1)) = t a - t b := by
        have := sum_Ico_diff (fun i ↦ -t i) hab.le
        simpa [sub_eq_add_neg, add_comm] using this
      rw [ht, sum_Ico_diff x hab.le]
      have hxab := strictMono_of_step hx hab hbn
      unfold slope
      field_simp [(sub_pos.mpr hxab).ne']
      ring
    have h2 :
        ∑ i ∈ Ico b n,
          ((t i - t (i + 1)) - (x (i + 1) - x i) * (HullSeg.step hab hbn hsupp rest).slopeAt i) *
            f ((HullSeg.step hab hbn hsupp rest).slopeAt i) =
          ∑ i ∈ Ico b n,
            ((t i - t (i + 1)) - (x (i + 1) - x i) * rest.slopeAt i) * f (rest.slopeAt i) :=
      sum_congr rfl fun i hi ↦ by
        simp [HullSeg.slopeAt, show ¬i < b by have := (mem_Ico.mp hi).1; omega]
    rw [h1, htel, zero_mul, zero_add, h2, ih]

/-- Prefix-residual inequality for `upperThreshold` against any nondecreasing vector `P`. -/
theorem prefix_residual_le_zero {x : ℕ → ℝ} (t : ℕ → ℝ) {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) {P : ℕ → ℝ}
    (hPmono : ∀ i j, i ≤ j → j < n → P i ≤ P j) :
    ∑ i ∈ range n,
      ((t i - t (i + 1)) - (x (i + 1) - x i) * upperThreshold x t n i) * P i ≤ 0 := by
  let S := (buildHull t n hx).val
  have heq :
      ∑ i ∈ range n, ((t i - t (i + 1)) - (x (i + 1) - x i) * upperThreshold x t n i) * P i =
        ∑ i ∈ Ico 0 n, ((t i - t (i + 1)) - (x (i + 1) - x i) * S.slopeAt i) * P i := by
    rw [Finset.range_eq_Ico]
    exact sum_congr rfl fun i hi ↦ by rw [S.slopeAt_eq_upperThreshold hx (mem_Ico.mp hi).2]
  rw [heq]
  exact S.prefix_residual_le hx fun i j _ hij hjn ↦ hPmono i j hij hjn

/-- Prefix-residual equality when `P i = f (upperThreshold x t n i)`. -/
theorem prefix_residual_eq_zero {x : ℕ → ℝ} (t : ℕ → ℝ) {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) (f : ℝ → ℝ) :
    ∑ i ∈ range n,
      ((t i - t (i + 1)) - (x (i + 1) - x i) * upperThreshold x t n i) *
        f (upperThreshold x t n i) = 0 := by
  let S := (buildHull t n hx).val
  have heq :
      ∑ i ∈ range n,
        ((t i - t (i + 1)) - (x (i + 1) - x i) * upperThreshold x t n i) *
          f (upperThreshold x t n i) =
      ∑ i ∈ Ico 0 n,
        ((t i - t (i + 1)) - (x (i + 1) - x i) * S.slopeAt i) * f (S.slopeAt i) := by
    rw [Finset.range_eq_Ico]
    exact sum_congr rfl fun i hi ↦ by rw [S.slopeAt_eq_upperThreshold hx (mem_Ico.mp hi).2]
  rw [heq]
  exact S.prefix_residual_eq hx f

/-- Fenchel conjugate of the CPE regularizer on ordered sites `x 0 < ... < x n`. -/
noncomputable def cpeConjugate (x t : ℕ → ℝ) (n : ℕ) : ℝ :=
  t n + ∑ i ∈ range n, (x (i + 1) - x i) * logPartition (upperThreshold x t n i)

/-- The exact CPE-FTRL probability vector: differences of `Real.sigmoid (upperThreshold ...)`. -/
noncomputable def cpePolicy (x t : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if n = 0 then (if i = 0 then 1 else 0)
  else if i = 0 then Real.sigmoid (upperThreshold x t n 0)
  else if i < n then Real.sigmoid (upperThreshold x t n i) -
    Real.sigmoid (upperThreshold x t n (i - 1))
  else if i = n then 1 - Real.sigmoid (upperThreshold x t n (n - 1))
  else 0

theorem cumulativeMass_cpePolicy {x : ℕ → ℝ} (t : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    cumulativeMass (cpePolicy x t n) i = Real.sigmoid (upperThreshold x t n i) := by
  have hn : n ≠ 0 := by omega
  induction i with
  | zero => simp [cumulativeMass, cpePolicy, hn]
  | succ i ih =>
    rw [cumulativeMass, sum_range_succ, ← cumulativeMass, ih (by omega)]
    simp [cpePolicy, hn, hi]

theorem cpePolicy_nonneg {x : ℕ → ℝ} (t : ℕ → ℝ) {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) (i : ℕ) : 0 ≤ cpePolicy x t n i := by
  unfold cpePolicy
  split_ifs with h0 hi0 hin hni
  · norm_num
  · exact le_rfl
  · exact Real.sigmoid_nonneg _
  · have hm : upperThreshold x t n (i - 1) ≤ upperThreshold x t n i :=
      upperThreshold_mono t hx (by omega) hni
    have hs : Real.sigmoid (upperThreshold x t n (i - 1)) ≤
        Real.sigmoid (upperThreshold x t n i) := by
      rw [Real.sigmoid, Real.sigmoid]
      exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg hm)])
    linarith
  · linarith [Real.sigmoid_le_one (upperThreshold x t n (n - 1))]
  · exact le_rfl

theorem cpePolicy_sum_eq_one (x t : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), cpePolicy x t n i = 1 := by
  cases n with
  | zero => simp [cpePolicy]
  | succ n =>
    rw [sum_range_succ, ← cumulativeMass, cumulativeMass_cpePolicy t (Nat.lt_succ_self n)]
    simp [cpePolicy]

/-- Strong-convexity variational bound: for every simplex vector `p` on `range (n + 1)`,
`(t · p - R_x(p)) + 2 ∑ d_i (P_i - P*_i)^2 ≤ cpeConjugate x t n`. -/
theorem cpe_variational_gap_ge {x : ℕ → ℝ} (t p : ℕ → ℝ) {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1))
    (hp0 : ∀ j ≤ n, 0 ≤ p j) (hp1 : ∑ j ∈ range (n + 1), p j = 1) :
    (∑ i ∈ range (n + 1), t i * p i) - cpeReg x p n +
        2 * ∑ i ∈ range n,
          (x (i + 1) - x i) *
            (cumulativeMass p i - Real.sigmoid (upperThreshold x t n i)) ^ 2 ≤
      cpeConjugate x t n := by
  rw [dot_eq_last_add_sum_cumulative t p n hp1, cpeReg, cpeConjugate]
  have hres := prefix_residual_le_zero t hx fun i j hij hjn ↦
    cumulativeMass_mono hp0 hij hjn
  have hgibbs :
      ∑ i ∈ range n,
        (x (i + 1) - x i) *
          (upperThreshold x t n i * cumulativeMass p i + binaryEntropy (cumulativeMass p i) +
            2 * (cumulativeMass p i - Real.sigmoid (upperThreshold x t n i)) ^ 2) ≤
      ∑ i ∈ range n, (x (i + 1) - x i) * logPartition (upperThreshold x t n i) :=
    sum_le_sum fun i hi ↦ by
      have hin := mem_range.mp hi
      have hmem := cumulativeMass_mem_Icc hp0 hp1 hin
      exact mul_le_mul_of_nonneg_left
        (by linarith [binaryEntropy_kl_ge_two_sq (r := upperThreshold x t n i) hmem.1 hmem.2])
        (sub_pos.mpr (hx i hin)).le
  have hsplit :
      (∑ i ∈ range n, (t i - t (i + 1)) * cumulativeMass p i) +
      (∑ i ∈ range n, (x (i + 1) - x i) * binaryEntropy (cumulativeMass p i)) +
      2 * (∑ i ∈ range n,
        (x (i + 1) - x i) *
          (cumulativeMass p i - Real.sigmoid (upperThreshold x t n i)) ^ 2) =
      (∑ i ∈ range n,
        ((t i - t (i + 1)) - (x (i + 1) - x i) * upperThreshold x t n i) * cumulativeMass p i) +
      (∑ i ∈ range n,
        (x (i + 1) - x i) *
          (upperThreshold x t n i * cumulativeMass p i + binaryEntropy (cumulativeMass p i) +
            2 * (cumulativeMass p i - Real.sigmoid (upperThreshold x t n i)) ^ 2)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Variational optimality: `cpePolicy x t n` maximizes `t · p - cpeReg x p n` over the simplex. -/
theorem cpePolicy_isMaximizer {x : ℕ → ℝ} (t : ℕ → ℝ) {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) :
    (∑ i ∈ range (n + 1), t i * cpePolicy x t n i) - cpeReg x (cpePolicy x t n) n =
      cpeConjugate x t n := by
  rw [dot_eq_last_add_sum_cumulative t _ n (cpePolicy_sum_eq_one x t n), cpeReg, cpeConjugate]
  have hres := prefix_residual_eq_zero t hx Real.sigmoid
  have heq :
      (∑ i ∈ range n, (t i - t (i + 1)) * cumulativeMass (cpePolicy x t n) i) +
        (∑ i ∈ range n, (x (i + 1) - x i) * binaryEntropy (cumulativeMass (cpePolicy x t n) i)) =
      (∑ i ∈ range n,
        ((t i - t (i + 1)) - (x (i + 1) - x i) * upperThreshold x t n i) *
          Real.sigmoid (upperThreshold x t n i)) +
      (∑ i ∈ range n, (x (i + 1) - x i) * logPartition (upperThreshold x t n i)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ by
      rw [cumulativeMass_cpePolicy t (mem_range.mp hi)]
      linear_combination (x (i + 1) - x i) * binaryEntropy_gibbs_eq (upperThreshold x t n i)
  linarith

/-- For every simplex vector `p`, `t · p - R_x(p) ≤ cpeConjugate x t n`. -/
theorem cpe_variational_le {x : ℕ → ℝ} (t p : ℕ → ℝ) {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1))
    (hp0 : ∀ j ≤ n, 0 ≤ p j) (hp1 : ∑ j ∈ range (n + 1), p j = 1) :
    (∑ i ∈ range (n + 1), t i * p i) - cpeReg x p n ≤ cpeConjugate x t n := by
  have hnn : 0 ≤ ∑ i ∈ range n,
      (x (i + 1) - x i) *
        (cumulativeMass p i - Real.sigmoid (upperThreshold x t n i)) ^ 2 :=
    sum_nonneg fun i hi ↦ mul_nonneg (sub_pos.mpr (hx i (mem_range.mp hi))).le (sq_nonneg _)
  linarith [cpe_variational_gap_ge t p hx hp0 hp1]

/-- Smoothness step for the CPE conjugate:
`F(t + g) - F(t) - p* · g ≤ spatialEnergy x g n / 8`. -/
theorem cpeConjugate_smooth_step {x : ℕ → ℝ} (t g : ℕ → ℝ) {n : ℕ}
    (hx : ∀ m < n, x m < x (m + 1)) :
    cpeConjugate x (fun i ↦ t i + g i) n - cpeConjugate x t n -
        ∑ i ∈ range (n + 1), cpePolicy x t n i * g i ≤
      spatialEnergy x g n / 8 := by
  let q := cpePolicy x (fun i ↦ t i + g i) n
  let p := cpePolicy x t n
  have hq0 : ∀ j ≤ n, 0 ≤ q j := fun j _ ↦ cpePolicy_nonneg _ hx j
  have hq1 : ∑ j ∈ range (n + 1), q j = 1 := cpePolicy_sum_eq_one x _ n
  have hp1 : ∑ j ∈ range (n + 1), p j = 1 := cpePolicy_sum_eq_one x t n
  have hFt' := cpePolicy_isMaximizer (fun i ↦ t i + g i) hx
  have hgap := cpe_variational_gap_ge t q hx hq0 hq1
  have hg_diff :
      ∑ i ∈ range (n + 1), (q i - p i) * g i =
        ∑ i ∈ range n, (g i - g (i + 1)) * (cumulativeMass q i - cumulativeMass p i) := by
    have hsub : ∑ i ∈ range (n + 1), (q i - p i) * g i =
        (∑ i ∈ range (n + 1), g i * q i) - (∑ i ∈ range (n + 1), g i * p i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsub, dot_eq_last_add_sum_cumulative g q n hq1, dot_eq_last_add_sum_cumulative g p n hp1]
    rw [show ∀ a b c : ℝ, a + b - (a + c) = b - c by intros; ring, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hsum_t :
      ∑ i ∈ range (n + 1), (t i + g i) * q i - ∑ i ∈ range (n + 1), p i * g i =
        ∑ i ∈ range (n + 1), t i * q i + ∑ i ∈ range (n + 1), (q i - p i) * g i := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hcs :
      (∑ i ∈ range n, (g i - g (i + 1)) * (cumulativeMass q i - cumulativeMass p i)) -
        2 * (∑ i ∈ range n, (x (i + 1) - x i) *
          (cumulativeMass q i - Real.sigmoid (upperThreshold x t n i)) ^ 2) ≤
      spatialEnergy x g n / 8 := by
    rw [mul_sum, ← sum_sub_distrib, spatialEnergy, sum_div]
    apply sum_le_sum
    intro i hi
    have hin := mem_range.mp hi
    rw [cumulativeMass_cpePolicy t hin]
    have hd : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hin)
    set δ := cumulativeMass q i - Real.sigmoid (upperThreshold x t n i)
    set a := g i - g (i + 1)
    rw [show (g (i + 1) - g i) ^ 2 = a ^ 2 by dsimp [a]; ring, div_div,
      le_div_iff₀ (by positivity : 0 < (x (i + 1) - x i) * 8)]
    nlinarith [sq_nonneg (a - 4 * (x (i + 1) - x i) * δ)]
  linarith

/-- Cumulative negative-loss FTRL score vector after `s` rounds. -/
noncomputable def ftrlScore (η : ℝ) (g : ℕ → ℕ → ℝ) (s i : ℕ) : ℝ :=
  -η * ∑ u ∈ range s, g u i

/-- Ideal CPE-FTRL regret bound over an arbitrary finite horizon `T`. -/
theorem ideal_cpeFTRL_regret_le {x : ℕ → ℝ} (g : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    {n : ℕ} (T : ℕ) {η : ℝ} (hη : 0 < η)
    (hx : ∀ m < n, x m < x (m + 1))
    (hu0 : ∀ j ≤ n, 0 ≤ u j) (hu1 : ∑ j ∈ range (n + 1), u j = 1) :
    (∑ s ∈ range T, ∑ i ∈ range (n + 1), cpePolicy x (ftrlScore η g s) n i * g s i) -
        (∑ s ∈ range T, ∑ i ∈ range (n + 1), u i * g s i) ≤
      (x n - x 0) * Real.log 2 / η + (η / 8) * ∑ s ∈ range T, spatialEnergy x (g s) n := by
  have hstep (s : ℕ) :
      η * (∑ i ∈ range (n + 1), cpePolicy x (ftrlScore η g s) n i * g s i) ≤
        cpeConjugate x (ftrlScore η g s) n - cpeConjugate x (ftrlScore η g (s + 1)) n +
          (η ^ 2 / 8) * spatialEnergy x (g s) n := by
    have hf : ftrlScore η g (s + 1) = fun i ↦ ftrlScore η g s i + (-η * g s i) := by
      ext i; simp only [ftrlScore, sum_range_succ]; ring
    have hsm := cpeConjugate_smooth_step (ftrlScore η g s) (fun i ↦ -η * g s i) hx
    rw [← hf] at hsm
    have hE : spatialEnergy x (fun i ↦ -η * g s i) n = η ^ 2 * spatialEnergy x (g s) n := by
      simp only [spatialEnergy, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hdot : ∑ i ∈ range (n + 1), cpePolicy x (ftrlScore η g s) n i * (-η * g s i) =
        -η * ∑ i ∈ range (n + 1), cpePolicy x (ftrlScore η g s) n i * g s i := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hE, hdot] at hsm
    linarith
  have htel :
      ∑ s ∈ range T,
        (cpeConjugate x (ftrlScore η g s) n - cpeConjugate x (ftrlScore η g (s + 1)) n) =
        cpeConjugate x (ftrlScore η g 0) n - cpeConjugate x (ftrlScore η g T) n := by
    induction T with
    | zero => simp
    | succ T ih => rw [sum_range_succ, ih]; ring
  have hsum := sum_le_sum fun s (_ : s ∈ range T) ↦ hstep s
  rw [← mul_sum, sum_add_distrib, htel, ← mul_sum] at hsum
  have hF0 : cpeConjugate x (ftrlScore η g 0) n = (x n - x 0) * Real.log 2 := by
    have hthresh0 (i : ℕ) (hi : i < n) : upperThreshold x (ftrlScore η g 0) n i = 0 := by
      unfold upperThreshold
      rw [dite_eq_left hi]
      have hzero : ∀ j k : ℕ, (ftrlScore η g 0 j - ftrlScore η g 0 k) / (x k - x j) = 0 := by
        intro j k; simp [ftrlScore]
      simp_rw [hzero]
      exact le_antisymm
        (Finset.sup'_le _ _ fun j _ ↦ Finset.inf'_le _ (mem_Icc.mpr ⟨hi, le_rfl⟩))
        (Finset.le_sup' _ (mem_Icc.mpr ⟨le_rfl, Nat.zero_le i⟩) |>.trans'
          (Finset.le_inf' _ _ fun _ _ ↦ le_rfl))
    simp only [cpeConjugate, ftrlScore, range_zero, sum_empty, mul_zero, zero_add]
    rw [← sum_gaps x n, sum_mul]
    exact sum_congr rfl fun i hi ↦ by
      rw [hthresh0 i (mem_range.mp hi)]; norm_num [logPartition]
  have hFT : -η * (∑ s ∈ range T, ∑ i ∈ range (n + 1), u i * g s i) ≤
      cpeConjugate x (ftrlScore η g T) n := by
    have hv := cpe_variational_le (ftrlScore η g T) u hx hu0 hu1
    have hreg := cpeReg_nonpos hx hu0 hu1
    have hswap : ∑ i ∈ range (n + 1), ftrlScore η g T i * u i =
        -η * ∑ s ∈ range T, ∑ i ∈ range (n + 1), u i * g s i := by
      have h1 : ∀ i : ℕ, ftrlScore η g T i * u i = ∑ s ∈ range T, (-η * g s i * u i) := by
        intro i; simp only [ftrlScore, mul_sum, sum_mul]
      simp_rw [h1]
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun s _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hF0] at hsum
  calc
    (∑ s ∈ range T, ∑ i ∈ range (n + 1), cpePolicy x (ftrlScore η g s) n i * g s i) -
        (∑ s ∈ range T, ∑ i ∈ range (n + 1), u i * g s i)
      ≤ ((x n - x 0) * Real.log 2 + (η ^ 2 / 8) * ∑ s ∈ range T, spatialEnergy x (g s) n) / η :=
        (le_div_iff₀ hη).mpr (by linarith)
    _ = (x n - x 0) * Real.log 2 / η + (η / 8) * ∑ s ∈ range T, spatialEnergy x (g s) n := by
        field_simp

/-- Finite scalar-perturbation action distribution using lowest-index argmax. -/
noncomputable def finitePolicy {ι : Type*} [Fintype ι]
    (x t : ℕ → ℝ) (w z : ι → ℝ) (n i : ℕ) : ℝ :=
  ∑ ω, if argmaxLowest x t n (z ω) = i then w ω else 0

theorem finitePolicy_sum_eq_one {ι : Type*} [Fintype ι]
    (x t : ℕ → ℝ) (w z : ι → ℝ) (hw : w ∈ simplex ι) (n : ℕ) :
    ∑ i ∈ range (n + 1), finitePolicy x t w z n i = 1 := by
  unfold finitePolicy
  rw [sum_comm]
  have h (ω : ι) : (∑ i ∈ range (n + 1), if argmaxLowest x t n (z ω) = i then w ω else 0) =
      w ω := by
    simp only [Finset.sum_ite_eq, mem_range.mpr (Nat.lt_succ_of_le (argmaxLowest_le x t n (z ω))),
      ↓reduceIte]
  simp_rw [h]
  exact hw.2

theorem cumulativeMass_finitePolicy {ι : Type*} [Fintype ι] {x : ℕ → ℝ} (t : ℕ → ℝ)
    (w z : ι → ℝ) {n i : ℕ} (hx : ∀ m < n, x m < x (m + 1)) (hi : i < n) :
    cumulativeMass (finitePolicy x t w z n) i = cdf w z (upperThreshold x t n i) := by
  unfold cumulativeMass finitePolicy cdf
  rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  have hiff := argmaxLowest_le_iff t hx hi (z ω)
  by_cases hle : argmaxLowest x t n (z ω) ≤ i
  · rw [Finset.sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hle)),
      ite_eq_left (hiff.mp hle)]
  · rw [Finset.sum_ite_eq, ite_eq_right (by rw [mem_range]; omega),
      ite_eq_right (fun hz ↦ hle (hiff.mpr hz))]

/-- Policy transport proposition (L-01, L-14): for any score vector `t`, loss `g`,
and finite law `(w, z)` whose CDF is within `D` of `Real.sigmoid`, expected loss
differs from the ideal CPE-FTRL policy by at most `D * spatialVariation g n`. -/
theorem policy_transport_bound {ι : Type*} [Fintype ι] {x : ℕ → ℝ} (t g : ℕ → ℝ)
    (w z : ι → ℝ) (hw : w ∈ simplex ι) {n : ℕ} {D : ℝ}
    (hx : ∀ m < n, x m < x (m + 1))
    (hCDF : ∀ r : ℝ, |cdf w z r - Real.sigmoid r| ≤ D) :
    |(∑ i ∈ range (n + 1), finitePolicy x t w z n i * g i) -
        (∑ i ∈ range (n + 1), cpePolicy x t n i * g i)| ≤
      D * spatialVariation g n :=
  abs_expectedLoss_sub_le _ _ g n D
    (by rw [finitePolicy_sum_eq_one x t w z hw n, cpePolicy_sum_eq_one x t n])
    (fun i hi ↦ by
      rw [cumulativeMass_finitePolicy t w z hx hi, cumulativeMass_cpePolicy t hi]
      exact hCDF _)

/-- Finite-randomness CPE-FTRL regret bound (L-01, L-14) in maximum generality:
arbitrary finite horizon `T`, arbitrary strictly increasing grid `x`, arbitrary
loss vectors `g`, and round-varying finite perturbation laws `(w s, z s)` with
varying CDF discrepancies `D s`. -/
theorem finite_cpeFTRL_regret_le {ι : Type*} [Fintype ι] {x : ℕ → ℝ}
    (g : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (w z : ℕ → ι → ℝ) (D : ℕ → ℝ)
    {n : ℕ} (T : ℕ) {η : ℝ} (hη : 0 < η)
    (hx : ∀ m < n, x m < x (m + 1))
    (hu0 : ∀ j ≤ n, 0 ≤ u j) (hu1 : ∑ j ∈ range (n + 1), u j = 1)
    (hw : ∀ s < T, w s ∈ simplex ι)
    (hCDF : ∀ s < T, ∀ r : ℝ, |cdf (w s) (z s) r - Real.sigmoid r| ≤ D s) :
    (∑ s ∈ range T,
      ∑ i ∈ range (n + 1), finitePolicy x (ftrlScore η g s) (w s) (z s) n i * g s i) -
        (∑ s ∈ range T, ∑ i ∈ range (n + 1), u i * g s i) ≤
      (x n - x 0) * Real.log 2 / η +
        (η / 8) * ∑ s ∈ range T, spatialEnergy x (g s) n +
        ∑ s ∈ range T, D s * spatialVariation (g s) n := by
  have hideal := ideal_cpeFTRL_regret_le g u T hη hx hu0 hu1
  have htrans :
      (∑ s ∈ range T,
        ∑ i ∈ range (n + 1), finitePolicy x (ftrlScore η g s) (w s) (z s) n i * g s i) -
      (∑ s ∈ range T,
        ∑ i ∈ range (n + 1), cpePolicy x (ftrlScore η g s) n i * g s i) ≤
      ∑ s ∈ range T, D s * spatialVariation (g s) n := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun s hs ↦
      (le_abs_self _).trans
        (policy_transport_bound (ftrlScore η g s) (g s) (w s) (z s)
          (hw s (mem_range.mp hs)) hx (hCDF s (mem_range.mp hs)))
  linarith

/-- `L`-Lipschitz finite-randomness CPE-FTRL corollary with optimal rate
`η = √(8 log 2) / (L √T)`. -/
theorem finite_cpeFTRL_regret_le_lipschitz {ι : Type*} [Fintype ι] {x : ℕ → ℝ}
    (g : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (w z : ι → ℝ) {D L : ℝ}
    {n T : ℕ} (hT : 0 < T) (hL : 0 < L)
    (hx : ∀ m < n, x m < x (m + 1))
    (hu0 : ∀ j ≤ n, 0 ≤ u j) (hu1 : ∑ j ∈ range (n + 1), u j = 1)
    (hw : w ∈ simplex ι)
    (hCDF : ∀ r : ℝ, |cdf w z r - Real.sigmoid r| ≤ D)
    (hlip : ∀ s < T, ∀ i < n, |g s (i + 1) - g s i| ≤ L * (x (i + 1) - x i)) :
    let η := Real.sqrt (8 * Real.log 2) / (L * Real.sqrt T)
    let S := x n - x 0
    (∑ s ∈ range T,
      ∑ i ∈ range (n + 1), finitePolicy x (ftrlScore η g s) w z n i * g s i) -
        (∑ s ∈ range T, ∑ i ∈ range (n + 1), u i * g s i) ≤
      L * S * Real.sqrt ((T : ℝ) * Real.log 2 / 2) + L * S * (T : ℝ) * D := by
  intro η S
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hη : 0 < η := by dsimp [η]; positivity
  have hreg := finite_cpeFTRL_regret_le g u (fun _ ↦ w) (fun _ ↦ z) (fun _ ↦ D)
    T hη hx hu0 hu1 (fun _ _ ↦ hw) (fun _ _ ↦ hCDF)
  have hE : ∑ s ∈ range T, spatialEnergy x (g s) n ≤ (T : ℝ) * (L ^ 2 * S) :=
    (sum_le_sum fun s hs ↦ spatialEnergy_le_of_lipschitz hx hL.le (hlip s (mem_range.mp hs))).trans
      (by rw [sum_const, card_range, nsmul_eq_mul])
  have hV : ∑ s ∈ range T, D * spatialVariation (g s) n ≤ L * S * (T : ℝ) * D := by
    have hD : 0 ≤ D := (abs_nonneg _).trans (hCDF 0)
    calc
      _ ≤ ∑ _s ∈ range T, (D * (L * S)) :=
        sum_le_sum fun s hs ↦
          mul_le_mul_of_nonneg_left (spatialVariation_le_of_lipschitz (hlip s (mem_range.mp hs))) hD
      _ = (T : ℝ) * (D * (L * S)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ = L * S * (T : ℝ) * D := by ring
  have hrate : S * Real.log 2 / η + (η / 8) * ((T : ℝ) * (L ^ 2 * S)) =
      L * S * Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
    have hsqrt8 : Real.sqrt (8 * Real.log 2) ^ 2 = 8 * Real.log 2 :=
      Real.sq_sqrt (by positivity)
    have hsqrtT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTp.le
    have hhalf : Real.sqrt (8 * Real.log 2) * Real.sqrt (T : ℝ) =
        4 * Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 8 * Real.log 2)]
      rw [show (8 * Real.log 2) * (T : ℝ) = 16 * ((T : ℝ) * Real.log 2 / 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    have hpos8 : 0 < Real.sqrt (8 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
    have hposT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTp
    have h1 : S * Real.log 2 / η =
        L * S * (Real.sqrt (8 * Real.log 2) * Real.sqrt (T : ℝ)) / 8 := by
      dsimp [η]
      field_simp [hL.ne', hpos8.ne', hposT.ne']
      rw [mul_comm (Real.log 2) 8, hsqrt8]
      ring
    have h2 : (η / 8) * ((T : ℝ) * (L ^ 2 * S)) =
        L * S * (Real.sqrt (8 * Real.log 2) * Real.sqrt (T : ℝ)) / 8 := by
      dsimp [η]
      field_simp [hL.ne', hpos8.ne', hposT.ne']
      rw [hsqrtT]
    rw [h1, h2, hhalf]
    ring
  linarith [mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ η / 8)]

/-- Standard logistic density `σ'(z) = σ(z) (1 - σ(z))`. -/
noncomputable def logisticPDF (z : ℝ) : ℝ :=
  Real.sigmoid z * (1 - Real.sigmoid z)

theorem logisticPDF_nonneg (z : ℝ) : 0 ≤ logisticPDF z :=
  mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z))

private theorem hasDerivAt_sigmoid_pdf (z : ℝ) :
    HasDerivAt Real.sigmoid (logisticPDF z) z := by
  have hd := (differentiable_sigmoid z).hasDerivAt
  rw [Real.deriv_sigmoid] at hd
  exact hd

private theorem tendsto_sigmoid_atBot : Tendsto Real.sigmoid atBot (𝓝 0) := by
  have h : Tendsto (fun z : ℝ ↦ 1 + Real.exp (-z)) atBot atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  change Tendsto (fun z : ℝ ↦ (1 + Real.exp (-z))⁻¹) atBot (𝓝 0)
  exact tendsto_inv_atTop_zero.comp h

/-- The logistic density integrates to `Real.sigmoid r` on `(-∞, r]`. -/
theorem integral_logisticPDF_Iic (r : ℝ) :
    ∫ z in Set.Iic r, logisticPDF z = Real.sigmoid r := by
  have hcont : Continuous Real.sigmoid := by
    change Continuous fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹
    exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      (fun x ↦ (add_pos zero_lt_one (Real.exp_pos (-x))).ne')
  have hcont_pdf : Continuous logisticPDF :=
    hcont.mul (continuous_const.sub hcont)
  have hint : IntegrableOn logisticPDF (Set.Iic r) := by
    apply MeasureTheory.integrableOn_Iic_of_intervalIntegral_norm_bounded (Real.sigmoid r) r
      (fun a ↦ hcont_pdf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      Filter.tendsto_id
    refine Filter.Eventually.of_forall fun a ↦ ?_
    by_cases ha : a ≤ r
    · have hnorm :
          (∫ x in a..r, ‖logisticPDF x‖) = ∫ x in a..r, logisticPDF x := by
        apply intervalIntegral.integral_congr
        intro x _
        exact Real.norm_of_nonneg (logisticPDF_nonneg x)
      dsimp only [id]
      rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_sigmoid_pdf x)
        (hcont_pdf.intervalIntegrable a r)]
      linarith [Real.sigmoid_nonneg a]
    · have hle : r ≤ a := le_of_not_ge ha
      have hnonpos : (∫ x in a..r, ‖logisticPDF x‖) ≤ 0 := by
        rw [intervalIntegral.integral_symm]
        exact neg_nonpos.mpr
          (intervalIntegral.integral_nonneg hle fun x _ ↦ norm_nonneg _)
      exact hnonpos.trans (Real.sigmoid_nonneg r)
  have h := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun z _ ↦ hasDerivAt_sigmoid_pdf z) hint tendsto_sigmoid_atBot
  simpa using h

/-- Generalized varying-discrepancy CDF transfer for the recursive two-action
scalar-FPL model (generalizing `CDFTransfer.abs_expectedRegret_sub_le` to arbitrary
finite horizons with a different finite law `(w t, z t)` and discrepancy `D t` per round). -/
noncomputable def expectedLossVarying {ι : Type*} [Fintype ι] (η : ℝ) :
    ℝ → List (((ι → ℝ) × (ι → ℝ)) × ℝ) → ℝ
  | _, [] => 0
  | s, ((w, z), d) :: rest =>
      roundLoss w z η s d + expectedLossVarying η (s + d) rest

theorem abs_expectedLossVarying_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] (η : ℝ)
    (s : ℝ) :
    ∀ (ls : List (((ι → ℝ) × (ι → ℝ)) × ℝ)) (ms : List (((κ → ℝ) × (κ → ℝ)) × ℝ))
      (Ds : List ℝ),
    ls.map Prod.snd = ms.map Prod.snd →
    ls.length = Ds.length →
    (∀ (i : ℕ) (hi : i < ls.length) (hm : i < ms.length) (hd : i < Ds.length),
      ∀ r : ℝ, |cdf (ls[i].1.1) (ls[i].1.2) r - cdf (ms[i].1.1) (ms[i].1.2) r| ≤ Ds[i]) →
    |expectedLossVarying η s ls - expectedLossVarying η s ms| ≤
      ((Ds.zip (ls.map Prod.snd)).map fun p : ℝ × ℝ ↦ p.1 * |p.2|).sum
  | [], [], [], _, _, _ => by simp [expectedLossVarying]
  | ((w, z), d) :: ls, ((v, u), d') :: ms, D :: Ds, hd, hlen, hCDF => by
    simp only [List.map_cons, List.cons.injEq] at hd
    rcases hd with ⟨rfl, hd_rest⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h0 := hCDF 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hstep : |roundLoss w z η s d - roundLoss v u η s d| ≤ D * |d| :=
      abs_roundLoss_sub_le w z v u D η s d h0
    have hrest := abs_expectedLossVarying_sub_le η (s + d) ls ms Ds hd_rest hlen
      (fun i hi hm hd' ↦ hCDF (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hm)
        (Nat.succ_lt_succ hd'))
    simp only [expectedLossVarying, List.map_cons, List.zip_cons_cons, List.sum_cons]
    calc
      |roundLoss w z η s d + expectedLossVarying η (s + d) ls -
        (roundLoss v u η s d + expectedLossVarying η (s + d) ms)| =
          |(roundLoss w z η s d - roundLoss v u η s d) +
            (expectedLossVarying η (s + d) ls - expectedLossVarying η (s + d) ms)| := by
        congr 1; ring
      _ ≤ |roundLoss w z η s d - roundLoss v u η s d| +
          |expectedLossVarying η (s + d) ls - expectedLossVarying η (s + d) ms| :=
        abs_add_le _ _
      _ ≤ D * |d| + ((Ds.zip (ls.map Prod.snd)).map fun p : ℝ × ℝ ↦ p.1 * |p.2|).sum :=
        add_le_add hstep hrest

end OptimizationDynamics.LogisticCPEFTRL
