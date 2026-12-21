/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sleeping experts multiplicative weights

This module formalizes the Freund–Schapire–Singer–Warmuth multiplicative-weights algorithm for
waking/sleeping experts over *arbitrary* (finite or countable) index types `ι` equipped with a
strictly positive summable prior `π : ι → ℝ` (`∑' i, π i = 1`):

* At round `n`, a finite nonempty (or empty) subset `A n : Finset ι` of experts is awake.
* The algorithm predicts with the normalized active weights `p_n(i) = w_n(i) / ∑_{j ∈ A n} w_n(j)`
  and suffers conditional loss `L_n = ∑_{j ∈ A n} p_n(j) ℓ_n(j)`.
* Awake experts update by `w_{n+1}(i) = (Z_n^A / Z_{n+1}^A) w_n(i) exp(-η ℓ_n(i))`, preserving the
  global normalization `∑' i, w_n(i) = 1` identically while leaving sleeping experts unchanged.

Main results:

* `sleeping_experts_prior_regret_le`: exact per-expert regret bound
  `∑_{n < T, i ∈ A n} (L_n - ℓ_n i) ≤ log(1 / π i) / η + η T_i / 8` depending only on the active
  round count `T_i = #{n < T | i ∈ A n}` (for any finite or countable expert family `ι`).
* `sleeping_experts_prior_sqrt_regret_le`: optimized `η = √(8 log(1 / π i) / T_i)` yielding
  `√(T_i log(1 / π i) / 2)`.
* `sleeping_experts_uniform_regret_le` and `sleeping_experts_uniform_sqrt_regret_le`: finite
  uniform-prior specialization `O(√(T_i log |ι|))`.
* `sleeping_experts_multiplicative_loss_le`: exact multiplicative-loss bound in terms of
  `1 - exp(-η)`.

## References

* [freund1997] for multiplicative-weights / Hedge loss bounds.
* [cesabianchi2006] for sleeping experts and specialization to finite sets.
-/

@[expose] public section

open Finset
open scoped Topology

namespace OptimizationDynamics.OnlineLearning

section Helpers

/-- Exact Hoeffding MGF bound for a `[0, 1]`-valued convex combination:
`∑ i ∈ s, p i * exp(-η * ℓ i) ≤ exp(-η * (∑ i ∈ s, p i * ℓ i) + η² / 8)`. -/
private theorem sum_mul_exp_neg_le_hoeffding {ι : Type*} {s : Finset ι} {p ℓ : ι → ℝ} {η : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hℓ : ∀ i ∈ s, ℓ i ∈ Set.Icc (0 : ℝ) 1) (hη : 0 ≤ η) :
    ∑ i ∈ s, p i * Real.exp (-η * ℓ i) ≤
      Real.exp (-η * (∑ i ∈ s, p i * ℓ i) + η ^ 2 / 8) := by
  set m : ℝ := ∑ i ∈ s, p i * ℓ i
  have hm0 : 0 ≤ m := sum_nonneg fun i hi ↦ mul_nonneg (hp_nn i hi) (hℓ i hi).1
  have hm1 : m ≤ 1 := by
    calc m ≤ ∑ i ∈ s, p i * 1 :=
          sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hℓ i hi).2 (hp_nn i hi)
      _ = 1 := by simpa only [mul_one] using hp_sum
  have hchord : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-η * t) ≤ (1 - t) + t * Real.exp (-η) := fun t ht ↦ by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm (-η)] using h
  have hstep1 : ∑ i ∈ s, p i * Real.exp (-η * ℓ i) ≤ (1 - m) + m * Real.exp (-η) := by
    calc ∑ i ∈ s, p i * Real.exp (-η * ℓ i)
        ≤ ∑ i ∈ s, p i * ((1 - ℓ i) + ℓ i * Real.exp (-η)) :=
          sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hchord _ (hℓ i hi)) (hp_nn i hi)
      _ = (∑ i ∈ s, p i) - (∑ i ∈ s, p i * ℓ i) + (∑ i ∈ s, p i * ℓ i) * Real.exp (-η) := by
          simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, sum_mul]
          congr 1; exact sum_congr rfl fun i _ ↦ by ring
      _ = (1 - m) + m * Real.exp (-η) := by rw [hp_sum]
  -- Prove `log((1 - m) + m exp(-η)) + m η - η² / 8 ≤ 0` for all `η ≥ 0`.
  have hden : ∀ x : ℝ, 0 < (1 - m) + m * Real.exp (-x) := fun x ↦ by
    have he : 0 < Real.exp (-x) := Real.exp_pos (-x)
    rcases eq_or_lt_of_le hm1 with hm_eq | hlt
    · rw [hm_eq]; simp [he]
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hm0 he.le)
  let φ : ℝ → ℝ := fun x ↦ Real.log ((1 - m) + m * Real.exp (-x)) + m * x - x ^ 2 / 8
  let q : ℝ → ℝ := fun x ↦ m * Real.exp (-x) / ((1 - m) + m * Real.exp (-x))
  have hdφ : ∀ x : ℝ, HasDerivAt φ (m - q x - x / 4) x := fun x ↦ by
    have hg : HasDerivAt (fun t ↦ (1 - m) + m * Real.exp (-t)) (-(m * Real.exp (-x))) x := by
      have h1 := (hasDerivAt_neg x).exp.const_mul m
      simpa only [mul_neg, mul_one] using h1.const_add (1 - m)
    have hl := hg.log (hden x).ne'
    have hlin : HasDerivAt (fun t ↦ m * t) m x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul m
    have hquad : HasDerivAt (fun t ↦ t ^ 2 / 8) (x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 8 using 1; ring
    convert (hl.add hlin).sub hquad using 1
    simp only [q]; ring
  have hdφ' : ∀ x : ℝ, HasDerivAt (fun t ↦ m - q t - t / 4) (q x * (1 - q x) - 1 / 4) x :=
    fun x ↦ by
      have he : HasDerivAt (fun t ↦ m * Real.exp (-t)) (-(m * Real.exp (-x))) x := by
        simpa only [mul_neg, mul_one] using (hasDerivAt_neg x).exp.const_mul m
      have hg : HasDerivAt (fun t ↦ (1 - m) + m * Real.exp (-t)) (-(m * Real.exp (-x))) x :=
        he.const_add (1 - m)
      have hq := he.div hg (hden x).ne'
      have hlin : HasDerivAt (fun t ↦ t / 4) (1 / 4) x := by
        simpa using (hasDerivAt_id' x).div_const 4
      convert ((hasDerivAt_const x m).sub hq).sub hlin using 1
      simp only [q]; field_simp [(hden x).ne']; ring
  have hanti' : AntitoneOn (fun t ↦ m - q t - t / 4) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hdφ' x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdφ' x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by
        rw [(hdφ' x).deriv]
        nlinarith [sq_nonneg (2 * q x - 1)])
  have hφ'_le : ∀ x ∈ Set.Ici (0 : ℝ), m - q x - x / 4 ≤ 0 := fun x hx ↦ by
    have h0 := hanti' (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
    have hq0 : q 0 = m := by simp [q]
    simp only [hq0, sub_self, zero_div] at h0
    exact h0
  have hanti : AntitoneOn φ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hdφ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdφ x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hdφ x).deriv]
        exact hφ'_le x (interior_subset hx))
  have hφ_le : φ η ≤ 0 := by
    have h0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hη hη
    have hφ0 : φ 0 = 0 := by simp [φ]
    linarith
  have hexp : (1 - m) + m * Real.exp (-η) ≤ Real.exp (-η * m + η ^ 2 / 8) := by
    have hlog : Real.log ((1 - m) + m * Real.exp (-η)) ≤ -η * m + η ^ 2 / 8 := by
      dsimp only [φ] at hφ_le; linarith
    simpa only [Real.exp_log (hden η)] using Real.exp_le_exp.mpr hlog
  exact hstep1.trans hexp

end Helpers

section SleepingWeights

variable {ι : Type*} [DecidableEq ι]

/-- Active weight mass `Z_n^A = ∑_{j ∈ A n} w_n(j)`. -/
def activeMass (w : ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ j ∈ A, w j

/-- Normalized active distribution `p_n(i) = w_n(i) / ∑_{j ∈ A n} w_n(j)`. -/
noncomputable def activeDist (w : ι → ℝ) (A : Finset ι) (i : ι) : ℝ :=
  w i / activeMass w A

/-- Conditional expected loss `L_n = ∑_{j ∈ A n} p_n(j) ℓ_n(j)` on the awake set `A n`
(`0` when `A n = ∅`). -/
noncomputable def sleepingLoss (w : ι → ℝ) (A : Finset ι) (ℓ : ι → ℝ) : ℝ :=
  if A.Nonempty then ∑ j ∈ A, activeDist w A j * ℓ j else 0

/-- One step of the Freund–Schapire–Singer–Warmuth sleeping-experts update: awake experts are
multiplied by `exp(-η ℓ_n(i))` and renormalized to preserve the total weight of `A n`, while
sleeping experts retain their weights unchanged. -/
noncomputable def sleepingUpdate (η : ℝ) (A : Finset ι) (ℓ w : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ A then
    (activeMass w A / (∑ j ∈ A, w j * Real.exp (-η * ℓ j))) * (w i * Real.exp (-η * ℓ i))
  else w i

/-- Sleeping-experts weight trajectory starting from prior `π : ι → ℝ`. -/
noncomputable def sleepingWeight (η : ℝ) (π : ι → ℝ) (A : ℕ → Finset ι) (ℓ : ℕ → ι → ℝ) :
    ℕ → ι → ℝ
  | 0 => π
  | n + 1 => sleepingUpdate η (A n) (ℓ n) (sleepingWeight η π A ℓ n)

attribute [nolint provenance taxonomy] sleepingWeight.eq_def

/-- Conditional loss suffered by the sleeping-experts learner at round `n`. -/
noncomputable def sleepingRoundLoss (η : ℝ) (π : ι → ℝ) (A : ℕ → Finset ι) (ℓ : ℕ → ι → ℝ)
    (n : ℕ) : ℝ :=
  sleepingLoss (sleepingWeight η π A ℓ n) (A n) (ℓ n)

/-- Active round count `T_i = #{n < T | i ∈ A n}` for expert `i`. -/
def activeCount (A : ℕ → Finset ι) (T : ℕ) (i : ι) : ℕ :=
  ((range T).filter fun n ↦ i ∈ A n).card

private theorem sleepingWeight_pos_all {η : ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : ℕ → Finset ι) (ℓ : ℕ → ι → ℝ) (n : ℕ) :
    ∀ i, 0 < sleepingWeight η π A ℓ n i := by
  induction n with
  | zero => exact hπ
  | succ n ih =>
    intro i
    simp only [sleepingWeight, sleepingUpdate]
    split_ifs with hi
    · have hM : 0 < activeMass (sleepingWeight η π A ℓ n) (A n) :=
        sum_pos (fun j _ ↦ ih j) ⟨i, hi⟩
      have hD : 0 < ∑ j ∈ A n, sleepingWeight η π A ℓ n j * Real.exp (-η * ℓ n j) :=
        sum_pos (fun j _ ↦ mul_pos (ih j) (Real.exp_pos _)) ⟨i, hi⟩
      exact mul_pos (div_pos hM hD) (mul_pos (ih i) (Real.exp_pos _))
    · exact ih i

private theorem sleepingUpdate_sum_eq {η : ℝ} {A : Finset ι} {ℓ w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    ∑ i ∈ A, sleepingUpdate η A ℓ w i = ∑ i ∈ A, w i := by
  by_cases hne : A.Nonempty
  · have hD : 0 < ∑ j ∈ A, w j * Real.exp (-η * ℓ j) :=
      sum_pos (fun j _ ↦ mul_pos (hw j) (Real.exp_pos _)) hne
    calc ∑ i ∈ A, sleepingUpdate η A ℓ w i
        = ∑ i ∈ A, (activeMass w A / (∑ j ∈ A, w j * Real.exp (-η * ℓ j))) *
            (w i * Real.exp (-η * ℓ i)) :=
          sum_congr rfl fun i hi ↦ by simp [sleepingUpdate, hi]
      _ = (activeMass w A / (∑ j ∈ A, w j * Real.exp (-η * ℓ j))) *
            ∑ i ∈ A, w i * Real.exp (-η * ℓ i) := by rw [← mul_sum]
      _ = activeMass w A := div_mul_cancel₀ _ hD.ne'
      _ = ∑ i ∈ A, w i := rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem sleepingWeight_summable_and_tsum_one {η : ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1)
    (A : ℕ → Finset ι) (ℓ : ℕ → ι → ℝ) (n : ℕ) :
    Summable (sleepingWeight η π A ℓ n) ∧ ∑' i, sleepingWeight η π A ℓ n i = 1 := by
  induction n with
  | zero => exact ⟨hπ_sum, hπ_one⟩
  | succ n ih =>
    let d : ι → ℝ := fun i ↦
      sleepingWeight η π A ℓ (n + 1) i - sleepingWeight η π A ℓ n i
    have hsupp : ∀ i, i ∉ A n → d i = 0 := fun i hi ↦ by
      simp [d, sleepingWeight, sleepingUpdate, hi]
    have hd_sum : Summable d := summable_of_ne_finset_zero hsupp
    have hd_tsum : ∑' i, d i = 0 := by
      rw [tsum_eq_sum hsupp]
      simp only [d, sum_sub_distrib, sleepingWeight]
      rw [sleepingUpdate_sum_eq (sleepingWeight_pos_all hπ A ℓ n), sub_self]
    have heq : sleepingWeight η π A ℓ (n + 1) = fun i ↦ sleepingWeight η π A ℓ n i + d i :=
      funext fun i ↦ by simp [d]
    rw [heq]
    exact ⟨ih.1.add hd_sum, by rw [ih.1.tsum_add hd_sum, ih.2, hd_tsum, add_zero]⟩

private theorem sleepingWeight_le_one {η : ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1)
    (A : ℕ → Finset ι) (ℓ : ℕ → ι → ℝ) (n : ℕ) (i : ι) :
    sleepingWeight η π A ℓ n i ≤ 1 := by
  obtain ⟨hs, ht⟩ := sleepingWeight_summable_and_tsum_one (η := η) hπ hπ_sum hπ_one A ℓ n
  calc sleepingWeight η π A ℓ n i
      ≤ ∑' j, sleepingWeight η π A ℓ n j :=
        hs.le_tsum i fun j _ ↦ (sleepingWeight_pos_all hπ A ℓ n j).le
    _ = 1 := ht

/-- **Sleeping-experts prior-weighted regret bound (finite or countable families).** For any
index type `ι`, any strictly positive summable prior `π : ι → ℝ` with `∑' i, π i = 1`, any
sequence of finite awake sets `A : ℕ → Finset ι`, losses `ℓ : ℕ → ι → ℝ` in `[0, 1]`, step size
`η > 0`, horizon `T : ℕ`, and expert `i : ι`:
`∑_{n < T, i ∈ A n} (L_n - ℓ_n i) ≤ log(1 / π i) / η + η * T_i / 8`,
where `T_i = activeCount A T i` is the number of rounds in which expert `i` is awake.

Adapted from [freund1997] and [cesabianchi2006]: differs from the sources by supporting arbitrary
(possibly countably infinite) expert families via a summable prior `π` and proving the exact
per-expert `η T_i / 8` Hoeffding variance term. -/
@[main_result, cite freund1997 "Theorem 2, sleeping experts generalization" (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "log(1 / π i) / η + η T_i / 8")]
theorem sleeping_experts_prior_regret_le {η : ℝ} (hη : 0 < η) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1)
    (A : ℕ → Finset ι) {ℓ : ℕ → ι → ℝ} (hℓ : ∀ n i, ℓ n i ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (i : ι) :
    ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
        (sleepingRoundLoss η π A ℓ n - ℓ n i) ≤
      Real.log (1 / π i) / η + η * (activeCount A T i : ℝ) / 8 := by
  have hstep : ∀ n : ℕ,
      Real.log (sleepingWeight η π A ℓ n i) - Real.log (sleepingWeight η π A ℓ (n + 1) i) ≤
        if i ∈ A n then η * (ℓ n i - sleepingRoundLoss η π A ℓ n) + η ^ 2 / 8 else 0 := by
    intro n
    set w := sleepingWeight η π A ℓ n
    have hw := sleepingWeight_pos_all (η := η) hπ A ℓ n
    by_cases hi : i ∈ A n
    · simp only [hi, ite_true, sleepingWeight, sleepingUpdate]
      have hne : (A n).Nonempty := ⟨i, hi⟩
      have hM : 0 < activeMass w (A n) := sum_pos (fun j _ ↦ hw j) hne
      have hD : 0 < ∑ j ∈ A n, w j * Real.exp (-η * ℓ n j) :=
        sum_pos (fun j _ ↦ mul_pos (hw j) (Real.exp_pos _)) hne
      have hratio : (∑ j ∈ A n, w j * Real.exp (-η * ℓ n j)) / activeMass w (A n) =
          ∑ j ∈ A n, activeDist w (A n) j * Real.exp (-η * ℓ n j) := by
        simp only [sum_div, activeDist, mul_div_right_comm]
      have hp_nn : ∀ j ∈ A n, 0 ≤ activeDist w (A n) j := fun j _ ↦
        div_nonneg (hw j).le hM.le
      have hp_sum : ∑ j ∈ A n, activeDist w (A n) j = 1 := by
        simp only [activeDist, ← sum_div]
        exact div_self hM.ne'
      have hhoeff := sum_mul_exp_neg_le_hoeffding hp_nn hp_sum (fun j _ ↦ hℓ n j) hη.le
      have hL_eq : sleepingRoundLoss η π A ℓ n = ∑ j ∈ A n, activeDist w (A n) j * ℓ n j := by
        simp only [sleepingRoundLoss, sleepingLoss, hne, ite_true, w]
      have hlog_eq : Real.log (w i) -
          Real.log ((activeMass w (A n) / ∑ j ∈ A n, w j * Real.exp (-η * ℓ n j)) *
            (w i * Real.exp (-η * ℓ n i))) =
          Real.log ((∑ j ∈ A n, w j * Real.exp (-η * ℓ n j)) / activeMass w (A n)) +
            η * ℓ n i := by
        rw [Real.log_mul (div_pos hM hD).ne' (mul_pos (hw i) (Real.exp_pos _)).ne',
          Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_div hM.ne' hD.ne', Real.log_div hD.ne' hM.ne']
        ring
      rw [hlog_eq, hratio, hL_eq]
      have hlog_le : Real.log (∑ j ∈ A n, activeDist w (A n) j * Real.exp (-η * ℓ n j)) ≤
          -η * (∑ j ∈ A n, activeDist w (A n) j * ℓ n j) + η ^ 2 / 8 := by
        have hpos : 0 < ∑ j ∈ A n, activeDist w (A n) j * Real.exp (-η * ℓ n j) :=
          sum_pos (fun j _ ↦ mul_pos (div_pos (hw j) hM) (Real.exp_pos _)) hne
        simpa only [Real.log_exp] using Real.log_le_log hpos hhoeff
      linarith
    · simp [hi, sleepingWeight, sleepingUpdate, w]
  have htele : ∀ M : ℕ,
      Real.log (π i) - Real.log (sleepingWeight η π A ℓ M i) ≤
        ∑ n ∈ (range M).filter (fun n ↦ i ∈ A n),
          (η * (ℓ n i - sleepingRoundLoss η π A ℓ n) + η ^ 2 / 8) := fun M ↦ by
    induction M with
    | zero => simp [sleepingWeight]
    | succ M ih =>
      rw [range_add_one, filter_insert]
      have hs := hstep M
      by_cases hi : i ∈ A M
      · simp only [hi, ite_true, sum_insert (show M ∉ (range M).filter (fun n ↦ i ∈ A n) by
          simp)] at hs ⊢
        linarith
      · simp only [hi, ite_false] at hs ⊢
        linarith
  have hlogT : Real.log (sleepingWeight η π A ℓ T i) ≤ 0 :=
    Real.log_nonpos (sleepingWeight_pos_all hπ A ℓ T i).le
      (sleepingWeight_le_one hπ hπ_sum hπ_one A ℓ T i)
  have hbound : η * ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
        (sleepingRoundLoss η π A ℓ n - ℓ n i) ≤
      Real.log (1 / π i) + η ^ 2 * (activeCount A T i : ℝ) / 8 := by
    have h1 := htele T
    have hrew : ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
          (η * (ℓ n i - sleepingRoundLoss η π A ℓ n) + η ^ 2 / 8) =
        -(η * ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
            (sleepingRoundLoss η π A ℓ n - ℓ n i)) +
          η ^ 2 * (activeCount A T i : ℝ) / 8 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, activeCount]
      have hneg : ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
            (ℓ n i - sleepingRoundLoss η π A ℓ n) =
          -∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
            (sleepingRoundLoss η π A ℓ n - ℓ n i) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun n _ ↦ by ring
      rw [hneg]; ring
    rw [hrew] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hmul : η * (Real.log (1 / π i) / η + η * (activeCount A T i : ℝ) / 8) =
      Real.log (1 / π i) + η ^ 2 * (activeCount A T i : ℝ) / 8 := by
    field_simp [hη.ne']
  exact (mul_le_mul_iff_right₀ hη).mp (by linarith)

/-- **Optimized `O(√(T_i log(1 / π i)))` sleeping-experts regret bound.** Setting
`η = √(8 log(1 / π i) / T_i)` when `T_i > 0` and `π i < 1` gives
`∑_{n < T, i ∈ A n} (L_n - ℓ_n i) ≤ √(T_i log(1 / π i) / 2)`.

Adapted from [freund1997] and [cesabianchi2006]: differs from the sources by supporting countable
expert families via `π`. -/
@[main_result, cite freund1997 "Theorem 2, sleeping experts rate" (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "√(T_i log(1 / π i) / 2)")]
theorem sleeping_experts_prior_sqrt_regret_le {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1)
    (A : ℕ → Finset ι) {ℓ : ℕ → ι → ℝ} (hℓ : ∀ n i, ℓ n i ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (i : ι) (hπ_lt : π i < 1) (hTi : 0 < activeCount A T i) :
    let η := Real.sqrt (8 * Real.log (1 / π i) / (activeCount A T i : ℝ))
    ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
        (sleepingRoundLoss η π A ℓ n - ℓ n i) ≤
      Real.sqrt ((activeCount A T i : ℝ) * Real.log (1 / π i) / 2) := by
  intro η
  have hlog_pos : 0 < Real.log (1 / π i) :=
    Real.log_pos ((one_lt_div (hπ i)).mpr hπ_lt)
  have hT_pos : (0 : ℝ) < (activeCount A T i : ℝ) := Nat.cast_pos.mpr hTi
  have hη : 0 < η := by positivity
  have h := sleeping_experts_prior_regret_le hη hπ hπ_sum hπ_one A hℓ T i
  have heq : Real.log (1 / π i) / η + η * (activeCount A T i : ℝ) / 8 =
      Real.sqrt ((activeCount A T i : ℝ) * Real.log (1 / π i) / 2) := by
    have h1 : η * η = 8 * Real.log (1 / π i) / (activeCount A T i : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsq_lhs : (Real.log (1 / π i) / η + η * (activeCount A T i : ℝ) / 8) ^ 2 =
        (activeCount A T i : ℝ) * Real.log (1 / π i) / 2 := by
      have hterm1 : Real.log (1 / π i) / η = η * (activeCount A T i : ℝ) / 8 := by
        field_simp [hη.ne', hT_pos.ne']
        rw [sq, h1]
        field_simp [hT_pos.ne']
      rw [hterm1]
      have : (η * (activeCount A T i : ℝ) / 8 + η * (activeCount A T i : ℝ) / 8) ^ 2 =
          (η * η) * (activeCount A T i : ℝ) ^ 2 / 16 := by ring
      rw [this, h1]
      field_simp [hT_pos.ne']
      ring
    have hnn : 0 ≤ Real.log (1 / π i) / η + η * (activeCount A T i : ℝ) / 8 := by positivity
    rw [← Real.sqrt_sq hnn, hsq_lhs]
  exact h.trans_eq heq

/-- **Finite uniform-prior sleeping-experts `O(√(T_i log |ι|))` regret bound.** Specializing
`sleeping_experts_prior_sqrt_regret_le` to a finite expert set `ι` with `|ι| ≥ 2` and uniform
prior `π i = 1 / |ι|`.

Adapted from [freund1997] and [cesabianchi2006]: differs from the sources by obtaining the exact
per-expert active-time dependence `√(T_i log |ι| / 2)`. -/
@[main_result, cite cesabianchi2006 "Sleeping experts" (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "√(T_i log |ι| / 2)")]
theorem sleeping_experts_uniform_sqrt_regret_le [Fintype ι] (hcard : 1 < Fintype.card ι)
    (A : ℕ → Finset ι) {ℓ : ℕ → ι → ℝ} (hℓ : ∀ n i, ℓ n i ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (i : ι) (hTi : 0 < activeCount A T i) :
    let π : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
    let η := Real.sqrt (8 * Real.log (Fintype.card ι : ℝ) / (activeCount A T i : ℝ))
    ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
        (sleepingRoundLoss η π A ℓ n - ℓ n i) ≤
      Real.sqrt ((activeCount A T i : ℝ) * Real.log (Fintype.card ι : ℝ) / 2) := by
  intro π η
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hπ : ∀ j : ι, 0 < π j := fun _ ↦ inv_pos.mpr hpos
  have hπ_sum : Summable π := (hasSum_fintype π).summable
  have hπ_one : ∑' j : ι, π j = 1 := by
    rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hπ_lt : π i < 1 := by
    have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    exact inv_lt_one_of_one_lt₀ h1
  simpa only [π, one_div, inv_inv] using
    sleeping_experts_prior_sqrt_regret_le hπ hπ_sum hπ_one A hℓ T i hπ_lt hTi

/-- **Freund–Schapire–Singer–Warmuth multiplicative loss bound for sleeping experts.** Using the
chord bound `exp(-η t) ≤ 1 - (1 - exp(-η)) t` on `[0, 1]`, for every expert `i` and every `η : ℝ`,
`(1 - exp(-η)) * ∑_{n < T, i ∈ A n} L_n ≤ η * ∑_{n < T, i ∈ A n} ℓ_n i + log(1 / π i)`.

Adapted from [freund1997], Theorem 2: differs from the source by restricting updates and losses to
each expert's awake rounds `A n` under a summable prior `π`. -/
@[main_result, cite freund1997 "Theorem 2, Hedge loss bound" (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "Multiplicative loss bound with log(1 / π i)")]
theorem sleeping_experts_multiplicative_loss_le {η : ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1)
    (A : ℕ → Finset ι) {ℓ : ℕ → ι → ℝ} (hℓ : ∀ n i, ℓ n i ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (i : ι) :
    (1 - Real.exp (-η)) * ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
        sleepingRoundLoss η π A ℓ n ≤
      η * (∑ n ∈ (range T).filter (fun n ↦ i ∈ A n), ℓ n i) + Real.log (1 / π i) := by
  set c := 1 - Real.exp (-η)
  have hchord : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp (-η * t) ≤ 1 - c * t := fun t ht ↦ by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [mul_comm (-η)]; dsimp only [c]; linarith
  have hstep : ∀ n : ℕ,
      Real.log (sleepingWeight η π A ℓ n i) - Real.log (sleepingWeight η π A ℓ (n + 1) i) ≤
        if i ∈ A n then η * ℓ n i - c * sleepingRoundLoss η π A ℓ n else 0 := fun n ↦ by
    set w := sleepingWeight η π A ℓ n
    have hw := sleepingWeight_pos_all (η := η) hπ A ℓ n
    by_cases hi : i ∈ A n
    · simp only [hi, ite_true, sleepingWeight, sleepingUpdate]
      have hne : (A n).Nonempty := ⟨i, hi⟩
      have hM : 0 < activeMass w (A n) := sum_pos (fun j _ ↦ hw j) hne
      have hD : 0 < ∑ j ∈ A n, w j * Real.exp (-η * ℓ n j) :=
        sum_pos (fun j _ ↦ mul_pos (hw j) (Real.exp_pos _)) hne
      have hratio : (∑ j ∈ A n, w j * Real.exp (-η * ℓ n j)) / activeMass w (A n) =
          ∑ j ∈ A n, activeDist w (A n) j * Real.exp (-η * ℓ n j) := by
        simp only [sum_div, activeDist, mul_div_right_comm]
      have hp_sum : ∑ j ∈ A n, activeDist w (A n) j = 1 := by
        simp only [activeDist, ← sum_div]; exact div_self hM.ne'
      have hL_eq : sleepingRoundLoss η π A ℓ n = ∑ j ∈ A n, activeDist w (A n) j * ℓ n j := by
        simp only [sleepingRoundLoss, sleepingLoss, hne, ite_true, w]
      have hlog_eq : Real.log (w i) -
          Real.log ((activeMass w (A n) / ∑ j ∈ A n, w j * Real.exp (-η * ℓ n j)) *
            (w i * Real.exp (-η * ℓ n i))) =
          Real.log ((∑ j ∈ A n, w j * Real.exp (-η * ℓ n j)) / activeMass w (A n)) +
            η * ℓ n i := by
        rw [Real.log_mul (div_pos hM hD).ne' (mul_pos (hw i) (Real.exp_pos _)).ne',
          Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_div hM.ne' hD.ne', Real.log_div hD.ne' hM.ne']
        ring
      have hb : ∑ j ∈ A n, activeDist w (A n) j * Real.exp (-η * ℓ n j) ≤
          1 - c * sleepingRoundLoss η π A ℓ n := by
        rw [hL_eq]
        calc ∑ j ∈ A n, activeDist w (A n) j * Real.exp (-η * ℓ n j)
            ≤ ∑ j ∈ A n, activeDist w (A n) j * (1 - c * ℓ n j) :=
              sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hchord _ (hℓ n j))
                (div_nonneg (hw j).le hM.le)
          _ = 1 - c * ∑ j ∈ A n, activeDist w (A n) j * ℓ n j := by
              simp only [mul_sub, mul_one, sum_sub_distrib, hp_sum, mul_sum]
              congr 1; exact sum_congr rfl fun j _ ↦ by ring
      have hlog_le : Real.log ((∑ j ∈ A n, w j * Real.exp (-η * ℓ n j)) / activeMass w (A n)) ≤
          -c * sleepingRoundLoss η π A ℓ n := by
        linarith [Real.log_le_sub_one_of_pos (div_pos hD hM), hratio, hb]
      rw [hlog_eq]; linarith
    · simp [hi, sleepingWeight, sleepingUpdate, w]
  have htele : ∀ M : ℕ,
      Real.log (π i) - Real.log (sleepingWeight η π A ℓ M i) ≤
        ∑ n ∈ (range M).filter (fun n ↦ i ∈ A n),
          (η * ℓ n i - c * sleepingRoundLoss η π A ℓ n) := fun M ↦ by
    induction M with
    | zero => simp [sleepingWeight]
    | succ M ih =>
      rw [range_add_one, filter_insert]
      have hs := hstep M
      by_cases hi : i ∈ A M
      · simp only [hi, ite_true, sum_insert (show M ∉ (range M).filter (fun n ↦ i ∈ A n) by
          simp)] at hs ⊢
        linarith
      · simp only [hi, ite_false] at hs ⊢
        linarith
  have hlogT : Real.log (sleepingWeight η π A ℓ T i) ≤ 0 :=
    Real.log_nonpos (sleepingWeight_pos_all hπ A ℓ T i).le
      (sleepingWeight_le_one hπ hπ_sum hπ_one A ℓ T i)
  have h1 := htele T
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h1
  rw [one_div, Real.log_inv]
  linarith

end SleepingWeights

end OptimizationDynamics.OnlineLearning
