/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ScalarPerturbation
public import OptimizationDynamics.Geometry.OrderedSimplex.LogPartition
import Mathlib.Data.Nat.Log

/-!
# Discrepancy lower bound and certified midpoint quantile tables

Every fixed discrete probability law with at most `M` atoms has CDF discrepancy
at least `1 / (2 * M)` against any continuous CDF (in particular the logistic
CDF `Real.sigmoid`), hence at least `1 / (2 * 2^b)` when generated from `b` fair
random bits.

Conversely, a monotone table certificate checks only the `2M` atom-endpoint
inequalities, and an explicit strictly increasing dyadic rational table with
precision `Nat.clog 2 (64 * M)` certifies discrepancy at most `129 / (256 * M)`,
within `0.78125%` of the lower bound.

This is a lower bound for score-independent fixed perturbation laws, not an
unrestricted lower bound against all online algorithms or history-dependent
randomization. See `docs/research/ordered_learning.md` (roadmap item L-02).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.DiscrepancyLowerBound

open ScalarPerturbation OrderedSimplex

variable {ι : Type*} [Fintype ι]

/-- Left-limit CDF of a discrete law: strict inequality excludes the atom at `r`. -/
noncomputable def leftCdf (w z : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, if z i < r then w i else 0

theorem leftCdf_le_cdf (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℝ) :
    leftCdf w z r ≤ cdf w z r := by
  apply sum_le_sum
  intro i _
  by_cases h : z i < r
  · simp [h, h.le]
  · simp only [h, ↓reduceIte]
    split_ifs <;> linarith [hw i]

theorem cdf_sub_leftCdf (w z : ι → ℝ) (r : ℝ) :
    cdf w z r - leftCdf w z r = ∑ i, if z i = r then w i else 0 := by
  rw [cdf, leftCdf, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hlt : z i < r
  · simp [hlt, hlt.le, hlt.ne]
  · by_cases heq : z i = r
    · simp [heq]
    · have hgt : ¬z i ≤ r := by intro hle; exact heq (le_antisymm hle (le_of_not_gt hlt))
      simp [hlt, heq, hgt]

theorem weight_le_cdf_sub_leftCdf (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) :
    w j ≤ cdf w z (z j) - leftCdf w z (z j) := by
  rw [cdf_sub_leftCdf]
  have h := single_le_sum (f := fun i ↦ if z i = z j then w i else 0)
    (fun i (_ : i ∈ univ) ↦ by split_ifs <;> linarith [hw i]) (mem_univ j)
  simpa using h

/-- An atom of mass `w j` forces discrepancy at least `w j / 2` against any
continuous CDF `F`, using only right-continuous CDF bounds. -/
theorem half_weight_le_of_cdf_bound (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {F : ℝ → ℝ} (hF : Continuous F) {D : ℝ}
    (hCDF : ∀ r, |cdf w z r - F r| ≤ D) (j : ι) :
    w j / 2 ≤ D := by
  suffices h : w j ≤ 2 * D by linarith
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (w j - 2 * D) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont : ContinuousAt F (z j) := hF.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hdist : dist (z j - δ / 2) (z j) < δ := by
    rw [Real.dist_eq, show z j - δ / 2 - z j = -(δ / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  have hFdiff : |F (z j) - F (z j - δ / 2)| < ε := by
    have h1 := hclose hdist
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact h1
  have hjump : w j ≤ cdf w z (z j) - cdf w z (z j - δ / 2) :=
    weight_le_cdf_sub w z hw (by linarith) le_rfl
  have h1 := abs_le.mp (hCDF (z j))
  have h2 := abs_le.mp (hCDF (z j - δ / 2))
  have h3 := abs_le.mp hFdiff.le
  dsimp [ε] at h3
  linarith

/-- Same lower bound stated directly from both one-sided CDF bounds at each atom. -/
theorem half_weight_le_of_two_sided (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : ℝ → ℝ) {D : ℝ}
    (hright : ∀ r, |cdf w z r - F r| ≤ D)
    (hleft : ∀ r, |leftCdf w z r - F r| ≤ D) (j : ι) :
    w j / 2 ≤ D := by
  have hj := weight_le_cdf_sub_leftCdf w z hw j
  have h1 := abs_le.mp (hright (z j))
  have h2 := abs_le.mp (hleft (z j))
  linarith

/-- Every probability vector on a nonempty finite type has an atom of mass at least `1 / |ι|`. -/
theorem exists_heavy_atom [Nonempty ι] (w : ι → ℝ) (hw : w ∈ simplex ι) :
    ∃ j : ι, 1 / (Fintype.card ι : ℝ) ≤ w j := by
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hsum : ∑ i : ι, w i < ∑ _i : ι, (1 / (Fintype.card ι : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ h i)
  rw [hw.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have heq : (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) = 1 := by
    field_simp
  linarith

/-- General `M`-atom discrepancy lower bound (L-02): any fixed discrete probability
law on `ι` differs from any continuous CDF by at least `1 / (2 * card ι)`. -/
theorem discrepancy_lower_bound [Nonempty ι] (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {F : ℝ → ℝ} (hF : Continuous F) {D : ℝ}
    (hCDF : ∀ r, |cdf w z r - F r| ≤ D) :
    1 / (2 * (Fintype.card ι : ℝ)) ≤ D := by
  obtain ⟨j, hj⟩ := exists_heavy_atom w hw
  have hhalf := half_weight_le_of_cdf_bound w z hw.1 hF hCDF j
  have : 1 / (2 * (Fintype.card ι : ℝ)) = (1 / (Fintype.card ι : ℝ)) / 2 := by ring
  linarith

/-- Two-sided version requiring no continuity hypothesis on `F`. -/
theorem discrepancy_lower_bound_two_sided [Nonempty ι] (w z : ι → ℝ) (hw : w ∈ simplex ι)
    (F : ℝ → ℝ) {D : ℝ}
    (hright : ∀ r, |cdf w z r - F r| ≤ D)
    (hleft : ∀ r, |leftCdf w z r - F r| ≤ D) :
    1 / (2 * (Fintype.card ι : ℝ)) ≤ D := by
  obtain ⟨j, hj⟩ := exists_heavy_atom w hw
  have hhalf := half_weight_le_of_two_sided w z hw.1 F hright hleft j
  have : 1 / (2 * (Fintype.card ι : ℝ)) = (1 / (Fintype.card ι : ℝ)) / 2 := by ring
  linarith

/-- Specialization to `b` fair random bits: any table with at most `2^b` atoms has
CDF discrepancy at least `1 / (2 * 2^b)`. -/
theorem discrepancy_lower_bound_bits [Nonempty ι] (w z : ι → ℝ) (hw : w ∈ simplex ι)
    (b : ℕ) (hcard : Fintype.card ι ≤ 2 ^ b)
    {F : ℝ → ℝ} (hF : Continuous F) {D : ℝ}
    (hCDF : ∀ r, |cdf w z r - F r| ≤ D) :
    1 / (2 * (2 : ℝ) ^ b) ≤ D := by
  have h1 := discrepancy_lower_bound w z hw hF hCDF
  have hc : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  exact (div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)).trans h1

private theorem continuous_sigmoid_real : Continuous Real.sigmoid := by
  change Continuous fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
    (fun x ↦ (add_pos zero_lt_one (Real.exp_pos (-x))).ne')

/-- Logistic CDF specialization: continuous target `Real.sigmoid`. -/
theorem logistic_discrepancy_lower_bound [Nonempty ι] (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {D : ℝ} (hCDF : ∀ r, |cdf w z r - Real.sigmoid r| ≤ D) :
    1 / (2 * (Fintype.card ι : ℝ)) ≤ D :=
  discrepancy_lower_bound w z hw continuous_sigmoid_real hCDF

/-- Logistic CDF specialization for `b` fair bits. -/
theorem logistic_discrepancy_lower_bound_bits [Nonempty ι] (w z : ι → ℝ) (hw : w ∈ simplex ι)
    (b : ℕ) (hcard : Fintype.card ι ≤ 2 ^ b)
    {D : ℝ} (hCDF : ∀ r, |cdf w z r - Real.sigmoid r| ≤ D) :
    1 / (2 * (2 : ℝ) ^ b) ≤ D :=
  discrepancy_lower_bound_bits w z hw b hcard continuous_sigmoid_real hCDF

/-- Uniform policy approximation lower bound for two actions at distance `S > 0`
and Lipschitz constant `L > 0`: losses `(0, L * S)` convert CDF discrepancy into
expected-loss error, so no fixed `M`-atom law approximates the ideal policy uniformly
to better than `L * S / (2 * M)`. -/
theorem two_action_policy_error_lower_bound [Nonempty ι] (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {F : ℝ → ℝ} (hF : Continuous F) {L S ε : ℝ} (hL : 0 < L) (hS : 0 < S)
    (happrox : ∀ r : ℝ, |((1 - cdf w z r) * (L * S)) - ((1 - F r) * (L * S))| ≤ ε) :
    L * S / (2 * (Fintype.card ι : ℝ)) ≤ ε := by
  have hLS : 0 < L * S := mul_pos hL hS
  have hCDF : ∀ r : ℝ, |cdf w z r - F r| ≤ ε / (L * S) := by
    intro r
    have h := happrox r
    have heq : (1 - cdf w z r) * (L * S) - (1 - F r) * (L * S) =
        -(cdf w z r - F r) * (L * S) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hLS] at h
    exact (le_div_iff₀ hLS).mpr h
  have hd := discrepancy_lower_bound w z hw hF hCDF
  have := (le_div_iff₀ hLS).mp hd
  calc
    L * S / (2 * (Fintype.card ι : ℝ)) =
        (1 / (2 * (Fintype.card ι : ℝ))) * (L * S) := by ring
    _ ≤ ε := by linarith

/-- Uniform weight vector on `Fin M`. -/
noncomputable def uniformWeight (M : ℕ) : Fin M → ℝ := fun _ ↦ 1 / (M : ℝ)

theorem uniformWeight_mem_simplex {M : ℕ} (hM : 0 < M) :
    uniformWeight M ∈ simplex (Fin M) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨fun _ ↦ by unfold uniformWeight; positivity, ?_⟩
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem card_fin_filter_le {M : ℕ} (j : Fin M) :
    (univ.filter fun i : Fin M ↦ i.val ≤ j.val).card = j.val + 1 := by
  have h := Finset.card_bij (s := univ.filter fun i : Fin M ↦ i.val ≤ j.val)
    (t := Finset.range (j.val + 1)) (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun m hm ↦ by
      have hmlt : m < j.val + 1 := Finset.mem_range.mp hm
      exact ⟨⟨m, Nat.lt_of_lt_of_le hmlt j.isLt⟩, by
        simp only [mem_filter, mem_univ, true_and]
        exact Nat.lt_succ_iff.mp hmlt, rfl⟩)
  simpa using h

private theorem card_fin_filter_lt {M : ℕ} (j : Fin M) :
    (univ.filter fun i : Fin M ↦ i.val < j.val).card = j.val := by
  have h := Finset.card_bij (s := univ.filter fun i : Fin M ↦ i.val < j.val)
    (t := Finset.range j.val) (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun m hm ↦ by
      have hmlt : m < j.val := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩)
  simpa using h

/-- Ordered-table certificate: for a monotone table `z : Fin M → ℝ` with uniform
weights and any monotone CDF `F` valued in `[0, 1]`, checking the `2M` endpoint
inequalities at each atom certifies uniform discrepancy `D` everywhere (including
tails and left limits). -/
theorem uniform_cdf_bound_of_table {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) (hz : Monotone z)
    {F : ℝ → ℝ} (hFmono : Monotone F) (hF0 : ∀ r, 0 ≤ F r) (hF1 : ∀ r, F r ≤ 1)
    {D : ℝ} (hlo : ∀ j : Fin M, F (z j) - (j : ℝ) / M ≤ D)
    (hhi : ∀ j : Fin M, ((j : ℝ) + 1) / M - F (z j) ≤ D) :
    ∀ r : ℝ, |cdf (uniformWeight M) z r - F r| ≤ D := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hD0 : 0 ≤ D := by
    have h1 := hlo ⟨0, hM⟩
    have h2 := hhi ⟨0, hM⟩
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_add] at h1 h2
    have h3 : (0 : ℝ) < 1 / M := by positivity
    linarith
  have hcdf_eq (r : ℝ) :
      cdf (uniformWeight M) z r = ((univ.filter fun j : Fin M ↦ z j ≤ r).card : ℝ) / M := by
    simp [cdf, uniformWeight, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  intro r
  rw [hcdf_eq r]
  let S := univ.filter fun j : Fin M ↦ z j ≤ r
  have hk_le : S.card ≤ M := by
    calc S.card ≤ (univ : Finset (Fin M)).card := Finset.card_filter_le _ _
    _ = M := Fintype.card_fin M
  have hlt_of_ge (j : Fin M) (hj : S.card ≤ j.val) : r < z j := by
    by_contra hle
    push Not at hle
    have hsub : (univ.filter fun i : Fin M ↦ i.val ≤ j.val) ⊆ S := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hz (show i ≤ j from hi)).trans hle⟩
    have hcard_sub := Finset.card_le_card hsub
    rw [card_fin_filter_le] at hcard_sub
    omega
  have hle_of_lt (j : Fin M) (hj : j.val < S.card) : z j ≤ r := by
    by_contra hgt
    push Not at hgt
    have hsub : S ⊆ univ.filter fun i : Fin M ↦ i.val < j.val := by
      intro i hi
      have hir : z i ≤ r := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      push Not at hge
      have : z j ≤ z i := hz (show j ≤ i from hge)
      linarith
    have hcard_sub := Finset.card_le_card hsub
    rw [card_fin_filter_lt] at hcard_sub
    omega
  have hupper : F r - (S.card : ℝ) / M ≤ D := by
    by_cases hfull : S.card = M
    · have : (S.card : ℝ) / M = 1 := by rw [hfull]; field_simp
      rw [this]
      linarith [hF1 r]
    · let j : Fin M := ⟨S.card, lt_of_le_of_ne hk_le hfull⟩
      have hFr : F r ≤ F (z j) := hFmono (hlt_of_ge j le_rfl).le
      linarith [hlo j]
  have hlower : (S.card : ℝ) / M - F r ≤ D := by
    by_cases hempty : S.card = 0
    · have : (S.card : ℝ) / M = 0 := by rw [hempty]; simp
      rw [this]
      linarith [hF0 r]
    · let j : Fin M := ⟨S.card - 1, by omega⟩
      have hjval : j.val = S.card - 1 := rfl
      have hFr : F (z j) ≤ F r := hFmono (hle_of_lt j (by omega))
      have hcast : ((j.val : ℝ) + 1) = (S.card : ℝ) := by
        rw [hjval]
        have : S.card - 1 + 1 = S.card := by omega
        exact_mod_cast this
      have hh := hhi j
      rw [hcast] at hh
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Same certificate also controls the left-limit CDF everywhere. -/
theorem uniform_leftCdf_bound_of_table {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) (hz : Monotone z)
    {F : ℝ → ℝ} (hFmono : Monotone F) (hF0 : ∀ r, 0 ≤ F r) (hF1 : ∀ r, F r ≤ 1)
    {D : ℝ} (hlo : ∀ j : Fin M, F (z j) - (j : ℝ) / M ≤ D)
    (hhi : ∀ j : Fin M, ((j : ℝ) + 1) / M - F (z j) ≤ D) :
    ∀ r : ℝ, |leftCdf (uniformWeight M) z r - F r| ≤ D := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hD0 : 0 ≤ D := by
    have h1 := hlo ⟨0, hM⟩
    have h2 := hhi ⟨0, hM⟩
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_add] at h1 h2
    have h3 : (0 : ℝ) < 1 / M := by positivity
    linarith
  have hcdf_eq (r : ℝ) :
      leftCdf (uniformWeight M) z r = ((univ.filter fun j : Fin M ↦ z j < r).card : ℝ) / M := by
    simp [leftCdf, uniformWeight, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  intro r
  rw [hcdf_eq r]
  let S := univ.filter fun j : Fin M ↦ z j < r
  have hk_le : S.card ≤ M := by
    calc S.card ≤ (univ : Finset (Fin M)).card := Finset.card_filter_le _ _
    _ = M := Fintype.card_fin M
  have hle_of_ge (j : Fin M) (hj : S.card ≤ j.val) : r ≤ z j := by
    by_contra hlt
    push Not at hlt
    have hsub : (univ.filter fun i : Fin M ↦ i.val ≤ j.val) ⊆ S := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hz (show i ≤ j from hi)).trans_lt hlt⟩
    have hcard_sub := Finset.card_le_card hsub
    rw [card_fin_filter_le] at hcard_sub
    omega
  have hlt_of_lt (j : Fin M) (hj : j.val < S.card) : z j < r := by
    by_contra hge
    push Not at hge
    have hsub : S ⊆ univ.filter fun i : Fin M ↦ i.val < j.val := by
      intro i hi
      have hir : z i < r := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hge'
      push Not at hge'
      have : z j ≤ z i := hz (show j ≤ i from hge')
      linarith
    have hcard_sub := Finset.card_le_card hsub
    rw [card_fin_filter_lt] at hcard_sub
    omega
  have hupper : F r - (S.card : ℝ) / M ≤ D := by
    by_cases hfull : S.card = M
    · have : (S.card : ℝ) / M = 1 := by rw [hfull]; field_simp
      rw [this]
      linarith [hF1 r]
    · let j : Fin M := ⟨S.card, lt_of_le_of_ne hk_le hfull⟩
      have hFr : F r ≤ F (z j) := hFmono (hle_of_ge j le_rfl)
      linarith [hlo j]
  have hlower : (S.card : ℝ) / M - F r ≤ D := by
    by_cases hempty : S.card = 0
    · have : (S.card : ℝ) / M = 0 := by rw [hempty]; simp
      rw [this]
      linarith [hF0 r]
    · let j : Fin M := ⟨S.card - 1, by omega⟩
      have hjval : j.val = S.card - 1 := rfl
      have hFr : F (z j) ≤ F r := hFmono (hlt_of_lt j (by omega)).le
      have hcast : ((j.val : ℝ) + 1) = (S.card : ℝ) := by
        rw [hjval]
        have : S.card - 1 + 1 = S.card := by omega
        exact_mod_cast this
      have hh := hhi j
      rw [hcast] at hh
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharpness: exact uniform midpoint quantiles `F (z j) = (j + 1/2) / M` attain
the exact lower bound `1 / (2 * M)`. -/
theorem exact_midpoint_discrepancy {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) (hz : Monotone z)
    {F : ℝ → ℝ} (hFmono : Monotone F) (hF0 : ∀ r, 0 ≤ F r) (hF1 : ∀ r, F r ≤ 1)
    (hmid : ∀ j : Fin M, F (z j) = ((j : ℝ) + 1 / 2) / M) :
    ∀ r : ℝ, |cdf (uniformWeight M) z r - F r| ≤ 1 / (2 * (M : ℝ)) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  apply uniform_cdf_bound_of_table hM z hz hFmono hF0 hF1
  · intro j; rw [hmid j]; field_simp; ring_nf; rfl
  · intro j; rw [hmid j]; field_simp; ring_nf; rfl

/-- The logit function inverts `Real.sigmoid` on `(0, 1)`. -/
theorem sigmoid_logit {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.sigmoid (Real.log (u / (1 - u))) = u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hdiv : 0 < u / (1 - u) := div_pos hu0 h1u
  rw [Real.sigmoid, Real.exp_neg, Real.exp_log hdiv]
  field_simp
  ring

theorem sigmoid_mono : Monotone Real.sigmoid := by
  intro x y hxy
  rw [Real.sigmoid, Real.sigmoid]
  exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)])

/-- Existence of a strictly increasing dyadic rational table of fractional precision
`p = Nat.clog 2 (64 * M)` (which equals `b + 6` for `M = 2^b`) certifying logistic
CDF discrepancy at most `129 / (256 * M) = (129 / 128) * (1 / (2 * M))`. -/
theorem exists_dyadic_logistic_table {M : ℕ} (hM : 0 < M) :
    let p : ℕ := Nat.clog 2 (64 * M)
    ∃ q : Fin M → ℤ,
      StrictMono (fun j : Fin M ↦ ((q j : ℝ) / (2 : ℝ) ^ p)) ∧
      (∀ r : ℝ, |cdf (uniformWeight M) (fun j ↦ ((q j : ℝ) / (2 : ℝ) ^ p)) r -
          Real.sigmoid r| ≤ 129 / (256 * (M : ℝ))) ∧
      (∀ r : ℝ, |leftCdf (uniformWeight M) (fun j ↦ ((q j : ℝ) / (2 : ℝ) ^ p)) r -
          Real.sigmoid r| ≤ 129 / (256 * (M : ℝ))) := by
  intro p
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have h2p_nat : 64 * M ≤ 2 ^ p := Nat.le_pow_clog (by norm_num) (64 * M)
  have h2p : (64 : ℝ) * M ≤ (2 : ℝ) ^ p := by exact_mod_cast h2p_nat
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  let u : Fin M → ℝ := fun j ↦ ((j : ℝ) + 1 / 2) / M
  have hu0 (j : Fin M) : 0 < u j := by dsimp [u]; positivity
  have hu1 (j : Fin M) : u j < 1 := by
    dsimp [u]
    rw [div_lt_one hMp]
    have hj : (j.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
    linarith
  let r : Fin M → ℝ := fun j ↦ Real.log (u j / (1 - u j))
  let q : Fin M → ℤ := fun j ↦ ⌊r j * (2 : ℝ) ^ p⌋
  let z : Fin M → ℝ := fun j ↦ (q j : ℝ) / (2 : ℝ) ^ p
  have hz_err (j : Fin M) : |z j - r j| ≤ 1 / (64 * (M : ℝ)) := by
    have hfl1 : (q j : ℝ) ≤ r j * (2 : ℝ) ^ p := Int.floor_le _
    have hfl2 : r j * (2 : ℝ) ^ p < (q j : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : -1 / (2 : ℝ) ^ p ≤ z j - r j := by
      dsimp [z]
      rw [le_sub_iff_add_le]
      have h : (r j * (2 : ℝ) ^ p - 1) / (2 : ℝ) ^ p ≤ (q j : ℝ) / (2 : ℝ) ^ p :=
        div_le_div_of_nonneg_right (by linarith) h2p_pos.le
      have hr : -1 / (2 : ℝ) ^ p + r j = (r j * (2 : ℝ) ^ p - 1) / (2 : ℝ) ^ p := by
        field_simp
        ring
      linarith
    have hhi : z j - r j ≤ 0 := by
      dsimp [z]
      rw [sub_nonpos, div_le_iff₀ h2p_pos]
      exact hfl1
    have hstep : 1 / (2 : ℝ) ^ p ≤ 1 / (64 * (M : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h2p
    rw [neg_div] at hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsig_err (j : Fin M) : |Real.sigmoid (z j) - u j| ≤ 1 / (256 * (M : ℝ)) := by
    have hlip := lipschitzWith_sigmoid_quarter.dist_le_mul (z j) (r j)
    rw [Real.dist_eq, Real.dist_eq, sigmoid_logit (hu0 j) (hu1 j)] at hlip
    have hq := hz_err j
    have hcoef : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [hcoef] at hlip
    have hprod : (1 / 4 : ℝ) * (1 / (64 * (M : ℝ))) = 1 / (256 * (M : ℝ)) := by ring
    linarith
  have hz_mono : StrictMono z := by
    intro i j hij
    have hdu : 1 / (M : ℝ) ≤ u j - u i := by
      dsimp [u]
      have hji : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
      have : ((j.val : ℝ) + 1 / 2) / M - ((i.val : ℝ) + 1 / 2) / M =
          ((j.val : ℝ) - (i.val : ℝ)) / M := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hMp.le
    have hlip := lipschitzWith_sigmoid_quarter.dist_le_mul (r j) (r i)
    rw [Real.dist_eq, Real.dist_eq, sigmoid_logit (hu0 j) (hu1 j),
      sigmoid_logit (hu0 i) (hu1 i)] at hlip
    have hcoef : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [hcoef] at hlip
    have hr_lt : r i ≤ r j := by
      have : u i < u j := by linarith [show (0 : ℝ) < 1 / M by positivity]
      have h1i : 0 < 1 - u i := sub_pos.mpr (hu1 i)
      have h1j : 0 < 1 - u j := sub_pos.mpr (hu1 j)
      have hrat : u i / (1 - u i) ≤ u j / (1 - u j) := by
        rw [div_le_div_iff₀ h1i h1j]
        nlinarith
      exact Real.log_le_log (div_pos (hu0 i) h1i) hrat
    have hr_gap : 4 / (M : ℝ) ≤ r j - r i := by
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) < 1 / M by positivity]),
        abs_of_nonneg (sub_nonneg.mpr hr_lt)] at hlip
      have h4 : 4 * (1 / (M : ℝ)) = 4 / (M : ℝ) := by ring
      linarith
    have hei := abs_le.mp (hz_err i)
    have hej := abs_le.mp (hz_err j)
    have hgap : 2 * (1 / (64 * (M : ℝ))) < 4 / (M : ℝ) := by
      field_simp
      norm_num
    linarith
  have hlo (j : Fin M) : Real.sigmoid (z j) - (j : ℝ) / M ≤ 129 / (256 * (M : ℝ)) := by
    have hs := (abs_le.mp (hsig_err j)).2
    dsimp [u] at hs
    have : ((j : ℝ) + 1 / 2) / M - (j : ℝ) / M + 1 / (256 * (M : ℝ)) =
        129 / (256 * (M : ℝ)) := by field_simp; ring
    linarith
  have hhi (j : Fin M) : ((j : ℝ) + 1) / M - Real.sigmoid (z j) ≤ 129 / (256 * (M : ℝ)) := by
    have hs := (abs_le.mp (hsig_err j)).1
    dsimp [u] at hs
    have : ((j : ℝ) + 1) / M - ((j : ℝ) + 1 / 2) / M + 1 / (256 * (M : ℝ)) =
        129 / (256 * (M : ℝ)) := by field_simp; ring
    linarith
  exact ⟨q, hz_mono,
    uniform_cdf_bound_of_table hM z hz_mono.monotone sigmoid_mono
      Real.sigmoid_nonneg Real.sigmoid_le_one hlo hhi,
    uniform_leftCdf_bound_of_table hM z hz_mono.monotone sigmoid_mono
      Real.sigmoid_nonneg Real.sigmoid_le_one hlo hhi⟩

/-- Specialization to `b` fair random bits: `M = 2^b` yields discrepancy at most
`129 / (256 * 2^b)`, using `b + 6` fractional dyadic bits per table entry. -/
theorem exists_dyadic_logistic_table_bits (b : ℕ) :
    ∃ q : Fin (2 ^ b) → ℤ,
      StrictMono (fun j : Fin (2 ^ b) ↦ ((q j : ℝ) / (2 : ℝ) ^ (b + 6))) ∧
      (∀ r : ℝ, |cdf (uniformWeight (2 ^ b)) (fun j ↦ ((q j : ℝ) / (2 : ℝ) ^ (b + 6))) r -
          Real.sigmoid r| ≤ 129 / (256 * (2 : ℝ) ^ b)) := by
  have hclog : Nat.clog 2 (64 * 2 ^ b) = b + 6 := by
    have : 64 * 2 ^ b = 2 ^ (b + 6) := by ring
    rw [this, Nat.clog_pow _ _ (by norm_num)]
  obtain ⟨q, hm, hc, _⟩ := exists_dyadic_logistic_table (M := 2 ^ b) (by positivity)
  rw [hclog] at hm hc
  exact ⟨q, hm, by simpa [Nat.cast_pow, Nat.cast_ofNat] using hc⟩

end OptimizationDynamics.DiscrepancyLowerBound
