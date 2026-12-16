/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ScalarPerturbation

/-!
# Regret forced by a fixed finite scalar perturbation law

The law may depend on the horizon but is fixed across rounds and independent
of the scores. The learning rate is constant. An oblivious bounded loss
sequence forces expected regret at least `T / (4 * (M + 2))` at `T = 4*k`.
This is a restricted representational lower bound, not an unrestricted oracle
lower bound. The derivation is local; external priority remains unaudited.
-/

public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation

variable {ι : Type*} [Fintype ι]

/-- Either a tail is heavy or a central atom is heavy. This form avoids
assuming anything about densities or the locations of the finite sites. -/
theorem finite_law_trichotomy (w z : ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    1 / ((Fintype.card ι : ℝ) + 2) ≤ 1 - cdf w z R ∨
    1 / ((Fintype.card ι : ℝ) + 2) ≤ cdf w z (-R) ∨
    ∃ j, -R < z j ∧ z j ≤ R ∧ 1 / ((Fintype.card ι : ℝ) + 2) ≤ w j := by
  classical
  let c : ℝ := 1 / ((Fintype.card ι : ℝ) + 2)
  have hc : 0 < c := by dsimp [c]; positivity
  by_cases hp : c ≤ 1 - cdf w z R
  · exact Or.inl hp
  by_cases hn : c ≤ cdf w z (-R)
  · exact Or.inr (Or.inl hn)
  by_contra h
  have ha : ∀ j, -R < z j ∧ z j ≤ R → w j < c := by
    intro j hj
    by_contra hjc
    exact h (Or.inr (Or.inr ⟨j, hj.1, hj.2, le_of_not_gt hjc⟩))
  have hcentral : cdf w z R - cdf w z (-R) ≤ (Fintype.card ι : ℝ) * c := by
    rw [cdf_sub w z (by linarith : -R ≤ R)]
    calc
      _ ≤ ∑ _j : ι, c := by
        apply sum_le_sum
        intro j _
        split_ifs with hj
        · exact (ha j hj).le
        · exact hc.le
      _ = _ := by simp
  have heq : ((Fintype.card ι : ℝ) + 2) * c = 1 := by
    dsimp [c]
    field_simp
  have hp' : 1 - cdf w z R < c := lt_of_not_ge hp
  have hn' : cdf w z (-R) < c := lt_of_not_ge hn
  nlinarith

private def cycles : ℕ → List ℝ
  | 0 => []
  | n + 1 => 1 :: -1 :: cycles n

private theorem cycles_length (n : ℕ) : (cycles n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cycles, ih]; omega

private theorem cycles_totals (n : ℕ) :
    leftTotal (cycles n) = n ∧ rightTotal (cycles n) = n := by
  induction n with
  | zero => simp [cycles, leftTotal, rightTotal]
  | succ n ih =>
    simp only [cycles, leftTotal, rightTotal, List.map_cons, List.sum_cons] at ih ⊢
    norm_num at ih ⊢
    constructor <;> linarith [ih.1, ih.2]

private theorem cycles_bounded (n : ℕ) : ∀ d ∈ cycles n, |d| ≤ 1 := by
  induction n with
  | zero => simp [cycles]
  | succ n ih =>
    intro d hd
    simp only [cycles, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · norm_num
    · norm_num
    · exact ih d hd

private theorem expectedLossFrom_cycles (w z : ι → ℝ) (η s : ℝ) (n : ℕ) :
    expectedLossFrom w z η s (cycles n) =
      (n : ℝ) * (1 + cdf w z (η * (s + 1)) - cdf w z (η * s)) := by
  induction n with
  | zero => simp [cycles, expectedLossFrom]
  | succ n ih =>
    simp only [cycles, expectedLossFrom, roundLoss_one, roundLoss_neg_one]
    rw [show s + 1 + -1 = s by ring, ih]
    push_cast
    ring

private theorem expectedLossFrom_ones_ge (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η s R : ℝ} (hη : 0 ≤ η) (n : ℕ) (hs : s + n ≤ R) :
    (n : ℝ) * (1 - cdf w z (η * R)) ≤
      expectedLossFrom w z η s (List.replicate n 1) := by
  induction n generalizing s with
  | zero => simp [expectedLossFrom]
  | succ n ih =>
    have hs' : s + 1 + n ≤ R := by push_cast at hs ⊢; linarith
    have hstep := cdf_mono w z hw.1 (mul_le_mul_of_nonneg_left
      (show s ≤ R by push_cast at hs; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hη)
    have hi := ih hs'
    simp only [List.replicate_succ, expectedLossFrom, roundLoss_one]
    push_cast
    linarith

private theorem expectedLossFrom_neg_ones_ge (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η s R : ℝ} (hη : 0 ≤ η) (n : ℕ) (hs : R ≤ s - n) :
    (n : ℝ) * cdf w z (η * R) ≤
      expectedLossFrom w z η s (List.replicate n (-1)) := by
  induction n generalizing s with
  | zero => simp [expectedLossFrom]
  | succ n ih =>
    have hs' : R ≤ (s + -1) - n := by push_cast at hs ⊢; linarith
    have hstep := cdf_mono w z hw.1 (mul_le_mul_of_nonneg_left
      (show R ≤ s by push_cast at hs; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hη)
    have hi := ih hs'
    simp only [List.replicate_succ, expectedLossFrom, roundLoss_neg_one]
    push_cast
    linarith

private theorem positive_tail_adversary (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    ∃ ds : List ℝ, ds.length = 4 * k ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      (k : ℝ) * (1 - cdf w z (η * k)) ≤ expectedRegret w z η ds := by
  let ds := List.replicate k (1 : ℝ) ++ List.replicate (3 * k) 0
  refine ⟨ds, by simp [ds]; omega, ?_, ?_⟩
  · intro d hd
    simp only [ds, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  · have h := expectedLossFrom_ones_ge w z hw hη k (s := 0) (R := (k : ℝ)) (by simp)
    simpa [expectedRegret, ds, expectedLossFrom_append, leftTotal, rightTotal,
      List.sum_replicate, nsmul_eq_mul] using h

private theorem negative_tail_adversary (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    ∃ ds : List ℝ, ds.length = 4 * k ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      (k : ℝ) * cdf w z (-(η * k)) ≤ expectedRegret w z η ds := by
  let ds := List.replicate k (-1 : ℝ) ++ List.replicate (3 * k) 0
  refine ⟨ds, by simp [ds]; omega, ?_, ?_⟩
  · intro d hd
    simp only [ds, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  · have h := expectedLossFrom_neg_ones_ge w z hw hη k (s := 0) (R := -(k : ℝ)) (by simp)
    simpa [expectedRegret, ds, expectedLossFrom_append, leftTotal, rightTotal,
      List.sum_replicate, nsmul_eq_mul] using h

private theorem central_atom_adversary (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) (j : ι)
    (hzlo : -(η * k) < z j) (hzhi : z j ≤ η * k) :
    ∃ ds : List ℝ, ds.length = 4 * k ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      (k : ℝ) * w j ≤ expectedRegret w z η ds := by
  let d := (z j - η / 2) / (η * ((k : ℝ) + 1))
  let warm := List.replicate (k + 1) d
  let ds := warm ++ (cycles k ++ List.replicate (k - 1) 0)
  let s := ((k : ℝ) + 1) * d
  have hD : 0 < η * ((k : ℝ) + 1) := by positivity
  have hdlo : -1 ≤ d := by
    apply (le_div_iff₀ hD).mpr
    nlinarith
  have hdhi : d ≤ 1 := by
    apply (div_le_iff₀ hD).mpr
    nlinarith
  have hd : |d| ≤ 1 := abs_le.mpr ⟨hdlo, hdhi⟩
  have hstate : η * s = z j - η / 2 := by
    dsimp [s, d]
    field_simp
  have hlength : ds.length = 4 * k := by
    simp [ds, warm, cycles_length]
    omega
  refine ⟨ds, hlength, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have heq : a = d := (List.mem_replicate.mp ha).2
      simpa [heq] using hd
    · rcases List.mem_append.mp ha with ha | ha
      · exact cycles_bounded k a ha
      · have heq : a = 0 := (List.mem_replicate.mp ha).2
        simp [heq]
  · have hcL : ((cycles k).map fun a ↦ max (-a) 0).sum = (k : ℝ) :=
      (cycles_totals k).1
    have hcR : ((cycles k).map fun a ↦ max a 0).sum = (k : ℝ) :=
      (cycles_totals k).2
    have hL : leftTotal ds = ((k : ℝ) + 1) * max (-d) 0 + k := by
      simp [ds, warm, leftTotal, hcL, List.sum_replicate, nsmul_eq_mul]
    have hR : rightTotal ds = ((k : ℝ) + 1) * max d 0 + k := by
      simp [ds, warm, rightTotal, hcR, List.sum_replicate, nsmul_eq_mul]
    have hmin : min (leftTotal ds) (rightTotal ds) = (k : ℝ) := by
      rw [hL, hR]
      by_cases hsign : 0 ≤ d
      · rw [max_eq_right (by linarith : -d ≤ 0), mul_zero, zero_add]
        have hprod : 0 ≤ ((k : ℝ) + 1) * max d 0 :=
          mul_nonneg (by positivity) (le_max_right d 0)
        exact min_eq_left (by linarith)
      · rw [max_eq_right (le_of_not_ge hsign), mul_zero, zero_add]
        have hprod : 0 ≤ ((k : ℝ) + 1) * max (-d) 0 :=
          mul_nonneg (by positivity) (le_max_right (-d) 0)
        exact min_eq_right (by linarith)
    have heval : expectedLossFrom w z η 0 ds =
        expectedLossFrom w z η 0 warm + expectedLossFrom w z η s (cycles k) := by
      simp [ds, warm, expectedLossFrom_append, List.sum_replicate, nsmul_eq_mul, s]
    have hatom : w j ≤ cdf w z (η * (s + 1)) - cdf w z (η * s) :=
      weight_le_cdf_sub w z hw.1 (by linarith) (by nlinarith)
    have hcycle : (k : ℝ) * (1 + w j) ≤ expectedLossFrom w z η s (cycles k) := by
      rw [expectedLossFrom_cycles]
      have h := mul_le_mul_of_nonneg_left hatom (show (0 : ℝ) ≤ k by positivity)
      nlinarith
    unfold expectedRegret
    rw [hmin, heval]
    have hnonneg := expectedLossFrom_nonneg w z hw η 0 warm
    nlinarith

/-- Every fixed finite scalar-FPL law admits an oblivious bounded loss sequence
with the stated regret. Losses are signed endpoint differences; the concrete
endpoint losses are their positive and negative parts. -/
theorem finite_law_expectedRegret_lower_bound (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ds : List ℝ, ds.length = 4 * k ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      (k : ℝ) / ((Fintype.card ι : ℝ) + 2) ≤ expectedRegret w z η ds := by
  have hknonneg : (0 : ℝ) ≤ k := by positivity
  have htri := finite_law_trichotomy w z
    (show (0 : ℝ) ≤ η * k by positivity)
  rcases htri with hp | hn | ⟨j, hjlo, hjhi, hjweight⟩
  · obtain ⟨ds, hlen, hb, hr⟩ := positive_tail_adversary w z hw hη.le k
    refine ⟨ds, hlen, hb, ?_⟩
    have h := mul_le_mul_of_nonneg_left hp hknonneg
    simpa only [one_div, div_eq_mul_inv, one_mul] using h.trans hr
  · obtain ⟨ds, hlen, hb, hr⟩ := negative_tail_adversary w z hw hη.le k
    refine ⟨ds, hlen, hb, ?_⟩
    have h := mul_le_mul_of_nonneg_left hn hknonneg
    simpa only [one_div, div_eq_mul_inv, one_mul] using h.trans hr
  · obtain ⟨ds, hlen, hb, hr⟩ := central_atom_adversary w z hw hη hk j hjlo hjhi
    refine ⟨ds, hlen, hb, ?_⟩
    have h := mul_le_mul_of_nonneg_left hjweight hknonneg
    simpa only [one_div, div_eq_mul_inv, one_mul] using h.trans hr

/-- A table indexed by `b` fair bits is a special case, even if its entries
coincide. Arbitrary simplex weights are allowed, strengthening this statement. -/
theorem finite_bit_expectedRegret_lower_bound (b : ℕ) (w z : Fin (2 ^ b) → ℝ)
    (hw : w ∈ simplex (Fin (2 ^ b))) {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ds : List ℝ, ds.length = 4 * k ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      (k : ℝ) / ((2 ^ b : ℕ) + 2 : ℝ) ≤ expectedRegret w z η ds := by
  simpa only [Fintype.card_fin] using finite_law_expectedRegret_lower_bound w z hw hη hk

/-- A uniform average-regret guarantee forces an exact support-size constraint.
This is a fixed-law statement; it does not restrict adaptive sampling laws. -/
theorem support_constraint_of_average_regret (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) (ε : ℝ)
    (hbound : ∀ ds : List ℝ, ds.length = 4 * k → (∀ d ∈ ds, |d| ≤ 1) →
      expectedRegret w z η ds ≤ (4 * (k : ℝ)) * ε) :
    1 ≤ 4 * ε * ((Fintype.card ι : ℝ) + 2) := by
  obtain ⟨ds, hlen, hb, hlower⟩ := finite_law_expectedRegret_lower_bound w z hw hη hk
  have h := hlower.trans (hbound ds hlen hb)
  have hD : 0 < (Fintype.card ι : ℝ) + 2 := by positivity
  have hm := (div_le_iff₀ hD).mp h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact le_of_mul_le_mul_left
    (by nlinarith [hm] : (k : ℝ) * 1 ≤ (k : ℝ) * (4 * ε * ((Fintype.card ι : ℝ) + 2))) hkpos

/-- Explicit representational complexity required for average error `ε`. -/
theorem support_size_lower_bound (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ ds : List ℝ, ds.length = 4 * k → (∀ d ∈ ds, |d| ≤ 1) →
      expectedRegret w z η ds ≤ (4 * (k : ℝ)) * ε) :
    1 / (4 * ε) - 2 ≤ (Fintype.card ι : ℝ) := by
  have h := support_constraint_of_average_regret w z hw hη hk ε hbound
  have hdiv : 1 / (4 * ε) ≤ (Fintype.card ι : ℝ) + 2 :=
    (div_le_iff₀ (by positivity : 0 < 4 * ε)).mpr (by nlinarith [h])
  linarith

end OptimizationDynamics.ScalarPerturbation
