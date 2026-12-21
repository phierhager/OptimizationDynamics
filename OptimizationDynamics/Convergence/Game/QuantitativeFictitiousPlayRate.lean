/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.FictitiousPlay.Matrix
import OptimizationDynamics.Meta.Taxonomy

/-!
# Quantitative discrete zero-sum fictitious play rates and lower bound (`11.02`)

Proves sharp quantitative bounds for simultaneous discrete fictitious play `IsMatrixFictitiousPlay`
with arbitrary tie-breaking on finite zero-sum matrix games `M : Matrix I J ℝ`:

1. **`robinson_full_support_duality_gap_le` (`[robinson1951]`)**:
   If every pure row and column action is played at least once on `[s, T]`, then the empirical
   duality gap satisfies `dualityGap (x_T, y_T) ≤ 4 B (T - s) / T`.
2. **`robinson_shapiro_duality_gap_rate` (`[robinson1951]`, `[shapiro1958]`)**:
   For every finite `|I| × |J|` matrix game with `|I| + |J| ≥ 3` and `|M i j| ≤ B`, for every
   `T ≥ 1`, `dualityGap (x_T, y_T) ≤ 2 B (4 (|I| + |J|) - 10) T^{-1/(|I| + |J| - 2)}`.
   Proved completely self-contained via strong induction on `k = |I| + |J| - 2`.
3. **`daskalakis_pan_identity_lower_bound` (`[daskalakis2014]`)**:
   Constructs an explicit adversarial tie-breaking `IsMatrixFictitiousPlay` trajectory on the
   `2 × 2` identity matrix with `dualityGap (x_T, y_T) ≥ 1 / (2 √T)` for every `T ≥ 1`.
-/

public section

open Set Finset Filter Topology Matrix

namespace OptimizationDynamics.Game

section ShapiroUpperBound

/-- Cumulative row score vector `u₀ i + ∑_{s < t} M i (b s)`. -/
private def genU {I J : Type*} (M : Matrix I J ℝ) (u₀ : I → ℝ) (b : ℕ → J) (t : ℕ) (i : I) : ℝ :=
  u₀ i + ∑ s ∈ range t, M i (b s)

/-- Cumulative column score vector `w₀ j + ∑_{s < t} M (a s) j`. -/
private def genW {I J : Type*} (M : Matrix I J ℝ) (w₀ : J → ℝ) (a : ℕ → I) (t : ℕ) (j : J) : ℝ :=
  w₀ j + ∑ s ∈ range t, M (a s) j

/-- Score gap `max_j W_t j - min_i U_t i` for generalized fictitious play. -/
private def genGap {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (M : Matrix I J ℝ) (u₀ : I → ℝ) (w₀ : J → ℝ) (a : ℕ → I) (b : ℕ → J) (t : ℕ) : ℝ :=
  (univ.sup' univ_nonempty (genW M w₀ a t)) - (univ.inf' univ_nonempty (genU M u₀ b t))

/-- Generalized fictitious play up to horizon `N`, allowing arbitrary initial offsets `(u₀, w₀)`
and arbitrary tie-breaking. -/
private structure GenMatrixFPUpTo {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (u₀ : I → ℝ) (w₀ : J → ℝ) (a : ℕ → I) (b : ℕ → J) (N : ℕ) : Prop where
  row_min : ∀ t ≤ N, ∀ i : I, genU M u₀ b t (a t) ≤ genU M u₀ b t i
  col_max : ∀ t ≤ N, ∀ j : J, genW M w₀ a t j ≤ genW M w₀ a t (b t)

private lemma genU_add {I J : Type*} (M : Matrix I J ℝ) (u₀ : I → ℝ) (b : ℕ → J) (s t : ℕ) (i : I) :
    genU M u₀ b (s + t) i = genU M (genU M u₀ b s) (fun r ↦ b (s + r)) t i := by
  dsimp [genU]
  rw [sum_range_add, add_assoc]

private lemma genW_add {I J : Type*} (M : Matrix I J ℝ) (w₀ : J → ℝ) (a : ℕ → I) (s t : ℕ) (j : J) :
    genW M w₀ a (s + t) j = genW M (genW M w₀ a s) (fun r ↦ a (s + r)) t j := by
  dsimp [genW]
  rw [sum_range_add, add_assoc]

private lemma genU_mono_bounds {I J : Type*} {M : Matrix I J ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ 1)
    (u₀ : I → ℝ) (b : ℕ → J) {s t : ℕ} (hst : s ≤ t) (i : I) :
    genU M u₀ b s i ≤ genU M u₀ b t i ∧ genU M u₀ b t i ≤ genU M u₀ b s i + (t - s : ℕ) := by
  have heq : genU M u₀ b t i - genU M u₀ b s i = ∑ r ∈ range (t - s), M i (b (s + r)) := by
    have := genU_add M u₀ b s (t - s) i
    rw [show s + (t - s) = t by omega] at this
    dsimp [genU] at this ⊢; linarith
  have hlo : 0 ≤ ∑ r ∈ range (t - s), M i (b (s + r)) := sum_nonneg fun r _ ↦ h0 i _
  have hhi : ∑ r ∈ range (t - s), M i (b (s + r)) ≤ (t - s : ℕ) :=
    (sum_le_sum fun r _ ↦ h1 i _).trans_eq (by simp)
  constructor <;> linarith

private lemma genW_mono_bounds {I J : Type*} {M : Matrix I J ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ 1)
    (w₀ : J → ℝ) (a : ℕ → I) {s t : ℕ} (hst : s ≤ t) (j : J) :
    genW M w₀ a s j ≤ genW M w₀ a t j ∧ genW M w₀ a t j ≤ genW M w₀ a s j + (t - s : ℕ) := by
  have heq : genW M w₀ a t j - genW M w₀ a s j = ∑ r ∈ range (t - s), M (a (s + r)) j := by
    have := genW_add M w₀ a s (t - s) j
    rw [show s + (t - s) = t by omega] at this
    dsimp [genW] at this ⊢; linarith
  have hlo : 0 ≤ ∑ r ∈ range (t - s), M (a (s + r)) j := sum_nonneg fun r _ ↦ h0 _ j
  have hhi : ∑ r ∈ range (t - s), M (a (s + r)) j ≤ (t - s : ℕ) :=
    (sum_le_sum fun r _ ↦ h1 _ j).trans_eq (by simp)
  constructor <;> linarith

private lemma genGap_step_le {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {M : Matrix I J ℝ} (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ 1)
    (u₀ : I → ℝ) (w₀ : J → ℝ) (a : ℕ → I) (b : ℕ → J) {s t : ℕ} (hst : s ≤ t) :
    genGap M u₀ w₀ a b t ≤ genGap M u₀ w₀ a b s + (t - s : ℕ) := by
  dsimp [genGap]
  have hW : univ.sup' univ_nonempty (genW M w₀ a t) ≤
      univ.sup' univ_nonempty (genW M w₀ a s) + (t - s : ℕ) := by
    refine sup'_le _ _ fun j _ ↦ ?_
    exact (genW_mono_bounds h0 h1 w₀ a hst j).2.trans
      (add_le_add_left (le_sup' (genW M w₀ a s) (mem_univ j)) _)
  have hU : univ.inf' univ_nonempty (genU M u₀ b s) ≤
      univ.inf' univ_nonempty (genU M u₀ b t) := by
    refine le_inf' _ _ fun i _ ↦ ?_
    exact (inf'_le (genU M u₀ b s) (mem_univ i)).trans (genU_mono_bounds h0 h1 u₀ b hst i).1
  linarith

private lemma sum_empiricalDistribution_mul_fp {X : Type*} [Fintype X] [DecidableEq X]
    (a : ℕ → X) (T : ℕ) (v : X → ℝ) :
    ∑ x : X, empiricalDistribution a T x * v x = (T : ℝ)⁻¹ * ∑ t ∈ range T, v (a t) := by
  simp only [empiricalDistribution, averageDistribution, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  refine congrArg ((T : ℝ)⁻¹ * ·) (sum_congr rfl fun t _ ↦ ?_)
  simp [Pi.single_apply]

private lemma mul_matrixRowLosses_empirical {I J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix I J ℝ) (b : ℕ → J) {T : ℕ} (hT : 0 < T) (i : I) :
    (T : ℝ) * matrixRowLosses M (empiricalDistribution b T) i =
      genU M (fun _ ↦ 0) b T i := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hrow : matrixRowLosses M (empiricalDistribution b T) i =
      ∑ j : J, empiricalDistribution b T j * M i j := by
    simp [matrixRowLosses, smul_eq_mul, mul_comm]
  rw [hrow, sum_empiricalDistribution_mul_fp, ← mul_assoc, mul_inv_cancel₀ hTne, one_mul]
  simp [genU]

private lemma mul_matrixColumnLosses_empirical {I J : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I J ℝ) (a : ℕ → I) {T : ℕ} (hT : 0 < T) (j : J) :
    (T : ℝ) * matrixColumnLosses M (empiricalDistribution a T) j =
      genW M (fun _ ↦ 0) a T j := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hcol : matrixColumnLosses M (empiricalDistribution a T) j =
      ∑ i : I, empiricalDistribution a T i * M i j := by
    simp [matrixColumnLosses, smul_eq_mul, mul_comm]
  rw [hcol, sum_empiricalDistribution_mul_fp, ← mul_assoc, mul_inv_cancel₀ hTne, one_mul]
  simp [genW]

/-- Robinson's full-support oscillation bound for generalized fictitious play with `[0, 1]`
entries and arbitrary initial offsets `(u₀, w₀)`. -/
private lemma genGap_full_support_le {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {M : Matrix I J ℝ} (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ 1)
    {u₀ : I → ℝ} {w₀ : J → ℝ} {a : ℕ → I} {b : ℕ → J} {N s r : ℕ}
    (hfp : GenMatrixFPUpTo M u₀ w₀ a b N) (hsr : s ≤ r) (hrN : r ≤ N)
    (hfullI : ∀ i : I, ∃ t ∈ Finset.Icc s r, a t = i)
    (hfullJ : ∀ j : J, ∃ t ∈ Finset.Icc s r, b t = j) :
    genGap M u₀ w₀ a b r ≤ genGap M u₀ w₀ a b 0 + 2 * (r - s : ℕ) := by
  classical
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hU_osc (i i' : I) : genU M u₀ b r i - genU M u₀ b r i' ≤ (r - s : ℕ) := by
    obtain ⟨t, ht, hta⟩ := hfullI i
    rw [Finset.mem_Icc] at ht
    have hhi := (genU_mono_bounds h0 h1 u₀ b ht.2 i).2
    have hmin := hfp.row_min t (ht.2.trans hrN) i'
    rw [hta] at hmin
    have hlo := (genU_mono_bounds h0 h1 u₀ b ht.2 i').1
    have hsub : ((r - t : ℕ) : ℝ) ≤ (r - s : ℕ) := by exact_mod_cast Nat.sub_le_sub_left ht.1 r
    linarith
  have hW_osc (j j' : J) : genW M w₀ a r j' - genW M w₀ a r j ≤ (r - s : ℕ) := by
    obtain ⟨t, ht, htb⟩ := hfullJ j
    rw [Finset.mem_Icc] at ht
    have hhi := (genW_mono_bounds h0 h1 w₀ a ht.2 j').2
    have hmax := hfp.col_max t (ht.2.trans hrN) j'
    rw [htb] at hmax
    have hlo := (genW_mono_bounds h0 h1 w₀ a ht.2 j).1
    have hsub : ((r - t : ℕ) : ℝ) ≤ (r - s : ℕ) := by exact_mod_cast Nat.sub_le_sub_left ht.1 r
    linarith
  let x' : I → ℝ := empiricalDistribution a r
  let y' : J → ℝ := empiricalDistribution b r
  have hx' : x' ∈ simplex I := empiricalDistribution_mem a (Nat.pos_of_ne_zero hr0)
  have hy' : y' ∈ simplex J := empiricalDistribution_mem b (Nat.pos_of_ne_zero hr0)
  have hdotU (v : I → ℝ) : ∑ i : I, x' i * v i = (r : ℝ)⁻¹ * ∑ t ∈ range r, v (a t) :=
    sum_empiricalDistribution_mul_fp a r v
  have hdotW (v : J → ℝ) : ∑ j : J, y' j * v j = (r : ℝ)⁻¹ * ∑ t ∈ range r, v (b t) :=
    sum_empiricalDistribution_mul_fp b r v
  have hcancel : ∑ j : J, y' j * genW M w₀ a r j - ∑ i : I, x' i * genU M u₀ b r i =
      ∑ j : J, y' j * w₀ j - ∑ i : I, x' i * u₀ i := by
    rw [hdotW, hdotU, hdotW, hdotU]
    simp only [genW, genU, sum_add_distrib]
    have hsw : ∑ t ∈ range r, ∑ q ∈ range r, M (a q) (b t) =
        ∑ q ∈ range r, ∑ t ∈ range r, M (a q) (b t) := sum_comm
    rw [hsw]; ring
  have hinit : ∑ j : J, y' j * w₀ j - ∑ i : I, x' i * u₀ i ≤ genGap M u₀ w₀ a b 0 := by
    have hW0 : ∑ j : J, y' j * w₀ j ≤ univ.sup' univ_nonempty w₀ := by
      calc ∑ j : J, y' j * w₀ j ≤ ∑ j : J, y' j * univ.sup' univ_nonempty w₀ :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_sup' w₀ (mem_univ j)) (hy'.1 j)
        _ = univ.sup' univ_nonempty w₀ := by rw [← sum_mul, hy'.2, one_mul]
    have hU0 : univ.inf' univ_nonempty u₀ ≤ ∑ i : I, x' i * u₀ i := by
      calc univ.inf' univ_nonempty u₀
            = ∑ i : I, x' i * univ.inf' univ_nonempty u₀ := by rw [← sum_mul, hx'.2, one_mul]
        _ ≤ ∑ i : I, x' i * u₀ i :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (inf'_le u₀ (mem_univ i)) (hx'.1 i)
    have heq0 : genGap M u₀ w₀ a b 0 =
        univ.sup' univ_nonempty w₀ - univ.inf' univ_nonempty u₀ := by
      have hw : genW M w₀ a 0 = w₀ := by ext j; simp [genW]
      have hu : genU M u₀ b 0 = u₀ := by ext i; simp [genU]
      simp [genGap, hw, hu]
    linarith
  have hU_avg : ∑ i : I, x' i * genU M u₀ b r i ≤
      univ.inf' univ_nonempty (genU M u₀ b r) + (r - s : ℕ) := by
    obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (genU M u₀ b r)
    calc ∑ i : I, x' i * genU M u₀ b r i
        ≤ ∑ i : I, x' i * (genU M u₀ b r i₀ + (r - s : ℕ)) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [hU_osc i i₀]) (hx'.1 i)
      _ = univ.inf' univ_nonempty (genU M u₀ b r) + (r - s : ℕ) := by
          rw [← sum_mul, hx'.2, one_mul, hi₀]
  have hW_avg : univ.sup' univ_nonempty (genW M w₀ a r) - (r - s : ℕ) ≤
      ∑ j : J, y' j * genW M w₀ a r j := by
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' univ_nonempty (genW M w₀ a r)
    calc univ.sup' univ_nonempty (genW M w₀ a r) - (r - s : ℕ)
        = ∑ j : J, y' j * (genW M w₀ a r j₀ - (r - s : ℕ)) := by
          rw [← sum_mul, hy'.2, one_mul, hj₀]
      _ ≤ ∑ j : J, y' j * genW M w₀ a r j :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by linarith [hW_osc j j₀]) (hy'.1 j)
  dsimp [genGap] at hinit ⊢
  linarith

private lemma shapiro_base_zero {M : Matrix (Fin 1) (Fin 1) ℝ}
    (u₀ : Fin 1 → ℝ) (w₀ : Fin 1 → ℝ) (a : ℕ → Fin 1) (b : ℕ → Fin 1) (L : ℕ) :
    genGap M u₀ w₀ a b L = genGap M u₀ w₀ a b 0 := by
  have ha : ∀ s, a s = 0 := fun s ↦ Subsingleton.elim _ _
  have hb : ∀ s, b s = 0 := fun s ↦ Subsingleton.elim _ _
  simp [genGap, genW, genU, ha, hb]

private lemma shapiro_base_two_one {M : Matrix (Fin 2) (Fin 1) ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ 1)
    {u₀ : Fin 2 → ℝ} {w₀ : Fin 1 → ℝ} {a : ℕ → Fin 2} {b : ℕ → Fin 1} {L : ℕ}
    (hfp : GenMatrixFPUpTo M u₀ w₀ a b L) :
    genGap M u₀ w₀ a b L ≤ genGap M u₀ w₀ a b 0 + 1 := by
  -- WLOG `M 0 0 ≤ M 1 0` by checking both cases explicitly.
  have hord (c0 c1 : Fin 2) (hneq : c0 ≠ c1) (hle : M c0 0 ≤ M c1 0) :
      genGap M u₀ w₀ a b L ≤ genGap M u₀ w₀ a b 0 + 1 := by
    have hcov : ∀ i : Fin 2, i = c0 ∨ i = c1 := fun i ↦ by fin_cases c0 <;> fin_cases c1 <;>
      first | contradiction | (fin_cases i <;> simp)
    have hinf_eq (v : Fin 2 → ℝ) : univ.inf' univ_nonempty v = min (v c0) (v c1) := by
      refine le_antisymm (le_min (inf'_le v (mem_univ c0)) (inf'_le v (mem_univ c1))) ?_
      refine le_inf' _ _ fun i _ ↦ ?_
      rcases hcov i with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hsup_eq (v : Fin 1 → ℝ) : univ.sup' univ_nonempty v = v 0 := by
      refine le_antisymm (sup'_le _ _ fun j _ ↦ by rw [Subsingleton.elim j 0])
        (le_sup' v (mem_univ 0))
    have hU_eq (t : ℕ) (i : Fin 2) : genU M u₀ b t i = u₀ i + (t : ℝ) * M i 0 := by
      simp [genU, show ∀ s, b s = 0 from fun s ↦ Subsingleton.elim _ _]
    let cnt : ℝ := ∑ s ∈ range L, if a s = c1 then (1 : ℝ) else 0
    have hcnt_le : cnt ≤ (L : ℝ) := by
      calc cnt ≤ ∑ _s ∈ range L, (1 : ℝ) := sum_le_sum fun s _ ↦ by split_ifs <;> norm_num
        _ = (L : ℝ) := by simp
    have hW_eq : genW M w₀ a L 0 = w₀ 0 + (L : ℝ) * M c0 0 + cnt * (M c1 0 - M c0 0) := by
      have hterm (s : ℕ) : M (a s) 0 =
          M c0 0 + (if a s = c1 then 1 else 0) * (M c1 0 - M c0 0) := by
        rcases hcov (a s) with h | h
        · simp [h, hneq]
        · simp [h]
      dsimp [genW, cnt]
      simp_rw [hterm, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
      ring
    by_cases hL0 : L = 0
    · subst hL0; linarith
    dsimp [genGap]
    have hw0 : genW M w₀ a 0 0 = w₀ 0 := by simp [genW]
    have hu0 (i : Fin 2) : genU M u₀ b 0 i = u₀ i := by simp [genU]
    rw [hsup_eq, hsup_eq, hinf_eq, hinf_eq, hW_eq, hU_eq L c0, hU_eq L c1, hw0, hu0 c0, hu0 c1]
    have h0min : min (u₀ c0) (u₀ c1) ≤ u₀ c0 := min_le_left _ _
    have h1min : min (u₀ c0) (u₀ c1) ≤ u₀ c1 := min_le_right _ _
    have hdiff_le : M c1 0 - M c0 0 ≤ 1 := by linarith [h1 c1 0, h0 c0 0]
    by_cases hex : ∃ s < L, a s = c1
    · classical
      let S := (range L).filter (fun s ↦ a s = c1)
      have hSne : S.Nonempty := by
        obtain ⟨s, hsL, hsa⟩ := hex
        exact ⟨s, Finset.mem_filter.mpr ⟨mem_range.mpr hsL, hsa⟩⟩
      let sm : ℕ := S.max' hSne
      have hsm_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have hsm_lt : sm < L := mem_range.mp hsm_mem.1
      have hsm_a : a sm = c1 := hsm_mem.2
      have hsm_min : genU M u₀ b sm c1 ≤ genU M u₀ b sm c0 := by
        have := hfp.row_min sm (hsm_lt.le) c0; rwa [hsm_a] at this
      rw [hU_eq sm c1, hU_eq sm c0] at hsm_min
      have hcnt_bd : cnt ≤ (sm : ℝ) + 1 := by
        have hsub : S ⊆ range (sm + 1) := fun s hs ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S s hs))
        have heq : cnt = (S.card : ℝ) := by
          dsimp only [cnt, S]
          rw [Finset.card_filter, Nat.cast_sum]
          exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
        have hle_sm : S.card ≤ sm + 1 := (Finset.card_le_card hsub).trans_eq (card_range _)
        rw [heq]; exact_mod_cast hle_sm
      have hbd1 : cnt * (M c1 0 - M c0 0) ≤ (u₀ c0 - u₀ c1) + (M c1 0 - M c0 0) := by
        have := mul_le_mul_of_nonneg_right hcnt_bd (sub_nonneg.mpr hle)
        linarith
      have hbd2 : cnt * (M c1 0 - M c0 0) ≤ (L : ℝ) * (M c1 0 - M c0 0) :=
        mul_le_mul_of_nonneg_right hcnt_le (sub_nonneg.mpr hle)
      have hLge : (M c1 0 - M c0 0) ≤ 1 := hdiff_le
      rcases le_total (u₀ c0 + (L : ℝ) * M c0 0) (u₀ c1 + (L : ℝ) * M c1 0) with hm | hm
      · rw [min_eq_left hm]; nlinarith [hsm_min, hbd1, hLge, h1min]
      · rw [min_eq_right hm]; nlinarith [hbd2, h0min, h1min]
    · push Not at hex
      have hcnt0 : cnt = 0 := sum_eq_zero fun s hs ↦ by simp [hex s (mem_range.mp hs)]
      have hle_u : u₀ c0 ≤ u₀ c1 := by
        have h0a : a 0 = c0 := (hcov (a 0)).resolve_right (hex 0 (Nat.pos_of_ne_zero hL0))
        have := hfp.row_min 0 (Nat.zero_le L) c1
        simpa [genU, h0a] using this
      rw [hcnt0, zero_mul, add_zero,
        min_eq_left (by nlinarith : u₀ c0 + (L : ℝ) * M c0 0 ≤ u₀ c1 + (L : ℝ) * M c1 0),
        min_eq_left hle_u]
      linarith
  rcases le_total (M 0 0) (M 1 0) with h | h
  · exact hord 0 1 (by decide) h
  · exact hord 1 0 (by decide) h

private lemma shapiro_base_one_two {M : Matrix (Fin 1) (Fin 2) ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ 1)
    {u₀ : Fin 1 → ℝ} {w₀ : Fin 2 → ℝ} {a : ℕ → Fin 1} {b : ℕ → Fin 2} {L : ℕ}
    (hfp : GenMatrixFPUpTo M u₀ w₀ a b L) :
    genGap M u₀ w₀ a b L ≤ genGap M u₀ w₀ a b 0 + 1 := by
  -- Reduce to `shapiro_base_two_one` by negation and transposition (`M' i j = 1 - M j i`).
  let M' : Matrix (Fin 2) (Fin 1) ℝ := fun i j ↦ 1 - M j i
  let u₀' : Fin 2 → ℝ := fun i ↦ -w₀ i
  let w₀' : Fin 1 → ℝ := fun j ↦ -u₀ j
  have hU' (t : ℕ) (i : Fin 2) : genU M' u₀' a t i = (t : ℝ) - genW M w₀ a t i := by
    simp [genU, genW, M', u₀', sum_sub_distrib]; ring
  have hW' (t : ℕ) (j : Fin 1) : genW M' w₀' b t j = (t : ℝ) - genU M u₀ b t j := by
    simp [genU, genW, M', w₀', sum_sub_distrib]; ring
  have hfp' : GenMatrixFPUpTo M' u₀' w₀' b a L := by
    refine ⟨fun t ht i ↦ ?_, fun t ht j ↦ ?_⟩
    · rw [hU' t (b t), hU' t i]; linarith [hfp.col_max t ht i]
    · rw [hW' t j, hW' t (a t)]; linarith [hfp.row_min t ht j]
  have hgap_eq (t : ℕ) : genGap M' u₀' w₀' b a t = genGap M u₀ w₀ a b t := by
    dsimp [genGap]
    have hsup : univ.sup' univ_nonempty (genW M' w₀' b t) =
        (t : ℝ) - univ.inf' univ_nonempty (genU M u₀ b t) := by
      refine le_antisymm (sup'_le _ _ fun j _ ↦ ?_) ?_
      · rw [hW' t j]; linarith [inf'_le (genU M u₀ b t) (mem_univ j)]
      · obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (genU M u₀ b t)
        have hle := le_sup' (genW M' w₀' b t) (mem_univ j)
        rw [hW' t j, ← hj] at hle; exact hle
    have hinf : univ.inf' univ_nonempty (genU M' u₀' a t) =
        (t : ℝ) - univ.sup' univ_nonempty (genW M w₀ a t) := by
      refine le_antisymm ?_ (le_inf' _ _ fun i _ ↦ ?_)
      · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (genW M w₀ a t)
        have hle := inf'_le (genU M' u₀' a t) (mem_univ i)
        rw [hU' t i, ← hi] at hle; exact hle
      · rw [hU' t i]; linarith [le_sup' (genW M w₀ a t) (mem_univ i)]
    rw [hsup, hinf]; ring
  have h := shapiro_base_two_one (M := M') (fun i j ↦ by dsimp [M']; linarith [h1 j i])
    (fun i j ↦ by dsimp [M']; linarith [h0 j i]) hfp'
  rwa [hgap_eq L, hgap_eq 0] at h

/-- **Shapiro (1958) core induction** for arbitrary `Fin m × Fin n` matrices with entries in
`[0, 1]` and arbitrary initial offsets `(u₀, w₀)`:
for `k = m + n - 2 ≥ 1`, `genGap L ≤ genGap 0 + (4k - 3) * L^{(k-1)/k}`. -/
private theorem shapiro_gen_fp_bound_fin :
    ∀ k : ℕ, 1 ≤ k → ∀ (m n : ℕ) [NeZero m] [NeZero n],
      m + n - 2 ≤ k →
      ∀ (M : Matrix (Fin m) (Fin n) ℝ),
        (∀ i j, 0 ≤ M i j) → (∀ i j, M i j ≤ 1) →
        ∀ (u₀ : Fin m → ℝ) (w₀ : Fin n → ℝ) (a : ℕ → Fin m) (b : ℕ → Fin n) (L : ℕ),
          GenMatrixFPUpTo M u₀ w₀ a b L →
          genGap M u₀ w₀ a b L ≤
            genGap M u₀ w₀ a b 0 + (4 * (k : ℝ) - 3) * (L : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk0 : k' = 0
    · subst hk0
      intro m n hm hn hmn M h0 h1 u₀ w₀ a b L hfp
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm.out
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.out
      simp only [Nat.reduceAdd, Nat.cast_one, Nat.sub_self, Nat.cast_zero, zero_div,
        Real.rpow_zero, mul_one]
      have hcases : (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [shapiro_base_zero]; norm_num
      · linarith [shapiro_base_two_one h0 h1 hfp]
      · linarith [shapiro_base_one_two h0 h1 hfp]
    · have hk'_pos : 1 ≤ k' := Nat.pos_of_ne_zero hk0
      let k : ℕ := k' + 1
      have hk_ge2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk'_rpos : (0 : ℝ) < k' := by positivity
      intro m n hm hn hmn M h0 h1 u₀ w₀ a b L hfp
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm.out
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.out
      have hCk_eq : 4 * (k : ℝ) - 3 = 4 + (4 * (k' : ℝ) - 3) := by push_cast [k]; ring
      have hCk'_nn : 0 ≤ 4 * (k' : ℝ) - 3 := by
        have : (1 : ℝ) ≤ k' := by exact_mod_cast hk'_pos
        linarith
      -- Handle small `L = 0, 1` directly.
      by_cases hL1 : L ≤ 1
      · have hstep := genGap_step_le h0 h1 u₀ w₀ a b (Nat.zero_le L)
        simp only [Nat.sub_zero] at hstep
        by_cases hL0 : L = 0
        · subst hL0
          have hk4 : 0 ≤ 4 * (k : ℝ) - 3 := by
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
            linarith
          have : 0 ≤ (4 * (k : ℝ) - 3) * (0 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) :=
            mul_nonneg hk4 (by positivity)
          linarith
        · have hLeq1 : L = 1 := by omega
          subst hLeq1
          have hk4 : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
          have : (1 : ℝ) ≤ 4 * (k : ℝ) - 3 := by linarith
          simp only [Nat.cast_one, Real.one_rpow, mul_one] at hstep ⊢
          linarith
      have hL2 : 2 ≤ L := by omega
      have hLpos : (0 : ℝ) < L := by positivity
      -- Choose window length `θ = ⌈L^{k'/k}⌉`.
      let expK : ℝ := (k' : ℝ) / (k : ℝ)
      let θ : ℕ := Nat.ceil ((L : ℝ) ^ expK)
      have hpow_gt1 : 1 < (L : ℝ) ^ expK :=
        Real.one_lt_rpow (by exact_mod_cast hL2 : (1 : ℝ) < L) (by dsimp [expK]; positivity)
      have hθ_pos : 1 ≤ θ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      have hθ_ge : (L : ℝ) ^ expK ≤ (θ : ℝ) := Nat.le_ceil _
      have hθ_le_2pow : (θ : ℝ) ≤ 2 * (L : ℝ) ^ expK := by
        have hc : (θ : ℝ) < (L : ℝ) ^ expK + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      -- Case B step lemma: if some row or column is unplayed on `[s, s + θ]`, use `ih`.
      have hdrop_step (s : ℕ) (hs : s + θ ≤ L)
          (hmiss : (∃ i₀ : Fin m, ∀ t ∈ Finset.Icc s (s + θ), a t ≠ i₀) ∨
            (∃ j₀ : Fin n, ∀ t ∈ Finset.Icc s (s + θ), b t ≠ j₀)) :
          genGap M u₀ w₀ a b (s + θ) ≤
            genGap M u₀ w₀ a b s + (4 * (k' : ℝ) - 3) * (θ : ℝ) ^ (((k' - 1 : ℕ) : ℝ) / k') := by
        rcases hmiss with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
        · have hm_ge2 : 2 ≤ m := by
            by_contra hlt
            have hm1' : m = 1 := by omega
            have := hi₀ s (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right s θ⟩)
            exact this (by subst hm1'; exact Subsingleton.elim _ _)
          have : NeZero (m - 1) := ⟨by omega⟩
          have hm_eq : (m - 1) + 1 = m := by omega
          let castI : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq
          let i₀' : Fin ((m - 1) + 1) := castI.symm i₀
          let emb : Fin (m - 1) ↪ Fin m :=
            ⟨fun i ↦ castI (i₀'.succAbove i),
              castI.injective.comp Fin.succAbove_right_injective⟩
          let M' : Matrix (Fin (m - 1)) (Fin n) ℝ := fun i j ↦ M (emb i) j
          let u₀' : Fin (m - 1) → ℝ := fun i ↦ genU M u₀ b s (emb i)
          let w₀' : Fin n → ℝ := genW M w₀ a s
          have hmem_emb (t : ℕ) (ht : t ≤ θ) : ∃ i : Fin (m - 1), emb i = a (s + t) := by
            have hne : a (s + t) ≠ i₀ := hi₀ (s + t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hne' : castI.symm (a (s + t)) ≠ i₀' := fun h ↦ hne (castI.symm.injective h)
            obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne'
            exact ⟨i, by simp [emb, hi]⟩
          let a' : ℕ → Fin (m - 1) := fun t ↦
            if ht : t ≤ θ then (hmem_emb t ht).choose else ⟨0, by omega⟩
          have ha'_eq (t : ℕ) (ht : t ≤ θ) : emb (a' t) = a (s + t) := by
            simp only [a', dite_eq_left ht]; exact (hmem_emb t ht).choose_spec
          let b' : ℕ → Fin n := fun t ↦ b (s + t)
          have hU'_eq (t : ℕ) (i : Fin (m - 1)) :
              genU M' u₀' b' t i = genU M u₀ b (s + t) (emb i) := by
            exact (genU_add M u₀ b s t (emb i)).symm
          have hW'_eq (t : ℕ) (ht : t ≤ θ) (j : Fin n) :
              genW M' w₀' a' t j = genW M w₀ a (s + t) j := by
            rw [genW_add M w₀ a s t j]
            dsimp [genW, M', w₀']
            congr 1; exact sum_congr rfl fun r hr ↦ by
              rw [ha'_eq r ((mem_range.mp hr).le.trans ht)]
          have hfp' : GenMatrixFPUpTo M' u₀' w₀' a' b' θ := by
            refine ⟨fun t ht i ↦ ?_, fun t ht j ↦ ?_⟩
            · rw [hU'_eq t (a' t), hU'_eq t i, ha'_eq t ht]
              exact hfp.row_min (s + t) (by omega) (emb i)
            · rw [hW'_eq t ht j, hW'_eq t ht (b' t)]
              exact hfp.col_max (s + t) (by omega) j
          have hih := ih hk'_pos (m - 1) n (by omega) M'
            (fun i j ↦ h0 (emb i) j) (fun i j ↦ h1 (emb i) j) u₀' w₀' a' b' θ hfp'
          have hgap0 : genGap M' u₀' w₀' a' b' 0 ≤ genGap M u₀ w₀ a b s := by
            dsimp [genGap]
            have hW0 : univ.sup' univ_nonempty (genW M' w₀' a' 0) =
                univ.sup' univ_nonempty (genW M w₀ a s) := by
              congr 1; ext j; simp [genW, w₀']
            have hU0 : univ.inf' univ_nonempty (genU M u₀ b s) ≤
                univ.inf' univ_nonempty (genU M' u₀' b' 0) :=
              le_inf' _ _ fun i _ ↦ by
                have h := inf'_le (genU M u₀ b s) (mem_univ (emb i))
                exact h.trans_eq (by simp [genU, u₀'])
            linarith
          have hgapθ : genGap M u₀ w₀ a b (s + θ) = genGap M' u₀' w₀' a' b' θ := by
            dsimp [genGap]
            have hWθ : univ.sup' univ_nonempty (genW M' w₀' a' θ) =
                univ.sup' univ_nonempty (genW M w₀ a (s + θ)) :=
              congrArg _ (funext fun j ↦ hW'_eq θ le_rfl j)
            have hUθ : univ.inf' univ_nonempty (genU M' u₀' b' θ) =
                univ.inf' univ_nonempty (genU M u₀ b (s + θ)) := by
              refine le_antisymm ?_ (le_inf' _ _ fun i _ ↦ ?_)
              · have := inf'_le (genU M' u₀' b' θ) (mem_univ (a' θ))
                rw [hU'_eq θ (a' θ), ha'_eq θ le_rfl] at this
                exact this.trans (le_inf' _ _ fun i _ ↦ hfp.row_min (s + θ) hs i)
              · rw [hU'_eq θ i]; exact inf'_le (genU M u₀ b (s + θ)) (mem_univ (emb i))
            rw [hWθ, hUθ]
          linarith
        · have hn_ge2 : 2 ≤ n := by
            by_contra hlt
            have hn1' : n = 1 := by omega
            have := hj₀ s (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right s θ⟩)
            exact this (by subst hn1'; exact Subsingleton.elim _ _)
          have : NeZero (n - 1) := ⟨by omega⟩
          have hn_eq : (n - 1) + 1 = n := by omega
          let castJ : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq
          let j₀' : Fin ((n - 1) + 1) := castJ.symm j₀
          let emb : Fin (n - 1) ↪ Fin n :=
            ⟨fun j ↦ castJ (j₀'.succAbove j),
              castJ.injective.comp Fin.succAbove_right_injective⟩
          let M' : Matrix (Fin m) (Fin (n - 1)) ℝ := fun i j ↦ M i (emb j)
          let u₀' : Fin m → ℝ := genU M u₀ b s
          let w₀' : Fin (n - 1) → ℝ := fun j ↦ genW M w₀ a s (emb j)
          have hmem_emb (t : ℕ) (ht : t ≤ θ) : ∃ j : Fin (n - 1), emb j = b (s + t) := by
            have hne : b (s + t) ≠ j₀ := hj₀ (s + t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hne' : castJ.symm (b (s + t)) ≠ j₀' := fun h ↦ hne (castJ.symm.injective h)
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne'
            exact ⟨j, by simp [emb, hj]⟩
          let a' : ℕ → Fin m := fun t ↦ a (s + t)
          let b' : ℕ → Fin (n - 1) := fun t ↦
            if ht : t ≤ θ then (hmem_emb t ht).choose else ⟨0, by omega⟩
          have hb'_eq (t : ℕ) (ht : t ≤ θ) : emb (b' t) = b (s + t) := by
            simp only [b', dite_eq_left ht]; exact (hmem_emb t ht).choose_spec
          have hW'_eq (t : ℕ) (j : Fin (n - 1)) :
              genW M' w₀' a' t j = genW M w₀ a (s + t) (emb j) := by
            exact (genW_add M w₀ a s t (emb j)).symm
          have hU'_eq (t : ℕ) (ht : t ≤ θ) (i : Fin m) :
              genU M' u₀' b' t i = genU M u₀ b (s + t) i := by
            rw [genU_add M u₀ b s t i]
            dsimp [genU, M', u₀']
            congr 1; exact sum_congr rfl fun r hr ↦ by
              rw [hb'_eq r ((mem_range.mp hr).le.trans ht)]
          have hfp' : GenMatrixFPUpTo M' u₀' w₀' a' b' θ := by
            refine ⟨fun t ht i ↦ ?_, fun t ht j ↦ ?_⟩
            · rw [hU'_eq t ht (a' t), hU'_eq t ht i]
              exact hfp.row_min (s + t) (by omega) i
            · rw [hW'_eq t j, hW'_eq t (b' t), hb'_eq t ht]
              exact hfp.col_max (s + t) (by omega) (emb j)
          have hih := ih hk'_pos m (n - 1) (by omega) M'
            (fun i j ↦ h0 i (emb j)) (fun i j ↦ h1 i (emb j)) u₀' w₀' a' b' θ hfp'
          have hgap0 : genGap M' u₀' w₀' a' b' 0 ≤ genGap M u₀ w₀ a b s := by
            dsimp [genGap]
            have hU0 : univ.inf' univ_nonempty (genU M' u₀' b' 0) =
                univ.inf' univ_nonempty (genU M u₀ b s) := by
              congr 1; ext i; simp [genU, u₀']
            have hW0 : univ.sup' univ_nonempty (genW M' w₀' a' 0) ≤
                univ.sup' univ_nonempty (genW M w₀ a s) :=
              sup'_le _ _ fun j _ ↦ by
                have h := le_sup' (genW M w₀ a s) (mem_univ (emb j))
                have heq : genW M' w₀' a' 0 j = genW M w₀ a s (emb j) := by simp [genW, w₀']
                exact heq.trans_le h
            linarith
          have hgapθ : genGap M u₀ w₀ a b (s + θ) = genGap M' u₀' w₀' a' b' θ := by
            dsimp [genGap]
            have hUθ : univ.inf' univ_nonempty (genU M' u₀' b' θ) =
                univ.inf' univ_nonempty (genU M u₀ b (s + θ)) :=
              congrArg _ (funext fun i ↦ hU'_eq θ le_rfl i)
            have hWθ : univ.sup' univ_nonempty (genW M' w₀' a' θ) =
                univ.sup' univ_nonempty (genW M w₀ a (s + θ)) := by
              refine le_antisymm (sup'_le _ _ fun j _ ↦ ?_) ?_
              · rw [hW'_eq θ j]; exact le_sup' (genW M w₀ a (s + θ)) (mem_univ (emb j))
              · have := le_sup' (genW M' w₀' a' θ) (mem_univ (b' θ))
                rw [hW'_eq θ (b' θ), hb'_eq θ le_rfl] at this
                exact (sup'_le _ _ fun j _ ↦ hfp.col_max (s + θ) hs j).trans this
            rw [hWθ, hUθ]
          linarith
      -- Walk backward from `L` in steps of `θ`.
      let dStep : ℝ := (4 * (k' : ℝ) - 3) * (θ : ℝ) ^ (((k' - 1 : ℕ) : ℝ) / k')
      have hwalk : ∀ r : ℕ, r ≤ L →
          genGap M u₀ w₀ a b r ≤ genGap M u₀ w₀ a b 0 + 2 * (θ : ℝ) + (r / θ : ℕ) * dStep := by
        intro r
        induction r using Nat.strongRecOn with
        | ind r ihr =>
          intro hrL
          by_cases hsmall : r < θ
          · have hst := genGap_step_le h0 h1 u₀ w₀ a b (Nat.zero_le r)
            simp only [Nat.sub_zero] at hst
            have hr_lt : (r : ℝ) ≤ θ := by exact_mod_cast hsmall.le
            have hd_nn : 0 ≤ ((r / θ : ℕ) : ℝ) * dStep :=
              mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCk'_nn (by positivity))
            linarith
          · have hθr : θ ≤ r := not_lt.mp hsmall
            by_cases hfull : (∀ i : Fin m, ∃ t ∈ Finset.Icc (r - θ) r, a t = i) ∧
                (∀ j : Fin n, ∃ t ∈ Finset.Icc (r - θ) r, b t = j)
            · have hf := genGap_full_support_le h0 h1 hfp (Nat.sub_le r θ) hrL hfull.1 hfull.2
              rw [show r - (r - θ) = θ by omega] at hf
              have hd_nn : 0 ≤ ((r / θ : ℕ) : ℝ) * dStep :=
                mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCk'_nn (by positivity))
              linarith
            · have hmiss : (∃ i₀ : Fin m, ∀ t ∈ Finset.Icc (r - θ) (r - θ + θ), a t ≠ i₀) ∨
                  (∃ j₀ : Fin n, ∀ t ∈ Finset.Icc (r - θ) (r - θ + θ), b t ≠ j₀) := by
                rw [show r - θ + θ = r by omega]
                by_contra hnot; push Not at hnot; exact hfull hnot
              have hds := hdrop_step (r - θ) (by omega) hmiss
              rw [show r - θ + θ = r by omega] at hds
              have hprev := ihr (r - θ) (by omega) (by omega)
              have hdiv : ((r - θ) / θ + 1 : ℕ) = r / θ := by
                rw [← Nat.add_div_right (r - θ) hθ_pos, show r - θ + θ = r by omega]
              have hdivR : (((r - θ) / θ : ℕ) : ℝ) * dStep + dStep = ((r / θ : ℕ) : ℝ) * dStep := by
                rw [← hdiv, Nat.cast_add, Nat.cast_one]; ring
              linarith
      have hfinal := hwalk L le_rfl
      have hterm1 : 2 * (θ : ℝ) ≤ 4 * (L : ℝ) ^ expK := by linarith [hθ_le_2pow]
      have hterm2 : ((L / θ : ℕ) : ℝ) * dStep ≤ (4 * (k' : ℝ) - 3) * (L : ℝ) ^ expK := by
        have hq_le : ((L / θ : ℕ) : ℝ) * (θ : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self L θ
        have hθ_rpos : (0 : ℝ) < θ := by positivity
        have hθ_pow : (θ : ℝ) * (θ : ℝ) ^ (-1 / (k' : ℝ)) =
            (θ : ℝ) ^ (((k' - 1 : ℕ) : ℝ) / k') := by
          calc (θ : ℝ) * (θ : ℝ) ^ (-1 / (k' : ℝ))
              = (θ : ℝ) ^ (1 : ℝ) * (θ : ℝ) ^ (-1 / (k' : ℝ)) := by rw [Real.rpow_one]
            _ = (θ : ℝ) ^ (1 + -1 / (k' : ℝ)) := (Real.rpow_add hθ_rpos _ _).symm
            _ = (θ : ℝ) ^ (((k' - 1 : ℕ) : ℝ) / k') := by
                congr 1; rw [Nat.cast_sub hk'_pos]; field_simp [hk'_rpos.ne']; ring
        have hneg_le : (θ : ℝ) ^ (-1 / (k' : ℝ)) ≤ (L : ℝ) ^ (-1 / (k : ℝ)) := by
          calc (θ : ℝ) ^ (-1 / (k' : ℝ))
              ≤ ((L : ℝ) ^ expK) ^ (-1 / (k' : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hθ_ge
                  (by rw [div_nonpos_iff]; right; exact ⟨by norm_num, hk'_rpos.le⟩)
            _ = (L : ℝ) ^ (expK * (-1 / (k' : ℝ))) := (Real.rpow_mul hLpos.le _ _).symm
            _ = (L : ℝ) ^ (-1 / (k : ℝ)) := by
                congr 1; dsimp [expK]; field_simp [hk'_rpos.ne', hk_pos.ne']
        have hL_pow : (L : ℝ) * (L : ℝ) ^ (-1 / (k : ℝ)) = (L : ℝ) ^ expK := by
          calc (L : ℝ) * (L : ℝ) ^ (-1 / (k : ℝ))
              = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-1 / (k : ℝ)) := by rw [Real.rpow_one]
            _ = (L : ℝ) ^ (1 + -1 / (k : ℝ)) := (Real.rpow_add hLpos _ _).symm
            _ = (L : ℝ) ^ expK := by
                congr 1; dsimp [expK]; push_cast [k]; field_simp [hk_pos.ne']; ring
        calc ((L / θ : ℕ) : ℝ) * dStep
            = (4 * (k' : ℝ) - 3) * (((L / θ : ℕ) : ℝ) * (θ : ℝ)) *
                (θ : ℝ) ^ (-1 / (k' : ℝ)) := by dsimp [dStep]; rw [← hθ_pow]; ring
          _ ≤ (4 * (k' : ℝ) - 3) * (L : ℝ) * (L : ℝ) ^ (-1 / (k : ℝ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hq_le hCk'_nn) hneg_le
                (by positivity) (mul_nonneg hCk'_nn hLpos.le)
          _ = (4 * (k' : ℝ) - 3) * (L : ℝ) ^ expK := by rw [mul_assoc, hL_pow]
      have hexp_eq : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = expK := by simp [k, expK]
      rw [hexp_eq, hCk_eq]
      linarith

private lemma dualityGap_eq_genGap_div {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J ℝ) (a : ℕ → I) (b : ℕ → J) {T : ℕ} (hT : 0 < T) :
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v)
      (matrixFictitiousBeliefs a b T).1 (matrixFictitiousBeliefs a b T).2 =
    genGap M (fun _ ↦ 0) (fun _ ↦ 0) a b T / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [dualityGap_matrix_eq]
  have hU := mul_matrixRowLosses_empirical M b hT
  have hW := mul_matrixColumnLosses_empirical M a hT
  have hsup : (T : ℝ) * matrixGameUpperValue M (empiricalDistribution a T) =
      univ.sup' univ_nonempty (genW M (fun _ ↦ 0) a T) := by
    dsimp [matrixGameUpperValue]
    refine le_antisymm ?_ (sup'_le _ _ fun j _ ↦ ?_)
    · obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty
        (matrixColumnLosses M (empiricalDistribution a T))
      rw [hj, hW j]; exact le_sup' _ (mem_univ j)
    · rw [← hW j]; exact mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ j)) hTpos.le
  have hinf : (T : ℝ) * matrixGameLowerValue M (empiricalDistribution b T) =
      univ.inf' univ_nonempty (genU M (fun _ ↦ 0) b T) := by
    dsimp [matrixGameLowerValue]
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty
      (fun i ↦ -matrixRowLosses M (empiricalDistribution b T) i)
    have hval :
        -univ.sup' univ_nonempty (fun i ↦ -matrixRowLosses M (empiricalDistribution b T) i) =
        matrixRowLosses M (empiricalDistribution b T) i := by rw [hi, neg_neg]
    rw [hval, hU i]
    refine le_antisymm (le_inf' _ _ fun i' _ ↦ ?_) (inf'_le _ (mem_univ i))
    rw [← hU i', ← hU i]
    have hle := le_sup' (fun i ↦ -matrixRowLosses M (empiricalDistribution b T) i) (mem_univ i')
    rw [hi] at hle
    exact mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp hle) hTpos.le
  dsimp [genGap, matrixFictitiousBeliefs]
  rw [eq_div_iff hTpos.ne', mul_comm, mul_sub, hsup, hinf]

private lemma row_best_response_genU {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    {M : Matrix I J ℝ} {a : ℕ → I} {b : ℕ → J} (hfp : IsMatrixFictitiousPlay M a b)
    (r : ℕ) (i : I) :
    genU M (fun _ ↦ 0) b (r + 1) (a (r + 1)) ≤ genU M (fun _ ↦ 0) b (r + 1) i := by
  have h1 := (hfp r).1
  dsimp only [matrixFictitiousBeliefs] at h1
  have h2 : matrixRowLosses M (empiricalDistribution b (r + 1)) (a (r + 1)) ≤
      matrixRowLosses M (empiricalDistribution b (r + 1)) i := by
    rw [h1]
    have hle := matrixLowerValue_le_loss M (empiricalDistribution b (r + 1)) (single_mem_simplex i)
    refine hle.trans_eq ?_
    simp [matrixRowLosses, mulVec, dotProduct, smul_eq_mul, Pi.single_apply]
  rw [← mul_matrixRowLosses_empirical M b (Nat.succ_pos r),
      ← mul_matrixRowLosses_empirical M b (Nat.succ_pos r)]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

private lemma col_best_response_genW {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    {M : Matrix I J ℝ} {a : ℕ → I} {b : ℕ → J} (hfp : IsMatrixFictitiousPlay M a b)
    (r : ℕ) (j : J) :
    genW M (fun _ ↦ 0) a (r + 1) j ≤ genW M (fun _ ↦ 0) a (r + 1) (b (r + 1)) := by
  have h1 := (hfp r).2
  dsimp only [matrixFictitiousBeliefs] at h1
  have h2 : matrixColumnLosses M (empiricalDistribution a (r + 1)) j ≤
      matrixColumnLosses M (empiricalDistribution a (r + 1)) (b (r + 1)) := by
    rw [h1]
    have hle := matrixLoss_le_upperValue M (empiricalDistribution a (r + 1)) (single_mem_simplex j)
    refine (Eq.le ?_).trans hle
    simp [matrixColumnLosses, mulVec, dotProduct, smul_eq_mul, Pi.single_apply, mul_comm]
  rw [← mul_matrixColumnLosses_empirical M a (Nat.succ_pos r),
      ← mul_matrixColumnLosses_empirical M a (Nat.succ_pos r)]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- **Robinson's full-support finite-time duality-gap bound (`11.02`, `[robinson1951]`).**
If `|M i j| ≤ B` and every row action `i ∈ I` and column action `j ∈ J` is played at least once
during `[s, T]` (`1 ≤ s ≤ T`) along any simultaneous discrete fictitious play trajectory, then
`dualityGap (x_T, y_T) ≤ 4 B (T - s) / T`.

This differs from `[robinson1951]` by stating the explicit finite-time oscillation inequality
for `IsMatrixFictitiousPlay` under arbitrary tie-breaking and scaling `|M i j| ≤ B`. -/
@[main_result, cite robinson1951 "Lemma 2 (Full-support oscillation bound)" (relation := adapted),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lastIterate)]
theorem robinson_full_support_duality_gap_le {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    {M : Matrix I J ℝ} {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B)
    {a : ℕ → I} {b : ℕ → J} (hfp : IsMatrixFictitiousPlay M a b)
    {s T : ℕ} (hs : 1 ≤ s) (hsT : s ≤ T)
    (hfullI : ∀ i : I, ∃ t ∈ Finset.Icc s T, a t = i)
    (hfullJ : ∀ j : J, ∃ t ∈ Finset.Icc s T, b t = j) :
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v)
      (matrixFictitiousBeliefs a b T).1 (matrixFictitiousBeliefs a b T).2 ≤
      4 * B * (T - s : ℕ) / (T : ℝ) := by
  have hTpos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (hs.trans hsT)
  by_cases hB0 : B = 0
  · subst hB0
    have hM0 : M = 0 := by ext i j; exact abs_nonpos_iff.mp (hM i j)
    subst hM0
    rw [dualityGap_eq_genGap_div (0 : Matrix I J ℝ) a b hTpos]
    have hW0 : genW (0 : Matrix I J ℝ) (fun _ ↦ 0) a T = fun _ ↦ 0 := by ext; simp [genW]
    have hU0 : genU (0 : Matrix I J ℝ) (fun _ ↦ 0) b T = fun _ ↦ 0 := by ext; simp [genU]
    simp [genGap, hW0, hU0]
  have hU_diff (t : ℕ) (ht : t ≤ T) (i : I) :
      |genU M (fun _ ↦ 0) b T i - genU M (fun _ ↦ 0) b t i| ≤ B * (T - t : ℕ) := by
    have heq : genU M (fun _ ↦ 0) b T i - genU M (fun _ ↦ 0) b t i =
        ∑ r ∈ range (T - t), M i (b (t + r)) := by
      have := genU_add M (fun _ ↦ 0) b t (T - t) i
      rw [show t + (T - t) = T by omega] at this
      dsimp [genU] at this ⊢; linarith
    rw [heq]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun r _ ↦ hM i _).trans_eq (by simp [mul_comm]))
  have hW_diff (t : ℕ) (ht : t ≤ T) (j : J) :
      |genW M (fun _ ↦ 0) a T j - genW M (fun _ ↦ 0) a t j| ≤ B * (T - t : ℕ) := by
    have heq : genW M (fun _ ↦ 0) a T j - genW M (fun _ ↦ 0) a t j =
        ∑ r ∈ range (T - t), M (a (t + r)) j := by
      have := genW_add M (fun _ ↦ 0) a t (T - t) j
      rw [show t + (T - t) = T by omega] at this
      dsimp [genW] at this ⊢; linarith
    rw [heq]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun r _ ↦ hM _ j).trans_eq (by simp [mul_comm]))
  have hosc_bound : genGap M (fun _ ↦ 0) (fun _ ↦ 0) a b T ≤ 4 * B * (T - s : ℕ) := by
    have hU_osc (i i' : I) : genU M (fun _ ↦ 0) b T i - genU M (fun _ ↦ 0) b T i' ≤
        2 * B * (T - s : ℕ) := by
      obtain ⟨t, ht, hta⟩ := hfullI i
      rw [Finset.mem_Icc] at ht
      have hst_sub : ((T - t : ℕ) : ℝ) ≤ (T - s : ℕ) := by
        exact_mod_cast Nat.sub_le_sub_left ht.1 T
      have hmin : genU M (fun _ ↦ 0) b t i ≤ genU M (fun _ ↦ 0) b t i' := by
        have := row_best_response_genU hfp (t - 1) i'
        rwa [show t - 1 + 1 = t by omega, hta] at this
      have h1 := (abs_le.mp (hU_diff t ht.2 i)).2
      have h2 := (abs_le.mp (hU_diff t ht.2 i')).1
      nlinarith
    have hW_osc (j j' : J) : genW M (fun _ ↦ 0) a T j' - genW M (fun _ ↦ 0) a T j ≤
        2 * B * (T - s : ℕ) := by
      obtain ⟨t, ht, htb⟩ := hfullJ j
      rw [Finset.mem_Icc] at ht
      have hst_sub : ((T - t : ℕ) : ℝ) ≤ (T - s : ℕ) := by
        exact_mod_cast Nat.sub_le_sub_left ht.1 T
      have hmax : genW M (fun _ ↦ 0) a t j' ≤ genW M (fun _ ↦ 0) a t j := by
        have := col_best_response_genW hfp (t - 1) j'
        rwa [show t - 1 + 1 = t by omega, htb] at this
      have h1 := (abs_le.mp (hW_diff t ht.2 j')).2
      have h2 := (abs_le.mp (hW_diff t ht.2 j)).1
      nlinarith
    let x := empiricalDistribution a T
    let y := empiricalDistribution b T
    have hx : x ∈ simplex I := empiricalDistribution_mem a hTpos
    have hy : y ∈ simplex J := empiricalDistribution_mem b hTpos
    have hbal : ∑ j : J, y j * genW M (fun _ ↦ 0) a T j =
        ∑ i : I, x i * genU M (fun _ ↦ 0) b T i := by
      rw [sum_empiricalDistribution_mul b T, sum_empiricalDistribution_mul a T]
      simp only [genW, genU, zero_add]; congr 1; exact sum_comm
    obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (genU M (fun _ ↦ 0) b T)
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' univ_nonempty (genW M (fun _ ↦ 0) a T)
    have hUavg : ∑ i : I, x i * genU M (fun _ ↦ 0) b T i ≤
        univ.inf' univ_nonempty (genU M (fun _ ↦ 0) b T) + 2 * B * (T - s : ℕ) := by
      calc ∑ i : I, x i * genU M (fun _ ↦ 0) b T i
          ≤ ∑ i : I, x i * (genU M (fun _ ↦ 0) b T i₀ + 2 * B * (T - s : ℕ)) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [hU_osc i i₀]) (hx.1 i)
        _ = _ := by rw [← sum_mul, hx.2, one_mul, hi₀]
    have hWavg : univ.sup' univ_nonempty (genW M (fun _ ↦ 0) a T) - 2 * B * (T - s : ℕ) ≤
        ∑ j : J, y j * genW M (fun _ ↦ 0) a T j := by
      calc _ = ∑ j : J, y j * (genW M (fun _ ↦ 0) a T j₀ - 2 * B * (T - s : ℕ)) := by
            rw [← sum_mul, hy.2, one_mul, hj₀]
        _ ≤ _ := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by linarith [hW_osc j j₀]) (hy.1 j)
    dsimp [genGap]; linarith
  rw [dualityGap_eq_genGap_div M a b hTpos]
  exact div_le_div_of_nonneg_right hosc_bound (Nat.cast_nonneg T)

/-- **Shapiro's finite-time convergence rate for discrete zero-sum fictitious play
(`11.02`, `[robinson1951]`, `[shapiro1958]`).**
On ANY finite `|I| × |J|` zero-sum matrix game `M` with `|I| + |J| ≥ 3` and `|M i j| ≤ B`, for
ANY simultaneous discrete fictitious play trajectory `IsMatrixFictitiousPlay M a b` (with
arbitrary tie-breaking!) and ANY horizon `T ≥ 1`:
`dualityGap (x_T, y_T) ≤ 2 B (4 (|I| + |J|) - 10) T^{-1 / (|I| + |J| - 2)}`.

This differs from `[shapiro1958]` by giving an explicit constant `2 B (4 (|I| + |J|) - 10)`
valid for all `T ≥ 1` and arbitrary tie-breaking on `IsMatrixFictitiousPlay`. -/
@[main_result, cite shapiro1958 "Note on a computation method in the theory of games"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "O(T^{-1/(m+n-2)})")]
theorem robinson_shapiro_duality_gap_rate {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    {M : Matrix I J ℝ} {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B)
    (hsize : 3 ≤ Fintype.card I + Fintype.card J)
    {a : ℕ → I} {b : ℕ → J} (hfp : IsMatrixFictitiousPlay M a b)
    {T : ℕ} (hT : 1 ≤ T) :
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v)
      (matrixFictitiousBeliefs a b T).1 (matrixFictitiousBeliefs a b T).2 ≤
      2 * B * (4 * ((Fintype.card I + Fintype.card J : ℕ) : ℝ) - 10) *
        (T : ℝ) ^ (-(1 : ℝ) / ((Fintype.card I + Fintype.card J - 2 : ℕ) : ℝ)) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hM0 : M = 0 := by ext i j; exact abs_nonpos_iff.mp (hM i j)
    subst hM0
    rw [dualityGap_eq_genGap_div (0 : Matrix I J ℝ) a b (by omega)]
    have hW0 : genW (0 : Matrix I J ℝ) (fun _ ↦ 0) a T = fun _ ↦ 0 := by ext; simp [genW]
    have hU0 : genU (0 : Matrix I J ℝ) (fun _ ↦ 0) b T = fun _ ↦ 0 := by ext; simp [genU]
    simp [genGap, hW0, hU0]
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  let m := Fintype.card I; let n := Fintype.card J; let k := m + n - 2
  have hk_pos : 1 ≤ k := by omega
  have hk_rpos : (0 : ℝ) < k := by positivity
  have : NeZero m := ⟨Fintype.card_pos.ne'⟩
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let eI : I ≃ Fin m := Fintype.equivFin I
  let eJ : J ≃ Fin n := Fintype.equivFin J
  let M' : Matrix (Fin m) (Fin n) ℝ := fun i j ↦ (M (eI.symm i) (eJ.symm j) + B) / (2 * B)
  have hM'0 : ∀ i j, 0 ≤ M' i j := fun i j ↦
    div_nonneg (by linarith [(abs_le.mp (hM (eI.symm i) (eJ.symm j))).1]) (by positivity)
  have hM'1 : ∀ i j, M' i j ≤ 1 := fun i j ↦
    (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp (hM (eI.symm i) (eJ.symm j))).2])
  let a' : ℕ → Fin m := fun r ↦ eI (a (r + 1))
  let b' : ℕ → Fin n := fun r ↦ eJ (b (r + 1))
  let u₀' : Fin m → ℝ := fun i ↦ M' i (eJ (b 0))
  let w₀' : Fin n → ℝ := fun j ↦ M' (eI (a 0)) j
  have hU_rel (r : ℕ) (i : Fin m) :
      genU M' u₀' b' r i =
        (genU M (fun _ ↦ 0) b (r + 1) (eI.symm i) + ((r + 1 : ℕ) : ℝ) * B) / (2 * B) := by
    dsimp [genU, u₀', M', b']
    rw [sum_range_succ']
    simp only [Equiv.symm_apply_apply, zero_add, ← sum_div, sum_add_distrib, sum_const,
      card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hBpos.ne']; ring
  have hW_rel (r : ℕ) (j : Fin n) :
      genW M' w₀' a' r j =
        (genW M (fun _ ↦ 0) a (r + 1) (eJ.symm j) + ((r + 1 : ℕ) : ℝ) * B) / (2 * B) := by
    dsimp [genW, w₀', M', a']
    rw [sum_range_succ']
    simp only [Equiv.symm_apply_apply, zero_add, ← sum_div, sum_add_distrib, sum_const,
      card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hBpos.ne']; ring
  have hfp' : GenMatrixFPUpTo M' u₀' w₀' a' b' (T - 1) := by
    refine ⟨fun r _ i ↦ ?_, fun r _ j ↦ ?_⟩
    · rw [hU_rel r (a' r), hU_rel r i]
      refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) (by positivity)
      simpa only [a', Equiv.symm_apply_apply] using row_best_response_genU hfp r (eI.symm i)
    · rw [hW_rel r j, hW_rel r (b' r)]
      refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) (by positivity)
      simpa only [b', Equiv.symm_apply_apply] using col_best_response_genW hfp r (eJ.symm j)
  have hsh := shapiro_gen_fp_bound_fin k hk_pos m n le_rfl M' hM'0 hM'1 u₀' w₀' a' b' (T - 1) hfp'
  have hgap0_le : genGap M' u₀' w₀' a' b' 0 ≤ 1 := by
    dsimp [genGap]
    have hsup : univ.sup' univ_nonempty (genW M' w₀' a' 0) ≤ 1 :=
      sup'_le _ _ fun j _ ↦ by
        simp only [genW, Finset.range_zero, sum_empty, add_zero, w₀']
        exact hM'1 (eI (a 0)) j
    have hinf : 0 ≤ univ.inf' univ_nonempty (genU M' u₀' b' 0) :=
      le_inf' _ _ fun i _ ↦ by
        simp only [genU, Finset.range_zero, sum_empty, add_zero, u₀']
        exact hM'0 i (eJ (b 0))
    linarith
  have hgapT_eq : genGap M' u₀' w₀' a' b' (T - 1) =
      genGap M (fun _ ↦ 0) (fun _ ↦ 0) a b T / (2 * B) := by
    dsimp [genGap]
    have hsup : univ.sup' univ_nonempty (genW M' w₀' a' (T - 1)) =
        (univ.sup' univ_nonempty (genW M (fun _ ↦ 0) a T) + (T : ℝ) * B) / (2 * B) := by
      refine le_antisymm (sup'_le _ _ fun j _ ↦ ?_) ?_
      · rw [hW_rel (T - 1) j, show T - 1 + 1 = T by omega]
        exact div_le_div_of_nonneg_right
          (add_le_add_left (le_sup' _ (mem_univ (eJ.symm j))) _) (by positivity)
      · obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (genW M (fun _ ↦ 0) a T)
        have hle := le_sup' (genW M' w₀' a' (T - 1)) (mem_univ (eJ j))
        rw [hW_rel (T - 1) (eJ j), show T - 1 + 1 = T by omega,
          Equiv.symm_apply_apply, ← hj] at hle
        exact hle
    have hinf : univ.inf' univ_nonempty (genU M' u₀' b' (T - 1)) =
        (univ.inf' univ_nonempty (genU M (fun _ ↦ 0) b T) + (T : ℝ) * B) / (2 * B) := by
      refine le_antisymm ?_ (le_inf' _ _ fun i _ ↦ ?_)
      · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (genU M (fun _ ↦ 0) b T)
        have hle := inf'_le (genU M' u₀' b' (T - 1)) (mem_univ (eI i))
        rw [hU_rel (T - 1) (eI i), show T - 1 + 1 = T by omega,
          Equiv.symm_apply_apply, ← hi] at hle
        exact hle
      · rw [hU_rel (T - 1) i, show T - 1 + 1 = T by omega]
        exact div_le_div_of_nonneg_right
          (add_le_add_left (inf'_le _ (mem_univ (eI.symm i))) _) (by positivity)
    rw [hsup, hinf]; field_simp [hBpos.ne']; ring
  have hpow_le : ((T - 1 : ℕ) : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) ≤ (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le T 1) (by positivity)
  have hone_le_pow : (1 : ℝ) ≤ (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) :=
    Real.one_le_rpow (by exact_mod_cast hT : (1 : ℝ) ≤ T) (by positivity)
  have hC_nn : 0 ≤ 4 * (k : ℝ) - 3 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    linarith
  have hbd' : genGap M (fun _ ↦ 0) (fun _ ↦ 0) a b T / (2 * B) ≤
      (4 * (k : ℝ) - 2) * (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) := by
    rw [← hgapT_eq]; nlinarith [hsh, hgap0_le, hpow_le, hone_le_pow, hC_nn]
  have hconst_eq : 4 * (k : ℝ) - 2 = 4 * ((m + n : ℕ) : ℝ) - 10 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 2 ≤ m + n)]; push_cast; ring
  have hexp_div : (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) / (T : ℝ) = (T : ℝ) ^ (-(1 : ℝ) / k) := by
    calc (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) / (T : ℝ)
        = (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) / (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k - 1) := (Real.rpow_sub hTpos _ _).symm
      _ = (T : ℝ) ^ (-(1 : ℝ) / k) := by
          congr 1; rw [Nat.cast_sub hk_pos]; field_simp [hk_rpos.ne']; ring
  rw [dualityGap_eq_genGap_div M a b (by omega)]
  have hmul : genGap M (fun _ ↦ 0) (fun _ ↦ 0) a b T ≤
      2 * B * (4 * (k : ℝ) - 2) * (T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mp hbd'
    linarith
  calc genGap M (fun _ ↦ 0) (fun _ ↦ 0) a b T / (T : ℝ)
      ≤ 2 * B * (4 * (k : ℝ) - 2) * ((T : ℝ) ^ (((k - 1 : ℕ) : ℝ) / k) / (T : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hmul hTpos.le
    _ = 2 * B * (4 * ((m + n : ℕ) : ℝ) - 10) * (T : ℝ) ^ (-(1 : ℝ) / k) := by
        rw [hconst_eq, hexp_div]

end ShapiroUpperBound

section DaskalakisPanLowerBound

/-- Adversarial tie-breaking fictitious play trajectory on the `2 × 2` identity matrix `I₂`,
defined recursively by pure best-response selection against the current cumulative counts. -/
private def dpState : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 0), (0, 0))
  | 1 => ((1, 0), (1, 0))
  | n + 2 =>
    let ((a0, a1), (b0, b1)) := dpState (n + 1)
    let row : Fin 2 := if b0 < b1 then 0 else if b1 < b0 then 1 else if a0 ≤ a1 then 0 else 1
    let col : Fin 2 := if a0 > a1 then 0 else if a1 > a0 then 1 else if b0 ≥ b1 then 0 else 1
    ((a0 + if row = 0 then 1 else 0, a1 + if row = 1 then 1 else 0),
     (b0 + if col = 0 then 1 else 0, b1 + if col = 1 then 1 else 0))

private def dpRow : ℕ → Fin 2
  | 0 => 0
  | n + 1 =>
    let ((a0, a1), (b0, b1)) := dpState (n + 1)
    if b0 < b1 then 0 else if b1 < b0 then 1 else if a0 ≤ a1 then 0 else 1

private def dpCol : ℕ → Fin 2
  | 0 => 0
  | n + 1 =>
    let ((a0, a1), (b0, b1)) := dpState (n + 1)
    if a0 > a1 then 0 else if a1 > a0 then 1 else if b0 ≥ b1 then 0 else 1

private lemma dpState_eq_counts (n : ℕ) :
    ((dpState n).1.1 : ℝ) = ∑ s ∈ range n, (if dpRow s = 0 then (1 : ℝ) else 0) ∧
    ((dpState n).1.2 : ℝ) = ∑ s ∈ range n, (if dpRow s = 1 then (1 : ℝ) else 0) ∧
    ((dpState n).2.1 : ℝ) = ∑ s ∈ range n, (if dpCol s = 0 then (1 : ℝ) else 0) ∧
    ((dpState n).2.2 : ℝ) = ∑ s ∈ range n, (if dpCol s = 1 then (1 : ℝ) else 0) := by
  induction n with
  | zero => simp [dpState]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dpState, dpRow, dpCol]
      norm_num
    | succ m =>
      rcases ih with ⟨h1, h2, h3, h4⟩
      have hstep_r (c : Fin 2) :
          ((if dpRow (m + 1) = c then (1 : ℕ) else 0 : ℕ) : ℝ) =
            if dpRow (m + 1) = c then (1 : ℝ) else 0 := by split_ifs <;> simp
      have hstep_c (c : Fin 2) :
          ((if dpCol (m + 1) = c then (1 : ℕ) else 0 : ℕ) : ℝ) =
            if dpCol (m + 1) = c then (1 : ℝ) else 0 := by split_ifs <;> simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [sum_range_succ, ← h1, ← hstep_r 0, ← Nat.cast_add]; rfl
      · rw [sum_range_succ, ← h2, ← hstep_r 1, ← Nat.cast_add]; rfl
      · rw [sum_range_succ, ← h3, ← hstep_c 0, ← Nat.cast_add]; rfl
      · rw [sum_range_succ, ← h4, ← hstep_c 1, ← Nat.cast_add]; rfl

private lemma dpState_sum (n : ℕ) :
    (dpState n).1.1 + (dpState n).1.2 = n ∧ (dpState n).2.1 + (dpState n).2.2 = n := by
  induction n with
  | zero => simp [dpState]
  | succ k ih =>
    cases k with
    | zero => simp [dpState]
    | succ m =>
      have ⟨ha, hb⟩ := ih
      change ((dpState (m + 1)).1.1 + if dpRow (m + 1) = 0 then 1 else 0) +
          ((dpState (m + 1)).1.2 + if dpRow (m + 1) = 1 then 1 else 0) = m + 2 ∧
        ((dpState (m + 1)).2.1 + if dpCol (m + 1) = 0 then 1 else 0) +
          ((dpState (m + 1)).2.2 + if dpCol (m + 1) = 1 then 1 else 0) = m + 2
      have hR : (if dpRow (m + 1) = 0 then 1 else 0) +
          (if dpRow (m + 1) = 1 then 1 else 0) = 1 := by
        cases h : dpRow (m + 1) using Fin.cases with
        | zero => simp
        | succ i => cases i using Fin.cases with | zero => simp | succ j => exact Fin.elim0 j
      have hC : (if dpCol (m + 1) = 0 then 1 else 0) +
          (if dpCol (m + 1) = 1 then 1 else 0) = 1 := by
        cases h : dpCol (m + 1) using Fin.cases with
        | zero => simp
        | succ i => cases i using Fin.cases with | zero => simp | succ j => exact Fin.elim0 j
      constructor <;> omega

private lemma dpRow_dpCol_isMatrixFP :
    IsMatrixFictitiousPlay (1 : Matrix (Fin 2) (Fin 2) ℝ) dpRow dpCol := by
  intro n
  have ⟨h1, h2, h3, h4⟩ := dpState_eq_counts (n + 1)
  have hTne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrow_eq (i : Fin 2) :
      matrixRowLosses (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (empiricalDistribution dpCol (n + 1)) i =
      ((n + 1 : ℕ) : ℝ)⁻¹ * if i = 0 then ((dpState (n + 1)).2.1 : ℝ)
        else ((dpState (n + 1)).2.2 : ℝ) := by
    have hmul := mul_matrixRowLosses_empirical (1 : Matrix (Fin 2) (Fin 2) ℝ) dpCol
      (Nat.succ_pos n) i
    have heq : matrixRowLosses (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (empiricalDistribution dpCol (n + 1)) i =
        ((n + 1 : ℕ) : ℝ)⁻¹ * genU (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) dpCol (n + 1) i := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hTne, one_mul]
    rw [heq]
    fin_cases i <;> simp [genU, Matrix.one_apply, h3, h4, eq_comm]
  have hcol_eq (j : Fin 2) :
      matrixColumnLosses (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (empiricalDistribution dpRow (n + 1)) j =
      ((n + 1 : ℕ) : ℝ)⁻¹ * if j = 0 then ((dpState (n + 1)).1.1 : ℝ)
        else ((dpState (n + 1)).1.2 : ℝ) := by
    have hmul := mul_matrixColumnLosses_empirical (1 : Matrix (Fin 2) (Fin 2) ℝ) dpRow
      (Nat.succ_pos n) j
    have heq : matrixColumnLosses (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (empiricalDistribution dpRow (n + 1)) j =
        ((n + 1 : ℕ) : ℝ)⁻¹ * genW (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) dpRow (n + 1) j := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hTne, one_mul]
    rw [heq]
    fin_cases j <;> simp [genW, Matrix.one_apply, h1, h2]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
  let M1 : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨?_, ?_⟩
  · -- Row player chooses argmin.
    have hlow : matrixGameLowerValue M1 (empiricalDistribution dpCol (n + 1)) =
        min (matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) 0)
            (matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) 1) := by
      dsimp [matrixGameLowerValue]
      refine le_antisymm ?_ ?_
      · refine le_min ?_ ?_
        · have := le_sup'
            (fun i : Fin 2 ↦ -matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) i)
            (mem_univ 0)
          linarith
        · have := le_sup'
            (fun i : Fin 2 ↦ -matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) i)
            (mem_univ 1)
          linarith
      · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty
          (fun i : Fin 2 ↦ -matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) i)
        rw [hi, neg_neg]; fin_cases i
        · exact min_le_left (matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) 0) _
        · exact min_le_right _ (matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) 1)
    change matrixRowLosses M1 (empiricalDistribution dpCol (n + 1)) (dpRow (n + 1)) =
      matrixGameLowerValue M1 (empiricalDistribution dpCol (n + 1))
    rw [hlow, hrow_eq, hrow_eq, hrow_eq]
    dsimp only [dpRow]
    by_cases hlt : (dpState (n + 1)).2.1 < (dpState (n + 1)).2.2
    · simp only [hlt, ↓reduceIte]
      exact (min_eq_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hpos.le)).symm
    · by_cases hgt : (dpState (n + 1)).2.2 < (dpState (n + 1)).2.1
      · simp only [hlt, hgt, Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte]
        exact (min_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hgt.le) hpos.le)).symm
      · have heq : (dpState (n + 1)).2.1 = (dpState (n + 1)).2.2 := by omega
        simp only [hlt, hgt, ↓reduceIte]; split_ifs <;> simp [heq]
  · -- Column player chooses argmax.
    have hupp : matrixGameUpperValue M1 (empiricalDistribution dpRow (n + 1)) =
        max (matrixColumnLosses M1 (empiricalDistribution dpRow (n + 1)) 0)
            (matrixColumnLosses M1 (empiricalDistribution dpRow (n + 1)) 1) := by
      dsimp [matrixGameUpperValue]
      refine le_antisymm (sup'_le _ _ fun j _ ↦ by
        fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _)
        (max_le (le_sup' _ (mem_univ 0)) (le_sup' _ (mem_univ 1)))
    change matrixColumnLosses M1 (empiricalDistribution dpRow (n + 1)) (dpCol (n + 1)) =
      matrixGameUpperValue M1 (empiricalDistribution dpRow (n + 1))
    rw [hupp, hcol_eq, hcol_eq, hcol_eq]
    dsimp only [dpCol]
    by_cases hgt : (dpState (n + 1)).1.1 > (dpState (n + 1)).1.2
    · simp only [hgt, ↓reduceIte]
      exact (max_eq_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hgt.le) hpos.le)).symm
    · by_cases hlt : (dpState (n + 1)).1.2 > (dpState (n + 1)).1.1
      · simp only [hgt, hlt, Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte]
        exact (max_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hpos.le)).symm
      · have heq : (dpState (n + 1)).1.1 = (dpState (n + 1)).1.2 := by omega
        simp only [hgt, hlt, ↓reduceIte]; split_ifs <;> simp [heq]

/-- Exact phase-step lemma for the `2 × 2` identity trajectory:
`dpState` cycles through alternating phases of length `2k + 2` where
`max(a0, a1) - min(b0, b1) = k + 1` at EVERY step in the phase! -/
private lemma dpState_phase_invariant :
    ∀ k : ℕ, 1 ≤ k →
      let t := 2 * k ^ 2 + 2 * k - 2
      (dpState t).1.1 = (dpState t).1.2 ∧
      ((k % 2 = 1 → (dpState t).2.1 = (dpState t).2.2 + 2 * k) ∧
       (k % 2 = 0 → (dpState t).2.2 = (dpState t).2.1 + 2 * k)) ∧
      (∀ r : ℕ, t + 1 ≤ r → r ≤ 2 * (k + 1) ^ 2 + 2 * (k + 1) - 2 →
        k + 1 + min (dpState r).2.1 (dpState r).2.2 ≤ max (dpState r).1.1 (dpState r).1.2) := by
  -- Helper: run `j` steps when `b0 < b1` and `a0 < a1` (`row = 0, col = 1`) or symmetric.
  have hrun_01 (t₀ a0 a1 b0 b1 : ℕ) (ht₀ : 1 ≤ t₀) (hst : dpState t₀ = ((a0, a1), (b0, b1))) :
      ∀ j : ℕ, j ≤ a1 - a0 → b0 < b1 →
        dpState (t₀ + j) = ((a0 + j, a1), (b0, b1 + j)) := by
    intro j; induction j with
    | zero => intro _ _; simpa using hst
    | succ j ih =>
      intro hj hb
      have hprev := ih (by omega) hb
      have hstep : dpState (t₀ + j + 1) = ((a0 + j + 1, a1), (b0, b1 + j + 1)) := by
        cases h : t₀ + j with
        | zero => omega
        | succ m =>
          change dpState (m + 2) = _
          simp only [dpState, ← h, hprev]
          simp [show b0 < b1 + j by omega, show ¬ a0 + j > a1 by omega,
            show a1 > a0 + j by omega]
      rw [show t₀ + (j + 1) = t₀ + j + 1 by omega, hstep]
      ext <;> simp <;> omega
  have hrun_10 (t₀ a0 a1 b0 b1 : ℕ) (ht₀ : 1 ≤ t₀) (hst : dpState t₀ = ((a0, a1), (b0, b1))) :
      ∀ j : ℕ, j ≤ a0 - a1 → b1 < b0 →
        dpState (t₀ + j) = ((a0, a1 + j), (b0 + j, b1)) := by
    intro j; induction j with
    | zero => intro _ _; simpa using hst
    | succ j ih =>
      intro hj hb
      have hprev := ih (by omega) hb
      have hstep : dpState (t₀ + j + 1) = ((a0, a1 + j + 1), (b0 + j + 1, b1)) := by
        cases h : t₀ + j with
        | zero => omega
        | succ m =>
          change dpState (m + 2) = _
          simp only [dpState, ← h, hprev]
          simp [show ¬ b0 + j < b1 by omega, show b1 < b0 + j by omega,
            show a0 > a1 + j by omega]
      rw [show t₀ + (j + 1) = t₀ + j + 1 by omega, hstep]
      ext <;> simp <;> omega
  have hrun_11 (t₀ a0 a1 b0 b1 : ℕ) (ht₀ : 1 ≤ t₀) (hst : dpState t₀ = ((a0, a1), (b0, b1))) :
      ∀ j : ℕ, j ≤ b0 - b1 → a0 < a1 →
        dpState (t₀ + j) = ((a0, a1 + j), (b0, b1 + j)) := by
    intro j; induction j with
    | zero => intro _ _; simpa using hst
    | succ j ih =>
      intro hj ha
      have hprev := ih (by omega) ha
      have hstep : dpState (t₀ + j + 1) = ((a0, a1 + j + 1), (b0, b1 + j + 1)) := by
        cases h : t₀ + j with
        | zero => omega
        | succ m =>
          change dpState (m + 2) = _
          simp only [dpState, ← h, hprev]
          simp [show ¬ b0 < b1 + j by omega, show b1 + j < b0 by omega,
            show ¬ a0 > a1 + j by omega, show a1 + j > a0 by omega]
      rw [show t₀ + (j + 1) = t₀ + j + 1 by omega, hstep]
      ext <;> simp <;> omega
  have hrun_00 (t₀ a0 a1 b0 b1 : ℕ) (ht₀ : 1 ≤ t₀) (hst : dpState t₀ = ((a0, a1), (b0, b1))) :
      ∀ j : ℕ, j ≤ b1 - b0 → a1 < a0 →
        dpState (t₀ + j) = ((a0 + j, a1), (b0 + j, b1)) := by
    intro j; induction j with
    | zero => intro _ _; simpa using hst
    | succ j ih =>
      intro hj ha
      have hprev := ih (by omega) ha
      have hstep : dpState (t₀ + j + 1) = ((a0 + j + 1, a1), (b0 + j + 1, b1)) := by
        cases h : t₀ + j with
        | zero => omega
        | succ m =>
          change dpState (m + 2) = _
          simp only [dpState, ← h, hprev]
          simp [show b0 + j < b1 by omega, show a0 + j > a1 by omega]
      rw [show t₀ + (j + 1) = t₀ + j + 1 by omega, hstep]
      ext <;> simp <;> omega
  -- Tie-break helper when `a0 = a1` and `b0 = b1 + 2k` (`k ≥ 1`).
  have hphase_odd (t s r k : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t)
      (hsum : 2 * s = 2 * r + 2 * k)
      (hst : dpState t = ((s, s), (r + 2 * k, r))) :
      dpState (t + 4 * k + 4) = ((s + 2 * k + 2, s + 2 * k + 2), (r + 2 * k + 1, r + 4 * k + 3)) ∧
      (∀ q : ℕ, t + 1 ≤ q → q ≤ t + 4 * k + 4 →
        k + 1 + min (dpState q).2.1 (dpState q).2.2 ≤ max (dpState q).1.1 (dpState q).1.2) := by
    -- At `a0 = a1, b0 > b1`, `dpRow = 1` (since `b1 < b0`), `dpCol = 0` (since `b0 ≥ b1`).
    have h1 : dpState (t + 1) = ((s, s + 1), (r + 2 * k + 1, r)) := by
      cases h : t with
      | zero => omega
      | succ m =>
        change dpState (m + 2) = _
        simp only [dpState, ← h, hst]
        have : ¬ r + 2 * k < r := by omega
        have : r < r + 2 * k := by omega
        have : ¬ s > s := by omega
        have : r + 2 * k ≥ r := by omega
        simp [*]
    have h2 (j : ℕ) (hj : j ≤ 2 * k + 1) :
        dpState (t + 1 + j) = ((s, s + 1 + j), (r + 2 * k + 1, r + j)) := by
      have := hrun_11 (t + 1) s (s + 1) (r + 2 * k + 1) r (by omega) h1 j (by omega) (by omega)
      simpa [add_assoc] using this
    have h2end :
        dpState (t + 2 * k + 2) = ((s, s + 2 * k + 2), (r + 2 * k + 1, r + 2 * k + 1)) := by
      have hh := h2 (2 * k + 1) le_rfl
      rw [show t + 1 + (2 * k + 1) = t + 2 * k + 2 by omega,
          show s + 1 + (2 * k + 1) = s + 2 * k + 2 by omega] at hh
      exact hh
    have h3_1 :
        dpState (t + 2 * k + 3) = ((s + 1, s + 2 * k + 2), (r + 2 * k + 1, r + 2 * k + 2)) := by
      have hsucc (m : ℕ) (hm : dpState (m + 1) =
          ((s, s + 2 * k + 2), (r + 2 * k + 1, r + 2 * k + 1))) :
          dpState (m + 2) = ((s + 1, s + 2 * k + 2), (r + 2 * k + 1, r + 2 * k + 2)) := by
        simp only [dpState, hm]
        simp [show s ≤ s + 2 * k + 2 by omega, show ¬ s > s + 2 * k + 2 by omega,
          show s + 2 * k + 2 > s by omega]
      simpa [show t + 2 * k + 1 + 2 = t + 2 * k + 3 by omega] using
        hsucc (t + 2 * k + 1)
          (by simpa [show t + 2 * k + 1 + 1 = t + 2 * k + 2 by omega] using h2end)
    have h3 (j : ℕ) (hj : j ≤ 2 * k + 1) :
        dpState (t + 2 * k + 3 + j) =
          ((s + 1 + j, s + 2 * k + 2), (r + 2 * k + 1, r + 2 * k + 2 + j)) := by
      have := hrun_01 (t + 2 * k + 3) (s + 1) (s + 2 * k + 2) (r + 2 * k + 1) (r + 2 * k + 2)
        (by omega) h3_1 j (by omega) (by omega)
      simpa [add_assoc] using this
    refine ⟨?_, fun q hq1 hq2 ↦ ?_⟩
    · have hh := h3 (2 * k + 1) le_rfl
      rw [show t + 2 * k + 3 + (2 * k + 1) = t + 4 * k + 4 by omega,
          show s + 1 + (2 * k + 1) = s + 2 * k + 2 by omega,
          show r + 2 * k + 2 + (2 * k + 1) = r + 4 * k + 3 by omega] at hh
      exact hh
    by_cases hc : q ≤ t + 2 * k + 2
    · have := h2 (q - (t + 1)) (by omega)
      rw [show t + 1 + (q - (t + 1)) = q by omega] at this
      rw [this]; dsimp only; omega
    · have := h3 (q - (t + 2 * k + 3)) (by omega)
      rw [show t + 2 * k + 3 + (q - (t + 2 * k + 3)) = q by omega] at this
      rw [this]; dsimp only; omega
  have hphase_even (t s r k : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t)
      (hsum : 2 * s = 2 * r + 2 * k)
      (hst : dpState t = ((s, s), (r, r + 2 * k))) :
      dpState (t + 4 * k + 4) = ((s + 2 * k + 2, s + 2 * k + 2), (r + 4 * k + 3, r + 2 * k + 1)) ∧
      (∀ q : ℕ, t + 1 ≤ q → q ≤ t + 4 * k + 4 →
        k + 1 + min (dpState q).2.1 (dpState q).2.2 ≤ max (dpState q).1.1 (dpState q).1.2) := by
    have h1 : dpState (t + 1) = ((s + 1, s), (r, r + 2 * k + 1)) := by
      cases h : t with
      | zero => omega
      | succ m =>
        change dpState (m + 2) = _
        simp only [dpState, ← h, hst]
        have : r < r + 2 * k := by omega
        have : ¬ s > s := by omega
        have : ¬ r ≥ r + 2 * k := by omega
        simp [*]
    have h2 (j : ℕ) (hj : j ≤ 2 * k + 1) :
        dpState (t + 1 + j) = ((s + 1 + j, s), (r + j, r + 2 * k + 1)) := by
      have := hrun_00 (t + 1) (s + 1) s r (r + 2 * k + 1) (by omega) h1 j (by omega) (by omega)
      simpa [add_assoc] using this
    have h2end :
        dpState (t + 2 * k + 2) = ((s + 2 * k + 2, s), (r + 2 * k + 1, r + 2 * k + 1)) := by
      have hh := h2 (2 * k + 1) le_rfl
      rw [show t + 1 + (2 * k + 1) = t + 2 * k + 2 by omega,
          show s + 1 + (2 * k + 1) = s + 2 * k + 2 by omega] at hh
      exact hh
    have h3_1 :
        dpState (t + 2 * k + 3) = ((s + 2 * k + 2, s + 1), (r + 2 * k + 2, r + 2 * k + 1)) := by
      have hsucc (m : ℕ) (hm : dpState (m + 1) =
          ((s + 2 * k + 2, s), (r + 2 * k + 1, r + 2 * k + 1))) :
          dpState (m + 2) = ((s + 2 * k + 2, s + 1), (r + 2 * k + 2, r + 2 * k + 1)) := by
        simp only [dpState, hm]
        simp [show ¬ s + 2 * k + 2 ≤ s by omega, show s + 2 * k + 2 > s by omega]
      simpa [show t + 2 * k + 1 + 2 = t + 2 * k + 3 by omega] using
        hsucc (t + 2 * k + 1)
          (by simpa [show t + 2 * k + 1 + 1 = t + 2 * k + 2 by omega] using h2end)
    have h3 (j : ℕ) (hj : j ≤ 2 * k + 1) :
        dpState (t + 2 * k + 3 + j) =
          ((s + 2 * k + 2, s + 1 + j), (r + 2 * k + 2 + j, r + 2 * k + 1)) := by
      have := hrun_10 (t + 2 * k + 3) (s + 2 * k + 2) (s + 1) (r + 2 * k + 2) (r + 2 * k + 1)
        (by omega) h3_1 j (by omega) (by omega)
      simpa [add_assoc] using this
    refine ⟨?_, fun q hq1 hq2 ↦ ?_⟩
    · have hh := h3 (2 * k + 1) le_rfl
      rw [show t + 2 * k + 3 + (2 * k + 1) = t + 4 * k + 4 by omega,
          show s + 1 + (2 * k + 1) = s + 2 * k + 2 by omega,
          show r + 2 * k + 2 + (2 * k + 1) = r + 4 * k + 3 by omega] at hh
      exact hh
    by_cases hc : q ≤ t + 2 * k + 2
    · have := h2 (q - (t + 1)) (by omega)
      rw [show t + 1 + (q - (t + 1)) = q by omega] at this
      rw [this]; dsimp only; omega
    · have := h3 (q - (t + 2 * k + 3)) (by omega)
      rw [show t + 2 * k + 3 + (q - (t + 2 * k + 3)) = q by omega] at this
      rw [this]; dsimp only; omega
  -- Main induction on `k ≥ 1`.
  have hmain : ∀ k : ℕ, 1 ≤ k →
      let t := 2 * k ^ 2 + 2 * k - 2
      (dpState t).1.1 = (dpState t).1.2 ∧
      ((k % 2 = 1 → (dpState t).2.1 = (dpState t).2.2 + 2 * k) ∧
       (k % 2 = 0 → (dpState t).2.2 = (dpState t).2.1 + 2 * k)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk0 : k' = 0
      · subst hk0; decide
      · have hk'1 : 1 ≤ k' := by omega
        have ⟨hA, hBodd, hBeven⟩ := ih hk'1
        let t := 2 * k' ^ 2 + 2 * k' - 2
        have hteq : 2 * (k' + 1) ^ 2 + 2 * (k' + 1) - 2 = t + 4 * k' + 4 := by
          dsimp [t]; have hsq : 2 ≤ 2 * k' ^ 2 + 2 * k' := by nlinarith
          have hexp : 2 * (k' + 1) ^ 2 + 2 * (k' + 1) =
              (2 * k' ^ 2 + 2 * k') + 4 * k' + 4 := by ring
          omega
        have ht1 : 1 ≤ t := by
          dsimp [t]
          have h4 : 4 ≤ 2 * k' ^ 2 + 2 * k' := by nlinarith
          omega
        have ⟨hsumA, hsumB⟩ := dpState_sum t
        rcases Nat.mod_two_eq_zero_or_one k' with hev | hod
        · have hB := hBeven hev
          have hst : dpState t = (((dpState t).1.1, (dpState t).1.1),
              ((dpState t).2.1, (dpState t).2.1 + 2 * k')) :=
            Prod.ext (Prod.ext rfl hA.symm) (Prod.ext rfl hB)
          have ⟨hnext, _⟩ := hphase_even t (dpState t).1.1 (dpState t).2.1 k' hk'1 ht1
            (by dsimp [t] at hsumA hsumB ⊢; omega) hst
          dsimp only
          rw [hteq, hnext]; dsimp only
          exact ⟨rfl, fun _ ↦ by omega, fun h ↦ by omega⟩
        · have hB := hBodd hod
          have hst : dpState t = (((dpState t).1.1, (dpState t).1.1),
              ((dpState t).2.2 + 2 * k', (dpState t).2.2)) :=
            Prod.ext (Prod.ext rfl hA.symm) (Prod.ext hB rfl)
          have ⟨hnext, _⟩ := hphase_odd t (dpState t).1.1 (dpState t).2.2 k' hk'1 ht1
            (by dsimp [t] at hsumA hsumB ⊢; omega) hst
          dsimp only
          rw [hteq, hnext]; dsimp only
          exact ⟨rfl, fun h ↦ by omega, fun _ ↦ by omega⟩
  intro k hk
  have ⟨hA, hBodd, hBeven⟩ := hmain k hk
  refine ⟨hA, ⟨hBodd, hBeven⟩, ?_⟩
  let t := 2 * k ^ 2 + 2 * k - 2
  have ht1 : 1 ≤ t := by
    dsimp [t]
    have h4 : 4 ≤ 2 * k ^ 2 + 2 * k := by nlinarith
    omega
  have hteq : 2 * (k + 1) ^ 2 + 2 * (k + 1) - 2 = t + 4 * k + 4 := by
    dsimp [t]; have hsq : 2 ≤ 2 * k ^ 2 + 2 * k := by nlinarith
    have hexp : 2 * (k + 1) ^ 2 + 2 * (k + 1) = (2 * k ^ 2 + 2 * k) + 4 * k + 4 := by ring
    omega
  have ⟨hsumA, hsumB⟩ := dpState_sum t
  rcases Nat.mod_two_eq_zero_or_one k with hev | hod
  · have hB := hBeven hev
    have hst : dpState t = (((dpState t).1.1, (dpState t).1.1),
        ((dpState t).2.1, (dpState t).2.1 + 2 * k)) :=
      Prod.ext (Prod.ext rfl hA.symm) (Prod.ext rfl hB)
    have ⟨_, hgap⟩ := hphase_even t (dpState t).1.1 (dpState t).2.1 k hk ht1
      (by dsimp [t] at hsumA hsumB ⊢; omega) hst
    intro r hr1 hr2; exact hgap r hr1 (by omega)
  · have hB := hBodd hod
    have hst : dpState t = (((dpState t).1.1, (dpState t).1.1),
        ((dpState t).2.2 + 2 * k, (dpState t).2.2)) :=
      Prod.ext (Prod.ext rfl hA.symm) (Prod.ext hB rfl)
    have ⟨_, hgap⟩ := hphase_odd t (dpState t).1.1 (dpState t).2.2 k hk ht1
      (by dsimp [t] at hsumA hsumB ⊢; omega) hst
    intro r hr1 hr2; exact hgap r hr1 (by omega)

/-- **Daskalakis–Pan slow-convergence lower bound for discrete fictitious play
(`11.02`, `[daskalakis2014]`).**
On the `2 × 2` identity matrix game `1 : Matrix (Fin 2) (Fin 2) ℝ`, there exists an explicit
simultaneous fictitious play trajectory `IsMatrixFictitiousPlay 1 a b` (with adversarial
tie-breaking) whose empirical duality gap satisfies `1 / (2 √T) ≤ dualityGap (x_T, y_T)` for
**every** horizon `T ≥ 1`.

This differs from `[daskalakis2014]` Theorem 1 by establishing an explicit constant `1 / 2`
`Ω(T^{-1/2})` lower bound holding uniformly for every `T ≥ 1` on the `2 × 2` identity game
with adversarial tie-breaking. -/
@[main_result,
  cite daskalakis2014 "A counter-example to Karlin's strong conjecture for fictitious play"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lowerBound)
    (rate := "Ω(T^{-1/2})")]
theorem daskalakis_pan_identity_lower_bound :
    ∃ a b : ℕ → Fin 2,
      IsMatrixFictitiousPlay (1 : Matrix (Fin 2) (Fin 2) ℝ) a b ∧
      ∀ T : ℕ, 1 ≤ T →
        1 / (2 * Real.sqrt (T : ℝ)) ≤
          dualityGap (simplex (Fin 2)) (simplex (Fin 2))
            (fun u v ↦ u ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
            (matrixFictitiousBeliefs a b T).1 (matrixFictitiousBeliefs a b T).2 := by
  refine ⟨dpRow, dpCol, dpRow_dpCol_isMatrixFP, fun T hT ↦ ?_⟩
  rw [dualityGap_eq_genGap_div (1 : Matrix (Fin 2) (Fin 2) ℝ) dpRow dpCol (by omega)]
  have ⟨h1, h2, h3, h4⟩ := dpState_eq_counts T
  have hgen_eq : genGap (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) (fun _ ↦ 0) dpRow dpCol T =
      ((max (dpState T).1.1 (dpState T).1.2 : ℕ) : ℝ) -
        ((min (dpState T).2.1 (dpState T).2.2 : ℕ) : ℝ) := by
    dsimp [genGap]
    have hW (j : Fin 2) : genW (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) dpRow T j =
        if j = 0 then ((dpState T).1.1 : ℝ) else ((dpState T).1.2 : ℝ) := by
      fin_cases j <;> simp [genW, Matrix.one_apply, h1, h2]
    have hU (i : Fin 2) : genU (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) dpCol T i =
        if i = 0 then ((dpState T).2.1 : ℝ) else ((dpState T).2.2 : ℝ) := by
      fin_cases i <;> simp [genU, Matrix.one_apply, h3, h4, eq_comm]
    have hsup : univ.sup' univ_nonempty (genW (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) dpRow T) =
        ((max (dpState T).1.1 (dpState T).1.2 : ℕ) : ℝ) := by
      rw [Nat.cast_max]
      refine le_antisymm (sup'_le _ _ fun j _ ↦ by
        rw [hW j]; fin_cases j <;> simp)
        (max_le ((by simp [hW 0] : ((dpState T).1.1 : ℝ) = _).trans_le
                  (le_sup' _ (mem_univ (0 : Fin 2))))
                ((by simp [hW 1] : ((dpState T).1.2 : ℝ) = _).trans_le
                  (le_sup' _ (mem_univ (1 : Fin 2)))))
    have hinf : univ.inf' univ_nonempty (genU (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) dpCol T) =
        ((min (dpState T).2.1 (dpState T).2.2 : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      refine le_antisymm
        (le_min ((inf'_le _ (mem_univ (0 : Fin 2))).trans_eq (by simp [hU 0]))
                ((inf'_le _ (mem_univ (1 : Fin 2))).trans_eq (by simp [hU 1])))
        (le_inf' _ _ fun i _ ↦ by
          rw [hU i]; fin_cases i <;> simp)
    rw [hsup, hinf]
  rw [hgen_eq]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have halpha_sq : (T : ℝ) ≤
      4 * (((max (dpState T).1.1 (dpState T).1.2 : ℕ) : ℝ) -
        ((min (dpState T).2.1 (dpState T).2.2 : ℕ) : ℝ)) ^ 2 := by
    by_cases hT2 : T ≤ 2
    · interval_cases T <;> norm_num [dpState]
    · have hT3 : 3 ≤ T := by omega
      -- Pick the unique `k ≥ 1` with `2k^2 + 2k - 1 ≤ T ≤ 2(k+1)^2 + 2(k+1) - 2`.
      have hex : ∃ k : ℕ, 1 ≤ k ∧ T ≤ 2 * (k + 1) ^ 2 + 2 * (k + 1) - 2 :=
        ⟨T, by omega, by
          have : T + 2 ≤ 2 * (T + 1) ^ 2 + 2 * (T + 1) := by nlinarith
          omega⟩
      let k := Nat.find hex
      have ⟨hk1, hk_hi⟩ := Nat.find_spec hex
      have hk_lo : 2 * k ^ 2 + 2 * k - 2 + 1 ≤ T := by
        by_cases heq : k = 1
        · rw [heq]; omega
        · have hprev := Nat.find_min hex (show k - 1 < k by omega)
          push Not at hprev
          have := hprev (by omega)
          rw [show k - 1 + 1 = k by omega] at this
          omega
      have ⟨_, _, hgap⟩ := dpState_phase_invariant k hk1
      have hα := hgap T hk_lo hk_hi
      have hα_r : (k + 1 : ℝ) ≤
          ((max (dpState T).1.1 (dpState T).1.2 : ℕ) : ℝ) -
            ((min (dpState T).2.1 (dpState T).2.2 : ℕ) : ℝ) := by
        have h1 : (k + 1 + min (dpState T).2.1 (dpState T).2.2 : ℝ) ≤
            max (dpState T).1.1 (dpState T).1.2 := by exact_mod_cast hα
        linarith
      have hT_bd : (T : ℝ) ≤ 4 * (k + 1 : ℝ) ^ 2 := by
        have h2 : 2 * (k + 1) ^ 2 + 2 * (k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
        have hhi : T ≤ 2 * (k + 1) ^ 2 + 2 * (k + 1) - 2 := hk_hi
        have : T ≤ 4 * (k + 1) ^ 2 := by omega
        exact_mod_cast this
      nlinarith
  have hα_ge : Real.sqrt (T : ℝ) ≤
      2 * (((max (dpState T).1.1 (dpState T).1.2 : ℕ) : ℝ) -
        ((min (dpState T).2.1 (dpState T).2.2 : ℕ) : ℝ)) := by
    have hnn : 0 ≤ ((max (dpState T).1.1 (dpState T).1.2 : ℕ) : ℝ) -
        ((min (dpState T).2.1 (dpState T).2.2 : ℕ) : ℝ) := by
      have ⟨ha, hb⟩ := dpState_sum T
      have hle : min (dpState T).2.1 (dpState T).2.2 ≤ max (dpState T).1.1 (dpState T).1.2 := by
        omega
      exact sub_nonneg.mpr (by exact_mod_cast hle)
    nlinarith [Real.sq_sqrt hTpos.le]
  rw [div_le_div_iff₀ (by positivity) hTpos]
  nlinarith [Real.sq_sqrt hTpos.le]

end DaskalakisPanLowerBound

end OptimizationDynamics.Game
