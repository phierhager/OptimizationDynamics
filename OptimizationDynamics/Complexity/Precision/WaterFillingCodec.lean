/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Precision.OrderedProxGeneral
public import OptimizationDynamics.Complexity.Precision.RationalOrderedProx
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Rational ordered-prox codec, covering bounds, and water-filling optimality

This module formalizes roadmap items **Q-02**, **Q-03**, and **Q-05** (as well as
the **O-02** envelope optimality certificate) in maximum generality:

1. **Q-02 (Unconditional rational ordered-prox error bound)**:
   * `orderedProx_rational_error_le_pava`: discharges the KL-contraction
     hypothesis of `orderedProx_rational_error_le` using `pavaFun` and
     `pava_divergence_contraction`, yielding exact monotone rational probabilities
     in `[0, 1]` with weighted KL gap at most `16 ∑ Dᵢ 4⁻ᵇ⁽ⁱ⁾`.
   * `direct_dyadic_boundary_loss_ge`: at `v = 2⁻ᵇ / 4`, rounding `v` directly to
     `0` loses at least `S 2⁻ᵇ / 4`, contrasting with square-root-odds coding.
2. **Q-03 (Pinsker covering lower bound)**:
   * `codebook_card_lower_bound`: for any `S > 0`, `ε > 0`, and `[a, b] ⊆ (0, 1)`,
     any finite codebook covering `[a, b]` within KL budget `ε / S` has size at
     least `(b - a) / (2 √(ε / (2 S)))`.
   * `codebook_card_lower_bound_quarter` and `codebook_bits_lower_bound`:
     specializations to `[1/4, 3/4]`, giving `N ≥ 1 / (2 √(2 ε / S))` and
     `log₂(S / ε) / 2 - 3 / 2 ≤ b`.
   * `rational_logit_codebook_card_lower_bound`: identical bound for rational
     logit codebooks.
3. **Q-05 & O-02 (General water-filling optimality and canonical plan)**:
   * Parameterized by arbitrary positive weights `c : Fin B → ℝ` and decay factor
     `ρ ∈ (0, 1)`.
   * `isOptimal_of_wfThreshold_cert`: KKT threshold certificate proves global
     optimality over all `b' : Fin B → ℕ`.
   * `eq_of_isCanonicalPlan_optimal`: index tie-order makes the optimal plan
     unique, ensuring identical packet parsing by encoder and decoder.
   * `wfInitLevels_isCanonical` and `wfRemove_preserves_canonical`: water-filling
     initialization starts at a feasible canonical prefix and removals preserve
     canonicality.
   * `wfRemovalCount_lt` and `wfRemovalCount_lt_four_thirds`: strictly fewer
     than `B / (1 - ρ)` removals occur (for `ρ = 1/4`, `< 4B / 3`).
   * `wfWaterFill_eq_greedy`: water-filling produces the exact same canonical
     plan as per-bit greedy.

See `docs/research/rational_codec.md` and `docs/research/ordered_prox.md`.
-/

@[expose] public section

open Finset Set
open scoped BigOperators
open OptimizationDynamics.BernoulliQuantization
open OptimizationDynamics.OrderedSimplex

namespace OptimizationDynamics.Precision

/-! ## Q-02: Unconditional rational ordered-prox error bound -/

/-- **Q-02 (unconditional).** Applying weighted probability PAVA to rational
square-root-odds codewords produces monotone probabilities in `[0, 1]` whose
weighted Bernoulli KL gap to the true ordered probabilities `σ(rᵢ)` is at most
`16 ∑ᵢ Dᵢ 4⁻ᵇ⁽ⁱ⁾`, with no divergence-contraction premise or margin bound. -/
theorem orderedProx_rational_error_le_pava {B : ℕ}
    (weight truthLogit rounded : Fin B → ℝ) (bits : Fin B → ℕ)
    (hw : ∀ i, 0 < weight i) (hr : Monotone truthLogit)
    (hu : ∀ i, rounded i ∈ Icc (0 : ℝ) 1)
    (hround : ∀ i, |rounded i - Real.sigmoid (truthLogit i / 2)| ≤
      9 / 16 * bitScale (bits i))
    (hgrid : ∀ i, rounded i = 0 ∨ rounded i = 1 ∨
      (bitScale (bits i) ≤ rounded i ∧ rounded i ≤ 1 - bitScale (bits i))) :
    let output := pavaFun weight (fun i ↦ squareOdds (rounded i))
    Monotone output ∧
    (∀ i, output i ∈ Icc (0 : ℝ) 1) ∧
    (∑ i, weight i * divergence (output i) (Real.sigmoid (truthLogit i))) ≤
      16 * ∑ i, weight i * bitScale (bits i) ^ 2 := by
  let u : Fin B → ℝ := fun i ↦ squareOdds (rounded i)
  let output : Fin B → ℝ := pavaFun weight u
  have hu_mem : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun i ↦ squareOdds_mem (rounded i)
  refine ⟨pavaFun_monotone hw, fun i ↦ pavaFun_mem_Icc hw hu_mem i, ?_⟩
  have hrep : (∑ i, weight i * divergence (output i)
        (squareOdds (Real.sigmoid (truthLogit i / 2)))) ≤
      ∑ i, weight i * divergence (u i) (squareOdds (Real.sigmoid (truthLogit i / 2))) := by
    simpa only [squareOdds_sigmoid_half] using
      pava_divergence_contraction (w := weight) (u := u) (r := truthLogit) hw hu_mem hr
  have hmain := orderedProx_rational_error_le weight
    (fun i ↦ Real.sigmoid (truthLogit i / 2)) rounded output bits
    (fun i ↦ (hw i).le)
    (fun i ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
    (fun i ↦ ⟨(hu i).1, (hu i).2⟩)
    hround hgrid hrep
  simpa only [squareOdds_sigmoid_half] using hmain

/-- Uniform-precision specialization of Q-02: gap is at most `16 S 4⁻ᵇ`,
independent of the number of blocks `B`. -/
theorem orderedProx_rational_error_uniform {B : ℕ}
    (weight truthLogit rounded : Fin B → ℝ) (b : ℕ)
    (hw : ∀ i, 0 < weight i) (hr : Monotone truthLogit)
    (hu : ∀ i, rounded i ∈ Icc (0 : ℝ) 1)
    (hround : ∀ i, |rounded i - Real.sigmoid (truthLogit i / 2)| ≤ 9 / 16 * bitScale b)
    (hgrid : ∀ i, rounded i = 0 ∨ rounded i = 1 ∨
      (bitScale b ≤ rounded i ∧ rounded i ≤ 1 - bitScale b)) :
    (∑ i, weight i * divergence (pavaFun weight (fun i ↦ squareOdds (rounded i)) i)
        (Real.sigmoid (truthLogit i))) ≤
      16 * (∑ i, weight i) * bitScale b ^ 2 := by
  have h := (orderedProx_rational_error_le_pava weight truthLogit rounded (fun _ ↦ b)
    hw hr hu hround hgrid).2.2
  rw [← Finset.sum_mul] at h
  linarith

/-- If block weights and code-grid coordinates are rational, the repaired
probabilities returned by `pavaFun` are exact rational numbers. -/
theorem orderedProx_rational_output_rat {B : ℕ}
    (weight rounded : Fin B → ℝ)
    (hw : ∀ i, 0 < weight i)
    (hwQ : ∀ i, ∃ q : ℚ, weight i = q)
    (huQ : ∀ i, ∃ q : ℚ, rounded i = q) (i : Fin B) :
    ∃ q : ℚ, pavaFun weight (fun j ↦ squareOdds (rounded j)) i = q := by
  refine pavaFun_exists_rat hw hwQ (fun j ↦ ?_) i
  obtain ⟨qu, hqu⟩ := huQ j
  refine ⟨qu ^ 2 / (qu ^ 2 + (1 - qu) ^ 2), ?_⟩
  unfold squareOdds
  rw [hqu]
  push_cast
  rfl

/-- Boundary loss of ordinary dyadic probability rounding: at `v = 2⁻ᵇ / 4`,
selecting `u = 0` incurs KL gap `-S log (1 - v) ≥ S 2⁻ᵇ / 4`. -/
theorem direct_dyadic_boundary_loss_ge {S : ℝ} (hS : 0 ≤ S) (b : ℕ) :
    let v := bitScale b / 4
    S * bitScale b / 4 ≤ S * divergence 0 v := by
  intro v
  have hv_pos : 0 < v := by dsimp [v]; linarith [bitScale_pos b]
  have hscale_le : bitScale b ≤ 1 := by
    simpa [bitScale] using bitScale_strictAnti.antitone (Nat.zero_le b)
  have hv_lt : v < 1 := by dsimp [v]; linarith
  have hdiv : divergence 0 v = -Real.log (1 - v) := by
    unfold divergence relativeEntropy
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      zero_mul, sub_zero, one_mul, Real.log_one]
    ring
  have hlog : Real.log (1 - v) ≤ -v := by
    have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hv_lt)
    linarith
  rw [hdiv]
  have h1 : S * v ≤ S * (-Real.log (1 - v)) :=
    mul_le_mul_of_nonneg_left (by linarith) hS
  have heq : S * v = S * bitScale b / 4 := by dsimp [v]; ring
  linarith

/-! ## Q-03: Pinsker covering lower bound -/

/-- **Q-03 (general covering lower bound).** For any interval `[a, b] ⊆ (0, 1)`
with `a < b`, weight `S > 0`, and error target `ε > 0`, any finite codebook
`C ⊆ [0, 1]` covering `[a, b]` within `S · KL(u ‖ v) ≤ ε` satisfies
`(b - a) / (2 √(ε / (2 S))) ≤ |C|`. -/
theorem codebook_card_lower_bound {S ε a b : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (hab : a < b) (ha : 0 < a) (hb : b < 1)
    (C : Finset ℝ) (hC : ∀ u ∈ C, u ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ v ∈ Icc a b, ∃ u ∈ C, S * divergence u v ≤ ε) :
    (b - a) / (2 * Real.sqrt (ε / (2 * S))) ≤ (C.card : ℝ) := by
  let r : ℝ := Real.sqrt (ε / (2 * S))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hdist : ∀ v ∈ Icc a b, ∃ u ∈ C, |u - v| ≤ r := by
    intro v hv
    obtain ⟨u, huC, hkl⟩ := hcover v hv
    have huI := hC u huC
    have hpin := two_mul_sq_le_divergence huI.1 huI.2 (ha.trans_le hv.1) (hv.2.trans_lt hb)
    have hsq : (u - v) ^ 2 ≤ ε / (2 * S) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    exact ⟨u, huC, hsqrt⟩
  by_contra hlt
  push Not at hlt
  have hN_pos : 0 < C.card := by
    by_contra hzero
    have hCempty : C = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨u, hu, _⟩ := hcover a (left_mem_Icc.mpr hab.le)
    simp [hCempty] at hu
  have hN_rpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hN_pos
  have hgap : 2 * r < (b - a) / (C.card : ℝ) := by
    have hlt' : (C.card : ℝ) < (b - a) / (2 * r) := hlt
    rw [lt_div_iff₀ (by positivity : 0 < 2 * r)] at hlt'
    rw [lt_div_iff₀ hN_rpos]
    linarith
  -- Place C.card + 1 equally spaced points in [a, b].
  let pts : Fin (C.card + 1) → ℝ := fun j ↦ a + (b - a) * (j.val : ℝ) / (C.card : ℝ)
  have hpts_mem : ∀ j, pts j ∈ Icc a b := by
    intro j
    have hj_le : (j.val : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    constructor
    · dsimp [pts]
      have : 0 ≤ (b - a) * (j.val : ℝ) / (C.card : ℝ) := by
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg _)) hN_rpos.le
      linarith
    · dsimp [pts]
      have : (b - a) * (j.val : ℝ) / (C.card : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hN_rpos]
        exact mul_le_mul_of_nonneg_left hj_le (sub_nonneg.mpr hab.le)
      linarith
  choose f hf_mem hf_dist using fun j ↦ hdist (pts j) (hpts_mem j)
  let fC : Fin (C.card + 1) → C := fun j ↦ ⟨f j, hf_mem j⟩
  have hcard_lt : Fintype.card C < Fintype.card (Fin (C.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt fC hcard_lt
  have hfeq : f j₁ = f j₂ := congrArg Subtype.val heq
  have hsep : (b - a) / (C.card : ℝ) ≤ |pts j₁ - pts j₂| := by
    have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
    have hdiff_nat : (1 : ℝ) ≤ |(j₁.val : ℝ) - (j₂.val : ℝ)| := by
      rcases lt_or_gt_of_ne hjne with h | h
      · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]
        have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast h
        linarith
      · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
        have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast h
        linarith
    have heq_diff : pts j₁ - pts j₂ =
        (b - a) / (C.card : ℝ) * ((j₁.val : ℝ) - (j₂.val : ℝ)) := by
      dsimp [pts]; field_simp [hN_rpos.ne']; ring
    rw [heq_diff, abs_mul, abs_of_pos (div_pos (sub_pos.mpr hab) hN_rpos)]
    calc
      (b - a) / (C.card : ℝ) = (b - a) / (C.card : ℝ) * 1 := by ring
      _ ≤ (b - a) / (C.card : ℝ) * |(j₁.val : ℝ) - (j₂.val : ℝ)| :=
        mul_le_mul_of_nonneg_left hdiff_nat (div_pos (sub_pos.mpr hab) hN_rpos).le
  have htri : |pts j₁ - pts j₂| ≤ 2 * r := by
    have h1 := hf_dist j₁
    have h2 := hf_dist j₂
    rw [hfeq] at h1
    have hsub : pts j₁ - pts j₂ = (pts j₁ - f j₂) + (f j₂ - pts j₂) := by ring
    rw [hsub]
    have h := abs_add_le (pts j₁ - f j₂) (f j₂ - pts j₂)
    rw [abs_sub_comm (pts j₁) (f j₂)] at h
    linarith
  linarith

/-- **Q-03 (exact `[1/4, 3/4]` specialization).** Any fixed probability codebook
achieving `S · KL(u ‖ v) ≤ ε` on `[1/4, 3/4]` has size at least
`1 / (2 √(2 ε / S))`. -/
theorem codebook_card_lower_bound_quarter {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (C : Finset ℝ) (hC : ∀ u ∈ C, u ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ v ∈ Icc (1 / 4 : ℝ) (3 / 4), ∃ u ∈ C, S * divergence u v ≤ ε) :
    1 / (2 * Real.sqrt (2 * ε / S)) ≤ (C.card : ℝ) := by
  have h := codebook_card_lower_bound hS hε (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) C hC hcover
  have heq : ((3 / 4 : ℝ) - 1 / 4) / (2 * Real.sqrt (ε / (2 * S))) =
      1 / (2 * Real.sqrt (2 * ε / S)) := by
    have h2 : Real.sqrt (2 * ε / S) = 2 * Real.sqrt (ε / (2 * S)) := by
      have : 2 * ε / S = 4 * (ε / (2 * S)) := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rw [h2]
    have hpos : 0 < Real.sqrt (ε / (2 * S)) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']
    ring
  rwa [heq] at h

/-- **Q-03 (bit lower bound).** A fixed-length `b`-bit codebook covering
`[1/4, 3/4]` within `S · KL ≤ ε` requires `0.5 log₂(S / ε) - 3/2 ≤ b`. -/
theorem codebook_bits_lower_bound {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (b : ℕ) (C : Finset ℝ) (hcard : C.card ≤ 2 ^ b)
    (hC : ∀ u ∈ C, u ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ v ∈ Icc (1 / 4 : ℝ) (3 / 4), ∃ u ∈ C, S * divergence u v ≤ ε) :
    Real.log (S / ε) / (2 * Real.log 2) - 3 / 2 ≤ (b : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb := codebook_card_lower_bound_quarter hS hε C hC hcover
  have hpow : 1 / (2 * Real.sqrt (2 * ε / S)) ≤ (2 : ℝ) ^ b :=
    hlb.trans (by exact_mod_cast hcard)
  have hpos_lhs : 0 < 1 / (2 * Real.sqrt (2 * ε / S)) := by positivity
  have hlog := Real.log_le_log hpos_lhs hpow
  rw [Real.log_pow, one_div, Real.log_inv,
    Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_sqrt (by positivity),
    Real.log_div (by positivity) hS.ne',
    Real.log_mul (by norm_num) hε.ne'] at hlog
  have hdiv : Real.log (S / ε) = Real.log S - Real.log ε := Real.log_div hS.ne' hε.ne'
  rw [hdiv]
  have hle : (Real.log S - Real.log ε) / 2 - 3 / 2 * Real.log 2 ≤ (b : ℝ) * Real.log 2 := by
    linarith
  have := (div_le_iff₀ hlog2).mpr hle
  linarith [show ((Real.log S - Real.log ε) / 2 - 3 / 2 * Real.log 2) / Real.log 2 =
    (Real.log S - Real.log ε) / (2 * Real.log 2) - 3 / 2 by field_simp [hlog2.ne']]

/-- **Q-03 (rational logit codebook corollary).** Any finite set of rational
logits covering `[a, b]` within `S · KL(σ(q) ‖ v) ≤ ε` obeys the exact same
cardinality lower bound. -/
theorem rational_logit_codebook_card_lower_bound {S ε a b : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (hab : a < b) (ha : 0 < a) (hb : b < 1)
    (Q : Finset ℚ)
    (hcover : ∀ v ∈ Icc a b, ∃ q ∈ Q, S * divergence (Real.sigmoid (q : ℝ)) v ≤ ε) :
    (b - a) / (2 * Real.sqrt (ε / (2 * S))) ≤ (Q.card : ℝ) := by
  classical
  let C : Finset ℝ := Q.image fun q : ℚ ↦ Real.sigmoid (q : ℝ)
  have hC : ∀ u ∈ C, u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(Real.sigmoid_pos _).le, Real.sigmoid_le_one _⟩
  have hcov : ∀ v ∈ Icc a b, ∃ u ∈ C, S * divergence u v ≤ ε := by
    intro v hv
    obtain ⟨q, hq, hkl⟩ := hcover v hv
    exact ⟨Real.sigmoid (q : ℝ), Finset.mem_image_of_mem _ hq, hkl⟩
  exact (codebook_card_lower_bound hS hε hab ha hb C hC hcov).trans
    (by exact_mod_cast Finset.card_image_le)

/-- Matching uniform upper bound for the `(2ᵇ + 1)`-symbol square-root-odds
codebook across all unbounded logits `r : ℝ`. -/
theorem squareOdds_grid_uniform_upper {S : ℝ} (hS : 0 ≤ S) (b : ℕ) (r : ℝ) :
    ∃ j : ℕ, j ≤ 2 ^ b ∧
      S * divergence (squareOdds ((j : ℝ) * bitScale b)) (Real.sigmoid r) ≤
        16 * S * bitScale b ^ 2 := by
  let w : ℝ := Real.sigmoid (r / 2)
  have hw0 : 0 < w := Real.sigmoid_pos _
  have hw1 : w < 1 := Real.sigmoid_lt_one _
  let M : ℕ := 2 ^ b
  have hMcast : (M : ℝ) = (2 : ℝ) ^ b := by simp [M]
  have hMpos : (0 : ℝ) < M := by positivity
  let j : ℕ := Nat.floor (w * M + 1 / 2)
  have hj_le : j ≤ M := by
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith [mul_lt_of_lt_one_left hMpos hw1]
  refine ⟨j, hj_le, ?_⟩
  let u : ℝ := (j : ℝ) * bitScale b
  have hscale_pos : 0 < bitScale b := bitScale_pos b
  have hscale_le : bitScale b ≤ 1 := by
    simpa [bitScale] using bitScale_strictAnti.antitone (Nat.zero_le b)
  have hscale_eq : bitScale b = (M : ℝ)⁻¹ := by simp [bitScale, M]
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [hscale_eq, ← div_eq_mul_inv, div_le_one hMpos]
    exact Nat.cast_le.mpr hj_le
  have hround : |u - w| ≤ 9 / 16 * bitScale b := by
    have hfl_le : (j : ℝ) ≤ w * M + 1 / 2 := Nat.floor_le (by positivity)
    have hlt_fl : w * M + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hu_eq : u = (j : ℝ) / M := by dsimp [u]; rw [hscale_eq, div_eq_mul_inv]
    have hhalf : |u - w| ≤ bitScale b / 2 := by
      rw [hu_eq, abs_le]
      constructor
      · have : (w * M - 1 / 2) / M < (j : ℝ) / M :=
          div_lt_div_of_pos_right (by linarith) hMpos
        rw [show (w * M - 1 / 2) / M = w - bitScale b / 2 by
          rw [hscale_eq]; field_simp [hMpos.ne']] at this
        linarith
      · have : (j : ℝ) / M ≤ (w * M + 1 / 2) / M :=
          div_le_div_of_nonneg_right hfl_le hMpos.le
        rw [show (w * M + 1 / 2) / M = w + bitScale b / 2 by
          rw [hscale_eq]; field_simp [hMpos.ne']] at this
        linarith
    linarith
  have hgrid : u = 0 ∨ u = 1 ∨ (bitScale b ≤ u ∧ u ≤ 1 - bitScale b) := by
    by_cases h0 : j = 0
    · left; simp [u, h0]
    · by_cases h1 : j = M
      · right; left
        dsimp [u, bitScale]
        rw [h1]
        have : (M : ℝ) = (2 : ℝ) ^ b := by push_cast [M]; rfl
        rw [this]
        field_simp
      · right; right
        have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hj_leM1 : (j : ℝ) + 1 ≤ (M : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hj_le h1)
        constructor
        · dsimp [u]
          calc bitScale b = 1 * bitScale b := by ring
            _ ≤ (j : ℝ) * bitScale b := mul_le_mul_of_nonneg_right hj_ge1 hscale_pos.le
        · dsimp [u]
          have hMmul : (M : ℝ) * bitScale b = 1 := by
            dsimp [bitScale]; push_cast [M]; field_simp
          have := mul_le_mul_of_nonneg_right hj_leM1 hscale_pos.le
          linarith
  rw [← squareOdds_sigmoid_half r]
  have hkl := divergence_squareOdds_le hu0 hu1 hw0 hw1 hscale_pos.le hscale_le hround hgrid
  have hm := mul_le_mul_of_nonneg_left hkl hS
  linarith

/-! ## Q-05 & O-02: General water-filling optimality and canonical plan -/

/-- Weighted geometric envelope error `E(b) = ∑ᵢ cᵢ ρᵇ⁽ⁱ⁾`. -/
def wfError {B : ℕ} (c : Fin B → ℝ) (ρ : ℝ) (b : Fin B → ℕ) : ℝ :=
  ∑ i : Fin B, c i * ρ ^ b i

/-- Marginal error reduction of adding one bit to coordinate `i` at level `k`. -/
def wfGain {B : ℕ} (c : Fin B → ℝ) (ρ : ℝ) (i : Fin B) (k : ℕ) : ℝ :=
  c i * ρ ^ k * (1 - ρ)

/-- `wfGain` equals the exact one-step drop in coordinate error. -/
theorem wfGain_eq_sub {B : ℕ} (c : Fin B → ℝ) (ρ : ℝ) (i : Fin B) (k : ℕ) :
    wfGain c ρ i k = c i * ρ ^ k - c i * ρ ^ (k + 1) := by
  unfold wfGain
  rw [pow_succ]
  ring

/-- `wfGain` is strictly decreasing in the bit level `k`. -/
theorem wfGain_strictAnti {B : ℕ} {c : Fin B → ℝ} {ρ : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (i : Fin B) :
    StrictAnti (wfGain c ρ i) := by
  intro k₁ k₂ hk
  unfold wfGain
  have hp : ρ ^ k₂ < ρ ^ k₁ := pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hk
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp (hc i)) (sub_pos.mpr hρ1)

/-- Canonical strict priority order on bit-allocation moves `(i, k)`:
larger marginal gain first, breaking ties by smaller coordinate index `i`. -/
def wfHigherPrio {B : ℕ} (c : Fin B → ℝ) (ρ : ℝ) (m₁ m₂ : Fin B × ℕ) : Prop :=
  wfGain c ρ m₂.1 m₂.2 < wfGain c ρ m₁.1 m₁.2 ∨
    (wfGain c ρ m₁.1 m₁.2 = wfGain c ρ m₂.1 m₂.2 ∧ m₁.1 < m₂.1)

/-- `wfHigherPrio` is asymmetric. -/
theorem wfHigherPrio_asymm {B : ℕ} {c : Fin B → ℝ} {ρ : ℝ}
    {m₁ m₂ : Fin B × ℕ} (h : wfHigherPrio c ρ m₁ m₂) :
    ¬ wfHigherPrio c ρ m₂ m₁ := by
  intro h'
  rcases h with hlt | ⟨heq, hilt⟩
  · rcases h' with hgt | ⟨heq', _⟩
    · linarith
    · linarith
  · rcases h' with hgt | ⟨_, higt⟩
    · linarith
    · exact lt_asymm hilt higt

/-- Within a single coordinate, `wfHigherPrio` orders moves strictly by level. -/
theorem wfHigherPrio_same_coord {B : ℕ} {c : Fin B → ℝ} {ρ : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {i : Fin B} {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    wfHigherPrio c ρ (i, k₁) (i, k₂) :=
  Or.inl (wfGain_strictAnti hc hρ0 hρ1 i hk)

/-- Distinct moves with the same marginal gain are totally ordered by `wfHigherPrio`
whenever `c > 0` and `ρ ∈ (0, 1)`. -/
theorem wfHigherPrio_trichotomy {B : ℕ} {c : Fin B → ℝ} {ρ : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m₁ m₂ : Fin B × ℕ} (hne : m₁ ≠ m₂) :
    wfHigherPrio c ρ m₁ m₂ ∨ wfHigherPrio c ρ m₂ m₁ := by
  rcases lt_trichotomy (wfGain c ρ m₁.1 m₁.2) (wfGain c ρ m₂.1 m₂.2) with h | h | h
  · exact Or.inr (Or.inl h)
  · by_cases hi : m₁.1 = m₂.1
    · exfalso
      apply hne
      apply Prod.ext hi
      have hgain_eq : wfGain c ρ m₁.1 m₁.2 = wfGain c ρ m₁.1 m₂.2 := by
        simpa [hi] using h
      exact (wfGain_strictAnti hc hρ0 hρ1 m₁.1).injective hgain_eq
    · rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hgt⟩)
  · exact Or.inl (Or.inl h)

/-- One-coordinate discrete-convex optimality criterion for `k ↦ cᵢ ρᵏ + τ k`. -/
theorem wf_coordinate_minimum {ci ρ τ : ℝ} (hci : 0 < ci) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (k : ℕ) (hnext : ci * ρ ^ k * (1 - ρ) ≤ τ)
    (hprev : 0 < k → τ ≤ ci * ρ ^ (k - 1) * (1 - ρ)) (b : ℕ) :
    ci * ρ ^ k + τ * (k : ℝ) ≤ ci * ρ ^ b + τ * (b : ℝ) := by
  let f : ℕ → ℝ := fun j ↦ ci * ρ ^ j + τ * (j : ℝ)
  have hstep : ∀ j : ℕ, f (j + 1) - f j = τ - ci * ρ ^ j * (1 - ρ) := fun j ↦ by
    simp only [f, pow_succ, Nat.cast_add, Nat.cast_one]; ring
  have hinc : ∀ j, k ≤ j → f j ≤ f (j + 1) := by
    intro j hj
    have hpow : ρ ^ j ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ1.le hj
    have hgain : ci * ρ ^ j * (1 - ρ) ≤ ci * ρ ^ k * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hci.le) (sub_nonneg.mpr hρ1.le)
    linarith [hstep j]
  have hdec : ∀ j, j < k → f (j + 1) ≤ f j := by
    intro j hj
    have hk_pos : 0 < k := by omega
    have hpow : ρ ^ (k - 1) ≤ ρ ^ j := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have hgain : ci * ρ ^ (k - 1) * (1 - ρ) ≤ ci * ρ ^ j * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hci.le) (sub_nonneg.mpr hρ1.le)
    linarith [hstep j, hprev hk_pos]
  have hup : ∀ n, f k ≤ f (k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hinc (k + n) (by omega))
  have hdown : ∀ n a, a + n ≤ k → f (a + n) ≤ f a := by
    intro n
    induction n with
    | zero => intro a _; simp
    | succ n ih =>
      intro a ha
      exact (hdec (a + n) (by omega)).trans (ih a (by omega))
  change f k ≤ f b
  rcases le_total k b with hb | hb
  · simpa [Nat.add_sub_of_le hb] using hup (b - k)
  · simpa [Nat.add_sub_of_le hb] using hdown (k - b) b (by omega)

/-- **Q-05 / O-02 (KKT global bit-budget optimality certificate).**
A feasible allocation `b` with threshold `τ > 0` satisfying
`max_i wfGain(i, b i) ≤ τ ≤ min_{b i > 0} wfGain(i, b i - 1)` and `ε < E(b) + τ`
globally minimizes `∑ i, b i` over all feasible allocations `b'`. -/
theorem isOptimal_of_wfThreshold_cert {B : ℕ} {c : Fin B → ℝ} {ρ ε τ : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ : 0 < τ)
    {b : Fin B → ℕ}
    (hnext : ∀ i, wfGain c ρ i (b i) ≤ τ)
    (hprev : ∀ i, 0 < b i → τ ≤ wfGain c ρ i (b i - 1))
    (htight : ε < wfError c ρ b + τ)
    {b' : Fin B → ℕ} (hfeas' : wfError c ρ b' ≤ ε) :
    ∑ i : Fin B, b i ≤ ∑ i : Fin B, b' i := by
  have hsum : wfError c ρ b + τ * (∑ i : Fin B, (b i : ℝ)) ≤
      wfError c ρ b' + τ * (∑ i : Fin B, (b' i : ℝ)) := by
    simp only [wfError, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      wf_coordinate_minimum (hc i) hρ0 hρ1 (b i) (hnext i) (hprev i) (b' i)
  have hlt_real : (∑ i : Fin B, (b i : ℝ)) < (∑ i : Fin B, (b' i : ℝ)) + 1 := by
    have hmul : τ * (∑ i : Fin B, (b i : ℝ)) < τ * ((∑ i : Fin B, (b' i : ℝ)) + 1) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul hτ.le
  have hlt_nat : ∑ i : Fin B, b i < (∑ i : Fin B, b' i) + 1 := by
    exact_mod_cast hlt_real
  omega

/-- Zero-bit feasible allocations are immediately globally optimal. -/
theorem isOptimal_zero_plan {B : ℕ} {b : Fin B → ℕ} (hb : ∀ i, b i = 0)
    (b' : Fin B → ℕ) :
    ∑ i : Fin B, b i ≤ ∑ i : Fin B, b' i := by
  simp [hb]

/-- A precision allocation `b` is a *canonical prefix* of the greedy priority
order if every selected move strictly precedes every unselected move. -/
def IsCanonicalPlan {B : ℕ} (c : Fin B → ℝ) (ρ : ℝ) (b : Fin B → ℕ) : Prop :=
  ∀ i j : Fin B, ∀ k l : ℕ, k < b i → b j ≤ l → wfHigherPrio c ρ (i, k) (j, l)

/-- Boundary characterization of canonical plans: it suffices to check the last
selected move against the next unselected move on each pair of coordinates. -/
theorem isCanonicalPlan_iff_boundary {B : ℕ} {c : Fin B → ℝ} {ρ : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (b : Fin B → ℕ) :
    IsCanonicalPlan c ρ b ↔
      ∀ i j : Fin B, 0 < b i →
        wfGain c ρ j (b j) ≤ wfGain c ρ i (b i - 1) ∧
        (wfGain c ρ i (b i - 1) = wfGain c ρ j (b j) → i < j) := by
  constructor
  · intro hcan i j hbi
    have h := hcan i j (b i - 1) (b j) (by omega) le_rfl
    rcases h with hlt | ⟨heq, hilt⟩
    · exact ⟨hlt.le, fun heq ↦ by linarith⟩
    · exact ⟨heq.symm.le, fun _ ↦ hilt⟩
  · intro hbd i j k l hk hl
    have hbi : 0 < b i := by omega
    have ⟨hg, htie⟩ := hbd i j hbi
    have hki : wfGain c ρ i (b i - 1) ≤ wfGain c ρ i k :=
      (wfGain_strictAnti hc hρ0 hρ1 i).antitone (by omega)
    have hlj : wfGain c ρ j l ≤ wfGain c ρ j (b j) :=
      (wfGain_strictAnti hc hρ0 hρ1 j).antitone hl
    rcases lt_or_eq_of_le (hlj.trans (hg.trans hki)) with hlt | heq
    · exact Or.inl hlt
    · have h1 : wfGain c ρ i k = wfGain c ρ i (b i - 1) := by linarith
      have h2 : wfGain c ρ j l = wfGain c ρ j (b j) := by linarith
      have h3 : wfGain c ρ i (b i - 1) = wfGain c ρ j (b j) := by linarith
      exact Or.inr ⟨heq.symm, htie h3⟩

/-- **Q-05 (canonical plan uniqueness).** Any two canonical allocations with the
same total bit budget are identical. -/
theorem eq_of_isCanonicalPlan_of_sum_eq {B : ℕ} {c : Fin B → ℝ} {ρ : ℝ}
    {b₁ b₂ : Fin B → ℕ}
    (h₁ : IsCanonicalPlan c ρ b₁) (h₂ : IsCanonicalPlan c ρ b₂)
    (hsum : ∑ i : Fin B, b₁ i = ∑ i : Fin B, b₂ i) :
    b₁ = b₂ := by
  by_contra hne
  have ⟨i, hi⟩ : ∃ i, b₂ i < b₁ i := by
    by_contra hall
    push Not at hall
    have : b₁ = b₂ := by
      have hsub : ∀ i, b₁ i = b₂ i := by
        have hzero : ∑ i : Fin B, (b₂ i - b₁ i) = 0 := by
          have : ∑ i : Fin B, (b₂ i - b₁ i) + ∑ i : Fin B, b₁ i = ∑ i : Fin B, b₂ i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hall j)
          omega
        intro j
        have hjz := Finset.sum_eq_zero_iff.mp hzero j (Finset.mem_univ j)
        have hle := hall j
        omega
      exact funext hsub
    exact hne this
  have ⟨j, hj⟩ : ∃ j, b₁ j < b₂ j := by
    by_contra hall
    push Not at hall
    have hlt : ∑ k : Fin B, b₂ k < ∑ k : Fin B, b₁ k :=
      Finset.sum_lt_sum (fun k _ ↦ hall k) ⟨i, Finset.mem_univ i, hi⟩
    omega
  have hp1 := h₁ i j (b₁ i - 1) (b₁ j) (by omega) le_rfl
  have hp2 := h₂ j i (b₁ j) (b₁ i - 1) hj (by omega)
  exact wfHigherPrio_asymm hp1 hp2

/-- A feasible canonical plan that cannot drop any bit while staying feasible
satisfies the KKT threshold certificate and is therefore globally optimal! -/
theorem isOptimal_of_isCanonicalPlan_maximal_removal {B : ℕ} {c : Fin B → ℝ} {ρ ε : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {b : Fin B → ℕ} (hcan : IsCanonicalPlan c ρ b)
    (hno_rem : ∀ i, 0 < b i → ε < wfError c ρ b + wfGain c ρ i (b i - 1))
    {b' : Fin B → ℕ} (hfeas' : wfError c ρ b' ≤ ε) :
    ∑ i : Fin B, b i ≤ ∑ i : Fin B, b' i := by
  by_cases hzero : ∀ i : Fin B, b i = 0
  · exact isOptimal_zero_plan hzero b'
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    have hS : (Finset.univ.filter fun i : Fin B ↦ 0 < b i).Nonempty :=
      ⟨i₀, by simp [Nat.pos_of_ne_zero hi₀]⟩
    obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
      Finset.exists_min_image (Finset.univ.filter fun i : Fin B ↦ 0 < b i)
        (fun i ↦ wfGain c ρ i (b i - 1)) hS
    have hi_pos : 0 < b i_min := (Finset.mem_filter.mp hi_min_mem).2
    let τ : ℝ := wfGain c ρ i_min (b i_min - 1)
    have hτ : 0 < τ := by
      dsimp [τ, wfGain]
      have := hc i_min
      have : 0 < 1 - ρ := sub_pos.mpr hρ1
      positivity
    have hbd := (isCanonicalPlan_iff_boundary hc hρ0 hρ1 b).mp hcan
    refine isOptimal_of_wfThreshold_cert hc hρ0 hρ1 hτ
      (fun j ↦ (hbd i_min j hi_pos).1)
      (fun j hj ↦ hi_min_le j (by simp [hj]))
      (hno_rem i_min hi_pos)
      hfeas'

/-- **Q-05 (uniqueness of maximal canonical feasible plans).** Any two feasible
canonical plans that cannot drop a bit without exceeding `ε` are equal. -/
theorem eq_of_canonical_maximal_removal {B : ℕ} {c : Fin B → ℝ} {ρ ε : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {b₁ b₂ : Fin B → ℕ}
    (hcan₁ : IsCanonicalPlan c ρ b₁) (hcan₂ : IsCanonicalPlan c ρ b₂)
    (hfeas₁ : wfError c ρ b₁ ≤ ε) (hfeas₂ : wfError c ρ b₂ ≤ ε)
    (hno₁ : ∀ i, 0 < b₁ i → ε < wfError c ρ b₁ + wfGain c ρ i (b₁ i - 1))
    (hno₂ : ∀ i, 0 < b₂ i → ε < wfError c ρ b₂ + wfGain c ρ i (b₂ i - 1)) :
    b₁ = b₂ := by
  have h12 := isOptimal_of_isCanonicalPlan_maximal_removal hc hρ0 hρ1 hcan₁ hno₁ hfeas₂
  have h21 := isOptimal_of_isCanonicalPlan_maximal_removal hc hρ0 hρ1 hcan₂ hno₂ hfeas₁
  exact eq_of_isCanonicalPlan_of_sum_eq hcan₁ hcan₂ (le_antisymm h12 h21)

/-- Existence of the water-filling initial level: smallest `k : ℕ` with `cᵢ ρᵏ ≤ ε / B`. -/
theorem exists_wfInitLevel {B : ℕ} (hB : 0 < B) {c : Fin B → ℝ} {ρ ε : ℝ}
    (hρ1 : ρ < 1) (hε : 0 < ε) (i : Fin B) :
    ∃ k : ℕ, c i * ρ ^ k ≤ ε / (B : ℝ) := by
  have htarget : 0 < ε / (B : ℝ) := div_pos hε (Nat.cast_pos.mpr hB)
  by_cases hci : c i ≤ 0
  · exact ⟨0, by simp; linarith⟩
  · push Not at hci
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos htarget hci) hρ1
    refine ⟨k, ?_⟩
    have := mul_lt_mul_of_pos_left hk hci
    rw [mul_div_cancel₀ _ hci.ne'] at this
    exact this.le

/-- Initial water-filling allocation: for each coordinate `i`, the smallest
`k : ℕ` satisfying `cᵢ ρᵏ ≤ ε / B`. -/
noncomputable def wfInitLevels {B : ℕ} (hB : 0 < B) (c : Fin B → ℝ) {ρ ε : ℝ}
    (hρ1 : ρ < 1) (hε : 0 < ε) (i : Fin B) : ℕ :=
  Nat.find (exists_wfInitLevel hB hρ1 hε (c := c) i)

/-- The initial water-filling allocation is feasible: `E(b_init) ≤ ε`. -/
theorem wfInitLevels_feasible {B : ℕ} (hB : 0 < B) (c : Fin B → ℝ) {ρ ε : ℝ}
    (hρ1 : ρ < 1) (hε : 0 < ε) :
    wfError c ρ (wfInitLevels hB c hρ1 hε) ≤ ε := by
  unfold wfError
  calc
    ∑ i : Fin B, c i * ρ ^ wfInitLevels hB c hρ1 hε i
      ≤ ∑ _i : Fin B, (ε / (B : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          Nat.find_spec (exists_wfInitLevel hB hρ1 hε (c := c) i)
    _ = ε := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
        field_simp [hBne]

/-- Every initially selected move has marginal strictly greater than `(1 - ρ) ε / B`. -/
theorem wfInitLevels_selected_gain_gt {B : ℕ} (hB : 0 < B) {c : Fin B → ℝ} {ρ ε : ℝ}
    (hρ1 : ρ < 1) (hε : 0 < ε)
    {i : Fin B} {k : ℕ} (hk : k < wfInitLevels hB c hρ1 hε i) :
    (1 - ρ) * (ε / (B : ℝ)) < wfGain c ρ i k := by
  have hnot := Nat.find_min (exists_wfInitLevel hB hρ1 hε (c := c) i) hk
  push Not at hnot
  unfold wfGain
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  nlinarith

/-- Every initially unselected move has marginal at most `(1 - ρ) ε / B`. -/
theorem wfInitLevels_unselected_gain_le {B : ℕ} (hB : 0 < B) {c : Fin B → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {j : Fin B} {l : ℕ} (hl : wfInitLevels hB c hρ1 hε j ≤ l) :
    wfGain c ρ j l ≤ (1 - ρ) * (ε / (B : ℝ)) := by
  have hspec := Nat.find_spec (exists_wfInitLevel hB hρ1 hε (c := c) j)
  have hpow : ρ ^ l ≤ ρ ^ wfInitLevels hB c hρ1 hε j :=
    pow_le_pow_of_le_one hρ0.le hρ1.le hl
  unfold wfGain
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hbase : c j * ρ ^ l ≤ ε / (B : ℝ) := by
    by_cases hcj : 0 ≤ c j
    · exact (mul_le_mul_of_nonneg_left hpow hcj).trans hspec
    · have : c j * ρ ^ l ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hcj) (pow_nonneg hρ0.le _)
      exact this.trans (div_pos hε (Nat.cast_pos.mpr hB)).le
  nlinarith

/-- **Q-05 (initial allocation is a canonical prefix).** Every initially selected
marginal strictly exceeds every unselected marginal. -/
theorem wfInitLevels_isCanonical {B : ℕ} (hB : 0 < B) (c : Fin B → ℝ) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    IsCanonicalPlan c ρ (wfInitLevels hB c hρ1 hε) := by
  intro i j k l hk hl
  exact Or.inl ((wfInitLevels_unselected_gain_le hB hρ0 hρ1 hε hl).trans_lt
    (wfInitLevels_selected_gain_gt hB hρ1 hε hk))

/-- Removing the lowest-priority selected move (minimum marginal gain, breaking
ties by largest coordinate index `i`) preserves `IsCanonicalPlan`. -/
theorem wfRemove_preserves_canonical {B : ℕ} {c : Fin B → ℝ} {ρ : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {b : Fin B → ℕ} (hcan : IsCanonicalPlan c ρ b)
    {i₀ : Fin B} (hi₀ : 0 < b i₀)
    (hmin : ∀ i, 0 < b i → i ≠ i₀ → wfHigherPrio c ρ (i, b i - 1) (i₀, b i₀ - 1)) :
    IsCanonicalPlan c ρ (Function.update b i₀ (b i₀ - 1)) := by
  intro i j k l hk hl
  by_cases hj : j = i₀
  · subst hj
    simp only [Function.update_self] at hl
    by_cases hl_eq : l = b j - 1
    · subst hl_eq
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self] at hk
        exact wfHigherPrio_same_coord hc hρ0 hρ1 hk
      · simp only [Function.update_of_ne hi] at hk
        have hstep := hmin i (by omega) hi
        rcases eq_or_lt_of_le (show k ≤ b i - 1 by omega) with rfl | hlt
        · exact hstep
        · have h1 : wfGain c ρ i (b i - 1) < wfGain c ρ i k :=
            wfGain_strictAnti hc hρ0 hρ1 i hlt
          rcases hstep with h2 | ⟨h2, _⟩
          · exact Or.inl (h2.trans h1)
          · exact Or.inl (by linarith)
    · have hl_ge : b j ≤ l := by omega
      have hk_lt : k < b i := by
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self] at hk; omega
        · simp only [Function.update_of_ne hi] at hk; exact hk
      exact hcan i j k l hk_lt hl_ge
  · simp only [Function.update_of_ne hj] at hl
    have hk_lt : k < b i := by
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self] at hk; omega
      · simp only [Function.update_of_ne hi] at hk; exact hk
    exact hcan i j k l hk_lt hl

/-- Exact error increase from decrementing coordinate `i₀` by one bit equals
`wfGain c ρ i₀ (b i₀ - 1)`. -/
theorem wfError_decrement {B : ℕ} (c : Fin B → ℝ) (ρ : ℝ) (b : Fin B → ℕ)
    {i₀ : Fin B} (hi₀ : 0 < b i₀) :
    wfError c ρ (Function.update b i₀ (b i₀ - 1)) =
      wfError c ρ b + wfGain c ρ i₀ (b i₀ - 1) := by
  unfold wfError
  have hdiff : (∑ i : Fin B, c i * ρ ^ Function.update b i₀ (b i₀ - 1) i) -
      (∑ i : Fin B, c i * ρ ^ b i) = wfGain c ρ i₀ (b i₀ - 1) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin B,
        c i * ρ ^ Function.update b i₀ (b i₀ - 1) i - c i * ρ ^ b i =
          if i = i₀ then wfGain c ρ i₀ (b i₀ - 1) else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, ↓reduceIte, wfGain_eq_sub]
        have : (b i - 1) + 1 = b i := Nat.sub_add_cancel hi₀
        rw [this]
      · simp [hi]
    simp_rw [hterm]
    simp
  linarith

/-- **Q-05 (general water-filling removal bound `< B / (1 - ρ)`).**
Any feasible allocation `b ≤ wfInitLevels` obtained by removing `r` bits from
`wfInitLevels` satisfies `(r : ℝ) < B / (1 - ρ)`. -/
theorem wfRemovalCount_lt {B : ℕ} (hB : 0 < B) {c : Fin B → ℝ} {ρ ε : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {b : Fin B → ℕ}
    (hle : ∀ i, b i ≤ wfInitLevels hB c hρ1 hε i)
    (hfeas : wfError c ρ b ≤ ε) :
    ((∑ i : Fin B, (wfInitLevels hB c hρ1 hε i - b i) : ℕ) : ℝ) <
      (B : ℝ) / (1 - ρ) := by
  let b0 := wfInitLevels hB c hρ1 hε
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hinit_pos : 0 < wfError c ρ b0 :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (pow_pos hρ0 _))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hB⟩⟩)
  have hcoord : ∀ i : Fin B,
      ((b0 i - b i : ℕ) : ℝ) * ((1 - ρ) * (ε / (B : ℝ))) ≤
        c i * ρ ^ b i - c i * ρ ^ b0 i := by
    intro i
    have htele : c i * ρ ^ b i - c i * ρ ^ b0 i =
        ∑ k ∈ Finset.Ico (b i) (b0 i), wfGain c ρ i k := by
      have h : ∀ n : ℕ, c i * ρ ^ b i - c i * ρ ^ (b i + n) =
          ∑ k ∈ Finset.Ico (b i) (b i + n), wfGain c ρ i k := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show b i + (n + 1) = (b i + n) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega), ← ih, wfGain_eq_sub]
          ring
      have hadd : b i + (b0 i - b i) = b0 i := Nat.add_sub_of_le (hle i)
      have hres := h (b0 i - b i)
      rwa [hadd] at hres
    rw [htele]
    calc
      ((b0 i - b i : ℕ) : ℝ) * ((1 - ρ) * (ε / (B : ℝ)))
        = ∑ _k ∈ Finset.Ico (b i) (b0 i), ((1 - ρ) * (ε / (B : ℝ))) := by
            simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico (b i) (b0 i), wfGain c ρ i k :=
          Finset.sum_le_sum fun k hk ↦
            (wfInitLevels_selected_gain_gt hB hρ1 hε (Finset.mem_Ico.mp hk).2).le
  have hsum : ((∑ i : Fin B, (b0 i - b i) : ℕ) : ℝ) * ((1 - ρ) * (ε / (B : ℝ))) ≤
      wfError c ρ b - wfError c ρ b0 := by
    rw [Nat.cast_sum, Finset.sum_mul]
    unfold wfError
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hstrict : ((∑ i : Fin B, (b0 i - b i) : ℕ) : ℝ) * ((1 - ρ) * (ε / (B : ℝ))) < ε := by
    linarith
  rw [lt_div_iff₀ h1ρ]
  have : ((∑ i : Fin B, (b0 i - b i) : ℕ) : ℝ) * (1 - ρ) * (ε / (B : ℝ)) < ε := by
    linarith
  rw [mul_div_assoc', div_lt_iff₀ hBpos] at this
  exact lt_of_mul_lt_mul_right (by linarith) hε.le

/-- **Q-05 (exact `< 4B / 3` removal bound for `ρ = 1/4`).** -/
theorem wfRemovalCount_lt_four_thirds {B : ℕ} (hB : 0 < B) {c : Fin B → ℝ} {ε : ℝ}
    (hc : ∀ i, 0 < c i) (hε : 0 < ε)
    {b : Fin B → ℕ}
    (hle : ∀ i, b i ≤ wfInitLevels hB c (by norm_num : (1 / 4 : ℝ) < 1) hε i)
    (hfeas : wfError c (1 / 4) b ≤ ε) :
    ((∑ i : Fin B, (wfInitLevels hB c (by norm_num : (1 / 4 : ℝ) < 1) hε i - b i) : ℕ) : ℝ) <
      4 * (B : ℝ) / 3 := by
  have h := wfRemovalCount_lt hB hc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) hε hle hfeas
  have heq : (B : ℝ) / (1 - (1 / 4 : ℝ)) = 4 * (B : ℝ) / 3 := by ring
  rwa [heq] at h

/-- Existence of the lowest-priority selected coordinate (smallest marginal
gain, largest index on ties) when a feasible removal exists. -/
theorem exists_min_selected {B : ℕ} {c : Fin B → ℝ} {ρ ε : ℝ} {b : Fin B → ℕ}
    (hS : (Finset.univ.filter fun i : Fin B ↦
      0 < b i ∧ wfError c ρ b + wfGain c ρ i (b i - 1) ≤ ε).Nonempty) :
    ∃ i₀ : Fin B, 0 < b i₀ ∧
      wfError c ρ b + wfGain c ρ i₀ (b i₀ - 1) ≤ ε ∧
      ∀ i : Fin B, 0 < b i → i ≠ i₀ →
        wfHigherPrio c ρ (i, b i - 1) (i₀, b i₀ - 1) := by
  classical
  let S := Finset.univ.filter fun i : Fin B ↦ 0 < b i
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, by simp [S, (Finset.mem_filter.mp hx).2.1]⟩
  obtain ⟨i₁, hi₁, hmin⟩ :=
    Finset.exists_min_image S (fun i ↦ wfGain c ρ i (b i - 1)) hSne
  let T := S.filter fun i ↦ wfGain c ρ i (b i - 1) = wfGain c ρ i₁ (b i₁ - 1)
  have hTne : T.Nonempty := ⟨i₁, by simp [T, hi₁]⟩
  let i₀ := T.max' hTne
  have hi₀T : i₀ ∈ T := Finset.max'_mem T hTne
  have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀T).1
  have hi₀_gain : wfGain c ρ i₀ (b i₀ - 1) = wfGain c ρ i₁ (b i₁ - 1) :=
    (Finset.mem_filter.mp hi₀T).2
  obtain ⟨x, hx⟩ := hS
  have hx_gain := hmin x (by simp [S, (Finset.mem_filter.mp hx).2.1])
  refine ⟨i₀, (Finset.mem_filter.mp hi₀S).2, by linarith [(Finset.mem_filter.mp hx).2.2], ?_⟩
  intro i hi hne
  have hiS : i ∈ S := by simp [S, hi]
  have hle := hmin i hiS
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (by linarith)
  · have hiT : i ∈ T := by simp [T, hiS, heq.symm]
    have hlt_idx : i < i₀ := lt_of_le_of_ne (Finset.le_max' T i hiT) hne
    exact Or.inr ⟨by linarith, hlt_idx⟩

/-- Recursive water-filling loop: repeatedly remove the lowest-priority selected
move (smallest marginal gain, largest index on ties) while staying feasible. -/
noncomputable def wfRemoveLoop {B : ℕ} {c : Fin B → ℝ} {ρ ε : ℝ}
    (b : Fin B → ℕ) : Fin B → ℕ :=
  if hS : (Finset.univ.filter fun i : Fin B ↦
      0 < b i ∧ wfError c ρ b + wfGain c ρ i (b i - 1) ≤ ε).Nonempty then
    let i₀ := Classical.choose (exists_min_selected hS)
    wfRemoveLoop (c := c) (ρ := ρ) (ε := ε) (Function.update b i₀ (b i₀ - 1))
  else b
termination_by ∑ i : Fin B, b i
decreasing_by
  have hpos : 0 < b (Classical.choose (exists_min_selected hS)) :=
    (Classical.choose_spec (exists_min_selected hS)).1
  exact Finset.sum_lt_sum (fun i _ ↦ by
    by_cases hi : i = Classical.choose (exists_min_selected hS)
    · subst hi; simp
    · simp [Function.update_of_ne hi])
    ⟨Classical.choose (exists_min_selected hS), Finset.mem_univ _, by
      simp only [Function.update_self]; omega⟩

/-- Specification of `wfRemoveLoop`: preserves canonicality, feasibility,
monotonicity `≤ b`, and stops at a maximal removal fixed point. -/
theorem wfRemoveLoop_spec {B : ℕ} {c : Fin B → ℝ} {ρ ε : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (b : Fin B → ℕ) (hcan : IsCanonicalPlan c ρ b) (hfeas : wfError c ρ b ≤ ε) :
    let out := wfRemoveLoop (c := c) (ρ := ρ) (ε := ε) b
    (∀ i, out i ≤ b i) ∧
    IsCanonicalPlan c ρ out ∧
    wfError c ρ out ≤ ε ∧
    (∀ i, 0 < out i → ε < wfError c ρ out + wfGain c ρ i (out i - 1)) := by
  induction hn : ∑ i : Fin B, b i using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    unfold wfRemoveLoop
    split_ifs with hS
    · let i₀ := Classical.choose (exists_min_selected hS)
      have hspec : 0 < b i₀ ∧ wfError c ρ b + wfGain c ρ i₀ (b i₀ - 1) ≤ ε ∧
          ∀ i : Fin B, 0 < b i → i ≠ i₀ → wfHigherPrio c ρ (i, b i - 1) (i₀, b i₀ - 1) :=
        Classical.choose_spec (exists_min_selected hS)
      let b' := Function.update b i₀ (b i₀ - 1)
      have hsum_lt : ∑ i : Fin B, b' i < n := by
        rw [← hn]
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simp [b']
          · simp [b', Function.update_of_ne hi]
        · simp only [b', Function.update_self]; have := hspec.1; omega
      have hcan' : IsCanonicalPlan c ρ b' :=
        wfRemove_preserves_canonical hc hρ0 hρ1 hcan hspec.1 hspec.2.2
      have hfeas' : wfError c ρ b' ≤ ε := by
        rw [wfError_decrement c ρ b hspec.1]
        exact hspec.2.1
      have hih := ih (∑ i : Fin B, b' i) hsum_lt b' hcan' hfeas' rfl
      refine ⟨fun i ↦ (hih.1 i).trans ?_, hih.2.1, hih.2.2.1, hih.2.2.2⟩
      by_cases hi : i = i₀
      · subst hi; simp [b']
      · simp [b', Function.update_of_ne hi]
    · refine ⟨fun _ ↦ le_rfl, hcan, hfeas, fun i hi ↦ ?_⟩
      by_contra hle
      push Not at hle
      exact hS ⟨i, by simp [hi, hle]⟩

/-- The complete water-filling precision planner. -/
noncomputable def wfWaterFill {B : ℕ} (hB : 0 < B) (c : Fin B → ℝ) {ρ ε : ℝ}
    (hρ1 : ρ < 1) (hε : 0 < ε) : Fin B → ℕ :=
  wfRemoveLoop (c := c) (ρ := ρ) (ε := ε) (wfInitLevels hB c hρ1 hε)

/-- **Q-05 (complete water-filling optimality, uniqueness, and removal bound).**
For arbitrary `B ≥ 1`, positive weights `c`, decay factor `ρ ∈ (0, 1)`, and
error budget `ε > 0`, `wfWaterFill` returns a feasible canonical allocation that:
1. globally minimizes `∑ᵢ bᵢ` over all feasible allocations `b'`;
2. equals every canonical feasible allocation at its stopping threshold (in
   particular, matches per-bit greedy identically);
3. performs strictly fewer than `B / (1 - ρ)` removals from `wfInitLevels`. -/
theorem wfWaterFill_optimal {B : ℕ} (hB : 0 < B) {c : Fin B → ℝ} {ρ ε : ℝ}
    (hc : ∀ i, 0 < c i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    let b := wfWaterFill hB c hρ1 hε
    wfError c ρ b ≤ ε ∧
    IsCanonicalPlan c ρ b ∧
    (∀ b' : Fin B → ℕ, wfError c ρ b' ≤ ε → ∑ i : Fin B, b i ≤ ∑ i : Fin B, b' i) ∧
    (∀ b_greedy : Fin B → ℕ,
      IsCanonicalPlan c ρ b_greedy →
      wfError c ρ b_greedy ≤ ε →
      (∀ i, 0 < b_greedy i → ε < wfError c ρ b_greedy + wfGain c ρ i (b_greedy i - 1)) →
      b = b_greedy) ∧
    ((∑ i : Fin B, (wfInitLevels hB c hρ1 hε i - b i) : ℕ) : ℝ) <
      (B : ℝ) / (1 - ρ) := by
  have hspec := wfRemoveLoop_spec hc hρ0 hρ1
    (wfInitLevels hB c hρ1 hε)
    (wfInitLevels_isCanonical hB c hρ0 hρ1 hε)
    (wfInitLevels_feasible hB c hρ1 hε)
  change wfError c ρ (wfRemoveLoop (wfInitLevels hB c hρ1 hε)) ≤ ε ∧ _
  refine ⟨hspec.2.2.1, hspec.2.1, ?_, ?_, ?_⟩
  · intro b' hfeas'
    exact isOptimal_of_isCanonicalPlan_maximal_removal hc hρ0 hρ1 hspec.2.1 hspec.2.2.2 hfeas'
  · intro bg hcan_g hfeas_g hno_g
    exact eq_of_canonical_maximal_removal hc hρ0 hρ1 hspec.2.1 hcan_g
      hspec.2.2.1 hfeas_g hspec.2.2.2 hno_g
  · exact wfRemovalCount_lt hB hc hρ0 hρ1 hε hspec.1 hspec.2.2.1

/-- Helper: `bitScale k ^ 2 = (1 / 4) ^ k`. -/
private theorem bitScale_sq_eq_quarter_pow (k : ℕ) :
    bitScale k ^ 2 = (1 / 4 : ℝ) ^ k := by
  unfold bitScale
  rw [inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]
  norm_num

/-- **Q-05 (exact specialization to the rational ordered-prox codec `16 Dᵢ 4⁻ᵇ`).**
Returns the unique canonical optimal plan with `< 4B / 3` removals. -/
theorem rational_codec_waterFill_optimal {B : ℕ} (hB : 0 < B)
    (D : Fin B → ℝ) {ε : ℝ} (hD : ∀ i, 0 < D i) (hε : 0 < ε) :
    let c : Fin B → ℝ := fun i ↦ 16 * D i
    let b := wfWaterFill hB c (by norm_num : (1 / 4 : ℝ) < 1) hε
    (16 * ∑ i : Fin B, D i * bitScale (b i) ^ 2) ≤ ε ∧
    (∀ b' : Fin B → ℕ, (16 * ∑ i : Fin B, D i * bitScale (b' i) ^ 2) ≤ ε →
      ∑ i : Fin B, b i ≤ ∑ i : Fin B, b' i) ∧
    ((∑ i : Fin B, (wfInitLevels hB c (by norm_num : (1 / 4 : ℝ) < 1) hε i - b i) : ℕ) : ℝ) <
      4 * (B : ℝ) / 3 := by
  let c : Fin B → ℝ := fun i ↦ 16 * D i
  have hc : ∀ i, 0 < c i := fun i ↦ by dsimp [c]; linarith [hD i]
  have hconv : ∀ b' : Fin B → ℕ,
      wfError c (1 / 4) b' = 16 * ∑ i : Fin B, D i * bitScale (b' i) ^ 2 := by
    intro b'
    unfold wfError
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bitScale_sq_eq_quarter_pow]; dsimp [c]; ring
  have h := wfWaterFill_optimal hB hc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) hε
  refine ⟨by rw [← hconv]; exact h.1, fun b' hb' ↦ h.2.2.1 b' (by rwa [hconv]), ?_⟩
  have hlt := h.2.2.2.2
  have heq : (B : ℝ) / (1 - (1 / 4 : ℝ)) = 4 * (B : ℝ) / 3 := by ring
  rwa [heq] at hlt

/-- **O-02 (exact bit-budget certificate for the logit envelope `∑ Dᵢ 4⁻ᵇ / 32`).** -/
theorem logit_envelope_threshold_optimal {B : ℕ} (D : Fin B → ℝ) {ε τ : ℝ}
    (hD : ∀ i, 0 < D i) (hτ : 0 < τ)
    {b : Fin B → ℕ}
    (hnext : ∀ i, 3 * (D i * bitScale (b i) ^ 2 / 32) / 4 ≤ τ)
    (hprev : ∀ i, 0 < b i → τ ≤ 3 * (D i * bitScale (b i - 1) ^ 2 / 32) / 4)
    (htight : ε < (∑ i : Fin B, D i * bitScale (b i) ^ 2) / 32 + τ)
    {b' : Fin B → ℕ} (hfeas' : (∑ i : Fin B, D i * bitScale (b' i) ^ 2) / 32 ≤ ε) :
    ∑ i : Fin B, b i ≤ ∑ i : Fin B, b' i := by
  let c : Fin B → ℝ := fun i ↦ D i / 32
  have hc : ∀ i, 0 < c i := fun i ↦ by dsimp [c]; linarith [hD i]
  have hconv : ∀ x : Fin B → ℕ,
      wfError c (1 / 4) x = (∑ i : Fin B, D i * bitScale (x i) ^ 2) / 32 := by
    intro x
    unfold wfError
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bitScale_sq_eq_quarter_pow]; dsimp [c]; ring
  have hgain : ∀ i k, wfGain c (1 / 4) i k = 3 * (D i * bitScale k ^ 2 / 32) / 4 := by
    intro i k
    unfold wfGain
    rw [bitScale_sq_eq_quarter_pow]; dsimp [c]; ring
  exact isOptimal_of_wfThreshold_cert hc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) hτ
    (fun i ↦ by rw [hgain]; exact hnext i)
    (fun i hi ↦ by rw [hgain]; exact hprev i hi)
    (by rwa [hconv])
    (by rwa [hconv])

end OptimizationDynamics.Precision
