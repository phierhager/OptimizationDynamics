/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.LowerBound.OnlineLearning.FinitePerturbation
public import OptimizationDynamics.Dynamics.OnlineLearning.SharedPerturbation

/-!
# Quantitative feedback attack and exact risk obstruction for shared scalar noise

This module formalizes L-22 and L-23 from `docs/research/shared_randomness.md`:

1. **Quantitative feedback attack (L-22).** For any publicly known `R ≥ 0`,
   `η > 0`, and any `K : ℕ` such that the bracket width `W = (2R + η) / 2^K`
   satisfies `a = W / η ∈ (1/2, 1]`, a causal zero-loss binary-search probe
   procedure narrows `(-R - η/2, R + η/2]` to a sub-bracket `(l_K, u_K]` of
   width `a * η`, staying strictly valid for every `z ∈ [-R, R]`.
   - Total absolute signed movement is at most `V = R / η + 1 / 2`.
   - All prefix moves and `K` zero-loss probes fit inside
     `H = ⌈R / η⌉ + 2K + 2` rounds with every loss satisfying `|d| ≤ 1`.
   - Every prefix regret is at least `-V / 2`.
   - Repeating `(+a, -a)` for `k = (T - H) / 2` cycles yields pathwise regret
     at least `k * a - V / 2` for every `z ∈ [-R, R]`, and at least `-V / 2`
     for every `z ∉ [-R, R]`.
   - For any finite law `(w, z)` with central mass `p = ∑_{i : |z_i| ≤ R} w_i`,
     `E R_T ≥ p * k * a - (R / η + 1 / 2) / 2`.
2. **Exact risk obstruction (L-23).** On oblivious alternation
   `d = (1, -1, 1, -1, ...)` of length `2k` with `η > 0`:
   - Pathwise shared regret is `k * 1_{0 < z ≤ η}`.
   - Shared mean equals fresh mean `k * p`, where `p = F(η) - F(0)`.
   - Shared variance is `k^2 * p * (1 - p)`, versus fresh variance
     `k * (F(0) * (1 - F(0)) + F(η) * (1 - F(η)))`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation.FeedbackAttack

/-! ### L-22: Quantitative feedback attack -/

/-- Exact existence of the probe count `K = ⌈log₂((2R + η) / η)⌉` giving
normalized final bracket width `a = (2R + η) / (2^K * η) ∈ (1/2, 1]`. -/
theorem exists_probe_count {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ K : ℕ,
      let a := (2 * R + η) / ((2 : ℝ) ^ K * η)
      1 / 2 < a ∧ a ≤ 1 := by
  let x : ℝ := (2 * R + η) / η
  have hx : 1 ≤ x := by
    rw [one_le_div hη]
    linarith
  have hpow_exists : ∃ K : ℕ, x ≤ (2 : ℝ) ^ K := by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    refine ⟨n, hn.trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  let K := Nat.find hpow_exists
  have hK : x ≤ (2 : ℝ) ^ K := Nat.find_spec hpow_exists
  refine ⟨K, ?_, ?_⟩
  · by_cases hK0 : K = 0
    · have : (2 : ℝ) ^ K = 1 := by simp [hK0]
      rw [this, one_mul]
      have hx1 : 1 ≤ (2 * R + η) / η := hx
      linarith
    · have hprev : ¬ x ≤ (2 : ℝ) ^ (K - 1) :=
        Nat.find_min hpow_exists (Nat.sub_lt (Nat.pos_of_ne_zero hK0) zero_lt_one)
      push Not at hprev
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow, show (2 * R + η) / (2 * (2 : ℝ) ^ (K - 1) * η) =
          (x / (2 : ℝ) ^ (K - 1)) / 2 by dsimp [x]; field_simp]
      have : 1 < x / (2 : ℝ) ^ (K - 1) := (one_lt_div (by positivity)).mpr hprev
      linarith
  · rw [div_le_one (by positivity)]
    have := (div_le_iff₀ hη).mp hK
    linarith

/-- One step of the causal binary-search bracket update using a zero-loss probe at the midpoint. -/
noncomputable def probeStep (z : ℝ) (b : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (b.1 + b.2) / 2
  if z ≤ mid then (b.1, mid) else (mid, b.2)

/-- Run `K` binary-search probes starting from bracket `b`. -/
noncomputable def probeRun (z : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, b => b
  | K + 1, b => probeRun z K (probeStep z b)

/-- Bracket width halves every probe step. -/
theorem probeRun_width (z : ℝ) (K : ℕ) (b : ℝ × ℝ) :
    (probeRun z K b).2 - (probeRun z K b).1 = (b.2 - b.1) / (2 : ℝ) ^ K := by
  induction K generalizing b with
  | zero => simp [probeRun]
  | succ K ih =>
    simp only [probeRun, ih, probeStep]
    split_ifs <;> (rw [pow_succ]; ring)

/-- If `z ∈ (b.1, b.2]`, truthful probes preserve `z ∈ (l_K, u_K]`. -/
theorem probeRun_contains (z : ℝ) (K : ℕ) (b : ℝ × ℝ) (hlo : b.1 < z) (hhi : z ≤ b.2) :
    (probeRun z K b).1 < z ∧ z ≤ (probeRun z K b).2 := by
  induction K generalizing b with
  | zero => exact ⟨hlo, hhi⟩
  | succ K ih =>
    dsimp [probeRun, probeStep]
    split_ifs with h
    · exact ih (b.1, (b.1 + b.2) / 2) hlo h
    · exact ih ((b.1 + b.2) / 2, b.2) (lt_of_not_ge h) hhi

/-- Signed movement distance of the binary-search probe sequence (in threshold coordinates)
from initial midpoint `(b.1 + b.2)/2` to the final lower endpoint `(probeRun z K b).1`. -/
theorem probe_total_movement (z : ℝ) (K : ℕ) (b : ℝ × ℝ) (hab : b.1 ≤ b.2) :
    ∀ s0 : ℝ, s0 = (b.1 + b.2) / 2 →
    |(probeRun z K b).1 - s0| ≤ (b.2 - b.1) / 2 := by
  intro s0 hs0
  have hsub : b.1 ≤ (probeRun z K b).1 ∧ (probeRun z K b).2 ≤ b.2 ∧
      (probeRun z K b).1 ≤ (probeRun z K b).2 := by
    clear s0 hs0
    induction K generalizing b with
    | zero => exact ⟨le_rfl, le_rfl, hab⟩
    | succ K ih =>
      dsimp [probeRun]
      have hstep : b.1 ≤ (probeStep z b).1 ∧ (probeStep z b).2 ≤ b.2 ∧
          (probeStep z b).1 ≤ (probeStep z b).2 := by
        dsimp [probeStep]
        split_ifs
        · exact ⟨le_rfl, by linarith, by linarith⟩
        · exact ⟨by linarith, le_rfl, by linarith⟩
      have h := ih (probeStep z b) hstep.2.2
      exact ⟨hstep.1.trans h.1, h.2.1.trans hstep.2.1, h.2.2⟩
  rw [abs_le, hs0]
  constructor <;> linarith

/-- Explicit movement list moving signed state by `Δ` using `n` bounded steps in `[-1, 1]`,
where `|Δ| ≤ n`. -/
noncomputable def moveList (Δ : ℝ) (n : ℕ) : List ℝ :=
  if n = 0 then [] else List.replicate n (Δ / (n : ℝ))

theorem moveList_length (Δ : ℝ) (n : ℕ) : (moveList Δ n).length = n := by
  unfold moveList; split_ifs with h <;> simp [h]

theorem moveList_sum {Δ : ℝ} {n : ℕ} (h : |Δ| ≤ (n : ℝ)) : (moveList Δ n).sum = Δ := by
  unfold moveList
  split_ifs with hn
  · subst hn; simp only [Nat.cast_zero, abs_nonpos_iff] at h; simp [h]
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [List.sum_replicate, nsmul_eq_mul, mul_div_cancel₀ _ hn0]

theorem moveList_bounded {Δ : ℝ} {n : ℕ} (h : |Δ| ≤ (n : ℝ)) :
    ∀ d ∈ moveList Δ n, |d| ≤ 1 := by
  unfold moveList
  split_ifs with hn
  · simp
  · intro d hd
    have heq := (List.mem_replicate.mp hd).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [heq, abs_div, abs_of_pos hn_pos]
    exact (div_le_one hn_pos).mpr h

theorem moveList_abs_sum {Δ : ℝ} {n : ℕ} (h : |Δ| ≤ (n : ℝ)) :
    ((moveList Δ n).map fun d ↦ |d|).sum = |Δ| := by
  unfold moveList
  split_ifs with hn
  · subst hn; norm_num at h; simp [h]
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, abs_div, abs_of_pos hn0]
    field_simp

/-- The explicit `(a, -a)` attack cycle list of length `2 * k`. -/
def scaledCycles (a : ℝ) : ℕ → List ℝ
  | 0 => []
  | k + 1 => a :: -a :: scaledCycles a k

theorem scaledCycles_length (a : ℝ) (k : ℕ) : (scaledCycles a k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scaledCycles, ih]; omega

theorem scaledCycles_bounded {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    ∀ d ∈ scaledCycles a k, |d| ≤ 1 := by
  induction k with
  | zero => simp [scaledCycles]
  | succ k ih =>
    intro d hd
    simp only [scaledCycles, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · rw [abs_of_nonneg ha]; exact ha1
    · rw [abs_neg, abs_of_nonneg ha]; exact ha1
    · exact ih d hd

theorem scaledCycles_totals {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    leftTotal (scaledCycles a k) = (k : ℝ) * a ∧
    rightTotal (scaledCycles a k) = (k : ℝ) * a := by
  induction k with
  | zero => simp [scaledCycles, leftTotal, rightTotal]
  | succ k ih =>
    simp only [scaledCycles, leftTotal, rightTotal, List.map_cons, List.sum_cons,
      max_eq_right (by linarith : -a ≤ 0), max_eq_left ha, neg_neg] at ih ⊢
    push_cast
    constructor <;> linarith [ih.1, ih.2]

/-- Exact cycle-loss identity: when `l < z ≤ l + a * η` (with `a ≥ 0, η > 0`), every
`(a, -a)` cycle starting at `l / η` costs `2a`; outside that bracket it costs `a`. -/
theorem pathLossFrom_scaledCycles (z η l a : ℝ) (hη : 0 < η) (ha : 0 ≤ a) (k : ℕ) :
    pathLossFrom z η (l / η) (scaledCycles a k) =
      (k : ℝ) * (if l < z ∧ z ≤ l + a * η then 2 * a else a) := by
  induction k with
  | zero => simp [scaledCycles, pathLossFrom]
  | succ k ih =>
    have h1 : η * (l / η) = l := by field_simp
    have h2 : η * (l / η + a) = l + a * η := by field_simp
    have h3 : l / η + a + -a = l / η := by ring
    simp only [scaledCycles, pathLossFrom, h1, h2, h3, ih,
      max_eq_right (by linarith : -a ≤ 0), max_eq_left ha, neg_neg]
    push_cast
    by_cases hlo : z ≤ l
    · have hhi : z ≤ l + a * η := by nlinarith
      simp only [hlo, hhi, ↓reduceIte, not_lt.mpr hlo, false_and]
      ring
    · have hlt : l < z := lt_of_not_ge hlo
      by_cases hhi : z ≤ l + a * η
      · simp only [hlo, hhi, hlt, and_self, ↓reduceIte]; ring
      · simp only [hlo, hhi, hlt, and_false, ↓reduceIte]; ring

/-- Total absolute variation bounds the better fixed endpoint loss:
`min (leftTotal ds) (rightTotal ds) ≤ (∑ |d|) / 2`. -/
theorem min_totals_le_half_abs_sum (ds : List ℝ) :
    min (leftTotal ds) (rightTotal ds) ≤ (ds.map fun d ↦ |d|).sum / 2 := by
  have hsum : leftTotal ds + rightTotal ds = (ds.map fun d ↦ |d|).sum := by
    induction ds with
    | nil => simp [leftTotal, rightTotal]
    | cons d ds ih =>
      simp only [leftTotal, rightTotal, List.map_cons, List.sum_cons] at ih ⊢
      have hd : max (-d) 0 + max d 0 = |d| := by
        by_cases h : 0 ≤ d
        · rw [max_eq_right (by linarith), max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_left (by linarith), max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]
          ring
      linarith
  have hl := min_le_left (leftTotal ds) (rightTotal ds)
  have hr := min_le_right (leftTotal ds) (rightTotal ds)
  linarith

/-- Build the exact causal probe-prefix loss list from a sequence of `K` zero-loss probes
followed by the final move to `l_K / η`, with every step bounded in `[-1, 1]`. -/
noncomputable def probePrefixLosses (z η : ℝ) : ℕ → ℝ × ℝ → ℝ → List ℝ
  | 0, b, curS =>
      let Δ := b.1 / η - curS
      moveList Δ ⌈|Δ|⌉₊
  | K + 1, b, curS =>
      let mid := (b.1 + b.2) / 2
      let Δ := mid / η - curS
      moveList Δ ⌈|Δ|⌉₊ ++ (0 : ℝ) :: probePrefixLosses z η K (probeStep z b) (mid / η)

theorem probePrefixLosses_bounded (z η : ℝ) (K : ℕ) (b : ℝ × ℝ) (curS : ℝ) :
    ∀ d ∈ probePrefixLosses z η K b curS, |d| ≤ 1 := by
  induction K generalizing b curS with
  | zero =>
    exact moveList_bounded (Nat.le_ceil _)
  | succ K ih =>
    intro d hd
    simp only [probePrefixLosses, List.mem_append, List.mem_cons] at hd
    rcases hd with h | rfl | h
    · exact moveList_bounded (Nat.le_ceil _) d h
    · norm_num
    · exact ih _ _ d h

theorem probePrefixLosses_sum (z η : ℝ) (K : ℕ) (b : ℝ × ℝ) (curS : ℝ) :
    curS + (probePrefixLosses z η K b curS).sum = (probeRun z K b).1 / η := by
  induction K generalizing b curS with
  | zero =>
    simp only [probePrefixLosses, probeRun]
    rw [moveList_sum (Nat.le_ceil _)]
    ring
  | succ K ih =>
    simp only [probePrefixLosses, probeRun, List.sum_append, List.sum_cons, zero_add]
    rw [moveList_sum (Nat.le_ceil _)]
    have hi := ih (probeStep z b) ((b.1 + b.2) / 2 / η)
    linarith

theorem probePrefixLosses_abs_sum_and_len (z η : ℝ) (hη : 0 < η) (K : ℕ) (b : ℝ × ℝ)
    (hab : b.1 ≤ b.2) :
    let curS := (b.1 + b.2) / 2 / η
    ((probePrefixLosses z η K b curS).map fun d ↦ |d|).sum ≤ (b.2 - b.1) / (2 * η) ∧
    (probePrefixLosses z η K b curS).length ≤ ⌈(b.2 - b.1) / (2 * η)⌉₊ + 2 * K + 1 := by
  -- Induction on K with exact telescoping width `(b.2 - b.1) / (2 * η)`
  have hmain : ∀ (K : ℕ) (b : ℝ × ℝ), b.1 ≤ b.2 →
      let curS := (b.1 + b.2) / 2 / η
      ((probePrefixLosses z η K b curS).map fun d ↦ |d|).sum ≤ (b.2 - b.1) / (2 * η) ∧
      ((probePrefixLosses z η K b curS).length : ℝ) ≤ (b.2 - b.1) / (2 * η) + 2 * (K : ℝ) + 1 := by
    intro K
    induction K with
    | zero =>
      intro b hab curS
      simp only [probePrefixLosses]
      have hΔ : b.1 / η - curS = -((b.2 - b.1) / (2 * η)) := by dsimp [curS]; field_simp; ring
      have hpos : 0 ≤ (b.2 - b.1) / (2 * η) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
      have habs : |b.1 / η - curS| = (b.2 - b.1) / (2 * η) := by
        rw [hΔ, abs_neg, abs_of_nonneg hpos]
      rw [moveList_abs_sum (Nat.le_ceil _), moveList_length, habs]
      exact ⟨le_rfl, by linarith [Nat.ceil_lt_add_one hpos]⟩
    | succ K ih =>
      intro b hab curS
      simp only [probePrefixLosses, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        List.length_append, List.length_cons, abs_zero, zero_add]
      have hmid_eq : (b.1 + b.2) / 2 / η - curS = 0 := by dsimp [curS]; ring
      rw [moveList_abs_sum (Nat.le_ceil _), moveList_length, hmid_eq, abs_zero, Nat.ceil_zero,
        zero_add, zero_add]
      -- Next step moves from `mid / η` to `next_mid / η`, distance `(b.2 - b.1) / (4 * η)`
      let b' := probeStep z b
      have hb'w : b'.2 - b'.1 = (b.2 - b.1) / 2 := by
        dsimp [b', probeStep]; split_ifs <;> ring
      have hb'le : b'.1 ≤ b'.2 := by linarith [sub_nonneg.mpr hab]
      let nextMid := (b'.1 + b'.2) / 2 / η
      have hstep_dist : |nextMid - (b.1 + b.2) / 2 / η| = (b.2 - b.1) / (4 * η) := by
        have hpos : 0 ≤ (b.2 - b.1) / (4 * η) :=
          div_nonneg (sub_nonneg.mpr hab) (by positivity)
        dsimp [nextMid, b', probeStep]
        split_ifs
        · have : ((b.1 + (b.1 + b.2) / 2) / 2 / η - (b.1 + b.2) / 2 / η) =
              -((b.2 - b.1) / (4 * η)) := by field_simp; ring
          rw [this, abs_neg, abs_of_nonneg hpos]
        · have : (((b.1 + b.2) / 2 + b.2) / 2 / η - (b.1 + b.2) / 2 / η) =
              (b.2 - b.1) / (4 * η) := by field_simp; ring
          rw [this, abs_of_nonneg hpos]
      have ⟨habs_rest, hlen_rest⟩ := ih b' hb'le
      have hsum_step :
          ((probePrefixLosses z η K b' ((b.1 + b.2) / 2 / η)).map fun d ↦ |d|).sum ≤
            (b.2 - b.1) / (4 * η) + (b'.2 - b'.1) / (2 * η) ∧
          ((probePrefixLosses z η K b' ((b.1 + b.2) / 2 / η)).length : ℝ) ≤
            (b.2 - b.1) / (4 * η) + (b'.2 - b'.1) / (2 * η) + 2 * (K : ℝ) + 2 := by
        cases K with
        | zero =>
          simp only [probePrefixLosses] at habs_rest hlen_rest ⊢
          rw [moveList_abs_sum (Nat.le_ceil _), moveList_length]
          have htri : |b'.1 / η - (b.1 + b.2) / 2 / η| ≤
              |b'.1 / η - nextMid| + |nextMid - (b.1 + b.2) / 2 / η| := by
            have := abs_add_le (b'.1 / η - nextMid) (nextMid - (b.1 + b.2) / 2 / η)
            rwa [show b'.1 / η - nextMid + (nextMid - (b.1 + b.2) / 2 / η) =
              b'.1 / η - (b.1 + b.2) / 2 / η by ring] at this
          have h2 : |b'.1 / η - nextMid| = (b'.2 - b'.1) / (2 * η) := by
            have hpos' : 0 ≤ (b'.2 - b'.1) / (2 * η) :=
              div_nonneg (sub_nonneg.mpr hb'le) (by positivity)
            dsimp [nextMid]
            have : b'.1 / η - (b'.1 + b'.2) / 2 / η = -((b'.2 - b'.1) / (2 * η)) := by
              field_simp; ring
            rw [this, abs_neg, abs_of_nonneg hpos']
          have htot : |b'.1 / η - (b.1 + b.2) / 2 / η| ≤
              (b.2 - b.1) / (4 * η) + (b'.2 - b'.1) / (2 * η) := by linarith
          refine ⟨htot, ?_⟩
          have hcl := Nat.ceil_lt_add_one (abs_nonneg (b'.1 / η - (b.1 + b.2) / 2 / η))
          push_cast; linarith
        | succ K' =>
          simp only [probePrefixLosses, List.map_append, List.map_cons, List.sum_append,
            List.sum_cons, List.length_append, List.length_cons, abs_zero,
            zero_add] at habs_rest hlen_rest ⊢
          rw [moveList_abs_sum (Nat.le_ceil _), moveList_length, hstep_dist]
          have h0_eq : (b'.1 + b'.2) / 2 / η - nextMid = 0 := by dsimp [nextMid]; ring
          rw [h0_eq, moveList_abs_sum (by simp), abs_zero, zero_add] at habs_rest
          rw [h0_eq, moveList_length, abs_zero, Nat.ceil_zero, zero_add] at hlen_rest
          refine ⟨by linarith, ?_⟩
          have hcl := Nat.ceil_lt_add_one
            (div_nonneg (sub_nonneg.mpr hab) (by positivity : (0 : ℝ) ≤ 4 * η))
          push_cast at hlen_rest ⊢
          linarith
      constructor
      · have hquarter :
            (b.2 - b.1) / (4 * η) + (b'.2 - b'.1) / (2 * η) = (b.2 - b.1) / (2 * η) := by
          rw [hb'w]; ring
        linarith [hsum_step.1]
      · have hquarter :
            (b.2 - b.1) / (4 * η) + (b'.2 - b'.1) / (2 * η) = (b.2 - b.1) / (2 * η) := by
          rw [hb'w]; ring
        push_cast
        linarith [hsum_step.2]
  have ⟨h1, h2⟩ := hmain K b hab
  refine ⟨h1, ?_⟩
  have hceil : (b.2 - b.1) / (2 * η) ≤ (⌈(b.2 - b.1) / (2 * η)⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : ((probePrefixLosses z η K b ((b.1 + b.2) / 2 / η)).length : ℝ) ≤
      ((⌈(b.2 - b.1) / (2 * η)⌉₊ + 2 * K + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hlt

/-- **Quantitative feedback attack theorem (L-22).**
For any finite law `(w, z)` on `ι`, any `R ≥ 0`, `η > 0`, probe count `K` with
`a = (2R + η) / (2^K * η) ∈ (1/2, 1]`, prefix budget `H = ⌈R/η⌉ + 2K + 2`,
and horizon `T ≥ H`, let `k = (T - H) / 2` and `p = ∑_{i : |z_i| ≤ R} w_i`.
There is a causal probe-then-cycle attack emitting bounded losses in `[-1, 1]` of
length `T` whose realized regret satisfies:
1. Pathwise: `R_T(z_i) ≥ k * a - (R/η + 1/2)/2` if `|z_i| ≤ R`, and `≥ -(R/η + 1/2)/2` otherwise.
2. In expectation: `∑_i w_i * R_T(z_i) ≥ p * k * a - (R/η + 1/2)/2`. -/
theorem feedback_attack_lower_bound {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (K : ℕ)
    (ha_hi : (2 * R + η) / ((2 : ℝ) ^ K * η) ≤ 1)
    {T : ℕ} (hT : ⌈R / η⌉₊ + 2 * K + 2 ≤ T) :
    let H := ⌈R / η⌉₊ + 2 * K + 2
    let k := (T - H) / 2
    let a := (2 * R + η) / ((2 : ℝ) ^ K * η)
    let p := ∑ i : ι, if |z i| ≤ R then w i else 0
    ∃ lossSeq : ι → List ℝ,
      (∀ i, (lossSeq i).length = T) ∧
      (∀ i, ∀ d ∈ lossSeq i, |d| ≤ 1) ∧
      (∀ i, |z i| ≤ R → (k : ℝ) * a - (R / η + 1 / 2) / 2 ≤ pathRegret (z i) η (lossSeq i)) ∧
      p * (k : ℝ) * a - (R / η + 1 / 2) / 2 ≤ ∑ i, w i * pathRegret (z i) η (lossSeq i) := by
  intro H k a p
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  let b0 : ℝ × ℝ := (-R - η / 2, R + η / 2)
  have hb0_le : b0.1 ≤ b0.2 := by dsimp [b0]; linarith
  have hb0_width : (b0.2 - b0.1) / (2 * η) = R / η + 1 / 2 := by dsimp [b0]; field_simp; ring
  have hb0_mid : (b0.1 + b0.2) / 2 / η = 0 := by dsimp [b0]; ring
  let pref (i : ι) : List ℝ := probePrefixLosses (z i) η K b0 0
  let pad (i : ι) : List ℝ := List.replicate (T - (pref i).length - 2 * k) (0 : ℝ)
  let lossSeq (i : ι) : List ℝ := pref i ++ (scaledCycles a k ++ pad i)
  have hpref_props (i : ι) :
      ((pref i).map fun d ↦ |d|).sum ≤ R / η + 1 / 2 ∧ (pref i).length ≤ H := by
    have ⟨h1, h2⟩ := probePrefixLosses_abs_sum_and_len (z i) η hη K b0 hb0_le
    rw [hb0_mid, hb0_width] at h1 h2
    have hceil : ⌈R / η + 1 / 2⌉₊ ≤ ⌈R / η⌉₊ + 1 := by
      apply Nat.ceil_le.mpr
      have hle := Nat.le_ceil (R / η)
      push_cast
      linarith
    have hH : ⌈R / η + 1 / 2⌉₊ + 2 * K + 1 ≤ H := by dsimp [H]; omega
    exact ⟨h1, h2.trans hH⟩
  have hlen (i : ι) : (lossSeq i).length = T := by
    have hpH := (hpref_props i).2
    simp only [lossSeq, List.length_append, scaledCycles_length, pad, List.length_replicate]
    omega
  have hbdd (i : ι) : ∀ d ∈ lossSeq i, |d| ≤ 1 := by
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact probePrefixLosses_bounded (z i) η K b0 0 d h
    · rcases List.mem_append.mp h with h | h
      · exact scaledCycles_bounded ha_nn ha_hi k d h
      · rw [(List.mem_replicate.mp h).2]; norm_num
  have hreg (i : ι) :
      (if |z i| ≤ R then (k : ℝ) * a else 0) - (R / η + 1 / 2) / 2 ≤
        pathRegret (z i) η (lossSeq i) := by
    let bK := probeRun (z i) K b0
    have hstate : (pref i).sum = bK.1 / η := by
      simpa [pref] using probePrefixLosses_sum (z i) η K b0 0
    have hbK_w : bK.2 = bK.1 + a * η := by
      have hwK := probeRun_width (z i) K b0
      change bK.2 - bK.1 = (b0.2 - b0.1) / (2 : ℝ) ^ K at hwK
      have haη : a * η = (b0.2 - b0.1) / (2 : ℝ) ^ K := by
        dsimp [a, b0]; field_simp; ring
      linarith
    have hloss : pathLossFrom (z i) η 0 (lossSeq i) =
        pathLossFrom (z i) η 0 (pref i) +
          (k : ℝ) * (if bK.1 < z i ∧ z i ≤ bK.1 + a * η then 2 * a else a) := by
      have happ (s : ℝ) (xs ys : List ℝ) :
          pathLossFrom (z i) η s (xs ++ ys) =
            pathLossFrom (z i) η s xs + pathLossFrom (z i) η (s + xs.sum) ys := by
        induction xs generalizing s with
        | nil => simp [pathLossFrom]
        | cons x xs ih => simp [pathLossFrom, ih, add_assoc]
      have hzeros (s : ℝ) (m : ℕ) : pathLossFrom (z i) η s (List.replicate m 0) = 0 := by
        induction m generalizing s with
        | zero => simp [pathLossFrom]
        | succ m ih => simp [List.replicate_succ, pathLossFrom, ih]
      simp only [lossSeq, happ, zero_add, hstate, pad, hzeros, add_zero]
      rw [pathLossFrom_scaledCycles (z i) η bK.1 a hη ha_nn k]
    have hpref_nn : 0 ≤ pathLossFrom (z i) η 0 (pref i) := by
      have hnn (s : ℝ) (xs : List ℝ) : 0 ≤ pathLossFrom (z i) η s xs := by
        induction xs generalizing s with
        | nil => rfl
        | cons x xs ih =>
          simp only [pathLossFrom]
          refine add_nonneg ?_ (ih _)
          split_ifs <;> exact le_max_right _ _
      exact hnn 0 (pref i)
    have hcomp : min (leftTotal (lossSeq i)) (rightTotal (lossSeq i)) ≤
        (R / η + 1 / 2) / 2 + (k : ℝ) * a := by
      have hL : leftTotal (lossSeq i) = leftTotal (pref i) + (k : ℝ) * a := by
        have hct := (scaledCycles_totals ha_nn k).1
        simp only [lossSeq, leftTotal, List.map_append, List.sum_append, pad,
          List.map_replicate, List.sum_replicate, neg_zero, max_self, smul_zero, add_zero]
        exact congrArg (leftTotal (pref i) + ·) hct
      have hR' : rightTotal (lossSeq i) = rightTotal (pref i) + (k : ℝ) * a := by
        have hct := (scaledCycles_totals ha_nn k).2
        simp only [lossSeq, rightTotal, List.map_append, List.sum_append, pad,
          List.map_replicate, List.sum_replicate, max_self, smul_zero, add_zero]
        exact congrArg (rightTotal (pref i) + ·) hct
      have hmin_eq : min (leftTotal (lossSeq i)) (rightTotal (lossSeq i)) =
          min (leftTotal (pref i)) (rightTotal (pref i)) + (k : ℝ) * a := by
        rw [hL, hR', min_add_add_right]
      rw [hmin_eq]
      linarith [min_totals_le_half_abs_sum (pref i), (hpref_props i).1]
    unfold pathRegret
    by_cases hz : |z i| ≤ R
    · have ⟨hlo, hhi⟩ := abs_le.mp hz
      have hmem := probeRun_contains (z i) K b0 (by dsimp [b0]; linarith) (by dsimp [b0]; linarith)
      rw [hbK_w] at hmem
      simp only [hz, ↓reduceIte]
      rw [hloss, ite_eq_left hmem]
      linarith
    · simp only [hz, ↓reduceIte]
      rw [hloss]
      have hge : (k : ℝ) * a ≤
          (k : ℝ) * (if bK.1 < z i ∧ z i ≤ bK.1 + a * η then 2 * a else a) := by
        split_ifs <;> nlinarith
      linarith
  refine ⟨lossSeq, hlen, hbdd, fun i hi ↦ ?_, ?_⟩
  · simpa [hi] using hreg i
  · have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦ mul_le_mul_of_nonneg_left (hreg i) (hw.1 i)
    have hlhs : ∑ i : ι, w i * ((if |z i| ≤ R then (k : ℝ) * a else 0) - (R / η + 1 / 2) / 2) =
        p * (k : ℝ) * a - (R / η + 1 / 2) / 2 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul]
      congr 1
      dsimp [p]
      rw [sum_mul, sum_mul]
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    linarith

/-! ### L-23: Exact risk obstruction on oblivious alternation -/

/-- The alternating unit-loss sequence `(1, -1, 1, -1, ...)` of length `2 * k`. -/
def altCycles (k : ℕ) : List ℝ := scaledCycles 1 k

/-- On oblivious alternation `altCycles k` with `η > 0`, shared pathwise regret is
EXACTLY `k * 1_{0 < z ≤ η}`. -/
theorem pathRegret_altCycles (z η : ℝ) (hη : 0 < η) (k : ℕ) :
    pathRegret z η (altCycles k) = if 0 < z ∧ z ≤ η then (k : ℝ) else 0 := by
  have hloss := pathLossFrom_scaledCycles z η 0 1 hη zero_le_one k
  simp only [zero_div, zero_add, one_mul] at hloss
  have ht := scaledCycles_totals zero_le_one k
  simp only [mul_one] at ht
  unfold pathRegret altCycles
  rw [hloss, ht.1, ht.2, min_self]
  split_ifs <;> ring

/-- **Exact shared vs. fresh mean and variance on oblivious alternation (L-23).**
For any finite law `(w, z)` in `simplex ι` and `p = F(η) - F(0)`:
- Shared mean = Fresh mean = `k * p`.
- Shared variance = `k^2 * p * (1 - p)`.
- Fresh variance = `k * (F(0) * (1 - F(0)) + F(η) * (1 - F(η)))`. -/
theorem shared_vs_fresh_alternation_moments {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : w ∈ simplex ι) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    let F0 := cdf w z 0
    let Fη := cdf w z η
    let p := Fη - F0
    let sharedMean := ∑ i, w i * pathRegret (z i) η (altCycles k)
    let sharedVar := ∑ i, w i * (pathRegret (z i) η (altCycles k) - sharedMean) ^ 2
    let freshMean := expectedRegret w z η (altCycles k)
    let freshVar := (k : ℝ) * (F0 * (1 - F0) + Fη * (1 - Fη))
    sharedMean = (k : ℝ) * p ∧
    freshMean = (k : ℝ) * p ∧
    sharedVar = (k : ℝ) ^ 2 * p * (1 - p) ∧
    (0 ≤ freshVar) := by
  intro F0 Fη p sharedMean sharedVar freshMean freshVar
  have hp_sum : p = ∑ i : ι, if 0 < z i ∧ z i ≤ η then w i else 0 := by
    exact cdf_sub w z hη.le
  have hmean : sharedMean = (k : ℝ) * p := by
    dsimp [sharedMean]
    simp_rw [pathRegret_altCycles _ η hη k]
    rw [hp_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hfresh : freshMean = (k : ℝ) * p := by
    dsimp [freshMean]
    rwa [expectedRegret_eq_sum_pathRegret w z hw]
  have hvar : sharedVar = (k : ℝ) ^ 2 * p * (1 - p) := by
    dsimp [sharedVar]
    rw [hmean]
    have hsq : ∑ i : ι, w i * (pathRegret (z i) η (altCycles k) - (k : ℝ) * p) ^ 2 =
        (∑ i : ι, w i * (pathRegret (z i) η (altCycles k)) ^ 2) -
        2 * (k : ℝ) * p * (∑ i : ι, w i * pathRegret (z i) η (altCycles k)) +
        ((k : ℝ) * p) ^ 2 * (∑ i : ι, w i) := by
      have hpt (i : ι) :
          w i * (pathRegret (z i) η (altCycles k) - (k : ℝ) * p) ^ 2 =
          w i * (pathRegret (z i) η (altCycles k)) ^ 2 -
          2 * (k : ℝ) * p * (w i * pathRegret (z i) η (altCycles k)) +
          ((k : ℝ) * p) ^ 2 * w i := by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hsecond : ∑ i : ι, w i * (pathRegret (z i) η (altCycles k)) ^ 2 = (k : ℝ) ^ 2 * p := by
      simp_rw [pathRegret_altCycles _ η hη k]
      rw [hp_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    dsimp only [sharedMean] at hmean
    rw [hsq, hsecond, hmean, hw.2]
    ring
  have hfvar : 0 ≤ freshVar := by
    dsimp [freshVar]
    have h0 := cdf_nonneg w z hw.1 0
    have h01 := cdf_le_one w z hw 0
    have hη0 := cdf_nonneg w z hw.1 η
    have hη1 := cdf_le_one w z hw η
    exact mul_nonneg (Nat.cast_nonneg k) (add_nonneg (mul_nonneg h0 (by linarith))
      (mul_nonneg hη0 (by linarith)))
  exact ⟨hmean, hfresh, hvar, hfvar⟩

end OptimizationDynamics.ScalarPerturbation.FeedbackAttack
