/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.GeometricBellman
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Ring.RingNF

/-!
# Exact bilateral-geometric best response and infinite-law equivalence

We construct the explicit remaining-horizon public controller attaining
`Geometric.envelope` at every one-sided posterior node and `G_T` at the root
(`L-46`). We also prove exact equivalence between the infinite bilateral-geometric
cell law `w(-r) = w(1+r) = 2^(-r-2)` (which equals the integer cell law of a
centered Laplace variable of scale `1 / log 2`), its positive-rate rescaling, and
the finite `2T`-atom capped law used in `GeometricBellman`.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.Geometric

open MeasureTheory

/-- Exact worst-case expected regret `G_T` against the bilateral-geometric law. -/
def exactValue : ℕ → ℚ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 3 / 4
  | n + 3 => upperAfter n

/-- Greedy public tree once the private cell `k` is known. -/
def greedyPlan (k : ℤ) : (n : ℕ) → ℤ → Plan n
  | 0, _ => .done
  | n + 1, s =>
      let pred := decide (k ≤ s)
      .step pred (greedyPlan k n (s + change pred)) (greedyPlan k n (s + change pred))

theorem greedyPlan_score (k : ℤ) (n : ℕ) (s : ℤ) :
    (greedyPlan k n s).score k s = |greedy k n s| := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [greedyPlan, Plan.score, Periodic.observeCell, greedy, change]
    by_cases h : k ≤ s
    · simp only [h, decide_true, ite_true, sub_eq_add_neg, neg_zero, add_zero]
      exact ih (s + -1)
    · simp only [h, decide_false, ite_true, sub_zero, Bool.false_eq_true, ite_false]
      exact ih (s + 1)

/-- Remaining-horizon public best-response controller for the one-sided posterior `(r, d)`.
It uses no private scalar argument: at known queries (`d ≥ 1`) it charges the known
action; at new outward queries (`d = 0`) it charges the initial side when `n ≤ 1`
remaining rounds follow, and the opposite side when `n ≥ 2` remaining rounds follow. -/
def bestResponseOneSided : (n : ℕ) → ℕ → ℕ → Plan n
  | 0, _, _ => .done
  | n + 1, r, d + 1 =>
      .step true (bestResponseOneSided n r d) (bestResponseOneSided n r d)
  | n + 1, r, 0 =>
      if n ≤ 1 then
        .step true (bestResponseOneSided n (r + 1) 0)
          (greedyPlan (-(r : ℤ)) n (position (r + 1) 0))
      else
        .step false (bestResponseOneSided n (r + 1) 2)
          (greedyPlan (-(r : ℤ)) n (position (r + 1) 2))

private theorem frontier_charge_eq {n r : ℕ} (hn : n ≤ 1) :
    (envelope n (r + 1) 0 +
      ((|greedy (-(r : ℤ)) n (-(r : ℤ) - 2)| : ℤ) : ℚ) - 2) / 2 =
      envelope (n + 1) r 0 := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · rw [envelope_frontier, envelope_frontier, greedy_below]
    norm_num [boundary]; ring
  · rw [envelope_frontier, envelope_frontier, greedy_below]
    norm_num [boundary]; ring

private theorem frontier_return_eq {n r : ℕ} (hn : 2 ≤ n) :
    (envelope n (r + 1) 2 +
      ((|greedy (-(r : ℤ)) n (-(r : ℤ))| : ℤ) : ℚ) - 2) / 2 =
      envelope (n + 1) r 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 2 + m = m + 2 := by omega
  rw [h1, envelope_two, envelope_frontier, greedy_upper]
  have hne0 : ¬ m + 2 = 0 := by omega
  have hne1 : ¬ m + 2 = 1 := by omega
  have hsub : m + 2 - 2 = m := by omega
  have hp : (m + 2) % 2 = m % 2 := by omega
  rw [ite_eq_right hne0, ite_eq_right hne1, hsub, hp]
  have hb : boundary (m + 3) = (boundary m - if m % 2 = 0 then 1 else 0) / 2 := rfl
  rw [hb]
  by_cases hm : m % 2 = 0
  · rw [ite_eq_left hm, hm]; norm_num; ring
  · have hm1 : m % 2 = 1 := by omega
    rw [ite_eq_right hm, hm1]; norm_num; ring

/-- Exact attainment of the one-sided Bellman envelope at every node and valid cap. -/
theorem bestResponseOneSided_average_score (n r d cap : ℕ) (hcap : n ≤ cap) :
    average cap (fun g ↦ ((bestResponseOneSided n r d).score (-(r : ℤ) - g) (position r d) : ℚ)) =
      envelope n r d := by
  induction n generalizing r d cap with
  | zero => simp [bestResponseOneSided, Plan.score]
  | succ n ih =>
    cases d with
    | succ d =>
      simp only [bestResponseOneSided]
      simp_rw [Plan.score_known_true]
      rw [envelope_known]
      exact ih r d cap (by omega)
    | zero =>
      cases cap with
      | zero => omega
      | succ cap =>
        simp only [bestResponseOneSided]
        by_cases hn : n ≤ 1
        · simp only [hn, ite_true, average_frontier]
          have hs : position r 0 + change true = position (r + 1) 0 := by
            dsimp [position, change]; omega
          have hk : position (r + 1) 0 = -(r : ℤ) - 2 := by unfold position; omega
          rw [hs, ih (r + 1) 0 cap (by omega), greedyPlan_score, hk]
          linarith [frontier_charge_eq (r := r) hn]
        · simp only [hn, ite_false, average_frontier]
          have hs : position r 0 + change false = position (r + 1) 2 := by
            dsimp [position, change]; omega
          have hk : position (r + 1) 2 = -(r : ℤ) := by unfold position; omega
          rw [hs, ih (r + 1) 2 cap (by omega), greedyPlan_score, hk]
          linarith [frontier_return_eq (r := r) (by omega : 2 ≤ n)]

/-- Root public best-response controller at horizon `n + 1` (initial prediction `first`). -/
def bestResponse (n : ℕ) (first : Bool := true) : Plan (n + 1) :=
  let base : Plan (n + 1) :=
    .step true (bestResponseOneSided n 0 0) (bestResponseOneSided n 0 2).mirror
  if first then base else base.mirror

theorem bestResponse_meanScore (n : ℕ) (first : Bool := true) :
    meanScore (bestResponse n first) = (envelope n 0 0 + envelope n 0 2 - 2) / 2 := by
  have hmirror_inv : ∀ {m : ℕ} (p : Plan m), p.mirror.mirror = p := by
    intro m p
    induction p with
    | done => rfl
    | step pred l r ihl ihr => simp [Plan.mirror, ihl, ihr]
  have htrue :
      meanScore (Plan.step true (bestResponseOneSided n 0 0) (bestResponseOneSided n 0 2).mirror) =
        (envelope n 0 0 + envelope n 0 2 - 2) / 2 := by
    have hm (g : ℕ) :
        (Plan.step true (bestResponseOneSided n 0 0) (bestResponseOneSided n 0 2).mirror).score
          (1 + (g : ℤ)) 0 =
        (Plan.step true (bestResponseOneSided n 0 0)
          (bestResponseOneSided n 0 2).mirror).mirror.score (-(g : ℤ)) 0 := by
      have h := (Plan.step true (bestResponseOneSided n 0 0)
        (bestResponseOneSided n 0 2).mirror).score_mirror (1 + (g : ℤ)) 0
      simpa using h.symm
    unfold meanScore
    simp_rw [hm]
    have hl := bestResponseOneSided_average_score n 0 0 n le_rfl
    have hr := bestResponseOneSided_average_score n 0 2 n le_rfl
    have hl' : average n (fun g ↦ ((bestResponseOneSided n 0 0).score (-(g : ℤ)) (-1) : ℚ)) =
        envelope n 0 0 := by simpa [position] using hl
    have hr' : average n (fun g ↦ ((bestResponseOneSided n 0 2).score (-(g : ℤ)) 1 : ℚ)) =
        envelope n 0 2 := by simpa [position] using hr
    have hn (g : ℕ) : -(g : ℤ) ≤ 0 := by omega
    norm_num [Plan.mirror, hmirror_inv, Plan.score, Periodic.observeCell, change, hn,
      average_sub_const]
    linarith [hl', hr']
  unfold bestResponse
  cases first
  · simp only [Bool.false_eq_true, ite_false]
    have hm_sym : ∀ {m : ℕ} (p : Plan (m + 1)), meanScore p.mirror = meanScore p := by
      intro m p
      unfold meanScore
      have hl (r : ℕ) : p.mirror.score (-(r : ℤ)) 0 = p.score (1 + (r : ℤ)) 0 := by
        have h := p.score_mirror (1 + (r : ℤ)) 0
        simpa using h
      have hr (r : ℕ) : p.mirror.score (1 + (r : ℤ)) 0 = p.score (-(r : ℤ)) 0 := by
        have h := p.score_mirror (-(r : ℤ)) 0
        simpa using h
      simp_rw [hl, hr]
      ring
    rw [hm_sym, htrue]
  · simp only [ite_true]; exact htrue

/-- Exact attainment of `G_T` for every horizon `T = n + 1 ≥ 1` (capped law). -/
theorem bestResponse_expectedRegret (n : ℕ) (first : Bool := true) :
    expectedRegret (bestResponse n first) = (exactValue (n + 1) : ℝ) := by
  rw [expectedRegret_eq_meanScore, bestResponse_meanScore n first]
  rcases n with _ | n
  · norm_num [exactValue, envelope, position, boundary]
  rcases n with _ | n
  · norm_num [exactValue, envelope, position, boundary]
  · rw [envelope_frontier, envelope_root_two]
    simp only [exactValue, upperAfter, Nat.cast_zero, zero_add]
    push_cast
    ring

/-- Upper bound for every horizon `T = n + 1 ≥ 1` (including `T = 1, 2`). -/
theorem expectedRegret_le_exactValue {n : ℕ} (p : Plan (n + 1)) :
    expectedRegret p ≤ (exactValue (n + 1) : ℝ) := by
  rw [expectedRegret_eq_meanScore]
  have h := meanScore_le p
  have hq : (meanScore p : ℝ) ≤ (((envelope n 0 0 + envelope n 0 2 - 2) / 2 : ℚ) : ℝ) := by
    exact_mod_cast h
  rcases n with _ | n
  · have h0 : meanScore p ≤ 0 := by norm_num [envelope, position, boundary] at h; exact h
    have h0R : (meanScore p : ℝ) ≤ 0 := by exact_mod_cast h0
    norm_num [exactValue]; linarith
  rcases n with _ | n
  · norm_num [exactValue, envelope, position, boundary] at hq
    norm_num [exactValue]
    linarith
  · rw [envelope_frontier, envelope_root_two] at hq
    simp only [exactValue, upperAfter, Nat.cast_zero, zero_add] at hq ⊢
    push_cast at hq ⊢
    linarith

/-- Exact fixed-law minimax theorem for the capped bilateral-geometric law (L-46). -/
theorem isGreatest_expectedRegret (n : ℕ) :
    IsGreatest (Set.range (expectedRegret (n := n))) (exactValue (n + 1) : ℝ) :=
  ⟨⟨bestResponse n, bestResponse_expectedRegret n⟩,
    by rintro _ ⟨p, rfl⟩; exact expectedRegret_le_exactValue p⟩

/-! ### Infinite bilateral-geometric law and exact capped-law equivalence -/

/-- Exact infinite bilateral-geometric cell mass `w(-r) = w(1+r) = 2^(-r-2)` for `r ≥ 0`. -/
noncomputable def geomWeight (k : ℤ) : ℝ :=
  if k ≤ 0 then ((1 : ℝ) / 2) ^ (Int.toNat (-k) + 2)
  else ((1 : ℝ) / 2) ^ (Int.toNat (k - 1) + 2)

theorem geomWeight_nonneg (k : ℤ) : 0 ≤ geomWeight k := by
  unfold geomWeight; split_ifs <;> positivity

theorem geomWeight_neg_nat (r : ℕ) : geomWeight (-(r : ℤ)) = ((1 : ℝ) / 2) ^ (r + 2) := by
  have h : -(r : ℤ) ≤ 0 := by omega
  simp [geomWeight, h]

theorem geomWeight_pos_nat (r : ℕ) : geomWeight (1 + (r : ℤ)) = ((1 : ℝ) / 2) ^ (r + 2) := by
  have h : ¬ 1 + (r : ℤ) ≤ 0 := by omega
  simp [geomWeight, h]

/-- Bijection `ℕ ⊕ ℕ ≃ ℤ` splitting cells into left (`-r`) and right (`1 + r`) half-lines. -/
def intSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | .inl r => -(r : ℤ)
    | .inr r => 1 + (r : ℤ)
  invFun k := if k ≤ 0 then .inl (Int.toNat (-k)) else .inr (Int.toNat (k - 1))
  left_inv x := by
    cases x with
    | inl r => simp [show -(r : ℤ) ≤ 0 by omega]
    | inr r => simp [show ¬ 1 + (r : ℤ) ≤ 0 by omega]
  right_inv k := by
    by_cases h : k ≤ 0
    · simp [h]
    · simp [h]; omega

theorem hasSum_half_pow_succ : HasSum (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ (r + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left ((1 : ℝ) / 2)
  simpa [pow_succ', mul_assoc] using h

theorem tsum_half_pow_succ : ∑' r : ℕ, ((1 : ℝ) / 2) ^ (r + 1) = 1 :=
  hasSum_half_pow_succ.tsum_eq

theorem hasSum_half_pow_shift (m : ℕ) :
    HasSum (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ (r + m + 1)) (((1 : ℝ) / 2) ^ m) := by
  have h := hasSum_half_pow_succ.mul_right (((1 : ℝ) / 2) ^ m)
  convert h using 1
  · ext r; rw [pow_add, pow_add]; ring
  · ring

/-- The infinite geometric tail expectation equals `average cap` whenever `f` is constant
from `cap` onwards. -/
theorem hasSum_half_pow_mul_of_tail_const (cap : ℕ) (f : ℕ → ℝ)
    (htail : ∀ r : ℕ, cap ≤ r → f r = f cap) :
    HasSum (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ (r + 1) * f r) (average cap f) := by
  induction cap generalizing f with
  | zero =>
    have hfun : (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ (r + 1) * f r) =
        fun r ↦ ((1 : ℝ) / 2) ^ (r + 1) * f 0 := funext fun r ↦ by rw [htail r (Nat.zero_le r)]
    rw [hfun, average]
    simpa using hasSum_half_pow_succ.mul_right (f 0)
  | succ cap ih =>
    have htail' : ∀ r : ℕ, cap ≤ r → f (r + 1) = f (cap + 1) :=
      fun r hr ↦ htail (r + 1) (Nat.succ_le_succ hr)
    have hrest := (ih (fun r ↦ f (r + 1)) htail').mul_left ((1 : ℝ) / 2)
    have hsum : HasSum (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ ((r + 1) + 1) * f (r + 1))
        (average cap (fun r ↦ f (r + 1)) / 2) := by
      convert hrest using 1
      · ext r; rw [pow_succ']; ring
      · ring
    rw [average]
    have hadd : HasSum (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ (r + 1) * f r)
        (average cap (fun r ↦ f (r + 1)) / 2 + ((1 : ℝ) / 2) ^ (0 + 1) * f 0) :=
      (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hsum)
    convert hadd using 1
    norm_num
    ring

theorem hasSum_geomWeight : HasSum geomWeight 1 := by
  have hhalf : HasSum (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ (r + 2)) (1 / 2) := by
    convert hasSum_half_pow_shift 1 using 1
    norm_num
  have hL : HasSum ((geomWeight ∘ intSplitEquiv) ∘ Sum.inl) (1 / 2) := by
    convert hhalf using 1
    ext r
    simp [intSplitEquiv, geomWeight_neg_nat]
  have hR : HasSum ((geomWeight ∘ intSplitEquiv) ∘ Sum.inr) (1 / 2) := by
    convert hhalf using 1
    ext r
    simp [intSplitEquiv, geomWeight_pos_nat]
  have hsum : HasSum (geomWeight ∘ intSplitEquiv) (1 / 2 + 1 / 2) := HasSum.sum hL hR
  rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] at hsum
  exact (intSplitEquiv.hasSum_iff).mp hsum

theorem tsum_geomWeight : ∑' k : ℤ, geomWeight k = 1 := hasSum_geomWeight.tsum_eq

/-- The discrete probability measure on `ℤ ⊂ ℝ` with bilateral-geometric weights. -/
noncomputable def geomMeasure : Measure ℝ :=
  Measure.sum fun k : ℤ ↦ ENNReal.ofReal (geomWeight k) • Measure.dirac (k : ℝ)

instance : IsProbabilityMeasure geomMeasure := by
  constructor
  unfold geomMeasure
  rw [Measure.sum_apply_of_countable]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg geomWeight_nonneg hasSum_geomWeight.summable, tsum_geomWeight,
    ENNReal.ofReal_one]

/-- Every public plan of horizon `n` starting at `s` only queries thresholds in
`[s - (n - 1), s + (n - 1)]`, so depths beyond `n - 1` produce identical execution traces. -/
theorem Plan.run_left_tail_eq {n : ℕ} (p : Plan n) (s : ℤ) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≤ s - (n : ℤ) + 1) (hk₂ : k₂ ≤ s - (n : ℤ) + 1) :
    p.run k₁ s = p.run k₂ s := by
  induction p generalizing s with
  | done => rfl
  | @step m pred l r ihl _ =>
    have h1 : k₁ ≤ s := by omega
    have h2 : k₂ ≤ s := by omega
    have h1' : k₁ ≤ s + change pred - (m : ℤ) + 1 := by
      unfold change; split_ifs <;> omega
    have h2' : k₂ ≤ s + change pred - (m : ℤ) + 1 := by
      unfold change; split_ifs <;> omega
    simp only [Plan.run, Periodic.observeCell, h1, h2, decide_true, ite_true]
    rw [ihl (s + change pred) h1' h2']

theorem Plan.run_right_tail_eq {n : ℕ} (p : Plan n) (s : ℤ) {k₁ k₂ : ℤ}
    (hk₁ : s + (n : ℤ) ≤ k₁) (hk₂ : s + (n : ℤ) ≤ k₂) :
    p.run k₁ s = p.run k₂ s := by
  induction p generalizing s with
  | done => rfl
  | @step m pred l r _ ihr =>
    have h1 : ¬ k₁ ≤ s := by omega
    have h2 : ¬ k₂ ≤ s := by omega
    have h1' : s + change pred + (m : ℤ) ≤ k₁ := by
      unfold change; split_ifs <;> omega
    have h2' : s + change pred + (m : ℤ) ≤ k₂ := by
      unfold change; split_ifs <;> omega
    simp only [Plan.run, Periodic.observeCell, h1, h2, decide_false, Bool.false_eq_true, ite_false]
    rw [ihr (s + change pred) h1' h2']

theorem Plan.regret_left_tail_eq {n : ℕ} (p : Plan (n + 1)) {r : ℕ} (hr : n ≤ r) :
    pathRegret (-(r : ℝ)) 1 (Periodic.realLosses (p.run (-(r : ℤ)) 0)) =
      pathRegret (-(n : ℝ)) 1 (Periodic.realLosses (p.run (-(n : ℤ)) 0)) := by
  have hrun := p.run_left_tail_eq 0 (k₁ := -(r : ℤ)) (k₂ := -(n : ℤ)) (by omega) (by omega)
  have h1 := p.regret_eq_score (-(r : ℤ))
  have h2 := p.regret_eq_score (-(n : ℤ))
  have hs : p.score (-(r : ℤ)) 0 = p.score (-(n : ℤ)) 0 := by
    rw [p.score_eq_execution, p.score_eq_execution, hrun]
  push_cast at h1 h2
  rw [h1, h2, hs]

theorem Plan.regret_right_tail_eq {n : ℕ} (p : Plan (n + 1)) {r : ℕ} (hr : n ≤ r) :
    pathRegret (1 + (r : ℝ)) 1 (Periodic.realLosses (p.run (1 + (r : ℤ)) 0)) =
      pathRegret (1 + (n : ℝ)) 1 (Periodic.realLosses (p.run (1 + (n : ℤ)) 0)) := by
  have hrun := p.run_right_tail_eq 0 (k₁ := 1 + (r : ℤ)) (k₂ := 1 + (n : ℤ)) (by omega) (by omega)
  have h1 := p.regret_eq_score (1 + (r : ℤ))
  have h2 := p.regret_eq_score (1 + (n : ℤ))
  have hs : p.score (1 + (r : ℤ)) 0 = p.score (1 + (n : ℤ)) 0 := by
    rw [p.score_eq_execution, p.score_eq_execution, hrun]
  push_cast at h1 h2
  rw [h1, h2, hs]

/-- Expected actual regret under the infinite bilateral-geometric cell law. -/
noncomputable def infExpectedRegret {n : ℕ} (p : Plan (n + 1)) : ℝ :=
  ∑' k : ℤ, geomWeight k * pathRegret (k : ℝ) 1 (Periodic.realLosses (p.run k 0))

/-- Exact comparison equivalence between the infinite bilateral-geometric law and the
finite `2T`-atom capped law used in `GeometricBellman`. -/
theorem infExpectedRegret_eq_expectedRegret {n : ℕ} (p : Plan (n + 1)) :
    infExpectedRegret p = expectedRegret p := by
  let g : ℤ → ℝ := fun k ↦ geomWeight k * pathRegret (k : ℝ) 1 (Periodic.realLosses (p.run k 0))
  let fL : ℕ → ℝ := fun r ↦ pathRegret (-(r : ℝ)) 1 (Periodic.realLosses (p.run (-(r : ℤ)) 0))
  let fR : ℕ → ℝ := fun r ↦
    pathRegret (1 + (r : ℝ)) 1 (Periodic.realLosses (p.run (1 + (r : ℤ)) 0))
  have hL : HasSum (g ∘ intSplitEquiv ∘ Sum.inl) (average n fL / 2) := by
    have h := (hasSum_half_pow_mul_of_tail_const n fL
      (fun r hr ↦ p.regret_left_tail_eq hr)).mul_left ((1 : ℝ) / 2)
    convert h using 1
    · ext r
      dsimp only [Function.comp_apply, intSplitEquiv, Equiv.coe_fn_mk, g]
      rw [geomWeight_neg_nat, show (r + 2 : ℕ) = (r + 1) + 1 by omega, pow_succ']
      simp only [fL, Int.cast_neg, Int.cast_natCast, mul_assoc]
    · ring
  have hR : HasSum (g ∘ intSplitEquiv ∘ Sum.inr) (average n fR / 2) := by
    have h := (hasSum_half_pow_mul_of_tail_const n fR
      (fun r hr ↦ p.regret_right_tail_eq hr)).mul_left ((1 : ℝ) / 2)
    convert h using 1
    · ext r
      dsimp only [Function.comp_apply, intSplitEquiv, Equiv.coe_fn_mk, g]
      rw [geomWeight_pos_nat, show (r + 2 : ℕ) = (r + 1) + 1 by omega, pow_succ']
      simp only [fR, Int.cast_add, Int.cast_one, Int.cast_natCast, mul_assoc]
    · ring
  have hsum : HasSum (g ∘ intSplitEquiv) (average n fL / 2 + average n fR / 2) :=
    HasSum.sum hL hR
  have hZ : HasSum g ((average n fL + average n fR) / 2) := by
    have hsum' : HasSum (g ∘ intSplitEquiv) ((average n fL + average n fR) / 2) := by
      rwa [add_div]
    exact (intSplitEquiv.hasSum_iff).mp hsum'
  exact hZ.tsum_eq

/-- Exact fixed-law minimax value for the infinite bilateral-geometric cell law (L-46). -/
theorem isGreatest_infExpectedRegret (n : ℕ) :
    IsGreatest (Set.range (infExpectedRegret (n := n))) (exactValue (n + 1) : ℝ) := by
  have heq : Set.range (infExpectedRegret (n := n)) = Set.range (expectedRegret (n := n)) := by
    ext x; simp [infExpectedRegret_eq_expectedRegret]
  rw [heq]
  exact isGreatest_expectedRegret n

/-- Positive-rate rescaling invariance of the bilateral-geometric cell masses:
a centered Laplace CDF of scale `η / log 2` assigns mass `geomWeight k` to cell
`(η * (k - 1), η * k]`. -/
noncomputable def laplaceCDF (η x : ℝ) : ℝ :=
  if x ≤ 0 then ((1 : ℝ) / 2) * Real.exp (Real.log 2 * (x / η))
  else 1 - ((1 : ℝ) / 2) * Real.exp (-(Real.log 2 * (x / η)))

theorem laplaceCDF_int (η : ℝ) (hη : 0 < η) (s : ℤ) :
    laplaceCDF η (η * (s : ℝ)) =
      if s ≤ 0 then (2 : ℝ) ^ (s - 1) else 1 - (2 : ℝ) ^ (-s - 1) := by
  have hdiv : η * (s : ℝ) / η = (s : ℝ) := by field_simp
  have hexp (z : ℤ) : Real.exp (Real.log 2 * (z : ℝ)) = (2 : ℝ) ^ z := by
    rw [Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
  unfold laplaceCDF
  rw [hdiv]
  by_cases hs : s ≤ 0
  · have hxr : η * (s : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (by exact_mod_cast hs)
    simp only [hxr, hs, ite_true, hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  · have hxr : ¬ η * (s : ℝ) ≤ 0 := not_le.mpr (mul_pos hη (by exact_mod_cast (by omega : 0 < s)))
    simp only [hxr, hs, ite_false]
    have hn : -(Real.log 2 * (s : ℝ)) = Real.log 2 * ((-s : ℤ) : ℝ) := by push_cast; ring
    rw [hn, hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring

private theorem zpow_diff_eq_half_pow (r : ℕ) :
    (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) - (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) =
      ((1 : ℝ) / 2) ^ (r + 2) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_div, inv_pow,
    pow_succ (2 : ℝ) (r + 1)]
  field_simp; ring

theorem laplaceCDF_cell_mass (η : ℝ) (hη : 0 < η) (k : ℤ) :
    laplaceCDF η (η * (k : ℝ)) - laplaceCDF η (η * ((k - 1 : ℤ) : ℝ)) = geomWeight k := by
  rw [laplaceCDF_int η hη k, laplaceCDF_int η hη (k - 1)]
  by_cases hk : k ≤ 0
  · have hk1 : k - 1 ≤ 0 := by omega
    simp only [hk, hk1, ite_true, geomWeight]
    have hnat : k = -(Int.toNat (-k) : ℤ) := by omega
    set r := Int.toNat (-k)
    rw [hnat,
      show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by omega,
      show -((r + 1 : ℕ) : ℤ) - 1 = -((r + 2 : ℕ) : ℤ) by omega]
    exact zpow_diff_eq_half_pow r
  · simp only [hk, ite_false, geomWeight]
    by_cases hk1 : k = 1
    · subst hk1; norm_num
    · have hk1' : ¬ k - 1 ≤ 0 := by omega
      simp only [hk1', ite_false]
      have hnat : k = 1 + (Int.toNat (k - 1) : ℤ) := by omega
      set r := Int.toNat (k - 1)
      rw [hnat,
        show -(1 + (r : ℤ)) - 1 = -((r + 2 : ℕ) : ℤ) by omega,
        show -(1 + (r : ℤ) - 1) - 1 = -((r + 1 : ℕ) : ℤ) by omega]
      have heq : 1 - (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) - (1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) =
          (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) - (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) := by ring
      rw [heq]
      exact zpow_diff_eq_half_pow r

end OptimizationDynamics.ScalarPerturbation.Geometric
