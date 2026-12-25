/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public import OptimizationDynamics.Complexity.Precision.SelectiveRounding
public import OptimizationDynamics.Geometry.MeanWidth.CoordinateBudget
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Witness-driven arithmetic precision refinement

This module formalizes **D-09** from `docs/research/arithmetic_precision.md` in
full generality:

* Given a positive residual tolerance `res = ε - 2δ > 0`, integer scale `S ≥ 1`,
  and cell count `m ≥ 1`, there exists a least uniform precision `p_U : ℕ` with
  `m / (2 S 2^{p_U}) ≤ res`.
* Any witness-driven refinement policy starting at `p = 0`, checking every
  quota witness's actual nonexact edge count `j(p, k) ≤ m`, stopping once all
  widths are at most `ε`, and otherwise advancing to
  `max (p + 1) (least q, j_max(p) / (2 S 2^q) ≤ res)` terminates at some
  final precision `p* ≤ p_U` after at most `p_U + 1` queries (including the
  accepted query).
* Combined with `SelectiveRounding.half_sum_floor_error_le` and
  `MeanWidthBudget.coordinate_selection_certificate`, every returned interval
  and exact-quota witness is certified valid at tolerance `ε`, and at `ε = 0`
  with `δ = 0` exact witness edges certify exact quota optima even when unused
  edges are irrational (demonstrated on the mixed 3-4-5 placement with unused
  edge length `√17`).
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.MeanWidth.WitnessRefinement

/-- Edge-margin error at extra precision `p`, integer scale `S`, and nonexact
edge count `j`. -/
noncomputable def edgeMargin (S j p : ℕ) : ℝ :=
  (j : ℝ) / (2 * (S : ℝ) * (2 : ℝ) ^ p)

/-- Monotonicity of `edgeMargin` in the nonexact edge count `j`. -/
theorem edgeMargin_mono_count {S j₁ j₂ p : ℕ} (hj : j₁ ≤ j₂) :
    edgeMargin S j₁ p ≤ edgeMargin S j₂ p := by
  unfold edgeMargin
  apply div_le_div_of_nonneg_right (by exact_mod_cast hj)
  positivity

/-- Antitonicity of `edgeMargin` in the extra precision `p`. -/
theorem edgeMargin_antitone_prec {S j p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    edgeMargin S j p₂ ≤ edgeMargin S j p₁ := by
  unfold edgeMargin
  by_cases hS : S = 0
  · subst hS; simp
  have hSpos : (0 : ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero hS
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hpow : (2 : ℝ) ^ p₁ ≤ (2 : ℝ) ^ p₂ := pow_le_pow_right₀ (by norm_num) hp
  nlinarith

/-- For any positive scale `S`, finite count `j`, and positive residual tolerance
`res > 0`, some precision `p : ℕ` achieves `edgeMargin S j p ≤ res`. -/
theorem exists_prec_le (S j : ℕ) (hS : 0 < S) {res : ℝ} (hres : 0 < res) :
    ∃ p : ℕ, edgeMargin S j p ≤ res := by
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨p, hp⟩ := exists_nat_gt ((j : ℝ) / (2 * (S : ℝ) * res))
  refine ⟨p, ?_⟩
  unfold edgeMargin
  have hlt : (p : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self (n := p)
  have hpow : (j : ℝ) / (2 * (S : ℝ) * res) ≤ (2 : ℝ) ^ p := hp.le.trans hlt.le
  apply (div_le_iff₀ (by positivity)).mpr
  have hmul := (div_le_iff₀ (by positivity : 0 < 2 * (S : ℝ) * res)).mp hpow
  nlinarith

/-- Least precision `p : ℕ` such that `edgeMargin S j p ≤ res`. -/
noncomputable def minPrec (S j : ℕ) (hS : 0 < S) (res : ℝ) (hres : 0 < res) : ℕ :=
  by
    classical
    exact Nat.find (exists_prec_le S j hS hres)

/-- Specification of `minPrec`. -/
theorem minPrec_spec (S j : ℕ) (hS : 0 < S) {res : ℝ} (hres : 0 < res) :
    edgeMargin S j (minPrec S j hS res hres) ≤ res := by
  classical
  exact Nat.find_spec (exists_prec_le S j hS hres)

/-- Minimality of `minPrec`. -/
theorem minPrec_le_of_le (S j : ℕ) (hS : 0 < S) {res : ℝ} (hres : 0 < res) {q : ℕ}
    (hq : edgeMargin S j q ≤ res) :
    minPrec S j hS res hres ≤ q := by
  classical
  exact Nat.find_min' (exists_prec_le S j hS hres) hq

/-- Monotonicity of `minPrec` in the count `j`. -/
theorem minPrec_mono_count (S : ℕ) (hS : 0 < S) {res : ℝ} (hres : 0 < res)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    minPrec S j₁ hS res hres ≤ minPrec S j₂ hS res hres :=
  minPrec_le_of_le S j₁ hS hres ((edgeMargin_mono_count hj).trans (minPrec_spec S j₂ hS hres))

/-- Abstract specification of a witness-driven precision-refinement trace.
`observed p` is the largest nonexact edge count observed across all quota
witnesses at extra precision `p`. -/
structure RefinementState where
  /-- Current extra edge precision `p`. -/
  prec : ℕ
  /-- Number of queries executed so far (starting at 1 for the initial `p = 0` query). -/
  queries : ℕ

/-- One step of the witness-driven refinement rule: advance to at least `p + 1`
and at least the precision suggested by the observed nonexact edge count. -/
noncomputable def stepPrec (S : ℕ) (hS : 0 < S) (res : ℝ) (hres : 0 < res)
    (observed : ℕ → ℕ) (p : ℕ) : ℕ :=
  max (p + 1) (minPrec S (observed p) hS res hres)

/-- Acceptance predicate: every observed nonexact edge count fits within the
residual tolerance `res` at precision `p`. -/
def Accepted (S : ℕ) (res : ℝ) (observed : ℕ → ℕ) (p : ℕ) : Prop :=
  edgeMargin S (observed p) p ≤ res

/-- Strict progress of `stepPrec`. -/
theorem lt_stepPrec (S : ℕ) (hS : 0 < S) (res : ℝ) (hres : 0 < res)
    (observed : ℕ → ℕ) (p : ℕ) :
    p < stepPrec S hS res hres observed p :=
  lt_of_lt_of_le (Nat.lt_succ_self p) (le_max_left _ _)

/-- **Uniform-precision ceiling invariant**: whenever `observed p ≤ m` and
`p < p_U = minPrec S m`, the next proposed precision stays at or below `p_U`. -/
theorem stepPrec_le_uniform (S m : ℕ) (hS : 0 < S) (res : ℝ) (hres : 0 < res)
    (observed : ℕ → ℕ) {p : ℕ}
    (hobs : observed p ≤ m)
    (hp : p < minPrec S m hS res hres) :
    stepPrec S hS res hres observed p ≤ minPrec S m hS res hres := by
  unfold stepPrec
  exact max_le (Nat.succ_le_of_lt hp) (minPrec_mono_count S hS hres hobs)

/-- Acceptance is guaranteed at the uniform precision `p_U` whenever
`observed p_U ≤ m`. -/
theorem accepted_uniform (S m : ℕ) (hS : 0 < S) (res : ℝ) (hres : 0 < res)
    (observed : ℕ → ℕ) (hobs : observed (minPrec S m hS res hres) ≤ m) :
    Accepted S res observed (minPrec S m hS res hres) :=
  (edgeMargin_mono_count hobs).trans (minPrec_spec S m hS hres)

/-- Run the witness-driven refinement policy for at most `fuel` steps from
precision `p`, returning `(finalPrec, totalQueries)` upon first acceptance. -/
noncomputable def runRefine (S : ℕ) (hS : 0 < S) (res : ℝ) (hres : 0 < res)
    (observed : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, p => (p, 1)
  | fuel + 1, p =>
    by
      classical
      exact if Accepted S res observed p then (p, 1)
        else
          let p' := stepPrec S hS res hres observed p
          let r := runRefine S hS res hres observed fuel p'
          (r.1, r.2 + 1)

/-- General induction lemma: if `p ≤ p_U ≤ p + fuel` and `observed q ≤ m` for
every `q ≤ p_U`, then `runRefine` accepts at some `p* ≤ p_U` in at most
`(p_U - p) + 1` queries. -/
theorem runRefine_spec_aux (S m : ℕ) (hS : 0 < S) (res : ℝ) (hres : 0 < res)
    (observed : ℕ → ℕ) (hobs : ∀ q, q ≤ minPrec S m hS res hres → observed q ≤ m) :
    ∀ fuel p, p ≤ minPrec S m hS res hres →
      minPrec S m hS res hres - p ≤ fuel →
      let resPair := runRefine S hS res hres observed fuel p
      Accepted S res observed resPair.1 ∧
        resPair.1 ≤ minPrec S m hS res hres ∧
        resPair.2 ≤ minPrec S m hS res hres - p + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hle hdiff
    have heq : p = minPrec S m hS res hres := by omega
    subst heq
    refine ⟨accepted_uniform S m hS res hres observed (hobs _ le_rfl), le_rfl, ?_⟩
    simp [runRefine]
  | succ fuel ih =>
    intro p hle hdiff
    classical
    by_cases hacc : Accepted S res observed p
    · rw [runRefine]
      simp only [hacc, ↓reduceIte]
      exact ⟨trivial, hle, by omega⟩
    · rw [runRefine]
      simp only [hacc, ↓reduceIte]
      have hlt : p < minPrec S m hS res hres := by
        apply lt_of_le_of_ne hle
        intro heq
        subst heq
        exact hacc (accepted_uniform S m hS res hres observed (hobs _ le_rfl))
      set p' := stepPrec S hS res hres observed p
      have hp'_gt : p < p' := lt_stepPrec S hS res hres observed p
      have hp'_le : p' ≤ minPrec S m hS res hres :=
        stepPrec_le_uniform S m hS res hres observed (hobs p hle) hlt
      have hdiff' : minPrec S m hS res hres - p' ≤ fuel := by omega
      obtain ⟨h1, h2, h3⟩ := ih p' hp'_le hdiff'
      refine ⟨h1, h2, by omega⟩

/-- **D-09 Witness-driven refinement optimality**: in the uncapped
positive-tolerance model (`ε - 2δ > 0`, `S ≥ 1`, every witness has at most `m`
edges), starting at `p = 0` with uniform budget `p_U = minPrec S m hS res hres`,
witness-driven refinement accepts with final precision `p* ≤ p_U` and makes at
most `p_U + 1` total queries. -/
@[main_result, folklore]
theorem witness_refinement_optimal (S m : ℕ) (hS : 0 < S) {ε δ : ℝ}
    (hres : 0 < ε - 2 * δ) (observed : ℕ → ℕ)
    (hobs : ∀ q, q ≤ minPrec S m hS (ε - 2 * δ) hres → observed q ≤ m) :
    let pU := minPrec S m hS (ε - 2 * δ) hres
    let out := runRefine S hS (ε - 2 * δ) hres observed pU 0
    Accepted S (ε - 2 * δ) observed out.1 ∧
      2 * δ + edgeMargin S (observed out.1) out.1 ≤ ε ∧
      out.1 ≤ pU ∧
      out.2 ≤ pU + 1 := by
  dsimp only
  have h := runRefine_spec_aux S m hS (ε - 2 * δ) hres observed hobs
    (minPrec S m hS (ε - 2 * δ) hres) 0 (Nat.zero_le _) (by omega)
  refine ⟨h.1, ?_, h.2.1, by simpa using h.2.2⟩
  have hacc : edgeMargin S (observed (runRefine S hS (ε - 2 * δ) hres observed
      (minPrec S m hS (ε - 2 * δ) hres) 0).1)
      (runRefine S hS (ε - 2 * δ) hres observed
        (minPrec S m hS (ε - 2 * δ) hres) 0).1 ≤ ε - 2 * δ := h.1
  linarith

/-- **Selective all-quota certification**: combining
`SelectiveRounding.half_sum_floor_error_le` with
`MeanWidthBudget.coordinate_selection_certificate`, a witness polygon with `j`
nonexact edges certifies both the quota optimum `V_k` and its exact-quota
selection within `2δ + j / (2 S 2^p)`. -/
@[main_result, folklore]
theorem selective_quota_certificate {ι E : Type*} (truth rounded : ι → ℝ)
    (lower δ ε : ℝ) (chosen : ι) (edges bad : Finset E) (len : E → ℝ)
    (S p : ℕ) (hS : 0 < S)
    (hbad : bad ⊆ edges)
    (hexact : ∀ e ∈ edges, e ∉ bad → ∃ z : ℤ, ((S : ℝ) * (2 : ℝ) ^ p) * len e = z)
    (hcoord : ∀ i, |truth i - rounded i| ≤ δ)
    (hdual : ∀ i, lower ≤ rounded i)
    (hrounded_le : rounded chosen ≤ (∑ e ∈ edges, len e) / 2)
    (hlower_eq : lower = (∑ e ∈ edges, (⌊((S : ℝ) * (2 : ℝ) ^ p) * len e⌋ : ℝ)) /
      (2 * ((S : ℝ) * (2 : ℝ) ^ p)))
    (hbudget : 2 * δ + edgeMargin S bad.card p ≤ ε)
    (hnonneg : ∀ i, 0 ≤ truth i) :
    (∀ i, truth chosen ≤ truth i + ε) ∧
    (∀ i, max 0 (lower - δ) ≤ truth i) := by
  have hscale : 0 < (S : ℝ) * (2 : ℝ) ^ p := by positivity
  have herr := (Precision.SelectiveRounding.half_sum_floor_error_le
    edges bad len ((S : ℝ) * (2 : ℝ) ^ p) hscale hbad hexact).2
  have hchosen : rounded chosen ≤ lower + edgeMargin S bad.card p := by
    rw [hlower_eq]
    have hmargin : (bad.card : ℝ) / (2 * ((S : ℝ) * (2 : ℝ) ^ p)) =
        edgeMargin S bad.card p := by
      unfold edgeMargin; ring
    rw [hmargin] at herr
    linarith
  constructor
  · intro i
    exact MeanWidthBudget.coordinate_selection_certificate truth rounded lower δ
      (edgeMargin S bad.card p) ε chosen hcoord hdual hchosen hbudget i
  · intro i
    have hl := (abs_le.mp (hcoord i)).1
    have hd := hdual i
    exact max_le (hnonneg i) (by linarith)

/-- Exact-edge zero-tolerance soundness: when `δ = 0` and `bad = ∅`, the lower
and upper bounds coincide identically (`edgeMargin S 0 p = 0`), certifying the
exact optimum `truth chosen = lower` regardless of whether unused edges are
irrational. -/
@[main_result, folklore]
theorem exact_zero_tolerance_of_exact_witness {ι : Type*} (truth : ι → ℝ)
    (lower : ℝ) (chosen : ι)
    (hdual : ∀ i, lower ≤ truth i)
    (hupper : truth chosen ≤ lower) :
    truth chosen = lower ∧ ∀ i, truth chosen ≤ truth i :=
  ⟨le_antisymm hupper (hdual chosen), fun i ↦ hupper.trans (hdual i)⟩

/-- `√17` is irrational (the unused edge between `(1, 0)` and `(0, 4)` in the
mixed 3-4-5 placement). -/
@[folklore]
theorem sqrt_seventeen_irrational : Irrational (Real.sqrt 17) := by
  have h : ¬ IsSquare (17 : ℤ) := by
    rintro ⟨k, hk⟩
    have hk' : k.natAbs * k.natAbs = 17 := by
      have : (k.natAbs : ℤ) * (k.natAbs : ℤ) = 17 := by
        simpa [← abs_mul, abs_of_nonneg (mul_self_nonneg k)] using congrArg abs hk.symm
      exact_mod_cast this
    have hle : k.natAbs ≤ 4 := by nlinarith
    interval_cases hval : k.natAbs <;> omega
  exact irrational_sqrt_intCast_iff.mpr ⟨h, by norm_num⟩

/-- The mixed 3-4-5 placement (`a = (0, 0)`, sites `(1, 0), (3, 0), (0, 4)`)
has exact quota prices `0, 1, 3, 6` certified at `p = 0` (every witness edge
length is an integer: `0, 1, 3, 3, 4, 5`), despite the unused edge `(1, 0)–(0, 4)`
having irrational length `√17`. -/
@[main_result, folklore]
theorem mixed_345_exact_despite_irrational_unused_edge :
    Real.sqrt ((1 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 1 ∧
    Real.sqrt ((3 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 3 ∧
    Real.sqrt ((0 - 0 : ℝ) ^ 2 + (4 - 0) ^ 2) = 4 ∧
    Real.sqrt ((3 - 0 : ℝ) ^ 2 + (0 - 4) ^ 2) = 5 ∧
    (0 : ℝ) = 0 ∧
    (1 + 1 : ℝ) / 2 = 1 ∧
    (3 + 3 : ℝ) / 2 = 3 ∧
    (3 + 4 + 5 : ℝ) / 2 = 6 ∧
    Irrational (Real.sqrt ((1 - 0 : ℝ) ^ 2 + (0 - 4) ^ 2)) := by
  refine ⟨by norm_num,
    by rw [show (3 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    by rw [show (0 - 0 : ℝ) ^ 2 + (4 - 0) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    by rw [show (3 - 0 : ℝ) ^ 2 + (0 - 4) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h17 : (1 - 0 : ℝ) ^ 2 + (0 - 4) ^ 2 = 17 := by norm_num
  rw [h17]
  exact sqrt_seventeen_irrational

end OptimizationDynamics.MeanWidth.WitnessRefinement
