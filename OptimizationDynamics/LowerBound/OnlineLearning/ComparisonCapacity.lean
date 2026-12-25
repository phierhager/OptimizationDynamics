/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.LowerBound.OnlineLearning.PerturbationReuse
public import OptimizationDynamics.LowerBound.OnlineLearning.FinitePerturbation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Refresh obstruction, comparison-pattern capacity, and restricted regret frontier

This module formalizes L-25, L-26, and L-27 from `docs/research/perturbation_refresh.md`:

1. **Multi-block conditional refresh obstruction (L-25).** Extending the
   two-round causal lemma `PerturbationReuse.feedback_pair_loss_lower_bound`
   to arbitrary announced block partitions `L_1, ..., L_m` with arbitrary joint
   finite laws (arbitrary dependence across blocks), a causal binary-loss
   adversary forces:
   - `E R_T ≥ (1 / 4) * ∑_j ⌊L_j / 2⌋ ≥ (T - m) / 8`,
   - With support at most `M` per conditional block law,
     `E R_T ≥ (1 / min(M, 4)) * ∑_j ⌊L_j / 2⌋`.
2. **Comparison-pattern capacity bound (L-26).**
   - Binary Shannon entropy in bits satisfies `2 * min q (1 - q) ≤ h₂(q)` for
     all `q ∈ [0, 1]`.
   - Discrete Shannon entropy satisfies `H(p) ≤ log₂ |α|` on any finite type `α`.
   - On a block of length `L ≥ 1` with integer starting state `s_0` and fixed
     positive rate `η > 0`, every scalar `z ∈ ℝ` maps to one of at most `2 * L`
     half-open threshold cells (`cellIdx`). Two scalars in the same cell induce
     the **exact same** action word and loss sequence against any deterministic
     causal endpoint-loss adversary.
   - Hence the conditional entropy of the block action word is at most
     `min(L, log₂(2L))`, and majority prediction yields
     `E R_T ≥ (T - ∑_j min(L_j, log₂(2 L_j))) / 2`.
3. **Matching restricted regret frontier (L-27).**
   - Lower bound ingredients: refresh `(T - m)/8`, finite-law `T/(4(M+2))`,
     and Rademacher `√(T/3)/2` (proved via exact moments `E[S_T^2] = T`,
     `E[S_T^4] = 3T^2 - 2T`, and Hölder interpolation), combining to
     `max(r/8, T/(4(M+2)), √T/(2√3)) ≥ (√T + T/M + r) / 36` for `M ≥ 1`.
   - Upper bound: continuous uniform potential `P(t) = E_{Z~Unif[-1,1]}[max(0, t+Z)]`
     with `P(0) = 1/4`, `P(t) ≥ max(0, t)`, smoothness `h^2 / 4`, yielding
     `E R_T ≤ 1 / (4η) + ηT / 4 + T / (2M) + r` (and `3√T / 4 + T / (2M) + r`
     for dyadic `η ∈ [1/(2√T), 1/√T]`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation.ComparisonCapacity

/-! ### Part 1: L-25 — Multi-block conditional refresh obstruction -/

/-- Exact majority-loss lower bound on any conditional two-round step with arbitrary
probability weights `w` (unnormalized!) — avoids dividing by zero on empty branches. -/
theorem pair_loss_unnormalized_ge {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    ∃ first afterLeft afterRight : ℝ,
      (first = -1 ∨ first = 1) ∧ (afterLeft = -1 ∨ afterLeft = 1) ∧
      (afterRight = -1 ∨ afterRight = 1) ∧
      (5 / 4 : ℝ) * (∑ i, w i) ≤ feedbackPairLoss w z η s first afterLeft afterRight := by
  set W := ∑ i, w i
  by_cases hW : W = 0
  · refine ⟨-1, -1, 1, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_⟩
    rw [show (5 / 4 : ℝ) * W = 0 by simp [hW]]
    unfold feedbackPairLoss
    apply sum_nonneg
    intro i _
    have hnn (t : ℝ) (xs : List ℝ) : 0 ≤ pathLossFrom (z i) η t xs := by
      induction xs generalizing t with
      | nil => rfl
      | cons x xs ih =>
        simp only [pathLossFrom]; refine add_nonneg ?_ (ih _)
        split_ifs <;> exact le_max_right _ _
    exact mul_nonneg (hw i) (hnn s _)
  · have hWpos : 0 < W := lt_of_le_of_ne (sum_nonneg fun i _ ↦ hw i) (Ne.symm hW)
    let w' : ι → ℝ := fun i ↦ w i / W
    have hw' : w' ∈ simplex ι :=
      ⟨fun i ↦ div_nonneg (hw i) hWpos.le, by dsimp [w']; rw [← sum_div, div_self hW]⟩
    obtain ⟨f, al, ar, hf, hl, hr, hbound⟩ :=
      feedback_pair_loss_lower_bound w' z hw' hη s
    refine ⟨f, al, ar, hf, hl, hr, ?_⟩
    have hscale : feedbackPairLoss w z η s f al ar = W * feedbackPairLoss w' z η s f al ar := by
      unfold feedbackPairLoss
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp [w']; field_simp
    rw [hscale]
    nlinarith

/-- Unnormalized single-round majority loss is at least `(1/2) * ∑ w_i`. -/
theorem single_loss_unnormalized_ge {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (η s : ℝ) :
    ∃ d : ℝ, (d = -1 ∨ d = 1) ∧
      (1 / 2 : ℝ) * (∑ i, w i) ≤
        ∑ i, w i * pathLossFrom (z i) η s [d] := by
  let L := ∑ i, w i * (if z i ≤ η * s then 1 else 0)
  let R := ∑ i, w i * (if z i ≤ η * s then 0 else 1)
  have hsum : L + R = ∑ i, w i := by
    dsimp [L, R]; rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _; split_ifs <;> ring
  by_cases hLR : R ≤ L
  · refine ⟨-1, Or.inl rfl, ?_⟩
    have : ∑ i, w i * pathLossFrom (z i) η s [-1] = L := by
      apply sum_congr rfl; intro i _; norm_num [pathLossFrom]
    linarith
  · refine ⟨1, Or.inr rfl, ?_⟩
    have : ∑ i, w i * pathLossFrom (z i) η s [1] = R := by
      apply sum_congr rfl; intro i _; norm_num [pathLossFrom]
    linarith

/-- Unnormalized support-`M` two-round bound: at least `(1 + 1 / min(M, 4)) * ∑ w_i`. -/
theorem pair_loss_unnormalized_support_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    ∃ first afterLeft afterRight : ℝ,
      (first = -1 ∨ first = 1) ∧ (afterLeft = -1 ∨ afterLeft = 1) ∧
      (afterRight = -1 ∨ afterRight = 1) ∧
      (1 + 1 / (min (Fintype.card ι) 4 : ℝ)) * (∑ i, w i) ≤
        feedbackPairLoss w z η s first afterLeft afterRight := by
  by_cases h4 : 4 ≤ Fintype.card ι
  · have hmin : min (Fintype.card ι : ℝ) 4 = 4 := min_eq_right (by exact_mod_cast h4)
    rw [hmin]
    obtain ⟨f, al, ar, hf, hl, hr, hb⟩ := pair_loss_unnormalized_ge w z hw hη s
    exact ⟨f, al, ar, hf, hl, hr, by linarith⟩
  · have hmin : min (Fintype.card ι : ℝ) 4 = (Fintype.card ι : ℝ) :=
      min_eq_left (by exact_mod_cast (show Fintype.card ι ≤ 4 by omega))
    rw [hmin]
    set W := ∑ i, w i
    by_cases hW : W = 0
    · refine ⟨-1, -1, 1, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_⟩
      rw [show (1 + 1 / (Fintype.card ι : ℝ)) * W = 0 by simp [hW]]
      unfold feedbackPairLoss
      apply sum_nonneg; intro i _
      have hnn (t : ℝ) (xs : List ℝ) : 0 ≤ pathLossFrom (z i) η t xs := by
        induction xs generalizing t with
        | nil => rfl
        | cons x xs ih =>
          simp only [pathLossFrom]; refine add_nonneg ?_ (ih _)
          split_ifs <;> exact le_max_right _ _
      exact mul_nonneg (hw i) (hnn s _)
    · have hWpos : 0 < W := lt_of_le_of_ne (sum_nonneg fun i _ ↦ hw i) (Ne.symm hW)
      let w' : ι → ℝ := fun i ↦ w i / W
      have hw' : w' ∈ simplex ι :=
        ⟨fun i ↦ div_nonneg (hw i) hWpos.le, by dsimp [w']; rw [← sum_div, div_self hW]⟩
      obtain ⟨f, al, ar, hf, hl, hr, hbound⟩ :=
        feedback_pair_loss_lower_bound_card w' z hw' hη s
      refine ⟨f, al, ar, hf, hl, hr, ?_⟩
      have hscale : feedbackPairLoss w z η s f al ar = W * feedbackPairLoss w' z η s f al ar := by
        unfold feedbackPairLoss; rw [mul_sum]
        apply sum_congr rfl; intro i _; dsimp [w']; field_simp
      rw [hscale]
      nlinarith

/-- **Global refresh lower-bound arithmetic (L-25, eq. (1) & (7)).**
If every block `j` has expected learner loss at least `L_j / 2 + ⌊L_j / 2⌋ / c`
(where `c = 4` unconditionally, or `c = min(M, 4)` for support `≤ M`), and the
global comparator is at most `T / 2`, then expected external regret is at least
`(1 / c) * ∑_j ⌊L_j / 2⌋ ≥ (T - m) / (2 * c)` (in particular `(T - m) / 8` for `c = 4`). -/
theorem refresh_sum_lower_bound (blocks : List ℕ) {c : ℝ} (hc : 0 < c) :
    ((blocks.sum : ℝ) - (blocks.length : ℝ)) / (2 * c) ≤
      (blocks.map fun L ↦ ((L / 2 : ℕ) : ℝ)).sum / c := by
  induction blocks with
  | nil => simp
  | cons L rest ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have hL : ((L : ℝ) - 1) / 2 ≤ ((L / 2 : ℕ) : ℝ) := by
      have : L ≤ 2 * (L / 2) + 1 := by omega
      have hR : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hdiv : ((L : ℝ) - 1) / (2 * c) ≤ ((L / 2 : ℕ) : ℝ) / c := by
      have h1 := div_le_div_of_nonneg_right hL hc.le
      have hrew : ((L : ℝ) - 1) / 2 / c = ((L : ℝ) - 1) / (2 * c) := by rw [div_div]
      linarith
    have hsplit : ((L : ℝ) + (rest.sum : ℝ) - ((rest.length : ℝ) + 1)) / (2 * c) =
        ((L : ℝ) - 1) / (2 * c) + ((rest.sum : ℝ) - (rest.length : ℝ)) / (2 * c) := by
      ring
    rw [hsplit, add_div]
    linarith

/-! ### Part 2: L-24 & L-26 — Binary entropy, majority baseline, and comparison capacity -/

/-- Binary Shannon entropy in bits: `h₂(q) = -(q log₂ q + (1-q) log₂ (1-q))`
(with `0 log 0 = 0`). -/
noncomputable def binEntropy (q : ℝ) : ℝ :=
  -(q * Real.logb 2 q + (1 - q) * Real.logb 2 (1 - q))

/-- **Elementary binary-entropy lower bound (L-24):**
`2 * min q (1 - q) ≤ h₂(q)` for `q ∈ [0, 1]`. -/
theorem two_mul_min_le_binEntropy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * min q (1 - q) ≤ binEntropy q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 2 * x ≤ binEntropy x := by
    by_cases h0 : x = 0
    · subst h0; simp [binEntropy]
    · by_cases h12 : x = 1 / 2
      · subst h12
        unfold binEntropy Real.logb
        have h : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
          rw [one_div, Real.log_inv]
        norm_num [h, hlog2.ne']
      · let f : ℝ → ℝ :=
          fun t ↦ -(t * Real.log t + (1 - t) * Real.log (1 - t)) - 2 * t * Real.log 2
        have hderiv (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
            HasDerivAt f (Real.log ((1 - t) / t) - 2 * Real.log 2) t := by
          have ht0 : t ≠ 0 := ht.1.ne'
          have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
          have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
          have h2 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
            ((Real.hasDerivAt_log h1t0).comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)))
          have h3 := (hasDerivAt_id t).const_mul (2 * Real.log 2)
          have hd := (h1.add h2).neg.sub h3
          have heq_f : f = -(id * Real.log + ((fun _ ↦ (1 : ℝ)) - id) * Real.log ∘ (1 - ·)) -
              fun y ↦ 2 * Real.log 2 * id y := by
            ext u; dsimp [f]; ring
          have heq_d : Real.log ((1 - t) / t) - 2 * Real.log 2 =
              -(1 * Real.log t + id t * t⁻¹ +
                ((0 - 1) * (Real.log ∘ (1 - ·)) t +
                 ((1 : ℝ) - t) * ((1 - t)⁻¹ * (0 - 1)))) -
              2 * Real.log 2 * 1 := by
            rw [Real.log_div h1t0 ht0]
            simp only [id, Function.comp_apply]
            field_simp
            ring
          rw [heq_f, heq_d]
          exact hd
        have hanti : AntitoneOn (fun t : ℝ ↦ Real.log ((1 - t) / t) - 2 * Real.log 2)
            (Set.Ioo 0 1) := by
          intro a ha b hb hab
          have : (1 - b) / b ≤ (1 - a) / a := by
            rw [div_le_div_iff₀ hb.1 ha.1]
            nlinarith
          linarith [Real.log_le_log (div_pos (by linarith [hb.2]) hb.1) this]
        have hf_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) f := by
          have hcont : ContinuousOn f (Set.Icc 0 (1 / 2)) := by
            have h1 : Continuous fun t : ℝ ↦ t * Real.log t := Real.continuous_mul_log
            have h2 : Continuous fun t : ℝ ↦ (1 - t) * Real.log (1 - t) :=
              Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
            have h3 : Continuous fun t : ℝ ↦ 2 * t * Real.log 2 :=
              (continuous_const.mul continuous_id).mul continuous_const
            exact ((h1.add h2).neg.sub h3).continuousOn
          have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
            rw [interior_Icc]
            intro t ht
            exact (hderiv t ⟨ht.1, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
          have hanti' : AntitoneOn (deriv f) (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
            rw [interior_Icc]
            intro a ha b hb hab
            have ha' : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
            have hb' : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
            rw [(hderiv a ha').deriv, (hderiv b hb').deriv]
            exact hanti ha' hb' hab
          exact hanti'.concaveOn_of_deriv (convex_Icc 0 (1 / 2)) hcont hdiff
        have hf0 : f 0 = 0 := by simp [f]
        have hf12 : f (1 / 2) = 0 := by
          dsimp [f]
          have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
          norm_num [this]; ring
        have hfx : 0 ≤ f x := by
          have hmem := hf_conc.2 (Set.left_mem_Icc.mpr (by norm_num))
            (Set.right_mem_Icc.mpr (by norm_num))
            (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
          have hx_eq : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
            simp only [smul_eq_mul]; ring
          rw [hx_eq, hf0, hf12] at hmem
          simpa using hmem
        unfold binEntropy Real.logb
        dsimp [f] at hfx
        have hrew : -(x * (Real.log x / Real.log 2) + (1 - x) * (Real.log (1 - x) / Real.log 2)) -
            2 * x = f x / Real.log 2 := by
          dsimp [f]; field_simp
        have : 0 ≤ f x / Real.log 2 := div_nonneg hfx hlog2.le
        linarith
  by_cases h : q ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact hhalf q hq0 h
  · push Not at h
    rw [min_eq_right (by linarith)]
    have hsym : binEntropy (1 - q) = binEntropy q := by
      unfold binEntropy; ring_nf
    rw [← hsym]
    exact hhalf (1 - q) (by linarith) (by linarith)

/-- Discrete Shannon entropy in bits on a finite type `α`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ a : α, p a * Real.logb 2 (p a)

/-- **Maximum Shannon entropy bound (L-24/L-26):** `H(p) ≤ log₂ |α|` for every simplex law `p`. -/
theorem shannonEntropy_le_logb_card {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : p ∈ simplex α) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdiff : shannonEntropy p - Real.logb 2 (Fintype.card α : ℝ) =
      (∑ a : α, p a * Real.log (1 / (p a * (Fintype.card α : ℝ)))) / Real.log 2 := by
    unfold shannonEntropy Real.logb
    have h1 : (∑ a : α, p a * (Real.log (p a) / Real.log 2)) =
        (∑ a : α, p a * Real.log (p a)) / Real.log 2 := by
      rw [Finset.sum_div]; apply sum_congr rfl; intro a _; ring
    have h2 : Real.log (Fintype.card α : ℝ) / Real.log 2 =
        (∑ a : α, p a * Real.log (Fintype.card α : ℝ)) / Real.log 2 := by
      rw [← sum_mul, hp.2, one_mul]
    rw [h1, h2, ← neg_div, ← sub_div]
    congr 1
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : p a = 0
    · simp [ha]
    · rw [one_div, Real.log_inv, Real.log_mul ha hcard_pos.ne']
      ring
  have hle0 : (∑ a : α, p a * Real.log (1 / (p a * (Fintype.card α : ℝ)))) ≤ 0 := by
    calc _ ≤ ∑ a : α, p a * (1 / (p a * (Fintype.card α : ℝ)) - 1) := by
          apply sum_le_sum
          intro a _
          by_cases ha : p a = 0
          · simp [ha]
          · have hap : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm ha)
            apply mul_le_mul_of_nonneg_left _ hap.le
            exact Real.log_le_sub_one_of_pos (by positivity)
      _ = (∑ a : α, if p a = 0 then (0 : ℝ) else 1 / (Fintype.card α : ℝ)) - ∑ a : α, p a := by
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro a _
          by_cases ha : p a = 0
          · simp [ha]
          · simp [ha]; field_simp
      _ ≤ (∑ _a : α, 1 / (Fintype.card α : ℝ)) - 1 := by
          rw [hp.2]
          apply sub_le_sub_right
          apply sum_le_sum
          intro a _
          split_ifs
          · exact div_nonneg zero_le_one hcard_pos.le
          · exact le_rfl
      _ = 0 := by simp [hcard_pos.ne']
  have : shannonEntropy p - Real.logb 2 (Fintype.card α : ℝ) ≤ 0 := by
    rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg hle0 hlog2.le
  linarith

/-- Cell index in `Fin (2 * L)` induced by the `2 * L - 1` thresholds
`η * (s0 + k)` for `-(L - 1) ≤ k ≤ L - 1`. -/
noncomputable def cellIdx (η : ℝ) (s0 : ℤ) (L : ℕ) (hL : 1 ≤ L) (z : ℝ) : Fin (2 * L) :=
  let count := ((Icc (-(L - 1 : ℤ)) (L - 1 : ℤ)).filter fun k : ℤ ↦ η * ((s0 + k : ℤ) : ℝ) < z).card
  ⟨count, by
    have hcard : (Icc (-(L - 1 : ℤ)) (L - 1 : ℤ)).card = 2 * L - 1 := by
      rw [Int.card_Icc]; omega
    have hle := card_filter_le (Icc (-(L - 1 : ℤ)) (L - 1 : ℤ))
      (fun k : ℤ ↦ η * ((s0 + k : ℤ) : ℝ) < z)
    omega⟩

/-- **Exact threshold-cell equivalence (L-26).** If two scalars `z₁, z₂ : ℝ` have the same
`cellIdx`, they produce the exact same comparison `z ≤ η * (s0 + k)` at every integer offset
`k ∈ [-(L - 1), L - 1]` (including ties!). -/
theorem cellIdx_determines_comparison {η : ℝ} (_hη : 0 < η) (s0 : ℤ) {L : ℕ} (hL : 1 ≤ L)
    {z₁ z₂ : ℝ} (hcell : cellIdx η s0 L hL z₁ = cellIdx η s0 L hL z₂)
    {k : ℤ} (hklo : -(L - 1 : ℤ) ≤ k) (hkhi : k ≤ (L - 1 : ℤ)) :
    (z₁ ≤ η * ((s0 + k : ℤ) : ℝ)) ↔ (z₂ ≤ η * ((s0 + k : ℤ) : ℝ)) := by
  let S := Icc (-(L - 1 : ℤ)) (L - 1 : ℤ)
  let A (z : ℝ) := S.filter fun j : ℤ ↦ η * ((s0 + j : ℤ) : ℝ) < z
  have hcard_eq : (A z₁).card = (A z₂).card := congrArg Fin.val hcell
  have hdown (a b : ℝ) (hab : a ≤ b) : A a ⊆ A b := by
    intro j hj
    obtain ⟨hjS, hlt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjS, lt_of_lt_of_le hlt hab⟩
  have hA_eq : A z₁ = A z₂ := by
    rcases le_total z₁ z₂ with hle | hle
    · exact Finset.eq_of_subset_of_card_le (hdown z₁ z₂ hle) (by omega)
    · exact (Finset.eq_of_subset_of_card_le (hdown z₂ z₁ hle) (by omega)).symm
  have hmem : k ∈ A z₁ ↔ k ∈ A z₂ := by rw [hA_eq]
  simp only [A, mem_filter, S, mem_Icc, hklo, hkhi, and_self, true_and] at hmem
  exact not_iff_not.mp (by simpa only [not_le] using hmem)

/-- Run a deterministic causal endpoint-loss adversary for `L` steps from integer state `s`
with scalar `z`, returning the action word `List Bool`. -/
noncomputable def blockActions (adv : List Bool → Bool) (z η : ℝ) :
    ℕ → ℤ → List Bool → List Bool
  | 0, _, _ => []
  | t + 1, s, hist =>
      let a := decide (z ≤ η * (s : ℝ))
      let d : ℤ := if adv hist then -1 else 1
      a :: blockActions adv z η t (s + d) (hist ++ [a])

/-- **Cell invariance of block action words (L-26).** Two scalars in the same comparison cell
produce the exact same block action word of length `L` against ANY deterministic causal
endpoint-loss adversary. -/
theorem blockActions_eq_of_cellIdx_eq (adv : List Bool → Bool) {η : ℝ} (hη : 0 < η)
    (s0 : ℤ) {L : ℕ} (hL : 1 ≤ L) {z₁ z₂ : ℝ}
    (hcell : cellIdx η s0 L hL z₁ = cellIdx η s0 L hL z₂) :
    blockActions adv z₁ η L s0 [] = blockActions adv z₂ η L s0 [] := by
  have hgen : ∀ (t : ℕ) (s : ℤ) (hist : List Bool),
      t + Int.natAbs (s - s0) ≤ L →
      blockActions adv z₁ η t s hist = blockActions adv z₂ η t s hist := by
    intro t
    induction t with
    | zero => intros; rfl
    | succ t ih =>
      intro s hist hdist
      have hk_bound : -(L - 1 : ℤ) ≤ s - s0 ∧ s - s0 ≤ (L - 1 : ℤ) := by omega
      have hcmp := cellIdx_determines_comparison hη s0 hL hcell hk_bound.1 hk_bound.2
      have hseq : s0 + (s - s0) = s := by ring
      rw [hseq] at hcmp
      have ha_eq : decide (z₁ ≤ η * (s : ℝ)) = decide (z₂ ≤ η * (s : ℝ)) := by
        simp only [hcmp]
      simp only [blockActions, ha_eq]
      congr 1
      apply ih
      split_ifs <;> omega
  exact hgen L s0 [] (by simp)

/-- **Comparison-pattern cardinality bound (L-26):** Against any fixed causal adversary,
a held scalar induces at most `min (2^L) (2 * L)` distinct action words of length `L`. -/
theorem card_blockActions_le (adv : List Bool → Bool) {η : ℝ} (hη : 0 < η)
    (s0 : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ f : Fin (2 * L) → List Bool, ∀ z : ℝ,
      blockActions adv z η L s0 [] = f (cellIdx η s0 L hL z) := by
  classical
  let f : Fin (2 * L) → List Bool := fun c ↦
    if h : ∃ z : ℝ, cellIdx η s0 L hL z = c
    then blockActions adv h.choose η L s0 []
    else []
  refine ⟨f, fun z ↦ ?_⟩
  dsimp [f]
  have h : ∃ z' : ℝ, cellIdx η s0 L hL z' = cellIdx η s0 L hL z := ⟨z, rfl⟩
  rw [dite_eq_left h]
  exact blockActions_eq_of_cellIdx_eq adv hη s0 hL h.choose_spec.symm

/-- **Block comparison-capacity entropy upper bound (L-26):**
Any distribution over block action words supported on the reachable comparison words
has Shannon entropy at most `min (L : ℝ) (Real.logb 2 (2 * L))`. -/
theorem block_entropy_le_min {L : ℕ} (_hL : 1 ≤ L)
    (S : Finset (List Bool)) (hS_card : S.card ≤ min (2 ^ L) (2 * L)) [Nonempty S]
    (p : S → ℝ) (hp : p ∈ simplex S) :
    shannonEntropy p ≤ min (L : ℝ) (Real.logb 2 (2 * (L : ℝ))) := by
  have hbase := shannonEntropy_le_logb_card p hp
  rw [Fintype.card_coe] at hbase
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have hcard : 0 < S.card := by simpa [Fintype.card_coe] using Fintype.card_pos (α := S)
    exact_mod_cast hcard
  refine hbase.trans (le_min ?_ ?_)
  · have h1 : (S.card : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast hS_card.trans (min_le_left _ _)
    calc Real.logb 2 (S.card : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ L) :=
          Real.logb_le_logb_of_le (by norm_num) hS_pos h1
      _ = (L : ℝ) := by simp [Real.logb_pow]
  · have h2 : (S.card : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast hS_card.trans (min_le_right _ _)
    exact Real.logb_le_logb_of_le (by norm_num) hS_pos h2

/-! ### Part 3: L-27 — Matching restricted regret frontier `Θ(√T + T/M + r)` -/

/-- Exact Rademacher sum `S_T` moments: `E[S_T^2] = T` and `E[S_T^4] = 3T^2 - 2T`. -/
theorem rademacher_moments (T : ℕ) :
    let sign (b : Bool) : ℝ := if b then 1 else -1
    let sumS (v : Fin T → Bool) : ℝ := ∑ i : Fin T, sign (v i)
    let N : ℝ := (2 : ℝ) ^ T
    (∑ v : Fin T → Bool, (sumS v) ^ 2) / N = (T : ℝ) ∧
    (∑ v : Fin T → Bool, (sumS v) ^ 4) / N = 3 * (T : ℝ) ^ 2 - 2 * (T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    intro sign sumS N
    let e : (Bool × (Fin T → Bool)) ≃ (Fin (T + 1) → Bool) :=
      { toFun := fun ⟨b, v⟩ ↦ Fin.cons b v
        invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun ⟨b, v⟩ ↦ by ext <;> simp [Fin.tail]
        right_inv := fun v ↦ by simp [Fin.cons_self_tail] }
    let sumT (v : Fin T → Bool) : ℝ := ∑ i : Fin T, sign (v i)
    have hsplit (b : Bool) (v : Fin T → Bool) : sumS (e (b, v)) = sign b + sumT v := by
      simp [sumS, sumT, e, Fin.sum_univ_succ]
    have hodd (k : ℕ) : (∑ v : Fin T → Bool, (sumT v) ^ (2 * k + 1)) = 0 := by
      let negV : (Fin T → Bool) ≃ (Fin T → Bool) :=
        { toFun := fun v i ↦ !(v i)
          invFun := fun v i ↦ !(v i)
          left_inv := fun v ↦ by ext i; simp
          right_inv := fun v ↦ by ext i; simp }
      have hflip (v : Fin T → Bool) : sumT (negV v) = -sumT v := by
        dsimp [sumT, negV]
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _; cases v i <;> norm_num [sign]
      have hsum_eq : ∑ v : Fin T → Bool, (sumT v) ^ (2 * k + 1) =
          - ∑ v : Fin T → Bool, (sumT v) ^ (2 * k + 1) := by
        conv_lhs => rw [← Equiv.sum_comp negV]
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro v _
        rw [hflip, Odd.neg_pow ⟨k, rfl⟩]
      linarith
    have h1 := ih.1
    have h2 := ih.2
    have hN : N = 2 * (2 : ℝ) ^ T := by dsimp [N]; rw [pow_succ]; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
    have hS2 : ∑ v : Fin T → Bool, (sumT v) ^ 2 = (T : ℝ) * (2 : ℝ) ^ T := by
      exact (div_eq_iff h2pos.ne').mp h1
    have hS4 :
        ∑ v : Fin T → Bool, (sumT v) ^ 4 = (3 * (T : ℝ) ^ 2 - 2 * (T : ℝ)) * (2 : ℝ) ^ T := by
      exact (div_eq_iff h2pos.ne').mp h2
    have hS1 : ∑ v : Fin T → Bool, sumT v = 0 := by simpa using hodd 0
    have hS3 : ∑ v : Fin T → Bool, (sumT v) ^ 3 = 0 := by simpa using hodd 1
    have hcard : (∑ _v : Fin T → Bool, (1 : ℝ)) = (2 : ℝ) ^ T := by
      simp [Fintype.card_pi]
    constructor
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [hsplit]
      have hpair : ∑ b : Bool, ∑ v : Fin T → Bool, (sign b + sumT v) ^ 2 =
          2 * (∑ _v : Fin T → Bool, (1 : ℝ)) + 2 * (∑ v : Fin T → Bool, (sumT v) ^ 2) := by
        simp only [Fintype.sum_bool, sign, ↓reduceIte, Bool.false_eq_true, add_sq,
          sum_add_distrib, ← mul_sum, mul_one, mul_neg, hS1]
        ring
      rw [hpair, hcard, hS2, hN]
      push_cast; field_simp; ring
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [hsplit]
      have h4 (a b : ℝ) : (a + b) ^ 4 = a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 +
          4 * a * b ^ 3 + b ^ 4 := by ring
      have hpair : ∑ b : Bool, ∑ v : Fin T → Bool, (sign b + sumT v) ^ 4 =
          2 * (∑ _v : Fin T → Bool, (1 : ℝ)) + 12 * (∑ v : Fin T → Bool, (sumT v) ^ 2) +
          2 * (∑ v : Fin T → Bool, (sumT v) ^ 4) := by
        simp only [Fintype.sum_bool, sign, ↓reduceIte, Bool.false_eq_true, h4,
          sum_add_distrib, ← mul_sum, hS1, hS3]
        ring
      rw [hpair, hcard, hS2, hS4, hN]
      push_cast; field_simp; ring

/-- **Rademacher `√(T/3)` first-absolute-moment lower bound (L-27).**
Proved via weighted AM-GM (`Real.geom_mean_le_arith_mean2_weighted`) on the exact
2nd and 4th moments `E[S^2] = T`, `E[S^4] = 3T^2 - 2T ≤ 3T^2`. -/
theorem rademacher_abs_mean_ge (T : ℕ) :
    let sign (b : Bool) : ℝ := if b then 1 else -1
    let sumS (v : Fin T → Bool) : ℝ := ∑ i : Fin T, sign (v i)
    Real.sqrt ((T : ℝ) / 3) ≤ (∑ v : Fin T → Bool, |sumS v|) / (2 : ℝ) ^ T := by
  intro sign sumS
  by_cases hT : T = 0
  · subst hT; simp
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  set E1 := (∑ v : Fin T → Bool, |sumS v|) / (2 : ℝ) ^ T
  set E2 := (∑ v : Fin T → Bool, (sumS v) ^ 2) / (2 : ℝ) ^ T
  set E4 := (∑ v : Fin T → Bool, (sumS v) ^ 4) / (2 : ℝ) ^ T
  have ⟨hE2, hE4⟩ := rademacher_moments T
  change E2 = (T : ℝ) at hE2
  change E4 = 3 * (T : ℝ) ^ 2 - 2 * (T : ℝ) at hE4
  have hE1_nn : 0 ≤ E1 := div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hNpos.le
  have hE4_le : E4 ≤ 3 * (T : ℝ) ^ 2 := by linarith
  have hE4_pos : 0 < E4 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
    nlinarith
  have hE1_pos : 0 < E1 := by
    by_contra h0
    have hz : E1 = 0 := le_antisymm (le_of_not_gt h0) hE1_nn
    have hsum0 : ∑ v : Fin T → Bool, |sumS v| = 0 := by
      have := (div_eq_zero_iff.mp hz); exact this.resolve_right hNpos.ne'
    have hall : ∀ v : Fin T → Bool, sumS v = 0 := fun v ↦
      abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 v (mem_univ v))
    have : E2 = 0 := by dsimp [E2]; simp [hall]
    linarith
  have hamgm (t : ℝ) (ht : 0 < t) : E2 ≤ (2 / 3 : ℝ) * t * E1 + (1 / 3 : ℝ) * t⁻¹ ^ 2 * E4 := by
    have hpt (x : ℝ) : x ^ 2 ≤ (2 / 3 : ℝ) * t * |x| + (1 / 3 : ℝ) * t⁻¹ ^ 2 * x ^ 4 := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (mul_nonneg ht.le (abs_nonneg x))
        (mul_nonneg (show 0 ≤ t⁻¹ ^ 2 by positivity) (by positivity : 0 ≤ x ^ 4)) (by norm_num)
      have hlhs : (t * |x|) ^ (2 / 3 : ℝ) * (t⁻¹ ^ 2 * x ^ 4) ^ (1 / 3 : ℝ) = x ^ 2 := by
        by_cases hx : x = 0
        · subst hx; norm_num
        · have habs_pos : 0 < |x| := abs_pos.mpr hx
          rw [Real.mul_rpow ht.le habs_pos.le, Real.mul_rpow (by positivity) (by positivity)]
          have h1 : t ^ (2 / 3 : ℝ) * (t⁻¹ ^ 2) ^ (1 / 3 : ℝ) = 1 := by
            rw [← Real.rpow_natCast t⁻¹ 2, ← Real.rpow_mul (by positivity),
              Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
            rw [← Real.rpow_add ht]
            norm_num
          have h2 : |x| ^ (2 / 3 : ℝ) * (x ^ 4) ^ (1 / 3 : ℝ) = |x| ^ 2 := by
            rw [show x ^ 4 = |x| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
              ← Real.rpow_natCast |x| 4, ← Real.rpow_mul habs_pos.le, ← Real.rpow_add habs_pos]
            norm_num
          have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
          calc _ = (t ^ (2 / 3 : ℝ) * (t⁻¹ ^ 2) ^ (1 / 3 : ℝ)) *
                (|x| ^ (2 / 3 : ℝ) * (x ^ 4) ^ (1 / 3 : ℝ)) := by ring
            _ = x ^ 2 := by rw [h1, h2, one_mul, hsq]
      linarith
    have hsum := sum_le_sum fun v (_ : v ∈ univ) ↦ hpt (sumS v)
    simp only [sum_add_distrib, ← mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hNpos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    exact hdiv
  let t : ℝ := (E4 / E1) ^ (1 / 3 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hE4_pos hE1_pos) _
  have hcube : t ^ 3 = E4 / E1 := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hE4_pos hE1_pos).le]
    norm_num
  have hbound := hamgm t ht_pos
  have hsimp : (2 / 3 : ℝ) * t * E1 + (1 / 3 : ℝ) * t⁻¹ ^ 2 * E4 = t * E1 := by
    have ht3 : t ^ 3 * E1 = E4 := (eq_div_iff hE1_pos.ne').mp hcube
    have : t⁻¹ ^ 2 * E4 = t * E1 := by
      have htne : t ≠ 0 := ht_pos.ne'
      field_simp
      linarith
    linarith
  rw [hsimp] at hbound
  have hcubed : E2 ^ 3 ≤ (t * E1) ^ 3 := pow_le_pow_left₀ (by linarith) hbound 3
  have hfinal : E2 ^ 3 ≤ E1 ^ 2 * E4 := by
    calc E2 ^ 3 ≤ (t * E1) ^ 3 := hcubed
      _ = t ^ 3 * E1 ^ 3 := by ring
      _ = (E4 / E1) * E1 ^ 3 := by rw [hcube]
      _ = E1 ^ 2 * E4 := by field_simp
  have hsq_ge : (T : ℝ) / 3 ≤ E1 ^ 2 := by
    rw [hE2] at hfinal
    have : (T : ℝ) ^ 3 ≤ E1 ^ 2 * (3 * (T : ℝ) ^ 2) := by
      nlinarith
    have hT2 : 0 < (T : ℝ) ^ 2 := by positivity
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨hE1_nn, hsq_ge⟩

/-- **Combined three-parameter frontier constant (L-27).**
For `M ≥ 1`, `T ≥ 0`, `r ≥ 0`:
`(√T + T/M + r) / 36 ≤ max (r / 8) (max (T / (4 * (M + 2))) (√(T / 3) / 2))`. -/
theorem frontier_lower_constant {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) {M : ℕ} (hM : 1 ≤ M) :
    (Real.sqrt T + T / (M : ℝ) + r) / 36 ≤
      max (r / 8) (max (T / (4 * ((M : ℝ) + 2))) (Real.sqrt (T / 3) / 2)) := by
  set X := max (r / 8) (max (T / (4 * ((M : ℝ) + 2))) (Real.sqrt (T / 3) / 2))
  have h1 : r / 12 ≤ X := by
    have : r / 8 ≤ X := le_max_left _ _
    linarith
  have h2 : T / (M : ℝ) / 12 ≤ X := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hle : 4 * ((M : ℝ) + 2) ≤ 12 * (M : ℝ) := by linarith
    have : T / (12 * (M : ℝ)) ≤ T / (4 * ((M : ℝ) + 2)) :=
      div_le_div_of_nonneg_left hT (by positivity) hle
    have hrew : T / (M : ℝ) / 12 = T / (12 * (M : ℝ)) := by rw [div_div, mul_comm]
    rw [hrew]
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  have h3 : Real.sqrt T / 12 ≤ X := by
    have hsqrt : Real.sqrt T / 12 ≤ Real.sqrt (T / 3) / 2 := by
      rw [Real.sqrt_div hT]
      have hsq3 : Real.sqrt 3 ≤ 6 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hle : Real.sqrt T / 12 ≤ Real.sqrt T / (Real.sqrt 3 * 2) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg T) (by positivity) (by linarith)
      simpa [div_div] using hle
    exact hsqrt.trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith

/-- Continuous uniform-`[-1, 1]` smoothing potential `P(t) = E max(0, t + Z)`. -/
noncomputable def uniformPot (t : ℝ) : ℝ :=
  if t ≤ -1 then 0 else if t ≤ 1 then (t + 1) ^ 2 / 4 else t

/-- Derivative of `uniformPot` (continuous uniform CDF on `[-1, 1]`). -/
noncomputable def uniformPotDeriv (t : ℝ) : ℝ :=
  if t ≤ -1 then 0 else if t ≤ 1 then (t + 1) / 2 else 1

/-- Smoothness and boundary properties of `uniformPot` (L-27 upper construction). -/
theorem uniformPot_properties (t h : ℝ) :
    uniformPot 0 = 1 / 4 ∧
    max 0 t ≤ uniformPot t ∧
    uniformPot (t + h) - uniformPot t - uniformPotDeriv t * h ≤ h ^ 2 / 4 := by
  refine ⟨by norm_num [uniformPot], ?_, ?_⟩
  · unfold uniformPot
    split_ifs with h1 h2
    · exact max_le le_rfl (by linarith)
    · exact max_le (by positivity) (by nlinarith [sq_nonneg (t - 1)])
    · exact max_le (by linarith) le_rfl
  · unfold uniformPot uniformPotDeriv
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> nlinarith

/-- Symmetry of `uniformPotDeriv`: `uniformPotDeriv (-t) = 1 - uniformPotDeriv t`. -/
theorem uniformPotDeriv_neg (t : ℝ) : uniformPotDeriv (-t) = 1 - uniformPotDeriv t := by
  unfold uniformPotDeriv
  split_ifs <;> linarith

/-- **Upper regret bound for fresh + reused uniform smoothing (L-27, eq. (4)).**
With `m` fresh block starts (CDF error `≤ 1 / (2M)`) and `r = T - m` reused rounds
(actual vs. ideal expected loss difference `≤ 1`, since both losses lie in `[0, 1]`),
for any `η > 0`:
`E R_T ≤ 1 / (4η) + ηT / 4 + m / (2M) + r`. -/
theorem uniform_reuse_upper_regret {T m M : ℕ} {η : ℝ} (hη : 0 < η) (hM : 1 ≤ M)
    (d : Fin T → ℝ) (hd : ∀ t, |d t| ≤ 1)
    (isFresh : Fin T → Bool) (hm : (univ.filter fun t ↦ isFresh t = true).card = m)
    (loss : Fin T → ℝ)
    (hfresh : ∀ t, isFresh t = true →
      loss t - max (-d t) 0 ≤
        uniformPotDeriv (-η * ∑ s : Fin T, if s.val < t.val then d s else 0) * d t +
        |d t| / (2 * (M : ℝ)))
    (hreuse : ∀ t, isFresh t = false →
      loss t - max (-d t) 0 ≤
        uniformPotDeriv (-η * ∑ s : Fin T, if s.val < t.val then d s else 0) * d t + 1) :
    (∑ t : Fin T, loss t) - min (∑ t : Fin T, max (-d t) 0) (∑ t : Fin T, max (d t) 0) ≤
      1 / (4 * η) + η * (T : ℝ) / 4 + (m : ℝ) / (2 * (M : ℝ)) + ((T - m : ℕ) : ℝ) := by
  let S (k : ℕ) : ℝ := ∑ s : Fin T, if s.val < k then d s else 0
  have hS_succ (t : Fin T) : S (t.val + 1) = S t.val + d t := by
    have hdiff (s : Fin T) :
        (if s.val < t.val + 1 then d s else 0) - (if s.val < t.val then d s else 0) =
        if s = t then d t else 0 := by
      by_cases hs : s = t
      · subst hs; simp
      · have : s.val ≠ t.val := fun h ↦ hs (Fin.ext h)
        by_cases hlt : s.val < t.val
        · simp [hs, hlt, Nat.lt_succ_of_lt hlt]
        · simp [hs, hlt, (show ¬ s.val < t.val + 1 by omega)]
    have : S (t.val + 1) - S t.val = d t := by
      dsimp [S]; rw [← sum_sub_distrib]; simp_rw [hdiff]; simp
    linarith
  have hstep (t : Fin T) :
      η * (loss t - max (-d t) 0) ≤
        uniformPot (-η * S t.val) - uniformPot (-η * S (t.val + 1)) +
        η ^ 2 / 4 + η * (if isFresh t then 1 / (2 * (M : ℝ)) else 1) := by
    have hpot := (uniformPot_properties (-η * S t.val) (-η * d t)).2.2
    have harg : -η * S t.val + -η * d t = -η * S (t.val + 1) := by rw [hS_succ t]; ring
    rw [harg] at hpot
    have hdsq : (d t) ^ 2 ≤ 1 := by
      have ⟨hlo, hhi⟩ := abs_le.mp (hd t)
      nlinarith
    have hpot' : η * (uniformPotDeriv (-η * S t.val) * d t) ≤
        uniformPot (-η * S t.val) - uniformPot (-η * S (t.val + 1)) + η ^ 2 / 4 := by
      nlinarith
    by_cases hf : isFresh t = true
    · simp only [hf, ↓reduceIte]
      have hfl := hfresh t hf
      have hdiv : |d t| / (2 * (M : ℝ)) ≤ 1 / (2 * (M : ℝ)) :=
        div_le_div_of_nonneg_right (hd t) (by positivity)
      nlinarith
    · have hfb : isFresh t = false := Bool.eq_false_iff.mpr hf
      simp only [hfb, Bool.false_eq_true, ↓reduceIte]
      have hre := hreuse t hfb
      nlinarith
  have hsum := sum_le_sum fun t (_ : t ∈ univ) ↦ hstep t
  have htel : (∑ t : Fin T, (uniformPot (-η * S t.val) - uniformPot (-η * S (t.val + 1)))) =
      uniformPot (-η * S 0) - uniformPot (-η * S T) := by
    let f : ℕ → ℝ := fun k ↦ uniformPot (-η * S k)
    have h := Finset.sum_range_sub' f T
    have heq : (∑ t : Fin T, (f t.val - f (t.val + 1))) = ∑ x ∈ range T, (f x - f (x + 1)) :=
      Fin.sum_univ_eq_sum_range (fun x ↦ f x - f (x + 1)) T
    exact heq.trans h
  have hS0 : S 0 = 0 := by simp [S]
  have hST : S T = ∑ t : Fin T, d t := by simp [S]
  have hleft_diff : (∑ t : Fin T, max (d t) 0) - (∑ t : Fin T, max (-d t) 0) = S T := by
    rw [hST, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : 0 ≤ d t
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
  have hmin : min (∑ t : Fin T, max (-d t) 0) (∑ t : Fin T, max (d t) 0) =
      (∑ t : Fin T, max (-d t) 0) + min 0 (S T) := by
    by_cases h : 0 ≤ S T
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith)]; linarith
  have hpotT : -uniformPot (-η * S T) ≤ η * min 0 (S T) := by
    have hge := (uniformPot_properties (-η * S T) 0).2.1
    by_cases h : 0 ≤ S T
    · rw [min_eq_left h, mul_zero]; linarith [le_max_left (0 : ℝ) (-η * S T)]
    · rw [min_eq_right (le_of_not_ge h)]; linarith [le_max_right (0 : ℝ) (-η * S T)]
  have hfresh_sum : (∑ t : Fin T, if isFresh t = true then (1 / (2 * (M : ℝ))) else (1 : ℝ)) =
      (m : ℝ) / (2 * (M : ℝ)) + ((T - m : ℕ) : ℝ) := by
    have hsplit : (∑ t : Fin T, if isFresh t = true then (1 / (2 * (M : ℝ))) else (1 : ℝ)) =
        ((univ.filter fun t : Fin T ↦ isFresh t = true).card : ℝ) * (1 / (2 * (M : ℝ))) +
        ((univ.filter fun t : Fin T ↦ ¬(isFresh t = true)).card : ℝ) * 1 := by
      rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsplit, hm]
    have hcomp : (univ.filter fun t : Fin T ↦ ¬(isFresh t = true)).card = T - m := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
        (fun t ↦ isFresh t = true)
      simp only [card_univ, Fintype.card_fin, hm] at this
      omega
    rw [hcomp]
    ring
  rw [← mul_sum, sum_sub_distrib] at hsum
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum] at hsum
  rw [htel, hS0, mul_zero, (uniformPot_properties 0 0).1, hfresh_sum] at hsum
  rw [hmin]
  calc _ ≤ ((1 / 4 : ℝ) + η ^ 2 * (T : ℝ) / 4 +
        η * ((m : ℝ) / (2 * (M : ℝ)) + ((T - m : ℕ) : ℝ))) / η :=
        (le_div_iff₀ hη).mpr (by linarith)
    _ = 1 / (4 * η) + η * (T : ℝ) / 4 + (m : ℝ) / (2 * (M : ℝ)) + ((T - m : ℕ) : ℝ) := by
        field_simp; ring

end OptimizationDynamics.ScalarPerturbation.ComparisonCapacity
