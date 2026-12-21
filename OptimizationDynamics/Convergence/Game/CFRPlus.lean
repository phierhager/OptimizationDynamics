/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Real.Sqrt
public import OptimizationDynamics.Game.Basic
public import OptimizationDynamics.Game.Learning.CounterfactualRegret
import OptimizationDynamics.Convergence.Game.CounterfactualRegret
import OptimizationDynamics.Convergence.Game.RegretMatching

/-!
# CFR+ with Regret Matching+ and linear averaging (`11.09`)

Extends `CounterfactualRegret.lean` with Tammelin's CFR+ algorithm (`[tammelin2014]`):

- `cfrPlusState`, `cfrPlusStrategy`, and `cfrPlusLinearAvgBehavioral` using positive-regret
  thresholding `R^{+,s+1} = max(R^{+,s} + r^s, 0)` and linear iteration weights `w(r) = r + 1`.
- `cfr_plus_regret_matching_rate`: exact `∑ u, 2M * √(|A i u| * T)` cumulative regret bound.
- `cfr_plus_linear_avg_nash_gap_rate`: exact `O(1/√T)` two-player zero-sum behavioral Nash gap
  for linear-averaged CFR+ via the sharp RM+ nonnegativity Abel summation inequality
  `∑_{r < T} (r + 1) r_r ≤ T * R_T^+`.

Also exports shared counterfactual helper lemmas (`cfActionLoss_abs_le_gen`,
`activeSum_behavioralToMixed_eq`, `histBehavWeight_kuhnBehavioral_eq`, `evalMixed_zeroSum_gen`,
`evalBehavioral_zeroSum_gen`, `evalMixed_deviate_behavioralToMixed_gen`,
`evalBehavioral_update_kuhnBehavioral_gen`) reused by `MCCFR.lean`.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

namespace GameTree

section Helpers

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- Triangular number `tri n = n * (n + 1) / 2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

@[folklore, nolint taxonomy]
lemma tri_zero : tri 0 = 0 := rfl

@[folklore, nolint taxonomy]
lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  dsimp only [tri]
  have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

@[folklore, nolint taxonomy]
lemma tri_eq_sum (T : ℕ) : (tri T : ℝ) = ∑ r ∈ range T, ((r : ℝ) + 1) := by
  induction T with
  | zero => simp [tri]
  | succ T ih =>
    rw [tri_succ, Nat.cast_add, ih, sum_range_succ]
    push_cast; ring

@[folklore, nolint taxonomy]
lemma tri_pos {T : ℕ} (hT : 0 < T) : 0 < tri T := by
  dsimp only [tri]
  have : 2 ≤ T * (T + 1) := by nlinarith
  exact Nat.div_pos this (by decide)

/-- Inverse triangular index: maps every `s` with `tri r ≤ s < tri (r + 1)` to `r`. -/
def triIdx (s : ℕ) : ℕ :=
  match s with
  | 0 => 0
  | s + 1 =>
    let r := triIdx s
    if s + 1 < tri (r + 1) then r else r + 1

private lemma triIdx_bounds (s : ℕ) : tri (triIdx s) ≤ s ∧ s < tri (triIdx s + 1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    dsimp only [triIdx]
    split_ifs with h
    · exact ⟨ih.1.trans (Nat.le_succ s), h⟩
    · have heq : s + 1 = tri (triIdx s + 1) := by omega
      rw [heq]
      refine ⟨le_rfl, ?_⟩
      have hsucc : tri (triIdx s + 1 + 1) = tri (triIdx s + 1) + (triIdx s + 2) := tri_succ _
      omega

@[folklore, nolint taxonomy]
lemma triIdx_of_mem {r k : ℕ} (hk : k < r + 1) : triIdx (tri r + k) = r := by
  have hb := triIdx_bounds (tri r + k)
  have hlt : tri r + k < tri (r + 1) := by rw [tri_succ]; omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have hmono : tri (triIdx (tri r + k) + 1) ≤ tri r := by
      have : ∀ a b, a ≤ b → tri a ≤ tri b := fun a b hab ↦ by
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (by rw [tri_succ]; omega)
      exact this _ _ hlt'
    omega
  · have hmono : tri (r + 1) ≤ tri (triIdx (tri r + k)) := by
      have : ∀ a b, a ≤ b → tri a ≤ tri b := fun a b hab ↦ by
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (by rw [tri_succ]; omega)
      exact this _ _ hgt'
    omega

@[folklore, nolint taxonomy]
lemma sum_range_tri_comp {M : Type*} [AddCommMonoid M] (f : ℕ → M) (T : ℕ) :
    ∑ s ∈ range (tri T), f (triIdx s) = ∑ r ∈ range T, (r + 1) • f r := by
  induction T with
  | zero => simp [tri]
  | succ T ih =>
    have hblock : ∑ k ∈ range (T + 1), f (triIdx (tri T + k)) = (T + 1) • f T := by
      have hcongr : ∑ k ∈ range (T + 1), f (triIdx (tri T + k)) =
          ∑ _k ∈ range (T + 1), f T :=
        sum_congr rfl fun k hk ↦ by rw [triIdx_of_mem (mem_range.mp hk)]
      rw [hcongr, sum_const, card_range]
    rw [tri_succ, sum_range_add, ih, hblock, sum_range_succ]

@[folklore, nolint taxonomy]
lemma sum_range_tri_comp_real (f : ℕ → ℝ) (T : ℕ) :
    ∑ s ∈ range (tri T), f (triIdx s) = ∑ r ∈ range T, ((r : ℝ) + 1) * f r := by
  rw [sum_range_tri_comp]
  exact sum_congr rfl fun r _ ↦ by simp [nsmul_eq_mul]

/-- Linearly weighted empirical mixed strategy over rounds `0 .. T - 1` with weights `r + 1`. -/
noncomputable def linearAvgMixed [∀ i, Fintype (I i)]
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (T : ℕ) (i : ι) (s : PureStrat I A i) : ℝ :=
  (∑ r ∈ range T, ((r : ℝ) + 1) * behavioralToMixed (b r) i s) / (tri T : ℝ)

@[folklore, nolint taxonomy]
lemma linearAvgMixed_eq_empiricalMixed_tri [∀ i, Fintype (I i)]
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (T : ℕ) :
    linearAvgMixed b T = empiricalMixed (fun s ↦ b (triIdx s)) (tri T) := by
  funext i s
  dsimp only [linearAvgMixed, empiricalMixed]
  rw [sum_range_tri_comp_real (fun r ↦ behavioralToMixed (b r) i s) T]

@[folklore, nolint taxonomy]
lemma linearAvgMixed_mem_simplex [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)]
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (hb : ∀ r i u, b r i u ∈ simplex (A i u))
    {T : ℕ} (hT : 0 < T) (i : ι) :
    linearAvgMixed b T i ∈ simplex (PureStrat I A i) := by
  rw [linearAvgMixed_eq_empiricalMixed_tri]
  exact empiricalMixed_mem_simplex (fun s ↦ b (triIdx s)) (fun s ↦ hb (triIdx s)) (tri_pos hT) i

/-- Helper for `histBehavWeight` of `kuhnBehavioral`: copies the public Kuhn factorization from
`ExtensiveForm.lean` for arbitrary sequences of strategies. -/
@[folklore, nolint taxonomy]
lemma activeSum_behavioralToMixed_eq [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)]
    (b : ∀ i (u : I i), A i u → ℝ) (i : ι) (hb : ∀ u, ∑ a : A i u, b i u a = 1)
    (h : List (Σ u : I i, A i u)) (hnodup : (h.map Sigma.fst).Nodup) :
    activeSum (behavioralToMixed b) i h = histBehavWeight h b := by
  classical
  let weight : List (Σ u : I i, A i u) → (u : I i) → A i u → ℝ :=
    fun h' u a ↦ if ∀ p ∈ h', (hp : p.1 = u) → hp ▸ p.2 = a then b i u a else 0
  have hprod_weight : ∀ (h' : List (Σ u : I i, A i u)) (s : PureStrat I A i),
      (if matchesHist h' s then behavioralToMixed b i s else 0) =
        ∏ u : I i, weight h' u (s u) := by
    intro h' s
    by_cases hm : matchesHist h' s
    · have hw : ∀ u : I i, weight h' u (s u) = b i u (s u) := fun u ↦ by
        have hfor : ∀ p ∈ h', (hp : p.1 = u) → hp ▸ p.2 = s u := fun p hp hpu ↦ by
          subst hpu; exact (hm p hp).symm
        exact ite_eq_left_of_eq_true _ _ (eq_true hfor)
      simp only [hm, ↓reduceIte, behavioralToMixed]
      exact (Finset.prod_congr rfl fun u _ ↦ hw u).symm
    · simp only [hm, ↓reduceIte]
      change ¬ ∀ p ∈ h', s p.1 = p.2 at hm
      push Not at hm
      rcases hm with ⟨p, hp, hne⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ p.1) ?_).symm
      have hneg : ¬ ∀ q ∈ h', (hq : q.1 = p.1) → hq ▸ q.2 = s p.1 := fun hfor ↦
        hne (hfor p hp rfl).symm
      exact ite_eq_right_of_eq_false _ _ (eq_false hneg)
  have hfactor : ∀ (h' : List (Σ u : I i, A i u)), (h'.map Sigma.fst).Nodup →
      (∏ u : I i, ∑ a : A i u, weight h' u a) = histBehavWeight h' b := by
    intro h'
    induction h' with
    | nil =>
      intro _
      simp only [weight, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte,
        histBehavWeight, List.map_nil, List.prod_nil]
      exact Finset.prod_eq_one fun u _ ↦ hb u
    | cons p h' ih =>
      intro hnd
      rcases p with ⟨u₀, a₀⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map, Sigma.exists, exists_and_right,
        exists_eq_right, not_exists] at hnd
      have ih' := ih hnd.2
      have hself : (∑ a : A i u₀, weight (⟨u₀, a₀⟩ :: h') u₀ a) = b i u₀ a₀ := by
        have hcond : ∀ a : A i u₀,
            weight (⟨u₀, a₀⟩ :: h') u₀ a = if a = a₀ then b i u₀ a₀ else 0 := by
          intro a
          by_cases ha : a = a₀
          · subst ha
            have hfor : ∀ q ∈ ⟨u₀, a⟩ :: h', (hq : q.1 = u₀) → hq ▸ q.2 = a := by
              intro q hq hqu
              rcases List.mem_cons.mp hq with hq_eq | hq_mem
              · subst hq_eq; rfl
              · exfalso; rcases q with ⟨uq, aq⟩; dsimp only at hqu; subst hqu
                exact hnd.1 aq hq_mem
            exact (ite_eq_left_of_eq_true _ _ (eq_true hfor)).trans
              (ite_eq_left_of_eq_true _ _ (eq_true rfl)).symm
          · have hneg : ¬ ∀ q ∈ ⟨u₀, a₀⟩ :: h', (hq : q.1 = u₀) → hq ▸ q.2 = a := fun hfor ↦
              ha (hfor ⟨u₀, a₀⟩ List.mem_cons_self rfl).symm
            exact (ite_eq_right_of_eq_false _ _ (eq_false hneg)).trans
              (ite_eq_right_of_eq_false _ _ (eq_false ha)).symm
        simp_rw [hcond]; simp
      have hself_old : (∑ a : A i u₀, weight h' u₀ a) = 1 := by
        have hcond : ∀ a : A i u₀, weight h' u₀ a = b i u₀ a := fun a ↦ by
          have hfor : ∀ q ∈ h', (hq : q.1 = u₀) → hq ▸ q.2 = a := by
            intro q hq hqu; exfalso; rcases q with ⟨uq, aq⟩; dsimp only at hqu; subst hqu
            exact hnd.1 aq hq
          exact ite_eq_left_of_eq_true _ _ (eq_true hfor)
        simp_rw [hcond]; exact hb u₀
      have hother : ∀ u : I i, u ≠ u₀ →
          (∑ a : A i u, weight (⟨u₀, a₀⟩ :: h') u a) = ∑ a : A i u, weight h' u a :=
        fun u hu ↦ Finset.sum_congr rfl fun a _ ↦ by
          simp only [weight, List.mem_cons, forall_eq_or_imp]
          have h1 : ∀ (hp : u₀ = u), hp ▸ a₀ = a := fun hp ↦ absurd hp.symm hu
          simp [h1]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀), hself]
      rw [Finset.prod_congr rfl fun u hu ↦ hother u (Finset.ne_of_mem_erase hu)]
      have hprod_old : ∏ u ∈ Finset.univ.erase u₀, ∑ a : A i u, weight h' u a =
          histBehavWeight h' b := by
        rw [← ih', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀), hself_old, one_mul]
      rw [hprod_old]; simp [histBehavWeight]
  calc activeSum (behavioralToMixed b) i h
      = ∑ s : PureStrat I A i, ∏ u : I i, weight h u (s u) :=
        Finset.sum_congr rfl fun s _ ↦ hprod_weight h s
    _ = ∏ u : I i, ∑ a : A i u, weight h u a := (Fintype.prod_sum (weight h)).symm
    _ = histBehavWeight h b := hfactor h hnodup

@[folklore, nolint taxonomy]
lemma histBehavWeight_kuhnBehavioral_eq [DecidableEq ι]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (prior : ∀ i, I i → List (Σ u : I i, A i u))
    (hprior : ∀ ℓ ∈ t.leaves, ∀ i (p q : List (Σ u : I i, A i u)) (u : I i) (a : A i u),
      ℓ.hist i = p ++ ⟨u, a⟩ :: q → prior i u = p)
    (μ : ∀ i, PureStrat I A i → ℝ) (hμ : ∀ i, μ i ∈ simplex (PureStrat I A i))
    {ℓ : Leaf ι I A} (hℓ : ℓ ∈ t.leaves) (i : ι) :
    histBehavWeight (ℓ.hist i) (kuhnBehavioral prior μ) = activeSum μ i (ℓ.hist i) := by
  have hprefix : ∀ (p q : List (Σ u : I i, A i u)), ℓ.hist i = p ++ q →
      histBehavWeight p (kuhnBehavioral prior μ) = activeSum μ i p := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro _ _
      simp only [histBehavWeight, List.map_nil, List.prod_nil, activeSum, matchesHist,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte]
      exact ((hμ i).2).symm
    | append_singleton p u_a ih =>
      intro q hsplit
      rcases u_a with ⟨u, a⟩
      have hsplit' : ℓ.hist i = p ++ ⟨u, a⟩ :: q := by simpa [List.append_assoc] using hsplit
      have ih' := ih (⟨u, a⟩ :: q) hsplit'
      have hpu : prior i u = p := hprior ℓ hℓ i p q u a hsplit'
      have hstep : histBehavWeight (p ++ [⟨u, a⟩]) (kuhnBehavioral prior μ) =
          histBehavWeight p (kuhnBehavioral prior μ) * kuhnBehavioral prior μ i u a := by
        simp [histBehavWeight]
      rw [hstep, ih']
      dsimp only [kuhnBehavioral]
      rw [hpu]
      by_cases hzero : activeSum μ i p = 0
      · have hsub_zero : activeSum μ i (p ++ [⟨u, a⟩]) = 0 := by
          have hnn : 0 ≤ activeSum μ i (p ++ [⟨u, a⟩]) :=
            sum_nonneg fun s _ ↦ by
              split_ifs
              · exact (hμ i).1 s
              · exact le_rfl
          have hle : activeSum μ i (p ++ [⟨u, a⟩]) ≤ activeSum μ i p :=
            sum_le_sum fun s _ ↦ by
              by_cases hm : matchesHist (p ++ [⟨u, a⟩]) s
              · have hmp : matchesHist p s := fun x hx ↦ hm x (List.mem_append_left _ hx)
                simp [hm, hmp]
              · simp only [hm, ↓reduceIte]
                split_ifs
                · exact (hμ i).1 s
                · exact le_rfl
          exact le_antisymm (hle.trans_eq hzero) hnn
        rw [hzero, zero_mul, hsub_zero]
      · simp only [hzero, ↓reduceIte]
        exact mul_div_cancel₀ _ hzero
  exact hprefix (ℓ.hist i) [] (List.append_nil _).symm

private lemma activeSum_linearAvgMixed [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)]
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (T : ℕ) (i : ι) (h : List (Σ u : I i, A i u)) :
    activeSum (linearAvgMixed b T) i h =
      (∑ r ∈ range T, ((r : ℝ) + 1) * activeSum (behavioralToMixed (b r)) i h) / (tri T : ℝ) := by
  classical
  dsimp only [activeSum, linearAvgMixed]
  have h1 : ∀ s : PureStrat I A i,
      (if matchesHist h s then
        (∑ r ∈ range T, ((r : ℝ) + 1) * behavioralToMixed (b r) i s) / (tri T : ℝ) else 0) =
      (∑ r ∈ range T, ((r : ℝ) + 1) *
        (if matchesHist h s then behavioralToMixed (b r) i s else 0)) / (tri T : ℝ) := by
    intro s; split_ifs <;> simp
  simp_rw [h1, ← sum_div]
  congr 1; rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ (mul_sum ..).symm

@[folklore, nolint taxonomy]
lemma evalMixed_zeroSum_gen {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)]
    (t : GameTree (Fin 2) I A) (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    (μ : ∀ j : Fin 2, PureStrat I A j → ℝ) :
    evalMixed t μ 0 + evalMixed t μ 1 = 0 := by
  rw [evalMixed_eq_leafSum, evalMixed_eq_leafSum]
  have hsum : ∀ L : List (Leaf (Fin 2) I A), (∀ ℓ ∈ L, ℓ.loss 0 + ℓ.loss 1 = 0) →
      (L.map fun ℓ ↦ ℓ.chanceWeight * (∏ j : Fin 2, activeSum μ j (ℓ.hist j)) * ℓ.loss 0).sum +
      (L.map fun ℓ ↦ ℓ.chanceWeight * (∏ j : Fin 2, activeSum μ j (ℓ.hist j)) * ℓ.loss 1).sum =
        0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons ℓ L ih =>
      simp only [List.map_cons, List.sum_cons]
      have h0 := hL ℓ List.mem_cons_self
      have hih := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
      have hpair : ℓ.chanceWeight * (∏ j : Fin 2, activeSum μ j (ℓ.hist j)) * ℓ.loss 0 +
          ℓ.chanceWeight * (∏ j : Fin 2, activeSum μ j (ℓ.hist j)) * ℓ.loss 1 = 0 := by
        rw [← mul_add, h0, mul_zero]
      linarith
  exact hsum t.leaves hzs

@[folklore, nolint taxonomy]
lemma evalBehavioral_zeroSum_gen {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j (v : I j), Fintype (A j v)]
    (t : GameTree (Fin 2) I A) (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    (b : ∀ j (v : I j), A j v → ℝ) :
    evalBehavioral t b 0 + evalBehavioral t b 1 = 0 := by
  rw [evalBehavioral_eq_leafSum, evalBehavioral_eq_leafSum]
  have hsum : ∀ L : List (Leaf (Fin 2) I A), (∀ ℓ ∈ L, ℓ.loss 0 + ℓ.loss 1 = 0) →
      (L.map fun ℓ ↦ ℓ.chanceWeight * (∏ j : Fin 2, histBehavWeight (ℓ.hist j) b) * ℓ.loss 0).sum
      + (L.map fun ℓ ↦
          ℓ.chanceWeight * (∏ j : Fin 2, histBehavWeight (ℓ.hist j) b) * ℓ.loss 1).sum = 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons ℓ L ih =>
      simp only [List.map_cons, List.sum_cons]
      have h0 := hL ℓ List.mem_cons_self
      have hih := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
      have hpair : ℓ.chanceWeight * (∏ j : Fin 2, histBehavWeight (ℓ.hist j) b) * ℓ.loss 0 +
          ℓ.chanceWeight * (∏ j : Fin 2, histBehavWeight (ℓ.hist j) b) * ℓ.loss 1 = 0 := by
        rw [← mul_add, h0, mul_zero]
      linarith
  exact hsum t.leaves hzs

private lemma evalMixed_deviate_linearAvg_eq_avg {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)]
    (t : GameTree (Fin 2) I A) (b : ℕ → ∀ j (v : I j), A j v → ℝ)
    (i : Fin 2) (ν : PureStrat I A i → ℝ) (T : ℕ) (k : Fin 2) :
    evalMixed t (deviate (linearAvgMixed b T) i ν) k =
      (∑ r ∈ range T, ((r : ℝ) + 1) *
        evalMixed t (deviate (behavioralToMixed (b r)) i ν) k) / (tri T : ℝ) := by
  rw [evalMixed_eq_leafSum]
  simp_rw [evalMixed_eq_leafSum]
  have hleaf : ∀ ℓ ∈ t.leaves,
      ℓ.chanceWeight * (∏ j : Fin 2, activeSum (deviate (linearAvgMixed b T) i ν) j
          (ℓ.hist j)) * ℓ.loss k =
      (∑ r ∈ range T, ((r : ℝ) + 1) * (ℓ.chanceWeight *
        (∏ j : Fin 2, activeSum (deviate (behavioralToMixed (b r)) i ν) j (ℓ.hist j)) *
        ℓ.loss k)) / (tri T : ℝ) := by
    intro ℓ _
    by_cases hi : i = 0
    · subst hi
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have h0 : activeSum (deviate (linearAvgMixed b T) 0 ν) 0 (ℓ.hist 0) =
          activeSum (deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) := by
        simp only [activeSum, deviate_same]
      have h0r (r : ℕ) : activeSum (deviate (behavioralToMixed (b r)) 0 ν) 0 (ℓ.hist 0) =
          activeSum (deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) := by
        simp only [activeSum, deviate_same]
      have h1 : activeSum (deviate (linearAvgMixed b T) 0 ν) 1 (ℓ.hist 1) =
          (∑ r ∈ range T, ((r : ℝ) + 1) * activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) /
            (tri T : ℝ) := by
        have heq : activeSum (deviate (linearAvgMixed b T) 0 ν) 1 (ℓ.hist 1) =
            activeSum (linearAvgMixed b T) 1 (ℓ.hist 1) := by
          simp only [activeSum, deviate_of_ne (linearAvgMixed b T) hne]
        rw [heq, activeSum_linearAvgMixed]
      have h1r (r : ℕ) : activeSum (deviate (behavioralToMixed (b r)) 0 ν) 1 (ℓ.hist 1) =
          activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1) := by
        simp only [activeSum, deviate_of_ne (behavioralToMixed (b r)) hne]
      rw [Fin.prod_univ_two, h0, h1]
      simp_rw [Fin.prod_univ_two, h0r, h1r]
      calc ℓ.chanceWeight * (activeSum (deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) *
              ((∑ r ∈ range T, ((r : ℝ) + 1) * activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) /
                (tri T : ℝ))) * ℓ.loss k
          = (ℓ.chanceWeight * activeSum (deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) *
              ℓ.loss k *
              ∑ r ∈ range T, ((r : ℝ) + 1) * activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) /
              (tri T : ℝ) := by ring
        _ = (∑ r ∈ range T, ((r : ℝ) + 1) * (ℓ.chanceWeight *
              (activeSum (deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) *
                activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) * ℓ.loss k)) /
              (tri T : ℝ) := by
              congr 1; rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
    · have hi1 : i = 1 := by omega
      subst hi1
      have hne : (0 : Fin 2) ≠ 1 := by decide
      have h1 : activeSum (deviate (linearAvgMixed b T) 1 ν) 1 (ℓ.hist 1) =
          activeSum (deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1) := by
        simp only [activeSum, deviate_same]
      have h1r (r : ℕ) : activeSum (deviate (behavioralToMixed (b r)) 1 ν) 1 (ℓ.hist 1) =
          activeSum (deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1) := by
        simp only [activeSum, deviate_same]
      have h0 : activeSum (deviate (linearAvgMixed b T) 1 ν) 0 (ℓ.hist 0) =
          (∑ r ∈ range T, ((r : ℝ) + 1) * activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0)) /
            (tri T : ℝ) := by
        have heq : activeSum (deviate (linearAvgMixed b T) 1 ν) 0 (ℓ.hist 0) =
            activeSum (linearAvgMixed b T) 0 (ℓ.hist 0) := by
          simp only [activeSum, deviate_of_ne _ hne]
        rw [heq, activeSum_linearAvgMixed]
      have h0r (r : ℕ) : activeSum (deviate (behavioralToMixed (b r)) 1 ν) 0 (ℓ.hist 0) =
          activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0) := by
        simp only [activeSum, deviate_of_ne _ hne]
      rw [Fin.prod_univ_two, h0, h1]
      simp_rw [Fin.prod_univ_two, h0r, h1r]
      calc ℓ.chanceWeight * (((∑ r ∈ range T, ((r : ℝ) + 1) *
              activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0)) / (tri T : ℝ)) *
              activeSum (deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1)) * ℓ.loss k
          = (ℓ.chanceWeight * activeSum (deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1) *
              ℓ.loss k *
              ∑ r ∈ range T, ((r : ℝ) + 1) * activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0)) /
              (tri T : ℝ) := by ring
        _ = (∑ r ∈ range T, ((r : ℝ) + 1) * (ℓ.chanceWeight *
              (activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0) *
                activeSum (deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1)) * ℓ.loss k)) /
              (tri T : ℝ) := by
              congr 1; rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
  have hL_sum : ∀ L : List (Leaf (Fin 2) I A), ∀ g : ℕ → Leaf (Fin 2) I A → ℝ,
      (L.map fun ℓ ↦ (∑ r ∈ range T, ((r : ℝ) + 1) * g r ℓ) / (tri T : ℝ)).sum =
        (∑ r ∈ range T, ((r : ℝ) + 1) * (L.map fun ℓ ↦ g r ℓ).sum) / (tri T : ℝ) := by
    intro L g
    induction L with
    | nil => simp
    | cons ℓ L ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib, add_div]
  calc (t.leaves.map fun ℓ ↦
          ℓ.chanceWeight * (∏ j : Fin 2, activeSum (deviate (linearAvgMixed b T) i ν) j
            (ℓ.hist j)) * ℓ.loss k).sum
      = (t.leaves.map fun ℓ ↦ (∑ r ∈ range T, ((r : ℝ) + 1) * (ℓ.chanceWeight *
          (∏ j : Fin 2, activeSum (deviate (behavioralToMixed (b r)) i ν) j (ℓ.hist j)) *
          ℓ.loss k)) / (tri T : ℝ)).sum := by
          congr 1; exact List.map_congr_left hleaf
    _ = _ := hL_sum t.leaves _

@[folklore, nolint taxonomy]
lemma evalMixed_deviate_behavioralToMixed_gen [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (hnorep : ∀ ℓ ∈ t.leaves, ∀ j, ((ℓ.hist j).map Sigma.fst).Nodup)
    (b : ∀ j (v : I j), A j v → ℝ) (hb : ∀ j v, b j v ∈ simplex (A j v))
    (i : ι) (q : ∀ u : I i, A i u → ℝ) (hq : ∀ u, q u ∈ simplex (A i u)) (k : ι) :
    evalMixed t (deviate (behavioralToMixed b) i (fun s ↦ ∏ u : I i, q u (s u))) k =
      evalBehavioral t (Function.update b i q) k := by
  have hb'_mem : ∀ j u, Function.update b i q j u ∈ simplex (A j u) := fun j u ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hq u
    · rw [Function.update_of_ne hj]; exact hb j u
  rw [← evalMixed_behavioralToMixed_eq t hnorep (Function.update b i q) hb'_mem k,
    evalMixed_eq_leafSum, evalMixed_eq_leafSum]
  congr 1
  refine List.map_congr_left fun ℓ _ ↦ ?_
  congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [activeSum, behavioralToMixed, deviate_same]
  · simp [activeSum, behavioralToMixed, deviate_of_ne _ hj, Function.update_of_ne hj]

@[folklore, nolint taxonomy]
lemma evalBehavioral_update_kuhnBehavioral_gen [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j v, Fintype (A j v)] [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (μ : ∀ j, PureStrat I A j → ℝ) (hμ : ∀ j, μ j ∈ simplex (PureStrat I A j))
    (i : ι) (q : ∀ u : I i, A i u → ℝ) (hq : ∀ u, q u ∈ simplex (A i u)) :
    evalBehavioral t (Function.update (kuhnBehavioral hpr.2.choose μ) i q) i =
      evalMixed t (deviate μ i (fun s ↦ ∏ u : I i, q u (s u))) i := by
  let prior := hpr.2.choose
  have hprior := hpr.2.choose_spec
  let b := kuhnBehavioral prior μ
  have hb_mem : ∀ j u, b j u ∈ simplex (A j u) :=
    fun j u ↦ kuhnBehavioral_mem_simplex prior hμ j u
  have hb'_mem : ∀ j u, Function.update b i q j u ∈ simplex (A j u) := fun j u ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hq u
    · rw [Function.update_of_ne hj]; exact hb_mem j u
  rw [← evalMixed_behavioralToMixed_eq t hpr.1 (Function.update b i q) hb'_mem i,
    evalMixed_eq_leafSum, evalMixed_eq_leafSum]
  congr 1
  refine List.map_congr_left fun leaf hleaf ↦ ?_
  congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [activeSum, behavioralToMixed, deviate_same]
  · have hact : activeSum (deviate μ i (fun s ↦ ∏ u : I i, q u (s u))) j (leaf.hist j) =
        activeSum μ j (leaf.hist j) := by
      simp only [activeSum]; exact sum_congr rfl fun s _ ↦ by rw [deviate_of_ne _ hj]
    have h1 := activeSum_behavioralToMixed_eq (Function.update b i q) j
      (fun u ↦ (hb'_mem j u).2) (leaf.hist j) (hpr.1 leaf hleaf j)
    have h2 : histBehavWeight (leaf.hist j) (Function.update b i q) =
        histBehavWeight (leaf.hist j) b := by
      simp only [histBehavWeight]; congr 1
      exact List.map_congr_left fun p _ ↦ by rw [Function.update_of_ne hj]
    rw [hact, h1, h2]
    exact histBehavWeight_kuhnBehavioral_eq t prior
      (fun ℓ hℓ k p q u a heq ↦ (hprior ℓ hℓ k u p q a heq).symm) μ hμ hleaf j

private lemma zero_sum_nash_gap_of_weighted_regret {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)] [∀ j (v : I j), Nonempty (A j v)]
    (t : GameTree (Fin 2) I A) (hpr : t.IsPerfectRecall)
    (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    (b : ℕ → ∀ j (v : I j), A j v → ℝ) (hb : ∀ r j v, b r j v ∈ simplex (A j v))
    {T : ℕ} (hT : 0 < T) (ε : Fin 2 → ℝ)
    (hreg : ∀ (k : Fin 2) (q_k : ∀ u : I k, A k u → ℝ), (∀ u, q_k u ∈ simplex (A k u)) →
      (∑ r ∈ range T, ((r : ℝ) + 1) * (evalBehavioral t (b r) k -
        evalBehavioral t (Function.update (b r) k q_k) k)) / (tri T : ℝ) ≤ ε k) :
    let bAvg := kuhnBehavioral hpr.2.choose (linearAvgMixed b T)
    (∀ i u, bAvg i u ∈ simplex (A i u)) ∧
      ∀ (i : Fin 2) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
        evalBehavioral t bAvg i - evalBehavioral t (Function.update bAvg i q) i ≤ ε 0 + ε 1 := by
  intro bAvg
  let μBar := linearAvgMixed b T
  have hμBar_mem : ∀ j, μBar j ∈ simplex (PureStrat I A j) :=
    fun j ↦ linearAvgMixed_mem_simplex b hb hT j
  refine ⟨fun i u ↦ kuhnBehavioral_mem_simplex hpr.2.choose hμBar_mem i u, fun i q hq ↦ ?_⟩
  let ν : PureStrat I A i → ℝ := fun s ↦ ∏ u : I i, q u (s u)
  have hreg_m (k : Fin 2) (q_k : ∀ u : I k, A k u → ℝ) (hqk : ∀ u, q_k u ∈ simplex (A k u)) :
      (∑ r ∈ range T, ((r : ℝ) + 1) * evalBehavioral t (b r) k) / (tri T : ℝ) -
        evalMixed t (deviate μBar k (fun s ↦ ∏ u : I k, q_k u (s u))) k ≤ ε k := by
    rw [evalMixed_deviate_linearAvg_eq_avg]
    have hdev_eq (r : ℕ) : evalMixed t (deviate (behavioralToMixed (b r)) k
          (fun s ↦ ∏ u : I k, q_k u (s u))) k =
        evalBehavioral t (Function.update (b r) k q_k) k :=
      evalMixed_deviate_behavioralToMixed_gen t hpr.1 (b r) (hb r) k q_k hqk k
    simp_rw [hdev_eq, ← sub_div, ← sum_sub_distrib, ← mul_sub]
    exact hreg k q_k hqk
  have hbAvg_eq : evalBehavioral t bAvg i = evalMixed t μBar i := by
    rw [evalBehavioral_eq_leafSum, evalMixed_eq_leafSum]
    congr 1; refine List.map_congr_left fun ℓ hℓ ↦ ?_
    congr 2; exact Finset.prod_congr rfl fun j _ ↦
      histBehavWeight_kuhnBehavioral_eq t hpr.2.choose
        (fun ℓ hℓ k p q u a heq ↦ (hpr.2.choose_spec ℓ hℓ k u p q a heq).symm)
        μBar hμBar_mem hℓ j
  have hdev_eq : evalBehavioral t (Function.update bAvg i q) i =
      evalMixed t (deviate μBar i ν) i :=
    evalBehavioral_update_kuhnBehavioral_gen t hpr μBar hμBar_mem i q hq
  have hbAvg_dev (k : Fin 2) :
      evalMixed t (deviate μBar k (fun s ↦ ∏ u : I k, bAvg k u (s u))) k =
        evalMixed t μBar k := by
    rw [evalMixed_eq_leafSum, evalMixed_eq_leafSum]
    congr 1; refine List.map_congr_left fun ℓ hℓ ↦ ?_
    congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = k
    · subst hj
      have hact : activeSum (deviate μBar j (fun s ↦ ∏ u : I j, bAvg j u (s u))) j
            (ℓ.hist j) = activeSum (behavioralToMixed bAvg) j (ℓ.hist j) := by
        simp [activeSum, behavioralToMixed, deviate_same]
      rw [hact, activeSum_behavioralToMixed_eq bAvg j
        (fun u ↦ (kuhnBehavioral_mem_simplex hpr.2.choose hμBar_mem j u).2)
        (ℓ.hist j) (hpr.1 ℓ hℓ j)]
      exact histBehavWeight_kuhnBehavioral_eq t hpr.2.choose
        (fun ℓ hℓ k p q u a heq ↦ (hpr.2.choose_spec ℓ hℓ k u p q a heq).symm) μBar hμBar_mem hℓ j
    · simp only [activeSum]; exact sum_congr rfl fun s _ ↦ by rw [deviate_of_ne _ hj]
  have havg_zs :
      (∑ r ∈ range T, ((r : ℝ) + 1) * evalBehavioral t (b r) 0) / (tri T : ℝ) +
      (∑ r ∈ range T, ((r : ℝ) + 1) * evalBehavioral t (b r) 1) / (tri T : ℝ) = 0 := by
    rw [← add_div, ← sum_add_distrib]
    have h0 : ∑ r ∈ range T, ((r : ℝ) + 1) *
        (evalBehavioral t (b r) 0 + evalBehavioral t (b r) 1) = 0 :=
      sum_eq_zero fun r _ ↦ by rw [evalBehavioral_zeroSum_gen t hzs (b r), mul_zero]
    simp_rw [← mul_add]; rw [h0, zero_div]
  have hμBar_zs : evalMixed t μBar 0 + evalMixed t μBar 1 = 0 := evalMixed_zeroSum_gen t hzs μBar
  rw [hbAvg_eq, hdev_eq]
  by_cases hi : i = 0
  · subst hi
    have h0 := hreg_m 0 q hq
    have h1 := hreg_m 1 (bAvg 1) (fun u ↦ kuhnBehavioral_mem_simplex hpr.2.choose hμBar_mem 1 u)
    rw [hbAvg_dev 1] at h1
    dsimp only [ν] at *; linarith [add_le_add h0 h1]
  · have hi1 : i = 1 := by omega
    subst hi1
    have h1 := hreg_m 1 q hq
    have h0 := hreg_m 0 (bAvg 0) (fun u ↦ kuhnBehavioral_mem_simplex hpr.2.choose hμBar_mem 0 u)
    rw [hbAvg_dev 0] at h0
    dsimp only [ν] at *; linarith [add_le_add h0 h1]

private lemma cfNodeWeight_nonneg_gen [DecidableEq ι] [∀ j v, Fintype (A j v)] :
    ∀ (t' : GameTree ι I A) (_ : t'.ChanceValid) (i : ι) (u : I i) (cw' : ℝ)
      (ms' : List (Σ (j : ι) (v : I j), A j v)) (b : ∀ j (v : I j), A j v → ℝ),
      0 ≤ cw' → (∀ j v, b j v ∈ simplex (A j v)) →
      (∀ m ∈ ms', 0 ≤ cfMoveFactor i b m) →
      ∀ ν ∈ nodesAtAux i u t' cw' ms', 0 ≤ cfNodeWeight ν b := by
  intro t'
  induction t' with
  | terminal _ => intro _ _ _ _ _ _ _ _ _ _ hν; simp [nodesAtAux] at hν
  | chance _ prob next ih =>
    intro hcv i u cw' ms' b hcw hb hms ν hν
    simp only [nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν
    rcases hν with ⟨c, hν'⟩
    exact ih c (hcv.2.2 c) i u (cw' * prob c) ms' b (mul_nonneg hcw (hcv.1 c)) hb hms ν hν'
  | decision j v next ih =>
    intro hcv i u cw' ms' b hcw hb hms ν hν
    classical
    dsimp only [nodesAtAux] at hν
    have hms' (a : A j v) : ∀ m ∈ ms' ++ [⟨j, v, a⟩], 0 ≤ cfMoveFactor i b m := fun m hm ↦ by
      rcases List.mem_append.mp hm with hm | hm
      · exact hms m hm
      · simp only [List.mem_singleton] at hm; subst hm
        by_cases hj : j = i
        · subst hj; simp [cfMoveFactor]
        · simp [cfMoveFactor, hj, (hb j v).1 a]
    by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
    · have hji : j = i := congrArg Sigma.fst heq; subst hji
      have hvu : v = u := by cases heq; rfl
      subst hvu
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hν
      rcases List.mem_cons.mp hν with rfl | hν'
      · exact mul_nonneg hcw (List.prod_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩; exact hms m hm)
      · rw [List.mem_flatMap] at hν'
        obtain ⟨a, _, hν''⟩ := hν'
        exact ih a (hcv a) j v cw' _ b hcw hb (hms' a) ν hν''
    · simp only [heq, ↓reduceDIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and] at hν
      rcases hν with ⟨a, hν'⟩
      exact ih a (hcv a) i u cw' _ b hcw hb (hms' a) ν hν'

@[folklore, nolint taxonomy]
lemma cfActionLoss_abs_le_gen [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall) (hcv : t.ChanceValid)
    {i : ι} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ℓ ∈ t.leaves, |ℓ.loss i| ≤ M)
    (b : ∀ j (v : I j), A j v → ℝ) (hb : ∀ j v, b j v ∈ simplex (A j v))
    (u : I i) (a : A i u) :
    |cfActionLoss t i b u a| ≤ M := by
  have hle_eval : ∀ (t' : GameTree ι I A) (h' : ∀ j, List (Σ v : I j, A j v)),
      t'.ChanceValid → (∀ ℓ ∈ leavesAux t' h', |ℓ.loss i| ≤ M) →
      |evalBehavioral t' b i| ≤ M := by
    intro t'
    induction t' with
    | terminal loss =>
      intro h' _ hbd
      simpa [evalBehavioral] using hbd ⟨1, h', loss⟩ (by simp [leavesAux])
    | chance _ prob next ih =>
      intro h' hcv' hbd
      change |∑ c, prob c * evalBehavioral (next c) b i| ≤ M
      calc |∑ c, prob c * evalBehavioral (next c) b i|
          ≤ ∑ c, |prob c * evalBehavioral (next c) b i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ c, prob c * M := sum_le_sum fun c _ ↦ by
            rw [abs_mul, abs_of_nonneg (hcv'.1 c)]
            exact mul_le_mul_of_nonneg_left
              (ih c h' (hcv'.2.2 c) (fun ℓ hℓ ↦ hbd ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩ (by
                simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and, List.mem_map]
                exact ⟨c, ℓ, hℓ, rfl⟩))) (hcv'.1 c)
        _ = M := by rw [← sum_mul, hcv'.2.1, one_mul]
    | decision j v next ih =>
      intro h' hcv' hbd
      change |∑ a', b j v a' * evalBehavioral (next a') b i| ≤ M
      calc |∑ a', b j v a' * evalBehavioral (next a') b i|
          ≤ ∑ a', |b j v a' * evalBehavioral (next a') b i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ a', b j v a' * M := sum_le_sum fun a' _ ↦ by
            rw [abs_mul, abs_of_nonneg ((hb j v).1 a')]
            exact mul_le_mul_of_nonneg_left
              (ih a' (Function.update h' j (h' j ++ [⟨v, a'⟩])) (hcv' a') (fun ℓ hℓ ↦ hbd ℓ (by
                simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and]
                exact ⟨a', hℓ⟩))) ((hb j v).1 a')
        _ = M := by rw [← sum_mul, (hb j v).2, one_mul]
  have hleaf_hist : ∀ (t' : GameTree ι I A) (h' : ∀ j, List (Σ v : I j, A j v)) (cw' : ℝ)
      (ms' : List (Σ (j : ι) (v : I j), A j v)) (ν : DecisionNode ι I A i u),
      (∀ j, playerHist j ms' = h' j) →
      ν ∈ nodesAtAux i u t' cw' ms' →
      ∃ ℓ ∈ leavesAux t' h', ∃ q, ℓ.hist i = playerHist i ν.moves ++ ⟨u, a⟩ :: q := by
    intro t'
    induction t' with
    | terminal _ => intro _ _ _ _ _ hν; simp [nodesAtAux] at hν
    | chance _ prob next ih =>
      intro h' cw' ms' ν hms hν
      simp only [nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν
      rcases hν with ⟨c, hν'⟩
      obtain ⟨ℓ, hℓ, q, hq⟩ := ih c h' (cw' * prob c) ms' ν hms hν'
      exact ⟨⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩, by
        simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
          List.mem_map]; exact ⟨c, ℓ, hℓ, rfl⟩, q, hq⟩
    | decision j v next ih =>
      intro h' cw' ms' ν hms hν
      classical
      dsimp only [nodesAtAux] at hν
      have hupd (a' : A j v) : ∀ k, playerHist k (ms' ++ [⟨j, v, a'⟩]) =
          Function.update h' j (h' j ++ [⟨v, a'⟩]) k := fun k ↦ by
        rw [playerHist_append]
        by_cases hk : k = j
        · subst hk; rw [Function.update_self, hms k, playerHist_singleton_self]
        · rw [Function.update_of_ne hk, hms k, playerHist_singleton_of_ne (Ne.symm hk),
            List.append_nil]
      by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
      · have hji : j = i := congrArg Sigma.fst heq; subst hji
        have hvu : v = u := by cases heq; rfl
        subst hvu
        simp only [↓reduceDIte, List.mem_cons, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          true_and] at hν
        rcases hν with rfl | ⟨a', hν'⟩
        · have hne : ∃ ℓ, ℓ ∈ leavesAux (next a) (Function.update h' j (h' j ++ [⟨v, a⟩])) := by
            have hex : ∀ (s : GameTree ι I A) (hs : ∀ k, List (Σ w : I k, A k w)),
                ∃ ℓ, ℓ ∈ leavesAux s hs := by
              intro s; induction s with
              | terminal loss => intro hs; exact ⟨⟨1, hs, loss⟩, by simp [leavesAux]⟩
              | chance _ prob nxt ihs =>
                intro hs
                obtain ⟨ℓ, hℓ⟩ := ihs 0 hs
                refine ⟨⟨prob 0 * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩, ?_⟩
                simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and, List.mem_map]
                exact ⟨0, ℓ, hℓ, rfl⟩
              | decision j' v' nxt ihs =>
                intro hs
                let a0 : A j' v' := Classical.arbitrary _
                obtain ⟨ℓ, hℓ⟩ := ihs a0 (Function.update hs j' (hs j' ++ [⟨v', a0⟩]))
                exact ⟨ℓ, by
                  simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                    true_and]; exact ⟨a0, hℓ⟩⟩
            exact hex (next a) _
          have hsuf : ∀ (s : GameTree ι I A) (hs : ∀ k, List (Σ w : I k, A k w))
              (ℓ : Leaf ι I A), ℓ ∈ leavesAux s hs → ∃ q, ℓ.hist j = hs j ++ q := by
            intro s; induction s with
            | terminal _ =>
              intro hs ℓ hℓ; simp only [leavesAux, List.mem_singleton] at hℓ
              subst hℓ; exact ⟨[], by simp⟩
            | chance _ prob nxt ihs =>
              intro hs ℓ hℓ
              simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and, List.mem_map] at hℓ
              rcases hℓ with ⟨c, ℓ', hℓ', rfl⟩
              exact ihs c hs ℓ' hℓ'
            | decision j' v' nxt ihs =>
              intro hs ℓ hℓ
              simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and] at hℓ
              rcases hℓ with ⟨a', hℓ'⟩
              obtain ⟨q, hq⟩ := ihs a' (Function.update hs j' (hs j' ++ [⟨v', a'⟩])) ℓ hℓ'
              by_cases hj' : j' = j
              · subst hj'; rw [Function.update_self, List.append_assoc] at hq
                exact ⟨[⟨v', a'⟩] ++ q, hq⟩
              · rw [Function.update_of_ne (Ne.symm hj')] at hq; exact ⟨q, hq⟩
          obtain ⟨ℓ, hℓ⟩ := hne
          obtain ⟨q, hq⟩ := hsuf (next a) _ ℓ hℓ
          rw [Function.update_self, List.append_assoc] at hq
          refine ⟨ℓ, by
            simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
            exact ⟨a, hℓ⟩, q, ?_⟩
          simpa [hms j] using hq
        · obtain ⟨ℓ, hℓ, q, hq⟩ := ih a' _ cw' _ ν (hupd a') hν'
          exact ⟨ℓ, by
            simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
            exact ⟨a', hℓ⟩, q, hq⟩
      · simp only [heq, ↓reduceDIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          true_and] at hν
        rcases hν with ⟨a', hν'⟩
        obtain ⟨ℓ, hℓ, q, hq⟩ := ih a' _ cw' _ ν (hupd a') hν'
        exact ⟨ℓ, by
          simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
          exact ⟨a', hℓ⟩, q, hq⟩
  by_cases hnil : nodesAt t i u = []
  · simp [cfActionLoss, hnil, hM]
  · obtain ⟨ν₀, hν₀⟩ := List.exists_mem_of_ne_nil (nodesAt t i u) hnil
    have hhist_eq (ν : DecisionNode ι I A i u) (hν : ν ∈ nodesAt t i u) :
        playerHist i ν.moves = hpr.2.choose i u ∧ ((hpr.2.choose i u).map Sigma.fst).Nodup := by
      obtain ⟨ℓ, hℓ, q, hq⟩ := hleaf_hist t (fun _ ↦ []) 1 [] ν (fun _ ↦ rfl) hν
      have hp := hpr.2.choose_spec ℓ hℓ i u (playerHist i ν.moves) q a hq
      have hnd := hpr.1 ℓ hℓ i
      rw [hq, List.map_append, List.nodup_append] at hnd
      exact ⟨hp, hp ▸ hnd.1⟩
    have hnd : ((hpr.2.choose i u).map Sigma.fst).Nodup := (hhist_eq ν₀ hν₀).2
    classical
    let σ : ∀ v : I i, A i v → ℝ := fun v c ↦
      if h : ∃ p ∈ hpr.2.choose i u, p.1 = v then
        if (h.choose_spec.2 ▸ h.choose.2 : A i v) = c then 1 else 0
      else if c = Classical.arbitrary (A i v) then 1 else 0
    have hσ_mem (v : I i) : σ v ∈ simplex (A i v) := by
      refine mem_simplex.mpr ⟨fun c ↦ by dsimp [σ]; split_ifs <;> norm_num, ?_⟩
      dsimp [σ]
      by_cases h : ∃ p ∈ hpr.2.choose i u, p.1 = v
      · simp [h]
      · simp [h]
    have hσ_prod : ((hpr.2.choose i u).map fun p ↦ σ p.1 p.2).prod = 1 := by
      refine List.prod_eq_one fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hex : ∃ q ∈ hpr.2.choose i u, q.1 = p.1 := ⟨p, hp, rfl⟩
      dsimp [σ]; rw [dite_eq_left hex]
      have huniq : ∀ (L : List (Σ v : I i, A i v)), (L.map Sigma.fst).Nodup →
          ∀ q₁ ∈ L, ∀ q₂ ∈ L, q₁.1 = q₂.1 → q₁ = q₂ := by
        intro L; induction L with
        | nil => intro _ _ h; cases h
        | cons r L ihL =>
          intro hL q₁ hq₁ q₂ hq₂ heq
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hL
          rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;>
            rcases List.mem_cons.mp hq₂ with rfl | hq₂'
          · rfl
          · exact absurd ⟨q₂, hq₂', heq.symm⟩ hL.1
          · exact absurd ⟨q₁, hq₁', heq⟩ hL.1
          · exact ihL hL.2 q₁ hq₁' q₂ hq₂' heq
      have hqp : hex.choose = p := huniq _ hnd _ hex.choose_spec.1 p hp hex.choose_spec.2
      have hcast_eq : ∀ {x y : Σ v : I i, A i v} (hxy : x = y) (h1 : x.1 = y.1),
          (h1 ▸ x.2 : A i y.1) = y.2 := by
        intro x y hxy h1; cases hxy; rfl
      have : (hex.choose_spec.2 ▸ hex.choose.2 : A i p.1) = p.2 :=
        hcast_eq hqp hex.choose_spec.2
      simp [this]
    have hcf_sum_le : ((nodesAt t i u).map fun ν ↦ cfNodeWeight ν b).sum ≤ 1 := by
      have hupd_mem : ∀ j v, Function.update b i σ j v ∈ simplex (A j v) := fun j v ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hσ_mem v
        · rw [Function.update_of_ne hj]; exact hb j v
      have hcongr : (nodesAt t i u).map (fun ν ↦ cfNodeWeight ν b) =
          (nodesAt t i u).map (fun ν ↦ nodeWeight ν (Function.update b i σ)) :=
        List.map_congr_left fun ν hν ↦ by
          rw [nodeWeight_update_eq_cfNodeWeight_mul_selfNodeWeight,
            selfNodeWeight_eq_prod_playerHist, (hhist_eq ν hν).1, hσ_prod, mul_one]
      rw [hcongr]
      have hreach : ∀ (t' : GameTree ι I A) (cw' : ℝ)
          (ms' : List (Σ (j : ι) (v : I j), A j v)) (b' : ∀ j (v : I j), A j v → ℝ),
          t'.NoRepeat → t'.ChanceValid → 0 ≤ cw' →
          (∀ j v, b' j v ∈ simplex (A j v)) →
          (∀ m ∈ ms', 0 ≤ b' m.1 m.2.1 m.2.2) →
          ((nodesAtAux i u t' cw' ms').map fun ν ↦ nodeWeight ν b').sum ≤
            cw' * (ms'.map fun m ↦ b' m.1 m.2.1 m.2.2).prod := by
        intro t'; induction t' with
        | terminal _ =>
          intro cw' ms' b' _ _ hcw _ hms
          simp only [nodesAtAux, List.map_nil, List.sum_nil]
          exact mul_nonneg hcw (List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩; exact hms m hm)
        | chance c_num prob next ih =>
          intro cw' ms' b' hnr hcv' hcw hb' hms
          have hflat : ∀ (L : List (Fin (c_num + 1))),
              ((L.flatMap fun c ↦ nodesAtAux i u (next c) (cw' * prob c) ms').map
                fun ν ↦ nodeWeight ν b').sum ≤
              (L.map prob).sum * (cw' * (ms'.map fun m ↦ b' m.1 m.2.1 m.2.2).prod) := by
            intro L; induction L with
            | nil => simp
            | cons c L ihL =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, add_mul]
              linarith [ih c (cw' * prob c) ms' b' (hnr c) (hcv'.2.2 c)
                (mul_nonneg hcw (hcv'.1 c)) hb' hms, ihL]
          have htot := hflat Finset.univ.toList
          have hps : (Finset.univ.toList.map prob).sum = 1 := by
            simpa [Finset.sum_toList] using hcv'.2.1
          rw [hps, one_mul] at htot; exact htot
        | decision j v next ih =>
          intro cw' ms' b' hnr hcv' hcw hb' hms
          classical
          have hnoVisit_nil : ∀ (s : GameTree ι I A) (cw'' : ℝ) (ms'' : List _),
              s.NoVisit i u → nodesAtAux i u s cw'' ms'' = [] := by
            intro s; induction s with
            | terminal _ => intro _ _ _; rfl
            | chance _ _ nxt ihs =>
              intro cw'' ms'' hnv
              simp only [nodesAtAux, List.flatMap_eq_nil_iff]
              intro c _; exact ihs c _ _ (hnv c)
            | decision j' v' nxt ihs =>
              intro cw'' ms'' hnv
              have hne : (⟨j', v'⟩ : Σ k, I k) ≠ ⟨i, u⟩ := by
                intro h; exact hnv.1 h
              simp only [nodesAtAux, hne, ↓reduceDIte, List.flatMap_eq_nil_iff]
              intro a' _; exact ihs a' _ _ (hnv.2 a')
          by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
          · have hji : j = i := congrArg Sigma.fst heq; subst hji
            have hvu : v = u := by cases heq; rfl
            subst hvu
            simp only [nodesAtAux, ↓reduceDIte, List.map_cons, List.sum_cons]
            have hfn : (Finset.univ.toList.flatMap fun a' : A j v ↦
                nodesAtAux j v (next a') cw' (ms' ++ [⟨j, v, a'⟩])) = [] := by
              rw [List.flatMap_eq_nil_iff]; intro a' _
              exact hnoVisit_nil (next a') _ _ (hnr.1 a')
            rw [hfn, List.map_nil, List.sum_nil, add_zero]; exact le_rfl
          · simp only [nodesAtAux, heq, ↓reduceDIte]
            have hflat : ∀ (L : List (A j v)),
                ((L.flatMap fun a' : A j v ↦
                  nodesAtAux i u (next a') cw' (ms' ++ [⟨j, v, a'⟩])).map
                  fun ν ↦ nodeWeight ν b').sum ≤
                (L.map (b' j v)).sum * (cw' * (ms'.map fun m ↦ b' m.1 m.2.1 m.2.2).prod) := by
              intro L; induction L with
              | nil => simp
              | cons a' L ihL =>
                simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, add_mul]
                have hms' : ∀ m ∈ ms' ++ [⟨j, v, a'⟩], 0 ≤ b' m.1 m.2.1 m.2.2 := fun m hm ↦ by
                  rcases List.mem_append.mp hm with hm | hm
                  · exact hms m hm
                  · simp only [List.mem_singleton] at hm; subst hm
                    exact (hb' j v).1 a'
                have ha := ih a' cw' (ms' ++ [⟨j, v, a'⟩]) b' (hnr.2 a') (hcv' a') hcw hb' hms'
                simp only [List.map_append, List.prod_append, List.map_singleton,
                  List.prod_singleton] at ha
                linarith [ha, ihL]
            have htot := hflat Finset.univ.toList
            have hsum1 : (Finset.univ.toList.map (b' j v)).sum = 1 := by
              simpa [Finset.sum_toList] using (hb' j v).2
            rw [hsum1, one_mul] at htot; exact htot
      simpa [nodesAt] using hreach t 1 [] (Function.update b i σ)
        (noRepeat_of_isPerfectRecall hpr) hcv zero_le_one hupd_mem
        (fun _ hm ↦ absurd hm List.not_mem_nil)
    have hcont_bd : ∀ ν ∈ nodesAt t i u, |evalBehavioral (ν.cont a) b i| ≤ M := by
      intro ν hν
      have hsub : ∀ (t' : GameTree ι I A) (h' : ∀ j, List (Σ v : I j, A j v)) (cw' : ℝ)
          (ms' : List (Σ (j : ι) (v : I j), A j v)),
          t'.ChanceValid → (∀ ℓ ∈ leavesAux t' h', |ℓ.loss i| ≤ M) →
          ν ∈ nodesAtAux i u t' cw' ms' → |evalBehavioral (ν.cont a) b i| ≤ M := by
        intro t'; induction t' with
        | terminal _ => intro _ _ _ _ _ hν'; simp [nodesAtAux] at hν'
        | chance _ prob next ih =>
          intro h' cw' ms' hcv' hbd' hν'
          simp only [nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
            true_and] at hν'
          rcases hν' with ⟨c, hν'⟩
          exact ih c h' (cw' * prob c) ms' (hcv'.2.2 c) (fun ℓ hℓ ↦
            hbd' ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩ (by
              simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and, List.mem_map]; exact ⟨c, ℓ, hℓ, rfl⟩)) hν'
        | decision j v next ih =>
          intro h' cw' ms' hcv' hbd' hν'
          classical
          dsimp only [nodesAtAux] at hν'
          have hnxt (a' : A j v) (hν'' : ν ∈ nodesAtAux i u (next a') cw' (ms' ++ [⟨j, v, a'⟩])) :
              |evalBehavioral (ν.cont a) b i| ≤ M :=
            ih a' (Function.update h' j (h' j ++ [⟨v, a'⟩])) cw' _ (hcv' a') (fun ℓ hℓ ↦ hbd' ℓ (by
              simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and]; exact ⟨a', hℓ⟩)) hν''
          by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
          · have hji : j = i := congrArg Sigma.fst heq; subst hji
            have hvu : v = u := by cases heq; rfl
            subst hvu
            rw [dite_eq_left_of_eq_true (eq_true rfl)] at hν'
            rcases List.mem_cons.mp hν' with rfl | hν''
            · dsimp only [castAction_rfl]
              exact hle_eval (next a) (Function.update h' j (h' j ++ [⟨v, a⟩])) (hcv' a)
                (fun ℓ hℓ ↦ hbd' ℓ (by
                  simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                    true_and]; exact ⟨a, hℓ⟩))
            · rw [List.mem_flatMap] at hν''
              obtain ⟨a', _, hν'''⟩ := hν''
              exact hnxt a' hν'''
          · simp only [heq, ↓reduceDIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
              true_and] at hν'
            rcases hν' with ⟨a', hν''⟩; exact hnxt a' hν''
      exact hsub t (fun _ ↦ []) 1 [] hcv hbound hν
    have hnn : ∀ ν ∈ nodesAt t i u, 0 ≤ cfNodeWeight ν b := fun ν hν ↦
      cfNodeWeight_nonneg_gen t hcv i u 1 [] b zero_le_one hb
        (fun _ hm ↦ absurd hm List.not_mem_nil) ν hν
    have habs : ∀ L : List (DecisionNode ι I A i u),
        (∀ ν ∈ L, 0 ≤ cfNodeWeight ν b) →
        (∀ ν ∈ L, |evalBehavioral (ν.cont a) b i| ≤ M) →
        |(L.map fun ν ↦ cfNodeWeight ν b * evalBehavioral (ν.cont a) b i).sum| ≤
          (L.map fun ν ↦ cfNodeWeight ν b).sum * M := by
      intro L hnn' hbd'
      induction L with
      | nil => simp
      | cons ν L ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        have h1 : |cfNodeWeight ν b * evalBehavioral (ν.cont a) b i| ≤ cfNodeWeight ν b * M := by
          rw [abs_mul, abs_of_nonneg (hnn' ν List.mem_cons_self)]
          exact mul_le_mul_of_nonneg_left (hbd' ν List.mem_cons_self)
            (hnn' ν List.mem_cons_self)
        exact (abs_add_le _ _).trans (add_le_add h1
          (ih (fun x hx ↦ hnn' x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hbd' x (List.mem_cons_of_mem _ hx))))
    exact (habs (nodesAt t i u) hnn hcont_bd).trans
      ((mul_le_mul_of_nonneg_right hcf_sum_le hM).trans_eq (one_mul M))

end Helpers

section CFRPlus

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- **CFR+ cumulative regret accumulator (`11.09`, `[tammelin2014]`).**
Same as `cfrState`, except cumulative counterfactual regrets are clipped below zero at every
iteration (`max(R + r, 0)`), matching Regret Matching+. -/
noncomputable def cfrPlusState [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) : ℕ → ∀ j (v : I j), A j v → ℝ :=
  Nat.rec (fun _ _ _ ↦ 0) fun _ R j v a ↦
    let b : ∀ k (w : I k), A k w → ℝ := fun k w ↦ posPartSimplexNormalize (R k w)
    max (R j v a + ((∑ c, b j v c * cfActionLoss t j b v c) - cfActionLoss t j b v a)) 0

/-- Behavioral strategy profile produced by CFR+ at round `s`. -/
noncomputable def cfrPlusStrategy [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) : A j v → ℝ :=
  posPartSimplexNormalize (cfrPlusState t s j v)

@[folklore, nolint taxonomy]
lemma cfrPlusStrategy_mem [DecidableEq ι] [∀ j v, Fintype (A j v)] [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) :
    cfrPlusStrategy t s j v ∈ simplex (A j v) :=
  posPartSimplexNormalize_mem _

@[folklore, nolint taxonomy]
lemma cfrPlusState_nonneg [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) (a : A j v) :
    0 ≤ cfrPlusState t s j v a := by
  cases s with
  | zero => simp [cfrPlusState]
  | succ s => exact le_max_right _ _

@[folklore, nolint taxonomy]
lemma cfrPlusState_eq_regretMatchingPlusState [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) :
    cfrPlusState t s j v =
      regretMatchingPlusState (fun r a ↦ cfActionLoss t j (cfrPlusStrategy t r) v a) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    funext a
    change max (cfrPlusState t s j v a +
        ((∑ c, cfrPlusStrategy t s j v c * cfActionLoss t j (cfrPlusStrategy t s) v c) -
          cfActionLoss t j (cfrPlusStrategy t s) v a)) 0 =
      max (regretMatchingPlusState (fun r a ↦ cfActionLoss t j (cfrPlusStrategy t r) v a) s a +
        ((∑ c, regretMatchingPlusStrategy
            (fun r a ↦ cfActionLoss t j (cfrPlusStrategy t r) v a) s c *
              cfActionLoss t j (cfrPlusStrategy t s) v c) -
          cfActionLoss t j (cfrPlusStrategy t s) v a)) 0
    have hstrat : cfrPlusStrategy t s j v =
        regretMatchingPlusStrategy (fun r a ↦ cfActionLoss t j (cfrPlusStrategy t r) v a) s := by
      dsimp only [cfrPlusStrategy, regretMatchingPlusStrategy]; rw [ih]
    rw [ih, hstrat]

@[folklore, nolint taxonomy]
lemma cfrPlusStrategy_eq_regretMatchingPlusStrategy [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) :
    cfrPlusStrategy t s j v =
      regretMatchingPlusStrategy (fun r a ↦ cfActionLoss t j (cfrPlusStrategy t r) v a) s := by
  dsimp only [cfrPlusStrategy, regretMatchingPlusStrategy]
  rw [cfrPlusState_eq_regretMatchingPlusState]

/-- Sharp RM+ **Abel summation inequality**: because `R_r ≥ 0` under positive-regret thresholding,
the linearly weighted cumulative regret satisfies `∑_{r < T} (r + 1) r_r ≤ T * R_T`. -/
private lemma linear_weighted_regret_le_mul_rmPlusState {α : Type*} [Fintype α]
    (ℓ : ℕ → α → ℝ) (T : ℕ) (a : α) :
    ∑ r ∈ range T, ((r : ℝ) + 1) *
        ((∑ b, regretMatchingPlusStrategy ℓ r b * ℓ r b) - ℓ r a) ≤
      (T : ℝ) * regretMatchingPlusState ℓ T a := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    have hnn : 0 ≤ regretMatchingPlusState ℓ T a := by
      cases T with
      | zero => simp [regretMatchingPlusState]
      | succ T => exact le_max_right _ _
    have hstep : regretMatchingPlusState ℓ T a +
        ((∑ b, regretMatchingPlusStrategy ℓ T b * ℓ T b) - ℓ T a) ≤
        regretMatchingPlusState ℓ (T + 1) a := le_max_left _ 0
    have h1 : (T : ℝ) * regretMatchingPlusState ℓ T a ≤
        ((T : ℝ) + 1) * regretMatchingPlusState ℓ T a := by nlinarith
    have h2 : ((T : ℝ) + 1) * (regretMatchingPlusState ℓ T a +
        ((∑ b, regretMatchingPlusStrategy ℓ T b * ℓ T b) - ℓ T a)) ≤
        ((T : ℝ) + 1) * regretMatchingPlusState ℓ (T + 1) a :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    push_cast; linarith

/-- **Reach-weighted linearly averaged CFR+ behavioral strategy (`11.09`, `[tammelin2014]`).**
Applies Kuhn's construction to the linearly weighted empirical mixed strategy `linearAvgMixed`
(giving round `r` weight `r + 1`). -/
noncomputable def cfrPlusLinearAvgBehavioral [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (prior : ∀ i, I i → List (Σ u : I i, A i u))
    (t : GameTree ι I A) (T : ℕ) : ∀ i (u : I i), A i u → ℝ :=
  kuhnBehavioral prior (linearAvgMixed (cfrPlusStrategy t) T)

/-- **CFR+ cumulative regret bound (`11.09`, `[tammelin2014]`).**
Replacing regret matching by Regret Matching+ at every information set preserves the exact
`∑ u, (2 * M) * √(|A i u| * T)` cumulative full behavioral regret bound.

This differs from `[tammelin2014]` Theorem 2 by stating the explicit finite-horizon uniform
action-loss range bound `2 * M` directly on `GameTree` with `posPartSimplexNormalize`. -/
@[main_result, cite tammelin2014 "Theorem 2 (CFR+ regret bound)" (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "sum_u 2*M * sqrt(|A_u| * T)")]
theorem cfr_plus_regret_matching_rate [DecidableEq ι] (i : ι) [Fintype (I i)]
    [∀ j v, Fintype (A j v)] [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall) (hcv : t.ChanceValid)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ℓ ∈ t.leaves, |ℓ.loss i| ≤ M)
    (q : ∀ u : I i, A i u → ℝ) (hq : ∀ u, q u ∈ simplex (A i u)) (T : ℕ) :
    ∑ r ∈ range T, (evalBehavioral t (cfrPlusStrategy t r) i -
        evalBehavioral t (Function.update (cfrPlusStrategy t r) i q) i) ≤
      ∑ u : I i, (2 * M) * Real.sqrt ((Fintype.card (A i u) : ℝ) * T) := by
  have hdecomp := cfr_regret_decomposition i t hpr (cfrPlusStrategy t) q hq T
  refine hdecomp.trans (sum_le_sum fun u _ ↦ ?_)
  refine sup'_le univ_nonempty _ fun a _ ↦ ?_
  refine max_le ?_ (by positivity)
  let ℓ_u : ℕ → A i u → ℝ := fun r c ↦ cfActionLoss t i (cfrPlusStrategy t r) u c
  have hdiff (r : ℕ) (c d : A i u) : |ℓ_u r c - ℓ_u r d| ≤ 2 * M := by
    have hc := cfActionLoss_abs_le_gen t hpr hcv hM hbound (cfrPlusStrategy t r)
      (cfrPlusStrategy_mem t r) u c
    have hd := cfActionLoss_abs_le_gen t hpr hcv hM hbound (cfrPlusStrategy t r)
      (cfrPlusStrategy_mem t r) u d
    linarith [abs_sub (ℓ_u r c) (ℓ_u r d)]
  have hrm := regretMatchingPlus_external_regret_le ℓ_u (by linarith) hdiff T a
  simpa [ℓ_u, cfrPlusStrategy_eq_regretMatchingPlusStrategy] using hrm

/-- **CFR+ with linear averaging converges to zero-sum Nash equilibrium at rate `O(1/√T)`
(`11.09`, `[tammelin2014]`).**
In any two-player zero-sum perfect-recall extensive-form game with terminal losses in `[-M, M]`,
the reach-weighted **linearly averaged** CFR+ profile `cfrPlusLinearAvgBehavioral` (weighting
iteration `r` by `r + 1`) is an `(∑ k, ∑ u, 4 * M * √|A k u|) / √T`-approximate behavioral Nash
equilibrium.

This differs from `[tammelin2014]` Theorem 2 by combining the exact RM+ nonnegativity Abel
summation bound `∑_{r < T} (r + 1) r_r ≤ T * R_T^+` with `cfr_regret_decomposition` via the
triangular repetition sequence `triIdx`. -/
@[main_result, cite tammelin2014 "Theorem 2 (CFR+ linear averaging Nash convergence)"
    (relation := adapted),
  convergence (problem := convexConcave) (algorithm := betterResponse) (mode := ergodic)
    (rate := "O(1/sqrt(T))")]
theorem cfr_plus_linear_avg_nash_gap_rate {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)] [∀ j (v : I j), Nonempty (A j v)]
    (t : GameTree (Fin 2) I A) (hpr : t.IsPerfectRecall) (hcv : t.ChanceValid)
    (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ℓ ∈ t.leaves, ∀ i, |ℓ.loss i| ≤ M)
    {T : ℕ} (hT : 0 < T) :
    let bAvg := cfrPlusLinearAvgBehavioral hpr.2.choose t T
    (∀ i u, bAvg i u ∈ simplex (A i u)) ∧
      ∀ (i : Fin 2) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
        evalBehavioral t bAvg i - evalBehavioral t (Function.update bAvg i q) i ≤
          (∑ k : Fin 2, ∑ u : I k, (4 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) /
            Real.sqrt T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have htri_pos : (0 : ℝ) < tri T := Nat.cast_pos.mpr (tri_pos hT)
  have htri_ge : (T : ℝ) * (T : ℝ) / 2 ≤ (tri T : ℝ) := by
    have h2 : (T : ℝ) * ((T : ℝ) + 1) = 2 * (tri T : ℝ) := by
      have hdiv : 2 * tri T = T * (T + 1) := by
        dsimp only [tri]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self T).two_dvd
      have hdivR : (2 : ℝ) * (tri T : ℝ) = (T : ℝ) * ((T : ℝ) + 1) := by exact_mod_cast hdiv
      linarith
    nlinarith
  have hreg (k : Fin 2) (q_k : ∀ u : I k, A k u → ℝ) (hqk : ∀ u, q_k u ∈ simplex (A k u)) :
      (∑ r ∈ range T, ((r : ℝ) + 1) * (evalBehavioral t (cfrPlusStrategy t r) k -
        evalBehavioral t (Function.update (cfrPlusStrategy t r) k q_k) k)) / (tri T : ℝ) ≤
      (∑ u : I k, (4 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T := by
    have hdecomp := cfr_regret_decomposition k t hpr (fun s ↦ cfrPlusStrategy t (triIdx s))
      q_k hqk (tri T)
    rw [sum_range_tri_comp_real
      (fun r ↦ evalBehavioral t (cfrPlusStrategy t r) k -
        evalBehavioral t (Function.update (cfrPlusStrategy t r) k q_k) k) T] at hdecomp
    have hsum_bd : ∑ r ∈ range T, ((r : ℝ) + 1) * (evalBehavioral t (cfrPlusStrategy t r) k -
          evalBehavioral t (Function.update (cfrPlusStrategy t r) k q_k) k) ≤
        ∑ u : I k, (T : ℝ) * ((2 * M) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T)) := by
      refine hdecomp.trans (sum_le_sum fun u _ ↦ ?_)
      refine sup'_le univ_nonempty _ fun a _ ↦ ?_
      rw [sum_range_tri_comp_real (fun r ↦
        (∑ c : A k u, cfrPlusStrategy t r k u c * cfActionLoss t k (cfrPlusStrategy t r) u c) -
          cfActionLoss t k (cfrPlusStrategy t r) u a) T]
      refine max_le ?_ (by positivity)
      let ℓ_u : ℕ → A k u → ℝ := fun r c ↦ cfActionLoss t k (cfrPlusStrategy t r) u c
      have hdiff (r : ℕ) (c d : A k u) : |ℓ_u r c - ℓ_u r d| ≤ 2 * M := by
        have hc := cfActionLoss_abs_le_gen t hpr hcv hM (fun ℓ hℓ ↦ hbound ℓ hℓ k)
          (cfrPlusStrategy t r) (cfrPlusStrategy_mem t r) u c
        have hd := cfActionLoss_abs_le_gen t hpr hcv hM (fun ℓ hℓ ↦ hbound ℓ hℓ k)
          (cfrPlusStrategy t r) (cfrPlusStrategy_mem t r) u d
        linarith [abs_sub (ℓ_u r c) (ℓ_u r d)]
      have habel := linear_weighted_regret_le_mul_rmPlusState ℓ_u T a
      have hRM_bd : regretMatchingPlusState ℓ_u T a ≤
          (2 * M) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T) := by
        -- Prove directly from `regretMatchingPlus_external_regret_le`? Wait, we need `R_T ≤ ...`:
        -- Actually `linear_weighted_regret_le_mul_rmPlusState` gives `T * R_T`, so prove `R_T`
        -- bound directly using the exact RM+ potential lemma in 10 lines!
        have hpot : ∀ r, ∑ c, regretMatchingPlusState ℓ_u (r + 1) c ^ 2 ≤
            ∑ c, regretMatchingPlusState ℓ_u r c ^ 2 +
              (Fintype.card (A k u) : ℝ) * (2 * M) ^ 2 := by
          intro r
          let x := regretMatchingPlusStrategy ℓ_u r
          let Q := regretMatchingPlusState ℓ_u r
          let d : A k u → ℝ := fun c ↦ (∑ b, x b * ℓ_u r b) - ℓ_u r c
          have hQnn (c : A k u) : 0 ≤ Q c := by
            cases r with
            | zero => simp [Q, regretMatchingPlusState]
            | succ r => exact le_max_right _ _
          have hmax (c : A k u) : max (Q c) 0 = Q c := max_eq_left (hQnn c)
          have horth : ∑ c, Q c * d c = 0 := by
            by_cases hpos : 0 < ∑ b, max (Q b) 0
            · have hx_eq (c : A k u) : x c = Q c / ∑ b, Q b := by
                have hS_ne : ∑ b, Q b ≠ 0 := (show 0 < ∑ b, Q b by simpa [hmax] using hpos).ne'
                change posPartSimplexNormalize Q c = _
                simp [posPartSimplexNormalize, hmax, hS_ne]
              have hS_pos : 0 < ∑ b, Q b := by simpa [hmax] using hpos
              simp only [d, mul_sub, sum_sub_distrib, ← sum_mul, hx_eq]
              have : ∑ b, (Q b / ∑ e, Q e) * ℓ_u r b = (∑ b, Q b * ℓ_u r b) / ∑ e, Q e := by
                rw [Finset.sum_div]; exact sum_congr rfl fun b _ ↦ by ring
              rw [this]; field_simp [hS_pos.ne']; ring
            · have hS0 : ∑ b, Q b = 0 := le_antisymm (by simpa [hmax] using not_lt.mp hpos)
                (sum_nonneg fun b _ ↦ hQnn b)
              have hQ0 (c : A k u) : Q c = 0 :=
                (sum_eq_zero_iff_of_nonneg fun b _ ↦ hQnn b).mp hS0 c (mem_univ c)
              simp [hQ0]
          have hd_sq : ∑ c, d c ^ 2 ≤ (Fintype.card (A k u) : ℝ) * (2 * M) ^ 2 := by
            calc ∑ c, d c ^ 2
                ≤ ∑ _c : A k u, (2 * M) ^ 2 := sum_le_sum fun c _ ↦ by
                  have hmem := regretMatchingPlusStrategy_mem ℓ_u r
                  have hle : |d c| ≤ 2 * M := by
                    have hsum1 : ∑ b, x b * ℓ_u r b - ℓ_u r c = ∑ b, x b * (ℓ_u r b - ℓ_u r c) := by
                      calc ∑ b, x b * ℓ_u r b - ℓ_u r c
                          = ∑ b, x b * ℓ_u r b - (∑ b, x b) * ℓ_u r c := by rw [hmem.2, one_mul]
                        _ = ∑ b, x b * (ℓ_u r b - ℓ_u r c) := by
                            rw [sum_mul, ← sum_sub_distrib]
                            exact sum_congr rfl fun b _ ↦ by ring
                    rw [show d c = ∑ b, x b * (ℓ_u r b - ℓ_u r c) from hsum1]
                    calc |∑ b, x b * (ℓ_u r b - ℓ_u r c)|
                        ≤ ∑ b, |x b * (ℓ_u r b - ℓ_u r c)| := abs_sum_le_sum_abs _ _
                      _ ≤ ∑ b, x b * (2 * M) := sum_le_sum fun b _ ↦ by
                          rw [abs_mul, abs_of_nonneg (hmem.1 b)]
                          exact mul_le_mul_of_nonneg_left (hdiff r b c)
                            (hmem.1 b)
                      _ = 2 * M := by rw [← sum_mul, hmem.2, one_mul]
                  exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
              _ = (Fintype.card (A k u) : ℝ) * (2 * M) ^ 2 := by simp
          calc ∑ c, regretMatchingPlusState ℓ_u (r + 1) c ^ 2
              = ∑ c, max (Q c + d c) 0 ^ 2 := rfl
            _ ≤ ∑ c, (Q c + d c) ^ 2 := sum_le_sum fun c _ ↦ by
                have hQ0 := hQnn c
                by_cases h : 0 ≤ Q c + d c
                · rw [max_eq_left h]
                · rw [max_eq_right (not_le.mp h).le]; nlinarith [sq_nonneg (Q c + d c)]
            _ = ∑ c, Q c ^ 2 + 2 * ∑ c, Q c * d c + ∑ c, d c ^ 2 := by
                simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
            _ = ∑ c, Q c ^ 2 + ∑ c, d c ^ 2 := by rw [horth, mul_zero, add_zero]
            _ ≤ ∑ c, Q c ^ 2 + (Fintype.card (A k u) : ℝ) * (2 * M) ^ 2 := add_le_add le_rfl hd_sq
        have hpot_T : ∀ N, ∑ c, regretMatchingPlusState ℓ_u N c ^ 2 ≤
            (Fintype.card (A k u) : ℝ) * N * (2 * M) ^ 2 := by
          intro N; induction N with
          | zero => simp [regretMatchingPlusState]
          | succ r ih =>
            calc ∑ c, regretMatchingPlusState ℓ_u (r + 1) c ^ 2
                ≤ ∑ c, regretMatchingPlusState ℓ_u r c ^ 2 +
                    (Fintype.card (A k u) : ℝ) * (2 * M) ^ 2 := hpot r
              _ ≤ (Fintype.card (A k u) : ℝ) * r * (2 * M) ^ 2 +
                    (Fintype.card (A k u) : ℝ) * (2 * M) ^ 2 := add_le_add ih le_rfl
              _ = (Fintype.card (A k u) : ℝ) * (r + 1 : ℕ) * (2 * M) ^ 2 := by push_cast; ring
        have ha_sq : regretMatchingPlusState ℓ_u T a ^ 2 ≤
            ((2 * M) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hs := single_le_sum (f := fun c ↦ regretMatchingPlusState ℓ_u T c ^ 2)
            (fun _ _ ↦ sq_nonneg _) (mem_univ a)
          exact hs.trans (by linarith [hpot_T T])
        exact (sq_le_sq₀ (by cases T <;> simp [regretMatchingPlusState]) (by positivity)).mp ha_sq
      have hT_bd : (T : ℝ) * regretMatchingPlusState ℓ_u T a ≤
          (T : ℝ) * ((2 * M) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T)) :=
        mul_le_mul_of_nonneg_left hRM_bd hTpos.le
      have heq_s : ∑ r ∈ range T, ((r : ℝ) + 1) *
            ((∑ c : A k u, cfrPlusStrategy t r k u c * cfActionLoss t k (cfrPlusStrategy t r) u c) -
              cfActionLoss t k (cfrPlusStrategy t r) u a) =
          ∑ r ∈ range T, ((r : ℝ) + 1) *
            ((∑ c : A k u, regretMatchingPlusStrategy ℓ_u r c * ℓ_u r c) - ℓ_u r a) :=
        sum_congr rfl fun r _ ↦ by
          simp [ℓ_u, cfrPlusStrategy_eq_regretMatchingPlusStrategy]
      rw [heq_s]; exact habel.trans hT_bd
    have hdiv := div_le_div_of_nonneg_right hsum_bd htri_pos.le
    refine hdiv.trans ?_
    have hrhs_nn : 0 ≤ ∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ) :=
      sum_nonneg fun _ _ ↦ by positivity
    have hrewrite : ∑ u : I k, (T : ℝ) * ((2 * M) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T)) =
        (T : ℝ) * Real.sqrt T * ∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    have hrewrite2 : ∑ u : I k, (4 * M) * Real.sqrt (Fintype.card (A k u) : ℝ) =
        2 * ∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ) := by
      rw [mul_sum]; exact sum_congr rfl fun u _ ↦ by ring
    rw [hrewrite, hrewrite2]
    have hfrac : (T : ℝ) * Real.sqrt T / (tri T : ℝ) ≤ 2 / Real.sqrt T := by
      rw [div_le_div_iff₀ htri_pos hsqrt_pos]
      have hsq := Real.sq_sqrt hTpos.le
      nlinarith [htri_ge]
    calc (T : ℝ) * Real.sqrt T * (∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) /
            (tri T : ℝ)
        = ((T : ℝ) * Real.sqrt T / (tri T : ℝ)) *
            ∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ) := by ring
      _ ≤ (2 / Real.sqrt T) * ∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac hrhs_nn
      _ = 2 * (∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T := by ring
  have hmain := zero_sum_nash_gap_of_weighted_regret t hpr hzs (cfrPlusStrategy t)
    (cfrPlusStrategy_mem t) hT
    (fun k ↦ (∑ u : I k, (4 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T) hreg
  refine ⟨hmain.1, fun i q hq ↦ (hmain.2 i q hq).trans_eq ?_⟩
  rw [Fin.sum_univ_two, add_div]

end CFRPlus

end GameTree

end OptimizationDynamics.Game
