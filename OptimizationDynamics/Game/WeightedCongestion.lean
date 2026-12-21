/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import OptimizationDynamics.Game.Potential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Weighted Atomic, Exponential, Player-Specific, and Multi-Class Congestion Games (`10.19`)

Extends `OptimizationDynamics.Game.CongestionAndEfficiency` with:

1. **Weighted atomic congestion games** (`WeightedCongestionGame`, `[fotakis2005]`):
   - `is_weighted_potential_affine`: exact `w i`-weighted potential for ALL finite affine weighted
     congestion games (arbitrary real slopes and intercepts, arbitrary positive weights).
   - `affine_weighted_exists_pure_nash` and `affine_weighted_finite_improvement`: pure Nash
     equilibrium existence and the finite improvement property.
   - `is_weighted_potential_exp` and `exp_weighted_exists_pure_nash`: exact
     `(1 - exp (-c * w i))`-weighted potential and pure Nash existence for exponential weighted
     congestion games.
   - `exists_weighted_congestion_no_ordinal_potential`: concrete 2-player 3-resource weighted
     congestion game with positive nondecreasing latencies admitting a strict 4-step improvement
     cycle and therefore NO ordinal potential function.
2. **Player-specific two-resource congestion games** (`[milchtaich1996]`, Theorem 1):
   - `two_resource_player_specific_fip`: finite improvement property for arbitrary `n`-player
     player-specific singleton congestion games on 2 resources with nondecreasing latencies.
   - `two_resource_player_specific_exists_pure_nash`: pure Nash equilibrium existence corollary.
3. **Multi-class weighted nonatomic congestion games** (`MultiClassWardrop`, `[beckmann1956]`):
   - `multi_class_beckmann_eq_wardrop`: minimizers of the weighted multi-class Beckmann convex
     potential are exact multi-class Wardrop equilibria under nondecreasing edge latencies.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

section WeightedCongestion

/-- A finite **weighted atomic congestion game** over resources `resources` with positive player
weights `w i > 0` and resource latency functions `cost r : ℝ → ℝ`. -/
structure WeightedCongestionGame (ι R : Type*) [DecidableEq ι] [DecidableEq R] where
  /-- Ground set of shared resources. -/
  resources : Finset R
  /-- Finite set of admissible resource subsets for each player. -/
  strategies : ι → Finset (Finset R)
  subset_resources : ∀ i, ∀ s ∈ strategies i, s ⊆ resources
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Positive weight of each player. -/
  weight : ι → ℝ
  weight_pos : ∀ i, 0 < weight i
  /-- Per-resource latency function evaluated at total load. -/
  cost : R → ℝ → ℝ

namespace WeightedCongestionGame

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- Total weight of players using resource `r` in profile `x`. -/
def load (W : WeightedCongestionGame ι R) (x : ι → Finset R) (r : R) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ r ∈ x i), W.weight i

/-- Player `i`'s total latency cost at profile `x`. -/
def loss (W : WeightedCongestionGame ι R) (i : ι) (x : ι → Finset R) : ℝ :=
  ∑ r ∈ x i, W.cost r (W.load x r)

/-- View a weighted congestion game as a normal-form `Game`. -/
def toGame (W : WeightedCongestionGame ι R) : Game ι (fun _ ↦ Finset R) where
  strategies i := ↑(W.strategies i)
  loss := W.loss

lemma load_eq_leave_out_add (W : WeightedCongestionGame ι R) (x : ι → Finset R) (i : ι)
    (s : Finset R) (r : R) :
    W.load (deviate x i s) r =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j), W.weight j) +
        if r ∈ s then W.weight i else 0 := by
  classical
  have hsplit : Finset.univ.filter (fun j ↦ r ∈ deviate x i s j) =
      (Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j)) ∪
        (if r ∈ s then {i} else ∅) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj
      simp only [ne_eq, not_true_eq_false, false_and, false_or, deviate_same]
      split_ifs <;> simp_all
    · simp only [ne_eq, hj, not_false_eq_true, true_and, deviate_of_ne _ hj]
      split_ifs <;> simp [hj]
  have hdisj : Disjoint (Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j))
      (if r ∈ s then ({i} : Finset ι) else ∅) := by
    rw [Finset.disjoint_left]
    intro j hj hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    split_ifs at hmem with hr
    · simp only [Finset.mem_singleton] at hmem; exact hj.1 hmem
    · simp at hmem
  rw [load, hsplit, Finset.sum_union hdisj]
  split_ifs <;> simp

lemma toGame_profiles_finite (W : WeightedCongestionGame ι R) : W.toGame.profiles.Finite := by
  have hsub : W.toGame.profiles ⊆ Set.pi Set.univ (fun i ↦ (W.strategies i : Set (Finset R))) :=
    fun x hx i _ ↦ (W.toGame.mem_profiles.mp hx) i
  exact (Set.Finite.pi fun i ↦ (W.strategies i).finite_toSet).subset hsub

lemma toGame_profiles_nonempty (W : WeightedCongestionGame ι R) :
    W.toGame.profiles.Nonempty := by
  choose f hf using W.strategies_nonempty
  exact ⟨f, W.toGame.mem_profiles.mpr hf⟩

/-- Exact weighted potential for **affine** weighted congestion games
(`cost r ℓ = a r * ℓ + b r`). -/
noncomputable def affinePotential (W : WeightedCongestionGame ι R) (a b : R → ℝ)
    (x : ι → Finset R) : ℝ :=
  (1 / 2 : ℝ) * ∑ r ∈ W.resources, a r * W.load x r ^ 2 +
    ∑ r ∈ W.resources, b r * W.load x r +
    (1 / 2 : ℝ) * ∑ r ∈ W.resources,
      a r * ∑ i ∈ Finset.univ.filter (fun i ↦ r ∈ x i), W.weight i ^ 2

/-- **Exact weighted potential for affine weighted congestion games** (`[fotakis2005]`):
for any finite weighted atomic congestion game with affine latencies `cost r ℓ = a r * ℓ + b r`
(arbitrary real `a r, b r` and arbitrary positive player weights `W.weight i > 0`), the deviation
difference satisfies
`W.toGame.loss i (deviate x i s') - W.toGame.loss i x =`
`(W.weight i)⁻¹ * (W.affinePotential a b (deviate x i s') - W.affinePotential a b x)`.
This statement differs from `[fotakis2005]` by proving the exact weighted potential identity for
arbitrary real affine coefficients and arbitrary finite player-strategy subsets. -/
@[main_result, cite fotakis2005 "Theorem 1, weighted potential for affine congestion games"
  (relation := adapted)]
theorem is_weighted_potential_affine (W : WeightedCongestionGame ι R) (a b : R → ℝ)
    (hcost : ∀ r ℓ, W.cost r ℓ = a r * ℓ + b r)
    {x : ι → Finset R} (hx : x ∈ W.toGame.profiles) (i : ι)
    {s' : Finset R} (hs' : s' ∈ W.toGame.strategies i) :
    W.toGame.loss i (deviate x i s') - W.toGame.loss i x =
      (W.weight i)⁻¹ * (W.affinePotential a b (deviate x i s') - W.affinePotential a b x) := by
  have hx_sub : x i ⊆ W.resources := W.subset_resources i (x i) ((W.toGame.mem_profiles.mp hx) i)
  have hs'_sub : s' ⊆ W.resources := W.subset_resources i s' hs'
  let L₀ : R → ℝ := fun r ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j), W.weight j
  let S₀ : R → ℝ := fun r ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j), W.weight j ^ 2
  have hsq_split : ∀ (s : Finset R) (r : R),
      ∑ j ∈ Finset.univ.filter (fun j ↦ r ∈ deviate x i s j), W.weight j ^ 2 =
        S₀ r + if r ∈ s then W.weight i ^ 2 else 0 := by
    intro s r
    have hsplit : Finset.univ.filter (fun j ↦ r ∈ deviate x i s j) =
        (Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j)) ∪
          (if r ∈ s then {i} else ∅) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = i
      · subst hj
        simp only [ne_eq, not_true_eq_false, false_and, false_or, deviate_same]
        split_ifs <;> simp_all
      · simp only [ne_eq, hj, not_false_eq_true, true_and, deviate_of_ne _ hj]
        split_ifs <;> simp [hj]
    have hdisj : Disjoint (Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j))
        (if r ∈ s then ({i} : Finset ι) else ∅) := by
      rw [Finset.disjoint_left]
      intro j hj hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      split_ifs at hmem with hr
      · simp only [Finset.mem_singleton] at hmem; exact hj.1 hmem
      · simp at hmem
    rw [hsplit, Finset.sum_union hdisj]
    split_ifs <;> simp [S₀]
  have hpot_dev : ∀ s : Finset R,
      W.affinePotential a b (deviate x i s) =
        ((1 / 2 : ℝ) * ∑ r ∈ W.resources, a r * L₀ r ^ 2 +
          ∑ r ∈ W.resources, b r * L₀ r +
          (1 / 2 : ℝ) * ∑ r ∈ W.resources, a r * S₀ r) +
        W.weight i * ∑ r ∈ W.resources, if r ∈ s then (a r * (L₀ r + W.weight i) + b r) else 0 := by
    intro s
    dsimp only [affinePotential]
    have hterm : ∀ r ∈ W.resources,
        (1 / 2 : ℝ) * (a r * W.load (deviate x i s) r ^ 2) +
          b r * W.load (deviate x i s) r +
          (1 / 2 : ℝ) * (a r * ∑ j ∈ Finset.univ.filter (fun j ↦ r ∈ deviate x i s j),
            W.weight j ^ 2) =
        ((1 / 2 : ℝ) * (a r * L₀ r ^ 2) + b r * L₀ r + (1 / 2 : ℝ) * (a r * S₀ r)) +
          W.weight i * (if r ∈ s then a r * (L₀ r + W.weight i) + b r else 0) := by
      intro r _
      rw [W.load_eq_leave_out_add x i s r, hsq_split s r]
      split_ifs <;> dsimp only [L₀, S₀] <;> ring
    have hsum := Finset.sum_congr rfl hterm
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hxx : deviate x i (x i) = x := by
    funext j; by_cases hj : j = i <;> simp [hj, deviate]
  have hloss_dev : ∀ s : Finset R, s ⊆ W.resources →
      W.toGame.loss i (deviate x i s) =
        ∑ r ∈ W.resources, if r ∈ s then (a r * (L₀ r + W.weight i) + b r) else 0 := by
    intro s hs_sub
    change (∑ r ∈ deviate x i s i, W.cost r (W.load (deviate x i s) r)) = _
    rw [deviate_same, ← Finset.sum_filter]
    have hfilt : W.resources.filter (fun r ↦ r ∈ s) = s := by
      ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs_sub h, h⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hcost, W.load_eq_leave_out_add x i s r, ite_eq_left hr]
  have hp1 := hpot_dev s'
  have hp0 := hxx ▸ hpot_dev (x i)
  have hl1 := hloss_dev s' hs'_sub
  have hl0 : W.toGame.loss i x =
      ∑ r ∈ W.resources, if r ∈ x i then (a r * (L₀ r + W.weight i) + b r) else 0 := by
    simpa [hxx] using hloss_dev (x i) hx_sub
  rw [hp1, hp0, hl1, hl0]
  field_simp [(W.weight_pos i).ne']
  ring

/-- Every finite affine weighted congestion game has an ordinal potential, hence a **pure Nash
equilibrium** and the **finite improvement property** (`[fotakis2005]`).
This statement differs from `[fotakis2005]` by deriving both pure Nash existence and FIP directly
from `is_weighted_potential_affine` and `IsOrdinalPotential`. -/
@[main_result, cite fotakis2005 "Theorem 1, pure Nash equilibrium for affine weighted congestion"
  (relation := adapted)]
theorem affine_weighted_exists_pure_nash (W : WeightedCongestionGame ι R) (a b : R → ℝ)
    (hcost : ∀ r ℓ, W.cost r ℓ = a r * ℓ + b r) :
    (∃ x, W.toGame.IsNashEquilibrium x) ∧
      ¬ ∃ seq : ℕ → ι → Finset R,
        seq 0 ∈ W.toGame.profiles ∧
          ∀ n, W.toGame.IsImprovementStep (seq n) (seq (n + 1)) := by
  have hord : W.toGame.IsOrdinalPotential (W.affinePotential a b) := by
    intro x hx i s' hs'
    have heq := W.is_weighted_potential_affine a b hcost hx i hs'
    have hpos : 0 < (W.weight i)⁻¹ := inv_pos.mpr (W.weight_pos i)
    constructor
    · intro hlt
      have hsub : W.toGame.loss i (deviate x i s') - W.toGame.loss i x < 0 := sub_neg.mpr hlt
      rw [heq] at hsub; nlinarith
    · intro hlt
      have hsub : W.affinePotential a b (deviate x i s') - W.affinePotential a b x < 0 :=
        sub_neg.mpr hlt
      have hneg : (W.weight i)⁻¹ *
          (W.affinePotential a b (deviate x i s') - W.affinePotential a b x) < 0 :=
        mul_neg_of_pos_of_neg hpos hsub
      linarith
  exact ⟨hord.exists_pureNashEquilibrium W.toGame_profiles_finite W.toGame_profiles_nonempty,
    hord.not_exists_forall_isImprovementStep W.toGame_profiles_finite⟩

/-- Exponential weighted potential `Φ(x) = ∑ r ∈ resources, a r * exp (c * load x r)`. -/
noncomputable def expPotential (W : WeightedCongestionGame ι R) (a : R → ℝ) (c : ℝ)
    (x : ι → Finset R) : ℝ :=
  ∑ r ∈ W.resources, a r * Real.exp (c * W.load x r)

/-- **Exact weighted potential for exponential weighted congestion games** (`[fotakis2005]`):
for `cost r ℓ = a r * exp (c * ℓ)` (`c > 0`, arbitrary `a : R → ℝ`, arbitrary positive player
weights `W.weight i > 0`), `expPotential` is an exact `(1 - exp (-c * W.weight i))`-weighted
potential, yielding pure Nash equilibrium existence and the finite improvement property!
This statement differs from `[fotakis2005]` by proving the exact per-player exponential weight
factor `(1 - exp (-c * W.weight i))⁻¹` for arbitrary finite strategy subsets. -/
@[main_result, cite fotakis2005 "Section 2, exponential weighted congestion potential"
  (relation := adapted)]
theorem exp_weighted_exists_pure_nash (W : WeightedCongestionGame ι R) (a : R → ℝ) {c : ℝ}
    (hc : 0 < c) (hcost : ∀ r ℓ, W.cost r ℓ = a r * Real.exp (c * ℓ)) :
    (∀ x ∈ W.toGame.profiles, ∀ i, ∀ s' ∈ W.toGame.strategies i,
      W.toGame.loss i (deviate x i s') - W.toGame.loss i x =
        (1 - Real.exp (-c * W.weight i))⁻¹ *
          (W.expPotential a c (deviate x i s') - W.expPotential a c x)) ∧
    (∃ x, W.toGame.IsNashEquilibrium x) ∧
    ¬ ∃ seq : ℕ → ι → Finset R,
      seq 0 ∈ W.toGame.profiles ∧
        ∀ n, W.toGame.IsImprovementStep (seq n) (seq (n + 1)) := by
  have hpot : ∀ x ∈ W.toGame.profiles, ∀ i, ∀ s' ∈ W.toGame.strategies i,
      W.toGame.loss i (deviate x i s') - W.toGame.loss i x =
        (1 - Real.exp (-c * W.weight i))⁻¹ *
          (W.expPotential a c (deviate x i s') - W.expPotential a c x) := by
    intro x hx i s' hs'
    have hx_sub : x i ⊆ W.resources := W.subset_resources i (x i) ((W.toGame.mem_profiles.mp hx) i)
    have hs'_sub : s' ⊆ W.resources := W.subset_resources i s' hs'
    let L₀ : R → ℝ := fun r ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ r ∈ x j), W.weight j
    have hfac_ne : 1 - Real.exp (-c * W.weight i) ≠ 0 := by
      have hlt : Real.exp (-c * W.weight i) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [W.weight_pos i])
      linarith
    have hterm : ∀ (s : Finset R) (r : R),
        a r * Real.exp (c * W.load (deviate x i s) r) =
          a r * Real.exp (c * L₀ r) +
          (1 - Real.exp (-c * W.weight i)) *
            (if r ∈ s then a r * Real.exp (c * (L₀ r + W.weight i)) else 0) := by
      intro s r
      rw [W.load_eq_leave_out_add x i s r]
      split_ifs with hr
      · have hexp : Real.exp (-c * W.weight i) * Real.exp (c * (L₀ r + W.weight i)) =
            Real.exp (c * L₀ r) := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul : a r * (Real.exp (-c * W.weight i) * Real.exp (c * (L₀ r + W.weight i))) =
            a r * Real.exp (c * L₀ r) := congrArg (a r * ·) hexp
        dsimp only [L₀] at hmul ⊢; linarith
      · simp [L₀]
    have hpot_dev : ∀ s : Finset R,
        W.expPotential a c (deviate x i s) =
          (∑ r ∈ W.resources, a r * Real.exp (c * L₀ r)) +
          (1 - Real.exp (-c * W.weight i)) *
            ∑ r ∈ W.resources, if r ∈ s then a r * Real.exp (c * (L₀ r + W.weight i)) else 0 := by
      intro s
      dsimp only [expPotential]
      have hs := Finset.sum_congr rfl fun r (_ : r ∈ W.resources) ↦ hterm s r
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      exact hs
    have hxx : deviate x i (x i) = x := by
      funext j; by_cases hj : j = i <;> simp [hj, deviate]
    have hloss_dev : ∀ s : Finset R, s ⊆ W.resources →
        W.toGame.loss i (deviate x i s) =
          ∑ r ∈ W.resources, if r ∈ s then a r * Real.exp (c * (L₀ r + W.weight i)) else 0 := by
      intro s hs_sub
      change (∑ r ∈ deviate x i s i, W.cost r (W.load (deviate x i s) r)) = _
      rw [deviate_same, ← Finset.sum_filter]
      have hfilt : W.resources.filter (fun r ↦ r ∈ s) = s := by
        ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs_sub h, h⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hcost, W.load_eq_leave_out_add x i s r, ite_eq_left hr]
    have hp1 := hpot_dev s'
    have hp0 := hxx ▸ hpot_dev (x i)
    have hl1 := hloss_dev s' hs'_sub
    have hl0 : W.toGame.loss i x =
        ∑ r ∈ W.resources, if r ∈ x i then a r * Real.exp (c * (L₀ r + W.weight i)) else 0 := by
      simpa [hxx] using hloss_dev (x i) hx_sub
    have h0 : W.expPotential a c (deviate x i s') - W.expPotential a c x =
        (1 - Real.exp (-c * W.weight i)) *
          (W.toGame.loss i (deviate x i s') - W.toGame.loss i x) := by
      rw [hp1, hp0, hl1, hl0]
      ring
    rw [h0, inv_mul_cancel_left₀ hfac_ne]
  have hord : W.toGame.IsOrdinalPotential (W.expPotential a c) := by
    intro x hx i s' hs'
    have heq := hpot x hx i s' hs'
    have hpos : 0 < (1 - Real.exp (-c * W.weight i))⁻¹ :=
      inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [W.weight_pos i])))
    constructor
    · intro hlt
      have hsub : W.toGame.loss i (deviate x i s') - W.toGame.loss i x < 0 := sub_neg.mpr hlt
      rw [heq] at hsub; nlinarith
    · intro hlt
      have hsub : W.expPotential a c (deviate x i s') - W.expPotential a c x < 0 :=
        sub_neg.mpr hlt
      have hneg : (1 - Real.exp (-c * W.weight i))⁻¹ *
          (W.expPotential a c (deviate x i s') - W.expPotential a c x) < 0 :=
        mul_neg_of_pos_of_neg hpos hsub
      linarith
  exact ⟨hpot,
    hord.exists_pureNashEquilibrium W.toGame_profiles_finite W.toGame_profiles_nonempty,
    hord.not_exists_forall_isImprovementStep W.toGame_profiles_finite⟩

end WeightedCongestionGame

/-- **Sharpness counterexample: general weighted congestion games can lack an ordinal potential**
(`[fotakis2005]`): there exists a finite 2-player 3-resource weighted congestion game with
nonnegative nondecreasing latencies admitting a strict 4-step improvement cycle, hence NO ordinal
potential function (showing affine/exponential latency structure is essential).
This statement differs from `[fotakis2005]` by exhibiting an explicit minimal 2-player 3-resource
strict improvement cycle in Lean. -/
@[main_result, cite fotakis2005 "Section 1, weighted congestion cycle counterexample"
  (relation := adapted)]
theorem exists_weighted_congestion_no_ordinal_potential :
    ∃ (W : WeightedCongestionGame (Fin 2) (Fin 3)),
      (∀ r, Monotone (W.cost r)) ∧
      (∀ r ℓ, 0 ≤ ℓ → 0 ≤ W.cost r ℓ) ∧
      ¬ ∃ Φ, W.toGame.IsOrdinalPotential Φ := by
  let costFn : Fin 3 → ℝ → ℝ
    | 0, ℓ => if ℓ ≤ 2 then 0 else 7
    | 1, ℓ => if ℓ ≤ 1 then 5 else if ℓ ≤ 2 then 7 else 9
    | 2, ℓ => if ℓ ≤ 1 then 1 else 10
  let strats : Fin 2 → Finset (Finset (Fin 3))
    | 0 => {({0, 2} : Finset (Fin 3)), {1}}
    | 1 => {({2} : Finset (Fin 3)), {0, 1}}
  let W : WeightedCongestionGame (Fin 2) (Fin 3) := {
    resources := Finset.univ
    strategies := strats
    subset_resources := fun _ _ _ ↦ Finset.subset_univ _
    strategies_nonempty := fun i ↦ by fin_cases i <;> simp [strats]
    weight := fun i ↦ match i with | 0 => 1 | 1 => 2
    weight_pos := fun i ↦ by fin_cases i <;> norm_num
    cost := costFn }
  refine ⟨W, ?_, ?_, ?_⟩
  · intro r u v huv
    fin_cases r
    · change (if u ≤ 2 then (0 : ℝ) else 7) ≤ if v ≤ 2 then 0 else 7
      split_ifs <;> linarith
    · change (if u ≤ 1 then (5 : ℝ) else if u ≤ 2 then 7 else 9) ≤
        if v ≤ 1 then 5 else if v ≤ 2 then 7 else 9
      split_ifs <;> linarith
    · change (if u ≤ 1 then (1 : ℝ) else 10) ≤ if v ≤ 1 then 1 else 10
      split_ifs <;> linarith
  · intro r ℓ _
    fin_cases r
    · change (0 : ℝ) ≤ if ℓ ≤ 2 then 0 else 7
      split_ifs <;> norm_num
    · change (0 : ℝ) ≤ if ℓ ≤ 1 then 5 else if ℓ ≤ 2 then 7 else 9
      split_ifs <;> norm_num
    · change (0 : ℝ) ≤ if ℓ ≤ 1 then 1 else 10
      split_ifs <;> norm_num
  · rintro ⟨Φ, hΦ⟩
    let p0 : Fin 2 → Finset (Fin 3) := fun i ↦ match i with | 0 => {0, 2} | 1 => {2}
    let p1 : Fin 2 → Finset (Fin 3) := fun i ↦ match i with | 0 => {1} | 1 => {2}
    let p2 : Fin 2 → Finset (Fin 3) := fun i ↦ match i with | 0 => {1} | 1 => {0, 1}
    let p3 : Fin 2 → Finset (Fin 3) := fun i ↦ match i with | 0 => {0, 2} | 1 => {0, 1}
    have hp0 : p0 ∈ W.toGame.profiles := W.toGame.mem_profiles.mpr fun i ↦ by
      fin_cases i <;> simp [WeightedCongestionGame.toGame, W, strats, p0]
    have hp1 : p1 ∈ W.toGame.profiles := W.toGame.mem_profiles.mpr fun i ↦ by
      fin_cases i <;> simp [WeightedCongestionGame.toGame, W, strats, p1]
    have hp2 : p2 ∈ W.toGame.profiles := W.toGame.mem_profiles.mpr fun i ↦ by
      fin_cases i <;> simp [WeightedCongestionGame.toGame, W, strats, p2]
    have hp3 : p3 ∈ W.toGame.profiles := W.toGame.mem_profiles.mpr fun i ↦ by
      fin_cases i <;> simp [WeightedCongestionGame.toGame, W, strats, p3]
    have hd1 : deviate p0 0 {1} = p1 := by
      funext i; fin_cases i
      · exact deviate_same p0 0 {1}
      · exact deviate_of_ne p0 (by decide) {1}
    have hd2 : deviate p1 1 {0, 1} = p2 := by
      funext i; fin_cases i
      · exact deviate_of_ne p1 (by decide) {0, 1}
      · exact deviate_same p1 1 {0, 1}
    have hd3 : deviate p2 0 {0, 2} = p3 := by
      funext i; fin_cases i
      · exact deviate_same p2 0 {0, 2}
      · exact deviate_of_ne p2 (by decide) {0, 2}
    have hd4 : deviate p3 1 {2} = p0 := by
      funext i; fin_cases i
      · exact deviate_of_ne p3 (by decide) {2}
      · exact deviate_same p3 1 {2}
    have hload : ∀ (p : Fin 2 → Finset (Fin 3)) (r : Fin 3),
        W.load p r = (if r ∈ p 0 then (1 : ℝ) else 0) + (if r ∈ p 1 then 2 else 0) := by
      intro p r
      rw [WeightedCongestionGame.load, Finset.sum_filter, Fin.sum_univ_two]
    have h1 : W.toGame.loss 0 p1 < W.toGame.loss 0 p0 := by
      change (∑ r ∈ p1 0, costFn r (W.load p1 r)) < ∑ r ∈ p0 0, costFn r (W.load p0 r)
      have hp1_0 : p1 0 = ({1} : Finset (Fin 3)) := rfl
      have hp0_0 : p0 0 = ({0, 2} : Finset (Fin 3)) := rfl
      rw [hp1_0, hp0_0, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      simp only [hload, p0, p1, costFn, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_false, false_or, ite_true, ite_false]
      norm_num
    have h2 : W.toGame.loss 1 p2 < W.toGame.loss 1 p1 := by
      change (∑ r ∈ p2 1, costFn r (W.load p2 r)) < ∑ r ∈ p1 1, costFn r (W.load p1 r)
      have hp2_1 : p2 1 = ({0, 1} : Finset (Fin 3)) := rfl
      have hp1_1 : p1 1 = ({2} : Finset (Fin 3)) := rfl
      rw [hp2_1, hp1_1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton]
      simp only [hload, p1, p2, costFn, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_false, false_or, ite_true, ite_false]
      norm_num
    have h3 : W.toGame.loss 0 p3 < W.toGame.loss 0 p2 := by
      change (∑ r ∈ p3 0, costFn r (W.load p3 r)) < ∑ r ∈ p2 0, costFn r (W.load p2 r)
      have hp3_0 : p3 0 = ({0, 2} : Finset (Fin 3)) := rfl
      have hp2_0 : p2 0 = ({1} : Finset (Fin 3)) := rfl
      rw [hp3_0, hp2_0, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Finset.sum_singleton]
      simp only [hload, p2, p3, costFn, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_false, false_or, ite_true, ite_false]
      norm_num
    have h4 : W.toGame.loss 1 p0 < W.toGame.loss 1 p3 := by
      change (∑ r ∈ p0 1, costFn r (W.load p0 r)) < ∑ r ∈ p3 1, costFn r (W.load p3 r)
      have hp0_1 : p0 1 = ({2} : Finset (Fin 3)) := rfl
      have hp3_1 : p3 1 = ({0, 1} : Finset (Fin 3)) := rfl
      rw [hp0_1, hp3_1, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [hload, p3, p0, costFn, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_false, false_or, ite_true, ite_false]
      norm_num
    have hΦ1 : Φ p1 < Φ p0 := by
      have := (hΦ hp0 0 (show ({1} : Finset (Fin 3)) ∈ W.toGame.strategies 0 by
        simp [WeightedCongestionGame.toGame, W, strats])).mp (by rwa [hd1])
      rwa [hd1] at this
    have hΦ2 : Φ p2 < Φ p1 := by
      have := (hΦ hp1 1 (show ({0, 1} : Finset (Fin 3)) ∈ W.toGame.strategies 1 by
        simp [WeightedCongestionGame.toGame, W, strats])).mp (by rwa [hd2])
      rwa [hd2] at this
    have hΦ3 : Φ p3 < Φ p2 := by
      have := (hΦ hp2 0 (show ({0, 2} : Finset (Fin 3)) ∈ W.toGame.strategies 0 by
        simp [WeightedCongestionGame.toGame, W, strats])).mp (by rwa [hd3])
      rwa [hd3] at this
    have hΦ4 : Φ p0 < Φ p3 := by
      have := (hΦ hp3 1 (show ({2} : Finset (Fin 3)) ∈ W.toGame.strategies 1 by
        simp [WeightedCongestionGame.toGame, W, strats])).mp (by rwa [hd4])
      rwa [hd4] at this
    linarith

end WeightedCongestion

section PlayerSpecificTwoResource

/-- A finite **player-specific two-resource congestion game** (`[milchtaich1996]`, Theorem 1):
each player `i : ι` chooses `b : Bool` and pays `cost i b k` when `k` players choose `b`, where
`cost i b` is monotone nondecreasing in congestion `k : ℕ`. -/
structure TwoResourcePlayerSpecificGame (ι : Type*) where
  /-- Player-specific, resource-specific latency function `cost i b k`. -/
  cost : ι → Bool → ℕ → ℝ
  cost_mono : ∀ i b, Monotone (cost i b)

namespace TwoResourcePlayerSpecificGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of players choosing resource `b` at profile `x`. -/
def load (x : ι → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = b).card

/-- View as a normal-form `Game`. -/
def toGame (G : TwoResourcePlayerSpecificGame ι) : Game ι (fun _ ↦ Bool) where
  strategies _ := Set.univ
  loss i x := G.cost i (x i) (load x (x i))

/-- **Milchtaich (1996) Theorem 1: finite improvement property for two-resource player-specific
congestion games** (`[milchtaich1996]`): with arbitrary `n` players and arbitrary player-specific
nondecreasing latencies on 2 resources, there is NO infinite sequence of strict unilateral
improvement steps!
This statement differs from `[milchtaich1996]` by proving the finite improvement property via the
exact `liminf`-load threshold invariant on `Bool`-valued profiles. -/
@[main_result, cite milchtaich1996 "Theorem 1, FIP for two-resource player-specific games"
  (relation := adapted)]
theorem two_resource_player_specific_fip (G : TwoResourcePlayerSpecificGame ι) :
    ¬ ∃ seq : ℕ → ι → Bool, ∀ n, G.toGame.IsImprovementStep (seq n) (seq (n + 1)) := by
  rintro ⟨seq, hseq⟩
  let c : ℕ → ℕ := fun n ↦ load (seq n) true
  have hc_le : ∀ n, c n ≤ Fintype.card ι := fun n ↦ Finset.card_le_univ _
  have hload_false : ∀ n, load (seq n) false = Fintype.card ι - c n := fun n ↦ by
    have hsum : load (seq n) true + load (seq n) false = Fintype.card ι := by
      rw [load, load]
      have hdisj : Disjoint (Finset.univ.filter fun i ↦ seq n i = true)
          (Finset.univ.filter fun i ↦ seq n i = false) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter fun i ↦ seq n i = true) ∪
          (Finset.univ.filter fun i ↦ seq n i = false) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases seq n i <;> simp
      rw [hunion, Finset.card_univ]
    have := hc_le n
    change c n + load (seq n) false = Fintype.card ι at hsum
    omega
  -- For each player `i`, threshold predicate `prefersTrue i k` is antitone in `k`.
  let prefersTrue : ι → ℕ → Prop := fun i k ↦
    G.cost i true (k + 1) < G.cost i false (Fintype.card ι - k)
  have hpref_anti : ∀ i k₁ k₂, k₁ ≤ k₂ → prefersTrue i k₂ → prefersTrue i k₁ := by
    intro i k₁ k₂ hle h2
    have h1 := G.cost_mono i true (Nat.add_le_add_right hle 1)
    have h3 := G.cost_mono i false (Nat.sub_le_sub_left hle (Fintype.card ι))
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hstep_info : ∀ n,
      (∃ i, seq n i = false ∧ seq (n + 1) = deviate (seq n) i true ∧
        c (n + 1) = c n + 1 ∧ prefersTrue i (c n)) ∨
      (∃ i, seq n i = true ∧ seq (n + 1) = deviate (seq n) i false ∧
        c n = c (n + 1) + 1 ∧ ¬ prefersTrue i (c (n + 1))) := by
    intro n
    obtain ⟨i, y, _, hdev, hlt⟩ := hseq n
    rw [hdev] at hlt
    have hy_ne : y ≠ seq n i := fun heq ↦ by
      rw [heq, deviate_self] at hlt; exact lt_irrefl _ hlt
    have hcard_chg : ∀ (b : Bool), seq n i = !b → y = b →
        load (deviate (seq n) i b) b = load (seq n) b + 1 ∧
        load (deviate (seq n) i b) (!b) + 1 = load (seq n) (!b) := by
      intro b hnb hyb
      have h1 : Finset.univ.filter (fun j ↦ deviate (seq n) i b j = b) =
          insert i (Finset.univ.filter fun j ↦ seq n j = b) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hj : j = i
        · subst hj; simp [deviate_same]
        · simp [deviate_of_ne _ hj, hj]
      have hnot : i ∉ Finset.univ.filter (fun j ↦ seq n j = b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnb]; cases b <;> simp
      have h2 : insert i (Finset.univ.filter fun j ↦ deviate (seq n) i b j = !b) =
          Finset.univ.filter fun j ↦ seq n j = !b := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hj : j = i
        · subst hj; simp [hnb]
        · simp [deviate_of_ne _ hj, hj]
      have hnot2 : i ∉ Finset.univ.filter (fun j ↦ deviate (seq n) i b j = !b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, deviate_same]; cases b <;> simp
      constructor
      · rw [load, h1, Finset.card_insert_of_notMem hnot]; rfl
      · rw [load, ← Finset.card_insert_of_notMem hnot2, h2]; rfl
    cases hxi : seq n i with
    | false =>
      have hy : y = true := by cases y <;> simp_all
      subst hy
      obtain ⟨hT, _⟩ := hcard_chg true (by simp [hxi]) rfl
      left
      refine ⟨i, hxi, hdev, by dsimp only [c]; rw [hdev]; exact hT, ?_⟩
      dsimp only [toGame] at hlt
      rw [deviate_same, hT, hxi, hload_false n] at hlt
      exact hlt
    | true =>
      have hy : y = false := by cases y <;> simp_all
      subst hy
      obtain ⟨hF, hT⟩ := hcard_chg false (by simp [hxi]) rfl
      right
      have hc_eq : c n = c (n + 1) + 1 := by
        have hT' : load (deviate (seq n) i false) true + 1 = c n := hT
        rw [← hdev] at hT'; exact hT'.symm
      refine ⟨i, hxi, hdev, hc_eq, ?_⟩
      dsimp only [toGame] at hlt
      rw [deviate_same, hF, hxi, hload_false n] at hlt
      have hsub : Fintype.card ι - c n + 1 = Fintype.card ι - c (n + 1) := by
        have := hc_le n; omega
      have hlt' : G.cost i false (Fintype.card ι - c (n + 1)) < G.cost i true (c (n + 1) + 1) := by
        rw [hsub] at hlt
        change G.cost i false (Fintype.card ι - c (n + 1)) < G.cost i true (c n) at hlt
        rwa [hc_eq] at hlt
      exact not_lt_of_gt hlt'
  -- Let `k₀` be the least value of `c` attained infinitely often.
  have hfreq_exists : ∃ k : ℕ, ∀ N, ∃ n ≥ N, c n = k := by
    by_contra hall
    push Not at hall
    choose N hN using hall
    let M : ℕ := ∑ k ∈ Finset.range (Fintype.card ι + 1), N k
    have hge : ∀ k ∈ Finset.range (Fintype.card ι + 1), N k ≤ M := fun k hk ↦
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
    exact hN (c M) M (hge (c M) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hc_le M)))) rfl
  classical
  let k₀ : ℕ := Nat.find hfreq_exists
  have hk₀_freq : ∀ N, ∃ n ≥ N, c n = k₀ := Nat.find_spec hfreq_exists
  -- All values `< k₀` occur only finitely often, so there is `N₀` with `∀ n ≥ N₀, k₀ ≤ c n`.
  have hN₀_exists : ∃ N₀ : ℕ, ∀ n ≥ N₀, k₀ ≤ c n := by
    have hfin : ∀ k < k₀, ∃ Nk, ∀ n ≥ Nk, c n ≠ k := fun k hk ↦ by
      have hnot := Nat.find_min hfreq_exists hk
      push Not at hnot; exact hnot
    choose Nk hNk using fun k : Fin k₀ ↦ hfin k.1 k.2
    refine ⟨∑ k : Fin k₀, Nk k, fun n hn ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hle : Nk ⟨c n, hlt⟩ ≤ ∑ k : Fin k₀, Nk k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    exact hNk ⟨c n, hlt⟩ n (le_trans hle hn) rfl
  obtain ⟨N₀, hN₀⟩ := hN₀_exists
  -- Track players currently on `true` who do NOT prefer `true` at load `k₀`.
  let bad : ℕ → ℕ := fun n ↦
    (Finset.univ.filter fun i ↦ seq n i = true ∧ ¬ prefersTrue i k₀).card
  have hbad_mono : ∀ n ≥ N₀, bad (n + 1) ≤ bad n := by
    intro n hn
    rcases hstep_info n with ⟨i, _, hdev, _, hpref⟩ | ⟨i, _, hdev, _, _⟩
    · have hnot : prefersTrue i k₀ := hpref_anti i k₀ (c n) (hN₀ n hn) hpref
      have hfilt : (Finset.univ.filter fun j ↦ seq (n + 1) j = true ∧ ¬ prefersTrue j k₀) =
          Finset.univ.filter fun j ↦ seq n j = true ∧ ¬ prefersTrue j k₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdev]
        by_cases hj : j = i
        · subst hj; simp [deviate_same, hnot]
        · simp [deviate_of_ne _ hj]
      simp [bad, hfilt]
    · have hsub : (Finset.univ.filter fun j ↦ seq (n + 1) j = true ∧ ¬ prefersTrue j k₀) ⊆
          Finset.univ.filter fun j ↦ seq n j = true ∧ ¬ prefersTrue j k₀ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdev] at hj ⊢
        by_cases hji : j = i
        · subst hji; simp [deviate_same] at hj
        · simpa [deviate_of_ne _ hji] using hj
      exact Finset.card_le_card hsub
  have hbad_drop : ∀ N ≥ N₀, ∃ n ≥ N, bad (n + 1) < bad n := by
    intro N hN
    obtain ⟨m, hm, hcm⟩ := hk₀_freq (N + 1)
    have hpred : m - 1 ≥ N := by omega
    have hms : m - 1 + 1 = m := by omega
    have hm_ge : m - 1 ≥ N₀ := le_trans hN hpred
    rcases hstep_info (m - 1) with ⟨_, _, _, hc_inc, _⟩ | ⟨i, hxi, hdev, _, hnpref⟩
    · rw [hms, hcm] at hc_inc; have := hN₀ (m - 1) hm_ge; omega
    · refine ⟨m - 1, hpred, ?_⟩
      have hnp : ¬ prefersTrue i k₀ := by rwa [hms, hcm] at hnpref
      have hssub : (Finset.univ.filter fun j ↦ seq (m - 1 + 1) j = true ∧ ¬ prefersTrue j k₀) ⊂
          Finset.univ.filter fun j ↦ seq (m - 1) j = true ∧ ¬ prefersTrue j k₀ := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdev] at hj ⊢
          by_cases hji : j = i
          · subst hji; simp [deviate_same] at hj
          · simpa [deviate_of_ne _ hji] using hj
        · intro heq
          have hi_in : i ∈ Finset.univ.filter fun j ↦ seq (m - 1) j = true ∧ ¬ prefersTrue j k₀ :=
            by simp [hxi, hnp]
          rw [← heq] at hi_in
          simp [hdev, deviate_same] at hi_in
      exact Finset.card_lt_card hssub
  -- Strict infinite descent in `ℕ` yields a contradiction.
  have hdesc : ∀ k : ℕ, ∃ n ≥ N₀, bad n + k ≤ bad N₀ := by
    intro k; induction k with
    | zero => exact ⟨N₀, le_rfl, le_rfl⟩
    | succ r ih =>
      obtain ⟨n, hn, hbn⟩ := ih
      obtain ⟨m, hm, hdrop⟩ := hbad_drop n hn
      have hmono_nm : bad m ≤ bad n := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hdrop hm hbn
        induction d with
        | zero => simp
        | succ d ihd => exact le_trans (hbad_mono (n + d) (by omega)) ihd
      exact ⟨m + 1, by omega, by omega⟩
  obtain ⟨n, _, hn⟩ := hdesc (bad N₀ + 1)
  omega

/-- Pure Nash equilibrium existence corollary for two-resource player-specific congestion games
(`[milchtaich1996]`, Theorem 1).
This statement differs from `[milchtaich1996]` by deducing existence directly by contradiction
from `two_resource_player_specific_fip`. -/
@[main_result, cite milchtaich1996 "Corollary, pure Nash for two-resource player-specific games"
  (relation := adapted)]
theorem two_resource_player_specific_exists_pure_nash (G : TwoResourcePlayerSpecificGame ι) :
    ∃ x : ι → Bool, G.toGame.IsNashEquilibrium x := by
  by_contra hno
  push Not at hno
  have hstep : ∀ x : ι → Bool, ∃ y : ι → Bool, G.toGame.IsImprovementStep x y := fun x ↦ by
    have hnot_ne := hno x
    have hx_mem : x ∈ G.toGame.profiles := G.toGame.mem_profiles.mpr fun _ ↦ Set.mem_univ _
    unfold Game.IsNashEquilibrium at hnot_ne
    push Not at hnot_ne
    obtain ⟨i, y, hy, hlt⟩ := hnot_ne hx_mem
    exact ⟨deviate x i y, i, y, hy, rfl, hlt⟩
  choose f hf using hstep
  exact G.two_resource_player_specific_fip ⟨fun n ↦ f^[n] (fun _ ↦ false), fun n ↦ by
    dsimp only; rw [Function.iterate_succ_apply']; exact hf (f^[n] (fun _ ↦ false))⟩

end TwoResourcePlayerSpecificGame

end PlayerSpecificTwoResource

section MultiClassNonatomic

/-- A **multi-class weighted nonatomic congestion game** (`[beckmann1956]`): each class `k : K`
has positive demand `demand k`, positive resource weight `weight k`, and route set `routes k` of
finite subsets of edges `E`. Edge load is
`load f e = ∑ k, weight k * ∑ p ∈ routes k, (if e ∈ p then f k p else 0)`. -/
structure MultiClassWardrop (K E : Type*) [Fintype K] [DecidableEq K] [DecidableEq E] where
  /-- Ground set of network edges. -/
  edges : Finset E
  /-- Admissible routes (edge subsets) for each class. -/
  routes : K → Finset (Finset E)
  subset_edges : ∀ k, ∀ p ∈ routes k, p ⊆ edges
  /-- Total flow demand of each class. -/
  demand : K → ℝ
  /-- Per-unit edge weight of each class. -/
  weight : K → ℝ
  weight_pos : ∀ k, 0 < weight k
  /-- Edge latency function evaluated at total weighted load. -/
  latency : E → ℝ → ℝ

namespace MultiClassWardrop

variable {K E : Type*} [Fintype K] [DecidableEq K] [DecidableEq E]

/-- Feasible multi-class flow: nonnegative route flows meeting each class's demand. -/
def IsFeasible (M : MultiClassWardrop K E) (f : K → Finset E → ℝ) : Prop :=
  (∀ k, ∀ p ∈ M.routes k, 0 ≤ f k p) ∧ (∀ k, ∑ p ∈ M.routes k, f k p = M.demand k)

/-- Weighted load on edge `e` induced by flow `f`. -/
def edgeLoad (M : MultiClassWardrop K E) (f : K → Finset E → ℝ) (e : E) : ℝ :=
  ∑ k : K, M.weight k * ∑ p ∈ M.routes k, if e ∈ p then f k p else 0

/-- Weighted route latency for class `k` on route `p`. -/
def routeCost (M : MultiClassWardrop K E) (f : K → Finset E → ℝ) (k : K) (p : Finset E) : ℝ :=
  M.weight k * ∑ e ∈ p, M.latency e (M.edgeLoad f e)

/-- A feasible flow is a **multi-class Wardrop equilibrium** if every used route of class `k` has
minimum weighted latency among all routes of class `k`. -/
def IsWardropEquilibrium (M : MultiClassWardrop K E) (f : K → Finset E → ℝ) : Prop :=
  M.IsFeasible f ∧ ∀ k, ∀ p ∈ M.routes k, 0 < f k p →
    ∀ q ∈ M.routes k, M.routeCost f k p ≤ M.routeCost f k q

/-- Weighted Beckmann potential `B(f) = ∑ e ∈ edges, L_e (edgeLoad f e)` where
`HasDerivAt L_e (latency e) ℓ`. -/
def beckmannPotential (M : MultiClassWardrop K E) (L : E → ℝ → ℝ) (f : K → Finset E → ℝ) : ℝ :=
  ∑ e ∈ M.edges, L e (M.edgeLoad f e)

/-- **Multi-class weighted Beckmann potential characterization** (`[beckmann1956]`):
for any multi-class weighted nonatomic congestion game with nondecreasing edge latencies and
antiderivatives `HasDerivAt (L e) (M.latency e) ℓ`, every minimizer of the weighted Beckmann
potential `M.beckmannPotential L` over feasible flows is an exact multi-class Wardrop equilibrium!
This statement differs from `[beckmann1956]` by establishing the exact optimality-to-Wardrop
implication for heterogeneous weighted flow classes. -/
@[main_result, cite beckmann1956 "Section 3.1, weighted multi-class Beckmann equilibrium"
  (relation := adapted)]
theorem multi_class_beckmann_eq_wardrop (M : MultiClassWardrop K E) (L : E → ℝ → ℝ)
    (hderiv : ∀ e ℓ, HasDerivAt (L e) (M.latency e ℓ) ℓ)
    {f : K → Finset E → ℝ} (hf : M.IsFeasible f)
    (hmin : ∀ g, M.IsFeasible g → M.beckmannPotential L f ≤ M.beckmannPotential L g) :
    M.IsWardropEquilibrium f := by
  refine ⟨hf, fun k p hp hfp q hq ↦ ?_⟩
  by_contra hlt; push Not at hlt
  -- Perturb flow by shifting mass `t ∈ [0, f k p]` from route `p` to route `q`.
  let perturb : ℝ → K → Finset E → ℝ := fun t k' r ↦
    if k' = k then
      f k' r + (if r = q then t else 0) - (if r = p then t else 0)
    else f k' r
  have hfeas : ∀ t ∈ Icc (0 : ℝ) (f k p), M.IsFeasible (perturb t) := fun t ⟨ht0, htf⟩ ↦ by
    constructor
    · intro k' r hr
      by_cases hk' : k' = k
      · dsimp only [perturb]
        rw [ite_eq_left hk']
        have hfr : 0 ≤ f k' r := hf.1 k' r hr
        by_cases h1 : r = q
        · by_cases h2 : r = p
          · rw [ite_eq_left h1, ite_eq_left h2]; linarith
          · rw [ite_eq_left h1, ite_eq_right h2]; linarith
        · by_cases h2 : r = p
          · rw [ite_eq_right h1, ite_eq_left h2]
            have hf_eq : f k' r = f k p := by rw [hk', h2]
            linarith
          · rw [ite_eq_right h1, ite_eq_right h2]; linarith
      · simp [perturb, hk', hf.1 k' r hr]
    · intro k'
      by_cases hk' : k' = k
      · rw [hk']
        have hsum : ∑ r ∈ M.routes k, perturb t k r =
            (∑ r ∈ M.routes k, f k r) +
              (∑ r ∈ M.routes k, if r = q then t else 0) -
              (∑ r ∈ M.routes k, if r = p then t else 0) := by
          simp only [perturb, ite_true, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left hq, ite_eq_left hp,
          add_sub_cancel_right, hf.2 k]
      · simp [perturb, hk', hf.2 k']
  have hload_pert : ∀ t e, M.edgeLoad (perturb t) e =
      M.edgeLoad f e + t * M.weight k * ((if e ∈ q then (1 : ℝ) else 0) -
        (if e ∈ p then 1 else 0)) := by
    intro t e
    dsimp only [edgeLoad]
    have hk_eq : ∀ k' : K,
        M.weight k' * ∑ r ∈ M.routes k', (if e ∈ r then perturb t k' r else 0) =
          M.weight k' * ∑ r ∈ M.routes k', (if e ∈ r then f k' r else 0) +
          if k' = k then t * M.weight k * ((if e ∈ q then (1 : ℝ) else 0) -
            (if e ∈ p then 1 else 0)) else 0 := by
      intro k'
      by_cases hk' : k' = k
      · rw [ite_eq_left hk', hk']
        have hsum : ∑ r ∈ M.routes k, (if e ∈ r then perturb t k r else 0) =
            (∑ r ∈ M.routes k, if e ∈ r then f k r else 0) +
            t * ((if e ∈ q then (1 : ℝ) else 0) - (if e ∈ p then 1 else 0)) := by
          have h1 : ∀ r, (if e ∈ r then perturb t k r else 0) =
              (if e ∈ r then f k r else 0) +
              (if r = q then (if e ∈ q then t else 0) else 0) -
              (if r = p then (if e ∈ p then t else 0) else 0) := by
            intro r; simp only [perturb, ite_true]
            by_cases her : e ∈ r <;> by_cases hrq : r = q <;> by_cases hrp : r = p <;>
              simp_all
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq', ite_eq_left hq, ite_eq_left hp]
          split_ifs <;> ring
        rw [hsum]; ring
      · simp [perturb, hk']
    simp_rw [hk_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
  let φ : ℝ → ℝ := fun t ↦ M.beckmannPotential L (perturb t)
  have hφ_deriv : HasDerivAt φ (M.routeCost f k q - M.routeCost f k p) 0 := by
    have hsum_d : HasDerivAt (fun t ↦ ∑ e ∈ M.edges, L e (M.edgeLoad (perturb t) e))
        (∑ e ∈ M.edges, M.latency e (M.edgeLoad f e) *
          (M.weight k * ((if e ∈ q then (1 : ℝ) else 0) - (if e ∈ p then 1 else 0)))) 0 := by
      have hfun_eq : (fun t ↦ ∑ e ∈ M.edges, L e (M.edgeLoad (perturb t) e)) =
          ∑ e ∈ M.edges, fun t ↦ L e (M.edgeLoad (perturb t) e) := by
        funext t; exact (Finset.sum_apply t M.edges
          (fun e t' ↦ L e (M.edgeLoad (perturb t') e))).symm
      rw [hfun_eq]
      refine HasDerivAt.sum
        (A := fun e t ↦ L e (M.edgeLoad (perturb t) e))
        (A' := fun e ↦ M.latency e (M.edgeLoad f e) *
          (M.weight k * ((if e ∈ q then (1 : ℝ) else 0) - (if e ∈ p then 1 else 0)))) fun e _ ↦ ?_
      have hlin : HasDerivAt (fun t ↦ M.edgeLoad (perturb t) e)
          (M.weight k * ((if e ∈ q then (1 : ℝ) else 0) - (if e ∈ p then 1 else 0))) 0 := by
        simp_rw [hload_pert, mul_assoc]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (M.weight k * ((if e ∈ q then (1 : ℝ) else 0) - (if e ∈ p then 1 else 0)))).const_add
          (M.edgeLoad f e)
      have hcomp := (hderiv e (M.edgeLoad (perturb 0) e)).comp (0 : ℝ) hlin
      convert hcomp using 1
      · rfl
      · simp [hload_pert]
    have hval : ∑ e ∈ M.edges, M.latency e (M.edgeLoad f e) *
        (M.weight k * ((if e ∈ q then (1 : ℝ) else 0) - (if e ∈ p then 1 else 0))) =
        M.routeCost f k q - M.routeCost f k p := by
      have hsub_q : q ⊆ M.edges := M.subset_edges k q hq
      have hsub_p : p ⊆ M.edges := M.subset_edges k p hp
      have hsum_ind : ∀ s : Finset E, s ⊆ M.edges →
          ∑ e ∈ M.edges, M.latency e (M.edgeLoad f e) * (if e ∈ s then (1 : ℝ) else 0) =
            ∑ e ∈ s, M.latency e (M.edgeLoad f e) := by
        intro s hs
        calc ∑ e ∈ M.edges, M.latency e (M.edgeLoad f e) * (if e ∈ s then (1 : ℝ) else 0)
            = ∑ e ∈ M.edges.filter (· ∈ s), M.latency e (M.edgeLoad f e) := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
          _ = ∑ e ∈ s, M.latency e (M.edgeLoad f e) := by
              have : M.edges.filter (· ∈ s) = s := by
                ext e; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs h, h⟩⟩
              rw [this]
      have hrew : ∀ e : E, M.latency e (M.edgeLoad f e) *
          (M.weight k * ((if e ∈ q then (1 : ℝ) else 0) - (if e ∈ p then 1 else 0))) =
          M.weight k * (M.latency e (M.edgeLoad f e) * (if e ∈ q then 1 else 0)) -
          M.weight k * (M.latency e (M.edgeLoad f e) * (if e ∈ p then 1 else 0)) := fun _ ↦ by
        ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ind q hsub_q, hsum_ind p hsub_p]
      rfl
    rw [hval] at hsum_d
    exact hsum_d
  have h0_eq : perturb 0 = f := by funext k' r; simp [perturb]
  have hmin_0 : IsMinOn φ (Icc 0 (f k p)) 0 := fun t ht ↦ by
    dsimp only [φ]; rw [h0_eq]; exact hmin (perturb t) (hfeas t ht)
  have hslope_nn : 0 ≤ M.routeCost f k q - M.routeCost f k p := by
    have htend : Filter.Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (nhdsWithin 0 (Ioi 0))
        (nhds (M.routeCost f k q - M.routeCost f k p)) := by
      have h := hφ_deriv.tendsto_slope_zero_right
      simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using h
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 ≤ (φ t - φ 0) / t := by
      filter_upwards [Ioo_mem_nhdsGT hfp] with t ⟨ht0, htf⟩
      exact div_nonneg (sub_nonneg.mpr (hmin_0 ⟨ht0.le, htf.le⟩)) ht0.le
    exact ge_of_tendsto htend hev
  linarith

end MultiClassWardrop

end MultiClassNonatomic

end OptimizationDynamics.Game
