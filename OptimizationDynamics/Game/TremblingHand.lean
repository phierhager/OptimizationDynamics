/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.Existence
public import OptimizationDynamics.Game.MixedExtension
import OptimizationDynamics.Game.NashExistence

/-!
# Trembling-hand perfect equilibria

This module formalizes Selten's trembling-hand perfection (`10.16`) for finite mixed-extension
games:

1. **Trembling polytopes**: `lowerBoundSimplex α d` (`p ∈ simplex α` with `d a ≤ p a` for all `a`)
   and its uniform special case `perturbedSimplex α ε`. Both are closed, compact, convex, and
   nonempty when `0 ≤ d` and `∑ a, d a ≤ 1` (resp. `0 ≤ ε ≤ 1`).
2. **Perturbed equilibria**: `perturbedGame ℓ d` restricts player `i` to
   `lowerBoundSimplex (A i) (d i)`. Existence of perturbed Nash equilibria
   (`exists_isPerturbedNashEquilibrium`) follows from `VI.exists_isVISolution_of_continuousOn`.
3. **Trembling-hand perfection**: `IsTremblingHandPerfect ℓ x` requires `x` to be the limit of
   equilibria of full-support lower-bound perturbations `d n → 0`. Every finite game admits a
   trembling-hand perfect equilibrium (`exists_isTremblingHandPerfect`), every trembling-hand
   perfect equilibrium is a Nash equilibrium (`isTremblingHandPerfect_isNashEquilibrium`), and
   every weakly dominated pure action receives probability zero
   (`isTremblingHandPerfect_zero_of_weaklyDominated`).
-/

@[expose] public section

open Finset Set Filter Topology

namespace OptimizationDynamics.Game

section TremblingSimplex

variable {α : Type*} [Fintype α]

/-- Sub-simplex of distributions `p ∈ simplex α` placing at least mass `d a` on each `a : α`. -/
def lowerBoundSimplex (α : Type*) [Fintype α] (d : α → ℝ) : Set (α → ℝ) :=
  {p ∈ simplex α | ∀ a, d a ≤ p a}

/-- Uniform `ε`-trembling simplex: distributions in `simplex α` placing mass at least `ε / |α|`
on every pure action `a : α`. -/
def perturbedSimplex (α : Type*) [Fintype α] (ε : ℝ) : Set (α → ℝ) :=
  lowerBoundSimplex α (fun _ ↦ ε / Fintype.card α)

lemma mem_lowerBoundSimplex_iff {d p : α → ℝ} :
    p ∈ lowerBoundSimplex α d ↔ p ∈ simplex α ∧ ∀ a, d a ≤ p a :=
  Iff.rfl

lemma lowerBoundSimplex_subset_simplex (d : α → ℝ) : lowerBoundSimplex α d ⊆ simplex α :=
  fun _ hp ↦ hp.1

lemma perturbedSimplex_subset_simplex (ε : ℝ) : perturbedSimplex α ε ⊆ simplex α :=
  lowerBoundSimplex_subset_simplex _

lemma convex_lowerBoundSimplex (d : α → ℝ) : Convex ℝ (lowerBoundSimplex α d) := by
  refine convex_simplex.inter fun x hx y hy s t hs ht hst a ↦ ?_
  calc d a = s * d a + t * d a := by rw [← add_mul, hst, one_mul]
    _ ≤ s * x a + t * y a := add_le_add
        (mul_le_mul_of_nonneg_left (hx a) hs)
        (mul_le_mul_of_nonneg_left (hy a) ht)

lemma convex_perturbedSimplex (ε : ℝ) : Convex ℝ (perturbedSimplex α ε) :=
  convex_lowerBoundSimplex _

lemma isClosed_lowerBoundSimplex (d : α → ℝ) : IsClosed (lowerBoundSimplex α d) := by
  refine isClosed_simplex.inter ?_
  change IsClosed {p : α → ℝ | ∀ a, d a ≤ p a}
  have hset : {p : α → ℝ | ∀ a, d a ≤ p a} = ⋂ a, {p : α → ℝ | d a ≤ p a} := by
    ext p; simp
  rw [hset]
  exact isClosed_iInter fun a ↦ isClosed_le continuous_const
    (continuous_apply a : Continuous fun p : α → ℝ ↦ p a)

lemma isCompact_lowerBoundSimplex (d : α → ℝ) : IsCompact (lowerBoundSimplex α d) :=
  isCompact_simplex.of_isClosed_subset (isClosed_lowerBoundSimplex d)
    (lowerBoundSimplex_subset_simplex d)

lemma isCompact_perturbedSimplex (ε : ℝ) : IsCompact (perturbedSimplex α ε) :=
  isCompact_lowerBoundSimplex _

lemma simplexBarycenter_mem_perturbedSimplex [Nonempty α] {ε : ℝ} (hε : ε ≤ 1) :
    simplexBarycenter α ∈ perturbedSimplex α ε := by
  refine ⟨simplexBarycenter_mem_simplex, fun _ ↦ ?_⟩
  simp only [simplexBarycenter]
  exact (div_le_div_of_nonneg_right hε (Nat.cast_nonneg (Fintype.card α))).trans_eq (one_div _)

lemma nonempty_lowerBoundSimplex [Nonempty α] {d : α → ℝ}
    (hd_nn : ∀ a, 0 ≤ d a) (hd_sum : ∑ a, d a ≤ 1) :
    (lowerBoundSimplex α d).Nonempty := by
  classical
  let a₀ : α := Classical.arbitrary α
  let e : α → ℝ := fun a ↦ if a = a₀ then 1 else 0
  have he_nn : ∀ a, 0 ≤ e a := fun a ↦ by by_cases ha : a = a₀ <;> simp [e, ha]
  have he_sum : ∑ a, e a = 1 := by simp [e]
  let r : α → ℝ := fun a ↦ (1 - ∑ b, d b) * e a + d a
  refine ⟨r, mem_simplex.mpr ⟨fun a ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hd_sum)
    (he_nn a)) (hd_nn a), ?_⟩, fun a ↦ ?_⟩
  · simp only [r, sum_add_distrib, ← mul_sum, he_sum, mul_one]
    ring
  · have hmul : 0 ≤ (1 - ∑ b, d b) * e a := mul_nonneg (sub_nonneg.mpr hd_sum) (he_nn a)
    linarith

lemma single_perturbation_mem_lowerBoundSimplex [DecidableEq α] {d : α → ℝ}
    (hd_nn : ∀ c, 0 ≤ d c) (hd_sum : ∑ c, d c ≤ 1) (b : α) :
    (fun c ↦ (1 - ∑ a, d a) * (if c = b then (1 : ℝ) else 0) + d c) ∈ lowerBoundSimplex α d := by
  have he_nn : ∀ c, 0 ≤ (if c = b then (1 : ℝ) else 0) := fun c ↦ by
    by_cases hc : c = b <;> simp [hc]
  have he_sum : ∑ c : α, (if c = b then (1 : ℝ) else 0) = 1 := by simp
  refine ⟨mem_simplex.mpr ⟨fun c ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hd_sum)
    (he_nn c)) (hd_nn c), ?_⟩, fun c ↦ ?_⟩
  · simp only [sum_add_distrib, ← mul_sum, he_sum, mul_one]
    ring
  · have hmul : 0 ≤ (1 - ∑ a, d a) * (if c = b then (1 : ℝ) else 0) :=
      mul_nonneg (sub_nonneg.mpr hd_sum) (he_nn c)
    linarith

end TremblingSimplex

section TremblingHandPerfection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Constrained mixed-extension game where player `i` must place at least probability `d i a` on
each pure action `a : A i`. -/
def perturbedGame (ℓ : ι → (∀ j, A j) → ℝ) (d : ∀ i, A i → ℝ) : Game ι (fun i ↦ A i → ℝ) where
  strategies i := lowerBoundSimplex (A i) (d i)
  loss := expectedLoss ℓ

lemma mem_profiles_perturbedGame {ℓ : ι → (∀ j, A j) → ℝ} {d : ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} :
    x ∈ (perturbedGame ℓ d).profiles ↔ ∀ i, x i ∈ lowerBoundSimplex (A i) (d i) :=
  mem_profiles _

private lemma continuous_expectedLoss (ℓ : ι → (∀ j, A j) → ℝ) (i : ι) :
    Continuous (expectedLoss ℓ i) := by
  unfold expectedLoss
  refine continuous_finsetSum _ fun a _ ↦ ?_
  exact (continuous_finsetProd _ fun j _ ↦ (continuous_apply (a j)).comp
    (continuous_apply j)).mul continuous_const

/-- **Existence of perturbed Nash equilibrium (`10.16`).** Whenever the minimum trembling weights
satisfy `0 ≤ d i a` and `∑ a, d i a ≤ 1` for every player `i`, the constrained game
`perturbedGame ℓ d` admits a Nash equilibrium. -/
@[main_result, folklore]
theorem exists_isPerturbedNashEquilibrium [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) (d : ∀ i, A i → ℝ)
    (hd_nn : ∀ i a, 0 ≤ d i a) (hd_sum : ∀ i, ∑ a, d i a ≤ 1) :
    ∃ x, (perturbedGame ℓ d).IsNashEquilibrium x := by
  classical
  have hconv : Convex ℝ (perturbedGame ℓ d).profiles :=
    convex_pi fun i _ ↦ convex_lowerBoundSimplex (d i)
  have hcomp : IsCompact (perturbedGame ℓ d).profiles :=
    isCompact_univ_pi fun i ↦ isCompact_lowerBoundSimplex (d i)
  have hne : (perturbedGame ℓ d).profiles.Nonempty := by
    choose r hr using fun i ↦ nonempty_lowerBoundSimplex (hd_nn i) (hd_sum i)
    exact ⟨r, fun i _ ↦ hr i⟩
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_continuousOn hconv hcomp hne
    (continuous_operator_mixedExtension ℓ).continuousOn
  refine ⟨x, hx.1, fun i y hy ↦ ?_⟩
  have hdev_mem : deviate x i y ∈ (perturbedGame ℓ d).profiles := fun j _ ↦ by
    by_cases hj : j = i
    · subst hj; simpa [deviate_same] using hy
    · rw [deviate_of_ne _ hj]; exact hx.1 j (mem_univ j)
  have hvi := hx.2 hdev_mem
  have hgrad : (mixedExtension ℓ).operator x (deviate x i y - x) =
      expectedLoss ℓ i (deviate x i y) - expectedLoss ℓ i x := by
    rw [operator_mixedExtension_apply, expectedLoss_deviate_eq_sum_mul_lossVector,
      expectedLoss_eq_sum_mul_lossVector]
    have hsum : (∑ j, ∑ b, (deviate x i y - x) j b * lossVector ℓ j x b) =
        ∑ b, (y b - x i b) * lossVector ℓ i x b := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      have hother : ∑ j ∈ Finset.univ.erase i, ∑ b, (deviate x i y - x) j b * lossVector ℓ j x b =
          0 := by
        refine sum_eq_zero fun j hj ↦ sum_eq_zero fun b _ ↦ ?_
        have hne : j ≠ i := ne_of_mem_erase hj
        simp [deviate_of_ne _ hne]
      rw [hother, add_zero]
      refine sum_congr rfl fun b _ ↦ ?_
      simp [deviate_same]
    rw [hsum]
    simp only [sub_mul, sum_sub_distrib]
  change expectedLoss ℓ i x ≤ expectedLoss ℓ i (deviate x i y)
  linarith

/-- In any equilibrium `x` of a perturbed game `perturbedGame ℓ d`, any pure action `a` whose
expected loss strictly exceeds the expected loss of some other pure action `b` receives exactly
its minimum trembling weight `d i a`. -/
lemma isPerturbedNashEquilibrium_eq_lowerBound_of_lt [∀ i, DecidableEq (A i)]
    {ℓ : ι → (∀ j, A j) → ℝ} {d : ∀ i, A i → ℝ} {x : ∀ i, A i → ℝ}
    (hx : (perturbedGame ℓ d).IsNashEquilibrium x)
    {i : ι} (hd_nn : ∀ c, 0 ≤ d i c) {a b : A i}
    (hlt : lossVector ℓ i x b < lossVector ℓ i x a) :
    x i a = d i a := by
  have hx_mem : x i ∈ lowerBoundSimplex (A i) (d i) := hx.1 i (mem_univ i)
  refine le_antisymm ?_ (hx_mem.2 a)
  by_contra hgt
  push Not at hgt
  have hab : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlt
  let η : ℝ := x i a - d i a
  have hη : 0 < η := sub_pos.mpr hgt
  let y : A i → ℝ := fun c ↦ if c = a then d i a else if c = b then x i b + η else x i c
  have hy_mem : y ∈ lowerBoundSimplex (A i) (d i) := by
    refine ⟨mem_simplex.mpr ⟨fun c ↦ ?_, ?_⟩, fun c ↦ ?_⟩
    · dsimp only [y]
      split_ifs with hca hcb
      · exact hd_nn a
      · exact add_nonneg (nonneg_of_mem_simplex hx_mem.1 b) hη.le
      · exact nonneg_of_mem_simplex hx_mem.1 c
    · have hsum_diff : ∑ c, y c = ∑ c, x i c := by
        have hstep : ∀ c, y c - x i c = (if c = a then -η else 0) + if c = b then η else 0 := by
          intro c
          dsimp only [y]
          by_cases hca : c = a
          · subst hca; simp [hab, η]
          · by_cases hcb : c = b
            · subst hcb; simp [hca]
            · simp [hca, hcb]
        rw [← sub_eq_zero, ← sum_sub_distrib]
        simp [hstep, sum_add_distrib, sum_ite_eq']
      rw [hsum_diff]
      exact sum_eq_one_of_mem_simplex hx_mem.1
    · dsimp only [y]
      by_cases hca : c = a
      · subst hca; simp
      · by_cases hcb : c = b
        · subst hcb
          simp only [hca, ↓reduceIte]
          exact le_trans (hx_mem.2 c) (le_add_of_nonneg_right hη.le)
        · simp only [hca, hcb, ↓reduceIte]
          exact hx_mem.2 c
  have hopt : expectedLoss ℓ i x ≤ expectedLoss ℓ i (deviate x i y) := hx.2 i y hy_mem
  have hdiff : expectedLoss ℓ i (deviate x i y) - expectedLoss ℓ i x =
      η * (lossVector ℓ i x b - lossVector ℓ i x a) := by
    rw [expectedLoss_deviate_eq_sum_mul_lossVector, expectedLoss_eq_sum_mul_lossVector,
      ← sum_sub_distrib]
    have hterm : ∀ c, y c * lossVector ℓ i x c - x i c * lossVector ℓ i x c =
        (if c = b then η * lossVector ℓ i x b else 0) -
          if c = a then η * lossVector ℓ i x a else 0 := by
      intro c
      dsimp only [y]
      by_cases hca : c = a
      · subst hca; simp [hab, η]; ring
      · by_cases hcb : c = b
        · subst hcb; simp [hca]; ring
        · simp [hca, hcb]
    simp_rw [hterm, sum_sub_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hneg : η * (lossVector ℓ i x b - lossVector ℓ i x a) < 0 :=
    mul_neg_of_pos_of_neg hη (sub_neg.mpr hlt)
  linarith

/-- **Trembling-hand perfect equilibrium (`10.16`, Selten 1975).** A mixed strategy profile `x`
is trembling-hand perfect if it is the limit of Nash equilibria `xSeq n` of full-support
lower-bound perturbations `d n → 0`. -/
def IsTremblingHandPerfect (ℓ : ι → (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ) : Prop :=
  ∃ (d : ℕ → ∀ i, A i → ℝ) (xSeq : ℕ → ∀ i, A i → ℝ),
    (∀ n i a, 0 < d n i a) ∧
    (∀ n i, ∑ a, d n i a ≤ 1) ∧
    (∀ i a, Tendsto (fun n ↦ d n i a) atTop (𝓝 0)) ∧
    (∀ n, (perturbedGame ℓ (d n)).IsNashEquilibrium (xSeq n)) ∧
    Tendsto xSeq atTop (𝓝 x)

/-- **Existence of trembling-hand perfect equilibrium (`10.16`, Selten 1975).** Every finite game
with nonempty action sets admits a trembling-hand perfect equilibrium, obtained as a cluster point
of uniform `(1 / (n + 1))`-perturbed Nash equilibria. -/
@[main_result, folklore]
theorem exists_isTremblingHandPerfect [∀ i, Nonempty (A i)] (ℓ : ι → (∀ j, A j) → ℝ) :
    ∃ x, IsTremblingHandPerfect ℓ x := by
  classical
  let d : ℕ → ∀ i, A i → ℝ := fun n i _ ↦ (1 : ℝ) / ((n + 1 : ℕ) * Fintype.card (A i))
  have hd_pos : ∀ n i a, 0 < d n i a := fun n i _ ↦
    div_pos zero_lt_one (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
      (Nat.cast_pos.mpr Fintype.card_pos))
  have hd_sum : ∀ n i, ∑ a : A i, d n i a ≤ 1 := fun n i ↦ by
    have hcard : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hrew : (∑ a : A i, d n i a) = (1 : ℝ) / (n + 1 : ℕ) := by
      simp only [d, sum_const, card_univ, nsmul_eq_mul]
      field_simp [hcard]
    rw [hrew]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (Nat.cast_nonneg _)
  have hd_tendsto : ∀ i a, Tendsto (fun n ↦ d n i a) atTop (𝓝 0) := fun i _ ↦ by
    have hbot : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Fintype.card (A i)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (Nat.cast_pos.mpr Fintype.card_pos)
    exact tendsto_const_nhds.div_atTop hbot
  choose xSeq hxSeq using fun n ↦ exists_isPerturbedNashEquilibrium ℓ (d n)
    (fun i a ↦ (hd_pos n i a).le) (hd_sum n)
  have hx_mem : ∀ n, xSeq n ∈ (mixedExtension ℓ).profiles :=
    fun n i _ ↦ ((hxSeq n).1 i (mem_univ i)).1
  have hcomp : IsCompact (mixedExtension ℓ).profiles :=
    isCompact_univ_pi fun _ ↦ isCompact_simplex
  obtain ⟨x, _, φ, hφ_strict, hφ_lim⟩ := hcomp.tendsto_subseq hx_mem
  refine ⟨x, fun n ↦ d (φ n), fun n ↦ xSeq (φ n),
    fun n ↦ hd_pos (φ n), fun n ↦ hd_sum (φ n),
    fun i a ↦ (hd_tendsto i a).comp hφ_strict.tendsto_atTop,
    fun n ↦ hxSeq (φ n), hφ_lim⟩

/-- **Trembling-hand perfection refines Nash equilibrium (`10.16`, Selten 1975).** Every
trembling-hand perfect equilibrium of a finite game is a mixed Nash equilibrium. -/
@[main_result, folklore]
theorem isTremblingHandPerfect_isNashEquilibrium {ℓ : ι → (∀ j, A j) → ℝ} {x : ∀ i, A i → ℝ}
    (hx : IsTremblingHandPerfect ℓ x) :
    (mixedExtension ℓ).IsNashEquilibrium x := by
  classical
  rcases hx with ⟨d, xSeq, hd_pos, hd_sum, hd_tendsto, hxSeq, hx_lim⟩
  rw [isNashEquilibrium_mixedExtension_iff]
  refine ⟨fun i ↦ isClosed_simplex.mem_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp
    hx_lim) (Eventually.of_forall fun n ↦ ((hxSeq n).1 i (mem_univ i)).1), fun i b ↦ ?_⟩
  let ySeq : ℕ → A i → ℝ := fun n c ↦
    (1 - ∑ a, d n i a) * (if c = b then (1 : ℝ) else 0) + d n i c
  have hy_mem : ∀ n, ySeq n ∈ lowerBoundSimplex (A i) (d n i) := fun n ↦
    single_perturbation_mem_lowerBoundSimplex (fun a ↦ (hd_pos n i a).le) (hd_sum n i) b
  have hy_lim : Tendsto ySeq atTop (𝓝 (Pi.single b (1 : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro c
    have hsum_lim : Tendsto (fun n ↦ ∑ a, d n i a) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum univ fun a _ ↦ hd_tendsto i a
    have hsingle : (Pi.single b (1 : ℝ) : A i → ℝ) c = if c = b then (1 : ℝ) else 0 := by
      by_cases hcb : c = b <;> simp [hcb]
    rw [hsingle]
    simpa [ySeq] using ((tendsto_const_nhds (x := (1 : ℝ)).sub hsum_lim).mul_const
      (if c = b then (1 : ℝ) else 0)).add (hd_tendsto i c)
  have hdev_lim : Tendsto (fun n ↦ deviate (xSeq n) i (ySeq n)) atTop
      (𝓝 (deviate x i (Pi.single b (1 : ℝ)))) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hj : j = i
    · subst hj; simpa [deviate_same] using hy_lim
    · simp_rw [deviate_of_ne _ hj]
      exact (continuous_apply j).continuousAt.tendsto.comp hx_lim
  have hle_seq : ∀ n, expectedLoss ℓ i (xSeq n) ≤ expectedLoss ℓ i (deviate (xSeq n) i (ySeq n)) :=
    fun n ↦ (hxSeq n).2 i (ySeq n) (hy_mem n)
  exact le_of_tendsto_of_tendsto ((continuous_expectedLoss ℓ i).continuousAt.tendsto.comp hx_lim)
    ((continuous_expectedLoss ℓ i).continuousAt.tendsto.comp hdev_lim)
    (Eventually.of_forall hle_seq)

/-- A pure action `a : A i` is *weakly dominated* by a mixed strategy `q ∈ simplex (A i)` if
against every pure opponent profile `q` achieves loss at most that of `a`, and strictly less loss
against at least one opponent profile. -/
def IsWeaklyDominated (ℓ : ι → (∀ j, A j) → ℝ) (i : ι) (a : A i) : Prop :=
  ∃ q : A i → ℝ, q ∈ simplex (A i) ∧
    (∀ s : ∀ j, A j, ∑ b, q b * ℓ i (deviate s i b) ≤ ℓ i (deviate s i a)) ∧
    (∃ s : ∀ j, A j, ∑ b, q b * ℓ i (deviate s i b) < ℓ i (deviate s i a))

/-- **Weakly dominated actions get zero weight under trembling-hand perfection (`10.16`).** In any
trembling-hand perfect equilibrium `x`, any weakly dominated pure action `a : A i` is played with
exact probability `x i a = 0`. -/
@[main_result, folklore]
theorem isTremblingHandPerfect_zero_of_weaklyDominated
    {ℓ : ι → (∀ j, A j) → ℝ} {x : ∀ i, A i → ℝ}
    (hx : IsTremblingHandPerfect ℓ x) {i : ι} {a : A i} (hdom : IsWeaklyDominated ℓ i a) :
    x i a = 0 := by
  classical
  rcases hx with ⟨d, xSeq, hd_pos, _, hd_tendsto, hxSeq, hx_lim⟩
  rcases hdom with ⟨q, hq_sim, hle_all, s₀, hlt_s₀⟩
  have hxeq : ∀ n, xSeq n i a = d n i a := by
    intro n
    have hstrict_q : ∑ b, q b * lossVector ℓ i (xSeq n) b < lossVector ℓ i (xSeq n) a := by
      have hexp : ∀ b, lossVector ℓ i (xSeq n) b =
          ∑ r : (∀ j : {j // j ≠ i}, A j),
            (∏ j : {j // j ≠ i}, xSeq n j (r j)) *
              ℓ i ((Equiv.piSplitAt i A).symm (b, r)) := by
        intro b
        rw [lossVector, expectedLoss, sum_prod_mul_eq_sum_mul _ i]
        have hterm : ∀ c : A i,
            deviate (xSeq n) i (Pi.single b (1 : ℝ)) i c *
              ∑ r : (∀ j : {j // j ≠ i}, A j),
                (∏ j : {j // j ≠ i}, deviate (xSeq n) i (Pi.single b (1 : ℝ)) j (r j)) *
                  ℓ i ((Equiv.piSplitAt i A).symm (c, r)) =
              if c = b then
                ∑ r : (∀ j : {j // j ≠ i}, A j),
                  (∏ j : {j // j ≠ i}, xSeq n j (r j)) *
                    ℓ i ((Equiv.piSplitAt i A).symm (c, r))
              else 0 := by
          intro c
          rw [deviate_same]
          have hother : ∀ r : (∀ j : {j // j ≠ i}, A j),
              (∏ j : {j // j ≠ i}, deviate (xSeq n) i (Pi.single b (1 : ℝ)) j (r j)) =
                ∏ j : {j // j ≠ i}, xSeq n j (r j) := fun r ↦
            prod_congr rfl fun j _ ↦ by rw [deviate_of_ne _ j.2]
          simp_rw [hother]
          by_cases hcb : c = b
          · subst hcb; simp
          · simp [hcb]
        simp_rw [hterm]
        simp
      have hterm_le : ∀ r : (∀ j : {j // j ≠ i}, A j),
          (∏ j : {j // j ≠ i}, xSeq n j (r j)) *
            (∑ b, q b * ℓ i ((Equiv.piSplitAt i A).symm (b, r))) ≤
            (∏ j : {j // j ≠ i}, xSeq n j (r j)) *
              ℓ i ((Equiv.piSplitAt i A).symm (a, r)) := by
        intro r
        have hpos_r : 0 ≤ ∏ j : {j // j ≠ i}, xSeq n j (r j) :=
          prod_nonneg fun j _ ↦
            le_trans (hd_pos n j.1 (r j)).le (((hxSeq n).1 j.1 (mem_univ j.1)).2 (r j))
        refine mul_le_mul_of_nonneg_left ?_ hpos_r
        have hdev_eq : ∀ c, (Equiv.piSplitAt i A).symm (c, r) =
            deviate ((Equiv.piSplitAt i A).symm (a, r)) i c := by
          intro c
          ext j
          by_cases hj : j = i
          · subst hj; simp [deviate_same]
          · simp [deviate_of_ne _ hj, piSplitAt_symm_apply_of_ne _ _ _ hj]
        have hrew := hle_all ((Equiv.piSplitAt i A).symm (a, r))
        have hrew1 : (∑ b, q b * ℓ i ((Equiv.piSplitAt i A).symm (b, r))) =
            ∑ b, q b * ℓ i (deviate ((Equiv.piSplitAt i A).symm (a, r)) i b) := by
          refine sum_congr rfl fun b _ ↦ ?_; rw [hdev_eq b]
        have hself : deviate ((Equiv.piSplitAt i A).symm (a, r)) i a =
            (Equiv.piSplitAt i A).symm (a, r) := (hdev_eq a).symm
        rw [hself] at hrew
        rw [hrew1]
        exact hrew
      let r₀ : ∀ j : {j // j ≠ i}, A j := fun j ↦ s₀ j.1
      have hpos_r₀ : 0 < ∏ j : {j // j ≠ i}, xSeq n j (r₀ j) :=
        prod_pos fun j _ ↦
          lt_of_lt_of_le (hd_pos n j.1 (r₀ j)) (((hxSeq n).1 j.1 (mem_univ j.1)).2 (r₀ j))
      have hlt_r₀ : (∏ j : {j // j ≠ i}, xSeq n j (r₀ j)) *
            (∑ b, q b * ℓ i ((Equiv.piSplitAt i A).symm (b, r₀))) <
            (∏ j : {j // j ≠ i}, xSeq n j (r₀ j)) *
              ℓ i ((Equiv.piSplitAt i A).symm (a, r₀)) := by
        refine mul_lt_mul_of_pos_left ?_ hpos_r₀
        have hdev_eq : ∀ c, (Equiv.piSplitAt i A).symm (c, r₀) = deviate s₀ i c := by
          intro c
          ext j
          by_cases hj : j = i
          · subst hj; simp [deviate_same]
          · simp [deviate_of_ne _ hj, piSplitAt_symm_apply_of_ne _ _ _ hj, r₀]
        have hrew1 : (∑ b, q b * ℓ i ((Equiv.piSplitAt i A).symm (b, r₀))) =
            ∑ b, q b * ℓ i (deviate s₀ i b) := by
          refine sum_congr rfl fun b _ ↦ ?_; rw [hdev_eq b]
        rw [hrew1, hdev_eq a]
        exact hlt_s₀
      have hsum_lt := sum_lt_sum (fun r _ ↦ hterm_le r) ⟨r₀, mem_univ r₀, hlt_r₀⟩
      have hL : ∑ b, q b * lossVector ℓ i (xSeq n) b =
          ∑ r : (∀ j : {j // j ≠ i}, A j),
            (∏ j : {j // j ≠ i}, xSeq n j (r j)) *
              (∑ b, q b * ℓ i ((Equiv.piSplitAt i A).symm (b, r))) := by
        simp_rw [hexp, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ ↦ ?_
        refine sum_congr rfl fun b _ ↦ ?_
        ring
      have hR : lossVector ℓ i (xSeq n) a =
          ∑ r : (∀ j : {j // j ≠ i}, A j),
            (∏ j : {j // j ≠ i}, xSeq n j (r j)) *
              ℓ i ((Equiv.piSplitAt i A).symm (a, r)) := hexp a
      linarith
    have hb : ∃ b, lossVector ℓ i (xSeq n) b < lossVector ℓ i (xSeq n) a := by
      by_contra hnone
      push Not at hnone
      have hge : lossVector ℓ i (xSeq n) a ≤ ∑ b, q b * lossVector ℓ i (xSeq n) b := by
        calc lossVector ℓ i (xSeq n) a
            = ∑ b, q b * lossVector ℓ i (xSeq n) a := by
                rw [← sum_mul, sum_eq_one_of_mem_simplex hq_sim, one_mul]
          _ ≤ ∑ b, q b * lossVector ℓ i (xSeq n) b :=
              sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hnone b)
                (nonneg_of_mem_simplex hq_sim b)
      linarith
    obtain ⟨b, hlt⟩ := hb
    exact isPerturbedNashEquilibrium_eq_lowerBound_of_lt (hxSeq n)
      (fun c ↦ (hd_pos n i c).le) hlt
  have hx_tendsto : Tendsto (fun n ↦ xSeq n i a) atTop (𝓝 (x i a)) :=
    (continuous_apply a).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hx_lim)
  have hxeq_lim : Tendsto (fun n ↦ xSeq n i a) atTop (𝓝 0) := by
    simpa [hxeq] using hd_tendsto i a
  exact tendsto_nhds_unique hx_tendsto hxeq_lim

end TremblingHandPerfection

end OptimizationDynamics.Game
