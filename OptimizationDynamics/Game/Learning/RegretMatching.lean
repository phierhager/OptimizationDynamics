/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Geometry.Simplex.Basic
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Game.MixedExtension

/-!
# Regret matching algorithms, stationary distributions, and swap/internal regret

Definitions and simplex-invariance properties for:
* Stationary distributions on finite simplices via Brouwer's fixed-point theorem
  (`exists_stationary_simplex`);
* Regret matching (`11.05`), Regret Matching+ (`11.06`);
* Blum–Mansour swap-regret state (`11.07`) and Hart–Mas-Colell pairwise internal-regret
  state (`11.08`).
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

section StationaryDistribution

/-- **Stationary distribution of a finite stochastic matrix.** For any finite nonempty state space
`α` and row-stochastic transition weights `Q : α → α → ℝ` (`∀ i, Q i ∈ simplex α`), Brouwer's
fixed-point theorem on `simplex α` yields a stationary distribution `x ∈ simplex α` satisfying
`∑ i, x i * Q i j = x j` for all `j`. -/
@[main_result, folklore]
theorem exists_stationary_simplex {α : Type*} [Fintype α] [Nonempty α] (Q : α → α → ℝ)
    (hQ : ∀ i, Q i ∈ simplex α) :
    ∃ x ∈ simplex α, ∀ j, ∑ i, x i * Q i j = x j := by
  let T : (α → ℝ) → (α → ℝ) := fun x j ↦ ∑ i, x i * Q i j
  have hmaps : MapsTo T (simplex α) (simplex α) := fun x hx ↦ by
    refine mem_simplex.mpr ⟨fun j ↦ sum_nonneg fun i _ ↦
      mul_nonneg (nonneg_of_mem_simplex hx i) (nonneg_of_mem_simplex (hQ i) j), ?_⟩
    calc ∑ j, T x j = ∑ j, ∑ i, x i * Q i j := rfl
      _ = ∑ i, x i * ∑ j, Q i j := by rw [sum_comm]; simp_rw [← mul_sum]
      _ = ∑ i, x i * 1 := by simp_rw [sum_eq_one_of_mem_simplex (hQ _)]
      _ = 1 := by simp [sum_eq_one_of_mem_simplex hx]
  have hcont : Continuous T :=
    continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).mul continuous_const
  obtain ⟨x, hx, hfx⟩ := OptimizationDynamics.brouwer_fixedPoint (s := simplex α)
    convex_simplex isCompact_simplex ⟨simplexBarycenter α, simplexBarycenter_mem_simplex⟩
    hmaps hcont.continuousOn
  exact ⟨x, hx, fun j ↦ congr_fun hfx j⟩

/-- Canonical choice of stationary distribution for a finite row-stochastic kernel. -/
noncomputable def stationarySimplex {α : Type*} [Fintype α] [Nonempty α]
    (Q : α → α → ℝ) : α → ℝ :=
  open scoped Classical in
  if hQ : ∀ i, Q i ∈ simplex α then (exists_stationary_simplex Q hQ).choose
  else simplexBarycenter α

theorem stationarySimplex_mem {α : Type*} [Fintype α] [Nonempty α]
    (Q : α → α → ℝ) : stationarySimplex Q ∈ simplex α := by
  classical
  dsimp only [stationarySimplex]
  split_ifs with hQ
  · exact (exists_stationary_simplex Q hQ).choose_spec.1
  · exact simplexBarycenter_mem_simplex

theorem stationarySimplex_eq {α : Type*} [Fintype α] [Nonempty α]
    (Q : α → α → ℝ) (hQ : ∀ i, Q i ∈ simplex α) (j : α) :
    ∑ i, stationarySimplex Q i * Q i j = stationarySimplex Q j := by
  classical
  have hdef : stationarySimplex Q = (exists_stationary_simplex Q hQ).choose := by
    dsimp only [stationarySimplex]
    exact dite_eq_left hQ
  rw [hdef]
  exact (exists_stationary_simplex Q hQ).choose_spec.2 j

end StationaryDistribution

section Definitions

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- Normalize the positive parts `max (r a) 0` onto `simplex α` (falling back to the uniform
barycenter when all coordinates are nonpositive). -/
noncomputable def posPartSimplexNormalize (r : α → ℝ) : α → ℝ :=
  let S := ∑ a, max (r a) 0
  if S = 0 then simplexBarycenter α else fun a ↦ max (r a) 0 / S

theorem posPartSimplexNormalize_mem (r : α → ℝ) :
    posPartSimplexNormalize r ∈ simplex α := by
  dsimp only [posPartSimplexNormalize]
  split_ifs with hS
  · exact simplexBarycenter_mem_simplex
  · have hS_pos : 0 < ∑ a, max (r a) 0 :=
      lt_of_le_of_ne (sum_nonneg fun a _ ↦ le_max_right _ _) (Ne.symm hS)
    refine mem_simplex.mpr ⟨fun a ↦ div_nonneg (le_max_right _ _) hS_pos.le, ?_⟩
    rw [← sum_div, div_self hS]

/-- Cumulative regret state vector for Hart–Mas-Colell regret matching on finite action set `α`. -/
noncomputable def regretMatchingState (ℓ : ℕ → α → ℝ) : ℕ → α → ℝ :=
  Nat.rec 0 fun t prev a ↦
    prev a + ((∑ b, posPartSimplexNormalize prev b * ℓ t b) - ℓ t a)

/-- Regret matching strategy at round `t`. -/
noncomputable def regretMatchingStrategy (ℓ : ℕ → α → ℝ) (t : ℕ) : α → ℝ :=
  posPartSimplexNormalize (regretMatchingState ℓ t)

theorem regretMatchingStrategy_mem (ℓ : ℕ → α → ℝ) (t : ℕ) :
    regretMatchingStrategy ℓ t ∈ simplex α :=
  posPartSimplexNormalize_mem _

/-- Nonnegative regret accumulator for Regret Matching+ (`11.06`). -/
noncomputable def regretMatchingPlusState (ℓ : ℕ → α → ℝ) : ℕ → α → ℝ :=
  Nat.rec 0 fun t prev a ↦
    max (prev a + ((∑ b, posPartSimplexNormalize prev b * ℓ t b) - ℓ t a)) 0

/-- Regret Matching+ strategy at round `t`. -/
noncomputable def regretMatchingPlusStrategy (ℓ : ℕ → α → ℝ) (t : ℕ) : α → ℝ :=
  posPartSimplexNormalize (regretMatchingPlusState ℓ t)

theorem regretMatchingPlusStrategy_mem (ℓ : ℕ → α → ℝ) (t : ℕ) :
    regretMatchingPlusStrategy ℓ t ∈ simplex α :=
  posPartSimplexNormalize_mem _

/-- Swap regret of mixed action sequence `x` against loss sequence `ℓ` and swap map `φ`. -/
def swapRegret (ℓ : ℕ → α → ℝ) (x : ℕ → α → ℝ) (T : ℕ) (φ : α → α) : ℝ :=
  ∑ t ∈ range T, ∑ a, x t a * (ℓ t a - ℓ t (φ a))

/-- Pairwise internal regret of switching from action `i` to action `j`. -/
def internalRegret (ℓ : ℕ → α → ℝ) (x : ℕ → α → ℝ) (T : ℕ) (i j : α) : ℝ :=
  ∑ t ∈ range T, x t i * (ℓ t i - ℓ t j)

omit [Nonempty α] in
/-- Every pairwise internal regret equals the swap regret of the single-action swap `Function.update
id i j`. -/
theorem internalRegret_eq_swapRegret [DecidableEq α] (ℓ : ℕ → α → ℝ) (x : ℕ → α → ℝ)
    (T : ℕ) (i j : α) :
    internalRegret ℓ x T i j = swapRegret ℓ x T (Function.update id i j) := by
  simp only [internalRegret, swapRegret]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [eq_comm, sum_eq_single i]
  · simp
  · intro a _ ha
    simp [Function.update_of_ne ha]
  · simp

/-- Coupled per-action regret-matching state for the Blum–Mansour swap-regret reduction
(`11.07`). -/
noncomputable def blumMansourRMState (ℓ : ℕ → α → ℝ) : ℕ → α → α → ℝ :=
  Nat.rec (fun _ _ ↦ 0) fun t prev i j ↦
    let q : α → α → ℝ := fun k ↦ posPartSimplexNormalize (prev k)
    let x := stationarySimplex q
    prev i j + x i * ((∑ b, q i b * ℓ t b) - ℓ t j)

/-- Blum–Mansour master strategy driven by `|α|` regret-matching base learners (`11.07`). -/
noncomputable def blumMansourRMStrategy (ℓ : ℕ → α → ℝ) (t : ℕ) : α → ℝ :=
  stationarySimplex (fun i ↦ posPartSimplexNormalize (blumMansourRMState ℓ t i))

theorem blumMansourRMStrategy_mem (ℓ : ℕ → α → ℝ) (t : ℕ) :
    blumMansourRMStrategy ℓ t ∈ simplex α :=
  stationarySimplex_mem _

/-- Pairwise regret-matching transition kernel `Q(i, j)` for the Hart–Mas-Colell internal
regret procedure (`11.08`). -/
noncomputable def hartMasColellRowKernel (R : α → α → ℝ) [DecidableEq α] (i : α) : α → ℝ :=
  let μ := (∑ p : α × α, max (R p.1 p.2) 0) + 1
  fun j ↦ if j = i then 1 - (∑ k ∈ univ.erase i, max (R i k) 0) / μ else max (R i j) 0 / μ

omit [Nonempty α] in
theorem hartMasColellRowKernel_mem [DecidableEq α] (R : α → α → ℝ) (i : α) :
    hartMasColellRowKernel R i ∈ simplex α := by
  let μ := (∑ p : α × α, max (R p.1 p.2) 0) + 1
  have hμ_pos : 0 < μ := by
    have : 0 ≤ ∑ p : α × α, max (R p.1 p.2) 0 := sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  have hsum_erase : ∑ k ∈ univ.erase i, max (R i k) 0 ≤ μ := by
    calc ∑ k ∈ univ.erase i, max (R i k) 0
        ≤ ∑ k : α, max (R i k) 0 := sum_le_univ_sum_of_nonneg fun k ↦ le_max_right _ _
      _ = ∑ p ∈ univ.filter (fun p : α × α ↦ p.1 = i), max (R p.1 p.2) 0 := by
            rw [← Finset.sum_image (f := fun p : α × α ↦ max (R p.1 p.2) 0)
              (g := fun k ↦ (i, k)) (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)]
            congr 1
            ext ⟨a, b⟩
            simp [eq_comm]
      _ ≤ ∑ p : α × α, max (R p.1 p.2) 0 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _
      _ ≤ μ := by linarith
  refine mem_simplex.mpr ⟨fun j ↦ ?_, ?_⟩
  · dsimp only [hartMasColellRowKernel]
    split_ifs
    · exact sub_nonneg.mpr ((div_le_one hμ_pos).mpr hsum_erase)
    · exact div_nonneg (le_max_right _ _) hμ_pos.le
  · dsimp only [hartMasColellRowKernel]
    have hsplit : ∑ j : α, (if j = i then
          1 - (∑ k ∈ univ.erase i, max (R i k) 0) / μ else max (R i j) 0 / μ) =
        (1 - (∑ k ∈ univ.erase i, max (R i k) 0) / μ) +
          ∑ j ∈ univ.erase i, max (R i j) 0 / μ := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine sum_congr rfl fun j hj ↦ ?_
      simp [ne_of_mem_erase hj]
    rw [hsplit, ← sum_div, sub_add_cancel]

/-- Coupled Hart–Mas-Colell cumulative pairwise regret matrix `P_t(i, j)` (`11.08`). -/
noncomputable def hartMasColellState (ℓ : ℕ → α → ℝ) [DecidableEq α] : ℕ → α → α → ℝ :=
  Nat.rec (fun _ _ ↦ 0) fun t prev i j ↦
    let x := stationarySimplex (hartMasColellRowKernel prev)
    prev i j + x i * (ℓ t i - ℓ t j)

/-- Hart–Mas-Colell internal-regret strategy `x_t` at round `t`. -/
noncomputable def hartMasColellStrategy (ℓ : ℕ → α → ℝ) [DecidableEq α] (t : ℕ) : α → ℝ :=
  stationarySimplex (hartMasColellRowKernel (hartMasColellState ℓ t))

theorem hartMasColellStrategy_mem [DecidableEq α] (ℓ : ℕ → α → ℝ) (t : ℕ) :
    hartMasColellStrategy ℓ t ∈ simplex α :=
  stationarySimplex_mem _

end Definitions

end OptimizationDynamics.Game
