/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteInvariant
public import OptimizationDynamics.Probability.FiniteMarkovKernel
import OptimizationDynamics.Convergence.MarkovChain.Mixing
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import OptimizationDynamics.Foundations.LinearAlgebra.Matrix.Primitive
import OptimizationDynamics.Probability.FiniteKernelMatrix
import OptimizationDynamics.Probability.FinitePrimitive

/-! # Mixing from original finite transition powers

A common component in a matrix power contracts complete blocks. Original
one-step nonexpansion handles every intervening time. Native primitivity, or
original graph irreducibility and positive holding entries, constructs the
block and common component, together with the unique invariant probability.
-/

@[expose] public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A common component in the original transition power controls every horizon,
including incomplete blocks through original one-step nonexpansion. -/
@[folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "(1 - power minorization mass)^(horizon / block length)")]
theorem markovChain_power_l1_mixing_le {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)
    (m : ℕ) {η : S → ℝ} (hη : η ∈ simplex S) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hminor : ∀ s t, δ * η t ≤ (K ^ m) s t) {p q : S → ℝ}
    (hp : p ∈ simplex S) (hq : q ∈ simplex S) (n : ℕ) :
    l1Distance ((fun μ ↦ mix μ K)^[n] p) ((fun μ ↦ mix μ K)^[n] q) ≤
      (1 - δ) ^ (n / m) * l1Distance p q := by
  let F : (S → ℝ) → (S → ℝ) := fun μ ↦ mix μ K
  have hG : (fun μ : S → ℝ ↦ mix μ (K ^ m)) = F^[m] := by
    funext μ
    exact (iterate_mix_matrix_power K μ m).symm
  have hblock := markovChain_l1_mixing_le (matrix_power_rows_stochastic hK m)
    hη hδ1 hminor hp hq (n / m)
  have hb : l1Distance (F^[m * (n / m)] p) (F^[m * (n / m)] q) ≤
      (1 - δ) ^ (n / m) * l1Distance p q := by
    simpa only [hG, ← iterate_mul] using hblock
  have hnonexp (k : ℕ) (u v : S → ℝ) : l1Distance (F^[k] u) (F^[k] v) ≤ l1Distance u v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact (l1Distance_mix_le hK _ _).trans ih
  have hiter : F^[n] = F^[n % m] ∘ F^[m * (n / m)] := by
    conv_lhs => rw [← Nat.mod_add_div n m, iterate_add]
  change l1Distance (F^[n] p) (F^[n] q) ≤ _
  rw [hiter, comp_apply, comp_apply]
  exact (hnonexp _ _ _).trans hb

/-- The invariant law of the original chain has the same geometric block error bound. -/
@[folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation)
    (rate := "power-minorization block error from the original invariant law")]
theorem markovChain_power_l1_error_le {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)
    (m : ℕ) {η : S → ℝ} (hη : η ∈ simplex S) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hminor : ∀ s t, δ * η t ≤ (K ^ m) s t) {p π : S → ℝ}
    (hp : p ∈ simplex S) (hπ : IsInvariant K π) (n : ℕ) :
    l1Distance ((fun μ ↦ mix μ K)^[n] p) π ≤
      (1 - δ) ^ (n / m) * l1Distance p π := by
  have hfix (k : ℕ) : (fun μ ↦ mix μ K)^[k] π = π := iterate_fixed hπ.2 k
  simpa only [hfix] using markovChain_power_l1_mixing_le hK m hη hδ1 hminor hp hπ.1 n

/-- A positive common component after a positive original block gives
total-variation convergence. -/
@[folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation)
    (rate := "geometric convergence in completed original transition blocks")]
theorem markovChain_power_total_variation_convergence {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) {m : ℕ} (hm : 0 < m) {η : S → ℝ}
    (hη : η ∈ simplex S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hminor : ∀ s t, δ * η t ≤ (K ^ m) s t) {p π : S → ℝ}
    (hp : p ∈ simplex S) (hπ : IsInvariant K π) :
    Tendsto (fun n ↦ l1Distance ((fun μ ↦ mix μ K)^[n] p) π) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ n / m) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (b * m)] with n hn
    exact (Nat.le_div_iff_mul_le hm).2 hn
  apply squeeze_zero (fun _ ↦ l1Distance_nonneg _ _)
    (markovChain_power_l1_error_le hK m hη hδ1 hminor hp hπ)
  simpa only [zero_mul, Function.comp_def] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1)
      (show 1 - δ < 1 by linarith)).comp hdiv).mul_const (l1Distance p π)

/-- **Constructed mixing for original primitive finite chains.** Native
primitivity constructs the block and common mass; original stochastic rows
construct the unique invariant law and every-horizon mixing bound. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation)
    (rate := "constructed uniform geometric mixing through a positive power")]
theorem markovChain_primitive_mixing [Nonempty S] {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hP : Matrix.IsPrimitive K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧
      ∃ m > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∀ p ∈ simplex S, ∀ n : ℕ, l1Distance ((fun μ ↦ mix μ K)^[n] p) π ≤
          (1 - δ) ^ (n / m) * l1Distance p π) ∧
        ∀ p ∈ simplex S,
          Tendsto (fun n ↦ l1Distance ((fun μ ↦ mix μ K)^[n] p) π) atTop (𝓝 0) := by
  classical
  let a := Classical.arbitrary S
  obtain ⟨m, hm, δ, hδ, hδ1, hminor⟩ := primitive_matrix_minorization hK hP a
  have hη := single_mem_simplex a
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  have hpow {q : S → ℝ} (hq : IsInvariant K q) : IsInvariant (K ^ m) q := by
    refine ⟨hq.1, ?_⟩
    rw [← iterate_mix_matrix_power K q m]
    exact iterate_fixed hq.2 m
  refine ⟨π, hπ, fun q hq ↦ (hpow hq).unique_of_minorization
    (matrix_power_rows_stochastic hK m) hη hδ hminor (hpow hπ),
    m, hm, δ, hδ, hδ1, ?_, ?_⟩
  · exact fun p hp n ↦ markovChain_power_l1_error_le hK m hη hδ1 hminor hp hπ n
  · exact fun p hp ↦ markovChain_power_total_variation_convergence hK hm hη hδ hδ1 hminor hp hπ

omit [DecidableEq S] in
/-- **Original irreducibility and holding imply quantitative mixing.** The
positive common power, minorization, unique invariant probability and mixing
bounds are all constructed from the original rows and graph/holding data. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation)
    (rate := "constructed geometric mixing from irreducibility and holding")]
theorem markovChain_irreducible_holding_mixing [Nonempty S] {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) (hdiag : ∀ s, 0 < K s s) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧
      ∃ m > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∀ p ∈ simplex S, ∀ n : ℕ, l1Distance ((fun μ ↦ mix μ K)^[n] p) π ≤
          (1 - δ) ^ (n / m) * l1Distance p π) ∧
        ∀ p ∈ simplex S,
          Tendsto (fun n ↦ l1Distance ((fun μ ↦ mix μ K)^[n] p) π) atTop (𝓝 0) := by
  classical
  exact markovChain_primitive_mixing hK (hI.primitive_of_positive_diagonal hdiag)

end OptimizationDynamics.FiniteProbability
