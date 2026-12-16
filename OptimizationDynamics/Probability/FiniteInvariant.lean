/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteControlledProcess
import OptimizationDynamics.Probability.FiniteMarkovKernel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import OptimizationDynamics.Meta.Provenance

/-!
# Invariant distributions of finite Markov chains

Every stochastic matrix on a nonempty finite state space admits an invariant probability
vector. No irreducibility, aperiodicity, or convergence of individual laws is assumed.
The proof averages successive laws, extracts a compact subsequence, and shows its transition
residual vanishes. This includes periodic chains whose individual laws do not converge.
-/

@[expose] public section

open Finset Filter Function Topology

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S]

/-- A state distribution is invariant when one Markov step preserves it. -/
def IsInvariant (K : S → S → ℝ) (μ : S → ℝ) : Prop := μ ∈ simplex S ∧ mix μ K = μ

theorem iterate_mem_simplex {K : S → S → ℝ} (hK : ∀ s, K s ∈ simplex S)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) (n : ℕ) :
    (fun p ↦ mix p K)^[n] μ ∈ simplex S := by
  induction n with
  | zero => exact hμ
  | succ n ih =>
    rw [iterate_succ_apply']
    exact mix_mem_simplex ih hK

theorem continuous_mix (K : S → S → ℝ) : Continuous (fun p ↦ mix p K) := by
  apply continuous_pi
  intro t
  exact continuous_finsetSum _ (fun s _ ↦ (continuous_apply s).mul continuous_const)

/-- Every finite Markov chain admits an invariant law. This specializes the finite-state
invariant-distribution existence result of [norris1997], Section 1.7, without irreducibility. -/
@[main_result, cite norris1997 "Section 1.7, invariant distributions" (relation := specializes)]
theorem exists_invariant_distribution [Nonempty S] {K : S → S → ℝ}
    (hK : ∀ s, K s ∈ simplex S) : ∃ μ, IsInvariant K μ := by
  let μ : S → ℝ := simplexBarycenter S
  have hμ : μ ∈ simplex S := simplexBarycenter_mem_simplex
  let d : ℕ → S → ℝ := fun n ↦ (fun p ↦ mix p K)^[n] μ
  have hd (n : ℕ) : d n ∈ simplex S := iterate_mem_simplex hK hμ n
  have hstep (n : ℕ) (t : S) : mix (d n) K t = d (n + 1) t := by
    change mix ((fun p ↦ mix p K)^[n] μ) K t = ((fun p ↦ mix p K)^[n + 1] μ) t
    rw [iterate_succ_apply']
  let v : ℕ → S → ℝ := fun n s ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (n + 1), d j s
  have hv (n : ℕ) : v n ∈ simplex S := by
    constructor
    · intro s
      exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ (hd j).1 s)
    · change (∑ s, ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (n + 1), d j s) = 1
      rw [← mul_sum, sum_comm]
      simp only [(hd _).2, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have htel (N : ℕ) (t : S) : (∑ j ∈ range N, d (j + 1) t) -
      (∑ j ∈ range N, d j t) = d N t - μ t := by
    induction N with
    | zero => simp [d]
    | succ N ih =>
      simp only [sum_range_succ]
      linarith
  have hresidual (n : ℕ) (t : S) : mix (v n) K t - v n t =
      ((n + 1 : ℕ) : ℝ)⁻¹ * (d (n + 1) t - μ t) := by
    have hpush : mix (v n) K t =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (n + 1), d (j + 1) t := by
      simp only [mix, v, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ by
        rw [← mul_sum]
        exact congrArg (((n + 1 : ℕ) : ℝ)⁻¹ * ·) (hstep j t)
    rw [hpush]
    change _ - ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ j ∈ range (n + 1), d j t) = _
    rw [← mul_sub, htel]
  have hbound (n : ℕ) : ‖mix (v n) K - v n‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro t
    change |mix (v n) K t - v n t| ≤ _
    rw [hresidual, abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    apply abs_sub_le_iff.2
    have hdt := le_one_of_mem_simplex (hd (n + 1)) t
    have hμt := le_one_of_mem_simplex hμ t
    have hd0 := (hd (n + 1)).1 t
    have hμ0 := hμ.1 t
    constructor <;> linarith
  have hc : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hz : Tendsto (fun n ↦ mix (v n) K - v n) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_zero_right] using squeeze_zero (fun _ ↦ norm_nonneg _) hbound hc
  obtain ⟨p, hp, φ, hφ, hlim⟩ := isCompact_simplex.tendsto_subseq hv
  refine ⟨p, hp, ?_⟩
  have hlim' := ((continuous_mix K).tendsto p |>.comp hlim).sub hlim
  have heq : mix p K - p = 0 := tendsto_nhds_unique hlim' (hz.comp hφ.tendsto_atTop)
  exact sub_eq_zero.mp heq

/-- A positive common minorization makes an invariant law unique. -/
theorem IsInvariant.unique_of_minorization {K : S → S → ℝ}
    (hK : ∀ s, K s ∈ simplex S) {ν : S → ℝ} (hν : ν ∈ simplex S) {δ : ℝ}
    (hδ : 0 < δ) (hminor : ∀ s t, δ * ν t ≤ K s t) {p q : S → ℝ}
    (hp : IsInvariant K p) (hq : IsInvariant K q) : p = q := by
  have h := l1Distance_mix_le_of_minorization hK hν hminor hp.1 hq.1
  rw [hp.2, hq.2] at h
  apply l1Distance_eq_zero_iff.mp
  have hn := l1Distance_nonneg p q
  nlinarith

/-- Finite Doeblin chains have exactly one invariant probability law. -/
theorem existsUnique_invariant_distribution [Nonempty S] {K : S → S → ℝ}
    (hK : ∀ s, K s ∈ simplex S) {ν : S → ℝ} (hν : ν ∈ simplex S) {δ : ℝ}
    (hδ : 0 < δ) (hminor : ∀ s t, δ * ν t ≤ K s t) : ∃! μ, IsInvariant K μ := by
  obtain ⟨p, hp⟩ := exists_invariant_distribution hK
  exact ⟨p, hp, fun q hq ↦ hq.unique_of_minorization hK hν hδ hminor hp⟩

end OptimizationDynamics.FiniteProbability
