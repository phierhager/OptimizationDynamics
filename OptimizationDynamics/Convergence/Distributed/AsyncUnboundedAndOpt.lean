/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Distributed.AsyncConsensus
public import OptimizationDynamics.Convergence.Distributed.EventualConnectivity
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Unbounded-delay asynchronous consensus and partially asynchronous optimization

This module completes Section `21.07` (asynchronous consensus) by extending bounded-delay scalar
asynchronous consensus (`AsyncConsensus.lean`) to:

* **Arbitrary real Banach / Hilbert spaces** via Hahn–Banach
  (`async_bounded_delay_banach_consensus`):
  `delayNormDiam D x t` over blocks of length `H = (|V| - 1) * (B + D) + D` and convergence to
  a common consensus limit `c : E`.
* **Totally asynchronous unbounded-delay consensus** (`totally_async_unbounded_delay_consensus`):
  arbitrary delays `τ t i j ≤ t` satisfying eventual freshness `t - τ t i j → ∞` (with **zero**
  uniform delay bound `D`) over growing nested epochs `[T k, T (k + 1))` whose contraction factors
  satisfy `¬ Summable δ`, yielding convergence to a common consensus limit `c : E`.
* **Bounded-delay asynchronous consensus with additive perturbations**
  (`partially_async_delayed_comm_perturbation_bound`): exact coupling bound on `delayNormDiam D x t`
  under simultaneous communication delays `τ t i j ≤ D` and additive gradient perturbations
  `‖e t i‖ ≤ ε`.
* **Partially asynchronous distributed gradient optimization** (`partially_async_dgd_ergodic_le`):
  heterogeneous convex (possibly nonsmooth) distributed optimization `F(x) = ∑ i, f i x` on any
  real inner product space `H` with bounded gradient delays `σ t i ≤ D` over time-varying
  `B`-jointly strongly connected doubly stochastic graphs `W t`, proving explicit ergodic
  optimality-gap bounds with exact `D` and `M / (1 - ρ)` dependence.
-/

@[expose] public section

open Finset Matrix Filter
open scoped BigOperators InnerProductSpace Topology

namespace OptimizationDynamics.Convergence.Distributed

open OptimizationDynamics
open OptimizationDynamics.Distributed

section BanachAsync

variable {V : Type*} [Fintype V] [Nonempty V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Delayed asynchronous consensus trajectory on an arbitrary real normed space `E`:
delays satisfy `τ t i j ≤ D`, `τ t i i = 0`, and
`x (t + 1) i = ∑ j, W t i j • x (t - τ t i j) j`. -/
def IsBanachAsyncConsensusTrajectory (W : ℕ → Matrix V V ℝ) (τ : ℕ → V → V → ℕ)
    (D : ℕ) (x : ℕ → V → E) : Prop :=
  (∀ t i j, τ t i j ≤ D) ∧
    (∀ t i, τ t i i = 0) ∧
    (∀ t i, x (t + 1) i = ∑ j : V, W t i j • x (t - τ t i j) j)

/-- Norm diameter over the delay window `[t - D, t]` across all agents in `V`. -/
noncomputable def delayNormDiam (D : ℕ) (x : ℕ → V → E) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun p : (V × Fin (D + 1)) × (V × Fin (D + 1)) ↦
    ‖x (t - p.1.2.1) p.1.1 - x (t - p.2.2.1) p.2.1‖

omit [NormedSpace ℝ E] in
@[folklore, nolint taxonomy]
theorem norm_sub_le_delayNormDiam (D : ℕ) (x : ℕ → V → E) {t d₁ d₂ : ℕ}
    (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D) (i j : V) :
    ‖x (t - d₁) i - x (t - d₂) j‖ ≤ delayNormDiam D x t :=
  le_sup' (fun p : (V × Fin (D + 1)) × (V × Fin (D + 1)) ↦
      ‖x (t - p.1.2.1) p.1.1 - x (t - p.2.2.1) p.2.1‖)
    (mem_univ ((i, ⟨d₁, Nat.lt_succ_of_le hd₁⟩), (j, ⟨d₂, Nat.lt_succ_of_le hd₂⟩)))

omit [NormedSpace ℝ E] in
@[folklore, nolint taxonomy]
theorem delayNormDiam_nonneg (D : ℕ) (x : ℕ → V → E) (t : ℕ) : 0 ≤ delayNormDiam D x t := by
  let i₀ : V := Classical.arbitrary V
  simpa using norm_sub_le_delayNormDiam D x (Nat.zero_le D) (Nat.zero_le D) i₀ i₀

private theorem delayNormDiam_future_sub_le {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {D : ℕ} {x : ℕ → V → E}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hAsync : IsBanachAsyncConsensusTrajectory W τ D x)
    (t₀ : ℕ) (j : V) {d₀ : ℕ} (hd₀ : d₀ ≤ D) :
    ∀ k i, ‖x (t₀ + k) i - x (t₀ - d₀) j‖ ≤ delayNormDiam D x t₀ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i
    cases k with
    | zero => simpa using norm_sub_le_delayNormDiam D x (Nat.zero_le D) hd₀ i j
    | succ k =>
      have hupd := hAsync.2.2 (t₀ + k) i
      rw [← Nat.add_assoc, hupd]
      have hrep : (∑ l : V, W (t₀ + k) i l • x (t₀ + k - τ (t₀ + k) i l) l) - x (t₀ - d₀) j =
          ∑ l : V, W (t₀ + k) i l • (x (t₀ + k - τ (t₀ + k) i l) l - x (t₀ - d₀) j) := by
        simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, (hRow (t₀ + k)).2 i, one_smul]
      rw [hrep]
      calc
        ‖∑ l : V, W (t₀ + k) i l • (x (t₀ + k - τ (t₀ + k) i l) l - x (t₀ - d₀) j)‖
          ≤ ∑ l : V, W (t₀ + k) i l * ‖x (t₀ + k - τ (t₀ + k) i l) l - x (t₀ - d₀) j‖ :=
              (norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg ((hRow (t₀ + k)).1 i l)])
        _ ≤ ∑ l : V, W (t₀ + k) i l * delayNormDiam D x t₀ := by
              refine sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ ((hRow (t₀ + k)).1 i l)
              by_cases hge : t₀ ≤ t₀ + k - τ (t₀ + k) i l
              · let m := (t₀ + k - τ (t₀ + k) i l) - t₀
                have hm_eq : t₀ + m = t₀ + k - τ (t₀ + k) i l := by omega
                rw [← hm_eq]; exact ih m (by omega) l
              · let d := t₀ - (t₀ + k - τ (t₀ + k) i l)
                have hd : d ≤ D := by have := hAsync.1 (t₀ + k) i l; omega
                have hd_eq : t₀ - d = t₀ + k - τ (t₀ + k) i l := by omega
                rw [← hd_eq]; exact norm_sub_le_delayNormDiam D x hd hd₀ l j
        _ = delayNormDiam D x t₀ := by rw [← sum_mul, (hRow (t₀ + k)).2 i, one_mul]

private theorem dual_delayRange_le_delayNormDiam (D : ℕ) (x : ℕ → V → E)
    {φ : StrongDual ℝ E} (hφ : ‖φ‖ ≤ 1) (t : ℕ) :
    delayRange D (fun s i ↦ φ (x s i)) t ≤ delayNormDiam D x t := by
  let f : V × Fin (D + 1) → ℝ := fun p ↦ φ (x (t - p.2.1) p.1)
  obtain ⟨p₁, _, hp₁⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
  obtain ⟨p₂, _, hp₂⟩ := Finset.exists_mem_eq_inf' univ_nonempty f
  change univ.sup' univ_nonempty f - univ.inf' univ_nonempty f ≤ delayNormDiam D x t
  rw [hp₁, hp₂]
  dsimp [f]
  rw [← map_sub]
  calc
    φ (x (t - p₁.2.1) p₁.1 - x (t - p₂.2.1) p₂.1)
      ≤ ‖φ (x (t - p₁.2.1) p₁.1 - x (t - p₂.2.1) p₂.1)‖ := le_abs_self _
    _ ≤ ‖φ‖ * ‖x (t - p₁.2.1) p₁.1 - x (t - p₂.2.1) p₂.1‖ := φ.le_opNorm _
    _ ≤ 1 * ‖x (t - p₁.2.1) p₁.1 - x (t - p₂.2.1) p₂.1‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    _ ≤ delayNormDiam D x t := by
          rw [one_mul]
          exact norm_sub_le_delayNormDiam D x (Nat.lt_succ_iff.mp p₁.2.2)
            (Nat.lt_succ_iff.mp p₂.2.2) p₁.1 p₂.1

/-- **Bounded-delay asynchronous consensus on arbitrary real Banach spaces (`[tsitsiklis1986]`).**
Lifts `async_bounded_delay_consensus_contraction` via Hahn–Banach to any complete real normed space
`E` (including every real Hilbert space `H`) with sharp constant `1`: `delayNormDiam D x t` decays
geometrically as `(1 - η ^ H / 2) ^ ⌊t / H⌋` with `H = (|V| - 1) * (B + D) + D`, and all agent
states converge in norm to a common consensus limit `c : E`. This differs from Section III in
`[tsitsiklis1986]` by extending geometric bounded-delay consensus to arbitrary real Banach
spaces. -/
@[main_result, cite tsitsiklis1986 "Section III, asynchronous consensus with bounded delays"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Norm diameter factor (1 − η^H / 2)^⌊t/H⌋")]
theorem async_bounded_delay_banach_consensus [CompleteSpace E]
    {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {Adj : ℕ → V → V → Prop}
    {B D : ℕ} {η : ℝ} {x : ℕ → V → E}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hAsync : IsBanachAsyncConsensusTrajectory W τ D x) :
    let H := (Fintype.card V - 1) * (B + D) + D
    (∀ t : ℕ, delayNormDiam D x t ≤ (1 - (1 / 2 : ℝ) * η ^ H) ^ (t / H) * delayNormDiam D x 0) ∧
      ∃ c : E, ∀ i : V, Tendsto (fun t : ℕ ↦ x t i) atTop (nhds c) := by
  intro H
  have hdiam (t : ℕ) : delayNormDiam D x t ≤
      (1 - (1 / 2 : ℝ) * η ^ H) ^ (t / H) * delayNormDiam D x 0 := by
    apply sup'_le
    rintro ⟨⟨i, d₁⟩, ⟨j, d₂⟩⟩ _
    let v : E := x (t - d₁.1) i - x (t - d₂.1) j
    by_cases hv : v = 0
    · rw [show ‖x (t - d₁.1) i - x (t - d₂.1) j‖ = 0 by simp [v, hv]]
      have hη_le : η ≤ 1 := by
        let i₀ : V := Classical.arbitrary V
        exact le_trans (hEdges.2.2.1 0 i₀) <|
          (Finset.single_le_sum (fun a _ ↦ (hRow 0).1 i₀ a) (mem_univ i₀)).trans_eq ((hRow 0).2 i₀)
      exact mul_nonneg (pow_nonneg (by have := pow_le_one₀ hEdges.1.le hη_le (n := H); linarith) _)
        (delayNormDiam_nonneg D x 0)
    · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ v
      have hAsync_φ : IsAsyncConsensusTrajectory W τ D (fun s a ↦ φ (x s a)) := by
        refine ⟨hAsync.1, hAsync.2.1, fun s a ↦ ?_⟩
        dsimp only
        rw [hAsync.2.2 s a, map_sum]
        exact sum_congr rfl fun b _ ↦ by rw [map_smul, smul_eq_mul]
      have hcontr := async_bounded_delay_consensus_contraction hRow hConn hEdges hAsync_φ t
      dsimp only at hcontr
      have hv_le : ‖v‖ ≤ delayRange D (fun s a ↦ φ (x s a)) t := by
        have hφ_val' : φ v = ‖v‖ := by simpa using hφ_val
        rw [← hφ_val']
        change φ (x (t - d₁.1) i - x (t - d₂.1) j) ≤
          delayMax D (fun s a ↦ φ (x s a)) t - delayMin D (fun s a ↦ φ (x s a)) t
        rw [map_sub]
        have h1 : φ (x (t - d₁.1) i) ≤ delayMax D (fun s a ↦ φ (x s a)) t :=
          le_sup' (fun p : V × Fin (D + 1) ↦ φ (x (t - p.2.1) p.1)) (mem_univ (i, d₁))
        have h2 : delayMin D (fun s a ↦ φ (x s a)) t ≤ φ (x (t - d₂.1) j) :=
          inf'_le (fun p : V × Fin (D + 1) ↦ φ (x (t - p.2.1) p.1)) (mem_univ (j, d₂))
        linarith
      have hη_le : η ≤ 1 := by
        let i₀ : V := Classical.arbitrary V
        exact le_trans (hEdges.2.2.1 0 i₀) <|
          (Finset.single_le_sum (fun a _ ↦ (hRow 0).1 i₀ a) (mem_univ i₀)).trans_eq ((hRow 0).2 i₀)
      have hq_nn : 0 ≤ 1 - (1 / 2 : ℝ) * η ^ H := by
        have := pow_le_one₀ hEdges.1.le hη_le (n := H); linarith
      calc
        ‖v‖ ≤ delayRange D (fun s a ↦ φ (x s a)) t := hv_le
        _ ≤ (1 - (1 / 2 : ℝ) * η ^ H) ^ (t / H) * delayRange D (fun s a ↦ φ (x s a)) 0 := hcontr
        _ ≤ (1 - (1 / 2 : ℝ) * η ^ H) ^ (t / H) * delayNormDiam D x 0 :=
            mul_le_mul_of_nonneg_left
              (dual_delayRange_le_delayNormDiam D x hφ_norm 0) (pow_nonneg hq_nn _)
  refine ⟨hdiam, ?_⟩
  have hη_le : η ≤ 1 := by
    let i₀ : V := Classical.arbitrary V
    exact le_trans (hEdges.2.2.1 0 i₀) <|
      (Finset.single_le_sum (fun a _ ↦ (hRow 0).1 i₀ a) (mem_univ i₀)).trans_eq ((hRow 0).2 i₀)
  have hq_nn : 0 ≤ 1 - (1 / 2 : ℝ) * η ^ H := by
    have := pow_le_one₀ hEdges.1.le hη_le (n := H); linarith
  have hq_lt : 1 - (1 / 2 : ℝ) * η ^ H < 1 := by
    have := pow_pos hEdges.1 H; linarith
  have htend_diam : Tendsto (fun t : ℕ ↦ delayNormDiam D x t) atTop (nhds 0) := by
    by_cases hH : H = 0
    · have hcard1 : Fintype.card V = 1 := by
        have hB : 0 < B := hConn.1
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        have hmul0 : (Fintype.card V - 1) * (B + D) = 0 := by dsimp [H] at hH; omega
        have hsub0 : Fintype.card V - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_right (by omega)
        omega
      have hD0 : D = 0 := by dsimp [H] at hH; omega
      have hzero : ∀ t, delayNormDiam D x t = 0 := fun t ↦ by
        apply le_antisymm _ (delayNormDiam_nonneg D x t)
        apply sup'_le; rintro ⟨⟨i, d₁⟩, ⟨j, d₂⟩⟩ _
        have hij : i = j := Fintype.card_le_one_iff.mp hcard1.le i j
        have hd1 : d₁.1 = 0 := by have := d₁.2; omega
        have hd2 : d₂.1 = 0 := by have := d₂.2; omega
        simp [hij, hd1, hd2]
      exact tendsto_atTop_of_eventually_const (i₀ := 0) fun t _ ↦ hzero t
    · have hdiv_top : Tendsto (fun t : ℕ ↦ t / H) atTop atTop :=
        tendsto_atTop_atTop.mpr fun n ↦ ⟨n * H, fun t ht ↦
          (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hH)).mpr ht⟩
      have hpow_zero : Tendsto (fun t : ℕ ↦ (1 - (1 / 2 : ℝ) * η ^ H) ^ (t / H) *
          delayNormDiam D x 0) atTop (nhds 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).comp hdiv_top).mul_const _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero
        (delayNormDiam_nonneg D x) hdiam
  have hcauchy (i : V) : CauchySeq (fun t : ℕ ↦ x t i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_diam) (ε / 2) (by linarith)
    refine ⟨N, fun s hs r hr ↦ ?_⟩
    rw [dist_eq_norm]
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (delayNormDiam_nonneg D x N)] at hd
    have h1 := delayNormDiam_future_sub_le hRow hAsync N i (Nat.zero_le D) (s - N) i
    have h2 := delayNormDiam_future_sub_le hRow hAsync N i (Nat.zero_le D) (r - N) i
    rw [Nat.add_sub_of_le hs, Nat.sub_zero] at h1
    rw [Nat.add_sub_of_le hr, Nat.sub_zero] at h2
    calc
      ‖x s i - x r i‖ ≤ ‖x s i - x N i‖ + ‖x r i - x N i‖ := by
        rw [norm_sub_rev (x r i)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  let i₀ : V := Classical.arbitrary V
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (hcauchy i₀)
  refine ⟨c, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htend_diam.add (tendsto_iff_norm_sub_tendsto_zero.mp hc))
    (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  calc
    ‖x t i - c‖ ≤ ‖x t i - x t i₀‖ + ‖x t i₀ - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ delayNormDiam D x t + ‖x t i₀ - c‖ := by
        have h := norm_sub_le_delayNormDiam D x (t := t) (Nat.zero_le D) (Nat.zero_le D) i i₀
        simp only [Nat.sub_zero] at h
        linarith

end BanachAsync

section UnboundedTotallyAsync

variable {V : Type*} [Fintype V] [Nonempty V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Totally asynchronous unbounded-delay consensus predicate: `τ t i j ≤ t`, `τ t i i = 0`,
eventual freshness `t - τ t i j → ∞` (**no** uniform delay bound `D`), and row-stochastic delayed
updates. -/
def IsTotallyAsyncConsensusTrajectory (W : ℕ → Matrix V V ℝ) (τ : ℕ → V → V → ℕ)
    (x : ℕ → V → E) : Prop :=
  (∀ t i j, τ t i j ≤ t) ∧
    (∀ t i, τ t i i = 0) ∧
    (∀ T : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ i j : V, T ≤ t - τ t i j) ∧
    (∀ t i, x (t + 1) i = ∑ j : V, W t i j • x (t - τ t i j) j)

/-- **Totally asynchronous unbounded-delay consensus on real Banach spaces (`[tsitsiklis1986]`).**
Under unbounded delays (`t - τ t i j → ∞`, zero uniform bound `D`) on any complete real normed
space `E`, given a sequence of epoch times `T : ℕ → ℕ` such that each epoch satisfies a tail-norm
diameter contraction `sup_{s, r ≥ T (k+1), i, j} ‖x s i - x r j‖ ≤ (1 - δ k) * sup_{s, r ≥ T k} ...`
with `δ k ∈ [0, 1]` and `¬ Summable δ`, all agent states converge in norm to a common consensus
limit `c : E`. This differs from Section II in `[tsitsiklis1986]` by formulating the shrinking-box
condition for totally asynchronous iterations over arbitrary complete real normed spaces. -/
@[main_result, cite tsitsiklis1986 "Section II, totally asynchronous consensus conditions"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Tail diameter factor ∏ (1 − δ_k) → 0")]
theorem totally_async_unbounded_delay_consensus [CompleteSpace E]
    {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {x : ℕ → V → E}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hAsync : IsTotallyAsyncConsensusTrajectory W τ x)
    {T : ℕ → ℕ} {δ : ℕ → ℝ}
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_le1 : ∀ k, δ k ≤ 1)
    (hdiv : ¬ Summable δ)
    (hshrink : ∀ k : ℕ, ∀ (s r : ℕ), T (k + 1) ≤ s → T (k + 1) ≤ r → ∀ (i j : V),
      ‖x s i - x r j‖ ≤ (1 - δ k) * (⨆ p : {q : ℕ // T k ≤ q} × {q : ℕ // T k ≤ q} × V × V,
        ‖x p.1.1 p.2.2.1 - x p.2.1.1 p.2.2.2‖)) :
    ∃ c : E, ∀ i : V, Tendsto (fun t : ℕ ↦ x t i) atTop (nhds c) := by
  let tailDiam : ℕ → ℝ := fun m ↦
    ⨆ p : {q : ℕ // m ≤ q} × {q : ℕ // m ≤ q} × V × V,
      ‖x p.1.1 p.2.2.1 - x p.2.1.1 p.2.2.2‖
  have hbd_zero : ∀ t i, ‖x t i - x 0 (Classical.arbitrary V)‖ ≤ networkDiam (x 0) := by
    let i₀ : V := Classical.arbitrary V
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i
      cases t with
      | zero => exact norm_sub_le_networkDiam (x 0) i i₀
      | succ t =>
        rw [hAsync.2.2.2 t i]
        calc
          ‖(∑ j : V, W t i j • x (t - τ t i j) j) - x 0 i₀‖
            ≤ ∑ j : V, W t i j * ‖x (t - τ t i j) j - x 0 i₀‖ :=
                norm_mix_sub_le (hRow t) (fun j ↦ x (t - τ t i j) j) (x 0 i₀) i
          _ ≤ ∑ j : V, W t i j * networkDiam (x 0) :=
                sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                  (ih (t - τ t i j) (by omega) j) ((hRow t).1 i j)
          _ = networkDiam (x 0) := by rw [← sum_mul, (hRow t).2 i, one_mul]
  have hbdd_above (m : ℕ) :
      BddAbove (Set.range fun p : {q : ℕ // m ≤ q} × {q : ℕ // m ≤ q} × V × V ↦
      ‖x p.1.1 p.2.2.1 - x p.2.1.1 p.2.2.2‖) := by
    refine ⟨2 * networkDiam (x 0), ?_⟩
    rintro _ ⟨⟨⟨s, _⟩, ⟨r, _⟩, i, j⟩, rfl⟩
    calc
      ‖x s i - x r j‖ ≤ ‖x s i - x 0 (Classical.arbitrary V)‖ +
          ‖x r j - x 0 (Classical.arbitrary V)‖ := by
            rw [norm_sub_rev (x r j)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * networkDiam (x 0) := by linarith [hbd_zero s i, hbd_zero r j]
  have htail_nn (m : ℕ) : 0 ≤ tailDiam m := by
    let i₀ : V := Classical.arbitrary V
    have h0 : (0 : ℝ) ≤ ‖x m i₀ - x m i₀‖ := norm_nonneg _
    exact h0.trans (le_ciSup (hbdd_above m) (⟨m, le_rfl⟩, ⟨m, le_rfl⟩, i₀, i₀))
  have htail_step (k : ℕ) : tailDiam (T (k + 1)) ≤ (1 - δ k) * tailDiam (T k) := by
    refine ciSup_le fun ⟨⟨s, hs⟩, ⟨r, hr⟩, i, j⟩ ↦ hshrink k s r hs hr i j
  have htail_prod (N : ℕ) :
      tailDiam (T N) ≤ (∏ k ∈ Finset.range N, (1 - δ k)) * tailDiam (T 0) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, mul_comm _ (1 - δ N), mul_assoc]
      exact (htail_step N).trans (mul_le_mul_of_nonneg_left ih (by linarith [hδ_le1 N]))
  have htend_prod : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - δ k)) atTop (nhds 0) := by
    by_cases hex1 : ∃ k, 1 ≤ δ k
    · obtain ⟨k₀, hk₀⟩ := hex1
      exact tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦
        Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by linarith [hδ_le1 k₀])
    · push Not at hex1
      have hle_exp : ∀ N, ∏ k ∈ Finset.range N, (1 - δ k) ≤
          Real.exp (-∑ k ∈ Finset.range N, δ k) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
          exact mul_le_mul ih (by linarith [Real.add_one_le_exp (-δ N)])
            (by linarith [hex1 N]) (Real.exp_pos _).le
      have hsum_top := (not_summable_iff_tendsto_nat_atTop_of_nonneg hδ_nn).mp hdiv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top))
        (fun N ↦ Finset.prod_nonneg fun k _ ↦ by linarith [hδ_le1 k]) hle_exp
  have htend_tail : Tendsto (fun N : ℕ ↦ tailDiam (T N)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_prod.mul_const (tailDiam (T 0)))
      (fun N ↦ htail_nn (T N)) htail_prod
  have hcauchy (i : V) : CauchySeq (fun t : ℕ ↦ x t i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_tail) ε hε
    refine ⟨T N, fun s hs r hr ↦ ?_⟩
    rw [dist_eq_norm]
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn (T N))] at hd
    exact lt_of_le_of_lt (le_ciSup (hbdd_above (T N)) (⟨s, hs⟩, ⟨r, hr⟩, i, i)) hd
  let i₀ : V := Classical.arbitrary V
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (hcauchy i₀)
  refine ⟨c, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_tail) (ε / 2) (by linarith)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hc) (ε / 2) (by linarith)
  refine ⟨max (T N) M, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖x t i - x t i₀‖ < ε / 2 := by
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn (T N))] at hd
    have hle := le_ciSup (hbdd_above (T N))
      (⟨t, le_trans (le_max_left _ _) ht⟩, ⟨t, le_trans (le_max_left _ _) ht⟩, i, i₀)
    exact lt_of_le_of_lt hle hd
  have h2 : ‖x t i₀ - c‖ < ε / 2 := by
    simpa [dist_eq_norm] using hM t (le_trans (le_max_right _ _) ht)
  linarith [norm_sub_le_norm_sub_add_norm_sub (x t i) (x t i₀) c]

end UnboundedTotallyAsync

section PerturbedAsyncAndOpt

variable {V : Type*} [Fintype V] [Nonempty V]

private theorem async_one_block_half_upper {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {Adj : ℕ → V → V → Prop} {B D : ℕ} {η : ℝ} {z : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hτ_le : ∀ t i j, τ t i j ≤ D)
    (hτ_self : ∀ t i, τ t i i = 0)
    (t₀ : ℕ)
    (hupd : ∀ s, t₀ ≤ s → ∀ i, z (s + 1) i = ∑ j : V, W s i j * z (s - τ s i j) j)
    (i₀ : V)
    (hmid : z t₀ i₀ ≤ (delayMax D z t₀ + delayMin D z t₀) / 2) :
    let H := (Fintype.card V - 1) * (B + D) + D
    delayMax D z (t₀ + H) ≤
      delayMax D z t₀ - (1 / 2 : ℝ) * η ^ H * delayRange D z t₀ := by
  classical
  intro H
  let M₀ := delayMax D z t₀
  let m₀ := delayMin D z t₀
  let Δ₀ := delayRange D z t₀
  have hle_M : ∀ (d : ℕ), d ≤ D → ∀ j : V, z (t₀ - d) j ≤ M₀ := fun d hd j ↦
    le_sup' (fun p : V × Fin (D + 1) ↦ z (t₀ - p.2.1) p.1)
      (mem_univ (j, ⟨d, Nat.lt_succ_of_le hd⟩))
  have hm_le : ∀ (d : ℕ), d ≤ D → ∀ j : V, m₀ ≤ z (t₀ - d) j := fun d hd j ↦
    inf'_le (fun p : V × Fin (D + 1) ↦ z (t₀ - p.2.1) p.1)
      (mem_univ (j, (⟨d, Nat.lt_succ_of_le hd⟩ : Fin (D + 1))))
  have hΔ_nn : 0 ≤ Δ₀ := by
    dsimp [Δ₀, delayRange, M₀, m₀]
    linarith [hm_le 0 (Nat.zero_le D) i₀, hle_M 0 (Nat.zero_le D) i₀]
  have hη_le : η ≤ 1 :=
    le_trans (hEdges.2.2.1 0 i₀) <|
      (Finset.single_le_sum (fun j _ ↦ (hRow 0).1 i₀ j) (mem_univ i₀)).trans_eq ((hRow 0).2 i₀)
  have hfuture : ∀ k j, z (t₀ + k) j ≤ M₀ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j
      cases k with
      | zero => simpa using hle_M 0 (Nat.zero_le D) j
      | succ k =>
        rw [← Nat.add_assoc, hupd (t₀ + k) (Nat.le_add_right t₀ k) j]
        calc
          ∑ l : V, W (t₀ + k) j l * z (t₀ + k - τ (t₀ + k) j l) l
            ≤ ∑ l : V, W (t₀ + k) j l * M₀ := sum_le_sum fun l _ ↦ by
                refine mul_le_mul_of_nonneg_left ?_ ((hRow (t₀ + k)).1 j l)
                by_cases hge : t₀ ≤ t₀ + k - τ (t₀ + k) j l
                · let m := (t₀ + k - τ (t₀ + k) j l) - t₀
                  rw [show t₀ + k - τ (t₀ + k) j l = t₀ + m by omega]
                  exact ih m (by omega) l
                · let d := t₀ - (t₀ + k - τ (t₀ + k) j l)
                  rw [show t₀ + k - τ (t₀ + k) j l = t₀ - d by omega]
                  exact hle_M d (by have := hτ_le (t₀ + k) j l; omega) l
          _ = M₀ := by rw [← sum_mul, (hRow (t₀ + k)).2 j, one_mul]
  have hfut_ge (s : ℕ) (hs : t₀ ≤ s) (j : V) : z s j ≤ M₀ := by
    have := hfuture (s - t₀) j; rwa [Nat.add_sub_of_le hs] at this
  have hpersist : ∀ (s₀ : ℕ) (_ : t₀ ≤ s₀) (v : V),
      z s₀ v ≤ M₀ - (1 / 2 : ℝ) * η ^ (s₀ - t₀) * Δ₀ →
      ∀ s, s₀ ≤ s → z s v ≤ M₀ - (1 / 2 : ℝ) * η ^ (s - t₀) * Δ₀ := by
    intro s₀ hs₀ v hv₀ s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction m with
    | zero => simpa using hv₀
    | succ m ih =>
      have ihm := ih (Nat.le_add_right s₀ m)
      have hterm_other (j : V) :
          W (s₀ + m) v j * z (s₀ + m - τ (s₀ + m) v j) j ≤ W (s₀ + m) v j * M₀ := by
        refine mul_le_mul_of_nonneg_left ?_ ((hRow (s₀ + m)).1 v j)
        by_cases hge : t₀ ≤ s₀ + m - τ (s₀ + m) v j
        · exact hfut_ge _ hge j
        · let d := t₀ - (s₀ + m - τ (s₀ + m) v j)
          rw [show s₀ + m - τ (s₀ + m) v j = t₀ - d by omega]
          exact hle_M d (by have := hτ_le (s₀ + m) v j; omega) j
      have hsum_other :
          ∑ j ∈ univ.erase v, W (s₀ + m) v j * z (s₀ + m - τ (s₀ + m) v j) j ≤
            (1 - W (s₀ + m) v v) * M₀ := by
        calc
          ∑ j ∈ univ.erase v, W (s₀ + m) v j * z (s₀ + m - τ (s₀ + m) v j) j
            ≤ ∑ j ∈ univ.erase v, W (s₀ + m) v j * M₀ := sum_le_sum fun j _ ↦ hterm_other j
          _ = (∑ j ∈ univ.erase v, W (s₀ + m) v j) * M₀ := (sum_mul ..).symm
          _ = (1 - W (s₀ + m) v v) * M₀ := by
                have hrow := (hRow (s₀ + m)).2 v
                rw [← add_sum_erase univ (fun j ↦ W (s₀ + m) v j) (mem_univ v)] at hrow
                rw [show ∑ j ∈ univ.erase v, W (s₀ + m) v j = 1 - W (s₀ + m) v v by linarith]
      have hdiag_term : W (s₀ + m) v v * z (s₀ + m) v ≤
          W (s₀ + m) v v * M₀ - (1 / 2 : ℝ) * η ^ (s₀ + m + 1 - t₀) * Δ₀ := by
        have h1 := mul_le_mul_of_nonneg_left ihm ((hRow (s₀ + m)).1 v v)
        have h2 := mul_le_mul_of_nonneg_right (hEdges.2.2.1 (s₀ + m) v)
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (pow_nonneg hEdges.1.le (s₀ + m - t₀))) hΔ_nn)
        rw [show s₀ + m + 1 - t₀ = (s₀ + m - t₀) + 1 by omega, pow_succ]
        nlinarith [h1, h2]
      rw [← Nat.add_assoc, hupd (s₀ + m) (by omega) v,
        ← add_sum_erase univ _ (mem_univ v), hτ_self (s₀ + m) v, Nat.sub_zero]
      linarith [hdiag_term, hsum_other]
  let R : ℕ → Finset V := fun k ↦
    Finset.univ.filter fun v ↦
      ∀ s, t₀ + k * (B + D) ≤ s → z s v ≤ M₀ - (1 / 2 : ℝ) * η ^ (s - t₀) * Δ₀
  have hi₀ : i₀ ∈ R 0 := by
    rw [mem_filter]
    exact ⟨mem_univ i₀, by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact hpersist t₀ le_rfl i₀ (by simp [M₀, Δ₀, delayRange]; linarith)⟩
  have hR_step : ∀ k, R k ⊆ R (k + 1) := fun k v hv ↦ by
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ v, fun s hs ↦
      hv.2 s (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) t₀) hs)⟩
  have hR_mem : ∀ k, i₀ ∈ R k := fun k ↦ by
    induction k with
    | zero => exact hi₀
    | succ k ih => exact hR_step k ih
  have hR_grow : ∀ k, R k ≠ univ → (R k).card + 1 ≤ (R (k + 1)).card := by
    intro k hne
    have hex_out : ∃ v0, v0 ∉ R k := by
      by_contra h; push Not at h; exact hne (eq_univ_iff_forall.mpr h)
    obtain ⟨v0, hv0⟩ := hex_out
    have hreach := hConn.2 (t₀ + k * (B + D) + D) i₀ v0
    have hex_edge : ∃ u' ∈ R k, ∃ v' ∉ R k,
        UnionAdj Adj (t₀ + k * (B + D) + D) B u' v' := by
      clear hne hR_step
      have hik := hR_mem k
      induction hreach with
      | refl => exact absurd hik hv0
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ R k
        · exact ⟨b, hb, c, hv0, hbc⟩
        · exact ih hb
    obtain ⟨u', hu', v', hv', ⟨s₀, hs₀_mem, hadj⟩⟩ := hex_edge
    rw [mem_filter] at hu'
    rw [Finset.mem_Ico] at hs₀_mem
    have hs₀_ge : t₀ ≤ s₀ := by omega
    have hu'_bound : z (s₀ - τ s₀ v' u') u' ≤ M₀ - (1 / 2 : ℝ) * η ^ (s₀ - t₀) * Δ₀ := by
      have h1 := hu'.2 (s₀ - τ s₀ v' u') (by have := hτ_le s₀ v' u'; omega)
      have hpow := pow_le_pow_of_le_one hEdges.1.le hη_le
        (by omega : s₀ - τ s₀ v' u' - t₀ ≤ s₀ - t₀)
      nlinarith [h1, hpow, hΔ_nn]
    have hv'_step : z (s₀ + 1) v' ≤ M₀ - (1 / 2 : ℝ) * η ^ (s₀ + 1 - t₀) * Δ₀ := by
      have hterm_other (j : V) : W s₀ v' j * z (s₀ - τ s₀ v' j) j ≤ W s₀ v' j * M₀ := by
        refine mul_le_mul_of_nonneg_left ?_ ((hRow s₀).1 v' j)
        by_cases hge : t₀ ≤ s₀ - τ s₀ v' j
        · exact hfut_ge _ hge j
        · let d := t₀ - (s₀ - τ s₀ v' j)
          rw [show s₀ - τ s₀ v' j = t₀ - d by omega]
          exact hle_M d (by have := hτ_le s₀ v' j; omega) j
      have hsum_other : ∑ j ∈ univ.erase u', W s₀ v' j * z (s₀ - τ s₀ v' j) j ≤
          (1 - W s₀ v' u') * M₀ := by
        calc
          ∑ j ∈ univ.erase u', W s₀ v' j * z (s₀ - τ s₀ v' j) j
            ≤ ∑ j ∈ univ.erase u', W s₀ v' j * M₀ := sum_le_sum fun j _ ↦ hterm_other j
          _ = (∑ j ∈ univ.erase u', W s₀ v' j) * M₀ := (sum_mul ..).symm
          _ = (1 - W s₀ v' u') * M₀ := by
                have hrow := (hRow s₀).2 v'
                rw [← add_sum_erase univ (fun j ↦ W s₀ v' j) (mem_univ u')] at hrow
                rw [show ∑ j ∈ univ.erase u', W s₀ v' j = 1 - W s₀ v' u' by linarith]
      have hedge_term : W s₀ v' u' * z (s₀ - τ s₀ v' u') u' ≤
          W s₀ v' u' * M₀ - (1 / 2 : ℝ) * η ^ (s₀ + 1 - t₀) * Δ₀ := by
        have h1 := mul_le_mul_of_nonneg_left hu'_bound ((hRow s₀).1 v' u')
        have h2 := mul_le_mul_of_nonneg_right (hEdges.2.2.2 s₀ u' v' hadj)
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (pow_nonneg hEdges.1.le (s₀ - t₀))) hΔ_nn)
        rw [show s₀ + 1 - t₀ = (s₀ - t₀) + 1 by omega, pow_succ]
        nlinarith [h1, h2]
      rw [hupd s₀ hs₀_ge v', ← add_sum_erase univ _ (mem_univ u')]
      linarith [hedge_term, hsum_other]
    have hv'_new : v' ∈ R (k + 1) := by
      rw [mem_filter]
      refine ⟨mem_univ v', fun s hs ↦ hpersist (s₀ + 1) (by omega) v' hv'_step s ?_⟩
      have hmul : (k + 1) * (B + D) = k * (B + D) + (B + D) := by ring
      omega
    have hsub : insert v' (R k) ⊆ R (k + 1) := fun x hx ↦
      (mem_insert.mp hx).elim (fun h ↦ h ▸ hv'_new) (fun h ↦ hR_step k h)
    calc
      (R k).card + 1 = (insert v' (R k)).card := (card_insert_of_notMem hv').symm
      _ ≤ (R (k + 1)).card := card_le_card hsub
  have hcard : ∀ k, min (k + 1) (Fintype.card V) ≤ (R k).card := fun k ↦ by
    induction k with
    | zero => exact le_trans (min_le_left 1 _) (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
    | succ k ih =>
      by_cases hfull : R k = univ
      · have hfull' : R (k + 1) = univ :=
          eq_univ_iff_forall.mpr fun v ↦ hR_step k (hfull ▸ mem_univ v)
        rw [hfull', card_univ]; exact min_le_right _ _
      · have hg := hR_grow k hfull
        have hlt : (R k).card < Fintype.card V := by
          by_contra hge
          exact hfull (Finset.eq_univ_of_card (R k) (le_antisymm (card_le_univ _) (by omega)))
        have hmin : min (k + 1) (Fintype.card V) = k + 1 := min_eq_left (by omega)
        rw [hmin] at ih; omega
  have huniv : R (Fintype.card V - 1) = univ := by
    have hk := hcard (Fintype.card V - 1)
    have hmin : min (Fintype.card V - 1 + 1) (Fintype.card V) = Fintype.card V := by
      have := Fintype.card_pos (α := V); omega
    rw [hmin] at hk
    exact Finset.eq_univ_of_card _ (le_antisymm (card_le_univ _) hk)
  apply sup'_le
  rintro ⟨v, d⟩ _
  have hv_mem := (mem_filter.mp (huniv ▸ mem_univ v)).2
  have hs_ge : t₀ + (Fintype.card V - 1) * (B + D) ≤ t₀ + H - d.1 := by
    have := d.2; dsimp [H]; omega
  have hbd := hv_mem (t₀ + H - d.1) hs_ge
  have hpow := pow_le_pow_of_le_one hEdges.1.le hη_le (by omega : t₀ + H - d.1 - t₀ ≤ H)
  nlinarith [hbd, hpow, hΔ_nn]

private theorem async_one_block_delayRange {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {Adj : ℕ → V → V → Prop} {B D : ℕ} {η : ℝ} {z : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hτ_le : ∀ t i j, τ t i j ≤ D)
    (hτ_self : ∀ t i, τ t i i = 0)
    (t₀ : ℕ)
    (hupd : ∀ s, t₀ ≤ s → ∀ i, z (s + 1) i = ∑ j : V, W s i j * z (s - τ s i j) j) :
    let H := (Fintype.card V - 1) * (B + D) + D
    delayRange D z (t₀ + H) ≤ (1 - (1 / 2 : ℝ) * η ^ H) * delayRange D z t₀ := by
  intro H
  have hmax_le (z' : ℕ → V → ℝ)
      (hz' : ∀ s, t₀ ≤ s → ∀ i, z' (s + 1) i = ∑ j : V, W s i j * z' (s - τ s i j) j) :
      delayMax D z' (t₀ + H) ≤ delayMax D z' t₀ := by
    have hfut : ∀ k j, z' (t₀ + k) j ≤ delayMax D z' t₀ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro j; cases k with
        | zero =>
          have h := le_sup' (fun p : V × Fin (D + 1) ↦ z' (t₀ - p.2.1) p.1)
            (mem_univ (j, ⟨0, Nat.succ_pos D⟩))
          dsimp only at h
          rw [Nat.sub_zero] at h
          exact h
        | succ k =>
          rw [← Nat.add_assoc, hz' (t₀ + k) (Nat.le_add_right t₀ k) j]
          calc
            ∑ l : V, W (t₀ + k) j l * z' (t₀ + k - τ (t₀ + k) j l) l
              ≤ ∑ l : V, W (t₀ + k) j l * delayMax D z' t₀ := sum_le_sum fun l _ ↦ by
                  refine mul_le_mul_of_nonneg_left ?_ ((hRow (t₀ + k)).1 j l)
                  by_cases hge : t₀ ≤ t₀ + k - τ (t₀ + k) j l
                  · let m := (t₀ + k - τ (t₀ + k) j l) - t₀
                    rw [show t₀ + k - τ (t₀ + k) j l = t₀ + m by omega]; exact ih m (by omega) l
                  · let d := t₀ - (t₀ + k - τ (t₀ + k) j l)
                    rw [show t₀ + k - τ (t₀ + k) j l = t₀ - d by omega]
                    exact le_sup' (fun p : V × Fin (D + 1) ↦ z' (t₀ - p.2.1) p.1)
                      (mem_univ (l, ⟨d, Nat.lt_succ_of_le (by have := hτ_le (t₀ + k) j l; omega)⟩))
            _ = delayMax D z' t₀ := by rw [← sum_mul, (hRow (t₀ + k)).2 j, one_mul]
    apply sup'_le; rintro ⟨j, d⟩ _
    by_cases hge : t₀ ≤ t₀ + H - d.1
    · have := hfut (t₀ + H - d.1 - t₀) j
      rwa [Nat.add_sub_of_le hge] at this
    · let d' := t₀ - (t₀ + H - d.1)
      have hd' : d' ≤ D := by have := d.2; omega
      rw [show t₀ + H - d.1 = t₀ - d' by omega]
      exact le_sup' (fun p : V × Fin (D + 1) ↦ z' (t₀ - p.2.1) p.1)
        (mem_univ (j, ⟨d', Nat.lt_succ_of_le hd'⟩))
  let y : ℕ → V → ℝ := fun s i ↦ -z s i
  have hupd_y : ∀ s, t₀ ≤ s → ∀ i, y (s + 1) i = ∑ j : V, W s i j * y (s - τ s i j) j :=
    fun s hs i ↦ by simp only [y, hupd s hs i, mul_neg, sum_neg_distrib]
  have hmax_y (s : ℕ) : delayMax D y s = -delayMin D z s := by
    apply le_antisymm
    · apply sup'_le; rintro ⟨j, d⟩ _
      exact neg_le_neg (inf'_le (fun p : V × Fin (D + 1) ↦ z (s - p.2.1) p.1) (mem_univ (j, d)))
    · rw [neg_le]; apply le_inf'; rintro ⟨j, d⟩ _
      exact neg_le.mp (le_sup' (fun p : V × Fin (D + 1) ↦ y (s - p.2.1) p.1) (mem_univ (j, d)))
  have hmin_y (s : ℕ) : delayMin D y s = -delayMax D z s := by
    apply le_antisymm
    · rw [le_neg]; apply sup'_le; rintro ⟨j, d⟩ _
      exact le_neg.mp (inf'_le (fun p : V × Fin (D + 1) ↦ y (s - p.2.1) p.1) (mem_univ (j, d)))
    · apply le_inf'; rintro ⟨j, d⟩ _
      exact neg_le_neg (le_sup' (fun p : V × Fin (D + 1) ↦ z (s - p.2.1) p.1) (mem_univ (j, d)))
  have hrange_y (s : ℕ) : delayRange D y s = delayRange D z s := by
    simp [delayRange, hmax_y, hmin_y]; ring
  let i₀ : V := Classical.arbitrary V
  by_cases hmid : z t₀ i₀ ≤ (delayMax D z t₀ + delayMin D z t₀) / 2
  · have hmax := async_one_block_half_upper hRow hConn hEdges hτ_le hτ_self t₀ hupd i₀ hmid
    have hmin_y_bd := hmax_le y hupd_y
    rw [hmax_y, hmax_y] at hmin_y_bd
    dsimp only [delayRange] at hmax ⊢
    linarith
  · have hmid_y : y t₀ i₀ ≤ (delayMax D y t₀ + delayMin D y t₀) / 2 := by
      simp only [y, hmax_y, hmin_y]; linarith
    have hy_contr := async_one_block_half_upper hRow hConn hEdges hτ_le hτ_self t₀ hupd_y i₀ hmid_y
    dsimp only at hy_contr
    rw [hmax_y, hmax_y, hrange_y] at hy_contr
    have hmax_bd := hmax_le z hupd
    dsimp only [delayRange] at hy_contr ⊢
    linarith

/-- **Bounded-delay asynchronous consensus with additive perturbations (`[tsitsiklis1986]`).**
If `x (t + 1) i = ∑ j, W t i j • x (t - τ t i j) j + e t i` with bounded delays `τ t i j ≤ D`
(`τ t i i = 0`) and bounded perturbations `‖e t i‖ ≤ ε`, then over every real normed space `E` the
delayed norm diameter satisfies an explicit geometric-to-neighborhood bound with
`H = (|V| - 1) * (B + D) + D`
and `q = 1 - η ^ H / 2`. This differs from Section IV in `[tsitsiklis1986]` by deriving the exact
coupling bound via Hahn–Banach comparison to an unperturbed delayed trajectory. -/
@[main_result, cite tsitsiklis1986 "Section IV, perturbed asynchronous consensus stability"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Geometric decay (1 − η^H / 2)^k + (4H / η^H) ε")]
theorem partially_async_delayed_comm_perturbation_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {Adj : ℕ → V → V → Prop}
    {B D : ℕ} {η ε : ℝ} {x e : ℕ → V → E}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hτ_le : ∀ t i j, τ t i j ≤ D)
    (hτ_self : ∀ t i, τ t i i = 0)
    (hupd : ∀ t i, x (t + 1) i = (∑ j : V, W t i j • x (t - τ t i j) j) + e t i)
    (hε_nn : 0 ≤ ε)
    (he : ∀ t i, ‖e t i‖ ≤ ε)
    (k : ℕ) :
    let H := (Fintype.card V - 1) * (B + D) + D
    let q := 1 - (1 / 2 : ℝ) * η ^ H
    delayNormDiam D x (k * H) ≤
      q ^ k * delayNormDiam D x 0 + (4 * (H : ℝ) / η ^ H) * ε := by
  intro H q
  have hη_le : η ≤ 1 := by
    let i₀ : V := Classical.arbitrary V
    exact le_trans (hEdges.2.2.1 0 i₀) <|
      (Finset.single_le_sum (fun a _ ↦ (hRow 0).1 i₀ a) (mem_univ i₀)).trans_eq ((hRow 0).2 i₀)
  have hηH_pos : 0 < η ^ H := pow_pos hEdges.1 H
  have hq_nn : 0 ≤ q := by
    have := pow_le_one₀ hEdges.1.le hη_le (n := H); dsimp [q]; linarith
  -- One-block inequality: couple `x` to an unperturbed delayed trajectory `z` agreeing on `s ≤ t₀`.
  have hstep (t₀ : ℕ) :
      delayNormDiam D x (t₀ + H) ≤ q * delayNormDiam D x t₀ + 2 * (H : ℝ) * ε := by
    let z : ℕ → V → E := fun t ↦
      Nat.strongRecOn t fun s rec ↦
        if h : s ≤ t₀ then x s
        else fun i ↦ ∑ j : V, W (s - 1) i j •
          rec (s - 1 - τ (s - 1) i j) (by omega) j
    have hz_le : ∀ s ≤ t₀, z s = x s := fun s hs ↦ by
      dsimp only [z]; rw [Nat.strongRecOn_eq]; exact dite_eq_left hs
    have hz_gt : ∀ s, t₀ ≤ s → ∀ i, z (s + 1) i = ∑ j : V, W s i j • z (s - τ s i j) j := by
      intro s hs i
      dsimp only [z]; rw [Nat.strongRecOn_eq]; simp [show ¬ (s + 1 ≤ t₀) by omega]
    have hdiff : ∀ m : ℕ, ∀ i : V, ‖x (t₀ + m) i - z (t₀ + m) i‖ ≤ (m : ℝ) * ε := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro i
        cases m with
        | zero => simp [hz_le t₀ le_rfl]
        | succ m =>
          rw [← Nat.add_assoc, hupd (t₀ + m) i, hz_gt (t₀ + m) (Nat.le_add_right t₀ m) i]
          have hre : (∑ j : V, W (t₀ + m) i j • x (t₀ + m - τ (t₀ + m) i j) j) + e (t₀ + m) i -
              (∑ j : V, W (t₀ + m) i j • z (t₀ + m - τ (t₀ + m) i j) j) =
              (∑ j : V, W (t₀ + m) i j •
                (x (t₀ + m - τ (t₀ + m) i j) j - z (t₀ + m - τ (t₀ + m) i j) j)) +
                e (t₀ + m) i := by
            rw [add_sub_right_comm, ← sum_sub_distrib]
            congr 1; exact sum_congr rfl fun j _ ↦ (smul_sub ..).symm
          rw [hre]
          have hbd_j : ∀ j : V, ‖x (t₀ + m - τ (t₀ + m) i j) j - z (t₀ + m - τ (t₀ + m) i j) j‖ ≤
              (m : ℝ) * ε := fun j ↦ by
            by_cases hge : t₀ ≤ t₀ + m - τ (t₀ + m) i j
            · let r := (t₀ + m - τ (t₀ + m) i j) - t₀
              have hr_eq : t₀ + r = t₀ + m - τ (t₀ + m) i j := by omega
              rw [← hr_eq]
              exact (ih r (by omega) j).trans
                (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ m by omega)) hε_nn)
            · rw [hz_le _ (by omega), sub_self, norm_zero]
              exact mul_nonneg (Nat.cast_nonneg _) hε_nn
          calc
            ‖(∑ j : V, W (t₀ + m) i j •
                (x (t₀ + m - τ (t₀ + m) i j) j - z (t₀ + m - τ (t₀ + m) i j) j)) +
                e (t₀ + m) i‖
              ≤ (∑ j : V, W (t₀ + m) i j *
                  ‖x (t₀ + m - τ (t₀ + m) i j) j - z (t₀ + m - τ (t₀ + m) i j) j‖) +
                  ‖e (t₀ + m) i‖ := by
                  have h1 := norm_add_le
                    (∑ j : V, W (t₀ + m) i j •
                      (x (t₀ + m - τ (t₀ + m) i j) j - z (t₀ + m - τ (t₀ + m) i j) j))
                    (e (t₀ + m) i)
                  have h2 : ‖∑ j : V, W (t₀ + m) i j •
                      (x (t₀ + m - τ (t₀ + m) i j) j - z (t₀ + m - τ (t₀ + m) i j) j)‖ ≤
                      ∑ j : V, W (t₀ + m) i j *
                        ‖x (t₀ + m - τ (t₀ + m) i j) j - z (t₀ + m - τ (t₀ + m) i j) j‖ :=
                    (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ by
                      rw [norm_smul, Real.norm_of_nonneg ((hRow (t₀ + m)).1 i j)])
                  linarith
            _ ≤ (∑ j : V, W (t₀ + m) i j * ((m : ℝ) * ε)) + ε :=
                  add_le_add (sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (hbd_j j) ((hRow (t₀ + m)).1 i j)) (he _ _)
            _ = ((m + 1 : ℕ) : ℝ) * ε := by
                  rw [← sum_mul, (hRow (t₀ + m)).2 i, one_mul]; push_cast; ring
    have hdiff_win : ∀ d ≤ D, ∀ i : V,
        ‖x (t₀ + H - d) i - z (t₀ + H - d) i‖ ≤ (H : ℝ) * ε := fun d _ i ↦ by
      by_cases hge : t₀ ≤ t₀ + H - d
      · let r := (t₀ + H - d) - t₀
        have hr_eq : t₀ + r = t₀ + H - d := by omega
        rw [← hr_eq]
        exact (hdiff r i).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ H by omega)) hε_nn)
      · rw [hz_le _ (by omega), sub_self, norm_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hε_nn
    -- Shift `z` to time `t₀` and apply `async_bounded_delay_consensus_contraction` via Hahn–Banach.
    let zShift : ℕ → V → E := fun m ↦ z (t₀ + m)
    have hcontr_z : delayNormDiam D z (t₀ + H) ≤ q * delayNormDiam D x t₀ := by
      apply sup'_le
      rintro ⟨⟨i, d₁⟩, ⟨j, d₂⟩⟩ _
      let v : E := z (t₀ + H - d₁.1) i - z (t₀ + H - d₂.1) j
      by_cases hv : v = 0
      · rw [show ‖z (t₀ + H - d₁.1) i - z (t₀ + H - d₂.1) j‖ = 0 by simp [v, hv]]
        exact mul_nonneg hq_nn (delayNormDiam_nonneg D x t₀)
      · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ v
        have hupd_φ : ∀ s, t₀ ≤ s → ∀ a,
            φ (z (s + 1) a) = ∑ l : V, W s a l * φ (z (s - τ s a l) l) := fun s hs a ↦ by
          rw [hz_gt s hs a, map_sum]; exact sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]
        have hcontr := async_one_block_delayRange (z := fun s a ↦ φ (z s a))
          hRow hConn hEdges hτ_le hτ_self t₀ hupd_φ
        dsimp only at hcontr
        have hv_le : ‖v‖ ≤ delayRange D (fun s a ↦ φ (z s a)) (t₀ + H) := by
          have hφ_val' : φ v = ‖v‖ := by simpa using hφ_val
          rw [← hφ_val']
          change φ (z (t₀ + H - d₁.1) i - z (t₀ + H - d₂.1) j) ≤
            delayMax D (fun s a ↦ φ (z s a)) (t₀ + H) - delayMin D (fun s a ↦ φ (z s a)) (t₀ + H)
          rw [map_sub]
          have h1 : φ (z (t₀ + H - d₁.1) i) ≤ delayMax D (fun s a ↦ φ (z s a)) (t₀ + H) :=
            le_sup' (fun p : V × Fin (D + 1) ↦ φ (z (t₀ + H - p.2.1) p.1)) (mem_univ (i, d₁))
          have h2 : delayMin D (fun s a ↦ φ (z s a)) (t₀ + H) ≤ φ (z (t₀ + H - d₂.1) j) :=
            inf'_le (fun p : V × Fin (D + 1) ↦ φ (z (t₀ + H - p.2.1) p.1)) (mem_univ (j, d₂))
          linarith
        have hrange_eq : delayRange D (fun s a ↦ φ (z s a)) t₀ =
            delayRange D (fun s a ↦ φ (x s a)) t₀ := by
          have hEq : ∀ p : V × Fin (D + 1), φ (z (t₀ - p.2.1) p.1) = φ (x (t₀ - p.2.1) p.1) :=
            fun p ↦ by rw [hz_le _ (Nat.sub_le t₀ p.2.1)]
          simp only [delayRange, delayMax, delayMin, hEq]
        rw [hrange_eq] at hcontr
        exact hv_le.trans (hcontr.trans (mul_le_mul_of_nonneg_left
          (dual_delayRange_le_delayNormDiam D x hφ_norm t₀) hq_nn))
    apply sup'_le
    rintro ⟨⟨i, d₁⟩, ⟨j, d₂⟩⟩ _
    have h1 := hdiff_win d₁.1 (Nat.lt_succ_iff.mp d₁.2) i
    have h2 := hdiff_win d₂.1 (Nat.lt_succ_iff.mp d₂.2) j
    have hz_bd : ‖z (t₀ + H - d₁.1) i - z (t₀ + H - d₂.1) j‖ ≤ q * delayNormDiam D x t₀ :=
      (norm_sub_le_delayNormDiam D z (Nat.lt_succ_iff.mp d₁.2)
        (Nat.lt_succ_iff.mp d₂.2) i j).trans hcontr_z
    calc
      ‖x (t₀ + H - d₁.1) i - x (t₀ + H - d₂.1) j‖
        ≤ ‖x (t₀ + H - d₁.1) i - z (t₀ + H - d₁.1) i‖ +
            ‖z (t₀ + H - d₁.1) i - z (t₀ + H - d₂.1) j‖ +
            ‖z (t₀ + H - d₂.1) j - x (t₀ + H - d₂.1) j‖ := by
              have ha := norm_sub_le_norm_sub_add_norm_sub
                (x (t₀ + H - d₁.1) i) (z (t₀ + H - d₁.1) i) (x (t₀ + H - d₂.1) j)
              have hb := norm_sub_le_norm_sub_add_norm_sub
                (z (t₀ + H - d₁.1) i) (z (t₀ + H - d₂.1) j) (x (t₀ + H - d₂.1) j)
              linarith
      _ ≤ q * delayNormDiam D x t₀ + 2 * (H : ℝ) * ε := by
            rw [norm_sub_rev (z (t₀ + H - d₂.1) j)]; linarith
  -- Unroll the 1-block affine recurrence `u (k + 1) ≤ q * u k + 2 H ε`.
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, one_mul]
    have : 0 ≤ (4 * (H : ℝ) / η ^ H) * ε := by positivity
    linarith
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul]
    have hs := hstep (k * H)
    have hsum : q * ((4 * (H : ℝ) / η ^ H) * ε) + 2 * (H : ℝ) * ε =
        (4 * (H : ℝ) / η ^ H) * ε := by
      dsimp [q]; field_simp [hηH_pos.ne']; ring
    calc
      delayNormDiam D x (k * H + H)
        ≤ q * delayNormDiam D x (k * H) + 2 * (H : ℝ) * ε := hs
      _ ≤ q * (q ^ k * delayNormDiam D x 0 + (4 * (H : ℝ) / η ^ H) * ε) +
            2 * (H : ℝ) * ε := add_le_add (mul_le_mul_of_nonneg_left ih hq_nn) le_rfl
      _ = q ^ (k + 1) * delayNormDiam D x 0 + (4 * (H : ℝ) / η ^ H) * ε := by
            rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, hsum]

/-- **Partially asynchronous distributed gradient optimization (`[tsitsiklis1986]`).** On any real
inner product space `H`, consider `N = |V|` agents minimizing `F x = ∑ i : V, f i x` where each
`f i : H → ℝ` is convex with subgradient `g i` (`‖g i z‖ ≤ G`). Under time-varying `B`-jointly
strongly connected doubly stochastic mixing matrices `W t` (edge/self-loop floor `η > 0`) and
bounded gradient delays `σ t i ≤ D`, the iterates
`x (t + 1) i = (∑ j, W t i j • x t j) - α • g i (x (t - σ t i) i)` satisfy an explicit ergodic
optimality-gap bound with exact `D` and `M / (1 - ρ)` dependence, where `M = (|V| - 1) * B` and
`ρ = 1 - |V| * η ^ M`. This differs from Section IV in `[tsitsiklis1986]` by covering
heterogeneous (possibly nonsmooth) convex objectives over arbitrary real inner product spaces with
explicit finite-time network and delay constants. -/
@[main_result, cite tsitsiklis1986 "Section IV, partially asynchronous gradient optimization"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := ergodic)
    (rate := "O(1/(αT) + (D + M/(1−ρ))/T + α(D + M/(1−ρ) + 1)G²)")]
theorem partially_async_dgd_ergodic_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ℕ → Matrix V V ℝ} {Adj : ℕ → V → V → Prop} {B D : ℕ} {η α G : ℝ}
    {f : V → H → ℝ} {g : V → H → H} {σ : ℕ → V → ℕ} {x : ℕ → V → H} (xStar : H)
    (hW : ∀ t, IsDoublyStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hσ : ∀ t i, σ t i ≤ D)
    (hupd : ∀ t i, x (t + 1) i =
      (∑ j : V, W t i j • x t j) - α • g i (x (t - σ t i) i))
    (hconv : ∀ i u v, f i v ≥ f i u + ⟪g i u, v - u⟫_ℝ)
    (hG : ∀ i u, ‖g i u‖ ≤ G)
    (hα_pos : 0 < α) (hG_nn : 0 ≤ G)
    {T : ℕ} (hT : 0 < T) :
    let M := (Fintype.card V - 1) * B
    let ρ := 1 - (Fintype.card V : ℝ) * η ^ M
    let N : ℝ := Fintype.card V
    let F : H → ℝ := fun z ↦ ∑ i : V, f i z
    let xbarAvg : H := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, avgVec (x t)
    F xbarAvg - F xStar ≤
      N * ‖avgVec (x 0) - xStar‖ ^ 2 / (2 * α * T) +
        (2 * N * G / T) * ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) +
        N * (2 * (D : ℝ) + 8 * M / (1 - ρ) + 1 / 2) * α * G ^ 2 := by
  classical
  intro M ρ N F xbarAvg
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hηM_pos : 0 < η ^ M := pow_pos hEdges.1 M
  have h1subρ : 1 - ρ = N * η ^ M := by dsimp [ρ, N]; ring
  have h1subρ_pos : 0 < 1 - ρ := by rw [h1subρ]; positivity
  -- Exact average recursion: `x̄_{t+1} = x̄_t - (α / N) • ∑ i, g i (x (t - σ t i) i)`.
  have havg_step (t : ℕ) :
      avgVec (x (t + 1)) = avgVec (x t) - (α / N) • ∑ i : V, g i (x (t - σ t i) i) := by
    have h1 : avgVec (x (t + 1)) = avgVec (mixVec (W t) (x t)) -
        (α / N) • ∑ i : V, g i (x (t - σ t i) i) := by
      simp only [avgVec, mixVec, hupd, sum_sub_distrib, ← smul_sum, smul_sub, smul_smul, N]
      congr 2; ring
    rw [h1, avgVec_mixVec (hW t).2]
  have havg_drift (t : ℕ) : ‖avgVec (x (t + 1)) - avgVec (x t)‖ ≤ α * G := by
    rw [havg_step t, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hα_pos.le hN_pos.le)]
    calc
      α / N * ‖∑ i : V, g i (x (t - σ t i) i)‖
        ≤ α / N * ∑ i : V, ‖g i (x (t - σ t i) i)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (div_nonneg hα_pos.le hN_pos.le)
      _ ≤ α / N * ∑ _i : V, G :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hG i _) (div_nonneg hα_pos.le hN_pos.le)
      _ = α * G := by
            rw [sum_const, card_univ, nsmul_eq_mul]; change α / N * (N * G) = α * G
            field_simp [hN_pos.ne']
  have havg_multi (s d : ℕ) : ‖avgVec (x (s + d)) - avgVec (x s)‖ ≤ (d : ℝ) * α * G := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        ‖avgVec (x (s + (d + 1))) - avgVec (x s)‖
          ≤ ‖avgVec (x (s + d + 1)) - avgVec (x (s + d))‖ +
              ‖avgVec (x (s + d)) - avgVec (x s)‖ := by
                rw [← Nat.add_assoc]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ α * G + (d : ℝ) * α * G := add_le_add (havg_drift _) ih
        _ = ((d + 1 : ℕ) : ℝ) * α * G := by push_cast; ring
  -- Network diameter bound with additive forcing `2 α G`.
  have hdiam_step (t : ℕ) : networkDiam (x (t + 1)) ≤ networkDiam (x t) + 2 * α * G := by
    apply sup'_le; rintro ⟨i, j⟩ _
    rw [hupd t i, hupd t j]
    have hmix : ‖(∑ l : V, W t i l • x t l) - (∑ l : V, W t j l • x t l)‖ ≤ networkDiam (x t) := by
      have h := networkDiam_mix_le (hW t).1 (fun a b ↦ (hW t).1.1 a b) (x t)
      have hsub := norm_sub_le_networkDiam (fun a ↦ ∑ l : V, W t a l • x t l) i j
      simpa using hsub.trans h
    have he1 : ‖α • g i (x (t - σ t i) i)‖ ≤ α * G := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      exact mul_le_mul_of_nonneg_left (hG i _) hα_pos.le
    have he2 : ‖α • g j (x (t - σ t j) j)‖ ≤ α * G := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      exact mul_le_mul_of_nonneg_left (hG j _) hα_pos.le
    have heq : ((∑ l : V, W t i l • x t l) - α • g i (x (t - σ t i) i)) -
        ((∑ l : V, W t j l • x t l) - α • g j (x (t - σ t j) j)) =
        ((∑ l : V, W t i l • x t l) - (∑ l : V, W t j l • x t l)) -
          α • g i (x (t - σ t i) i) + α • g j (x (t - σ t j) j) := by abel
    rw [heq]
    calc
      ‖_‖ ≤ ‖((∑ l : V, W t i l • x t l) - (∑ l : V, W t j l • x t l)) -
              α • g i (x (t - σ t i) i)‖ + ‖α • g j (x (t - σ t j) j)‖ := norm_add_le _ _
      _ ≤ ‖(∑ l : V, W t i l • x t l) - (∑ l : V, W t j l • x t l)‖ +
            ‖α • g i (x (t - σ t i) i)‖ + ‖α • g j (x (t - σ t j) j)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ networkDiam (x t) + 2 * α * G := by linarith
  have hdiam_unroll (s m : ℕ) :
      ∀ i : V, ‖x (s + m) i - ∑ j : V, transitionMatrix W s m i j • x s j‖ ≤
        (m : ℝ) * α * G := by
    induction m with
    | zero => intro i; simp [Matrix.one_apply]
    | succ m ih =>
      intro i
      rw [← Nat.add_assoc, hupd (s + m) i, transitionMatrix_succ]
      have hre : (∑ l : V, W (s + m) i l • x (s + m) l) - α • g i (x (s + m - σ (s + m) i) i) -
          (∑ j : V, (W (s + m) * transitionMatrix W s m) i j • x s j) =
          (∑ l : V, W (s + m) i l •
            (x (s + m) l - ∑ j : V, transitionMatrix W s m l j • x s j)) -
            α • g i (x (s + m - σ (s + m) i) i) := by
        rw [sub_right_comm]; congr 1
        simp_rw [smul_sub, sum_sub_distrib]; congr 1
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact sum_congr rfl fun j _ ↦ by rw [← sum_smul, Matrix.mul_apply]
      rw [hre]
      calc
        ‖_‖ ≤ (∑ l : V, W (s + m) i l *
                ‖x (s + m) l - ∑ j : V, transitionMatrix W s m l j • x s j‖) +
                ‖α • g i (x (s + m - σ (s + m) i) i)‖ := by
                have h1 := norm_sub_le
                  (∑ l : V, W (s + m) i l •
                    (x (s + m) l - ∑ j : V, transitionMatrix W s m l j • x s j))
                  (α • g i (x (s + m - σ (s + m) i) i))
                have h2 : ‖∑ l : V, W (s + m) i l •
                    (x (s + m) l - ∑ j : V, transitionMatrix W s m l j • x s j)‖ ≤
                    ∑ l : V, W (s + m) i l *
                      ‖x (s + m) l - ∑ j : V, transitionMatrix W s m l j • x s j‖ :=
                  (norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ by
                    rw [norm_smul, Real.norm_of_nonneg ((hW (s + m)).1.1 i l)])
                linarith
        _ ≤ (∑ l : V, W (s + m) i l * ((m : ℝ) * α * G)) + α * G :=
              add_le_add (sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (ih l) ((hW (s + m)).1.1 i l))
                (by rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
                    exact mul_le_mul_of_nonneg_left (hG i _) hα_pos.le)
        _ = ((m + 1 : ℕ) : ℝ) * α * G := by
              rw [← sum_mul, (hW (s + m)).1.2 i, one_mul]; push_cast; ring
  have hρ_nn : 0 ≤ ρ := by
    by_cases hM : M = 0
    · have hcard1 : Fintype.card V = 1 := by
        have hB : 0 < B := hConn.1
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        have hmul0 : (Fintype.card V - 1) * B = 0 := hM
        have hsub0 : Fintype.card V - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_right hB.ne'
        omega
      simp [ρ, M, hM, hcard1]
    · exact sub_nonneg.mpr (card_mul_le_one_of_isRowStochastic
        (transitionMatrix_isRowStochastic (fun s ↦ (hW s).1) 0 M)
        (transitionMatrix_pos_of_joint_connectivity hConn hEdges 0))
  have hρ_lt : ρ < 1 := by linarith [h1subρ_pos]
  have hdiam_blk (s : ℕ) :
      networkDiam (x (s + M)) ≤ ρ * networkDiam (x s) + 2 * (M : ℝ) * α * G := by
    have hmix_bd : networkDiam (fun i ↦ ∑ j : V, transitionMatrix W s M i j • x s j) ≤
        ρ * networkDiam (x s) :=
      networkDiam_mix_le (transitionMatrix_isRowStochastic (fun r ↦ (hW r).1) s M)
        (transitionMatrix_pos_of_joint_connectivity hConn hEdges s) (x s)
    apply sup'_le; rintro ⟨i, j⟩ _
    have h1 := hdiam_unroll s M i
    have h2 := hdiam_unroll s M j
    have h3 := (norm_sub_le_networkDiam
      (fun a ↦ ∑ l : V, transitionMatrix W s M a l • x s l) i j).trans hmix_bd
    have ha := norm_sub_le_norm_sub_add_norm_sub
      (x (s + M) i) (∑ l : V, transitionMatrix W s M i l • x s l) (x (s + M) j)
    have hb := norm_sub_le_norm_sub_add_norm_sub
      (∑ l : V, transitionMatrix W s M i l • x s l)
      (∑ l : V, transitionMatrix W s M j l • x s l) (x (s + M) j)
    rw [norm_sub_rev (∑ l : V, transitionMatrix W s M j l • x s l)] at hb
    linarith
  have hdiam_all (s : ℕ) :
      networkDiam (x s) ≤ ρ ^ (s / M) * networkDiam (x 0) +
        (4 * (M : ℝ) / (1 - ρ)) * α * G := by
    by_cases hM : M = 0
    · have hcard1 : Fintype.card V = 1 := by
        have hB : 0 < B := hConn.1
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        have hmul0 : (Fintype.card V - 1) * B = 0 := hM
        have hsub0 : Fintype.card V - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_right hB.ne'
        omega
      have h0 : networkDiam (x s) = 0 := by
        apply le_antisymm _ (networkDiam_nonneg _)
        apply sup'_le; rintro ⟨i, j⟩ _
        simp [Fintype.card_le_one_iff.mp hcard1.le i j]
      rw [h0]
      exact add_nonneg (mul_nonneg (pow_nonneg hρ_nn _) (networkDiam_nonneg _)) (by positivity)
    · have hrem_bd (q r : ℕ) : networkDiam (x (q + r)) ≤
          networkDiam (x q) + 2 * (r : ℝ) * α * G := by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [← Nat.add_assoc]
          have hs := hdiam_step (q + r)
          have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          rw [hcast]; linarith
      let r := s % M
      have hshift_ind (k : ℕ) :
          networkDiam (x (r + k * M)) ≤ ρ ^ k * networkDiam (x r) +
            (2 * (M : ℝ) / (1 - ρ)) * α * G := by
        induction k with
        | zero =>
          simp only [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul]
          linarith [show 0 ≤ (2 * (M : ℝ) / (1 - ρ)) * α * G by positivity]
        | succ k ih =>
          rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
          have hst := hdiam_blk (r + k * M)
          have hsum : ρ * ((2 * (M : ℝ) / (1 - ρ)) * α * G) + 2 * (M : ℝ) * α * G =
              (2 * (M : ℝ) / (1 - ρ)) * α * G := by field_simp [h1subρ_pos.ne']; ring
          calc
            networkDiam (x (r + k * M + M))
              ≤ ρ * networkDiam (x (r + k * M)) + 2 * (M : ℝ) * α * G := hst
            _ ≤ ρ * (ρ ^ k * networkDiam (x r) + (2 * (M : ℝ) / (1 - ρ)) * α * G) +
                  2 * (M : ℝ) * α * G := add_le_add (mul_le_mul_of_nonneg_left ih hρ_nn) le_rfl
            _ = ρ ^ (k + 1) * networkDiam (x r) + (2 * (M : ℝ) / (1 - ρ)) * α * G := by
                  rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, hsum]
      have hsr : s = r + (s / M) * M := by
        dsimp [r]; rw [Nat.mul_comm]; exact (Nat.mod_add_div s M).symm
      have hr_le : (r : ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt s (Nat.pos_of_ne_zero hM)).le
      have h0r : networkDiam (x r) ≤ networkDiam (x 0) + 2 * (M : ℝ) * α * G := by
        have h := hrem_bd 0 r; simp only [Nat.zero_add] at h
        have hm := mul_le_mul_of_nonneg_right hr_le (mul_nonneg hα_pos.le hG_nn)
        linarith
      have hfinal := hshift_ind (s / M)
      rw [← hsr] at hfinal
      have hpow_le : ρ ^ (s / M) ≤ 1 := pow_le_one₀ hρ_nn hρ_lt.le
      have h1subρ_le1 : 1 - ρ ≤ 1 := by linarith
      have h2M_le : 2 * (M : ℝ) ≤ 2 * (M : ℝ) / (1 - ρ) :=
        (le_div_iff₀ h1subρ_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) M, h1subρ_le1])
      calc
        networkDiam (x s)
          ≤ ρ ^ (s / M) * (networkDiam (x 0) + 2 * (M : ℝ) * α * G) +
              (2 * (M : ℝ) / (1 - ρ)) * α * G :=
              hfinal.trans (add_le_add (mul_le_mul_of_nonneg_left h0r (pow_nonneg hρ_nn _)) le_rfl)
        _ ≤ ρ ^ (s / M) * networkDiam (x 0) + 2 * (M : ℝ) * α * G +
              (2 * (M : ℝ) / (1 - ρ)) * α * G := by
              rw [mul_add]
              linarith [mul_le_mul_of_nonneg_right hpow_le
                (show 0 ≤ 2 * (M : ℝ) * α * G by positivity)]
        _ ≤ ρ ^ (s / M) * networkDiam (x 0) + (4 * (M : ℝ) / (1 - ρ)) * α * G := by
              have h4 : 2 * (M : ℝ) * α * G + (2 * (M : ℝ) / (1 - ρ)) * α * G ≤
                  (4 * (M : ℝ) / (1 - ρ)) * α * G := by
                have := mul_le_mul_of_nonneg_right h2M_le (mul_nonneg hα_pos.le hG_nn)
                ring_nf at this ⊢; linarith
              linarith
  -- Per-step average-iterate Lyapunov inequality.
  have hlyap (t : ℕ) :
      (2 * α / N) * (F (avgVec (x t)) - F xStar) ≤
        ‖avgVec (x t) - xStar‖ ^ 2 - ‖avgVec (x (t + 1)) - xStar‖ ^ 2 +
          (4 * α * G / N) * (∑ i : V, ‖avgVec (x t) - x (t - σ t i) i‖) + α ^ 2 * G ^ 2 := by
    have hsq : ‖avgVec (x (t + 1)) - xStar‖ ^ 2 =
        ‖avgVec (x t) - xStar‖ ^ 2 -
          (2 * α / N) * (∑ i : V, ⟪g i (x (t - σ t i) i), avgVec (x t) - xStar⟫_ℝ) +
          (α / N) ^ 2 * ‖∑ i : V, g i (x (t - σ t i) i)‖ ^ 2 := by
      have hsub : avgVec (x (t + 1)) - xStar =
          (avgVec (x t) - xStar) - (α / N) • ∑ i : V, g i (x (t - σ t i) i) := by
        rw [havg_step t, sub_right_comm]
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg hα_pos.le hN_pos.le),
        real_inner_smul_right, inner_sum, Finset.sum_congr rfl fun i _ ↦
          real_inner_comm (avgVec (x t) - xStar) (g i (x (t - σ t i) i))]
      ring
    have hquad : (α / N) ^ 2 * ‖∑ i : V, g i (x (t - σ t i) i)‖ ^ 2 ≤ α ^ 2 * G ^ 2 := by
      have hgn : ‖∑ i : V, g i (x (t - σ t i) i)‖ ≤ N * G := by
        calc
          ‖∑ i : V, g i (x (t - σ t i) i)‖ ≤ ∑ i : V, ‖g i (x (t - σ t i) i)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : V, G := sum_le_sum fun i _ ↦ hG i _
          _ = N * G := by rw [sum_const, card_univ, nsmul_eq_mul]
      have hgn_sq : ‖∑ i : V, g i (x (t - σ t i) i)‖ ^ 2 ≤ (N * G) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgn 2
      have h := mul_le_mul_of_nonneg_left hgn_sq (sq_nonneg (α / N))
      have heq : (α / N) ^ 2 * (N * G) ^ 2 = α ^ 2 * G ^ 2 := by field_simp [hN_pos.ne']
      linarith
    have hinner_lb (i : V) :
        f i (avgVec (x t)) - f i xStar - 2 * G * ‖avgVec (x t) - x (t - σ t i) i‖ ≤
          ⟪g i (x (t - σ t i) i), avgVec (x t) - xStar⟫_ℝ := by
      have h1 := hconv i (x (t - σ t i) i) xStar
      have h2 := hconv i (avgVec (x t)) (x (t - σ t i) i)
      have hsplit : avgVec (x t) - xStar =
          (avgVec (x t) - x (t - σ t i) i) + (x (t - σ t i) i - xStar) := by abel
      rw [hsplit, inner_add_right]
      have hcs1 : -G * ‖avgVec (x t) - x (t - σ t i) i‖ ≤
          ⟪g i (x (t - σ t i) i), avgVec (x t) - x (t - σ t i) i⟫_ℝ := by
        have h := abs_real_inner_le_norm (g i (x (t - σ t i) i)) (avgVec (x t) - x (t - σ t i) i)
        have hm := mul_le_mul_of_nonneg_right (hG i (x (t - σ t i) i))
          (norm_nonneg (avgVec (x t) - x (t - σ t i) i))
        linarith [(abs_le.mp h).1]
      have hcs2 : ⟪g i (avgVec (x t)), x (t - σ t i) i - avgVec (x t)⟫_ℝ ≥
          -G * ‖avgVec (x t) - x (t - σ t i) i‖ := by
        have h := abs_real_inner_le_norm (g i (avgVec (x t))) (x (t - σ t i) i - avgVec (x t))
        rw [norm_sub_rev] at h
        have hm := mul_le_mul_of_nonneg_right (hG i (avgVec (x t)))
          (norm_nonneg (avgVec (x t) - x (t - σ t i) i))
        linarith [(abs_le.mp h).1]
      have hrev : ⟪g i (x (t - σ t i) i), x (t - σ t i) i - xStar⟫_ℝ =
          -⟪g i (x (t - σ t i) i), xStar - x (t - σ t i) i⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hsum_lb := sum_le_sum fun i (_ : i ∈ univ) ↦ hinner_lb i
    simp_rw [sum_sub_distrib, ← mul_sum] at hsum_lb
    have hm := mul_le_mul_of_nonneg_left hsum_lb (div_nonneg (by linarith : 0 ≤ 2 * α) hN_pos.le)
    rw [mul_sub, mul_sub] at hm
    dsimp [F]
    have hcoef : 2 * α / N * (2 * G * ∑ i : V, ‖avgVec (x t) - x (t - σ t i) i‖) =
        4 * α * G / N * ∑ i : V, ‖avgVec (x t) - x (t - σ t i) i‖ := by ring
    linarith [hsq, hquad, hm, hcoef]
  -- Telescoping sum over `t ∈ Finset.range T`.
  have htel : (2 * α / N) * ∑ t ∈ Finset.range T, (F (avgVec (x t)) - F xStar) ≤
      ‖avgVec (x 0) - xStar‖ ^ 2 +
        (4 * α * G / N) * ∑ t ∈ Finset.range T, ∑ i : V, ‖avgVec (x t) - x (t - σ t i) i‖ +
        (T : ℝ) * α ^ 2 * G ^ 2 := by
    have hsum := sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hlyap t
    simp_rw [← mul_sum, sum_add_distrib] at hsum
    have htelescope : ∑ t ∈ Finset.range T,
        (‖avgVec (x t) - xStar‖ ^ 2 - ‖avgVec (x (t + 1)) - xStar‖ ^ 2) =
        ‖avgVec (x 0) - xStar‖ ^ 2 - ‖avgVec (x T) - xStar‖ ^ 2 := by
      have h := Finset.sum_range_sub' (fun t ↦ ‖avgVec (x t) - xStar‖ ^ 2) T
      exact h
    have hconst : ∑ _t ∈ Finset.range T, α ^ 2 * G ^ 2 = (T : ℝ) * α ^ 2 * G ^ 2 := by
      rw [sum_const, card_range, nsmul_eq_mul]; ring
    have hsqT : 0 ≤ ‖avgVec (x T) - xStar‖ ^ 2 := sq_nonneg _
    rw [← mul_sum] at hsum
    linarith [hsum, htelescope, hconst, hsqT]
  -- Bound each delayed error `‖avgVec (x t) - x (t - σ t i) i‖`.
  have hdel_err (t : ℕ) (i : V) :
      ‖avgVec (x t) - x (t - σ t i) i‖ ≤
        (D : ℝ) * α * G + networkDiam (x (t - σ t i)) := by
    have h1 : ‖avgVec (x t) - avgVec (x (t - σ t i))‖ ≤ (D : ℝ) * α * G := by
      have hs := havg_multi (t - σ t i) (t - (t - σ t i))
      rw [Nat.add_sub_of_le (Nat.sub_le t (σ t i))] at hs
      have hle : ((t - (t - σ t i) : ℕ) : ℝ) ≤ D := by
        exact_mod_cast le_trans (by omega : t - (t - σ t i) ≤ σ t i) (hσ t i)
      have hm := mul_le_mul_of_nonneg_right hle (mul_nonneg hα_pos.le hG_nn)
      linarith
    have h2 : ‖avgVec (x (t - σ t i)) - x (t - σ t i) i‖ ≤ networkDiam (x (t - σ t i)) := by
      rw [norm_sub_rev]
      have hrep : x (t - σ t i) i - avgVec (x (t - σ t i)) =
          N⁻¹ • ∑ j : V, (x (t - σ t i) i - x (t - σ t i) j) := by
        simp only [avgVec, sum_sub_distrib, sum_const, card_univ, smul_sub,
          ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), smul_smul, N,
          inv_mul_cancel₀ hN_pos.ne', one_smul]
      rw [hrep, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      calc
        N⁻¹ * ‖∑ j : V, (x (t - σ t i) i - x (t - σ t i) j)‖
          ≤ N⁻¹ * ∑ j : V, ‖x (t - σ t i) i - x (t - σ t i) j‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ N⁻¹ * ∑ _j : V, networkDiam (x (t - σ t i)) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ norm_sub_le_networkDiam _ i j)
                (inv_nonneg.mpr hN_pos.le)
        _ = networkDiam (x (t - σ t i)) := by
              rw [sum_const, card_univ, nsmul_eq_mul]; change N⁻¹ * (N * _) = _
              field_simp [hN_pos.ne']
    linarith [norm_sub_le_norm_sub_add_norm_sub (avgVec (x t)) (avgVec (x (t - σ t i)))
      (x (t - σ t i) i)]
  -- Sum `ρ ^ ((t - σ t i) / M) * networkDiam (x 0)` over `t ∈ Finset.range T`.
  have hsum_rho_diam (i : V) :
      ∑ t ∈ Finset.range T, ρ ^ ((t - σ t i) / M) * networkDiam (x 0) ≤
        ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) := by
    by_cases hM : M = 0
    · have hcard1 : Fintype.card V = 1 := by
        have hB : 0 < B := hConn.1
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        have hmul0 : (Fintype.card V - 1) * B = 0 := hM
        have hsub0 : Fintype.card V - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_right hB.ne'
        omega
      have h0 : networkDiam (x 0) = 0 := by
        apply le_antisymm _ (networkDiam_nonneg _)
        apply sup'_le; rintro ⟨a, b⟩ _
        simp [Fintype.card_le_one_iff.mp hcard1.le a b]
      simp [h0]
    · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
      have hpart : ∑ t ∈ Finset.range T, ρ ^ ((t - σ t i) / M) ≤
          (D : ℝ) + ∑ u ∈ Finset.range T, ρ ^ (u / M) := by
        have hsub : ∑ t ∈ Finset.range T, ρ ^ ((t - σ t i) / M) ≤
            (∑ t ∈ Finset.range (min D T), (1 : ℝ)) +
              ∑ t ∈ Finset.Ico (min D T) T, ρ ^ ((t - D) / M) := by
          have hsplit := (Finset.sum_range_add_sum_Ico
            (fun t ↦ ρ ^ ((t - σ t i) / M)) (min_le_right D T)).symm
          rw [hsplit]
          refine add_le_add
            (sum_le_sum fun t _ ↦ pow_le_one₀ hρ_nn hρ_lt.le)
            (sum_le_sum fun t _ ↦ pow_le_pow_of_le_one hρ_nn hρ_lt.le
              (Nat.div_le_div_right (by have := hσ t i; omega)))
        have h1 : ∑ _t ∈ Finset.range (min D T), (1 : ℝ) ≤ D := by
          simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast min_le_left D T
        have h2 : ∑ t ∈ Finset.Ico (min D T) T, ρ ^ ((t - D) / M) ≤
            ∑ u ∈ Finset.range T, ρ ^ (u / M) := by
          by_cases hDT : D ≤ T
          · rw [min_eq_left hDT]
            have hshift : ∑ t ∈ Finset.Ico D T, ρ ^ ((t - D) / M) =
                ∑ u ∈ Finset.range (T - D), ρ ^ (u / M) := by
              refine Finset.sum_bij (fun t _ ↦ t - D) ?_ ?_ ?_ ?_
              · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
              · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Ico] at ht₁ ht₂; omega
              · intro u hu; rw [Finset.mem_range] at hu
                exact ⟨u + D, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hshift]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.sub_le T D)) fun _ _ _ ↦ pow_nonneg hρ_nn _
          · rw [min_eq_right (le_of_not_ge hDT), Finset.Ico_self, Finset.sum_empty]
            exact sum_nonneg fun _ _ ↦ pow_nonneg hρ_nn _
        linarith
      have hgeom : ∑ u ∈ Finset.range T, ρ ^ (u / M) ≤ (M : ℝ) / (1 - ρ) := by
        have hsub : ∑ u ∈ Finset.range T, ρ ^ (u / M) ≤
            ∑ k ∈ Finset.range (T / M + 1), (M : ℝ) * ρ ^ k := by
          have hmem : ∀ u ∈ Finset.range T, u / M ∈ Finset.range (T / M + 1) := fun u hu ↦
            Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hu).le))
          rw [← Finset.sum_fiberwise_of_maps_to hmem]
          refine sum_le_sum fun k _ ↦ ?_
          have hcard_f : ((Finset.range T).filter (fun u ↦ u / M = k)).card ≤ M := by
            have hsub_ico : (Finset.range T).filter (fun u ↦ u / M = k) ⊆
                Finset.Ico (k * M) ((k + 1) * M) := fun u hu ↦ by
              have heq := (mem_filter.mp hu).2
              have hmul : (k + 1) * M = k * M + M := by ring
              rw [Finset.mem_Ico]
              exact ⟨by have := Nat.div_mul_le_self u M; rw [heq] at this; exact this,
                by rw [hmul]
                   have := Nat.lt_div_mul_add hM_pos (a := u); rw [heq] at this; exact this⟩
            calc
              ((Finset.range T).filter (fun u ↦ u / M = k)).card
                ≤ (Finset.Ico (k * M) ((k + 1) * M)).card := card_le_card hsub_ico
              _ = M := by simp [Nat.card_Ico]; ring_nf; omega
          calc
            ∑ u ∈ (Finset.range T).filter (fun u ↦ u / M = k), ρ ^ (u / M)
              = ∑ _u ∈ (Finset.range T).filter (fun u ↦ u / M = k), ρ ^ k :=
                  sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2]
            _ = (((Finset.range T).filter (fun u ↦ u / M = k)).card : ℝ) * ρ ^ k := by
                  rw [sum_const, nsmul_eq_mul]
            _ ≤ (M : ℝ) * ρ ^ k := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hcard_f) (pow_nonneg hρ_nn k)
        have hfin_geom : ∑ k ∈ Finset.range (T / M + 1), ρ ^ k ≤ 1 / (1 - ρ) := by
          rw [geom_sum_eq hρ_lt.ne]
          rw [show (ρ ^ (T / M + 1) - 1) / (ρ - 1) = (1 - ρ ^ (T / M + 1)) / (1 - ρ) by
            field_simp [sub_ne_zero.mpr hρ_lt.ne, sub_ne_zero.mpr hρ_lt.ne']; ring]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg hρ_nn (T / M + 1)]) h1subρ_pos.le
        calc
          ∑ u ∈ Finset.range T, ρ ^ (u / M)
            ≤ (M : ℝ) * ∑ k ∈ Finset.range (T / M + 1), ρ ^ k := by rwa [← mul_sum] at hsub
          _ ≤ (M : ℝ) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hfin_geom (Nat.cast_nonneg M)
          _ = (M : ℝ) / (1 - ρ) := by ring
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (networkDiam_nonneg (x 0))
  -- Convexity (Jensen) for `F`:
  have hjensen (i : V) : f i xbarAvg ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f i (avgVec (x t)) := by
    have hsum := sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hconv i xbarAvg (avgVec (x t))
    simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← inner_sum] at hsum
    have hzero : ∑ t ∈ Finset.range T, (avgVec (x t) - xbarAvg) = 0 := by
      rw [sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ T]
      dsimp [xbarAvg]
      rw [smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul, sub_self]
    rw [hzero, inner_zero_right, add_zero] at hsum
    rw [← div_eq_inv_mul, le_div_iff₀ hT_pos, mul_comm]; exact hsum
  have hF_jensen : F xbarAvg - F xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (avgVec (x t)) - F xStar) := by
    have h1 : F xbarAvg ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F (avgVec (x t)) := by
      calc
        ∑ i : V, f i xbarAvg ≤ ∑ i : V, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f i (avgVec (x t)) :=
            sum_le_sum fun i _ ↦ hjensen i
        _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : V, f i (avgVec (x t)) := by
            rw [← mul_sum, Finset.sum_comm]
    have h2 : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, F xStar = F xStar := by
      rw [sum_const, card_range, nsmul_eq_mul]; field_simp [hT_pos.ne']
    rw [sum_sub_distrib, mul_sub, h2]; linarith
  -- Combine telescoping sum, diameter bound, and Jensen.
  have hsum_err : ∑ t ∈ Finset.range T, ∑ i : V, ‖avgVec (x t) - x (t - σ t i) i‖ ≤
      N * (T : ℝ) * (D : ℝ) * α * G +
        N * ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) +
        N * (T : ℝ) * (4 * (M : ℝ) / (1 - ρ)) * α * G := by
    rw [Finset.sum_comm]
    calc
      ∑ i : V, ∑ t ∈ Finset.range T, ‖avgVec (x t) - x (t - σ t i) i‖
        ≤ ∑ i : V, ∑ t ∈ Finset.range T,
            ((D : ℝ) * α * G + (ρ ^ ((t - σ t i) / M) * networkDiam (x 0) +
              (4 * (M : ℝ) / (1 - ρ)) * α * G)) :=
            sum_le_sum fun i _ ↦ sum_le_sum fun t _ ↦
              (hdel_err t i).trans (add_le_add le_rfl (hdiam_all _))
      _ ≤ ∑ _i : V, ((T : ℝ) * (D : ℝ) * α * G +
            ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) +
            (T : ℝ) * (4 * (M : ℝ) / (1 - ρ)) * α * G) := by
            refine sum_le_sum fun i _ ↦ ?_
            simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
            linarith [hsum_rho_diam i]
      _ = N * (T : ℝ) * (D : ℝ) * α * G +
            N * ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) +
            N * (T : ℝ) * (4 * (M : ℝ) / (1 - ρ)) * α * G := by
            rw [sum_const, card_univ, nsmul_eq_mul]; change N * _ = _; ring
  have htel' := htel.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_err (by positivity))) le_rfl)
  have hdiv_coef : 0 < 2 * α * T / N := by positivity
  have hbound_sum : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (avgVec (x t)) - F xStar) ≤
      N * ‖avgVec (x 0) - xStar‖ ^ 2 / (2 * α * T) +
        (2 * N * G / T) * ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) +
        N * (2 * (D : ℝ) + 8 * M / (1 - ρ) + 1 / 2) * α * G ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left htel' (inv_nonneg.mpr hdiv_coef.le)
    have hL : (2 * α * T / N)⁻¹ * (2 * α / N * ∑ t ∈ Finset.range T,
        (F (avgVec (x t)) - F xStar)) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (avgVec (x t)) - F xStar) := by
      field_simp [hα_pos.ne', hT_pos.ne', hN_pos.ne']
    have hR : (2 * α * T / N)⁻¹ * (‖avgVec (x 0) - xStar‖ ^ 2 +
        4 * α * G / N * (N * (T : ℝ) * (D : ℝ) * α * G +
          N * ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) +
          N * (T : ℝ) * (4 * (M : ℝ) / (1 - ρ)) * α * G) +
        (T : ℝ) * α ^ 2 * G ^ 2) =
        N * ‖avgVec (x 0) - xStar‖ ^ 2 / (2 * α * T) +
          (2 * N * G / T) * ((D : ℝ) + M / (1 - ρ)) * networkDiam (x 0) +
          N * (2 * (D : ℝ) + 8 * M / (1 - ρ) + 1 / 2) * α * G ^ 2 := by
      field_simp [hα_pos.ne', hT_pos.ne', hN_pos.ne', h1subρ_pos.ne']; ring
    linarith
  exact hF_jensen.trans hbound_sum

end PerturbedAsyncAndOpt

end OptimizationDynamics.Convergence.Distributed
