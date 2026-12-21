/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.CommunicationGraph
public import OptimizationDynamics.Distributed.TimeVaryingGraph
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Unbounded and eventual infinite-horizon joint connectivity

This module completes Section `21.04` (joint connectivity conditions) by extending uniform
`B`-joint strong connectivity (`TimeVaryingGraph.lean`, `TimeVaryingConsensus.lean`) to:

* **Non-uniform growing-block joint connectivity** (`transitionMatrix_pos_of_eventual_blocks`,
  `eventual_block_banach_consensus`): possibly growing block durations `B_k = t (k + 1) - t k` and
  decaying per-block edge/self-loop floors `η_k > 0` whose `(Fintype.card V - 1)`-superblock
  entry floors `δ_k` satisfy `¬ Summable (fun k ↦ (|V| : ℝ) * δ_k)`. Using Hahn–Banach and
  convex-hull invariance, trajectories converge to a common consensus limit on every complete real
  normed (Banach) space `E` (and to `avgVec x₀` when doubly stochastic).
* **Moreau / Blondel–Hendrickx–Olshevsky–Tsitsiklis unbounded eventual connectivity**
  (`moreau_unbounded_eventual_consensus`, `unbounded_joint_connectivity_hilbert_consensus`): with
  **zero** uniform `B`-boundedness and **zero** summability assumptions, doubly stochastic
  graph-respecting matrices with uniform positive self-loops and active edges `η > 0` drive
  consensus energy to `0` and all agent states to `avgVec x₀` on every real inner product space
  `H`, whenever every infinite tail `[s, ∞)` is weakly (in particular, strongly) connected.
-/

@[expose] public section

open Finset Matrix Filter
open scoped BigOperators InnerProductSpace Topology

namespace OptimizationDynamics.Convergence.Distributed

open OptimizationDynamics.Distributed

section NormedMixing

variable {V : Type*} [Fintype V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-varying matrix mixing trajectory on an arbitrary real normed space `E`:
`x 0 = x₀`, `x (t + 1) = ∑ j, W t i j • x t j`. Defined via `Nat.rec` so no `.eq_def` is emitted. -/
def tvMixTrajectory (W : ℕ → Matrix V V ℝ) (x₀ : V → E) : ℕ → V → E :=
  Nat.rec x₀ (fun t ih i ↦ ∑ j : V, W t i j • ih j)

@[folklore, nolint taxonomy]
theorem tvMixTrajectory_zero (W : ℕ → Matrix V V ℝ) (x₀ : V → E) :
    tvMixTrajectory W x₀ 0 = x₀ := rfl

@[folklore, nolint taxonomy]
theorem tvMixTrajectory_succ (W : ℕ → Matrix V V ℝ) (x₀ : V → E) (t : ℕ) (i : V) :
    tvMixTrajectory W x₀ (t + 1) i = ∑ j : V, W t i j • tvMixTrajectory W x₀ t j := rfl

@[folklore, nolint taxonomy]
theorem tvMixTrajectory_add [DecidableEq V] (W : ℕ → Matrix V V ℝ) (x₀ : V → E) (s n : ℕ)
    (i : V) :
    tvMixTrajectory W x₀ (s + n) i =
      ∑ j : V, transitionMatrix W s n i j • tvMixTrajectory W x₀ s j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [← Nat.add_assoc, tvMixTrajectory_succ]
    simp_rw [ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_smul, transitionMatrix_succ, Matrix.mul_apply]

/-- Pairwise norm diameter `max_{i, j} ‖x i - x j‖` across a finite network of agents in `E`. -/
noncomputable def networkDiam [Nonempty V] (x : V → E) : ℝ :=
  univ.sup' univ_nonempty fun p : V × V ↦ ‖x p.1 - x p.2‖

omit [NormedSpace ℝ E] in
@[folklore, nolint taxonomy]
theorem norm_sub_le_networkDiam [Nonempty V] (x : V → E) (i j : V) :
    ‖x i - x j‖ ≤ networkDiam x :=
  le_sup' (fun p : V × V ↦ ‖x p.1 - x p.2‖) (mem_univ (i, j))

omit [NormedSpace ℝ E] in
@[folklore, nolint taxonomy]
theorem networkDiam_nonneg [Nonempty V] (x : V → E) : 0 ≤ networkDiam x := by
  let i₀ : V := Classical.arbitrary V
  simpa using norm_sub_le_networkDiam x i₀ i₀

/-- Dobrushin diameter contraction on an arbitrary real normed space `E`: for any row-stochastic
matrix `A` with uniform entry floor `δ ≤ A i j`, mixing shrinks `networkDiam` by `1 - |V| * δ`. -/
@[folklore, nolint taxonomy]
theorem networkDiam_mix_le [Nonempty V] {A : Matrix V V ℝ} {δ : ℝ}
    (hRow : IsRowStochastic A) (hδ : ∀ i j, δ ≤ A i j) (x : V → E) :
    networkDiam (fun i ↦ ∑ j : V, A i j • x j) ≤
      (1 - (Fintype.card V : ℝ) * δ) * networkDiam x := by
  have hc_nn : 0 ≤ 1 - (Fintype.card V : ℝ) * δ :=
    sub_nonneg.mpr (card_mul_le_one_of_isRowStochastic hRow hδ)
  apply sup'_le
  rintro ⟨i, j⟩ _
  let c : ℝ := 1 - (Fintype.card V : ℝ) * δ
  let ri : V → ℝ := fun k ↦ A i k - δ
  let rj : V → ℝ := fun l ↦ A j l - δ
  have hri_nn : ∀ k, 0 ≤ ri k := fun k ↦ sub_nonneg.mpr (hδ i k)
  have hrj_nn : ∀ l, 0 ≤ rj l := fun l ↦ sub_nonneg.mpr (hδ j l)
  have hri_sum : ∑ k : V, ri k = c := by
    simp only [ri, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hRow.2 i, c]
  have hrj_sum : ∑ l : V, rj l = c := by
    simp only [rj, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hRow.2 j, c]
  have hdiff : (∑ k : V, A i k • x k) - (∑ l : V, A j l • x l) =
      (∑ k : V, ri k • x k) - (∑ l : V, rj l • x l) := by
    have h1 : ∑ k : V, A i k • x k = (∑ k : V, ri k • x k) + ∑ k : V, δ • x k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by dsimp [ri]; rw [← add_smul, sub_add_cancel]
    have h2 : ∑ l : V, A j l • x l = (∑ l : V, rj l • x l) + ∑ l : V, δ • x l := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by dsimp [rj]; rw [← add_smul, sub_add_cancel]
    rw [h1, h2, add_sub_add_right_eq_sub]
  change ‖(∑ k : V, A i k • x k) - (∑ l : V, A j l • x l)‖ ≤ c * networkDiam x
  rw [hdiff]
  by_cases hc0 : c = 0
  · have hri0 : ∀ k, ri k = 0 := fun k ↦ by
      have h := (sum_eq_zero_iff_of_nonneg fun a _ ↦ hri_nn a).mp (hri_sum.trans hc0) k (mem_univ k)
      exact h
    have hrj0 : ∀ l, rj l = 0 := fun l ↦ by
      have h := (sum_eq_zero_iff_of_nonneg fun a _ ↦ hrj_nn a).mp (hrj_sum.trans hc0) l (mem_univ l)
      exact h
    simp [hri0, hrj0, hc0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have hrep : (∑ k : V, ri k • x k) - (∑ l : V, rj l • x l) =
        c⁻¹ • ∑ k : V, ∑ l : V, (ri k * rj l) • (x k - x l) := by
      have hs : ∑ k : V, ∑ l : V, (ri k * rj l) • (x k - x l) =
          c • (∑ k : V, ri k • x k) - c • (∑ l : V, rj l • x l) := by
        simp_rw [smul_sub, sum_sub_distrib]
        congr 1
        · calc
            ∑ k : V, ∑ l : V, (ri k * rj l) • x k
              = ∑ k : V, ((∑ l : V, rj l) * ri k) • x k := by
                  refine sum_congr rfl fun k _ ↦ ?_
                  rw [← sum_smul, ← mul_sum, mul_comm]
            _ = c • ∑ k : V, ri k • x k := by
                  simp_rw [hrj_sum, Finset.smul_sum, smul_smul]
        · rw [Finset.sum_comm]
          calc
            ∑ l : V, ∑ k : V, (ri k * rj l) • x l
              = ∑ l : V, ((∑ k : V, ri k) * rj l) • x l := by
                  refine sum_congr rfl fun l _ ↦ ?_
                  rw [← sum_smul, ← sum_mul]
            _ = c • ∑ l : V, rj l • x l := by
                  simp_rw [hri_sum, Finset.smul_sum, smul_smul]
      rw [hs, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, one_smul]
    rw [hrep, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    calc
      c⁻¹ * ‖∑ k : V, ∑ l : V, (ri k * rj l) • (x k - x l)‖
        ≤ c⁻¹ * ∑ k : V, ∑ l : V, ‖(ri k * rj l) • (x k - x l)‖ :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ norm_sum_le _ _))
              (inv_nonneg.mpr hc_pos.le)
      _ ≤ c⁻¹ * ∑ k : V, ∑ l : V, (ri k * rj l) * networkDiam x := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ ?_)
              (inv_nonneg.mpr hc_pos.le)
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hri_nn k) (hrj_nn l))]
            exact mul_le_mul_of_nonneg_left (norm_sub_le_networkDiam x k l)
              (mul_nonneg (hri_nn k) (hrj_nn l))
      _ = c⁻¹ * ((∑ k : V, ri k) * (∑ l : V, rj l) * networkDiam x) := by
            congr 1
            rw [mul_assoc]
            calc
              ∑ k : V, ∑ l : V, ri k * rj l * networkDiam x
                = ∑ k : V, ri k * ((∑ l : V, rj l) * networkDiam x) :=
                    sum_congr rfl fun k _ ↦ by
                      rw [← sum_mul, ← mul_sum, mul_assoc]
              _ = (∑ k : V, ri k) * ((∑ l : V, rj l) * networkDiam x) := (sum_mul ..).symm
      _ = c * networkDiam x := by
            rw [hri_sum, hrj_sum]
            field_simp [hc0]

/-- Row-stochastic mixing never increases the distance from any fixed reference vector `y : E`. -/
@[folklore, nolint taxonomy]
theorem norm_mix_sub_le {A : Matrix V V ℝ} (hRow : IsRowStochastic A) (x : V → E) (y : E) (i : V) :
    ‖(∑ j : V, A i j • x j) - y‖ ≤ ∑ j : V, A i j * ‖x j - y‖ := by
  have hrep : (∑ j : V, A i j • x j) - y = ∑ j : V, A i j • (x j - y) := by
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hRow.2 i, one_smul]
  rw [hrep]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hRow.1 i j)]

/-- Row-stochastic mixing keeps all future states within `networkDiam` of every current state. -/
@[folklore, nolint taxonomy]
theorem norm_tvMixTrajectory_sub_le [Nonempty V] {W : ℕ → Matrix V V ℝ}
    (hRow : ∀ t, IsRowStochastic (W t)) (x₀ : V → E) {s t : ℕ} (hst : s ≤ t) (i j : V) :
    ‖tvMixTrajectory W x₀ t i - tvMixTrajectory W x₀ s j‖ ≤
      networkDiam (tvMixTrajectory W x₀ s) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [tvMixTrajectory_add]
  have hR := transitionMatrix_isRowStochastic hRow s n
  calc
    ‖(∑ k : V, transitionMatrix W s n i k • tvMixTrajectory W x₀ s k) -
        tvMixTrajectory W x₀ s j‖
      ≤ ∑ k : V, transitionMatrix W s n i k *
          ‖tvMixTrajectory W x₀ s k - tvMixTrajectory W x₀ s j‖ :=
          norm_mix_sub_le hR (tvMixTrajectory W x₀ s) (tvMixTrajectory W x₀ s j) i
    _ ≤ ∑ k : V, transitionMatrix W s n i k * networkDiam (tvMixTrajectory W x₀ s) :=
          sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (norm_sub_le_networkDiam _ k j) (hR.1 i k)
    _ = networkDiam (tvMixTrajectory W x₀ s) := by
          rw [← sum_mul, hR.2 i, one_mul]

/-- The network diameter of row-stochastic time-varying mixing is antitone in time. -/
@[folklore, nolint taxonomy]
theorem networkDiam_tvMixTrajectory_antitone [Nonempty V] {W : ℕ → Matrix V V ℝ}
    (hRow : ∀ t, IsRowStochastic (W t)) (x₀ : V → E) :
    Antitone (fun t ↦ networkDiam (tvMixTrajectory W x₀ t)) := by
  classical
  intro s t hst
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hst
  dsimp only
  rw [show tvMixTrajectory W x₀ (s + n) =
      fun i ↦ ∑ j : V, transitionMatrix W s n i j • tvMixTrajectory W x₀ s j from
    funext fun i ↦ tvMixTrajectory_add W x₀ s n i]
  have h := networkDiam_mix_le (transitionMatrix_isRowStochastic hRow s n)
    (fun i j ↦ transitionMatrix_nonneg (fun r a b ↦ (hRow r).1 a b) s n i j)
    (tvMixTrajectory W x₀ s)
  simpa using h

/-- For a nonnegative sequence `a k ∈ [0, 1]` with `¬ Summable a`, the partial products
`∏ k ∈ range N, (1 - a k)` converge to `0`. -/
@[folklore, nolint taxonomy]
theorem tendsto_prod_one_sub_zero_of_not_summable {a : ℕ → ℝ}
    (hnn : ∀ k, 0 ≤ a k) (hle1 : ∀ k, a k ≤ 1) (hnot : ¬ Summable a) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - a k)) atTop (nhds 0) := by
  by_cases hge : ∃ k, 1 ≤ a k
  · obtain ⟨k₀, hk₀⟩ := hge
    have hzero : ∀ N, k₀ < N → ∏ k ∈ Finset.range N, (1 - a k) = 0 := fun N hN ↦
      Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by linarith [hle1 k₀])
    exact tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ hzero N (by omega)
  · push Not at hge
    have hprod_nn : ∀ N, 0 ≤ ∏ k ∈ Finset.range N, (1 - a k) := fun N ↦
      Finset.prod_nonneg fun k _ ↦ by linarith [hge k]
    have hprod_le : ∀ N, ∏ k ∈ Finset.range N, (1 - a k) ≤
        Real.exp (-∑ k ∈ Finset.range N, a k) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
        exact mul_le_mul ih (by linarith [Real.add_one_le_exp (-a N)])
          (by linarith [hge N]) (Real.exp_pos _).le
    have htend_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg hnn |>.mp hnot
    have htend_exp : Tendsto (fun N ↦ Real.exp (-∑ k ∈ Finset.range N, a k)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend_sum)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_exp hprod_nn hprod_le

end NormedMixing

section EventualBlocks

variable {V : Type*} [Fintype V]

/-- Single-window edge/self-loop floor predicate over `[s, s + B)`. -/
def HasWindowPositiveEdges (W : ℕ → Matrix V V ℝ) (Adj : ℕ → V → V → Prop)
    (s B : ℕ) (η : ℝ) : Prop :=
  0 < η ∧ (∀ t ∈ Finset.Ico s (s + B), ∀ i j, 0 ≤ W t i j) ∧
    (∀ t ∈ Finset.Ico s (s + B), ∀ i, η ≤ W t i i) ∧
    (∀ t ∈ Finset.Ico s (s + B), ∀ j i, Adj t j i → η ≤ W t i j)

private theorem transitionMatrix_window_diag_ge [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {s B : ℕ} {η : ℝ}
    (hW : HasWindowPositiveEdges W Adj s B η) (i : V) :
    η ^ B ≤ transitionMatrix W s B i i := by
  have haux : ∀ n ≤ B, η ^ n ≤ transitionMatrix W s n i i := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [transitionMatrix_succ, mul_apply, pow_succ']
      have hmem : s + n ∈ Finset.Ico s (s + B) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hdiag : η * η ^ n ≤ W (s + n) i i * transitionMatrix W s n i i :=
        mul_le_mul (hW.2.2.1 (s + n) hmem i) (ih (by omega)) (pow_nonneg hW.1.le n)
          (le_trans hW.1.le (hW.2.2.1 (s + n) hmem i))
      have hnn : ∀ r < n, ∀ a b, 0 ≤ W (s + r) a b := fun r hr a b ↦
        hW.2.1 (s + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) a b
      have htm_nn : ∀ m ≤ n, ∀ a b, 0 ≤ transitionMatrix W s m a b := by
        intro m hm
        induction m with
        | zero => intro a b; by_cases h : a = b <;> simp [h]
        | succ m ihm =>
          intro a b; simp only [transitionMatrix_succ, mul_apply]
          exact sum_nonneg fun k _ ↦ mul_nonneg (hnn m (by omega) a k) (ihm (by omega) k b)
      exact hdiag.trans (Finset.single_le_sum (fun k _ ↦
        mul_nonneg (hW.2.1 (s + n) hmem i k) (htm_nn n le_rfl k i)) (mem_univ i))
  exact haux B le_rfl

private theorem transitionMatrix_window_nonneg [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    {s B : ℕ} (hnn : ∀ t ∈ Finset.Ico s (s + B), ∀ i j, 0 ≤ W t i j)
    {s' n : ℕ} (hs' : s ≤ s') (hsn : s' + n ≤ s + B) (i j : V) :
    0 ≤ transitionMatrix W s' n i j := by
  induction n generalizing i j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ n ih =>
    simp only [transitionMatrix_succ, mul_apply]
    have hmem : s' + n ∈ Finset.Ico s (s + B) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact sum_nonneg fun k _ ↦ mul_nonneg (hnn (s' + n) hmem i k) (ih (by omega) k j)

private theorem transitionMatrix_window_edge_ge [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {s B : ℕ} {η : ℝ}
    (hW : HasWindowPositiveEdges W Adj s B η) {j i : V}
    (hEdge : UnionAdj Adj s B j i) :
    η ^ B ≤ transitionMatrix W s B i j := by
  obtain ⟨k, hk, hadj⟩ := hEdge
  have hk' := Finset.mem_Ico.mp hk
  let m := k - s
  let r := B - (m + 1)
  have hB : B = m + 1 + r := by omega
  have hk_eq : s + m = k := by omega
  have hW_left : HasWindowPositiveEdges W Adj s m η :=
    ⟨hW.1, fun t ht ↦ hW.2.1 t (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, by
        have := (Finset.mem_Ico.mp ht).2; omega⟩),
      fun t ht ↦ hW.2.2.1 t (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, by
        have := (Finset.mem_Ico.mp ht).2; omega⟩),
      fun t ht ↦ hW.2.2.2 t (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, by
        have := (Finset.mem_Ico.mp ht).2; omega⟩)⟩
  have hW_right : HasWindowPositiveEdges W Adj (s + (m + 1)) r η :=
    ⟨hW.1, fun t ht ↦ hW.2.1 t (Finset.mem_Ico.mpr ⟨by
        have := (Finset.mem_Ico.mp ht).1; omega, by
        have := (Finset.mem_Ico.mp ht).2; omega⟩),
      fun t ht ↦ hW.2.2.1 t (Finset.mem_Ico.mpr ⟨by
        have := (Finset.mem_Ico.mp ht).1; omega, by
        have := (Finset.mem_Ico.mp ht).2; omega⟩),
      fun t ht ↦ hW.2.2.2 t (Finset.mem_Ico.mpr ⟨by
        have := (Finset.mem_Ico.mp ht).1; omega, by
        have := (Finset.mem_Ico.mp ht).2; omega⟩)⟩
  rw [hB, transitionMatrix_add, transitionMatrix_succ, mul_apply, pow_add, pow_add, pow_one]
  have h1 : η ^ r ≤ transitionMatrix W (s + (m + 1)) r i i :=
    transitionMatrix_window_diag_ge hW_right i
  have h2 : η ≤ W (s + m) i j := by rw [hk_eq]; exact hW.2.2.2 k hk j i hadj
  have h3 : η ^ m ≤ transitionMatrix W s m j j := transitionMatrix_window_diag_ge hW_left j
  have hmid : η * η ^ m ≤ (W (s + m) * transitionMatrix W s m) i j := by
    rw [mul_apply]
    refine le_trans (mul_le_mul h2 h3 (pow_nonneg hW.1.le m) (le_trans hW.1.le h2)) ?_
    exact Finset.single_le_sum (fun l _ ↦ mul_nonneg (hW.2.1 (s + m) (hk_eq ▸ hk) i l)
      (transitionMatrix_window_nonneg hW.2.1 le_rfl (by omega) l j)) (mem_univ j)
  have hleft : η ^ m * η * η ^ r ≤
      transitionMatrix W (s + (m + 1)) r i i * (W (s + m) * transitionMatrix W s m) i j := by
    calc
      η ^ m * η * η ^ r = η ^ r * (η * η ^ m) := by ring
      _ ≤ transitionMatrix W (s + (m + 1)) r i i * (W (s + m) * transitionMatrix W s m) i j :=
          mul_le_mul h1 hmid (mul_nonneg hW.1.le (pow_nonneg hW.1.le m))
            (transitionMatrix_window_nonneg hW.2.1 (by omega) (by omega) i i)
  have hterm_nn : ∀ l, 0 ≤ (W (s + m) * transitionMatrix W s m) l j := fun l ↦ by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun p _ ↦ mul_nonneg (hW.2.1 (s + m) (hk_eq ▸ hk) l p)
      (transitionMatrix_window_nonneg hW.2.1 le_rfl (by omega) p j)
  refine hleft.trans ?_
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (fun l _ ↦
    mul_nonneg (transitionMatrix_window_nonneg hW.2.1 (by omega) (by omega) i l) (hterm_nn l))
    (mem_univ i)

/-- **Non-uniform growing-block joint connectivity positivity (`[blondel2005]`).** Suppose
`t : ℕ → ℕ` is a monotone sequence of block boundaries such that each (possibly growing) window
`[t k, t (k + 1))` is strongly connected and has positive self-loop/edge floor `η k > 0`. Then for
every start block `s`, every entry of the `(|V| - 1)`-superblock transition matrix is at least
`∏ j ∈ Finset.range (|V| - 1), η (s + j) ^ (t (s + j + 1) - t (s + j))`. This differs from
Theorem 1 in `[blondel2005]` by quantifying the exact entrywise lower bound across arbitrary
non-uniform block durations and per-block edge floors. -/
@[main_result, cite blondel2005 "Theorem 1, consensus over time-varying multi-agent networks"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Entrywise floor ∏ η_r^(B_r) over (|V|−1) blocks")]
theorem transitionMatrix_pos_of_eventual_blocks [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {t : ℕ → ℕ} {η : ℕ → ℝ}
    (ht_mono : Monotone t)
    (hConn : ∀ k, IsStronglyConnected (UnionAdj Adj (t k) (t (k + 1) - t k)))
    (hW : ∀ k, HasWindowPositiveEdges W Adj (t k) (t (k + 1) - t k) (η k))
    (s : ℕ) (i j : V) :
    (∏ r ∈ Finset.range (Fintype.card V - 1), η (s + r) ^ (t (s + r + 1) - t (s + r))) ≤
      transitionMatrix W (t s) (t (s + (Fintype.card V - 1)) - t s) i j := by
  classical
  let φ : ℕ → ℝ := fun k ↦
    ∏ r ∈ Finset.range k, η (s + r) ^ (t (s + r + 1) - t (s + r))
  have hφ_nn : ∀ k, 0 ≤ φ k := fun k ↦
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (hW (s + r)).1.le _
  have hnn_blk : ∀ k a b,
      0 ≤ transitionMatrix W (t s) (t (s + k) - t s) a b := fun k a b ↦ by
    induction k generalizing a b with
    | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      have hlen : t (s + (k + 1)) - t s =
          (t (s + k) - t s) + (t (s + k + 1) - t (s + k)) := by
        have h0 : t s ≤ t (s + k) := ht_mono (Nat.le_add_right s k)
        have h1 : t (s + k) ≤ t (s + k + 1) := ht_mono (Nat.le_succ (s + k))
        have h3 : s + (k + 1) = s + k + 1 := by omega
        rw [h3]; omega
      have hstart : t s + (t (s + k) - t s) = t (s + k) :=
        Nat.add_sub_of_le (ht_mono (Nat.le_add_right s k))
      rw [hlen, transitionMatrix_add, hstart, mul_apply]
      exact sum_nonneg fun l _ ↦ mul_nonneg
        (transitionMatrix_window_nonneg (hW (s + k)).2.1 le_rfl le_rfl a l) (ih l b)
  let R : ℕ → Finset V := fun k ↦
    Finset.univ.filter fun v ↦
      φ k ≤ transitionMatrix W (t s) (t (s + k) - t s) v j
  have hstep_split (k : ℕ) :
      t (s + (k + 1)) - t s = (t (s + k) - t s) + (t (s + k + 1) - t (s + k)) ∧
      t s + (t (s + k) - t s) = t (s + k) := by
    have h0 : t s ≤ t (s + k) := ht_mono (Nat.le_add_right s k)
    have h1 : t (s + k) ≤ t (s + k + 1) := ht_mono (Nat.le_succ (s + k))
    have h3 : s + (k + 1) = s + k + 1 := by omega
    exact ⟨by rw [h3]; omega, Nat.add_sub_of_le h0⟩
  have hR_step : ∀ k, R k ⊆ R (k + 1) := by
    intro k v hv
    rw [mem_filter] at hv ⊢
    refine ⟨mem_univ v, ?_⟩
    obtain ⟨hlen, hstart⟩ := hstep_split k
    rw [hlen, transitionMatrix_add, hstart, mul_apply]
    have hφ_succ : φ (k + 1) = φ k * η (s + k) ^ (t (s + k + 1) - t (s + k)) :=
      Finset.prod_range_succ _ k
    rw [hφ_succ]
    have hdiag := transitionMatrix_window_diag_ge (hW (s + k)) v
    have hmul : φ k * η (s + k) ^ (t (s + k + 1) - t (s + k)) ≤
        transitionMatrix W (t (s + k)) (t (s + k + 1) - t (s + k)) v v *
          transitionMatrix W (t s) (t (s + k) - t s) v j := by
      rw [mul_comm (φ k)]
      exact mul_le_mul hdiag hv.2 (hφ_nn k)
        (transitionMatrix_window_nonneg (hW (s + k)).2.1 le_rfl le_rfl v v)
    exact hmul.trans (Finset.single_le_sum (fun l _ ↦
      mul_nonneg (transitionMatrix_window_nonneg (hW (s + k)).2.1 le_rfl le_rfl v l)
        (hnn_blk k l j)) (mem_univ v))
  have hj_mem : ∀ k, j ∈ R k := by
    intro k
    induction k with
    | zero => exact mem_filter.mpr ⟨mem_univ j, by simp [φ]⟩
    | succ k ih => exact hR_step k ih
  have hR_grow : ∀ k, R k ≠ univ → (R k).card + 1 ≤ (R (k + 1)).card := by
    intro k hne
    have hex_out : ∃ v0, v0 ∉ R k := by
      by_contra h; push Not at h; exact hne (eq_univ_iff_forall.mpr h)
    obtain ⟨v0, hv0⟩ := hex_out
    have hreach := hConn (s + k) j v0
    have hex_edge : ∃ u' ∈ R k, ∃ v' ∉ R k,
        UnionAdj Adj (t (s + k)) (t (s + k + 1) - t (s + k)) u' v' := by
      clear hne hR_step
      have hjk := hj_mem k
      induction hreach with
      | refl => exact absurd hjk hv0
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ R k
        · exact ⟨b, hb, c, hv0, hbc⟩
        · exact ih hb
    obtain ⟨u', hu', v', hv', hadj⟩ := hex_edge
    have hv'_new : v' ∈ R (k + 1) := by
      rw [mem_filter] at hu' ⊢
      refine ⟨mem_univ v', ?_⟩
      obtain ⟨hlen, hstart⟩ := hstep_split k
      rw [hlen, transitionMatrix_add, hstart, mul_apply]
      have hφ_succ : φ (k + 1) = φ k * η (s + k) ^ (t (s + k + 1) - t (s + k)) :=
        Finset.prod_range_succ _ k
      rw [hφ_succ]
      have hedge := transitionMatrix_window_edge_ge (hW (s + k)) hadj
      have hmul : φ k * η (s + k) ^ (t (s + k + 1) - t (s + k)) ≤
          transitionMatrix W (t (s + k)) (t (s + k + 1) - t (s + k)) v' u' *
            transitionMatrix W (t s) (t (s + k) - t s) u' j := by
        rw [mul_comm (φ k)]
        exact mul_le_mul hedge hu'.2 (hφ_nn k)
          (transitionMatrix_window_nonneg (hW (s + k)).2.1 le_rfl le_rfl v' u')
      exact hmul.trans (Finset.single_le_sum (fun l _ ↦
        mul_nonneg (transitionMatrix_window_nonneg (hW (s + k)).2.1 le_rfl le_rfl v' l)
          (hnn_blk k l j)) (mem_univ u'))
    have hsub : insert v' (R k) ⊆ R (k + 1) := fun x hx ↦
      (mem_insert.mp hx).elim (fun h ↦ h ▸ hv'_new) (fun h ↦ hR_step k h)
    calc
      (R k).card + 1 = (insert v' (R k)).card := (card_insert_of_notMem hv').symm
      _ ≤ (R (k + 1)).card := card_le_card hsub
  have hcard : ∀ k, min (k + 1) (Fintype.card V) ≤ (R k).card := by
    intro k
    induction k with
    | zero => exact le_trans (min_le_left 1 _) (Finset.card_pos.mpr ⟨j, hj_mem 0⟩)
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
  have hfin : Fintype.card V ≤ (R (Fintype.card V - 1)).card := by
    by_cases hV : Fintype.card V = 0
    · simp [hV]
    · have hk := hcard (Fintype.card V - 1)
      have hmin : min (Fintype.card V - 1 + 1) (Fintype.card V) = Fintype.card V := by omega
      rwa [hmin] at hk
  have huniv : R (Fintype.card V - 1) = univ :=
    Finset.eq_univ_of_card _ (le_antisymm (card_le_univ _) hfin)
  have hi : i ∈ R (Fintype.card V - 1) := by rw [huniv]; exact mem_univ i
  exact (mem_filter.mp hi).2

/-- **Unbounded growing-block Banach-space consensus (`[blondel2005]`).** On any complete real
normed space `E`, suppose row-stochastic matrices `W` have a strictly increasing block partition
`t : ℕ → ℕ` such that each (possibly growing) block `[t k, t (k + 1))` is strongly connected with
edge/self-loop floor `η k > 0`. If the `(|V| - 1)`-superblock entry floors `δ k` satisfy
`¬ Summable (fun k ↦ (|V| : ℝ) * δ k)`, then `networkDiam (tvMixTrajectory W x₀ s) → 0` and all
agent states converge in norm to a common consensus limit `c : E` (without assuming uniform
`B`-boundedness or double stochasticity). This differs from Theorem 1 in `[blondel2005]` by
working over arbitrary complete real normed spaces with explicit divergent-series superblock
floors. -/
@[main_result, cite blondel2005 "Theorem 1, consensus under unbounded time-varying connectivity"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Diameter factor ∏ (1 − |V| δ_k) → 0")]
theorem eventual_block_banach_consensus [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℕ → Matrix V V ℝ} {Adj : ℕ → V → V → Prop} {t : ℕ → ℕ} {η : ℕ → ℝ}
    (hRow : ∀ s, IsRowStochastic (W s))
    (ht_strict : StrictMono t)
    (hConn : ∀ k, IsStronglyConnected (UnionAdj Adj (t k) (t (k + 1) - t k)))
    (hW : ∀ k, HasWindowPositiveEdges W Adj (t k) (t (k + 1) - t k) (η k))
    (hdiv : ¬ Summable fun k : ℕ ↦ (Fintype.card V : ℝ) *
      ∏ r ∈ Finset.range (Fintype.card V - 1),
        η (k * (Fintype.card V - 1) + r) ^
          (t (k * (Fintype.card V - 1) + r + 1) - t (k * (Fintype.card V - 1) + r)))
    (x₀ : V → E) :
    Tendsto (fun s ↦ networkDiam (tvMixTrajectory W x₀ s)) atTop (nhds 0) ∧
      ∃ c : E, ∀ i : V, Tendsto (fun s ↦ tvMixTrajectory W x₀ s i) atTop (nhds c) := by
  classical
  let m := Fintype.card V - 1
  let δ : ℕ → ℝ := fun k ↦
    ∏ r ∈ Finset.range m, η (k * m + r) ^ (t (k * m + r + 1) - t (k * m + r))
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (hW (k * m + r)).1.le _
  have hpos : ∀ k i j, δ k ≤ transitionMatrix W (t (k * m)) (t ((k + 1) * m) - t (k * m)) i j := by
    intro k i j
    have heq : (k + 1) * m = k * m + m := by ring
    rw [heq]
    exact transitionMatrix_pos_of_eventual_blocks ht_strict.monotone hConn hW (k * m) i j
  have hprod_le : ∀ N : ℕ,
      networkDiam (tvMixTrajectory W x₀ (t (N * m))) ≤
        (∏ k ∈ Finset.range N, (1 - (Fintype.card V : ℝ) * δ k)) * networkDiam x₀ := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.zero_mul, Finset.range_zero, Finset.prod_empty, one_mul]
      exact networkDiam_tvMixTrajectory_antitone hRow x₀ (Nat.zero_le (t 0))
    | succ N ih =>
      have hlen : t ((N + 1) * m) = t (N * m) + (t ((N + 1) * m) - t (N * m)) :=
        (Nat.add_sub_of_le (ht_strict.monotone (Nat.mul_le_mul_right m (Nat.le_succ N)))).symm
      have hstep : networkDiam (tvMixTrajectory W x₀ (t ((N + 1) * m))) ≤
          (1 - (Fintype.card V : ℝ) * δ N) * networkDiam (tvMixTrajectory W x₀ (t (N * m))) := by
        rw [hlen, show tvMixTrajectory W x₀ (t (N * m) + (t ((N + 1) * m) - t (N * m))) =
          fun i ↦ ∑ j : V, transitionMatrix W (t (N * m)) (t ((N + 1) * m) - t (N * m)) i j •
            tvMixTrajectory W x₀ (t (N * m)) j from
          funext fun i ↦ tvMixTrajectory_add W x₀ _ _ i]
        exact networkDiam_mix_le (transitionMatrix_isRowStochastic hRow _ _) (hpos N) _
      have hc_nn : 0 ≤ 1 - (Fintype.card V : ℝ) * δ N :=
        sub_nonneg.mpr (card_mul_le_one_of_isRowStochastic
          (transitionMatrix_isRowStochastic hRow _ _) (hpos N))
      rw [Finset.prod_range_succ, mul_comm _ (1 - (Fintype.card V : ℝ) * δ N), mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hc_nn)
  by_cases hcard1 : Fintype.card V = 1
  · let i₀ : V := Classical.arbitrary V
    have huniq : ∀ i : V, i = i₀ := fun i ↦ Fintype.card_le_one_iff.mp hcard1.le i i₀
    have hconst : ∀ s i, tvMixTrajectory W x₀ s i = x₀ i₀ := fun s ↦ by
      induction s with
      | zero => intro i; simp [tvMixTrajectory_zero, huniq i]
      | succ s ih =>
        intro i; rw [tvMixTrajectory_succ]
        have hr := (hRow s).2 i
        calc
          ∑ j : V, W s i j • tvMixTrajectory W x₀ s j
            = ∑ j : V, W s i j • x₀ i₀ := sum_congr rfl fun j _ ↦ by rw [ih j]
          _ = (∑ j : V, W s i j) • x₀ i₀ := (sum_smul ..).symm
          _ = x₀ i₀ := by rw [hr, one_smul]
    have hdiam0 : ∀ s, networkDiam (tvMixTrajectory W x₀ s) = 0 := fun s ↦ by
      apply le_antisymm _ (networkDiam_nonneg _)
      apply sup'_le; rintro ⟨i, j⟩ _; simp [hconst s i, hconst s j]
    exact ⟨tendsto_atTop_of_eventually_const (i₀ := 0) fun s _ ↦ hdiam0 s,
      x₀ i₀, fun i ↦ tendsto_atTop_of_eventually_const (i₀ := 0) fun s _ ↦ hconst s i⟩
  have ha_le1 : ∀ k, (Fintype.card V : ℝ) * δ k ≤ 1 := fun k ↦
    card_mul_le_one_of_isRowStochastic (transitionMatrix_isRowStochastic hRow _ _) (hpos k)
  have ha_nn : ∀ k, 0 ≤ (Fintype.card V : ℝ) * δ k := fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (hδ_nn k)
  have htend_prod : Tendsto (fun N : ℕ ↦
      ∏ k ∈ Finset.range N, (1 - (Fintype.card V : ℝ) * δ k)) atTop (nhds 0) := by
    by_cases hex1 : ∃ k, 1 ≤ (Fintype.card V : ℝ) * δ k
    · obtain ⟨k₀, hk₀⟩ := hex1
      have hzero : ∀ N, k₀ < N → ∏ k ∈ Finset.range N, (1 - (Fintype.card V : ℝ) * δ k) = 0 :=
        fun N hN ↦ Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by linarith [ha_le1 k₀])
      exact tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ hzero N (by omega)
    · push Not at hex1
      have hle_exp : ∀ N, ∏ k ∈ Finset.range N, (1 - (Fintype.card V : ℝ) * δ k) ≤
          Real.exp (-∑ k ∈ Finset.range N, (Fintype.card V : ℝ) * δ k) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
          exact mul_le_mul ih
            (by linarith [Real.add_one_le_exp (-((Fintype.card V : ℝ) * δ N))])
            (by linarith [hex1 N]) (Real.exp_pos _).le
      have hsum_top := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha_nn).mp hdiv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top))
        (fun N ↦ Finset.prod_nonneg fun k _ ↦ by linarith [ha_le1 k]) hle_exp
  have htend_sub : Tendsto (fun N : ℕ ↦ networkDiam (tvMixTrajectory W x₀ (t (N * m))))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_prod.mul_const (networkDiam x₀))
      (fun N ↦ networkDiam_nonneg _) hprod_le
  have htend_diam : Tendsto (fun s : ℕ ↦ networkDiam (tvMixTrajectory W x₀ s)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at htend_sub ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_sub ε hε
    refine ⟨t (N * m), fun s hs ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (networkDiam_nonneg _)]
    have h1 := networkDiam_tvMixTrajectory_antitone hRow x₀ hs
    have h2 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (networkDiam_nonneg _)] at h2
    exact lt_of_le_of_lt h1 h2
  have hcauchy (i : V) : CauchySeq (fun s : ℕ ↦ tvMixTrajectory W x₀ s i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_diam) (ε / 2) (by linarith)
    refine ⟨N, fun s hs r hr ↦ ?_⟩
    rw [dist_eq_norm]
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (networkDiam_nonneg _)] at hd
    have h1 := norm_tvMixTrajectory_sub_le hRow x₀ hs i i
    have h2 := norm_tvMixTrajectory_sub_le hRow x₀ hr i i
    calc
      ‖tvMixTrajectory W x₀ s i - tvMixTrajectory W x₀ r i‖
        ≤ ‖tvMixTrajectory W x₀ s i - tvMixTrajectory W x₀ N i‖ +
            ‖tvMixTrajectory W x₀ r i - tvMixTrajectory W x₀ N i‖ := by
              rw [norm_sub_rev (tvMixTrajectory W x₀ r i)]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  have i₀ : V := Classical.arbitrary V
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (hcauchy i₀)
  refine ⟨htend_diam, c, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ s : ℕ, ‖tvMixTrajectory W x₀ s i - c‖ ≤
      networkDiam (tvMixTrajectory W x₀ s) + ‖tvMixTrajectory W x₀ s i₀ - c‖ := fun s ↦ by
    calc
      ‖tvMixTrajectory W x₀ s i - c‖
        ≤ ‖tvMixTrajectory W x₀ s i - tvMixTrajectory W x₀ s i₀‖ +
            ‖tvMixTrajectory W x₀ s i₀ - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith [norm_sub_le_networkDiam (tvMixTrajectory W x₀ s) i i₀]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htend_diam.add (tendsto_iff_norm_sub_tendsto_zero.mp hc))
    (fun _ ↦ norm_nonneg _) hle

end EventualBlocks

section MoreauUnbounded

variable {V : Type*} [Fintype V]

/-- Eventual weak connectivity: for every start time `s : ℕ`, the undirected mirror of the union
of directed edges over `[s, ∞)` is connected — equivalently, every proper nonempty cut `S ⊂ V`
experiences an edge crossing in at least one direction at arbitrarily large times `t ≥ s`. -/
def IsEventuallyWeaklyConnected (Adj : ℕ → V → V → Prop) : Prop :=
  ∀ s : ℕ, ∀ S : Finset V, S.Nonempty → S ≠ univ →
    ∃ t : ℕ, s ≤ t ∧ ∃ u ∈ S, ∃ v ∉ S, Adj t u v ∨ Adj t v u

/-- Eventual infinite-horizon strong connectivity: for every start time `s : ℕ`, there exists a
finite horizon `T ≥ s` such that the union graph over `[s, T)` is strongly connected. -/
def IsEventuallyJointlyConnected (Adj : ℕ → V → V → Prop) : Prop :=
  ∀ s : ℕ, ∃ T : ℕ, s ≤ T ∧ IsStronglyConnected (UnionAdj Adj s (T - s))

@[folklore, nolint taxonomy]
theorem IsEventuallyJointlyConnected.toWeaklyConnected {Adj : ℕ → V → V → Prop}
    (h : IsEventuallyJointlyConnected Adj) : IsEventuallyWeaklyConnected Adj := by
  intro s S hne hnu
  obtain ⟨T, _, hsc⟩ := h s
  obtain ⟨u₀, hu₀⟩ := hne
  have hex : ∃ v₀, v₀ ∉ S := by
    by_contra hc; push Not at hc; exact hnu (eq_univ_iff_forall.mpr hc)
  obtain ⟨v₀, hv₀⟩ := hex
  have hreach := hsc u₀ v₀
  have hcross : ∃ u ∈ S, ∃ v ∉ S, UnionAdj Adj s (T - s) u v := by
    induction hreach with
    | refl => exact absurd hu₀ hv₀
    | @tail b c _ hbc ih =>
      by_cases hb : b ∈ S
      · exact ⟨b, hb, c, hv₀, hbc⟩
      · exact ih hb
  obtain ⟨u, hu, v, hv, ⟨t, ht, hadj⟩⟩ := hcross
  exact ⟨t, (Finset.mem_Ico.mp ht).1, u, hu, v, hv, Or.inl hadj⟩

/-- A matrix sequence `W` respects `Adj` if off-diagonal positive entries only appear on active
edges `Adj t j i`. -/
def RespectsGraph (W : ℕ → Matrix V V ℝ) (Adj : ℕ → V → V → Prop) : Prop :=
  ∀ t i j, i ≠ j → ¬ Adj t j i → W t i j = 0

/-- Doubly stochastic Lyapunov drop identity for scalar vectors:
`∑ (x i - x̄)² - ∑ ((W *ᵥ x) i - x̄)² = (1/2) ∑ i, ∑ j, (Wᵀ * W) i j * (x i - x j)²`. -/
private theorem scalar_energy_drop {W : Matrix V V ℝ}
    (hW : IsDoublyStochastic W) (x : V → ℝ) :
    (∑ i : V, (x i - (∑ k : V, x k) / Fintype.card V) ^ 2) -
      (∑ i : V, ((W *ᵥ x) i - (∑ k : V, x k) / Fintype.card V) ^ 2) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (Wᵀ * W) i j * (x i - x j) ^ 2 := by
  let c : ℝ := (∑ k : V, x k) / Fintype.card V
  let M : Matrix V V ℝ := Wᵀ * W
  have hM_row : ∀ i, ∑ j : V, M i j = 1 := fun i ↦ by
    simp only [M, mul_apply, transpose_apply]
    rw [sum_comm]
    calc
      ∑ k : V, ∑ j : V, W k i * W k j
        = ∑ k : V, W k i * ∑ j : V, W k j := sum_congr rfl fun k _ ↦ (mul_sum ..).symm
      _ = ∑ k : V, W k i := sum_congr rfl fun k _ ↦ by rw [hW.1.2 k, mul_one]
      _ = 1 := hW.2 i
  have hM_col : ∀ j, ∑ i : V, M i j = 1 := fun j ↦ by
    simp only [M, mul_apply, transpose_apply]
    rw [sum_comm]
    calc
      ∑ k : V, ∑ i : V, W k i * W k j
        = ∑ k : V, (∑ i : V, W k i) * W k j := sum_congr rfl fun k _ ↦ (sum_mul ..).symm
      _ = ∑ k : V, W k j := sum_congr rfl fun k _ ↦ by rw [hW.1.2 k, one_mul]
      _ = 1 := hW.2 j
  have hsum_Wx : ∑ i : V, (W *ᵥ x) i = ∑ i : V, x i := by
    have h := hW.sum_consensusStep x
    exact h
  have hsq_Wx : ∑ i : V, (W *ᵥ x) i ^ 2 = ∑ i : V, ∑ j : V, M i j * (x i * x j) := by
    simp only [sq, mulVec, dotProduct, M, mul_apply, transpose_apply]
    calc
      ∑ k : V, (∑ i : V, W k i * x i) * ∑ j : V, W k j * x j
        = ∑ k : V, ∑ i : V, ∑ j : V, (W k i * W k j) * (x i * x j) :=
            sum_congr rfl fun k _ ↦ by
              rw [sum_mul]; refine sum_congr rfl fun i _ ↦ ?_
              rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : V, ∑ j : V, ∑ k : V, (W k i * W k j) * (x i * x j) := by
            rw [sum_comm]
            exact sum_congr rfl fun i _ ↦ sum_comm
      _ = ∑ i : V, ∑ j : V, (∑ k : V, W k i * W k j) * (x i * x j) :=
            sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ (sum_mul ..).symm
  have hLHS : (∑ i : V, (x i - c) ^ 2) - (∑ i : V, ((W *ᵥ x) i - c) ^ 2) =
      (∑ i : V, x i ^ 2) - (∑ i : V, (W *ᵥ x) i ^ 2) := by
    have e1 : ∑ i : V, (x i - c) ^ 2 =
        (∑ i : V, x i ^ 2) - 2 * c * (∑ i : V, x i) + Fintype.card V * c ^ 2 := by
      have hterm : ∀ i : V, (x i - c) ^ 2 = x i ^ 2 - (2 * c) * x i + c ^ 2 := fun i ↦ by ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
    have e2 : ∑ i : V, ((W *ᵥ x) i - c) ^ 2 =
        (∑ i : V, (W *ᵥ x) i ^ 2) - 2 * c * (∑ i : V, (W *ᵥ x) i) + Fintype.card V * c ^ 2 := by
      have hterm : ∀ i : V, ((W *ᵥ x) i - c) ^ 2 =
          (W *ᵥ x) i ^ 2 - (2 * c) * (W *ᵥ x) i + c ^ 2 := fun i ↦ by ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
    rw [e1, e2, hsum_Wx]; ring
  have hRHS : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, M i j * (x i - x j) ^ 2 =
      (∑ i : V, x i ^ 2) - (∑ i : V, ∑ j : V, M i j * (x i * x j)) := by
    have hexp : ∑ i : V, ∑ j : V, M i j * (x i - x j) ^ 2 =
        (∑ i : V, ∑ j : V, M i j * x i ^ 2) - 2 * (∑ i : V, ∑ j : V, M i j * (x i * x j)) +
          (∑ i : V, ∑ j : V, M i j * x j ^ 2) := by
      have h1 : ∀ i j : V, M i j * (x i - x j) ^ 2 =
          M i j * x i ^ 2 - 2 * (M i j * (x i * x j)) + M i j * x j ^ 2 := fun i j ↦ by ring
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hA : ∑ i : V, ∑ j : V, M i j * x i ^ 2 = ∑ i : V, x i ^ 2 :=
      sum_congr rfl fun i _ ↦ by rw [← sum_mul, hM_row i, one_mul]
    have hB : ∑ i : V, ∑ j : V, M i j * x j ^ 2 = ∑ j : V, x j ^ 2 := by
      rw [sum_comm]; exact sum_congr rfl fun j _ ↦ by rw [← sum_mul, hM_col j, one_mul]
    rw [hexp, hA, hB]; ring
  rw [hLHS, hsq_Wx, hRHS]

/-- Pigeonhole gap lemma: if `x : V → ℝ` satisfies `∑ (x i - x̄)² ≥ V* > 0`, then there is a
nonempty proper subset `S ⊂ V` separated by at least `δ = √(V* / |V|) / (|V| + 1)`. -/
private theorem exists_separated_cut [Nonempty V] (x : V → ℝ) {Vstar : ℝ}
    (hVstar : 0 < Vstar)
    (hE : Vstar ≤ ∑ i : V, (x i - (∑ k : V, x k) / Fintype.card V) ^ 2) :
    let δ := Real.sqrt (Vstar / Fintype.card V) / (Fintype.card V + 1 : ℝ)
    ∃ S : Finset V, S.Nonempty ∧ S ≠ univ ∧
      ∀ i ∈ S, ∀ j ∉ S, δ ≤ x i - x j := by
  classical
  intro δ
  have hcard_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hδ_pos : 0 < δ := by positivity
  let c : ℝ := (∑ k : V, x k) / Fintype.card V
  let M := univ.sup' univ_nonempty x
  let m := univ.inf' univ_nonempty x
  have hgap : Real.sqrt (Vstar / Fintype.card V) ≤ M - m := by
    have hsq : Vstar / Fintype.card V ≤ (M - m) ^ 2 := by
      rw [div_le_iff₀ hcard_pos]
      have hterm : ∀ i : V, (x i - c) ^ 2 ≤ (M - m) ^ 2 := fun i ↦ by
        have hm_le_c : m ≤ c := (le_div_iff₀ hcard_pos).mpr <| by
          have h := sum_le_sum fun j (_ : j ∈ univ) ↦ inf'_le x (mem_univ j)
          have hcs : ∑ _j : V, m = m * (Fintype.card V : ℝ) := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
          exact hcs.symm.trans_le h
        have hc_le_M : c ≤ M := (div_le_iff₀ hcard_pos).mpr <| by
          have h := sum_le_sum fun j (_ : j ∈ univ) ↦ le_sup' x (mem_univ j)
          have hcs : ∑ _j : V, M = M * (Fintype.card V : ℝ) := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
          exact h.trans_eq hcs
        have hxi_m : m ≤ x i := inf'_le x (mem_univ i)
        have hxi_M : x i ≤ M := le_sup' x (mem_univ i)
        have habs : |x i - c| ≤ M - m := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (x i - c), abs_nonneg (x i - c)]
      calc
        Vstar ≤ ∑ i : V, (x i - c) ^ 2 := hE
        _ ≤ ∑ _i : V, (M - m) ^ 2 := sum_le_sum fun i _ ↦ hterm i
        _ = (M - m) ^ 2 * Fintype.card V := by
              rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    have hMm_nn : 0 ≤ M - m := sub_nonneg.mpr <|
      (inf'_le x (mem_univ (Classical.arbitrary V))).trans
        (le_sup' x (mem_univ (Classical.arbitrary V)))
    exact (Real.sqrt_le_iff.mpr ⟨hMm_nn, hsq⟩)
  -- Check `|V| + 1` disjoint buckets `(m + k * δ, m + (k + 1) * δ]`.
  have hex_empty : ∃ k : Fin (Fintype.card V + 1),
      ∀ i : V, ¬ (m + (k.1 : ℝ) * δ < x i ∧ x i < m + ((k.1 : ℝ) + 1) * δ) := by
    by_contra hall
    push Not at hall
    choose f hf using hall
    have hinj : Function.Injective f := by
      intro k₁ k₂ hEq
      have h1 := hf k₁
      have h2 := hf k₂
      rw [hEq] at h1
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : (k₁.1 : ℝ) + 1 ≤ k₂.1 := by exact_mod_cast hlt
        nlinarith [h1.2, h2.1, hδ_pos]
      · have hle : (k₂.1 : ℝ) + 1 ≤ k₁.1 := by exact_mod_cast hgt
        nlinarith [h2.2, h1.1, hδ_pos]
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  obtain ⟨k, hk⟩ := hex_empty
  let S : Finset V := univ.filter fun i ↦ m + ((k.1 : ℝ) + 1) * δ ≤ x i
  have hS_ne : S.Nonempty := by
    obtain ⟨imax, _, hmax⟩ := Finset.exists_mem_eq_sup' univ_nonempty x
    refine ⟨imax, mem_filter.mpr ⟨mem_univ imax, ?_⟩⟩
    have hk_le : (k.1 : ℝ) + 1 ≤ Fintype.card V + 1 := by
      have := k.2; exact_mod_cast Nat.succ_le_of_lt this
    have h1 : ((k.1 : ℝ) + 1) * δ ≤ (Fintype.card V + 1 : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hk_le hδ_pos.le
    have h2 : (Fintype.card V + 1 : ℝ) * δ = Real.sqrt (Vstar / Fintype.card V) := by
      dsimp [δ]; field_simp
    linarith [hmax, hgap]
  have hS_nu : S ≠ univ := by
    obtain ⟨imin, _, hmin⟩ := Finset.exists_mem_eq_inf' univ_nonempty x
    intro hfull
    have hmem : imin ∈ S := hfull ▸ mem_univ imin
    have hge := (mem_filter.mp hmem).2
    have hpos : 0 < ((k.1 : ℝ) + 1) * δ := by positivity
    linarith [hmin]
  refine ⟨S, hS_ne, hS_nu, fun i hi j hj ↦ ?_⟩
  have hi' := (mem_filter.mp hi).2
  have hj_lt : x j < m + ((k.1 : ℝ) + 1) * δ :=
    lt_of_not_ge fun h ↦ hj (mem_filter.mpr ⟨mem_univ j, h⟩)
  have hj_le : x j ≤ m + (k.1 : ℝ) * δ := by
    by_contra hgt; exact hk j ⟨lt_of_not_ge hgt, hj_lt⟩
  linarith

/-- Scalar Moreau / Blondel–Hendrickx–Olshevsky–Tsitsiklis unbounded eventual consensus theorem:
doubly stochastic graph-respecting matrices with uniform positive floor `η > 0` converge to the
initial average under `IsEventuallyWeaklyConnected Adj` (zero `B`-boundedness!). -/
private theorem moreau_unbounded_eventual_scalar [Nonempty V] {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hW : ∀ t, IsDoublyStochastic (W t))
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hResp : RespectsGraph W Adj)
    (hConn : IsEventuallyWeaklyConnected Adj)
    (x₀ : V → ℝ) :
    let x : ℕ → V → ℝ := Nat.rec x₀ (fun t ih i ↦ ∑ j : V, W t i j * ih j)
    Tendsto (fun t : ℕ ↦ ∑ i : V, (x t i - (∑ k : V, x₀ k) / Fintype.card V) ^ 2)
      atTop (nhds 0) := by
  classical
  intro x
  let c : ℝ := (∑ k : V, x₀ k) / Fintype.card V
  have hsum : ∀ t, ∑ i : V, x t i = ∑ i : V, x₀ i := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h := (hW t).sum_consensusStep (x t)
      have hstep : consensusStep (W t) (x t) = x (t + 1) := rfl
      rw [hstep] at h
      exact h.trans ih
  let En : ℕ → ℝ := fun t ↦ ∑ i : V, (x t i - c) ^ 2
  have hEn_nn : ∀ t, 0 ≤ En t := fun t ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdrop : ∀ t, En t - En (t + 1) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ((W t)ᵀ * W t) i j * (x t i - x t j) ^ 2 := fun t ↦ by
    have h := scalar_energy_drop (hW t) (x t)
    have hc_eq : (∑ k : V, x t k) / Fintype.card V = c := by rw [hsum t]
    have hstep : W t *ᵥ x t = x (t + 1) := rfl
    rwa [hc_eq, hstep] at h
  have hEn_anti : Antitone En := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hd := hdrop t
    have hnn : 0 ≤ ∑ i : V, ∑ j : V, ((W t)ᵀ * W t) i j * (x t i - x t j) ^ 2 :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
        (sum_nonneg fun k _ ↦ mul_nonneg ((hW t).1.1 k i) ((hW t).1.1 k j)) (sq_nonneg _)
    linarith
  let Vstar : ℝ := ⨅ t : ℕ, En t
  have hbdd : BddBelow (Set.range En) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hEn_nn t⟩
  have htend : Tendsto En atTop (nhds Vstar) := tendsto_atTop_ciInf hEn_anti hbdd
  have hVstar_nn : 0 ≤ Vstar := le_ciInf hEn_nn
  suffices h0 : Vstar = 0 by rwa [h0] at htend
  by_contra hne
  have hVstar_pos : 0 < Vstar := lt_of_le_of_ne hVstar_nn (Ne.symm hne)
  let δ : ℝ := Real.sqrt (Vstar / Fintype.card V) / (Fintype.card V + 1 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hη_sq_δ_sq_pos : 0 < η ^ 2 * δ ^ 2 := by have := hEdges.1; positivity
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend) (η ^ 2 * δ ^ 2) hη_sq_δ_sq_pos
  have hclose : En T₀ - Vstar < η ^ 2 * δ ^ 2 := by
    have h := hT₀ T₀ le_rfl
    have hge : Vstar ≤ En T₀ := ciInf_le hbdd T₀
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)] at h
    exact h
  have hET₀ : Vstar ≤ En T₀ := ciInf_le hbdd T₀
  have hET₀' : Vstar ≤ ∑ i : V, (x T₀ i - (∑ k : V, x T₀ k) / Fintype.card V) ^ 2 := by
    simpa only [En, c, hsum T₀] using hET₀
  obtain ⟨S, hS_ne, hS_nu, hsep⟩ := exists_separated_cut (x T₀) hVstar_pos hET₀'
  -- Pick the first time `s ≥ T₀` with an edge crossing `(S, Sᶜ)`.
  have hex_cross : ∃ t : ℕ, T₀ ≤ t ∧ ∃ u ∈ S, ∃ v ∉ S, Adj t u v ∨ Adj t v u :=
    hConn T₀ S hS_ne hS_nu
  let s : ℕ := Nat.find hex_cross
  have hs_spec := Nat.find_spec hex_cross
  have hs_ge : T₀ ≤ s := hs_spec.1
  have hno_cross : ∀ r : ℕ, T₀ ≤ r → r < s →
      ∀ u ∈ S, ∀ v ∉ S, ¬ Adj r u v ∧ ¬ Adj r v u := by
    intro r hr1 hr2 u hu v hv
    have hnot := Nat.find_min hex_cross hr2
    push Not at hnot
    exact hnot hr1 u hu v hv
  -- Separation `δ ≤ x r u - x r v` persists for all `r ∈ [T₀, s]`!
  let mS : ℝ := S.inf' hS_ne (x T₀)
  let MSc : ℝ := (univ \ S).sup' (by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∉ S := by
      by_contra hc; push Not at hc; exact hS_nu (eq_univ_iff_forall.mpr hc)
    exact ⟨v₀, mem_sdiff.mpr ⟨mem_univ v₀, hv₀⟩⟩) (x T₀)
  have hgap_mM : δ ≤ mS - MSc := by
    obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_inf' hS_ne (x T₀)
    have hSc_ne : (univ \ S).Nonempty := by
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∉ S := by
        by_contra hc; push Not at hc; exact hS_nu (eq_univ_iff_forall.mpr hc)
      exact ⟨v₀, mem_sdiff.mpr ⟨mem_univ v₀, hv₀⟩⟩
    obtain ⟨v, hv, hv_eq⟩ := Finset.exists_mem_eq_sup' hSc_ne (x T₀)
    have h := hsep u hu v (mem_sdiff.mp hv).2
    linarith [hu_eq, hv_eq]
  have hpersist : ∀ r : ℕ, T₀ ≤ r → r ≤ s →
      (∀ u ∈ S, mS ≤ x r u) ∧ (∀ v ∉ S, x r v ≤ MSc) := by
    intro r hr1 hr2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr1
    induction k with
    | zero =>
      refine ⟨fun u hu ↦ inf'_le (x T₀) hu,
        fun v hv ↦ le_sup' (x T₀) (mem_sdiff.mpr ⟨mem_univ v, hv⟩)⟩
    | succ k ih =>
      obtain ⟨ihS, ihSc⟩ := ih (by omega) (by omega)
      have hnc := hno_cross (T₀ + k) (by omega) (by omega)
      constructor
      · intro u hu
        have hstep : x (T₀ + k + 1) u = ∑ j : V, W (T₀ + k) u j * x (T₀ + k) j := rfl
        rw [← Nat.add_assoc, hstep]
        calc
          mS = ∑ j : V, W (T₀ + k) u j * mS := by rw [← sum_mul, (hW (T₀ + k)).1.2 u, one_mul]
          _ ≤ ∑ j : V, W (T₀ + k) u j * x (T₀ + k) j := sum_le_sum fun j _ ↦ by
              by_cases hj : j ∈ S
              · exact mul_le_mul_of_nonneg_left (ihS j hj) ((hW (T₀ + k)).1.1 u j)
              · have hne_uj : u ≠ j := fun h ↦ hj (h ▸ hu)
                rw [hResp (T₀ + k) u j hne_uj (hnc u hu j hj).2]; simp
      · intro v hv
        have hstep : x (T₀ + k + 1) v = ∑ j : V, W (T₀ + k) v j * x (T₀ + k) j := rfl
        rw [← Nat.add_assoc, hstep]
        calc
          ∑ j : V, W (T₀ + k) v j * x (T₀ + k) j
            ≤ ∑ j : V, W (T₀ + k) v j * MSc := sum_le_sum fun j _ ↦ by
              by_cases hj : j ∈ S
              · have hne_vj : v ≠ j := fun h ↦ hv (h ▸ hj)
                rw [hResp (T₀ + k) v j hne_vj (hnc j hj v hv).1]; simp
              · exact mul_le_mul_of_nonneg_left (ihSc j hj) ((hW (T₀ + k)).1.1 v j)
          _ = MSc := by rw [← sum_mul, (hW (T₀ + k)).1.2 v, one_mul]
  obtain ⟨hS_s, hSc_s⟩ := hpersist s hs_ge le_rfl
  obtain ⟨u, hu, v, hv, hdir⟩ := hs_spec.2
  have hsq_uv : δ ^ 2 ≤ (x s u - x s v) ^ 2 := by
    have h1 : δ ≤ x s u - x s v := by linarith [hS_s u hu, hSc_s v hv]
    nlinarith [h1, hδ_pos]
  have hM_ge : η ^ 2 ≤ ((W s)ᵀ * W s) u v := by
    rw [mul_apply]
    rcases hdir with huv | hvu
    · have h1 := hEdges.2.2.2 s u v huv
      have h2 := hEdges.2.2.1 s v
      have hmul : η ^ 2 ≤ W s v u * W s v v := by
        rw [sq]; exact mul_le_mul h1 h2 hEdges.1.le (le_trans hEdges.1.le h1)
      exact hmul.trans (Finset.single_le_sum (fun k _ ↦
        mul_nonneg ((hW s).1.1 k u) ((hW s).1.1 k v)) (mem_univ v))
    · have h1 := hEdges.2.2.1 s u
      have h2 := hEdges.2.2.2 s v u hvu
      have hmul : η ^ 2 ≤ W s u u * W s u v := by
        rw [sq]; exact mul_le_mul h1 h2 hEdges.1.le (le_trans hEdges.1.le h1)
      exact hmul.trans (Finset.single_le_sum (fun k _ ↦
        mul_nonneg ((hW s).1.1 k u) ((hW s).1.1 k v)) (mem_univ u))
  have hM_sym : ((W s)ᵀ * W s) v u = ((W s)ᵀ * W s) u v := by
    simp only [mul_apply, transpose_apply]
    exact sum_congr rfl fun k _ ↦ mul_comm _ _
  have hdrop_lb : η ^ 2 * δ ^ 2 ≤ En s - En (s + 1) := by
    rw [hdrop s]
    have hne_uv : u ≠ v := fun h ↦ hv (h ▸ hu)
    have hpair_nn : ∀ a b : V, 0 ≤ ((W s)ᵀ * W s) a b * (x s a - x s b) ^ 2 := fun a b ↦
      mul_nonneg (sum_nonneg fun k _ ↦ mul_nonneg ((hW s).1.1 k a) ((hW s).1.1 k b)) (sq_nonneg _)
    have hsum_lb : ((W s)ᵀ * W s) u v * (x s u - x s v) ^ 2 +
        ((W s)ᵀ * W s) v u * (x s v - x s u) ^ 2 ≤
        ∑ i : V, ∑ j : V, ((W s)ᵀ * W s) i j * (x s i - x s j) ^ 2 := by
      calc
        ((W s)ᵀ * W s) u v * (x s u - x s v) ^ 2 +
            ((W s)ᵀ * W s) v u * (x s v - x s u) ^ 2
          ≤ (∑ j : V, ((W s)ᵀ * W s) u j * (x s u - x s j) ^ 2) +
              (∑ j : V, ((W s)ᵀ * W s) v j * (x s v - x s j) ^ 2) :=
              add_le_add (Finset.single_le_sum (fun j _ ↦ hpair_nn u j) (mem_univ v))
                (Finset.single_le_sum (fun j _ ↦ hpair_nn v j) (mem_univ u))
        _ = ∑ i ∈ ({u, v} : Finset V), ∑ j : V, ((W s)ᵀ * W s) i j * (x s i - x s j) ^ 2 := by
              rw [Finset.sum_pair hne_uv]
        _ ≤ ∑ i : V, ∑ j : V, ((W s)ᵀ * W s) i j * (x s i - x s j) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ sum_nonneg fun j _ ↦ hpair_nn i j
    have h2uv : 2 * (η ^ 2 * δ ^ 2) ≤
        ((W s)ᵀ * W s) u v * (x s u - x s v) ^ 2 +
          ((W s)ᵀ * W s) v u * (x s v - x s u) ^ 2 := by
      rw [hM_sym, show (x s v - x s u) ^ 2 = (x s u - x s v) ^ 2 by ring]
      nlinarith [mul_le_mul hM_ge hsq_uv (sq_nonneg δ) (le_trans (sq_nonneg η) hM_ge)]
    linarith
  have h1 : En s ≤ En T₀ := hEn_anti hs_ge
  have h2 : Vstar ≤ En (s + 1) := ciInf_le hbdd (s + 1)
  linarith

/-- **Moreau–Blondel unbounded eventual consensus (`[moreau2005]`, `[blondel2005]`).** On any real
inner product space `H` (via Hahn–Banach / finite-span linearity, in fact any real normed space
`E`), if doubly stochastic matrices `W t` respect `Adj t`, have uniform positive self-loops and
active edges `η > 0`, and satisfy `IsEventuallyWeaklyConnected Adj` — with **zero** uniform
`B`-boundedness and **zero** summability assumptions — then `tvMixTrajectory W x₀ t i → avgVec x₀`
for every agent `i` and `consensusEnergy (tvMixTrajectory W x₀ t) → 0`. This differs from
Theorem 1 in `[moreau2005]` by proving convergence directly over arbitrary real inner product
spaces via a Lyapunov cut-separation argument. -/
@[main_result, cite moreau2005 "Theorem 1, stability under unbounded time-dependent links"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Asymptotic consensus without uniform B-boundedness")]
theorem moreau_unbounded_eventual_consensus [Nonempty V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ℕ → Matrix V V ℝ} {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hW : ∀ t, IsDoublyStochastic (W t))
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hResp : RespectsGraph W Adj)
    (hConn : IsEventuallyWeaklyConnected Adj)
    (x₀ : V → H) :
    (∀ i : V, Tendsto (fun t : ℕ ↦ tvMixTrajectory W x₀ t i) atTop (nhds (avgVec x₀))) ∧
      Tendsto (fun t : ℕ ↦ consensusEnergy (tvMixTrajectory W x₀ t)) atTop (nhds 0) := by
  -- Every iterate lies in the finite-dimensional span of `{x₀ i | i : V}`, so scalar convergence
  -- on every continuous linear functional yields norm convergence in `H`.
  let S₀ : Submodule ℝ H := Submodule.span ℝ (Set.range x₀)
  have hfin : Module.Finite ℝ S₀ := Module.Finite.span_of_finite ℝ (Set.finite_range x₀)
  have hmem : ∀ t i, tvMixTrajectory W x₀ t i ∈ S₀ := by
    intro t
    induction t with
    | zero => intro i; exact Submodule.subset_span ⟨i, rfl⟩
    | succ t ih =>
      intro i
      rw [tvMixTrajectory_succ]
      exact S₀.sum_mem fun j _ ↦ S₀.smul_mem _ (ih j)
  have havg_mem : avgVec x₀ ∈ S₀ :=
    S₀.smul_mem _ (S₀.sum_mem fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)
  let b := Module.finBasis ℝ S₀
  let d := Module.finrank ℝ S₀
  -- Coordinate functionals `k ↦ b.coord k` converge to the average coordinate on every agent `i`.
  have hcoord (k : Fin d) (i : V) :
      Tendsto (fun t : ℕ ↦ b.coord k ⟨tvMixTrajectory W x₀ t i, hmem t i⟩)
        atTop (nhds (b.coord k ⟨avgVec x₀, havg_mem⟩)) := by
    let y₀ : V → ℝ := fun j ↦ b.coord k ⟨x₀ j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hy_eq : ∀ t j, b.coord k ⟨tvMixTrajectory W x₀ t j, hmem t j⟩ =
        (Nat.rec y₀ (fun r ih a ↦ ∑ l : V, W r a l * ih l) : ℕ → V → ℝ) t j := by
      intro t
      induction t with
      | zero => intro j; rfl
      | succ t ih =>
        intro j
        have hsub : (⟨tvMixTrajectory W x₀ (t + 1) j, hmem (t + 1) j⟩ : S₀) =
            ∑ l : V, W t j l • ⟨tvMixTrajectory W x₀ t l, hmem t l⟩ := by
          ext; simp [tvMixTrajectory_succ]
        rw [hsub, map_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [map_smul, smul_eq_mul, ih l]
    have havg_coord : b.coord k ⟨avgVec x₀, havg_mem⟩ = (∑ j : V, y₀ j) / Fintype.card V := by
      have hsub : (⟨avgVec x₀, havg_mem⟩ : S₀) =
          (Fintype.card V : ℝ)⁻¹ • ∑ j : V, ⟨x₀ j, Submodule.subset_span ⟨j, rfl⟩⟩ := by
        ext; simp [avgVec]
      rw [hsub, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul]
    have htendE := moreau_unbounded_eventual_scalar hW hEdges hResp hConn y₀
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [havg_coord]
    let y : ℕ → V → ℝ := Nat.rec y₀ (fun r ih u ↦ ∑ l : V, W r u l * ih l)
    have hle : ∀ t : ℕ, ‖b.coord k ⟨tvMixTrajectory W x₀ t i, hmem t i⟩ -
        (∑ j : V, y₀ j) / Fintype.card V‖ ≤
        Real.sqrt (∑ a : V, (y t a - (∑ j : V, y₀ j) / Fintype.card V) ^ 2) := fun t ↦ by
      rw [hy_eq t i, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun a ↦ (y t a - (∑ j : V, y₀ j) / Fintype.card V) ^ 2)
          (fun a _ ↦ sq_nonneg _) (mem_univ i))
    have hrt : Tendsto (fun t : ℕ ↦
        Real.sqrt (∑ a : V, (y t a - (∑ j : V, y₀ j) / Fintype.card V) ^ 2)) atTop (nhds 0) := by
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp htendE
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrt
      (fun _ ↦ norm_nonneg _) hle
  have hpt (i : V) :
      Tendsto (fun t : ℕ ↦ tvMixTrajectory W x₀ t i) atTop (nhds (avgVec x₀)) := by
    have hsub_eq (t : ℕ) : tvMixTrajectory W x₀ t i - avgVec x₀ =
        ∑ k : Fin d, (b.coord k ⟨tvMixTrajectory W x₀ t i, hmem t i⟩ -
          b.coord k ⟨avgVec x₀, havg_mem⟩) • (b k : H) := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨tvMixTrajectory W x₀ t i, hmem t i⟩)
      have h2 := congrArg Subtype.val (b.sum_repr ⟨avgVec x₀, havg_mem⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1 h2
      have hsub := congrArg₂ (· - ·) h1.symm h2.symm
      rw [hsub, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by
        rw [← sub_smul]; rfl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle (t : ℕ) : ‖tvMixTrajectory W x₀ t i - avgVec x₀‖ ≤
        ∑ k : Fin d, ‖b.coord k ⟨tvMixTrajectory W x₀ t i, hmem t i⟩ -
          b.coord k ⟨avgVec x₀, havg_mem⟩‖ * ‖(b k : H)‖ := by
      rw [hsub_eq t]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul]
    have hsum_t : Tendsto (fun t : ℕ ↦
        ∑ k : Fin d, ‖b.coord k ⟨tvMixTrajectory W x₀ t i, hmem t i⟩ -
          b.coord k ⟨avgVec x₀, havg_mem⟩‖ * ‖(b k : H)‖) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _k : Fin d, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum univ fun k _ ↦ by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hcoord k i)).mul_const ‖(b k : H)‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_t
      (fun _ ↦ norm_nonneg _) hle
  refine ⟨hpt, ?_⟩
  have havg_eq (t : ℕ) : avgVec (tvMixTrajectory W x₀ t) = avgVec x₀ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have h := avgVec_mixVec (hW t).2 (tvMixTrajectory W x₀ t)
      have hmix : mixVec (W t) (tvMixTrajectory W x₀ t) = tvMixTrajectory W x₀ (t + 1) := rfl
      rw [hmix] at h; exact h.trans ih
  have h0 : (0 : ℝ) = ∑ _i : V, (0 : ℝ) := by simp
  simp_rw [consensusEnergy, havg_eq]
  rw [h0]
  exact tendsto_finsetSum univ fun i _ ↦ by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hpt i)).pow 2

/-- **Unbounded eventual strong-connectivity consensus on Hilbert spaces (`[moreau2005]`).**
Direct specialization of `moreau_unbounded_eventual_consensus` to `IsEventuallyJointlyConnected Adj`
(strong connectivity over arbitrarily long finite windows `[s, T)` with zero uniform
`B`-boundedness). This differs from Theorem 1 in `[moreau2005]` by stating convergence on
arbitrary real inner product spaces under eventual strong connectivity. -/
@[main_result, cite moreau2005 "Theorem 1, consensus under eventual strong connectivity"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Asymptotic consensus under eventual strong connectivity")]
theorem unbounded_joint_connectivity_hilbert_consensus [Nonempty V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ℕ → Matrix V V ℝ} {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hW : ∀ t, IsDoublyStochastic (W t))
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hResp : RespectsGraph W Adj)
    (hConn : IsEventuallyJointlyConnected Adj)
    (x₀ : V → H) :
    (∀ i : V, Tendsto (fun t : ℕ ↦ tvMixTrajectory W x₀ t i) atTop (nhds (avgVec x₀))) ∧
      Tendsto (fun t : ℕ ↦ consensusEnergy (tvMixTrajectory W x₀ t)) atTop (nhds 0) :=
  moreau_unbounded_eventual_consensus hW hEdges hResp hConn.toWeaklyConnected x₀

end MoreauUnbounded

end OptimizationDynamics.Convergence.Distributed
