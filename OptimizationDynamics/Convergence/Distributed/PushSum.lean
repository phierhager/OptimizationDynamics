/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.TimeVaryingGraph
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.BigOperators.Field
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Push-sum ratio consensus over time-varying directed graphs

For column-stochastic time-varying weight matrices `A t` adapted to a `B`-jointly strongly
connected directed graph sequence, the push-sum iteration
`x_{t+1} = A_t x_t`, `y_{t+1} = A_t y_t` (`y_0 = 1`) maintains mass conservation and a uniform
positive lower bound on `y_t`, ensuring geometric convergence of the ratios `x_t i / y_t i` to the
initial average `(∑ i, x₀ i) / |V|`.
-/

@[expose] public section

open Finset Matrix
open OptimizationDynamics.Distributed

namespace OptimizationDynamics

section PushSum

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Numerator sequence of push-sum consensus: `x (t + 1) = A t *ᵥ x t`. -/
def pushSumX (A : ℕ → Matrix V V ℝ) (x₀ : V → ℝ) : ℕ → V → ℝ :=
  Nat.rec x₀ (fun t prev ↦ A t *ᵥ prev)

/-- Weight-denominator sequence of push-sum consensus: `y 0 = 1`, `y (t + 1) = A t *ᵥ y t`. -/
def pushSumY (A : ℕ → Matrix V V ℝ) : ℕ → V → ℝ :=
  Nat.rec 1 (fun t prev ↦ A t *ᵥ prev)

/-- Ratio estimate `z t i = x t i / y t i` of push-sum consensus. -/
noncomputable def pushSumRatio (A : ℕ → Matrix V V ℝ) (x₀ : V → ℝ) (t : ℕ) : V → ℝ :=
  fun i ↦ pushSumX A x₀ t i / pushSumY A t i

omit [Nonempty V] in
private theorem pushSumX_add [DecidableEq V] (A : ℕ → Matrix V V ℝ) (x₀ : V → ℝ) (s n : ℕ) :
    pushSumX A x₀ (s + n) = transitionMatrix A s n *ᵥ pushSumX A x₀ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : pushSumX A x₀ (s + n + 1) = A (s + n) *ᵥ pushSumX A x₀ (s + n) := rfl
    rw [← Nat.add_assoc, hx, ih, transitionMatrix_succ, mulVec_mulVec]

omit [Nonempty V] in
private theorem pushSumY_add [DecidableEq V] (A : ℕ → Matrix V V ℝ) (s n : ℕ) :
    pushSumY A (s + n) = transitionMatrix A s n *ᵥ pushSumY A s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : pushSumY A (s + n + 1) = A (s + n) *ᵥ pushSumY A (s + n) := rfl
    rw [← Nat.add_assoc, hy, ih, transitionMatrix_succ, mulVec_mulVec]

omit [Nonempty V] in
private theorem sum_pushSumX {A : ℕ → Matrix V V ℝ} (hA : ∀ t, IsColumnStochastic (A t))
    (x₀ : V → ℝ) (t : ℕ) : ∑ i : V, pushSumX A x₀ t i = ∑ i : V, x₀ i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hx : pushSumX A x₀ (t + 1) = A t *ᵥ pushSumX A x₀ t := rfl
    simp only [hx, mulVec, dotProduct]
    rw [sum_comm]
    calc
      ∑ j : V, ∑ i : V, A t i j * pushSumX A x₀ t j
        = ∑ j : V, (∑ i : V, A t i j) * pushSumX A x₀ t j :=
            sum_congr rfl fun j _ ↦ (sum_mul ..).symm
      _ = ∑ j : V, pushSumX A x₀ t j :=
            sum_congr rfl fun j _ ↦ by rw [(hA t).2 j, one_mul]
      _ = ∑ i : V, x₀ i := ih

omit [Nonempty V] in
private theorem sum_pushSumY {A : ℕ → Matrix V V ℝ} (hA : ∀ t, IsColumnStochastic (A t))
    (t : ℕ) : ∑ i : V, pushSumY A t i = Fintype.card V := by
  induction t with
  | zero =>
    have hy0 : pushSumY A 0 = 1 := rfl
    simp [hy0]
  | succ t ih =>
    have hy : pushSumY A (t + 1) = A t *ᵥ pushSumY A t := rfl
    simp only [hy, mulVec, dotProduct]
    rw [sum_comm]
    calc
      ∑ j : V, ∑ i : V, A t i j * pushSumY A t j
        = ∑ j : V, (∑ i : V, A t i j) * pushSumY A t j :=
            sum_congr rfl fun j _ ↦ (sum_mul ..).symm
      _ = ∑ j : V, pushSumY A t j :=
            sum_congr rfl fun j _ ↦ by rw [(hA t).2 j, one_mul]
      _ = Fintype.card V := ih

omit [Nonempty V] in
private theorem pushSumY_nonneg {A : ℕ → Matrix V V ℝ} (hA : ∀ t, IsColumnStochastic (A t))
    (t : ℕ) (i : V) : 0 ≤ pushSumY A t i := by
  induction t generalizing i with
  | zero =>
    have hy0 : pushSumY A 0 = 1 := rfl
    simp [hy0]
  | succ t ih =>
    have hy : pushSumY A (t + 1) = A t *ᵥ pushSumY A t := rfl
    simp only [hy, mulVec, dotProduct]
    exact sum_nonneg fun j _ ↦ mul_nonneg ((hA t).1 i j) (ih j)

omit [Nonempty V] in
private theorem pushSumY_le_card {A : ℕ → Matrix V V ℝ} (hA : ∀ t, IsColumnStochastic (A t))
    (t : ℕ) (i : V) : pushSumY A t i ≤ Fintype.card V := by
  calc
    pushSumY A t i ≤ ∑ j : V, pushSumY A t j :=
      Finset.single_le_sum (fun j _ ↦ pushSumY_nonneg hA t j) (mem_univ i)
    _ = Fintype.card V := sum_pushSumY hA t

private theorem edge_weight_le_one_of_isColumnStochastic {A : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t)) (hEdges : HasUniformPositiveEdges A Adj η) :
    η ≤ 1 := by
  let i0 : V := Classical.arbitrary V
  calc
    η ≤ A 0 i0 i0 := hEdges.2.2.1 0 i0
    _ ≤ ∑ i : V, A 0 i i0 :=
      Finset.single_le_sum (fun i _ ↦ (hCol 0).1 i i0) (mem_univ i0)
    _ = 1 := (hCol 0).2 i0

/-- Uniform positive lower bound `η ^ ((|V| - 1) * B)` on the push-sum denominator `y_t i`
at every time `t` and every vertex `i`. -/
private theorem pushSumY_ge_uniform {A : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {B : ℕ} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges A Adj η) (t : ℕ) (i : V) :
    η ^ ((Fintype.card V - 1) * B) ≤ pushSumY A t i := by
  classical
  let M := (Fintype.card V - 1) * B
  have hη1 : η ≤ 1 := edge_weight_le_one_of_isColumnStochastic hCol hEdges
  by_cases ht : t < M
  · calc
      η ^ M ≤ η ^ t := pow_le_pow_of_le_one hEdges.1.le hη1 ht.le
      _ ≤ transitionMatrix A 0 t i i := transitionMatrix_diag_ge hEdges 0 t i
      _ ≤ ∑ j : V, transitionMatrix A 0 t i j * pushSumY A 0 j := by
            have h1 : transitionMatrix A 0 t i i =
                transitionMatrix A 0 t i i * pushSumY A 0 i := by
              have hy0 : pushSumY A 0 = 1 := rfl
              simp [hy0]
            rw [h1]
            exact Finset.single_le_sum (fun j _ ↦
              mul_nonneg (transitionMatrix_nonneg hEdges.2.1 0 t i j)
                (pushSumY_nonneg hCol 0 j)) (mem_univ i)
      _ = pushSumY A t i := by
            have heq := congrFun (pushSumY_add A 0 t) i
            simpa [mulVec, dotProduct] using heq.symm
  · have hge : M ≤ t := le_of_not_gt ht
    have hsplit : t - M + M = t := Nat.sub_add_cancel hge
    have hpos_M : ∀ j : V, η ^ M ≤ transitionMatrix A (t - M) M i j :=
      fun j ↦ transitionMatrix_pos_of_joint_connectivity hConn hEdges (t - M) i j
    have hcard : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    calc
      η ^ M ≤ η ^ M * Fintype.card V := le_mul_of_one_le_right (pow_nonneg hEdges.1.le M) hcard
      _ = ∑ j : V, η ^ M * pushSumY A (t - M) j := by
            rw [← mul_sum, sum_pushSumY hCol (t - M)]
      _ ≤ ∑ j : V, transitionMatrix A (t - M) M i j * pushSumY A (t - M) j :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hpos_M j)
              (pushSumY_nonneg hCol (t - M) j)
      _ = pushSumY A t i := by
            have heq := congrFun (pushSumY_add A (t - M) M) i
            rw [hsplit] at heq
            simpa [mulVec, dotProduct] using heq.symm

private noncomputable def ratioTransition (P : Matrix V V ℝ) (y : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ P i j * y j / (P *ᵥ y) i

omit [Nonempty V] in
private theorem ratioTransition_isRowStochastic {P : Matrix V V ℝ} {y : V → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hy : ∀ j, 0 ≤ y j) (hPy : ∀ i, 0 < (P *ᵥ y) i) :
    IsRowStochastic (ratioTransition P y) := by
  refine ⟨fun i j ↦ div_nonneg (mul_nonneg (hP i j) (hy j)) (hPy i).le, fun i ↦ ?_⟩
  simp only [ratioTransition, ← sum_div]
  exact div_self (hPy i).ne'

omit [Nonempty V] in
private theorem ratioTransition_mulVec {P : Matrix V V ℝ} {x y : V → ℝ}
    (hy : ∀ j, y j ≠ 0) (hPy : ∀ i, (P *ᵥ y) i ≠ 0) (i : V) :
    consensusStep (ratioTransition P y) (fun j ↦ x j / y j) i = (P *ᵥ x) i / (P *ᵥ y) i := by
  simp only [consensusStep, ratioTransition]
  have hterm : ∀ j : V, P i j * y j / (P *ᵥ y) i * (x j / y j) =
      P i j * x j / (P *ᵥ y) i := fun j ↦ by
    field_simp [hy j, hPy i]
  simp_rw [hterm, ← sum_div]
  rfl

private theorem pushSumRatio_range_antitone {A : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {B : ℕ} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges A Adj η) (x₀ : V → ℝ) :
    Antitone (fun t ↦ coordinateRange (pushSumRatio A x₀ t)) := by
  classical
  have hy_pos : ∀ t i, 0 < pushSumY A t i := fun t i ↦
    lt_of_lt_of_le (pow_pos hEdges.1 _) (pushSumY_ge_uniform hCol hConn hEdges t i)
  intro s t hst
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ k ih =>
    have hPy : ∀ i, 0 < (A (s + k) *ᵥ pushSumY A (s + k)) i := fun i ↦ hy_pos (s + k + 1) i
    let Q := ratioTransition (A (s + k)) (pushSumY A (s + k))
    have hQ : IsRowStochastic Q :=
      ratioTransition_isRowStochastic (hCol (s + k)).1 (pushSumY_nonneg hCol (s + k)) hPy
    have hstep_eq :
        pushSumRatio A x₀ (s + k + 1) = consensusStep Q (pushSumRatio A x₀ (s + k)) := by
      ext i
      exact (ratioTransition_mulVec (fun j ↦ (hy_pos (s + k) j).ne')
        (fun j ↦ (hPy j).ne') i).symm
    have hosc :=
      consensusStep_oscillation_bound hQ (fun i j ↦ hQ.1 i j)
        (pushSumRatio A x₀ (s + k))
    simp only [mul_zero, sub_zero, one_mul] at hosc
    change coordinateRange (pushSumRatio A x₀ (s + k + 1)) ≤ coordinateRange (pushSumRatio A x₀ s)
    rw [hstep_eq]
    exact hosc.trans (ih (Nat.le_add_right s k))

/-- **Push-sum geometric convergence (`[nedic2015]`).** Over time-varying `B`-jointly strongly
connected directed graphs with column-stochastic matrices `A t` and uniform edge lower bound
`η > 0`, the push-sum ratio estimates converge geometrically to the initial arithmetic average
`(∑ i, x₀ i) / |V|`. This differs from Theorem 1 in `[nedic2015]` by deriving the supremum-norm
ratio contraction directly from `B`-joint strong connectivity. -/
@[main_result, cite nedic2015 "Theorem 1, geometric convergence of push-sum consensus"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Supremum norm factor (1 − η^(2(|V|−1)B))^⌊t/M⌋")]
theorem push_sum_ratio_geometric_convergence {A : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {B : ℕ} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges A Adj η)
    (x₀ : V → ℝ) (t : ℕ) :
    let M := (Fintype.card V - 1) * B
    ‖pushSumRatio A x₀ t - (fun _ ↦ (∑ i, x₀ i) / Fintype.card V)‖ ≤
      (1 - η ^ (2 * M)) ^ (t / M) * coordinateRange x₀ := by
  classical
  intro M
  have hy_pos : ∀ s i, 0 < pushSumY A s i := fun s i ↦
    lt_of_lt_of_le (pow_pos hEdges.1 _) (pushSumY_ge_uniform hCol hConn hEdges s i)
  have hrange_bound : coordinateRange (pushSumRatio A x₀ t) ≤
      (1 - η ^ (2 * M)) ^ (t / M) * coordinateRange x₀ := by
    by_cases hM : M = 0
    · simp only [hM, Nat.div_zero, pow_zero, one_mul]
      have h0 : pushSumRatio A x₀ 0 = x₀ := by
        have hx0 : pushSumX A x₀ 0 = x₀ := rfl
        have hy0 : pushSumY A 0 = 1 := rfl
        ext i; simp [pushSumRatio, hx0, hy0]
      conv_rhs => rw [← h0]
      exact pushSumRatio_range_antitone hCol hConn hEdges x₀ (Nat.zero_le t)
    · let δ := η ^ (2 * M) / Fintype.card V
      let q := 1 - (Fintype.card V : ℝ) * δ
      have hc_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hq_eq : q = 1 - η ^ (2 * M) := by
        dsimp [q, δ]
        rw [mul_div_cancel₀ _ hc_pos.ne']
      have hη1 : η ≤ 1 := edge_weight_le_one_of_isColumnStochastic hCol hEdges
      have hq_nn : 0 ≤ q := by
        rw [hq_eq, sub_nonneg]
        exact pow_le_one₀ hEdges.1.le hη1
      have hblock : ∀ k, coordinateRange (pushSumRatio A x₀ (k * M)) ≤
          q ^ k * coordinateRange x₀ := by
        have h0 : pushSumRatio A x₀ 0 = x₀ := by
          have hx0 : pushSumX A x₀ 0 = x₀ := rfl
          have hy0 : pushSumY A 0 = 1 := rfl
          ext i; simp [pushSumRatio, hx0, hy0]
        have hrec := le_pow_mul_of_le_mul (u := fun k ↦ coordinateRange (pushSumRatio A x₀ (k * M)))
          hq_nn (fun k ↦ by
            let P := transitionMatrix A (k * M) M
            let Q := ratioTransition P (pushSumY A (k * M))
            have hP_nn : ∀ i j, 0 ≤ P i j := transitionMatrix_nonneg hEdges.2.1 (k * M) M
            have hPy : ∀ i, 0 < (P *ᵥ pushSumY A (k * M)) i := fun i ↦ by
              have heq := congrFun (pushSumY_add A (k * M) M) i
              simpa [P] using heq ▸ hy_pos (k * M + M) i
            have hQ : IsRowStochastic Q :=
              ratioTransition_isRowStochastic hP_nn (pushSumY_nonneg hCol (k * M)) hPy
            have hQ_lb : ∀ i j, δ ≤ Q i j := fun i j ↦ by
              have hP_lb : η ^ M ≤ P i j :=
                transitionMatrix_pos_of_joint_connectivity hConn hEdges (k * M) i j
              have hy_lb : η ^ M ≤ pushSumY A (k * M) j :=
                pushSumY_ge_uniform hCol hConn hEdges (k * M) j
              have hPy_ub : (P *ᵥ pushSumY A (k * M)) i ≤ Fintype.card V := by
                have heq := congrFun (pushSumY_add A (k * M) M) i
                rw [← heq]
                exact pushSumY_le_card hCol (k * M + M) i
              have hnum : η ^ (2 * M) ≤ P i j * pushSumY A (k * M) j := by
                rw [two_mul, pow_add]
                exact mul_le_mul hP_lb hy_lb (pow_nonneg hEdges.1.le M)
                  (hP_nn i j)
              exact div_le_div₀ (mul_nonneg (hP_nn i j) (pushSumY_nonneg hCol (k * M) j))
                hnum (hPy i) hPy_ub
            have hstep_eq : pushSumRatio A x₀ ((k + 1) * M) =
                consensusStep Q (pushSumRatio A x₀ (k * M)) := by
              rw [Nat.add_mul, Nat.one_mul]
              ext i
              have hx_eq := congrFun (pushSumX_add A x₀ (k * M) M) i
              have hy_eq := congrFun (pushSumY_add A (k * M) M) i
              change pushSumX A x₀ (k * M + M) i / pushSumY A (k * M + M) i =
                consensusStep Q (fun j ↦ pushSumX A x₀ (k * M) j / pushSumY A (k * M) j) i
              rw [ratioTransition_mulVec (fun j ↦ (hy_pos (k * M) j).ne')
                (fun j ↦ (hPy j).ne') i, ← hx_eq, ← hy_eq]
            rw [hstep_eq]
            exact consensusStep_oscillation_bound hQ hQ_lb _)
        simpa [h0, Nat.zero_mul] using hrec
      rw [← hq_eq]
      exact (pushSumRatio_range_antitone hCol hConn hEdges x₀ (Nat.div_mul_le_self t M)).trans
        (hblock (t / M))
  refine le_trans ?_ hrange_bound
  let z := pushSumRatio A x₀ t
  let y := pushSumY A t
  let Msup := univ.sup' univ_nonempty z
  let mInf := univ.inf' univ_nonempty z
  let c := (∑ i : V, x₀ i) / Fintype.card V
  have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum_yz : ∑ i : V, y i * z i = ∑ i : V, x₀ i := by
    have hterm : ∀ i : V, y i * z i = pushSumX A x₀ t i := fun i ↦ by
      dsimp [y, z, pushSumRatio]
      exact mul_div_cancel₀ _ (hy_pos t i).ne'
    simp_rw [hterm]
    exact sum_pushSumX hCol x₀ t
  have hM : c ≤ Msup := (div_le_iff₀ hc).mpr <| by
    rw [← hsum_yz, ← sum_pushSumY hCol t, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_comm Msup (y i)]
    exact mul_le_mul_of_nonneg_left (le_sup' z (mem_univ i)) (hy_pos t i).le
  have hm : mInf ≤ c := (le_div_iff₀ hc).mpr <| by
    rw [← hsum_yz, ← sum_pushSumY hCol t, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_comm mInf (y i)]
    exact mul_le_mul_of_nonneg_left (inf'_le z (mem_univ i)) (hy_pos t i).le
  refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hm.trans hM))).mpr fun i ↦ ?_
  change |z i - c| ≤ Msup - mInf
  have hzi : z i ≤ Msup := le_sup' z (mem_univ i)
  have hli : mInf ≤ z i := inf'_le z (mem_univ i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PushSum

end OptimizationDynamics
