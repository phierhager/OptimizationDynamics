/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.DirectedWeightBalanced
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Foundations.Probability.FinitePrefix

/-!
# Random i.i.d. and Markovian switching communication graphs

This module completes Section `21.03` (time-varying and random switching communication graphs)
by formalizing both:

* **Random Markovian switching graphs** over a genuine Ionescu–Tulcea Markov chain law
  `markovChainMeasure μ₀ K := Kernel.trajMeasure μ₀.toMeasure (markovStepKernel K)` on `ℕ → S`,
  with doubly stochastic (possibly non-symmetric) mixing matrices `W : S → Matrix V V ℝ` acting
  on an arbitrary real inner product space `H`.
* **Expected geometric consensus contraction and almost-sure convergence** (`[boyd2006]`,
  `[touri2014]`) under:
  1. a uniform one-step conditional spectral gap `∀ s, E[‖W_{S_{t+1}} z‖² | S_t = s] ≤ ρ ‖z‖²`,
  2. a multi-step **block** conditional spectral gap (length `B ≥ 1`) covering ergodic Markov
     chains that visit disconnected topologies between mixing words, and
  3. a concrete **positive-probability mixing path** criterion
     (`markov_switching_of_positive_mixing_path`),
     requiring only that from every state `s₀ : S` there exists a length-`B` Markov path of
     positive probability whose matrix product has a directed spectral mixing gap `< 1`.
* **Random i.i.d. switching graphs** on `Measure.infinitePi` with almost-sure consensus
  convergence (`iid_switching_almost_sure_consensus`).
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators InnerProductSpace Topology

namespace OptimizationDynamics.Convergence.Distributed

open OptimizationDynamics.Distributed

section MarkovChainLaw

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Homogeneous one-step transition kernel family for a finite-state Markov chain `K : S → PMF S`
packaged for Mathlib's Ionescu–Tulcea construction `Kernel.trajMeasure`. -/
noncomputable def markovStepKernel (K : S → PMF S) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S) S :=
  Kernel.ofFunOfCountable (fun u ↦ (K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure)

@[nolint provenance taxonomy]
instance markovStepKernel_isMarkov (K : S → PMF S) (n : ℕ) :
    IsMarkovKernel (markovStepKernel K n) :=
  ⟨fun u ↦ by
    change IsProbabilityMeasure ((K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure)
    infer_instance⟩

/-- Genuine Ionescu–Tulcea path-space probability law of the homogeneous Markov chain with initial
distribution `μ₀ : PMF S` and transition kernel `K : S → PMF S`. -/
noncomputable def markovChainMeasure (μ₀ : PMF S) (K : S → PMF S) : Measure (ℕ → S) :=
  Kernel.trajMeasure μ₀.toMeasure (markovStepKernel K)

@[nolint provenance taxonomy]
instance markovChainMeasure_isProbability (μ₀ : PMF S) (K : S → PMF S) :
    IsProbabilityMeasure (markovChainMeasure μ₀ K) := by
  unfold markovChainMeasure; infer_instance

/-- Every finite-prefix functional on a finite-state Markov chain is integrable. -/
@[folklore, nolint taxonomy]
theorem integrable_markovChainMeasure_prefix {E : Type*} [NormedAddCommGroup E]
    (μ₀ : PMF S) (K : S → PMF S) (n : ℕ) (f : (Π _ : Finset.Iic n, S) → E) :
    Integrable (fun ω : ℕ → S ↦ f (Preorder.frestrictLe n ω)) (markovChainMeasure μ₀ K) := by
  have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ S) n) := by fun_prop
  have hfin : Integrable f ((markovChainMeasure μ₀ K).map (Preorder.frestrictLe n)) :=
    Integrable.of_finite
  exact (integrable_map_measure hfin.aestronglyMeasurable hmeas.aemeasurable).mp hfin

/-- Exact one-step Markov tower expectation identity on `markovChainMeasure μ₀ K`. -/
@[folklore, nolint taxonomy]
theorem integral_markovChainMeasure_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ₀ : PMF S) (K : S → PMF S) (n : ℕ)
    (f : (Π _ : Finset.Iic n, S) → S → E) :
    ∫ ω : ℕ → S, f (Preorder.frestrictLe n ω) (ω (n + 1)) ∂markovChainMeasure μ₀ K =
      ∫ ω : ℕ → S, ∑ s : S, (K (ω n) s).toReal • f (Preorder.frestrictLe n ω) s
        ∂markovChainMeasure μ₀ K := by
  have hlaw : (markovChainMeasure μ₀ K).map (Preorder.frestrictLe n) ⊗ₘ markovStepKernel K n =
      (markovChainMeasure μ₀ K).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hpair_int : Integrable f.uncurry
      ((markovChainMeasure μ₀ K).map (Preorder.frestrictLe n) ⊗ₘ markovStepKernel K n) := by
    rw [hlaw]; exact Integrable.of_finite
  have hmeas_pair : Measurable (fun ω : ℕ → S ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := by
    fun_prop
  have hLHS :
      ∫ ω : ℕ → S, f (Preorder.frestrictLe n ω) (ω (n + 1)) ∂markovChainMeasure μ₀ K =
        ∫ p, f.uncurry p
          ∂(markovChainMeasure μ₀ K).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := by
    have hsm : AEStronglyMeasurable f.uncurry
        ((markovChainMeasure μ₀ K).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))) :=
      (Integrable.of_finite : Integrable f.uncurry _).aestronglyMeasurable
    exact (integral_map hmeas_pair.aemeasurable hsm).symm
  rw [hLHS, ← hlaw, Measure.integral_compProd hpair_int]
  have hinner (u : Π _ : Finset.Iic n, S) :
      ∫ s : S, f u s ∂markovStepKernel K n u =
        ∑ s : S, (K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s).toReal • f u s := by
    have hfin : Integrable (f u) (K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure :=
      Integrable.of_finite
    change ∫ s : S, f u s ∂(K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure = _
    rw [integral_fintype hfin]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)]
  have hinner_eq : (fun u : Π _ : Finset.Iic n, S ↦
      ∫ s : S, Function.uncurry f (u, s) ∂markovStepKernel K n u) =
      fun u ↦ ∑ s : S, (K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s).toReal • f u s :=
    funext hinner
  rw [hinner_eq]
  have hmeas_r : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ S) n) := by fun_prop
  have hsm_r : AEStronglyMeasurable
      (fun u : Π _ : Finset.Iic n, S ↦
        ∑ s : S, (K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s).toReal • f u s)
      ((markovChainMeasure μ₀ K).map (Preorder.frestrictLe n)) :=
    (Integrable.of_finite : Integrable _ _).aestronglyMeasurable
  exact integral_map hmeas_r.aemeasurable hsm_r

/-- Probability of a finite Markov transition word `u : Fin B → S` starting from state `s₀ : S`. -/
noncomputable def markovWordProb (K : S → PMF S) : ∀ (B : ℕ), S → (Fin B → S) → ℝ :=
  Nat.rec (fun _ _ ↦ 1) (fun _ ih s₀ u ↦ (K s₀ (u 0)).toReal * ih (u 0) (fun j ↦ u j.succ))

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovWordProb_zero (K : S → PMF S) (s₀ : S) (u : Fin 0 → S) :
    markovWordProb K 0 s₀ u = 1 := rfl

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[folklore, nolint taxonomy]
theorem markovWordProb_nonneg (K : S → PMF S) :
    ∀ (B : ℕ) (s₀ : S) (u : Fin B → S), 0 ≤ markovWordProb K B s₀ u
  | 0, _, _ => zero_le_one
  | B + 1, _, u =>
    mul_nonneg ENNReal.toReal_nonneg (markovWordProb_nonneg K B (u 0) (fun j ↦ u j.succ))

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
@[folklore, nolint taxonomy]
theorem sum_markovWordProb (K : S → PMF S) :
    ∀ (B : ℕ) (s₀ : S), ∑ u : Fin B → S, markovWordProb K B s₀ u = 1
  | 0, _ => by simp [markovWordProb]
  | B + 1, s₀ => by
    let e : S × (Fin B → S) ≃ (Fin (B + 1) → S) :=
      { toFun := fun ⟨s, v⟩ ↦ Fin.cons s v
        invFun := fun u ↦ (u 0, fun j ↦ u j.succ)
        left_inv := fun ⟨s, v⟩ ↦ by ext <;> simp
        right_inv := fun u ↦ Fin.cons_self_tail u }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm (s : S) : ∑ v : Fin B → S, markovWordProb K (B + 1) s₀ (e (s, v)) =
        (K s₀ s).toReal := by
        have h : ∀ v : Fin B → S, markovWordProb K (B + 1) s₀ (e (s, v)) =
            (K s₀ s).toReal * markovWordProb K B s v := fun v ↦ by
          change (K s₀ (Fin.cons (α := fun _ ↦ S) s v 0)).toReal *
            markovWordProb K B (Fin.cons (α := fun _ ↦ S) s v 0)
              (fun j ↦ Fin.cons (α := fun _ ↦ S) s v j.succ) = _
          simp only [Fin.cons_zero, Fin.cons_succ]
        simp_rw [h, ← mul_sum, sum_markovWordProb K B s, mul_one]
    simp_rw [hterm]
    have hpmf : ∑ s : S, (K s₀ s).toReal = 1 := by
      have h := PMF.tsum_coe (K s₀)
      rw [tsum_fintype] at h
      have h1 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top (K s₀) s), ENNReal.toReal_one] at h1
      exact h1
    exact hpmf

/-- Exact `B`-step Markov tower expectation identity on `markovChainMeasure μ₀ K`. -/
@[folklore, nolint taxonomy]
theorem integral_markovChainMeasure_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ₀ : PMF S) (K : S → PMF S) (n : ℕ) :
    ∀ (B : ℕ) (f : (Π _ : Finset.Iic n, S) → (Fin B → S) → E),
    ∫ ω : ℕ → S, f (Preorder.frestrictLe n ω) (fun j ↦ ω (n + 1 + j.1))
        ∂markovChainMeasure μ₀ K =
      ∫ ω : ℕ → S, ∑ u : Fin B → S, markovWordProb K B (ω n) u • f (Preorder.frestrictLe n ω) u
        ∂markovChainMeasure μ₀ K
  | 0, f => by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Fintype.sum_unique]
    rw [markovWordProb_zero, one_smul]
    congr 1
    exact funext fun j ↦ j.elim0
  | B + 1, f => by
    -- Peel the last step `ω (n + 1 + B)` using `integral_markovChainMeasure_step`
    let gLast : (Π _ : Finset.Iic (n + B), S) → S → E := fun u s ↦
      f (fun i ↦ u ⟨i.1, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.2)
        (Nat.le_add_right n B))⟩)
        (Fin.snoc (α := fun _ ↦ S)
          (fun j : Fin B ↦ u ⟨n + 1 + j.1, Finset.mem_Iic.mpr (by omega)⟩) s)
    have hLHS :
        (fun ω : ℕ → S ↦ f (Preorder.frestrictLe n ω) (fun j : Fin (B + 1) ↦ ω (n + 1 + j.1)))
        = fun ω ↦ gLast (Preorder.frestrictLe (n + B) ω) (ω ((n + B) + 1)) := by
      funext ω; dsimp [gLast, Preorder.frestrictLe]
      congr 1; funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last]; congr 1; omega
      · intro k; simp [Fin.snoc_castSucc]
    rw [hLHS, integral_markovChainMeasure_step]
    let fPrev : (Π _ : Finset.Iic n, S) → (Fin B → S) → E := fun u₀ v ↦
      ∑ s : S, (K (if h : 0 < B then v ⟨B - 1, by omega⟩
        else u₀ ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s).toReal •
        f u₀ (Fin.snoc (α := fun _ ↦ S) v s)
    have hmid : (fun ω : ℕ → S ↦
        ∑ s : S, (K (ω (n + B)) s).toReal • gLast (Preorder.frestrictLe (n + B) ω) s) =
        fun ω ↦ fPrev (Preorder.frestrictLe n ω) (fun j : Fin B ↦ ω (n + 1 + j.1)) := by
      funext ω; dsimp [fPrev, gLast, Preorder.frestrictLe]
      refine sum_congr rfl fun s _ ↦ ?_
      by_cases hB : 0 < B
      · rw [ite_eq_left hB]
        have heq : ω (n + B) = ω (n + 1 + (B - 1)) := congrArg ω (by omega)
        rw [heq]; rfl
      · rw [ite_eq_right hB]
        have heq : ω (n + B) = ω n := congrArg ω (by omega)
        rw [heq]; rfl
    rw [hmid, integral_markovChainMeasure_block μ₀ K n B fPrev]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    -- Show `markovWordProb` satisfies the Chapman–Kolmogorov snoc recursion
    have hsnoc : ∀ (M : ℕ) (s₀ : S) (v : Fin M → S) (s : S),
        markovWordProb K (M + 1) s₀ (Fin.snoc (α := fun _ ↦ S) v s) =
          markovWordProb K M s₀ v *
            (K (if h : 0 < M then v ⟨M - 1, by omega⟩ else s₀) s).toReal := by
      intro M
      induction M with
      | zero =>
        intro s₀ v s
        change (K s₀ (Fin.snoc (α := fun _ ↦ S) v s 0)).toReal * 1 =
          1 * (K s₀ s).toReal
        have h0 : Fin.snoc (α := fun _ ↦ S) v s 0 = s := by
          simpa using Fin.snoc_last (α := fun _ ↦ S) s v
        rw [h0, mul_one, one_mul]
      | succ M ih =>
        intro s₀ v s
        have htail : (fun j : Fin (M + 1) ↦ Fin.snoc (α := fun _ ↦ S) v s j.succ) =
            Fin.snoc (α := fun _ ↦ S) (fun j : Fin M ↦ v j.succ) s := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last]
            change Fin.snoc (α := fun _ ↦ S) v s (Fin.last (M + 1)) = s
            exact Fin.snoc_last (α := fun _ ↦ S) s v
          · intro k
            simp only [Fin.snoc_castSucc]
            change Fin.snoc (α := fun _ ↦ S) v s (Fin.castSucc k.succ) = v k.succ
            exact Fin.snoc_castSucc (α := fun _ ↦ S) s v k.succ
        have h0 : Fin.snoc (α := fun _ ↦ S) v s 0 = v 0 := by
          change Fin.snoc (α := fun _ ↦ S) v s (Fin.castSucc 0) = v 0
          exact Fin.snoc_castSucc (α := fun _ ↦ S) s v 0
        have hih := ih (v 0) (fun j : Fin M ↦ v j.succ) s
        change (K s₀ (Fin.snoc (α := fun _ ↦ S) v s 0)).toReal *
            markovWordProb K (M + 1) (Fin.snoc (α := fun _ ↦ S) v s 0)
              (fun j : Fin (M + 1) ↦ Fin.snoc (α := fun _ ↦ S) v s j.succ) =
          (K s₀ (v 0)).toReal * markovWordProb K M (v 0) (fun j : Fin M ↦ v j.succ) *
            (K (if h : 0 < M + 1 then v ⟨M + 1 - 1, by omega⟩ else s₀) s).toReal
        rw [h0, htail, hih, mul_assoc]
        congr 2
        by_cases hM : 0 < M
        · simp only [hM, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel]
          exact congrArg (fun k ↦ (K (v k) s).toReal) (Fin.ext (by dsimp [Fin.succ]; omega))
        · have hM0 : M = 0 := by omega
          subst hM0; simp
    let eSnoc : (Fin B → S) × S ≃ (Fin (B + 1) → S) :=
      { toFun := fun ⟨v, s⟩ ↦ Fin.snoc (α := fun _ ↦ S) v s
        invFun := fun u ↦ (Fin.init u, u (Fin.last B))
        left_inv := fun ⟨v, s⟩ ↦ by ext j <;> simp
        right_inv := fun u ↦ Fin.snoc_init_self u }
    rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ ↦ ?_
    dsimp [fPrev]
    rw [Finset.smul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    have hprob := hsnoc B (ω n) v s
    have hterm : markovWordProb K (B + 1) (ω n) (eSnoc (v, s)) =
        markovWordProb K B (ω n) v *
          (K (if h : 0 < B then v ⟨B - 1, by omega⟩ else ω n) s).toReal := hprob
    rw [hterm, smul_smul]
    rfl

end MarkovChainLaw

section RandomMarkovConsensus

variable {V : Type*} [Fintype V]
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Consensus trajectory under a random Markovian switching sequence `ω : ℕ → S`:
`x 0 = x₀`, `x (n + 1) = mixVec (W (ω (n + 1))) (x n)`. -/
def markovConsensusTrajectory (W : S → Matrix V V ℝ) (x₀ : V → H) (ω : ℕ → S) :
    ℕ → V → H :=
  Nat.rec x₀ (fun n ih ↦ mixVec (W (ω (n + 1))) ih)

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovConsensusTrajectory_succ (W : S → Matrix V V ℝ) (x₀ : V → H)
    (ω : ℕ → S) (n : ℕ) :
    markovConsensusTrajectory W x₀ ω (n + 1) =
      mixVec (W (ω (n + 1))) (markovConsensusTrajectory W x₀ ω n) := rfl

/-- Prefix-dependent representation of `markovConsensusTrajectory` on `Finset.Iic n`. -/
def markovConsensusPrefix (W : S → Matrix V V ℝ) (x₀ : V → H) :
    ∀ (n : ℕ), (Π _ : Finset.Iic n, S) → V → H :=
  Nat.rec (fun _ ↦ x₀) (fun n ih u ↦
    mixVec (W (u ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩))
      (ih (fun i ↦
        u ⟨i.1, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n))⟩)))

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[folklore, nolint taxonomy]
theorem markovConsensusTrajectory_eq_prefix (W : S → Matrix V V ℝ) (x₀ : V → H)
    (ω : ℕ → S) (n : ℕ) :
    markovConsensusTrajectory W x₀ ω n =
      markovConsensusPrefix W x₀ n (Preorder.frestrictLe n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mixVec (W (ω (n + 1))) (markovConsensusTrajectory W x₀ ω n) =
      mixVec (W (ω (n + 1))) (markovConsensusPrefix W x₀ n (Preorder.frestrictLe n ω))
    rw [ih]

/-- Word matrix product `W(u_{B-1}) ⋯ W(u_0)` for a finite switching word `u : Fin B → S`. -/
def wordMatrixProd [DecidableEq V] (W : S → Matrix V V ℝ) :
    ∀ (B : ℕ), (Fin B → S) → Matrix V V ℝ :=
  Nat.rec (fun _ ↦ 1) (fun B ih u ↦ W (u ⟨B, Nat.lt_succ_self B⟩) * ih (Fin.init u))

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem wordMatrixProd_zero [DecidableEq V] (W : S → Matrix V V ℝ) (u : Fin 0 → S) :
    wordMatrixProd W 0 u = 1 := rfl

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem wordMatrixProd_succ [DecidableEq V] (W : S → Matrix V V ℝ) (B : ℕ)
    (u : Fin (B + 1) → S) :
    wordMatrixProd W (B + 1) u =
      W (u ⟨B, Nat.lt_succ_self B⟩) * wordMatrixProd W B (Fin.init u) := rfl

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[folklore, nolint taxonomy]
theorem markovConsensusTrajectory_add_word [DecidableEq V] (W : S → Matrix V V ℝ) (x₀ : V → H)
    (ω : ℕ → S) (n : ℕ) :
    ∀ (B : ℕ),
      markovConsensusTrajectory W x₀ ω (n + B) =
        mixVec (wordMatrixProd W B (fun j ↦ ω (n + 1 + j.1)))
          (markovConsensusTrajectory W x₀ ω n)
  | 0 => by
    ext i; simp [wordMatrixProd, mixVec, one_apply]
  | B + 1 => by
    rw [show n + (B + 1) = (n + B) + 1 by omega, markovConsensusTrajectory_succ,
      markovConsensusTrajectory_add_word W x₀ ω n B]
    ext i
    simp only [mixVec, wordMatrixProd_succ, Fin.init_def, mul_apply, sum_smul, Finset.smul_sum,
      smul_smul]
    rw [show n + B + 1 = n + 1 + B by omega]
    exact Finset.sum_comm (s := univ) (t := univ)

/-- Expected one-step second-moment matrix `M(s) = ∑ s', K s s' • (W s')ᵀ (W s')`. -/
noncomputable def expectedQuadMatrix (K : S → PMF S) (W : S → Matrix V V ℝ) (s : S) :
    Matrix V V ℝ :=
  ∑ s' : S, (K s s').toReal • ((W s')ᵀ * W s')

/-- Expected `B`-step second-moment matrix starting from Markov state `s₀ : S`. -/
noncomputable def expectedWordQuadMatrix [DecidableEq V] (K : S → PMF S) (W : S → Matrix V V ℝ)
    (B : ℕ) (s₀ : S) : Matrix V V ℝ :=
  ∑ u : Fin B → S, markovWordProb K B s₀ u •
    ((wordMatrixProd W B u)ᵀ * wordMatrixProd W B u)

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Average conservation along every sample path for doubly stochastic (or column-stochastic)
switching matrices. -/
@[folklore, nolint taxonomy]
theorem avgVec_markovConsensusTrajectory {W : S → Matrix V V ℝ}
    (hcol : ∀ s j, ∑ i : V, W s i j = 1) (x₀ : V → H) (ω : ℕ → S) (n : ℕ) :
    avgVec (markovConsensusTrajectory W x₀ ω n) = avgVec x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [markovConsensusTrajectory_succ, avgVec_mixVec (hcol (ω (n + 1))), ih]

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem wordMatrixProd_isDoublyStochastic [DecidableEq V] {W : S → Matrix V V ℝ}
    (hW : ∀ s, IsDoublyStochastic (W s)) :
    ∀ (B : ℕ) (u : Fin B → S), IsDoublyStochastic (wordMatrixProd W B u)
  | 0, _ => by
    refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · simp only [wordMatrixProd_zero, one_apply]; split_ifs <;> norm_num
    · simp [wordMatrixProd_zero, one_apply]
    · simp [wordMatrixProd_zero, one_apply]
  | B + 1, u => by
    have h1 := hW (u ⟨B, Nat.lt_succ_self B⟩)
    have h2 := wordMatrixProd_isDoublyStochastic hW B (Fin.init u)
    refine ⟨⟨fun i j ↦ sum_nonneg fun k _ ↦ mul_nonneg (h1.1.1 i k) (h2.1.1 k j), fun i ↦ ?_⟩,
      fun j ↦ ?_⟩
    · simp only [wordMatrixProd_succ, mul_apply]
      rw [sum_comm]
      simp_rw [← mul_sum, h2.1.2, mul_one, h1.1.2]
    · simp only [wordMatrixProd_succ, mul_apply]
      rw [sum_comm]
      simp_rw [← sum_mul, h1.2, one_mul, h2.2]

private theorem expected_mixVec_energy_le [Nonempty V] {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp_sum : ∑ a : ι, p a = 1)
    {A : ι → Matrix V V ℝ} (hA : ∀ a, IsDoublyStochastic (A a))
    {ρ : ℝ} (hρ1 : ρ < 1)
    (hgap : ∀ y : V → ℝ, (∑ i : V, y i = 0) →
      ∑ a : ι, p a * ∑ i : V, (A a *ᵥ y) i ^ 2 ≤ ρ * ∑ i : V, y i ^ 2)
    (x : V → H) :
    ∑ a : ι, p a * consensusEnergy (mixVec (A a) x) ≤ ρ * consensusEnergy x := by
  let M : Matrix V V ℝ := ∑ a : ι, p a • ((A a)ᵀ * A a)
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [M, conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    congr 1
    simp [mul_apply, transpose_apply, mul_comm]
  have hM_one : M *ᵥ (1 : V → ℝ) = 1 := by
    ext i
    simp only [M, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.one_apply, mul_one]
    rw [sum_comm]
    have hterm (a : ι) : ∑ j : V, p a * ((A a)ᵀ * A a) i j = p a := by
      rw [← mul_sum]
      have h1 : ∑ j : V, ((A a)ᵀ * A a) i j = 1 := by
        simp only [mul_apply, transpose_apply]
        rw [sum_comm]
        simp_rw [← mul_sum, (hA a).1.2, mul_one, (hA a).2]
      rw [h1, mul_one]
    simp_rw [hterm, hp_sum]
  have hM_quad (y : V → ℝ) :
      y ⬝ᵥ (M *ᵥ y) = ∑ a : ι, p a * ∑ i : V, (A a *ᵥ y) i ^ 2 := by
    simp only [M, dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ i : V, y i * ∑ j : V, (∑ a : ι, p a * ((A a)ᵀ * A a) i j) * y j
        = ∑ a : ι, p a * (y ⬝ᵥ (((A a)ᵀ * A a) *ᵥ y)) := by
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          calc
            ∑ j : V, ∑ i : V, ∑ a : ι, y i * (p a * ((A a)ᵀ * A a) i j * y j)
              = ∑ j : V, ∑ a : ι, ∑ i : V, _ := sum_congr rfl fun _ _ ↦ sum_comm
            _ = ∑ a : ι, ∑ j : V, ∑ i : V, _ := sum_comm
            _ = ∑ a : ι, ∑ i : V, ∑ j : V, _ := sum_congr rfl fun _ _ ↦ sum_comm
            _ = ∑ a : ι, p a * ∑ i : V, y i * ∑ j : V, ((A a)ᵀ * A a) i j * y j := by
                refine sum_congr rfl fun a _ ↦ ?_
                rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
                rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ a : ι, p a * ∑ i : V, (A a *ᵥ y) i ^ 2 := by
          refine sum_congr rfl fun a _ ↦ ?_
          congr 1
          rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
          simp [dotProduct, sq]
  let z : V → H := fun i ↦ x i - avgVec x
  have hz_sum : ∑ i : V, z i = 0 := sum_sub_avgVec x
  have hdiff (a : ι) : consensusEnergy (mixVec (A a) x) =
      ∑ j : V, ∑ k : V, ((A a)ᵀ * A a) j k * ⟪z j, z k⟫_ℝ := by
    have hrow1 : A a *ᵥ (1 : V → ℝ) = 1 := funext fun i ↦ by
      simpa [mulVec, dotProduct] using (hA a).1.2 i
    have havg := avgVec_mixVec (hA a).2 x
    have hsub (i : V) : mixVec (A a) x i - avgVec (mixVec (A a) x) = mixVec (A a) z i := by
      rw [havg, ← congrFun (mixVec_const hrow1 (avgVec x)) i]
      exact congrFun (mixVec_sub (A a) x (fun _ ↦ avgVec x)).symm i
    simp only [consensusEnergy]
    simp_rw [hsub]
    have hterm (i : V) : ‖mixVec (A a) z i‖ ^ 2 =
        ∑ j : V, ∑ k : V, (A a i j * A a i k) * ⟪z j, z k⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, mixVec, sum_inner]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]; refine sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hterm]
    calc
      ∑ i : V, ∑ j : V, ∑ k : V, (A a i j * A a i k) * ⟪z j, z k⟫_ℝ
        = ∑ j : V, ∑ i : V, ∑ k : V, (A a i j * A a i k) * ⟪z j, z k⟫_ℝ := sum_comm
      _ = ∑ j : V, ∑ k : V, ∑ i : V, (A a i j * A a i k) * ⟪z j, z k⟫_ℝ :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ j : V, ∑ k : V, ((A a)ᵀ * A a) j k * ⟪z j, z k⟫_ℝ := by
          refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
          rw [← sum_mul]; rfl
  have hLHS : ∑ a : ι, p a * consensusEnergy (mixVec (A a) x) =
      ∑ j : V, ∑ k : V, M j k * ⟪z j, z k⟫_ℝ := by
    simp_rw [hdiff]
    calc
      ∑ a : ι, p a * ∑ j : V, ∑ k : V, ((A a)ᵀ * A a) j k * ⟪z j, z k⟫_ℝ
        = ∑ a : ι, ∑ j : V, ∑ k : V, p a * (((A a)ᵀ * A a) j k * ⟪z j, z k⟫_ℝ) := by
            refine sum_congr rfl fun a _ ↦ ?_
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
      _ = ∑ j : V, ∑ a : ι, ∑ k : V, p a * (((A a)ᵀ * A a) j k * ⟪z j, z k⟫_ℝ) := sum_comm
      _ = ∑ j : V, ∑ k : V, ∑ a : ι, p a * (((A a)ᵀ * A a) j k * ⟪z j, z k⟫_ℝ) :=
            sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ j : V, ∑ k : V, M j k * ⟪z j, z k⟫_ℝ := by
            refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
            simp [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
  rw [hLHS]
  exact symm_psd_hilbert_contraction hM_herm hM_one hρ1
    (fun y hy ↦ by rw [hM_quad y]; exact hgap y hy) hz_sum

/-- Helper: almost-sure convergence to `avgVec x₀` from geometric decay of expected
`consensusEnergy` via Markov's inequality and Borel–Cantelli. -/
@[folklore, nolint taxonomy]
theorem ae_tendsto_of_expected_energy_geometric {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → V → H} {c : H} (havg : ∀ n ω, avgVec (X n ω) = c)
    (hint : ∀ n, Integrable (fun ω ↦ consensusEnergy (X n ω)) μ)
    {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hbd : ∀ n, ∫ ω, consensusEnergy (X n ω) ∂μ ≤ ρ ^ n * C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (nhds (fun _ ↦ c)) := by
  have htail (k : ℕ) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, consensusEnergy (X n ω) < (1 / ((k : ℝ) + 1)) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let A : ℕ → Set Ω := fun n ↦ {ω | ε ≤ consensusEnergy (X n ω)}
    have hsum_ne_top : ∑' n : ℕ, μ (A n) ≠ ⊤ := by
      have hle_n (n : ℕ) : μ (A n) ≤ ENNReal.ofReal ((C / ε) * ρ ^ n) := by
        have hnn : 0 ≤ᵐ[μ] fun ω ↦ consensusEnergy (X n ω) :=
          ae_of_all _ fun ω ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
        have hmarkov : ε * (μ (A n)).toReal ≤ ∫ ω, consensusEnergy (X n ω) ∂μ :=
          mul_meas_ge_le_integral_of_nonneg hnn (hint n) ε
        have hreal : (μ (A n)).toReal ≤ (C / ε) * ρ ^ n := by
          have h1 := hmarkov.trans (hbd n)
          rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
        have hfin : μ (A n) ≠ ⊤ := measure_ne_top μ (A n)
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hreal
      have hsumm : Summable (fun n : ℕ ↦ (C / ε) * ρ ^ n) :=
        (summable_geometric_of_lt_one hρ0 hρ1).mul_left (C / ε)
      have hle_sum : ∑' n : ℕ, μ (A n) ≤ ∑' n : ℕ, ENNReal.ofReal ((C / ε) * ρ ^ n) :=
        ENNReal.tsum_le_tsum hle_n
      have hrhs : ∑' n : ℕ, ENNReal.ofReal ((C / ε) * ρ ^ n) =
          ENNReal.ofReal (∑' n : ℕ, (C / ε) * ρ ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm).symm
      rw [hrhs] at hle_sum
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_sum
    have hbc : μ (Filter.limsup A atTop) = 0 :=
      MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
    have hae : ∀ᵐ ω ∂μ, ω ∉ Filter.limsup A atTop := by
      rw [ae_iff]; simpa using hbc
    filter_upwards [hae] with ω hω
    have hnot_freq : ¬ ∃ᶠ n in atTop, ω ∈ A n := by
      simpa [Filter.mem_limsup_iff_frequently_mem] using hω
    rw [Filter.not_frequently] at hnot_freq
    filter_upwards [hnot_freq] with n hn
    exact lt_of_not_ge hn
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, consensusEnergy (X n ω) < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr htail
  filter_upwards [hall] with ω hω
  have henergy_zero : Tendsto (fun n ↦ consensusEnergy (X n ω)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω k)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < ε * k := (div_lt_iff₀ hε).mp hk |>.trans_eq (mul_comm _ _)
      nlinarith
    exact (hN n hn).trans hk_lt
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at henergy_zero
  obtain ⟨N, hN⟩ := henergy_zero (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← havg n ω]
  have h1 : ‖X n ω i - avgVec (X n ω)‖ ^ 2 ≤ consensusEnergy (X n ω) :=
    single_le_sum (fun j _ ↦ sq_nonneg ‖X n ω j - avgVec (X n ω)‖) (mem_univ i)
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
  nlinarith [norm_nonneg (X n ω i - avgVec (X n ω))]

/-- **Markovian switching consensus expected contraction (`[boyd2006]`, `[touri2014]`).**
On the genuine Ionescu–Tulcea Markov chain law `markovChainMeasure μ₀ K`, if every switching
matrix `W s` is doubly stochastic (possibly non-symmetric) and the conditional expected squared
operator contracts mean-zero vectors by `ρ ∈ [0, 1)` from every Markov state `s : S`, then on any
real inner product space `H`,
`E[consensusEnergy (x_n)] ≤ ρ ^ n * consensusEnergy x₀`.
This differs from `[touri2014]` by establishing explicit geometric decay on arbitrary real inner
product spaces under conditional Markov spectral gaps. -/
@[main_result, cite touri2014 "Theorem 1, product of random stochastic matrices"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := inExpectation)
    (rate := "geometric")]
theorem markov_switching_expected_contraction [Nonempty V] (μ₀ : PMF S) (K : S → PMF S)
    {W : S → Matrix V V ℝ} (hW : ∀ s, IsDoublyStochastic (W s))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgap : ∀ s : S, ∀ y : V → ℝ, (∑ i : V, y i = 0) →
      ∑ s' : S, (K s s').toReal * ∑ i : V, (W s' *ᵥ y) i ^ 2 ≤ ρ * ∑ i : V, y i ^ 2)
    (x₀ : V → H) (n : ℕ) :
    ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω n)
        ∂markovChainMeasure μ₀ K ≤
      ρ ^ n * consensusEnergy x₀ := by
  induction n with
  | zero =>
    simp [markovConsensusTrajectory, integral_const, probReal_univ]
  | succ n ih =>
    let f : (Π _ : Finset.Iic n, S) → S → ℝ := fun u s' ↦
      consensusEnergy (mixVec (W s') (markovConsensusPrefix W x₀ n u))
    have hstep :
        ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω (n + 1))
            ∂markovChainMeasure μ₀ K =
          ∫ ω : ℕ → S,
            ∑ s' : S, (K (ω n) s').toReal *
              consensusEnergy (mixVec (W s') (markovConsensusTrajectory W x₀ ω n))
            ∂markovChainMeasure μ₀ K := by
      have h := integral_markovChainMeasure_step μ₀ K n f
      simpa only [f, smul_eq_mul, ← markovConsensusTrajectory_eq_prefix,
        markovConsensusTrajectory] using h
    rw [hstep]
    have hpt (ω : ℕ → S) :
        ∑ s' : S, (K (ω n) s').toReal *
            consensusEnergy (mixVec (W s') (markovConsensusTrajectory W x₀ ω n)) ≤
          ρ * consensusEnergy (markovConsensusTrajectory W x₀ ω n) := by
      have hpmf : ∑ s' : S, (K (ω n) s').toReal = 1 := by
        have h := PMF.tsum_coe (K (ω n))
        rw [tsum_fintype] at h
        have h1 := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top (K (ω n)) s), ENNReal.toReal_one] at h1
        exact h1
      exact expected_mixVec_energy_le hpmf hW hρ1
        (hgap (ω n)) (markovConsensusTrajectory W x₀ ω n)
    have hintL : Integrable (fun ω : ℕ → S ↦
        ∑ s' : S, (K (ω n) s').toReal *
          consensusEnergy (mixVec (W s') (markovConsensusTrajectory W x₀ ω n)))
        (markovChainMeasure μ₀ K) := by
      have h := integrable_markovChainMeasure_prefix μ₀ K n (fun u ↦
        ∑ s' : S, (K (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s').toReal *
          consensusEnergy (mixVec (W s') (markovConsensusPrefix W x₀ n u)))
      refine h.congr (ae_of_all _ fun ω ↦ ?_)
      simp_rw [← markovConsensusTrajectory_eq_prefix]; rfl
    have hintR : Integrable (fun ω : ℕ → S ↦
        consensusEnergy (markovConsensusTrajectory W x₀ ω n)) (markovChainMeasure μ₀ K) := by
      have h := integrable_markovChainMeasure_prefix μ₀ K n (fun u ↦
        consensusEnergy (markovConsensusPrefix W x₀ n u))
      simpa only [← markovConsensusTrajectory_eq_prefix] using h
    calc
      ∫ ω : ℕ → S,
          ∑ s' : S, (K (ω n) s').toReal *
            consensusEnergy (mixVec (W s') (markovConsensusTrajectory W x₀ ω n))
          ∂markovChainMeasure μ₀ K
        ≤ ∫ ω : ℕ → S, ρ * consensusEnergy (markovConsensusTrajectory W x₀ ω n)
            ∂markovChainMeasure μ₀ K :=
            integral_mono hintL (hintR.const_mul ρ) hpt
      _ = ρ * ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω n)
            ∂markovChainMeasure μ₀ K := integral_const_mul ρ _
      _ ≤ ρ * (ρ ^ n * consensusEnergy x₀) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (n + 1) * consensusEnergy x₀ := by rw [pow_succ]; ring

/-- **Markovian switching consensus almost-sure convergence (`[touri2014]`).**
Under the same conditional spectral gap as `markov_switching_expected_contraction`, the random
trajectory converges almost surely to `fun _ ↦ avgVec x₀` on any real inner product space `H`.
This differs from `[touri2014]` by deducing almost-sure convergence on arbitrary real inner
product spaces via Borel–Cantelli over `Kernel.trajMeasure`. -/
@[main_result, cite touri2014 "Theorem 1, almost sure ergodicity" (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := almostSure)]
theorem markov_switching_almost_sure_consensus [Nonempty V] (μ₀ : PMF S) (K : S → PMF S)
    {W : S → Matrix V V ℝ} (hW : ∀ s, IsDoublyStochastic (W s))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgap : ∀ s : S, ∀ y : V → ℝ, (∑ i : V, y i = 0) →
      ∑ s' : S, (K s s').toReal * ∑ i : V, (W s' *ᵥ y) i ^ 2 ≤ ρ * ∑ i : V, y i ^ 2)
    (x₀ : V → H) :
    ∀ᵐ ω ∂markovChainMeasure μ₀ K,
      Tendsto (fun n ↦ markovConsensusTrajectory W x₀ ω n) atTop (nhds (fun _ ↦ avgVec x₀)) := by
  refine ae_tendsto_of_expected_energy_geometric
    (fun n ω ↦ avgVec_markovConsensusTrajectory (fun s ↦ (hW s).2) x₀ ω n)
    (fun n ↦ ?_) hρ0 hρ1 (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun n ↦ markov_switching_expected_contraction μ₀ K hW hρ0 hρ1 hgap x₀ n)
  · have h := integrable_markovChainMeasure_prefix μ₀ K n (fun u ↦
      consensusEnergy (markovConsensusPrefix W x₀ n u))
    simpa only [← markovConsensusTrajectory_eq_prefix] using h

/-- **Block-ergodic Markovian switching consensus (`[touri2014]`).**
Even when individual switching graphs are disconnected, if there exists a block length `B ≥ 1`
and `ρ ∈ [0, 1)` such that from every Markov state `s₀ : S`, the `B`-step conditional expected
squared product matrix contracts mean-zero vectors by `ρ`, then on any real inner product space
`H`:
1. `E[consensusEnergy (x_n)] ≤ ρ ^ (n / B) * consensusEnergy x₀`, and
2. `x_n → fun _ ↦ avgVec x₀` almost surely under `markovChainMeasure μ₀ K`.
This differs from `[touri2014]` by giving an explicit block-rate Hilbert-space bound over
`Kernel.trajMeasure`. -/
@[main_result, cite touri2014 "Theorem 2, block-independent / Markov ergodicity"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := inExpectation)
    (rate := "geometric")]
theorem markov_switching_block_expected_contraction [Nonempty V] [DecidableEq V]
    (μ₀ : PMF S) (K : S → PMF S)
    {W : S → Matrix V V ℝ} (hW : ∀ s, IsDoublyStochastic (W s))
    {B : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgap : ∀ s₀ : S, ∀ y : V → ℝ, (∑ i : V, y i = 0) →
      ∑ u : Fin B → S, markovWordProb K B s₀ u *
        ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2 ≤ ρ * ∑ i : V, y i ^ 2)
    (x₀ : V → H) (n : ℕ) :
    ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω n)
        ∂markovChainMeasure μ₀ K ≤
      ρ ^ (n / B) * consensusEnergy x₀ := by
  have hanti (ω : ℕ → S) (a b : ℕ) (hab : a ≤ b) :
      consensusEnergy (markovConsensusTrajectory W x₀ ω b) ≤
        consensusEnergy (markovConsensusTrajectory W x₀ ω a) := by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact (doublyStochastic_consensusEnergy_mixVec_le (hW (ω (m + 1))) _).trans ih
  have hint (m : ℕ) : Integrable (fun ω : ℕ → S ↦
      consensusEnergy (markovConsensusTrajectory W x₀ ω m)) (markovChainMeasure μ₀ K) := by
    have h := integrable_markovChainMeasure_prefix μ₀ K m (fun u ↦
      consensusEnergy (markovConsensusPrefix W x₀ m u))
    simpa only [← markovConsensusTrajectory_eq_prefix] using h
  have hblock (k : ℕ) :
      ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω (k * B))
          ∂markovChainMeasure μ₀ K ≤
        ρ ^ k * consensusEnergy x₀ := by
    induction k with
    | zero => simp [markovConsensusTrajectory, integral_const, probReal_univ]
    | succ k ih =>
      let f : (Π _ : Finset.Iic (k * B), S) → (Fin B → S) → ℝ := fun u₀ v ↦
        consensusEnergy (mixVec (wordMatrixProd W B v) (markovConsensusPrefix W x₀ (k * B) u₀))
      have hstep :
          ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω ((k + 1) * B))
              ∂markovChainMeasure μ₀ K =
            ∫ ω : ℕ → S, ∑ u : Fin B → S, markovWordProb K B (ω (k * B)) u *
              consensusEnergy (mixVec (wordMatrixProd W B u)
                (markovConsensusTrajectory W x₀ ω (k * B)))
              ∂markovChainMeasure μ₀ K := by
        have h := integral_markovChainMeasure_block μ₀ K (k * B) B f
        rw [show (k + 1) * B = k * B + B by ring]
        simp_rw [markovConsensusTrajectory_add_word W x₀ _ (k * B) B]
        simpa only [f, smul_eq_mul, ← markovConsensusTrajectory_eq_prefix] using h
      rw [hstep]
      have hpt (ω : ℕ → S) :
          ∑ u : Fin B → S, markovWordProb K B (ω (k * B)) u *
              consensusEnergy (mixVec (wordMatrixProd W B u)
                (markovConsensusTrajectory W x₀ ω (k * B))) ≤
            ρ * consensusEnergy (markovConsensusTrajectory W x₀ ω (k * B)) :=
        expected_mixVec_energy_le
          (sum_markovWordProb K B (ω (k * B)))
          (wordMatrixProd_isDoublyStochastic hW B) hρ1
          (hgap (ω (k * B))) (markovConsensusTrajectory W x₀ ω (k * B))
      have hintL : Integrable (fun ω : ℕ → S ↦
          ∑ u : Fin B → S, markovWordProb K B (ω (k * B)) u *
            consensusEnergy (mixVec (wordMatrixProd W B u)
              (markovConsensusTrajectory W x₀ ω (k * B))))
          (markovChainMeasure μ₀ K) := by
        have h := integrable_markovChainMeasure_prefix μ₀ K (k * B) (fun u₀ ↦
          ∑ u : Fin B → S, markovWordProb K B (u₀ ⟨k * B, Finset.mem_Iic.mpr le_rfl⟩) u *
            consensusEnergy (mixVec (wordMatrixProd W B u)
              (markovConsensusPrefix W x₀ (k * B) u₀)))
        refine h.congr (ae_of_all _ fun ω ↦ ?_)
        simp_rw [← markovConsensusTrajectory_eq_prefix]; rfl
      calc
        ∫ ω : ℕ → S, ∑ u : Fin B → S, markovWordProb K B (ω (k * B)) u *
            consensusEnergy (mixVec (wordMatrixProd W B u)
              (markovConsensusTrajectory W x₀ ω (k * B)))
            ∂markovChainMeasure μ₀ K
          ≤ ∫ ω : ℕ → S, ρ * consensusEnergy (markovConsensusTrajectory W x₀ ω (k * B))
              ∂markovChainMeasure μ₀ K :=
              integral_mono hintL ((hint (k * B)).const_mul ρ) hpt
        _ = ρ * ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω (k * B))
              ∂markovChainMeasure μ₀ K := integral_const_mul ρ _
        _ ≤ ρ * (ρ ^ k * consensusEnergy x₀) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * consensusEnergy x₀ := by rw [pow_succ]; ring
  calc
    ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω n)
        ∂markovChainMeasure μ₀ K
      ≤ ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω ((n / B) * B))
          ∂markovChainMeasure μ₀ K :=
          integral_mono (hint n) (hint ((n / B) * B)) fun ω ↦
            hanti ω ((n / B) * B) n (Nat.div_mul_le_self n B)
    _ ≤ ρ ^ (n / B) * consensusEnergy x₀ := hblock (n / B)

/-- **Positive-probability mixing path criterion for Markovian switching (`[touri2014]`).**
Suppose every `W s` is doubly stochastic (possibly disconnected and non-symmetric), and from every
Markov state `s₀ : S` there exists a length-`B` Markov word `u : Fin B → S` with strictly positive
transition probability `0 < markovWordProb K B s₀ u` whose matrix product `wordMatrixProd W B u`
has a directed spectral mixing gap `< 1`. Then there exists `ρ ∈ [0, 1)` yielding both geometric
expected contraction `ρ ^ (n / B)` and almost-sure consensus convergence to `avgVec x₀` on every
real inner product space `H`. -/
@[folklore, nolint taxonomy]
theorem markov_switching_of_positive_mixing_path [Nonempty V] [DecidableEq V] [Nonempty S]
    (μ₀ : PMF S) (K : S → PMF S) {W : S → Matrix V V ℝ} (hW : ∀ s, IsDoublyStochastic (W s))
    {B : ℕ} (hB : 0 < B)
    (hpath : ∀ s₀ : S, ∃ u : Fin B → S, 0 < markovWordProb K B s₀ u ∧
      ∃ r : ℝ, HasDirectedSpectralMixingGap (wordMatrixProd W B u) r)
    (x₀ : V → H) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ n : ℕ, ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω n)
          ∂markovChainMeasure μ₀ K ≤ ρ ^ (n / B) * consensusEnergy x₀) ∧
      (∀ᵐ ω ∂markovChainMeasure μ₀ K,
        Tendsto (fun n ↦ markovConsensusTrajectory W x₀ ω n) atTop
          (nhds (fun _ ↦ avgVec x₀))) := by
  classical
  let uStar (s₀ : S) : Fin B → S := (hpath s₀).choose
  let rStar (s₀ : S) : ℝ := (hpath s₀).choose_spec.2.choose
  have hu_pos (s₀ : S) : 0 < markovWordProb K B s₀ (uStar s₀) := (hpath s₀).choose_spec.1
  have hr_gap (s₀ : S) : HasDirectedSpectralMixingGap (wordMatrixProd W B (uStar s₀)) (rStar s₀) :=
    (hpath s₀).choose_spec.2.choose_spec
  let α (s₀ : S) : ℝ := 1 - markovWordProb K B s₀ (uStar s₀) * (1 - rStar s₀ ^ 2)
  have hα_lt (s₀ : S) : α s₀ < 1 := by
    have h1 : 0 < 1 - rStar s₀ ^ 2 := by nlinarith [(hr_gap s₀).2.2.1, (hr_gap s₀).2.2.2.1]
    have h2 : 0 < markovWordProb K B s₀ (uStar s₀) * (1 - rStar s₀ ^ 2) :=
      mul_pos (hu_pos s₀) h1
    dsimp [α]; linarith
  have hα_nn (s₀ : S) : 0 ≤ α s₀ := by
    have hle1 : markovWordProb K B s₀ (uStar s₀) ≤ 1 := by
      have := single_le_sum (fun u _ ↦ markovWordProb_nonneg K B s₀ u) (mem_univ (uStar s₀))
      rw [sum_markovWordProb] at this; exact this
    have h1 : 1 - rStar s₀ ^ 2 ≤ 1 := by nlinarith [(hr_gap s₀).2.2.1]
    have h2 : 0 ≤ 1 - rStar s₀ ^ 2 := by nlinarith [(hr_gap s₀).2.2.1, (hr_gap s₀).2.2.2.1]
    dsimp [α]; nlinarith [hu_pos s₀]
  let ρ : ℝ := univ.sup' univ_nonempty α
  have hρ_nn : 0 ≤ ρ := by
    obtain ⟨s0⟩ := ‹Nonempty S›
    exact (hα_nn s0).trans (le_sup' α (mem_univ s0))
  have hρ_lt : ρ < 1 := by
    obtain ⟨s0, _, hs0⟩ := exists_mem_eq_sup' univ_nonempty α
    dsimp only [ρ]
    rw [hs0]; exact hα_lt s0
  have hgap (s₀ : S) (y : V → ℝ) (hy : ∑ i : V, y i = 0) :
      ∑ u : Fin B → S, markovWordProb K B s₀ u *
        ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2 ≤ ρ * ∑ i : V, y i ^ 2 := by
    have hnonexp (u : Fin B → S) :
        ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2 ≤ ∑ i : V, y i ^ 2 := by
      have hce := doublyStochastic_consensusEnergy_mixVec_le
        (wordMatrixProd_isDoublyStochastic hW B u) (H := ℝ) y
      have havg : avgVec y = 0 := by simp [avgVec, hy]
      have havg2 := avgVec_mixVec (wordMatrixProd_isDoublyStochastic hW B u).2 y
      have hLHS : consensusEnergy (mixVec (wordMatrixProd W B u) y) =
          ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2 := by
        simp [consensusEnergy, havg2, havg, mixVec, mulVec, dotProduct]
      have hRHS : consensusEnergy y = ∑ i : V, y i ^ 2 := by simp [consensusEnergy, havg]
      rw [hLHS, hRHS] at hce; exact hce
    have hstar : ∑ i : V, (wordMatrixProd W B (uStar s₀) *ᵥ y) i ^ 2 ≤
        rStar s₀ ^ 2 * ∑ i : V, y i ^ 2 := (hr_gap s₀).2.2.2.2 y hy
    rw [← add_sum_erase univ _ (mem_univ (uStar s₀))]
    have hrest : ∑ u ∈ univ.erase (uStar s₀),
        markovWordProb K B s₀ u * ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2 ≤
        (1 - markovWordProb K B s₀ (uStar s₀)) * ∑ i : V, y i ^ 2 := by
      have hsum_rest : ∑ u ∈ univ.erase (uStar s₀), markovWordProb K B s₀ u =
          1 - markovWordProb K B s₀ (uStar s₀) := by
        have h := add_sum_erase univ (markovWordProb K B s₀) (mem_univ (uStar s₀))
        rw [sum_markovWordProb] at h; linarith
      calc
        ∑ u ∈ univ.erase (uStar s₀),
            markovWordProb K B s₀ u * ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2
          ≤ ∑ u ∈ univ.erase (uStar s₀), markovWordProb K B s₀ u * ∑ i : V, y i ^ 2 :=
              sum_le_sum fun u _ ↦
                mul_le_mul_of_nonneg_left (hnonexp u) (markovWordProb_nonneg K B s₀ u)
        _ = (1 - markovWordProb K B s₀ (uStar s₀)) * ∑ i : V, y i ^ 2 := by
              rw [← sum_mul, hsum_rest]
    have hstep1 : ∑ u : Fin B → S, markovWordProb K B s₀ u *
          ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2 ≤ α s₀ * ∑ i : V, y i ^ 2 := by
      have hadd := add_le_add (mul_le_mul_of_nonneg_left hstar (hu_pos s₀).le) hrest
      have hrw : markovWordProb K B s₀ (uStar s₀) * (rStar s₀ ^ 2 * ∑ i : V, y i ^ 2) +
            (1 - markovWordProb K B s₀ (uStar s₀)) * ∑ i : V, y i ^ 2 =
          α s₀ * ∑ i : V, y i ^ 2 := by dsimp [α]; ring
      rw [← add_sum_erase univ _ (mem_univ (uStar s₀))]
      linarith
    rw [add_sum_erase univ (fun u ↦ markovWordProb K B s₀ u *
      ∑ i : V, (wordMatrixProd W B u *ᵥ y) i ^ 2) (mem_univ (uStar s₀))]
    exact hstep1.trans (mul_le_mul_of_nonneg_right
      (le_sup' (f := α) (mem_univ s₀)) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hbd (n : ℕ) := markov_switching_block_expected_contraction μ₀ K hW hρ_nn hρ_lt hgap x₀ n
  refine ⟨ρ, hρ_nn, hρ_lt, hbd, ?_⟩
  by_cases hρz : ρ = 0
  · -- Finite-time a.s. exact consensus in at most `B` steps!
    have hB_zero : ∫ ω : ℕ → S, consensusEnergy (markovConsensusTrajectory W x₀ ω B)
        ∂markovChainMeasure μ₀ K ≤ 0 := by
      have := hbd B
      rw [hρz, Nat.div_self hB, pow_one, zero_mul] at this
      exact this
    have hB_ae : ∀ᵐ ω ∂markovChainMeasure μ₀ K,
        consensusEnergy (markovConsensusTrajectory W x₀ ω B) = 0 := by
      have hintB : Integrable (fun ω : ℕ → S ↦
          consensusEnergy (markovConsensusTrajectory W x₀ ω B)) (markovChainMeasure μ₀ K) := by
        have h := integrable_markovChainMeasure_prefix μ₀ K B (fun u ↦
          consensusEnergy (markovConsensusPrefix W x₀ B u))
        simpa only [← markovConsensusTrajectory_eq_prefix] using h
      have hnn : 0 ≤ᵐ[markovChainMeasure μ₀ K] fun ω ↦
          consensusEnergy (markovConsensusTrajectory W x₀ ω B) :=
        ae_of_all _ fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
      have heq0 : ∫ ω, consensusEnergy (markovConsensusTrajectory W x₀ ω B)
          ∂markovChainMeasure μ₀ K = 0 := le_antisymm hB_zero (integral_nonneg_of_ae hnn)
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hintB).mp heq0
    filter_upwards [hB_ae] with ω hω
    refine tendsto_atTop_of_eventually_const (i₀ := B) fun n hn ↦ ?_
    have hle : consensusEnergy (markovConsensusTrajectory W x₀ ω n) ≤ 0 := by
      have hanti : consensusEnergy (markovConsensusTrajectory W x₀ ω n) ≤
          consensusEnergy (markovConsensusTrajectory W x₀ ω B) := by
        induction hn with
        | refl => exact le_rfl
        | @step m _ ih =>
          exact (doublyStochastic_consensusEnergy_mixVec_le (hW (ω (m + 1))) _).trans ih
      linarith
    have hz : consensusEnergy (markovConsensusTrajectory W x₀ ω n) = 0 :=
      le_antisymm hle (sum_nonneg fun _ _ ↦ sq_nonneg _)
    ext i
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg ‖markovConsensusTrajectory W x₀ ω n j -
        avgVec (markovConsensusTrajectory W x₀ ω n)‖).mp hz i (mem_univ i)
    have hnorm0 : markovConsensusTrajectory W x₀ ω n i -
        avgVec (markovConsensusTrajectory W x₀ ω n) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    rw [avgVec_markovConsensusTrajectory (fun s ↦ (hW s).2)] at hnorm0
    exact sub_eq_zero.mp hnorm0
  · let r : ℝ := ρ ^ ((1 : ℝ) / B)
    have hr0 : 0 ≤ r := Real.rpow_nonneg hρ_nn _
    have hr1 : r < 1 := Real.rpow_lt_one hρ_nn hρ_lt (by positivity)
    have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρz)
    have hC_ge (n : ℕ) : ρ ^ (n / B) * consensusEnergy x₀ ≤
        r ^ n * (ρ⁻¹ * consensusEnergy x₀) := by
      have hdiv_ge : (n : ℝ) / B - 1 ≤ (n / B : ℕ) := by
        have hlt : n < (n / B + 1) * B := by
          have hmod := Nat.mod_lt n hB
          have hdm := Nat.div_add_mod n B
          nlinarith
        have hcast : (n : ℝ) < ((n / B : ℕ) + 1) * (B : ℝ) := by exact_mod_cast hlt
        have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
        have := (div_lt_iff₀ hBpos).mpr hcast
        linarith
      have hpow : ρ ^ (n / B) ≤ ρ ^ ((n : ℝ) / B - 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt.le hdiv_ge
      have heq : ρ ^ ((n : ℝ) / B - 1) = r ^ n * ρ⁻¹ := by
        rw [Real.rpow_sub hρ_pos, Real.rpow_one, div_eq_mul_inv]
        congr 1
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_nn]
        congr 1; ring
      rw [heq] at hpow
      have hce_nn : 0 ≤ consensusEnergy x₀ := sum_nonneg fun _ _ ↦ sq_nonneg _
      have := mul_le_mul_of_nonneg_right hpow hce_nn
      linarith
    refine ae_tendsto_of_expected_energy_geometric
      (fun n ω ↦ avgVec_markovConsensusTrajectory (fun s ↦ (hW s).2) x₀ ω n)
      (fun n ↦ ?_) hr0 hr1
      (mul_nonneg (inv_nonneg.mpr hρ_nn) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun n ↦ (hbd n).trans (hC_ge n))
    · have h := integrable_markovChainMeasure_prefix μ₀ K n (fun u ↦
        consensusEnergy (markovConsensusPrefix W x₀ n u))
      simpa only [← markovConsensusTrajectory_eq_prefix] using h

/-- Consensus trajectory under i.i.d. random graph switching `ω : ℕ → S`. -/
def iidConsensusTrajectory (W : S → Matrix V V ℝ) (x₀ : V → H) (ω : ℕ → S) :
    ℕ → V → H :=
  Nat.rec x₀ (fun n ih ↦ mixVec (W (ω n)) ih)

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem iidConsensusTrajectory_succ (W : S → Matrix V V ℝ) (x₀ : V → H)
    (ω : ℕ → S) (n : ℕ) :
    iidConsensusTrajectory W x₀ ω (n + 1) =
      mixVec (W (ω n)) (iidConsensusTrajectory W x₀ ω n) := rfl

/-- Prefix representation of `iidConsensusTrajectory`. -/
def iidConsensusPrefix (W : S → Matrix V V ℝ) (x₀ : V → H) :
    ∀ (n : ℕ), (Fin n → S) → V → H :=
  Nat.rec (fun _ ↦ x₀) (fun n ih u ↦ mixVec (W (u (Fin.last n))) (ih (Fin.init u)))

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[folklore, nolint taxonomy]
theorem iidConsensusTrajectory_eq_prefix (W : S → Matrix V V ℝ) (x₀ : V → H)
    (ω : ℕ → S) (n : ℕ) :
    iidConsensusTrajectory W x₀ ω n = iidConsensusPrefix W x₀ n (ω ∘ Fin.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mixVec (W (ω n)) (iidConsensusTrajectory W x₀ ω n) =
      mixVec (W (ω n)) (iidConsensusPrefix W x₀ n (Fin.init (ω ∘ Fin.val)))
    rw [ih]
    rfl

/-- **I.i.d. random switching consensus: expected contraction and almost-sure convergence
(`[boyd2006]`, `[touri2014]`).** Over `Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)` on any real
inner product space `H`, if each `W s` is doubly stochastic and `E[‖W z‖²] ≤ ρ ‖z‖²` on mean-zero
vectors (`ρ ∈ [0, 1)`), then `E[consensusEnergy (x_n)] ≤ ρ ^ n * consensusEnergy x₀` and
`x_n → fun _ ↦ avgVec x₀` almost surely. This differs from `[boyd2006]` by covering general
(possibly non-symmetric) doubly stochastic switching matrices on arbitrary real inner product
spaces with both expectation and almost-sure guarantees. -/
@[main_result, cite boyd2006 "Theorem 3, expected rate of randomized gossip" (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := almostSure)]
theorem iid_switching_almost_sure_consensus [Nonempty V] (p : PMF S)
    {W : S → Matrix V V ℝ} (hW : ∀ s, IsDoublyStochastic (W s))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgap : ∀ y : V → ℝ, (∑ i : V, y i = 0) →
      ∑ s : S, (p s).toReal * ∑ i : V, (W s *ᵥ y) i ^ 2 ≤ ρ * ∑ i : V, y i ^ 2)
    (x₀ : V → H) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
    (∀ n : ℕ, ∫ ω, consensusEnergy (iidConsensusTrajectory W x₀ ω n) ∂μ ≤
        ρ ^ n * consensusEnergy x₀) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ iidConsensusTrajectory W x₀ ω n) atTop
        (nhds (fun _ ↦ avgVec x₀))) := by
  intro μ
  have havg (n : ℕ) (ω : ℕ → S) : avgVec (iidConsensusTrajectory W x₀ ω n) = avgVec x₀ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iidConsensusTrajectory_succ, avgVec_mixVec (hW (ω n)).2, ih]
  have hint (n : ℕ) : Integrable (fun ω ↦ consensusEnergy (iidConsensusTrajectory W x₀ ω n)) μ := by
    have h := integrable_infinitePi_finPrefix (fun _ ↦ p) n
      (fun u ↦ consensusEnergy (iidConsensusPrefix W x₀ n u))
    simpa only [← iidConsensusTrajectory_eq_prefix] using h
  have hbd (n : ℕ) : ∫ ω, consensusEnergy (iidConsensusTrajectory W x₀ ω n) ∂μ ≤
      ρ ^ n * consensusEnergy x₀ := by
    induction n with
    | zero => simp [iidConsensusTrajectory, integral_const, probReal_univ]
    | succ n ih =>
      have hstep : ∫ ω, consensusEnergy (iidConsensusTrajectory W x₀ ω (n + 1)) ∂μ =
          ∫ ω, ∑ s : S, (p s).toReal *
            consensusEnergy (mixVec (W s) (iidConsensusTrajectory W x₀ ω n)) ∂μ := by
        have h := integral_infinitePi_finPrefix_step (fun _ ↦ p) n
          (fun u s ↦ consensusEnergy (mixVec (W s) (iidConsensusPrefix W x₀ n u)))
        simpa only [smul_eq_mul, ← iidConsensusTrajectory_eq_prefix,
          iidConsensusTrajectory] using h
      rw [hstep]
      have hpmf : ∑ s : S, (p s).toReal = 1 := by
        have h := PMF.tsum_coe p
        rw [tsum_fintype] at h
        have h1 := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top p s), ENNReal.toReal_one] at h1
        exact h1
      have hintL : Integrable (fun ω ↦ ∑ s : S, (p s).toReal *
          consensusEnergy (mixVec (W s) (iidConsensusTrajectory W x₀ ω n))) μ := by
        have h := integrable_infinitePi_finPrefix (fun _ ↦ p) n
          (fun u ↦ ∑ s : S, (p s).toReal *
            consensusEnergy (mixVec (W s) (iidConsensusPrefix W x₀ n u)))
        simpa only [← iidConsensusTrajectory_eq_prefix] using h
      calc
        ∫ ω, ∑ s : S, (p s).toReal *
            consensusEnergy (mixVec (W s) (iidConsensusTrajectory W x₀ ω n)) ∂μ
          ≤ ∫ ω, ρ * consensusEnergy (iidConsensusTrajectory W x₀ ω n) ∂μ :=
              integral_mono hintL ((hint n).const_mul ρ) fun ω ↦
                expected_mixVec_energy_le hpmf hW hρ1 hgap _
        _ = ρ * ∫ ω, consensusEnergy (iidConsensusTrajectory W x₀ ω n) ∂μ :=
              integral_const_mul ρ _
        _ ≤ ρ * (ρ ^ n * consensusEnergy x₀) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (n + 1) * consensusEnergy x₀ := by rw [pow_succ]; ring
  refine ⟨hbd, ae_tendsto_of_expected_energy_geometric havg hint hρ0 hρ1
    (sum_nonneg fun _ _ ↦ sq_nonneg _) hbd⟩

end RandomMarkovConsensus

end OptimizationDynamics.Convergence.Distributed
