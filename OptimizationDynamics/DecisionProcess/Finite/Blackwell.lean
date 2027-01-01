/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Optimality
public import OptimizationDynamics.Probability.FiniteKernelMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial
import OptimizationDynamics.Meta.Provenance

/-!
# Blackwell optimality and multichain average-cost finite MDPs

For a finite-state, finite-action controlled Markov process with bounded one-step costs
(`FiniteAvgMDP S A`, cost-minimization convention matching `FiniteMDP`), we develop the
multichain Laurent expansion, gain/bias evaluation equations, Blackwell optimality, and the
multichain average-cost optimality equations (ACOE) using pure real matrix/operator algebra
with the resolvent parameter `ρ = (1 - γ) / γ > 0`:

1. **Cesàro limiting matrix & deviation (Drazin) matrix**:
   - `cesaroLimit P hP`: unique Cesàro limit `P* = lim_{N → ∞} (1 / N) ∑_{k < N} P^k` of any
     finite row-stochastic matrix `P`, proved unconditionally (no aperiodicity or irreducibility
     assumption) via compactness of `rowStochastic` and uniqueness of cluster points.
   - `deviationMatrix P hP`: `H_P = (1 - P + P*)⁻¹ - P*`, satisfying `P* H_P = H_P P* = 0` and
     `(1 - P) H_P = H_P (1 - P) = 1 - P*`.
2. **Laurent expansion of the discounted resolvent**:
   - `resolvent_laurent_expansion`: for `ρ > 0` with `ρ ‖H_P‖ < 1`,
     `(1 - P + ρ I)⁻¹ = ρ⁻¹ P* + ∑' k, (-ρ)^k H_P^(k+1)` in `(S → ℝ) →L[ℝ] (S → ℝ)`.
   - `policyValue_laurent_expansion`: for `γ = (1 + ρ)⁻¹`,
     `v_γ^π = (1 - γ)⁻¹ g_π + h_π + (1 + ρ) ∑' k, (-ρ)^(k+1) H_P^(k+2) c_π`,
     with `g_π = P* c_π` (gain) and `h_π = H_P c_π` (bias).
3. **Multichain policy evaluation equations**:
   - `multichain_policy_eval_eq` and `multichain_policy_eval_unique`: `(g_π, h_π)` is the unique
     solution of `P g = g`, `g + h = c_π + P h`, `P* h = 0`.
4. **Blackwell optimality & multichain ACOE**:
   - `exists_blackwell_optimal_policy`: every finite MDP admits a deterministic stationary policy
     `f*` that is discount-optimal simultaneously for all `γ ∈ [γ₀, 1)`, proved via Cramer's rule
     and constant sign of nonzero real polynomials near `0⁺`.
   - `blackwell_optimal_implies_multichain_gain_and_bias_optimal`: any Blackwell-optimal policy
     is both multichain gain-optimal and (among gain-optimal policies) bias-optimal.
   - `exists_multichain_acoe_solution`: the gain and bias `(g*, h*)` of a Blackwell-optimal
     deterministic policy satisfy the exact multichain ACOE.

## References

* [puterman1994], Chapters 8–10, for Cesàro limits, Laurent expansions, multichain ACOE, and
  Blackwell optimality.
* [hernandezlerma1996], Chapter 5, for average-cost optimality context.
* Additional canonical sources (`blackwell1962`, `veinott1966`, `veinott1969`, `feinberg2002`)
  are pending addition to `docs/references.bib`.
-/

set_option linter.style.longFile 1600

@[expose] public section

noncomputable section

open Filter Finset Matrix Topology
open scoped NNReal

namespace OptimizationDynamics

/-! ### 1. Markov operators, Cesàro limits, deviation matrices, and Laurent expansion -/

section StochasticLaurent

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Continuous linear Markov operator on `S → ℝ` (with supremum norm) associated to a matrix
`P : Matrix S S ℝ`. -/
def matrixCLM (P : Matrix S S ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  (Matrix.toLin' P).toContinuousLinearMap

@[simp]
lemma matrixCLM_apply (P : Matrix S S ℝ) (x : S → ℝ) (s : S) :
    matrixCLM P x s = P.mulVec x s := rfl

lemma matrixCLM_one : matrixCLM (1 : Matrix S S ℝ) = ContinuousLinearMap.id ℝ (S → ℝ) := by
  ext x s; simp [matrixCLM]

lemma matrixCLM_mul (P Q : Matrix S S ℝ) :
    matrixCLM (P * Q) = (matrixCLM P).comp (matrixCLM Q) := by
  ext x s
  change ((P * Q).mulVec x) s = (P.mulVec (Q.mulVec x)) s
  rw [Matrix.mulVec_mulVec]

lemma matrixCLM_pow (P : Matrix S S ℝ) (k : ℕ) :
    matrixCLM (P ^ k) = (matrixCLM P) ^ k := by
  induction k with
  | zero => exact matrixCLM_one
  | succ k ih =>
    rw [pow_succ, pow_succ, matrixCLM_mul, ih]
    rfl

/-- Inverse of `matrixCLM`, extracting the matrix entries from a continuous linear map. -/
def clmToMatrix (L : (S → ℝ) →L[ℝ] (S → ℝ)) : Matrix S S ℝ :=
  Matrix.toLin'.symm L.toLinearMap

@[simp]
lemma matrixCLM_clmToMatrix (L : (S → ℝ) →L[ℝ] (S → ℝ)) : matrixCLM (clmToMatrix L) = L := by
  ext x s
  change (Matrix.toLin' (Matrix.toLin'.symm L.toLinearMap)) x s = L x s
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp]
lemma clmToMatrix_matrixCLM (P : Matrix S S ℝ) : clmToMatrix (matrixCLM P) = P :=
  Matrix.toLin'.symm_apply_apply P

lemma clmToMatrix_apply (L : (S → ℝ) →L[ℝ] (S → ℝ)) (s t : S) :
    clmToMatrix L s t = L (Pi.single t 1) s := by
  have h := congrArg (fun M : (S → ℝ) →L[ℝ] (S → ℝ) ↦ M (Pi.single t 1) s)
    (matrixCLM_clmToMatrix L)
  rw [matrixCLM_apply] at h
  have hvec : (clmToMatrix L).mulVec (Pi.single t 1) s = clmToMatrix L s t := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  exact hvec.symm.trans h

lemma matrixCLM_opNorm_le_one {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    ‖matrixCLM P‖ ≤ 1 := by
  have hrows := FiniteProbability.matrix_rows_stochastic_iff.mp hP
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun s ↦ ?_
  change |FiniteProbability.expectation (P s) x| ≤ ‖x‖
  exact FiniteProbability.abs_expectation_le (hrows s) fun t ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x t

/-- The `N`-th Cesàro average `(1 / N) ∑_{k < N} P^k` as a continuous linear operator. -/
def cesaroAvgCLM (P : Matrix S S ℝ) (N : ℕ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, (matrixCLM P) ^ k

lemma cesaroAvgCLM_mem_rowStochastic {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {N : ℕ} (hN : 0 < N) :
    clmToMatrix (cesaroAvgCLM P N) ∈ Matrix.rowStochastic ℝ S := by
  rw [FiniteProbability.matrix_rows_stochastic_iff]
  have hrows := FiniteProbability.matrix_rows_stochastic_iff.mp hP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro s
  have hentry (t : S) :
      clmToMatrix (cesaroAvgCLM P N) s t = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (P ^ k) s t := by
    rw [clmToMatrix_apply]
    simp only [cesaroAvgCLM, _root_.smul_apply, _root_.sum_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← matrixCLM_pow, matrixCLM_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [hentry]
    exact mul_nonneg (inv_nonneg.mpr hNpos.le)
      (Finset.sum_nonneg fun k _ ↦ (FiniteProbability.matrix_power_rows_stochastic hrows k s).1 t)
  · simp_rw [hentry, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 : ∑ k ∈ Finset.range N, ∑ t : S, (P ^ k) s t = (N : ℝ) := by
      calc ∑ k ∈ Finset.range N, ∑ t : S, (P ^ k) s t
          = ∑ _k ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦
              (FiniteProbability.matrix_power_rows_stochastic hrows k s).2
        _ = (N : ℝ) := by simp
    rw [hsum1, inv_mul_cancel₀ hNpos.ne']

lemma cesaroAvgCLM_opNorm_le_one {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (N : ℕ) :
    ‖cesaroAvgCLM P N‖ ≤ 1 := by
  by_cases hN : N = 0
  · simp [cesaroAvgCLM, hN]
  · have hmem := cesaroAvgCLM_mem_rowStochastic hP (Nat.pos_of_ne_zero hN)
    rw [← matrixCLM_clmToMatrix (cesaroAvgCLM P N)]
    exact matrixCLM_opNorm_le_one hmem

omit [Fintype S] [DecidableEq S] in
private lemma geom_telescope (L : (S → ℝ) →L[ℝ] (S → ℝ)) (N : ℕ) :
    (1 - L) * (∑ k ∈ Finset.range N, L ^ k) = 1 - L ^ N ∧
    (∑ k ∈ Finset.range N, L ^ k) * (1 - L) = 1 - L ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2]
    constructor
    · rw [sub_mul, one_mul, pow_succ']; abel
    · rw [mul_sub, mul_one, pow_succ]; abel

private lemma tendsto_one_sub_mul_cesaroAvg {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) :
    Tendsto (fun N : ℕ ↦ (1 - matrixCLM P) * cesaroAvgCLM P N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ cesaroAvgCLM P N * (1 - matrixCLM P)) atTop (𝓝 0) := by
  have hbound (N : ℕ) : ‖((N : ℝ)⁻¹) • (1 - (matrixCLM P) ^ N)‖ ≤ (2 : ℝ) * (N : ℝ)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hpow : ‖(matrixCLM P) ^ N‖ ≤ 1 := by
      rw [← matrixCLM_pow]
      exact matrixCLM_opNorm_le_one
        ((Matrix.rowStochastic ℝ S).pow_mem hP N)
    have h1 : ‖(1 : (S → ℝ) →L[ℝ] (S → ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hsub : ‖1 - (matrixCLM P) ^ N‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
  have hzero : Tendsto (fun N : ℕ ↦ (2 : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hinv.const_mul (2 : ℝ)
  have htend : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) • (1 - (matrixCLM P) ^ N)) atTop (𝓝 0) :=
    squeeze_zero_norm hbound hzero
  constructor
  · refine htend.congr fun N ↦ ?_
    simp only [cesaroAvgCLM, mul_smul_comm, (geom_telescope (matrixCLM P) N).1]
  · refine htend.congr fun N ↦ ?_
    simp only [cesaroAvgCLM, smul_mul_assoc, (geom_telescope (matrixCLM P) N).2]

/-- Existence and uniqueness of the Cesàro limiting matrix `P* = lim (1 / N) ∑_{k < N} P^k`
for every finite row-stochastic matrix `P` (without irreducibility or aperiodicity).
Adapted from [puterman1994]; differs from the cited statement in formalization scope. -/
@[main_result, cite puterman1994 "Theorem A.1, Cesaro limit of stochastic matrices"
  (relation := adapted)]
theorem exists_unique_cesaroLimit {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    ∃ Q : (S → ℝ) →L[ℝ] (S → ℝ),
      Tendsto (cesaroAvgCLM P) atTop (𝓝 Q) ∧
      clmToMatrix Q ∈ Matrix.rowStochastic ℝ S ∧
      matrixCLM P * Q = Q ∧ Q * matrixCLM P = Q ∧ Q * Q = Q := by
  let B : Set ((S → ℝ) →L[ℝ] (S → ℝ)) := Metric.closedBall 0 1
  have hB_comp : IsCompact B := isCompact_closedBall 0 1
  have hmem : ∀ N, cesaroAvgCLM P N ∈ B := fun N ↦ by
    simpa [B, Metric.mem_closedBall, dist_zero_right] using cesaroAvgCLM_opNorm_le_one hP N
  have hcluster_prop : ∀ Q : (S → ℝ) →L[ℝ] (S → ℝ),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ cesaroAvgCLM P (φ m)) atTop (𝓝 Q)) →
      matrixCLM P * Q = Q ∧ Q * matrixCLM P = Q ∧
      clmToMatrix Q ∈ Matrix.rowStochastic ℝ S := by
    rintro Q ⟨φ, hφ_mono, hφ_lim⟩
    have hL : (1 - matrixCLM P) * Q = 0 := by
      have h1 : Tendsto (fun m ↦ (1 - matrixCLM P) * cesaroAvgCLM P (φ m)) atTop
          (𝓝 ((1 - matrixCLM P) * Q)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp hφ_lim
      have h2 := (tendsto_one_sub_mul_cesaroAvg hP).1.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hR : Q * (1 - matrixCLM P) = 0 := by
      have h1 : Tendsto (fun m ↦ cesaroAvgCLM P (φ m) * (1 - matrixCLM P)) atTop
          (𝓝 (Q * (1 - matrixCLM P))) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.comp hφ_lim
      have h2 := (tendsto_one_sub_mul_cesaroAvg hP).2.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hPQ : matrixCLM P * Q = Q := by
      have := hL; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
    have hQP : Q * matrixCLM P = Q := by
      have := hR; rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm
    have hstoch : clmToMatrix Q ∈ Matrix.rowStochastic ℝ S := by
      rw [FiniteProbability.matrix_rows_stochastic_iff]
      intro s
      have he (t : S) : Tendsto (fun m ↦ clmToMatrix (cesaroAvgCLM P (φ m)) s t) atTop
          (𝓝 (clmToMatrix Q s t)) := by
        simp_rw [clmToMatrix_apply]
        exact ((continuous_apply s).comp
          (ContinuousLinearMap.apply ℝ (S → ℝ)
            (Pi.single t 1)).continuous).continuousAt.tendsto.comp hφ_lim
      refine ⟨fun t ↦ ge_of_tendsto (he t) (Eventually.of_forall fun m ↦ ?_), ?_⟩
      · by_cases h0 : φ m = 0
        · simp [cesaroAvgCLM, h0, clmToMatrix_apply]
        · exact (FiniteProbability.matrix_rows_stochastic_iff.mp
            (cesaroAvgCLM_mem_rowStochastic hP (Nat.pos_of_ne_zero h0)) s).1 t
      · have hsum_lim : Tendsto (fun m ↦ ∑ t : S, clmToMatrix (cesaroAvgCLM P (φ m)) s t) atTop
            (𝓝 (∑ t : S, clmToMatrix Q s t)) :=
          tendsto_finsetSum _ fun t _ ↦ he t
        have hsum_one : Tendsto (fun m ↦ ∑ t : S, clmToMatrix (cesaroAvgCLM P (φ m)) s t) atTop
            (𝓝 1) := tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hpos : 0 < φ m := lt_of_lt_of_le Nat.zero_lt_one (hm.trans (hφ_mono.id_le m))
          exact (FiniteProbability.matrix_rows_stochastic_iff.mp
            (cesaroAvgCLM_mem_rowStochastic hP hpos) s).2.symm)
        exact tendsto_nhds_unique hsum_lim hsum_one
    exact ⟨hPQ, hQP, hstoch⟩
  obtain ⟨Q, _, φ, hφ_mono, hφ_lim⟩ := hB_comp.tendsto_subseq hmem
  obtain ⟨hPQ, hQP, hQ_stoch⟩ := hcluster_prop Q ⟨φ, hφ_mono, hφ_lim⟩
  have hQ_pow : ∀ k : ℕ, (matrixCLM P) ^ k * Q = Q ∧ Q * (matrixCLM P) ^ k = Q := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · rw [pow_succ, mul_assoc, hPQ, ih.1]
      · rw [pow_succ', ← mul_assoc, hQP, ih.2]
  have hcesaro_Q : ∀ N : ℕ, 0 < N → cesaroAvgCLM P N * Q = Q ∧ Q * cesaroAvgCLM P N = Q := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    constructor
    · simp only [cesaroAvgCLM, smul_mul_assoc, Finset.sum_mul, (hQ_pow _).1,
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hNpos.ne', one_smul]
    · simp only [cesaroAvgCLM, mul_smul_comm, Finset.mul_sum, (hQ_pow _).2,
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hNpos.ne', one_smul]
  have hQ_idem : Q * Q = Q := by
    have h1 : Tendsto (fun m ↦ cesaroAvgCLM P (φ m) * Q) atTop (𝓝 (Q * Q)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun m ↦ cesaroAvgCLM P (φ m) * Q) atTop (𝓝 Q) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with m hm
        exact ((hcesaro_Q (φ m)
          (lt_of_lt_of_le Nat.zero_lt_one (hm.trans (hφ_mono.id_le m)))).1).symm)
    exact tendsto_nhds_unique h1 h2
  have hfull : Tendsto (cesaroAvgCLM P) atTop (𝓝 Q) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose ψ hψ_ge hψ_dist using fun n : ℕ ↦ hbad n
    have hex_mono : ∃ σ : ℕ → ℕ, StrictMono (ψ ∘ σ) := by
      let σ : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ ψ prev + 1) k
      refine ⟨σ, strictMono_nat_of_lt_succ fun k ↦ ?_⟩
      have := hψ_ge (ψ (σ k) + 1)
      dsimp only [Function.comp_apply, σ] at this ⊢
      omega
    obtain ⟨σ, hσ_mono⟩ := hex_mono
    obtain ⟨R, _, τ, hτ_mono, hτ_lim⟩ := hB_comp.tendsto_subseq (fun k ↦ hmem (ψ (σ k)))
    have hsub_mono : StrictMono (ψ ∘ σ ∘ τ) := hσ_mono.comp hτ_mono
    obtain ⟨hPR, _, _⟩ := hcluster_prop R ⟨ψ ∘ σ ∘ τ, hsub_mono, hτ_lim⟩
    have hR_pow : ∀ k : ℕ, (matrixCLM P) ^ k * R = R := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hPR, ih]
    have hQR_eq_R : Q * R = R := by
      have h1 : Tendsto (fun m ↦ cesaroAvgCLM P (φ m) * R) atTop (𝓝 (Q * R)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.comp hφ_lim
      have h2 : Tendsto (fun m ↦ cesaroAvgCLM P (φ m) * R) atTop (𝓝 R) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hpos : 0 < φ m := lt_of_lt_of_le Nat.zero_lt_one (hm.trans (hφ_mono.id_le m))
          have hNpos : (0 : ℝ) < φ m := Nat.cast_pos.mpr hpos
          symm
          simp only [cesaroAvgCLM, smul_mul_assoc, Finset.sum_mul, hR_pow,
            Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ hNpos.ne', one_smul])
      exact tendsto_nhds_unique h1 h2
    have hQR_eq_Q : Q * R = Q := by
      have h1 : Tendsto (fun m ↦ Q * cesaroAvgCLM P (ψ (σ (τ m)))) atTop (𝓝 (Q * R)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp hτ_lim
      have h2 : Tendsto (fun m ↦ Q * cesaroAvgCLM P (ψ (σ (τ m)))) atTop (𝓝 Q) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hpos : 0 < ψ (σ (τ m)) :=
            lt_of_lt_of_le Nat.zero_lt_one (hm.trans (hsub_mono.id_le m))
          exact ((hcesaro_Q _ hpos).2).symm)
      exact tendsto_nhds_unique h1 h2
    have hRQ : R = Q := hQR_eq_R.symm.trans hQR_eq_Q
    rw [hRQ] at hτ_lim
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hτ_lim ε hε
    exact not_lt_of_ge (hψ_dist (σ (τ m))) (hm m le_rfl)
  exact ⟨Q, hfull, hQ_stoch, hPQ, hQP, hQ_idem⟩

/-- The unique Cesàro limiting operator `P* : (S → ℝ) →L[ℝ] (S → ℝ)`. -/
def cesaroLimitCLM (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) :
    (S → ℝ) →L[ℝ] (S → ℝ) :=
  (exists_unique_cesaroLimit hP).choose

/-- The unique Cesàro limiting stochastic matrix `P*`. -/
def cesaroLimit (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) : Matrix S S ℝ :=
  clmToMatrix (cesaroLimitCLM P hP)

theorem cesaroLimitCLM_spec {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    Tendsto (cesaroAvgCLM P) atTop (𝓝 (cesaroLimitCLM P hP)) ∧
    cesaroLimit P hP ∈ Matrix.rowStochastic ℝ S ∧
    matrixCLM P * cesaroLimitCLM P hP = cesaroLimitCLM P hP ∧
    cesaroLimitCLM P hP * matrixCLM P = cesaroLimitCLM P hP ∧
    cesaroLimitCLM P hP * cesaroLimitCLM P hP = cesaroLimitCLM P hP :=
  (exists_unique_cesaroLimit hP).choose_spec

/-- Invertibility of `I - P + P*` for every finite row-stochastic matrix `P`. -/
theorem isUnit_fundamentalOp {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    IsUnit (1 - matrixCLM P + cesaroLimitCLM P hP) := by
  let L := 1 - matrixCLM P + cesaroLimitCLM P hP
  obtain ⟨hlim, _, _, hPstarP, hPstar2⟩ := cesaroLimitCLM_spec hP
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change L x = 0 at hx
    have hPstar_x : cesaroLimitCLM P hP x = 0 := by
      have h := congrArg (cesaroLimitCLM P hP) hx
      simp only [map_zero] at h
      have hmul : cesaroLimitCLM P hP * L = cesaroLimitCLM P hP := by
        dsimp only [L]
        rw [mul_add, mul_sub, mul_one, hPstarP, hPstar2, sub_self, zero_add]
      change (cesaroLimitCLM P hP * L) x = 0 at h
      rwa [hmul] at h
    have hPx : matrixCLM P x = x := by
      change x - matrixCLM P x + cesaroLimitCLM P hP x = 0 at hx
      rw [hPstar_x, add_zero, sub_eq_zero] at hx
      exact hx.symm
    have hpow_x : ∀ k : ℕ, ((matrixCLM P) ^ k) x = x := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change matrixCLM P (((matrixCLM P) ^ k) x) = x
        rw [ih, hPx]
    have hces_x : Tendsto (fun N : ℕ ↦ cesaroAvgCLM P N x) atTop (𝓝 x) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        simp only [cesaroAvgCLM, _root_.smul_apply, _root_.sum_apply,
          hpow_x, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hNpos.ne', one_smul])
    have hlim_x : Tendsto (fun N : ℕ ↦ cesaroAvgCLM P N x) atTop (𝓝 (cesaroLimitCLM P hP x)) :=
      (ContinuousLinearMap.apply ℝ (S → ℝ) x).continuous.continuousAt.tendsto.comp hlim
    exact (tendsto_nhds_unique hces_x hlim_x).trans hPstar_x
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (S → ℝ) ≃L[ℝ] (S → ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨⟨L, e.symm.toContinuousLinearMap,
    by ext x s; exact congrFun (e.apply_symm_apply x) s,
    by ext x s; exact congrFun (e.symm_apply_apply x) s⟩, rfl⟩

/-- The fundamental operator `Z_P = (I - P + P*)⁻¹`. -/
def fundamentalCLM (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) :
    (S → ℝ) →L[ℝ] (S → ℝ) :=
  Ring.inverse (1 - matrixCLM P + cesaroLimitCLM P hP)

/-- The Drazin / deviation operator `H_P = (I - P + P*)⁻¹ - P*`. -/
def deviationCLM (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) :
    (S → ℝ) →L[ℝ] (S → ℝ) :=
  fundamentalCLM P hP - cesaroLimitCLM P hP

/-- Fundamental algebraic identities for `H_P` and `P*`. -/
theorem deviationCLM_spec {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    cesaroLimitCLM P hP * deviationCLM P hP = 0 ∧
    deviationCLM P hP * cesaroLimitCLM P hP = 0 ∧
    (1 - matrixCLM P) * deviationCLM P hP = 1 - cesaroLimitCLM P hP ∧
    deviationCLM P hP * (1 - matrixCLM P) = 1 - cesaroLimitCLM P hP := by
  let L := 1 - matrixCLM P + cesaroLimitCLM P hP
  let Pstar := cesaroLimitCLM P hP
  let Z := fundamentalCLM P hP
  have hunit : IsUnit L := isUnit_fundamentalOp hP
  have hLZ : L * Z = 1 := Ring.mul_inverse_cancel L hunit
  have hZL : Z * L = 1 := Ring.inverse_mul_cancel L hunit
  obtain ⟨_, _, hPPstar, hPstarP, hPstar2⟩ := cesaroLimitCLM_spec hP
  have hPstar_L : Pstar * L = Pstar := by
    dsimp only [L, Pstar]; rw [mul_add, mul_sub, mul_one, hPstarP, hPstar2, sub_self, zero_add]
  have hL_Pstar : L * Pstar = Pstar := by
    dsimp only [L, Pstar]; rw [add_mul, sub_mul, one_mul, hPPstar, hPstar2, sub_self, zero_add]
  have hPstar_Z : Pstar * Z = Pstar := by
    calc Pstar * Z = (Pstar * L) * Z := by rw [hPstar_L]
      _ = Pstar * (L * Z) := mul_assoc _ _ _
      _ = Pstar := by rw [hLZ, mul_one]
  have hZ_Pstar : Z * Pstar = Pstar := by
    calc Z * Pstar = Z * (L * Pstar) := by rw [hL_Pstar]
      _ = (Z * L) * Pstar := (mul_assoc _ _ _).symm
      _ = Pstar := by rw [hZL, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Pstar * (Z - Pstar) = 0
    rw [mul_sub, hPstar_Z, hPstar2, sub_self]
  · change (Z - Pstar) * Pstar = 0
    rw [sub_mul, hZ_Pstar, hPstar2, sub_self]
  · change (1 - matrixCLM P) * (Z - Pstar) = 1 - Pstar
    have h1 : (1 - matrixCLM P) * (Z - Pstar) = L * (Z - Pstar) := by
      dsimp only [L]
      rw [add_mul, show Pstar * (Z - Pstar) = 0 by rw [mul_sub, hPstar_Z, hPstar2, sub_self],
        add_zero]
    rw [h1, mul_sub, hLZ, hL_Pstar]
  · change (Z - Pstar) * (1 - matrixCLM P) = 1 - Pstar
    have h1 : (Z - Pstar) * (1 - matrixCLM P) = (Z - Pstar) * L := by
      dsimp only [L]
      rw [mul_add, show (Z - Pstar) * Pstar = 0 by rw [sub_mul, hZ_Pstar, hPstar2, sub_self],
        add_zero]
    rw [h1, sub_mul, hZL, hPstar_L]

/-- **Exact Laurent expansion of the discounted resolvent `(I - P + ρ I)⁻¹`** for `ρ > 0` with
`ρ * ‖H_P‖ < 1`:
`(I - P + ρ I)⁻¹ = ρ⁻¹ P* + ∑' k, (-ρ)^k H_P^(k+1)`.
Adapted from [puterman1994]; differs from the cited statement in formalization scope. -/
@[main_result, cite puterman1994 "Theorem 8.2.3, Laurent series expansion" (relation := adapted)]
theorem resolvent_laurent_expansion {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ * ‖deviationCLM P hP‖ < 1) :
    let H := deviationCLM P hP
    let Pstar := cesaroLimitCLM P hP
    let L := ρ⁻¹ • Pstar + ∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)
    (1 - matrixCLM P + ρ • (1 : (S → ℝ) →L[ℝ] (S → ℝ))) * L = 1 ∧
    L * (1 - matrixCLM P + ρ • (1 : (S → ℝ) →L[ℝ] (S → ℝ))) = 1 := by
  intro H Pstar L
  obtain ⟨hPstarH, hHPstar, h1PH, hH1P⟩ := deviationCLM_spec hP
  obtain ⟨_, _, hPPstar, hPstarP, _⟩ := cesaroLimitCLM_spec hP
  have hnorm_lt : ‖(-ρ) • H‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ]
    exact hsmall
  let G : (S → ℝ) →L[ℝ] (S → ℝ) := ∑' k : ℕ, ((-ρ) • H) ^ k
  have hsumG : Summable (fun k : ℕ ↦ ((-ρ) • H) ^ k) := summable_geometric_of_norm_lt_one hnorm_lt
  have hG_left : (1 + ρ • H) * G = 1 := by
    have hlim : Tendsto (fun N : ℕ ↦ (1 - ((-ρ) • H)) *
        ∑ k ∈ Finset.range N, ((-ρ) • H) ^ k) atTop (𝓝 ((1 - ((-ρ) • H)) * G)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hsumG.hasSum.tendsto_sum_nat
    have hpow : Tendsto (fun N : ℕ ↦ 1 - ((-ρ) • H) ^ N) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt)
    have htel : (fun N : ℕ ↦ (1 - ((-ρ) • H)) * ∑ k ∈ Finset.range N, ((-ρ) • H) ^ k) =
        fun N : ℕ ↦ 1 - ((-ρ) • H) ^ N := funext fun N ↦ (geom_telescope ((-ρ) • H) N).1
    rw [htel] at hlim
    have heq := tendsto_nhds_unique hlim hpow
    have hsub : (1 : (S → ℝ) →L[ℝ] (S → ℝ)) - ((-ρ) • H) = 1 + ρ • H := by
      rw [neg_smul, sub_neg_eq_add]
    rwa [hsub] at heq
  have hG_right : G * (1 + ρ • H) = 1 := by
    have hlim : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, ((-ρ) • H) ^ k) *
        (1 - ((-ρ) • H))) atTop (𝓝 (G * (1 - ((-ρ) • H)))) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp hsumG.hasSum.tendsto_sum_nat
    have hpow : Tendsto (fun N : ℕ ↦ 1 - ((-ρ) • H) ^ N) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt)
    have htel : (fun N : ℕ ↦ (∑ k ∈ Finset.range N, ((-ρ) • H) ^ k) * (1 - ((-ρ) • H))) =
        fun N : ℕ ↦ 1 - ((-ρ) • H) ^ N := funext fun N ↦ (geom_telescope ((-ρ) • H) N).2
    rw [htel] at hlim
    have heq := tendsto_nhds_unique hlim hpow
    have hsub : (1 : (S → ℝ) →L[ℝ] (S → ℝ)) - ((-ρ) • H) = 1 + ρ • H := by
      rw [neg_smul, sub_neg_eq_add]
    rwa [hsub] at heq
  have hsum_eq : ∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1) = H * G := by
    have heq : (fun k : ℕ ↦ (-ρ) ^ k • H ^ (k + 1)) = fun k ↦ H * ((-ρ) • H) ^ k := by
      ext k
      rw [smul_pow, mul_smul_comm, ← pow_succ']
    rw [heq]
    exact hsumG.tsum_mul_left H
  have hsum_eq' : ∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1) = G * H := by
    have heq : (fun k : ℕ ↦ (-ρ) ^ k • H ^ (k + 1)) = fun k ↦ ((-ρ) • H) ^ k * H := by
      ext k
      rw [smul_pow, smul_mul_assoc, ← pow_succ]
    rw [heq]
    exact hsumG.tsum_mul_right H
  have hPG : Pstar * G = Pstar := by
    have hterm : ∀ k : ℕ, Pstar * ((-ρ) • H) ^ k = if k = 0 then Pstar else 0 := fun k ↦ by
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ', ← mul_assoc,
          show Pstar * ((-ρ) • H) = 0 by rw [mul_smul_comm, hPstarH, smul_zero],
          zero_mul]
        simp
    change Pstar * ∑' k : ℕ, ((-ρ) • H) ^ k = Pstar
    rw [← hsumG.tsum_mul_left Pstar, tsum_eq_single 0]
    · simp
    · intro k hk
      rw [hterm k, ite_eq_right hk]
  have hGP : G * Pstar = Pstar := by
    have hterm : ∀ k : ℕ, ((-ρ) • H) ^ k * Pstar = if k = 0 then Pstar else 0 := fun k ↦ by
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, mul_assoc,
          show ((-ρ) • H) * Pstar = 0 by rw [smul_mul_assoc, hHPstar, smul_zero],
          mul_zero]
        simp
    change (∑' k : ℕ, ((-ρ) • H) ^ k) * Pstar = Pstar
    rw [← hsumG.tsum_mul_right Pstar, tsum_eq_single 0]
    · simp
    · intro k hk
      rw [hterm k, ite_eq_right hk]
  have hL_fac_R : L = (ρ⁻¹ • Pstar + H) * G := by
    dsimp only [L]
    rw [add_mul, smul_mul_assoc, hPG, hsum_eq]
  have hL_fac_L : L = G * (ρ⁻¹ • Pstar + H) := by
    dsimp only [L]
    rw [mul_add, mul_smul_comm, hGP, hsum_eq']
  have hcore_R : (1 - matrixCLM P + ρ • 1) * (ρ⁻¹ • Pstar + H) = 1 + ρ • H := by
    rw [add_mul, mul_add, mul_add, mul_smul_comm,
      show (1 - matrixCLM P) * Pstar = 0 by rw [sub_mul, one_mul, hPPstar, sub_self],
      smul_zero, zero_add, h1PH, smul_mul_assoc, one_mul, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul, smul_mul_assoc, one_mul]
    abel
  have hcore_L : (ρ⁻¹ • Pstar + H) * (1 - matrixCLM P + ρ • 1) = 1 + ρ • H := by
    rw [add_mul, mul_add, mul_add, smul_mul_assoc,
      show Pstar * (1 - matrixCLM P) = 0 by rw [mul_sub, mul_one, hPstarP, sub_self],
      smul_zero, zero_add, hH1P, mul_smul_comm, mul_one, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul, mul_smul_comm, mul_one]
    abel
  constructor
  · rw [hL_fac_R, ← mul_assoc, hcore_R, hG_left]
  · rw [hL_fac_L, mul_assoc, hcore_L, hG_right]

/-- Invertibility of `I - P + ρ I` for every `ρ > 0` and row-stochastic matrix `P`. -/
theorem isUnit_one_sub_add_smul {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (1 - matrixCLM P + ρ • (1 : (S → ℝ) →L[ℝ] (S → ℝ))) := by
  let L := 1 - matrixCLM P + ρ • (1 : (S → ℝ) →L[ℝ] (S → ℝ))
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change L x = 0 at hx
    have hPx : matrixCLM P x = (1 + ρ) • x := by
      change x - matrixCLM P x + ρ • x = 0 at hx
      rw [add_smul, one_smul]
      exact (eq_of_sub_eq_zero (by rw [← hx]; abel)).symm
    have hnorm : (1 + ρ) * ‖x‖ ≤ ‖x‖ := by
      calc (1 + ρ) * ‖x‖ = ‖(1 + ρ) • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ = ‖matrixCLM P x‖ := by rw [← hPx]
        _ ≤ ‖matrixCLM P‖ * ‖x‖ := (matrixCLM P).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (matrixCLM_opNorm_le_one hP) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg x))
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (S → ℝ) ≃L[ℝ] (S → ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨⟨L, e.symm.toContinuousLinearMap,
    by ext x s; exact congrFun (e.apply_symm_apply x) s,
    by ext x s; exact congrFun (e.symm_apply_apply x) s⟩, rfl⟩

/-- Invertibility of the real matrix `1 - P + ρ • 1` for every `ρ > 0`. -/
theorem det_one_sub_add_smul_ne_zero {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ((1 : Matrix S S ℝ) - P + ρ • (1 : Matrix S S ℝ)).det ≠ 0 := by
  have hu := isUnit_one_sub_add_smul hP hρ
  let M : Matrix S S ℝ := 1 - P + ρ • 1
  have hto : matrixCLM M = 1 - matrixCLM P + ρ • 1 := by
    ext x s
    simp [M, matrixCLM_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hinj : Function.Injective (Matrix.toLin' M) := by
    intro x y hxy
    have h1 : matrixCLM M x = matrixCLM M y := hxy
    rw [hto] at h1
    obtain ⟨u, hu_eq⟩ := hu
    let uinv : (S → ℝ) →L[ℝ] (S → ℝ) := (u⁻¹ : ((S → ℝ) →L[ℝ] (S → ℝ))ˣ).val
    have h3 : (uinv * u.val) x = (uinv * u.val) y := by
      change uinv (u.val x) = uinv (u.val y)
      rw [hu_eq]
      exact congrArg uinv h1
    have hinv_mul : uinv * u.val = 1 := Units.inv_mul u
    rw [hinv_mul] at h3
    exact h3
  have hunitM : IsUnit M := by
    have hbij : Function.Bijective (Matrix.toLin' M) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
    let N : Matrix S S ℝ := Matrix.toLin'.symm e.symm.toLinearMap
    have hMN : M * N = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun x ↦ ?_
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      have hN : Matrix.toLin' N = e.symm.toLinearMap := Matrix.toLin'.apply_symm_apply _
      rw [hN]
      exact e.apply_symm_apply x
    have hNM : N * M = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun x ↦ ?_
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      have hN : Matrix.toLin' N = e.symm.toLinearMap := Matrix.toLin'.apply_symm_apply _
      rw [hN]
      exact e.symm_apply_apply x
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hunitM)

private lemma polynomial_continuous_eval (p : Polynomial ℝ) :
    Continuous (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have heq : (fun x : ℝ ↦ (p + q).eval x) = fun x ↦ p.eval x + q.eval x :=
      funext fun x ↦ Polynomial.eval_add
    rw [heq]
    exact ihp.add ihq
  | monomial n a =>
    have heq : (fun x : ℝ ↦ (Polynomial.monomial n a).eval x) = fun x ↦ a * x ^ n :=
      funext fun x ↦ Polynomial.eval_monomial
    rw [heq]
    exact continuous_const.mul (continuous_pow n)

/-- Any nonzero real polynomial has constant strict sign on some interval `(0, ε)`. -/
private lemma polynomial_constant_sign_near_zero_pos (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∃ ε > 0, (∀ ρ ∈ Set.Ioo 0 ε, 0 < p.eval ρ) ∨ (∀ ρ ∈ Set.Ioo 0 ε, p.eval ρ < 0) := by
  have hp_cont : Continuous (fun x : ℝ ↦ p.eval x) := polynomial_continuous_eval p
  let posRoots : Finset ℝ := p.roots.toFinset.filter (fun r ↦ 0 < r)
  let ε : ℝ := if h : posRoots.Nonempty then posRoots.min' h else 1
  have hε : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem posRoots h)).2
    · exact one_pos
  have hne : ∀ ρ ∈ Set.Ioo 0 ε, p.eval ρ ≠ 0 := by
    intro ρ hρ hzero
    have hmem : ρ ∈ posRoots := by
      simp only [posRoots, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp,
        Polynomial.IsRoot.def]
      exact ⟨hzero, hρ.1⟩
    have hnonempty : posRoots.Nonempty := ⟨ρ, hmem⟩
    have hle : ε ≤ ρ := by
      simp only [ε, hnonempty, ↓reduceDIte]
      exact Finset.min'_le posRoots ρ hmem
    linarith [hρ.2]
  have hmid_ne : p.eval (ε / 2) ≠ 0 := hne (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
  refine ⟨ε, hε, ?_⟩
  rcases lt_or_gt_of_ne hmid_ne with hneg | hpos
  · right
    intro ρ hρ
    by_contra hge
    push Not at hge
    have hpos' : 0 < p.eval ρ := lt_of_le_of_ne hge (hne ρ hρ).symm
    by_cases hle : ρ ≤ ε / 2
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle hp_cont.continuousOn ⟨hneg.le, hpos'.le⟩
      exact hne c ⟨lt_of_lt_of_le hρ.1 hc.1, lt_of_le_of_lt hc.2 (half_lt_self hε)⟩ hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc (le_of_not_ge hle) hp_cont.continuousOn
        ⟨hneg.le, hpos'.le⟩
      exact hne c ⟨lt_of_lt_of_le (half_pos hε) hc.1, lt_of_le_of_lt hc.2 hρ.2⟩ hce
  · left
    intro ρ hρ
    by_contra hle
    push Not at hle
    have hneg' : p.eval ρ < 0 := lt_of_le_of_ne hle (hne ρ hρ)
    by_cases hle' : ρ ≤ ε / 2
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle' hp_cont.continuousOn ⟨hneg'.le, hpos.le⟩
      exact hne c ⟨lt_of_lt_of_le hρ.1 hc.1, lt_of_le_of_lt hc.2 (half_lt_self hε)⟩ hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' (le_of_not_ge hle') hp_cont.continuousOn
        ⟨hneg'.le, hpos.le⟩
      exact hne c ⟨lt_of_lt_of_le (half_pos hε) hc.1, lt_of_le_of_lt hc.2 hρ.2⟩ hce

/-- For a row-stochastic matrix `P`, the real polynomial `ρ ↦ det(1 - P + ρ • 1)` is strictly
positive for all `ρ > 0`. -/
private lemma det_poly_pos_of_pos {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ((1 : Matrix S S ℝ) - P + ρ • (1 : Matrix S S ℝ)).det := by
  let f : ℝ → ℝ := fun r ↦ ((1 : Matrix S S ℝ) - P + r • (1 : Matrix S S ℝ)).det
  have hdet_cont : Continuous (Matrix.det : Matrix S S ℝ → ℝ) := by
    have heq : (Matrix.det : Matrix S S ℝ → ℝ) = fun M ↦
        ∑ σ : Equiv.Perm S, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : S, M (σ i) i := by
      ext M
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    fun_prop
  have hf_cont : Continuous f :=
    hdet_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hf_ne : ∀ r > 0, f r ≠ 0 := fun r hr ↦ det_one_sub_add_smul_ne_zero hP hr
  have hlim : Tendsto (fun r : ℝ ↦ ((1 : Matrix S S ℝ) + r⁻¹ • ((1 : Matrix S S ℝ) - P)).det)
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have hmat : Tendsto (fun r : ℝ ↦ (1 : Matrix S S ℝ) + r⁻¹ • ((1 : Matrix S S ℝ) - P))
        atTop (𝓝 (1 : Matrix S S ℝ)) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := (1 : Matrix S S ℝ))).add
          (hinv.smul_const ((1 : Matrix S S ℝ) - P))
    have h := hdet_cont.continuousAt.tendsto.comp hmat
    rw [Matrix.det_one] at h
    exact h
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  let r₀ : ℝ := max (max R ρ) 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpos_r₀ : 0 < f r₀ := by
    have hclose := hR r₀ ((le_max_left R ρ).trans (le_max_left _ _))
    rw [Real.dist_eq] at hclose
    have hdet_pos : 0 < ((1 : Matrix S S ℝ) + r₀⁻¹ • ((1 : Matrix S S ℝ) - P)).det := by
      linarith [(abs_lt.mp hclose).1]
    have hscale : (1 : Matrix S S ℝ) - P + r₀ • (1 : Matrix S S ℝ) =
        r₀ • ((1 : Matrix S S ℝ) + r₀⁻¹ • ((1 : Matrix S S ℝ) - P)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul, add_comm]
    change 0 < ((1 : Matrix S S ℝ) - P + r₀ • (1 : Matrix S S ℝ)).det
    rw [hscale, Matrix.det_smul]
    exact mul_pos (pow_pos hr₀_pos _) hdet_pos
  by_contra hle
  push Not at hle
  have hneg : f ρ < 0 := lt_of_le_of_ne hle (hf_ne ρ hρ)
  have hρ_le : ρ ≤ r₀ := (le_max_right R ρ).trans (le_max_left _ _)
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hρ_le hf_cont.continuousOn ⟨hneg.le, hpos_r₀.le⟩
  exact hf_ne c (lt_of_lt_of_le hρ hc.1) hce

end StochasticLaurent

/-! ### 2. Finite multichain average-cost MDPs, gain, bias, and Laurent value expansion -/

/-- A discount-free finite-state, finite-action MDP in cost-minimization form. -/
structure FiniteAvgMDP (S : Type*) (A : S → Type*) [Fintype S] extends
    FiniteControlledProcess S A where
  /-- One-step expected cost `c(s, a)`. -/
  cost : (s : S) → A s → ℝ

namespace FiniteAvgMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [DecidableEq S]
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] (M : FiniteAvgMDP S A)

/-- Attach a discount factor `γ ∈ [0, 1)` to obtain a `FiniteMDP`. -/
def withDiscount (γ : NNReal) (hγ : γ < 1) : FiniteMDP S A where
  toFiniteControlledProcess := M.toFiniteControlledProcess
  cost := M.cost
  discount := γ
  discount_lt_one := hγ

/-- Transition matrix `P_π` induced by a stationary randomized policy `π`. -/
def policyMatrix (π : StationaryPolicy S A) : Matrix S S ℝ :=
  fun s t ↦ M.policyTransition π s t

omit [∀ s, Nonempty (A s)] in
lemma policyMatrix_mem_rowStochastic (π : StationaryPolicy S A) :
    M.policyMatrix π ∈ Matrix.rowStochastic ℝ S :=
  FiniteProbability.matrix_rows_stochastic_iff.mpr (M.policyTransition_mem π)

/-- Expected one-step cost vector `c_π(s) = E_{a ~ π(s)}[c(s, a)]`. -/
def policyCost (π : StationaryPolicy S A) : S → ℝ :=
  fun s ↦ FiniteProbability.expectation (π s).1 (M.cost s)

/-- Multichain policy gain vector `g_π = P_π* c_π`. -/
def policyGain (π : StationaryPolicy S A) : S → ℝ :=
  cesaroLimitCLM (M.policyMatrix π) (M.policyMatrix_mem_rowStochastic π) (M.policyCost π)

/-- Multichain policy bias vector `h_π = H_{P_π} c_π`. -/
def policyBias (π : StationaryPolicy S A) : S → ℝ :=
  deviationCLM (M.policyMatrix π) (M.policyMatrix_mem_rowStochastic π) (M.policyCost π)

omit [∀ s, Nonempty (A s)] in
/-- Exact discounted Bellman equation in matrix-operator form:
`(I - P_π + ρ I) ((1 + ρ)⁻¹ v_γ^π) = c_π` for `γ = (1 + ρ)⁻¹`. -/
lemma policyValue_resolvent_eq (π : StationaryPolicy S A) {γ : NNReal} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let ρ : ℝ := (1 - (γ : ℝ)) / (γ : ℝ)
    (1 - matrixCLM (M.policyMatrix π) + ρ • (1 : (S → ℝ) →L[ℝ] (S → ℝ)))
      ((γ : ℝ) • (M.withDiscount γ hγ1).policyValue π) = M.policyCost π := by
  intro ρ
  have hγpos : (0 : ℝ) < (γ : ℝ) := hγ0
  have hfix := (M.withDiscount γ hγ1).policyValue_fixed π
  funext s
  have hs := congrFun hfix s
  change FiniteProbability.expectation (π s).1
      (M.cost s + fun a ↦ (γ : ℝ) *
        FiniteProbability.expectation (M.transition s a)
          ((M.withDiscount γ hγ1).policyValue π)) =
    (M.withDiscount γ hγ1).policyValue π s at hs
  rw [FiniteProbability.expectation_add, FiniteProbability.expectation_mul] at hs
  have hmix : FiniteProbability.expectation (π s).1
      (fun a ↦ FiniteProbability.expectation (M.transition s a)
        ((M.withDiscount γ hγ1).policyValue π)) =
      matrixCLM (M.policyMatrix π) ((M.withDiscount γ hγ1).policyValue π) s := by
    rw [← FiniteProbability.expectation_mix]; rfl
  rw [hmix] at hs
  change (γ : ℝ) * (M.withDiscount γ hγ1).policyValue π s -
      matrixCLM (M.policyMatrix π) ((γ : ℝ) • (M.withDiscount γ hγ1).policyValue π) s +
      ρ * ((γ : ℝ) * (M.withDiscount γ hγ1).policyValue π s) = M.policyCost π s
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hρg : ρ * (γ : ℝ) = 1 - (γ : ℝ) := by dsimp [ρ]; field_simp [hγpos.ne']
  have hρv : ρ * ((γ : ℝ) * (M.withDiscount γ hγ1).policyValue π s) =
      (1 - (γ : ℝ)) * (M.withDiscount γ hγ1).policyValue π s := by
    rw [← mul_assoc, hρg]
  change M.policyCost π s +
      (γ : ℝ) * matrixCLM (M.policyMatrix π) ((M.withDiscount γ hγ1).policyValue π) s =
    (M.withDiscount γ hγ1).policyValue π s at hs
  linarith [hρv, hs]

omit [∀ s, Nonempty (A s)] in
/-- **Laurent expansion of the finite MDP discounted policy value** (Puterman Thm 8.2.3):
for `γ ∈ (0, 1)` with `ρ = (1 - γ) / γ` and `ρ * ‖H_{P_π}‖ < 1`,
`v_γ^π = (1 - γ)⁻¹ g_π + (1 + ρ) h_π + (1 + ρ) ∑' k, (-ρ)^(k+1) H_{P_π}^(k+2) c_π`.
Adapted from [puterman1994]; differs from the cited statement in formalization scope. -/
@[main_result, cite puterman1994 "Theorem 8.2.3, policy value Laurent expansion"
  (relation := adapted)]
theorem policyValue_laurent_expansion (π : StationaryPolicy S A)
    {γ : NNReal} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsmall : ((1 - (γ : ℝ)) / (γ : ℝ)) *
      ‖deviationCLM (M.policyMatrix π) (M.policyMatrix_mem_rowStochastic π)‖ < 1) :
    let ρ : ℝ := (1 - (γ : ℝ)) / (γ : ℝ)
    let H := deviationCLM (M.policyMatrix π) (M.policyMatrix_mem_rowStochastic π)
    (M.withDiscount γ hγ1).policyValue π =
      (1 - (γ : ℝ))⁻¹ • M.policyGain π +
        (1 + ρ) • M.policyBias π +
        (1 + ρ) • (∑' k : ℕ, (-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π)) := by
  intro ρ H
  have hγpos : (0 : ℝ) < (γ : ℝ) := hγ0
  have h1γ : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγ1
  have hρpos : 0 < ρ := div_pos h1γ hγpos
  have hP := M.policyMatrix_mem_rowStochastic π
  obtain ⟨_, hL⟩ := resolvent_laurent_expansion hP hρpos hsmall
  let L := ρ⁻¹ • cesaroLimitCLM (M.policyMatrix π) hP + ∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)
  have hres := M.policyValue_resolvent_eq π hγ0 hγ1
  have heq_γ : (γ : ℝ) • (M.withDiscount γ hγ1).policyValue π = L (M.policyCost π) := by
    have := congrArg L hres
    change (L * (1 - matrixCLM (M.policyMatrix π) + ρ • 1))
      ((γ : ℝ) • (M.withDiscount γ hγ1).policyValue π) = L (M.policyCost π) at this
    rw [hL] at this
    exact this
  have hinv_γ : (γ : ℝ)⁻¹ = 1 + ρ := by dsimp [ρ]; field_simp [hγpos.ne']; ring
  have hv_eq : (M.withDiscount γ hγ1).policyValue π = (1 + ρ) • L (M.policyCost π) := by
    rw [← heq_γ, smul_smul, ← hinv_γ, inv_mul_cancel₀ hγpos.ne', one_smul]
  have hsum_op : Summable (fun k : ℕ ↦ (-ρ) ^ k • H ^ (k + 1)) := by
    have hnorm : ‖(-ρ) • H‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρpos]; exact hsmall
    have hs := (summable_geometric_of_norm_lt_one hnorm).mul_left H
    refine hs.congr fun k ↦ ?_
    rw [smul_pow, mul_smul_comm, ← pow_succ']
  have hsplit : (∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)) (M.policyCost π) =
      H (M.policyCost π) + ∑' k : ℕ, (-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π) := by
    rw [hsum_op.tsum_eq_zero_add]
    simp only [pow_zero, one_smul, zero_add, pow_one, _root_.add_apply]
    congr 1
    have hsum_shift : Summable (fun k : ℕ ↦ (-ρ) ^ (k + 1) • H ^ (k + 2)) :=
      (summable_nat_add_iff 1).mpr hsum_op
    exact (ContinuousLinearMap.apply ℝ (S → ℝ) (M.policyCost π)).map_tsum hsum_shift
  have hcoeff1 : (1 + ρ) * ρ⁻¹ = (1 - (γ : ℝ))⁻¹ := by
    dsimp [ρ]; field_simp [hγpos.ne', h1γ.ne']; ring
  rw [hv_eq]
  change (1 + ρ) • ((ρ⁻¹ • cesaroLimitCLM (M.policyMatrix π) hP) (M.policyCost π) +
      (∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)) (M.policyCost π)) = _
  rw [hsplit, smul_add, smul_add, _root_.smul_apply, smul_smul, hcoeff1, add_assoc]
  rfl

omit [∀ s, Nonempty (A s)] in
/-- **Multichain policy evaluation equations** (Puterman Thm 8.2.6):
`g_π = P_π g_π`, `g_π + h_π = c_π + P_π h_π`, and `P_π* h_π = 0`. Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 8.2.6, multichain evaluation equations"
  (relation := exact)]
theorem multichain_policy_eval_eq (π : StationaryPolicy S A) :
    let P := M.policyMatrix π
    let hP := M.policyMatrix_mem_rowStochastic π
    P.mulVec (M.policyGain π) = M.policyGain π ∧
    M.policyGain π + M.policyBias π = M.policyCost π + P.mulVec (M.policyBias π) ∧
    (cesaroLimit P hP).mulVec (M.policyBias π) = 0 := by
  intro P hP
  obtain ⟨_, _, hPPstar, _, _⟩ := cesaroLimitCLM_spec hP
  obtain ⟨hPstarH, _, h1PH, _⟩ := deviationCLM_spec hP
  refine ⟨?_, ?_, ?_⟩
  · change (matrixCLM P * cesaroLimitCLM P hP) (M.policyCost π) =
      cesaroLimitCLM P hP (M.policyCost π)
    rw [hPPstar]
  · have h := congrArg (fun L : (S → ℝ) →L[ℝ] (S → ℝ) ↦ L (M.policyCost π)) h1PH
    change M.policyBias π - matrixCLM P (M.policyBias π) =
      M.policyCost π - M.policyGain π at h
    funext s
    have hs := congrFun h s
    change M.policyBias π s - P.mulVec (M.policyBias π) s =
      M.policyCost π s - M.policyGain π s at hs
    change M.policyGain π s + M.policyBias π s =
      M.policyCost π s + P.mulVec (M.policyBias π) s
    linarith
  · change (matrixCLM (clmToMatrix (cesaroLimitCLM P hP))) (M.policyBias π) = 0
    rw [matrixCLM_clmToMatrix]
    change (cesaroLimitCLM P hP * deviationCLM P hP) (M.policyCost π) = 0
    rw [hPstarH]
    rfl

omit [∀ s, Nonempty (A s)] in
/-- Uniqueness of the multichain evaluation solution `(g, h)` normalized by `P_π* h = 0`. -/
theorem multichain_policy_eval_unique (π : StationaryPolicy S A) {g h : S → ℝ}
    (hg : (M.policyMatrix π).mulVec g = g)
    (hh : g + h = M.policyCost π + (M.policyMatrix π).mulVec h)
    (hnorm : (cesaroLimit (M.policyMatrix π) (M.policyMatrix_mem_rowStochastic π)).mulVec h = 0) :
    g = M.policyGain π ∧ h = M.policyBias π := by
  let P := M.policyMatrix π
  let hP := M.policyMatrix_mem_rowStochastic π
  obtain ⟨_, _, _, hPstarP, _⟩ := cesaroLimitCLM_spec hP
  obtain ⟨_, _, _, hH1P⟩ := deviationCLM_spec hP
  have hg_fix : cesaroLimitCLM P hP g = g := by
    have hpow : ∀ k : ℕ, ((matrixCLM P) ^ k) g = g := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change matrixCLM P (((matrixCLM P) ^ k) g) = g
        rw [ih]
        exact hg
    have h1 : Tendsto (fun N : ℕ ↦ cesaroAvgCLM P N g) atTop (𝓝 g) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        symm
        simp only [cesaroAvgCLM, _root_.smul_apply, _root_.sum_apply,
          hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hNpos.ne', one_smul])
    have h2 : Tendsto (fun N : ℕ ↦ cesaroAvgCLM P N g) atTop (𝓝 (cesaroLimitCLM P hP g)) :=
      (ContinuousLinearMap.apply ℝ (S → ℝ) g).continuous.continuousAt.tendsto.comp
        (cesaroLimitCLM_spec hP).1
    exact tendsto_nhds_unique h2 h1
  have h1Ph : (1 - matrixCLM P) h = M.policyCost π - g := by
    funext s
    have hs := congrFun hh s
    change h s - P.mulVec h s = M.policyCost π s - g s
    change g s + h s = M.policyCost π s + P.mulVec h s at hs
    linarith
  have hg_eq : g = M.policyGain π := by
    have h0 := congrArg (cesaroLimitCLM P hP) h1Ph
    have hL : cesaroLimitCLM P hP ((1 - matrixCLM P) h) = 0 := by
      change (cesaroLimitCLM P hP * (1 - matrixCLM P)) h = 0
      rw [mul_sub, mul_one, hPstarP, sub_self]; rfl
    rw [hL, map_sub, hg_fix] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  have hPstar_h : cesaroLimitCLM P hP h = 0 := by
    have hmat : matrixCLM (cesaroLimit P hP) h = 0 := hnorm
    rwa [cesaroLimit, matrixCLM_clmToMatrix] at hmat
  have h_eq : h = M.policyBias π := by
    have h1 := congrArg (deviationCLM P hP) h1Ph
    change (deviationCLM P hP * (1 - matrixCLM P)) h =
      deviationCLM P hP (M.policyCost π - g) at h1
    rw [hH1P, map_sub] at h1
    change h - cesaroLimitCLM P hP h =
      deviationCLM P hP (M.policyCost π) - deviationCLM P hP g at h1
    rw [hPstar_h, sub_zero, hg_eq] at h1
    have hHg : deviationCLM P hP (M.policyGain π) = 0 := by
      change (deviationCLM P hP * cesaroLimitCLM P hP) (M.policyCost π) = 0
      rw [(deviationCLM_spec hP).2.1]; rfl
    rwa [hHg, sub_zero] at h1
  exact ⟨hg_eq, h_eq⟩

private lemma tendsto_rho_discount_filter :
    Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦ (1 - (γ.1 : ℝ)) / (γ.1 : ℝ))
      (comap Subtype.val (𝓝[<] 1)) (𝓝 0) := by
  have hval : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦ (γ.1 : ℝ))
      (comap Subtype.val (𝓝[<] 1)) (𝓝 1) :=
    (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_comap
  have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) / x) 1 :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
  have hlim := hc.tendsto.comp hval
  rw [show (1 - (1 : ℝ)) / 1 = 0 by norm_num] at hlim
  exact hlim

omit [∀ s, Nonempty (A s)] in
/-- Asymptotic gain extraction: `(1 - γ) * v_γ^π → g_π` as `γ → 1⁻`. -/
theorem tendsto_mul_policyValue_gain (π : StationaryPolicy S A) :
    Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
      (1 - (γ.1 : ℝ)) • (M.withDiscount γ.1 γ.2.2).policyValue π)
      (comap Subtype.val (𝓝[<] 1)) (𝓝 (M.policyGain π)) := by
  let P := M.policyMatrix π
  let hP := M.policyMatrix_mem_rowStochastic π
  let H := deviationCLM P hP
  have hρ_tend := tendsto_rho_discount_filter
  have hbound_eventually : ∀ᶠ γ : {x : NNReal // 0 < x ∧ x < 1} in comap Subtype.val (𝓝[<] 1),
      ((1 - (γ.1 : ℝ)) / (γ.1 : ℝ)) * ‖H‖ < 1 / 2 :=
    (hρ_tend.mul_const ‖H‖).eventually (by
      simpa only [zero_mul] using gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hrem_tend : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
      ((1 - (γ.1 : ℝ)) / (γ.1 : ℝ)) * (2 * ‖H‖ * ‖M.policyCost π‖))
      (comap Subtype.val (𝓝[<] 1)) (𝓝 0) := by
    simpa only [zero_mul] using hρ_tend.mul_const (2 * ‖H‖ * ‖M.policyCost π‖)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hbound_eventually, hrem_tend.eventually (gt_mem_nhds hε)] with γ hsm hrm
  have hγpos : (0 : ℝ) < γ.1 := γ.2.1
  have h1γ : 0 < 1 - (γ.1 : ℝ) := sub_pos.mpr γ.2.2
  let ρ : ℝ := (1 - (γ.1 : ℝ)) / (γ.1 : ℝ)
  have hρpos : 0 < ρ := div_pos h1γ hγpos
  have hsm1 : ρ * ‖H‖ < 1 := hsm.trans (by norm_num)
  obtain ⟨_, hL⟩ := resolvent_laurent_expansion hP hρpos hsm1
  let L := ρ⁻¹ • cesaroLimitCLM P hP + ∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)
  have hres := M.policyValue_resolvent_eq π γ.2.1 γ.2.2
  have hv_eq : (M.withDiscount γ.1 γ.2.2).policyValue π = (1 + ρ) • L (M.policyCost π) := by
    have h1 : (γ.1 : ℝ) • (M.withDiscount γ.1 γ.2.2).policyValue π = L (M.policyCost π) := by
      have := congrArg L hres
      change (L * (1 - matrixCLM P + ρ • 1))
        ((γ.1 : ℝ) • (M.withDiscount γ.1 γ.2.2).policyValue π) = L (M.policyCost π) at this
      rw [hL] at this
      exact this
    have hinv : (γ.1 : ℝ)⁻¹ = 1 + ρ := by dsimp [ρ]; field_simp [hγpos.ne']; ring
    rw [← h1, smul_smul, ← hinv, inv_mul_cancel₀ hγpos.ne', one_smul]
  have hdiff : (1 - (γ.1 : ℝ)) • (M.withDiscount γ.1 γ.2.2).policyValue π - M.policyGain π =
      ((1 - (γ.1 : ℝ)) * (1 + ρ)) • (∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)) (M.policyCost π) := by
    rw [hv_eq, smul_smul]
    change ((1 - (γ.1 : ℝ)) * (1 + ρ)) • (ρ⁻¹ • M.policyGain π +
        (∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)) (M.policyCost π)) - M.policyGain π = _
    rw [smul_add, smul_smul]
    have hc : (1 - (γ.1 : ℝ)) * (1 + ρ) * ρ⁻¹ = 1 := by
      dsimp [ρ]; field_simp [hγpos.ne', h1γ.ne']; ring
    rw [hc, one_smul, add_sub_cancel_left]
  have hcoeff : (1 - (γ.1 : ℝ)) * (1 + ρ) = ρ := by
    dsimp [ρ]; field_simp [hγpos.ne']; ring
  rw [dist_eq_norm, hdiff, hcoeff, norm_smul, Real.norm_of_nonneg hρpos.le]
  have hnorm_sum : ‖∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)‖ ≤ 2 * ‖H‖ := by
    have hterm (k : ℕ) : ‖(-ρ) ^ k • H ^ (k + 1)‖ ≤ (1 / 2 : ℝ) ^ k * ‖H‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hρpos]
      calc ρ ^ k * ‖H ^ (k + 1)‖
          ≤ ρ ^ k * ‖H‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' H (Nat.succ_pos k)) (pow_nonneg hρpos.le _)
        _ = (ρ * ‖H‖) ^ k * ‖H‖ := by rw [pow_succ, mul_pow]; ring
        _ ≤ (1 / 2 : ℝ) ^ k * ‖H‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsm.le k) (norm_nonneg _)
    have hs_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖H‖) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖H‖
    have hs_norm : Summable (fun k : ℕ ↦ ‖(-ρ) ^ k • H ^ (k + 1)‖) :=
      hs_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    calc ‖∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(-ρ) ^ k • H ^ (k + 1)‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖H‖ := hs_norm.tsum_le_tsum hterm hs_geom
      _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * ‖H‖ := tsum_mul_right
      _ = 2 * ‖H‖ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hvec : ‖(∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)) (M.policyCost π)‖ ≤
      2 * ‖H‖ * ‖M.policyCost π‖ :=
    ((∑' k : ℕ, (-ρ) ^ k • H ^ (k + 1)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg _))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvec hρpos.le) hrm

/-- A stationary policy is **Blackwell optimal** if it is discount-optimal simultaneously for
all sufficiently large discount factors `γ ∈ [γ₀, 1)`. -/
def IsBlackwellOptimal (π : StationaryPolicy S A) : Prop :=
  ∃ γ₀ : NNReal, γ₀ < 1 ∧
    ∀ (γ : NNReal) (hγ : γ < 1), γ₀ ≤ γ → (M.withDiscount γ hγ).IsOptimalPolicy π

omit [DecidableEq S] in
/-- **Existence of a deterministic Blackwell-optimal stationary policy** (Puterman Thm 10.1.5):
proved via Cramer's rule and constant sign of finitely many real polynomials near `0⁺`.
Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 10.1.5, Blackwell optimality" (relation := exact)]
theorem exists_blackwell_optimal_policy :
    ∃ f : (s : S) → A s, M.IsBlackwellOptimal (FiniteControlledProcess.purePolicy f) := by
  classical
  let polMat (f : (s : S) → A s) : Matrix S S (Polynomial ℝ) :=
    fun s t ↦
      Polynomial.C (((1 : Matrix S S ℝ) -
          M.policyMatrix (FiniteControlledProcess.purePolicy f)) s t) +
        if s = t then Polynomial.X else 0
  let qPoly (f : (s : S) → A s) : Polynomial ℝ := (polMat f).det
  let pPoly (f : (s : S) → A s) (s : S) : Polynomial ℝ :=
    ((polMat f).adjugate.mulVec
      (fun t ↦ Polynomial.C (M.policyCost (FiniteControlledProcess.purePolicy f) t))) s
  have hpol_eval (f : (s : S) → A s) (ρ : ℝ) :
      (Polynomial.evalRingHom ρ).mapMatrix (polMat f) =
        (1 : Matrix S S ℝ) - M.policyMatrix (FiniteControlledProcess.purePolicy f) + ρ • 1 := by
    ext s t
    change (polMat f s t).eval ρ = _
    dsimp only [polMat]
    rw [Polynomial.eval_add, Polynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hq_pos (f : (s : S) → A s) {ρ : ℝ} (hρ : 0 < ρ) : 0 < (qPoly f).eval ρ := by
    have heq : (qPoly f).eval ρ =
        ((1 : Matrix S S ℝ) - M.policyMatrix (FiniteControlledProcess.purePolicy f) +
          ρ • 1).det := by
      dsimp only [qPoly]
      have hd := (Polynomial.evalRingHom ρ).map_det (polMat f)
      rw [hpol_eval f ρ] at hd
      exact hd
    rw [heq]
    exact det_poly_pos_of_pos (M.policyMatrix_mem_rowStochastic _) hρ
  have hval_cramer (f : (s : S) → A s) {γ : NNReal} (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : S) :
      let ρ : ℝ := (1 - (γ : ℝ)) / (γ : ℝ)
      (M.withDiscount γ hγ1).policyValue (FiniteControlledProcess.purePolicy f) s =
        (1 + ρ) * (pPoly f s).eval ρ / (qPoly f).eval ρ := by
    intro ρ
    have hγpos : (0 : ℝ) < γ := hγ0
    have hρpos : 0 < ρ := div_pos (sub_pos.mpr hγ1) hγpos
    have hqne : (qPoly f).eval ρ ≠ 0 := (hq_pos f hρpos).ne'
    let Aρ : Matrix S S ℝ :=
      (1 : Matrix S S ℝ) - M.policyMatrix (FiniteControlledProcess.purePolicy f) + ρ • 1
    have hres := M.policyValue_resolvent_eq (FiniteControlledProcess.purePolicy f) hγ0 hγ1
    have hmat_eq : Aρ.mulVec
        ((γ : ℝ) • (M.withDiscount γ hγ1).policyValue (FiniteControlledProcess.purePolicy f)) =
        M.policyCost (FiniteControlledProcess.purePolicy f) := by
      funext t
      have ht := congrFun hres t
      change Aρ.mulVec
        ((γ : ℝ) • (M.withDiscount γ hγ1).policyValue (FiniteControlledProcess.purePolicy f)) t = _
      have hA_expand : Aρ.mulVec
          ((γ : ℝ) • (M.withDiscount γ hγ1).policyValue (FiniteControlledProcess.purePolicy f)) t =
          (γ : ℝ) * (M.withDiscount γ hγ1).policyValue (FiniteControlledProcess.purePolicy f) t -
            (M.policyMatrix (FiniteControlledProcess.purePolicy f)).mulVec
              ((γ : ℝ) • (M.withDiscount γ hγ1).policyValue
                (FiniteControlledProcess.purePolicy f)) t +
            ρ * ((γ : ℝ) * (M.withDiscount γ hγ1).policyValue
              (FiniteControlledProcess.purePolicy f) t) := by
        simp [Aρ, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hA_expand]
      exact ht
    have hmul_adj : (Aρ.adjugate.mulVec (M.policyCost (FiniteControlledProcess.purePolicy f))) s =
        Aρ.det * ((γ : ℝ) *
          (M.withDiscount γ hγ1).policyValue (FiniteControlledProcess.purePolicy f) s) := by
      rw [← hmat_eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      rfl
    have hadj_eval : (pPoly f s).eval ρ =
        (Aρ.adjugate.mulVec (M.policyCost (FiniteControlledProcess.purePolicy f))) s := by
      dsimp only [pPoly]
      rw [← Polynomial.coe_evalRingHom, Matrix.mulVec, dotProduct, map_sum,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      congr 1
      have hmap := congrArg (fun M : Matrix S S ℝ ↦ M s t)
        ((Polynomial.evalRingHom ρ).map_adjugate (polMat f))
      rw [hpol_eval f ρ] at hmap
      exact hmap
    have hdet_eval : (qPoly f).eval ρ = Aρ.det := by
      dsimp only [qPoly]
      have hd := (Polynomial.evalRingHom ρ).map_det (polMat f)
      rw [hpol_eval f ρ] at hd
      exact hd
    have hinv : (γ : ℝ)⁻¹ = 1 + ρ := by dsimp [ρ]; field_simp [hγpos.ne']; ring
    rw [hadj_eval, hdet_eval, hmul_adj, ← hdet_eval]
    field_simp [hqne, hγpos.ne']
    rw [← hinv]
    field_simp [hγpos.ne']
  have hpair (f₁ f₂ : (s : S) → A s) (s : S) :
      ∃ ε > 0, (∀ ρ ∈ Set.Ioo 0 ε,
          (pPoly f₁ s).eval ρ * (qPoly f₂).eval ρ = (pPoly f₂ s).eval ρ * (qPoly f₁).eval ρ) ∨
        (∀ ρ ∈ Set.Ioo 0 ε,
          (pPoly f₁ s).eval ρ * (qPoly f₂).eval ρ < (pPoly f₂ s).eval ρ * (qPoly f₁).eval ρ) ∨
        (∀ ρ ∈ Set.Ioo 0 ε,
          (pPoly f₂ s).eval ρ * (qPoly f₁).eval ρ < (pPoly f₁ s).eval ρ * (qPoly f₂).eval ρ) := by
    let r : Polynomial ℝ := pPoly f₁ s * qPoly f₂ - pPoly f₂ s * qPoly f₁
    by_cases hr : r = 0
    · refine ⟨1, one_pos, Or.inl fun ρ _ ↦ ?_⟩
      have h0 : r.eval ρ = 0 := by simp [hr]
      dsimp only [r] at h0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul] at h0
      linarith
    · obtain ⟨ε, hε, hsign⟩ := polynomial_constant_sign_near_zero_pos r hr
      refine ⟨ε, hε, Or.inr ?_⟩
      rcases hsign with hpos | hneg
      · right; intro ρ hρ
        have h := hpos ρ hρ
        dsimp only [r] at h
        simp only [Polynomial.eval_sub, Polynomial.eval_mul] at h
        linarith
      · left; intro ρ hρ
        have h := hneg ρ hρ
        dsimp only [r] at h
        simp only [Polynomial.eval_sub, Polynomial.eval_mul] at h
        linarith
  choose ε hε_pos hε_sign using fun p : ((s : S) → A s) × ((s : S) → A s) × S ↦
    hpair p.1 p.2.1 p.2.2
  by_cases hS : Nonempty S
  · have hne : (Finset.univ : Finset (((s : S) → A s) × ((s : S) → A s) × S)).Nonempty := by
      obtain ⟨s₀⟩ := hS
      let f₀ : (s : S) → A s := fun s ↦ Classical.arbitrary (A s)
      exact ⟨(f₀, f₀, s₀), Finset.mem_univ _⟩
    let ρ₀ : ℝ := Finset.univ.inf' hne ε
    have hρ₀_pos : 0 < ρ₀ := by
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_inf' hne ε
      rw [show ρ₀ = ε p₀ from hp₀]
      exact hε_pos p₀
    let ρ₁ : ℝ := ρ₀ / 2
    have hρ₁_pos : 0 < ρ₁ := half_pos hρ₀_pos
    have hρ₁_lt : ρ₁ < ρ₀ := half_lt_self hρ₀_pos
    let γ₁ : NNReal := ⟨(1 + ρ₁)⁻¹, by positivity⟩
    have hγ₁_pos : 0 < γ₁ := by change (0 : ℝ) < (1 + ρ₁)⁻¹; positivity
    have hγ₁_lt : γ₁ < 1 := by
      change (1 + ρ₁)⁻¹ < (1 : ℝ)
      exact inv_lt_one_of_one_lt₀ (by linarith)
    obtain ⟨fstar, hfstar⟩ := (M.withDiscount γ₁ hγ₁_lt).exists_optimal_stationary_policy
    refine ⟨fstar, γ₁, hγ₁_lt, fun γ hγ hge ↦ ?_⟩
    have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₁_pos hge
    let ρ : ℝ := (1 - (γ : ℝ)) / (γ : ℝ)
    have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hγ) hγ_pos
    have hρ_le_ρ₁ : ρ ≤ ρ₁ := by
      have h1 : (γ₁ : ℝ) ≤ (γ : ℝ) := hge
      have hγpos_r : (0 : ℝ) < γ := hγ_pos
      dsimp only [ρ]
      rw [div_le_iff₀ hγpos_r]
      have : 1 ≤ (1 + ρ₁) * (γ : ℝ) := by
        calc (1 : ℝ) = (1 + ρ₁) * (1 + ρ₁)⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
          _ ≤ (1 + ρ₁) * (γ : ℝ) := mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hρ_lt_ρ₀ : ρ < ρ₀ := lt_of_le_of_lt hρ_le_ρ₁ hρ₁_lt
    obtain ⟨fopt, hfopt⟩ := (M.withDiscount γ hγ).exists_optimal_stationary_policy
    have hle_opt : (M.withDiscount γ hγ).policyValue (FiniteControlledProcess.purePolicy fstar) ≤
        (M.withDiscount γ hγ).policyValue (FiniteControlledProcess.purePolicy fopt) := by
      intro s
      have hρ_in : ρ ∈ Set.Ioo 0 (ε (fstar, fopt, s)) :=
        ⟨hρ_pos, hρ_lt_ρ₀.trans_le (Finset.inf'_le _ (Finset.mem_univ _))⟩
      have hρ₁_in : ρ₁ ∈ Set.Ioo 0 (ε (fstar, fopt, s)) :=
        ⟨hρ₁_pos, hρ₁_lt.trans_le (Finset.inf'_le _ (Finset.mem_univ _))⟩
      have hγ₁_ρ : (1 - (γ₁ : ℝ)) / (γ₁ : ℝ) = ρ₁ := by
        change (1 - (1 + ρ₁)⁻¹) / (1 + ρ₁)⁻¹ = ρ₁
        field_simp [show (1 + ρ₁ : ℝ) ≠ 0 by linarith]
        ring
      have hcmp1 :
          (M.withDiscount γ₁ hγ₁_lt).policyValue (FiniteControlledProcess.purePolicy fstar) s ≤
          (M.withDiscount γ₁ hγ₁_lt).policyValue (FiniteControlledProcess.purePolicy fopt) s :=
        hfstar (FiniteControlledProcess.purePolicy fopt) s
      rw [hval_cramer fstar hγ₁_pos hγ₁_lt s, hval_cramer fopt hγ₁_pos hγ₁_lt s, hγ₁_ρ] at hcmp1
      have hpoly1 : (pPoly fstar s).eval ρ₁ * (qPoly fopt).eval ρ₁ ≤
          (pPoly fopt s).eval ρ₁ * (qPoly fstar).eval ρ₁ := by
        have hq1 := hq_pos fstar hρ₁_pos
        have hq2 := hq_pos fopt hρ₁_pos
        have h1p : 0 < 1 + ρ₁ := by linarith
        exact (div_le_div_iff₀ hq1 hq2).mp (by
          calc (pPoly fstar s).eval ρ₁ / (qPoly fstar).eval ρ₁
              = (1 + ρ₁)⁻¹ * ((1 + ρ₁) * (pPoly fstar s).eval ρ₁ / (qPoly fstar).eval ρ₁) := by
                field_simp [h1p.ne']
            _ ≤ (1 + ρ₁)⁻¹ * ((1 + ρ₁) * (pPoly fopt s).eval ρ₁ / (qPoly fopt).eval ρ₁) :=
                mul_le_mul_of_nonneg_left hcmp1 (inv_nonneg.mpr h1p.le)
            _ = (pPoly fopt s).eval ρ₁ / (qPoly fopt).eval ρ₁ := by field_simp [h1p.ne'])
      have hpoly : (pPoly fstar s).eval ρ * (qPoly fopt).eval ρ ≤
          (pPoly fopt s).eval ρ * (qPoly fstar).eval ρ := by
        rcases hε_sign (fstar, fopt, s) with hEq | hLt | hGt
        · exact (hEq ρ hρ_in).le
        · exact (hLt ρ hρ_in).le
        · exact absurd (hGt ρ₁ hρ₁_in) (not_lt.mpr hpoly1)
      rw [hval_cramer fstar hγ_pos hγ s, hval_cramer fopt hγ_pos hγ s]
      have hq1 := hq_pos fstar hρ_pos
      have hq2 := hq_pos fopt hρ_pos
      have hdiv : (pPoly fstar s).eval ρ / (qPoly fstar).eval ρ ≤
          (pPoly fopt s).eval ρ / (qPoly fopt).eval ρ :=
        (div_le_div_iff₀ hq1 hq2).mpr hpoly
      have h1p : 0 < 1 + ρ := by linarith
      calc (1 + ρ) * (pPoly fstar s).eval ρ / (qPoly fstar).eval ρ
          = (1 + ρ) * ((pPoly fstar s).eval ρ / (qPoly fstar).eval ρ) := by ring
        _ ≤ (1 + ρ) * ((pPoly fopt s).eval ρ / (qPoly fopt).eval ρ) :=
            mul_le_mul_of_nonneg_left hdiv h1p.le
        _ = (1 + ρ) * (pPoly fopt s).eval ρ / (qPoly fopt).eval ρ := by ring
    exact fun σ s ↦ (hle_opt s).trans (hfopt σ s)
  · exact ⟨fun s ↦ (hS ⟨s⟩).elim, 0, one_pos, fun γ _ _ σ s ↦ (hS ⟨s⟩).elim⟩

private lemma neBot_discount_filter :
    (comap (Subtype.val : {x : NNReal // 0 < x ∧ x < 1} → NNReal) (𝓝[<] 1)).NeBot := by
  refine comap_neBot_iff.mpr fun t ht ↦ ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  let x : NNReal := ⟨1 - min (δ / 2) (1 / 2), by linarith [min_le_right (δ / 2) (1 / 2)]⟩
  have hx_pos : 0 < x := by
    change (0 : ℝ) < 1 - min (δ / 2) (1 / 2); linarith [min_le_right (δ / 2) (1 / 2)]
  have hx_lt : x < 1 := by
    change 1 - min (δ / 2) (1 / 2) < (1 : ℝ)
    linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
  refine ⟨⟨x, hx_pos, hx_lt⟩, hsub ⟨?_, hx_lt⟩⟩
  rw [Metric.mem_ball]
  change |1 - min (δ / 2) (1 / 2) - 1| < δ
  rw [show 1 - min (δ / 2) (1 / 2) - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
    abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

omit [∀ s, Nonempty (A s)] in
/-- Asymptotic bias extraction: `v_γ^π - (1 - γ)⁻¹ g_π → h_π` as `γ → 1⁻`. -/
theorem tendsto_policyValue_sub_gain_eq_bias (π : StationaryPolicy S A) :
    Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
      (M.withDiscount γ.1 γ.2.2).policyValue π - (1 - (γ.1 : ℝ))⁻¹ • M.policyGain π)
      (comap Subtype.val (𝓝[<] 1)) (𝓝 (M.policyBias π)) := by
  let P := M.policyMatrix π
  let hP := M.policyMatrix_mem_rowStochastic π
  let H := deviationCLM P hP
  have hρ_tend := tendsto_rho_discount_filter
  have hsmall_ev : ∀ᶠ γ : {x : NNReal // 0 < x ∧ x < 1} in comap Subtype.val (𝓝[<] 1),
      ((1 - (γ.1 : ℝ)) / (γ.1 : ℝ)) * ‖H‖ < 1 / 2 :=
    (hρ_tend.mul_const ‖H‖).eventually (by
      simpa only [zero_mul] using gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let C : ℝ := ‖M.policyBias π‖ + 2 * (1 + 1) * ‖H‖ ^ 2 * ‖M.policyCost π‖
  have hrem_tend : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
      ((1 - (γ.1 : ℝ)) / (γ.1 : ℝ)) * C) (comap Subtype.val (𝓝[<] 1)) (𝓝 0) := by
    simpa only [zero_mul] using hρ_tend.mul_const C
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hsmall_ev, hρ_tend.eventually (gt_mem_nhds one_pos),
    hrem_tend.eventually (gt_mem_nhds hε)] with γ hsm hρ1 hrm
  have hγpos : (0 : ℝ) < γ.1 := γ.2.1
  have h1γ : 0 < 1 - (γ.1 : ℝ) := sub_pos.mpr γ.2.2
  let ρ : ℝ := (1 - (γ.1 : ℝ)) / (γ.1 : ℝ)
  have hρpos : 0 < ρ := div_pos h1γ hγpos
  have hexp := M.policyValue_laurent_expansion π γ.2.1 γ.2.2 (hsm.trans (by norm_num))
  have hdiff : (M.withDiscount γ.1 γ.2.2).policyValue π - (1 - (γ.1 : ℝ))⁻¹ • M.policyGain π -
      M.policyBias π =
      ρ • M.policyBias π +
        (1 + ρ) • ∑' k : ℕ, (-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π) := by
    rw [hexp, add_smul, one_smul]
    abel
  rw [dist_eq_norm, hdiff]
  have hterm (k : ℕ) : ‖(-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π)‖ ≤
      ρ * ((1 / 2 : ℝ) ^ k * (‖H‖ ^ 2 * ‖M.policyCost π‖)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hρpos]
    have hpowH : ‖(H ^ (k + 2)) (M.policyCost π)‖ ≤ ‖H‖ ^ (k + 2) * ‖M.policyCost π‖ :=
      ((H ^ (k + 2)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le' _ (by omega)) (norm_nonneg _))
    calc ρ ^ (k + 1) * ‖(H ^ (k + 2)) (M.policyCost π)‖
        ≤ ρ ^ (k + 1) * (‖H‖ ^ (k + 2) * ‖M.policyCost π‖) :=
          mul_le_mul_of_nonneg_left hpowH (pow_nonneg hρpos.le _)
      _ = ρ * ((ρ * ‖H‖) ^ k * (‖H‖ ^ 2 * ‖M.policyCost π‖)) := by
          rw [pow_succ', mul_pow, pow_add]; ring
      _ ≤ ρ * ((1 / 2 : ℝ) ^ k * (‖H‖ ^ 2 * ‖M.policyCost π‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hρpos.le
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hsm.le k) (by positivity)
  have hs_geom : Summable (fun k : ℕ ↦ ρ * ((1 / 2 : ℝ) ^ k * (‖H‖ ^ 2 * ‖M.policyCost π‖))) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).mul_left ρ
  have hs_norm : Summable (fun k : ℕ ↦ ‖(-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π)‖) :=
    hs_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have htsum_le : ‖∑' k : ℕ, (-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π)‖ ≤
      ρ * (2 * ‖H‖ ^ 2 * ‖M.policyCost π‖) := by
    calc _ ≤ ∑' k : ℕ, ‖(-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π)‖ :=
            norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k : ℕ, ρ * ((1 / 2 : ℝ) ^ k * (‖H‖ ^ 2 * ‖M.policyCost π‖)) :=
            hs_norm.tsum_le_tsum hterm hs_geom
      _ = ρ * ((∑' k : ℕ, (1 / 2 : ℝ) ^ k) * (‖H‖ ^ 2 * ‖M.policyCost π‖)) := by
            rw [tsum_mul_left, tsum_mul_right]
      _ = ρ * (2 * ‖H‖ ^ 2 * ‖M.policyCost π‖) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  calc ‖ρ • M.policyBias π +
          (1 + ρ) • ∑' k : ℕ, (-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π)‖
      ≤ ρ * ‖M.policyBias π‖ +
          (1 + ρ) * ‖∑' k : ℕ, (-ρ) ^ (k + 1) • (H ^ (k + 2)) (M.policyCost π)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hρpos.le]
        · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    _ ≤ ρ * ‖M.policyBias π‖ +
          (1 + 1) * (ρ * (2 * ‖H‖ ^ 2 * ‖M.policyCost π‖)) :=
        add_le_add le_rfl (mul_le_mul (by linarith [hρ1]) htsum_le (norm_nonneg _) (by positivity))
    _ = ρ * C := by dsimp only [C]; ring
    _ < ε := hrm

omit [∀ s, Nonempty (A s)] in
/-- **Blackwell optimality implies multichain gain optimality** (Puterman Thm 10.1.3):
any Blackwell-optimal stationary policy achieves the minimum average-cost gain vector
simultaneously at every state `s` over all stationary randomized policies.
Adapted from [puterman1994]; differs from the cited statement in formalization scope. -/
@[main_result, cite puterman1994 "Theorem 10.1.3, Blackwell implies gain and bias optimal"
  (relation := adapted)]
theorem blackwell_optimal_implies_gain_optimal {π : StationaryPolicy S A}
    (hB : M.IsBlackwellOptimal π) (σ : StationaryPolicy S A) :
    M.policyGain π ≤ M.policyGain σ := by
  obtain ⟨γ₀, hγ₀, hopt⟩ := hB
  have := neBot_discount_filter
  intro s
  have hle_ev : ∀ᶠ γ : {x : NNReal // 0 < x ∧ x < 1} in comap Subtype.val (𝓝[<] 1),
      (1 - (γ.1 : ℝ)) * (M.withDiscount γ.1 γ.2.2).policyValue π s ≤
      (1 - (γ.1 : ℝ)) * (M.withDiscount γ.1 γ.2.2).policyValue σ s := by
    filter_upwards [Filter.preimage_mem_comap (nhdsWithin_le_nhds (Ici_mem_nhds hγ₀))] with γ hγ
    exact mul_le_mul_of_nonneg_left (hopt γ.1 γ.2.2 hγ σ s) (sub_nonneg.mpr γ.2.2.le)
  exact le_of_tendsto_of_tendsto
    ((continuous_apply s).continuousAt.tendsto.comp (M.tendsto_mul_policyValue_gain π))
    ((continuous_apply s).continuousAt.tendsto.comp (M.tendsto_mul_policyValue_gain σ))
    hle_ev

omit [∀ s, Nonempty (A s)] in
/-- **Blackwell optimality implies both multichain gain optimality and bias optimality**
(Puterman Thm 10.1.3).
Adapted from [puterman1994]; differs from the cited statement in formalization scope. -/
@[main_result, cite puterman1994 "Theorem 10.1.3, Blackwell implies gain and bias optimal"
  (relation := adapted)]
theorem blackwell_optimal_implies_multichain_gain_and_bias_optimal {π : StationaryPolicy S A}
    (hB : M.IsBlackwellOptimal π) :
    (∀ σ : StationaryPolicy S A, M.policyGain π ≤ M.policyGain σ) ∧
    (∀ σ : StationaryPolicy S A, M.policyGain π = M.policyGain σ →
      M.policyBias π ≤ M.policyBias σ) := by
  refine ⟨M.blackwell_optimal_implies_gain_optimal hB, fun σ hgain ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hopt⟩ := hB
  have := neBot_discount_filter
  intro s
  have hle_ev : ∀ᶠ γ : {x : NNReal // 0 < x ∧ x < 1} in comap Subtype.val (𝓝[<] 1),
      ((M.withDiscount γ.1 γ.2.2).policyValue π - (1 - (γ.1 : ℝ))⁻¹ • M.policyGain π) s ≤
      ((M.withDiscount γ.1 γ.2.2).policyValue σ - (1 - (γ.1 : ℝ))⁻¹ • M.policyGain σ) s := by
    filter_upwards [Filter.preimage_mem_comap (nhdsWithin_le_nhds (Ici_mem_nhds hγ₀))] with γ hγ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hgain]
    exact sub_le_sub_right (hopt γ.1 γ.2.2 hγ σ s) _
  exact le_of_tendsto_of_tendsto
    ((continuous_apply s).continuousAt.tendsto.comp (M.tendsto_policyValue_sub_gain_eq_bias π))
    ((continuous_apply s).continuousAt.tendsto.comp (M.tendsto_policyValue_sub_gain_eq_bias σ))
    hle_ev

/-- **Existence of an exact multichain Average-Cost Optimality Equation (ACOE) solution**
(Puterman Thm 9.1.7): the gain `g*` and bias `h*` of a Blackwell-optimal deterministic policy `f*`
solve both coupled multichain optimality equations simultaneously at every state `s`.
Adapted from [puterman1994]; differs from the cited statement in formalization scope. -/
@[main_result, cite puterman1994 "Theorem 9.1.7, multichain optimality equations"
  (relation := adapted)]
theorem exists_multichain_acoe_solution :
    ∃ (g h : S → ℝ) (f : (s : S) → A s),
      (∀ s, g s = Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ FiniteProbability.expectation (M.transition s a) g)) ∧
      (∀ s (a : A s), FiniteProbability.expectation (M.transition s a) g = g s →
        g s + h s ≤ M.cost s a + FiniteProbability.expectation (M.transition s a) h) ∧
      (∀ s, g s + h s = M.cost s (f s) + FiniteProbability.expectation (M.transition s (f s)) h) ∧
      g = M.policyGain (FiniteControlledProcess.purePolicy f) ∧
      h = M.policyBias (FiniteControlledProcess.purePolicy f) := by
  obtain ⟨f, hB⟩ := M.exists_blackwell_optimal_policy
  let π := FiniteControlledProcess.purePolicy f
  let g := M.policyGain π
  let h := M.policyBias π
  obtain ⟨hg_fix, hh_fix, _⟩ := M.multichain_policy_eval_eq π
  obtain ⟨γ₀, hγ₀, hopt⟩ := hB
  have := neBot_discount_filter
  have hbell (γ : {x : NNReal // 0 < x ∧ x < 1}) (hγ : γ₀ ≤ γ.1) (s : S) (a : A s) :
      (M.withDiscount γ.1 γ.2.2).policyValue π s ≤
        M.cost s a + (γ.1 : ℝ) *
          FiniteProbability.expectation (M.transition s a)
            ((M.withDiscount γ.1 γ.2.2).policyValue π) := by
    have hv_eq := ((M.withDiscount γ.1 γ.2.2).isOptimalPolicy_iff_policyValue_eq π).mp
      (hopt γ.1 γ.2.2 hγ)
    rw [hv_eq]
    have hfix := (M.withDiscount γ.1 γ.2.2).optimalValue_fixed
    exact (congrFun hfix s).symm.trans_le
      ((M.withDiscount γ.1 γ.2.2).bellmanOperator_le_actionValue _ s a)
  have hg_le (s : S) (a : A s) : g s ≤ FiniteProbability.expectation (M.transition s a) g := by
    have hlimL := (continuous_apply s).continuousAt.tendsto.comp (M.tendsto_mul_policyValue_gain π)
    have hlim_vec := M.tendsto_mul_policyValue_gain π
    have hval : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦ (γ.1 : ℝ))
        (comap Subtype.val (𝓝[<] 1)) (𝓝 1) :=
      (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_comap
    have hlimR : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
        ((1 : ℝ) - (γ.1 : ℝ)) * M.cost s a + (γ.1 : ℝ) *
          FiniteProbability.expectation (M.transition s a)
            (((1 : ℝ) - (γ.1 : ℝ)) • (M.withDiscount γ.1 γ.2.2).policyValue π))
        (comap Subtype.val (𝓝[<] 1)) (𝓝 (FiniteProbability.expectation (M.transition s a) g)) := by
      have hc : Continuous
          (fun v : S → ℝ ↦ FiniteProbability.expectation (M.transition s a) v) := by
        unfold FiniteProbability.expectation; fun_prop
      have h1 : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
          ((1 : ℝ) - (γ.1 : ℝ)) * M.cost s a)
          (comap Subtype.val (𝓝[<] 1)) (𝓝 0) := by
        have ht : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦ (1 : ℝ) - (γ.1 : ℝ))
            (comap Subtype.val (𝓝[<] 1)) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hval
        simpa using ht.mul_const (M.cost s a)
      have h2 : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
          (γ.1 : ℝ) * FiniteProbability.expectation (M.transition s a)
            (((1 : ℝ) - (γ.1 : ℝ)) • (M.withDiscount γ.1 γ.2.2).policyValue π))
          (comap Subtype.val (𝓝[<] 1))
          (𝓝 (FiniteProbability.expectation (M.transition s a) g)) := by
        simpa using hval.mul (hc.continuousAt.tendsto.comp hlim_vec)
      simpa using h1.add h2
    have hev : ∀ᶠ γ : {x : NNReal // 0 < x ∧ x < 1} in comap Subtype.val (𝓝[<] 1),
        ((1 : ℝ) - (γ.1 : ℝ)) * (M.withDiscount γ.1 γ.2.2).policyValue π s ≤
          ((1 : ℝ) - (γ.1 : ℝ)) * M.cost s a + (γ.1 : ℝ) *
            FiniteProbability.expectation (M.transition s a)
              (((1 : ℝ) - (γ.1 : ℝ)) • (M.withDiscount γ.1 γ.2.2).policyValue π) := by
      filter_upwards [Filter.preimage_mem_comap (nhdsWithin_le_nhds (Ici_mem_nhds hγ₀))] with γ hγ
      have h1γ : 0 ≤ (1 : ℝ) - (γ.1 : ℝ) := sub_nonneg.mpr γ.2.2.le
      have hmul := mul_le_mul_of_nonneg_left (hbell γ hγ s a) h1γ
      have hexp_s : ((1 : ℝ) - (γ.1 : ℝ)) *
          FiniteProbability.expectation (M.transition s a)
            ((M.withDiscount γ.1 γ.2.2).policyValue π) =
          FiniteProbability.expectation (M.transition s a)
            (((1 : ℝ) - (γ.1 : ℝ)) • (M.withDiscount γ.1 γ.2.2).policyValue π) :=
        (FiniteProbability.expectation_mul (M.transition s a)
          ((M.withDiscount γ.1 γ.2.2).policyValue π) ((1 : ℝ) - (γ.1 : ℝ))).symm
      rw [mul_add, ← mul_assoc, mul_comm ((1 : ℝ) - (γ.1 : ℝ)) (γ.1 : ℝ),
        mul_assoc, hexp_s] at hmul
      exact hmul
    exact le_of_tendsto_of_tendsto hlimL hlimR hev
  have hpi_g (s : S) : FiniteProbability.expectation (M.transition s (f s)) g = g s := by
    have hs := congrFun hg_fix s
    simpa [π, FiniteAvgMDP.policyMatrix, Matrix.mulVec, dotProduct,
      FiniteProbability.expectation] using hs
  have hpi_h (s : S) :
      g s + h s = M.cost s (f s) + FiniteProbability.expectation (M.transition s (f s)) h := by
    have hs := congrFun hh_fix s
    have hcost : M.policyCost π s = M.cost s (f s) :=
      FiniteControlledProcess.expectation_purePolicy f s (M.cost s)
    change g s + h s = M.policyCost π s +
      (M.policyMatrix π).mulVec h s at hs
    rw [hcost] at hs
    simpa [π, FiniteAvgMDP.policyMatrix, Matrix.mulVec, dotProduct,
      FiniteProbability.expectation] using hs
  refine ⟨g, h, f, fun s ↦ le_antisymm ?_ ?_, fun s a ha ↦ ?_, hpi_h, rfl, rfl⟩
  · exact Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ hg_le s a
  · exact (Finset.inf'_le _ (Finset.mem_univ (f s))).trans_eq (hpi_g s)
  · have hlim_b := M.tendsto_policyValue_sub_gain_eq_bias π
    have hval : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦ (γ.1 : ℝ))
        (comap Subtype.val (𝓝[<] 1)) (𝓝 1) :=
      (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_comap
    have hlimL : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
        (M.withDiscount γ.1 γ.2.2).policyValue π s - ((1 : ℝ) - (γ.1 : ℝ))⁻¹ * g s)
        (comap Subtype.val (𝓝[<] 1)) (𝓝 (h s)) :=
      (continuous_apply s).continuousAt.tendsto.comp hlim_b
    have hlimR : Tendsto (fun γ : {x : NNReal // 0 < x ∧ x < 1} ↦
        M.cost s a - g s + (γ.1 : ℝ) *
          FiniteProbability.expectation (M.transition s a)
            ((M.withDiscount γ.1 γ.2.2).policyValue π - ((1 : ℝ) - (γ.1 : ℝ))⁻¹ • g))
        (comap Subtype.val (𝓝[<] 1))
        (𝓝 (M.cost s a - g s + FiniteProbability.expectation (M.transition s a) h)) := by
      have hc : Continuous
          (fun v : S → ℝ ↦ FiniteProbability.expectation (M.transition s a) v) := by
        unfold FiniteProbability.expectation; fun_prop
      simpa using tendsto_const_nhds.add (hval.mul (hc.continuousAt.tendsto.comp hlim_b))
    have hev : ∀ᶠ γ : {x : NNReal // 0 < x ∧ x < 1} in comap Subtype.val (𝓝[<] 1),
        (M.withDiscount γ.1 γ.2.2).policyValue π s - ((1 : ℝ) - (γ.1 : ℝ))⁻¹ * g s ≤
          M.cost s a - g s + (γ.1 : ℝ) *
            FiniteProbability.expectation (M.transition s a)
              ((M.withDiscount γ.1 γ.2.2).policyValue π - ((1 : ℝ) - (γ.1 : ℝ))⁻¹ • g) := by
      filter_upwards [Filter.preimage_mem_comap (nhdsWithin_le_nhds (Ici_mem_nhds hγ₀))] with γ hγ
      have h1γ : (1 : ℝ) - (γ.1 : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (show (γ.1 : ℝ) < 1 from γ.2.2))
      have hb := hbell γ hγ s a
      have hexp_sub : FiniteProbability.expectation (M.transition s a)
          ((M.withDiscount γ.1 γ.2.2).policyValue π - ((1 : ℝ) - (γ.1 : ℝ))⁻¹ • g) =
          FiniteProbability.expectation (M.transition s a)
            ((M.withDiscount γ.1 γ.2.2).policyValue π) - ((1 : ℝ) - (γ.1 : ℝ))⁻¹ * g s := by
        rw [FiniteProbability.expectation_sub]
        congr 1
        change FiniteProbability.expectation (M.transition s a)
            (fun t ↦ ((1 : ℝ) - (γ.1 : ℝ))⁻¹ * g t) = ((1 : ℝ) - (γ.1 : ℝ))⁻¹ * g s
        rw [FiniteProbability.expectation_mul, ha]
      have hcancel : (γ.1 : ℝ) * ((1 : ℝ) - (γ.1 : ℝ))⁻¹ = ((1 : ℝ) - (γ.1 : ℝ))⁻¹ - 1 := by
        field_simp [h1γ]; ring
      rw [hexp_sub, mul_sub, ← mul_assoc, hcancel, sub_mul, one_mul]
      linarith
    linarith [le_of_tendsto_of_tendsto hlimL hlimR hev]

end FiniteAvgMDP

end OptimizationDynamics
