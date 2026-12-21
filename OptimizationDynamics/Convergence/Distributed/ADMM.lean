/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Distributed.Extra
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Distributed Alternating Direction Method of Multipliers (ADMM) (`21.12`)

This module formalizes Decentralized Consensus ADMM over an undirected connected network with
symmetric doubly stochastic mixing matrix `W` having spectral mixing gap `ρ ∈ [0, 1)` over an
arbitrary real Hilbert space `H`:
- `IsDecentralizedADMM`: decoupled local proximal augmented-Lagrangian primal updates
  `g_{k+1,i} + q_{k,i} + c (x_{k+1,i} - (W̃ x_k)_i) = 0` (`g_{k+1,i} ∈ ∂f_i(x_{k+1,i})`)
  coupled with dual consensus updates `q_{k+1} = q_k + c ((I - W) / 2) x_{k+1}`.
- `admm_ergodic_convergence` (`[he2012]`): for general convex (possibly nonsmooth) local
  objectives and any penalty `c > 0`, the ergodic iterate `x̄_K = K⁻¹ ∑_{k=1}^K x_k` achieves
  `O(1 / K²)` consensus energy decay and `O(1 / K)` objective error decay.
- `admm_linear_convergence` (`[shi2014]`): for `μ`-strongly convex, `L`-smooth local objectives and
  any penalty `c > 0`, decentralized consensus ADMM converges linearly to the exact global
  minimizer `xStar`.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed Matrix
open scoped InnerProductSpace

section ADMM

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Consensus Laplacian matrix `(I - W) / 2` governing the dual update in Decentralized ADMM. -/
def admmLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (1 - W)

/-- Decentralized Consensus ADMM trajectory predicate with penalty parameter `c > 0` for local
objectives `f` and subgradients `g`: each agent `i` solves a decoupled local proximal problem and
updates its dual variable `q` using `(I - W) / 2`. -/
def IsDecentralizedADMM (W : Matrix V V ℝ) (c : ℝ) (f : V → H → ℝ)
    (x q g : ℕ → V → H) : Prop :=
  (∀ k i y, f i (x (k + 1) i) + ⟪g (k + 1) i, y - x (k + 1) i⟫_ℝ ≤ f i y) ∧
  (∀ k i, g (k + 1) i + q k i + c • (x (k + 1) i - mixVec (wTilde W) (x k) i) = 0) ∧
  (∀ k i, q (k + 1) i = q k i + c • mixVec (admmLaplacian W) (x (k + 1)) i)

omit [Nonempty V] in
private lemma mixVec_wTilde_add_admmLaplacian (W : Matrix V V ℝ) (v : V → H) :
    mixVec (wTilde W) v + mixVec (admmLaplacian W) v = v := by
  ext i
  simp only [Pi.add_apply, mixVec, wTilde, admmLaplacian, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  calc
    ∑ j : V, (((1 / 2 : ℝ) * ((if i = j then 1 else 0) + W i j)) • v j +
        ((1 / 2 : ℝ) * ((if i = j then 1 else 0) - W i j)) • v j)
      = ∑ j : V, (if i = j then (1 : ℝ) else 0) • v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← add_smul]
          congr 1; ring
    _ = v i := by
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]

private lemma admm_spectral_facts {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) :
    let mMin := (1 - ρ) / 2
    let sMin := (1 - ρ) / 2
    let φM : ℝ → ℝ := fun t ↦ max mMin (min 1 ((1 + t) / 2))
    let φS : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - min 1 t) / 2)
    let M := spectralMatrix W hW.1 φM
    let S := spectralMatrix W hW.1 φS
    M = wTilde W ∧
    S * S = admmLaplacian W ∧
    (∀ t, |t| ≤ 1 → mMin ≤ φM t ∧ φM t ≤ 1) ∧
    φS 1 = 0 ∧
    (∀ t, |t| ≤ ρ → sMin ≤ φS t ^ 2 ∧ φS t ≠ 0) := by
  intro mMin sMin φM φS M S
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have heig_bd : ∀ a : V, -ρ ≤ hW.1.eigenvalues a ∧ hW.1.eigenvalues a ≤ 1 := fun a ↦ by
    rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨_, hle⟩ | ⟨_, ha1⟩
    · have habs := abs_le.mp hle
      exact ⟨habs.1, habs.2.trans hρ_lt.le⟩
    · rw [ha1]; exact ⟨by linarith, le_refl 1⟩
  have hM_eq : M = wTilde W := by
    refine (spectralMatrix_eq_of_mulVec_basis hW.1 φM fun c ↦ ?_).symm
    have hbd := heig_bd c
    have hφ : φM (hW.1.eigenvalues c) = (1 + hW.1.eigenvalues c) / 2 := by
      dsimp only [φM, mMin]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hφ]
    simp only [wTilde, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      hW.1.mulVec_eigenvectorBasis, smul_add, smul_smul]
    module
  have hS_sq : S * S = admmLaplacian W := by
    rw [show S * S = spectralMatrix W hW.1 (fun t ↦ φS t * φS t) from
      spectralMatrix_mul W hW.1 φS φS]
    refine (spectralMatrix_eq_of_mulVec_basis hW.1 (fun t ↦ φS t * φS t) fun c ↦ ?_).symm
    have hbd := heig_bd c
    have hφ : φS (hW.1.eigenvalues c) * φS (hW.1.eigenvalues c) =
        (1 - hW.1.eigenvalues c) / 2 := by
      dsimp only [φS]
      rw [min_eq_right hbd.2, ← sq, Real.sq_sqrt (by linarith)]
    rw [hφ]
    simp only [admmLaplacian, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hW.1.mulVec_eigenvectorBasis, smul_sub, smul_smul]
    module
  have hφM_bd : ∀ t, |t| ≤ 1 → mMin ≤ φM t ∧ φM t ≤ 1 := fun t _ ↦ by
    dsimp only [φM, mMin]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hφS_one : φS 1 = 0 := by dsimp only [φS]; simp
  have hφS_bd : ∀ t, |t| ≤ ρ → sMin ≤ φS t ^ 2 ∧ φS t ≠ 0 := fun t ht ↦ by
    have habs := abs_le.mp ht
    have hlt1 : t ≤ 1 := habs.2.trans hρ_lt.le
    have hpos : 0 < (1 - t) / 2 := by linarith
    dsimp only [φS, sMin]
    rw [min_eq_right hlt1, Real.sq_sqrt hpos.le]
    exact ⟨by linarith, ne_of_gt (Real.sqrt_pos.mpr (by linarith))⟩
  exact ⟨hM_eq, hS_sq, hφM_bd, hφS_one, hφS_bd⟩

private lemma mixVec_spectralMatrix_sq {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) (v : V → H) :
    let φS : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - min 1 t) / 2)
    let S := spectralMatrix W hW.1 φS
    mixVec S (mixVec S v) = mixVec (admmLaplacian W) v := by
  intro φS S
  have hS_sq := (admm_spectral_facts hW).2.1
  rw [mixVec_spectralMatrix_mul]
  change mixVec (spectralMatrix W hW.1 (fun t ↦ φS t * φS t)) v = _
  rw [← spectralMatrix_mul W hW.1 φS φS, hS_sq]

private lemma mixVec_spectralMatrix_sum_zero {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ} (hφ1 : φ 1 = 0) (v : V → H) :
    ∑ i : V, mixVec (spectralMatrix W hW.1 φ) v i = 0 := by
  let S := spectralMatrix W hW.1 φ
  have hS_col : ∀ j : V, ∑ i : V, S i j = 0 := fun j ↦ by
    have hinner := sum_inner_mixVec_spectralMatrix W hW.1 φ (fun _ ↦ (1 : ℝ)) (Pi.single j 1)
    have hlhs : ∑ i : V, ⟪(1 : ℝ), mixVec S (Pi.single j 1) i⟫_ℝ = ∑ i : V, S i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mixVec, S, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    have hrhs : ∑ a : V, φ (hW.1.eigenvalues a) *
        ⟪basisCoeff hW.1.eigenvectorBasis (fun _ ↦ (1 : ℝ)) a,
          basisCoeff hW.1.eigenvectorBasis (Pi.single j (1 : ℝ)) a⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨hsum0, _⟩ | ⟨_, ha1⟩
      · have hb1 : basisCoeff hW.1.eigenvectorBasis (fun _ ↦ (1 : ℝ)) a = 0 := by
          simp only [basisCoeff, smul_eq_mul, mul_one, hsum0]
        rw [hb1, inner_zero_left, mul_zero]
      · rw [ha1, hφ1, zero_mul]
    rw [hlhs, hrhs] at hinner
    exact hinner
  simp only [mixVec]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_smul, hS_col j, zero_smul]

omit [Nonempty V] in
private lemma sum_inner_mixVec_spectralMatrix_comm (W : Matrix V V ℝ) (hW : W.IsHermitian)
    (φ : ℝ → ℝ) (u v : V → H) :
    ∑ i : V, ⟪mixVec (spectralMatrix W hW φ) u i, v i⟫_ℝ =
      ∑ i : V, ⟪u i, mixVec (spectralMatrix W hW φ) v i⟫_ℝ := by
  calc
    ∑ i : V, ⟪mixVec (spectralMatrix W hW φ) u i, v i⟫_ℝ
      = ∑ i : V, ⟪v i, mixVec (spectralMatrix W hW φ) u i⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    _ = ∑ a : V, φ (hW.eigenvalues a) *
          ⟪basisCoeff hW.eigenvectorBasis v a, basisCoeff hW.eigenvectorBasis u a⟫_ℝ :=
          sum_inner_mixVec_spectralMatrix W hW φ v u
    _ = ∑ a : V, φ (hW.eigenvalues a) *
          ⟪basisCoeff hW.eigenvectorBasis u a, basisCoeff hW.eigenvectorBasis v a⟫_ℝ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [real_inner_comm]
    _ = ∑ i : V, ⟪u i, mixVec (spectralMatrix W hW φ) v i⟫_ℝ :=
          (sum_inner_mixVec_spectralMatrix W hW φ u v).symm

private lemma spectralMatrix_quad_bounds {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ} {mMin mMax : ℝ}
    (hφ : ∀ t, |t| ≤ 1 → mMin ≤ φ t ∧ φ t ≤ mMax) (v : V → H) :
    mMin * ∑ i : V, ‖v i‖ ^ 2 ≤
        ∑ i : V, ⟪v i, mixVec (spectralMatrix W hW.1 φ) v i⟫_ℝ ∧
      ∑ i : V, ⟪v i, mixVec (spectralMatrix W hW.1 φ) v i⟫_ℝ ≤
        mMax * ∑ i : V, ‖v i‖ ^ 2 := by
  have heig_bd : ∀ a : V, |hW.1.eigenvalues a| ≤ 1 := fun a ↦ by
    rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨_, hle⟩ | ⟨_, ha1⟩
    · exact hle.trans hW.2.2.2.1.le
    · rw [ha1, abs_one]
  rw [sum_inner_mixVec_spectralMatrix, ← sum_norm_sq_eq_basis_sum hW.1.eigenvectorBasis]
  simp_rw [real_inner_self_eq_norm_sq, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (hφ _ (heig_bd a)).1 (sq_nonneg _),
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (hφ _ (heig_bd a)).2 (sq_nonneg _)⟩

private lemma spectralMatrix_quad_sq_le {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ}
    (hφ : ∀ t, |t| ≤ 1 → 0 ≤ φ t ∧ φ t ≤ 1) (v : V → H) :
    ∑ i : V, ‖mixVec (spectralMatrix W hW.1 φ) v i‖ ^ 2 ≤
      ∑ i : V, ⟪v i, mixVec (spectralMatrix W hW.1 φ) v i⟫_ℝ := by
  have heig_bd : ∀ a : V, |hW.1.eigenvalues a| ≤ 1 := fun a ↦ by
    rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨_, hle⟩ | ⟨_, ha1⟩
    · exact hle.trans hW.2.2.2.1.le
    · rw [ha1, abs_one]
  rw [sum_norm_sq_mixVec_spectralMatrix, sum_inner_mixVec_spectralMatrix]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]
  have hbd := hφ _ (heig_bd a)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

private lemma spectralMatrix_zeroSum_lb {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ} {sMin : ℝ}
    (hφ : ∀ t, |t| ≤ ρ → sMin ≤ φ t ^ 2) {z : V → H} (hz : ∑ i : V, z i = 0) :
    sMin * ∑ i : V, ‖z i‖ ^ 2 ≤
      ∑ i : V, ‖mixVec (spectralMatrix W hW.1 φ) z i‖ ^ 2 := by
  rw [sum_norm_sq_mixVec_spectralMatrix, ← sum_norm_sq_eq_basis_sum hW.1.eigenvectorBasis,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨_, hle⟩ | ⟨_, ha1⟩
  · exact mul_le_mul_of_nonneg_right (hφ _ hle) (sq_nonneg _)
  · have hbz := basisCoeff_zero_of_eig_one hW hz ha1
    change sMin * ‖basisCoeff hW.1.eigenvectorBasis z a‖ ^ 2 ≤ _
    rw [hbz, norm_zero, sq, mul_zero, mul_zero, mul_zero]

private lemma mixVec_spectralMatrix_const_zero {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ} (hφ1 : φ 1 = 0) (c : H) :
    mixVec (spectralMatrix W hW.1 φ) (fun _ ↦ c) = 0 := by
  refine eq_of_basisCoeff_eq hW.1.eigenvectorBasis fun a ↦ ?_
  rw [basisCoeff_mixVec_spectralMatrix]
  have hb0 : basisCoeff hW.1.eigenvectorBasis (0 : V → H) a = 0 := by
    simp only [basisCoeff, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  rw [hb0]
  rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨hsum0, _⟩ | ⟨_, ha1⟩
  · have hbc : basisCoeff hW.1.eigenvectorBasis (fun _ ↦ c) a = 0 := by
      simp only [basisCoeff, ← Finset.sum_smul, hsum0, zero_smul]
    rw [hbc, smul_zero]
  · rw [ha1, hφ1, zero_smul]

private lemma spectralMatrix_consensusEnergy_lb {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ} {sMin : ℝ}
    (hφ1 : φ 1 = 0) (hφ : ∀ t, |t| ≤ ρ → sMin ≤ φ t ^ 2) (v : V → H) :
    sMin * consensusEnergy v ≤ ∑ i : V, ‖mixVec (spectralMatrix W hW.1 φ) v i‖ ^ 2 := by
  let S := spectralMatrix W hW.1 φ
  have hS_const (c : H) := mixVec_spectralMatrix_const_zero hW hφ1 c
  have hS_shift : mixVec S (fun i ↦ v i - avgVec v) = mixVec S v := by
    have heq : (fun i ↦ v i - avgVec v) = v - (fun _ ↦ avgVec v) := rfl
    rw [heq, mixVec_sub, hS_const (avgVec v), sub_zero]
  have hlb := spectralMatrix_zeroSum_lb hW hφ (sum_sub_avgVec v)
  change sMin * consensusEnergy v ≤ ∑ i : V, ‖mixVec S v i‖ ^ 2
  rw [consensusEnergy, ← hS_shift]
  exact hlb

private lemma admm_dual_repr {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {c : ℝ} {x q : ℕ → V → H}
    (_hq0 : ∑ i : V, q 0 i = 0)
    (hupd : ∀ k i, q (k + 1) i = q k i + c • mixVec (admmLaplacian W) (x (k + 1)) i) :
    let φS : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - min 1 t) / 2)
    let S := spectralMatrix W hW.1 φS
    ∀ u₀ : V → H, (∑ i : V, u₀ i = 0) → mixVec S u₀ = q 0 →
    let u : ℕ → V → H := Nat.rec u₀ (fun k prev ↦ prev + c • mixVec S (x (k + 1)))
    (∀ k, ∑ i : V, u k i = 0) ∧
    (∀ k, q k = mixVec S (u k)) ∧
    (∀ k, u (k + 1) = u k + c • mixVec S (x (k + 1))) := by
  intro φS S u₀ hu₀_sum hu₀_eq u
  have hfacts := admm_spectral_facts hW
  have hφS_one : φS 1 = 0 := hfacts.2.2.2.1
  have hS_sum0 : ∀ v : V → H, ∑ i : V, mixVec S v i = 0 := fun v ↦
    mixVec_spectralMatrix_sum_zero hW hφS_one v
  have hu_sum : ∀ k, ∑ i : V, u k i = 0 := fun k ↦ by
    induction k with
    | zero => exact hu₀_sum
    | succ k ih =>
        have hdef : u (k + 1) = u k + c • mixVec S (x (k + 1)) := rfl
        simp only [hdef, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
          ih, hS_sum0, smul_zero, add_zero]
  have hq_eq : ∀ k, q k = mixVec S (u k) := fun k ↦ by
    induction k with
    | zero => exact hu₀_eq.symm
    | succ k ih =>
        have hdef : u (k + 1) = u k + c • mixVec S (x (k + 1)) := rfl
        ext i
        rw [hupd k i, ih, hdef, mixVec_add, Pi.add_apply]
        have hsmul : mixVec S (c • mixVec S (x (k + 1))) =
            c • mixVec S (mixVec S (x (k + 1))) := by
          ext j
          simp only [mixVec, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]
        rw [hsmul, Pi.smul_apply, mixVec_spectralMatrix_sq hW]
  exact ⟨hu_sum, hq_eq, fun k ↦ rfl⟩

private lemma admm_primal_rewrite {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {c : ℝ} {f : V → H → ℝ} {x q g : ℕ → V → H}
    (hadmm : IsDecentralizedADMM W c f x q g) :
    let φM : ℝ → ℝ := fun t ↦ max ((1 - ρ) / 2) (min 1 ((1 + t) / 2))
    let M := spectralMatrix W hW.1 φM
    ∀ k i, g (k + 1) i + q (k + 1) i +
      c • mixVec M (fun j ↦ x (k + 1) j - x k j) i = 0 := by
  intro φM M k i
  have hM_eq : M = wTilde W := (admm_spectral_facts hW).1
  have hprim := hadmm.2.1 k i
  have hdual := hadmm.2.2 k i
  have hsplit : mixVec M (fun j ↦ x (k + 1) j - x k j) i +
      mixVec (admmLaplacian W) (x (k + 1)) i =
      x (k + 1) i - mixVec (wTilde W) (x k) i := by
    rw [hM_eq]
    have hsub : (fun j ↦ x (k + 1) j - x k j) = x (k + 1) - x k := rfl
    rw [hsub, mixVec_sub, Pi.sub_apply]
    have hwa := congrFun (mixVec_wTilde_add_admmLaplacian W (x (k + 1))) i
    rw [Pi.add_apply] at hwa
    rw [← hwa]; abel
  calc
    g (k + 1) i + q (k + 1) i + c • mixVec M (fun j ↦ x (k + 1) j - x k j) i
      = g (k + 1) i + (q k i + c • mixVec (admmLaplacian W) (x (k + 1)) i) +
          c • mixVec M (fun j ↦ x (k + 1) j - x k j) i := by rw [hdual]
    _ = g (k + 1) i + q k i +
          c • (mixVec M (fun j ↦ x (k + 1) j - x k j) i +
            mixVec (admmLaplacian W) (x (k + 1)) i) := by
          rw [smul_add]; abel
    _ = g (k + 1) i + q k i + c • (x (k + 1) i - mixVec (wTilde W) (x k) i) := by
          rw [hsplit]
    _ = 0 := hprim

private lemma admm_one_step_energy {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {c : ℝ} (hc : 0 < c) {M S : Matrix V V ℝ}
    (hM_eq : M = spectralMatrix W hW.1 (fun t ↦ max ((1 - ρ) / 2) (min 1 ((1 + t) / 2))))
    (hS_eq : S = spectralMatrix W hW.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2)))
    (xStar : H) (uStar gStar : V → H) (hgStar_eq : mixVec S uStar + gStar = 0)
    (x u g : ℕ → V → H)
    (hu_step : ∀ k, u (k + 1) = u k + c • mixVec S (x (k + 1)))
    (hprim : ∀ k i, g (k + 1) i + mixVec S (u (k + 1)) i +
      c • mixVec M (fun j ↦ x (k + 1) j - x k j) i = 0)
    (k : ℕ) :
    let dx (m : ℕ) : V → H := fun i ↦ x m i - xStar
    let du (m : ℕ) : V → H := fun i ↦ u m i - uStar i
    let Vfun (m : ℕ) : ℝ :=
      (c / 2) * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ +
        (1 / (2 * c)) * ∑ i : V, ‖du m i‖ ^ 2
    Vfun (k + 1) +
      (c / 2) * ∑ i : V, ⟪dx (k + 1) i - dx k i,
        mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ +
      (1 / (2 * c)) * ∑ i : V, ‖du (k + 1) i - du k i‖ ^ 2 +
      ∑ i : V, ⟪g (k + 1) i - gStar i, dx (k + 1) i⟫_ℝ = Vfun k := by
  intro dx du Vfun
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hS_const : ∀ z : H, mixVec S (fun _ ↦ z) = 0 := fun z ↦ by
    rw [hS_eq]
    exact mixVec_spectralMatrix_const_zero hW (admm_spectral_facts hW).2.2.2.1 z
  have hS_dx : mixVec S (dx (k + 1)) = mixVec S (x (k + 1)) := by
    have heq : dx (k + 1) = x (k + 1) - (fun _ ↦ xStar) := rfl
    rw [heq, mixVec_sub, hS_const xStar, sub_zero]
  have hM_comm : ∀ a b : V → H,
      ∑ i : V, ⟪mixVec M a i, b i⟫_ℝ = ∑ i : V, ⟪a i, mixVec M b i⟫_ℝ := by
    intro a b; rw [hM_eq]; exact sum_inner_mixVec_spectralMatrix_comm W hW.1 _ a b
  have hS_comm : ∀ a b : V → H,
      ∑ i : V, ⟪mixVec S a i, b i⟫_ℝ = ∑ i : V, ⟪a i, mixVec S b i⟫_ℝ := by
    intro a b; rw [hS_eq]; exact sum_inner_mixVec_spectralMatrix_comm W hW.1 _ a b
  have h0 : ∑ i : V, ⟪g (k + 1) i - gStar i + mixVec S (du (k + 1)) i +
      c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdu : mixVec S (du (k + 1)) i = mixVec S (u (k + 1)) i - mixVec S uStar i := by
      have : du (k + 1) = u (k + 1) - uStar := rfl
      rw [this, mixVec_sub, Pi.sub_apply]
    have hdx_diff : (fun j ↦ dx (k + 1) j - dx k j) = (fun j ↦ x (k + 1) j - x k j) := by
      ext j; dsimp only [dx]; abel
    have hgu : gStar i + mixVec S uStar i = 0 := by
      have h := congrFun hgStar_eq i
      rw [Pi.add_apply, Pi.zero_apply] at h
      rw [add_comm]; exact h
    have heq0 : g (k + 1) i - gStar i + mixVec S (du (k + 1)) i +
        c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i = 0 := by
      rw [hdu, hdx_diff]
      have h1 := hprim k i
      have h2 : g (k + 1) i - gStar i + (mixVec S (u (k + 1)) i - mixVec S uStar i) +
          c • mixVec M (fun j ↦ x (k + 1) j - x k j) i =
          (g (k + 1) i + mixVec S (u (k + 1)) i +
            c • mixVec M (fun j ↦ x (k + 1) j - x k j) i) - (gStar i + mixVec S uStar i) := by
        abel
      rw [h2, h1, hgu, sub_self]
    rw [heq0, inner_zero_left]
  have hsplit_sum :
      ∑ i : V, ⟪g (k + 1) i - gStar i, dx (k + 1) i⟫_ℝ +
        ∑ i : V, ⟪mixVec S (du (k + 1)) i, dx (k + 1) i⟫_ℝ +
        c * ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i,
          dx (k + 1) i⟫_ℝ = 0 := by
    rw [← h0, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_left, inner_add_left, real_inner_smul_left]
  have hS_term :
      ∑ i : V, ⟪mixVec S (du (k + 1)) i, dx (k + 1) i⟫_ℝ =
        (1 / (2 * c)) * (∑ i : V, ‖du (k + 1) i‖ ^ 2 - ∑ i : V, ‖du k i‖ ^ 2 +
          ∑ i : V, ‖du (k + 1) i - du k i‖ ^ 2) := by
    rw [hS_comm, hS_dx]
    have hdu_step : ∀ i,
        mixVec S (x (k + 1)) i = c⁻¹ • (du (k + 1) i - du k i) := fun i ↦ by
      have hu := congrFun (hu_step k) i
      dsimp only [du]
      rw [Pi.add_apply, Pi.smul_apply] at hu
      have hsub : u (k + 1) i - uStar i - (u k i - uStar i) = c • mixVec S (x (k + 1)) i := by
        rw [hu]; abel
      rw [hsub, inv_smul_smul₀ hc_ne]
    calc
      ∑ i : V, ⟪du (k + 1) i, mixVec S (x (k + 1)) i⟫_ℝ
        = c⁻¹ * ∑ i : V, ⟪du (k + 1) i, du (k + 1) i - du k i⟫_ℝ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hdu_step i, real_inner_smul_right]
      _ = (1 / (2 * c)) * ∑ i : V, (‖du (k + 1) i‖ ^ 2 - ‖du k i‖ ^ 2 +
            ‖du (k + 1) i - du k i‖ ^ 2) := by
            have hid : ∀ i, 2 * ⟪du (k + 1) i, du (k + 1) i - du k i⟫_ℝ =
                ‖du (k + 1) i‖ ^ 2 - ‖du k i‖ ^ 2 +
                  ‖du (k + 1) i - du k i‖ ^ 2 := fun i ↦ by
              have h := norm_sub_sq_real (du (k + 1) i) (du k i)
              have h2 : ⟪du (k + 1) i, du (k + 1) i - du k i⟫_ℝ =
                  ‖du (k + 1) i‖ ^ 2 - ⟪du (k + 1) i, du k i⟫_ℝ := by
                rw [inner_sub_right, real_inner_self_eq_norm_sq]
              linarith
            have hsum_id : 2 * ∑ i : V, ⟪du (k + 1) i, du (k + 1) i - du k i⟫_ℝ =
                ∑ i : V, (‖du (k + 1) i‖ ^ 2 - ‖du k i‖ ^ 2 +
                  ‖du (k + 1) i - du k i‖ ^ 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ hid i
            rw [← hsum_id]
            field_simp [hc_ne]
      _ = (1 / (2 * c)) * (∑ i : V, ‖du (k + 1) i‖ ^ 2 - ∑ i : V, ‖du k i‖ ^ 2 +
            ∑ i : V, ‖du (k + 1) i - du k i‖ ^ 2) := by
            congr 1
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hM_term :
      c * ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ =
        (c / 2) * (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ -
          ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ +
          ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ) := by
    have hM_lin : ∀ a b : V → H, mixVec M (fun j ↦ a j - b j) = mixVec M a - mixVec M b :=
      fun a b ↦ mixVec_sub M a b
    have h2 :
        2 * ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ =
          ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ -
          ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ +
          ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ := by
      have hcomm1 : ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx k) i⟫_ℝ =
          ∑ i : V, ⟪dx k i, mixVec M (dx (k + 1)) i⟫_ℝ := by
        rw [← hM_comm]
        exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
      have h1 : ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ =
          ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ -
            ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx k) i⟫_ℝ := by
        rw [hM_lin]
        have hsub : ∑ i : V, ⟪(mixVec M (dx (k + 1)) - mixVec M (dx k)) i, dx (k + 1) i⟫_ℝ =
            ∑ i : V, ⟪mixVec M (dx (k + 1)) i, dx (k + 1) i⟫_ℝ -
              ∑ i : V, ⟪mixVec M (dx k) i, dx (k + 1) i⟫_ℝ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.sub_apply, inner_sub_left]
        rw [hsub, hM_comm (dx (k + 1)) (dx (k + 1)), hM_comm (dx k) (dx (k + 1)), hcomm1]
      have hdiff : ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ =
          ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ -
            2 * ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx k) i⟫_ℝ +
            ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ := by
        rw [hM_lin]
        have hsum_exp : ∑ i : V, ⟪dx (k + 1) i - dx k i,
              (mixVec M (dx (k + 1)) - mixVec M (dx k)) i⟫_ℝ =
            ∑ i : V, (⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ -
              ⟪dx (k + 1) i, mixVec M (dx k) i⟫_ℝ -
              ⟪dx k i, mixVec M (dx (k + 1)) i⟫_ℝ +
              ⟪dx k i, mixVec M (dx k) i⟫_ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.sub_apply, inner_sub_left, inner_sub_right, inner_sub_right]
          ring
        rw [hsum_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← hcomm1]
        ring
      linarith
    calc
      c * ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ
        = (c / 2) * (2 * ∑ i : V,
            ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ) := by
            ring
      _ = (c / 2) * (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ -
            ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ +
            ∑ i : V, ⟪dx (k + 1) i - dx k i,
              mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ) := by
            rw [h2]
  rw [hS_term, hM_term] at hsplit_sum
  dsimp only [Vfun]
  linarith

/-- Ergodic `O(1 / K)` objective error and `O(1 / K²)` consensus energy convergence of
Decentralized Consensus ADMM for general convex (possibly nonsmooth) local objectives (`[he2012]`).
This theorem differs from `[he2012]` Theorem 4.1 by formulating the decentralized network
consensus splitting over an arbitrary real Hilbert space `H` using the spectral mixing square-root
`S = ((I - W)/2)^(1/2)`. -/
@[main_result, cite he2012 "Theorem 4.1, O(1/t) ergodic convergence of ADMM" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := douglasRachford) (mode := ergodic)
    (rate := "O(1 / K) ergodic objective gap and O(1 / K²) consensus energy decay")]
theorem admm_ergodic_convergence
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {c : ℝ} (hc : 0 < c)
    {f : V → H → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    {xStar : H} {gStar : V → H}
    (hgStar_sum : ∑ i : V, gStar i = 0)
    (hgStar_opt : ∀ i y, f i xStar + ⟪gStar i, y - xStar⟫_ℝ ≤ f i y)
    {x q g : ℕ → V → H} (hq0 : ∑ i : V, q 0 i = 0)
    (hadmm : IsDecentralizedADMM W c f x q g) :
    let S := spectralMatrix W hW.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    ∃ u₀ uStar : V → H,
      (∑ i : V, u₀ i = 0) ∧ mixVec S u₀ = q 0 ∧
      (∑ i : V, uStar i = 0) ∧ mixVec S uStar = -gStar ∧
      ∀ K : ℕ, 0 < K →
        let xBar : V → H := fun i ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 1) i
        let V₀ : ℝ := (c / 2) * ∑ i : V, ‖x 0 i - xStar‖ ^ 2 +
          (1 / (2 * c)) * ∑ i : V, ‖u₀ i - uStar i‖ ^ 2
        consensusEnergy xBar ≤ 16 * V₀ / (c * (1 - ρ) * (K : ℝ) ^ 2) ∧
        |∑ i : V, f i (xBar i) - ∑ i : V, f i xStar| ≤
          (V₀ + 4 * Real.sqrt ((∑ i : V, ‖gStar i‖ ^ 2) *
            (V₀ / (c * (1 - ρ))))) / (K : ℝ) := by
  intro S
  have hfacts := admm_spectral_facts hW
  have hφS_bd := hfacts.2.2.2.2
  have hφS_one := hfacts.2.2.2.1
  have hφM_bd := hfacts.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hS_nz : ∀ t, |t| ≤ ρ → Real.sqrt ((1 - min 1 t) / 2) ≠ 0 :=
    fun t ht ↦ (hφS_bd t ht).2
  obtain ⟨u₀, hu₀_sum, hu₀_eq⟩ := spectralMatrix_solve_zero_sum hW hS_nz (q 0) hq0
  have hngStar_sum : ∑ i : V, (-gStar) i = 0 := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hgStar_sum, neg_zero]
  obtain ⟨uStar, huStar_sum, huStar_eq⟩ :=
    spectralMatrix_solve_zero_sum hW hS_nz (-gStar) hngStar_sum
  refine ⟨u₀, uStar, hu₀_sum, hu₀_eq, huStar_sum, huStar_eq, ?_⟩
  let u : ℕ → V → H := Nat.rec u₀ (fun k prev ↦ prev + c • mixVec S (x (k + 1)))
  have hdual := admm_dual_repr hW hq0 hadmm.2.2 u₀ hu₀_sum hu₀_eq
  have hu_q : ∀ k, q k = mixVec S (u k) := hdual.2.1
  have hu_step : ∀ k, u (k + 1) = u k + c • mixVec S (x (k + 1)) := hdual.2.2
  have hprim_re := admm_primal_rewrite hW hadmm
  let M := spectralMatrix W hW.1 (fun t ↦ max ((1 - ρ) / 2) (min 1 ((1 + t) / 2)))
  have hprim : ∀ k i, g (k + 1) i + mixVec S (u (k + 1)) i +
      c • mixVec M (fun j ↦ x (k + 1) j - x k j) i = 0 := fun k i ↦ by
    simpa only [← hu_q (k + 1)] using hprim_re k i
  have hgStar_add : mixVec S uStar + gStar = 0 := by rw [huStar_eq, neg_add_cancel]
  let dx : ℕ → V → H := fun m i ↦ x m i - xStar
  let du : ℕ → V → H := fun m i ↦ u m i - uStar i
  let Vfun : ℕ → ℝ := fun m ↦
    (c / 2) * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ +
      (1 / (2 * c)) * ∑ i : V, ‖du m i‖ ^ 2
  have hstep_breg : ∀ k,
      Vfun (k + 1) +
        ∑ i : V, (f i (x (k + 1) i) - f i xStar -
          ⟪gStar i, x (k + 1) i - xStar⟫_ℝ) ≤ Vfun k := by
    intro k
    have hen := admm_one_step_energy hW hc rfl rfl xStar uStar gStar
      hgStar_add x u g hu_step hprim k
    have hsubgrad : ∑ i : V, (f i (x (k + 1) i) - f i xStar - ⟪gStar i, dx (k + 1) i⟫_ℝ) ≤
        ∑ i : V, ⟪g (k + 1) i - gStar i, dx (k + 1) i⟫_ℝ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := hadmm.1 k i xStar
      have h2 : f i (x (k + 1) i) - f i xStar ≤ ⟪g (k + 1) i, x (k + 1) i - xStar⟫_ℝ := by
        have hneg : -⟪g (k + 1) i, xStar - x (k + 1) i⟫_ℝ =
            ⟪g (k + 1) i, x (k + 1) i - xStar⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        linarith
      rw [inner_sub_left]
      dsimp only [dx]
      linarith
    have hM_nn : 0 ≤ (c / 2) * ∑ i : V,
        ⟪dx (k + 1) i - dx k i, mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ := by
      have hm_nn : 0 ≤ (1 - ρ) / 2 := by linarith
      have hqb := (spectralMatrix_quad_bounds hW hφM_bd (fun j ↦ dx (k + 1) j - dx k j)).1
      exact mul_nonneg (by positivity)
        (le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hqb)
    have hdu_nn : 0 ≤ (1 / (2 * c)) * ∑ i : V, ‖du (k + 1) i - du k i‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [dx] at hsubgrad
    dsimp only [Vfun]
    linarith
  have hbreg_nn : ∀ k i,
      0 ≤ f i (x (k + 1) i) - f i xStar - ⟪gStar i, x (k + 1) i - xStar⟫_ℝ := by
    intro k i
    have hopt := hgStar_opt i (x (k + 1) i)
    linarith
  have hV_noninc : ∀ k, Vfun (k + 1) ≤ Vfun k := fun k ↦ by
    have hs := hstep_breg k
    have hsum_nn : 0 ≤ ∑ i : V,
        (f i (x (k + 1) i) - f i xStar - ⟪gStar i, x (k + 1) i - xStar⟫_ℝ) :=
      Finset.sum_nonneg fun i _ ↦ hbreg_nn k i
    linarith
  have hV_le0 : ∀ K, Vfun K ≤ Vfun 0 := fun K ↦ by
    induction K with
    | zero => exact le_rfl
    | succ k ih => exact (hV_noninc k).trans ih
  have htele : ∀ K, ∑ k ∈ Finset.range K,
      ∑ i : V, (f i (x (k + 1) i) - f i xStar -
        ⟪gStar i, x (k + 1) i - xStar⟫_ℝ) ≤ Vfun 0 := by
    intro K
    induction K with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have hm_nn : 0 ≤ (1 - ρ) / 2 := by linarith
        have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx 0)).1
        have hdx_nn : 0 ≤ (c / 2) * ∑ i : V, ⟪dx 0 i, mixVec M (dx 0) i⟫_ℝ :=
          mul_nonneg (by positivity)
            (le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hqb)
        have hdu_nn : 0 ≤ (1 / (2 * c)) * ∑ i : V, ‖du 0 i‖ ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        dsimp only [Vfun]; linarith
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have hV_nn : 0 ≤ Vfun k := by
          have hm_nn : 0 ≤ (1 - ρ) / 2 := by linarith
          have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx k)).1
          have hdx_nn : 0 ≤ (c / 2) * ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ :=
            mul_nonneg (by positivity)
              (le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hqb)
          have hdu_nn : 0 ≤ (1 / (2 * c)) * ∑ i : V, ‖du k i‖ ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          dsimp only [Vfun]; linarith
        have hsum_step : ∑ m ∈ Finset.range (k + 1), (Vfun m - Vfun (m + 1)) =
            Vfun 0 - Vfun (k + 1) := by
          clear hV_nn ih
          induction k with
          | zero => simp
          | succ m ihm =>
              rw [Finset.sum_range_succ, ihm]; ring
        have hle : ∑ m ∈ Finset.range (k + 1),
            ∑ i : V, (f i (x (m + 1) i) - f i xStar - ⟪gStar i, x (m + 1) i - xStar⟫_ℝ) ≤
            ∑ m ∈ Finset.range (k + 1), (Vfun m - Vfun (m + 1)) := by
          refine Finset.sum_le_sum fun m _ ↦ by linarith [hstep_breg m]
        have hV_k1_nn : 0 ≤ Vfun (k + 1) := by
          have hm_nn : 0 ≤ (1 - ρ) / 2 := by linarith
          have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx (k + 1))).1
          have hdx_nn : 0 ≤
              (c / 2) * ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ :=
            mul_nonneg (by positivity)
              (le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hqb)
          have hdu_nn : 0 ≤ (1 / (2 * c)) * ∑ i : V, ‖du (k + 1) i‖ ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          dsimp only [Vfun]; linarith
        rw [← Finset.sum_range_succ]
        linarith
  intro K hK_pos xBar V₀
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_real_pos
  have hV0_bd : Vfun 0 ≤ V₀ := by
    have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx 0)).2
    rw [one_mul] at hqb
    have hu0 : u 0 = u₀ := rfl
    dsimp only [Vfun, V₀, dx, du] at hqb ⊢
    rw [hu0]
    linarith [mul_le_mul_of_nonneg_left hqb (show 0 ≤ c / 2 by positivity)]
  have hV0_nn : 0 ≤ V₀ := by
    dsimp only [V₀]
    positivity
  have hS_xBar : ∀ i, mixVec S xBar i = (c * K)⁻¹ • (du K i - du 0 i) := fun i ↦ by
    have hsum_S : c • ∑ k ∈ Finset.range K, mixVec S (x (k + 1)) = du K - du 0 := by
      clear hK_pos hK_real_pos hK_ne hV0_bd hV0_nn htele
      induction K with
      | zero => simp
      | succ m ihm =>
          rw [Finset.sum_range_succ, smul_add, ihm]
          ext j
          have hu := congrFun (hu_step m) j
          dsimp only [du]
          rw [Pi.add_apply, Pi.smul_apply] at hu
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [hu]; abel
    have hsum_xBar : ∑ k ∈ Finset.range K, mixVec S (x (k + 1)) i =
        (K : ℝ) • mixVec S xBar i := by
      have hxBar_sum : ∑ k ∈ Finset.range K, x (k + 1) = (K : ℝ) • xBar := by
        ext j
        simp only [xBar, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hK_ne, one_smul,
          Finset.sum_apply]
      have hlin : ∑ k ∈ Finset.range K, mixVec S (x (k + 1)) i =
          mixVec S (∑ k ∈ Finset.range K, x (k + 1)) i := by
        simp only [mixVec, Finset.sum_apply, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hlin, hxBar_sum]
      simp only [mixVec, Pi.smul_apply, smul_comm _ (K : ℝ), Finset.smul_sum]
    have hi := congrFun hsum_S i
    rw [Pi.smul_apply, Finset.sum_apply, hsum_xBar, smul_smul] at hi
    rw [Pi.sub_apply] at hi
    have hck_ne : c * (K : ℝ) ≠ 0 := mul_ne_zero hc.ne' hK_ne
    rw [← hi, inv_smul_smul₀ hck_ne]
  have hdu_bd : ∀ m, ∑ i : V, ‖du m i‖ ^ 2 ≤ 2 * c * V₀ := fun m ↦ by
    have hm_nn : 0 ≤ (1 - ρ) / 2 := by linarith
    have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx m)).1
    have hdx_nn : 0 ≤ (c / 2) * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ :=
      mul_nonneg (by positivity)
        (le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hqb)
    have hVm := (hV_le0 m).trans hV0_bd
    dsimp only [Vfun] at hVm
    have h1 : (1 / (2 * c)) * ∑ i : V, ‖du m i‖ ^ 2 ≤ V₀ := by linarith
    calc
      ∑ i : V, ‖du m i‖ ^ 2 = (2 * c) * ((1 / (2 * c)) * ∑ i : V, ‖du m i‖ ^ 2) := by
          field_simp [hc.ne']
      _ ≤ (2 * c) * V₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * c * V₀ := by ring
  have hS_norm_bd : ∑ i : V, ‖mixVec S xBar i‖ ^ 2 ≤ 8 * V₀ / (c * (K : ℝ) ^ 2) := by
    calc
      ∑ i : V, ‖mixVec S xBar i‖ ^ 2
        = ∑ i : V, ‖(c * K)⁻¹ • (du K i - du 0 i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hS_xBar i]
      _ = (c * (K : ℝ))⁻¹ ^ 2 * ∑ i : V, ‖du K i - du 0 i‖ ^ 2 := by
            simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      _ ≤ (c * (K : ℝ))⁻¹ ^ 2 *
            (2 * ∑ i : V, ‖du K i‖ ^ 2 + 2 * ∑ i : V, ‖du 0 i‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htri := norm_sub_le (du K i) (du 0 i)
            nlinarith [sq_nonneg (‖du K i‖ - ‖du 0 i‖), norm_nonneg (du K i - du 0 i),
              norm_nonneg (du K i), norm_nonneg (du 0 i)]
      _ ≤ (c * (K : ℝ))⁻¹ ^ 2 * (2 * (2 * c * V₀) + 2 * (2 * c * V₀)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            linarith [hdu_bd K, hdu_bd 0]
      _ = 8 * V₀ / (c * (K : ℝ) ^ 2) := by
            field_simp [hc.ne', hK_ne]; ring
  have hcons_bd : consensusEnergy xBar ≤ 16 * V₀ / (c * (1 - ρ) * (K : ℝ) ^ 2) := by
    have hlb := spectralMatrix_consensusEnergy_lb hW hφS_one (fun t ht ↦ (hφS_bd t ht).1) xBar
    change ((1 - ρ) / 2) * consensusEnergy xBar ≤ ∑ i : V, ‖mixVec S xBar i‖ ^ 2 at hlb
    have h1r : 0 < 1 - ρ := by linarith
    calc
      consensusEnergy xBar = ((1 - ρ) / 2)⁻¹ * (((1 - ρ) / 2) * consensusEnergy xBar) := by
          field_simp [h1r.ne']
      _ ≤ ((1 - ρ) / 2)⁻¹ * (8 * V₀ / (c * (K : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hlb.trans hS_norm_bd) (by positivity)
      _ = 16 * V₀ / (c * (1 - ρ) * (K : ℝ) ^ 2) := by
          field_simp [h1r.ne', hc.ne', hK_ne]; ring
  refine ⟨hcons_bd, ?_⟩
  have hjensen : ∀ i : V,
      f i (xBar i) ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f i (x (k + 1) i) := by
    intro i
    have hcvx := hf i
    have hw_nn : ∀ k ∈ Finset.range K, 0 ≤ ((K : ℝ)⁻¹ : ℝ) := fun _ _ ↦ by positivity
    have hw_sum : ∑ _k ∈ Finset.range K, ((K : ℝ)⁻¹ : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_ne]
    have hx_mem : ∀ k ∈ Finset.range K, x (k + 1) i ∈ (Set.univ : Set H) :=
      fun _ _ ↦ trivial
    have hle := ConvexOn.map_sum_le hcvx hw_nn hw_sum hx_mem
    have hleft : ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ • x (k + 1) i = xBar i := by
      simp only [xBar, ← Finset.smul_sum]
    have hright : ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ * f i (x (k + 1) i) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f i (x (k + 1) i) := by rw [← Finset.mul_sum]
    rw [← hleft]
    exact hle.trans_eq hright
  have hobj_gap_ub :
      ∑ i : V, (f i (xBar i) - f i xStar - ⟪gStar i, xBar i - xStar⟫_ℝ) ≤ V₀ / (K : ℝ) := by
    calc
      ∑ i : V, (f i (xBar i) - f i xStar - ⟪gStar i, xBar i - xStar⟫_ℝ)
        ≤ ∑ i : V, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
            (f i (x (k + 1) i) - f i xStar - ⟪gStar i, x (k + 1) i - xStar⟫_ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlin : ∑ k ∈ Finset.range K,
                (f i (x (k + 1) i) - f i xStar - ⟪gStar i, x (k + 1) i - xStar⟫_ℝ) =
                (∑ k ∈ Finset.range K, f i (x (k + 1) i)) - (K : ℝ) * f i xStar -
                  ⟪gStar i, ∑ k ∈ Finset.range K, (x (k + 1) i - xStar)⟫_ℝ := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← inner_sum]
            have hinner_eq :
                (K : ℝ)⁻¹ * ⟪gStar i, ∑ k ∈ Finset.range K, (x (k + 1) i - xStar)⟫_ℝ =
                  ⟪gStar i, xBar i - xStar⟫_ℝ := by
              rw [← real_inner_smul_right, Finset.sum_sub_distrib, smul_sub]
              congr 2
              simp only [Finset.sum_const, Finset.card_range,
                ← Nat.cast_smul_eq_nsmul ℝ K, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
            rw [hlin, mul_sub, mul_sub, hinner_eq]
            have hconst : (K : ℝ)⁻¹ * ((K : ℝ) * f i xStar) = f i xStar := by
              field_simp [hK_ne]
            rw [hconst]
            linarith [hjensen i]
      _ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∑ i : V,
            (f i (x (k + 1) i) - f i xStar - ⟪gStar i, x (k + 1) i - xStar⟫_ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (K : ℝ)⁻¹ * Vfun 0 := mul_le_mul_of_nonneg_left (htele K) (by positivity)
      _ ≤ (K : ℝ)⁻¹ * V₀ := mul_le_mul_of_nonneg_left hV0_bd (by positivity)
      _ = V₀ / (K : ℝ) := by rw [inv_mul_eq_div]
  have hobj_gap_lb : ∑ i : V, ⟪gStar i, xBar i - xStar⟫_ℝ ≤
      ∑ i : V, (f i (xBar i) - f i xStar) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [hgStar_opt i (xBar i)]
  have hinner_bd : |∑ i : V, ⟪gStar i, xBar i - xStar⟫_ℝ| ≤
      4 * Real.sqrt ((∑ i : V, ‖gStar i‖ ^ 2) * (V₀ / (c * (1 - ρ)))) / (K : ℝ) := by
    have hshift : ∑ i : V, ⟪gStar i, xBar i - xStar⟫_ℝ =
        ∑ i : V, ⟪gStar i, xBar i - avgVec xBar⟫_ℝ := by
      have hz : ∑ i : V, ⟪gStar i, avgVec xBar - xStar⟫_ℝ = 0 := by
        rw [← sum_inner, hgStar_sum, inner_zero_left]
      have hsplit : ∑ i : V, ⟪gStar i, xBar i - xStar⟫_ℝ =
          ∑ i : V, ⟪gStar i, xBar i - avgVec xBar⟫_ℝ +
            ∑ i : V, ⟪gStar i, avgVec xBar - xStar⟫_ℝ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_add_right]
        congr 1; abel
      rw [hsplit, hz, add_zero]
    rw [hshift]
    have hcs1 : |∑ i : V, ⟪gStar i, xBar i - avgVec xBar⟫_ℝ| ≤
        ∑ i : V, ‖gStar i‖ * ‖xBar i - avgVec xBar‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
    have hcs2 : (∑ i : V, ‖gStar i‖ * ‖xBar i - avgVec xBar‖) ^ 2 ≤
        (∑ i : V, ‖gStar i‖ ^ 2) * consensusEnergy xBar := by
      simpa only [consensusEnergy] using Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (fun i ↦ ‖gStar i‖) (fun i ↦ ‖xBar i - avgVec xBar‖)
    have hprod : (∑ i : V, ‖gStar i‖ ^ 2) * consensusEnergy xBar ≤
        (4 / (K : ℝ)) ^ 2 * ((∑ i : V, ‖gStar i‖ ^ 2) * (V₀ / (c * (1 - ρ)))) := by
      have h1 : (∑ i : V, ‖gStar i‖ ^ 2) * consensusEnergy xBar ≤
          (∑ i : V, ‖gStar i‖ ^ 2) * (16 * V₀ / (c * (1 - ρ) * (K : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcons_bd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc
        (∑ i : V, ‖gStar i‖ ^ 2) * consensusEnergy xBar
          ≤ (∑ i : V, ‖gStar i‖ ^ 2) * (16 * V₀ / (c * (1 - ρ) * (K : ℝ) ^ 2)) := h1
        _ = (4 / (K : ℝ)) ^ 2 * ((∑ i : V, ‖gStar i‖ ^ 2) * (V₀ / (c * (1 - ρ)))) := by
            field_simp [hK_ne]; ring
    have hsq : (∑ i : V, ‖gStar i‖ * ‖xBar i - avgVec xBar‖) ^ 2 ≤
        (4 * Real.sqrt ((∑ i : V, ‖gStar i‖ ^ 2) *
          (V₀ / (c * (1 - ρ)))) / (K : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (∑ i : V, ‖gStar i‖ ^ 2) * (V₀ / (c * (1 - ρ))) := by
        have h1r : 0 < 1 - ρ := by linarith
        exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      calc
        (∑ i : V, ‖gStar i‖ * ‖xBar i - avgVec xBar‖) ^ 2
          ≤ (4 / (K : ℝ)) ^ 2 * ((∑ i : V, ‖gStar i‖ ^ 2) * (V₀ / (c * (1 - ρ)))) :=
            hcs2.trans hprod
        _ = (4 * Real.sqrt ((∑ i : V, ‖gStar i‖ ^ 2) *
              (V₀ / (c * (1 - ρ)))) / (K : ℝ)) ^ 2 := by
            symm
            rw [div_pow, mul_pow, Real.sq_sqrt hnn]
            ring_nf
    have hrhs_nn : 0 ≤ 4 * Real.sqrt ((∑ i : V, ‖gStar i‖ ^ 2) *
        (V₀ / (c * (1 - ρ)))) / (K : ℝ) := by
      positivity
    exact hcs1.trans (le_of_sq_le_sq hsq hrhs_nn)
  have hsum_split : ∑ i : V, f i (xBar i) - ∑ i : V, f i xStar =
      ∑ i : V, (f i (xBar i) - f i xStar - ⟪gStar i, xBar i - xStar⟫_ℝ) +
        ∑ i : V, ⟪gStar i, xBar i - xStar⟫_ℝ := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hsum_split]
  have habs_g := abs_le.mp hinner_bd
  have hfirst_nn : 0 ≤ ∑ i : V,
      (f i (xBar i) - f i xStar - ⟪gStar i, xBar i - xStar⟫_ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    linarith [hgStar_opt i (xBar i)]
  rw [abs_le]
  constructor
  · have hV0_k_nn : 0 ≤ V₀ / (K : ℝ) := div_nonneg hV0_nn hK_real_pos.le
    rw [add_div]
    linarith [habs_g.1]
  · rw [add_div]
    linarith [hobj_gap_ub, habs_g.2]

private lemma subgrad_eq_fderiv {f : H → ℝ} {F x g : H}
    (hF : HasFDerivAt f (innerSL ℝ F) x)
    (hsub : ∀ y, f x + ⟪g, y - x⟫_ℝ ≤ f y) :
    g = F := by
  by_contra hne
  let d := g - F
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hbound : ∀ᶠ y in nhds x,
      ‖f y - f x - ⟪F, y - x⟫_ℝ‖ ≤ (‖d‖ / 2) * ‖y - x‖ := by
    simpa only [innerSL_apply_apply] using hF.isLittleO.bound (half_pos hd_pos)
  have htend : Filter.Tendsto (fun t : ℝ ↦ x + t • d)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : x + (0 : ℝ) • d = x := by simp
    have hlim := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [h0] using hlim
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < t ∧ ‖f (x + t • d) - f x - ⟪F, (x + t • d) - x⟫_ℝ‖ ≤
        (‖d‖ / 2) * ‖(x + t • d) - x‖ :=
    eventually_nhdsWithin_of_forall (fun _ ht ↦ ht) |>.and (htend.eventually hbound)
  obtain ⟨t, ht_pos, hft⟩ := hev.exists
  have hnorm : ‖(x + t • d) - x‖ = t * ‖d‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hinnerF : ⟪F, (x + t • d) - x⟫_ℝ = t * ⟪F, d⟫_ℝ := by
    rw [add_sub_cancel_left, real_inner_smul_right]
  have hupper : f (x + t • d) - f x ≤ t * ⟪F, d⟫_ℝ + t * (‖d‖ ^ 2 / 2) := by
    have h1 := (abs_le.mp hft).2
    rw [hinnerF, hnorm] at h1
    linarith [show (‖d‖ / 2) * (t * ‖d‖) = t * (‖d‖ ^ 2 / 2) by ring]
  have hlower : t * ⟪g, d⟫_ℝ ≤ f (x + t • d) - f x := by
    have h2 := hsub (x + t • d)
    have hinnerg : ⟪g, (x + t • d) - x⟫_ℝ = t * ⟪g, d⟫_ℝ := by
      rw [add_sub_cancel_left, real_inner_smul_right]
    linarith
  have hd_sq : ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 / 2 := by
    have hdiv : ⟪g, d⟫_ℝ ≤ ⟪F, d⟫_ℝ + ‖d‖ ^ 2 / 2 :=
      le_of_mul_le_mul_left (by linarith) ht_pos
    have h_ip : ⟪g, d⟫_ℝ - ⟪F, d⟫_ℝ = ‖d‖ ^ 2 := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_sq d
    linarith
  nlinarith [sq_pos_of_pos hd_pos]

/-- Unconditional global linear convergence of Decentralized Consensus ADMM for `μ`-strongly
convex, `L`-smooth local objectives and any penalty parameter `c > 0` (`[shi2014]`).
This theorem differs from `[shi2014]` Theorem 1 by working in an arbitrary real Hilbert space `H`
with symmetric doubly stochastic matrix `W` and spectral gap `ρ < 1`, establishing an explicit
geometric rate `r` for every `c > 0` via primal-dual Lyapunov contraction. -/
@[main_result, cite shi2014 "Theorem 1, global linear convergence of decentralized ADMM"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := douglasRachford) (mode := lastIterate)
    (rate := "Unconditional geometric convergence (1 − r)ᵏ for all c > 0")]
theorem admm_linear_convergence
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {c : ℝ} (hc : 0 < c)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {x q g : ℕ → V → H} (hq0 : ∑ i : V, q 0 i = 0)
    (hadmm : IsDecentralizedADMM W c f x q g) :
    let mMin := (1 - ρ) / 2
    let sMin := (1 - ρ) / 2
    let β := min (c / ((L : ℝ) + μ)) (1 / 2)
    let η := min (2 * μ * (L : ℝ) / (c * ((L : ℝ) + μ))) (β * sMin)
    let r := η / (1 + η)
    let S := spectralMatrix W hW.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    ∃ u₀ uStar : V → H,
      (∑ i : V, u₀ i = 0) ∧ mixVec S u₀ = q 0 ∧
      (∑ i : V, uStar i = 0) ∧ mixVec S uStar = -(fun i ↦ F i xStar) ∧
      ∀ k : ℕ, ∑ i : V, ‖x k i - xStar‖ ^ 2 ≤
        (1 - r) ^ k * (c * mMin)⁻¹ * (c * ∑ i : V, ‖x 0 i - xStar‖ ^ 2 +
          c⁻¹ * ∑ i : V, ‖u₀ i - uStar i‖ ^ 2) := by
  intro mMin sMin β η r S
  have hfacts := admm_spectral_facts hW
  have hφM_bd := hfacts.2.2.1
  have hφS_bd := hfacts.2.2.2.2
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hmMin : 0 < mMin := by dsimp only [mMin]; linarith
  have hsMin : 0 < sMin := by dsimp only [sMin]; linarith
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have hLpμ : (0 : ℝ) < (L : ℝ) + μ := by linarith
  have hβ_pos : 0 < β := lt_min (div_pos hc hLpμ) (by norm_num)
  have hη_pos : 0 < η :=
    lt_min (div_pos (by positivity) (mul_pos hc hLpμ)) (mul_pos hβ_pos hsMin)
  have hS_nz : ∀ t, |t| ≤ ρ → Real.sqrt ((1 - min 1 t) / 2) ≠ 0 :=
    fun t ht ↦ (hφS_bd t ht).2
  obtain ⟨u₀, hu₀_sum, hu₀_eq⟩ := spectralMatrix_solve_zero_sum hW hS_nz (q 0) hq0
  have hFStar_sum : ∑ i : V, (-(fun j ↦ F j xStar)) i = 0 := by
    have hsum : ∑ i : V, F i xStar = 0 := by
      have hc_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h := hxStar
      simp only [FAvg] at h
      exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hc_ne)
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_zero]
  obtain ⟨uStar, huStar_sum, huStar_eq⟩ :=
    spectralMatrix_solve_zero_sum hW hS_nz (-(fun i ↦ F i xStar)) hFStar_sum
  refine ⟨u₀, uStar, hu₀_sum, hu₀_eq, huStar_sum, huStar_eq, ?_⟩
  let u : ℕ → V → H := Nat.rec u₀ (fun k prev ↦ prev + c • mixVec S (x (k + 1)))
  have hdual := admm_dual_repr hW hq0 hadmm.2.2 u₀ hu₀_sum hu₀_eq
  have hu_sum : ∀ k, ∑ i : V, u k i = 0 := hdual.1
  have hu_q : ∀ k, q k = mixVec S (u k) := hdual.2.1
  have hu_step : ∀ k, u (k + 1) = u k + c • mixVec S (x (k + 1)) := hdual.2.2
  have hg_eq : ∀ k i, g (k + 1) i = F i (x (k + 1) i) := fun k i ↦
    subgrad_eq_fderiv (hF i (x (k + 1) i)) (hadmm.1 k i)
  have hprim_re := admm_primal_rewrite hW hadmm
  let M := spectralMatrix W hW.1 (fun t ↦ max mMin (min 1 ((1 + t) / 2)))
  have hprim : ∀ k i, g (k + 1) i + mixVec S (u (k + 1)) i +
      c • mixVec M (fun j ↦ x (k + 1) j - x k j) i = 0 := fun k i ↦ by
    simpa only [← hu_q (k + 1)] using hprim_re k i
  have hFStar_add : mixVec S uStar + (fun i ↦ F i xStar) = 0 := by rw [huStar_eq, neg_add_cancel]
  let dx : ℕ → V → H := fun m i ↦ x m i - xStar
  let du : ℕ → V → H := fun m i ↦ u m i - uStar i
  let Vfun : ℕ → ℝ := fun m ↦
    c * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ + c⁻¹ * ∑ i : V, ‖du m i‖ ^ 2
  have hV_contract : ∀ k, (1 + η) * Vfun (k + 1) ≤ Vfun k := fun k ↦ by
    have hen := admm_one_step_energy hW hc rfl rfl xStar uStar (fun i ↦ F i xStar) hFStar_add
      x u g hu_step hprim k
    have hen2 :
        Vfun (k + 1) +
          c * ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ +
          c⁻¹ * ∑ i : V, ‖du (k + 1) i - du k i‖ ^ 2 +
          2 * ∑ i : V, ⟪F i (x (k + 1) i) - F i xStar, dx (k + 1) i⟫_ℝ = Vfun k := by
      have h2 := congrArg (2 * ·) hen
      have hg2 : ∑ i : V, ⟪g (k + 1) i - F i xStar, dx (k + 1) i⟫_ℝ =
          ∑ i : V, ⟪F i (x (k + 1) i) - F i xStar, dx (k + 1) i⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hg_eq k i]
      rw [hg2] at h2
      dsimp only [Vfun, dx, du, mMin] at h2 ⊢
      have hc_eq1 : 2 * (c / 2) = c := by ring
      have hc_eq2 : 2 * (1 / (2 * c)) = c⁻¹ := by field_simp [hc.ne']
      simp only [mul_add, ← mul_assoc, hc_eq1, hc_eq2] at h2
      exact h2
    have hsec : ∀ i : V,
        (μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖dx (k + 1) i‖ ^ 2 +
          ((L : ℝ) + μ)⁻¹ * ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 ≤
          ⟪F i (x (k + 1) i) - F i xStar, dx (k + 1) i⟫_ℝ := fun i ↦ by
      have hsb := strongSmooth_sector_bound (hf i) (hF i) (hL i) hμ hμL (x (k + 1) i) xStar
      have hdiv := mul_le_mul_of_nonneg_left hsb (inv_nonneg.mpr hLpμ.le)
      have hlhs : ((L : ℝ) + μ)⁻¹ *
          (μ * (L : ℝ) * ‖x (k + 1) i - xStar‖ ^ 2 +
            ‖F i (x (k + 1) i) - F i xStar‖ ^ 2) =
          (μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖dx (k + 1) i‖ ^ 2 +
            ((L : ℝ) + μ)⁻¹ * ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 := by
        dsimp only [dx]; ring
      have hrhs : ((L : ℝ) + μ)⁻¹ *
          (((L : ℝ) + μ) * ⟪F i (x (k + 1) i) - F i xStar, x (k + 1) i - xStar⟫_ℝ) =
          ⟪F i (x (k + 1) i) - F i xStar, dx (k + 1) i⟫_ℝ := by
        dsimp only [dx]; field_simp [hLpμ.ne']
      rw [← hlhs, ← hrhs]
      exact hdiv
    have hsec_sum :
        (2 * μ * (L : ℝ) / ((L : ℝ) + μ)) * ∑ i : V, ‖dx (k + 1) i‖ ^ 2 +
          (2 / ((L : ℝ) + μ)) * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 ≤
          2 * ∑ i : V, ⟪F i (x (k + 1) i) - F i xStar, dx (k + 1) i⟫_ℝ := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsec i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have h2 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
      calc
        (2 * μ * (L : ℝ) / ((L : ℝ) + μ)) * ∑ i : V, ‖dx (k + 1) i‖ ^ 2 +
            (2 / ((L : ℝ) + μ)) * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2
          = 2 * ((μ * (L : ℝ) / ((L : ℝ) + μ)) * ∑ i : V, ‖dx (k + 1) i‖ ^ 2 +
              ((L : ℝ) + μ)⁻¹ * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2) := by
              ring_nf
        _ ≤ 2 * ∑ i : V, ⟪F i (x (k + 1) i) - F i xStar, dx (k + 1) i⟫_ℝ := h2
    have hx_bd : η * (c * ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ) ≤
        (2 * μ * (L : ℝ) / ((L : ℝ) + μ)) * ∑ i : V, ‖dx (k + 1) i‖ ^ 2 := by
      have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx (k + 1))).2
      rw [one_mul] at hqb
      have hη_le : η ≤ 2 * μ * (L : ℝ) / (c * ((L : ℝ) + μ)) := min_le_left _ _
      have h1 : η * c ≤ 2 * μ * (L : ℝ) / ((L : ℝ) + μ) := by
        calc
          η * c ≤ (2 * μ * (L : ℝ) / (c * ((L : ℝ) + μ))) * c :=
              mul_le_mul_of_nonneg_right hη_le hc.le
          _ = 2 * μ * (L : ℝ) / ((L : ℝ) + μ) := by field_simp [hc.ne']
      have hquad_nn : 0 ≤ ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ := by
        have hm_nn : 0 ≤ mMin := hmMin.le
        exact le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (spectralMatrix_quad_bounds hW hφM_bd (dx (k + 1))).1
      calc
        η * (c * ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ)
          = (η * c) * ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ := by ring
        _ ≤ (2 * μ * (L : ℝ) / ((L : ℝ) + μ)) * ∑ i : V, ‖dx (k + 1) i‖ ^ 2 :=
            mul_le_mul h1 hqb hquad_nn (by positivity)
    have hdu_sum0 : ∑ i : V, du (k + 1) i = 0 := by
      simp only [du, Finset.sum_sub_distrib, hu_sum (k + 1), huStar_sum, sub_self]
    have hS_du : ∀ i, mixVec S (du (k + 1)) i =
        -(F i (x (k + 1) i) - F i xStar) - c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i := by
      intro i
      have hdu_sub : mixVec S (du (k + 1)) i = mixVec S (u (k + 1)) i - mixVec S uStar i := by
        have : du (k + 1) = u (k + 1) - uStar := rfl
        rw [this, mixVec_sub, Pi.sub_apply]
      have hdx_diff : (fun j ↦ dx (k + 1) j - dx k j) = (fun j ↦ x (k + 1) j - x k j) := by
        ext j; dsimp only [dx]; abel
      have hFu : mixVec S uStar i = -F i xStar := by
        have h := congrFun huStar_eq i
        simpa only [Pi.neg_apply] using h
      have hp := hprim k i
      rw [hg_eq k i] at hp
      rw [hdu_sub, hFu, hdx_diff]
      rw [← sub_eq_zero] at hp ⊢
      rw [← hp]; abel
    have hS_du_ub : sMin * ∑ i : V, ‖du (k + 1) i‖ ^ 2 ≤
        2 * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 +
          2 * c ^ 2 * ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ := by
      have hlb := spectralMatrix_zeroSum_lb hW (fun t ht ↦ (hφS_bd t ht).1) hdu_sum0
      have hM_sq := spectralMatrix_quad_sq_le hW
        (fun t ht ↦ ⟨hmMin.le.trans (hφM_bd t ht).1, (hφM_bd t ht).2⟩)
        (fun j ↦ dx (k + 1) j - dx k j)
      have hub : ∑ i : V, ‖mixVec S (du (k + 1)) i‖ ^ 2 ≤
          2 * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 +
            2 * c ^ 2 * ∑ i : V, ‖mixVec M (fun j ↦ dx (k + 1) j - dx k j) i‖ ^ 2 := by
        calc
          ∑ i : V, ‖mixVec S (du (k + 1)) i‖ ^ 2
            = ∑ i : V, ‖-(F i (x (k + 1) i) - F i xStar) +
                -(c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hS_du i, sub_eq_add_neg]
          _ ≤ ∑ i : V, (2 * ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 +
                2 * ‖c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i‖ ^ 2) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have htri := norm_add_le (-(F i (x (k + 1) i) - F i xStar))
                  (-(c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i))
                simp only [norm_neg] at htri
                nlinarith [sq_nonneg (‖F i (x (k + 1) i) - F i xStar‖ -
                  ‖c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i‖),
                  norm_nonneg (-(F i (x (k + 1) i) - F i xStar) +
                    -(c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i)),
                  norm_nonneg (F i (x (k + 1) i) - F i xStar),
                  norm_nonneg (c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i)]
          _ = 2 * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 +
                2 * c ^ 2 * ∑ i : V, ‖mixVec M (fun j ↦ dx (k + 1) j - dx k j) i‖ ^ 2 := by
                have hs1 : ∑ i : V, 2 * ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 =
                    2 * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 := by rw [← Finset.mul_sum]
                have hs2 : ∑ i : V, 2 * ‖c • mixVec M (fun j ↦ dx (k + 1) j - dx k j) i‖ ^ 2 =
                    2 * c ^ 2 * ∑ i : V, ‖mixVec M (fun j ↦ dx (k + 1) j - dx k j) i‖ ^ 2 := by
                  rw [← Finset.mul_sum, mul_assoc (2 : ℝ) (c ^ 2)]
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
                rw [Finset.sum_add_distrib, hs1, hs2]
      exact hlb.trans (hub.trans (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hM_sq (by positivity))))
    have hdu_bd : η * (c⁻¹ * ∑ i : V, ‖du (k + 1) i‖ ^ 2) ≤
        (2 / ((L : ℝ) + μ)) * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 +
          c * ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ := by
      have hη_le : η ≤ β * sMin := min_le_right _ _
      have hβ1 : β ≤ c / ((L : ℝ) + μ) := min_le_left _ _
      have hβ2 : β ≤ 1 / 2 := min_le_right _ _
      have hc_du : η * (c⁻¹ * ∑ i : V, ‖du (k + 1) i‖ ^ 2) ≤
          (β / c) * (sMin * ∑ i : V, ‖du (k + 1) i‖ ^ 2) := by
        calc
          η * (c⁻¹ * ∑ i : V, ‖du (k + 1) i‖ ^ 2)
            ≤ (β * sMin) * (c⁻¹ * ∑ i : V, ‖du (k + 1) i‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hη_le (by positivity)
          _ = (β / c) * (sMin * ∑ i : V, ‖du (k + 1) i‖ ^ 2) := by ring
      have hcoeff1 : (β / c) * 2 ≤ 2 / ((L : ℝ) + μ) := by
        calc
          (β / c) * 2 ≤ ((c / ((L : ℝ) + μ)) / c) * 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβ1 hc.le) (by norm_num)
          _ = 2 / ((L : ℝ) + μ) := by field_simp [hc.ne']
      have hcoeff2 : (β / c) * (2 * c ^ 2) ≤ c := by
        calc
          (β / c) * (2 * c ^ 2) = (2 * β) * c := by field_simp [hc.ne']
          _ ≤ 1 * c := mul_le_mul_of_nonneg_right (by linarith) hc.le
          _ = c := one_mul c
      have h1 : (β / c) * (sMin * ∑ i : V, ‖du (k + 1) i‖ ^ 2) ≤
          (β / c) * (2 * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2) +
            (β / c) * (2 * c ^ 2 * ∑ i : V, ⟪dx (k + 1) i - dx k i,
              mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hS_du_ub (by positivity)
      have hM_diff_nn : 0 ≤ ∑ i : V, ⟪dx (k + 1) i - dx k i,
          mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ := by
        exact le_trans (mul_nonneg hmMin.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (spectralMatrix_quad_bounds hW hφM_bd (fun j ↦ dx (k + 1) j - dx k j)).1
      have hterm1 : (β / c) * (2 * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2) ≤
          (2 / ((L : ℝ) + μ)) * ∑ i : V, ‖F i (x (k + 1) i) - F i xStar‖ ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hterm2 : (β / c) * (2 * c ^ 2 * ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ) ≤
          c * ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff2 hM_diff_nn
      exact hc_du.trans (h1.trans (add_le_add hterm1 hterm2))
    have hdu_step_nn : 0 ≤ c⁻¹ * ∑ i : V, ‖du (k + 1) i - du k i‖ ^ 2 := by positivity
    dsimp only [Vfun] at hen2 ⊢
    linarith
  have h1r : 1 - r = (1 + η)⁻¹ := by
    dsimp only [r]
    field_simp [show 1 + η ≠ 0 by linarith]
    ring
  have hV_geom : ∀ k : ℕ, Vfun k ≤ (1 - r) ^ k * Vfun 0 := by
    have hstep : ∀ k : ℕ, Vfun (k + 1) ≤ (1 - r) * Vfun k := fun k ↦ by
      rw [h1r]
      exact (le_inv_mul_iff₀ (by linarith : 0 < 1 + η)).mpr (hV_contract k)
    exact le_pow_mul_of_le_mul (by rw [h1r]; positivity) hstep
  intro k
  have hdx_lb : c * mMin * ∑ i : V, ‖dx k i‖ ^ 2 ≤ Vfun k := by
    have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx k)).1
    have hdu_nn : 0 ≤ c⁻¹ * ∑ i : V, ‖du k i‖ ^ 2 := by positivity
    have hc_qb := mul_le_mul_of_nonneg_left hqb hc.le
    dsimp only [Vfun, mMin] at hqb hc_qb ⊢
    linarith
  have hV0_ub : Vfun 0 ≤
      c * ∑ i : V, ‖x 0 i - xStar‖ ^ 2 + c⁻¹ * ∑ i : V, ‖u₀ i - uStar i‖ ^ 2 := by
    have hqb := (spectralMatrix_quad_bounds hW hφM_bd (dx 0)).2
    rw [one_mul] at hqb
    have hu0 : u 0 = u₀ := rfl
    dsimp only [Vfun, dx, du, mMin] at hqb ⊢
    rw [hu0]
    linarith [mul_le_mul_of_nonneg_left hqb hc.le]
  have hcm_pos : 0 < c * mMin := mul_pos hc hmMin
  have h1r_nn : 0 ≤ 1 - r := by rw [h1r]; positivity
  calc
    ∑ i : V, ‖x k i - xStar‖ ^ 2
      = (c * mMin)⁻¹ * (c * mMin * ∑ i : V, ‖dx k i‖ ^ 2) := by
          field_simp [hcm_pos.ne']
          rfl
    _ ≤ (c * mMin)⁻¹ * Vfun k := mul_le_mul_of_nonneg_left hdx_lb (by positivity)
    _ ≤ (c * mMin)⁻¹ * ((1 - r) ^ k * Vfun 0) :=
          mul_le_mul_of_nonneg_left (hV_geom k) (by positivity)
    _ ≤ (c * mMin)⁻¹ * ((1 - r) ^ k * (c * ∑ i : V, ‖x 0 i - xStar‖ ^ 2 +
          c⁻¹ * ∑ i : V, ‖u₀ i - uStar i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hV0_ub (pow_nonneg h1r_nn k)) (by positivity)
    _ = (1 - r) ^ k * (c * mMin)⁻¹ * (c * ∑ i : V, ‖x 0 i - xStar‖ ^ 2 +
          c⁻¹ * ∑ i : V, ‖u₀ i - uStar i‖ ^ 2) := by ring

end ADMM

end

end OptimizationDynamics.Convergence.Distributed
