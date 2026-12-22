/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Distributed.Extra
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Decentralized Proximal Gradient Exact First-Order Algorithm (`PG-EXTRA`, `21.13`)

This module formalizes PG-EXTRA (`[shi2015b]`) for decentralized composite convex optimization
`min_x ∑_{i ∈ V} (f_i(x) + g_i(x))` over an arbitrary real Hilbert space `H` and undirected network
with symmetric doubly stochastic mixing matrix `W` having spectral gap `ρ ∈ [0, 1)`:
- `IsPGExtra`: proximal-gradient EXTRA updates combining smooth gradient differences
  `F_i(x_{k,i}) - F_i(x_{k-1,i})` with nonsmooth subgradients `u_{k+1,i} ∈ ∂g_i(x_{k+1,i})`.
- `pg_extra_ergodic_convergence`: for convex `L`-smooth `f_i`, convex (possibly nonsmooth) `g_i`,
  and constant stepsize `0 < α` satisfying `α * L ≤ (1 - ρ) / 2`, the ergodic iterate
  `x̄_K = K⁻¹ ∑_{k=1}^K x_k` achieves `O(1 / K²)` consensus energy decay and `O(1 / K)` composite
  objective error convergence.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed Matrix
open scoped InnerProductSpace

section PGExtra

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory predicate for Decentralized Proximal-Gradient EXTRA (`PG-EXTRA`, `[shi2015b]`) with
constant stepsize `α > 0`, smooth gradients `F`, and nonsmooth proximal subgradients `u`. -/
def IsPGExtra (W : Matrix V V ℝ) (α : ℝ) (f g : V → H → ℝ) (F : V → H → H)
    (x u : ℕ → V → H) : Prop :=
  (∀ _i, ConvexOn ℝ Set.univ (f _i)) ∧
  (∀ i y, g i (x 1 i) + ⟪u 1 i, y - x 1 i⟫_ℝ ≤ g i y) ∧
  (∀ k i y, g i (x (k + 2) i) + ⟪u (k + 2) i, y - x (k + 2) i⟫_ℝ ≤ g i y) ∧
  (∀ i, x 1 i = mixVec W (x 0) i - α • (F i (x 0 i) + u 1 i)) ∧
  (∀ k i, x (k + 2) i = x (k + 1) i + mixVec W (x (k + 1)) i - mixVec (wTilde W) (x k) i -
    α • (F i (x (k + 1) i) - F i (x k i) + u (k + 2) i - u (k + 1) i))

omit [Nonempty V] in
private lemma pgExtra_two_wTilde {W : Matrix V V ℝ} (v : V → H) (i : V) :
    2 • mixVec (wTilde W) v i = v i + mixVec W v i := by
  rw [← Nat.cast_smul_eq_nsmul ℝ 2]
  simp only [mixVec, wTilde, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul, Finset.smul_sum]
  calc
    ∑ j : V, (2 : ℝ) • ((1 / 2 : ℝ) * ((if i = j then 1 else 0) + W i j)) • v j
      = ∑ j : V, (((if i = j then (1 : ℝ) else 0) • v j) + W i j • v j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, ← add_smul]
          congr 1; ring
    _ = v i + ∑ j : V, W i j • v j := by
          rw [Finset.sum_add_distrib]
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]

private lemma pgExtra_spectral_facts {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) :
    let mMin := (1 - ρ) / 2
    let sMin := (1 - ρ) / 2
    let φM : ℝ → ℝ := fun t ↦ max mMin (min 1 ((1 + t) / 2))
    let φS : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - min 1 t) / 2)
    let M := spectralMatrix W hW.1 φM
    let S := spectralMatrix W hW.1 φS
    M = wTilde W ∧
    S * S = wTilde W - W ∧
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
  have hS_sq : S * S = wTilde W - W := by
    rw [show S * S = spectralMatrix W hW.1 (fun t ↦ φS t * φS t) from
      spectralMatrix_mul W hW.1 φS φS]
    refine (spectralMatrix_eq_of_mulVec_basis hW.1 (fun t ↦ φS t * φS t) fun c ↦ ?_).symm
    have hbd := heig_bd c
    have hφ : φS (hW.1.eigenvalues c) * φS (hW.1.eigenvalues c) =
        (1 - hW.1.eigenvalues c) / 2 := by
      dsimp only [φS]
      rw [min_eq_right hbd.2, ← sq, Real.sq_sqrt (by linarith)]
    rw [hφ]
    simp only [Matrix.sub_mulVec, wTilde, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, hW.1.mulVec_eigenvectorBasis, smul_add, smul_smul]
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

private lemma pgExtra_saddle_rewrite {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {α : ℝ} {f g : V → H → ℝ} {F : V → H → H}
    {x u : ℕ → V → H} (hpg : IsPGExtra W α f g F x u) :
    let φM : ℝ → ℝ := fun t ↦ max ((1 - ρ) / 2) (min 1 ((1 + t) / 2))
    let φS : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - min 1 t) / 2)
    let M := spectralMatrix W hW.1 φM
    let S := spectralMatrix W hW.1 φS
    let q : ℕ → V → H := Nat.rec (mixVec S (x 0)) (fun k prev ↦ prev + mixVec S (x (k + 1)))
    ∀ k i, mixVec M (fun j ↦ x (k + 1) j - x k j) i + mixVec S (q (k + 1)) i +
      α • (F i (x k i) + u (k + 1) i) = 0 := by
  intro φM φS M S q k
  have hfacts := pgExtra_spectral_facts hW
  have hM_eq : M = wTilde W := hfacts.1
  have hS_sq : S * S = wTilde W - W := hfacts.2.1
  have hmix_SS : ∀ v : V → H, mixVec S (mixVec S v) = mixVec (wTilde W) v - mixVec W v := by
    intro v
    rw [mixVec_spectralMatrix_mul, ← spectralMatrix_mul W hW.1 φS φS, hS_sq]
    ext i
    simp only [mixVec, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.sub_apply]
  induction k with
  | zero =>
      intro i
      have hq1 : q 1 = mixVec S (x 0 + x 1) := by
        have hdef : q 1 = mixVec S (x 0) + mixVec S (x 1) := rfl
        rw [hdef, mixVec_add]
      have hSq1 : mixVec S (q 1) i =
          (mixVec (wTilde W) (x 0) i - mixVec W (x 0) i) +
            (mixVec (wTilde W) (x 1) i - mixVec W (x 1) i) := by
        rw [hq1, mixVec_add, mixVec_add, Pi.add_apply, hmix_SS, hmix_SS]; rfl
      have hx_diff : mixVec M (fun j ↦ x 1 j - x 0 j) i =
          mixVec (wTilde W) (x 1) i - mixVec (wTilde W) (x 0) i := by
        rw [hM_eq]
        have hsub : (fun j ↦ x 1 j - x 0 j) = x 1 - x 0 := rfl
        rw [hsub, mixVec_sub]; rfl
      have h2wt : 2 • mixVec (wTilde W) (x 1) i - mixVec W (x 1) i = x 1 i := by
        rw [pgExtra_two_wTilde]; abel
      have hx1 := hpg.2.2.2.1 i
      rw [zero_add, hx_diff, hSq1]
      have hcomb :
          (mixVec (wTilde W) (x 1) i - mixVec (wTilde W) (x 0) i) +
            ((mixVec (wTilde W) (x 0) i - mixVec W (x 0) i) +
              (mixVec (wTilde W) (x 1) i - mixVec W (x 1) i)) +
            α • (F i (x 0 i) + u 1 i) =
          (2 • mixVec (wTilde W) (x 1) i - mixVec W (x 1) i) - mixVec W (x 0) i +
            α • (F i (x 0 i) + u 1 i) := by
        rw [two_smul]; abel
      rw [hcomb, h2wt, hx1]; abel
  | succ k ih =>
      intro i
      have hq_step : mixVec S (q (k + 2)) i = mixVec S (q (k + 1)) i +
          (mixVec (wTilde W) (x (k + 2)) i - mixVec W (x (k + 2)) i) := by
        have hdef : q (k + 2) = q (k + 1) + mixVec S (x (k + 2)) := rfl
        rw [hdef, mixVec_add, Pi.add_apply, hmix_SS]; rfl
      have hx_diff : mixVec M (fun j ↦ x (k + 2) j - x (k + 1) j) i =
          mixVec (wTilde W) (x (k + 2)) i - mixVec (wTilde W) (x (k + 1)) i := by
        rw [hM_eq]
        have hsub : (fun j ↦ x (k + 2) j - x (k + 1) j) = x (k + 2) - x (k + 1) := rfl
        rw [hsub, mixVec_sub]; rfl
      have hih_eq : mixVec S (q (k + 1)) i =
          -(mixVec (wTilde W) (x (k + 1)) i - mixVec (wTilde W) (x k) i) -
            α • (F i (x k i) + u (k + 1) i) := by
        have h1 := ih i
        have hx_diff_prev : mixVec M (fun j ↦ x (k + 1) j - x k j) i =
            mixVec (wTilde W) (x (k + 1)) i - mixVec (wTilde W) (x k) i := by
          rw [hM_eq]
          have hsub : (fun j ↦ x (k + 1) j - x k j) = x (k + 1) - x k := rfl
          rw [hsub, mixVec_sub]; rfl
        rw [hx_diff_prev] at h1
        have h2 : mixVec S (q (k + 1)) i +
            (mixVec (wTilde W) (x (k + 1)) i - mixVec (wTilde W) (x k) i +
              α • (F i (x k i) + u (k + 1) i)) = 0 := by
          rw [← h1]; abel
        exact eq_neg_of_add_eq_zero_left h2 |>.trans (by abel)
      have h2wt : 2 • mixVec (wTilde W) (x (k + 2)) i - mixVec W (x (k + 2)) i = x (k + 2) i := by
        rw [pgExtra_two_wTilde]; abel
      have h2wt_mid : 2 • mixVec (wTilde W) (x (k + 1)) i =
          x (k + 1) i + mixVec W (x (k + 1)) i := pgExtra_two_wTilde (x (k + 1)) i
      have hx_next := hpg.2.2.2.2 k i
      rw [hx_diff, hq_step, hih_eq]
      have hcomb :
          (mixVec (wTilde W) (x (k + 2)) i - mixVec (wTilde W) (x (k + 1)) i) +
            ((-(mixVec (wTilde W) (x (k + 1)) i - mixVec (wTilde W) (x k) i) -
              α • (F i (x k i) + u (k + 1) i)) +
              (mixVec (wTilde W) (x (k + 2)) i - mixVec W (x (k + 2)) i)) +
            α • (F i (x (k + 1) i) + u (k + 2) i) =
          (2 • mixVec (wTilde W) (x (k + 2)) i - mixVec W (x (k + 2)) i) -
            2 • mixVec (wTilde W) (x (k + 1)) i + mixVec (wTilde W) (x k) i +
            α • (F i (x (k + 1) i) - F i (x k i) + u (k + 2) i - u (k + 1) i) := by
        simp only [two_smul, smul_add, smul_sub]
        abel
      rw [hcomb, h2wt, h2wt_mid, hx_next]
      abel

omit [Nonempty V] in
private lemma pg_sum_inner_spectralMatrix_comm (W : Matrix V V ℝ) (hW : W.IsHermitian)
    (φ : ℝ → ℝ) (a b : V → H) :
    ∑ i : V, ⟪mixVec (spectralMatrix W hW φ) a i, b i⟫_ℝ =
      ∑ i : V, ⟪a i, mixVec (spectralMatrix W hW φ) b i⟫_ℝ := by
  calc
    ∑ i : V, ⟪mixVec (spectralMatrix W hW φ) a i, b i⟫_ℝ
      = ∑ i : V, ⟪b i, mixVec (spectralMatrix W hW φ) a i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    _ = ∑ c : V, φ (hW.eigenvalues c) *
          ⟪basisCoeff hW.eigenvectorBasis b c, basisCoeff hW.eigenvectorBasis a c⟫_ℝ :=
          sum_inner_mixVec_spectralMatrix W hW φ b a
    _ = ∑ c : V, φ (hW.eigenvalues c) *
          ⟪basisCoeff hW.eigenvectorBasis a c, basisCoeff hW.eigenvectorBasis b c⟫_ℝ :=
          Finset.sum_congr rfl fun c _ ↦ by rw [real_inner_comm]
    _ = ∑ i : V, ⟪a i, mixVec (spectralMatrix W hW φ) b i⟫_ℝ :=
          (sum_inner_mixVec_spectralMatrix W hW φ a b).symm

private lemma pg_spectralMatrix_quad_bounds {W : Matrix V V ℝ} {ρ : ℝ}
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

private lemma pg_mixVec_spectralMatrix_const_zero {W : Matrix V V ℝ} {ρ : ℝ}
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

private lemma pg_spectralMatrix_consensusEnergy_lb {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ} {sMin : ℝ}
    (hφ1 : φ 1 = 0) (hφ : ∀ t, |t| ≤ ρ → sMin ≤ φ t ^ 2) (v : V → H) :
    sMin * consensusEnergy v ≤ ∑ i : V, ‖mixVec (spectralMatrix W hW.1 φ) v i‖ ^ 2 := by
  let S := spectralMatrix W hW.1 φ
  have hS_const (c : H) := pg_mixVec_spectralMatrix_const_zero hW hφ1 c
  have hS_shift : mixVec S (fun i ↦ v i - avgVec v) = mixVec S v := by
    have heq : (fun i ↦ v i - avgVec v) = v - (fun _ ↦ avgVec v) := rfl
    rw [heq, mixVec_sub, hS_const (avgVec v), sub_zero]
  have hlb : sMin * ∑ i : V, ‖v i - avgVec v‖ ^ 2 ≤
      ∑ i : V, ‖mixVec S (fun i ↦ v i - avgVec v) i‖ ^ 2 := by
    rw [sum_norm_sq_mixVec_spectralMatrix, ← sum_norm_sq_eq_basis_sum hW.1.eigenvectorBasis,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨_, hle⟩ | ⟨_, ha1⟩
    · exact mul_le_mul_of_nonneg_right (hφ _ hle) (sq_nonneg _)
    · have hbz := basisCoeff_zero_of_eig_one hW (sum_sub_avgVec v) ha1
      change sMin * ‖basisCoeff hW.1.eigenvectorBasis (fun i ↦ v i - avgVec v) a‖ ^ 2 ≤ _
      rw [hbz, norm_zero, sq, mul_zero, mul_zero, mul_zero]
  change sMin * consensusEnergy v ≤ ∑ i : V, ‖mixVec S v i‖ ^ 2
  rw [consensusEnergy, ← hS_shift]
  exact hlb

private lemma pg_one_step_energy {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {α : ℝ} {M S : Matrix V V ℝ}
    (hM_eq : M = spectralMatrix W hW.1 (fun t ↦ max ((1 - ρ) / 2) (min 1 ((1 + t) / 2))))
    (hS_eq : S = spectralMatrix W hW.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2)))
    (xStar : H) (qStar vStar : V → H) (hvStar_eq : mixVec S qStar + α • vStar = 0)
    (F : V → H → H) (x q u : ℕ → V → H)
    (hq_step : ∀ k, q (k + 1) = q k + mixVec S (x (k + 1)))
    (hprim : ∀ k i, mixVec M (fun j ↦ x (k + 1) j - x k j) i + mixVec S (q (k + 1)) i +
      α • (F i (x k i) + u (k + 1) i) = 0)
    (k : ℕ) :
    let dx (m : ℕ) : V → H := fun i ↦ x m i - xStar
    let dq (m : ℕ) : V → H := fun i ↦ q m i - qStar i
    let Vfun (m : ℕ) : ℝ :=
      (1 / 2 : ℝ) * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i : V, ‖dq m i‖ ^ 2
    Vfun (k + 1) +
      (1 / 2 : ℝ) * ∑ i : V, ⟪dx (k + 1) i - dx k i,
        mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ +
      (1 / 2 : ℝ) * ∑ i : V, ‖dq (k + 1) i - dq k i‖ ^ 2 +
      α * ∑ i : V, ⟪F i (x k i) + u (k + 1) i - vStar i, dx (k + 1) i⟫_ℝ = Vfun k := by
  intro dx dq Vfun
  have hS_const : ∀ z : H, mixVec S (fun _ ↦ z) = 0 := fun z ↦ by
    rw [hS_eq]
    exact pg_mixVec_spectralMatrix_const_zero hW (pgExtra_spectral_facts hW).2.2.2.1 z
  have hS_dx : mixVec S (dx (k + 1)) = mixVec S (x (k + 1)) := by
    have heq : dx (k + 1) = x (k + 1) - (fun _ ↦ xStar) := rfl
    rw [heq, mixVec_sub, hS_const xStar, sub_zero]
  have hM_comm : ∀ a b : V → H,
      ∑ i : V, ⟪mixVec M a i, b i⟫_ℝ = ∑ i : V, ⟪a i, mixVec M b i⟫_ℝ := by
    intro a b; rw [hM_eq]; exact pg_sum_inner_spectralMatrix_comm W hW.1 _ a b
  have hS_comm : ∀ a b : V → H,
      ∑ i : V, ⟪mixVec S a i, b i⟫_ℝ = ∑ i : V, ⟪a i, mixVec S b i⟫_ℝ := by
    intro a b; rw [hS_eq]; exact pg_sum_inner_spectralMatrix_comm W hW.1 _ a b
  have h0 : ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i +
      mixVec S (dq (k + 1)) i +
      α • (F i (x k i) + u (k + 1) i - vStar i), dx (k + 1) i⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdq : mixVec S (dq (k + 1)) i = mixVec S (q (k + 1)) i - mixVec S qStar i := by
      have : dq (k + 1) = q (k + 1) - qStar := rfl
      rw [this, mixVec_sub, Pi.sub_apply]
    have hdx_diff : (fun j ↦ dx (k + 1) j - dx k j) = (fun j ↦ x (k + 1) j - x k j) := by
      ext j; dsimp only [dx]; abel
    have hqv : mixVec S qStar i + α • vStar i = 0 := by
      have h := congrFun hvStar_eq i
      simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] using h
    have heq0 : mixVec M (fun j ↦ dx (k + 1) j - dx k j) i + mixVec S (dq (k + 1)) i +
        α • (F i (x k i) + u (k + 1) i - vStar i) = 0 := by
      rw [hdq, hdx_diff]
      have h1 := hprim k i
      have h2 : mixVec M (fun j ↦ x (k + 1) j - x k j) i +
          (mixVec S (q (k + 1)) i - mixVec S qStar i) +
          α • (F i (x k i) + u (k + 1) i - vStar i) =
          (mixVec M (fun j ↦ x (k + 1) j - x k j) i + mixVec S (q (k + 1)) i +
            α • (F i (x k i) + u (k + 1) i)) - (mixVec S qStar i + α • vStar i) := by
        rw [smul_sub]; abel
      rw [h2, h1, hqv, sub_zero]
    rw [heq0, inner_zero_left]
  have hsplit :
      ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ +
        ∑ i : V, ⟪mixVec S (dq (k + 1)) i, dx (k + 1) i⟫_ℝ +
        α * ∑ i : V, ⟪F i (x k i) + u (k + 1) i - vStar i, dx (k + 1) i⟫_ℝ = 0 := by
    rw [← h0, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_left, inner_add_left, real_inner_smul_left]
  have hS_term :
      ∑ i : V, ⟪mixVec S (dq (k + 1)) i, dx (k + 1) i⟫_ℝ =
        (1 / 2 : ℝ) * (∑ i : V, ‖dq (k + 1) i‖ ^ 2 - ∑ i : V, ‖dq k i‖ ^ 2 +
          ∑ i : V, ‖dq (k + 1) i - dq k i‖ ^ 2) := by
    rw [hS_comm, hS_dx]
    have hdq_step : ∀ i, mixVec S (x (k + 1)) i = dq (k + 1) i - dq k i := fun i ↦ by
      have hq := congrFun (hq_step k) i
      dsimp only [dq]
      rw [Pi.add_apply] at hq
      rw [hq]; abel
    have hid : ∀ i, 2 * ⟪dq (k + 1) i, dq (k + 1) i - dq k i⟫_ℝ =
        ‖dq (k + 1) i‖ ^ 2 - ‖dq k i‖ ^ 2 + ‖dq (k + 1) i - dq k i‖ ^ 2 := fun i ↦ by
      have h := norm_sub_sq_real (dq (k + 1) i) (dq k i)
      have h2 : ⟪dq (k + 1) i, dq (k + 1) i - dq k i⟫_ℝ =
          ‖dq (k + 1) i‖ ^ 2 - ⟪dq (k + 1) i, dq k i⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hsum_id : 2 * ∑ i : V, ⟪dq (k + 1) i, mixVec S (x (k + 1)) i⟫_ℝ =
        ∑ i : V, (‖dq (k + 1) i‖ ^ 2 - ‖dq k i‖ ^ 2 + ‖dq (k + 1) i - dq k i‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdq_step i, hid i]
    have hsum_dist :
        ∑ i : V, (‖dq (k + 1) i‖ ^ 2 - ‖dq k i‖ ^ 2 + ‖dq (k + 1) i - dq k i‖ ^ 2) =
          ∑ i : V, ‖dq (k + 1) i‖ ^ 2 - ∑ i : V, ‖dq k i‖ ^ 2 +
            ∑ i : V, ‖dq (k + 1) i - dq k i‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hM_term :
      ∑ i : V, ⟪mixVec M (fun j ↦ dx (k + 1) j - dx k j) i, dx (k + 1) i⟫_ℝ =
        (1 / 2 : ℝ) * (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ -
          ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ +
          ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ) := by
    have hM_lin : ∀ a b : V → H, mixVec M (fun j ↦ a j - b j) = mixVec M a - mixVec M b :=
      fun a b ↦ mixVec_sub M a b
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
  dsimp only [Vfun]
  linarith

/-- Ergodic `O(1 / K)` composite objective error and `O(1 / K²)` consensus energy convergence of
`PG-EXTRA` (`[shi2015b]`) for convex `L`-smooth `f_i` plus convex nonsmooth `g_i` and stepsize
`α > 0` satisfying `α * L ≤ (1 - ρ) / 2`.
This theorem differs from `[shi2015b]` by working over an arbitrary real Hilbert space `H` and
providing explicit non-asymptotic ergodic `O(1 / K)` objective and `O(1 / K²)` consensus energy
bounds at every horizon `K ≥ 1`. -/
@[main_result, cite shi2015b "Theorem 2, O(1/k) ergodic convergence of PG-EXTRA"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := ergodic)
    (rate := "O(1 / K) ergodic composite objective gap and O(1 / K²) consensus energy decay")]
theorem pg_extra_ergodic_convergence
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {α : ℝ} (hα_pos : 0 < α)
    {f g : V → H → ℝ} {F : V → H → H} {L : NNReal}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hα_ub : α * (L : ℝ) ≤ (1 - ρ) / 2)
    {xStar : H} {uStar : V → H}
    (huStar_sum : ∑ i : V, (F i xStar + uStar i) = 0)
    (huStar_opt : ∀ i y, g i xStar + ⟪uStar i, y - xStar⟫_ℝ ≤ g i y)
    {x u : ℕ → V → H} (hpg : IsPGExtra W α f g F x u) :
    let S := spectralMatrix W hW.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    ∃ qStar : V → H,
      (∑ i : V, qStar i = 0) ∧
      mixVec S qStar = -(fun i ↦ α • (F i xStar + uStar i)) ∧
      ∀ K : ℕ, 0 < K →
        let xBar : V → H := fun i ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 1) i
        let vStar : V → H := fun i ↦ F i xStar + uStar i
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : V, ‖x 0 i - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : V, ‖mixVec S (x 0) i - qStar i‖ ^ 2
        consensusEnergy xBar ≤ 16 * V₀ / ((1 - ρ) * (K : ℝ) ^ 2) ∧
        |∑ i : V, (f i (xBar i) + g i (xBar i)) - ∑ i : V, (f i xStar + g i xStar)| ≤
          (V₀ / α + 4 * Real.sqrt ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ)))) / (K : ℝ) := by
  intro S
  have hfacts := pgExtra_spectral_facts hW
  have hφM_bd := hfacts.2.2.1
  have hφS_one := hfacts.2.2.2.1
  have hφS_bd := hfacts.2.2.2.2
  have hS_nz : ∀ t, |t| ≤ ρ → Real.sqrt ((1 - min 1 t) / 2) ≠ 0 :=
    fun t ht ↦ (hφS_bd t ht).2
  have hαv_sum : ∑ i : V, (-(fun j ↦ α • (F j xStar + uStar j))) i = 0 := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, ← Finset.smul_sum, huStar_sum,
      smul_zero, neg_zero]
  obtain ⟨qStar, hqStar_sum, hqStar_eq⟩ :=
    spectralMatrix_solve_zero_sum hW hS_nz (-(fun i ↦ α • (F i xStar + uStar i))) hαv_sum
  refine ⟨qStar, hqStar_sum, hqStar_eq, ?_⟩
  let q : ℕ → V → H := Nat.rec (mixVec S (x 0)) (fun k prev ↦ prev + mixVec S (x (k + 1)))
  let M := spectralMatrix W hW.1 (fun t ↦ max ((1 - ρ) / 2) (min 1 ((1 + t) / 2)))
  have hprim := pgExtra_saddle_rewrite hW hpg
  have hq_step : ∀ k, q (k + 1) = q k + mixVec S (x (k + 1)) := fun _ ↦ rfl
  have hvStar_add : mixVec S qStar + α • (fun i ↦ F i xStar + uStar i) = 0 := by
    rw [hqStar_eq]; ext i; simp
  let dx : ℕ → V → H := fun m i ↦ x m i - xStar
  let dq : ℕ → V → H := fun m i ↦ q m i - qStar i
  let Vfun : ℕ → ℝ := fun m ↦
    (1 / 2 : ℝ) * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ +
      (1 / 2 : ℝ) * ∑ i : V, ‖dq m i‖ ^ 2
  have hu_all : ∀ k i y, g i (x (k + 1) i) + ⟪u (k + 1) i, y - x (k + 1) i⟫_ℝ ≤ g i y := by
    intro k
    cases k with
    | zero => exact hpg.2.1
    | succ m => exact hpg.2.2.1 m
  have hstep_breg : ∀ k,
      Vfun (k + 1) +
        α * ∑ i : V, ((f i (x (k + 1) i) + g i (x (k + 1) i)) -
          (f i xStar + g i xStar) - ⟪F i xStar + uStar i, x (k + 1) i - xStar⟫_ℝ) ≤
        Vfun k := by
    intro k
    have hen := pg_one_step_energy hW rfl rfl xStar qStar (fun i ↦ F i xStar + uStar i)
      hvStar_add F x q u hq_step hprim k
    have hsmooth_sub : ∀ i : V,
        (f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
          ⟪F i xStar + uStar i, x (k + 1) i - xStar⟫_ℝ -
          ((L : ℝ) / 2) * ‖dx (k + 1) i - dx k i‖ ^ 2 ≤
          ⟪F i (x k i) + u (k + 1) i - (F i xStar + uStar i), dx (k + 1) i⟫_ℝ := by
      intro i
      have hdesc := descentLemma convex_univ (Set.mem_univ (x k i))
        (Set.mem_univ (x (k + 1) i)) (fun y _ ↦ hF i y) (hL i).lipschitzOnWith
      have hcvx_f := (hf i).fderiv_apply_sub_le (Set.mem_univ (x k i)) (Set.mem_univ xStar)
        (hF i (x k i))
      rw [innerSL_apply_apply] at hcvx_f
      have hsub_g := hu_all k i xStar
      have hdx_diff : x (k + 1) i - x k i = dx (k + 1) i - dx k i := by
        dsimp only [dx]; abel
      have h_f1 : f i (x (k + 1) i) - f i (x k i) -
          ((L : ℝ) / 2) * ‖dx (k + 1) i - dx k i‖ ^ 2 ≤
          ⟪F i (x k i), x (k + 1) i - x k i⟫_ℝ := by
        rw [← hdx_diff]; linarith
      have h_f2 : f i (x k i) - f i xStar ≤ ⟪F i (x k i), x k i - xStar⟫_ℝ := by
        have hneg : -⟪F i (x k i), xStar - x k i⟫_ℝ = ⟪F i (x k i), x k i - xStar⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        linarith
      have h_g : g i (x (k + 1) i) - g i xStar ≤ ⟪u (k + 1) i, x (k + 1) i - xStar⟫_ℝ := by
        have hneg : -⟪u (k + 1) i, xStar - x (k + 1) i⟫_ℝ =
            ⟪u (k + 1) i, x (k + 1) i - xStar⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        linarith
      have hlin_f : ⟪F i (x k i), x (k + 1) i - xStar⟫_ℝ =
          ⟪F i (x k i), x (k + 1) i - x k i⟫_ℝ + ⟪F i (x k i), x k i - xStar⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have hlin_all : ⟪F i (x k i) + u (k + 1) i - (F i xStar + uStar i), dx (k + 1) i⟫_ℝ =
          ⟪F i (x k i), x (k + 1) i - xStar⟫_ℝ + ⟪u (k + 1) i, x (k + 1) i - xStar⟫_ℝ -
            ⟪F i xStar + uStar i, x (k + 1) i - xStar⟫_ℝ := by
        dsimp only [dx]
        rw [inner_sub_left, inner_add_left]
      linarith
    have hsum_bd :
        α * ∑ i : V, ((f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
            ⟪F i xStar + uStar i, x (k + 1) i - xStar⟫_ℝ) -
          (α * (L : ℝ) / 2) * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 ≤
          α * ∑ i : V, ⟪F i (x k i) + u (k + 1) i - (F i xStar + uStar i), dx (k + 1) i⟫_ℝ := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsmooth_sub i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
      rw [mul_sub] at h2
      linarith
    have hquad_kill :
        (α * (L : ℝ) / 2) * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ := by
      have hqb := (pg_spectralMatrix_quad_bounds hW hφM_bd (fun j ↦ dx (k + 1) j - dx k j)).1
      have hmul : (α * (L : ℝ)) * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 ≤
          ∑ i : V, ⟪dx (k + 1) i - dx k i,
            mixVec M (fun j ↦ dx (k + 1) j - dx k j) i⟫_ℝ :=
        (mul_le_mul_of_nonneg_right hα_ub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hqb
      linarith
    have hdq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : V, ‖dq (k + 1) i - dq k i‖ ^ 2 := by positivity
    dsimp only [Vfun] at hen ⊢
    linarith
  have hbreg_nn : ∀ k i,
      0 ≤ (f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
        ⟪F i xStar + uStar i, x (k + 1) i - xStar⟫_ℝ := by
    intro k i
    have hcvx_f := (hf i).fderiv_apply_sub_le (Set.mem_univ xStar) (Set.mem_univ (x (k + 1) i))
      (hF i xStar)
    rw [innerSL_apply_apply] at hcvx_f
    have hsub_g := huStar_opt i (x (k + 1) i)
    rw [inner_add_left]
    linarith
  have hV_nn : ∀ m, 0 ≤ Vfun m := fun m ↦ by
    have hm_nn : 0 ≤ (1 - ρ) / 2 := by linarith [hW.2.2.2.1]
    have hqb := (pg_spectralMatrix_quad_bounds hW hφM_bd (dx m)).1
    have hdx_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ :=
      mul_nonneg (by positivity)
        (le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hqb)
    have hdq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : V, ‖dq m i‖ ^ 2 := by positivity
    dsimp only [Vfun]; linarith
  have hV_noninc : ∀ k, Vfun (k + 1) ≤ Vfun k := fun k ↦ by
    have hs := hstep_breg k
    have hsum_nn : 0 ≤ α * ∑ i : V, ((f i (x (k + 1) i) + g i (x (k + 1) i)) -
        (f i xStar + g i xStar) - ⟪F i xStar + uStar i, x (k + 1) i - xStar⟫_ℝ) :=
      mul_nonneg hα_pos.le (Finset.sum_nonneg fun i _ ↦ hbreg_nn k i)
    linarith
  have hV_le0 : ∀ K, Vfun K ≤ Vfun 0 := fun K ↦ by
    induction K with
    | zero => exact le_rfl
    | succ k ih => exact (hV_noninc k).trans ih
  have htele : ∀ K, α * ∑ k ∈ Finset.range K,
      ∑ i : V, ((f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
        ⟪F i xStar + uStar i, x (k + 1) i - xStar⟫_ℝ) ≤ Vfun 0 := by
    intro K
    have hsum_step : ∑ m ∈ Finset.range K, (Vfun m - Vfun (m + 1)) = Vfun 0 - Vfun K := by
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    have hle : ∑ m ∈ Finset.range K,
        (α * ∑ i : V, ((f i (x (m + 1) i) + g i (x (m + 1) i)) - (f i xStar + g i xStar) -
          ⟪F i xStar + uStar i, x (m + 1) i - xStar⟫_ℝ)) ≤
        ∑ m ∈ Finset.range K, (Vfun m - Vfun (m + 1)) :=
      Finset.sum_le_sum fun m _ ↦ by linarith [hstep_breg m]
    rw [← Finset.mul_sum] at hle
    linarith [hV_nn K]
  intro K hK_pos xBar vStar V₀
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_real_pos
  have hV0_bd : Vfun 0 ≤ V₀ := by
    have hqb := (pg_spectralMatrix_quad_bounds hW hφM_bd (dx 0)).2
    rw [one_mul] at hqb
    have hq0 : q 0 = mixVec S (x 0) := rfl
    dsimp only [Vfun, V₀, dx, dq] at hqb ⊢
    rw [hq0]
    linarith [mul_le_mul_of_nonneg_left hqb (show (0 : ℝ) ≤ 1 / 2 by positivity)]
  have hV0_nn : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  have hS_xBar : ∀ i, mixVec S xBar i = (K : ℝ)⁻¹ • (dq K i - dq 0 i) := fun i ↦ by
    have hsum_S : ∑ k ∈ Finset.range K, mixVec S (x (k + 1)) = dq K - dq 0 := by
      clear hK_pos hK_real_pos hK_ne hV0_bd hV0_nn htele
      induction K with
      | zero => simp
      | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          ext j
          have hq := congrFun (hq_step m) j
          dsimp only [dq]
          rw [Pi.add_apply] at hq
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [hq]; abel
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
    rw [Finset.sum_apply, hsum_xBar, Pi.sub_apply] at hi
    rw [← hi, inv_smul_smul₀ hK_ne]
  have hdq_bd : ∀ m, ∑ i : V, ‖dq m i‖ ^ 2 ≤ 2 * V₀ := fun m ↦ by
    have hm_nn : 0 ≤ (1 - ρ) / 2 := by linarith [hW.2.2.2.1]
    have hqb := (pg_spectralMatrix_quad_bounds hW hφM_bd (dx m)).1
    have hdx_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : V, ⟪dx m i, mixVec M (dx m) i⟫_ℝ :=
      mul_nonneg (by positivity)
        (le_trans (mul_nonneg hm_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hqb)
    have hVm := (hV_le0 m).trans hV0_bd
    dsimp only [Vfun] at hVm
    linarith
  have hS_norm_bd : ∑ i : V, ‖mixVec S xBar i‖ ^ 2 ≤ 8 * V₀ / (K : ℝ) ^ 2 := by
    calc
      ∑ i : V, ‖mixVec S xBar i‖ ^ 2
        = ∑ i : V, ‖(K : ℝ)⁻¹ • (dq K i - dq 0 i)‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hS_xBar i]
      _ = (K : ℝ)⁻¹ ^ 2 * ∑ i : V, ‖dq K i - dq 0 i‖ ^ 2 := by
            simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      _ ≤ (K : ℝ)⁻¹ ^ 2 * (2 * ∑ i : V, ‖dq K i‖ ^ 2 + 2 * ∑ i : V, ‖dq 0 i‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htri := norm_sub_le (dq K i) (dq 0 i)
            nlinarith [sq_nonneg (‖dq K i‖ - ‖dq 0 i‖), norm_nonneg (dq K i - dq 0 i),
              norm_nonneg (dq K i), norm_nonneg (dq 0 i)]
      _ ≤ (K : ℝ)⁻¹ ^ 2 * (2 * (2 * V₀) + 2 * (2 * V₀)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            linarith [hdq_bd K, hdq_bd 0]
      _ = 8 * V₀ / (K : ℝ) ^ 2 := by field_simp [hK_ne]; ring
  have hcons_bd : consensusEnergy xBar ≤ 16 * V₀ / ((1 - ρ) * (K : ℝ) ^ 2) := by
    have hlb := pg_spectralMatrix_consensusEnergy_lb hW hφS_one
      (fun t ht ↦ (hφS_bd t ht).1) xBar
    change ((1 - ρ) / 2) * consensusEnergy xBar ≤ ∑ i : V, ‖mixVec S xBar i‖ ^ 2 at hlb
    have h1r : 0 < 1 - ρ := by linarith [hW.2.2.2.1]
    calc
      consensusEnergy xBar = ((1 - ρ) / 2)⁻¹ * (((1 - ρ) / 2) * consensusEnergy xBar) := by
          field_simp [h1r.ne']
      _ ≤ ((1 - ρ) / 2)⁻¹ * (8 * V₀ / (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hlb.trans hS_norm_bd) (by positivity)
      _ = 16 * V₀ / ((1 - ρ) * (K : ℝ) ^ 2) := by
          field_simp [h1r.ne', hK_ne]; ring
  refine ⟨hcons_bd, ?_⟩
  have hjensen : ∀ i : V, f i (xBar i) + g i (xBar i) ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (f i (x (k + 1) i) + g i (x (k + 1) i)) := by
    intro i
    have hcvx := (hf i).add (hg i)
    have hw_nn : ∀ k ∈ Finset.range K, 0 ≤ ((K : ℝ)⁻¹ : ℝ) := fun _ _ ↦ by positivity
    have hw_sum : ∑ _k ∈ Finset.range K, ((K : ℝ)⁻¹ : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_ne]
    have hx_mem : ∀ k ∈ Finset.range K, x (k + 1) i ∈ (Set.univ : Set H) := fun _ _ ↦ trivial
    have hle := ConvexOn.map_sum_le hcvx hw_nn hw_sum hx_mem
    have hleft : ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ • x (k + 1) i = xBar i := by
      simp only [xBar, ← Finset.smul_sum]
    have hright : ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ * (f i (x (k + 1) i) + g i (x (k + 1) i)) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (f i (x (k + 1) i) + g i (x (k + 1) i)) := by
      rw [← Finset.mul_sum]
    rw [← hleft]
    exact hle.trans_eq hright
  have hobj_gap_ub :
      ∑ i : V, ((f i (xBar i) + g i (xBar i)) - (f i xStar + g i xStar) -
        ⟪vStar i, xBar i - xStar⟫_ℝ) ≤ (V₀ / α) / (K : ℝ) := by
    have hsum_tele : ∑ k ∈ Finset.range K,
        ∑ i : V, ((f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
          ⟪vStar i, x (k + 1) i - xStar⟫_ℝ) ≤ V₀ / α := by
      have h1 := (htele K).trans hV0_bd
      exact (le_div_iff₀ hα_pos).mpr (by linarith)
    calc
      ∑ i : V, ((f i (xBar i) + g i (xBar i)) - (f i xStar + g i xStar) -
          ⟪vStar i, xBar i - xStar⟫_ℝ)
        ≤ ∑ i : V, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
            ((f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
              ⟪vStar i, x (k + 1) i - xStar⟫_ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlin : ∑ k ∈ Finset.range K,
                ((f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
                  ⟪vStar i, x (k + 1) i - xStar⟫_ℝ) =
                (∑ k ∈ Finset.range K, (f i (x (k + 1) i) + g i (x (k + 1) i))) -
                  (K : ℝ) * (f i xStar + g i xStar) -
                  ⟪vStar i, ∑ k ∈ Finset.range K, (x (k + 1) i - xStar)⟫_ℝ := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, ← inner_sum]
            have hinner_eq :
                (K : ℝ)⁻¹ * ⟪vStar i, ∑ k ∈ Finset.range K, (x (k + 1) i - xStar)⟫_ℝ =
                  ⟪vStar i, xBar i - xStar⟫_ℝ := by
              rw [← real_inner_smul_right, Finset.sum_sub_distrib, smul_sub]
              congr 2
              simp only [Finset.sum_const, Finset.card_range,
                ← Nat.cast_smul_eq_nsmul ℝ K, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
            rw [hlin, mul_sub, mul_sub, hinner_eq]
            have hconst : (K : ℝ)⁻¹ * ((K : ℝ) * (f i xStar + g i xStar)) =
                f i xStar + g i xStar := by
              field_simp [hK_ne]
            rw [hconst]
            linarith [hjensen i]
      _ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∑ i : V,
            ((f i (x (k + 1) i) + g i (x (k + 1) i)) - (f i xStar + g i xStar) -
              ⟪vStar i, x (k + 1) i - xStar⟫_ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (K : ℝ)⁻¹ * (V₀ / α) := mul_le_mul_of_nonneg_left hsum_tele (by positivity)
      _ = (V₀ / α) / (K : ℝ) := by rw [inv_mul_eq_div]
  have hfirst_nn : 0 ≤ ∑ i : V,
      ((f i (xBar i) + g i (xBar i)) - (f i xStar + g i xStar) -
        ⟪vStar i, xBar i - xStar⟫_ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hcvx_f := (hf i).fderiv_apply_sub_le (Set.mem_univ xStar) (Set.mem_univ (xBar i))
      (hF i xStar)
    rw [innerSL_apply_apply] at hcvx_f
    have hsub_g := huStar_opt i (xBar i)
    dsimp only [vStar]
    rw [inner_add_left]
    linarith
  have hinner_bd : |∑ i : V, ⟪vStar i, xBar i - xStar⟫_ℝ| ≤
      4 * Real.sqrt ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ) := by
    have hshift : ∑ i : V, ⟪vStar i, xBar i - xStar⟫_ℝ =
        ∑ i : V, ⟪vStar i, xBar i - avgVec xBar⟫_ℝ := by
      have hz : ∑ i : V, ⟪vStar i, avgVec xBar - xStar⟫_ℝ = 0 := by
        rw [← sum_inner, show ∑ i : V, vStar i = 0 from huStar_sum, inner_zero_left]
      have hsplit : ∑ i : V, ⟪vStar i, xBar i - xStar⟫_ℝ =
          ∑ i : V, ⟪vStar i, xBar i - avgVec xBar⟫_ℝ +
            ∑ i : V, ⟪vStar i, avgVec xBar - xStar⟫_ℝ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_add_right]
        congr 1; abel
      rw [hsplit, hz, add_zero]
    rw [hshift]
    have hcs1 : |∑ i : V, ⟪vStar i, xBar i - avgVec xBar⟫_ℝ| ≤
        ∑ i : V, ‖vStar i‖ * ‖xBar i - avgVec xBar‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
    have hcs2 : (∑ i : V, ‖vStar i‖ * ‖xBar i - avgVec xBar‖) ^ 2 ≤
        (∑ i : V, ‖vStar i‖ ^ 2) * consensusEnergy xBar := by
      simpa only [consensusEnergy] using Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (fun i ↦ ‖vStar i‖) (fun i ↦ ‖xBar i - avgVec xBar‖)
    have hprod : (∑ i : V, ‖vStar i‖ ^ 2) * consensusEnergy xBar ≤
        (4 / (K : ℝ)) ^ 2 * ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ))) := by
      have h1 : (∑ i : V, ‖vStar i‖ ^ 2) * consensusEnergy xBar ≤
          (∑ i : V, ‖vStar i‖ ^ 2) * (16 * V₀ / ((1 - ρ) * (K : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcons_bd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc
        (∑ i : V, ‖vStar i‖ ^ 2) * consensusEnergy xBar
          ≤ (∑ i : V, ‖vStar i‖ ^ 2) * (16 * V₀ / ((1 - ρ) * (K : ℝ) ^ 2)) := h1
        _ = (4 / (K : ℝ)) ^ 2 * ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ))) := by
            field_simp [hK_ne]; ring
    have hsq : (∑ i : V, ‖vStar i‖ * ‖xBar i - avgVec xBar‖) ^ 2 ≤
        (4 * Real.sqrt ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ)) := by
        have h1r : 0 < 1 - ρ := by linarith [hW.2.2.2.1]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      calc
        (∑ i : V, ‖vStar i‖ * ‖xBar i - avgVec xBar‖) ^ 2
          ≤ (4 / (K : ℝ)) ^ 2 * ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ))) :=
            hcs2.trans hprod
        _ = (4 * Real.sqrt ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ)) ^ 2 := by
            symm
            rw [div_pow, mul_pow, Real.sq_sqrt hnn]
            ring_nf
    have hrhs_nn :
        0 ≤ 4 * Real.sqrt ((∑ i : V, ‖vStar i‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ) := by
      positivity
    exact hcs1.trans (le_of_sq_le_sq hsq hrhs_nn)
  have hsum_split : ∑ i : V, (f i (xBar i) + g i (xBar i)) - ∑ i : V, (f i xStar + g i xStar) =
      ∑ i : V, ((f i (xBar i) + g i (xBar i)) - (f i xStar + g i xStar) -
        ⟪vStar i, xBar i - xStar⟫_ℝ) +
        ∑ i : V, ⟪vStar i, xBar i - xStar⟫_ℝ := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hsum_split]
  have habs_g := abs_le.mp hinner_bd
  rw [abs_le]
  constructor
  · have hV0_k_nn : 0 ≤ (V₀ / α) / (K : ℝ) :=
      div_nonneg (div_nonneg hV0_nn hα_pos.le) hK_real_pos.le
    rw [add_div]
    linarith [habs_g.1]
  · rw [add_div]
    linarith [hobj_gap_ub, habs_g.2]

end PGExtra

end

end OptimizationDynamics.Convergence.Distributed
