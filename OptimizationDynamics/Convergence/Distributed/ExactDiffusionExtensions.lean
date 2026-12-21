/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Distributed.ExactDiffusion
public import OptimizationDynamics.Probability.OracleNoise
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Probability.MartingaleDifference
import OptimizationDynamics.Sequences.Recurrence

/-!
# Extended Exact Diffusion: Convex Ergodic Rate and Stochastic Convergence (`21.11`)

Complements `OptimizationDynamics.Convergence.Distributed.ExactDiffusion` (`[yuan2019]`) over an
arbitrary real Hilbert space `H`:

* **Non-strongly-convex ergodic Exact Diffusion** (`[yuan2019]`):
  `exact_diffusion_ergodic_convex_convergence` derives exact `O(1 / K²)` consensus energy decay
  and `O(1 / K)` global-average ergodic objective error `fAvg f (avgVec x̄_K) - fAvg f xStar` on
  actual `exactDiffusionTrajectory W F α x₀` for smooth convex local objectives under constant
  stepsize `0 < α ≤ 1 / L` without strong convexity.
* **Stochastic Exact Diffusion** (`[yuan2019]`):
  `stochastic_exact_diffusion_expected_convergence` proves Bochner-integral linear-to-neighborhood
  convergence of an actual `IsStochasticExactDiffusion` trajectory on a filtered probability space
  `(Ω, ℙ, ℱ)` with conditionally unbiased (`IsCenteredOracleNoise`) and bounded-variance oracle
  noise, using the exact spectral identity `W̃² + (S W̃)² = W̃` to obtain the sharp variance term
  `α² |V| σ² / r` with zero heterogeneity bias.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open Finset MeasureTheory OptimizationDynamics OptimizationDynamics.Distributed Matrix
open scoped InnerProductSpace

section ExactDiffusionExtensions

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Nonempty V] [DecidableEq V] in
private lemma ed_mixVec_smul (A : Matrix V V ℝ) (c : ℝ) (v : V → H) :
    mixVec A (c • v) = c • mixVec A v := by
  ext i; simp only [mixVec, Pi.smul_apply, smul_sum, smul_comm (A i _) c]

private lemma ed_convexOn_grad_le {f : H → ℝ} {g : H} {x y : H}
    (hf : ConvexOn ℝ Set.univ f) (hg : HasFDerivAt f (innerSL ℝ g) x) :
    f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  by_cases hxy : y = x
  · subst hxy; simp
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hslope : ∀ t : ℝ, 0 < t → t ≤ 1 →
      f (x + t • (y - x)) - f x ≤ t * (f y - f x) := fun t ht ht1 ↦ by
    have hconv := hf.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t) ht.le
      (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    linarith only [hconv]
  have hle : ⟪g, y - x⟫_ℝ ≤ f y - f x := by
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (⟪g, y - x⟫_ℝ - (f y - f x)) / (2 * ‖y - x‖)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hlo := (Asymptotics.isLittleO_iff.mp hg.isLittleO hε)
    have hcont : Filter.Tendsto (fun t : ℝ ↦ x + t • (y - x)) (nhds 0) (nhds x) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ t • (y - x)) (nhds 0) (nhds ((0 : ℝ) • (y - x))) :=
        Filter.Tendsto.smul Filter.tendsto_id tendsto_const_nhds
      simpa only [zero_smul, add_zero] using h0.const_add x
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖f (x + t • (y - x)) - f x - ⟪g, (x + t • (y - x)) - x⟫_ℝ‖ ≤
          ε * ‖(x + t • (y - x)) - x‖ := by
      have := hcont.eventually hlo
      filter_upwards [nhdsWithin_le_nhds this] with t ht
      simpa only [innerSL_apply_apply] using ht
    obtain ⟨t, hbound, ht0, ht1⟩ :=
      (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    have hsub : (x + t • (y - x)) - x = t • (y - x) := add_sub_cancel_left x _
    rw [hsub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le] at hbound
    have hlow := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hbound)).1
    have hconv := hslope t ht0 ht1.le
    have hε_eq : ε * (t * ‖y - x‖) = t * (⟪g, y - x⟫_ℝ - (f y - f x)) / 2 := by
      dsimp only [ε]; field_simp [hnorm_pos.ne']
    have hcomb : t * (⟪g, y - x⟫_ℝ - (f y - f x)) ≤ t * (⟪g, y - x⟫_ℝ - (f y - f x)) / 2 := by
      linarith only [hlow, hconv, hε_eq]
    have hpos_prod : 0 < t * (⟪g, y - x⟫_ℝ - (f y - f x)) := mul_pos ht0 (by linarith)
    linarith only [hcomb, hpos_prod]
  linarith only [hle]

/-- Exact Diffusion spectral factor `φS(t) = √((1 - min 1 t) / max (1 - ρ) (1 + t))` satisfying
`W̃ (I + S²) = I` on all eigenvalues of a symmetric doubly stochastic matrix `W` with gap `ρ`. -/
def edPhiS (ρ t : ℝ) : ℝ :=
  Real.sqrt ((1 - min 1 t) / max (1 - ρ) (1 + t))

private lemma ed_eig_bd {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ) (a : V) :
    -ρ ≤ hW.1.eigenvalues a ∧ hW.1.eigenvalues a ≤ 1 := by
  rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨_, hle⟩ | ⟨_, ha1⟩
  · exact ⟨(abs_le.mp hle).1, (abs_le.mp hle).2.trans hW.2.2.2.1.le⟩
  · rw [ha1]; exact ⟨by linarith [hW.2.2.1, hW.2.2.2.1], le_refl 1⟩

omit [Nonempty V] in
private lemma ed_wt_spec {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ) :
    wTilde W = spectralMatrix W hW.1 (fun t ↦ (1 + t) / 2) := by
  refine spectralMatrix_eq_of_mulVec_basis hW.1 (fun t ↦ (1 + t) / 2) fun c ↦ ?_
  simp only [wTilde, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    hW.1.mulVec_eigenvectorBasis, smul_add, smul_smul]
  module

private lemma ed_wt_mul_id {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    (v : V → H) :
    let S := spectralMatrix W hW.1 (edPhiS ρ)
    mixVec (wTilde W) (v + mixVec S (mixVec S v)) = v := by
  intro S
  rw [mixVec_add, mixVec_spectralMatrix_mul, ed_wt_spec hW, mixVec_spectralMatrix_mul]
  refine eq_of_basisCoeff_eq hW.1.eigenvectorBasis fun c ↦ ?_
  have hbd := ed_eig_bd hW c
  have hpos : 0 < 1 + hW.1.eigenvalues c := by linarith [hW.2.2.2.1]
  have hφ : edPhiS ρ (hW.1.eigenvalues c) * edPhiS ρ (hW.1.eigenvalues c) =
      (1 - hW.1.eigenvalues c) / (1 + hW.1.eigenvalues c) := by
    dsimp only [edPhiS]
    rw [min_eq_right hbd.2, max_eq_right (by linarith [hW.2.2.2.1]), ← sq,
      Real.sq_sqrt (div_nonneg (by linarith [hbd.2]) hpos.le)]
  have hadd : basisCoeff hW.1.eigenvectorBasis
        (mixVec (spectralMatrix W hW.1 (fun t ↦ (1 + t) / 2)) v +
          mixVec (spectralMatrix W hW.1 (fun t ↦ ((1 + t) / 2) * (edPhiS ρ t * edPhiS ρ t))) v) c =
      basisCoeff hW.1.eigenvectorBasis
        (mixVec (spectralMatrix W hW.1 (fun t ↦ (1 + t) / 2)) v) c +
      basisCoeff hW.1.eigenvectorBasis
        (mixVec (spectralMatrix W hW.1 (fun t ↦ ((1 + t) / 2) *
          (edPhiS ρ t * edPhiS ρ t))) v) c := by
    simp only [basisCoeff, Pi.add_apply, smul_add, sum_add_distrib]
  rw [hadd, basisCoeff_mixVec_spectralMatrix, basisCoeff_mixVec_spectralMatrix, ← add_smul]
  have hscal : (1 + hW.1.eigenvalues c) / 2 +
      (1 + hW.1.eigenvalues c) / 2 *
        (edPhiS ρ (hW.1.eigenvalues c) * edPhiS ρ (hW.1.eigenvalues c)) = 1 := by
    rw [hφ]; field_simp [hpos.ne']; ring
  rw [hscal, one_smul]

private lemma ed_wt_inj {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    (u v : V → H) (huv : mixVec (wTilde W) u = mixVec (wTilde W) v) : u = v := by
  rw [ed_wt_spec hW] at huv
  refine eq_of_basisCoeff_eq hW.1.eigenvectorBasis fun c ↦ ?_
  have h := congrArg (fun z ↦ basisCoeff hW.1.eigenvectorBasis z c) huv
  rw [basisCoeff_mixVec_spectralMatrix, basisCoeff_mixVec_spectralMatrix] at h
  have hbd := ed_eig_bd hW c
  exact smul_right_injective H (by linarith [hW.2.2.2.1] : (1 + hW.1.eigenvalues c) / 2 ≠ 0) h

private lemma ed_S_sum0 {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ) (v : V → H) :
    ∑ i : V, mixVec (spectralMatrix W hW.1 (edPhiS ρ)) v i = 0 := by
  have hS_col : ∀ j : V, ∑ i : V, spectralMatrix W hW.1 (edPhiS ρ) i j = 0 := fun j ↦ by
    have hinner := sum_inner_mixVec_spectralMatrix W hW.1 (edPhiS ρ)
      (fun _ ↦ (1 : ℝ)) (Pi.single j 1)
    have hlhs : ∑ i : V, ⟪(1 : ℝ), mixVec (spectralMatrix W hW.1 (edPhiS ρ))
        (Pi.single j 1) i⟫_ℝ = ∑ i : V, spectralMatrix W hW.1 (edPhiS ρ) i j :=
      sum_congr rfl fun i _ ↦ by
        simp only [mixVec, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          sum_ite_eq', mem_univ, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    have hrhs : ∑ a : V, edPhiS ρ (hW.1.eigenvalues a) *
        ⟪basisCoeff hW.1.eigenvectorBasis (fun _ ↦ (1 : ℝ)) a,
          basisCoeff hW.1.eigenvectorBasis (Pi.single j (1 : ℝ)) a⟫_ℝ = 0 :=
      sum_eq_zero fun a _ ↦ by
        rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨hsum0, _⟩ | ⟨_, ha1⟩
        · have hb1 : basisCoeff hW.1.eigenvectorBasis (fun _ ↦ (1 : ℝ)) a = 0 := by
            simp only [basisCoeff, smul_eq_mul, mul_one, hsum0]
          rw [hb1, inner_zero_left, mul_zero]
        · rw [ha1, show edPhiS ρ 1 = 0 by simp [edPhiS], zero_mul]
    rw [hlhs, hrhs] at hinner; exact hinner
  simp only [mixVec]; rw [sum_comm]
  exact sum_eq_zero fun j _ ↦ by rw [← sum_smul, hS_col j, zero_smul]

private lemma ed_S_const_zero {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ) (y : H) :
    mixVec (spectralMatrix W hW.1 (edPhiS ρ)) (fun _ ↦ y) = 0 := by
  refine eq_of_basisCoeff_eq hW.1.eigenvectorBasis fun a ↦ ?_
  rw [basisCoeff_mixVec_spectralMatrix]
  rw [show basisCoeff hW.1.eigenvectorBasis (0 : V → H) a = 0 by simp [basisCoeff]]
  rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨hsum0, _⟩ | ⟨_, ha1⟩
  · have hc : basisCoeff hW.1.eigenvectorBasis (fun _ : V ↦ y) a = 0 := by
      change ∑ i : V, (hW.1.eigenvectorBasis a).ofLp i = 0 at hsum0
      rw [basisCoeff, ← sum_smul, hsum0, zero_smul]
    rw [hc, smul_zero]
  · rw [ha1, show edPhiS ρ 1 = 0 by simp [edPhiS], zero_smul]

private lemma ed_S_lb {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    (z : V → H) (hz : ∑ i : V, z i = 0) :
    ((1 - ρ) / (1 + ρ)) * ∑ i : V, ‖z i‖ ^ 2 ≤
      ∑ i : V, ‖mixVec (spectralMatrix W hW.1 (edPhiS ρ)) z i‖ ^ 2 := by
  rw [sum_norm_sq_mixVec_spectralMatrix, ← sum_norm_sq_eq_basis_sum hW.1.eigenvectorBasis z,
    mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rcases hasSpectralMixingGap_eigenvalue_trichotomy hW a with ⟨_, hle⟩ | ⟨_, ha1⟩
  · have habs := abs_le.mp hle
    have hφ_lb : (1 - ρ) / (1 + ρ) ≤ edPhiS ρ (hW.1.eigenvalues a) ^ 2 := by
      dsimp only [edPhiS]
      rw [min_eq_right (habs.2.trans hW.2.2.2.1.le), max_eq_right (by linarith [habs.1]),
        Real.sq_sqrt (div_nonneg (by linarith [habs.2, hW.2.2.2.1])
          (by linarith [habs.1, hW.2.2.2.1]))]
      rw [div_le_div_iff₀ (by linarith [hW.2.2.1]) (by linarith [habs.1, hW.2.2.2.1])]
      nlinarith [habs.1, habs.2]
    exact mul_le_mul_of_nonneg_right hφ_lb (sq_nonneg _)
  · have hbz := basisCoeff_zero_of_eig_one hW hz ha1
    change _ * ‖basisCoeff hW.1.eigenvectorBasis z a‖ ^ 2 ≤
      edPhiS ρ (hW.1.eigenvalues a) ^ 2 * ‖basisCoeff hW.1.eigenvectorBasis z a‖ ^ 2
    rw [hbz, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

private lemma ed_primalDual_eq {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    (α : ℝ) (g x q : ℕ → V → H)
    (hq0 : q 0 = 0)
    (hq_step : ∀ k, q (k + 1) = q k + mixVec (spectralMatrix W hW.1 (edPhiS ρ)) (x (k + 1)))
    (hx1 : x 1 = mixVec (wTilde W) (fun i ↦ x 0 i - α • g 0 i))
    (hx2 : ∀ k, x (k + 2) = mixVec (wTilde W)
      (fun i ↦ 2 • x (k + 1) i - x k i - α • (g (k + 1) i - g k i))) :
    let S := spectralMatrix W hW.1 (edPhiS ρ)
    ∀ k : ℕ, (x (k + 1) - x k) + mixVec S (q (k + 1)) + (fun i ↦ α • g k i) = 0 := by
  intro S k
  have hwt0 : mixVec (wTilde W) (0 : V → H) = 0 := by
    ext i; simp only [mixVec, Pi.zero_apply, smul_zero, sum_const_zero]
  induction k with
  | zero =>
    refine ed_wt_inj hW _ 0 ?_
    rw [mixVec_add, mixVec_add, hwt0]
    have hq1 : q 1 = mixVec S (x 1) := by rw [hq_step 0, hq0, zero_add]
    have hwt_lhs : mixVec (wTilde W) (x 1 - x 0 + mixVec S (q 1)) =
        x 1 - mixVec (wTilde W) (x 0) := by
      have hr : x 1 - x 0 + mixVec S (q 1) = (x 1 + mixVec S (mixVec S (x 1))) - x 0 := by
        rw [hq1]; abel
      rw [hr, mixVec_sub, ed_wt_mul_id hW (x 1)]
    have hsub_add : mixVec (wTilde W) (x 1 - x 0) + mixVec (wTilde W) (mixVec S (q 1)) +
        mixVec (wTilde W) (fun i ↦ α • g 0 i) =
        mixVec (wTilde W) (x 1 - x 0 + mixVec S (q 1)) +
          mixVec (wTilde W) (fun i ↦ α • g 0 i) := by rw [← mixVec_add]
    have hx1' : x 1 = mixVec (wTilde W) (x 0) - mixVec (wTilde W) (fun i ↦ α • g 0 i) := by
      rw [← mixVec_sub]; exact hx1
    rw [hsub_add, hwt_lhs, hx1']; abel
  | succ k ih =>
    refine ed_wt_inj hW _ 0 ?_
    rw [mixVec_add, mixVec_add, hwt0]
    have hih_wt : mixVec (wTilde W) (mixVec S (q (k + 1))) =
        -(mixVec (wTilde W) (x (k + 1) - x k) + mixVec (wTilde W) (fun i ↦ α • g k i)) := by
      have h1 := congrArg (mixVec (wTilde W)) ih
      rw [mixVec_add, mixVec_add, hwt0] at h1
      rw [← sub_eq_zero] at h1 ⊢; rw [← h1]; abel
    have hwt_lhs : mixVec (wTilde W) (x (k + 2) - x (k + 1) + mixVec S (q (k + 2))) =
        x (k + 2) - mixVec (wTilde W) (x (k + 1)) + mixVec (wTilde W) (mixVec S (q (k + 1))) := by
      have hr : x (k + 2) - x (k + 1) + mixVec S (q (k + 2)) =
          (x (k + 2) + mixVec S (mixVec S (x (k + 2)))) - x (k + 1) + mixVec S (q (k + 1)) := by
        rw [hq_step (k + 1), mixVec_add]; abel
      rw [hr, mixVec_add, mixVec_sub, ed_wt_mul_id hW (x (k + 2))]
    have hcomb : mixVec (wTilde W) (x (k + 2) - x (k + 1)) +
        mixVec (wTilde W) (mixVec S (q (k + 2))) +
        mixVec (wTilde W) (fun i ↦ α • g (k + 1) i) =
        mixVec (wTilde W) (x (k + 2) - x (k + 1) + mixVec S (q (k + 2))) +
          mixVec (wTilde W) (fun i ↦ α • g (k + 1) i) := by rw [← mixVec_add]
    have h2x : mixVec (wTilde W) (x (k + 1)) + mixVec (wTilde W) (x (k + 1) - x k) =
        mixVec (wTilde W) (fun i ↦ 2 • x (k + 1) i - x k i) := by
      rw [← mixVec_add]; congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply]
      rw [two_smul]; abel
    have hstep_eq : x (k + 2) = mixVec (wTilde W) (fun i ↦ 2 • x (k + 1) i - x k i) -
        (mixVec (wTilde W) (fun i ↦ α • g (k + 1) i) - mixVec (wTilde W) (fun i ↦ α • g k i)) := by
      rw [hx2 k, ← mixVec_sub, ← mixVec_sub]
      congr 1; ext i; simp only [Pi.sub_apply]; rw [smul_sub]
    rw [hcomb, hwt_lhs, hih_wt]
    have hfin : x (k + 2) - mixVec (wTilde W) (x (k + 1)) +
        -(mixVec (wTilde W) (x (k + 1) - x k) + mixVec (wTilde W) (fun i ↦ α • g k i)) +
        mixVec (wTilde W) (fun i ↦ α • g (k + 1) i) =
        x (k + 2) - (mixVec (wTilde W) (x (k + 1)) + mixVec (wTilde W) (x (k + 1) - x k)) +
          (mixVec (wTilde W) (fun i ↦ α • g (k + 1) i) - mixVec (wTilde W) (fun i ↦ α • g k i)) :=
      by abel
    rw [hfin, h2x, hstep_eq]; abel

/-- **Exact Diffusion non-strongly-convex ergodic convergence (`21.11`, [yuan2019]).**
For convex `L`-smooth local objectives `f i : H → ℝ` on an arbitrary real Hilbert space `H`
(without strong convexity!) over a network with symmetric doubly stochastic mixing matrix `W`
having spectral mixing gap `ρ ∈ [0, 1)`, constant-stepsize Exact Diffusion with
`0 < α ≤ 1 / L` achieves exact `O(1 / K²)` consensus energy decay and `O(1 / K)` global-average
ergodic objective suboptimality `fAvg f (avgVec x̄_K) - fAvg f xStar` on
`x̄_K = K⁻¹ ∑_{k=0}^{K-1} x_{k+1}`.

This formalization differs from [yuan2019] by working on an arbitrary real Hilbert space `H` and
proving the one-step primal-dual descent inequality directly via the spectral factorization
`W̃ (I + S²) = I` and `L`-smoothness without requiring strong convexity. -/
@[main_result, cite yuan2019 "Exact Diffusion convex ergodic convergence without strong convexity"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := ergodic)
    (rate := "O(1/K²) consensus energy and O(1/K) global-average ergodic objective gap")]
theorem exact_diffusion_ergodic_convex_convergence {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {L : NNReal}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i)) (hL_pos : 0 < (L : ℝ))
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ (L : ℝ)⁻¹)
    (x₀ : V → H) :
    let sMin := (1 - ρ) / (1 + ρ)
    let x := exactDiffusionTrajectory W F α x₀
    ∃ qStar : V → H,
      (∑ i : V, qStar i = 0) ∧
      ∀ K : ℕ, 0 < K →
        let xBar : V → H := fun i ↦ (K : ℝ)⁻¹ • ∑ k ∈ range K, x (k + 1) i
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : V, ‖x₀ i - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : V, ‖qStar i‖ ^ 2
        consensusEnergy xBar ≤ 8 * V₀ / (sMin * (K : ℝ) ^ 2) ∧
        fAvg f (avgVec xBar) - fAvg f xStar ≤
          (Fintype.card V : ℝ)⁻¹ *
            (2 * V₀ / (α * (K : ℝ)) +
              4 * Real.sqrt (8 * V₀ / sMin * ∑ i : V, ‖F i xStar‖ ^ 2) / (K : ℝ) +
              8 * (L : ℝ) * V₀ / (sMin * (K : ℝ) ^ 2)) := by
  intro sMin x
  let S := spectralMatrix W hW.1 (edPhiS ρ)
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hsMin_pos : 0 < sMin := div_pos (by linarith) (by linarith)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hS_nz : ∀ t, |t| ≤ ρ → edPhiS ρ t ≠ 0 := fun t ht h0 ↦ by
    have habs := abs_le.mp ht
    have hsq : edPhiS ρ t ^ 2 = (1 - t) / (1 + t) := by
      dsimp only [edPhiS]
      rw [min_eq_right (habs.2.trans hρ_lt.le), max_eq_right (by linarith [habs.1]),
        Real.sq_sqrt (div_nonneg (by linarith [habs.2, hρ_lt]) (by linarith [habs.1, hρ_lt]))]
    have hpos : 0 < (1 - t) / (1 + t) :=
      div_pos (by linarith [habs.2, hρ_lt]) (by linarith [habs.1, hρ_lt])
    rw [h0, zero_pow two_ne_zero] at hsq; linarith
  have hFStar_sum : ∑ i : V, F i xStar = 0 := by
    have h := congrArg (fun z : H ↦ (Fintype.card V : ℝ) • z) hxStar
    simp only [FAvg, avgVec, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, smul_zero] at h
    exact h
  obtain ⟨qStar, hqStar_sum, hqStar_eq⟩ :=
    spectralMatrix_solve_zero_sum hW hS_nz (fun i ↦ -(α • F i xStar))
      (by simp only [sum_neg_distrib, ← smul_sum, hFStar_sum, smul_zero, neg_zero])
  refine ⟨qStar, hqStar_sum, fun K hK ↦ ?_⟩
  intro xBar V₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let q : ℕ → V → H := Nat.rec 0 (fun k prev ↦ prev + mixVec S (x (k + 1)))
  have hupd_x := ed_primalDual_eq hW α (fun k i ↦ F i (x k i)) x q rfl
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl)
  have hq_sum : ∀ k, ∑ i : V, q k i = 0 := fun k ↦ by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      change ∑ i : V, (q k i + mixVec S (x (k + 1)) i) = 0
      rw [sum_add_distrib, ih, ed_S_sum0 hW, add_zero]
  have hS_sym : ∀ u v : V → H, ∑ i : V, ⟪u i, mixVec S v i⟫_ℝ = ∑ i : V, ⟪v i, mixVec S u i⟫_ℝ :=
    fun u v ↦ by
      rw [sum_inner_mixVec_spectralMatrix, sum_inner_mixVec_spectralMatrix]
      exact sum_congr rfl fun _ _ ↦ congrArg (edPhiS ρ _ * ·) (real_inner_comm _ _)
  let Vseq (k : ℕ) : ℝ :=
    (1 / 2 : ℝ) * ∑ i : V, ‖x k i - xStar‖ ^ 2 + (1 / 2 : ℝ) * ∑ i : V, ‖q k i - qStar i‖ ^ 2
  have hstep : ∀ k : ℕ,
      α * (∑ i : V, f i (x (k + 1) i) - ∑ i : V, f i xStar -
          ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ) +
        Vseq (k + 1) ≤ Vseq k := fun k ↦ by
    have hpd : ∀ i : V, (x (k + 1) i - x k i) + mixVec S (q (k + 1) - qStar) i +
        α • (F i (x k i) - F i xStar) = 0 := fun i ↦ by
      have hi := congrFun (hupd_x k) i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
      rw [mixVec_sub, Pi.sub_apply, congrFun hqStar_eq i, smul_sub]
      rw [show x (k + 1) i - x k i + (mixVec S (q (k + 1)) i - -(α • F i xStar)) +
          (α • F i (x k i) - α • F i xStar) =
          x (k + 1) i - x k i + mixVec S (q (k + 1)) i + α • F i (x k i) by abel, hi]
    have hq_diff : ∀ i : V, (q (k + 1) i - qStar i) - (q k i - qStar i) =
        mixVec S (fun j ↦ x (k + 1) j - xStar) i := fun i ↦ by
      have h1 : mixVec S (fun j ↦ x (k + 1) j - xStar) i = mixVec S (x (k + 1)) i := by
        change mixVec S (x (k + 1) - fun _ ↦ xStar) i = _
        rw [mixVec_sub, Pi.sub_apply, ed_S_const_zero hW xStar, Pi.zero_apply, sub_zero]
      rw [h1]; change (q k i + mixVec S (x (k + 1)) i - qStar i) - (q k i - qStar i) = _; abel
    have hinner0 : (∑ i : V, ⟪x (k + 1) i - xStar, x (k + 1) i - x k i⟫_ℝ) +
        (∑ i : V, ⟪q (k + 1) i - qStar i, (q (k + 1) i - qStar i) - (q k i - qStar i)⟫_ℝ) +
        α * ∑ i : V, ⟪F i (x k i) - F i xStar, x (k + 1) i - xStar⟫_ℝ = 0 := by
      have h0 : ∑ i : V, ⟪x (k + 1) i - xStar, (x (k + 1) i - x k i) +
          mixVec S (q (k + 1) - qStar) i + α • (F i (x k i) - F i xStar)⟫_ℝ = 0 :=
        sum_eq_zero fun i _ ↦ by rw [hpd i, inner_zero_right]
      simp only [inner_add_right, inner_smul_right, sum_add_distrib, ← mul_sum] at h0
      have hc : ∑ i : V, ⟪x (k + 1) i - xStar, mixVec S (q (k + 1) - qStar) i⟫_ℝ =
          ∑ i : V, ⟪q (k + 1) i - qStar i, (q (k + 1) i - qStar i) - (q k i - qStar i)⟫_ℝ := by
        simp_rw [hq_diff]; exact hS_sym _ _
      have hf_c : ∑ i : V, ⟪x (k + 1) i - xStar, F i (x k i) - F i xStar⟫_ℝ =
          ∑ i : V, ⟪F i (x k i) - F i xStar, x (k + 1) i - xStar⟫_ℝ :=
        sum_congr rfl fun _ _ ↦ (real_inner_comm _ _).symm
      rw [hc, hf_c] at h0; exact h0
    have hid_x : 2 * ∑ i : V, ⟪x (k + 1) i - xStar, x (k + 1) i - x k i⟫_ℝ =
        (∑ i : V, ‖x (k + 1) i - xStar‖ ^ 2) - (∑ i : V, ‖x k i - xStar‖ ^ 2) +
          ∑ i : V, ‖x (k + 1) i - x k i‖ ^ 2 := by
      have h1 : ∀ i : V, 2 * ⟪x (k + 1) i - xStar, x (k + 1) i - x k i⟫_ℝ =
          ‖x (k + 1) i - xStar‖ ^ 2 - ‖x k i - xStar‖ ^ 2 + ‖x (k + 1) i - x k i‖ ^ 2 := fun i ↦ by
        have h := norm_sub_sq_real (x (k + 1) i - xStar) (x k i - xStar)
        rw [show (x (k + 1) i - xStar) - (x k i - xStar) = x (k + 1) i - x k i by abel] at h
        rw [show x (k + 1) i - x k i = (x (k + 1) i - xStar) - (x k i - xStar) by abel,
          inner_sub_right, real_inner_self_eq_norm_sq]
        rw [show x (k + 1) i - xStar - (x k i - xStar) = x (k + 1) i - x k i by abel]
        linarith only [h]
      rw [mul_sum]; simp_rw [h1, sum_add_distrib, sum_sub_distrib]
    have hid_q' : 2 * ∑ i : V, ⟪q (k + 1) i - qStar i,
          (q (k + 1) i - qStar i) - (q k i - qStar i)⟫_ℝ ≥
        (∑ i : V, ‖q (k + 1) i - qStar i‖ ^ 2) - (∑ i : V, ‖q k i - qStar i‖ ^ 2) := by
      have h1 : ∀ i : V, ‖q (k + 1) i - qStar i‖ ^ 2 - ‖q k i - qStar i‖ ^ 2 ≤
          2 * ⟪q (k + 1) i - qStar i, (q (k + 1) i - qStar i) - (q k i - qStar i)⟫_ℝ := fun i ↦ by
        have h := norm_sub_sq_real (q (k + 1) i - qStar i) (q k i - qStar i)
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith only [h, sq_nonneg ‖(q (k + 1) i - qStar i) - (q k i - qStar i)‖]
      have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ h1 i
      rw [sum_sub_distrib, ← mul_sum] at hs; exact hs
    have hobj_i : ∀ i : V, f i (x (k + 1) i) - f i xStar - ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ ≤
        ⟪F i (x k i) - F i xStar, x (k + 1) i - xStar⟫_ℝ +
          (L : ℝ) / 2 * ‖x (k + 1) i - x k i‖ ^ 2 := fun i ↦ by
      have hdesc := descentLemma convex_univ (Set.mem_univ (x k i)) (Set.mem_univ (x (k + 1) i))
        (fun y _ ↦ hF i y) (hL i).lipschitzOnWith
      have hcvx := ed_convexOn_grad_le (hf i) (hF i (x k i)) (y := xStar)
      have hsplit : ⟪F i (x k i), x (k + 1) i - x k i⟫_ℝ - ⟪F i (x k i), xStar - x k i⟫_ℝ =
          ⟪F i (x k i) - F i xStar, x (k + 1) i - xStar⟫_ℝ +
            ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ := by
        rw [← inner_sub_right, inner_sub_left]
        rw [show x (k + 1) i - x k i - (xStar - x k i) = x (k + 1) i - xStar by abel]; ring
      linarith only [hdesc, hcvx, hsplit]
    have hobj_sum := sum_le_sum fun i (_ : i ∈ univ) ↦ hobj_i i
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hobj_sum
    have hαL : α * ((L : ℝ) / 2) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hα_ub hL_pos.le
      rw [inv_mul_cancel₀ hL_pos.ne'] at h1; linarith only [h1]
    have hm_obj := mul_le_mul_of_nonneg_left hobj_sum hα_pos.le
    have hm_αL := mul_le_mul_of_nonneg_right hαL
      (sum_nonneg (s := univ) fun i _ ↦ sq_nonneg ‖x (k + 1) i - x k i‖)
    dsimp only [Vseq]
    linarith only [hinner0, hid_x, hid_q', hm_obj, hm_αL]
  have htel : α * ∑ k ∈ range K, (∑ i : V, f i (x (k + 1) i) - ∑ i : V, f i xStar -
      ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ) + Vseq K ≤ Vseq 0 := by
    have hs := sum_le_sum fun k (_ : k ∈ range K) ↦ hstep k
    simp only [sum_add_distrib, ← mul_sum] at hs
    have hdiff : ∑ k ∈ range K, (Vseq (k + 1) - Vseq k) = Vseq K - Vseq 0 :=
      sum_range_sub Vseq K
    have hs' : α * ∑ k ∈ range K, (∑ i : V, f i (x (k + 1) i) - ∑ i : V, f i xStar -
          ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ) + ∑ k ∈ range K, (Vseq (k + 1) - Vseq k) ≤
        0 := by
      have h0 : ∑ k ∈ range K, (α * (∑ i : V, f i (x (k + 1) i) - ∑ i : V, f i xStar -
          ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ) + (Vseq (k + 1) - Vseq k)) ≤ 0 :=
        sum_nonpos fun k _ ↦ by linarith only [hstep k]
      simpa only [sum_add_distrib, ← mul_sum] using h0
    linarith only [hs', hdiff]
  have hV0_eq : Vseq 0 = V₀ := by
    dsimp only [Vseq, V₀, x, q]
    refine congrArg₂ (· + ·) rfl (congrArg _ (sum_congr rfl fun _ _ ↦ by simp))
  have hVseq_nn : ∀ k, 0 ≤ Vseq k := fun _ ↦ by dsimp [Vseq]; positivity
  have hcons : consensusEnergy xBar ≤ 8 * V₀ / (sMin * (K : ℝ) ^ 2) := by
    have hqK_eq : q K = (K : ℝ) • mixVec S xBar := by
      have hsum_q : ∀ m : ℕ, q m = ∑ k ∈ range m, mixVec S (x (k + 1)) := fun m ↦ by
        induction m with
        | zero => simp [q]
        | succ m ih => rw [sum_range_succ, ← ih]
      rw [hsum_q K]; ext i
      simp only [Pi.smul_apply, mixVec, xBar, smul_sum, Finset.sum_apply]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
      change S i j • x (k + 1) j = (K : ℝ) • (S i j • ((K : ℝ)⁻¹ • x (k + 1) j))
      rw [smul_smul, smul_smul]; congr 1; field_simp [hK_pos.ne']
    have hnorm_qK : ∑ i : V, ‖q K i - qStar i‖ ^ 2 ≤ 2 * V₀ := by
      have : (1 / 2 : ℝ) * ∑ i : V, ‖q K i - qStar i‖ ^ 2 ≤ Vseq K := by
        dsimp [Vseq]; linarith [sum_nonneg (s := univ) fun i _ ↦ sq_nonneg ‖x K i - xStar‖]
      have hobj_nn : ∀ k, 0 ≤ ∑ i : V, f i (x (k + 1) i) - ∑ i : V, f i xStar -
          ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ := fun k ↦ by
        have hs := sum_le_sum fun i (_ : i ∈ univ) ↦
          ed_convexOn_grad_le (hf i) (hF i xStar) (y := x (k + 1) i)
        simp only [sum_add_distrib] at hs; linarith only [hs]
      have hVK_le : Vseq K ≤ V₀ := by
        have hsum_nn := mul_nonneg hα_pos.le (sum_nonneg fun k (_ : k ∈ range K) ↦ hobj_nn k)
        linarith only [htel, hV0_eq, hsum_nn]
      linarith only [this, hVK_le]
    have hnorm_qStar : ∑ i : V, ‖qStar i‖ ^ 2 ≤ 2 * V₀ := by
      dsimp only [V₀]; linarith [sum_nonneg (s := univ) fun i _ ↦ sq_nonneg ‖x₀ i - xStar‖]
    have hqK_norm : ∑ i : V, ‖q K i‖ ^ 2 ≤ 8 * V₀ := by
      have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ by
        have hy := young_add_sq (q K i - qStar i) (qStar i) one_pos
        rw [sub_add_cancel, inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy; exact hy
      simp only [sum_add_distrib, ← mul_sum] at hs
      linarith only [hs, hnorm_qK, hnorm_qStar]
    have hS_ce : sMin * consensusEnergy xBar ≤ ∑ i : V, ‖mixVec S xBar i‖ ^ 2 := by
      have heq : mixVec S xBar = mixVec S (fun i ↦ xBar i - avgVec xBar) := by
        change mixVec S xBar = mixVec S (xBar - fun _ ↦ avgVec xBar)
        rw [mixVec_sub, ed_S_const_zero hW (avgVec xBar), sub_zero]
      rw [heq]; exact ed_S_lb hW (fun i ↦ xBar i - avgVec xBar) (sum_sub_avgVec xBar)
    have hK2 : (K : ℝ) ^ 2 * ∑ i : V, ‖mixVec S xBar i‖ ^ 2 = ∑ i : V, ‖q K i‖ ^ 2 := by
      rw [hqK_eq, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hK_pos, mul_pow]
    exact (le_div_iff₀ (by positivity)).mpr (by
      have hm := mul_le_mul_of_nonneg_left hS_ce (sq_nonneg (K : ℝ))
      linarith only [hm, hK2, hqK_norm])
  refine ⟨hcons, ?_⟩
  have hsum_obj : ∑ i : V, f i (xBar i) - ∑ i : V, f i xStar ≤
      V₀ / (α * (K : ℝ)) + ∑ i : V, ⟪F i xStar, xBar i - xStar⟫_ℝ := by
    have hj : ∀ i : V, f i (xBar i) ≤ (K : ℝ)⁻¹ * ∑ k ∈ range K, f i (x (k + 1) i) := fun i ↦ by
      have h := (hf i).map_sum_le (t := range K) (w := fun _ ↦ (K : ℝ)⁻¹)
        (p := fun k ↦ x (k + 1) i) (fun _ _ ↦ inv_nonneg.mpr hK_pos.le)
        (by simp [hK_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
      simpa only [smul_eq_mul, ← smul_sum, ← mul_sum] using h
    have hjs := sum_le_sum fun i (_ : i ∈ univ) ↦ hj i
    rw [← mul_sum, sum_comm] at hjs
    have hlin : (K : ℝ)⁻¹ * ∑ k ∈ range K, ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ =
        ∑ i : V, ⟪F i xStar, xBar i - xStar⟫_ℝ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← inner_sum, ← inner_smul_right]; congr 1
      simp only [xBar, sum_sub_distrib, sum_const, card_range, smul_sub]
      congr 1; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]
    have htel' := htel
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at htel'
    have hsc := mul_le_mul_of_nonneg_left htel' (inv_nonneg.mpr (mul_pos hα_pos hK_pos).le)
    have hrew : (α * (K : ℝ))⁻¹ * (α * (∑ k ∈ range K, ∑ i : V, f i (x (k + 1) i) -
        (K : ℝ) * ∑ i : V, f i xStar -
        ∑ k ∈ range K, ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ)) =
        (K : ℝ)⁻¹ * ∑ k ∈ range K, ∑ i : V, f i (x (k + 1) i) - ∑ i : V, f i xStar -
        (K : ℝ)⁻¹ * ∑ k ∈ range K, ∑ i : V, ⟪F i xStar, x (k + 1) i - xStar⟫_ℝ := by
      field_simp [hα_pos.ne', hK_pos.ne']
    have hV_nn := mul_nonneg (inv_nonneg.mpr (mul_pos hα_pos hK_pos).le) (hVseq_nn K)
    rw [hV0_eq] at hsc
    linarith only [hjs, hlin, hsc, hrew, hV_nn, show (α * (K : ℝ))⁻¹ * V₀ = V₀ / (α * (K : ℝ)) by
      rw [div_eq_inv_mul]]
  have hcross_eq : ∑ i : V, ⟪F i xStar, xBar i - xStar⟫_ℝ =
      ∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ := by
    have h0 : ∑ i : V, ⟪F i xStar, avgVec xBar - xStar⟫_ℝ = 0 := by
      rw [← sum_inner, hFStar_sum, inner_zero_left]
    have hsplit : ∑ i : V, ⟪F i xStar, xBar i - xStar⟫_ℝ =
        ∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ +
          ∑ i : V, ⟪F i xStar, avgVec xBar - xStar⟫_ℝ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [← inner_add_right]; congr 1; abel
    linarith only [hsplit, h0]
  have hdiff_sum : ∑ i : V, f i (avgVec xBar) - ∑ i : V, f i xStar ≤
      2 * (∑ i : V, f i (xBar i) - ∑ i : V, f i xStar) +
        2 * (-∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ) +
        (L : ℝ) * consensusEnergy xBar := by
    have hnode : ∀ i : V, f i (avgVec xBar) - f i xStar ≤
        2 * (f i (xBar i) - f i xStar) - 2 * ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ -
          ⟪F i xStar, avgVec xBar - xStar⟫_ℝ + (L : ℝ) * ‖xBar i - avgVec xBar‖ ^ 2 := fun i ↦ by
      have hdesc := descentLemma convex_univ (Set.mem_univ (xBar i)) (Set.mem_univ (avgVec xBar))
        (fun y _ ↦ hF i y) (hL i).lipschitzOnWith
      have hcoer := smoothConvex_interpolationInequality (hf i) (hF i) (hL i) hL_pos
        xStar (xBar i)
      have hmid : ⟪F i (xBar i) - F i xStar, avgVec xBar - xBar i⟫_ℝ ≤
          (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖ ^ 2 / 2 +
            (L : ℝ) * ‖avgVec xBar - xBar i‖ ^ 2 / 2 := by
        have hcs := real_inner_le_norm (F i (xBar i) - F i xStar) (avgVec xBar - xBar i)
        have hsq := sq_nonneg (Real.sqrt (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖ -
          Real.sqrt (L : ℝ) * ‖avgVec xBar - xBar i‖)
        have hrt : Real.sqrt (L : ℝ)⁻¹ * Real.sqrt (L : ℝ) = 1 := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne', Real.sqrt_one]
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hL_pos.le),
          Real.sq_sqrt hL_pos.le] at hsq
        have hcross : 2 * (Real.sqrt (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖) *
            (Real.sqrt (L : ℝ) * ‖avgVec xBar - xBar i‖) =
            2 * (‖F i (xBar i) - F i xStar‖ * ‖avgVec xBar - xBar i‖) := by
          linear_combination 2 * ‖F i (xBar i) - F i xStar‖ * ‖avgVec xBar - xBar i‖ * hrt
        linarith only [hcs, hsq, hcross]
      have hsplit : ⟪F i (xBar i), avgVec xBar - xBar i⟫_ℝ =
          ⟪F i xStar, avgVec xBar - xBar i⟫_ℝ +
            ⟪F i (xBar i) - F i xStar, avgVec xBar - xBar i⟫_ℝ := by
        rw [← inner_add_left]; congr 1; abel
      have hneg : ⟪F i xStar, avgVec xBar - xBar i⟫_ℝ = -⟪F i xStar, xBar i - avgVec xBar⟫_ℝ := by
        rw [← inner_neg_right]; congr 1; abel
      have h0 : ⟪F i xStar, xBar i - xStar⟫_ℝ =
          ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ + ⟪F i xStar, avgVec xBar - xStar⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      rw [norm_sub_rev (avgVec xBar) (xBar i)] at hdesc hmid
      linarith only [hdesc, hcoer, hmid, hsplit, hneg, h0]
    have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ hnode i
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hs
    have h0 : ∑ i : V, ⟪F i xStar, avgVec xBar - xStar⟫_ℝ = 0 := by
      rw [← sum_inner, hFStar_sum, inner_zero_left]
    rw [h0, sub_zero] at hs
    dsimp only [consensusEnergy]
    linarith only [hs]
  have hcs_bd : |∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ| ≤
      Real.sqrt (8 * V₀ / sMin * ∑ i : V, ‖F i xStar‖ ^ 2) / (K : ℝ) := by
    have h1 : |∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ| ≤
        ∑ i : V, ‖F i xStar‖ * ‖xBar i - avgVec xBar‖ :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_real_inner_le_norm _ _)
    have h2 : (∑ i : V, ‖F i xStar‖ * ‖xBar i - avgVec xBar‖) ^ 2 ≤
        (∑ i : V, ‖F i xStar‖ ^ 2) * consensusEnergy xBar :=
      sum_mul_sq_le_sq_mul_sq univ (fun i ↦ ‖F i xStar‖) (fun i ↦ ‖xBar i - avgVec xBar‖)
    have hV0_nn : 0 ≤ V₀ := by dsimp [V₀]; positivity
    have h3 : (∑ i : V, ‖F i xStar‖ ^ 2) * consensusEnergy xBar ≤
        (Real.sqrt (8 * V₀ / sMin * ∑ i : V, ‖F i xStar‖ ^ 2) / (K : ℝ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hcons (sum_nonneg (s := univ) fun i _ ↦
        sq_nonneg ‖F i xStar‖)
      refine hm.trans_eq ?_
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hsMin_pos.ne', hK_pos.ne']
    exact h1.trans (le_of_sq_le_sq (h2.trans h3) (by positivity))
  have hLcons : (L : ℝ) * consensusEnergy xBar ≤ 8 * (L : ℝ) * V₀ / (sMin * (K : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left hcons hL_pos.le).trans_eq (by ring)
  have htot : ∑ i : V, f i (avgVec xBar) - ∑ i : V, f i xStar ≤
      2 * V₀ / (α * (K : ℝ)) +
        4 * Real.sqrt (8 * V₀ / sMin * ∑ i : V, ‖F i xStar‖ ^ 2) / (K : ℝ) +
        8 * (L : ℝ) * V₀ / (sMin * (K : ℝ) ^ 2) := by
    have h1 := (abs_le.mp hcs_bd).2
    have h2 := (abs_le.mp hcs_bd).1
    have hrew1 : 2 * (V₀ / (α * (K : ℝ))) = 2 * V₀ / (α * (K : ℝ)) := by ring
    have hrew2 : 4 * (Real.sqrt (8 * V₀ / sMin * ∑ i : V, ‖F i xStar‖ ^ 2) / (K : ℝ)) =
        4 * Real.sqrt (8 * V₀ / sMin * ∑ i : V, ‖F i xStar‖ ^ 2) / (K : ℝ) := by ring
    linarith only [hdiff_sum, hsum_obj, hcross_eq, h1, h2, hLcons, hrew1, hrew2]
  have hsc := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)
  dsimp only [fAvg]; rwa [mul_sub] at hsc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Trajectory predicate for Stochastic Exact Diffusion (`[yuan2019]`) with mixing matrix
`W̃ = (I + W) / 2`, constant stepsize `α`, local gradients `F`, and oracle noise `ξ`. -/
def IsStochasticExactDiffusion (W : Matrix V V ℝ) (α : ℝ) (F : V → H → H)
    (x : ℕ → Ω → V → H) (ξ : ℕ → V → Ω → H) : Prop :=
  (∀ ω i, x 1 ω i = mixVec (wTilde W) (fun j ↦ x 0 ω j - α • (F j (x 0 ω j) + ξ 0 j ω)) i) ∧
  (∀ k ω i, x (k + 2) ω i = mixVec (wTilde W)
    (fun j ↦ 2 • x (k + 1) ω j - x k ω j -
      α • ((F j (x (k + 1) ω j) + ξ (k + 1) j ω) - (F j (x k ω j) + ξ k j ω))) i)

/-- Spectral energy identity for Exact Diffusion noise injection:
`∑ i, ‖(W̃ ξ) i‖² + ∑ i, ‖(S W̃ ξ) i‖² ≤ ∑ i, ‖ξ i‖²`. -/
private lemma ed_noise_energy_le {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    (ξ : V → H) :
    let S := spectralMatrix W hW.1 (edPhiS ρ)
    ∑ i : V, ‖mixVec (wTilde W) ξ i‖ ^ 2 +
        ∑ i : V, ‖mixVec S (mixVec (wTilde W) ξ) i‖ ^ 2 ≤
      ∑ i : V, ‖ξ i‖ ^ 2 := by
  intro S
  rw [ed_wt_spec hW, mixVec_spectralMatrix_mul,
    sum_norm_sq_mixVec_spectralMatrix, sum_norm_sq_mixVec_spectralMatrix,
    ← sum_add_distrib, ← sum_norm_sq_eq_basis_sum hW.1.eigenvectorBasis ξ]
  refine sum_le_sum fun a _ ↦ ?_
  have hbd := ed_eig_bd hW a
  have hpos : 0 < 1 + hW.1.eigenvalues a := by linarith [hW.2.2.2.1]
  have hφ : edPhiS ρ (hW.1.eigenvalues a) ^ 2 =
      (1 - hW.1.eigenvalues a) / (1 + hW.1.eigenvalues a) := by
    dsimp only [edPhiS]
    rw [min_eq_right hbd.2, max_eq_right (by linarith [hW.2.2.2.1]),
      Real.sq_sqrt (div_nonneg (by linarith [hbd.2]) hpos.le)]
  have hcoeff : ((1 + hW.1.eigenvalues a) / 2) ^ 2 +
      (edPhiS ρ (hW.1.eigenvalues a) * ((1 + hW.1.eigenvalues a) / 2)) ^ 2 =
      (1 + hW.1.eigenvalues a) / 2 := by
    rw [mul_pow, hφ]; field_simp [hpos.ne']; ring
  rw [← add_mul, hcoeff]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [hbd.2])

/-- One-step deterministic primal-dual Lyapunov contraction for Exact Diffusion (`M = I`). -/
private lemma ed_one_step_contraction {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (_hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ 1 / (2 * ((L : ℝ) + μ)))
    {qStar : V → H}
    (hqStar_sum : ∑ i : V, qStar i = 0)
    (hqStar_eq : mixVec (spectralMatrix W hW.1 (edPhiS ρ)) qStar = fun i ↦ -(α • F i xStar))
    (xk x1 qk q1 : V → H) (hqk_sum : ∑ i : V, qk i = 0)
    (hupd_x : ∀ i, (x1 i - xk i) + mixVec (spectralMatrix W hW.1 (edPhiS ρ)) q1 i +
      α • F i (xk i) = 0)
    (hupd_q : ∀ i, q1 i - qk i = mixVec (spectralMatrix W hW.1 (edPhiS ρ)) x1 i) :
    let sMin := (1 - ρ) / (1 + ρ)
    let cX := 2 * α * μ * (L : ℝ) / ((L : ℝ) + μ)
    let cQ := sMin / 4
    let r := min cX (cQ / (1 + cQ))
    (∑ i : V, ‖x1 i - xStar‖ ^ 2) + (1 + cQ) * ∑ i : V, ‖q1 i - qStar i‖ ^ 2 ≤
      (1 - r) * ((∑ i : V, ‖xk i - xStar‖ ^ 2) + (1 + cQ) * ∑ i : V, ‖qk i - qStar i‖ ^ 2) := by
  intro sMin cX cQ r
  let S := spectralMatrix W hW.1 (edPhiS ρ)
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hLp_pos : 0 < (L : ℝ) + μ := by linarith
  have hsMin_pos : 0 < sMin := div_pos (by linarith [hW.2.2.2.1]) (by linarith [hW.2.2.1])
  have hcQ_pos : 0 < cQ := by dsimp [cQ]; positivity
  have hS_sym : ∀ u v : V → H, ∑ i : V, ⟪u i, mixVec S v i⟫_ℝ = ∑ i : V, ⟪v i, mixVec S u i⟫_ℝ :=
    fun u v ↦ by
      rw [sum_inner_mixVec_spectralMatrix, sum_inner_mixVec_spectralMatrix]
      exact sum_congr rfl fun _ _ ↦ congrArg (edPhiS ρ _ * ·) (real_inner_comm _ _)
  let dxk : V → H := fun i ↦ xk i - xStar
  let dx1 : V → H := fun i ↦ x1 i - xStar
  let dqk : V → H := fun i ↦ qk i - qStar i
  let dq1 : V → H := fun i ↦ q1 i - qStar i
  let dF : V → H := fun i ↦ F i (xk i) - F i xStar
  have heq_x : ∀ i : V, (dx1 i - dxk i) + mixVec S dq1 i + α • dF i = 0 := fun i ↦ by
    have hSq : mixVec S dq1 i = mixVec S q1 i - mixVec S qStar i := by
      change mixVec S (q1 - qStar) i = _; rw [mixVec_sub, Pi.sub_apply]
    rw [hSq, congrFun hqStar_eq i]; dsimp only [dx1, dxk, dF]; rw [smul_sub]
    rw [show (x1 i - xStar - (xk i - xStar)) + (mixVec S q1 i - -(α • F i xStar)) +
        (α • F i (xk i) - α • F i xStar) =
        (x1 i - xk i) + mixVec S q1 i + α • F i (xk i) by abel, hupd_x i]
  have heq_q : ∀ i : V, dq1 i - dqk i = mixVec S dx1 i := fun i ↦ by
    have h1 : mixVec S dx1 i = mixVec S x1 i := by
      change mixVec S (x1 - fun _ ↦ xStar) i = _
      rw [mixVec_sub, Pi.sub_apply, ed_S_const_zero hW xStar, Pi.zero_apply, sub_zero]
    rw [h1, ← hupd_q i]; dsimp only [dq1, dqk]; abel
  have hq1_sum : ∑ i : V, q1 i = 0 := by
    have : ∑ i : V, (q1 i - qk i) = 0 := by simp_rw [hupd_q]; exact ed_S_sum0 hW x1
    rw [sum_sub_distrib, hqk_sum, sub_zero] at this; exact this
  have hinner0 : (∑ i : V, ⟪dx1 i, dx1 i - dxk i⟫_ℝ) +
      (∑ i : V, ⟪dq1 i, dq1 i - dqk i⟫_ℝ) + α * ∑ i : V, ⟪dF i, dx1 i⟫_ℝ = 0 := by
    have h0 : ∑ i : V, ⟪dx1 i, (dx1 i - dxk i) + mixVec S dq1 i + α • dF i⟫_ℝ = 0 :=
      sum_eq_zero fun i _ ↦ by rw [heq_x i, inner_zero_right]
    simp only [inner_add_right, inner_smul_right, sum_add_distrib, ← mul_sum] at h0
    have hc : ∑ i : V, ⟪dx1 i, mixVec S dq1 i⟫_ℝ = ∑ i : V, ⟪dq1 i, dq1 i - dqk i⟫_ℝ := by
      simp_rw [heq_q]; exact hS_sym dx1 dq1
    have hf_c : ∑ i : V, ⟪dx1 i, dF i⟫_ℝ = ∑ i : V, ⟪dF i, dx1 i⟫_ℝ :=
      sum_congr rfl fun _ _ ↦ (real_inner_comm _ _).symm
    rw [hc, hf_c] at h0; exact h0
  have hdx_id : 2 * ∑ i : V, ⟪dx1 i, dx1 i - dxk i⟫_ℝ =
      (∑ i : V, ‖dx1 i‖ ^ 2) - (∑ i : V, ‖dxk i‖ ^ 2) + ∑ i : V, ‖dx1 i - dxk i‖ ^ 2 := by
    have h1 : ∀ i, 2 * ⟪dx1 i, dx1 i - dxk i⟫_ℝ =
        ‖dx1 i‖ ^ 2 - ‖dxk i‖ ^ 2 + ‖dx1 i - dxk i‖ ^ 2 := fun i ↦ by
      have h := norm_sub_sq_real (dx1 i) (dxk i)
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith only [h]
    rw [mul_sum]; simp_rw [h1, sum_add_distrib, sum_sub_distrib]
  have hdq_id : 2 * ∑ i : V, ⟪dq1 i, dq1 i - dqk i⟫_ℝ =
      (∑ i : V, ‖dq1 i‖ ^ 2) - (∑ i : V, ‖dqk i‖ ^ 2) + ∑ i : V, ‖dq1 i - dqk i‖ ^ 2 := by
    have h1 : ∀ i, 2 * ⟪dq1 i, dq1 i - dqk i⟫_ℝ =
        ‖dq1 i‖ ^ 2 - ‖dqk i‖ ^ 2 + ‖dq1 i - dqk i‖ ^ 2 := fun i ↦ by
      have h := norm_sub_sq_real (dq1 i) (dqk i)
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith only [h]
    rw [mul_sum]; simp_rw [h1, sum_add_distrib, sum_sub_distrib]
  have hsec_sum : μ * (L : ℝ) * ∑ i : V, ‖dxk i‖ ^ 2 + ∑ i : V, ‖dF i‖ ^ 2 ≤
      ((L : ℝ) + μ) * ∑ i : V, ⟪dF i, dxk i⟫_ℝ := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ strongSmooth_sector_bound (hf i) (hF i) (hL i) hμ hμL (xk i) xStar
  have hsec_scaled : cX * ∑ i : V, ‖dxk i‖ ^ 2 + (2 * α / ((L : ℝ) + μ)) * ∑ i : V, ‖dF i‖ ^ 2 ≤
      2 * α * ∑ i : V, ⟪dF i, dxk i⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left hsec_sum (show 0 ≤ 2 * α / ((L : ℝ) + μ) by positivity)
    have hrew : (2 * α / ((L : ℝ) + μ)) * (((L : ℝ) + μ) * ∑ i : V, ⟪dF i, dxk i⟫_ℝ) =
        2 * α * ∑ i : V, ⟪dF i, dxk i⟫_ℝ := by field_simp [hLp_pos.ne']
    have hl : (2 * α / ((L : ℝ) + μ)) * (μ * (L : ℝ) * ∑ i : V, ‖dxk i‖ ^ 2 +
        ∑ i : V, ‖dF i‖ ^ 2) =
        cX * ∑ i : V, ‖dxk i‖ ^ 2 + (2 * α / ((L : ℝ) + μ)) * ∑ i : V, ‖dF i‖ ^ 2 := by
      dsimp only [cX]; ring
    linarith only [hm, hrew, hl]
  have hsplit_F : ∑ i : V, ⟪dF i, dx1 i⟫_ℝ =
      ∑ i : V, ⟪dF i, dxk i⟫_ℝ + ∑ i : V, ⟪dF i, dx1 i - dxk i⟫_ℝ := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by rw [← inner_add_right]; congr 1; abel
  have hy_F : -(2 * α * ∑ i : V, ⟪dF i, dx1 i - dxk i⟫_ℝ) ≤
      (1 / 2 : ℝ) * ∑ i : V, ‖dx1 i - dxk i‖ ^ 2 + 2 * α ^ 2 * ∑ i : V, ‖dF i‖ ^ 2 := by
    have hpt : ∀ i, -(2 * α * ⟪dF i, dx1 i - dxk i⟫_ℝ) ≤
        (1 / 2 : ℝ) * ‖dx1 i - dxk i‖ ^ 2 + 2 * α ^ 2 * ‖dF i‖ ^ 2 := fun i ↦ by
      have hcs : -⟪dF i, dx1 i - dxk i⟫_ℝ ≤ ‖dF i‖ * ‖dx1 i - dxk i‖ := by
        simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-dF i) (dx1 i - dxk i)
      have hsq := sq_nonneg (‖dx1 i - dxk i‖ / Real.sqrt 2 - Real.sqrt 2 * α * ‖dF i‖)
      have hrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      rw [sub_sq, div_pow, mul_pow, mul_pow, Real.sq_sqrt two_pos.le] at hsq
      have hcross : 2 * (‖dx1 i - dxk i‖ / Real.sqrt 2) * (Real.sqrt 2 * α * ‖dF i‖) =
          2 * α * (‖dF i‖ * ‖dx1 i - dxk i‖) := by
        have hnz : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hnz]
      have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * α by positivity)
      linarith only [hsq, hcross, hmul]
    have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ hpt i
    simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum] at hs; linarith only [hs]
  have h2a2 : 2 * α ^ 2 ≤ 2 * α / ((L : ℝ) + μ) := by
    have h1 : 2 * α ≤ 1 / ((L : ℝ) + μ) := by
      have hm := mul_le_mul_of_nonneg_left hα_ub two_pos.le
      have hrew : 2 * (1 / (2 * ((L : ℝ) + μ))) = 1 / ((L : ℝ) + μ) := by field_simp [hLp_pos.ne']
      linarith only [hm, hrew]
    have hm := mul_le_mul_of_nonneg_right h1 hα_pos.le
    have hle2 : α / ((L : ℝ) + μ) ≤ 2 * α / ((L : ℝ) + μ) :=
      div_le_div_of_nonneg_right (by linarith [hα_pos]) hLp_pos.le
    linarith only [hm, hle2, show 1 / ((L : ℝ) + μ) * α = α / ((L : ℝ) + μ) by ring,
      show 2 * α * α = 2 * α ^ 2 by ring]
  have hdq_lb : sMin * ∑ i : V, ‖dq1 i‖ ^ 2 ≤ ∑ i : V, ‖mixVec S dq1 i‖ ^ 2 :=
    ed_S_lb hW dq1 (by simp only [dq1, sum_sub_distrib, hq1_sum, hqStar_sum, sub_self])
  have hSdq_le : ∑ i : V, ‖mixVec S dq1 i‖ ^ 2 ≤
      2 * ∑ i : V, ‖dx1 i - dxk i‖ ^ 2 + 2 * α ^ 2 * ∑ i : V, ‖dF i‖ ^ 2 := by
    have hpt : ∀ i, ‖mixVec S dq1 i‖ ^ 2 ≤
        2 * ‖dx1 i - dxk i‖ ^ 2 + 2 * α ^ 2 * ‖dF i‖ ^ 2 := fun i ↦ by
      have heq : mixVec S dq1 i = -(dx1 i - dxk i) - α • dF i := by
        have hi := heq_x i; rw [← sub_eq_zero] at hi ⊢; rw [← hi]; abel
      have hy := young_sub_sq (-(dx1 i - dxk i)) (α • dF i) one_pos
      rw [← heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow,
        inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy
      linarith only [hy, show 2 * (α ^ 2 * ‖dF i‖ ^ 2) = 2 * α ^ 2 * ‖dF i‖ ^ 2 by ring]
    have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ hpt i
    simp only [sum_add_distrib, ← mul_sum] at hs; exact hs
  have htight : (∑ i : V, ‖dx1 i‖ ^ 2) + (1 + cQ) * ∑ i : V, ‖dq1 i‖ ^ 2 +
      cX * ∑ i : V, ‖dxk i‖ ^ 2 ≤
      (∑ i : V, ‖dxk i‖ ^ 2) + ∑ i : V, ‖dqk i‖ ^ 2 := by
    have hq_sc := mul_le_mul_of_nonneg_left (hdq_lb.trans hSdq_le)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have hnn_dF := sum_nonneg (s := univ) fun i _ ↦ sq_nonneg ‖dF i‖
    have hF_sum : (5 / 2 : ℝ) * α ^ 2 ≤ 2 * α / ((L : ℝ) + μ) := by
      have hm := mul_le_mul_of_nonneg_right hα_ub (show 0 ≤ (5 / 2 : ℝ) * α by positivity)
      have h1 : (5 / 2 : ℝ) * α ^ 2 ≤ (5 / 4 : ℝ) * α / ((L : ℝ) + μ) := by
        linarith only [hm, show (5 / 2 : ℝ) * α * α = (5 / 2 : ℝ) * α ^ 2 by ring,
          show 1 / (2 * ((L : ℝ) + μ)) * ((5 / 2 : ℝ) * α) =
            (5 / 4 : ℝ) * α / ((L : ℝ) + μ) by field_simp [hLp_pos.ne']; ring]
      exact h1.trans (div_le_div_of_nonneg_right (by linarith [hα_pos]) hLp_pos.le)
    have hF_bd := mul_le_mul_of_nonneg_right hF_sum hnn_dF
    have hrew : (1 / 4 : ℝ) * (sMin * ∑ i : V, ‖dq1 i‖ ^ 2) = cQ * ∑ i : V, ‖dq1 i‖ ^ 2 := by
      dsimp only [cQ]; ring
    have hrew2 : (1 / 4 : ℝ) * (2 * ∑ i : V, ‖dx1 i - dxk i‖ ^ 2 +
        2 * α ^ 2 * ∑ i : V, ‖dF i‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ i : V, ‖dx1 i - dxk i‖ ^ 2 + (1 / 2 : ℝ) * α ^ 2 * ∑ i : V, ‖dF i‖ ^ 2 := by
      ring
    have hsplit_2 : 2 * α * ∑ i : V, ⟪dF i, dx1 i⟫_ℝ =
        2 * α * ∑ i : V, ⟪dF i, dxk i⟫_ℝ + 2 * α * ∑ i : V, ⟪dF i, dx1 i - dxk i⟫_ℝ := by
      rw [hsplit_F]; ring
    linarith only [hinner0, hdx_id, hdq_id, hsec_scaled, hsplit_2, hy_F, hq_sc, hrew, hrew2, hF_bd,
      sum_nonneg (s := univ) fun i _ ↦ sq_nonneg ‖dq1 i - dqk i‖]
  have hr_x : r ≤ cX := min_le_left _ _
  have hr_q : r ≤ cQ / (1 + cQ) := min_le_right _ _
  have h1 : (1 - cX) * ∑ i : V, ‖dxk i‖ ^ 2 ≤ (1 - r) * ∑ i : V, ‖dxk i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hrew_q : (1 : ℝ) ≤ (1 - r) * (1 + cQ) := by
    have h1' : r * (1 + cQ) ≤ cQ := (le_div_iff₀ (by linarith)).mp hr_q
    linarith only [h1']
  have hq_drop := mul_le_mul_of_nonneg_right hrew_q (sum_nonneg (s := univ) fun i _ ↦
    sq_nonneg ‖dqk i‖)
  linarith only [htight, h1, hq_drop]

/-- **Stochastic Exact Diffusion expected linear-to-neighborhood convergence (`21.11`,
[yuan2019]).**
For an actual Stochastic Exact Diffusion trajectory `IsStochasticExactDiffusion W α F x ξ` on a
filtered probability space `(Ω, ℙ, ℱ)` over an arbitrary real Hilbert space `H`, assuming
`HasSpectralMixingGap W ρ`, `μ`-strongly convex `L`-smooth local objectives, conditionally
unbiased oracle noise
`IsCenteredOracleNoise ℙ ℱ (fun k ω ↦ x k ω i) (fun k ω ↦ innerSL ℝ (ξ k i ω))`,
`L²` integrability, and bounded per-worker second moments `∫ ‖ξ k i ω‖² ∂ℙ ≤ σ²`, any constant
stepsize `0 < α ≤ 1 / (2 (L + μ))` yields linear contraction `(1 - r)^k` of the expected
primal-dual Lyapunov potential `E[‖x_k - x*‖² + (1 + cQ) ‖q_k - q*‖²]` to an explicit
zero-heterogeneity-bias neighborhood `(1 + cQ) α² |V| σ² / r`.

This formalization differs from [yuan2019] by working on an arbitrary real Hilbert space `H` and
filtered probability space `(Ω, ℙ, ℱ)` using the exact spectral energy identity
`‖W̃ ξ‖² + ‖S W̃ ξ‖² ≤ ‖ξ‖²` and the one-step primal-dual contraction. -/
@[main_result,
  cite yuan2019 "Stochastic Exact Diffusion expected linear-to-neighborhood convergence"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Linear (1 − r)ᵏ to (1 + cQ)α²|V|σ²/r neighborhood with zero bias")]
theorem stochastic_exact_diffusion_expected_convergence
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {σ : ℝ} {x : ℕ → Ω → V → H} {ξ : ℕ → V → Ω → H}
    (hnoise : ∀ i, IsCenteredOracleNoise ℙ ℱ (fun k ω ↦ x k ω i)
      (fun k ω ↦ innerSL ℝ (ξ k i ω)))
    (hξ_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (ξ k i))
    (hx_L2 : ∀ k i, MemLp (fun ω ↦ x k ω i) 2 ℙ)
    (hξ_L2 : ∀ k i, MemLp (ξ k i) 2 ℙ)
    (hvar : ∀ k i, ∫ ω, ‖ξ k i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ 1 / (2 * ((L : ℝ) + μ)))
    (hsed : IsStochasticExactDiffusion W α F x ξ) (k : ℕ) :
    let sMin := (1 - ρ) / (1 + ρ)
    let cX := 2 * α * μ * (L : ℝ) / ((L : ℝ) + μ)
    let cQ := sMin / 4
    let r := min cX (cQ / (1 + cQ))
    let S := spectralMatrix W hW.1 (edPhiS ρ)
    let q (m : ℕ) (ω : Ω) : V → H := Nat.rec 0 (fun j prev ↦ prev + mixVec S (x (j + 1) ω)) m
    ∃ qStar : V → H, (∑ i : V, qStar i = 0) ∧
      (∫ ω, (∑ i : V, ‖x k ω i - xStar‖ ^ 2) +
          (1 + cQ) * (∑ i : V, ‖q k ω i - qStar i‖ ^ 2) ∂ℙ) ≤
        (1 - r) ^ k *
          (∫ ω, (∑ i : V, ‖x 0 ω i - xStar‖ ^ 2) + (1 + cQ) * (∑ i : V, ‖qStar i‖ ^ 2) ∂ℙ) +
          (1 + cQ) * α ^ 2 * (Fintype.card V : ℝ) * σ ^ 2 / r := by
  intro sMin cX cQ r S q
  obtain ⟨hx1, hx2⟩ := hsed
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hsMin_pos : 0 < sMin := div_pos (by linarith [hW.2.2.2.1]) (by linarith [hW.2.2.1])
  have hcQ_pos : 0 < cQ := by dsimp [cQ]; positivity
  have hcX_pos : 0 < cX := by dsimp [cX]; positivity
  have hr_pos : 0 < r := lt_min hcX_pos (div_pos hcQ_pos (by linarith))
  have hr_le1 : r ≤ 1 := (min_le_right _ _).trans ((div_le_one (by linarith)).mpr (by linarith))
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hS_nz : ∀ t, |t| ≤ ρ → edPhiS ρ t ≠ 0 := fun t ht h0 ↦ by
    have habs := abs_le.mp ht
    have hsq : edPhiS ρ t ^ 2 = (1 - t) / (1 + t) := by
      dsimp only [edPhiS]
      rw [min_eq_right (habs.2.trans hW.2.2.2.1.le), max_eq_right (by linarith [habs.1]),
        Real.sq_sqrt (div_nonneg (by linarith [habs.2, hW.2.2.2.1])
          (by linarith [habs.1, hW.2.2.2.1]))]
    have hpos : 0 < (1 - t) / (1 + t) :=
      div_pos (by linarith [habs.2, hW.2.2.2.1]) (by linarith [habs.1, hW.2.2.2.1])
    rw [h0, zero_pow two_ne_zero] at hsq; linarith
  have hFStar_sum : ∑ i : V, F i xStar = 0 := by
    have h := congrArg (fun z : H ↦ (Fintype.card V : ℝ) • z) hxStar
    simp only [FAvg, avgVec, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, smul_zero] at h
    exact h
  obtain ⟨qStar, hqStar_sum, hqStar_eq⟩ :=
    spectralMatrix_solve_zero_sum hW hS_nz (fun i ↦ -(α • F i xStar))
      (by simp only [sum_neg_distrib, ← smul_sum, hFStar_sum, smul_zero, neg_zero])
  refine ⟨qStar, hqStar_sum, ?_⟩
  let Vfun (m : ℕ) (ω : Ω) : ℝ :=
    (∑ i : V, ‖x m ω i - xStar‖ ^ 2) + (1 + cQ) * (∑ i : V, ‖q m ω i - qStar i‖ ^ 2)
  have hq_L2 : ∀ m i, MemLp (fun ω ↦ q m ω i) 2 ℙ := fun m ↦ by
    induction m with
    | zero => intro _; exact memLp_const 0
    | succ m ih =>
      intro i
      change MemLp (fun ω ↦ q m ω i + ∑ j : V, S i j • x (m + 1) ω j) 2 ℙ
      exact (ih i).add (memLp_finsetSum univ fun j _ ↦ (hx_L2 (m + 1) j).const_smul (S i j))
  have hq_meas : ∀ m i, StronglyMeasurable[ℱ m] (fun ω ↦ q m ω i) := fun m ↦ by
    induction m with
    | zero => intro _; exact stronglyMeasurable_const
    | succ m ih =>
      intro i
      change StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ q m ω i + ∑ j : V, S i j • x (m + 1) ω j)
      exact ((ih i).mono (ℱ.mono (Nat.le_succ m))).add
        (Finset.stronglyMeasurable_fun_sum univ fun j _ ↦
          ((hnoise j).query_adapted (m + 1)).const_smul (S i j))
  have hF_L2 : ∀ m i, MemLp (fun ω ↦ F i (x m ω i)) 2 ℙ := fun m i ↦ by
    have hm : AEStronglyMeasurable (fun ω ↦ F i (x m ω i)) ℙ :=
      (hL i).continuous.comp_aestronglyMeasurable (hx_L2 m i).aestronglyMeasurable
    exact (((hx_L2 m i).sub (memLp_const xStar)).norm.const_mul (L : ℝ) |>.add
      (memLp_const ‖F i xStar‖)).mono hm (ae_of_all ℙ fun ω ↦ by
        change ‖F i (x m ω i)‖ ≤ ‖(L : ℝ) * ‖x m ω i - xStar‖ + ‖F i xStar‖‖
        rw [Real.norm_of_nonneg (by positivity)]
        have hl := (hL i).dist_le_mul (x m ω i) xStar
        rw [dist_eq_norm, dist_eq_norm] at hl
        have ht := norm_add_le (F i (x m ω i) - F i xStar) (F i xStar)
        rw [sub_add_cancel] at ht; linarith)
  have hV_int : ∀ m, Integrable (Vfun m) ℙ := fun m ↦
    (integrable_finsetSum _ fun i _ ↦ ((hx_L2 m i).sub (memLp_const xStar)).norm.integrable_sq).add
      ((integrable_finsetSum _ fun i _ ↦
        ((hq_L2 m i).sub (memLp_const (qStar i))).norm.integrable_sq).const_mul _)
  have hq_sum : ∀ m ω, ∑ i : V, q m ω i = 0 := fun m ω ↦ by
    induction m with
    | zero => simp [q]
    | succ m ih =>
      change ∑ i : V, (q m ω i + mixVec S (x (m + 1) ω) i) = 0
      rw [sum_add_distrib, ih, zero_add]; exact ed_S_sum0 hW (x (m + 1) ω)
  have hupd_full : ∀ m ω i, (x (m + 1) ω i - x m ω i) + mixVec S (q (m + 1) ω) i +
      α • (F i (x m ω i) + ξ m i ω) = 0 := fun m ω i ↦
    congrFun (ed_primalDual_eq hW α (fun j a ↦ F a (x j ω a) + ξ j a ω)
      (fun j ↦ x j ω) (fun j ↦ q j ω) rfl (fun _ ↦ rfl)
      (funext fun a ↦ hx1 ω a) (fun j ↦ funext fun a ↦ hx2 j ω a) m) i
  let b : ℝ := (1 + cQ) * α ^ 2 * (Fintype.card V : ℝ) * σ ^ 2
  have hstep : ∀ m, ∫ ω, Vfun (m + 1) ω ∂ℙ ≤ (1 - r) * (∫ ω, Vfun m ω ∂ℙ) + b := fun m ↦ by
    let xdet (ω : Ω) (i : V) : H := x (m + 1) ω i + α • mixVec (wTilde W) (fun j ↦ ξ m j ω) i
    let qdet (ω : Ω) (i : V) : H := q m ω i + mixVec S (xdet ω) i
    have hdet_upd : ∀ ω i, (xdet ω i - x m ω i) + mixVec S (qdet ω) i + α • F i (x m ω i) = 0 :=
      fun ω i ↦ by
        have hfull := hupd_full m ω i
        have hq_eq : qdet ω = q (m + 1) ω + α • mixVec S (mixVec (wTilde W) (fun j ↦ ξ m j ω)) := by
          ext a
          have h1 : xdet ω = x (m + 1) ω + α • mixVec (wTilde W) (fun j ↦ ξ m j ω) := rfl
          have hq_succ : q (m + 1) ω = q m ω + mixVec S (x (m + 1) ω) := rfl
          dsimp only [qdet]
          rw [h1, hq_succ, mixVec_add, Pi.add_apply, ed_mixVec_smul, Pi.smul_apply, Pi.add_apply]
          exact (add_assoc _ _ _).symm
        rw [hq_eq, mixVec_add, Pi.add_apply, ed_mixVec_smul, Pi.smul_apply]
        have hinv : mixVec (wTilde W) (fun j ↦ ξ m j ω) i +
            mixVec S (mixVec S (mixVec (wTilde W) (fun j ↦ ξ m j ω))) i = ξ m i ω := by
          have hc : mixVec S (mixVec S (mixVec (wTilde W) (fun j ↦ ξ m j ω))) =
              mixVec (wTilde W) (mixVec S (mixVec S (fun j ↦ ξ m j ω))) := by
            dsimp only [S]
            rw [ed_wt_spec hW, mixVec_spectralMatrix_mul, mixVec_spectralMatrix_mul,
              mixVec_spectralMatrix_mul, mixVec_spectralMatrix_mul]
            exact congrArg (fun φ ↦ mixVec (spectralMatrix W hW.1 φ) (fun j ↦ ξ m j ω))
              (funext fun t ↦ by ring)
          have hsum := congrFun (ed_wt_mul_id hW (fun j ↦ ξ m j ω)) i
          rw [mixVec_add, Pi.add_apply] at hsum
          rw [hc]; exact hsum
        dsimp only [xdet]; rw [smul_add, ← add_assoc] at hfull
        rw [show x (m + 1) ω i + α • mixVec (wTilde W) (fun j ↦ ξ m j ω) i - x m ω i +
            (mixVec S (q (m + 1) ω) i + α • mixVec S (mixVec S (mixVec (wTilde W)
              (fun j ↦ ξ m j ω))) i) + α • F i (x m ω i) =
            (x (m + 1) ω i - x m ω i + mixVec S (q (m + 1) ω) i + α • F i (x m ω i)) +
            α • (mixVec (wTilde W) (fun j ↦ ξ m j ω) i +
              mixVec S (mixVec S (mixVec (wTilde W) (fun j ↦ ξ m j ω))) i) by module,
          hinv, hfull]
    have hxdet_eq : ∀ ω i, xdet ω i = -mixVec S (qdet ω) i + x m ω i - α • F i (x m ω i) :=
      fun ω i ↦ by have h := hdet_upd ω i; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
    have hxdet_meas : ∀ i, StronglyMeasurable[ℱ m] (fun ω ↦ xdet ω i) := fun i ↦ by
      have halt : ∀ ω, xdet ω i = match m with
          | 0 => mixVec (wTilde W) (fun j ↦ x 0 ω j - α • F j (x 0 ω j)) i
          | k + 1 => mixVec (wTilde W) (fun j ↦ 2 • x (k + 1) ω j - x k ω j -
              α • (F j (x (k + 1) ω j) - F j (x k ω j) - ξ k j ω)) i := fun ω ↦ by
        cases m with
        | zero =>
          dsimp only [xdet]
          rw [hx1 ω i, ← Pi.smul_apply, ← ed_mixVec_smul, ← Pi.add_apply, ← mixVec_add]
          congr 1; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_add]; abel
        | succ k =>
          dsimp only [xdet]
          rw [hx2 k ω i, ← Pi.smul_apply, ← ed_mixVec_smul, ← Pi.add_apply, ← mixVec_add]
          congr 1; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_sub, smul_add]; abel
      simp_rw [halt]
      cases m with
      | zero =>
        exact Finset.stronglyMeasurable_fun_sum univ fun j _ ↦
          (((hnoise j).query_adapted 0).sub
            (((hL j).continuous.comp_stronglyMeasurable
              ((hnoise j).query_adapted 0)).const_smul α)).const_smul (wTilde W i j)
      | succ k =>
        exact Finset.stronglyMeasurable_fun_sum univ fun j _ ↦
          StronglyMeasurable.const_smul
            ((((((hnoise j).query_adapted (k + 1)).const_smul (2 : ℕ)).sub
                (((hnoise j).query_adapted k).mono (ℱ.mono (Nat.le_succ k)))).sub
              (StronglyMeasurable.const_smul
                ((((hL j).continuous.comp_stronglyMeasurable ((hnoise j).query_adapted (k + 1))).sub
                  ((hL j).continuous.comp_stronglyMeasurable
                    (((hnoise j).query_adapted k).mono (ℱ.mono (Nat.le_succ k))))).sub
                  (hξ_meas k j)) α)))
            (wTilde W i j)
    have hqdet_meas : ∀ i, StronglyMeasurable[ℱ m] (fun ω ↦ qdet ω i) := fun i ↦
      (hq_meas m i).add
        (Finset.stronglyMeasurable_fun_sum univ fun j _ ↦ (hxdet_meas j).const_smul (S i j))
    have hxdet_L2 : ∀ i, MemLp (fun ω ↦ xdet ω i) 2 ℙ := fun i ↦
      (hx_L2 (m + 1) i).add ((memLp_finsetSum univ fun j _ ↦
        (hξ_L2 m j).const_smul (wTilde W i j)).const_smul α)
    have hqdet_L2 : ∀ i, MemLp (fun ω ↦ qdet ω i) 2 ℙ := fun i ↦
      (hq_L2 m i).add (memLp_finsetSum univ fun j _ ↦ (hxdet_L2 j).const_smul (S i j))
    let Vdet (ω : Ω) : ℝ :=
      (∑ i : V, ‖xdet ω i - xStar‖ ^ 2) + (1 + cQ) * ∑ i : V, ‖qdet ω i - qStar i‖ ^ 2
    let uξ (ω : Ω) (i : V) : H := mixVec (wTilde W) (fun j ↦ ξ m j ω) i
    let vξ (ω : Ω) (i : V) : H := mixVec S (uξ ω) i
    let cross (ω : Ω) : ℝ :=
      (∑ i : V, ⟪uξ ω i, xdet ω i - xStar⟫_ℝ) +
        (1 + cQ) * ∑ i : V, ⟪vξ ω i, qdet ω i - qStar i⟫_ℝ
    let noiseSq (ω : Ω) : ℝ :=
      (∑ i : V, ‖uξ ω i‖ ^ 2) + (1 + cQ) * ∑ i : V, ‖vξ ω i‖ ^ 2
    have hV_exp : ∀ ω, Vfun (m + 1) ω = Vdet ω - 2 * α * cross ω + α ^ 2 * noiseSq ω := fun ω ↦ by
      have hx_eq : ∀ i, x (m + 1) ω i - xStar = (xdet ω i - xStar) - α • uξ ω i := fun i ↦ by
        dsimp only [xdet, uξ]; abel
      have hq_eq : ∀ i, q (m + 1) ω i - qStar i = (qdet ω i - qStar i) - α • vξ ω i := fun i ↦ by
        have hx_raw : x (m + 1) ω = xdet ω - α • uξ ω := by
          ext j; dsimp only [xdet, uξ]; simp only [Pi.sub_apply, Pi.smul_apply,
            add_sub_cancel_right]
        have hrew : mixVec S (x (m + 1) ω) i = mixVec S (xdet ω) i - α • vξ ω i := by
          rw [hx_raw, mixVec_sub, Pi.sub_apply, ed_mixVec_smul, Pi.smul_apply]
        change q m ω i + mixVec S (x (m + 1) ω) i - qStar i = _
        rw [hrew]; dsimp only [qdet]; abel
      have hnx : ∑ i : V, ‖x (m + 1) ω i - xStar‖ ^ 2 =
          ∑ i : V, ‖xdet ω i - xStar‖ ^ 2 - 2 * α * ∑ i : V, ⟪uξ ω i, xdet ω i - xStar⟫_ℝ +
            α ^ 2 * ∑ i : V, ‖uξ ω i‖ ^ 2 := by
        have h1 : ∀ i, ‖x (m + 1) ω i - xStar‖ ^ 2 =
            ‖xdet ω i - xStar‖ ^ 2 - 2 * α * ⟪uξ ω i, xdet ω i - xStar⟫_ℝ +
              α ^ 2 * ‖uξ ω i‖ ^ 2 := fun i ↦ by
          rw [hx_eq i, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow,
            real_inner_smul_right, real_inner_comm (xdet ω i - xStar)]; ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      have hnq : ∑ i : V, ‖q (m + 1) ω i - qStar i‖ ^ 2 =
          ∑ i : V, ‖qdet ω i - qStar i‖ ^ 2 - 2 * α * ∑ i : V, ⟪vξ ω i, qdet ω i - qStar i⟫_ℝ +
            α ^ 2 * ∑ i : V, ‖vξ ω i‖ ^ 2 := by
        have h1 : ∀ i, ‖q (m + 1) ω i - qStar i‖ ^ 2 =
            ‖qdet ω i - qStar i‖ ^ 2 - 2 * α * ⟪vξ ω i, qdet ω i - qStar i⟫_ℝ +
              α ^ 2 * ‖vξ ω i‖ ^ 2 := fun i ↦ by
          rw [hq_eq i, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow,
            real_inner_smul_right, real_inner_comm (qdet ω i - qStar i)]; ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      dsimp only [Vfun, Vdet, cross, noiseSq]; rw [hnx, hnq]; ring
    have hVdet_le : ∀ ω, Vdet ω ≤ (1 - r) * Vfun m ω := fun ω ↦
      ed_one_step_contraction hW hf hF hL hμ hμL hxStar hα_pos hα_ub hqStar_sum hqStar_eq
        (x m ω) (xdet ω) (q m ω) (qdet ω) (hq_sum m ω) (hdet_upd ω) (fun i ↦ by
          dsimp only [qdet]; abel)
    have hnoise_le : ∀ ω, noiseSq ω ≤ (1 + cQ) * ∑ j : V, ‖ξ m j ω‖ ^ 2 := fun ω ↦ by
      have he := ed_noise_energy_le hW (fun j ↦ ξ m j ω)
      have hnn : 0 ≤ ∑ i : V, ‖uξ ω i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + cQ by positivity)
      dsimp only [noiseSq, uξ, vξ] at hm ⊢; linarith only [hm, mul_nonneg hcQ_pos.le hnn]
    have hcross_0 : ∫ ω, cross ω ∂ℙ = 0 := by
      have hpair_0 : ∀ (g : Ω → H), StronglyMeasurable[ℱ m] g → MemLp g 2 ℙ →
          ∀ j : V, ∫ ω, ⟪ξ m j ω, g ω⟫_ℝ ∂ℙ = 0 := fun g hg_m hg_L2 j ↦ by
        have hint : Integrable (fun ω ↦ ⟪ξ m j ω, g ω⟫_ℝ) ℙ :=
          ((hξ_L2 m j).norm.integrable_mul hg_L2.norm).mono'
            ((hξ_L2 m j).aestronglyMeasurable.inner hg_L2.aestronglyMeasurable)
            (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
        exact integral_apply_eq_zero (ℱ.le m) hg_m hint ((hnoise j).integrable m)
          ((hnoise j).condExp_eq_zero m)
      have hint_in : ∀ (a : V → ℝ) (g : Ω → H), MemLp g 2 ℙ →
          ∀ j : V, Integrable (fun ω ↦ a j * ⟪ξ m j ω, g ω⟫_ℝ) ℙ := fun a g hg j ↦
        (((hξ_L2 m j).norm.integrable_mul hg.norm).mono'
          ((hξ_L2 m j).aestronglyMeasurable.inner hg.aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).const_mul _
      have hsw_eq : ∀ ω i, vξ ω i = mixVec (S * wTilde W) (fun j ↦ ξ m j ω) i := fun ω i ↦ by
        dsimp only [vξ, uξ]
        simp only [mixVec, Matrix.mul_apply, smul_sum, sum_smul, smul_smul]
        exact sum_comm
      have hc1 : ∫ ω, ∑ i : V, ⟪uξ ω i, xdet ω i - xStar⟫_ℝ ∂ℙ = 0 := by
        have hexp : ∀ ω, ∑ i : V, ⟪uξ ω i, xdet ω i - xStar⟫_ℝ =
            ∑ i : V, ∑ j : V, wTilde W i j * ⟪ξ m j ω, xdet ω i - xStar⟫_ℝ := fun ω ↦
          sum_congr rfl fun i _ ↦ by simp only [uξ, mixVec, sum_inner, real_inner_smul_left]
        simp_rw [hexp]
        have hi_j : ∀ i j : V, Integrable (fun ω ↦
            wTilde W i j * ⟪ξ m j ω, xdet ω i - xStar⟫_ℝ) ℙ := fun i j ↦
          hint_in (wTilde W i) (fun ω ↦ xdet ω i - xStar)
            ((hxdet_L2 i).sub (memLp_const xStar)) j
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi_j i j]
        refine sum_eq_zero fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hi_j i j]
        exact sum_eq_zero fun j _ ↦ by
          rw [integral_const_mul, hpair_0 (fun ω ↦ xdet ω i - xStar)
            ((hxdet_meas i).sub stronglyMeasurable_const)
            ((hxdet_L2 i).sub (memLp_const xStar)) j, mul_zero]
      have hc2 : ∫ ω, ∑ i : V, ⟪vξ ω i, qdet ω i - qStar i⟫_ℝ ∂ℙ = 0 := by
        let SW := S * wTilde W
        have hexp : ∀ ω, ∑ i : V, ⟪vξ ω i, qdet ω i - qStar i⟫_ℝ =
            ∑ i : V, ∑ j : V, SW i j * ⟪ξ m j ω, qdet ω i - qStar i⟫_ℝ := fun ω ↦
          sum_congr rfl fun i _ ↦ by
            rw [hsw_eq ω i]; simp only [SW, mixVec, sum_inner, real_inner_smul_left]
        simp_rw [hexp]
        have hi_j : ∀ i j : V, Integrable (fun ω ↦
            SW i j * ⟪ξ m j ω, qdet ω i - qStar i⟫_ℝ) ℙ := fun i j ↦
          hint_in (SW i) (fun ω ↦ qdet ω i - qStar i) ((hqdet_L2 i).sub (memLp_const (qStar i))) j
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi_j i j]
        refine sum_eq_zero fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hi_j i j]
        exact sum_eq_zero fun j _ ↦ by
          rw [integral_const_mul, hpair_0 (fun ω ↦ qdet ω i - qStar i)
            ((hqdet_meas i).sub stronglyMeasurable_const)
            ((hqdet_L2 i).sub (memLp_const (qStar i))) j, mul_zero]
      have hi1 : Integrable (fun ω ↦ ∑ i : V, ⟪uξ ω i, xdet ω i - xStar⟫_ℝ) ℙ :=
        integrable_finsetSum _ fun i _ ↦
          (integrable_finsetSum (univ : Finset V) fun j _ ↦
            hint_in (wTilde W i) (fun ω ↦ xdet ω i - xStar)
              ((hxdet_L2 i).sub (memLp_const xStar)) j).congr
            (ae_of_all ℙ fun ω ↦ by
              simp only [uξ, mixVec, sum_inner, real_inner_smul_left])
      have hi2 : Integrable (fun ω ↦ (1 + cQ) * ∑ i : V, ⟪vξ ω i, qdet ω i - qStar i⟫_ℝ) ℙ :=
        (integrable_finsetSum _ fun i _ ↦
          (integrable_finsetSum (univ : Finset V) fun j _ ↦
            hint_in ((S * wTilde W) i) (fun ω ↦ qdet ω i - qStar i)
              ((hqdet_L2 i).sub (memLp_const (qStar i))) j).congr
            (ae_of_all ℙ fun ω ↦ by
              rw [hsw_eq ω i]; simp only [mixVec, sum_inner, real_inner_smul_left])).const_mul _
      dsimp only [cross]; rw [integral_add hi1 hi2, integral_const_mul, hc1, hc2, mul_zero,
        add_zero]
    have hsw_eq : ∀ ω i, vξ ω i = mixVec (S * wTilde W) (fun j ↦ ξ m j ω) i := fun ω i ↦ by
      dsimp only [vξ, uξ]
      simp only [mixVec, Matrix.mul_apply, smul_sum, sum_smul, smul_smul]
      exact sum_comm
    have hVdet_int : Integrable Vdet ℙ :=
      (integrable_finsetSum _ fun i _ ↦
        ((hxdet_L2 i).sub (memLp_const xStar)).norm.integrable_sq).add
        ((integrable_finsetSum _ fun i _ ↦
          ((hqdet_L2 i).sub (memLp_const (qStar i))).norm.integrable_sq).const_mul _)
    have hnoise_int : Integrable noiseSq ℙ :=
      (integrable_finsetSum _ fun i _ ↦
        (memLp_finsetSum univ fun j _ ↦
          (hξ_L2 m j).const_smul (wTilde W i j)).norm.integrable_sq).add
      ((integrable_finsetSum _ fun i _ ↦
        (memLp_finsetSum univ fun j _ ↦
          (hξ_L2 m j).const_smul ((S * wTilde W) i j)).norm.integrable_sq.congr
          (ae_of_all ℙ fun ω ↦ by
            rw [hsw_eq ω i]; rfl)).const_mul _)
    have hcross_int : Integrable cross ℙ :=
      (integrable_finsetSum _ fun i _ ↦
        ((memLp_finsetSum univ fun j _ ↦
            (hξ_L2 m j).const_smul (wTilde W i j)).norm.integrable_mul
          ((hxdet_L2 i).sub (memLp_const xStar)).norm).mono'
          ((memLp_finsetSum univ fun j _ ↦
            (hξ_L2 m j).const_smul (wTilde W i j)).aestronglyMeasurable.inner
            ((hxdet_L2 i).sub (memLp_const xStar)).aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).add
      ((integrable_finsetSum _ fun i _ ↦
        ((memLp_finsetSum univ fun j _ ↦
            (hξ_L2 m j).const_smul ((S * wTilde W) i j)).norm.integrable_mul
          ((hqdet_L2 i).sub (memLp_const (qStar i))).norm).mono'
          ((memLp_finsetSum univ fun j _ ↦
            (hξ_L2 m j).const_smul ((S * wTilde W) i j)).aestronglyMeasurable.inner
            ((hqdet_L2 i).sub (memLp_const (qStar i))).aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).congr
          (ae_of_all ℙ fun ω ↦ sum_congr rfl fun i _ ↦ by
            rw [hsw_eq ω i]; rfl)
        |>.const_mul _)
    have hEq_int : ∫ ω, Vfun (m + 1) ω ∂ℙ =
        (∫ ω, Vdet ω ∂ℙ) + α ^ 2 * ∫ ω, noiseSq ω ∂ℙ := by
      have h1 := integral_add (hVdet_int.sub (hcross_int.const_mul (2 * α)))
        (hnoise_int.const_mul (α ^ 2))
      have h2 := integral_sub hVdet_int (hcross_int.const_mul (2 * α))
      have h3 := integral_const_mul (μ := ℙ) (2 * α) cross
      have h4 := integral_const_mul (μ := ℙ) (α ^ 2) noiseSq
      exact (integral_congr_ae (ae_of_all ℙ hV_exp)).trans (by
        dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
        rw [h1, h2, h3, h4, hcross_0]; ring)
    have hbd1 : ∫ ω, Vdet ω ∂ℙ ≤ (1 - r) * ∫ ω, Vfun m ω ∂ℙ :=
      (integral_mono hVdet_int ((hV_int m).const_mul (1 - r)) hVdet_le).trans_eq
        (integral_const_mul _ _)
    have hbd2 : ∫ ω, noiseSq ω ∂ℙ ≤ (1 + cQ) * (Fintype.card V : ℝ) * σ ^ 2 := by
      have hi_ξ : Integrable (fun ω ↦ ∑ j : V, ‖ξ m j ω‖ ^ 2) ℙ :=
        integrable_finsetSum _ fun j _ ↦ (hξ_L2 m j).norm.integrable_sq
      calc ∫ ω, noiseSq ω ∂ℙ
          ≤ ∫ ω, (1 + cQ) * ∑ j : V, ‖ξ m j ω‖ ^ 2 ∂ℙ :=
            integral_mono hnoise_int (hi_ξ.const_mul _) hnoise_le
        _ = (1 + cQ) * ∑ j : V, ∫ ω, ‖ξ m j ω‖ ^ 2 ∂ℙ := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hξ_L2 m j).norm.integrable_sq]
        _ ≤ (1 + cQ) * ∑ _j : V, σ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hvar m j) (by positivity)
        _ = (1 + cQ) * (Fintype.card V : ℝ) * σ ^ 2 := by simp; ring
    have hm2 := mul_le_mul_of_nonneg_left hbd2 (sq_nonneg α)
    rw [hEq_int]; dsimp only [b]; linarith only [hbd1, hm2]
  have hgeom := le_pow_mul_add_one_sub_pow_mul_div (u := fun m ↦ ∫ ω, Vfun m ω ∂ℙ)
    (q := 1 - r) (b := b) (by linarith) (by linarith) hstep k
  refine hgeom.trans ?_
  have hsub : 1 - (1 - r) = r := by ring
  have h1s : 1 - (1 - r) ^ k ≤ 1 := by linarith [pow_nonneg (show 0 ≤ 1 - r by linarith) k]
  rw [hsub]
  have hterm := mul_le_mul_of_nonneg_right h1s (show 0 ≤ b / r by positivity)
  have h0_eq : Vfun 0 = fun ω ↦ (∑ i : V, ‖x 0 ω i - xStar‖ ^ 2) +
      (1 + cQ) * (∑ i : V, ‖qStar i‖ ^ 2) := funext fun ω ↦ by
    dsimp only [Vfun, q]; simp
  rw [h0_eq] at hgeom ⊢
  have hrew : b / r = (1 + cQ) * α ^ 2 * (Fintype.card V : ℝ) * σ ^ 2 / r := by dsimp only [b]
  linarith only [hterm, hrew]

end ExactDiffusionExtensions

end

end OptimizationDynamics.Convergence.Distributed
