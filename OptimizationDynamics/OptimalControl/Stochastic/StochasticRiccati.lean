/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.StochasticLyapunov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Multidimensional Stochastic Riccati Equations (`16.19`)

Formalizes the generalized finite-horizon matrix differential stochastic Riccati equation with
multiplicative state- and control-dependent diffusion noise (`[wonham1968]`, `[yongzhou1999]`):
```
P'(t) + Aᵀ P(t) + P(t) A + ∑ j, C_jᵀ P(t) C_j + Q - S(P(t))ᵀ R(P(t))⁻¹ S(P(t)) = 0,   P(T) = G
```
where `R(P) = R + ∑ j, D_jᵀ P D_j` and `S(P) = Bᵀ P + ∑ j, D_jᵀ P C_j`.

Main results:
* `stochClosedLoopRHS_eq_riccati_add`: exact Schur-complement / completion-of-squares identity.
* **`stochastic_riccati_exists_unique`** (`[wonham1968]` Theorem 4.1): global existence,
  uniqueness, symmetry, and PSDness on `[0, T]` via Wonham's monotone policy iteration.
* **`stochastic_riccati_comparison`** (`[yongzhou1999]` Chapter 6): Loewner-order comparison
  `Q₁ ⪯ Q₂`, `R₁ ⪯ R₂`, `G₁ ⪯ G₂` ⇒ `P₁(t) ⪯ P₂(t)` on `[0, T]`.

Note on finite dimension: `StochLQParams d k m` operates on `d × d` / `d × k` real matrices to
match `MultiState d = EuclideanSpace ℝ (Fin d)` and `IsMultiSDESolution`, where `PosDef`
coercivity, matrix inversion `R(P)⁻¹`, and finite-dimensional PSD polarization hold directly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

section StochasticRiccatiEquation

variable {d k m : ℕ}

/-- Parameters for a finite-horizon `d`-state, `k`-control, `m`-noise stochastic LQ problem
with multiplicative diffusion noise `(A x + B u) dt + ∑_j (C_j x + D_j u) dW_t^j` and quadratic
cost `𝔼[∫₀ᵀ (⟨x, Q x⟩ + ⟨u, R u⟩) ds + ⟨x_T, G x_T⟩]`. -/
structure StochLQParams (d k m : ℕ) where
  /-- Terminal time horizon `T ≥ 0`. -/
  T : ℝ
  hT : 0 ≤ T
  /-- State drift matrix `A(t) ∈ ℝ^{d×d}`. -/
  A : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Control drift matrix `B(t) ∈ ℝ^{d×k}`. -/
  B : ℝ → Matrix (Fin d) (Fin k) ℝ
  /-- State diffusion matrices `C_j(t) ∈ ℝ^{d×d}`. -/
  C : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Control diffusion matrices `D_j(t) ∈ ℝ^{d×k}`. -/
  D : Fin m → ℝ → Matrix (Fin d) (Fin k) ℝ
  /-- Running state cost matrix `Q(t) ∈ ℝ^{d×d}` (PSD). -/
  Q : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Running control cost matrix `R(t) ∈ ℝ^{k×k}` (strictly PD). -/
  R : ℝ → Matrix (Fin k) (Fin k) ℝ
  /-- Terminal state cost matrix `G ∈ ℝ^{d×d}` (PSD). -/
  G : Matrix (Fin d) (Fin d) ℝ
  hA : ContinuousOn A (Icc 0 T)
  hB : ContinuousOn B (Icc 0 T)
  hC : ∀ j, ContinuousOn (C j) (Icc 0 T)
  hD : ∀ j, ContinuousOn (D j) (Icc 0 T)
  hQ : ContinuousOn Q (Icc 0 T)
  hR : ContinuousOn R (Icc 0 T)
  hQ_psd : ∀ t ∈ Icc 0 T, (Q t).PosSemidef
  hR_pd : ∀ t ∈ Icc 0 T, (R t).PosDef
  hG_psd : G.PosSemidef

/-- Noise-modified control weight matrix `R(t, P) = R(t) + ∑_j D_j(t)ᵀ P D_j(t)`. -/
def stochR (p : StochLQParams d k m) (t : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  p.R t + ∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t

/-- Cross-coupling matrix `S(t, P) = B(t)ᵀ P + ∑_j D_j(t)ᵀ P C_j(t)`. -/
def stochS (p : StochLQParams d k m) (t : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  (p.B t)ᵀ * P + ∑ j : Fin m, (p.D j t)ᵀ * P * p.C j t

/-- Optimal feedback gain matrix `K(t, P) = -R(t, P)⁻¹ S(t, P)`. -/
def stochGain (p : StochLQParams d k m) (t : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  -(stochR p t P)⁻¹ * stochS p t P

/-- Right-hand side of the backward stochastic Riccati ODE (`-P'(t) = stochRiccatiRHS`). -/
def stochRiccatiRHS (p : StochLQParams d k m) (t : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (p.A t)ᵀ * P + P * p.A t + ∑ j : Fin m, (p.C j t)ᵀ * P * p.C j t + p.Q t -
    (stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P

/-- Closed-loop linear stochastic Lyapunov RHS at feedback gain `K`. -/
def stochClosedLoopRHS (p : StochLQParams d k m) (t : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (p.A t + p.B t * K)ᵀ * P + P * (p.A t + p.B t * K) +
    ∑ j : Fin m, (p.C j t + p.D j t * K)ᵀ * P * (p.C j t + p.D j t * K) +
    (p.Q t + Kᵀ * p.R t * K)

/-- `stochR p t P` is symmetric whenever `P` is symmetric and `t ∈ [0, T]`. -/
lemma stochR_isSymm (p : StochLQParams d k m) {t : ℝ} (ht : t ∈ Icc 0 p.T)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm) : (stochR p t P).IsSymm := by
  have hR_sym : (p.R t).IsSymm := (isHermitian_iff_isSymm_real _).mp (p.hR_pd t ht).1
  dsimp only [stochR, Matrix.IsSymm]
  rw [Matrix.transpose_add, hR_sym, Matrix.transpose_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc]

/-- Uniform coercivity of `R(t)` on `[0, T]` implies `stochR p t P` is `PosDef` and uniformly
coercive for all `t ∈ [0, T]` and all PSD `P`. -/
lemma stochR_exists_coercive (p : StochLQParams d k m) :
    ∃ c : ℝ, 0 < c ∧
      (∀ t ∈ Icc 0 p.T, ∀ u : Fin k → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (p.R t).mulVec u) ∧
      (∀ t ∈ Icc 0 p.T, ∀ P : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef →
        (stochR p t P).PosDef ∧
        ∀ u : Fin k → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (stochR p t P).mulVec u) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, fun _ _ _ ↦ by simp [dotProduct],
      fun t ht P hP ↦ ⟨?_, fun _ ↦ by simp [dotProduct]⟩⟩
    exact (p.hR_pd t ht).add_posSemidef
      (posSemidef_sum Finset.univ fun j _ ↦ posSemidef_conj_real hP (p.D j t))
  · let S : Set (Fin k → ℝ) := {u | u ⬝ᵥ u = 1}
    have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1, by
      simp [S, dotProduct, Pi.single_apply]⟩
    have hS_closed : IsClosed S := isClosed_eq
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i))
      continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, fun u hu ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      have h1 : u i * u i ≤ u ⬝ᵥ u := Finset.single_le_sum (f := fun j ↦ u j * u j)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      rw [hu] at h1; rw [Real.norm_eq_abs]; nlinarith [sq_abs (u i)]
    have hunit : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hprod_ne : (Icc 0 p.T ×ˢ S).Nonempty := ⟨⟨0, hS_ne.some⟩, ⟨le_rfl, p.hT⟩, hS_ne.some_mem⟩
    have hcont : ContinuousOn (fun q : ℝ × (Fin k → ℝ) ↦ q.2 ⬝ᵥ (p.R q.1).mulVec q.2)
        (Icc 0 p.T ×ˢ S) := by
      have hsum : (fun q : ℝ × (Fin k → ℝ) ↦ q.2 ⬝ᵥ (p.R q.1).mulVec q.2) =
          fun q ↦ ∑ i : Fin k, ∑ j : Fin k, q.2 i * p.R q.1 i j * q.2 j := by
        ext q; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hsum]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (((continuous_apply i).comp continuous_snd).continuousOn.mul
          ((continuous_mat_entry i j).comp_continuousOn
            (p.hR.comp continuousOn_fst fun _ h ↦ h.1))).mul
          ((continuous_apply j).comp continuous_snd).continuousOn
    obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod hunit).exists_isMinOn hprod_ne hcont
    have hpos : 0 < q₀.2 ⬝ᵥ (p.R q₀.1).mulVec q₀.2 := by
      have hu0 : q₀.2 ≠ 0 := fun h0 ↦ by have := hq₀.2; simp [S, h0] at this
      simpa [star_trivial] using (p.hR_pd q₀.1 hq₀.1).dotProduct_mulVec_pos hu0
    have hcoerc_R : ∀ t ∈ Icc 0 p.T, ∀ u : Fin k → ℝ,
        (q₀.2 ⬝ᵥ (p.R q₀.1).mulVec q₀.2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (p.R t).mulVec u := fun t ht u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
        have hvv : 0 < u ⬝ᵥ u := lt_of_lt_of_le (mul_self_pos.mpr hi)
          (Finset.single_le_sum (f := fun j ↦ u j * u j) (fun _ _ ↦ mul_self_nonneg _)
            (Finset.mem_univ i))
        let v : Fin k → ℝ := (Real.sqrt (u ⬝ᵥ u))⁻¹ • u
        have hvS : v ∈ S := by
          simp only [S, mem_ofPred_eq, v, dotProduct, Pi.smul_apply, smul_eq_mul]
          calc ∑ j, (√(u ⬝ᵥ u))⁻¹ * u j * ((√(u ⬝ᵥ u))⁻¹ * u j)
              = (√(u ⬝ᵥ u))⁻¹ ^ 2 * ∑ j, u j * u j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ u) := by rw [inv_pow, Real.sq_sqrt hvv.le]; rfl
            _ = 1 := inv_mul_cancel₀ hvv.ne'
        have hle : q₀.2 ⬝ᵥ (p.R q₀.1).mulVec q₀.2 ≤ v ⬝ᵥ (p.R t).mulVec v :=
          hmin (show (t, v) ∈ Icc 0 p.T ×ˢ S from ⟨ht, hvS⟩)
        have hscale : v ⬝ᵥ (p.R t).mulVec v = (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ (p.R t).mulVec u) := by
          simp only [v, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hvv.le]
        rw [hscale] at hle
        have hmul := mul_le_mul_of_nonneg_right hle hvv.le
        have hrr : (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ (p.R t).mulVec u) * (u ⬝ᵥ u) =
            u ⬝ᵥ (p.R t).mulVec u := by
          rw [mul_right_comm, inv_mul_cancel₀ hvv.ne', one_mul]
        rwa [hrr] at hmul
    refine ⟨q₀.2 ⬝ᵥ (p.R q₀.1).mulVec q₀.2, hpos, hcoerc_R, fun t ht P hP ↦ ?_⟩
    have hnoise_psd : (∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t).PosSemidef :=
      posSemidef_sum Finset.univ fun j _ ↦ posSemidef_conj_real hP (p.D j t)
    refine ⟨(p.hR_pd t ht).add_posSemidef hnoise_psd, fun u ↦ ?_⟩
    calc (q₀.2 ⬝ᵥ (p.R q₀.1).mulVec q₀.2) * (u ⬝ᵥ u)
        ≤ u ⬝ᵥ (p.R t).mulVec u := hcoerc_R t ht u
      _ ≤ u ⬝ᵥ (p.R t).mulVec u +
            u ⬝ᵥ (∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t).mulVec u :=
          le_add_of_nonneg_right
            (by simpa [star_trivial] using hnoise_psd.dotProduct_mulVec_nonneg u)
      _ = u ⬝ᵥ (stochR p t P).mulVec u := by
          simp [stochR, Matrix.add_mulVec, dotProduct_add]

/-- **Exact Schur-complement / completion-of-squares identity** for the stochastic Riccati RHS. -/
lemma stochClosedLoopRHS_eq_riccati_add (p : StochLQParams d k m) {t : ℝ} (ht : t ∈ Icc 0 p.T)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm)
    (hR_det : IsUnit (stochR p t P).det) (K : Matrix (Fin k) (Fin d) ℝ) :
    stochClosedLoopRHS p t P K =
      stochRiccatiRHS p t P +
        (K - stochGain p t P)ᵀ * stochR p t P * (K - stochGain p t P) := by
  have hRs : (stochR p t P)ᵀ = stochR p t P := stochR_isSymm p ht hP
  have hRinv_l : (stochR p t P)⁻¹ * stochR p t P = 1 := Matrix.nonsing_inv_mul _ hR_det
  have hRinv_r : stochR p t P * (stochR p t P)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR_det
  have hRinv_t : ((stochR p t P)⁻¹)ᵀ = (stochR p t P)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hRs]
  have hKT : (stochGain p t P)ᵀ = -(stochS p t P)ᵀ * (stochR p t P)⁻¹ := by
    dsimp only [stochGain]
    rw [Matrix.transpose_mul, Matrix.transpose_neg, hRinv_t, Matrix.mul_neg, Matrix.neg_mul]
  have hsum_exp : ∑ j : Fin m, (p.C j t + p.D j t * K)ᵀ * P * (p.C j t + p.D j t * K) =
      (∑ j : Fin m, (p.C j t)ᵀ * P * p.C j t) +
      Kᵀ * (∑ j : Fin m, (p.D j t)ᵀ * P * p.C j t) +
      (∑ j : Fin m, (p.C j t)ᵀ * P * p.D j t) * K +
      Kᵀ * (∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t) * K := by
    have hterm : ∀ j : Fin m, (p.C j t + p.D j t * K)ᵀ * P * (p.C j t + p.D j t * K) =
        (p.C j t)ᵀ * P * p.C j t +
        Kᵀ * ((p.D j t)ᵀ * P * p.C j t) +
        ((p.C j t)ᵀ * P * p.D j t) * K +
        Kᵀ * ((p.D j t)ᵀ * P * p.D j t) * K := fun j ↦ by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]
      abel
    have hs1 : ∑ j : Fin m, (p.C j t + p.D j t * K)ᵀ * P * (p.C j t + p.D j t * K) =
        (∑ j : Fin m, (p.C j t)ᵀ * P * p.C j t) +
        (∑ j : Fin m, Kᵀ * ((p.D j t)ᵀ * P * p.C j t)) +
        (∑ j : Fin m, ((p.C j t)ᵀ * P * p.D j t) * K) +
        (∑ j : Fin m, Kᵀ * ((p.D j t)ᵀ * P * p.D j t) * K) := by
      simp_rw [hterm, Finset.sum_add_distrib]
    have h2 : (∑ j : Fin m, Kᵀ * ((p.D j t)ᵀ * P * p.C j t)) =
        Kᵀ * ∑ j : Fin m, (p.D j t)ᵀ * P * p.C j t := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have h3 : (∑ j : Fin m, ((p.C j t)ᵀ * P * p.D j t) * K) =
        (∑ j : Fin m, (p.C j t)ᵀ * P * p.D j t) * K := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have h4 : (∑ j : Fin m, Kᵀ * ((p.D j t)ᵀ * P * p.D j t) * K) =
        Kᵀ * (∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t) * K := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hs1, h2, h3, h4]
  have hSt : (stochS p t P)ᵀ = P * p.B t + ∑ j : Fin m, (p.C j t)ᵀ * P * p.D j t := by
    dsimp only [stochS]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP,
      Matrix.transpose_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP, Matrix.mul_assoc]
  have hLHS : stochClosedLoopRHS p t P K =
      (p.A t)ᵀ * P + P * p.A t + (∑ j : Fin m, (p.C j t)ᵀ * P * p.C j t) + p.Q t +
        Kᵀ * stochS p t P + (stochS p t P)ᵀ * K + Kᵀ * stochR p t P * K := by
    dsimp only [stochClosedLoopRHS]; rw [hsum_exp]
    have hK_mul : Kᵀ * stochS p t P =
        Kᵀ * ((p.B t)ᵀ * P) + Kᵀ * ∑ j : Fin m, (p.D j t)ᵀ * P * p.C j t := by
      dsimp only [stochS]; rw [Matrix.mul_add]
    have hSK_mul : (stochS p t P)ᵀ * K =
        P * p.B t * K + (∑ j : Fin m, (p.C j t)ᵀ * P * p.D j t) * K := by
      rw [hSt, Matrix.add_mul]
    have hKRK : Kᵀ * stochR p t P * K =
        Kᵀ * p.R t * K + Kᵀ * (∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t) * K := by
      dsimp only [stochR]; rw [Matrix.mul_add, Matrix.add_mul]
    rw [hK_mul, hSK_mul, hKRK]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  have hsq : (K - stochGain p t P)ᵀ * stochR p t P * (K - stochGain p t P) =
      Kᵀ * stochR p t P * K + Kᵀ * stochS p t P + (stochS p t P)ᵀ * K +
        (stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P := by
    have hRK : stochR p t P * stochGain p t P = -stochS p t P := by
      calc stochR p t P * (-(stochR p t P)⁻¹ * stochS p t P)
          = -((stochR p t P * (stochR p t P)⁻¹) * stochS p t P) := by
              rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -stochS p t P := by rw [hRinv_r, Matrix.one_mul]
    have hKTR : (stochGain p t P)ᵀ * stochR p t P = -(stochS p t P)ᵀ := by
      rw [hKT]
      calc (-(stochS p t P)ᵀ * (stochR p t P)⁻¹) * stochR p t P
          = -((stochS p t P)ᵀ * ((stochR p t P)⁻¹ * stochR p t P)) := by
              rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(stochS p t P)ᵀ := by rw [hRinv_l, Matrix.mul_one]
    have hKTRK : (stochGain p t P)ᵀ * stochR p t P * stochGain p t P =
        (stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P := by
      rw [hKTR]
      calc -(stochS p t P)ᵀ * (-(stochR p t P)⁻¹ * stochS p t P)
          = (stochS p t P)ᵀ * ((stochR p t P)⁻¹ * stochS p t P) := by
              rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        _ = (stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P := (Matrix.mul_assoc _ _ _).symm
    calc (K - stochGain p t P)ᵀ * stochR p t P * (K - stochGain p t P)
        = Kᵀ * stochR p t P * K - Kᵀ * (stochR p t P * stochGain p t P) -
          (stochGain p t P)ᵀ * stochR p t P * K +
          (stochGain p t P)ᵀ * stochR p t P * stochGain p t P := by
            simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = Kᵀ * stochR p t P * K + Kᵀ * stochS p t P + (stochS p t P)ᵀ * K +
          (stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P := by
            rw [hKTRK, hRK, hKTR, Matrix.mul_neg, Matrix.neg_mul]
            simp only [sub_neg_eq_add]
  rw [hLHS, hsq]; dsimp only [stochRiccatiRHS]; abel

lemma stochRiccatiRHS_eq_closedLoop (p : StochLQParams d k m) {t : ℝ} (ht : t ∈ Icc 0 p.T)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm) (hR_det : IsUnit (stochR p t P).det) :
    stochRiccatiRHS p t P = stochClosedLoopRHS p t P (stochGain p t P) := by
  simpa using (stochClosedLoopRHS_eq_riccati_add p ht hP hR_det (stochGain p t P)).symm

/-- Predicate characterizing a global symmetric PSD solution of the backward integral stochastic
Riccati equation on `[0, p.T]`. -/
structure IsStochRiccatiSolution (p : StochLQParams d k m)
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Continuity of `P` on `[0, T]`. -/
  continuousOn : ContinuousOn P (Icc 0 p.T)
  /-- Terminal condition `P(T) = G`. -/
  terminal : P p.T = p.G
  /-- Pointwise positive semidefiniteness (hence symmetry) on `[0, T]`. -/
  posSemidef : ∀ t ∈ Icc 0 p.T, (P t).PosSemidef
  /-- Backward integral Riccati equation on `[0, T]`. -/
  integral_eq : ∀ t ∈ Icc 0 p.T, P t = p.G + matInt t p.T (fun s ↦ stochRiccatiRHS p s (P s))

lemma continuousOn_stochR (p : StochLQParams d k m) {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ContinuousOn P (Icc 0 p.T)) :
    ContinuousOn (fun t ↦ stochR p t (P t)) (Icc 0 p.T) :=
  p.hR.add (continuousOn_finsetSum _ fun j _ ↦
    continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (p.hD j)) hP)
      (p.hD j))

lemma continuousOn_stochS (p : StochLQParams d k m) {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ContinuousOn P (Icc 0 p.T)) :
    ContinuousOn (fun t ↦ stochS p t (P t)) (Icc 0 p.T) :=
  (continuousOn_mat_mul (continuousOn_mat_transpose p.hB) hP).add
    (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (p.hD j)) hP)
        (p.hC j))

lemma continuousOn_mat_inv_of_coercive {R : ℝ → Matrix (Fin k) (Fin k) ℝ} {T c : ℝ}
    (hc : 0 < c) (hR : ContinuousOn R (Icc 0 T))
    (hcoerc : ∀ t ∈ Icc 0 T, ∀ u : Fin k → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R t).mulVec u) :
    ContinuousOn (fun t ↦ (R t)⁻¹) (Icc 0 T) := by
  refine continuousOn_mat_of_entries fun i j ↦ ?_
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hM : 0 ≤ (k : ℝ) / c := div_nonneg (Nat.cast_nonneg k) hc.le
  let B : ℝ := ((k : ℝ) / c) ^ 2 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let η : ℝ := ε / (B * ((k : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hδ_ex : ∀ a b, ∃ δ > 0, ∀ s ∈ Icc 0 T, dist s t < δ → |R s a b - R t a b| < η :=
    fun a b ↦ Metric.continuousWithinAt_iff.mp
      (((continuous_mat_entry a b).comp_continuousOn hR) t ht) η hη
  choose δ hδ_pos hδ using hδ_ex
  by_cases hk : Nonempty (Fin k × Fin k)
  · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ
      (fun q : Fin k × Fin k ↦ δ q.1 q.2) ⟨hk.some, Finset.mem_univ _⟩
    refine ⟨δ p₀.1 p₀.2, hδ_pos p₀.1 p₀.2, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff_bd : frobNorm (R s - R t) < ε / B := by
      have hsq : frobInner (R s - R t) (R s - R t) ≤ ((k : ℝ) * η) ^ 2 := by
        calc frobInner (R s - R t) (R s - R t)
            = ∑ a : Fin k, ∑ b : Fin k, |R s a b - R t a b| ^ 2 :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
                rw [sq_abs, sq]; rfl
          _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, η ^ 2 :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                pow_le_pow_left₀ (abs_nonneg _)
                  (hδ a b s hs (hst.trans_le (hp₀ (a, b) (Finset.mem_univ _)))).le 2
          _ = ((k : ℝ) * η) ^ 2 := by simp [sq]; ring
      have hf : frobNorm (R s - R t) ≤ (k : ℝ) * η :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hlt : (k : ℝ) * η < ε / B := by
        dsimp [η]
        have hdiv : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc (k : ℝ) * (ε / (B * ((k : ℝ) + 1)))
            = (ε / B) * ((k : ℝ) / ((k : ℝ) + 1)) := by field_simp
          _ < (ε / B) * 1 := mul_lt_mul_of_pos_left hdiv (by positivity)
          _ = ε / B := mul_one _
      exact lt_of_le_of_lt hf hlt
    have hinv := inv_sub_inv_eq (isUnit_det_of_coercive hc (hcoerc s hs))
      (isUnit_det_of_coercive hc (hcoerc t ht))
    refine (entry_abs_le_frobNorm ((R s)⁻¹ - (R t)⁻¹) i j).trans_lt ?_
    rw [hinv, frobNorm_neg]
    calc frobNorm ((R s)⁻¹ * (R s - R t) * (R t)⁻¹)
        ≤ (frobNorm (R s)⁻¹ * frobNorm (R t)⁻¹) * frobNorm (R s - R t) := by
          have h1 := frobNorm_mul_le ((R s)⁻¹ * (R s - R t)) (R t)⁻¹
          have h2 := frobNorm_mul_le (R s)⁻¹ (R s - R t)
          exact (h1.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))).trans_eq (by ring)
      _ ≤ ((k : ℝ) / c) ^ 2 * frobNorm (R s - R t) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (frobNorm_inv_le_of_coercive hc (hcoerc s hs))
              (frobNorm_inv_le_of_coercive hc (hcoerc t ht)) (frobNorm_nonneg _) hM)
            (frobNorm_nonneg _)
      _ ≤ B * frobNorm (R s - R t) :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (frobNorm_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hdiff_bd hB
      _ = ε := mul_div_cancel₀ ε hB.ne'
  · exact (hk ⟨(i, j)⟩).elim

lemma continuousOn_stochGain (p : StochLQParams d k m) {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ContinuousOn P (Icc 0 p.T)) (hP_psd : ∀ t ∈ Icc 0 p.T, (P t).PosSemidef) :
    ContinuousOn (fun t ↦ stochGain p t (P t)) (Icc 0 p.T) := by
  obtain ⟨c, hc, _, hcoerc⟩ := stochR_exists_coercive p
  have hinv_c : ContinuousOn (fun t ↦ (stochR p t (P t))⁻¹) (Icc 0 p.T) :=
    continuousOn_mat_inv_of_coercive hc (continuousOn_stochR p hP)
      (fun t ht ↦ (hcoerc t ht (P t) (hP_psd t ht)).2)
  exact continuousOn_mat_mul hinv_c.neg (continuousOn_stochS p hP)

lemma continuousOn_stochRiccatiRHS (p : StochLQParams d k m) {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : ContinuousOn P (Icc 0 p.T)) (hP_psd : ∀ t ∈ Icc 0 p.T, (P t).PosSemidef) :
    ContinuousOn (fun t ↦ stochRiccatiRHS p t (P t)) (Icc 0 p.T) := by
  obtain ⟨c, hc, _, hcoerc⟩ := stochR_exists_coercive p
  have hinv_c : ContinuousOn (fun t ↦ (stochR p t (P t))⁻¹) (Icc 0 p.T) :=
    continuousOn_mat_inv_of_coercive hc (continuousOn_stochR p hP)
      (fun t ht ↦ (hcoerc t ht (P t) (hP_psd t ht)).2)
  have hS_c := continuousOn_stochS p hP
  exact ((((continuousOn_mat_mul (continuousOn_mat_transpose p.hA) hP).add
    (continuousOn_mat_mul hP p.hA)).add
    (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (p.hC j)) hP)
        (p.hC j))).add p.hQ).sub
    (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hS_c) hinv_c) hS_c)

lemma continuousOn_stochClosedLoopRHS (p : StochLQParams d k m)
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {K : ℝ → Matrix (Fin k) (Fin d) ℝ}
    (hP : ContinuousOn P (Icc 0 p.T)) (hK : ContinuousOn K (Icc 0 p.T)) :
    ContinuousOn (fun s ↦ stochClosedLoopRHS p s (P s) (K s)) (Icc 0 p.T) :=
  ((continuousOn_mat_mul (continuousOn_mat_transpose
    (p.hA.add (continuousOn_mat_mul p.hB hK))) hP).add
    (continuousOn_mat_mul hP (p.hA.add (continuousOn_mat_mul p.hB hK)))).add
    (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose
        ((p.hC j).add (continuousOn_mat_mul (p.hD j) hK))) hP)
        ((p.hC j).add (continuousOn_mat_mul (p.hD j) hK))) |>.add
    (p.hQ.add (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hK) p.hR) hK))

/-- Any `IsStochRiccatiSolution` is entrywise differentiable on `[0, p.T]` with derivative
`P'(t) = -stochRiccatiRHS p t (P t)`. -/
lemma IsStochRiccatiSolution.matHasDerivWithinAt {p : StochLQParams d k m}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (hP : IsStochRiccatiSolution p P)
    {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    MatHasDerivWithinAt P (-(stochRiccatiRHS p t (P t))) (Icc 0 p.T) t := fun i j ↦ by
  have hrhs_c := continuousOn_stochRiccatiRHS p hP.continuousOn hP.posSemidef
  have h0 : HasDerivWithinAt (fun u ↦ matInt 0 u (fun s ↦ stochRiccatiRHS p s (P s)) i j)
      (stochRiccatiRHS p t (P t) i j) (Icc 0 p.T) t :=
    matHasDerivWithinAt_matInt p.hT hrhs_c ht i j
  have h : HasDerivWithinAt
      (fun u ↦ p.G i j + matInt 0 p.T (fun s ↦ stochRiccatiRHS p s (P s)) i j -
        matInt 0 u (fun s ↦ stochRiccatiRHS p s (P s)) i j)
      (-(stochRiccatiRHS p t (P t)) i j) (Icc 0 p.T) t := by
    have h1 := h0.const_sub (p.G i j + matInt 0 p.T (fun s ↦ stochRiccatiRHS p s (P s)) i j)
    have heq : -(ContinuousLinearMap.toSpanSingleton ℝ (stochRiccatiRHS p t (P t) i j)) =
        ContinuousLinearMap.toSpanSingleton ℝ (-(stochRiccatiRHS p t (P t)) i j) := by
      ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
    change HasFDerivAtFilter _ (ContinuousLinearMap.toSpanSingleton ℝ _) _
    exact heq ▸ h1
  exact h.congr_of_mem (fun u hu ↦ by
      have hsp := congrFun (congrFun (matInt_add_adjacent
        (by rw [uIcc_of_le hu.1]; exact hrhs_c.mono (Icc_subset_Icc_right hu.2))
        (by rw [uIcc_of_le hu.2]; exact hrhs_c.mono (Icc_subset_Icc_left hu.1))) i) j
      rw [congrFun (congrFun (hP.integral_eq u hu) i) j, Matrix.add_apply]
      simp only [Matrix.add_apply] at hsp
      change p.G i j + matInt u p.T (fun s ↦ stochRiccatiRHS p s (P s)) i j =
        p.G i j + matInt 0 p.T (fun s ↦ stochRiccatiRHS p s (P s)) i j -
          matInt 0 u (fun s ↦ stochRiccatiRHS p s (P s)) i j
      linarith) ht

private lemma single_quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Pi.single i (1 : ℝ) ⬝ᵥ M.mulVec (Pi.single j 1) = M i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma tendsto_mat_mul {a b c : ℕ} {f : ℕ → Matrix (Fin a) (Fin b) ℝ}
    {g : ℕ → Matrix (Fin b) (Fin c) ℝ} {A : Matrix (Fin a) (Fin b) ℝ}
    {B : Matrix (Fin b) (Fin c) ℝ} (hf : Tendsto f atTop (𝓝 A)) (hg : Tendsto g atTop (𝓝 B)) :
    Tendsto (fun n ↦ f n * g n) atTop (𝓝 (A * B)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_finsetSum Finset.univ fun l _ ↦
      ((continuous_mat_entry i l).continuousAt.tendsto.comp hf).mul
        ((continuous_mat_entry l j).continuousAt.tendsto.comp hg)

private lemma tendsto_mat_transpose {a b : ℕ} {f : ℕ → Matrix (Fin a) (Fin b) ℝ}
    {A : Matrix (Fin a) (Fin b) ℝ} (hf : Tendsto f atTop (𝓝 A)) :
    Tendsto (fun n ↦ (f n)ᵀ) atTop (𝓝 Aᵀ) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (continuous_mat_entry j i).continuousAt.tendsto.comp hf

private lemma entry_abs_le_of_psd_le {P P₀ : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (hdiff : (P₀ - P).PosSemidef) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ i : Fin d, P₀ i i ≤ M) (i j : Fin d) :
    |P i j| ≤ M := by
  have hdi : ∀ a : Fin d, 0 ≤ P a a ∧ P a a ≤ M := fun a ↦ by
    have h1 : 0 ≤ P a a := by
      have := hP.dotProduct_mulVec_nonneg (Pi.single a 1)
      simpa [star_trivial, Pi.single_apply] using this
    have h2 : 0 ≤ (P₀ - P) a a := by
      have := hdiff.dotProduct_mulVec_nonneg (Pi.single a 1)
      simpa [star_trivial, Pi.single_apply] using this
    exact ⟨h1, by linarith [hdiag a, show (P₀ - P) a a = P₀ a a - P a a from rfl]⟩
  have hsym : P j i = P i j := ((isHermitian_iff_isSymm_real _).mp hP.1).apply i j
  have hquad : ∀ s : ℝ, 0 ≤ P i i + 2 * s * P i j + s ^ 2 * P j j := fun s ↦ by
    let v : Fin d → ℝ := Pi.single i 1 + s • Pi.single j 1
    have h := hP.dotProduct_mulVec_nonneg v
    have hexp : star v ⬝ᵥ P.mulVec v = P i i + 2 * s * P i j + s ^ 2 * P j j := by
      simp only [star_trivial, v, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, single_quad_eq, hsym]
      ring
    linarith [h]
  have hcs : (P i j) ^ 2 ≤ P i i * P j j := by
    by_cases hjj : P j j = 0
    · by_contra hgt; push Not at hgt
      have hne : P i j ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero, hjj, mul_zero] at hgt; linarith
      have hbad := hquad (-(P i i + 1) / (2 * P i j))
      rw [hjj, mul_zero, add_zero] at hbad
      have hsimp : 2 * (-(P i i + 1) / (2 * P i j)) * P i j = -(P i i + 1) := by field_simp [hne]
      linarith [hsimp]
    · have hj_pos : 0 < P j j := lt_of_le_of_ne (hdi j).1 (Ne.symm hjj)
      have hbad := hquad (-(P i j) / P j j)
      have h1 : P i i + 2 * (-(P i j) / P j j) * P i j + (-(P i j) / P j j) ^ 2 * P j j =
          (P i i * P j j - (P i j) ^ 2) / P j j := by field_simp [hj_pos.ne']; ring
      rw [h1] at hbad
      have := mul_nonneg hbad hj_pos.le
      rw [div_mul_cancel₀ _ hj_pos.ne'] at this; linarith
  have hsq : (P i j) ^ 2 ≤ M ^ 2 :=
    hcs.trans ((mul_le_mul (hdi i).2 (hdi j).2 (hdi j).1 hM).trans_eq (sq M).symm)
  nlinarith [sq_abs (P i j), abs_nonneg (P i j)]

/-- **16.19 Global existence, uniqueness, symmetry, and PSDness of the multidimensional
stochastic Riccati equation** via Wonham's monotone policy iteration.
This differs from [wonham1968] (Theorem 4.1) by treating finite-horizon time-varying
coefficients with both state- and control-dependent multiplicative diffusion noise (`C_j, D_j`)
using elementary uniform-Lipschitz integral bounds and dominated convergence. -/
@[main_result, cite wonham1968 "Theorem 4.1, Generalized matrix Riccati equation"
  (relation := adapted)]
theorem stochastic_riccati_exists_unique (p : StochLQParams d k m) :
    ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
      IsStochRiccatiSolution p P ∧
      ∀ Q : ℝ → Matrix (Fin d) (Fin d) ℝ,
        IsStochRiccatiSolution p Q → ∀ t ∈ Icc 0 p.T, Q t = P t := by
  obtain ⟨c, hc, _, hcoerc⟩ := stochR_exists_coercive p
  have hlyap : ∀ K : ℝ → Matrix (Fin k) (Fin d) ℝ, ContinuousOn K (Icc 0 p.T) →
      ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
        ContinuousOn P (Icc 0 p.T) ∧ P p.T = p.G ∧
        (∀ t ∈ Icc 0 p.T, (P t).PosSemidef) ∧
        ∀ t ∈ Icc 0 p.T, P t = p.G + matInt t p.T (fun s ↦ stochClosedLoopRHS p s (P s) (K s)) := by
    intro K hK
    have hAc : ContinuousOn (fun s ↦ p.A s + p.B s * K s) (Icc 0 p.T) :=
      p.hA.add (continuousOn_mat_mul p.hB hK)
    have hCc : ∀ j, ContinuousOn (fun s ↦ p.C j s + p.D j s * K s) (Icc 0 p.T) := fun j ↦
      (p.hC j).add (continuousOn_mat_mul (p.hD j) hK)
    have hMc : ContinuousOn (fun s ↦ p.Q s + (K s)ᵀ * p.R s * K s) (Icc 0 p.T) :=
      p.hQ.add (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hK) p.hR) hK)
    have hMpsd : ∀ s ∈ Icc 0 p.T, (p.Q s + (K s)ᵀ * p.R s * K s).PosSemidef := fun s hs ↦
      (p.hQ_psd s hs).add (posSemidef_conj_real (p.hR_pd s hs).posSemidef (K s))
    obtain ⟨P, hP, _⟩ := linear_lyapunov_exists_unique_psd p.hT hAc hCc hMc p.hG_psd hMpsd
    exact ⟨P, hP⟩
  let step : ℕ →
      {pair : (ℝ → Matrix (Fin k) (Fin d) ℝ) × (ℝ → Matrix (Fin d) (Fin d) ℝ) //
        ContinuousOn pair.1 (Icc 0 p.T) ∧ ContinuousOn pair.2 (Icc 0 p.T) ∧
        pair.2 p.T = p.G ∧
        (∀ t ∈ Icc 0 p.T, (pair.2 t).PosSemidef) ∧
        (∀ t ∈ Icc 0 p.T, pair.2 t = p.G +
          matInt t p.T (fun s ↦ stochClosedLoopRHS p s (pair.2 s) (pair.1 s)))} :=
    Nat.rec
      (let K0 : ℝ → Matrix (Fin k) (Fin d) ℝ := fun _ ↦ 0
       let ex := hlyap K0 continuousOn_const
       ⟨(K0, ex.choose), continuousOn_const, ex.choose_spec⟩)
      (fun _ prev ↦
        let K_next : ℝ → Matrix (Fin k) (Fin d) ℝ := fun t ↦ stochGain p t (prev.1.2 t)
        have hK_c : ContinuousOn K_next (Icc 0 p.T) :=
          continuousOn_stochGain p prev.2.2.1 prev.2.2.2.2.1
        let ex := hlyap K_next hK_c
        ⟨(K_next, ex.choose), hK_c, ex.choose_spec⟩)
  let Kseq : ℕ → ℝ → Matrix (Fin k) (Fin d) ℝ := fun n ↦ (step n).1.1
  let Pseq : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ (step n).1.2
  have hKc : ∀ n, ContinuousOn (Kseq n) (Icc 0 p.T) := fun n ↦ (step n).2.1
  have hPc : ∀ n, ContinuousOn (Pseq n) (Icc 0 p.T) := fun n ↦ (step n).2.2.1
  have hPT : ∀ n, Pseq n p.T = p.G := fun n ↦ (step n).2.2.2.1
  have hPpsd : ∀ n t, t ∈ Icc 0 p.T → (Pseq n t).PosSemidef := fun n ↦ (step n).2.2.2.2.1
  have hPeq : ∀ n t, t ∈ Icc 0 p.T →
      Pseq n t = p.G + matInt t p.T (fun s ↦ stochClosedLoopRHS p s (Pseq n s) (Kseq n s)) :=
    fun n ↦ (step n).2.2.2.2.2
  have hKsucc : ∀ n t, Kseq (n + 1) t = stochGain p t (Pseq n t) := fun _ _ ↦ rfl
  -- Monotonicity: `Pseq n t - Pseq (n+1) t` is PSD.
  have hmono_step : ∀ n t, t ∈ Icc 0 p.T → (Pseq n t - Pseq (n + 1) t).PosSemidef := fun n ↦ by
    let Ac := fun s ↦ p.A s + p.B s * Kseq (n + 1) s
    let Cc := fun j s ↦ p.C j s + p.D j s * Kseq (n + 1) s
    let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦
      (Kseq n s - Kseq (n + 1) s)ᵀ * stochR p s (Pseq n s) * (Kseq n s - Kseq (n + 1) s)
    have hAc : ContinuousOn Ac (Icc 0 p.T) := p.hA.add (continuousOn_mat_mul p.hB (hKc (n + 1)))
    have hCc : ∀ j, ContinuousOn (Cc j) (Icc 0 p.T) := fun j ↦
      (p.hC j).add (continuousOn_mat_mul (p.hD j) (hKc (n + 1)))
    have hMc : ContinuousOn M (Icc 0 p.T) :=
      continuousOn_mat_mul (continuousOn_mat_mul
        (continuousOn_mat_transpose ((hKc n).sub (hKc (n + 1))))
        (continuousOn_stochR p (hPc n))) ((hKc n).sub (hKc (n + 1)))
    have hMpsd : ∀ s ∈ Icc 0 p.T, (M s).PosSemidef := fun s hs ↦
      posSemidef_conj_real (hcoerc s hs (Pseq n s) (hPpsd n s hs)).1.posSemidef _
    refine linear_lyapunov_posSemidef p.hT hAc hCc hMc Matrix.PosSemidef.zero hMpsd
      ((hPc n).sub (hPc (n + 1))) fun t ht ↦ ?_
    have hc_n : ContinuousOn (fun s ↦ stochClosedLoopRHS p s (Pseq n s) (Kseq n s))
        (uIcc t p.T) := by
      rw [uIcc_of_le ht.2]
      exact (continuousOn_stochClosedLoopRHS p (hPc n) (hKc n)).mono (Icc_subset_Icc_left ht.1)
    have hc_n1 : ContinuousOn (fun s ↦ stochClosedLoopRHS p s (Pseq (n + 1) s) (Kseq (n + 1) s))
        (uIcc t p.T) := by
      rw [uIcc_of_le ht.2]
      exact (continuousOn_stochClosedLoopRHS p (hPc (n + 1)) (hKc (n + 1))).mono
        (Icc_subset_Icc_left ht.1)
    rw [zero_add, hPeq n t ht, hPeq (n + 1) t ht, add_sub_add_left_eq_sub,
      ← matInt_sub hc_n hc_n1]
    refine matInt_congr_ae fun s hs ↦ ?_
    rw [uIoc_of_le ht.2] at hs
    have hsT : s ∈ Icc 0 p.T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hdet := isUnit_det_of_coercive hc (hcoerc s hsT (Pseq n s) (hPpsd n s hsT)).2
    have hsym := (isHermitian_iff_isSymm_real _).mp (hPpsd n s hsT).1
    rw [stochClosedLoopRHS_eq_riccati_add p hsT hsym hdet (Kseq n s),
      ← hKsucc n s, stochRiccatiRHS_eq_closedLoop p hsT hsym hdet]
    dsimp only [stochClosedLoopRHS, Ac, Cc, M]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    abel
  have hanti : ∀ t ∈ Icc 0 p.T, ∀ x : Fin d → ℝ,
      Antitone (fun n ↦ x ⬝ᵥ (Pseq n t).mulVec x) := fun t ht x ↦
    antitone_nat_of_succ_le fun n ↦ by
      have h := (hmono_step n t ht).dotProduct_mulVec_nonneg x
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h; linarith
  have hle_P0 : ∀ n t, t ∈ Icc 0 p.T → (Pseq 0 t - Pseq n t).PosSemidef := fun n ↦ by
    induction n with
    | zero => intro t _; rw [sub_self]; exact Matrix.PosSemidef.zero
    | succ n ih =>
      intro t ht
      have heq : Pseq 0 t - Pseq (n + 1) t =
          (Pseq 0 t - Pseq n t) + (Pseq n t - Pseq (n + 1) t) := by abel
      rw [heq]; exact (ih t ht).add (hmono_step n t ht)
  -- Pointwise convergence via monotone quadratic forms + polarization.
  have hquad_lim : ∀ t ∈ Icc 0 p.T, ∀ x : Fin d → ℝ,
      ∃ l : ℝ, Tendsto (fun n ↦ x ⬝ᵥ (Pseq n t).mulVec x) atTop (𝓝 l) := fun t ht x ↦
    ⟨⨅ n, x ⬝ᵥ (Pseq n t).mulVec x,
      tendsto_atTop_ciInf (hanti t ht x) ⟨0, by
        rintro _ ⟨n, rfl⟩; simpa [star_trivial] using (hPpsd n t ht).dotProduct_mulVec_nonneg x⟩⟩
  let P : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t i j ↦
    if ht : t ∈ Icc 0 p.T then
      ((hquad_lim t ht (Pi.single i 1 + Pi.single j 1)).choose -
       (hquad_lim t ht (Pi.single i 1)).choose -
       (hquad_lim t ht (Pi.single j 1)).choose) / 2
    else 0
  have hP_lim : ∀ t ∈ Icc 0 p.T, ∀ i j,
      Tendsto (fun n ↦ Pseq n t i j) atTop (𝓝 (P t i j)) := fun t ht i j ↦ by
    have hpol : ∀ n, Pseq n t i j =
        ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (Pseq n t).mulVec (Pi.single i 1 + Pi.single j 1) -
         Pi.single i 1 ⬝ᵥ (Pseq n t).mulVec (Pi.single i 1) -
         Pi.single j 1 ⬝ᵥ (Pseq n t).mulVec (Pi.single j 1)) / 2 := fun n ↦ by
      have hsym : Pseq n t j i = Pseq n t i j :=
        ((isHermitian_iff_isSymm_real _).mp (hPpsd n t ht).1).apply i j
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_quad_eq, hsym]
      ring
    simp only [P, ht, ↓reduceDIte]
    exact ((((hquad_lim t ht (Pi.single i 1 + Pi.single j 1)).choose_spec.sub
      (hquad_lim t ht (Pi.single i 1)).choose_spec).sub
      (hquad_lim t ht (Pi.single j 1)).choose_spec).div_const 2).congr fun n ↦ (hpol n).symm
  have hP_psd : ∀ t ∈ Icc 0 p.T, (P t).PosSemidef := fun t ht ↦
    posSemidef_of_tendsto (hP_lim t ht) (fun n ↦ hPpsd n t ht)
  have hP_T : P p.T = p.G := by
    ext i j
    have h := hP_lim p.T ⟨p.hT, le_rfl⟩ i j; simp only [hPT] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  -- Uniform norm bounds.
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := frobNorm_bound_on_Icc (hPc 0)
  have hPseq_bd : ∀ n s, s ∈ Icc 0 p.T → frobNorm (Pseq n s) ≤ (d : ℝ) * M₀ := fun n s hs ↦ by
    have hP0_d : ∀ i : Fin d, Pseq 0 s i i ≤ M₀ := fun i ↦
      (le_abs_self _).trans ((entry_abs_le_frobNorm _ i i).trans (hM₀ s hs))
    have hsq : frobInner (Pseq n s) (Pseq n s) ≤ ((d : ℝ) * M₀) ^ 2 := by
      calc frobInner (Pseq n s) (Pseq n s)
          = ∑ i : Fin d, ∑ j : Fin d, |Pseq n s i j| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [sq_abs, sq]
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M₀ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (abs_nonneg _)
                (entry_abs_le_of_psd_le (hPpsd n s hs) (hle_P0 n s hs) hM₀_nn hP0_d i j) 2
        _ = ((d : ℝ) * M₀) ^ 2 := by simp [sq]; ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  obtain ⟨MA, hMA_nn, hMA⟩ := frobNorm_bound_on_Icc p.hA
  obtain ⟨MB, hMB_nn, hMB⟩ := frobNorm_bound_on_Icc p.hB
  obtain ⟨MQ, hMQ_nn, hMQ⟩ := frobNorm_bound_on_Icc p.hQ
  obtain ⟨MR, hMR_nn, hMR⟩ := frobNorm_bound_on_Icc p.hR
  choose MC hMC_nn hMC using fun j ↦ frobNorm_bound_on_Icc (p.hC j)
  choose MD hMD_nn hMD using fun j ↦ frobNorm_bound_on_Icc (p.hD j)
  let MP : ℝ := (d : ℝ) * M₀
  let MS : ℝ := MB * MP + ∑ j : Fin m, MD j * MP * MC j
  let MK : ℝ := ((k : ℝ) / c) * MS
  let MRHS : ℝ := (MA + MB * MK) * MP + MP * (MA + MB * MK) +
    (∑ j : Fin m, (MC j + MD j * MK) ^ 2 * MP) + (MQ + MK ^ 2 * MR)
  have hMP_nn : 0 ≤ MP := by dsimp [MP]; positivity
  have hMS_nn : 0 ≤ MS := add_nonneg (mul_nonneg hMB_nn hMP_nn)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hMD_nn j) hMP_nn) (hMC_nn j))
  have hMK_nn : 0 ≤ MK := mul_nonneg (div_nonneg (Nat.cast_nonneg k) hc.le) hMS_nn
  have hMRHS_nn : 0 ≤ MRHS := by dsimp [MRHS]; positivity
  have hKseq_bd : ∀ n s, s ∈ Icc 0 p.T → frobNorm (Kseq (n + 1) s) ≤ MK := fun n s hs ↦ by
    rw [hKsucc n s]; dsimp only [stochGain]
    have hinv_b := frobNorm_inv_le_of_coercive hc (hcoerc s hs (Pseq n s) (hPpsd n s hs)).2
    have hS_b : frobNorm (stochS p s (Pseq n s)) ≤ MS := by
      dsimp only [stochS, MS]
      refine (frobNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · have h := frobNorm_mul_le (p.B s)ᵀ (Pseq n s); rw [frobNorm_transpose] at h
        exact h.trans (mul_le_mul (hMB s hs) (hPseq_bd n s hs) (frobNorm_nonneg _) hMB_nn)
      · refine (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have h1 := frobNorm_mul_le ((p.D j s)ᵀ * Pseq n s) (p.C j s)
        have h2 := frobNorm_mul_le (p.D j s)ᵀ (Pseq n s)
        rw [frobNorm_transpose] at h2
        exact (h1.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))).trans
          (mul_le_mul (mul_le_mul (hMD j s hs) (hPseq_bd n s hs) (frobNorm_nonneg _) (hMD_nn j))
            (hMC j s hs) (frobNorm_nonneg _) (mul_nonneg (hMD_nn j) hMP_nn))
    have h := frobNorm_mul_le (-(stochR p s (Pseq n s))⁻¹) (stochS p s (Pseq n s))
    rw [frobNorm_neg] at h
    exact h.trans (mul_le_mul hinv_b hS_b (frobNorm_nonneg _) (by positivity))
  have hrhs_bd : ∀ n s, s ∈ Icc 0 p.T →
      frobNorm (stochClosedLoopRHS p s (Pseq (n + 1) s) (Kseq (n + 1) s)) ≤ MRHS := fun n s hs ↦ by
    dsimp only [stochClosedLoopRHS, MRHS]
    have hAB : frobNorm (p.A s + p.B s * Kseq (n + 1) s) ≤ MA + MB * MK :=
      (frobNorm_add_le _ _).trans (add_le_add (hMA s hs) ((frobNorm_mul_le (p.B s) _).trans
        (mul_le_mul (hMB s hs) (hKseq_bd n s hs) (frobNorm_nonneg _) hMB_nn)))
    have hCD : ∀ j, frobNorm (p.C j s + p.D j s * Kseq (n + 1) s) ≤ MC j + MD j * MK := fun j ↦
      (frobNorm_add_le _ _).trans (add_le_add (hMC j s hs) ((frobNorm_mul_le (p.D j s) _).trans
        (mul_le_mul (hMD j s hs) (hKseq_bd n s hs) (frobNorm_nonneg _) (hMD_nn j))))
    have h1 : frobNorm ((p.A s + p.B s * Kseq (n + 1) s)ᵀ * Pseq (n + 1) s) ≤
        (MA + MB * MK) * MP := by
      have h := frobNorm_mul_le (p.A s + p.B s * Kseq (n + 1) s)ᵀ (Pseq (n + 1) s)
      rw [frobNorm_transpose] at h
      exact h.trans (mul_le_mul hAB (hPseq_bd (n + 1) s hs) (frobNorm_nonneg _) (by positivity))
    have h2 : frobNorm (Pseq (n + 1) s * (p.A s + p.B s * Kseq (n + 1) s)) ≤
        MP * (MA + MB * MK) :=
      (frobNorm_mul_le (Pseq (n + 1) s) _).trans
        (mul_le_mul (hPseq_bd (n + 1) s hs) hAB (frobNorm_nonneg _) hMP_nn)
    have h3 : frobNorm (∑ j : Fin m, (p.C j s + p.D j s * Kseq (n + 1) s)ᵀ *
        Pseq (n + 1) s * (p.C j s + p.D j s * Kseq (n + 1) s)) ≤
        ∑ j : Fin m, (MC j + MD j * MK) ^ 2 * MP :=
      (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        have h := frobNorm_conj_le (p.C j s + p.D j s * Kseq (n + 1) s) (Pseq (n + 1) s)
        exact h.trans (mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg _) (hCD j) 2)
          (hPseq_bd (n + 1) s hs) (frobNorm_nonneg _) (sq_nonneg _)))
    have h4 : frobNorm (p.Q s + (Kseq (n + 1) s)ᵀ * p.R s * Kseq (n + 1) s) ≤
        MQ + MK ^ 2 * MR :=
      (frobNorm_add_le _ _).trans (add_le_add (hMQ s hs)
        ((frobNorm_conj_le (Kseq (n + 1) s) (p.R s)).trans
          (mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg _) (hKseq_bd n s hs) 2)
            (hMR s hs) (frobNorm_nonneg _) (sq_nonneg _))))
    exact (frobNorm_add_le _ _).trans (add_le_add
      ((frobNorm_add_le _ _).trans (add_le_add ((frobNorm_add_le _ _).trans (add_le_add h1 h2)) h3))
      h4)
  -- Pointwise convergence of `Kseq (n+1)` and closed-loop RHS.
  have hrhs_lim : ∀ s ∈ Icc 0 p.T, ∀ i j,
      Tendsto (fun n ↦ stochClosedLoopRHS p s (Pseq (n + 1) s) (Kseq (n + 1) s) i j)
        atTop (𝓝 (stochRiccatiRHS p s (P s) i j)) := fun s hs i j ↦ by
    have hP_m : Tendsto (fun n ↦ Pseq n s) atTop (𝓝 (P s)) :=
      tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hP_lim s hs a b
    have hPm : Tendsto (fun n ↦ Pseq (n + 1) s) atTop (𝓝 (P s)) :=
      hP_m.comp (tendsto_add_atTop_nat 1)
    have hR_m : Tendsto (fun n ↦ stochR p s (Pseq n s)) atTop (𝓝 (stochR p s (P s))) :=
      tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j' _ ↦
        tendsto_mat_mul (tendsto_mat_mul tendsto_const_nhds hP_m) tendsto_const_nhds)
    have hS_m : Tendsto (fun n ↦ stochS p s (Pseq n s)) atTop (𝓝 (stochS p s (P s))) :=
      (tendsto_mat_mul tendsto_const_nhds hP_m).add (tendsto_finsetSum Finset.univ fun j' _ ↦
        tendsto_mat_mul (tendsto_mat_mul tendsto_const_nhds hP_m) tendsto_const_nhds)
    have hinv_m : Tendsto (fun n ↦ (stochR p s (Pseq n s))⁻¹) atTop
        (𝓝 (stochR p s (P s))⁻¹) := by
      refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hf_lim : Tendsto (fun n ↦ frobNorm (stochR p s (Pseq n s) - stochR p s (P s)))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ stochR p s (Pseq n s) - stochR p s (P s)) atTop (𝓝 0) := by
          simpa only [sub_self] using hR_m.sub (tendsto_const_nhds (x := stochR p s (P s)))
        simpa only [Function.comp_def, frobNorm_zero] using
          continuous_frobNorm.continuousAt.tendsto.comp h0
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hf_lim.const_mul (((k : ℝ) / c) ^ 2))
      rw [Real.norm_eq_abs]
      refine (entry_abs_le_frobNorm ((stochR p s (Pseq n s))⁻¹ - (stochR p s (P s))⁻¹) a b).trans ?_
      rw [inv_sub_inv_eq (isUnit_det_of_coercive hc (hcoerc s hs (Pseq n s) (hPpsd n s hs)).2)
        (isUnit_det_of_coercive hc (hcoerc s hs (P s) (hP_psd s hs)).2), frobNorm_neg]
      calc frobNorm ((stochR p s (Pseq n s))⁻¹ *
              (stochR p s (Pseq n s) - stochR p s (P s)) * (stochR p s (P s))⁻¹)
          ≤ (frobNorm (stochR p s (Pseq n s))⁻¹ * frobNorm (stochR p s (P s))⁻¹) *
              frobNorm (stochR p s (Pseq n s) - stochR p s (P s)) := by
            have h1 := frobNorm_mul_le ((stochR p s (Pseq n s))⁻¹ *
              (stochR p s (Pseq n s) - stochR p s (P s))) (stochR p s (P s))⁻¹
            have h2 := frobNorm_mul_le (stochR p s (Pseq n s))⁻¹
              (stochR p s (Pseq n s) - stochR p s (P s))
            exact (h1.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))).trans_eq (by ring)
        _ ≤ ((k : ℝ) / c) ^ 2 * frobNorm (stochR p s (Pseq n s) - stochR p s (P s)) := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul
              (frobNorm_inv_le_of_coercive hc (hcoerc s hs (Pseq n s) (hPpsd n s hs)).2)
              (frobNorm_inv_le_of_coercive hc (hcoerc s hs (P s) (hP_psd s hs)).2)
              (frobNorm_nonneg _) (by positivity)) (frobNorm_nonneg _)
    have hKm : Tendsto (fun n ↦ Kseq (n + 1) s) atTop (𝓝 (stochGain p s (P s))) :=
      tendsto_mat_mul hinv_m.neg hS_m
    have hcl_m : Tendsto (fun n ↦ stochClosedLoopRHS p s (Pseq (n + 1) s) (Kseq (n + 1) s))
        atTop (𝓝 (stochClosedLoopRHS p s (P s) (stochGain p s (P s)))) := by
      have hAB : Tendsto (fun n ↦ p.A s + p.B s * Kseq (n + 1) s) atTop
          (𝓝 (p.A s + p.B s * stochGain p s (P s))) :=
        tendsto_const_nhds.add (tendsto_mat_mul (A := p.B s) tendsto_const_nhds hKm)
      refine ((tendsto_mat_mul (tendsto_mat_transpose hAB) hPm).add (tendsto_mat_mul hPm hAB)).add
        (tendsto_finsetSum Finset.univ fun j' _ ↦ ?_) |>.add
        (tendsto_const_nhds.add (tendsto_mat_mul (tendsto_mat_mul (tendsto_mat_transpose hKm)
          tendsto_const_nhds) hKm))
      have hCD : Tendsto (fun n ↦ p.C j' s + p.D j' s * Kseq (n + 1) s) atTop
          (𝓝 (p.C j' s + p.D j' s * stochGain p s (P s))) :=
        tendsto_const_nhds.add (tendsto_mat_mul (A := p.D j' s) tendsto_const_nhds hKm)
      exact tendsto_mat_mul (tendsto_mat_mul (tendsto_mat_transpose hCD) hPm) hCD
    rw [stochRiccatiRHS_eq_closedLoop p hs ((isHermitian_iff_isSymm_real _).mp (hP_psd s hs).1)
      (isUnit_det_of_coercive hc (hcoerc s hs (P s) (hP_psd s hs)).2)]
    exact (continuous_mat_entry i j).continuousAt.tendsto.comp hcl_m
  -- Dominated convergence directly gives `P t = G + matInt t T (stochRiccatiRHS p s (P s))`!
  have hP_int_eq : ∀ t ∈ Icc 0 p.T,
      P t = p.G + matInt t p.T (fun s ↦ stochRiccatiRHS p s (P s)) := fun t ht ↦ by
    ext i j
    have hRHS_int : Tendsto
        (fun n ↦ ∫ s in t..p.T, stochClosedLoopRHS p s (Pseq (n + 1) s) (Kseq (n + 1) s) i j)
        atTop (𝓝 (∫ s in t..p.T, stochRiccatiRHS p s (P s) i j)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ MRHS)
        (Eventually.of_forall fun n ↦
          (((continuous_mat_entry i j).comp_continuousOn
            ((continuousOn_stochClosedLoopRHS p (hPc (n + 1)) (hKc (n + 1))).mono
              (Icc_subset_Icc_left ht.1))).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono (by rw [uIoc_of_le ht.2]; exact Ioc_subset_Icc_self) le_rfl))
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.2] at hs; rw [Real.norm_eq_abs]
          exact (entry_abs_le_frobNorm _ i j).trans (hrhs_bd n s ⟨ht.1.trans hs.1.le, hs.2⟩))
        (intervalIntegrable_const (μ := volume))
        (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.2] at hs
          exact hrhs_lim s ⟨ht.1.trans hs.1.le, hs.2⟩ i j)
    have hRHS : Tendsto
        (fun n ↦ p.G i j +
          ∫ s in t..p.T, stochClosedLoopRHS p s (Pseq (n + 1) s) (Kseq (n + 1) s) i j)
        atTop (𝓝 (p.G i j + ∫ s in t..p.T, stochRiccatiRHS p s (P s) i j)) :=
      tendsto_const_nhds.add hRHS_int
    exact tendsto_nhds_unique
      ((hP_lim t ht i j).comp (tendsto_add_atTop_nat 1))
      (hRHS.congr fun n ↦ (congrFun (congrFun (hPeq (n + 1) t ht) i) j).symm)
  -- Continuity of `P` directly from uniform boundedness of `stochRiccatiRHS`.
  have hP_cont : ContinuousOn P (Icc 0 p.T) := by
    have hbd_ij : ∀ s ∈ Icc 0 p.T, ∀ i j, |stochRiccatiRHS p s (P s) i j| ≤ MRHS :=
      fun s hs i j ↦ le_of_tendsto ((hrhs_lim s hs i j).abs) (Eventually.of_forall fun n ↦
        (entry_abs_le_frobNorm _ i j).trans (hrhs_bd n s hs))
    have hint_ij : ∀ u ∈ Icc 0 p.T, ∀ i j,
        IntervalIntegrable (fun s ↦ stochRiccatiRHS p s (P s) i j) volume u p.T := fun u hu i j ↦ by
      have hm : AEStronglyMeasurable (fun s ↦ stochRiccatiRHS p s (P s) i j)
          (volume.restrict (Ioc u p.T)) :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun n ↦ (((continuous_mat_entry i j).comp_continuousOn
            ((continuousOn_stochClosedLoopRHS p (hPc (n + 1)) (hKc (n + 1))).mono
              (Icc_subset_Icc_left hu.1))).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact hrhs_lim s ⟨hu.1.trans hs.1.le, hs.2⟩ i j)
      exact intervalIntegrable_iff.mpr (by
        rw [uIoc_of_le hu.2]
        exact (integrable_const MRHS).mono' hm (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs]; exact hbd_ij s ⟨hu.1.trans hs.1.le, hs.2⟩ i j))
    refine continuousOn_mat_of_entries fun i j ↦ ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal MRHS) fun t₁ ht₁ t₂ ht₂ ↦ ?_
      ).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hMRHS_nn]
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [abs_sub_comm, abs_sub_comm t₁ t₂]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
    have hdiff : P t₁ i j - P t₂ i j = ∫ s in t₁..t₂, stochRiccatiRHS p s (P s) i j := by
      have h1 := congrFun (congrFun (hP_int_eq t₁ ht₁) i) j
      have h2 := congrFun (congrFun (hP_int_eq t₂ ht₂) i) j
      simp only [Matrix.add_apply, matInt_apply] at h1 h2
      have hsub12 : IntervalIntegrable (fun s ↦ stochRiccatiRHS p s (P s) i j) volume t₁ t₂ :=
        (hint_ij t₁ ht₁ i j).mono_set (by
          rw [uIcc_of_le hle, uIcc_of_le ht₁.2]; exact Icc_subset_Icc_right ht₂.2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hsub12 (hint_ij t₂ ht₂ i j)
      linarith
    rw [hdiff, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    calc |∫ s in t₁..t₂, stochRiccatiRHS p s (P s) i j|
        ≤ ∫ s in t₁..t₂, |stochRiccatiRHS p s (P s) i j| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ _s in t₁..t₂, MRHS :=
          intervalIntegral.integral_mono_on hle
            (((hint_ij t₁ ht₁ i j).mono_set (by
              rw [uIcc_of_le hle, uIcc_of_le ht₁.2]; exact Icc_subset_Icc_right ht₂.2)).abs)
            (intervalIntegrable_const (μ := volume)) fun s hs ↦
              hbd_ij s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ i j
      _ = MRHS * (t₂ - t₁) := by simp; ring
  have hP_sol : IsStochRiccatiSolution p P := ⟨hP_cont, hP_T, hP_psd, hP_int_eq⟩
  -- Uniqueness by Loewner comparison via `linear_lyapunov_posSemidef`.
  have hle_sol : ∀ P₁ P₂, IsStochRiccatiSolution p P₁ → IsStochRiccatiSolution p P₂ →
      ∀ t ∈ Icc 0 p.T, (P₂ t - P₁ t).PosSemidef := fun P₁ P₂ h₁ h₂ ↦ by
    let K₂ := fun s ↦ stochGain p s (P₂ s)
    let K₁ := fun s ↦ stochGain p s (P₁ s)
    have hK₂_c := continuousOn_stochGain p h₂.continuousOn h₂.posSemidef
    have hK₁_c := continuousOn_stochGain p h₁.continuousOn h₁.posSemidef
    let Ac := fun s ↦ p.A s + p.B s * K₂ s
    let Cc := fun j s ↦ p.C j s + p.D j s * K₂ s
    let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦
      (K₂ s - K₁ s)ᵀ * stochR p s (P₁ s) * (K₂ s - K₁ s)
    have hAc : ContinuousOn Ac (Icc 0 p.T) := p.hA.add (continuousOn_mat_mul p.hB hK₂_c)
    have hCc : ∀ j, ContinuousOn (Cc j) (Icc 0 p.T) := fun j ↦
      (p.hC j).add (continuousOn_mat_mul (p.hD j) hK₂_c)
    have hMc : ContinuousOn M (Icc 0 p.T) :=
      continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hK₂_c.sub hK₁_c))
        (continuousOn_stochR p h₁.continuousOn)) (hK₂_c.sub hK₁_c)
    have hMpsd : ∀ s ∈ Icc 0 p.T, (M s).PosSemidef := fun s hs ↦
      posSemidef_conj_real (hcoerc s hs (P₁ s) (h₁.posSemidef s hs)).1.posSemidef _
    refine linear_lyapunov_posSemidef p.hT hAc hCc hMc Matrix.PosSemidef.zero hMpsd
      (h₂.continuousOn.sub h₁.continuousOn) fun t ht ↦ ?_
    have hc2 : ContinuousOn (fun s ↦ stochRiccatiRHS p s (P₂ s)) (uIcc t p.T) := by
      rw [uIcc_of_le ht.2]
      exact (continuousOn_stochRiccatiRHS p h₂.continuousOn h₂.posSemidef).mono
        (Icc_subset_Icc_left ht.1)
    have hc1 : ContinuousOn (fun s ↦ stochRiccatiRHS p s (P₁ s)) (uIcc t p.T) := by
      rw [uIcc_of_le ht.2]
      exact (continuousOn_stochRiccatiRHS p h₁.continuousOn h₁.posSemidef).mono
        (Icc_subset_Icc_left ht.1)
    rw [zero_add, h₂.integral_eq t ht, h₁.integral_eq t ht, add_sub_add_left_eq_sub,
      ← matInt_sub hc2 hc1]
    refine matInt_congr_ae fun s hs ↦ ?_
    rw [uIoc_of_le ht.2] at hs
    have hsT : s ∈ Icc 0 p.T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hs1 := (isHermitian_iff_isSymm_real _).mp (h₁.posSemidef s hsT).1
    have hs2 := (isHermitian_iff_isSymm_real _).mp (h₂.posSemidef s hsT).1
    have hd1 := isUnit_det_of_coercive hc (hcoerc s hsT (P₁ s) (h₁.posSemidef s hsT)).2
    have hd2 := isUnit_det_of_coercive hc (hcoerc s hsT (P₂ s) (h₂.posSemidef s hsT)).2
    rw [stochRiccatiRHS_eq_closedLoop p hsT hs2 hd2,
      show stochRiccatiRHS p s (P₁ s) = stochClosedLoopRHS p s (P₁ s) (K₂ s) - M s from by
        dsimp only [M, K₁, K₂]; rw [stochClosedLoopRHS_eq_riccati_add p hsT hs1 hd1]; abel]
    dsimp only [stochClosedLoopRHS, Ac, Cc, M]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    abel
  refine ⟨P, hP_sol, fun Q hQ t ht ↦ ?_⟩
  have h1 := hle_sol P Q hP_sol hQ t ht
  have h2 := hle_sol Q P hQ hP_sol t ht
  have hneg : Q t - P t = 0 := by
    have hq : ∀ x : Fin d → ℝ, x ⬝ᵥ (Q t - P t).mulVec x = 0 := fun x ↦ by
      have ha := h1.dotProduct_mulVec_nonneg x
      have hb := h2.dotProduct_mulVec_nonneg x
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at ha hb ⊢; linarith
    have hsji : ∀ i j, (Q t - P t) j i = (Q t - P t) i j := fun i j ↦
      ((isHermitian_iff_isSymm_real _).mp h1.1).apply i j
    ext i j
    have hpol := hq (Pi.single i 1 + Pi.single j 1)
    have hpi := hq (Pi.single i 1)
    have hpj := hq (Pi.single j 1)
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_quad_eq, hsji]
      at hpol hpi hpj
    simp only [Matrix.zero_apply]
    linarith
  exact sub_eq_zero.mp hneg

/-- **16.19 Loewner-order comparison theorem for multidimensional stochastic Riccati equations.**
This differs from [yongzhou1999] (Chapter 6, Section 6) by giving a direct proof for
multiplicative state- and control-noise Riccati equations from `linear_lyapunov_posSemidef`. -/
@[main_result, cite yongzhou1999 "Chapter 6, Stochastic Riccati comparison"
  (relation := adapted)]
theorem stochastic_riccati_comparison
    (p₁ p₂ : StochLQParams d k m)
    (hT : p₁.T = p₂.T) (hA : ∀ t ∈ Icc 0 p₁.T, p₁.A t = p₂.A t)
    (hB : ∀ t ∈ Icc 0 p₁.T, p₁.B t = p₂.B t)
    (hC : ∀ j, ∀ t ∈ Icc 0 p₁.T, p₁.C j t = p₂.C j t)
    (hD : ∀ j, ∀ t ∈ Icc 0 p₁.T, p₁.D j t = p₂.D j t)
    (hQ_le : ∀ t ∈ Icc 0 p₁.T, (p₂.Q t - p₁.Q t).PosSemidef)
    (hR_le : ∀ t ∈ Icc 0 p₁.T, (p₂.R t - p₁.R t).PosSemidef)
    (hG_le : (p₂.G - p₁.G).PosSemidef)
    {P₁ P₂ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP₁ : IsStochRiccatiSolution p₁ P₁)
    (hP₂ : IsStochRiccatiSolution p₂ P₂) :
    ∀ t ∈ Icc 0 p₁.T, (P₂ t - P₁ t).PosSemidef := by
  obtain ⟨c₁, hc₁, _, hcoerc₁⟩ := stochR_exists_coercive p₁
  obtain ⟨c₂, hc₂, _, hcoerc₂⟩ := stochR_exists_coercive p₂
  let K₂ := fun s ↦ stochGain p₂ s (P₂ s)
  let K₁ := fun s ↦ stochGain p₁ s (P₁ s)
  have hK₂_c : ContinuousOn K₂ (Icc 0 p₁.T) := by
    rw [hT]; exact continuousOn_stochGain p₂ hP₂.continuousOn hP₂.posSemidef
  have hK₁_c : ContinuousOn K₁ (Icc 0 p₁.T) :=
    continuousOn_stochGain p₁ hP₁.continuousOn hP₁.posSemidef
  let Ac := fun s ↦ p₁.A s + p₁.B s * K₂ s
  let Cc := fun j s ↦ p₁.C j s + p₁.D j s * K₂ s
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    (p₂.Q s - p₁.Q s) + (K₂ s)ᵀ * (p₂.R s - p₁.R s) * K₂ s +
      (K₂ s - K₁ s)ᵀ * stochR p₁ s (P₁ s) * (K₂ s - K₁ s)
  have hAc : ContinuousOn Ac (Icc 0 p₁.T) := p₁.hA.add (continuousOn_mat_mul p₁.hB hK₂_c)
  have hCc : ∀ j, ContinuousOn (Cc j) (Icc 0 p₁.T) := fun j ↦
    (p₁.hC j).add (continuousOn_mat_mul (p₁.hD j) hK₂_c)
  have hR₂_c : ContinuousOn p₂.R (Icc 0 p₁.T) := by rw [hT]; exact p₂.hR
  have hQ₂_c : ContinuousOn p₂.Q (Icc 0 p₁.T) := by rw [hT]; exact p₂.hQ
  have hMc : ContinuousOn M (Icc 0 p₁.T) :=
    ((hQ₂_c.sub p₁.hQ).add
      (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hK₂_c)
        (hR₂_c.sub p₁.hR)) hK₂_c)).add
      (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hK₂_c.sub hK₁_c))
        (continuousOn_stochR p₁ hP₁.continuousOn)) (hK₂_c.sub hK₁_c))
  have hMpsd : ∀ s ∈ Icc 0 p₁.T, (M s).PosSemidef := fun s hs ↦
    ((hQ_le s hs).add (posSemidef_conj_real (hR_le s hs) (K₂ s))).add
      (posSemidef_conj_real (hcoerc₁ s hs (P₁ s) (hP₁.posSemidef s hs)).1.posSemidef _)
  have hP₂c : ContinuousOn P₂ (Icc 0 p₁.T) := by rw [hT]; exact hP₂.continuousOn
  have hrhs₂_c : ContinuousOn (fun s ↦ stochRiccatiRHS p₂ s (P₂ s)) (Icc 0 p₁.T) := by
    rw [hT]; exact continuousOn_stochRiccatiRHS p₂ hP₂.continuousOn hP₂.posSemidef
  refine linear_lyapunov_posSemidef p₁.hT hAc hCc hMc hG_le hMpsd
    (hP₂c.sub hP₁.continuousOn) fun t ht ↦ ?_
  have ht₂ : t ∈ Icc 0 p₂.T := hT ▸ ht
  rw [hP₂.integral_eq t ht₂, hP₁.integral_eq t ht, ← hT]
  have hsub_eq : (p₂.G + matInt t p₁.T (fun s ↦ stochRiccatiRHS p₂ s (P₂ s))) -
      (p₁.G + matInt t p₁.T (fun s ↦ stochRiccatiRHS p₁ s (P₁ s))) =
      (p₂.G - p₁.G) + matInt t p₁.T (fun s ↦
        stochRiccatiRHS p₂ s (P₂ s) - stochRiccatiRHS p₁ s (P₁ s)) := by
    have hc2 : ContinuousOn (fun s ↦ stochRiccatiRHS p₂ s (P₂ s)) (uIcc t p₁.T) := by
      rw [uIcc_of_le ht.2]; exact hrhs₂_c.mono (Icc_subset_Icc_left ht.1)
    have hc1 : ContinuousOn (fun s ↦ stochRiccatiRHS p₁ s (P₁ s)) (uIcc t p₁.T) := by
      rw [uIcc_of_le ht.2]
      exact (continuousOn_stochRiccatiRHS p₁ hP₁.continuousOn hP₁.posSemidef).mono
        (Icc_subset_Icc_left ht.1)
    rw [matInt_sub hc2 hc1]; abel
  rw [hsub_eq]; congr 1
  refine matInt_congr_ae fun s hs ↦ ?_
  rw [uIoc_of_le ht.2] at hs
  have hsT : s ∈ Icc 0 p₁.T := ⟨ht.1.trans hs.1.le, hs.2⟩
  have hsT₂ : s ∈ Icc 0 p₂.T := hT ▸ hsT
  have hs1 := (isHermitian_iff_isSymm_real _).mp (hP₁.posSemidef s hsT).1
  have hs2 := (isHermitian_iff_isSymm_real _).mp (hP₂.posSemidef s hsT₂).1
  have hd1 := isUnit_det_of_coercive hc₁ (hcoerc₁ s hsT (P₁ s) (hP₁.posSemidef s hsT)).2
  have hd2 := isUnit_det_of_coercive hc₂ (hcoerc₂ s hsT₂ (P₂ s) (hP₂.posSemidef s hsT₂)).2
  rw [stochRiccatiRHS_eq_closedLoop p₂ hsT₂ hs2 hd2,
    show stochRiccatiRHS p₁ s (P₁ s) = stochClosedLoopRHS p₁ s (P₁ s) (K₂ s) -
      (K₂ s - K₁ s)ᵀ * stochR p₁ s (P₁ s) * (K₂ s - K₁ s) from by
      dsimp only [K₁, K₂]; rw [stochClosedLoopRHS_eq_riccati_add p₁ hsT hs1 hd1]; abel]
  dsimp only [stochClosedLoopRHS, Ac, Cc, M]
  simp only [← hA s hsT, ← hB s hsT, fun j ↦ (hC j s hsT).symm, fun j ↦ (hD j s hsT).symm,
    Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  abel

end StochasticRiccatiEquation

end OptimizationDynamics.OptimalControl.Stochastic
