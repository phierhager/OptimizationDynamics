/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.PartialObsAndJump
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.Stochastic.StochasticLQCutoff
public import OptimizationDynamics.OptimalControl.Stochastic.StochasticRiccati

/-! # Linear-Quadratic-Gaussian (LQG) Control and Kalman–Bucy Duality (`16.20`)

Formalizes the finite-horizon partially observed linear-quadratic-Gaussian (LQG) optimal
control problem with linear observation channel `dY_t = H(t) X_t dt + Γ(t) dV_t`
(`[kalman1961]`, `[flemingrishel1975]`):

Main results:
* **`kalman_bucy_riccati_exists_unique`** (`[kalman1961]` Theorem 4): global existence,
  uniqueness, symmetry, and PSDness of the forward Kalman–Bucy error-covariance Riccati ODE
  `Σ'(t) = A(t) Σ(t) + Σ(t) A(t)ᵀ + M(t) - Σ(t) H(t)ᵀ N(t)⁻¹ H(t) Σ(t)`, `Σ(0) = Σ₀`,
  proved by exact time-reversal duality from `stochastic_riccati_exists_unique`.
* **`lqg_value_dual_identity`** (`[kalman1961]` Section 3): exact control–filtering trace
  duality identity
  `Tr(P(0) Σ₀) + ∫₀ᵀ Tr(P M + Kᵀ R K Σ) = Tr(G Σ(T)) + ∫₀ᵀ Tr(Q Σ + P Σ Hᵀ N⁻¹ H Σ)`.
* **`lqg_separation_principle`** (`[flemingrishel1975]` Chapter VI): reuses
  `PartialObsControlledProcess` and the tower property of conditional expectation over
  `𝒢 ≤ ℱ` to prove the exact Pythagorean splitting of the LQ control excess into
  `𝔼[∫₀ᵀ ⟨u_s - K(s) X̂_s, R(s) (u_s - K(s) X̂_s)⟩ ds] + 𝔼[∫₀ᵀ ⟨K(s) e_s, R(s) (K(s) e_s)⟩ ds]`,
  yielding exact optimality and a.e. uniqueness of the separated certainty-equivalent control
  `u*_s = K(s) X̂_s`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

/-! ### Forward Kalman–Bucy filtering Riccati equation and duality -/

section KalmanBucy

variable {d k o m : ℕ}

/-- Parameters for a finite-horizon `d`-state, `o`-observation Kalman–Bucy filtering problem
with state noise covariance `M(t) ⪰ 0`, observation noise covariance `N(t) ≻ 0`, and initial
error covariance `Σ₀ ⪰ 0`. -/
structure KalmanBucyParams (d o : ℕ) where
  /-- Terminal time horizon `T ≥ 0`. -/
  T : ℝ
  hT : 0 ≤ T
  /-- State drift matrix `A(t) ∈ ℝ^{d×d}`. -/
  A : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Observation matrix `H(t) ∈ ℝ^{o×d}`. -/
  H : ℝ → Matrix (Fin o) (Fin d) ℝ
  /-- State-noise covariance matrix `M(t) ∈ ℝ^{d×d}` (PSD). -/
  M : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Observation-noise covariance matrix `N(t) ∈ ℝ^{o×o}` (PD). -/
  N : ℝ → Matrix (Fin o) (Fin o) ℝ
  /-- Initial estimation error covariance `Σ₀ ∈ ℝ^{d×d}` (PSD). -/
  Sigma₀ : Matrix (Fin d) (Fin d) ℝ
  hA : ContinuousOn A (Icc 0 T)
  hH : ContinuousOn H (Icc 0 T)
  hM : ContinuousOn M (Icc 0 T)
  hN : ContinuousOn N (Icc 0 T)
  hM_psd : ∀ t ∈ Icc 0 T, (M t).PosSemidef
  hN_pd : ∀ t ∈ Icc 0 T, (N t).PosDef
  hSigma₀_psd : Sigma₀.PosSemidef

/-- Right-hand side of the forward Kalman–Bucy Riccati ODE:
`Σ'(t) = A(t) Σ + Σ A(t)ᵀ + M(t) - Σ H(t)ᵀ N(t)⁻¹ H(t) Σ`. -/
def kalmanBucyRHS (q : KalmanBucyParams d o) (t : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  q.A t * Sigma + Sigma * (q.A t)ᵀ + q.M t - Sigma * (q.H t)ᵀ * (q.N t)⁻¹ * q.H t * Sigma

/-- Kalman gain matrix `L(t, Σ) = Σ H(t)ᵀ N(t)⁻¹`. -/
def kalmanGain (q : KalmanBucyParams d o) (t : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin o) ℝ :=
  Sigma * (q.H t)ᵀ * (q.N t)⁻¹

/-- Time-reversed dual deterministic LQ problem (`m = 0`) associated with `q`:
`A ↦ A(T - s)ᵀ`, `B ↦ H(T - s)ᵀ`, `Q ↦ M(T - s)`, `R ↦ N(T - s)`, `G ↦ Σ₀`. -/
def kalmanBucyDualLQ (q : KalmanBucyParams d o) : StochLQParams d o 0 where
  T := q.T
  hT := q.hT
  A s := (q.A (q.T - s))ᵀ
  B s := (q.H (q.T - s))ᵀ
  C j := Fin.elim0 j
  D j := Fin.elim0 j
  Q s := q.M (q.T - s)
  R s := q.N (q.T - s)
  G := q.Sigma₀
  hA := continuousOn_mat_transpose (q.hA.comp (continuousOn_const.sub continuousOn_id)
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  hB := continuousOn_mat_transpose (q.hH.comp (continuousOn_const.sub continuousOn_id)
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  hC j := Fin.elim0 j
  hD j := Fin.elim0 j
  hQ := q.hM.comp (continuousOn_const.sub continuousOn_id)
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  hR := q.hN.comp (continuousOn_const.sub continuousOn_id)
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  hQ_psd _ hs := q.hM_psd _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  hR_pd _ hs := q.hN_pd _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  hG_psd := q.hSigma₀_psd

/-- Exact algebraic match between the dual Riccati RHS and `kalmanBucyRHS`. -/
lemma kalmanBucyDualLQ_rhs_eq (q : KalmanBucyParams d o) {s : ℝ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.IsSymm) :
    stochRiccatiRHS (kalmanBucyDualLQ q) s Sigma = kalmanBucyRHS q (q.T - s) Sigma := by
  simp only [stochRiccatiRHS, kalmanBucyDualLQ, stochS, stochR, kalmanBucyRHS,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.transpose_transpose,
    Matrix.transpose_mul, hSigma.eq, Matrix.mul_assoc]

/-- Predicate characterizing a global symmetric PSD solution of the forward integral
Kalman–Bucy Riccati equation on `[0, q.T]`. -/
structure IsKalmanBucyRiccati (q : KalmanBucyParams d o)
    (Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Continuity of `Σ` on `[0, T]`. -/
  continuousOn : ContinuousOn Sigma (Icc 0 q.T)
  /-- Initial covariance condition `Σ(0) = Σ₀`. -/
  initial : Sigma 0 = q.Sigma₀
  /-- Pointwise PSDness (hence symmetry) on `[0, T]`. -/
  posSemidef : ∀ t ∈ Icc 0 q.T, (Sigma t).PosSemidef
  /-- Forward integral Kalman–Bucy Riccati equation on `[0, T]`. -/
  integral_eq : ∀ t ∈ Icc 0 q.T,
    Sigma t = q.Sigma₀ + matInt 0 t (fun s ↦ kalmanBucyRHS q s (Sigma s))

private lemma rev_mem_Icc {T s : ℝ} (hs : s ∈ Icc 0 T) : T - s ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩

/-- Exact equivalence between `IsKalmanBucyRiccati q Sigma` and `IsStochRiccatiSolution`
for the time-reversed dual problem `kalmanBucyDualLQ q`. -/
lemma isKalmanBucyRiccati_iff_dual (q : KalmanBucyParams d o)
    (Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    IsKalmanBucyRiccati q Sigma ↔
      IsStochRiccatiSolution (kalmanBucyDualLQ q) (fun s ↦ Sigma (q.T - s)) := by
  have hrev : ∀ t ∈ Icc 0 q.T,
      matInt 0 t (fun s ↦ kalmanBucyRHS q s (Sigma s)) =
        matInt (q.T - t) q.T (fun u ↦ kalmanBucyRHS q (q.T - u) (Sigma (q.T - u))) := fun t _ ↦ by
    ext i j; simp only [matInt_apply]
    have h := intervalIntegral.integral_comp_sub_left
      (fun r ↦ kalmanBucyRHS q r (Sigma r) i j) q.T (a := q.T - t) (b := q.T)
    simpa [kalmanBucyDualLQ, sub_sub_cancel] using h.symm
  constructor
  · intro hSigma
    refine ⟨hSigma.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ hs ↦ rev_mem_Icc hs,
      by simp [kalmanBucyDualLQ, hSigma.initial],
      fun s hs ↦ hSigma.posSemidef _ (rev_mem_Icc hs),
      fun s hs ↦ ?_⟩
    have hsT : s ≤ q.T := hs.2
    have hs' : q.T - s ∈ Icc 0 q.T := rev_mem_Icc hs
    change Sigma (q.T - s) = q.Sigma₀ +
      matInt s q.T (fun u ↦ stochRiccatiRHS (kalmanBucyDualLQ q) u (Sigma (q.T - u)))
    rw [hSigma.integral_eq (q.T - s) hs', hrev (q.T - s) hs']
    congr 1; simp only [sub_sub_cancel]
    refine matInt_congr fun u hu ↦ ?_
    rw [uIcc_of_le hsT] at hu
    exact (kalmanBucyDualLQ_rhs_eq q
      ((isHermitian_iff_isSymm_real _).mp
        (hSigma.posSemidef _ ⟨by linarith [hu.2],
          by linarith [show 0 ≤ s from hs.1, hu.1]⟩).1)).symm
  · intro hP
    refine ⟨(hP.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ hs ↦ rev_mem_Icc hs).congr fun t _ ↦ by
          dsimp only [kalmanBucyDualLQ, Function.comp_apply, Pi.sub_apply, id_eq]
          rw [sub_sub_cancel],
      by simpa [kalmanBucyDualLQ] using hP.terminal,
      fun t ht ↦ by
        have hp := hP.posSemidef (q.T - t) (rev_mem_Icc ht)
        simpa [sub_sub_cancel] using hp,
      fun t ht ↦ ?_⟩
    have ht' : q.T - t ∈ Icc 0 (kalmanBucyDualLQ q).T := rev_mem_Icc ht
    have heq := hP.integral_eq (q.T - t) ht'
    simp only [kalmanBucyDualLQ, sub_sub_cancel] at heq
    rw [heq, hrev t ht]
    congr 1
    refine matInt_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith [ht.1] : q.T - t ≤ q.T)] at hu
    exact kalmanBucyDualLQ_rhs_eq q
      ((isHermitian_iff_isSymm_real _).mp
        (hP.posSemidef u ⟨by linarith [ht.2, hu.1], hu.2⟩).1)

/-- **16.20 Global existence, uniqueness, symmetry, and PSDness of the Kalman–Bucy
error-covariance Riccati equation** via time-reversal duality from
`stochastic_riccati_exists_unique`.
This differs from [kalman1961] (Theorem 4) by deducing the forward filtering Riccati ODE
directly from the generalized stochastic control Riccati existence theorem via time reversal. -/
@[main_result, cite kalman1961 "Theorem 4, Kalman-Bucy filtering Riccati duality"
  (relation := adapted)]
theorem kalman_bucy_riccati_exists_unique (q : KalmanBucyParams d o) :
    ∃ Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ,
      IsKalmanBucyRiccati q Sigma ∧
      ∀ Sigma' : ℝ → Matrix (Fin d) (Fin d) ℝ,
        IsKalmanBucyRiccati q Sigma' → ∀ t ∈ Icc 0 q.T, Sigma' t = Sigma t := by
  obtain ⟨P, hP, huniq⟩ := stochastic_riccati_exists_unique (kalmanBucyDualLQ q)
  let Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ P (q.T - t)
  have hSigma : IsKalmanBucyRiccati q Sigma := by
    rw [isKalmanBucyRiccati_iff_dual]
    simpa [Sigma, sub_sub_cancel] using hP
  refine ⟨Sigma, hSigma, fun Sigma' hSigma' t ht ↦ ?_⟩
  have hdual := (isKalmanBucyRiccati_iff_dual q Sigma').mp hSigma'
  have heq := huniq (fun s ↦ Sigma' (q.T - s)) hdual (q.T - t) (rev_mem_Icc ht)
  simpa [Sigma, sub_sub_cancel] using heq

/-- Any `IsKalmanBucyRiccati` solution is entrywise differentiable on `[0, q.T]` with derivative
`Σ'(t) = kalmanBucyRHS q t (Σ t)`. -/
lemma IsKalmanBucyRiccati.matHasDerivWithinAt {q : KalmanBucyParams d o}
    {Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ} (hSigma : IsKalmanBucyRiccati q Sigma)
    {t : ℝ} (ht : t ∈ Icc 0 q.T) :
    MatHasDerivWithinAt Sigma (kalmanBucyRHS q t (Sigma t)) (Icc 0 q.T) t := fun i j ↦ by
  have hP : IsStochRiccatiSolution (kalmanBucyDualLQ q) (fun s ↦ Sigma (q.T - s)) :=
    (isKalmanBucyRiccati_iff_dual q Sigma).mp hSigma
  have hd := hP.matHasDerivWithinAt (t := q.T - t) (rev_mem_Icc ht) i j
  have hsub : HasDerivWithinAt (fun u ↦ q.T - u) (-1) (Icc 0 q.T) t :=
    ((hasDerivWithinAt_const t (Icc 0 q.T) q.T).sub (hasDerivWithinAt_id t (Icc 0 q.T)))
      |>.congr_deriv (by ring)
  have hcomp := hd.comp t hsub (fun _ hu ↦ rev_mem_Icc hu)
  have hrhs := kalmanBucyDualLQ_rhs_eq q
    ((isHermitian_iff_isSymm_real _).mp (hSigma.posSemidef t ht).1) (s := q.T - t)
  simp only [sub_sub_cancel] at hrhs hcomp
  rw [hrhs, Matrix.neg_apply, mul_neg, mul_one, neg_neg] at hcomp
  exact hcomp.congr (fun u _ ↦ by simp) (by simp)

/-- Continuity of `t ↦ kalmanBucyRHS q t (Σ t)` for any continuous PSD curve `Σ`. -/
lemma continuousOn_kalmanBucyRHS {q : KalmanBucyParams d o}
    {Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ} (hSigma : IsKalmanBucyRiccati q Sigma) :
    ContinuousOn (fun t ↦ kalmanBucyRHS q t (Sigma t)) (Icc 0 q.T) := by
  have hP : IsStochRiccatiSolution (kalmanBucyDualLQ q) (fun s ↦ Sigma (q.T - s)) :=
    (isKalmanBucyRiccati_iff_dual q Sigma).mp hSigma
  have hc := continuousOn_stochRiccatiRHS (kalmanBucyDualLQ q) hP.continuousOn hP.posSemidef
  refine (hc.comp (continuousOn_const.sub continuousOn_id)
    fun _ hu ↦ rev_mem_Icc hu).congr fun t ht ↦ ?_
  have h := kalmanBucyDualLQ_rhs_eq q
    ((isHermitian_iff_isSymm_real _).mp (hSigma.posSemidef t ht).1) (s := q.T - t)
  simpa [kalmanBucyDualLQ, sub_sub_cancel] using h.symm

/-- **16.20 Exact LQG control–filtering trace duality identity.**
For an additive-noise LQ control problem (`C = 0, D = 0`) with control Riccati solution `P`
(and optimal gain `K = -R⁻¹ Bᵀ P`) paired with a Kalman–Bucy filtering Riccati solution `Σ`
sharing `(T, A)`, the trace product `Tr(P(t) Σ(t))` satisfies the exact conservation identity:
`Tr(P(0) Σ₀) + ∫₀ᵀ Tr(P M + Kᵀ R K Σ) = Tr(G Σ(T)) + ∫₀ᵀ Tr(Q Σ + P Σ Hᵀ N⁻¹ H Σ)`.
This differs from [kalman1961] (Section 3) by proving the exact time-varying coupled trace
identity directly from the matrix fundamental theorem of calculus. -/
@[main_result, cite kalman1961 "Section 3, Control-filtering duality"
  (relation := adapted)]
theorem lqg_value_dual_identity
    (p : StochLQParams d k m) (q : KalmanBucyParams d o)
    (hT : p.T = q.T) (hA : ∀ t ∈ Icc 0 p.T, p.A t = q.A t)
    (hC0 : ∀ j t, t ∈ Icc 0 p.T → p.C j t = 0)
    (hD0 : ∀ j t, t ∈ Icc 0 p.T → p.D j t = 0)
    {P Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsStochRiccatiSolution p P) (hSigma : IsKalmanBucyRiccati q Sigma) :
    let K : ℝ → Matrix (Fin k) (Fin d) ℝ := fun s ↦ stochGain p s (P s)
    Matrix.trace (P 0 * q.Sigma₀) +
        ∫ s in (0 : ℝ)..p.T,
          Matrix.trace (P s * q.M s + (K s)ᵀ * p.R s * K s * Sigma s) =
      Matrix.trace (p.G * Sigma p.T) +
        ∫ s in (0 : ℝ)..p.T,
          Matrix.trace (p.Q s * Sigma s +
            P s * (Sigma s * (q.H s)ᵀ * (q.N s)⁻¹ * q.H s * Sigma s)) := by
  intro K
  have hSigmaC : ContinuousOn Sigma (Icc 0 p.T) := hT ▸ hSigma.continuousOn
  have hKc : ContinuousOn K (Icc 0 p.T) := continuousOn_stochGain p hP.continuousOn hP.posSemidef
  have hMc : ContinuousOn q.M (Icc 0 p.T) := hT ▸ q.hM
  have hHc : ContinuousOn q.H (Icc 0 p.T) := hT ▸ q.hH
  have hNinv_c : ContinuousOn (fun s ↦ (q.N s)⁻¹) (Icc 0 p.T) := by
    rw [hT]
    have hP' := (isKalmanBucyRiccati_iff_dual q Sigma).mp hSigma
    obtain ⟨c, hc, _, hcoerc⟩ := stochR_exists_coercive (kalmanBucyDualLQ q)
    have h1 := continuousOn_mat_inv_of_coercive hc
      (continuousOn_stochR (kalmanBucyDualLQ q) hP'.continuousOn)
      (fun s hs ↦ (hcoerc s hs (Sigma (q.T - s)) (hP'.posSemidef s hs)).2)
    refine (h1.comp (continuousOn_const.sub continuousOn_id)
      fun _ hu ↦ rev_mem_Icc hu).congr fun s _ ↦ ?_
    simp [stochR, kalmanBucyDualLQ]
  let lhsInt : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    P s * q.M s + (K s)ᵀ * p.R s * K s * Sigma s
  let rhsInt : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    p.Q s * Sigma s + P s * (Sigma s * (q.H s)ᵀ * (q.N s)⁻¹ * q.H s * Sigma s)
  have hlhs_c : ContinuousOn lhsInt (Icc 0 p.T) :=
    (continuousOn_mat_mul hP.continuousOn hMc).add
      (continuousOn_mat_mul (continuousOn_mat_mul
        (continuousOn_mat_mul (continuousOn_mat_transpose hKc) p.hR) hKc) hSigmaC)
  have hrhs_c : ContinuousOn rhsInt (Icc 0 p.T) :=
    (continuousOn_mat_mul p.hQ hSigmaC).add
      (continuousOn_mat_mul hP.continuousOn
        (continuousOn_mat_mul (continuousOn_mat_mul
          (continuousOn_mat_mul (continuousOn_mat_mul hSigmaC (continuousOn_mat_transpose hHc))
            hNinv_c) hHc) hSigmaC))
  have htr_der : ∀ s ∈ Icc 0 p.T,
      HasDerivWithinAt (fun u ↦ Matrix.trace (P u * Sigma u))
        (Matrix.trace (lhsInt s) - Matrix.trace (rhsInt s)) (Icc 0 p.T) s := fun s hs ↦ by
    have hs_q : s ∈ Icc 0 q.T := hT ▸ hs
    have hPd := hP.matHasDerivWithinAt hs
    have hSigmad : MatHasDerivWithinAt Sigma (kalmanBucyRHS q s (Sigma s)) (Icc 0 p.T) s := by
      rw [hT]; exact hSigma.matHasDerivWithinAt hs_q
    have hprod := matHasDerivWithinAt_mul hPd hSigmad
    have htr : HasDerivWithinAt (fun u ↦ Matrix.trace (P u * Sigma u))
        (Matrix.trace (-(stochRiccatiRHS p s (P s)) * Sigma s + P s * kalmanBucyRHS q s (Sigma s)))
        (Icc 0 p.T) s := by
      have hsum := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun i _ ↦
        hprod i i
      have h1 : (fun u ↦ ∑ i : Fin d, (P u * Sigma u) i i) =
          fun u ↦ Matrix.trace (P u * Sigma u) := rfl
      rw [h1] at hsum
      refine hsum.congr_deriv ?_
      simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Finset.sum_add_distrib]
    convert htr using 1
    have hRdet : IsUnit (p.R s).det := by
      obtain ⟨μ₀, hμ₀, hco⟩ := posDef_exists_coercive (p.hR_pd s hs)
      exact isUnit_det_of_coercive hμ₀ hco
    have hK_eq : (stochS p s (P s))ᵀ * (stochR p s (P s))⁻¹ * stochS p s (P s) =
        (K s)ᵀ * p.R s * K s := by
      have hR_eq : stochR p s (P s) = p.R s := by
        simp [stochR, fun j ↦ hD0 j s hs]
      have hRs : (p.R s)ᵀ = p.R s := (isHermitian_iff_isSymm_real _).mp (p.hR_pd s hs).1
      dsimp only [K, stochGain]
      rw [hR_eq, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hRs,
        Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
        show p.R s * ((p.R s)⁻¹ * stochS p s (P s)) = stochS p s (P s) by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]]
    have hP_rhs : stochRiccatiRHS p s (P s) =
        (q.A s)ᵀ * P s + P s * q.A s + p.Q s - (K s)ᵀ * p.R s * K s := by
      simp only [stochRiccatiRHS, hA s hs, hK_eq]
      have hCsum : (∑ j : Fin m, (p.C j s)ᵀ * P s * p.C j s) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hC0 j s hs, Matrix.mul_zero]
      rw [hCsum, add_zero]
    rw [hP_rhs]; dsimp only [kalmanBucyRHS, lhsInt, rhsInt]
    have hcyc1 : Matrix.trace ((q.A s)ᵀ * P s * Sigma s) =
        Matrix.trace (P s * (Sigma s * (q.A s)ᵀ)) := by
      rw [Matrix.trace_mul_comm ((q.A s)ᵀ * P s), ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Sigma s * (q.A s)ᵀ)]
    have hcyc2 : Matrix.trace (P s * q.A s * Sigma s) = Matrix.trace (P s * (q.A s * Sigma s)) := by
      rw [Matrix.mul_assoc]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, hcyc1, hcyc2]
    ring
  have htr_cont : ∀ {f : ℝ → Matrix (Fin d) (Fin d) ℝ}, ContinuousOn f (Icc 0 p.T) →
      ContinuousOn (fun s ↦ Matrix.trace (f s)) (Icc 0 p.T) := fun hf ↦
    continuousOn_finsetSum _ fun i _ ↦ (continuous_mat_entry i i).comp_continuousOn hf
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.hT
    (fun t ht ↦ (htr_der t ht).continuousWithinAt)
    (fun t ht ↦ (htr_der t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (((htr_cont hlhs_c).sub (htr_cont hrhs_c)).intervalIntegrable_of_Icc p.hT)
  rw [intervalIntegral.integral_sub
    ((htr_cont hlhs_c).intervalIntegrable_of_Icc p.hT)
    ((htr_cont hrhs_c).intervalIntegrable_of_Icc p.hT),
    hP.terminal, hSigma.initial] at hftc
  linarith

end KalmanBucy

/-! ### Partial-observation conditional-expectation orthogonality & separation principle -/

section SeparationPrinciple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {d k m o : ℕ}

/-- **Pointwise conditional-expectation orthogonality (tower property)** for any
`𝒢`-measurable control `u`, `𝒢`-measurable state estimate `xhat = μ[X | 𝒢]`, and
estimation error `e = X - xhat` with `μ[e | 𝒢] = 0` a.e. -/
lemma lqg_condExp_orthogonality
    {R : Matrix (Fin k) (Fin k) ℝ} {K : Matrix (Fin k) (Fin d) ℝ}
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ)
    {u : Ω → MultiState k} {xhat e : Ω → MultiState d}
    (hu_m : StronglyMeasurable[mG] u)
    (hxhat_m : StronglyMeasurable[mG] xhat)
    (hu_int : MemLp u 2 μ) (hxhat_int : MemLp xhat 2 μ) (he_int : MemLp e 2 μ)
    (he_zero : ∀ i : Fin d, μ[fun ω ↦ e ω i | mG] =ᵐ[μ] 0) :
    (∫ ω, ⟪u ω - matMulState K (xhat ω), matMulState R (matMulState K (e ω))⟫_ℝ ∂μ) = 0 := by
  let w : Ω → MultiState k := fun ω ↦ u ω - matMulState K (xhat ω)
  have hw_m : StronglyMeasurable[mG] w := by
    refine hu_m.sub ?_
    have hcont : Continuous (matMulState K) := (matMulState_lipschitzWith K).continuous
    exact hcont.stronglyMeasurable.comp_measurable hxhat_m.measurable
  have hw_mem : MemLp w 2 μ :=
    hu_int.sub ((hxhat_int.norm.const_mul (frobNorm K)).mono'
      ((matMulState_lipschitzWith K).continuous.comp_aestronglyMeasurable
        hxhat_int.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ matMulState_norm_le K _))
  -- Expand inner product as a finite sum `∑ i, ∑ j, (R * K) i j * (w ω i * e ω j)`.
  let RK : Matrix (Fin k) (Fin d) ℝ := R * K
  have hexp : ∀ ω, ⟪w ω, matMulState R (matMulState K (e ω))⟫_ℝ =
      ∑ i : Fin k, ∑ j : Fin d, RK i j * (w ω i * e ω j) := fun ω ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      matMulState_apply, RK, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ l : Fin k, ∑ j : Fin d, R i l * (K l j * e ω j) * w ω i
        = ∑ l : Fin k, ∑ j : Fin d, R i l * K l j * (w ω i * e ω j) :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin d, ∑ l : Fin k, R i l * K l j * (w ω i * e ω j) := Finset.sum_comm
  have hterm_int : ∀ (i : Fin k) (j : Fin d), Integrable (fun ω ↦ w ω i * e ω j) μ := fun i j ↦ by
    have hwi : MemLp (fun ω ↦ w ω i) 2 μ :=
      hw_mem.norm.mono'
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hw_mem.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ PiLp.norm_apply_le (w ω) i)
    have hej : MemLp (fun ω ↦ e ω j) 2 μ :=
      he_int.norm.mono'
        ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable he_int.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ PiLp.norm_apply_le (e ω) j)
    exact (hwi.integrable_mul hej)
  have hterm_zero : ∀ (i : Fin k) (j : Fin d), (∫ ω, w ω i * e ω j ∂μ) = 0 := fun i j ↦ by
    have hwi_m : AEStronglyMeasurable[mG] (fun ω ↦ w ω i) μ :=
      ((EuclideanSpace.proj i).continuous.stronglyMeasurable.comp_measurable hw_m.measurable
        ).aestronglyMeasurable
    have hej_int : Integrable (fun ω ↦ e ω j) μ :=
      (he_int.norm.integrable one_le_two).mono'
        ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable he_int.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ PiLp.norm_apply_le (e ω) j)
    have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left hwi_m
      (hterm_int i j) hej_int
    have htower := MeasureTheory.integral_condExp (μ := μ) hmG (f := fun ω ↦ w ω i * e ω j)
    rw [← htower]
    have hzero : μ[fun ω ↦ w ω i * e ω j | mG] =ᵐ[μ] 0 := by
      filter_upwards [hpull, he_zero j] with ω h1 h2
      change μ[(fun ω ↦ w ω i) * fun ω ↦ e ω j | mG] ω = 0
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hzero]; exact integral_zero Ω ℝ
  have heq_f : (fun ω ↦ ⟪w ω, matMulState R (matMulState K (e ω))⟫_ℝ) =
      fun ω ↦ ∑ i : Fin k, ∑ j : Fin d, RK i j * (w ω i * e ω j) := funext hexp
  rw [heq_f, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hterm_int i j).const_mul (RK i j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hterm_int i j).const_mul (RK i j)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, hterm_zero i j, mul_zero]

/-- **16.20 LQG Separation Principle** on `PartialObsControlledProcess`:
for any partially observed controlled process `P_obs` with observation subfiltration `𝒢 ≤ ℱ`,
symmetric positive definite control weight `R(s)`, optimal Riccati feedback gain `K(s)`,
`𝒢_s`-measurable conditional state estimate `X̂_s = μ[X_s | 𝒢_s]`, and estimation error
`e_s = X_s - X̂_s` satisfying `μ[e_s | 𝒢_s] = 0` a.e., the total quadratic feedback excess
splits orthogonally into the **control suboptimality** and the **irreducible filtering cost**:
```
∫_{(0, T]} 𝔼[⟨u_s - K(s) X_s, R(s) (u_s - K(s) X_s)⟩] ds
  = ∫_{(0, T]} 𝔼[⟨u_s - K(s) X̂_s, R(s) (u_s - K(s) X̂_s)⟩] ds
  + ∫_{(0, T]} 𝔼[⟨K(s) e_s, R(s) (K(s) e_s)⟩] ds
```
Hence `∫ 𝔼[⟨u_s - K(s) X_s, R(s) (u_s - K(s) X_s)⟩] ≥ ∫ 𝔼[⟨K(s) e_s, R(s) (K(s) e_s)⟩]`
with equality iff `u_s = K(s) X̂_s` a.e. on `(0, T] × Ω`.
This differs from [flemingrishel1975] (Chapter VI, Separation Principle) by establishing the
exact Pythagorean decomposition directly over `PartialObsControlledProcess` via mathlib's
tower property `integral_condExp`. -/
@[main_result, cite flemingrishel1975 "Chapter VI, Separation principle for LQG"
  (relation := adapted)]
theorem lqg_separation_principle {O : Type*} [TopologicalSpace O]
    (P_obs : PartialObsControlledProcess (S := MultiState d) (O := O) ℱ 𝒢 μ
      (Set.univ : Set (MultiState k)))
    (p : StochLQParams d k m) (T : ℝ≥0) (hTp : (T : ℝ) = p.T)
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (_hP : IsStochRiccatiSolution p P)
    (Xhat : ℝ≥0 → Ω → MultiState d)
    (hXhat_meas : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, StronglyMeasurable[𝒢 s] (Xhat s))
    (hX_mem : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, MemLp (P_obs.state s) 2 μ)
    (hXhat_mem : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, MemLp (Xhat s) 2 μ)
    (hu_mem : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, MemLp (P_obs.control s) 2 μ)
    (he_zero : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ i : Fin d,
      μ[fun ω ↦ (P_obs.state s ω - Xhat s ω) i | 𝒢 s] =ᵐ[μ] 0)
    (_h_int_tot : IntegrableOn (fun s : ℝ≥0 ↦
        ∫ ω, lqMatQuad (p.R (s : ℝ))
          (P_obs.control s ω - matMulState (stochGain p (s : ℝ) (P (s : ℝ))) (P_obs.state s ω)) ∂μ)
      (Set.Ioc (0 : ℝ≥0) T) timeMeasure)
    (h_int_ctrl : IntegrableOn (fun s : ℝ≥0 ↦
        ∫ ω, lqMatQuad (p.R (s : ℝ))
          (P_obs.control s ω - matMulState (stochGain p (s : ℝ) (P (s : ℝ))) (Xhat s ω)) ∂μ)
      (Set.Ioc (0 : ℝ≥0) T) timeMeasure)
    (h_int_err : IntegrableOn (fun s : ℝ≥0 ↦
        ∫ ω, lqMatQuad (p.R (s : ℝ))
          (matMulState (stochGain p (s : ℝ) (P (s : ℝ))) (P_obs.state s ω - Xhat s ω)) ∂μ)
      (Set.Ioc (0 : ℝ≥0) T) timeMeasure) :
    let K : ℝ → Matrix (Fin k) (Fin d) ℝ := fun s ↦ stochGain p s (P s)
    let e : ℝ≥0 → Ω → MultiState d := fun s ω ↦ P_obs.state s ω - Xhat s ω
    let J_ctrl : ℝ := ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (p.R (s : ℝ)) (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) ∂μ)
        ∂timeMeasure
    let J_err : ℝ := ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (p.R (s : ℝ)) (matMulState (K (s : ℝ)) (e s ω)) ∂μ)
        ∂timeMeasure
    (∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (p.R (s : ℝ))
        (P_obs.control s ω - matMulState (K (s : ℝ)) (P_obs.state s ω)) ∂μ) ∂timeMeasure) =
      J_ctrl + J_err ∧
    J_err ≤ (∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (p.R (s : ℝ))
        (P_obs.control s ω - matMulState (K (s : ℝ)) (P_obs.state s ω)) ∂μ) ∂timeMeasure) ∧
    (J_ctrl = 0 ↔
      ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)),
        P_obs.control s =ᵐ[μ] fun ω ↦ matMulState (K (s : ℝ)) (Xhat s ω)) := by
  intro K e J_ctrl J_err
  -- Slicewise Pythagorean identity at every `s ∈ (0, T]`.
  have hslice : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (p.R (s : ℝ))
        (P_obs.control s ω - matMulState (K (s : ℝ)) (P_obs.state s ω)) ∂μ) =
      (∫ ω, lqMatQuad (p.R (s : ℝ))
        (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) ∂μ) +
      (∫ ω, lqMatQuad (p.R (s : ℝ))
        (matMulState (K (s : ℝ)) (e s ω)) ∂μ) := fun s hs ↦ by
    have hsT : (s : ℝ) ∈ Icc 0 p.T := ⟨s.coe_nonneg, hTp ▸ (NNReal.coe_le_coe.mpr hs.2)⟩
    have hRs : (p.R (s : ℝ)).IsSymm := (isHermitian_iff_isSymm_real _).mp (p.hR_pd (s : ℝ) hsT).1
    have hsplit : ∀ ω,
        lqMatQuad (p.R (s : ℝ)) (P_obs.control s ω - matMulState (K (s : ℝ)) (P_obs.state s ω)) =
        lqMatQuad (p.R (s : ℝ)) (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) +
        lqMatQuad (p.R (s : ℝ)) (matMulState (K (s : ℝ)) (e s ω)) -
        2 * ⟪P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω),
              matMulState (p.R (s : ℝ)) (matMulState (K (s : ℝ)) (e s ω))⟫_ℝ := fun ω ↦ by
      have hv : P_obs.control s ω - matMulState (K (s : ℝ)) (P_obs.state s ω) =
          (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) -
          matMulState (K (s : ℝ)) (e s ω) := by
        dsimp only [e]; rw [matMulState_sub]; abel
      rw [hv]
      set w := P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)
      set ke := matMulState (K (s : ℝ)) (e s ω)
      simp only [lqMatQuad, matMulState_sub, inner_sub_left, inner_sub_right]
      have hsym : ⟪ke, matMulState (p.R (s : ℝ)) w⟫_ℝ = ⟪w, matMulState (p.R (s : ℝ)) ke⟫_ℝ :=
        (matQuad_symm_inner hRs ke w).symm.trans (real_inner_comm _ _)
      linarith
    have hu_m : StronglyMeasurable[𝒢 s] (P_obs.control s) :=
      P_obs.control_predictable.stronglyAdapted s
    have hmG : 𝒢 s ≤ mΩ := 𝒢.le s
    have he_mem : MemLp (e s) 2 μ := (hX_mem s hs).sub (hXhat_mem s hs)
    have horth := lqg_condExp_orthogonality (R := p.R (s : ℝ)) (K := K (s : ℝ)) hmG
      hu_m (hXhat_meas s hs) (hu_mem s hs) (hXhat_mem s hs) he_mem (he_zero s hs)
    have hmem_w : MemLp (fun ω ↦ P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) 2 μ :=
      (hu_mem s hs).sub (((hXhat_mem s hs).norm.const_mul (frobNorm (K (s : ℝ)))).mono'
        ((matMulState_lipschitzWith (K (s : ℝ))).continuous.comp_aestronglyMeasurable
          (hXhat_mem s hs).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ matMulState_norm_le _ _))
    have hmem_ke : MemLp (fun ω ↦ matMulState (K (s : ℝ)) (e s ω)) 2 μ :=
      (he_mem.norm.const_mul (frobNorm (K (s : ℝ)))).mono'
        ((matMulState_lipschitzWith (K (s : ℝ))).continuous.comp_aestronglyMeasurable
          he_mem.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ matMulState_norm_le _ _)
    have hint_w : Integrable (fun ω ↦
        lqMatQuad (p.R (s : ℝ)) (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω))) μ :=
      (hmem_w.norm.integrable_sq.const_mul (frobNorm (p.R (s : ℝ)))).mono'
        (hmem_w.aestronglyMeasurable.inner
          ((matMulState_lipschitzWith (p.R (s : ℝ))).continuous.comp_aestronglyMeasurable
            hmem_w.aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact matQuad_abs_le _ _)
    have hint_ke : Integrable (fun ω ↦
        lqMatQuad (p.R (s : ℝ)) (matMulState (K (s : ℝ)) (e s ω))) μ :=
      (hmem_ke.norm.integrable_sq.const_mul (frobNorm (p.R (s : ℝ)))).mono'
        (hmem_ke.aestronglyMeasurable.inner
          ((matMulState_lipschitzWith (p.R (s : ℝ))).continuous.comp_aestronglyMeasurable
            hmem_ke.aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact matQuad_abs_le _ _)
    have hint_cross : Integrable (fun ω ↦
        ⟪P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω),
          matMulState (p.R (s : ℝ)) (matMulState (K (s : ℝ)) (e s ω))⟫_ℝ) μ :=
      (hmem_w.norm.integrable_mul (hmem_ke.norm.const_mul (frobNorm (p.R (s : ℝ))))).mono'
        (hmem_w.aestronglyMeasurable.inner
          ((matMulState_lipschitzWith (p.R (s : ℝ))).continuous.comp_aestronglyMeasurable
            hmem_ke.aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          calc |⟪_, matMulState (p.R (s : ℝ)) _⟫_ℝ|
              ≤ ‖_‖ * ‖matMulState (p.R (s : ℝ)) _‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖_‖ * (frobNorm (p.R (s : ℝ)) * ‖_‖) :=
                mul_le_mul_of_nonneg_left (matMulState_norm_le _ _) (norm_nonneg _))
    simp_rw [hsplit]
    have hadd_int : Integrable (fun ω ↦
        lqMatQuad (p.R (s : ℝ)) (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) +
        lqMatQuad (p.R (s : ℝ)) (matMulState (K (s : ℝ)) (e s ω))) μ := hint_w.add hint_ke
    have hcross_int : Integrable (fun ω ↦
        2 * ⟪P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω),
          matMulState (p.R (s : ℝ)) (matMulState (K (s : ℝ)) (e s ω))⟫_ℝ) μ :=
      hint_cross.const_mul 2
    rw [integral_sub hadd_int hcross_int, integral_add hint_w hint_ke,
      integral_const_mul, horth, mul_zero, sub_zero]
  have hpyth : (∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (p.R (s : ℝ))
        (P_obs.control s ω - matMulState (K (s : ℝ)) (P_obs.state s ω)) ∂μ) ∂timeMeasure) =
      J_ctrl + J_err := by
    rw [setIntegral_congr_fun measurableSet_Ioc hslice, integral_add h_int_ctrl h_int_err]
  have hJctrl_nn : 0 ≤ J_ctrl :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      integral_nonneg fun ω ↦ matQuad_nonneg_of_psd
        (p.hR_pd (s : ℝ) ⟨s.coe_nonneg, hTp ▸ (NNReal.coe_le_coe.mpr hs.2)⟩).posSemidef _
  refine ⟨hpyth, by linarith, ?_⟩
  constructor
  · intro h0
    have hnn_s : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)),
        0 ≤ ∫ ω, lqMatQuad (p.R (s : ℝ))
          (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact integral_nonneg fun ω ↦ matQuad_nonneg_of_psd
        (p.hR_pd (s : ℝ) ⟨s.coe_nonneg, hTp ▸ (NNReal.coe_le_coe.mpr hs.2)⟩).posSemidef _
    have hslice0 := (integral_eq_zero_iff_of_nonneg_ae hnn_s h_int_ctrl).mp h0
    filter_upwards [hslice0, ae_restrict_mem measurableSet_Ioc] with s hs0 hs
    have hsT : (s : ℝ) ∈ Icc 0 p.T := ⟨s.coe_nonneg, hTp ▸ (NNReal.coe_le_coe.mpr hs.2)⟩
    have hRpd := p.hR_pd (s : ℝ) hsT
    have hmem_w : MemLp (fun ω ↦ P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) 2 μ :=
      (hu_mem s hs).sub (((hXhat_mem s hs).norm.const_mul (frobNorm (K (s : ℝ)))).mono'
        ((matMulState_lipschitzWith (K (s : ℝ))).continuous.comp_aestronglyMeasurable
          (hXhat_mem s hs).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ matMulState_norm_le _ _))
    have hint_w : Integrable (fun ω ↦
        lqMatQuad (p.R (s : ℝ)) (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω))) μ :=
      (hmem_w.norm.integrable_sq.const_mul (frobNorm (p.R (s : ℝ)))).mono'
        (hmem_w.aestronglyMeasurable.inner
          ((matMulState_lipschitzWith (p.R (s : ℝ))).continuous.comp_aestronglyMeasurable
            hmem_w.aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact matQuad_abs_le _ _)
    have hpt0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ matQuad_nonneg_of_psd hRpd.posSemidef _) hint_w).mp hs0
    filter_upwards [hpt0] with ω hω
    by_contra hne
    have hne_v : (fun i ↦ (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) i) ≠ 0 := by
      intro hzero; apply hne; ext i; exact sub_eq_zero.mp (congrFun hzero i)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hRpd).2 hne_v
    rw [star_trivial, ← matQuad_eq_dotProduct] at hpos
    exact hpos.ne' hω
  · intro hae
    have h0 : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)),
        (∫ ω, lqMatQuad (p.R (s : ℝ))
          (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω)) ∂μ) = 0 := by
      filter_upwards [hae] with s hs
      have heq : (fun ω ↦ lqMatQuad (p.R (s : ℝ))
          (P_obs.control s ω - matMulState (K (s : ℝ)) (Xhat s ω))) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hs.mono fun ω hω ↦ by simp [hω, lqMatQuad, matMulState_zero]
      simp [integral_congr_ae heq]
    exact integral_eq_zero_of_ae h0

end SeparationPrinciple

end OptimizationDynamics.OptimalControl.Stochastic
