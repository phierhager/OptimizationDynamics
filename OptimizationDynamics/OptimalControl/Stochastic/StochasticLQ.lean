/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.StochasticLQCutoff
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.Stochastic.StochasticRiccati
public import OptimizationDynamics.Probability.Multidim.NonautonomousSDE
import OptimizationDynamics.OptimalControl.Stochastic.MultidimGenerator

/-! # Stochastic Linear-Quadratic Optimal Control (`16.18`)

Formalizes finite-horizon and discounted infinite-horizon stochastic linear-quadratic (LQ)
optimal control with multiplicative state- and control-dependent diffusion noise
(`[yongzhou1999]`, `[wonham1968]`):
```
dX_t = (A(t) X_t + B(t) u_t) dt + ∑_j (C_j(t) X_t + D_j(t) u_t) dW_t^j,   X_0 = x₀
J(u) = 𝔼[∫₀ᵀ (⟨X_s, Q(s) X_s⟩ + ⟨u_s, R(s) u_s⟩) ds + ⟨X_T, G X_T⟩]
```

Main results:
* `hilbert_lq_completion_of_squares`: algebraic completion of squares on arbitrary real
  Hilbert spaces `(H, U)` without finite-dimensionality assumptions.
* **`stochastic_lq_completion_of_squares_sde`** (`[yongzhou1999]` Chapter 6, Theorem 6.1):
  exact quadratic value identity
  `J(u) = 𝔼[⟨X₀, P(0) X₀⟩] + 𝔼[∫₀ᵀ ⟨u_s - K(s) X_s, R(s, P(s)) (u_s - K(s) X_s)⟩ ds]`
  for every admissible `L²` control `u` and strong SDE solution `X`, proved from
  `multi_sde_dynkin_trace` via the `C²` quintic radial cutoff `quadCutoffData` and DCT.
* **`stochastic_lq_optimal_feedback`** (`[yongzhou1999]` Chapter 6, Theorem 6.1):
  constructs the optimal closed-loop SDE trajectory `X*` driven by `u*_t = K(t) X*_t`,
  proves `u*` is `L²`-admissible and globally minimizes `J(u)` with value `𝔼[⟨X₀, P(0) X₀⟩]`,
  and proves a.e. uniqueness of any optimal control.
* **`stochastic_lq_discounted_verification`** (`[wonham1968]`): discounted verification
  identity for `V(t, x) = e^{-ρ t} ⟨x, P x⟩` solving the algebraic stochastic Riccati
  equation `Aᵀ P + P A + ∑_j C_jᵀ P C_j + Q - S(P)ᵀ R(P)⁻¹ S(P) = ρ P`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

/-! ### General Hilbert-space completion of squares -/

section HilbertCompletion

/-- **General real Hilbert-space completion of squares for LQ control.**
Requires no finite-dimensionality assumption on either state space `H` or control space `U`. -/
lemma hilbert_lq_completion_of_squares
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (R_op : U →L[ℝ] U) (S_op : H →L[ℝ] U) (K_op : H →L[ℝ] U)
    (hR_sym : ∀ u v : U, ⟪R_op u, v⟫_ℝ = ⟪u, R_op v⟫_ℝ)
    (hKS : ∀ x : H, R_op (K_op x) = -S_op x)
    (x : H) (u : U) :
    ⟪u, R_op u⟫_ℝ + 2 * ⟪S_op x, u⟫_ℝ =
      ⟪u - K_op x, R_op (u - K_op x)⟫_ℝ - ⟪K_op x, R_op (K_op x)⟫_ℝ := by
  have h1 : ⟪u - K_op x, R_op (u - K_op x)⟫_ℝ =
      ⟪u, R_op u⟫_ℝ - ⟪u, R_op (K_op x)⟫_ℝ - ⟪K_op x, R_op u⟫_ℝ +
        ⟪K_op x, R_op (K_op x)⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have h2 : ⟪u, R_op (K_op x)⟫_ℝ = -⟪S_op x, u⟫_ℝ := by
    rw [hKS x, inner_neg_right, real_inner_comm]
  have h3 : ⟪K_op x, R_op u⟫_ℝ = -⟪S_op x, u⟫_ℝ := by
    rw [← hR_sym, hKS x, inner_neg_left]
  linarith

end HilbertCompletion

/-! ### Controlled LQ drift, diffusion, cost, and pointwise HJB completion -/

section MultiLQSetup

variable {d k m : ℕ}

/-- Controlled LQ drift `b(t, x, u) = A(t) x + B(t) u`. -/
def stochLQDrift (p : StochLQParams d k m)
    (t : ℝ) (x : MultiState d) (u : MultiState k) : MultiState d :=
  matMulState (p.A t) x + matMulState (p.B t) u

/-- Controlled LQ diffusion `σ_j(t, x, u) = C_j(t) x + D_j(t) u`. -/
def stochLQDiff (p : StochLQParams d k m)
    (t : ℝ) (x : MultiState d) (u : MultiState k) (j : Fin m) : MultiState d :=
  matMulState (p.C j t) x + matMulState (p.D j t) u

/-- Finite-horizon stochastic LQ cost functional:
`J(X, u) = 𝔼[⟨X_T, G X_T⟩] + ∫_{(0, T]} 𝔼[⟨X_s, Q(s) X_s⟩ + ⟨u_s, R(s) u_s⟩] ds`. -/
def stochLQCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : StochLQParams d k m) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → MultiState d) (u : ℝ≥0 → Ω → MultiState k) : ℝ :=
  (∫ ω, lqMatQuad p.G (X T ω) ∂μ) +
    ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, (lqMatQuad (p.Q (s : ℝ)) (X s ω) + lqMatQuad (p.R (s : ℝ)) (u s ω)) ∂μ)
        ∂timeMeasure

private lemma isSymm_of_herm_real {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (h : A.IsHermitian) :
    A.IsSymm := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this

private lemma matMulState_add_mat {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℝ) (x : MultiState c) :
    matMulState (A + B) x = matMulState A x + matMulState B x := by
  ext i
  change ∑ j : Fin c, (A i j + B i j) * x j =
    (∑ j : Fin c, A i j * x j) + ∑ j : Fin c, B i j * x j
  simp_rw [add_mul]; exact Finset.sum_add_distrib

private lemma matMulState_mul {r s c : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (B : Matrix (Fin s) (Fin c) ℝ) (x : MultiState c) :
    matMulState (A * B) x = matMulState A (matMulState B x) := by
  ext i
  simp only [matMulState_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  calc ∑ j : Fin c, ∑ l : Fin s, A i l * B l j * x j
      = ∑ l : Fin s, ∑ j : Fin c, A i l * B l j * x j := Finset.sum_comm
    _ = ∑ l : Fin s, ∑ j : Fin c, A i l * (B l j * x j) :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

private lemma inner_matMulState_transpose {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : MultiState r) (y : MultiState c) :
    ⟪x, matMulState A y⟫_ℝ = ⟪matMulState Aᵀ x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matMulState,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ i : Fin r, ∑ j : Fin c, A i j * y j * x i
      = ∑ j : Fin c, ∑ i : Fin r, A i j * y j * x i := Finset.sum_comm
    _ = ∑ j : Fin c, ∑ i : Fin r, y j * (A i j * x i) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma matQuad_add_mat {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) (x : MultiState r) :
    lqMatQuad (A + B) x = lqMatQuad A x + lqMatQuad B x := by
  simp only [lqMatQuad, matMulState_add_mat, inner_add_right]

private lemma matQuad_neg_mat {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (x : MultiState r) :
    lqMatQuad (-A) x = -lqMatQuad A x := by
  have h : matMulState (-A) x = -matMulState A x := by
    ext i
    change ∑ j : Fin r, (-A i j) * x j = -∑ j : Fin r, A i j * x j
    calc ∑ j : Fin r, (-A i j) * x j
        = ∑ j : Fin r, -(A i j * x j) := Finset.sum_congr rfl fun j _ ↦ neg_mul _ _
      _ = -∑ j : Fin r, A i j * x j := Finset.sum_neg_distrib _
  rw [lqMatQuad, h, inner_neg_right, lqMatQuad]

private lemma matQuad_smul_mat {r : ℕ} (a : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (x : MultiState r) :
    lqMatQuad (a • A) x = a * lqMatQuad A x := by
  have h : matMulState (a • A) x = a • matMulState A x := by
    ext i
    change ∑ j : Fin r, (a * A i j) * x j = a * ∑ j : Fin r, A i j * x j
    simp_rw [mul_assoc]; exact (Finset.mul_sum _ _ _).symm
  rw [lqMatQuad, h, inner_smul_right, lqMatQuad]

/-- **Pointwise LQ Hamilton–Jacobi–Bellman completion-of-squares identity.** -/
lemma stochLQ_pointwise_completion (p : StochLQParams d k m) {t : ℝ} (ht : t ∈ Icc 0 p.T)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm)
    (hR_det : IsUnit (stochR p t P).det)
    (x : MultiState d) (u : MultiState k) :
    lqMatQuad (-(stochRiccatiRHS p t P)) x +
      2 * ⟪matMulState P x, stochLQDrift p t x u⟫_ℝ +
      (∑ j : Fin m, lqMatQuad P (stochLQDiff p t x u j)) +
      (lqMatQuad (p.Q t) x + lqMatQuad (p.R t) u) =
      lqMatQuad (stochR p t P) (u - matMulState (stochGain p t P) x) := by
  have h1 : 2 * ⟪matMulState P x, matMulState (p.A t) x⟫_ℝ =
      lqMatQuad ((p.A t)ᵀ * P + P * p.A t) x := by
    rw [matQuad_add_mat]
    have hl : lqMatQuad ((p.A t)ᵀ * P) x = ⟪matMulState P x, matMulState (p.A t) x⟫_ℝ := by
      rw [lqMatQuad, matMulState_mul, inner_matMulState_transpose, Matrix.transpose_transpose,
        real_inner_comm]
    have hr : lqMatQuad (P * p.A t) x = ⟪matMulState P x, matMulState (p.A t) x⟫_ℝ := by
      rw [lqMatQuad, matMulState_mul, ← matQuad_symm_inner hP x (matMulState (p.A t) x)]
    rw [hl, hr]; ring
  have hdiff_exp : ∑ j : Fin m, lqMatQuad P (stochLQDiff p t x u j) =
      lqMatQuad (∑ j : Fin m, (p.C j t)ᵀ * P * p.C j t) x +
      2 * ⟪matMulState (∑ j : Fin m, (p.D j t)ᵀ * P * p.C j t) x, u⟫_ℝ +
      lqMatQuad (∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t) u := by
    have hterm : ∀ j : Fin m, lqMatQuad P (stochLQDiff p t x u j) =
        lqMatQuad ((p.C j t)ᵀ * P * p.C j t) x +
        2 * ⟪matMulState ((p.D j t)ᵀ * P * p.C j t) x, u⟫_ℝ +
        lqMatQuad ((p.D j t)ᵀ * P * p.D j t) u := fun j ↦ by
      simp only [stochLQDiff, lqMatQuad, inner_add_left, inner_add_right, matMulState_add]
      have hmid := matQuad_symm_inner hP (matMulState (p.C j t) x) (matMulState (p.D j t) u)
      have hc := matQuad_mul_transpose (p.C j t) P x
      have hd := matQuad_mul_transpose (p.D j t) P u
      have hcross : ⟪matMulState (p.D j t) u, matMulState P (matMulState (p.C j t) x)⟫_ℝ =
          ⟪matMulState ((p.D j t)ᵀ * P * p.C j t) x, u⟫_ℝ := by
        rw [real_inner_comm _ (matMulState (p.D j t) u),
          inner_matMulState_transpose (p.D j t) (matMulState P (matMulState (p.C j t) x)) u,
          ← matMulState_mul, ← matMulState_mul, Matrix.mul_assoc]
      simp only [lqMatQuad] at hc hd
      have hmid' : ⟪matMulState P (matMulState (p.C j t) x), matMulState (p.D j t) u⟫_ℝ =
          ⟪matMulState (p.D j t) u, matMulState P (matMulState (p.C j t) x)⟫_ℝ :=
        real_inner_comm _ _
      linarith [hmid, hmid', hc, hd, hcross]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_mat : ∀ {r' c' : ℕ} (M : Fin m → Matrix (Fin r') (Fin c') ℝ) (v : MultiState c'),
        ∑ j : Fin m, matMulState (M j) v = matMulState (∑ j : Fin m, M j) v := fun M v ↦ by
      ext i
      have : ∀ sf : Finset (Fin m), (∑ j ∈ sf, matMulState (M j) v) i =
          ∑ j ∈ sf, (matMulState (M j) v) i := fun sf ↦ by
        induction sf using Finset.induction_on with
        | empty => simp
        | @insert a sf ha ih => simp [Finset.sum_insert ha, ih]
      change (∑ j : Fin m, matMulState (M j) v) i = (matMulState (∑ j : Fin m, M j) v) i
      rw [this]
      simp only [matMulState_apply, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hqsum : ∀ {r' : ℕ} (M : Fin m → Matrix (Fin r') (Fin r') ℝ) (v : MultiState r'),
        ∑ j : Fin m, lqMatQuad (M j) v = lqMatQuad (∑ j : Fin m, M j) v := fun M v ↦ by
      simp only [lqMatQuad, ← hsum_mat, inner_sum]
    rw [hqsum, hqsum, ← sum_inner, hsum_mat]
  have hB_cross : ⟪matMulState P x, matMulState (p.B t) u⟫_ℝ =
      ⟪matMulState ((p.B t)ᵀ * P) x, u⟫_ℝ := by
    rw [inner_matMulState_transpose, ← matMulState_mul]
  have hS_cross : ⟪matMulState (stochS p t P) x, u⟫_ℝ =
      ⟪matMulState ((p.B t)ᵀ * P) x, u⟫_ℝ +
        ⟪matMulState (∑ j : Fin m, (p.D j t)ᵀ * P * p.C j t) x, u⟫_ℝ := by
    rw [stochS, matMulState_add_mat, inner_add_left]
  have hR_sum : lqMatQuad (stochR p t P) u =
      lqMatQuad (p.R t) u + lqMatQuad (∑ j : Fin m, (p.D j t)ᵀ * P * p.D j t) u := by
    rw [stochR, matQuad_add_mat]
  have hRG : stochR p t P * stochGain p t P = -stochS p t P := by
    dsimp only [stochGain]
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR_det,
      Matrix.one_mul]
  have hcomp := hilbert_lq_completion_of_squares
    (matToCLM (stochR p t P)) (matToCLM (stochS p t P)) (matToCLM (stochGain p t P))
    (fun v w ↦ matQuad_symm_inner (stochR_isSymm p ht hP) v w)
    (fun z ↦ by
      change matMulState (stochR p t P) (matMulState (stochGain p t P) z) =
        -matMulState (stochS p t P) z
      rw [← matMulState_mul, hRG]
      ext i
      change ∑ j : Fin d, (-stochS p t P i j) * z j = -∑ j : Fin d, stochS p t P i j * z j
      calc ∑ j : Fin d, (-stochS p t P i j) * z j
          = ∑ j : Fin d, -(stochS p t P i j * z j) := Finset.sum_congr rfl fun j _ ↦ neg_mul _ _
        _ = -∑ j : Fin d, stochS p t P i j * z j := Finset.sum_neg_distrib _)
    x u
  have hKK : ⟪matMulState (stochGain p t P) x,
        matMulState (stochR p t P) (matMulState (stochGain p t P) x)⟫_ℝ =
      lqMatQuad ((stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P) x := by
    have h2 : (stochGain p t P)ᵀ * (stochR p t P * stochGain p t P) =
        (stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P := by
      rw [hRG]
      dsimp only [stochGain]
      rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        stochR_isSymm p ht hP]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [real_inner_comm _ (matMulState (stochGain p t P) x), ← matMulState_mul,
      inner_matMulState_transpose, ← matMulState_mul, h2, lqMatQuad, real_inner_comm]
  have hRHS_neg : lqMatQuad (-(stochRiccatiRHS p t P)) x =
      -lqMatQuad ((p.A t)ᵀ * P + P * p.A t) x -
      lqMatQuad (∑ j : Fin m, (p.C j t)ᵀ * P * p.C j t) x -
      lqMatQuad (p.Q t) x +
      lqMatQuad ((stochS p t P)ᵀ * (stochR p t P)⁻¹ * stochS p t P) x := by
    rw [matQuad_neg_mat, stochRiccatiRHS]
    have hsub : ∀ (A B : Matrix (Fin d) (Fin d) ℝ),
        lqMatQuad (A - B) x = lqMatQuad A x - lqMatQuad B x := fun A B ↦ by
      rw [sub_eq_add_neg, matQuad_add_mat, matQuad_neg_mat]; ring
    rw [hsub, matQuad_add_mat, matQuad_add_mat]; ring
  simp only [matToCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at hcomp
  simp only [lqMatQuad] at h1 hdiff_exp hR_sum hRHS_neg hKK ⊢
  rw [stochLQDrift, inner_add_right, hB_cross, hdiff_exp, hRHS_neg]
  linarith [h1, hS_cross, hR_sum, hcomp, hKK]

end MultiLQSetup

/-! ### Finite-horizon and discounted stochastic LQ theorems (`16.18`) -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d k m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Clamp a real time `t` into `[0, T]`. -/
def clampT (T t : ℝ) : ℝ := max 0 (min t T)

lemma clampT_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampT T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clampT_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : clampT T t = t := by
  simp [clampT, min_eq_left ht.2, max_eq_right ht.1]

lemma continuous_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma continuous_mat_comp_clampT {r c : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → Matrix (Fin r) (Fin c) ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Continuous (fun t : ℝ ↦ f (clampT T t)) :=
  hf.comp_continuous (continuous_clampT T) (clampT_mem hT)

private lemma measurable_fst_predictable_gen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) :
    Measurable[ℱ.predictable, inferInstance] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioi ℝ≥0]
  refine measurable_generateFrom fun s hs ↦ ?_
  rcases hs with ⟨a, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    (Or.inr ⟨a, Set.univ, MeasurableSet.univ, by ext p; simp⟩)

private lemma continuous_matMulState_clamp {X : Type*} [TopologicalSpace X] {r c : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {M : ℝ → Matrix (Fin r) (Fin c) ℝ} (hM : ContinuousOn M (Icc 0 T))
    {t : X → ℝ≥0} (ht : Continuous t) {v : X → MultiState c} (hv : Continuous v) :
    Continuous (fun q : X ↦ matMulState (M (clampT T (t q : ℝ))) (v q)) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_mat_entry i j).comp
        ((continuous_mat_comp_clampT hT hM).comp (NNReal.continuous_coe.comp ht))).mul
        ((EuclideanSpace.proj j).continuous.comp hv)).congr fun _ ↦ rfl)

private lemma continuous_matQuad_clamp {X : Type*} [TopologicalSpace X] {r : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {M : ℝ → Matrix (Fin r) (Fin r) ℝ} (hM : ContinuousOn M (Icc 0 T))
    {t : X → ℝ≥0} (ht : Continuous t) {v : X → MultiState r} (hv : Continuous v) :
    Continuous (fun q : X ↦ lqMatQuad (M (clampT T (t q : ℝ))) (v q)) :=
  hv.inner (continuous_matMulState_clamp hT hM ht hv)

lemma stronglyMeasurable_matMulState_pred {r c : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ → Matrix (Fin r) (Fin c) ℝ} (hM : ContinuousOn M (Icc 0 T))
    {Y : ℝ≥0 → Ω → MultiState c} (hY : IsStronglyPredictable ℱ Y) :
    StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ matMulState (M (clampT T (z.1 : ℝ))) (Y z.1 z.2)) :=
  (continuous_matMulState_clamp hT hM continuous_fst continuous_snd
    ).stronglyMeasurable.comp_measurable
    ((measurable_fst_predictable_gen ℱ).prodMk hY.measurable)

/-- Construct a closed-loop `NonautonomousMultiSDEData` for any continuous feedback gain
`K : ℝ → Matrix (Fin k) (Fin d) ℝ` on `[0, p.T]`. -/
def stochLQFeedbackSDEData (p : StochLQParams d k m)
    (K : ℝ → Matrix (Fin k) (Fin d) ℝ) (hK : ContinuousOn K (Icc 0 p.T)) :
    NonautonomousMultiSDEData ℱ μ d m :=
  let Ac := fun s ↦ p.A s + p.B s * K s
  let Cc := fun j s ↦ p.C j s + p.D j s * K s
  have hAc : ContinuousOn Ac (Icc 0 p.T) := p.hA.add (continuousOn_mat_mul p.hB hK)
  have hCc : ∀ j, ContinuousOn (Cc j) (Icc 0 p.T) := fun j ↦
    (p.hC j).add (continuousOn_mat_mul (p.hD j) hK)
  let MA := (frobNorm_bound_on_Icc hAc).choose
  let hMA_spec := (frobNorm_bound_on_Icc hAc).choose_spec
  let MC : Fin m → ℝ := fun j ↦ (frobNorm_bound_on_Icc (hCc j)).choose
  let hMC_spec : ∀ j, 0 ≤ MC j ∧ ∀ s ∈ Icc 0 p.T, frobNorm (Cc j s) ≤ MC j :=
    fun j ↦ (frobNorm_bound_on_Icc (hCc j)).choose_spec
  let MC_sum : ℝ := ∑ j : Fin m, MC j
  { drift := fun t _ x ↦ matMulState (Ac (clampT p.T (t : ℝ))) x
    diff := fun t _ x j ↦ matMulState (Cc j (clampT p.T (t : ℝ))) x
    driftLip := Real.toNNReal MA
    diffLip := Real.toNNReal MC_sum
    drift_lipschitz := fun t _ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← matMulState_sub, Real.coe_toNNReal _ hMA_spec.1]
      exact (matMulState_norm_le _ _).trans
        (mul_le_mul_of_nonneg_right (hMA_spec.2 _ (clampT_mem p.hT _)) (norm_nonneg _))
    diff_lipschitz := fun t _ j ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← matMulState_sub,
        Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ (hMC_spec i).1)]
      have hj : MC j ≤ MC_sum := Finset.single_le_sum (fun i _ ↦ (hMC_spec i).1) (Finset.mem_univ j)
      exact (matMulState_norm_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hMC_spec j).2 _ (clampT_mem p.hT _) |>.trans hj)
          (norm_nonneg _))
    drift_predictable := fun hX ↦ stronglyMeasurable_matMulState_pred p.hT hAc hX
    diff_predictable := fun hX j ↦ stronglyMeasurable_matMulState_pred p.hT (hCc j) hX
    drift_zero_memLp := fun _ ↦ by
      simp only [matMulState_zero]; exact memLp_const (0 : MultiState d)
    diff_zero_memLp := fun _ _ ↦ by
      simp only [matMulState_zero]; exact memLp_const (0 : MultiState d) }

private lemma continuous_multiControlledGenerator_quad
    (p : StochLQParams d k m) (F : MultiItoSmoothData d) :
    Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦
      multiControlledGenerator
        (fun s x u ↦ matMulState (p.A (clampT p.T s)) x + matMulState (p.B (clampT p.T s)) u)
        (fun s x u j ↦ matMulState (p.C j (clampT p.T s)) x +
          matMulState (p.D j (clampT p.T s)) u)
        F (q.1.1 : ℝ) q.1.2 q.2) := by
  have ht_c : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦ (q.1.1 : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_fst.comp continuous_fst)
  have hx_c : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦ q.1.2) :=
    continuous_snd.comp continuous_fst
  have hu_c : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦ q.2) := continuous_snd
  have hmat_c : ∀ {r c : ℕ} (M : ℝ → Matrix (Fin r) (Fin c) ℝ)
      (hM : ContinuousOn M (Icc 0 p.T))
      (v : (ℝ≥0 × MultiState d) × MultiState k → MultiState c) (hv : Continuous v),
      Continuous (fun q ↦ matMulState (M (clampT p.T (q.1.1 : ℝ))) (v q)) := fun M hM v hv ↦
    continuous_matMulState_clamp p.hT hM (continuous_fst.comp continuous_fst) hv
  have hb_c := (hmat_c p.A p.hA _ hx_c).add (hmat_c p.B p.hB _ hu_c)
  have hσ_c : ∀ j : Fin m, Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦
      matMulState (p.C j (clampT p.T (q.1.1 : ℝ))) q.1.2 +
        matMulState (p.D j (clampT p.T (q.1.1 : ℝ))) q.2) := fun j ↦
    (hmat_c (p.C j) (p.hC j) _ hx_c).add (hmat_c (p.D j) (p.hD j) _ hu_c)
  have hft_c : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦
      F.ft (q.1.1 : ℝ) q.1.2) :=
    F.continuous_ft.comp (ht_c.prodMk hx_c)
  have hfx_c : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦ F.fx (q.1.1 : ℝ) q.1.2
      (matMulState (p.A (clampT p.T (q.1.1 : ℝ))) q.1.2 +
        matMulState (p.B (clampT p.T (q.1.1 : ℝ))) q.2)) :=
    (F.continuous_fx.comp (ht_c.prodMk hx_c)).clm_apply hb_c
  have hfxx_c : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦
      (1 / 2 : ℝ) * Matrix.trace
        (F.hessianMatrix (q.1.1 : ℝ) q.1.2 *
          (multiDiffMat (fun s x u j ↦ matMulState (p.C j (clampT p.T s)) x +
              matMulState (p.D j (clampT p.T s)) u) (q.1.1 : ℝ) q.1.2 q.2 *
            (multiDiffMat (fun s x u j ↦ matMulState (p.C j (clampT p.T s)) x +
              matMulState (p.D j (clampT p.T s)) u) (q.1.1 : ℝ) q.1.2 q.2)ᵀ))) := by
    simp only [Matrix.trace, Matrix.diag]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦ ?_)
    have hdiag : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦
        ∑ c : Fin d, F.hessianMatrix (q.1.1 : ℝ) q.1.2 r c *
          (∑ j : Fin m,
            (matMulState (p.C j (clampT p.T (q.1.1 : ℝ))) q.1.2 +
              matMulState (p.D j (clampT p.T (q.1.1 : ℝ))) q.2) c *
            (matMulState (p.C j (clampT p.T (q.1.1 : ℝ))) q.1.2 +
              matMulState (p.D j (clampT p.T (q.1.1 : ℝ))) q.2) r)) :=
      continuous_finsetSum Finset.univ fun c _ ↦
        (((F.continuous_fxx.comp (ht_c.prodMk hx_c)).clm_apply continuous_const).clm_apply
          continuous_const).mul
          (continuous_finsetSum Finset.univ fun j _ ↦
            ((EuclideanSpace.proj c).continuous.comp (hσ_c j)).mul
              ((EuclideanSpace.proj r).continuous.comp (hσ_c j)))
    exact hdiag.congr fun q ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, multiDiffMat, Matrix.of_apply]
  exact (hft_c.add hfx_c).add hfxx_c

omit [IsProbabilityMeasure μ] in
lemma integrable_sq_of_memLp_trim {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} {Y : ℝ≥0 → Ω → E}
    (hY_pred : IsStronglyPredictable ℱ Y)
    (hY_mem : MemLp (Function.uncurry Y) 2 (trimMeasureT (μ := μ) T ℱ)) :
    Integrable (fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) := by
  have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ ^ 2) :=
    hY_pred.norm.pow 2
  refine ⟨(hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← lintegral_trim ℱ.predictable_le_prod hsm.measurable.ennreal_ofReal]
  have h := hY_mem.norm.integrable_sq.2
  have heq : (∫⁻ z, ‖‖Function.uncurry Y z‖ ^ 2‖ₑ ∂trimMeasureT (μ := μ) T ℱ) =
      ∫⁻ z, ENNReal.ofReal (‖Y z.1 z.2‖ ^ 2) ∂trimMeasureT (μ := μ) T ℱ :=
    lintegral_congr fun z ↦ by
      change ‖‖Y z.1 z.2‖ ^ 2‖ₑ = ENNReal.ofReal (‖Y z.1 z.2‖ ^ 2)
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [HasFiniteIntegral, heq] at h
  exact h

/-- Helper: `L²` integrability of `X` and `u` yields `L¹` integrability on `(timeMeasureT T).prod μ`
for quadratic expressions bounded by `C * (‖x‖² + ‖u‖²)`. -/
lemma integrable_prod_of_quad_bound
    {T : ℝ≥0} {X : ℝ≥0 → Ω → MultiState d} {u : ℝ≥0 → Ω → MultiState k}
    (hX_pred : IsStronglyPredictable ℱ X) (hu_pred : IsStronglyPredictable ℱ u)
    (hX_mem : MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T ℱ))
    (hu_mem : MemLp (Function.uncurry u) 2 (trimMeasureT (μ := μ) T ℱ))
    {f : ℝ≥0 × Ω → ℝ} (hf_pred : StronglyMeasurable[ℱ.predictable] f)
    {C : ℝ} (hbd : ∀ z, z.1 ≤ T → |f z| ≤ C * (‖X z.1 z.2‖ ^ 2 + ‖u z.1 z.2‖ ^ 2)) :
    Integrable f ((timeMeasureT T).prod μ) := by
  have hX_sq := integrable_sq_of_memLp_trim hX_pred hX_mem
  have hu_sq := integrable_sq_of_memLp_trim hu_pred hu_mem
  have hdom : Integrable (fun z : ℝ≥0 × Ω ↦ C * (‖X z.1 z.2‖ ^ 2 + ‖u z.1 z.2‖ ^ 2))
      ((timeMeasureT T).prod μ) := (hX_sq.add hu_sq).const_mul C
  refine hdom.mono' (hf_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  rw [Real.norm_eq_abs]
  exact hbd z hz.2

/-- **16.18 Quadratic controlled Dynkin formula for linear multiplicative-noise SDEs.**
Applies `multi_sde_dynkin_trace` to the `C²` quintic radial cutoff `quadCutoffData`
for `V(t, x) = ⟨x, P(t) x⟩` and passes `R → ∞` by dominated convergence using `X, u ∈ L²`. -/
lemma stochLQ_dynkin_quad
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (p : StochLQParams d k m) (T : ℝ≥0) (hTp : (T : ℝ) = p.T)
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (hP : IsStochRiccatiSolution p P)
    {u : ℝ≥0 → Ω → MultiState k}
    (hu_pred : IsStronglyPredictable ℱ u)
    (hu_mem : MemLp (Function.uncurry u) 2 (trimMeasureT (μ := μ) T ℱ))
    (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hS_drift : ∀ s ω, s ≤ T → S.drift s ω (X s ω) = stochLQDrift p (s : ℝ) (X s ω) (u s ω))
    (hS_diff : ∀ s ω j, s ≤ T → S.diff s ω (X s ω) j = stochLQDiff p (s : ℝ) (X s ω) (u s ω) j)
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) :
    (∫ ω, lqMatQuad p.G (X T ω) ∂μ) =
      (∫ ω, lqMatQuad (P 0) (X₀ ω) ∂μ) +
        ∫ s in Set.Ioc (0 : ℝ≥0) T,
          (∫ ω, (lqMatQuad (-(stochRiccatiRHS p (s : ℝ) (P (s : ℝ)))) (X s ω) +
            2 * ⟪matMulState (P (s : ℝ)) (X s ω), stochLQDrift p (s : ℝ) (X s ω) (u s ω)⟫_ℝ +
            ∑ j : Fin m, lqMatQuad (P (s : ℝ)) (stochLQDiff p (s : ℝ) (X s ω) (u s ω) j)) ∂μ)
          ∂timeMeasure := by
  by_cases hT0 : p.T = 0
  · have hT_zero : T = 0 := by exact_mod_cast (hTp.trans hT0)
    subst hT_zero
    have hP0 : P 0 = p.G := by rw [← hT0]; exact hP.terminal
    have hX0_ae : X 0 =ᵐ[μ] X₀ := by
      filter_upwards [hX.equation] with ω hω
      simpa only [multiItoProcess, multiDriftProcess_zero, multiItoIntegralAt_zero, add_zero]
        using hω 0 le_rfl
    rw [hP0, integral_congr_ae (hX0_ae.mono fun ω h ↦ by rw [h])]
    simp only [Set.Ioc_self, setIntegral_empty, add_zero]
  · have hT_pos : 0 < p.T := lt_of_le_of_ne p.hT (Ne.symm hT0)
    let P' : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ -(stochRiccatiRHS p t (P t))
    have hP'c : ContinuousOn P' (Icc 0 p.T) :=
      (continuousOn_stochRiccatiRHS p hP.continuousOn hP.posSemidef).neg
    have hder : ∀ t ∈ Icc 0 p.T, MatHasDerivWithinAt P (P' t) (Icc 0 p.T) t :=
      fun _ ht ↦ hP.matHasDerivWithinAt ht
    have hExt_sym : ∀ t : ℝ, (matExt p.T P P' t).IsSymm := fun t ↦ by
      unfold matExt
      have hsym_lin : ∀ (a : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
          A.IsSymm → B.IsSymm → (A + a • B).IsSymm := fun a A B hA hB ↦ by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hA.apply i j, hB.apply i j]
      have hP's : ∀ s ∈ Icc 0 p.T, (P' s).IsSymm := fun s hs ↦ by
        dsimp only [P', stochRiccatiRHS]
        have hPs : (P s).IsSymm := isSymm_of_herm_real (hP.posSemidef s hs).1
        have hQs : (p.Q s).IsSymm := isSymm_of_herm_real (p.hQ_psd s hs).1
        have hRs : (stochR p s (P s))ᵀ = stochR p s (P s) := stochR_isSymm p hs hPs
        ext i j
        have hT : (-((p.A s)ᵀ * P s + P s * p.A s +
            (∑ l : Fin m, (p.C l s)ᵀ * P s * p.C l s) + p.Q s -
            (stochS p s (P s))ᵀ * (stochR p s (P s))⁻¹ * stochS p s (P s)))ᵀ =
            -((p.A s)ᵀ * P s + P s * p.A s +
              (∑ l : Fin m, (p.C l s)ᵀ * P s * p.C l s) + p.Q s -
              (stochS p s (P s))ᵀ * (stochR p s (P s))⁻¹ * stochS p s (P s)) := by
          have hsum_t : (∑ l : Fin m, (p.C l s)ᵀ * P s * p.C l s)ᵀ =
              ∑ l : Fin m, (p.C l s)ᵀ * P s * p.C l s := by
            rw [Matrix.transpose_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPs.eq, Matrix.mul_assoc]
          have hquad_t : ((stochS p s (P s))ᵀ * (stochR p s (P s))⁻¹ * stochS p s (P s))ᵀ =
              (stochS p s (P s))ᵀ * (stochR p s (P s))⁻¹ * stochS p s (P s) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.transpose_nonsing_inv, hRs, Matrix.mul_assoc]
          simp only [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_add,
            Matrix.transpose_mul, Matrix.transpose_transpose, hPs.eq, hQs.eq, hsum_t, hquad_t]
          rw [add_comm ((P s) * p.A s)]
        exact congrFun (congrFun hT i) j
      split_ifs
      · ext i j
        have h1 := hsym_lin t (P 0) (P' 0)
          (isSymm_of_herm_real (hP.posSemidef 0 ⟨le_rfl, p.hT⟩).1)
          (hP's 0 ⟨le_rfl, p.hT⟩)
        simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, h1.apply i j]
      · ext i j
        have h1 := hsym_lin (t - p.T) (P p.T) (P' p.T)
          (isSymm_of_herm_real (hP.posSemidef p.T ⟨p.hT, le_rfl⟩).1)
          (hP's p.T ⟨p.hT, le_rfl⟩)
        simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, h1.apply i j]
      · exact isSymm_of_herm_real (hP.posSemidef t ⟨by linarith, by linarith⟩).1
    obtain ⟨hEc, hE'c, M, hM_nn, hM⟩ := matExt_norm_bound p.hT hP.continuousOn hP'c
    have hE_der : ∀ t i j, HasDerivAt (fun u ↦ matExt p.T P P' u i j) (matExt' p.T P P' t i j) t :=
      matExt_hasDerivAt hT_pos hder
    let F : ℕ → MultiItoSmoothData d := fun n ↦
      quadCutoffData hExt_sym hEc hE'c hE_der hM_nn hM (R := (n : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let bc := fun s x u ↦ matMulState (p.A (clampT p.T s)) x + matMulState (p.B (clampT p.T s)) u
    let σc := fun s x u j ↦
      matMulState (p.C j (clampT p.T s)) x + matMulState (p.D j (clampT p.T s)) u
    obtain ⟨MA, hMA_nn, hMA⟩ := frobNorm_bound_on_Icc p.hA
    obtain ⟨MB, hMB_nn, hMB⟩ := frobNorm_bound_on_Icc p.hB
    have hMC_ex : ∀ j, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 p.T, frobNorm (p.C j s) ≤ B :=
      fun j ↦ frobNorm_bound_on_Icc (p.hC j)
    have hMD_ex : ∀ j, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 p.T, frobNorm (p.D j s) ≤ B :=
      fun j ↦ frobNorm_bound_on_Icc (p.hD j)
    choose MC hMC_nn hMC using hMC_ex
    choose MD hMD_nn hMD using hMD_ex
    let Cb : ℝ := 10 * M * (MA + MB + 1)
    let Cσ : ℝ := 1000 * M * ((∑ j : Fin m, (MC j ^ 2 + MD j ^ 2)) + 1)
    let C_dom : ℝ := M + Cb + Cσ
    have hFn_lim : ∀ (t : ℝ) (x : MultiState d),
        Tendsto (fun n : ℕ ↦ (F n).f t x) atTop (𝓝 (lqMatQuad (matExt p.T P P' t) x)) := fun t x ↦
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hr1 : ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖x‖).trans (by
            exact_mod_cast (Nat.le_succ_of_le hn))
          nlinarith [norm_nonneg x]
        simp [F, quadCutoffData, cutC2, hr1])
    have hFn_bd : ∀ n t x, |(F n).f t x| ≤ M * ‖x‖ ^ 2 := fun n t x ↦ by
      have hb := cutC2_bounds (‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)
      dsimp only [F, quadCutoffData]
      rw [abs_mul, abs_of_nonneg hb.1]
      exact (mul_le_mul hb.2.1 ((matQuad_abs_le _ _).trans
        (mul_le_mul_of_nonneg_right (hM t).1 (sq_nonneg _)))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hXT_mem : MemLp (X T) 2 μ :=
      (multiItoProcess_memLp hW T hX₀_mem bZ HZ le_rfl).ae_eq
        (hX.equation.mono fun ω hω ↦ (hω T le_rfl).symm)
    have hLHS_lim : Tendsto (fun n ↦ ∫ ω, (F n).f (T : ℝ) (X T ω) ∂μ) atTop
        (𝓝 (∫ ω, lqMatQuad p.G (X T ω) ∂μ)) := by
      have hG_eq : matExt p.T P P' (T : ℝ) = p.G := by
        rw [hTp, matExt_eq_on p.hT P P' ⟨p.hT, le_rfl⟩, hP.terminal]
      rw [← hG_eq]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ M * ‖X T ω‖ ^ 2)
        (fun n ↦ (((F n).continuous_f.comp (continuous_const.prodMk continuous_id)
          |>.stronglyMeasurable.comp_measurable
            ((hX.predictable.stronglyAdapted T).mono (ℱ.le T)).measurable)).aestronglyMeasurable)
        ((hXT_mem.norm.integrable_sq).const_mul M)
        (fun n ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hFn_bd n _ _)
        (ae_of_all _ fun ω ↦ hFn_lim _ _)
    have hRHS0_lim : Tendsto (fun n ↦ ∫ ω, (F n).f 0 (X₀ ω) ∂μ) atTop
        (𝓝 (∫ ω, lqMatQuad (P 0) (X₀ ω) ∂μ)) := by
      rw [← matExt_eq_on p.hT P P' ⟨le_rfl, p.hT⟩]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ M * ‖X₀ ω‖ ^ 2)
        (fun n ↦ (((F n).continuous_f.comp (continuous_const.prodMk continuous_id)
          |>.stronglyMeasurable.comp_measurable
            (hX₀.mono (ℱ.le 0)).measurable)).aestronglyMeasurable)
        ((hX₀_mem.norm.integrable_sq).const_mul M)
        (fun n ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hFn_bd n _ _)
        (ae_of_all _ fun ω ↦ hFn_lim _ _)
    let g_lim : ℝ → MultiState d → MultiState k → ℝ := fun s x u ↦
      lqMatQuad (-(stochRiccatiRHS p s (P s))) x +
        2 * ⟪matMulState (P s) x, stochLQDrift p s x u⟫_ℝ +
        ∑ j : Fin m, lqMatQuad (P s) (stochLQDiff p s x u j)
    have hgen_lim : ∀ s ∈ Icc 0 p.T, ∀ x u,
        Tendsto (fun n : ℕ ↦ multiControlledGenerator (stochLQDrift p) (stochLQDiff p)
          (F n) s x u) atTop (𝓝 (g_lim s x u)) := fun s hs x u ↦
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hr1 : ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖x‖).trans (by
            exact_mod_cast (Nat.le_succ_of_le hn))
          nlinarith [norm_nonneg x]
        have hPs : (P s).IsSymm := isSymm_of_herm_real (hP.posSemidef s hs).1
        have hheq : (F n).hessianMatrix s x = (2 : ℝ) • P s := by
          ext r c
          simp only [MultiItoSmoothData.hessianMatrix, F, quadCutoffData, cutC2, cutC2', cutC2'',
            hr1, ↓reduceIte, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
            smul_apply, ContinuousLinearMap.comp_apply, innerBL_apply, matToCLM,
            LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            matExt_eq_on p.hT P P' hs, zero_mul, one_mul, zero_smul, add_zero]
          have hbasis : ⟪matMulState (P s) (basisVec d r), basisVec d c⟫_ℝ = P s c r := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
              matMulState_apply, basisVec]
          rw [hbasis, hPs.apply r c]
        dsimp only [multiControlledGenerator, g_lim]
        rw [hheq]
        simp only [F, quadCutoffData, cutC2, cutC2', hr1, ↓reduceIte, one_mul,
          zero_mul, zero_smul, add_zero, smul_apply, innerBL_apply, smul_eq_mul,
          matExt_eq_on p.hT P P' hs, matExt'_eq_on p.hT P P' hs, P']
        congr 1
        exact (matQuad_trace_eq_symm hPs (stochLQDiff p s x u)).symm)
    have hgen_bd : ∀ n s, s ∈ Icc 0 p.T → ∀ x u,
        |multiControlledGenerator bc σc (F n) s x u| ≤ C_dom * (‖x‖ ^ 2 + ‖u‖ ^ 2) :=
      fun n s hs x u ↦ by
        simp only [multiControlledGenerator, bc, σc, clampT_eq hs]
        let Rn : ℝ := (n : ℝ) + 1
        have hRn1 : 1 ≤ Rn := by dsimp [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
        by_cases hfar : 2 * Rn ^ 2 ≤ ‖x‖ ^ 2
        · have hr2 : 2 ≤ ‖x‖ ^ 2 / Rn ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hfar
          have hr1 : ¬(‖x‖ ^ 2 / Rn ^ 2 ≤ 1) := by linarith
          have hf0 : (F n).ft s x = 0 := by
            dsimp only [F, quadCutoffData, cutC2]
            rw [ite_eq_right hr1, ite_eq_left hr2, zero_mul]
          have hfx0 : (F n).fx s x = 0 := by
            dsimp only [F, quadCutoffData, cutC2, cutC2']
            rw [ite_eq_right hr1, ite_eq_left hr2, ite_eq_right hr1, ite_eq_left hr2]
            simp only [zero_mul, zero_smul, add_zero]
          have hfxx0 : (F n).hessianMatrix s x = 0 := by
            ext r c
            dsimp only [MultiItoSmoothData.hessianMatrix, F, quadCutoffData,
              cutC2, cutC2', cutC2'']
            rw [ite_eq_right hr1, ite_eq_left hr2, ite_eq_right hr1, ite_eq_left hr2,
              ite_eq_right hr1, ite_eq_left hr2]
            simp only [zero_mul, zero_smul, add_zero, zero_apply,
              Matrix.of_apply, Matrix.zero_apply]
          simp only [hf0, hfx0, hfxx0, zero_apply,
            Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero, abs_zero]
          exact mul_nonneg (by dsimp [C_dom, Cb, Cσ]; positivity) (by positivity)
        · push Not at hfar
          have hb := cutC2_bounds (‖x‖ ^ 2 / Rn ^ 2)
          have h1 : |(F n).ft s x| ≤ M * ‖x‖ ^ 2 := by
            dsimp only [F, quadCutoffData]
            rw [abs_mul, abs_of_nonneg hb.1]
            exact (mul_le_mul hb.2.1 ((matQuad_abs_le _ _).trans
              (mul_le_mul_of_nonneg_right (hM s).2 (sq_nonneg _)))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hbn : ‖matMulState (p.A s) x + matMulState (p.B s) u‖ ≤ MA * ‖x‖ + MB * ‖u‖ :=
            (norm_add_le _ _).trans (add_le_add
              ((matMulState_norm_le _ _).trans
                (mul_le_mul_of_nonneg_right (hMA s hs) (norm_nonneg _)))
              ((matMulState_norm_le _ _).trans
                (mul_le_mul_of_nonneg_right (hMB s hs) (norm_nonneg _))))
          have hfx_n : ‖(F n).fx s x‖ ≤ 10 * M * ‖x‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            dsimp only [F, quadCutoffData]
            simp only [add_apply, smul_apply, innerBL_apply, smul_eq_mul, Real.norm_eq_abs]
            have hpx := (matMulState_norm_le (matExt p.T P P' s) x).trans
              (mul_le_mul_of_nonneg_right (hM s).1 (norm_nonneg x))
            have hq := (matQuad_abs_le (matExt p.T P P' s) x).trans
              (mul_le_mul_of_nonneg_right (hM s).1 (sq_nonneg _))
            have hdiv1 : ‖x‖ ^ 2 / Rn ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
            have ha1 : |cutC2 (‖x‖ ^ 2 / Rn ^ 2) * 2 * ⟪matMulState (matExt p.T P P' s) x, v⟫_ℝ| ≤
                2 * M * ‖x‖ * ‖v‖ := by
              rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              calc _ ≤ 1 * 2 * (‖matMulState (matExt p.T P P' s) x‖ * ‖v‖) := by
                    gcongr
                    · exact hb.2.1
                    · exact abs_real_inner_le_norm _ _
                _ ≤ 2 * M * ‖x‖ * ‖v‖ := by nlinarith [norm_nonneg v]
            have ha2 : |cutC2' (‖x‖ ^ 2 / Rn ^ 2) * (2 / Rn ^ 2) * lqMatQuad (matExt p.T P P' s) x *
                  ⟪x, v⟫_ℝ| ≤ 8 * M * ‖x‖ * ‖v‖ := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Rn ^ 2)]
              calc _ ≤ 2 * (2 / Rn ^ 2) * (M * ‖x‖ ^ 2) * (‖x‖ * ‖v‖) := by
                    gcongr
                    · exact hb.2.2.1
                    · exact abs_real_inner_le_norm x v
                _ = 4 * M * (‖x‖ ^ 2 / Rn ^ 2) * (‖x‖ * ‖v‖) := by ring
                _ ≤ 8 * M * ‖x‖ * ‖v‖ := by
                    have hxv : 0 ≤ M * (‖x‖ * ‖v‖) := by positivity
                    nlinarith
            exact (abs_add_le _ _).trans (by linarith)
          have h2 : |(F n).fx s x (matMulState (p.A s) x + matMulState (p.B s) u)| ≤
              Cb * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
            calc _ ≤ ‖(F n).fx s x‖ * ‖matMulState (p.A s) x + matMulState (p.B s) u‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (10 * M * ‖x‖) * (MA * ‖x‖ + MB * ‖u‖) :=
                  mul_le_mul hfx_n hbn (norm_nonneg _) (by positivity)
              _ ≤ Cb * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
                  have hMBx : 2 * ‖x‖ * ‖u‖ ≤ ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
                    nlinarith [sq_nonneg (‖x‖ - ‖u‖)]
                  have h1 : ‖x‖ * ‖u‖ ≤ ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
                    linarith [sq_nonneg ‖x‖, sq_nonneg ‖u‖]
                  have h2 : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖u‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
                  calc (10 * M * ‖x‖) * (MA * ‖x‖ + MB * ‖u‖)
                      = 10 * M * MA * ‖x‖ ^ 2 + 10 * M * MB * (‖x‖ * ‖u‖) := by ring
                    _ ≤ 10 * M * MA * (‖x‖ ^ 2 + ‖u‖ ^ 2) +
                        10 * M * MB * (‖x‖ ^ 2 + ‖u‖ ^ 2) :=
                        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
                          (mul_le_mul_of_nonneg_left h1 (by positivity))
                    _ = 10 * M * (MA + MB) * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by ring
                    _ ≤ Cb * (‖x‖ ^ 2 + ‖u‖ ^ 2) :=
                        mul_le_mul_of_nonneg_right (by dsimp [Cb]; linarith) (by positivity)
          have h3 : |(1 / 2 : ℝ) * Matrix.trace ((F n).hessianMatrix s x *
                (multiDiffMat (stochLQDiff p) s x u * (multiDiffMat (stochLQDiff p) s x u)ᵀ))| ≤
              Cσ * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
            have hsig_sq : ∀ j : Fin m, ‖stochLQDiff p s x u j‖ ^ 2 ≤
                2 * (MC j ^ 2 + MD j ^ 2) * (‖x‖ ^ 2 + ‖u‖ ^ 2) := fun j ↦ by
              have h := (norm_add_le (matMulState (p.C j s) x) (matMulState (p.D j s) u)).trans
                (add_le_add ((matMulState_norm_le _ _).trans
                    (mul_le_mul_of_nonneg_right (hMC j s hs) (norm_nonneg _)))
                  ((matMulState_norm_le _ _).trans
                    (mul_le_mul_of_nonneg_right (hMD j s hs) (norm_nonneg _))))
              have hsq : ‖stochLQDiff p s x u j‖ ^ 2 ≤ (MC j * ‖x‖ + MD j * ‖u‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h 2
              nlinarith [sq_nonneg (MC j * ‖x‖ - MD j * ‖u‖), sq_nonneg (MC j), sq_nonneg (MD j),
                sq_nonneg ‖x‖, sq_nonneg ‖u‖]
            have htr_le : |(1 / 2 : ℝ) * Matrix.trace ((F n).hessianMatrix s x *
                (multiDiffMat (stochLQDiff p) s x u * (multiDiffMat (stochLQDiff p) s x u)ᵀ))| ≤
                (1 / 2 : ℝ) * ∑ j : Fin m, ‖(F n).fxx s x‖ * ‖stochLQDiff p s x u j‖ ^ 2 := by
              have htr_eq : Matrix.trace ((F n).hessianMatrix s x *
                  (multiDiffMat (stochLQDiff p) s x u * (multiDiffMat (stochLQDiff p) s x u)ᵀ)) =
                  ∑ j : Fin m, (F n).fxx s x (stochLQDiff p s x u j) (stochLQDiff p s x u j) := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
                  multiDiffMat, Matrix.of_apply, MultiItoSmoothData.hessianMatrix,
                  Finset.mul_sum]
                trans ∑ r : Fin d, ∑ j : Fin m, ∑ c : Fin d,
                    (F n).fxx s x (basisVec d r) (basisVec d c) *
                      (stochLQDiff p s x u j c * stochLQDiff p s x u j r)
                · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hsum_b : ∀ v : MultiState d, ∑ a : Fin d, v a • basisVec d a = v :=
                  fun v ↦ by
                  ext r
                  have : ∀ sf : Finset (Fin d), (∑ a ∈ sf, v a • basisVec d a) r =
                      ∑ a ∈ sf, v a * basisVec d a r := fun sf ↦ by
                    induction sf using Finset.induction_on with
                    | empty => simp
                    | @insert a sf ha ih => simp [Finset.sum_insert ha, ih]
                  change (∑ a : Fin d, v a • basisVec d a) r = v r
                  rw [this]; simp [basisVec]
                conv_rhs => rw [← hsum_b (stochLQDiff p s x u j)]
                simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
              rw [htr_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                calc _ ≤ ‖(F n).fxx s x (stochLQDiff p s x u j)‖ * ‖stochLQDiff p s x u j‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (‖(F n).fxx s x‖ * ‖stochLQDiff p s x u j‖) * ‖stochLQDiff p s x u j‖ :=
                      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                  _ = ‖(F n).fxx s x‖ * ‖stochLQDiff p s x u j‖ ^ 2 := by ring)
            have hfxx_unif := quadCutoffData_fxx_unif_bound hExt_sym hEc hE'c hE_der hM_nn hM
              (R := Rn) hRn1 s x
            have hsum_nn : 0 ≤ ∑ j : Fin m, (MC j ^ 2 + MD j ^ 2) :=
              Finset.sum_nonneg fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
            exact htr_le.trans (by
              calc (1 / 2 : ℝ) * ∑ j : Fin m, ‖(F n).fxx s x‖ * ‖stochLQDiff p s x u j‖ ^ 2
                  ≤ (1 / 2 : ℝ) * ∑ j : Fin m,
                      (202 * M) * (2 * (MC j ^ 2 + MD j ^ 2) * (‖x‖ ^ 2 + ‖u‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
                      mul_le_mul hfxx_unif (hsig_sq j) (sq_nonneg _) (by positivity))
                      (by norm_num)
                _ = (202 * M * ∑ j : Fin m, (MC j ^ 2 + MD j ^ 2)) * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
                    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
                _ ≤ Cσ * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
                    dsimp [Cσ]
                    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
          have htri := (abs_add_le
            ((F n).ft s x + (F n).fx s x (matMulState (p.A s) x + matMulState (p.B s) u))
            ((1 / 2 : ℝ) * Matrix.trace ((F n).hessianMatrix s x *
              (multiDiffMat (stochLQDiff p) s x u * (multiDiffMat (stochLQDiff p) s x u)ᵀ)))).trans
            (add_le_add (abs_add_le _ _) le_rfl)
          have hfinal : M * ‖x‖ ^ 2 + Cb * (‖x‖ ^ 2 + ‖u‖ ^ 2) + Cσ * (‖x‖ ^ 2 + ‖u‖ ^ 2) ≤
              C_dom * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
            have : M * ‖x‖ ^ 2 ≤ M * (‖x‖ ^ 2 + ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hM_nn
            dsimp [C_dom]; linarith
          have hmd_eq : multiDiffMat
              (fun s x u j ↦ matMulState (p.C j (clampT p.T s)) x +
                matMulState (p.D j (clampT p.T s)) u) s x u =
              multiDiffMat (stochLQDiff p) s x u := by
            ext r j; simp only [multiDiffMat, Matrix.of_apply, stochLQDiff, clampT_eq hs]
          rw [hmd_eq]
          linarith
    have hfst_p := measurable_fst_predictable_gen ℱ
    have hpred_n : ∀ n, StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦
          multiControlledGenerator bc σc (F n) (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2)) :=
      fun n ↦ (continuous_multiControlledGenerator_quad p (F n)).stronglyMeasurable.comp_measurable
        (g := fun z : ℝ≥0 × Ω ↦ ((z.1, X z.1 z.2), u z.1 z.2))
        ((hfst_p.prodMk hX.predictable.measurable).prodMk hu_pred.measurable)
    have hdom_prod : Integrable (fun z : ℝ≥0 × Ω ↦ C_dom * (‖X z.1 z.2‖ ^ 2 + ‖u z.1 z.2‖ ^ 2))
        ((timeMeasureT T).prod μ) :=
      ((integrable_sq_of_memLp_trim hX.predictable hX.memLp).add
        (integrable_sq_of_memLp_trim hu_pred hu_mem)).const_mul C_dom
    have hdyn_prod : ∀ n, (∫ ω, (F n).f (T : ℝ) (X T ω) ∂μ) =
        (∫ ω, (F n).f 0 (X₀ ω) ∂μ) +
          ∫ z, multiControlledGenerator bc σc (F n) (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2)
            ∂((timeMeasureT T).prod μ) := fun n ↦ by
      have h := multi_sde_dynkin_trace hW (F n) hX₀ hX₀_mem hX le_rfl
      have hgen_int := integrable_prod_of_quad_bound hX.predictable hu_pred hX.memLp hu_mem
        (hpred_n n) fun z hz ↦
          hgen_bd n (z.1 : ℝ) ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz⟩
            (X z.1 z.2) (u z.1 z.2)
      rw [h, integral_prod _ hgen_int]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [multiControlledGenerator, multiDiffMat, bc, σc, stochLQDrift, stochLQDiff,
        hS_drift s ω hs.2, hS_diff s ω _ hs.2,
        clampT_eq ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩]
    have hpt_lim : ∀ z : ℝ≥0 × Ω, (z.1 : ℝ) ∈ Icc 0 p.T →
        Tendsto (fun n ↦ multiControlledGenerator bc σc (F n) (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
          atTop (𝓝 (g_lim (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))) := fun z hsT ↦
      (hgen_lim (z.1 : ℝ) hsT (X z.1 z.2) (u z.1 z.2)).congr fun n ↦ by
        simp only [multiControlledGenerator, bc, σc, stochLQDrift, stochLQDiff,
          multiDiffMat, clampT_eq hsT]
    have hRHS_lim : Tendsto (fun n ↦
        ∫ z, multiControlledGenerator bc σc (F n) (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2)
          ∂((timeMeasureT T).prod μ)) atTop
        (𝓝 (∫ z, g_lim (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2) ∂((timeMeasureT T).prod μ))) :=
      tendsto_integral_of_dominated_convergence
        (fun z : ℝ≥0 × Ω ↦ C_dom * (‖X z.1 z.2‖ ^ 2 + ‖u z.1 z.2‖ ^ 2))
        (fun n ↦ ((hpred_n n).mono ℱ.predictable_le_prod).aestronglyMeasurable)
        hdom_prod
        (fun n ↦ by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioc)] with z hz
          rw [Real.norm_eq_abs]
          exact hgen_bd n (z.1 : ℝ) ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz.2⟩
            (X z.1 z.2) (u z.1 z.2))
        (by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioc)] with z hz
          exact hpt_lim z ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz.2⟩)
    have hg_int : Integrable (fun z : ℝ≥0 × Ω ↦ g_lim (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
        ((timeMeasureT T).prod μ) :=
      hdom_prod.mono'
        (aestronglyMeasurable_of_tendsto_ae atTop
          (fun n ↦ ((hpred_n n).mono ℱ.predictable_le_prod).aestronglyMeasurable)
          (by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae
              (ae_restrict_mem measurableSet_Ioc)] with z hz
            exact hpt_lim z ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz.2⟩))
        (by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioc)] with z hz
          have hsT : (z.1 : ℝ) ∈ Icc 0 p.T := ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz.2⟩
          rw [Real.norm_eq_abs]
          exact le_of_tendsto (hpt_lim z hsT).abs (Eventually.of_forall fun n ↦
            hgen_bd n (z.1 : ℝ) hsT (X z.1 z.2) (u z.1 z.2)))
    have hfin := tendsto_nhds_unique (hLHS_lim.congr fun n ↦ hdyn_prod n) (hRHS0_lim.add hRHS_lim)
    rwa [integral_prod _ hg_int] at hfin

/-- **16.18 Exact completion-of-squares value formula for finite-horizon multidimensional
stochastic LQ optimal control** with multiplicative state- and control-dependent noise.
For any Riccati solution `P`, any admissible predictable `L²` control `u`, and any strong SDE
solution `(X, bZ, HZ)` driven by `u`:
`J(X, u) = 𝔼[⟨X₀, P(0) X₀⟩] + ∫_{(0, T]} 𝔼[⟨u_s - K(s) X_s, R(s, P(s)) (u_s - K(s) X_s)⟩] ds`.
This differs from [yongzhou1999] (Chapter 6, Theorem 6.1) by deriving the quadratic value
identity directly from the library's `L²` multidimensional Itô calculus via `C²` quintic
radial cutoffs and dominated convergence. -/
@[main_result, cite yongzhou1999 "Chapter 6, Theorem 6.1, Stochastic LQ completion of squares"
  (relation := adapted)]
theorem stochastic_lq_completion_of_squares_sde
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (p : StochLQParams d k m) (T : ℝ≥0) (hTp : (T : ℝ) = p.T)
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (hP : IsStochRiccatiSolution p P)
    {u : ℝ≥0 → Ω → MultiState k}
    (hu_pred : IsStronglyPredictable ℱ u)
    (hu_mem : MemLp (Function.uncurry u) 2 (trimMeasureT (μ := μ) T ℱ))
    (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hS_drift : ∀ s ω, s ≤ T → S.drift s ω (X s ω) = stochLQDrift p (s : ℝ) (X s ω) (u s ω))
    (hS_diff : ∀ s ω j, s ≤ T → S.diff s ω (X s ω) j = stochLQDiff p (s : ℝ) (X s ω) (u s ω) j)
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) :
    stochLQCost μ p T X u =
      (∫ ω, lqMatQuad (P 0) (X₀ ω) ∂μ) +
        ∫ s in Set.Ioc (0 : ℝ≥0) T,
          (∫ ω, lqMatQuad (stochR p (s : ℝ) (P (s : ℝ)))
            (u s ω - matMulState (stochGain p (s : ℝ) (P (s : ℝ))) (X s ω)) ∂μ)
          ∂timeMeasure := by
  obtain ⟨c, hc, _, hcoerc⟩ := stochR_exists_coercive p
  have hdyn := stochLQ_dynkin_quad hW p T hTp hP hu_pred hu_mem S hX₀ hX₀_mem hS_drift hS_diff hX
  rw [stochLQCost, hdyn, add_assoc]
  congr 1
  -- Combine the two time integrals using `integrable_prod_of_quad_bound`.
  obtain ⟨MQ, hMQ_nn, hMQ⟩ := frobNorm_bound_on_Icc p.hQ
  obtain ⟨MR, hMR_nn, hMR⟩ := frobNorm_bound_on_Icc p.hR
  obtain ⟨MP, hMP_nn, hMP⟩ := frobNorm_bound_on_Icc hP.continuousOn
  obtain ⟨MK, hMK_nn, hMK⟩ := frobNorm_bound_on_Icc
    (continuousOn_stochGain p hP.continuousOn hP.posSemidef)
  obtain ⟨MRp, hMRp_nn, hMRp⟩ := frobNorm_bound_on_Icc (continuousOn_stochR p hP.continuousOn)
  have hfst_p := measurable_fst_predictable_gen ℱ
  have hQR_pred : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
      lqMatQuad (p.Q (clampT p.T (z.1 : ℝ))) (X z.1 z.2) +
        lqMatQuad (p.R (clampT p.T (z.1 : ℝ))) (u z.1 z.2)) :=
    ((continuous_matQuad_clamp p.hT p.hQ continuous_fst continuous_snd
      ).stronglyMeasurable.comp_measurable
      (g := fun z : ℝ≥0 × Ω ↦ (z.1, X z.1 z.2))
      (hfst_p.prodMk hX.predictable.measurable)).add
    ((continuous_matQuad_clamp p.hT p.hR continuous_fst continuous_snd
      ).stronglyMeasurable.comp_measurable
      (g := fun z : ℝ≥0 × Ω ↦ (z.1, u z.1 z.2))
      (hfst_p.prodMk hu_pred.measurable))
  have hQR_int : Integrable (fun z : ℝ≥0 × Ω ↦
      lqMatQuad (p.Q (clampT p.T (z.1 : ℝ))) (X z.1 z.2) +
        lqMatQuad (p.R (clampT p.T (z.1 : ℝ))) (u z.1 z.2)) ((timeMeasureT T).prod μ) :=
    integrable_prod_of_quad_bound hX.predictable hu_pred hX.memLp hu_mem hQR_pred
      (C := MQ + MR) fun z hz ↦ by
      have hsT : (z.1 : ℝ) ∈ Icc 0 p.T := ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz⟩
      rw [clampT_eq hsT]
      exact (abs_add_le _ _).trans (by
        have h1 := (matQuad_abs_le (p.Q (z.1 : ℝ)) (X z.1 z.2)).trans
          (mul_le_mul_of_nonneg_right (hMQ _ hsT) (sq_nonneg _))
        have h2 := (matQuad_abs_le (p.R (z.1 : ℝ)) (u z.1 z.2)).trans
          (mul_le_mul_of_nonneg_right (hMR _ hsT) (sq_nonneg _))
        nlinarith [sq_nonneg ‖X z.1 z.2‖, sq_nonneg ‖u z.1 z.2‖])
  have hcomp_pred : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
      lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
        (u z.1 z.2 - matMulState
          (stochGain p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ)))) (X z.1 z.2))) := by
    have hKc := continuousOn_stochGain p hP.continuousOn hP.posSemidef
    have hRc := continuousOn_stochR p hP.continuousOn
    have hw : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦
        q.2 - matMulState (stochGain p (clampT p.T (q.1.1 : ℝ))
          (P (clampT p.T (q.1.1 : ℝ)))) q.1.2) :=
      continuous_snd.sub
        (continuous_matMulState_clamp p.hT hKc (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst))
    have hcont := continuous_matQuad_clamp p.hT hRc (continuous_fst.comp continuous_fst) hw
    exact hcont.stronglyMeasurable.comp_measurable
      (g := fun z : ℝ≥0 × Ω ↦ ((z.1, X z.1 z.2), u z.1 z.2))
      ((hfst_p.prodMk hX.predictable.measurable).prodMk hu_pred.measurable)
  have hcomp_int : Integrable (fun z : ℝ≥0 × Ω ↦
      lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
        (u z.1 z.2 - matMulState
          (stochGain p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ)))) (X z.1 z.2)))
      ((timeMeasureT T).prod μ) :=
    integrable_prod_of_quad_bound hX.predictable hu_pred hX.memLp hu_mem hcomp_pred
      (C := 2 * MRp * (1 + MK ^ 2)) fun z hz ↦ by
        have hsT : (z.1 : ℝ) ∈ Icc 0 p.T := ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz⟩
        rw [clampT_eq hsT]
        have hwn : ‖u z.1 z.2 - matMulState (stochGain p (z.1 : ℝ) (P (z.1 : ℝ))) (X z.1 z.2)‖ ≤
            ‖u z.1 z.2‖ + MK * ‖X z.1 z.2‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl
            ((matMulState_norm_le _ _).trans
              (mul_le_mul_of_nonneg_right (hMK _ hsT) (norm_nonneg _))))
        have hwsq :
            ‖u z.1 z.2 - matMulState (stochGain p (z.1 : ℝ) (P (z.1 : ℝ))) (X z.1 z.2)‖ ^ 2 ≤
            2 * (1 + MK ^ 2) * (‖X z.1 z.2‖ ^ 2 + ‖u z.1 z.2‖ ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
          nlinarith [sq_nonneg (‖u z.1 z.2‖ - MK * ‖X z.1 z.2‖), sq_nonneg MK,
            sq_nonneg ‖X z.1 z.2‖, sq_nonneg ‖u z.1 z.2‖]
        exact ((matQuad_abs_le _ _).trans (mul_le_mul (hMRp _ hsT) hwsq (sq_nonneg _) hMRp_nn)
          ).trans_eq (by ring)
  have hL_eq : (∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, (lqMatQuad (p.Q (s : ℝ)) (X s ω) + lqMatQuad (p.R (s : ℝ)) (u s ω)) ∂μ) ∂timeMeasure) =
      ∫ z, (lqMatQuad (p.Q (clampT p.T (z.1 : ℝ))) (X z.1 z.2) +
        lqMatQuad (p.R (clampT p.T (z.1 : ℝ))) (u z.1 z.2)) ∂((timeMeasureT T).prod μ) := by
    rw [integral_prod _ hQR_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp [clampT_eq ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩]
  have hR_eq : (∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (stochR p (s : ℝ) (P (s : ℝ)))
        (u s ω - matMulState (stochGain p (s : ℝ) (P (s : ℝ))) (X s ω)) ∂μ) ∂timeMeasure) =
      ∫ z, lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
        (u z.1 z.2 - matMulState
          (stochGain p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ)))) (X z.1 z.2))
        ∂((timeMeasureT T).prod μ) := by
    rw [integral_prod _ hcomp_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp [clampT_eq ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩]
  -- Now compare the two product integrals using `stochLQ_pointwise_completion`!
  have hdiff_eq : (∫ z, lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
        (u z.1 z.2 - matMulState
          (stochGain p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ)))) (X z.1 z.2))
        ∂((timeMeasureT T).prod μ)) -
      (∫ z, (lqMatQuad (p.Q (clampT p.T (z.1 : ℝ))) (X z.1 z.2) +
        lqMatQuad (p.R (clampT p.T (z.1 : ℝ))) (u z.1 z.2)) ∂((timeMeasureT T).prod μ)) =
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, (lqMatQuad (-(stochRiccatiRHS p (s : ℝ) (P (s : ℝ)))) (X s ω) +
          2 * ⟪matMulState (P (s : ℝ)) (X s ω), stochLQDrift p (s : ℝ) (X s ω) (u s ω)⟫_ℝ +
          ∑ j : Fin m, lqMatQuad (P (s : ℝ)) (stochLQDiff p (s : ℝ) (X s ω) (u s ω) j)) ∂μ)
        ∂timeMeasure := by
    have hsub_int : Integrable (fun z : ℝ≥0 × Ω ↦
        lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
          (u z.1 z.2 - matMulState
            (stochGain p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ)))) (X z.1 z.2)) -
        (lqMatQuad (p.Q (clampT p.T (z.1 : ℝ))) (X z.1 z.2) +
          lqMatQuad (p.R (clampT p.T (z.1 : ℝ))) (u z.1 z.2))) ((timeMeasureT T).prod μ) :=
      hcomp_int.sub hQR_int
    rw [← integral_sub hcomp_int hQR_int, integral_prod _ hsub_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : (s : ℝ) ∈ Icc 0 p.T := ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩
    have hdet := isUnit_det_of_coercive hc (hcoerc (s : ℝ) hsT (P (s : ℝ)) (hP.posSemidef _ hsT)).2
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [clampT_eq hsT]
    linarith [stochLQ_pointwise_completion p hsT (isSymm_of_herm_real (hP.posSemidef _ hsT).1)
      hdet (X s ω) (u s ω)]
  linarith [hL_eq, hR_eq, hdiff_eq]

/-- **16.18 Optimal linear feedback synthesis for finite-horizon stochastic LQ control.**
Given the unique stochastic Riccati solution `P` on `[0, T]`, constructs the closed-loop SDE
trajectory `X*` and linear feedback control `u*_t = K(t) X*_t`, proves `u*` is strongly
predictable and `L²`, attains the exact optimal cost `J(X*, u*) = 𝔼[⟨X₀, P(0) X₀⟩]`,
globally beats every admissible `L²` control `u`, and characterizes equality a.e. as
`u_s = K(s) X_s`.
This differs from [yongzhou1999] (Chapter 6, Theorem 6.1) by constructing `(X*, u*)` directly
via `existsUnique_multi_nonautonomous_sde` and deducing global optimality and a.e. uniqueness
from `stochastic_lq_completion_of_squares_sde`. -/
@[main_result, cite yongzhou1999 "Chapter 6, Theorem 6.1, Optimal stochastic LQ feedback"
  (relation := adapted)]
theorem stochastic_lq_optimal_feedback
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (p : StochLQParams d k m) (T : ℝ≥0) (hTp : (T : ℝ) = p.T)
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (hP : IsStochRiccatiSolution p P)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    let K : ℝ → Matrix (Fin k) (Fin d) ℝ := fun s ↦ stochGain p s (P s)
    ∃ (X_opt : ℝ≥0 → Ω → MultiState d)
      (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T),
      let u_opt : ℝ≥0 → Ω → MultiState k :=
        fun s ω ↦ matMulState (K (clampT p.T (s : ℝ))) (X_opt s ω)
      IsStronglyPredictable ℱ u_opt ∧
      MemLp (Function.uncurry u_opt) 2 (trimMeasureT (μ := μ) T ℱ) ∧
      IsMultiSDESolution hW T
        (stochLQFeedbackSDEData (ℱ := ℱ) (μ := μ) p K
          (continuousOn_stochGain p hP.continuousOn hP.posSemidef))
        X₀ X_opt bZ HZ ∧
      stochLQCost μ p T X_opt u_opt = (∫ ω, lqMatQuad (P 0) (X₀ ω) ∂μ) ∧
      ∀ (u : ℝ≥0 → Ω → MultiState k)
        (_ : IsStronglyPredictable ℱ u)
        (_ : MemLp (Function.uncurry u) 2 (trimMeasureT (μ := μ) T ℱ))
        (S : NonautonomousMultiSDEData ℱ μ d m)
        (X : ℝ≥0 → Ω → MultiState d)
        (_ : ∀ s ω, s ≤ T → S.drift s ω (X s ω) = stochLQDrift p (s : ℝ) (X s ω) (u s ω))
        (_ : ∀ s ω j, s ≤ T → S.diff s ω (X s ω) j = stochLQDiff p (s : ℝ) (X s ω) (u s ω) j)
        (bX : Fin d → PredictableL2 μ ℱ T) (HX : Fin d → Fin m → PredictableL2 μ ℱ T),
        IsMultiSDESolution hW T S X₀ X bX HX →
        stochLQCost μ p T X_opt u_opt ≤ stochLQCost μ p T X u ∧
        (stochLQCost μ p T X u = stochLQCost μ p T X_opt u_opt →
          ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)),
            u s =ᵐ[μ] fun ω ↦ matMulState (K (s : ℝ)) (X s ω)) := by
  intro K
  have hKc : ContinuousOn K (Icc 0 p.T) := continuousOn_stochGain p hP.continuousOn hP.posSemidef
  let S_opt := stochLQFeedbackSDEData (ℱ := ℱ) (μ := μ) p K hKc
  obtain ⟨X_opt, bZ, HZ, hX_opt, _, _⟩ :=
    existsUnique_multi_nonautonomous_sde hW T S_opt hX₀ hX₀_mem
  let u_opt : ℝ≥0 → Ω → MultiState k :=
    fun s ω ↦ matMulState (K (clampT p.T (s : ℝ))) (X_opt s ω)
  have hu_opt_pred : IsStronglyPredictable ℱ u_opt :=
    stronglyMeasurable_matMulState_pred p.hT hKc hX_opt.predictable
  obtain ⟨MK, hMK_nn, hMK⟩ := frobNorm_bound_on_Icc hKc
  have hu_opt_mem : MemLp (Function.uncurry u_opt) 2 (trimMeasureT (μ := μ) T ℱ) :=
    (hX_opt.memLp.norm.const_mul MK).mono' hu_opt_pred.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (matMulState_norm_le _ _).trans
        (mul_le_mul_of_nonneg_right (hMK _ (clampT_mem p.hT _)) (norm_nonneg _)))
  have hopt_val : stochLQCost μ p T X_opt u_opt = (∫ ω, lqMatQuad (P 0) (X₀ ω) ∂μ) := by
    have hcomp := stochastic_lq_completion_of_squares_sde hW p T hTp hP hu_opt_pred hu_opt_mem
      S_opt hX₀ hX₀_mem
      (fun s ω hs ↦ by
        simp only [S_opt, stochLQFeedbackSDEData, stochLQDrift, u_opt,
          clampT_eq ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs⟩]
        rw [matMulState_add_mat, matMulState_mul])
      (fun s ω j hs ↦ by
        simp only [S_opt, stochLQFeedbackSDEData, stochLQDiff, u_opt,
          clampT_eq ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs⟩]
        rw [matMulState_add_mat, matMulState_mul])
      hX_opt
    rw [hcomp]
    have hzero : ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, lqMatQuad (stochR p (s : ℝ) (P (s : ℝ)))
          (u_opt s ω - matMulState (K (s : ℝ)) (X_opt s ω)) ∂μ) ∂timeMeasure = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have hsT : (s : ℝ) ∈ Icc 0 p.T := ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩
        simp [u_opt, clampT_eq hsT, lqMatQuad, matMulState_zero]
    rw [hzero, add_zero]
  obtain ⟨c, hc, _, hcoerc⟩ := stochR_exists_coercive p
  refine ⟨X_opt, bZ, HZ, hu_opt_pred, hu_opt_mem, hX_opt, hopt_val, ?_⟩
  intro u hu_pred hu_mem S X hSd hSσ bX HX hX
  have hcomp := stochastic_lq_completion_of_squares_sde hW p T hTp hP hu_pred hu_mem S
    hX₀ hX₀_mem hSd hSσ hX
  have hnn_int : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (stochR p (s : ℝ) (P (s : ℝ)))
        (u s ω - matMulState (K (s : ℝ)) (X s ω)) ∂μ) ∂timeMeasure :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      integral_nonneg fun ω ↦ matQuad_nonneg_of_psd
        (hcoerc (s : ℝ) ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩
          (P (s : ℝ))
            (hP.posSemidef _ ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩)).1.posSemidef _
  refine ⟨by rw [hopt_val, hcomp]; linarith, fun heq ↦ ?_⟩
  rw [hopt_val, hcomp] at heq
  have hint0 : (∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, lqMatQuad (stochR p (s : ℝ) (P (s : ℝ)))
        (u s ω - matMulState (K (s : ℝ)) (X s ω)) ∂μ) ∂timeMeasure) = 0 := by linarith
  -- Build integrability of the excess integrand via `integrable_prod_of_quad_bound`.
  obtain ⟨MRp, hMRp_nn, hMRp⟩ := frobNorm_bound_on_Icc (continuousOn_stochR p hP.continuousOn)
  have hRc := continuousOn_stochR p hP.continuousOn
  have hfst_p := measurable_fst_predictable_gen ℱ
  have hpred : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
      lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
        (u z.1 z.2 - matMulState (K (clampT p.T (z.1 : ℝ))) (X z.1 z.2))) := by
    have hw : Continuous (fun q : (ℝ≥0 × MultiState d) × MultiState k ↦
        q.2 - matMulState (K (clampT p.T (q.1.1 : ℝ))) q.1.2) :=
      continuous_snd.sub
        (continuous_matMulState_clamp p.hT hKc (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst))
    have hcont := continuous_matQuad_clamp p.hT hRc (continuous_fst.comp continuous_fst) hw
    exact hcont.stronglyMeasurable.comp_measurable
      (g := fun z : ℝ≥0 × Ω ↦ ((z.1, X z.1 z.2), u z.1 z.2))
      ((hfst_p.prodMk hX.predictable.measurable).prodMk hu_pred.measurable)
  have hint_prod : Integrable (fun z : ℝ≥0 × Ω ↦
      lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
        (u z.1 z.2 - matMulState (K (clampT p.T (z.1 : ℝ))) (X z.1 z.2)))
      ((timeMeasureT T).prod μ) :=
    integrable_prod_of_quad_bound hX.predictable hu_pred hX.memLp hu_mem hpred
      (C := 2 * MRp * (1 + MK ^ 2)) fun z hz ↦ by
        have hsT : (z.1 : ℝ) ∈ Icc 0 p.T := ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz⟩
        rw [clampT_eq hsT]
        have hwn : ‖u z.1 z.2 - matMulState (K (z.1 : ℝ)) (X z.1 z.2)‖ ≤
            ‖u z.1 z.2‖ + MK * ‖X z.1 z.2‖ :=
          (norm_sub_le _ _).trans (add_le_add_right
            ((matMulState_norm_le _ _).trans
              (mul_le_mul_of_nonneg_right (hMK _ hsT) (norm_nonneg _))) _)
        have hwsq : ‖u z.1 z.2 - matMulState (K (z.1 : ℝ)) (X z.1 z.2)‖ ^ 2 ≤
            2 * (1 + MK ^ 2) * (‖X z.1 z.2‖ ^ 2 + ‖u z.1 z.2‖ ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
          nlinarith [sq_nonneg (‖u z.1 z.2‖ - MK * ‖X z.1 z.2‖), sq_nonneg MK,
            sq_nonneg ‖X z.1 z.2‖, sq_nonneg ‖u z.1 z.2‖]
        exact ((matQuad_abs_le _ _).trans (mul_le_mul (hMRp _ hsT) hwsq (sq_nonneg _) hMRp_nn)
          ).trans_eq (by ring)
  have hint0_prod : (∫ z, lqMatQuad (stochR p (clampT p.T (z.1 : ℝ)) (P (clampT p.T (z.1 : ℝ))))
      (u z.1 z.2 - matMulState (K (clampT p.T (z.1 : ℝ))) (X z.1 z.2))
      ∂((timeMeasureT T).prod μ)) = 0 := by
    rw [integral_prod _ hint_prod]
    rw [← hint0]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp [clampT_eq ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩]
  have hae_z := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)] with z hz
      have hsT : (z.1 : ℝ) ∈ Icc 0 p.T := ⟨z.1.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hz.2⟩
      rw [clampT_eq hsT]
      exact matQuad_nonneg_of_psd (hcoerc _ hsT (P _) (hP.posSemidef _ hsT)).1.posSemidef _)
    hint_prod).mp hint0_prod
  filter_upwards [Measure.ae_ae_of_ae_prod hae_z, ae_restrict_mem measurableSet_Ioc] with s hs_ae hs
  have hsT : (s : ℝ) ∈ Icc 0 p.T := ⟨s.coe_nonneg, hTp ▸ NNReal.coe_le_coe.mpr hs.2⟩
  have hRpd := (hcoerc (s : ℝ) hsT (P (s : ℝ)) (hP.posSemidef _ hsT)).1
  filter_upwards [hs_ae] with ω hω
  rw [clampT_eq hsT] at hω
  by_contra hne
  have hne_v : (fun i ↦ (u s ω - matMulState (K (s : ℝ)) (X s ω)) i) ≠ 0 := by
    intro h0; apply hne; ext i; exact sub_eq_zero.mp (congrFun h0 i)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hRpd).2 hne_v
  rw [star_trivial, ← matQuad_eq_dotProduct] at hpos
  exact hpos.ne' hω

/-- **16.18 Discounted stochastic LQ algebraic Riccati verification identity.**
For a time-homogeneous LQ system `(A, B, C, D, Q, R)`, discount rate `ρ > 0`, and symmetric PSD
matrix `P` solving the discounted algebraic stochastic Riccati equation
`Aᵀ P + P A + ∑_j C_jᵀ P C_j + Q - S(P)ᵀ R(P)⁻¹ S(P) = ρ P`,
the discounted value function `V(t, x) = e^{-ρ t} ⟨x, P x⟩` satisfies the exact pointwise
discounted HJB identity with optimal gain `K = -R(P)⁻¹ S(P)`.
This differs from [wonham1968] (Section 5) by isolating the exact algebraic verification
identity for time-homogeneous multiplicative state- and control-dependent noise directly on
`MultiState d`. -/
@[main_result, cite wonham1968 "Section 5, Discounted stochastic LQ verification"
  (relation := adapted)]
theorem stochastic_lq_discounted_verification
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℝ) (D : Fin m → Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (ρ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (hQ_psd : Q.PosSemidef) (hR_pd : R.PosDef) (hP_psd : P.PosSemidef)
    (hARE : let R_P := R + ∑ j : Fin m, (D j)ᵀ * P * D j
            let S_P := Bᵀ * P + ∑ j : Fin m, (D j)ᵀ * P * C j
            Aᵀ * P + P * A + (∑ j : Fin m, (C j)ᵀ * P * C j) + Q -
              S_Pᵀ * R_P⁻¹ * S_P = ρ • P) :
    let R_P := R + ∑ j : Fin m, (D j)ᵀ * P * D j
    let S_P := Bᵀ * P + ∑ j : Fin m, (D j)ᵀ * P * C j
    let K := -R_P⁻¹ * S_P
    ∀ (t : ℝ) (x : MultiState d) (u : MultiState k),
      (-ρ * Real.exp (-ρ * t) * lqMatQuad P x) +
        Real.exp (-ρ * t) * (2 * ⟪matMulState P x, matMulState A x + matMulState B u⟫_ℝ +
          ∑ j : Fin m, lqMatQuad P (matMulState (C j) x + matMulState (D j) u)) +
        Real.exp (-ρ * t) * (lqMatQuad Q x + lqMatQuad R u) =
      Real.exp (-ρ * t) * lqMatQuad R_P (u - matMulState K x) ∧
      0 ≤ Real.exp (-ρ * t) * lqMatQuad R_P (u - matMulState K x) := by
  intro R_P S_P K t x u
  let p : StochLQParams d k m :=
    { T := 0, hT := le_rfl, A := fun _ ↦ A, B := fun _ ↦ B, C := fun j _ ↦ C j,
      D := fun j _ ↦ D j, Q := fun _ ↦ Q, R := fun _ ↦ R, G := P,
      hA := continuousOn_const, hB := continuousOn_const,
      hC := fun _ ↦ continuousOn_const, hD := fun _ ↦ continuousOn_const,
      hQ := continuousOn_const, hR := continuousOn_const,
      hQ_psd := fun _ _ ↦ hQ_psd, hR_pd := fun _ _ ↦ hR_pd, hG_psd := hP_psd }
  have hR_P_pd : R_P.PosDef := hR_pd.add_posSemidef
    (posSemidef_sum Finset.univ fun j _ ↦ posSemidef_conj_real hP_psd (D j))
  obtain ⟨μ₀, hμ₀, hcoerc⟩ := posDef_exists_coercive hR_P_pd
  have hdet : IsUnit (stochR p 0 P).det := isUnit_det_of_coercive hμ₀ hcoerc
  have hP_sym : P.IsSymm := by
    ext i j
    have := congrFun (congrFun hP_psd.1 i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hpt := stochLQ_pointwise_completion p ⟨le_rfl, le_rfl⟩ hP_sym hdet x u
  have hneg_ric : -(stochRiccatiRHS p 0 P) = (-ρ) • P := by
    change -(Aᵀ * P + P * A + (∑ j : Fin m, (C j)ᵀ * P * C j) + Q -
      S_Pᵀ * R_P⁻¹ * S_P) = (-ρ) • P
    rw [hARE, neg_smul]
  rw [hneg_ric] at hpt
  have hsmul : lqMatQuad ((-ρ) • P) x = -ρ * lqMatQuad P x := matQuad_smul_mat (-ρ) P x
  rw [hsmul] at hpt
  have heq : (-ρ * Real.exp (-ρ * t) * lqMatQuad P x) +
      Real.exp (-ρ * t) * (2 * ⟪matMulState P x, matMulState A x + matMulState B u⟫_ℝ +
        ∑ j : Fin m, lqMatQuad P (matMulState (C j) x + matMulState (D j) u)) +
      Real.exp (-ρ * t) * (lqMatQuad Q x + lqMatQuad R u) =
      Real.exp (-ρ * t) * lqMatQuad R_P (u - matMulState K x) := by
    calc _ = Real.exp (-ρ * t) * (-ρ * lqMatQuad P x +
          2 * ⟪matMulState P x, matMulState A x + matMulState B u⟫_ℝ +
          ∑ j : Fin m, lqMatQuad P (matMulState (C j) x + matMulState (D j) u) +
          (lqMatQuad Q x + lqMatQuad R u)) := by ring
      _ = Real.exp (-ρ * t) * lqMatQuad R_P (u - matMulState K x) := by
          congr 1
  exact ⟨heq, mul_nonneg (Real.exp_pos _).le (matQuad_nonneg_of_psd hR_P_pd.posSemidef _)⟩

end MainTheorems

end OptimizationDynamics.OptimalControl.Stochastic
