/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Convex.Continuous
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Convex.LinearProgramming

/-!
# Robust Optimization and Distributionally Robust Optimization

This module formalizes tractable dual reformulations for uncertain convex and linear models:

1. **Robust convex & linear counterparts** (`[bental1998]`):
   - Support-function equivalence `robust_support_counterpart`,
   - Ellipsoidal uncertainty second-order cone reformulations `robust_ellipsoidal_socp_counterpart`
     and `robust_ellipsoidal_matrix_socp`,
   - Polyhedral uncertainty finite LP counterpart `robust_polyhedral_counterpart` derived from
     `lp_strong_duality_of_primal_boundedBelow`.

2. **Distributionally robust optimization (DRO)** (`[bental2013]`, `[esfahani2018]`):
   - Discrete moment-constrained DRO duality `moment_dro_duality`,
   - `φ`-divergence DRO strong duality with multiplier attainment `phiDivergence_dro_strong_duality`
     via geometric Hahn–Banach separation,
   - Finite-support Wasserstein-1 DRO Kantorovich–Rubinstein strong duality
     `wasserstein_dro_finite_duality` and Lipschitz regularization bound
     `wasserstein_dro_lipschitz_regularization`.
-/

@[expose] public section

open Matrix Set OptimizationDynamics.ConvexDuality
open scoped InnerProductSpace

section RobustCounterparts

section SupportAndEllipsoidal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- General support-function reformulation of a robust linear constraint over uncertainty set
`U` `[bental1998]`. -/
@[main_result, cite bental1998 "Proposition 1 / support-function robust counterpart"]
theorem robust_support_counterpart {U : Set E} (hUne : U.Nonempty) (a x : F) (P : E →L[ℝ] F)
    (b : ℝ) (hbd : BddAbove ((fun u ↦ ⟪P u, x⟫_ℝ) '' U)) :
    (∀ u ∈ U, ⟪a, x⟫_ℝ + ⟪P u, x⟫_ℝ ≤ b) ↔
      ⟪a, x⟫_ℝ + sSup ((fun u ↦ ⟪P u, x⟫_ℝ) '' U) ≤ b := by
  constructor
  · intro h
    have hsup : sSup ((fun u ↦ ⟪P u, x⟫_ℝ) '' U) ≤ b - ⟪a, x⟫_ℝ := by
      refine csSup_le (hUne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      linarith [h u hu]
    linarith
  · intro h u hu
    have hle : ⟪P u, x⟫_ℝ ≤ sSup ((fun u ↦ ⟪P u, x⟫_ℝ) '' U) :=
      le_csSup hbd (mem_image_of_mem _ hu)
    linarith

variable [CompleteSpace E] [CompleteSpace F]

/-- **Ellipsoidal robust counterpart (SOCP reformulation)** `[bental1998]`: enforcing a linear
constraint uniformly over the Euclidean ball `{u | ‖u‖ ≤ ρ}` (`0 ≤ ρ`) is equivalent to a single
second-order cone inequality `⟪a, x⟫_ℝ + ρ * ‖P.adjoint x‖ ≤ b`. -/
@[main_result, cite bental1998 "Section 3.1, ellipsoidal uncertainty SOCP reformulation"]
theorem robust_ellipsoidal_socp_counterpart (a x : F) (P : E →L[ℝ] F) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (b : ℝ) :
    (∀ u : E, ‖u‖ ≤ ρ → ⟪a, x⟫_ℝ + ⟪P u, x⟫_ℝ ≤ b) ↔
      ⟪a, x⟫_ℝ + ρ * ‖P.adjoint x‖ ≤ b := by
  constructor
  · intro h
    by_cases hadj : P.adjoint x = 0
    · have h0 := h 0 (by simpa using hρ)
      simpa [hadj] using h0
    · have hnorm_pos : 0 < ‖P.adjoint x‖ := norm_pos_iff.mpr hadj
      let u : E := (ρ / ‖P.adjoint x‖) • P.adjoint x
      have hu_norm : ‖u‖ ≤ ρ := by
        have hnonneg : 0 ≤ ρ / ‖P.adjoint x‖ := div_nonneg hρ hnorm_pos.le
        rw [norm_smul, Real.norm_of_nonneg hnonneg, div_mul_cancel₀ _ hnorm_pos.ne']
      have hu_val : ⟪P u, x⟫_ℝ = ρ * ‖P.adjoint x‖ := by
        rw [← ContinuousLinearMap.adjoint_inner_right P u x, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        field_simp [hnorm_pos.ne']
      linarith [h u hu_norm]
  · intro h u hu
    have hcs : ⟪P u, x⟫_ℝ ≤ ρ * ‖P.adjoint x‖ := by
      rw [← ContinuousLinearMap.adjoint_inner_right P u x]
      calc ⟪u, P.adjoint x⟫_ℝ ≤ ‖u‖ * ‖P.adjoint x‖ := real_inner_le_norm _ _
        _ ≤ ρ * ‖P.adjoint x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    linarith

end SupportAndEllipsoidal

section MatrixEllipsoidalAndPolyhedral

/-- Matrix-form **ellipsoidal SOCP robust counterpart** on `Fin k → ℝ` and `Fin j → ℝ`
`[bental1998]`. -/
@[main_result, cite bental1998 "Section 3.1, matrix ellipsoidal SOCP constraint"]
theorem robust_ellipsoidal_matrix_socp {J K : Type*} [Fintype J] [Fintype K]
    (a x : J → ℝ) (P : Matrix J K ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (b : ℝ) :
    (∀ u : K → ℝ, u ⬝ᵥ u ≤ ρ ^ 2 → a ⬝ᵥ x + (P *ᵥ u) ⬝ᵥ x ≤ b) ↔
      a ⬝ᵥ x + ρ * Real.sqrt ((Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x)) ≤ b := by
  let v : K → ℝ := Pᵀ *ᵥ x
  have hcomm : ∀ u : K → ℝ, (P *ᵥ u) ⬝ᵥ x = v ⬝ᵥ u := by
    intro u
    rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
  let s : ℝ := Real.sqrt (v ⬝ᵥ v)
  have hs_sq : s ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv_nn
  constructor
  · intro h
    by_cases hv0 : v ⬝ᵥ v = 0
    · have h0 := h 0 (by simpa using sq_nonneg ρ)
      have hs0 : Real.sqrt (v ⬝ᵥ v) = 0 := by simp [hv0]
      rw [hs0, mul_zero, add_zero]
      simpa using h0
    · have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
      let u : K → ℝ := (ρ / s) • v
      have hu_norm : u ⬝ᵥ u ≤ ρ ^ 2 := by
        simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hs_sq]
        have : ρ / s * (ρ / s * s ^ 2) = ρ ^ 2 := by field_simp [hs_pos.ne']
        exact this.le
      have hu_dot : (P *ᵥ u) ⬝ᵥ x = ρ * s := by
        rw [hcomm u]
        simp only [u, dotProduct_smul, smul_eq_mul, ← hs_sq]
        field_simp [hs_pos.ne']
      linarith [h u hu_norm]
  · intro h u hu
    rw [hcomm u]
    have hcs : (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := by
      have hsq : (∑ k : K, v k * u k) ^ 2 ≤ (∑ k : K, v k ^ 2) * (∑ k : K, u k ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
      simpa [dotProduct, sq] using hsq
    have hprod_le : (v ⬝ᵥ u) ^ 2 ≤ (ρ * s) ^ 2 := by
      calc (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := hcs
        _ ≤ s ^ 2 * ρ ^ 2 := by
            rw [hs_sq]
            exact mul_le_mul_of_nonneg_left hu hv_nn
        _ = (ρ * s) ^ 2 := by ring
    have hvu_le : v ⬝ᵥ u ≤ ρ * s := by
      have hnonneg : 0 ≤ ρ * s := mul_nonneg hρ (Real.sqrt_nonneg _)
      nlinarith
    linarith

/-- **Polyhedral robust counterpart** `[bental1998]`: when the polyhedral uncertainty set
`{u | D *ᵥ u ≤ d}` is nonempty, `∀ u, D *ᵥ u ≤ d → a ⬝ᵥ x + (P *ᵥ u) ⬝ᵥ x ≤ b` holds if and
only if there exists `y ≥ 0` with `Dᵀ *ᵥ y = Pᵀ *ᵥ x` and `a ⬝ᵥ x + d ⬝ᵥ y ≤ b`. -/
@[main_result, cite bental1998 "Section 2 / LP duality polyhedral robust counterpart"]
theorem robust_polyhedral_counterpart {J K M : Type*} [Fintype J] [Fintype K] [Fintype M]
    (a x : J → ℝ) (P : Matrix J K ℝ) (D : Matrix M K ℝ) (d : M → ℝ) (b : ℝ)
    (hUne : ∃ u₀ : K → ℝ, ∀ i, (D *ᵥ u₀) i ≤ d i) :
    (∀ u : K → ℝ, (∀ i, (D *ᵥ u) i ≤ d i) → a ⬝ᵥ x + (P *ᵥ u) ⬝ᵥ x ≤ b) ↔
      ∃ y : M → ℝ, (∀ i, 0 ≤ y i) ∧ Dᵀ *ᵥ y = Pᵀ *ᵥ x ∧ a ⬝ᵥ x + d ⬝ᵥ y ≤ b := by
  have hcomm : ∀ u : K → ℝ, (P *ᵥ u) ⬝ᵥ x = (Pᵀ *ᵥ x) ⬝ᵥ u := by
    intro u
    rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  constructor
  · intro hrob
    classical
    let A : Matrix M (K ⊕ K ⊕ M) ℝ := Matrix.of fun i ↦
      Sum.elim (D i) (Sum.elim (fun k ↦ -D i k) (Pi.single i (1 : ℝ)))
    let c : K ⊕ K ⊕ M → ℝ := Sum.elim (-(Pᵀ *ᵥ x)) (Sum.elim (Pᵀ *ᵥ x) (fun _ ↦ 0))
    have hA_mul (z : K ⊕ K ⊕ M → ℝ) :
        A *ᵥ z = D *ᵥ ((z ∘ Sum.inl) - (z ∘ Sum.inr ∘ Sum.inl)) + (z ∘ Sum.inr ∘ Sum.inr) := by
      ext i
      simp only [A, mulVec, dotProduct, of_apply, Pi.add_apply, Pi.sub_apply,
        Function.comp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        reduceIte, mul_sub, Finset.sum_sub_distrib]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    have hAT_mul (y : M → ℝ) :
        Aᵀ *ᵥ y = Sum.elim (Dᵀ *ᵥ y) (Sum.elim (-(Dᵀ *ᵥ y)) y) := by
      ext col
      rcases col with k | k | i
      · simp [A, mulVec, dotProduct]
      · simp [A, mulVec, dotProduct]
      · simp [A, mulVec, dotProduct, Pi.single_apply]
    have hc_dot (z : K ⊕ K ⊕ M → ℝ) :
        c ⬝ᵥ z = -((Pᵀ *ᵥ x) ⬝ᵥ ((z ∘ Sum.inl) - (z ∘ Sum.inr ∘ Sum.inl))) := by
      simp only [c, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, add_zero, Function.comp_apply, Pi.sub_apply,
        Pi.neg_apply, mul_sub, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      ring
    obtain ⟨u₀, hu₀⟩ := hUne
    let z₀ : K ⊕ K ⊕ M → ℝ := Sum.elim (fun k ↦ max (u₀ k) 0)
      (Sum.elim (fun k ↦ max (-u₀ k) 0) (fun i ↦ d i - (D *ᵥ u₀) i))
    have hz₀_feas : IsLPPrimalFeasible A d z₀ := by
      refine ⟨?_, ?_⟩
      · rintro (k | k | i)
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact sub_nonneg.mpr (hu₀ i)
      · rw [hA_mul]
        ext i
        have hu_split : (z₀ ∘ Sum.inl) - (z₀ ∘ Sum.inr ∘ Sum.inl) = u₀ := by
          ext k
          simp only [Pi.sub_apply, Function.comp_apply, z₀, Sum.elim_inl, Sum.elim_inr]
          rcases le_total (u₀ k) 0 with hk | hk
          · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk)]; ring
          · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]; ring
        rw [hu_split]
        simp [z₀]
    have hbd : ∀ z, IsLPPrimalFeasible A d z → -(b - a ⬝ᵥ x) ≤ c ⬝ᵥ z := by
      intro z hz
      let u := (z ∘ Sum.inl) - (z ∘ Sum.inr ∘ Sum.inl)
      have hDu : ∀ i, (D *ᵥ u) i ≤ d i := by
        intro i
        have hi := congrFun hz.2 i
        rw [hA_mul] at hi
        have hs : 0 ≤ z (Sum.inr (Sum.inr i)) := hz.1 (Sum.inr (Sum.inr i))
        change (D *ᵥ u) i + z (Sum.inr (Sum.inr i)) = d i at hi
        linarith
      have hrob_u := hrob u hDu
      rw [hcomm u] at hrob_u
      rw [hc_dot z]
      change -(b - a ⬝ᵥ x) ≤ -((Pᵀ *ᵥ x) ⬝ᵥ u)
      linarith
    obtain ⟨zStar, yStar, hzStar_opt, hyStar_opt, hduality⟩ :=
      lp_strong_duality_of_primal_boundedBelow ⟨z₀, hz₀_feas⟩ ⟨-(b - a ⬝ᵥ x), hbd⟩
    refine ⟨-yStar, fun i ↦ ?_, ?_, ?_⟩
    · have hi := hyStar_opt.1 (Sum.inr (Sum.inr i))
      rw [hAT_mul] at hi
      simp only [Sum.elim_inr, c, Pi.neg_apply] at hi ⊢
      linarith
    · ext k
      have hk1 := hyStar_opt.1 (Sum.inl k)
      have hk2 := hyStar_opt.1 (Sum.inr (Sum.inl k))
      rw [hAT_mul] at hk1 hk2
      simp only [Sum.elim_inl, Sum.elim_inr, c, Pi.neg_apply, mulVec_neg] at hk1 hk2 ⊢
      linarith
    · have hbd_zStar := hbd zStar hzStar_opt.1
      have hdy : d ⬝ᵥ (-yStar) = -(d ⬝ᵥ yStar) := by simp [dotProduct]
      linarith
  · rintro ⟨y, hy0, hyD, hbd⟩ u hDu
    rw [hcomm u, ← hyD]
    have hdot : (Dᵀ *ᵥ y) ⬝ᵥ u = y ⬝ᵥ (D *ᵥ u) := by
      rw [dotProduct_comm (Dᵀ *ᵥ y) u, Matrix.mulVec_transpose, dotProduct_comm u (y ᵥ* D),
        ← dotProduct_mulVec, dotProduct_comm]
    have hle : y ⬝ᵥ (D *ᵥ u) ≤ y ⬝ᵥ d :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hDu i) (hy0 i)
    have hdy : y ⬝ᵥ d = d ⬝ᵥ y := dotProduct_comm y d
    linarith

end MatrixEllipsoidalAndPolyhedral

end RobustCounterparts

section DistributionallyRobustOptimization

section MomentDRO

/-- Discrete moment-constrained ambiguity set
`{ q : I → ℝ | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ m, ∑ i, q i * f m i ≤ b m }`. -/
def IsMomentAmbiguous {I M : Type*} [Fintype I] (f : M → I → ℝ) (b : M → ℝ) (q : I → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ m, ∑ i, q i * f m i ≤ b m

/-- **Discrete moment-constrained DRO duality** `[bental2013]`: if the discrete moment ambiguity
set is nonempty, then worst-case expected loss `sup_{q ∈ M} ∑ i, q i * ℓ i` is attained and equals
the attained dual minimum `μ* + b ⬝ᵥ lam*` with `lam* ≥ 0` and
`∀ i, ℓ i - ∑ m, lam* m * f m i ≤ μ*`. -/
@[main_result, cite bental2013 "Section 2 / moment-constrained DRO linear duality"]
theorem moment_dro_duality {I M : Type*} [Fintype I] [Fintype M] [Nonempty I]
    (f : M → I → ℝ) (b : M → ℝ) (ℓ : I → ℝ)
    (hM_ne : ∃ q₀ : I → ℝ, IsMomentAmbiguous f b q₀) :
    ∃ (qStar : I → ℝ) (lamStar : M → ℝ) (μStar : ℝ),
      IsMomentAmbiguous f b qStar ∧ (∀ m, 0 ≤ lamStar m) ∧
      (∀ i, ℓ i - ∑ m, lamStar m * f m i ≤ μStar) ∧
      (∀ q, IsMomentAmbiguous f b q → ∑ i, q i * ℓ i ≤ ∑ i, qStar i * ℓ i) ∧
      ∑ i, qStar i * ℓ i = μStar + b ⬝ᵥ lamStar := by
  classical
  let A : Matrix (Unit ⊕ M) (I ⊕ M) ℝ := Matrix.of fun r ↦ match r with
    | Sum.inl () => Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
    | Sum.inr m => Sum.elim (fun i ↦ f m i) (Pi.single m (1 : ℝ))
  let rhs : Unit ⊕ M → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) b
  let c : I ⊕ M → ℝ := Sum.elim (-ℓ) (fun _ ↦ 0)
  have hA_mul (z : I ⊕ M → ℝ) :
      A *ᵥ z = Sum.elim (fun _ ↦ ∑ i, z (Sum.inl i))
        (fun m ↦ (∑ i, z (Sum.inl i) * f m i) + z (Sum.inr m)) := by
    ext r
    rcases r with ⟨⟩ | m
    · simp [A, mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [A, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply, mul_comm]
  have hAT_mul (y : Unit ⊕ M → ℝ) :
      Aᵀ *ᵥ y = Sum.elim (fun i ↦ y (Sum.inl ()) + ∑ m, y (Sum.inr m) * f m i)
        (fun m ↦ y (Sum.inr m)) := by
    ext col
    rcases col with i | m
    · simp [A, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    · simp [A, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply]
  have hc_dot (z : I ⊕ M → ℝ) : c ⬝ᵥ z = -∑ i, z (Sum.inl i) * ℓ i := by
    simp [c, dotProduct, Fintype.sum_sum_type, mul_comm]
  obtain ⟨q₀, hq₀_nn, hq₀_sum, hq₀_mom⟩ := hM_ne
  let z₀ : I ⊕ M → ℝ := Sum.elim q₀ (fun m ↦ b m - ∑ i, q₀ i * f m i)
  have hz₀_feas : IsLPPrimalFeasible A rhs z₀ := by
    refine ⟨?_, ?_⟩
    · rintro (i | m)
      · exact hq₀_nn i
      · exact sub_nonneg.mpr (hq₀_mom m)
    · rw [hA_mul]
      ext (⟨⟩ | m)
      · simp [rhs, z₀, hq₀_sum]
      · simp [rhs, z₀]
  let ℓMax : ℝ := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hbd : ∀ z, IsLPPrimalFeasible A rhs z → -ℓMax ≤ c ⬝ᵥ z := by
    intro z hz
    have hsum1 : ∑ i, z (Sum.inl i) = 1 := by
      have hi := congrFun hz.2 (Sum.inl ())
      rw [hA_mul] at hi
      simpa [rhs] using hi
    have hle : ∑ i, z (Sum.inl i) * ℓ i ≤ ℓMax := by
      calc ∑ i, z (Sum.inl i) * ℓ i
          ≤ ∑ i, z (Sum.inl i) * ℓMax := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' ℓ (Finset.mem_univ i))
              (hz.1 (Sum.inl i))
        _ = (∑ i, z (Sum.inl i)) * ℓMax := by rw [Finset.sum_mul]
        _ = ℓMax := by rw [hsum1, one_mul]
    rw [hc_dot z]
    linarith
  obtain ⟨zStar, yStar, hzStar_opt, hyStar_opt, hduality⟩ :=
    lp_strong_duality_of_primal_boundedBelow ⟨z₀, hz₀_feas⟩ ⟨-ℓMax, hbd⟩
  let qStar : I → ℝ := fun i ↦ zStar (Sum.inl i)
  let lamStar : M → ℝ := fun m ↦ -yStar (Sum.inr m)
  let μStar : ℝ := -yStar (Sum.inl ())
  have hqStar_feas : IsMomentAmbiguous f b qStar := by
    refine ⟨fun i ↦ hzStar_opt.1.1 (Sum.inl i), ?_, fun m ↦ ?_⟩
    · have hi := congrFun hzStar_opt.1.2 (Sum.inl ())
      rw [hA_mul] at hi
      simpa [rhs, qStar] using hi
    · have hm := congrFun hzStar_opt.1.2 (Sum.inr m)
      rw [hA_mul] at hm
      have hs : 0 ≤ zStar (Sum.inr m) := hzStar_opt.1.1 (Sum.inr m)
      change (∑ i, qStar i * f m i) + zStar (Sum.inr m) = b m at hm
      linarith
  refine ⟨qStar, lamStar, μStar, hqStar_feas, ?_, ?_, ?_, ?_⟩
  · intro m
    have hm := hyStar_opt.1 (Sum.inr m)
    rw [hAT_mul] at hm
    simp only [Sum.elim_inr, c] at hm
    dsimp [lamStar]
    linarith
  · intro i
    have hi := hyStar_opt.1 (Sum.inl i)
    rw [hAT_mul] at hi
    simp only [Sum.elim_inl, c, Pi.neg_apply] at hi
    dsimp [lamStar, μStar]
    have : ∑ m, (-yStar (Sum.inr m)) * f m i = -∑ m, yStar (Sum.inr m) * f m i := by
      simp [neg_mul, Finset.sum_neg_distrib]
    linarith
  · intro q hq
    let zq : I ⊕ M → ℝ := Sum.elim q (fun m ↦ b m - ∑ i, q i * f m i)
    have hzq : IsLPPrimalFeasible A rhs zq := by
      refine ⟨?_, ?_⟩
      · rintro (i | m)
        · exact hq.1 i
        · exact sub_nonneg.mpr (hq.2.2 m)
      · rw [hA_mul]
        ext (⟨⟩ | m)
        · simp [rhs, zq, hq.2.1]
        · simp [rhs, zq]
    have hopt := hzStar_opt.2 zq hzq
    rw [hc_dot zStar, hc_dot zq] at hopt
    simpa [qStar, zq] using hopt
  · have hrhs : rhs ⬝ᵥ yStar = -μStar - b ⬝ᵥ lamStar := by
      simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_unique, one_mul, lamStar, μStar]
      have : ∑ m, b m * (-yStar (Sum.inr m)) = -∑ m, b m * yStar (Sum.inr m) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      linarith
    rw [hc_dot zStar, hrhs] at hduality
    linarith

end MomentDRO

section PhiDivergenceDRO

/-- Discrete `φ`-divergence ambiguity ball around nominal weights `p : I → ℝ` (`p > 0`). -/
def IsPhiDivBall {I : Type*} [Fintype I] (p : I → ℝ) (φ : ℝ → ℝ) (ρ : ℝ) (q : I → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∑ i, p i * φ (q i / p i) ≤ ρ

/-- Weak duality for discrete `φ`-divergence DRO `[bental2013]`. -/
theorem phiDivergence_dro_weak_duality {I : Type*} [Fintype I]
    (p : I → ℝ) (φ : ℝ → ℝ) {ρ : ℝ} (ℓ : I → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ) {q : I → ℝ} (hq : IsPhiDivBall p φ ρ q)
    (hp_pos : ∀ i, 0 < p i) :
    ∑ i, q i * ℓ i ≤
      μ + lam * ρ + ∑ i, p i * ((ℓ i - μ) * (q i / p i) - lam * φ (q i / p i)) := by
  have hsum_id : ∑ i, p i * ((ℓ i - μ) * (q i / p i) - lam * φ (q i / p i)) =
      ∑ i, q i * ℓ i - μ * (∑ i, q i) - lam * ∑ i, p i * φ (q i / p i) := by
    have hterm : ∀ i, p i * ((ℓ i - μ) * (q i / p i) - lam * φ (q i / p i)) =
        (q i * ℓ i - μ * q i) - lam * (p i * φ (q i / p i)) := by
      intro i
      have hpi : p i ≠ 0 := (hp_pos i).ne'
      field_simp [hpi]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_id, hq.2.1, mul_one]
  have hlam_rho : lam * ∑ i, p i * φ (q i / p i) ≤ lam * ρ :=
    mul_le_mul_of_nonneg_left hq.2.2 hlam
  linarith

/-- **Discrete `φ`-divergence DRO strong duality** `[bental2013]`: for a convex nonnegative
divergence generator `φ` on `[0, ∞)` with `φ 1 = 0`, positive nominal weights `p`, and radius
`ρ > 0`, the worst-case expected loss `P* = sup_{q ∈ B_φ(p, ρ)} ∑ i, q i * ℓ i` equals an attained
conjugate dual value `μ + lam * ρ + sup_{t ≥ 0} ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i))`
with `0 ≤ lam`. -/
@[main_result, cite bental2013 "Theorem 1 / Theorem 4.1, phi-divergence DRO strong duality"]
theorem phiDivergence_dro_strong_duality {I : Type*} [Fintype I] [Nonempty I]
    {p : I → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Ici 0) φ) (hφ_one : φ 1 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (ℓ : I → ℝ) :
    let PStar := sSup ((fun q ↦ ∑ i, q i * ℓ i) '' {q | IsPhiDivBall p φ ρ q})
    ∃ (lam : ℝ) (μ : ℝ), 0 ≤ lam ∧
      (∀ t : I → ℝ, (∀ i, 0 ≤ t i) →
        μ + lam * ρ + ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i)) ≤ PStar) ∧
      PStar = μ + lam * ρ +
        sSup ((fun t : I → ℝ ↦ ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i))) ''
          {t | ∀ i, 0 ≤ t i}) := by
  intro PStar
  let ℓMax : ℝ := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hp_mem : IsPhiDivBall p φ ρ p := by
    refine ⟨fun i ↦ (hp_pos i).le, hp_sum, ?_⟩
    have hdiv : ∀ i, p i * φ (p i / p i) = 0 := fun i ↦ by
      rw [div_self (hp_pos i).ne', hφ_one, mul_zero]
    simp [hdiv, hρ.le]
  have hPStar_ne : ((fun q ↦ ∑ i, q i * ℓ i) '' {q | IsPhiDivBall p φ ρ q}).Nonempty :=
    ⟨∑ i, p i * ℓ i, p, hp_mem, rfl⟩
  have hPStar_bdd : BddAbove ((fun q ↦ ∑ i, q i * ℓ i) '' {q | IsPhiDivBall p φ ρ q}) := by
    refine ⟨ℓMax, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    calc ∑ i, q i * ℓ i ≤ ∑ i, q i * ℓMax :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' ℓ (Finset.mem_univ i)) (hq.1 i)
      _ = (∑ i, q i) * ℓMax := (Finset.sum_mul _ _ _).symm
      _ = ℓMax := by rw [hq.2.1, one_mul]
  let K₃ : Set (ℝ × ℝ × ℝ) :=
    {v | 0 < v.1 ∧ ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = v.1 ∧
      ∑ i, p i * φ (q i / p i) - ρ < v.2.1 ∧ PStar - ∑ i, q i * ℓ i < v.2.2}
  have hK₃_conv : Convex ℝ K₃ := by
    rintro ⟨s₁, u₁, w₁⟩ ⟨hs₁, q₁, hq₁_nn, hq₁_sum, hq₁_phi, hq₁_ell⟩
      ⟨s₂, u₂, w₂⟩ ⟨hs₂, q₂, hq₂_nn, hq₂_sum, hq₂_phi, hq₂_ell⟩ a b ha hb hab
    have hs_pos : 0 < a * s₁ + b * s₂ := by
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hs₁) (mul_nonneg hb hs₂.le)
      · rw [zero_add] at hab
        rw [hab, zero_mul, zero_add, one_mul]
        exact hs₂
    refine ⟨hs_pos, a • q₁ + b • q₂, fun i ↦ ?_, ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hq₁_nn i)) (mul_nonneg hb (hq₂_nn i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq₁_sum, hq₂_sum]
      rfl
    · have hphi_le : ∑ i, p i * φ ((a * q₁ i + b * q₂ i) / p i) ≤
          a * (∑ i, p i * φ (q₁ i / p i)) + b * (∑ i, p i * φ (q₂ i / p i)) := by
        have hterm : ∀ i, p i * φ ((a * q₁ i + b * q₂ i) / p i) ≤
            a * (p i * φ (q₁ i / p i)) + b * (p i * φ (q₂ i / p i)) := by
          intro i
          have hdiv : (a * q₁ i + b * q₂ i) / p i = a * (q₁ i / p i) + b * (q₂ i / p i) := by
            field_simp [(hp_pos i).ne']
          have hc := hφ_conv.2 (div_nonneg (hq₁_nn i) (hp_pos i).le)
            (div_nonneg (hq₂_nn i) (hp_pos i).le) ha hb hab
          simp only [smul_eq_mul] at hc
          rw [hdiv]
          have hpi_nn : 0 ≤ p i := (hp_pos i).le
          calc p i * φ (a * (q₁ i / p i) + b * (q₂ i / p i))
              ≤ p i * (a * φ (q₁ i / p i) + b * φ (q₂ i / p i)) :=
                mul_le_mul_of_nonneg_left hc hpi_nn
            _ = a * (p i * φ (q₁ i / p i)) + b * (p i * φ (q₂ i / p i)) := by ring
        calc ∑ i, p i * φ ((a * q₁ i + b * q₂ i) / p i)
            ≤ ∑ i, (a * (p i * φ (q₁ i / p i)) + b * (p i * φ (q₂ i / p i))) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = a * (∑ i, p i * φ (q₁ i / p i)) + b * (∑ i, p i * φ (q₂ i / p i)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change ∑ i, p i * φ ((a * q₁ i + b * q₂ i) / p i) - ρ < a * u₁ + b * u₂
      have hcomb_phi : a * (∑ i, p i * φ (q₁ i / p i) - ρ) +
          b * (∑ i, p i * φ (q₂ i / p i) - ρ) < a * u₁ + b * u₂ := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1; simpa using hq₂_phi
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 := mul_lt_mul_of_pos_left hq₁_phi ha_pos
          have h2 := mul_le_mul_of_nonneg_left hq₂_phi.le hb
          linarith
      have hrho_eq : a * (∑ i, p i * φ (q₁ i / p i) - ρ) +
          b * (∑ i, p i * φ (q₂ i / p i) - ρ) =
          a * (∑ i, p i * φ (q₁ i / p i)) + b * (∑ i, p i * φ (q₂ i / p i)) - ρ := by
        calc _ = a * (∑ i, p i * φ (q₁ i / p i)) + b * (∑ i, p i * φ (q₂ i / p i)) -
              (a + b) * ρ := by ring
          _ = _ := by rw [hab, one_mul]
      linarith
    · change PStar - ∑ i, (a * q₁ i + b * q₂ i) * ℓ i < a * w₁ + b * w₂
      have hlin : ∑ i, (a * q₁ i + b * q₂ i) * ℓ i =
          a * (∑ i, q₁ i * ℓ i) + b * (∑ i, q₂ i * ℓ i) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcomb_ell : a * (PStar - ∑ i, q₁ i * ℓ i) + b * (PStar - ∑ i, q₂ i * ℓ i) <
          a * w₁ + b * w₂ := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1; simpa using hq₂_ell
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 := mul_lt_mul_of_pos_left hq₁_ell ha_pos
          have h2 := mul_le_mul_of_nonneg_left hq₂_ell.le hb
          linarith
      have hP_eq : a * (PStar - ∑ i, q₁ i * ℓ i) + b * (PStar - ∑ i, q₂ i * ℓ i) =
          PStar - (a * (∑ i, q₁ i * ℓ i) + b * (∑ i, q₂ i * ℓ i)) := by
        calc _ = (a + b) * PStar - (a * (∑ i, q₁ i * ℓ i) + b * (∑ i, q₂ i * ℓ i)) := by ring
          _ = _ := by rw [hab, one_mul]
      rw [hlin]
      linarith
  have hK₃_open : IsOpen K₃ := by
    rw [Metric.isOpen_iff]
    rintro ⟨s₀, u₀, w₀⟩ ⟨hs₀, q, hq_nn, hq_sum, hq_phi, hq_ell⟩
    let g₁ : ℝ → ℝ := fun s ↦ ∑ i, p i * φ (((s / s₀) * q i) / p i) - ρ
    let g₂ : ℝ → ℝ := fun s ↦ PStar - ∑ i, ((s / s₀) * q i) * ℓ i
    have hg₁_cont : ContinuousAt g₁ s₀ := by
      refine ContinuousAt.sub ?_ continuousAt_const
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      refine ContinuousAt.mul continuousAt_const ?_
      by_cases hqi : q i = 0
      · have hconst : (fun s : ℝ ↦ φ (((s / s₀) * q i) / p i)) = fun _ ↦ φ 0 := by
          ext s; simp [hqi]
        rw [hconst]
        exact continuousAt_const
      · have hqi_pos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm hqi)
        have hint : q i / p i ∈ interior (Ici (0 : ℝ)) := by
          rw [interior_Ici]
          exact div_pos hqi_pos (hp_pos i)
        have hφ_at : ContinuousAt φ (q i / p i) :=
          (hφ_conv.continuousOn_interior _ hint).continuousAt (isOpen_interior.mem_nhds hint)
        have harg : ContinuousAt (fun s : ℝ ↦ ((s / s₀) * q i) / p i) s₀ :=
          (((continuousAt_id.div_const s₀).mul_const (q i)).div_const (p i))
        have hval : ((s₀ / s₀) * q i) / p i = q i / p i := by
          rw [div_self hs₀.ne', one_mul]
        exact hφ_at.comp_of_eq harg hval
    have hg₂_cont : ContinuousAt g₂ s₀ := by
      refine ContinuousAt.sub continuousAt_const ?_
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((continuousAt_id.div_const s₀).mul_const (q i)).mul continuousAt_const
    have hg₁_val : g₁ s₀ = ∑ i, p i * φ (q i / p i) - ρ := by
      simp [g₁, div_self hs₀.ne']
    have hg₂_val : g₂ s₀ = PStar - ∑ i, q i * ℓ i := by
      simp [g₂, div_self hs₀.ne']
    let gap₁ : ℝ := (u₀ - g₁ s₀) / 2
    let gap₂ : ℝ := (w₀ - g₂ s₀) / 2
    have hgap₁_pos : 0 < gap₁ := by dsimp [gap₁]; linarith [hg₁_val]
    have hgap₂_pos : 0 < gap₂ := by dsimp [gap₂]; linarith [hg₂_val]
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg₁_cont gap₁ hgap₁_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hg₂_cont gap₂ hgap₂_pos
    let ε : ℝ := min (min (s₀ / 2) (min δ₁ δ₂)) (min gap₁ gap₂)
    have hε_pos : 0 < ε := by
      dsimp [ε]
      positivity
    refine ⟨ε, hε_pos, ?_⟩
    rintro ⟨s, u, w⟩ hw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hw
    obtain ⟨hs_dist, hu_dist, hw_dist⟩ := hw
    have hε_le_s : ε ≤ s₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le_δ₁ : ε ≤ δ₁ :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_le_δ₂ : ε ≤ δ₂ :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hε_le_gap₁ : ε ≤ gap₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hε_le_gap₂ : ε ≤ gap₂ := (min_le_right _ _).trans (min_le_right _ _)
    rw [Real.dist_eq] at hs_dist hu_dist hw_dist
    have hs_pos : 0 < s := by
      have : |s - s₀| < s₀ / 2 := hs_dist.trans_le hε_le_s
      linarith [(abs_lt.mp this).1]
    have hratio_nn : 0 ≤ s / s₀ := div_nonneg hs_pos.le hs₀.le
    refine ⟨hs_pos, (s / s₀) • q, fun i ↦ mul_nonneg hratio_nn (hq_nn i), ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq_sum]
      exact div_mul_cancel₀ _ hs₀.ne'
    · have hg₁_lt := hδ₁ (hs_dist.trans_le hε_le_δ₁)
      rw [Real.dist_eq] at hg₁_lt
      have : g₁ s < g₁ s₀ + gap₁ := by linarith [(abs_lt.mp hg₁_lt).2]
      have hu_gt : u₀ - gap₁ < u := by linarith [(abs_lt.mp hu_dist).1]
      change g₁ s < u
      dsimp [gap₁] at this hu_gt
      linarith
    · have hg₂_lt := hδ₂ (hs_dist.trans_le hε_le_δ₂)
      rw [Real.dist_eq] at hg₂_lt
      have : g₂ s < g₂ s₀ + gap₂ := by linarith [(abs_lt.mp hg₂_lt).2]
      have hw_gt : w₀ - gap₂ < w := by linarith [(abs_lt.mp hw_dist).1]
      change g₂ s < w
      dsimp [gap₂] at this hw_gt
      linarith
  have hnot_mem : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ K₃ := by
    rintro ⟨_, q, hq_nn, hq_sum, hq_phi, hq_ell⟩
    have hq_mem : IsPhiDivBall p φ ρ q := ⟨hq_nn, hq_sum, by linarith⟩
    have hle : ∑ i, q i * ℓ i ≤ PStar := le_csSup hPStar_bdd (mem_image_of_mem _ hq_mem)
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK₃_conv hK₃_open hnot_mem
  let α : ℝ := f (1, 0, 0)
  let c₁ : ℝ := f (0, 1, 0)
  let c₂ : ℝ := f (0, 0, 1)
  have hf_eq : ∀ s u w : ℝ, f (s, u, w) = s * α + u * c₁ + w * c₂ := by
    intro s u w
    have hdecomp : (s, u, w) = s • (1, 0, 0) + u • (0, 1, 0) + w • (0, 0, 1) := by
      ext <;> simp
    rw [hdecomp, f.map_add, f.map_add, f.map_smul, f.map_smul, f.map_smul]
    simp [α, c₁, c₂, smul_eq_mul]
  have hf_ineq : ∀ s u w : ℝ, (s, u, w) ∈ K₃ → α < s * α + u * c₁ + w * c₂ := by
    intro s u w hmem
    have hlt := hf (s, u, w) hmem
    rw [hf_eq s u w] at hlt
    exact hlt
  have hc₁_nn : 0 ≤ c₁ := by
    by_contra hlt
    have hc₁_neg : c₁ < 0 := not_le.mp hlt
    let w₀ : ℝ := PStar - ∑ i, p i * ℓ i + 1
    let u₀ : ℝ := (|c₂ * w₀| + 1) / (-c₁) + 1
    have hu₀_gt : -ρ < u₀ := by
      have : 0 < (|c₂ * w₀| + 1) / (-c₁) := div_pos (by positivity) (neg_pos.mpr hc₁_neg)
      dsimp [u₀]
      linarith
    have hmem : ((1 : ℝ), u₀, w₀) ∈ K₃ := by
      refine ⟨zero_lt_one, p, fun i ↦ (hp_pos i).le, hp_sum, ?_, ?_⟩
      · have hdiv : ∀ i, p i * φ (p i / p i) = 0 := fun i ↦ by
          rw [div_self (hp_pos i).ne', hφ_one, mul_zero]
        simpa [hdiv] using hu₀_gt
      · dsimp [w₀]; linarith
    have hstrict := hf_ineq 1 u₀ w₀ hmem
    have hc1_ne : -c₁ ≠ 0 := (neg_pos.mpr hc₁_neg).ne'
    have hneg_prod : u₀ * c₁ ≤ -(|c₂ * w₀| + 1) := by
      have hsub : -c₁ * u₀ = |c₂ * w₀| + 1 + (-c₁) := by
        dsimp [u₀]
        rw [mul_add, mul_div_cancel₀ _ hc1_ne, mul_one]
      linarith
    nlinarith [le_abs_self (c₂ * w₀), neg_le_abs (c₂ * w₀)]
  have hc₂_pos : 0 < c₂ := by
    by_contra hle
    have hc₂_le0 : c₂ ≤ 0 := not_lt.mp hle
    rcases eq_or_lt_of_le hc₂_le0 with hc₂_zero | hc₂_neg
    · let u₀ : ℝ := -ρ / 2
      let w₀ : ℝ := PStar - ∑ i, p i * ℓ i + 1
      have hmem : ((1 : ℝ), u₀, w₀) ∈ K₃ := by
        refine ⟨zero_lt_one, p, fun i ↦ (hp_pos i).le, hp_sum, ?_, ?_⟩
        · have hdiv : ∀ i, p i * φ (p i / p i) = 0 := fun i ↦ by
            rw [div_self (hp_pos i).ne', hφ_one, mul_zero]
          dsimp [u₀]; simp [hdiv]; linarith
        · dsimp [w₀]; linarith
      have hstrict := hf_ineq 1 u₀ w₀ hmem
      rw [hc₂_zero, mul_zero, add_zero, one_mul] at hstrict
      have : u₀ * c₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by dsimp [u₀]; linarith) hc₁_nn
      linarith
    · let u₀ : ℝ := 1
      let w₀ : ℝ := max (PStar - ∑ i, p i * ℓ i + 1) ((|c₁| + 1) / (-c₂) + 1)
      have hmem : ((1 : ℝ), u₀, w₀) ∈ K₃ := by
        refine ⟨zero_lt_one, p, fun i ↦ (hp_pos i).le, hp_sum, ?_, ?_⟩
        · have hdiv : ∀ i, p i * φ (p i / p i) = 0 := fun i ↦ by
            rw [div_self (hp_pos i).ne', hφ_one, mul_zero]
          dsimp [u₀]; simp [hdiv]; linarith
        · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hstrict := hf_ineq 1 u₀ w₀ hmem
      have hw_ge : (|c₁| + 1) / (-c₂) + 1 ≤ w₀ := le_max_right _ _
      have hc2_ne : -c₂ ≠ 0 := (neg_pos.mpr hc₂_neg).ne'
      have hneg_prod : w₀ * c₂ ≤ -(|c₁| + 1) := by
        have h1 : -c₂ * ((|c₁| + 1) / (-c₂) + 1) = |c₁| + 1 + (-c₂) := by
          rw [mul_add, mul_div_cancel₀ _ hc2_ne, mul_one]
        have h2 : (|c₁| + 1) / (-c₂) + 1 ≤ w₀ := hw_ge
        have h3 : (-c₂) * ((|c₁| + 1) / (-c₂) + 1) ≤ (-c₂) * w₀ :=
          mul_le_mul_of_nonneg_left h2 (neg_pos.mpr hc₂_neg).le
        linarith
      nlinarith [le_abs_self c₁]
  let lam : ℝ := c₁ / c₂
  let μ : ℝ := α / c₂
  have hlam_nn : 0 ≤ lam := div_nonneg hc₁_nn hc₂_pos.le
  have hq_pos_ineq : ∀ q : I → ℝ, (∀ i, 0 ≤ q i) → 0 < ∑ i, q i →
      μ + lam * ρ + ∑ i, (q i * (ℓ i - μ) - lam * (p i * φ (q i / p i))) ≤ PStar := by
    intro q hq_nn hq_sum_pos
    let s : ℝ := ∑ i, q i
    let u₀ : ℝ := ∑ i, p i * φ (q i / p i) - ρ
    let w₀ : ℝ := PStar - ∑ i, q i * ℓ i
    have hineq_raw : α ≤ s * α + u₀ * c₁ + w₀ * c₂ := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have hmem : (s, u₀ + δ / (c₁ + c₂ + 1), w₀ + δ / (c₁ + c₂ + 1)) ∈ K₃ :=
        ⟨hq_sum_pos, q, hq_nn, rfl, by linarith [div_pos hδ (by linarith : 0 < c₁ + c₂ + 1)],
          by linarith [div_pos hδ (by linarith : 0 < c₁ + c₂ + 1)]⟩
      have hstrict := hf_ineq s (u₀ + δ / (c₁ + c₂ + 1)) (w₀ + δ / (c₁ + c₂ + 1)) hmem
      have hδ_le : (δ / (c₁ + c₂ + 1)) * (c₁ + c₂) < δ := by
        have hpos : 0 < c₁ + c₂ + 1 := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
        nlinarith
      linarith
    have hdiv_c₂ : μ ≤ s * μ + u₀ * lam + w₀ := by
      have h1 : α / c₂ ≤ (s * α + u₀ * c₁ + w₀ * c₂) / c₂ :=
        div_le_div_of_nonneg_right hineq_raw hc₂_pos.le
      have h2 : (s * α + u₀ * c₁ + w₀ * c₂) / c₂ = s * (α / c₂) + u₀ * lam + w₀ := by
        dsimp [lam]; field_simp [hc₂_pos.ne']
      dsimp [μ]
      linarith
    have hsum_split : ∑ i, (q i * (ℓ i - μ) - lam * (p i * φ (q i / p i))) =
        (∑ i, q i * ℓ i) - μ * s - lam * (∑ i, p i * φ (q i / p i)) := by
      have h1 : ∑ i, q i * (ℓ i - μ) = (∑ i, q i * ℓ i) - μ * s := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, s]
        ring
      simp_rw [Finset.sum_sub_distrib, h1, ← Finset.mul_sum]
    rw [hsum_split]
    have h_alg : μ + lam * ρ + ((∑ i, q i * ℓ i) - μ * s - lam * (∑ i, p i * φ (q i / p i))) -
        PStar = μ - (s * μ + u₀ * lam + w₀) := by
      dsimp [u₀, w₀]; ring
    linarith [sub_nonpos.mpr hdiv_c₂, h_alg]
  have ht_ineq : ∀ t : I → ℝ, (∀ i, 0 ≤ t i) →
      μ + lam * ρ + ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i)) ≤ PStar := by
    intro t ht_nn
    by_cases hzero : ∀ i, t i = 0
    · have hzero_sum : ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i)) = -lam * φ 0 := by
        have hterm : ∀ i, p i * ((ℓ i - μ) * t i - lam * φ (t i)) = (-lam * φ 0) * p i := by
          intro i; simp [hzero i]; ring
        simp_rw [hterm, ← Finset.mul_sum, hp_sum, mul_one]
      rw [hzero_sum]
      have hconv0 : ∀ ε ∈ Ioo (0 : ℝ) 1,
          μ + lam * ρ - lam * (1 - ε) * φ 0 + ε * ∑ i, p i * (ℓ i - μ) ≤ PStar := by
        intro ε ⟨hε0, hε1⟩
        let qε : I → ℝ := fun i ↦ ε * p i
        have hqε_nn : ∀ i, 0 ≤ qε i := fun i ↦ mul_nonneg hε0.le (hp_pos i).le
        have hqε_sum : 0 < ∑ i, qε i := by
          simp only [qε, ← Finset.mul_sum, hp_sum, mul_one]; exact hε0
        have hraw := hq_pos_ineq qε hqε_nn hqε_sum
        have hqε_div : ∀ i, qε i / p i = ε := fun i ↦ by
          dsimp [qε]; field_simp [(hp_pos i).ne']
        have hφ_eps : φ ε ≤ (1 - ε) * φ 0 := by
          have hc := hφ_conv.2 (le_rfl : (0 : ℝ) ≤ 0) zero_le_one (by linarith : 0 ≤ 1 - ε)
            hε0.le (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hφ_one] at hc
          linarith
        have hraw_eq : ∑ i, (qε i * (ℓ i - μ) - lam * (p i * φ (qε i / p i))) =
            ε * (∑ i, p i * (ℓ i - μ)) - lam * φ ε := by
          simp only [qε, hqε_div, Finset.sum_sub_distrib]
          have hsum_eps : ∑ i, ε * p i * (ℓ i - μ) = ε * ∑ i, p i * (ℓ i - μ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          have hsum_phi : ∑ i, lam * (p i * φ ε) = lam * φ ε := by
            have hterm : ∀ i, lam * (p i * φ ε) = (lam * φ ε) * p i := fun i ↦ by ring
            simp_rw [hterm, ← Finset.mul_sum, hp_sum, mul_one]
          rw [hsum_eps, hsum_phi]
        rw [hraw_eq] at hraw
        have hmul : lam * φ ε ≤ lam * ((1 - ε) * φ 0) :=
          mul_le_mul_of_nonneg_left hφ_eps hlam_nn
        linarith
      have hdiff_le : μ + lam * ρ - lam * φ 0 - PStar ≤ 0 := by
        refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
        let C0 : ℝ := |lam * φ 0| + |∑ i, p i * (ℓ i - μ)| + 1
        let ε : ℝ := min (1 / 2) (δ / (2 * C0))
        have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
        have hε_pos : 0 < ε := by dsimp [ε]; positivity
        have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hbound := hconv0 ε ⟨hε_pos, hε_lt1⟩
        have hε_C0 : ε * C0 ≤ δ / 2 := by
          have : ε ≤ δ / (2 * C0) := min_le_right _ _
          calc ε * C0 ≤ (δ / (2 * C0)) * C0 := mul_le_mul_of_nonneg_right this hC0_pos.le
            _ = δ / 2 := by field_simp [hC0_pos.ne']
        have hrem : ε * (lam * φ 0) - ε * ∑ i, p i * (ℓ i - μ) ≤ ε * C0 := by
          have h1 : ε * (lam * φ 0) ≤ ε * |lam * φ 0| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
          have h2 : -(ε * ∑ i, p i * (ℓ i - μ)) ≤ ε * |∑ i, p i * (ℓ i - μ)| := by
            have := mul_le_mul_of_nonneg_left (neg_le_abs (∑ i, p i * (ℓ i - μ))) hε_pos.le
            linarith
          have h3 : ε * |lam * φ 0| + ε * |∑ i, p i * (ℓ i - μ)| ≤ ε * C0 := by
            dsimp [C0]; nlinarith [hε_pos]
          linarith
        have hstep1 : μ + lam * ρ - lam * φ 0 - PStar ≤ ε * C0 := by
          have hid : μ + lam * ρ - lam * φ 0 - PStar =
              (μ + lam * ρ - lam * (1 - ε) * φ 0 + ε * ∑ i, p i * (ℓ i - μ) - PStar) +
                (-(ε * (lam * φ 0)) - ε * ∑ i, p i * (ℓ i - μ)) := by ring
          have h1 : μ + lam * ρ - lam * φ 0 - PStar ≤
              -(ε * (lam * φ 0)) - ε * ∑ i, p i * (ℓ i - μ) := by
            rw [hid]
            linarith [sub_nonpos.mpr hbound]
          have h2 : -(ε * (lam * φ 0)) ≤ ε * |lam * φ 0| := by
            have := mul_le_mul_of_nonneg_left (neg_le_abs (lam * φ 0)) hε_pos.le
            linarith
          have h3 : -(ε * ∑ i, p i * (ℓ i - μ)) ≤ ε * |∑ i, p i * (ℓ i - μ)| := by
            have := mul_le_mul_of_nonneg_left (neg_le_abs (∑ i, p i * (ℓ i - μ))) hε_pos.le
            linarith
          have h4 : ε * |lam * φ 0| + ε * |∑ i, p i * (ℓ i - μ)| ≤ ε * C0 := by
            dsimp [C0]; nlinarith [hε_pos]
          linarith
        linarith
      linarith
    · push Not at hzero
      obtain ⟨i₀, hi₀⟩ := hzero
      have hi₀_pos : 0 < t i₀ := lt_of_le_of_ne (ht_nn i₀) (Ne.symm hi₀)
      let q : I → ℝ := fun i ↦ p i * t i
      have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ mul_nonneg (hp_pos i).le (ht_nn i)
      have hq_sum_pos : 0 < ∑ i, q i := by
        refine Finset.sum_pos' (fun i _ ↦ hq_nn i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        exact mul_pos (hp_pos i₀) hi₀_pos
      have hraw := hq_pos_ineq q hq_nn hq_sum_pos
      have hrew : ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i)) =
          ∑ i, (q i * (ℓ i - μ) - lam * (p i * φ (q i / p i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [q]
        rw [mul_div_cancel_left₀ _ (hp_pos i).ne']
        ring
      rwa [hrew]
  refine ⟨lam, μ, hlam_nn, ht_ineq, ?_⟩
  let dualSet := (fun t : I → ℝ ↦ ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i))) ''
    {t | ∀ i, 0 ≤ t i}
  have hdual_ne : dualSet.Nonempty := ⟨_, fun _ ↦ 0, fun _ ↦ le_rfl, rfl⟩
  have hdual_bdd : BddAbove dualSet := by
    refine ⟨PStar - (μ + lam * ρ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    linarith [ht_ineq t ht]
  refine le_antisymm ?_ ?_
  · refine csSup_le hPStar_ne ?_
    rintro _ ⟨q, hq, rfl⟩
    have hweak := phiDivergence_dro_weak_duality p φ ℓ hlam_nn μ hq hp_pos
    have hmem : (∑ i, p i * ((ℓ i - μ) * (q i / p i) - lam * φ (q i / p i))) ∈ dualSet :=
      ⟨fun i ↦ q i / p i, fun i ↦ div_nonneg (hq.1 i) (hp_pos i).le, rfl⟩
    exact hweak.trans (add_le_add_right (le_csSup hdual_bdd hmem) _)
  · have hsup_le : sSup dualSet ≤ PStar - (μ + lam * ρ) := by
      refine csSup_le hdual_ne ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [ht_ineq t ht]
    linarith

end PhiDivergenceDRO

section WassersteinDRO

/-- Finite-support Wasserstein-1 ambiguity ball around empirical measure `∑ k, w k * δ_{ξ k}`:
`q` is obtained via a transport plan `γ : Fin N → S → ℝ` of total transport cost `≤ ε`. -/
def IsWassersteinBall {N : ℕ} {S : Type*} [Fintype S] (ξ : Fin N → S) (w : Fin N → ℝ)
    (d : S → S → ℝ) (ε : ℝ) (q : S → ℝ) : Prop :=
  ∃ γ : Fin N → S → ℝ,
    (∀ k s, 0 ≤ γ k s) ∧ (∀ k, ∑ s, γ k s = w k) ∧ (∀ s, ∑ k, γ k s = q s) ∧
    ∑ k, ∑ s, d (ξ k) s * γ k s ≤ ε

/-- **Wasserstein-1 DRO Lipschitz regularization bound** `[esfahani2018]`: when loss `ℓ` is
`L`-Lipschitz (`ℓ s₁ - ℓ s₂ ≤ L * d s₁ s₂`) with `0 ≤ L`, the worst-case expected loss over the
Wasserstein-1 ball `B_W(P_N, ε)` is bounded by `E_{P_N}[ℓ] + L * ε`. -/
@[main_result, cite esfahani2018 "Theorem 6.3 / Lipschitz regularization via Wasserstein DRO"]
theorem wasserstein_dro_lipschitz_regularization {N : ℕ} {S : Type*} [Fintype S]
    {ξ : Fin N → S} {w : Fin N → ℝ} {d : S → S → ℝ} {ε L : ℝ} (hL : 0 ≤ L)
    (ℓ : S → ℝ) (hLip : ∀ s₁ s₂, ℓ s₂ - ℓ s₁ ≤ L * d s₁ s₂)
    {q : S → ℝ} (hq : IsWassersteinBall ξ w d ε q) :
    ∑ s, q s * ℓ s ≤ (∑ k, w k * ℓ (ξ k)) + L * ε := by
  obtain ⟨γ, hγ_nn, hγ_row, hγ_col, hγ_cost⟩ := hq
  calc ∑ s, q s * ℓ s = ∑ s, (∑ k, γ k s) * ℓ s := by simp_rw [hγ_col]
    _ = ∑ k, ∑ s, γ k s * ℓ s := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
    _ ≤ ∑ k, ∑ s, γ k s * (ℓ (ξ k) + L * d (ξ k) s) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (by linarith [hLip (ξ k) s]) (hγ_nn k s)
    _ = (∑ k, (∑ s, γ k s) * ℓ (ξ k)) + L * ∑ k, ∑ s, d (ξ k) s * γ k s := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
    _ ≤ (∑ k, w k * ℓ (ξ k)) + L * ε := by
          simp_rw [hγ_row]
          linarith [mul_le_mul_of_nonneg_left hγ_cost hL]

/-- **Finite-support Wasserstein-1 DRO Kantorovich–Rubinstein strong duality** `[esfahani2018]`:
for empirical distribution `(ξ, w)` (`w ≥ 0`, `∑ w = 1`, `N ≥ 1`), nonnegative ground cost `d` with
`d s s = 0`, and radius `ε ≥ 0`, both the worst-case distribution `q*` and optimal transport
multiplier `lam* ≥ 0` are attained with
`∑ s, q* s * ℓ s = lam* * ε + ∑ k, w k * max_{s ∈ S} (ℓ s - lam* * d (ξ k) s)`. -/
@[main_result, cite esfahani2018 "Theorem 4.2, finite-support Wasserstein DRO dual reformulation"]
theorem wasserstein_dro_finite_duality {N : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    {ξ : Fin N → S} {w : Fin N → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    {d : S → S → ℝ} (hd_diag : ∀ s, d s s = 0) {ε : ℝ} (hε : 0 ≤ ε) (ℓ : S → ℝ) :
    ∃ (qStar : S → ℝ) (lamStar : ℝ),
      IsWassersteinBall ξ w d ε qStar ∧ 0 ≤ lamStar ∧
      (∀ q, IsWassersteinBall ξ w d ε q → ∑ s, q s * ℓ s ≤ ∑ s, qStar s * ℓ s) ∧
      ∑ s, qStar s * ℓ s = lamStar * ε +
        ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty fun s ↦ ℓ s - lamStar * d (ξ k) s := by
  classical
  let A : Matrix (Fin N ⊕ Unit) ((Fin N × S) ⊕ Unit) ℝ := Matrix.of fun r ↦ match r with
    | Sum.inl k => Sum.elim (fun p : Fin N × S ↦ if p.1 = k then (1 : ℝ) else 0) (fun _ ↦ 0)
    | Sum.inr () => Sum.elim (fun p : Fin N × S ↦ d (ξ p.1) p.2) (fun _ ↦ 1)
  let rhs : Fin N ⊕ Unit → ℝ := Sum.elim w (fun _ ↦ ε)
  let c : (Fin N × S) ⊕ Unit → ℝ := Sum.elim (fun p : Fin N × S ↦ -ℓ p.2) (fun _ ↦ 0)
  have hA_mul (z : (Fin N × S) ⊕ Unit → ℝ) :
      A *ᵥ z = Sum.elim (fun k ↦ ∑ s : S, z (Sum.inl (k, s)))
        (fun _ ↦ (∑ k : Fin N, ∑ s : S, d (ξ k) s * z (Sum.inl (k, s))) + z (Sum.inr ())) := by
    ext r
    rcases r with k | ⟨⟩
    · simp only [A, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Fintype.sum_prod_type]
      have hite : ∀ k' : Fin N, (∑ s : S, (if k' = k then (1 : ℝ) else 0) * z (Sum.inl (k', s))) =
          if k' = k then ∑ s : S, z (Sum.inl (k, s)) else 0 := by
        intro k'
        split_ifs with hk
        · subst hk; simp
        · simp
      simp_rw [hite, Finset.sum_ite_eq']
      simp
    · simp only [A, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, Sum.elim_inr,
        Sum.elim_inl, Fintype.sum_prod_type, one_mul, Fintype.sum_unique]
  have hAT_mul (y : Fin N ⊕ Unit → ℝ) :
      Aᵀ *ᵥ y = Sum.elim (fun p : Fin N × S ↦ y (Sum.inl p.1) + y (Sum.inr ()) * d (ξ p.1) p.2)
        (fun _ ↦ y (Sum.inr ())) := by
    ext col
    rcases col with ⟨k, s⟩ | ⟨⟩
    · simp only [A, mulVec, dotProduct, transpose_apply, of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, reduceIte, Fintype.sum_unique]
      ring
    · simp [A, mulVec, dotProduct, Fintype.sum_sum_type]
  have hc_dot (z : (Fin N × S) ⊕ Unit → ℝ) :
      c ⬝ᵥ z = -∑ k : Fin N, ∑ s : S, z (Sum.inl (k, s)) * ℓ s := by
    simp [c, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_comm]
  let z₀ : (Fin N × S) ⊕ Unit → ℝ :=
    Sum.elim (fun p : Fin N × S ↦ if p.2 = ξ p.1 then w p.1 else 0) (fun _ ↦ ε)
  have hz₀_feas : IsLPPrimalFeasible A rhs z₀ := by
    refine ⟨?_, ?_⟩
    · rintro (⟨k, s⟩ | ⟨⟩)
      · dsimp [z₀]
        split_ifs
        · exact hw_nn k
        · exact le_rfl
      · exact hε
    · rw [hA_mul]
      ext (k | ⟨⟩)
      · simp [rhs, z₀]
      · simp [rhs, z₀, hd_diag]
  let ℓMax : ℝ := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hbd : ∀ z, IsLPPrimalFeasible A rhs z → -ℓMax ≤ c ⬝ᵥ z := by
    intro z hz
    have hrow : ∀ k, ∑ s : S, z (Sum.inl (k, s)) = w k := by
      intro k
      have hk := congrFun hz.2 (Sum.inl k)
      rw [hA_mul] at hk
      simpa [rhs] using hk
    have hle : ∑ k : Fin N, ∑ s : S, z (Sum.inl (k, s)) * ℓ s ≤ ℓMax := by
      calc ∑ k : Fin N, ∑ s : S, z (Sum.inl (k, s)) * ℓ s
          ≤ ∑ k : Fin N, ∑ s : S, z (Sum.inl (k, s)) * ℓMax := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' ℓ (Finset.mem_univ s))
              (hz.1 (Sum.inl (k, s)))
        _ = ∑ k : Fin N, (∑ s : S, z (Sum.inl (k, s))) * ℓMax := by
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
        _ = (∑ k : Fin N, w k) * ℓMax := by simp_rw [hrow, Finset.sum_mul]
        _ = ℓMax := by rw [hw_sum, one_mul]
    rw [hc_dot z]
    linarith
  obtain ⟨zStar, yStar, hzStar_opt, hyStar_opt, hduality⟩ :=
    lp_strong_duality_of_primal_boundedBelow ⟨z₀, hz₀_feas⟩ ⟨-ℓMax, hbd⟩
  let γStar : Fin N → S → ℝ := fun k s ↦ zStar (Sum.inl (k, s))
  let qStar : S → ℝ := fun s ↦ ∑ k, γStar k s
  let lamStar : ℝ := -yStar (Sum.inr ())
  have hqStar_ball : IsWassersteinBall ξ w d ε qStar := by
    refine ⟨γStar, fun k s ↦ hzStar_opt.1.1 (Sum.inl (k, s)), fun k ↦ ?_, fun _ ↦ rfl, ?_⟩
    · have hk := congrFun hzStar_opt.1.2 (Sum.inl k)
      rw [hA_mul] at hk
      simpa [rhs, γStar] using hk
    · have heps := congrFun hzStar_opt.1.2 (Sum.inr ())
      rw [hA_mul] at heps
      have hr : 0 ≤ zStar (Sum.inr ()) := hzStar_opt.1.1 (Sum.inr ())
      change (∑ k, ∑ s, d (ξ k) s * γStar k s) + zStar (Sum.inr ()) = ε at heps
      linarith
  have hlamStar_nn : 0 ≤ lamStar := by
    have hr := hyStar_opt.1 (Sum.inr ())
    rw [hAT_mul] at hr
    simp only [Sum.elim_inr, c] at hr
    dsimp [lamStar]
    linarith
  have hqStar_val : ∑ s, qStar s * ℓ s = ∑ k, ∑ s, γStar k s * ℓ s := by
    simp_rw [qStar, Finset.sum_mul]
    exact Finset.sum_comm
  have hsup_le : ∀ k, (Finset.univ.sup' Finset.univ_nonempty fun s ↦ ℓ s - lamStar * d (ξ k) s) ≤
      -yStar (Sum.inl k) := by
    intro k
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    have hks := hyStar_opt.1 (Sum.inl (k, s))
    rw [hAT_mul] at hks
    simp only [Sum.elim_inl, c] at hks
    dsimp [lamStar]
    linarith
  have hdual_val : ∑ s, qStar s * ℓ s = lamStar * ε - ∑ k, w k * yStar (Sum.inl k) := by
    have hrhs : rhs ⬝ᵥ yStar = (∑ k, w k * yStar (Sum.inl k)) + ε * yStar (Sum.inr ()) := by
      simp [rhs, dotProduct, Fintype.sum_sum_type]
    rw [hc_dot zStar, hrhs] at hduality
    dsimp [lamStar]
    linarith [hqStar_val]
  have hweak_all : ∀ q, IsWassersteinBall ξ w d ε q →
      ∑ s, q s * ℓ s ≤ lamStar * ε +
        ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty fun s ↦ ℓ s - lamStar * d (ξ k) s := by
    intro q ⟨γ, hγ_nn, hγ_row, hγ_col, hγ_cost⟩
    calc ∑ s, q s * ℓ s = ∑ k, ∑ s, γ k s * ℓ s := by
          simp_rw [← hγ_col, Finset.sum_mul]
          exact Finset.sum_comm
      _ ≤ ∑ k, ∑ s, γ k s *
            ((Finset.univ.sup' Finset.univ_nonempty fun s' ↦ ℓ s' - lamStar * d (ξ k) s') +
              lamStar * d (ξ k) s) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          have hle := Finset.le_sup' (fun s' ↦ ℓ s' - lamStar * d (ξ k) s') (Finset.mem_univ s)
          exact mul_le_mul_of_nonneg_left (by linarith) (hγ_nn k s)
      _ = (∑ k, w k * Finset.univ.sup' Finset.univ_nonempty fun s ↦ ℓ s - lamStar * d (ξ k) s) +
            lamStar * ∑ k, ∑ s, d (ξ k) s * γ k s := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ_row, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      _ ≤ lamStar * ε +
            ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty fun s ↦ ℓ s - lamStar * d (ξ k) s := by
          linarith [mul_le_mul_of_nonneg_left hγ_cost hlamStar_nn]
  have heq_exact : ∑ s, qStar s * ℓ s = lamStar * ε +
      ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty fun s ↦ ℓ s - lamStar * d (ξ k) s := by
    refine le_antisymm (hweak_all qStar hqStar_ball) ?_
    have hsum_le : ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ ℓ s - lamStar * d (ξ k) s) ≤ -∑ k, w k * yStar (Sum.inl k) := by
      have h1 : ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty
          (fun s ↦ ℓ s - lamStar * d (ξ k) s) ≤ ∑ k, w k * (-yStar (Sum.inl k)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hsup_le k) (hw_nn k)
      simpa [mul_neg, Finset.sum_neg_distrib] using h1
    linarith
  refine ⟨qStar, lamStar, hqStar_ball, hlamStar_nn, ?_, heq_exact⟩
  intro q hq
  exact (hweak_all q hq).trans heq_exact.symm.le

end WassersteinDRO

end DistributionallyRobustOptimization
