/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Normed.KreinRutmanTheorem
import OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Regression tests for Weak and Strong Krein–Rutman Theorems

Verifies:
1. **Classical Perron–Frobenius Theorem (`perron_frobenius_pos_matrix`)**:
   for arbitrary `n ≥ 1` and ANY entrywise strictly positive real matrix
   `A : Matrix (Fin n) (Fin n) ℝ` (`∀ i j, 0 < A i j`), yields positive spectral radius `r`,
   a strictly positive eigenvector `∀ i, 0 < v i`, algebraic/geometric simplicity,
   dual eigenvector with `finrank ker (r • 1 - A*) = 1` and algebraic simplicity, and uniqueness.
2. **Infinite-Dimensional Jentzsch Integral Operator (`jentzsch_integral_operator`)**:
   on `C(Icc (0 : ℝ) 1, ℝ)` with strictly positive continuous kernel `k(x, y) = 1 + x * y`,
   compactness is proved via Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`), and
   `krein_rutman_strong` yields a strictly positive eigenfunction, algebraically simple principal
   eigenvalue, strictly positive dual eigenvector, and uniqueness of the positive eigenpair.
3. **Non-Solid Total Cone Test (`total_cone_l2_krein_rutman_test`)**:
   on `ℓ²(ℕ, ℝ)` with nonnegative cone `nonnegL2`, proves `interior nonnegL2 = ∅`,
   `closure (nonnegL2 - nonnegL2) = Set.univ`, and applies `krein_rutman_weak` to a rank-1
   compact positive operator with `opSpecRadius = 1`.
4. **Counterexample (`diag_one_one_not_simple`)**:
   the identity operator `diag(1, 1)` on `Fin 2 → ℝ` is compact and positive on the nonnegative
   orthant with `opSpecRadius = 1 > 0`, fails strong positivity, and has `finrank ker = 2 ≠ 1`
   with two linearly independent positive eigenvectors.
-/

open Metric Set Filter Topology Module MeasureTheory
open scoped BigOperators Matrix ContinuousMap BoundedContinuousFunction Pointwise ENNReal
open OptimizationDynamics.Foundations.Analysis.Normed.KreinRutmanTheorem
open OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm

section PerronFrobenius

/-- The nonnegative orthant `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}` as a `ProperCone ℝ (Fin n → ℝ)`. -/
def nonnegOrthant (n : ℕ) : ProperCone ℝ (Fin n → ℝ) where
  carrier := {x | ∀ i, 0 ≤ x i}
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
  zero_mem' _ := le_rfl
  smul_mem' c _ hx i := mul_nonneg c.2 (hx i)
  isClosed' := by
    have : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x | 0 ≤ x i} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

lemma salient_nonnegOrthant (n : ℕ) :
    ((nonnegOrthant n : ConvexCone ℝ (Fin n → ℝ))).Salient := by
  intro x hx hx0 hneg
  apply hx0; ext i
  exact le_antisymm (by simpa using hneg i) (hx i)

lemma mem_interior_nonnegOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ interior (nonnegOrthant n : Set (Fin n → ℝ)) ↔ ∀ i, 0 < x i := by
  constructor
  · intro hx i
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hmem : Function.update x i (x i - δ / 2) ∈ nonnegOrthant n :=
      interior_subset <| hball <| by
        rw [mem_ball, dist_eq_norm]
        refine (pi_norm_lt_iff hδ_pos).mpr fun j ↦ ?_
        by_cases hj : j = i
        · subst hj
          simp [Function.update_self, abs_of_pos hδ_pos]; linarith
        · simp [Function.update_of_ne hj, hδ_pos]
    have := hmem i
    simp [Function.update_self] at this
    linarith
  · intro hpos
    by_cases hn : n = 0
    · subst hn
      have : (nonnegOrthant 0 : Set (Fin 0 → ℝ)) = Set.univ := by
        ext y; simp [nonnegOrthant]
      simp [this]
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    set δ : ℝ := x i₀
    have hδ_pos : 0 < δ := hpos i₀
    refine mem_interior_iff_mem_nhds.mpr <|
      Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, fun y hy i ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hy
    have hi : |y i - x i| < δ := (norm_le_pi_norm (y - x) i).trans_lt hy
    have hmin : δ ≤ x i := hi₀ i (Finset.mem_univ i)
    linarith [(abs_lt.mp hi).1]

/-- Matrix multiplication `x ↦ A *ᵥ x` as a continuous linear operator on `Fin n → ℝ`. -/
noncomputable def matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  A.mulVecLin.toContinuousLinearMap

/-- **Classical Perron–Frobenius Theorem** for arbitrary `n ≥ 1` and any entrywise strictly
positive real matrix `A`, deduced directly from `krein_rutman_strong`. -/
theorem perron_frobenius_pos_matrix {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) :
    let T := matCLM A
    let r := opSpecRadius T
    0 < r ∧
      ∃ v : Fin n → ℝ,
        (∀ i, 0 < v i) ∧
        A *ᵥ v = r • v ∧
        Module.finrank ℝ (LinearMap.ker (r • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) - T).toLinearMap)
          = 1 ∧
        LinearMap.ker (((r • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) - T).toLinearMap) ^ 2) =
          LinearMap.ker (r • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) - T).toLinearMap ∧
        (∃ φ ∈ dualCone (nonnegOrthant n),
          (∀ x ∈ nonnegOrthant n, x ≠ 0 → 0 < φ x) ∧
          clmDual T φ = r • φ ∧
          Module.finrank ℝ
            (LinearMap.ker
              (r • (1 : StrongDual ℝ (Fin n → ℝ) →L[ℝ] StrongDual ℝ (Fin n → ℝ)) -
                clmDual T).toLinearMap) = 1 ∧
          LinearMap.ker
            (((r • (1 : StrongDual ℝ (Fin n → ℝ) →L[ℝ] StrongDual ℝ (Fin n → ℝ)) -
                clmDual T).toLinearMap) ^ 2) =
            LinearMap.ker
              (r • (1 : StrongDual ℝ (Fin n → ℝ) →L[ℝ] StrongDual ℝ (Fin n → ℝ)) -
                clmDual T).toLinearMap) ∧
        (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 → ∀ μ : ℝ, A *ᵥ w = μ • w →
          μ = r ∧ ∃ c : ℝ, 0 < c ∧ w = c • v) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK_ne : ∃ x ∈ nonnegOrthant n, x ≠ 0 := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun h ↦ ?_⟩
    have := congrFun h ⟨0, hn⟩
    norm_num at this
  have hcomp : IsCompactOperator (matCLM A) :=
    isCompactOperator_of_finiteDimensional_range (Submodule.finiteDimensional_of_le le_top)
  have hstr : ∀ x ∈ nonnegOrthant n, x ≠ 0 →
      matCLM A x ∈ interior (nonnegOrthant n : Set (Fin n → ℝ)) := by
    intro x hx hx0
    rw [mem_interior_nonnegOrthant_iff]
    intro i
    have hex : ∃ j : Fin n, 0 < x j := by
      by_contra h
      push Not at h
      apply hx0; ext j
      exact le_antisymm (h j) (hx j)
    obtain ⟨j₀, hj₀⟩ := hex
    change 0 < ∑ j : Fin n, A i j * x j
    exact lt_of_lt_of_le (mul_pos (hA i j₀) hj₀)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA i j).le (hx j)) (Finset.mem_univ j₀))
  obtain ⟨hr, v, hv_int, hv_eig, hfin, halg, hdual, huniq⟩ :=
    krein_rutman_strong (salient_nonnegOrthant n) hK_ne hcomp hstr
  exact ⟨hr, v, mem_interior_nonnegOrthant_iff.mp hv_int, hv_eig, hfin, halg, hdual, huniq⟩

end PerronFrobenius

section Jentzsch

/-- Unit interval `[0, 1]`. -/
abbrev UnitI : Type := Icc (0 : ℝ) 1

/-- Nonnegative continuous functions on `[0, 1]` as a `ProperCone ℝ C(UnitI, ℝ)`. -/
def nonnegContCone : ProperCone ℝ C(UnitI, ℝ) where
  carrier := {f | ∀ x : UnitI, 0 ≤ f x}
  add_mem' hf hg x := add_nonneg (hf x) (hg x)
  zero_mem' _ := le_rfl
  smul_mem' c _ hf x := mul_nonneg c.2 (hf x)
  isClosed' := by
    have : {f : C(UnitI, ℝ) | ∀ x : UnitI, 0 ≤ f x} = ⋂ x : UnitI, {f | 0 ≤ f x} := by
      ext f; simp
    rw [this]
    exact isClosed_iInter fun x ↦ by
      have hcont : Continuous (fun f : C(UnitI, ℝ) ↦ f x) :=
        continuous_eval.comp (continuous_id.prodMk continuous_const)
      exact isClosed_Ici.preimage hcont

lemma salient_nonnegContCone :
    ((nonnegContCone : ConvexCone ℝ C(UnitI, ℝ))).Salient := by
  intro f hf hf0 hneg
  apply hf0; ext x
  exact le_antisymm (by simpa using hneg x) (hf x)

lemma mem_interior_nonnegContCone_of_forall_pos {f : C(UnitI, ℝ)} (hpos : ∀ x : UnitI, 0 < f x) :
    f ∈ interior (nonnegContCone : Set C(UnitI, ℝ)) := by
  have hne : (Set.univ : Set UnitI).Nonempty := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, trivial⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn hne f.continuous.continuousOn
  set δ : ℝ := f x₀
  have hδ_pos : 0 < δ := hpos x₀
  refine mem_interior_iff_mem_nhds.mpr <|
    Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, fun g hg x ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hg
  have hx : |g x - f x| < δ := (ContinuousMap.norm_coe_le_norm (g - f) x).trans_lt hg
  have hmin : δ ≤ f x := hx₀ trivial
  linarith [(abs_lt.mp hx).1]

/-- Extend `f : C(UnitI, ℝ)` to `ℝ` by clamping to `[0, 1]`. -/
def clampUnit (y : ℝ) : UnitI :=
  ⟨max 0 (min 1 y), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clampUnit_of_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : (clampUnit y).1 = y := by
  simp [clampUnit, min_eq_right hy.2, max_eq_right hy.1]

lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- Pointwise kernel formula for the Jentzsch operator `k(x, y) = 1 + x * y`. -/
noncomputable def jentzschApply (f : C(UnitI, ℝ)) (x : UnitI) : ℝ :=
  ∫ y in (0 : ℝ)..1, (1 + x.1 * y) * f (clampUnit y)

lemma jentzschApply_lipschitz (f : C(UnitI, ℝ)) (x₁ x₂ : UnitI) :
    |jentzschApply f x₁ - jentzschApply f x₂| ≤ ‖f‖ * |x₁.1 - x₂.1| := by
  have hint : ∀ x : UnitI, IntervalIntegrable
      (fun y : ℝ ↦ (1 + x.1 * y) * f (clampUnit y)) volume 0 1 := fun x ↦
    ((continuous_const.add (continuous_const.mul continuous_id)).mul
      (f.continuous.comp continuous_clampUnit)).intervalIntegrable 0 1
  dsimp [jentzschApply]
  rw [← intervalIntegral.integral_sub (hint x₁) (hint x₂)]
  have hrew : (fun y : ℝ ↦ (1 + x₁.1 * y) * f (clampUnit y) - (1 + x₂.1 * y) * f (clampUnit y)) =
      fun y : ℝ ↦ (x₁.1 - x₂.1) * (y * f (clampUnit y)) := by
    ext y; ring
  rw [hrew, intervalIntegral.integral_const_mul, abs_mul]
  have hbd : |∫ y in (0 : ℝ)..1, y * f (clampUnit y)| ≤ ‖f‖ := by
    calc |∫ y in (0 : ℝ)..1, y * f (clampUnit y)|
        ≤ ∫ y in (0 : ℝ)..1, |y * f (clampUnit y)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, ‖f‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun y hy ↦ ?_
          · exact (continuous_id.mul
              (f.continuous.comp continuous_clampUnit)).abs.intervalIntegrable 0 1
          · exact continuous_const.intervalIntegrable 0 1
          · rw [abs_mul, abs_of_nonneg hy.1]
            exact (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) hy.1).trans
              (by nlinarith [hy.2, norm_nonneg f])
      _ = ‖f‖ := by simp
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

lemma jentzschApply_bound (f : C(UnitI, ℝ)) (x : UnitI) :
    |jentzschApply f x| ≤ 2 * ‖f‖ := by
  calc |∫ y in (0 : ℝ)..1, (1 + x.1 * y) * f (clampUnit y)|
      ≤ ∫ y in (0 : ℝ)..1, |(1 + x.1 * y) * f (clampUnit y)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, 2 * ‖f‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun y hy ↦ ?_
        · exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
            (f.continuous.comp continuous_clampUnit)).abs.intervalIntegrable 0 1
        · exact continuous_const.intervalIntegrable 0 1
        · have h1 : 0 ≤ 1 + x.1 * y := by nlinarith [x.2.1, hy.1]
          have h2 : 1 + x.1 * y ≤ 2 := by nlinarith [x.2.1, x.2.2, hy.1, hy.2]
          rw [abs_mul, abs_of_nonneg h1]
          exact mul_le_mul h2 (ContinuousMap.norm_coe_le_norm f _) (abs_nonneg _) (by linarith)
    _ = 2 * ‖f‖ := by simp

/-- The Jentzsch integral operator `(K f)(x) = ∫₀¹ (1 + x y) f(y) dy` on `C([0, 1], ℝ)`. -/
noncomputable def jentzschOp : C(UnitI, ℝ) →L[ℝ] C(UnitI, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨jentzschApply f, Metric.continuous_iff.mpr fun x ε hε ↦ by
          by_cases hf : ‖f‖ = 0
          · exact ⟨1, zero_lt_one, fun x' _ ↦ by
              rw [Real.dist_eq]
              exact (jentzschApply_lipschitz f x' x).trans_lt (by simp [hf, hε])⟩
          · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
            refine ⟨ε / ‖f‖, by positivity, fun x' hx' ↦ ?_⟩
            rw [Real.dist_eq]
            calc |jentzschApply f x' - jentzschApply f x|
                ≤ ‖f‖ * |x'.1 - x.1| := jentzschApply_lipschitz f x' x
              _ < ‖f‖ * (ε / ‖f‖) := mul_lt_mul_of_pos_left
                  (by simpa [Subtype.dist_eq, Real.dist_eq] using hx') hf_pos
              _ = ε := mul_div_cancel₀ ε hf_pos.ne'⟩
      map_add' := fun f g ↦ by
        ext x
        have hint : ∀ h : C(UnitI, ℝ), IntervalIntegrable
            (fun y : ℝ ↦ (1 + x.1 * y) * h (clampUnit y)) volume 0 1 := fun h ↦
          ((continuous_const.add (continuous_const.mul continuous_id)).mul
            (h.continuous.comp continuous_clampUnit)).intervalIntegrable 0 1
        dsimp [jentzschApply]
        simp_rw [mul_add]
        exact intervalIntegral.integral_add (hint f) (hint g)
      map_smul' := fun c f ↦ by
        ext x
        dsimp [jentzschApply]
        have heq : (fun y : ℝ ↦ (1 + x.1 * y) * (c * f (clampUnit y))) =
            fun y : ℝ ↦ c * ((1 + x.1 * y) * f (clampUnit y)) := by ext y; ring
        rw [heq, intervalIntegral.integral_const_mul] }
    2 fun f ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      exact jentzschApply_bound f x

/-- Compactness of `jentzschOp` via Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`). -/
lemma isCompactOperator_jentzschOp : IsCompactOperator jentzschOp := by
  let toBCF : C(UnitI, ℝ) →ₗᵢ[ℝ] (UnitI →ᵇ ℝ) :=
    { toFun := BoundedContinuousFunction.mkOfCompact
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl
      norm_map' := fun f ↦ by
        refine le_antisymm ?_ ?_
        · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦
            ContinuousMap.norm_coe_le_norm f x
        · exact (ContinuousMap.norm_le f (norm_nonneg _)).mpr fun x ↦
            BoundedContinuousFunction.norm_coe_le_norm
              (BoundedContinuousFunction.mkOfCompact f) x }
  set A : Set (UnitI →ᵇ ℝ) := (fun f : C(UnitI, ℝ) ↦ toBCF (jentzschOp f)) '' closedBall 0 1
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) 2) (isCompact_closedBall 0 2) A
      (by
        rintro _ x ⟨f, hf, rfl⟩
        rw [mem_closedBall, dist_zero_right] at hf ⊢
        calc |jentzschApply f x| ≤ 2 * ‖f‖ := jentzschApply_bound f x
          _ ≤ 2 * 1 := by linarith
          _ = 2 := mul_one 2)
      (by
        intro x
        rw [Metric.equicontinuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun y hy g ↦ ?_⟩
        obtain ⟨f, hf, hfg⟩ := g.2
        have hf1 : ‖f‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hf
        have heq_f : (g.1 : UnitI → ℝ) = jentzschApply f := by
          ext z; rw [← hfg]; rfl
        rw [heq_f, Real.dist_eq]
        calc |jentzschApply f x - jentzschApply f y|
            ≤ ‖f‖ * |x.1 - y.1| := jentzschApply_lipschitz f x y
          _ ≤ 1 * |x.1 - y.1| := mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)
          _ = dist x y := by rw [one_mul, Subtype.dist_eq, Real.dist_eq]
          _ < ε := by rwa [dist_comm])
  have hsurj : Function.Surjective toBCF := fun g ↦ ⟨g.toContinuousMap, by ext x; rfl⟩
  have hclosed_img : IsCompact (toBCF ⁻¹' closure A) :=
    toBCF.isometry.isClosedEmbedding.isInducing.isCompact_iff.mpr
      (by rwa [Set.image_preimage_eq _ hsurj])
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall jentzschOp.toLinearMap
    zero_lt_one).mpr ?_
  have heq : closure (jentzschOp '' closedBall (0 : C(UnitI, ℝ)) 1) = toBCF ⁻¹' closure A := by
    rw [show A = toBCF '' (jentzschOp '' closedBall 0 1) by simp [A, Set.image_image]]
    rw [toBCF.isometry.isClosedEmbedding.closure_image_eq]
    exact (Set.preimage_image_eq _ toBCF.injective).symm
  simpa [heq] using hclosed_img

/-- Strong positivity of `jentzschOp`: if `f ≥ 0` and `f ≠ 0`, then `(K f)(x) > 0` for all
`x ∈ [0, 1]`. -/
lemma jentzschOp_strongly_positive :
    ∀ f ∈ nonnegContCone, f ≠ 0 → jentzschOp f ∈ interior (nonnegContCone : Set C(UnitI, ℝ)) := by
  intro f hf hf0
  refine mem_interior_nonnegContCone_of_forall_pos fun x ↦ ?_
  have hex : ∃ y₀ : UnitI, 0 < f y₀ := by
    by_contra h
    push Not at h
    apply hf0; ext y
    exact le_antisymm (h y) (hf y)
  obtain ⟨y₀, hy₀⟩ := hex
  set g : ℝ → ℝ := fun y ↦ (1 + x.1 * y) * f (clampUnit y)
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul
      (f.continuous.comp continuous_clampUnit)
  have hg_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ g y := fun y hy ↦
    mul_nonneg (by nlinarith [x.2.1, hy.1]) (hf (clampUnit y))
  have hg_pos : 0 < g y₀.1 := by
    have hcl : clampUnit y₀.1 = y₀ := Subtype.ext (clampUnit_of_mem y₀.2)
    dsimp [g]; rw [hcl]
    exact mul_pos (by nlinarith [x.2.1, y₀.2.1]) hy₀
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const hg_cont) y₀.1 (show g y₀.1 / 2 < g y₀.1 by linarith)
  set a : ℝ := max 0 (y₀.1 - δ / 2)
  set b : ℝ := min 1 (y₀.1 + δ / 2)
  have hab : a < b := by
    dsimp [a, b]
    have h1 := y₀.2.1
    have h2 := y₀.2.2
    exact lt_min (max_lt (by norm_num) (by linarith)) (max_lt (by linarith) (by linarith))
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hsub_pos : 0 < ∫ y in a..b, g y := by
    calc (0 : ℝ) < (g y₀.1 / 2) * (b - a) := mul_pos (by linarith) (by linarith)
      _ = ∫ _ in a..b, g y₀.1 / 2 := by simp; ring
      _ ≤ ∫ y in a..b, g y := by
          refine intervalIntegral.integral_mono_on hab.le
            (continuous_const.intervalIntegrable a b) (hg_cont.intervalIntegrable a b) fun y hy ↦ ?_
          have hmem : y ∈ ball y₀.1 δ := by
            rw [Real.ball_eq_Ioo]
            exact ⟨lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hy.1),
              lt_of_le_of_lt hy.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
          exact (hball hmem).le
  have hsplit1 : (∫ y in (0 : ℝ)..a, g y) + (∫ y in a..b, g y) = ∫ y in (0 : ℝ)..b, g y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 a)
      (hg_cont.intervalIntegrable (μ := volume) a b)
  have hsplit2 : (∫ y in (0 : ℝ)..b, g y) + (∫ y in b..1, g y) = ∫ y in (0 : ℝ)..1, g y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 b)
      (hg_cont.intervalIntegrable (μ := volume) b 1)
  have h0a : 0 ≤ ∫ y in (0 : ℝ)..a, g y :=
    intervalIntegral.integral_nonneg ha0 fun y hy ↦ hg_nn y ⟨hy.1, hy.2.trans (hab.le.trans hb1)⟩
  have hb1_nn : 0 ≤ ∫ y in b..1, g y :=
    intervalIntegral.integral_nonneg hb1 fun y hy ↦ hg_nn y ⟨ha0.trans (hab.le.trans hy.1), hy.2⟩
  change 0 < ∫ y in (0 : ℝ)..1, g y
  linarith [hsplit1, hsplit2, h0a, hb1_nn, hsub_pos]

/-- **Jentzsch's Theorem (1912)** for the infinite-dimensional integral operator
`(K f)(x) = ∫₀¹ (1 + x y) f(y) dy` on `C([0, 1], ℝ)`, deduced from `krein_rutman_strong`. -/
theorem jentzsch_integral_operator :
    let r := opSpecRadius jentzschOp
    0 < r ∧
      ∃ v ∈ interior (nonnegContCone : Set C(UnitI, ℝ)),
        jentzschOp v = r • v ∧
        Module.finrank ℝ
          (LinearMap.ker (r • (1 : C(UnitI, ℝ) →L[ℝ] C(UnitI, ℝ)) - jentzschOp).toLinearMap) = 1 ∧
        LinearMap.ker
          (((r • (1 : C(UnitI, ℝ) →L[ℝ] C(UnitI, ℝ)) - jentzschOp).toLinearMap) ^ 2) =
          LinearMap.ker (r • (1 : C(UnitI, ℝ) →L[ℝ] C(UnitI, ℝ)) - jentzschOp).toLinearMap ∧
        (∃ φ ∈ dualCone nonnegContCone,
          (∀ f ∈ nonnegContCone, f ≠ 0 → 0 < φ f) ∧
          clmDual jentzschOp φ = r • φ ∧
          Module.finrank ℝ
            (LinearMap.ker
              (r • (1 : StrongDual ℝ C(UnitI, ℝ) →L[ℝ] StrongDual ℝ C(UnitI, ℝ)) -
                clmDual jentzschOp).toLinearMap) = 1 ∧
          LinearMap.ker
            (((r • (1 : StrongDual ℝ C(UnitI, ℝ) →L[ℝ] StrongDual ℝ C(UnitI, ℝ)) -
                clmDual jentzschOp).toLinearMap) ^ 2) =
            LinearMap.ker
              (r • (1 : StrongDual ℝ C(UnitI, ℝ) →L[ℝ] StrongDual ℝ C(UnitI, ℝ)) -
                clmDual jentzschOp).toLinearMap) ∧
        (∀ w ∈ nonnegContCone, w ≠ 0 → ∀ μ : ℝ, jentzschOp w = μ • w →
          μ = r ∧ ∃ c : ℝ, 0 < c ∧ w = c • v) := by
  have hK_ne : ∃ f ∈ nonnegContCone, f ≠ 0 := by
    refine ⟨ContinuousMap.const UnitI 1, fun _ ↦ zero_le_one, fun h ↦ ?_⟩
    have := congrArg (fun g : C(UnitI, ℝ) ↦ g ⟨0, ⟨le_rfl, zero_le_one⟩⟩) h
    norm_num at this
  exact krein_rutman_strong salient_nonnegContCone hK_ne isCompactOperator_jentzschOp
    jentzschOp_strongly_positive

end Jentzsch

section Counterexample

/-- **Counterexample**: `diag(1, 1) = 1` on `Fin 2 → ℝ` is compact and positive on the
nonnegative orthant with `opSpecRadius 1 = 1 > 0`, fails strong positivity, and has
`finrank ker (1 • 1 - 1) = 2 ≠ 1` (showing strong positivity is necessary for simplicity and
uniqueness). -/
theorem diag_one_one_not_simple :
    let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := 1
    IsCompactOperator T ∧
      (∀ x ∈ nonnegOrthant 2, T x ∈ nonnegOrthant 2) ∧
      opSpecRadius T = 1 ∧
      ¬ (∀ x ∈ nonnegOrthant 2, x ≠ 0 → T x ∈ interior (nonnegOrthant 2 : Set (Fin 2 → ℝ))) ∧
      Module.finrank ℝ
        (LinearMap.ker ((1 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T).toLinearMap) = 2 := by
  refine ⟨isCompactOperator_of_finiteDimensional_range (Submodule.finiteDimensional_of_le le_top),
    fun _ hx ↦ hx, ?_, ?_, ?_⟩
  · simp [opSpecRadius]
  · intro hstr
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have he₀_mem : e₀ ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [e₀]
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e₀] at this
    have hint := mem_interior_nonnegOrthant_iff.mp (hstr e₀ he₀_mem he₀_ne) 1
    simp [e₀] at hint
  · have hker : LinearMap.ker
        ((1 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - 1).toLinearMap = ⊤ := by
      ext x; simp
    rw [hker, finrank_top, Module.finrank_pi_fintype]
    simp

end Counterexample

section TotalConeL2

/-- The Hilbert sequence space `ℓ²(ℕ, ℝ)`. -/
abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The nonnegative cone `{x ∈ ℓ²(ℕ, ℝ) | ∀ n, 0 ≤ x n}` as a `ProperCone ℝ L2Seq`. -/
def nonnegL2 : ProperCone ℝ L2Seq where
  carrier := {x | ∀ n : ℕ, 0 ≤ x.1 n}
  add_mem' hx hy n := add_nonneg (hx n) (hy n)
  zero_mem' _ := le_rfl
  smul_mem' c _ hx n := mul_nonneg c.2 (hx n)
  isClosed' := by
    have : {x : L2Seq | ∀ n : ℕ, 0 ≤ x.1 n} = ⋂ n : ℕ, {x : L2Seq | 0 ≤ x.1 n} := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun n ↦ ?_
    change IsClosed ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n) ⁻¹' Ici (0 : ℝ))
    exact isClosed_Ici.preimage (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous

/-- **Non-solid total-cone Krein–Rutman test on `ℓ²(ℕ, ℝ)`**:
`nonnegL2` is salient and total (`closure (K - K) = univ`, in fact `K - K = univ`), yet has
**empty interior** (`interior nonnegL2 = ∅`). Applying `krein_rutman_weak` to the compact positive
rank-1 projection `T x := x 0 • e₀` (`opSpecRadius T = 1 > 0`) yields nonzero primal and dual
eigenvectors in `nonnegL2` and `dualCone nonnegL2`. -/
theorem total_cone_l2_krein_rutman_test :
    let e₀ : L2Seq := lp.single 2 (0 : ℕ) (1 : ℝ)
    let T : L2Seq →L[ℝ] L2Seq := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).smulRight e₀
    interior (nonnegL2 : Set L2Seq) = ∅ ∧
      closure ((nonnegL2 : Set L2Seq) - (nonnegL2 : Set L2Seq)) = Set.univ ∧
      (∃ v ∈ nonnegL2, v ≠ 0 ∧ T v = opSpecRadius T • v) ∧
      (∃ φ ∈ dualCone nonnegL2, φ ≠ 0 ∧ clmDual T φ = opSpecRadius T • φ) := by
  let e₀ : L2Seq := lp.single 2 (0 : ℕ) (1 : ℝ)
  let T : L2Seq →L[ℝ] L2Seq := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).smulRight e₀
  have hsal : (nonnegL2 : ConvexCone ℝ L2Seq).Salient := fun x hx hx0 hnx ↦ by
    apply hx0; ext n
    have h1 : 0 ≤ x.1 n := hx n
    have h2 : 0 ≤ -x.1 n := hnx n
    change x.1 n = 0
    linarith
  have hempty : interior (nonnegL2 : Set L2Seq) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum : Summable (fun n : ℕ ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
      simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num] using (memℓp_gen_iff h2).mp x.2
    have ht0 : Tendsto (fun n : ℕ ↦ ‖x.1 n‖ ^ (2 : ℝ)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hev : ∀ᶠ n : ℕ in atTop, ‖x.1 n‖ ^ (2 : ℝ) < (ε / 2) ^ (2 : ℝ) :=
      ht0.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := hev.exists
    have hlt : |x.1 N| < ε / 2 := by
      have hsq : |x.1 N| ^ (2 : ℝ) < (ε / 2) ^ (2 : ℝ) := by simpa [Real.norm_eq_abs] using hN
      have hr := Real.rpow_lt_rpow (by positivity) hsq (show (0 : ℝ) < 1 / 2 by norm_num)
      simpa only [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (by positivity : 0 ≤ ε / 2),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] using hr
    let y : L2Seq := x - (ε / 2) • lp.single 2 N (1 : ℝ)
    have hdist : dist y x < ε := by
      rw [dist_eq_norm]
      have hsub : y - x = -((ε / 2) • lp.single 2 N (1 : ℝ)) := by dsimp [y]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
      linarith
    have hym : y ∈ nonnegL2 := interior_subset (hball hdist)
    have hyn : 0 ≤ y.1 N := hym N
    have hyval : y.1 N = x.1 N - ε / 2 := by
      dsimp [y]
      change x.1 N - (ε / 2) * (lp.single 2 N (1 : ℝ) : L2Seq).1 N = x.1 N - ε / 2
      simp
    rw [hyval] at hyn
    linarith [(abs_lt.mp hlt).2]
  have htotal : closure ((nonnegL2 : Set L2Seq) - (nonnegL2 : Set L2Seq)) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ subset_closure ?_
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hmem_pos : Memℓp (fun n : ℕ ↦ max (x.1 n) 0) 2 := by
      rw [memℓp_gen_iff h2]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((memℓp_gen_iff h2).mp x.2)
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hmem_neg : Memℓp (fun n : ℕ ↦ max (-x.1 n) 0) 2 := by
      rw [memℓp_gen_iff h2]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((memℓp_gen_iff h2).mp x.2)
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    refine ⟨⟨fun n ↦ max (x.1 n) 0, hmem_pos⟩, fun n ↦ le_max_right _ _,
      ⟨fun n ↦ max (-x.1 n) 0, hmem_neg⟩, fun n ↦ le_max_right _ _, ?_⟩
    ext n
    change max (x.1 n) 0 - max (-x.1 n) 0 = x.1 n
    rcases le_total (x.1 n) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hcomp : IsCompactOperator T := by
    have hle : LinearMap.range T.toLinearMap ≤ ℝ ∙ e₀ := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨x.1 0, rfl⟩
    have : FiniteDimensional ℝ (ℝ ∙ e₀) :=
      Module.Finite.span_of_finite ℝ (Set.finite_singleton e₀)
    exact isCompactOperator_of_finiteDimensional_range (Submodule.finiteDimensional_of_le hle)
  have hpos : ∀ x ∈ nonnegL2, T x ∈ nonnegL2 := fun x hx n ↦ by
    change 0 ≤ (x.1 0 • e₀).1 n
    by_cases h0 : n = 0
    · subst h0; simpa [e₀] using hx 0
    · simp [e₀, h0]
  have hTe0 : T e₀ = e₀ := by
    ext m
    change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 e₀) * e₀.1 m = e₀.1 m
    have heval : lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 e₀ = 1 := by
      change (lp.single 2 (0 : ℕ) (1 : ℝ) : L2Seq).1 0 = 1
      simp
    rw [heval, one_mul]
  have hpow : ∀ n : ℕ, 1 ≤ n → T ^ n = T := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ', ih (Nat.succ_pos k)]
      ext x m
      change (T (x.1 0 • e₀)).1 m = (T x).1 m
      rw [map_smul, hTe0]; rfl
  have hnormT : ‖T‖ = 1 := by
    have he₀ : ‖e₀‖ = 1 := by
      simp [e₀, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x ↦ ?_
      change ‖x.1 0 • e₀‖ ≤ 1 * ‖x‖
      rw [norm_smul, he₀, mul_one, one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0
    · have h := T.le_opNorm e₀
      rwa [hTe0, he₀, mul_one] at h
  have hr : opSpecRadius T = 1 := by
    have ht := tendsto_pow_norm_rpow_inv T
    have hc : Tendsto (fun n : ℕ ↦ ‖T ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
      have : (fun n : ℕ ↦ ‖T ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹)) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
        rw [hpow (n + 1) (Nat.succ_pos n), hnormT, Real.one_rpow]
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hc
  have hr_pos : 0 < opSpecRadius T := by rw [hr]; norm_num
  have hkr := krein_rutman_weak hsal htotal hcomp hpos hr_pos
  exact ⟨hempty, htotal, hkr.1, hkr.2⟩

end TotalConeL2
