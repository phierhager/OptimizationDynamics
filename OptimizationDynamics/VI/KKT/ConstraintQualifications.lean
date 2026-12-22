/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OptimizationDynamics.Convex.LinearProgramming
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Meta.Provenance
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Equality- and inequality-constrained nonconvex KKT theory and constraint qualifications

Formalizes constraint qualifications and Karush–Kuhn–Tucker (KKT) multiplier theory for smooth
finite equality- and inequality-constrained nonlinear programs
`min f(x)  s.t.  h j x = 0 (j ∈ J),  g i x ≤ 0 (i ∈ I)`
on arbitrary real normed spaces `E` (in particular every real Banach space and every
finite-dimensional Euclidean space), with finite index sets `I`, `J`:

* **Feasible set, active set, linearized cone, and polar cone**:
  `eqIneqFeasible`, `activeSet`, `linearizedCone`, `polarCone`.
* **Constraint qualifications**:
  `IsLICQ`, `IsMFCQ`, `IsCRCQ` (Janin 1984), `IsAbadieCQ`, `IsGuignardCQ`.
* **Full qualification hierarchy** (no finite-dimension assumption on `E`!):
  - `IsLICQ.isMFCQ` (`LICQ ⇒ MFCQ`)
  - `isMFCQ_iff_positive_linear_independence` (Mangasarian–Fromovitz dual characterization)
  - `isMFCQ_implies_isAbadieCQ` (`MFCQ ⇒ Abadie`, via local inverse on finite-dimensional
    equality parameter space)
  - `isCRCQ_implies_isAbadieCQ` (`CRCQ ⇒ Abadie`, Janin's constant-rank curve construction)
  - `IsAbadieCQ.isGuignardCQ` (`Abadie ⇒ Guignard`)
* **Farkas' lemma for finite families of continuous linear functionals** (`dual_farkas_eq_ineq`)
  on arbitrary real normed spaces.
* **KKT multiplier existence, uniqueness, and compactness**:
  - `exists_isEqIneqKKT_of_guignardCQ`
  - `exists_isEqIneqKKT_of_abadieCQ`
  - `exists_isEqIneqKKT_of_mfcq`
  - `exists_isEqIneqKKT_of_licq` and `unique_isEqIneqKKT_of_licq`
  - `exists_isEqIneqKKT_of_crcq`
  - `isCompact_multiplierSet_of_mfcq` (Gauvin 1977)
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped NNReal

namespace OptimizationDynamics.VI

section Definitions

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The feasible set `{y | (∀ j, h j y = 0) ∧ (∀ i, g i y ≤ 0)}` for finite equality and
inequality constraints. -/
def eqIneqFeasible (h : J → E → ℝ) (g : I → E → ℝ) : Set E :=
  {y | (∀ j, h j y = 0) ∧ (∀ i, g i y ≤ 0)}

/-- The active inequality constraint index set `{i | g i x = 0}` at `x`. -/
def activeSet (g : I → E → ℝ) (x : E) : Set I :=
  {i | g i x = 0}

/-- The linearized feasible direction cone
`{d | (∀ j, h' j d = 0) ∧ (∀ i, g i x = 0 → g' i d ≤ 0)}`. -/
def linearizedCone (h' : J → StrongDual ℝ E) (g' : I → StrongDual ℝ E)
    (g : I → E → ℝ) (x : E) : Set E :=
  {d | (∀ j, h' j d = 0) ∧ (∀ i, g i x = 0 → g' i d ≤ 0)}

/-- The negative polar cone of a subset `K ⊆ E` in the continuous dual `StrongDual ℝ E`. -/
def polarCone (K : Set E) : Set (StrongDual ℝ E) :=
  {ξ | ∀ d ∈ K, ξ d ≤ 0}

/-- Antimonotonicity of the polar cone. -/
theorem polarCone_anti {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) : polarCone K₂ ⊆ polarCone K₁ :=
  fun _ hξ d hd ↦ hξ d (h hd)

/-- Karush–Kuhn–Tucker system for smooth equality and inequality constraints on the full space
`E` with multipliers `lam : J → ℝ` and `μ : I → ℝ`. -/
def IsEqIneqKKT [Fintype I] [Fintype J]
    (f : E → ℝ) (h : J → E → ℝ) (g : I → E → ℝ)
    (x : E) (lam : J → ℝ) (μ : I → ℝ) : Prop :=
  (∀ j, h j x = 0) ∧
    (∀ i, g i x ≤ 0) ∧
    (∀ i, 0 ≤ μ i) ∧
    (∀ i, μ i * g i x = 0) ∧
    fderiv ℝ f x + ∑ j, lam j • fderiv ℝ (h j) x + ∑ i, μ i • fderiv ℝ (g i) x = 0

/-- Linear Independence Constraint Qualification (LICQ): the equality constraint gradients and
all active inequality constraint gradients are linearly independent in `StrongDual ℝ E`. -/
def IsLICQ (h' : J → StrongDual ℝ E) (g' : I → StrongDual ℝ E)
    (g : I → E → ℝ) (x : E) : Prop :=
  LinearIndependent ℝ (Sum.elim h' (fun i : activeSet g x ↦ g' i.1))

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ): the equality constraint gradients are
linearly independent and there exists a direction `d₀` tangent to all equality constraints that
strictly decreases every active inequality constraint. -/
def IsMFCQ (h' : J → StrongDual ℝ E) (g' : I → StrongDual ℝ E)
    (g : I → E → ℝ) (x : E) : Prop :=
  LinearIndependent ℝ h' ∧
    ∃ d₀ : E, (∀ j, h' j d₀ = 0) ∧ (∀ i, g i x = 0 → g' i d₀ < 0)

/-- Constant Rank Constraint Qualification (CRCQ, Janin 1984): there is a neighborhood `U` of
`x` on which, for every finite subset `K` of active inequality indices, the rank of
`{Dh j y | j : J} ∪ {Dg i y | i ∈ K}` is constant and equal to its rank at `x`. -/
def IsCRCQ (h : J → E → ℝ) (g : I → E → ℝ) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ K : Finset I, (∀ i ∈ K, g i x = 0) →
    ∀ y ∈ U,
      Module.finrank ℝ (Submodule.span ℝ
        (range (Sum.elim (fun j : J ↦ fderiv ℝ (h j) y)
          (fun i : K ↦ fderiv ℝ (g i.1) y)))) =
      Module.finrank ℝ (Submodule.span ℝ
        (range (Sum.elim (fun j : J ↦ fderiv ℝ (h j) x)
          (fun i : K ↦ fderiv ℝ (g i.1) x))))

/-- Abadie Constraint Qualification: the linearized cone is contained in the contingent tangent
cone `posTangentConeAt (eqIneqFeasible h g) x`. -/
def IsAbadieCQ (h : J → E → ℝ) (g : I → E → ℝ)
    (h' : J → StrongDual ℝ E) (g' : I → StrongDual ℝ E) (x : E) : Prop :=
  linearizedCone h' g' g x ⊆ posTangentConeAt (eqIneqFeasible h g) x

/-- Guignard Constraint Qualification: the polar of the contingent tangent cone is contained in
the polar of the linearized cone (equivalently, the two polars coincide). -/
def IsGuignardCQ (h : J → E → ℝ) (g : I → E → ℝ)
    (h' : J → StrongDual ℝ E) (g' : I → StrongDual ℝ E) (x : E) : Prop :=
  polarCone (posTangentConeAt (eqIneqFeasible h g) x) ⊆ polarCone (linearizedCone h' g' g x)

end Definitions

section DualLinearAlgebra

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype K]

omit [Fintype K] in
/-- For any finite linearly independent family of continuous linear functionals
`φ : K → StrongDual ℝ E`, the evaluation map `E →L[ℝ] (K → ℝ)` is surjective. -/
theorem eval_surjective_of_linearIndependent [Finite K] {φ : K → StrongDual ℝ E}
    (hli : LinearIndependent ℝ φ) :
    Function.Surjective (fun d : E ↦ fun k : K ↦ φ k d) := by
  classical
  have := Fintype.ofFinite K
  let ev : E →ₗ[ℝ] (K → ℝ) :=
    { toFun := fun d k ↦ φ k d
      map_add' := fun d₁ d₂ ↦ funext fun k ↦ map_add (φ k) d₁ d₂
      map_smul' := fun c d ↦ funext fun k ↦ map_smul (φ k) c d }
  change Function.Surjective ev
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt : LinearMap.range ev < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨ψ, hψ_ne, hψ_zero⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range ev) hlt
  let c : K → ℝ := fun k ↦ ψ (Pi.single k 1)
  have hψ_eq (u : K → ℝ) : ψ u = ∑ k : K, c k * u k := by
    classical
    have hu : u = ∑ k : K, u k • (Pi.single k (1 : ℝ) : K → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    simp [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  have hc_sum : ∑ k : K, c k • φ k = 0 := by
    ext d
    have h0 : ψ (ev d) = 0 := hψ_zero (LinearMap.mem_range_self ev d)
    have h1 := hψ_eq (ev d)
    change (∑ k : K, c k • φ k) d = 0
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    linarith [show ∑ k : K, c k * (φ k) d = ∑ k : K, c k * ev d k from rfl]
  have hc_zero : ∀ k, c k = 0 :=
    fun k ↦ Fintype.linearIndependent_iff.mp hli c hc_sum k
  apply hψ_ne
  apply LinearMap.ext
  intro u
  rw [hψ_eq u]
  simp [hc_zero]

omit [Fintype K] in
/-- Any finite linearly independent family `φ : K → StrongDual ℝ E` admits a continuous linear
right inverse `R : (K → ℝ) →L[ℝ] E` such that `φ k (R u) = u k` for all `k` and `u`. -/
theorem exists_right_inverse_of_linearIndependent [Finite K] {φ : K → StrongDual ℝ E}
    (hli : LinearIndependent ℝ φ) :
    ∃ R : (K → ℝ) →L[ℝ] E, ∀ (u : K → ℝ) (k : K), φ k (R u) = u k := by
  classical
  have := Fintype.ofFinite K
  have hsurj := eval_surjective_of_linearIndependent hli
  have hex (k : K) : ∃ v : E, ∀ j : K, φ j v = (Pi.single k (1 : ℝ) : K → ℝ) j := by
    obtain ⟨v, hv⟩ := hsurj (Pi.single k 1)
    exact ⟨v, fun j ↦ congrFun hv j⟩
  choose v hv using hex
  let R : (K → ℝ) →L[ℝ] E :=
    ∑ k : K, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ ℝ) k).smulRight (v k)
  refine ⟨R, fun u j ↦ ?_⟩
  simp only [R, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, map_sum, map_smul, smul_eq_mul, hv]
  simp [Pi.single_apply]

omit [Fintype K] in
/-- A finite linearly independent family of continuous linear functionals that vary continuously
at `x` remains linearly independent on a neighborhood of `x`. -/
theorem eventually_linearIndependent_of_continuousAt [Finite K] {φ : K → E → StrongDual ℝ E} {x : E}
    (hcont : ∀ k, ContinuousAt (φ k) x) (hli : LinearIndependent ℝ (fun k ↦ φ k x)) :
    ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun k ↦ φ k y) := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨R, hR⟩ := exists_right_inverse_of_linearIndependent hli
  let M : E → Matrix K K ℝ := fun y ↦ Matrix.of fun k j ↦ φ k y (R (Pi.single j 1))
  have hMx : M x = (1 : Matrix K K ℝ) := by
    ext k j
    simp [M, hR, Matrix.one_apply, Pi.single_apply]
  have hdet_x : (M x).det = 1 := by rw [hMx, Matrix.det_one]
  have hdet_ne : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 := by
    let evMat : (K → StrongDual ℝ E) → Matrix K K ℝ :=
      fun ψ ↦ Matrix.of fun k j ↦ ψ k (R (Pi.single j 1))
    have hev_cont : Continuous (fun ψ ↦ (evMat ψ).det) := by
      refine Continuous.matrix_det ?_
      refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
      exact (ContinuousLinearMap.apply ℝ ℝ (R (Pi.single j 1))).continuous.comp
        (continuous_apply k)
    have hcont' : ContinuousAt (fun y ↦ (M y).det) x :=
      hev_cont.continuousAt.comp (continuousAt_pi.mpr hcont)
    exact hcont'.eventually_ne (by rw [hdet_x]; exact one_ne_zero)
  filter_upwards [hdet_ne] with y hy
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* M y = 0 := by
    ext j
    have hj := congrArg (fun ξ : StrongDual ℝ E ↦ ξ (R (Pi.single j 1))) hc
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      _root_.zero_apply] at hj
    simpa [M, Matrix.vecMul, dotProduct] using hj
  have hmul := congrArg (fun w : K → ℝ ↦ w ᵥ* (M y)⁻¹) hvec
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv (M y) (isUnit_iff_ne_zero.mpr hy),
    Matrix.vecMul_one, Matrix.zero_vecMul] at hmul
  intro k
  exact congrFun hmul k

/-- **Finite-family Farkas lemma for continuous linear functionals** `[farkas1902]` on any real
normed space `E`: `ξ` is nonpositive on `{d | (∀ j, h' j d = 0) ∧ (∀ i, g' i d ≤ 0)}` if and only if
`ξ = ∑ j, lam j • h' j + ∑ i, μ i • g' i` with `μ i ≥ 0`. This statement differs from `[farkas1902]`
by formulating the result for finite families of continuous linear functionals on arbitrary real
normed spaces. -/
@[main_result, cite farkas1902 "Finite-family Farkas lemma on arbitrary real normed spaces"
  (relation := adapted)]
theorem dual_farkas_eq_ineq {I J : Type*} [Fintype I] [Fintype J]
    (h' : J → StrongDual ℝ E) (g' : I → StrongDual ℝ E) (ξ : StrongDual ℝ E) :
    (∀ d : E, (∀ j, h' j d = 0) → (∀ i, g' i d ≤ 0) → ξ d ≤ 0) ↔
      ∃ (lam : J → ℝ) (μ : I → ℝ), (∀ i, 0 ≤ μ i) ∧
        ξ = ∑ j, lam j • h' j + ∑ i, μ i • g' i := by
  classical
  constructor
  · intro hpol
    let T : E →ₗ[ℝ] (J ⊕ I → ℝ) :=
      { toFun := fun d s ↦ Sum.elim (fun j ↦ h' j d) (fun i ↦ g' i d) s
        map_add' := fun d₁ d₂ ↦ funext fun s ↦ by cases s <;> simp
        map_smul' := fun c d ↦ funext fun s ↦ by cases s <;> simp }
    let R := LinearMap.range T
    let b := Module.finBasis ℝ R
    let k := Module.finrank ℝ R
    let e : Fin k → E := fun r ↦ (b r).property.choose
    have he (r : Fin k) : T (e r) = (b r : J ⊕ I → ℝ) := (b r).property.choose_spec
    have hker_zero : ∀ d ∈ LinearMap.ker T, ξ d = 0 := by
      intro d hd
      have hTd : T d = 0 := hd
      have h1 : ∀ j, h' j d = 0 := fun j ↦ congrFun hTd (Sum.inl j)
      have h2 : ∀ i, g' i d = 0 := fun i ↦ congrFun hTd (Sum.inr i)
      have hle := hpol d h1 (fun i ↦ (h2 i).le)
      have hge := hpol (-d) (fun j ↦ by simp [h1 j]) (fun i ↦ by simp [h2 i])
      simp only [map_neg] at hge
      linarith
    have hdecomp (d : E) : ∃ u : Fin k → ℝ,
        T d = ∑ r, u r • T (e r) ∧ ξ d = ∑ r, u r * ξ (e r) := by
      let u : Fin k → ℝ := fun r ↦ b.repr ⟨T d, ⟨d, rfl⟩⟩ r
      have hsum : ∑ r, u r • (b r : J ⊕ I → ℝ) = T d := by
        have h := congrArg Subtype.val (b.sum_repr ⟨T d, ⟨d, rfl⟩⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      have hTd : T d = ∑ r, u r • T (e r) := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [he r]
      have hdiff_ker : d - ∑ r, u r • e r ∈ LinearMap.ker T := by
        change T (d - ∑ r, u r • e r) = 0
        rw [map_sub, map_sum]
        simp_rw [map_smul]
        rw [← hTd, sub_self]
      have hξd : ξ d = ∑ r, u r * ξ (e r) := by
        have h0 := hker_zero _ hdiff_ker
        rw [map_sub, map_sum] at h0
        simp_rw [map_smul, smul_eq_mul] at h0
        linarith
      exact ⟨u, hTd, hξd⟩
    let A : Matrix (Fin k) (J ⊕ J ⊕ I) ℝ :=
      Matrix.of fun r s ↦ match s with
        | Sum.inl j => h' j (e r)
        | Sum.inr (Sum.inl j) => -h' j (e r)
        | Sum.inr (Sum.inr i) => -g' i (e r)
    let rhs : Fin k → ℝ := fun r ↦ -ξ (e r)
    have hfarkas_cond : ∀ u : Fin k → ℝ, (∀ s, 0 ≤ (Aᵀ *ᵥ u) s) → 0 ≤ rhs ⬝ᵥ u := by
      intro u hu
      let d : E := ∑ r, u r • e r
      have hd_h : ∀ j, h' j d = 0 := by
        intro j
        have hpos := hu (Sum.inl j)
        have hneg := hu (Sum.inr (Sum.inl j))
        have hp' : 0 ≤ h' j d := by
          simpa [A, d, mulVec, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using hpos
        have hn' : 0 ≤ -h' j d := by
          simpa [A, d, mulVec, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm,
            Finset.sum_neg_distrib] using hneg
        linarith
      have hd_g : ∀ i, g' i d ≤ 0 := by
        intro i
        have hi := hu (Sum.inr (Sum.inr i))
        have hi' : 0 ≤ -g' i d := by
          simp only [A, mulVec, dotProduct, Matrix.of_apply, transpose_apply,
            neg_mul, Finset.sum_neg_distrib] at hi
          have hsum : ∑ r, g' i (e r) * u r = g' i d := by
            simp only [d, map_sum, map_smul, smul_eq_mul, mul_comm]
          linarith
        linarith
      have hξd := hpol d hd_h hd_g
      have hdot : rhs ⬝ᵥ u = -ξ d := by
        simp only [rhs, d, dotProduct, map_sum, map_smul, smul_eq_mul,
          neg_mul, Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    obtain ⟨c, hc0, hcA⟩ :=
      (OptimizationDynamics.ConvexDuality.farkas_lemma_eq A rhs).mpr hfarkas_cond
    refine ⟨fun j ↦ c (Sum.inr (Sum.inl j)) - c (Sum.inl j),
      fun i ↦ c (Sum.inr (Sum.inr i)), fun i ↦ hc0 (Sum.inr (Sum.inr i)), ?_⟩
    ext d
    obtain ⟨u, hTd, hξd⟩ := hdecomp d
    have h_eq_on_e (r : Fin k) :
        ξ (e r) = (∑ j, (c (Sum.inr (Sum.inl j)) - c (Sum.inl j)) • h' j +
          ∑ i, c (Sum.inr (Sum.inr i)) • g' i) (e r) := by
      have hr := congrFun hcA r
      simp only [A, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, rhs,
        neg_mul, Finset.sum_neg_distrib] at hr
      simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib]
      have hcomm1 : ∑ j : J, c (Sum.inr (Sum.inl j)) * h' j (e r) =
          ∑ j : J, h' j (e r) * c (Sum.inr (Sum.inl j)) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hcomm2 : ∑ j : J, c (Sum.inl j) * h' j (e r) =
          ∑ j : J, h' j (e r) * c (Sum.inl j) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hcomm3 : ∑ i : I, c (Sum.inr (Sum.inr i)) * g' i (e r) =
          ∑ i : I, g' i (e r) * c (Sum.inr (Sum.inr i)) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hTd_h (j : J) : h' j d = ∑ r, u r * h' j (e r) := by
      have := congrFun hTd (Sum.inl j)
      simpa [T, Finset.sum_apply] using this
    have hTd_g (i : I) : g' i d = ∑ r, u r * g' i (e r) := by
      have := congrFun hTd (Sum.inr i)
      simpa [T, Finset.sum_apply] using this
    rw [hξd]
    simp only [_root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, hTd_h, hTd_g]
    trans ∑ r, u r * ((∑ j, (c (Sum.inr (Sum.inl j)) - c (Sum.inl j)) • h' j +
        ∑ i, c (Sum.inr (Sum.inr i)) • g' i) (e r))
    · refine Finset.sum_congr rfl fun r _ ↦ congrArg (u r * ·) (h_eq_on_e r)
    · simp only [_root_.add_apply, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> rw [Finset.sum_comm] <;>
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨lam, μ, hμ, rfl⟩ d hh hg
    simp only [_root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, hh, mul_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hg i)

/-- A continuous linear functional vanishes on `⋂ j, ker (h' j)` if and only if it belongs to
`span {h' j}`. -/
theorem dual_mem_span_of_ker_eq {J : Type*} [Fintype J]
    (h' : J → StrongDual ℝ E) (ξ : StrongDual ℝ E)
    (hker : ∀ d : E, (∀ j, h' j d = 0) → ξ d = 0) :
    ∃ lam : J → ℝ, ξ = ∑ j, lam j • h' j := by
  have hpol : ∀ d : E, (∀ j, h' j d = 0) →
      (∀ i : Empty, (Empty.elim : Empty → StrongDual ℝ E) i d ≤ 0) → ξ d ≤ 0 :=
    fun d hd _ ↦ (hker d hd).le
  obtain ⟨lam, _, _, heq⟩ :=
    (dual_farkas_eq_ineq h' (Empty.elim : Empty → StrongDual ℝ E) ξ).mp hpol
  exact ⟨lam, by simpa using heq⟩

end DualLinearAlgebra

section ImplicitCurve

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype K]

omit [Fintype K] in
/-- **Finite-codimension implicit curve lemma** (valid on arbitrary real normed spaces `E` with
no completeness or finite-dimension assumption on `E`): if `Φ : K → E → ℝ` has strict Fréchet
derivatives `Φ' k` at `x` that are linearly independent, and `Φ' k d = 0` for all `k`, then
there exists a curve `γ : ℝ → E` with `γ 0 = x`, `HasDerivAt γ d 0`, and `Φ k (γ t) = Φ k x`
eventually near `t = 0`. -/
theorem exists_curve_of_hasStrictFDerivAt_linearIndependent [Finite K]
    {Φ : K → E → ℝ} {Φ' : K → StrongDual ℝ E} {x d : E}
    (hΦ : ∀ k, HasStrictFDerivAt (Φ k) (Φ' k) x)
    (hli : LinearIndependent ℝ Φ')
    (hd : ∀ k, Φ' k d = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, Φ k (γ t) = Φ k x := by
  have := Fintype.ofFinite K
  obtain ⟨R, hR⟩ := exists_right_inverse_of_linearIndependent hli
  let Θ : ℝ × (K → ℝ) → ℝ × (K → ℝ) :=
    fun p ↦ (p.1, fun k ↦ Φ k (x + p.1 • d + R p.2) - Φ k x)
  have haff : HasStrictFDerivAt (fun p : ℝ × (K → ℝ) ↦ x + p.1 • d + R p.2)
      ((ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).smulRight d +
        R.comp (ContinuousLinearMap.snd ℝ ℝ (K → ℝ))) ((0 : ℝ), (0 : K → ℝ)) := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × (K → ℝ) ↦ (x + p.1 • d) + R p.2)
        ((0 + (ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).smulRight d) +
          R.comp (ContinuousLinearMap.snd ℝ ℝ (K → ℝ))) ((0 : ℝ), (0 : K → ℝ)) :=
      ((hasStrictFDerivAt_const x ((0 : ℝ), (0 : K → ℝ))).add
        ((ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).hasStrictFDerivAt.smul_const d)).add
        (R.hasStrictFDerivAt.comp ((0 : ℝ), (0 : K → ℝ))
          (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)).hasStrictFDerivAt)
    rwa [zero_add] at h1
  have hΘ_snd : HasStrictFDerivAt (fun p : ℝ × (K → ℝ) ↦ fun k ↦ Φ k (x + p.1 • d + R p.2) - Φ k x)
      (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)) ((0 : ℝ), (0 : K → ℝ)) := by
    rw [hasStrictFDerivAt_pi']
    intro k
    have hΦk : HasStrictFDerivAt (Φ k) (Φ' k) (x + (0 : ℝ) • d + R 0) := by
      simpa only [zero_smul, add_zero, map_zero] using hΦ k
    have hc := (hΦk.comp ((0 : ℝ), (0 : K → ℝ)) haff).sub_const (Φ k x)
    have hlin : (Φ' k).comp ((ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).smulRight d +
          R.comp (ContinuousLinearMap.snd ℝ ℝ (K → ℝ))) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ ℝ) k).comp
          (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)) := by
      apply ContinuousLinearMap.ext
      intro p
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', map_add, map_smul, hd k, hR p.2 k,
        smul_zero, zero_add, ContinuousLinearMap.proj_apply]
    rw [hlin] at hc
    exact hc
  have hΘ : HasStrictFDerivAt Θ (ContinuousLinearEquiv.refl ℝ (ℝ × (K → ℝ)) :
      ℝ × (K → ℝ) →L[ℝ] ℝ × (K → ℝ)) ((0 : ℝ), (0 : K → ℝ)) := by
    have h := (ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).hasStrictFDerivAt.prodMk hΘ_snd
    have hid : (ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)) =
        (ContinuousLinearEquiv.refl ℝ (ℝ × (K → ℝ)) : ℝ × (K → ℝ) →L[ℝ] ℝ × (K → ℝ)) := by
      ext p <;> simp
    exact hid ▸ h
  let invΘ := hΘ.localInverse Θ (ContinuousLinearEquiv.refl ℝ (ℝ × (K → ℝ))) ((0 : ℝ), (0 : K → ℝ))
  have h0 : Θ ((0 : ℝ), (0 : K → ℝ)) = ((0 : ℝ), (0 : K → ℝ)) := by
    ext <;> simp [Θ]
  have hinv_deriv : HasStrictFDerivAt invΘ (ContinuousLinearMap.id ℝ (ℝ × (K → ℝ)))
      ((0 : ℝ), (0 : K → ℝ)) := by
    have h := hΘ.to_localInverse
    rw [h0] at h
    exact h
  have hinv_zero : invΘ ((0 : ℝ), (0 : K → ℝ)) = ((0 : ℝ), (0 : K → ℝ)) := by
    have h := hΘ.localInverse_apply_image
    change invΘ (Θ ((0 : ℝ), (0 : K → ℝ))) = ((0 : ℝ), (0 : K → ℝ)) at h
    rwa [h0] at h
  have hright : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : K → ℝ)), Θ (invΘ q) = q := by
    have h := hΘ.eventually_right_inverse
    rwa [h0] at h
  let φ : ℝ → K → ℝ := fun t ↦ (invΘ (t, 0)).2
  let γ : ℝ → E := fun t ↦ x + t • d + R (φ t)
  have hφ0 : φ 0 = 0 := by simp [φ, hinv_zero]
  have hγ0 : γ 0 = x := by simp [γ, hφ0]
  have hφ_deriv : HasDerivAt φ 0 0 := by
    have hpair : HasDerivAt (fun t : ℝ ↦ (t, (0 : K → ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : K → ℝ))
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)).hasFDerivAt.comp
      ((0 : ℝ), (0 : K → ℝ)) hinv_deriv.hasFDerivAt
    have h1 := hcomp.comp_hasDerivAt (0 : ℝ) hpair
    simpa only [φ, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply] using h1
  have hγ_deriv : HasDerivAt γ d 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have h2 : HasDerivAt (fun t : ℝ ↦ R (φ t)) 0 0 := by
      simpa only [Function.comp_def, map_zero] using R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ_deriv
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, Φ k (γ t) = Φ k x := by
    have ht_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Θ (invΘ (t, 0)) = (t, 0) :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hright
    filter_upwards [ht_ev] with t ht k
    have h1 : (invΘ (t, 0)).1 = t := congrArg Prod.fst ht
    have h2 : Φ k (x + (invΘ (t, 0)).1 • d + R (invΘ (t, 0)).2) - Φ k x = 0 :=
      congrFun (congrArg Prod.snd ht) k
    rw [h1] at h2
    exact sub_eq_zero.mp h2
  exact ⟨γ, hγ0, hγ_deriv, hconst⟩

omit [Fintype K] in
/-- **`C¹` finite-codimension implicit curve lemma**: if `Φ : K → E → ℝ` is `ContDiffAt ℝ 1`
at `x` with linearly independent derivatives `Φ' k = fderiv ℝ (Φ k) x`, and `Φ' k d = 0`, then
there exists a curve `γ : ℝ → E` with `γ 0 = x`, `HasDerivAt γ d 0`, `γ` differentiable on a
neighborhood of `0`, and `Φ k (γ t) = Φ k x` on that neighborhood. -/
theorem exists_c1_curve_of_contDiffAt_linearIndependent [Finite K]
    {Φ : K → E → ℝ} {x d : E}
    (hΦ : ∀ k, ContDiffAt ℝ 1 (Φ k) x)
    (hli : LinearIndependent ℝ (fun k ↦ fderiv ℝ (Φ k) x))
    (hd : ∀ k, fderiv ℝ (Φ k) x d = 0) :
    ∃ γ : ℝ → E, ∃ δ > 0,
      γ 0 = x ∧
      HasDerivAt γ d 0 ∧
      (∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℝ γ t) ∧
      (∀ t ∈ Ioo (-δ) δ, ∀ k, Φ k (γ t) = Φ k x) := by
  have := Fintype.ofFinite K
  let Φ' : K → StrongDual ℝ E := fun k ↦ fderiv ℝ (Φ k) x
  obtain ⟨R, hR⟩ := exists_right_inverse_of_linearIndependent hli
  let aff : ℝ × (K → ℝ) → E := fun p ↦ x + p.1 • d + R p.2
  have haff_cd : ContDiff ℝ 1 aff :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (R.contDiff.comp contDiff_snd)
  let Θ : ℝ × (K → ℝ) → ℝ × (K → ℝ) :=
    fun p ↦ (p.1, fun k ↦ Φ k (aff p) - Φ k x)
  have hΘ_cd : ContDiffAt ℝ 1 Θ ((0 : ℝ), (0 : K → ℝ)) := by
    refine contDiffAt_fst.prodMk ?_
    rw [contDiffAt_pi]
    intro k
    have hΦk : ContDiffAt ℝ 1 (Φ k) (aff ((0 : ℝ), (0 : K → ℝ))) := by
      simpa [aff] using hΦ k
    exact (hΦk.comp ((0 : ℝ), (0 : K → ℝ)) haff_cd.contDiffAt).sub contDiffAt_const
  have hΘ_strict : HasStrictFDerivAt Θ (ContinuousLinearEquiv.refl ℝ (ℝ × (K → ℝ)) :
      ℝ × (K → ℝ) →L[ℝ] ℝ × (K → ℝ)) ((0 : ℝ), (0 : K → ℝ)) := by
    have hΦ_s (k : K) : HasStrictFDerivAt (Φ k) (Φ' k) x :=
      (hΦ k).hasStrictFDerivAt one_ne_zero
    have haff_s : HasStrictFDerivAt aff
        ((ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).smulRight d +
          R.comp (ContinuousLinearMap.snd ℝ ℝ (K → ℝ))) ((0 : ℝ), (0 : K → ℝ)) := by
      have h1 : HasStrictFDerivAt (fun p : ℝ × (K → ℝ) ↦ (x + p.1 • d) + R p.2)
          ((0 + (ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).smulRight d) +
            R.comp (ContinuousLinearMap.snd ℝ ℝ (K → ℝ))) ((0 : ℝ), (0 : K → ℝ)) :=
        ((hasStrictFDerivAt_const x ((0 : ℝ), (0 : K → ℝ))).add
          ((ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).hasStrictFDerivAt.smul_const d)).add
          (R.hasStrictFDerivAt.comp ((0 : ℝ), (0 : K → ℝ))
            (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)).hasStrictFDerivAt)
      rwa [zero_add] at h1
    have hΘ_snd : HasStrictFDerivAt (fun p : ℝ × (K → ℝ) ↦ fun k ↦ Φ k (aff p) - Φ k x)
        (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)) ((0 : ℝ), (0 : K → ℝ)) := by
      rw [hasStrictFDerivAt_pi']
      intro k
      have hΦk : HasStrictFDerivAt (Φ k) (Φ' k) (aff ((0 : ℝ), (0 : K → ℝ))) := by
        simpa [aff] using hΦ_s k
      have hc := (hΦk.comp ((0 : ℝ), (0 : K → ℝ)) haff_s).sub_const (Φ k x)
      have hlin : (Φ' k).comp ((ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).smulRight d +
            R.comp (ContinuousLinearMap.snd ℝ ℝ (K → ℝ))) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ ℝ) k).comp
            (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)) := by
        apply ContinuousLinearMap.ext
        intro p
        simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', map_add, map_smul, ContinuousLinearMap.proj_apply]
        change p.1 • (fderiv ℝ (Φ k) x) d + (fderiv ℝ (Φ k) x) (R p.2) = p.2 k
        rw [hd k, hR p.2 k, smul_zero, zero_add]
      rw [hlin] at hc
      exact hc
    have h := (ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).hasStrictFDerivAt.prodMk hΘ_snd
    have hid : (ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)) =
        (ContinuousLinearEquiv.refl ℝ (ℝ × (K → ℝ)) : ℝ × (K → ℝ) →L[ℝ] ℝ × (K → ℝ)) := by
      ext p <;> simp
    exact hid ▸ h
  let invΘ := hΘ_strict.localInverse Θ (ContinuousLinearEquiv.refl ℝ (ℝ × (K → ℝ)))
    ((0 : ℝ), (0 : K → ℝ))
  have hΘ0 : Θ ((0 : ℝ), (0 : K → ℝ)) = ((0 : ℝ), (0 : K → ℝ)) := by
    ext <;> simp [Θ, aff]
  have hinv_cd : ContDiffAt ℝ 1 invΘ ((0 : ℝ), (0 : K → ℝ)) := by
    have h := hΘ_cd.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ (ℝ × (K → ℝ)))
      hΘ_strict.hasFDerivAt one_ne_zero
    rw [hΘ0] at h
    exact h
  have hinv_deriv0 : HasFDerivAt invΘ (ContinuousLinearMap.id ℝ (ℝ × (K → ℝ)))
      ((0 : ℝ), (0 : K → ℝ)) := by
    have h := hΘ_strict.to_localInverse.hasFDerivAt
    rwa [hΘ0] at h
  have hinv_zero : invΘ ((0 : ℝ), (0 : K → ℝ)) = ((0 : ℝ), (0 : K → ℝ)) := by
    have h := hΘ_strict.localInverse_apply_image
    change invΘ (Θ ((0 : ℝ), (0 : K → ℝ))) = ((0 : ℝ), (0 : K → ℝ)) at h
    rwa [hΘ0] at h
  have hright : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : K → ℝ)), Θ (invΘ q) = q := by
    have h := hΘ_strict.eventually_right_inverse
    rwa [hΘ0] at h
  let φ : ℝ → K → ℝ := fun t ↦ (invΘ (t, 0)).2
  let γ : ℝ → E := fun t ↦ x + t • d + R (φ t)
  have hφ0 : φ 0 = 0 := by simp [φ, hinv_zero]
  have hγ0 : γ 0 = x := by simp [γ, hφ0]
  have hφ_deriv0 : HasDerivAt φ 0 0 := by
    have hpair : HasDerivAt (fun t : ℝ ↦ (t, (0 : K → ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : K → ℝ))
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)).hasFDerivAt.comp
      ((0 : ℝ), (0 : K → ℝ)) hinv_deriv0
    simpa only [φ, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply] using
      hcomp.comp_hasDerivAt (0 : ℝ) hpair
  have hγ_deriv0 : HasDerivAt γ d 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have h2 : HasDerivAt (fun t : ℝ ↦ R (φ t)) 0 0 := by
      simpa only [Function.comp_def, map_zero] using R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ_deriv0
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hinv_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ invΘ (t, 0) := by
    have hcont_line : Continuous (fun t : ℝ ↦ (t, (0 : K → ℝ))) :=
      continuous_id.prodMk continuous_const
    exact hcont_line.continuousAt.tendsto.eventually
      ((hinv_cd.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt one_ne_zero)
  have ht_eq_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Θ (invΘ (t, 0)) = (t, 0) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hright
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (hinv_diff_ev.and ht_eq_ev)
  refine ⟨γ, δ, hδ_pos, hγ0, hγ_deriv0, ?_, ?_⟩
  · intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have hdiff := (hδ_sub hdist).1
    have hpair : DifferentiableAt ℝ (fun s : ℝ ↦ (s, (0 : K → ℝ))) t :=
      differentiableAt_id.prodMk (differentiableAt_const 0)
    have hφ_d : DifferentiableAt ℝ φ t :=
      (ContinuousLinearMap.snd ℝ ℝ (K → ℝ)).differentiableAt.comp t (hdiff.comp t hpair)
    exact ((differentiableAt_const x).add (differentiableAt_id.smul_const d)).add
      (R.differentiableAt.comp t hφ_d)
  · intro t ht k
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have hθ := (hδ_sub hdist).2
    have h1 : (invΘ (t, 0)).1 = t := congrArg Prod.fst hθ
    have h2 : Φ k (aff (invΘ (t, 0))) - Φ k x = 0 := congrFun (congrArg Prod.snd hθ) k
    dsimp [aff] at h2
    rw [h1] at h2
    exact sub_eq_zero.mp h2

end ImplicitCurve

section Hierarchy

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]

private theorem tendsto_secant_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : StrongDual ℝ E} {x d : E} {t : ℕ → ℝ} {w : ℕ → E}
    (hφ : HasFDerivAt φ φ' x) (ht_pos : ∀ n, 0 < t n)
    (ht_lim : Tendsto t atTop (𝓝 0)) (hw_lim : Tendsto w atTop (𝓝 d)) :
    Tendsto (fun n ↦ (t n)⁻¹ * (φ (x + t n • w n) - φ x)) atTop (𝓝 (φ' d)) := by
  have hhw : Tendsto (fun n ↦ x + t n • w n) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht_lim.smul hw_lim)
  have herr : Tendsto (fun n ↦ (t n)⁻¹ * (φ (x + t n • w n) - φ x - φ' (t n • w n)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (‖d‖ + 2) := div_pos hε (by positivity)
    have hlo : ∀ᶠ n in atTop,
        ‖φ (x + t n • w n) - φ x - φ' (t n • w n)‖ ≤ (ε / (‖d‖ + 2)) * ‖t n • w n‖ := by
      have h := hhw.eventually (hφ.isLittleO.def hε')
      filter_upwards [h] with n hn
      simpa only [add_sub_cancel_left] using hn
    have hwb : ∀ᶠ n in atTop, ‖w n‖ < ‖d‖ + 1 :=
      hw_lim.norm.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlo.and hwb)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (ht_pos n)), ← Real.norm_eq_abs]
    rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le] at h1
    calc (t n)⁻¹ * ‖φ (x + t n • w n) - φ x - φ' (t n • w n)‖
        ≤ (t n)⁻¹ * ((ε / (‖d‖ + 2)) * (t n * ‖w n‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht_pos n).le)
      _ = (ε / (‖d‖ + 2)) * ‖w n‖ := by field_simp [(ht_pos n).ne']
      _ < (ε / (‖d‖ + 2)) * (‖d‖ + 2) := by
          exact mul_lt_mul_of_pos_left (by linarith) hε'
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hsum := herr.add (φ'.continuous.continuousAt.tendsto.comp hw_lim)
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [map_smul, smul_eq_mul]
  field_simp [(ht_pos n).ne']
  dsimp only [Function.comp_def]
  ring

omit [Fintype I] [Fintype J] in
/-- Every contingent tangent vector to `eqIneqFeasible h g` lies in the linearized cone. -/
theorem posTangentConeAt_subset_linearizedCone
    {h : J → E → ℝ} {g : I → E → ℝ}
    {h' : J → StrongDual ℝ E} {g' : I → StrongDual ℝ E} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hdh : ∀ j, HasFDerivAt (h j) (h' j) x)
    (hdg : ∀ i, HasFDerivAt (g i) (g' i) x) :
    posTangentConeAt (eqIneqFeasible h g) x ⊆ linearizedCone h' g' g x := by
  intro d hd
  obtain ⟨t, w, ht_pos, ht_lim, hw_lim, hev⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mp hd
  constructor
  · intro j
    have hsec := tendsto_secant_of_hasFDerivAt (hdh j) ht_pos ht_lim hw_lim
    have hzero : Tendsto (fun n ↦ (t n)⁻¹ * (h j (x + t n • w n) - h j x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      rw [hn.1 j, hx.1 j, sub_self, mul_zero]
    exact tendsto_nhds_unique hsec hzero
  · intro i hi
    have hsec := tendsto_secant_of_hasFDerivAt (hdg i) ht_pos ht_lim hw_lim
    refine le_of_tendsto hsec ?_
    filter_upwards [hev] with n hn
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht_pos n).le) (by linarith [hn.2 i, hi])

omit [Fintype I] [Fintype J] in
/-- **`LICQ ⇒ MFCQ`** on any real normed space `E`. -/
@[main_result, folklore]
theorem IsLICQ.isMFCQ [Finite I] [Finite J] {h' : J → StrongDual ℝ E} {g' : I → StrongDual ℝ E}
    {g : I → E → ℝ} {x : E} (hlicq : IsLICQ h' g' g x) :
    IsMFCQ h' g' g x := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have hli_h : LinearIndependent ℝ h' :=
    hlicq.comp Sum.inl Sum.inl_injective
  have hsurj := eval_surjective_of_linearIndependent hlicq
  let target : J ⊕ activeSet g x → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)
  obtain ⟨d₀, hd₀⟩ := hsurj target
  refine ⟨hli_h, d₀, fun j ↦ congrFun hd₀ (Sum.inl j), fun i hi ↦ ?_⟩
  have h := congrFun hd₀ (Sum.inr ⟨i, hi⟩)
  simp [target] at h
  linarith

open Classical in
/-- **Dual characterization of MFCQ** `[zowe1979]`: on any real normed space `E`, `IsMFCQ` holds
if and only if the equality gradients and active inequality gradients are positively linearly
independent (`∑ j, lam j • h' j + ∑ i ∈ A, μ i • g' i = 0 ∧ μ ≥ 0 ⇒ lam = 0 ∧ μ = 0`).
This statement differs from `[zowe1979]` by stating the positive linear independence condition
for finite equality and inequality families on arbitrary real normed spaces. -/
@[main_result, cite zowe1979 "MFCQ positive linear independence characterization"
  (relation := adapted)]
theorem isMFCQ_iff_positive_linear_independence
    (h' : J → StrongDual ℝ E) (g' : I → StrongDual ℝ E) (g : I → E → ℝ) (x : E) :
    IsMFCQ h' g' g x ↔
      ∀ (lam : J → ℝ) (μ : activeSet g x → ℝ),
        (∀ i, 0 ≤ μ i) →
        ∑ j, lam j • h' j + ∑ i : activeSet g x, μ i • g' i.1 = 0 →
        (∀ j, lam j = 0) ∧ (∀ i, μ i = 0) := by
  classical
  constructor
  · rintro ⟨hli_h, d₀, hd₀_h, hd₀_g⟩ lam μ hμ hsum
    have hval := congrArg (fun ξ : StrongDual ℝ E ↦ ξ d₀) hsum
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      _root_.zero_apply, hd₀_h, mul_zero, Finset.sum_const_zero, zero_add] at hval
    have hμ_zero : ∀ i : activeSet g x, μ i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < μ i := lt_of_le_of_ne (hμ i) (Ne.symm hne)
      have hlt : ∑ k : activeSet g x, μ k * g' k.1 d₀ < 0 := by
        have h1 : ∑ k : activeSet g x, μ k * g' k.1 d₀ < ∑ _k : activeSet g x, (0 : ℝ) :=
          Finset.sum_lt_sum (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ k) (hd₀_g k.1 k.2).le)
            ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hpos (hd₀_g i.1 i.2)⟩
        simpa only [Finset.sum_const_zero] using h1
      have heq0 : ∑ k : activeSet g x, μ k * g' k.1 d₀ = 0 := by
        convert hval using 2
      exact (ne_of_lt hlt) heq0
    have hsum_h : ∑ j, lam j • h' j = 0 := by
      simpa [hμ_zero] using hsum
    exact ⟨fun j ↦ Fintype.linearIndependent_iff.mp hli_h lam hsum_h j, hμ_zero⟩
  · intro hpli
    have hli_h : LinearIndependent ℝ h' := by
      rw [Fintype.linearIndependent_iff]
      intro lam hsum
      exact (hpli lam 0 (fun _ ↦ le_rfl) (by simpa using hsum)).1
    refine ⟨hli_h, ?_⟩
    by_cases hne : Nonempty (activeSet g x)
    · -- Use Farkas on the active set via the negation of `∃ d₀, h' d₀ = 0 ∧ g'_A d₀ < 0`.
      by_contra hno
      push Not at hno
      let T : E →ₗ[ℝ] (J ⊕ activeSet g x → ℝ) :=
        { toFun := fun d s ↦ Sum.elim (fun j ↦ h' j d) (fun i ↦ g' i.1 d) s
          map_add' := fun d₁ d₂ ↦ funext fun s ↦ by cases s <;> simp
          map_smul' := fun c d ↦ funext fun s ↦ by cases s <;> simp }
      let R := LinearMap.range T
      let b := Module.finBasis ℝ R
      let k := Module.finrank ℝ R
      let e : Fin k → E := fun r ↦ (b r).property.choose
      have he (r : Fin k) : T (e r) = (b r : J ⊕ activeSet g x → ℝ) :=
        (b r).property.choose_spec
      let A : Matrix (J ⊕ activeSet g x) (Fin k ⊕ Fin k ⊕ activeSet g x) ℝ :=
        Matrix.of fun s c ↦ match c with
          | Sum.inl r => T (e r) s
          | Sum.inr (Sum.inl r) => -T (e r) s
          | Sum.inr (Sum.inr i) => match s with
            | Sum.inl _ => 0
            | Sum.inr i' => if i = i' then 1 else 0
      let target : J ⊕ activeSet g x → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)
      have hfeas : ∃ z, (∀ c, 0 ≤ z c) ∧ A *ᵥ z = target := by
        -- Actually apply `farkas_lemma_eq` in contrapositive: prove dual condition fails!
        by_contra hnot
        have hdual : ∀ y, (∀ c, 0 ≤ (Aᵀ *ᵥ y) c) → 0 ≤ target ⬝ᵥ y := by
          intro y hy
          have hker_y (r : Fin k) : ∑ s, T (e r) s * y s = 0 := by
            have h1 := hy (Sum.inl r)
            have h2 := hy (Sum.inr (Sum.inl r))
            simp only [A, mulVec, dotProduct, Matrix.of_apply, transpose_apply] at h1 h2
            simp only [neg_mul, Finset.sum_neg_distrib] at h2
            linarith
          have hμ_nn (i : activeSet g x) : 0 ≤ y (Sum.inr i) := by
            have hi := hy (Sum.inr (Sum.inr i))
            simpa [A, mulVec, dotProduct, Matrix.of_apply, transpose_apply] using hi
          have hsum_zero : ∑ j : J, y (Sum.inl j) • h' j +
              ∑ i : activeSet g x, y (Sum.inr i) • g' i.1 = 0 := by
            ext d
            let u : Fin k → ℝ := fun r ↦ b.repr ⟨T d, ⟨d, rfl⟩⟩ r
            have hTd : T d = ∑ r, u r • T (e r) := by
              have h := congrArg Subtype.val (b.sum_repr ⟨T d, ⟨d, rfl⟩⟩)
              simp only [Submodule.coe_sum, SetLike.val_smul] at h
              rw [← h]
              exact Finset.sum_congr rfl fun r _ ↦ by rw [he r]
            have hdot : ∑ s, T d s * y s = 0 := by
              rw [hTd]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              have : ∑ s, u r * T (e r) s * y s = u r * ∑ s, T (e r) s * y s := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this, hker_y r, mul_zero]
            simpa [T, Fintype.sum_sum_type, mul_comm] using hdot
          obtain ⟨_, hμ0⟩ := hpli (fun j ↦ y (Sum.inl j)) (fun i ↦ y (Sum.inr i)) hμ_nn hsum_zero
          simp [target, dotProduct, Fintype.sum_sum_type, hμ0]
        exact hnot ((OptimizationDynamics.ConvexDuality.farkas_lemma_eq A target).mpr hdual)
      obtain ⟨z, hz0, hzA⟩ := hfeas
      let d₀ : E := ∑ r : Fin k, (z (Sum.inl r) - z (Sum.inr (Sum.inl r))) • e r
      have hd₀_h (j : J) : h' j d₀ = 0 := by
        have hz_j := congrFun hzA (Sum.inl j)
        simp only [A, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, target,
          Sum.elim_inl, zero_mul, Finset.sum_const_zero, add_zero] at hz_j
        calc h' j d₀
            = ∑ r : Fin k, (z (Sum.inl r) - z (Sum.inr (Sum.inl r))) * h' j (e r) := by
                simp only [d₀, map_sum, map_smul, smul_eq_mul]
          _ = ∑ r : Fin k, h' j (e r) * z (Sum.inl r) +
                ∑ r : Fin k, (-h' j (e r)) * z (Sum.inr (Sum.inl r)) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = 0 := hz_j
      have hd₀_g (i : I) (hi : g i x = 0) : g' i d₀ < 0 := by
        have hz_i := congrFun hzA (Sum.inr ⟨i, hi⟩)
        simp only [A, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, target,
          Sum.elim_inr] at hz_i
        have hslack : ∑ i' : activeSet g x,
            (if i' = ⟨i, hi⟩ then (1 : ℝ) else 0) * z (Sum.inr (Sum.inr i')) =
            z (Sum.inr (Sum.inr ⟨i, hi⟩)) := by simp
        rw [hslack] at hz_i
        have hg_eq : g' i d₀ = -1 - z (Sum.inr (Sum.inr ⟨i, hi⟩)) := by
          have hg_sum : g' i d₀ =
              ∑ r : Fin k, g' i (e r) * z (Sum.inl r) +
              ∑ r : Fin k, (-g' i (e r)) * z (Sum.inr (Sum.inl r)) := by
            calc g' i d₀
                = ∑ r : Fin k, (z (Sum.inl r) - z (Sum.inr (Sum.inl r))) * g' i (e r) := by
                    simp only [d₀, map_sum, map_smul, smul_eq_mul]
              _ = _ := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun r _ ↦ by ring
          dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] at hz_i
          linarith [hz_i, hg_sum]
        linarith [hz0 (Sum.inr (Sum.inr ⟨i, hi⟩))]
      obtain ⟨i, hi, hge⟩ := hno d₀ hd₀_h
      linarith [hd₀_g i hi]
    · exact ⟨0, fun _ ↦ map_zero _, fun i hi ↦ (hne ⟨i, hi⟩).elim⟩

omit [Fintype I] [Fintype J] in
/-- **`MFCQ ⇒ Abadie CQ`** `[zowe1979]` on arbitrary real normed spaces `E` (no completeness or
finite-dimension assumption on `E`): equality constraints need strict Fréchet differentiability
and inequality constraints need Fréchet differentiability at `x`. This statement differs from
`[zowe1979]` by specializing Robinson regularity to finite constraint families via an implicit curve
in `ℝ × (K → ℝ)`. -/
@[main_result, cite zowe1979 "MFCQ implies Abadie constraint qualification" (relation := adapted)]
theorem isMFCQ_implies_isAbadieCQ [Finite I] [Finite J]
    {h : J → E → ℝ} {g : I → E → ℝ}
    {h' : J → StrongDual ℝ E} {g' : I → StrongDual ℝ E} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hdh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hdg : ∀ i, HasFDerivAt (g i) (g' i) x)
    (hmfcq : IsMFCQ h' g' g x) :
    IsAbadieCQ h g h' g' x := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  obtain ⟨hli_h, d₀, hd₀_h, hd₀_g⟩ := hmfcq
  intro d hd
  have hmem_eps : ∀ n : ℕ,
      d + (1 / ((n : ℝ) + 1)) • d₀ ∈ posTangentConeAt (eqIneqFeasible h g) x := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set dε : E := d + ε • d₀
    have hdε_h : ∀ j, h' j dε = 0 := fun j ↦ by
      simp [dε, hd.1 j, hd₀_h j]
    have hdε_g : ∀ i, g i x = 0 → g' i dε < 0 := fun i hi ↦ by
      simp only [dε, map_add, map_smul, smul_eq_mul]
      linarith [hd.2 i hi, mul_neg_of_pos_of_neg hε (hd₀_g i hi)]
    obtain ⟨γ, hγ0, hγ_deriv, hγ_eq⟩ :=
      exists_curve_of_hasStrictFDerivAt_linearIndependent hdh hli_h hdε_h
    have hγ_g_lt : ∀ i : I, ∀ᶠ t in 𝓝[>] (0 : ℝ), g i (γ t) ≤ 0 := by
      intro i
      rcases lt_or_eq_of_le (hx.2 i) with hlt | heq
      · have hcont : ContinuousAt (fun t ↦ g i (γ t)) 0 :=
          ContinuousAt.comp (hγ0.symm ▸ (hdg i).continuousAt) hγ_deriv.continuousAt
        exact nhdsWithin_le_nhds ((hcont.eventually (Iio_mem_nhds (by simpa [hγ0] using hlt))).mono
          fun _ h ↦ h.le)
      · have hdgγ : HasDerivAt (fun t ↦ g i (γ t)) (g' i dε) 0 :=
          (hγ0.symm ▸ hdg i).comp_hasDerivAt 0 hγ_deriv
        have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g i (γ t) - g i (γ 0))) (𝓝[>] 0)
            (𝓝 (g' i dε)) := by
          simpa [smul_eq_mul] using (hdgγ.tendsto_slope_zero_right)
        have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g i (γ t) - g i (γ 0)) < 0 :=
          hslope.eventually (Iio_mem_nhds (hdε_g i heq))
        filter_upwards [hneg, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
        have hsub : g i (γ t) - g i (γ 0) < 0 :=
          neg_of_mul_neg_right ht (inv_nonneg.mpr htpos.le)
        rw [hγ0, heq, sub_zero] at hsub
        exact hsub.le
    have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ eqIneqFeasible h g := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, h j (γ t) = 0 := by
        filter_upwards [nhdsWithin_le_nhds hγ_eq] with t ht j
        exact (ht j).trans (hx.1 j)
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, g i (γ t) ≤ 0 :=
        Filter.eventually_all.mpr hγ_g_lt
      filter_upwards [h1, h2] with t ht1 ht2
      exact ⟨ht1, ht2⟩
    have hsec : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] 0) (𝓝 dε) := by
      have h := hγ_deriv.tendsto_slope_zero_right
      simpa only [hγ0, zero_add] using h
    exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hγ_feas hsec
  have htend : Tendsto (fun n : ℕ ↦ d + (1 / ((n : ℝ) + 1)) • d₀) atTop (𝓝 d) := by
    simpa only [zero_smul, add_zero] using
      tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const d₀)
  exact (VariationalAnalysis.isClosed_posTangentConeAt (eqIneqFeasible h g) x).mem_of_tendsto
    htend (Eventually.of_forall hmem_eps)

omit [Fintype I] [Fintype J] in
/-- **`Abadie CQ ⇒ Guignard CQ`** on any real normed space `E`. -/
@[main_result, folklore]
theorem IsAbadieCQ.isGuignardCQ {h : J → E → ℝ} {g : I → E → ℝ}
    {h' : J → StrongDual ℝ E} {g' : I → StrongDual ℝ E} {x : E}
    (hA : IsAbadieCQ h g h' g' x) :
    IsGuignardCQ h g h' g' x :=
  polarCone_anti hA

private theorem exists_finset_basis_span {α V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset α) (φ : α → V) :
    ∃ t : Finset α, t ⊆ s ∧ LinearIndependent ℝ (fun a : t ↦ φ a.1) ∧
      ∀ a ∈ s, φ a ∈ Submodule.span ℝ (range (fun b : t ↦ φ b.1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, linearIndependent_empty_type, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t, hts, hli, hspan⟩ := ih
    by_cases hmem : φ a ∈ Submodule.span ℝ (range (fun b : t ↦ φ b.1))
    · refine ⟨t, hts.trans (Finset.subset_insert _ _), hli, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hmem
      · exact hspan b hbs
    · have hat : a ∉ t := fun h ↦ hmem (Submodule.subset_span ⟨⟨a, h⟩, rfl⟩)
      refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_, fun b hb ↦ ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum_eq : ∑ u : ↥(insert a t), c u • φ u.1 =
            c ⟨a, Finset.mem_insert_self a t⟩ • φ a +
              ∑ b : ↥t, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • φ b.1 := by
          let f : α → V := fun u ↦ if hu : u ∈ insert a t then c ⟨u, hu⟩ • φ u else 0
          calc ∑ u : ↥(insert a t), c u • φ u.1
              = ∑ u ∈ insert a t, f u := by
                rw [← Finset.sum_coe_sort (insert a t) f]
                exact Finset.sum_congr rfl fun u _ ↦ by simp only [f, u.2, dite_true]
            _ = f a + ∑ u ∈ t, f u := Finset.sum_insert hat
            _ = c ⟨a, Finset.mem_insert_self a t⟩ • φ a +
                  ∑ b : ↥t, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • φ b.1 := by
                congr 1
                · simp only [f, Finset.mem_insert_self a t, dite_true]
                · rw [← Finset.sum_coe_sort t f]
                  exact Finset.sum_congr rfl fun b _ ↦ by
                    simp only [f, Finset.mem_insert_of_mem b.2, dite_true]
        have hsplit : c ⟨a, Finset.mem_insert_self a t⟩ • φ a +
            ∑ b : ↥t, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • φ b.1 = 0 := hsum_eq.symm.trans hc
        have hca : c ⟨a, Finset.mem_insert_self a t⟩ = 0 := by
          by_contra hne
          have h1 : c ⟨a, Finset.mem_insert_self a t⟩ • φ a =
              -∑ b : ↥t, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • φ b.1 :=
            eq_neg_of_add_eq_zero_left hsplit
          have h2 := congrArg ((c ⟨a, Finset.mem_insert_self a t⟩)⁻¹ • ·) h1
          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg] at h2
          apply hmem
          rw [h2]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)))
        rw [hca, zero_smul, zero_add] at hsplit
        have hrest := Fintype.linearIndependent_iff.mp hli
          (fun b : ↥t ↦ c ⟨b.1, Finset.mem_insert_of_mem b.2⟩) hsplit
        intro u
        rcases Finset.mem_insert.mp u.2 with heq | hut
        · have : u = ⟨a, Finset.mem_insert_self a t⟩ := Subtype.ext heq
          rw [this, hca]
        · exact hrest ⟨u.1, hut⟩
      · have hsub_span : Submodule.span ℝ (range (fun b : ↥t ↦ φ b.1)) ≤
            Submodule.span ℝ (range (fun b : ↥(insert a t) ↦ φ b.1)) :=
          Submodule.span_mono (by
            rintro _ ⟨b, rfl⟩
            exact ⟨⟨b.1, Finset.mem_insert_of_mem b.2⟩, rfl⟩)
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Submodule.subset_span ⟨⟨b, Finset.mem_insert_self b t⟩, rfl⟩
        · exact hsub_span (hspan b hbs)

omit [Fintype I] [Fintype J] in
/-- **`CRCQ ⇒ Abadie CQ`** (Janin 1984) for `C¹` constraints on arbitrary real normed spaces `E`
(no completeness or finite-dimension assumption on `E`). -/
@[main_result, folklore]
theorem isCRCQ_implies_isAbadieCQ [Finite I] [Finite J]
    {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) x)
    (hcrcq : IsCRCQ h g x) :
    IsAbadieCQ h g (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) x := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  intro d hd
  let I₀ : Finset I := Finset.univ.filter fun i ↦ g i x = 0 ∧ fderiv ℝ (g i) x d = 0
  have hI₀_act : ∀ i ∈ I₀, g i x = 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2.1
  let S := J ⊕ I₀
  let Φ : S → E → ℝ := Sum.elim h (fun i ↦ g i.1)
  have hΦ_cd (s : S) : ContDiffAt ℝ 1 (Φ s) x := by
    cases s with
    | inl j => exact hh j
    | inr i => exact hg i.1
  have hΦ_fderiv_cont (s : S) : ContinuousAt (fun y ↦ fderiv ℝ (Φ s) y) x :=
    (hΦ_cd s).continuousAt_fderiv one_ne_zero
  obtain ⟨S₀, -, hli_S₀, hspan_S₀⟩ := exists_finset_basis_span (Finset.univ : Finset S)
    (fun s ↦ fderiv ℝ (Φ s) x)
  have hspan_eq_x :
      Submodule.span ℝ (range (fun s : S₀ ↦ fderiv ℝ (Φ s.1) x)) =
      Submodule.span ℝ (range (fun s : S ↦ fderiv ℝ (Φ s) x)) := by
    refine le_antisymm ?_ ?_
    · exact Submodule.span_mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact hspan_S₀ s (Finset.mem_univ s)
  have hrank_x :
      Module.finrank ℝ (Submodule.span ℝ (range (fun s : S ↦ fderiv ℝ (Φ s) x))) =
      Fintype.card S₀ := by
    rw [← hspan_eq_x]
    exact finrank_span_eq_card hli_S₀
  have hd_S₀ : ∀ s : S₀, fderiv ℝ (Φ s.1) x d = 0 := by
    intro s
    cases hs : s.1 with
    | inl j => simpa [Φ, hs] using hd.1 j
    | inr i =>
      have hi := (Finset.mem_filter.mp i.2).2.2
      simpa [Φ, hs] using hi
  obtain ⟨γ, δ, hδ_pos, hγ0, hγ_deriv0, hγ_diff, hγ_const_S₀⟩ :=
    exists_c1_curve_of_contDiffAt_linearIndependent
      (fun s : S₀ ↦ hΦ_cd s.1) hli_S₀ hd_S₀
  obtain ⟨U, hU_nhds, hU_rank⟩ := hcrcq
  have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_deriv0.continuousAt.tendsto.eventually (by simpa [hγ0] using hU_nhds)
  have hli_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      LinearIndependent ℝ (fun s : S₀ ↦ fderiv ℝ (Φ s.1) (γ t)) := by
    have h := eventually_linearIndependent_of_continuousAt
      (fun s : S₀ ↦ hΦ_fderiv_cont s.1) hli_S₀
    exact hγ_deriv0.continuousAt.tendsto.eventually (by rwa [hγ0])
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s : S, DifferentiableAt ℝ (Φ s) (γ t) := by
    refine Filter.eventually_all.mpr fun s ↦ ?_
    have hcd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 (Φ s) y := (hΦ_cd s).eventually (by simp)
    exact hγ_deriv0.continuousAt.tendsto.eventually
      (by simpa [hγ0] using hcd_ev.mono fun y hy ↦ hy.differentiableAt one_ne_zero)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ :=
    Metric.eventually_nhds_iff.mp (hU_ev.and (hli_ev.and hdiff_ev))
  set r : ℝ := min δ δ₁
  have hr_pos : 0 < r := lt_min hδ_pos hδ₁_pos
  have hconst_all (m : S) (t : ℝ) (ht : t ∈ Ioo (-r) r) : Φ m (γ t) = Φ m x := by
    have hderiv_zero : ∀ u ∈ Ioo (-r) r, deriv (fun τ ↦ Φ m (γ τ)) u = 0 := by
      intro u hu
      have hu_δ : u ∈ Ioo (-δ) δ :=
        ⟨by linarith [hu.1, min_le_left δ δ₁], by linarith [hu.2, min_le_left δ δ₁]⟩
      have hu_δ₁ : dist u 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hu.1, min_le_right δ δ₁], by linarith [hu.2, min_le_right δ δ₁]⟩
      obtain ⟨hγu_U, hli_u, hdiff_u⟩ := hδ₁_spec hu_δ₁
      have hrank_u :
          Module.finrank ℝ (Submodule.span ℝ (range (fun s : S ↦ fderiv ℝ (Φ s) (γ u)))) =
          Fintype.card S₀ := by
        have hU_eq := hU_rank I₀ hI₀_act (γ u) hγu_U
        have h_eq_u : range (fun s : S ↦ fderiv ℝ (Φ s) (γ u)) =
            range (Sum.elim (fun j ↦ fderiv ℝ (h j) (γ u))
              (fun i : {i // i ∈ I₀} ↦ fderiv ℝ (g i.1) (γ u))) := by
          ext ξ; constructor <;> rintro ⟨s, rfl⟩ <;> exact ⟨s, by cases s <;> rfl⟩
        have h_eq_x : range (fun s : S ↦ fderiv ℝ (Φ s) x) =
            range (Sum.elim (fun j ↦ fderiv ℝ (h j) x)
              (fun i : {i // i ∈ I₀} ↦ fderiv ℝ (g i.1) x)) := by
          ext ξ; constructor <;> rintro ⟨s, rfl⟩ <;> exact ⟨s, by cases s <;> rfl⟩
        rw [h_eq_u, hU_eq, ← h_eq_x, hrank_x]
      have hle_sub :
          Submodule.span ℝ (range (fun s : S₀ ↦ fderiv ℝ (Φ s.1) (γ u))) ≤
          Submodule.span ℝ (range (fun s : S ↦ fderiv ℝ (Φ s) (γ u))) :=
        Submodule.span_mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.1, rfl⟩)
      have : FiniteDimensional ℝ ↥(Submodule.span ℝ (range (fun s : S ↦ fderiv ℝ (Φ s) (γ u)))) :=
        Module.Finite.span_of_finite ℝ (Set.finite_range _)
      have hspan_eq_u :
          Submodule.span ℝ (range (fun s : S₀ ↦ fderiv ℝ (Φ s.1) (γ u))) =
          Submodule.span ℝ (range (fun s : S ↦ fderiv ℝ (Φ s) (γ u))) :=
        Submodule.eq_of_le_of_finrank_eq hle_sub (by rw [finrank_span_eq_card hli_u, hrank_u])
      have hmem_m : fderiv ℝ (Φ m) (γ u) ∈
          Submodule.span ℝ (range (fun s : S₀ ↦ fderiv ℝ (Φ s.1) (γ u))) := by
        rw [hspan_eq_u]
        exact Submodule.subset_span ⟨m, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem_m
      obtain ⟨c, hc⟩ := hmem_m
      have hd_s (s : S₀) : fderiv ℝ (Φ s.1) (γ u) (deriv γ u) = 0 := by
        have hcomp := (hdiff_u s.1).hasFDerivAt.comp_hasDerivAt u (hγ_diff u hu_δ).hasDerivAt
        have heq_ev : (fun τ ↦ Φ s.1 (γ τ)) =ᶠ[𝓝 u] fun _ ↦ Φ s.1 x := by
          filter_upwards [isOpen_Ioo.mem_nhds hu_δ] with τ hτ
          exact hγ_const_S₀ τ hτ s
        have h0 : HasDerivAt (fun τ ↦ Φ s.1 (γ τ)) 0 u :=
          (hasDerivAt_const u (Φ s.1 x)).congr_of_eventuallyEq heq_ev
        exact hcomp.unique h0
      have hcomp_m := (hdiff_u m).hasFDerivAt.comp_hasDerivAt u (hγ_diff u hu_δ).hasDerivAt
      change deriv (Φ m ∘ γ) u = 0
      rw [hcomp_m.deriv, ← hc]
      simp [_root_.sum_apply, _root_.smul_apply, hd_s]
    have hdiff_on : ∀ u ∈ Ioo (-r) r, DifferentiableAt ℝ (fun τ ↦ Φ m (γ τ)) u := by
      intro u hu
      have hu_δ : u ∈ Ioo (-δ) δ :=
        ⟨by linarith [hu.1, min_le_left δ δ₁], by linarith [hu.2, min_le_left δ δ₁]⟩
      have hu_δ₁ : dist u 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hu.1, min_le_right δ δ₁], by linarith [hu.2, min_le_right δ δ₁]⟩
      exact ((hδ₁_spec hu_δ₁).2.2 m).comp u (hγ_diff u hu_δ)
    have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
    have hc := (convex_Ioo (-r) r).is_const_of_fderivWithin_eq_zero
      (f := fun τ ↦ Φ m (γ τ))
      (fun u hu ↦ (hdiff_on u hu).differentiableWithinAt)
      (fun u hu ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hu) (hdiff_on u hu),
          (hdiff_on u hu).hasDerivAt.hasFDerivAt.fderiv, hderiv_zero u hu]
        ext
        simp)
      ht h0_mem
    simpa [hγ0] using hc
  have hγ_g_le : ∀ i : I, ∀ᶠ t in 𝓝[>] (0 : ℝ), g i (γ t) ≤ 0 := by
    intro i
    rcases lt_or_eq_of_le (hx.2 i) with hlt | heq
    · have hcont : ContinuousAt (fun t ↦ g i (γ t)) 0 :=
        ContinuousAt.comp (hγ0.symm ▸ ((hg i).differentiableAt one_ne_zero).continuousAt)
          hγ_deriv0.continuousAt
      exact nhdsWithin_le_nhds ((hcont.eventually (Iio_mem_nhds (by simpa [hγ0] using hlt))).mono
        fun _ h ↦ h.le)
    · have hdg_le := hd.2 i heq
      rcases lt_or_eq_of_le hdg_le with hneg | hzero
      · have hdgγ : HasDerivAt (fun t ↦ g i (γ t)) (fderiv ℝ (g i) x d) 0 := by
          have hc := (hγ0.symm ▸ ((hg i).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt
            0 hγ_deriv0
          rwa [hγ0] at hc
        have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g i (γ t) - g i (γ 0))) (𝓝[>] 0)
            (𝓝 (fderiv ℝ (g i) x d)) := by
          simpa [smul_eq_mul] using hdgγ.tendsto_slope_zero_right
        filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin]
          with t ht (htpos : 0 < t)
        have hsub : g i (γ t) - g i (γ 0) < 0 :=
          neg_of_mul_neg_right ht (inv_nonneg.mpr htpos.le)
        rw [hγ0, heq, sub_zero] at hsub
        exact hsub.le
      · have hi_mem : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq, hzero⟩
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩)]
          with t ht
        have := hconst_all (Sum.inr ⟨i, hi_mem⟩) t ht
        simpa [Φ, heq] using this.le
  have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ eqIneqFeasible h g := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, h j (γ t) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩)]
        with t ht j
      have := hconst_all (Sum.inl j) t ht
      simpa [Φ, hx.1 j] using this
    filter_upwards [h1, Filter.eventually_all.mpr hγ_g_le] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  have hsec : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [hγ0, zero_add] using hγ_deriv0.tendsto_slope_zero_right
  exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hγ_feas hsec

end Hierarchy

section KKTTheorems

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
/-- Any local minimum of a differentiable objective `f` on `eqIneqFeasible h g` satisfies
`-f' ∈ polarCone (posTangentConeAt (eqIneqFeasible h g) x)`. -/
theorem neg_fderiv_mem_polarCone_tangent_of_isLocalMinOn
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {f' : StrongDual ℝ E} {x : E}
    (_hx : x ∈ eqIneqFeasible h g) (hf : HasFDerivAt f f' x)
    (hmin : IsLocalMinOn f (eqIneqFeasible h g) x) :
    -f' ∈ polarCone (posTangentConeAt (eqIneqFeasible h g) x) := by
  intro d hd
  rw [_root_.neg_apply, neg_nonpos]
  obtain ⟨t, w, ht_pos, ht_lim, hw_lim, hev⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mp hd
  have hmin_ev : ∀ᶠ n in atTop, f x ≤ f (x + t n • w n) := by
    have hlim : Tendsto (fun n ↦ x + t n • w n) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht_lim.smul hw_lim)
    have hnhds : ∀ᶠ y in 𝓝[eqIneqFeasible h g] x, f x ≤ f y := hmin
    have htend_within : Tendsto (fun n ↦ x + t n • w n) atTop (𝓝[eqIneqFeasible h g] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, hev⟩
    exact htend_within.eventually hnhds
  have hsec := tendsto_secant_of_hasFDerivAt hf ht_pos ht_lim hw_lim
  refine ge_of_tendsto hsec ?_
  filter_upwards [hmin_ev] with n hn
  exact mul_nonneg (inv_nonneg.mpr (ht_pos n).le) (sub_nonneg.mpr hn)

/-- **KKT multiplier existence under Guignard CQ** on arbitrary real normed spaces `E`:
at any feasible local minimum of a differentiable objective subject to finite differentiable
equality and inequality constraints, Guignard's constraint qualification guarantees actual KKT
multipliers `(lam, μ)`. -/
@[main_result, folklore]
theorem exists_isEqIneqKKT_of_guignardCQ
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hdf : DifferentiableAt ℝ f x)
    (_hdh : ∀ j, DifferentiableAt ℝ (h j) x)
    (_hdg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hmin : IsLocalMinOn f (eqIneqFeasible h g) x)
    (hG : IsGuignardCQ h g (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) x) :
    ∃ (lam : J → ℝ) (μ : I → ℝ), IsEqIneqKKT f h g x lam μ := by
  classical
  have hpol_tan := neg_fderiv_mem_polarCone_tangent_of_isLocalMinOn hx hdf.hasFDerivAt hmin
  have hpol_lin : -fderiv ℝ f x ∈
      polarCone (linearizedCone (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) g x) :=
    hG hpol_tan
  have hfarkas_cond : ∀ d : E, (∀ j, fderiv ℝ (h j) x d = 0) →
      (∀ i : activeSet g x, fderiv ℝ (g i.1) x d ≤ 0) → (-fderiv ℝ f x) d ≤ 0 :=
    fun d hh hg ↦ hpol_lin d ⟨hh, fun i hi ↦ hg ⟨i, hi⟩⟩
  obtain ⟨lam, μA, hμA, hstatA⟩ :=
    (dual_farkas_eq_ineq (fun j ↦ fderiv ℝ (h j) x)
      (fun i : activeSet g x ↦ fderiv ℝ (g i.1) x) (-fderiv ℝ f x)).mp hfarkas_cond
  let μ : I → ℝ := fun i ↦ if hi : g i x = 0 then μA ⟨i, hi⟩ else 0
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
    dsimp [μ]; split_ifs with hi <;> [exact hμA ⟨i, hi⟩; exact le_rfl]
  have hcomp : ∀ i, μ i * g i x = 0 := fun i ↦ by
    dsimp [μ]; split_ifs with hi <;> simp [hi]
  have hsum_μ : ∑ i : I, μ i • fderiv ℝ (g i) x =
      ∑ i : activeSet g x, μA i • fderiv ℝ (g i.1) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I ↦ g i x = 0)]
    have hinact : ∑ i ∈ Finset.univ.filter (fun i : I ↦ ¬ g i x = 0),
        μ i • fderiv ℝ (g i) x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [μ, (Finset.mem_filter.mp hi).2]
    rw [hinact, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun i : I ↦ g i x = 0)]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp [activeSet])
      (fun _ ↦ by simp) fun i _ ↦ ?_
    dsimp [μ]; simp only [(Finset.mem_filter.mp i.2).2, ↓reduceDIte]; rfl
  have hstat : fderiv ℝ f x + ∑ j, lam j • fderiv ℝ (h j) x + ∑ i, μ i • fderiv ℝ (g i) x = 0 := by
    rw [hsum_μ]
    calc fderiv ℝ f x + ∑ j, lam j • fderiv ℝ (h j) x +
            ∑ i : activeSet g x, μA i • fderiv ℝ (g i.1) x
        = fderiv ℝ f x + (-fderiv ℝ f x) := by rw [add_assoc, ← hstatA]
      _ = 0 := add_neg_cancel _
  exact ⟨lam, μ, hx.1, hx.2, hμ_nn, hcomp, hstat⟩

/-- **KKT multiplier existence under Abadie CQ**. -/
@[main_result, folklore]
theorem exists_isEqIneqKKT_of_abadieCQ
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hdf : DifferentiableAt ℝ f x)
    (hdh : ∀ j, DifferentiableAt ℝ (h j) x)
    (hdg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hmin : IsLocalMinOn f (eqIneqFeasible h g) x)
    (hA : IsAbadieCQ h g (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) x) :
    ∃ (lam : J → ℝ) (μ : I → ℝ), IsEqIneqKKT f h g x lam μ :=
  exists_isEqIneqKKT_of_guignardCQ hx hdf hdh hdg hmin hA.isGuignardCQ

/-- **KKT multiplier existence under MFCQ** `[zowe1979]` on arbitrary real normed spaces `E`.
This statement differs from `[zowe1979]` by proving multiplier existence for finite equality and
inequality constraints via `isMFCQ_implies_isAbadieCQ` and `dual_farkas_eq_ineq`. -/
@[main_result, cite zowe1979 "KKT existence under equality-inequality MFCQ" (relation := adapted)]
theorem exists_isEqIneqKKT_of_mfcq
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hdf : DifferentiableAt ℝ f x)
    (hdh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x)
    (hdg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hmin : IsLocalMinOn f (eqIneqFeasible h g) x)
    (hmfcq : IsMFCQ (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) g x) :
    ∃ (lam : J → ℝ) (μ : I → ℝ), IsEqIneqKKT f h g x lam μ :=
  exists_isEqIneqKKT_of_abadieCQ hx hdf (fun j ↦ (hdh j).differentiableAt) hdg hmin
    (isMFCQ_implies_isAbadieCQ hx hdh (fun i ↦ (hdg i).hasFDerivAt) hmfcq)

/-- **KKT multiplier existence under LICQ** on arbitrary real normed spaces `E`. -/
@[main_result, folklore]
theorem exists_isEqIneqKKT_of_licq
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hdf : DifferentiableAt ℝ f x)
    (hdh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x)
    (hdg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hmin : IsLocalMinOn f (eqIneqFeasible h g) x)
    (hlicq : IsLICQ (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) g x) :
    ∃ (lam : J → ℝ) (μ : I → ℝ), IsEqIneqKKT f h g x lam μ :=
  exists_isEqIneqKKT_of_mfcq hx hdf hdh hdg hmin hlicq.isMFCQ

/-- **KKT multiplier uniqueness under LICQ** on arbitrary real normed spaces `E`. -/
@[main_result, folklore]
theorem unique_isEqIneqKKT_of_licq
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    {lam₁ lam₂ : J → ℝ} {μ₁ μ₂ : I → ℝ}
    (hlicq : IsLICQ (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) g x)
    (hk₁ : IsEqIneqKKT f h g x lam₁ μ₁) (hk₂ : IsEqIneqKKT f h g x lam₂ μ₂) :
    lam₁ = lam₂ ∧ μ₁ = μ₂ := by
  classical
  have hμ_inact (lam : J → ℝ) (μ : I → ℝ) (hk : IsEqIneqKKT f h g x lam μ)
      (i : I) (hi : g i x ≠ 0) : μ i = 0 := by
    exact (mul_eq_zero.mp (hk.2.2.2.1 i)).resolve_right hi
  have hdiff :
      ∑ j : J, (lam₁ j - lam₂ j) • fderiv ℝ (h j) x +
      ∑ i : activeSet g x, (μ₁ i.1 - μ₂ i.1) • fderiv ℝ (g i.1) x = 0 := by
    have hsum_eq (μ : I → ℝ) (hzero : ∀ i, g i x ≠ 0 → μ i = 0) :
        ∑ i : I, μ i • fderiv ℝ (g i) x =
          ∑ i : activeSet g x, μ i.1 • fderiv ℝ (g i.1) x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I ↦ g i x = 0)]
      have hinact : ∑ i ∈ Finset.univ.filter (fun i : I ↦ ¬ g i x = 0),
          μ i • fderiv ℝ (g i) x = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hzero i (Finset.mem_filter.mp hi).2]
      rw [hinact, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun i : I ↦ g i x = 0)]
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp [activeSet])
        (fun _ ↦ by simp) fun _ _ ↦ rfl
    have hs1 := hk₁.2.2.2.2
    have hs2 := hk₂.2.2.2.2
    rw [hsum_eq μ₁ (hμ_inact lam₁ μ₁ hk₁)] at hs1
    rw [hsum_eq μ₂ (hμ_inact lam₂ μ₂ hk₂)] at hs2
    have hsub := congrArg₂ (· - ·) hs1 hs2
    simp only [sub_self] at hsub
    have heq :
        (fderiv ℝ f x + ∑ j, lam₁ j • fderiv ℝ (h j) x +
          ∑ i : activeSet g x, μ₁ i.1 • fderiv ℝ (g i.1) x) -
        (fderiv ℝ f x + ∑ j, lam₂ j • fderiv ℝ (h j) x +
          ∑ i : activeSet g x, μ₂ i.1 • fderiv ℝ (g i.1) x) =
        ∑ j, (lam₁ j - lam₂ j) • fderiv ℝ (h j) x +
          ∑ i : activeSet g x, (μ₁ i.1 - μ₂ i.1) • fderiv ℝ (g i.1) x := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [← heq, hsub]
  let c : J ⊕ activeSet g x → ℝ := Sum.elim (fun j ↦ lam₁ j - lam₂ j) (fun i ↦ μ₁ i.1 - μ₂ i.1)
  have hsum_c : ∑ s : J ⊕ activeSet g x,
      c s • Sum.elim (fun j ↦ fderiv ℝ (h j) x)
        (fun i : activeSet g x ↦ fderiv ℝ (g i.1) x) s = 0 := by
    rw [Fintype.sum_sum_type]
    exact hdiff
  have hc0 := Fintype.linearIndependent_iff.mp hlicq c hsum_c
  refine ⟨funext fun j ↦ sub_eq_zero.mp (hc0 (Sum.inl j)), funext fun i ↦ ?_⟩
  by_cases hi : g i x = 0
  · exact sub_eq_zero.mp (hc0 (Sum.inr ⟨i, hi⟩))
  · rw [hμ_inact lam₁ μ₁ hk₁ i hi, hμ_inact lam₂ μ₂ hk₂ i hi]

/-- **KKT multiplier existence under CRCQ** on arbitrary real normed spaces `E`. -/
@[main_result, folklore]
theorem exists_isEqIneqKKT_of_crcq
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hdf : DifferentiableAt ℝ f x)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) x)
    (hmin : IsLocalMinOn f (eqIneqFeasible h g) x)
    (hcrcq : IsCRCQ h g x) :
    ∃ (lam : J → ℝ) (μ : I → ℝ), IsEqIneqKKT f h g x lam μ :=
  exists_isEqIneqKKT_of_abadieCQ hx hdf (fun j ↦ (hh j).differentiableAt one_ne_zero)
    (fun i ↦ (hg i).differentiableAt one_ne_zero) hmin (isCRCQ_implies_isAbadieCQ hx hh hg hcrcq)

/-- **Gauvin's theorem (compactness of the KKT multiplier set under MFCQ)** on arbitrary real
normed spaces `E`. -/
@[main_result, folklore]
theorem isCompact_multiplierSet_of_mfcq
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {x : E}
    (hmfcq : IsMFCQ (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) g x) :
    IsCompact {p : (J → ℝ) × (I → ℝ) | IsEqIneqKKT f h g x p.1 p.2} := by
  classical
  let M : Set ((J → ℝ) × (I → ℝ)) := {p | IsEqIneqKKT f h g x p.1 p.2}
  have hclosed : IsClosed M := by
    have heq : M =
        {p | ∀ j, h j x = 0} ∩
        {p | ∀ i, g i x ≤ 0} ∩
        (⋂ i, {p : (J → ℝ) × (I → ℝ) | 0 ≤ p.2 i}) ∩
        (⋂ i, {p : (J → ℝ) × (I → ℝ) | p.2 i * g i x = 0}) ∩
        {p : (J → ℝ) × (I → ℝ) |
          fderiv ℝ f x + ∑ j, p.1 j • fderiv ℝ (h j) x + ∑ i, p.2 i • fderiv ℝ (g i) x = 0} := by
      ext p; simp [M, IsEqIneqKKT, and_assoc]
    rw [heq]
    refine ((((isClosed_const.inter isClosed_const).inter ?_).inter ?_).inter ?_)
    · exact isClosed_iInter fun i ↦ isClosed_Ici.preimage ((continuous_apply i).comp continuous_snd)
    · exact isClosed_iInter fun i ↦ isClosed_eq
        (((continuous_apply i).comp continuous_snd).mul continuous_const) continuous_const
    · refine isClosed_eq ?_ continuous_const
      refine (continuous_const.add ?_).add ?_
      · exact continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp continuous_fst).smul continuous_const
      · exact continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp continuous_snd).smul continuous_const
  have hbdd : Bornology.IsBounded M := by
    by_contra hnot
    -- Unbounded sequence `(lam n, μ n)` in `M`, normalize and take a cluster point on the sphere.
    have hex (n : ℕ) : ∃ p ∈ M, (n : ℝ) + 1 ≤ ‖p‖ := by
      by_contra hle
      push Not at hle
      exact hnot (isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) + 1, fun p hp ↦ (hle p hp).le⟩)
    choose p hp_mem hp_norm using hex
    have hpos (n : ℕ) : 0 < ‖p n‖ := lt_of_lt_of_le (by positivity) (hp_norm n)
    let q : ℕ → (J → ℝ) × (I → ℝ) := fun n ↦ (‖p n‖)⁻¹ • p n
    have hq_sphere (n : ℕ) : q n ∈ Metric.sphere (0 : (J → ℝ) × (I → ℝ)) 1 := by
      simp [q, norm_smul, inv_mul_cancel₀ (hpos n).ne']
    obtain ⟨q₀, hq₀_sph, φ, hφ_mono, hq_lim⟩ :=
      (isCompact_sphere (0 : (J → ℝ) × (I → ℝ)) 1).tendsto_subseq hq_sphere
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hq₀_sph
      exact zero_ne_one hq₀_sph
    have hq₀_μ_nn (i : I) : 0 ≤ q₀.2 i :=
      ge_of_tendsto ((continuous_apply i).comp continuous_snd |>.continuousAt.tendsto.comp hq_lim)
        (Eventually.of_forall fun n ↦
          mul_nonneg (inv_nonneg.mpr (hpos (φ n)).le) ((hp_mem (φ n)).2.2.1 i))
    have hq₀_μ_inact (i : I) (hi : g i x ≠ 0) : q₀.2 i = 0 := by
      refine tendsto_nhds_unique
        ((continuous_apply i).comp continuous_snd |>.continuousAt.tendsto.comp hq_lim)
        (tendsto_const_nhds.congr fun n ↦ ?_)
      have h0 : (p (φ n)).2 i = 0 := (mul_eq_zero.mp ((hp_mem (φ n)).2.2.2.1 i)).resolve_right hi
      simp [q, h0]
    have hnorm_inv_zero : Tendsto (fun n ↦ (‖p (φ n)‖)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [one_div]
      exact inv_anti₀ (by positivity) (by
        have hle : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
        linarith [hp_norm (φ n)])
    have hsum_zero : ∑ j : J, q₀.1 j • fderiv ℝ (h j) x +
        ∑ i : activeSet g x, q₀.2 i.1 • fderiv ℝ (g i.1) x = 0 := by
      have hlim_lhs : Tendsto (fun n ↦
          (‖p (φ n)‖)⁻¹ • fderiv ℝ f x +
          ∑ j : J, (q (φ n)).1 j • fderiv ℝ (h j) x +
          ∑ i : I, (q (φ n)).2 i • fderiv ℝ (g i) x) atTop
          (𝓝 (0 + ∑ j : J, q₀.1 j • fderiv ℝ (h j) x +
            ∑ i : I, q₀.2 i • fderiv ℝ (g i) x)) := by
        have h1 : Tendsto (fun n ↦ (‖p (φ n)‖)⁻¹ • fderiv ℝ f x) atTop (𝓝 0) := by
          simpa only [zero_smul] using hnorm_inv_zero.smul_const (fderiv ℝ f x)
        have h2 : Tendsto (fun n ↦ ∑ j : J, (q (φ n)).1 j • fderiv ℝ (h j) x) atTop
            (𝓝 (∑ j : J, q₀.1 j • fderiv ℝ (h j) x)) :=
          tendsto_finsetSum _ fun j _ ↦
            (((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp
              hq_lim).smul_const _
        have h3 : Tendsto (fun n ↦ ∑ i : I, (q (φ n)).2 i • fderiv ℝ (g i) x) atTop
            (𝓝 (∑ i : I, q₀.2 i • fderiv ℝ (g i) x)) :=
          tendsto_finsetSum _ fun i _ ↦
            (((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp
              hq_lim).smul_const _
        exact (h1.add h2).add h3
      have hev_zero : Tendsto (fun n ↦
          (‖p (φ n)‖)⁻¹ • fderiv ℝ f x +
          ∑ j : J, (q (φ n)).1 j • fderiv ℝ (h j) x +
          ∑ i : I, (q (φ n)).2 i • fderiv ℝ (g i) x) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have hs := congrArg (fun ξ : StrongDual ℝ E ↦ (‖p (φ n)‖)⁻¹ • ξ) (hp_mem (φ n)).2.2.2.2
        simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at hs
        simpa [q] using hs.symm
      have hfull := tendsto_nhds_unique hlim_lhs hev_zero
      rw [zero_add] at hfull
      have hsub_eq : ∑ i : I, q₀.2 i • fderiv ℝ (g i) x =
          ∑ i : activeSet g x, q₀.2 i.1 • fderiv ℝ (g i.1) x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I ↦ g i x = 0)]
        have hinact : ∑ i ∈ Finset.univ.filter (fun i : I ↦ ¬ g i x = 0),
            q₀.2 i • fderiv ℝ (g i) x = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hq₀_μ_inact i (Finset.mem_filter.mp hi).2]
        rw [hinact, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun i : I ↦ g i x = 0)]
        exact Finset.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp [activeSet])
          (fun _ ↦ by simp) fun _ _ ↦ rfl
      rwa [hsub_eq] at hfull
    have hpli := (isMFCQ_iff_positive_linear_independence
      (fun j ↦ fderiv ℝ (h j) x) (fun i ↦ fderiv ℝ (g i) x) g x).mp hmfcq
    obtain ⟨hlam0, hμA0⟩ := hpli q₀.1 (fun i ↦ q₀.2 i.1) (fun i ↦ hq₀_μ_nn i.1) hsum_zero
    apply hq₀_ne
    ext j
    · exact hlam0 j
    · by_cases hj : g j x = 0
      · exact hμA0 ⟨j, hj⟩
      · exact hq₀_μ_inact j hj
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

end KKTTheorems

end OptimizationDynamics.VI
