/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OptimizationDynamics.PDE.Parabolic.Evolution
public import OptimizationDynamics.OptimalControl.LinearQuadratic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Optimal control of linear parabolic variational PDEs

This module formalizes the optimal control of linear evolution equations driven
by a bounded control-to-forcing map `B : U →L[ℝ] L²(0, T; H)` over a Gelfand-style
embedding `ι : V →L[ℝ] H` with coercive bilinear form `a`:
- Well-posedness, continuity, uniqueness, and stability of the weak parabolic state.
- Well-posedness, uniqueness, and space–time duality of the backward adjoint state.
- Fréchet differentiability of the reduced distributed-plus-terminal quadratic tracking
  objective, expressed cleanly through the constructed backward adjoint state.
- First-order variational inequality characterization, existence and uniqueness of
  optimal controls on arbitrary nonempty closed convex sets `K ⊆ U`, and target/data
  perturbation stability.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section ProductL2Helper

variable {U Y₁ Y₂ : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]

/-- Pair two bounded linear operators into the `L²`-product Hilbert space `WithLp 2 (Y₁ × Y₂)`. -/
def prodObs (T₁ : U →L[ℝ] Y₁) (T₂ : U →L[ℝ] Y₂) :
    U →L[ℝ] WithLp 2 (Y₁ × Y₂) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (T₁ u, T₂ u)
      map_add' := fun u v ↦ by
        apply (WithLp.equiv 2 (Y₁ × Y₂)).injective
        simp
      map_smul' := fun c u ↦ by
        apply (WithLp.equiv 2 (Y₁ × Y₂)).injective
        simp }
    (‖T₁‖ + ‖T₂‖)
    (fun u ↦ by
      rw [WithLp.prod_norm_eq_of_L2]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      change ‖T₁ u‖ ^ 2 + ‖T₂ u‖ ^ 2 ≤ ((‖T₁‖ + ‖T₂‖) * ‖u‖) ^ 2
      have h1 : ‖T₁ u‖ ≤ ‖T₁‖ * ‖u‖ := T₁.le_opNorm u
      have h2 : ‖T₂ u‖ ≤ ‖T₂‖ * ‖u‖ := T₂.le_opNorm u
      nlinarith [sq_nonneg (‖T₁‖ * ‖u‖), sq_nonneg (‖T₂‖ * ‖u‖),
        mul_nonneg (norm_nonneg T₁) (norm_nonneg T₂), sq_nonneg ‖u‖,
        sq_le_sq' (by linarith [norm_nonneg (T₁ u)]) h1,
        sq_le_sq' (by linarith [norm_nonneg (T₂ u)]) h2])

@[simp]
theorem prodObs_apply (T₁ : U →L[ℝ] Y₁) (T₂ : U →L[ℝ] Y₂) (u : U) :
    prodObs T₁ T₂ u = WithLp.toLp 2 (T₁ u, T₂ u) := rfl

theorem prodObs_norm_sq (T₁ : U →L[ℝ] Y₁) (T₂ : U →L[ℝ] Y₂) (u : U) :
    ‖prodObs T₁ T₂ u‖ ^ 2 = ‖T₁ u‖ ^ 2 + ‖T₂ u‖ ^ 2 := by
  rw [prodObs_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem prodObs_adjoint [CompleteSpace U] [CompleteSpace Y₁] [CompleteSpace Y₂]
    (T₁ : U →L[ℝ] Y₁) (T₂ : U →L[ℝ] Y₂) (z : WithLp 2 (Y₁ × Y₂)) :
    (prodObs T₁ T₂).adjoint z =
      T₁.adjoint (WithLp.ofLp z).1 + T₂.adjoint (WithLp.ofLp z).2 := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    prodObs_apply, WithLp.prod_inner_apply]

/-- Adjoint of pointwise bounded linear composition on `L²(0, T; H)`. -/
theorem compLpL_adjoint {H Y : Type*} {T : ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : H →L[ℝ] Y) :
    (L.compLpL (p := 2) (μ := volume.restrict (Icc 0 T))).adjoint =
      L.adjoint.compLpL (p := 2) (μ := volume.restrict (Icc 0 T)) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  simp only [L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL L f,
    ContinuousLinearMap.coeFn_compLpL L.adjoint g] with t hLf hLg
  rw [hLf, hLg, ContinuousLinearMap.adjoint_inner_left]

end ProductL2Helper

namespace Parabolic

open OptimizationDynamics.PDE.Parabolic

section StateWellPosedness

variable {V H U : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
  (hι_dense : DenseRange ι) (ha : IsCoercive a)
  {T : ℝ}
  (B : U →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T)))
  (f : Lp H 2 (volume.restrict (Icc 0 T)))
  (y₀ : H)

/-- Free (uncontrolled) parabolic state trajectory solving `y' + A y = f`, `y(0) = y₀`. -/
def freeState (t : ℝ) : H :=
  mildSolution ι a hι_dense ha y₀ f t

/-- Parabolic state trajectory solving `y' + A y = B u + f`, `y(0) = y₀`. -/
def state (u : U) (t : ℝ) : H :=
  mildSolution ι a hι_dense ha y₀ (fun s ↦ (B u + f) s) t

/-- The free parabolic state belongs to `L²(0, T; H)`. -/
def freeStateL2 (hT : 0 ≤ T) : Lp H 2 (volume.restrict (Icc 0 T)) :=
  (memLp_mildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp f)).toLp _

/-- The `L²(0, T; H)` controlled parabolic state `freeStateL2 + duhamelL2 (B u)`. -/
def stateL2 (hT : 0 ≤ T) (u : U) : Lp H 2 (volume.restrict (Icc 0 T)) :=
  freeStateL2 ι a hι_dense ha f y₀ hT + duhamelL2 ι a hι_dense ha hT (B u)

@[simp]
theorem state_initial (u : U) : state ι a hι_dense ha B f y₀ u 0 = y₀ :=
  mildSolution_initial ι a hι_dense ha y₀ _

theorem state_continuousOn (u : U) : ContinuousOn (state ι a hι_dense ha B f y₀ u) (Icc 0 T) :=
  continuousOn_mildSolution ι a hι_dense ha y₀ (integrableOn_of_lp (B u + f))

/-- **Existence of the controlled parabolic state.** For every control `u ∈ U`, the
constructed `state` satisfies the weak variational parabolic equation on `[0, T]`. -/
theorem state_spec (hT : 0 ≤ T) (u : U) :
    IsWeakParabolicSolution ι a T y₀ (fun s ↦ (B u + f) s) (state ι a hι_dense ha B f y₀ u) :=
  mildSolution_isWeakParabolicSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B u + f))

/-- **Uniqueness of the controlled parabolic state.** -/
theorem state_unique (hT : 0 ≤ T) (u : U) {y : ℝ → H}
    (hy : IsWeakParabolicSolution ι a T y₀ (fun s ↦ (B u + f) s) y) :
    EqOn y (state ι a hι_dense ha B f y₀ u) (Icc 0 T) :=
  eqOn_mildSolution_of_isWeakParabolicSolution ι a hι_dense ha hT y₀
    (integrableOn_of_lp (B u + f)) hy

private theorem eventual_uIoc_of_Icc {E : Type*}
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {φ₁ φ₂ : ℝ → E}
    (hφ : φ₁ =ᵐ[volume.restrict (Icc 0 T)] φ₂) :
    ∀ᵐ s : ℝ, s ∈ uIoc 0 t → φ₁ s = φ₂ s := by
  rw [uIoc_of_le ht0, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)) hφ

theorem stateL2_ae_eq (hT : 0 ≤ T) (u : U) :
    (stateL2 ι a hι_dense ha B f y₀ hT u : ℝ → H) =ᵐ[volume.restrict (Icc 0 T)]
      state ι a hι_dense ha B f y₀ u := by
  have hfree := MemLp.coeFn_toLp
    (memLp_mildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp f))
  have hduh := duhamelL2_ae_eq ι a hι_dense ha hT (B u)
  have hadd := Lp.coeFn_add (freeStateL2 ι a hι_dense ha f y₀ hT)
    (duhamelL2 ι a hι_dense ha hT (B u))
  filter_upwards [hfree, hduh, hadd, ae_restrict_mem measurableSet_Icc] with
      t hft hdt hat ht
  dsimp only [stateL2, freeStateL2] at hat ⊢
  rw [hat, Pi.add_apply, hft, hdt]
  have hsum := mildSolution_add ι a hι_dense ha y₀ 0 (f : ℝ → H) (B u : ℝ → H) ht.1 ht.2
    (integrableOn_of_lp f) (integrableOn_of_lp (B u))
  rw [add_zero] at hsum
  rw [← hsum, state]
  dsimp [mildSolution]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventual_uIoc_of_Icc ht.1 ht.2 (Lp.coeFn_add (B u) f)] with s hs_ae hs
  congr 1
  exact (add_comm ((f : ℝ → H) s) ((B u : ℝ → H) s)).trans (hs_ae hs).symm

theorem state_terminal_eq_free_add_duhamel (hT : 0 ≤ T) (u : U) :
    state ι a hι_dense ha B f y₀ u T =
      freeState ι a hι_dense ha f y₀ T + duhamelTerminal ι a hι_dense ha hT (B u) := by
  have hsum := mildSolution_add ι a hι_dense ha y₀ 0 (f : ℝ → H) (B u : ℝ → H) hT le_rfl
    (integrableOn_of_lp f) (integrableOn_of_lp (B u))
  rw [add_zero] at hsum
  change state ι a hι_dense ha B f y₀ u T =
    mildSolution ι a hι_dense ha y₀ (f : ℝ → H) T + mildSolution ι a hι_dense ha 0 (B u : ℝ → H) T
  rw [← hsum, state]
  dsimp [mildSolution]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventual_uIoc_of_Icc hT le_rfl (Lp.coeFn_add (B u) f)] with s hs_ae hs
  congr 1
  exact (hs_ae hs).trans (by simp [add_comm])

/-- Pointwise stability of the parabolic state with respect to control perturbations. -/
theorem state_stability (hT : 0 ≤ T) (u₁ u₂ : U) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖state ι a hι_dense ha B f y₀ u₁ t - state ι a hι_dense ha B f y₀ u₂ t‖ ≤
      Real.sqrt T * ‖B‖ * ‖u₁ - u₂‖ := by
  have hb := mildSolution_stability ι a hι_dense ha y₀ y₀ ht0 htT
    (integrableOn_of_lp (B u₁ + f)) (integrableOn_of_lp (B u₂ + f))
  rw [sub_self, norm_zero, zero_add] at hb
  have hsub_ae : (fun s ↦ (B u₁ + f) s - (B u₂ + f) s) =ᵐ[volume.restrict (Icc 0 T)]
      ⇑(B (u₁ - u₂)) := by
    have h1 := Lp.coeFn_add (B u₁) f
    have h2 := Lp.coeFn_add (B u₂) f
    have h3 := Lp.coeFn_sub (B u₁) (B u₂)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    simp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3
    rw [map_sub, hs1, hs2, hs3]
    abel
  have hint_eq : ∫ s in (0 : ℝ)..t, ‖(B u₁ + f) s - (B u₂ + f) s‖ =
      ∫ s in (0 : ℝ)..t, ‖B (u₁ - u₂) s‖ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [eventual_uIoc_of_Icc ht0 htT hsub_ae] with s hs_ae hs
    rw [hs_ae hs]
  have hi_T : IntervalIntegrable (fun s ↦ ‖B (u₁ - u₂) s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_of_lp (B (u₁ - u₂))).norm
  have hmono : ∫ s in (0 : ℝ)..t, ‖B (u₁ - u₂) s‖ ≤ ∫ s in (0 : ℝ)..T, ‖B (u₁ - u₂) s‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht0 htT
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hi_T
  have hcs := norm_integral_lp_le hT (B (u₁ - u₂))
  have hop : Real.sqrt T * ‖B (u₁ - u₂)‖ ≤ Real.sqrt T * (‖B‖ * ‖u₁ - u₂‖) :=
    mul_le_mul_of_nonneg_left (B.le_opNorm (u₁ - u₂)) (Real.sqrt_nonneg T)
  calc ‖state ι a hι_dense ha B f y₀ u₁ t - state ι a hι_dense ha B f y₀ u₂ t‖
    _ ≤ ∫ s in (0 : ℝ)..t, ‖(B u₁ + f) s - (B u₂ + f) s‖ := hb
    _ = ∫ s in (0 : ℝ)..t, ‖B (u₁ - u₂) s‖ := hint_eq
    _ ≤ ∫ s in (0 : ℝ)..T, ‖B (u₁ - u₂) s‖ := hmono
    _ ≤ Real.sqrt T * ‖B (u₁ - u₂)‖ := hcs
    _ ≤ Real.sqrt T * (‖B‖ * ‖u₁ - u₂‖) := hop
    _ = Real.sqrt T * ‖B‖ * ‖u₁ - u₂‖ := (mul_assoc _ _ _).symm

end StateWellPosedness

section OptimalControl

variable {V H U Yd YT : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Yd] [InnerProductSpace ℝ Yd] [CompleteSpace Yd]
  [NormedAddCommGroup YT] [InnerProductSpace ℝ YT] [CompleteSpace YT]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
  (hι_dense : DenseRange ι) (ha : IsCoercive a)
  {T : ℝ} (hT : 0 ≤ T)
  (B : U →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T)))
  (f : Lp H 2 (volume.restrict (Icc 0 T)))
  (y₀ : H)
  (C : Lp H 2 (volume.restrict (Icc 0 T)) →L[ℝ] Yd) (yd : Yd)
  (CT : H →L[ℝ] YT) (yT : YT)

/-- Backward parabolic adjoint trajectory associated to control `u ∈ U`, solving
`-p' + A* p = C* (C y(u) - yd)` on `[0, T]` with terminal datum `p(T) = CT* (CT y(u)(T) - yT)`. -/
def adjointState (u : U) (t : ℝ) : H :=
  backwardAdjoint ι a hι_dense ha T
    (CT.adjoint (CT (state ι a hι_dense ha B f y₀ u T) - yT))
    (C.adjoint (C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd)) t

/-- The `L²(0, T; H)` representation of the backward parabolic adjoint state. -/
def adjointStateL2 (u : U) : Lp H 2 (volume.restrict (Icc 0 T)) :=
  backwardTerminalL2 ι a hι_dense ha hT
      (CT.adjoint (CT (state ι a hι_dense ha B f y₀ u T) - yT)) +
    backwardDuhamelL2 ι a hι_dense ha hT
      (C.adjoint (C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd))

omit [CompleteSpace U] in
@[simp]
theorem adjointState_terminal (u : U) :
    adjointState ι a hι_dense ha hT B f y₀ C yd CT yT u T =
      CT.adjoint (CT (state ι a hι_dense ha B f y₀ u T) - yT) :=
  backwardAdjoint_terminal ι a hι_dense ha T _ _

omit [CompleteSpace U] in
theorem adjointState_continuousOn (u : U) :
    ContinuousOn (adjointState ι a hι_dense ha hT B f y₀ C yd CT yT u) (Icc 0 T) :=
  continuousOn_backwardAdjoint ι a hι_dense ha _ (integrableOn_of_lp _)

omit [CompleteSpace U] in
/-- **Existence of the backward parabolic adjoint state.** -/
theorem adjointState_spec (u : U) :
    IsWeakBackwardAdjoint ι a T
      (CT.adjoint (CT (state ι a hι_dense ha B f y₀ u T) - yT))
      (fun s ↦ (C.adjoint (C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd)) s)
      (adjointState ι a hι_dense ha hT B f y₀ C yd CT yT u) :=
  backwardAdjoint_isWeakBackwardAdjoint ι a hι_dense ha hT _ (integrableOn_of_lp _)

omit [CompleteSpace U] in
/-- **Uniqueness of the backward parabolic adjoint state.** -/
theorem adjointState_unique (u : U) {p : ℝ → H}
    (hp : IsWeakBackwardAdjoint ι a T
      (CT.adjoint (CT (state ι a hι_dense ha B f y₀ u T) - yT))
      (fun s ↦ (C.adjoint (C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd)) s) p) :
    EqOn p (adjointState ι a hι_dense ha hT B f y₀ C yd CT yT u) (Icc 0 T) :=
  eqOn_backwardAdjoint_of_isWeakBackwardAdjoint ι a hι_dense ha hT _ (integrableOn_of_lp _) hp

omit [CompleteSpace U] in
theorem adjointStateL2_ae_eq (u : U) :
    (adjointStateL2 ι a hι_dense ha hT B f y₀ C yd CT yT u : ℝ → H) =ᵐ[volume.restrict (Icc 0 T)]
      adjointState ι a hι_dense ha hT B f y₀ C yd CT yT u := by
  let pT := CT.adjoint (CT (state ι a hι_dense ha B f y₀ u T) - yT)
  let r := C.adjoint (C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd)
  have h1 := backwardTerminalL2_ae_eq ι a hι_dense ha hT pT
  have h2 := backwardDuhamelL2_ae_eq ι a hι_dense ha hT r
  have hadd := Lp.coeFn_add (backwardTerminalL2 ι a hι_dense ha hT pT)
    (backwardDuhamelL2 ι a hι_dense ha hT r)
  filter_upwards [h1, h2, hadd, ae_restrict_mem measurableSet_Icc] with t h1t h2t hat ht
  dsimp only [pT, r] at h1t h2t
  rw [adjointStateL2, hat, Pi.add_apply, h1t, h2t]
  have hb := backwardAdjoint_add ι a hι_dense ha pT 0 (fun _ : ℝ ↦ (0 : H)) (r : ℝ → H)
    ht.1 ht.2 (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : H)) (Icc 0 T))
    (integrableOn_of_lp r)
  rw [add_zero] at hb
  have hzr : (fun _ : ℝ ↦ (0 : H)) + (r : ℝ → H) = (r : ℝ → H) := by
    ext _; simp
  rw [hzr] at hb
  exact hb.symm

/-- Control-to-observation bounded linear map into `WithLp 2 (Yd × YT)` for the homogeneous
state sensitivity `u ↦ (C y_hom(u), CT y_hom(u)(T))`. -/
def controlToObsOp : U →L[ℝ] WithLp 2 (Yd × YT) :=
  prodObs ((C.comp (duhamelL2 ι a hι_dense ha hT)).comp B)
    ((CT.comp (duhamelTerminal ι a hι_dense ha hT)).comp B)

/-- Shifted target `(yd - C freeStateL2, yT - CT (freeState T))` in `WithLp 2 (Yd × YT)`. -/
def targetShift : WithLp 2 (Yd × YT) :=
  WithLp.toLp 2 (yd - C (freeStateL2 ι a hι_dense ha f y₀ hT),
    yT - CT (freeState ι a hι_dense ha f y₀ T))

/-- Reduced quadratic distributed-plus-terminal tracking objective for the parabolic PDE. -/
def reducedObjective (α : ℝ) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd‖ ^ 2 +
    (1 / 2 : ℝ) * ‖CT (state ι a hι_dense ha B f y₀ u T) - yT‖ ^ 2 +
    α / 2 * ‖u‖ ^ 2

/-- Reduced Riesz gradient computed from the constructed backward parabolic adjoint state:
`∇J(u) = B* p(u) + α u`. -/
def reducedGradient (α : ℝ) (u : U) : U :=
  B.adjoint (adjointStateL2 ι a hι_dense ha hT B f y₀ C yd CT yT u) + α • u

omit [CompleteSpace U] [CompleteSpace Yd] [CompleteSpace YT] in
theorem reducedObjective_eq_trackingObjective (α : ℝ) (u : U) :
    reducedObjective ι a hι_dense ha hT B f y₀ C yd CT yT α u =
      trackingObjective (controlToObsOp ι a hι_dense ha hT B C CT)
        (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α u := by
  have hd1 : (C.comp (duhamelL2 ι a hι_dense ha hT)).comp B u -
      (yd - C (freeStateL2 ι a hι_dense ha f y₀ hT)) =
      C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd := by
    simp only [stateL2, ContinuousLinearMap.comp_apply, map_add]
    abel
  have hd2 : (CT.comp (duhamelTerminal ι a hι_dense ha hT)).comp B u -
      (yT - CT (freeState ι a hι_dense ha f y₀ T)) =
      CT (state ι a hι_dense ha B f y₀ u T) - yT := by
    rw [state_terminal_eq_free_add_duhamel ι a hι_dense ha B f y₀ hT u]
    simp only [ContinuousLinearMap.comp_apply, map_add]
    abel
  have hsq : ‖controlToObsOp ι a hι_dense ha hT B C CT u -
      targetShift ι a hι_dense ha hT f y₀ C yd CT yT‖ ^ 2 =
      ‖C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd‖ ^ 2 +
        ‖CT (state ι a hι_dense ha B f y₀ u T) - yT‖ ^ 2 := by
    rw [controlToObsOp, targetShift, prodObs_apply]
    have hsub : WithLp.toLp 2 ((C.comp (duhamelL2 ι a hι_dense ha hT)).comp B u,
          (CT.comp (duhamelTerminal ι a hι_dense ha hT)).comp B u) -
        WithLp.toLp 2 (yd - C (freeStateL2 ι a hι_dense ha f y₀ hT),
          yT - CT (freeState ι a hι_dense ha f y₀ T)) =
        WithLp.toLp 2 (C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd,
          CT (state ι a hι_dense ha B f y₀ u T) - yT) := by
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, hd1, hd2]
    rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  simp only [trackingObjective, reducedObjective, hsq]
  ring

theorem trackingGradient_eq_reducedGradient (α : ℝ) (u : U) :
    trackingGradient (controlToObsOp ι a hι_dense ha hT B C CT)
        (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α u =
      reducedGradient ι a hι_dense ha hT B f y₀ C yd CT yT α u := by
  have hd1 : (C.comp (duhamelL2 ι a hι_dense ha hT)).comp B u -
      (yd - C (freeStateL2 ι a hι_dense ha f y₀ hT)) =
      C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd := by
    simp only [stateL2, ContinuousLinearMap.comp_apply, map_add]
    abel
  have hd2 : (CT.comp (duhamelTerminal ι a hι_dense ha hT)).comp B u -
      (yT - CT (freeState ι a hι_dense ha f y₀ T)) =
      CT (state ι a hι_dense ha B f y₀ u T) - yT := by
    rw [state_terminal_eq_free_add_duhamel ι a hι_dense ha B f y₀ hT u]
    simp only [ContinuousLinearMap.comp_apply, map_add]
    abel
  have hdiff : controlToObsOp ι a hι_dense ha hT B C CT u -
      targetShift ι a hι_dense ha hT f y₀ C yd CT yT =
      WithLp.toLp 2 (C (stateL2 ι a hι_dense ha B f y₀ hT u) - yd,
        CT (state ι a hι_dense ha B f y₀ u T) - yT) := by
    rw [controlToObsOp, targetShift, prodObs_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk, hd1, hd2]
  rw [trackingGradient, hdiff]
  simp only [reducedGradient, controlToObsOp, prodObs_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    duhamelL2_adjoint, duhamelTerminal_adjoint, adjointStateL2, map_add]
  abel

/-- **Fréchet derivative of the reduced parabolic tracking objective.** The derivative
at `u` is computed from the constructed backward parabolic adjoint `adjointState u`. -/
@[main_result, folklore]
theorem hasFDerivAt_reducedObjective (α : ℝ) (u : U) :
    HasFDerivAt (reducedObjective ι a hι_dense ha hT B f y₀ C yd CT yT α)
      (innerSL ℝ (reducedGradient ι a hι_dense ha hT B f y₀ C yd CT yT α u)) u := by
  have h := hasFDerivAt_trackingObjective
    (controlToObsOp ι a hι_dense ha hT B C CT)
    (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α u
  rw [trackingGradient_eq_reducedGradient] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦
    reducedObjective_eq_trackingObjective ι a hι_dense ha hT B f y₀ C yd CT yT α v)

/-- **First-order optimality condition for parabolic optimal control.** On any convex
admissible control set `K ⊆ U`, `u ∈ K` minimizes `reducedObjective` if and only if
`⟪B* p(u) + α u, v - u⟫ ≥ 0` for all `v ∈ K`. -/
@[main_result, folklore]
theorem isMinOn_reducedObjective_iff (α : ℝ) {K : Set U} (hK : Convex ℝ K) (hα : 0 ≤ α)
    {u : U} (hu : u ∈ K) :
    IsMinOn (reducedObjective ι a hι_dense ha hT B f y₀ C yd CT yT α) K u ↔
      ∀ v ∈ K, 0 ≤ ⟪B.adjoint (adjointStateL2 ι a hι_dense ha hT B f y₀ C yd CT yT u) +
        α • u, v - u⟫_ℝ := by
  have hfun : reducedObjective ι a hι_dense ha hT B f y₀ C yd CT yT α =
      trackingObjective (controlToObsOp ι a hι_dense ha hT B C CT)
        (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α := by
    ext v
    exact reducedObjective_eq_trackingObjective ι a hι_dense ha hT B f y₀ C yd CT yT α v
  rw [hfun, isMinOn_trackingObjective_iff _ _ α hK hα hu]
  constructor
  · intro hvis v hv
    have h1 := hvis.2 hv
    change 0 ≤ ⟪trackingGradient (controlToObsOp ι a hι_dense ha hT B C CT)
      (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α u, v - u⟫_ℝ at h1
    rw [trackingGradient_eq_reducedGradient] at h1
    exact h1
  · intro hvi
    refine ⟨hu, fun v hv ↦ ?_⟩
    change 0 ≤ ⟪trackingGradient (controlToObsOp ι a hι_dense ha hT B C CT)
      (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α u, v - u⟫_ℝ
    rw [trackingGradient_eq_reducedGradient]
    exact hvi v hv

/-- **Existence and uniqueness of optimal parabolic controls.** For every `α > 0` and
every nonempty closed convex admissible control set `K ⊆ U`, there exists a unique
optimal control `u* ∈ K` minimizing the reduced parabolic objective. -/
@[main_result, folklore]
theorem existsUnique_parabolic_optimal_control (α : ℝ) {K : Set U} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn (reducedObjective ι a hι_dense ha hT B f y₀ C yd CT yT α) K u := by
  have hfun : reducedObjective ι a hι_dense ha hT B f y₀ C yd CT yT α =
      trackingObjective (controlToObsOp ι a hι_dense ha hT B C CT)
        (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α := by
    ext v
    exact reducedObjective_eq_trackingObjective ι a hι_dense ha hT B f y₀ C yd CT yT α v
  rw [hfun]
  exact existsUnique_tracking_minimizer
    (controlToObsOp ι a hι_dense ha hT B C CT)
    (targetShift ι a hι_dense ha hT f y₀ C yd CT yT) α hconv hclosed hne hα

/-- **Stability of optimal parabolic controls with respect to targets.** Perturbing
the distributed target `yd` or terminal target `yT` changes the optimal control by
at most `α⁻¹ ‖(controlToObsOp)* (yd₁ - yd₂, yT₁ - yT₂)‖`. -/
@[main_result, folklore]
theorem parabolic_optimal_control_perturbation (yd₁ yd₂ : Yd) (yT₁ yT₂ : YT) (α : ℝ)
    {K : Set U} (hK : Convex ℝ K) (hα : 0 < α) {u₁ u₂ : U}
    (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hmin₁ : IsMinOn (reducedObjective ι a hι_dense ha hT B f y₀ C yd₁ CT yT₁ α) K u₁)
    (hmin₂ : IsMinOn (reducedObjective ι a hι_dense ha hT B f y₀ C yd₂ CT yT₂ α) K u₂) :
    ‖u₁ - u₂‖ ≤ α⁻¹ * ‖(controlToObsOp ι a hι_dense ha hT B C CT).adjoint
      (WithLp.toLp 2 (yd₁ - yd₂, yT₁ - yT₂))‖ := by
  have h1 : IsMinOn (trackingObjective (controlToObsOp ι a hι_dense ha hT B C CT)
      (targetShift ι a hι_dense ha hT f y₀ C yd₁ CT yT₁) α) K u₁ := by
    intro v hv
    simpa only [Set.mem_ofPred_eq, reducedObjective_eq_trackingObjective] using hmin₁ hv
  have h2 : IsMinOn (trackingObjective (controlToObsOp ι a hι_dense ha hT B C CT)
      (targetShift ι a hι_dense ha hT f y₀ C yd₂ CT yT₂) α) K u₂ := by
    intro v hv
    simpa only [Set.mem_ofPred_eq, reducedObjective_eq_trackingObjective] using hmin₂ hv
  have hb := tracking_minimizer_perturbation
    (controlToObsOp ι a hι_dense ha hT B C CT)
    (targetShift ι a hι_dense ha hT f y₀ C yd₁ CT yT₁) α
    (controlToObsOp ι a hι_dense ha hT B C CT)
    (targetShift ι a hι_dense ha hT f y₀ C yd₂ CT yT₂)
    hK hα hu₁ hu₂ h1 h2
  have hgrad : trackingGradient (controlToObsOp ι a hι_dense ha hT B C CT)
        (targetShift ι a hι_dense ha hT f y₀ C yd₁ CT yT₁) α u₂ -
      trackingGradient (controlToObsOp ι a hι_dense ha hT B C CT)
        (targetShift ι a hι_dense ha hT f y₀ C yd₂ CT yT₂) α u₂ =
      -((controlToObsOp ι a hι_dense ha hT B C CT).adjoint
        (WithLp.toLp 2 (yd₁ - yd₂, yT₁ - yT₂))) := by
    simp only [trackingGradient, targetShift]
    rw [add_sub_add_right_eq_sub, ← map_sub]
    have hs : (controlToObsOp ι a hι_dense ha hT B C CT u₂ -
          WithLp.toLp 2 (yd₁ - C (freeStateL2 ι a hι_dense ha f y₀ hT),
            yT₁ - CT (freeState ι a hι_dense ha f y₀ T))) -
        (controlToObsOp ι a hι_dense ha hT B C CT u₂ -
          WithLp.toLp 2 (yd₂ - C (freeStateL2 ι a hι_dense ha f y₀ hT),
            yT₂ - CT (freeState ι a hι_dense ha f y₀ T))) =
        -(WithLp.toLp 2 (yd₁ - yd₂, yT₁ - yT₂)) := by
      rw [sub_sub_sub_cancel_left]
      rw [← WithLp.toLp_sub, ← WithLp.toLp_neg, Prod.mk_sub_mk, Prod.neg_mk]
      congr 1
      ext <;> simp
    rw [hs, map_neg]
  rwa [hgrad, norm_neg] at hb

end OptimalControl

end Parabolic

end OptimizationDynamics.OptimalControl
