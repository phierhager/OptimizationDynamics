/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Ring.Units
public import OptimizationDynamics.OptimalControl.SemilinearTorusCubic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance

/-! # Second derivative, Neumann invertibility, adjoint, and reduced gradient on `𝕋^d` (`d ≤ 3`)

Completes `depth_audit.md` Rank #14 by building on `SemilinearTorusCubic` and `SemilinearTorusSSC`:

1. **Exact 2nd Fréchet derivative of `y ↦ y³ : H²(𝕋^d) → L²(𝕋^d)` (`hasFDerivAt_torusCubeFDeriv`)**:
   proves `HasFDerivAt (torusCubeFDeriv d hd) (torusCubeFDeriv2 d hd y) y` unconditionally for
   all `d ≤ 3` via the exact operator-norm remainder bound `≤ 3 C_{H²→L¹}³ ‖h‖²`!
2. **Unconditional Neumann-series invertibility (`torus_cubic_linearized_isom`)**:
   for any `c₀ > 0`, `d ≤ 3`, and `y ∈ H²(𝕋^d)` satisfying
   `3 * ‖torusH2ToL1 d hd‖³ * ‖y‖² < min c₀ 1`, constructs the bounded linear isomorphism
   `L_y : H²(𝕋^d) ≃L[ℝ] L²(𝕋^d)` with `L_y h = (-Δ + c₀) h + 3 y² h` unconditionally via
   `Units.oneSub` around `torus_h2_elliptic_isom`!
3. **Exact adjoint state and reduced gradient (`torus_cubic_reduced_gradient`)**:
   for the tracking objective `J(u) = ½ ‖ι (S u) - y_d‖² + (α / 2) ‖u‖²` on `L²(𝕋^d)`, defines
   the unique adjoint state `p = (ι ∘ L_{y₀}⁻¹)† (ι y₀ - y_d)` and proves unconditionally
   `HasFDerivAt J (innerSL ℝ (p + α • u₀)) u₀`!
4. **Unconditional PDE + adjoint + reduced gradient (`torus_cubic_state_hasFDerivAt_uncond`,
   `torus_cubic_reduced_gradient_uncond`)**: eliminates all assumed `S`, `L_isom`, `hpde`, and
   `hS_lip` hypotheses by composing `torus_cubic_control_to_state_exists_unique` with
   `torus_cubic_linearized_isom`, proving existence and uniqueness of both the state `S u` and
   the weak adjoint state `p`.
5. **End-to-end 2D/3D combination (`torus_cubic_linearized_isom_2d`, `..._3d`,
   `torus_cubic_reduced_gradient_uncond_2d`, `..._3d`)**: direct instantiations on `𝕋²` and `𝕋³`.

## References

* [evans2010]
* [brezis2011]
* [troltzsch2010]
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusSSC
open OptimizationDynamics.OptimalControl.SemilinearTorusCubic

namespace OptimizationDynamics.OptimalControl.SemilinearTorusAdjoint

section SecondDerivative

/-- Operator-norm bound on the first derivative `DN(y)(h) = 3 y² h`:
`‖torusCubeFDeriv d hd y‖ ≤ 3 * ‖torusH2ToL1 d hd‖³ * ‖y‖²`. -/
lemma torusCubeFDeriv_opNorm_le (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) :
    ‖torusCubeFDeriv d hd y‖ ≤ 3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hL := torusL1ToL2_norm_le d
  have h1 : ‖torusCubeFDeriv d hd y h‖ =
      3 * ‖torusL1ToL2 d (torusConvL1 d (torusConvL1 d (torusH2ToL1 d hd y) (torusH2ToL1 d hd y))
        (torusH2ToL1 d hd h))‖ := by
    change ‖(3 : ℝ) • torusL1ToL2 d _‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; rfl
  rw [h1]
  have hy := (torusH2ToL1 d hd).le_opNorm y
  have hh := (torusH2ToL1 d hd).le_opNorm h
  have hstep : ‖torusL1ToL2 d (torusConvL1 d (torusConvL1 d (torusH2ToL1 d hd y)
        (torusH2ToL1 d hd y)) (torusH2ToL1 d hd h))‖ ≤
      (‖torusH2ToL1 d hd y‖ * ‖torusH2ToL1 d hd y‖) * ‖torusH2ToL1 d hd h‖ := by
    calc _ ≤ ‖torusL1ToL2 d‖ * ‖torusConvL1 d (torusConvL1 d (torusH2ToL1 d hd y)
              (torusH2ToL1 d hd y)) (torusH2ToL1 d hd h)‖ := (torusL1ToL2 d).le_opNorm _
      _ ≤ 1 * (‖torusConvL1 d (torusH2ToL1 d hd y) (torusH2ToL1 d hd y)‖ *
              ‖torusH2ToL1 d hd h‖) :=
          mul_le_mul hL (torusConvL1_norm_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (‖torusH2ToL1 d hd y‖ * ‖torusH2ToL1 d hd y‖) * ‖torusH2ToL1 d hd h‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (torusConvL1_norm_le _ _) (norm_nonneg _)
  have hy2 : ‖torusH2ToL1 d hd y‖ * ‖torusH2ToL1 d hd y‖ ≤
      (‖torusH2ToL1 d hd‖ * ‖y‖) * (‖torusH2ToL1 d hd‖ * ‖y‖) :=
    mul_le_mul hy hy (norm_nonneg _) (by positivity)
  have hfin : (‖torusH2ToL1 d hd y‖ * ‖torusH2ToL1 d hd y‖) * ‖torusH2ToL1 d hd h‖ ≤
      ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 2 * ‖h‖ := by
    calc _ ≤ ((‖torusH2ToL1 d hd‖ * ‖y‖) * (‖torusH2ToL1 d hd‖ * ‖y‖)) *
              (‖torusH2ToL1 d hd‖ * ‖h‖) :=
          mul_le_mul hy2 hh (norm_nonneg _) (by positivity)
      _ = ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 2 * ‖h‖ := by ring
  linarith [mul_le_mul_of_nonneg_left (hstep.trans hfin) (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Exact 2nd Fréchet derivative of `y ↦ y³` from `H²(𝕋^d)` to `L²(𝕋^d)` (`d ≤ 3`)**:
`HasFDerivAt (torusCubeFDeriv d hd) (torusCubeFDeriv2 d hd y) y` with exact operator-norm
remainder `≤ 3 * ‖torusH2ToL1 d hd‖³ * ‖h‖²`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
theorem hasFDerivAt_torusCubeFDeriv (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) :
    HasFDerivAt (torusCubeFDeriv d hd) (torusCubeFDeriv2 d hd y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set C : ℝ := ‖torusH2ToL1 d hd‖
  have hC : 0 ≤ C := norm_nonneg _
  have hL := torusL1ToL2_norm_le d
  have hrem_bd : ∀ h : TorusHs d 2,
      ‖torusCubeFDeriv d hd (y + h) - torusCubeFDeriv d hd y - torusCubeFDeriv2 d hd y h‖ ≤
        3 * C ^ 3 * ‖h‖ ^ 2 := fun h ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    set a := torusH2ToL1 d hd y
    set b := torusH2ToL1 d hd h
    set c := torusH2ToL1 d hd k
    have hsq_eq : torusConvL1 d (a + b) (a + b) - torusConvL1 d a a -
        (2 : ℝ) • torusConvL1 d a b = torusConvL1 d b b := by
      have c1 := torusConvL1_comm b a
      simp only [map_add, add_apply, c1]
      module
    have happ_eq : (torusCubeFDeriv d hd (y + h) - torusCubeFDeriv d hd y -
        torusCubeFDeriv2 d hd y h) k =
        (3 : ℝ) • torusL1ToL2 d (torusConvL1 d (torusConvL1 d b b) c) := by
      have ha_add : torusH2ToL1 d hd (y + h) = a + b := map_add _ _ _
      have hcomm : torusConvL1 d a (torusConvL1 d b c) = torusConvL1 d (torusConvL1 d a b) c :=
        (torusConvL1_assoc a b c).symm
      change (3 : ℝ) • torusL1ToL2 d (torusConvL1 d
            (torusConvL1 d (torusH2ToL1 d hd (y + h)) (torusH2ToL1 d hd (y + h))) c) -
          (3 : ℝ) • torusL1ToL2 d (torusConvL1 d (torusConvL1 d a a) c) -
          (6 : ℝ) • torusL1ToL2 d (torusConvL1 d a (torusConvL1 d b c)) = _
      rw [ha_add, hcomm]
      have h6 : (6 : ℝ) • torusL1ToL2 d (torusConvL1 d (torusConvL1 d a b) c) =
          (3 : ℝ) • torusL1ToL2 d (torusConvL1 d ((2 : ℝ) • torusConvL1 d a b) c) := by
        rw [map_smul, smul_apply, map_smul, smul_smul]; norm_num
      rw [h6, ← smul_sub, ← smul_sub, ← map_sub, ← map_sub, ← sub_apply, ← sub_apply,
        ← map_sub, ← map_sub, hsq_eq]
    rw [happ_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have hb := (torusH2ToL1 d hd).le_opNorm h
    have hc := (torusH2ToL1 d hd).le_opNorm k
    have hstep : ‖torusL1ToL2 d (torusConvL1 d (torusConvL1 d b b) c)‖ ≤
        (‖b‖ * ‖b‖) * ‖c‖ := by
      calc _ ≤ ‖torusL1ToL2 d‖ * ‖torusConvL1 d (torusConvL1 d b b) c‖ :=
            (torusL1ToL2 d).le_opNorm _
        _ ≤ 1 * (‖torusConvL1 d b b‖ * ‖c‖) :=
            mul_le_mul hL (torusConvL1_norm_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ (‖b‖ * ‖b‖) * ‖c‖ := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (torusConvL1_norm_le b b) (norm_nonneg _)
    have hb2 : ‖b‖ * ‖b‖ ≤ (C * ‖h‖) * (C * ‖h‖) :=
      mul_le_mul hb hb (norm_nonneg _) (by positivity)
    have hfin : (‖b‖ * ‖b‖) * ‖c‖ ≤ C ^ 3 * ‖h‖ ^ 2 * ‖k‖ := by
      calc _ ≤ ((C * ‖h‖) * (C * ‖h‖)) * (C * ‖k‖) :=
            mul_le_mul hb2 hc (norm_nonneg _) (by positivity)
        _ = C ^ 3 * ‖h‖ ^ 2 * ‖k‖ := by ring
    linarith [mul_le_mul_of_nonneg_left (hstep.trans hfin) (by norm_num : (0 : ℝ) ≤ 3)]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := 3 * C ^ 3
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : TorusHs d 2) (div_pos hε (by linarith : 0 < M + 1))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hM_le : M * ‖h‖ ≤ ε := by
    have := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hh
    nlinarith [norm_nonneg h]
  calc ‖torusCubeFDeriv d hd (y + h) - torusCubeFDeriv d hd y - torusCubeFDeriv2 d hd y h‖
      ≤ M * ‖h‖ ^ 2 := hrem_bd h
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg h)

end SecondDerivative

section NeumannInvertibilityAndAdjoint

/-- **Unconditional Neumann-series invertibility of `L_y = (-Δ + c₀) + 3 y²`** on `𝕋^d` (`d ≤ 3`):
whenever `3 * ‖torusH2ToL1 d hd‖³ * ‖y‖² < min c₀ 1`, there exists a bounded linear isomorphism
`L_isom : H²(𝕋^d) ≃L[ℝ] L²(𝕋^d)` matching
`torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd y`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 6" (relation := adapted)]
theorem torus_cubic_linearized_isom (d : ℕ) (hd : d ≤ 3) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (y : TorusHs d 2)
    (hsmall : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 2 < min c₀ 1) :
    ∃ L_isom : TorusHs d 2 ≃L[ℝ] TorusHs d 0,
      (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) =
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd y := by
  obtain ⟨e, he_eq, he_inv⟩ := torus_h2_elliptic_isom d hc₀
  let T : TorusHs d 2 →L[ℝ] TorusHs d 2 :=
    -((e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).comp (torusCubeFDeriv d hd y))
  have hm_pos : 0 < min c₀ 1 := lt_min hc₀ zero_lt_one
  have hT_lt : ‖T‖ < 1 := by
    have hcomp : ‖T‖ ≤ ‖(e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)‖ * ‖torusCubeFDeriv d hd y‖ := by
      dsimp only [T]; rw [norm_neg]; exact ContinuousLinearMap.opNorm_comp_le _ _
    have hdn : ‖torusCubeFDeriv d hd y‖ ≤ 3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 2 :=
      torusCubeFDeriv_opNorm_le d hd y
    have hmul : ‖T‖ ≤ (min c₀ 1)⁻¹ * (3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 2) :=
      hcomp.trans (mul_le_mul he_inv hdn (norm_nonneg _) (inv_nonneg.mpr hm_pos.le))
    have hlt1 : (min c₀ 1)⁻¹ * (3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 2) < 1 := by
      calc _ < (min c₀ 1)⁻¹ * min c₀ 1 :=
            mul_lt_mul_of_pos_left hsmall (inv_pos.mpr hm_pos)
        _ = 1 := inv_mul_cancel₀ hm_pos.ne'
    exact lt_of_le_of_lt hmul hlt1
  let u : (TorusHs d 2 →L[ℝ] TorusHs d 2)ˣ := Units.oneSub T hT_lt
  let uEquiv : TorusHs d 2 ≃L[ℝ] TorusHs d 2 :=
    { toLinearMap := (u : TorusHs d 2 →L[ℝ] TorusHs d 2).toLinearMap
      invFun := (↑u⁻¹ : TorusHs d 2 →L[ℝ] TorusHs d 2)
      left_inv := fun x ↦ by
        change ((↑u⁻¹ * ↑u : TorusHs d 2 →L[ℝ] TorusHs d 2)) x = x
        rw [Units.inv_mul]; rfl
      right_inv := fun x ↦ by
        change ((↑u * ↑u⁻¹ : TorusHs d 2 →L[ℝ] TorusHs d 2)) x = x
        rw [Units.mul_inv]; rfl
      continuous_toFun := (u : TorusHs d 2 →L[ℝ] TorusHs d 2).continuous
      continuous_invFun := (↑u⁻¹ : TorusHs d 2 →L[ℝ] TorusHs d 2).continuous }
  refine ⟨uEquiv.trans e, ContinuousLinearMap.ext fun h ↦ ?_⟩
  change e ((1 - T) h) =
    torusEllipticOp d (fun _ ↦ 1) c₀ 0 h + torusCubeFDeriv d hd y h
  dsimp only [T]
  simp only [sub_neg_eq_add, add_apply, one_apply_eq_self, map_add,
    ContinuousLinearMap.comp_apply]
  rw [show e h = (e : TorusHs d 2 →L[ℝ] TorusHs d 0) h from rfl, he_eq]
  exact congrArg _ (e.apply_symm_apply _)

/-- Local-neighborhood version of `torus_cubic_reduced_gradient` requiring `hpde` only on a
neighborhood of `u₀`. -/
theorem torus_cubic_reduced_gradient_nhds (d : ℕ) (hd : d ≤ 3) {c₀ α : ℝ}
    {S : TorusHs d 0 → TorusHs d 2} {u₀ y_d : TorusHs d 0}
    (L_isom : TorusHs d 2 ≃L[ℝ] TorusHs d 0)
    (hL_eq : (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) =
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd (S u₀))
    (hpde : ∀ᶠ u in 𝓝 u₀,
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u)
    {K_S : ℝ} (hKS : 0 ≤ K_S)
    (hS_lip : ∀ᶠ u in 𝓝 u₀, ‖S u - S u₀‖ ≤ K_S * ‖u - u₀‖) :
    let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
    let p : TorusHs d 0 :=
      (ι.comp (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)).adjoint (ι (S u₀) - y_d)
    let J : TorusHs d 0 → ℝ := fun u ↦
      (1 / 2 : ℝ) * ‖ι (S u) - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2
    HasFDerivAt J (innerSL ℝ (p + α • u₀)) u₀ := by
  intro ι p J
  have hS_d := torus_cubic_state_hasFDerivAt_nhds d hd L_isom hL_eq hpde hKS hS_lip
  have hιS_d : HasFDerivAt (fun u ↦ ι (S u) - y_d)
      (ι.comp (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)) u₀ :=
    (ι.hasFDerivAt.comp u₀ hS_d).sub_const y_d
  have hsq_y : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖ι (S u) - y_d‖ ^ 2)
      ((innerSL ℝ (ι (S u₀) - y_d)).comp
        (ι.comp (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2))) u₀ := by
    have h1 := hιS_d.inner ℝ hιS_d
    have h2 := h1.const_mul (1 / 2 : ℝ)
    have hfeq : (fun u ↦ (1 / 2 : ℝ) * ⟪ι (S u) - y_d, ι (S u) - y_d⟫_ℝ) =
        fun u ↦ (1 / 2 : ℝ) * ‖ι (S u) - y_d‖ ^ 2 := by
      ext u; rw [real_inner_self_eq_norm_sq]
    rw [hfeq] at h2
    refine h2.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm (ι (S u₀) - y_d) _]
    ring
  have hsq_u : HasFDerivAt (fun u : TorusHs d 0 ↦ (α / 2) * ‖u‖ ^ 2)
      (innerSL ℝ (α • u₀)) u₀ := by
    have h1 := (hasFDerivAt_id u₀).inner ℝ (hasFDerivAt_id u₀)
    have h2 := h1.const_mul (α / 2)
    have hfeq : (fun u : TorusHs d 0 ↦ (α / 2) * ⟪id u, id u⟫_ℝ) =
        fun u ↦ (α / 2) * ‖u‖ ^ 2 := by
      ext u; simp only [id_eq, real_inner_self_eq_norm_sq]
    rw [hfeq] at h2
    refine h2.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      id_eq, real_inner_smul_left, smul_eq_mul]
    rw [real_inner_comm u₀ h]
    ring
  refine (hsq_y.add hsq_u).congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_left]
  congr 1
  dsimp only [p]
  exact (ContinuousLinearMap.adjoint_inner_left
    (ι.comp (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)) h (ι (S u₀) - y_d)).symm

/-- **Exact adjoint state and reduced gradient for `(-Δ + c₀) y + y³ = u` tracking control on
`𝕋^d` (`d ≤ 3`)**:
for `J(u) = ½ ‖ι (S u) - y_d‖² + (α / 2) ‖u‖²` with `ι = torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)`,
the unique adjoint state `p := (ι ∘ L_isom⁻¹)† (ι (S u₀) - y_d) ∈ L²(𝕋^d)` satisfies
`HasFDerivAt J (innerSL ℝ (p + α • u₀)) u₀`!
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
theorem torus_cubic_reduced_gradient (d : ℕ) (hd : d ≤ 3) {c₀ α : ℝ}
    {S : TorusHs d 0 → TorusHs d 2} {u₀ y_d : TorusHs d 0}
    (L_isom : TorusHs d 2 ≃L[ℝ] TorusHs d 0)
    (hL_eq : (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) =
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd (S u₀))
    (hpde : ∀ u : TorusHs d 0,
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u)
    {K_S : ℝ} (hKS : 0 ≤ K_S)
    (hS_lip : ∀ᶠ u in 𝓝 u₀, ‖S u - S u₀‖ ≤ K_S * ‖u - u₀‖) :
    let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
    let p : TorusHs d 0 :=
      (ι.comp (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)).adjoint (ι (S u₀) - y_d)
    let J : TorusHs d 0 → ℝ := fun u ↦
      (1 / 2 : ℝ) * ‖ι (S u) - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2
    HasFDerivAt J (innerSL ℝ (p + α • u₀)) u₀ :=
  torus_cubic_reduced_gradient_nhds d hd L_isom hL_eq (Eventually.of_forall hpde) hKS hS_lip

/-- **Unconditional control-to-state existence, uniqueness, and Fréchet differentiability for
`(-Δ + c₀) y + y³ = u` on `𝕋^d` (`d ≤ 3`)**: zero assumed `S`, `L_isom`, `hpde`, or `hS_lip`!
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
theorem torus_cubic_state_hasFDerivAt_uncond (d : ℕ) (hd : d ≤ 3) {c₀ R : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 < R)
    (hsmall : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * R ^ 2 ≤ min c₀ 1 / 2) :
    let m := min c₀ 1
    let U := Metric.closedBall (0 : TorusHs d 0) (m * R / 2)
    ∃ S : TorusHs d 0 → TorusHs d 2,
      (∀ u ∈ U, ‖S u‖ ≤ R ∧
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u) ∧
      (∀ u ∈ U, ∀ y : TorusHs d 2, ‖y‖ ≤ R →
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 y + torusCube d hd y = u → y = S u) ∧
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖S u₁ - S u₂‖ ≤ (2 / m) * ‖u₁ - u₂‖) ∧
      (∀ u₀ ∈ Metric.ball (0 : TorusHs d 0) (m * R / 2),
        ∃ L_isom : TorusHs d 2 ≃L[ℝ] TorusHs d 0,
          (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) =
            torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd (S u₀) ∧
          HasFDerivAt S (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2) u₀) := by
  intro m U
  have hm_pos : 0 < m := lt_min hc₀ zero_lt_one
  obtain ⟨S, hS_sol, hS_uniq, hS_lip⟩ :=
    torus_cubic_control_to_state_exists_unique d hd hc₀ hR hsmall
  refine ⟨S, hS_sol, hS_uniq, hS_lip, fun u₀ hu₀ ↦ ?_⟩
  have hu₀U : u₀ ∈ U := Metric.ball_subset_closedBall hu₀
  have hsmall_u₀ : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖S u₀‖ ^ 2 < m := by
    have hy : ‖S u₀‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hS_sol u₀ hu₀U).1 2
    have hle : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖S u₀‖ ^ 2 ≤ m / 2 :=
      (mul_le_mul_of_nonneg_left hy (by positivity)).trans hsmall
    linarith
  obtain ⟨L_isom, hL_eq⟩ := torus_cubic_linearized_isom d hd hc₀ (S u₀) hsmall_u₀
  have hmem_nhds : U ∈ 𝓝 u₀ :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu₀) Metric.ball_subset_closedBall
  have hpde_ev : ∀ᶠ u in 𝓝 u₀,
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u := by
    filter_upwards [hmem_nhds] with u hu
    exact (hS_sol u hu).2
  have hlip_ev : ∀ᶠ u in 𝓝 u₀, ‖S u - S u₀‖ ≤ (2 / m) * ‖u - u₀‖ := by
    filter_upwards [hmem_nhds] with u hu
    exact hS_lip u hu u₀ hu₀U
  exact ⟨L_isom, hL_eq,
    torus_cubic_state_hasFDerivAt_nhds d hd L_isom hL_eq hpde_ev (by positivity) hlip_ev⟩

/-- **Unconditional existence & uniqueness of state, weak adjoint state, and reduced gradient
for cubic elliptic tracking control `(-Δ + c₀) y + y³ = u` on `𝕋^d` (`d ≤ 3`)**:
zero assumed `S`, `L_isom`, `hpde`, or `hS_lip`!
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
theorem torus_cubic_reduced_gradient_uncond (d : ℕ) (hd : d ≤ 3) {c₀ R α : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 < R)
    (hsmall : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * R ^ 2 ≤ min c₀ 1 / 2)
    (y_d : TorusHs d 0) :
    let m := min c₀ 1
    let U := Metric.closedBall (0 : TorusHs d 0) (m * R / 2)
    let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
    ∃ S : TorusHs d 0 → TorusHs d 2,
      (∀ u ∈ U, ‖S u‖ ≤ R ∧
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u) ∧
      (∀ u ∈ U, ∀ y : TorusHs d 2, ‖y‖ ≤ R →
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 y + torusCube d hd y = u → y = S u) ∧
      (∀ u₀ ∈ Metric.ball (0 : TorusHs d 0) (m * R / 2),
        ∃ L_isom : TorusHs d 2 ≃L[ℝ] TorusHs d 0,
          (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) =
            torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd (S u₀) ∧
          ∃! p : TorusHs d 0,
            (∀ h : TorusHs d 2, ⟪p, L_isom h⟫_ℝ = ⟪ι (S u₀) - y_d, ι h⟫_ℝ) ∧
            HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖ι (S u) - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
              (innerSL ℝ (p + α • u₀)) u₀) := by
  intro m U ι
  have hm_pos : 0 < m := lt_min hc₀ zero_lt_one
  obtain ⟨S, hS_sol, hS_uniq, hS_lip⟩ :=
    torus_cubic_control_to_state_exists_unique d hd hc₀ hR hsmall
  refine ⟨S, hS_sol, hS_uniq, fun u₀ hu₀ ↦ ?_⟩
  have hu₀U : u₀ ∈ U := Metric.ball_subset_closedBall hu₀
  have hsmall_u₀ : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖S u₀‖ ^ 2 < m := by
    have hy : ‖S u₀‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hS_sol u₀ hu₀U).1 2
    have hle : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * ‖S u₀‖ ^ 2 ≤ m / 2 :=
      (mul_le_mul_of_nonneg_left hy (by positivity)).trans hsmall
    linarith
  obtain ⟨L_isom, hL_eq⟩ := torus_cubic_linearized_isom d hd hc₀ (S u₀) hsmall_u₀
  have hmem_nhds : U ∈ 𝓝 u₀ :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu₀) Metric.ball_subset_closedBall
  have hpde_ev : ∀ᶠ u in 𝓝 u₀,
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u := by
    filter_upwards [hmem_nhds] with u hu
    exact (hS_sol u hu).2
  have hlip_ev : ∀ᶠ u in 𝓝 u₀, ‖S u - S u₀‖ ≤ (2 / m) * ‖u - u₀‖ := by
    filter_upwards [hmem_nhds] with u hu
    exact hS_lip u hu u₀ hu₀U
  let p : TorusHs d 0 :=
    (ι.comp (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)).adjoint (ι (S u₀) - y_d)
  have hgrad :=
    torus_cubic_reduced_gradient_nhds d hd (α := α) (y_d := y_d)
      L_isom hL_eq hpde_ev (by positivity) hlip_ev
  have hadj_eq : ∀ h : TorusHs d 2, ⟪p, L_isom h⟫_ℝ = ⟪ι (S u₀) - y_d, ι h⟫_ℝ := fun h ↦ by
    dsimp only [p]
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply]
    have hcancel : (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2) (L_isom h) = h :=
      L_isom.symm_apply_apply h
    rw [hcancel]
  refine ⟨L_isom, hL_eq, p, ⟨hadj_eq, hgrad⟩, fun p' ⟨hp'_eq, _⟩ ↦ ?_⟩
  have hdiff_zero : ∀ v : TorusHs d 0, ⟪p' - p, v⟫_ℝ = 0 := fun v ↦ by
    have h1 := hp'_eq (L_isom.symm v)
    have h2 := hadj_eq (L_isom.symm v)
    rw [L_isom.apply_symm_apply] at h1 h2
    rw [inner_sub_left, h1, h2, sub_self]
  have hself := hdiff_zero (p' - p)
  rw [real_inner_self_eq_norm_sq] at hself
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p' - p)]))

/-- Concrete `d = 2` Neumann-series invertibility of `(-Δ + c₀) + 3 y²` on `𝕋²`. -/
theorem torus_cubic_linearized_isom_2d {c₀ : ℝ} (hc₀ : 0 < c₀) (y : TorusHs 2 2)
    (hsmall : 3 * ‖torusH2ToL1 2 (by norm_num)‖ ^ 3 * ‖y‖ ^ 2 < min c₀ 1) :
    ∃ L_isom : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0,
      (L_isom : TorusHs 2 2 →L[ℝ] TorusHs 2 0) =
        torusEllipticOp 2 (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv 2 (by norm_num) y :=
  torus_cubic_linearized_isom 2 (by norm_num) hc₀ y hsmall

/-- Concrete `d = 3` Neumann-series invertibility of `(-Δ + c₀) + 3 y²` on `𝕋³`. -/
theorem torus_cubic_linearized_isom_3d {c₀ : ℝ} (hc₀ : 0 < c₀) (y : TorusHs 3 2)
    (hsmall : 3 * ‖torusH2ToL1 3 (by norm_num)‖ ^ 3 * ‖y‖ ^ 2 < min c₀ 1) :
    ∃ L_isom : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
      (L_isom : TorusHs 3 2 →L[ℝ] TorusHs 3 0) =
        torusEllipticOp 3 (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv 3 (by norm_num) y :=
  torus_cubic_linearized_isom 3 (by norm_num) hc₀ y hsmall

/-- Concrete `d = 2` unconditional cubic state + adjoint + reduced gradient on `𝕋²`. -/
theorem torus_cubic_reduced_gradient_uncond_2d {c₀ R α : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 < R)
    (hsmall : 3 * ‖torusH2ToL1 2 (by norm_num)‖ ^ 3 * R ^ 2 ≤ min c₀ 1 / 2)
    (y_d : TorusHs 2 0) :
    let m := min c₀ 1
    let U := Metric.closedBall (0 : TorusHs 2 0) (m * R / 2)
    let ι : TorusHs 2 2 →L[ℝ] TorusHs 2 0 := torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 2)
    ∃ S : TorusHs 2 0 → TorusHs 2 2,
      (∀ u ∈ U, ‖S u‖ ≤ R ∧
        torusEllipticOp 2 (fun _ ↦ 1) c₀ 0 (S u) + torusCube 2 (by norm_num) (S u) = u) ∧
      (∀ u ∈ U, ∀ y : TorusHs 2 2, ‖y‖ ≤ R →
        torusEllipticOp 2 (fun _ ↦ 1) c₀ 0 y + torusCube 2 (by norm_num) y = u → y = S u) ∧
      (∀ u₀ ∈ Metric.ball (0 : TorusHs 2 0) (m * R / 2),
        ∃ L_isom : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0,
          (L_isom : TorusHs 2 2 →L[ℝ] TorusHs 2 0) =
            torusEllipticOp 2 (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv 2 (by norm_num) (S u₀) ∧
          ∃! p : TorusHs 2 0,
            (∀ h : TorusHs 2 2, ⟪p, L_isom h⟫_ℝ = ⟪ι (S u₀) - y_d, ι h⟫_ℝ) ∧
            HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖ι (S u) - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
              (innerSL ℝ (p + α • u₀)) u₀) :=
  torus_cubic_reduced_gradient_uncond 2 (by norm_num) (α := α) hc₀ hR hsmall y_d

/-- Concrete `d = 3` unconditional cubic state + adjoint + reduced gradient on `𝕋³`. -/
theorem torus_cubic_reduced_gradient_uncond_3d {c₀ R α : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 < R)
    (hsmall : 3 * ‖torusH2ToL1 3 (by norm_num)‖ ^ 3 * R ^ 2 ≤ min c₀ 1 / 2)
    (y_d : TorusHs 3 0) :
    let m := min c₀ 1
    let U := Metric.closedBall (0 : TorusHs 3 0) (m * R / 2)
    let ι : TorusHs 3 2 →L[ℝ] TorusHs 3 0 := torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2)
    ∃ S : TorusHs 3 0 → TorusHs 3 2,
      (∀ u ∈ U, ‖S u‖ ≤ R ∧
        torusEllipticOp 3 (fun _ ↦ 1) c₀ 0 (S u) + torusCube 3 (by norm_num) (S u) = u) ∧
      (∀ u ∈ U, ∀ y : TorusHs 3 2, ‖y‖ ≤ R →
        torusEllipticOp 3 (fun _ ↦ 1) c₀ 0 y + torusCube 3 (by norm_num) y = u → y = S u) ∧
      (∀ u₀ ∈ Metric.ball (0 : TorusHs 3 0) (m * R / 2),
        ∃ L_isom : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
          (L_isom : TorusHs 3 2 →L[ℝ] TorusHs 3 0) =
            torusEllipticOp 3 (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv 3 (by norm_num) (S u₀) ∧
          ∃! p : TorusHs 3 0,
            (∀ h : TorusHs 3 2, ⟪p, L_isom h⟫_ℝ = ⟪ι (S u₀) - y_d, ι h⟫_ℝ) ∧
            HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖ι (S u) - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
              (innerSL ℝ (p + α • u₀)) u₀) :=
  torus_cubic_reduced_gradient_uncond 3 (by norm_num) (α := α) hc₀ hR hsmall y_d

end NeumannInvertibilityAndAdjoint

end OptimizationDynamics.OptimalControl.SemilinearTorusAdjoint
