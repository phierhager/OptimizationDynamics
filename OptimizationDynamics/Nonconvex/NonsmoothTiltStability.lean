/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Nonconvex.ProxRegularityAndTilt

/-!
# Nonsmooth Tilt Stability and Second-Order Subdifferentials (Beyond C²)

Extends `ProxRegularityAndTilt.lean` and `TiltSecondOrder.lean` beyond `C²` functions on arbitrary
real Hilbert spaces `H`, following Poliquin–Rockafellar (1998), Mordukhovich–Nghia (2015), and
Drusvyatskiy–Lewis (2013):

1. **Exact graphical shear identity for `secondOrderSubdiff` (NO smoothness required!)**:
   - `frechetSecondOrderSubdiff_add_quad_half` & `secondOrderSubdiff_add_quad_half`:
     for ANY `f : H → EReal` and ANY `ρ : ℝ`:
     `z* ∈ ∂²(f + (ρ / 2) ‖·‖²)(x₀, v₀ + ρ • x₀)(w) ↔ z* - ρ • innerSL ℝ w ∈ ∂²f(x₀, v₀)(w)`.
2. **Exact coderivative coercivity from local resolvent contractivity (NO `C²`!)**:
   - `frechetCoderivative_coercive_of_resolvent_lip`: for ANY set-valued map `T : H → Set H`
     whose local resolvent `J_r` satisfies `(J_r y, r⁻¹ (y - J_r y)) ∈ gph T` and
     `‖J_r y - x‖ ≤ (1 + r * c)⁻¹ * ‖y - (x + r • v)‖`, every `z* ∈ D̂*T(x, v)(w)` satisfies
     **`c * ‖w‖ ^ 2 ≤ z* w`**!
   - `limitingCoderivative_coercive_of_resolvent_lip`: passes the exact coercivity bound to the
     **full Mordukhovich limiting coderivative `D*T(x₀, v₀)(w)`**!
3. **Exact Moreau-envelope tilt-stability shift equivalence (`κ ↔ κ + λ`, NO `C²`!)**:
   - `moreau_tiltStable_of_tiltStable`: exact shifted modulus `κ + λ` for `M_λ(v) = M(v) + λ • v`.
4. **Sharp local strong monotonicity from tilt stability (NO `C²`!)**:
   - `tiltStable_implies_strong_mono_loc`: sharp inverse modulus `κ⁻¹` directly from
     `tiltStable_implies_uniformQuadraticGrowth`.

Background references: [mordukhovich2006], Poliquin–Rockafellar (1998), and
Drusvyatskiy–Lewis (2013).
-/

@[expose] public section

open Filter Metric Set Topology OptimizationDynamics.ConvexAnalysis
  OptimizationDynamics.VariationalAnalysis OptimizationDynamics.Nonconvex
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex.NonsmoothTiltStability

section GraphicalShear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact linear shear automorphism `S_ρ(x, v) = (x, v + ρ • x)` on `H × H`. -/
def shear (ρ : ℝ) : (H × H) ≃L[ℝ] (H × H) where
  toFun p := (p.1, p.2 + ρ • p.1)
  invFun p := (p.1, p.2 - ρ • p.1)
  map_add' p q := by
    ext
    · rfl
    · dsimp only [Prod.fst_add, Prod.snd_add]; rw [smul_add]; abel
  map_smul' c p := by
    ext
    · rfl
    · dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      rw [smul_add, smul_comm]
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma hasFDerivAt_quad_half' (ρ : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2) (innerSL ℝ (ρ • x)) x := by
  have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / 2)
  have heq : innerSL ℝ (ρ • x) = (ρ / 2) • (2 • innerSL ℝ x) := by
    ext w
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, real_inner_smul_left]
    ring
  rw [heq]; exact hns

lemma subdiffMap_add_quad_half (f : H → EReal) (ρ : ℝ) (x : H) :
    subdiffMap (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) x =
      (fun v ↦ v + ρ • x) '' subdiffMap f x := by
  ext w
  change innerSL ℝ w ∈ limitingSubdiff (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) x ↔ _
  have hadd := mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
    (φ := f) (g := fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2)
    (g' := innerSL ℝ (ρ • x)) (x := x) (ξ := innerSL ℝ w)
    (hasFDerivAt_quad_half' ρ x)
    (Eventually.of_forall fun z ↦ (hasFDerivAt_quad_half' ρ z).differentiableAt)
    (by
      have hfd : fderiv ℝ (fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2) = fun z ↦ innerSL ℝ (ρ • z) :=
        funext fun z ↦ (hasFDerivAt_quad_half' ρ z).fderiv
      rw [hfd]; exact (by fun_prop : Continuous fun z : H ↦ innerSL ℝ (ρ • z)).continuousAt)
  rw [hadd]
  have hsub : innerSL ℝ w - innerSL ℝ (ρ • x) = innerSL ℝ (w - ρ • x) := by
    ext u; simp [innerSL_apply_apply]
  rw [hsub]
  constructor
  · intro hm; exact ⟨w - ρ • x, hm, sub_add_cancel _ _⟩
  · rintro ⟨v, hv, rfl⟩
    have : v + ρ • x - ρ • x = v := add_sub_cancel_right v (ρ • x)
    rw [this]; exact hv

lemma setGraph_subdiffMap_add_quad_half (f : H → EReal) (ρ : ℝ) :
    setGraph (subdiffMap (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))) =
      shear ρ '' setGraph (subdiffMap f) := by
  ext ⟨x, w⟩
  change w ∈ subdiffMap (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) x ↔
    ∃ p : H × H, p.2 ∈ subdiffMap f p.1 ∧ (p.1, p.2 + ρ • p.1) = (x, w)
  rw [subdiffMap_add_quad_half]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨(x, v), hv, rfl⟩
  · rintro ⟨⟨a, v⟩, hv, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- Exact Fréchet normal cone transformation under a continuous linear equivalence `e`. -/
lemma mem_frechetNormalCone_image_cle {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (S : Set E) (x : E) (ξ : StrongDual ℝ F) :
    ξ ∈ frechetNormalCone (e '' S) (e x) ↔
      ξ.comp e.toContinuousLinearMap ∈ frechetNormalCone S x := by
  have he_inv : ∀ y : E, e.symm (e y) = y := e.symm_apply_apply
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨by rcases hx with ⟨y, hy, hyx⟩; exact (e.injective hyx) ▸ hy, fun ε hε ↦ ?_⟩
    set C : ℝ := ‖e.toContinuousLinearMap‖ + 1
    have hC_pos : 0 < C := by positivity
    have hmem := h (ε / C) (by positivity)
    rw [eventually_nhdsWithin_iff] at hmem ⊢
    filter_upwards [e.continuous.continuousAt.eventually hmem] with y hy hys
    have hval := hy ⟨y, hys, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hsub_e : e y - e x = e (y - x) := (map_sub e y x).symm
    have hnorm : ‖e y - e x‖ ≤ C * ‖y - x‖ := by
      rw [hsub_e]
      calc ‖e (y - x)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖y - x‖ :=
            e.toContinuousLinearMap.le_opNorm (y - x)
        _ ≤ C * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc ξ (e (y - x)) = ξ (e y - e x) := by rw [← hsub_e]
      _ ≤ (ε / C) * ‖e y - e x‖ := hval
      _ ≤ (ε / C) * (C * ‖y - x‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ε * ‖y - x‖ := by field_simp [hC_pos.ne']
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx, rfl⟩, fun ε hε ↦ ?_⟩
    set C : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
    have hC_pos : 0 < C := by positivity
    have hmem := h (ε / C) (by positivity)
    rw [eventually_nhdsWithin_iff] at hmem ⊢
    have hcont : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa [he_inv] using e.symm.continuous.continuousAt.tendsto (x := e x)
    filter_upwards [hcont.eventually hmem] with z hz hzs
    rcases hzs with ⟨y, hy, rfl⟩
    have hval := hz (by simpa [he_inv] using hy)
    rw [he_inv] at hval
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hval
    have hsub_e : e y - e x = e (y - x) := (map_sub e y x).symm
    have hnorm : ‖y - x‖ ≤ C * ‖e y - e x‖ := by
      have : y - x = e.symm (e y - e x) := by rw [hsub_e, he_inv]
      rw [this]
      calc ‖e.symm (e y - e x)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e y - e x‖ :=
            e.symm.toContinuousLinearMap.le_opNorm (e y - e x)
        _ ≤ C * ‖e y - e x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc ξ (e y - e x) = ξ (e (y - x)) := by rw [hsub_e]
      _ ≤ (ε / C) * ‖y - x‖ := hval
      _ ≤ (ε / C) * (C * ‖e y - e x‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ε * ‖e y - e x‖ := by field_simp [hC_pos.ne']

/-- Exact limiting normal cone transformation under a continuous linear equivalence `e`. -/
lemma mem_limitingNormalCone_image_cle {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (S : Set E) (x : E) (ξ : StrongDual ℝ F) :
    ξ ∈ limitingNormalCone (e '' S) (e x) ↔
      ξ.comp e.toContinuousLinearMap ∈ limitingNormalCone S x := by
  constructor
  · rintro ⟨u, η, hη, hu_lim, hη_lim⟩
    let pull : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
      (ContinuousLinearMap.compL ℝ E F ℝ).flip e.toContinuousLinearMap
    refine ⟨fun n ↦ e.symm (u n), fun n ↦ (η n).comp e.toContinuousLinearMap, fun n ↦ ?_,
      by
        have ht : Tendsto (fun n ↦ e.symm (u n)) atTop (𝓝 (e.symm (e x))) :=
          e.symm.continuous.continuousAt.tendsto.comp hu_lim
        simpa [e.symm_apply_apply] using ht,
      by exact pull.continuous.continuousAt.tendsto.comp hη_lim⟩
    have h := (mem_frechetNormalCone_image_cle e S (e.symm (u n)) (η n)).mp
    rw [e.apply_symm_apply] at h; exact h (hη n)
  · rintro ⟨u, η, hη, hu_lim, hη_lim⟩
    let push : StrongDual ℝ E →L[ℝ] StrongDual ℝ F :=
      (ContinuousLinearMap.compL ℝ F E ℝ).flip e.symm.toContinuousLinearMap
    refine ⟨fun n ↦ e (u n), fun n ↦ (η n).comp e.symm.toContinuousLinearMap, fun n ↦ ?_,
      e.continuous.continuousAt.tendsto.comp hu_lim,
      by
        have h := push.continuous.continuousAt.tendsto.comp hη_lim
        have heq : push (ξ.comp e.toContinuousLinearMap) = ξ := by
          ext v; simp [push]
        rw [heq] at h; exact h⟩
    rw [mem_frechetNormalCone_image_cle]
    have heq : ((η n).comp e.symm.toContinuousLinearMap).comp e.toContinuousLinearMap = η n := by
      ext v; simp
    rw [heq]; exact hη n

private lemma coprod_comp_shear_sub (ρ : ℝ) (zStar : StrongDual ℝ H) (w : H) :
    (zStar.coprod (-innerSL ℝ w)).comp (shear ρ).toContinuousLinearMap =
      (zStar - ρ • innerSL ℝ w).coprod (-innerSL ℝ w) := by
  apply ContinuousLinearMap.ext
  intro ⟨a, b⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coprod_apply, neg_apply, sub_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  change zStar a + -⟪w, b + ρ • a⟫_ℝ = zStar a - ρ * ⟪w, a⟫_ℝ - ⟪w, b⟫_ℝ
  rw [inner_add_right, real_inner_smul_right]
  ring

/-- **Exact Fréchet second-order subdifferential shift identity (NO smoothness on `f`!)**:
`z* ∈ ∂̂²(f + (ρ / 2) ‖·‖²)(x₀, v₀ + ρ • x₀)(w) ↔ z* - ρ • innerSL ℝ w ∈ ∂̂²f(x₀, v₀)(w)`.
Adapted from [mordukhovich2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite mordukhovich2006 "Section 1.3.5, sum rule for second-order subdifferential"
  (relation := adapted)]
theorem frechetSecondOrderSubdiff_add_quad_half
    (f : H → EReal) (ρ : ℝ) (x₀ v₀ w : H) (zStar : StrongDual ℝ H) :
    zStar ∈ frechetSecondOrderSubdiff
        (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ (v₀ + ρ • x₀) (innerSL ℝ w) ↔
      zStar - ρ • innerSL ℝ w ∈ frechetSecondOrderSubdiff f x₀ v₀ (innerSL ℝ w) := by
  change zStar.coprod (-innerSL ℝ w) ∈
      frechetNormalCone (setGraph (subdiffMap (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))))
        (shear ρ (x₀, v₀)) ↔ _
  rw [setGraph_subdiffMap_add_quad_half, mem_frechetNormalCone_image_cle, coprod_comp_shear_sub]
  rfl

/-- **Exact limiting (Mordukhovich) second-order subdifferential shift identity (NO smoothness!)**:
`z* ∈ ∂²(f + (ρ / 2) ‖·‖²)(x₀, v₀ + ρ • x₀)(w) ↔ z* - ρ • innerSL ℝ w ∈ ∂²f(x₀, v₀)(w)`.
Adapted from [mordukhovich2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite mordukhovich2006 "Section 1.3.5, sum rule for second-order subdifferential"
  (relation := adapted)]
theorem secondOrderSubdiff_add_quad_half
    (f : H → EReal) (ρ : ℝ) (x₀ v₀ w : H) (zStar : StrongDual ℝ H) :
    zStar ∈ secondOrderSubdiff
        (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ (v₀ + ρ • x₀) (innerSL ℝ w) ↔
      zStar - ρ • innerSL ℝ w ∈ secondOrderSubdiff f x₀ v₀ (innerSL ℝ w) := by
  change zStar.coprod (-innerSL ℝ w) ∈
      limitingNormalCone (setGraph (subdiffMap (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))))
        (shear ρ (x₀, v₀)) ↔ _
  rw [setGraph_subdiffMap_add_quad_half, mem_limitingNormalCone_image_cle, coprod_comp_shear_sub]
  rfl

end GraphicalShear

section CoderivativeCoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact Fréchet coderivative coercivity from local resolvent contractivity (NO `C²`!)**:
If `T : H → Set H` admits local resolvents `J_r` around `x + r • v` satisfying
`(J_r y, r⁻¹ (y - J_r y)) ∈ gph T` and `‖J_r y - x‖ ≤ (1 + r * c)⁻¹ * ‖y - (x + r • v)‖`,
then **every** `z* ∈ D̂*T(x, v)(w)` satisfies **`c * ‖w‖ ^ 2 ≤ z* w`**! -/
@[main_result, folklore]
theorem frechetCoderivative_coercive_of_resolvent_lip [CompleteSpace H]
    {T : H → Set H} {x v w : H} {zStar : StrongDual ℝ H} {c : ℝ}
    (hc : 0 ≤ c)
    (hz : zStar ∈ frechetCoderivative T x v (innerSL ℝ w))
    (hres : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ δ > 0, ∃ J : H → H,
      J (x + r • v) = x ∧
      (∀ y ∈ ball (x + r • v) δ, r⁻¹ • (y - J y) ∈ T (J y)) ∧
      (∀ y ∈ ball (x + r • v) δ, ‖J y - x‖ ≤ (1 + r * c)⁻¹ * ‖y - (x + r • v)‖)) :
    c * ‖w‖ ^ 2 ≤ zStar w := by
  by_cases hw : w = 0
  · subst hw; simp
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let z : H := (InnerProductSpace.toDual ℝ H).symm zStar
  have hz_apply : ∀ u : H, zStar u = ⟪z, u⟫_ℝ := fun u ↦ by
    simp [z, InnerProductSpace.toDual_symm_apply]
  have hz_norm : ‖zStar‖ = ‖z‖ := by simp [z]
  have hnorm_ineq : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 + r * c) ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + 2 * r * zStar w + r ^ 2 * ‖zStar‖ ^ 2 := by
    filter_upwards [hres, Ioo_mem_nhdsGT one_pos] with r ⟨δ, hδ, J, _, hJT, hJlip⟩ ⟨hr_pos, hr_lt1⟩
    have hden_pos : 0 < 1 + r * c := by positivity
    have hdual : (1 + r * c) * ‖w‖ ≤ ‖innerSL ℝ w + r • zStar‖ := by
      by_contra hlt; push Not at hlt
      set η : ℝ := ((1 + r * c) * ‖w‖ - ‖innerSL ℝ w + r • zStar‖) / 2
      have hη_pos : 0 < η := by dsimp only [η]; linarith
      set ε : ℝ := η / ((2 + r) * (1 + r * c))
      have hε_pos : 0 < ε := by positivity
      have hfnc := hz.2 ε hε_pos
      rw [eventually_nhdsWithin_iff] at hfnc
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hfnc
      set t : ℝ := min (δ / (2 * ‖w‖)) (ρ * r / (4 * ‖w‖))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      let y : H := x + r • v - t • w
      have hy_dist : ‖y - (x + r • v)‖ = t * ‖w‖ := by
        simp [y, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hy_ball : y ∈ ball (x + r • v) δ := by
        rw [mem_ball, dist_eq_norm, hy_dist]
        calc t * ‖w‖ ≤ (δ / (2 * ‖w‖)) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hw_pos.le
          _ = δ / 2 := by field_simp [hw_pos.ne']
          _ < δ := half_lt_self hδ
      let x' : H := J y
      let v' : H := r⁻¹ • (y - x')
      have hmem_gph : (x', v') ∈ setGraph T := hJT y hy_ball
      have hdx_bd : ‖x' - x‖ ≤ (1 + r * c)⁻¹ * (t * ‖w‖) := by
        simpa [hy_dist] using hJlip y hy_ball
      have hdx_le_tw : ‖x' - x‖ ≤ t * ‖w‖ := by
        have hinv : (1 + r * c)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [mul_nonneg hr_pos.le hc])
        exact hdx_bd.trans (mul_le_of_le_one_left (by positivity) hinv)
      have hrel : v' - v = r⁻¹ • (-(t • w) - (x' - x)) := by
        dsimp only [v', y]
        have : x + r • v - t • w - x' = r • v + (-(t • w) - (x' - x)) := by abel
        rw [this, smul_add, inv_smul_smul₀ hr_pos.ne', add_sub_cancel_left]
      have hdv_bd : ‖v' - v‖ ≤ 2 * r⁻¹ * (t * ‖w‖) := by
        rw [hrel, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le]
        have htri := norm_sub_le (-(t • w)) (x' - x)
        rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
        nlinarith [inv_pos.mpr hr_pos]
      have hpair_dist : dist (x', v') (x, v) < ρ := by
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
        have htw : t * ‖w‖ ≤ ρ * r / 4 := by
          calc t * ‖w‖ ≤ (ρ * r / (4 * ‖w‖)) * ‖w‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le
            _ = ρ * r / 4 := by field_simp [hw_pos.ne']
        have h1 : ‖x' - x‖ < ρ := by
          have : ρ * r / 4 ≤ ρ / 4 := by nlinarith
          linarith
        have h2 : ‖v' - v‖ < ρ := by
          have hr_simp : 2 * r⁻¹ * (ρ * r / 4) = ρ / 2 := by field_simp [hr_pos.ne']; ring
          have hm := mul_le_mul_of_nonneg_left htw (by positivity : 0 ≤ 2 * r⁻¹)
          linarith
        exact ⟨h1, h2⟩
      have hnc := hρ hpair_dist hmem_gph
      simp only [ContinuousLinearMap.coprod_apply, neg_apply,
        innerSL_apply_apply, Prod.fst_sub, Prod.snd_sub, Prod.norm_def] at hnc
      have hmul := mul_le_mul_of_nonneg_left hnc hr_pos.le
      have hrv : r * ⟪w, v' - v⟫_ℝ = -(t * ‖w‖ ^ 2) - ⟪w, x' - x⟫_ℝ := by
        rw [hrel, real_inner_smul_right, ← mul_assoc,
          mul_inv_cancel₀ hr_pos.ne', one_mul, inner_sub_right, inner_neg_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hlhs : t * ‖w‖ ^ 2 + (innerSL ℝ w + r • zStar) (x' - x) =
          r * (zStar (x' - x) + -⟪w, v' - v⟫_ℝ) := by
        simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
        linarith
      have htop : -(innerSL ℝ w + r • zStar) (x' - x) ≤
          ‖innerSL ℝ w + r • zStar‖ * ‖x' - x‖ := by
        have := (innerSL ℝ w + r • zStar).le_opNorm (x' - x)
        exact (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using this)
      have hmax : max ‖x' - x‖ ‖v' - v‖ ≤ (2 * r⁻¹ + 1) * (t * ‖w‖) := by
        have htw_nn : 0 ≤ t * ‖w‖ := by positivity
        exact max_le (by nlinarith [inv_pos.mpr hr_pos]) (by nlinarith [inv_pos.mpr hr_pos])
      have herr : r * (ε * max ‖x' - x‖ ‖v' - v‖) ≤ ε * (2 + r) * (t * ‖w‖) := by
        have h1 : r * max ‖x' - x‖ ‖v' - v‖ ≤ (2 + r) * (t * ‖w‖) := by
          have h2 := mul_le_mul_of_nonneg_left hmax hr_pos.le
          have hr_simp : r * ((2 * r⁻¹ + 1) * (t * ‖w‖)) = (2 + r) * (t * ‖w‖) := by
            field_simp [hr_pos.ne']
          linarith
        have h3 := mul_le_mul_of_nonneg_left h1 hε_pos.le
        linarith
      have hcomb : t * ‖w‖ ^ 2 ≤
          (‖innerSL ℝ w + r • zStar‖ * (1 + r * c)⁻¹ + ε * (2 + r)) * (t * ‖w‖) := by
        have hstep1 : ‖innerSL ℝ w + r • zStar‖ * ‖x' - x‖ ≤
            ‖innerSL ℝ w + r • zStar‖ * ((1 + r * c)⁻¹ * (t * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hdx_bd (norm_nonneg _)
        linarith
      have hcancel : ‖w‖ ≤ ‖innerSL ℝ w + r • zStar‖ * (1 + r * c)⁻¹ + ε * (2 + r) :=
        le_of_mul_le_mul_right (by linarith : ‖w‖ * (t * ‖w‖) ≤
          (‖innerSL ℝ w + r • zStar‖ * (1 + r * c)⁻¹ + ε * (2 + r)) * (t * ‖w‖))
          (mul_pos ht_pos hw_pos)
      have hmul_den : (1 + r * c) * ‖w‖ ≤
          ‖innerSL ℝ w + r • zStar‖ + ε * (2 + r) * (1 + r * c) := by
        have h2 := mul_le_mul_of_nonneg_right hcancel hden_pos.le
        have hsimp : (‖innerSL ℝ w + r • zStar‖ * (1 + r * c)⁻¹ + ε * (2 + r)) * (1 + r * c) =
            ‖innerSL ℝ w + r • zStar‖ + ε * (2 + r) * (1 + r * c) := by
          field_simp [hden_pos.ne']
        linarith
      have hε_eq : ε * (2 + r) * (1 + r * c) = η := by
        dsimp only [ε]; field_simp [(by positivity : (2 + r) * (1 + r * c) ≠ 0)]
      dsimp only [η] at hε_eq
      linarith
    have hriesz_norm : ‖innerSL ℝ w + r • zStar‖ = ‖w + r • z‖ := by
      have heq : innerSL ℝ w + r • zStar = InnerProductSpace.toDual ℝ H (w + r • z) := by
        ext u
        simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hz_apply,
          InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
      rw [heq, LinearIsometryEquiv.norm_map]
    rw [hriesz_norm] at hdual
    have hsq := mul_self_le_mul_self (mul_nonneg hden_pos.le hw_pos.le) hdual
    rw [← sq, ← sq, mul_pow, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le,
      mul_pow, real_inner_smul_right, real_inner_comm z w, ← hz_norm, ← hz_apply w] at hsq
    linarith
  by_contra hlt; push Not at hlt
  set gap : ℝ := 2 * (c * ‖w‖ ^ 2 - zStar w)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hr_bd : ∀ᶠ r : ℝ in 𝓝[>] 0, r * ‖zStar‖ ^ 2 < gap := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < gap / (‖zStar‖ ^ 2 + 1))] with r ⟨hrp, hrl⟩
    have hm := mul_lt_mul_of_pos_right hrl (by positivity : 0 < ‖zStar‖ ^ 2 + 1)
    have hs : gap / (‖zStar‖ ^ 2 + 1) * (‖zStar‖ ^ 2 + 1) = gap := by
      field_simp [(by positivity : ‖zStar‖ ^ 2 + 1 ≠ 0)]
    nlinarith
  have hself : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr_in, hrp, hr_sm⟩ := (hnorm_ineq.and (hself.and hr_bd)).exists
  have hlin : r * gap ≤ r * (r * ‖zStar‖ ^ 2) := by
    have : 0 ≤ (r * c) ^ 2 * ‖w‖ ^ 2 := by positivity
    dsimp [gap]; nlinarith
  have : gap ≤ r * ‖zStar‖ ^ 2 := le_of_mul_le_mul_left hlin hrp
  linarith

/-- **Limiting coderivative coercivity from uniform local resolvent contractivity (NO `C²`!)**:
if `T : H → Set H` has uniformly `(1 + r * c)⁻¹`-Lipschitz local resolvents on a neighborhood of
`(x₀, v₀)`, then **every** `z* ∈ D*T(x₀, v₀)(w)` satisfies **`c * ‖w‖ ^ 2 ≤ z* w`**! -/
@[main_result, folklore]
theorem limitingCoderivative_coercive_of_resolvent_lip [CompleteSpace H]
    {T : H → Set H} {x₀ v₀ w : H} {zStar : StrongDual ℝ H} {c ρ : ℝ}
    (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hz : zStar ∈ limitingCoderivative T x₀ v₀ (innerSL ℝ w))
    (hres : ∀ (x v : H), dist (x, v) (x₀, v₀) < ρ →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ δ > 0, ∃ J : H → H,
        J (x + r • v) = x ∧
        (∀ y ∈ ball (x + r • v) δ, r⁻¹ • (y - J y) ∈ T (J y)) ∧
        (∀ y ∈ ball (x + r • v) δ, ‖J y - x‖ ≤ (1 + r * c)⁻¹ * ‖y - (x + r • v)‖)) :
    c * ‖w‖ ^ 2 ≤ zStar w := by
  obtain ⟨u, η, hη, hu_lim, hη_lim⟩ := hz
  let zn : ℕ → StrongDual ℝ H := fun n ↦ (η n).comp (ContinuousLinearMap.inl ℝ H H)
  let wn : ℕ → H := fun n ↦
    (InnerProductSpace.toDual ℝ H).symm (-((η n).comp (ContinuousLinearMap.inr ℝ H H)))
  have hzn_lim : Tendsto zn atTop (𝓝 zStar) := by
    let pullL : StrongDual ℝ (H × H) →L[ℝ] StrongDual ℝ H :=
      (ContinuousLinearMap.compL ℝ H (H × H) ℝ).flip (ContinuousLinearMap.inl ℝ H H)
    have h := pullL.continuous.continuousAt.tendsto.comp hη_lim
    have heq : pullL (zStar.coprod (-innerSL ℝ w)) = zStar := by
      ext a; simp [pullL]
    rw [heq] at h; exact h
  have hwn_lim : Tendsto wn atTop (𝓝 w) := by
    let pullR : StrongDual ℝ (H × H) →L[ℝ] StrongDual ℝ H :=
      -((ContinuousLinearMap.compL ℝ H (H × H) ℝ).flip (ContinuousLinearMap.inr ℝ H H))
    have h := (InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.tendsto.comp
      (pullR.continuous.continuousAt.tendsto.comp hη_lim)
    have heq : (InnerProductSpace.toDual ℝ H).symm (pullR (zStar.coprod (-innerSL ℝ w))) = w := by
      apply (InnerProductSpace.toDual ℝ H).injective
      ext b; simp [pullR]
    rw [heq] at h; exact h
  have hu_in : ∀ᶠ n in atTop, dist (u n) (x₀, v₀) < ρ :=
    hu_lim.eventually (Metric.ball_mem_nhds (x₀, v₀) hρ)
  have hineq : ∀ᶠ n in atTop, c * ‖wn n‖ ^ 2 ≤ zn n (wn n) := by
    filter_upwards [hu_in] with n hn
    have hcoprod : (zn n).coprod (-innerSL ℝ (wn n)) = η n := by
      apply ContinuousLinearMap.ext
      intro ⟨a, b⟩
      simp only [ContinuousLinearMap.coprod_apply, neg_apply,
        innerSL_apply_apply, zn, wn, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        InnerProductSpace.toDual_symm_apply]
      have hdecomp : (a, b) = (a, (0 : H)) + ((0 : H), b) := by ext <;> simp
      conv_rhs => rw [hdecomp, map_add]
      simp
    have hmem : zn n ∈ frechetCoderivative T (u n).1 (u n).2 (innerSL ℝ (wn n)) := by
      change (zn n).coprod (-innerSL ℝ (wn n)) ∈ frechetNormalCone (setGraph T) (u n)
      rw [hcoprod]; exact hη n
    exact frechetCoderivative_coercive_of_resolvent_lip hc hmem (hres (u n).1 (u n).2 hn)
  have hlhs_lim : Tendsto (fun n ↦ c * ‖wn n‖ ^ 2) atTop (𝓝 (c * ‖w‖ ^ 2)) :=
    (hwn_lim.norm.pow 2).const_mul c
  have hrhs_lim : Tendsto (fun n ↦ zn n (wn n)) atTop (𝓝 (zStar w)) :=
    isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
      (hzn_lim.prodMk_nhds hwn_lim)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hineq

end CoderivativeCoercivity

section MoreauShiftEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact Moreau-envelope tilt-stability shift equivalence (`κ ↔ κ + λ`, NO `C²`!)**:
If `f : H → EReal` is `κ`-tilt-stable at `x₀` and `e_λ : H → EReal` realizes the exact
quadratic-shift minimum via `M_λ(v) = M(v) + λ • v` (Poliquin–Rockafellar 1996, Thm. 4.4),
then `e_λ` is **`(κ + λ)`-tilt-stable at `x₀`**! -/
@[main_result, folklore]
theorem moreau_tiltStable_of_tiltStable
    {f e_lam : H → EReal} {x₀ : H} {κ lam : ℝ}
    (hlam : 0 < lam)
    (hf : IsTiltStableLocalMinAt f x₀ κ)
    (he_nb : e_lam x₀ ≠ ⊥) (he_nt : e_lam x₀ ≠ ⊤)
    (hshift : ∃ δv' > 0, ∃ δx' > 0, ∃ M : H → H,
      M 0 = x₀ ∧
      (∀ v ∈ ball (0 : H) δv',
        M v + lam • v ∈ ball x₀ δx' ∧ e_lam (M v + lam • v) ≠ ⊥ ∧ e_lam (M v + lam • v) ≠ ⊤) ∧
      (∀ v₁ ∈ ball (0 : H) δv', ∀ v₂ ∈ ball (0 : H) δv', ‖M v₁ - M v₂‖ ≤ κ * ‖v₁ - v₂‖) ∧
      (∀ v ∈ ball (0 : H) δv', ∀ z ∈ ball x₀ δx', z ≠ M v + lam • v →
        e_lam (M v + lam • v) - ((⟪v, M v + lam • v⟫_ℝ : ℝ) : EReal) <
          e_lam z - ((⟪v, z⟫_ℝ : ℝ) : EReal))) :
    IsTiltStableLocalMinAt e_lam x₀ (κ + lam) := by
  obtain ⟨hκ, _, _, _⟩ := hf
  obtain ⟨δv', hδv', δx', hδx', M, hM0, hM_fin, hM_lip, hM_min⟩ := hshift
  refine ⟨by linarith, he_nb, he_nt, δv', hδv', δx', hδx', fun v ↦ M v + lam • v,
    by simp [hM0], hM_fin, ?_, hM_min⟩
  intro v₁ hv₁ v₂ hv₂
  have hsub : (M v₁ + lam • v₁) - (M v₂ + lam • v₂) = (M v₁ - M v₂) + lam • (v₁ - v₂) := by
    rw [smul_sub]; abel
  rw [hsub]
  calc ‖(M v₁ - M v₂) + lam • (v₁ - v₂)‖
      ≤ ‖M v₁ - M v₂‖ + ‖lam • (v₁ - v₂)‖ := norm_add_le _ _
    _ = ‖M v₁ - M v₂‖ + lam * ‖v₁ - v₂‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
    _ ≤ κ * ‖v₁ - v₂‖ + lam * ‖v₁ - v₂‖ := add_le_add (hM_lip v₁ hv₁ v₂ hv₂) le_rfl
    _ = (κ + lam) * ‖v₁ - v₂‖ := by ring

/-- **Exact tilt stability ⇒ local `κ⁻¹`-strong monotonicity of the localized subdifferential**
(Drusvyatskiy–Lewis / Poliquin–Rockafellar, **NO `C²`!**). -/
@[main_result, folklore]
theorem tiltStable_implies_strong_mono_loc
    {f : H → EReal} {x₀ : H} {κ : ℝ}
    (h : IsTiltStableLocalMinAt f x₀ κ) :
    ∃ (δv' : ℝ), 0 < δv' ∧ ∃ (δx' : ℝ), 0 < δx' ∧ ∃ M : H → H,
      M 0 = x₀ ∧
      (∀ v ∈ ball (0 : H) δv', M v ∈ ball x₀ δx' ∧ v ∈ subdiffMap f (M v)) ∧
      (∀ v₁ ∈ ball (0 : H) δv', ∀ v₂ ∈ ball (0 : H) δv',
        κ⁻¹ * ‖M v₁ - M v₂‖ ^ 2 ≤ ⟪v₁ - v₂, M v₁ - M v₂⟫_ℝ) := by
  have hqg := tiltStable_implies_uniformQuadraticGrowth h
  obtain ⟨_, _, _, δv', hδv', δx', hδx', hq⟩ := hqg
  classical
  let M : H → H := fun v ↦
    if hv : v ∈ ball (0 : H) δv' then (hq v hv).choose else x₀
  have hM_spec : ∀ v (hv : v ∈ ball (0 : H) δv'),
      M v ∈ ball x₀ δx' ∧ (v = 0 → M v = x₀) ∧ f (M v) ≠ ⊥ ∧ f (M v) ≠ ⊤ ∧
      ∀ x ∈ ball x₀ δx',
        f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) + (((κ⁻¹ / 2) * ‖x - M v‖ ^ 2 : ℝ) : EReal) ≤
          f x - ((⟪v, x⟫_ℝ : ℝ) : EReal) := by
    intro v hv; simp only [M, dite_eq_left hv]; exact (hq v hv).choose_spec
  refine ⟨δv', hδv', δx', hδx', M, (hM_spec 0 (mem_ball_self hδv')).2.1 rfl, ?_, ?_⟩
  · intro v hv
    have hs := hM_spec v hv
    refine ⟨hs.1, ?_⟩
    have hloc : IsLocalMin (fun y ↦ f y + (((-⟪v, y⟫_ℝ : ℝ) : EReal))) (M v) := by
      filter_upwards [isOpen_ball.mem_nhds hs.1] with y hy
      have hle := hs.2.2.2.2 y hy
      have hnn : (0 : EReal) ≤ (((κ⁻¹ / 2) * ‖y - M v‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (by have := h.1; positivity)
      have h1 : f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) ≤ f y - ((⟪v, y⟫_ℝ : ℝ) : EReal) :=
        (le_add_of_nonneg_right hnn).trans hle
      simpa [sub_eq_add_neg, EReal.coe_neg] using h1
    have hnb : f (M v) + (((-⟪v, M v⟫_ℝ : ℝ) : EReal)) ≠ ⊥ := by
      rw [← EReal.coe_toReal hs.2.2.2.1 hs.2.2.1, ← EReal.coe_add]; exact EReal.coe_ne_bot _
    have hnt : f (M v) + (((-⟪v, M v⟫_ℝ : ℝ) : EReal)) ≠ ⊤ := by
      rw [← EReal.coe_toReal hs.2.2.2.1 hs.2.2.1, ← EReal.coe_add]; exact EReal.coe_ne_top _
    have h0_lim : (0 : StrongDual ℝ H) ∈
        limitingSubdiff (fun y ↦ f y + (((-⟪v, y⟫_ℝ : ℝ) : EReal))) (M v) :=
      frechetSubdiff_subset_limitingSubdiff _ _ (zero_mem_frechetSubdiff_of_isLocalMin hnb hnt hloc)
    have hg : ∀ z : H, HasFDerivAt (fun y : H ↦ -⟪v, y⟫_ℝ) (innerSL ℝ (-v)) z := fun z ↦ by
      have : (fun y : H ↦ -⟪v, y⟫_ℝ) = (innerSL ℝ (-v) : H → ℝ) := by ext y; simp
      rw [this]; exact (innerSL ℝ (-v)).hasFDerivAt
    have hiff := mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
      (φ := f) (g := fun y : H ↦ -⟪v, y⟫_ℝ) (g' := innerSL ℝ (-v)) (x := M v) (ξ := 0)
      (hg (M v)) (Eventually.of_forall fun z ↦ (hg z).differentiableAt)
      (by rw [show fderiv ℝ (fun y : H ↦ -⟪v, y⟫_ℝ) = fun _ ↦ innerSL ℝ (-v) from
            funext fun z ↦ (hg z).fderiv]; exact continuousAt_const)
    have hsub := hiff.mp h0_lim
    change innerSL ℝ v ∈ limitingSubdiff f (M v)
    simpa [sub_neg_eq_add, map_neg] using hsub
  · intro v₁ hv₁ v₂ hv₂
    have s1 := hM_spec v₁ hv₁
    have s2 := hM_spec v₂ hv₂
    have h1 := s1.2.2.2.2 (M v₂) s2.1
    have h2 := s2.2.2.2.2 (M v₁) s1.1
    rw [← EReal.coe_toReal s1.2.2.2.1 s1.2.2.1, ← EReal.coe_toReal s2.2.2.2.1 s2.2.2.1,
      ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1 h2
    have hnorm_eq : ‖M v₂ - M v₁‖ = ‖M v₁ - M v₂‖ := norm_sub_rev _ _
    rw [hnorm_eq] at h1
    have hi : ⟪v₁, M v₁⟫_ℝ - ⟪v₁, M v₂⟫_ℝ + (⟪v₂, M v₂⟫_ℝ - ⟪v₂, M v₁⟫_ℝ) =
        ⟪v₁ - v₂, M v₁ - M v₂⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    linarith

end MoreauShiftEquivalence

end OptimizationDynamics.Nonconvex.NonsmoothTiltStability
