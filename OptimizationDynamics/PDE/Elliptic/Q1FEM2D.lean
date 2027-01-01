/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.BoxSobolev
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev1D
public import OptimizationDynamics.PDE.Elliptic.P1FEM
public import OptimizationDynamics.PDE.Elliptic.Galerkin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OptimizationDynamics.Meta.Provenance

/-!
# 2D Tensor-Product `Q1` Bilinear Finite Elements on Rectangular Boxes

This module constructs concrete continuous piecewise-bilinear (`Q1`) Dirichlet finite element
spaces `q1Space2D a b hab N ⊂ BoxH1Zero a b` on uniform rectangular grids of
`Ω = (a 0, b 0) × (a 1, b 1) ⊂ BoxSpace 1` via tensor products of 1D `P1` hat functions
`p1Hat` from `P1FEM.lean`.

Main results:
- `l2Tensor2D` and `tensorH1Zero`: bounded bilinear tensor-product constructors
  `L²(a₀, b₀) × L²(a₁, b₁) → L²(Ω)` and `H¹₀(a₀, b₀) × H¹₀(a₁, b₁) → H¹₀(Ω)` with exact
  value and weak partial derivative identities.
- `q1Hat2D` and `q1Space2D`: finite-dimensional complete conforming `Q1` subspaces of
  `BoxH1Zero a b`.
- `q1Space2D_dyadic_nested`: dyadic mesh refinement gives nested `Q1` spaces
  `V_{h_k} ≤ V_{h_{k+1}}`.
- `q1Interpolant2D` and `q1Interpolant2D_h1_err_le`: optimal aspect-ratio-free `O(h)` `H¹`
  interpolation error estimate `‖y - I_h y‖_{H¹} ≤ C * max h₀ h₁ * ‖D² u‖_{L²}` for `C²`
  functions vanishing on `∂Ω`.
- `q1_galerkin2D_h1_error_le`: optimal `O(h)` `H¹` Galerkin error bound for constant-coefficient
  elliptic Dirichlet problems via Céa's lemma (`galerkin_error_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Topology
open scoped InnerProductSpace ENNReal

set_option linter.style.longFile 2300

namespace OptimizationDynamics.PDE.Elliptic

section Box2DTensor

variable (a b : Fin 2 → ℝ)

/-- Measurable equivalence `(ℝ × ℝ) ≃ᵐ BoxSpace 1` mapping `(s, t) ↦ (s, t)`. -/
def prodToBox1 : (ℝ × ℝ) ≃ᵐ BoxSpace 1 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma prodToBox1_apply (p : ℝ × ℝ) :
    prodToBox1 p 0 = p.1 ∧ prodToBox1 p 1 = p.2 := by
  constructor <;> rfl

lemma box1ToProd_apply (x : BoxSpace 1) :
    prodToBox1.symm x = (x 0, x 1) := rfl

lemma volume_preserving_prodToBox1 :
    MeasurePreserving prodToBox1 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

lemma measurePreserving_prodToBox1 :
    MeasurePreserving prodToBox1
      ((intervalMeasure (a 0) (b 0)).prod (intervalMeasure (a 1) (b 1)))
      (boxMeasure a b) := by
  have hprod : (intervalMeasure (a 0) (b 0)).prod (intervalMeasure (a 1) (b 1)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1)) := by
    rw [intervalMeasure, intervalMeasure, Measure.volume_eq_prod, Measure.prod_restrict]
  have hpre : prodToBox1 ⁻¹' boxDomain a b = Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1) := by
    ext ⟨s, t⟩
    simp only [Set.mem_preimage, boxDomain, Set.mem_prod]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
  rw [hprod, boxMeasure, ← hpre]
  exact volume_preserving_prodToBox1.restrict_preimage (measurableSet_boxDomain a b)

lemma measurePreserving_box1ToProd :
    MeasurePreserving prodToBox1.symm (boxMeasure a b)
      ((intervalMeasure (a 0) (b 0)).prod (intervalMeasure (a 1) (b 1))) := by
  have hprod : (intervalMeasure (a 0) (b 0)).prod (intervalMeasure (a 1) (b 1)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1)) := by
    rw [intervalMeasure, intervalMeasure, Measure.volume_eq_prod, Measure.prod_restrict]
  have hpre : prodToBox1.symm ⁻¹' (Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1)) = boxDomain a b := by
    ext x
    simp only [Set.mem_preimage, box1ToProd_apply, Set.mem_prod, boxDomain]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1⟩
  rw [hprod, boxMeasure, ← hpre]
  exact volume_preserving_prodToBox1.symm.restrict_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo)

/-- 2D box Fubini identity reducing an integral over `boxDomain a b` to iterated
interval integrals. -/
lemma integral_box2D_eq_iterated (hab : ∀ j, a j ≤ b j) {F : BoxSpace 1 → ℝ} (hF : Continuous F) :
    ∫ x in boxDomain a b, F x =
      ∫ s in (a 0)..(b 0), ∫ t in (a 1)..(b 1), F (prodToBox1 (s, t)) := by
  have hpre : prodToBox1 ⁻¹' boxDomain a b = Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1) := by
    ext ⟨s, t⟩
    simp only [Set.mem_preimage, boxDomain, Set.mem_prod]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
  rw [← volume_preserving_prodToBox1.setIntegral_preimage_emb
    prodToBox1.measurableEmbedding F (boxDomain a b), hpre]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ F (prodToBox1 p)) := by
    have hp : Continuous (prodToBox1 : ℝ × ℝ → BoxSpace 1) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact hF.comp hp
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ F (prodToBox1 p))
      (Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1)) volume := by
    have hcomp : IsCompact (Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine (integrableOn_const (C := C)
      (hs := (measure_mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)).trans_lt
        hcomp.measure_lt_top |>.ne)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hC p ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  rw [intervalIntegral.integral_of_le (hab 0), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hab 1), integral_Ioc_eq_integral_Ioo]

private lemma qmp_coord0 :
    Measure.QuasiMeasurePreserving (fun x : BoxSpace 1 ↦ x 0)
      (boxMeasure a b) (intervalMeasure (a 0) (b 0)) :=
  (Measure.quasiMeasurePreserving_fst (μ := intervalMeasure (a 0) (b 0))
    (ν := intervalMeasure (a 1) (b 1))).comp
    (measurePreserving_box1ToProd a b).quasiMeasurePreserving

private lemma qmp_coord1 :
    Measure.QuasiMeasurePreserving (fun x : BoxSpace 1 ↦ x 1)
      (boxMeasure a b) (intervalMeasure (a 1) (b 1)) :=
  (Measure.quasiMeasurePreserving_snd (μ := intervalMeasure (a 0) (b 0))
    (ν := intervalMeasure (a 1) (b 1))).comp
    (measurePreserving_box1ToProd a b).quasiMeasurePreserving

lemma memLp_tensor_box2D (f : Lp ℝ 2 (intervalMeasure (a 0) (b 0)))
    (g : Lp ℝ 2 (intervalMeasure (a 1) (b 1))) :
    MemLp (fun x : BoxSpace 1 ↦ f (x 0) * g (x 1)) 2 (boxMeasure a b) := by
  have hmeas : AEStronglyMeasurable (fun x : BoxSpace 1 ↦ f (x 0) * g (x 1)) (boxMeasure a b) :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_coord0 a b)).mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (qmp_coord1 a b))
  have h2_0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h2_0 h2_top hmeas]
  have h_eq : ∫⁻ x, ‖f (x 0) * g (x 1)‖ₑ ^ (2 : ℝ) ∂boxMeasure a b =
      (∫⁻ s, ‖f s‖ₑ ^ (2 : ℝ) ∂intervalMeasure (a 0) (b 0)) *
        (∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂intervalMeasure (a 1) (b 1)) := by
    rw [← (measurePreserving_prodToBox1 a b).lintegral_comp_emb prodToBox1.measurableEmbedding]
    have hsimp : (fun p : ℝ × ℝ ↦ ‖f (prodToBox1 p 0) * g (prodToBox1 p 1)‖ₑ ^ (2 : ℝ)) =
        fun p ↦ ‖f p.1‖ₑ ^ (2 : ℝ) * ‖g p.2‖ₑ ^ (2 : ℝ) := by
      ext p
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rfl
    rw [hsimp]
    exact lintegral_prod_mul ((Lp.aestronglyMeasurable f).aemeasurable.enorm.pow_const _)
      ((Lp.aestronglyMeasurable g).aemeasurable.enorm.pow_const _)
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, h_eq]
  have hf_lt : ∫⁻ s, ‖f s‖ₑ ^ (2 : ℝ) ∂intervalMeasure (a 0) (b 0) < ⊤ := by
    simpa [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num] using
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h2_0 h2_top
        (Lp.aestronglyMeasurable f)).mp (Lp.eLpNorm_lt_top f)
  have hg_lt : ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂intervalMeasure (a 1) (b 1) < ⊤ := by
    simpa [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num] using
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h2_0 h2_top
        (Lp.aestronglyMeasurable g)).mp (Lp.eLpNorm_lt_top g)
  exact ENNReal.mul_lt_top hf_lt hg_lt

lemma norm_tensor_box2D_eq (f : Lp ℝ 2 (intervalMeasure (a 0) (b 0)))
    (g : Lp ℝ 2 (intervalMeasure (a 1) (b 1))) :
    ‖(memLp_tensor_box2D a b f g).toLp (fun x : BoxSpace 1 ↦ f (x 0) * g (x 1))‖ = ‖f‖ * ‖g‖ := by
  have h2_0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_eq : ∫⁻ x, ‖f (x 0) * g (x 1)‖ₑ ^ (2 : ℝ) ∂boxMeasure a b =
      (∫⁻ s, ‖f s‖ₑ ^ (2 : ℝ) ∂intervalMeasure (a 0) (b 0)) *
        (∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂intervalMeasure (a 1) (b 1)) := by
    rw [← (measurePreserving_prodToBox1 a b).lintegral_comp_emb prodToBox1.measurableEmbedding]
    have hsimp : (fun p : ℝ × ℝ ↦ ‖f (prodToBox1 p 0) * g (prodToBox1 p 1)‖ₑ ^ (2 : ℝ)) =
        fun p ↦ ‖f p.1‖ₑ ^ (2 : ℝ) * ‖g p.2‖ₑ ^ (2 : ℝ) := by
      ext p
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rfl
    rw [hsimp]
    exact lintegral_prod_mul ((Lp.aestronglyMeasurable f).aemeasurable.enorm.pow_const _)
      ((Lp.aestronglyMeasurable g).aemeasurable.enorm.pow_const _)
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  rw [eLpNorm_congr_ae (memLp_tensor_box2D a b f g).coeFn_toLp]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2_0 h2_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h2_0 h2_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h2_0 h2_top]
  · rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, h_eq,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul]
  · exact Lp.aestronglyMeasurable g
  · exact Lp.aestronglyMeasurable f
  · exact ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_coord0 a b)).mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (qmp_coord1 a b))

/-- Tensor-product `L²` inner product factor on a 2D interval. -/
def l2Tensor2DInner (f : Lp ℝ 2 (intervalMeasure (a 0) (b 0))) :
    Lp ℝ 2 (intervalMeasure (a 1) (b 1)) →ₗ[ℝ] Lp ℝ 2 (boxMeasure a b) where
  toFun g := (memLp_tensor_box2D a b f g).toLp (fun x : BoxSpace 1 ↦ f (x 0) * g (x 1))
  map_add' g₁ g₂ := by
    refine Lp.ext ?_
    have hq := qmp_coord1 a b
    filter_upwards [(memLp_tensor_box2D a b f (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_tensor_box2D a b f g₁).toLp _)
        ((memLp_tensor_box2D a b f g₂).toLp _),
      (memLp_tensor_box2D a b f g₁).coeFn_toLp,
      (memLp_tensor_box2D a b f g₂).coeFn_toLp,
      hq.ae_eq_comp (Lp.coeFn_add g₁ g₂)]
      with x h1 h2 h3 h4 h5
    have h5' : (g₁ + g₂ : Lp ℝ 2 (intervalMeasure (a 1) (b 1))) (x 1) =
        g₁ (x 1) + g₂ (x 1) := h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5', mul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    have hq := qmp_coord1 a b
    filter_upwards [(memLp_tensor_box2D a b f (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_tensor_box2D a b f g).toLp _),
      (memLp_tensor_box2D a b f g).coeFn_toLp,
      hq.ae_eq_comp (Lp.coeFn_smul c g)]
      with x h1 h2 h3 h4
    have h4' : (c • g : Lp ℝ 2 (intervalMeasure (a 1) (b 1))) (x 1) = c * g (x 1) := h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [h1, h2, h3, h4']; ring

/-- Bounded bilinear `L²` tensor-product map `(f, g) ↦ ((x₀, x₁) ↦ f x₀ * g x₁)` on a 2D box,
satisfying `‖l2Tensor2D a b f g‖ = ‖f‖ * ‖g‖`. -/
def l2Tensor2D :
    Lp ℝ 2 (intervalMeasure (a 0) (b 0)) →L[ℝ]
      Lp ℝ 2 (intervalMeasure (a 1) (b 1)) →L[ℝ] Lp ℝ 2 (boxMeasure a b) :=
  LinearMap.mkContinuous₂
    { toFun := l2Tensor2DInner a b
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
        refine Lp.ext ?_
        have hq := qmp_coord0 a b
        filter_upwards [(memLp_tensor_box2D a b (f₁ + f₂) g).coeFn_toLp,
          Lp.coeFn_add (l2Tensor2DInner a b f₁ g) (l2Tensor2DInner a b f₂ g),
          (memLp_tensor_box2D a b f₁ g).coeFn_toLp,
          (memLp_tensor_box2D a b f₂ g).coeFn_toLp,
          hq.ae_eq_comp (Lp.coeFn_add f₁ f₂)]
          with x h1 h2 h3 h4 h5
        have h5' : (f₁ + f₂ : Lp ℝ 2 (intervalMeasure (a 0) (b 0))) (x 0) =
            f₁ (x 0) + f₂ (x 0) := h5
        change ((memLp_tensor_box2D a b (f₁ + f₂) g).toLp _ : BoxSpace 1 → ℝ) x =
          ((l2Tensor2DInner a b f₁ g + l2Tensor2DInner a b f₂ g :
            Lp ℝ 2 (boxMeasure a b)) : BoxSpace 1 → ℝ) x
        rw [h1, h2, Pi.add_apply, h5', add_mul]
        have h3' : (l2Tensor2DInner a b f₁ g : BoxSpace 1 → ℝ) x = f₁ (x 0) * g (x 1) := h3
        have h4' : (l2Tensor2DInner a b f₂ g : BoxSpace 1 → ℝ) x = f₂ (x 0) * g (x 1) := h4
        rw [h3', h4']
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
        refine Lp.ext ?_
        have hq := qmp_coord0 a b
        filter_upwards [(memLp_tensor_box2D a b (c • f) g).coeFn_toLp,
          Lp.coeFn_smul c (l2Tensor2DInner a b f g),
          (memLp_tensor_box2D a b f g).coeFn_toLp,
          hq.ae_eq_comp (Lp.coeFn_smul c f)]
          with x h1 h2 h3 h4
        have h4' : (c • f : Lp ℝ 2 (intervalMeasure (a 0) (b 0))) (x 0) = c * f (x 0) := h4
        change ((memLp_tensor_box2D a b (c • f) g).toLp _ : BoxSpace 1 → ℝ) x =
          ((c • l2Tensor2DInner a b f g : Lp ℝ 2 (boxMeasure a b)) : BoxSpace 1 → ℝ) x
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h4']
        have h3' : (l2Tensor2DInner a b f g : BoxSpace 1 → ℝ) x = f (x 0) * g (x 1) := h3
        rw [h3']; ring }
    1 fun f g ↦ by
      change ‖(memLp_tensor_box2D a b f g).toLp _‖ ≤ 1 * ‖f‖ * ‖g‖
      rw [norm_tensor_box2D_eq, one_mul]

lemma l2Tensor2D_coeFn (f : Lp ℝ 2 (intervalMeasure (a 0) (b 0)))
    (g : Lp ℝ 2 (intervalMeasure (a 1) (b 1))) :
    (l2Tensor2D a b f g : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] fun x ↦ f (x 0) * g (x 1) := by
  have heq : l2Tensor2D a b f g =
      (memLp_tensor_box2D a b f g).toLp (fun x : BoxSpace 1 ↦ f (x 0) * g (x 1)) := by
    simp [l2Tensor2D, l2Tensor2DInner]
  rw [heq]; exact (memLp_tensor_box2D a b f g).coeFn_toLp

lemma norm_l2Tensor2D (f : Lp ℝ 2 (intervalMeasure (a 0) (b 0)))
    (g : Lp ℝ 2 (intervalMeasure (a 1) (b 1))) :
    ‖l2Tensor2D a b f g‖ = ‖f‖ * ‖g‖ := by
  have heq : l2Tensor2D a b f g =
      (memLp_tensor_box2D a b f g).toLp (fun x : BoxSpace 1 ↦ f (x 0) * g (x 1)) := by
    simp [l2Tensor2D, l2Tensor2DInner]
  rw [heq]; exact norm_tensor_box2D_eq a b f g

/-- Raw tensor product `φ₀(x₀) * φ₁(x₁)` of two compactly supported 1D `C¹` functions. -/
def tensorC1cFun (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0)))
    (φ₁ : c1cSubmodule (const1 (a 1)) (const1 (b 1))) : c1cSubmodule a b :=
  ⟨fun x ↦ φ₀.1 (pt1D (x 0)) * φ₁.1 (pt1D (x 1)), by
    let p0 : BoxSpace 1 →L[ℝ] BoxSpace 0 :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight (pt1D 1)
    let p1 : BoxSpace 1 →L[ℝ] BoxSpace 0 :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).smulRight (pt1D 1)
    have h0_eq : ∀ x : BoxSpace 1, pt1D (x 0) = p0 x := fun x ↦ by
      ext i; fin_cases i; simp [p0, pt1D]
    have h1_eq : ∀ x : BoxSpace 1, pt1D (x 1) = p1 x := fun x ↦ by
      ext i; fin_cases i; simp [p1, pt1D]
    have h0 : ContDiff ℝ (1 : ℕ∞) (fun x : BoxSpace 1 ↦ φ₀.1 (pt1D (x 0))) := by
      have heq : (fun x : BoxSpace 1 ↦ φ₀.1 (pt1D (x 0))) = φ₀.1 ∘ p0 := by
        ext x; exact congrArg φ₀.1 (h0_eq x)
      rw [heq]; exact (c1c_contDiff φ₀).comp p0.contDiff
    have h1 : ContDiff ℝ (1 : ℕ∞) (fun x : BoxSpace 1 ↦ φ₁.1 (pt1D (x 1))) := by
      have heq : (fun x : BoxSpace 1 ↦ φ₁.1 (pt1D (x 1))) = φ₁.1 ∘ p1 := by
        ext x; exact congrArg φ₁.1 (h1_eq x)
      rw [heq]; exact (c1c_contDiff φ₁).comp p1.contDiff
    refine ⟨h0.mul h1, fun x hx ↦ ?_⟩
    have hsub0 : Function.support (fun y : BoxSpace 1 ↦ φ₀.1 (pt1D (y 0)) * φ₁.1 (pt1D (y 1))) ⊆
        (fun y : BoxSpace 1 ↦ pt1D (y 0)) ⁻¹' tsupport φ₀.1 := by
      intro y hy
      exact subset_tsupport _ fun hzero ↦ hy (by simp [hzero])
    have hsub1 : Function.support (fun y : BoxSpace 1 ↦ φ₀.1 (pt1D (y 0)) * φ₁.1 (pt1D (y 1))) ⊆
        (fun y : BoxSpace 1 ↦ pt1D (y 1)) ⁻¹' tsupport φ₁.1 := by
      intro y hy
      exact subset_tsupport _ fun hzero ↦ hy (by simp [hzero])
    have hcl0 : IsClosed ((fun y : BoxSpace 1 ↦ pt1D (y 0)) ⁻¹' tsupport φ₀.1) :=
      (isClosed_tsupport _).preimage (continuous_pt1D.comp (PiLp.continuous_apply 2 _ 0))
    have hcl1 : IsClosed ((fun y : BoxSpace 1 ↦ pt1D (y 1)) ⁻¹' tsupport φ₁.1) :=
      (isClosed_tsupport _).preimage (continuous_pt1D.comp (PiLp.continuous_apply 2 _ 1))
    have hx0 : pt1D (x 0) ∈ boxDomain (const1 (a 0)) (const1 (b 0)) :=
      φ₀.2.2 (closure_minimal hsub0 hcl0 hx)
    have hx1 : pt1D (x 1) ∈ boxDomain (const1 (a 1)) (const1 (b 1)) :=
      φ₁.2.2 (closure_minimal hsub1 hcl1 hx)
    intro i; fin_cases i
    · exact (pt1D_mem_boxDomain_iff (a 0) (b 0) (x 0)).mp hx0
    · exact (pt1D_mem_boxDomain_iff (a 1) (b 1) (x 1)).mp hx1⟩

private lemma partialDeriv_tensorC1cFun
    (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0)))
    (φ₁ : c1cSubmodule (const1 (a 1)) (const1 (b 1))) (x : BoxSpace 1) :
    partialDeriv 0 (tensorC1cFun a b φ₀ φ₁).1 x =
      partialDeriv 0 φ₀.1 (pt1D (x 0)) * φ₁.1 (pt1D (x 1)) ∧
    partialDeriv 1 (tensorC1cFun a b φ₀ φ₁).1 x =
      φ₀.1 (pt1D (x 0)) * partialDeriv 0 φ₁.1 (pt1D (x 1)) := by
  have hd0 : DifferentiableAt ℝ φ₀.1 (pt1D (x 0)) :=
    (c1c_contDiff φ₀).differentiable one_ne_zero (pt1D (x 0))
  have hd1 : DifferentiableAt ℝ φ₁.1 (pt1D (x 1)) :=
    (c1c_contDiff φ₁).differentiable one_ne_zero (pt1D (x 1))
  let e0 : BoxSpace 1 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : BoxSpace 1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hL0 : HasDerivAt (fun s : ℝ ↦ pt1D s) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (x 0) :=
    pt1D_hasDerivAt (x 0)
  have hL1 : HasDerivAt (fun s : ℝ ↦ pt1D s) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (x 1) :=
    pt1D_hasDerivAt (x 1)
  have h0_line : HasDerivAt (fun r : ℝ ↦ (tensorC1cFun a b φ₀ φ₁).1 (x + r • e0))
      (partialDeriv 0 φ₀.1 (pt1D (x 0)) * φ₁.1 (pt1D (x 1))) 0 := by
    have heq : (fun r : ℝ ↦ (tensorC1cFun a b φ₀ φ₁).1 (x + r • e0)) =
        fun r : ℝ ↦ φ₀.1 (pt1D (x 0 + r)) * φ₁.1 (pt1D (x 1)) := by
      ext r; change φ₀.1 (pt1D _) * φ₁.1 (pt1D _) = _
      have c0 : (x + r • e0) 0 = x 0 + r := by simp [e0]
      have c1 : (x + r • e0) 1 = x 1 := by simp [e0]
      rw [c0, c1]
    rw [heq]
    have hg0 : HasDerivAt (fun r : ℝ ↦ φ₀.1 (pt1D (x 0 + r)))
        (partialDeriv 0 φ₀.1 (pt1D (x 0))) 0 := by
      let u0e : BoxSpace 0 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      have harg : HasDerivAt (fun r : ℝ ↦ pt1D (x 0 + r)) u0e 0 := by
        have heq_p : (fun r : ℝ ↦ pt1D (x 0 + r)) = fun r : ℝ ↦ pt1D (x 0) + r • u0e := by
          ext r i; fin_cases i; simp [pt1D, u0e]
        rw [heq_p]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u0e).const_add (pt1D (x 0))
      have hd0' : HasFDerivAt φ₀.1 (fderiv ℝ φ₀.1 (pt1D (x 0))) (pt1D (x 0 + 0)) := by
        simpa using hd0.hasFDerivAt
      simpa [partialDeriv, u0e, Function.comp_def] using hd0'.comp_hasDerivAt (0 : ℝ) harg
    exact hg0.mul_const _
  have h0_fderiv : HasDerivAt (fun r : ℝ ↦ (tensorC1cFun a b φ₀ φ₁).1 (x + r • e0))
      (partialDeriv 0 (tensorC1cFun a b φ₀ φ₁).1 x) 0 := by
    have hd := (c1c_contDiff (tensorC1cFun a b φ₀ φ₁)).differentiable one_ne_zero x
    have hline : HasDerivAt (fun r : ℝ ↦ x + r • e0) e0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x
    have hd' : HasFDerivAt (tensorC1cFun a b φ₀ φ₁).1
        (fderiv ℝ (tensorC1cFun a b φ₀ φ₁).1 x) (x + (0 : ℝ) • e0) := by
      simpa using hd.hasFDerivAt
    simpa [partialDeriv, e0, Function.comp_def] using hd'.comp_hasDerivAt (0 : ℝ) hline
  have h1_line : HasDerivAt (fun r : ℝ ↦ (tensorC1cFun a b φ₀ φ₁).1 (x + r • e1))
      (φ₀.1 (pt1D (x 0)) * partialDeriv 0 φ₁.1 (pt1D (x 1))) 0 := by
    have heq : (fun r : ℝ ↦ (tensorC1cFun a b φ₀ φ₁).1 (x + r • e1)) =
        fun r : ℝ ↦ φ₀.1 (pt1D (x 0)) * φ₁.1 (pt1D (x 1 + r)) := by
      ext r; change φ₀.1 (pt1D _) * φ₁.1 (pt1D _) = _
      have c0 : (x + r • e1) 0 = x 0 := by simp [e1]
      have c1 : (x + r • e1) 1 = x 1 + r := by simp [e1]
      rw [c0, c1]
    rw [heq]
    have hg1 : HasDerivAt (fun r : ℝ ↦ φ₁.1 (pt1D (x 1 + r)))
        (partialDeriv 0 φ₁.1 (pt1D (x 1))) 0 := by
      let u0e : BoxSpace 0 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      have harg : HasDerivAt (fun r : ℝ ↦ pt1D (x 1 + r)) u0e 0 := by
        have heq_p : (fun r : ℝ ↦ pt1D (x 1 + r)) = fun r : ℝ ↦ pt1D (x 1) + r • u0e := by
          ext r i; fin_cases i; simp [pt1D, u0e]
        rw [heq_p]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u0e).const_add (pt1D (x 1))
      have hd1' : HasFDerivAt φ₁.1 (fderiv ℝ φ₁.1 (pt1D (x 1))) (pt1D (x 1 + 0)) := by
        simpa using hd1.hasFDerivAt
      simpa [partialDeriv, u0e, Function.comp_def] using hd1'.comp_hasDerivAt (0 : ℝ) harg
    exact hg1.const_mul _
  have h1_fderiv : HasDerivAt (fun r : ℝ ↦ (tensorC1cFun a b φ₀ φ₁).1 (x + r • e1))
      (partialDeriv 1 (tensorC1cFun a b φ₀ φ₁).1 x) 0 := by
    have hd := (c1c_contDiff (tensorC1cFun a b φ₀ φ₁)).differentiable one_ne_zero x
    have hline : HasDerivAt (fun r : ℝ ↦ x + r • e1) e1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x
    have hd' : HasFDerivAt (tensorC1cFun a b φ₀ φ₁).1
        (fderiv ℝ (tensorC1cFun a b φ₀ φ₁).1 x) (x + (0 : ℝ) • e1) := by
      simpa using hd.hasFDerivAt
    simpa [partialDeriv, e1, Function.comp_def] using hd'.comp_hasDerivAt (0 : ℝ) hline
  exact ⟨h0_fderiv.unique h0_line, h1_fderiv.unique h1_line⟩

private lemma tensorC1c_components
    (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0)))
    (φ₁ : c1cSubmodule (const1 (a 1)) (const1 (b 1))) :
    let u0 := embedC1cH1Zero (const1 (a 0)) (const1 (b 0)) φ₀
    let u1 := embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁
    let w := embedC1cH1Zero a b (tensorC1cFun a b φ₀ φ₁)
    h1ZeroVal a b w = l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1) ∧
    h1ZeroGrad a b 0 w =
      l2Tensor2D a b (h1ZeroDeriv1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1) ∧
    h1ZeroGrad a b 1 w =
      l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroDeriv1D (a 1) (b 1) u1) := by
  intro u0 u1 w
  have hq0 := qmp_coord0 a b
  have hq1 := qmp_coord1 a b
  have hv0 : (h1ZeroVal1D (a 0) (b 0) u0 : ℝ → ℝ) =ᵐ[intervalMeasure (a 0) (b 0)]
      fun s ↦ φ₀.1 (pt1D s) := by
    rw [h1ZeroVal1D_embedC1c]; exact MemLp.coeFn_toLp _
  have hv1 : (h1ZeroVal1D (a 1) (b 1) u1 : ℝ → ℝ) =ᵐ[intervalMeasure (a 1) (b 1)]
      fun t ↦ φ₁.1 (pt1D t) := by
    rw [h1ZeroVal1D_embedC1c]; exact MemLp.coeFn_toLp _
  have hd0 : (h1ZeroDeriv1D (a 0) (b 0) u0 : ℝ → ℝ) =ᵐ[intervalMeasure (a 0) (b 0)]
      fun s ↦ partialDeriv 0 φ₀.1 (pt1D s) := by
    rw [h1ZeroDeriv1D_embedC1c]; exact MemLp.coeFn_toLp _
  have hd1 : (h1ZeroDeriv1D (a 1) (b 1) u1 : ℝ → ℝ) =ᵐ[intervalMeasure (a 1) (b 1)]
      fun t ↦ partialDeriv 0 φ₁.1 (pt1D t) := by
    rw [h1ZeroDeriv1D_embedC1c]; exact MemLp.coeFn_toLp _
  refine ⟨Lp.ext ?_, Lp.ext ?_, Lp.ext ?_⟩
  · change (h1ZeroVal a b (embedC1cH1Zero a b (tensorC1cFun a b φ₀ φ₁)) : BoxSpace 1 → ℝ) =ᵐ[_] _
    rw [h1ZeroVal_embedC1cH1Zero]
    filter_upwards [(memLp_box_of_continuous a b
        (c1c_contDiff (tensorC1cFun a b φ₀ φ₁)).continuous).coeFn_toLp,
      l2Tensor2D_coeFn a b _ _, hq0.ae_eq_comp hv0, hq1.ae_eq_comp hv1] with x hx ht h0 h1
    have h0' : (h1ZeroVal1D (a 0) (b 0) u0 : ℝ → ℝ) (x 0) = φ₀.1 (pt1D (x 0)) := h0
    have h1' : (h1ZeroVal1D (a 1) (b 1) u1 : ℝ → ℝ) (x 1) = φ₁.1 (pt1D (x 1)) := h1
    rw [hx, ht, h0', h1']; rfl
  · change (h1ZeroGrad a b 0 (embedC1cH1Zero a b (tensorC1cFun a b φ₀ φ₁)) : BoxSpace 1 → ℝ) =ᵐ[_] _
    rw [h1ZeroGrad_embedC1cH1Zero]
    filter_upwards [(memLp_box_of_continuous a b
        (continuous_partialDeriv (i := 0) (c1c_contDiff (tensorC1cFun a b φ₀ φ₁)))).coeFn_toLp,
      l2Tensor2D_coeFn a b _ _, hq0.ae_eq_comp hd0, hq1.ae_eq_comp hv1] with x hx ht h0 h1
    have h0' : (h1ZeroDeriv1D (a 0) (b 0) u0 : ℝ → ℝ) (x 0) = partialDeriv 0 φ₀.1 (pt1D (x 0)) := h0
    have h1' : (h1ZeroVal1D (a 1) (b 1) u1 : ℝ → ℝ) (x 1) = φ₁.1 (pt1D (x 1)) := h1
    rw [hx, ht, h0', h1']
    exact (partialDeriv_tensorC1cFun a b φ₀ φ₁ x).1
  · change (h1ZeroGrad a b 1 (embedC1cH1Zero a b (tensorC1cFun a b φ₀ φ₁)) : BoxSpace 1 → ℝ) =ᵐ[_] _
    rw [h1ZeroGrad_embedC1cH1Zero]
    filter_upwards [(memLp_box_of_continuous a b
        (continuous_partialDeriv (i := 1) (c1c_contDiff (tensorC1cFun a b φ₀ φ₁)))).coeFn_toLp,
      l2Tensor2D_coeFn a b _ _, hq0.ae_eq_comp hv0, hq1.ae_eq_comp hd1] with x hx ht h0 h1
    have h0' : (h1ZeroVal1D (a 0) (b 0) u0 : ℝ → ℝ) (x 0) = φ₀.1 (pt1D (x 0)) := h0
    have h1' : (h1ZeroDeriv1D (a 1) (b 1) u1 : ℝ → ℝ) (x 1) = partialDeriv 0 φ₁.1 (pt1D (x 1)) := h1
    rw [hx, ht, h0', h1']
    exact (partialDeriv_tensorC1cFun a b φ₀ φ₁ x).2

private lemma tensor_sq_le (v0 d0 v1 d1 : ℝ) :
    (v0 * v1) ^ 2 + ((d0 * v1) ^ 2 + (v0 * d1) ^ 2) ≤ (v0 ^ 2 + d0 ^ 2) * (v1 ^ 2 + d1 ^ 2) := by
  nlinarith [sq_nonneg (d0 * d1)]

private lemma tensor_norm_le_of_components (w : BoxH1Zero a b)
    (u0 : BoxH1Zero1D (a 0) (b 0)) (u1 : BoxH1Zero1D (a 1) (b 1))
    (hv : h1ZeroVal a b w =
      l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1))
    (hg0 : h1ZeroGrad a b 0 w =
      l2Tensor2D a b (h1ZeroDeriv1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1))
    (hg1 : h1ZeroGrad a b 1 w =
      l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroDeriv1D (a 1) (b 1) u1)) :
    ‖w‖ ≤ ‖u0‖ * ‖u1‖ := by
  refine (sq_le_sq₀ (norm_nonneg w) (mul_nonneg (norm_nonneg u0) (norm_nonneg u1))).mp ?_
  have hsq_w : ‖w‖ ^ 2 = ‖h1ZeroVal a b w‖ ^ 2 +
      (‖h1ZeroGrad a b 0 w‖ ^ 2 + ‖h1ZeroGrad a b 1 w‖ ^ 2) := by
    rw [boxH1Zero_norm_sq, Fin.sum_univ_two]
  have hsq_0 : ‖u0‖ ^ 2 =
      ‖h1ZeroVal1D (a 0) (b 0) u0‖ ^ 2 + ‖h1ZeroDeriv1D (a 0) (b 0) u0‖ ^ 2 := by
    rw [h1ZeroVal1D_norm, h1ZeroDeriv1D_norm, boxH1Zero_norm_sq, Fin.sum_univ_one]
  have hsq_1 : ‖u1‖ ^ 2 =
      ‖h1ZeroVal1D (a 1) (b 1) u1‖ ^ 2 + ‖h1ZeroDeriv1D (a 1) (b 1) u1‖ ^ 2 := by
    rw [h1ZeroVal1D_norm, h1ZeroDeriv1D_norm, boxH1Zero_norm_sq, Fin.sum_univ_one]
  rw [hsq_w, hv, hg0, hg1, norm_l2Tensor2D, norm_l2Tensor2D, norm_l2Tensor2D,
    mul_pow ‖u0‖ ‖u1‖ 2, hsq_0, hsq_1]
  exact tensor_sq_le _ _ _ _

lemma tensorC1c_norm_le
    (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0)))
    (φ₁ : c1cSubmodule (const1 (a 1)) (const1 (b 1))) :
    ‖embedC1cH1Zero a b (tensorC1cFun a b φ₀ φ₁)‖ ≤
      ‖embedC1cH1Zero (const1 (a 0)) (const1 (b 0)) φ₀‖ *
        ‖embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁‖ := by
  obtain ⟨hv, hg0, hg1⟩ := tensorC1c_components a b φ₀ φ₁
  exact tensor_norm_le_of_components a b _ _ _ hv hg0 hg1

/-- Linear map on `c1c` producing the tensor product inside `BoxH1Zero a b`. -/
def tensorC1cLinear (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0))) :
    c1cSubmodule (const1 (a 1)) (const1 (b 1)) →ₗ[ℝ] BoxH1Zero a b where
  toFun φ₁ := embedC1cH1Zero a b (tensorC1cFun a b φ₀ φ₁)
  map_add' φ₁ ψ₁ := by
    have heq : tensorC1cFun a b φ₀ (φ₁ + ψ₁) =
        tensorC1cFun a b φ₀ φ₁ + tensorC1cFun a b φ₀ ψ₁ := by
      ext x; simp [tensorC1cFun, mul_add]
    rw [heq, map_add]
  map_smul' c φ₁ := by
    have heq : tensorC1cFun a b φ₀ (c • φ₁) = c • tensorC1cFun a b φ₀ φ₁ := by
      ext x; simp [tensorC1cFun]; ring
    rw [heq, map_smul]; rfl

/-- Partial extension of `tensorC1cLinear` to `BoxH1Zero1D (a 1) (b 1)`. -/
def tensorLeftC1c (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0))) :
    BoxH1Zero1D (a 1) (b 1) →L[ℝ] BoxH1Zero a b :=
  (tensorC1cLinear a b φ₀).extendOfNorm (embedC1cH1Zero (const1 (a 1)) (const1 (b 1)))

lemma tensorLeftC1c_eq (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0)))
    (φ₁ : c1cSubmodule (const1 (a 1)) (const1 (b 1))) :
    tensorLeftC1c a b φ₀ (embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁) =
      embedC1cH1Zero a b (tensorC1cFun a b φ₀ φ₁) :=
  (tensorC1cLinear a b φ₀).extendOfNorm_eq (denseRange_embedC1cH1Zero _ _)
    ⟨‖embedC1cH1Zero (const1 (a 0)) (const1 (b 0)) φ₀‖, tensorC1c_norm_le a b φ₀⟩ φ₁

lemma tensorLeftC1c_norm_le (φ₀ : c1cSubmodule (const1 (a 0)) (const1 (b 0))) :
    ‖tensorLeftC1c a b φ₀‖ ≤ ‖embedC1cH1Zero (const1 (a 0)) (const1 (b 0)) φ₀‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u1 ↦ ?_
  have hcl : IsClosed {v : BoxH1Zero1D (a 1) (b 1) |
      ‖tensorLeftC1c a b φ₀ v‖ ≤ ‖embedC1cH1Zero (const1 (a 0)) (const1 (b 0)) φ₀‖ * ‖v‖} :=
    isClosed_le (tensorLeftC1c a b φ₀).continuous.norm
      (continuous_const.mul continuous_norm)
  refine (denseRange_embedC1cH1Zero _ _).induction_on u1 hcl fun φ₁ ↦ ?_
  rw [tensorLeftC1c_eq]
  exact tensorC1c_norm_le a b φ₀ φ₁

/-- Linear map on `c1c` producing the partially extended tensor operator. -/
def tensorLeftLinear :
    c1cSubmodule (const1 (a 0)) (const1 (b 0)) →ₗ[ℝ]
      (BoxH1Zero1D (a 1) (b 1) →L[ℝ] BoxH1Zero a b) where
  toFun := tensorLeftC1c a b
  map_add' φ₀ ψ₀ := by
    refine ContinuousLinearMap.ext fun u1 ↦ ?_
    have hcl : IsClosed {v : BoxH1Zero1D (a 1) (b 1) |
        tensorLeftC1c a b (φ₀ + ψ₀) v = tensorLeftC1c a b φ₀ v + tensorLeftC1c a b ψ₀ v} :=
      isClosed_eq (tensorLeftC1c a b _).continuous
        ((tensorLeftC1c a b _).continuous.add (tensorLeftC1c a b _).continuous)
    have hgen : ∀ φ₁, tensorLeftC1c a b (φ₀ + ψ₀)
          (embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁) =
        tensorLeftC1c a b φ₀ (embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁) +
          tensorLeftC1c a b ψ₀ (embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁) := fun φ₁ ↦ by
      rw [tensorLeftC1c_eq, tensorLeftC1c_eq, tensorLeftC1c_eq, ← map_add]
      congr 1; ext x; simp [tensorC1cFun, add_mul]
    exact DenseRange.induction_on (denseRange_embedC1cH1Zero (const1 (a 1)) (const1 (b 1)))
      (p := fun v : BoxH1Zero1D (a 1) (b 1) ↦
        tensorLeftC1c a b (φ₀ + ψ₀) v = tensorLeftC1c a b φ₀ v + tensorLeftC1c a b ψ₀ v)
      u1 hcl hgen
  map_smul' c φ₀ := by
    refine ContinuousLinearMap.ext fun u1 ↦ ?_
    have hcl : IsClosed {v : BoxH1Zero1D (a 1) (b 1) |
        tensorLeftC1c a b (c • φ₀) v = c • tensorLeftC1c a b φ₀ v} :=
      isClosed_eq (tensorLeftC1c a b _).continuous
        ((tensorLeftC1c a b _).continuous.const_smul c)
    have hgen : ∀ φ₁, tensorLeftC1c a b (c • φ₀)
          (embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁) =
        c • tensorLeftC1c a b φ₀ (embedC1cH1Zero (const1 (a 1)) (const1 (b 1)) φ₁) := fun φ₁ ↦ by
      rw [tensorLeftC1c_eq, tensorLeftC1c_eq, ← map_smul]
      congr 1; ext x; simp [tensorC1cFun]; ring
    exact DenseRange.induction_on (denseRange_embedC1cH1Zero (const1 (a 1)) (const1 (b 1)))
      (p := fun v : BoxH1Zero1D (a 1) (b 1) ↦
        tensorLeftC1c a b (c • φ₀) v = c • tensorLeftC1c a b φ₀ v)
      u1 hcl hgen

/-- Bounded bilinear tensor product `H¹₀(a₀, b₀) →L[ℝ] H¹₀(a₁, b₁) →L[ℝ] H¹₀((a₀, b₀)×(a₁, b₁))`
extending `(φ₀, φ₁) ↦ ((x₀, x₁) ↦ φ₀ x₀ * φ₁ x₁)`. -/
def tensorH1Zero :
    BoxH1Zero1D (a 0) (b 0) →L[ℝ] BoxH1Zero1D (a 1) (b 1) →L[ℝ] BoxH1Zero a b :=
  (tensorLeftLinear a b).extendOfNorm (embedC1cH1Zero (const1 (a 0)) (const1 (b 0)))

lemma tensorH1Zero_components (u0 : BoxH1Zero1D (a 0) (b 0)) (u1 : BoxH1Zero1D (a 1) (b 1)) :
    h1ZeroVal a b (tensorH1Zero a b u0 u1) =
      l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1) ∧
    h1ZeroGrad a b 0 (tensorH1Zero a b u0 u1) =
      l2Tensor2D a b (h1ZeroDeriv1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1) ∧
    h1ZeroGrad a b 1 (tensorH1Zero a b u0 u1) =
      l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroDeriv1D (a 1) (b 1) u1) := by
  have heq_c1c : ∀ φ₀, tensorH1Zero a b (embedC1cH1Zero (const1 (a 0)) (const1 (b 0)) φ₀) =
      tensorLeftC1c a b φ₀ := fun φ₀ ↦
    LinearMap.extendOfNorm_eq (f := tensorLeftLinear a b) (denseRange_embedC1cH1Zero _ _)
      ⟨1, fun ψ ↦ by
        change ‖tensorLeftC1c a b ψ‖ ≤ 1 * ‖embedC1cH1Zero (const1 (a 0)) (const1 (b 0)) ψ‖
        rw [one_mul]
        exact tensorLeftC1c_norm_le a b ψ⟩ φ₀
  have h1 : ∀ u0 u1, h1ZeroVal a b (tensorH1Zero a b u0 u1) =
      l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1) := by
    intro v0 v1
    have hcl0 : IsClosed {w0 : BoxH1Zero1D (a 0) (b 0) |
        h1ZeroVal a b (tensorH1Zero a b w0 v1) =
          l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) w0) (h1ZeroVal1D (a 1) (b 1) v1)} :=
      isClosed_eq
        ((h1ZeroVal a b).continuous.comp
          ((ContinuousLinearMap.apply ℝ (BoxH1Zero a b) v1).continuous.comp
            (tensorH1Zero a b).continuous))
        (((ContinuousLinearMap.apply ℝ _ (h1ZeroVal1D (a 1) (b 1) v1)).continuous.comp
          (l2Tensor2D a b).continuous).comp (h1ZeroVal1D (a 0) (b 0)).continuous)
    refine (denseRange_embedC1cH1Zero _ _).induction_on v0 hcl0 fun φ₀ ↦ ?_
    have hcl1 : IsClosed {w1 : BoxH1Zero1D (a 1) (b 1) |
        h1ZeroVal a b (tensorH1Zero a b (embedC1cH1Zero _ _ φ₀) w1) =
          l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) (embedC1cH1Zero _ _ φ₀))
            (h1ZeroVal1D (a 1) (b 1) w1)} :=
      isClosed_eq
        ((h1ZeroVal a b).continuous.comp (tensorH1Zero a b (embedC1cH1Zero _ _ φ₀)).continuous)
        ((l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) (embedC1cH1Zero _ _ φ₀))).continuous.comp
          (h1ZeroVal1D (a 1) (b 1)).continuous)
    refine (denseRange_embedC1cH1Zero _ _).induction_on v1 hcl1 fun φ₁ ↦ ?_
    rw [heq_c1c, tensorLeftC1c_eq]
    exact (tensorC1c_components a b φ₀ φ₁).1
  have h2 : ∀ u0 u1, h1ZeroGrad a b 0 (tensorH1Zero a b u0 u1) =
      l2Tensor2D a b (h1ZeroDeriv1D (a 0) (b 0) u0) (h1ZeroVal1D (a 1) (b 1) u1) := by
    intro v0 v1
    have hcl0 : IsClosed {w0 : BoxH1Zero1D (a 0) (b 0) |
        h1ZeroGrad a b 0 (tensorH1Zero a b w0 v1) =
          l2Tensor2D a b (h1ZeroDeriv1D (a 0) (b 0) w0) (h1ZeroVal1D (a 1) (b 1) v1)} :=
      isClosed_eq
        ((h1ZeroGrad a b 0).continuous.comp
          ((ContinuousLinearMap.apply ℝ (BoxH1Zero a b) v1).continuous.comp
            (tensorH1Zero a b).continuous))
        (((ContinuousLinearMap.apply ℝ _ (h1ZeroVal1D (a 1) (b 1) v1)).continuous.comp
          (l2Tensor2D a b).continuous).comp (h1ZeroDeriv1D (a 0) (b 0)).continuous)
    refine (denseRange_embedC1cH1Zero _ _).induction_on v0 hcl0 fun φ₀ ↦ ?_
    have hcl1 : IsClosed {w1 : BoxH1Zero1D (a 1) (b 1) |
        h1ZeroGrad a b 0 (tensorH1Zero a b (embedC1cH1Zero _ _ φ₀) w1) =
          l2Tensor2D a b (h1ZeroDeriv1D (a 0) (b 0) (embedC1cH1Zero _ _ φ₀))
            (h1ZeroVal1D (a 1) (b 1) w1)} :=
      isClosed_eq
        ((h1ZeroGrad a b 0).continuous.comp (tensorH1Zero a b (embedC1cH1Zero _ _ φ₀)).continuous)
        ((l2Tensor2D a b (h1ZeroDeriv1D (a 0) (b 0) (embedC1cH1Zero _ _ φ₀))).continuous.comp
          (h1ZeroVal1D (a 1) (b 1)).continuous)
    refine (denseRange_embedC1cH1Zero _ _).induction_on v1 hcl1 fun φ₁ ↦ ?_
    rw [heq_c1c, tensorLeftC1c_eq]
    exact (tensorC1c_components a b φ₀ φ₁).2.1
  have h3 : ∀ u0 u1, h1ZeroGrad a b 1 (tensorH1Zero a b u0 u1) =
      l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) u0) (h1ZeroDeriv1D (a 1) (b 1) u1) := by
    intro v0 v1
    have hcl0 : IsClosed {w0 : BoxH1Zero1D (a 0) (b 0) |
        h1ZeroGrad a b 1 (tensorH1Zero a b w0 v1) =
          l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) w0) (h1ZeroDeriv1D (a 1) (b 1) v1)} :=
      isClosed_eq
        ((h1ZeroGrad a b 1).continuous.comp
          ((ContinuousLinearMap.apply ℝ (BoxH1Zero a b) v1).continuous.comp
            (tensorH1Zero a b).continuous))
        (((ContinuousLinearMap.apply ℝ _ (h1ZeroDeriv1D (a 1) (b 1) v1)).continuous.comp
          (l2Tensor2D a b).continuous).comp (h1ZeroVal1D (a 0) (b 0)).continuous)
    refine (denseRange_embedC1cH1Zero _ _).induction_on v0 hcl0 fun φ₀ ↦ ?_
    have hcl1 : IsClosed {w1 : BoxH1Zero1D (a 1) (b 1) |
        h1ZeroGrad a b 1 (tensorH1Zero a b (embedC1cH1Zero _ _ φ₀) w1) =
          l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) (embedC1cH1Zero _ _ φ₀))
            (h1ZeroDeriv1D (a 1) (b 1) w1)} :=
      isClosed_eq
        ((h1ZeroGrad a b 1).continuous.comp (tensorH1Zero a b (embedC1cH1Zero _ _ φ₀)).continuous)
        ((l2Tensor2D a b (h1ZeroVal1D (a 0) (b 0) (embedC1cH1Zero _ _ φ₀))).continuous.comp
          (h1ZeroDeriv1D (a 1) (b 1)).continuous)
    refine (denseRange_embedC1cH1Zero _ _).induction_on v1 hcl1 fun φ₁ ↦ ?_
    rw [heq_c1c, tensorLeftC1c_eq]
    exact (tensorC1c_components a b φ₀ φ₁).2.2
  exact ⟨h1 u0 u1, h2 u0 u1, h3 u0 u1⟩

end Box2DTensor

section Q1BasisAndSpace

variable (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)

/-- Interior grid node in `BoxSpace 1` indexed by `idx : Fin (N 0) × Fin (N 1)`. -/
def q1Node2D (N : Fin 2 → ℕ) (idx : Fin (N 0) × Fin (N 1)) : BoxSpace 1 :=
  prodToBox1 (p1Node (a 0) (b 0) (N 0) (idx.1.1 + 1), p1Node (a 1) (b 1) (N 1) (idx.2.1 + 1))

/-- Concrete 2D bilinear `Q1` hat function in `BoxH1Zero a b` at interior node `idx`. -/
def q1Hat2D (N : Fin 2 → ℕ) (idx : Fin (N 0) × Fin (N 1)) : BoxH1Zero a b :=
  tensorH1Zero a b
    (p1Hat (a 0) (b 0) (hab 0) (N 0) idx.1)
    (p1Hat (a 1) (b 1) (hab 1) (N 1) idx.2)

/-- Concrete 2D `Q1` Dirichlet finite element subspace `V_h ⊂ BoxH1Zero a b`. -/
def q1Space2D (N : Fin 2 → ℕ) : Submodule ℝ (BoxH1Zero a b) :=
  Submodule.span ℝ (Set.range (q1Hat2D a b hab N))

instance q1Space2D_finiteDimensional (N : Fin 2 → ℕ) :
    FiniteDimensional ℝ (q1Space2D a b hab N) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance q1Space2D_completeSpace (N : Fin 2 → ℕ) :
    CompleteSpace (q1Space2D a b hab N) :=
  FiniteDimensional.complete ℝ (q1Space2D a b hab N)

private lemma tensorH1Zero_mem_q1Space2D (N : Fin 2 → ℕ)
    {u0 : BoxH1Zero1D (a 0) (b 0)} (hu0 : u0 ∈ p1Space (a 0) (b 0) (hab 0) (N 0))
    {u1 : BoxH1Zero1D (a 1) (b 1)} (hu1 : u1 ∈ p1Space (a 1) (b 1) (hab 1) (N 1)) :
    tensorH1Zero a b u0 u1 ∈ q1Space2D a b hab N := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu0
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu1
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy; rw [map_add, add_apply]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul, smul_apply]; exact Submodule.smul_mem _ c hx

/-- **Dyadic nestedness of 2D `Q1` finite element spaces**: halving the mesh size in each
coordinate direction produces nested conforming subspaces `V_{h_k} ≤ V_{h_{k+1}}`. -/
@[main_result, folklore]
theorem q1Space2D_dyadic_nested (k : Fin 2 → ℕ) :
    q1Space2D a b hab (fun j ↦ 2 ^ (k j + 1) - 1) ≤
      q1Space2D a b hab (fun j ↦ 2 ^ (k j + 2) - 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨idx, rfl⟩
  have h0 : p1Hat (a 0) (b 0) (hab 0) (2 ^ (k 0 + 1) - 1) idx.1 ∈
      p1Space (a 0) (b 0) (hab 0) (2 ^ (k 0 + 2) - 1) :=
    p1Space_dyadic_nested (hab 0) (k 0) (Submodule.subset_span ⟨idx.1, rfl⟩)
  have h1 : p1Hat (a 1) (b 1) (hab 1) (2 ^ (k 1 + 1) - 1) idx.2 ∈
      p1Space (a 1) (b 1) (hab 1) (2 ^ (k 1 + 2) - 1) :=
    p1Space_dyadic_nested (hab 1) (k 1) (Submodule.subset_span ⟨idx.2, rfl⟩)
  exact tensorH1Zero_mem_q1Space2D a b hab (fun j ↦ 2 ^ (k j + 2) - 1) h0 h1

/-- Nodal `Q1` bilinear interpolant `I_h u ∈ q1Space2D a b hab N`
of a function `u : BoxSpace 1 → ℝ`. -/
def q1Interpolant2D (N : Fin 2 → ℕ) (u : BoxSpace 1 → ℝ) : q1Space2D a b hab N :=
  ⟨∑ idx : Fin (N 0) × Fin (N 1), u (q1Node2D a b N idx) • q1Hat2D a b hab N idx,
    Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)⟩

/-- Pointwise bilinear `Q1` interpolant formula on `ℝ²`. -/
def q1Interpolant2DFun (N : Fin 2 → ℕ) (u : BoxSpace 1 → ℝ) (x : BoxSpace 1) : ℝ :=
  ∑ idx : Fin (N 0) × Fin (N 1),
    u (q1Node2D a b N idx) *
      (p1HatFun (a 0) (b 0) (N 0) idx.1 (x 0) * p1HatFun (a 1) (b 1) (N 1) idx.2 (x 1))

private lemma q1Interpolant2D_grad_ae (N : Fin 2 → ℕ) (u : BoxSpace 1 → ℝ) :
    (h1ZeroGrad a b 0 (q1Interpolant2D a b hab N u : BoxH1Zero a b) : BoxSpace 1 → ℝ)
      =ᵐ[boxMeasure a b]
      (fun x ↦ ∑ idx : Fin (N 0) × Fin (N 1),
        u (q1Node2D a b N idx) *
          (p1HatDerivFun (a 0) (b 0) (N 0) idx.1 (x 0) *
            p1HatFun (a 1) (b 1) (N 1) idx.2 (x 1))) ∧
    (h1ZeroGrad a b 1 (q1Interpolant2D a b hab N u : BoxH1Zero a b) : BoxSpace 1 → ℝ)
      =ᵐ[boxMeasure a b]
      (fun x ↦ ∑ idx : Fin (N 0) × Fin (N 1),
        u (q1Node2D a b N idx) *
          (p1HatFun (a 0) (b 0) (N 0) idx.1 (x 0) *
            p1HatDerivFun (a 1) (b 1) (N 1) idx.2 (x 1))) := by
  have hq0 := qmp_coord0 a b
  have hq1 := qmp_coord1 a b
  have hsum_ae : ∀ {ι : Type} (s : Finset ι) (f : ι → Lp ℝ 2 (boxMeasure a b)),
      ((∑ i ∈ s, f i : Lp ℝ 2 (boxMeasure a b)) : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b]
        fun x ↦ ∑ i ∈ s, (f i : BoxSpace 1 → ℝ) x := by
    intro ι s f
    classical
    induction s using Finset.induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (boxMeasure a b)] with x hx
      simpa using hx
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (f k) (∑ i ∈ s, f i), ih] with x hadd hsum
      simp only [Finset.sum_insert hk, Pi.add_apply] at hadd ⊢
      rw [hadd, hsum]
  constructor
  · change (h1ZeroGrad a b 0 (∑ idx, u (q1Node2D a b N idx) • q1Hat2D a b hab N idx) :
      BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] _
    rw [map_sum]
    have hterm : ∀ idx : Fin (N 0) × Fin (N 1),
        (h1ZeroGrad a b 0 (u (q1Node2D a b N idx) • q1Hat2D a b hab N idx) : BoxSpace 1 → ℝ)
          =ᵐ[boxMeasure a b]
          fun x ↦ u (q1Node2D a b N idx) *
            (p1HatDerivFun (a 0) (b 0) (N 0) idx.1 (x 0) *
              p1HatFun (a 1) (b 1) (N 1) idx.2 (x 1)) := by
      intro idx
      rw [map_smul]
      have hg := (tensorH1Zero_components a b
        (p1Hat (a 0) (b 0) (hab 0) (N 0) idx.1)
        (p1Hat (a 1) (b 1) (hab 1) (N 1) idx.2)).2.1
      change ((u (q1Node2D a b N idx) • h1ZeroGrad a b 0 (q1Hat2D a b hab N idx) :
        Lp ℝ 2 (boxMeasure a b)) : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] _
      rw [q1Hat2D, hg]
      filter_upwards [Lp.coeFn_smul (u (q1Node2D a b N idx))
          (l2Tensor2D a b
            (h1ZeroDeriv1D (a 0) (b 0) (p1Hat (a 0) (b 0) (hab 0) (N 0) idx.1))
            (h1ZeroVal1D (a 1) (b 1) (p1Hat (a 1) (b 1) (hab 1) (N 1) idx.2))),
        l2Tensor2D_coeFn a b _ _,
        hq0.ae_eq_comp (p1Hat_deriv_ae (hab 0) (N 0) idx.1),
        hq1.ae_eq_comp (p1Hat_val_ae (hab 1) (N 1) idx.2)] with x hsm ht hd hv
      have hd' : (h1ZeroDeriv1D (a 0) (b 0) (p1Hat (a 0) (b 0) (hab 0) (N 0) idx.1) :
          ℝ → ℝ) (x 0) = p1HatDerivFun (a 0) (b 0) (N 0) idx.1 (x 0) := hd
      have hv' : (h1ZeroVal1D (a 1) (b 1) (p1Hat (a 1) (b 1) (hab 1) (N 1) idx.2) :
          ℝ → ℝ) (x 1) = p1HatFun (a 1) (b 1) (N 1) idx.2 (x 1) := hv
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, ht, hd', hv']
    filter_upwards [hsum_ae (ι := Fin (N 0) × Fin (N 1)) Finset.univ
        (fun i ↦ h1ZeroGrad a b 0 (u (q1Node2D a b N i) • q1Hat2D a b hab N i)),
      ae_all_iff.mpr hterm] with x hx hall
    rw [hx]; exact Finset.sum_congr rfl fun idx _ ↦ hall idx
  · change (h1ZeroGrad a b 1 (∑ idx, u (q1Node2D a b N idx) • q1Hat2D a b hab N idx) :
      BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] _
    rw [map_sum]
    have hterm : ∀ idx : Fin (N 0) × Fin (N 1),
        (h1ZeroGrad a b 1 (u (q1Node2D a b N idx) • q1Hat2D a b hab N idx) : BoxSpace 1 → ℝ)
          =ᵐ[boxMeasure a b]
          fun x ↦ u (q1Node2D a b N idx) *
            (p1HatFun (a 0) (b 0) (N 0) idx.1 (x 0) *
              p1HatDerivFun (a 1) (b 1) (N 1) idx.2 (x 1)) := by
      intro idx
      rw [map_smul]
      have hg := (tensorH1Zero_components a b
        (p1Hat (a 0) (b 0) (hab 0) (N 0) idx.1)
        (p1Hat (a 1) (b 1) (hab 1) (N 1) idx.2)).2.2
      change ((u (q1Node2D a b N idx) • h1ZeroGrad a b 1 (q1Hat2D a b hab N idx) :
        Lp ℝ 2 (boxMeasure a b)) : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] _
      rw [q1Hat2D, hg]
      filter_upwards [Lp.coeFn_smul (u (q1Node2D a b N idx))
          (l2Tensor2D a b
            (h1ZeroVal1D (a 0) (b 0) (p1Hat (a 0) (b 0) (hab 0) (N 0) idx.1))
            (h1ZeroDeriv1D (a 1) (b 1) (p1Hat (a 1) (b 1) (hab 1) (N 1) idx.2))),
        l2Tensor2D_coeFn a b _ _,
        hq0.ae_eq_comp (p1Hat_val_ae (hab 0) (N 0) idx.1),
        hq1.ae_eq_comp (p1Hat_deriv_ae (hab 1) (N 1) idx.2)] with x hsm ht hv hd
      have hv' : (h1ZeroVal1D (a 0) (b 0) (p1Hat (a 0) (b 0) (hab 0) (N 0) idx.1) :
          ℝ → ℝ) (x 0) = p1HatFun (a 0) (b 0) (N 0) idx.1 (x 0) := hv
      have hd' : (h1ZeroDeriv1D (a 1) (b 1) (p1Hat (a 1) (b 1) (hab 1) (N 1) idx.2) :
          ℝ → ℝ) (x 1) = p1HatDerivFun (a 1) (b 1) (N 1) idx.2 (x 1) := hd
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, ht, hv', hd']
    filter_upwards [hsum_ae (ι := Fin (N 0) × Fin (N 1)) Finset.univ
        (fun i ↦ h1ZeroGrad a b 1 (u (q1Node2D a b N i) • q1Hat2D a b hab N i)),
      ae_all_iff.mpr hterm] with x hx hall
    rw [hx]; exact Finset.sum_congr rfl fun idx _ ↦ hall idx

end Q1BasisAndSpace

section Q1InterpolationError

/-- 1D cell-average approximation bound:
`|g x - (β - α)⁻¹ ∫_α^β g| ≤ ∫_α^β |g'|` for `g ∈ C¹([α, β])`, `x ∈ [α, β]`. -/
private lemma cell_avg_1d_err_le {α β : ℝ} (hαβ : α < β) {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ Icc α β, HasDerivAt g (g' s) s) (hg' : ContinuousOn g' (Icc α β))
    {x : ℝ} (hx : x ∈ Icc α β) :
    |g x - (β - α)⁻¹ * ∫ t in α..β, g t| ≤ ∫ s in α..β, |g' s| := by
  have hL : 0 < β - α := sub_pos.mpr hαβ
  have hcont_g : ContinuousOn g (Icc α β) := fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
  have hdiff_le : ∀ t ∈ Icc α β, |g x - g t| ≤ ∫ s in α..β, |g' s| := by
    intro t ht
    rcases le_total t x with htx | hxt
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g) (f' := g') (a := t) (b := x)
        (fun s hs ↦ hg s ⟨by rw [uIcc_of_le htx] at hs; linarith [hs.1, ht.1],
          by rw [uIcc_of_le htx] at hs; linarith [hs.2, hx.2]⟩)
        (hg'.mono (by rw [uIcc_of_le htx]; exact Set.Icc_subset_Icc ht.1 hx.2)).intervalIntegrable
      rw [← hftc]
      calc |∫ s in t..x, g' s|
          ≤ ∫ s in t..x, |g' s| := intervalIntegral.abs_integral_le_integral_abs htx
        _ ≤ ∫ s in α..β, |g' s| := by
            refine intervalIntegral.integral_mono_interval ht.1 htx hx.2 ?_
              (hg'.abs.intervalIntegrable_of_Icc hαβ.le)
            exact Eventually.of_forall fun _ ↦ abs_nonneg _
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g) (f' := g') (a := x) (b := t)
        (fun s hs ↦ hg s ⟨by rw [uIcc_of_le hxt] at hs; linarith [hs.1, hx.1],
          by rw [uIcc_of_le hxt] at hs; linarith [hs.2, ht.2]⟩)
        (hg'.mono (by rw [uIcc_of_le hxt]; exact Set.Icc_subset_Icc hx.1 ht.2)).intervalIntegrable
      rw [abs_sub_comm, ← hftc]
      calc |∫ s in x..t, g' s|
          ≤ ∫ s in x..t, |g' s| := intervalIntegral.abs_integral_le_integral_abs hxt
        _ ≤ ∫ s in α..β, |g' s| := by
            refine intervalIntegral.integral_mono_interval hx.1 hxt ht.2 ?_
              (hg'.abs.intervalIntegrable_of_Icc hαβ.le)
            exact Eventually.of_forall fun _ ↦ abs_nonneg _
  have heq : g x - (β - α)⁻¹ * ∫ t in α..β, g t =
      (β - α)⁻¹ * ∫ t in α..β, (g x - g t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hcont_g.intervalIntegrable_of_Icc hαβ.le),
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hL.ne']
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hL)]
  calc (β - α)⁻¹ * |∫ t in α..β, (g x - g t)|
      ≤ (β - α)⁻¹ * ∫ t in α..β, |g x - g t| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hαβ.le)
          (inv_nonneg.mpr hL.le)
    _ ≤ (β - α)⁻¹ * ∫ _ in α..β, (∫ s in α..β, |g' s|) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL.le)
        refine intervalIntegral.integral_mono_on hαβ.le
          ((continuousOn_const.sub hcont_g).abs.intervalIntegrable_of_Icc hαβ.le)
          intervalIntegrable_const hdiff_le
    _ = ∫ s in α..β, |g' s| := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hL.ne']

/-- 1D linear nodal interpolation error bound:
`|f x - ((1 - θ) f α + θ f β)| ≤ ∫_α^β |f'|` for `f ∈ C¹([α, β])`, `x ∈ [α, β]`,
`θ = (x - α) / (β - α)`. -/
private lemma linear_interp_1d_err_le {α β : ℝ} (hαβ : α < β) {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc α β, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Icc α β))
    {x : ℝ} (hx : x ∈ Icc α β) :
    let θ := (x - α) / (β - α)
    |f x - ((1 - θ) * f α + θ * f β)| ≤ ∫ s in α..β, |f' s| := by
  intro θ
  have hL : 0 < β - α := sub_pos.mpr hαβ
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) hL.le
  have hθ1 : θ ≤ 1 := (div_le_one hL).mpr (by linarith [hx.2])
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have h1θ1 : 1 - θ ≤ 1 := by linarith
  have hi_l : IntervalIntegrable f' volume α x :=
    (hf'.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have hi_r : IntervalIntegrable f' volume x β :=
    (hf'.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
  have hftc_l : ∫ s in α..x, f' s = f x - f α :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hf s (by rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩)) hi_l
  have hftc_r : ∫ s in x..β, f' s = f β - f x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hf s (by rw [uIcc_of_le hx.2] at hs; exact ⟨hx.1.trans hs.1, hs.2⟩)) hi_r
  have hsplit : f x - ((1 - θ) * f α + θ * f β) =
      (1 - θ) * (f x - f α) - θ * (f β - f x) := by ring
  rw [hsplit, ← hftc_l, ← hftc_r]
  calc |((1 - θ) * ∫ s in α..x, f' s) - θ * ∫ s in x..β, f' s|
      ≤ |(1 - θ) * ∫ s in α..x, f' s| + |θ * ∫ s in x..β, f' s| := abs_sub _ _
    _ = (1 - θ) * |∫ s in α..x, f' s| + θ * |∫ s in x..β, f' s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
    _ ≤ 1 * (∫ s in α..x, |f' s|) + 1 * (∫ s in x..β, |f' s|) :=
        add_le_add
          (mul_le_mul h1θ1 (intervalIntegral.abs_integral_le_integral_abs hx.1)
            (abs_nonneg _) zero_le_one)
          (mul_le_mul hθ1 (intervalIntegral.abs_integral_le_integral_abs hx.2)
            (abs_nonneg _) zero_le_one)
    _ = ∫ s in α..β, |f' s| := by
        rw [one_mul, one_mul]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hi_l.norm) (hi_r.norm)

/-- Squared `L²(Ω)` Frobenius norm of the Hessian `D² u` of a `C²` function on a 2D box:
`‖∂₀₀ u‖²_{L²} + 2 ‖∂₀₁ u‖²_{L²} + ‖∂₁₁ u‖²_{L²}`. -/
def hessianL2Sq (a b : Fin 2 → ℝ) (u : BoxSpace 1 → ℝ) : ℝ :=
  ∫ x in boxDomain a b,
    (partialDeriv 0 (partialDeriv 0 u) x ^ 2 +
      2 * partialDeriv 0 (partialDeriv 1 u) x ^ 2 +
      partialDeriv 1 (partialDeriv 1 u) x ^ 2)

/-- `L²(Ω)` Frobenius norm `‖D² u‖_{L²}` of the Hessian on a 2D box. -/
def hessianL2 (a b : Fin 2 → ℝ) (u : BoxSpace 1 → ℝ) : ℝ :=
  √(hessianL2Sq a b u)

/-- Explicit aspect-ratio-free `H¹` interpolation error constant for 2D `Q1` elements:
`C = √(2 * (1 + (b 0 - a 0)²))`. -/
def q1InterpConst (a b : Fin 2 → ℝ) : ℝ :=
  √(2 * (1 + (b 0 - a 0) ^ 2))

lemma q1InterpConst_nonneg (a b : Fin 2 → ℝ) : 0 ≤ q1InterpConst a b :=
  Real.sqrt_nonneg _

lemma continuous_partialDeriv_second {u : BoxSpace 1 → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u)
    (i j : Fin 2) : Continuous (partialDeriv i (partialDeriv j u)) := by
  have h1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv j u) := by
    have hf : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    exact hf.clm_apply contDiff_const
  exact continuous_partialDeriv h1

private lemma hasDerivAt_coord_slice {f : BoxSpace 1 → ℝ} (hf : ContDiff ℝ (1 : ℕ∞) f)
    (x0 x1 : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (prodToBox1 (s, x1))) (partialDeriv 0 f (prodToBox1 (x0, x1))) x0 ∧
    HasDerivAt (fun t : ℝ ↦ f (prodToBox1 (x0, t)))
      (partialDeriv 1 f (prodToBox1 (x0, x1))) x1 := by
  constructor
  · have hline : HasDerivAt (fun s : ℝ ↦ prodToBox1 (s, x1)) (EuclideanSpace.single 0 1) x0 := by
      have heq : (fun s : ℝ ↦ prodToBox1 (s, x1)) =
          fun s : ℝ ↦ prodToBox1 (0, x1) + s • EuclideanSpace.single 0 1 := by
        ext s i; fin_cases i <;> simp [prodToBox1]
      rw [heq]
      simpa using
        ((hasDerivAt_id x0).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add
          (prodToBox1 (0, x1))
    simpa [partialDeriv, Function.comp_def] using
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x0 hline
  · have hline : HasDerivAt (fun t : ℝ ↦ prodToBox1 (x0, t)) (EuclideanSpace.single 1 1) x1 := by
      have heq : (fun t : ℝ ↦ prodToBox1 (x0, t)) =
          fun t : ℝ ↦ prodToBox1 (x0, 0) + t • EuclideanSpace.single 1 1 := by
        ext t i; fin_cases i <;> simp [prodToBox1]
      rw [heq]
      simpa using
        ((hasDerivAt_id x1).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
          (prodToBox1 (x0, 0))
    simpa [partialDeriv, Function.comp_def] using
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x1 hline

private lemma partialDeriv_comm_c2 {u : BoxSpace 1 → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u)
    (x : BoxSpace 1) :
    partialDeriv 0 (partialDeriv 1 u) x = partialDeriv 1 (partialDeriv 0 u) x := by
  have hsym := hu.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := x)
  have heq : ∀ i j : Fin 2,
      partialDeriv i (partialDeriv j u) x =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    unfold partialDeriv
    have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (by norm_num)).differentiable one_ne_zero x
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j 1)).hasFDerivAt.comp x hd.hasFDerivAt
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ (fderiv ℝ u)) x)
      (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv]; rfl
  rw [heq 0 1, heq 1 0]
  exact hsym.eq _ _

/-- Pointwise evaluation of the `x₀`- and `x₁`-derivatives of `q1Interpolant2DFun` inside a cell
`K = (x₀^i, x₀^{i+1}) × (x₁^j, x₁^{j+1})`. -/
private lemma q1_cell_grad_eq (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) (N : Fin 2 → ℕ)
    {u : BoxSpace 1 → ℝ} (hbd : ∀ x ∈ frontier (boxDomain a b), u x = 0)
    (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) {x0 x1 : ℝ}
    (hx0 : x0 ∈ Ioo (p1Node (a 0) (b 0) (N 0) i.1) (p1Node (a 0) (b 0) (N 0) (i.1 + 1)))
    (hx1 : x1 ∈ Ioo (p1Node (a 1) (b 1) (N 1) j.1) (p1Node (a 1) (b 1) (N 1) (j.1 + 1))) :
    let X0 := p1Node (a 0) (b 0) (N 0)
    let X1 := p1Node (a 1) (b 1) (N 1)
    let h0 := p1MeshSize (a 0) (b 0) (N 0)
    let h1 := p1MeshSize (a 1) (b 1) (N 1)
    let θ0 := (x0 - X0 i.1) / h0
    let θ1 := (x1 - X1 j.1) / h1
    (∑ idx : Fin (N 0) × Fin (N 1),
      u (q1Node2D a b N idx) *
        (p1HatDerivFun (a 0) (b 0) (N 0) idx.1 x0 * p1HatFun (a 1) (b 1) (N 1) idx.2 x1)) =
      (1 - θ1) * ((u (prodToBox1 (X0 (i.1 + 1), X1 j.1)) - u (prodToBox1 (X0 i.1, X1 j.1))) / h0) +
      θ1 * ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
        u (prodToBox1 (X0 i.1, X1 (j.1 + 1)))) / h0) ∧
    (∑ idx : Fin (N 0) × Fin (N 1),
      u (q1Node2D a b N idx) *
        (p1HatFun (a 0) (b 0) (N 0) idx.1 x0 * p1HatDerivFun (a 1) (b 1) (N 1) idx.2 x1)) =
      (1 - θ0) * ((u (prodToBox1 (X0 i.1, X1 (j.1 + 1))) - u (prodToBox1 (X0 i.1, X1 j.1))) / h1) +
      θ0 * ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
        u (prodToBox1 (X0 (i.1 + 1), X1 j.1))) / h1) := by
  intro X0 X1 h0 h1 θ0 θ1
  have hh0 : 0 < h0 := p1MeshSize_pos (hab 0) (N 0)
  have hh1 : 0 < h1 := p1MeshSize_pos (hab 1) (N 1)
  have hhat_cell : ∀ (α β : ℝ) (hαβ : α < β) (M : ℕ) (k : Fin (M + 1)) {t : ℝ},
      t ∈ Ioo (p1Node α β M k.1) (p1Node α β M (k.1 + 1)) →
      ∀ r : Fin M,
        p1HatFun α β M r t =
          (if r.1 + 1 = k.1 then 1 - (t - p1Node α β M k.1) / p1MeshSize α β M else 0) +
          (if r.1 = k.1 then (t - p1Node α β M k.1) / p1MeshSize α β M else 0) := by
    intro α β hαβ M k t ht r
    have hm : 0 < p1MeshSize α β M := p1MeshSize_pos hαβ M
    have hstep := p1Node_step α β M k.1
    unfold p1HatFun
    by_cases h1r : r.1 + 1 = k.1
    · have hne : r.1 ≠ k.1 := by omega
      have hnd : p1Node α β M (r.1 + 1) = p1Node α β M k.1 := congrArg (p1Node α β M) h1r
      have hpos : 0 ≤ t - p1Node α β M k.1 := by linarith [ht.1]
      have hle : (t - p1Node α β M k.1) / p1MeshSize α β M ≤ 1 :=
        (div_le_one hm).mpr (by linarith [ht.2])
      simp only [h1r, hne, ↓reduceIte, add_zero, abs_of_nonneg hpos]
      exact max_eq_right (by linarith)
    · by_cases h2r : r.1 = k.1
      · have hnd : p1Node α β M (r.1 + 1) = p1Node α β M (k.1 + 1) :=
          congrArg (p1Node α β M) (by omega)
        have hneg : t - p1Node α β M (k.1 + 1) ≤ 0 := by linarith [ht.2]
        have hsub : 1 - (p1Node α β M (k.1 + 1) - t) / p1MeshSize α β M =
            (t - p1Node α β M k.1) / p1MeshSize α β M := by
          have : p1Node α β M (k.1 + 1) - t = p1MeshSize α β M - (t - p1Node α β M k.1) := by
            linarith
          rw [this]; field_simp [hm.ne']; ring
        have hnn : 0 ≤ (t - p1Node α β M k.1) / p1MeshSize α β M :=
          div_nonneg (by linarith [ht.1]) hm.le
        rw [ite_eq_right h1r, ite_eq_left h2r, zero_add, hnd, abs_of_nonpos hneg, neg_sub, hsub]
        exact max_eq_right hnn
      · simp only [h1r, h2r, ↓reduceIte, add_zero]
        apply max_eq_left
        rw [sub_nonpos, le_div_iff₀ hm, one_mul]
        rcases lt_or_gt_of_ne (show r.1 + 1 ≠ k.1 from h1r) with hlt | hgt
        · have hle : p1Node α β M (r.1 + 2) ≤ p1Node α β M k.1 := p1Node_mono hαβ M (by omega)
          have hst := p1Node_step α β M (r.1 + 1)
          rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
        · have hge : p1Node α β M (k.1 + 1) ≤ p1Node α β M r.1 := p1Node_mono hαβ M (by omega)
          have hst := p1Node_step α β M r.1
          rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
  have hdrv_cell : ∀ (α β : ℝ) (hαβ : α < β) (M : ℕ) (k : Fin (M + 1)) {t : ℝ},
      t ∈ Ioo (p1Node α β M k.1) (p1Node α β M (k.1 + 1)) →
      ∀ r : Fin M,
        p1HatDerivFun α β M r t =
          (if r.1 = k.1 then (p1MeshSize α β M)⁻¹ else 0) +
          (if r.1 + 1 = k.1 then -(p1MeshSize α β M)⁻¹ else 0) := by
    intro α β hαβ M k t ht r
    unfold p1HatDerivFun
    by_cases h1r : r.1 = k.1
    · have h1m : p1Node α β M r.1 < t ∧ t < p1Node α β M (r.1 + 1) := by
        simpa [h1r] using ht
      have hne : r.1 + 1 ≠ k.1 := by omega
      rw [ite_eq_left h1m, ite_eq_left h1r, ite_eq_right hne, add_zero]
    · by_cases h2r : r.1 + 1 = k.1
      · have hnot1 : ¬ (p1Node α β M r.1 < t ∧ t < p1Node α β M (r.1 + 1)) := fun h ↦ by
          have : p1Node α β M (r.1 + 1) = p1Node α β M k.1 := congrArg (p1Node α β M) h2r
          linarith [h.2, ht.1]
        have h2m : p1Node α β M (r.1 + 1) < t ∧ t < p1Node α β M (r.1 + 2) := by
          have ha : p1Node α β M (r.1 + 1) = p1Node α β M k.1 := congrArg (p1Node α β M) h2r
          have hb : p1Node α β M (r.1 + 2) = p1Node α β M (k.1 + 1) :=
            congrArg (p1Node α β M) (by omega)
          rw [ha, hb]; exact ht
        rw [ite_eq_right hnot1, ite_eq_left h2m, ite_eq_right h1r, ite_eq_left h2r, zero_add]
      · have hnot1 : ¬ (p1Node α β M r.1 < t ∧ t < p1Node α β M (r.1 + 1)) := fun h ↦ by
          rcases lt_or_gt_of_ne h1r with hlt | hgt
          · have hle : p1Node α β M (r.1 + 1) ≤ p1Node α β M k.1 := p1Node_mono hαβ M (by omega)
            linarith [h.2, ht.1]
          · have hge : p1Node α β M (k.1 + 1) ≤ p1Node α β M r.1 := p1Node_mono hαβ M (by omega)
            linarith [h.1, ht.2]
        have hnot2 : ¬ (p1Node α β M (r.1 + 1) < t ∧ t < p1Node α β M (r.1 + 2)) := fun h ↦ by
          rcases lt_or_gt_of_ne h2r with hlt | hgt
          · have hle : p1Node α β M (r.1 + 2) ≤ p1Node α β M k.1 := p1Node_mono hαβ M (by omega)
            linarith [h.2, ht.1]
          · have hge : p1Node α β M (k.1 + 1) ≤ p1Node α β M (r.1 + 1) :=
              p1Node_mono hαβ M (by omega)
            linarith [h.1, ht.2]
        simp [hnot1, hnot2, h1r, h2r]
  have hsum_val1D : ∀ (α β : ℝ) (hαβ : α < β) (M : ℕ) (k : Fin (M + 1))
      (g : ℕ → ℝ) (hg0 : g 0 = 0) (hgM : g (M + 1) = 0) {t : ℝ},
      t ∈ Ioo (p1Node α β M k.1) (p1Node α β M (k.1 + 1)) →
      ∑ r : Fin M, g (r.1 + 1) * p1HatFun α β M r t =
        (1 - (t - p1Node α β M k.1) / p1MeshSize α β M) * g k.1 +
          ((t - p1Node α β M k.1) / p1MeshSize α β M) * g (k.1 + 1) := by
    intro α β hαβ M k g hg0 hgM t ht
    simp_rw [hhat_cell α β hαβ M k ht, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ r : Fin M, g (r.1 + 1) *
        (if r.1 + 1 = k.1 then 1 - (t - p1Node α β M k.1) / p1MeshSize α β M else 0) =
        (1 - (t - p1Node α β M k.1) / p1MeshSize α β M) * g k.1 := by
      by_cases hk0 : k.1 = 0
      · simp [hk0, hg0]
      · let r0 : Fin M := ⟨k.1 - 1, by omega⟩
        rw [Finset.sum_eq_single r0]
        · have : r0.1 + 1 = k.1 := by dsimp [r0]; omega
          simp [this]; ring
        · intro r _ hne
          have : r.1 + 1 ≠ k.1 := fun h ↦ hne (Fin.ext (by dsimp [r0]; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r0) h
    have hs2 : ∑ r : Fin M, g (r.1 + 1) *
        (if r.1 = k.1 then (t - p1Node α β M k.1) / p1MeshSize α β M else 0) =
        ((t - p1Node α β M k.1) / p1MeshSize α β M) * g (k.1 + 1) := by
      by_cases hkM : k.1 = M
      · rw [hkM, hgM, mul_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : r.1 ≠ M := by omega
        rw [ite_eq_right hne, mul_zero]
      · let r1 : Fin M := ⟨k.1, by omega⟩
        rw [Finset.sum_eq_single r1]
        · simp [r1]; ring
        · intro r _ hne
          have : r.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r1) h
    rw [hs1, hs2]
  have hsum_drv1D : ∀ (α β : ℝ) (hαβ : α < β) (M : ℕ) (k : Fin (M + 1))
      (g : ℕ → ℝ) (hg0 : g 0 = 0) (hgM : g (M + 1) = 0) {t : ℝ},
      t ∈ Ioo (p1Node α β M k.1) (p1Node α β M (k.1 + 1)) →
      ∑ r : Fin M, g (r.1 + 1) * p1HatDerivFun α β M r t =
        (g (k.1 + 1) - g k.1) / p1MeshSize α β M := by
    intro α β hαβ M k g hg0 hgM t ht
    simp_rw [hdrv_cell α β hαβ M k ht, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ r : Fin M, g (r.1 + 1) *
        (if r.1 = k.1 then (p1MeshSize α β M)⁻¹ else 0) =
        g (k.1 + 1) * (p1MeshSize α β M)⁻¹ := by
      by_cases hkM : k.1 = M
      · rw [hkM, hgM, zero_mul]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : r.1 ≠ M := by omega
        rw [ite_eq_right hne, mul_zero]
      · let r1 : Fin M := ⟨k.1, by omega⟩
        rw [Finset.sum_eq_single r1]
        · simp [r1]
        · intro r _ hne
          have : r.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r1) h
    have hs2 : ∑ r : Fin M, g (r.1 + 1) *
        (if r.1 + 1 = k.1 then -(p1MeshSize α β M)⁻¹ else 0) =
        -(g k.1 * (p1MeshSize α β M)⁻¹) := by
      by_cases hk0 : k.1 = 0
      · simp [hk0, hg0]
      · let r0 : Fin M := ⟨k.1 - 1, by omega⟩
        rw [Finset.sum_eq_single r0]
        · have : r0.1 + 1 = k.1 := by dsimp [r0]; omega
          simp [this]
        · intro r _ hne
          have : r.1 + 1 ≠ k.1 := fun h ↦ hne (Fin.ext (by dsimp [r0]; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r0) h
    rw [hs1, hs2]; ring
  have hbd_node : ∀ p q : ℕ, p ≤ N 0 + 1 → q ≤ N 1 + 1 →
      (p = 0 ∨ p = N 0 + 1 ∨ q = 0 ∨ q = N 1 + 1) →
      u (prodToBox1 (X0 p, X1 q)) = 0 := by
    intro p q hp hq hedge
    apply hbd
    have hcl : prodToBox1 (X0 p, X1 q) ∈ closure (boxDomain a b) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let c0 : ℝ := (a 0 + b 0) / 2
      let c1 : ℝ := (a 1 + b 1) / 2
      have hx0_mem : X0 p ∈ Icc (a 0) (b 0) := p1Node_mem_Icc (hab 0) (N 0) p hp
      have hx1_mem : X1 q ∈ Icc (a 1) (b 1) := p1Node_mem_Icc (hab 1) (N 1) q hq
      have hc0 : c0 ∈ Ioo (a 0) (b 0) :=
        ⟨by dsimp [c0]; linarith [hab 0], by dsimp [c0]; linarith [hab 0]⟩
      have hc1 : c1 ∈ Ioo (a 1) (b 1) :=
        ⟨by dsimp [c1]; linarith [hab 1], by dsimp [c1]; linarith [hab 1]⟩
      let d : ℝ := |c0 - X0 p| + |c1 - X1 q| + 1
      have hd : 0 < d := by positivity
      let t : ℝ := min (1 / 2) (ε / (2 * d))
      have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let y := prodToBox1 ((1 - t) * X0 p + t * c0, (1 - t) * X1 q + t * c1)
      refine ⟨y, ?_, ?_⟩
      · intro r; fin_cases r
        · change (1 - t) * X0 p + t * c0 ∈ Ioo (a 0) (b 0)
          exact ⟨by nlinarith [hx0_mem.1, hc0.1], by nlinarith [hx0_mem.2, hc0.2]⟩
        · change (1 - t) * X1 q + t * c1 ∈ Ioo (a 1) (b 1)
          exact ⟨by nlinarith [hx1_mem.1, hc1.1], by nlinarith [hx1_mem.2, hc1.2]⟩
      · rw [dist_eq_norm]
        have hdiff : ‖prodToBox1 (X0 p, X1 q) - y‖ ≤
            |t * (X0 p - c0)| + |t * (X1 q - c1)| := by
          refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change |X0 p - ((1 - t) * X0 p + t * c0)| ^ 2 +
            |X1 q - ((1 - t) * X1 q + t * c1)| ^ 2 ≤ _
          have h1 : X0 p - ((1 - t) * X0 p + t * c0) = t * (X0 p - c0) := by ring
          have h2 : X1 q - ((1 - t) * X1 q + t * c1) = t * (X1 q - c1) := by ring
          rw [h1, h2]
          nlinarith [abs_nonneg (t * (X0 p - c0)), abs_nonneg (t * (X1 q - c1))]
        have htd : t * d ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans_eq (by field_simp [hd.ne'])
        calc ‖prodToBox1 (X0 p, X1 q) - y‖
            ≤ t * |c0 - X0 p| + t * |c1 - X1 q| := by
              simpa [abs_mul, abs_of_pos ht0, abs_sub_comm] using hdiff
          _ < t * d := by dsimp [d]; nlinarith
          _ ≤ ε / 2 := htd
          _ < ε := half_lt_self hε
    refine ⟨hcl, fun hin ↦ ?_⟩
    have hmem : prodToBox1 (X0 p, X1 q) ∈ boxDomain a b := interior_subset hin
    rcases hedge with rfl | rfl | rfl | rfl
    · have := (hmem 0).1; simp [X0, p1Node_zero, prodToBox1] at this
    · have := (hmem 0).2; simp [X0, p1Node_last, prodToBox1] at this
    · have := (hmem 1).1; simp [X1, p1Node_zero, prodToBox1] at this
    · have := (hmem 1).2; simp [X1, p1Node_last, prodToBox1] at this
  have h0_zero : ∀ q ≤ N 1 + 1, u (prodToBox1 (X0 0, X1 q)) = 0 :=
    fun q hq ↦ hbd_node 0 q (Nat.zero_le _) hq (Or.inl rfl)
  have h0_last : ∀ q ≤ N 1 + 1, u (prodToBox1 (X0 (N 0 + 1), X1 q)) = 0 :=
    fun q hq ↦ hbd_node (N 0 + 1) q le_rfl hq (Or.inr (Or.inl rfl))
  have h1_zero : ∀ p ≤ N 0 + 1, u (prodToBox1 (X0 p, X1 0)) = 0 :=
    fun p hp ↦ hbd_node p 0 hp (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl)))
  have h1_last : ∀ p ≤ N 0 + 1, u (prodToBox1 (X0 p, X1 (N 1 + 1))) = 0 :=
    fun p hp ↦ hbd_node p (N 1 + 1) hp le_rfl (Or.inr (Or.inr (Or.inr rfl)))
  constructor
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ r0 : Fin (N 0),
        (∑ r1 : Fin (N 1), u (prodToBox1 (X0 (r0.1 + 1), X1 (r1.1 + 1))) *
            p1HatFun (a 1) (b 1) (N 1) r1 x1) =
          (1 - θ1) * u (prodToBox1 (X0 (r0.1 + 1), X1 j.1)) +
            θ1 * u (prodToBox1 (X0 (r0.1 + 1), X1 (j.1 + 1))) := fun r0 ↦
      hsum_val1D (a 1) (b 1) (hab 1) (N 1) j
        (fun q ↦ u (prodToBox1 (X0 (r0.1 + 1), X1 q)))
        (h1_zero (r0.1 + 1) (by omega)) (h1_last (r0.1 + 1) (by omega)) hx1
    have hfac : (∑ r0 : Fin (N 0),
        (∑ r1 : Fin (N 1), u (q1Node2D a b N (r0, r1)) *
          (p1HatDerivFun (a 0) (b 0) (N 0) r0 x0 * p1HatFun (a 1) (b 1) (N 1) r1 x1))) =
      ∑ r0 : Fin (N 0),
        ((∑ r1 : Fin (N 1), u (prodToBox1 (X0 (r0.1 + 1), X1 (r1.1 + 1))) *
          p1HatFun (a 1) (b 1) (N 1) r1 x1) * p1HatDerivFun (a 0) (b 0) (N 0) r0 x0) := by
      refine Finset.sum_congr rfl fun r0 _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r1 _ ↦ by dsimp [q1Node2D]; ring
    rw [hfac]
    simp_rw [hinner]
    have h := hsum_drv1D (a 0) (b 0) (hab 0) (N 0) i
      (fun p ↦ (1 - θ1) * u (prodToBox1 (X0 p, X1 j.1)) +
        θ1 * u (prodToBox1 (X0 p, X1 (j.1 + 1))))
      (by rw [h0_zero j.1 (by omega), h0_zero (j.1 + 1) (by omega)]; ring)
      (by rw [h0_last j.1 (by omega), h0_last (j.1 + 1) (by omega)]; ring) hx0
    rw [h]; ring
  · rw [Fintype.sum_prod_type_right]
    have hinner : ∀ r1 : Fin (N 1),
        (∑ r0 : Fin (N 0), u (prodToBox1 (X0 (r0.1 + 1), X1 (r1.1 + 1))) *
            p1HatFun (a 0) (b 0) (N 0) r0 x0) =
          (1 - θ0) * u (prodToBox1 (X0 i.1, X1 (r1.1 + 1))) +
            θ0 * u (prodToBox1 (X0 (i.1 + 1), X1 (r1.1 + 1))) := fun r1 ↦
      hsum_val1D (a 0) (b 0) (hab 0) (N 0) i
        (fun p ↦ u (prodToBox1 (X0 p, X1 (r1.1 + 1))))
        (h0_zero (r1.1 + 1) (by omega)) (h0_last (r1.1 + 1) (by omega)) hx0
    have hfac : (∑ r1 : Fin (N 1),
        (∑ r0 : Fin (N 0), u (q1Node2D a b N (r0, r1)) *
          (p1HatFun (a 0) (b 0) (N 0) r0 x0 * p1HatDerivFun (a 1) (b 1) (N 1) r1 x1))) =
      ∑ r1 : Fin (N 1),
        ((∑ r0 : Fin (N 0), u (prodToBox1 (X0 (r0.1 + 1), X1 (r1.1 + 1))) *
          p1HatFun (a 0) (b 0) (N 0) r0 x0) * p1HatDerivFun (a 1) (b 1) (N 1) r1 x1) := by
      refine Finset.sum_congr rfl fun r1 _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r0 _ ↦ by dsimp [q1Node2D]; ring
    rw [hfac]
    simp_rw [hinner]
    have h := hsum_drv1D (a 1) (b 1) (hab 1) (N 1) j
      (fun q ↦ (1 - θ0) * u (prodToBox1 (X0 i.1, X1 q)) +
        θ0 * u (prodToBox1 (X0 (i.1 + 1), X1 q)))
      (by rw [h1_zero i.1 (by omega), h1_zero (i.1 + 1) (by omega)]; ring)
      (by rw [h1_last i.1 (by omega), h1_last (i.1 + 1) (by omega)]; ring) hx1
    rw [h]; ring

/-- Cauchy–Schwarz on a 2D rectangle `K = [a₀, b₀] × [a₁, b₁]` for continuous `f`. -/
private lemma rect_integral_abs_sq_le {a0 b0 a1 b1 : ℝ} (h0 : a0 ≤ b0) (h1 : a1 ≤ b1)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    (∫ s in a0..b0, ∫ t in a1..b1, |f s t|) ^ 2 ≤
      (b0 - a0) * (b1 - a1) * ∫ s in a0..b0, ∫ t in a1..b1, f s t ^ 2 := by
  have hinner_c : Continuous (fun s ↦ ∫ t in a1..b1, |f s t|) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hf.abs) a1 b1
  have hinner_sq_c : Continuous (fun s ↦ ∫ t in a1..b1, f s t ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hf.pow 2) a1 b1
  have hcs_outer := intervalIntegral_sq_le h0
    (hinner_c.intervalIntegrable a0 b0) ((hinner_c.pow 2).intervalIntegrable a0 b0)
  have hcs_inner : ∀ s ∈ Icc a0 b0,
      (∫ t in a1..b1, |f s t|) ^ 2 ≤ (b1 - a1) * ∫ t in a1..b1, f s t ^ 2 := by
    intro s _
    have hfs : Continuous (fun t ↦ f s t) := hf.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral_sq_le h1 (hfs.abs.intervalIntegrable a1 b1)
      ((hfs.abs.pow 2).intervalIntegrable a1 b1)
    simpa only [sq_abs] using h
  calc (∫ s in a0..b0, ∫ t in a1..b1, |f s t|) ^ 2
      ≤ (b0 - a0) * ∫ s in a0..b0, (∫ t in a1..b1, |f s t|) ^ 2 := hcs_outer
    _ ≤ (b0 - a0) * ∫ s in a0..b0, (b1 - a1) * ∫ t in a1..b1, f s t ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h0)
        exact intervalIntegral.integral_mono_on h0
          ((hinner_c.pow 2).intervalIntegrable a0 b0)
          ((hinner_sq_c.const_mul (b1 - a1)).intervalIntegrable a0 b0) hcs_inner
    _ = (b0 - a0) * (b1 - a1) * ∫ s in a0..b0, ∫ t in a1..b1, f s t ^ 2 := by
        rw [intervalIntegral.integral_const_mul]; ring

/-- Aspect-ratio-free cellwise `Q1` gradient error estimate:
on every cell `[a₀, b₀] × [a₁, b₁]` (`h₀ = b₀ - a₀`, `h₁ = b₁ - a₁`),
- `∬ |∂₀ u - ∂₀ I_h u|² ≤ 2 h₀² ∬ |∂₀₀ u|² + 2 h₁² ∬ |∂₀₁ u|²`,
- `∬ |∂₁ u - ∂₁ I_h u|² ≤ 2 h₁² ∬ |∂₁₁ u|² + 2 h₀² ∬ |∂₀₁ u|²`. -/
private lemma q1_cell_grad_err_sq_le {a0 b0 a1 b1 : ℝ} (h0 : a0 < b0) (h1 : a1 < b1)
    {u : BoxSpace 1 → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u) :
    let h_0 := b0 - a0
    let h_1 := b1 - a1
    let P := fun s t ↦ prodToBox1 (s, t)
    let d0 := fun s t ↦ partialDeriv 0 u (P s t)
    let d1 := fun s t ↦ partialDeriv 1 u (P s t)
    let d00 := fun s t ↦ partialDeriv 0 (partialDeriv 0 u) (P s t)
    let d01 := fun s t ↦ partialDeriv 0 (partialDeriv 1 u) (P s t)
    let d11 := fun s t ↦ partialDeriv 1 (partialDeriv 1 u) (P s t)
    let g0 := fun t ↦ (u (P b0 t) - u (P a0 t)) / h_0
    let g1 := fun s ↦ (u (P s b1) - u (P s a1)) / h_1
    (∫ s in a0..b0, ∫ t in a1..b1,
      (d0 s t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2) ≤
      2 * h_0 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d00 s t ^ 2) +
      2 * h_1 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d01 s t ^ 2) ∧
    (∫ s in a0..b0, ∫ t in a1..b1,
      (d1 s t - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2) ≤
      2 * h_1 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d11 s t ^ 2) +
      2 * h_0 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d01 s t ^ 2) := by
  intro h_0 h_1 P d0 d1 d00 d01 d11 g0 g1
  have hh0 : 0 < h_0 := sub_pos.mpr h0
  have hh1 : 0 < h_1 := sub_pos.mpr h1
  have hu1 : ContDiff ℝ (1 : ℕ∞) u := hu.of_le (by norm_num)
  have hd0_c1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv 0 u) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd1_c1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv 1 u) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hP_cont : Continuous (fun p : ℝ × ℝ ↦ P p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hd00_c : Continuous (fun p : ℝ × ℝ ↦ d00 p.1 p.2) :=
    (continuous_partialDeriv_second hu 0 0).comp hP_cont
  have hd01_c : Continuous (fun p : ℝ × ℝ ↦ d01 p.1 p.2) :=
    (continuous_partialDeriv_second hu 0 1).comp hP_cont
  have hd11_c : Continuous (fun p : ℝ × ℝ ↦ d11 p.1 p.2) :=
    (continuous_partialDeriv_second hu 1 1).comp hP_cont
  have hd0_c : Continuous (fun p : ℝ × ℝ ↦ d0 p.1 p.2) :=
    (continuous_partialDeriv hu1).comp hP_cont
  have hd1_c : Continuous (fun p : ℝ × ℝ ↦ d1 p.1 p.2) :=
    (continuous_partialDeriv hu1).comp hP_cont
  have hcomm : ∀ s t, partialDeriv 1 (partialDeriv 0 u) (P s t) = d01 s t :=
    fun s t ↦ (partialDeriv_comm_c2 hu (P s t)).symm
  -- Helper proving the `d1` estimate; the `d0` estimate is identical with coordinates swapped
  have hprove_d1 :
      (∫ s in a0..b0, ∫ t in a1..b1,
        (d1 s t - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2) ≤
      2 * h_1 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d11 s t ^ 2) +
      2 * h_0 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d01 s t ^ 2) := by
    have hg1_eq : ∀ s, g1 s = h_1⁻¹ * ∫ t in a1..b1, d1 s t := by
      intro s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ u (P s t)) (f' := fun t ↦ d1 s t) (a := a1) (b := b1)
        (fun t _ ↦ (hasDerivAt_coord_slice hu1 s t).2)
        ((hd1_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a1 b1)
      rw [hftc]; dsimp [g1]; ring
    have hterm1_pt : ∀ s ∈ Icc a0 b0, ∀ t ∈ Icc a1 b1,
        (d1 s t - g1 s) ^ 2 ≤ h_1 * ∫ r in a1..b1, d11 s r ^ 2 := by
      intro s _ t ht
      have h1_c : Continuous (fun r ↦ d11 s r) :=
        hd11_c.comp (continuous_const.prodMk continuous_id)
      have herr := cell_avg_1d_err_le h1
        (g := fun r ↦ d1 s r) (g' := fun r ↦ d11 s r)
        (fun r _ ↦ (hasDerivAt_coord_slice hd1_c1 s r).2) h1_c.continuousOn ht
      rw [← hg1_eq s] at herr
      have hcs := intervalIntegral_sq_le h1.le (h1_c.abs.intervalIntegrable a1 b1)
        ((h1_c.abs.pow 2).intervalIntegrable a1 b1)
      calc (d1 s t - g1 s) ^ 2 = |d1 s t - g1 s| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ r in a1..b1, |d11 s r|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) herr 2
        _ ≤ h_1 * ∫ r in a1..b1, d11 s r ^ 2 := by simpa only [sq_abs] using hcs
    have hg1_deriv : ∀ s ∈ Icc a0 b0,
        HasDerivAt g1 (h_1⁻¹ * ∫ t in a1..b1, d01 s t) s := by
      intro s _
      have hd_b1 := (hasDerivAt_coord_slice hu1 s b1).1
      have hd_a1 := (hasDerivAt_coord_slice hu1 s a1).1
      have hsub := (hd_b1.sub hd_a1).div_const h_1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ d0 s t) (f' := fun t ↦ d01 s t) (a := a1) (b := b1)
        (fun t _ ↦ by
          have h := (hasDerivAt_coord_slice hd0_c1 s t).2
          rwa [hcomm s t] at h)
        ((hd01_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a1 b1)
      have heq_d : (d0 s b1 - d0 s a1) / h_1 = h_1⁻¹ * ∫ t in a1..b1, d01 s t := by
        rw [hftc]; ring
      exact heq_d ▸ hsub
    have hterm2_pt : ∀ s ∈ Icc a0 b0,
        (g1 s - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2 ≤
          (h_0 / h_1) * ∫ r in a0..b0, ∫ t in a1..b1, d01 r t ^ 2 := by
      intro s hs
      have hgd_c : Continuous (fun r ↦ h_1⁻¹ * ∫ t in a1..b1, d01 r t) :=
        continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hd01_c a1 b1)
      have herr := linear_interp_1d_err_le h0 hg1_deriv hgd_c.continuousOn hs
      have hle_int : ∫ r in a0..b0, |h_1⁻¹ * ∫ t in a1..b1, d01 r t| ≤
          h_1⁻¹ * ∫ r in a0..b0, ∫ t in a1..b1, |d01 r t| := by
        have hstep : ∀ r ∈ Icc a0 b0,
            |h_1⁻¹ * ∫ t in a1..b1, d01 r t| ≤ h_1⁻¹ * ∫ t in a1..b1, |d01 r t| := fun r _ ↦ by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hh1)]
          exact mul_le_mul_of_nonneg_left
            (intervalIntegral.abs_integral_le_integral_abs h1.le) (inv_nonneg.mpr hh1.le)
        calc ∫ r in a0..b0, |h_1⁻¹ * ∫ t in a1..b1, d01 r t|
            ≤ ∫ r in a0..b0, h_1⁻¹ * ∫ t in a1..b1, |d01 r t| :=
              intervalIntegral.integral_mono_on h0.le (hgd_c.abs.intervalIntegrable a0 b0)
                ((continuous_const.mul
                  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                    hd01_c.abs a1 b1)).intervalIntegrable a0 b0) hstep
          _ = h_1⁻¹ * ∫ r in a0..b0, ∫ t in a1..b1, |d01 r t| :=
              intervalIntegral.integral_const_mul _ _
      have hcs := rect_integral_abs_sq_le h0.le h1.le hd01_c
      have hcomb := herr.trans hle_int
      calc (g1 s - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2
          = |g1 s - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (h_1⁻¹ * ∫ r in a0..b0, ∫ t in a1..b1, |d01 r t|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcomb 2
        _ = (h_1⁻¹) ^ 2 * (∫ r in a0..b0, ∫ t in a1..b1, |d01 r t|) ^ 2 := mul_pow _ _ _
        _ ≤ (h_1⁻¹) ^ 2 * (h_0 * h_1 * ∫ r in a0..b0, ∫ t in a1..b1, d01 r t ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (h_0 / h_1) * ∫ r in a0..b0, ∫ t in a1..b1, d01 r t ^ 2 := by
            field_simp [hh1.ne']
    let C2 : ℝ := (h_0 / h_1) * ∫ r in a0..b0, ∫ t in a1..b1, d01 r t ^ 2
    have hpt : ∀ s ∈ Icc a0 b0, ∀ t ∈ Icc a1 b1,
        (d1 s t - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2 ≤
          2 * h_1 * (∫ r in a1..b1, d11 s r ^ 2) + 2 * C2 := by
      intro s hs t ht
      have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 :=
        fun x y ↦ by nlinarith [sq_nonneg (x - y)]
      have hsplit : d1 s t - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0) =
          (d1 s t - g1 s) + (g1 s - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) := by
        ring
      rw [hsplit]
      have ha := hterm1_pt s hs t ht
      have hb := hterm2_pt s hs
      linarith [hsq (d1 s t - g1 s)
        (g1 s - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0))]
    have hlhs_c : Continuous (fun p : ℝ × ℝ ↦
        (d1 p.1 p.2 - ((1 - (p.1 - a0) / h_0) * g1 a0 + ((p.1 - a0) / h_0) * g1 b0)) ^ 2) := by
      exact (hd1_c.sub
        (((continuous_const.sub ((continuous_fst.sub continuous_const).div_const _)).mul
          continuous_const).add
          (((continuous_fst.sub continuous_const).div_const _).mul continuous_const))).pow 2
    have houter_c : Continuous (fun s : ℝ ↦ ∫ t in a1..b1,
        (d1 s t - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t ↦ (d1 s t - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2)
        hlhs_c a1 b1
    have hd11_int_c : Continuous (fun s : ℝ ↦ ∫ r in a1..b1, d11 s r ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s r ↦ d11 s r ^ 2)
        (show Continuous fun p : ℝ × ℝ ↦ d11 p.1 p.2 ^ 2 from hd11_c.pow 2) a1 b1
    calc ∫ s in a0..b0, ∫ t in a1..b1,
          (d1 s t - ((1 - (s - a0) / h_0) * g1 a0 + ((s - a0) / h_0) * g1 b0)) ^ 2
        ≤ ∫ s in a0..b0, ∫ _ in a1..b1, (2 * h_1 * (∫ r in a1..b1, d11 s r ^ 2) + 2 * C2) := by
          refine intervalIntegral.integral_mono_on h0.le (houter_c.intervalIntegrable a0 b0)
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun s (_ : ℝ) ↦ 2 * h_1 * (∫ r in a1..b1, d11 s r ^ 2) + 2 * C2)
              ((continuous_const.mul (hd11_int_c.comp continuous_fst)).add continuous_const)
              a1 b1).intervalIntegrable a0 b0)
            fun s hs ↦ ?_
          exact intervalIntegral.integral_mono_on h1.le
            ((hlhs_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a1 b1)
            intervalIntegrable_const fun t ht ↦ hpt s hs t ht
      _ = ∫ s in a0..b0, (2 * h_1 ^ 2 * (∫ r in a1..b1, d11 s r ^ 2) + 2 * h_1 * C2) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = 2 * h_1 ^ 2 * (∫ s in a0..b0, ∫ r in a1..b1, d11 s r ^ 2) + 2 * h_0 * h_1 * C2 := by
          rw [intervalIntegral.integral_add
            ((hd11_int_c.const_mul (2 * h_1 ^ 2)).intervalIntegrable a0 b0)
            intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ = 2 * h_1 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d11 s t ^ 2) +
          2 * h_0 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d01 s t ^ 2) := by
          dsimp [C2]; field_simp [hh1.ne']
  -- Symmetric proof for `d0`
  have hprove_d0 :
      (∫ s in a0..b0, ∫ t in a1..b1,
        (d0 s t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2) ≤
      2 * h_0 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d00 s t ^ 2) +
      2 * h_1 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d01 s t ^ 2) := by
    have hg0_eq : ∀ t, g0 t = h_0⁻¹ * ∫ s in a0..b0, d0 s t := by
      intro t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ u (P s t)) (f' := fun s ↦ d0 s t) (a := a0) (b := b0)
        (fun s _ ↦ (hasDerivAt_coord_slice hu1 s t).1)
        ((hd0_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a0 b0)
      rw [hftc]; dsimp [g0]; ring
    have hterm1_pt : ∀ s ∈ Icc a0 b0, ∀ t ∈ Icc a1 b1,
        (d0 s t - g0 t) ^ 2 ≤ h_0 * ∫ r in a0..b0, d00 r t ^ 2 := by
      intro s hs t _
      have h0_c : Continuous (fun r ↦ d00 r t) :=
        hd00_c.comp (continuous_id.prodMk continuous_const)
      have herr := cell_avg_1d_err_le h0
        (g := fun r ↦ d0 r t) (g' := fun r ↦ d00 r t)
        (fun r _ ↦ (hasDerivAt_coord_slice hd0_c1 r t).1) h0_c.continuousOn hs
      rw [← hg0_eq t] at herr
      have hcs := intervalIntegral_sq_le h0.le (h0_c.abs.intervalIntegrable a0 b0)
        ((h0_c.abs.pow 2).intervalIntegrable a0 b0)
      calc (d0 s t - g0 t) ^ 2 = |d0 s t - g0 t| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ r in a0..b0, |d00 r t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) herr 2
        _ ≤ h_0 * ∫ r in a0..b0, d00 r t ^ 2 := by simpa only [sq_abs] using hcs
    have hg0_deriv : ∀ t ∈ Icc a1 b1,
        HasDerivAt g0 (h_0⁻¹ * ∫ s in a0..b0, d01 s t) t := by
      intro t _
      have hd_b0 := (hasDerivAt_coord_slice hu1 b0 t).2
      have hd_a0 := (hasDerivAt_coord_slice hu1 a0 t).2
      have hsub := (hd_b0.sub hd_a0).div_const h_0
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ d1 s t) (f' := fun s ↦ d01 s t) (a := a0) (b := b0)
        (fun s _ ↦ (hasDerivAt_coord_slice hd1_c1 s t).1)
        ((hd01_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a0 b0)
      have heq_d : (d1 b0 t - d1 a0 t) / h_0 = h_0⁻¹ * ∫ s in a0..b0, d01 s t := by
        rw [hftc]; ring
      exact heq_d ▸ hsub
    have hterm2_pt : ∀ t ∈ Icc a1 b1,
        (g0 t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2 ≤
          (h_1 / h_0) * ∫ s in a0..b0, ∫ r in a1..b1, d01 s r ^ 2 := by
      intro t ht
      have hgd_c : Continuous (fun r ↦ h_0⁻¹ * ∫ s in a0..b0, d01 s r) :=
        continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun r s ↦ d01 s r) (hd01_c.comp continuous_swap) a0 b0)
      have herr := linear_interp_1d_err_le h1 hg0_deriv hgd_c.continuousOn ht
      have hswap_abs : ∫ r in a1..b1, ∫ s in a0..b0, |d01 s r| =
          ∫ s in a0..b0, ∫ r in a1..b1, |d01 s r| := by
        rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h0.le]
        simp_rw [intervalIntegral.integral_of_le h0.le, intervalIntegral.integral_of_le h1.le]
        refine (MeasureTheory.integral_integral_swap ?_).symm
        change Integrable (fun p : ℝ × ℝ ↦ |d01 p.1 p.2|)
          ((volume.restrict (Ioc a0 b0)).prod (volume.restrict (Ioc a1 b1)))
        rw [Measure.prod_restrict]
        have hcc : IsCompact (Icc a0 b0 ×ˢ Icc a1 b1) := isCompact_Icc.prod isCompact_Icc
        obtain ⟨C, hC⟩ := hcc.exists_bound_of_continuousOn hd01_c.abs.continuousOn
        refine (integrableOn_const (C := C)
          (hs := (measure_mono (Set.prod_mono Set.Ioc_subset_Icc_self
            Set.Ioc_subset_Icc_self)).trans_lt hcc.measure_lt_top |>.ne)).mono'
          hd01_c.abs.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        exact hC p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
      have hle_int : ∫ r in a1..b1, |h_0⁻¹ * ∫ s in a0..b0, d01 s r| ≤
          h_0⁻¹ * ∫ s in a0..b0, ∫ r in a1..b1, |d01 s r| := by
        calc ∫ r in a1..b1, |h_0⁻¹ * ∫ s in a0..b0, d01 s r|
            ≤ ∫ r in a1..b1, h_0⁻¹ * ∫ s in a0..b0, |d01 s r| := by
              refine intervalIntegral.integral_mono_on h1.le (hgd_c.abs.intervalIntegrable a1 b1)
                ((continuous_const.mul
                  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                    (f := fun r s ↦ |d01 s r|)
                    (hd01_c.abs.comp continuous_swap) a0 b0)).intervalIntegrable a1 b1)
                fun r _ ↦ ?_
              rw [abs_mul, abs_of_pos (inv_pos.mpr hh0)]
              exact mul_le_mul_of_nonneg_left
                (intervalIntegral.abs_integral_le_integral_abs h0.le) (inv_nonneg.mpr hh0.le)
          _ = h_0⁻¹ * ∫ r in a1..b1, ∫ s in a0..b0, |d01 s r| :=
              intervalIntegral.integral_const_mul _ _
          _ = h_0⁻¹ * ∫ s in a0..b0, ∫ r in a1..b1, |d01 s r| := by rw [hswap_abs]
      have hcs := rect_integral_abs_sq_le h0.le h1.le hd01_c
      calc (g0 t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2
          = |g0 t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (h_0⁻¹ * ∫ s in a0..b0, ∫ r in a1..b1, |d01 s r|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (herr.trans hle_int) 2
        _ = (h_0⁻¹) ^ 2 * (∫ s in a0..b0, ∫ r in a1..b1, |d01 s r|) ^ 2 := mul_pow _ _ _
        _ ≤ (h_0⁻¹) ^ 2 * (h_0 * h_1 * ∫ s in a0..b0, ∫ r in a1..b1, d01 s r ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (h_1 / h_0) * ∫ s in a0..b0, ∫ r in a1..b1, d01 s r ^ 2 := by
            field_simp [hh0.ne']
    let C2 : ℝ := (h_1 / h_0) * ∫ s in a0..b0, ∫ r in a1..b1, d01 s r ^ 2
    have hpt : ∀ s ∈ Icc a0 b0, ∀ t ∈ Icc a1 b1,
        (d0 s t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2 ≤
          2 * h_0 * (∫ r in a0..b0, d00 r t ^ 2) + 2 * C2 := by
      intro s hs t ht
      have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 :=
        fun x y ↦ by nlinarith [sq_nonneg (x - y)]
      have hsplit : d0 s t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1) =
          (d0 s t - g0 t) + (g0 t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) := by
        ring
      rw [hsplit]
      linarith [hterm1_pt s hs t ht, hterm2_pt t ht,
        hsq (d0 s t - g0 t) (g0 t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1))]
    have hlhs_c : Continuous (fun p : ℝ × ℝ ↦
        (d0 p.1 p.2 - ((1 - (p.2 - a1) / h_1) * g0 a1 + ((p.2 - a1) / h_1) * g0 b1)) ^ 2) :=
      (hd0_c.sub (((continuous_const.sub ((continuous_snd.sub continuous_const).div_const _)).mul
        continuous_const).add
        (((continuous_snd.sub continuous_const).div_const _).mul continuous_const))).pow 2
    have houter_c : Continuous (fun s : ℝ ↦ ∫ t in a1..b1,
        (d0 s t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t ↦ (d0 s t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2)
        hlhs_c a1 b1
    have hd00_int_c : Continuous (fun t : ℝ ↦ ∫ r in a0..b0, d00 r t ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t r ↦ d00 r t ^ 2)
        (show Continuous fun p : ℝ × ℝ ↦ d00 p.2 p.1 ^ 2 from (hd00_c.pow 2).comp continuous_swap)
        a0 b0
    have hswap_d00 : ∫ t in a1..b1, ∫ r in a0..b0, d00 r t ^ 2 =
        ∫ r in a0..b0, ∫ t in a1..b1, d00 r t ^ 2 := by
      rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h0.le]
      simp_rw [intervalIntegral.integral_of_le h0.le, intervalIntegral.integral_of_le h1.le]
      refine (MeasureTheory.integral_integral_swap ?_).symm
      change Integrable (fun p : ℝ × ℝ ↦ d00 p.1 p.2 ^ 2)
        ((volume.restrict (Ioc a0 b0)).prod (volume.restrict (Ioc a1 b1)))
      rw [Measure.prod_restrict]
      have hcc : IsCompact (Icc a0 b0 ×ˢ Icc a1 b1) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨C, hC⟩ := hcc.exists_bound_of_continuousOn (hd00_c.pow 2).continuousOn
      refine (integrableOn_const (C := C)
        (hs := (measure_mono (Set.prod_mono Set.Ioc_subset_Icc_self
          Set.Ioc_subset_Icc_self)).trans_lt hcc.measure_lt_top |>.ne)).mono'
        (hd00_c.pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact hC p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    calc ∫ s in a0..b0, ∫ t in a1..b1,
          (d0 s t - ((1 - (t - a1) / h_1) * g0 a1 + ((t - a1) / h_1) * g0 b1)) ^ 2
        ≤ ∫ _ in a0..b0, ∫ t in a1..b1, (2 * h_0 * (∫ r in a0..b0, d00 r t ^ 2) + 2 * C2) := by
          refine intervalIntegral.integral_mono_on h0.le (houter_c.intervalIntegrable a0 b0)
            intervalIntegrable_const fun s hs ↦ ?_
          exact intervalIntegral.integral_mono_on h1.le
            ((hlhs_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a1 b1)
            (((hd00_int_c.const_mul (2 * h_0)).add continuous_const).intervalIntegrable a1 b1)
            fun t ht ↦ hpt s hs t ht
      _ = h_0 * (2 * h_0 * (∫ t in a1..b1, ∫ r in a0..b0, d00 r t ^ 2) + 2 * h_1 * C2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            intervalIntegral.integral_add
              ((hd00_int_c.const_mul (2 * h_0)).intervalIntegrable a1 b1)
              intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ = 2 * h_0 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d00 s t ^ 2) +
          2 * h_1 ^ 2 * (∫ s in a0..b0, ∫ t in a1..b1, d01 s t ^ 2) := by
          rw [hswap_d00]; dsimp [C2]; field_simp [hh0.ne']
  exact ⟨hprove_d0, hprove_d1⟩

/-- Helper summing a rectangle integral over the uniform `(N 0 + 1) × (N 1 + 1)` grid. -/
private lemma integral_box2D_eq_sum_cells (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (N : Fin 2 → ℕ) {F : BoxSpace 1 → ℝ} (hF : Continuous F) :
    ∫ x in boxDomain a b, F x =
      ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
        ∫ s in (p1Node (a 0) (b 0) (N 0) i.1)..(p1Node (a 0) (b 0) (N 0) (i.1 + 1)),
        ∫ t in (p1Node (a 1) (b 1) (N 1) j.1)..(p1Node (a 1) (b 1) (N 1) (j.1 + 1)),
          F (prodToBox1 (s, t)) := by
  have hP_cont : Continuous (fun p : ℝ × ℝ ↦ F (prodToBox1 p)) := by
    refine hF.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_))
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hsplit : ∀ (α β : ℝ) (M : ℕ) {g : ℝ → ℝ} (hg : Continuous g),
      ∫ s in α..β, g s =
        ∑ k : Fin (M + 1), ∫ s in (p1Node α β M k.1)..(p1Node α β M (k.1 + 1)), g s := by
    intro α β M g hg
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := M + 1)
      (a := p1Node α β M) (f := g) (μ := volume) fun k _ ↦ hg.intervalIntegrable _ _
    rw [p1Node_zero, p1Node_last] at h
    rw [← h]
    exact (Fin.sum_univ_eq_sum_range
      (fun k ↦ ∫ s in p1Node α β M k..p1Node α β M (k + 1), g s) (M + 1)).symm
  rw [integral_box2D_eq_iterated a b (fun j ↦ (hab j).le) hF]
  have hinner_c : Continuous (fun s ↦ ∫ t in (a 1)..(b 1), F (prodToBox1 (s, t))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hP_cont (a 1) (b 1)
  rw [hsplit (a 0) (b 0) (N 0) hinner_c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : ∀ s, ∫ t in (a 1)..(b 1), F (prodToBox1 (s, t)) =
      ∑ j : Fin (N 1 + 1),
        ∫ t in (p1Node (a 1) (b 1) (N 1) j.1)..(p1Node (a 1) (b 1) (N 1) (j.1 + 1)),
          F (prodToBox1 (s, t)) := fun s ↦
    hsplit (a 1) (b 1) (N 1) (hP_cont.comp (continuous_const.prodMk continuous_id))
  simp_rw [heq]
  exact intervalIntegral.integral_finsetSum fun j _ ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hP_cont _ _).intervalIntegrable _ _

/-- **Optimal aspect-ratio-free `O(h)` `H¹` interpolation error estimate for 2D `Q1` FEM**:
for any `y ∈ BoxH1Zero a b` represented by a `C²` function `u` vanishing on `∂Ω`,
`‖y - I_h u‖_{H¹} ≤ q1InterpConst a b * max h₀ h₁ * hessianL2 a b u`.
No mesh aspect-ratio restriction is required. -/
@[main_result, folklore]
theorem q1Interpolant2D_h1_err_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) (N : Fin 2 → ℕ)
    {y : BoxH1Zero a b} {u : BoxSpace 1 → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u)
    (hbd : ∀ x ∈ frontier (boxDomain a b), u x = 0)
    (hgrad : ∀ k : Fin 2,
      (h1ZeroGrad a b k y : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] partialDeriv k u) :
    ‖y - (q1Interpolant2D a b hab N u : BoxH1Zero a b)‖ ≤
      q1InterpConst a b * max (p1MeshSize (a 0) (b 0) (N 0)) (p1MeshSize (a 1) (b 1) (N 1)) *
        hessianL2 a b u := by
  let h0 := p1MeshSize (a 0) (b 0) (N 0)
  let h1 := p1MeshSize (a 1) (b 1) (N 1)
  let h := max h0 h1
  let e := y - (q1Interpolant2D a b hab N u : BoxH1Zero a b)
  let X0 := p1Node (a 0) (b 0) (N 0)
  let X1 := p1Node (a 1) (b 1) (N 1)
  have hu1 : ContDiff ℝ (1 : ℕ∞) u := hu.of_le (by norm_num)
  have hP_cont : Continuous (prodToBox1 : ℝ × ℝ → BoxSpace 1) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  obtain ⟨hgi0, hgi1⟩ := q1Interpolant2D_grad_ae a b hab N u
  have hnorm_cell_sq : ∀ (k : Fin 2) (F : BoxSpace 1 → ℝ)
      (hae : (h1ZeroGrad a b k e : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] F),
      ‖h1ZeroGrad a b k e‖ ^ 2 =
        ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
          ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
            F (prodToBox1 (s, t)) ^ 2 → True := fun _ _ _ _ ↦ trivial
  have hcell_bound :
      ‖h1ZeroGrad a b 0 e‖ ^ 2 + ‖h1ZeroGrad a b 1 e‖ ^ 2 ≤
        2 * h ^ 2 * hessianL2Sq a b u := by
    have hsum_d00 : ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
        ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
          partialDeriv 0 (partialDeriv 0 u) (prodToBox1 (s, t)) ^ 2 =
        ∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 0 u) x ^ 2 :=
      (integral_box2D_eq_sum_cells a b hab N ((continuous_partialDeriv_second hu 0 0).pow 2)).symm
    have hsum_d01 : ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
        ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
          partialDeriv 0 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2 =
        ∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 1 u) x ^ 2 :=
      (integral_box2D_eq_sum_cells a b hab N ((continuous_partialDeriv_second hu 0 1).pow 2)).symm
    have hsum_d11 : ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
        ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
          partialDeriv 1 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2 =
        ∫ x in boxDomain a b, partialDeriv 1 (partialDeriv 1 u) x ^ 2 :=
      (integral_box2D_eq_sum_cells a b hab N ((continuous_partialDeriv_second hu 1 1).pow 2)).symm
    have hsum_cells_eq : ∀ (k : Fin 2)
        (G : BoxSpace 1 → ℝ),
        (h1ZeroGrad a b k e : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] G →
        IntegrableOn (fun x ↦ G x ^ 2) (boxDomain a b) volume →
        ‖h1ZeroGrad a b k e‖ ^ 2 =
          ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
            ∫ x in (prodToBox1 '' (Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)))),
              G x ^ 2 := by
      intro k G hae hintG
      have hnorm : ‖h1ZeroGrad a b k e‖ ^ 2 = ∫ x in boxDomain a b, G x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, l2_inner_eq_box_integral]
        refine setIntegral_congr_ae (measurableSet_boxDomain a b) ?_
        filter_upwards [(ae_restrict_iff' (measurableSet_boxDomain a b)).mp hae] with x hx hmem
        rw [hx hmem, sq]
      rw [hnorm]
      -- Each cell set is measurable, pairwise disjoint, and covers boxDomain a.e.
      let cell : Fin (N 0 + 1) × Fin (N 1 + 1) → Set (BoxSpace 1) := fun p ↦
        prodToBox1 '' (Ioo (X0 p.1.1) (X0 (p.1.1 + 1)) ×ˢ Ioo (X1 p.2.1) (X1 (p.2.1 + 1)))
      have hcell_meas : ∀ p, MeasurableSet (cell p) := fun p ↦
        prodToBox1.measurableEmbedding.measurableSet_image.mpr
          (measurableSet_Ioo.prod measurableSet_Ioo)
      have hcell_sub : ∀ p, cell p ⊆ boxDomain a b := by
        rintro p _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ r
        fin_cases r
        · exact ⟨((p1Node_zero _ _ _).symm.trans_le
            (p1Node_mono (hab 0) (N 0) (Nat.zero_le _))).trans_lt hs.1,
            hs.2.trans_le ((p1Node_mono (hab 0) (N 0) p.1.2).trans_eq (p1Node_last _))⟩
        · exact ⟨((p1Node_zero _ _ _).symm.trans_le
            (p1Node_mono (hab 1) (N 1) (Nat.zero_le _))).trans_lt ht.1,
            ht.2.trans_le ((p1Node_mono (hab 1) (N 1) p.2.2).trans_eq (p1Node_last _))⟩
      have hcell_disj : Pairwise fun p q : Fin (N 0 + 1) × Fin (N 1 + 1) ↦
          Disjoint (cell p) (cell q) := by
        intro p q hpq
        rw [Set.disjoint_iff]
        rintro x ⟨⟨⟨s1, t1⟩, h1m, h1eq⟩, ⟨⟨s2, t2⟩, h2m, h2eq⟩⟩
        have hst : (s1, t1) = (s2, t2) := prodToBox1.injective (h1eq.trans h2eq.symm)
        cases hst
        by_cases h0eq : p.1 = q.1
        · have h1ne : p.2 ≠ q.2 := fun h1eq ↦ hpq (Prod.ext h0eq h1eq)
          rcases lt_or_gt_of_ne (fun h : p.2.1 = q.2.1 ↦ h1ne (Fin.ext h)) with hlt | hgt
          · have hle : X1 (p.2.1 + 1) ≤ X1 q.2.1 := p1Node_mono (hab 1) (N 1) (by omega)
            linarith [h1m.2.2, h2m.2.1]
          · have hle : X1 (q.2.1 + 1) ≤ X1 p.2.1 := p1Node_mono (hab 1) (N 1) (by omega)
            linarith [h2m.2.2, h1m.2.1]
        · rcases lt_or_gt_of_ne (fun h : p.1.1 = q.1.1 ↦ h0eq (Fin.ext h)) with hlt | hgt
          · have hle : X0 (p.1.1 + 1) ≤ X0 q.1.1 := p1Node_mono (hab 0) (N 0) (by omega)
            linarith [h1m.1.2, h2m.1.1]
          · have hle : X0 (q.1.1 + 1) ≤ X0 p.1.1 := p1Node_mono (hab 0) (N 0) (by omega)
            linarith [h2m.1.2, h1m.1.1]
      have hae_eq : (boxDomain a b : Set (BoxSpace 1)) =ᵐ[volume] ⋃ p, cell p := by
        have hsub : (⋃ p, cell p) ⊆ boxDomain a b := iUnion_subset hcell_sub
        refine Filter.EventuallyEq.symm (ae_eq_of_subset_of_measure_ge hsub ?_
          (MeasurableSet.iUnion hcell_meas).nullMeasurableSet
          (measure_mono (boxDomain_subset_boxClosure a b) |>.trans_lt
            (isCompact_boxClosure a b).measure_lt_top).ne)
        rw [measure_iUnion hcell_disj hcell_meas]
        have harea_cell : ∀ p : Fin (N 0 + 1) × Fin (N 1 + 1),
            volume (cell p) = ENNReal.ofReal (h0 * h1) := fun p ↦ by
          dsimp [cell]
          have hpre_c : prodToBox1 ⁻¹' (prodToBox1 ''
              (Ioo (X0 p.1.1) (X0 (p.1.1 + 1)) ×ˢ Ioo (X1 p.2.1) (X1 (p.2.1 + 1)))) =
              Ioo (X0 p.1.1) (X0 (p.1.1 + 1)) ×ˢ Ioo (X1 p.2.1) (X1 (p.2.1 + 1)) :=
            prodToBox1.preimage_image _
          have hm_c : MeasurableSet (prodToBox1 ''
              (Ioo (X0 p.1.1) (X0 (p.1.1 + 1)) ×ˢ Ioo (X1 p.2.1) (X1 (p.2.1 + 1)))) :=
            prodToBox1.measurableEmbedding.measurableSet_image.mpr
              (measurableSet_Ioo.prod measurableSet_Ioo)
          rw [← volume_preserving_prodToBox1.measure_preimage hm_c.nullMeasurableSet, hpre_c]
          simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
          have hs0 : X0 (p.1.1 + 1) - X0 p.1.1 = h0 := p1Node_step (a 0) (b 0) (N 0) p.1.1
          have hs1 : X1 (p.2.1 + 1) - X1 p.2.1 = h1 := p1Node_step (a 1) (b 1) (N 1) p.2.1
          rw [hs0, hs1, ENNReal.ofReal_mul (p1MeshSize_pos (hab 0) (N 0)).le]
        simp_rw [harea_cell, tsum_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        have hvol_box : volume (boxDomain a b) = ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
          have hpre : prodToBox1 ⁻¹' boxDomain a b = Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1) := by
            ext ⟨s, t⟩
            simp only [Set.mem_preimage, boxDomain, Set.mem_prod]
            constructor
            · intro h; exact ⟨h 0, h 1⟩
            · rintro ⟨ha0, ha1⟩ r; fin_cases r <;> assumption
          rw [← volume_preserving_prodToBox1.measure_preimage
              (measurableSet_boxDomain a b).nullMeasurableSet,
            hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
            ENNReal.ofReal_mul (sub_pos.mpr (hab 0)).le]
        rw [hvol_box]
        have hprod_eq : ((N 0 + 1) * (N 1 + 1) : ℕ) * ENNReal.ofReal (h0 * h1) =
            ENNReal.ofReal (((N 0 + 1 : ℝ) * (N 1 + 1 : ℝ)) * (h0 * h1)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
        rw [hprod_eq]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        dsimp [h0, h1, p1MeshSize]
        have hn0 : (N 0 : ℝ) + 1 ≠ 0 := by positivity
        have hn1 : (N 1 : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn0, hn1]
      rw [setIntegral_congr_set hae_eq,
        integral_iUnion hcell_meas hcell_disj (hintG.mono_set (iUnion_subset hcell_sub)),
        tsum_fintype, Fintype.sum_prod_type]
    -- Apply hsum_cells_eq to k = 0 and k = 1, then apply q1_cell_grad_err_sq_le on each cell
    have hgrad_err_0_ae : (h1ZeroGrad a b 0 e : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b]
        fun x ↦ partialDeriv 0 u x -
          ∑ idx : Fin (N 0) × Fin (N 1),
            u (q1Node2D a b N idx) *
              (p1HatDerivFun (a 0) (b 0) (N 0) idx.1 (x 0) *
                p1HatFun (a 1) (b 1) (N 1) idx.2 (x 1)) := by
      change (h1ZeroGrad a b 0 (y - _) : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] _
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (h1ZeroGrad a b 0 y) _, hgrad 0, hgi0] with x hsub hy hi
      rw [hsub, Pi.sub_apply, hy, hi]
    have hgrad_err_1_ae : (h1ZeroGrad a b 1 e : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b]
        fun x ↦ partialDeriv 1 u x -
          ∑ idx : Fin (N 0) × Fin (N 1),
            u (q1Node2D a b N idx) *
              (p1HatFun (a 0) (b 0) (N 0) idx.1 (x 0) *
                p1HatDerivFun (a 1) (b 1) (N 1) idx.2 (x 1)) := by
      change (h1ZeroGrad a b 1 (y - _) : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] _
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (h1ZeroGrad a b 1 y) _, hgrad 1, hgi1] with x hsub hy hi
      rw [hsub, Pi.sub_apply, hy, hi]
    have hint_e0 : IntegrableOn (fun x ↦ (partialDeriv 0 u x -
        ∑ idx : Fin (N 0) × Fin (N 1),
          u (q1Node2D a b N idx) *
            (p1HatDerivFun (a 0) (b 0) (N 0) idx.1 (x 0) *
              p1HatFun (a 1) (b 1) (N 1) idx.2 (x 1))) ^ 2) (boxDomain a b) volume := by
      refine ((L2.integrable_inner (h1ZeroGrad a b 0 e) (h1ZeroGrad a b 0 e))).congr ?_
      filter_upwards [hgrad_err_0_ae] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hint_e1 : IntegrableOn (fun x ↦ (partialDeriv 1 u x -
        ∑ idx : Fin (N 0) × Fin (N 1),
          u (q1Node2D a b N idx) *
            (p1HatFun (a 0) (b 0) (N 0) idx.1 (x 0) *
              p1HatDerivFun (a 1) (b 1) (N 1) idx.2 (x 1))) ^ 2) (boxDomain a b) volume := by
      refine ((L2.integrable_inner (h1ZeroGrad a b 1 e) (h1ZeroGrad a b 1 e))).congr ?_
      filter_upwards [hgrad_err_1_ae] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have he0_eq := hsum_cells_eq 0 _ hgrad_err_0_ae hint_e0
    have he1_eq := hsum_cells_eq 1 _ hgrad_err_1_ae hint_e1
    have hcell_0_le : ∀ (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)),
        (∫ x in (prodToBox1 '' (Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)))),
          (partialDeriv 0 u x -
            ∑ idx : Fin (N 0) × Fin (N 1),
              u (q1Node2D a b N idx) *
                (p1HatDerivFun (a 0) (b 0) (N 0) idx.1 (x 0) *
                  p1HatFun (a 1) (b 1) (N 1) idx.2 (x 1))) ^ 2) ≤
        2 * h0 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
          partialDeriv 0 (partialDeriv 0 u) (prodToBox1 (s, t)) ^ 2) +
        2 * h1 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
          partialDeriv 0 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2) := by
      intro i j
      have h0lt : X0 i.1 < X0 (i.1 + 1) := p1Node_strictMono (hab 0) (N 0) (Nat.lt_succ_self _)
      have h1lt : X1 j.1 < X1 (j.1 + 1) := p1Node_strictMono (hab 1) (N 1) (Nat.lt_succ_self _)
      have hst0 : X0 (i.1 + 1) - X0 i.1 = h0 := p1Node_step (a 0) (b 0) (N 0) i.1
      have hst1 : X1 (j.1 + 1) - X1 j.1 = h1 := p1Node_step (a 1) (b 1) (N 1) j.1
      rw [← volume_preserving_prodToBox1.setIntegral_preimage_emb
        prodToBox1.measurableEmbedding _ _,
        prodToBox1.preimage_image]
      have hcongr : ∫ p in Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)),
          (partialDeriv 0 u (prodToBox1 p) -
            ∑ idx : Fin (N 0) × Fin (N 1),
              u (q1Node2D a b N idx) *
                (p1HatDerivFun (a 0) (b 0) (N 0) idx.1 (prodToBox1 p 0) *
                  p1HatFun (a 1) (b 1) (N 1) idx.2 (prodToBox1 p 1))) ^ 2 =
          ∫ p in Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)),
            (partialDeriv 0 u (prodToBox1 (p.1, p.2)) -
              ((1 - (p.2 - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 j.1)) - u (prodToBox1 (X0 i.1, X1 j.1))) / h0) +
              ((p.2 - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 i.1, X1 (j.1 + 1)))) / h0))) ^ 2 := by
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
          fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_
        have hcg := (q1_cell_grad_eq a b hab N hbd i j hs ht).1
        simp only [prodToBox1_apply] at hcg ⊢
        rw [hcg]
      rw [hcongr]
      have hc_cell : Continuous (fun p : ℝ × ℝ ↦
          (partialDeriv 0 u (prodToBox1 (p.1, p.2)) -
            ((1 - (p.2 - X1 j.1) / h1) *
              ((u (prodToBox1 (X0 (i.1 + 1), X1 j.1)) - u (prodToBox1 (X0 i.1, X1 j.1))) / h0) +
            ((p.2 - X1 j.1) / h1) *
              ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                u (prodToBox1 (X0 i.1, X1 (j.1 + 1)))) / h0))) ^ 2) :=
        (((continuous_partialDeriv hu1).comp hP_cont).sub
          (((continuous_const.sub ((continuous_snd.sub continuous_const).div_const _)).mul
            continuous_const).add (((continuous_snd.sub continuous_const).div_const _).mul
            continuous_const))).pow 2
      have hsub_int : IntegrableOn
          (fun p : ℝ × ℝ ↦
            (partialDeriv 0 u (prodToBox1 (p.1, p.2)) -
              ((1 - (p.2 - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 j.1)) -
                  u (prodToBox1 (X0 i.1, X1 j.1))) / h0) +
              ((p.2 - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 i.1, X1 (j.1 + 1)))) / h0))) ^ 2)
          (Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)))
          (volume.prod volume) := by
        have hkc : IsCompact (Icc (X0 i.1) (X0 (i.1 + 1)) ×ˢ Icc (X1 j.1) (X1 (j.1 + 1))) :=
          isCompact_Icc.prod isCompact_Icc
        obtain ⟨C, hC⟩ := hkc.exists_bound_of_continuousOn hc_cell.continuousOn
        refine (integrableOn_const (C := C)
          (hs := (measure_mono (Set.prod_mono Set.Ioo_subset_Icc_self
            Set.Ioo_subset_Icc_self)).trans_lt hkc.measure_lt_top |>.ne)).mono'
          hc_cell.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        exact hC p ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
      rw [Measure.volume_eq_prod, setIntegral_prod _ hsub_int]
      have hiter : ∫ s in Ioo (X0 i.1) (X0 (i.1 + 1)), ∫ t in Ioo (X1 j.1) (X1 (j.1 + 1)),
            (partialDeriv 0 u (prodToBox1 (s, t)) -
              ((1 - (t - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 j.1)) - u (prodToBox1 (X0 i.1, X1 j.1))) / h0) +
              ((t - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 i.1, X1 (j.1 + 1)))) / h0))) ^ 2 =
          ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
            (partialDeriv 0 u (prodToBox1 (s, t)) -
              ((1 - (t - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 j.1)) - u (prodToBox1 (X0 i.1, X1 j.1))) / h0) +
              ((t - X1 j.1) / h1) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 i.1, X1 (j.1 + 1)))) / h0))) ^ 2 := by
        simp only [intervalIntegral.integral_of_le h0lt.le, intervalIntegral.integral_of_le h1lt.le,
          integral_Ioc_eq_integral_Ioo]
      rw [hiter]
      simpa only [hst0, hst1] using (q1_cell_grad_err_sq_le h0lt h1lt hu).1
    have hcell_1_le : ∀ (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)),
        (∫ x in (prodToBox1 '' (Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)))),
          (partialDeriv 1 u x -
            ∑ idx : Fin (N 0) × Fin (N 1),
              u (q1Node2D a b N idx) *
                (p1HatFun (a 0) (b 0) (N 0) idx.1 (x 0) *
                  p1HatDerivFun (a 1) (b 1) (N 1) idx.2 (x 1))) ^ 2) ≤
        2 * h1 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
          partialDeriv 1 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2) +
        2 * h0 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
          partialDeriv 0 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2) := by
      intro i j
      have h0lt : X0 i.1 < X0 (i.1 + 1) := p1Node_strictMono (hab 0) (N 0) (Nat.lt_succ_self _)
      have h1lt : X1 j.1 < X1 (j.1 + 1) := p1Node_strictMono (hab 1) (N 1) (Nat.lt_succ_self _)
      have hst0 : X0 (i.1 + 1) - X0 i.1 = h0 := p1Node_step (a 0) (b 0) (N 0) i.1
      have hst1 : X1 (j.1 + 1) - X1 j.1 = h1 := p1Node_step (a 1) (b 1) (N 1) j.1
      rw [← volume_preserving_prodToBox1.setIntegral_preimage_emb
        prodToBox1.measurableEmbedding _ _,
        prodToBox1.preimage_image]
      have hcongr : ∫ p in Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)),
          (partialDeriv 1 u (prodToBox1 p) -
            ∑ idx : Fin (N 0) × Fin (N 1),
              u (q1Node2D a b N idx) *
                (p1HatFun (a 0) (b 0) (N 0) idx.1 (prodToBox1 p 0) *
                  p1HatDerivFun (a 1) (b 1) (N 1) idx.2 (prodToBox1 p 1))) ^ 2 =
          ∫ p in Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)),
            (partialDeriv 1 u (prodToBox1 (p.1, p.2)) -
              ((1 - (p.1 - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 i.1, X1 (j.1 + 1))) - u (prodToBox1 (X0 i.1, X1 j.1))) / h1) +
              ((p.1 - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 (i.1 + 1), X1 j.1))) / h1))) ^ 2 := by
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
          fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_
        have hcg := (q1_cell_grad_eq a b hab N hbd i j hs ht).2
        simp only [prodToBox1_apply] at hcg ⊢
        rw [hcg]
      rw [hcongr]
      have hc_cell : Continuous (fun p : ℝ × ℝ ↦
          (partialDeriv 1 u (prodToBox1 (p.1, p.2)) -
            ((1 - (p.1 - X0 i.1) / h0) *
              ((u (prodToBox1 (X0 i.1, X1 (j.1 + 1))) - u (prodToBox1 (X0 i.1, X1 j.1))) / h1) +
            ((p.1 - X0 i.1) / h0) *
              ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                u (prodToBox1 (X0 (i.1 + 1), X1 j.1))) / h1))) ^ 2) :=
        (((continuous_partialDeriv hu1).comp hP_cont).sub
          (((continuous_const.sub ((continuous_fst.sub continuous_const).div_const _)).mul
            continuous_const).add (((continuous_fst.sub continuous_const).div_const _).mul
            continuous_const))).pow 2
      have hsub_int : IntegrableOn
          (fun p : ℝ × ℝ ↦
            (partialDeriv 1 u (prodToBox1 (p.1, p.2)) -
              ((1 - (p.1 - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 i.1, X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 i.1, X1 j.1))) / h1) +
              ((p.1 - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 (i.1 + 1), X1 j.1))) / h1))) ^ 2)
          (Ioo (X0 i.1) (X0 (i.1 + 1)) ×ˢ Ioo (X1 j.1) (X1 (j.1 + 1)))
          (volume.prod volume) := by
        have hkc : IsCompact (Icc (X0 i.1) (X0 (i.1 + 1)) ×ˢ Icc (X1 j.1) (X1 (j.1 + 1))) :=
          isCompact_Icc.prod isCompact_Icc
        obtain ⟨C, hC⟩ := hkc.exists_bound_of_continuousOn hc_cell.continuousOn
        refine (integrableOn_const (C := C)
          (hs := (measure_mono (Set.prod_mono Set.Ioo_subset_Icc_self
            Set.Ioo_subset_Icc_self)).trans_lt hkc.measure_lt_top |>.ne)).mono'
          hc_cell.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        exact hC p ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
      rw [Measure.volume_eq_prod, setIntegral_prod _ hsub_int]
      have hiter : ∫ s in Ioo (X0 i.1) (X0 (i.1 + 1)), ∫ t in Ioo (X1 j.1) (X1 (j.1 + 1)),
            (partialDeriv 1 u (prodToBox1 (s, t)) -
              ((1 - (s - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 i.1, X1 (j.1 + 1))) - u (prodToBox1 (X0 i.1, X1 j.1))) / h1) +
              ((s - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 (i.1 + 1), X1 j.1))) / h1))) ^ 2 =
          ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
            (partialDeriv 1 u (prodToBox1 (s, t)) -
              ((1 - (s - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 i.1, X1 (j.1 + 1))) - u (prodToBox1 (X0 i.1, X1 j.1))) / h1) +
              ((s - X0 i.1) / h0) *
                ((u (prodToBox1 (X0 (i.1 + 1), X1 (j.1 + 1))) -
                  u (prodToBox1 (X0 (i.1 + 1), X1 j.1))) / h1))) ^ 2 := by
        simp only [intervalIntegral.integral_of_le h0lt.le, intervalIntegral.integral_of_le h1lt.le,
          integral_Ioc_eq_integral_Ioo]
      rw [hiter]
      simpa only [hst0, hst1] using (q1_cell_grad_err_sq_le h0lt h1lt hu).2
    have h0_sum : ‖h1ZeroGrad a b 0 e‖ ^ 2 ≤
        2 * h0 ^ 2 * (∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 0 u) x ^ 2) +
        2 * h1 ^ 2 * (∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 1 u) x ^ 2) := by
      rw [he0_eq]
      calc ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1), _
          ≤ ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
              (2 * h0 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 0 (partialDeriv 0 u) (prodToBox1 (s, t)) ^ 2) +
              2 * h1 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 0 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell_0_le i j
        _ = 2 * h0 ^ 2 * (∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
              ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 0 (partialDeriv 0 u) (prodToBox1 (s, t)) ^ 2) +
            2 * h1 ^ 2 * (∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
              ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 0 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = _ := by rw [hsum_d00, hsum_d01]
    have h1_sum : ‖h1ZeroGrad a b 1 e‖ ^ 2 ≤
        2 * h1 ^ 2 * (∫ x in boxDomain a b, partialDeriv 1 (partialDeriv 1 u) x ^ 2) +
        2 * h0 ^ 2 * (∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 1 u) x ^ 2) := by
      rw [he1_eq]
      calc ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1), _
          ≤ ∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
              (2 * h1 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 1 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2) +
              2 * h0 ^ 2 * (∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 0 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell_1_le i j
        _ = 2 * h1 ^ 2 * (∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
              ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 1 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2) +
            2 * h0 ^ 2 * (∑ i : Fin (N 0 + 1), ∑ j : Fin (N 1 + 1),
              ∫ s in (X0 i.1)..(X0 (i.1 + 1)), ∫ t in (X1 j.1)..(X1 (j.1 + 1)),
                partialDeriv 0 (partialDeriv 1 u) (prodToBox1 (s, t)) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = _ := by rw [hsum_d11, hsum_d01]
    have h0sq : h0 ^ 2 ≤ h ^ 2 :=
      pow_le_pow_left₀ (p1MeshSize_pos (hab 0) (N 0)).le (le_max_left _ _) 2
    have h1sq : h1 ^ 2 ≤ h ^ 2 :=
      pow_le_pow_left₀ (p1MeshSize_pos (hab 1) (N 1)).le (le_max_right _ _) 2
    have hi_d00 : IntegrableOn (fun x ↦ partialDeriv 0 (partialDeriv 0 u) x ^ 2)
        (boxDomain a b) volume := by
      obtain ⟨C, hC⟩ := (isCompact_boxClosure a b).exists_bound_of_continuousOn
        ((continuous_partialDeriv_second hu 0 0).pow 2).continuousOn
      refine (integrableOn_const (C := C)
        (hs := (measure_mono (boxDomain_subset_boxClosure a b)).trans_lt
          (isCompact_boxClosure a b).measure_lt_top |>.ne)).mono'
        ((continuous_partialDeriv_second hu 0 0).pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxDomain a b)] with x hx
      exact hC x (boxDomain_subset_boxClosure a b hx)
    have hi_d01 : IntegrableOn (fun x ↦ partialDeriv 0 (partialDeriv 1 u) x ^ 2)
        (boxDomain a b) volume := by
      obtain ⟨C, hC⟩ := (isCompact_boxClosure a b).exists_bound_of_continuousOn
        ((continuous_partialDeriv_second hu 0 1).pow 2).continuousOn
      refine (integrableOn_const (C := C)
        (hs := (measure_mono (boxDomain_subset_boxClosure a b)).trans_lt
          (isCompact_boxClosure a b).measure_lt_top |>.ne)).mono'
        ((continuous_partialDeriv_second hu 0 1).pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxDomain a b)] with x hx
      exact hC x (boxDomain_subset_boxClosure a b hx)
    have hi_d11 : IntegrableOn (fun x ↦ partialDeriv 1 (partialDeriv 1 u) x ^ 2)
        (boxDomain a b) volume := by
      obtain ⟨C, hC⟩ := (isCompact_boxClosure a b).exists_bound_of_continuousOn
        ((continuous_partialDeriv_second hu 1 1).pow 2).continuousOn
      refine (integrableOn_const (C := C)
        (hs := (measure_mono (boxDomain_subset_boxClosure a b)).trans_lt
          (isCompact_boxClosure a b).measure_lt_top |>.ne)).mono'
        ((continuous_partialDeriv_second hu 1 1).pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxDomain a b)] with x hx
      exact hC x (boxDomain_subset_boxClosure a b hx)
    have hnn_d00 : 0 ≤ ∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 0 u) x ^ 2 :=
      setIntegral_nonneg (measurableSet_boxDomain a b) fun _ _ ↦ sq_nonneg _
    have hnn_d01 : 0 ≤ ∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 1 u) x ^ 2 :=
      setIntegral_nonneg (measurableSet_boxDomain a b) fun _ _ ↦ sq_nonneg _
    have hnn_d11 : 0 ≤ ∫ x in boxDomain a b, partialDeriv 1 (partialDeriv 1 u) x ^ 2 :=
      setIntegral_nonneg (measurableSet_boxDomain a b) fun _ _ ↦ sq_nonneg _
    have hhess_eq : hessianL2Sq a b u =
        (∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 0 u) x ^ 2) +
        2 * (∫ x in boxDomain a b, partialDeriv 0 (partialDeriv 1 u) x ^ 2) +
        (∫ x in boxDomain a b, partialDeriv 1 (partialDeriv 1 u) x ^ 2) := by
      unfold hessianL2Sq
      have h1 := integral_add (hi_d00.add (hi_d01.const_mul 2)) hi_d11
      have h2 := integral_add hi_d00 (hi_d01.const_mul 2)
      have h3 := integral_const_mul (2 : ℝ)
        (fun x ↦ partialDeriv 0 (partialDeriv 1 u) x ^ 2)
        (μ := volume.restrict (boxDomain a b))
      dsimp only [Pi.add_apply] at h1 h2
      linarith
    rw [hhess_eq]
    nlinarith
  have hpoinc := poincare_boxH1Zero_norm_sq a b hab 0 e
  rw [Fin.sum_univ_two] at hpoinc
  have hhess_nn : 0 ≤ hessianL2Sq a b u :=
    setIntegral_nonneg (measurableSet_boxDomain a b) fun _ _ ↦ by positivity
  have hh_nn : 0 ≤ h := le_trans (p1MeshSize_pos (hab 0) (N 0)).le (le_max_left _ _)
  refine (sq_le_sq₀ (norm_nonneg e)
    (mul_nonneg (mul_nonneg (q1InterpConst_nonneg a b) hh_nn) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, mul_pow, q1InterpConst, Real.sq_sqrt (by positivity)]
  change ‖e‖ ^ 2 ≤ _ * (√(hessianL2Sq a b u)) ^ 2
  rw [Real.sq_sqrt hhess_nn]
  nlinarith [hpoinc, hcell_bound, sq_nonneg (b 0 - a 0)]

/-- **Optimal `O(h)` `H¹` Galerkin error estimate for 2D `Q1` FEM**: for the constant-coefficient
uniformly elliptic Dirichlet form `-κ_c Δy + c₀ y = f` (`κ_c > 0`, `c₀ ≥ 0`) on a rectangular box,
the `Q1` Galerkin solution satisfies
`‖y - yh‖_{H¹} ≤ (‖a_D‖ / c) * q1InterpConst a b * max h₀ h₁ * hessianL2 a b u`. -/
@[main_result, folklore]
theorem q1_galerkin2D_h1_error_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (κ_c c₀ : ℝ) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) (N : Fin 2 → ℕ)
    (ℓ : StrongDual ℝ (BoxH1Zero a b))
    {u : BoxSpace 1 → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u)
    (hbd : ∀ x ∈ frontier (boxDomain a b), u x = 0) :
    let aD := ellipticDirichletForm a b (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const
      hκ.le hc₀ (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
    let haD := ellipticDirichletForm_isCoercive a b hab (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const
      hκ hκ.le hc₀ (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ hc₀)
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
    let c := κ_c / (1 + (b 0 - a 0) ^ 2)
    let y := solutionOperator aD haD ℓ
    let yh := galerkinSolutionOperator aD haD (q1Space2D a b hab N) ℓ
    (∀ k : Fin 2, (h1ZeroGrad a b k y : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] partialDeriv k u) →
    ‖y - (yh : BoxH1Zero a b)‖ ≤
      (‖aD‖ / c) * q1InterpConst a b *
        max (p1MeshSize (a 0) (b 0) (N 0)) (p1MeshSize (a 1) (b 1) (N 1)) *
        hessianL2 a b u := by
  intro aD haD c y yh hgrad
  have hc_pos : 0 < c := by positivity
  have hco : ∀ v : BoxH1Zero a b, c * ‖v‖ * ‖v‖ ≤ aD v v := by
    intro v
    dsimp only [aD]
    rw [ellipticDirichletForm_apply]
    have hdiff : ∀ i : Fin 2,
        κ_c * ‖h1ZeroGrad a b i v‖ ^ 2 ≤
          ⟪lpMulOp (boxMeasure a b) (fun _ ↦ κ_c) aestronglyMeasurable_const hκ.le
            (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
            (h1ZeroGrad a b i v), h1ZeroGrad a b i v⟫_ℝ := fun i ↦
      inner_lpMulOp_self_ge (boxMeasure a b) (fun _ ↦ κ_c) aestronglyMeasurable_const hκ.le hκ.le
        (Eventually.of_forall fun _ ↦ le_rfl)
        (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ]) (h1ZeroGrad a b i v)
    have hreac : 0 ≤
        ⟪lpMulOp (boxMeasure a b) (fun _ ↦ c₀) aestronglyMeasurable_const hc₀
          (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
          (h1ZeroVal a b v), h1ZeroVal a b v⟫_ℝ := by
      simpa using inner_lpMulOp_self_ge (boxMeasure a b) (fun _ ↦ c₀)
        aestronglyMeasurable_const le_rfl hc₀
        (Eventually.of_forall fun _ ↦ hc₀)
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]) (h1ZeroVal a b v)
    have hsum : κ_c * ∑ i : Fin 2, ‖h1ZeroGrad a b i v‖ ^ 2 ≤
        ∑ i : Fin 2,
          ⟪lpMulOp (boxMeasure a b) (fun _ ↦ κ_c) aestronglyMeasurable_const hκ.le
            (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
            (h1ZeroGrad a b i v), h1ZeroGrad a b i v⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hdiff i
    have hpoinc : ‖v‖ ^ 2 ≤ (1 + (b 0 - a 0) ^ 2) * ∑ i : Fin 2, ‖h1ZeroGrad a b i v‖ ^ 2 :=
      poincare_boxH1Zero_norm_sq a b hab 0 v
    have hdiv : c * ‖v‖ ^ 2 ≤ κ_c * ∑ i : Fin 2, ‖h1ZeroGrad a b i v‖ ^ 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc κ_c * ‖v‖ ^ 2
          ≤ κ_c * ((1 + (b 0 - a 0) ^ 2) * ∑ i : Fin 2, ‖h1ZeroGrad a b i v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpoinc hκ.le
        _ = (κ_c * ∑ i : Fin 2, ‖h1ZeroGrad a b i v‖ ^ 2) * (1 + (b 0 - a 0) ^ 2) := by ring
    linarith [mul_assoc c ‖v‖ ‖v‖, sq ‖v‖]
  have hcea := galerkin_error_le aD haD (q1Space2D a b hab N) hc_pos hco ℓ
    (q1Interpolant2D a b hab N u)
  have hint := q1Interpolant2D_h1_err_le a b hab N hu hbd hgrad
  calc ‖y - (yh : BoxH1Zero a b)‖
      ≤ (‖aD‖ / c) * ‖y - (q1Interpolant2D a b hab N u : BoxH1Zero a b)‖ := hcea
    _ ≤ (‖aD‖ / c) * (q1InterpConst a b *
          max (p1MeshSize (a 0) (b 0) (N 0)) (p1MeshSize (a 1) (b 1) (N 1)) *
          hessianL2 a b u) :=
        mul_le_mul_of_nonneg_left hint (div_nonneg (norm_nonneg _) hc_pos.le)
    _ = _ := by ring

end Q1InterpolationError

end OptimizationDynamics.PDE.Elliptic

