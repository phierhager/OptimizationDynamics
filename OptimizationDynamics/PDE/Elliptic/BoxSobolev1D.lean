/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.BoxSobolev
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OptimizationDynamics.Meta.Provenance

/-!
# 1D Bounded-Domain Sobolev Theory: Compact Embedding, `H²` Regularity, and Piecewise-`C¹`

Specializing `BoxH1` and `BoxH1Zero` to 1D open intervals `(α, β)` (`n = 0`), we prove:
- Isometric identification `intervalL2Equiv` between `L²(boxMeasure (const1 α) (const1 β))` and
  `L²(volume.restrict (Ioo α β))`.
- Canonical `1/2`-Hölder continuous representative `contRep1D` on `BoxH1Zero1D α β`, giving
  the 1D Sobolev embedding `‖u‖_{L^∞(α,β)} ≤ √(β - α) ‖u'‖_{L²(α,β)}`.
- `boxH1Zero1D_compact_embedding`: Rellich–Kondrachov compact embedding `H¹₀(α, β) ↪ L²(α, β)`
  via Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`).
- `mem_boxH1Zero1D_of_integral_eq_zero`, `mem_boxH1_1D_of_antideriv`, and `du_bois_reymond_1d`.
- `dirichlet1D_h2_regularity`: 1D `H²` elliptic regularity for constant-coefficient uniformly
  elliptic Dirichlet problems `-κ y'' + c₀ y = f` (`y' ∈ H¹(α, β)`, `‖y''‖_{L²} ≤ C ‖f‖_{L²}`).
- `mem_boxH1Zero1D_of_piecewiseLinear`: membership of continuous piecewise-linear functions
  (e.g. P1 FEM hat functions and nodal interpolants) in `BoxH1Zero1D α β`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal BoundedContinuousFunction

namespace OptimizationDynamics.PDE.Elliptic

section OneDimIdentification

/-- Constant `Fin 1 → ℝ` endpoint vector for 1D intervals `(α, β)`. -/
def const1 (c : ℝ) : Fin 1 → ℝ := fun _ ↦ c

/-- Canonical point in `BoxSpace 0 = EuclideanSpace ℝ (Fin 1)` with coordinate `t`. -/
def pt1D (t : ℝ) : BoxSpace 0 := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

/-- Coordinate projection `BoxSpace 0 →L[ℝ] ℝ`. -/
def coord0L : BoxSpace 0 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

/-- 1D open interval `H¹(α, β)` Sobolev space. -/
abbrev BoxH1OneD (α β : ℝ) : Submodule ℝ (SobolevAmbient (const1 α) (const1 β)) :=
  BoxH1 (const1 α) (const1 β)

/-- 1D open interval `H¹₀(α, β)` homogeneous Dirichlet Sobolev space. -/
abbrev BoxH1Zero1D (α β : ℝ) : Submodule ℝ (SobolevAmbient (const1 α) (const1 β)) :=
  BoxH1Zero (const1 α) (const1 β)

/-- Lebesgue measure restricted to the open interval `(α, β)`. -/
abbrev intervalMeasure (α β : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ioo α β)

lemma coord0L_apply (x : BoxSpace 0) : coord0L x = x 0 := rfl

lemma coord0L_pt1D (t : ℝ) : coord0L (pt1D t) = t := rfl

lemma pt1D_coord0L (x : BoxSpace 0) : pt1D (coord0L x) = x := by
  ext i; fin_cases i; rfl

lemma pt1D_mem_boxDomain_iff (α β t : ℝ) :
    pt1D t ∈ boxDomain (const1 α) (const1 β) ↔ t ∈ Ioo α β := by
  simp [boxDomain, pt1D, const1, mem_ofPred_eq]

lemma coord0L_mem_interval_iff (α β : ℝ) (x : BoxSpace 0) :
    coord0L x ∈ Ioo α β ↔ x ∈ boxDomain (const1 α) (const1 β) := by
  rw [← pt1D_mem_boxDomain_iff, pt1D_coord0L]

instance instIsFiniteMeasureIntervalMeasure (α β : ℝ) :
    IsFiniteMeasure (intervalMeasure α β) := by
  constructor
  rw [intervalMeasure, Measure.restrict_apply_univ]
  exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top

/-- Measurable equivalence `ℝ ≃ᵐ BoxSpace 0` given by `t ↦ pt1D t`. -/
def equiv1D : ℝ ≃ᵐ BoxSpace 0 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma equiv1D_apply (t : ℝ) : equiv1D t = pt1D t := rfl

lemma equiv1D_symm_apply (x : BoxSpace 0) : equiv1D.symm x = coord0L x := rfl

lemma volume_preserving_equiv1D : MeasurePreserving equiv1D volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

lemma measurePreserving_pt1D (α β : ℝ) :
    MeasurePreserving pt1D (intervalMeasure α β) (boxMeasure (const1 α) (const1 β)) := by
  have hpre : equiv1D ⁻¹' boxDomain (const1 α) (const1 β) = Ioo α β := by
    ext t; exact pt1D_mem_boxDomain_iff α β t
  have hmp : MeasurePreserving equiv1D
      ((volume : Measure ℝ).restrict (Ioo α β))
      ((volume : Measure (BoxSpace 0)).restrict (boxDomain (const1 α) (const1 β))) := by
    rw [← hpre]
    exact volume_preserving_equiv1D.restrict_preimage
      (measurableSet_boxDomain (const1 α) (const1 β))
  exact hmp

lemma measurePreserving_coord0L (α β : ℝ) :
    MeasurePreserving coord0L (boxMeasure (const1 α) (const1 β)) (intervalMeasure α β) := by
  have hpre : equiv1D.symm ⁻¹' Ioo α β = boxDomain (const1 α) (const1 β) := by
    ext x; exact coord0L_mem_interval_iff α β x
  have hmp : MeasurePreserving equiv1D.symm
      ((volume : Measure (BoxSpace 0)).restrict (boxDomain (const1 α) (const1 β)))
      ((volume : Measure ℝ).restrict (Ioo α β)) := by
    rw [← hpre]; exact volume_preserving_equiv1D.symm.restrict_preimage measurableSet_Ioo
  exact hmp

/-- Isometric identification `L²(boxMeasure (const1 α) (const1 β)) ≃ₗᵢ[ℝ] L²(Ioo α β)`. -/
def boxToIntervalL2 (α β : ℝ) :
    Lp ℝ 2 (boxMeasure (const1 α) (const1 β)) ≃ₗᵢ[ℝ] Lp ℝ 2 (intervalMeasure α β) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ pt1D (measurePreserving_pt1D α β)
  invFun := Lp.compMeasurePreservingₗ ℝ coord0L (measurePreserving_coord0L α β)
  left_inv u := by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving pt1D (measurePreserving_pt1D α β) u)
      (measurePreserving_coord0L α β)
    have h2 := Lp.coeFn_compMeasurePreserving u (measurePreserving_pt1D α β)
    exact h1.trans ((h2.comp_tendsto
      (measurePreserving_coord0L α β).quasiMeasurePreserving.tendsto_ae).trans
      (Eventually.of_forall fun x ↦ by simp [pt1D_coord0L]))
  right_inv v := by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving coord0L (measurePreserving_coord0L α β) v)
      (measurePreserving_pt1D α β)
    have h2 := Lp.coeFn_compMeasurePreserving v (measurePreserving_coord0L α β)
    exact h1.trans ((h2.comp_tendsto
      (measurePreserving_pt1D α β).quasiMeasurePreserving.tendsto_ae).trans
      (Eventually.of_forall fun t ↦ by simp [coord0L_pt1D]))
  norm_map' u := Lp.norm_compMeasurePreserving u (measurePreserving_pt1D α β)

lemma boxToIntervalL2_inner (α β : ℝ)
    (u v : Lp ℝ 2 (boxMeasure (const1 α) (const1 β))) :
    ⟪boxToIntervalL2 α β u, boxToIntervalL2 α β v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (boxToIntervalL2 α β).inner_map_map u v

lemma boxToIntervalL2_symm_inner (α β : ℝ) (u v : Lp ℝ 2 (intervalMeasure α β)) :
    ⟪(boxToIntervalL2 α β).symm u, (boxToIntervalL2 α β).symm v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (boxToIntervalL2 α β).symm.inner_map_map u v

lemma memLp_interval_of_continuous (α β : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (intervalMeasure α β) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [intervalMeasure, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ hC t (Ioo_subset_Icc_self ht)

lemma continuous_pt1D : Continuous pt1D :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

lemma boxToIntervalL2_toLp (α β : ℝ) {f : BoxSpace 0 → ℝ} (hf : Continuous f) :
    boxToIntervalL2 α β ((memLp_box_of_continuous (const1 α) (const1 β) hf).toLp f) =
      (memLp_interval_of_continuous α β (hf.comp continuous_pt1D)).toLp
        (fun t ↦ f (pt1D t)) := by
  refine Lp.ext ?_
  have h1 : boxToIntervalL2 α β ((memLp_box_of_continuous (const1 α) (const1 β) hf).toLp f) =ᵐ[
      intervalMeasure α β] fun t ↦
        ((memLp_box_of_continuous (const1 α) (const1 β) hf).toLp f) (pt1D t) :=
    Lp.coeFn_compMeasurePreserving _ (measurePreserving_pt1D α β)
  have h2 : (memLp_box_of_continuous (const1 α) (const1 β) hf).toLp f =ᵐ[
      boxMeasure (const1 α) (const1 β)] f :=
    MemLp.coeFn_toLp _
  have h2' := h2.comp_tendsto (measurePreserving_pt1D α β).quasiMeasurePreserving.tendsto_ae
  exact (h1.trans h2').trans (MemLp.coeFn_toLp _).symm

lemma interval_inner_toLp_eq_integral (α β : ℝ) (hαβ : α ≤ β) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ⟪(memLp_interval_of_continuous α β hf).toLp f,
        (memLp_interval_of_continuous α β hg).toLp g⟫_ℝ =
      ∫ s in α..β, f s * g s := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo]
  change ∫ s, _ ∂(intervalMeasure α β) = ∫ s, f s * g s ∂(intervalMeasure α β)
  refine integral_congr_ae ?_
  filter_upwards [(memLp_interval_of_continuous α β hf).coeFn_toLp,
    (memLp_interval_of_continuous α β hg).coeFn_toLp] with s hfs hgs
  rw [hfs, hgs, real_inner_comm]; rfl

lemma interval_norm_sq_eq_integral (α β : ℝ) (hαβ : α ≤ β) {f : ℝ → ℝ} (hf : Continuous f) :
    ‖(memLp_interval_of_continuous α β hf).toLp f‖ ^ 2 = ∫ s in α..β, f s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, interval_inner_toLp_eq_integral α β hαβ hf hf]
  congr 1; ext s; ring

/-- Scalar `L²(α, β)` value projection for `u : BoxH1Zero1D α β`. -/
def h1ZeroVal1D (α β : ℝ) : BoxH1Zero1D α β →L[ℝ] Lp ℝ 2 (intervalMeasure α β) :=
  (boxToIntervalL2 α β).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (h1ZeroVal (const1 α) (const1 β))
/-- Scalar `L²(α, β)` weak derivative projection for `u : BoxH1Zero1D α β`. -/
def h1ZeroDeriv1D (α β : ℝ) : BoxH1Zero1D α β →L[ℝ] Lp ℝ 2 (intervalMeasure α β) :=
  (boxToIntervalL2 α β).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (h1ZeroGrad (const1 α) (const1 β) 0)
/-- Scalar `L²(α, β)` value projection for `u : BoxH1OneD α β`. -/
def h1Val1D (α β : ℝ) : BoxH1OneD α β →L[ℝ] Lp ℝ 2 (intervalMeasure α β) :=
  (boxToIntervalL2 α β).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (h1Val (const1 α) (const1 β))
/-- Scalar `L²(α, β)` weak derivative projection for `u : BoxH1OneD α β`. -/
def h1Deriv1D (α β : ℝ) : BoxH1OneD α β →L[ℝ] Lp ℝ 2 (intervalMeasure α β) :=
  (boxToIntervalL2 α β).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (h1Grad (const1 α) (const1 β) 0)

lemma h1ZeroVal1D_norm (α β : ℝ) (u : BoxH1Zero1D α β) :
    ‖h1ZeroVal1D α β u‖ = ‖h1ZeroVal (const1 α) (const1 β) u‖ := (boxToIntervalL2 α β).norm_map _
lemma h1ZeroDeriv1D_norm (α β : ℝ) (u : BoxH1Zero1D α β) :
    ‖h1ZeroDeriv1D α β u‖ = ‖h1ZeroGrad (const1 α) (const1 β) 0 u‖ :=
  (boxToIntervalL2 α β).norm_map _
lemma h1Val1D_norm (α β : ℝ) (u : BoxH1OneD α β) :
    ‖h1Val1D α β u‖ = ‖h1Val (const1 α) (const1 β) u‖ := (boxToIntervalL2 α β).norm_map _
lemma h1Deriv1D_norm (α β : ℝ) (u : BoxH1OneD α β) :
    ‖h1Deriv1D α β u‖ = ‖h1Grad (const1 α) (const1 β) 0 u‖ := (boxToIntervalL2 α β).norm_map _

lemma h1ZeroVal1D_embedC1c (α β : ℝ) (φ : c1cSubmodule (const1 α) (const1 β)) :
    h1ZeroVal1D α β (embedC1cH1Zero (const1 α) (const1 β) φ) =
      (memLp_interval_of_continuous α β ((c1c_contDiff φ).continuous.comp continuous_pt1D)).toLp
        (fun t ↦ φ.1 (pt1D t)) := by
  change boxToIntervalL2 α β (h1ZeroVal (const1 α) (const1 β)
    (embedC1cH1Zero (const1 α) (const1 β) φ)) = _
  rw [h1ZeroVal_embedC1cH1Zero, boxToIntervalL2_toLp α β (c1c_contDiff φ).continuous]

lemma h1ZeroDeriv1D_embedC1c (α β : ℝ) (φ : c1cSubmodule (const1 α) (const1 β)) :
    h1ZeroDeriv1D α β (embedC1cH1Zero (const1 α) (const1 β) φ) =
      (memLp_interval_of_continuous α β
        ((continuous_partialDeriv (i := 0) (c1c_contDiff φ)).comp continuous_pt1D)).toLp
        (fun t ↦ partialDeriv 0 φ.1 (pt1D t)) := by
  exact (congr_arg (boxToIntervalL2 α β)
    (h1ZeroGrad_embedC1cH1Zero (const1 α) (const1 β) 0 φ)).trans
    (boxToIntervalL2_toLp α β (continuous_partialDeriv (i := 0) (c1c_contDiff φ)))

lemma h1Val1D_embedC1 (α β : ℝ) (φ : c1Submodule 0) :
    h1Val1D α β (embedC1H1 (const1 α) (const1 β) φ) =
      (memLp_interval_of_continuous α β ((c1_contDiff φ).continuous.comp continuous_pt1D)).toLp
        (fun t ↦ φ.1 (pt1D t)) :=
  (congr_arg (boxToIntervalL2 α β) (h1Val_embedC1H1 (const1 α) (const1 β) φ)).trans
    (boxToIntervalL2_toLp α β (c1_contDiff φ).continuous)

lemma h1Deriv1D_embedC1 (α β : ℝ) (φ : c1Submodule 0) :
    h1Deriv1D α β (embedC1H1 (const1 α) (const1 β) φ) =
      (memLp_interval_of_continuous α β
        ((continuous_partialDeriv (i := 0) (c1_contDiff φ)).comp continuous_pt1D)).toLp
        (fun t ↦ partialDeriv 0 φ.1 (pt1D t)) :=
  (congr_arg (boxToIntervalL2 α β) (h1Grad_embedC1H1 (const1 α) (const1 β) 0 φ)).trans
    (boxToIntervalL2_toLp α β (continuous_partialDeriv (i := 0) (c1_contDiff φ)))

lemma pt1D_hasDerivAt (t : ℝ) : HasDerivAt pt1D (EuclideanSpace.single (0 : Fin 1) 1) t := by
  have h : pt1D = fun r ↦ slicePoint (0 : Fin 1) r (fun _ : Fin 0 ↦ 0) := by
    ext r i; fin_cases i; simp [pt1D, slicePoint]
  rw [h]; exact slicePoint_hasDerivAt 0 t (fun _ : Fin 0 ↦ 0)

lemma hasDerivAt_pt1D_comp {φ : BoxSpace 0 → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) (t : ℝ) :
    HasDerivAt (fun s ↦ φ (pt1D s)) (partialDeriv 0 φ (pt1D t)) t :=
  (hφ.differentiable one_ne_zero (pt1D t)).hasFDerivAt.comp_hasDerivAt t (pt1D_hasDerivAt t)

end OneDimIdentification

section CompactEmbeddingAndRegularity

lemma interval_l2_indicator_integrable {α β : ℝ} (g : Lp ℝ 2 (intervalMeasure α β)) :
    Integrable ((Ioo α β).indicator (g : ℝ → ℝ)) volume :=
  IntegrableOn.integrable_indicator ((Lp.memLp g).integrable one_le_two) measurableSet_Ioo

lemma interval_l2_indicator_memLp {α β : ℝ} (g : Lp ℝ 2 (intervalMeasure α β)) :
    MemLp ((Ioo α β).indicator (g : ℝ → ℝ)) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioo).mpr (Lp.memLp g)

lemma intervalIntegral_indicator_abs_le_sqrt_l2 {α β : ℝ} (_hαβ : α ≤ β)
    (g : Lp ℝ 2 (intervalMeasure α β)) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc α β) (hs₂ : s₂ ∈ Icc α β) :
    |∫ s in s₁..s₂, (Ioo α β).indicator (g : ℝ → ℝ) s| ≤ √|s₂ - s₁| * ‖g‖ := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · have h := this hs₂ hs₁ (le_of_not_ge hle)
    rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm] at h; exact h
  have hlen : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hle
  rw [abs_of_nonneg hlen]
  have hint_g := interval_l2_indicator_integrable g
  have hmem_g := interval_l2_indicator_memLp g
  have hint1 : IntervalIntegrable (fun s ↦ |(Ioo α β).indicator (g : ℝ → ℝ) s|) volume s₁ s₂ :=
    hint_g.abs.intervalIntegrable
  have hmem_sq : Integrable (fun s ↦ |(Ioo α β).indicator (g : ℝ → ℝ) s| ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem_g.integrable_sq
  have hint2 : IntervalIntegrable (fun s ↦ |(Ioo α β).indicator (g : ℝ → ℝ) s| ^ 2)
      volume s₁ s₂ :=
    hmem_sq.intervalIntegrable
  have hcs := intervalIntegral_sq_le hle hint1 hint2
  have hint_le : ∫ s in s₁..s₂, |(Ioo α β).indicator (g : ℝ → ℝ) s| ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hle]
    have hfull : ∫ s, |(Ioo α β).indicator (g : ℝ → ℝ) s| ^ 2 = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo α β
      · simp [hs, Real.norm_eq_abs]
      · simp [hs]
    rw [← hfull]
    exact setIntegral_le_integral hmem_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have habs_sq : (∫ s in s₁..s₂, (Ioo α β).indicator (g : ℝ → ℝ) s) ^ 2 ≤
      (√(s₂ - s₁) * ‖g‖) ^ 2 := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle
      (f := fun s ↦ (Ioo α β).indicator (g : ℝ → ℝ) s)
    have h2 : |∫ s in s₁..s₂, (Ioo α β).indicator (g : ℝ → ℝ) s| ^ 2 ≤
        (∫ s in s₁..s₂, |(Ioo α β).indicator (g : ℝ → ℝ) s|) ^ 2 :=
      sq_le_sq₀ (abs_nonneg _) (intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _) |>.mpr
        h1
    rw [sq_abs] at h2
    calc (∫ s in s₁..s₂, (Ioo α β).indicator (g : ℝ → ℝ) s) ^ 2
        ≤ (s₂ - s₁) * ∫ s in s₁..s₂, |(Ioo α β).indicator (g : ℝ → ℝ) s| ^ 2 := h2.trans hcs
      _ ≤ (s₂ - s₁) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left hint_le hlen
      _ = (√(s₂ - s₁) * ‖g‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hlen]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (by simpa [sq_abs] using habs_sq)

lemma intervalIntegral_sub_eq_of_l2 {α β : ℝ} (g : Lp ℝ 2 (intervalMeasure α β)) (s₁ s₂ : ℝ) :
    (∫ s in α..s₂, (Ioo α β).indicator (g : ℝ → ℝ) s) -
        (∫ s in α..s₁, (Ioo α β).indicator (g : ℝ → ℝ) s) =
      ∫ s in s₁..s₂, (Ioo α β).indicator (g : ℝ → ℝ) s := by
  have hint := interval_l2_indicator_integrable g
  linarith [intervalIntegral.integral_add_adjacent_intervals (a := α) (b := s₁) (c := s₂)
    hint.intervalIntegrable hint.intervalIntegrable]

/-- Canonical continuous representative of `u ∈ BoxH1Zero1D α β`: `contRep1D u t = ∫ α..t u'`. -/
def contRep1D (α β : ℝ) (u : BoxH1Zero1D α β) (t : ℝ) : ℝ :=
  ∫ s in α..t, (Ioo α β).indicator (h1ZeroDeriv1D α β u : ℝ → ℝ) s

/-- `1/2`-Hölder continuity of `contRep1D u` on `[α, β]`. -/
theorem contRep1D_sub_le (α β : ℝ) (hαβ : α ≤ β) (u : BoxH1Zero1D α β)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc α β) (hs₂ : s₂ ∈ Icc α β) :
    |contRep1D α β u s₂ - contRep1D α β u s₁| ≤
      √|s₂ - s₁| * ‖h1ZeroDeriv1D α β u‖ := by
  rw [contRep1D, contRep1D, intervalIntegral_sub_eq_of_l2]
  exact intervalIntegral_indicator_abs_le_sqrt_l2 hαβ (h1ZeroDeriv1D α β u) hs₁ hs₂

/-- Concrete 1D Sobolev `L^∞` embedding: `|u(t)| ≤ √(β - α) ‖u'‖_{L²}` for all `t ∈ [α, β]`. -/
@[main_result, folklore]
theorem contRep1D_abs_le (α β : ℝ) (hαβ : α ≤ β) (u : BoxH1Zero1D α β)
    {t : ℝ} (ht : t ∈ Icc α β) :
    |contRep1D α β u t| ≤ √(β - α) * ‖h1ZeroDeriv1D α β u‖ := by
  have h0 : contRep1D α β u α = 0 := by simp [contRep1D]
  have h := contRep1D_sub_le α β hαβ u (left_mem_Icc.mpr hαβ) ht
  rw [h0, sub_zero] at h
  have hlen : |t - α| ≤ β - α := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlen) (norm_nonneg _))

lemma contRep1D_add (α β : ℝ) (u v : BoxH1Zero1D α β) (t : ℝ) :
    contRep1D α β (u + v) t = contRep1D α β u t + contRep1D α β v t := by
  simp only [contRep1D, map_add]
  have hcoe := Lp.coeFn_add (h1ZeroDeriv1D α β u) (h1ZeroDeriv1D α β v)
  have hind : (Ioo α β).indicator ((h1ZeroDeriv1D α β u + h1ZeroDeriv1D α β v :
      Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) =ᵐ[volume]
      fun s ↦ (Ioo α β).indicator (h1ZeroDeriv1D α β u : ℝ → ℝ) s +
        (Ioo α β).indicator (h1ZeroDeriv1D α β v : ℝ → ℝ) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hcoe] with s hs
    by_cases hs0 : s ∈ Ioo α β
    · rw [indicator_of_mem hs0, hs hs0, Pi.add_apply, indicator_of_mem hs0,
        indicator_of_mem hs0]
    · simp [hs0]
  have h1 := interval_l2_indicator_integrable (h1ZeroDeriv1D α β u)
  have h2 := interval_l2_indicator_integrable (h1ZeroDeriv1D α β v)
  rw [← intervalIntegral.integral_add h1.intervalIntegrable h2.intervalIntegrable]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hind] with s hs _
  exact hs

lemma contRep1D_smul (α β : ℝ) (c : ℝ) (u : BoxH1Zero1D α β) (t : ℝ) :
    contRep1D α β (c • u) t = c * contRep1D α β u t := by
  simp only [contRep1D, map_smul]
  have hcoe := Lp.coeFn_smul c (h1ZeroDeriv1D α β u)
  have hind : (Ioo α β).indicator ((c • h1ZeroDeriv1D α β u :
      Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) =ᵐ[volume]
      fun s ↦ c * (Ioo α β).indicator (h1ZeroDeriv1D α β u : ℝ → ℝ) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hcoe] with s hs
    by_cases hs0 : s ∈ Ioo α β
    · rw [indicator_of_mem hs0, hs hs0, Pi.smul_apply, smul_eq_mul, indicator_of_mem hs0]
    · simp [hs0]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hind] with s hs _
  exact hs

private lemma c1c_vanish_1d {α β : ℝ} (φ : c1cSubmodule (const1 α) (const1 β)) :
    φ.1 (pt1D α) = 0 ∧ φ.1 (pt1D β) = 0 := by
  have ha : pt1D α ∉ boxDomain (const1 α) (const1 β) := fun h ↦ by
    have hlt := (pt1D_mem_boxDomain_iff α β α).mp h
    exact lt_irrefl α hlt.1
  have hb : pt1D β ∉ boxDomain (const1 α) (const1 β) := fun h ↦ by
    have hlt := (pt1D_mem_boxDomain_iff α β β).mp h
    exact lt_irrefl β hlt.2
  exact ⟨Function.notMem_support.mp (notMem_subset ((subset_tsupport _).trans φ.2.2) ha),
    Function.notMem_support.mp (notMem_subset ((subset_tsupport _).trans φ.2.2) hb)⟩

lemma contRep1D_embedC1c (α β : ℝ) (_hαβ : α < β) (φ : c1cSubmodule (const1 α) (const1 β))
    {t : ℝ} (ht : t ∈ Icc α β) :
    contRep1D α β (embedC1cH1Zero (const1 α) (const1 β) φ) t = φ.1 (pt1D t) := by
  rw [contRep1D, h1ZeroDeriv1D_embedC1c]
  have ha0 : φ.1 (pt1D α) = 0 := (c1c_vanish_1d φ).1
  let gCont := (continuous_partialDeriv (i := 0) (c1c_contDiff φ)).comp continuous_pt1D
  have hcoe : ((memLp_interval_of_continuous α β gCont).toLp (fun s ↦ partialDeriv 0 φ.1 (pt1D s)) :
      ℝ → ℝ) =ᵐ[intervalMeasure α β] fun s ↦ partialDeriv 0 φ.1 (pt1D s) := MemLp.coeFn_toLp _
  have hsub : Ioo α t ⊆ Ioo α β := Ioo_subset_Ioo_right ht.2
  have hae_sub : ((memLp_interval_of_continuous α β gCont).toLp
      (fun s ↦ partialDeriv 0 φ.1 (pt1D s)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo α t)]
      fun s ↦ partialDeriv 0 φ.1 (pt1D s) :=
    ae_restrict_of_ae_restrict_of_subset hsub hcoe
  have hcongr : ∫ s in α..t, (Ioo α β).indicator
      (((memLp_interval_of_continuous α β gCont).toLp
        (fun s ↦ partialDeriv 0 φ.1 (pt1D s)) : Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) s =
      ∫ s in α..t, partialDeriv 0 φ.1 (pt1D s) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_sub] with s hs hs_mem
    simp [hsub hs_mem, hs hs_mem]
  rw [hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_pt1D_comp (c1c_contDiff φ) s) (gCont.intervalIntegrable α t)
  rw [ha0, sub_zero] at hftc
  exact hftc

/-- Canonical bounded continuous embedding
`H¹₀(α, β) →L[ℝ] BoundedContinuousFunction (Icc α β) ℝ`. -/
def h1ZeroToBCF (α β : ℝ) (hαβ : α ≤ β) :
    BoxH1Zero1D α β →L[ℝ] (Icc α β →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun t ↦ contRep1D α β u t.1, continuous_iff_continuousAt.mpr fun t ↦ by
          rw [Metric.continuousAt_iff]
          intro ε hε
          by_cases hu : ‖h1ZeroDeriv1D α β u‖ = 0
          · refine ⟨1, one_pos, fun {s} _ ↦ ?_⟩
            have h := contRep1D_sub_le α β hαβ u t.2 s.2
            rw [hu, mul_zero] at h
            exact lt_of_le_of_lt h hε
          · have hpos : 0 < ‖h1ZeroDeriv1D α β u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
            refine ⟨(ε / (2 * ‖h1ZeroDeriv1D α β u‖)) ^ 2, by positivity, fun {s} hs ↦ ?_⟩
            have h := contRep1D_sub_le α β hαβ u t.2 s.2
            rw [Subtype.dist_eq, Real.dist_eq] at hs
            have hsq := (Real.sqrt_lt' (by positivity)).mpr hs
            calc dist (contRep1D α β u s.1) (contRep1D α β u t.1)
                = |contRep1D α β u s.1 - contRep1D α β u t.1| := Real.dist_eq _ _
              _ ≤ √|s.1 - t.1| * ‖h1ZeroDeriv1D α β u‖ := h
              _ < (ε / (2 * ‖h1ZeroDeriv1D α β u‖)) * ‖h1ZeroDeriv1D α β u‖ :=
                  mul_lt_mul_of_pos_right hsq hpos
              _ = ε / 2 := by field_simp [hpos.ne']
              _ < ε := half_lt_self hε⟩
      map_add' := fun u v ↦ by ext t; exact contRep1D_add α β u v t.1
      map_smul' := fun c u ↦ by ext t; exact contRep1D_smul α β c u t.1 }
    (√(β - α)) fun u ↦ by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      intro t
      have h1 := contRep1D_abs_le α β hαβ u t.2
      have h2 : ‖h1ZeroDeriv1D α β u‖ ≤ ‖u‖ := by
        rw [h1ZeroDeriv1D_norm]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [boxH1Zero_norm_sq]
          calc ‖h1ZeroGrad (const1 α) (const1 β) 0 u‖ ^ 2
              = ∑ j : Fin 1, ‖h1ZeroGrad (const1 α) (const1 β) j u‖ ^ 2 := by simp
            _ ≤ ‖h1ZeroVal (const1 α) (const1 β) u‖ ^ 2 +
                  ∑ j : Fin 1, ‖h1ZeroGrad (const1 α) (const1 β) j u‖ ^ 2 :=
                le_add_of_nonneg_left (sq_nonneg _))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- Boundary vanishing of `contRep1D u` at `α` and `β`. -/
theorem contRep1D_boundary (α β : ℝ) (hαβ : α < β) (u : BoxH1Zero1D α β) :
    contRep1D α β u α = 0 ∧ contRep1D α β u β = 0 := by
  refine ⟨by simp [contRep1D], ?_⟩
  have hdense := denseRange_embedC1cH1Zero (const1 α) (const1 β)
  have hcl : IsClosed {w : BoxH1Zero1D α β | contRep1D α β w β = 0} := by
    let evalB : BoxH1Zero1D α β →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun w ↦ contRep1D α β w β
        map_add' := fun u v ↦ contRep1D_add α β u v β
        map_smul' := fun c u ↦ contRep1D_smul α β c u β }
      (√(β - α)) fun w ↦ by
        refine (contRep1D_abs_le α β hαβ.le w (right_mem_Icc.mpr hαβ.le)).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        rw [h1ZeroDeriv1D_norm]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [boxH1Zero_norm_sq, Fin.sum_univ_one]
          exact le_add_of_nonneg_left (sq_nonneg _))
    exact isClosed_eq evalB.continuous continuous_const
  refine hdense.induction_on u hcl fun φ ↦ ?_
  rw [contRep1D_embedC1c α β hαβ φ (right_mem_Icc.mpr hαβ.le)]
  exact (c1c_vanish_1d φ).2

lemma projIcc_memLp (α β : ℝ) (hαβ : α ≤ β) (f : Icc α β →ᵇ ℝ) :
    MemLp (fun t ↦ f (projIcc α β hαβ t)) 2 (intervalMeasure α β) :=
  memLp_interval_of_continuous α β (f.continuous.comp continuous_projIcc)

/-- Continuous inclusion `(Icc α β →ᵇ ℝ) →L[ℝ] Lp ℝ 2 (intervalMeasure α β)`. -/
def bcfToIntervalL2 (α β : ℝ) (hαβ : α ≤ β) :
    (Icc α β →ᵇ ℝ) →L[ℝ] Lp ℝ 2 (intervalMeasure α β) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (projIcc_memLp α β hαβ f).toLp (fun t ↦ f (projIcc α β hαβ t))
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [(projIcc_memLp α β hαβ (f + g)).coeFn_toLp,
          (projIcc_memLp α β hαβ f).coeFn_toLp, (projIcc_memLp α β hαβ g).coeFn_toLp,
          Lp.coeFn_add ((projIcc_memLp α β hαβ f).toLp (fun t ↦ f (projIcc α β hαβ t)))
            ((projIcc_memLp α β hαβ g).toLp (fun t ↦ g (projIcc α β hαβ t)))]
          with t h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]; rfl
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [(projIcc_memLp α β hαβ (c • f)).coeFn_toLp,
          (projIcc_memLp α β hαβ f).coeFn_toLp,
          Lp.coeFn_smul c ((projIcc_memLp α β hαβ f).toLp (fun t ↦ f (projIcc α β hαβ t)))]
          with t h1 h2 h3
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]; rfl }
    (√(β - α)) fun f ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mp ?_
      change ‖(projIcc_memLp α β hαβ f).toLp (fun t ↦ f (projIcc α β hαβ t))‖ ^ 2 ≤ _
      have hc_cont : Continuous fun t ↦ f (projIcc α β hαβ t) :=
        f.continuous.comp continuous_projIcc
      rw [interval_norm_sq_eq_integral α β hαβ hc_cont, mul_pow,
        Real.sq_sqrt (sub_nonneg.mpr hαβ)]
      have hmono : ∫ s in α..β, f (projIcc α β hαβ s) ^ 2 ≤ ∫ _ in α..β, ‖f‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hαβ
          ((hc_cont.pow 2).intervalIntegrable (μ := volume) α β)
          intervalIntegrable_const fun s _ ↦ ?_
        exact sq_le_sq.mpr ((f.norm_coe_le_norm (projIcc α β hαβ s)).trans_eq
          (abs_of_nonneg (norm_nonneg f)).symm)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans_eq (by ring)

lemma bcfToIntervalL2_h1ZeroToBCF (α β : ℝ) (_hαβ : α < β) (u : BoxH1Zero1D α β) :
    bcfToIntervalL2 α β _hαβ.le (h1ZeroToBCF α β _hαβ.le u) = h1ZeroVal1D α β u := by
  have hcl : IsClosed {w : BoxH1Zero1D α β |
      bcfToIntervalL2 α β _hαβ.le (h1ZeroToBCF α β _hαβ.le w) = h1ZeroVal1D α β w} :=
    isClosed_eq ((bcfToIntervalL2 α β _hαβ.le).continuous.comp (h1ZeroToBCF α β _hαβ.le).continuous)
      (h1ZeroVal1D α β).continuous
  refine (denseRange_embedC1cH1Zero (const1 α) (const1 β)).induction_on u hcl fun φ ↦ ?_
  rw [h1ZeroVal1D_embedC1c]
  refine Lp.ext ?_
  let f := h1ZeroToBCF α β _hαβ.le (embedC1cH1Zero (const1 α) (const1 β) φ)
  have h1' : (bcfToIntervalL2 α β _hαβ.le f : ℝ → ℝ) =ᵐ[intervalMeasure α β]
      fun t ↦ f (projIcc α β _hαβ.le t) := (projIcc_memLp α β _hαβ.le f).coeFn_toLp
  have h2' : ((memLp_interval_of_continuous α β
      ((c1c_contDiff φ).continuous.comp continuous_pt1D)).toLp
      (fun t ↦ φ.1 (pt1D t)) : ℝ → ℝ) =ᵐ[intervalMeasure α β] fun t ↦ φ.1 (pt1D t) :=
    MemLp.coeFn_toLp _
  filter_upwards [h1', h2', ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht
  rw [ht1, ht2]
  have hpr : projIcc α β _hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem _hαβ.le (Ioo_subset_Icc_self ht)
  change f (projIcc α β _hαβ.le t) = φ.1 (pt1D t)
  rw [hpr]; exact contRep1D_embedC1c α β _hαβ φ (Ioo_subset_Icc_self ht)

lemma contRep1D_ae_eq (α β : ℝ) (hαβ : α < β) (u : BoxH1Zero1D α β) :
    (fun t ↦ contRep1D α β u t) =ᵐ[intervalMeasure α β] (h1ZeroVal1D α β u : ℝ → ℝ) := by
  rw [← bcfToIntervalL2_h1ZeroToBCF α β hαβ u]
  have hcoe : (bcfToIntervalL2 α β hαβ.le (h1ZeroToBCF α β hαβ.le u) : ℝ → ℝ) =ᵐ[
      intervalMeasure α β] fun t ↦ (h1ZeroToBCF α β hαβ.le u) (projIcc α β hαβ.le t) :=
    (projIcc_memLp α β hαβ.le (h1ZeroToBCF α β hαβ.le u)).coeFn_toLp
  refine EventuallyEq.symm (hcoe.trans ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
  change (h1ZeroToBCF α β hαβ.le u) (projIcc α β hαβ.le t) = contRep1D α β u t
  rw [hpr]; rfl

/-- **1D Rellich–Kondrachov compact embedding**: bounded sets in `BoxH1Zero1D α β` map to
precompact sets in `Lp ℝ 2 (boxMeasure (const1 α) (const1 β))`. -/
@[main_result, folklore]
theorem boxH1Zero1D_compact_embedding (α β : ℝ) (hαβ : α < β) (R : ℝ) :
    IsCompact (closure (h1ZeroVal (const1 α) (const1 β) ''
      Metric.closedBall (0 : BoxH1Zero1D α β) R)) := by
  let S : Set (BoxH1Zero1D α β) := Metric.closedBall 0 R
  let A : Set (Icc α β →ᵇ ℝ) := h1ZeroToBCF α β hαβ.le '' S
  let M : ℝ := max R 0
  let B : ℝ := √(β - α) * M
  have hA_mem : ∀ (f : Icc α β →ᵇ ℝ) (t : Icc α β), f ∈ A → f t ∈ Icc (-B) B := by
    rintro _ t ⟨u, hu, rfl⟩
    have hnorm : ‖u‖ ≤ M := (mem_closedBall_zero_iff.mp hu).trans (le_max_left R 0)
    have hpt := (h1ZeroToBCF α β hαβ.le u).norm_coe_le_norm t
    have hop : ‖h1ZeroToBCF α β hαβ.le‖ ≤ √(β - α) :=
      LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
    have hbound : ‖h1ZeroToBCF α β hαβ.le u‖ ≤ B :=
      (ContinuousLinearMap.le_opNorm (h1ZeroToBCF α β hαβ.le) u).trans
        (mul_le_mul hop hnorm (norm_nonneg u) (Real.sqrt_nonneg (β - α)))
    rw [Real.norm_eq_abs, abs_le] at hpt
    exact ⟨le_trans (neg_le_neg hbound) hpt.1, le_trans hpt.2 hbound⟩
  have hA_equi : Equicontinuous ((↑) : A → Icc α β → ℝ) := by
    intro t
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    let K : ℝ := max R 1
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let δ := (ε / (2 * K)) ^ 2 / 2
    have hδ : 0 < δ := by positivity
    refine ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ, fun x hx y hy ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ?_⟩
    have huR : ‖u‖ ≤ K := (mem_closedBall_zero_iff.mp hu).trans (by
      calc R ≤ max R 0 := le_max_left _ _
        _ ≤ max R 1 := max_le_max_left R zero_le_one)
    have hderiv_le : ‖h1ZeroDeriv1D α β u‖ ≤ K := by
      refine le_trans ?_ huR
      rw [h1ZeroDeriv1D_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [boxH1Zero_norm_sq, Fin.sum_univ_one]; exact le_add_of_nonneg_left (sq_nonneg _))
    have hsub := contRep1D_sub_le α β hαβ.le u y.2 x.2
    have hdist_xy : |x.1 - y.1| < (ε / (2 * K)) ^ 2 := by
      have hx' : |x.1 - t.1| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hx
      have hy' : |y.1 - t.1| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hy
      calc |x.1 - y.1| = |(x.1 - t.1) - (y.1 - t.1)| := by ring_nf
        _ ≤ |x.1 - t.1| + |y.1 - t.1| := abs_sub _ _
        _ < δ + δ := add_lt_add hx' hy'
        _ = (ε / (2 * K)) ^ 2 := by dsimp [δ]; ring
    have hsqrt : √|x.1 - y.1| < ε / (2 * K) := (Real.sqrt_lt' (by positivity)).mpr hdist_xy
    calc dist ((h1ZeroToBCF α β hαβ.le u) x) ((h1ZeroToBCF α β hαβ.le u) y)
        = |contRep1D α β u x.1 - contRep1D α β u y.1| := Real.dist_eq _ _
      _ ≤ √|x.1 - y.1| * ‖h1ZeroDeriv1D α β u‖ := hsub
      _ ≤ √|x.1 - y.1| * K := mul_le_mul_of_nonneg_left hderiv_le (Real.sqrt_nonneg _)
      _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hsqrt hK
      _ = ε / 2 := by field_simp [hK.ne']
      _ < ε := half_lt_self hε
  have hcomp_A : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A hA_mem hA_equi
  let T : (Icc α β →ᵇ ℝ) →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α) (const1 β)) :=
    (boxToIntervalL2 α β).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (bcfToIntervalL2 α β hαβ.le)
  have hT : ∀ f, T f = (boxToIntervalL2 α β).symm (bcfToIntervalL2 α β hαβ.le f) := fun _ ↦ rfl
  have hcomp_T : IsCompact (T '' closure A) := hcomp_A.image T.continuous
  have himg_eq : T '' A = h1ZeroVal (const1 α) (const1 β) '' S := by
    ext y; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; refine ⟨u, hu, ?_⟩
      rw [hT, bcfToIntervalL2_h1ZeroToBCF α β hαβ u]
      exact ((boxToIntervalL2 α β).symm_apply_apply _).symm
    · rintro ⟨u, hu, rfl⟩; refine ⟨h1ZeroToBCF α β hαβ.le u, ⟨u, hu, rfl⟩, ?_⟩
      rw [hT, bcfToIntervalL2_h1ZeroToBCF α β hαβ u]; exact (boxToIntervalL2 α β).symm_apply_apply _
  rw [← himg_eq]
  exact hcomp_T.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) hcomp_T.isClosed)

end CompactEmbeddingAndRegularity

section DuBoisReymondAndH2Regularity

private def cut1D (lo lo_in hi_in hi t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - lo) / (lo_in - lo)) ((hi - t) / (hi - hi_in))))

private lemma continuous_cut1D (lo lo_in hi_in hi : ℝ) :
    Continuous (cut1D lo lo_in hi_in hi) := by
  unfold cut1D; fun_prop

private lemma cut1D_nonneg_le_one (lo lo_in hi_in hi t : ℝ) :
    0 ≤ cut1D lo lo_in hi_in hi t ∧ cut1D lo lo_in hi_in hi t ≤ 1 := by
  unfold cut1D
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma cut1D_eq_one {lo lo_in hi_in hi t : ℝ}
    (h1 : lo < lo_in) (h2 : hi_in < hi) (ht : t ∈ Icc lo_in hi_in) :
    cut1D lo lo_in hi_in hi t = 1 := by
  unfold cut1D
  have ha : 1 ≤ (t - lo) / (lo_in - lo) :=
    (one_le_div (sub_pos.mpr h1)).mpr (by linarith [ht.1])
  have hb : 1 ≤ (hi - t) / (hi - hi_in) :=
    (one_le_div (sub_pos.mpr h2)).mpr (by linarith [ht.2])
  have hm : min 1 (min ((t - lo) / (lo_in - lo)) ((hi - t) / (hi - hi_in))) = 1 :=
    min_eq_left (le_min ha hb)
  rw [hm]; exact max_eq_right zero_le_one

private lemma cut1D_tsupport_subset {α β lo lo_in hi_in hi : ℝ}
    (hα : α < lo) (hlo : lo < lo_in) (hhi : hi_in < hi) (hβ : hi < β) :
    tsupport (cut1D lo lo_in hi_in hi) ⊆ Ioo α β := by
  have hsub : Function.support (cut1D lo lo_in hi_in hi) ⊆ Icc lo hi := by
    intro t ht
    by_contra hnot
    apply ht
    unfold cut1D
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have hneg : (t - lo) / (lo_in - lo) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hlo).le
      exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hneg))
    · have hneg : (hi - t) / (hi - hi_in) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hhi).le
      exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hneg))
  exact (closure_minimal hsub isClosed_Icc).trans (Icc_subset_Ioo hα hβ)

lemma cc_dense_in_intervalL2 (α β : ℝ) (hαβ : α < β) (g : Lp ℝ 2 (intervalMeasure α β))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : ℝ → ℝ) (hh : Continuous h), tsupport h ⊆ Ioo α β ∧
      ‖(memLp_interval_of_continuous α β hh).toLp h - g‖ < ε := by
  let δ : ℕ → ℝ := fun n ↦ (β - α) / (4 * ((n : ℝ) + 2))
  let gInd : ℝ → ℝ := (Ioo α β).indicator (g : ℝ → ℝ)
  have hmem_ind : MemLp gInd 2 volume := interval_l2_indicator_memLp g
  have hint_sq : Integrable (fun s ↦ gInd s ^ 2) volume := hmem_ind.integrable_sq
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (Ioo α β \ Ioo (α + δ n) (β - δ n)).indicator (fun x ↦ gInd x ^ 2) s
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦
    hint_sq.aestronglyMeasurable.indicator (measurableSet_Ioo.diff measurableSet_Ioo)
  have hF_bnd : ∀ n, ∀ᵐ s ∂volume, ‖F n s‖ ≤ gInd s ^ 2 := fun n ↦
    Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs]; dsimp [F]
      by_cases hs : s ∈ Ioo α β \ Ioo (α + δ n) (β - δ n)
      · rw [indicator_of_mem hs, abs_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hs, abs_zero]; exact sq_nonneg _
  have hF_lim : ∀ᵐ s ∂volume, Tendsto (fun n ↦ F n s) atTop (𝓝 0) := by
    refine Eventually.of_forall fun s ↦ ?_
    by_cases hs : s ∈ Ioo α β
    · have hmin : 0 < min (s - α) (β - s) := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hmin (sub_pos.mpr hαβ))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hδn : δ n < min (s - α) (β - s) := by
        dsimp [δ]
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by have hleN : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
        have h2 : (β - α) * (1 / ((n : ℝ) + 2)) < min (s - α) (β - s) := by
          rw [← lt_div_iff₀' (sub_pos.mpr hαβ)]; exact h1.trans_lt hN
        have h3 : (β - α) / (4 * ((n : ℝ) + 2)) ≤ (β - α) * (1 / ((n : ℝ) + 2)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (sub_pos.mpr hαβ).le (by positivity) (by linarith)
        exact h3.trans_lt h2
      have hmem_in : s ∈ Ioo (α + δ n) (β - δ n) :=
        ⟨by linarith [hδn.trans_le (min_le_left _ _)],
          by linarith [hδn.trans_le (min_le_right _ _)]⟩
      simp [F, hmem_in]
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      simp [F, hs]
  have hF_tend : Tendsto (fun n ↦ ∫ s, F n s) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun s ↦ gInd s ^ 2)
      hF_meas hint_sq hF_bnd hF_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_tend ((ε / 2) ^ 2) (by positivity)
  have hFN : ∫ s, F N s < (ε / 2) ^ 2 := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun s ↦ by
      dsimp [F]; by_cases hs : s ∈ Ioo α β \ Ioo (α + δ N) (β - δ N) <;> simp [hs, sq_nonneg])]
      at this
    exact this
  let lo := α + δ N / 2; let hi := β - δ N / 2
  have hδN_pos : 0 < δ N := div_pos (sub_pos.mpr hαβ) (by positivity)
  have hδN_small : 4 * δ N ≤ β - α := by
    dsimp [δ]
    have hge : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    calc 4 * ((β - α) / (4 * ((N : ℝ) + 2))) = (β - α) / ((N : ℝ) + 2) := by
          have : (N : ℝ) + 2 ≠ 0 := by positivity
          field_simp
      _ ≤ (β - α) / 1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hαβ.le) zero_lt_one (by linarith)
      _ = β - α := div_one _
  have hlo : lo < α + δ N := by dsimp [lo]; linarith
  have hhi : β - δ N < hi := by dsimp [hi]; linarith
  have hα_lo : α < lo := by dsimp [lo]; linarith
  have hhi_β : hi < β := by dsimp [hi]; linarith
  let gSub : ℝ → ℝ := (Ioo (α + δ N) (β - δ N)).indicator gInd
  have hgSub_mem : MemLp gSub 2 volume := hmem_ind.indicator measurableSet_Ioo
  obtain ⟨h₀, _, hh₀_eLp, hh₀_cont, hh₀_mem⟩ := hgSub_mem.exists_hasCompactSupport_eLpNorm_sub_le
    (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top (ε := ENNReal.ofReal (ε / 2))
    ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
  let h : ℝ → ℝ := fun t ↦ cut1D lo (α + δ N) (β - δ N) hi t * h₀ t
  have hh_cont : Continuous h := (continuous_cut1D lo (α + δ N) (β - δ N) hi).mul hh₀_cont
  have hh_tsupp : tsupport h ⊆ Ioo α β := by
    have hsub : Function.support h ⊆ Function.support (cut1D lo (α + δ N) (β - δ N) hi) :=
      fun x hx h0 ↦ hx (by simp [h, h0])
    exact (closure_mono hsub).trans (cut1D_tsupport_subset hα_lo hlo hhi hhi_β)
  have hh_mem_vol : MemLp h 2 volume := by
    refine hh₀_mem.norm.mono' hh_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hc := cut1D_nonneg_le_one lo (α + δ N) (β - δ N) hi t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  have hdiff1 : ‖hh_mem_vol.toLp h - hgSub_mem.toLp gSub‖ ≤ ε / 2 := by
    have hnorm_eLp : ‖hgSub_mem.toLp gSub - hh_mem_vol.toLp h‖ ≤ ε / 2 := by
      have h1 : eLpNorm (gSub - h) 2 volume ≤ eLpNorm (gSub - h₀) 2 volume := by
        refine eLpNorm_mono_ae (hgSub_mem.aestronglyMeasurable.sub hh_mem_vol.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ ?_)
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        by_cases ht : t ∈ Ioo (α + δ N) (β - δ N)
        · simp [h, cut1D_eq_one hlo hhi (Ioo_subset_Icc_self ht)]
        · have hg0 : gSub t = 0 := indicator_of_notMem ht gInd
          have hc := cut1D_nonneg_le_one lo (α + δ N) (β - δ N) hi t
          rw [hg0, zero_sub, zero_sub, abs_neg, abs_neg]
          dsimp [h]; rw [abs_mul, abs_of_nonneg hc.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hc.2
      rw [Lp.norm_def]
      calc (eLpNorm (hgSub_mem.toLp gSub - hh_mem_vol.toLp h : Lp ℝ 2 volume) 2 volume).toReal
          = (eLpNorm (gSub - h) 2 volume).toReal := by
            congr 1; refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (hgSub_mem.toLp gSub) (hh_mem_vol.toLp h),
              hgSub_mem.coeFn_toLp, hh_mem_vol.coeFn_toLp] with t hsub hgs hhs
            rw [hsub, Pi.sub_apply, Pi.sub_apply, hgs, hhs]
        _ ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans hh₀_eLp)
        _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
    rwa [norm_sub_rev] at hnorm_eLp
  have hdiff2 : ‖hgSub_mem.toLp gSub - hmem_ind.toLp gInd‖ < ε / 2 := by
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ t, ⟪((hgSub_mem.toLp gSub - hmem_ind.toLp gInd : Lp ℝ 2 volume) : ℝ → ℝ) t,
        ((hgSub_mem.toLp gSub - hmem_ind.toLp gInd : Lp ℝ 2 volume) : ℝ → ℝ) t⟫_ℝ =
        ∫ t, F N t := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hgSub_mem.toLp gSub) (hmem_ind.toLp gInd),
        hgSub_mem.coeFn_toLp, hmem_ind.coeFn_toLp] with t hsub hgs hgi
      rw [hsub, Pi.sub_apply, hgs, hgi, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      dsimp [gSub, F]
      by_cases ht1 : t ∈ Ioo α β
      · by_cases ht2 : t ∈ Ioo (α + δ N) (β - δ N)
        · rw [indicator_of_mem ht2, sub_self, sq, mul_zero,
            indicator_of_notMem (fun hm ↦ hm.2 ht2)]
        · rw [indicator_of_notMem ht2, zero_sub, neg_sq]
          have hm : t ∈ Ioo α β \ Ioo (α + δ N) (β - δ N) := ⟨ht1, ht2⟩
          have h_ind : (Ioo α β \ Ioo (α + δ N) (β - δ N)).indicator
              (fun x ↦ gInd x ^ 2) t = gInd t ^ 2 := indicator_of_mem hm _
          exact h_ind.symm
      · have hnot : t ∉ Ioo (α + δ N) (β - δ N) :=
          fun hm ↦ ht1 (Ioo_subset_Ioo (by linarith) (by linarith) hm)
        rw [indicator_of_notMem hnot, indicator_of_notMem (fun hm ↦ ht1 hm.1)]
        simp [gInd, ht1]
    rw [hcongr]; exact hFN
  have hdiff_vol : ‖hh_mem_vol.toLp h - hmem_ind.toLp gInd‖ < ε :=
    calc ‖hh_mem_vol.toLp h - hmem_ind.toLp gInd‖
        ≤ ‖hh_mem_vol.toLp h - hgSub_mem.toLp gSub‖ + ‖hgSub_mem.toLp gSub - hmem_ind.toLp gInd‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff1 hdiff2
      _ = ε := add_halves ε
  have hnorm_eq : ‖(memLp_interval_of_continuous α β hh_cont).toLp h - g‖ =
      ‖hh_mem_vol.toLp h - hmem_ind.toLp gInd‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hh_zero : ∀ t ∉ Ioo α β, h t = 0 := fun t ht ↦
      Function.notMem_support.mp (notMem_subset ((subset_tsupport _).trans hh_tsupp) ht)
    filter_upwards
      [ae_restrict_iff' measurableSet_Ioo |>.mp
        (Lp.coeFn_sub ((memLp_interval_of_continuous α β hh_cont).toLp h) g),
       ae_restrict_iff' measurableSet_Ioo |>.mp
        ((memLp_interval_of_continuous α β hh_cont).coeFn_toLp),
       Lp.coeFn_sub (hh_mem_vol.toLp h) (hmem_ind.toLp gInd),
       hh_mem_vol.coeFn_toLp, hmem_ind.coeFn_toLp] with t hsub1 hh1 hsub2 hh2 hi2
    rw [hsub2, Pi.sub_apply, hh2, hi2, real_inner_self_eq_norm_sq]
    by_cases ht : t ∈ Ioo α β
    · rw [indicator_of_mem ht, hsub1 ht, Pi.sub_apply, hh1 ht, real_inner_self_eq_norm_sq]
      simp [gInd, ht]
    · rw [indicator_of_notMem ht]
      simp [gInd, ht, hh_zero t ht]
  exact ⟨h, hh_cont, hh_tsupp, hnorm_eq ▸ hdiff_vol⟩

/-- Smooth primitive on `BoxSpace 0` associated to a continuous function `ψ` on `ℝ`. -/
def primBox (α : ℝ) (ψ : ℝ → ℝ) (x : BoxSpace 0) : ℝ :=
  ∫ s in α..(coord0L x), ψ s

lemma primBox_mem_c1 (α : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ContDiff ℝ (1 : ℕ∞) (primBox α ψ) := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in α..t, ψ s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (ψ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable α t)
      hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hF_deriv t).differentiableAt, ?_⟩
    have hdrv : deriv F = ψ := funext fun t ↦ (hF_deriv t).deriv
    rwa [hdrv]
  exact (hF_cd.of_le le_rfl).comp coord0L.contDiff

lemma primBox_mem_c1c {α β lo hi : ℝ} (hα : α < lo) (hhi : hi < β) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Icc lo hi)
    (hint0 : ∫ s in α..β, ψ s = 0) :
    primBox α ψ ∈ c1cSubmodule (const1 α) (const1 β) := by
  refine ⟨primBox_mem_c1 α hψ, ?_⟩
  have hvan_off : ∀ t ∉ Icc lo hi, ψ t = 0 := fun t ht ↦
    Function.notMem_support.mp (notMem_subset ((subset_tsupport _).trans hsupp) ht)
  have hsub : Function.support (primBox α ψ) ⊆ {x : BoxSpace 0 | coord0L x ∈ Icc lo hi} := by
    intro x hx
    by_contra hxnot
    apply hx
    dsimp [primBox]
    change ¬ (coord0L x ∈ Icc lo hi) at hxnot
    rw [mem_Icc, not_and_or, not_le] at hxnot
    rcases hxnot with hlt | hgt
    · refine (intervalIntegral.integral_congr (μ := volume)
          fun s hs ↦ hvan_off s fun hmem ↦ ?_).trans (intervalIntegral.integral_zero (μ := volume))
      rcases le_or_gt α (coord0L x) with hle | hlt'
      · rw [uIcc_of_le hle] at hs; linarith [hs.2, hmem.1]
      · rw [uIcc_of_ge hlt'.le] at hs; linarith [hs.2, hmem.1, hα]
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hψ.intervalIntegrable (μ := volume) α β)
        (hψ.intervalIntegrable (μ := volume) β (coord0L x))
      rw [hint0, zero_add] at hadd; rw [← hadd]
      refine (intervalIntegral.integral_congr (μ := volume)
          fun s hs ↦ hvan_off s fun hmem ↦ ?_).trans (intervalIntegral.integral_zero (μ := volume))
      rcases le_or_gt β (coord0L x) with hle | hlt'
      · rw [uIcc_of_le hle] at hs; linarith [hs.1, hmem.2]
      · rw [uIcc_of_ge hlt'.le] at hs; linarith [hs.1, hmem.2]
  have hcl : IsClosed {x : BoxSpace 0 | coord0L x ∈ Icc lo hi} :=
    isClosed_Icc.preimage coord0L.continuous
  refine (closure_minimal hsub hcl).trans fun x hx ↦ ?_
  rw [← coord0L_mem_interval_iff α β x]
  exact Icc_subset_Ioo hα hhi hx

lemma partialDeriv_primBox (α : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    partialDeriv 0 (primBox α ψ) (pt1D t) = ψ t := by
  have hd : HasDerivAt (fun r ↦ primBox α ψ (pt1D r)) (ψ t) t := by
    have heq : (fun r ↦ primBox α ψ (pt1D r)) = fun r ↦ ∫ s in α..r, ψ s := by
      ext r; simp [primBox, coord0L_pt1D]
    rw [heq]
    exact intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable α t)
      hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt
  have hd2 := hasDerivAt_pt1D_comp (primBox_mem_c1 α hψ) t
  exact hd2.unique hd

private lemma primBox_zero_integral_dense (α β : ℝ) (hαβ : α < β)
    (g : Lp ℝ 2 (intervalMeasure α β)) (hg0 : ∫ s in α..β, (g : ℝ → ℝ) s = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : c1cSubmodule (const1 α) (const1 β),
      ‖h1ZeroDeriv1D α β (embedC1cH1Zero (const1 α) (const1 β) φ) - g‖ < ε := by
  let L := β - α; have hL : 0 < L := sub_pos.mpr hαβ
  let lo0 := α + L / 4; let lo1 := α + L / 3; let hi1 := β - L / 3; let hi0 := β - L / 4
  have h1 : α < lo0 := by dsimp [lo0, L]; linarith
  have h2 : lo0 < lo1 := by dsimp [lo0, lo1, L]; linarith
  have h3 : lo1 < hi1 := by dsimp [lo1, hi1, L]; linarith
  have h4 : hi1 < hi0 := by dsimp [hi1, hi0, L]; linarith
  have h5 : hi0 < β := by dsimp [hi0, L]; linarith
  let χ₀ : ℝ → ℝ := cut1D lo0 lo1 hi1 hi0
  have hχ₀_cont : Continuous χ₀ := continuous_cut1D lo0 lo1 hi1 hi0
  have hχ₀_tsupp : tsupport χ₀ ⊆ Icc lo0 hi0 := by
    have hsub : Function.support χ₀ ⊆ Icc lo0 hi0 := by
      intro t ht
      by_contra hnot
      apply ht
      dsimp [χ₀, cut1D]
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr h2).le)))
      · exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr h4).le)))
    exact closure_minimal hsub isClosed_Icc
  let Iχ : ℝ := ∫ s in α..β, χ₀ s
  have hIχ_pos : 0 < Iχ := by
    have h12 : ∫ s in α..β, χ₀ s =
        (∫ s in α..lo1, χ₀ s) + (∫ s in lo1..hi1, χ₀ s) + ∫ s in hi1..β, χ₀ s := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hχ₀_cont.intervalIntegrable (μ := volume) α lo1)
        (hχ₀_cont.intervalIntegrable (μ := volume) lo1 hi1)
      have hb := intervalIntegral.integral_add_adjacent_intervals
        (hχ₀_cont.intervalIntegrable (μ := volume) α hi1)
        (hχ₀_cont.intervalIntegrable (μ := volume) hi1 β)
      linarith
    have h0a : 0 ≤ ∫ s in α..lo1, χ₀ s :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ (cut1D_nonneg_le_one _ _ _ _ s).1
    have h0b : 0 ≤ ∫ s in hi1..β, χ₀ s :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ (cut1D_nonneg_le_one _ _ _ _ s).1
    have hmid : ∫ s in lo1..hi1, χ₀ s = hi1 - lo1 := by
      have heq : EqOn χ₀ (fun _ ↦ 1) (uIcc lo1 hi1) := fun s hs ↦ by
        rw [uIcc_of_le h3.le] at hs; exact cut1D_eq_one h2 h4 hs
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
    have hpos : 0 < hi1 - lo1 := sub_pos.mpr h3
    change 0 < ∫ s in α..β, χ₀ s
    linarith
  let χ : ℝ → ℝ := fun s ↦ Iχ⁻¹ * χ₀ s
  have hχ_cont : Continuous χ := continuous_const.mul hχ₀_cont
  have hχ_int : ∫ s in α..β, χ s = 1 := by
    dsimp [χ]; rw [intervalIntegral.integral_const_mul]; exact inv_mul_cancel₀ hIχ_pos.ne'
  have hχ_tsupp : tsupport χ ⊆ Icc lo0 hi0 := by
    have hsub : Function.support χ ⊆ Function.support χ₀ := fun x hx h0 ↦ hx (by simp [χ, h0])
    exact (closure_mono hsub).trans hχ₀_tsupp
  let C := 1 + √L * ‖(memLp_interval_of_continuous α β hχ_cont).toLp χ‖
  have hC : 0 < C := by positivity
  obtain ⟨h, hh_cont, hh_tsupp, hh_dist⟩ := cc_dense_in_intervalL2 α β hαβ g (ε := ε / C)
    (div_pos hε hC)
  let c : ℝ := ∫ s in α..β, h s
  let ψ : ℝ → ℝ := fun s ↦ h s - c * χ s
  have hψ_cont : Continuous ψ := hh_cont.sub (hχ_cont.const_mul c)
  have hψ_int : ∫ s in α..β, ψ s = 0 := by
    dsimp [ψ]
    rw [intervalIntegral.integral_sub (hh_cont.intervalIntegrable _ _)
      ((hχ_cont.const_mul c).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hχ_int, mul_one, sub_self]
  have h_comp : IsCompact (tsupport h) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hh_tsupp.trans Ioo_subset_Icc_self)
  obtain ⟨δh, hδh_pos, hδh_sub⟩ : ∃ δh > 0, tsupport h ⊆ Icc (α + δh) (β - δh) := by
    by_cases he : (tsupport h).Nonempty
    · obtain ⟨tmin, htmin_mem, htmin⟩ := h_comp.exists_isMinOn he continuous_id.continuousOn
      obtain ⟨tmax, htmax_mem, htmax⟩ := h_comp.exists_isMaxOn he continuous_id.continuousOn
      have h1_lt : α < tmin := (hh_tsupp htmin_mem).1
      have h2_lt : tmax < β := (hh_tsupp htmax_mem).2
      refine ⟨min (tmin - α) (β - tmax), lt_min (sub_pos.mpr h1_lt) (sub_pos.mpr h2_lt), ?_⟩
      intro t ht
      have hmin_t : tmin ≤ t := htmin ht
      have hmax_t : t ≤ tmax := htmax ht
      exact ⟨by linarith [min_le_left (tmin - α) (β - tmax)],
        by linarith [min_le_right (tmin - α) (β - tmax)]⟩
    · rw [not_nonempty_iff_eq_empty] at he
      exact ⟨L / 4, by dsimp [L]; linarith, by rw [he]; exact empty_subset _⟩
  let lo' := min (α + δh) lo0
  let hi' := max (β - δh) hi0
  have hα_lo' : α < lo' := lt_min (by linarith) h1
  have hhi'_β : hi' < β := max_lt (by linarith) h5
  have hψ_tsupp : tsupport ψ ⊆ Icc lo' hi' := by
    have hsub_c : Function.support (fun y ↦ c * χ y) ⊆ Function.support χ :=
      fun y hy h1' ↦ hy (by simp [h1'])
    have hsub_ψ : Function.support ψ ⊆ tsupport h ∪ tsupport (fun y ↦ c * χ y) := by
      intro x hx
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have ha : h x = 0 := by by_contra hne; exact hnot.1 (subset_tsupport _ hne)
      have hb : c * χ x = 0 := by by_contra hne; exact hnot.2 (subset_tsupport _ hne)
      exact hx (by simp [ψ, ha, hb])
    refine (closure_minimal hsub_ψ (isClosed_closure.union isClosed_closure)).trans ?_
    exact union_subset
      (hδh_sub.trans (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
      ((closure_mono hsub_c).trans
        (hχ_tsupp.trans (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))))
  let φ_fun : BoxSpace 0 → ℝ := primBox α ψ
  have hφ_mem : φ_fun ∈ c1cSubmodule (const1 α) (const1 β) :=
    primBox_mem_c1c hα_lo' hhi'_β hψ_cont hψ_tsupp hψ_int
  let φ : c1cSubmodule (const1 α) (const1 β) := ⟨φ_fun, hφ_mem⟩
  refine ⟨φ, ?_⟩
  have hc_abs : |c| ≤ √L * ‖(memLp_interval_of_continuous α β hh_cont).toLp h - g‖ := by
    have hce : c = ∫ s in α..β, (Ioo α β).indicator
        (((memLp_interval_of_continuous α β hh_cont).toLp h - g :
          Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) s := by
      dsimp [c]
      rw [← sub_zero (∫ s in α..β, h s), ← hg0]
      rw [intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_of_le hαβ.le,
        intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      rw [← integral_sub ((memLp_interval_of_continuous α β hh_cont).integrable one_le_two)
        ((Lp.memLp g).integrable one_le_two)]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
          ((memLp_interval_of_continuous α β hh_cont).coeFn_toLp),
        (ae_restrict_iff' measurableSet_Ioo).mp
          (Lp.coeFn_sub ((memLp_interval_of_continuous α β hh_cont).toLp h) g)]
        with s hhs hsub hs
      have h1 := hhs hs
      have h2 := hsub hs
      simp only [Pi.sub_apply] at h2
      rw [indicator_of_mem hs]
      change h s - (g : ℝ → ℝ) s =
        ((memLp_interval_of_continuous α β hh_cont).toLp h - g :
          Lp ℝ 2 (intervalMeasure α β)) s
      rw [h2, h1]
    rw [hce]
    exact intervalIntegral_indicator_abs_le_sqrt_l2 hαβ.le _
      (left_mem_Icc.mpr hαβ.le) (right_mem_Icc.mpr hαβ.le) |>.trans_eq (by
        simp [L, abs_of_nonneg hL.le])
  have hdrv_eq : h1ZeroDeriv1D α β (embedC1cH1Zero (const1 α) (const1 β) φ) =
      (memLp_interval_of_continuous α β hψ_cont).toLp ψ := by
    rw [h1ZeroDeriv1D_embedC1c]
    refine Lp.ext ?_
    have hmem_drv : MemLp (fun t ↦ partialDeriv 0 φ.1 (pt1D t)) 2 (intervalMeasure α β) :=
      memLp_interval_of_continuous α β
        ((continuous_partialDeriv (i := 0) (c1c_contDiff φ)).comp continuous_pt1D)
    filter_upwards [hmem_drv.coeFn_toLp,
      (memLp_interval_of_continuous α β hψ_cont).coeFn_toLp] with s hs1 hs2
    rw [hs1, hs2]; exact partialDeriv_primBox α hψ_cont s
  rw [hdrv_eq]
  have hsplit : (memLp_interval_of_continuous α β hψ_cont).toLp ψ =
      (memLp_interval_of_continuous α β hh_cont).toLp h -
        c • (memLp_interval_of_continuous α β hχ_cont).toLp χ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_interval_of_continuous α β hψ_cont).coeFn_toLp,
      (memLp_interval_of_continuous α β hh_cont).coeFn_toLp,
      (memLp_interval_of_continuous α β hχ_cont).coeFn_toLp,
      Lp.coeFn_sub ((memLp_interval_of_continuous α β hh_cont).toLp h)
        (c • (memLp_interval_of_continuous α β hχ_cont).toLp χ),
      Lp.coeFn_smul c ((memLp_interval_of_continuous α β hχ_cont).toLp χ)]
      with s hs1 hs2 hs3 hsub hsmul
    rw [hs1, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hs2, hs3]
  rw [hsplit]
  calc ‖(memLp_interval_of_continuous α β hh_cont).toLp h -
          c • (memLp_interval_of_continuous α β hχ_cont).toLp χ - g‖
      = ‖((memLp_interval_of_continuous α β hh_cont).toLp h - g) -
          c • (memLp_interval_of_continuous α β hχ_cont).toLp χ‖ := by congr 1; abel
    _ ≤ ‖(memLp_interval_of_continuous α β hh_cont).toLp h - g‖ +
          ‖c • (memLp_interval_of_continuous α β hχ_cont).toLp χ‖ := norm_sub_le _ _
    _ = ‖(memLp_interval_of_continuous α β hh_cont).toLp h - g‖ +
          |c| * ‖(memLp_interval_of_continuous α β hχ_cont).toLp χ‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖(memLp_interval_of_continuous α β hh_cont).toLp h - g‖ * C := by
        have := mul_le_mul_of_nonneg_right hc_abs (norm_nonneg
          ((memLp_interval_of_continuous α β hχ_cont).toLp χ))
        linarith
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hh_dist hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- **Du Bois–Reymond lemma on `(α, β)`**: if `h ∈ L²(α, β)` has mean zero and is orthogonal to
`φ'` for all `φ ∈ C_c¹(α, β)`, then `h = 0` in `L²(α, β)`. -/
@[main_result, folklore]
theorem du_bois_reymond_1d (α β : ℝ) (hαβ : α < β) (h : Lp ℝ 2 (intervalMeasure α β))
    (hmean : ∫ s in α..β, (h : ℝ → ℝ) s = 0)
    (horth : ∀ φ : c1cSubmodule (const1 α) (const1 β),
      ⟪h, h1ZeroDeriv1D α β (embedC1cH1Zero (const1 α) (const1 β) φ)⟫_ℝ = 0) :
    h = 0 := by
  by_contra hne
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
  obtain ⟨φ, hφ⟩ := primBox_zero_integral_dense α β hαβ h hmean hpos
  have hsq : ‖h‖ ^ 2 ≤ ‖h‖ * ‖h - h1ZeroDeriv1D α β (embedC1cH1Zero (const1 α) (const1 β) φ)‖ := by
    rw [← real_inner_self_eq_norm_sq, ← sub_zero ⟪h, h⟫_ℝ, ← horth φ, ← inner_sub_right]
    exact real_inner_le_norm _ _
  have hlt : ‖h - h1ZeroDeriv1D α β (embedC1cH1Zero (const1 α) (const1 β) φ)‖ < ‖h‖ := by
    rwa [norm_sub_rev]
  nlinarith

/-- Construct the `BoxH1Zero1D α β` antiderivative of any `g ∈ L²(α, β)` with zero integral. -/
theorem exists_h1Zero_with_deriv (α β : ℝ) (hαβ : α < β)
    (g : Lp ℝ 2 (intervalMeasure α β)) (hg0 : ∫ s in α..β, (g : ℝ → ℝ) s = 0) :
    ∃ u : BoxH1Zero1D α β, h1ZeroDeriv1D α β u = g ∧
      ∀ t ∈ Icc α β, contRep1D α β u t = ∫ s in α..t, (Ioo α β).indicator (g : ℝ → ℝ) s := by
  choose φ hφ using fun k : ℕ ↦ primBox_zero_integral_dense α β hαβ g hg0
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  let seq : ℕ → BoxH1Zero1D α β := fun k ↦ embedC1cH1Zero (const1 α) (const1 β) (φ k)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let K : ℝ := √(1 + (β - α) ^ 2)
    have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (mul_pos (by positivity : (0 : ℝ) < 2) hK))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hpoinc := poincare_boxH1Zero_norm_sq (const1 α) (const1 β) (fun _ ↦ hαβ) 0 (seq m - seq n)
    have hnorm_le : ‖seq m - seq n‖ ≤ K * ‖h1ZeroDeriv1D α β (seq m - seq n)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK.le (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), h1ZeroDeriv1D_norm]
      simpa [const1] using hpoinc
    have hdrv : ‖h1ZeroDeriv1D α β (seq m - seq n)‖ < ε / K := by
      rw [map_sub]
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      calc ‖h1ZeroDeriv1D α β (seq m) - h1ZeroDeriv1D α β (seq n)‖
          ≤ ‖h1ZeroDeriv1D α β (seq m) - g‖ + ‖g - h1ZeroDeriv1D α β (seq n)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖h1ZeroDeriv1D α β (seq m) - g‖ + ‖h1ZeroDeriv1D α β (seq n) - g‖ := by
            rw [norm_sub_rev g]
        _ < 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add (hφ m) (hφ n)
        _ ≤ 2 * (1 / ((N : ℝ) + 1)) := by linarith
        _ < 2 * (ε / (2 * K)) := mul_lt_mul_of_pos_left hN zero_lt_two
        _ = ε / K := by field_simp [hK.ne']
    calc dist (seq m) (seq n) = ‖seq m - seq n‖ := dist_eq_norm _ _
      _ ≤ K * ‖h1ZeroDeriv1D α β (seq m - seq n)‖ := hnorm_le
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hdrv hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdrv_u : h1ZeroDeriv1D α β u = g := by
    have h_to_g : Tendsto (fun k ↦ h1ZeroDeriv1D α β (seq k)) atTop (𝓝 g) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      dsimp only [seq]; rw [dist_eq_norm]; exact ((hφ k).trans_le hle).trans hN
    exact tendsto_nhds_unique ((h1ZeroDeriv1D α β).continuous.tendsto u |>.comp hu) h_to_g
  exact ⟨u, hdrv_u, fun t _ ↦ by simp [contRep1D, hdrv_u]⟩

/-- Construct a `BoxH1OneD α β` element with prescribed `L²` weak derivative `g`
and constant offset `c`. -/
theorem exists_h1_with_deriv (α β : ℝ) (hαβ : α < β) (c : ℝ)
    (g : Lp ℝ 2 (intervalMeasure α β)) :
    ∃ w : BoxH1OneD α β, h1Deriv1D α β w = g ∧
      (h1Val1D α β w : ℝ → ℝ) =ᵐ[intervalMeasure α β]
        fun t ↦ c + ∫ s in α..t, (Ioo α β).indicator (g : ℝ → ℝ) s := by
  let avg : ℝ := (β - α)⁻¹ * ∫ s in α..β, (g : ℝ → ℝ) s
  let constLp : Lp ℝ 2 (intervalMeasure α β) :=
    (memLp_interval_of_continuous α β continuous_const).toLp (fun _ ↦ avg)
  let g₀ : Lp ℝ 2 (intervalMeasure α β) := g - constLp
  have havg_int : ∫ s in α..β, (constLp : ℝ → ℝ) s = ∫ s in α..β, (g : ℝ → ℝ) s := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    have hcon : ∫ s in Ioo α β, (constLp : ℝ → ℝ) s = ∫ s in Ioo α β, avg :=
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
        (memLp_interval_of_continuous α β continuous_const).coeFn_toLp)
    rw [hcon, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hαβ.le]
    dsimp [avg]
    field_simp [(sub_pos.mpr hαβ).ne']
  have hg₀_int : ∫ s in α..β, (g₀ : ℝ → ℝ) s = 0 := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    have hg_int : Integrable (g : ℝ → ℝ) (intervalMeasure α β) := (Lp.memLp g).integrable one_le_two
    have hc_int : Integrable (constLp : ℝ → ℝ) (intervalMeasure α β) :=
      (Lp.memLp constLp).integrable one_le_two
    have hcon : ∫ s in Ioo α β, (g₀ : ℝ → ℝ) s =
        (∫ s in Ioo α β, (g : ℝ → ℝ) s) - ∫ s in Ioo α β, (constLp : ℝ → ℝ) s := by
      rw [← integral_sub hg_int hc_int]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_sub g constLp))
    rw [hcon, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le,
      ← havg_int, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hαβ.le, sub_self]
  obtain ⟨u₀, hu₀_deriv, hu₀_rep⟩ := exists_h1Zero_with_deriv α β hαβ g₀ hg₀_int
  let affFun : BoxSpace 0 → ℝ := fun x ↦ c + avg * (coord0L x - α)
  have haff_cd : ContDiff ℝ (1 : ℕ∞) affFun :=
    contDiff_const.add (contDiff_const.mul (coord0L.contDiff.sub contDiff_const))
  let φ_aff : c1Submodule 0 := ⟨affFun, haff_cd⟩
  let w : BoxH1OneD α β :=
    boxH1ZeroToH1 (const1 α) (const1 β) u₀ + embedC1H1 (const1 α) (const1 β) φ_aff
  refine ⟨w, ?_, ?_⟩
  · have hw_drv : h1Deriv1D α β w = h1ZeroDeriv1D α β u₀ + h1Deriv1D α β
        (embedC1H1 (const1 α) (const1 β) φ_aff) := by
      simp only [h1Deriv1D, h1ZeroDeriv1D, w, map_add]; rfl
    rw [hw_drv, hu₀_deriv, h1Deriv1D_embedC1]
    have hdrv_aff : ∀ s : ℝ, partialDeriv 0 affFun (pt1D s) = avg := fun s ↦ by
      have hd1 : HasDerivAt (fun r ↦ affFun (pt1D r)) avg s := by
        have heq : (fun r ↦ affFun (pt1D r)) = fun r ↦ c + avg * (r - α) := by
          ext r; simp [affFun, coord0L_pt1D]
        rw [heq]
        have h : HasDerivAt (fun r ↦ c + avg * (r - α))
            (0 + (0 * (s - α) + avg * 1)) s :=
          (hasDerivAt_const s c).add ((hasDerivAt_const s avg).mul ((hasDerivAt_id s).sub_const α))
        exact h.congr_deriv (by ring)
      exact (hasDerivAt_pt1D_comp haff_cd s).unique hd1
    have haff_eq : (memLp_interval_of_continuous α β
        ((continuous_partialDeriv (i := 0) (c1_contDiff φ_aff)).comp continuous_pt1D)).toLp
        (fun s ↦ partialDeriv 0 φ_aff.1 (pt1D s)) = constLp := by
      refine Lp.ext ?_
      have hmem1 : MemLp (fun s ↦ partialDeriv 0 φ_aff.1 (pt1D s)) 2 (intervalMeasure α β) :=
        memLp_interval_of_continuous α β
          ((continuous_partialDeriv (i := 0) (c1_contDiff φ_aff)).comp continuous_pt1D)
      have hmem2 : MemLp (fun _ : ℝ ↦ avg) 2 (intervalMeasure α β) :=
        memLp_interval_of_continuous α β continuous_const
      filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with s hs1 hs2
      rw [hs1, hs2]; exact hdrv_aff s
    rw [haff_eq]
    dsimp [g₀]; abel
  · have hw_val : h1Val1D α β w = h1ZeroVal1D α β u₀ +
        (memLp_interval_of_continuous α β
          ((c1_contDiff φ_aff).continuous.comp continuous_pt1D)).toLp
          (fun t ↦ φ_aff.1 (pt1D t)) := by
      change h1Val1D α β (boxH1ZeroToH1 (const1 α) (const1 β) u₀ +
        embedC1H1 (const1 α) (const1 β) φ_aff) = _
      rw [map_add, h1Val1D_embedC1]; rfl
    rw [hw_val]
    have hsub := Lp.coeFn_add (h1ZeroVal1D α β u₀)
      ((memLp_interval_of_continuous α β ((c1_contDiff φ_aff).continuous.comp continuous_pt1D)).toLp
        (fun t ↦ φ_aff.1 (pt1D t)))
    have hcoe_aff : ((memLp_interval_of_continuous α β
        ((c1_contDiff φ_aff).continuous.comp continuous_pt1D)).toLp
        (fun t ↦ φ_aff.1 (pt1D t)) : ℝ → ℝ) =ᵐ[intervalMeasure α β] fun t ↦ φ_aff.1 (pt1D t) :=
      MemLp.coeFn_toLp _
    have hcoe_u := contRep1D_ae_eq α β hαβ u₀
    have hcoe_g₀ := (ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_sub g constLp)
    have hcoe_const := (ae_restrict_iff' measurableSet_Ioo).mp
      (MemLp.coeFn_toLp (memLp_interval_of_continuous α β (continuous_const (y := avg))))
    filter_upwards [hsub, hcoe_aff, hcoe_u, ae_restrict_mem measurableSet_Ioo]
      with t ht_add ht_aff ht_u ht_mem
    rw [ht_add, Pi.add_apply, ht_aff, ← ht_u, hu₀_rep t (Ioo_subset_Icc_self ht_mem)]
    change _ + affFun (pt1D t) = _
    simp only [affFun, coord0L_pt1D]
    have hg₀_int_t : ∫ s in α..t, (Ioo α β).indicator (g₀ : ℝ → ℝ) s =
        (∫ s in α..t, (Ioo α β).indicator (g : ℝ → ℝ) s) - avg * (t - α) := by
      have hind_eq : (Ioo α β).indicator (g₀ : ℝ → ℝ) =ᵐ[volume]
          fun s ↦ (Ioo α β).indicator (g : ℝ → ℝ) s - (Ioo α β).indicator (fun _ ↦ avg) s := by
        filter_upwards [hcoe_g₀, hcoe_const] with s hs1 hs2
        by_cases hs_m : s ∈ Ioo α β
        · rw [indicator_of_mem hs_m, indicator_of_mem hs_m, indicator_of_mem hs_m,
            hs1 hs_m, Pi.sub_apply, hs2 hs_m]
        · simp [hs_m]
      have hint_c : IntervalIntegrable (fun s ↦ (Ioo α β).indicator (fun _ ↦ avg) s)
          volume α t :=
        IntegrableOn.integrable_indicator
          ((memLp_interval_of_continuous α β continuous_const).integrable one_le_two)
          measurableSet_Ioo |>.intervalIntegrable
      have hcongr : ∫ s in α..t, (Ioo α β).indicator (g₀ : ℝ → ℝ) s =
          (∫ s in α..t, (Ioo α β).indicator (g : ℝ → ℝ) s) -
            ∫ s in α..t, (Ioo α β).indicator (fun _ ↦ avg) s := by
        rw [← intervalIntegral.integral_sub (interval_l2_indicator_integrable g).intervalIntegrable
          hint_c]
        exact intervalIntegral.integral_congr_ae (by filter_upwards [hind_eq] with s hs _; exact hs)
      have havg_eq : ∫ s in α..t, (Ioo α β).indicator (fun _ ↦ avg) s = avg * (t - α) := by
        have hcon : ∫ s in Ioo α t, (Ioo α β).indicator (fun _ ↦ avg) s = ∫ _ in Ioo α t, avg :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
            @indicator_of_mem ℝ ℝ _ (Ioo α β) s (⟨hs.1, hs.2.trans_le ht_mem.2.le⟩ : s ∈ Ioo α β)
              (fun _ ↦ avg)
        rw [intervalIntegral.integral_of_le ht_mem.1.le, integral_Ioc_eq_integral_Ioo, hcon,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht_mem.1.le, mul_comm]
      rw [hcongr, havg_eq]
    rw [hg₀_int_t]; ring

private lemma dirichlet1D_pde_identity (α β κ_c c₀ : ℝ) (hαβ : α < β) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α) (const1 β))) (v : BoxH1Zero1D α β) :
    let y := dirichletEllipticSolution (const1 α) (const1 β) (fun _ ↦ hαβ)
      (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ hc₀)
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
      (h1ZeroL2Dual (const1 α) (const1 β) f)
    κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β v⟫_ℝ +
        c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β v⟫_ℝ =
      ⟪boxToIntervalL2 α β f, h1ZeroVal1D α β v⟫_ℝ := by
  intro y
  have hspec := solutionOperator_spec
    (ellipticDirichletForm (const1 α) (const1 β) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]))
    (ellipticDirichletForm_isCoercive (const1 α) (const1 β) (fun _ ↦ hαβ)
      (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
      aestronglyMeasurable_const hκ hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ hc₀)
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]))
    (h1ZeroL2Dual (const1 α) (const1 β) f) v
  change ellipticDirichletForm (const1 α) (const1 β) _ _ _ _ _ _ _ _ y v =
    h1ZeroL2Dual (const1 α) (const1 β) f v at hspec
  rw [ellipticDirichletForm_apply, h1ZeroL2Dual_apply] at hspec
  have hk_eq : ⟪lpMulOp (boxMeasure (const1 α) (const1 β)) (fun _ ↦ κ_c)
      aestronglyMeasurable_const hκ.le (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (h1ZeroGrad (const1 α) (const1 β) 0 y),
      h1ZeroGrad (const1 α) (const1 β) 0 v⟫_ℝ =
      κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β v⟫_ℝ := by
    change _ = κ_c * ⟪boxToIntervalL2 α β (h1ZeroGrad (const1 α) (const1 β) 0 y),
      boxToIntervalL2 α β (h1ZeroGrad (const1 α) (const1 β) 0 v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def, ← integral_const_mul κ_c]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  have hc_eq : ⟪lpMulOp (boxMeasure (const1 α) (const1 β)) (fun _ ↦ c₀)
      aestronglyMeasurable_const hc₀ (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
      (h1ZeroVal (const1 α) (const1 β) y),
      h1ZeroVal (const1 α) (const1 β) v⟫_ℝ =
      c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β v⟫_ℝ := by
    change _ = c₀ * ⟪boxToIntervalL2 α β (h1ZeroVal (const1 α) (const1 β) y),
      boxToIntervalL2 α β (h1ZeroVal (const1 α) (const1 β) v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def, ← integral_const_mul c₀]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  rw [Fin.sum_univ_one] at hspec
  rw [hk_eq, hc_eq, ← boxToIntervalL2_inner α β f (h1ZeroVal (const1 α) (const1 β) v)] at hspec
  exact hspec

private lemma dirichlet1D_solution_l2_bound (α β κ_c c₀ : ℝ) (hαβ : α < β) (hκ : 0 < κ_c)
    (hc₀ : 0 ≤ c₀) (f1D : Lp ℝ 2 (intervalMeasure α β)) (y : BoxH1Zero1D α β)
    (hy_pde : κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β y⟫_ℝ +
      c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β y⟫_ℝ = ⟪f1D, h1ZeroVal1D α β y⟫_ℝ) :
    ‖h1ZeroVal1D α β y‖ ≤ (β - α) ^ 2 * κ_c⁻¹ * ‖f1D‖ := by
  have hp := poincare_boxH1Zero (const1 α) (const1 β) (fun _ ↦ hαβ) 0 y
  rw [← h1ZeroVal1D_norm, ← h1ZeroDeriv1D_norm] at hp
  have hp' : ‖h1ZeroVal1D α β y‖ ≤ (β - α) * ‖h1ZeroDeriv1D α β y‖ := by
    simpa [const1] using hp
  have hderiv_le : κ_c * ‖h1ZeroDeriv1D α β y‖ ^ 2 ≤ ‖f1D‖ * ‖h1ZeroVal1D α β y‖ :=
    calc κ_c * ‖h1ZeroDeriv1D α β y‖ ^ 2
        = κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β y⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
      _ ≤ κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β y⟫_ℝ +
            c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β y⟫_ℝ :=
          le_add_of_nonneg_right (mul_nonneg hc₀ real_inner_self_nonneg)
      _ = ⟪f1D, h1ZeroVal1D α β y⟫_ℝ := hy_pde
      _ ≤ ‖f1D‖ * ‖h1ZeroVal1D α β y‖ := real_inner_le_norm _ _
  have hdrv_bnd : κ_c * ‖h1ZeroDeriv1D α β y‖ ≤ (β - α) * ‖f1D‖ := by
    by_cases hy0 : ‖h1ZeroDeriv1D α β y‖ = 0
    · rw [hy0, mul_zero]; positivity
    · have hy_pos : 0 < ‖h1ZeroDeriv1D α β y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      have h1 : κ_c * ‖h1ZeroDeriv1D α β y‖ ^ 2 ≤ (β - α) * ‖f1D‖ * ‖h1ZeroDeriv1D α β y‖ :=
        hderiv_le.trans ((mul_le_mul_of_nonneg_left hp' (norm_nonneg _)).trans_eq (by ring))
      nlinarith [hy_pos]
  have hdrv_le' : ‖h1ZeroDeriv1D α β y‖ ≤ (β - α) * κ_c⁻¹ * ‖f1D‖ := by
    calc ‖h1ZeroDeriv1D α β y‖ = κ_c⁻¹ * (κ_c * ‖h1ZeroDeriv1D α β y‖) := by field_simp [hκ.ne']
      _ ≤ κ_c⁻¹ * ((β - α) * ‖f1D‖) := mul_le_mul_of_nonneg_left hdrv_bnd (inv_nonneg.mpr hκ.le)
      _ = (β - α) * κ_c⁻¹ * ‖f1D‖ := by ring
  calc ‖h1ZeroVal1D α β y‖ ≤ (β - α) * ‖h1ZeroDeriv1D α β y‖ := hp'
    _ ≤ (β - α) * ((β - α) * κ_c⁻¹ * ‖f1D‖) :=
        mul_le_mul_of_nonneg_left hdrv_le' (sub_pos.mpr hαβ).le
    _ = (β - α) ^ 2 * κ_c⁻¹ * ‖f1D‖ := by ring

/-- **1D `H²` Elliptic Regularity**: the weak solution `y ∈ BoxH1Zero1D α β` of constant-coefficient
uniformly elliptic Dirichlet equation `-κ y'' + c₀ y = f` (`κ > 0`, `c₀ ≥ 0`) satisfies
`y' ∈ H¹(α, β)` with `y'' = κ⁻¹ (c₀ y - f)` and `‖y''‖_{L²} ≤ (κ⁻¹ + c₀ (β - α)² κ⁻²) ‖f‖_{L²}`. -/
@[main_result, folklore]
theorem dirichlet1D_h2_regularity (α β κ_c c₀ : ℝ) (hαβ : α < β) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α) (const1 β))) :
    let y := dirichletEllipticSolution (const1 α) (const1 β) (fun _ ↦ hαβ)
      (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ hc₀)
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
      (h1ZeroL2Dual (const1 α) (const1 β) f)
    ∃ w : BoxH1OneD α β,
      h1ZeroGrad (const1 α) (const1 β) 0 y = h1Val (const1 α) (const1 β) w ∧
        h1Grad (const1 α) (const1 β) 0 w =
          κ_c⁻¹ • (c₀ • h1ZeroVal (const1 α) (const1 β) y - f) ∧
        ‖h1Grad (const1 α) (const1 β) 0 w‖ ≤ (κ_c⁻¹ + c₀ * (β - α) ^ 2 * κ_c⁻¹ ^ 2) * ‖f‖ := by
  intro y
  let f1D : Lp ℝ 2 (intervalMeasure α β) := boxToIntervalL2 α β f
  let g1D : Lp ℝ 2 (intervalMeasure α β) := κ_c⁻¹ • (c₀ • h1ZeroVal1D α β y - f1D)
  let c_val : ℝ := -(β - α)⁻¹ * ∫ s in α..β, ∫ r in α..s, (Ioo α β).indicator (g1D : ℝ → ℝ) r
  obtain ⟨w, hw_deriv, hw_val⟩ := exists_h1_with_deriv α β hαβ c_val g1D
  have hw_mean : ∫ s in α..β, (h1Val1D α β w : ℝ → ℝ) s = 0 := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hw_val)]
    have hcont : Continuous (fun s ↦ ∫ r in α..s, (Ioo α β).indicator (g1D : ℝ → ℝ) r) :=
      intervalIntegral.continuous_primitive
        (fun _ _ ↦ (interval_l2_indicator_integrable g1D).intervalIntegrable) α
    rw [integral_add ((memLp_interval_of_continuous α β continuous_const).integrable one_le_two)
        ((memLp_interval_of_continuous α β hcont).integrable one_le_two),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hαβ.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le]
    dsimp [c_val]; field_simp [(sub_pos.mpr hαβ).ne']; ring
  have hy_mean : ∫ s in α..β, (h1ZeroDeriv1D α β y : ℝ → ℝ) s = 0 := by
    have heq : (∫ s in α..β, (h1ZeroDeriv1D α β y : ℝ → ℝ) s) = contRep1D α β y β := by
      simp only [contRep1D]
      rw [intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_of_le hαβ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (indicator_of_mem hs _).symm
    exact heq.trans (contRep1D_boundary α β hαβ y).2
  have hy_pde : ∀ v : BoxH1Zero1D α β, κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β v⟫_ℝ +
      c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β v⟫_ℝ = ⟪f1D, h1ZeroVal1D α β v⟫_ℝ :=
    fun v ↦ dirichlet1D_pde_identity α β κ_c c₀ hαβ hκ hc₀ f v
  have horth : ∀ φ : c1cSubmodule (const1 α) (const1 β), ⟪h1ZeroDeriv1D α β y - h1Val1D α β w,
      h1ZeroDeriv1D α β (embedC1cH1Zero (const1 α) (const1 β) φ)⟫_ℝ = 0 := by
    intro φ
    let uφ := embedC1cH1Zero (const1 α) (const1 β) φ
    have htr := trace_boxH1Zero_eq_zero (const1 α) (const1 β) (fun _ ↦ hαβ) 0 uφ
    have hgr := boxH1_green_identity (const1 α) (const1 β) (fun _ ↦ hαβ) 0 w
      (boxH1ZeroToH1 (const1 α) (const1 β) uφ)
    rw [htr.1, htr.2, inner_zero_right, inner_zero_right, sub_zero] at hgr
    have h1 : ⟪h1Val1D α β w, h1ZeroDeriv1D α β uφ⟫_ℝ =
        -⟪h1Deriv1D α β w, h1ZeroVal1D α β uφ⟫_ℝ := by
      change ⟪boxToIntervalL2 α β (h1Val (const1 α) (const1 β) w),
          boxToIntervalL2 α β (h1Grad (const1 α) (const1 β) 0
            (boxH1ZeroToH1 (const1 α) (const1 β) uφ))⟫_ℝ =
        -⟪boxToIntervalL2 α β (h1Grad (const1 α) (const1 β) 0 w),
          boxToIntervalL2 α β (h1Val (const1 α) (const1 β)
            (boxH1ZeroToH1 (const1 α) (const1 β) uφ))⟫_ℝ
      rw [boxToIntervalL2_inner, boxToIntervalL2_inner]; linarith [hgr]
    rw [inner_sub_left, h1, hw_deriv]
    have hdrv : ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β uφ⟫_ℝ =
        κ_c⁻¹ * (⟪f1D, h1ZeroVal1D α β uφ⟫_ℝ - c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β uφ⟫_ℝ) := by
      field_simp [hκ.ne']; linarith [hy_pde uφ]
    rw [hdrv]; dsimp [g1D]
    rw [inner_smul_left, inner_sub_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hmean_diff : ∫ s in α..β, ((h1ZeroDeriv1D α β y - h1Val1D α β w :
      Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) s = 0 := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    have hcon : ∫ s in Ioo α β, ((h1ZeroDeriv1D α β y - h1Val1D α β w :
        Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) s =
        (∫ s in Ioo α β, (h1ZeroDeriv1D α β y : ℝ → ℝ) s) -
          ∫ s in Ioo α β, (h1Val1D α β w : ℝ → ℝ) s := by
      rw [← integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_sub _ _))
    rw [hcon, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le,
      hy_mean, hw_mean, sub_zero]
  refine ⟨w, (boxToIntervalL2 α β).injective
    (sub_eq_zero.mp (du_bois_reymond_1d α β hαβ _ hmean_diff horth)), ?_, ?_⟩
  · apply (boxToIntervalL2 α β).injective
    change h1Deriv1D α β w =
      boxToIntervalL2 α β (κ_c⁻¹ • (c₀ • h1ZeroVal (const1 α) (const1 β) y - f))
    rw [hw_deriv, map_smul, map_sub, map_smul]; rfl
  · rw [← h1Deriv1D_norm α β w, hw_deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ.le)]
    have hy_bnd := dirichlet1D_solution_l2_bound α β κ_c c₀ hαβ hκ hc₀ f1D y (hy_pde y)
    have hf_eq : ‖f1D‖ = ‖f‖ := (boxToIntervalL2 α β).norm_map f
    rw [hf_eq] at hy_bnd
    calc κ_c⁻¹ * ‖c₀ • h1ZeroVal1D α β y - f1D‖
        ≤ κ_c⁻¹ * (‖c₀ • h1ZeroVal1D α β y‖ + ‖f1D‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hκ.le)
      _ = κ_c⁻¹ * (c₀ * ‖h1ZeroVal1D α β y‖ + ‖f‖) := by
          rw [norm_smul, Real.norm_of_nonneg hc₀, hf_eq]
      _ ≤ κ_c⁻¹ * (c₀ * ((β - α) ^ 2 * κ_c⁻¹ * ‖f‖) + ‖f‖) := by gcongr
      _ = (κ_c⁻¹ + c₀ * (β - α) ^ 2 * κ_c⁻¹ ^ 2) * ‖f‖ := by ring

/-- Any `v : ℝ → ℝ` equal on `(α, β)` to the antiderivative `∫ α..t g` of an `L²(α, β)`
function `g` with `∫ α..β g = 0` is realized by an element `u : BoxH1Zero1D α β`. -/
@[main_result, folklore]
theorem mem_boxH1Zero1D_of_piecewiseAntideriv (α β : ℝ) (hαβ : α < β) (v g : ℝ → ℝ)
    (hg_mem : MemLp g 2 (intervalMeasure α β)) (hg0 : ∫ s in α..β, g s = 0)
    (hv_eq : ∀ t ∈ Ioo α β, v t = ∫ s in α..t, g s) :
    ∃ u : BoxH1Zero1D α β,
      (h1ZeroVal1D α β u : ℝ → ℝ) =ᵐ[intervalMeasure α β] v ∧
        (h1ZeroDeriv1D α β u : ℝ → ℝ) =ᵐ[intervalMeasure α β] g := by
  let gLp := hg_mem.toLp g
  have hgLp0 : ∫ s in α..β, (gLp : ℝ → ℝ) s = 0 := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    have hcon : ∫ s in Ioo α β, (gLp : ℝ → ℝ) s = ∫ s in Ioo α β, g s :=
      setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp hg_mem.coeFn_toLp)
    rw [hcon, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le]; exact hg0
  obtain ⟨u, hu_deriv, hu_rep⟩ := exists_h1Zero_with_deriv α β hαβ gLp hgLp0
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [contRep1D_ae_eq α β hαβ u, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    rw [← ht, hu_rep t (Ioo_subset_Icc_self ht_mem), hv_eq t ht_mem,
      intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le ht_mem.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_mem.2.le)
        hg_mem.coeFn_toLp)] with s hs hs_m
    rw [indicator_of_mem (show s ∈ Ioo α β from ⟨hs_m.1, hs_m.2.trans ht_mem.2⟩)]; exact hs hs_m
  · rw [hu_deriv]; exact hg_mem.coeFn_toLp

end DuBoisReymondAndH2Regularity

end OptimizationDynamics.PDE.Elliptic
