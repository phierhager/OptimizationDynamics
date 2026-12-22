/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.SupportWeakL1
import Mathlib.Algebra.Order.Ring.Star
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.MeasurableNonautonomous
import OptimizationDynamics.Meta.Provenance

/-!
# Marchaud closure calculus, Hilbert weak Marchaud maps, funnel compactness, and stability (`3.08`)

Deepens Marchaud differential inclusion theory (`[aubin1984]`):
1. Closure calculus for `ODE.IsMarchaudMap` on arbitrary real normed spaces:
   constant compact convex sets, continuous linear maps, Minkowski sums, scalar multiplication,
   products, continuous linear conjugation, and nonempty intersections.
2. Infinite-dimensional separable Hilbert weak Marchaud maps (`ODE.IsWeakMarchaudMap`) with
   global forward AC existence (`IsWeakMarchaudMap.exists_global_solution`) via
   `exists_global_hilbert_measurable_inclusion_solution`.
3. Uniform parameter stability under graph-clustering perturbations
   (`marchaud_parameter_stability`) and compactness of the solution funnel in `C([a, b], E)`
   (`marchaud_solution_funnel_isCompact`) on arbitrary finite-dimensional real normed spaces.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

namespace ODE

section ClosureCalculus

variable {E E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Constant compact convex correspondence is Marchaud. -/
lemma IsMarchaudMap.const {C : Set E} (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hcomp : IsCompact C) : IsMarchaudMap (fun _ : E ↦ C) where
  nonempty _ := hne
  convex _ := hconv
  isCompact _ := hcomp
  upperHemicontinuous := upperHemicontinuous_iff.mpr fun _ U hU ↦ Eventually.of_forall fun _ ↦ hU
  linearGrowth := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨(max R 0).toNNReal, fun x v hv ↦ ?_⟩
    rw [Real.coe_toNNReal _ (le_max_right R 0)]
    have hvn : ‖v‖ ≤ max R 0 := by
      have := mem_closedBall.mp (hR hv); rw [dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    nlinarith [le_max_right R 0, norm_nonneg x]

/-- Single-valued continuous linear map `x ↦ {A x}` is Marchaud. -/
lemma IsMarchaudMap.of_continuousLinearMap (A : E →L[ℝ] E) :
    IsMarchaudMap (fun x : E ↦ ({A x} : Set E)) where
  nonempty x := singleton_nonempty (A x)
  convex x := convex_singleton (A x)
  isCompact x := isCompact_singleton
  upperHemicontinuous := upperHemicontinuous_iff.mpr fun x U hU ↦ by
    obtain ⟨V, hV_open, hAV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU
    have h_ax : V ∈ 𝓝 (A x) := hV_open.mem_nhds (hAV rfl)
    exact (A.continuous.continuousAt.eventually h_ax).mono fun y hy ↦
      mem_of_superset (hV_open.mem_nhdsSet.mpr (singleton_subset_iff.mpr hy)) hVU
  linearGrowth := by
    refine ⟨‖A‖₊, fun x v hv ↦ ?_⟩
    rw [mem_singleton_iff.mp hv]
    exact (A.le_opNorm x).trans (by
      change ‖A‖ * ‖x‖ ≤ ‖A‖ * (1 + ‖x‖)
      nlinarith [norm_nonneg A])

/-- Scalar multiplication `x ↦ c • F x` preserves `IsMarchaudMap`. -/
lemma IsMarchaudMap.smul {F : E → Set E} (hF : IsMarchaudMap F) (c : ℝ) :
    IsMarchaudMap (fun x ↦ c • F x) where
  nonempty x := (hF.nonempty x).smul_set
  convex x := (hF.convex x).smul c
  isCompact x := (hF.isCompact x).smul c
  upperHemicontinuous := upperHemicontinuous_iff.mpr fun x U hU ↦ by
    obtain ⟨V, hV_open, hsub, hVU⟩ := mem_nhdsSet_iff_exists.mp hU
    have hpre : (fun v : E ↦ c • v) ⁻¹' V ∈ 𝓝ˢ (F x) :=
      (hV_open.preimage (continuous_const_smul c)).mem_nhdsSet.mpr (by
        intro v hv; exact hsub (smul_mem_smul_set hv))
    exact ((upperHemicontinuous_iff.mp hF.upperHemicontinuous x) _ hpre).mono fun y hy ↦
      mem_of_superset (hV_open.mem_nhdsSet.mpr fun _ hw ↦ by
        obtain ⟨v, hv, rfl⟩ := hw
        exact subset_of_mem_nhdsSet hy hv) hVU
  linearGrowth := by
    obtain ⟨C, hC⟩ := hF.linearGrowth
    refine ⟨(|c|).toNNReal * C, fun x w hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := hw
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg c), norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x v hv) (abs_nonneg c)

omit [NormedSpace ℝ E] in
/-- Tube lemma for Minkowski sums of compact sets inside an open set. -/
private lemma exists_open_add_subset {K₁ K₂ U : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hU : IsOpen U) (hsub : K₁ + K₂ ⊆ U) :
    ∃ V W : Set E, IsOpen V ∧ IsOpen W ∧ K₁ ⊆ V ∧ K₂ ⊆ W ∧ V + W ⊆ U := by
  have h_open_prod : IsOpen ((fun p : E × E ↦ p.1 + p.2) ⁻¹' U) :=
    hU.preimage continuous_add
  have h_prod_sub : K₁ ×ˢ K₂ ⊆ (fun p : E × E ↦ p.1 + p.2) ⁻¹' U := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩; exact hsub (add_mem_add ha hb)
  obtain ⟨V, W, hV, hW, hKV, hKW, hVW⟩ :=
    generalized_tube_lemma hK₁ hK₂ h_open_prod h_prod_sub
  refine ⟨V, W, hV, hW, hKV, hKW, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hVW (mk_mem_prod ha hb)

/-- Minkowski sum `x ↦ F x + G x` preserves `IsMarchaudMap`. -/
lemma IsMarchaudMap.add {F G : E → Set E} (hF : IsMarchaudMap F) (hG : IsMarchaudMap G) :
    IsMarchaudMap (fun x ↦ F x + G x) where
  nonempty x := (hF.nonempty x).add (hG.nonempty x)
  convex x := (hF.convex x).add (hG.convex x)
  isCompact x := (hF.isCompact x).add (hG.isCompact x)
  upperHemicontinuous := upperHemicontinuous_iff.mpr fun x U hU ↦ by
    obtain ⟨U₀, hU₀_open, hsub, hU₀U⟩ := mem_nhdsSet_iff_exists.mp hU
    obtain ⟨V, W, hV, hW, hFV, hGW, hVW⟩ :=
      exists_open_add_subset (hF.isCompact x) (hG.isCompact x) hU₀_open hsub
    have hevF := (upperHemicontinuous_iff.mp hF.upperHemicontinuous x) V (hV.mem_nhdsSet.mpr hFV)
    have hevG := (upperHemicontinuous_iff.mp hG.upperHemicontinuous x) W (hW.mem_nhdsSet.mpr hGW)
    filter_upwards [hevF, hevG] with y hyF hyG
    exact mem_of_superset (hU₀_open.mem_nhdsSet.mpr (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hVW (add_mem_add (subset_of_mem_nhdsSet hyF ha) (subset_of_mem_nhdsSet hyG hb)))) hU₀U
  linearGrowth := by
    obtain ⟨C₁, hC₁⟩ := hF.linearGrowth
    obtain ⟨C₂, hC₂⟩ := hG.linearGrowth
    refine ⟨C₁ + C₂, fun x w hw ↦ ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    push_cast
    linarith [norm_add_le u v, hC₁ x u hu, hC₂ x v hv]

/-- Cartesian product `(x, y) ↦ F x ×ˢ G y` preserves `IsMarchaudMap`. -/
lemma IsMarchaudMap.prod {F : E → Set E} {G : E₂ → Set E₂}
    (hF : IsMarchaudMap F) (hG : IsMarchaudMap G) :
    IsMarchaudMap (fun p : E × E₂ ↦ F p.1 ×ˢ G p.2) where
  nonempty p := (hF.nonempty p.1).prod (hG.nonempty p.2)
  convex p := (hF.convex p.1).prod (hG.convex p.2)
  isCompact p := (hF.isCompact p.1).prod (hG.isCompact p.2)
  upperHemicontinuous := upperHemicontinuous_iff.mpr fun p U hU ↦ by
    obtain ⟨U₀, hU₀_open, hsub, hU₀U⟩ := mem_nhdsSet_iff_exists.mp hU
    obtain ⟨V, W, hV, hW, hFV, hGW, hVW⟩ :=
      generalized_tube_lemma (hF.isCompact p.1) (hG.isCompact p.2) hU₀_open hsub
    have hevF := (continuous_fst.continuousAt.eventually
      ((upperHemicontinuous_iff.mp hF.upperHemicontinuous p.1) V (hV.mem_nhdsSet.mpr hFV)))
    have hevG := (continuous_snd.continuousAt.eventually
      ((upperHemicontinuous_iff.mp hG.upperHemicontinuous p.2) W (hW.mem_nhdsSet.mpr hGW)))
    filter_upwards [hevF, hevG] with q hqF hqG
    exact mem_of_superset (hU₀_open.mem_nhdsSet.mpr (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact hVW ⟨subset_of_mem_nhdsSet hqF ha, subset_of_mem_nhdsSet hqG hb⟩)) hU₀U
  linearGrowth := by
    obtain ⟨C₁, hC₁⟩ := hF.linearGrowth
    obtain ⟨C₂, hC₂⟩ := hG.linearGrowth
    refine ⟨C₁ + C₂, fun p v hv ↦ ?_⟩
    rw [Prod.norm_def]
    have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h2 : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    apply max_le
    · have := (hC₁ p.1 v.1 hv.1).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right h1 1) C₁.coe_nonneg)
      push_cast; linarith [mul_nonneg C₂.coe_nonneg (show 0 ≤ 1 + ‖p‖ by positivity)]
    · have := (hC₂ p.2 v.2 hv.2).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right h2 1) C₂.coe_nonneg)
      push_cast; linarith [mul_nonneg C₁.coe_nonneg (show 0 ≤ 1 + ‖p‖ by positivity)]

/-- Continuous linear conjugation `x ↦ A '' F (B x)` preserves `IsMarchaudMap`. -/
lemma IsMarchaudMap.comp_clm {F : E₂ → Set E₂} (hF : IsMarchaudMap F)
    (A : E₂ →L[ℝ] E) (B : E →L[ℝ] E₂) :
    IsMarchaudMap (fun x ↦ A '' F (B x)) where
  nonempty x := (hF.nonempty (B x)).image A
  convex x := (hF.convex (B x)).linear_image A.toLinearMap
  isCompact x := (hF.isCompact (B x)).image A.continuous
  upperHemicontinuous := upperHemicontinuous_iff.mpr fun x U hU ↦ by
    obtain ⟨U₀, hU₀_open, hsub, hU₀U⟩ := mem_nhdsSet_iff_exists.mp hU
    have hpre : A ⁻¹' U₀ ∈ 𝓝ˢ (F (B x)) :=
      (hU₀_open.preimage A.continuous).mem_nhdsSet.mpr fun v hv ↦ hsub ⟨v, hv, rfl⟩
    exact (B.continuous.continuousAt.eventually
      ((upperHemicontinuous_iff.mp hF.upperHemicontinuous (B x)) _ hpre)).mono fun y hy ↦
        mem_of_superset (hU₀_open.mem_nhdsSet.mpr (by
          rintro _ ⟨v, hv, rfl⟩; exact subset_of_mem_nhdsSet hy hv)) hU₀U
  linearGrowth := by
    obtain ⟨C, hC⟩ := hF.linearGrowth
    refine ⟨‖A‖₊ * C * max ‖B‖₊ 1, fun x w hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := hw
    have hB : 1 + ‖B x‖ ≤ ((max ‖B‖₊ 1 : ℝ≥0) : ℝ) * (1 + ‖x‖) := by
      have h1 : ‖B x‖ ≤ ‖B‖ * ‖x‖ := B.le_opNorm x
      have h2 : ‖B‖ ≤ ((max ‖B‖₊ 1 : ℝ≥0) : ℝ) := le_max_left _ _
      have h3 : (1 : ℝ) ≤ ((max ‖B‖₊ 1 : ℝ≥0) : ℝ) := le_max_right _ _
      nlinarith [norm_nonneg x]
    calc ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
      _ ≤ ‖A‖ * ((C : ℝ) * (1 + ‖B x‖)) := mul_le_mul_of_nonneg_left (hC (B x) v hv) (norm_nonneg _)
      _ ≤ ‖A‖ * ((C : ℝ) * (((max ‖B‖₊ 1 : ℝ≥0) : ℝ) * (1 + ‖x‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB C.coe_nonneg) (norm_nonneg _)
      _ = ((‖A‖₊ * C * max ‖B‖₊ 1 : ℝ≥0) : ℝ) * (1 + ‖x‖) := by push_cast; ring

/-- Nonempty intersection of a Marchaud map with a closed-graph correspondence is Marchaud. -/
lemma IsMarchaudMap.inter_of_isClosed_graph {F G : E → Set E} (hF : IsMarchaudMap F)
    (hne : ∀ x, (F x ∩ G x).Nonempty) (hconvG : ∀ x, Convex ℝ (G x))
    (hgraphG : IsClosed {p : E × E | p.2 ∈ G p.1}) :
    IsMarchaudMap (fun x ↦ F x ∩ G x) where
  nonempty := hne
  convex x := (hF.convex x).inter (hconvG x)
  isCompact x :=
    (hF.isCompact x).inter_right (hgraphG.preimage (continuous_const.prodMk continuous_id))
  upperHemicontinuous := upperHemicontinuous_iff.mpr fun x U hU ↦ by
    obtain ⟨U₀, hU₀_open, hsub, hU₀U⟩ := mem_nhdsSet_iff_exists.mp hU
    have hGW : ∀ᶠ y in 𝓝 x, ∀ v ∈ F y, v ∈ G y → v ∈ U₀ := by
      by_contra hnot
      have hfreq : ∃ᶠ y in 𝓝 x, ∃ v ∈ F y, v ∈ G y ∧ v ∉ U₀ := by
        rw [Filter.not_eventually] at hnot
        exact hnot.mono fun y hy ↦ by push Not at hy; exact hy
      have h_n : ∀ n : ℕ, ∃ y ∈ ball x (1 / (n + 1 : ℝ)), ∃ v ∈ F y, v ∈ G y ∧ v ∉ U₀ := by
        intro n
        obtain ⟨y, hy⟩ :=
          (hfreq.and_eventually (ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / (n + 1)))).exists
        exact ⟨y, hy.2, hy.1⟩
      choose yseq hy_b vseq hvF hvG hvU using h_n
      have hy_lim : Tendsto yseq atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ (mem_ball.mp (hy_b n)).trans_le (by
          have : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          exact this.trans hN.le)⟩
      have h_dist_zero : Tendsto (fun n ↦ Metric.infDist (vseq n) (F x)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let V := Metric.thickening ε (F x)
        have hev := (upperHemicontinuous_iff.mp hF.upperHemicontinuous x) V
          (Metric.isOpen_thickening.mem_nhdsSet.mpr (Metric.self_subset_thickening hε (F x)))
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hy_lim.eventually hev)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hvV := subset_of_mem_nhdsSet (hN n hn) (hvF n)
        obtain ⟨w, hw, hdw⟩ := Metric.mem_thickening_iff.mp hvV
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
        exact (Metric.infDist_le_dist_of_mem hw).trans_lt hdw
      have h_min : ∀ n, ∃ w ∈ F x, dist (vseq n) w = Metric.infDist (vseq n) (F x) := fun n ↦ by
        obtain ⟨w, hw, hmin⟩ := (hF.isCompact x).exists_isMinOn (hF.nonempty x)
          (continuous_const.dist continuous_id).continuousOn
        refine ⟨w, hw, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hw)⟩
        exact (Metric.le_infDist (hF.nonempty x)).mpr fun z hz ↦ hmin hz
      choose pseq hpF hp_eq using h_min
      obtain ⟨p₀, hp₀F, χ, hχ, hp_lim⟩ := (hF.isCompact x).tendsto_subseq hpF
      have hv_lim : Tendsto (fun k ↦ vseq (χ k)) atTop (𝓝 p₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦
          (dist_triangle (vseq (χ k)) (pseq (χ k)) p₀).trans_eq (by rw [hp_eq])) ?_
        simpa using (h_dist_zero.comp hχ.tendsto_atTop).add
          (tendsto_iff_dist_tendsto_zero.mp hp_lim)
      have hp₀G : p₀ ∈ G x :=
        hgraphG.mem_of_tendsto ((hy_lim.comp hχ.tendsto_atTop).prodMk_nhds hv_lim)
          (Eventually.of_forall fun k ↦ hvG (χ k))
      have hp₀U : p₀ ∈ U₀ := hsub ⟨hp₀F, hp₀G⟩
      obtain ⟨k, hk⟩ := (hv_lim.eventually (hU₀_open.mem_nhds hp₀U)).exists
      exact hvU (χ k) hk
    exact hGW.mono fun y hy ↦
      mem_of_superset (hU₀_open.mem_nhdsSet.mpr fun v hv ↦ hy v hv.1 hv.2) hU₀U
  linearGrowth := by
    obtain ⟨C, hC⟩ := hF.linearGrowth
    exact ⟨C, fun x v hv ↦ hC x v hv.1⟩

end ClosureCalculus

section WeakMarchaud

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Infinite-dimensional weak Marchaud correspondence on a separable real Hilbert space `H`. -/
structure IsWeakMarchaudMap (F : H → Set H) : Prop where
  nonempty : ∀ x, (F x).Nonempty
  convex : ∀ x, Convex ℝ (F x)
  isClosed : ∀ x, IsClosed (F x)
  linearGrowth : ∃ C : NNReal, ∀ x v, v ∈ F x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖)
  weak_usc_support : ∀ (x : H) (u : ℕ → H) (p : StrongDual ℝ H),
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
    limsup (fun n ↦ supportFun (F (u n)) p) atTop ≤ supportFun (F x) p

/-- Global forward existence for weak Marchaud differential inclusions on arbitrary separable
real Hilbert spaces (`[aubin1984]`). -/
@[main_result, cite aubin1984
  "Chapter 2, Section 2.1, Infinite-dimensional Hilbert weak Marchaud existence"]
theorem IsWeakMarchaudMap.exists_global_solution {F : H → Set H} (hF : IsWeakMarchaudMap F)
    (s : ℝ) (x₀ : H) :
    ∃ γ : ℝ → H, γ s = x₀ ∧
      (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ t ≥ s, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp ((hF.linearGrowth.choose : ℝ) * (t - s))) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
  let C : NNReal := hF.linearGrowth.choose
  have hC := hF.linearGrowth.choose_spec
  have hcara : ∀ T ≥ s, IsCaratheodoryInclusionOn s T (fun _ ↦ F) (fun _ ↦ (C : ℝ)) :=
    fun T hT ↦
      { le := hT
        integrableOn_bound := continuousOn_const.integrableOn_Icc
        ae_nonneg := Eventually.of_forall fun _ ↦ C.coe_nonneg
        nonempty := fun _ x ↦ hF.nonempty x
        isClosed := fun _ x ↦ hF.isClosed x
        convex := fun _ x ↦ hF.convex x
        effrosMeasurable := fun x ↦
          OptimizationDynamics.Correspondence.isEffrosMeasurable_const (F x)
        ae_linearGrowth := Eventually.of_forall fun _ x v hv ↦ hC x v hv
        ae_weak_usc_support := Eventually.of_forall fun _ x u p hu ↦
          hF.weak_usc_support x u p hu }
  obtain ⟨γ, hγs, hγ_ac, hγ_env, hγ_der⟩ :=
    exists_global_hilbert_measurable_inclusion_solution hcara x₀
  refine ⟨γ, hγs, hγ_ac, fun t ht ↦ ?_, hγ_der⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hγ_env t ht

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H]
  [BorelSpace H] in
/-- Constant nonempty closed bounded convex set yields a weak Marchaud map. -/
lemma IsWeakMarchaudMap.const {C : Set H} (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hclosed : IsClosed C) (hbdd : IsBounded C) : IsWeakMarchaudMap (fun _ : H ↦ C) where
  nonempty _ := hne
  convex _ := hconv
  isClosed _ := hclosed
  linearGrowth := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    refine ⟨(max R 0).toNNReal, fun x v hv ↦ ?_⟩
    rw [Real.coe_toNNReal _ (le_max_right R 0)]
    have hvn : ‖v‖ ≤ max R 0 := by
      have := mem_closedBall.mp (hR hv); rw [dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    nlinarith [le_max_right R 0, norm_nonneg x]
  weak_usc_support _ _ p _ := by simp [limsup_const]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H]
  [BorelSpace H] in
/-- Continuous linear map `x ↦ {A x}` yields a weak Marchaud map on any separable Hilbert space. -/
lemma IsWeakMarchaudMap.of_continuousLinearMap (A : H →L[ℝ] H) :
    IsWeakMarchaudMap (fun x : H ↦ ({A x} : Set H)) where
  nonempty x := singleton_nonempty (A x)
  convex x := convex_singleton (A x)
  isClosed x := isClosed_singleton
  linearGrowth := ⟨‖A‖₊, fun x v hv ↦ by
    rw [mem_singleton_iff.mp hv]
    exact (A.le_opNorm x).trans (by
      change ‖A‖ * ‖x‖ ≤ ‖A‖ * (1 + ‖x‖)
      nlinarith [norm_nonneg A])⟩
  weak_usc_support x u p hu := by
    have hsup : ∀ z : H, supportFun ({A z} : Set H) p = p (A z) := fun z ↦ by
      simp [supportFun]
    simp_rw [hsup]
    have hlim : Tendsto (fun n ↦ p (A (u n))) atTop (𝓝 (p (A x))) :=
      (tendsto_toWeakSpace_iff.mp hu) (p.comp A)
    exact hlim.limsup_eq.le

end WeakMarchaud

section FunnelAndStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Predicate that `γ : ℝ → E` is an AC solution of `γ'(t) ∈ F(γ t)` on `[a, b]`. -/
def IsInclusionSolutionOn (a b : ℝ) (F : E → Set E) (γ : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval γ a b ∧
  ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t)

/-- **Uniform parameter stability for Marchaud differential inclusions** ([aubin1984]).
If `F_n` have uniform linear growth `‖v‖ ≤ C * (1 + ‖x‖)` and graph-cluster into a Marchaud map
`F` (in the support-function sense `x_n → x → limsup_n σ(F_n(x_n), p) ≤ σ(F(x), p)`), and `γ_n`
are solutions of `γ_n' ∈ F_n(γ_n)` on `[a, b]` with initial values in a compact set `K₀`, then
a subsequence converges uniformly on `[a, b]` to an actual solution of `γ' ∈ F(γ)` with
`γ a ∈ K₀`. -/
@[main_result, cite aubin1984
  "Chapter 2, Section 2.1, Compactness and upper semicontinuity of Marchaud solution sets"]
theorem marchaud_parameter_stability {a b : ℝ} (hab : a ≤ b)
    {F : E → Set E} (hF : IsMarchaudMap F)
    {Fn : ℕ → E → Set E} (hFn : ∀ n, IsMarchaudMap (Fn n)) {C : NNReal}
    (hFn_bdd : ∀ n x v, v ∈ Fn n x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖))
    (hFn_lim : ∀ (x : E) (φ : ℕ → ℕ) (u : ℕ → E) (p : StrongDual ℝ E),
      StrictMono φ → Tendsto u atTop (𝓝 x) →
      limsup (fun j ↦ supportFun (Fn (φ j) (u j)) p) atTop ≤ supportFun (F x) p)
    {K₀ : Set E} (hK₀ : IsCompact K₀)
    {γn : ℕ → ℝ → E}
    (hinit : ∀ n, γn n a ∈ K₀)
    (hsol : ∀ n, IsInclusionSolutionOn a b (Fn n) (γn n)) :
    ∃ (γ : ℝ → E) (φ : ℕ → ℕ), StrictMono φ ∧
      γ a ∈ K₀ ∧ IsInclusionSolutionOn a b F γ ∧
      TendstoUniformlyOn (fun j ↦ γn (φ j)) γ atTop (Icc a b) := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin d)) (by simp [d])).toContinuousLinearEquiv
  let M : ℝ := max ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ 1
  let N : ℝ := max ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ 1
  let C' : ℝ := (C : ℝ) * (M * N)
  obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_closedBall 0
  let R_init : ℝ := max R₀ 0
  have hinit_bd : ∀ n, ‖γn n a‖ ≤ R_init := fun n ↦ by
    have := mem_closedBall.mp (hR₀ (hinit n)); rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  let R : ℝ := (R_init + 1) * Real.exp ((C : ℝ) * (b - a))
  have hγn_bd : ∀ n, ∀ t ∈ Icc a b, ‖γn n t‖ + 1 ≤ R := fun n t ht ↦ by
    have h_ac := (hsol n).1
    have h_d_ae : ∀ᵐ s ∂volume.restrict (Icc a b),
        ‖deriv (γn n) s‖ ≤ (C : ℝ) * (1 + ‖γn n s‖) := by
      filter_upwards [(hsol n).2] with s ⟨v, hd, hv⟩
      rw [hd.deriv]; exact hFn_bdd n _ _ hv
    have h_eq : ∀ r ∈ Icc a b, γn n r = γn n a + ∫ s in a..r, deriv (γn n) s := fun r hr ↦ by
      have h_ftc : ∀ (i : Fin d),
          e (γn n r) i - e (γn n a) i = ∫ s in a..r, deriv (fun t ↦ e (γn n t) i) s := by
        intro i
        let φ_i : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp e.toContinuousLinearMap
        have h_ac_i : AbsolutelyContinuousOnInterval (fun t ↦ φ_i (γn n t)) a r :=
          φ_i.lipschitzWith.comp_absolutelyContinuousOnInterval
            (h_ac.mono (by rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hr.2))
        simpa [φ_i] using h_ac_i.integral_deriv_eq_sub.symm
      have h_cont_r : ContinuousOn (γn n) (Icc a b) := uIcc_of_le hab ▸ h_ac.continuousOn
      have h_d_meas : AEStronglyMeasurable (deriv (γn n)) (volume.restrict (Icc a b)) :=
        aestronglyMeasurable_deriv (γn n) _
      have h_d_int : IntegrableOn (deriv (γn n)) (Icc a b) := by
        obtain ⟨K_n, hK_n⟩ := (isCompact_Icc.image_of_continuousOn h_cont_r.norm).bddAbove
        refine Integrable.mono (continuousOn_const.integrableOn_Icc
          (f := fun _ ↦ (C : ℝ) * (1 + max K_n 0))) h_d_meas ?_
        filter_upwards [h_d_ae, ae_restrict_mem measurableSet_Icc] with s hs hsm
        rw [Real.norm_of_nonneg (by positivity)]
        exact hs.trans (mul_le_mul_of_nonneg_left
          (by linarith [(hK_n ⟨s, hsm, rfl⟩).trans (le_max_left K_n 0)]) C.coe_nonneg)
      have h_coord_eq : ∀ i : Fin d,
          (e (γn n r)) i = (e (γn n a + ∫ s in a..r, deriv (γn n) s)) i := by
        intro i
        let φ_i : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp e.toContinuousLinearMap
        have h_i_der : ∀ᵐ s ∂volume.restrict (Icc a r),
            deriv (fun t ↦ φ_i (γn n t)) s = φ_i (deriv (γn n) s) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right hr.2) (hsol n).2] with s ⟨v, hd, _⟩
          have h1 : deriv (fun t ↦ φ_i (γn n t)) s = φ_i v :=
            (φ_i.hasFDerivAt.comp_hasDerivAt s hd).deriv
          rw [h1, hd.deriv]
        have h_sub_i := h_ftc i
        have h_int_eq : ∫ s in a..r, deriv (fun t ↦ φ_i (γn n t)) s =
            φ_i (∫ s in a..r, deriv (γn n) s) := by
          rw [intervalIntegral.integral_of_le hr.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
            integral_congr_ae h_i_der, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hr.1]
          exact φ_i.intervalIntegral_comp_comm
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
              (h_d_int.mono_set (Icc_subset_Icc_right hr.2)))
        have : φ_i (γn n r) - φ_i (γn n a) = φ_i (∫ s in a..r, deriv (γn n) s) := by
          rw [← h_int_eq]; exact h_sub_i
        have h_eq' : φ_i (γn n r) = φ_i (∫ s in a..r, deriv (γn n) s) + φ_i (γn n a) :=
          eq_add_of_sub_eq this
        rw [map_add, add_comm]; exact h_eq'
      exact e.injective (by ext i; exact h_coord_eq i)
    have h_gronwall : ∀ r ∈ Icc a b,
        ‖γn n r‖ + 1 ≤ (‖γn n a‖ + 1) + ∫ s in a..r, (C : ℝ) * (‖γn n s‖ + 1) := by
      intro r hr
      have h_cont_r : ContinuousOn (γn n) (Icc a b) := uIcc_of_le hab ▸ h_ac.continuousOn
      have h_d_int : IntegrableOn (deriv (γn n)) (Icc a r) := by
        obtain ⟨K_n, hK_n⟩ := (isCompact_Icc.image_of_continuousOn h_cont_r.norm).bddAbove
        refine Integrable.mono (continuousOn_const.integrableOn_Icc
          (f := fun _ ↦ (C : ℝ) * (1 + max K_n 0))) (aestronglyMeasurable_deriv (γn n) _) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2) h_d_ae,
          ae_restrict_mem measurableSet_Icc] with s hs hsm
        rw [Real.norm_of_nonneg (by positivity)]
        exact hs.trans (mul_le_mul_of_nonneg_left
          (by linarith [(hK_n ⟨s, ⟨hsm.1, hsm.2.trans hr.2⟩, rfl⟩).trans (le_max_left K_n 0)])
          C.coe_nonneg)
      have h_int_le : ∫ s in a..r, ‖deriv (γn n) s‖ ≤ ∫ s in a..r, (C : ℝ) * (‖γn n s‖ + 1) := by
        rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
        refine integral_mono_ae (h_d_int.mono_set Ioc_subset_Icc_self).norm
          (((h_cont_r.mono (Icc_subset_Icc_right hr.2)).norm.add continuousOn_const).const_mul
            (C : ℝ) |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioc a r ⊆ Icc a b from fun s hs ↦ ⟨hs.1.le, hs.2.trans hr.2⟩) h_d_ae] with s hs
        rwa [add_comm 1 ‖γn n s‖] at hs
      calc ‖γn n r‖ + 1 = ‖γn n a + ∫ s in a..r, deriv (γn n) s‖ + 1 := by rw [← h_eq r hr]
        _ ≤ (‖γn n a‖ + 1) + ∫ s in a..r, ‖deriv (γn n) s‖ := by
            have h1 := norm_add_le (γn n a) (∫ s in a..r, deriv (γn n) s)
            have h2 := intervalIntegral.norm_integral_le_integral_norm
              (μ := volume) hr.1 (f := deriv (γn n))
            linarith
        _ ≤ (‖γn n a‖ + 1) + ∫ s in a..r, (C : ℝ) * (‖γn n s‖ + 1) := by linarith
    have h_gr := le_mul_exp_integral_of_le_add_integral_mul_l1
      ((uIcc_of_le hab ▸ h_ac.continuousOn).norm.add continuousOn_const)
      continuousOn_const.integrableOn_Icc (Eventually.of_forall fun _ ↦ C.coe_nonneg)
      h_gronwall t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h_gr
    have h_exp : Real.exp ((C : ℝ) * (t - a)) ≤ Real.exp ((C : ℝ) * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) C.coe_nonneg)
    rw [mul_comm (t - a) (C : ℝ), mul_comm _ (‖γn n a‖ + 1)] at h_gr
    exact h_gr.trans (mul_le_mul (by linarith [hinit_bd n]) h_exp
      (Real.exp_pos _).le (by positivity))
  let L_val : ℝ := (C : ℝ) * R
  have hγn_lip : ∀ n, LipschitzOnWith L_val.toNNReal (γn n) (Icc a b) := fun n ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
    have h_ac_st : AbsolutelyContinuousOnInterval (γn n) s t :=
      (hsol n).1.mono (by rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
    have h_d_ae : ∀ᵐ τ ∂volume.restrict (Icc s t), ‖deriv (γn n) τ‖ ≤ L_val := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) (hsol n).2,
        ae_restrict_mem measurableSet_Icc] with τ ⟨v, hd, hv⟩ hτ
      rw [hd.deriv]
      exact (hFn_bdd n _ _ hv).trans (by
        rw [add_comm 1 ‖γn n τ‖]
        exact mul_le_mul_of_nonneg_left (hγn_bd n τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩)
          C.coe_nonneg)
    have h_norm : ‖γn n t - γn n s‖ ≤ L_val * (t - s) := by
      by_contra hgt; push Not at hgt
      have hne_ts : γn n t - γn n s ≠ 0 := fun h0 ↦ by
        have h1 : ‖γn n t - γn n s‖ = 0 := by rw [h0, norm_zero]
        linarith [mul_nonneg (by positivity : 0 ≤ L_val) (sub_nonneg.mpr hst)]
      obtain ⟨p, hp_norm, hp_val⟩ := exists_dual_vector ℝ (γn n t - γn n s)
        (norm_ne_zero_iff.mpr hne_ts)
      have h_ftc : p (γn n t) - p (γn n s) = ∫ τ in s..t, deriv (fun r ↦ p (γn n r)) τ :=
        (p.lipschitzWith.comp_absolutelyContinuousOnInterval h_ac_st).integral_deriv_eq_sub.symm
      have h_le_int : ∫ τ in s..t, deriv (fun r ↦ p (γn n r)) τ ≤ ∫ τ in s..t, L_val := by
        rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
        refine integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
            (p.lipschitzWith.comp_absolutelyContinuousOnInterval h_ac_st).intervalIntegrable_deriv)
          (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self)
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) (hsol n).2),
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h_d_ae] with τ ⟨v, hd, _⟩ hbd
        have h1 : deriv (fun r ↦ p (γn n r)) τ = p v :=
          (p.hasFDerivAt.comp_hasDerivAt τ hd).deriv
        rw [h1]
        have hd_v : deriv (γn n) τ = v := hd.deriv
        rw [hd_v] at hbd
        exact (le_abs_self _).trans ((p.le_opNorm v).trans (by
          rw [hp_norm, one_mul]; exact hbd))
      rw [← map_sub, hp_val] at h_ftc
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h_le_int
      have := h_ftc.trans_le h_le_int
      exact not_lt_of_ge (by simpa only [RCLike.ofReal_real_eq_id, id_eq] using this) hgt
    rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h_norm
  let vseq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun n t ↦ e (deriv (γn n) t)
  have hv_meas : ∀ n, AEStronglyMeasurable (vseq n) (volume.restrict (Icc a b)) := fun n ↦
    e.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_deriv (γn n) _)
  have hv_bd : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖vseq n t‖ ≤ M * L_val := fun n ↦ by
    filter_upwards [(hsol n).2, ae_restrict_mem measurableSet_Icc] with t ⟨v, hd, hv⟩ ht
    dsimp only [vseq]
    rw [hd.deriv]
    exact (e.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul (le_max_left _ _)
        ((hFn_bdd n _ _ hv).trans (by
          rw [add_comm 1 ‖γn n t‖]
          exact mul_le_mul_of_nonneg_left (hγn_bd n t ht) C.coe_nonneg))
        (norm_nonneg v) (by positivity))
  obtain ⟨w', φ₁, hφ₁, hw'_int, hw'_bd, hweak⟩ :=
    exists_subseq_weakL1_hilbert hab continuousOn_const.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ by positivity) hv_meas hv_bd
  obtain ⟨x₀, hx₀K, φ₂, hφ₂, hx₀_lim⟩ := hK₀.tendsto_subseq (fun j ↦ hinit (φ₁ j))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let w : ℝ → E := fun t ↦ e.symm (w' t)
  let γ : ℝ → E := fun t ↦ x₀ + ∫ s in a..t, w s
  have hw_int : IntegrableOn w (Icc a b) := e.symm.toContinuousLinearMap.integrable_comp hw'_int
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    (LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw_int)
        |>.absolutelyContinuousOnInterval_intervalIntegral_banach (c := a) left_mem_uIcc)
  have hγ_pt : ∀ t ∈ Icc a b, Tendsto (fun j ↦ γn (φ j) t) atTop (𝓝 (γ t)) := by
    intro t ht
    rw [show Tendsto (fun j ↦ γn (φ j) t) atTop (𝓝 (γ t)) ↔
      Tendsto (fun j ↦ (EuclideanSpace.equiv (Fin d) ℝ) (e (γn (φ j) t))) atTop
        (𝓝 ((EuclideanSpace.equiv (Fin d) ℝ) (e (γ t)))) from
        ⟨fun h ↦ (((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp e.continuous).tendsto _).comp h,
         fun h ↦ by
           have h' := ((e.symm.continuous.comp
             (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).tendsto _).comp h
           have h_eq : ((⇑e.symm ∘ ⇑(EuclideanSpace.equiv (Fin d) ℝ).symm) ∘
               fun j ↦ (EuclideanSpace.equiv (Fin d) ℝ) (e (γn (φ j) t))) =
               fun j ↦ γn (φ j) t := by funext j; simp
           have h_eq0 : (⇑e.symm ∘ ⇑(EuclideanSpace.equiv (Fin d) ℝ).symm)
               ((EuclideanSpace.equiv (Fin d) ℝ) (e (γ t))) = γ t := by simp
           rwa [h_eq, h_eq0] at h'⟩]
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    let z : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let g : ℝ → EuclideanSpace ℝ (Fin d) := (Icc a t).indicator (fun _ ↦ z)
    have hlim := (hweak g (aestronglyMeasurable_const.indicator measurableSet_Icc)
      ⟨‖z‖, Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Icc a t <;> simp [g, hs]⟩).comp
      hφ₂.tendsto_atTop
    have h_eq_v : ∀ j, ∫ s in a..b, ⟪g s, vseq (φ j) s⟫ =
        (e (γn (φ j) t)) i - (e (γn (φ j) a)) i := fun j ↦ by
      rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      have h_inner : (Icc a b).indicator (fun s ↦ ⟪g s, vseq (φ j) s⟫) =
          (Icc a t).indicator (fun s ↦ (vseq (φ j) s) i) := by
        ext s; by_cases hs : s ∈ Icc a t
        · have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
          rw [indicator_of_mem hs_ab, indicator_of_mem hs]
          simp [g, z, hs, EuclideanSpace.inner_single_left]
        · by_cases hs_ab : s ∈ Icc a b
          · rw [indicator_of_mem hs_ab, indicator_of_notMem hs]; simp [g, hs]
          · rw [indicator_of_notMem hs_ab, indicator_of_notMem hs]
      rw [h_inner, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      let φ_i : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp e.toContinuousLinearMap
      have h_ac_j : AbsolutelyContinuousOnInterval (fun r ↦ φ_i (γn (φ j) r)) a t :=
        φ_i.lipschitzWith.comp_absolutelyContinuousOnInterval
          ((hsol (φ j)).1.mono (by
            rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2))
      have h_ae : ∀ᵐ s ∂volume.restrict (Ioc a t),
          (vseq (φ j) s) i = deriv (fun r ↦ φ_i (γn (φ j) r)) s := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioc a t ⊆ Icc a b from fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩) (hsol (φ j)).2]
          with s ⟨v, hd, _⟩
        have h1 : deriv (fun r ↦ φ_i (γn (φ j) r)) s = φ_i v :=
          (φ_i.hasFDerivAt.comp_hasDerivAt s hd).deriv
        rw [h1, show vseq (φ j) s = e v by dsimp only [vseq]; rw [hd.deriv]]
        rfl
      rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae h_ae,
        ← intervalIntegral.integral_of_le ht.1, h_ac_j.integral_deriv_eq_sub]
      rfl
    have h_eq_w : ∫ s in a..b, ⟪g s, w' s⟫ = (e (γ t)) i - (e x₀) i := by
      rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      have h_inner : (Icc a b).indicator (fun s ↦ ⟪g s, w' s⟫) =
          (Icc a t).indicator (fun s ↦ (w' s) i) := by
        ext s; by_cases hs : s ∈ Icc a t
        · have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
          rw [indicator_of_mem hs_ab, indicator_of_mem hs]
          simp [g, z, hs, EuclideanSpace.inner_single_left]
        · by_cases hs_ab : s ∈ Icc a b
          · rw [indicator_of_mem hs_ab, indicator_of_notMem hs]; simp [g, hs]
          · rw [indicator_of_notMem hs_ab, indicator_of_notMem hs]
      rw [h_inner, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      dsimp only [γ]; rw [map_add, PiLp.add_apply, add_sub_cancel_left]
      let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
      have h_int_w' : IntervalIntegrable w' volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hw'_int.mono_set (Icc_subset_Icc_right ht.2))
      have h_comm := proj_i.intervalIntegral_comp_comm h_int_w'
      have h_es : e (∫ s in a..t, w s) = ∫ s in a..t, w' s := by
        rw [show (∫ s in a..t, w s) = e.symm (∫ s in a..t, w' s) from
          e.symm.toContinuousLinearMap.intervalIntegral_comp_comm h_int_w',
          e.apply_symm_apply]
      rw [h_es]; exact h_comm
    have h_x0_i : Tendsto (fun j ↦ (e (γn (φ j) a)) i) atTop (𝓝 ((e x₀) i)) :=
      ((EuclideanSpace.proj i).continuous.comp e.continuous).tendsto x₀ |>.comp hx₀_lim
    have hlim' : Tendsto (fun j ↦ (e (γn (φ j) t)) i - (e (γn (φ j) a)) i) atTop
        (𝓝 ((e (γ t)) i - (e x₀) i)) := by
      have := hlim.congr fun j ↦ h_eq_v j
      rwa [h_eq_w] at this
    have hadd := hlim'.add h_x0_i
    simp_rw [sub_add_cancel] at hadd
    exact hadd
  have hγ_unif : TendstoUniformlyOn (fun j ↦ γn (φ j)) γ atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / (3 * (L_val + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ :=
      (isCompact_Icc (a := a) (b := b)).finite_cover_balls hδ
    have h_ev_S : ∀ᶠ j in atTop, ∀ s ∈ S, dist (γn (φ j) s) (γ s) < ε / 3 :=
      (hS_fin.eventually_all).mpr fun s hs ↦
        (Metric.tendsto_atTop.mp (hγ_pt s (hS_sub hs)) (ε / 3) (by positivity)).elim
          fun N hN ↦ eventually_atTop.mpr ⟨N, fun j hj ↦ hN j hj⟩
    have hγ_lip : LipschitzOnWith L_val.toNNReal γ (Icc a b) :=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦
        le_of_tendsto ((hγ_pt s hs).dist (hγ_pt t ht))
          (Eventually.of_forall fun j ↦ (hγn_lip (φ j)).dist_le_mul s hs t ht)
    refine h_ev_S.mono fun j hj t ht ↦ ?_
    obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hS_cov ht)
    have hts_lt : dist t s < δ := mem_ball.mp hts
    have hd1 : dist (γn (φ j) t) (γn (φ j) s) < ε / 3 := by
      have := (hγn_lip (φ j)).dist_le_mul t ht s (hS_sub hs)
      rw [Real.coe_toNNReal _ (by positivity)] at this
      calc dist (γn (φ j) t) (γn (φ j) s) ≤ L_val * dist t s := this
        _ ≤ (L_val + 1) * dist t s := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L_val + 1) * δ := mul_lt_mul_of_pos_left hts_lt (by positivity)
        _ = ε / 3 := by dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < L_val + 1).ne']
    have hd2 : dist (γ s) (γ t) < ε / 3 := by
      have := hγ_lip.dist_le_mul s (hS_sub hs) t ht
      rw [Real.coe_toNNReal _ (by positivity), dist_comm s t] at this
      calc dist (γ s) (γ t) ≤ L_val * dist t s := this
        _ ≤ (L_val + 1) * dist t s := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L_val + 1) * δ := mul_lt_mul_of_pos_left hts_lt (by positivity)
        _ = ε / 3 := by dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < L_val + 1).ne']
    rw [dist_comm]
    have h_tri1 := dist_triangle (γn (φ j) t) (γn (φ j) s) (γ t)
    have h_tri2 := dist_triangle (γn (φ j) s) (γ s) (γ t)
    linarith [hj s hs]
  have hw_in_F : ∀ᵐ t ∂volume.restrict (Icc a b), w t ∈ F (γ t) := by
    have h_ae_p : ∀ p : StrongDual ℝ E, ∀ᵐ t ∂volume.restrict (Icc a b),
        p (w t) ≤ supportFun (F (γ t)) p := fun p ↦ by
      let p' : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := p.comp e.symm.toContinuousLinearMap
      let z' : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm p'
      have hz' : ∀ u, p' u = ⟪z', u⟫ := fun u ↦ by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
          LinearIsometryEquiv.apply_symm_apply]
      let fseq : ℕ → ℝ → ℝ := fun j t ↦ supportFun (Fn (φ j) (γn (φ j) t)) p
      let gsup : ℝ → ℝ := fun t ↦ limsup (fun j ↦ fseq j t) atTop
      have hf_bd : ∀ j, ∀ᵐ t ∂volume.restrict (Icc a b), |fseq j t| ≤ ‖p‖ * L_val := fun j ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact abs_supportFun_le_of_norm_le ((hFn (φ j)).nonempty (γn (φ j) t)) fun v hv ↦
          (hFn_bdd (φ j) _ _ hv).trans (by
            rw [add_comm 1 ‖γn (φ j) t‖]
            exact mul_le_mul_of_nonneg_left (hγn_bd (φ j) t ht) C.coe_nonneg)
      have hf_meas : ∀ j, AEStronglyMeasurable (fseq j) (volume.restrict (Icc a b)) := fun j ↦ by
        have h_usc : UpperSemicontinuous (fun x ↦ supportFun (Fn (φ j) x) p) := by
          rw [upperSemicontinuous_iff_isOpen_preimage]
          intro c
          rw [isOpen_iff_forall_mem_open]
          intro x hx
          let ε := (c - supportFun (Fn (φ j) x) p) / 2
          have hε : 0 < ε := div_pos (sub_pos.mpr hx) (by norm_num)
          let U : Set E := {v | p v < supportFun (Fn (φ j) x) p + ε}
          have hU_open : IsOpen U := isOpen_lt p.continuous continuous_const
          have hsub : Fn (φ j) x ⊆ U := fun v hv ↦ by
            have := le_supportFun ((hFn (φ j)).isCompact x).isBounded hv (p := p)
            change p v < supportFun (Fn (φ j) x) p + ε; linarith
          have hev := (upperHemicontinuous_iff.mp (hFn (φ j)).upperHemicontinuous x) U
            (hU_open.mem_nhdsSet.mpr hsub)
          obtain ⟨V, hV_sub, hxV⟩ := Metric.mem_nhds_iff.mp hev
          refine ⟨ball x V, fun y hy ↦ ?_, isOpen_ball, mem_ball_self hV_sub⟩
          have h_le : supportFun (Fn (φ j) y) p ≤ supportFun (Fn (φ j) x) p + ε :=
            csSup_le (((hFn (φ j)).nonempty y).image _) fun _ ⟨v, hv, heq⟩ ↦
              heq ▸ (subset_of_mem_nhdsSet (hxV hy) hv).le
          change supportFun (Fn (φ j) y) p < c
          have : c = supportFun (Fn (φ j) x) p + 2 * ε := by dsimp only [ε]; ring
          linarith
        have h_m_comp : AEMeasurable (fseq j) (volume.restrict (Icc a b)) := by
          let g_ext : ℝ → E := fun t ↦ γn (φ j) (max a (min b t))
          have hg_cont : Continuous g_ext :=
            (uIcc_of_le hab ▸ (hsol (φ j)).1.continuousOn).comp_continuous
              (continuous_const.max (continuous_const.min continuous_id)) fun t ↦
                ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
          have h_meas_ext : Measurable (fun t ↦ supportFun (Fn (φ j) (g_ext t)) p) :=
            (h_usc.comp hg_cont).measurable
          exact h_meas_ext.aemeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            simp [g_ext, fseq, min_eq_right ht.2, max_eq_right ht.1])
        exact h_m_comp.aestronglyMeasurable
      have hf_int : ∀ j, IntegrableOn (fseq j) (Icc a b) := fun j ↦
        Integrable.mono (continuousOn_const.integrableOn_Icc (f := fun _ ↦ ‖p‖ * L_val))
          (hf_meas j) (by
            filter_upwards [hf_bd j] with t ht
            rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)])
      have hgsup_meas : AEStronglyMeasurable gsup (volume.restrict (Icc a b)) :=
        (AEMeasurable.limsup fun j ↦ (hf_meas j).aemeasurable).aestronglyMeasurable
      have hgsup_bd : ∀ᵐ t ∂volume.restrict (Icc a b), |gsup t| ≤ ‖p‖ * L_val := by
        filter_upwards [ae_all_iff.mpr hf_bd] with t ht
        have hlo_b : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ fseq j t) :=
          ⟨-(‖p‖ * L_val), by simpa only [eventually_map] using
            Eventually.of_forall fun j ↦ (abs_le.mp (ht j)).1⟩
        have hhi_b : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ fseq j t) :=
          ⟨‖p‖ * L_val, by simpa only [eventually_map] using
            Eventually.of_forall fun j ↦ (abs_le.mp (ht j)).2⟩
        exact abs_le.mpr
          ⟨le_limsup_of_frequently_le (Frequently.of_forall fun j ↦ (abs_le.mp (ht j)).1) hhi_b,
           limsup_le_of_le hlo_b.isCoboundedUnder_le
             (Eventually.of_forall fun j ↦ (abs_le.mp (ht j)).2)⟩
      have hgsup_int : IntegrableOn gsup (Icc a b) :=
        Integrable.mono (continuousOn_const.integrableOn_Icc (f := fun _ ↦ ‖p‖ * L_val))
          hgsup_meas (by
            filter_upwards [hgsup_bd] with t ht
            rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)])
      have hpw_int : Integrable (fun t ↦ p (w t)) (volume.restrict (Icc a b)) :=
        p.integrable_comp hw_int
      have h_set_le : ∀ A : Set ℝ, MeasurableSet A →
          ∫ t in A, p (w t) ∂(volume.restrict (Icc a b)) ≤
          ∫ t in A, gsup t ∂(volume.restrict (Icc a b)) := fun A hA ↦ by
        let gA : ℝ → EuclideanSpace ℝ (Fin d) := A.indicator (fun _ ↦ z')
        have hlim := (hweak gA (aestronglyMeasurable_const.indicator hA)
          ⟨‖z'‖, Eventually.of_forall fun s ↦ by by_cases hs : s ∈ A <;> simp [gA, hs]⟩).comp
          hφ₂.tendsto_atTop
        have h_eq_A : ∀ (u : ℝ → EuclideanSpace ℝ (Fin d)),
            ∫ s in a..b, ⟪gA s, u s⟫ =
            ∫ s in A, p (e.symm (u s)) ∂(volume.restrict (Icc a b)) := fun u ↦ by
          rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← MeasureTheory.integral_indicator hA]
          congr 1; ext s; by_cases hs : s ∈ A
          · simp only [gA, indicator_of_mem hs]
            exact (hz' (u s)).symm
          · simp [gA, hs]
        have h_eq_j : ∀ j, ∫ s in A, p (e.symm (vseq (φ j) s)) ∂(volume.restrict (Icc a b)) =
            ∫ s in A, p (deriv (γn (φ j)) s) ∂(volume.restrict (Icc a b)) := fun j ↦ by
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          simp [vseq]
        have h_lhs : Tendsto (fun j ↦ ∫ s in A, p (deriv (γn (φ j)) s) ∂(volume.restrict (Icc a b)))
            atTop (𝓝 (∫ s in A, p (w s) ∂(volume.restrict (Icc a b)))) := by
          have hlim' : Tendsto (fun j ↦
              ∫ s in A, p (e.symm (vseq (φ j) s)) ∂(volume.restrict (Icc a b)))
              atTop (𝓝 (∫ s in A, p (w s) ∂(volume.restrict (Icc a b)))) := by
            simpa only [Function.comp_def, h_eq_A, φ, w] using hlim
          exact hlim'.congr fun j ↦ h_eq_j j
        have h_pw : ∀ j,
            ∫ s in A, p (deriv (γn (φ j)) s) ∂(volume.restrict (Icc a b)) ≤
            ∫ s in A, fseq j s ∂(volume.restrict (Icc a b)) := fun j ↦ by
          have h_d_int : Integrable (fun s ↦ p (deriv (γn (φ j)) s)) (volume.restrict (Icc a b)) :=
            Integrable.mono (continuousOn_const.integrableOn_Icc (f := fun _ ↦ ‖p‖ * L_val))
              (p.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_deriv (γn (φ j)) _)) (by
                filter_upwards [(hsol (φ j)).2, ae_restrict_mem measurableSet_Icc]
                  with s ⟨v, hd, hv⟩ hs
                rw [hd.deriv, Real.norm_of_nonneg (mul_nonneg (norm_nonneg p) (by positivity))]
                exact (p.le_opNorm v).trans (mul_le_mul_of_nonneg_left
                  ((hFn_bdd (φ j) _ _ hv).trans (by
                    rw [add_comm 1 ‖γn (φ j) s‖]
                    exact mul_le_mul_of_nonneg_left (hγn_bd (φ j) s hs) C.coe_nonneg))
                  (norm_nonneg p)))
          have h_ae_ab : ∀ᵐ s ∂volume.restrict (Icc a b), p (deriv (γn (φ j)) s) ≤ fseq j s := by
            filter_upwards [(hsol (φ j)).2] with s ⟨v, hd, hv⟩
            rw [hd.deriv]
            exact le_supportFun ((hFn (φ j)).isCompact _).isBounded hv
          have hleA : (volume.restrict (Icc a b)).restrict A ≤ volume.restrict (Icc a b) :=
            Measure.restrict_le_self
          exact integral_mono_ae (Integrable.mono_measure h_d_int hleA)
            (Integrable.mono_measure (hf_int j) hleA) (ae_mono hleA h_ae_ab)
        have h_fatou : limsup (fun j ↦ ∫ s in A, fseq j s ∂(volume.restrict (Icc a b))) atTop ≤
            ∫ s in A, gsup s ∂(volume.restrict (Icc a b)) := by
          have hleA : (volume.restrict (Icc a b)).restrict A ≤ volume.restrict (Icc a b) :=
            Measure.restrict_le_self
          exact limsup_integral_le_integral_limsup
            (Integrable.mono_measure
              (continuousOn_const.integrableOn_Icc (f := fun _ ↦ ‖p‖ * L_val)) hleA)
            (fun j ↦ Integrable.mono_measure (hf_int j) hleA)
            (fun j ↦ ae_mono hleA (hf_bd j))
        have h_lim_le : ∫ s in A, p (w s) ∂(volume.restrict (Icc a b)) ≤
            limsup (fun j ↦ ∫ s in A, fseq j s ∂(volume.restrict (Icc a b))) atTop := by
          have hleA : (volume.restrict (Icc a b)).restrict A ≤ volume.restrict (Icc a b) :=
            Measure.restrict_le_self
          have h_hi_f : IsBoundedUnder (· ≤ ·) atTop
              (fun j ↦ ∫ s in A, fseq j s ∂(volume.restrict (Icc a b))) := by
            refine ⟨∫ s in A, ‖p‖ * L_val ∂(volume.restrict (Icc a b)), ?_⟩
            simp only [eventually_map]
            exact Eventually.of_forall fun j ↦ integral_mono_ae
              (Integrable.mono_measure (hf_int j) hleA)
              (Integrable.mono_measure
                (continuousOn_const.integrableOn_Icc (f := fun _ ↦ ‖p‖ * L_val)) hleA)
              (ae_mono hleA ((hf_bd j).mono fun _ ht ↦ (abs_le.mp ht).2))
          rw [← h_lhs.limsup_eq]
          exact limsup_le_limsup (Eventually.of_forall h_pw) h_lhs.isCoboundedUnder_le h_hi_f
        exact h_lim_le.trans h_fatou
      have h_ae_sub : ∀ᵐ t ∂volume.restrict (Icc a b), p (w t) ≤ gsup t := by
        let μ₀ := volume.restrict (Icc a b)
        have h_diff_int : Integrable (fun t ↦ p (w t) - gsup t) μ₀ := hpw_int.sub hgsup_int
        by_contra hnot
        have hpos_set : μ₀ {t | gsup t < p (w t)} ≠ 0 := fun h0 ↦ hnot (by
          exact ae_iff.mpr (by simpa only [not_le] using h0))
        let S_pos : Set ℝ := {t | 0 < p (w t) - gsup t}
        have h_null_m : NullMeasurableSet S_pos μ₀ :=
          h_diff_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi
        obtain ⟨B, hB_sub, hB_meas, hB_ae⟩ := h_null_m.exists_measurable_subset_ae_eq
        have hB_pos : 0 < μ₀ B := by
          rw [measure_congr hB_ae]
          exact pos_iff_ne_zero.mpr (by
            rwa [show S_pos = {t | gsup t < p (w t)} by ext t; simp [S_pos, sub_pos]])
        have hB_ae_pos : ∀ᵐ t ∂μ₀.restrict B, 0 < p (w t) - gsup t := by
          filter_upwards [ae_restrict_mem hB_meas] with t ht; exact hB_sub ht
        have h_int_pos : 0 < ∫ t in B, (p (w t) - gsup t) ∂μ₀ := by
          rw [integral_pos_iff_support_of_nonneg_ae (hB_ae_pos.mono fun _ ht ↦ ht.le)
            (h_diff_int.mono_measure Measure.restrict_le_self)]
          have h_sup_eq : (μ₀.restrict B) (Function.support fun t ↦ p (w t) - gsup t) =
              (μ₀.restrict B) univ := by
            refine measure_congr ?_
            filter_upwards [hB_ae_pos] with t ht; simp [ht.ne']
          rw [h_sup_eq, Measure.restrict_apply_univ]; exact hB_pos
        have h_int_le : ∫ t in B, (p (w t) - gsup t) ∂μ₀ ≤ 0 := by
          have hleB : μ₀.restrict B ≤ μ₀ := Measure.restrict_le_self
          rw [integral_sub (Integrable.mono_measure hpw_int hleB)
            (Integrable.mono_measure hgsup_int hleB)]
          linarith [h_set_le B hB_meas]
        linarith
      filter_upwards [h_ae_sub, ae_restrict_mem measurableSet_Icc] with t hle ht
      exact hle.trans (hFn_lim (γ t) φ (fun j ↦ γn (φ j) t) p hφ (hγ_pt t ht))
    obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (StrongDual ℝ E)
    filter_upwards [(ae_ball_iff hD₀_cnt).mpr fun p _ ↦ h_ae_p p] with t ht
    exact mem_of_forall_dense_le_supportFun (hF.nonempty (γ t)) (hF.isClosed (γ t))
      (hF.convex (γ t)) (hF.isCompact (γ t)).isBounded hD₀_dense ht
  have hγ_der : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
    have h_ae_d := ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := γ) hab hw_int).mpr fun t _ ↦ by
        dsimp only [γ]; rw [intervalIntegral.integral_same, add_zero]).2
    filter_upwards [h_ae_d, hw_in_F] with t hd hv
    exact ⟨w t, hd, hv⟩
  exact ⟨γ, φ, hφ, by simpa [γ] using hx₀K, ⟨hγ_ac, hγ_der⟩, hγ_unif⟩

/-- **Compactness and nonemptiness of the Marchaud solution funnel in `C([a, b], E)`**
([aubin1984]). -/
@[main_result, cite aubin1984
  "Chapter 2, Section 2.1, Compactness of the Marchaud solution funnel"]
theorem marchaud_solution_funnel_isCompact {a b : ℝ} (hab : a ≤ b)
    {F : E → Set E} (hF : IsMarchaudMap F) {K₀ : Set E} (hK₀ : IsCompact K₀)
    (hK₀_ne : K₀.Nonempty) :
    let S : Set C(Icc a b, E) :=
      {γ | γ ⟨a, left_mem_Icc.mpr hab⟩ ∈ K₀ ∧
        ∃ g : ℝ → E, (∀ t : Icc a b, g t.1 = γ t) ∧ IsInclusionSolutionOn a b F g}
    S.Nonempty ∧ IsCompact S := by
  intro S
  refine ⟨?_, isCompact_iff_isSeqCompact.mpr ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hK₀_ne
    obtain ⟨g, hga, h_ac, _, _, h_der⟩ := hF.exists_global_solution a x₀
    refine ⟨⟨fun t ↦ g t.1, (uIcc_of_le hab ▸ (h_ac b hab).continuousOn).comp_continuous
      continuous_subtype_val (fun t ↦ t.2)⟩, by change g a ∈ K₀; rwa [hga],
      g, fun _ ↦ rfl, h_ac b hab, ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h_der⟩
  · intro γs hγs
    choose g hg_eq hg_sol using fun n ↦ (hγs n).2
    have hinit : ∀ n, g n a ∈ K₀ := fun n ↦ by
      rw [hg_eq n ⟨a, left_mem_Icc.mpr hab⟩]; exact (hγs n).1
    obtain ⟨C, hC⟩ := hF.linearGrowth
    obtain ⟨g₀, φ, hφ, hg₀a, hg₀_sol, hunif⟩ := marchaud_parameter_stability hab hF
      (Fn := fun _ ↦ F) (hFn := fun _ ↦ hF) (C := C) (fun _ x v hv ↦ hC x v hv)
      (fun x _ u p _ hu ↦ limsup_supportFun_le_of_upperHemicontinuous hF.upperHemicontinuous
        hF.isCompact hF.nonempty hu p (by
          obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto u hu).subset_closedBall 0
          refine ⟨-(‖p‖ * ((C : ℝ) * (1 + max R 0))), Eventually.of_forall fun j ↦ ?_⟩
          have huj : ‖u j‖ ≤ max R 0 := by
            have := mem_closedBall.mp (hR (mem_range_self j)); rw [dist_zero_right] at this
            exact this.trans (le_max_left _ _)
          exact (abs_le.mp (abs_supportFun_le_of_norm_le (hF.nonempty (u j)) fun v hv ↦
            (hC (u j) v hv).trans (mul_le_mul_of_nonneg_left
              (by linarith [huj]) C.coe_nonneg))).1))
      hK₀ hinit hg_sol
    let γ₀ : C(Icc a b, E) :=
      ⟨fun t ↦ g₀ t.1, (uIcc_of_le hab ▸ hg₀_sol.1.continuousOn).comp_continuous
        continuous_subtype_val (fun t ↦ t.2)⟩
    refine ⟨γ₀, ⟨hg₀a, g₀, fun _ ↦ rfl, hg₀_sol⟩, φ, hφ, ?_⟩
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    rw [Metric.tendstoUniformly_iff]
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    intro ε hε
    exact (hunif ε hε).mono fun j hj t ↦ by
      change dist (γ₀ t) (γs (φ j) t) < ε
      rw [← hg_eq (φ j) t]
      exact hj t.1 t.2

end FunnelAndStability

end ODE
