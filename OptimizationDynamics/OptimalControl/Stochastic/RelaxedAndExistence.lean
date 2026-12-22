/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import OptimizationDynamics.Foundations.Analysis.Convex.Compact
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannPurification
import OptimizationDynamics.Foundations.MeasureTheory.Measure.AtomlessRegular
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Castaing
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Products
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Integral

/-! # Existence of optimal stochastic controls and relaxed controls (`16.06`, `16.07`)

This module formalizes:
- **`16.06` Stochastic control existence:**
  1. Constructive existence, uniqueness, and stochastic variational optimality conditions for
     linear-quadratic stochastic optimal control over closed convex predictable `L²` control sets
     (in particular predictable box-constrained controls `u(t, ω) ∈ [α, β]`), via Hilbert
     projection on the `L²` product trajectory-control space.
  2. Existence of Borel-measurable optimal Markovian feedback selectors on state-dependent
     nonempty compact action sets via measurable Berge optimization.
- **`16.07` Relaxed stochastic controls:**
  1. Predictable Markov-kernel relaxed controls `κ(t, ω, du)` supported on an action set `U_set`
     with square-integrable envelope, together with the canonical Dirac embedding of ordinary
     predictable controls preserving drift, diffusion variance, and cost functionals.
  2. Convexified drift containment and Aumann–Richter purification on `[0, T]`, showing that every
     time-measurable relaxed drift integral over a closed bounded control set is realized exactly
     by an ordinary measurable strict control without relaxation error.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal InnerProductSpace Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_singleton)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)

/-! ### Auxiliary Hilbert-space and measure-theoretic facts -/

/-- `timeMeasureT T` is finite on `[0, T]` and therefore intrinsically atomless. -/
theorem timeMeasureT_isAtomless (T : ℝ≥0) : IsAtomless (timeMeasureT T) := by
  have hfin : IsFiniteMeasure (timeMeasureT T) := inferInstance
  have hnull : NullSingletonClass (timeMeasureT T) := by
    refine ⟨fun a ↦ ?_⟩
    rw [timeMeasureT, Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null inter_subset_left (timeMeasure_singleton a)
  exact isAtomless_of_nullSingletonClass

section BoxConstraints

/-- Predictable `L²` controls taking values a.e. in a closed box `[α, β]`. -/
def boxControlSet (T : ℝ≥0) (α β : ℝ) : Set (PredictableL2 wienerMeasure wienerFiltration T) :=
  {u | ∀ᵐ z ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration), u z ∈ Icc α β}

theorem nonempty_boxControlSet (T : ℝ≥0) {α β : ℝ} (hαβ : α ≤ β) :
    (boxControlSet T α β).Nonempty := by
  let ν := trimMeasureT (μ := wienerMeasure) T wienerFiltration
  refine ⟨Lp.const 2 ν α, ?_⟩
  filter_upwards [Lp.coeFn_const (p := 2) (μ := ν) (c := α)] with z hz
  rw [hz]
  exact left_mem_Icc.mpr hαβ

theorem convex_boxControlSet (T : ℝ≥0) (α β : ℝ) : Convex ℝ (boxControlSet T α β) := by
  let ν := trimMeasureT (μ := wienerMeasure) T wienerFiltration
  intro u hu v hv a b ha hb hab
  change ∀ᵐ z ∂ν, (a • u + b • v) z ∈ Icc α β
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
    with z huz hvz hadd hsa hsb
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (convex_Icc α β) huz hvz ha hb hab

theorem isClosed_boxControlSet (T : ℝ≥0) (α β : ℝ) : IsClosed (boxControlSet T α β) := by
  let ν := trimMeasureT (μ := wienerMeasure) T wienerFiltration
  refine IsSeqClosed.isClosed fun seq u hmem hlim ↦ ?_
  obtain ⟨ns, -, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem_ns : ∀ᵐ z ∂ν, ∀ k, seq (ns k) z ∈ Icc α β :=
    ae_all_iff.mpr fun k ↦ hmem (ns k)
  filter_upwards [hns_ae, hmem_ns] with z hz_tend hz_mem
  exact isClosed_Icc.mem_of_tendsto hz_tend (Eventually.of_forall hz_mem)

end BoxConstraints

/-! ### 16.06 Linear-quadratic stochastic control existence via Hilbert projection -/

section LinearQuadraticExistence

/-- Product Hilbert space `(PredictableL2 × L²(Ω)) × PredictableL2` used to represent the
weighted running state, terminal state, and control regularization terms of an LQ problem. -/
abbrev LQProductSpace (T : ℝ≥0) :=
  WithLp 2 (WithLp 2 (PredictableL2 wienerMeasure wienerFiltration T × Lp ℝ 2 wienerMeasure) ×
    PredictableL2 wienerMeasure wienerFiltration T)

/-- Embed a control `u` into `LQProductSpace T` as `(√w₁ • (S u), √w₂ • (S_T u), √r • u)`. -/
def lqLinearFeature (T : ℝ≥0) (a c p q : ℝ) (w₁ w₂ r : ℝ) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] LQProductSpace T :=
  let S := linearControlledStateCLM T a c p q
  let S_T := linearControlledTerminalCLM T a c p q
  let stateTerm := (Real.sqrt w₁ • S).prod (Real.sqrt w₂ • S_T)
  let pairMap : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      WithLp 2 (PredictableL2 wienerMeasure wienerFiltration T × Lp ℝ 2 wienerMeasure) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp stateTerm
  let fullTerm := pairMap.prod (Real.sqrt r • ContinuousLinearMap.id ℝ _)
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp fullTerm

private theorem lqLinearFeature_apply (T : ℝ≥0) (a c p q w₁ w₂ r : ℝ)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    lqLinearFeature T a c p q w₁ w₂ r u =
      WithLp.toLp 2 (WithLp.toLp 2 (Real.sqrt w₁ • linearControlledStateCLM T a c p q u,
        Real.sqrt w₂ • linearControlledTerminalCLM T a c p q u), Real.sqrt r • u) := rfl

private theorem lqProduct_inner {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    (x₁ y₁ : E₁) (x₂ y₂ : E₂) (x₃ y₃ : E₃) :
    ⟪WithLp.toLp 2 (WithLp.toLp 2 (x₁, x₂), x₃),
        WithLp.toLp 2 (WithLp.toLp 2 (y₁, y₂), y₃)⟫_ℝ =
      ⟪x₁, y₁⟫_ℝ + ⟪x₂, y₂⟫_ℝ + ⟪x₃, y₃⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]

private theorem lqProduct_sub (E₁ E₂ E₃ : Type*)
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    (x₁ y₁ : E₁) (x₂ y₂ : E₂) (x₃ y₃ : E₃) :
    WithLp.toLp 2 (WithLp.toLp 2 (x₁, x₂), x₃) -
        WithLp.toLp 2 (WithLp.toLp 2 (y₁, y₂), y₃) =
      WithLp.toLp 2 (WithLp.toLp 2 (x₁ - y₁, x₂ - y₂), x₃ - y₃) := rfl

private theorem lqLinearFeature_norm_sq (T : ℝ≥0) (a c p q : ℝ) {w₁ w₂ r : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hr : 0 ≤ r)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖lqLinearFeature T a c p q w₁ w₂ r u‖ ^ 2 =
      w₁ * ‖linearControlledStateCLM T a c p q u‖ ^ 2 +
      w₂ * ‖linearControlledTerminalCLM T a c p q u‖ ^ 2 +
      r * ‖u‖ ^ 2 := by
  rw [lqLinearFeature_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw₁, Real.sq_sqrt hw₂,
    Real.sq_sqrt hr, add_assoc]

private theorem lqLinearFeature_sub_target_norm_sq (T : ℝ≥0) (a c p q : ℝ) {w₁ w₂ r : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hr : 0 ≤ r)
    (targetState : PredictableL2 wienerMeasure wienerFiltration T)
    (targetTerm : Lp ℝ 2 wienerMeasure)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖lqLinearFeature T a c p q w₁ w₂ r u -
        WithLp.toLp 2 (WithLp.toLp 2 (Real.sqrt w₁ • targetState, Real.sqrt w₂ • targetTerm),
          (0 : PredictableL2 wienerMeasure wienerFiltration T))‖ ^ 2 =
      w₁ * ‖linearControlledStateCLM T a c p q u - targetState‖ ^ 2 +
      w₂ * ‖linearControlledTerminalCLM T a c p q u - targetTerm‖ ^ 2 +
      r * ‖u‖ ^ 2 := by
  rw [lqLinearFeature_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_zero,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hw₁, Real.sq_sqrt hw₂, Real.sq_sqrt hr, add_assoc]

/-- Objective functional for constrained linear-quadratic stochastic optimal control:
`J(u) = w₁ ‖S u - x_ref‖² + w₂ ‖S_T u - g_ref‖² + r ‖u‖²`. -/
def lqStochasticCost (T : ℝ≥0) (a c p q w₁ w₂ r : ℝ)
    (targetState : PredictableL2 wienerMeasure wienerFiltration T)
    (targetTerm : Lp ℝ 2 wienerMeasure)
    (u : PredictableL2 wienerMeasure wienerFiltration T) : ℝ :=
  w₁ * ‖linearControlledStateCLM T a c p q u - targetState‖ ^ 2 +
  w₂ * ‖linearControlledTerminalCLM T a c p q u - targetTerm‖ ^ 2 +
  r * ‖u‖ ^ 2

private theorem lqLinearFeature_image_closed_convex (T : ℝ≥0) (a c p q : ℝ) {w₁ w₂ r : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hr : 0 < r)
    {K : Set (PredictableL2 wienerMeasure wienerFiltration T)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsClosed ((lqLinearFeature T a c p q w₁ w₂ r) '' K) ∧
      Convex ℝ ((lqLinearFeature T a c p q w₁ w₂ r) '' K) := by
  let Φ := lqLinearFeature T a c p q w₁ w₂ r
  refine ⟨?_, hK_conv.linear_image Φ.toLinearMap⟩
  refine IsSeqClosed.isClosed fun seq y hmem hlim ↦ ?_
  choose useq huseq_mem huseq_eq using hmem
  have hcauchy_y : CauchySeq seq := hlim.cauchySeq
  have hcauchy_u : CauchySeq useq := by
    rw [Metric.cauchySeq_iff] at hcauchy_y ⊢
    intro ε hε
    have hδ : 0 < Real.sqrt r * ε := mul_pos (Real.sqrt_pos.mpr hr) hε
    obtain ⟨N, hN⟩ := hcauchy_y (Real.sqrt r * ε) hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff := hN m hm n hn
    rw [← huseq_eq m, ← huseq_eq n, dist_eq_norm, ← map_sub Φ] at hdiff
    have hnorm_sq := lqLinearFeature_norm_sq T a c p q hw₁ hw₂ hr.le (useq m - useq n)
    have hle_sq : r * ‖useq m - useq n‖ ^ 2 ≤ ‖Φ (useq m - useq n)‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg ‖linearControlledStateCLM T a c p q (useq m - useq n)‖,
        sq_nonneg ‖linearControlledTerminalCLM T a c p q (useq m - useq n)‖]
    have hle_sqrt := Real.sqrt_le_sqrt hle_sq
    rw [Real.sqrt_mul hr.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle_sqrt
    have hdist_lt : Real.sqrt r * dist (useq m) (useq n) < Real.sqrt r * ε := by
      rw [dist_eq_norm]
      exact hle_sqrt.trans_lt hdiff
    exact lt_of_mul_lt_mul_left hdist_lt (Real.sqrt_nonneg _)
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  have huK : u ∈ K := hK_closed.mem_of_tendsto hu_tend (Eventually.of_forall huseq_mem)
  have hΦu : Tendsto (fun n ↦ Φ (useq n)) atTop (𝓝 (Φ u)) :=
    Φ.continuous.continuousAt.tendsto.comp hu_tend
  have hseq_eq : (fun n ↦ Φ (useq n)) = seq := funext huseq_eq
  rw [hseq_eq] at hΦu
  exact ⟨u, huK, tendsto_nhds_unique hΦu hlim⟩

/-- **16.06 Existence, uniqueness, and variational characterization for constrained LQ stochastic
optimal control.** Given any nonempty closed convex constraint set `K` of predictable `L²`
controls, strictly positive control penalty `r > 0`, and nonnegative state weights `w₁, w₂ ≥ 0`,
there exists a unique global minimizer `u* ∈ K` of `lqStochasticCost`, characterized by the
first-order stochastic variational inequality. This specializes Chapter 6, Theorem 2.1 of
[yongzhou1999] to finite-horizon linear Wiener SDEs. -/
@[main_result, cite yongzhou1999 "Chapter 6, Theorem 2.1" (relation := specializes)]
theorem existsUnique_optimal_constrained_lq_control (T : ℝ≥0) (a c p q : ℝ) {w₁ w₂ r : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hr : 0 < r)
    (targetState : PredictableL2 wienerMeasure wienerFiltration T)
    (targetTerm : Lp ℝ 2 wienerMeasure)
    {K : Set (PredictableL2 wienerMeasure wienerFiltration T)}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    ∃! uStar : PredictableL2 wienerMeasure wienerFiltration T,
      uStar ∈ K ∧
      (∀ v ∈ K,
        lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm uStar ≤
          lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm v) ∧
      (∀ v ∈ K,
        0 ≤ w₁ * ⟪linearControlledStateCLM T a c p q uStar - targetState,
              linearControlledStateCLM T a c p q (v - uStar)⟫_ℝ +
            w₂ * ⟪linearControlledTerminalCLM T a c p q uStar - targetTerm,
              linearControlledTerminalCLM T a c p q (v - uStar)⟫_ℝ +
            r * ⟪uStar, v - uStar⟫_ℝ) := by
  let Φ := lqLinearFeature T a c p q w₁ w₂ r
  let target : LQProductSpace T :=
    WithLp.toLp 2 (WithLp.toLp 2 (Real.sqrt w₁ • targetState, Real.sqrt w₂ • targetTerm),
      (0 : PredictableL2 wienerMeasure wienerFiltration T))
  obtain ⟨himg_closed, himg_conv⟩ :=
    lqLinearFeature_image_closed_convex T a c p q hw₁ hw₂ hr hK_closed hK_conv
  have himg_ne : (Φ '' K).Nonempty := hK_ne.image Φ
  obtain ⟨y, hy_mem, hy_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex himg_ne himg_closed.isComplete himg_conv target
  obtain ⟨uStar, huStar_mem, rfl⟩ := hy_mem
  have hnorm_inner : ∀ w ∈ Φ '' K, ⟪target - Φ uStar, w - Φ uStar⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero himg_conv ⟨uStar, huStar_mem, rfl⟩).mp hy_min
  have hopt : ∀ v ∈ K,
      lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm uStar ≤
        lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm v := by
    intro v hv
    have hv_img : Φ v ∈ Φ '' K := ⟨v, hv, rfl⟩
    have hle : ‖target - Φ uStar‖ ≤ ‖target - Φ v‖ := by
      rw [hy_min]
      have hbdd : BddBelow (Set.range fun w : ↥(Φ '' K) ↦ ‖target - (w : LQProductSpace T)‖) :=
        ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩
      exact ciInf_le hbdd ⟨Φ v, hv_img⟩
    have hsq : ‖Φ uStar - target‖ ^ 2 ≤ ‖Φ v - target‖ ^ 2 := by
      rw [norm_sub_rev (Φ uStar) target, norm_sub_rev (Φ v) target]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    unfold lqStochasticCost
    rw [← lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm uStar,
      ← lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm v]
    exact hsq
  have hvi : ∀ v ∈ K,
      0 ≤ w₁ * ⟪linearControlledStateCLM T a c p q uStar - targetState,
            linearControlledStateCLM T a c p q (v - uStar)⟫_ℝ +
          w₂ * ⟪linearControlledTerminalCLM T a c p q uStar - targetTerm,
            linearControlledTerminalCLM T a c p q (v - uStar)⟫_ℝ +
          r * ⟪uStar, v - uStar⟫_ℝ := by
    intro v hv
    have hin := hnorm_inner (Φ v) ⟨v, hv, rfl⟩
    have hneg : 0 ≤ ⟪Φ uStar - target, Φ (v - uStar)⟫_ℝ := by
      rw [← neg_sub (Φ uStar) target, inner_neg_left] at hin
      rw [map_sub Φ v uStar]
      linarith
    have hid : ⟪Φ uStar - target, Φ (v - uStar)⟫_ℝ =
        w₁ * ⟪linearControlledStateCLM T a c p q uStar - targetState,
          linearControlledStateCLM T a c p q (v - uStar)⟫_ℝ +
        w₂ * ⟪linearControlledTerminalCLM T a c p q uStar - targetTerm,
          linearControlledTerminalCLM T a c p q (v - uStar)⟫_ℝ +
        r * ⟪uStar, v - uStar⟫_ℝ := by
      change ⟪lqLinearFeature T a c p q w₁ w₂ r uStar - target,
        lqLinearFeature T a c p q w₁ w₂ r (v - uStar)⟫_ℝ = _
      rw [lqLinearFeature_apply, lqLinearFeature_apply]
      dsimp only [target]
      rw [lqProduct_sub, lqProduct_inner]
      simp only [sub_zero, ← smul_sub, inner_smul_left, inner_smul_right, conj_trivial,
        ← mul_assoc, Real.mul_self_sqrt hw₁, Real.mul_self_sqrt hw₂, Real.mul_self_sqrt hr.le]
    linarith
  refine ⟨uStar, ⟨huStar_mem, hopt, hvi⟩, fun u' ⟨hu'K, hu'_opt, _⟩ ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • u' ∈ K :=
    hK_conv huStar_mem hu'K (by norm_num) (by norm_num) (by norm_num)
  have h_par : ‖Φ (uStar - u')‖ ^ 2 =
      2 * ‖Φ uStar - target‖ ^ 2 + 2 * ‖Φ u' - target‖ ^ 2 -
        4 * ‖Φ ((1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • u') - target‖ ^ 2 := by
    have h1 : (Φ uStar - target) + (Φ u' - target) =
        (2 : ℝ) • (Φ ((1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • u') - target) := by
      rw [map_add, map_smul, map_smul]
      module
    have h2 : (Φ uStar - target) - (Φ u' - target) = Φ (uStar - u') := by
      rw [map_sub]
      module
    have hpl := parallelogram_law_with_norm ℝ (Φ uStar - target) (Φ u' - target)
    rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow] at hpl
    linarith
  have hopt_mid := hopt _ hmid
  have hu'_eq : lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm u' =
      lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm uStar :=
    le_antisymm (hu'_opt uStar huStar_mem) (hopt u' hu'K)
  have h4le : 4 * ‖Φ ((1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • u') - target‖ ^ 2 ≥
      4 * ‖Φ uStar - target‖ ^ 2 := by
    rw [lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm,
      lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm]
    exact mul_le_mul_of_nonneg_left hopt_mid (by norm_num)
  have h2eq : ‖Φ u' - target‖ ^ 2 = ‖Φ uStar - target‖ ^ 2 := by
    rw [lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm,
      lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm]
    exact hu'_eq
  have hΦ_zero : ‖Φ (uStar - u')‖ ^ 2 ≤ 0 := by linarith
  have hnorm_u : r * ‖uStar - u'‖ ^ 2 ≤ ‖Φ (uStar - u')‖ ^ 2 := by
    rw [lqLinearFeature_norm_sq T a c p q hw₁ hw₂ hr.le (uStar - u')]
    nlinarith [sq_nonneg ‖linearControlledStateCLM T a c p q (uStar - u')‖,
      sq_nonneg ‖linearControlledTerminalCLM T a c p q (uStar - u')‖]
  have hsq0 : ‖uStar - u'‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hnorm_u.trans hΦ_zero) hr
  have hzero : ‖uStar - u'‖ = 0 := by
    nlinarith [norm_nonneg (uStar - u')]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Corollary: Constrained LQ stochastic optimal control on predictable box controls
`u(t, ω) ∈ [α, β]` admits a unique global minimizer whenever `α ≤ β` and `r > 0`. -/
theorem existsUnique_optimal_box_lq_control (T : ℝ≥0) (a c p q : ℝ) {w₁ w₂ r α β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hr : 0 < r) (hαβ : α ≤ β)
    (targetState : PredictableL2 wienerMeasure wienerFiltration T)
    (targetTerm : Lp ℝ 2 wienerMeasure) :
    ∃! uStar : PredictableL2 wienerMeasure wienerFiltration T,
      uStar ∈ boxControlSet T α β ∧
      ∀ v ∈ boxControlSet T α β,
        lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm uStar ≤
          lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm v := by
  obtain ⟨uStar, ⟨huK, hopt, hvi⟩, huniq⟩ :=
    existsUnique_optimal_constrained_lq_control T a c p q hw₁ hw₂ hr targetState targetTerm
      (nonempty_boxControlSet T hαβ) (isClosed_boxControlSet T α β) (convex_boxControlSet T α β)
  refine ⟨uStar, ⟨huK, hopt⟩, fun v ⟨hvK, hvopt⟩ ↦ huniq v ⟨hvK, hvopt, fun w hw ↦ ?_⟩⟩
  have h_eq : v = uStar := by
    by_contra hne
    have hpos : 0 < r * ‖uStar - v‖ ^ 2 := by
      have hn : 0 < ‖uStar - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      positivity
    let m := (1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • v
    have hm : m ∈ boxControlSet T α β :=
      (convex_boxControlSet T α β) huK hvK (by norm_num) (by norm_num) (by norm_num)
    let Φ := lqLinearFeature T a c p q w₁ w₂ r
    let target : LQProductSpace T :=
      WithLp.toLp 2 (WithLp.toLp 2 (Real.sqrt w₁ • targetState, Real.sqrt w₂ • targetTerm),
        (0 : PredictableL2 wienerMeasure wienerFiltration T))
    have hpl := parallelogram_law_with_norm ℝ (Φ uStar - target) (Φ v - target)
    have h1 : (Φ uStar - target) + (Φ v - target) = (2 : ℝ) • (Φ m - target) := by
      dsimp only [m]
      rw [map_add, map_smul, map_smul]
      module
    have h2 : (Φ uStar - target) - (Φ v - target) = Φ (uStar - v) := by
      rw [map_sub]
      module
    rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow] at hpl
    have h_cost_u : ‖Φ uStar - target‖ ^ 2 =
        lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm uStar :=
      lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm uStar
    have h_cost_v : ‖Φ v - target‖ ^ 2 =
        lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm v :=
      lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm v
    have h_cost_m : ‖Φ m - target‖ ^ 2 =
        lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm m :=
      lqLinearFeature_sub_target_norm_sq T a c p q hw₁ hw₂ hr.le targetState targetTerm m
    have h_diff_ge : r * ‖uStar - v‖ ^ 2 ≤ ‖Φ (uStar - v)‖ ^ 2 := by
      rw [lqLinearFeature_norm_sq T a c p q hw₁ hw₂ hr.le (uStar - v)]
      nlinarith [sq_nonneg ‖linearControlledStateCLM T a c p q (uStar - v)‖,
        sq_nonneg ‖linearControlledTerminalCLM T a c p q (uStar - v)‖]
    have hm_ge := hopt m hm
    have hv_eq : lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm v =
        lqStochasticCost T a c p q w₁ w₂ r targetState targetTerm uStar :=
      le_antisymm (hvopt uStar huK) (hopt v hvK)
    linarith
  subst h_eq
  exact hvi w hw

end LinearQuadraticExistence

/-! ### 16.06 Measurable Bellman feedback selection -/

/-- **16.06 Existence of Borel-measurable optimal Bellman feedback policies.**
Given a state-dependent nonempty compact Effros-measurable action correspondence `U : ℝ → Set ℝ`
and a Hamiltonian/objective `H : ℝ → ℝ → ℝ` measurable in the state `x` and continuous in the
control `a`, there exists a Borel-measurable feedback selector `π : ℝ → ℝ` satisfying
`π(x) ∈ U(x)` and minimizing `a ↦ H(x, a)` over `U(x)` at every state `x`. This differs from
Chapter 4 of [yongzhou1999] by deriving the selector via measurable Berge optimization on
Effros-measurable compact correspondences. -/
@[main_result, cite yongzhou1999 "Chapter 4, Bellman measurable selection" (relation := adapted)]
theorem exists_measurable_bellman_feedback {U : ℝ → Set ℝ}
    (hc : ∀ x, IsCompact (U x)) (hne : ∀ x, (U x).Nonempty)
    (hU : Correspondence.IsEffrosMeasurable U)
    {H : ℝ → ℝ → ℝ} (hmeas : ∀ a, Measurable (fun x ↦ H x a))
    (hcont : ∀ x, Continuous (H x)) :
    ∃ π : ℝ → ℝ, Measurable π ∧ ∀ x, π x ∈ U x ∧ ∀ a ∈ U x, H x (π x) ≤ H x a := by
  obtain ⟨π, hπm, hπmin⟩ :=
    ParametricOptimization.exists_measurable_minimizer hc hne hU hmeas hcont
  refine ⟨π, hπm, fun x ↦ ?_⟩
  have hmem := hπmin x
  change π x ∈ U x ∧ H x (π x) =
    ParametricOptimization.minimumValue U (Function.uncurry H) x at hmem
  refine ⟨hmem.1, fun a ha ↦ ?_⟩
  have hle : ParametricOptimization.minimumValue U (Function.uncurry H) x ≤ H x a :=
    csInf_le ((hc x).image (hcont x)).bddBelow ⟨a, ha, rfl⟩
  exact hmem.2.symm ▸ hle

/-! ### 16.07 Relaxed stochastic controls, Dirac embedding, and purification -/

section RelaxedControls

/-- A relaxed stochastic control on `[0, T]` (`16.07`) is a predictable Markov kernel
`(t, ω) ↦ κ(t, ω, ·)` into probability measures supported on `U_set`, dominated by a
square-integrable predictable envelope `envelope`. -/
structure RelaxedControl (T : ℝ≥0) (U_set : Set ℝ) where
  /-- Predictable transition kernel into action distributions. -/
  kernel : @Kernel (ℝ≥0 × C(ℝ≥0, ℝ)) ℝ wienerFiltration.predictable inferInstance
  markov : IsMarkovKernel kernel
  supported_on : ∀ t ω, ∀ᵐ a ∂(kernel (t, ω)), a ∈ U_set
  /-- Square-integrable predictable envelope dominating the support. -/
  envelope : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ
  envelope_memLp : MemLp envelope 2 (trimMeasureT (μ := wienerMeasure) T wienerFiltration)
  support_bound : ∀ z, ∀ᵐ a ∂(kernel z), |a| ≤ envelope z

attribute [instance] RelaxedControl.markov

theorem wienerControl_uncurry_measurable {T : ℝ≥0} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set) :
    @Measurable (ℝ≥0 × C(ℝ≥0, ℝ)) ℝ wienerFiltration.predictable inferInstance
      (Function.uncurry u.process) := by
  let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
  exact u.predictable.measurable

/-- Canonical Dirac embedding of an ordinary predictable `L²` admissible control `u` into a
relaxed control `δ_{u(t, ω)}`. -/
def WienerAdmissibleControl.toRelaxedControl {T : ℝ≥0} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set) : RelaxedControl T U_set where
  kernel := Kernel.deterministic (mα := wienerFiltration.predictable)
    (Function.uncurry u.process) (wienerControl_uncurry_measurable u)
  markov := inferInstance
  supported_on := fun t ω ↦ by
    rw [Kernel.deterministic_apply (mα := wienerFiltration.predictable)]
    simp [u.mem_constraint t ω]
  envelope := fun z ↦ |u.process z.1 z.2|
  envelope_memLp := u.memLp.norm
  support_bound := fun z ↦ by
    rw [Kernel.deterministic_apply (mα := wienerFiltration.predictable)]
    simp [Function.uncurry]

/-- Evaluate a Borel integrand `f : ℝ → ℝ` against the relaxed control distribution `κ(t, ω)`. -/
def relaxedEval (f : ℝ → ℝ) {T : ℝ≥0} {U_set : Set ℝ} (κ : RelaxedControl T U_set)
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ a, f a ∂(κ.kernel (t, ω))

/-- **16.07 Dirac embedding preserves relaxed evaluations and costs.**
For any measurable function `f : ℝ → ℝ` and ordinary admissible control `u`, evaluating `f`
against `u.toRelaxedControl` recovers `f (u.process t ω)` identically. -/
theorem relaxedEval_toRelaxedControl (f : ℝ → ℝ)
    {T : ℝ≥0} {U_set : Set ℝ} (u : WienerAdmissibleControl T U_set) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    relaxedEval f u.toRelaxedControl t ω = f (u.process t ω) := by
  dsimp only [relaxedEval, WienerAdmissibleControl.toRelaxedControl]
  exact Kernel.integral_deterministic (mα := wienerFiltration.predictable)
    (wienerControl_uncurry_measurable u)

/-- **16.07 Relaxed drift containment in the convexified velocity hull.**
For any relaxed control `κ` and bounded continuous map `f : ℝ → ℝ`, if `f '' U_set` is compact,
then every relaxed drift `∫ f(a) κ_{(t,ω)}(da)` belongs to `convexHull ℝ (f '' U_set)`. -/
theorem relaxedEval_mem_convexHull {T : ℝ≥0} {U_set : Set ℝ} (κ : RelaxedControl T U_set)
    {f : ℝ → ℝ} (hf : Continuous f) (hcomp : IsCompact (f '' U_set))
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    relaxedEval f κ t ω ∈ convexHull ℝ (f '' U_set) := by
  let μ := κ.kernel (t, ω)
  have hprob : IsProbabilityMeasure μ := IsMarkovKernel.isProbabilityMeasure _
  have hsupp : ∀ᵐ a ∂μ, f a ∈ convexHull ℝ (f '' U_set) :=
    (κ.supported_on t ω).mono fun a ha ↦ subset_convexHull ℝ (f '' U_set) ⟨a, ha, rfl⟩
  have hconv : Convex ℝ (convexHull ℝ (f '' U_set)) := convex_convexHull ℝ (f '' U_set)
  have hclosed : IsClosed (convexHull ℝ (f '' U_set)) := hcomp.convexHull_real.isClosed
  have hint : Integrable f μ := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
    refine Integrable.of_bound hf.aestronglyMeasurable R ?_
    exact (κ.supported_on t ω).mono fun a ha ↦ mem_closedBall_zero_iff.mp (hR ⟨a, ha, rfl⟩)
  exact hconv.integral_mem hclosed hsupp hint

/-- **16.07 Aumann–Richter purification of relaxed stochastic drift controls on `[0, T]`.**
Given a compact nonempty control set `U_set ⊆ ℝ`, a Carathéodory drift `b : ℝ≥0 → ℝ → ℝ` with
integrable envelope `β` on `(0, T]`, and any time-measurable relaxed control kernel
`ν : Kernel ℝ≥0 ℝ` supported a.e. in `U_set`, there exists an actual measurable strict control
`u : ℝ≥0 → ℝ` (`u t ∈ U_set` a.e.) realizing the exact same accumulated drift
`∫ t in (0, T], b t (u t) dt = ∫ t in (0, T], ∫ a, b t a ν(t, da) dt`. This specializes
Chapter 2, Theorem 4.2 (Chattering / Aumann–Richter purification) of [yongzhou1999]. -/
@[main_result, cite yongzhou1999 "Chapter 2, Theorem 4.2" (relation := specializes)]
theorem exists_strict_control_integral_eq_of_relaxed (T : ℝ≥0)
    {U_set : Set ℝ} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (b : ℝ≥0 → ℝ → ℝ) (hb_meas : ∀ a, Measurable (fun t ↦ b t a))
    (hb_cont : ∀ t, Continuous (b t))
    {β : ℝ≥0 → ℝ} (hβ_int : Integrable β (timeMeasureT T))
    (hβ_bound : ∀ t : ℝ≥0, ∀ a ∈ U_set, |b t a| ≤ β t)
    (ν : Kernel ℝ≥0 ℝ) [IsMarkovKernel ν]
    (hν_supp : ∀ᵐ t ∂(timeMeasureT T), ∀ᵐ a ∂(ν t), a ∈ U_set)
    (hν_int : Integrable (fun t ↦ ∫ a, b t a ∂(ν t)) (timeMeasureT T)) :
    ∃ u : ℝ≥0 → ℝ, Measurable u ∧ (∀ᵐ t ∂(timeMeasureT T), u t ∈ U_set) ∧
      (∫ t in Ioc 0 T, b t (u t) ∂timeMeasure) =
        ∫ t in Ioc 0 T, (∫ a, b t a ∂(ν t)) ∂timeMeasure := by
  classical
  let M : ℝ≥0 → Set ℝ := fun t ↦ (b t) '' U_set
  have hM_comp (t : ℝ≥0) : IsCompact (M t) := hUc.image (hb_cont t)
  obtain ⟨q, -, -, hq_dense⟩ := Correspondence.exists_castaing_seq
    (fun _ : Unit ↦ hUne) (fun _ ↦ hUc.isClosed) (Correspondence.isEffrosMeasurable_const U_set)
  have hM_eff : Correspondence.IsEffrosMeasurable M := by
    refine Correspondence.isEffrosMeasurable_of_dense_selections
      (σ := fun n t ↦ b t (q n ())) (fun n ↦ (hb_meas _).comp measurable_id) fun t ↦ ?_
    have hdense_U : U_set = closure (range fun n ↦ q n ()) := hq_dense ()
    have himg : b t '' closure (range fun n ↦ q n ()) = closure (range fun n ↦ b t (q n ())) := by
      apply Subset.antisymm
      · refine (image_closure_subset_closure_image (hb_cont t)).trans ?_
        rw [← range_comp]
        exact subset_rfl
      · refine closure_minimal ?_ (hdense_U ▸ (hM_comp t).isClosed)
        rw [range_subset_iff]
        intro n
        exact ⟨q n (), subset_closure (mem_range_self n), rfl⟩
    dsimp only [M]
    rw [hdense_U, himg]
  have hM_closed : ∀ᵐ t ∂(timeMeasureT T), IsClosed (M t) :=
    Eventually.of_forall fun t ↦ (hM_comp t).isClosed
  have hβ_ae : ∀ᵐ t ∂(timeMeasureT T), ∀ y ∈ M t, ‖y‖ ≤ β t :=
    Eventually.of_forall fun t _ hy ↦ by
      obtain ⟨a, ha, rfl⟩ := hy
      simpa only [Real.norm_eq_abs] using hβ_bound t a ha
  let f : ℝ≥0 → ℝ := fun t ↦ ∫ a, b t a ∂(ν t)
  have hf_mem : f ∈ Correspondence.integrableSelections (timeMeasureT T)
      (fun t ↦ convexHull ℝ (M t)) := by
    refine ⟨hν_int, ?_⟩
    filter_upwards [hν_supp] with t hsupp_t
    have hprob : IsProbabilityMeasure (ν t) := IsMarkovKernel.isProbabilityMeasure _
    have hint_b : Integrable (b t) (ν t) := by
      refine Integrable.of_bound (hb_cont t).aestronglyMeasurable (β t) ?_
      exact hsupp_t.mono fun a ha ↦ by simpa only [Real.norm_eq_abs] using hβ_bound t a ha
    have hmem_hull : ∀ᵐ a ∂(ν t), b t a ∈ convexHull ℝ (M t) :=
      hsupp_t.mono fun a ha ↦ subset_convexHull ℝ (M t) ⟨a, ha, rfl⟩
    exact (convex_convexHull ℝ (M t)).integral_mem (hM_comp t).convexHull_real.isClosed
      hmem_hull hint_b
  obtain ⟨g, hg, hgi_eq⟩ := Correspondence.exists_integrableSelection_integral_eq_of_convexHull
    (timeMeasureT_isAtomless T) hM_eff hM_closed hβ_int hβ_ae hf_mem
  let gm : ℝ≥0 → ℝ := hg.1.aestronglyMeasurable.mk g
  have hgm_meas : Measurable gm := hg.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_eq : g =ᵐ[timeMeasureT T] gm := hg.1.aestronglyMeasurable.ae_eq_mk
  obtain ⟨u, hu_meas, hu_min⟩ := ParametricOptimization.exists_measurable_minimizer
    (fun _ : ℝ≥0 ↦ hUc) (fun _ : ℝ≥0 ↦ hUne) (Correspondence.isEffrosMeasurable_const U_set)
    (fun a ↦ continuous_abs.measurable.comp ((hb_meas a).sub hgm_meas))
    (fun t ↦ continuous_abs.comp ((hb_cont t).sub continuous_const))
  have hub : ∀ᵐ t ∂(timeMeasureT T), b t (u t) = gm t := by
    filter_upwards [hg.2, hgm_eq] with t hgt hgm
    have hgm_M : gm t ∈ M t := hgm ▸ hgt
    obtain ⟨a₀, ha₀, hba₀⟩ := hgm_M
    have hcF : Continuous (fun y : ℝ ↦ |b t y - gm t|) :=
      continuous_abs.comp ((hb_cont t).sub continuous_const)
    have hle : sInf ((fun y : ℝ ↦ |b t y - gm t|) '' U_set) ≤ |b t a₀ - gm t| :=
      csInf_le (hUc.image hcF).bddBelow ⟨a₀, ha₀, rfl⟩
    have hmem_u := hu_min t
    change u t ∈ U_set ∧ |b t (u t) - gm t| =
      sInf ((fun y : ℝ ↦ |b t y - gm t|) '' U_set) at hmem_u
    have hle0 : |b t (u t) - gm t| ≤ |b t a₀ - gm t| := hmem_u.2.symm ▸ hle
    rw [hba₀, sub_self, abs_zero] at hle0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  refine ⟨u, hu_meas, Eventually.of_forall fun t ↦ (hu_min t).1, ?_⟩
  change (∫ t, b t (u t) ∂(timeMeasureT T)) = ∫ t, f t ∂(timeMeasureT T)
  rw [← hgi_eq]
  apply integral_congr_ae
  filter_upwards [hub, hgm_eq] with t hbu hgm
  exact hbu.trans hgm.symm

end RelaxedControls

end OptimizationDynamics.OptimalControl.Stochastic
