/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.ShapeSobolev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev1D
import OptimizationDynamics.OptimalControl.SobolevElliptic

/-!
# Continuum topology optimization, `L^∞` sensitivity, and 1D `H`-convergence relaxation

Deepens roadmap entry `24.15` from the finite two-cell material design model to
continuum infinite-dimensional topology optimization:

1. **Multidimensional `L^∞(Ω)` conductivity optimization and Fréchet sensitivity**
   on arbitrary `(n + 1)`-dimensional `BoxH1Zero a b`:
   - Bilinear conductivity form `densityForm a b κ c₀ ρ` for a `C¹` conductivity law
     `κ : ℝ → ℝ` with uniform bounds `0 < κ_min ≤ κ ≤ κ_max` and uniformly continuous
     derivative `κ'`.
   - Uniform coercivity (`densityForm_isCoercive`), Fréchet differentiability of the
     weak state map `ρ ↦ y(ρ) ∈ BoxH1Zero a b` (`hasFDerivAt_densityState`), exact
     `L^∞` compliance sensitivity `h ↦ -∑ i, ∫ κ'(ρ) h (∂_i y)²`
     (`hasFDerivAt_densityCompliance`), and exact adjoint-based tracking sensitivity
     `h ↦ -∑ i, ∫ κ'(ρ) h (∂_i y)(∂_i p)` (`hasFDerivAt_densityTracking`).
2. **Filtered 1D continuum SIMP existence** on `BoxH1Zero1D α₀ β₀`:
   - Constructs the elliptic Helmholtz PDE filter `helmholtzFilter` solving
     `-r² (F θ)'' + F θ = θ` with homogeneous Dirichlet boundary conditions.
   - Proves global existence of an optimal filtered density `θ*` in the volume-constrained
     set `{θ ∈ L²(α₀, β₀) | 0 ≤ᵐ θ ≤ᵐ 1 ∧ ∫ θ ≤ V₀}` for arbitrary continuous positive
     conductivity laws `κ` (including SIMP `κ(t) = κ_min + (κ_max - κ_min) * clamp(t)^p`
     with any exponent `p ≥ 1`) via weak compactness in `L²` and compact embedding
     `H¹₀(α₀, β₀) ↪ C([α₀, β₀])`.
3. **1D weak-* Murat–Tartar `H`-convergence homogenization relaxation** on `(0, l)`:
   - For any measurable reciprocal conductivity `s : ℝ → ℝ` with `1/β ≤ᵐ s ≤ᵐ 1/α`,
     constructs the exact flux/state pair `(flux1D, state1D)` with `state1D ∈ BoxH1Zero1D 0 l`
     and proves it satisfies the weak divergence-form elliptic equation
     `∫ s⁻¹ y' v' = ∫ f v` for every `v ∈ BoxH1Zero1D 0 l`.
   - Proves 1D `H`-convergence (`homogenization_1d_h_convergence`): if measurable volume
     fractions `θ_k ∈ [0, 1]` converge weak-* in `L^∞(0, l)` (paired against `L¹(0, l)`)
     to `θ*`, then the harmonic-mean effective conductivity `a* = (θ*/β + (1 - θ*)/α)⁻¹`
     is the exact `H`-limit: states `y_k → y*` uniformly on `[0, l]`, fluxes `σ_k → σ*`
     uniformly on `[0, l]`, and compliances `∫ f y_k → ∫ f y*`.
   - Proves relaxation attainment (`exists_optimal_relaxed_homogenized_1d`): the infimum
     of compliance (or continuous `C([0, l])` state cost) over all measurable relaxed volume
     fractions `θ ∈ [0, 1]` with `∫ θ ≤ V₀` is attained, extracting a genuine `L^∞` weak-*
     limit via Hilbert weak compactness in `L²` and `L²`-in-`L¹` density.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.ShapeSobolev
open OptimizationDynamics.OptimalControl.SobolevElliptic
open scoped InnerProductSpace ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.OptimalControl.ContinuumTopology

section MultidimLinftySensitivity

variable {n : ℕ} (a b : Fin (n + 1) → ℝ)

/-- Finite measure property of `boxMeasure a b`. -/
lemma isFiniteMeasure_boxMeasure : IsFiniteMeasure (boxMeasure a b) := by
  constructor
  rw [boxMeasure, Measure.restrict_apply_univ]
  exact (measure_mono (boxDomain_subset_boxClosure a b)).trans_lt
    (isCompact_boxClosure a b).measure_lt_top

lemma h1ZeroGrad_norm_le (i : Fin (n + 1)) (u : BoxH1Zero a b) :
    ‖h1ZeroGrad a b i u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [boxH1Zero_norm_sq]
  have h1 : ‖h1ZeroGrad a b i u‖ ^ 2 ≤ ∑ j : Fin (n + 1), ‖h1ZeroGrad a b j u‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖h1ZeroGrad a b j u‖) (Finset.mem_univ i)
  linarith [sq_nonneg ‖h1ZeroVal a b u‖]

lemma h1ZeroVal_norm_le (u : BoxH1Zero a b) :
    ‖h1ZeroVal a b u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [boxH1Zero_norm_sq]
  have h1 : 0 ≤ ∑ j : Fin (n + 1), ‖h1ZeroGrad a b j u‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

lemma ae_abs_le_lp_infty_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, |(w : α → ℝ) x| ≤ ‖w‖ := by
  have h := ae_le_eLpNormEssSup (f := (w : α → ℝ)) (μ := μ)
  have hlt : eLpNormEssSup (w : α → ℝ) μ ≠ ⊤ := by
    have hm : eLpNorm (w : α → ℝ) ∞ μ < ⊤ := (Lp.memLp w).eLpNorm_lt_top
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable w)] at hm
    exact hm.ne
  filter_upwards [h] with x hx
  have hnorm : ‖w‖ = (eLpNormEssSup (w : α → ℝ) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]
  rw [hnorm, ← Real.norm_eq_abs]
  have h1 : ENNReal.ofReal ‖(w : α → ℝ) x‖ ≤ eLpNormEssSup (w : α → ℝ) μ := by
    rw [ofReal_norm]
    exact hx
  exact (ENNReal.ofReal_le_iff_le_toReal hlt).mp h1

lemma integrable_weight_mul_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw_m : AEStronglyMeasurable w μ) {M : ℝ}
    (hw_b : ∀ᵐ x ∂μ, |w x| ≤ M) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ w x * ((f : α → ℝ) x * (g : α → ℝ) x)) μ := by
  have hfg : Integrable (fun x ↦ (f : α → ℝ) x * (g : α → ℝ) x) μ :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  refine (hfg.norm.const_mul M).mono'
    (hw_m.mul ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g))) ?_
  filter_upwards [hw_b] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma abs_integral_weight_mul_l2_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw_m : AEStronglyMeasurable w μ) {M : ℝ} (hM : 0 ≤ M)
    (hw_b : ∀ᵐ x ∂μ, |w x| ≤ M) (f g : Lp ℝ 2 μ) :
    |∫ x, w x * ((f : α → ℝ) x * (g : α → ℝ) x) ∂μ| ≤ M * (‖f‖ * ‖g‖) := by
  have hcs : ∫ x, |(f : α → ℝ) x * (g : α → ℝ) x| ∂μ ≤ ‖f‖ * ‖g‖ := by
    have h1 := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      (p := 2) (q := 2) (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
    have heq : (fun x ↦ |(f : α → ℝ) x * (g : α → ℝ) x|) =
        fun x ↦ ‖(f : α → ℝ) x‖ * ‖(g : α → ℝ) x‖ := by
      ext x; simp [Real.norm_eq_abs, abs_mul]
    rw [heq]
    have hl : (∫ x, ‖(f : α → ℝ) x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖f‖ := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f)]
      have hpos : (0 : ℝ) < 2 := by norm_num
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ by positivity)
        (((Lp.aestronglyMeasurable f).norm).aemeasurable.pow_const 2).aestronglyMeasurable]
      congr 1; congr 1
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le, ofReal_norm]
    have hr : (∫ x, ‖(g : α → ℝ) x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖g‖ := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable g)]
      have hpos : (0 : ℝ) < 2 := by norm_num
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ by positivity)
        (((Lp.aestronglyMeasurable g).norm).aemeasurable.pow_const 2).aestronglyMeasurable]
      congr 1; congr 1
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le, ofReal_norm]
    exact h1.trans_eq (by rw [hl, hr])
  calc |∫ x, w x * ((f : α → ℝ) x * (g : α → ℝ) x) ∂μ|
      = ‖∫ x, w x * ((f : α → ℝ) x * (g : α → ℝ) x) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖w x * ((f : α → ℝ) x * (g : α → ℝ) x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * |(f : α → ℝ) x * (g : α → ℝ) x| ∂μ := by
        refine integral_mono_ae (integrable_weight_mul_l2 hw_m hw_b f g).norm
          (((Lp.memLp f).integrable_mul (Lp.memLp g)).abs.const_mul M) ?_
        filter_upwards [hw_b] with x hx
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = M * ∫ x, |(f : α → ℝ) x * (g : α → ℝ) x| ∂μ := integral_const_mul _ _
    _ ≤ M * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left hcs hM

/-- Weighted `L²` gradient bilinear form `∑_i ∫_Ω w (∂_i u) (∂_i v)` on `BoxH1Zero a b`
for any bounded measurable weight `w : BoxSpace n → ℝ`. -/
def weightedGradFormOf (w : BoxSpace n → ℝ) (hw_m : AEStronglyMeasurable w (boxMeasure a b))
    {M : ℝ} (hM : 0 ≤ M) (hw_b : ∀ᵐ x ∂boxMeasure a b, |w x| ≤ M) :
    BoxH1Zero a b →L[ℝ] BoxH1Zero a b →L[ℝ] ℝ :=
  ∑ i : Fin (n + 1),
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦
              ∫ x, w x * ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
                (h1ZeroGrad a b i v : BoxSpace n → ℝ) x) ∂boxMeasure a b
            map_add' := fun v₁ v₂ ↦ by
              rw [← integral_add
                (integrable_weight_mul_l2 hw_m hw_b (h1ZeroGrad a b i u) (h1ZeroGrad a b i v₁))
                (integrable_weight_mul_l2 hw_m hw_b (h1ZeroGrad a b i u) (h1ZeroGrad a b i v₂))]
              refine integral_congr_ae ?_
              rw [map_add (h1ZeroGrad a b i) v₁ v₂]
              filter_upwards [Lp.coeFn_add (h1ZeroGrad a b i v₁) (h1ZeroGrad a b i v₂)] with x hx
              simp only [hx, Pi.add_apply]; ring
            map_smul' := fun r v ↦ by
              simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
              refine integral_congr_ae ?_
              rw [map_smul (h1ZeroGrad a b i) r v]
              filter_upwards [Lp.coeFn_smul r (h1ZeroGrad a b i v)] with x hx
              simp only [hx, Pi.smul_apply, smul_eq_mul]; ring }
        map_add' := fun u₁ u₂ ↦ by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [← integral_add
            (integrable_weight_mul_l2 hw_m hw_b (h1ZeroGrad a b i u₁) (h1ZeroGrad a b i v))
            (integrable_weight_mul_l2 hw_m hw_b (h1ZeroGrad a b i u₂) (h1ZeroGrad a b i v))]
          refine integral_congr_ae ?_
          rw [map_add (h1ZeroGrad a b i) u₁ u₂]
          filter_upwards [Lp.coeFn_add (h1ZeroGrad a b i u₁) (h1ZeroGrad a b i u₂)] with x hx
          simp only [hx, Pi.add_apply]; ring
        map_smul' := fun r u ↦ by
          ext v
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            smul_eq_mul]
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          rw [map_smul (h1ZeroGrad a b i) r u]
          filter_upwards [Lp.coeFn_smul r (h1ZeroGrad a b i u)] with x hx
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring }
      M
      (fun u v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        calc |∫ x, w x * ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
                (h1ZeroGrad a b i v : BoxSpace n → ℝ) x) ∂boxMeasure a b|
            ≤ M * (‖h1ZeroGrad a b i u‖ * ‖h1ZeroGrad a b i v‖) :=
              abs_integral_weight_mul_l2_le hw_m hM hw_b _ _
          _ ≤ M * (‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (h1ZeroGrad_norm_le a b i u) (h1ZeroGrad_norm_le a b i v)
                  (norm_nonneg _) (norm_nonneg _)) hM
          _ = M * ‖u‖ * ‖v‖ := by ring)

lemma weightedGradFormOf_apply (w : BoxSpace n → ℝ)
    (hw_m : AEStronglyMeasurable w (boxMeasure a b)) {M : ℝ} (hM : 0 ≤ M)
    (hw_b : ∀ᵐ x ∂boxMeasure a b, |w x| ≤ M) (u v : BoxH1Zero a b) :
    weightedGradFormOf a b w hw_m hM hw_b u v =
      ∑ i : Fin (n + 1), ∫ x, w x * ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
        (h1ZeroGrad a b i v : BoxSpace n → ℝ) x) ∂boxMeasure a b := by
  unfold weightedGradFormOf
  simp only [_root_.sum_apply, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

lemma weightedGradFormOf_norm_le (w : BoxSpace n → ℝ)
    (hw_m : AEStronglyMeasurable w (boxMeasure a b)) {M : ℝ} (hM : 0 ≤ M)
    (hw_b : ∀ᵐ x ∂boxMeasure a b, |w x| ≤ M) :
    ‖weightedGradFormOf a b w hw_m hM hw_b‖ ≤ ((n + 1 : ℝ)) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [weightedGradFormOf_apply, Real.norm_eq_abs]
  calc |∑ i : Fin (n + 1), ∫ x, w x * ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
          (h1ZeroGrad a b i v : BoxSpace n → ℝ) x) ∂boxMeasure a b|
      ≤ ∑ i : Fin (n + 1), |∫ x, w x * ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
          (h1ZeroGrad a b i v : BoxSpace n → ℝ) x) ∂boxMeasure a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n + 1), M * (‖u‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc _ ≤ M * (‖h1ZeroGrad a b i u‖ * ‖h1ZeroGrad a b i v‖) :=
              abs_integral_weight_mul_l2_le hw_m hM hw_b _ _
          _ ≤ M * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul (h1ZeroGrad_norm_le a b i u) (h1ZeroGrad_norm_le a b i v)
                (norm_nonneg _) (norm_nonneg _)) hM
    _ = ((n + 1 : ℝ)) * M * ‖u‖ * ‖v‖ := by simp [Finset.sum_const]; ring

lemma weightedGradFormOf_sub (w₁ w₂ : BoxSpace n → ℝ)
    (hw₁_m : AEStronglyMeasurable w₁ (boxMeasure a b))
    (hw₂_m : AEStronglyMeasurable w₂ (boxMeasure a b))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hw₁_b : ∀ᵐ x ∂boxMeasure a b, |w₁ x| ≤ M₁)
    (hw₂_b : ∀ᵐ x ∂boxMeasure a b, |w₂ x| ≤ M₂) :
    weightedGradFormOf a b w₁ hw₁_m hM₁ hw₁_b - weightedGradFormOf a b w₂ hw₂_m hM₂ hw₂_b =
      weightedGradFormOf a b (w₁ - w₂) (hw₁_m.sub hw₂_m) (add_nonneg hM₁ hM₂)
        (by filter_upwards [hw₁_b, hw₂_b] with x h1 h2
            exact (abs_sub _ _).trans (add_le_add h1 h2)) := by
  ext u v
  rw [_root_.sub_apply, _root_.sub_apply, weightedGradFormOf_apply, weightedGradFormOf_apply,
    weightedGradFormOf_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_sub
    (integrable_weight_mul_l2 hw₁_m hw₁_b (h1ZeroGrad a b i u) (h1ZeroGrad a b i v))
    (integrable_weight_mul_l2 hw₂_m hw₂_b (h1ZeroGrad a b i u) (h1ZeroGrad a b i v))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Pi.sub_apply]; ring

/-- Heterogeneous conductivity bilinear form `∑_i ∫_Ω κ(ρ(x)) ∂_i u ∂_i v + c₀ ⟪u, v⟫`
on `BoxH1Zero a b` for `ρ ∈ L^∞(Ω)`. -/
def densityForm (κ : ℝ → ℝ) (hκ_cont : Continuous κ) {κ_max : ℝ} (hκ_max : 0 ≤ κ_max)
    (hκ_ub : ∀ t, |κ t| ≤ κ_max) (c₀ : ℝ) (ρ : Lp ℝ ∞ (boxMeasure a b)) :
    BoxH1Zero a b →L[ℝ] BoxH1Zero a b →L[ℝ] ℝ :=
  weightedGradFormOf a b (fun x ↦ κ ((ρ : BoxSpace n → ℝ) x))
    (hκ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ)) hκ_max
    (Eventually.of_forall fun _ ↦ hκ_ub _) +
  c₀ • innerPullback (h1ZeroVal a b)

lemma densityForm_apply (κ : ℝ → ℝ) (hκ_cont : Continuous κ) {κ_max : ℝ} (hκ_max : 0 ≤ κ_max)
    (hκ_ub : ∀ t, |κ t| ≤ κ_max) (c₀ : ℝ) (ρ : Lp ℝ ∞ (boxMeasure a b)) (u v : BoxH1Zero a b) :
    densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ u v =
      (∑ i : Fin (n + 1), ∫ x, κ ((ρ : BoxSpace n → ℝ) x) *
        ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
          (h1ZeroGrad a b i v : BoxSpace n → ℝ) x) ∂boxMeasure a b) +
      c₀ * ⟪h1ZeroVal a b u, h1ZeroVal a b v⟫_ℝ := by
  unfold densityForm
  rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    weightedGradFormOf_apply]
  simp [innerPullback, smul_eq_mul]

lemma densityForm_symm (κ : ℝ → ℝ) (hκ_cont : Continuous κ) {κ_max : ℝ} (hκ_max : 0 ≤ κ_max)
    (hκ_ub : ∀ t, |κ t| ≤ κ_max) (c₀ : ℝ) (ρ : Lp ℝ ∞ (boxMeasure a b)) (u v : BoxH1Zero a b) :
    densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ u v =
      densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ v u := by
  rw [densityForm_apply, densityForm_apply, real_inner_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Uniform coercivity of `densityForm` whenever `κ(t) ≥ κ_min > 0` and `c₀ ≥ 0`. -/
lemma densityForm_isCoercive (hab : ∀ j, a j < b j)
    (κ : ℝ → ℝ) (hκ_cont : Continuous κ) {κ_min κ_max : ℝ}
    (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max)
    (hκ_lb : ∀ t, κ_min ≤ κ t) (hκ_ub : ∀ t, |κ t| ≤ κ_max)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (ρ : Lp ℝ ∞ (boxMeasure a b)) :
    IsCoercive (densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ) := by
  let L0 := b 0 - a 0
  have hL0 : 0 < L0 := sub_pos.mpr (hab 0)
  refine ⟨κ_min / (1 + L0 ^ 2), by positivity, fun u ↦ ?_⟩
  rw [densityForm_apply]
  have hgrad_lb : κ_min * ∑ i : Fin (n + 1), ‖h1ZeroGrad a b i u‖ ^ 2 ≤
      ∑ i : Fin (n + 1), ∫ x, κ ((ρ : BoxSpace n → ℝ) x) *
        ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
          (h1ZeroGrad a b i u : BoxSpace n → ℝ) x) ∂boxMeasure a b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq_eq : ‖h1ZeroGrad a b i u‖ ^ 2 =
        ∫ x, (h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
          (h1ZeroGrad a b i u : BoxSpace n → ℝ) x ∂boxMeasure a b := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial])
    rw [hsq_eq, ← integral_const_mul]
    exact integral_mono_ae
      (((Lp.memLp (h1ZeroGrad a b i u)).integrable_mul (Lp.memLp _)).const_mul κ_min)
      (integrable_weight_mul_l2
        (hκ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ))
        (Eventually.of_forall fun _ ↦ hκ_ub _) _ _)
      (Eventually.of_forall fun x ↦ mul_le_mul_of_nonneg_right (hκ_lb _) (mul_self_nonneg _))
  have hc_nn : 0 ≤ c₀ * ⟪h1ZeroVal a b u, h1ZeroVal a b u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; positivity
  have hnorm_le : ‖u‖ ^ 2 ≤ (1 + L0 ^ 2) * ∑ i : Fin (n + 1), ‖h1ZeroGrad a b i u‖ ^ 2 := by
    have hp := poincare_boxH1Zero_norm_sq a b hab 0 u
    exact hp
  have hscale : κ_min / (1 + L0 ^ 2) * (‖u‖ * ‖u‖) ≤
      κ_min * ∑ i : Fin (n + 1), ‖h1ZeroGrad a b i u‖ ^ 2 := by
    rw [← sq]
    have := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ κ_min / (1 + L0 ^ 2))
    have hsimp : κ_min / (1 + L0 ^ 2) * ((1 + L0 ^ 2) *
        ∑ i : Fin (n + 1), ‖h1ZeroGrad a b i u‖ ^ 2) =
        κ_min * ∑ i : Fin (n + 1), ‖h1ZeroGrad a b i u‖ ^ 2 := by
      field_simp
    exact this.trans_eq hsimp
  linarith

/-- Weak PDE state `y(ρ) ∈ BoxH1Zero a b` solving `densityForm(ρ)(y(ρ), v) = ⟪f₀, v⟫`. -/
def densityState (hab : ∀ j, a j < b j)
    (κ : ℝ → ℝ) (hκ_cont : Continuous κ) {κ_min κ_max : ℝ}
    (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max)
    (hκ_lb : ∀ t, κ_min ≤ κ t) (hκ_ub : ∀ t, |κ t| ≤ κ_max)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (f₀ : Lp ℝ 2 (boxMeasure a b))
    (ρ : Lp ℝ ∞ (boxMeasure a b)) : BoxH1Zero a b :=
  paramState (densityForm a b κ hκ_cont hκ_max hκ_ub c₀)
    (densityForm_isCoercive a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀)
    (fun _ ↦ h1ZeroL2Dual a b f₀) ρ

/-- Linearized derivative `h ↦ weightedGradFormOf (κ'(ρ₀) * h)` of `densityForm` in `L^∞(Ω)`. -/
def densityFormDeriv (κ' : ℝ → ℝ) (hκ'_cont : Continuous κ') {Mκ' : ℝ} (hMκ' : 0 ≤ Mκ')
    (hκ'_ub : ∀ t, |κ' t| ≤ Mκ') (ρ₀ : Lp ℝ ∞ (boxMeasure a b)) :
    Lp ℝ ∞ (boxMeasure a b) →L[ℝ] (BoxH1Zero a b →L[ℝ] BoxH1Zero a b →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        weightedGradFormOf a b (fun x ↦ κ' ((ρ₀ : BoxSpace n → ℝ) x) * (h : BoxSpace n → ℝ) x)
          ((hκ'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ₀)).mul
            (Lp.aestronglyMeasurable h))
          (mul_nonneg hMκ' (norm_nonneg h))
          (by filter_upwards [ae_abs_le_lp_infty_norm h] with x hx
              rw [abs_mul]; exact mul_le_mul (hκ'_ub _) hx (abs_nonneg _) hMκ')
      map_add' := fun h₁ h₂ ↦ by
        ext u v
        rw [_root_.add_apply, _root_.add_apply, weightedGradFormOf_apply, weightedGradFormOf_apply,
          weightedGradFormOf_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi1 : Integrable (fun x ↦
            (κ' ((ρ₀ : BoxSpace n → ℝ) x) * (h₁ : BoxSpace n → ℝ) x) *
              ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
                (h1ZeroGrad a b i v : BoxSpace n → ℝ) x)) (boxMeasure a b) :=
          integrable_weight_mul_l2
            ((hκ'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ₀)).mul
              (Lp.aestronglyMeasurable h₁))
            (by filter_upwards [ae_abs_le_lp_infty_norm h₁] with x hx
                rw [Pi.mul_apply, abs_mul]
                exact mul_le_mul (hκ'_ub _) hx (abs_nonneg _) hMκ') _ _
        have hi2 : Integrable (fun x ↦
            (κ' ((ρ₀ : BoxSpace n → ℝ) x) * (h₂ : BoxSpace n → ℝ) x) *
              ((h1ZeroGrad a b i u : BoxSpace n → ℝ) x *
                (h1ZeroGrad a b i v : BoxSpace n → ℝ) x)) (boxMeasure a b) :=
          integrable_weight_mul_l2
            ((hκ'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ₀)).mul
              (Lp.aestronglyMeasurable h₂))
            (by filter_upwards [ae_abs_le_lp_infty_norm h₂] with x hx
                rw [Pi.mul_apply, abs_mul]
                exact mul_le_mul (hκ'_ub _) hx (abs_nonneg _) hMκ') _ _
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
        simp only [hx, Pi.add_apply]; ring
      map_smul' := fun r h ↦ by
        ext u v
        simp only [RingHom.id_apply, _root_.smul_apply, smul_eq_mul,
          weightedGradFormOf_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r h] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul]; ring }
    ((n + 1 : ℝ) * Mκ')
    (fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (weightedGradFormOf_norm_le a b _ _ _ _).trans_eq (by ring))

/-- **Operator-norm Fréchet differentiability of `ρ ↦ densityForm(ρ)` in `L^∞(Ω)`** for any `C¹`
conductivity law `κ` with bounded uniformly continuous derivative `κ'`. -/
lemma isLittleO_densityForm (κ κ' : ℝ → ℝ)
    (hκ_d : ∀ t, HasDerivAt κ (κ' t) t) (hκ_cont : Continuous κ)
    (hκ'_ucont : UniformContinuous κ')
    {κ_max Mκ' : ℝ} (hκ_max : 0 ≤ κ_max) (hMκ' : 0 ≤ Mκ')
    (hκ_ub : ∀ t, |κ t| ≤ κ_max) (hκ'_ub : ∀ t, |κ' t| ≤ Mκ')
    (c₀ : ℝ) (ρ₀ : Lp ℝ ∞ (boxMeasure a b)) :
    (fun h : Lp ℝ ∞ (boxMeasure a b) ↦
      densityForm a b κ hκ_cont hκ_max hκ_ub c₀ (ρ₀ + h) -
      densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ₀ -
      densityFormDeriv a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀ h) =o[𝓝 0]
    (fun h : Lp ℝ ∞ (boxMeasure a b) ↦ h) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε' : 0 < ε / ((n + 1 : ℝ) + 1) := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hκ'_ucont _ hε'
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ ∞ (boxMeasure a b)) hδ] with h hh
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  let w_rem : BoxSpace n → ℝ := fun x ↦
    κ (((ρ₀ + h : Lp ℝ ∞ (boxMeasure a b)) : BoxSpace n → ℝ) x) -
      κ ((ρ₀ : BoxSpace n → ℝ) x) -
      κ' ((ρ₀ : BoxSpace n → ℝ) x) * (h : BoxSpace n → ℝ) x
  have hw_m : AEStronglyMeasurable w_rem (boxMeasure a b) :=
    ((hκ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (ρ₀ + h))).sub
      (hκ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ₀))).sub
      ((hκ'_ucont.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ₀)).mul
        (Lp.aestronglyMeasurable h))
  have hw_b : ∀ᵐ x ∂boxMeasure a b, |w_rem x| ≤ (ε / ((n + 1 : ℝ) + 1)) * ‖h‖ := by
    filter_upwards [Lp.coeFn_add ρ₀ h, ae_abs_le_lp_infty_norm h] with x hadd hxh
    have hpt : w_rem x =
        κ (ρ₀ x + h x) - κ (ρ₀ x) - κ' (ρ₀ x) * h x := by
      dsimp only [w_rem]
      rw [hadd, Pi.add_apply]
    rw [hpt]
    let g : ℝ → ℝ := fun t ↦ κ (ρ₀ x + t) - κ' (ρ₀ x) * t
    have hg_d : ∀ t ∈ Icc (min 0 (h x)) (max 0 (h x)),
        HasDerivAt g (κ' (ρ₀ x + t) - κ' (ρ₀ x)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ ρ₀ x + s) 1 t :=
        ((hasDerivAt_const t (ρ₀ x)).add (hasDerivAt_id t)).congr_deriv (zero_add 1)
      have h1 : HasDerivAt (fun s : ℝ ↦ κ (ρ₀ x + s)) (κ' (ρ₀ x + t) * 1) t :=
        (hκ_d (ρ₀ x + t)).comp t hlin
      have h2 : HasDerivAt (fun s : ℝ ↦ κ' (ρ₀ x) * s) (κ' (ρ₀ x) * 1) t :=
        (hasDerivAt_id t).const_mul (κ' (ρ₀ x))
      exact (h1.sub h2).congr_deriv (by ring)
    have hg_bd : ∀ t ∈ Icc (min 0 (h x)) (max 0 (h x)),
        ‖κ' (ρ₀ x + t) - κ' (ρ₀ x)‖ ≤ ε / ((n + 1 : ℝ) + 1) := fun t ht ↦ by
      have htd : |t| ≤ |h x| := by
        cases le_total 0 (h x) with
        | inl h0 =>
          rw [min_eq_left h0, max_eq_right h0] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
        | inr h0 =>
          rw [min_eq_right h0, max_eq_left h0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
      have hdist : dist (ρ₀ x + t) (ρ₀ x) < δ := by
        rw [Real.dist_eq, add_sub_cancel_left]
        exact htd.trans_lt (hxh.trans_lt hh_lt)
      exact (by simpa [Real.dist_eq, Real.norm_eq_abs] using (hmod hdist).le)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t ↦ κ' (ρ₀ x + t) - κ' (ρ₀ x))
      (s := Icc (min 0 (h x)) (max 0 (h x)))
      (fun t ht ↦ (hg_d t ht).hasDerivWithinAt) hg_bd
      (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hsub : g (h x) - g 0 = κ (ρ₀ x + h x) - κ (ρ₀ x) - κ' (ρ₀ x) * h x := by
      simp [g]; ring
    rw [hsub, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hxh hε'.le)
  have heq : densityForm a b κ hκ_cont hκ_max hκ_ub c₀ (ρ₀ + h) -
      densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ₀ -
      densityFormDeriv a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀ h =
      weightedGradFormOf a b w_rem hw_m (mul_nonneg hε'.le (norm_nonneg h)) hw_b := by
    let wm1 := hκ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (ρ₀ + h))
    let wm2 := hκ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ₀)
    let wm3 := (hκ'_ucont.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ₀)).mul
      (Lp.aestronglyMeasurable h)
    let wb1 : ∀ᵐ x ∂boxMeasure a b,
        |κ (((ρ₀ + h : Lp ℝ ∞ (boxMeasure a b)) : BoxSpace n → ℝ) x)| ≤ κ_max :=
      Eventually.of_forall fun _ ↦ hκ_ub _
    let wb2 : ∀ᵐ x ∂boxMeasure a b, |κ ((ρ₀ : BoxSpace n → ℝ) x)| ≤ κ_max :=
      Eventually.of_forall fun _ ↦ hκ_ub _
    let wb3 : ∀ᵐ x ∂boxMeasure a b,
        |κ' ((ρ₀ : BoxSpace n → ℝ) x) * (h : BoxSpace n → ℝ) x| ≤ Mκ' * ‖h‖ := by
      filter_upwards [ae_abs_le_lp_infty_norm h] with x hx
      rw [abs_mul]; exact mul_le_mul (hκ'_ub _) hx (abs_nonneg _) hMκ'
    have hdf1 : densityForm a b κ hκ_cont hκ_max hκ_ub c₀ (ρ₀ + h) -
        densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ₀ =
        weightedGradFormOf a b _ wm1 hκ_max wb1 - weightedGradFormOf a b _ wm2 hκ_max wb2 := by
      unfold densityForm; abel
    have hdf2 : densityFormDeriv a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀ h =
        weightedGradFormOf a b _ wm3 (mul_nonneg hMκ' (norm_nonneg h)) wb3 := rfl
    rw [hdf1, hdf2, weightedGradFormOf_sub a b _ _ wm1 wm2 hκ_max hκ_max wb1 wb2,
      weightedGradFormOf_sub a b _ _ (wm1.sub wm2) wm3
        (add_nonneg hκ_max hκ_max) (mul_nonneg hMκ' (norm_nonneg h)) _ wb3]
    rfl
  rw [heq]
  refine (weightedGradFormOf_norm_le a b w_rem hw_m _ hw_b).trans ?_
  have hle : (n + 1 : ℝ) * (ε / ((n + 1 : ℝ) + 1)) ≤ ε := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [hε]
  calc (n + 1 : ℝ) * (ε / ((n + 1 : ℝ) + 1) * ‖h‖)
      = (n + 1 : ℝ) * (ε / ((n + 1 : ℝ) + 1)) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

/-- **Fréchet differentiability of the weak elliptic density-to-state map** in `L^∞(Ω)`. -/
@[main_result, folklore]
theorem hasFDerivAt_densityState (hab : ∀ j, a j < b j)
    (κ κ' : ℝ → ℝ) (hκ_d : ∀ t, HasDerivAt κ (κ' t) t) (hκ_cont : Continuous κ)
    (hκ'_ucont : UniformContinuous κ')
    {κ_min κ_max Mκ' : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hMκ' : 0 ≤ Mκ')
    (hκ_lb : ∀ t, κ_min ≤ κ t) (hκ_ub : ∀ t, |κ t| ≤ κ_max) (hκ'_ub : ∀ t, |κ' t| ≤ Mκ')
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (f₀ : Lp ℝ 2 (boxMeasure a b))
    (ρ₀ : Lp ℝ ∞ (boxMeasure a b)) :
    let aF := densityForm a b κ hκ_cont hκ_max hκ_ub c₀
    let hco := densityForm_isCoercive a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀
    let a' := densityFormDeriv a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀
    let y₀ := densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀ ρ₀
    let S₀ := solutionOperator (aF ρ₀) (hco ρ₀)
    HasFDerivAt (densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀)
      (S₀.comp (-(ContinuousLinearMap.flip a' y₀))) ρ₀ := by
  intro aF hco a' y₀ S₀
  have ha_li := isLittleO_densityForm a b κ κ' hκ_d hκ_cont hκ'_ucont
    hκ_max hMκ' hκ_ub hκ'_ub c₀ ρ₀
  have hL_d : HasFDerivAt (fun _ : Lp ℝ ∞ (boxMeasure a b) ↦ h1ZeroL2Dual a b f₀)
      (0 : Lp ℝ ∞ (boxMeasure a b) →L[ℝ] StrongDual ℝ (BoxH1Zero a b)) ρ₀ :=
    hasFDerivAt_const _ _
  have hC_a' : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Lp ℝ ∞ (boxMeasure a b), ‖a' h‖ ≤ C * ‖h‖ := by
    refine ⟨(n + 1 : ℝ) * Mκ', by positivity, fun h ↦ ?_⟩
    have hnorm : ‖a'‖ ≤ (n + 1 : ℝ) * Mκ' := LinearMap.mkContinuous_norm_le _ (by positivity) _
    exact (a'.le_opNorm h).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg h))
  have h := hasFDerivAt_paramState hco ha_li hL_d hC_a'
  have h' : HasFDerivAt (densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀)
      (S₀.comp (-(ContinuousLinearMap.flip a' y₀))) ρ₀ := by
    refine h.congr_fderiv ?_
    ext v
    simp [S₀, a', y₀, aF, densityState]
  exact h'

/-- Point evaluation `h ↦ a' h y p` of a bounded linear family of bilinear forms. -/
def densitySensCLM (κ' : ℝ → ℝ) (hκ'_cont : Continuous κ') {Mκ' : ℝ} (hMκ' : 0 ≤ Mκ')
    (hκ'_ub : ∀ t, |κ' t| ≤ Mκ') (ρ₀ : Lp ℝ ∞ (boxMeasure a b)) (y p : BoxH1Zero a b) :
    StrongDual ℝ (Lp ℝ ∞ (boxMeasure a b)) :=
  let a' := densityFormDeriv a b κ' hκ'_cont hMκ' hκ'_ub ρ₀
  LinearMap.mkContinuous
    { toFun := fun h ↦ a' h y p
      map_add' := fun h₁ h₂ ↦ by simp [map_add]
      map_smul' := fun r h ↦ by simp [map_smul] }
    ((n + 1 : ℝ) * Mκ' * ‖y‖ * ‖p‖)
    (fun h ↦ by
      have h4 : ‖a'‖ ≤ (n + 1 : ℝ) * Mκ' := LinearMap.mkContinuous_norm_le _ (by positivity) _
      have h5 : ‖a' h‖ ≤ (n + 1 : ℝ) * Mκ' * ‖h‖ :=
        (a'.le_opNorm h).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg h))
      have h1 := ((a' h) y).le_opNorm p
      have h2 := (a' h).le_opNorm y
      calc ‖a' h y p‖ ≤ ‖a' h y‖ * ‖p‖ := h1
        _ ≤ ‖a' h‖ * ‖y‖ * ‖p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ ((n + 1 : ℝ) * Mκ' * ‖h‖) * ‖y‖ * ‖p‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (norm_nonneg y))
              (norm_nonneg p)
        _ = (n + 1 : ℝ) * Mκ' * ‖y‖ * ‖p‖ * ‖h‖ := by ring)

/-- **Exact `L^∞(Ω)` compliance sensitivity** for continuum topology optimization:
`D(ρ ↦ ⟪f₀, y(ρ)⟫)(ρ₀)(h) = -∑_i ∫_Ω κ'(ρ₀) h (∂_i y(ρ₀))²`. -/
@[main_result, folklore]
theorem hasFDerivAt_densityCompliance (hab : ∀ j, a j < b j)
    (κ κ' : ℝ → ℝ) (hκ_d : ∀ t, HasDerivAt κ (κ' t) t) (hκ_cont : Continuous κ)
    (hκ'_ucont : UniformContinuous κ')
    {κ_min κ_max Mκ' : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hMκ' : 0 ≤ Mκ')
    (hκ_lb : ∀ t, κ_min ≤ κ t) (hκ_ub : ∀ t, |κ t| ≤ κ_max) (hκ'_ub : ∀ t, |κ' t| ≤ Mκ')
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (f₀ : Lp ℝ 2 (boxMeasure a b))
    (ρ₀ : Lp ℝ ∞ (boxMeasure a b)) :
    let y₀ := densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀ ρ₀
    HasFDerivAt
      (fun ρ ↦ ⟪f₀, h1ZeroVal a b
        (densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀ ρ)⟫_ℝ)
      (-(densitySensCLM a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀ y₀ y₀)) ρ₀ := by
  intro y₀
  let a' := densityFormDeriv a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀
  have hy_d := hasFDerivAt_densityState a b hab κ κ' hκ_d hκ_cont hκ'_ucont
    hκ_min hκ_max hMκ' hκ_lb hκ_ub hκ'_ub hc₀ f₀ ρ₀
  have hcomp := (h1ZeroL2Dual a b f₀).hasFDerivAt.comp ρ₀ hy_d
  have heq : (fun ρ ↦ h1ZeroL2Dual a b f₀
      (densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀ ρ)) =
      fun ρ ↦ ⟪f₀, h1ZeroVal a b
        (densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀ ρ)⟫_ℝ :=
    funext fun ρ ↦ h1ZeroL2Dual_apply a b f₀ _
  rw [← heq]
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    densitySensCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have ha_spec := solutionOperator_spec
    (densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ₀)
    (densityForm_isCoercive a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ ρ₀)
    (h1ZeroL2Dual a b f₀)
    (solutionOperator (densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ₀)
      (densityForm_isCoercive a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ ρ₀)
      (-(ContinuousLinearMap.flip a' y₀ h)))
  rw [← ha_spec, densityForm_symm]
  exact solutionOperator_spec
    (densityForm a b κ hκ_cont hκ_max hκ_ub c₀ ρ₀)
    (densityForm_isCoercive a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ ρ₀)
    (-(ContinuousLinearMap.flip a' y₀ h)) y₀

/-- **Exact `L^∞(Ω)` adjoint-based tracking sensitivity** for continuum topology optimization:
if `p₀` solves `densityForm(ρ₀)(p₀, v) = ⟪y(ρ₀) - yd, v⟫`, then
`D(ρ ↦ (1/2) ‖y(ρ) - yd‖²)(ρ₀)(h) = -∑_i ∫_Ω κ'(ρ₀) h (∂_i y(ρ₀))(∂_i p₀)`. -/
@[main_result, folklore]
theorem hasFDerivAt_densityTracking (hab : ∀ j, a j < b j)
    (κ κ' : ℝ → ℝ) (hκ_d : ∀ t, HasDerivAt κ (κ' t) t) (hκ_cont : Continuous κ)
    (hκ'_ucont : UniformContinuous κ')
    {κ_min κ_max Mκ' : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hMκ' : 0 ≤ Mκ')
    (hκ_lb : ∀ t, κ_min ≤ κ t) (hκ_ub : ∀ t, |κ t| ≤ κ_max) (hκ'_ub : ∀ t, |κ' t| ≤ Mκ')
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (f₀ yd : Lp ℝ 2 (boxMeasure a b))
    (ρ₀ : Lp ℝ ∞ (boxMeasure a b)) :
    let aF := densityForm a b κ hκ_cont hκ_max hκ_ub c₀
    let hco := densityForm_isCoercive a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀
    let y₀ := densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀ ρ₀
    let p₀ := solutionOperator (aF ρ₀) (hco ρ₀) (h1ZeroL2Dual a b (h1ZeroVal a b y₀ - yd))
    HasFDerivAt
      (fun ρ ↦ (1 / 2 : ℝ) * ‖h1ZeroVal a b
        (densityState a b hab κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub hc₀ f₀ ρ) - yd‖ ^ 2)
      (-(densitySensCLM a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀ y₀ p₀)) ρ₀ := by
  intro aF hco y₀ p₀
  let a' := densityFormDeriv a b κ' hκ'_ucont.continuous hMκ' hκ'_ub ρ₀
  have hnorm_d : HasFDerivAt (fun w : Lp ℝ 2 (boxMeasure a b) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ (h1ZeroVal a b y₀ - yd)) (h1ZeroVal a b y₀ - yd) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsq : ∀ h : Lp ℝ 2 (boxMeasure a b),
        (1 / 2 : ℝ) * ‖(h1ZeroVal a b y₀ - yd) + h‖ ^ 2 -
          (1 / 2 : ℝ) * ‖h1ZeroVal a b y₀ - yd‖ ^ 2 -
          ⟪h1ZeroVal a b y₀ - yd, h⟫_ℝ = (1 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
      rw [norm_add_sq_real]; ring
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 (boxMeasure a b)) (by positivity : 0 < 2 * ε)]
      with h hh
    have hlt : ‖h‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hh
    change ‖(1 / 2 : ℝ) * ‖(h1ZeroVal a b y₀ - yd) + h‖ ^ 2 -
        (1 / 2 : ℝ) * ‖h1ZeroVal a b y₀ - yd‖ ^ 2 -
        ⟪h1ZeroVal a b y₀ - yd, h⟫_ℝ‖ ≤ ε * ‖h‖
    rw [hsq h, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  have hy_d := hasFDerivAt_densityState a b hab κ κ' hκ_d hκ_cont hκ'_ucont
    hκ_min hκ_max hMκ' hκ_lb hκ_ub hκ'_ub hc₀ f₀ ρ₀
  have hval_d := ((h1ZeroVal a b).hasFDerivAt.comp ρ₀ hy_d).sub_const yd
  have hcomp := hnorm_d.comp ρ₀ hval_d
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    InnerProductSpace.toDual_apply_apply, densitySensCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hdual := h1ZeroL2Dual_apply a b (h1ZeroVal a b y₀ - yd)
    (solutionOperator (aF ρ₀) (hco ρ₀) (-(ContinuousLinearMap.flip a' y₀ h)))
  rw [← hdual]
  have hp_spec := solutionOperator_spec (aF ρ₀) (hco ρ₀)
    (h1ZeroL2Dual a b (h1ZeroVal a b y₀ - yd))
    (solutionOperator (aF ρ₀) (hco ρ₀) (-(ContinuousLinearMap.flip a' y₀ h)))
  rw [← hp_spec, densityForm_symm]
  exact solutionOperator_spec (aF ρ₀) (hco ρ₀) (-(ContinuousLinearMap.flip a' y₀ h)) p₀

end MultidimLinftySensitivity

section FilteredSIMP1D

variable (α₀ β₀ : ℝ) (hαβ : α₀ < β₀)

/-- Volume-constrained continuum density set `{θ ∈ L²(α₀, β₀) | 0 ≤ᵐ θ ≤ᵐ 1 ∧ ∫ θ ≤ V₀}`. -/
def admissibleDensity (V₀ : ℝ) : Set (Lp ℝ 2 (intervalMeasure α₀ β₀)) :=
  {θ | (∀ᵐ x ∂intervalMeasure α₀ β₀, 0 ≤ (θ : ℝ → ℝ) x ∧ (θ : ℝ → ℝ) x ≤ 1) ∧
    ∫ x, (θ : ℝ → ℝ) x ∂intervalMeasure α₀ β₀ ≤ V₀}

/-- The Helmholtz elliptic filter bilinear form `r² ⟪u', v'⟫ + ⟪u, v⟫` on `BoxH1Zero1D α₀ β₀`. -/
def helmholtzForm (r : ℝ) : BoxH1Zero1D α₀ β₀ →L[ℝ] BoxH1Zero1D α₀ β₀ →L[ℝ] ℝ :=
  r ^ 2 • innerPullback (h1ZeroDeriv1D α₀ β₀) + innerPullback (h1ZeroVal1D α₀ β₀)

lemma helmholtzForm_isCoercive {r : ℝ} (hr : 0 < r) :
    IsCoercive (helmholtzForm α₀ β₀ r) := by
  refine ⟨min (r ^ 2) 1, lt_min (sq_pos_of_pos hr) one_pos, fun u ↦ ?_⟩
  rw [mul_assoc]
  change min (r ^ 2) 1 * (‖u‖ * ‖u‖) ≤
    r ^ 2 * ⟪h1ZeroDeriv1D α₀ β₀ u, h1ZeroDeriv1D α₀ β₀ u⟫_ℝ +
      ⟪h1ZeroVal1D α₀ β₀ u, h1ZeroVal1D α₀ β₀ u⟫_ℝ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq, boxH1Zero_norm_sq,
    Fin.sum_univ_one, ← h1ZeroDeriv1D_norm]
  have h1 : min (r ^ 2) 1 * ‖h1ZeroDeriv1D α₀ β₀ u‖ ^ 2 ≤ r ^ 2 * ‖h1ZeroDeriv1D α₀ β₀ u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min (r ^ 2) 1 * ‖h1ZeroVal1D α₀ β₀ u‖ ^ 2 ≤ ‖h1ZeroVal1D α₀ β₀ u‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)
  rw [show h1ZeroVal (const1 α₀) (const1 β₀) u = (boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ u)
    by simp [h1ZeroVal1D], LinearIsometryEquiv.norm_map]
  linarith

/-- **Helmholtz elliptic PDE filter** `F : L²(α₀, β₀) →L[ℝ] H¹₀(α₀, β₀)` solving
`r² ⟪(F θ)', v'⟫ + ⟪F θ, v⟫ = ⟪θ, v⟫` for all `v ∈ H¹₀(α₀, β₀)`. -/
def helmholtzFilter {r : ℝ} (hr : 0 < r) :
    Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] BoxH1Zero1D α₀ β₀ :=
  (solutionOperator (helmholtzForm α₀ β₀ r) (helmholtzForm_isCoercive α₀ β₀ hr)).comp
    ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp
      (boxToIntervalL2 α₀ β₀).symm.toLinearIsometry.toContinuousLinearMap)

/-- Weak-to-strong compactness of `h1ZeroToBCF ∘ F` for any bounded linear filter
`F : L²(α₀, β₀) →L[ℝ] H¹₀(α₀, β₀)`: if `θ_k ⇀ θ*` in `L²(α₀, β₀)` and `‖θ_k‖ ≤ R`,
then along a subsequence `h1ZeroToBCF (F θ_{φ k}) → h1ZeroToBCF (F θ*)` uniformly in
`C([α₀, β₀])`. -/
lemma filter_weak_to_uniform_subseq (hαβ : α₀ < β₀)
    (F : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] BoxH1Zero1D α₀ β₀)
    (θ : ℕ → Lp ℝ 2 (intervalMeasure α₀ β₀)) {R : ℝ} (hR : 0 ≤ R)
    (hbd : ∀ k, ‖θ k‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (θStar : Lp ℝ 2 (intervalMeasure α₀ β₀)),
      StrictMono φ ∧
      (∀ w : Lp ℝ 2 (intervalMeasure α₀ β₀),
        Tendsto (fun k ↦ ⟪θ (φ k), w⟫_ℝ) atTop (𝓝 ⟪θStar, w⟫_ℝ)) ∧
      Tendsto (fun k ↦ h1ZeroToBCF α₀ β₀ hαβ.le (F (θ (φ k)))) atTop
        (𝓝 (h1ZeroToBCF α₀ β₀ hαβ.le (F θStar))) := by
  let : CompactSpace (Icc α₀ β₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨φ₁, θStar, hφ₁, hθ_norm, hweak⟩ := hilbert_bounded_weak_seq_compact θ hR hbd
  let g : ℕ → (Icc α₀ β₀ →ᵇ ℝ) := fun k ↦ h1ZeroToBCF α₀ β₀ hαβ.le (F (θ (φ₁ k)))
  let A : Set (Icc α₀ β₀ →ᵇ ℝ) := Set.range g
  let M : ℝ := ‖F‖ * R
  let B : ℝ := √(β₀ - α₀) * M
  have hFu_bd : ∀ k, ‖F (θ (φ₁ k))‖ ≤ M := fun k ↦
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbd _) (norm_nonneg F))
  have hA_mem : ∀ (f : Icc α₀ β₀ →ᵇ ℝ) (t : Icc α₀ β₀), f ∈ A → f t ∈ Icc (-B) B := by
    rintro _ t ⟨k, rfl⟩
    have hpt := (g k).norm_coe_le_norm t
    have hop : ‖h1ZeroToBCF α₀ β₀ hαβ.le‖ ≤ √(β₀ - α₀) :=
      LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
    have hnorm : ‖g k‖ ≤ B :=
      ((h1ZeroToBCF α₀ β₀ hαβ.le).le_opNorm _).trans
        (mul_le_mul hop (hFu_bd k) (norm_nonneg _) (Real.sqrt_nonneg _))
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hpt.trans hnorm)
  have hA_eq : Equicontinuous (fun (f : A) (t : Icc α₀ β₀) ↦ f.1 t) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨(ε / (2 * (M + 1))) ^ 2, by positivity, fun s hs ⟨_, k, rfl⟩ ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hs
    have hsqrt : √|s.1 - t.1| < ε / (2 * (M + 1)) :=
      (Real.sqrt_lt' (by positivity)).mpr hs
    have hsub := contRep1D_sub_le α₀ β₀ hαβ.le (F (θ (φ₁ k))) t.2 s.2
    have hdn : ‖h1ZeroDeriv1D α₀ β₀ (F (θ (φ₁ k)))‖ ≤ M := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have hle : ‖h1ZeroDeriv1D α₀ β₀ (F (θ (φ₁ k)))‖ ^ 2 ≤ ‖F (θ (φ₁ k))‖ ^ 2 := by
        rw [h1ZeroDeriv1D_norm, boxH1Zero_norm_sq, Fin.sum_univ_one]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact hle.trans (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (hFu_bd k))
    change |contRep1D α₀ β₀ (F (θ (φ₁ k))) t.1 - contRep1D α₀ β₀ (F (θ (φ₁ k))) s.1| < ε
    rw [abs_sub_comm]
    calc |contRep1D α₀ β₀ (F (θ (φ₁ k))) s.1 - contRep1D α₀ β₀ (F (θ (φ₁ k))) t.1|
        ≤ √|s.1 - t.1| * ‖h1ZeroDeriv1D α₀ β₀ (F (θ (φ₁ k)))‖ := hsub
      _ ≤ √|s.1 - t.1| * M := mul_le_mul_of_nonneg_left hdn (Real.sqrt_nonneg _)
      _ < (ε / (2 * (M + 1))) * (M + 1) := by
          have h1 : √|s.1 - t.1| * M ≤ √|s.1 - t.1| * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
          exact h1.trans_lt (mul_lt_mul_of_pos_right hsqrt (by positivity))
      _ = ε / 2 := by
          have hMpos : M + 1 ≠ 0 := by positivity
          field_simp [hMpos]
      _ < ε := half_lt_self hε
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A hA_mem hA_eq
  obtain ⟨gStar, _, φ₂, hφ₂, hlim⟩ := hcomp.isSeqCompact fun k ↦ subset_closure ⟨k, rfl⟩
  have hpt_eq : gStar = h1ZeroToBCF α₀ β₀ hαβ.le (F θStar) := by
    ext t
    let evT : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ t).comp ((h1ZeroToBCF α₀ β₀ hαβ.le).comp F)
    let rT : Lp ℝ 2 (intervalMeasure α₀ β₀) := (InnerProductSpace.toDual ℝ _).symm evT
    have ht1 : Tendsto (fun k ↦ g (φ₂ k) t) atTop (𝓝 (gStar t)) :=
      (BoundedContinuousFunction.evalCLM ℝ t).continuous.tendsto gStar |>.comp hlim
    have ht2 : Tendsto (fun k ↦ g (φ₂ k) t) atTop (𝓝 (h1ZeroToBCF α₀ β₀ hαβ.le (F θStar) t)) := by
      have hw := (hweak rT).comp hφ₂.tendsto_atTop
      have heq_f : ∀ w, ⟪w, rT⟫_ℝ = h1ZeroToBCF α₀ β₀ hαβ.le (F w) t := fun w ↦ by
        rw [real_inner_comm]
        change (InnerProductSpace.toDual ℝ _ rT) w = evT w
        rw [(InnerProductSpace.toDual ℝ _).apply_symm_apply evT]
      rw [heq_f θStar] at hw
      exact hw.congr fun k ↦ heq_f (θ (φ₁ (φ₂ k)))
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨φ₁ ∘ φ₂, θStar, hφ₁.comp hφ₂, fun w ↦ (hweak w).comp hφ₂.tendsto_atTop, ?_⟩
  rw [← hpt_eq]; exact hlim

/-- Weak sequential closedness of `admissibleDensity α₀ β₀ V₀`. -/
lemma admissibleDensity_weak_mem (V₀ : ℝ)
    (θ : ℕ → Lp ℝ 2 (intervalMeasure α₀ β₀)) (θStar : Lp ℝ 2 (intervalMeasure α₀ β₀))
    (hmem : ∀ k, θ k ∈ admissibleDensity α₀ β₀ V₀)
    (hweak : ∀ w : Lp ℝ 2 (intervalMeasure α₀ β₀),
      Tendsto (fun k ↦ ⟪θ k, w⟫_ℝ) atTop (𝓝 ⟪θStar, w⟫_ℝ)) :
    θStar ∈ admissibleDensity α₀ β₀ V₀ := by
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (intervalMeasure α₀ β₀) := memLp_const 1
  have hind_mem (s : Set ℝ) (hs : MeasurableSet s) :
      MemLp (s.indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (intervalMeasure α₀ β₀) :=
    h1_mem.indicator hs
  have hset_eq (f : Lp ℝ 2 (intervalMeasure α₀ β₀)) (s : Set ℝ) (hs : MeasurableSet s) :
      ⟪f, (hind_mem s hs).toLp _⟫_ℝ = ∫ x in s, (f : ℝ → ℝ) x ∂intervalMeasure α₀ β₀ := by
    rw [L2.inner_def, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [(hind_mem s hs).coeFn_toLp] with x hx
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  refine ⟨?_, ?_⟩
  · have hlo : (0 : ℝ → ℝ) ≤ᵐ[intervalMeasure α₀ β₀] (θStar : ℝ → ℝ) :=
      ae_le_of_forall_setIntegral_le (μ := intervalMeasure α₀ β₀)
        (integrable_zero _ _ _) ((Lp.memLp θStar).integrable one_le_two)
        fun s hs _ ↦ by
          have ht := hweak ((hind_mem s hs).toLp _)
          have hge : ∀ k, 0 ≤ ⟪θ k, (hind_mem s hs).toLp _⟫_ℝ := fun k ↦ by
            rw [hset_eq _ s hs]
            exact setIntegral_nonneg_of_ae ((hmem k).1.mono fun x hx ↦ hx.1)
          have hlim := ge_of_tendsto ht (Eventually.of_forall hge)
          rw [hset_eq _ s hs] at hlim
          simpa using hlim
    have hhi : (θStar : ℝ → ℝ) ≤ᵐ[intervalMeasure α₀ β₀] (fun _ : ℝ ↦ (1 : ℝ)) :=
      ae_le_of_forall_setIntegral_le (μ := intervalMeasure α₀ β₀)
        ((Lp.memLp θStar).integrable one_le_two) (integrable_const 1)
        fun s hs _ ↦ by
          have ht := hweak ((hind_mem s hs).toLp _)
          have hle : ∀ k, ⟪θ k, (hind_mem s hs).toLp _⟫_ℝ ≤
              ∫ _ in s, (1 : ℝ) ∂intervalMeasure α₀ β₀ := fun k ↦ by
            rw [hset_eq _ s hs]
            exact setIntegral_mono_ae_restrict ((Lp.memLp (θ k)).integrable one_le_two).integrableOn
              (integrable_const 1).integrableOn
              (ae_restrict_of_ae ((hmem k).1.mono fun x hx ↦ hx.2))
          have hlim := le_of_tendsto ht (Eventually.of_forall hle)
          rwa [hset_eq _ s hs] at hlim
    filter_upwards [hlo, hhi] with x h1 h2
    exact ⟨h1, h2⟩
  · have ht := hweak ((hind_mem univ MeasurableSet.univ).toLp _)
    have hle : ∀ k, ⟪θ k, (hind_mem univ MeasurableSet.univ).toLp _⟫_ℝ ≤ V₀ := fun k ↦ by
      rw [hset_eq _ univ MeasurableSet.univ, setIntegral_univ]; exact (hmem k).2
    have hlim := le_of_tendsto ht (Eventually.of_forall hle)
    rwa [hset_eq _ univ MeasurableSet.univ, setIntegral_univ] at hlim

/-- 1D weighted conductivity bilinear form `∫_{α₀}^{β₀} κ(ρ(x)) u'(x) v'(x) dx`
for a continuous filtered density `ρ : Icc α₀ β₀ →ᵇ ℝ`. -/
def filteredForm1D (κ : ℝ → ℝ) (hκ_cont : Continuous κ) {κ_max : ℝ} (hκ_max : 0 ≤ κ_max)
    (hκ_ub : ∀ t, |κ t| ≤ κ_max) (ρ : Icc α₀ β₀ →ᵇ ℝ) :
    BoxH1Zero1D α₀ β₀ →L[ℝ] BoxH1Zero1D α₀ β₀ →L[ℝ] ℝ :=
  weightedGradFormOf (const1 α₀) (const1 β₀)
    (fun x ↦ κ (ρ (projIcc α₀ β₀ hαβ.le (coord0L x))))
    ((hκ_cont.comp (ρ.continuous.comp continuous_projIcc)).comp
      (coord0L.continuous)).aestronglyMeasurable
    hκ_max (Eventually.of_forall fun _ ↦ hκ_ub _)

lemma filteredForm1D_isCoercive (κ : ℝ → ℝ) (hκ_cont : Continuous κ)
    {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max)
    (hκ_lb : ∀ t, κ_min ≤ κ t) (hκ_ub : ∀ t, |κ t| ≤ κ_max) (ρ : Icc α₀ β₀ →ᵇ ℝ) :
    IsCoercive (filteredForm1D α₀ β₀ hαβ κ hκ_cont hκ_max hκ_ub ρ) := by
  let L0 := β₀ - α₀
  have hL0 : 0 < L0 := sub_pos.mpr hαβ
  refine ⟨κ_min / (1 + L0 ^ 2), by positivity, fun u ↦ ?_⟩
  rw [filteredForm1D, weightedGradFormOf_apply, Fin.sum_univ_one]
  have hsq : ‖h1ZeroGrad (const1 α₀) (const1 β₀) 0 u‖ ^ 2 =
      ∫ x, (h1ZeroGrad (const1 α₀) (const1 β₀) 0 u : BoxSpace 0 → ℝ) x *
        (h1ZeroGrad (const1 α₀) (const1 β₀) 0 u : BoxSpace 0 → ℝ) x
        ∂boxMeasure (const1 α₀) (const1 β₀) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial])
  have hlb : κ_min * ‖h1ZeroGrad (const1 α₀) (const1 β₀) 0 u‖ ^ 2 ≤
      ∫ x, κ (ρ (projIcc α₀ β₀ hαβ.le (coord0L x))) *
        ((h1ZeroGrad (const1 α₀) (const1 β₀) 0 u : BoxSpace 0 → ℝ) x *
          (h1ZeroGrad (const1 α₀) (const1 β₀) 0 u : BoxSpace 0 → ℝ) x)
        ∂boxMeasure (const1 α₀) (const1 β₀) := by
    rw [hsq, ← integral_const_mul]
    exact integral_mono_ae
      (((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul κ_min)
      (integrable_weight_mul_l2
        ((hκ_cont.comp (ρ.continuous.comp continuous_projIcc)).comp
          coord0L.continuous).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hκ_ub _) _ _)
      (Eventually.of_forall fun x ↦ mul_le_mul_of_nonneg_right (hκ_lb _) (mul_self_nonneg _))
  have hpoinc := poincare_boxH1Zero_norm_sq (const1 α₀) (const1 β₀) (fun _ ↦ hαβ) 0 u
  rw [Fin.sum_univ_one] at hpoinc
  have hnorm_le : ‖u‖ ^ 2 ≤ (1 + L0 ^ 2) * ‖h1ZeroGrad (const1 α₀) (const1 β₀) 0 u‖ ^ 2 := by
    exact hpoinc
  have hscale : κ_min / (1 + L0 ^ 2) * ‖u‖ * ‖u‖ ≤
      κ_min * ‖h1ZeroGrad (const1 α₀) (const1 β₀) 0 u‖ ^ 2 := by
    rw [mul_assoc, ← sq]
    have := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ κ_min / (1 + L0 ^ 2))
    exact this.trans_eq (by field_simp)
  exact hscale.trans hlb

/-- **Existence of an optimal filtered continuum SIMP topology design** on `(α₀, β₀)`:
for any continuous positive conductivity law `κ` (e.g. `κ_min + (κ_max - κ_min) * clamp(t)^p`
for arbitrary SIMP exponent `p ≥ 1`), any bounded linear filter `F : L² →L[ℝ] H¹₀`
(in particular `helmholtzFilter`), any volume budget `V₀ ≥ 0`, and any continuous objective
`j : H¹₀(α₀, β₀) → ℝ`, the filtered continuum topology optimization problem attains a global
minimizer in `admissibleDensity α₀ β₀ V₀`. -/
@[main_result, folklore]
theorem exists_optimal_filtered_simp_1d
    (F : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] BoxH1Zero1D α₀ β₀)
    (κ : ℝ → ℝ) (hκ_cont : Continuous κ)
    {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max)
    (hκ_lb : ∀ t, κ_min ≤ κ t) (hκ_ub : ∀ t, |κ t| ≤ κ_max)
    (f₀ : Lp ℝ 2 (intervalMeasure α₀ β₀))
    {V₀ : ℝ} (hV₀ : 0 ≤ V₀)
    {j : BoxH1Zero1D α₀ β₀ → ℝ} (hj_cont : Continuous j) :
    let aF := filteredForm1D α₀ β₀ hαβ κ hκ_cont hκ_max hκ_ub
    let hco := filteredForm1D_isCoercive α₀ β₀ hαβ κ hκ_cont hκ_min hκ_max hκ_lb hκ_ub
    let L₀ : StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
      h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm f₀)
    let J : Lp ℝ 2 (intervalMeasure α₀ β₀) → ℝ :=
      fun θ ↦ j (paramState aF hco (fun _ ↦ L₀) (h1ZeroToBCF α₀ β₀ hαβ.le (F θ)))
    ∃ θStar ∈ admissibleDensity α₀ β₀ V₀, IsMinOn J (admissibleDensity α₀ β₀ V₀) θStar := by
  intro aF hco L₀ J
  have hne : (admissibleDensity α₀ β₀ V₀).Nonempty := ⟨0, by
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure α₀ β₀)] with x hx
      rw [hx]; norm_num
    · have h0 : ∫ x, ((0 : Lp ℝ 2 (intervalMeasure α₀ β₀)) : ℝ → ℝ) x
          ∂intervalMeasure α₀ β₀ = 0 := by
        rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 (intervalMeasure α₀ β₀))]
        simp
      rw [h0]; exact hV₀⟩
  have hnorm_bd : ∀ θ ∈ admissibleDensity α₀ β₀ V₀, ‖θ‖ ≤ √(β₀ - α₀) := fun θ hθ ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, Real.sq_sqrt (sub_nonneg.mpr hαβ.le)]
    have hle : ∫ x, ⟪(θ : ℝ → ℝ) x, (θ : ℝ → ℝ) x⟫_ℝ ∂intervalMeasure α₀ β₀ ≤
        ∫ _x, (1 : ℝ) ∂intervalMeasure α₀ β₀ := by
      refine integral_mono_ae
        (((Lp.memLp θ).integrable_sq).congr (Eventually.of_forall fun x ↦ by
          simp [sq]))
        (integrable_const 1) ?_
      filter_upwards [hθ.1] with x hx
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      nlinarith
    have hvol : ∫ _x, (1 : ℝ) ∂intervalMeasure α₀ β₀ = β₀ - α₀ := by
      simp [intervalMeasure, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ.le)]
    exact hle.trans_eq hvol
  have ha_cont : ∀ ρ₀ : Icc α₀ β₀ →ᵇ ℝ,
      Tendsto (fun ρ ↦ ‖aF ρ - aF ρ₀‖) (𝓝 ρ₀) (𝓝 0) := fun ρ₀ ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let R := ‖ρ₀‖ + 1
    have huc : UniformContinuousOn κ (Icc (-R) R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hκ_cont.continuousOn
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [Metric.ball_mem_nhds ρ₀ (lt_min hδ one_pos)] with ρ hρ
    have hd : ‖ρ - ρ₀‖ < min δ 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hρ
    have hdδ : ‖ρ - ρ₀‖ < δ := hd.trans_le (min_le_left _ _)
    have hd1 : ‖ρ - ρ₀‖ < 1 := hd.trans_le (min_le_right _ _)
    have hsub_eq : aF ρ - aF ρ₀ =
        weightedGradFormOf (const1 α₀) (const1 β₀)
          (fun x ↦ κ (ρ (projIcc α₀ β₀ hαβ.le (coord0L x))) -
            κ (ρ₀ (projIcc α₀ β₀ hαβ.le (coord0L x))))
          (((hκ_cont.comp (ρ.continuous.comp continuous_projIcc)).comp coord0L.continuous).sub
            ((hκ_cont.comp (ρ₀.continuous.comp continuous_projIcc)).comp
              coord0L.continuous)).aestronglyMeasurable
          (half_pos hε).le
          (Eventually.of_forall fun x ↦ by
            let t := projIcc α₀ β₀ hαβ.le (coord0L x)
            have ht0 : ρ₀ t ∈ Icc (-R) R :=
              abs_le.mp (by
                have h := ρ₀.norm_coe_le_norm t
                rw [Real.norm_eq_abs] at h; dsimp [R]; linarith)
            have ht1 : ρ t ∈ Icc (-R) R :=
              abs_le.mp (by
                have h1 := ρ.norm_coe_le_norm t
                have h2 : ‖ρ‖ ≤ ‖ρ - ρ₀‖ + ‖ρ₀‖ := norm_le_norm_sub_add ρ ρ₀
                rw [Real.norm_eq_abs] at h1; dsimp [R]; linarith)
            have hdist : dist (ρ t) (ρ₀ t) < δ := by
              have h := (ρ - ρ₀).norm_coe_le_norm t
              rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] at h
              exact (Real.dist_eq _ _ ▸ h).trans_lt hdδ
            exact (by simpa [Real.dist_eq] using (hmod (ρ t) ht1 (ρ₀ t) ht0 hdist).le)) := by
      ext u v
      rw [_root_.sub_apply, _root_.sub_apply]
      have ha1 : aF ρ u v = weightedGradFormOf (const1 α₀) (const1 β₀)
          (fun x ↦ κ (ρ (projIcc α₀ β₀ hαβ.le (coord0L x))))
          ((hκ_cont.comp (ρ.continuous.comp continuous_projIcc)).comp
            coord0L.continuous).aestronglyMeasurable
          hκ_max (Eventually.of_forall fun _ ↦ hκ_ub _) u v := rfl
      have ha2 : aF ρ₀ u v = weightedGradFormOf (const1 α₀) (const1 β₀)
          (fun x ↦ κ (ρ₀ (projIcc α₀ β₀ hαβ.le (coord0L x))))
          ((hκ_cont.comp (ρ₀.continuous.comp continuous_projIcc)).comp
            coord0L.continuous).aestronglyMeasurable
          hκ_max (Eventually.of_forall fun _ ↦ hκ_ub _) u v := rfl
      have hi1 := integrable_weight_mul_l2
        (w := fun x ↦ κ (ρ (projIcc α₀ β₀ hαβ.le (coord0L x))))
        ((hκ_cont.comp (ρ.continuous.comp continuous_projIcc)).comp
          coord0L.continuous).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hκ_ub _)
        (h1ZeroGrad (const1 α₀) (const1 β₀) 0 u) (h1ZeroGrad (const1 α₀) (const1 β₀) 0 v)
      have hi2 := integrable_weight_mul_l2
        (w := fun x ↦ κ (ρ₀ (projIcc α₀ β₀ hαβ.le (coord0L x))))
        ((hκ_cont.comp (ρ₀.continuous.comp continuous_projIcc)).comp
          coord0L.continuous).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hκ_ub _)
        (h1ZeroGrad (const1 α₀) (const1 β₀) 0 u) (h1ZeroGrad (const1 α₀) (const1 β₀) 0 v)
      rw [ha1, ha2, weightedGradFormOf_apply, weightedGradFormOf_apply, weightedGradFormOf_apply,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, ← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hsub_eq]
    refine (weightedGradFormOf_norm_le (const1 α₀) (const1 β₀) _ _ _ _).trans_lt ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    linarith
  have hJ_cont_rho : Continuous (fun ρ ↦ j (paramState aF hco (fun _ ↦ L₀) ρ)) :=
    hj_cont.comp (continuous_iff_continuousAt.mpr fun ρ₀ ↦
      continuousAt_paramState hco (ha_cont ρ₀) (by simp))
  have hbdd : BddBelow (J '' admissibleDensity α₀ β₀ V₀) := by
    by_contra hnot
    have hseq : ∀ k : ℕ, ∃ θ ∈ admissibleDensity α₀ β₀ V₀, J θ ≤ -(k : ℝ) := fun k ↦ by
      by_contra hall; push Not at hall
      refine hnot ⟨-(k : ℝ), ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩
      exact (hall θ hθ).le
    choose θ hθ_mem hθ_le using hseq
    obtain ⟨φ, θStar, hφ, _, hρ_lim⟩ := filter_weak_to_uniform_subseq α₀ β₀ hαβ F θ
      (Real.sqrt_nonneg _) (fun k ↦ hnorm_bd _ (hθ_mem k))
    have hJ_lim : Tendsto (fun k ↦ J (θ (φ k))) atTop
        (𝓝 (j (paramState aF hco (fun _ ↦ L₀) (h1ZeroToBCF α₀ β₀ hαβ.le (F θStar))))) :=
      hJ_cont_rho.tendsto _ |>.comp hρ_lim
    have hbot : Tendsto (fun k ↦ J (θ (φ k))) atTop atBot :=
      tendsto_atBot_mono (fun k ↦ hθ_le (φ k))
        ((tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)
    exact not_tendsto_nhds_of_tendsto_atBot hbot _ hJ_lim
  let m : ℝ := sInf (J '' admissibleDensity α₀ β₀ V₀)
  have hmin_seq : ∀ k : ℕ, ∃ θ ∈ admissibleDensity α₀ β₀ V₀,
      J θ < m + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hmlt : m < m + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image J) hmlt
    exact ⟨θ, hθ, hlt⟩
  choose θ hθ_mem hθ_lt using hmin_seq
  obtain ⟨φ, θStar, hφ, hweak, hρ_lim⟩ := filter_weak_to_uniform_subseq α₀ β₀ hαβ F θ
    (Real.sqrt_nonneg _) (fun k ↦ hnorm_bd _ (hθ_mem k))
  have hθStar_mem : θStar ∈ admissibleDensity α₀ β₀ V₀ :=
    admissibleDensity_weak_mem α₀ β₀ V₀ (θ ∘ φ) θStar (fun k ↦ hθ_mem (φ k)) hweak
  have hJ_lim : Tendsto (fun k ↦ J (θ (φ k))) atTop (𝓝 (J θStar)) :=
    hJ_cont_rho.tendsto _ |>.comp hρ_lim
  have hupper : Tendsto (fun k : ℕ ↦ m + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 m) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    simpa using ht.const_add m
  have hle_m : J θStar ≤ m := le_of_tendsto_of_tendsto hJ_lim hupper
    (Eventually.of_forall fun k ↦ (hθ_lt (φ k)).le)
  refine ⟨θStar, hθStar_mem, fun θ' hθ' ↦ ?_⟩
  exact hle_m.trans (csInf_le hbdd ⟨θ', hθ', rfl⟩)

end FilteredSIMP1D

end OptimizationDynamics.OptimalControl.ContinuumTopology
