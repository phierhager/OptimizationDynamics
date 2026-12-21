/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev1D
import OptimizationDynamics.OptimalControl.SobolevElliptic

/-!
# 1D weak-* Murat–Tartar `H`-convergence and homogenization relaxation

Completes the homogenization relaxation pillar of roadmap entry `24.15` on `(0, l)`:

1. **Exact flux/state weak Sobolev characterization** (`state1D_is_weak_solution`):
   for any measurable reciprocal conductivity `s : ℝ → ℝ` with `1/β ≤ᵐ s ≤ᵐ 1/α` and load
   `f ∈ L²(0, l)`, constructs `y ∈ BoxH1Zero1D 0 l` with `y(x) = ∫₀ˣ s(t) (c(s) - F(t)) dt`
   and `y' = s * σ_s`, and proves (via Fubini's theorem) that it satisfies the weak
   divergence-form elliptic PDE `∫₀ˡ s⁻¹ y' v' = ∫₀ˡ f v` for all `v ∈ BoxH1Zero1D 0 l`.
2. **1D weak-* `H`-convergence** (`homogenization_1d_h_convergence`):
   if measurable reciprocal conductivities `1/β ≤ᵐ s_k ≤ᵐ 1/α` converge weak-* in
   `L^∞(0, l)` (paired against every `h ∈ L¹(0, l)`) to `s*`, then the harmonic-mean
   limit `a* = s*⁻¹` is the exact `H`-limit: fluxes `σ_k → σ*` uniformly on `[0, l]`,
   states `y_k → y*` uniformly on `[0, l]`, and compliances `compliance1D l s_k f →
   compliance1D l s* f`.
3. **Relaxed composite design attainment** (`exists_optimal_relaxed_homogenized_1d`):
   over all measurable volume fractions `θ ∈ [0, 1]` with `∫₀ˡ θ ≤ V₀`, proves that
   compliance (and any continuous `C([0, l])` state functional) attains its global infimum,
   using Hilbert weak compactness in `L²(0, l)` together with `L²`-in-`L¹` truncation density
   to obtain a genuine measurable `L^∞` weak-* limit `θ*`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SobolevElliptic
open scoped InnerProductSpace ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.OptimalControl.Homogenization1D

variable (l : ℝ) (hl : 0 < l)
include hl

/-- Cumulative load `F(x) = ∫₀ˣ f(t) dt` for `f ∈ L²(0, l)`. -/
def cumLoad (f : Lp ℝ 2 (intervalMeasure 0 l)) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (f : ℝ → ℝ) t

omit hl in
lemma integrableOn_cumLoad (f : Lp ℝ 2 (intervalMeasure 0 l)) :
    IntegrableOn (f : ℝ → ℝ) (Ioo 0 l) volume := (Lp.memLp f).integrable one_le_two

lemma continuousOn_cumLoad (f : Lp ℝ 2 (intervalMeasure 0 l)) :
    ContinuousOn (cumLoad l f) (Icc 0 l) := by
  have h1 : IntegrableOn (f : ℝ → ℝ) (Ioo 0 l) volume := (Lp.memLp f).integrable one_le_two
  have hint : IntegrableOn (f : ℝ → ℝ) (Icc 0 l) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]; exact h1
  have hu : uIcc (0 : ℝ) l = Icc 0 l := uIcc_of_le hl.le
  exact (intervalIntegral.continuousOn_primitive_interval (hu ▸ hint)).mono (by simp [hl.le])

lemma memLp_cumLoad (f : Lp ℝ 2 (intervalMeasure 0 l)) :
    MemLp (cumLoad l f) 2 (intervalMeasure 0 l) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_cumLoad l hl f)
  refine (memLp_const M).mono'
    (((continuousOn_cumLoad l hl f).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

/-- Integration constant `c(s) = (∫₀ˡ s F) / (∫₀ˡ s)` ensuring `y(l) = 0`. -/
def fluxConst (s : ℝ → ℝ) (f : Lp ℝ 2 (intervalMeasure 0 l)) : ℝ :=
  (∫ t in Ioo 0 l, s t * cumLoad l f t) / (∫ t in Ioo 0 l, s t)

/-- Exact 1D flux `σ_s(x) = c(s) - F(x)` of `-(s⁻¹ y')' = f`, `y(0) = y(l) = 0`. -/
def flux1D (s : ℝ → ℝ) (f : Lp ℝ 2 (intervalMeasure 0 l)) (x : ℝ) : ℝ :=
  fluxConst l s f - cumLoad l f x

/-- Exact 1D state `y_s(x) = ∫₀ˣ s(t) (c(s) - F(t)) dt` of `-(s⁻¹ y')' = f`, `y(0) = y(l) = 0`. -/
def state1D (s : ℝ → ℝ) (f : Lp ℝ 2 (intervalMeasure 0 l)) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, s t * flux1D l s f t

/-- Exact 1D compliance `∫₀ˡ s F² - (∫₀ˡ s F)² / (∫₀ˡ s)`. -/
def compliance1D (s : ℝ → ℝ) (f : Lp ℝ 2 (intervalMeasure 0 l)) : ℝ :=
  (∫ t in Ioo 0 l, s t * cumLoad l f t ^ 2) -
    (∫ t in Ioo 0 l, s t * cumLoad l f t) ^ 2 / (∫ t in Ioo 0 l, s t)

/-- Reciprocal conductivity `s(θ) = θ / β + (1 - θ) / α` for a volume fraction `θ ∈ [0, 1]`. -/
def reciprocalCond (α β : ℝ) (θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  θ x / β + (1 - θ x) / α

omit hl in
lemma reciprocalCond_bounds {α β : ℝ} (hα : 0 < α) (_hβ : 0 < β) (hαβ : α ≤ β)
    {θ : ℝ → ℝ} (hθ : ∀ᵐ x ∂intervalMeasure 0 l, 0 ≤ θ x ∧ θ x ≤ 1) :
    (∀ᵐ x ∂intervalMeasure 0 l, 1 / β ≤ reciprocalCond α β θ x) ∧
    (∀ᵐ x ∂intervalMeasure 0 l, reciprocalCond α β θ x ≤ 1 / α) := by
  have hinv : 1 / β ≤ 1 / α := one_div_le_one_div_of_le hα hαβ
  refine ⟨hθ.mono fun x hx ↦ ?_, hθ.mono fun x hx ↦ ?_⟩
  · have h1 : θ x / β + (1 - θ x) / α = 1 / β + (1 - θ x) * (1 / α - 1 / β) := by ring
    dsimp [reciprocalCond]; rw [h1]; nlinarith [hx.2, hinv]
  · have h1 : θ x / β + (1 - θ x) / α = 1 / α - θ x * (1 / α - 1 / β) := by ring
    dsimp [reciprocalCond]; rw [h1]; nlinarith [hx.1, hinv]

lemma integral_reciprocal_pos {α β : ℝ} (_hα : 0 < α) (hβ : 0 < β) (_hαβ : α ≤ β)
    {s : ℝ → ℝ} (hs_m : AEStronglyMeasurable s (intervalMeasure 0 l))
    (hs_lb : ∀ᵐ x ∂intervalMeasure 0 l, 1 / β ≤ s x)
    (hs_ub : ∀ᵐ x ∂intervalMeasure 0 l, s x ≤ 1 / α) :
    l / β ≤ ∫ t in Ioo 0 l, s t := by
  have hs_int : IntegrableOn s (Ioo 0 l) volume := by
    refine (integrable_const (1 / α)).mono' hs_m ?_
    filter_upwards [hs_lb, hs_ub] with x h1 h2
    rw [Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans h1)]; exact h2
  have hle : ∫ _t in Ioo 0 l, (1 / β) ≤ ∫ t in Ioo 0 l, s t :=
    integral_mono_ae (integrable_const (1 / β)) hs_int hs_lb
  have hvol : ∫ _t in Ioo 0 l, (1 / β) = l / β := by
    simp [Measure.real, Real.volume_Ioo, hl.le, div_eq_mul_inv]
  exact hvol.symm.trans_le hle

omit hl in
lemma integrable_fubini_ibp (f : Lp ℝ 2 (intervalMeasure 0 l))
    (g : ℝ → ℝ) (hg_cont : Continuous g) :
    Integrable (fun p : ℝ × ℝ ↦
      if p.1 < p.2 then (f : ℝ → ℝ) p.1 * g p.2 else 0)
      ((intervalMeasure 0 l).prod (intervalMeasure 0 l)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |(f : ℝ → ℝ) p.1| * M)
      ((intervalMeasure 0 l).prod (intervalMeasure 0 l)) :=
    ((Lp.memLp f).integrable one_le_two).abs.mul_prod (integrable_const M)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if p.1 < p.2 then (f : ℝ → ℝ) p.1 * g p.2 else 0)
      ((intervalMeasure 0 l).prod (intervalMeasure 0 l)) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      isOpen_lt continuous_fst continuous_snd |>.measurableSet
    have hfn : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f : ℝ → ℝ) p.1 * g p.2)
        ((intervalMeasure 0 l).prod (intervalMeasure 0 l)) :=
      ((Lp.aestronglyMeasurable f).comp_fst).mul
        ((hg_cont.comp continuous_snd).aestronglyMeasurable)
    have hind : ({p : ℝ × ℝ | p.1 < p.2}.indicator fun p : ℝ × ℝ ↦ (f : ℝ → ℝ) p.1 * g p.2) =
        fun p : ℝ × ℝ ↦ if p.1 < p.2 then (f : ℝ → ℝ) p.1 * g p.2 else 0 := by
      ext p; simp [Set.indicator]
    exact hind ▸ hfn.indicator hset
  refine hdom.mono' hmeas ?_
  have h2 : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure 0 l).prod (intervalMeasure 0 l)),
      p.2 ∈ Ioo 0 l := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h2] with p hp2
  by_cases hlt : p.1 < p.2
  · simp only [hlt, ↓reduceIte, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using hM p.2 (Ioo_subset_Icc_self hp2)) (abs_nonneg _)
  · simp only [hlt, ↓reduceIte, norm_zero]
    exact mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hM p.2 (Ioo_subset_Icc_self hp2)))

/-- Weak integration-by-parts identity `∫₀ˡ f v = -∫₀ˡ F v'` for `f ∈ L²(0, l)` and
`v ∈ BoxH1Zero1D 0 l`, proved via Fubini's theorem. -/
lemma integral_load_mul_val (f : Lp ℝ 2 (intervalMeasure 0 l)) (v : BoxH1Zero1D 0 l) :
    ∫ x in Ioo 0 l, (f : ℝ → ℝ) x * (h1ZeroVal1D 0 l v : ℝ → ℝ) x =
      -(∫ x in Ioo 0 l, cumLoad l f x * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x) := by
  have hcl : IsClosed {w : BoxH1Zero1D 0 l |
      ∫ x in Ioo 0 l, (f : ℝ → ℝ) x * (h1ZeroVal1D 0 l w : ℝ → ℝ) x =
      -(∫ x in Ioo 0 l, cumLoad l f x * (h1ZeroDeriv1D 0 l w : ℝ → ℝ) x)} := by
    let T1 : BoxH1Zero1D 0 l →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ _ f).comp (h1ZeroVal1D 0 l)
    let T2 : BoxH1Zero1D 0 l →L[ℝ] ℝ :=
      -((InnerProductSpace.toDual ℝ _ ((memLp_cumLoad l hl f).toLp _)).comp (h1ZeroDeriv1D 0 l))
    have heq : {w : BoxH1Zero1D 0 l |
        ∫ x in Ioo 0 l, (f : ℝ → ℝ) x * (h1ZeroVal1D 0 l w : ℝ → ℝ) x =
        -(∫ x in Ioo 0 l, cumLoad l f x * (h1ZeroDeriv1D 0 l w : ℝ → ℝ) x)} =
        {w | T1 w = T2 w} := by
      ext w
      have hT1 : T1 w = ∫ x in Ioo 0 l, (f : ℝ → ℝ) x * (h1ZeroVal1D 0 l w : ℝ → ℝ) x := by
        change ⟪f, h1ZeroVal1D 0 l w⟫_ℝ = _
        rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp [RCLike.inner_apply, mul_comm])
      have hT2 : T2 w = -(∫ x in Ioo 0 l, cumLoad l f x * (h1ZeroDeriv1D 0 l w : ℝ → ℝ) x) := by
        change -⟪(memLp_cumLoad l hl f).toLp _, h1ZeroDeriv1D 0 l w⟫_ℝ = _
        rw [L2.inner_def]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [(memLp_cumLoad l hl f).coeFn_toLp] with x hx
        simp [RCLike.inner_apply, hx, mul_comm]
      change _ = _ ↔ T1 w = T2 w
      rw [hT1, hT2]
    rw [heq]; exact isClosed_eq T1.continuous T2.continuous
  refine (denseRange_embedC1cH1Zero (const1 0) (const1 l)).induction_on v hcl fun φ ↦ ?_
  let g : ℝ → ℝ := fun x ↦ partialDeriv 0 φ.1 (pt1D x)
  have hg_cont : Continuous g := by
    have hcd := (c1c_contDiff φ).continuous_fderiv (by decide)
    exact (hcd.comp continuous_pt1D).clm_apply continuous_const
  have hswap := integral_integral_swap (f := fun t x ↦ if t < x then (f : ℝ → ℝ) t * g x else 0)
    (integrable_fubini_ibp l f g hg_cont)
  have hlhs : ∫ t in Ioo 0 l, ∫ x in Ioo 0 l,
        (if t < x then (f : ℝ → ℝ) t * g x else 0) =
      -(∫ t in Ioo 0 l, (f : ℝ → ℝ) t * φ.1 (pt1D t)) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hinner : ∫ x in Ioo 0 l, (if t < x then (f : ℝ → ℝ) t * g x else 0) =
        (f : ℝ → ℝ) t * ∫ x in Ioo t l, g x := by
      have hset : ∫ x in Ioo 0 l, (Ioo t l).indicator (fun x ↦ (f : ℝ → ℝ) t * g x) x =
          ∫ x in Ioo t l, (f : ℝ → ℝ) t * g x := by
        rw [setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_self_of_subset_right (Ioo_subset_Ioo_left ht.1.le)]
      calc ∫ x in Ioo 0 l, (if t < x then (f : ℝ → ℝ) t * g x else 0)
          = ∫ x in Ioo 0 l, (Ioo t l).indicator (fun x ↦ (f : ℝ → ℝ) t * g x) x :=
              setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
                by_cases hlt : t < x <;> simp [hlt, hx.2]
        _ = ∫ x in Ioo t l, (f : ℝ → ℝ) t * g x := hset
        _ = (f : ℝ → ℝ) t * ∫ x in Ioo t l, g x := integral_const_mul _ _
    have hftc : ∫ x in Ioo t l, g x = -φ.1 (pt1D t) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.2.le]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_pt1D_comp (c1c_contDiff φ) x)
        (hg_cont.intervalIntegrable t l)
      have hvanR : φ.1 (pt1D l) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        have hdom := φ.2.2 hm
        have h0 := hdom 0
        exact lt_irrefl l h0.2
      rw [h, hvanR, zero_sub]
    rw [hinner, hftc]; ring
  have hrhs : ∫ x in Ioo 0 l, ∫ t in Ioo 0 l,
        (if t < x then (f : ℝ → ℝ) t * g x else 0) =
      ∫ x in Ioo 0 l, cumLoad l f x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hset : ∫ t in Ioo 0 l, (Ioo 0 x).indicator (fun t ↦ (f : ℝ → ℝ) t * g x) t =
        ∫ t in Ioo 0 x, (f : ℝ → ℝ) t * g x := by
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hx.2.le)]
    calc ∫ t in Ioo 0 l, (if t < x then (f : ℝ → ℝ) t * g x else 0)
        = ∫ t in Ioo 0 l, (Ioo 0 x).indicator (fun t ↦ (f : ℝ → ℝ) t * g x) t := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            by_cases hlt : t < x <;> simp [hlt, ht.1]
      _ = ∫ t in Ioo 0 x, (f : ℝ → ℝ) t * g x := hset
      _ = (∫ t in Ioo 0 x, (f : ℝ → ℝ) t) * g x := integral_mul_const _ _
      _ = cumLoad l f x * g x := by
            rw [cumLoad, intervalIntegral.integral_of_le hx.1.le,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have h1 : ∫ x in Ioo 0 l, (f : ℝ → ℝ) x *
        (h1ZeroVal1D 0 l (embedC1cH1Zero (const1 0) (const1 l) φ) : ℝ → ℝ) x =
      ∫ x in Ioo 0 l, (f : ℝ → ℝ) x * φ.1 (pt1D x) := by
    rw [h1ZeroVal1D_embedC1c]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_interval_of_continuous 0 l
      ((c1c_contDiff φ).continuous.comp continuous_pt1D)).coeFn_toLp] with x hx
    exact congrArg ((f : ℝ → ℝ) x * ·) hx
  have h2 : ∫ x in Ioo 0 l, cumLoad l f x *
        (h1ZeroDeriv1D 0 l (embedC1cH1Zero (const1 0) (const1 l) φ) : ℝ → ℝ) x =
      ∫ x in Ioo 0 l, cumLoad l f x * g x := by
    rw [h1ZeroDeriv1D_embedC1c]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_interval_of_continuous 0 l hg_cont).coeFn_toLp] with x hx
    rw [hx]
  rw [h1, h2]; linarith [hswap, hlhs, hrhs]

/-- **Weak Sobolev PDE equivalence for the 1D homogenization state**:
`state1D l s f` lifts to `y ∈ BoxH1Zero1D 0 l` with weak derivative `y' = s * flux1D`,
and satisfies `∫₀ˡ s(x)⁻¹ y'(x) v'(x) dx = ∫₀ˡ f(x) v(x) dx` for every `v ∈ BoxH1Zero1D 0 l`. -/
@[main_result, folklore]
theorem state1D_is_weak_solution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β)
    {s : ℝ → ℝ} (hs_m : AEStronglyMeasurable s (intervalMeasure 0 l))
    (hs_lb : ∀ᵐ x ∂intervalMeasure 0 l, 1 / β ≤ s x)
    (hs_ub : ∀ᵐ x ∂intervalMeasure 0 l, s x ≤ 1 / α)
    (f : Lp ℝ 2 (intervalMeasure 0 l)) :
    ∃ y : BoxH1Zero1D 0 l,
      (∀ x ∈ Icc 0 l, contRep1D 0 l y x = state1D l s f x) ∧
      ((h1ZeroDeriv1D 0 l y : ℝ → ℝ) =ᵐ[intervalMeasure 0 l] fun x ↦ s x * flux1D l s f x) ∧
      (∀ v : BoxH1Zero1D 0 l,
        ∫ x in Ioo 0 l, (s x)⁻¹ * (h1ZeroDeriv1D 0 l y : ℝ → ℝ) x *
          (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x =
        ∫ x in Ioo 0 l, (f : ℝ → ℝ) x * (h1ZeroVal1D 0 l v : ℝ → ℝ) x) := by
  have hs_pos : 0 < ∫ t in Ioo 0 l, s t :=
    lt_of_lt_of_le (by positivity) (integral_reciprocal_pos l hl hα hβ hαβ hs_m hs_lb hs_ub)
  have hs_mem : ∀ {g : ℝ → ℝ}, MemLp g 2 (intervalMeasure 0 l) →
      MemLp (fun x ↦ s x * g x) 2 (intervalMeasure 0 l) := fun hg ↦ by
    refine (hg.norm.const_mul (1 / α)).mono' (hs_m.mul hg.aestronglyMeasurable) ?_
    filter_upwards [hs_lb, hs_ub] with x h1 h2
    rw [norm_mul, Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans h1)]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hflux_mem : MemLp (flux1D l s f) 2 (intervalMeasure 0 l) :=
    (memLp_const (fluxConst l s f)).sub (memLp_cumLoad l hl f)
  let gLp : Lp ℝ 2 (intervalMeasure 0 l) := (hs_mem hflux_mem).toLp _
  have hzero : ∫ t in Ioo 0 l, (gLp : ℝ → ℝ) t = 0 := by
    have hcongr : ∫ t in Ioo 0 l, (gLp : ℝ → ℝ) t =
        ∫ t in Ioo 0 l, s t * (fluxConst l s f - cumLoad l f t) :=
      integral_congr_ae (hs_mem hflux_mem).coeFn_toLp
    rw [hcongr]
    have hs_int : IntegrableOn s (Ioo 0 l) volume := by
      refine (integrable_const (1 / α)).mono' hs_m ?_
      filter_upwards [hs_lb, hs_ub] with x h1 h2
      rw [Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans h1)]; exact h2
    have hsF_int : IntegrableOn (fun t ↦ s t * cumLoad l f t) (Ioo 0 l) volume :=
      (hs_mem (memLp_cumLoad l hl f)).integrable one_le_two
    have heq : (fun t ↦ s t * (fluxConst l s f - cumLoad l f t)) =
        fun t ↦ fluxConst l s f * s t - s t * cumLoad l f t := funext fun _ ↦ by ring
    rw [heq, integral_sub (hs_int.const_mul _) hsF_int, integral_const_mul, fluxConst]
    field_simp [hs_pos.ne']; ring
  have hzero_ii : ∫ t in (0 : ℝ)..l, (gLp : ℝ → ℝ) t = 0 := by
    rw [intervalIntegral.integral_of_le hl.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hzero
  obtain ⟨y, hy_deriv, hy_cont⟩ := exists_h1Zero_with_deriv 0 l hl gLp hzero_ii
  have hy_da : (h1ZeroDeriv1D 0 l y : ℝ → ℝ) =ᵐ[intervalMeasure 0 l]
      fun x ↦ s x * flux1D l s f x := by
    rw [hy_deriv]
    exact (hs_mem hflux_mem).coeFn_toLp
  have hy_rep : ∀ x ∈ Icc 0 l, contRep1D 0 l y x = state1D l s f x := fun x hx ↦ by
    rw [hy_cont x hx, state1D, intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_of_le hx.1]
    have h1 : ∫ t in Ioc 0 x, (Ioo 0 l).indicator (gLp : ℝ → ℝ) t =
        ∫ t in Ioo 0 x, (Ioo 0 l).indicator (gLp : ℝ → ℝ) t := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have h2 : ∫ t in Ioc 0 x, s t * flux1D l s f t =
        ∫ t in Ioo 0 x, s t * flux1D l s f t := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [h1, h2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
      (hs_mem hflux_mem).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htm
    rw [Set.indicator_of_mem (Ioo_subset_Ioo_right hx.2 htm), ht]
  refine ⟨y, hy_rep, hy_da, fun v ↦ ?_⟩
  have hlhs : ∫ x in Ioo 0 l, (s x)⁻¹ * (h1ZeroDeriv1D 0 l y : ℝ → ℝ) x *
        (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x =
      ∫ x in Ioo 0 l, flux1D l s f x * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hy_da, hs_lb] with x hx hlb
    have hsne : s x ≠ 0 := ne_of_gt ((by positivity : 0 < 1 / β).trans_le hlb)
    rw [hx, inv_mul_cancel_left₀ hsne]
  rw [hlhs, integral_load_mul_val l hl f v]
  have hconst_int : ∫ x in Ioo 0 l, fluxConst l s f * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x = 0 := by
    rw [integral_const_mul]
    have h0 : ∫ x in Ioo 0 l, (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x = contRep1D 0 l v l := by
      have hc : contRep1D 0 l v l = ∫ t in Ioc 0 l,
          (Ioo 0 l).indicator (h1ZeroDeriv1D 0 l v : ℝ → ℝ) t := by
        rw [contRep1D, intervalIntegral.integral_of_le hl.le]
      rw [hc, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      exact (Set.indicator_of_mem ht _).symm
    rw [h0, (contRep1D_boundary 0 l hl v).2, mul_zero]
  have hdiff : ∫ x in Ioo 0 l, flux1D l s f x * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x =
      (∫ x in Ioo 0 l, fluxConst l s f * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x) -
      (∫ x in Ioo 0 l, cumLoad l f x * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x) := by
    have h1 : Integrable (fun x ↦ fluxConst l s f * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x)
        (intervalMeasure 0 l) :=
      ((Lp.memLp (h1ZeroDeriv1D 0 l v)).integrable one_le_two).const_mul (fluxConst l s f)
    have h2 : Integrable (fun x ↦ cumLoad l f x * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x)
        (intervalMeasure 0 l) :=
      (memLp_cumLoad l hl f).integrable_mul (Lp.memLp _)
    have hcongr : ∫ x in Ioo 0 l, flux1D l s f x * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x =
        ∫ x in Ioo 0 l, (fluxConst l s f * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x -
          cumLoad l f x * (h1ZeroDeriv1D 0 l v : ℝ → ℝ) x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [flux1D]; ring)
    exact hcongr.trans (integral_sub h1 h2)
  rw [hdiff, hconst_int, zero_sub]

private lemma state1D_sub_abs_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {s : ℝ → ℝ} (hs_m : AEStronglyMeasurable s (intervalMeasure 0 l))
    (hs_lb : ∀ᵐ x ∂intervalMeasure 0 l, 1 / β ≤ s x)
    (hs_ub : ∀ᵐ x ∂intervalMeasure 0 l, s x ≤ 1 / α)
    (f : Lp ℝ 2 (intervalMeasure 0 l)) {MF C : ℝ}
    (hMF : ∀ t ∈ Icc 0 l, ‖cumLoad l f t‖ ≤ MF) (hC : |fluxConst l s f| ≤ C)
    {x y : ℝ} (hx : x ∈ Icc 0 l) (hy : y ∈ Icc 0 l) :
    |state1D l s f x - state1D l s f y| ≤ (1 / α) * (C + MF) * |x - y| := by
  let K : ℝ := (1 / α) * (C + MF)
  have hK_nn : 0 ≤ K := by
    have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF 0 (left_mem_Icc.mpr hl.le))
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans hC
    positivity
  have hae_bd : ∀ᵐ t ∂intervalMeasure 0 l, ‖s t * flux1D l s f t‖ ≤ K := by
    filter_upwards [hs_lb, hs_ub, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    rw [norm_mul, Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans h1),
      Real.norm_eq_abs, flux1D]
    refine mul_le_mul h2 ?_ (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans (add_le_add hC
      (by simpa [Real.norm_eq_abs] using hMF t (Ioo_subset_Icc_self ht)))
  have hint_sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ l →
      |state1D l s f v - state1D l s f u| ≤ K * (v - u) := fun {u v} hu huv hvl ↦ by
    have hi1 : IntegrableOn (fun t ↦ s t * flux1D l s f t) (Ioo 0 u) volume :=
      (integrableOn_const (by simp [Real.volume_Ioo])).mono'
        ((hs_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (huv.trans hvl))
            le_rfl)).mul
          (((continuousOn_const.sub ((continuousOn_cumLoad l hl f).mono
            (Icc_subset_Icc_right (huv.trans hvl)))).mono
            Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (huv.trans hvl)) hae_bd)
    have hi2 : IntegrableOn (fun t ↦ s t * flux1D l s f t) (Ioo u v) volume :=
      (integrableOn_const (by simp [Real.volume_Ioo])).mono'
        ((hs_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hu hvl) le_rfl)).mul
          (((continuousOn_const.sub ((continuousOn_cumLoad l hl f).mono
            (Icc_subset_Icc hu hvl))).mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo))
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hu hvl) hae_bd)
    have hsplit : state1D l s f v - state1D l s f u =
        ∫ t in Ioo u v, s t * flux1D l s f t := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mpr hi1
      have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr hi2
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have heq : state1D l s f v - state1D l s f u =
          ∫ t in u..v, s t * flux1D l s f t := by
        dsimp [state1D]; linarith
      rw [heq, intervalIntegral.integral_of_le huv, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [hsplit]
    calc |∫ t in Ioo u v, s t * flux1D l s f t|
        = ‖∫ t in Ioo u v, s t * flux1D l s f t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioo u v, ‖s t * flux1D l s f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Ioo u v, K :=
            integral_mono_ae hi2.norm (integrable_const K)
              (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hu hvl) hae_bd)
      _ = K * (v - u) := by
            simp [Measure.real, Real.volume_Ioo, huv, mul_comm]
  cases le_total y x with
  | inl hyx =>
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hint_sub hy.1 hyx hx.2
  | inr hxy =>
    rw [abs_sub_comm (state1D l s f x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hint_sub hx.1 hxy hy.2

/-- **1D weak-* Murat–Tartar `H`-convergence theorem**:
if bounded reciprocal conductivities `1/β ≤ᵐ s_k ≤ᵐ 1/α` converge weak-* in `L^∞(0, l)`
(paired against every `h ∈ L¹(0, l)`) to `s*`, then fluxes `σ_k → σ*` uniformly on `[0, l]`,
states `y_k → y*` uniformly on `[0, l]`, and compliances `compliance1D l s_k f →
compliance1D l s* f`. -/
@[main_result, folklore]
theorem homogenization_1d_h_convergence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β)
    (s : ℕ → ℝ → ℝ) (sStar : ℝ → ℝ)
    (hs_m : ∀ k, AEStronglyMeasurable (s k) (intervalMeasure 0 l))
    (hsStar_m : AEStronglyMeasurable sStar (intervalMeasure 0 l))
    (hs_lb : ∀ k, ∀ᵐ x ∂intervalMeasure 0 l, 1 / β ≤ s k x)
    (hs_ub : ∀ k, ∀ᵐ x ∂intervalMeasure 0 l, s k x ≤ 1 / α)
    (hsStar_lb : ∀ᵐ x ∂intervalMeasure 0 l, 1 / β ≤ sStar x)
    (hsStar_ub : ∀ᵐ x ∂intervalMeasure 0 l, sStar x ≤ 1 / α)
    (hwstar : ∀ h : ℝ → ℝ, IntegrableOn h (Ioo 0 l) volume →
      Tendsto (fun k ↦ ∫ t in Ioo 0 l, s k t * h t) atTop
        (𝓝 (∫ t in Ioo 0 l, sStar t * h t)))
    (f : Lp ℝ 2 (intervalMeasure 0 l)) :
    Tendsto (fun k ↦ fluxConst l (s k) f) atTop (𝓝 (fluxConst l sStar f)) ∧
    TendstoUniformlyOn (fun k ↦ flux1D l (s k) f) (flux1D l sStar f) atTop (Icc 0 l) ∧
    TendstoUniformlyOn (fun k ↦ state1D l (s k) f) (state1D l sStar f) atTop (Icc 0 l) ∧
    Tendsto (fun k ↦ compliance1D l (s k) f) atTop (𝓝 (compliance1D l sStar f)) := by
  have h1 : Tendsto (fun k ↦ ∫ t in Ioo 0 l, s k t) atTop (𝓝 (∫ t in Ioo 0 l, sStar t)) := by
    simpa using hwstar (fun _ ↦ 1) (integrable_const 1)
  have hF_int : IntegrableOn (cumLoad l f) (Ioo 0 l) volume :=
    (memLp_cumLoad l hl f).integrable one_le_two
  have hF2_int : IntegrableOn (fun t ↦ cumLoad l f t ^ 2) (Ioo 0 l) volume :=
    (memLp_cumLoad l hl f).integrable_sq
  have h2 := hwstar (cumLoad l f) hF_int
  have h3 := hwstar (fun t ↦ cumLoad l f t ^ 2) hF2_int
  have hden_pos : 0 < ∫ t in Ioo 0 l, sStar t :=
    lt_of_lt_of_le (by positivity)
      (integral_reciprocal_pos l hl hα hβ hαβ hsStar_m hsStar_lb hsStar_ub)
  have hc_lim : Tendsto (fun k ↦ fluxConst l (s k) f) atTop (𝓝 (fluxConst l sStar f)) :=
    h2.div h1 hden_pos.ne'
  have hflux_unif : TendstoUniformlyOn (fun k ↦ flux1D l (s k) f)
      (flux1D l sStar f) atTop (Icc 0 l) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hc_lim ε hε] with k hk x _
    rw [Real.dist_eq] at hk ⊢
    dsimp [flux1D]
    simpa [sub_sub_sub_cancel_right, abs_sub_comm] using hk
  have hstate_unif : TendstoUniformlyOn (fun k ↦ state1D l (s k) f)
      (state1D l sStar f) atTop (Icc 0 l) := by
    obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_cumLoad l hl f)
    have hsplit : ∀ (q : ℝ → ℝ) (hq_m : AEStronglyMeasurable q (intervalMeasure 0 l))
        (hq_lb : ∀ᵐ x ∂intervalMeasure 0 l, 1 / β ≤ q x)
        (hq_ub : ∀ᵐ x ∂intervalMeasure 0 l, q x ≤ 1 / α)
        {x : ℝ} (hx : x ∈ Icc 0 l),
        state1D l q f x =
          fluxConst l q f * (∫ t in Ioo 0 l, q t * (Ioo 0 x).indicator (fun _ ↦ 1) t) -
          (∫ t in Ioo 0 l, q t * (Ioo 0 x).indicator (cumLoad l f) t) :=
      fun q hq_m hq_lb hq_ub {x} hx ↦ by
        rw [state1D, intervalIntegral.integral_of_le hx.1,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have heq1 : ∫ t in Ioo 0 l, q t * (Ioo 0 x).indicator (fun _ ↦ 1) t =
            ∫ t in Ioo 0 x, q t := by
          have : (fun t ↦ q t * (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) t) =
              (Ioo 0 x).indicator q := by
            ext t; by_cases ht : t ∈ Ioo 0 x <;> simp [ht]
          rw [this, setIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hx.2)]
        have heq2 : ∫ t in Ioo 0 l, q t * (Ioo 0 x).indicator (cumLoad l f) t =
            ∫ t in Ioo 0 x, q t * cumLoad l f t := by
          have : (fun t ↦ q t * (Ioo 0 x).indicator (cumLoad l f) t) =
              (Ioo 0 x).indicator (fun t ↦ q t * cumLoad l f t) := by
            ext t; by_cases ht : t ∈ Ioo 0 x <;> simp [ht]
          rw [this, setIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hx.2)]
        rw [heq1, heq2, ← integral_const_mul]
        have hq_int : IntegrableOn q (Ioo 0 x) volume :=
          (integrableOn_const (C := 1 / α) (by simp [Real.volume_Ioo])).mono'
            (hq_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2) le_rfl))
            (by filter_upwards [ae_restrict_of_ae_restrict_of_subset
                  (Ioo_subset_Ioo_right hx.2) hq_lb,
                ae_restrict_of_ae_restrict_of_subset
                  (Ioo_subset_Ioo_right hx.2) hq_ub] with t ht1 ht2
                rw [Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans ht1)]; exact ht2)
        have hqF_int : IntegrableOn (fun t ↦ q t * cumLoad l f t) (Ioo 0 x) volume :=
          (integrableOn_const (C := (1 / α) * MF) (by simp [Real.volume_Ioo])).mono'
            ((hq_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2) le_rfl)).mul
              (((continuousOn_cumLoad l hl f).mono
                (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))).aestronglyMeasurable
                measurableSet_Ioo))
            (by filter_upwards [ae_restrict_of_ae_restrict_of_subset
                  (Ioo_subset_Ioo_right hx.2) hq_lb,
                ae_restrict_of_ae_restrict_of_subset
                  (Ioo_subset_Ioo_right hx.2) hq_ub,
                ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht
                rw [norm_mul, Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans ht1)]
                exact mul_le_mul ht2 (hMF t ⟨ht.1.le, ht.2.le.trans hx.2⟩)
                  (norm_nonneg _) (by positivity))
        rw [← integral_sub (hq_int.const_mul _) hqF_int]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ by simp [flux1D]; ring)
    have hpt_lim : ∀ x ∈ Icc 0 l,
        Tendsto (fun k ↦ state1D l (s k) f x) atTop (𝓝 (state1D l sStar f x)) := fun x hx ↦ by
      have hi1 := hwstar ((Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)))
        ((integrable_const 1).indicator measurableSet_Ioo)
      have hi2 := hwstar ((Ioo 0 x).indicator (cumLoad l f))
        (hF_int.indicator measurableSet_Ioo)
      simp_rw [hsplit (s _) (hs_m _) (hs_lb _) (hs_ub _) hx,
        hsplit sStar hsStar_m hsStar_lb hsStar_ub hx]
      exact (hc_lim.mul hi1).sub hi2
    have hc_bd : ∀ᶠ k in atTop, |fluxConst l (s k) f| ≤ |fluxConst l sStar f| + 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hc_lim 1 one_pos] with k hk
      rw [Real.dist_eq] at hk
      linarith [abs_sub_abs_le_abs_sub (fluxConst l (s k) f) (fluxConst l sStar f)]
    let K_lip : ℝ := (1 / α) * (|fluxConst l sStar f| + 1 + MF)
    have hlip_ev : ∀ᶠ k in atTop, ∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l,
        |state1D l (s k) f x - state1D l (s k) f y| ≤ K_lip * |x - y| := by
      filter_upwards [hc_bd] with k hck x hx y hy
      exact state1D_sub_abs_le l hl hα hβ (hs_m k) (hs_lb k) (hs_ub k) f hMF hck hx hy
    have hlipS : ∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l,
        |state1D l sStar f x - state1D l sStar f y| ≤ K_lip * |x - y| := fun x hx y hy ↦
      state1D_sub_abs_le l hl hα hβ hsStar_m hsStar_lb hsStar_ub f hMF (by linarith) hx hy
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / (3 * (K_lip + 1))
    have hδ : 0 < δ := by
      have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF 0 (left_mem_Icc.mpr hl.le))
      have hK_nn : 0 ≤ K_lip := by positivity
      positivity
    have hK_nn : 0 ≤ K_lip := by
      have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF 0 (left_mem_Icc.mpr hl.le))
      positivity
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (c := fun y : ℝ ↦ Metric.ball y δ) (fun y _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hδ⟩)
    have ht_ev : ∀ᶠ k in atTop, ∀ y ∈ t, |state1D l (s k) f y - state1D l sStar f y| < ε / 3 := by
      have hev := (Filter.eventually_all_finset ht_fin.toFinset).mpr fun y hy ↦ by
        have hyI : y ∈ Icc 0 l := ht_sub (ht_fin.mem_toFinset.mp hy)
        filter_upwards [Metric.tendsto_nhds.mp (hpt_lim y hyI) (ε / 3) (by positivity)] with k hk
        simpa [Real.dist_eq] using hk
      exact hev.mono fun k hk y hy ↦ hk y (ht_fin.mem_toFinset.mpr hy)
    filter_upwards [hlip_ev, ht_ev] with k hlk htk x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
    have hyI : y ∈ Icc 0 l := ht_sub hy
    have hdist : |x - y| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hxy
    have hkl : |state1D l (s k) f x - state1D l (s k) f y| < ε / 3 := by
      calc |state1D l (s k) f x - state1D l (s k) f y|
          ≤ K_lip * |x - y| := hlk x hx y hyI
        _ ≤ K_lip * δ := mul_le_mul_of_nonneg_left hdist.le hK_nn
        _ < (K_lip + 1) * δ := by nlinarith
        _ = ε / 3 := by dsimp [δ]; field_simp
    have hsl : |state1D l sStar f y - state1D l sStar f x| < ε / 3 := by
      rw [abs_sub_comm]
      calc |state1D l sStar f x - state1D l sStar f y|
          ≤ K_lip * |x - y| := hlipS x hx y hyI
        _ ≤ K_lip * δ := mul_le_mul_of_nonneg_left hdist.le hK_nn
        _ < (K_lip + 1) * δ := by nlinarith
        _ = ε / 3 := by dsimp [δ]; field_simp
    have hmid := htk y hy
    rw [Real.dist_eq, abs_sub_comm]
    linarith [abs_sub_le (state1D l (s k) f x) (state1D l (s k) f y) (state1D l sStar f x),
      abs_sub_le (state1D l (s k) f y) (state1D l sStar f y) (state1D l sStar f x)]
  have hcomp_lim : Tendsto (fun k ↦ compliance1D l (s k) f) atTop
      (𝓝 (compliance1D l sStar f)) :=
    h3.sub ((h2.pow 2).div h1 hden_pos.ne')
  exact ⟨hc_lim, hflux_unif, hstate_unif, hcomp_lim⟩

/-- Admissible relaxed volume fractions `θ ∈ L²(0, l)` with `0 ≤ᵐ θ ≤ᵐ 1` and `∫₀ˡ θ ≤ V₀`. -/
def relaxedDesigns (V₀ : ℝ) : Set (Lp ℝ 2 (intervalMeasure 0 l)) :=
  {θ | (∀ᵐ x ∂intervalMeasure 0 l, 0 ≤ (θ : ℝ → ℝ) x ∧ (θ : ℝ → ℝ) x ≤ 1) ∧
    ∫ x in Ioo 0 l, (θ : ℝ → ℝ) x ≤ V₀}

omit hl in
/-- Weak-`L²` convergence of uniformly `[0, 1]`-bounded functions implies genuine weak-* `L^∞`
convergence against every `h ∈ L¹(0, l)` by truncation density. -/
lemma weak_l2_to_weak_star_l1
    (θ : ℕ → Lp ℝ 2 (intervalMeasure 0 l)) (θStar : Lp ℝ 2 (intervalMeasure 0 l))
    (hθ_b : ∀ k, ∀ᵐ x ∂intervalMeasure 0 l, 0 ≤ (θ k : ℝ → ℝ) x ∧ (θ k : ℝ → ℝ) x ≤ 1)
    (hθStar_b : ∀ᵐ x ∂intervalMeasure 0 l, 0 ≤ (θStar : ℝ → ℝ) x ∧ (θStar : ℝ → ℝ) x ≤ 1)
    (hweak : ∀ w : Lp ℝ 2 (intervalMeasure 0 l),
      Tendsto (fun k ↦ ⟪θ k, w⟫_ℝ) atTop (𝓝 ⟪θStar, w⟫_ℝ))
    (h : ℝ → ℝ) (hh : IntegrableOn h (Ioo 0 l) volume) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 l, (θ k : ℝ → ℝ) t * h t) atTop
      (𝓝 (∫ t in Ioo 0 l, (θStar : ℝ → ℝ) t * h t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let trunc : ℕ → ℝ → ℝ := fun M x ↦ max (-(M : ℝ)) (min (M : ℝ) (h x))
  have htrunc_mem : ∀ M : ℕ, MemLp (trunc M) 2 (intervalMeasure 0 l) := fun M ↦ by
    have hm : AEStronglyMeasurable (trunc M) (intervalMeasure 0 l) :=
      aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hh.aestronglyMeasurable)
    refine (memLp_const (M : ℝ)).mono' hm ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have htrunc_lim : Tendsto (fun M : ℕ ↦ ∫ t in Ioo 0 l, |h t - trunc M t|) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence
      (F := fun M t ↦ |h t - trunc M t|) (f := fun _ ↦ (0 : ℝ))
      (bound := fun t ↦ |h t|) (μ := intervalMeasure 0 l)
      (fun M ↦ (hh.sub ((htrunc_mem M).integrable one_le_two)).abs.aestronglyMeasurable)
      hh.abs
      (fun M ↦ Eventually.of_forall fun t ↦ by
        have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        dsimp [trunc]
        cases le_total (h t) (-(M : ℝ)) with
        | inl h1 =>
          rw [min_eq_right (by linarith), max_eq_left h1,
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        | inr h1 =>
          cases le_total (h t) (M : ℝ) with
          | inl h2 => rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg _
          | inr h2 =>
            rw [min_eq_left h2, max_eq_right (by linarith),
              abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith)
      (Eventually.of_forall fun t ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge |h t|
        refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
        have hle : |h t| ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast hM)
        have hI := abs_le.mp hle
        dsimp [trunc]; rw [min_eq_right hI.2, max_eq_right hI.1, sub_self, abs_zero])
    simpa using ht
  obtain ⟨M, hM_lt⟩ := (htrunc_lim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  let wM : Lp ℝ 2 (intervalMeasure 0 l) := (htrunc_mem M).toLp (trunc M)
  have hw_eq : ∀ q : Lp ℝ 2 (intervalMeasure 0 l),
      ⟪q, wM⟫_ℝ = ∫ t in Ioo 0 l, (q : ℝ → ℝ) t * trunc M t := fun q ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(htrunc_mem M).coeFn_toLp] with t ht
    change ⟪(q : ℝ → ℝ) t, ((htrunc_mem M).toLp (trunc M) : ℝ → ℝ) t⟫_ℝ = _
    rw [ht, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hdiff_bd : ∀ q : Lp ℝ 2 (intervalMeasure 0 l),
      (∀ᵐ t ∂intervalMeasure 0 l, 0 ≤ (q : ℝ → ℝ) t ∧ (q : ℝ → ℝ) t ≤ 1) →
      |(∫ t in Ioo 0 l, (q : ℝ → ℝ) t * h t) - ⟪q, wM⟫_ℝ| ≤
        ∫ t in Ioo 0 l, |h t - trunc M t| := fun q hq ↦ by
    rw [hw_eq]
    have hi1 : IntegrableOn (fun t ↦ (q : ℝ → ℝ) t * h t) (Ioo 0 l) volume := by
      refine hh.norm.mono' ((Lp.aestronglyMeasurable q).mul hh.aestronglyMeasurable) ?_
      filter_upwards [hq] with t ht
      rw [norm_mul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hi2 : IntegrableOn (fun t ↦ (q : ℝ → ℝ) t * trunc M t) (Ioo 0 l) volume :=
      (Lp.memLp q).integrable_mul (htrunc_mem M)
    rw [← integral_sub hi1 hi2]
    calc |∫ t in Ioo 0 l, ((q : ℝ → ℝ) t * h t - (q : ℝ → ℝ) t * trunc M t)|
        = ‖∫ t in Ioo 0 l, (q : ℝ → ℝ) t * (h t - trunc M t)‖ := by
            rw [Real.norm_eq_abs]; congr 1
            exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
      _ ≤ ∫ t in Ioo 0 l, ‖(q : ℝ → ℝ) t * (h t - trunc M t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo 0 l, |h t - trunc M t| := by
            refine integral_mono_ae ?_ (hh.sub ((htrunc_mem M).integrable one_le_two)).abs ?_
            · exact (hi1.sub hi2).norm.congr (Eventually.of_forall fun t ↦ by
                change ‖(q : ℝ → ℝ) t * h t - (q : ℝ → ℝ) t * trunc M t‖ = _
                congr 1; ring)
            · filter_upwards [hq] with t ht
              rw [norm_mul, Real.norm_of_nonneg ht.1, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  filter_upwards [Metric.tendsto_nhds.mp (hweak wM) (ε / 3) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have h1 := hdiff_bd (θ k) (hθ_b k)
  have h2 := hdiff_bd θStar hθStar_b
  linarith [abs_sub_le (∫ t in Ioo 0 l, (θ k : ℝ → ℝ) t * h t) ⟪θ k, wM⟫_ℝ
      (∫ t in Ioo 0 l, (θStar : ℝ → ℝ) t * h t),
    abs_sub_le ⟪θ k, wM⟫_ℝ ⟪θStar, wM⟫_ℝ (∫ t in Ioo 0 l, (θStar : ℝ → ℝ) t * h t),
    abs_sub_comm ⟪θStar, wM⟫_ℝ (∫ t in Ioo 0 l, (θStar : ℝ → ℝ) t * h t)]

/-- **Existence of an optimal relaxed homogenized 1D topology design**:
for any two positive phases `0 < α ≤ β`, volume budget `V₀ ≥ 0`, and load `f ∈ L²(0, l)`,
the homogenized compliance `θ ↦ compliance1D l (reciprocalCond α β θ) f` attains its global
minimum over all measurable relaxed volume fractions `θ ∈ [0, 1]` with `∫₀ˡ θ ≤ V₀`. -/
@[main_result, folklore]
theorem exists_optimal_relaxed_homogenized_1d {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β)
    {V₀ : ℝ} (hV₀ : 0 ≤ V₀) (f : Lp ℝ 2 (intervalMeasure 0 l)) :
    ∃ θStar ∈ relaxedDesigns l V₀,
      IsMinOn (fun θ : Lp ℝ 2 (intervalMeasure 0 l) ↦
        compliance1D l (reciprocalCond α β θ) f) (relaxedDesigns l V₀) θStar := by
  let J : Lp ℝ 2 (intervalMeasure 0 l) → ℝ := fun θ ↦ compliance1D l (reciprocalCond α β θ) f
  have hne : (relaxedDesigns l V₀).Nonempty := ⟨0, by
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 0 l)] with x hx
      rw [hx]; norm_num
    · have hz : ∫ x in Ioo 0 l, ((0 : Lp ℝ 2 (intervalMeasure 0 l)) : ℝ → ℝ) x = 0 := by
        rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 (intervalMeasure 0 l))]; simp
      linarith⟩
  have hnonneg : ∀ θ ∈ relaxedDesigns l V₀, 0 ≤ J θ := fun θ hθ ↦ by
    let s := reciprocalCond α β θ
    have hs_m : AEStronglyMeasurable s (intervalMeasure 0 l) :=
      (((Lp.aestronglyMeasurable θ).const_mul β⁻¹).add
        (((aestronglyMeasurable_const (b := (1 : ℝ))).sub
          (Lp.aestronglyMeasurable θ)).const_mul α⁻¹)).congr
        (Eventually.of_forall fun x ↦ by dsimp [s, reciprocalCond]; ring)
    obtain ⟨hs_lb, hs_ub⟩ := reciprocalCond_bounds l hα hβ hαβ hθ.1
    have hden_pos : 0 < ∫ t in Ioo 0 l, s t :=
      lt_of_lt_of_le (by positivity) (integral_reciprocal_pos l hl hα hβ hαβ hs_m hs_lb hs_ub)
    have hs_int : IntegrableOn s (Ioo 0 l) volume := by
      refine (integrable_const (1 / α)).mono' hs_m ?_
      filter_upwards [hs_lb, hs_ub] with t h1 h2
      rw [Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans h1)]; exact h2
    have hF_m := memLp_cumLoad l hl f
    have hsF_int : IntegrableOn (fun t ↦ s t * cumLoad l f t) (Ioo 0 l) volume :=
      ((hF_m.integrable one_le_two).norm.const_mul (1 / α)).mono'
        (hs_m.mul hF_m.aestronglyMeasurable)
        (by filter_upwards [hs_lb, hs_ub] with t h1 h2
            rw [norm_mul, Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans h1)]
            exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hsF2_int : IntegrableOn (fun t ↦ s t * cumLoad l f t ^ 2) (Ioo 0 l) volume :=
      (hF_m.integrable_sq.const_mul (1 / α)).mono' (hs_m.mul (hF_m.aestronglyMeasurable.pow 2))
        (by filter_upwards [hs_lb, hs_ub] with t h1 h2
            rw [norm_mul, Real.norm_of_nonneg ((by positivity : 0 ≤ 1 / β).trans h1),
              Real.norm_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    let c := fluxConst l s f
    have hsq_nn : 0 ≤ ∫ t in Ioo 0 l, s t * (cumLoad l f t - c) ^ 2 :=
      integral_nonneg_of_ae (hs_lb.mono fun t ht ↦
        mul_nonneg ((by positivity : 0 ≤ 1 / β).trans ht) (sq_nonneg _))
    have hexpand : ∫ t in Ioo 0 l, s t * (cumLoad l f t - c) ^ 2 = J θ := by
      have h12 : ∫ t in Ioo 0 l, (s t * cumLoad l f t ^ 2 - (2 * c) * (s t * cumLoad l f t)) =
          (∫ t in Ioo 0 l, s t * cumLoad l f t ^ 2) -
          (2 * c) * (∫ t in Ioo 0 l, s t * cumLoad l f t) := by
        rw [integral_sub hsF2_int (hsF_int.const_mul _), integral_const_mul]
      have h123 : ∫ t in Ioo 0 l,
            ((s t * cumLoad l f t ^ 2 - (2 * c) * (s t * cumLoad l f t)) + c ^ 2 * s t) =
          (∫ t in Ioo 0 l, (s t * cumLoad l f t ^ 2 - (2 * c) * (s t * cumLoad l f t))) +
          c ^ 2 * (∫ t in Ioo 0 l, s t) := by
        have hsub_i : Integrable (fun t ↦ s t * cumLoad l f t ^ 2 -
            (2 * c) * (s t * cumLoad l f t)) (intervalMeasure 0 l) :=
          hsF2_int.sub (hsF_int.const_mul (2 * c))
        rw [integral_add hsub_i (hs_int.const_mul (c ^ 2)), integral_const_mul]
      have heq : (fun t ↦ s t * (cumLoad l f t - c) ^ 2) =
          fun t ↦ (s t * cumLoad l f t ^ 2 - (2 * c) * (s t * cumLoad l f t)) +
            c ^ 2 * s t := funext fun _ ↦ by ring
      rw [heq, h123, h12]
      change _ = (∫ t in Ioo 0 l, s t * cumLoad l f t ^ 2) -
        (∫ t in Ioo 0 l, s t * cumLoad l f t) ^ 2 / (∫ t in Ioo 0 l, s t)
      dsimp [c, fluxConst]
      field_simp [hden_pos.ne']; ring
    linarith
  have hbdd : BddBelow (J '' relaxedDesigns l V₀) := ⟨0, fun _ ⟨θ, hθ, h⟩ ↦ h ▸ hnonneg θ hθ⟩
  let m : ℝ := sInf (J '' relaxedDesigns l V₀)
  have hmin_seq : ∀ k : ℕ, ∃ θ ∈ relaxedDesigns l V₀, J θ < m + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨y, ⟨θ, hθ, h⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image J)
      (b := m + 1 / ((k : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact ⟨θ, hθ, h.symm ▸ hlt⟩
  choose θ hθ_mem hθ_lt using hmin_seq
  have hnorm_bd : ∀ k, ‖θ k‖ ≤ √l := fun k ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, Real.sq_sqrt hl.le]
    have hle : ∫ x in Ioo 0 l, ⟪(θ k : ℝ → ℝ) x, (θ k : ℝ → ℝ) x⟫_ℝ ≤
        ∫ _x in Ioo 0 l, (1 : ℝ) := by
      refine integral_mono_ae
        (((Lp.memLp (θ k)).integrable_sq).congr (Eventually.of_forall fun _ ↦ by simp [sq]))
        (integrable_const 1) ?_
      filter_upwards [(hθ_mem k).1] with x hx
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]; nlinarith
    exact hle.trans_eq (by simp [Measure.real, Real.volume_Ioo, hl.le])
  obtain ⟨φ, θStar, hφ, _, hweak⟩ :=
    hilbert_bounded_weak_seq_compact θ (Real.sqrt_nonneg _) hnorm_bd
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (intervalMeasure 0 l) := memLp_const 1
  have hind_mem (s : Set ℝ) (hs : MeasurableSet s) :
      MemLp (s.indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (intervalMeasure 0 l) := h1_mem.indicator hs
  have hset_eq (q : Lp ℝ 2 (intervalMeasure 0 l)) (s : Set ℝ) (hs : MeasurableSet s) :
      ⟪q, (hind_mem s hs).toLp _⟫_ℝ = ∫ x in s, (q : ℝ → ℝ) x ∂intervalMeasure 0 l := by
    rw [L2.inner_def, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [(hind_mem s hs).coeFn_toLp] with x hx
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hθStar_mem : θStar ∈ relaxedDesigns l V₀ := by
    refine ⟨?_, ?_⟩
    · have hlo : (0 : ℝ → ℝ) ≤ᵐ[intervalMeasure 0 l] (θStar : ℝ → ℝ) :=
        ae_le_of_forall_setIntegral_le (integrable_zero _ _ _)
          ((Lp.memLp θStar).integrable one_le_two)
          fun s hs _ ↦ by
            have hlim := ge_of_tendsto (hweak ((hind_mem s hs).toLp _)) (Eventually.of_forall
              fun k ↦ by
                rw [hset_eq _ s hs]
                exact setIntegral_nonneg_of_ae ((hθ_mem (φ k)).1.mono fun x hx ↦ hx.1))
            rw [hset_eq _ s hs] at hlim; simpa using hlim
      have hhi : (θStar : ℝ → ℝ) ≤ᵐ[intervalMeasure 0 l] (fun _ : ℝ ↦ (1 : ℝ)) :=
        ae_le_of_forall_setIntegral_le ((Lp.memLp θStar).integrable one_le_two) (integrable_const 1)
          fun s hs _ ↦ by
            have hlim := le_of_tendsto (hweak ((hind_mem s hs).toLp _)) (Eventually.of_forall
              fun k ↦ by
                rw [hset_eq _ s hs]
                exact setIntegral_mono_ae_restrict ((Lp.memLp _).integrable one_le_two).integrableOn
                  (integrable_const 1).integrableOn
                  (ae_restrict_of_ae ((hθ_mem (φ k)).1.mono fun x hx ↦ hx.2)))
            rwa [hset_eq _ s hs] at hlim
      filter_upwards [hlo, hhi] with x h1 h2; exact ⟨h1, h2⟩
    · have hlim := le_of_tendsto (hweak ((hind_mem univ MeasurableSet.univ).toLp _))
        (Eventually.of_forall fun k ↦ by
          rw [hset_eq _ univ MeasurableSet.univ, setIntegral_univ]; exact (hθ_mem (φ k)).2)
      rwa [hset_eq _ univ MeasurableSet.univ, setIntegral_univ] at hlim
  have hwstar_θ := weak_l2_to_weak_star_l1 l (θ ∘ φ) θStar
    (fun k ↦ (hθ_mem (φ k)).1) hθStar_mem.1 hweak
  have hwstar_s : ∀ h : ℝ → ℝ, IntegrableOn h (Ioo 0 l) volume →
      Tendsto (fun k ↦ ∫ t in Ioo 0 l, reciprocalCond α β (θ (φ k)) t * h t) atTop
        (𝓝 (∫ t in Ioo 0 l, reciprocalCond α β θStar t * h t)) := fun h hh ↦ by
    have hsplit_s : ∀ q : Lp ℝ 2 (intervalMeasure 0 l),
        (∀ᵐ x ∂intervalMeasure 0 l, 0 ≤ (q : ℝ → ℝ) x ∧ (q : ℝ → ℝ) x ≤ 1) →
        ∫ t in Ioo 0 l, reciprocalCond α β q t * h t =
          (1 / β - 1 / α) * (∫ t in Ioo 0 l, (q : ℝ → ℝ) t * h t) +
          (1 / α) * (∫ t in Ioo 0 l, h t) := fun q hq ↦ by
      have hqh : IntegrableOn (fun t ↦ (q : ℝ → ℝ) t * h t) (Ioo 0 l) volume := by
        refine hh.norm.mono' ((Lp.aestronglyMeasurable q).mul hh.aestronglyMeasurable) ?_
        filter_upwards [hq] with t ht
        rw [norm_mul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hqh.const_mul _) (hh.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp [reciprocalCond]; ring)
    simp_rw [show ∀ k : ℕ, ∫ t in Ioo 0 l, reciprocalCond α β (θ (φ k)) t * h t =
        (1 / β - 1 / α) * (∫ t in Ioo 0 l, (θ (φ k) : ℝ → ℝ) t * h t) +
        (1 / α) * (∫ t in Ioo 0 l, h t) from fun k ↦ hsplit_s (θ (φ k)) (hθ_mem (φ k)).1,
      hsplit_s θStar hθStar_mem.1]
    exact ((hwstar_θ h hh).const_mul _).add tendsto_const_nhds
  obtain ⟨hs_lb, hs_ub⟩ := reciprocalCond_bounds l hα hβ hαβ hθStar_mem.1
  have hrc_m : ∀ q : Lp ℝ 2 (intervalMeasure 0 l),
      AEStronglyMeasurable (reciprocalCond α β q) (intervalMeasure 0 l) := fun q ↦ by
    have hq : AEStronglyMeasurable (fun x ↦ β⁻¹ * (q : ℝ → ℝ) x + α⁻¹ * (1 - (q : ℝ → ℝ) x))
        (intervalMeasure 0 l) :=
      ((Lp.aestronglyMeasurable q).const_mul β⁻¹).add
        ((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable q)).const_mul α⁻¹)
    exact hq.congr (Eventually.of_forall fun x ↦ by dsimp [reciprocalCond]; ring)
  have hconv := (homogenization_1d_h_convergence l hl hα hβ hαβ
    (fun k ↦ reciprocalCond α β (θ (φ k))) (reciprocalCond α β θStar)
    (fun k ↦ hrc_m (θ (φ k))) (hrc_m θStar)
    (fun k ↦ (reciprocalCond_bounds l hα hβ hαβ (hθ_mem (φ k)).1).1)
    (fun k ↦ (reciprocalCond_bounds l hα hβ hαβ (hθ_mem (φ k)).1).2)
    hs_lb hs_ub hwstar_s f).2.2.2
  have hupper : Tendsto (fun k : ℕ ↦ m + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 m) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add m
  have hle_m : J θStar ≤ m := le_of_tendsto_of_tendsto hconv hupper
    (Eventually.of_forall fun k ↦ (hθ_lt (φ k)).le)
  refine ⟨θStar, hθStar_mem, fun θ' hθ' ↦ ?_⟩
  exact hle_m.trans (csInf_le hbdd ⟨θ', hθ', rfl⟩)

end OptimizationDynamics.OptimalControl.Homogenization1D
