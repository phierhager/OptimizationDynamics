/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.BSDE
import OptimizationDynamics.OptimalControl.Stochastic.BSDEExistence
import OptimizationDynamics.OptimalControl.Stochastic.ItoFormulaPathwiseTD
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.Probability.WienerMRTCore
import OptimizationDynamics.Probability.WienerIntervals
import OptimizationDynamics.Probability.WienerEulerIntegrals
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonLocality
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonStopping
import OptimizationDynamics.Meta.Provenance

/-! # Brownian Martingale Representation Theorem on Canonical Wiener Space

This module proves `hasMartingaleRepresentation_wiener`, discharging the
`HasMartingaleRepresentation T` hypothesis from `BSDE.lean` unconditionally on the canonical
continuous-path Wiener space `(C(ℝ≥0, ℝ), wienerFiltration, wienerMeasure)` for every finite
horizon `T : ℝ≥0` ([karatzasshreve1991], Theorem 3.4.15; [pardouxpeng1990], Theorem 3.1).

## Proof Strategy (purely real, zero localization)

Rather than constructing unbounded real Doléans-Dade exponentials and localizing, we use the
real and imaginary parts of the complex stochastic exponential:

1. `smoothTimeCap T` is a globally `C¹`, bounded function equal to `t` on `[0, T]` with
   `0 < deriv ≤ 1`. Applying `wiener_ito_formula_td` to
   `V(t, x) = exp(θ² φ(t) / 2) cos(θ x)` and `W(t, x) = exp(θ² φ(t) / 2) sin(θ x)` (whose
   derivatives are all uniformly bounded and satisfy `V_t + ½ V_xx = 0`, `W_t + ½ W_xx = 0` on
   `[0, T] × ℝ`) represents `V(b, ω b) - V(a, ω a)` and `W(b, ω b) - W(a, ω a)` as Itô integrals
   over `(a, b]`.
2. Pulling the bounded `wienerFiltration a`-measurable factors `exp(-θ² a / 2) cos(θ ω a)` and
   `exp(-θ² a / 2) sin(θ ω a)` inside the integral via `CommonLocality.itoIntegralCLMT_smulAdapted`
   gives exact band-supported Itô representations of `exp(θ²(b-a)/2) cos(θ(ω b - ω a)) - 1` and
   `exp(θ²(b-a)/2) sin(θ(ω b - ω a))`.
3. Induction on partition length `k` via angle-addition telescoping proves every step-function
   trigonometric exponential lies in `ℝ·1 + range (wienerItoIntegral T)`.
4. `exists_wiener_mrt_of_trig_incr_mem` (from `WienerMRTCore.lean`) concludes
   `HasMartingaleRepresentation T` via `Measure.ext_of_charFun` and Dynkin's `π`-`λ` theorem.

## Main results

* `hasMartingaleRepresentation_wiener`: unconditional proof of `HasMartingaleRepresentation T`.
* `existsUnique_wiener_bsde`: unconditional Pardoux–Peng existence and uniqueness of Lipschitz
  Wiener BSDEs, discharging the `hmrt` hypothesis of `existsUnique_wiener_bsde_of_mrt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Smooth bounded time cap -/

/-- A globally `C¹`, uniformly bounded function agreeing with `t ↦ t` on `[0, T]` with
`0 < smoothTimeCapDeriv T t ≤ 1`. -/
def smoothTimeCap (T t : ℝ) : ℝ :=
  if t < 0 then Real.exp t - 1
  else if t ≤ T then t
  else T + 1 - Real.exp (-(t - T))

/-- Derivative of `smoothTimeCap T`. -/
def smoothTimeCapDeriv (T t : ℝ) : ℝ :=
  if t < 0 then Real.exp t
  else if t ≤ T then 1
  else Real.exp (-(t - T))

lemma smoothTimeCap_eq_self {T t : ℝ} (h0 : 0 ≤ t) (hT : t ≤ T) :
    smoothTimeCap T t = t := by
  simp [smoothTimeCap, not_lt.mpr h0, hT]

lemma smoothTimeCapDeriv_eq_one {T t : ℝ} (h0 : 0 ≤ t) (hT : t ≤ T) :
    smoothTimeCapDeriv T t = 1 := by
  simp [smoothTimeCapDeriv, not_lt.mpr h0, hT]

lemma smoothTimeCap_le {T t : ℝ} (hT : 0 ≤ T) : smoothTimeCap T t ≤ T + 1 := by
  unfold smoothTimeCap
  split_ifs with h1 h2
  · have : Real.exp t < 1 := Real.exp_lt_one_iff.mpr h1
    linarith
  · linarith
  · linarith [Real.exp_pos (-(t - T))]

lemma smoothTimeCapDeriv_pos {T t : ℝ} : 0 < smoothTimeCapDeriv T t := by
  unfold smoothTimeCapDeriv
  split_ifs
  · exact Real.exp_pos _
  · exact one_pos
  · exact Real.exp_pos _

lemma smoothTimeCapDeriv_le_one {T t : ℝ} : smoothTimeCapDeriv T t ≤ 1 := by
  unfold smoothTimeCapDeriv
  split_ifs with h1 h2
  · exact Real.exp_le_one_iff.mpr h1.le
  · exact le_rfl
  · push Not at h2
    exact Real.exp_le_one_iff.mpr (by linarith)

lemma smoothTimeCapDeriv_abs_le_one {T t : ℝ} : |smoothTimeCapDeriv T t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [smoothTimeCapDeriv_pos (T := T) (t := t)], smoothTimeCapDeriv_le_one⟩

lemma hasDerivAt_smoothTimeCap {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    HasDerivAt (smoothTimeCap T) (smoothTimeCapDeriv T t) t := by
  have hleft_exp : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).sub_const (1 : ℝ)
  have hright_exp : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ T + 1 - Real.exp (-(s - T)))
      (Real.exp (-(x - T))) x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s - T)) (-1) x := by
      have := ((hasDerivAt_id x).sub_const T).neg
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - T)))
        (Real.exp (-(x - T)) * (-1)) x :=
      (Real.hasDerivAt_exp _).comp x h1
    have h3 : HasDerivAt (fun s : ℝ ↦ T + 1 - Real.exp (-(s - T)))
        (0 - Real.exp (-(x - T)) * (-1)) x :=
      (hasDerivAt_const x (T + 1)).sub h2
    exact h3.congr_deriv (by ring)
  have hleft_within_zero : HasDerivWithinAt (smoothTimeCap T) 1 (Set.Iic 0) 0 := by
    have heq : Set.EqOn (smoothTimeCap T) (fun s : ℝ ↦ Real.exp s - 1) (Set.Iic 0) := by
      intro s hs
      unfold smoothTimeCap
      by_cases hlt : s < 0
      · simp [hlt]
      · have hs0 : s = 0 := le_antisymm hs (le_of_not_gt hlt)
        subst hs0; exact (smoothTimeCap_eq_self le_rfl hT).trans (by simp)
    have h' : HasDerivWithinAt (fun s : ℝ ↦ Real.exp s - 1) 1 (Set.Iic 0) 0 := by
      simpa using ((Real.hasDerivAt_exp 0).sub_const (1 : ℝ)).hasDerivWithinAt
    exact h'.congr heq (by rw [smoothTimeCap_eq_self le_rfl hT]; simp)
  have hright_within_T : HasDerivWithinAt (smoothTimeCap T) 1 (Set.Ici T) T := by
    have heq : Set.EqOn (smoothTimeCap T)
        (fun s : ℝ ↦ T + 1 - Real.exp (-(s - T))) (Set.Ici T) := by
      intro s hs
      have hnn : ¬ s < 0 := not_lt.mpr (hT.trans hs)
      by_cases hle : s ≤ T
      · have hsT : s = T := le_antisymm hle hs
        rw [hsT, smoothTimeCap_eq_self hT le_rfl]; simp
      · simp [smoothTimeCap, hnn, hle]
    have h' : HasDerivWithinAt (fun s : ℝ ↦ T + 1 - Real.exp (-(s - T))) 1 (Set.Ici T) T := by
      simpa using (hright_exp T).hasDerivWithinAt
    exact h'.congr heq (by rw [smoothTimeCap_eq_self hT le_rfl]; simp)
  by_cases ht0 : t < 0
  · simp only [smoothTimeCapDeriv, ht0, ↓reduceIte]
    exact hleft_exp.congr_of_eventuallyEq
      ((eventually_lt_nhds ht0).mono fun s hs ↦ by simp [smoothTimeCap, hs])
  · by_cases htT : t ≤ T
    · simp only [smoothTimeCapDeriv, ht0, htT, ↓reduceIte]
      have ht0_le : 0 ≤ t := le_of_not_gt ht0
      have hL : HasDerivWithinAt (smoothTimeCap T) 1 (Set.Iic t) t := by
        rcases eq_or_lt_of_le ht0_le with hteq | hpos
        · rw [← hteq]; exact hleft_within_zero
        · have hev : ∀ᶠ s in 𝓝[≤] t, smoothTimeCap T s = s :=
            Filter.mem_of_superset
              (Filter.inter_mem (nhdsWithin_le_nhds (eventually_gt_nhds hpos))
                self_mem_nhdsWithin)
              fun s ⟨hs1, hs2⟩ ↦ smoothTimeCap_eq_self hs1.le (hs2.trans htT)
          exact (hasDerivAt_id t).hasDerivWithinAt.congr_of_eventuallyEq hev
            (smoothTimeCap_eq_self ht0_le htT)
      have hR : HasDerivWithinAt (smoothTimeCap T) 1 (Set.Ici t) t := by
        rcases eq_or_lt_of_le htT with hteq | hltT
        · rw [hteq]; exact hright_within_T
        · have hev : ∀ᶠ s in 𝓝[≥] t, smoothTimeCap T s = s :=
            Filter.mem_of_superset
              (Filter.inter_mem (nhdsWithin_le_nhds (eventually_lt_nhds hltT))
                self_mem_nhdsWithin)
              fun s ⟨hs1, hs2⟩ ↦ smoothTimeCap_eq_self (ht0_le.trans hs2) hs1.le
          exact (hasDerivAt_id t).hasDerivWithinAt.congr_of_eventuallyEq hev
            (smoothTimeCap_eq_self ht0_le htT)
      have hU := hL.union hR
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
    · simp only [smoothTimeCapDeriv, ht0, htT, ↓reduceIte]
      push Not at htT
      exact (hright_exp t).congr_of_eventuallyEq
        ((eventually_gt_nhds htT).mono fun s hs ↦ by
          simp [smoothTimeCap, not_lt.mpr (hT.trans hs.le), not_le.mpr hs])

lemma continuous_smoothTimeCap {T : ℝ} (hT : 0 ≤ T) : Continuous (smoothTimeCap T) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothTimeCap hT t).continuousAt

lemma continuous_smoothTimeCapDeriv {T : ℝ} (hT : 0 ≤ T) : Continuous (smoothTimeCapDeriv T) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases ht0 : t < 0
  · exact Real.continuous_exp.continuousAt.congr
      ((eventually_lt_nhds ht0).mono fun s hs ↦ by simp [smoothTimeCapDeriv, hs])
  · by_cases htT : t ≤ T
    · have ht0_le : 0 ≤ t := le_of_not_gt ht0
      rw [ContinuousAt, smoothTimeCapDeriv_eq_one ht0_le htT]
      have hL : Tendsto (smoothTimeCapDeriv T) (𝓝[≤] t) (𝓝 1) := by
        rcases eq_or_lt_of_le ht0_le with hteq | hpos
        · rw [← hteq]
          have heq : Set.EqOn (smoothTimeCapDeriv T) Real.exp (Set.Iic 0) := fun s hs ↦ by
            unfold smoothTimeCapDeriv
            by_cases hlt : s < 0
            · simp [hlt]
            · have hs0 : s = 0 := le_antisymm hs (le_of_not_gt hlt)
              subst hs0; exact (smoothTimeCapDeriv_eq_one le_rfl hT).trans (by simp)
          have ht1 : Tendsto Real.exp (𝓝[≤] (0 : ℝ)) (𝓝 1) := by
            simpa using (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left
              nhdsWithin_le_nhds
          exact ht1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (heq hs).symm)
        · exact tendsto_const_nhds.congr'
            (Filter.mem_of_superset
              (Filter.inter_mem (nhdsWithin_le_nhds (eventually_gt_nhds hpos))
                self_mem_nhdsWithin)
              fun s ⟨hs1, hs2⟩ ↦ (smoothTimeCapDeriv_eq_one hs1.le (hs2.trans htT)).symm)
      have hR : Tendsto (smoothTimeCapDeriv T) (𝓝[≥] t) (𝓝 1) := by
        rcases eq_or_lt_of_le htT with hteq | hltT
        · rw [hteq]
          have heq : Set.EqOn (smoothTimeCapDeriv T) (fun s ↦ Real.exp (-(s - T))) (Set.Ici T) :=
            fun s hs ↦ by
              have hnn : ¬ s < 0 := not_lt.mpr (hT.trans hs)
              by_cases hle' : s ≤ T
              · have hsT : s = T := le_antisymm hle' hs
                rw [hsT, smoothTimeCapDeriv_eq_one hT le_rfl]; simp
              · simp [smoothTimeCapDeriv, hnn, hle']
          have hc : Continuous (fun s : ℝ ↦ Real.exp (-(s - T))) := by fun_prop
          have ht1 : Tendsto (fun s : ℝ ↦ Real.exp (-(s - T))) (𝓝[≥] T) (𝓝 1) := by
            simpa using (hc.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
          exact ht1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (heq hs).symm)
        · exact tendsto_const_nhds.congr'
            (Filter.mem_of_superset
              (Filter.inter_mem (nhdsWithin_le_nhds (eventually_lt_nhds hltT))
                self_mem_nhdsWithin)
              fun s ⟨hs1, hs2⟩ ↦ (smoothTimeCapDeriv_eq_one (ht0_le.trans hs2) hs1.le).symm)
      have := hL.sup hR
      rwa [← nhdsWithin_union, Set.Iic_union_Ici, nhdsWithin_univ] at this
    · push Not at htT
      have hc : Continuous (fun s : ℝ ↦ Real.exp (-(s - T))) := by fun_prop
      exact hc.continuousAt.congr
        ((eventually_gt_nhds htT).mono fun s hs ↦ by
          simp [smoothTimeCapDeriv, not_lt.mpr (hT.trans hs.le), not_le.mpr hs])

/-! ### 2. Real and imaginary exponential martingale representation on a single band -/

/-- The constant predictable `L²` integrand `1` on `[0, T]`. -/
def wienerOnePred (T : ℝ≥0) : PredictableL2 wienerMeasure wienerFiltration T :=
  Lp.const 2 (MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration) (1 : ℝ)

lemma wienerOnePred_ae (T : ℝ≥0) :
    ⇑(wienerOnePred T) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun _ ↦ (1 : ℝ) :=
  Lp.coeFn_const 2 _ (1 : ℝ)

lemma wienerItoProcess_zero_zero_one_ae (T : ℝ≥0) :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ∀ s ≤ T,
      wienerItoProcess T 0 0 (wienerOnePred T) s ω = ω s := by
  have h1_eq : wienerOnePred T =
      predictableIndicator wienerMeasure wienerFiltration T 0 T zero_le le_rfl
        Set.univ MeasurableSet.univ := by
    apply Lp.ext
    filter_upwards [wienerOnePred_ae T,
      predictableIndicator_ae (μ := wienerMeasure) (ℱ := wienerFiltration)
        T 0 T zero_le le_rfl Set.univ MeasurableSet.univ,
      MathFin.FilteredIto.CommonPredictable.ae_fst_mem_Ioc_trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] with z h1 h2 hmem
    rw [h1, h2, Set.indicator_of_mem (Set.mk_mem_prod hmem (Set.mem_univ z.2))]
  refine MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
    (wienerItoProcess_continuousOn T 0 0 (wienerOnePred T))
    (ae_of_all _ fun ω ↦ ω.continuous.continuousOn) fun s hs ↦ ?_
  have hd := wienerDriftProcess_zero_ae T s hs
  have hm := wienerItoIntegralProcess_modification T (wienerOnePred T) hs
  have hind := wienerItoIntegralAt_predictableIndicator T s 0 T zero_le le_rfl
    Set.univ MeasurableSet.univ
  rw [← h1_eq, min_eq_right hs, min_eq_left zero_le] at hind
  filter_upwards [hd, hm, hind, wienerMeasure_eval_zero_ae] with ω hωd hωm hωi hω0
  have hdef : wienerItoProcess T 0 0 (wienerOnePred T) s ω =
      0 + wienerDriftProcess T 0 s ω + wienerItoIntegralProcess T (wienerOnePred T) s ω := rfl
  rw [hdef, hωd, hωm, hωi, Set.indicator_univ, hω0, sub_zero, zero_add, zero_add]

private lemma mem_predictableL2_of_bounded {T : ℝ≥0} {f : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ}
    (hf_sm : StronglyMeasurable[wienerFiltration.predictable] f)
    {C : ℝ} (hf_bdd : ∀ z, |f z| ≤ C) :
    ∃ φ : PredictableL2 wienerMeasure wienerFiltration T,
      ⇑φ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] f := by
  have hmem : MemLp f 2 (MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration) :=
    MemLp.of_bound hf_sm.aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z)
  exact ⟨hmem.toLp f, hmem.coeFn_toLp⟩

/-- For any `0 ≤ a ≤ b ≤ T` and `θ : ℝ`, the normalized cosine and sine exponential increments
`exp(θ²(b-a)/2) cos(θ(ω b - ω a)) - 1` and `exp(θ²(b-a)/2) sin(θ(ω b - ω a))` are exact
Itô integrals of predictable `L²` integrands vanishing a.e. on `[0, a]`. -/
theorem wiener_trig_exp_band_repr {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (θ : ℝ) :
    ∃ (Zc Zs : PredictableL2 wienerMeasure wienerFiltration T),
      (∀ᵐ p ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration), p.1 ≤ a → Zc p = 0) ∧
      (∀ᵐ p ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration), p.1 ≤ a → Zs p = 0) ∧
      ((fun ω : C(ℝ≥0, ℝ) ↦
          Real.exp (θ ^ 2 * ((b : ℝ) - (a : ℝ)) / 2) * Real.cos (θ * (ω b - ω a)) - 1)
        =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegral T Zc ω) ∧
      ((fun ω : C(ℝ≥0, ℝ) ↦
          Real.exp (θ ^ 2 * ((b : ℝ) - (a : ℝ)) / 2) * Real.sin (θ * (ω b - ω a)))
        =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegral T Zs ω) := by
  have haT : a ≤ T := hab.trans hbT
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := T.coe_nonneg
  let φ : ℝ → ℝ := smoothTimeCap (T : ℝ)
  let φ' : ℝ → ℝ := smoothTimeCapDeriv (T : ℝ)
  let V : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (θ ^ 2 * φ t / 2) * Real.cos (θ * x)
  let Vt : ℝ → ℝ → ℝ := fun t x ↦
    (θ ^ 2 / 2 * φ' t * Real.exp (θ ^ 2 * φ t / 2)) * Real.cos (θ * x)
  let Vx : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (θ ^ 2 * φ t / 2) * (-θ * Real.sin (θ * x))
  let Vxx : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (θ ^ 2 * φ t / 2) * (-(θ ^ 2) * Real.cos (θ * x))
  let W : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (θ ^ 2 * φ t / 2) * Real.sin (θ * x)
  let Wt : ℝ → ℝ → ℝ := fun t x ↦
    (θ ^ 2 / 2 * φ' t * Real.exp (θ ^ 2 * φ t / 2)) * Real.sin (θ * x)
  let Wx : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (θ ^ 2 * φ t / 2) * (θ * Real.cos (θ * x))
  let Wxx : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (θ ^ 2 * φ t / 2) * (-(θ ^ 2) * Real.sin (θ * x))
  let Emax : ℝ := Real.exp (θ ^ 2 * ((T : ℝ) + 1) / 2)
  have hE_le : ∀ t : ℝ, Real.exp (θ ^ 2 * φ t / 2) ≤ Emax := fun t ↦
    Real.exp_le_exp.mpr (by
      have := smoothTimeCap_le (t := t) hT_nn
      nlinarith [sq_nonneg θ])
  have hVt : ∀ t x, HasDerivAt (fun s ↦ V s x) (Vt t x) t := fun t x ↦ by
    have h1 : HasDerivAt (fun s ↦ θ ^ 2 * φ s / 2) (θ ^ 2 / 2 * φ' t) t := by
      have := (hasDerivAt_smoothTimeCap hT_nn t).const_mul (θ ^ 2 / 2)
      convert this using 1; ext s; ring
    have h2 := (Real.hasDerivAt_exp _).comp t h1
    simpa [Vt, V, mul_comm, mul_left_comm, mul_assoc] using h2.mul_const (Real.cos (θ * x))
  have hVx : ∀ t x, HasDerivAt (fun y ↦ V t y) (Vx t x) x := fun t x ↦ by
    have h1 : HasDerivAt (fun y ↦ θ * y) θ x := by
      simpa using (hasDerivAt_id x).const_mul θ
    have h2 : HasDerivAt (fun y ↦ Real.cos (θ * y)) (-Real.sin (θ * x) * θ) x :=
      (Real.hasDerivAt_cos _).comp x h1
    convert h2.const_mul (Real.exp (θ ^ 2 * φ t / 2)) using 1
    dsimp only [Vx]; ring
  have hVxx : ∀ t x, HasDerivAt (fun y ↦ Vx t y) (Vxx t x) x := fun t x ↦ by
    have h1 : HasDerivAt (fun y ↦ θ * y) θ x := by
      simpa using (hasDerivAt_id x).const_mul θ
    have h2 : HasDerivAt (fun y ↦ Real.sin (θ * y)) (Real.cos (θ * x) * θ) x :=
      (Real.hasDerivAt_sin _).comp x h1
    have h3 : HasDerivAt (fun y ↦ -θ * Real.sin (θ * y)) (-θ * (Real.cos (θ * x) * θ)) x :=
      h2.const_mul (-θ)
    convert h3.const_mul (Real.exp (θ ^ 2 * φ t / 2)) using 1
    dsimp only [Vxx]; ring
  have hWt : ∀ t x, HasDerivAt (fun s ↦ W s x) (Wt t x) t := fun t x ↦ by
    have h1 : HasDerivAt (fun s ↦ θ ^ 2 * φ s / 2) (θ ^ 2 / 2 * φ' t) t := by
      have := (hasDerivAt_smoothTimeCap hT_nn t).const_mul (θ ^ 2 / 2)
      convert this using 1; ext s; ring
    have h2 := (Real.hasDerivAt_exp _).comp t h1
    simpa [Wt, W, mul_comm, mul_left_comm, mul_assoc] using h2.mul_const (Real.sin (θ * x))
  have hWx : ∀ t x, HasDerivAt (fun y ↦ W t y) (Wx t x) x := fun t x ↦ by
    have h1 : HasDerivAt (fun y ↦ θ * y) θ x := by
      simpa using (hasDerivAt_id x).const_mul θ
    have h2 : HasDerivAt (fun y ↦ Real.sin (θ * y)) (Real.cos (θ * x) * θ) x :=
      (Real.hasDerivAt_sin _).comp x h1
    convert h2.const_mul (Real.exp (θ ^ 2 * φ t / 2)) using 1
    dsimp only [Wx]; ring
  have hWxx : ∀ t x, HasDerivAt (fun y ↦ Wx t y) (Wxx t x) x := fun t x ↦ by
    have h1 : HasDerivAt (fun y ↦ θ * y) θ x := by
      simpa using (hasDerivAt_id x).const_mul θ
    have h2 : HasDerivAt (fun y ↦ Real.cos (θ * y)) (-Real.sin (θ * x) * θ) x :=
      (Real.hasDerivAt_cos _).comp x h1
    have h3 : HasDerivAt (fun y ↦ θ * Real.cos (θ * y)) (θ * (-Real.sin (θ * x) * θ)) x :=
      h2.const_mul θ
    convert h3.const_mul (Real.exp (θ ^ 2 * φ t / 2)) using 1
    dsimp only [Wxx]; ring
  have hφc : Continuous φ := continuous_smoothTimeCap hT_nn
  have hφ'c : Continuous φ' := continuous_smoothTimeCapDeriv hT_nn
  have hVtc : Continuous (Function.uncurry Vt) := by
    change Continuous fun p : ℝ × ℝ ↦
      (θ ^ 2 / 2 * φ' p.1 * Real.exp (θ ^ 2 * φ p.1 / 2)) * Real.cos (θ * p.2)
    fun_prop
  have hVxc : Continuous (Function.uncurry Vx) := by
    change Continuous fun p : ℝ × ℝ ↦
      Real.exp (θ ^ 2 * φ p.1 / 2) * (-θ * Real.sin (θ * p.2))
    fun_prop
  have hVxxc : Continuous (Function.uncurry Vxx) := by
    change Continuous fun p : ℝ × ℝ ↦
      Real.exp (θ ^ 2 * φ p.1 / 2) * (-(θ ^ 2) * Real.cos (θ * p.2))
    fun_prop
  have hWtc : Continuous (Function.uncurry Wt) := by
    change Continuous fun p : ℝ × ℝ ↦
      (θ ^ 2 / 2 * φ' p.1 * Real.exp (θ ^ 2 * φ p.1 / 2)) * Real.sin (θ * p.2)
    fun_prop
  have hWxc : Continuous (Function.uncurry Wx) := by
    change Continuous fun p : ℝ × ℝ ↦
      Real.exp (θ ^ 2 * φ p.1 / 2) * (θ * Real.cos (θ * p.2))
    fun_prop
  have hWxxc : Continuous (Function.uncurry Wxx) := by
    change Continuous fun p : ℝ × ℝ ↦
      Real.exp (θ ^ 2 * φ p.1 / 2) * (-(θ ^ 2) * Real.sin (θ * p.2))
    fun_prop
  have hVt_bdd : ∀ t x, |Vt t x| ≤ θ ^ 2 / 2 * Emax := fun t x ↦ by
    dsimp only [Vt]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2),
      abs_of_pos (Real.exp_pos _)]
    calc θ ^ 2 / 2 * |φ' t| * Real.exp (θ ^ 2 * φ t / 2) * |Real.cos (θ * x)|
        ≤ θ ^ 2 / 2 * 1 * Emax * 1 := by
          gcongr
          · exact smoothTimeCapDeriv_abs_le_one
          · exact hE_le t
          · exact Real.abs_cos_le_one _
      _ = θ ^ 2 / 2 * Emax := by ring
  have hVx_bdd : ∀ t x, |Vx t x| ≤ Emax * |θ| := fun t x ↦ by
    dsimp only [Vx]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (θ ^ 2 * φ t / 2) * (|θ| * |Real.sin (θ * x)|)
        ≤ Emax * (|θ| * 1) := by
          gcongr
          · exact hE_le t
          · exact Real.abs_sin_le_one _
      _ = Emax * |θ| := by ring
  have hVxx_bdd : ∀ t x, |Vxx t x| ≤ Emax * θ ^ 2 := fun t x ↦ by
    dsimp only [Vxx]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg θ)]
    calc Real.exp (θ ^ 2 * φ t / 2) * (θ ^ 2 * |Real.cos (θ * x)|)
        ≤ Emax * (θ ^ 2 * 1) := by
          gcongr
          · exact hE_le t
          · exact Real.abs_cos_le_one _
      _ = Emax * θ ^ 2 := by ring
  have hWt_bdd : ∀ t x, |Wt t x| ≤ θ ^ 2 / 2 * Emax := fun t x ↦ by
    dsimp only [Wt]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2),
      abs_of_pos (Real.exp_pos _)]
    calc θ ^ 2 / 2 * |φ' t| * Real.exp (θ ^ 2 * φ t / 2) * |Real.sin (θ * x)|
        ≤ θ ^ 2 / 2 * 1 * Emax * 1 := by
          gcongr
          · exact smoothTimeCapDeriv_abs_le_one
          · exact hE_le t
          · exact Real.abs_sin_le_one _
      _ = θ ^ 2 / 2 * Emax := by ring
  have hWx_bdd : ∀ t x, |Wx t x| ≤ Emax * |θ| := fun t x ↦ by
    dsimp only [Wx]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (θ ^ 2 * φ t / 2) * (|θ| * |Real.cos (θ * x)|)
        ≤ Emax * (|θ| * 1) := by
          gcongr
          · exact hE_le t
          · exact Real.abs_cos_le_one _
      _ = Emax * |θ| := by ring
  have hWxx_bdd : ∀ t x, |Wxx t x| ≤ Emax * θ ^ 2 := fun t x ↦ by
    dsimp only [Wxx]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg θ)]
    calc Real.exp (θ ^ 2 * φ t / 2) * (θ ^ 2 * |Real.sin (θ * x)|)
        ≤ Emax * (θ ^ 2 * 1) := by
          gcongr
          · exact hE_le t
          · exact Real.abs_sin_le_one _
      _ = Emax * θ ^ 2 := by ring
  let X := wienerItoProcess T 0 0 (wienerOnePred T)
  have hX_pred : IsStronglyPredictable wienerFiltration X :=
    wienerItoProcess_predictable T 0 0 (wienerOnePred T)
  have hfst_m : Measurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (z.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst_predictable
  -- Construct predictable L² classes ΓV and ΓW
  have hΓV_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Vx (z.1 : ℝ) (X z.1 z.2)) :=
    hVxc.comp_stronglyMeasurable (hfst_m.stronglyMeasurable.prodMk hX_pred)
  have hΓW_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Wx (z.1 : ℝ) (X z.1 z.2)) :=
    hWxc.comp_stronglyMeasurable (hfst_m.stronglyMeasurable.prodMk hX_pred)
  obtain ⟨ΓV, hΓV_ae⟩ := mem_predictableL2_of_bounded (T := T) hΓV_sm
    (fun z ↦ hVx_bdd (z.1 : ℝ) (X z.1 z.2))
  obtain ⟨ΓW, hΓW_ae⟩ := mem_predictableL2_of_bounded (T := T) hΓW_sm
    (fun z ↦ hWx_bdd (z.1 : ℝ) (X z.1 z.2))
  have hΓV_mul : ⇑ΓV =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ Vx (z.1 : ℝ) (X z.1 z.2) * (wienerOnePred T) z := by
    filter_upwards [hΓV_ae, wienerOnePred_ae T] with z h1 h2
    rw [h1, h2, mul_one]
  have hΓW_mul : ⇑ΓW =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ Wx (z.1 : ℝ) (X z.1 z.2) * (wienerOnePred T) z := by
    filter_upwards [hΓW_ae, wienerOnePred_ae T] with z h1 h2
    rw [h1, h2, mul_one]
  -- Apply `wiener_ito_formula_td` at `a` and `b` for both `V` and `W`
  have hVb := wiener_ito_formula_td hbT 0 0 (wienerOnePred T) hVt hVx hVxx hVtc hVxc hVxxc
    hVt_bdd hVx_bdd hVxx_bdd ΓV hΓV_mul
  have hVa := wiener_ito_formula_td haT 0 0 (wienerOnePred T) hVt hVx hVxx hVtc hVxc hVxxc
    hVt_bdd hVx_bdd hVxx_bdd ΓV hΓV_mul
  have hWb := wiener_ito_formula_td hbT 0 0 (wienerOnePred T) hWt hWx hWxx hWtc hWxc hWxxc
    hWt_bdd hWx_bdd hWxx_bdd ΓW hΓW_mul
  have hWa := wiener_ito_formula_td haT 0 0 (wienerOnePred T) hWt hWx hWxx hWtc hWxc hWxxc
    hWt_bdd hWx_bdd hWxx_bdd ΓW hΓW_mul
  -- Zero-drift helpers: `0` and `wienerOnePred T` give exact PDE cancellation on `(0, T]`
  have hzero_drift_V : ∀ t ≤ T, ∀ᵐ ω ∂wienerMeasure,
      (∫ s in Set.Ioc 0 t,
        (Vt (s : ℝ) (X s ω) +
          Vx (s : ℝ) (X s ω) * (0 : PredictableL2 wienerMeasure wienerFiltration T) (s, ω) +
          1 / 2 * (Vxx (s : ℝ) (X s ω) * (wienerOnePred T) (s, ω) ^ 2))
        ∂brownianTimeMeasure) = 0 := by
    intro t htT
    have h0_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (Lp.coeFn_zero ℝ 2 (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    have h1_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod (wienerOnePred_ae T)
    have hprod_ae : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod
        wienerMeasure),
        (0 : PredictableL2 wienerMeasure wienerFiltration T) z = 0 ∧ (wienerOnePred T) z = 1 := by
      have hle : (brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure ≤
          (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl
      exact (h0_ae.and h1_ae).filter_mono (MeasureTheory.ae_mono hle)
    have hslice := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae)
    filter_upwards [hslice] with ω hω
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, hs1⟩ hsmem
    have hsT : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hsmem.2.trans htT)
    dsimp only [Prod.swap] at hs0 hs1
    dsimp only [Vt, Vxx, φ, φ']
    change _ = (0 : ℝ)
    rw [hs0, hs1, smoothTimeCapDeriv_eq_one s.coe_nonneg hsT]
    ring
  have hzero_drift_W : ∀ t ≤ T, ∀ᵐ ω ∂wienerMeasure,
      (∫ s in Set.Ioc 0 t,
        (Wt (s : ℝ) (X s ω) +
          Wx (s : ℝ) (X s ω) * (0 : PredictableL2 wienerMeasure wienerFiltration T) (s, ω) +
          1 / 2 * (Wxx (s : ℝ) (X s ω) * (wienerOnePred T) (s, ω) ^ 2))
        ∂brownianTimeMeasure) = 0 := by
    intro t htT
    have h0_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (Lp.coeFn_zero ℝ 2 (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    have h1_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod (wienerOnePred_ae T)
    have hprod_ae : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod
        wienerMeasure),
        (0 : PredictableL2 wienerMeasure wienerFiltration T) z = 0 ∧ (wienerOnePred T) z = 1 := by
      have hle : (brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure ≤
          (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl
      exact (h0_ae.and h1_ae).filter_mono (MeasureTheory.ae_mono hle)
    have hslice := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae)
    filter_upwards [hslice] with ω hω
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, hs1⟩ hsmem
    have hsT : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hsmem.2.trans htT)
    dsimp only [Prod.swap] at hs0 hs1
    dsimp only [Wt, Wxx, φ, φ']
    change _ = (0 : ℝ)
    rw [hs0, hs1, smoothTimeCapDeriv_eq_one s.coe_nonneg hsT]
    ring
  -- Band differences for V and W
  let BV := wienerBandIntegrand T a b ΓV
  let BW := wienerBandIntegrand T a b ΓW
  have hBV_ae : (fun ω : C(ℝ≥0, ℝ) ↦
      Real.exp (θ ^ 2 * (b : ℝ) / 2) * Real.cos (θ * ω b) -
      Real.exp (θ ^ 2 * (a : ℝ) / 2) * Real.cos (θ * ω a))
      =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegral T BV ω := by
    filter_upwards [hVb, hVa, hzero_drift_V b hbT, hzero_drift_V a haT,
      wienerItoProcess_zero_zero_one_ae T,
      wienerBandIntegrand_integral T a b hab hbT ΓV] with ω h1 h2 hd1 hd2 hX hband
    have hXb : X b ω = ω b := hX b hbT
    have hXa : X a ω = ω a := hX a haT
    have hVb_eq : V (b : ℝ) (ω b) = Real.exp (θ ^ 2 * (b : ℝ) / 2) * Real.cos (θ * ω b) := by
      dsimp only [V, φ]; rw [smoothTimeCap_eq_self b.coe_nonneg (by exact_mod_cast hbT)]
    have hVa_eq : V (a : ℝ) (ω a) = Real.exp (θ ^ 2 * (a : ℝ) / 2) * Real.cos (θ * ω a) := by
      dsimp only [V, φ]; rw [smoothTimeCap_eq_self a.coe_nonneg (by exact_mod_cast haT)]
    change V (b : ℝ) (X b ω) - V 0 0 = _ at h1
    change V (a : ℝ) (X a ω) - V 0 0 = _ at h2
    rw [hXb, hd1, add_zero] at h1
    rw [hXa, hd2, add_zero] at h2
    linarith [hVb_eq, hVa_eq, h1, h2, hband]
  have hBW_ae : (fun ω : C(ℝ≥0, ℝ) ↦
      Real.exp (θ ^ 2 * (b : ℝ) / 2) * Real.sin (θ * ω b) -
      Real.exp (θ ^ 2 * (a : ℝ) / 2) * Real.sin (θ * ω a))
      =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegral T BW ω := by
    filter_upwards [hWb, hWa, hzero_drift_W b hbT, hzero_drift_W a haT,
      wienerItoProcess_zero_zero_one_ae T,
      wienerBandIntegrand_integral T a b hab hbT ΓW] with ω h1 h2 hd1 hd2 hX hband
    have hXb : X b ω = ω b := hX b hbT
    have hXa : X a ω = ω a := hX a haT
    have hWb_eq : W (b : ℝ) (ω b) = Real.exp (θ ^ 2 * (b : ℝ) / 2) * Real.sin (θ * ω b) := by
      dsimp only [W, φ]; rw [smoothTimeCap_eq_self b.coe_nonneg (by exact_mod_cast hbT)]
    have hWa_eq : W (a : ℝ) (ω a) = Real.exp (θ ^ 2 * (a : ℝ) / 2) * Real.sin (θ * ω a) := by
      dsimp only [W, φ]; rw [smoothTimeCap_eq_self a.coe_nonneg (by exact_mod_cast haT)]
    change W (b : ℝ) (X b ω) - W 0 0 = _ at h1
    change W (a : ℝ) (X a ω) - W 0 0 = _ at h2
    rw [hXb, hd1, add_zero] at h1
    rw [hXa, hd2, add_zero] at h2
    linarith [hWb_eq, hWa_eq, h1, h2, hband]
  -- Pull bounded `wienerFiltration a`-measurable factors `cos(θ ω a)`, `sin(θ ω a)` inside!
  let fc : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Real.exp (-(θ ^ 2 * (a : ℝ) / 2)) * Real.cos (θ * ω a)
  let fs : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Real.exp (-(θ ^ 2 * (a : ℝ) / 2)) * Real.sin (θ * ω a)
  have hfc_m : Measurable[wienerFiltration a] fc :=
    measurable_const.mul (Real.continuous_cos.measurable.comp
      (measurable_const.mul (wiener_coordinates_martingale.1 a).measurable))
  have hfs_m : Measurable[wienerFiltration a] fs :=
    measurable_const.mul (Real.continuous_sin.measurable.comp
      (measurable_const.mul (wiener_coordinates_martingale.1 a).measurable))
  let C0 : ℝ := Real.exp (-(θ ^ 2 * (a : ℝ) / 2))
  have hfc_b : ∀ ω, |fc ω| ≤ C0 := fun ω ↦ by
    dsimp only [fc, C0]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hfs_b : ∀ ω, |fs ω| ≤ C0 := fun ω ↦ by
    dsimp only [fs, C0]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hBV_van : ∀ᵐ p ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration), p.1 ≤ a → BV p = 0 :=
    MathFin.FilteredIto.CommonStopping.band_vanishes T a b a le_rfl hab
      ContinuousMap.measurable_eval ΓV
  have hBW_van : ∀ᵐ p ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration), p.1 ≤ a → BW p = 0 :=
    MathFin.FilteredIto.CommonStopping.band_vanishes T a b a le_rfl hab
      ContinuousMap.measurable_eval ΓW
  let Zc1 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
    fc hfc_m C0 hfc_b BV
  let Zc2 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
    fs hfs_m C0 hfs_b BW
  let Zs1 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
    fc hfc_m C0 hfc_b BW
  let Zs2 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
    fs hfs_m C0 hfs_b BV
  have hsmul_van (f : C(ℝ≥0, ℝ) → ℝ) (hfm : Measurable[wienerFiltration a] f)
      (hfb : ∀ ω, |f ω| ≤ C0) (Z : PredictableL2 wienerMeasure wienerFiltration T)
      (hvan : ∀ᵐ p ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration), p.1 ≤ a → Z p = 0) :
      ∀ᵐ p ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration), p.1 ≤ a →
        MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
          f hfm C0 hfb Z p = 0 := by
    filter_upwards [MathFin.FilteredIto.CommonLocality.coeFn_smulAdapted_afterFactor
      T a ContinuousMap.measurable_eval f hfm C0 hfb Z, hvan] with p hp hz hpa
    rw [hp, hz hpa, mul_zero]
  refine ⟨Zc1 + Zc2, Zs1 - Zs2, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add Zc1 Zc2,
      hsmul_van fc hfc_m hfc_b BV hBV_van,
      hsmul_van fs hfs_m hfs_b BW hBW_van] with p ha h1 h2 hpa
    rw [ha, Pi.add_apply, h1 hpa, h2 hpa, add_zero]
  · filter_upwards [Lp.coeFn_sub Zs1 Zs2,
      hsmul_van fc hfc_m hfc_b BW hBW_van,
      hsmul_van fs hfs_m hfs_b BV hBV_van] with p hs h1 h2 hpa
    rw [hs, Pi.sub_apply, h1 hpa, h2 hpa, sub_zero]
  · have hi1 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
      isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
      fc hfc_m C0 hfc_b BV hBV_van
    have hi2 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
      isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
      fs hfs_m C0 hfs_b BW hBW_van
    filter_upwards [hBV_ae, hBW_ae, hi1, hi2,
      Lp.coeFn_add (wienerItoIntegral T Zc1) (wienerItoIntegral T Zc2)] with ω hv hw h1 h2 hadd
    have hmap : wienerItoIntegral T (Zc1 + Zc2) ω =
        wienerItoIntegral T Zc1 ω + wienerItoIntegral T Zc2 ω := by
      rw [map_add]; exact hadd
    rw [hmap]
    change _ = MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T Zc1 ω +
      MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T Zc2 ω
    rw [h1, h2]
    have hv' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T BV ω = _ := hv.symm
    have hw' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T BW ω = _ := hw.symm
    rw [hv', hw']
    dsimp only [fc, fs]
    have hexp_sub : Real.exp (θ ^ 2 * ((b : ℝ) - (a : ℝ)) / 2) =
        Real.exp (-(θ ^ 2 * (a : ℝ) / 2)) * Real.exp (θ ^ 2 * (b : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_cancel : Real.exp (-(θ ^ 2 * (a : ℝ) / 2)) * Real.exp (θ ^ 2 * (a : ℝ) / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have hcos_sub : Real.cos (θ * (ω b - ω a)) =
        Real.cos (θ * ω a) * Real.cos (θ * ω b) + Real.sin (θ * ω a) * Real.sin (θ * ω b) := by
      rw [mul_sub, Real.cos_sub]; ring
    have hpyth : Real.cos (θ * ω a) ^ 2 + Real.sin (θ * ω a) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    rw [hexp_sub, hcos_sub]
    linear_combination Real.exp (-(θ ^ 2 * (a : ℝ) / 2)) * Real.exp (θ ^ 2 * (a : ℝ) / 2) * hpyth
      + hexp_cancel
  · have hi1 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
      isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
      fc hfc_m C0 hfc_b BW hBW_van
    have hi2 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
      isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
      fs hfs_m C0 hfs_b BV hBV_van
    filter_upwards [hBV_ae, hBW_ae, hi1, hi2,
      Lp.coeFn_sub (wienerItoIntegral T Zs1) (wienerItoIntegral T Zs2)] with ω hv hw h1 h2 hsub
    have hmap : wienerItoIntegral T (Zs1 - Zs2) ω =
        wienerItoIntegral T Zs1 ω - wienerItoIntegral T Zs2 ω := by
      rw [map_sub]; exact hsub
    rw [hmap]
    change _ = MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T Zs1 ω -
      MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T Zs2 ω
    rw [h1, h2]
    have hv' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T BV ω = _ := hv.symm
    have hw' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
        isFilteredPreBrownian_wienerMeasure T BW ω = _ := hw.symm
    rw [hv', hw']
    dsimp only [fc, fs]
    have hexp_sub : Real.exp (θ ^ 2 * ((b : ℝ) - (a : ℝ)) / 2) =
        Real.exp (-(θ ^ 2 * (a : ℝ) / 2)) * Real.exp (θ ^ 2 * (b : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsin_sub : Real.sin (θ * (ω b - ω a)) =
        Real.cos (θ * ω a) * Real.sin (θ * ω b) - Real.sin (θ * ω a) * Real.cos (θ * ω b) := by
      rw [mul_sub, Real.sin_sub]; ring
    rw [hexp_sub, hsin_sub]
    ring

/-! ### 3. Step-function trigonometric exponential representation by induction -/

/-- Every step-function normalized trigonometric exponential along a strictly increasing
partition in `[0, T]` starting at `0` lies in `ℝ·1 + range (wienerItoIntegral T)`. -/
theorem wiener_step_trig_exp_repr {T : ℝ≥0} :
    ∀ (k : ℕ) (s : Fin (k + 1) → ℝ≥0) (α : Fin k → ℝ),
      StrictMono s → s 0 = 0 → (∀ r, s r ≤ T) →
      let v : ℝ := ∑ q : Fin k, α q ^ 2 * ((s q.succ : ℝ) - (s q.castSucc : ℝ)) / 2
      let ψ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∑ q : Fin k, α q * (ω (s q.succ) - ω (s q.castSucc))
      (∃ Zc : PredictableL2 wienerMeasure wienerFiltration T,
        (fun ω ↦ Real.exp v * Real.cos (ψ ω) - 1) =ᵐ[wienerMeasure]
          fun ω ↦ wienerItoIntegral T Zc ω) ∧
      (∃ Zs : PredictableL2 wienerMeasure wienerFiltration T,
        (fun ω ↦ Real.exp v * Real.sin (ψ ω)) =ᵐ[wienerMeasure]
          fun ω ↦ wienerItoIntegral T Zs ω) := by
  intro k
  induction k with
  | zero =>
    intro s α _ _ _
    constructor
    · refine ⟨0, ?_⟩
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 wienerMeasure] with ω _
      simp
    · refine ⟨0, ?_⟩
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 wienerMeasure] with ω _
      simp
  | succ k ih =>
    intro s α hs_mono hs0 hs_le
    let s' : Fin (k + 1) → ℝ≥0 := fun r ↦ s r.castSucc
    let α' : Fin k → ℝ := fun q ↦ α q.castSucc
    have hs'_mono : StrictMono s' := fun i j hij ↦ hs_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hs'0 : s' 0 = 0 := hs0
    have hs'_le : ∀ r, s' r ≤ T := fun r ↦ hs_le r.castSucc
    obtain ⟨⟨Zc₁, hZc₁⟩, ⟨Zs₁, hZs₁⟩⟩ := ih s' α' hs'_mono hs'0 hs'_le
    let a : ℝ≥0 := s (Fin.last k).castSucc
    let b : ℝ≥0 := s (Fin.last (k + 1))
    let θ : ℝ := α (Fin.last k)
    have hab : a ≤ b := (hs_mono Fin.castSucc_lt_succ).le
    have hbT : b ≤ T := hs_le (Fin.last (k + 1))
    obtain ⟨Zc₂, Zs₂, hvan_c, hvan_s, hZc₂, hZs₂⟩ := wiener_trig_exp_band_repr hab hbT θ
    let v₁ : ℝ := ∑ q : Fin k, α' q ^ 2 * ((s' q.succ : ℝ) - (s' q.castSucc : ℝ)) / 2
    let v₂ : ℝ := θ ^ 2 * ((b : ℝ) - (a : ℝ)) / 2
    let ψ₁ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∑ q : Fin k, α' q * (ω (s' q.succ) - ω (s' q.castSucc))
    let ψ₂ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ θ * (ω b - ω a)
    have hv_eq : (∑ q : Fin (k + 1), α q ^ 2 * ((s q.succ : ℝ) - (s q.castSucc : ℝ)) / 2) =
        v₁ + v₂ := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hψ_eq : ∀ ω, (∑ q : Fin (k + 1), α q * (ω (s q.succ) - ω (s q.castSucc))) =
        ψ₁ ω + ψ₂ ω := fun ω ↦ by
      rw [Fin.sum_univ_castSucc]
      rfl
    let Fc : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Real.exp v₁ * Real.cos (ψ₁ ω)
    let Fs : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Real.exp v₁ * Real.sin (ψ₁ ω)
    have hψ₁_m : Measurable[wienerFiltration a] ψ₁ := by
      refine Finset.measurable_sum _ fun q _ ↦ measurable_const.mul ?_
      have h1 : s' q.succ ≤ a := hs_mono.monotone (by
        change (q.1 + 1) ≤ k
        exact Nat.succ_le_of_lt q.2)
      have h2 : s' q.castSucc ≤ a := (hs'_mono Fin.castSucc_lt_succ).le.trans h1
      have hme (u : ℝ≥0) (hu : u ≤ a) : Measurable[wienerFiltration a]
          (fun ω : C(ℝ≥0, ℝ) ↦ ω u) :=
        ((wiener_coordinates_martingale.1 u).measurable).mono (wienerFiltration.mono hu) le_rfl
      exact (hme (s' q.succ) h1).sub (hme (s' q.castSucc) h2)
    have hFc_m : Measurable[wienerFiltration a] Fc :=
      measurable_const.mul (Real.continuous_cos.measurable.comp hψ₁_m)
    have hFs_m : Measurable[wienerFiltration a] Fs :=
      measurable_const.mul (Real.continuous_sin.measurable.comp hψ₁_m)
    let C₁ : ℝ := Real.exp v₁
    have hFc_b : ∀ ω, |Fc ω| ≤ C₁ := fun ω ↦ by
      dsimp only [Fc, C₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hFs_b : ∀ ω, |Fs ω| ≤ C₁ := fun ω ↦ by
      dsimp only [Fs, C₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    let Wc1 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
      Fc hFc_m C₁ hFc_b Zc₂
    let Wc2 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
      Fs hFs_m C₁ hFs_b Zs₂
    let Ws1 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
      Fc hFc_m C₁ hFc_b Zs₂
    let Ws2 := MathFin.FilteredIto.CommonLocality.smulAdapted T a ContinuousMap.measurable_eval
      Fs hFs_m C₁ hFs_b Zc₂
    constructor
    · refine ⟨Zc₁ + Wc1 - Wc2, ?_⟩
      have hi1 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
        isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
        Fc hFc_m C₁ hFc_b Zc₂ hvan_c
      have hi2 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
        isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
        Fs hFs_m C₁ hFs_b Zs₂ hvan_s
      filter_upwards [hZc₁, hZc₂, hZs₂, hi1, hi2,
        Lp.coeFn_sub (wienerItoIntegral T (Zc₁ + Wc1)) (wienerItoIntegral T Wc2),
        Lp.coeFn_add (wienerItoIntegral T Zc₁) (wienerItoIntegral T Wc1)]
        with ω hc1 hc2 hs2 h1 h2 hsub hadd
      have hmap : wienerItoIntegral T (Zc₁ + Wc1 - Wc2) ω =
          wienerItoIntegral T Zc₁ ω + wienerItoIntegral T Wc1 ω - wienerItoIntegral T Wc2 ω := by
        rw [map_sub, hsub, Pi.sub_apply, map_add, hadd, Pi.add_apply]
      rw [hv_eq, hψ_eq ω, hmap, ← hc1]
      change _ = _ + MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Wc1 ω -
        MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Wc2 ω
      rw [h1, h2]
      have hc2' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Zc₂ ω = _ := hc2.symm
      have hs2' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Zs₂ ω = _ := hs2.symm
      rw [hc2', hs2', Real.exp_add, Real.cos_add]
      dsimp only [Fc, Fs]
      ring
    · refine ⟨Zs₁ + Ws1 + Ws2, ?_⟩
      have hi1 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
        isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
        Fc hFc_m C₁ hFc_b Zs₂ hvan_s
      have hi2 := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smulAdapted
        isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
        Fs hFs_m C₁ hFs_b Zc₂ hvan_c
      filter_upwards [hZs₁, hZc₂, hZs₂, hi1, hi2,
        Lp.coeFn_add (wienerItoIntegral T (Zs₁ + Ws1)) (wienerItoIntegral T Ws2),
        Lp.coeFn_add (wienerItoIntegral T Zs₁) (wienerItoIntegral T Ws1)]
        with ω hs1 hc2 hs2 h1 h2 hadd1 hadd2
      have hmap : wienerItoIntegral T (Zs₁ + Ws1 + Ws2) ω =
          wienerItoIntegral T Zs₁ ω + wienerItoIntegral T Ws1 ω + wienerItoIntegral T Ws2 ω := by
        rw [map_add, hadd1, Pi.add_apply, map_add, hadd2, Pi.add_apply]
      rw [hv_eq, hψ_eq ω, hmap, ← hs1]
      change _ = _ + MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Ws1 ω +
        MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Ws2 ω
      rw [h1, h2]
      have hc2' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Zc₂ ω = _ := hc2.symm
      have hs2' : MathFin.FilteredIto.CommonIntegral.itoIntegralCLMT
          isFilteredPreBrownian_wienerMeasure T Zs₂ ω = _ := hs2.symm
      rw [hc2', hs2', Real.exp_add, Real.sin_add]
      dsimp only [Fc, Fs]
      ring

/-! ### 4. Main theorem: Brownian Martingale Representation Theorem -/

/-- **Brownian Martingale Representation Theorem ([karatzasshreve1991], Theorem 3.4.15).**
On the canonical continuous-path Wiener space `(C(ℝ≥0, ℝ), wienerFiltration, wienerMeasure)`,
every `wienerFiltration T`-strongly measurable square-integrable random variable `F` admits an
`L²` predictable representation `F =ᵐ Y₀ + ∫₀ᵀ Z_s dW_s` with constant `Y₀ = 𝔼[F]`.

This unconditionally discharges the `HasMartingaleRepresentation T` hypothesis used by
`existsUnique_wiener_bsde_of_mrt`, `existsUnique_decoupled_wiener_fbsde`,
`existsUnique_coupled_wiener_fbsde_small_horizon`, and `existsUnique_stochastic_adjoint`.
Adapted; differs from [karatzasshreve1991] in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Theorem 3.4.15, Martingale representation theorem"
  (relation := adapted)]
theorem hasMartingaleRepresentation_wiener (T : ℝ≥0) : HasMartingaleRepresentation T := by
  intro F hFm hFmem
  refine exists_wiener_mrt_of_trig_incr_mem T ?_ F hFm hFmem
  intro k s α hs_mono hs0 hs_le
  let v : ℝ := ∑ q : Fin k, α q ^ 2 * ((s q.succ : ℝ) - (s q.castSucc : ℝ)) / 2
  obtain ⟨⟨Zc, hZc⟩, ⟨Zs, hZs⟩⟩ := wiener_step_trig_exp_repr k s α hs_mono hs0 hs_le
  constructor
  · refine ⟨Real.exp (-v) • Zc, Real.exp (-v), ?_⟩
    filter_upwards [hZc, Lp.coeFn_smul (Real.exp (-v)) (wienerItoIntegral T Zc)]
      with ω hc hsm
    have hmap : wienerItoIntegral T (Real.exp (-v) • Zc) ω =
        Real.exp (-v) * wienerItoIntegral T Zc ω := by
      rw [map_smul]; exact hsm
    rw [hmap, ← hc]
    have hcancel : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
    linear_combination -hcancel * Real.cos (∑ q : Fin k, α q * (ω (s q.succ) - ω (s q.castSucc)))
  · refine ⟨Real.exp (-v) • Zs, 0, ?_⟩
    filter_upwards [hZs, Lp.coeFn_smul (Real.exp (-v)) (wienerItoIntegral T Zs)]
      with ω hs hsm
    have hmap : wienerItoIntegral T (Real.exp (-v) • Zs) ω =
        Real.exp (-v) * wienerItoIntegral T Zs ω := by
      rw [map_smul]; exact hsm
    rw [hmap, ← hs, zero_add]
    have hcancel : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
    linear_combination -hcancel * Real.sin (∑ q : Fin k, α q * (ω (s q.succ) - ω (s q.castSucc)))

/-- **Unconditional Pardoux–Peng BSDE theorem on canonical Wiener space ([pardouxpeng1990]).**
Follows immediately from `existsUnique_wiener_bsde_of_mrt` and
`hasMartingaleRepresentation_wiener`.
Adapted; differs from [pardouxpeng1990] in formalization scope. -/
@[main_result, cite pardouxpeng1990 "Theorem 3.1, Existence and uniqueness of Lipschitz BSDEs"
  (relation := adapted)]
theorem existsUnique_wiener_bsde {T : ℝ≥0} {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure) :
    (∃ Y Z β Y₀, IsWienerBSDESolution T f ξ Y Z β Y₀ ∧
      IsStronglyPredictable wienerFiltration Y) ∧
      ∀ Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀,
        IsWienerBSDESolution T f ξ Y₁ Z₁ β₁ Y₁₀ →
        IsWienerBSDESolution T f ξ Y₂ Z₂ β₂ Y₂₀ →
        (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧
          Z₁ = Z₂ ∧ β₁ = β₂ ∧ (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) :=
  existsUnique_wiener_bsde_of_mrt (hasMartingaleRepresentation_wiener T)
    hf_meas hf_lip hf0 hξ_meas hξ_mem

end OptimizationDynamics.OptimalControl.Stochastic
