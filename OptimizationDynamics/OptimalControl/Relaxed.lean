/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.FilippovCesari
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import OptimizationDynamics.Foundations.Analysis.Convex.Compact
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannPurification
import OptimizationDynamics.Foundations.MeasureTheory.Measure.AtomlessRegular
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Products

/-!
# Relaxed Controls, Young Measures, and Relaxation Density

This module formalizes roadmap item **13.13** (Relaxed controls and Young-measure relaxation) for
Bolza optimal control problems on a finite time horizon `[a, b]` with compact Polish Borel control
space `U` and finite-dimensional real Hilbert state space `E`.

## Main definitions

* `OptimizationDynamics.OptimalControl.IsRelaxedControl`: weak measurability of a Young-measure
  control `ν : ℝ → ProbabilityMeasure U` against continuous test functions `C(U, ℝ)`.
* `OptimizationDynamics.OptimalControl.relaxedDrift`,
  `OptimizationDynamics.OptimalControl.relaxedCost`,
  `OptimizationDynamics.OptimalControl.relaxedBolzaCost`: Young-measure-averaged dynamics, running
  cost, and Bolza objective.
* `OptimizationDynamics.OptimalControl.IsRelaxedAdmissiblePair`: admissible AC state-measure pairs.
* `OptimizationDynamics.OptimalControl.ChatteringControl`: finite-cardinality Carathéodory
  chattering controls `(w, u) ∈ Δ_{m-1} × U^m`.

## Main results

* `OptimizationDynamics.OptimalControl.exists_relaxed_optimal_control`: Warga's relaxed existence
  theorem — without any velocity-cost convexity assumption, a global minimizer exists among all
  relaxed admissible pairs, realized by a measurable Carathéodory chattering control.
* `OptimizationDynamics.OptimalControl.exists_ordinary_approximation_of_relaxed`: Filippov–Ważewski
  relaxation density theorem — under uniform state Lipschitz continuity, every relaxed trajectory
  and cost can be simultaneously approximated arbitrarily closely by an ordinary admissible pair.
* `OptimizationDynamics.OptimalControl.inf_ordinary_eq_min_relaxed`: zero relaxation gap — the
  infimum of the ordinary Bolza problem equals the attained relaxed minimum.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamics.OptimalControl

section Definitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace U] [MeasurableSpace U]

/-- A Young-measure (relaxed) control `ν : ℝ → ProbabilityMeasure U` is weakly measurable if for
every continuous test function `φ : C(U, ℝ)`, the scalar map `t ↦ ∫ u, φ u ∂(ν t : Measure U)` is
measurable. On compact Polish spaces, this coincides with Giry/Markov kernel measurability and Borel
measurability in the Prokhorov metric. -/
def IsRelaxedControl (ν : ℝ → ProbabilityMeasure U) : Prop :=
  ∀ φ : C(U, ℝ), Measurable fun t ↦ ∫ u, φ u ∂(ν t : Measure U)

/-- Relaxed drift `(t, x) ↦ ∫ u, f t x u ∂(ν t)` induced by a Young-measure control `ν`. -/
def relaxedDrift (f : ℝ → E → U → E) (ν : ℝ → ProbabilityMeasure U) (t : ℝ) (x : E) : E :=
  ∫ u, f t x u ∂(ν t : Measure U)

/-- Relaxed running cost `(t, x) ↦ ∫ u, L t x u ∂(ν t)` induced by a Young-measure control `ν`. -/
def relaxedCost (L : ℝ → E → U → ℝ) (ν : ℝ → ProbabilityMeasure U) (t : ℝ) (x : E) : ℝ :=
  ∫ u, L t x u ∂(ν t : Measure U)

/-- Relaxed Bolza objective `Φ(x b) + ∫ t in a..b, ∫ u, L t (x t) u ∂(ν t)`. -/
def relaxedBolzaCost (L : ℝ → E → U → ℝ) (Φ : E → ℝ) (a b : ℝ)
    (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U) : ℝ :=
  Φ (x b) + ∫ t in a..b, relaxedCost L ν t (x t)

/-- An admissible relaxed control pair `(x, ν)` on `[a, b]` starting at `x₀`: `ν` is a weakly
measurable Young-measure control, `x` is absolutely continuous on `[a, b]` with `x a = x₀`, and
`x'(t) = ∫ u, f t (x t) u ∂(ν t)` almost everywhere on `[a, b]`. -/
def IsRelaxedAdmissiblePair (f : ℝ → E → U → E) (a b : ℝ) (x₀ : E)
    (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U) : Prop :=
  IsRelaxedControl ν ∧ x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (relaxedDrift f ν t (x t)) t

/-- Nonnegative real weights on `Fin m` summing to `1` (the `(m - 1)`-simplex). -/
abbrev SimplexWeights (m : ℕ) : Type :=
  {w : Fin m → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Finite-cardinality Carathéodory chattering controls: simplex weights in `ℝ^m` paired with an
`m`-tuple of ordinary controls in `U`. -/
abbrev ChatteringControl (U : Type*) (m : ℕ) : Type _ :=
  SimplexWeights m × (Fin m → U)

/-- Relaxed drift induced by a chattering control `(w, u)`. -/
def chatteringDrift (f : ℝ → E → U → E) {m : ℕ}
    (t : ℝ) (x : E) (p : ChatteringControl U m) : E :=
  ∑ i : Fin m, p.1.1 i • f t x (p.2 i)

/-- Relaxed running cost induced by a chattering control `(w, u)`. -/
def chatteringCost (L : ℝ → E → U → ℝ) {m : ℕ}
    (t : ℝ) (x : E) (p : ChatteringControl U m) : ℝ :=
  ∑ i : Fin m, p.1.1 i * L t x (p.2 i)

/-- The atomic probability measure `∑ i, wᵢ δ_{uᵢ}` represented by a chattering control `(w, u)`. -/
def chatteringMeasure {m : ℕ}
    (p : ChatteringControl U m) : ProbabilityMeasure U :=
  ⟨∑ i : Fin m, ENNReal.ofReal (p.1.1 i) • Measure.dirac (p.2 i), by
    refine ⟨?_⟩
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    have hnonneg : ∀ i, 0 ≤ p.1.1 i := p.1.2.1
    have hsum : ∑ i : Fin m, p.1.1 i = 1 := p.1.2.2
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnonneg i), hsum, ENNReal.ofReal_one]⟩

end Definitions

section ChatteringInstances

/-- The standard simplex `{w : Fin m → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}` is compact. -/
instance instCompactSpaceSimplexWeights (m : ℕ) :
    CompactSpace (SimplexWeights m) := by
  have heq : {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hw_nn, hw_sum⟩
      exact ⟨⟨Finsupp.equivFunOnFinite.symm w, fun i ↦ hw_nn i,
        by simpa [Finsupp.sum_fintype] using hw_sum⟩, by ext i; rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.weights_nonneg, t.total_of_fintype⟩
  have hcomp : IsCompact {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    rw [heq]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous
  exact isCompact_iff_compactSpace.mp hcomp

/-- A nonempty simplex subtype for positive dimension `m ≥ 1`. -/
instance instNonemptySimplexWeights (m : ℕ) [NeZero m] :
    Nonempty (SimplexWeights m) :=
  ⟨⟨fun i ↦ if i = 0 then (1 : ℝ) else 0, fun i ↦ by dsimp; split_ifs <;> norm_num, by simp⟩⟩

private def clampIcc (a b : ℝ) (hab : a ≤ b) (t : ℝ) : ℝ :=
  (projIcc a b hab t : ℝ)

private theorem clampIcc_mem (a b : ℝ) (hab : a ≤ b) (t : ℝ) :
    clampIcc a b hab t ∈ Icc a b :=
  (projIcc a b hab t).2

private theorem continuous_clampIcc (a b : ℝ) (hab : a ≤ b) :
    Continuous (clampIcc a b hab) :=
  continuous_subtype_val.comp continuous_projIcc

private theorem clampIcc_of_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) :
    clampIcc a b hab t = t :=
  congrArg Subtype.val (projIcc_of_mem hab ht)

/-- A chattering control `(w, u)` evaluates to the weighted sum of `f` and `L`, and its image
over `ChatteringControl U (finrank ℝ (E × ℝ) + 1)` coincides with `convexHull ℝ (range (f, L))`. -/
theorem range_chattering_eq_convexHull
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → U → E} {L : ℝ → E → U → ℝ} (t : ℝ) (x : E) :
    Set.range (fun p : ChatteringControl U (Module.finrank ℝ (E × ℝ) + 1) ↦
      (chatteringDrift f t x p, chatteringCost L t x p)) =
      convexHull ℝ (Set.range fun u : U ↦ (f t x u, L t x u)) := by
  let m := Module.finrank ℝ (E × ℝ) + 1
  apply Subset.antisymm
  · rintro _ ⟨⟨w, u⟩, rfl⟩
    have heq : (chatteringDrift f t x (w, u), chatteringCost L t x (w, u)) =
        ∑ i : Fin m, w.1 i • (f t x (u i), L t x (u i)) := by
      rw [Prod.ext_iff]; constructor
      · simp [chatteringDrift, Prod.fst_sum]; rfl
      · simp [chatteringCost, Prod.snd_sum, smul_eq_mul]; rfl
    change (chatteringDrift f t x (w, u), chatteringCost L t x (w, u)) ∈ _
    rw [heq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ w.2.1 i) w.2.2
      (fun i _ ↦ subset_convexHull ℝ _ ⟨u i, rfl⟩)
  · intro q hq
    obtain ⟨w, z, hw, hsum, hz, rfl⟩ := exists_convexCombination_finrank_succ hq
    choose u hu using hz
    refine ⟨(⟨w, fun i ↦ (hw i).1, hsum⟩, u), ?_⟩
    rw [Prod.ext_iff]; constructor
    · simp only [chatteringDrift, Prod.fst_sum, Prod.smul_fst]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun q : E × ℝ ↦ w i • q.1) (hu i)
    · simp only [chatteringCost, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun q : E × ℝ ↦ w i * q.2) (hu i)

end ChatteringInstances

section ConvexityAndMeasurability

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Embedding an ordinary measurable control `u : ℝ → U` as Dirac Young measures `t ↦ δ_{u t}`
gives a relaxed control. -/
theorem isRelaxedControl_dirac {u : ℝ → U} (hu : Measurable u) :
    IsRelaxedControl (fun t ↦ (⟨Measure.dirac (u t), inferInstance⟩ : ProbabilityMeasure U)) := by
  intro φ
  change Measurable fun t ↦ ∫ z, φ z ∂(Measure.dirac (u t))
  simp_rw [integral_dirac (fun z ↦ φ z)]
  exact φ.continuous.measurable.comp hu

private theorem integral_chatteringMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {m : ℕ} (p : ChatteringControl U m) {φ : U → F} (hφ : Continuous φ) :
    ∫ u, φ u ∂(chatteringMeasure p : Measure U) = ∑ i : Fin m, p.1.1 i • φ (p.2 i) := by
  change ∫ u, φ u ∂(∑ i : Fin m, ENNReal.ofReal (p.1.1 i) • Measure.dirac (p.2 i)) = _
  rw [integral_finsetSum_measure fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac (fun z ↦ φ z) (p.2 i),
      ENNReal.toReal_ofReal (p.1.2.1 i)]
  · exact (hφ.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace φ)).smul_measure ENNReal.ofReal_lt_top.ne

/-- A chattering control family `p : ℝ → ChatteringControl U m` whose map is measurable induces a
weakly measurable Young-measure control `t ↦ chatteringMeasure (p t)`. -/
theorem isRelaxedControl_chattering {m : ℕ} {p : ℝ → ChatteringControl U m}
    (hp : Measurable p) :
    IsRelaxedControl (fun t ↦ chatteringMeasure (p t)) := by
  intro φ
  have hfun : (fun t ↦ ∫ u, φ u ∂(chatteringMeasure (p t) : Measure U)) =
      fun t ↦ ∑ i : Fin m, (p t).1.1 i * φ ((p t).2 i) := by
    ext t
    simpa only [smul_eq_mul] using integral_chatteringMeasure (p t) φ.continuous
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hw : Measurable fun t ↦ (p t).1.1 i :=
    (continuous_apply i).measurable.comp (continuous_subtype_val.measurable.comp hp.fst)
  have hu : Measurable fun t ↦ φ ((p t).2 i) :=
    φ.continuous.measurable.comp ((continuous_apply i).measurable.comp hp.snd)
  exact hw.mul hu

/-- If `t ↦ (ν t : Measure U)` is Giry-measurable, then `ν` is weakly measurable. -/
theorem isRelaxedControl_of_measurable_measure {ν : ℝ → ProbabilityMeasure U}
    (hν : Measurable fun t ↦ (ν t : Measure U)) : IsRelaxedControl ν := by
  intro φ
  have hφ_pos : Measurable fun t ↦
      (∫⁻ u, ENNReal.ofReal (φ u) ∂(ν t : Measure U)).toReal :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      φ.continuous.measurable)).comp hν |>.ennreal_toReal
  have hφ_neg : Measurable fun t ↦
      (∫⁻ u, ENNReal.ofReal (-φ u) ∂(ν t : Measure U)).toReal :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      φ.continuous.neg.measurable)).comp hν |>.ennreal_toReal
  have hfun : (fun t ↦ ∫ u, φ u ∂(ν t : Measure U)) = fun t ↦
      (∫⁻ u, ENNReal.ofReal (φ u) ∂(ν t : Measure U)).toReal -
        (∫⁻ u, ENNReal.ofReal (-φ u) ∂(ν t : Measure U)).toReal := by
    ext t
    have hint : Integrable (fun u ↦ φ u) (ν t : Measure U) :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  rw [hfun]
  exact hφ_pos.sub hφ_neg

/-- Any ordinary admissible Bolza pair embeds into relaxed admissible pairs with the same
trajectory and cost via Dirac Young measures. -/
theorem isRelaxedAdmissiblePair_dirac {f : ℝ → E → U → E} {a b : ℝ} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U} (hadm : IsBolzaAdmissiblePair f a b x₀ x u) :
    IsRelaxedAdmissiblePair f a b x₀ x
      (fun t ↦ (⟨Measure.dirac (u t), inferInstance⟩ : ProbabilityMeasure U)) := by
  refine ⟨isRelaxedControl_dirac hadm.1, hadm.2.1, hadm.2.2.1, ?_⟩
  filter_upwards [hadm.2.2.2] with t ht
  have heq : relaxedDrift f
      (fun s ↦ (⟨Measure.dirac (u s), inferInstance⟩ : ProbabilityMeasure U)) t (x t) =
      f t (x t) (u t) := by
    dsimp only [relaxedDrift, ProbabilityMeasure.coe_mk]
    exact integral_dirac (fun z ↦ f t (x t) z) (u t)
  rwa [heq]

/-- Integrating a continuous vector-valued function `(f t x ·, L t x ·)` against any probability
measure on compact `U` produces a point inside the convex hull of its control range. -/
theorem relaxed_velocity_mem_convexHull
    {f : ℝ → E → U → E} {L : ℝ → E → U → ℝ}
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (t : ℝ) (x : E) (μ : ProbabilityMeasure U) :
    (relaxedDrift f (fun _ ↦ μ) t x, relaxedCost L (fun _ ↦ μ) t x) ∈
      convexHull ℝ (Set.range fun u : U ↦ (f t x u, L t x u)) := by
  let S : Set (E × ℝ) := Set.range fun u : U ↦ (f t x u, L t x u)
  let K : Set (E × ℝ) := convexHull ℝ S
  have hg_cont : Continuous (fun u : U ↦ (f t x u, L t x u)) :=
    (hf_cont.comp ((continuous_const (y := (t, x))).prodMk continuous_id)).prodMk
      (hL_cont.comp ((continuous_const (y := (t, x))).prodMk continuous_id))
  have hS_comp : IsCompact S := isCompact_range hg_cont
  have hK_closed : IsClosed K := hS_comp.convexHull_real.isClosed
  have hK_conv : Convex ℝ K := convex_convexHull ℝ S
  have hg_int : Integrable (fun u : U ↦ (f t x u, L t x u)) (μ : Measure U) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmem := hK_conv.integral_mem hK_closed
    (Eventually.of_forall fun u ↦ subset_convexHull ℝ S ⟨u, rfl⟩) hg_int
  have hfst : ∫ u, f t x u ∂(μ : Measure U) =
      (∫ u, (f t x u, L t x u) ∂(μ : Measure U)).1 := by
    simpa only [ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ E ℝ).integral_comp_comm hg_int
  have hsnd : ∫ u, L t x u ∂(μ : Measure U) =
      (∫ u, (f t x u, L t x u) ∂(μ : Measure U)).2 := by
    simpa only [ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ E ℝ).integral_comp_comm hg_int
  dsimp only [relaxedDrift, relaxedCost]
  rw [hfst, hsnd]
  exact hmem

private theorem measurable_relaxed_cont_real_on
    {ν : ℝ → ProbabilityMeasure U} (hν : IsRelaxedControl ν)
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → U → ℝ}
    (hg_cont : Continuous (fun p : ℝ × U ↦ g p.1 p.2)) :
    Measurable fun t ↦ ∫ u, g (clampIcc a b hab t) u ∂(ν t : Measure U) := by
  let proj : ℝ → ℝ := clampIcc a b hab
  have hproj_mem : ∀ t, proj t ∈ Icc a b := fun t ↦ clampIcc_mem a b hab t
  have hproj_cont : Continuous proj := continuous_clampIcc a b hab
  have hg_unif : UniformContinuousOn (fun p : ℝ × U ↦ g p.1 p.2) (Icc a b ×ˢ univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hg_cont.continuousOn
  let stepFun : ℕ → ℝ → ℝ := fun n t ↦
    let N := n + 1
    let k := min (Nat.floor ((proj t - a) / ((b - a) / N))) n
    let tk := a + k * ((b - a) / N)
    ∫ u, (⟨g tk, hg_cont.comp (continuous_const.prodMk continuous_id)⟩ : C(U, ℝ)) u
      ∂(ν t : Measure U)
  have hstep_m : ∀ n, Measurable (stepFun n) := by
    intro n
    let N := n + 1
    let idx : ℝ → ℕ := fun t ↦ min (Nat.floor ((proj t - a) / ((b - a) / N))) n
    let φ : ℕ → C(U, ℝ) := fun j ↦
      ⟨fun u ↦ g (a + j * ((b - a) / N)) u,
        hg_cont.comp (continuous_const.prodMk continuous_id)⟩
    have hidx : Measurable idx :=
      (Nat.measurable_floor.comp ((hproj_cont.measurable.sub_const a).div_const _)).min
        measurable_const
    have hsum : stepFun n = fun t ↦ ∑ j ∈ Finset.range (n + 1),
        if idx t = j then ∫ u, (φ j) u ∂(ν t : Measure U) else 0 := by
      ext t
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range, Nat.lt_succ_iff, min_le_right, ↓reduceIte,
        stepFun, idx, φ]
      rfl
    rw [hsum]
    refine Finset.measurable_sum (Finset.range (n + 1)) fun j _ ↦ ?_
    exact Measurable.ite ((measurableSet_singleton j).preimage hidx) (hν (φ j)) measurable_const
  have hlim_proj : Tendsto (fun n t ↦ stepFun n t) atTop
      (𝓝 fun t ↦ ∫ u, g (proj t) u ∂(ν t : Measure U)) := by
    rw [tendsto_pi_nhds]
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg_unif ε hε
    by_cases heq : a = b
    · refine ⟨0, fun n _ ↦ ?_⟩
      have hpa : proj t = a := by
        have hm := hproj_mem t
        linarith [hm.1, hm.2]
      dsimp only [stepFun]
      simp only [ContinuousMap.coe_mk, heq, sub_self, zero_div, Nat.floor_zero, zero_min,
        Nat.cast_zero, zero_mul, add_zero, hpa, dist_self]
      exact hε
    have hab_lt : a < b := lt_of_le_of_ne hab heq
    obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨M, fun n hn ↦ ?_⟩
    let N : ℝ := (n : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    let h : ℝ := (b - a) / N
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) hN_pos
    let k := min (Nat.floor ((proj t - a) / h)) n
    let tk := a + (k : ℝ) * h
    have htk_mem : tk ∈ Icc a b := by
      have hkh_nn : 0 ≤ (k : ℝ) * h := by positivity
      refine ⟨by dsimp [tk]; linarith, ?_⟩
      have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr (min_le_right _ _)
      have hk_le' : (k : ℝ) ≤ N := hk_le.trans (by linarith)
      calc tk = a + (k : ℝ) * ((b - a) / N) := rfl
        _ ≤ a + N * ((b - a) / N) := by gcongr
        _ = b := by field_simp; ring
    have hdist_t : |proj t - tk| ≤ h := by
      have hm := hproj_mem t
      have hq_nn : 0 ≤ (proj t - a) / h := div_nonneg (sub_nonneg.mpr hm.1) hh_pos.le
      by_cases hfl : Nat.floor ((proj t - a) / h) ≤ n
      · have hk_eq : k = Nat.floor ((proj t - a) / h) := min_eq_left hfl
        have hfl_le : (k : ℝ) ≤ (proj t - a) / h := hk_eq ▸ Nat.floor_le hq_nn
        have hlt_fl : (proj t - a) / h < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one _
        have h1 : tk ≤ proj t := by
          dsimp [tk]; linarith [(le_div_iff₀ hh_pos).mp hfl_le]
        have h2 : proj t < tk + h := by
          dsimp [tk]; linarith [(div_lt_iff₀ hh_pos).mp hlt_fl]
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      · have hn_lt : n < Nat.floor ((proj t - a) / h) := Nat.lt_of_not_ge hfl
        have hge : (n : ℝ) ≤ (proj t - a) / h := by
          have : (n + 1 : ℕ) ≤ Nat.floor ((proj t - a) / h) := hn_lt
          have h1 : ((n + 1 : ℕ) : ℝ) ≤ (proj t - a) / h :=
            (Nat.le_floor_iff hq_nn).mp this
          push_cast at h1; linarith
        have hk_eq : k = n := min_eq_right (le_of_lt hn_lt)
        have h1 : tk ≤ proj t := by
          dsimp [tk]; rw [hk_eq]; linarith [(le_div_iff₀ hh_pos).mp hge]
        have h2 : proj t ≤ tk + h := by
          dsimp [tk]; rw [hk_eq]
          calc proj t ≤ b := hm.2
            _ = a + N * h := by dsimp [h]; field_simp; ring
            _ = a + (n : ℝ) * h + h := by dsimp [N]; ring
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
    have hh_lt : h < δ := by
      have hM_lt : (b - a) / δ < N := hM.trans (by
        have : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
        dsimp [N]; linarith)
      dsimp [h]
      exact (div_lt_comm₀ hδ_pos hN_pos).mp hM_lt
    have hpt_close : ∀ u : U, |g tk u - g (proj t) u| < ε := by
      intro u
      have := hδ (tk, u) ⟨htk_mem, mem_univ _⟩ (proj t, u) ⟨hproj_mem t, mem_univ _⟩ (by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa using hδ_pos⟩
        rw [Real.dist_eq, abs_sub_comm]
        exact hdist_t.trans_lt hh_lt)
      simpa only [Real.dist_eq] using this
    have hint1 : Integrable (fun u ↦ g tk u) (ν t : Measure U) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u ↦ g (proj t) u) (ν t : Measure U) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdiff : dist (stepFun n t) (∫ u, g (proj t) u ∂(ν t : Measure U)) ≤
        ∫ u, |g tk u - g (proj t) u| ∂(ν t : Measure U) := by
      rw [Real.dist_eq]
      have hstep_eq : stepFun n t = ∫ u, g tk u ∂(ν t : Measure U) := by
        dsimp only [stepFun, k, tk, h, N]
        simp only [ContinuousMap.coe_mk, Nat.cast_add, Nat.cast_one]
      rw [hstep_eq, ← integral_sub hint1 hint2]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun u ↦ g tk u - g (proj t) u)
    have hneU : Nonempty U := by
      by_contra hne
      have := not_nonempty_iff.mp hne
      have h1 : (ν t : Measure U) univ = 1 :=
        (inferInstance : IsProbabilityMeasure (ν t : Measure U)).measure_univ
      rw [eq_empty_of_isEmpty univ, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (((hg_cont.comp (continuous_const.prodMk continuous_id)).sub
        (hg_cont.comp (continuous_const.prodMk continuous_id))).abs.continuousOn)
    have hle_max : ∫ u, |g tk u - g (proj t) u| ∂(ν t : Measure U) ≤
        |g tk u₀ - g (proj t) u₀| := by
      calc ∫ u, |g tk u - g (proj t) u| ∂(ν t : Measure U)
        _ ≤ ∫ _, |g tk u₀ - g (proj t) u₀| ∂(ν t : Measure U) :=
            integral_mono (hint1.sub hint2).norm (integrable_const _) fun u ↦
              hu₀ (mem_univ u)
        _ = |g tk u₀ - g (proj t) u₀| := by simp
    exact (hdiff.trans hle_max).trans_lt (hpt_close u₀)
  exact measurable_of_tendsto_metrizable hstep_m hlim_proj

private theorem measurable_relaxed_cont_real
    {ν : ℝ → ProbabilityMeasure U} (hν : IsRelaxedControl ν)
    {g : ℝ → U → ℝ} (hg_cont : Continuous (fun p : ℝ × U ↦ g p.1 p.2)) :
    Measurable fun t ↦ ∫ u, g t u ∂(ν t : Measure U) := by
  let G : ℕ → ℝ → ℝ := fun K t ↦
    if t ∈ Icc (-(K : ℝ)) K then
      ∫ u, g (clampIcc (-(K : ℝ)) K (by linarith : -(K : ℝ) ≤ K) t) u ∂(ν t : Measure U)
    else 0
  have hG_meas : ∀ K : ℕ, Measurable (G K) := fun K ↦
    Measurable.ite measurableSet_Icc
      (measurable_relaxed_cont_real_on hν (by linarith) hg_cont) measurable_const
  have hG_lim : Tendsto G atTop (𝓝 fun t ↦ ∫ u, g t u ∂(ν t : Measure U)) := by
    rw [tendsto_pi_nhds]
    intro t
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt |t|
    refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
    have hK_le : |t| ≤ K := hK₀.le.trans (Nat.cast_le.mpr hK)
    have ht_mem : t ∈ Icc (-(K : ℝ)) K := abs_le.mp hK_le
    simp only [G, ht_mem, ↓reduceIte, clampIcc_of_mem _ ht_mem]
  exact measurable_of_tendsto_metrizable hG_meas hG_lim

private theorem integrableOn_relaxed_cont_real [Nonempty U]
    {ν : ℝ → ProbabilityMeasure U} (hν : IsRelaxedControl ν)
    {a b : ℝ} {g : ℝ → U → ℝ} (hg_cont : Continuous (fun p : ℝ × U ↦ g p.1 p.2)) :
    IntegrableOn (fun t ↦ ∫ u, g t u ∂(ν t : Measure U)) (Icc a b) := by
  have hm := measurable_relaxed_cont_real hν hg_cont
  by_cases hab : a ≤ b
  · obtain ⟨⟨t₀, u₀⟩, -, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      (⟨(a, Classical.arbitrary U), ⟨left_mem_Icc.mpr hab, mem_univ _⟩⟩)
      hg_cont.abs.continuousOn
    refine (integrableOn_const (C := |g t₀ u₀|) (hs := measure_Icc_lt_top.ne)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hint : Integrable (fun u ↦ g t u) (ν t : Measure U) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ‖∫ u, g t u ∂(ν t : Measure U)‖
      _ ≤ ∫ u, ‖g t u‖ ∂(ν t : Measure U) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, |g t₀ u₀| ∂(ν t : Measure U) :=
          integral_mono hint.norm (integrable_const _) fun u ↦ by
            have hm_le : |g t u| ≤ |g t₀ u₀| := hmax (⟨ht, mem_univ u⟩ : (t, u) ∈ Icc a b ×ˢ univ)
            simpa only [Real.norm_eq_abs] using hm_le
      _ = |g t₀ u₀| := by simp
  · rw [Icc_eq_empty hab]
    exact integrableOn_empty

private theorem measurable_relaxed_cont_vec
    {ν : ℝ → ProbabilityMeasure U} (hν : IsRelaxedControl ν)
    {g : ℝ → U → E} (hg_cont : Continuous (fun p : ℝ × U ↦ g p.1 p.2)) :
    @Measurable ℝ E _ (borel E) (fun t ↦ ∫ u, g t u ∂(ν t : Measure U)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let b := stdOrthonormalBasis ℝ E
  have hfun : (fun t ↦ ∫ u, g t u ∂(ν t : Measure U)) =
      fun t ↦ ∑ i, (∫ u, ⟪b i, g t u⟫_ℝ ∂(ν t : Measure U)) • b i := by
    ext t
    have hint : Integrable (fun u ↦ g t u) (ν t : Measure U) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    conv_lhs => rw [← b.sum_repr' (∫ u, g t u ∂(ν t : Measure U))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact ((innerSL ℝ (b i)).integral_comp_comm hint).symm
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hcomp_cont : Continuous (fun p : ℝ × U ↦ ⟪b i, g p.1 p.2⟫_ℝ) :=
    continuous_const.inner hg_cont
  exact (measurable_relaxed_cont_real hν hcomp_cont).smul_const (b i)

private theorem integrableOn_relaxed_cont_vec [Nonempty U]
    {ν : ℝ → ProbabilityMeasure U} (hν : IsRelaxedControl ν)
    {a b : ℝ} {g : ℝ → U → E} (hg_cont : Continuous (fun p : ℝ × U ↦ g p.1 p.2)) :
    IntegrableOn (fun t ↦ ∫ u, g t u ∂(ν t : Measure U)) (Icc a b) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hm : AEStronglyMeasurable (fun t ↦ ∫ u, g t u ∂(ν t : Measure U)) volume :=
    (measurable_relaxed_cont_vec hν hg_cont).aestronglyMeasurable
  by_cases hab : a ≤ b
  · obtain ⟨⟨t₀, u₀⟩, -, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      (⟨(a, Classical.arbitrary U), ⟨left_mem_Icc.mpr hab, mem_univ _⟩⟩)
      hg_cont.norm.continuousOn
    refine (integrableOn_const (C := ‖g t₀ u₀‖) (hs := measure_Icc_lt_top.ne)).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hint : Integrable (fun u ↦ g t u) (ν t : Measure U) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ‖∫ u, g t u ∂(ν t : Measure U)‖
      _ ≤ ∫ u, ‖g t u‖ ∂(ν t : Measure U) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖g t₀ u₀‖ ∂(ν t : Measure U) :=
          integral_mono hint.norm (integrable_const _) fun u ↦
            (hmax (⟨ht, mem_univ u⟩ : (t, u) ∈ Icc a b ×ˢ univ) : ‖g t u‖ ≤ ‖g t₀ u₀‖)
      _ = ‖g t₀ u₀‖ := by simp
  · rw [Icc_eq_empty hab]
    exact integrableOn_empty

end ConvexityAndMeasurability

section RelaxationTheorems

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

/-- Uniform a priori Grönwall state bound for relaxed trajectories under linear growth. -/
theorem relaxed_state_norm_le_of_linearGrowth
    {f : ℝ → E → U → E} {a b : ℝ} (hab : a ≤ b) {x₀ : E} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    {x : ℝ → E} {ν : ℝ → ProbabilityMeasure U}
    (hadm : IsRelaxedAdmissiblePair f a b x₀ x ν) :
    ∀ t ∈ Icc a b, ‖x t‖ ≤ (‖x₀‖ + C * (b - a)) * Real.exp (C * (b - a)) := by
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hab] using hadm.2.2.1.continuousOn
  let x' : ℝ → E := fun t ↦ x (clampIcc a b hab t)
  have hx'_cont : Continuous x' :=
    hx_cont.comp_continuous (continuous_clampIcc a b hab) (fun t ↦ clampIcc_mem a b hab t)
  have hg_cont : Continuous (fun p : ℝ × U ↦ f p.1 (x' p.1) p.2) :=
    hf_cont.comp ((continuous_fst.prodMk (hx'_cont.comp continuous_fst)).prodMk continuous_snd)
  have hf_int' : IntegrableOn (fun t ↦ relaxedDrift f ν t (x' t)) (Icc a b) :=
    integrableOn_relaxed_cont_vec hadm.1 hg_cont
  have hf_int : IntegrableOn (fun t ↦ relaxedDrift f ν t (x t)) (Icc a b) := by
    refine hf_int'.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    dsimp only [x', relaxedDrift]
    rw [clampIcc_of_mem hab ht]
  have hint_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hf_int).mp ⟨hadm.2.2.1, hadm.2.2.2⟩
  let M : ℝ := ‖x₀‖ + C * (b - a)
  have hgron : ∀ t ∈ Icc a b, ‖x t‖ ≤ M + ∫ s in a..t, C * ‖x s‖ := by
    intro t ht
    have hnorm_int : IntegrableOn (fun s ↦ ‖x s‖) (Icc a b) :=
      hx_cont.norm.integrableOn_Icc
    have hC_int : IntegrableOn (fun _ : ℝ ↦ C) (Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hCx_int : IntegrableOn (fun s ↦ C * ‖x s‖) (Icc a b) :=
      hnorm_int.const_mul C
    have h2 : IntervalIntegrable (fun s ↦ C * (1 + ‖x s‖)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hC_int.add hCx_int).congr_fun (fun s _ ↦ by dsimp; ring) measurableSet_Icc).mono_set
          (Icc_subset_Icc_right ht.2))
    have hnorm_pt : ∀ s ∈ Ioc a t, ‖relaxedDrift f ν s (x s)‖ ≤ C * (1 + ‖x s‖) := by
      intro s hs
      have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hf_s_int : Integrable (fun u ↦ f s (x s) u) (ν s : Measure U) :=
        (hf_cont.comp ((continuous_const (y := (s, x s))).prodMk
          continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ‖relaxedDrift f ν s (x s)‖
        _ ≤ ∫ u, ‖f s (x s) u‖ ∂(ν s : Measure U) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, C * (1 + ‖x s‖) ∂(ν s : Measure U) :=
            integral_mono hf_s_int.norm (integrable_const _) fun u ↦ hf_growth s hsI (x s) u
        _ = C * (1 + ‖x s‖) := by simp
    have hC_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hC_int.mono_set (Icc_subset_Icc_right ht.2))
    have hCx_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hCx_int.mono_set (Icc_subset_Icc_right ht.2))
    calc ‖x t‖
      _ = ‖x₀ + ∫ s in a..t, relaxedDrift f ν s (x s)‖ := by
          rw [hint_eq t ht, hadm.2.1]
      _ ≤ ‖x₀‖ + ‖∫ s in a..t, relaxedDrift f ν s (x s)‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ∫ s in a..t, C * (1 + ‖x s‖) := by
          gcongr
          exact intervalIntegral.norm_integral_le_of_norm_le ht.1
            (Eventually.of_forall hnorm_pt) h2
      _ = ‖x₀‖ + (∫ _ in a..t, C) + ∫ s in a..t, C * ‖x s‖ := by
          have heq : (fun s ↦ C * (1 + ‖x s‖)) = fun s ↦ C + C * ‖x s‖ := by
            ext s; ring
          rw [heq, intervalIntegral.integral_add hC_i hCx_i]
          ring
      _ = ‖x₀‖ + C * (t - a) + ∫ s in a..t, C * ‖x s‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm C (t - a)]
      _ ≤ M + ∫ s in a..t, C * ‖x s‖ := by
          dsimp only [M]
          gcongr
          exact ht.2
  intro t ht
  have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hx_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hC) hgron t ht
  have hexp_eq : ∫ _ in a..t, C = C * (t - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hexp_eq] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC

/-- **Warga's Relaxed Control Existence Theorem (without convexity).**
Let `f : ℝ → E → U → E`, `L : ℝ → E → U → ℝ`, and `Φ : E → ℝ` be continuous on a finite-dimensional
real Hilbert state space `E` and compact metric Borel control space `U` over `[a, b]` (`a < b`).
If `f` and `L` satisfy uniform linear growth in `x` on `[a, b]`, then **without any velocity-cost
convexity assumption**, there exists a relaxed admissible pair `(x_opt, ν_opt)` attaining the global
minimum of `relaxedBolzaCost L Φ a b` over all relaxed admissible pairs `(x, ν)`. Moreover, `ν_opt`
is realized as a measurable Carathéodory chattering control with at most `finrank ℝ (E × ℝ) + 1`
atoms. -/
@[main_result, folklore]
theorem exists_relaxed_optimal_control
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_cont : Continuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hL_growth : ∀ t ∈ Icc a b, ∀ x u, |L t x u| ≤ C * (1 + ‖x‖)) :
    ∃ (x_opt : ℝ → E) (ν_opt : ℝ → ProbabilityMeasure U),
      IsRelaxedAdmissiblePair f a b x₀ x_opt ν_opt ∧
      ∀ (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U),
        IsRelaxedAdmissiblePair f a b x₀ x ν →
          relaxedBolzaCost L Φ a b x_opt ν_opt ≤ relaxedBolzaCost L Φ a b x ν := by
  let m : ℕ := Module.finrank ℝ (E × ℝ) + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let fChat : ℝ → E → ChatteringControl U m → E := chatteringDrift f
  let LChat : ℝ → E → ChatteringControl U m → ℝ := chatteringCost L
  have hfChat_cont : Continuous (fun p : (ℝ × E) × ChatteringControl U m ↦
      fChat p.1.1 p.1.2 p.2) := by
    dsimp only [fChat, chatteringDrift]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hw : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ p.2.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hf_i : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ f p.1.1 p.1.2 (p.2.2 i) :=
      hf_cont.comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
    exact hw.smul hf_i
  have hLChat_cont : Continuous (fun p : (ℝ × E) × ChatteringControl U m ↦
      LChat p.1.1 p.1.2 p.2) := by
    dsimp only [LChat, chatteringCost]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hw : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ p.2.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hL_i : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ L p.1.1 p.1.2 (p.2.2 i) :=
      hL_cont.comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
    exact hw.mul hL_i
  have hfChat_growth : ∀ t ∈ Icc a b, ∀ x p, ‖fChat t x p‖ ≤ C * (1 + ‖x‖) := by
    intro t ht x p
    calc ‖∑ i : Fin m, p.1.1 i • f t x (p.2 i)‖
      _ ≤ ∑ i : Fin m, ‖p.1.1 i • f t x (p.2 i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, p.1.1 i * ‖f t x (p.2 i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.1.2.1 i)]
      _ ≤ ∑ i : Fin m, p.1.1 i * (C * (1 + ‖x‖)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hf_growth t ht x (p.2 i)) (p.1.2.1 i)
      _ = (∑ i : Fin m, p.1.1 i) * (C * (1 + ‖x‖)) := (Finset.sum_mul _ _ _).symm
      _ = C * (1 + ‖x‖) := by rw [p.1.2.2, one_mul]
  have hLChat_growth : ∀ t ∈ Icc a b, ∀ x p, |LChat t x p| ≤ C * (1 + ‖x‖) := by
    intro t ht x p
    calc |∑ i : Fin m, p.1.1 i * L t x (p.2 i)|
      _ ≤ ∑ i : Fin m, |p.1.1 i * L t x (p.2 i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, p.1.1 i * |L t x (p.2 i)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (p.1.2.1 i)]
      _ ≤ ∑ i : Fin m, p.1.1 i * (C * (1 + ‖x‖)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hL_growth t ht x (p.2 i)) (p.1.2.1 i)
      _ = (∑ i : Fin m, p.1.1 i) * (C * (1 + ‖x‖)) := (Finset.sum_mul _ _ _).symm
      _ = C * (1 + ‖x‖) := by rw [p.1.2.2, one_mul]
  have hQ_conv : ∀ t ∈ Icc a b, ∀ x : E,
      Convex ℝ {q : E × ℝ | ∃ p : ChatteringControl U m,
        q.1 = fChat t x p ∧ LChat t x p ≤ q.2} := by
    intro t _ x q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hcsum
    rcases hq₁ with ⟨p₁, hp₁_eq, hp₁_le⟩
    rcases hq₂ with ⟨p₂, hp₂_eq, hp₂_le⟩
    have hm₁ : (fChat t x p₁, LChat t x p₁) ∈
        convexHull ℝ (Set.range fun u : U ↦ (f t x u, L t x u)) := by
      rw [← range_chattering_eq_convexHull]
      exact ⟨p₁, rfl⟩
    have hm₂ : (fChat t x p₂, LChat t x p₂) ∈
        convexHull ℝ (Set.range fun u : U ↦ (f t x u, L t x u)) := by
      rw [← range_chattering_eq_convexHull]
      exact ⟨p₂, rfl⟩
    have hcomb : c₁ • (fChat t x p₁, LChat t x p₁) + c₂ • (fChat t x p₂, LChat t x p₂) ∈
        convexHull ℝ (Set.range fun u : U ↦ (f t x u, L t x u)) :=
      (convex_convexHull ℝ _) hm₁ hm₂ hc₁ hc₂ hcsum
    rw [← range_chattering_eq_convexHull] at hcomb
    rcases hcomb with ⟨p, hp⟩
    refine ⟨p, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hp
      simpa [hp₁_eq, hp₂_eq] using h1.symm
    · have h2 := congrArg Prod.snd hp
      change chatteringCost L t x p = c₁ * chatteringCost L t x p₁ + c₂ * chatteringCost L t x p₂
        at h2
      change chatteringCost L t x p ≤ (c₁ • q₁ + c₂ • q₂).2
      rw [h2]
      exact add_le_add (mul_le_mul_of_nonneg_left hp₁_le hc₁)
        (mul_le_mul_of_nonneg_left hp₂_le hc₂)
  obtain ⟨x_opt, p_opt, hadm_opt, hmin_opt⟩ :=
    exists_filippov_cesari_optimal_control fChat LChat Φ hab x₀ hC
      hfChat_cont hLChat_cont hΦ_cont hfChat_growth hLChat_growth hQ_conv
  let ν_opt : ℝ → ProbabilityMeasure U := fun t ↦ chatteringMeasure (p_opt t)
  have hdrift_opt : ∀ t, relaxedDrift f ν_opt t (x_opt t) = fChat t (x_opt t) (p_opt t) := by
    intro t
    exact integral_chatteringMeasure (p_opt t)
      (hf_cont.comp ((continuous_const (y := (t, x_opt t))).prodMk continuous_id))
  have hcost_opt : ∀ t, relaxedCost L ν_opt t (x_opt t) = LChat t (x_opt t) (p_opt t) := by
    intro t
    exact (integral_chatteringMeasure (p_opt t)
      (hL_cont.comp ((continuous_const (y := (t, x_opt t))).prodMk continuous_id))).trans
      (Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _)
  have hadm_rel_opt : IsRelaxedAdmissiblePair f a b x₀ x_opt ν_opt := by
    refine ⟨isRelaxedControl_chattering hadm_opt.1, hadm_opt.2.1, hadm_opt.2.2.1, ?_⟩
    filter_upwards [hadm_opt.2.2.2] with t ht
    simpa only [hdrift_opt t] using ht
  refine ⟨x_opt, ν_opt, hadm_rel_opt, fun x ν hadm ↦ ?_⟩
  have hcost_opt_eq : relaxedBolzaCost L Φ a b x_opt ν_opt =
      bolzaCost LChat Φ a b x_opt p_opt := by
    simp only [relaxedBolzaCost, bolzaCost, hcost_opt]
  rw [hcost_opt_eq]
  -- Realize `(x, ν)` as a chattering admissible pair with same trajectory and cost
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hadm.2.2.1.continuousOn
  let x' : ℝ → E := fun t ↦ x (clampIcc a b hab.le t)
  have hx'_cont : Continuous x' :=
    hx_cont.comp_continuous (continuous_clampIcc a b hab.le) (fun t ↦ clampIcc_mem a b hab.le t)
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let g_f : ℝ → ChatteringControl U m → E := fun t p ↦ fChat t (x' t) p
  let g_L : ℝ → ChatteringControl U m → ℝ := fun t p ↦ LChat t (x' t) p
  have hg_f_meas : ∀ p, @Measurable ℝ E _ (borel E) (fun t ↦ g_f t p) := fun p ↦
    (hfChat_cont.comp ((continuous_id.prodMk hx'_cont).prodMk continuous_const)).measurable
  have hg_f_cont : ∀ t, Continuous (fun p ↦ g_f t p) := fun t ↦
    hfChat_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id)
  have hg_L_meas : ∀ p, Measurable (fun t ↦ g_L t p) := fun p ↦
    (hLChat_cont.comp ((continuous_id.prodMk hx'_cont).prodMk continuous_const)).measurable
  have hg_L_cont : ∀ t, Continuous (fun p ↦ g_L t p) := fun t ↦
    hLChat_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id)
  let v₁ : ℝ → E := fun t ↦ relaxedDrift f ν t (x' t)
  let v₂ : ℝ → ℝ := fun t ↦ relaxedCost L ν t (x' t)
  have hv₁_meas : @Measurable ℝ E _ (borel E) v₁ :=
    measurable_relaxed_cont_vec hadm.1
      (hf_cont.comp ((continuous_fst.prodMk (hx'_cont.comp continuous_fst)).prodMk continuous_snd))
  have hv₂_meas : Measurable v₂ :=
    measurable_relaxed_cont_real hadm.1
      (hL_cont.comp ((continuous_fst.prodMk (hx'_cont.comp continuous_fst)).prodMk continuous_snd))
  have hex_sel : ∀ t : ℝ, ∃ p : ChatteringControl U m, g_f t p = v₁ t ∧ g_L t p ≤ v₂ t := by
    intro t
    have hmem := relaxed_velocity_mem_convexHull hf_cont hL_cont t (x' t) (ν t)
    rw [← range_chattering_eq_convexHull] at hmem
    rcases hmem with ⟨p, hp⟩
    refine ⟨p, ?_, ?_⟩
    · exact congrArg Prod.fst hp
    · exact (congrArg Prod.snd hp).le
  obtain ⟨p, hp_meas, hp_spec⟩ :=
    filippov_measurable_selection hg_f_meas hg_f_cont hg_L_meas hg_L_cont
      hv₁_meas hv₂_meas hex_sel
  have hadm_p : IsBolzaAdmissiblePair fChat a b x₀ x p := by
    refine ⟨hp_meas, hadm.2.1, hadm.2.2.1, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hadm.2.2.2] with t ht hdt
    have h1 := (hp_spec t).1
    dsimp only [g_f, v₁, x'] at h1
    rw [clampIcc_of_mem hab.le ht] at h1
    simpa only [h1] using hdt
  have hcost_le : bolzaCost LChat Φ a b x p ≤ relaxedBolzaCost L Φ a b x ν := by
    have hLChat_int : IntegrableOn (fun t ↦ LChat t (x t) (p t)) (Icc a b) := by
      have hm_L : Measurable fun t ↦ LChat t (x' t) (p t) :=
        hLChat_cont.measurable.comp ((measurable_id.prodMk hx'_cont.measurable).prodMk hp_meas)
      have hx_norm_bd := relaxed_state_norm_le_of_linearGrowth hab.le hC hf_cont hf_growth hadm
      let R₀ := (‖x₀‖ + C * (b - a)) * Real.exp (C * (b - a))
      have h_eq_on : IntegrableOn (fun t ↦ LChat t (x' t) (p t)) (Icc a b) := by
        refine (integrableOn_const (C := C * (1 + R₀)) (hs := measure_Icc_lt_top.ne)).mono'
          hm_L.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]
        have hx't : ‖x' t‖ ≤ R₀ := by
          dsimp [x']; rw [clampIcc_of_mem hab.le ht]; exact hx_norm_bd t ht
        exact (hLChat_growth t ht (x' t) (p t)).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hx't) hC)
      exact h_eq_on.congr_fun
        (fun t ht ↦ by dsimp [x']; rw [clampIcc_of_mem hab.le ht]) measurableSet_Icc
    have hrel_int : IntegrableOn (fun t ↦ relaxedCost L ν t (x t)) (Icc a b) := by
      refine (integrableOn_relaxed_cont_real hadm.1 (g := fun t u ↦ L t (x' t) u)
        (hL_cont.comp ((continuous_fst.prodMk (hx'_cont.comp continuous_fst)).prodMk
          continuous_snd))).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      dsimp only [x', relaxedCost]
      rw [clampIcc_of_mem hab.le ht]
    dsimp only [bolzaCost, relaxedBolzaCost]
    gcongr
    refine intervalIntegral.integral_mono_ae_restrict hab.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hLChat_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hrel_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h2 := (hp_spec t).2
    dsimp only [g_L, v₂, x'] at h2
    rwa [clampIcc_of_mem hab.le ht] at h2
  exact (hmin_opt x p hadm_p).trans hcost_le

/-- **Filippov–Ważewski Relaxation / Density Theorem.**
Assume `f` satisfies continuous linear growth in `x` on `[a, b]` (`a < b`) and uniform Lipschitz
continuity in `x` on `[a, b]`, with continuous `L` and `Φ`. Then every relaxed admissible pair
`(x, ν)` can be approximated arbitrarily closely — simultaneously in uniform trajectory distance on
`[a, b]` and in Bolza cost — by an ordinary control `u : ℝ → U` and its trajectory `y`. -/
@[main_result, folklore]
theorem exists_ordinary_approximation_of_relaxed
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {C L_x : ℝ} (hC : 0 ≤ C) (hLx : 0 ≤ L_x)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_cont : Continuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hf_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂ u, ‖f t x₁ u - f t x₂ u‖ ≤ L_x * ‖x₁ - x₂‖)
    {x : ℝ → E} {ν : ℝ → ProbabilityMeasure U}
    (hadm : IsRelaxedAdmissiblePair f a b x₀ x ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : ℝ → E) (u : ℝ → U),
      IsBolzaAdmissiblePair f a b x₀ y u ∧
      (∀ t ∈ Icc a b, ‖y t - x t‖ ≤ ε) ∧
      |bolzaCost L Φ a b y u - relaxedBolzaCost L Φ a b x ν| ≤ ε := by
  let R₀ : ℝ := (‖x₀‖ + C * (b - a)) * Real.exp (C * (b - a))
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have hx_bound : ∀ t ∈ Icc a b, ‖x t‖ ≤ R₀ :=
    relaxed_state_norm_le_of_linearGrowth hab.le hC hf_cont hf_growth hadm
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hadm.2.2.1.continuousOn
  let x' : ℝ → E := fun t ↦ x (clampIcc a b hab.le t)
  have hx'_cont : Continuous x' :=
    hx_cont.comp_continuous (continuous_clampIcc a b hab.le) (fun t ↦ clampIcc_mem a b hab.le t)
  have hx'_bound : ∀ t : ℝ, ‖x' t‖ ≤ R₀ := fun t ↦ hx_bound _ (clampIcc_mem a b hab.le t)
  let K : Set ((ℝ × E) × U) := (Icc a b ×ˢ closedBall 0 R₀) ×ˢ (univ : Set U)
  have hK_comp : IsCompact K :=
    ((isCompact_Icc.prod (isCompact_closedBall (0 : E) R₀)).prod isCompact_univ)
  have hK_ne : K.Nonempty := ⟨((a, 0), Classical.arbitrary U),
    ⟨⟨left_mem_Icc.mpr hab.le, mem_closedBall_self hR₀_nn⟩, mem_univ _⟩⟩
  obtain ⟨p_f, hp_f_mem, hp_f_max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont.norm.continuousOn
  obtain ⟨p_L, hp_L_mem, hp_L_max⟩ := hK_comp.exists_isMaxOn hK_ne hL_cont.abs.continuousOn
  let M_B : ℝ := max 1 (max ‖f p_f.1.1 p_f.1.2 p_f.2‖ |L p_L.1.1 p_L.1.2 p_L.2|)
  have hM_B_pos : 0 < M_B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf_bound_K : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (0 : E) R₀, ∀ u : U,
      ‖f t z u‖ ≤ M_B := fun t ht z hz u ↦
    (hp_f_max (⟨⟨ht, hz⟩, mem_univ u⟩ : ((t, z), u) ∈ K) :
      ‖f t z u‖ ≤ ‖f p_f.1.1 p_f.1.2 p_f.2‖).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hL_bound_K : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (0 : E) R₀, ∀ u : U,
      |L t z u| ≤ M_B := fun t ht z hz u ↦
    (hp_L_max (⟨⟨ht, hz⟩, mem_univ u⟩ : ((t, z), u) ∈ K) :
      |L t z u| ≤ |L p_L.1.1 p_L.1.2 p_L.2|).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  -- Choose uniform continuity tolerances for `Φ` and `L`
  obtain ⟨δΦ, hδΦ_pos, hδΦ⟩ :=
    Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := x b)) (ε / 2) (half_pos hε)
  have hL_unif : UniformContinuousOn (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hL_cont.continuousOn
  obtain ⟨δL, hδL_pos, hδL⟩ :=
    Metric.uniformContinuousOn_iff.mp hL_unif (ε / (2 * (b - a))) (div_pos hε (by linarith))
  let η : ℝ := min ε (min δΦ δL)
  have hη_pos : 0 < η := lt_min hε (lt_min hδΦ_pos hδL_pos)
  let E_exp : ℝ := Real.exp (L_x * (b - a))
  have hE_pos : 0 < E_exp := Real.exp_pos _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M_B * (b - a) * E_exp / η)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let h : ℝ := (b - a) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  have hh_bound : 2 * M_B * h * E_exp < η := by
    have h1 : 2 * M_B * (b - a) * E_exp / η < N :=
      hN₀.trans (by dsimp [N]; push_cast; linarith)
    have h2 : 2 * M_B * (b - a) * E_exp < N * η := (div_lt_iff₀ hη_pos).mp h1
    have h3 : 2 * M_B * (b - a) * E_exp / N < η := (div_lt_iff₀ hN_pos).mpr (by linarith)
    calc 2 * M_B * h * E_exp
      _ = 2 * M_B * (b - a) * E_exp / N := by dsimp [h]; ring
      _ < η := h3
  let node : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hnode_zero : node 0 = a := by simp [node]
  have hnode_N : node N = b := by
    dsimp [node, h]; field_simp; ring
  have hnode_mono : ∀ k : ℕ, node k ≤ node (k + 1) := fun k ↦ by
    dsimp [node]; push_cast; linarith
  have hnode_mem : ∀ k ≤ N, node k ∈ Icc a b := fun k hk ↦ by
    have hkh : 0 ≤ (k : ℝ) * h := by positivity
    refine ⟨by dsimp [node]; linarith, ?_⟩
    rw [← hnode_N]
    dsimp [node]
    have : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    gcongr
  -- Prepare Richter-Aumann purification on each subinterval `Ico (node k) (node (k + 1))`
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let M' : ℝ → Set (E × ℝ) := fun t ↦ Set.range fun u : U ↦ (f t (x' t) u, L t (x' t) u)
  have hM'_comp : ∀ t : ℝ, IsCompact (M' t) := fun t ↦ isCompact_range
    ((hf_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id)).prodMk
      (hL_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id)))
  have hM'_closed : ∀ t : ℝ, IsClosed (M' t) := fun t ↦ (hM'_comp t).isClosed
  have hM'_effros : Correspondence.IsEffrosMeasurable M' := by
    obtain ⟨u_seq, hu_dense⟩ := TopologicalSpace.exists_dense_seq U
    let σ : ℕ → ℝ → E × ℝ := fun i t ↦ (f t (x' t) (u_seq i), L t (x' t) (u_seq i))
    have hσ_meas : ∀ i, Measurable (σ i) := fun i ↦
      ((hf_cont.comp ((continuous_id.prodMk hx'_cont).prodMk continuous_const)).prodMk
        (hL_cont.comp ((continuous_id.prodMk hx'_cont).prodMk continuous_const))).measurable
    refine Correspondence.isEffrosMeasurable_of_dense_selections hσ_meas fun t ↦ ?_
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      have hcont_u : Continuous fun v : U ↦ (f t (x' t) v, L t (x' t) v) :=
        (hf_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id)).prodMk
          (hL_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id))
      rw [Metric.mem_closure_range_iff]
      intro δ hδ
      obtain ⟨δu, hδu_pos, hδu⟩ :=
        Metric.continuousAt_iff.mp (hcont_u.continuousAt (x := u)) δ hδ
      obtain ⟨i, hi⟩ := hu_dense.exists_dist_lt u hδu_pos
      exact ⟨i, by simpa only [dist_comm] using hδu (dist_comm u (u_seq i) ▸ hi)⟩
    · exact closure_minimal (by rintro _ ⟨i, rfl⟩; exact ⟨u_seq i, rfl⟩) (hM'_closed t)
  -- Relaxed drift-cost pair `g_rel` and its integrability on `[a, b]`
  let g_rel₁ : ℝ → E := fun t ↦ relaxedDrift f ν t (x' t)
  let g_rel₂ : ℝ → ℝ := fun t ↦ relaxedCost L ν t (x' t)
  let g_rel : ℝ → E × ℝ := fun t ↦ (g_rel₁ t, g_rel₂ t)
  have hg_rel₁_int : IntegrableOn g_rel₁ (Icc a b) :=
    integrableOn_relaxed_cont_vec hadm.1
      (hf_cont.comp ((continuous_fst.prodMk (hx'_cont.comp continuous_fst)).prodMk continuous_snd))
  have hg_rel₂_int : IntegrableOn g_rel₂ (Icc a b) :=
    integrableOn_relaxed_cont_real hadm.1
      (hL_cont.comp ((continuous_fst.prodMk (hx'_cont.comp continuous_fst)).prodMk continuous_snd))
  have hg_rel_int : IntegrableOn g_rel (Icc a b) := hg_rel₁_int.prodMk hg_rel₂_int
  have hg_rel_mem : ∀ t : ℝ, g_rel t ∈ convexHull ℝ (M' t) := fun t ↦
    relaxed_velocity_mem_convexHull hf_cont hL_cont t (x' t) (ν t)
  -- Purify on each subinterval `Ico (node k) (node (k + 1))` for `k : Fin N`
  have hpurify : ∀ k : Fin N, ∃ g : ℝ → E × ℝ,
      Integrable g (volume.restrict (Ico (node k) (node (k + 1)))) ∧
      (∀ᵐ t ∂volume.restrict (Ico (node k) (node (k + 1))), g t ∈ M' t) ∧
      (∫ t in Ico (node k) (node (k + 1)), g t) =
        ∫ t in Ico (node k) (node (k + 1)), g_rel t := by
    intro k
    let μk : Measure ℝ := volume.restrict (Ico (node k) (node (k + 1)))
    have hμk_atom : IsAtomless μk :=
      (inferInstance : IsAtomless volume).restrict measurableSet_Ico
    have hμk_fin : IsFiniteMeasure μk := ⟨by simp⟩
    have hk_sub : Ico (node k) (node (k + 1)) ⊆ Icc a b := by
      intro t ht
      exact ⟨(hnode_mem k k.isLt.le).1.trans ht.1,
        ht.2.le.trans (hnode_mem (k + 1) k.isLt).2⟩
    have hM'_bd : ∀ᵐ t ∂μk, ∀ q ∈ M' t, ‖q‖ ≤ M_B := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      rintro _ ⟨u, rfl⟩
      have htI : t ∈ Icc a b := hk_sub ht
      have hxb : x' t ∈ closedBall (0 : E) R₀ := by
        simpa [mem_closedBall, dist_zero_right] using hx'_bound t
      rw [Prod.norm_def]
      exact max_le (hf_bound_K t htI (x' t) hxb u) (hL_bound_K t htI (x' t) hxb u)
    have hb_int : Integrable (fun _ : ℝ ↦ M_B) μk :=
      integrableOn_const (hs := measure_Ico_lt_top.ne)
    have hg_int_k : Integrable g_rel μk := hg_rel_int.mono_set hk_sub
    have hsel_k : g_rel ∈ Correspondence.integrableSelections μk (fun t ↦ convexHull ℝ (M' t)) :=
      ⟨hg_int_k, Eventually.of_forall hg_rel_mem⟩
    obtain ⟨g, ⟨hg_i, hg_m⟩, hg_eq⟩ :=
      Correspondence.exists_integrableSelection_integral_eq_of_convexHull
        hμk_atom hM'_effros (Eventually.of_forall hM'_closed) hb_int hM'_bd hsel_k
    exact ⟨g, hg_i, hg_m, hg_eq⟩
  choose g_k hg_k_int hg_k_mem hg_k_eq using hpurify
  let gm : Fin N → ℝ → E × ℝ := fun k ↦ (hg_k_int k).aestronglyMeasurable.mk (g_k k)
  have hgm_meas : ∀ k, Measurable (gm k) := fun k ↦
    (hg_k_int k).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_ae : ∀ k, gm k =ᵐ[volume.restrict (Ico (node k) (node (k + 1)))] g_k k := fun k ↦
    (hg_k_int k).aestronglyMeasurable.ae_eq_mk.symm
  let g_all : ℝ → E × ℝ := fun t ↦
    ∑ k : Fin N, (Ico (node k) (node (k + 1))).indicator (gm k) t
  have hg_all_meas : Measurable g_all :=
    Finset.measurable_sum Finset.univ fun k _ ↦ (hgm_meas k).indicator measurableSet_Ico
  have hIco_disj : ∀ j k : Fin N, j ≠ k →
      Disjoint (Ico (node j) (node (j + 1))) (Ico (node k) (node (k + 1))) := by
    intro j k hjk
    rw [disjoint_left]
    intro t htj htk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
    · have hle : node (j + 1) ≤ node k := by
        dsimp [node]
        have : ((j : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        push_cast; gcongr
      linarith [htj.2, htk.1]
    · have hle : node (k + 1) ≤ node j := by
        dsimp [node]
        have : ((k : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        push_cast; gcongr
      linarith [htk.2, htj.1]
  have hg_all_eq_on : ∀ k : Fin N, ∀ t ∈ Ico (node k) (node (k + 1)), g_all t = gm k t := by
    intro k t ht
    dsimp only [g_all]
    rw [Finset.sum_eq_single k]
    · exact indicator_of_mem ht _
    · intro j _ hjk
      exact indicator_of_notMem (disjoint_left.mp (hIco_disj j k hjk).symm ht) _
    · intro habs
      exact absurd (Finset.mem_univ k) habs
  have hrestrict_Icc_Ico : volume.restrict (Icc a b) = volume.restrict (Ico a b) := by
    have hIcc_eq : Icc a b = Ico a b ∪ {b} := (Ico_union_right hab.le).symm
    rw [hIcc_eq, Measure.restrict_union
      (disjoint_singleton_right.mpr fun hmem ↦ (lt_irrefl b hmem.2))
      (measurableSet_singleton b),
      Measure.restrict_eq_zero.mpr (measure_singleton b), add_zero]
  have hg_all_mem_ae : ∀ᵐ t ∂volume.restrict (Icc a b), g_all t ∈ M' t := by
    rw [hrestrict_Icc_Ico]
    have hunion : Ico a b = ⋃ k : Fin N, Ico (node k) (node (k + 1)) := by
      ext t
      simp only [mem_Ico, mem_iUnion]
      constructor
      · rintro ⟨hta, htb⟩
        let k0 := Nat.floor ((t - a) / h)
        have hk0_lt : k0 < N := by
          have hq : (t - a) / h < N := by
            rw [div_lt_iff₀ hh_pos]
            calc t - a < b - a := by linarith
              _ = N * h := by dsimp [h]; field_simp
          exact (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hta) hh_pos.le)).mpr hq
        refine ⟨⟨k0, hk0_lt⟩, ?_, ?_⟩
        · have hfl : (k0 : ℝ) ≤ (t - a) / h :=
            Nat.floor_le (div_nonneg (sub_nonneg.mpr hta) hh_pos.le)
          dsimp [node]; linarith [(le_div_iff₀ hh_pos).mp hfl]
        · have hfl : (t - a) / h < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
          dsimp [node]; push_cast; linarith [(div_lt_iff₀ hh_pos).mp hfl]
      · rintro ⟨k, htk1, htk2⟩
        exact ⟨(hnode_mem k k.isLt.le).1.trans htk1,
          htk2.trans_le (hnode_mem (k + 1) k.isLt).2⟩
    rw [hunion, ae_restrict_iUnion_iff]
    intro k
    filter_upwards [hgm_ae k, hg_k_mem k, ae_restrict_mem measurableSet_Ico] with t ht_eq ht_m ht_in
    rw [hg_all_eq_on k t ht_in, ht_eq]
    exact ht_m
  -- Build a measurable representative `v` taking values in `M' t` everywhere on `ℝ`
  have hbad_null : volume {t : ℝ | ¬(t ∈ Icc a b → g_all t ∈ M' t)} = 0 := by
    have h1 := ae_restrict_iff' measurableSet_Icc |>.mp hg_all_mem_ae
    simpa only [ae_iff, Classical.not_not] using h1
  obtain ⟨N_bad, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hbad_null
  let S : Set ℝ := Icc a b \ N_bad
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff hN_meas
  have hS_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ S := by
    have hN_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∉ N_bad := by
      rw [ae_iff]
      have h0 : volume (N_bad ∩ Icc a b) = 0 :=
        measure_mono_null inter_subset_left hN_null
      simpa only [Measure.restrict_apply hN_meas, Classical.not_not, Set.ofPred_mem_eq] using h0
    filter_upwards [ae_restrict_mem measurableSet_Icc, hN_ae] with t ht hn
    exact ⟨ht, hn⟩
  classical
  let u₀ : U := Classical.arbitrary U
  let v : ℝ → E × ℝ := fun t ↦ if t ∈ S then g_all t else (f t (x' t) u₀, L t (x' t) u₀)
  have hv_meas : Measurable v :=
    Measurable.ite hS_meas hg_all_meas
      ((hf_cont.comp ((continuous_id.prodMk hx'_cont).prodMk
        (continuous_const (y := u₀)))).prodMk
        (hL_cont.comp ((continuous_id.prodMk hx'_cont).prodMk
          (continuous_const (y := u₀))))).measurable
  have hv_mem : ∀ t : ℝ, v t ∈ M' t := by
    intro t
    by_cases htS : t ∈ S
    · have hgood : t ∈ Icc a b → g_all t ∈ M' t := by
        by_contra hbad
        exact htS.2 (hN_sub hbad)
      simpa only [v, htS, ↓reduceIte] using hgood htS.1
    · simp only [v, htS, ↓reduceIte]
      exact ⟨u₀, rfl⟩
  -- Measurably select an ordinary control `u : ℝ → U` hitting `v t` everywhere
  let f_pair : ℝ → U → E × ℝ := fun t u ↦ (f t (x' t) u, L t (x' t) u)
  let L_zero : ℝ → U → ℝ := fun _ _ ↦ 0
  have h_borel_eq : (borel (E × ℝ) : MeasurableSpace (E × ℝ)) = Prod.instMeasurableSpace :=
    (@BorelSpace.measurable_eq (E × ℝ) _ Prod.instMeasurableSpace Prod.borelSpace).symm
  have hf_pair_meas : ∀ u, @Measurable ℝ (E × ℝ) _ (borel (E × ℝ)) (fun t ↦ f_pair t u) := by
    intro u
    have hm : Measurable fun t ↦ f_pair t u :=
      ((hf_cont.comp ((continuous_id.prodMk hx'_cont).prodMk continuous_const)).prodMk
        (hL_cont.comp ((continuous_id.prodMk hx'_cont).prodMk continuous_const))).measurable
    rw [h_borel_eq]; exact hm
  have hf_pair_cont : ∀ t, Continuous fun u ↦ f_pair t u := fun t ↦
    (hf_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id)).prodMk
      (hL_cont.comp ((continuous_const (y := (t, x' t))).prodMk continuous_id))
  have hv_meas_borel : @Measurable ℝ (E × ℝ) _ (borel (E × ℝ)) v := by
    rw [h_borel_eq]; exact hv_meas
  obtain ⟨u, hu_meas, hu_spec⟩ :=
    filippov_measurable_selection (L := L_zero) hf_pair_meas hf_pair_cont
      (fun _ ↦ measurable_const) (fun _ ↦ continuous_const)
      hv_meas_borel measurable_const fun t ↦ by
        obtain ⟨w, hw⟩ := hv_mem t
        exact ⟨w, hw, le_rfl⟩
  -- Subinterval integral equality: `(f, L)` under `u` matches relaxed pair on each cell
  have hu_pair_int : IntegrableOn (fun t ↦ (f t (x t) (u t), L t (x t) (u t))) (Icc a b) := by
    refine (integrableOn_const (C := M_B) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · have hm_pair : Measurable fun t ↦ f_pair t (u t) := by
        have hcomp : (fun t ↦ f_pair t (u t)) = v := funext fun t ↦ (hu_spec t).1
        rw [hcomp]
        exact hv_meas
      exact (hm_pair.aestronglyMeasurable.restrict).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            dsimp only [f_pair, x']; rw [clampIcc_of_mem hab.le ht])
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hxb : x t ∈ closedBall (0 : E) R₀ := by
        simpa [mem_closedBall, dist_zero_right] using hx_bound t ht
      rw [Prod.norm_def]
      exact max_le (hf_bound_K t ht (x t) hxb (u t)) (hL_bound_K t ht (x t) hxb (u t))
  have hcell_eq : ∀ k : Fin N,
      (∫ t in (node k)..(node (k + 1)),
        (f t (x t) (u t) - relaxedDrift f ν t (x t),
         L t (x t) (u t) - relaxedCost L ν t (x t))) = 0 := by
    intro k
    have hk_le : node k ≤ node (k + 1) := hnode_mono k
    have hk_sub : Ico (node k) (node (k + 1)) ⊆ Icc a b := fun t ht ↦
      ⟨(hnode_mem k k.isLt.le).1.trans ht.1, ht.2.le.trans (hnode_mem (k + 1) k.isLt).2⟩
    have hIoc_sub : Ioc (node k) (node (k + 1)) ⊆ Icc a b := fun t ht ↦
      ⟨(hnode_mem k k.isLt.le).1.trans ht.1.le, ht.2.trans (hnode_mem (k + 1) k.isLt).2⟩
    rw [intervalIntegral.integral_of_le hk_le]
    have hres_eq : volume.restrict (Ioc (node k) (node (k + 1))) =
        volume.restrict (Ico (node k) (node (k + 1))) := by
      have h1 : Icc (node k) (node (k + 1)) = Ioc (node k) (node (k + 1)) ∪ {node k} := by
        ext t; simp [hk_le]
      have h2 : Icc (node k) (node (k + 1)) = Ico (node k) (node (k + 1)) ∪ {node (k + 1)} := by
        ext t; simp [hk_le]
      have hs1 : volume.restrict (Icc (node k) (node (k + 1))) =
          volume.restrict (Ioc (node k) (node (k + 1))) := by
        rw [h1, Measure.restrict_union
          (disjoint_singleton_right.mpr fun hmem ↦ (lt_irrefl _ hmem.1))
          (measurableSet_singleton (node k)),
          Measure.restrict_eq_zero.mpr (measure_singleton _), add_zero]
      have hs2 : volume.restrict (Icc (node k) (node (k + 1))) =
          volume.restrict (Ico (node k) (node (k + 1))) := by
        rw [h2, Measure.restrict_union
          (disjoint_singleton_right.mpr fun hmem ↦ (lt_irrefl _ hmem.2))
          (measurableSet_singleton (node (k + 1))),
          Measure.restrict_eq_zero.mpr (measure_singleton _), add_zero]
      exact hs1.symm.trans hs2
    rw [hres_eq]
    let μk := volume.restrict (Ico (node k) (node (k + 1)))
    have h_eq1 : (fun t ↦ (f t (x t) (u t) - relaxedDrift f ν t (x t),
        L t (x t) (u t) - relaxedCost L ν t (x t))) =ᵐ[μk]
        fun t ↦ (f t (x t) (u t), L t (x t) (u t)) - g_rel t := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      simp [g_rel, g_rel₁, g_rel₂, x', clampIcc_of_mem hab.le (hk_sub ht)]
    rw [integral_congr_ae h_eq1,
      integral_sub (hu_pair_int.mono_set hk_sub) (hg_rel_int.mono_set hk_sub)]
    have h_u_eq_gk : (fun t ↦ (f t (x t) (u t), L t (x t) (u t))) =ᵐ[μk] g_k k := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hk_sub hS_ae,
        ae_restrict_mem measurableSet_Ico, hgm_ae k] with t htS htIco hgm_eq
      have h1 := (hu_spec t).1
      dsimp only [f_pair, x'] at h1
      rw [clampIcc_of_mem hab.le htS.1] at h1
      rw [h1]
      simp only [v, htS, ↓reduceIte, hg_all_eq_on k t htIco, hgm_eq]
    rw [integral_congr_ae h_u_eq_gk, hg_k_eq k, sub_self]
  -- Telescope cell integrals from `a` to `node k`
  have hu_diff_int : IntegrableOn (fun t ↦
      (f t (x t) (u t) - relaxedDrift f ν t (x t),
       L t (x t) (u t) - relaxedCost L ν t (x t))) (Icc a b) := by
    have hg_rel_int' : IntegrableOn (fun t ↦
        (relaxedDrift f ν t (x t), relaxedCost L ν t (x t))) (Icc a b) :=
      hg_rel_int.congr_fun (fun t ht ↦ by
        simp [g_rel, g_rel₁, g_rel₂, x', clampIcc_of_mem hab.le ht]) measurableSet_Icc
    exact hu_pair_int.sub hg_rel_int'
  have htelescope : ∀ k ≤ N,
      (∫ t in a..(node k),
        (f t (x t) (u t) - relaxedDrift f ν t (x t),
         L t (x t) (u t) - relaxedCost L ν t (x t))) = 0 := by
    intro k hk
    induction k with
    | zero => simp [hnode_zero]
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      have h1 : IntervalIntegrable _ volume a (node k) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by
          have hk_nn : 0 ≤ (k : ℝ) * h := by positivity
          dsimp [node]; linarith)).mpr
          (hu_diff_int.mono_set (Icc_subset_Icc_right (hnode_mem k hk').2))
      have h2 : IntervalIntegrable _ volume (node k) (node (k + 1)) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (hnode_mono k)).mpr
          (hu_diff_int.mono_set (Icc_subset_Icc (hnode_mem k hk').1 (hnode_mem (k + 1) hk).2))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih hk', zero_add]
      exact hcell_eq ⟨k, hk⟩
  -- Build the ordinary trajectory `y` solving `y' = f(t, y, u(t))`
  have hcar_u : ODE.IsCaratheodoryLipschitzOn (fun t z ↦ f t z (u t)) a b (fun _ ↦ L_x) := by
    have hm_f : ∀ z : E, @Measurable ℝ E _ (borel E) (fun t ↦ f t z (u t)) := fun z ↦
      hf_cont.measurable.comp ((measurable_id.prodMk measurable_const).prodMk hu_meas)
    refine ⟨hab.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hLx, fun z ↦ (hm_f z).aestronglyMeasurable.restrict, ?_, ?_⟩
    · refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
        (hm_f 0).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa only [norm_zero, add_zero, mul_one] using hf_growth t ht 0 (u t)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z₁ z₂
      exact hf_lip t ht z₁ z₂ (u t)
  let y : ℝ → E := hcar_u.forwardSol x₀
  have hy_adm : IsBolzaAdmissiblePair f a b x₀ y u :=
    ⟨hu_meas, hcar_u.forwardSol_initial x₀, hcar_u.absolutelyContinuousOnInterval_forwardSol x₀,
      hcar_u.forwardSol_ae_hasDerivAt x₀⟩
  have hy_bound : ∀ t ∈ Icc a b, ‖y t‖ ≤ R₀ :=
    relaxed_state_norm_le_of_linearGrowth hab.le hC hf_cont hf_growth
      (isRelaxedAdmissiblePair_dirac hy_adm)
  have hy_cont : ContinuousOn y (Icc a b) := hcar_u.continuousOn_forwardSol x₀
  have hres_drift : ∀ t ∈ Icc a b,
      ‖∫ r in a..t, (f r (x r) (u r) - relaxedDrift f ν r (x r))‖ ≤ 2 * M_B * h := by
    intro t ht
    by_cases htb : t = b
    · rw [htb]
      have heq0 := congrArg Prod.fst (htelescope N le_rfl)
      rw [hnode_N] at heq0
      have hfst : ∫ r in a..b, (f r (x r) (u r) - relaxedDrift f ν r (x r)) = 0 := by
        have hcomp := (ContinuousLinearMap.fst ℝ E ℝ).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hu_diff_int)
        simpa only [ContinuousLinearMap.coe_fst', Prod.fst_zero] using hcomp.trans heq0
      rw [hfst, norm_zero]
      positivity
    let k0 := min (Nat.floor ((t - a) / h)) (N - 1)
    have hk0_le_N : k0 ≤ N := (min_le_right _ _).trans (Nat.sub_le N 1)
    have hk0_le_t : node k0 ≤ t := by
      have hq_nn : 0 ≤ (t - a) / h := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
      have hfl : ((Nat.floor ((t - a) / h) : ℕ) : ℝ) ≤ (t - a) / h := Nat.floor_le hq_nn
      have hk0_le : (k0 : ℝ) ≤ (t - a) / h :=
        (Nat.cast_le.mpr (min_le_left _ _)).trans hfl
      dsimp [node]; linarith [(le_div_iff₀ hh_pos).mp hk0_le]
    have ht_le_succ : t ≤ node (k0 + 1) := by
      by_cases hfl : Nat.floor ((t - a) / h) ≤ N - 1
      · have hk_eq : k0 = Nat.floor ((t - a) / h) := min_eq_left hfl
        have hlt_fl : (t - a) / h < (k0 : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one _
        dsimp [node]; push_cast; linarith [(div_lt_iff₀ hh_pos).mp hlt_fl]
      · have hk_eq : k0 = N - 1 := min_eq_right (le_of_not_ge hfl)
        have hsucc : k0 + 1 = N := by omega
        rw [hsucc, hnode_N]; exact ht.2
    have hu_drift_int : IntegrableOn (fun r ↦ f r (x r) (u r) - relaxedDrift f ν r (x r))
        (Icc a b) := (ContinuousLinearMap.fst ℝ E ℝ).integrable_comp hu_diff_int
    have ha_le_k0 : a ≤ node k0 := by
      have hk_nn : 0 ≤ (k0 : ℝ) * h := by positivity
      dsimp [node]; linarith
    have h1_i : IntervalIntegrable (fun r ↦ f r (x r) (u r) - relaxedDrift f ν r (x r))
        volume a (node k0) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha_le_k0).mpr
        (hu_drift_int.mono_set (Icc_subset_Icc_right (hnode_mem k0 hk0_le_N).2))
    have h2_i : IntervalIntegrable (fun r ↦ f r (x r) (u r) - relaxedDrift f ν r (x r))
        volume (node k0) t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hk0_le_t).mpr
        (hu_drift_int.mono_set (Icc_subset_Icc (hnode_mem k0 hk0_le_N).1 ht.2))
    have hsplit : (∫ r in a..t, (f r (x r) (u r) - relaxedDrift f ν r (x r))) =
        ∫ r in (node k0)..t, (f r (x r) (u r) - relaxedDrift f ν r (x r)) := by
      have h_pair_i : IntervalIntegrable _ volume a (node k0) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha_le_k0).mpr
          (hu_diff_int.mono_set (Icc_subset_Icc_right (hnode_mem k0 hk0_le_N).2))
      have hcomp := (ContinuousLinearMap.fst ℝ E ℝ).intervalIntegral_comp_comm h_pair_i
      have h0 : (∫ r in a..(node k0), (f r (x r) (u r) - relaxedDrift f ν r (x r))) = 0 := by
        simpa only [ContinuousLinearMap.coe_fst', Prod.fst_zero] using
          hcomp.trans (congrArg Prod.fst (htelescope k0 hk0_le_N))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1_i h2_i, h0, zero_add]
    rw [hsplit]
    have hpt_bd : ∀ r ∈ uIoc (node k0) t,
        ‖f r (x r) (u r) - relaxedDrift f ν r (x r)‖ ≤ 2 * M_B := by
      intro r hr
      have hrI : r ∈ Icc a b :=
        ⟨(hnode_mem k0 hk0_le_N).1.trans (uIoc_of_le hk0_le_t ▸ hr).1.le,
         (uIoc_of_le hk0_le_t ▸ hr).2.trans ht.2⟩
      have hxb : x r ∈ closedBall (0 : E) R₀ := by
        simpa [mem_closedBall, dist_zero_right] using hx_bound r hrI
      have h1 : ‖f r (x r) (u r)‖ ≤ M_B := hf_bound_K r hrI (x r) hxb (u r)
      have h2 : ‖relaxedDrift f ν r (x r)‖ ≤ M_B := by
        have hint_r : Integrable (fun w ↦ f r (x r) w) (ν r : Measure U) :=
          (hf_cont.comp ((continuous_const (y := (r, x r))).prodMk
            continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        calc ‖∫ w, f r (x r) w ∂(ν r : Measure U)‖
          _ ≤ ∫ w, ‖f r (x r) w‖ ∂(ν r : Measure U) := norm_integral_le_integral_norm _
          _ ≤ ∫ _, M_B ∂(ν r : Measure U) :=
              integral_mono hint_r.norm (integrable_const _) fun w ↦ hf_bound_K r hrI (x r) hxb w
          _ = M_B := by simp
      calc ‖f r (x r) (u r) - relaxedDrift f ν r (x r)‖
        _ ≤ ‖f r (x r) (u r)‖ + ‖relaxedDrift f ν r (x r)‖ := norm_sub_le _ _
        _ ≤ M_B + M_B := add_le_add h1 h2
        _ = 2 * M_B := by ring
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
    rw [abs_of_nonneg (sub_nonneg.mpr hk0_le_t)] at hnorm_le
    refine hnorm_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc t - node k0 ≤ node (k0 + 1) - node k0 := by linarith
      _ = h := by dsimp [node]; push_cast; ring
  have hxy_bound : ∀ t ∈ Icc a b, ‖y t - x t‖ ≤ 2 * M_B * h * E_exp := by
    have hy_int_eq := hcar_u.forwardSol_eq_add_intervalIntegral x₀
    have hx_int : IntegrableOn (fun r ↦ relaxedDrift f ν r (x r)) (Icc a b) :=
      hg_rel₁_int.congr_fun (fun r hr ↦ by dsimp [g_rel₁, x']; rw [clampIcc_of_mem hab.le hr])
        measurableSet_Icc
    have hx_int_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hab.le hx_int).mp ⟨hadm.2.2.1, hadm.2.2.2⟩
    have hy_f_int := hcar_u.integrableOn_comp hy_cont
    have hfx_u_int : IntegrableOn (fun r ↦ f r (x r) (u r)) (Icc a b) :=
      (ContinuousLinearMap.fst ℝ E ℝ).integrable_comp hu_pair_int
    have hgron : ∀ t ∈ Icc a b, ‖y t - x t‖ ≤ 2 * M_B * h + ∫ r in a..t, L_x * ‖y r - x r‖ := by
      intro t ht
      have h1_i : IntervalIntegrable (fun r ↦ f r (y r) (u r)) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hy_f_int.mono_set (Icc_subset_Icc_right ht.2))
      have h2_i : IntervalIntegrable (fun r ↦ f r (x r) (u r)) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hfx_u_int.mono_set (Icc_subset_Icc_right ht.2))
      have h3_i : IntervalIntegrable (fun r ↦ relaxedDrift f ν r (x r)) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hx_int.mono_set (Icc_subset_Icc_right ht.2))
      have hLx_i : IntervalIntegrable (fun r ↦ L_x * ‖y r - x r‖) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (IntegrableOn.mono_set ((hy_cont.sub hx_cont).norm.integrableOn_Icc.const_mul L_x)
            (Icc_subset_Icc_right ht.2))
      have heq_diff : y t - x t =
          (∫ r in a..t, (f r (y r) (u r) - f r (x r) (u r))) +
            ∫ r in a..t, (f r (x r) (u r) - relaxedDrift f ν r (x r)) := by
        dsimp only [y]
        rw [hy_int_eq t ht, hx_int_eq t ht, hadm.2.1, add_sub_add_left_eq_sub,
          intervalIntegral.integral_sub h1_i h2_i, intervalIntegral.integral_sub h2_i h3_i]
        abel
      have h1_bd : ‖∫ r in a..t, (f r (y r) (u r) - f r (x r) (u r))‖ ≤
          ∫ r in a..t, L_x * ‖y r - x r‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hLx_i
        filter_upwards with r hr
        exact hf_lip r ⟨hr.1.le, hr.2.trans ht.2⟩ (y r) (x r) (u r)
      calc ‖y t - x t‖
        _ ≤ ‖∫ r in a..t, (f r (y r) (u r) - f r (x r) (u r))‖ +
            ‖∫ r in a..t, (f r (x r) (u r) - relaxedDrift f ν r (x r))‖ := by
            rw [heq_diff]; exact norm_add_le _ _
        _ ≤ (∫ r in a..t, L_x * ‖y r - x r‖) + 2 * M_B * h := add_le_add h1_bd (hres_drift t ht)
        _ = 2 * M_B * h + ∫ r in a..t, L_x * ‖y r - x r‖ := add_comm _ _
    intro t ht
    have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (hy_cont.sub hx_cont).norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hLx) hgron t ht
    have hexp_eq : ∫ _ in a..t, L_x = L_x * (t - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hexp_eq] at hle
    refine hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hLx
  have hxy_lt : ∀ t ∈ Icc a b, ‖y t - x t‖ < η := fun t ht ↦
    (hxy_bound t ht).trans_lt hh_bound
  refine ⟨y, u, hy_adm, fun t ht ↦ (hxy_lt t ht).le.trans (min_le_left _ _), ?_⟩
  have hΦ_diff : |Φ (y b) - Φ (x b)| ≤ ε / 2 := by
    have hdb : dist (y b) (x b) < δΦ := by
      rw [dist_eq_norm]
      exact (hxy_lt b (right_mem_Icc.mpr hab.le)).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    exact (hδΦ hdb).le
  have hL_cancel : (∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, relaxedCost L ν t (x t) = 0 := by
    have heq0 := congrArg Prod.snd (htelescope N le_rfl)
    rw [hnode_N] at heq0
    have h1 : IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        ((ContinuousLinearMap.snd ℝ E ℝ).integrable_comp hu_pair_int)
    have h2 : IntervalIntegrable (fun t ↦ relaxedCost L ν t (x t)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        (hg_rel₂_int.congr_fun (fun t ht ↦ by dsimp [g_rel₂, x']; rw [clampIcc_of_mem hab.le ht])
          measurableSet_Icc)
    rw [← intervalIntegral.integral_sub h1 h2]
    have hcomp := (ContinuousLinearMap.snd ℝ E ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr hu_diff_int)
    simpa only [ContinuousLinearMap.coe_snd', Prod.snd_zero] using hcomp.trans heq0
  have hLu_y_int : IntegrableOn (fun t ↦ L t (y t) (u t)) (Icc a b) := by
    refine (integrableOn_const (C := M_B) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · have hy_ae : (fun t ↦ L t (y t) (u t)) =ᵐ[volume.restrict (Icc a b)]
          fun t ↦ L t (y (clampIcc a b hab.le t)) (u t) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [clampIcc_of_mem hab.le ht]
      let y' : ℝ → E := fun t ↦ y (clampIcc a b hab.le t)
      have hy' : Continuous y' :=
        hy_cont.comp_continuous (continuous_clampIcc a b hab.le)
          (fun t ↦ clampIcc_mem a b hab.le t)
      have hm' : Measurable fun t ↦ L t (y' t) (u t) :=
        hL_cont.measurable.comp ((measurable_id.prodMk hy'.measurable).prodMk hu_meas)
      exact hm'.aestronglyMeasurable.restrict.congr hy_ae.symm
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      exact hL_bound_K t ht (y t) (by simpa [mem_closedBall, dist_zero_right] using hy_bound t ht)
        (u t)
  have hLu_x_int : IntegrableOn (fun t ↦ L t (x t) (u t)) (Icc a b) :=
    (ContinuousLinearMap.snd ℝ E ℝ).integrable_comp hu_pair_int
  have hL_int_diff :
      |(∫ t in a..b, L t (y t) (u t)) - ∫ t in a..b, relaxedCost L ν t (x t)| ≤ ε / 2 := by
    have heq : (∫ t in a..b, L t (y t) (u t)) - ∫ t in a..b, relaxedCost L ν t (x t) =
        ∫ t in a..b, (L t (y t) (u t) - L t (x t) (u t)) := by
      have h1 : IntervalIntegrable (fun t ↦ L t (y t) (u t)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hLu_y_int
      have h2 : IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hLu_x_int
      rw [intervalIntegral.integral_sub h1 h2]
      linarith [hL_cancel]
    rw [heq, ← Real.norm_eq_abs]
    have hpt : ∀ t ∈ uIoc a b,
        ‖L t (y t) (u t) - L t (x t) (u t)‖ ≤ ε / (2 * (b - a)) := by
      intro t ht
      have htI : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab.le ▸ ht)
      have hpK : ((t, y t), u t) ∈ K :=
        ⟨⟨htI, by simpa [mem_closedBall, dist_zero_right] using hy_bound t htI⟩, mem_univ _⟩
      have hqK : ((t, x t), u t) ∈ K :=
        ⟨⟨htI, by simpa [mem_closedBall, dist_zero_right] using hx_bound t htI⟩, mem_univ _⟩
      have hdist_pt : dist ((t, y t), u t) ((t, x t), u t) < δL := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa using hδL_pos⟩
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hδL_pos, by
        rw [dist_eq_norm]
        exact (hxy_lt t htI).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      exact (hδL _ hpK _ hqK hdist_pt).le
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_pos.mpr hab).le] at hnorm_le
    refine hnorm_le.trans (le_of_eq ?_)
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
  dsimp only [bolzaCost, relaxedBolzaCost]
  calc |(Φ (y b) + ∫ t in a..b, L t (y t) (u t)) - (Φ (x b) + ∫ t in a..b, relaxedCost L ν t (x t))|
    _ = |(Φ (y b) - Φ (x b)) +
        ((∫ t in a..b, L t (y t) (u t)) - ∫ t in a..b, relaxedCost L ν t (x t))| := by ring_nf
    _ ≤ |Φ (y b) - Φ (x b)| +
        |(∫ t in a..b, L t (y t) (u t)) - ∫ t in a..b, relaxedCost L ν t (x t)| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hΦ_diff hL_int_diff
    _ = ε := by ring

/-- **Zero Relaxation Gap Theorem.** -/
@[main_result, folklore]
theorem inf_ordinary_eq_min_relaxed
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {C L_x : ℝ} (hC : 0 ≤ C) (hLx : 0 ≤ L_x)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_cont : Continuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hL_growth : ∀ t ∈ Icc a b, ∀ x u, |L t x u| ≤ C * (1 + ‖x‖))
    (hf_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂ u, ‖f t x₁ u - f t x₂ u‖ ≤ L_x * ‖x₁ - x₂‖) :
    ∃ (x_opt : ℝ → E) (ν_opt : ℝ → ProbabilityMeasure U),
      IsRelaxedAdmissiblePair f a b x₀ x_opt ν_opt ∧
      (∀ (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U),
        IsRelaxedAdmissiblePair f a b x₀ x ν →
          relaxedBolzaCost L Φ a b x_opt ν_opt ≤ relaxedBolzaCost L Φ a b x ν) ∧
      sInf {c : ℝ | ∃ (y : ℝ → E) (u : ℝ → U),
        IsBolzaAdmissiblePair f a b x₀ y u ∧ c = bolzaCost L Φ a b y u} =
        relaxedBolzaCost L Φ a b x_opt ν_opt := by
  obtain ⟨x_opt, ν_opt, hadm_opt, hmin_opt⟩ :=
    exists_relaxed_optimal_control f L Φ hab x₀ hC hf_cont hL_cont hΦ_cont hf_growth hL_growth
  let S : Set ℝ := {c : ℝ | ∃ (y : ℝ → E) (u : ℝ → U),
    IsBolzaAdmissiblePair f a b x₀ y u ∧ c = bolzaCost L Φ a b y u}
  have hlow : ∀ c ∈ S, relaxedBolzaCost L Φ a b x_opt ν_opt ≤ c := by
    rintro c ⟨y, u, hadm_y, rfl⟩
    have hcost_eq : bolzaCost L Φ a b y u =
        relaxedBolzaCost L Φ a b y (fun t ↦ ⟨Measure.dirac (u t), inferInstance⟩) := by
      simp only [bolzaCost, relaxedBolzaCost, relaxedCost, ProbabilityMeasure.coe_mk]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦
        (integral_dirac (fun w ↦ L t (y t) w) (u t)).symm
    rw [hcost_eq]
    exact hmin_opt y _ (isRelaxedAdmissiblePair_dirac hadm_y)
  obtain ⟨y₀, u₀, hadm₀, _, _⟩ := exists_ordinary_approximation_of_relaxed f L Φ hab x₀ hC hLx
    hf_cont hL_cont hΦ_cont hf_growth hf_lip hadm_opt zero_lt_one
  have hS_ne : S.Nonempty := ⟨bolzaCost L Φ a b y₀ u₀, y₀, u₀, hadm₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨relaxedBolzaCost L Φ a b x_opt ν_opt, hlow⟩
  refine ⟨x_opt, ν_opt, hadm_opt, hmin_opt, le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hS_ne hlow)⟩
  obtain ⟨y, u, hadm_y, _, hcost_close⟩ := exists_ordinary_approximation_of_relaxed f L Φ hab x₀
    hC hLx hf_cont hL_cont hΦ_cont hf_growth hf_lip hadm_opt hε
  linarith [csInf_le hS_bdd ⟨y, u, hadm_y, rfl⟩, abs_sub_le_iff.mp hcost_close]

end RelaxationTheorems

end OptimizationDynamics.OptimalControl
