/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Helly's selection theorem

**Helly's selection theorem.** Every sequence of monotone functions `ℝ → ℝ` that is uniformly
bounded has a subsequence converging at every point of `ℝ`; the limit is monotone. More generally,
countably many such sequences (for instance, the strategies of finitely many players) have a common
subsequence converging everywhere. The same holds for sequences of uniformly bounded variation,
by the Jordan decomposition, and the limit has variation at most the uniform bound.

The proof is the classical one: a diagonal extraction (here: sequential compactness of a countable
product of compact intervals) gives convergence at the rationals; monotonicity propagates the
convergence to every continuity point of a monotone extension of the limit; a second extraction on
the countably many discontinuity points gives convergence everywhere.

## Main results

* `exists_strictMono_forall_tendsto_of_abs_le`: countable diagonal extraction.
* `tendsto_of_monotone_of_tendsto_rat`: convergence at the rationals gives convergence at the
  continuity points of the limit.
* `hellySelection_monotone`: Helly's selection theorem for countable families of
  monotone functions.
* `hellySelection_boundedVariation`: Helly's selection theorem for functions of
  uniformly bounded variation.
* `exists_strictMono_tendsto_integral_abs_sub_of_monotone`: convergence in `L¹` of every finite
  measure.
* `strictMono_of_tendsto_of_forall_lt_exists_le_sub`, `exists_strictMono_tendsto_not_injective`:
  uniform separation survives pointwise limits, strict monotonicity alone does not;
  `forall_lt_exists_le_sub_of_mul_sub_le_sub` is a reference-slope criterion for uniform separation,
  satisfiable by bounded functions (`exists_forall_mem_Icc_forall_lt_exists_le_sub`).

## References

The theorem is due to E. Helly (*Über lineare Funktionaloperationen*, 1912); it is a standard
result of real analysis.
-/

@[expose] public section

open Set Filter Topology

/-- **Countable diagonal extraction.** A sequence of functions on a countable set `κ`, bounded at
every point, has a subsequence converging at every point. -/
theorem exists_strictMono_forall_tendsto_of_abs_le {κ : Type*} [Countable κ] {u : ℕ → κ → ℝ}
    {C : κ → ℝ} (hu : ∀ n k, |u n k| ≤ C k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : κ → ℝ, ∀ k, Tendsto (fun n ↦ u (φ n) k) atTop (𝓝 (v k)) := by
  have hK : IsCompact (univ.pi fun k ↦ Icc (-C k) (C k)) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨v, -, φ, hφ, hv⟩ := hK.tendsto_subseq fun n ↦ mem_univ_pi.2 fun k ↦ abs_le.1 (hu n k)
  exact ⟨φ, hφ, v, fun k ↦ tendsto_pi_nhds.1 hv k⟩

/-- **Convergence at continuity points.** If monotone functions `F n` converge at every rational
point to `G`, then they converge to `G` at every point where `G` is continuous. -/
theorem tendsto_of_monotone_of_tendsto_rat {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ n, Monotone (F n))
    (hconv : ∀ q : ℚ, Tendsto (fun n ↦ F n q) atTop (𝓝 (G q))) {y : ℝ} (hy : ContinuousAt G y) :
    Tendsto (fun n ↦ F n y) atTop (𝓝 (G y)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hy.eventually (lt_mem_nhds ha))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y - δ < y by linarith)
    have hGq : a < G q := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ((tendsto_order.1 (hconv q)).1 a hGq).mono fun n hn ↦ hn.trans_le (hF n hq2.le)
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hy.eventually (gt_mem_nhds hb))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < y + δ by linarith)
    have hGq : G q < b := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ((tendsto_order.1 (hconv q)).2 b hGq).mono fun n hn ↦ (hF n hq1.le).trans_lt hn

/-- The monotone extension `x ↦ sup ({-C} ∪ {v q | q ≤ x})` of a function `v` on the rationals. -/
noncomputable def ratMonotoneExtension (C : ℝ) (v : ℚ → ℝ) (x : ℝ) : ℝ :=
  sSup (insert (-C) (v '' {q : ℚ | (q : ℝ) ≤ x}))

section RatMonotoneExtension

variable {C : ℝ} {v : ℚ → ℝ}

theorem bddAbove_ratMonotoneExtension (hv : ∀ q, |v q| ≤ C) (x : ℝ) :
    BddAbove (insert (-C) (v '' {q : ℚ | (q : ℝ) ≤ x})) := by
  refine ⟨C, ?_⟩
  rintro y (rfl | ⟨q, -, rfl⟩)
  · linarith [abs_nonneg (v 0), hv 0]
  · exact (abs_le.1 (hv q)).2

theorem monotone_ratMonotoneExtension (hv : ∀ q, |v q| ≤ C) :
    Monotone (ratMonotoneExtension C v) := fun _ y hxy ↦
  csSup_le_csSup (bddAbove_ratMonotoneExtension hv y) (insert_nonempty _ _)
    (insert_subset_insert (image_mono fun _ hq ↦ (mem_ofPred.1 hq).trans hxy))

theorem ratMonotoneExtension_ratCast (hv : ∀ q, |v q| ≤ C) (hmono : Monotone v) (q : ℚ) :
    ratMonotoneExtension C v q = v q := by
  refine le_antisymm (csSup_le (insert_nonempty _ _) ?_)
    (le_csSup (bddAbove_ratMonotoneExtension hv q)
      (mem_insert_of_mem _ ⟨q, mem_ofPred.2 le_rfl, rfl⟩))
  rintro y (rfl | ⟨q', hq', rfl⟩)
  · exact (abs_le.1 (hv q)).1
  · exact hmono (by exact_mod_cast hq')

end RatMonotoneExtension

/-- **Helly's selection theorem** (countable families of monotone functions). Let `f n i` be
monotone functions `ℝ → ℝ`, indexed by `n : ℕ` and by a countable type `ι`, with
`|f n i x| ≤ C i`. Then there is a common subsequence along which every `f n i` converges at every
point of `ℝ`; the limits are monotone and bounded by `C i`. -/
@[main_result, folklore]
theorem hellySelection_monotone {ι : Type*} [Countable ι] {f : ℕ → ι → ℝ → ℝ}
    {C : ι → ℝ} (hmono : ∀ n i, Monotone (f n i)) (hbdd : ∀ n i x, |f n i x| ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ι → ℝ → ℝ, (∀ i, Monotone (g i)) ∧
      (∀ i x, |g i x| ≤ C i) ∧ ∀ i x, Tendsto (fun n ↦ f (φ n) i x) atTop (𝓝 (g i x)) := by
  -- Convergence at the rationals.
  obtain ⟨φ₁, hφ₁, v, hv⟩ := exists_strictMono_forall_tendsto_of_abs_le (κ := ι × ℚ)
    (u := fun n p ↦ f n p.1 p.2) (C := fun p ↦ C p.1) fun n p ↦ hbdd n p.1 p.2
  have hvmono : ∀ i, Monotone fun q : ℚ ↦ v (i, q) := fun i q₁ q₂ hq ↦
    le_of_tendsto_of_tendsto (hv (i, q₁)) (hv (i, q₂))
      (Eventually.of_forall fun n ↦ hmono _ _ (by exact_mod_cast hq))
  have hvbdd : ∀ i q, |v (i, q)| ≤ C i := fun i q ↦
    le_of_tendsto' (hv (i, q)).abs fun n ↦ hbdd _ _ _
  -- The monotone extensions of the limits and convergence at their continuity points.
  set G : ι → ℝ → ℝ := fun i ↦ ratMonotoneExtension (C i) fun q ↦ v (i, q) with hG
  have hGmono : ∀ i, Monotone (G i) := fun i ↦ monotone_ratMonotoneExtension (hvbdd i)
  have hconv : ∀ i y, ContinuousAt (G i) y →
      Tendsto (fun n ↦ f (φ₁ n) i y) atTop (𝓝 (G i y)) := fun i y hy ↦
    tendsto_of_monotone_of_tendsto_rat (fun n ↦ hmono (φ₁ n) i)
      (fun q ↦ by
        simp only [hG]
        rw [ratMonotoneExtension_ratCast (hvbdd i) (hvmono i)]
        exact hv (i, q)) hy
  -- A second extraction on the countably many discontinuity points.
  set D : Set (ι × ℝ) := {p | ¬ ContinuousAt (G p.1) p.2}
  have hD : D.Countable := by
    have : D = ⋃ i, Prod.mk i '' {x | ¬ ContinuousAt (G i) x} := by
      ext ⟨i, x⟩
      simp [D]
    rw [this]
    exact countable_iUnion fun i ↦ ((hGmono i).countable_not_continuousAt).image _
  have := hD.to_subtype
  obtain ⟨φ₂, hφ₂, w, hw⟩ := exists_strictMono_forall_tendsto_of_abs_le (κ := D)
    (u := fun n p ↦ f (φ₁ n) p.1.1 p.1.2) (C := fun p ↦ C p.1.1) fun n p ↦ hbdd _ _ _
  have hlim : ∀ i x, ∃ ℓ, Tendsto (fun n ↦ f (φ₁ (φ₂ n)) i x) atTop (𝓝 ℓ) := by
    intro i x
    by_cases hx : ContinuousAt (G i) x
    · exact ⟨_, (hconv i x hx).comp hφ₂.tendsto_atTop⟩
    · exact ⟨_, hw ⟨(i, x), hx⟩⟩
  choose g hg using hlim
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, g, fun i x y hxy ↦ le_of_tendsto_of_tendsto (hg i x) (hg i y)
    (Eventually.of_forall fun n ↦ hmono _ i hxy), fun i x ↦ le_of_tendsto' (hg i x).abs
    fun n ↦ hbdd _ _ _, hg⟩

/-- The signed variation `variationOnFromTo f univ 0 x` is bounded by the total variation. -/
theorem abs_variationOnFromTo_le {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) (x : ℝ) :
    |variationOnFromTo f univ 0 x| ≤ (eVariationOn f univ).toReal := by
  rcases le_total 0 x with hx | hx
  · rw [variationOnFromTo.eq_of_le f univ hx, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hf (eVariationOn.mono f (subset_univ _))
  · rw [variationOnFromTo.eq_of_ge f univ hx, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hf (eVariationOn.mono f (subset_univ _))

/-- **Helly's selection theorem for functions of bounded variation.** Let `f n i : ℝ → ℝ`,
indexed by `n : ℕ` and a countable type `ι`, have total variation at most `V i` and satisfy
`|f n i 0| ≤ C i`. Then there is a common subsequence along which every `f n i` converges at every
point of `ℝ`, and the limits have total variation at most `V i`. -/
@[main_result, folklore]
theorem hellySelection_boundedVariation {ι : Type*} [Countable ι]
    {f : ℕ → ι → ℝ → ℝ} {V : ι → NNReal} {C : ι → ℝ}
    (hV : ∀ n i, eVariationOn (f n i) univ ≤ V i) (hC : ∀ n i, |f n i 0| ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ι → ℝ → ℝ, (∀ i, eVariationOn (g i) univ ≤ V i) ∧
      ∀ i x, Tendsto (fun n ↦ f (φ n) i x) atTop (𝓝 (g i x)) := by
  have hbv : ∀ n i, BoundedVariationOn (f n i) univ := fun n i ↦
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hV n i)
  have hvar : ∀ n i, (eVariationOn (f n i) univ).toReal ≤ V i := fun n i ↦
    ENNReal.toReal_le_coe_of_le_coe (hV n i)
  -- Jordan decomposition `f = P - Q` into monotone parts.
  set P : ℕ → ι → ℝ → ℝ := fun n i ↦ variationOnFromTo (f n i) univ 0
  have hPmono : ∀ n i, Monotone (P n i) := fun n i ↦ monotoneOn_univ.1
    (variationOnFromTo.monotoneOn (hbv n i).locallyBoundedVariationOn (mem_univ 0))
  have hQmono : ∀ n i, Monotone (P n i - f n i) := fun n i ↦ monotoneOn_univ.1
    (variationOnFromTo.sub_self_monotoneOn (hbv n i).locallyBoundedVariationOn (mem_univ 0))
  have hPbdd : ∀ n i x, |P n i x| ≤ V i := fun n i x ↦
    (abs_variationOnFromTo_le (hbv n i) x).trans (hvar n i)
  have hfbdd : ∀ n i x, |f n i x| ≤ V i + C i := fun n i x ↦ by
    have h1 := (hbv n i).dist_le (mem_univ x) (mem_univ 0)
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (f n i x) (f n i 0)
    linarith [hvar n i, hC n i]
  -- Helly for the monotone parts.
  obtain ⟨φ, hφ, g, -, -, hg⟩ := hellySelection_monotone (ι := ι × Bool)
    (f := fun n p ↦ if p.2 then P n p.1 else P n p.1 - f n p.1) (C := fun p ↦ 2 * V p.1 + C p.1)
    (fun n p ↦ by cases p.2 <;> simp [hPmono, hQmono]) fun n p x ↦ by
      cases p.2
      · simp only [Bool.false_eq_true, ite_false, Pi.sub_apply]
        refine (abs_sub _ _).trans ?_
        linarith [hPbdd n p.1 x, hfbdd n p.1 x]
      · simp only [ite_true]
        linarith [hPbdd n p.1 x, NNReal.coe_nonneg (V p.1), abs_nonneg (f n p.1 0), hC n p.1]
  have hlim : ∀ i x, Tendsto (fun n ↦ f (φ n) i x) atTop (𝓝 (g (i, true) x - g (i, false) x)) :=
    fun i x ↦ by simpa using (hg (i, true) x).sub (hg (i, false) x)
  refine ⟨φ, hφ, fun i x ↦ g (i, true) x - g (i, false) x, fun i ↦ ?_, hlim⟩
  by_contra! hlt
  obtain ⟨n, hn⟩ := (eVariationOn.lowerSemicontinuous_aux (s := univ)
    (fun x _ ↦ hlim i x) hlt).exists
  exact (hn.trans_le (hV (φ n) i)).false

/-- **Helly's selection theorem in `L¹`.** For every finite measure `μ` on `ℝ`, a countable family
of uniformly bounded sequences of monotone functions has a common subsequence converging in
`L¹(μ)` (and everywhere) to monotone limits. -/
theorem exists_strictMono_tendsto_integral_abs_sub_of_monotone {ι : Type*} [Countable ι]
    {f : ℕ → ι → ℝ → ℝ} {C : ι → ℝ} (hmono : ∀ n i, Monotone (f n i))
    (hbdd : ∀ n i x, |f n i x| ≤ C i) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ι → ℝ → ℝ, (∀ i, Monotone (g i)) ∧
      ∀ i, Tendsto (fun n ↦ ∫ x, |f (φ n) i x - g i x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, g, hgmono, hgbdd, hg⟩ := hellySelection_monotone hmono hbdd
  refine ⟨φ, hφ, g, hgmono, fun i ↦ ?_⟩
  have := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ |f (φ n) i x - g i x|) (f := fun _ ↦ 0) (fun _ ↦ 2 * C i)
    (fun n ↦ (continuous_abs.measurable.comp ((hmono (φ n) i).measurable.sub
      (hgmono i).measurable)).aestronglyMeasurable) (MeasureTheory.integrable_const _)
    (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (f (φ n) i x) (g i x), hbdd (φ n) i x, hgbdd i x])
    (Eventually.of_forall fun x ↦ by
      simpa using ((hg i x).sub (tendsto_const_nhds (x := g i x))).abs)
  simpa using this

/-- **Uniform separation survives pointwise limits.** If the functions `f n` are uniformly strictly
increasing (every pair `x < y` is separated by a gap `δ > 0` independent of `n`), every pointwise
limit is strictly monotone. -/
theorem strictMono_of_tendsto_of_forall_lt_exists_le_sub {α κ : Type*} [Preorder α]
    {l : Filter κ} [l.NeBot] {f : κ → α → ℝ} {g : α → ℝ}
    (hsep : ∀ x y, x < y → ∃ δ > 0, ∀ n, δ ≤ f n y - f n x)
    (hconv : ∀ x, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) : StrictMono g := by
  intro x y hxy
  obtain ⟨δ, hδ, hgap⟩ := hsep x y hxy
  have := ge_of_tendsto ((hconv y).sub (hconv x)) (Eventually.of_forall hgap)
  linarith

/-- **A reference-slope criterion for uniform separation.** If every `f n` grows at least at rate
`m > 0` against a common strictly increasing reference function `r`
(`m (r y - r x) ≤ f n y - f n x` for `x < y`), then the family is uniformly strictly separated,
as required by `strictMono_of_tendsto_of_forall_lt_exists_le_sub`. The reference may be bounded,
so bounded strategies can satisfy the criterion. -/
theorem forall_lt_exists_le_sub_of_mul_sub_le_sub {α κ : Type*} [Preorder α] {f : κ → α → ℝ}
    {r : α → ℝ} {m : ℝ} (hm : 0 < m) (hr : StrictMono r)
    (hslope : ∀ n x y, x < y → m * (r y - r x) ≤ f n y - f n x) :
    ∀ x y, x < y → ∃ δ > 0, ∀ n, δ ≤ f n y - f n x := fun x y hxy ↦
  ⟨m * (r y - r x), mul_pos hm (sub_pos.2 (hr hxy)), fun n ↦ hslope n x y hxy⟩

/-- Bounded functions can be uniformly strictly separated: the constant sequence of logistic
sigmoids takes values in `[0, 1]` and satisfies the separation hypothesis of
`strictMono_of_tendsto_of_forall_lt_exists_le_sub`. -/
theorem exists_forall_mem_Icc_forall_lt_exists_le_sub :
    ∃ f : ℕ → ℝ → ℝ, (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x y, x < y → ∃ δ > 0, ∀ n, δ ≤ f n y - f n x :=
  ⟨fun _ ↦ Real.sigmoid, fun _ x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩,
    forall_lt_exists_le_sub_of_mul_sub_le_sub one_pos Real.sigmoid_strictMono
      fun _ _ _ _ ↦ by simp⟩

/-- **Strict monotonicity alone does not survive pointwise limits.** The strictly increasing
functions `x ↦ x / (n + 1)` converge pointwise to `0`, which is not injective. -/
theorem exists_strictMono_tendsto_not_injective :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, StrictMono (f n)) ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧ ¬ Function.Injective g := by
  refine ⟨fun n x ↦ x / ((n : ℝ) + 1), fun _ ↦ 0, fun n ↦ strictMono_div_right_of_pos
    (by positivity), fun x ↦ tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop), fun h ↦ ?_⟩
  exact zero_ne_one (h rfl)

namespace OptimizationDynamics

alias hellySelection_monotone := _root_.hellySelection_monotone

alias hellySelection_boundedVariation := _root_.hellySelection_boundedVariation

@[deprecated (since := "2026-12-13")]
alias _root_.exists_strictMono_tendsto_of_monotone := _root_.hellySelection_monotone

@[deprecated (since := "2026-12-13")]
alias _root_.exists_strictMono_tendsto_of_eVariationOn_le := _root_.hellySelection_boundedVariation

end OptimizationDynamics
