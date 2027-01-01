/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OptimizationDynamics.Meta.Provenance

/-! # Ehrling's interpolation lemma and the Aubin–Lions–Simon compactness lemma

For a triple of normed spaces `X₀ →[i] X →[j] X₁` where `i : X₀ →L[𝕜] X` is a compact
linear operator and `j : X →L[𝕜] X₁` is a continuous injective linear operator, this module
formalizes (without assuming reflexivity or separability of `X₀`, `X`, or `X₁`):

1. **Ehrling's interpolation lemma** (`ehrling_lemma`): for every `ε > 0`, there exists `C > 0`
   such that `‖i u‖ ≤ ε * ‖u‖ + C * ‖j (i u)‖` for all `u : X₀`.
2. **Aubin–Lions–Simon compactness in `C([a, b]; X)`** (`aubin_lions_continuous_of_equicontinuous`,
   `aubin_lions_continuous_lipschitz`, `aubin_lions_continuous`): bounded sequences in
   `L^∞(a, b; X₀)` that are equicontinuous (or `W^{1,p}`-bounded for `p > 1`, or `W^{1,∞}`-bounded)
   in `X₁` have uniformly convergent subsequences in `C([a, b]; X)`.
3. **Aubin–Lions–Simon compactness in `L^p(0, T; X)`** (`aubin_lions_lp`): for any `1 ≤ p < ∞`
   and `T > 0`, sequences uniformly bounded in `L^p(0, T; X₀)` with Bochner derivatives uniformly
   bounded in `L¹(0, T; X₁)` (subsuming `L^r` for all `1 ≤ r ≤ ∞`) have subsequences converging
   strongly in `L^p(0, T; X)`. The proof follows Simon's Steklov-averaging argument combined with
   Ehrling's lemma, Arzelà–Ascoli, and total boundedness in `L^p`.

## References

* [brezis2011]
* [temam1997]
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

/-! ### 1. Ehrling's interpolation lemma -/

/-- **Ehrling's lemma** ([temam1997], Chapter III, Lemma 2.1): if `i : X₀ →L[𝕜] X` is compact
and `j : X →L[𝕜] X₁` is continuous and injective, then for every `ε > 0` there exists `C > 0`
such that `‖i u‖ ≤ ε * ‖u‖ + C * ‖j (i u)‖` for all `u : X₀`. No completeness or reflexivity
is required. Adapted; differs from [temam1997] in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Lemma 2.1, compact-embedding interpolation"
  (relation := adapted)]
theorem ehrling_lemma {𝕜 X₀ X X₁ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    {i : X₀ →L[𝕜] X} {j : X →L[𝕜] X₁}
    (hi : IsCompactOperator i) (hj : Function.Injective j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : X₀, ‖i u‖ ≤ ε * ‖u‖ + C * ‖j (i u)‖ := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ u : X₀, ε * ‖u‖ + (n + 1 : ℝ) * ‖j (i u)‖ < ‖i u‖ :=
    fun n ↦ hnot (n + 1 : ℝ) (by positivity)
  choose u hu using hex
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n h0 ↦ by
    have := hu n
    simp [h0] at this
  let v : ℕ → X₀ := fun n ↦ ((‖u n‖⁻¹ : ℝ) : 𝕜) • u n
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    dsimp only [v]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hu_ne n))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne n))]
  have hv_ineq : ∀ n : ℕ, ε + (n + 1 : ℝ) * ‖j (i (v n))‖ < ‖i (v n)‖ := fun n ↦ by
    have hpos : 0 < ‖u n‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hu_ne n))
    have hmul := mul_lt_mul_of_pos_left (hu n) hpos
    have hnorm_iv : ‖i (v n)‖ = ‖u n‖⁻¹ * ‖i (u n)‖ := by
      dsimp only [v]; rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos]
    have hnorm_jiv : ‖j (i (v n))‖ = ‖u n‖⁻¹ * ‖j (i (u n))‖ := by
      dsimp only [v]; rw [map_smul, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos]
    rw [hnorm_iv, hnorm_jiv]
    have : ‖u n‖⁻¹ * (ε * ‖u n‖ + (n + 1 : ℝ) * ‖j (i (u n))‖) =
        ε + (n + 1 : ℝ) * (‖u n‖⁻¹ * ‖j (i (u n))‖) := by
      field_simp [norm_ne_zero_iff.mpr (hu_ne n)]
    rwa [this] at hmul
  have hjiv_lim : Tendsto (fun n : ℕ ↦ j (i (v n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun n : ℕ ↦ ‖i‖ / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    have h1 : (n + 1 : ℝ) * ‖j (i (v n))‖ ≤ ‖i (v n)‖ := by linarith [hv_ineq n]
    have h2 : ‖i (v n)‖ ≤ ‖i‖ := by
      simpa only [hv_norm n, mul_one] using i.le_opNorm (v n)
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by linarith)
  have hbdd : Bornology.IsBounded (range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hv_norm n).le⟩
  obtain ⟨K, hK_cpt, hK_sub⟩ := hi.image_subset_compact_of_bounded (f := i.toLinearMap) hbdd
  obtain ⟨w, -, φ, hφ, hw⟩ := hK_cpt.isSeqCompact (fun n ↦ hK_sub ⟨v n, mem_range_self n, rfl⟩)
  have hjw_lim : Tendsto (fun n : ℕ ↦ j (i (v (φ n)))) atTop (𝓝 (j w)) :=
    (j.continuous.tendsto w).comp hw
  have hjw0 : j w = 0 := tendsto_nhds_unique hjw_lim (hjiv_lim.comp hφ.tendsto_atTop)
  have hw0 : w = 0 := hj (by rwa [map_zero])
  rw [hw0] at hw
  have hnorm_lim := hw.norm
  rw [norm_zero] at hnorm_lim
  obtain ⟨n, hn⟩ := (hnorm_lim.eventually (gt_mem_nhds hε)).exists
  have hge : ε ≤ ‖i (v (φ n))‖ := by
    have := hv_ineq (φ n)
    have hnn : 0 ≤ ((φ n : ℝ) + 1) * ‖j (i (v (φ n)))‖ := by positivity
    linarith
  exact not_lt_of_ge hge hn

/-! ### 2. Aubin–Lions–Simon compactness in `C([a, b]; X)` -/

section ContinuousCompactness

variable {X₀ X X₁ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]

/-- Pointwise distance on `C(K, E)` for compact `K` is bounded by the sup-norm distance. -/
private lemma continuousMap_dist_coe_le_dist {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [MetricSpace E] (f g : C(K, E)) (x : K) : dist (f x) (g x) ≤ dist f g := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact K E
  calc dist (f x) (g x) = dist (e f x) (e g x) := rfl
    _ ≤ dist (e f) (e g) := BoundedContinuousFunction.dist_coe_le_dist x
    _ = dist f g := e.dist_eq f g

/-- **Aubin–Lions–Simon compactness in `C([a, b]; X)`** from a uniform `X₀` bound and
equicontinuity in `X₁` (via Ehrling's lemma and Arzelà–Ascoli).
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Section 2, compactness in C([a,b]; X)"
  (relation := adapted)]
theorem aubin_lions_continuous_of_equicontinuous
    {i : X₀ →L[ℝ] X} {j : X →L[ℝ] X₁}
    (hi : IsCompactOperator i) (hj : Function.Injective j)
    {a b M₀ : ℝ} (_hab : a ≤ b) (hM₀ : 0 ≤ M₀)
    {u : ℕ → ℝ → X₀}
    (hu_bd : ∀ n, ∀ t ∈ Icc a b, ‖u n t‖ ≤ M₀)
    (hu_cont : ∀ n, ContinuousOn (fun t ↦ i (u n t)) (Icc a b))
    (hu_eq : Equicontinuous (fun n (t : Icc a b) ↦ j (i (u n t)))) :
    ∃ (φ : ℕ → ℕ) (w : C(Icc a b, X)), StrictMono φ ∧
      TendstoUniformlyOn (fun n t ↦ i (u (φ n) t)) (fun t ↦ if ht : t ∈ Icc a b then w ⟨t,
        ht⟩ else 0)
        atTop (Icc a b) := by
  let f : ℕ → C(Icc a b, X) := fun n ↦ ⟨fun t ↦ i (u n t), (hu_cont n).domRestrict⟩
  have hK_cpt : IsCompact (closure (i '' Metric.closedBall (0 : X₀) M₀)) := by
    obtain ⟨K, hKc, hKsub⟩ := hi.image_subset_compact_of_bounded (f := i.toLinearMap)
      (Metric.isBounded_closedBall (x := (0 : X₀)) (r := M₀))
    exact hKc.of_isClosed_subset isClosed_closure (closure_minimal hKsub hKc.isClosed)
  have hf_mem : ∀ n (t : Icc a b), f n t ∈ closure (i '' Metric.closedBall (0 : X₀) M₀) :=
    fun n t ↦ subset_closure ⟨u n t, by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu_bd n t t.2, rfl⟩
  have hf_eq : Equicontinuous (fun n ↦ ⇑(f n)) := fun t ↦ by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let δ₀ : ℝ := ε / (4 * (M₀ + 1))
    obtain ⟨C, hC, hEhr⟩ := ehrling_lemma hi hj (show 0 < δ₀ by positivity)
    obtain ⟨δ, hδ, hmod⟩ := Metric.equicontinuousAt_iff.mp (hu_eq t) (ε / (2 * C)) (by positivity)
    refine ⟨δ, hδ, fun s hs n ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff := hEhr (u n t - u n s)
    conv_lhs at hdiff => rw [map_sub i]
    have hnorm_u : ‖u n t - u n s‖ ≤ 2 * M₀ :=
      (norm_sub_le _ _).trans (by linarith [hu_bd n t t.2, hu_bd n s s.2])
    have hterm1 : δ₀ * ‖u n t - u n s‖ < ε / 2 := by
      have h1 : δ₀ * ‖u n t - u n s‖ ≤ δ₀ * (2 * M₀) :=
        mul_le_mul_of_nonneg_left hnorm_u (by positivity)
      have h2 : δ₀ * (2 * M₀) < ε / 2 := by
        dsimp only [δ₀]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith only [hε, hM₀]
      exact h1.trans_lt h2
    have hterm2 : C * ‖j (i (u n t - u n s))‖ < ε / 2 := by
      have h1 := hmod s hs n
      rw [dist_eq_norm, ← map_sub j, ← map_sub i] at h1
      calc C * ‖j (i (u n t - u n s))‖ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left h1 hC
        _ = ε / 2 := by field_simp [hC.ne']
    change ‖i (u n t) - i (u n s)‖ < ε
    linarith
  have hcomp : IsCompact (closure (range f)) :=
    ContinuousMap.isCompact_closure_range_of_equicontinuous hK_cpt hf_eq hf_mem
  obtain ⟨w, -, φ, hφ, hw⟩ := hcomp.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨φ, w, hφ, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hw ε hε)] with n hn t ht
  rw [dite_eq_left ht, dist_comm]
  exact (continuousMap_dist_coe_le_dist (f (φ n)) w ⟨t, ht⟩).trans_lt hn

/-- **Aubin–Lions–Simon compactness for `L^∞(a, b; X₀) ∩ W^{1,∞}(a, b; X₁)`**: uniform
`X₀` bound and uniform `X₁` Lipschitz bound yield a subsequence converging uniformly in
`C([a, b]; X)`. -/
theorem aubin_lions_continuous_lipschitz
    {i : X₀ →L[ℝ] X} {j : X →L[ℝ] X₁}
    (hi : IsCompactOperator i) (hj : Function.Injective j)
    {a b M₀ L : ℝ} (hab : a ≤ b) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    {u : ℕ → ℝ → X₀}
    (hu_bd : ∀ n, ∀ t ∈ Icc a b, ‖u n t‖ ≤ M₀)
    (hu_lip : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖j (i (u n t)) - j (i (u n s))‖ ≤ L * |t - s|) :
    ∃ (φ : ℕ → ℕ) (w : C(Icc a b, X)), StrictMono φ ∧
      TendstoUniformlyOn (fun n t ↦ i (u (φ n) t)) (fun t ↦ if ht : t ∈ Icc a b then w ⟨t,
        ht⟩ else 0)
        atTop (Icc a b) := by
  have hu_eq : Equicontinuous (fun n (t : Icc a b) ↦ j (i (u n t))) := fun t ↦ by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun s hs n ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hu_lip n s s.2 t t.2
    have hd : |t.val - s.val| = dist s t := by rw [abs_sub_comm, ← Real.dist_eq]; rfl
    rw [hd] at h1
    calc ‖j (i (u n t)) - j (i (u n s))‖ ≤ L * dist s t := h1
      _ ≤ (L + 1) * dist s t := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hs (by linarith)
      _ = ε := by field_simp [show L + 1 ≠ 0 by linarith]
  have hu_cont : ∀ n, ContinuousOn (fun t ↦ i (u n t)) (Icc a b) := fun n t ht ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ₀ : ℝ := ε / (4 * (M₀ + 1))
    obtain ⟨C, hC, hEhr⟩ := ehrling_lemma hi hj (show 0 < δ₀ by positivity)
    refine ⟨ε / (2 * C * (L + 1)), by positivity, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff := hEhr (u n s - u n t)
    have hnorm_u : ‖u n s - u n t‖ ≤ 2 * M₀ :=
      (norm_sub_le _ _).trans (by linarith [hu_bd n s hs, hu_bd n t ht])
    have hterm1 : δ₀ * ‖u n s - u n t‖ < ε / 2 := by
      have h1 : δ₀ * ‖u n s - u n t‖ ≤ δ₀ * (2 * M₀) :=
        mul_le_mul_of_nonneg_left hnorm_u (by positivity)
      have h2 : δ₀ * (2 * M₀) < ε / 2 := by
        dsimp only [δ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith only [hε, hM₀]
      exact h1.trans_lt h2
    have hterm2 : C * ‖j (i (u n s - u n t))‖ < ε / 2 := by
      have hlip := hu_lip n t ht s hs
      rw [← Real.dist_eq, ← map_sub j, ← map_sub i] at hlip
      calc C * ‖j (i (u n s - u n t))‖
          ≤ C * (L * dist s t) := mul_le_mul_of_nonneg_left hlip hC.le
        _ ≤ C * ((L + 1) * dist s t) := by gcongr; linarith
        _ < C * ((L + 1) * (ε / (2 * C * (L + 1)))) := by gcongr
        _ = ε / 2 := by field_simp [hC.ne', show L + 1 ≠ 0 by linarith]
    have hdiff := hEhr (u n s - u n t)
    conv_lhs at hdiff => rw [map_sub i]
    linarith
  exact aubin_lions_continuous_of_equicontinuous hi hj hab hM₀ hu_bd hu_cont hu_eq

/-- **Aubin–Lions–Simon compactness for `L^∞(a, b; X₀) ∩ W^{1,p}(a, b; X₁)`** (`1 < p < ∞`):
uniform boundedness in `X₀` and uniform `L^p(a, b; X₁)` bound on the Bochner derivative imply
relative compactness in `C([a, b]; X)`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Theorem 2.1, Aubin-Lions compactness lemma"
  (relation := adapted)]
theorem aubin_lions_continuous
    {i : X₀ →L[ℝ] X} {j : X →L[ℝ] X₁}
    (hi : IsCompactOperator i) (hj : Function.Injective j)
    {a b p M₀ M₁ : ℝ} (hab : a ≤ b) (hp : 1 < p) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {u : ℕ → ℝ → X₀} {v : ℕ → ℝ → X₁}
    (hu_bd : ∀ n, ∀ t ∈ Icc a b, ‖u n t‖ ≤ M₀)
    (hv_mem : ∀ n, MemLp (v n) (ENNReal.ofReal p) (volume.restrict (Icc a b)))
    (hv_lp : ∀ n, ∫ r in Icc a b, ‖v n r‖ ^ p ≤ M₁ ^ p)
    (hftc : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      j (i (u n t)) - j (i (u n s)) = ∫ r in s..t, v n r) :
    ∃ (φ : ℕ → ℕ) (w : C(Icc a b, X)), StrictMono φ ∧
      TendstoUniformlyOn (fun n t ↦ i (u (φ n) t)) (fun t ↦ if ht : t ∈ Icc a b then w ⟨t,
        ht⟩ else 0)
        atTop (Icc a b) := by
  let q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hpq : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hq_pos : 0 < q := by dsimp [q]; exact div_pos hp_pos (by linarith)
  have hholder : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖j (i (u n t)) - j (i (u n s))‖ ≤ M₁ * |t - s| ^ (1 / q) := by
    intro n s hs t ht
    rw [hftc n s hs t ht]
    wlog hst : s ≤ t generalizing s t
    · push Not at hst
      rw [intervalIntegral.integral_symm, norm_neg, abs_sub_comm]
      exact this t ht s hs hst.le
    have hsub : Ioc s t ⊆ Icc a b := fun r hr ↦ ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hmem_st : MemLp (fun r ↦ ‖v n r‖) (ENNReal.ofReal p) (volume.restrict (Ioc s t)) :=
      ((hv_mem n).mono_measure (Measure.restrict_mono hsub le_rfl)).norm
    have hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal q) (volume.restrict (Ioc s t)) :=
      memLp_const 1
    rw [intervalIntegral.integral_of_le hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioc s t)) (f := v n)
    have h2 : ∫ r in Ioc s t, ‖v n r‖ = ∫ r in Ioc s t, ‖v n r‖ * (1 : ℝ) := by simp
    have h3 : ∫ r in Ioc s t, ‖v n r‖ * (1 : ℝ) ≤
        (∫ r in Ioc s t, ‖v n r‖ ^ p) ^ (1 / p) * (∫ _ in Ioc s t, (1 : ℝ) ^ q) ^ (1 / q) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ zero_le_one)
        hmem_st hmem_one
    have hsub_int : ∫ r in Ioc s t, ‖v n r‖ ^ p ≤ M₁ ^ p := by
      have hint_p : Integrable (fun r ↦ ‖v n r‖ ^ p) (volume.restrict (Icc a b)) :=
        ((hv_mem n).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).congr
          (Eventually.of_forall fun r ↦ by simp [ENNReal.toReal_ofReal hp_pos.le])
      exact (setIntegral_mono_set hint_p (Eventually.of_forall fun _ ↦ by positivity)
        hsub.eventuallyLE).trans (hv_lp n)
    calc ‖∫ r in Ioc s t, v n r‖
        ≤ (∫ r in Ioc s t, ‖v n r‖ ^ p) ^ (1 / p) * (∫ _ in Ioc s t, (1 : ℝ) ^ q) ^ (1 / q) :=
          h1.trans (h2 ▸ h3)
      _ ≤ (M₁ ^ p) ^ (1 / p) * (t - s) ^ (1 / q) := by
          have hone : ∫ _ in Ioc s t, (1 : ℝ) ^ q = t - s := by
            simp [Real.volume_real_Ioc_of_le hst]
          rw [hone]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)
              hsub_int (by positivity))
            (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
      _ = M₁ * (t - s) ^ (1 / q) := by
          rw [← Real.rpow_mul hM₁, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hmod_lim : Tendsto (fun δ : ℝ ↦ M₁ * |δ| ^ (1 / q)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ M₁ * |δ| ^ (1 / q)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity))
    simpa only [abs_zero, Real.zero_rpow (by positivity : (1 / q : ℝ) ≠ 0), mul_zero] using
      hc.continuousAt.tendsto (x := (0 : ℝ))
  have hu_eq : Equicontinuous (fun n (t : Icc a b) ↦ j (i (u n t))) := fun t ↦ by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hmod_lim ε hε
    refine ⟨δ, hδ, fun s hs n ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hholder n s s.2 t t.2
    have h2 : M₁ * |t.val - s.val| ^ (1 / q) < ε := by
      have hdist_ts : dist (t.val - s.val) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_sub_comm]; exact hs
      have := hball hdist_ts
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hM₁ (Real.rpow_nonneg (abs_nonneg _) _))] at this
      exact this
    exact h1.trans_lt h2
  have hu_cont : ∀ n, ContinuousOn (fun t ↦ i (u n t)) (Icc a b) := fun n t ht ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ₀ : ℝ := ε / (4 * (M₀ + 1))
    obtain ⟨C, hC, hEhr⟩ := ehrling_lemma hi hj (show 0 < δ₀ by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hmod_lim (ε / (2 * C)) (by positivity)
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff := hEhr (u n s - u n t)
    conv_lhs at hdiff => rw [map_sub i]
    have hnorm_u : ‖u n s - u n t‖ ≤ 2 * M₀ :=
      (norm_sub_le _ _).trans (by linarith [hu_bd n s hs, hu_bd n t ht])
    have hterm1 : δ₀ * ‖u n s - u n t‖ < ε / 2 := by
      have h1 : δ₀ * ‖u n s - u n t‖ ≤ δ₀ * (2 * M₀) :=
        mul_le_mul_of_nonneg_left hnorm_u (by positivity)
      have h2 : δ₀ * (2 * M₀) < ε / 2 := by
        dsimp only [δ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith only [hε, hM₀]
      exact h1.trans_lt h2
    have hterm2 : C * ‖j (i (u n s - u n t))‖ < ε / 2 := by
      have h1 := hholder n t ht s hs
      rw [← map_sub j, ← map_sub i] at h1
      have h2 : M₁ * |s - t| ^ (1 / q) < ε / (2 * C) := by
        have := hball (show dist (s - t) 0 < δ by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg hM₁ (Real.rpow_nonneg (abs_nonneg _) _))] at this
        exact this
      calc C * ‖j (i (u n s - u n t))‖
          ≤ C * (M₁ * |s - t| ^ (1 / q)) := mul_le_mul_of_nonneg_left h1 hC.le
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left h2 hC
        _ = ε / 2 := by field_simp [hC.ne']
    linarith
  exact aubin_lions_continuous_of_equicontinuous hi hj hab hM₀ hu_bd hu_cont hu_eq

end ContinuousCompactness

/-! ### 3. Aubin–Lions–Simon compactness in `L^p(0, T; X)` (`1 ≤ p < ∞`) -/

section LpCompactness

/-- Composition of a `MemLp` function with a continuous linear map is `MemLp`. -/
private lemma memLp_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ} {p : ℝ≥0∞}
    (L : E →L[ℝ] F) {u : ℝ → E} (hu : MemLp u p μ) : MemLp (fun t ↦ L (u t)) p μ :=
  (hu.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ L.le_opNorm (u t))

/-- Reflection `t ↦ T - t` preserves Lebesgue measure on `ℝ`. -/
private lemma measurePreserving_sub_left' (T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ T - t) volume volume :=
  Measure.measurePreserving_sub_left (volume : Measure ℝ) T

/-- Elementary convexity inequality `(a + b)^p ≤ 2^(p - 1) * (a^p + b^p)` for `a, b ≥ 0`, `p ≥ 1`.
-/
private lemma add_rpow_le_two_pow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hL : (1 / 2 * a + 1 / 2 * b) ^ p = (2 : ℝ) ^ (-p) * (a + b) ^ p := by
    rw [show 1 / 2 * a + 1 / 2 * b = (2 : ℝ)⁻¹ * (a + b) by ring,
      Real.mul_rpow (by norm_num) (add_nonneg ha hb),
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [hL] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
    Real.rpow_zero, one_mul] at hmul
  have hR : (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = 2 ^ (p - 1) * (a ^ p + b ^ p) := by
    rw [show (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) =
      (2 ^ p * (2 : ℝ) ^ (-1 : ℝ)) * (a ^ p + b ^ p) by
        rw [Real.rpow_neg_one]; ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  rwa [hR] at hmul

/-- Jensen inequality for the norm of a Banach-valued average over `(0, h]`:
`‖h⁻¹ • ∫ s in 0..h, g s‖^p ≤ h⁻¹ * ∫ s in 0..h, ‖g s‖^p`. -/
private lemma norm_avg_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {h p : ℝ} (hh : 0 < h) (hp : 1 ≤ p)
    (hmem : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioc 0 h))) :
    ‖h⁻¹ • ∫ s in (0 : ℝ)..h, g s‖ ^ p ≤ h⁻¹ * ∫ s in (0 : ℝ)..h, ‖g s‖ ^ p := by
  let μh : Measure ℝ := (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)
  have : IsProbabilityMeasure μh := ⟨by
    simp only [μh, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top⟩
  have h_eq : ∀ f : ℝ → ℝ, ∫ s, f s ∂μh = h⁻¹ * ∫ s in (0 : ℝ)..h, f s := fun f ↦ by
    rw [intervalIntegral.integral_of_le hh.le, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  have hint_norm : Integrable (fun s ↦ ‖g s‖) μh := by
    have h1 : Integrable (fun s ↦ ‖g s‖) (volume.restrict (Ioc 0 h)) :=
      (hmem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)).norm
    exact h1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne')
  have hint_rpow : Integrable (fun s ↦ ‖g s‖ ^ p) μh := by
    have h1 : Integrable (fun s ↦ ‖g s‖ ^ p) (volume.restrict (Ioc 0 h)) :=
      (hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun s ↦ by
          simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)])
    exact h1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne')
  have hnorm_le : ‖h⁻¹ • ∫ s in (0 : ℝ)..h, g s‖ ≤ ∫ s, ‖g s‖ ∂μh := by
    calc ‖h⁻¹ • ∫ s in (0 : ℝ)..h, g s‖
        = h⁻¹ * ‖∫ s in Ioc 0 h, g s‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
            intervalIntegral.integral_of_le hh.le]
      _ ≤ h⁻¹ * ∫ s in Ioc 0 h, ‖g s‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm g) (inv_nonneg.mpr hh.le)
      _ = ∫ s, ‖g s‖ ∂μh := by rw [h_eq (fun s ↦ ‖g s‖), intervalIntegral.integral_of_le hh.le]
  have hcont_rp : ContinuousOn (fun x : ℝ ↦ x ^ p) (Ici 0) :=
    continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hjensen := (convexOn_rpow hp).map_integral_le hcont_rp isClosed_Ici
    (Eventually.of_forall fun s ↦ norm_nonneg (g s)) hint_norm hint_rpow
  have hstep1 := Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith : 0 ≤ p)
  exact hstep1.trans (by simpa only [h_eq (fun s ↦ ‖g s‖ ^ p)] using hjensen)

/-- Forward Steklov average `S_h u(t) = h⁻¹ • ∫₀ʰ u(t + s) ds`. -/
private noncomputable def steklovFwd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (h t : ℝ) : E :=
  h⁻¹ • ∫ s in (0 : ℝ)..h, u (t + s)

/-- Shifted `L^p` membership on `(0, h]` for `t ∈ [0, T/2]` and `0 < h ≤ T/2`. -/
@[nolint unusedArguments]
private lemma memLp_shift_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {T p t h : ℝ} (hp : 1 ≤ p) (_hh : 0 < h) (hhT : h ≤ T / 2)
    (ht : t ∈ Icc (0 : ℝ) (T / 2))
    (hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict (Icc 0 T))) :
    MemLp (fun s ↦ u (t + s)) (ENNReal.ofReal p) (volume.restrict (Ioc 0 h)) := by
  have hp_pos : 0 < p := by linarith
  have hsub : Ioc t (t + h) ⊆ Icc 0 T := fun r hr ↦
    ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hhT]⟩
  have hmem_shift := hu_mem.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmp_loc : MeasurePreserving (fun s : ℝ ↦ t + s) (volume.restrict (Ioc 0 h))
      (volume.restrict (Ioc t (t + h))) := by
    have hvol := measurePreserving_add_left (volume : Measure ℝ) t
    refine ⟨measurable_const_add t, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_add t) hs,
      Measure.restrict_apply ((measurable_const_add t) hs), Measure.restrict_apply hs]
    have hset : (fun r : ℝ ↦ t + r) ⁻¹' s ∩ Ioc 0 h =
      (fun r : ℝ ↦ t + r) ⁻¹' (Ioc t (t + h) ∩ s) := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_Ioc]
      exact ⟨fun ⟨hs', h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hs'⟩,
             fun ⟨⟨h1, h2⟩, hs'⟩ ↦ ⟨hs', by linarith, by linarith⟩⟩
    rw [hset, hvol.measure_preimage_emb (measurableEmbedding_addLeft t), inter_comm]
  exact hmem_shift.comp_measurePreserving hmp_loc

/-- Uniform `X₀` norm bound on `steklovFwd u h` for fixed `h ∈ (0, T / 2]`. -/
private lemma norm_steklovFwd_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {T p M₀ h t : ℝ} (hp : 1 ≤ p) (hM₀ : 0 ≤ M₀)
    (hh : 0 < h) (hhT : h ≤ T / 2) (ht : t ∈ Icc (0 : ℝ) (T / 2))
    (hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict (Icc 0 T)))
    (hu_lp : ∫ r in Icc (0 : ℝ) T, ‖u r‖ ^ p ≤ M₀ ^ p) :
    ‖steklovFwd u h t‖ ≤ h ^ (-(1 / p)) * M₀ := by
  have hp_pos : 0 < p := by linarith
  have hsh := memLp_shift_Ioc hp hh hhT ht hu_mem
  have havg := norm_avg_rpow_le hh hp hsh
  have hint_shift : ∫ s in (0 : ℝ)..h, ‖u (t + s)‖ ^ p ≤ M₀ ^ p := by
    have hcomp := intervalIntegral.integral_comp_add_left (fun r ↦ ‖u r‖ ^ p) t (a := 0) (b := h)
    rw [add_zero] at hcomp
    rw [hcomp, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    have hX0 : IntegrableOn (fun r ↦ ‖u r‖ ^ p) (Icc 0 T) volume := by
      have h1 :=
        hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp_pos.le] at h1
    exact (setIntegral_mono_set hX0 (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun r hr ↦
        ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hhT]⟩)).trans hu_lp
  have hpow : ‖steklovFwd u h t‖ ^ p ≤ (h ^ (-(1 / p)) * M₀) ^ p := by
    calc ‖steklovFwd u h t‖ ^ p
        ≤ h⁻¹ * ∫ s in (0 : ℝ)..h, ‖u (t + s)‖ ^ p := havg
      _ ≤ h⁻¹ * M₀ ^ p := mul_le_mul_of_nonneg_left hint_shift (inv_nonneg.mpr hh.le)
      _ = (h ^ (-(1 / p)) * M₀) ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg hh.le _) hM₀, ← Real.rpow_mul hh.le,
            show -(1 / p) * p = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one]
  exact le_of_not_gt fun hlt ↦ not_le_of_gt
    (Real.rpow_lt_rpow (mul_nonneg (Real.rpow_nonneg hh.le _) hM₀) hlt hp_pos) hpow

/-- Uniform `(M₁ / h)`-Lipschitz bound in `X₁` on `j ∘ i ∘ steklovFwd u h` for fixed `h ∈ (0, T /
2]`. -/
private lemma steklovFwd_lip_X1 {X₀ X X₁ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {i : X₀ →L[ℝ] X} {j : X →L[ℝ] X₁}
    {T p M₁ h : ℝ} (hp : 1 ≤ p) (_hM₁ : 0 ≤ M₁) (hh : 0 < h) (hhT : h ≤ T / 2)
    {u : ℝ → X₀} {v : ℝ → X₁}
    (hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict (Icc 0 T)))
    (hv_int : IntegrableOn v (Icc 0 T) volume)
    (hv_l1 : ∫ r in Icc (0 : ℝ) T, ‖v r‖ ≤ M₁)
    (hftc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      j (i (u t)) - j (i (u s)) = ∫ r in s..t, v r)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) (T / 2)) (ht₂ : t₂ ∈ Icc (0 : ℝ) (T / 2)) :
    ‖j (i (steklovFwd u h t₂)) - j (i (steklovFwd u h t₁))‖ ≤ (M₁ / h) * |t₂ - t₁| := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hint_u : IntegrableOn u (Icc 0 T) volume := hu_mem.integrable hp1
  have hint_jiu : ∀ a₁ b₁, a₁ ∈ Icc 0 T → b₁ ∈ Icc 0 T →
      IntervalIntegrable (fun r ↦ j (i (u r))) volume a₁ b₁ := fun a₁ b₁ ha₁ hb₁ ↦ by
    have hsub : uIoc a₁ b₁ ⊆ Icc 0 T := fun r hr ↦
      uIcc_subset_Icc ha₁ hb₁ (uIoc_subset_uIcc hr)
    exact intervalIntegrable_iff.mpr ((j.comp i).integrable_comp (hint_u.mono_set hsub))
  have hcm : ∀ t ∈ Icc (0 : ℝ) (T / 2),
      j (i (steklovFwd u h t)) = h⁻¹ • ∫ r in t..(t + h), j (i (u r)) := fun t ht ↦ by
    dsimp only [steklovFwd]
    have hsh : IntervalIntegrable (fun s ↦ u (t + s)) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr
        ((memLp_shift_Ioc hp hh hhT ht hu_mem).integrable hp1)
    rw [map_smul, map_smul]
    change h⁻¹ • ((j.comp i) (∫ s in (0 : ℝ)..h, u (t + s))) = _
    rw [← (j.comp i).intervalIntegral_comp_comm hsh]
    exact congrArg (h⁻¹ • ·) (by
      have hc := intervalIntegral.integral_comp_add_left (fun r ↦ j (i (u r))) t (a := 0) (b := h)
      rw [add_zero] at hc
      exact hc)
  rw [hcm t₁ ht₁, hcm t₂ ht₂, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have h_id : (∫ r in t₂..(t₂ + h), j (i (u r))) - (∫ r in t₁..(t₁ + h), j (i (u r))) =
      ∫ r in t₁..t₂, (j (i (u (r + h))) - j (i (u r))) := by
    have hi_1 : IntervalIntegrable (fun r ↦ j (i (u r))) volume t₁ t₂ :=
      hint_jiu t₁ t₂ ⟨ht₁.1, by linarith [ht₁.2]⟩ ⟨ht₂.1, by linarith [ht₂.2]⟩
    have hi_2 : IntervalIntegrable (fun r ↦ j (i (u r))) volume t₂ (t₂ + h) :=
      hint_jiu t₂ (t₂ + h) ⟨ht₂.1, by linarith [ht₂.2]⟩ ⟨by linarith [ht₂.1], by
        linarith [ht₂.2, hhT]⟩
    have hi_3 : IntervalIntegrable (fun r ↦ j (i (u r))) volume t₁ (t₁ + h) :=
      hint_jiu t₁ (t₁ + h) ⟨ht₁.1, by linarith [ht₁.2]⟩ ⟨by linarith [ht₁.1], by
        linarith [ht₁.2, hhT]⟩
    have hi_4 : IntervalIntegrable (fun r ↦ j (i (u r))) volume (t₁ + h) (t₂ + h) :=
      hint_jiu (t₁ + h) (t₂ + h) ⟨by linarith [ht₁.1], by linarith [ht₁.2, hhT]⟩
        ⟨by linarith [ht₂.1], by linarith [ht₂.2, hhT]⟩
    have hi_4' : IntervalIntegrable (fun r ↦ j (i (u (r + h)))) volume t₁ t₂ := by
      simpa only [add_sub_cancel_right] using hi_4.comp_add_right h
    have hshift : ∫ r in t₁..t₂, j (i (u (r + h))) = ∫ r in (t₁ + h)..(t₂ + h), j (i (u r)) :=
      intervalIntegral.integral_comp_add_right (fun r ↦ j (i (u r))) h
    rw [intervalIntegral.integral_sub hi_4' hi_1, hshift]
    have hA := intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2
    have hB := intervalIntegral.integral_add_adjacent_intervals hi_3 hi_4
    have hEq : (∫ r in t₁..t₂, j (i (u r))) + ∫ r in t₂..(t₂ + h), j (i (u r)) =
        (∫ r in t₁..(t₁ + h), j (i (u r))) + ∫ r in (t₁ + h)..(t₂ + h), j (i (u r)) :=
      hA.trans hB.symm
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hEq, add_comm])
  rw [h_id]
  have hbd : ‖∫ r in t₁..t₂, (j (i (u (r + h))) - j (i (u r)))‖ ≤ M₁ * |t₂ - t₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    have hm : r ∈ Icc 0 (T / 2) := uIcc_subset_Icc ht₁ ht₂ (uIoc_subset_uIcc hr)
    rw [hftc r ⟨hm.1, by linarith [hm.2]⟩ (r + h) ⟨by linarith [hm.1], by linarith [hm.2, hhT]⟩,
      intervalIntegral.integral_of_le (by linarith : r ≤ r + h)]
    exact (norm_integral_le_integral_norm v).trans
      ((setIntegral_mono_set hv_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun τ hτ ↦
          ⟨by linarith [hm.1, hτ.1], by linarith [hm.2, hτ.2, hhT]⟩)).trans hv_l1)
  calc h⁻¹ * ‖∫ r in t₁..t₂, (j (i (u (r + h))) - j (i (u r)))‖
      ≤ h⁻¹ * (M₁ * |t₂ - t₁|) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh.le)
    _ = (M₁ / h) * |t₂ - t₁| := by ring

/-- Uniform `L^p` approximation on `[0, T / 2]` by forward Steklov averages for a single pair
`(u, v)` with `u ∈ L^p(0, T; X₀)` and `j ∘ i ∘ u` having Bochner derivative `v ∈ L¹(0, T; X₁)`. -/
@[nolint unusedArguments]
private lemma steklovFwd_approx_lp {X₀ X X₁ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {i : X₀ →L[ℝ] X} {j : X →L[ℝ] X₁}
    {T p M₀ M₁ h ε C : ℝ} (_hT : 0 < T) (hp : 1 ≤ p) (_hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hh : 0 < h) (hhT : h ≤ T / 2) (hε : 0 < ε) (hC : 0 < C)
    (hEhr : ∀ x : X₀, ‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖)
    {u : ℝ → X₀} {v : ℝ → X₁}
    (hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict (Icc 0 T)))
    (hu_lp : ∫ t in Icc (0 : ℝ) T, ‖u t‖ ^ p ≤ M₀ ^ p)
    (hv_int : IntegrableOn v (Icc 0 T) volume)
    (hv_l1 : ∫ r in Icc (0 : ℝ) T, ‖v r‖ ≤ M₁)
    (hftc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      j (i (u t)) - j (i (u s)) = ∫ r in s..t, v r) :
    ∫ t in Icc (0 : ℝ) (T / 2), ‖i (u t) - i (steklovFwd u h t)‖ ^ p ≤
      2 ^ (p - 1) * (2 ^ p * M₀ ^ p * ε ^ p + C ^ p * M₁ ^ p * h) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have h1 : ∀ t ∈ Icc (0 : ℝ) (T / 2),
      MemLp (fun s ↦ u (t + s)) (ENNReal.ofReal p) (volume.restrict (Ioc 0 h)) :=
    fun t ht ↦ memLp_shift_Ioc hp hh hhT ht hu_mem
  have hqmp_add : Measure.QuasiMeasurePreserving (fun q : ℝ × ℝ ↦ q.1 + q.2)
      ((volume.restrict (Icc 0 (T / 2))).prod (volume.restrict (Ioc 0 h)))
      (volume.restrict (Icc 0 T)) := by
    refine ⟨measurable_add, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_add hs))).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h0 : volume (Icc 0 T ∩ s) = 0 := by rwa [Measure.restrict_apply hs, inter_comm] at hs0
    have hpres := (measurePreserving_add_left (volume : Measure ℝ) t).measure_preimage_emb
      (measurableEmbedding_addLeft t) (Icc 0 T ∩ s)
    have hsub' : (fun r ↦ t + r) ⁻¹' s ∩ Ioc 0 h ⊆ (fun r ↦ t + r) ⁻¹' (Icc 0 T ∩ s) :=
      fun r ⟨hr1, hr2⟩ ↦ ⟨⟨by linarith [ht.1, hr2.1], by linarith [ht.2, hr2.2, hhT]⟩, hr1⟩
    rw [Measure.restrict_apply ((measurable_add hs).preimage measurable_prodMk_left)]
    exact measure_mono_null hsub' (by rwa [hpres])
  have hmeas_S : AEStronglyMeasurable (fun t ↦ steklovFwd u h t)
      (volume.restrict (Icc 0 (T / 2))) := by
    have hm :=
      (hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_add).integral_prod_right'
    exact (hm.const_smul h⁻¹).congr (Eventually.of_forall fun t ↦ by
      simp [steklovFwd, intervalIntegral.integral_of_le hh.le])
  have hX0_int : IntegrableOn (fun t ↦ ‖u t‖ ^ p) (Icc 0 T) volume :=
    (hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun t ↦ by
        simp [ENNReal.toReal_ofReal hp_pos.le])
  -- Bound `∫_{Icc 0 (T/2)} ‖u t - steklovFwd u h t‖^p ≤ 2^p * M₀^p`.
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ ‖u (q.1 + q.2)‖ ^ p)
      ((volume.restrict (Icc 0 (T / 2))).prod (volume.restrict (Ioc 0 h))) := by
    have hmeas := hX0_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_add
    refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ((h1 t ht).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun s ↦ by
          simp [ENNReal.toReal_ofReal hp_pos.le])
    · refine (integrable_const (M₀ ^ p)).mono' hmeas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
      have heq : ∫ s in Ioc 0 h, ‖‖u (t + s)‖ ^ p‖ = ∫ r in Ioc t (t + h), ‖u r‖ ^ p := by
        simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hcomp :=
          intervalIntegral.integral_comp_add_left (fun r ↦ ‖u r‖ ^ p) t (a := 0) (b := h)
        rwa [add_zero, intervalIntegral.integral_of_le hh.le,
          intervalIntegral.integral_of_le (by linarith : t ≤ t + h)] at hcomp
      change ∫ s in Ioc 0 h, ‖‖u (t + s)‖ ^ p‖ ≤ M₀ ^ p
      rw [heq]
      exact (setIntegral_mono_set hX0_int (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun r hr ↦
          ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hhT]⟩)).trans hu_lp
  have hsub_half : Icc (0 : ℝ) (T / 2) ⊆ Icc 0 T := Icc_subset_Icc le_rfl (by linarith)
  have hint_diff0 : IntegrableOn (fun t ↦ ‖u t - steklovFwd u h t‖ ^ p) (Icc 0 (T / 2)) volume := by
    have hdom := ((hX0_int.mono_set hsub_half).add
      (hprod_int.integral_prod_left.const_mul h⁻¹)).const_mul (2 ^ (p - 1))
    refine hdom.mono'
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (((hu_mem.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub_half le_rfl)).sub hmeas_S).norm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have htri := Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le (u t) (steklovFwd u h t)) hp_pos.le
    have hadd := add_rpow_le_two_pow (norm_nonneg (u t)) (norm_nonneg (steklovFwd u h t)) hp
    have hj := norm_avg_rpow_le hh hp (h1 t ht)
    dsimp only [steklovFwd] at htri hadd ⊢
    simp_rw [intervalIntegral.integral_of_le hh.le] at hj htri hadd ⊢
    exact (htri.trans hadd).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) (by positivity))
  have hterm1 : ∫ t in Icc (0 : ℝ) (T / 2), ‖u t - steklovFwd u h t‖ ^ p ≤ 2 ^ p * M₀ ^ p := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) (T / 2),
        ‖u t - steklovFwd u h t‖ ^ p ≤
          2 ^ (p - 1) * (‖u t‖ ^ p + h⁻¹ * ∫ s in Ioc 0 h, ‖u (t + s)‖ ^ p) := fun t ht ↦ by
      have htri :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le (u t) (steklovFwd u h t)) hp_pos.le
      have hadd := add_rpow_le_two_pow (norm_nonneg (u t)) (norm_nonneg (steklovFwd u h t)) hp
      have hj := norm_avg_rpow_le hh hp (h1 t ht)
      dsimp only [steklovFwd] at htri hadd ⊢
      simp_rw [intervalIntegral.integral_of_le hh.le] at hj htri hadd ⊢
      exact (htri.trans hadd).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) (by
        positivity))
    have hsecond : h⁻¹ * ∫ t in Icc (0 : ℝ) (T / 2), ∫ s in Ioc 0 h, ‖u (t + s)‖ ^ p ≤ M₀ ^ p := by
      rw [integral_integral_swap hprod_int]
      have hinner : ∀ s ∈ Ioc (0 : ℝ) h,
          ∫ t in Icc (0 : ℝ) (T / 2), ‖u (t + s)‖ ^ p ≤ M₀ ^ p := fun s hs ↦ by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hcomp :=
          intervalIntegral.integral_comp_add_right (fun r ↦ ‖u r‖ ^ p) s (a := 0) (b := T / 2)
        rw [zero_add, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T / 2),
          intervalIntegral.integral_of_le (by linarith : s ≤ T / 2 + s)] at hcomp
        rw [hcomp]
        exact (setIntegral_mono_set hX0_int (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun r hr ↦
            ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2, hhT]⟩)).trans hu_lp
      have hle := setIntegral_mono_on hprod_int.integral_prod_right (integrableOn_const (by simp))
        measurableSet_Ioc hinner
      simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh.le, sub_zero] at hle
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)).trans_eq (by field_simp [hh.ne'])
    have hfirst : ∫ t in Icc (0 : ℝ) (T / 2), ‖u t‖ ^ p ≤ M₀ ^ p :=
      (setIntegral_mono_set hX0_int (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)).trans hu_lp
    calc ∫ t in Icc (0 : ℝ) (T / 2), ‖u t - steklovFwd u h t‖ ^ p
        ≤ ∫ t in Icc (0 : ℝ) (T / 2),
            2 ^ (p - 1) * (‖u t‖ ^ p + h⁻¹ * ∫ s in Ioc 0 h, ‖u (t + s)‖ ^ p) :=
          setIntegral_mono_on hint_diff0
            (((hX0_int.mono_set hsub_half).add
              (hprod_int.integral_prod_left.const_mul h⁻¹)).const_mul (2 ^ (p - 1)))
            measurableSet_Icc hpt
      _ = 2 ^ (p - 1) * ((∫ t in Icc (0 : ℝ) (T / 2), ‖u t‖ ^ p) +
            h⁻¹ * ∫ t in Icc (0 : ℝ) (T / 2), ∫ s in Ioc 0 h, ‖u (t + s)‖ ^ p) := by
          rw [integral_const_mul, integral_add
            (hX0_int.mono_set hsub_half)
            (hprod_int.integral_prod_left.const_mul h⁻¹), integral_const_mul]
      _ ≤ 2 ^ (p - 1) * (M₀ ^ p + M₀ ^ p) := by gcongr
      _ = 2 ^ p * M₀ ^ p := by
          have h2 : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
            rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
          rw [← two_mul, ← mul_assoc, h2]
  -- Bound `∫_{Icc 0 (T/2)} ‖j (i (u t - steklovFwd u h t))‖^p ≤ M₁^p * h` via Tonelli.
  let F : ℝ × ℝ → ℝ := fun q ↦ if q.2 ∈ Ioc q.1 (q.1 + h) then ‖v q.2‖ else 0
  have hF_int : Integrable F ((volume.restrict (Icc 0 (T / 2))).prod (volume.restrict (Icc 0 T)))
    := by
    have hmeas_S' : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioc q.1 (q.1 + h)} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    have hdom : Integrable (fun q : ℝ × ℝ ↦ ‖v q.2‖)
        ((volume.restrict (Icc 0 (T / 2))).prod (volume.restrict (Icc 0 T))) :=
      ((integrable_const (1 : ℝ)).mul_prod hv_int.norm).congr
        (Eventually.of_forall fun _ ↦ one_mul _)
    refine hdom.mono' (hdom.aestronglyMeasurable.indicator hmeas_S' |>.congr
      (Eventually.of_forall fun q ↦ by simp [F, Set.indicator]))
      (Eventually.of_forall fun q ↦ by dsimp only [F]; split_ifs <;> simp [norm_nonneg])
  have hF_eq : ∀ t ∈ Icc (0 : ℝ) (T / 2),
      ∫ r in Ioc t (t + h), ‖v r‖ = ∫ r in Icc (0 : ℝ) T, F (t, r) := fun t ht ↦ by
    have hsub : Ioc t (t + h) ⊆ Icc 0 T := fun r hr ↦
      ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hhT]⟩
    have heq : (fun r ↦ F (t, r)) = Set.indicator (Ioc t (t + h)) (fun r ↦ ‖v r‖) := by
      ext r; simp [F, Set.indicator]
    rw [heq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  have hpt_X1 : ∀ t ∈ Icc (0 : ℝ) (T / 2),
      ‖j (i (u t - steklovFwd u h t))‖ ≤ ∫ r in Ioc t (t + h), ‖v r‖ := fun t ht ↦ by
    have hsh_int : IntervalIntegrable (fun s ↦ u (t + s)) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr ((h1 t ht).integrable hp1)
    have hcomm : j (i (steklovFwd u h t)) = h⁻¹ • ∫ s in (0 : ℝ)..h, j (i (u (t + s))) := by
      dsimp only [steklovFwd]
      rw [map_smul, map_smul]
      change h⁻¹ • ((j.comp i) (∫ s in (0 : ℝ)..h, u (t + s))) = _
      rw [← (j.comp i).intervalIntegral_comp_comm hsh_int]; rfl
    have hsh_jiu : IntervalIntegrable (fun s ↦ j (i (u (t + s)))) volume 0 h :=
      intervalIntegrable_iff.mpr ((j.comp i).integrable_comp (intervalIntegrable_iff.mp hsh_int))
    have hdiff_eq : j (i (u t - steklovFwd u h t)) =
        h⁻¹ • ∫ s in (0 : ℝ)..h, (j (i (u t)) - j (i (u (t + s)))) := by
      rw [map_sub i, map_sub j, hcomm,
        intervalIntegral.integral_sub intervalIntegrable_const hsh_jiu,
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
        inv_mul_cancel₀ hh.ne', one_smul]
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ j (i (u t)) - j (i (u (t + s))))
      (C := ∫ r in Ioc t (t + h), ‖v r‖)
      (fun s hs ↦ by
        have hm : s ∈ Ioc 0 h := uIoc_of_le hh.le ▸ hs
        have hsub := hftc t ⟨ht.1, by linarith [ht.2]⟩
          (t + s) ⟨by linarith [ht.1, hm.1], by linarith [ht.2, hm.2, hhT]⟩
        rw [show j (i (u t)) - j (i (u (t + s))) = -(j (i (u (t + s))) - j (i (u t))) by abel,
          norm_neg, hsub, intervalIntegral.integral_of_le (by linarith [hm.1] : t ≤ t + s)]
        exact (norm_integral_le_integral_norm v).trans
          (setIntegral_mono_set (IntegrableOn.mono_set hv_int.norm fun r hr ↦
            ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hhT]⟩)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun r hr ↦ ⟨hr.1, hr.2.trans (by linarith [hm.2])⟩)))
    rw [sub_zero, abs_of_pos hh] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh.le)).trans_eq (by field_simp [hh.ne'])
  have hpt_pow : ∀ t ∈ Icc (0 : ℝ) (T / 2),
      ‖j (i (u t - steklovFwd u h t))‖ ^ p ≤ M₁ ^ (p - 1) * ∫ r in Icc (0 : ℝ) T, F (t, r) :=
    fun t ht ↦ by
      rw [← hF_eq t ht]
      have hI : ∫ r in Ioc t (t + h), ‖v r‖ ≤ M₁ :=
        (setIntegral_mono_set hv_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun r hr ↦
            ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hhT]⟩)).trans hv_l1
      have hIn : 0 ≤ ∫ r in Ioc t (t + h), ‖v r‖ :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
      calc ‖j (i (u t - steklovFwd u h t))‖ ^ p
          ≤ (∫ r in Ioc t (t + h), ‖v r‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hpt_X1 t ht) hp_pos.le
        _ = (∫ r in Ioc t (t + h), ‖v r‖) ^ (p - 1) * ∫ r in Ioc t (t + h), ‖v r‖ := by
            rw [← Real.rpow_add_one' hIn (by linarith : p - 1 + 1 ≠ 0)]; ring_nf
        _ ≤ M₁ ^ (p - 1) * ∫ r in Ioc t (t + h), ‖v r‖ := by
            gcongr
  have hint_diff1 : IntegrableOn (fun t ↦ ‖j (i (u t - steklovFwd u h t))‖ ^ p)
      (Icc 0 (T / 2)) volume := by
    refine (hF_int.integral_prod_left.const_mul (M₁ ^ (p - 1))).mono'
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (((j.comp i).continuous.comp_aestronglyMeasurable
          ((hu_mem.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_half le_rfl)).sub
            hmeas_S)).norm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpt_pow t ht
  have hterm2 : ∫ t in Icc (0 : ℝ) (T / 2), ‖j (i (u t - steklovFwd u h t))‖ ^ p ≤ M₁ ^ p * h := by
    have htonelli : ∫ t in Icc (0 : ℝ) (T / 2), ∫ r in Icc (0 : ℝ) T, F (t, r) ≤ M₁ * h := by
      rw [integral_integral_swap hF_int]
      calc ∫ r in Icc (0 : ℝ) T, ∫ t in Icc (0 : ℝ) (T / 2), F (t, r)
          ≤ ∫ r in Icc (0 : ℝ) T, ‖v r‖ * h := by
            refine setIntegral_mono_on hF_int.integral_prod_right (hv_int.norm.mul_const h)
              measurableSet_Icc fun r _ ↦ ?_
            have heq : (fun t ↦ F (t, r)) = Set.indicator (Ico (r - h) r) (fun _ ↦ ‖v r‖) := by
              ext t; simp only [F, Set.indicator, mem_Ioc, mem_Ico]
              have hiff : (t < r ∧ r ≤ t + h) ↔ (r - h ≤ t ∧ t < r) :=
                ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, a⟩, fun ⟨a, b⟩ ↦ ⟨b, by linarith⟩⟩
              simp only [hiff]
            rw [heq, setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
              mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hto := ENNReal.toReal_mono (by simp : volume (Ico (r - h) r) ≠ ∞)
              (measure_mono (inter_subset_right (s := Icc (0 : ℝ) (T / 2)) (t := Ico (r - h) r)))
            simpa [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal hh.le] using hto
        _ = (∫ r in Icc (0 : ℝ) T, ‖v r‖) * h := integral_mul_const h _
        _ ≤ M₁ * h := mul_le_mul_of_nonneg_right hv_l1 hh.le
    calc ∫ t in Icc (0 : ℝ) (T / 2), ‖j (i (u t - steklovFwd u h t))‖ ^ p
        ≤ ∫ t in Icc (0 : ℝ) (T / 2), M₁ ^ (p - 1) * ∫ r in Icc (0 : ℝ) T, F (t, r) :=
          setIntegral_mono_on hint_diff1 (hF_int.integral_prod_left.const_mul (M₁ ^ (p - 1)))
            measurableSet_Icc hpt_pow
      _ = M₁ ^ (p - 1) * ∫ t in Icc (0 : ℝ) (T / 2), ∫ r in Icc (0 : ℝ) T, F (t, r) :=
          integral_const_mul _ _
      _ ≤ M₁ ^ (p - 1) * (M₁ * h) := mul_le_mul_of_nonneg_left htonelli (by positivity)
      _ = M₁ ^ p * h := by
          rw [← mul_assoc]; congr 1
          by_cases hM : M₁ = 0
          · subst hM; simp [Real.zero_rpow hp_pos.ne']
          · rw [← Real.rpow_add_one hM]; ring_nf
  -- Combine Ehrling's lemma pointwise with `hterm1` and `hterm2`.
  have hpt_X : ∀ t ∈ Icc (0 : ℝ) (T / 2),
      ‖i (u t) - i (steklovFwd u h t)‖ ^ p ≤
        2 ^ (p - 1) * (ε ^ p * ‖u t - steklovFwd u h t‖ ^ p +
          C ^ p * ‖j (i (u t - steklovFwd u h t))‖ ^ p) := fun t _ ↦ by
    have hE := hEhr (u t - steklovFwd u h t)
    conv_lhs at hE => rw [map_sub i]
    have h1' := Real.rpow_le_rpow (norm_nonneg _) hE hp_pos.le
    have h2' := add_rpow_le_two_pow
      (mul_nonneg hε.le (norm_nonneg (u t - steklovFwd u h t)))
      (mul_nonneg hC.le (norm_nonneg (j (i (u t - steklovFwd u h t))))) hp
    rw [Real.mul_rpow hε.le (norm_nonneg _), Real.mul_rpow hC.le (norm_nonneg _)] at h2'
    exact h1'.trans h2'
  have hint_X : IntegrableOn (fun t ↦ ‖i (u t) - i (steklovFwd u h t)‖ ^ p)
      (Icc 0 (T / 2)) volume := by
    have hdom := ((hint_diff0.const_mul (ε ^ p)).add (hint_diff1.const_mul (C ^ p))).const_mul
      (2 ^ (p - 1))
    refine hdom.mono'
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (((i.continuous.comp_aestronglyMeasurable
          (hu_mem.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_half le_rfl))).sub
          (i.continuous.comp_aestronglyMeasurable hmeas_S)).norm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpt_X t ht
  calc ∫ t in Icc (0 : ℝ) (T / 2), ‖i (u t) - i (steklovFwd u h t)‖ ^ p
      ≤ ∫ t in Icc (0 : ℝ) (T / 2),
          2 ^ (p - 1) * (ε ^ p * ‖u t - steklovFwd u h t‖ ^ p +
            C ^ p * ‖j (i (u t - steklovFwd u h t))‖ ^ p) :=
        setIntegral_mono_on hint_X
          (((hint_diff0.const_mul (ε ^ p)).add (hint_diff1.const_mul (C ^ p))).const_mul
            (2 ^ (p - 1)))
          measurableSet_Icc hpt_X
    _ = 2 ^ (p - 1) * (ε ^ p * (∫ t in Icc (0 : ℝ) (T / 2), ‖u t - steklovFwd u h t‖ ^ p) +
          C ^ p * (∫ t in Icc (0 : ℝ) (T / 2), ‖j (i (u t - steklovFwd u h t))‖ ^ p)) := by
        rw [integral_const_mul, integral_add (hint_diff0.const_mul _) (hint_diff1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 ^ (p - 1) * (ε ^ p * (2 ^ p * M₀ ^ p) + C ^ p * (M₁ ^ p * h)) := by gcongr
    _ = 2 ^ (p - 1) * (2 ^ p * M₀ ^ p * ε ^ p + C ^ p * M₁ ^ p * h) := by ring

/-- Helper: time-reversal preserves `MemLp` on `Icc 0 T`. -/
@[nolint unusedArguments]
private lemma memLp_comp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {T p : ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (Icc 0 T))) :
    MemLp (fun t ↦ u (T - t)) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ T - t) (volume.restrict (Icc 0 T))
      (volume.restrict (Icc 0 T)) := by
    have hvol := measurePreserving_sub_left' T
    refine ⟨measurable_const_sub T, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_sub T) hs,
      Measure.restrict_apply ((measurable_const_sub T) hs), Measure.restrict_apply hs]
    have hset : (fun t : ℝ ↦ T - t) ⁻¹' s ∩ Icc 0 T = (fun t : ℝ ↦ T - t) ⁻¹' (Icc 0 T ∩ s) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨hs', h1', h2'⟩ ↦ ⟨⟨by linarith, by linarith⟩, hs'⟩,
             fun ⟨⟨h1', h2'⟩, hs'⟩ ↦ ⟨hs', by linarith, by linarith⟩⟩
    rw [hset, hvol.measure_preimage_emb (measurableEmbedding_subLeft T), inter_comm]
  exact hu.comp_measurePreserving hmp

/-- Helper: total boundedness of the forward Steklov family in `L^p(0, T / 2; X)` via
Arzelà–Ascoli and Ehrling's lemma. -/
@[nolint unusedArguments]
private lemma totallyBounded_steklovFwd_lp {X₀ X X₁ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {i : X₀ →L[ℝ] X} {j : X →L[ℝ] X₁}
    (hi : IsCompactOperator i) (hj : Function.Injective j)
    {T p M₀ M₁ h : ℝ} (_hT : 0 < T) (hp : 1 ≤ p) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hh : 0 < h) (hhT : h ≤ T / 2)
    {u : ℕ → ℝ → X₀} {v : ℕ → ℝ → X₁}
    (hu_mem : ∀ n, MemLp (u n) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)))
    (hu_lp : ∀ n, ∫ t in Icc (0 : ℝ) T, ‖u n t‖ ^ p ≤ M₀ ^ p)
    (hv_int : ∀ n, IntegrableOn (v n) (Icc 0 T) volume)
    (hv_l1 : ∀ n, ∫ r in Icc (0 : ℝ) T, ‖v n r‖ ≤ M₁)
    (hftc : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      j (i (u n t)) - j (i (u n s)) = ∫ r in s..t, v n r) :
    ∀ δ : ℝ, 0 < δ → ∃ F : Finset (Lp X (ENNReal.ofReal p) (volume.restrict (Icc 0 (T / 2)))),
      ∀ n : ℕ, ∃ y ∈ F,
        eLpNorm (fun t ↦ i (steklovFwd (u n) h t) - y t)
          (ENNReal.ofReal p) (volume.restrict (Icc 0 (T / 2))) < ENNReal.ofReal δ := by
  have hp_pos : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let S : ℕ → ℝ → X₀ := fun n ↦ steklovFwd (u n) h
  have hS_bd : ∀ n, ∀ t ∈ Icc (0 : ℝ) (T / 2), ‖S n t‖ ≤ h ^ (-(1 / p)) * M₀ :=
    fun n t ht ↦ norm_steklovFwd_le hp hM₀ hh hhT ht (hu_mem n) (hu_lp n)
  have hS_lip : ∀ n, ∀ s ∈ Icc (0 : ℝ) (T / 2), ∀ t ∈ Icc (0 : ℝ) (T / 2),
      ‖j (i (S n t)) - j (i (S n s))‖ ≤ (M₁ / h) * |t - s| :=
    fun n s hs t ht ↦ steklovFwd_lip_X1 hp hM₁ hh hhT (hu_mem n) (hv_int n) (hv_l1 n) (hftc n) hs ht
  have hS_cont : ∀ n, ContinuousOn (fun t ↦ i (S n t)) (Icc 0 (T / 2)) := fun n t ht ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let Mh : ℝ := h ^ (-(1 / p)) * M₀
    let δ₀ : ℝ := ε / (4 * (Mh + 1))
    obtain ⟨C, hC, hEhr⟩ := ehrling_lemma hi hj (show 0 < δ₀ by positivity)
    refine ⟨ε / (2 * C * (M₁ / h + 1)), by positivity, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff := hEhr (S n s - S n t)
    conv_lhs at hdiff => rw [map_sub i]
    have hnorm_u : ‖S n s - S n t‖ ≤ 2 * Mh :=
      (norm_sub_le _ _).trans (by linarith [hS_bd n s hs, hS_bd n t ht])
    have ht1 : δ₀ * ‖S n s - S n t‖ < ε / 2 :=
      (mul_le_mul_of_nonneg_left hnorm_u (by positivity)).trans_lt (by
        dsimp only [δ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith only [hε, show 0 ≤ Mh by positivity])
    have ht2 : C * ‖j (i (S n s - S n t))‖ < ε / 2 := by
      have hl := hS_lip n t ht s hs
      rw [← Real.dist_eq, ← map_sub j, ← map_sub i] at hl
      calc C * ‖j (i (S n s - S n t))‖
          ≤ C * ((M₁ / h) * dist s t) := mul_le_mul_of_nonneg_left hl hC.le
        _ ≤ C * ((M₁ / h + 1) * dist s t) := by gcongr; linarith
        _ < C * ((M₁ / h + 1) * (ε / (2 * C * (M₁ / h + 1)))) := by gcongr
        _ = ε / 2 := by field_simp [hC.ne', show M₁ / h + 1 ≠ 0 by positivity]
    linarith
  let fC : ℕ → C(Icc (0 : ℝ) (T / 2), X) := fun n ↦ ⟨fun t ↦ i (S n t), (hS_cont n).domRestrict⟩
  have hK_cpt : IsCompact (closure (i '' Metric.closedBall (0 : X₀) (h ^ (-(1 / p)) * M₀))) := by
    obtain ⟨K, hKc, hKsub⟩ := hi.image_subset_compact_of_bounded (f := i.toLinearMap)
      (Metric.isBounded_closedBall (x := (0 : X₀)) (r := h ^ (-(1 / p)) * M₀))
    exact hKc.of_isClosed_subset isClosed_closure (closure_minimal hKsub hKc.isClosed)
  have hf_eq : Equicontinuous (fun n ↦ ⇑(fC n)) := fun t ↦ by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let Mh : ℝ := h ^ (-(1 / p)) * M₀
    let δ₀ : ℝ := ε / (4 * (Mh + 1))
    obtain ⟨C, hC, hEhr⟩ := ehrling_lemma hi hj (show 0 < δ₀ by positivity)
    refine ⟨ε / (2 * C * (M₁ / h + 1)), by positivity, fun s hs n ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff := hEhr (S n t - S n s)
    conv_lhs at hdiff => rw [map_sub i]
    have hnorm_u : ‖S n t - S n s‖ ≤ 2 * Mh :=
      (norm_sub_le _ _).trans (by linarith [hS_bd n t t.2, hS_bd n s s.2])
    have ht1 : δ₀ * ‖S n t - S n s‖ < ε / 2 :=
      (mul_le_mul_of_nonneg_left hnorm_u (by positivity)).trans_lt (by
        dsimp only [δ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith only [hε, show 0 ≤ Mh by positivity])
    have ht2 : C * ‖j (i (S n t - S n s))‖ < ε / 2 := by
      have hl := hS_lip n s s.2 t t.2
      have hd : |t.val - s.val| = dist s t := by rw [abs_sub_comm, ← Real.dist_eq]; rfl
      rw [hd, ← map_sub j, ← map_sub i] at hl
      calc C * ‖j (i (S n t - S n s))‖
          ≤ C * ((M₁ / h) * dist s t) := mul_le_mul_of_nonneg_left hl hC.le
        _ ≤ C * ((M₁ / h + 1) * dist s t) := by gcongr; linarith
        _ < C * ((M₁ / h + 1) * (ε / (2 * C * (M₁ / h + 1)))) := by gcongr
        _ = ε / 2 := by field_simp [hC.ne', show M₁ / h + 1 ≠ 0 by positivity]
    change ‖i (S n t) - i (S n s)‖ < ε; linarith
  have hcompC : IsCompact (closure (range fC)) :=
    ContinuousMap.isCompact_closure_range_of_equicontinuous hK_cpt hf_eq
      (fun n t ↦ subset_closure ⟨S n t, by
        simpa [Metric.mem_closedBall, dist_zero_right] using hS_bd n t t.2, rfl⟩)
  intro δ hδ
  let μ := volume.restrict (Icc (0 : ℝ) (T / 2))
  let η : ℝ := δ / ((T / 2) ^ (1 / p) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨FC, hFC_fin, hFC_cover⟩ := Metric.totallyBounded_iff.mp hcompC.totallyBounded η hη
  let toLpC : C(Icc (0 : ℝ) (T / 2), X) → Lp X (ENNReal.ofReal p) μ := fun g ↦
    have hm : MemLp (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) (T / 2) then g ⟨t, ht⟩ else 0)
        (ENNReal.ofReal p) μ := by
      have hcont : ContinuousOn (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) (T / 2) then g ⟨t, ht⟩ else 0)
          (Icc 0 (T / 2)) :=
        continuousOn_iff_continuous_domRestrict.mpr (g.continuous.congr fun t ↦ by
          change g t = if ht : (t : ℝ) ∈ Icc (0 : ℝ) (T / 2) then g ⟨t, ht⟩ else 0
          rw [dite_eq_left t.2])
      exact MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) ‖g‖
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            simp [ht, ContinuousMap.norm_coe_le_norm])
    hm.toLp _
  classical
  refine ⟨hFC_fin.toFinset.image toLpC, fun n ↦ ?_⟩
  obtain ⟨g, hgFC, hdist⟩ := mem_iUnion₂.mp (hFC_cover (subset_closure (mem_range_self n)))
  rw [Metric.mem_ball] at hdist
  refine ⟨toLpC g, Finset.mem_image.mpr ⟨g, hFC_fin.mem_toFinset.mpr hgFC, rfl⟩, ?_⟩
  have hto_ae : (toLpC g : ℝ → X) =ᵐ[μ] fun t ↦ if ht : t ∈ Icc (0 : ℝ) (T / 2) then g ⟨t,
    ht⟩ else 0 :=
    MemLp.coeFn_toLp _
  have hle_eLp : eLpNorm (fun t ↦ i (S n t) - toLpC g t) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (η * (T / 2) ^ (1 / p)) := by
    have hcongr : eLpNorm (fun t ↦ i (S n t) - toLpC g t) (ENNReal.ofReal p) μ =
        eLpNorm (fun t ↦ i (S n t) - if ht : t ∈ Icc (0 : ℝ) (T / 2) then g ⟨t, ht⟩ else 0)
          (ENNReal.ofReal p) μ :=
      eLpNorm_congr_ae (hto_ae.mono fun t ht ↦ by simp [ht])
    rw [hcongr]
    have hcont_g : ContinuousOn (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) (T / 2) then g ⟨t, ht⟩ else 0)
        (Icc 0 (T / 2)) :=
      continuousOn_iff_continuous_domRestrict.mpr (g.continuous.congr fun t ↦ by
        change g t = if ht : (t : ℝ) ∈ Icc (0 : ℝ) (T / 2) then g ⟨t, ht⟩ else 0
        rw [dite_eq_left t.2])
    have hstep := eLpNorm_le_of_ae_bound (μ := μ) (p := ENNReal.ofReal p) (C := η)
      (((hS_cont n).sub hcont_g).aestronglyMeasurable measurableSet_Icc)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [Pi.sub_apply, dite_eq_left ht, ← dist_eq_norm]
          exact (continuousMap_dist_coe_le_dist (fC n) g ⟨t, ht⟩).trans hdist.le)
    refine hstep.trans ?_
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hp_pos.le]
    rw [ENNReal.ofReal_mul hη.le, mul_comm (ENNReal.ofReal η),
      ENNReal.ofReal_rpow_of_nonneg (by linarith : 0 ≤ T / 2) (by positivity)]
    simp [one_div]
  refine hle_eLp.trans_lt (ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr ?_)
  dsimp only [η]
  have hden : 0 < (T / 2) ^ (1 / p) + 1 := by positivity
  calc δ / ((T / 2) ^ (1 / p) + 1) * (T / 2) ^ (1 / p)
      < δ / ((T / 2) ^ (1 / p) + 1) * ((T / 2) ^ (1 / p) + 1) := by gcongr; linarith
    _ = δ := by field_simp [hden.ne']

/-- **Aubin–Lions–Simon compactness lemma in `L^p(0, T; X)`** (`1 ≤ p < ∞`)
([temam1997], Chapter III, Theorem 2.1): for any compact continuous linear map `i : X₀ →L[ℝ] X`
and injective continuous linear map `j : X →L[ℝ] X₁` between real Banach spaces (with NO
reflexivity or separability assumptions), any sequence uniformly bounded in `L^p(0, T; X₀)`
whose Bochner derivatives in `X₁` are uniformly bounded in `L¹(0, T; X₁)` (subsuming `L^r` for
every `1 ≤ r ≤ ∞`) has a subsequence converging strongly in `L^p(0, T; X)`.
Adapted; differs from [temam1997] in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Theorem 2.1, Aubin-Lions compactness lemma in Lp"
  (relation := adapted)]
theorem aubin_lions_lp {X₀ X X₁ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {i : X₀ →L[ℝ] X} {j : X →L[ℝ] X₁}
    (hi : IsCompactOperator i) (hj : Function.Injective j)
    {T p M₀ M₁ : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {u : ℕ → ℝ → X₀} {v : ℕ → ℝ → X₁}
    (hu_mem : ∀ n, MemLp (u n) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)))
    (hu_lp : ∀ n, ∫ t in Icc (0 : ℝ) T, ‖u n t‖ ^ p ≤ M₀ ^ p)
    (hv_int : ∀ n, IntegrableOn (v n) (Icc 0 T) volume)
    (hv_l1 : ∀ n, ∫ r in Icc (0 : ℝ) T, ‖v n r‖ ≤ M₁)
    (hftc : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      j (i (u n t)) - j (i (u n s)) = ∫ r in s..t, v n r) :
    ∃ (φ : ℕ → ℕ) (w : Lp X (ENNReal.ofReal p) (volume.restrict (Icc 0 T))),
      StrictMono φ ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ i (u (φ n) t) - w t)
        (ENNReal.ofReal p) (volume.restrict (Icc 0 T))) atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let μ := volume.restrict (Icc (0 : ℝ) T)
  let μL := volume.restrict (Icc (0 : ℝ) (T / 2))
  let μR := volume.restrict (Ioc (T / 2) T)
  let f : ℕ → Lp X (ENNReal.ofReal p) μ :=
    fun n ↦ (memLp_comp_clm i (hu_mem n)).toLp (fun t ↦ i (u n t))
  -- Show `range f` is totally bounded in the complete space `Lp X p μ`.
  have htb : TotallyBounded (range f) := by
    rw [Metric.totallyBounded_iff]
    intro η hη
    let α : ℝ := (η / 3) ^ p / 2
    have hα : 0 < α := by positivity
    -- Choose `ε > 0` so `2^(p-1) * 2^p * M₀^p * ε^p < α / 2`.
    let K₀ : ℝ := 2 ^ (p - 1) * 2 ^ p * M₀ ^ p + 1
    have hK₀ : 0 < K₀ := by positivity
    let ε : ℝ := (α / (2 * K₀)) ^ (1 / p)
    have hε : 0 < ε := by positivity
    obtain ⟨C, hC, hEhr⟩ := ehrling_lemma hi hj hε
    -- Choose `h ∈ (0, T / 2]` so `2^(p-1) * C^p * M₁^p * h < α / 2`.
    let K₁ : ℝ := 2 ^ (p - 1) * C ^ p * M₁ ^ p + 1
    have hK₁ : 0 < K₁ := by positivity
    let h : ℝ := min (T / 2) (α / (2 * K₁))
    have hh : 0 < h := lt_min (by linarith) (by positivity)
    have hhT : h ≤ T / 2 := min_le_left _ _
    have happrox_val : 2 ^ (p - 1) * (2 ^ p * M₀ ^ p * ε ^ p + C ^ p * M₁ ^ p * h) < α := by
      have h1 : 2 ^ (p - 1) * 2 ^ p * M₀ ^ p * ε ^ p < α / 2 := by
        have hεp : ε ^ p = α / (2 * K₀) := by
          dsimp only [ε];
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        rw [hεp]
        have : 2 ^ (p - 1) * 2 ^ p * M₀ ^ p < K₀ := by dsimp [K₀]; linarith
        calc 2 ^ (p - 1) * 2 ^ p * M₀ ^ p * (α / (2 * K₀))
            < K₀ * (α / (2 * K₀)) := mul_lt_mul_of_pos_right this (by positivity)
          _ = α / 2 := by field_simp [hK₀.ne']
      have h2 : 2 ^ (p - 1) * C ^ p * M₁ ^ p * h < α / 2 := by
        have : 2 ^ (p - 1) * C ^ p * M₁ ^ p < K₁ := by dsimp [K₁]; linarith
        calc 2 ^ (p - 1) * C ^ p * M₁ ^ p * h
            ≤ 2 ^ (p - 1) * C ^ p * M₁ ^ p * (α / (2 * K₁)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ < K₁ * (α / (2 * K₁)) := mul_lt_mul_of_pos_right this (by positivity)
          _ = α / 2 := by field_simp [hK₁.ne']
      linarith
    -- Forward net on `[0, T / 2]`.
    obtain ⟨FL, hFL⟩ := totallyBounded_steklovFwd_lp hi hj hT hp hM₀ hM₁ hh hhT
      hu_mem hu_lp hv_int hv_l1 hftc (η / 6) (by positivity)
    -- Time-reversed net on `[T / 2, T]` reusing the exact same lemma.
    let uRev : ℕ → ℝ → X₀ := fun n t ↦ u n (T - t)
    let vRev : ℕ → ℝ → X₁ := fun n t ↦ -v n (T - t)
    have huRev_mem : ∀ n, MemLp (uRev n) (ENNReal.ofReal p) μ := fun n ↦ memLp_comp_sub (hu_mem n)
    have huRev_lp : ∀ n, ∫ t in Icc (0 : ℝ) T, ‖uRev n t‖ ^ p ≤ M₀ ^ p := fun n ↦ by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      have hcomp :=
        intervalIntegral.integral_comp_sub_left (fun r ↦ ‖u n r‖ ^ p) T (a := 0) (b := T)
      rw [sub_zero, sub_self] at hcomp
      change ∫ t in (0 : ℝ)..T, ‖u n (T - t)‖ ^ p ≤ M₀ ^ p
      rw [hcomp, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact hu_lp n
    have hvRev_int : ∀ n, IntegrableOn (vRev n) (Icc 0 T) volume := fun n ↦ by
      have h1 : MemLp (v n) (ENNReal.ofReal 1) μ := by
        simpa only [ENNReal.ofReal_one] using memLp_one_iff_integrable.mpr (hv_int n)
      have hm := memLp_comp_sub h1
      rw [ENNReal.ofReal_one] at hm
      exact (memLp_one_iff_integrable.mp hm).neg
    have hvRev_l1 : ∀ n, ∫ r in Icc (0 : ℝ) T, ‖vRev n r‖ ≤ M₁ := fun n ↦ by
      simp_rw [vRev, norm_neg]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun r ↦ ‖v n r‖) T (a := 0) (b := T)
      rw [sub_zero, sub_self] at hcomp
      rw [hcomp, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact hv_l1 n
    have hftcRev : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        j (i (uRev n t)) - j (i (uRev n s)) = ∫ r in s..t, vRev n r := fun n s hs t ht ↦ by
      have := hftc n (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      dsimp only [uRev, vRev]
      rw [this, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (v n) T (a := s) (b := t)]
      rw [← intervalIntegral.integral_symm]
    obtain ⟨FR, hFR⟩ := totallyBounded_steklovFwd_lp hi hj hT hp hM₀ hM₁ hh hhT
      huRev_mem huRev_lp hvRev_int hvRev_l1 hftcRev (η / 6) (by positivity)
    -- Combine pairs `(yL, yR) ∈ FL ×ˢ FR` into piecewise functions in `Lp X p μ`.
    classical
    have hmp_rev : MeasurePreserving (fun t : ℝ ↦ T - t) μR
      (volume.restrict (Ico (0 : ℝ) (T / 2))) := by
      have hvol := measurePreserving_sub_left' T
      refine ⟨measurable_const_sub T, ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_const_sub T) hs,
        Measure.restrict_apply ((measurable_const_sub T) hs),
        Measure.restrict_apply hs]
      have hset : (fun t : ℝ ↦ T - t) ⁻¹' s ∩ Ioc (T / 2) T =
          (fun t : ℝ ↦ T - t) ⁻¹' (Ico (0 : ℝ) (T / 2) ∩ s) := by
        ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico]
        exact ⟨fun ⟨hs', h1', h2'⟩ ↦ ⟨⟨by linarith, by linarith⟩, hs'⟩,
               fun ⟨⟨h1', h2'⟩, hs'⟩ ↦ ⟨hs', by linarith, by linarith⟩⟩
      rw [hset, hvol.measure_preimage_emb (measurableEmbedding_subLeft T), inter_comm]
    have hμ_sum : μ = μL + μR := by
      dsimp only [μ, μL, μR]
      rw [← Measure.restrict_union (by
        rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, ht2.1] :
        Disjoint (Icc 0 (T / 2)) (Ioc (T / 2) T)) measurableSet_Ioc]
      congr 1; ext t; simp only [mem_Icc, mem_Ioc, mem_union]
      constructor
      · intro ⟨h1', h2'⟩
        by_cases hle : t ≤ T / 2
        · exact Or.inl ⟨h1', hle⟩
        · exact Or.inr ⟨lt_of_not_ge hle, h2'⟩
      · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;> constructor <;> linarith
    have hμR_le : volume.restrict (Ico (0 : ℝ) (T / 2)) ≤ μL :=
      Measure.restrict_mono Ico_subset_Icc_self le_rfl
    have hmem_add : ∀ {F : ℝ → X},
        MemLp F (ENNReal.ofReal p) μL → MemLp F (ENNReal.ofReal p) μR →
        MemLp F (ENNReal.ofReal p) μ := fun {F} hL hR ↦ by
      rw [hμ_sum]
      have hmeas : AEStronglyMeasurable F (μL + μR) :=
        hL.aestronglyMeasurable.add_measure hR.aestronglyMeasurable
      have hE_add : eLpNorm F (ENNReal.ofReal p) (μL + μR) =
          (∫⁻ t, ‖F t‖ₑ ^ p ∂μL + ∫⁻ t, ‖F t‖ₑ ^ p ∂μR) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp_pos.le, lintegral_add_measure]
      rw [memLp_iff, hE_add, one_div]
      have hfinL : ∫⁻ t, ‖F t‖ₑ ^ p ∂μL < ∞ := by
        have hltL := hL.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hL.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
            one_div] at hltL
        exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp_pos)).mp hltL
      have hfinR : ∫⁻ t, ‖F t‖ₑ ^ p ∂μR < ∞ := by
        have hltR := hR.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hR.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
            one_div] at hltR
        exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp_pos)).mp hltR
      exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp_pos.le)
        (ENNReal.add_lt_top.mpr ⟨hfinL, hfinR⟩).ne
    let glue : Lp X (ENNReal.ofReal p) μL × Lp X (ENNReal.ofReal p) μL →
        Lp X (ENNReal.ofReal p) μ := fun q ↦
      let fn : ℝ → X := fun t ↦ if t ≤ T / 2 then q.1 t else q.2 (T - t)
      have hmL : MemLp fn (ENNReal.ofReal p) μL :=
        (Lp.memLp q.1).ae_eq (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp [fn, ht.2])
      have hmR : MemLp fn (ENNReal.ofReal p) μR :=
        (((Lp.memLp q.2).mono_measure hμR_le).comp_measurePreserving hmp_rev).ae_eq (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hnot : ¬ t ≤ T / 2 := not_le_of_gt ht.1
          simp [fn, hnot])
      (hmem_add hmL hmR).toLp fn
    refine ⟨((FL ×ˢ FR).image glue : Finset _), ((FL ×ˢ FR).image glue).finite_toSet, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨yL, hyL, hdL⟩ := hFL n
    obtain ⟨yR, hyR, hdR⟩ := hFR n
    refine mem_iUnion₂.mpr ⟨glue (yL, yR),
      Finset.mem_image.mpr ⟨(yL, yR), Finset.mem_product.mpr ⟨hyL, hyR⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, Lp.norm_def]
    let gFn : ℝ → X := fun t ↦
      if t ≤ T / 2 then i (steklovFwd (u n) h t) else i (steklovFwd (uRev n) h (T - t))
    let diff1 : ℝ → X := fun t ↦ i (u n t) - gFn t
    let diff2 : ℝ → X := fun t ↦ gFn t - (if t ≤ T / 2 then yL t else yR (T - t))
    have hqmp_fwd : Measure.QuasiMeasurePreserving (fun q : ℝ × ℝ ↦ q.1 + q.2)
        (μL.prod (volume.restrict (Ioc 0 h))) μ := by
      refine ⟨measurable_add, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
      rw [Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_add hs))).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h0 : volume (Icc 0 T ∩ s) = 0 := by rwa [Measure.restrict_apply hs, inter_comm] at hs0
      have hpres := (measurePreserving_add_left (volume : Measure ℝ) t).measure_preimage_emb
        (measurableEmbedding_addLeft t) (Icc 0 T ∩ s)
      have hsub' : (fun r ↦ t + r) ⁻¹' s ∩ Ioc 0 h ⊆ (fun r ↦ t + r) ⁻¹' (Icc 0 T ∩ s) :=
        fun r ⟨hr1, hr2⟩ ↦ ⟨⟨by linarith [ht.1, hr2.1], by linarith [ht.2, hr2.2, hhT]⟩, hr1⟩
      rw [Measure.restrict_apply ((measurable_add hs).preimage measurable_prodMk_left)]
      exact measure_mono_null hsub' (by rwa [hpres])
    have hm_SL : AEStronglyMeasurable (fun t ↦ i (steklovFwd (u n) h t)) μL := by
      have hm :=
        ((hu_mem n).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_fwd).integral_prod_right'
      have hmS : AEStronglyMeasurable (fun t ↦ steklovFwd (u n) h t) μL :=
        (hm.const_smul h⁻¹).congr (Eventually.of_forall fun t ↦ by
          simp [steklovFwd, intervalIntegral.integral_of_le hh.le])
      exact i.continuous.comp_aestronglyMeasurable hmS
    have hm_SR : AEStronglyMeasurable (fun t ↦ i (steklovFwd (uRev n) h (T - t))) μR := by
      have hm :=
        ((huRev_mem n).aestronglyMeasurable.comp_quasiMeasurePreserving
          hqmp_fwd).integral_prod_right'
      have hmS : AEStronglyMeasurable (fun s ↦ i (steklovFwd (uRev n) h s)) μL :=
        i.continuous.comp_aestronglyMeasurable ((hm.const_smul h⁻¹).congr
          (Eventually.of_forall fun t ↦ by
            simp [steklovFwd, intervalIntegral.integral_of_le hh.le]))
      exact (hmS.mono_measure hμR_le).comp_quasiMeasurePreserving hmp_rev.quasiMeasurePreserving
    have hdiff_eq_ae : ((f n - glue (yL, yR) : Lp X (ENNReal.ofReal p) μ) : ℝ → X) =ᵐ[μ]
        fun t ↦ diff1 t + diff2 t := by
      have hglue_ae : (glue (yL, yR) : ℝ → X) =ᵐ[μ]
          fun t ↦ if t ≤ T / 2 then yL t else yR (T - t) := MemLp.coeFn_toLp _
      have hf_ae : (f n : ℝ → X) =ᵐ[μ] fun t ↦ i (u n t) :=
        MemLp.coeFn_toLp (memLp_comp_clm i (hu_mem n))
      filter_upwards [Lp.coeFn_sub (f n) (glue (yL, yR)), hf_ae, hglue_ae] with t hsub hf' hg'
      exact hsub.trans (by rw [Pi.sub_apply, hf', hg']; dsimp only [diff1, diff2]; abel)
    have hmem_SL : MemLp (fun t ↦ i (steklovFwd (u n) h t)) (ENNReal.ofReal p) μL :=
      MemLp.of_bound hm_SL (‖i‖ * (h ^ (-(1 / p)) * M₀)) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (i.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_steklovFwd_le hp hM₀ hh hhT ht (hu_mem n) (hu_lp n)) (norm_nonneg i)))
    have hmem_SR : MemLp (fun t ↦ i (steklovFwd (uRev n) h (T - t))) (ENNReal.ofReal p) μR := by
      have hm_rev : MemLp (fun s ↦ i (steklovFwd (uRev n) h s)) (ENNReal.ofReal p) μL :=
        MemLp.of_bound (by
          have hm :=
            ((huRev_mem n).aestronglyMeasurable.comp_quasiMeasurePreserving
              hqmp_fwd).integral_prod_right'
          exact i.continuous.comp_aestronglyMeasurable ((hm.const_smul h⁻¹).congr
            (Eventually.of_forall fun t ↦ by
              simp [steklovFwd, intervalIntegral.integral_of_le hh.le])))
          (‖i‖ * (h ^ (-(1 / p)) * M₀)) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact (i.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (norm_steklovFwd_le hp hM₀ hh hhT ht (huRev_mem n) (huRev_lp n)) (norm_nonneg i)))
      exact (hm_rev.mono_measure hμR_le).comp_measurePreserving hmp_rev
    have h1_L : ∫ t in Icc (0 : ℝ) (T / 2), ‖diff1 t‖ ^ p < α := by
      have hap := steklovFwd_approx_lp hT hp hM₀ hM₁ hh hhT hε hC hEhr
        (hu_mem n) (hu_lp n) (hv_int n) (hv_l1 n) (hftc n)
      have heq : ∫ t in Icc (0 : ℝ) (T / 2), ‖diff1 t‖ ^ p =
          ∫ t in Icc (0 : ℝ) (T / 2), ‖i (u n t) - i (steklovFwd (u n) h t)‖ ^ p :=
        setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by simp [diff1, gFn, ht.2]
      rw [heq]; exact hap.trans_lt happrox_val
    have h1_R : ∫ t in Ioc (T / 2) T, ‖diff1 t‖ ^ p < α := by
      have hap := steklovFwd_approx_lp hT hp hM₀ hM₁ hh hhT hε hC hEhr
        (huRev_mem n) (huRev_lp n) (hvRev_int n) (hvRev_l1 n) (hftcRev n)
      have heq : ∫ t in Ioc (T / 2) T, ‖diff1 t‖ ^ p =
          ∫ s in Ico (0 : ℝ) (T / 2), ‖i (uRev n s) - i (steklovFwd (uRev n) h s)‖ ^ p := by
        have hcomp := hmp_rev.integral_comp (measurableEmbedding_subLeft T)
          (fun s ↦ ‖i (uRev n s) - i (steklovFwd (uRev n) h s)‖ ^ p)
        rw [← hcomp]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have hnot : ¬ t ≤ T / 2 := not_le_of_gt ht.1
        simp [diff1, gFn, hnot, uRev]
      rw [heq, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact hap.trans_lt happrox_val
    have hm_d1L : AEStronglyMeasurable diff1 μL :=
      (((memLp_comp_clm i (hu_mem n)).mono_measure (Measure.restrict_mono
        (Icc_subset_Icc le_rfl (by
          linarith : T / 2 ≤ T)) le_rfl)).aestronglyMeasurable.sub hm_SL).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; simp [diff1, gFn, ht.2])
    have hm_d1R : AEStronglyMeasurable diff1 μR :=
      (((memLp_comp_clm i (hu_mem n)).mono_measure (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith : (0 : ℝ) ≤ T / 2) le_rfl))
        le_rfl)).aestronglyMeasurable.sub hm_SR).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            simp [diff1, gFn, not_le_of_gt ht.1])
    have hm_d1 : AEStronglyMeasurable diff1 μ := hμ_sum ▸ hm_d1L.add_measure hm_d1R
    have hm_d2L : AEStronglyMeasurable diff2 μL :=
      (hm_SL.sub (Lp.aestronglyMeasurable yL)).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; simp [diff2, gFn, ht.2])
    have hm_d2R : AEStronglyMeasurable diff2 μR :=
      (hm_SR.sub (((Lp.aestronglyMeasurable yR).mono_measure hμR_le).comp_quasiMeasurePreserving
        hmp_rev.quasiMeasurePreserving)).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            simp [diff2, gFn, not_le_of_gt ht.1])
    have hm_d2 : AEStronglyMeasurable diff2 μ := hμ_sum ▸ hm_d2L.add_measure hm_d2R
    have htot1 : eLpNorm diff1 (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (η / 3) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hm_d1, ENNReal.toReal_ofReal hp_pos.le, hμ_sum, lintegral_add_measure]
      have hmem_d1L : MemLp diff1 (ENNReal.ofReal p) μL :=
        (((memLp_comp_clm i (hu_mem n)).mono_measure (Measure.restrict_mono
          (Icc_subset_Icc le_rfl (by linarith : T / 2 ≤ T)) le_rfl)).sub hmem_SL).ae_eq (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp [diff1, gFn, ht.2])
      have hmem_d1R : MemLp diff1 (ENNReal.ofReal p) μR :=
        (((memLp_comp_clm i (hu_mem n)).mono_measure (Measure.restrict_mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith : (0 : ℝ) ≤ T / 2) le_rfl))
          le_rfl)).sub hmem_SR).ae_eq (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp [diff1, gFn, not_le_of_gt ht.1])
      have hL_le : ∫⁻ t, ‖diff1 t‖ₑ ^ p ∂μL ≤ ENNReal.ofReal α := by
        have hint : Integrable (fun t ↦ ‖diff1 t‖ ^ p) μL := by
          have h1 :=
            hmem_d1L.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
          rwa [ENNReal.toReal_ofReal hp_pos.le] at h1
        have heq : ∫⁻ t, ‖diff1 t‖ₑ ^ p ∂μL = ENNReal.ofReal (∫ t, ‖diff1 t‖ ^ p ∂μL) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
          congr 1; ext t
          rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        rw [heq]; exact ENNReal.ofReal_le_ofReal h1_L.le
      have hR_le : ∫⁻ t, ‖diff1 t‖ₑ ^ p ∂μR ≤ ENNReal.ofReal α := by
        have hint : Integrable (fun t ↦ ‖diff1 t‖ ^ p) μR := by
          have h1 :=
            hmem_d1R.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
          rwa [ENNReal.toReal_ofReal hp_pos.le] at h1
        have heq : ∫⁻ t, ‖diff1 t‖ₑ ^ p ∂μR = ENNReal.ofReal (∫ t, ‖diff1 t‖ ^ p ∂μR) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
          congr 1; ext t
          rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        rw [heq]; exact ENNReal.ofReal_le_ofReal h1_R.le
      calc (∫⁻ t, ‖diff1 t‖ₑ ^ p ∂μL + ∫⁻ t, ‖diff1 t‖ₑ ^ p ∂μR) ^ (1 / p)
          ≤ (ENNReal.ofReal α + ENNReal.ofReal α) ^ (1 / p) := by gcongr
        _ = ENNReal.ofReal ((2 * α) ^ (1 / p)) := by
            rw [← ENNReal.ofReal_add hα.le hα.le, two_mul,
              ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        _ = ENNReal.ofReal (η / 3) := by
            congr 1; dsimp only [α]
            rw [show 2 * ((η / 3) ^ p / 2) = (η / 3) ^ p by ring,
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have htot2 : eLpNorm diff2 (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (η / 3) := by
      have hm_SRev : AEStronglyMeasurable (fun s ↦ i (steklovFwd (uRev n) h s) - yR s)
          (volume.restrict (Ico (0 : ℝ) (T / 2))) := by
        have hm :=
          ((huRev_mem n).aestronglyMeasurable.comp_quasiMeasurePreserving
            hqmp_fwd).integral_prod_right'
        have hmS : AEStronglyMeasurable (fun s ↦ i (steklovFwd (uRev n) h s)) μL :=
          i.continuous.comp_aestronglyMeasurable ((hm.const_smul h⁻¹).congr
            (Eventually.of_forall fun t ↦ by
              simp [steklovFwd, intervalIntegral.integral_of_le hh.le]))
        exact (hmS.sub (Lp.aestronglyMeasurable yR)).mono_measure hμR_le
      have hdL' : eLpNorm diff2 (ENNReal.ofReal p) μL < ENNReal.ofReal (η / 6) := by
        have heq : eLpNorm diff2 (ENNReal.ofReal p) μL =
            eLpNorm (fun t ↦ i (steklovFwd (u n) h t) - yL t) (ENNReal.ofReal p) μL :=
          eLpNorm_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                               simp [diff2, gFn, ht.2])
        rwa [heq]
      have hdR' : eLpNorm diff2 (ENNReal.ofReal p) μR < ENNReal.ofReal (η / 6) := by
        have heq : eLpNorm diff2 (ENNReal.ofReal p) μR =
            eLpNorm (fun s ↦ i (steklovFwd (uRev n) h s) - yR s) (ENNReal.ofReal p)
              (volume.restrict (Ico (0 : ℝ) (T / 2))) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
                ENNReal.ofReal_ne_top hm_d2R,
              eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
                ENNReal.ofReal_ne_top hm_SRev,
              ENNReal.toReal_ofReal hp_pos.le]
          congr 1
          have hcomp := hmp_rev.lintegral_comp_emb (measurableEmbedding_subLeft T)
            (fun s ↦ ‖i (steklovFwd (uRev n) h s) - yR s‖ₑ ^ p)
          rw [← hcomp]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          have hnot : ¬ t ≤ T / 2 := not_le_of_gt ht.1
          simp [diff2, gFn, hnot]
        rw [heq]
        exact (eLpNorm_mono_measure _ hμR_le).trans_lt hdR
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hm_d2, ENNReal.toReal_ofReal hp_pos.le, hμ_sum, lintegral_add_measure]
      have hsubL : (∫⁻ t, ‖diff2 t‖ₑ ^ p ∂μL) ≤ ENNReal.ofReal ((η / 6) ^ p) := by
        have h1' := ENNReal.rpow_le_rpow hdL'.le hp_pos.le
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hm_d2L, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at h1'
        exact h1'
      have hsubR : (∫⁻ t, ‖diff2 t‖ₑ ^ p ∂μR) ≤ ENNReal.ofReal ((η / 6) ^ p) := by
        have h1' := ENNReal.rpow_le_rpow hdR'.le hp_pos.le
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hm_d2R, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at h1'
        exact h1'
      calc (∫⁻ t, ‖diff2 t‖ₑ ^ p ∂μL + ∫⁻ t, ‖diff2 t‖ₑ ^ p ∂μR) ^ (1 / p)
          ≤ (ENNReal.ofReal ((η / 6) ^ p) + ENNReal.ofReal ((η / 6) ^ p)) ^ (1 / p) := by gcongr
        _ ≤ (ENNReal.ofReal ((η / 3) ^ p)) ^ (1 / p) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
            have h2p : (2 : ℝ) ≤ 2 ^ p := by
              have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
              simpa only [Real.rpow_one] using hle
            calc (η / 6) ^ p + (η / 6) ^ p = 2 * (η / 6) ^ p := by ring
              _ ≤ 2 ^ p * (η / 6) ^ p := by gcongr
              _ = (2 * (η / 6)) ^ p := (Real.mul_rpow (by norm_num) (by positivity)).symm
              _ = (η / 3) ^ p := by ring_nf
        _ = ENNReal.ofReal (η / 3) := by
            have hrew : ENNReal.ofReal ((η / 3) ^ p) = (ENNReal.ofReal (η / 3)) ^ p :=
              (ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ η / 3) hp_pos.le).symm
            rw [hrew, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    have hsum_lt : (eLpNorm ((f n - glue (yL, yR) : Lp X (ENNReal.ofReal p) μ) : ℝ → X)
        (ENNReal.ofReal p) μ) ≤ ENNReal.ofReal (2 * η / 3) := by
      rw [eLpNorm_congr_ae hdiff_eq_ae]
      calc eLpNorm (fun t ↦ diff1 t + diff2 t) (ENNReal.ofReal p) μ
          ≤ eLpNorm diff1 (ENNReal.ofReal p) μ + eLpNorm diff2 (ENNReal.ofReal p) μ :=
            eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)
        _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := add_le_add htot1 htot2
        _ = ENNReal.ofReal (2 * η / 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_lt).trans_lt (by
      rw [ENNReal.toReal_ofReal (by positivity)]; linarith)
  have hcomp : IsCompact (closure (range f)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨w, -, φ, hφ, hw⟩ := hcomp.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨φ, w, hφ, ?_⟩
  have hnorm : Tendsto (fun n ↦ ‖f (φ n) - w‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hw
  have hlim := ENNReal.tendsto_ofReal hnorm
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (f (φ n) - w)).eLpNorm_ne_top]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (f (φ n)) w, MemLp.coeFn_toLp (memLp_comp_clm i (hu_mem (φ n)))]
    with t hsub hf'
  exact hsub.trans (by rw [Pi.sub_apply, hf'])

end LpCompactness

end OptimizationDynamics

