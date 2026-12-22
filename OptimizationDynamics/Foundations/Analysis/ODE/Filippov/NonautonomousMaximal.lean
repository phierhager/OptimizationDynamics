/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.MeasurableNonautonomous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
public import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.Basic
import Mathlib.Algebra.Order.Ring.Star
import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.Compact
import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.Existence
import OptimizationDynamics.Meta.Provenance

/-!
# Reflexive, nonautonomous, and maximal open-domain Filippov solutions (`3.06`)

Extends `ODE.filippovSet` beyond autonomous finite-dimensional globally linearly growing fields
(`[filippov1988]`):
1. Reflexive Banach nonemptiness and weak compactness (`nonempty_filippovSet_of_reflexive`,
   `isCompact_toWeakSpace_filippovSet_of_reflexive`).
2. Nonautonomous essential convexification `ODE.nonautonomousFilippovSet μ f t x :=
   filippovSet μ (f t) x`: null-in-space modification invariance, Tonelli measurability of the
   support function (`measurable_supportFun_nonautonomousFilippovSet`), and Effros measurability
   via countable dense dual separation (`isEffrosMeasurable_nonautonomousFilippovSet`).
3. Global nonautonomous Filippov existence (`exists_nonautonomous_filippov_solution`) for jointly
   measurable `f : ℝ → E → E` with `L¹_loc` linear growth.
4. Open-domain local existence and Zorn maximal forward continuation with compact-set escape
   (`IsLocalFilippovSol`, `filippov_maximal_forward_extension`).
5. Infinite-dimensional separable Hilbert Filippov existence (`exists_hilbert_filippov_solution`).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ODE

section ReflexiveFilippov

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsReflexive ℝ E]

/-- **Nonempty Filippov values in arbitrary real reflexive Banach spaces** ([filippov1988]).
Uses the finite intersection property of weakly compact closed convex sets in `WeakSpace ℝ E`. -/
@[main_result, cite filippov1988
  "Chapter 2, Section 7, Essential convexification in reflexive spaces"]
theorem nonempty_filippovSet_of_reflexive {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → E} {x : X} {r : ℝ} (hr : 0 < r) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂μ, y ∈ ball x r → ‖f y‖ ≤ M) : (filippovSet μ f x).Nonempty := by
  classical
  let N₀ := {y : X | ¬ (y ∈ ball x r → ‖f y‖ ≤ M)}
  have hN₀ : μ N₀ = 0 := hbound
  let I := {δ : ℝ // 0 < δ ∧ δ ≤ r} × {N : Set X // μ N = 0}
  let A : I → Set E := fun i ↦ closedBall 0 M ∩
    closure (convexHull ℝ (f '' (ball x (i.1 : ℝ) \ (i.2 : Set X))))
  let W : I → Set (WeakSpace ℝ E) := fun i ↦ toWeakSpace ℝ E '' A i
  have : Nonempty I := ⟨⟨⟨r, hr, le_rfl⟩, ⟨∅, measure_empty⟩⟩⟩
  have hclosed (i : I) : IsClosed (A i) := isClosed_closedBall.inter isClosed_closure
  have hconv (i : I) : Convex ℝ (A i) :=
    (convex_closedBall 0 M).inter (convex_convexHull ℝ _).closure
  have hbdd (i : I) : IsBounded (A i) := isBounded_closedBall.subset inter_subset_left
  have hW_closed (i : I) : IsClosed (W i) := (hconv i).isClosed_toWeakSpace_image (hclosed i)
  have hW_compact (i : I) : IsCompact (W i) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image (hbdd i) (hclosed i) (hconv i)
  have hW_nonempty (i : I) : (W i).Nonempty := by
    have hN : μ ((i.2 : Set X) ∪ N₀) = 0 := measure_union_null i.2.2 hN₀
    have hne : (ball x (i.1 : ℝ) \ ((i.2 : Set X) ∪ N₀)).Nonempty :=
      nonempty_iff_ne_empty.mpr fun hemp ↦
        isOpen_ball.measure_ne_zero μ ⟨x, mem_ball_self i.1.2.1⟩
          (measure_mono_null (sdiff_eq_empty.mp hemp) hN)
    obtain ⟨y, hy, hyN⟩ := hne
    have hyN₀ : y ∉ N₀ := fun hh ↦ hyN (Or.inr hh)
    have hybound : ‖f y‖ ≤ M := (not_not.mp hyN₀) (ball_subset_ball i.1.2.2 hy)
    refine ⟨toWeakSpace ℝ E (f y), f y, ⟨?_, subset_closure (subset_convexHull ℝ _ ?_)⟩, rfl⟩
    · simpa only [mem_closedBall, dist_zero_right] using hybound
    · exact ⟨y, ⟨hy, fun hh ↦ hyN (Or.inl hh)⟩, rfl⟩
  have hmono {i j : I} (hδ : (j.1 : ℝ) ≤ i.1) (hN : (i.2 : Set X) ⊆ j.2) :
      W j ⊆ W i := by
    rintro _ ⟨v, ⟨hv, hw⟩, rfl⟩
    refine ⟨v, ⟨hv, closure_mono (convexHull_mono (image_mono ?_)) hw⟩, rfl⟩
    rintro y ⟨hy, hyN⟩
    exact ⟨ball_subset_ball hδ hy, fun hmem ↦ hyN (hN hmem)⟩
  have hdirected : Directed (· ⊇ ·) W := by
    intro i j
    let k : I := ⟨⟨min (i.1 : ℝ) j.1,
      lt_min i.1.2.1 j.1.2.1, (min_le_left _ _).trans i.1.2.2⟩,
      ⟨(i.2 : Set X) ∪ j.2, measure_union_null i.2.2 j.2.2⟩⟩
    exact ⟨k, hmono (min_le_left _ _) subset_union_left,
      hmono (min_le_right _ _) subset_union_right⟩
  obtain ⟨wv, hwv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    W hdirected hW_nonempty hW_compact hW_closed
  let v : E := (toWeakSpace ℝ E).symm wv
  refine ⟨v, mem_filippovSet_iff.mpr ?_⟩
  intro δ hδ N hN
  let i : I := ⟨⟨min δ r, lt_min hδ hr, min_le_right _ _⟩, ⟨N, hN⟩⟩
  obtain ⟨u, hu, huv⟩ := mem_iInter.mp hwv i
  have hvu : u = v := by
    have := congrArg (toWeakSpace ℝ E).symm huv
    simpa [v] using this
  subst hvu
  exact closure_mono (convexHull_mono (image_mono
    (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left δ r))))) hu.2

/-- Local a.e. boundedness implies weak compactness of `filippovSet` in any real reflexive Banach
space. -/
theorem isCompact_toWeakSpace_filippovSet_of_reflexive {μ : Measure X}
    {f : X → E} {x : X} {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hbound : ∀ᵐ y ∂μ, y ∈ ball x r → ‖f y‖ ≤ M) :
    IsCompact (toWeakSpace ℝ E '' filippovSet μ f x) :=
  NormedSpace.IsReflexive.isCompact_toWeakSpace_image
    (isBounded_closedBall.subset (filippovSet_subset_closedBall_of_ae_local_bound hr hbound))
    (isClosed_filippovSet μ f x) (convex_filippovSet μ f x)

omit [NormedSpace.IsReflexive ℝ E] in
/-- Upper-semicontinuity of the support function of `filippovSet` from a local a.e. bound. -/
lemma supportFun_filippovSet_le_of_ae_ball {μ : Measure X} {f : X → E} {x : X}
    {δ : ℝ} (hδ : 0 < δ) {p : StrongDual ℝ E} {α : ℝ}
    (h_ae : ∀ᵐ y ∂μ, y ∈ ball x δ → p (f y) ≤ α) :
    ∀ v ∈ filippovSet μ f x, p v ≤ α := by
  let C : Set E := {v | p v ≤ α}
  have hC_closed : IsClosed C := isClosed_Iic.preimage p.continuous
  have hC_conv : Convex ℝ C := fun u hu v hv a b ha hb hab ↦ by
    change p (a • u + b • v) ≤ α
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * p u + b * p v ≤ a * α + b * α :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = (a + b) * α := by ring
      _ = α := by rw [hab, one_mul]
  let N := {y : X | ¬ (y ∈ ball x δ → p (f y) ≤ α)}
  exact filippovSet_subset_of_isClosed_convex hC_closed hC_conv hδ h_ae
    fun y hy ↦ (not_not.mp hy.2) hy.1

/-- Conversely, in a reflexive Banach space, if `f` is locally a.e. bounded near `x` and `p v ≤ α`
for every `v ∈ filippovSet μ f x`, then for every `ε > 0` there is `δ > 0` such that
`p (f y) ≤ α + ε` for `μ`-a.e. `y ∈ ball x δ`. -/
lemma exists_ball_ae_dual_le_of_supportFun_filippovSet_le {μ : Measure X}
    {f : X → E} {x : X} {r : ℝ} (_hr : 0 < r) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂μ, y ∈ ball x r → ‖f y‖ ≤ M)
    {p : StrongDual ℝ E} {α ε : ℝ} (hε : 0 < ε)
    (hsup : ∀ v ∈ filippovSet μ f x, p v ≤ α) :
    ∃ n : ℕ, ∀ᵐ y ∂μ, y ∈ ball x (min r (1 / (n + 1 : ℝ))) → p (f y) ≤ α + ε := by
  classical
  by_contra hnot
  have hH_closed : IsClosed {v : E | α + ε ≤ p v} := isClosed_Ici.preimage p.continuous
  let N₀ := {y : X | ¬ (y ∈ ball x r → ‖f y‖ ≤ M)}
  have hN₀ : μ N₀ = 0 := hbound
  let H : Set E := {v | α + ε ≤ p v}
  have hH_conv : Convex ℝ H := fun u hu v hv a b ha hb hab ↦ by
    change α + ε ≤ p (a • u + b • v)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc α + ε = (a + b) * (α + ε) := by rw [hab, one_mul]
      _ = a * (α + ε) + b * (α + ε) := by ring
      _ ≤ a * p u + b * p v :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  let I := {n : ℕ // True} × {N : Set X // μ N = 0}
  let rad : I → ℝ := fun i ↦ min r (1 / ((i.1.1 : ℝ) + 1))
  let A : I → Set E := fun i ↦
    closedBall 0 M ∩ H ∩ closure (convexHull ℝ (f '' (ball x (rad i) \ (i.2 : Set X)) ∩ H))
  let W : I → Set (WeakSpace ℝ E) := fun i ↦ toWeakSpace ℝ E '' A i
  have : Nonempty I := ⟨⟨⟨0, trivial⟩, ⟨∅, measure_empty⟩⟩⟩
  have hclosed (i : I) : IsClosed (A i) :=
    (isClosed_closedBall.inter hH_closed).inter isClosed_closure
  have hconv (i : I) : Convex ℝ (A i) :=
    ((convex_closedBall 0 M).inter hH_conv).inter (convex_convexHull ℝ _).closure
  have hbdd (i : I) : IsBounded (A i) :=
    isBounded_closedBall.subset (inter_subset_left.trans inter_subset_left)
  have hW_closed (i : I) : IsClosed (W i) := (hconv i).isClosed_toWeakSpace_image (hclosed i)
  have hW_compact (i : I) : IsCompact (W i) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image (hbdd i) (hclosed i) (hconv i)
  have hW_nonempty (i : I) : (W i).Nonempty := by
    let S := {y : X | y ∈ ball x (rad i) ∧ α + ε < p (f y)}
    have hS_pos : μ S ≠ 0 := fun h0 ↦ by
      have h_ae : ∀ᵐ y ∂μ, y ∈ ball x (rad i) → p (f y) ≤ α + ε := by
        rw [ae_iff]
        have : {y : X | ¬ (y ∈ ball x (rad i) → p (f y) ≤ α + ε)} = S := by
          ext y; simp [S, not_le]
        exact this ▸ h0
      exact hnot ⟨i.1.1, h_ae⟩
    have hN_zero : μ ((i.2 : Set X) ∪ N₀) = 0 := measure_union_null i.2.2 hN₀
    have hSN : (S \ ((i.2 : Set X) ∪ N₀)).Nonempty :=
      nonempty_iff_ne_empty.mpr fun hemp ↦ hS_pos
        (measure_mono_null (sdiff_eq_empty.mp hemp) hN_zero)
    obtain ⟨y, ⟨hy_ball, hy_gt⟩, hyN⟩ := hSN
    have hyN₀ : y ∉ N₀ := fun hh ↦ hyN (Or.inr hh)
    have hy_bd : ‖f y‖ ≤ M :=
      (not_not.mp hyN₀) (ball_subset_ball (min_le_left _ _) hy_ball)
    refine ⟨toWeakSpace ℝ E (f y), f y,
      ⟨⟨by simpa [mem_closedBall, dist_zero_right] using hy_bd, hy_gt.le⟩,
        subset_closure (subset_convexHull ℝ _ ⟨⟨y, ⟨hy_ball, fun hh ↦ hyN (Or.inl hh)⟩, rfl⟩,
          hy_gt.le⟩)⟩, rfl⟩
  have hmono {i j : I} (hn : i.1.1 ≤ j.1.1) (hN : (i.2 : Set X) ⊆ j.2) :
      W j ⊆ W i := by
    have hrad : rad j ≤ rad i := min_le_min_left r (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1))
    rintro _ ⟨v, ⟨hv, hw⟩, rfl⟩
    refine ⟨v, ⟨hv, closure_mono (convexHull_mono (inter_subset_inter_left _ (image_mono ?_))) hw⟩,
      rfl⟩
    rintro y ⟨hy, hyN⟩
    exact ⟨ball_subset_ball hrad hy, fun hh ↦ hyN (hN hh)⟩
  have hdirected : Directed (· ⊇ ·) W := by
    intro i j
    let k : I := ⟨⟨max i.1.1 j.1.1, trivial⟩,
      ⟨(i.2 : Set X) ∪ j.2, measure_union_null i.2.2 j.2.2⟩⟩
    exact ⟨k, hmono (le_max_left _ _) subset_union_left,
      hmono (le_max_right _ _) subset_union_right⟩
  obtain ⟨wv, hwv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    W hdirected hW_nonempty hW_compact hW_closed
  let v : E := (toWeakSpace ℝ E).symm wv
  have hv_mem : v ∈ filippovSet μ f x := mem_filippovSet_iff.mpr fun δ hδ N hN ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    let i : I := ⟨⟨n, trivial⟩, ⟨N, hN⟩⟩
    obtain ⟨u, hu, huv⟩ := mem_iInter.mp hwv i
    have hvu : u = v := by
      have := congrArg (toWeakSpace ℝ E).symm huv; simpa [v] using this
    subst hvu
    refine closure_mono (convexHull_mono (inter_subset_left.trans (image_mono ?_))) hu.2
    exact sdiff_subset_sdiff_left (ball_subset_ball ((min_le_right _ _).trans hn.le))
  have hv_H : α + ε ≤ p v := by
    let i0 : I := ⟨⟨0, trivial⟩, ⟨∅, measure_empty⟩⟩
    obtain ⟨u, hu, huv⟩ := mem_iInter.mp hwv i0
    have hvu : u = v := by
      have := congrArg (toWeakSpace ℝ E).symm huv; simpa [v] using this
    subst hvu
    exact hu.1.2
  linarith [hsup v hv_mem]

end ReflexiveFilippov

section NonautonomousFilippov

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonautonomous essential convexification `F(t, x) := filippovSet μ (f t) x` ([filippov1988]). -/
@[cite filippov1988
  "Chapter 2, Section 7, Nonautonomous essential convexification"]
def nonautonomousFilippovSet (μ : Measure X) (f : ℝ → X → E) (t : ℝ) (x : X) : Set E :=
  filippovSet μ (f t) x

/-- Null-in-space modifications at almost every time leave `nonautonomousFilippovSet` unchanged
everywhere in state. -/
theorem nonautonomousFilippovSet_congr_ae {μ : Measure X} {f g : ℝ → X → E}
    (h : ∀ᵐ t : ℝ, f t =ᵐ[μ] g t) :
    ∀ᵐ t : ℝ, ∀ x : X, nonautonomousFilippovSet μ f t x = nonautonomousFilippovSet μ g t x := by
  filter_upwards [h] with t ht x
  exact filippovSet_congr_ae ht x

/-- **Measurability of the support function of `nonautonomousFilippovSet` via Tonelli's theorem**
([filippov1988]). -/
@[main_result, cite filippov1988
  "Chapter 2, Section 7, Measurability of the Filippov support function"]
theorem measurable_supportFun_nonautonomousFilippovSet
    [NormedSpace.IsReflexive ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure] [BorelSpace X]
    {f : ℝ → X → E} (hf_meas : Measurable (Function.uncurry f))
    {x : X} {r : ℝ} (hr : 0 < r) {M : ℝ → ℝ} (hM_nn : ∀ t, 0 ≤ M t)
    (hbound : ∀ t, ∀ᵐ y ∂μ, y ∈ ball x r → ‖f t y‖ ≤ M t)
    (p : StrongDual ℝ E) :
    Measurable (fun t ↦ supportFun (nonautonomousFilippovSet μ f t x) p) := by
  refine measurable_of_Iic fun α ↦ ?_
  have h_char : ∀ t : ℝ,
      supportFun (nonautonomousFilippovSet μ f t x) p ≤ α ↔
      ∀ k : ℕ, ∃ n : ℕ,
        μ {y : X | y ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧
          α + 1 / ((k : ℝ) + 1) < p (f t y)} = 0 := by
    intro t
    have hne := nonempty_filippovSet_of_reflexive hr (hM_nn t) (hbound t)
    have hbdd : IsBounded (nonautonomousFilippovSet μ f t x) :=
      isBounded_closedBall.subset (filippovSet_subset_closedBall_of_ae_local_bound hr (hbound t))
    constructor
    · intro hle k
      have hsup : ∀ v ∈ filippovSet μ (f t) x, p v ≤ α := fun v hv ↦
        (le_supportFun hbdd hv).trans hle
      obtain ⟨n, hn⟩ := exists_ball_ae_dual_le_of_supportFun_filippovSet_le hr (hM_nn t)
        (hbound t) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hsup
      refine ⟨n, ?_⟩
      have : {y : X | y ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧
          α + 1 / ((k : ℝ) + 1) < p (f t y)} =
        {y : X | ¬ (y ∈ ball x (min r (1 / ((n : ℝ) + 1))) →
          p (f t y) ≤ α + 1 / ((k : ℝ) + 1))} := by ext y; simp [not_le, and_assoc]
      exact this ▸ hn
    · intro hall
      apply csSup_le (hne.image p)
      rintro _ ⟨v, hv, rfl⟩
      have hle_k : ∀ k : ℕ, p v ≤ α + 1 / ((k : ℝ) + 1) := fun k ↦ by
        obtain ⟨n, hn⟩ := hall k
        have h_ae : ∀ᵐ y ∂μ, y ∈ ball x (min r (1 / ((n : ℝ) + 1))) →
            p (f t y) ≤ α + 1 / ((k : ℝ) + 1) := by
          rw [ae_iff]
          have : {y : X | ¬ (y ∈ ball x (min r (1 / ((n : ℝ) + 1))) →
              p (f t y) ≤ α + 1 / ((k : ℝ) + 1))} =
            {y : X | y ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧
              α + 1 / ((k : ℝ) + 1) < p (f t y)} := by ext y; simp [not_le, and_assoc]
          exact this ▸ hn
        exact supportFun_filippovSet_le_of_ae_ball (lt_min hr (by positivity)) h_ae v hv
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      linarith [hle_k k]
  have h_eq : {t : ℝ | supportFun (nonautonomousFilippovSet μ f t x) p ≤ α} =
      ⋂ k : ℕ, ⋃ n : ℕ,
        {t : ℝ | μ {y : X | y ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧
          α + 1 / ((k : ℝ) + 1) < p (f t y)} = 0} := by
    ext t; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]; exact h_char t
  change MeasurableSet {t : ℝ | supportFun (nonautonomousFilippovSet μ f t x) p ≤ α}
  rw [h_eq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ ?_
  let S : Set (ℝ × X) :=
    {z | z.2 ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧ α + 1 / ((k : ℝ) + 1) < p (f z.1 z.2)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_ball.preimage measurable_snd).inter
      (measurableSet_Ioi.preimage (p.continuous.measurable.comp hf_meas))
  have h_ind_meas : Measurable (fun z : ℝ × X ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) :=
    measurable_const.indicator hS_meas
  have h_lin_meas : Measurable (fun t : ℝ ↦ ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, y) ∂μ) :=
    h_ind_meas.lintegral_prod_right'
  have h_fun_eq : (fun t : ℝ ↦ μ {y : X | y ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧
      α + 1 / ((k : ℝ) + 1) < p (f t y)}) =
    (fun t : ℝ ↦ ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, y) ∂μ) := by
    funext t
    have h_sec : MeasurableSet {y : X | y ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧
        α + 1 / ((k : ℝ) + 1) < p (f t y)} :=
      hS_meas.preimage (measurable_prodMk_left (x := t))
    rw [← lintegral_indicator_one h_sec]
    rfl
  have h_set_eq :
      {t : ℝ | μ {y : X | y ∈ ball x (min r (1 / ((n : ℝ) + 1))) ∧
        α + 1 / ((k : ℝ) + 1) < p (f t y)} = 0} =
      (fun t : ℝ ↦ ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, y) ∂μ) ⁻¹' {0} := by
    ext t; simp [← congrFun h_fun_eq t]
  rw [h_set_eq]
  exact h_lin_meas (measurableSet_singleton 0)

/-- Hahn–Banach dual formula for the distance from a point to a nonempty closed convex bounded
set in a real normed space, using a countable dense subset of the closed unit dual ball. -/
lemma infDist_eq_iSup_dense_unit_dual [ProperSpace E]
    {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (hbdd : IsBounded S)
    {D : Set (StrongDual ℝ E)} (hD_sub : D ⊆ closedBall 0 1)
    (hD_dense : closedBall (0 : StrongDual ℝ E) 1 ⊆ closure D) (u : E) :
    infDist u S = ⨆ p : D, (p.1 u - supportFun S p.1) := by
  have : Nonempty D := by
    obtain ⟨q, hq⟩ := mem_closure_iff.mp (hD_dense (mem_closedBall_self zero_le_one))
      (ball 0 1) isOpen_ball (mem_ball_self zero_lt_one)
    exact ⟨⟨q, hq.2⟩⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hR' : ∀ v ∈ S, ‖v‖ ≤ max R 0 := fun v hv ↦ by
    have := mem_closedBall.mp (hR hv); rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have h_bdd_above : BddAbove (range fun p : D ↦ p.1 u - supportFun S p.1) := by
    refine ⟨‖u‖ + max R 0, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hp : ‖p.1‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hD_sub p.2
    have h1 : p.1 u ≤ ‖u‖ :=
      (le_abs_self _).trans ((p.1.le_opNorm u).trans (by nlinarith [norm_nonneg u]))
    have h2 : |supportFun S p.1| ≤ ‖p.1‖ * max R 0 :=
      abs_supportFun_le_of_norm_le hne fun v hv ↦ hR' v hv
    have h2' : ‖p.1‖ * max R 0 ≤ max R 0 :=
      (mul_le_mul_of_nonneg_right hp (le_max_right R 0)).trans_eq (one_mul _)
    linarith [(abs_le.mp h2).1]
  refine le_antisymm ?_ ?_
  · apply le_of_forall_pos_le_add
    intro ε hε
    by_cases hd0 : infDist u S ≤ ε / 2
    · obtain ⟨q, hq_ball, hq_D⟩ := mem_closure_iff.mp
        (hD_dense (mem_closedBall_self zero_le_one))
        (ball 0 (ε / (2 * (‖u‖ + max R 0 + 1)))) isOpen_ball (mem_ball_self (by positivity))
      have hq_norm : ‖q‖ < ε / (2 * (‖u‖ + max R 0 + 1)) := by
        simpa [mem_ball, dist_zero_right] using hq_ball
      have h1 : |q u| ≤ ‖q‖ * ‖u‖ := q.le_opNorm u
      have h2 : |supportFun S q| ≤ ‖q‖ * max R 0 := abs_supportFun_le_of_norm_le hne hR'
      have h_err : ‖q‖ * (‖u‖ + max R 0) ≤ ε / 2 := by
        have hpos : 0 < ‖u‖ + max R 0 + 1 := by positivity
        calc ‖q‖ * (‖u‖ + max R 0)
            ≤ ε / (2 * (‖u‖ + max R 0 + 1)) * (‖u‖ + max R 0) :=
              mul_le_mul_of_nonneg_right hq_norm.le (by positivity)
          _ ≤ ε / (2 * (‖u‖ + max R 0 + 1)) * (‖u‖ + max R 0 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / 2 := by field_simp
      have h_le_iSup : q u - supportFun S q ≤ ⨆ r : D, (r.1 u - supportFun S r.1) :=
        le_ciSup h_bdd_above ⟨q, hq_D⟩
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    · push Not at hd0
      let s := infDist u S - ε / 2
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hdisj : Disjoint S (closedBall u s) := by
        rw [Set.disjoint_left]
        intro y hys hy
        have h1 : infDist u S ≤ dist u y := infDist_le_dist_of_mem hys
        have h2 : dist u y ≤ s := by rw [dist_comm]; exact mem_closedBall.mp hy
        have h_lt : s < infDist u S := by dsimp only [s]; linarith
        exact not_lt_of_ge (h1.trans h2) h_lt
      obtain ⟨p, α, β, hp_S, hαβ, hp_ball⟩ :=
        geometric_hahn_banach_closed_compact hconv hclosed (convex_closedBall u s)
          (isCompact_closedBall u s) hdisj
      have hp_ne : p ≠ 0 := by
        intro h0; subst h0
        have h1 := hp_ball u (mem_closedBall_self hs_pos.le)
        obtain ⟨v, hv⟩ := hne
        have h2 := hp_S v hv
        simp only [zero_apply] at h1 h2
        linarith
      have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
      let q : StrongDual ℝ E := (‖p‖⁻¹ : ℝ) • p
      have hq_norm : ‖q‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp_pos.ne']
      have hq_sep : s - ε / 4 ≤ q u - supportFun S q := by
        have h_sup : supportFun S q ≤ ‖p‖⁻¹ * α := by
          apply csSup_le (hne.image q)
          rintro _ ⟨v, hv, rfl⟩
          change ‖p‖⁻¹ * p v ≤ ‖p‖⁻¹ * α
          exact mul_le_mul_of_nonneg_left (hp_S v hv).le (by positivity)
        have h_low : ∀ z : E, ‖z‖ ≤ 1 → ‖p‖⁻¹ * β ≤ q u - s * q z := fun z hz ↦ by
          have hy : u - s • z ∈ closedBall u s := by
            rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg hs_pos.le]
            exact mul_le_of_le_one_right hs_pos.le hz
          have h1 := mul_le_mul_of_nonneg_left
            (hp_ball (u - s • z) hy).le (inv_nonneg.mpr hp_pos.le)
          change ‖p‖⁻¹ * β ≤ q (u - s • z) at h1
          rw [map_sub, map_smul, smul_eq_mul] at h1
          exact h1
        have h_q_hi : ∀ δ > 0, s * (1 - δ) ≤ q u - ‖p‖⁻¹ * β := fun δ hδ ↦ by
          by_contra hlt
          push Not at hlt
          have h_bound : ∀ z : E, ‖z‖ ≤ 1 → q z ≤ 1 - δ := fun z hz ↦ by
            have h1 := h_low z hz
            have h2 : s * q z ≤ q u - ‖p‖⁻¹ * β := by linarith
            have h3 : s * q z ≤ s * (1 - δ) := h2.trans hlt.le
            exact le_of_mul_le_mul_left h3 hs_pos
          have h_op : ‖q‖ ≤ max (1 - δ) 0 := by
            refine q.opNorm_le_bound (le_max_right _ _) fun w ↦ ?_
            by_cases hw : w = 0
            · simp [hw]
            · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
              let z : E := (‖w‖⁻¹ : ℝ) • w
              have hz_n : ‖z‖ ≤ 1 := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hw_pos.ne']
              have h1 := h_bound z hz_n
              have h2 := h_bound (-z) (by simpa [norm_neg] using hz_n)
              have h_abs : |q z| ≤ 1 - δ := abs_le.mpr ⟨by linarith [map_neg q z], h1⟩
              have h_qw : |q w| = ‖w‖ * |q z| := by
                have hqz : q z = ‖w‖⁻¹ * q w := by
                  dsimp only [z]; rw [map_smul, smul_eq_mul]
                rw [hqz, abs_mul, abs_of_pos (inv_pos.mpr hw_pos), ← mul_assoc,
                  mul_inv_cancel₀ hw_pos.ne', one_mul]
              calc ‖q w‖ = ‖w‖ * |q z| := h_qw
                _ ≤ ‖w‖ * max (1 - δ) 0 :=
                    mul_le_mul_of_nonneg_left (h_abs.trans (le_max_left _ _)) hw_pos.le
                _ = max (1 - δ) 0 * ‖w‖ := mul_comm _ _
          have : max (1 - δ) 0 < 1 := max_lt (by linarith) zero_lt_one
          linarith [hq_norm]
        have h_αβ : ‖p‖⁻¹ * α < ‖p‖⁻¹ * β :=
          mul_lt_mul_of_pos_left hαβ (inv_pos.mpr hp_pos)
        have hδ_val : s * (ε / (4 * (s + 1))) ≤ ε / 4 := by
          have : s / (s + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have h_eq : s * (ε / (4 * (s + 1))) = (ε / 4) * (s / (s + 1)) := by
            field_simp [(by positivity : (0 : ℝ) < s + 1).ne']
          rw [h_eq]; nlinarith [hε]
        linarith [h_q_hi (ε / (4 * (s + 1))) (by positivity)]
      obtain ⟨p₀, hp₀_ball, hp₀_D⟩ := mem_closure_iff.mp
        (hD_dense (by simpa [mem_closedBall, dist_zero_right] using hq_norm.le))
        (ball q (ε / (4 * (‖u‖ + max R 0 + 1)))) isOpen_ball (mem_ball_self (by positivity))
      have h_diff_norm : ‖p₀ - q‖ < ε / (4 * (‖u‖ + max R 0 + 1)) := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hp₀_ball
      have h_u : |p₀ u - q u| ≤ ‖p₀ - q‖ * ‖u‖ := by
        simpa [sub_apply] using (p₀ - q).le_opNorm u
      have h_s : |supportFun S p₀ - supportFun S q| ≤ ‖p₀ - q‖ * max R 0 := by
        rw [abs_le]; constructor
        · have hpt : ∀ v ∈ S, q v - ‖p₀ - q‖ * max R 0 ≤ p₀ v := fun v hv ↦ by
            have h1 := (p₀ - q).le_opNorm v
            have h2 : |p₀ v - q v| ≤ ‖p₀ - q‖ * max R 0 :=
              (show |p₀ v - q v| ≤ ‖p₀ - q‖ * ‖v‖ by simpa [sub_apply] using h1).trans
                (mul_le_mul_of_nonneg_left (hR' v hv) (norm_nonneg _))
            linarith [(abs_le.mp h2).1]
          have hle_sup : supportFun S q ≤ supportFun S p₀ + ‖p₀ - q‖ * max R 0 :=
            csSup_le (hne.image q) (by
              rintro _ ⟨v, hv, rfl⟩
              linarith [hpt v hv, le_supportFun hbdd hv (p := p₀)])
          linarith
        · have hpt : ∀ v ∈ S, p₀ v ≤ q v + ‖p₀ - q‖ * max R 0 := fun v hv ↦ by
            have h1 := (p₀ - q).le_opNorm v
            have h2 : |p₀ v - q v| ≤ ‖p₀ - q‖ * max R 0 :=
              (show |p₀ v - q v| ≤ ‖p₀ - q‖ * ‖v‖ by simpa [sub_apply] using h1).trans
                (mul_le_mul_of_nonneg_left (hR' v hv) (norm_nonneg _))
            linarith [(abs_le.mp h2).2]
          have hle_sup : supportFun S p₀ ≤ supportFun S q + ‖p₀ - q‖ * max R 0 :=
            csSup_le (hne.image p₀) (by
              rintro _ ⟨v, hv, rfl⟩
              linarith [hpt v hv, le_supportFun hbdd hv (p := q)])
          linarith
      have h_err : ‖p₀ - q‖ * (‖u‖ + max R 0) ≤ ε / 4 := by
        have hpos : 0 < ‖u‖ + max R 0 + 1 := by positivity
        have := mul_le_mul_of_nonneg_right h_diff_norm.le (by positivity : 0 ≤ ‖u‖ + max R 0)
        calc ‖p₀ - q‖ * (‖u‖ + max R 0)
            ≤ ε / (4 * (‖u‖ + max R 0 + 1)) * (‖u‖ + max R 0) := this
          _ ≤ ε / (4 * (‖u‖ + max R 0 + 1)) * (‖u‖ + max R 0 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / 4 := by field_simp
      have h_le_iSup : p₀ u - supportFun S p₀ ≤ ⨆ r : D, (r.1 u - supportFun S r.1) :=
        le_ciSup h_bdd_above ⟨p₀, hp₀_D⟩
      dsimp only [s] at hq_sep
      have h_dist_err :
          ‖p₀ - q‖ * ‖u‖ + ‖p₀ - q‖ * max R 0 = ‖p₀ - q‖ * (‖u‖ + max R 0) :=
        (mul_add _ _ _).symm
      linarith [(abs_le.mp h_u).1, (abs_le.mp h_s).2, hq_sep, h_err, h_le_iSup, h_dist_err]
  · refine ciSup_le fun p ↦ ?_
    have hp : ‖p.1‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hD_sub p.2
    refine le_infDist hne |>.mpr fun v hv ↦ ?_
    calc p.1 u - supportFun S p.1 ≤ p.1 u - p.1 v := by linarith [le_supportFun hbdd hv (p := p.1)]
      _ = p.1 (u - v) := (map_sub p.1 u v).symm
      _ ≤ ‖p.1 (u - v)‖ := le_abs_self _
      _ ≤ ‖p.1‖ * ‖u - v‖ := p.1.le_opNorm (u - v)
      _ ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = dist u v := by rw [one_mul, dist_eq_norm]

/-- **Effros measurability of `nonautonomousFilippovSet` in finite-dimensional real normed
spaces** ([filippov1988]). Uses countable dense dual separation and Tonelli support-function
measurability. -/
@[main_result, cite filippov1988
  "Chapter 2, Section 7, Effros measurability of nonautonomous Filippov sets"]
theorem isEffrosMeasurable_nonautonomousFilippovSet [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [BorelSpace X]
    {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {f : ℝ → X → E} (hf_meas : Measurable (Function.uncurry f))
    {x : X} {r : ℝ} (hr : 0 < r) {M : ℝ → ℝ} (hM_nn : ∀ t, 0 ≤ M t)
    (hbound : ∀ t, ∀ᵐ y ∂μ, y ∈ ball x r → ‖f t y‖ ≤ M t) :
    OptimizationDynamics.Correspondence.IsEffrosMeasurable
      (fun t ↦ nonautonomousFilippovSet μ f t x) := by
  classical
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense E
  obtain ⟨P₀, hP₀_cnt, hP₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (StrongDual ℝ E)
  let P₁ : Set (StrongDual ℝ E) := P₀ ∩ closedBall 0 1
  have hP₁_cnt : P₁.Countable := hP₀_cnt.mono inter_subset_left
  have : Countable P₁ := hP₁_cnt.to_subtype
  have hP₁_dense : closedBall (0 : StrongDual ℝ E) 1 ⊆ closure P₁ := by
    intro q hq
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hq0 : q = 0
    · subst hq0
      obtain ⟨p, hp_ball, hp_P₀⟩ := mem_closure_iff.mp (hP₀_dense 0)
        (ball 0 (min ε 1)) isOpen_ball (mem_ball_self (lt_min hε zero_lt_one))
      exact ⟨p, ⟨hp_P₀, ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hp_ball)⟩,
        by rw [dist_comm]; exact (mem_ball.mp hp_ball).trans_le (min_le_left _ _)⟩
    · let t : ℝ := max (1 - ε / 2) 0
      have ht_nn : 0 ≤ t := le_max_right _ _
      have ht_lt : t < 1 := max_lt (by linarith) zero_lt_one
      let q' : StrongDual ℝ E := t • q
      have hq'_norm : ‖q'‖ < 1 := by
        have hqn : ‖q‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hq
        rw [norm_smul, Real.norm_of_nonneg ht_nn]
        calc t * ‖q‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hqn ht_nn
          _ = t := mul_one t
          _ < 1 := ht_lt
      have hdist_qq' : dist q q' ≤ ε / 2 := by
        rw [dist_eq_norm, show q - q' = (1 - t) • q by dsimp only [q']; rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (by linarith)]
        have hqn : ‖q‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hq
        have h1t : 1 - t ≤ ε / 2 := by linarith [le_max_left (1 - ε / 2) 0]
        calc (1 - t) * ‖q‖ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hqn (by linarith)
          _ = 1 - t := mul_one _
          _ ≤ ε / 2 := h1t
      let δ := min (ε / 2) (1 - ‖q'‖)
      have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr hq'_norm)
      obtain ⟨p, hp_ball, hp_P₀⟩ := mem_closure_iff.mp (hP₀_dense q')
        (ball q' δ) isOpen_ball (mem_ball_self hδ)
      refine ⟨p, ⟨hp_P₀, ?_⟩, ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        have hpq' : ‖p - q'‖ < δ := by simpa [mem_ball, dist_eq_norm] using hp_ball
        have htri : ‖p‖ ≤ ‖p - q'‖ + ‖q'‖ := by
          simpa [sub_add_cancel] using norm_add_le (p - q') q'
        linarith [min_le_right (ε / 2) (1 - ‖q'‖)]
      · calc dist q p ≤ dist q q' + dist q' p := dist_triangle q q' p
          _ < ε / 2 + δ := by
              rw [dist_comm q' p]; linarith [mem_ball.mp hp_ball]
          _ ≤ ε := by linarith [min_le_left (ε / 2) (1 - ‖q'‖)]
  intro U hU
  let J := {z : E × ℚ // z.1 ∈ D₀ ∧ (0 : ℝ) < (z.2 : ℝ) ∧ ball z.1 (z.2 : ℝ) ⊆ U}
  have : Countable J :=
    ((hD₀_cnt.prod (countable_univ : (univ : Set ℚ).Countable)).mono
      (show {z : E × ℚ | z.1 ∈ D₀ ∧ (0 : ℝ) < (z.2 : ℝ) ∧ ball z.1 (z.2 : ℝ) ⊆ U} ⊆
        D₀ ×ˢ univ from fun _ hz ↦ ⟨hz.1, trivial⟩)).to_subtype
  have h_eq_open : {t : ℝ | (nonautonomousFilippovSet μ f t x ∩ U).Nonempty} =
      ⋃ z : J, {t : ℝ | infDist z.1.1 (nonautonomousFilippovSet μ f t x) < (z.1.2 : ℝ)} := by
    ext t
    have hne := nonempty_filippovSet_of_reflexive hr (hM_nn t) (hbound t)
    constructor
    · rintro ⟨v, hvF, hvU⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU v hvU
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hε)
      obtain ⟨u, hu_ball, hu_D⟩ := mem_closure_iff.mp (hD₀_dense v)
        (ball v (q : ℝ)) isOpen_ball (mem_ball_self hq_pos)
      have hsub : ball u (q : ℝ) ⊆ U := fun w hw ↦ hball (by
        rw [mem_ball]
        have h1 := mem_ball.mp hw
        have h2 : dist u v < (q : ℝ) := by simpa [mem_ball] using hu_ball
        linarith [dist_triangle w u v])
      refine mem_iUnion.mpr ⟨⟨(u, q), hu_D, hq_pos, hsub⟩, ?_⟩
      exact (infDist_le_dist_of_mem hvF).trans_lt (by simpa [mem_ball] using hu_ball)
    · intro hmem
      obtain ⟨z, hz⟩ := mem_iUnion.mp hmem
      have hz' := (Metric.infDist_lt_iff hne).mp hz
      obtain ⟨v, hvF, hdist⟩ := hz'
      exact ⟨v, hvF, z.2.2.2 (by rw [mem_ball, dist_comm]; exact hdist)⟩
  rw [h_eq_open]
  refine MeasurableSet.iUnion fun z ↦ ?_
  have h_lt_eq : {t : ℝ | infDist z.1.1 (nonautonomousFilippovSet μ f t x) < (z.1.2 : ℝ)} =
      ⋃ m : ℕ, {t : ℝ | infDist z.1.1 (nonautonomousFilippovSet μ f t x) ≤
        (z.1.2 : ℝ) - 1 / ((m : ℝ) + 1)} := by
    ext t; simp only [mem_ofPred_eq, mem_iUnion]; constructor
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [h_lt_eq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have h_le_eq : {t : ℝ | infDist z.1.1 (nonautonomousFilippovSet μ f t x) ≤
      (z.1.2 : ℝ) - 1 / ((m : ℝ) + 1)} =
      ⋂ p : P₁, {t : ℝ | p.1 z.1.1 - supportFun (nonautonomousFilippovSet μ f t x) p.1 ≤
        (z.1.2 : ℝ) - 1 / ((m : ℝ) + 1)} := by
    ext t
    have hne := nonempty_filippovSet_of_reflexive hr (hM_nn t) (hbound t)
    have hbdd : IsBounded (nonautonomousFilippovSet μ f t x) :=
      isBounded_closedBall.subset (filippovSet_subset_closedBall_of_ae_local_bound hr (hbound t))
    have h_dist := infDist_eq_iSup_dense_unit_dual hne (isClosed_filippovSet μ (f t) x)
      (convex_filippovSet μ (f t) x) hbdd inter_subset_right hP₁_dense z.1.1
    change infDist z.1.1 (nonautonomousFilippovSet μ f t x) =
      ⨆ p : P₁, (p.1 z.1.1 - supportFun (nonautonomousFilippovSet μ f t x) p.1) at h_dist
    simp only [mem_ofPred_eq, mem_iInter]
    rw [h_dist]
    have : Nonempty P₁ := by
      obtain ⟨q, hq⟩ := mem_closure_iff.mp (hP₁_dense (mem_closedBall_self zero_le_one))
        (ball 0 1) isOpen_ball (mem_ball_self zero_lt_one)
      exact ⟨⟨q, hq.2⟩⟩
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    have h_ba : BddAbove (range fun p : P₁ ↦
        p.1 z.1.1 - supportFun (nonautonomousFilippovSet μ f t x) p.1) := by
      refine ⟨‖z.1.1‖ + max R 0, ?_⟩
      rintro _ ⟨p, rfl⟩
      have hp : ‖p.1‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using p.2.2
      have h1 : p.1 z.1.1 ≤ ‖z.1.1‖ :=
        (le_abs_self _).trans ((p.1.le_opNorm _).trans (by nlinarith [norm_nonneg z.1.1]))
      have h2 := abs_supportFun_le_of_norm_le hne (p := p.1) (M := max R 0) fun v hv ↦ by
        have := mem_closedBall.mp (hR hv); rw [dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      change p.1 z.1.1 - supportFun (filippovSet μ (f t) x) p.1 ≤ ‖z.1.1‖ + max R 0
      nlinarith [(abs_le.mp h2).1, le_max_right R 0]
    simp [ciSup_le_iff h_ba]
  rw [h_le_eq]
  refine MeasurableSet.iInter fun p ↦ ?_
  have h_sup_m := measurable_supportFun_nonautonomousFilippovSet hf_meas hr hM_nn hbound p.1
  exact (measurable_const.sub h_sup_m) measurableSet_Iic

end NonautonomousFilippov

section GlobalAndMaximalFilippov

/-- **Global nonautonomous Filippov existence for jointly measurable vector fields with `L¹_loc`
linear growth** ([filippov1988]).
In any finite-dimensional real normed space `E`, a jointly measurable field `f : ℝ → E → E`
satisfying `‖f t y‖ ≤ k t * (1 + ‖y‖)` (`μ`-a.e. for every `t`, with `k ≥ 0` in `L¹_loc([a, ∞))`)
admits a global forward AC Filippov solution `γ` on `[a, ∞)` with exponential `L¹`-Grönwall
growth bound. -/
@[main_result, cite filippov1988
  "Chapter 2, Section 7, Theorem 1 (Global nonautonomous Filippov existence)"]
theorem exists_nonautonomous_filippov_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {a : ℝ} {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hk_nn : ∀ t, 0 ≤ k t)
    (hk_int : ∀ T ≥ a, IntegrableOn k (Icc a T))
    (hbound : ∀ t, ∀ᵐ y ∂μ, ‖f t y‖ ≤ k t * (1 + ‖y‖))
    (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧
      (∀ T ≥ a, AbsolutelyContinuousOnInterval γ a T) ∧
      ∀ᵐ t ∂volume.restrict (Ici a),
        ∃ v, HasDerivAt γ v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ t) := by
  have hF_eff : ∀ x : E, OptimizationDynamics.Correspondence.IsEffrosMeasurable
      (fun t ↦ nonautonomousFilippovSet μ f t x) := fun x ↦
    isEffrosMeasurable_nonautonomousFilippovSet hf_meas zero_lt_one
      (M := fun t ↦ k t * (2 + ‖x‖)) (fun t ↦ mul_nonneg (hk_nn t) (by positivity))
      (fun t ↦ (hbound t).mono fun y hy hyb ↦ by
        have hyn : ‖y‖ ≤ ‖x‖ + 1 := by
          have := mem_ball.mp hyb; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le y x]
        exact hy.trans (mul_le_mul_of_nonneg_left (by linarith) (hk_nn t)))
  -- Reduce to `exists_global_hilbert_measurable_inclusion_solution` via `EuclideanSpace ℝ (Fin d)`.
  let d := Module.finrank ℝ E
  let : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel (EuclideanSpace ℝ (Fin d))
  have : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin d)) (by simp [d])).toContinuousLinearEquiv
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun t y ↦ e '' nonautonomousFilippovSet μ f t (e.symm y)
  let M : ℝ := max ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ 1
  let N : ℝ := max ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ 1
  let k' : ℝ → ℝ := fun t ↦ k t * (M * N)
  have hF_cara : ∀ T ≥ a, IsCaratheodoryInclusionOn a T F' k' := fun T hT ↦
    { le := hT
      integrableOn_bound := (hk_int T hT).mul_const (M * N)
      ae_nonneg := Eventually.of_forall fun t ↦ mul_nonneg (hk_nn t) (by positivity)
      nonempty := fun t y ↦ by
        have hbd : ∀ᵐ z ∂μ, z ∈ ball (e.symm y) 1 → ‖f t z‖ ≤ k t * (2 + ‖e.symm y‖) :=
          (hbound t).mono fun z hz hzb ↦ by
            have hzn : ‖z‖ ≤ ‖e.symm y‖ + 1 := by
              have := mem_ball.mp hzb; rw [dist_eq_norm] at this
              linarith [norm_sub_norm_le z (e.symm y)]
            exact hz.trans (mul_le_mul_of_nonneg_left (by linarith) (hk_nn t))
        exact (nonempty_filippovSet_of_reflexive zero_lt_one
          (mul_nonneg (hk_nn t) (by positivity)) hbd).image e
      isClosed := fun t y ↦ by
        have hbd : ∀ᵐ z ∂μ, z ∈ ball (e.symm y) 1 → ‖f t z‖ ≤ k t * (2 + ‖e.symm y‖) :=
          (hbound t).mono fun z hz hzb ↦ by
            have hzn : ‖z‖ ≤ ‖e.symm y‖ + 1 := by
              have := mem_ball.mp hzb; rw [dist_eq_norm] at this
              linarith [norm_sub_norm_le z (e.symm y)]
            exact hz.trans (mul_le_mul_of_nonneg_left (by linarith) (hk_nn t))
        exact ((isCompact_filippovSet_of_ae_local_bound zero_lt_one hbd).image
          e.continuous).isClosed
      convex := fun t y ↦ (convex_filippovSet μ (f t) (e.symm y)).linear_image e.toLinearMap
      effrosMeasurable := fun y U hU ↦ by
        have h_eq : {t | (F' t y ∩ U).Nonempty} =
            {t | (nonautonomousFilippovSet μ f t (e.symm y) ∩ e ⁻¹' U).Nonempty} := by
          ext t; simp [F', Set.Nonempty]
        rw [h_eq]; exact hF_eff (e.symm y) (e ⁻¹' U) (hU.preimage e.continuous)
      ae_linearGrowth := Eventually.of_forall fun t y w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := hw
        have hlin : ‖v‖ ≤ k t * (1 + ‖e.symm y‖) :=
          norm_le_filippovSet_of_ae_linearGrowth (C := ⟨k t, hk_nn t⟩) (hbound t) (e.symm y) hv
        have h1 : ‖e v‖ ≤ M * ‖v‖ := (e.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg v))
        have h2 : ‖e.symm y‖ ≤ N * ‖y‖ := (e.symm.toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg y))
        have h3 : 1 + ‖e.symm y‖ ≤ N * (1 + ‖y‖) := by
          have : 1 ≤ N := le_max_right _ 1; nlinarith [norm_nonneg y]
        calc ‖e v‖ ≤ M * (k t * (1 + ‖e.symm y‖)) :=
              h1.trans (mul_le_mul_of_nonneg_left hlin (by positivity))
          _ ≤ M * (k t * (N * (1 + ‖y‖))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hk_nn t)) (by positivity)
          _ = k' t * (1 + ‖y‖) := by dsimp only [k']; ring
      ae_weak_usc_support := Eventually.of_forall fun t y u p hu_weak ↦ by
        have hu_norm : Tendsto u atTop (𝓝 y) :=
          (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hu_weak
        have hlin_t : ∀ x v, v ∈ nonautonomousFilippovSet μ f t x →
            ‖v‖ ≤ k t * (1 + ‖x‖) := fun x v hv ↦
          norm_le_filippovSet_of_ae_linearGrowth (C := ⟨k t, hk_nn t⟩) (hbound t) x hv
        have hcg : IsClosed {z : E × E | z.2 ∈ nonautonomousFilippovSet μ f t z.1} :=
          isClosed_graph_filippovSet μ (f t)
        have hbd_loc : ∀ x, ∀ᵐ z ∂μ, z ∈ ball x 1 → ‖f t z‖ ≤ k t * (2 + ‖x‖) := fun x ↦
          (hbound t).mono fun z hz hzb ↦ by
            have hzn : ‖z‖ ≤ ‖x‖ + 1 := by
              have := mem_ball.mp hzb; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le z x]
            exact hz.trans (mul_le_mul_of_nonneg_left (by linarith) (hk_nn t))
        have hUHC_t : UpperHemicontinuous (F' t) := by
          let C : NNReal := ⟨k' t, mul_nonneg (hk_nn t) (by positivity)⟩
          have hM' : IsMarchaudMap (F' t) :=
            isMarchaudMap_of_isClosed_graph (C := C)
              (fun z ↦ (nonempty_filippovSet_of_reflexive zero_lt_one
                (mul_nonneg (hk_nn t) (by positivity)) (hbd_loc (e.symm z))).image e)
              (fun z ↦ (convex_filippovSet μ (f t) (e.symm z)).linear_image e.toLinearMap)
              (hcg.preimage (e.symm.continuous.prodMap e.symm.continuous) |> fun h ↦ by
                convert h using 1; ext ⟨a, b⟩
                simp only [mem_ofPred_eq, mem_preimage, Prod.map_apply, F', mem_image]
                constructor
                · rintro ⟨v, hv, hvb⟩
                  have : e.symm b = v := by rw [← hvb, e.symm_apply_apply]
                  simpa only [this] using hv
                · intro hv; exact ⟨e.symm b, hv, e.apply_symm_apply b⟩)
              (fun z w hw ↦ by
                obtain ⟨v, hv, rfl⟩ := hw
                have h1 : ‖e v‖ ≤ M * ‖v‖ := (e.toContinuousLinearMap.le_opNorm v).trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg v))
                have h2 : ‖e.symm z‖ ≤ N * ‖z‖ := (e.symm.toContinuousLinearMap.le_opNorm z).trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg z))
                have h3 : 1 + ‖e.symm z‖ ≤ N * (1 + ‖z‖) := by
                  have : 1 ≤ N := le_max_right _ 1; nlinarith [norm_nonneg z]
                calc ‖e v‖ ≤ M * (k t * (1 + ‖e.symm z‖)) :=
                      h1.trans (mul_le_mul_of_nonneg_left (hlin_t _ _ hv) (by positivity))
                  _ ≤ M * (k t * (N * (1 + ‖z‖))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hk_nn t))
                        (by positivity)
                  _ = (C : ℝ) * (1 + ‖z‖) := by
                      change M * (k t * (N * (1 + ‖z‖))) = (k t * (M * N)) * (1 + ‖z‖); ring)
          exact hM'.upperHemicontinuous
        have h_lo : ∃ c : ℝ, ∀ᶠ n in atTop, c ≤ supportFun (F' t (u n)) p := by
          obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto_toWeakSpace hu_weak).subset_closedBall 0
          refine ⟨-(‖p‖ * (k' t * (1 + max R 0))), Eventually.of_forall fun n ↦ ?_⟩
          have hun : ‖u n‖ ≤ max R 0 := by
            have := mem_closedBall.mp (hR (mem_range_self n)); rw [dist_zero_right] at this
            exact this.trans (le_max_left _ 0)
          have hbd_n : ∀ w ∈ F' t (u n), ‖w‖ ≤ k' t * (1 + max R 0) := by
            rintro _ ⟨v, hv, rfl⟩
            have h1 : ‖e v‖ ≤ M * ‖v‖ := (e.toContinuousLinearMap.le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg v))
            have h2 : ‖e.symm (u n)‖ ≤ N * ‖u n‖ :=
              (e.symm.toContinuousLinearMap.le_opNorm (u n)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg (u n)))
            have h3 : 1 + ‖e.symm (u n)‖ ≤ N * (1 + max R 0) := by
              have : 1 ≤ N := le_max_right _ 1; nlinarith [le_max_right R 0]
            calc ‖e v‖ ≤ M * (k t * (1 + ‖e.symm (u n)‖)) :=
                  h1.trans (mul_le_mul_of_nonneg_left (hlin_t _ _ hv) (by positivity))
              _ ≤ M * (k t * (N * (1 + max R 0))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hk_nn t)) (by positivity)
              _ = k' t * (1 + max R 0) := by dsimp only [k']; ring
          have hne_n := (nonempty_filippovSet_of_reflexive zero_lt_one
            (mul_nonneg (hk_nn t) (by positivity)) (hbd_loc (e.symm (u n)))).image e
          exact (abs_le.mp (abs_supportFun_le_of_norm_le hne_n hbd_n)).1
        exact limsup_supportFun_le_of_upperHemicontinuous hUHC_t
          (fun z ↦ (isCompact_filippovSet_of_ae_local_bound zero_lt_one
            (hbd_loc (e.symm z))).image e.continuous)
          (fun z ↦ (nonempty_filippovSet_of_reflexive zero_lt_one
            (mul_nonneg (hk_nn t) (by positivity)) (hbd_loc (e.symm z))).image e)
          hu_norm p h_lo }
  obtain ⟨η, hηa, hη_ac, _, hη_der⟩ :=
    exists_global_hilbert_measurable_inclusion_solution hF_cara (e x₀)
  refine ⟨fun t ↦ e.symm (η t), by simp [hηa], fun T hT ↦
    e.symm.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval (hη_ac T hT), ?_⟩
  filter_upwards [hη_der] with t ⟨w, hd, hw⟩
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨v, by simpa [Function.comp_def] using e.symm.hasFDerivAt.comp_hasDerivAt t hd,
    by simpa using hv⟩

/-- A local forward Filippov solution on `[t₀, T)` staying in an open domain `U`. -/
structure IsLocalFilippovSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (f : ℝ → E → E) (U : Set E)
    (t₀ T : ℝ) (γ : ℝ → E) : Prop where
  lt : t₀ < T
  mapsTo : ∀ t ∈ Ico t₀ T, γ t ∈ U
  ac : ∀ b, t₀ ≤ b → b < T → AbsolutelyContinuousOnInterval γ t₀ b
  ae_deriv : ∀ᵐ t ∂volume.restrict (Ico t₀ T),
    ∃ v, HasDerivAt γ v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ t)

private lemma ac_glue {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : AbsolutelyContinuousOnInterval f a c)
    (h2 : AbsolutelyContinuousOnInterval f c b) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at h1 h2 ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, H₂⟩ := h2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hE_len ↦ ?_⟩
  rcases hE with ⟨hE_mem, hE_disj⟩
  let L : ℕ → ℝ × ℝ := fun i ↦ (min (E.2 i).1 c, min (E.2 i).2 c)
  let R : ℕ → ℝ × ℝ := fun i ↦ (max (E.2 i).1 c, max (E.2 i).2 c)
  have hL_sub : ∀ i, uIoc (L i).1 (L i).2 ⊆ uIoc (E.2 i).1 (E.2 i).2 := by
    intro i x hx; dsimp only [L] at hx
    rcases le_total (E.2 i).1 (E.2 i).2 with h | h
    · have hm : min (E.2 i).1 c ≤ min (E.2 i).2 c := min_le_min_right c h
      rw [uIoc_of_le hm] at hx; rw [uIoc_of_le h]
      exact ⟨(lt_of_le_of_lt (by
        rcases le_total (E.2 i).1 c with h1 | h1
        · rw [min_eq_left h1]
        · rw [min_eq_right h1, min_eq_right (h1.trans h)] at hx
          exfalso; linarith [hx.1, hx.2]) hx.1), hx.2.trans (min_le_left _ _)⟩
    · have hm : min (E.2 i).2 c ≤ min (E.2 i).1 c := min_le_min_right c h
      rw [uIoc_comm, uIoc_of_le hm] at hx; rw [uIoc_comm, uIoc_of_le h]
      exact ⟨(lt_of_le_of_lt (by
        rcases le_total (E.2 i).2 c with h2 | h2
        · rw [min_eq_left h2]
        · rw [min_eq_right h2, min_eq_right (h2.trans h)] at hx
          exfalso; linarith [hx.1, hx.2]) hx.1), hx.2.trans (min_le_left _ _)⟩
  have hR_sub : ∀ i, uIoc (R i).1 (R i).2 ⊆ uIoc (E.2 i).1 (E.2 i).2 := by
    intro i x hx; dsimp only [R] at hx
    rcases le_total (E.2 i).1 (E.2 i).2 with h | h
    · have hm : max (E.2 i).1 c ≤ max (E.2 i).2 c := max_le_max_right c h
      rw [uIoc_of_le hm] at hx; rw [uIoc_of_le h]
      exact ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans (by
        rcases le_total (E.2 i).2 c with h2 | h2
        · rw [max_eq_right h2, max_eq_right (h.trans h2)] at hx
          exfalso; linarith [hx.1, hx.2]
        · rw [max_eq_left h2])⟩
    · have hm : max (E.2 i).2 c ≤ max (E.2 i).1 c := max_le_max_right c h
      rw [uIoc_comm, uIoc_of_le hm] at hx; rw [uIoc_comm, uIoc_of_le h]
      exact ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans (by
        rcases le_total (E.2 i).1 c with h1 | h1
        · rw [max_eq_right h1, max_eq_right (h.trans h1)] at hx
          exfalso; linarith [hx.1, hx.2]
        · rw [max_eq_left h1])⟩
  have hL_dist : ∀ i, dist (L i).1 (L i).2 ≤ dist (E.2 i).1 (E.2 i).2 := fun i ↦ by
    dsimp only [L]; rw [Real.dist_eq, Real.dist_eq]
    rcases le_total (E.2 i).1 c with h1 | h1 <;> rcases le_total (E.2 i).2 c with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
  have hR_dist : ∀ i, dist (R i).1 (R i).2 ≤ dist (E.2 i).1 (E.2 i).2 := fun i ↦ by
    dsimp only [R]; rw [Real.dist_eq, Real.dist_eq]
    rcases le_total c (E.2 i).1 with h1 | h1 <;> rcases le_total c (E.2 i).2 with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2]
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
  have h_tri : ∀ i, dist (f (E.2 i).1) (f (E.2 i).2) ≤
      dist (f (L i).1) (f (L i).2) + dist (f (R i).1) (f (R i).2) := fun i ↦ by
    dsimp only [L, R]
    rcases le_total (E.2 i).1 c with h1 | h1 <;> rcases le_total (E.2 i).2 c with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2, dist_self, add_zero]
    · rw [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2]
      exact dist_triangle _ _ _
    · rw [min_eq_right h1, min_eq_left h2, max_eq_left h1, max_eq_right h2]
      rw [add_comm]; exact dist_triangle _ _ _
    · rw [min_eq_right h1, min_eq_right h2, max_eq_left h1, max_eq_left h2, dist_self, zero_add]
  have h_sum1 : ∑ i ∈ Finset.range E.1, dist (f (L i).1) (f (L i).2) < ε / 2 :=
    H₁ (E.1, L) ⟨by
      intro i hi
      have hm := hE_mem i hi
      rw [uIcc_of_le (hac.trans hcb)] at hm
      rw [uIcc_of_le hac]
      exact ⟨⟨le_min hm.1.1 hac, min_le_right _ _⟩, ⟨le_min hm.2.1 hac, min_le_right _ _⟩⟩,
      fun i hi j hj hij ↦ (hE_disj hi hj hij).mono (hL_sub i) (hL_sub j)⟩
      ((Finset.sum_le_sum fun i _ ↦ hL_dist i).trans_lt (hE_len.trans_le (min_le_left _ _)))
  have h_sum2 : ∑ i ∈ Finset.range E.1, dist (f (R i).1) (f (R i).2) < ε / 2 :=
    H₂ (E.1, R) ⟨by
      intro i hi
      have hm := hE_mem i hi
      rw [uIcc_of_le (hac.trans hcb)] at hm
      rw [uIcc_of_le hcb]
      exact ⟨⟨le_max_right _ _, max_le hm.1.2 hcb⟩, ⟨le_max_right _ _, max_le hm.2.2 hcb⟩⟩,
      fun i hi j hj hij ↦ (hE_disj hi hj hij).mono (hR_sub i) (hR_sub j)⟩
      ((Finset.sum_le_sum fun i _ ↦ hR_dist i).trans_lt (hE_len.trans_le (min_le_right _ _)))
  calc ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1, (dist (f (L i).1) (f (L i).2) + dist (f (R i).1) (f (R i).2)) :=
        Finset.sum_le_sum fun i _ ↦ h_tri i
    _ = ∑ i ∈ Finset.range E.1, dist (f (L i).1) (f (L i).2) +
        ∑ i ∈ Finset.range E.1, dist (f (R i).1) (f (R i).2) := Finset.sum_add_distrib
    _ < ε / 2 + ε / 2 := add_lt_add h_sum1 h_sum2
    _ = ε := add_halves ε

/-- **Local open-domain Filippov existence and Zorn maximal forward continuation with compact-set
escape** ([filippov1988]).
On any open domain `U ⊆ E` (finite-dimensional), if a jointly measurable field `f : ℝ → E → E` is
locally bounded in `L¹_loc` around every point of `U`, then from every `(t₀, x₀) ∈ ℝ × U` there
exists a maximal forward Filippov solution on `[t₀, T_max)` (`T_max ∈ (t₀, ∞]`) which cannot be
strictly extended, and if `T_max < ∞`, then it eventually leaves every compact subset `K ⊆ U`. -/
@[main_result, cite filippov1988
  "Chapter 2, Section 7, Theorem 2 (Maximal continuation on open domains)"]
theorem filippov_maximal_forward_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {U : Set E} (_hU : IsOpen U) {f : ℝ → E → E}
    (hf_meas : Measurable (Function.uncurry f))
    (hloc : ∀ x ∈ U, ∃ r > 0, closedBall x r ⊆ U ∧ ∃ k : ℝ → ℝ,
      (∀ t, 0 ≤ k t) ∧ (∀ a b, a ≤ b → IntegrableOn k (Icc a b)) ∧
      (∀ t, ∀ᵐ y ∂μ, y ∈ ball x r → ‖f t y‖ ≤ k t))
    {t₀ : ℝ} {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (T : WithTop ℝ) (γ : ℝ → E), (t₀ : WithTop ℝ) < T ∧ γ t₀ = x₀ ∧
      (∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → γ t ∈ U) ∧
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T → AbsolutelyContinuousOnInterval γ t₀ b) ∧
      (∀ᵐ t ∂volume.restrict {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T},
        ∃ v, HasDerivAt γ v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ t)) ∧
      (∀ T_fin : ℝ, T = (T_fin : WithTop ℝ) → ∀ K ⊆ U, IsCompact K →
        ∃ t ∈ Ico t₀ T_fin, γ t ∉ K) := by
  have h_local_ext : ∀ (s : ℝ) (z : E), z ∈ U → ∃ (δ : ℝ) (σ : ℝ → E),
      0 < δ ∧ σ s = z ∧ IsLocalFilippovSol μ f U s (s + δ) σ := by
    intro s z hz
    obtain ⟨r, hr, hcb_sub, k, hk_nn, hk_int, hbd⟩ := hloc z hz
    let g : ℝ → E → E := fun t y ↦ (ball z r).indicator (f t) y
    have hg_meas : Measurable (Function.uncurry g) :=
      hf_meas.indicator (measurableSet_ball.preimage measurable_snd)
    have hg_bd : ∀ t, ∀ᵐ y ∂μ, ‖g t y‖ ≤ k t * (1 + ‖y‖) := fun t ↦
      (hbd t).mono fun y hy ↦ by
        by_cases hyb : y ∈ ball z r
        · simp only [g, indicator_of_mem hyb]
          exact (hy hyb).trans (le_mul_of_one_le_right (hk_nn t) (by linarith [norm_nonneg y]))
        · simp only [g, indicator_of_notMem hyb, norm_zero]
          exact mul_nonneg (hk_nn t) (by positivity)
    obtain ⟨σ, hσs, hσ_ac, hσ_der⟩ := exists_nonautonomous_filippov_solution
      hg_meas hk_nn (fun T hT ↦ hk_int s T hT) hg_bd z
    have hσ_cont : ContinuousWithinAt σ (Ici s) s := by
      have hAC1 : ContinuousOn σ (Icc s (s + 1)) :=
        uIcc_of_le (by linarith : s ≤ s + 1) ▸ (hσ_ac (s + 1) (by linarith)).continuousOn
      exact (hAC1 s ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp hσ_cont r hr
    refine ⟨min δ 1, σ, lt_min hδ zero_lt_one, hσs,
      { lt := by linarith [lt_min hδ zero_lt_one]
        mapsTo := fun t ht ↦ hcb_sub (ball_subset_closedBall (by
          rw [mem_ball, ← hσs]
          exact hδ_ball ht.1 (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, min_le_left δ 1])))
        ac := fun b hsb hb ↦ (hσ_ac (s + min δ 1) (by linarith [lt_min hδ zero_lt_one])).mono
          (by
            rw [uIcc_of_le hsb, uIcc_of_le (by linarith [lt_min hδ zero_lt_one])]
            exact Icc_subset_Icc_right hb.le)
        ae_deriv := by
          have hsub : Ico s (s + min δ 1) ⊆ Ici s := fun t ht ↦ ht.1
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hσ_der,
            ae_restrict_mem measurableSet_Ico] with t ⟨v, hd, hv⟩ ht
          have hmem_ball : σ t ∈ ball z r := by
            rw [mem_ball, ← hσs]
            exact hδ_ball ht.1 (by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
              linarith [ht.2, min_le_left δ 1])
          have h_eq_nhds : g t =ᶠ[𝓝 (σ t)] f t := by
            filter_upwards [isOpen_ball.mem_nhds hmem_ball] with y hy
            simp [g, indicator_of_mem hy]
          exact ⟨v, hd, by simpa [nonautonomousFilippovSet, filippovSet_congr_nhds h_eq_nhds]
            using hv⟩ }⟩
  -- Define the partial order of local forward solutions starting at `(t₀, x₀)`.
  let Sol : Type _ :=
    {p : WithTop ℝ × (ℝ → E) //
      (t₀ : WithTop ℝ) < p.1 ∧ p.2 t₀ = x₀ ∧
      (∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < p.1 → p.2 t ∈ U) ∧
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < p.1 → AbsolutelyContinuousOnInterval p.2 t₀ b) ∧
      (∀ᵐ t ∂volume.restrict {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < p.1},
        ∃ v, HasDerivAt p.2 v t ∧ v ∈ nonautonomousFilippovSet μ f t (p.2 t))}
  let leSol : Sol → Sol → Prop := fun p q ↦
    p.1.1 ≤ q.1.1 ∧ ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < p.1.1 → p.1.2 t = q.1.2 t
  let : Preorder Sol :=
    { le := leSol
      le_refl := fun p ↦ ⟨le_rfl, fun _ _ _ ↦ rfl⟩
      le_trans := fun p q r hpq hqr ↦ ⟨hpq.1.trans hqr.1, fun t ht1 ht2 ↦
        (hpq.2 t ht1 ht2).trans (hqr.2 t ht1 (lt_of_lt_of_le ht2 hpq.1))⟩ }
  obtain ⟨δ₀, σ₀, hδ₀, hσ₀, hsol₀⟩ := h_local_ext t₀ x₀ hx₀
  let p₀ : Sol := ⟨(((t₀ + δ₀ : ℝ) : WithTop ℝ), σ₀),
    WithTop.coe_lt_coe.mpr (by linarith), hσ₀,
    fun t ht1 ht2 ↦ hsol₀.mapsTo t ⟨ht1, WithTop.coe_lt_coe.mp ht2⟩,
    fun b hb1 hb2 ↦ hsol₀.ac b hb1 (WithTop.coe_lt_coe.mp hb2),
    by
      have hset : {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < ((t₀ + δ₀ : ℝ) : WithTop ℝ)} =
          Ico t₀ (t₀ + δ₀) := by
        ext t; simp only [mem_ofPred_eq, mem_Ico, WithTop.coe_lt_coe]
      simpa only [hset] using hsol₀.ae_deriv⟩
  have h_chain : ∀ c : Set Sol, IsChain (· ≤ ·) c → ∃ ub : Sol, ∀ p ∈ c, p ≤ ub := by
    intro c hc
    by_cases hc_ne : c.Nonempty
    · let T_ub : WithTop ℝ := sSup ((fun p : Sol ↦ p.1.1) '' c)
      obtain ⟨p₁, hp₁⟩ := hc_ne
      have hp₁_le : p₁.1.1 ≤ T_ub := le_csSup (OrderTop.bddAbove _) ⟨p₁, hp₁, rfl⟩
      have hT_gt : (t₀ : WithTop ℝ) < T_ub := lt_of_lt_of_le p₁.2.1 hp₁_le
      have h_pick : ∀ t : ℝ, (t : WithTop ℝ) < T_ub → ∃ p ∈ c, (t : WithTop ℝ) < p.1.1 := by
        intro t ht
        by_contra hnot; push Not at hnot
        have : T_ub ≤ (t : WithTop ℝ) :=
          csSup_le ⟨p₁.1.1, p₁, hp₁, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hnot p hp)
        exact not_lt_of_ge this ht
      let γ_ub : ℝ → E := fun t ↦
        if h : t₀ ≤ t ∧ (t : WithTop ℝ) < T_ub then
          (h_pick t h.2).choose.1.2 t
        else x₀
      have h_agree : ∀ p ∈ c, ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < p.1.1 →
          γ_ub t = p.1.2 t := by
        intro p hp t ht1 ht2
        have hlt_ub : (t : WithTop ℝ) < T_ub :=
          lt_of_lt_of_le ht2 (le_csSup (OrderTop.bddAbove _) ⟨p, hp, rfl⟩)
        dsimp only [γ_ub]
        rw [dite_eq_left ⟨ht1, hlt_ub⟩]
        let q := (h_pick t hlt_ub).choose
        have hq_mem : q ∈ c := (h_pick t hlt_ub).choose_spec.1
        have hq_lt : (t : WithTop ℝ) < q.1.1 := (h_pick t hlt_ub).choose_spec.2
        rcases eq_or_ne q p with rfl | hne
        · rfl
        · rcases hc hq_mem hp hne with hqp | hpq
          · exact hqp.2 t ht1 hq_lt
          · exact (hpq.2 t ht1 ht2).symm
      have hγ_init : γ_ub t₀ = x₀ := (h_agree p₁ hp₁ t₀ le_rfl p₁.2.1).trans p₁.2.2.1
      have hγ_maps : ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T_ub → γ_ub t ∈ U := fun t ht1 ht2 ↦ by
        obtain ⟨p, hp, hpt⟩ := h_pick t ht2
        rw [h_agree p hp t ht1 hpt]; exact p.2.2.2.1 t ht1 hpt
      have hγ_ac : ∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T_ub →
          AbsolutelyContinuousOnInterval γ_ub t₀ b := fun b hb1 hb2 ↦ by
        obtain ⟨p, hp, hpb⟩ := h_pick b hb2
        exact (p.2.2.2.2.1 b hb1 hpb).congr fun t ht ↦ by
          rw [uIcc_of_le hb1] at ht
          exact (h_agree p hp t ht.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hpb)).symm
      have hγ_der : ∀ᵐ t ∂volume.restrict {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_ub},
          ∃ v, HasDerivAt γ_ub v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ_ub t) := by
        let S := {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_ub}
        let bn : ℕ → ℝ := fun n ↦
          if htop : T_ub = ⊤ then t₀ + (n : ℝ) + 1
          else WithTop.untop T_ub htop - 1 / ((n : ℝ) + 1)
        have h_each : ∀ n : ℕ, ∃ p ∈ c,
            (∀ t : ℝ, t₀ ≤ t → t ≤ bn n → (t : WithTop ℝ) < p.1.1) := by
          intro n
          by_cases htop : T_ub = ⊤
          · have hbn : bn n = t₀ + (n : ℝ) + 1 := by simp [bn, htop]
            obtain ⟨p, hp, hlt⟩ := h_pick (bn n) (by rw [htop]; exact WithTop.coe_lt_top _)
            exact ⟨p, hp, fun t _ ht2 ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht2) hlt⟩
          · let r := WithTop.untop T_ub htop
            have hr_eq : (r : WithTop ℝ) = T_ub := WithTop.coe_untop T_ub htop
            have hbn : bn n = r - 1 / ((n : ℝ) + 1) := by simp [bn, htop, r]
            have hlt_r : (bn n : WithTop ℝ) < T_ub := by
              rw [hbn, ← hr_eq]
              have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              exact WithTop.coe_lt_coe.mpr (by linarith)
            obtain ⟨p, hp, hlt⟩ := h_pick (bn n) hlt_r
            exact ⟨p, hp, fun t _ ht2 ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht2) hlt⟩
        choose pseq hpseq_mem hpseq_cov using h_each
        have h_cell : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t₀ (bn n)),
            ∃ v, HasDerivAt γ_ub v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ_ub t) := by
          intro n
          have hsub : Ioo t₀ (bn n) ⊆ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (pseq n).1.1} :=
            fun t ht ↦ ⟨ht.1.le, hpseq_cov n t ht.1.le ht.2.le⟩
          have hd := ae_restrict_of_ae_restrict_of_subset hsub (pseq n).2.2.2.2.2
          filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ⟨v, hdv, hv⟩ ht
          have heq_t : γ_ub t = (pseq n).1.2 t :=
            h_agree (pseq n) (hpseq_mem n) t ht.1.le (hsub ht).2
          refine ⟨v, hdv.congr_of_eventuallyEq ?_, by rwa [heq_t]⟩
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact h_agree (pseq n) (hpseq_mem n) s hs.1.le (hsub hs).2
        have h_cover : S \ {t₀} ⊆ ⋃ n : ℕ, Ioo t₀ (bn n) := by
          rintro t ⟨⟨ht1, ht2⟩, hne⟩
          have ht_gt : t₀ < t := lt_of_le_of_ne ht1 (Ne.symm hne)
          by_cases htop : T_ub = ⊤
          · obtain ⟨n, hn⟩ := exists_nat_gt (t - t₀)
            exact mem_iUnion.mpr ⟨n, ht_gt, by dsimp only [bn]; simp [htop]; linarith⟩
          · let r := WithTop.untop T_ub htop
            have hr_eq : (r : WithTop ℝ) = T_ub := WithTop.coe_untop T_ub htop
            have ht_r : t < r := WithTop.coe_lt_coe.mp (hr_eq ▸ ht2)
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht_r)
            have hbn_eq : bn n = r - 1 / ((n : ℝ) + 1) := by simp [bn, htop, r]
            exact mem_iUnion.mpr ⟨n, ht_gt, by rw [hbn_eq]; linarith⟩
        have hS_ioo : ∀ᵐ t ∂volume.restrict (⋃ n : ℕ, Ioo t₀ (bn n)),
            ∃ v, HasDerivAt γ_ub v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ_ub t) :=
          (ae_restrict_iUnion_iff _ _).mpr h_cell
        have hS_diff : ∀ᵐ t ∂volume.restrict (S \ {t₀}),
            ∃ v, HasDerivAt γ_ub v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ_ub t) :=
          ae_restrict_of_ae_restrict_of_subset h_cover hS_ioo
        have hS_ae : S \ {t₀} =ᵐ[volume] S := sdiff_null_ae_eq_self (measure_singleton t₀)
        rw [← Measure.restrict_congr_set hS_ae]
        exact hS_diff
      refine ⟨⟨(T_ub, γ_ub), hT_gt, hγ_init, hγ_maps, hγ_ac, hγ_der⟩, fun p hp ↦ ?_⟩
      change leSol p ⟨(T_ub, γ_ub), hT_gt, hγ_init, hγ_maps, hγ_ac, hγ_der⟩
      exact ⟨le_csSup (OrderTop.bddAbove _) ⟨p, hp, rfl⟩,
        fun t ht1 ht2 ↦ (h_agree p hp t ht1 ht2).symm⟩
    · exact ⟨p₀, fun p hp ↦ (hc_ne ⟨p, hp⟩).elim⟩
  obtain ⟨m, hm_max⟩ := zorn_le h_chain
  refine ⟨m.1.1, m.1.2, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2, ?_⟩
  intro T_fin hT_eq K hKU hK_comp
  by_contra hstay
  push Not at hstay
  have ht0_lt_T : t₀ < T_fin := WithTop.coe_lt_coe.mp (hT_eq ▸ m.2.1)
  -- Cover compact `K` by finitely many balls carrying `L¹` bounds `k_i`.
  choose r_pt hr_pt hcb_pt k_pt hk_pt_nn hk_pt_int hbd_pt using fun x (hx : x ∈ K) ↦
    hloc x (hKU hx)
  obtain ⟨F_fin, hF_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : K ↦ ball x.1 (r_pt x.1 x.2)) (fun _ ↦ isOpen_ball) (fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pt x hx)⟩)
  let k_K : ℝ → ℝ := fun t ↦ ∑ i ∈ F_fin, k_pt i.1 i.2 t
  have hk_K_int : IntegrableOn k_K (Icc t₀ T_fin) :=
    integrable_finsetSum _ fun i _ ↦ hk_pt_int i.1 i.2 t₀ T_fin ht0_lt_T.le
  have hk_K_nn : ∀ t, 0 ≤ k_K t := fun t ↦ Finset.sum_nonneg fun i _ ↦ hk_pt_nn i.1 i.2 t
  have h_bound_K : ∀ t, ∀ x ∈ K, ∀ v ∈ nonautonomousFilippovSet μ f t x, ‖v‖ ≤ k_K t := by
    intro t x hx v hv
    obtain ⟨i, hi_F, hxi⟩ := mem_iUnion₂.mp (hF_cov hx)
    have hδ : 0 < r_pt i.1 i.2 - dist x i.1 := sub_pos.mpr (mem_ball.mp hxi)
    have hsub : ∀ᵐ y ∂μ, y ∈ ball x (r_pt i.1 i.2 - dist x i.1) → ‖f t y‖ ≤ k_pt i.1 i.2 t :=
      (hbd_pt i.1 i.2 t).mono fun y hy hyb ↦ hy (by
        rw [mem_ball]
        calc dist y i.1 ≤ dist y x + dist x i.1 := dist_triangle y x i.1
          _ < (r_pt i.1 i.2 - dist x i.1) + dist x i.1 := by linarith [mem_ball.mp hyb]
          _ = r_pt i.1 i.2 := sub_add_cancel _ _)
    have hvn : ‖v‖ ≤ k_pt i.1 i.2 t := by
      simpa [mem_closedBall, dist_zero_right] using
        filippovSet_subset_closedBall_of_ae_local_bound hδ hsub hv
    exact hvn.trans (Finset.single_le_sum (fun j _ ↦ hk_pt_nn j.1 j.2 t) hi_F)
  -- Uniform continuity on `[t₀, T_fin)` gives a left limit `x* ∈ K ⊆ U`.
  have h_dist_le : ∀ s ∈ Ico t₀ T_fin, ∀ t ∈ Ico t₀ T_fin, s ≤ t →
      ‖m.1.2 t - m.1.2 s‖ ≤ ∫ u in s..t, k_K u := by
    intro s hs t ht hst
    have h_ac_st : AbsolutelyContinuousOnInterval m.1.2 s t :=
      (m.2.2.2.2.1 t ht.1 (hT_eq ▸ WithTop.coe_lt_coe.mpr ht.2)).mono (by
        rw [uIcc_of_le hst, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hs.1)
    have h_int_st : IntegrableOn k_K (Icc s t) :=
      hk_K_int.mono_set (Icc_subset_Icc hs.1 ht.2.le)
    have h_ae_st : ∀ᵐ u ∂volume.restrict (Icc s t),
        ∃ v, HasDerivAt m.1.2 v u ∧ v ∈ nonautonomousFilippovSet μ f u (m.1.2 u) := by
      have hsub : Ico s t ⊆ {u : ℝ | t₀ ≤ u ∧ (u : WithTop ℝ) < m.1.1} :=
        fun u hu ↦ ⟨hs.1.trans hu.1, hT_eq ▸ WithTop.coe_lt_coe.mpr (hu.2.trans ht.2)⟩
      have h_ico := ae_restrict_of_ae_restrict_of_subset hsub m.2.2.2.2.2
      rwa [Measure.restrict_congr_set Ico_ae_eq_Icc] at h_ico
    -- By the Lipschitz bound on primitives of `‖m'‖ ≤ k_K`.
    have h_f_ac : AbsolutelyContinuousOnInterval (fun r ↦ ∫ u in s..r, k_K u) s t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr h_int_st)
        |>.absolutelyContinuousOnInterval_intervalIntegral_banach (c := s) left_mem_uIcc
    have h_bound_norm : ∀ r ∈ Icc s t, ‖m.1.2 r - m.1.2 s‖ ≤ ∫ u in s..r, k_K u := by
      have h_neg : ∀ u ∈ Icc s t, True := fun _ _ ↦ trivial
      -- Standard FTC inequality using `ContinuousLinearMap` duality (Hahn-Banach).
      intro r hr
      by_cases h0 : m.1.2 r - m.1.2 s = 0
      · rw [h0, norm_zero, intervalIntegral.integral_of_le hr.1]
        exact integral_nonneg fun u ↦ hk_K_nn u
      · obtain ⟨p, hp_norm, hp_val⟩ := exists_dual_vector ℝ (m.1.2 r - m.1.2 s)
          (norm_ne_zero_iff.mpr h0)
        let φ : ℝ → ℝ := fun u ↦ (∫ τ in s..u, k_K τ) - p (m.1.2 u)
        have hφ_ac : AbsolutelyContinuousOnInterval φ s r :=
          (h_f_ac.mono (by
            rw [uIcc_of_le hr.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hr.2)).sub
            (p.lipschitzWith.comp_absolutelyContinuousOnInterval
              (h_ac_st.mono (by
                rw [uIcc_of_le hr.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hr.2)))
        have hφ_der : ∀ᵐ u ∂volume.restrict (Ioc s r), 0 ≤ deriv φ u := by
          have h_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (h_int_st.mono_set (Icc_subset_Icc_right hr.2))
          have hd_k := h_ii.ae_hasDerivAt_integral
          have h_ae_r := ae_restrict_of_ae_restrict_of_subset
            (show Ioc s r ⊆ Icc s t from fun u hu ↦ ⟨hu.1.le, hu.2.trans hr.2⟩) h_ae_st
          filter_upwards [h_ae_r,
            ae_restrict_of_ae_restrict_of_subset
              (show Ioc s r ⊆ uIcc s r from fun u hu ↦ by
                rw [uIcc_of_le hr.1]; exact ⟨hu.1.le, hu.2⟩)
              (ae_restrict_iff' measurableSet_uIcc |>.mpr hd_k),
            ae_restrict_mem measurableSet_Ioc]
            with u ⟨v, hdv, hv⟩ hdk hu
          have hφ_d : HasDerivAt φ (k_K u - p v) u :=
            (hdk s left_mem_uIcc).sub (p.hasFDerivAt.comp_hasDerivAt u hdv)
          rw [hφ_d.deriv]
          have hu_ico : u ∈ Ico t₀ T_fin := ⟨hs.1.trans hu.1.le, (hu.2.trans hr.2).trans_lt ht.2⟩
          have hvn : ‖v‖ ≤ k_K u := h_bound_K u (m.1.2 u) (hstay u hu_ico) v hv
          have hpv : p v ≤ ‖v‖ :=
            (le_abs_self _).trans ((p.le_opNorm v).trans (by rw [hp_norm, one_mul]))
          linarith
        have h_mono : φ s ≤ φ r := by
          have h_int_nn : 0 ≤ ∫ u in s..r, deriv φ u := by
            rw [intervalIntegral.integral_of_le hr.1]
            exact integral_nonneg_of_ae hφ_der
          rw [hφ_ac.integral_deriv_eq_sub] at h_int_nn
          linarith
        dsimp only [φ] at h_mono
        rw [intervalIntegral.integral_same, zero_sub] at h_mono
        have h_eq : p (m.1.2 r) - p (m.1.2 s) = ‖m.1.2 r - m.1.2 s‖ := by
          rw [← map_sub]; simpa only [RCLike.ofReal_real_eq_id, id_eq] using hp_val
        linarith
    exact h_bound_norm t ⟨hst, le_rfl⟩
  let Φ : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, k_K u
  have hΦ_cont : ContinuousWithinAt Φ (Icc t₀ T_fin) T_fin := by
    have h_ii : IntervalIntegrable k_K volume t₀ T_fin :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht0_lt_T.le).mpr hk_K_int
    have h_ac_Φ := h_ii.absolutelyContinuousOnInterval_intervalIntegral_banach
      (c := t₀) left_mem_uIcc
    exact (uIcc_of_le ht0_lt_T.le ▸ h_ac_Φ.continuousOn) T_fin ⟨ht0_lt_T.le, le_rfl⟩
  have hΦ_lt : Tendsto Φ (𝓝[<] T_fin) (𝓝 (Φ T_fin)) :=
    hΦ_cont.tendsto.mono_left (le_inf nhdsWithin_le_nhds (by
      rw [le_principal_iff]
      filter_upwards [Ioo_mem_nhdsLT ht0_lt_T] with t ht
      exact ⟨ht.1.le, ht.2.le⟩))
  -- Cauchy sequence along `t_n → T_fin⁻` converges to `x* ∈ K ⊆ U`.
  let tseq : ℕ → ℝ := fun n ↦ max t₀ (T_fin - 1 / ((n : ℝ) + 1))
  have htseq_mem : ∀ n, tseq n ∈ Ico t₀ T_fin := fun n ↦ by
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨le_max_left _ _, max_lt ht0_lt_T (by linarith)⟩
  have htseq_lim : Tendsto tseq atTop (𝓝[<] T_fin) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (htseq_mem n).2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ T_fin - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ T_fin) ?_ tendsto_const_nhds
      (Eventually.of_forall fun n ↦ le_max_right _ _)
      (Eventually.of_forall fun n ↦ (htseq_mem n).2.le)
    have h0 : Tendsto (fun n : ℕ ↦ T_fin - 1 / ((n : ℝ) + 1)) atTop (𝓝 (T_fin - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at h0
  have h_cauchy : CauchySeq (fun n ↦ m.1.2 (tseq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hΦ_c : CauchySeq (fun n ↦ Φ (tseq n)) := (hΦ_lt.comp htseq_lim).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hΦ_c ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have h_diff := hN i hi j hj
    rw [Real.dist_eq] at h_diff
    rcases le_total (tseq i) (tseq j) with hle | hle
    · rw [dist_eq_norm, norm_sub_rev]
      have h1 := h_dist_le (tseq i) (htseq_mem i) (tseq j) (htseq_mem j) hle
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (htseq_mem i).1).mpr
          (hk_K_int.mono_set (Icc_subset_Icc_right (htseq_mem i).2.le)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
          (hk_K_int.mono_set (Icc_subset_Icc (htseq_mem i).1 (htseq_mem j).2.le)))
      have h_sub : ∫ u in tseq i..tseq j, k_K u = Φ (tseq j) - Φ (tseq i) := eq_sub_of_add_eq' h_add
      rw [h_sub] at h1
      exact h1.trans_lt (by linarith [(abs_lt.mp h_diff).1])
    · rw [dist_eq_norm]
      have h1 := h_dist_le (tseq j) (htseq_mem j) (tseq i) (htseq_mem i) hle
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (htseq_mem j).1).mpr
          (hk_K_int.mono_set (Icc_subset_Icc_right (htseq_mem j).2.le)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
          (hk_K_int.mono_set (Icc_subset_Icc (htseq_mem j).1 (htseq_mem i).2.le)))
      have h_sub : ∫ u in tseq j..tseq i, k_K u = Φ (tseq i) - Φ (tseq j) := eq_sub_of_add_eq' h_add
      rw [h_sub] at h1
      exact h1.trans_lt (by linarith [(abs_lt.mp h_diff).2])
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hx_K : x_star ∈ K := hK_comp.isClosed.mem_of_tendsto hx_lim
    (Eventually.of_forall fun n ↦ hstay (tseq n) (htseq_mem n))
  -- Extend `m` past `T_fin` using local existence from `(T_fin, x_star)`.
  obtain ⟨δ, σ, hδ, hσT, hsol_ext⟩ := h_local_ext T_fin x_star (hKU hx_K)
  let γ_ext : ℝ → E := fun t ↦ if t < T_fin then m.1.2 t else σ t
  have hm_lim : Tendsto m.1.2 (𝓝[<] T_fin) (𝓝 x_star) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hη_Φ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hΦ_lt (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hη
    let n₀ := max N N₂
    refine ⟨min η (T_fin - tseq n₀), lt_min hη (sub_pos.mpr (htseq_mem n₀).2), fun t ht hdt ↦ ?_⟩
    have ht_lt : t < T_fin := mem_Iio.mp ht
    have ht_ge : tseq n₀ ≤ t := by
      have : T_fin - t < T_fin - tseq n₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at hdt
        linarith [min_le_right η (T_fin - tseq n₀)]
      linarith
    have h1 := h_dist_le (tseq n₀) (htseq_mem n₀) t ⟨(htseq_mem n₀).1.trans ht_ge, ht_lt⟩ ht_ge
    have h_add := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (htseq_mem n₀).1).mpr
        (hk_K_int.mono_set (Icc_subset_Icc_right (htseq_mem n₀).2.le)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_ge).mpr
        (hk_K_int.mono_set (Icc_subset_Icc (htseq_mem n₀).1 ht_lt.le)))
    have h_sub : ∫ u in tseq n₀..t, k_K u = Φ t - Φ (tseq n₀) := eq_sub_of_add_eq' h_add
    rw [h_sub] at h1
    have hΦ1 := hη_Φ ht (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at hdt ⊢
      exact hdt.trans_le (min_le_left _ _))
    have hΦ2 := hη_Φ (htseq_mem n₀).2 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (htseq_mem n₀).2)]
      have h1_le : T_fin - 1 / ((n₀ : ℝ) + 1) ≤ tseq n₀ := le_max_right _ _
      have h1_lt : 1 / ((n₀ : ℝ) + 1) < η := (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right N N₂) 1)).trans_lt hN₂
      linarith)
    have h2 : dist (m.1.2 (tseq n₀)) x_star < ε / 2 := hN n₀ (le_max_left _ _)
    have h_d1 : dist (m.1.2 t) (m.1.2 (tseq n₀)) < ε / 2 := by
      rw [dist_eq_norm]
      have h_f1 : |Φ t - Φ T_fin| < ε / 2 := by rwa [Real.dist_eq] at hΦ1
      have h_f2 : |Φ (tseq n₀) - Φ T_fin| < ε / 2 := by rwa [Real.dist_eq] at hΦ2
      have h_nn_sub : 0 ≤ Φ t - Φ (tseq n₀) := by
        rw [← h_sub, intervalIntegral.integral_of_le ht_ge]
        exact integral_nonneg fun u ↦ hk_K_nn u
      have h_mono_t : Φ t ≤ Φ T_fin := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ((htseq_mem n₀).1.trans ht_ge)).mpr
            (hk_K_int.mono_set (Icc_subset_Icc_right ht_lt.le)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_lt.le).mpr
            (hk_K_int.mono_set (Icc_subset_Icc ((htseq_mem n₀).1.trans ht_ge) le_rfl)))
        have h_nn : 0 ≤ ∫ u in t..T_fin, k_K u := by
          rw [intervalIntegral.integral_of_le ht_lt.le]
          exact integral_nonneg fun u ↦ hk_K_nn u
        linarith
      linarith [(abs_lt.mp h_f2).1]
    calc dist (m.1.2 t) x_star ≤ dist (m.1.2 t) (m.1.2 (tseq n₀)) +
            dist (m.1.2 (tseq n₀)) x_star := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h_d1 h2
      _ = ε := add_halves ε
  have hγ_ext_ac : ∀ b : ℝ, t₀ ≤ b → b < T_fin + δ →
      AbsolutelyContinuousOnInterval γ_ext t₀ b := by
    intro b hb1 hb2
    by_cases hle : b < T_fin
    · exact (m.2.2.2.2.1 b hb1 (hT_eq ▸ WithTop.coe_lt_coe.mpr hle)).congr fun t ht ↦ by
        rw [uIcc_of_le hb1] at ht; simp [γ_ext, ht.2.trans_lt hle]
    · push Not at hle
      have h_ii_Φ : IntervalIntegrable k_K volume t₀ T_fin :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht0_lt_T.le).mpr hk_K_int
      have h_Φ_ac : AbsolutelyContinuousOnInterval Φ t₀ T_fin :=
        h_ii_Φ.absolutelyContinuousOnInterval_intervalIntegral_banach (c := t₀) left_mem_uIcc
      have h_left_ac : AbsolutelyContinuousOnInterval γ_ext t₀ T_fin := by
        refine AbsolutelyContinuousOnInterval.of_dist_le h_Φ_ac fun s hs t ht ↦ ?_
        rw [uIcc_of_le ht0_lt_T.le] at hs ht
        have h_mono_case : ∀ u ∈ Icc t₀ T_fin, ∀ v ∈ Icc t₀ T_fin, u ≤ v →
            ‖γ_ext v - γ_ext u‖ ≤ Φ v - Φ u := fun u hu v hv huv ↦ by
          rcases eq_or_lt_of_le hv.2 with hv_eq | hv_lt
          · rcases eq_or_lt_of_le hu.2 with hu_eq | hu_lt
            · rw [hu_eq, hv_eq, sub_self, norm_zero, sub_self]
            · have h_ev : ∀ᶠ w in 𝓝[<] T_fin, ‖m.1.2 w - m.1.2 u‖ ≤ Φ w - Φ u := by
                filter_upwards [Ioo_mem_nhdsLT hu_lt] with w hw
                have h1 := h_dist_le u ⟨hu.1, hu_lt⟩ w ⟨hu.1.trans hw.1.le, hw.2⟩ hw.1.le
                have h_add := intervalIntegral.integral_add_adjacent_intervals
                  ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
                    (hk_K_int.mono_set (Icc_subset_Icc_right hu_lt.le)))
                  ((intervalIntegrable_iff_integrableOn_Icc_of_le hw.1.le).mpr
                    (hk_K_int.mono_set (Icc_subset_Icc hu.1 hw.2.le)))
                have h_sub : ∫ τ in u..w, k_K τ = Φ w - Φ u := eq_sub_of_add_eq' h_add
                rwa [h_sub] at h1
              have h_lhs : Tendsto (fun w ↦ ‖m.1.2 w - m.1.2 u‖) (𝓝[<] T_fin)
                  (𝓝 ‖x_star - m.1.2 u‖) := (hm_lim.sub_const _).norm
              have h_rhs : Tendsto (fun w ↦ Φ w - Φ u) (𝓝[<] T_fin) (𝓝 (Φ T_fin - Φ u)) :=
                hΦ_lt.sub_const _
              rw [hv_eq]
              simpa [γ_ext, hu_lt, hσT] using le_of_tendsto_of_tendsto h_lhs h_rhs h_ev
          · have hu_lt : u < T_fin := huv.trans_lt hv_lt
            have h1 := h_dist_le u ⟨hu.1, hu_lt⟩ v ⟨hv.1, hv_lt⟩ huv
            have h_add := intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
                (hk_K_int.mono_set (Icc_subset_Icc_right hu_lt.le)))
              ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
                (hk_K_int.mono_set (Icc_subset_Icc hu.1 hv_lt.le)))
            have h_sub : ∫ τ in u..v, k_K τ = Φ v - Φ u := eq_sub_of_add_eq' h_add
            rw [h_sub] at h1
            simpa [γ_ext, hu_lt, hv_lt] using h1
        have hΦ_mono : ∀ u v, t₀ ≤ u → u ≤ v → v ≤ T_fin → Φ u ≤ Φ v := fun u v h1 h2 h3 ↦ by
          have h_add := intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le h1).mpr
              (hk_K_int.mono_set (Icc_subset_Icc_right (h2.trans h3))))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le h2).mpr
              (hk_K_int.mono_set (Icc_subset_Icc h1 h3)))
          have h_nn : 0 ≤ ∫ τ in u..v, k_K τ := by
            rw [intervalIntegral.integral_of_le h2]
            exact integral_nonneg fun τ ↦ hk_K_nn τ
          linarith
        rcases le_total s t with hst | hts
        · rw [dist_eq_norm, norm_sub_rev, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr (hΦ_mono s t hs.1 hst ht.2)), neg_sub]
          exact h_mono_case s hs t ht hst
        · rw [dist_eq_norm, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (hΦ_mono t s ht.1 hts hs.2))]
          exact h_mono_case t ht s hs hts
      have h_right_ac : AbsolutelyContinuousOnInterval γ_ext T_fin b :=
        ((hsol_ext.ac b hle hb2).congr fun t ht ↦ by
          rw [uIcc_of_le hle] at ht
          rcases eq_or_lt_of_le ht.1 with rfl | hgt
          · simp [γ_ext, hσT]
          · simp [γ_ext, not_lt_of_gt hgt])
      exact ac_glue ht0_lt_T.le hle h_left_ac h_right_ac
  let p_ext : Sol := ⟨(((T_fin + δ : ℝ) : WithTop ℝ), γ_ext),
    WithTop.coe_lt_coe.mpr (by linarith),
    by simp [γ_ext, ht0_lt_T, m.2.2.1],
    fun t ht1 ht2 ↦ by
      by_cases hlt : t < T_fin
      · simp only [γ_ext, hlt, ↓reduceIte]
        exact m.2.2.2.1 t ht1 (hT_eq ▸ WithTop.coe_lt_coe.mpr hlt)
      · simp only [γ_ext, hlt, ↓reduceIte]
        exact hsol_ext.mapsTo t ⟨le_of_not_gt hlt, WithTop.coe_lt_coe.mp ht2⟩,
    fun b hb1 hb2 ↦ hγ_ext_ac b hb1 (WithTop.coe_lt_coe.mp hb2),
    by
      have hset : {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < ((T_fin + δ : ℝ) : WithTop ℝ)} =
          Ico t₀ T_fin ∪ Ico T_fin (T_fin + δ) := by
        ext t; simp only [mem_ofPred_eq, WithTop.coe_lt_coe, mem_union, mem_Ico]; constructor
        · rintro ⟨h1, h2⟩
          by_cases h : t < T_fin
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨by linarith, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [hset, ae_restrict_union_iff]
      refine ⟨?_, ?_⟩
      · have hsub : Ico t₀ T_fin ⊆ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < m.1.1} := by
          intro t ht; rw [hT_eq]; exact ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub m.2.2.2.2.2,
          ae_restrict_mem measurableSet_Ico] with t ⟨v, hdv, hv⟩ ht
        refine ⟨v, hdv.congr_of_eventuallyEq ?_, by
          dsimp only [γ_ext]; rw [ite_eq_left ht.2]; exact hv⟩
        filter_upwards [Iio_mem_nhds ht.2] with s hs; simp [γ_ext, mem_Iio.mp hs]
      · have hne : ∀ᵐ t : ℝ, t ≠ T_fin := by simp [ae_iff, measure_singleton]
        filter_upwards [hsol_ext.ae_deriv, ae_restrict_mem measurableSet_Ico,
          ae_restrict_of_ae hne] with t ⟨v, hdv, hv⟩ ht hne_t
        have hgt : T_fin < t := lt_of_le_of_ne ht.1 (Ne.symm hne_t)
        refine ⟨v, hdv.congr_of_eventuallyEq ?_, by simpa [γ_ext, not_lt_of_gt hgt] using hv⟩
        filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [γ_ext, not_lt_of_gt hs]⟩
  have hm_le : m ≤ p_ext := by
    change leSol m p_ext
    refine ⟨by rw [hT_eq]; exact WithTop.coe_le_coe.mpr (by linarith), fun t _ ht ↦ ?_⟩
    rw [hT_eq] at ht; change m.1.2 t = γ_ext t; dsimp only [γ_ext]
    rw [ite_eq_left (WithTop.coe_lt_coe.mp ht)]
  have : T_fin + δ ≤ T_fin := WithTop.coe_le_coe.mp (hT_eq ▸ (hm_max hm_le).1)
  linarith

/-- **Global nonautonomous Filippov existence in separable real Hilbert spaces** ([filippov1988]).
Under `IsCaratheodoryInclusionOn` for `nonautonomousFilippovSet μ f`, yields an actual global
forward AC Filippov solution with exponential `L¹`-Grönwall envelope. -/
@[main_result, cite filippov1988
  "Chapter 2, Section 7, Hilbert-space Filippov existence"]
theorem exists_hilbert_filippov_solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} {a : ℝ} {f : ℝ → H → H} {k : ℝ → ℝ}
    (hF : ∀ T ≥ a, IsCaratheodoryInclusionOn a T (nonautonomousFilippovSet μ f) k)
    (x₀ : H) :
    ∃ γ : ℝ → H, γ a = x₀ ∧
      (∀ T ≥ a, AbsolutelyContinuousOnInterval γ a T) ∧
      (∀ t ≥ a, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s)) ∧
      ∀ᵐ t ∂volume.restrict (Ici a),
        ∃ v, HasDerivAt γ v t ∧ v ∈ nonautonomousFilippovSet μ f t (γ t) :=
  exists_global_hilbert_measurable_inclusion_solution hF x₀

end GlobalAndMaximalFilippov

end ODE
