/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCeti/MeasureTheory/MeasurableSpace/Selection.lean,
commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0 (see [tauceti2026]).
Changes: existing correspondence namespace, named Effros measurability predicate,
Lean/mathlib v4.34.1 imports and compatibility, and provenance annotations.
-/

module

public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Measurable selections of closed-valued correspondences

Kuratowski–Ryll-Nardzewski constructs an everywhere measurable selector on an arbitrary
measurable source and a Polish Borel target. The target need not be compact, bounded, or
finite-dimensional. Effros measurability is the measurability of hitting each open target set.
The dense-sequence proof is ported from [tauceti2026].
-/

@[expose] public section

noncomputable section

open Set Filter Metric Topology

namespace OptimizationDynamics.Correspondence

variable {Z X : Type*}

/-- Effros measurability: the parameters whose fiber meets any fixed open target set form a
measurable set. This uses the given source sigma-algebra, without completing it. -/
def IsEffrosMeasurable [MeasurableSpace Z] [TopologicalSpace X] (M : Z → Set X) : Prop :=
  ∀ U, IsOpen U → MeasurableSet {z | (M z ∩ U).Nonempty}

/-- A constant correspondence is Effros measurable for every measurable source. -/
theorem isEffrosMeasurable_const [MeasurableSpace Z] [TopologicalSpace X] (C : Set X) :
    IsEffrosMeasurable (fun _ : Z ↦ C) := by
  intro U _
  by_cases h : (C ∩ U).Nonempty <;> simp [h]

/-- Pulling a correspondence back by a measurable parameter map preserves Effros measurability. -/
theorem IsEffrosMeasurable.comp_measurable {W : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [TopologicalSpace X] {M : Z → Set X} {f : W → Z}
    (hM : IsEffrosMeasurable M) (hf : Measurable f) :
    IsEffrosMeasurable (fun w ↦ M (f w)) :=
  fun U hU ↦ hf (hM U hU)

/-- A measurable choice gives an Effros-measurable singleton correspondence. -/
theorem isEffrosMeasurable_singleton [MeasurableSpace Z] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : Z → X} (hf : Measurable f) :
    IsEffrosMeasurable (fun z ↦ {f z}) := by
  intro U hU
  have heq : {z | ({f z} ∩ U).Nonempty} = f ⁻¹' U := by
    ext z
    exact singleton_inter_nonempty
  rw [heq]
  exact hf hU.measurableSet

/-- Finite unions preserve Effros measurability without compactness assumptions. -/
theorem IsEffrosMeasurable.union [MeasurableSpace Z] [TopologicalSpace X]
    {M N : Z → Set X} (hM : IsEffrosMeasurable M) (hN : IsEffrosMeasurable N) :
    IsEffrosMeasurable (fun z ↦ M z ∪ N z) := by
  intro U hU
  have heq : {z | ((M z ∪ N z) ∩ U).Nonempty} =
      {z | (M z ∩ U).Nonempty} ∪ {z | (N z ∩ U).Nonempty} := by
    ext z
    simp only [union_inter_distrib_right, union_nonempty, mem_ofPred_eq, mem_union]
  rw [heq]
  exact (hM U hU).union (hN U hU)

/-- Lower hemicontinuity supplies Effros measurability when open source sets are measurable. -/
@[main_result, folklore]
theorem isEffrosMeasurable_of_lowerHemicontinuous [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [TopologicalSpace X] {M : Z → Set X}
    (hM : LowerHemicontinuous M) : IsEffrosMeasurable M :=
  fun U hU ↦ ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hM) U hU).measurableSet

section Selection

variable [MetricSpace X] {M : Z → Set X} {u : ℕ → X}

/-- The admissible indices at the first step of the selection: `k` is admissible at `z` when the
ball of radius `1` about `u k` meets `M z`. -/
private def selectionStartPred (M : Z → Set X) (u : ℕ → X) (z : Z) (k : ℕ) : Prop :=
  (M z ∩ ball (u k) 1).Nonempty

/-- The admissible indices at step `n + 1` of the selection, after the index `j` was chosen at
step `n`: the ball of radius `2⁻¹ ^ (n + 1)` about `u k` meets `M z` inside the ball of radius
`2⁻¹ ^ n` about `u j`. When that larger ball misses `M z`, every index is admissible, so that the
least admissible index always exists. -/
private def selectionStepPred (M : Z → Set X) (u : ℕ → X) (n j : ℕ) (z : Z) (k : ℕ) : Prop :=
  (M z ∩ (ball (u k) (2⁻¹ ^ (n + 1)) ∩ ball (u j) (2⁻¹ ^ n))).Nonempty ∨
    ¬(M z ∩ ball (u j) (2⁻¹ ^ n)).Nonempty

private theorem exists_selectionStartPred (hu : DenseRange u) (hne : ∀ z, (M z).Nonempty)
    (z : Z) : ∃ k, selectionStartPred M u z k := by
  obtain ⟨y, hy⟩ := hne z
  obtain ⟨k, hk⟩ := hu.exists_dist_lt y one_pos
  exact ⟨k, y, hy, mem_ball.2 hk⟩

private theorem exists_selectionStepPred (hu : DenseRange u) (n j : ℕ) (z : Z) :
    ∃ k, selectionStepPred M u n j z k := by
  by_cases h : (M z ∩ ball (u j) (2⁻¹ ^ n)).Nonempty
  · obtain ⟨y, hyM, hyj⟩ := h
    obtain ⟨k, hk⟩ := hu.exists_dist_lt y (pow_pos (inv_pos.2 two_pos) (n + 1))
    exact ⟨k, Or.inl ⟨y, hyM, mem_ball.2 hk, hyj⟩⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The index chosen at step `n` of the selection: at step `0` the least `k` whose unit ball about
`u k` meets `M z`, and at step `n + 1` the least admissible index after the previous choice. -/
private def selectionIndex (hu : DenseRange u) (hne : ∀ z, (M z).Nonempty) : ℕ → Z → ℕ
  | 0, z => Nat.find (exists_selectionStartPred hu hne z)
  | n + 1, z => Nat.find (exists_selectionStepPred (M := M) hu n (selectionIndex hu hne n z) z)

open Classical in
/-- The ball of radius `2⁻¹ ^ n` about the point chosen at step `n` meets `M z`. -/
private theorem selectionIndex_nonempty (hu : DenseRange u) (hne : ∀ z, (M z).Nonempty)
    (n : ℕ) (z : Z) : (M z ∩ ball (u (selectionIndex hu hne n z)) (2⁻¹ ^ n)).Nonempty := by
  induction n with
  | zero =>
    simpa [selectionIndex, selectionStartPred] using
      Nat.find_spec (exists_selectionStartPred hu hne z)
  | succ n ih =>
    have h := Nat.find_spec (exists_selectionStepPred (M := M) hu n (selectionIndex hu hne n z) z)
    rcases h with ⟨y, hyM, hy, -⟩ | h
    · exact ⟨y, hyM, hy⟩
    · exact absurd ih h

open Classical in
/-- Consecutive chosen points are within `2 / 2 ^ n` of each other. -/
private theorem dist_selectionIndex_succ_le (hu : DenseRange u) (hne : ∀ z, (M z).Nonempty)
    (n : ℕ) (z : Z) :
    dist (u (selectionIndex hu hne n z)) (u (selectionIndex hu hne (n + 1) z)) ≤
      4 / 2 / 2 ^ n := by
  have h := Nat.find_spec (exists_selectionStepPred (M := M) hu n (selectionIndex hu hne n z) z)
  rcases h with ⟨y, -, hy₁, hy₀⟩ | h
  · have hy₁' : dist y (u (selectionIndex hu hne (n + 1) z)) < 2⁻¹ ^ (n + 1) := hy₁
    have hy₀' := mem_ball.1 hy₀
    have htri := dist_triangle_left (u (selectionIndex hu hne n z))
      (u (selectionIndex hu hne (n + 1) z)) y
    have hpow : (2⁻¹ : ℝ) ^ (n + 1) + 2⁻¹ ^ n = 3 / 2 * (2 ^ n)⁻¹ := by
      rw [pow_succ, inv_pow]
      ring
    have hfour : (4 : ℝ) / 2 / 2 ^ n = 2 * (2 ^ n)⁻¹ := by ring
    have hpos : (0 : ℝ) < (2 ^ n)⁻¹ := by positivity
    linarith
  · exact absurd (selectionIndex_nonempty hu hne n z) h

variable [MeasurableSpace Z]

/-- The index chosen at every step depends measurably on the parameter. -/
private theorem measurable_selectionIndex (hu : DenseRange u) (hne : ∀ z, (M z).Nonempty)
    (hM : ∀ U, IsOpen U → MeasurableSet {z | (M z ∩ U).Nonempty}) (n : ℕ) :
    Measurable (selectionIndex hu hne n) := by
  classical
  induction n with
  | zero =>
    exact measurable_find (exists_selectionStartPred hu hne) fun k ↦ hM _ isOpen_ball
  | succ n ih =>
    have hstep : Measurable fun q : Z × ℕ ↦
        Nat.find (exists_selectionStepPred (M := M) hu n q.2 q.1) :=
      measurable_from_prod_countable_left fun j ↦
        measurable_find (exists_selectionStepPred hu n j) fun k ↦
          (hM _ (isOpen_ball.inter isOpen_ball)).union (hM _ isOpen_ball).compl
    exact hstep.comp (measurable_id.prodMk ih)

end Selection

/-- **The Kuratowski–Ryll-Nardzewski measurable selection theorem.** A map `M` from a measurable
space to the nonempty closed subsets of a Polish space, which is weakly measurable in the sense that
`{z | M z ∩ U ≠ ∅}` is measurable for every open `U`, has a measurable selection.
This differs from [tauceti2026] in naming the measurability predicate and using the existing
correspondence namespace. The full Polish-space and arbitrary measurable-source scope
is retained. -/
@[main_result, cite tauceti2026 (relation := adapted)]
theorem exists_measurable_forall_mem [MeasurableSpace Z] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {M : Z → Set X} (hclosed : ∀ z, IsClosed (M z))
    (hne : ∀ z, (M z).Nonempty)
    (hM : IsEffrosMeasurable M) :
    ∃ f : Z → X, Measurable f ∧ ∀ z, f z ∈ M z := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain hZ | hZ := isEmpty_or_nonempty Z
  · exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  have : Nonempty X := ⟨(hne (Classical.arbitrary Z)).some⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  -- the points chosen at the successive steps form a Cauchy sequence for every parameter
  set f : ℕ → Z → X := fun n z ↦ u (selectionIndex hu hne n z)
  have hcauchy (z : Z) : CauchySeq fun n ↦ f n z :=
    cauchySeq_of_le_geometric_two fun n ↦ dist_selectionIndex_succ_le hu hne n z
  have hlim (z : Z) : Tendsto (fun n ↦ f n z) atTop (𝓝 (limUnder atTop fun n ↦ f n z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy z))
  refine ⟨fun z ↦ limUnder atTop fun n ↦ f n z, ?_, fun z ↦ ?_⟩
  · exact measurable_of_tendsto_metrizable
      (fun n ↦ measurable_from_nat.comp (measurable_selectionIndex hu hne hM n))
      (tendsto_pi_nhds.2 hlim)
  · -- the limit is at distance `0` from the closed set `M z`
    rw [(hclosed z).mem_iff_infDist_zero (hne z)]
    refine le_antisymm ?_ infDist_nonneg
    have hle (n : ℕ) : infDist (f n z) (M z) ≤ 2⁻¹ ^ n := by
      obtain ⟨y, hyM, hy⟩ := selectionIndex_nonempty hu hne n z
      exact (infDist_le_dist_of_mem hyM).trans (by rw [dist_comm]; exact (mem_ball.1 hy).le)
    exact le_of_tendsto_of_tendsto ((continuous_infDist_pt _).continuousAt.tendsto.comp (hlim z))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall hle)

/-- **Measurable selection of minimizers.** Let `F z x` depend jointly continuously on a parameter
`z`, in a space whose open sets are measurable, and on `x` in a σ-compact Polish space.
The values lie in a preorder with a closed order relation. If `F z` attains its minimum for every
`z`, then a minimizer of `F z` can be chosen measurably in `z`. In particular, this applies when
`X` is locally compact. This differs from [tauceti2026] in its namespace;
attainment remains an explicit hypothesis in this general sigma-compact form. -/
@[main_result, cite tauceti2026 (relation := adapted)]
theorem exists_measurable_isMinOn_of_continuous [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [TopologicalSpace X] [PolishSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {β : Type*} [Preorder β] [TopologicalSpace β]
    [OrderClosedTopology β] {F : Z → X → β} (hF : Continuous (Function.uncurry F))
    (hmin : ∀ z, ∃ x, IsMinOn (F z) univ x) :
    ∃ T : Z → X, Measurable T ∧ ∀ z, IsMinOn (F z) univ (T z) := by
  simp only [isMinOn_univ_iff] at hmin ⊢
  set M : Z → Set X := fun z ↦ ⋂ x', {x | F z x ≤ F z x'} with hMdef
  have hmemM {z : Z} {x : X} : x ∈ M z ↔ ∀ x', F z x ≤ F z x' := mem_iInter
  -- the minimizers form a closed subset of the product
  have hS : IsClosed {q : Z × X | q.2 ∈ M q.1} := by
    simp only [hMdef, mem_iInter, ofPred_forall]
    exact isClosed_iInter fun x' ↦ isClosed_le hF
      (hF.comp (continuous_fst.prodMk continuous_const))
  -- the parameters with a minimizer in a fixed compact set form a closed set
  have hK {K : Set X} (hK : IsCompact K) : IsClosed {z | (M z ∩ K).Nonempty} := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have hclosed : IsClosed {q : Z × K | (q.2 : X) ∈ M q.1} :=
      hS.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ hclosed using 1
    ext z
    simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨x, hxM, hxK⟩ ↦ ⟨x, hxK, hxM⟩, fun ⟨x, hxK, hxM⟩ ↦ ⟨x, hxM, hxK⟩⟩
  -- every open subset of `X` is a countable union of compact sets, so `M` is weakly measurable
  have hMmeas (U : Set X) (hU : IsOpen U) : MeasurableSet {z | (M z ∩ U).Nonempty} := by
    let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    set K : ℕ → ℕ → Set X := fun n m ↦ C n ∩ compactCovering X m
    have hKc (n m : ℕ) : IsCompact (K n m) := (isCompact_compactCovering X m).inter_left (hCc n)
    have hKU : {z | (M z ∩ U).Nonempty} = ⋃ n, ⋃ m, {z | (M z ∩ K n m).Nonempty} := by
      ext z
      simp only [K, mem_ofPred_eq, mem_iUnion, ← nonempty_iUnion, ← inter_iUnion,
        iUnion_compactCovering, inter_univ, ← hCU]
    rw [hKU]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦ (hK (hKc n m)).measurableSet
  obtain ⟨T, hT, hTM⟩ := exists_measurable_forall_mem (M := M)
    (fun z ↦ isClosed_iInter fun x' ↦
      isClosed_le (hF.comp (continuous_const.prodMk continuous_id)) continuous_const)
    (fun z ↦ (hmin z).imp fun _ hx ↦ hmemM.2 hx) hMmeas
  exact ⟨T, hT, fun z ↦ hmemM.1 (hTM z)⟩

section ChosenSelection

variable [MeasurableSpace Z] [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] {M : Z → Set X}

/-- A canonical everywhere measurable selection, constructed from closed nonempty fibers
and Effros measurability. -/
noncomputable def measurableSelection (hne : ∀ z, (M z).Nonempty)
    (hc : ∀ z, IsClosed (M z)) (hm : IsEffrosMeasurable M) : Z → X :=
  (exists_measurable_forall_mem hc hne hm).choose

/-- The constructed selection is measurable for the original source sigma-algebra. -/
theorem measurable_measurableSelection (hne : ∀ z, (M z).Nonempty)
    (hc : ∀ z, IsClosed (M z)) (hm : IsEffrosMeasurable M) :
    Measurable (measurableSelection hne hc hm) :=
  (exists_measurable_forall_mem hc hne hm).choose_spec.1

/-- The constructed selection belongs to its fiber at every parameter. -/
theorem measurableSelection_mem (hne : ∀ z, (M z).Nonempty)
    (hc : ∀ z, IsClosed (M z)) (hm : IsEffrosMeasurable M) (z : Z) :
    measurableSelection hne hc hm z ∈ M z :=
  (exists_measurable_forall_mem hc hne hm).choose_spec.2 z

end ChosenSelection

end OptimizationDynamics.Correspondence
