/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Topology.Semicontinuity.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Berge's maximum theorem in minimization form

For a real objective continuous on the feasible graph and a continuous nonempty
compact-valued feasible correspondence, the minimum value is continuous and the optimizer
correspondence is nonempty, compact-valued, and upper hemicontinuous. Unique optimizers give
an actual continuous minimizing selection. The proof uses the compact tube lemma rather
than finite-dimensionality or sequential compactness, so both spaces are arbitrary.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.ParametricOptimization

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (K : X → Set Y) (f : X × Y → ℝ)

/-- The infimum of the objective over the parameter's feasible set. Attainment and continuity
are proved under compactness and nonemptiness, without assuming them in the definition. -/
noncomputable def minimumValue (x : X) : ℝ := sInf ((fun y ↦ f (x, y)) '' K x)

/-- The feasible choices attaining the parameter's minimum value. -/
def minimizers (x : X) : Set Y := {y | y ∈ K x ∧ f (x, y) = minimumValue K f x}

/-- An open neighborhood of a compact correspondence fiber contains every nearby graph fiber. -/
theorem eventually_graph_mem {x : X} (hu : UpperHemicontinuousAt K x)
    (hc : IsCompact (K x)) {U : Set (X × Y)} (hU : IsOpen U)
    (hmem : ∀ y ∈ K x, (x, y) ∈ U) : ∀ᶠ p in 𝓝 x, ∀ y ∈ K p, (p, y) ∈ U := by
  have hsub : {x} ×ˢ K x ⊆ U := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    rw [mem_singleton_iff] at hp
    change p = x at hp
    subst p
    exact hmem y hy
  obtain ⟨V, W, hV, hW, hxV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hc hU hsub
  filter_upwards [hV.mem_nhds (hxV (mem_singleton x)), hu.forall_isOpen W hW hKW] with p hp hKp
  exact fun y hy ↦ hVW ⟨hp, hKp hy⟩

/-- Restricting graph continuity to one feasible fiber gives the scalar objective's continuity. -/
theorem continuousOn_fiber (hf : ContinuousOn f {p | p.2 ∈ K p.1}) (x : X) :
    ContinuousOn (fun y ↦ f (x, y)) (K x) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy ↦ hy)

/-- Relative objective preimages on the feasible graph have ambient open representatives. -/
theorem exists_open_preimage_on_graph (hf : ContinuousOn f {p | p.2 ∈ K p.1})
    {T : Set ℝ} (hT : IsOpen T) : ∃ U : Set (X × Y), IsOpen U ∧
      ∀ p, p.2 ∈ K p.1 → (p ∈ U ↔ f p ∈ T) := by
  obtain ⟨U, hU, heq⟩ := continuousOn_iff'.mp hf T hT
  refine ⟨U, hU, fun p hp ↦ ?_⟩
  simpa only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hp, and_true] using
    (Set.ext_iff.mp heq p).symm

/-- A nonempty compact feasible set attains its minimum under the continuous objective. -/
theorem exists_minimumValue {x : X} (hc : IsCompact (K x)) (hne : (K x).Nonempty)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : ∃ y ∈ K x, f (x, y) = minimumValue K f x := by
  obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn hne
    (continuousOn_fiber K f hf _)
  have hleast : IsLeast ((fun z ↦ f (x, z)) '' K x) (f (x, y)) := by
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hm hz
  exact ⟨y, hy, hleast.csInf_eq.symm⟩

/-- Every feasible objective value bounds the minimum from above. -/
theorem minimumValue_le {x : X} (hc : IsCompact (K x)) (hf : ContinuousOn f {p | p.2 ∈ K p.1})
    {y : Y} (hy : y ∈ K x) : minimumValue K f x ≤ f (x, y) :=
  csInf_le (hc.image_of_continuousOn (continuousOn_fiber K f hf _)).bddBelow ⟨y, hy, rfl⟩

theorem minimumValue_lt_iff {x : X} (hc : IsCompact (K x)) (hne : (K x).Nonempty)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) {r : ℝ} :
    minimumValue K f x < r ↔ ∃ y ∈ K x, f (x, y) < r := by
  constructor
  · intro h
    obtain ⟨y, hy, heq⟩ := exists_minimumValue K f hc hne hf
    exact ⟨y, hy, heq ▸ h⟩
  · rintro ⟨y, hy, hlt⟩
    exact (minimumValue_le K f hc hf hy).trans_lt hlt

theorem lt_minimumValue_iff {x : X} (hc : IsCompact (K x)) (hne : (K x).Nonempty)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) {r : ℝ} :
    r < minimumValue K f x ↔ ∀ y ∈ K x, r < f (x, y) := by
  constructor
  · exact fun h y hy ↦ h.trans_le (minimumValue_le K f hc hf hy)
  · intro h
    obtain ⟨y, hy, heq⟩ := exists_minimumValue K f hc hne hf
    rw [← heq]
    exact h y hy

/-- Lower hemicontinuity of the constraint gives upper semicontinuity of the minimum value. -/
theorem upperSemicontinuous_minimumValue (hc : ∀ x, IsCompact (K x))
    (hne : ∀ x, (K x).Nonempty) (hl : LowerHemicontinuous K)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) :
    UpperSemicontinuous (minimumValue K f) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  obtain ⟨U, hU, hUf⟩ := exists_open_preimage_on_graph K f hf (isOpen_Iio (a := r))
  have hopen : HasOpenCGraph (fun x ↦ {y | (x, y) ∈ U}) := hU
  have hhit := lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
    (hl.inter_hasOpenCGraph hopen) univ isOpen_univ
  convert hhit using 1
  ext x
  simp only [mem_preimage, mem_Iio, mem_ofPred_eq, inter_univ, nonempty_def, mem_inter_iff]
  rw [minimumValue_lt_iff K f (hc x) (hne x) hf]
  exact exists_congr fun y ↦ and_congr_right fun hy ↦ (hUf (x, y) hy).symm

/-- Upper hemicontinuity of the constraint gives lower semicontinuity of the minimum value. -/
theorem lowerSemicontinuous_minimumValue (hc : ∀ x, IsCompact (K x))
    (hne : ∀ x, (K x).Nonempty) (hu : UpperHemicontinuous K)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) :
    LowerSemicontinuous (minimumValue K f) := by
  intro x r hr
  obtain ⟨U, hU, hUf⟩ := exists_open_preimage_on_graph K f hf (isOpen_Ioi (a := r))
  have hev := eventually_graph_mem K (hu x) (hc x) hU
    (fun y hy ↦ (hUf (x, y) hy).mpr (hr.trans_le (minimumValue_le K f (hc x) hf hy)))
  filter_upwards [hev] with p hp
  exact (lt_minimumValue_iff K f (hc p) (hne p) hf).mpr
    (fun y hy ↦ (hUf (p, y) hy).mp (hp y hy))

/-- The value part of Berge's maximum theorem [berge1963]. This differs from the maximum
form by minimizing a real objective, requiring continuity only on the feasible graph,
and imposing no separation axioms on the parameter and choice spaces. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem berge_continuous_minimumValue (hc : ∀ x, IsCompact (K x))
    (hne : ∀ x, (K x).Nonempty) (hu : UpperHemicontinuous K) (hl : LowerHemicontinuous K)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : Continuous (minimumValue K f) :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨lowerSemicontinuous_minimumValue K f hc hne hu hf,
      upperSemicontinuous_minimumValue K f hc hne hl hf⟩

/-- Every compact nonempty feasible fiber has a minimizing choice. -/
theorem minimizers_nonempty {x : X} (hc : IsCompact (K x)) (hne : (K x).Nonempty)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : (minimizers K f x).Nonempty :=
  exists_minimumValue K f hc hne hf

/-- The minimizing choices form a compact subset of each compact feasible fiber. -/
theorem isCompact_minimizers {x : X} (hc : IsCompact (K x))
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : IsCompact (minimizers K f x) := by
  have heq : minimizers K f x = K x ∩ (fun y ↦ f (x, y)) ⁻¹' Iic (minimumValue K f x) := by
    ext y
    exact ⟨fun h ↦ ⟨h.1, h.2.le⟩,
      fun h ↦ ⟨h.1, le_antisymm h.2 (minimumValue_le K f hc hf h.1)⟩⟩
  rw [heq]
  exact (continuousOn_fiber K f hf x).lowerSemicontinuousOn.isCompact_inter_preimage_Iic hc _

/-- Berge's optimizer-stability theorem [berge1963]. This differs from the maximum form by
using minimizers. Compact nonempty values are proved separately without separation axioms. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem berge_upperHemicontinuous_minimizers (hc : ∀ x, IsCompact (K x))
    (hne : ∀ x, (K x).Nonempty) (hu : UpperHemicontinuous K) (hl : LowerHemicontinuous K)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : UpperHemicontinuous (minimizers K f) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x U hU hminU
  let B := K x ∩ Uᶜ
  by_cases hB : B.Nonempty
  · obtain ⟨b, hb, hbest⟩ := ((hc x).inter_right hU.isClosed_compl).exists_isMinOn hB
      ((continuousOn_fiber K f hf x).mono inter_subset_left)
    have hgap : minimumValue K f x < f (x, b) := by
      refine lt_of_le_of_ne (minimumValue_le K f (hc x) hf hb.1) ?_
      intro heq
      exact hb.2 (hminU ⟨hb.1, heq.symm⟩)
    obtain ⟨r, hvr, hrb⟩ := exists_between hgap
    obtain ⟨W, hW, hWf⟩ := exists_open_preimage_on_graph K f hf (isOpen_Ioi (a := r))
    let N : Set (X × Y) := univ ×ˢ U ∪ W
    have hN : IsOpen N := (isOpen_univ.prod hU).union hW
    have hmem : ∀ y ∈ K x, (x, y) ∈ N := by
      intro y hy
      by_cases hyU : y ∈ U
      · exact Or.inl ⟨mem_univ _, hyU⟩
      · exact Or.inr ((hWf (x, y) hy).mpr (hrb.trans_le (hbest ⟨hy, hyU⟩)))
    have hev := eventually_graph_mem K (hu x) (hc x) hN hmem
    have hv := ((berge_continuous_minimumValue K f hc hne hu hl hf).tendsto x).eventually
      (isOpen_Iio.mem_nhds hvr)
    filter_upwards [hev, hv] with p hp hval
    intro y hy
    rcases hp y hy.1 with hyU | hbad
    · exact hyU.2
    · exact (not_lt_of_ge hval.le (hy.2 ▸ (hWf (p, y) hy.1).mp hbad)).elim
  · have hKU : K x ⊆ U := by
      intro y hy
      by_contra hyU
      exact hB ⟨y, hy, hyU⟩
    filter_upwards [(upperHemicontinuous_iff_forall_isOpen.mp hu) x U hU hKU] with p hp
    exact fun y hy ↦ hp hy.1

/-- When each minimizer fiber has at most one point, Berge's theorem constructs a continuous
minimizing selection. The minimizers' existence is obtained from compactness, not assumed. -/
@[main_result, folklore]
theorem exists_continuous_minimizer (hc : ∀ x, IsCompact (K x))
    (hne : ∀ x, (K x).Nonempty) (hu : UpperHemicontinuous K) (hl : LowerHemicontinuous K)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) (huniq : ∀ x, (minimizers K f x).Subsingleton) :
    ∃ g : X → Y, Continuous g ∧ ∀ x, g x ∈ minimizers K f x := by
  choose g hg using fun x ↦ minimizers_nonempty K f (hc x) (hne x) hf
  have heq : minimizers K f = fun x ↦ {g x} := by
    funext x
    ext y
    simp only [mem_singleton_iff]
    exact ⟨fun hy ↦ huniq x hy (hg x), fun hy ↦ hy ▸ hg x⟩
  have hupper := berge_upperHemicontinuous_minimizers K f hc hne hu hl hf
  rw [heq] at hupper
  exact ⟨g, upperHemicontinuous_singleton_iff.mp hupper, hg⟩

/-- The maximum value, defined by negating the minimum of the negative objective. -/
noncomputable def maximumValue (x : X) : ℝ := -minimumValue K (fun p ↦ -f p) x

/-- Maximizers are minimizers of the negative objective. -/
def maximizers (x : X) : Set Y := minimizers K (fun p ↦ -f p) x

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The dual definition gives exactly the feasible choices attaining the maximum value. -/
theorem mem_maximizers {x : X} {y : Y} :
    y ∈ maximizers K f x ↔ y ∈ K x ∧ f (x, y) = maximumValue K f x := by
  simp only [maximizers, minimizers, maximumValue, mem_ofPred_eq, neg_eq_iff_eq_neg]

/-- Every nonempty compact fiber attains its maximum. -/
theorem exists_maximumValue {x : X} (hc : IsCompact (K x)) (hne : (K x).Nonempty)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : ∃ y ∈ K x, f (x, y) = maximumValue K f x := by
  obtain ⟨y, hy, heq⟩ := exists_minimumValue K (fun p ↦ -f p) hc hne hf.neg
  exact ⟨y, hy, neg_eq_iff_eq_neg.mp heq⟩

/-- Every feasible objective value lies below the maximum. -/
theorem le_maximumValue {x : X} (hc : IsCompact (K x))
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) {y : Y} (hy : y ∈ K x) :
    f (x, y) ≤ maximumValue K f x := by
  rw [maximumValue, le_neg]
  exact minimumValue_le K (fun p ↦ -f p) hc hf.neg hy

/-- The dual minimum definition agrees with the conditionally complete supremum. -/
theorem maximumValue_eq_sSup {x : X} (hc : IsCompact (K x)) (hne : (K x).Nonempty)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) :
    maximumValue K f x = sSup ((fun y ↦ f (x, y)) '' K x) := by
  obtain ⟨y, hy, hv⟩ := exists_maximumValue K f hc hne hf
  have hg : IsGreatest ((fun z ↦ f (x, z)) '' K x) (maximumValue K f x) := by
    refine ⟨⟨y, hy, hv⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact le_maximumValue K f hc hf hz
  exact hg.csSup_eq.symm

/-- The classical maximum-value form of Berge's theorem [berge1963]. This differs from the
source by requiring continuity only on the feasible graph and no separation axioms. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem berge_continuous_maximumValue (hc : ∀ x, IsCompact (K x))
    (hne : ∀ x, (K x).Nonempty) (hu : UpperHemicontinuous K) (hl : LowerHemicontinuous K)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : Continuous (maximumValue K f) :=
  (berge_continuous_minimumValue K (fun p ↦ -f p) hc hne hu hl hf.neg).neg

/-- Berge's maximizer correspondence [berge1963] is upper hemicontinuous. This differs from
the source by requiring continuity only on the feasible graph and no separation axioms. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem berge_upperHemicontinuous_maximizers (hc : ∀ x, IsCompact (K x))
    (hne : ∀ x, (K x).Nonempty) (hu : UpperHemicontinuous K) (hl : LowerHemicontinuous K)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : UpperHemicontinuous (maximizers K f) :=
  berge_upperHemicontinuous_minimizers K (fun p ↦ -f p) hc hne hu hl hf.neg

/-- Maximizer fibers of a compact-valued problem are compact. -/
theorem isCompact_maximizers {x : X} (hc : IsCompact (K x))
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : IsCompact (maximizers K f x) :=
  isCompact_minimizers K (fun p ↦ -f p) hc hf.neg

/-- Maximizer fibers of a compact nonempty-valued problem are nonempty. -/
theorem maximizers_nonempty {x : X} (hc : IsCompact (K x)) (hne : (K x).Nonempty)
    (hf : ContinuousOn f {p | p.2 ∈ K p.1}) : (maximizers K f x).Nonempty :=
  minimizers_nonempty K (fun p ↦ -f p) hc hne hf.neg

end OptimizationDynamics.ParametricOptimization
