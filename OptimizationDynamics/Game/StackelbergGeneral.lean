/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
public import OptimizationDynamics.Foundations.Topology.Order.Berge
public import OptimizationDynamics.Game.Stackelberg
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import OptimizationDynamics.Meta.Provenance

/-!
# General Stackelberg games via Berge stability, weak compactness, and stochasticization

This module upgrades Section 10.09 (`Stackelberg.lean`) to full generality across arbitrary
topological spaces, reflexive real Banach spaces, and measure spaces:

1. **Berge-driven optimistic existence (`exists_optimistic_stackelberg_berge`)**: On arbitrary
   topological spaces `X, Y` (without separation axioms or finite-dimensionality), continuity of
   the nonempty compact-valued follower correspondence `B.followerSet` and graph continuity of
   `leaderLoss` and `followerLoss` imply continuity of `followerValue`, upper hemicontinuity with
   nonempty compact values of `followerBR`, and existence of an optimistic Stackelberg equilibrium.
2. **Optimistic vs. pessimistic semicontinuity & non-unique pessimistic existence**:
   - `pessimistic_loss_upper_semicontinuous_berge` shows the worst-case leader loss is upper
     semicontinuous (highlighting why exact pessimistic minima may fail to exist).
   - `exists_pessimistic_stackelberg_of_lhc` proves exact pessimistic Stackelberg existence on
     arbitrary topological spaces whenever `followerBR` is lower hemicontinuous (without requiring
     uniqueness of follower responses).
   - `exists_pessimistic_stackelberg_of_const_follower_loss` handles arbitrary non-unique follower
     best responses when the follower's problem is independent of the leader's action.
   - `exists_eps_pessimistic_stackelberg_berge` and `eps_pessimistic_value_limit_of_compact`
     formalize the Loridan–Morgan `[loridan1996]` regularized `ε`-pessimistic Stackelberg problem:
     for every `ε > 0`, an `ε`-pessimistic equilibrium exists unconditionally (via lower
     hemicontinuity of the strict `ε`-best-response correspondence), and its optimal value
     converges to the exact pessimistic infimum as `ε → 0⁺`.
3. **Infinite-dimensional reflexive Banach Stackelberg existence
   (`exists_optimistic_stackelberg_reflexive`)**: Existence on arbitrary reflexive real Banach
   spaces `E, F` with bounded closed convex strategy sets and weakly continuous / weakly lower
   semicontinuous losses.
4. **Two-stage stochastic Stackelberg existence (`exists_stochastic_optimistic_stackelberg`)**:
   Existence for expected-loss bilevel games on arbitrary measure spaces `(Ω, μ)` with integrable
   dominating envelopes.
5. **Parametric Stackelberg stability (`optimistic_stackelberg_value_continuous_berge`)**:
   Continuity of the optimal optimistic Stackelberg value and upper hemicontinuity of the
   equilibrium correspondence in an arbitrary topological parameter `t ∈ T`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace OptimizationDynamics.Game

section BergeStackelberg

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every lower semicontinuous real function attains its minimum on a nonempty compact set
(no separation axioms required). -/
private lemma exists_isMinOn_of_lscOn {K : Set X} {g : X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hg : LowerSemicontinuousOn g K) :
    ∃ x ∈ K, IsMinOn g K x := by
  by_contra hno
  push Not at hno
  let U : X → Set X := fun y ↦ ⋃₀ {V : Set X | IsOpen V ∧ ∀ z ∈ K ∩ V, g y < g z}
  have hU_open : ∀ y, IsOpen (U y) := fun y ↦ isOpen_sUnion fun _ h ↦ h.1
  have hU_sub : ∀ y z, z ∈ K → z ∈ U y → g y < g z := by
    intro y z hz hzu
    obtain ⟨V, ⟨_, hsub⟩, hzV⟩ := mem_sUnion.mp hzu
    exact hsub z ⟨hz, hzV⟩
  have hcov : K ⊆ ⋃ y : K, U y.1 := by
    intro x hx
    have hnot_min : ¬ IsMinOn g K x := hno x hx
    have : ∃ y ∈ K, g y < g x := by
      by_contra hall
      push Not at hall
      exact hnot_min fun y hy ↦ hall y hy
    obtain ⟨y, hyK, hlt⟩ := this
    have hev := hg x hx (g y) hlt
    obtain ⟨V, hV_nhds, hV_sub⟩ := Filter.eventually_iff_exists_mem.mp hev
    obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV_nhds
    obtain ⟨O, hO_sub, hO_open, hxO⟩ := mem_nhds_iff.mp hW_nhds
    exact mem_iUnion.mpr ⟨⟨y, hyK⟩, mem_sUnion.mpr
      ⟨O, ⟨hO_open, fun z ⟨hzK, hzO⟩ ↦ hV_sub z (hW_sub ⟨hO_sub hzO, hzK⟩)⟩, hxO⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K ↦ U y.1) (fun y ↦ hU_open y.1) hcov
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x, hx⟩ := hne
    have := ht hx
    simp [hemp] at this
  obtain ⟨y₀, hy₀t, hy₀min⟩ := t.exists_min_image (fun y : K ↦ g y.1) ht_ne
  have := ht y₀.2
  rw [mem_iUnion₂] at this
  obtain ⟨y₁, hy₁t, hy₀U⟩ := this
  have hlt : g y₁.1 < g y₀.1 := hU_sub y₁.1 y₀.1 y₀.2 hy₀U
  linarith [hy₀min y₁ hy₁t]

private lemma exists_isMinOn_of_lsc {K : Set X} {g : X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hg : LowerSemicontinuous g) :
    ∃ x ∈ K, IsMinOn g K x :=
  exists_isMinOn_of_lscOn hK hne (hg.lowerSemicontinuousOn K)

/-- Lower hemicontinuity of the follower correspondence and graph continuity of `leaderLoss` yield
lower semicontinuity of the worst-case (pessimistic) leader loss over a correspondence `S`. -/
lemma lowerSemicontinuous_sSup_of_lhc {S : X → Set Y} {L : X → Y → ℝ}
    (hScomp : ∀ x, IsCompact (S x)) (hSne : ∀ x, (S x).Nonempty)
    (hSlhc : LowerHemicontinuous S)
    (hLcont : ContinuousOn (fun p : X × Y ↦ L p.1 p.2) {p | p.2 ∈ S p.1}) :
    LowerSemicontinuous (fun x ↦ sSup (L x '' S x)) := by
  have h1 : UpperSemicontinuous
      (ParametricOptimization.minimumValue S (fun p : X × Y ↦ -L p.1 p.2)) :=
    ParametricOptimization.upperSemicontinuous_minimumValue S (fun p : X × Y ↦ -L p.1 p.2)
      hScomp hSne hSlhc hLcont.neg
  have heq : (fun x ↦ sSup (L x '' S x)) =
      fun x ↦ -ParametricOptimization.minimumValue S (fun p : X × Y ↦ -L p.1 p.2) x := by
    funext x
    have hmax := ParametricOptimization.maximumValue_eq_sSup S (fun p : X × Y ↦ L p.1 p.2)
      (hScomp x) (hSne x) hLcont
    exact hmax.symm
  rw [heq]
  intro x r hr
  exact (h1 x (-r) (lt_neg.mp hr)).mono fun p hp ↦ lt_neg.mp hp

/-- Upper hemicontinuity of a compact nonempty-valued correspondence `S` and graph continuity of
`L` yield upper semicontinuity of the worst-case leader loss `x ↦ sSup (L x '' S x)`. -/
lemma upperSemicontinuous_sSup_of_uhc {S : X → Set Y} {L : X → Y → ℝ}
    (hScomp : ∀ x, IsCompact (S x)) (hSne : ∀ x, (S x).Nonempty)
    (hSuhc : UpperHemicontinuous S)
    (hLcont : ContinuousOn (fun p : X × Y ↦ L p.1 p.2) {p | p.2 ∈ S p.1}) :
    UpperSemicontinuous (fun x ↦ sSup (L x '' S x)) := by
  have h1 : LowerSemicontinuous
      (ParametricOptimization.minimumValue S (fun p : X × Y ↦ -L p.1 p.2)) :=
    ParametricOptimization.lowerSemicontinuous_minimumValue S (fun p : X × Y ↦ -L p.1 p.2)
      hScomp hSne hSuhc hLcont.neg
  have heq : (fun x ↦ sSup (L x '' S x)) =
      fun x ↦ -ParametricOptimization.minimumValue S (fun p : X × Y ↦ -L p.1 p.2) x := by
    funext x
    exact (ParametricOptimization.maximumValue_eq_sSup S (fun p : X × Y ↦ L p.1 p.2)
      (hScomp x) (hSne x) hLcont).symm
  rw [heq]
  intro x r hr
  exact (h1 x (-r) (neg_lt.mp hr)).mono fun p hp ↦ neg_lt.mp hp

/-- In a `BilevelProblem`, `B.followerBR` equals `ParametricOptimization.minimizers` on any fiber
where `followerLoss` is continuous and `followerSet` is compact and nonempty. -/
lemma BilevelProblem.followerBR_eq_minimizers (B : BilevelProblem X Y) {x : X}
    (hc : IsCompact (B.followerSet x))
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1}) :
    B.followerBR x =
      ParametricOptimization.minimizers B.followerSet
        (fun p : X × Y ↦ B.followerLoss p.1 p.2) x := by
  ext y
  simp only [BilevelProblem.followerBR, ParametricOptimization.minimizers, mem_ofPred_eq]
  constructor
  · rintro ⟨hy, hmin⟩
    have hv := B.followerLoss_eq_followerValue ⟨hy, hmin⟩
    exact ⟨hy, hv⟩
  · rintro ⟨hy, heq⟩
    refine ⟨hy, fun z hz ↦ ?_⟩
    rw [heq]
    exact ParametricOptimization.minimumValue_le B.followerSet
      (fun p : X × Y ↦ B.followerLoss p.1 p.2) hc hFcont hz

/-- **Berge optimistic Stackelberg equilibrium existence (`10.09`).** On arbitrary topological
spaces `X` and `Y` (with no separation axioms or finite-dimensionality), if `B.leaderSet` is
compact and nonempty, `B.followerSet` is a continuous (upper and lower hemicontinuous) nonempty
compact-valued correspondence, and both losses are continuous on the feasible graph, then:
1. `B.followerValue` is continuous;
2. `B.followerBR` is upper hemicontinuous with nonempty compact values;
3. an optimistic Stackelberg equilibrium exists.

Adapted from [berge1963]; differs from the static maximum theorem by applying Berge stability to
the lower-level follower correspondence inside a hierarchical leader–follower game. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem exists_optimistic_stackelberg_berge (B : BilevelProblem X Y)
    (hXcomp : IsCompact B.leaderSet) (hXne : B.leaderSet.Nonempty)
    (hKcomp : ∀ x, IsCompact (B.followerSet x))
    (hKne : ∀ x, (B.followerSet x).Nonempty)
    (hKuhc : UpperHemicontinuous B.followerSet)
    (hKlhc : LowerHemicontinuous B.followerSet)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1})
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1}) :
    Continuous B.followerValue ∧
      UpperHemicontinuous B.followerBR ∧
      (∀ x, (B.followerBR x).Nonempty ∧ IsCompact (B.followerBR x)) ∧
      ∃ p, B.IsOptimisticStackelberg p := by
  let f : X × Y → ℝ := fun p ↦ B.followerLoss p.1 p.2
  have hv_cont : Continuous B.followerValue :=
    ParametricOptimization.berge_continuous_minimumValue B.followerSet f
      hKcomp hKne hKuhc hKlhc hFcont
  have hbr_eq : B.followerBR = ParametricOptimization.minimizers B.followerSet f := by
    funext x
    exact B.followerBR_eq_minimizers (hKcomp x) hFcont
  have hbr_uhc : UpperHemicontinuous B.followerBR := by
    rw [hbr_eq]
    exact ParametricOptimization.berge_upperHemicontinuous_minimizers B.followerSet f
      hKcomp hKne hKuhc hKlhc hFcont
  have hbr_fib : ∀ x, (B.followerBR x).Nonempty ∧ IsCompact (B.followerBR x) := by
    intro x
    rw [hbr_eq]
    exact ⟨ParametricOptimization.minimizers_nonempty B.followerSet f (hKcomp x) (hKne x) hFcont,
      ParametricOptimization.isCompact_minimizers B.followerSet f (hKcomp x) hFcont⟩
  -- Prove compactness of B.optimisticFeasibleSet directly using UHC + compact fibers.
  have hopt_sub : B.optimisticFeasibleSet ⊆ {p | p.2 ∈ B.followerSet p.1} :=
    fun p hp ↦ hp.2.1
  have hopt_ne : B.optimisticFeasibleSet.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    obtain ⟨y, hy⟩ := (hbr_fib x).1
    exact ⟨(x, y), hx, hy⟩
  have hopt_comp : IsCompact B.optimisticFeasibleSet := by
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    -- For each x ∈ leaderSet, cover {x} × followerBR x by finitely many U i via tube lemma.
    have hfin_x : ∀ x ∈ B.leaderSet, ∃ (t : Finset ι) (V : Set X),
        IsOpen V ∧ x ∈ V ∧
        (∀ p ∈ V, ∀ y ∈ B.followerBR p, (p, y) ∈ ⋃ i ∈ t, U i) := by
      intro x hx
      have hsub : ({x} ×ˢ B.followerBR x) ⊆ ⋃ i, U i := by
        rintro ⟨p, y⟩ ⟨hp, hy⟩
        rw [mem_singleton_iff] at hp
        subst hp
        exact hcov ⟨hx, hy⟩
      obtain ⟨t, ht⟩ := (isCompact_singleton.prod (hbr_fib x).2).elim_finite_subcover U hU hsub
      have hW_open : IsOpen (⋃ i ∈ t, U i) := isOpen_biUnion fun i _ ↦ hU i
      have hmem : {x} ×ˢ B.followerBR x ⊆ ⋃ i ∈ t, U i := by
        rintro ⟨p, y⟩ ⟨hp, hy⟩
        rw [mem_singleton_iff] at hp; subst hp
        exact ht ⟨mem_singleton p, hy⟩
      obtain ⟨V, W, hV, hW, hxV, hKW, hVW⟩ :=
        generalized_tube_lemma isCompact_singleton (hbr_fib x).2 hW_open hmem
      have hev := hbr_uhc x W (hW.mem_nhdsSet.mpr hKW)
      rw [Filter.eventually_iff_exists_mem] at hev
      obtain ⟨V', hV'_nhds, hV'_sub⟩ := hev
      obtain ⟨V'', hV''_sub, hV''_open, hxV''⟩ := mem_nhds_iff.mp hV'_nhds
      refine ⟨t, V ∩ V'', hV.inter hV''_open, ⟨hxV (mem_singleton x), hxV''⟩, ?_⟩
      intro p hp y hy
      exact hVW ⟨hp.1, subset_of_mem_nhdsSet (hV'_sub p (hV''_sub hp.2)) hy⟩
    choose t V hVopen hxV hcover using fun x (hx : x ∈ B.leaderSet) ↦ hfin_x x hx
    -- Use compactness of leaderSet to get finitely many x_j whose V_{x_j} cover leaderSet.
    have hXcov : B.leaderSet ⊆ ⋃ x : B.leaderSet, V x.1 x.2 :=
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩
    obtain ⟨s, hs⟩ := hXcomp.elim_finite_subcover
      (fun x : B.leaderSet ↦ V x.1 x.2) (fun x ↦ hVopen x.1 x.2) hXcov
    classical
    refine ⟨s.biUnion (fun x ↦ t x.1 x.2), ?_⟩
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    have hp_mem := hs hp
    rw [mem_iUnion₂] at hp_mem
    obtain ⟨x, hxs, hpV⟩ := hp_mem
    have hpy := hcover x.1 x.2 p hpV y hy
    rw [mem_iUnion₂] at hpy
    obtain ⟨i, hit, hiU⟩ := hpy
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hxs, hit⟩, hiU⟩
  obtain ⟨p, hp, hmin⟩ := hopt_comp.exists_isMinOn hopt_ne (hLcont.mono hopt_sub)
  exact ⟨hv_cont, hbr_uhc, hbr_fib, p, hp, hmin⟩

/-- **Upper semicontinuity of pessimistic Stackelberg leader loss (`10.09`).** Under the Berge
hypotheses, the worst-case leader loss `B.pessimisticLoss` is upper semicontinuous (even without
uniqueness or lower hemicontinuity of `B.followerBR`), showing the structural asymmetry with the
optimistic problem.

Adapted from [berge1963]; differs from the static maximum theorem by applying upper
semicontinuity to the worst-case leader loss over the follower's optimal response correspondence. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem pessimistic_loss_upper_semicontinuous_berge (B : BilevelProblem X Y)
    (hKcomp : ∀ x, IsCompact (B.followerSet x))
    (hKne : ∀ x, (B.followerSet x).Nonempty)
    (hKuhc : UpperHemicontinuous B.followerSet)
    (hKlhc : LowerHemicontinuous B.followerSet)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1})
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1}) :
    UpperSemicontinuous B.pessimisticLoss := by
  let f : X × Y → ℝ := fun p ↦ B.followerLoss p.1 p.2
  have hbr_eq : B.followerBR = ParametricOptimization.minimizers B.followerSet f := by
    funext x
    exact B.followerBR_eq_minimizers (hKcomp x) hFcont
  have hbr_uhc : UpperHemicontinuous B.followerBR := by
    rw [hbr_eq]
    exact ParametricOptimization.berge_upperHemicontinuous_minimizers B.followerSet f
      hKcomp hKne hKuhc hKlhc hFcont
  have hbr_comp : ∀ x, IsCompact (B.followerBR x) := fun x ↦ by
    rw [hbr_eq]
    exact ParametricOptimization.isCompact_minimizers B.followerSet f (hKcomp x) hFcont
  have hbr_ne : ∀ x, (B.followerBR x).Nonempty := fun x ↦ by
    rw [hbr_eq]
    exact ParametricOptimization.minimizers_nonempty B.followerSet f (hKcomp x) (hKne x) hFcont
  exact upperSemicontinuous_sSup_of_uhc hbr_comp hbr_ne hbr_uhc
    (hLcont.mono fun p hp ↦ hp.1)

/-- **General non-unique pessimistic Stackelberg equilibrium existence (`10.09`).** On arbitrary
topological spaces `X, Y` (with NO uniqueness assumption on follower responses!), if `B.leaderSet`
is compact and nonempty, `B.followerBR` is lower hemicontinuous with nonempty compact values, and
`B.leaderLoss` is continuous on the follower best-response graph, then `B.pessimisticLoss` is lower
semicontinuous and a pessimistic Stackelberg equilibrium exists.

Adapted from [loridan1996]; differs from the paper's finite-dimensional/reflexive assumptions by
working on arbitrary topological spaces with no separation axioms. -/
@[main_result, cite loridan1996 "Section 2, pessimistic existence" (relation := adapted)]
theorem exists_pessimistic_stackelberg_of_lhc (B : BilevelProblem X Y)
    (hXcomp : IsCompact B.leaderSet) (hXne : B.leaderSet.Nonempty)
    (hBRcomp : ∀ x, IsCompact (B.followerBR x))
    (hBRne : ∀ x, (B.followerBR x).Nonempty)
    (hBRlhc : LowerHemicontinuous B.followerBR)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2)
      {p | p.2 ∈ B.followerBR p.1}) :
    LowerSemicontinuous B.pessimisticLoss ∧ ∃ x, B.IsPessimisticStackelberg x := by
  have hlsc : LowerSemicontinuous B.pessimisticLoss :=
    lowerSemicontinuous_sSup_of_lhc hBRcomp hBRne hBRlhc hLcont
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_of_lsc hXcomp hXne hlsc
  exact ⟨hlsc, x, hx, hmin⟩

/-- **Exact non-unique pessimistic Stackelberg existence for leader-independent follower problems
(`10.09`).** When the follower's feasible set `Y₀` and objective `g y` do not depend on the
leader's action `x`, the follower's best-response set is constant (hence lower hemicontinuous, even
with arbitrarily many optimal responses), so an exact pessimistic Stackelberg equilibrium exists.

Adapted from [loridan1996]; differs from the general theorem by isolating the
constant-best-response special case on arbitrary topological spaces without uniqueness. -/
@[main_result, cite loridan1996 "Section 2, pessimistic existence" (relation := adapted)]
theorem exists_pessimistic_stackelberg_of_const_follower_loss (B : BilevelProblem X Y)
    {Y₀ : Set Y} {g : Y → ℝ}
    (hXcomp : IsCompact B.leaderSet) (hXne : B.leaderSet.Nonempty)
    (hYcomp : IsCompact Y₀) (hYne : Y₀.Nonempty)
    (hFset : ∀ x, B.followerSet x = Y₀)
    (hFloss : ∀ x y, B.followerLoss x y = g y)
    (hgcont : ContinuousOn g Y₀)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2) (B.leaderSet ×ˢ Y₀)) :
    ∃ x, B.IsPessimisticStackelberg x := by
  let S₀ : Set Y := {y ∈ Y₀ | IsMinOn g Y₀ y}
  have hBR_eq : ∀ x, B.followerBR x = S₀ := by
    intro x
    ext y
    simp only [BilevelProblem.followerBR, S₀, hFset x, mem_ofPred_eq]
    have hfl : B.followerLoss x = g := funext (hFloss x)
    rw [hfl]
  obtain ⟨y₀, hy₀, hmin₀⟩ := hYcomp.exists_isMinOn hYne hgcont
  have hS₀_ne : S₀.Nonempty := ⟨y₀, hy₀, hmin₀⟩
  have hS₀_comp : IsCompact S₀ := by
    have heq : S₀ = Y₀ ∩ g ⁻¹' Iic (g y₀) := by
      ext y
      exact ⟨fun h ↦ ⟨h.1, h.2 hy₀⟩,
        fun h ↦ ⟨h.1, fun z hz ↦ le_trans h.2 (hmin₀ hz)⟩⟩
    rw [heq]
    exact hgcont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hYcomp (g y₀)
  have hlsc : LowerSemicontinuousOn (fun x ↦ sSup (B.leaderLoss x '' S₀)) B.leaderSet := by
    have hL_bdd : ∀ x ∈ B.leaderSet, BddAbove (B.leaderLoss x '' S₀) := fun x hx ↦
      (hS₀_comp.image_of_continuousOn
        ((hLcont.mono (prod_mono_right fun _ h ↦ h.1)).comp
          (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩)).bddAbove
    intro x hx r hr
    obtain ⟨_, ⟨y, hyS, rfl⟩, hry⟩ := exists_lt_of_lt_csSup (hS₀_ne.image (B.leaderLoss x)) hr
    have hcw : ContinuousWithinAt (fun x' ↦ B.leaderLoss x' y) B.leaderSet x :=
      ContinuousWithinAt.comp (g := fun p : X × Y ↦ B.leaderLoss p.1 p.2)
        (f := fun x' : X ↦ (x', y)) (t := B.leaderSet ×ˢ Y₀)
        (hLcont (x, y) ⟨hx, hyS.1⟩)
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        fun _ hx' ↦ ⟨hx', hyS.1⟩
    filter_upwards [hcw.eventually (isOpen_Ioi.mem_nhds hry), self_mem_nhdsWithin] with x' hx' hmem
    exact hx'.trans_le (le_csSup (hL_bdd x' hmem) ⟨y, hyS, rfl⟩)
  have hpess_eq : ∀ x, B.pessimisticLoss x = sSup (B.leaderLoss x '' S₀) := fun x ↦ by
    simp [BilevelProblem.pessimisticLoss, hBR_eq x]
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_of_lscOn hXcomp hXne hlsc
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  change B.pessimisticLoss x ≤ B.pessimisticLoss x'
  rw [hpess_eq x, hpess_eq x']
  exact hmin hx'

/-! ### Loridan–Morgan `ε`-pessimistic regularization (`10.09`) -/

/-- Strict `ε`-optimal follower best-response set
`S_ε(x) = {y ∈ followerSet x | followerLoss x y < followerValue x + ε}`. -/
def BilevelProblem.weakFollowerBR (B : BilevelProblem X Y) (ε : ℝ) (x : X) : Set Y :=
  {y ∈ B.followerSet x | B.followerLoss x y < B.followerValue x + ε}

/-- Regularized `ε`-pessimistic worst-case leader loss `sup_{y ∈ S_ε(x)} leaderLoss x y`. -/
noncomputable def BilevelProblem.epsPessimisticLoss (B : BilevelProblem X Y) (ε : ℝ) (x : X) :
    ℝ :=
  sSup (B.leaderLoss x '' B.weakFollowerBR ε x)

/-- An `ε`-pessimistic Stackelberg equilibrium minimizes `epsPessimisticLoss ε` over
`B.leaderSet`. -/
def BilevelProblem.IsEpsPessimisticStackelberg (B : BilevelProblem X Y) (ε : ℝ) (x : X) : Prop :=
  x ∈ B.leaderSet ∧ IsMinOn (B.epsPessimisticLoss ε) B.leaderSet x

/-- Under Berge hypotheses, `B.weakFollowerBR ε` is nonempty and lower hemicontinuous for every
`ε > 0` (no uniqueness or lower hemicontinuity of `B.followerBR` needed!). -/
lemma BilevelProblem.weakFollowerBR_lhc (B : BilevelProblem X Y) {ε : ℝ} (hε : 0 < ε)
    (hKcomp : ∀ x, IsCompact (B.followerSet x))
    (hKne : ∀ x, (B.followerSet x).Nonempty)
    (hKuhc : UpperHemicontinuous B.followerSet)
    (hKlhc : LowerHemicontinuous B.followerSet)
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1}) :
    (∀ x, (B.weakFollowerBR ε x).Nonempty) ∧ LowerHemicontinuous (B.weakFollowerBR ε) := by
  have hv_cont : Continuous B.followerValue :=
    ParametricOptimization.berge_continuous_minimumValue B.followerSet
      (fun p : X × Y ↦ B.followerLoss p.1 p.2) hKcomp hKne hKuhc hKlhc hFcont
  have hne : ∀ x, (B.weakFollowerBR ε x).Nonempty := by
    intro x
    obtain ⟨y, hy, hval⟩ := ParametricOptimization.exists_minimumValue B.followerSet
      (fun p : X × Y ↦ B.followerLoss p.1 p.2) (hKcomp x) (hKne x) hFcont
    refine ⟨y, hy, ?_⟩
    have hveq : B.followerValue x =
        ParametricOptimization.minimumValue B.followerSet
          (fun p : X × Y ↦ B.followerLoss p.1 p.2) x := rfl
    linarith [hval, hveq]
  have hdiff_cont : ContinuousOn
      (fun p : X × Y ↦ B.followerLoss p.1 p.2 - B.followerValue p.1 - ε)
      {p | p.2 ∈ B.followerSet p.1} :=
    (hFcont.sub ((hv_cont.comp continuous_fst).continuousOn)).sub continuousOn_const
  obtain ⟨U, hU, hUf⟩ := ParametricOptimization.exists_open_preimage_on_graph B.followerSet
    (fun p : X × Y ↦ B.followerLoss p.1 p.2 - B.followerValue p.1 - ε)
    hdiff_cont (isOpen_Iio (a := (0 : ℝ)))
  have hlhc_inter : LowerHemicontinuous (fun x ↦ B.followerSet x ∩ {y | (x, y) ∈ U}) :=
    hKlhc.inter_hasOpenCGraph hU
  have heq : B.weakFollowerBR ε = fun x ↦ B.followerSet x ∩ {y | (x, y) ∈ U} := by
    funext x
    ext y
    simp only [BilevelProblem.weakFollowerBR, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hlt⟩
      exact ⟨hy, (hUf (x, y) hy).mpr (show B.followerLoss x y - B.followerValue x - ε < 0 by
        linarith)⟩
    · rintro ⟨hy, hUxy⟩
      have hlt : B.followerLoss x y - B.followerValue x - ε < 0 := (hUf (x, y) hy).mp hUxy
      exact ⟨hy, by linarith⟩
  exact ⟨hne, heq ▸ hlhc_inter⟩

/-- **Loridan–Morgan `ε`-pessimistic Stackelberg equilibrium existence (`10.09`).** On arbitrary
topological spaces `X, Y` (with NO uniqueness and NO lower hemicontinuity of `followerBR`), under
Berge continuity of `followerSet` and graph continuity of `leaderLoss` and `followerLoss`, the
regularized worst-case loss `epsPessimisticLoss ε` is lower semicontinuous and admits an
`ε`-pessimistic Stackelberg equilibrium for EVERY `ε > 0`.

Adapted from [loridan1996]; differs from the Banach-space formulation by establishing
lower semicontinuity directly from Berge continuity on arbitrary topological spaces. -/
@[main_result, cite loridan1996 "Theorem 3.1, regularized weak Stackelberg"
  (relation := adapted)]
theorem exists_eps_pessimistic_stackelberg_berge (B : BilevelProblem X Y) {ε : ℝ} (hε : 0 < ε)
    (hXcomp : IsCompact B.leaderSet) (hXne : B.leaderSet.Nonempty)
    (hKcomp : ∀ x, IsCompact (B.followerSet x))
    (hKne : ∀ x, (B.followerSet x).Nonempty)
    (hKuhc : UpperHemicontinuous B.followerSet)
    (hKlhc : LowerHemicontinuous B.followerSet)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1})
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1}) :
    LowerSemicontinuous (B.epsPessimisticLoss ε) ∧
      ∃ x, B.IsEpsPessimisticStackelberg ε x := by
  obtain ⟨hWne, hWlhc⟩ := B.weakFollowerBR_lhc hε hKcomp hKne hKuhc hKlhc hFcont
  have hL_bdd : ∀ x, BddAbove (B.leaderLoss x '' B.followerSet x) := fun x ↦
    ((hKcomp x).image_of_continuousOn
      (ParametricOptimization.continuousOn_fiber B.followerSet
        (fun p : X × Y ↦ B.leaderLoss p.1 p.2) hLcont x)).bddAbove
  have hlsc : LowerSemicontinuous (B.epsPessimisticLoss ε) := by
    intro x r hr
    -- Since r < sSup (L x '' weakFollowerBR ε x), some y ∈ weakFollowerBR ε x has r < L x y.
    obtain ⟨_, ⟨y, hyW, rfl⟩, hry⟩ := exists_lt_of_lt_csSup
      ((hWne x).image (B.leaderLoss x)) hr
    obtain ⟨U, hU, hUf⟩ := ParametricOptimization.exists_open_preimage_on_graph B.followerSet
      (fun p : X × Y ↦ B.leaderLoss p.1 p.2) hLcont (isOpen_Ioi (a := r))
    have hopen : HasOpenCGraph (fun p ↦ {z | (p, z) ∈ U}) := hU
    have hlhc' := hWlhc.inter_hasOpenCGraph hopen
    have hhit : (B.weakFollowerBR ε x ∩ {z | (x, z) ∈ U}).Nonempty :=
      ⟨y, hyW, (hUf (x, y) hyW.1).mpr hry⟩
    filter_upwards [lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hlhc' univ isOpen_univ
      |>.mem_nhds (by simpa only [mem_ofPred_eq, inter_univ] using hhit)] with p hp
    simp only [mem_ofPred_eq, inter_univ, nonempty_def, mem_inter_iff] at hp
    obtain ⟨z, hzW, hzU⟩ := hp
    have hrz : r < B.leaderLoss p z := (hUf (p, z) hzW.1).mp hzU
    have hbdd_p : BddAbove (B.leaderLoss p '' B.weakFollowerBR ε p) :=
      (hL_bdd p).mono (image_mono fun _ h ↦ h.1)
    exact hrz.trans_le (le_csSup hbdd_p ⟨z, hzW, rfl⟩)
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_of_lsc hXcomp hXne hlsc
  exact ⟨hlsc, x, hx, hmin⟩

/-- **Loridan–Morgan value approximation theorem (`10.09`).** Under Berge hypotheses, for every
`x`, `epsPessimisticLoss ε x → pessimisticLoss x` from above as `ε → 0⁺`, and the optimal
`ε`-pessimistic leader value `inf_{x ∈ leaderSet} epsPessimisticLoss ε x` converges to the exact
pessimistic leader value `inf_{x ∈ leaderSet} pessimisticLoss x` as `ε → 0⁺`.

Adapted from [loridan1996]; differs from the Banach-space formulation by giving the exact filter
limit `𝓝[>] 0` on arbitrary topological spaces. -/
@[main_result, cite loridan1996 "Theorem 3.2, value convergence" (relation := adapted)]
theorem eps_pessimistic_value_limit_of_compact (B : BilevelProblem X Y)
    (hXcomp : IsCompact B.leaderSet) (hXne : B.leaderSet.Nonempty)
    (hKcomp : ∀ x, IsCompact (B.followerSet x))
    (hKne : ∀ x, (B.followerSet x).Nonempty)
    (hKuhc : UpperHemicontinuous B.followerSet)
    (hKlhc : LowerHemicontinuous B.followerSet)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1})
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1}) :
    Tendsto (fun ε ↦ sInf (B.epsPessimisticLoss ε '' B.leaderSet)) (𝓝[>] 0)
      (𝓝 (sInf (B.pessimisticLoss '' B.leaderSet))) := by
  have hL_bdd : ∀ x, BddAbove (B.leaderLoss x '' B.followerSet x) := fun x ↦
    ((hKcomp x).image_of_continuousOn
      (ParametricOptimization.continuousOn_fiber B.followerSet
        (fun p : X × Y ↦ B.leaderLoss p.1 p.2) hLcont x)).bddAbove
  have hL_bdd_below : ∀ x, BddBelow (B.leaderLoss x '' B.followerSet x) := fun x ↦
    ((hKcomp x).image_of_continuousOn
      (ParametricOptimization.continuousOn_fiber B.followerSet
        (fun p : X × Y ↦ B.leaderLoss p.1 p.2) hLcont x)).bddBelow
  have hbr_eq : ∀ x, B.followerBR x =
      ParametricOptimization.minimizers B.followerSet
        (fun p : X × Y ↦ B.followerLoss p.1 p.2) x :=
    fun x ↦ B.followerBR_eq_minimizers (hKcomp x) hFcont
  have hbr_ne : ∀ x, (B.followerBR x).Nonempty := fun x ↦ by
    rw [hbr_eq x]
    exact ParametricOptimization.minimizers_nonempty B.followerSet
      (fun p : X × Y ↦ B.followerLoss p.1 p.2) (hKcomp x) (hKne x) hFcont
  -- Step 1: pointwise inequality pessimisticLoss x ≤ epsPessimisticLoss ε x for ε > 0.
  have hpw_le : ∀ {ε : ℝ}, 0 < ε → ∀ x, B.pessimisticLoss x ≤ B.epsPessimisticLoss ε x := by
    intro ε hε x
    refine csSup_le ((hbr_ne x).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyW : y ∈ B.weakFollowerBR ε x :=
      ⟨hy.1, by linarith [B.followerLoss_eq_followerValue hy]⟩
    exact le_csSup ((hL_bdd x).mono (image_mono fun _ h ↦ h.1)) ⟨y, hyW, rfl⟩
  -- Step 2: pointwise upper limit: ∀ x, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ (0, ε₀), p_ε(x) ≤ p(x) + δ.
  have hpw_lim : ∀ x, ∀ {δ : ℝ}, 0 < δ → ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      B.epsPessimisticLoss ε x ≤ B.pessimisticLoss x + δ := by
    intro x δ hδ
    let bad : Set Y := {y ∈ B.followerSet x | B.pessimisticLoss x + δ ≤ B.leaderLoss x y}
    have hbad_comp : IsCompact bad := by
      have hsub_eq : bad = B.followerSet x ∩
          (fun y ↦ -B.leaderLoss x y) ⁻¹' Iic (-(B.pessimisticLoss x + δ)) := by
        ext y
        simp only [bad, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, neg_le_neg_iff]
      rw [hsub_eq]
      exact (ParametricOptimization.continuousOn_fiber B.followerSet
        (fun p : X × Y ↦ B.leaderLoss p.1 p.2) hLcont x).neg.lowerSemicontinuousOn
        |>.isCompact_inter_preimage_Iic (hKcomp x) _
    by_cases hbad_ne : bad.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hbad_comp.exists_isMinOn hbad_ne
        ((ParametricOptimization.continuousOn_fiber B.followerSet
          (fun p : X × Y ↦ B.followerLoss p.1 p.2) hFcont x).mono fun _ h ↦ h.1)
      have hgt : B.followerValue x < B.followerLoss x y₀ := by
        have hle := ParametricOptimization.minimumValue_le B.followerSet
          (fun p : X × Y ↦ B.followerLoss p.1 p.2) (hKcomp x) hFcont hy₀.1
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hy₀_br : y₀ ∈ B.followerBR x := by
          rw [hbr_eq x]
          exact ⟨hy₀.1, heq.symm⟩
        have hle_p : B.leaderLoss x y₀ ≤ B.pessimisticLoss x :=
          le_csSup ((hL_bdd x).mono (image_mono fun _ h ↦ h.1)) ⟨y₀, hy₀_br, rfl⟩
        linarith [hy₀.2]
      refine ⟨B.followerLoss x y₀ - B.followerValue x, sub_pos.mpr hgt, fun {ε} hε hε_lt ↦ ?_⟩
      obtain ⟨yW, hyW⟩ := (B.weakFollowerBR_lhc hε hKcomp hKne hKuhc hKlhc hFcont).1 x
      refine csSup_le ⟨B.leaderLoss x yW, yW, hyW, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      by_contra hnot
      push Not at hnot
      have hy_bad : y ∈ bad := ⟨hy.1, hnot.le⟩
      have hF_le : B.followerLoss x y₀ ≤ B.followerLoss x y := hmin hy_bad
      linarith [hy.2]
    · refine ⟨1, zero_lt_one, fun {ε} hε _ ↦ ?_⟩
      obtain ⟨yW, hyW⟩ := (B.weakFollowerBR_lhc hε hKcomp hKne hKuhc hKlhc hFcont).1 x
      refine csSup_le ⟨B.leaderLoss x yW, yW, hyW, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      by_contra hnot
      push Not at hnot
      exact hbad_ne ⟨y, hy.1, hnot.le⟩
  -- Step 3: lower bound on pessimisticLoss '' leaderSet (via compactness of leaderSet + graph).
  have hG_comp : IsCompact (B.leaderSet ×ˢ (univ : Set Y) ∩ {p | p.2 ∈ B.followerSet p.1}) := by
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    have hfin_x : ∀ x ∈ B.leaderSet, ∃ (t : Finset ι) (V : Set X),
        IsOpen V ∧ x ∈ V ∧
        ∀ p ∈ V, ∀ y ∈ B.followerSet p, (p, y) ∈ ⋃ i ∈ t, U i := by
      intro x hx
      have hsub : ({x} ×ˢ B.followerSet x) ⊆ ⋃ i, U i := by
        rintro ⟨p, y⟩ ⟨hp, hy⟩
        rw [mem_singleton_iff] at hp; subst hp
        exact hcov ⟨⟨hx, mem_univ _⟩, hy⟩
      obtain ⟨t, ht⟩ := (isCompact_singleton.prod (hKcomp x)).elim_finite_subcover U hU hsub
      have hW_open : IsOpen (⋃ i ∈ t, U i) := isOpen_biUnion fun i _ ↦ hU i
      have hsub_K : {x} ×ˢ B.followerSet x ⊆ ⋃ i ∈ t, U i := by
        rintro ⟨p, y⟩ ⟨hp, hy⟩
        rw [mem_singleton_iff] at hp; subst hp
        exact ht ⟨mem_singleton p, hy⟩
      obtain ⟨V, W, hV, hW, hxV, hKW, hVW⟩ :=
        generalized_tube_lemma isCompact_singleton (hKcomp x) hW_open hsub_K
      have hev := hKuhc x W (hW.mem_nhdsSet.mpr hKW)
      rw [Filter.eventually_iff_exists_mem] at hev
      obtain ⟨V', hV'_nhds, hV'_sub⟩ := hev
      obtain ⟨V'', hV''_sub, hV''_open, hxV''⟩ := mem_nhds_iff.mp hV'_nhds
      refine ⟨t, V ∩ V'', hV.inter hV''_open, ⟨hxV (mem_singleton x), hxV''⟩,
        fun p hp y hy ↦ hVW ⟨hp.1, subset_of_mem_nhdsSet (hV'_sub p (hV''_sub hp.2)) hy⟩⟩
    choose t V hVopen hxV hcover using fun x (hx : x ∈ B.leaderSet) ↦ hfin_x x hx
    obtain ⟨s, hs⟩ := hXcomp.elim_finite_subcover
      (fun x : B.leaderSet ↦ V x.1 x.2) (fun x ↦ hVopen x.1 x.2)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩)
    classical
    refine ⟨s.biUnion (fun x ↦ t x.1 x.2), ?_⟩
    rintro ⟨p, y⟩ ⟨⟨hp, _⟩, hy⟩
    have hp_mem := hs hp; rw [mem_iUnion₂] at hp_mem
    obtain ⟨x, hxs, hpV⟩ := hp_mem
    have hpy := hcover x.1 x.2 p hpV y hy; rw [mem_iUnion₂] at hpy
    obtain ⟨i, hit, hiU⟩ := hpy
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hxs, hit⟩, hiU⟩
  have hG_ne : (B.leaderSet ×ˢ (univ : Set Y) ∩ {p | p.2 ∈ B.followerSet p.1}).Nonempty := by
    obtain ⟨x, hx⟩ := hXne; obtain ⟨y, hy⟩ := hKne x
    exact ⟨(x, y), ⟨hx, mem_univ _⟩, hy⟩
  obtain ⟨pmin, hpmin, hLmin⟩ := hG_comp.exists_isMinOn hG_ne (hLcont.mono inter_subset_right)
  have hp_bdd : BddBelow (B.pessimisticLoss '' B.leaderSet) := by
    refine ⟨B.leaderLoss pmin.1 pmin.2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hbr_ne x
    have h1 : B.leaderLoss pmin.1 pmin.2 ≤ B.leaderLoss x y :=
      hLmin (show (x, y) ∈ B.leaderSet ×ˢ (univ : Set Y) ∩ {p | p.2 ∈ B.followerSet p.1} from
        ⟨⟨hx, mem_univ _⟩, hy.1⟩)
    have h2 : B.leaderLoss x y ≤ B.pessimisticLoss x :=
      le_csSup ((hL_bdd x).mono (image_mono fun _ h ↦ h.1)) ⟨y, hy, rfl⟩
    exact h1.trans h2
  -- Step 4: prove Tendsto using Metric.tendsto_nhds.
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h_exists : ∃ x ∈ B.leaderSet,
      B.pessimisticLoss x < sInf (B.pessimisticLoss '' B.leaderSet) + δ / 2 := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hXne.image B.pessimisticLoss)
        (show sInf (B.pessimisticLoss '' B.leaderSet) <
          sInf (B.pessimisticLoss '' B.leaderSet) + δ / 2 by linarith)
    exact ⟨x, hx, hlt⟩
  obtain ⟨x₀, hx₀, hx₀_lt⟩ := h_exists
  obtain ⟨ε₀, hε₀, hε₀_le⟩ := hpw_lim x₀ (show 0 < δ / 2 by linarith)
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Ioo 0 ε₀, Ioo_mem_nhdsGT hε₀, fun ε hε ↦ ?_⟩
  have hlo : sInf (B.pessimisticLoss '' B.leaderSet) ≤
      sInf (B.epsPessimisticLoss ε '' B.leaderSet) := by
    refine le_csInf (hXne.image (B.epsPessimisticLoss ε)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le hp_bdd ⟨x, hx, rfl⟩).trans (hpw_le hε.1 x)
  have hbdd_ε : BddBelow (B.epsPessimisticLoss ε '' B.leaderSet) := by
    refine ⟨sInf (B.pessimisticLoss '' B.leaderSet), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le hp_bdd ⟨x, hx, rfl⟩).trans (hpw_le hε.1 x)
  have hhi : sInf (B.epsPessimisticLoss ε '' B.leaderSet) ≤
      B.epsPessimisticLoss ε x₀ := csInf_le hbdd_ε ⟨x₀, hx₀, rfl⟩
  have hhi' : B.epsPessimisticLoss ε x₀ ≤ B.pessimisticLoss x₀ + δ / 2 := hε₀_le hε.1 hε.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end BergeStackelberg

section ReflexiveBanachStackelberg

/-- **Infinite-dimensional Stackelberg equilibrium existence on reflexive Banach spaces (`10.09`).**
Let `E, F` be arbitrary reflexive real normed spaces (no finite-dimensionality or separability
assumed), let `X₀ ⊆ E` and `Y₀ ⊆ F` be nonempty bounded closed convex strategy sets, and let the
leader loss be weakly lower semicontinuous and the follower loss be weakly continuous on
`(toWeakSpace '' X₀) × (toWeakSpace '' Y₀)`. Then an optimistic Stackelberg equilibrium exists.

Adapted from [brezis2011]; differs from the finite-dimensional existence theorem by replacing
norm compactness with Banach–Alaoglu weak compactness in reflexive spaces. -/
@[main_result, cite brezis2011 "Theorem 3.7, weak compactness in reflexive spaces"
  (relation := adapted)]
theorem exists_optimistic_stackelberg_reflexive
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsReflexive ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace.IsReflexive ℝ F]
    (B : BilevelProblem E F) {X₀ : Set E} {Y₀ : Set F}
    (hXbdd : Bornology.IsBounded X₀) (hXcl : IsClosed X₀) (hXconv : Convex ℝ X₀)
    (hXne : X₀.Nonempty)
    (hYbdd : Bornology.IsBounded Y₀) (hYcl : IsClosed Y₀) (hYconv : Convex ℝ Y₀)
    (hYne : Y₀.Nonempty)
    (hLset : B.leaderSet = X₀) (hFset : ∀ x, B.followerSet x = Y₀)
    (hLlsc : LowerSemicontinuousOn
      (fun p : WeakSpace ℝ E × WeakSpace ℝ F ↦
        B.leaderLoss ((toWeakSpace ℝ E).symm p.1) ((toWeakSpace ℝ F).symm p.2))
      ((toWeakSpace ℝ E '' X₀) ×ˢ (toWeakSpace ℝ F '' Y₀)))
    (hFcont : ContinuousOn
      (fun p : WeakSpace ℝ E × WeakSpace ℝ F ↦
        B.followerLoss ((toWeakSpace ℝ E).symm p.1) ((toWeakSpace ℝ F).symm p.2))
      ((toWeakSpace ℝ E '' X₀) ×ˢ (toWeakSpace ℝ F '' Y₀))) :
    ∃ p, B.IsOptimisticStackelberg p := by
  let eE := toWeakSpace ℝ E
  let eF := toWeakSpace ℝ F
  let BW : BilevelProblem (WeakSpace ℝ E) (WeakSpace ℝ F) := {
    leaderSet := eE '' X₀
    followerSet := fun _ ↦ eF '' Y₀
    leaderLoss := fun x y ↦ B.leaderLoss (eE.symm x) (eF.symm y)
    followerLoss := fun x y ↦ B.followerLoss (eE.symm x) (eF.symm y) }
  have hXW_comp : IsCompact (eE '' X₀) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image hXbdd hXcl hXconv
  have hYW_comp : IsCompact (eF '' Y₀) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image hYbdd hYcl hYconv
  have hXW_ne : (eE '' X₀).Nonempty := hXne.image eE
  have hYW_ne : (eF '' Y₀).Nonempty := hYne.image eF
  -- Show BW.optimisticFeasibleSet is nonempty and compact, then minimize the weakly LSC leaderLoss.
  let G : Set (WeakSpace ℝ E × WeakSpace ℝ F) := (eE '' X₀) ×ˢ (eF '' Y₀)
  have hG_comp : IsCompact G := hXW_comp.prod hYW_comp
  have hopt_ne : BW.optimisticFeasibleSet.Nonempty := by
    obtain ⟨x, hx⟩ := hXW_ne
    have hFy_cont : ContinuousOn (BW.followerLoss x) (eF '' Y₀) :=
      hFcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩
    obtain ⟨y, hy, hmin⟩ := hYW_comp.exists_isMinOn hYW_ne hFy_cont
    exact ⟨(x, y), hx, hy, hmin⟩
  have hopt_sub : BW.optimisticFeasibleSet ⊆ G := fun ⟨_, _⟩ ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩
  have hopt_closed_sub :
      IsClosed ((Subtype.val : G → WeakSpace ℝ E × WeakSpace ℝ F) ⁻¹'
        BW.optimisticFeasibleSet) := by
    have heq : (Subtype.val : G → WeakSpace ℝ E × WeakSpace ℝ F) ⁻¹' BW.optimisticFeasibleSet =
        ⋂ y' ∈ eF '' Y₀,
          (fun q : G ↦ BW.followerLoss q.1.1 q.1.2 - BW.followerLoss q.1.1 y') ⁻¹' Iic 0 := by
      ext ⟨⟨x, y⟩, hx, hy⟩
      simp only [mem_preimage, mem_iInter, mem_Iic, sub_nonpos,
        BilevelProblem.optimisticFeasibleSet, BilevelProblem.followerBR, mem_ofPred_eq, BW]
      exact ⟨fun ⟨_, _, hmin⟩ y' hy' ↦ hmin hy', fun hmin ↦ ⟨hx, hy, hmin⟩⟩
    rw [heq]
    refine isClosed_biInter fun y' hy' ↦ ?_
    have h1 : Continuous fun q : G ↦ BW.followerLoss q.1.1 q.1.2 := hFcont.domRestrict
    have h2 : Continuous fun q : G ↦ BW.followerLoss q.1.1 y' :=
      continuousOn_univ.mp (hFcont.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).continuousOn
        fun (q : G) _ ↦ ⟨q.2.1, hy'⟩)
    exact isClosed_Iic.preimage (h1.sub h2)
  have : CompactSpace G := isCompact_iff_compactSpace.mp hG_comp
  have hopt_comp : IsCompact BW.optimisticFeasibleSet := by
    have himg : Subtype.val ''
        ((Subtype.val : G → WeakSpace ℝ E × WeakSpace ℝ F) ⁻¹' BW.optimisticFeasibleSet) =
        BW.optimisticFeasibleSet := by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hopt_sub]
    rw [← himg]
    exact hopt_closed_sub.isCompact.image continuous_subtype_val
  obtain ⟨⟨xw, yw⟩, hmem, hmin⟩ :=
    exists_isMinOn_of_lscOn hopt_comp hopt_ne (hLlsc.mono hopt_sub)
  refine ⟨(eE.symm xw, eF.symm yw), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rcases hmem.1 with ⟨x, hx, rfl⟩
      simpa [hLset] using hx
    · rcases hmem.2.1 with ⟨y, hy, rfl⟩
      simpa [hFset] using hy
    · intro z hz
      rw [hFset] at hz
      have := hmem.2.2 (show eF z ∈ eF '' Y₀ from ⟨z, hz, rfl⟩)
      simpa [BW] using this
  · intro ⟨x', y'⟩ ⟨hx', hy', hbr'⟩
    have hx'w : eE x' ∈ eE '' X₀ := ⟨x', hLset ▸ hx', rfl⟩
    have hy'w : eF y' ∈ eF '' Y₀ := ⟨y', hFset x' ▸ hy', rfl⟩
    have hbr'w : IsMinOn (BW.followerLoss (eE x')) (eF '' Y₀) (eF y') := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [BW] using hbr' (hFset x' ▸ hz)
    have := hmin (show (eE x', eF y') ∈ BW.optimisticFeasibleSet from ⟨hx'w, hy'w, hbr'w⟩)
    simpa [BW, eE, eF] using this

end ReflexiveBanachStackelberg

section StochasticStackelberg

/-- **Two-stage stochastic optimistic Stackelberg equilibrium existence (`10.09`).** Given an
arbitrary measure space `(Ω, μ)`, compact nonempty leader and follower sets `X₀, Y₀` in arbitrary
first-countable topological spaces `X, Y`, and random losses `L ω x y`, `F ω x y` that are
a.e. jointly continuous on `X₀ × Y₀` with integrable dominating envelopes `ML, MF ∈ L¹(μ)`, the
expected-loss bilevel game admits an optimistic Stackelberg equilibrium.

Adapted from [berge1963]; differs from the deterministic maximum theorem by combining Lebesgue
dominated convergence with compact-graph Stackelberg existence on arbitrary measure spaces. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem exists_stochastic_optimistic_stackelberg
    {Ω X Y : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    {X₀ : Set X} {Y₀ : Set Y}
    (hXcomp : IsCompact X₀) (hXne : X₀.Nonempty)
    (hYcomp : IsCompact Y₀) (hYne : Y₀.Nonempty)
    (L F : Ω → X → Y → ℝ)
    (ML MF : Ω → ℝ) (hML : Integrable ML μ) (hMF : Integrable MF μ)
    (hLmeas : ∀ p ∈ X₀ ×ˢ Y₀, AEStronglyMeasurable (fun ω ↦ L ω p.1 p.2) μ)
    (hFmeas : ∀ p ∈ X₀ ×ˢ Y₀, AEStronglyMeasurable (fun ω ↦ F ω p.1 p.2) μ)
    (hLbound : ∀ p ∈ X₀ ×ˢ Y₀, ∀ᵐ ω ∂μ, ‖L ω p.1 p.2‖ ≤ ML ω)
    (hFbound : ∀ p ∈ X₀ ×ˢ Y₀, ∀ᵐ ω ∂μ, ‖F ω p.1 p.2‖ ≤ MF ω)
    (hLcont : ∀ᵐ ω ∂μ, ContinuousOn (fun p : X × Y ↦ L ω p.1 p.2) (X₀ ×ˢ Y₀))
    (hFcont : ∀ᵐ ω ∂μ, ContinuousOn (fun p : X × Y ↦ F ω p.1 p.2) (X₀ ×ˢ Y₀)) :
    let B : BilevelProblem X Y := {
      leaderSet := X₀
      followerSet := fun _ ↦ Y₀
      leaderLoss := fun x y ↦ ∫ ω, L ω x y ∂μ
      followerLoss := fun x y ↦ ∫ ω, F ω x y ∂μ }
    ∃ p, B.IsOptimisticStackelberg p := by
  intro B
  have hEL : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2) (X₀ ×ˢ Y₀) := by
    intro p hp
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := ML) ?_ ?_ hML ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hLmeas q hq
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hLbound q hq
    · filter_upwards [hLcont] with ω hω
      exact hω p hp
  have hEF : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2) (X₀ ×ˢ Y₀) := by
    intro p hp
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := MF) ?_ ?_ hMF ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hFmeas q hq
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hFbound q hq
    · filter_upwards [hFcont] with ω hω
      exact hω p hp
  exact B.exists_isOptimisticStackelberg hXcomp hXne hYcomp hYne
    (fun _ ↦ rfl) rfl hEL hEF

end StochasticStackelberg

section ParametricStackelbergStability

/-- **Parametric stability of optimistic Stackelberg equilibria (`10.09`).** For a family of
bilevel problems `B t` indexed by an arbitrary topological space `T`, if the optimistic feasible
correspondence `t ↦ (B t).optimisticFeasibleSet` is continuous (upper and lower hemicontinuous)
with nonempty compact values and the leader loss is jointly continuous on the feasible graph, then
the optimal optimistic Stackelberg leader value is continuous in `t` and the equilibrium set is
upper hemicontinuous with nonempty compact values.

Adapted from [berge1963]; differs from the static maximum theorem by applying Berge stability to
the parameter-dependent leader–follower equilibrium correspondence. -/
@[main_result, cite berge1963 "Chapter VI, Section 3" (relation := adapted)]
theorem optimistic_stackelberg_value_continuous_berge
    {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    (B : T → BilevelProblem X Y)
    (hcomp : ∀ t, IsCompact (B t).optimisticFeasibleSet)
    (hne : ∀ t, (B t).optimisticFeasibleSet.Nonempty)
    (huhc : UpperHemicontinuous fun t ↦ (B t).optimisticFeasibleSet)
    (hlhc : LowerHemicontinuous fun t ↦ (B t).optimisticFeasibleSet)
    (hLcont : ContinuousOn (fun q : T × (X × Y) ↦ (B q.1).leaderLoss q.2.1 q.2.2)
      {q | q.2 ∈ (B q.1).optimisticFeasibleSet}) :
    Continuous (ParametricOptimization.minimumValue
        (fun t ↦ (B t).optimisticFeasibleSet)
        (fun q : T × (X × Y) ↦ (B q.1).leaderLoss q.2.1 q.2.2)) ∧
      UpperHemicontinuous (fun t ↦ {p | (B t).IsOptimisticStackelberg p}) ∧
      ∀ t, {p | (B t).IsOptimisticStackelberg p}.Nonempty ∧
        IsCompact {p | (B t).IsOptimisticStackelberg p} := by
  let K : T → Set (X × Y) := fun t ↦ (B t).optimisticFeasibleSet
  let L : T × (X × Y) → ℝ := fun q ↦ (B q.1).leaderLoss q.2.1 q.2.2
  have hv := ParametricOptimization.berge_continuous_minimumValue K L hcomp hne huhc hlhc hLcont
  have hmin_uhc :=
    ParametricOptimization.berge_upperHemicontinuous_minimizers K L hcomp hne huhc hlhc hLcont
  have heq : (fun t ↦ {p | (B t).IsOptimisticStackelberg p}) =
      ParametricOptimization.minimizers K L := by
    funext t
    ext p
    simp only [BilevelProblem.IsOptimisticStackelberg, ParametricOptimization.minimizers,
      mem_ofPred_eq, K, L]
    constructor
    · rintro ⟨hp, hmin⟩
      have hleast : IsLeast ((fun q ↦ (B t).leaderLoss q.1 q.2) '' (B t).optimisticFeasibleSet)
          ((B t).leaderLoss p.1 p.2) := by
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact hmin hq
      exact ⟨hp, hleast.csInf_eq.symm⟩
    · rintro ⟨hp, heq_v⟩
      refine ⟨hp, fun q hq ↦ ?_⟩
      change (B t).leaderLoss p.1 p.2 ≤ (B t).leaderLoss q.1 q.2
      rw [heq_v]
      exact ParametricOptimization.minimumValue_le K L (hcomp t) hLcont hq
  refine ⟨hv, heq ▸ hmin_uhc, fun t ↦ ?_⟩
  rw [congrFun heq t]
  exact ⟨ParametricOptimization.minimizers_nonempty K L (hcomp t) (hne t) hLcont,
    ParametricOptimization.isCompact_minimizers K L (hcomp t) hLcont⟩

end ParametricStackelbergStability

end OptimizationDynamics.Game
