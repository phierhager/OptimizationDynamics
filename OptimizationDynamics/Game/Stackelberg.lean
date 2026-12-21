/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stability
import OptimizationDynamics.Meta.Provenance

/-!
# Stackelberg games and bilevel game formulations

This module formalizes bilevel optimization / leader-follower games (`BilevelProblem`), optimistic
and pessimistic Stackelberg equilibria, single-level value-function reformulations, multi-follower
Stackelberg–Nash games (MPECs), and Stackelberg leadership dominance over Nash equilibria:

1. **Value-function reformulation (`10.10`)**: `optimisticStackelberg_iff_valueFunction` shows
   that an optimistic Stackelberg equilibrium is equivalent to minimizing the leader's loss subject
   to the lower-level value-function constraint `followerLoss x y ≤ followerValue x`.
2. **Existence of Stackelberg equilibria (`10.09`, `10.10`)**: both for coupled compact
   follower sets with upper-semicontinuous follower value
   (`exists_isOptimisticStackelberg_of_compact_graph`) and unconditionally for constant nonempty
   compact follower sets (`exists_isOptimisticStackelberg`), as well as pessimistic existence
   under unique follower responses (`exists_isPessimisticStackelberg_of_unique_follower`).
3. **Leader advantage and Stackelberg–Nash existence (`10.09`, `10.10`)**:
   `stackelberg_le_nash_leaderLoss` shows that the optimistic Stackelberg leader loss never exceeds
   any Nash equilibrium's leader loss, and `exists_stackelbergNash_equilibrium` proves existence of
   an optimistic Stackelberg–Nash equilibrium with finitely many coupled followers via
   `Game.isClosed_graph_nashCorrespondence`.
-/

@[expose] public section

open Set Topology

namespace OptimizationDynamics.Game

section BilevelAndStackelberg

/-- A general bilevel (leader-follower) game problem. The leader chooses `x ∈ leaderSet`, and the
follower responds with `y ∈ followerSet x` minimizing `followerLoss x y`. -/
structure BilevelProblem (X Y : Type*) where
  /-- Admissible strategy set for the leader. -/
  leaderSet : Set X
  /-- Leader-dependent admissible strategy set for the follower. -/
  followerSet : X → Set Y
  /-- Leader's objective (to minimize). -/
  leaderLoss : X → Y → ℝ
  /-- Follower's objective (to minimize given `x`). -/
  followerLoss : X → Y → ℝ

namespace BilevelProblem

variable {X Y : Type*} (B : BilevelProblem X Y)

/-- Follower's optimal response set given leader decision `x`. -/
def followerBR (x : X) : Set Y :=
  {y ∈ B.followerSet x | IsMinOn (B.followerLoss x) (B.followerSet x) y}

/-- Lower-level optimal value function `v(x) = inf_{y ∈ followerSet x} followerLoss x y`. -/
noncomputable def followerValue (x : X) : ℝ :=
  sInf (B.followerLoss x '' B.followerSet x)

/-- Joint feasible set of the optimistic Stackelberg problem (the graph of `followerBR` restricted
to `leaderSet`). -/
def optimisticFeasibleSet : Set (X × Y) :=
  {p | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerBR p.1}

/-- An *optimistic Stackelberg equilibrium* `(x, y)` minimizes `leaderLoss` jointly over all pairs
where the leader plays `x ∈ leaderSet` and the follower plays a best response `y ∈ followerBR x`. -/
def IsOptimisticStackelberg (p : X × Y) : Prop :=
  p ∈ B.optimisticFeasibleSet ∧ IsMinOn (fun q ↦ B.leaderLoss q.1 q.2) B.optimisticFeasibleSet p

/-- Pessimistic worst-case leader loss against follower best responses to `x`. -/
noncomputable def pessimisticLoss (x : X) : ℝ :=
  sSup (B.leaderLoss x '' B.followerBR x)

/-- A *pessimistic Stackelberg equilibrium* `x ∈ leaderSet` minimizes the worst-case leader loss
over `followerBR x`. -/
def IsPessimisticStackelberg (x : X) : Prop :=
  x ∈ B.leaderSet ∧ IsMinOn B.pessimisticLoss B.leaderSet x

lemma followerBR_subset_followerSet (x : X) : B.followerBR x ⊆ B.followerSet x :=
  fun _ h ↦ h.1

lemma followerLoss_eq_followerValue {x : X} {y : Y} (hy : y ∈ B.followerBR x) :
    B.followerLoss x y = B.followerValue x := by
  refine le_antisymm ?_ (csInf_le ⟨B.followerLoss x y, ?_⟩ ⟨y, hy.1, rfl⟩)
  · refine le_csInf ⟨B.followerLoss x y, y, hy.1, rfl⟩ ?_
    rintro _ ⟨y', hy', rfl⟩
    exact hy.2 hy'
  · rintro _ ⟨y', hy', rfl⟩
    exact hy.2 hy'

/-- **Single-level value-function reformulation (`10.10`).** When the lower-level objective is
bounded below on `B.followerSet x` for each `x ∈ B.leaderSet`, optimistic Stackelberg equilibria
coincide with global minimizers of `leaderLoss` subject to `followerLoss x y ≤ followerValue x`. -/
@[main_result, folklore]
theorem optimisticStackelberg_iff_valueFunction
    (hbdd : ∀ x ∈ B.leaderSet, BddBelow (B.followerLoss x '' B.followerSet x)) (p : X × Y) :
    B.IsOptimisticStackelberg p ↔
      (p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1 ∧
        B.followerLoss p.1 p.2 ≤ B.followerValue p.1) ∧
      IsMinOn (fun q : X × Y ↦ B.leaderLoss q.1 q.2)
        {q | q.1 ∈ B.leaderSet ∧ q.2 ∈ B.followerSet q.1 ∧
          B.followerLoss q.1 q.2 ≤ B.followerValue q.1} p := by
  have heq : B.optimisticFeasibleSet =
      {q : X × Y | q.1 ∈ B.leaderSet ∧ q.2 ∈ B.followerSet q.1 ∧
        B.followerLoss q.1 q.2 ≤ B.followerValue q.1} := by
    ext ⟨x, y⟩
    simp only [optimisticFeasibleSet, mem_ofPred_eq, followerBR]
    constructor
    · rintro ⟨hx, hy, hmin⟩
      exact ⟨hx, hy, (B.followerLoss_eq_followerValue ⟨hy, hmin⟩).le⟩
    · rintro ⟨hx, hy, hle⟩
      refine ⟨hx, hy, fun y' hy' ↦ ?_⟩
      exact hle.trans (csInf_le (hbdd x hx) ⟨y', hy', rfl⟩)
  simp only [IsOptimisticStackelberg, heq, mem_ofPred_eq]

/-- **Optimistic Stackelberg equilibrium existence for coupled bilevel games (`10.09`, `10.10`).**
If the joint domain `G = {(x, y) | x ∈ leaderSet ∧ y ∈ followerSet x}` is compact, `leaderLoss` and
`followerLoss` are continuous on `G`, `followerValue` is upper semicontinuous on `leaderSet`, and
at least one leader-follower best-response pair exists, then an optimistic Stackelberg equilibrium
exists. -/
@[main_result, folklore]
theorem exists_isOptimisticStackelberg_of_compact_graph [TopologicalSpace X] [TopologicalSpace Y]
    (hGcomp : IsCompact {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1})
    (hne : B.optimisticFeasibleSet.Nonempty)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2)
      {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1})
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2)
      {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1})
    (husc : UpperSemicontinuousOn B.followerValue B.leaderSet)
    (hbdd : ∀ x ∈ B.leaderSet, BddBelow (B.followerLoss x '' B.followerSet x)) :
    ∃ p, B.IsOptimisticStackelberg p := by
  let G : Set (X × Y) := {p | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1}
  have hsub : B.optimisticFeasibleSet ⊆ G := fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hopt_eq : B.optimisticFeasibleSet =
      G ∩ (fun p : X × Y ↦ B.followerLoss p.1 p.2 - B.followerValue p.1) ⁻¹' Iic 0 := by
    ext ⟨x, y⟩
    simp only [optimisticFeasibleSet, G, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic,
      sub_nonpos, followerBR]
    constructor
    · rintro ⟨hx, hy, hmin⟩
      exact ⟨⟨hx, hy⟩, (B.followerLoss_eq_followerValue ⟨hy, hmin⟩).le⟩
    · rintro ⟨⟨hx, hy⟩, hle⟩
      exact ⟨hx, hy, fun y' hy' ↦ hle.trans (csInf_le (hbdd x hx) ⟨y', hy', rfl⟩)⟩
  have hdiff_lsc : LowerSemicontinuousOn
      (fun p : X × Y ↦ B.followerLoss p.1 p.2 - B.followerValue p.1) G := by
    have h1 : LowerSemicontinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2) G :=
      hFcont.lowerSemicontinuousOn
    have h2 : LowerSemicontinuousOn (fun p : X × Y ↦ -B.followerValue p.1) G := by
      have huscG : UpperSemicontinuousOn (fun p : X × Y ↦ B.followerValue p.1) G :=
        husc.comp continuousOn_fst fun p hp ↦ hp.1
      intro p hp b hb
      exact (huscG p hp (-b) (lt_neg.mp hb)).mono fun q hq ↦ lt_neg.mp hq
    simpa only [sub_eq_add_neg] using h1.add h2
  have hopt_comp : IsCompact B.optimisticFeasibleSet := by
    rw [hopt_eq]
    exact hdiff_lsc.isCompact_inter_preimage_Iic hGcomp 0
  obtain ⟨p, hp, hmin⟩ := hopt_comp.exists_isMinOn hne (hLcont.mono hsub)
  exact ⟨p, hp, hmin⟩

/-- **Optimistic Stackelberg equilibrium existence (`10.09`, `10.10`).** For nonempty compact
leader set `X₀` and constant nonempty compact follower set `Y₀`, every jointly continuous
leader-follower loss pair admits an optimistic Stackelberg equilibrium. -/
@[main_result, folklore]
theorem exists_isOptimisticStackelberg [TopologicalSpace X] [TopologicalSpace Y]
    {X₀ : Set X} {Y₀ : Set Y}
    (hXcomp : IsCompact X₀) (hXne : X₀.Nonempty)
    (hYcomp : IsCompact Y₀) (hYne : Y₀.Nonempty)
    (hFset : ∀ x, B.followerSet x = Y₀) (hLset : B.leaderSet = X₀)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2) (X₀ ×ˢ Y₀))
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2) (X₀ ×ˢ Y₀)) :
    ∃ p, B.IsOptimisticStackelberg p := by
  have hG_eq : {p : X × Y | p.1 ∈ B.leaderSet ∧ p.2 ∈ B.followerSet p.1} = X₀ ×ˢ Y₀ := by
    ext ⟨x, y⟩
    simp [hLset, hFset]
  have hne : B.optimisticFeasibleSet.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    have hFy_cont : ContinuousOn (B.followerLoss x) Y₀ := by
      refine hFcont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro y hy
      exact ⟨hx, hy⟩
    obtain ⟨y, hy, hmin⟩ := hYcomp.exists_isMinOn hYne hFy_cont
    refine ⟨(x, y), ?_, ?_⟩
    · rwa [hLset]
    · refine ⟨(hFset x).symm ▸ hy, ?_⟩
      rwa [hFset x]
  let G : Set (X × Y) := X₀ ×ˢ Y₀
  have hGcomp : IsCompact G := hXcomp.prod hYcomp
  have hopt_sub : B.optimisticFeasibleSet ⊆ G := by
    intro ⟨x, y⟩ ⟨hx, hy, _⟩
    exact ⟨hLset ▸ hx, hFset x ▸ hy⟩
  have hopt_closed_sub : IsClosed ((Subtype.val : G → X × Y) ⁻¹' B.optimisticFeasibleSet) := by
    have heq : (Subtype.val : G → X × Y) ⁻¹' B.optimisticFeasibleSet =
        ⋂ y' ∈ Y₀,
          (fun q : G ↦ B.followerLoss q.1.1 q.1.2 - B.followerLoss q.1.1 y') ⁻¹' Iic 0 := by
      ext ⟨⟨x, y⟩, hx, hy⟩
      simp only [mem_preimage, mem_iInter, mem_Iic, sub_nonpos, optimisticFeasibleSet, followerBR,
        mem_ofPred_eq, hLset, hFset]
      refine ⟨fun ⟨_, _, hmin⟩ y' hy' ↦ hmin hy', fun hmin ↦ ⟨hx, hy, hmin⟩⟩
    rw [heq]
    refine isClosed_biInter fun y' hy' ↦ ?_
    have hcont_sub : Continuous
        (fun q : G ↦ B.followerLoss q.1.1 q.1.2 - B.followerLoss q.1.1 y') := by
      have h1 : Continuous fun q : G ↦ B.followerLoss q.1.1 q.1.2 :=
        hFcont.domRestrict
      have h2 : Continuous fun q : G ↦ B.followerLoss q.1.1 y' :=
        continuousOn_univ.mp (hFcont.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).continuousOn
          fun (q : G) _ ↦ ⟨q.2.1, hy'⟩)
      exact h1.sub h2
    exact isClosed_Iic.preimage hcont_sub
  have : CompactSpace G := isCompact_iff_compactSpace.mp hGcomp
  have hopt_comp : IsCompact B.optimisticFeasibleSet := by
    have himg : Subtype.val '' ((Subtype.val : G → X × Y) ⁻¹' B.optimisticFeasibleSet) =
        B.optimisticFeasibleSet := by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hopt_sub]
    rw [← himg]
    exact hopt_closed_sub.isCompact.image continuous_subtype_val
  obtain ⟨p, hp, hmin⟩ := hopt_comp.exists_isMinOn hne (hLcont.mono hopt_sub)
  exact ⟨p, hp, hmin⟩

/-- **Optimistic vs. pessimistic Stackelberg inequality (`10.09`).** At any follower best response
with bounded pessimistic loss, the optimistic leader loss is at most the pessimistic loss;
consequently the optimal optimistic leader value never exceeds the optimal pessimistic value. -/
@[main_result, folklore]
theorem optimistic_le_pessimistic {xO xP : X} {yO : Y}
    (hO : B.IsOptimisticStackelberg (xO, yO))
    (hP : B.IsPessimisticStackelberg xP)
    (hyP : ∃ yP, yP ∈ B.followerBR xP)
    (hbdd : BddAbove (B.leaderLoss xP '' B.followerBR xP)) :
    B.leaderLoss xO yO ≤ B.pessimisticLoss xP := by
  obtain ⟨yP, hyP⟩ := hyP
  have h1 : B.leaderLoss xO yO ≤ B.leaderLoss xP yP :=
    hO.2 (show (xP, yP) ∈ B.optimisticFeasibleSet from ⟨hP.1, hyP⟩)
  have h2 : B.leaderLoss xP yP ≤ B.pessimisticLoss xP := le_csSup hbdd ⟨yP, hyP, rfl⟩
  exact h1.trans h2

/-- **Pessimistic Stackelberg equilibrium existence under unique follower response (`10.09`).**
When the follower has a unique best response `y*(x)` for every `x ∈ X₀`, the optimistic and
pessimistic Stackelberg problems agree (`pessimisticLoss x = leaderLoss x (y* x)`) and a
pessimistic Stackelberg equilibrium exists under compact `X₀`, `Y₀` and continuous losses. -/
@[main_result, folklore]
theorem exists_isPessimisticStackelberg_of_unique_follower [TopologicalSpace X] [TopologicalSpace Y]
    {X₀ : Set X} {Y₀ : Set Y}
    (hXcomp : IsCompact X₀) (hXne : X₀.Nonempty)
    (hYcomp : IsCompact Y₀) (hYne : Y₀.Nonempty)
    (hFset : ∀ x, B.followerSet x = Y₀) (hLset : B.leaderSet = X₀)
    (hLcont : ContinuousOn (fun p : X × Y ↦ B.leaderLoss p.1 p.2) (X₀ ×ˢ Y₀))
    (hFcont : ContinuousOn (fun p : X × Y ↦ B.followerLoss p.1 p.2) (X₀ ×ˢ Y₀))
    (huniq : ∀ x ∈ X₀, ∀ ⦃y₁ y₂⦄, y₁ ∈ B.followerBR x → y₂ ∈ B.followerBR x → y₁ = y₂) :
    ∃ x, B.IsPessimisticStackelberg x := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmin⟩ := B.exists_isOptimisticStackelberg
    hXcomp hXne hYcomp hYne hFset hLset hLcont hFcont
  have hpess_eq : ∀ x' ∈ B.leaderSet, ∀ y' ∈ B.followerBR x',
      B.pessimisticLoss x' = B.leaderLoss x' y' := by
    intro x' hx' y' hy'
    have himg : B.leaderLoss x' '' B.followerBR x' = {B.leaderLoss x' y'} := by
      ext r
      simp only [mem_image, mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨y', hy', hr.symm⟩⟩
      rintro ⟨z, hz, rfl⟩
      have hzx : z = y' := huniq x' (hLset ▸ hx') hz hy'
      rw [hzx]
    rw [pessimisticLoss, himg, csSup_singleton]
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  have hFy'_cont : ContinuousOn (B.followerLoss x') Y₀ := by
    refine hFcont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro z hz
    exact ⟨hLset ▸ hx', hz⟩
  obtain ⟨y', hy'0, hmin'⟩ := hYcomp.exists_isMinOn hYne hFy'_cont
  have hy' : y' ∈ B.followerBR x' := ⟨(hFset x').symm ▸ hy'0, by rwa [hFset x']⟩
  change B.pessimisticLoss x ≤ B.pessimisticLoss x'
  rw [hpess_eq x hx y hy, hpess_eq x' hx' y' hy']
  exact hmin (show (x', y') ∈ B.optimisticFeasibleSet from ⟨hx', hy'⟩)

end BilevelProblem

section LeadershipAndMultiFollower

/-- **Stackelberg leader advantage over Nash equilibria (`10.09`).** In any two-player game
(`Bool`), an optimistic Stackelberg leader (`false`) never attains a higher loss than in any pure
Nash equilibrium of the simultaneous game. -/
@[main_result, folklore]
theorem stackelberg_le_nash_leaderLoss {E : Bool → Type*} (G : Game Bool E)
    {p : E false × E true} {xNE : ∀ b, E b}
    (hS : ({
      leaderSet := G.strategies false
      followerSet := fun _ ↦ G.strategies true
      leaderLoss := fun x y ↦ G.loss false (fun b ↦ match b with | false => x | true => y)
      followerLoss := fun x y ↦ G.loss true (fun b ↦ match b with | false => x | true => y) } :
        BilevelProblem (E false) (E true)).IsOptimisticStackelberg p)
    (hNE : G.IsNashEquilibrium xNE) :
    G.loss false (fun b ↦ match b with | false => p.1 | true => p.2) ≤ G.loss false xNE := by
  have hmem_L : xNE false ∈ G.strategies false := (G.mem_profiles.mp hNE.1) false
  have hmem_F : xNE true ∈ G.strategies true := (G.mem_profiles.mp hNE.1) true
  have hbr_F : xNE true ∈ ({
      leaderSet := G.strategies false
      followerSet := fun _ ↦ G.strategies true
      leaderLoss := fun x y ↦ G.loss false (fun b ↦ match b with | false => x | true => y)
      followerLoss := fun x y ↦ G.loss true (fun b ↦ match b with | false => x | true => y) } :
        BilevelProblem (E false) (E true)).followerBR (xNE false) := by
    refine ⟨hmem_F, fun z hz ↦ ?_⟩
    have h1 := hNE.2 true (y := z) hz
    have heq1 : (fun b : Bool ↦ match b with | false => xNE false | true => xNE true) = xNE := by
      ext b; cases b <;> rfl
    have heq2 : (fun b : Bool ↦ match b with | false => xNE false | true => z) =
        Game.deviate xNE true z := by
      ext b; cases b <;> simp [Game.deviate]
    change G.loss true (fun b ↦ match b with | false => xNE false | true => xNE true) ≤
      G.loss true (fun b ↦ match b with | false => xNE false | true => z)
    rwa [heq1, heq2]
  have hmin : G.loss false (fun b ↦ match b with | false => p.1 | true => p.2) ≤
      G.loss false (fun b ↦ match b with | false => xNE false | true => xNE true) :=
    hS.2 (show (xNE false, xNE true) ∈ _ from ⟨hmem_L, hbr_F⟩)
  have heq : (fun b : Bool ↦ match b with | false => xNE false | true => xNE true) = xNE := by
    ext b; cases b <;> rfl
  rwa [heq] at hmin

/-- **Multi-follower Stackelberg–Nash (MPEC) existence (`10.09`, `10.10`).** Given a leader with
nonempty compact feasible set `X₀`, `n` coupled followers with closed compact strategy sets `S i`
and jointly continuous losses `ℓ x i y`, if every parameter `x ∈ X₀` admits at least one follower
Nash equilibrium, then the optimistic Stackelberg–Nash game attains a minimum leader loss on the
equilibrium graph `{(x, y) | x ∈ X₀ ∧ y ∈ Game.nashCorrespondence S ℓ x}`. -/
@[main_result, folklore]
theorem exists_stackelbergNash_equilibrium {X : Type*} {ι : Type*} [DecidableEq ι]
    {E : ι → Type*} [TopologicalSpace X] [∀ i, TopologicalSpace (E i)]
    {X₀ : Set X} (hXcomp : IsCompact X₀) (S : ∀ i, Set (E i))
    (hS : ∀ i, IsClosed (S i)) (hSc : ∀ i, IsCompact (S i))
    (leaderLoss : X → (∀ i, E i) → ℝ)
    (ℓ : X → ι → (∀ j, E j) → ℝ)
    (hLcont : ContinuousOn (fun p : X × (∀ i, E i) ↦ leaderLoss p.1 p.2)
      (X₀ ×ˢ Set.univ.pi S))
    (hℓ : ∀ i, Continuous fun p : X × (∀ j, E j) ↦ ℓ p.1 i p.2)
    (hne : ∃ p : X × (∀ i, E i), p.1 ∈ X₀ ∧ p.2 ∈ Game.nashCorrespondence S ℓ p.1) :
    ∃ p : X × (∀ i, E i), p.1 ∈ X₀ ∧ p.2 ∈ Game.nashCorrespondence S ℓ p.1 ∧
      IsMinOn (fun q : X × (∀ i, E i) ↦ leaderLoss q.1 q.2)
        {q | q.1 ∈ X₀ ∧ q.2 ∈ Game.nashCorrespondence S ℓ q.1} p := by
  let F : Set (X × (∀ i, E i)) := {q | q.1 ∈ X₀ ∧ q.2 ∈ Game.nashCorrespondence S ℓ q.1}
  let G : Set (X × (∀ i, E i)) := X₀ ×ˢ Set.univ.pi S
  have hGcomp : IsCompact G := hXcomp.prod (isCompact_univ_pi hSc)
  have hsub : F ⊆ G := fun q hq ↦ ⟨hq.1, Game.nashCorrespondence_subset q.1 hq.2⟩
  have hclosed_graph : IsClosed {q : X × (∀ i, E i) | q.2 ∈ Game.nashCorrespondence S ℓ q.1} :=
    Game.isClosed_graph_nashCorrespondence hS hℓ
  have hFcomp : IsCompact F := by
    have heq : F = G ∩ {q : X × (∀ i, E i) | q.2 ∈ Game.nashCorrespondence S ℓ q.1} := by
      ext q
      simp only [F, G, mem_inter_iff, mem_prod, mem_ofPred_eq]
      exact ⟨fun hq ↦ ⟨⟨hq.1, Game.nashCorrespondence_subset q.1 hq.2⟩, hq.2⟩,
        fun hq ↦ ⟨hq.1.1, hq.2⟩⟩
    rw [heq]
    exact hGcomp.inter_right hclosed_graph
  obtain ⟨p, hp, hmin⟩ := hFcomp.exists_isMinOn hne (hLcont.mono hsub)
  exact ⟨p, hp.1, hp.2, hmin⟩

end LeadershipAndMultiFollower

end BilevelAndStackelberg

end OptimizationDynamics.Game
