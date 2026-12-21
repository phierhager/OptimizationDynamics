/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import Mathlib.Analysis.Convex.Quasiconvex
import OptimizationDynamics.Meta.Provenance
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.ForMathlib.Analysis.Convex.KyFan
import OptimizationDynamics.ForMathlib.Topology.FixedPoint.FiniteDimensional

/-!
# Debreu–Glicksberg–Fan equilibrium existence in continuous games

We formalize two complementary continuous-game Nash equilibrium existence theorems (`10.02`):

1. **Infinite-dimensional TVS convex games (`exists_isNashEquilibrium_of_convexOn`)**: for any
   finite set of players whose strategy sets are nonempty, compact, and convex subsets of arbitrary
   real topological vector spaces, continuous losses that are convex in each player's own strategy
   admit a pure Nash equilibrium. Proved via Ky Fan's minimax inequality applied to the
   Nikaido–Isoda bifunction.
2. **Finite-dimensional Debreu–Glicksberg–Fan (`exists_isNashEquilibrium_of_quasiconvexOn`)**:
   when losses are only *quasiconvex* in each player's own strategy on finite-dimensional compact
   convex strategy sets, a pure Nash equilibrium still exists, proved via Kakutani's fixed-point
   theorem applied to the joint best-response correspondence.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

section TVSConvex

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)]

omit [Finite ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, ContinuousAdd (E i)]
  [∀ i, ContinuousSMul ℝ (E i)] in
private theorem continuousOn_deviate_coord (G : Game ι E) (i : ι) (y : ∀ j, E j) :
    ContinuousOn (fun x : ∀ j, E j ↦ deviate x i (y i)) G.profiles := by
  refine Continuous.continuousOn (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    have heq : (fun x : ∀ k, E k ↦ deviate x j (y j) j) = fun _ ↦ y j := by
      funext x; exact deviate_same x j (y j)
    rw [heq]
    exact continuous_const
  · have heq : (fun x : ∀ j, E j ↦ deviate x i (y i) j) = fun x ↦ x j := by
      funext x; exact deviate_of_ne x h (y i)
    rw [heq]
    exact continuous_apply j

/-- **Infinite-dimensional continuous-game Nash existence (`10.02`, Nikaido–Isoda / Ky Fan).**
Every finite-player game on nonempty compact convex subsets of real topological vector spaces,
with jointly continuous losses convex in each player's own strategy, admits a pure Nash
equilibrium. -/
@[main_result, folklore]
theorem exists_isNashEquilibrium_of_convexOn (G : Game ι E)
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hcomp : ∀ i, IsCompact (G.strategies i))
    (hne : ∀ i, (G.strategies i).Nonempty)
    (hcont : ∀ i, ContinuousOn (G.loss i) G.profiles)
    (hown : ∀ x ∈ G.profiles, ∀ i,
      ConvexOn ℝ (G.strategies i) (fun z ↦ G.loss i (deviate x i z))) :
    ∃ x, G.IsNashEquilibrium x := by
  have : Fintype ι := Fintype.ofFinite ι
  have hprof_conv : Convex ℝ G.profiles := convex_pi fun i _ ↦ hconv i
  have hprof_comp : IsCompact G.profiles := isCompact_univ_pi hcomp
  have hprof_ne : G.profiles.Nonempty :=
    ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩
  let Ψ : (∀ j, E j) → (∀ j, E j) → ℝ :=
    fun x y ↦ ∑ i, (G.loss i x - G.loss i (deviate x i (y i)))
  have hlsc : ∀ y ∈ G.profiles, LowerSemicontinuousOn (fun x ↦ Ψ x y) G.profiles := by
    intro y hy
    refine ContinuousOn.lowerSemicontinuousOn ?_
    refine continuousOn_finsetSum univ fun i _ ↦ ?_
    refine (hcont i).sub ((hcont i).comp (continuousOn_deviate_coord G i y) fun x hx ↦ ?_)
    exact G.deviate_mem_profiles hx ((G.mem_profiles.mp hy) i)
  have hconcave : ∀ x ∈ G.profiles, ConcaveOn ℝ G.profiles (Ψ x) := by
    intro x hx
    refine ⟨hprof_conv, fun y hy z hz a b ha hb hab ↦ ?_⟩
    have hy' := G.mem_profiles.mp hy
    have hz' := G.mem_profiles.mp hz
    dsimp only [Ψ]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcv := (hown x hx i).2 (hy' i) (hz' i) ha hb hab
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hcv ⊢
    have hconst : a * G.loss i x + b * G.loss i x = G.loss i x := by
      nlinarith [congrArg (· * G.loss i x) hab]
    linarith
  have hdiag : ∀ x ∈ G.profiles, Ψ x x ≤ 0 := by
    intro x _
    simp [Ψ]
  obtain ⟨x, hx, hrow⟩ := Minimax.kyFan_inequality_of_concaveOn
    hprof_ne hprof_comp hprof_conv hlsc hconcave hdiag
  refine ⟨x, hx, fun i z hz ↦ ?_⟩
  have hdev := hrow (deviate x i z) (G.deviate_mem_profiles hx hz)
  have hsum_eq : Ψ x (deviate x i z) = G.loss i x - G.loss i (deviate x i z) := by
    dsimp only [Ψ]
    rw [Finset.sum_eq_single i]
    · simp [deviate_same]
    · intro j _ hji
      simp [deviate_of_ne _ hji]
    · simp
  rw [hsum_eq, sub_nonpos] at hdev
  exact hdev

end TVSConvex

section QuasiconvexFiniteDim

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

omit [Finite ι] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] in
private theorem continuousOn_deviate_pair (G : Game ι E) (i : ι) :
    ContinuousOn (fun p : (∀ j, E j) × (∀ j, E j) ↦ deviate p.1 i (p.2 i))
      (G.profiles ×ˢ G.profiles) := by
  refine Continuous.continuousOn (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    have heq : (fun p : (∀ k, E k) × (∀ k, E k) ↦ deviate p.1 j (p.2 j) j) = fun p ↦ p.2 j := by
      funext p; exact deviate_same p.1 j (p.2 j)
    rw [heq]
    exact (continuous_apply j).comp continuous_snd
  · have heq : (fun p : (∀ k, E k) × (∀ k, E k) ↦ deviate p.1 i (p.2 i) j) = fun p ↦ p.1 j := by
      funext p; exact deviate_of_ne p.1 h (p.2 i)
    rw [heq]
    exact (continuous_apply j).comp continuous_fst

/-- **Debreu–Glicksberg–Fan continuous-game Nash existence theorem (`10.02`).**
Every finite-player continuous game on nonempty compact convex finite-dimensional strategy sets,
whose losses are continuous and *quasiconvex* in each player's own strategy, admits a pure Nash
equilibrium. Proved via Kakutani's fixed-point theorem applied to the joint best-response
correspondence. -/
@[main_result, folklore]
theorem exists_isNashEquilibrium_of_quasiconvexOn (G : Game ι E)
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hcomp : ∀ i, IsCompact (G.strategies i))
    (hne : ∀ i, (G.strategies i).Nonempty)
    (hcont : ∀ i, ContinuousOn (G.loss i) G.profiles)
    (hquasi : ∀ x ∈ G.profiles, ∀ i,
      QuasiconvexOn ℝ (G.strategies i) (fun z ↦ G.loss i (deviate x i z))) :
    ∃ x, G.IsNashEquilibrium x := by
  have : Fintype ι := Fintype.ofFinite ι
  have hprof_conv : Convex ℝ G.profiles := convex_pi fun i _ ↦ hconv i
  have hprof_comp : IsCompact G.profiles := isCompact_univ_pi hcomp
  have hprof_closed : IsClosed G.profiles := hprof_comp.isClosed
  have hprof_ne : G.profiles.Nonempty :=
    ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩
  let BR : (∀ j, E j) → Set (∀ j, E j) := fun x ↦
    {y ∈ G.profiles | ∀ i, ∀ z ∈ G.strategies i,
      G.loss i (deviate x i (y i)) ≤ G.loss i (deviate x i z)}
  have hmaps : ∀ x ∈ G.profiles, BR x ⊆ G.profiles := fun _ _ y hy ↦ hy.1
  have hvalues : ∀ x ∈ G.profiles, Convex ℝ (BR x) := by
    intro x hx y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨hprof_conv hy₁.1 hy₂.1 ha hb hab, fun i z hz ↦ ?_⟩
    have hsub := hquasi x hx i (G.loss i (deviate x i z))
    have h1 : y₁ i ∈ {w ∈ G.strategies i | G.loss i (deviate x i w) ≤ G.loss i (deviate x i z)} :=
      ⟨(G.mem_profiles.mp hy₁.1) i, hy₁.2 i z hz⟩
    have h2 : y₂ i ∈ {w ∈ G.strategies i | G.loss i (deviate x i w) ≤ G.loss i (deviate x i z)} :=
      ⟨(G.mem_profiles.mp hy₂.1) i, hy₂.2 i z hz⟩
    exact (hsub h1 h2 ha hb hab).2
  have hnonempty : ∀ x ∈ G.profiles, (BR x).Nonempty := by
    intro x hx
    have hbr_i : ∀ i, ∃ b ∈ G.strategies i,
        IsMinOn (fun z ↦ G.loss i (deviate x i z)) (G.strategies i) b := by
      intro i
      have hc_i : ContinuousOn (fun z ↦ G.loss i (deviate x i z)) (G.strategies i) := by
        refine (hcont i).comp ?_ fun z hz ↦ G.deviate_mem_profiles hx hz
        refine Continuous.continuousOn (continuous_pi fun j ↦ ?_)
        by_cases h : j = i
        · subst h
          have heq : (fun z : E j ↦ deviate x j z j) = fun z ↦ z := by
            funext z; exact deviate_same x j z
          rw [heq]; exact continuous_id
        · have heq : (fun z : E i ↦ deviate x i z j) = fun _ ↦ x j := by
            funext z; exact deviate_of_ne x h z
          rw [heq]; exact continuous_const
      exact (hcomp i).exists_isMinOn (hne i) hc_i
    choose b hb_mem hb_min using hbr_i
    refine ⟨b, G.mem_profiles.mpr hb_mem, fun i z hz ↦ ?_⟩
    exact hb_min i hz
  have hgraph : IsClosed {p : G.profiles × (∀ j, E j) | p.2 ∈ BR p.1} := by
    let S := G.profiles ×ˢ G.profiles
    have hS_closed : IsClosed S := hprof_closed.prod hprof_closed
    have hpair_closed : ∀ i (z : G.strategies i),
        IsClosed {q ∈ S | G.loss i (deviate q.1 i (q.2 i)) ≤ G.loss i (deviate q.1 i z.1)} := by
      intro i z
      have hsub_cont1 : ContinuousOn (fun q : (∀ j, E j) × (∀ j, E j) ↦
          G.loss i (deviate q.1 i (q.2 i))) S :=
        (hcont i).comp (continuousOn_deviate_pair G i) fun q hq ↦
          G.deviate_mem_profiles hq.1 ((G.mem_profiles.mp hq.2) i)
      have hsub_cont2 : ContinuousOn (fun q : (∀ j, E j) × (∀ j, E j) ↦
          G.loss i (deviate q.1 i z.1)) S := by
        refine (hcont i).comp ?_ fun q hq ↦ G.deviate_mem_profiles hq.1 z.2
        refine Continuous.continuousOn (continuous_pi fun j ↦ ?_)
        by_cases h : j = i
        · subst h
          have heq : (fun q : (∀ k, E k) × (∀ k, E k) ↦ deviate q.1 j z.1 j) = fun _ ↦ z.1 := by
            funext q; exact deviate_same q.1 j z.1
          rw [heq]; exact continuous_const
        · have heq : (fun q : (∀ k, E k) × (∀ k, E k) ↦ deviate q.1 i z.1 j) =
              fun q ↦ q.1 j := by
            funext q; exact deviate_of_ne q.1 h z.1
          rw [heq]; exact (continuous_apply j).comp continuous_fst
      have hle_sub : IsClosed {q : S |
          G.loss i (deviate q.1.1 i (q.1.2 i)) ≤ G.loss i (deviate q.1.1 i z.1)} :=
        isClosed_le hsub_cont1.domRestrict hsub_cont2.domRestrict
      have himg : ((↑) : S → (∀ j, E j) × (∀ j, E j)) '' {q : S |
          G.loss i (deviate q.1.1 i (q.1.2 i)) ≤ G.loss i (deviate q.1.1 i z.1)} =
          {q ∈ S | G.loss i (deviate q.1 i (q.2 i)) ≤ G.loss i (deviate q.1 i z.1)} := by
        ext q
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, hqS⟩, hq, hqq⟩ ↦ hqq ▸ ⟨hqS, hq⟩,
          fun ⟨hqS, hq⟩ ↦ ⟨⟨q, hqS⟩, hq, rfl⟩⟩
      rw [← himg]
      exact hS_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hle_sub
    have hbig : IsClosed (S ∩ ⋂ i, ⋂ z : G.strategies i,
        {q ∈ S | G.loss i (deviate q.1 i (q.2 i)) ≤ G.loss i (deviate q.1 i z.1)}) :=
      hS_closed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun z ↦ hpair_closed i z)
    have hpre : (fun p : G.profiles × (∀ j, E j) ↦ (p.1.1, p.2)) ⁻¹'
        (S ∩ ⋂ i, ⋂ z : G.strategies i,
          {q ∈ S | G.loss i (deviate q.1 i (q.2 i)) ≤ G.loss i (deviate q.1 i z.1)}) =
        {p : G.profiles × (∀ j, E j) | p.2 ∈ BR p.1} := by
      ext ⟨⟨x, hx⟩, y⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        S, Set.mem_prod, BR, Subtype.forall]
      exact ⟨fun ⟨⟨_, hy⟩, h⟩ ↦ ⟨hy, fun i z hz ↦ (h i z hz).2⟩,
        fun ⟨hy, h⟩ ↦ ⟨⟨hx, hy⟩, fun i z hz ↦ ⟨⟨hx, hy⟩, h i z hz⟩⟩⟩
    rw [← hpre]
    exact hbig.preimage (continuous_fst.subtype_val.prodMk continuous_snd)
  obtain ⟨x, hx, hxBR⟩ :=
    kakutani_fixedPoint hprof_conv hprof_comp hprof_ne hgraph hmaps hvalues hnonempty
  refine ⟨x, hx, fun i z hz ↦ ?_⟩
  simpa only [deviate_self] using hxBR.2 i z hz

end QuasiconvexFiniteDim

end OptimizationDynamics.Game
