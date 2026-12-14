/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Stability of equilibria

Equilibria are robust in two senses.

* **Under payoff perturbations.** If the losses of two games with the same strategy sets differ by
  at most `δ` on the feasible profiles, every `ε`-Nash equilibrium of one is an `(ε + 2δ)`-Nash
  equilibrium of the other. Combined with a covering of the deviations by a finite grid, this
  turns a certificate computed on a finite surrogate game into an exploitability bound for the
  original game.
* **Under parameter changes.** For a family of games whose losses depend jointly continuously on a
  parameter and the profile, and whose strategy sets are closed, the Nash equilibrium
  correspondence has a closed graph; with compact strategy sets it is upper hemicontinuous with
  compact values, and a unique equilibrium depends continuously on the parameter. A closed graph
  alone does not give upper hemicontinuity.

## Main definitions

* `IsApproxMinOn ε f s a`: `a` minimizes `f` over `s` up to `ε`.
* `Game.nashCorrespondence S ℓ`: the parameter-dependent set of Nash equilibria.

## Main results

* `IsMinOn.isApproxMinOn_of_abs_sub_le`, `IsApproxMinOn.of_abs_sub_le`: approximate best
  responses under uniform perturbations of the loss.
* `Game.IsApproxNashEquilibrium.of_abs_sub_le`: equilibria under uniform loss perturbations.
* `Game.IsApproxNashEquilibrium.of_surrogate`: exploitability transfer from a surrogate game and a
  grid of deviations.
* `Game.isClosed_graph_nashCorrespondence`, `Game.upperHemicontinuous_nashCorrespondence`,
  `Game.continuous_of_nashCorrespondence_eq_singleton`.
* `upperHemicontinuous_of_isClosed_graph_of_subset`, and the counterexample
  `not_upperHemicontinuousAt_escapingCorrespondence` showing that compactness is needed.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

/-! ### Approximate best responses -/

/-- `a` minimizes `f` over `s` up to `ε`: `f a ≤ f b + ε` for all `b ∈ s`. For losses `f` this is
an `ε`-best response. -/
def IsApproxMinOn {α : Type*} (ε : ℝ) (f : α → ℝ) (s : Set α) (a : α) : Prop :=
  ∀ b ∈ s, f a ≤ f b + ε

section ApproxMin

variable {α : Type*} {f g : α → ℝ} {s : Set α} {a : α} {ε δ : ℝ}

theorem isApproxMinOn_zero_iff : IsApproxMinOn 0 f s a ↔ ∀ b ∈ s, f a ≤ f b := by
  simp [IsApproxMinOn]

/-- **An exact best response is a `2δ`-best response after a `δ`-perturbation.** -/
theorem IsMinOn.isApproxMinOn_of_abs_sub_le (h : IsMinOn f s a) (ha : a ∈ s)
    (hfg : ∀ b ∈ s, |f b - g b| ≤ δ) : IsApproxMinOn (2 * δ) g s a := by
  intro b hb
  have h1 := abs_sub_le_iff.mp (hfg b hb)
  have h2 := abs_sub_le_iff.mp (hfg a ha)
  have h3 : f a ≤ f b := h hb
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **An `ε`-best response is an `(ε + 2δ)`-best response after a `δ`-perturbation.** -/
theorem IsApproxMinOn.of_abs_sub_le (h : IsApproxMinOn ε f s a) (ha : a ∈ s)
    (hfg : ∀ b ∈ s, |f b - g b| ≤ δ) : IsApproxMinOn (ε + 2 * δ) g s a := by
  intro b hb
  have h1 := abs_sub_le_iff.mp (hfg b hb)
  have h2 := abs_sub_le_iff.mp (hfg a ha)
  have h3 := h b hb
  linarith [h1.1, h1.2, h2.1, h2.2]

end ApproxMin

/-- **Exploitability transfer.** If the gain of every deviation `d` exceeds its gain in a surrogate
model by at most `p`, the surrogate gain of `d` exceeds the surrogate gain of a grid
representative by at most `p + c`, and every grid gain is at most `ρ`, then every gain is at most
`ρ + 2 p + c`. -/
theorem le_add_of_le_surrogate_of_le_grid {D D' : Type*} {gain surrogate : D → ℝ}
    {grid : D' → ℝ} {rep : D → D'} {p c ρ : ℝ} (h1 : ∀ d, gain d ≤ surrogate d + p)
    (h2 : ∀ d, surrogate d ≤ grid (rep d) + p + c) (h3 : ∀ g, grid g ≤ ρ) (d : D) :
    gain d ≤ ρ + 2 * p + c := by
  linarith [h1 d, h2 d, h3 (rep d)]

/-! ### Equilibria under loss perturbations -/

namespace Game

variable {ι : Type*} {E : ι → Type*} [DecidableEq ι] {G G' : Game ι E} {x : ∀ i, E i}
  {ε δ c : ℝ}

/-- **Approximate equilibria under loss perturbations.** If two games have the same strategy sets
and their losses differ by at most `δ` on the feasible profiles, every `ε`-Nash equilibrium of the
first is an `(ε + 2δ)`-Nash equilibrium of the second. -/
@[main_result, folklore]
theorem IsApproxNashEquilibrium.of_abs_sub_le (h : G.IsApproxNashEquilibrium ε x)
    (hS : G'.strategies = G.strategies)
    (hℓ : ∀ i, ∀ y ∈ G.profiles, |G.loss i y - G'.loss i y| ≤ δ) :
    G'.IsApproxNashEquilibrium (ε + 2 * δ) x := by
  have hprof : G'.profiles = G.profiles := by simp [profiles, hS]
  refine ⟨hprof ▸ h.1, fun i y hy ↦ ?_⟩
  rw [hS] at hy
  have hdev := G.deviate_mem_profiles h.1 hy
  have h1 := abs_sub_le_iff.mp (hℓ i _ hdev)
  have h2 := abs_sub_le_iff.mp (hℓ i _ h.1)
  have h3 := h.2 i y hy
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- Nash equilibria under loss perturbations: a Nash equilibrium of a game is a `2δ`-Nash
equilibrium of every game with the same strategy sets whose losses differ by at most `δ` on the
feasible profiles. -/
theorem IsNashEquilibrium.isApproxNashEquilibrium_of_abs_sub_le (h : G.IsNashEquilibrium x)
    (hS : G'.strategies = G.strategies)
    (hℓ : ∀ i, ∀ y ∈ G.profiles, |G.loss i y - G'.loss i y| ≤ δ) :
    G'.IsApproxNashEquilibrium (2 * δ) x := by
  simpa using (isApproxNashEquilibrium_zero_iff.mpr h).of_abs_sub_le hS hℓ

/-- **Exploitability transfer from a surrogate game and a grid of deviations.** Let `G'` be a
surrogate of `G` whose losses at `x` and at all feasible unilateral deviations from `x` differ from
those of `G` by at most `δ`, and let every feasible deviation `y` of player `i` be covered by a
grid deviation `g ∈ grid i` that is at most `c` worse in the surrogate. If no grid
deviation improves the surrogate loss by more than `ε`, then `x` is an `(ε + 2δ + c)`-Nash
equilibrium of `G`. -/
@[main_result, folklore]
theorem IsApproxNashEquilibrium.of_surrogate (hx : x ∈ G.profiles)
    (hℓx : ∀ i, |G.loss i x - G'.loss i x| ≤ δ)
    (hℓ : ∀ i, ∀ y ∈ G.strategies i, |G.loss i (deviate x i y) - G'.loss i (deviate x i y)| ≤ δ)
    {grid : ∀ i, Set (E i)}
    (hcover : ∀ i, ∀ y ∈ G.strategies i, ∃ g ∈ grid i,
      G'.loss i (deviate x i g) ≤ G'.loss i (deviate x i y) + c)
    (hres : ∀ i, ∀ g ∈ grid i, G'.loss i x ≤ G'.loss i (deviate x i g) + ε) :
    G.IsApproxNashEquilibrium (ε + 2 * δ + c) x := by
  refine ⟨hx, fun i y hy ↦ ?_⟩
  obtain ⟨g, hg, hgy⟩ := hcover i y hy
  have h1 := abs_sub_le_iff.mp (hℓx i)
  have h2 := abs_sub_le_iff.mp (hℓ i y hy)
  have h3 := hres i g hg
  linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The Nash equilibrium correspondence -/

section Correspondence

variable {X : Type*} [TopologicalSpace X] [∀ i, TopologicalSpace (E i)]

/-- The *Nash equilibrium correspondence* of the parametric family of games with strategy sets `S`
and losses `ℓ x`: the set of Nash equilibria at each parameter `x`. -/
def nashCorrespondence (S : ∀ i, Set (E i)) (ℓ : X → ι → (∀ j, E j) → ℝ) (x : X) :
    Set (∀ j, E j) :=
  {a | (⟨S, ℓ x⟩ : Game ι E).IsNashEquilibrium a}

variable {S : ∀ i, Set (E i)} {ℓ : X → ι → (∀ j, E j) → ℝ}

/-- **Closed graph of the Nash correspondence.** If the strategy sets are closed and every loss is
jointly continuous in the parameter and the profile, the graph of the Nash equilibrium
correspondence is closed. -/
@[main_result, folklore]
theorem isClosed_graph_nashCorrespondence (hS : ∀ i, IsClosed (S i))
    (hℓ : ∀ i, Continuous fun p : X × (∀ j, E j) ↦ ℓ p.1 i p.2) :
    IsClosed {p : X × (∀ j, E j) | p.2 ∈ nashCorrespondence S ℓ p.1} := by
  have hprof : IsClosed {p : X × (∀ j, E j) | ∀ i, p.2 i ∈ S i} := by
    have : {p : X × (∀ j, E j) | ∀ i, p.2 i ∈ S i} =
        ⋂ i, (fun p : X × (∀ j, E j) ↦ p.2 i) ⁻¹' S i := by
      ext p
      simp
    rw [this]
    exact isClosed_iInter fun i ↦ (hS i).preimage ((continuous_apply i).comp continuous_snd)
  have hdev : ∀ i (y : E i), IsClosed {p : X × (∀ j, E j) |
      ℓ p.1 i p.2 ≤ ℓ p.1 i (deviate p.2 i y)} := by
    intro i y
    have hc : Continuous fun p : X × (∀ j, E j) ↦ ℓ p.1 i (deviate p.2 i y) :=
      (hℓ i).comp (continuous_fst.prodMk (continuous_snd.update i continuous_const))
    exact isClosed_le (hℓ i) hc
  have hall : IsClosed {p : X × (∀ j, E j) | ∀ i, ∀ y ∈ S i,
      ℓ p.1 i p.2 ≤ ℓ p.1 i (deviate p.2 i y)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ hdev i y
  convert hprof.inter hall using 1
  ext p
  simp [nashCorrespondence, IsNashEquilibrium, mem_profiles]

/-- Every value of the Nash correspondence is closed. -/
theorem isClosed_nashCorrespondence (hS : ∀ i, IsClosed (S i))
    (hℓ : ∀ i, Continuous fun p : X × (∀ j, E j) ↦ ℓ p.1 i p.2) (x : X) :
    IsClosed (nashCorrespondence S ℓ x) :=
  (isClosed_graph_nashCorrespondence hS hℓ).preimage (Continuous.prodMk_right x)

end Correspondence

end Game

/-- **Closed graph and compact range give upper hemicontinuity.** A correspondence with closed
graph whose values all lie in a fixed compact set is upper hemicontinuous. -/
@[main_result, folklore]
theorem upperHemicontinuous_of_isClosed_graph_of_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Set Y} {C : Set Y} (hC : IsCompact C) (hsub : ∀ x, f x ⊆ C)
    (hgraph : IsClosed {p : X × Y | p.2 ∈ f p.1}) : UpperHemicontinuous f := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  rw [upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl]
  intro u hu
  have hgraph' : IsClosed {p : X × C | (p.2 : Y) ∈ f p.1} :=
    hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hproj : IsClosed (Prod.fst '' ({p : X × C | (p.2 : Y) ∈ f p.1} ∩
      (univ ×ˢ (Subtype.val ⁻¹' u)))) :=
    isClosedMap_fst_of_compactSpace _
      (hgraph'.inter (isClosed_univ.prod (hu.preimage continuous_subtype_val)))
  convert hproj using 1
  ext x
  simp only [mem_compl_iff, mem_preimage, mem_Iic, mem_image, mem_inter_iff, mem_ofPred_eq,
    mem_prod, mem_univ, true_and, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · intro h
    obtain ⟨y, hyf, hyu⟩ := not_subset.mp h
    exact ⟨⟨y, hsub x hyf⟩, hyf, not_not.mp hyu⟩
  · rintro ⟨y, hyf, hyu⟩ hsub'
    exact hsub' hyf hyu

/-- **Closed graph into a compact space gives upper hemicontinuity.** -/
theorem upperHemicontinuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {f : X → Set Y}
    (hgraph : IsClosed {p : X × Y | p.2 ∈ f p.1}) : UpperHemicontinuous f :=
  upperHemicontinuous_of_isClosed_graph_of_subset isCompact_univ (fun _ ↦ subset_univ _) hgraph

namespace Game

variable {ι : Type*} {E : ι → Type*} [DecidableEq ι] {X : Type*} [TopologicalSpace X]
  [∀ i, TopologicalSpace (E i)] {S : ∀ i, Set (E i)} {ℓ : X → ι → (∀ j, E j) → ℝ}

omit [TopologicalSpace X] [∀ i, TopologicalSpace (E i)] in
/-- Nash equilibria are feasible profiles. -/
theorem nashCorrespondence_subset (x : X) :
    nashCorrespondence S ℓ x ⊆ Set.univ.pi S := fun _ h ↦ h.1

/-- **Upper hemicontinuity of the Nash correspondence.** For closed and compact strategy sets and
jointly continuous losses, the Nash equilibrium correspondence is upper hemicontinuous. -/
@[main_result, folklore]
theorem upperHemicontinuous_nashCorrespondence (hS : ∀ i, IsClosed (S i))
    (hSc : ∀ i, IsCompact (S i)) (hℓ : ∀ i, Continuous fun p : X × (∀ j, E j) ↦ ℓ p.1 i p.2) :
    UpperHemicontinuous (nashCorrespondence S ℓ) :=
  upperHemicontinuous_of_isClosed_graph_of_subset (isCompact_univ_pi hSc)
    nashCorrespondence_subset (isClosed_graph_nashCorrespondence hS hℓ)

/-- Under the same hypotheses, every value of the Nash correspondence is compact (possibly
empty). -/
theorem isCompact_nashCorrespondence (hS : ∀ i, IsClosed (S i)) (hSc : ∀ i, IsCompact (S i))
    (hℓ : ∀ i, Continuous fun p : X × (∀ j, E j) ↦ ℓ p.1 i p.2) (x : X) :
    IsCompact (nashCorrespondence S ℓ x) :=
  (isCompact_univ_pi hSc).of_isClosed_subset (isClosed_nashCorrespondence hS hℓ x)
    (nashCorrespondence_subset x)

/-- **Continuity of a unique equilibrium.** If for every parameter the game has exactly one Nash
equilibrium `e x`, then `e` is continuous. -/
theorem continuous_of_nashCorrespondence_eq_singleton (hS : ∀ i, IsClosed (S i))
    (hSc : ∀ i, IsCompact (S i)) (hℓ : ∀ i, Continuous fun p : X × (∀ j, E j) ↦ ℓ p.1 i p.2)
    {e : X → ∀ j, E j} (he : ∀ x, nashCorrespondence S ℓ x = {e x}) : Continuous e := by
  rw [← upperHemicontinuous_singleton_iff]
  have : (fun x ↦ ({e x} : Set (∀ j, E j))) = nashCorrespondence S ℓ := funext fun x ↦ (he x).symm
  rw [this]
  exact upperHemicontinuous_nashCorrespondence hS hSc hℓ

end Game

/-! ### Compactness is needed -/

/-- A correspondence with closed graph whose singleton values escape to infinity near `0`:
`{0}` at `0` and `{x⁻¹}` elsewhere. -/
noncomputable def escapingCorrespondence (x : ℝ) : Set ℝ :=
  if x = 0 then {0} else {x⁻¹}

/-- The graph of `escapingCorrespondence` is closed: it is the hyperbola `x y = 1` together with
the origin. -/
theorem isClosed_graph_escapingCorrespondence :
    IsClosed {p : ℝ × ℝ | p.2 ∈ escapingCorrespondence p.1} := by
  have heq : {p : ℝ × ℝ | p.2 ∈ escapingCorrespondence p.1} =
      {p : ℝ × ℝ | p.1 * p.2 = 1} ∪ {(0, 0)} := by
    ext ⟨x, y⟩
    by_cases hx : x = 0
    · subst hx
      simp [escapingCorrespondence]
    · simp only [escapingCorrespondence, hx, ite_false, mem_ofPred_eq, mem_singleton_iff,
        mem_union, Prod.mk.injEq, false_and, or_false]
      constructor
      · rintro rfl
        exact mul_inv_cancel₀ hx
      · intro h
        field_simp
        linarith
  rw [heq]
  exact (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).union isClosed_singleton

/-- **A closed graph does not give upper hemicontinuity without compactness.** -/
theorem not_upperHemicontinuousAt_escapingCorrespondence :
    ¬ UpperHemicontinuousAt escapingCorrespondence 0 := by
  intro hu
  have hsub : escapingCorrespondence 0 ⊆ Ioo (-1 : ℝ) 1 := by
    simp [escapingCorrespondence]
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), escapingCorrespondence x ⊆ Ioo (-1 : ℝ) 1 :=
    hu.forall_isOpen (Ioo (-1 : ℝ) 1) isOpen_Ioo hsub
  obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually hnear).exists
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hmem : (n : ℝ) + 1 ∈ escapingCorrespondence (1 / (n + 1)) := by
    simp [escapingCorrespondence, hpos]
  have := (hn hmem).2
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end OptimizationDynamics
