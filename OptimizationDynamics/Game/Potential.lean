/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Potential games

A function `Φ` on strategy profiles is an *exact potential* of a game if every unilateral
deviation changes the deviating player's loss by exactly the change of `Φ`, and an *ordinal
potential* if it changes the loss and `Φ` in the same direction [monderer1996]. Potential games
behave like optimization problems: minimizers of the potential are Nash equilibria, finite
potential games have pure equilibria and the *finite improvement property* (every sequence of
strict unilateral improvements is finite), and for a smooth potential the game operator is the
gradient of the potential.

## Main definitions

* `Game.IsPotential G Φ`: `Φ` is an exact potential of `G` on its feasible profiles.
* `Game.IsOrdinalPotential G Φ`: `Φ` is an ordinal potential of `G`.
* `Game.IsImprovementStep G x x'`: `x'` arises from `x` by a feasible unilateral deviation that
  strictly lowers the deviating player's loss.

## Main results

* `Game.IsOrdinalPotential.isNashEquilibrium_iff`: Nash equilibria are the profiles at which no
  unilateral deviation lowers the potential; minimizers of the potential are Nash equilibria.
* `Game.IsOrdinalPotential.exists_pureNashEquilibrium`: games with finitely many profiles and an
  ordinal potential have a (pure) Nash equilibrium ([monderer1996]).
* `Game.IsOrdinalPotential.not_exists_forall_isImprovementStep`: the finite improvement property
  ([monderer1996]).
* `Game.IsPotential.loss_cycle_eq_zero`: the losses of an exact potential game sum to zero along
  every four-cycle of deviations of two players ([monderer1996], one direction).
* `Game.operator_eq_fderiv_of_potential`: for a differentiable exact potential, the game
  operator is the derivative of the potential.
* `Game.isMonotoneOn_operator_of_potential`, `Game.isNashEquilibrium_iff_isMinOn_of_potential`:
  with a convex differentiable potential, the game is monotone and its Nash equilibria are the
  minimizers of the potential.

## References

* [monderer1996] (paywalled; the statements attributed to it were not checked in the source)
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

variable {ι : Type*} {E : ι → Type*} (G : Game ι E) [DecidableEq ι]

/-- `Φ` is an *exact potential* of `G`: for every feasible profile `x` and feasible deviation `y`
of player `i`, `loss i (deviate x i y) - loss i x = Φ (deviate x i y) - Φ x`. -/
def IsPotential (Φ : (∀ i, E i) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ G.profiles → ∀ i, ∀ ⦃y⦄, y ∈ G.strategies i →
    G.loss i (deviate x i y) - G.loss i x = Φ (deviate x i y) - Φ x

/-- `Φ` is an *ordinal potential* of `G`: a feasible unilateral deviation strictly lowers the
deviating player's loss if and only if it strictly lowers `Φ`. -/
def IsOrdinalPotential (Φ : (∀ i, E i) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ G.profiles → ∀ i, ∀ ⦃y⦄, y ∈ G.strategies i →
    (G.loss i (deviate x i y) < G.loss i x ↔ Φ (deviate x i y) < Φ x)

/-- `x'` arises from `x` by a feasible unilateral deviation that strictly lowers the deviating
player's loss. -/
def IsImprovementStep (x x' : ∀ i, E i) : Prop :=
  ∃ i, ∃ y ∈ G.strategies i, x' = deviate x i y ∧ G.loss i x' < G.loss i x

variable {G} {Φ : (∀ i, E i) → ℝ} {x : ∀ i, E i}

/-- An exact potential is an ordinal potential. -/
theorem IsPotential.isOrdinalPotential (h : G.IsPotential Φ) : G.IsOrdinalPotential Φ := by
  intro x hx i y hy
  have := h hx i hy
  constructor <;> intro <;> linarith

/-- In a game with an ordinal potential, a feasible profile is a Nash equilibrium if and only if
no feasible unilateral deviation lowers the potential. -/
theorem IsOrdinalPotential.isNashEquilibrium_iff (h : G.IsOrdinalPotential Φ) :
    G.IsNashEquilibrium x ↔
      x ∈ G.profiles ∧ ∀ i, ∀ y ∈ G.strategies i, Φ x ≤ Φ (deviate x i y) := by
  refine ⟨fun hx ↦ ⟨hx.1, fun i y hy ↦ ?_⟩, fun hx ↦ ⟨hx.1, fun i y hy ↦ ?_⟩⟩
  · exact not_lt.mp fun hlt ↦ (not_lt.mpr (hx.2 i y hy)) ((h hx.1 i hy).mpr hlt)
  · exact not_lt.mp fun hlt ↦ (not_lt.mpr (hx.2 i y hy)) ((h hx.1 i hy).mp hlt)

/-- **Minimizers of a potential are Nash equilibria.** -/
theorem IsOrdinalPotential.isNashEquilibrium_of_isMinOn (h : G.IsOrdinalPotential Φ)
    (hx : x ∈ G.profiles) (hmin : IsMinOn Φ G.profiles x) : G.IsNashEquilibrium x :=
  h.isNashEquilibrium_iff.mpr ⟨hx, fun _ _ hy ↦ hmin (G.deviate_mem_profiles hx hy)⟩

/-- **Finite potential games have pure Nash equilibria** ([monderer1996]; source not checked).
A game with finitely many, but at least one, feasible profiles and an ordinal potential has a Nash
equilibrium. -/
@[main_result, cite monderer1996 (relation := generalizes)]
theorem IsOrdinalPotential.exists_pureNashEquilibrium (h : G.IsOrdinalPotential Φ)
    (hfin : G.profiles.Finite) (hne : G.profiles.Nonempty) : ∃ x, G.IsNashEquilibrium x := by
  obtain ⟨x, hx, hmin⟩ := hfin.exists_minimalFor Φ _ hne
  exact ⟨x, h.isNashEquilibrium_of_isMinOn hx fun y hy ↦ by
    by_contra hlt
    exact (not_lt.mpr (hmin hy (le_of_lt (not_le.mp hlt)))) (not_le.mp hlt)⟩

/-- **The finite improvement property** ([monderer1996]; source not checked). In a game with
finitely many feasible profiles and an ordinal potential, there is no infinite sequence of
improvement steps starting from a feasible profile. -/
@[main_result, cite monderer1996]
theorem IsOrdinalPotential.not_exists_forall_isImprovementStep (h : G.IsOrdinalPotential Φ)
    (hfin : G.profiles.Finite) :
    ¬ ∃ a : ℕ → ∀ i, E i, a 0 ∈ G.profiles ∧ ∀ n, G.IsImprovementStep (a n) (a (n + 1)) := by
  rintro ⟨a, ha0, hstep⟩
  have hmem : ∀ n, a n ∈ G.profiles := by
    intro n
    induction n with
    | zero => exact ha0
    | succ n ih =>
      obtain ⟨i, y, hy, heq, -⟩ := hstep n
      rw [heq]
      exact G.deviate_mem_profiles ih hy
  have hdec : StrictAnti (Φ ∘ a) := strictAnti_nat_of_succ_lt fun n ↦ by
    obtain ⟨i, y, hy, heq, hlt⟩ := hstep n
    change Φ (a (n + 1)) < Φ (a n)
    rw [heq] at hlt ⊢
    exact (h (hmem n) i hy).mp hlt
  exact Set.infinite_of_injective_forall_mem (hdec.injective.of_comp) hmem hfin

/-- A feasible profile is a Nash equilibrium if and only if it admits no improvement step. -/
theorem isNashEquilibrium_iff_not_exists_isImprovementStep (hx : x ∈ G.profiles) :
    G.IsNashEquilibrium x ↔ ¬ ∃ x', G.IsImprovementStep x x' := by
  refine ⟨fun h ⟨x', i, y, hy, heq, hlt⟩ ↦ ?_, fun h ↦ ⟨hx, fun i y hy ↦ ?_⟩⟩
  · rw [heq] at hlt
    exact (not_lt.mpr (h.2 i y hy)) hlt
  · exact not_lt.mp fun hlt ↦ h ⟨_, i, y, hy, rfl, hlt⟩

/-- **Four-cycle condition** ([monderer1996], necessity; source not checked). In an exact
potential game, if two different players `i` and `j` deviate in turn to `a` and `b` and then
back, the deviating players' loss changes sum to zero. -/
@[cite monderer1996 (relation := specializes)]
theorem IsPotential.loss_cycle_eq_zero (h : G.IsPotential Φ) (hx : x ∈ G.profiles) {i j : ι}
    (hij : i ≠ j) {a : E i} (ha : a ∈ G.strategies i) {b : E j} (hb : b ∈ G.strategies j) :
    (G.loss i (deviate x i a) - G.loss i x) +
      (G.loss j (deviate (deviate x i a) j b) - G.loss j (deviate x i a)) +
      (G.loss i (deviate x j b) - G.loss i (deviate (deviate x i a) j b)) +
      (G.loss j x - G.loss j (deviate x j b)) = 0 := by
  have hxi : x i ∈ G.strategies i := G.mem_profiles.mp hx i
  have hxj : x j ∈ G.strategies j := G.mem_profiles.mp hx j
  have hy : deviate x i a ∈ G.profiles := G.deviate_mem_profiles hx ha
  have hz : deviate (deviate x i a) j b ∈ G.profiles := G.deviate_mem_profiles hy hb
  have hw : deviate x j b ∈ G.profiles := G.deviate_mem_profiles hx hb
  have e1 : deviate (deviate (deviate x i a) j b) i (x i) = deviate x j b := by
    simp only [deviate]
    rw [Function.update_comm hij, Function.update_idem, Function.update_eq_self_iff,
      Function.update_of_ne hij]
  have e2 : deviate (deviate x j b) j (x j) = x := by
    simp only [deviate]
    rw [Function.update_idem, Function.update_eq_self]
  have h1 := h hx i ha
  have h2 := h hy j hb
  have h3 := h hz i hxi
  have h4 := h hw j hxj
  rw [e1] at h3
  rw [e2] at h4
  linarith

/-! ### Smooth potential games -/

section Smooth

variable [Fintype ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

omit [Fintype ι] in
theorem pi_single_id_apply (i : ι) (w : E i) :
    ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (E i))) w = Pi.single i w := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- **The game operator of a potential game is the gradient of the potential.** If at `x` every
unilateral deviation changes the deviating player's loss by the change of `Φ`, and `Φ` is
differentiable at `x`, then the game operator at `x` is `fderiv ℝ Φ x`. -/
@[main_result, folklore]
theorem operator_eq_fderiv_of_potential
    (hΦ : ∀ i (y : E i), G.loss i (deviate x i y) - G.loss i x = Φ (deviate x i y) - Φ x)
    (hd : DifferentiableAt ℝ Φ x) : G.operator x = fderiv ℝ Φ x := by
  have hgrad : ∀ i, G.individualGradient i x = (fderiv ℝ Φ x).comp
      (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (E i)))) := by
    intro i
    have hfun : (fun y ↦ G.loss i (deviate x i y)) =
        fun y ↦ Φ (deviate x i y) + (G.loss i x - Φ x) := by
      funext y
      linarith [hΦ i y]
    have hcomp : HasFDerivAt (fun y ↦ Φ (deviate x i y)) ((fderiv ℝ Φ x).comp
        (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (E i))))) (x i) := by
      have hup := hasFDerivAt_update (𝕜 := ℝ) x (x i)
      have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ x) (Function.update x i (x i)) := by
        rw [Function.update_eq_self]
        exact hd.hasFDerivAt
      exact hΦ'.comp (x i) hup
    rw [individualGradient, hfun]
    exact (hcomp.add_const _).fderiv
  ext v
  rw [operator_apply]
  simp only [hgrad, ContinuousLinearMap.comp_apply, pi_single_id_apply, ← map_sum,
    Finset.univ_sum_single]

/-- **Convex potential games are monotone games.** If on a convex set `s` of profiles the game
admits a potential `Φ` (for all deviations, at every point of `s`) that is convex and
differentiable on `s`, the game operator is monotone on `s`. -/
@[main_result, folklore]
theorem isMonotoneOn_operator_of_potential {s : Set (∀ i, E i)}
    (hΦ : ∀ x ∈ s, ∀ i (y : E i), G.loss i (deviate x i y) - G.loss i x = Φ (deviate x i y) - Φ x)
    (hconv : ConvexOn ℝ s Φ) (hd : ∀ x ∈ s, DifferentiableAt ℝ Φ x) :
    IsMonotoneOn G.operator s := by
  intro x hx y hy
  rw [operator_eq_fderiv_of_potential (hΦ x hx) (hd x hx),
    operator_eq_fderiv_of_potential (hΦ y hy) (hd y hy)]
  have h1 := hconv.fderiv_apply_sub_le hx hy (hd x hx).hasFDerivAt
  have h2 := hconv.fderiv_apply_sub_le hy hx (hd y hy).hasFDerivAt
  rw [← neg_sub x y, map_neg] at h1
  simp only [sub_apply]
  linarith

omit [Fintype ι] in
/-- **Nash equilibria of convex potential games minimize the potential.** If the strategy sets are
convex and the game admits a potential `Φ` (for all deviations, at every feasible profile) that is
convex and differentiable on the feasible profiles, then the Nash equilibria are exactly the
minimizers of `Φ` over the feasible profiles. -/
@[main_result, folklore]
theorem isNashEquilibrium_iff_isMinOn_of_potential [Finite ι] (hS : ∀ i, Convex ℝ (G.strategies i))
    (hΦ : ∀ x ∈ G.profiles, ∀ i (y : E i),
      G.loss i (deviate x i y) - G.loss i x = Φ (deviate x i y) - Φ x)
    (hconv : ConvexOn ℝ G.profiles Φ) (hd : ∀ x ∈ G.profiles, DifferentiableAt ℝ Φ x) :
    G.IsNashEquilibrium x ↔ x ∈ G.profiles ∧ IsMinOn Φ G.profiles x := by
  have := Fintype.ofFinite ι
  have hpot : G.IsPotential Φ := fun x hx i _ _ ↦ hΦ x hx i _
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ hpot.isOrdinalPotential.isNashEquilibrium_of_isMinOn h.1 h.2⟩
  have hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ G.loss i (deviate x i y)) (x i) := by
    intro i
    have hfun : (fun y ↦ G.loss i (deviate x i y)) =
        fun y ↦ Φ (deviate x i y) + (G.loss i x - Φ x) := by
      funext y
      linarith [hΦ x h.1 i y]
    rw [hfun]
    refine DifferentiableAt.add_const _ ?_
    have hΦ' : DifferentiableAt ℝ Φ (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact hd x h.1
    exact hΦ'.comp (x i) (hasFDerivAt_update (𝕜 := ℝ) x (x i)).differentiableAt
  have hvi := h.isVISolution hS hdiff
  have hop := operator_eq_fderiv_of_potential (hΦ x h.1) (hd x h.1)
  exact (hconv.isMinOn_iff_fderiv_apply_sub_nonneg h.1 (hd x h.1).hasFDerivAt).mpr
    fun y hy ↦ hop ▸ hvi.2 hy

end Smooth

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.IsOrdinalPotential.exists_isNashEquilibrium :=
  Game.IsOrdinalPotential.exists_pureNashEquilibrium

alias Game.IsOrdinalPotential.noInfiniteImprovementPath :=
  Game.IsOrdinalPotential.not_exists_forall_isImprovementStep

end OptimizationDynamics
