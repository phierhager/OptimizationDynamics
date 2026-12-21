/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.EllipticGame
public import OptimizationDynamics.Game.Equilibrium
public import OptimizationDynamics.OptimalControl.Sobolev
import OptimizationDynamics.Meta.Provenance

/-!
# Nash control of the whole-space Sobolev elliptic equation

Finitely many players act through original bounded maps into complex L² loads.
Their shared physical state satisfies `(I - (2π)⁻² Δ)y = f + ∑ᵢ Bᵢ uᵢ` and has
native H² regularity. Player `i` tracks `solution (z i)` in the canonical Bessel
H² norm, with a common positive quadratic control penalty for existence.

The native H² coordinate identifies the game with a coercive weak game on the
real Hilbert space underlying complex L². The original differential equation
and equality of the costs for every feasible native H² state are proved from
the existing Bessel inverse. Feasible-pair Nash optimality quantifies over all
unilateral controls and every original distributional state satisfying the
corresponding equation. No state or equilibrium certificate is assumed.

The tracking norm is H². Boundary-value problems, physical L² tracking,
player-dependent observation operators and concrete PDE adjoints are separate
scope. These standard constructions make no mathematical originality claim.
-/

@[expose] public section

noncomputable section

open MeasureTheory TemperedDistribution Set Finset
open OptimizationDynamics.PDE.Elliptic.Bessel
open scoped SchwartzMap ENNReal

namespace OptimizationDynamics.OptimalControl.SobolevGame

variable {I E : Type*} [Fintype I] [DecidableEq I]
  {U : I → Type*} [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
  [∀ i, CompleteSpace (U i)]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (B : (i : I) → U i →L[ℝ] Lp ℂ 2 (volume : Measure E))
  (f : Lp ℂ 2 (volume : Measure E)) (z : I → Lp ℂ 2 (volume : Measure E)) (α : ℝ)

/-- The original combined distributed load of all controls and the fixed forcing. -/
def load (u : (i : I) → U i) : Lp ℂ 2 (volume : Measure E) := f + ∑ i, B i (u i)

/-- The actual tempered-distribution state, constructed from the original L² load. -/
def state (u : (i : I) → U i) : 𝓢'(E, ℂ) := solution (load B f u)

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
/-- Every original control profile has a constructed native H² state. -/
@[folklore]
theorem state_memSobolev (u : (i : I) → U i) : MemSobolev 2 2 (state B f u) :=
  solution_memSobolev _

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
/-- The constructed state solves the original elliptic differential equation. -/
@[folklore]
theorem state_spec (u : (i : I) → U i) :
    ellipticOperator (state B f u) = ((load B f u) : 𝓢'(E, ℂ)) := solution_spec _

/-- Players have different physical H² targets, one shared PDE state and their
own original control constraints. -/
def game (K : (i : I) → Set (U i)) : Game I U where
  strategies := K
  loss i u := Sobolev.objective (z i) α (u i) (state B f u) (state_memSobolev B f u)

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
/-- The original H² state-tracking cost has the computed original L² coordinate. -/
@[folklore]
theorem loss_eq (K : (i : I) → Set (U i)) (u : (i : I) → U i) (i : I) :
    (game B f z α K).loss i u =
      (1 / 2 : ℝ) * ‖load B f u - z i‖ ^ 2 + α / 2 * ‖u i‖ ^ 2 := by
  simp only [game, Sobolev.objective, state, coordinate_solution]

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
/-- Equality of the original cost holds for every feasible physical H² state,
not just for the constructed solution. -/
@[folklore]
theorem objective_of_equation (K : (i : I) → Set (U i)) (u : (i : I) → U i) (i : I)
    (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y)
    (he : ellipticOperator y = ((load B f u) : 𝓢'(E, ℂ))) :
    Sobolev.objective (z i) α (u i) y hy = (game B f z α K).loss i u := by
  rw [loss_eq]
  simp only [Sobolev.objective, coordinate_of_equation _ y hy he]

private def coordinateForm : Lp ℂ 2 (volume : Measure E) →L[ℝ]
    StrongDual ℝ (Lp ℂ 2 (volume : Measure E)) := innerSL ℝ

private theorem coordinate_coercive : IsCoercive (coordinateForm (E := E)) := by
  refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
  change 1 * ‖v‖ * ‖v‖ ≤ inner ℝ v v
  rw [real_inner_self_eq_norm_sq]
  nlinarith only [sq_nonneg ‖v‖]

private def weakLoads (i : I) : U i →L[ℝ] StrongDual ℝ (Lp ℂ 2 (volume : Measure E)) :=
  (innerSL ℝ).comp (B i)

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
private theorem coordinate_state (u : (i : I) → U i) :
    EllipticGame.state coordinateForm coordinate_coercive (weakLoads B) (innerSL ℝ f) u =
      load B f u := by
  have he : (innerSL ℝ) (load B f u) = EllipticGame.load (weakLoads B) u + innerSL ℝ f := by
    simp [load, weakLoads, EllipticGame.load, map_add, map_sum, add_comm]
  symm
  apply OptimizationDynamics.PDE.Elliptic.solutionOperator_unique
  intro v
  change ((innerSL ℝ) (load B f u)) v = (EllipticGame.load (weakLoads B) u + innerSL ℝ f) v
  rw [he]

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
private theorem game_eq (K : (i : I) → Set (U i)) :
    game B f z α K = EllipticGame.game coordinateForm coordinate_coercive (weakLoads B)
      (innerSL ℝ f) (ContinuousLinearMap.id ℝ _) z α K := by
  unfold game EllipticGame.game
  congr 1
  funext i u
  simp only [Sobolev.objective, state, coordinate_solution, coordinate_state,
    ContinuousLinearMap.id_apply]

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
private theorem coordinate_adjoint (u : (i : I) → U i) (i : I) :
    EllipticGame.adjointState coordinateForm coordinate_coercive (weakLoads B)
      (innerSL ℝ f) (ContinuousLinearMap.id ℝ _) z u i = load B f u - z i := by
  apply ext_inner_left ℝ
  intro v
  have h := EllipticGame.adjointState_spec coordinateForm coordinate_coercive (weakLoads B)
    (innerSL ℝ f) (ContinuousLinearMap.id ℝ _) z u i v
  calc
    inner ℝ v (EllipticGame.adjointState coordinateForm coordinate_coercive (weakLoads B)
      (innerSL ℝ f) (ContinuousLinearMap.id ℝ _) z u i) = inner ℝ (load B f u - z i) v := by
        change inner ℝ v (EllipticGame.adjointState coordinateForm coordinate_coercive
          (weakLoads B) (innerSL ℝ f) (ContinuousLinearMap.id ℝ _) z u i) =
            inner ℝ (EllipticGame.state coordinateForm coordinate_coercive
              (weakLoads B) (innerSL ℝ f) u - z i) v at h
        rw [coordinate_state] at h
        exact h
    _ = inner ℝ v (load B f u - z i) := real_inner_comm _ _

/-- Original L² actuators, forcing and targets construct a Nash equilibrium
of the actual H² state-tracking game on nonempty closed convex real Hilbert
control sets. Neither finite-dimensional controls nor compactness is assumed. -/
@[main_result, folklore]
theorem exists_nash_equilibrium (K : (i : I) → Set (U i))
    (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty) (hα : 0 < α) :
    ∃ u, (game B f z α K).IsNashEquilibrium u := by
  rw [game_eq]
  exact EllipticGame.exists_nash_equilibrium _ _ _ _ _ z α K hconv hclosed hne hα

/-- Original feasible-pair Nash optimality compares each player against every
admissible unilateral control and every native H² state satisfying its original
elliptic differential equation. -/
def IsNashControl (K : (i : I) → Set (U i)) (u : (i : I) → U i) : Prop :=
  (∀ i, u i ∈ K i) ∧ ∀ i, ∀ v ∈ K i, ∀ (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y),
    ellipticOperator y = ((load B f (Game.deviate u i v)) : 𝓢'(E, ℂ)) →
      (game B f z α K).loss i u ≤ Sobolev.objective (z i) α v y hy

omit [∀ i, CompleteSpace (U i)] in
/-- Actual Nash optimality is equivalent to the original feasible-pair PDE
comparison. All competing physical states are included by the proved cost identity. -/
@[main_result, folklore]
theorem isNashControl_iff (K : (i : I) → Set (U i)) (u : (i : I) → U i) :
    IsNashControl B f z α K u ↔ (game B f z α K).IsNashEquilibrium u := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨(Game.mem_profiles _).mpr hu, fun i v hv ↦ ?_⟩
    have hh := h i v hv (state B f (Game.deviate u i v))
      (state_memSobolev B f _) (state_spec B f _)
    simpa only [game, Game.deviate_same] using hh
  · rintro ⟨hu, h⟩
    refine ⟨(Game.mem_profiles _).mp hu, fun i v hv y hy he ↦ ?_⟩
    have hh := objective_of_equation B f z α K (Game.deviate u i v) i y hy he
    rw [Game.deviate_same] at hh
    rw [hh]
    exact h i v hv

/-- The native Fréchet derivative of the actual Sobolev unilateral loss is the
computed real Hilbert adjoint gradient of the original distributed actuator. -/
@[main_result, folklore]
theorem hasFDerivAt_loss_deviate (K : (i : I) → Set (U i))
    (u : (i : I) → U i) (i : I) :
    HasFDerivAt (fun v ↦ (game B f z α K).loss i (Game.deviate u i v))
      (innerSL ℝ ((B i).adjoint (load B f u - z i) + α • u i)) (u i) := by
  rw [game_eq]
  have h := EllipticGame.hasFDerivAt_loss_deviate coordinateForm coordinate_coercive
    (weakLoads B) (innerSL ℝ f) (ContinuousLinearMap.id ℝ _) z α K u i
  rw [coordinate_adjoint] at h
  convert h using 1
  ext v
  simp [weakLoads, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- Original feasible-pair Nash optimality is exactly the computed player
control VIs on convex admissible sets for nonnegative regularization. The
gradient is in original L² load coordinates; no spatial PDE adjoint is asserted. -/
@[main_result, folklore]
theorem isNashControl_iff_variationalInequality (K : (i : I) → Set (U i))
    (hK : ∀ i, Convex ℝ (K i)) (hα : 0 ≤ α) (u : (i : I) → U i) :
    IsNashControl B f z α K u ↔ (∀ i, u i ∈ K i) ∧ ∀ i, ∀ v ∈ K i,
      0 ≤ inner ℝ ((B i).adjoint (load B f u - z i) + α • u i) (v - u i) := by
  rw [isNashControl_iff, game_eq]
  have he (i : I) (v : U i) :
      (weakLoads B i (v - u i)) (load B f u - z i) + α * inner ℝ (u i) (v - u i) =
        inner ℝ ((B i).adjoint (load B f u - z i) + α • u i) (v - u i) := by
    change inner ℝ (B i (v - u i)) (load B f u - z i) +
      α * inner ℝ (u i) (v - u i) = _
    rw [inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (B i (v - u i)) (load B f u - z i)]
  have h := EllipticGame.isNashEquilibrium_iff_variationalInequality coordinateForm
    coordinate_coercive (weakLoads B) (innerSL ℝ f) (ContinuousLinearMap.id ℝ _) z α K hK hα u
  simpa only [coordinate_adjoint, he] using h

/-- Original distributed-control data construct an actual native H² PDE state
and an equilibrium satisfying all original unilateral feasible-pair comparisons. -/
@[main_result, folklore]
theorem exists_state_nash (K : (i : I) → Set (U i))
    (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty) (hα : 0 < α) :
    ∃ (u : (i : I) → U i) (y : 𝓢'(E, ℂ)), MemSobolev 2 2 y ∧
      ellipticOperator y = ((load B f u) : 𝓢'(E, ℂ)) ∧ IsNashControl B f z α K u := by
  obtain ⟨u, hu⟩ := exists_nash_equilibrium B f z α K hconv hclosed hne hα
  exact ⟨u, state B f u, state_memSobolev B f u, state_spec B f u,
    (isNashControl_iff B f z α K u).mpr hu⟩

end OptimizationDynamics.OptimalControl.SobolevGame
