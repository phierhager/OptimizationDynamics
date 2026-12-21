/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Bessel
public import OptimizationDynamics.OptimalControl.LinearQuadratic
import OptimizationDynamics.Meta.Provenance

/-!
# Optimal control of a concrete Sobolev elliptic equation

The original state constraint is `(I - (2π)⁻² Δ)y = f + Bu` on the whole
finite-dimensional Euclidean space, with complex L² loads and a real Hilbert
control space. The cost tracks the canonical Bessel H² norm of the physical
state error. Every H² target is represented by its unique L² Bessel coordinate.

The physical state is constructed from the original load. Equality of the cost
for every original feasible H² state reduces the problem to the existing
quadratic tracking theorem; no state, derivative or optimizer is assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory TemperedDistribution Set
open OptimizationDynamics.PDE.Elliptic.Bessel
open scoped SchwartzMap ENNReal

namespace OptimizationDynamics.OptimalControl.Sobolev

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The constructed physical H² state for the original distributed load. -/
def state (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (u : U) : 𝓢'(E, ℂ) := solution (f + B u)

/-- Native H² regularity of the actual controlled state. -/
theorem state_memSobolev (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (u : U) : MemSobolev 2 2 (state B f u) :=
  solution_memSobolev _

/-- Every control has a state solving the original differential equation. -/
theorem state_spec (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (u : U) :
    ellipticOperator (state B f u) = ((f + B u : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) :=
  solution_spec _

/-- The actual state's canonical Bessel coordinate is computed from the load. -/
@[simp]
theorem state_coordinate (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (u : U) :
    coordinate (state B f u) (state_memSobolev B f u) = f + B u := coordinate_solution _

/-- Original H² state-tracking cost with positive or zero control regularization.
The desired physical state is `solution z`, not the L² load `z` itself. -/
def objective (z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (u : U)
    (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y) : ℝ :=
  (1 / 2 : ℝ) * ‖coordinate y hy - z‖ ^ 2 + α / 2 * ‖u‖ ^ 2

omit [InnerProductSpace ℝ U] in
/-- The tracking term is explicitly the canonical H² norm of the physical
distributional state error, not the physical L² norm of that state error. -/
theorem objective_eq_state_error (z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (u : U)
    (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y) :
    objective z α u y hy =
      (1 / 2 : ℝ) * ‖coordinate (y - solution z) (hy.sub (solution_memSobolev z))‖ ^ 2 +
        α / 2 * ‖u‖ ^ 2 := by
  rw [coordinate_sub y (solution z) hy (solution_memSobolev z), coordinate_solution]
  rfl

/-- The reduced cost evaluates the original Sobolev cost at the constructed state. -/
def reducedObjective (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (u : U) : ℝ :=
  objective z α u (state B f u) (state_memSobolev B f u)

/-- Equality holds for every original feasible state, rather than merely for a
postulated solution map or a separately supplied reduced objective. -/
theorem objective_of_equation (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (u : U)
    (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y)
    (he : ellipticOperator y = ((f + B u : Lp ℂ 2 volume) : 𝓢'(E, ℂ))) :
    objective z α u y hy = trackingObjective B (z - f) α u := by
  have hc := coordinate_of_equation (f + B u) y hy he
  have ha : f + B u - z = B u - (z - f) := by abel
  simp only [objective, trackingObjective, hc, ha]

/-- The exact reduced functional is the existing quadratic tracking functional. -/
theorem reducedObjective_eq (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) :
    reducedObjective B f z α = trackingObjective B (z - f) α :=
  funext fun u ↦ objective_of_equation B f z α u _ _ (state_spec B f u)

/-- Global control optimality compares against every original admissible control
and every native H² state satisfying its distributional elliptic equation. -/
def IsOptimalControl (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (K : Set U) (u : U) : Prop :=
  u ∈ K ∧ ∀ v ∈ K, ∀ (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y),
    ellipticOperator y = ((f + B v : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) →
      reducedObjective B f z α u ≤ objective z α v y hy

/-- Original feasible-pair optimality is equivalent to reduced minimization. -/
theorem isOptimalControl_iff (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (K : Set U) (u : U) :
    IsOptimalControl B f z α K u ↔ u ∈ K ∧ IsMinOn (trackingObjective B (z - f) α) K u := by
  constructor
  · intro hm
    refine ⟨hm.1, fun v hv ↦ ?_⟩
    change trackingObjective B (z - f) α u ≤ trackingObjective B (z - f) α v
    have h := hm.2 v hv (state B f v) (state_memSobolev B f v) (state_spec B f v)
    simpa only [reducedObjective_eq,
      objective_of_equation B f z α v _ _ (state_spec B f v)] using h
  · rintro ⟨hu, hm⟩
    refine ⟨hu, fun v hv y hy he ↦ ?_⟩
    rw [reducedObjective_eq, objective_of_equation B f z α v y hy he]
    exact hm hv

/-- Original control differences bound physical state differences in the
canonical Bessel H² norm, with the actual actuator constant. -/
theorem state_stability (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (u v : U) :
    ‖coordinate (state B f u) (state_memSobolev B f u) -
      coordinate (state B f v) (state_memSobolev B f v)‖ ≤ ‖B‖ * ‖u - v‖ := by
  rw [state_coordinate, state_coordinate]
  have he : f + B u - (f + B v) = B (u - v) := by rw [map_sub]; abel
  rw [he]
  exact B.le_opNorm _

/-- Differentiability in the canonical H² coordinates follows from the actual
distributional solution, with derivative the original actuator. -/
theorem hasFDerivAt_stateCoordinate (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) (u : U) :
    HasFDerivAt (fun v ↦ coordinate (state B f v) (state_memSobolev B f v)) B u := by
  simp only [state_coordinate]
  exact B.hasFDerivAt.const_add f

variable [CompleteSpace U]

/-- The scalar reduced derivative is computed from the original Sobolev cost and
the actual physical state, using the existing real Hilbert adjoint. -/
@[main_result, folklore]
theorem hasFDerivAt_reducedObjective (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) (u : U) :
    HasFDerivAt (reducedObjective B f z α)
      (innerSL ℝ (trackingGradient B (z - f) α u)) u := by
  rw [reducedObjective_eq]
  exact hasFDerivAt_trackingObjective B (z - f) α u

/-- The computed variational inequality is necessary and sufficient for an
original feasible-pair global optimum on a convex control set. -/
@[main_result, folklore]
theorem isOptimalControl_iff_variationalInequality
    (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) {K : Set U}
    (hK : Convex ℝ K) (hα : 0 ≤ α) (u : U) :
    IsOptimalControl B f z α K u ↔
      u ∈ K ∧ ∀ v ∈ K, 0 ≤ inner ℝ (trackingGradient B (z - f) α u) (v - u) := by
  rw [isOptimalControl_iff]
  constructor
  · rintro ⟨hu, hm⟩
    exact (isMinOn_trackingObjective_iff B (z - f) α hK hα hu).mp hm
  · rintro ⟨hu, hv⟩
    exact ⟨hu, (isMinOn_trackingObjective_iff B (z - f) α hK hα hu).mpr ⟨hu, hv⟩⟩

/-- Original L² forcing, actuator, target and positive regularization construct
a unique optimal control and its actual H² state on every nonempty closed
convex admissible subset of the real Hilbert control space. -/
@[main_result, folklore]
theorem existsUnique_optimal_control (B : U →L[ℝ] Lp ℂ 2 (volume : Measure E))
    (f z : Lp ℂ 2 (volume : Measure E)) (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, IsOptimalControl B f z α K u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_tracking_minimizer B (z - f) α hconv hclosed hne hα
  exact ⟨u, (isOptimalControl_iff B f z α K u).mpr hu,
    fun v hv ↦ huniq v ((isOptimalControl_iff B f z α K v).mp hv)⟩

end OptimizationDynamics.OptimalControl.Sobolev
