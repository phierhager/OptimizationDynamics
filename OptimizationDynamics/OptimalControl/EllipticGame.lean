/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Elliptic
public import OptimizationDynamics.Game.Potential
import OptimizationDynamics.Meta.Provenance

/-!
# Nash games constrained by coercive weak elliptic equations

Finitely many players control one state through bounded continuous-dual loads.
The state form is bounded and coercive on a real Hilbert space; symmetry is not
required. Players share a bounded observation operator, have distinct targets,
and use a common positive quadratic control penalty for existence. Their
admissible sets may be unbounded and their control spaces infinite dimensional.

An exact potential is completed to the existing quadratic tracking functional
on the native Hilbert product `PiLp 2 U`. Its constructed minimizer gives actual
Nash optimality. Each player's derivative, transposed weak adjoint and necessary
and sufficient variational inequality reuse the single-controller elliptic API.
No state, optimizer, derivative or equilibrium certificate is supplied.

These are standard quadratic potential-game and weak-control facts, recorded as
folklore without a mathematical originality claim. Concrete differential and
Sobolev realizations require identifying the actual state equation and cost.
-/

@[expose] public section

noncomputable section

open Finset Set WithLp

namespace OptimizationDynamics.OptimalControl.EllipticGame

variable {I : Type*} [Fintype I] [DecidableEq I] {U : I → Type*} {H : Type*}
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
  [∀ i, CompleteSpace (U i)] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Quadratic

omit [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
  [∀ i, CompleteSpace (U i)] in
private theorem sum_deviate_sub {W : Type*} [AddCommGroup W]
    (F : (i : I) → U i → W) (u : (i : I) → U i) (i : I) (v : U i) :
    (∑ j, F j (Game.deviate u i v j)) - ∑ j, F j (u j) = F i v - F i (u i) := by
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j _ hj
    simp only [Game.deviate_of_ne _ hj, sub_self]
  · simp

variable (K : (i : I) → Set (U i)) (A : (i : I) → U i →L[ℝ] H) (f : H) (z : I → H) (α : ℝ)

private def observation (u : (i : I) → U i) : H := f + ∑ i, A i (u i)

private def game : Game I U where
  strategies := K
  loss i u := (1 / 2 : ℝ) * ‖observation A f u - z i‖ ^ 2 + α / 2 * ‖u i‖ ^ 2

private def potential (u : (i : I) → U i) : ℝ :=
  (1 / 2 : ℝ) * ‖observation A f u‖ ^ 2 + α / 2 * ∑ i, ‖u i‖ ^ 2 -
    ∑ i, inner ℝ (z i) (A i (u i))

omit [CompleteSpace H] [∀ i, CompleteSpace (U i)] in
private theorem observation_deviate_sub (u : (i : I) → U i) (i : I) (v : U i) :
    observation A f (Game.deviate u i v) - observation A f u = A i (v - u i) := by
  simp only [observation, add_sub_add_left_eq_sub, sum_deviate_sub, map_sub]

omit [CompleteSpace H] [∀ i, CompleteSpace (U i)] in
private theorem isPotential : (game K A f z α).IsPotential (potential A f z α) := by
  intro u _ i v _
  have hreg := sum_deviate_sub (fun j (x : U j) ↦ ‖x‖ ^ 2) u i v
  have hlin := sum_deviate_sub (fun j (x : U j) ↦ inner ℝ (z j) (A j x)) u i v
  have hobs := congrArg (fun x ↦ inner ℝ (z i) x) (observation_deviate_sub A f u i v)
  simp only [inner_sub_right, map_sub] at hobs
  have hr := congrArg (fun x : ℝ ↦ α / 2 * x) hreg
  simp only [game, potential, Game.deviate_same, norm_sub_sq_real]
  rw [real_inner_comm (z i) (observation A f (Game.deviate u i v)),
    real_inner_comm (z i) (observation A f u)]
  nlinarith only [hlin, hobs, hr]

private def aggregate : PiLp 2 U →L[ℝ] H := ∑ i, (A i).comp (PiLp.proj 2 U i)

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] [CompleteSpace H] in
private theorem aggregate_apply (w : PiLp 2 U) : aggregate A w = ∑ i, A i (w i) := by
  simp [aggregate]

private def shift : PiLp 2 U := toLp 2 (fun i ↦ α⁻¹ • (A i).adjoint (z i))

omit [DecidableEq I] in
private theorem alpha_inner_shift (hα : α ≠ 0) (w : PiLp 2 U) :
    α * inner ℝ (shift A z α) w = ∑ i, inner ℝ (z i) (A i (w i)) := by
  have he : inner ℝ (shift A z α) w =
      α⁻¹ * ∑ i, inner ℝ (z i) (A i (w i)) := by
    simp [shift, PiLp.inner_apply, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, mul_sum]
  rw [he, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]

omit [DecidableEq I] in
private theorem potential_eq_tracking (hα : α ≠ 0) (w : PiLp 2 U) :
    potential A f z α (ofLp w) =
      OptimalControl.trackingObjective (aggregate A) (-(f + aggregate A (shift A z α))) α
        (w - shift A z α) - α / 2 * ‖shift A z α‖ ^ 2 := by
  have he : aggregate A (w - shift A z α) - (-(f + aggregate A (shift A z α))) =
      observation A f (ofLp w) := by
    rw [map_sub, observation, aggregate_apply]
    abel
  have hl := alpha_inner_shift A z α hα w
  rw [real_inner_comm w (shift A z α)] at hl
  simp only [potential, OptimalControl.trackingObjective, he, norm_sub_sq_real]
  rw [← PiLp.norm_sq_eq_of_L2 U w]
  nlinarith only [hl]

private theorem exists_nash (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty) (hα : 0 < α) : ∃ u, (game K A f z α).IsNashEquilibrium u := by
  let b := shift A z α
  let D : Set (PiLp 2 U) := {v | ∀ i, v i + b i ∈ K i}
  have hc : Convex ℝ D := by
    intro x hx y hy a c ha hc hac i
    have hi := hconv i (hx i) (hy i) ha hc hac
    convert hi using 1
    simp only [PiLp.add_apply, PiLp.smul_apply]
    rw [smul_add, smul_add]
    calc
      a • x i + c • y i + b i = a • x i + c • y i + (a + c) • b i := by
        rw [hac, one_smul]
      _ = a • x i + a • b i + (c • y i + c • b i) := by module
  have hcl : IsClosed D := by
    simp only [D, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (hclosed i).preimage (by fun_prop)
  have hn : D.Nonempty := by
    choose u hu using hne
    refine ⟨toLp 2 u - b, fun i ↦ ?_⟩
    simpa using hu i
  obtain ⟨v, hv, _⟩ := OptimalControl.existsUnique_tracking_minimizer
    (aggregate A) (-(f + aggregate A b)) α hc hcl hn hα
  let u := ofLp (v + b)
  have hu : u ∈ (game K A f z α).profiles := by
    apply (Game.mem_profiles (game K A f z α)).mpr
    intro i
    exact hv.1 i
  have hm : IsMinOn (potential A f z α) (game K A f z α).profiles u := by
    intro y hy
    have hyD : toLp 2 y - b ∈ D := by
      intro i
      simpa [game] using ((Game.mem_profiles (game K A f z α)).mp hy) i
    have hh := hv.2 hyD
    change OptimalControl.trackingObjective _ _ _ v ≤
      OptimalControl.trackingObjective _ _ _ (toLp 2 y - b) at hh
    change potential A f z α (ofLp (v + b)) ≤ potential A f z α (ofLp (toLp 2 y))
    rw [potential_eq_tracking A f z α hα.ne', potential_eq_tracking A f z α hα.ne']
    simpa only [show shift A z α = b from rfl, add_sub_cancel_right] using
      sub_le_sub_right hh (α / 2 * ‖b‖ ^ 2)
  exact ⟨u, (isPotential K A f z α).isOrdinalPotential.isNashEquilibrium_of_isMinOn hu hm⟩

end Quadratic

open OptimizationDynamics.PDE.Elliptic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
  (B : (i : I) → U i →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V)
  (C : V →L[ℝ] H) (z : I → H) (α : ℝ)

/-- The original aggregate control load in the continuous dual of the state space. -/
def load (u : (i : I) → U i) : StrongDual ℝ V := ∑ i, B i (u i)
/-- The constructed weak state for all player controls and the fixed forcing. -/
def state (u : (i : I) → U i) : V := solutionOperator a ha (load B u + f)
private def response (i : I) : U i →L[ℝ] H := C.comp ((solutionOperator a ha).comp (B i))
/-- Finite players minimize their own common-observation tracking error and
quadratic control cost, with separate targets and separate admissible control sets. -/
def game (K : (i : I) → Set (U i)) : Game I U where
  strategies := K
  loss i u := (1 / 2 : ℝ) * ‖C (state a ha B f u) - z i‖ ^ 2 + α / 2 * ‖u i‖ ^ 2

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] [CompleteSpace H] in
private theorem observation_eq (u : (i : I) → U i) :
    C (state a ha B f u) =
      Quadratic.observation (response a ha B C) (C (solutionOperator a ha f)) u := by
  simp [state, load, response, Quadratic.observation, map_add, map_sum, add_comm]

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] [CompleteSpace H] in
private theorem game_eq (K : (i : I) → Set (U i)) :
    game a ha B f C z α K =
      Quadratic.game K (response a ha B C) (C (solutionOperator a ha f)) z α := by
  unfold game Quadratic.game
  congr 1
  funext i u
  rw [observation_eq]

/-- The exact potential uses the common state observation and separate linear
corrections for the different player targets. It is not the sum of losses. -/
def potential (u : (i : I) → U i) : ℝ :=
  (1 / 2 : ℝ) * ‖C (state a ha B f u)‖ ^ 2 + α / 2 * ∑ i, ‖u i‖ ^ 2 -
    ∑ i, inner ℝ (z i) (C (solutionOperator a ha (B i (u i))))

omit [∀ i, CompleteSpace (U i)] [CompleteSpace H] in
/-- Each unilateral loss change equals the change of the actual weak-state
potential. No convexity or positivity of the regularization is needed here. -/
@[main_result, folklore]
theorem isPotential (K : (i : I) → Set (U i)) :
    (game a ha B f C z α K).IsPotential (potential a ha B f C z α) := by
  have he : potential a ha B f C z α =
      Quadratic.potential (response a ha B C) (C (solutionOperator a ha f)) z α := by
    funext u
    simp only [potential, Quadratic.potential, observation_eq, response,
      ContinuousLinearMap.comp_apply]
  rw [game_eq, he]
  exact Quadratic.isPotential K _ _ z α

/-- Original coercive weak PDE data construct a Nash equilibrium on nonempty
closed convex real Hilbert control sets. The common observation and a common
positive regularization give an attained potential minimum; no compactness,
finite dimension, small interaction, state or equilibrium witness is assumed. -/
@[main_result, folklore]
theorem exists_nash_equilibrium (K : (i : I) → Set (U i))
    (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty) (hα : 0 < α) :
    ∃ u, (game a ha B f C z α K).IsNashEquilibrium u := by
  rw [game_eq]
  exact Quadratic.exists_nash K _ _ z α hconv hclosed hne hα

/-- The fixed load seen by one player when the other controls are held fixed. -/
def otherForcing (u : (i : I) → U i) (i : I) : StrongDual ℝ V := load B u + f - B i (u i)

omit [∀ i, CompleteSpace (U i)] in
/-- An actual unilateral control deviation has exactly the single-controller
weak state with the other controls included in its original forcing. -/
@[folklore]
theorem state_deviate (u : (i : I) → U i) (i : I) (v : U i) :
    state a ha B f (Game.deviate u i v) =
      OptimalControl.Elliptic.state a ha (B i) (otherForcing B f u i) v := by
  have hh := Quadratic.sum_deviate_sub (fun j (x : U j) ↦ B j x) u i v
  have he : load B (Game.deviate u i v) + f = B i v + otherForcing B f u i := by
    dsimp [load]
    rw [(sub_eq_iff_eq_add).mp hh]
    dsimp [otherForcing, load]
    abel
  simp only [state, OptimalControl.Elliptic.state, he]

/-- The constructed transposed weak adjoint for one player's observation residual. -/
def adjointState (u : (i : I) → U i) (i : I) : V :=
  adjointSolutionOperator a ha ((innerSL ℝ (C (state a ha B f u) - z i)).comp C)

omit [CompleteSpace H] [∀ i, CompleteSpace (U i)] [DecidableEq I] in
private theorem adjoint_eq (u : (i : I) → U i) (i : I) :
    adjointState a ha B f C z u i =
      OptimalControl.Elliptic.adjointState a ha (B i) (otherForcing B f u i) C (z i) (u i) := by
  classical
  have he := state_deviate a ha B f u i (u i)
  rw [Game.deviate_self] at he
  simp only [adjointState, OptimalControl.Elliptic.adjointState, he]

omit [CompleteSpace H] [∀ i, CompleteSpace (U i)] in
/-- The unilateral loss is exactly the existing elliptic reduced functional,
with the fixed other-player load, rather than an assumed derivative model. -/
@[folklore]
theorem loss_deviate (K : (i : I) → Set (U i)) (u : (i : I) → U i) (i : I) (v : U i) :
    (game a ha B f C z α K).loss i (Game.deviate u i v) =
      OptimalControl.Elliptic.reducedObjective a ha (B i) (otherForcing B f u i) C (z i) α v := by
  rw [OptimalControl.Elliptic.reducedObjective_eq]
  simp only [game, state_deviate, Game.deviate_same]

/-- For convex control sets and nonnegative regularization, actual Nash
optimality is equivalent to all computed player adjoint variational inequalities. -/
@[main_result, folklore]
theorem isNashEquilibrium_iff_variationalInequality (K : (i : I) → Set (U i))
    (hK : ∀ i, Convex ℝ (K i))
    (hα : 0 ≤ α) (u : (i : I) → U i) :
    (game a ha B f C z α K).IsNashEquilibrium u ↔
      (∀ i, u i ∈ K i) ∧ ∀ i, ∀ v ∈ K i,
        0 ≤ (B i (v - u i)) (adjointState a ha B f C z u i) + α * inner ℝ (u i) (v - u i) := by
  rw [Game.isNashEquilibrium_iff_forall_isMinOn, Game.mem_profiles]
  simp only [loss_deviate]
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun i ↦ ?_⟩
    have he := (OptimalControl.Elliptic.isMinOn_reducedObjective_iff a ha (B i)
      (otherForcing B f u i) C (z i) α (hK i) hα (hu i)).mp (h i)
    simpa only [← adjoint_eq] using he
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun i ↦ ?_⟩
    apply (OptimalControl.Elliptic.isMinOn_reducedObjective_iff a ha (B i)
      (otherForcing B f u i) C (z i) α (hK i) hα (hu i)).mpr
    simpa only [← adjoint_eq] using h i

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] in
/-- The original state equation holds for every test vector. -/
@[folklore]
theorem state_spec (u : (i : I) → U i) (v : V) :
    a (state a ha B f u) v = (load B u + f) v := solutionOperator_spec a ha _ v

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] [CompleteSpace H] in
/-- Each actual adjoint solves the transposed original weak form. Symmetry
of the state form is not assumed. -/
@[folklore]
theorem adjointState_spec (u : (i : I) → U i) (i : I) (v : V) :
    a v (adjointState a ha B f C z u i) = inner ℝ (C (state a ha B f u) - z i) (C v) :=
  adjointSolutionOperator_spec a ha _ v

/-- The native Fréchet derivative of each unilateral loss is computed from
the original control operator, the constructed adjoint and the control penalty. -/
@[main_result, folklore]
theorem hasFDerivAt_loss_deviate (K : (i : I) → Set (U i))
    (u : (i : I) → U i) (i : I) :
    HasFDerivAt (fun v ↦ (game a ha B f C z α K).loss i (Game.deviate u i v))
      ((B i).flip (adjointState a ha B f C z u i) + α • innerSL ℝ (u i)) (u i) := by
  have he := funext (loss_deviate a ha B f C z α K u i)
  rw [he, adjoint_eq]
  exact OptimalControl.Elliptic.hasFDerivAt_reducedObjective a ha (B i)
    (otherForcing B f u i) C (z i) α (u i)

/-- Original bounded coercive data construct a joint control, state and
player-adjoint system satisfying the original weak equations, every player VI
and actual Nash optimality against all admissible unilateral controls. -/
@[main_result, folklore]
theorem exists_state_adjoint_nash (K : (i : I) → Set (U i))
    (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty) (hα : 0 < α) :
    ∃ (u : (i : I) → U i) (y : V) (p : I → V),
      (game a ha B f C z α K).IsNashEquilibrium u ∧
      (∀ v, a y v = (load B u + f) v) ∧
      (∀ i v, a v (p i) = inner ℝ (C y - z i) (C v)) ∧
      ∀ i, ∀ v ∈ K i, 0 ≤ (B i (v - u i)) (p i) + α * inner ℝ (u i) (v - u i) := by
  obtain ⟨u, hu⟩ := exists_nash_equilibrium a ha B f C z α K hconv hclosed hne hα
  refine ⟨u, state a ha B f u, adjointState a ha B f C z u, hu, state_spec a ha B f u,
    adjointState_spec a ha B f C z u, ?_⟩
  exact ((isNashEquilibrium_iff_variationalInequality a ha B f C z α K hconv hα.le u).mp hu).2


end OptimizationDynamics.OptimalControl.EllipticGame
