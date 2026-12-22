/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Semilinear
public import OptimizationDynamics.OptimalControl.Elliptic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.WeakDual
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Optimal Control of Concrete Sobolev Elliptic PDEs

This module instantiates and extends elliptic optimal control directly on concrete Sobolev spaces
over boxes `Ω = ∏ i, (a i, b i)` (`d = n + 1`):

1. **Physical `L²(Ω)` tracking control of Dirichlet elliptic PDEs** (`BoxH1Zero a b`):
   `min_{u ∈ K} 1/2 ‖y(u) - y_d‖²_{L²(Ω)} + α/2 ‖u‖²`, where
   `-div(κ ∇y) + c₀ y = f₀ + B u`,
   with concrete `L²` adjoint PDE `p(u)` and existence/uniqueness + VI optimality on any
   nonempty closed convex Hilbert control set `K ⊆ U`.
2. **Concrete Robin boundary trace control** (`BoxH1 a b`):
   `min_{u ∈ K} 1/2 ‖y(u) - y_d‖²_{L²(Ω)} + α/2 ‖u‖²`, where `y(u)` solves
   the Robin BVP with
   control acting through `boundaryL2Dual a b i (G u)` on face `i`, with adjoint trace gradient
   `(γ_{i,-} p(u), γ_{i,+} p(u))`.
3. **Nonconvex 1D semilinear elliptic optimal control** (`BoxH1Zero1D α₀ β₀`,
   `φ ∈ C¹`, `φ' ≥ 0`):
   global minimizer existence on any nonempty closed convex `K ⊆ U` (`reg > 0`) via Hilbert weak
   sequential compactness, Rellich–Kondrachov `boxH1Zero1D_compact_embedding`, and 1D
   equicontinuity; plus exact Fréchet derivative via `hasFDerivAt_box1DSemilinearSolution`,
   linearized adjoint PDE, and first-order variational inequality optimality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.Elliptic
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.SobolevElliptic

section DirichletL2Control

variable {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ j, a j < b j)
  (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ)
  (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
  (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
  {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
  (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
  (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
  (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
  (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (B : U →L[ℝ] Lp ℝ 2 (boxMeasure a b)) (f₀ yd : Lp ℝ 2 (boxMeasure a b)) (α : ℝ)

/-- Concrete weak Dirichlet state `y(u) ∈ BoxH1Zero a b` solving
`-div(κ ∇y) + c₀ y = f₀ + B u`. -/
def dirichletState (u : U) : BoxH1Zero a b :=
  state (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((h1ZeroL2Dual a b).comp B) (h1ZeroL2Dual a b f₀) u

/-- Physical `L²(Ω)` tracking objective `1/2 ‖y(u) - yd‖²_{L²(Ω)} + α/2 ‖u‖²`. -/
def dirichletL2Objective (u : U) : ℝ :=
  reducedObjective
    (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((h1ZeroL2Dual a b).comp B) (h1ZeroL2Dual a b f₀) (h1ZeroVal a b) yd α u

omit [CompleteSpace U] in
/-- Physical `L²(Ω)` tracking objective value equals the explicit norm-squared formula. -/
theorem dirichletL2Objective_eq (u : U) :
    dirichletL2Objective a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max hκ_low hκ_bnd
        hc_low hc_bnd B f₀ yd α u =
      (1 / 2 : ℝ) * ‖h1ZeroVal a b
        (dirichletState a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max
        hc_max hκ_low hκ_bnd hc_low hc_bnd B f₀ u) - yd‖ ^ 2 + α / 2 * ‖u‖ ^ 2 :=
  reducedObjective_eq _ _ _ _ _ _ _ u

/-- Concrete Dirichlet adjoint state `p(u) ∈ BoxH1Zero a b` solving
`-div(κ ∇p) + c₀ p = y(u) - yd`. -/
def dirichletAdjoint (u : U) : BoxH1Zero a b :=
  adjointState (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((h1ZeroL2Dual a b).comp B) (h1ZeroL2Dual a b f₀) (h1ZeroVal a b) yd u

omit [CompleteSpace U] in
/-- Weak PDE characterization of the concrete Dirichlet adjoint state `p(u)`. -/
@[main_result, folklore]
theorem dirichlet_adjoint_spec (u : U) (v : BoxH1Zero a b) :
    ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd
        (dirichletAdjoint a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max hκ_low hκ_bnd
          hc_low hc_bnd B f₀ yd u) v =
      ⟪h1ZeroVal a b (dirichletState a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
        hκ_low hκ_bnd hc_low hc_bnd B f₀ u) - yd, h1ZeroVal a b v⟫_ℝ := by
  rw [ellipticDirichletForm_symm]
  exact adjointState_spec _ _ _ _ _ _ u v

/-- **Concrete `L²(Ω)` Dirichlet optimal control existence and uniqueness**: for `α > 0` and any
nonempty closed convex control set `K ⊆ U`, the physical `L²` tracking control problem attains a
unique global minimizer. -/
@[main_result, folklore]
theorem exists_unique_dirichlet_optimal_control {K : Set U} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn
      (dirichletL2Objective a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max
      hc_max hκ_low hκ_bnd hc_low hc_bnd B f₀ yd α) K u :=
  existsUnique_optimal_control _ _ _ _ _ _ _ hconv hclosed hne hα

/-- **Concrete `L²(Ω)` Dirichlet optimal control VI**: on convex `K ⊆ U` with `α ≥ 0`,
`u ∈ K` minimizes `dirichletL2Objective` iff
`⟪B (v - u), p(u)⟫_{L²} + α ⟪u, v - u⟫ ≥ 0`
for all `v ∈ K`. -/
@[main_result, folklore]
theorem isMinOn_dirichlet_optimal_control_iff {K : Set U} (hK : Convex ℝ K) (hα : 0 ≤ α)
    {u : U} (hu : u ∈ K) :
    IsMinOn (dirichletL2Objective a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max hκ_low
        hκ_bnd hc_low hc_bnd B f₀ yd α) K u ↔
      ∀ v ∈ K, 0 ≤ ⟪B (v - u), h1ZeroVal a b
          (dirichletAdjoint a b hab κ c₀ hκ_meas hc_meas
            hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd B f₀ yd u)⟫_ℝ +
        α * ⟪u, v - u⟫_ℝ := by
  dsimp only [dirichletL2Objective, dirichletAdjoint]
  have h_eq := isMinOn_reducedObjective_iff
    (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((h1ZeroL2Dual a b).comp B) (h1ZeroL2Dual a b f₀) (h1ZeroVal a b) yd α hK hα hu
  change IsMinOn (reducedObjective _ _ _ _ _ _ _) K u ↔ _
  simpa only [ContinuousLinearMap.comp_apply, h1ZeroL2Dual_apply] using h_eq

end DirichletL2Control

section RobinBoundaryControl

variable {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ j, a j < b j)
  (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ) {βL βR : ℝ}
  (hβL : 0 < βL) (hβR : 0 ≤ βR)
  (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
  (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
  {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
  (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
  (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
  (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
  (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
  (faceIdx : Fin (n + 1))
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (G : U →L[ℝ] Lp ℝ 2 (faceMeasure a b faceIdx) × Lp ℝ 2 (faceMeasure a b faceIdx))
  (f₀ yd : Lp ℝ 2 (boxMeasure a b)) (α : ℝ)

/-- Concrete weak Robin state `y(u) ∈ BoxH1 a b` driven by boundary control `G u` on the
left and right faces of coordinate `faceIdx`. -/
def robinBoundaryState (u : U) : BoxH1 a b :=
  state (ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticRobinForm_isCoercive a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((boundaryL2Dual a b faceIdx).comp G) (h1L2Dual a b f₀) u

/-- Physical `L²(Ω)` tracking objective for Robin boundary trace control. -/
def robinBoundaryObjective (u : U) : ℝ :=
  reducedObjective
    (ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticRobinForm_isCoercive a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((boundaryL2Dual a b faceIdx).comp G) (h1L2Dual a b f₀) (h1Val a b) yd α u

/-- Concrete Robin boundary adjoint state `p(u) ∈ BoxH1 a b`. -/
def robinBoundaryAdjoint (u : U) : BoxH1 a b :=
  adjointState
    (ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticRobinForm_isCoercive a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((boundaryL2Dual a b faceIdx).comp G) (h1L2Dual a b f₀) (h1Val a b) yd u

omit [CompleteSpace U] in
/-- Weak PDE characterization of the concrete Robin boundary adjoint state `p(u)`. -/
@[main_result, folklore]
theorem robin_boundary_adjoint_spec (u : U) (v : BoxH1 a b) :
    ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd
        v (robinBoundaryAdjoint a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min hκ_max hc_max
          hκ_low hκ_bnd hc_low hc_bnd faceIdx G f₀ yd u) =
      ⟪h1Val a b
        (robinBoundaryState a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min hκ_max hc_max
        hκ_low hκ_bnd hc_low hc_bnd faceIdx G f₀ u) - yd, h1Val a b v⟫_ℝ :=
  adjointState_spec _ _ _ _ _ _ u v

/-- **Concrete Robin boundary optimal control existence and uniqueness**: for `α > 0` and any
nonempty closed convex `K ⊆ U`, boundary trace control admits a unique global minimizer. -/
@[main_result, folklore]
theorem exists_unique_robin_boundary_optimal_control {K : Set U} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn
      (robinBoundaryObjective a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min
      hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd faceIdx G f₀ yd α) K u :=
  existsUnique_optimal_control _ _ _ _ _ _ _ hconv hclosed hne hα

/-- **Concrete Robin boundary trace optimality VI**: `u ∈ K` minimizes `robinBoundaryObjective`
iff the boundary adjoint trace pairing plus regularization satisfies the Stampacchia VI. -/
@[main_result, folklore]
theorem isMinOn_robin_boundary_optimal_control_iff {K : Set U} (hK : Convex ℝ K) (hα : 0 ≤ α)
    {u : U} (hu : u ∈ K) :
    IsMinOn
      (robinBoundaryObjective a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min hκ_max hc_max
        hκ_low hκ_bnd hc_low hc_bnd faceIdx G f₀ yd α) K u ↔
      ∀ v ∈ K,
        0 ≤ ⟪(G (v - u)).1, traceLeft a b faceIdx
              (robinBoundaryAdjoint a b hab κ c₀ hβL hβR
                hκ_meas hc_meas hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd
                faceIdx G f₀ yd u)⟫_ℝ +
            ⟪(G (v - u)).2, traceRight a b faceIdx
              (robinBoundaryAdjoint a b hab κ c₀ hβL hβR
                hκ_meas hc_meas hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd
                faceIdx G f₀ yd u)⟫_ℝ +
            α * ⟪u, v - u⟫_ℝ := by
  dsimp only [robinBoundaryObjective, robinBoundaryAdjoint]
  have h_eq := isMinOn_reducedObjective_iff
    (ellipticRobinForm a b κ c₀ βL βR hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticRobinForm_isCoercive a b hab κ c₀ hβL hβR hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    ((boundaryL2Dual a b faceIdx).comp G) (h1L2Dual a b f₀) (h1Val a b) yd α hK hα hu
  change IsMinOn (reducedObjective _ _ _ _ _ _ _) K u ↔ _
  simpa only [ContinuousLinearMap.comp_apply, boundaryL2Dual_apply, add_assoc] using h_eq

end RobinBoundaryControl

section HilbertWeakCompactness

/-- Weak sequential compactness of any norm-bounded sequence in an arbitrary real Hilbert space
`U` (without assuming `SeparableSpace U`), obtained by passing to the closed separable span of the
sequence and applying sequential Banach–Alaoglu together with Riesz representation. -/
lemma hilbert_bounded_weak_seq_compact {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (u : ℕ → U) {R : ℝ} (_hR : 0 ≤ R)
    (hbd : ∀ k, ‖u k‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (uStar : U), StrictMono φ ∧ ‖uStar‖ ≤ R ∧
      ∀ w : U, Tendsto (fun k ↦ ⟪u (φ k), w⟫_ℝ) atTop (𝓝 ⟪uStar, w⟫_ℝ) := by
  let S : Submodule ℝ U := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have hS_closed : IsClosed (S : Set U) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_sep : TopologicalSpace.IsSeparable (S : Set U) := by
    rw [Submodule.topologicalClosure_coe]
    exact (Set.countable_range u).isSeparable.span.closure
  have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  let uS : ℕ → S := fun k ↦
    ⟨u k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  let toW : S → WeakDual ℝ S := fun z ↦
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ S z)
  have hmem : ∀ k,
      toW (uS k) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ S) R :=
    fun k ↦ by
      rw [Set.mem_preimage]
      exact (mem_closedBall_zero_iff (a := WeakDual.toStrongDual (toW (uS k)))).mpr (by
        simp only [toW, LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
        exact hbd k)
  obtain ⟨fW, hfW, φ, hφ_mono, hφ_lim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ S 0 R).subseq_of_frequently_in
      (Eventually.of_forall hmem).frequently
  let uStarS : S := (InnerProductSpace.toDual ℝ S).symm (WeakDual.toStrongDual fW)
  refine ⟨φ, (uStarS : U), hφ_mono, ?_, ?_⟩
  · have hnorm : ‖(uStarS : U)‖ = ‖WeakDual.toStrongDual fW‖ := by
      change ‖uStarS‖ = _
      rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ S).symm]
    rw [hnorm]
    exact mem_closedBall_zero_iff.mp (Set.mem_preimage.mp hfW)
  · intro w
    let wS : S := S.orthogonalProjectionOnto w
    have hev : Tendsto (fun k ↦ (toW (uS (φ k))) wS) atTop (𝓝 (fW wS)) :=
      (WeakDual.eval_continuous wS).continuousAt.tendsto.comp hφ_lim
    have hlhs : (fun k ↦ (toW (uS (φ k))) wS) = fun k ↦ ⟪u (φ k), w⟫_ℝ := by
      ext k
      change ⟪uS (φ k), wS⟫_ℝ = _
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (uS (φ k)) w
    have hrhs : fW wS = ⟪(uStarS : U), w⟫_ℝ := by
      have h1 : fW wS = (InnerProductSpace.toDual ℝ S uStarS) wS := by
        simp [uStarS]
      rw [h1]
      change ⟪uStarS, wS⟫_ℝ = _
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left uStarS w
    simpa only [hlhs, hrhs] using hev

/-- Every closed convex subset `K` of a real Hilbert space is weakly sequentially closed. -/
lemma hilbert_weak_limit_mem_closed_convex {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {K : Set U} (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {u : ℕ → U} (huK : ∀ k, u k ∈ K) {uStar : U}
    (hw : ∀ w : U, Tendsto (fun k ↦ ⟪u k, w⟫_ℝ) atTop (𝓝 ⟪uStar, w⟫_ℝ)) :
    uStar ∈ K := by
  have hne : K.Nonempty := ⟨u 0, huK 0⟩
  obtain ⟨p, hpK, hpmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hK_closed.isComplete hK_conv uStar
  have h_le : ∀ w ∈ K, ‖uStar - p‖ ≤ ‖uStar - w‖ := fun w hwK ↦ by
    rw [hpmin]
    exact ciInf_le (f := fun z : K ↦ ‖uStar - z‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨w, hwK⟩
  have h_vi : ∀ z ∈ K, ⟪uStar - p, z - p⟫_ℝ ≤ 0 := fun z hzK ↦ by
    have h_t : ∀ t ∈ Ioc (0 : ℝ) 1,
        ⟪uStar - p, z - p⟫_ℝ ≤ (t / 2) * ‖z - p‖ ^ 2 := by
      intro t ht
      have hm : (1 - t) • p + t • z ∈ K :=
        hK_conv hpK hzK (sub_nonneg.mpr ht.2) ht.1.le (by ring)
      have hdiff : uStar - ((1 - t) • p + t • z) = (uStar - p) - t • (z - p) := by
        module
      have hsq : ‖uStar - p‖ ^ 2 ≤ ‖(uStar - p) - t • (z - p)‖ ^ 2 := by
        rw [← hdiff]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h_le _ hm)
      have h_exp : ‖(uStar - p) - t • (z - p)‖ ^ 2 =
          ‖uStar - p‖ ^ 2 - 2 * t * ⟪uStar - p, z - p⟫_ℝ + t ^ 2 * ‖z - p‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le, real_inner_smul_right]
        ring
      rw [h_exp] at hsq
      nlinarith [ht.1]
    by_contra hpos
    push Not at hpos
    let t := min 1 (⟪uStar - p, z - p⟫_ℝ / (‖z - p‖ ^ 2 + 1))
    have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (div_pos hpos (by positivity)),
      min_le_left _ _⟩
    have hbad := h_t t ht_mem
    have ht_le : t ≤ ⟪uStar - p, z - p⟫_ℝ / (‖z - p‖ ^ 2 + 1) := min_le_right _ _
    have h1 : (t / 2) * ‖z - p‖ ^ 2 ≤
        (⟪uStar - p, z - p⟫_ℝ / (‖z - p‖ ^ 2 + 1) / 2) * ‖z - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht_le zero_le_two) (sq_nonneg _)
    have h2 : (⟪uStar - p, z - p⟫_ℝ / (‖z - p‖ ^ 2 + 1) / 2) * ‖z - p‖ ^ 2 <
        ⟪uStar - p, z - p⟫_ℝ := by
      have hd : 0 < ‖z - p‖ ^ 2 + 1 := by positivity
      rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖z - p‖]
    linarith
  have h_tend :
      Tendsto (fun k ↦ ⟪uStar - p, u k - p⟫_ℝ) atTop
        (𝓝 ⟪uStar - p, uStar - p⟫_ℝ) := by
    have heq : (fun k ↦ ⟪uStar - p, u k - p⟫_ℝ) =
        fun k ↦ ⟪u k, uStar - p⟫_ℝ - ⟪uStar - p, p⟫_ℝ := by
      ext k; rw [inner_sub_right, real_inner_comm (uStar - p) (u k)]
    have heq_lim :
        ⟪uStar - p, uStar - p⟫_ℝ = ⟪uStar, uStar - p⟫_ℝ - ⟪uStar - p, p⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm]
    rw [heq, heq_lim]
    exact (hw (uStar - p)).sub_const _
  have hnorm_sq : ‖uStar - p‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact le_of_tendsto h_tend (Eventually.of_forall fun k ↦ h_vi (u k) (huK k))
  have hnorm_eq : ‖uStar - p‖ ^ 2 = 0 := le_antisymm hnorm_sq (sq_nonneg _)
  have heq0 : uStar = p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_eq))
  simpa [heq0] using hpK

end HilbertWeakCompactness

section Semilinear1DControl

lemma contDiff1_cont {φ : ℝ → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) : Continuous φ :=
  (contDiff1_diff_and_contDeriv hφ).1.continuous

lemma contDiff1_mono {φ : ℝ → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    (hφ'_nn : ∀ t, 0 ≤ deriv φ t) : Monotone φ :=
  monotone_of_deriv_nonneg (contDiff1_diff_and_contDeriv hφ).1 hφ'_nn

variable (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
  (φ : ℝ → ℝ) (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
  (f₀ : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))

/-- Constructed weak state `y(u) ∈ BoxH1Zero1D α₀ β₀` of
`-κ_c y'' + c₀ y + φ(y) = f₀ + B u`. -/
def semilinear1DState (u : U) : BoxH1Zero1D α₀ β₀ :=
  box1DSemilinearSolution α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ (contDiff1_cont hφ)
    (contDiff1_mono hφ hφ'_nn) (f₀ + B u)

private lemma semilinear1D_dirichletForm_symm (u v : BoxH1Zero1D α₀ β₀) :
    ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]) u v =
      ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]) v u :=
  ellipticDirichletForm_symm _ _ _ _ _ _ _ _ _ _ u v

private lemma nemytskii1DFDeriv_symm (y h v : BoxH1Zero1D α₀ β₀) :
    nemytskii1DFDeriv α₀ β₀ hαβ φ hφ y h v =
      nemytskii1DFDeriv α₀ β₀ hαβ φ hφ y v h := by
  rw [nemytskii1DFDeriv_apply, nemytskii1DFDeriv_apply]
  exact setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t _ ↦ by ring)

/-- Linearized bilinear form for the 1D semilinear state equation at control `u`. -/
def semilinear1DLinearForm (u : U) :
    BoxH1Zero1D α₀ β₀ →L[ℝ] BoxH1Zero1D α₀ β₀ →L[ℝ] ℝ :=
  ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]) +
  nemytskii1DFDeriv α₀ β₀ hαβ φ hφ
    (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)

omit [CompleteSpace U] in
/-- Coercivity of the linearized 1D semilinear bilinear form. -/
lemma semilinear1DLinearForm_isCoercive (u : U) :
    IsCoercive
      (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) := by
  obtain ⟨c, hc, hco⟩ := ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀)
    (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  refine ⟨c, hc, fun v ↦ ?_⟩
  dsimp only [semilinear1DLinearForm]
  rw [add_apply, add_apply]
  linarith [hco v, nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ hφ'_nn
    (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) v]

variable (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ)

/-- Physical `L²(α₀, β₀)` tracking objective for the 1D semilinear elliptic PDE. -/
def semilinear1DObjective (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
    (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
    B f₀ u) - yd‖ ^ 2 + reg / 2 * ‖u‖ ^ 2

/-- Concrete linearized adjoint state `p(u) ∈ BoxH1Zero1D α₀ β₀` solving
`-κ_c p'' + (c₀ + φ'(y(u))) p = y(u) - yd`. -/
def semilinear1DAdjoint (u : U) : BoxH1Zero1D α₀ β₀ :=
  solutionOperator
    (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
      B f₀ u)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd)))

omit [CompleteSpace U] in
/-- Weak PDE characterization of the linearized semilinear adjoint state `p(u)`. -/
theorem semilinear1DAdjoint_spec (u : U) (v : BoxH1Zero1D α₀ β₀) :
    semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u
        (semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u) v =
      ⟪h1ZeroVal1D α₀ β₀
          (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd,
        h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
  have hs := solutionOperator_spec
    (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
      B f₀ u)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd))) v
  have h_rhs : h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd)) v =
      ⟪h1ZeroVal1D α₀ β₀
          (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd,
        h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
    rw [h1ZeroL2Dual_apply, ← boxToIntervalL2_inner α₀ β₀,
      (boxToIntervalL2 α₀ β₀).apply_symm_apply]
    rfl
  exact hs.trans h_rhs

omit [CompleteSpace U] in
private lemma semilinear1D_dirichlet_eq_inner (y v : BoxH1Zero1D α₀ β₀) :
    ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]) y v =
      κ_c * ⟪h1ZeroDeriv1D α₀ β₀ y, h1ZeroDeriv1D α₀ β₀ v⟫_ℝ +
        c₀ * ⟪h1ZeroVal1D α₀ β₀ y, h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
  rw [ellipticDirichletForm_apply, Fin.sum_univ_one]
  have h1 : ⟪lpMulOp (boxMeasure (const1 α₀) (const1 β₀)) (fun _ ↦ κ_c)
      aestronglyMeasurable_const hκ.le (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (h1ZeroGrad (const1 α₀) (const1 β₀) 0 y),
      h1ZeroGrad (const1 α₀) (const1 β₀) 0 v⟫_ℝ =
      κ_c * ⟪h1ZeroDeriv1D α₀ β₀ y, h1ZeroDeriv1D α₀ β₀ v⟫_ℝ := by
    change _ = κ_c * ⟪boxToIntervalL2 α₀ β₀ (h1ZeroGrad (const1 α₀) (const1 β₀) 0 y),
      boxToIntervalL2 α₀ β₀ (h1ZeroGrad (const1 α₀) (const1 β₀) 0 v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def, ← integral_const_mul κ_c]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  have h2 : ⟪lpMulOp (boxMeasure (const1 α₀) (const1 β₀)) (fun _ ↦ c₀)
      aestronglyMeasurable_const hc₀ (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
      (h1ZeroVal (const1 α₀) (const1 β₀) y),
      h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ =
      c₀ * ⟪h1ZeroVal1D α₀ β₀ y, h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
    change _ = c₀ * ⟪boxToIntervalL2 α₀ β₀ (h1ZeroVal (const1 α₀) (const1 β₀) y),
      boxToIntervalL2 α₀ β₀ (h1ZeroVal (const1 α₀) (const1 β₀) v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def, ← integral_const_mul c₀]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  rw [h1, h2]

omit [CompleteSpace U] in
private lemma semilinear1DState_spec (u : U) (v : BoxH1Zero1D α₀ β₀) :
    ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) v +
      nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ)
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) v =
      ⟪f₀ + B u, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ := by
  rw [semilinear1D_dirichlet_eq_inner α₀ β₀ κ_c c₀ hκ hc₀]
  exact box1DSemilinearSolution_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ (contDiff1_cont hφ)
    (contDiff1_mono hφ hφ'_nn) (f₀ + B u) v

include hφ'_nn in
private lemma dirichlet1D_semilinear_diff_le
    {y₁ y₂ : BoxH1Zero1D α₀ β₀}
    {g₁ g₂ : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))}
    (hy₁ : ∀ v, ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c)
        (fun _ ↦ c₀)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]) y₁ v +
      nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) y₁ v =
      ⟪g₁, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ)
    (hy₂ : ∀ v, ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c)
        (fun _ ↦ c₀)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]) y₂ v +
      nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) y₂ v =
      ⟪g₂, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ) :
    let a := ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
    let hco := ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
      (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
      aestronglyMeasurable_const hκ hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ hc₀)
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
    ‖y₁ - y₂‖ ≤ (coerciveConst a hco)⁻¹ * ‖g₁ - g₂‖ := by
  intro a hco
  let d := y₁ - y₂
  have hco_d := coerciveConst_spec a hco d
  have hc_pos := coerciveConst_pos a hco
  have hmono : 0 ≤ (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) y₁ -
      nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) y₂) d :=
    nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ) (contDiff1_mono hφ hφ'_nn)
      (mem_univ y₁) (mem_univ y₂)
  rw [sub_apply] at hmono
  have ha_eq : a d d = a y₁ d - a y₂ d :=
    (congrArg (fun f : StrongDual ℝ (BoxH1Zero1D α₀ β₀) ↦ f d)
      (map_sub a y₁ y₂)).trans (sub_apply (a y₁) (a y₂) d)
  rw [ha_eq] at hco_d
  have hg_eq : ⟪g₁ - g₂, h1ZeroVal (const1 α₀) (const1 β₀) d⟫_ℝ =
      ⟪g₁, h1ZeroVal (const1 α₀) (const1 β₀) d⟫_ℝ -
        ⟪g₂, h1ZeroVal (const1 α₀) (const1 β₀) d⟫_ℝ :=
    inner_sub_left _ _ _
  have hc_sq : coerciveConst a hco * ‖d‖ * ‖d‖ ≤ ‖g₁ - g₂‖ * ‖d‖ := by
    have hrhs : ⟪g₁ - g₂, h1ZeroVal (const1 α₀) (const1 β₀) d⟫_ℝ ≤
        ‖g₁ - g₂‖ * ‖d‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (h1ZeroVal_norm_le _ _ d) (norm_nonneg _)))
    linarith [hy₁ d, hy₂ d]
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]; positivity
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have hmul : coerciveConst a hco * ‖d‖ ≤ ‖g₁ - g₂‖ := by nlinarith
    calc ‖d‖ = (coerciveConst a hco)⁻¹ * (coerciveConst a hco * ‖d‖) := by
          field_simp [hc_pos.ne']
      _ ≤ (coerciveConst a hco)⁻¹ * ‖g₁ - g₂‖ :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)

omit [CompleteSpace U] in
private lemma semilinear1DState_sub_norm_le :
    ∃ L : ℝ, 0 < L ∧ ∀ u₁ u₂ : U,
      ‖semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u₁ -
          semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u₂‖ ≤
        L * ‖B (u₁ - u₂)‖ := by
  let a := ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  let hco := ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  refine ⟨(coerciveConst a hco)⁻¹, inv_pos.mpr (coerciveConst_pos a hco),
    fun u₁ u₂ ↦ ?_⟩
  have h1 := dirichlet1D_semilinear_diff_le α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
    (semilinear1DState_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u₁)
    (semilinear1DState_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u₂)
  simpa only [add_sub_add_left_eq_sub, map_sub] using h1

omit [CompleteSpace U] in
/-- **Fréchet derivative of the 1D semilinear tracking objective**: differentiates
`u ↦ 1/2 ‖y(u) - yd‖² + reg/2 ‖u‖²` via `hasFDerivAt_box1DSemilinearSolution` and
evaluates
the reduced gradient via the linearized adjoint state `semilinear1DAdjoint`. -/
@[main_result, folklore]
theorem hasFDerivAt_semilinear1DObjective (u : U) :
    HasFDerivAt
      (semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg)
      ((innerSL ℝ (h1ZeroVal (const1 α₀) (const1 β₀)
        (semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
          B f₀ yd u))).comp B +
        reg • innerSL ℝ u) u := by
  have hS_raw := hasFDerivAt_box1DSemilinearSolution α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ
    hφ'_nn (f₀ + B u)
  have haff : HasFDerivAt (fun z : U ↦ f₀ + B z) B u := by
    simpa [add_comm] using (B.hasFDerivAt.const_add f₀)
  have hS_u : HasFDerivAt
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀)
      ((solutionOperator
          (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
          (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
            B f₀ u)).comp
        ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)) u := by
    refine (hS_raw.comp u haff).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    refine solutionOperator_unique
      (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
      (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ u)
      fun v ↦ ?_
    dsimp only [semilinear1DLinearForm]
    exact solutionOperator_spec _ _ _ v
  have hobs : HasFDerivAt (fun z ↦ h1ZeroVal1D α₀ β₀
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ z) - yd)
      ((h1ZeroVal1D α₀ β₀).comp
        ((solutionOperator
            (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
            (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
              B f₀ u)).comp
          ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B))) u :=
    ((h1ZeroVal1D α₀ β₀).hasFDerivAt.comp u hS_u).sub_const yd
  have htrack := ((hobs.norm_sq).const_mul (1 / 2 : ℝ)).add
    ((hasFDerivAt_id u).norm_sq.const_mul (reg / 2))
  refine htrack.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    id_eq, ContinuousLinearMap.id_apply, smul_eq_mul]
  let dy := (solutionOperator
    (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
      B f₀ u))
    ((h1ZeroL2Dual (const1 α₀) (const1 β₀)) (B h))
  let p := semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u
  have hpair : ⟪h1ZeroVal1D α₀ β₀
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) -
      yd, h1ZeroVal1D α₀ β₀ dy⟫_ℝ =
      ⟪h1ZeroVal (const1 α₀) (const1 β₀) p, B h⟫_ℝ := by
    have h1 :=
      semilinear1DAdjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u dy
    have hsymm :
        semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u p dy =
        semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
          B f₀ u dy p := by
      dsimp only [semilinear1DLinearForm]
      simp only [add_apply]
      rw [semilinear1D_dirichletForm_symm α₀ β₀ κ_c c₀ hκ hc₀ p dy,
        nemytskii1DFDeriv_symm α₀ β₀ hαβ φ hφ _ p dy]
    have hdy := solutionOperator_spec
      (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
      (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ u)
      ((h1ZeroL2Dual (const1 α₀) (const1 β₀)) (B h)) p
    rw [← h1, hsymm, hdy, h1ZeroL2Dual_apply, real_inner_comm]
  rw [nsmul_eq_mul, nsmul_eq_mul]
  norm_num
  rw [hpair]; ring

omit [CompleteSpace U] in
/-- **First-order necessary VI for 1D semilinear elliptic optimal control**: every local or global
minimizer `u ∈ K` on a convex control set `K ⊆ U` satisfies the linearized adjoint variational
inequality `⟪B (v - u), p(u)⟫_{L²} + reg ⟪u, v - u⟫ ≥ 0` for all `v ∈ K`. -/
@[main_result, folklore]
theorem semilinear1D_optimal_control_vi {K : Set U} (hK : Convex ℝ K) {u : U} (hu : u ∈ K)
    (hmin : IsMinOn
      (semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg)
      K u) :
    ∀ v ∈ K, 0 ≤ ⟪B (v - u), h1ZeroVal (const1 α₀) (const1 β₀)
        (semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
          B f₀ yd u)⟫_ℝ +
      reg * ⟪u, v - u⟫_ℝ := fun v hv ↦ by
  have hvi := hmin.fderiv_apply_sub_nonneg hK hu hv
    (hasFDerivAt_semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
      B f₀ yd reg u)
  simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_comm (h1ZeroVal (const1 α₀) (const1 β₀) _) (B (v - u))] using hvi

/-- Uniform `C([α₀, β₀])` convergence from an `H¹₀` bound and strong `L²` convergence. -/
private lemma contRep1D_sup_tendsto_of_bounded_l2_tendsto (hαβ : α₀ < β₀)
    {ySeq : ℕ → BoxH1Zero1D α₀ β₀}
    {yStar : BoxH1Zero1D α₀ β₀} {Bnd : ℝ} (hBnd : ∀ k, ‖ySeq k‖ ≤ Bnd)
    (hl2 : Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀ (ySeq k)) atTop
      (𝓝 (h1ZeroVal1D α₀ β₀ yStar))) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc α₀ β₀,
      |contRep1D α₀ β₀ (ySeq k) t - contRep1D α₀ β₀ yStar t| < ε := by
  intro ε hε
  have hL : 0 < β₀ - α₀ := sub_pos.mpr hαβ
  let M : ℝ := max (Bnd + ‖yStar‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min ((β₀ - α₀) / 2) ((ε / (2 * M)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hL) (pow_pos (div_pos hε (by positivity)) 2)
  have h_l2_ev : ∀ᶠ k in atTop,
      ‖h1ZeroVal1D α₀ β₀ (ySeq k - yStar)‖ < (ε / 2) * √δ := by
    have hnorm := (Metric.tendsto_nhds.mp hl2) ((ε / 2) * √δ) (mul_pos (half_pos hε)
      (Real.sqrt_pos.mpr hδ_pos))
    filter_upwards [hnorm] with k hk
    rwa [map_sub, ← dist_eq_norm]
  filter_upwards [h_l2_ev] with k hk t ht
  have hk_h1 : ‖h1ZeroDeriv1D α₀ β₀ (ySeq k - yStar)‖ ≤ M := by
    have hdrv : ‖h1ZeroDeriv1D α₀ β₀ (ySeq k - yStar)‖ ≤ ‖ySeq k - yStar‖ := by
      rw [h1ZeroDeriv1D_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [boxH1Zero_norm_sq, Fin.sum_univ_one]; exact le_add_of_nonneg_left (sq_nonneg _))
    exact hdrv.trans ((norm_sub_le _ _).trans ((add_le_add (hBnd k) le_rfl).trans
      (le_max_left _ _)))
  have heq : contRep1D α₀ β₀ (ySeq k) t - contRep1D α₀ β₀ yStar t =
      contRep1D α₀ β₀ (ySeq k - yStar) t := by
    have h := contRep1D_add α₀ β₀ (ySeq k - yStar) yStar t
    rw [sub_add_cancel] at h
    linarith
  rw [heq]
  have h_ivl : ∃ a₁ b₁ : ℝ,
      α₀ ≤ a₁ ∧ b₁ ≤ β₀ ∧ b₁ - a₁ = δ ∧ t ∈ Icc a₁ b₁ := by
    by_cases h_rt : t + δ ≤ β₀
    · exact ⟨t, t + δ, ht.1, h_rt, by ring, le_rfl, by linarith [hδ_pos]⟩
    · have hδ_le : δ ≤ (β₀ - α₀) / 2 := min_le_left _ _
      exact ⟨t - δ, t, by linarith [ht.2, not_le.mp h_rt], ht.2, by ring,
        by linarith [hδ_pos], le_rfl⟩
  obtain ⟨a₁, b₁, ha₁_ge, hb₁_le, hsub_len, ha₁_t, ht_b₁⟩ := h_ivl
  have hab_sub : Ioo a₁ b₁ ⊆ Ioo α₀ β₀ := fun s hs ↦ ⟨lt_of_le_of_lt ha₁_ge hs.1,
    lt_of_lt_of_le hs.2 hb₁_le⟩
  have h_pt : ∀ s ∈ Ioo a₁ b₁, |contRep1D α₀ β₀ (ySeq k - yStar) t| ≤
      √δ * M + |contRep1D α₀ β₀ (ySeq k - yStar) s| := fun s hs ↦ by
    have hs_icc : s ∈ Icc α₀ β₀ := Ioo_subset_Icc_self (hab_sub hs)
    have hdiff_st : |s - t| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ha₁_t, ht_b₁, hsub_len]
    have h1 := contRep1D_sub_le α₀ β₀ hαβ.le (ySeq k - yStar) hs_icc ht
    have h2 : √|t - s| * ‖h1ZeroDeriv1D α₀ β₀ (ySeq k - yStar)‖ ≤ √δ * M := by
      rw [abs_sub_comm]
      exact mul_le_mul (Real.sqrt_le_sqrt hdiff_st) hk_h1 (norm_nonneg _)
        (Real.sqrt_nonneg _)
    linarith [abs_sub_abs_le_abs_sub (contRep1D α₀ β₀ (ySeq k - yStar) t)
      (contRep1D α₀ β₀ (ySeq k - yStar) s),
      abs_sub_comm (contRep1D α₀ β₀ (ySeq k - yStar) s)
      (contRep1D α₀ β₀ (ySeq k - yStar) t)]
  have hcont_d : Continuous
      fun s ↦ |contRep1D α₀ β₀ (ySeq k - yStar) (projIcc α₀ β₀ hαβ.le s)| :=
    (((h1ZeroToBCF α₀ β₀ hαβ.le (ySeq k - yStar)).continuous.comp continuous_projIcc).abs)
  have hint_sub : IntegrableOn
      (fun s ↦ |contRep1D α₀ β₀ (ySeq k - yStar) s|) (Ioo a₁ b₁) := by
    have hloc : IntegrableOn (fun s ↦ |contRep1D α₀ β₀ (ySeq k - yStar)
        (projIcc α₀ β₀ hαβ.le s)|) (Icc a₁ b₁) :=
      hcont_d.continuousOn.integrableOn_compact isCompact_Icc
    refine (hloc.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hpr : projIcc α₀ β₀ hαβ.le s = ⟨s, Ioo_subset_Icc_self (hab_sub hs)⟩ :=
      projIcc_of_mem hαβ.le (Ioo_subset_Icc_self (hab_sub hs))
    change |((h1ZeroToBCF α₀ β₀ hαβ.le (ySeq k - yStar))
      (projIcc α₀ β₀ hαβ.le s))| = _
    rw [hpr]; rfl
  have h_avg : δ * |contRep1D α₀ β₀ (ySeq k - yStar) t| ≤
      δ * (√δ * M) + ∫ s in Ioo a₁ b₁, |contRep1D α₀ β₀ (ySeq k - yStar) s| := by
    have hc_int : IntegrableOn
        (fun _ : ℝ ↦ |contRep1D α₀ β₀ (ySeq k - yStar) t|) (Ioo a₁ b₁) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hc_int2 : IntegrableOn (fun _ : ℝ ↦ √δ * M) (Ioo a₁ b₁) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_mono : ∫ _ in Ioo a₁ b₁, |contRep1D α₀ β₀ (ySeq k - yStar) t| ≤
        ∫ s in Ioo a₁ b₁, (√δ * M + |contRep1D α₀ β₀ (ySeq k - yStar) s|) := by
      refine setIntegral_mono_on hc_int (hc_int2.add hint_sub)
        measurableSet_Ioo fun s hs ↦ h_pt s hs
    have hmeas : volume.real (Ioo a₁ b₁) = δ := by
      rw [Real.volume_real_Ioo_of_le (by linarith [ha₁_t, ht_b₁] : a₁ ≤ b₁), hsub_len]
    rw [setIntegral_const, smul_eq_mul, hmeas, integral_add hc_int2 hint_sub,
      setIntegral_const, smul_eq_mul, hmeas] at h_mono
    exact h_mono
  have h_cs_sub : ∫ s in Ioo a₁ b₁, |contRep1D α₀ β₀ (ySeq k - yStar) s| ≤
      √δ * ‖h1ZeroVal1D α₀ β₀ (ySeq k - yStar)‖ := by
    have hind : ∫ s in Ioo a₁ b₁, |contRep1D α₀ β₀ (ySeq k - yStar) s| =
        ∫ s in Ioo α₀ β₀, ((Ioo a₁ b₁).indicator (fun _ ↦ (1 : ℝ)) s) *
          |(h1ZeroVal1D α₀ β₀ (ySeq k - yStar) : ℝ → ℝ) s| := by
      have h1 : ∫ s in Ioo a₁ b₁, |contRep1D α₀ β₀ (ySeq k - yStar) s| =
          ∫ s in Ioo a₁ b₁, |(h1ZeroVal1D α₀ β₀ (ySeq k - yStar) : ℝ → ℝ) s| := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
          (contRep1D_ae_eq α₀ β₀ hαβ (ySeq k - yStar))] with s hs hsm
        rw [hs (hab_sub hsm)]
      have h2 : ∫ s in Ioo α₀ β₀, (Ioo a₁ b₁).indicator (fun s ↦
            |(h1ZeroVal1D α₀ β₀ (ySeq k - yStar) : ℝ → ℝ) s|) s =
          ∫ s in Ioo a₁ b₁, |(h1ZeroVal1D α₀ β₀ (ySeq k - yStar) : ℝ → ℝ) s| := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hab_sub]
      rw [h1, ← h2]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp [Set.indicator]
    have h_l2_bnd : (∫ s in Ioo α₀ β₀, ((Ioo a₁ b₁).indicator (fun _ ↦ (1 : ℝ)) s) *
        |(h1ZeroVal1D α₀ β₀ (ySeq k - yStar) : ℝ → ℝ) s|) ≤
        √δ * ‖h1ZeroVal1D α₀ β₀ (ySeq k - yStar)‖ := by
      have hmem1 : MemLp ((Ioo a₁ b₁).indicator (fun _ ↦ (1 : ℝ))) 2
          (intervalMeasure α₀ β₀) :=
        ((memLp_const (1 : ℝ)).indicator measurableSet_Ioo)
      let f1 := hmem1.toLp ((Ioo a₁ b₁).indicator (fun _ ↦ (1 : ℝ)))
      let f2 := (Lp.memLp (h1ZeroVal1D α₀ β₀ (ySeq k - yStar))).norm.toLp _
      have hf1_norm : ‖f1‖ = √δ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt hδ_pos.le, ← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq1 : ∫ s in Ioo α₀ β₀, ⟪(f1 : ℝ → ℝ) s, (f1 : ℝ → ℝ) s⟫_ℝ =
            ∫ _ in Ioo a₁ b₁, (1 : ℝ) := by
          have hcon : ∫ s in Ioo α₀ β₀,
              ⟪(f1 : ℝ → ℝ) s, (f1 : ℝ → ℝ) s⟫_ℝ =
              ∫ s in Ioo α₀ β₀, Set.indicator (Ioo a₁ b₁) (fun _ ↦ (1 : ℝ)) s := by
            refine integral_congr_ae ?_
            filter_upwards [hmem1.coeFn_toLp] with s hs
            dsimp only [f1]; rw [hs]
            simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Set.indicator]
            split_ifs <;> ring
          rw [hcon, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hab_sub]
        rw [heq1, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioo_of_le (by linarith [ha₁_t, ht_b₁] : a₁ ≤ b₁), hsub_len]
      have hf2_norm : ‖f2‖ = ‖h1ZeroVal1D α₀ β₀ (ySeq k - yStar)‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp (h1ZeroVal1D α₀ β₀ (ySeq k - yStar))).norm.coeFn_toLp]
          with s hs
        change ⟪(f2 : ℝ → ℝ) s, (f2 : ℝ → ℝ) s⟫_ℝ = _
        dsimp only [f2]; rw [hs]
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
        rw [← sq, ← sq, sq_abs]
      have hin : (∫ s in Ioo α₀ β₀, ((Ioo a₁ b₁).indicator (fun _ ↦ (1 : ℝ)) s) *
          |(h1ZeroVal1D α₀ β₀ (ySeq k - yStar) : ℝ → ℝ) s|) = ⟪f1, f2⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmem1.coeFn_toLp,
          (Lp.memLp (h1ZeroVal1D α₀ β₀ (ySeq k - yStar))).norm.coeFn_toLp] with s hs1 hs2
        change _ = ⟪(f1 : ℝ → ℝ) s, (f2 : ℝ → ℝ) s⟫_ℝ
        dsimp only [f1, f2]; rw [hs1, hs2]
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
        ring
      rw [hin, ← hf1_norm, ← hf2_norm]
      exact real_inner_le_norm f1 f2
    exact hind.le.trans h_l2_bnd
  have h_final : δ * |contRep1D α₀ β₀ (ySeq k - yStar) t| < δ * ε := by
    have h1 : √δ ≤ ε / (2 * M) := by
      calc √δ ≤ √((ε / (2 * M)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε / (2 * M) := Real.sqrt_sq (div_pos hε (by positivity)).le
    have h2 : √δ * M ≤ ε / 2 := by
      calc √δ * M ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
        _ = ε / 2 := by field_simp [hM_pos.ne']
    have h3 : √δ * ((ε / 2) * √δ) = δ * (ε / 2) := by
      rw [mul_comm (ε / 2), ← mul_assoc, Real.mul_self_sqrt hδ_pos.le]
    calc δ * |contRep1D α₀ β₀ (ySeq k - yStar) t|
        ≤ δ * (√δ * M) + √δ * ‖h1ZeroVal1D α₀ β₀ (ySeq k - yStar)‖ := h_avg.trans
          (add_le_add le_rfl h_cs_sub)
      _ ≤ δ * (ε / 2) + √δ * ‖h1ZeroVal1D α₀ β₀ (ySeq k - yStar)‖ := by gcongr
      _ < δ * (ε / 2) + √δ * ((ε / 2) * √δ) := by gcongr
      _ = δ * ε := by rw [h3]; ring
  exact lt_of_mul_lt_mul_left h_final hδ_pos.le

private lemma semilinear1D_nem_tendsto (hαβ : α₀ < β₀) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ySeq : ℕ → BoxH1Zero1D α₀ β₀} {yStar : BoxH1Zero1D α₀ β₀}
    {Ry : ℝ} (hy_bd : ∀ k, ‖ySeq k‖ ≤ Ry)
    (hl2 : Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀ (ySeq k)) atTop
      (𝓝 (h1ZeroVal1D α₀ β₀ yStar)))
    (v : BoxH1Zero1D α₀ β₀) :
    Tendsto (fun k ↦ nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) (ySeq k) v) atTop
      (𝓝 (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) yStar v)) := by
  have h_unif := contRep1D_sup_tendsto_of_bounded_l2_tendsto α₀ β₀ hαβ hy_bd hl2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL : 0 < β₀ - α₀ := sub_pos.mpr hαβ
  let Rφ : ℝ := √(β₀ - α₀) * max Ry ‖yStar‖ + 1
  have hunif_φ := isCompact_Icc.uniformContinuousOn_of_continuous
    ((contDiff1_cont hφ).continuousOn (s := Icc (-Rφ) Rφ))
  rw [Metric.uniformContinuousOn_iff] at hunif_φ
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    hunif_φ (ε / (√(β₀ - α₀) * (‖v‖ + 1))) (by positivity)
  filter_upwards [h_unif δ₀ hδ₀_pos] with k hk
  have hmem_R : ∀ w : BoxH1Zero1D α₀ β₀, ‖w‖ ≤ max Ry ‖yStar‖ →
      ∀ t ∈ Icc α₀ β₀,
      contRep1D α₀ β₀ w t ∈ Icc (-Rφ) Rφ := fun w hw t ht ↦ by
    have h_drv_le : ‖h1ZeroDeriv1D α₀ β₀ w‖ ≤ ‖w‖ := by
      rw [h1ZeroDeriv1D_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [boxH1Zero_norm_sq, Fin.sum_univ_one]; exact le_add_of_nonneg_left (sq_nonneg _))
    have h1 : |contRep1D α₀ β₀ w t| ≤ Rφ :=
      (contRep1D_abs_le α₀ β₀ hαβ.le w ht).trans
        ((mul_le_mul_of_nonneg_left (h_drv_le.trans hw) (Real.sqrt_nonneg _)).trans
          (le_add_of_nonneg_right zero_le_one))
    exact abs_le.mp h1
  have hpt_diff : ∀ t ∈ Ioo α₀ β₀,
      |φ (contRep1D α₀ β₀ (ySeq k) t) - φ (contRep1D α₀ β₀ yStar t)| ≤
        ε / (√(β₀ - α₀) * (‖v‖ + 1)) := fun t ht ↦
    (hδ₀ _ (hmem_R _ ((hy_bd _).trans (le_max_left _ _)) t (Ioo_subset_Icc_self ht))
      _ (hmem_R _ (le_max_right _ _) t (Ioo_subset_Icc_self ht))
      (by rw [Real.dist_eq]; exact hk t (Ioo_subset_Icc_self ht))).le
  rw [dist_eq_norm, nemytskii1DDual_apply, nemytskii1DDual_apply, ← inner_sub_left]
  let g1 := (memLp_interval_of_continuous α₀ β₀
    (continuous_nemytskii1DContFun α₀ β₀ hαβ (contDiff1_cont hφ) (ySeq k))).toLp
    (nemytskii1DContFun α₀ β₀ hαβ φ (ySeq k))
  let g2 := (memLp_interval_of_continuous α₀ β₀
    (continuous_nemytskii1DContFun α₀ β₀ hαβ (contDiff1_cont hφ) yStar)).toLp
    (nemytskii1DContFun α₀ β₀ hαβ φ yStar)
  have hnorm_g : ‖g1 - g2‖ ≤
      √(β₀ - α₀) * (ε / (√(β₀ - α₀) * (‖v‖ + 1))) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hmono := integral_mono_ae (L2.integrable_inner (g1 - g2) (g1 - g2))
      ((memLp_interval_of_continuous α₀ β₀ continuous_const).integrable one_le_two) (by
        filter_upwards [Lp.coeFn_sub g1 g2,
          (memLp_interval_of_continuous α₀ β₀ (continuous_nemytskii1DContFun α₀ β₀ hαβ
            (contDiff1_cont hφ) (ySeq k))).coeFn_toLp,
          (memLp_interval_of_continuous α₀ β₀ (continuous_nemytskii1DContFun α₀ β₀ hαβ
            (contDiff1_cont hφ) yStar)).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hsub h1 h2 ht
        have hpr : projIcc α₀ β₀ hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
          projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
        have ha1 : nemytskii1DContFun α₀ β₀ hαβ φ (ySeq k) t =
            φ (contRep1D α₀ β₀ (ySeq k) t) := by
          change φ ((h1ZeroToBCF α₀ β₀ hαβ.le (ySeq k))
            (projIcc α₀ β₀ hαβ.le t)) = _
          rw [hpr]; rfl
        have ha2 : nemytskii1DContFun α₀ β₀ hαβ φ yStar t =
            φ (contRep1D α₀ β₀ yStar t) := by
          change φ ((h1ZeroToBCF α₀ β₀ hαβ.le yStar) (projIcc α₀ β₀ hαβ.le t)) = _
          rw [hpr]; rfl
        dsimp only [g1, g2] at hsub
        rw [hsub, Pi.sub_apply, h1, h2, ha1, ha2]
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
        rw [← sq]
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hpt_diff t ht))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hαβ.le] at hmono
    exact hmono.trans_eq (by rw [mul_pow, Real.sq_sqrt hL.le])
  have hv_le : ‖h1ZeroVal1D α₀ β₀ v‖ ≤ ‖v‖ := by
    rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le _ _ v
  calc ‖⟪g1 - g2, h1ZeroVal1D α₀ β₀ v⟫_ℝ‖
      ≤ ‖g1 - g2‖ * ‖h1ZeroVal1D α₀ β₀ v‖ := abs_real_inner_le_norm _ _
    _ ≤ (√(β₀ - α₀) * (ε / (√(β₀ - α₀) * (‖v‖ + 1)))) * ‖v‖ :=
        mul_le_mul hnorm_g hv_le (norm_nonneg _) (by positivity)
    _ = ε * (‖v‖ / (‖v‖ + 1)) := by
        have hsne : √(β₀ - α₀) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        field_simp
    _ < ε * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
    _ = ε := mul_one ε

private lemma semilinear1D_l2_limit_eq
    (ySub : ℕ → BoxH1Zero1D α₀ β₀) (yStar : BoxH1Zero1D α₀ β₀)
    (zBox : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (hy_weak : ∀ g : BoxH1Zero1D α₀ β₀,
      Tendsto (fun k ↦ ⟪ySub k, g⟫_ℝ) atTop (𝓝 ⟪yStar, g⟫_ℝ))
    (h_l2_int : Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀ (ySub k)) atTop
      (𝓝 (boxToIntervalL2 α₀ β₀ zBox))) :
    h1ZeroVal1D α₀ β₀ yStar = boxToIntervalL2 α₀ β₀ zBox := by
  have h_wk : ∀ w : Lp ℝ 2 (intervalMeasure α₀ β₀),
      Tendsto (fun k ↦ ⟪h1ZeroVal1D α₀ β₀ (ySub k), w⟫_ℝ) atTop
        (𝓝 ⟪h1ZeroVal1D α₀ β₀ yStar, w⟫_ℝ) := fun w ↦ by
    let ℓ : StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
      (innerSL ℝ w).comp (h1ZeroVal1D α₀ β₀)
    let g : BoxH1Zero1D α₀ β₀ :=
      (InnerProductSpace.toDual ℝ (BoxH1Zero1D α₀ β₀)).symm ℓ
    have h_eq : ∀ z : BoxH1Zero1D α₀ β₀,
        ⟪z, g⟫_ℝ = ⟪h1ZeroVal1D α₀ β₀ z, w⟫_ℝ := fun z ↦ by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      dsimp [ℓ]; rw [real_inner_comm]
    simpa only [h_eq] using hy_weak g
  have h_st : ∀ w, Tendsto (fun k ↦ ⟪h1ZeroVal1D α₀ β₀ (ySub k), w⟫_ℝ) atTop
      (𝓝 ⟪boxToIntervalL2 α₀ β₀ zBox, w⟫_ℝ) := fun w ↦
    ((continuous_id.inner continuous_const).tendsto _).comp h_l2_int
  have h_eq0 : ∀ w,
      ⟪h1ZeroVal1D α₀ β₀ yStar - boxToIntervalL2 α₀ β₀ zBox, w⟫_ℝ =
        0 := fun w ↦ by
    rw [inner_sub_left, tendsto_nhds_unique (h_wk w) (h_st w), sub_self]
  have h_sq := h_eq0 (h1ZeroVal1D α₀ β₀ yStar - boxToIntervalL2 α₀ β₀ zBox)
  rw [real_inner_self_eq_norm_sq] at h_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq))

private lemma semilinear1D_weak_state_eq
    (uSub : ℕ → U) (yStar : BoxH1Zero1D α₀ β₀) (uStar : U) {Ry : ℝ}
    (hy_bd : ∀ k, ‖semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀
      (uSub k)‖ ≤ Ry)
    (hu_weak : ∀ g : U, Tendsto (fun k ↦ ⟪uSub k, g⟫_ℝ) atTop (𝓝 ⟪uStar, g⟫_ℝ))
    (hy_weak : ∀ g : BoxH1Zero1D α₀ β₀,
      Tendsto (fun k ↦ ⟪semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ (uSub k), g⟫_ℝ) atTop (𝓝 ⟪yStar, g⟫_ℝ))
    (h_l2_int : Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ (uSub k))) atTop
      (𝓝 (h1ZeroVal1D α₀ β₀ yStar))) :
    yStar =
      semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ uStar := by
  let a := ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  have hy_pde : ∀ v : BoxH1Zero1D α₀ β₀, a yStar v +
      nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) yStar v =
      ⟪f₀ + B uStar, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ := fun v ↦ by
    have ha_lim : Tendsto (fun k ↦ a
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
          B f₀ (uSub k)) v) atTop
        (𝓝 (a yStar v)) := by
      let ℓa : StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
        { toFun := fun z ↦ a z v
          map_add' := fun x y ↦ by rw [map_add, add_apply]
          map_smul' := fun r x ↦ by rw [map_smul, smul_apply]; rfl
          cont := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp a.continuous) }
      let ga := (InnerProductSpace.toDual ℝ (BoxH1Zero1D α₀ β₀)).symm ℓa
      have h_eq : ∀ z : BoxH1Zero1D α₀ β₀, ⟪z, ga⟫_ℝ = a z v := fun z ↦ by
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
      simpa only [h_eq] using hy_weak ga
    have h_nem_lim : Tendsto (fun k ↦ nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ)
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
          B f₀ (uSub k)) v) atTop
        (𝓝 (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ) yStar v)) :=
      semilinear1D_nem_tendsto α₀ β₀ hαβ hφ hy_bd h_l2_int v
    have hrhs_lim : Tendsto
        (fun k ↦ ⟪f₀ + B (uSub k), h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ) atTop
        (𝓝 ⟪f₀ + B uStar, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ) := by
      let ℓu : StrongDual ℝ U :=
        (innerSL ℝ (h1ZeroVal (const1 α₀) (const1 β₀) v)).comp B
      let gu := (InnerProductSpace.toDual ℝ U).symm ℓu
      have hu_lim : Tendsto
          (fun k ↦ ⟪B (uSub k), h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ) atTop
          (𝓝 ⟪B uStar, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ) := by
        have h_eq : ∀ z : U,
            ⟪z, gu⟫_ℝ = ⟪B z, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ :=
          fun z ↦ by
          rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
          dsimp [ℓu]; rw [real_inner_comm]
        simpa only [h_eq] using hu_weak gu
      simp only [inner_add_left]
      exact tendsto_const_nhds.add hu_lim
    have hlhs_lim := ha_lim.add h_nem_lim
    have heq_k : (fun k ↦ a
          (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
            B f₀ (uSub k)) v +
        nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ)
          (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
            B f₀ (uSub k)) v) =
        fun k ↦ ⟪f₀ + B (uSub k), h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ := by
      ext k
      exact semilinear1DState_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ (uSub k) v
    rw [heq_k] at hlhs_lim
    exact tendsto_nhds_unique hlhs_lim hrhs_lim
  have h_diff := dirichlet1D_semilinear_diff_le α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
    hy_pde (semilinear1DState_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
      B f₀ uStar)
  dsimp only at h_diff
  rw [sub_self, norm_zero, mul_zero] at h_diff
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h_diff (norm_nonneg _)))

omit [CompleteSpace U] in
private lemma semilinear1D_inf_le_of_subseq
    (uSub : ℕ → U) (idx : ℕ → ℕ) (uStar : U) (yStar : BoxH1Zero1D α₀ β₀) (M : ℝ)
    (hreg : 0 < reg) (hidx : Tendsto idx atTop atTop)
    (huJ : ∀ k, semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀
        yd reg (uSub k) ≤ M + 1 / ((idx k : ℝ) + 1))
    (hu_weak : ∀ g : U, Tendsto (fun k ↦ ⟪uSub k, g⟫_ℝ) atTop (𝓝 ⟪uStar, g⟫_ℝ))
    (h_l2_int : Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ (uSub k))) atTop
      (𝓝 (h1ZeroVal1D α₀ β₀ yStar)))
    (hyStar_eq : yStar =
      semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ uStar) :
    semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg
      uStar ≤ M := by
  have h_obs_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ (uSub k)) -
      yd‖ ^ 2) atTop (𝓝 ((1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀ yStar - yd‖ ^ 2)) :=
    tendsto_const_nhds.mul ((h_l2_int.sub_const yd).norm.pow 2)
  have h_w_lim : Tendsto (fun k ↦ ⟪uStar, uStar - uSub k⟫_ℝ) atTop (𝓝 0) := by
    have heq : (fun k ↦ ⟪uStar, uStar - uSub k⟫_ℝ) =
        fun k ↦ ⟪uStar, uStar⟫_ℝ - ⟪uSub k, uStar⟫_ℝ := by
      ext k; rw [inner_sub_right, real_inner_comm uStar (uSub k)]
    rw [heq, ← sub_self ⟪uStar, uStar⟫_ℝ]
    exact tendsto_const_nhds.sub (hu_weak uStar)
  have h_m_lim : Tendsto (fun k ↦ M + 1 / ((idx k : ℝ) + 1) +
      reg * ⟪uStar, uStar - uSub k⟫_ℝ) atTop (𝓝 M) := by
    have h_inv : Tendsto (fun k ↦ (1 : ℝ) / ((idx k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hidx).atTop_add
        tendsto_const_nhds)
    simpa using (tendsto_const_nhds.add h_inv).add (tendsto_const_nhds.mul h_w_lim)
  have h_pt_le : ∀ k, (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ (uSub k)) - yd‖ ^ 2 +
      reg / 2 * ‖uStar‖ ^ 2 ≤
      M + 1 / ((idx k : ℝ) + 1) + reg * ⟪uStar, uStar - uSub k⟫_ℝ := fun k ↦ by
    have h_norm_sq :
        ‖uStar‖ ^ 2 ≤ ‖uSub k‖ ^ 2 + 2 * ⟪uStar, uStar - uSub k⟫_ℝ := by
      have h_exp : ‖uSub k - uStar‖ ^ 2 =
          ‖uSub k‖ ^ 2 - 2 * ⟪uStar, uSub k⟫_ℝ + ‖uStar‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have h_sub : ⟪uStar, uStar - uSub k⟫_ℝ = ‖uStar‖ ^ 2 - ⟪uStar, uSub k⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖uSub k - uStar‖]
    have h_reg_le : reg / 2 * ‖uStar‖ ^ 2 ≤ reg / 2 * ‖uSub k‖ ^ 2 +
        reg * ⟪uStar, uStar - uSub k⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left h_norm_sq (by positivity : 0 ≤ reg / 2)
      linarith
    have hjk := huJ k
    dsimp only [semilinear1DObjective] at hjk
    linarith [hjk, h_reg_le]
  have h_final := le_of_tendsto_of_tendsto' (h_obs_lim.add tendsto_const_nhds) h_m_lim h_pt_le
  simpa only [semilinear1DObjective, ← hyStar_eq] using h_final

private lemma semilinear1D_bounded_min_seq {K : Set U} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hreg : 0 < reg) :
    ∃ (u : ℕ → U) (φ₁ : ℕ → ℕ) (uStar : U) (Ru M : ℝ),
      BddBelow (semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd
        reg '' K) ∧
      M = sInf (semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd
        reg '' K) ∧
      StrictMono φ₁ ∧ uStar ∈ K ∧ (∀ k, ‖u k‖ ≤ Ru) ∧
      (∀ g : U, Tendsto (fun k ↦ ⟪u (φ₁ k), g⟫_ℝ) atTop (𝓝 ⟪uStar, g⟫_ℝ)) ∧
      (∀ k, semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd
        reg (u k) ≤ M + 1 / ((k : ℝ) + 1)) := by
  let J := semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg
  obtain ⟨u₀, hu₀⟩ := hne
  have hJ_nonneg : ∀ u, 0 ≤ J u := fun u ↦ add_nonneg (by positivity) (by positivity)
  have hbdd : BddBelow (J '' K) := ⟨0, fun _ ⟨u, _, hu_eq⟩ ↦ hu_eq ▸ hJ_nonneg u⟩
  let M : ℝ := sInf (J '' K)
  have h_ex : ∀ k : ℕ, ∃ u ∈ K, J u ≤ M + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : M < M + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right M (by positivity)
    obtain ⟨y, hy, hy_lt⟩ := exists_lt_of_csInf_lt ⟨J u₀, mem_image_of_mem J hu₀⟩ hlt
    obtain ⟨u, huK, rfl⟩ := hy
    exact ⟨u, huK, hy_lt.le⟩
  choose u huK huJ using h_ex
  let Ru : ℝ := √((2 * (M + 1)) / reg)
  have hM_nn : 0 ≤ M := le_csInf ⟨J u₀, mem_image_of_mem J hu₀⟩
    fun _ ⟨u, _, hu_eq⟩ ↦ hu_eq ▸ hJ_nonneg u
  have hu_bd : ∀ k, ‖u k‖ ≤ Ru := fun k ↦ by
    have hk1 : reg / 2 * ‖u k‖ ^ 2 ≤ M + 1 := by
      have hle : J (u k) ≤ M + 1 := (huJ k).trans (add_le_add le_rfl (by
        rw [div_le_one (by positivity)]; linarith))
      have h0 : 0 ≤ J (u k) - reg / 2 * ‖u k‖ ^ 2 := by
        dsimp only [J, semilinear1DObjective]; rw [add_sub_cancel_right]; positivity
      linarith [hle, h0]
    have hk2 : ‖u k‖ ^ 2 ≤ (2 * (M + 1)) / reg := by rw [le_div_iff₀ hreg]; linarith
    calc ‖u k‖ = √(‖u k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Ru := Real.sqrt_le_sqrt hk2
  obtain ⟨φ₁, uStar, hφ₁_mono, _, hφ₁_weak⟩ :=
    hilbert_bounded_weak_seq_compact u (Real.sqrt_nonneg _) hu_bd
  have huStar_K : uStar ∈ K := hilbert_weak_limit_mem_closed_convex hclosed hconv
    (fun k ↦ huK (φ₁ k)) hφ₁_weak
  exact ⟨u, φ₁, uStar, Ru, M, hbdd, rfl, hφ₁_mono, huStar_K, hu_bd, hφ₁_weak, huJ⟩

omit [CompleteSpace U] in
private lemma semilinear1D_extract_l2 (hαβ : α₀ < β₀)
    (ySub : ℕ → BoxH1Zero1D α₀ β₀) (yStar : BoxH1Zero1D α₀ β₀) {Ry : ℝ}
    (hy_bd : ∀ k, ‖ySub k‖ ≤ Ry)
    (hy_weak : ∀ g : BoxH1Zero1D α₀ β₀,
      Tendsto (fun k ↦ ⟪ySub k, g⟫_ℝ) atTop (𝓝 ⟪yStar, g⟫_ℝ)) :
    ∃ φ₃ : ℕ → ℕ, StrictMono φ₃ ∧
      Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀ (ySub (φ₃ k))) atTop
        (𝓝 (h1ZeroVal1D α₀ β₀ yStar)) := by
  have h_cpt := (boxH1Zero1D_compact_embedding α₀ β₀ hαβ Ry).isSeqCompact
  have h_in : ∀ k, h1ZeroVal (const1 α₀) (const1 β₀) (ySub k) ∈
      closure (h1ZeroVal (const1 α₀) (const1 β₀) '' Metric.closedBall 0 Ry) := fun k ↦
    subset_closure ⟨ySub k, mem_closedBall_zero_iff.mpr (hy_bd k), rfl⟩
  obtain ⟨zBox, _, φ₃, hφ₃_mono, hφ₃_l2⟩ := h_cpt h_in
  have h_l2_int : Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀ (ySub (φ₃ k))) atTop
      (𝓝 (boxToIntervalL2 α₀ β₀ zBox)) :=
    (boxToIntervalL2 α₀ β₀).continuous.tendsto _ |>.comp hφ₃_l2
  have h_val_eq : h1ZeroVal1D α₀ β₀ yStar = boxToIntervalL2 α₀ β₀ zBox :=
    semilinear1D_l2_limit_eq α₀ β₀ (fun k ↦ ySub (φ₃ k)) yStar zBox
      (fun g ↦ (hy_weak g).comp hφ₃_mono.tendsto_atTop) h_l2_int
  have h_l2_int' : Tendsto (fun k ↦ h1ZeroVal1D α₀ β₀ (ySub (φ₃ k))) atTop
      (𝓝 (h1ZeroVal1D α₀ β₀ yStar)) := h_val_eq.symm ▸ h_l2_int
  exact Exists.intro φ₃ (And.intro hφ₃_mono h_l2_int')

/-- **Global existence of optimal control for 1D semilinear elliptic PDEs**: for any nonempty
closed convex control set `K ⊆ U` and `reg > 0`, the nonconvex reduced tracking cost
`semilinear1DObjective` attains a global minimizer `u* ∈ K`. -/
@[main_result, folklore]
theorem exists_semilinear1D_optimal_control {K : Set U} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hreg : 0 < reg) :
    ∃ u ∈ K, IsMinOn
      (semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
        B f₀ yd reg) K u := by
  obtain ⟨u, φ₁, uStar, Ru, M, hbdd, hM_eq, hφ₁_mono, huStar_K, hu_bd, hφ₁_weak,
      huJ⟩ :=
    semilinear1D_bounded_min_seq α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg
      hconv hclosed hne hreg
  let ySeq : ℕ → BoxH1Zero1D α₀ β₀ := fun k ↦
    semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ (u (φ₁ k))
  obtain ⟨L, hL_pos, h_lip⟩ :=
    semilinear1DState_sub_norm_le α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀
  let s0 := semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ 0
  let Ry : ℝ := L * (‖f₀‖ + ‖B‖ * Ru) + ‖s0‖
  have hy_bd : ∀ k, ‖ySeq k‖ ≤ Ry := fun k ↦ by
    have h_sub_lip : ‖ySeq k - s0‖ ≤ L * ‖B (u (φ₁ k) - 0)‖ := h_lip (u (φ₁ k)) 0
    have hb : ‖B (u (φ₁ k) - 0)‖ ≤ ‖B‖ * Ru := by
      rw [sub_zero]
      exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu_bd _) (norm_nonneg _))
    have h0 : ‖ySeq k‖ ≤ ‖ySeq k - s0‖ + ‖s0‖ := by
      calc ‖ySeq k‖ = ‖(ySeq k - s0) + s0‖ := by congr 1; abel
        _ ≤ ‖ySeq k - s0‖ + ‖s0‖ := norm_add_le (ySeq k - s0) s0
    have h1 : ‖ySeq k - s0‖ ≤ L * (‖f₀‖ + ‖B‖ * Ru) := by
      calc ‖ySeq k - s0‖ ≤ L * ‖B (u (φ₁ k) - 0)‖ := h_sub_lip
        _ ≤ L * (‖B‖ * Ru) := mul_le_mul_of_nonneg_left hb hL_pos.le
        _ ≤ L * (‖f₀‖ + ‖B‖ * Ru) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg f₀)) hL_pos.le
    exact h0.trans (add_le_add h1 le_rfl)
  have hRy_nn : 0 ≤ Ry := (norm_nonneg (ySeq 0)).trans (hy_bd 0)
  obtain ⟨φ₂, yStar, hφ₂_mono, _, hφ₂_weak⟩ :=
    hilbert_bounded_weak_seq_compact ySeq hRy_nn hy_bd
  obtain ⟨φ₃, hφ₃_mono, h_l2_int⟩ :=
    semilinear1D_extract_l2 α₀ β₀ hαβ (fun k ↦ ySeq (φ₂ k)) yStar
      (fun k ↦ hy_bd (φ₂ k)) hφ₂_weak
  let ψ : ℕ → ℕ := φ₂ ∘ φ₃
  have hψ_mono : StrictMono ψ := hφ₂_mono.comp hφ₃_mono
  have hyStar_eq : yStar =
      semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ uStar :=
    semilinear1D_weak_state_eq α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀
      (fun k ↦ u (φ₁ (ψ k))) yStar uStar (fun k ↦ hy_bd (ψ k))
      (fun g ↦ (hφ₁_weak g).comp hψ_mono.tendsto_atTop)
      (fun g ↦ (hφ₂_weak g).comp hφ₃_mono.tendsto_atTop) h_l2_int
  have hJ_star :
      semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg
        uStar ≤ M :=
    semilinear1D_inf_le_of_subseq α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg
      (fun k ↦ u (φ₁ (ψ k))) (fun k ↦ φ₁ (ψ k)) uStar yStar M hreg
      (hφ₁_mono.comp hψ_mono).tendsto_atTop (fun k ↦ huJ (φ₁ (ψ k)))
      (fun g ↦ (hφ₁_weak g).comp hψ_mono.tendsto_atTop) h_l2_int hyStar_eq
  refine ⟨uStar, huStar_K, fun v hv ↦ le_trans hJ_star ?_⟩
  rw [hM_eq]
  exact csInf_le hbdd (mem_image_of_mem _ hv)

end Semilinear1DControl

end OptimizationDynamics.OptimalControl.SobolevElliptic
