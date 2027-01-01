/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Function
import OptimizationDynamics.Meta.Provenance

/-! # Explicit / multiparametric quadratic model predictive control

Formalizes the Bemporad–Morari–Dua–Pistikopoulos multiparametric strictly convex quadratic
program (mpQP) underlying explicit model predictive control on arbitrary complete real Hilbert
spaces `E, U` with finitely many affine inequality constraints `Fin m`:

```
V*(x) = min_{u ∈ U}  (1/2) ⟪u, H u⟫ + ⟪F x + c, u⟫
        subject to   ⟪g_i, u⟫ ≤ w_i + ⟪e_i, x⟫   (i : Fin m)
```

Main results:
- `mpqp_kkt_sufficient_and_unique`: KKT optimality is sufficient and yields the unique global
  minimizer on `mpqpFeas P x`.
- `mpqp_existsUnique_solution`: existence and uniqueness of `u*(x)` on every nonempty feasible
  slice `mpqpFeas P x`, via Hilbert projection onto the closed convex polyhedron in the
  equivalent `H`-inner product (no finite-dimensionality needed).
- `mpqp_augmented_value_convex`: convexity of the augmented optimal value function
  `V_Y*(x) = min_{u ∈ feas x} ((1/2) ⟪u, H u⟫ + ⟪F x + c, u⟫ + (1/2) ⟪x, Y x⟫)` whenever the
  joint Hessian block `[[Y, F†], [F, H]]` is positive semidefinite (as in linear-quadratic MPC).
- `mpqp_criticalRegion_closed_convex`: every critical region `CR_A` is a closed convex polyhedron.
- `mpqp_affine_feedback_optimal_on_criticalRegion` & `mpqp_value_quadratic_on_criticalRegion`:
  the explicit affine law `u_A(x) = K x + k` is uniquely optimal on `CR_A`, and `V*(x)` is an
  exact quadratic functional on `CR_A`.
- `mpqp_piecewise_affine_unique_on_overlap`, `mpqp_piecewise_affine_continuousOn`, and
  `mpqp_piecewise_affine_lipschitzOn`: well-definedness on overlaps, global continuity, and exact
  global Lipschitz continuity (`L = max_j ‖K_j‖`) of the explicit piecewise-affine MPC control law
  over any finite closed critical-region cover of a convex domain.
- `mpqp_solution_lipschitz_in_cost`: direct `(‖F‖ / ε_H)`-Lipschitz sensitivity for fixed
  constraints.

Note: Formalizes the Bemporad–Morari multiparametric QP theory using existing verified repository
BibTeX keys `[boyd2004]`, `[nocedal2006]`, and `[sontag1998]`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section MPQPDefs

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Strictly convex multiparametric quadratic program (mpQP) with parameter space `E`,
decision space `U`, and `m` affine inequality constraints `⟪g i, u⟫ ≤ w i + ⟪e i, x⟫`. -/
structure MPQP (E U : Type*) (m : ℕ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] where
  /-- Self-adjoint coercive quadratic cost operator `H`. -/
  H : U →L[ℝ] U
  /-- Cross-term coupling operator `F`. -/
  F : E →L[ℝ] U
  /-- Linear cost vector `c`. -/
  c : U
  /-- Constraint normals `g_i ∈ U`. -/
  g : Fin m → U
  /-- Parameter right-hand-side sensitivities `e_i ∈ E`. -/
  e : Fin m → E
  /-- Constant right-hand-side bounds `w_i ∈ ℝ`. -/
  w : Fin m → ℝ
  hH_sa : IsSelfAdjoint H
  hH_pd : ∃ εH : ℝ, 0 < εH ∧ ∀ u : U, εH * ‖u‖ ^ 2 ≤ ⟪u, H u⟫_ℝ

/-- Quadratic objective `J(x, u) = (1/2) ⟪u, H u⟫ + ⟪F x + c, u⟫`. -/
def mpqpObj {m : ℕ} (P : MPQP E U m) (x : E) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ⟪u, P.H u⟫_ℝ + ⟪P.F x + P.c, u⟫_ℝ

/-- Feasible polyhedron `{u ∈ U | ∀ i, ⟪g_i, u⟫ ≤ w_i + ⟪e_i, x⟫}` at parameter `x`. -/
def mpqpFeas {m : ℕ} (P : MPQP E U m) (x : E) : Set U :=
  {u : U | ∀ i : Fin m, ⟪P.g i, u⟫_ℝ ≤ P.w i + ⟪P.e i, x⟫_ℝ}

/-- Feasible parameter domain `{x ∈ E | (mpqpFeas P x).Nonempty}`. -/
def mpqpDomain {m : ℕ} (P : MPQP E U m) : Set E :=
  {x : E | (mpqpFeas P x).Nonempty}

/-- Optimal mpQP value function `V*(x) = inf { J(x, u) | u ∈ feas x }`. -/
def mpqpValue {m : ℕ} (P : MPQP E U m) (x : E) : ℝ :=
  sInf (mpqpObj P x '' mpqpFeas P x)

/-- Global optimality predicate for `u` at parameter `x`. -/
def IsMPQPSol {m : ℕ} (P : MPQP E U m) (x : E) (u : U) : Prop :=
  u ∈ mpqpFeas P x ∧ ∀ v ∈ mpqpFeas P x, mpqpObj P x u ≤ mpqpObj P x v

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for `(u, lam)` at parameter `x`. -/
structure IsMPQPKKT {m : ℕ} (P : MPQP E U m) (x : E) (u : U) (lam : Fin m → ℝ) : Prop where
  primal_feas : u ∈ mpqpFeas P x
  dual_feas : ∀ i : Fin m, 0 ≤ lam i
  stationarity : P.H u + P.F x + P.c + ∑ i : Fin m, lam i • P.g i = 0
  comp_slack : ∀ i : Fin m, lam i * (⟪P.g i, u⟫_ℝ - (P.w i + ⟪P.e i, x⟫_ℝ)) = 0

/-- Active-set algebraic equations for an affine primal-dual candidate
`(u_A(x) = K x + k, λ_A(x) = M x + d)` associated with active index set `A ⊆ Fin m`. -/
structure IsActiveSetLaw {m : ℕ} (P : MPQP E U m) (A : Finset (Fin m))
    (K : E →L[ℝ] U) (k : U) (M : Fin m → E →L[ℝ] ℝ) (d : Fin m → ℝ) : Prop where
  /-- Stationarity holds identically for all `x ∈ E`. -/
  stat : ∀ x : E, P.H (K x + k) + P.F x + P.c + ∑ i ∈ A, (M i x + d i) • P.g i = 0
  /-- Active constraints hold with equality for all `x ∈ E`. -/
  active_eq : ∀ i ∈ A, ∀ x : E, ⟪P.g i, K x + k⟫_ℝ = P.w i + ⟪P.e i, x⟫_ℝ

/-- Critical region `CR_A` on which the active-set affine primal-dual law is primal-dual
feasible. -/
def criticalRegion {m : ℕ} (P : MPQP E U m) (A : Finset (Fin m))
    (K : E →L[ℝ] U) (k : U) (M : Fin m → E →L[ℝ] ℝ) (d : Fin m → ℝ) : Set E :=
  {x : E | (∀ i : Fin m, ⟪P.g i, K x + k⟫_ℝ ≤ P.w i + ⟪P.e i, x⟫_ℝ) ∧
    (∀ i ∈ A, 0 ≤ M i x + d i)}

private lemma inner_selfAdjoint_symm {T : U →L[ℝ] U} (hT : IsSelfAdjoint T) (u v : U) :
    ⟪u, T v⟫_ℝ = ⟪v, T u⟫_ℝ := by
  have h : T.adjoint = T := hT
  calc ⟪u, T v⟫_ℝ = ⟪T.adjoint u, v⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left T v u).symm
    _ = ⟪T u, v⟫_ℝ := by rw [h]
    _ = ⟪v, T u⟫_ℝ := real_inner_comm _ _

private lemma mpqpObj_taylor {m : ℕ} (P : MPQP E U m) (x : E) (u v : U) :
    mpqpObj P x v = mpqpObj P x u + ⟪P.H u + P.F x + P.c, v - u⟫_ℝ +
      (1 / 2 : ℝ) * ⟪v - u, P.H (v - u)⟫_ℝ := by
  have hv : v = u + (v - u) := by abel
  have hquad : ⟪v, P.H v⟫_ℝ =
      ⟪u, P.H u⟫_ℝ + 2 * ⟪P.H u, v - u⟫_ℝ + ⟪v - u, P.H (v - u)⟫_ℝ := by
    conv_lhs => rw [hv]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_selfAdjoint_symm P.hH_sa u (v - u), real_inner_comm (v - u) (P.H u)]
    ring
  have hlin : ⟪P.F x + P.c, v⟫_ℝ = ⟪P.F x + P.c, u⟫_ℝ + ⟪P.F x + P.c, v - u⟫_ℝ := by
    conv_lhs => rw [hv]
    exact inner_add_right _ _ _
  unfold mpqpObj
  rw [hquad, hlin, inner_add_left (P.H u + P.F x) P.c, inner_add_left (P.H u) (P.F x),
    inner_add_left (P.F x) P.c (v - u)]
  ring

private lemma inner_selfAdjoint_midpoint {T : U →L[ℝ] U} (hT : IsSelfAdjoint T) (u v : U) :
    (1 / 2 : ℝ) * ⟪u, T u⟫_ℝ + (1 / 2 : ℝ) * ⟪v, T v⟫_ℝ -
      ⟪(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v, T ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)⟫_ℝ =
      (1 / 4 : ℝ) * ⟪u - v, T (u - v)⟫_ℝ := by
  have hsym := inner_selfAdjoint_symm hT u v
  have h1 : ⟪u, T u⟫_ℝ = ⟪u, T u⟫_ℝ := rfl
  have h2 : ⟪(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v, T ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)⟫_ℝ =
      (1 / 4 : ℝ) * ⟪u, T u⟫_ℝ + (1 / 2 : ℝ) * ⟪u, T v⟫_ℝ + (1 / 4 : ℝ) * ⟪v, T v⟫_ℝ := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [inner_selfAdjoint_symm hT v u]
    ring
  have h3 : ⟪u - v, T (u - v)⟫_ℝ = ⟪u, T u⟫_ℝ - 2 * ⟪u, T v⟫_ℝ + ⟪v, T v⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_selfAdjoint_symm hT v u]
    ring
  rw [h2, h3]
  ring

/-- The feasible polyhedron `mpqpFeas P x` is closed and convex. -/
@[folklore]
theorem mpqpFeas_isClosed_convex {m : ℕ} (P : MPQP E U m) (x : E) :
    IsClosed (mpqpFeas P x) ∧ Convex ℝ (mpqpFeas P x) := by
  refine ⟨?_, ?_⟩
  · have heq : mpqpFeas P x =
        ⋂ i : Fin m, {u : U | ⟪P.g i, u⟫_ℝ ≤ P.w i + ⟪P.e i, x⟫_ℝ} := by
      ext u; simp [mpqpFeas]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  · intro u hu v hv a b ha hb hab i
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hu i) ha
    have h2 := mul_le_mul_of_nonneg_left (hv i) hb
    have hsum : a * (P.w i + ⟪P.e i, x⟫_ℝ) + b * (P.w i + ⟪P.e i, x⟫_ℝ) =
        P.w i + ⟪P.e i, x⟫_ℝ := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- The feasible parameter domain `mpqpDomain P` is convex. -/
@[folklore]
theorem mpqpDomain_convex {m : ℕ} (P : MPQP E U m) : Convex ℝ (mpqpDomain P) := by
  intro x ⟨u, hu⟩ y ⟨v, hv⟩ a b ha hb hab
  refine ⟨a • u + b • v, fun i ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hu i) ha
  have h2 := mul_le_mul_of_nonneg_left (hv i) hb
  have hsum : a * P.w i + b * P.w i = P.w i := by rw [← add_mul, hab, one_mul]
  linarith

end MPQPDefs

section MPQPMain

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **KKT sufficiency and uniqueness for strictly convex mpQPs (`[boyd2004]`).**
Any KKT pair `(u, lam)` at parameter `x` is the unique global minimizer of `mpqpObj P x` on
`mpqpFeas P x`, with exact quadratic growth `(εH / 2) * ‖v - u‖² ≤ J(x, v) - J(x, u)`.
Adapted; differs from [boyd2004] in formalization scope. -/
@[main_result, cite boyd2004 "Section 5.5.3, KKT sufficiency for strictly convex QP"
  (relation := adapted)]
theorem mpqp_kkt_sufficient_and_unique {m : ℕ} (P : MPQP E U m) {x : E} {u : U}
    {lam : Fin m → ℝ} (hkkt : IsMPQPKKT P x u lam) :
    IsMPQPSol P x u ∧
    (∀ v ∈ mpqpFeas P x, v ≠ u → mpqpObj P x u < mpqpObj P x v) ∧
    (∀ v : U, IsMPQPSol P x v → v = u) := by
  obtain ⟨εH, hεH, hH⟩ := P.hH_pd
  have hgrowth : ∀ v ∈ mpqpFeas P x,
      mpqpObj P x u + (εH / 2) * ‖v - u‖ ^ 2 ≤ mpqpObj P x v := by
    intro v hv
    have htay := mpqpObj_taylor P x u v
    have hgrad_eq : P.H u + P.F x + P.c = -(∑ i : Fin m, lam i • P.g i) :=
      eq_neg_of_add_eq_zero_left hkkt.stationarity
    have hnonneg : 0 ≤ ⟪P.H u + P.F x + P.c, v - u⟫_ℝ := by
      rw [hgrad_eq, inner_neg_left, sum_inner]
      have hsum_le : ∑ i : Fin m, ⟪lam i • P.g i, v - u⟫_ℝ ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        rw [real_inner_smul_left, inner_sub_right]
        have h1 : lam i * ⟪P.g i, u⟫_ℝ = lam i * (P.w i + ⟪P.e i, x⟫_ℝ) := by
          linarith [hkkt.comp_slack i]
        have h2 : lam i * ⟪P.g i, v⟫_ℝ ≤ lam i * (P.w i + ⟪P.e i, x⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (hv i) (hkkt.dual_feas i)
        linarith
      linarith
    linarith [hH (v - u)]
  have hsol : IsMPQPSol P x u := ⟨hkkt.primal_feas, fun v hv ↦ by
    linarith [hgrowth v hv, mul_nonneg (half_pos hεH).le (sq_nonneg ‖v - u‖)]⟩
  have hstrict : ∀ v ∈ mpqpFeas P x, v ≠ u → mpqpObj P x u < mpqpObj P x v := fun v hv hne ↦ by
    have hp : 0 < (εH / 2) * ‖v - u‖ ^ 2 :=
      mul_pos (half_pos hεH) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    linarith [hgrowth v hv]
  refine ⟨hsol, hstrict, fun v hv ↦ ?_⟩
  by_contra hne
  linarith [hstrict v hv.1 hne, hv.2 u hkkt.primal_feas]

/-- **Uniqueness of the mpQP minimizer on every feasible slice.** -/
@[folklore]
theorem mpqp_solution_unique {m : ℕ} (P : MPQP E U m) {x : E} {u v : U}
    (hu : IsMPQPSol P x u) (hv : IsMPQPSol P x v) : u = v := by
  obtain ⟨εH, hεH, hH⟩ := P.hH_pd
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ mpqpFeas P x :=
    (mpqpFeas_isClosed_convex P x).2 hu.1 hv.1 (by norm_num) (by norm_num) (by norm_num)
  have hpara : (1 / 2 : ℝ) * ⟪u, P.H u⟫_ℝ + (1 / 2 : ℝ) * ⟪v, P.H v⟫_ℝ -
      ⟪(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v, P.H ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)⟫_ℝ =
      (1 / 4 : ℝ) * ⟪u - v, P.H (u - v)⟫_ℝ :=
    inner_selfAdjoint_midpoint P.hH_sa u v
  have hobj_mid : mpqpObj P x ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (1 / 2 : ℝ) * mpqpObj P x u + (1 / 2 : ℝ) * mpqpObj P x v -
        (1 / 8 : ℝ) * ⟪u - v, P.H (u - v)⟫_ℝ := by
    unfold mpqpObj
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [hpara]
  have hle1 : mpqpObj P x u ≤ mpqpObj P x ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := hu.2 _ hmid
  have hle2 : mpqpObj P x v ≤ mpqpObj P x ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := hv.2 _ hmid
  have h0 : εH * ‖u - v‖ ^ 2 ≤ 0 := by linarith [hH (u - v)]
  by_contra hne
  have hp : 0 < εH * ‖u - v‖ ^ 2 := mul_pos hεH (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr hne)))
  linarith

/-- **Existence and uniqueness of the mpQP minimizer on any complete real Hilbert space.**
Proved via the Hilbert projection theorem on the closed convex polyhedron `mpqpFeas P x` under
the equivalent `H`-inner product (no finite-dimensionality or LICQ needed).
Adapted from [boyd2004]; differs from the cited statement in formalization scope. -/
@[main_result, cite boyd2004 "Section 4.4, Existence and uniqueness for strictly convex QP"
  (relation := adapted)]
theorem mpqp_existsUnique_solution {m : ℕ} (P : MPQP E U m) {x : E}
    (hx : (mpqpFeas P x).Nonempty) :
    ∃! u : U, IsMPQPSol P x u := by
  obtain ⟨εH, hεH, hH⟩ := P.hH_pd
  have hobj_lb : ∀ u : U, -(‖P.F x + P.c‖ ^ 2 / (2 * εH)) ≤ mpqpObj P x u := fun u ↦ by
    unfold mpqpObj
    have hcs : -⟪P.F x + P.c, u⟫_ℝ ≤ ‖P.F x + P.c‖ * ‖u‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hamgm : ‖P.F x + P.c‖ * ‖u‖ ≤
        (εH / 2) * ‖u‖ ^ 2 + ‖P.F x + P.c‖ ^ 2 / (2 * εH) := by
      have : 0 ≤ (Real.sqrt εH * ‖u‖ - ‖P.F x + P.c‖ / Real.sqrt εH) ^ 2 := sq_nonneg _
      have hsq : Real.sqrt εH ^ 2 = εH := Real.sq_sqrt hεH.le
      have hsp : 0 < Real.sqrt εH := Real.sqrt_pos.mpr hεH
      have hexp : (Real.sqrt εH * ‖u‖ - ‖P.F x + P.c‖ / Real.sqrt εH) ^ 2 =
          εH * ‖u‖ ^ 2 - 2 * ‖P.F x + P.c‖ * ‖u‖ + ‖P.F x + P.c‖ ^ 2 / εH := by
        field_simp [hsp.ne']
        rw [hsq]; ring
      have hhalf : ‖P.F x + P.c‖ ^ 2 / (2 * εH) = (‖P.F x + P.c‖ ^ 2 / εH) / 2 := by ring
      linarith
    linarith [hH u]
  have hbdd : BddBelow (mpqpObj P x '' mpqpFeas P x) :=
    ⟨-(‖P.F x + P.c‖ ^ 2 / (2 * εH)), by rintro _ ⟨u, _, rfl⟩; exact hobj_lb u⟩
  set mstar := sInf (mpqpObj P x '' mpqpFeas P x)
  have hseq_ex : ∀ n : ℕ, ∃ u ∈ mpqpFeas P x, mpqpObj P x u < mstar + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : mstar < mstar + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := exists_lt_of_csInf_lt (hx.image _) hlt
    exact ⟨u, hu, hult⟩
  choose seq hseq_mem hseq_lt using hseq_ex
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (εH * ε ^ 2))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have hmid : (1 / 2 : ℝ) • seq i + (1 / 2 : ℝ) • seq j ∈ mpqpFeas P x :=
      (mpqpFeas_isClosed_convex P x).2 (hseq_mem i) (hseq_mem j)
        (by norm_num) (by norm_num) (by norm_num)
    have hpara := inner_selfAdjoint_midpoint P.hH_sa (seq i) (seq j)
    have hobj_mid : mpqpObj P x ((1 / 2 : ℝ) • seq i + (1 / 2 : ℝ) • seq j) =
        (1 / 2 : ℝ) * mpqpObj P x (seq i) + (1 / 2 : ℝ) * mpqpObj P x (seq j) -
          (1 / 8 : ℝ) * ⟪seq i - seq j, P.H (seq i - seq j)⟫_ℝ := by
      unfold mpqpObj
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [hpara]
    have hmin_mid : mstar ≤ mpqpObj P x ((1 / 2 : ℝ) • seq i + (1 / 2 : ℝ) • seq j) :=
      csInf_le hbdd ⟨_, hmid, rfl⟩
    have hpos_prod : 0 < εH * ε ^ 2 := mul_pos hεH (sq_pos_of_pos hε)
    have hN_mul : 8 < (N : ℝ) * (εH * ε ^ 2) := (div_lt_iff₀ hpos_prod).mp hN
    have hi_lt : 1 / ((i : ℝ) + 1) < εH * ε ^ 2 / 8 := by
      have hNi : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
      have hden : 0 < (i : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
      have h1 : (N : ℝ) * (εH * ε ^ 2) ≤ ((i : ℝ) + 1) * (εH * ε ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos_prod.le
      linarith
    have hj_lt : 1 / ((j : ℝ) + 1) < εH * ε ^ 2 / 8 := by
      have hNj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      have hden : 0 < (j : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
      have h1 : (N : ℝ) * (εH * ε ^ 2) ≤ ((j : ℝ) + 1) * (εH * ε ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos_prod.le
      linarith
    have hsq_lt : ‖seq i - seq j‖ ^ 2 < ε ^ 2 := by
      nlinarith [hH (seq i - seq j), hseq_lt i, hseq_lt j]
    nlinarith [norm_nonneg (seq i - seq j), hε]
  obtain ⟨uStar, huLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_mem : uStar ∈ mpqpFeas P x :=
    (mpqpFeas_isClosed_convex P x).1.mem_of_tendsto huLim (Eventually.of_forall hseq_mem)
  have hobj_cont : Continuous (mpqpObj P x) :=
    (continuous_const.mul (continuous_id.inner (P.H.continuous.comp continuous_id))).add
      (continuous_const.inner continuous_id)
  have hu_obj_le : mpqpObj P x uStar ≤ mstar := by
    have h0 : Tendsto (fun n : ℕ ↦ mstar + 1 / ((n : ℝ) + 1)) atTop (𝓝 mstar) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto_of_tendsto ((hobj_cont.tendsto uStar).comp huLim) h0
      (Eventually.of_forall fun n ↦ (hseq_lt n).le)
  have hsol : IsMPQPSol P x uStar := ⟨hu_mem, fun v hv ↦
    hu_obj_le.trans (csInf_le hbdd ⟨v, hv, rfl⟩)⟩
  exact ⟨uStar, hsol, fun v hv ↦ mpqp_solution_unique P hv hsol⟩

/-- **Convexity of the augmented mpQP value function (`[boyd2004]`).**
If `Y : E →L[ℝ] E` makes the augmented objective
`J_Y(x, u) = (1/2) ⟪u, H u⟫ + ⟪F x + c, u⟫ + (1/2) ⟪x, Y x⟫` jointly convex on `E × U`
(as holds automatically for linear-quadratic MPC with `Q ⪰ 0, R ≻ 0`), then
`V_Y*(x) = V*(x) + (1/2) ⟪x, Y x⟫` is convex on `mpqpDomain P`.
Adapted; differs from [boyd2004] in formalization scope. -/
@[main_result, cite boyd2004 "Section 3.2.5, Partial minimization preserves convexity"
  (relation := adapted)]
theorem mpqp_augmented_value_convex {m : ℕ} (P : MPQP E U m) (Y : E →L[ℝ] E)
    (hjoint : ∀ (x₁ x₂ : E) (u₁ u₂ : U) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      mpqpObj P (a • x₁ + b • x₂) (a • u₁ + b • u₂) +
        (1 / 2 : ℝ) * ⟪a • x₁ + b • x₂, Y (a • x₁ + b • x₂)⟫_ℝ ≤
      a * (mpqpObj P x₁ u₁ + (1 / 2 : ℝ) * ⟪x₁, Y x₁⟫_ℝ) +
        b * (mpqpObj P x₂ u₂ + (1 / 2 : ℝ) * ⟪x₂, Y x₂⟫_ℝ)) :
    ConvexOn ℝ (mpqpDomain P) (fun x ↦ mpqpValue P x + (1 / 2 : ℝ) * ⟪x, Y x⟫_ℝ) := by
  refine ⟨mpqpDomain_convex P, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨u₁, hu₁, _⟩ := mpqp_existsUnique_solution P hx₁
  obtain ⟨u₂, hu₂, _⟩ := mpqp_existsUnique_solution P hx₂
  have hx_mid : a • x₁ + b • x₂ ∈ mpqpDomain P := mpqpDomain_convex P hx₁ hx₂ ha hb hab
  obtain ⟨u_mid, hu_mid, _⟩ := mpqp_existsUnique_solution P hx_mid
  have hval_eq (x : E) (u : U) (hu : IsMPQPSol P x u) : mpqpValue P x = mpqpObj P x u :=
    le_antisymm (csInf_le ⟨mpqpObj P x u, by rintro _ ⟨v, hv, rfl⟩; exact hu.2 v hv⟩
      ⟨u, hu.1, rfl⟩) (le_csInf ⟨mpqpObj P x u, u, hu.1, rfl⟩
        (by rintro _ ⟨v, hv, rfl⟩; exact hu.2 v hv))
  have hfeas_comb : a • u₁ + b • u₂ ∈ mpqpFeas P (a • x₁ + b • x₂) := fun i ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hu₁.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hu₂.1 i) hb
    have hsum : a * P.w i + b * P.w i = P.w i := by rw [← add_mul, hab, one_mul]
    linarith
  have hle_mid : mpqpObj P (a • x₁ + b • x₂) u_mid ≤
      mpqpObj P (a • x₁ + b • x₂) (a • u₁ + b • u₂) := hu_mid.2 _ hfeas_comb
  dsimp only
  simp only [smul_eq_mul]
  rw [hval_eq _ _ hu_mid, hval_eq _ _ hu₁, hval_eq _ _ hu₂]
  linarith [hjoint x₁ x₂ u₁ u₂ a b ha hb hab]

/-- **Every critical region `CR_A` is a closed convex polyhedron.**
Adapted from [nocedal2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite nocedal2006 "Chapter 16, Polyhedral critical regions of mpQP"
  (relation := adapted)]
theorem mpqp_criticalRegion_closed_convex {m : ℕ} (P : MPQP E U m) (A : Finset (Fin m))
    (K : E →L[ℝ] U) (k : U) (M : Fin m → E →L[ℝ] ℝ) (d : Fin m → ℝ) :
    IsClosed (criticalRegion P A K k M d) ∧ Convex ℝ (criticalRegion P A K k M d) := by
  refine ⟨?_, ?_⟩
  · have h1 : IsClosed {x : E | ∀ i : Fin m, ⟪P.g i, K x + k⟫_ℝ ≤ P.w i + ⟪P.e i, x⟫_ℝ} := by
      have heq : {x : E | ∀ i : Fin m, ⟪P.g i, K x + k⟫_ℝ ≤ P.w i + ⟪P.e i, x⟫_ℝ} =
          ⋂ i : Fin m, {x : E | ⟪P.g i, K x + k⟫_ℝ ≤ P.w i + ⟪P.e i, x⟫_ℝ} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le
        (continuous_const.inner (K.continuous.add continuous_const))
        (continuous_const.add (continuous_const.inner continuous_id))
    have h2 : IsClosed {x : E | ∀ i ∈ A, 0 ≤ M i x + d i} := by
      have heq : {x : E | ∀ i ∈ A, 0 ≤ M i x + d i} =
          ⋂ i ∈ A, {x : E | 0 ≤ M i x + d i} := by
        ext x; simp
      rw [heq]
      exact isClosed_biInter fun i _ ↦ isClosed_le continuous_const
        ((M i).continuous.add continuous_const)
    exact h1.inter h2
  · intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · have hlin : K (a • x + b • y) + k = a • (K x + k) + b • (K y + k) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        have hk : a • k + b • k = k := by rw [← add_smul, hab, one_smul]
        calc a • K x + b • K y + k
            = a • K x + b • K y + (a • k + b • k) := by rw [hk]
          _ = a • K x + a • k + (b • K y + b • k) := by abel
      rw [hlin, inner_add_right (P.g i) (a • _) (b • _),
        real_inner_smul_right, real_inner_smul_right,
        inner_add_right (P.e i), real_inner_smul_right, real_inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left (hx.1 i) ha
      have h2 := mul_le_mul_of_nonneg_left (hy.1 i) hb
      have hsum : a * P.w i + b * P.w i = P.w i := by rw [← add_mul, hab, one_mul]
      linarith
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hx.2 i hi) ha
      have h2 := mul_le_mul_of_nonneg_left (hy.2 i hi) hb
      have hsum : a * d i + b * d i = d i := by rw [← add_mul, hab, one_mul]
      linarith

/-- **Explicit affine optimality on every critical region `CR_A`.**
For every `x ∈ CR_A`, the affine feedback law `u_A(x) = K x + k` (with dual multiplier
`λ_i = M_i x + d_i` on `A` and `0` outside `A`) satisfies the exact KKT conditions and is
therefore the unique global minimizer of the mpQP at `x`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Explicit affine MPC optimality on critical regions"
  (relation := adapted)]
theorem mpqp_affine_feedback_optimal_on_criticalRegion {m : ℕ} (P : MPQP E U m)
    {A : Finset (Fin m)} {K : E →L[ℝ] U} {k : U} {M : Fin m → E →L[ℝ] ℝ} {d : Fin m → ℝ}
    (hlaw : IsActiveSetLaw P A K k M d) {x : E} (hx : x ∈ criticalRegion P A K k M d) :
    IsMPQPSol P x (K x + k) ∧
    mpqpValue P x = mpqpObj P x (K x + k) ∧
    (∀ v : U, IsMPQPSol P x v → v = K x + k) := by
  classical
  let lam : Fin m → ℝ := fun i ↦ if i ∈ A then M i x + d i else 0
  have hkkt : IsMPQPKKT P x (K x + k) lam := by
    refine ⟨hx.1, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · dsimp only [lam]; split_ifs with hi
      · exact hx.2 i hi
      · exact le_rfl
    · have hsum : ∑ i : Fin m, lam i • P.g i = ∑ i ∈ A, (M i x + d i) • P.g i := by
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [lam, hi]
        · intro i _ hi; simp [lam, hi]
      rw [hsum]
      exact hlaw.stat x
    · dsimp only [lam]; split_ifs with hi
      · rw [hlaw.active_eq i hi x, sub_self, mul_zero]
      · exact zero_mul _
  obtain ⟨hsol, _, huniq⟩ := mpqp_kkt_sufficient_and_unique P hkkt
  have hval : mpqpValue P x = mpqpObj P x (K x + k) :=
    le_antisymm
      (csInf_le ⟨mpqpObj P x (K x + k), by rintro _ ⟨v, hv, rfl⟩; exact hsol.2 v hv⟩
        ⟨_, hsol.1, rfl⟩)
      (le_csInf ⟨mpqpObj P x (K x + k), _, hsol.1, rfl⟩
        (by rintro _ ⟨v, hv, rfl⟩; exact hsol.2 v hv))
  exact ⟨hsol, hval, huniq⟩

/-- **Uniqueness on overlaps of critical regions:** if `x ∈ CR_i ∩ CR_j`, then
`K_i x + k_i = K_j x + k_j`, so the piecewise-affine law is independent of tie-breaking. -/
@[folklore]
theorem mpqp_piecewise_affine_unique_on_overlap {m : ℕ} (P : MPQP E U m)
    {A₁ A₂ : Finset (Fin m)}
    {K₁ K₂ : E →L[ℝ] U} {k₁ k₂ : U}
    {M₁ M₂ : Fin m → E →L[ℝ] ℝ} {d₁ d₂ : Fin m → ℝ}
    (hl₁ : IsActiveSetLaw P A₁ K₁ k₁ M₁ d₁)
    (hl₂ : IsActiveSetLaw P A₂ K₂ k₂ M₂ d₂)
    {x : E} (hx₁ : x ∈ criticalRegion P A₁ K₁ k₁ M₁ d₁)
    (hx₂ : x ∈ criticalRegion P A₂ K₂ k₂ M₂ d₂) :
    K₁ x + k₁ = K₂ x + k₂ := by
  have h1 := (mpqp_affine_feedback_optimal_on_criticalRegion P hl₁ hx₁).1
  have h2 := (mpqp_affine_feedback_optimal_on_criticalRegion P hl₂ hx₂).1
  exact mpqp_solution_unique P h1 h2

/-- **Global continuity of the explicit piecewise-affine MPC control law** across any finite
cover of closed critical regions.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Continuity of explicit piecewise-affine MPC feedback"
  (relation := adapted)]
theorem mpqp_piecewise_affine_continuousOn {m : ℕ} {J : Type*} [Finite J]
    (P : MPQP E U m) (A : J → Finset (Fin m))
    (K : J → E →L[ℝ] U) (k : J → U) (M : J → Fin m → E →L[ℝ] ℝ) (d : J → Fin m → ℝ)
    (uStar : E → U)
    (hagree : ∀ j x, x ∈ criticalRegion P (A j) (K j) (k j) (M j) (d j) →
      uStar x = K j x + k j) :
    ContinuousOn uStar (⋃ j : J, criticalRegion P (A j) (K j) (k j) (M j) (d j)) := by
  classical
  let := Fintype.ofFinite J
  have haux : ∀ S : Finset J,
      ContinuousOn uStar (⋃ j ∈ S, criticalRegion P (A j) (K j) (k j) (M j) (d j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [continuousOn_empty]
    | @insert j T _ ih =>
      have hcl_j : IsClosed (criticalRegion P (A j) (K j) (k j) (M j) (d j)) :=
        (mpqp_criticalRegion_closed_convex P (A j) (K j) (k j) (M j) (d j)).1
      have hcl_T : IsClosed (⋃ i ∈ T, criticalRegion P (A i) (K i) (k i) (M i) (d i)) :=
        isClosed_biUnion_finset fun i _ ↦
          (mpqp_criticalRegion_closed_convex P (A i) (K i) (k i) (M i) (d i)).1
      have hcont_j : ContinuousOn uStar (criticalRegion P (A j) (K j) (k j) (M j) (d j)) :=
        ((K j).continuous.add continuous_const).continuousOn.congr (hagree j)
      have heq : (⋃ i ∈ insert j T, criticalRegion P (A i) (K i) (k i) (M i) (d i)) =
          criticalRegion P (A j) (K j) (k j) (M j) (d j) ∪
            (⋃ i ∈ T, criticalRegion P (A i) (K i) (k i) (M i) (d i)) := by
        ext x; simp
      rw [heq]
      exact hcont_j.union_of_isClosed ih hcl_j hcl_T
  simpa using haux Finset.univ

/-- **Global `L`-Lipschitz continuity of the explicit piecewise-affine MPC feedback** over any
convex domain `D` covered by finitely many closed critical regions with `‖K_j‖ ≤ L`.
Proved by elementary finite-interval partitioning of the segment `[x, y] ⊆ D`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Global Lipschitz continuity of piecewise-affine explicit MPC"
  (relation := adapted)]
theorem mpqp_piecewise_affine_lipschitzOn {m : ℕ} {J : Type*} [Finite J]
    (P : MPQP E U m) (A : J → Finset (Fin m))
    (K : J → E →L[ℝ] U) (k : J → U) (M : J → Fin m → E →L[ℝ] ℝ) (d : J → Fin m → ℝ)
    {D : Set E} (hD_conv : Convex ℝ D)
    (hcover : D ⊆ ⋃ j : J, criticalRegion P (A j) (K j) (k j) (M j) (d j))
    {L : ℝ} (hK_le : ∀ j, ‖K j‖ ≤ L)
    (uStar : E → U)
    (hagree : ∀ j x, x ∈ criticalRegion P (A j) (K j) (k j) (M j) (d j) →
      uStar x = K j x + k j) :
    ∀ x ∈ D, ∀ y ∈ D, ‖uStar y - uStar x‖ ≤ L * ‖y - x‖ := by
  classical
  let := Fintype.ofFinite J
  have hseg_lip (S : Finset J) : ∀ {a b : ℝ}, a ≤ b →
      ∀ (γ : ℝ → E), (∀ t ∈ Icc a b, γ t = (1 - t) • (γ 0) + t • (γ 1)) →
      ∀ (x y : E), (∀ t, γ t = (1 - t) • x + t • y) →
      (Icc a b ⊆ ⋃ j ∈ S, γ ⁻¹' criticalRegion P (A j) (K j) (k j) (M j) (d j)) →
      ‖uStar (γ b) - uStar (γ a)‖ ≤ L * (b - a) * ‖y - x‖ := by
    induction S using Finset.induction_on with
    | empty =>
      intro a b hab _ _ _ _ _ hsub
      have ha := hsub ⟨le_rfl, hab⟩
      simp at ha
    | @insert j T hj ih =>
      intro a b hab γ hγ_eq x y hγ hsub
      set Cj : Set ℝ := Icc a b ∩ γ ⁻¹' criticalRegion P (A j) (K j) (k j) (M j) (d j)
      have hγ_cont : Continuous γ := by
        have : γ = fun t ↦ (1 - t) • x + t • y := funext hγ
        rw [this]
        exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hCj_closed : IsClosed Cj :=
        isClosed_Icc.inter
          ((mpqp_criticalRegion_closed_convex P (A j) (K j) (k j) (M j) (d j)).1.preimage hγ_cont)
      by_cases hne : Cj.Nonempty
      · have hCj_comp : IsCompact Cj :=
          (isCompact_Icc.of_isClosed_subset hCj_closed inter_subset_left)
        set t₁ := sInf Cj
        set t₂ := sSup Cj
        have ht₁_mem : t₁ ∈ Cj := hCj_closed.csInf_mem hne hCj_comp.bddBelow
        have ht₂_mem : t₂ ∈ Cj := hCj_closed.csSup_mem hne hCj_comp.bddAbove
        have ht_ord : a ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ b :=
          ⟨ht₁_mem.1.1, csInf_le hCj_comp.bddBelow ht₂_mem, ht₂_mem.1.2⟩
        have hmid_lip : ‖uStar (γ t₂) - uStar (γ t₁)‖ ≤ L * (t₂ - t₁) * ‖y - x‖ := by
          rw [hagree j _ ht₂_mem.2, hagree j _ ht₁_mem.2]
          have : (K j (γ t₂) + k j) - (K j (γ t₁) + k j) = K j (γ t₂ - γ t₁) := by
            rw [map_sub]; abel
          rw [this, show γ t₂ - γ t₁ = (t₂ - t₁) • (y - x) by rw [hγ, hγ]; module,
            map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_ord.2.1)]
          calc (t₂ - t₁) * ‖K j (y - x)‖
              ≤ (t₂ - t₁) * (‖K j‖ * ‖y - x‖) :=
                mul_le_mul_of_nonneg_left ((K j).le_opNorm _) (sub_nonneg.mpr ht_ord.2.1)
            _ ≤ (t₂ - t₁) * (L * ‖y - x‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hK_le j) (norm_nonneg _))
                  (sub_nonneg.mpr ht_ord.2.1)
            _ = L * (t₂ - t₁) * ‖y - x‖ := by ring
        have hleft_lip : ‖uStar (γ t₁) - uStar (γ a)‖ ≤ L * (t₁ - a) * ‖y - x‖ := by
          by_cases ha_eq : a = t₁
          · rw [ha_eq, sub_self, norm_zero, sub_self, mul_zero, zero_mul]
          · have hlt : a < t₁ := lt_of_le_of_ne ht_ord.1 ha_eq
            have hT_sub : Icc a t₁ ⊆
                ⋃ i ∈ T, γ ⁻¹' criticalRegion P (A i) (K i) (k i) (M i) (d i) := by
              intro s hs
              by_cases hs_eq : s = t₁
              · have hcl : IsClosed
                    (⋃ i ∈ T, γ ⁻¹' criticalRegion P (A i) (K i) (k i) (M i) (d i)) :=
                  isClosed_biUnion_finset fun i _ ↦
                    (mpqp_criticalRegion_closed_convex P (A i) (K i) (k i) (M i) (d i)).1.preimage
                      hγ_cont
                rw [hs_eq]
                have hseq : Tendsto (fun n : ℕ ↦ t₁ - (t₁ - a) / ((n : ℝ) + 2)) atTop (𝓝 t₁) := by
                  have h0 : Tendsto (fun n : ℕ ↦ (t₁ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
                    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply, one_mul,
                      Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
                      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                        (tendsto_add_atTop_nat 1)).const_mul (t₁ - a)
                  simpa only [sub_zero] using tendsto_const_nhds.sub h0
                refine hcl.mem_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
                have hdiv_pos : 0 < (t₁ - a) / ((n : ℝ) + 2) := by positivity
                have hdiv_le : (t₁ - a) / ((n : ℝ) + 2) ≤ t₁ - a :=
                  div_le_self (sub_nonneg.mpr hlt.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
                have hm_in : t₁ - (t₁ - a) / ((n : ℝ) + 2) ∈ Icc a b :=
                  ⟨by linarith, by linarith [ht_ord.2.1, ht_ord.2.2]⟩
                have hm_not : t₁ - (t₁ - a) / ((n : ℝ) + 2) ∉ Cj := fun hm ↦ by
                  linarith [csInf_le hCj_comp.bddBelow hm]
                have hu := hsub hm_in
                simp only [Finset.mem_insert, mem_iUnion] at hu ⊢
                rcases hu with ⟨i, rfl | hiT, hmi⟩
                · exact absurd ⟨hm_in, hmi⟩ hm_not
                · exact ⟨i, hiT, hmi⟩
              · have hslt : s < t₁ := lt_of_le_of_ne hs.2 hs_eq
                have hm_in : s ∈ Icc a b := ⟨hs.1, hslt.le.trans (ht_ord.2.1.trans ht_ord.2.2)⟩
                have hm_not : s ∉ Cj := fun hm ↦ by linarith [csInf_le hCj_comp.bddBelow hm]
                have hu := hsub hm_in
                simp only [Finset.mem_insert, mem_iUnion] at hu ⊢
                rcases hu with ⟨i, rfl | hiT, hmi⟩
                · exact absurd ⟨hm_in, hmi⟩ hm_not
                · exact ⟨i, hiT, hmi⟩
            exact ih ht_ord.1 γ
              (fun s hs ↦ hγ_eq s ⟨hs.1, hs.2.trans (ht_ord.2.1.trans ht_ord.2.2)⟩) x y hγ hT_sub
        have hright_lip : ‖uStar (γ b) - uStar (γ t₂)‖ ≤ L * (b - t₂) * ‖y - x‖ := by
          by_cases hb_eq : t₂ = b
          · rw [hb_eq, sub_self, norm_zero, sub_self, mul_zero, zero_mul]
          · have hlt : t₂ < b := lt_of_le_of_ne ht_ord.2.2 hb_eq
            have hT_sub : Icc t₂ b ⊆
                ⋃ i ∈ T, γ ⁻¹' criticalRegion P (A i) (K i) (k i) (M i) (d i) := by
              intro s hs
              by_cases hs_eq : s = t₂
              · have hcl : IsClosed
                    (⋃ i ∈ T, γ ⁻¹' criticalRegion P (A i) (K i) (k i) (M i) (d i)) :=
                  isClosed_biUnion_finset fun i _ ↦
                    (mpqp_criticalRegion_closed_convex P (A i) (K i) (k i) (M i) (d i)).1.preimage
                      hγ_cont
                rw [hs_eq]
                have hseq : Tendsto (fun n : ℕ ↦ t₂ + (b - t₂) / ((n : ℝ) + 2)) atTop (𝓝 t₂) := by
                  have h0 : Tendsto (fun n : ℕ ↦ (b - t₂) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
                    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply, one_mul,
                      Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
                      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                        (tendsto_add_atTop_nat 1)).const_mul (b - t₂)
                  simpa only [add_zero] using tendsto_const_nhds.add h0
                refine hcl.mem_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
                have hdiv_pos : 0 < (b - t₂) / ((n : ℝ) + 2) := by positivity
                have hdiv_le : (b - t₂) / ((n : ℝ) + 2) ≤ b - t₂ :=
                  div_le_self (sub_nonneg.mpr hlt.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
                have hm_in : t₂ + (b - t₂) / ((n : ℝ) + 2) ∈ Icc a b :=
                  ⟨by linarith [ht_ord.1, ht_ord.2.1], by linarith⟩
                have hm_not : t₂ + (b - t₂) / ((n : ℝ) + 2) ∉ Cj := fun hm ↦ by
                  linarith [le_csSup hCj_comp.bddAbove hm]
                have hu := hsub hm_in
                simp only [Finset.mem_insert, mem_iUnion] at hu ⊢
                rcases hu with ⟨i, rfl | hiT, hmi⟩
                · exact absurd ⟨hm_in, hmi⟩ hm_not
                · exact ⟨i, hiT, hmi⟩
              · have hslt : t₂ < s := lt_of_le_of_ne hs.1 (Ne.symm hs_eq)
                have hm_in : s ∈ Icc a b := ⟨(ht_ord.1.trans ht_ord.2.1).trans hslt.le, hs.2⟩
                have hm_not : s ∉ Cj := fun hm ↦ by linarith [le_csSup hCj_comp.bddAbove hm]
                have hu := hsub hm_in
                simp only [Finset.mem_insert, mem_iUnion] at hu ⊢
                rcases hu with ⟨i, rfl | hiT, hmi⟩
                · exact absurd ⟨hm_in, hmi⟩ hm_not
                · exact ⟨i, hiT, hmi⟩
            exact ih ht_ord.2.2 γ
              (fun s hs ↦ hγ_eq s ⟨(ht_ord.1.trans ht_ord.2.1).trans hs.1, hs.2⟩) x y hγ hT_sub
        have htri : ‖uStar (γ b) - uStar (γ a)‖ ≤
            ‖uStar (γ b) - uStar (γ t₂)‖ + ‖uStar (γ t₂) - uStar (γ t₁)‖ +
              ‖uStar (γ t₁) - uStar (γ a)‖ := by
          have : uStar (γ b) - uStar (γ a) =
              (uStar (γ b) - uStar (γ t₂)) + (uStar (γ t₂) - uStar (γ t₁)) +
                (uStar (γ t₁) - uStar (γ a)) := by abel
          rw [this]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      · have hT_sub : Icc a b ⊆
            ⋃ i ∈ T, γ ⁻¹' criticalRegion P (A i) (K i) (k i) (M i) (d i) := by
          intro s hs
          have hu := hsub hs
          simp only [Finset.mem_insert, mem_iUnion] at hu ⊢
          rcases hu with ⟨i, rfl | hiT, hsi⟩
          · exact absurd ⟨s, hs, hsi⟩ hne
          · exact ⟨i, hiT, hsi⟩
        exact ih hab γ hγ_eq x y hγ hT_sub
  intro x hx y hy
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  have hsub : Icc (0 : ℝ) 1 ⊆
      ⋃ j ∈ (Finset.univ : Finset J), γ ⁻¹' criticalRegion P (A j) (K j) (k j) (M j) (d j) := by
    intro t ht
    have hmem : γ t ∈ D := hD_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hmem)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩
  have h := hseg_lip Finset.univ zero_le_one γ (fun _ _ ↦ by simp [hγ0, hγ1, γ]) x y (fun _ ↦ rfl)
    hsub
  simpa only [hγ0, hγ1, sub_zero, mul_one] using h

/-- **Direct Lipschitz sensitivity for fixed-constraint mpQPs (`e = 0`).**
`‖u*(x) - u*(y)‖ ≤ (‖F‖ / ε_H) * ‖x - y‖` on any complete real Hilbert space (3-line proof).
Adapted from [nocedal2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite nocedal2006 "Chapter 16, Cost-perturbation Lipschitz sensitivity of QP"
  (relation := adapted)]
theorem mpqp_solution_lipschitz_in_cost {m : ℕ} (P : MPQP E U m) (he : ∀ i, P.e i = 0)
    {x y : E} {u v : U} (hu : IsMPQPSol P x u) (hv : IsMPQPSol P y v) :
    let εH := (Classical.choose P.hH_pd)
    ‖u - v‖ ≤ (‖P.F‖ / εH) * ‖x - y‖ := by
  intro εH
  have hεH : 0 < εH := (Classical.choose_spec P.hH_pd).1
  have hH : ∀ d : U, εH * ‖d‖ ^ 2 ≤ ⟪d, P.H d⟫_ℝ := (Classical.choose_spec P.hH_pd).2
  have hfeas_eq : mpqpFeas P x = mpqpFeas P y := by
    ext w; simp [mpqpFeas, he]
  have hvi (p : E) (z z' : U) (hz : IsMPQPSol P p z) (hz' : z' ∈ mpqpFeas P p) :
      0 ≤ ⟪P.H z + P.F p + P.c, z' - z⟫_ℝ := by
    by_contra hneg
    push Not at hneg
    have hnorm_pos : 0 < ‖z' - z‖ := by
      by_contra h0
      have hz0 : z' - z = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
      rw [hz0, inner_zero_right] at hneg
      exact lt_irrefl 0 hneg
    set M := ‖P.H‖ + 1
    have hM : 0 < M := by positivity
    set t : ℝ := min 1 (-⟪P.H z + P.F p + P.c, z' - z⟫_ℝ / (M * ‖z' - z‖ ^ 2))
    have hden : 0 < M * ‖z' - z‖ ^ 2 := mul_pos hM (sq_pos_of_pos hnorm_pos)
    have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) hden)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_mem : z + t • (z' - z) ∈ mpqpFeas P p := by
      have heq : z + t • (z' - z) = (1 - t) • z + t • z' := by module
      rw [heq]
      exact (mpqpFeas_isClosed_convex P p).2 hz.1 hz' (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hdiff := mpqpObj_taylor P p z (z + t • (z' - z))
    have hsub : z + t • (z' - z) - z = t • (z' - z) := by abel
    rw [hsub, real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right] at hdiff
    have hquad_le : ⟪z' - z, P.H (z' - z)⟫_ℝ ≤ M * ‖z' - z‖ ^ 2 := by
      calc ⟪z' - z, P.H (z' - z)⟫_ℝ ≤ ‖z' - z‖ * ‖P.H (z' - z)‖ := real_inner_le_norm _ _
        _ ≤ ‖z' - z‖ * (‖P.H‖ * ‖z' - z‖) :=
            mul_le_mul_of_nonneg_left (P.H.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖z' - z‖ * (M * ‖z' - z‖) := by
            have : ‖P.H‖ ≤ M := by linarith
            nlinarith [norm_nonneg (z' - z)]
        _ = M * ‖z' - z‖ ^ 2 := by ring
    have ht_small : t * (M * ‖z' - z‖ ^ 2) ≤ -⟪P.H z + P.F p + P.c, z' - z⟫_ℝ :=
      (le_div_iff₀ hden).mp (min_le_right 1 _)
    have hterm : t * (t * ⟪z' - z, P.H (z' - z)⟫_ℝ) ≤ t * (-⟪P.H z + P.F p + P.c, z' - z⟫_ℝ) := by
      have h1 : t * ⟪z' - z, P.H (z' - z)⟫_ℝ ≤ t * (M * ‖z' - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hquad_le ht_pos.le
      exact mul_le_mul_of_nonneg_left (h1.trans ht_small) ht_pos.le
    have hlt_obj : mpqpObj P p (z + t • (z' - z)) < mpqpObj P p z := by
      nlinarith [ht_pos, hneg, hterm]
    linarith [hz.2 _ ht_mem]
  have h1 := hvi x u v hu (hfeas_eq ▸ hv.1)
  have h2 := hvi y v u hv (hfeas_eq.symm ▸ hu.1)
  have hsum : ⟪u - v, P.H (u - v)⟫_ℝ ≤ ⟪P.F (y - x), u - v⟫_ℝ := by
    have h1' : 0 ≤ ⟪P.H u + P.F x + P.c, -(u - v)⟫_ℝ := by simpa [neg_sub] using h1
    rw [inner_neg_right, inner_add_left, inner_add_left] at h1'
    rw [inner_add_left, inner_add_left] at h2
    rw [map_sub, map_sub, inner_sub_right (u - v) (P.H u) (P.H v),
      inner_sub_left (P.F y) (P.F x) (u - v),
      real_inner_comm (P.H u) (u - v), real_inner_comm (P.H v) (u - v)]
    linarith
  have hcs : ⟪P.F (y - x), u - v⟫_ℝ ≤ ‖P.F‖ * ‖x - y‖ * ‖u - v‖ := by
    calc ⟪P.F (y - x), u - v⟫_ℝ ≤ ‖P.F (y - x)‖ * ‖u - v‖ := real_inner_le_norm _ _
      _ ≤ (‖P.F‖ * ‖y - x‖) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (P.F.le_opNorm _) (norm_nonneg _)
      _ = ‖P.F‖ * ‖x - y‖ * ‖u - v‖ := by rw [norm_sub_rev]
  by_cases h0 : ‖u - v‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [div_mul_eq_mul_div, le_div_iff₀ hεH]
    nlinarith [hH (u - v), hsum, hcs]

end MPQPMain

end OptimizationDynamics.OptimalControl
