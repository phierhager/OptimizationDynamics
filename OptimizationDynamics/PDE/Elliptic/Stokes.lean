/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.MixedVariational
public import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-!
# Stationary Stokes and Navier–Stokes Weak Theory

This module formalizes the Hilbert-space weak formulation of the stationary incompressible Stokes
and Navier–Stokes equations, reusing `brezzi_saddle_point_of_coercive` and
`brezzi_galerkin_error_le` from `OptimizationDynamics.PDE.Elliptic.MixedVariational` and
`brouwer_fixedPoint` from `OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional`:

- **Stokes saddle-point well-posedness**: `viscousForm`, `stokes_saddle_point_wellposed`,
  `stokes_galerkin_error_le`, and divergence-free restriction.
- **Skew-symmetric trilinear convection**: `NavierStokesConvection` with `b3 u v w = -b3 u w v`
  (hence `b3 u v v = 0`).
- **Energy estimate & small-data uniqueness**: `navierStokes_energy_bound` (`ν ‖u‖ ≤ ‖f‖`) and
  `navierStokes_unique_small_data` (`‖b3‖ * ‖f‖ < ν ^ 2`).
- **Infinite-dimensional small-data existence & uniqueness** via Banach contraction:
  `navierStokes_banach_exists_small_data` (`2 * ‖b3‖ * ‖f‖ < ν ^ 2`).
- **Large-data finite-dimensional Galerkin existence** (Temam Ch. II, Theorem 1.2) via
  `brouwer_fixedPoint`: `navierStokes_galerkin_exists`.

Standard background references include [boffi2013], [brezis2011], and [evans2010], together with
Temam's *Navier–Stokes Equations* and Girault–Raviart.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Elliptic

section Stokes

variable {V Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Viscous bilinear form `a_ν(u, v) = ν ⟪u, v⟫_V` on a real Hilbert velocity space `V`. -/
def viscousForm (ν : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ν • innerSL ℝ

omit [CompleteSpace V] in
lemma viscousForm_apply (ν : ℝ) (u v : V) :
    viscousForm ν u v = ν * ⟪u, v⟫_ℝ := by
  rw [viscousForm, smul_apply, smul_apply, smul_eq_mul]
  rfl

omit [CompleteSpace V] in
lemma viscousForm_coercive {ν : ℝ} (u : V) :
    ν * ‖u‖ * ‖u‖ ≤ viscousForm ν u u := by
  rw [viscousForm_apply, real_inner_self_eq_norm_sq]; nlinarith

omit [CompleteSpace V] in
lemma viscousForm_norm_le {ν : ℝ} (hν : 0 ≤ ν) :
    ‖(viscousForm ν : V →L[ℝ] V →L[ℝ] ℝ)‖ ≤ ν := by
  refine ContinuousLinearMap.opNorm_le_bound _ hν fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hν (norm_nonneg u)) fun v ↦ ?_
  rw [viscousForm_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hν]
  calc ν * |⟪u, v⟫_ℝ| ≤ ν * (‖u‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm u v
    _ = ν * ‖u‖ * ‖v‖ := by ring

/-- **Stationary Stokes saddle-point well-posedness**: for viscosity `ν > 0` and an inf-sup-stable
divergence form `b : V →L[ℝ] Q →L[ℝ] ℝ` with constant `β > 0`, the weak Stokes system admits a
unique solution `(u, p) ∈ V × Q` satisfying explicit velocity and pressure stability bounds.
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Theorem 1.1, Stokes saddle-point well-posedness"
  (relation := adapted)]
theorem stokes_saddle_point_wellposed {ν β : ℝ} (hν : 0 < ν)
    (b : V →L[ℝ] Q →L[ℝ] ℝ) (hb : SatisfiesInfSup b.flip β)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q,
      (∀ v : V, viscousForm ν up.1 v + b v up.2 = f v) ∧
      (∀ q : Q, b up.1 q = g q) ∧
      ‖up.1‖ ≤ (1 / ν) * ‖f‖ + (1 / β) * (1 + ‖(viscousForm ν : V →L[ℝ] V →L[ℝ] ℝ)‖ / ν) * ‖g‖ ∧
      ‖up.2‖ ≤
        (1 / β) * (1 + ‖(viscousForm ν : V →L[ℝ] V →L[ℝ] ℝ)‖ / ν) * ‖f‖ +
        (‖(viscousForm ν : V →L[ℝ] V →L[ℝ] ℝ)‖ / β ^ 2) *
          (1 + ‖(viscousForm ν : V →L[ℝ] V →L[ℝ] ℝ)‖ / ν) * ‖g‖ :=
  brezzi_saddle_point_of_coercive (viscousForm ν) b hν (fun v _ ↦ viscousForm_coercive v) hb f g

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Mixed FEM quasi-optimality for the stationary Stokes problem**:
wraps `brezzi_galerkin_error_le` for any discrete inf-sup-stable pair `(Vh, Qh)`.
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Theorem 5.2.1, Stokes mixed FEM quasi-optimality"
  (relation := adapted)]
theorem stokes_galerkin_error_le {ν βh : ℝ} (hν : 0 < ν)
    (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q} [CompleteSpace Vh] [CompleteSpace Qh]
    (hbh : SatisfiesInfSup (restrictedBilin b Vh Qh).flip βh)
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q}
    {u : V} {p : Q} {uh : Vh} {ph : Qh}
    (hu1 : ∀ v : V, viscousForm ν u v + b v p = f v)
    (hu2 : ∀ q : Q, b u q = g q)
    (huh1 : ∀ vh : Vh, viscousForm ν uh vh + b vh ph = f vh)
    (huh2 : ∀ qh : Qh, b uh qh = g qh)
    (vh : Vh) (qh : Qh) :
    ‖u - (uh : V)‖ ≤
      (1 + ‖(viscousForm ν : V →L[ℝ] V →L[ℝ] ℝ)‖ / ν) * (1 + ‖b‖ / βh) * ‖u - (vh : V)‖ +
        (‖b‖ / ν) * ‖p - (qh : Q)‖ ∧
    ‖p - (ph : Q)‖ ≤
      (1 + ‖b‖ / βh) * ‖p - (qh : Q)‖ +
        (‖(viscousForm ν : V →L[ℝ] V →L[ℝ] ℝ)‖ / βh) * ‖u - (uh : V)‖ := by
  have hah : SatisfiesInfSup (restrictedForm (restrictedBilin (viscousForm ν) Vh Vh)
      (bilinKer (restrictedBilin b Vh Qh))) ν :=
    satisfiesInfSup_of_coercive hν fun v ↦ viscousForm_coercive (v : V)
  exact brezzi_galerkin_error_le (viscousForm ν) b hah hbh hu1 hu2 huh1 huh2 vh qh

end Stokes

section NavierStokes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Continuous skew-symmetric trilinear convection form `b(u, v, w)` representing
`∫ (u · ∇) v · w dx` on a divergence-free velocity Hilbert space. -/
structure NavierStokesConvection (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Underlying continuous trilinear form. -/
  form : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ
  /-- Skew-symmetry in the last two slots (from integration by parts and `div u = 0`). -/
  skew : ∀ u v w : V, form u v w = -form u w v

omit [CompleteSpace V] in
lemma NavierStokesConvection.self_zero (B : NavierStokesConvection V) (u v : V) :
    B.form u v v = 0 := by
  linarith [B.skew u v v]

omit [CompleteSpace V] in
lemma NavierStokesConvection.norm_apply_le (B : NavierStokesConvection V) (u v w : V) :
    |B.form u v w| ≤ ‖B.form‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  have h1 : |B.form u v w| ≤ ‖B.form u v‖ * ‖w‖ := B.form u v |>.le_opNorm w
  have h2 : ‖B.form u v‖ ≤ ‖B.form u‖ * ‖v‖ := B.form u |>.le_opNorm v
  have h3 : ‖B.form u‖ ≤ ‖B.form‖ * ‖u‖ := B.form.le_opNorm u
  calc |B.form u v w| ≤ ‖B.form u v‖ * ‖w‖ := h1
    _ ≤ (‖B.form u‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg w)
    _ ≤ ((‖B.form‖ * ‖u‖) * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg v)) (norm_nonneg w)

/-- Weak solution predicate for the stationary incompressible Navier–Stokes equation on a
divergence-free velocity space `V`: `∀ v, ν ⟪u, v⟫ + B(u, u, v) = f v`. -/
def IsNavierStokesWeakSol (B : NavierStokesConvection V) (ν : ℝ)
    (f : StrongDual ℝ V) (u : V) : Prop :=
  ∀ v : V, ν * ⟪u, v⟫_ℝ + B.form u u v = f v

omit [CompleteSpace V] in
/-- **A priori energy bound** for any weak solution of stationary Navier–Stokes:
`ν ‖u‖ ≤ ‖f‖` (independent of the convection constant, by skew-symmetry `B(u, u, u) = 0`). -/
@[main_result, folklore]
theorem navierStokes_energy_bound (B : NavierStokesConvection V) {ν : ℝ} (_hν : 0 < ν)
    (f : StrongDual ℝ V) {u : V} (hu : IsNavierStokesWeakSol B ν f u) :
    ν * ‖u‖ ≤ ‖f‖ := by
  have h := hu u
  rw [B.self_zero, add_zero, real_inner_self_eq_norm_sq] at h
  have hf : f u ≤ ‖f‖ * ‖u‖ := (le_abs_self _).trans (f.le_opNorm u)
  by_cases h0 : u = 0
  · simp [h0, norm_nonneg f]
  · have hp : 0 < ‖u‖ := norm_pos_iff.mpr h0
    nlinarith

omit [CompleteSpace V] in
/-- **Small-data uniqueness** for stationary Navier–Stokes weak solutions:
if `‖B.form‖ * ‖f‖ < ν ^ 2`, then there is at most one weak solution. -/
@[main_result, folklore]
theorem navierStokes_unique_small_data (B : NavierStokesConvection V) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ V) (hsmall : ‖B.form‖ * ‖f‖ < ν ^ 2)
    {u₁ u₂ : V} (hu₁ : IsNavierStokesWeakSol B ν f u₁) (hu₂ : IsNavierStokesWeakSol B ν f u₂) :
    u₁ = u₂ := by
  set w := u₁ - u₂
  have hdiff : ν * ⟪w, w⟫_ℝ + B.form w u₂ w = 0 := by
    have h1 := hu₁ w
    have h2 := hu₂ w
    have hsub : B.form u₁ u₁ w - B.form u₂ u₂ w = B.form w u₂ w := by
      have hu1_eq : u₁ = w + u₂ := by dsimp [w]; abel
      calc B.form u₁ u₁ w - B.form u₂ u₂ w
          = B.form (w + u₂) (w + u₂) w - B.form u₂ u₂ w := by rw [hu1_eq]
        _ = (B.form w w w + B.form w u₂ w) + (B.form u₂ w w + B.form u₂ u₂ w) -
              B.form u₂ u₂ w := by
            simp only [map_add, add_apply]; ring
        _ = B.form w u₂ w := by rw [B.self_zero, B.self_zero]; ring
    have hin : ν * ⟪w, w⟫_ℝ = ν * ⟪u₁, w⟫_ℝ - ν * ⟪u₂, w⟫_ℝ := by
      dsimp only [w]; rw [inner_sub_left]; ring
    linarith
  have hE₂ : ν * ‖u₂‖ ≤ ‖f‖ := navierStokes_energy_bound B hν f hu₂
  have hb_bd : |B.form w u₂ w| ≤ ‖B.form‖ * ‖u₂‖ * ‖w‖ ^ 2 := by
    have h := B.norm_apply_le w u₂ w
    nlinarith
  have hge : (ν - ‖B.form‖ * ‖u₂‖) * ‖w‖ ^ 2 ≤ 0 := by
    rw [real_inner_self_eq_norm_sq] at hdiff
    have hlow : -(‖B.form‖ * ‖u₂‖ * ‖w‖ ^ 2) ≤ B.form w u₂ w := (abs_le.mp hb_bd).1
    nlinarith
  have hcoef : 0 < ν - ‖B.form‖ * ‖u₂‖ := by nlinarith [norm_nonneg B.form]
  have hsq0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg w]))

/-- **Infinite-dimensional small-data existence and uniqueness** for stationary Navier–Stokes via
the Banach fixed-point theorem on `closedBall 0 (‖f‖ / ν)` when `2 * ‖B.form‖ * ‖f‖ < ν ^ 2`. -/
@[main_result, folklore]
theorem navierStokes_banach_exists_small_data (B : NavierStokesConvection V) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ V) (hsmall : 2 * ‖B.form‖ * ‖f‖ < ν ^ 2) :
    ∃! u : V, IsNavierStokesWeakSol B ν f u := by
  let R : ℝ := ‖f‖ / ν
  have hR_nn : 0 ≤ R := div_nonneg (norm_nonneg f) hν.le
  let ball : Set V := closedBall (0 : V) R
  have hball_complete : IsComplete ball := isClosed_closedBall.isComplete
  have h0_mem : (0 : V) ∈ ball := by simp [ball, hR_nn]
  let oseenForm (u : V) : V →L[ℝ] V →L[ℝ] ℝ := viscousForm ν + B.form u
  have hoseen_coerc : ∀ u : V, IsCoercive (oseenForm u) := fun u ↦
    ⟨ν, hν, fun v ↦ by
      simp only [oseenForm, add_apply, B.self_zero, add_zero]
      exact viscousForm_coercive v⟩
  let T : V → V := fun u ↦ solutionOperator (oseenForm u) (hoseen_coerc u) f
  have hT_spec : ∀ u v : V, ν * ⟪T u, v⟫_ℝ + B.form u (T u) v = f v := fun u v ↦ by
    have h := solutionOperator_spec (oseenForm u) (hoseen_coerc u) f v
    simpa [oseenForm, viscousForm_apply] using h
  have hT_norm : ∀ u : V, ‖T u‖ ≤ R := fun u ↦ by
    have h := hT_spec u (T u)
    rw [B.self_zero, add_zero, real_inner_self_eq_norm_sq] at h
    have hf : f (T u) ≤ ‖f‖ * ‖T u‖ := (le_abs_self _).trans (f.le_opNorm (T u))
    have hmul : ν * ‖T u‖ ≤ ‖f‖ := by
      by_cases h0 : T u = 0
      · simp [h0, norm_nonneg f]
      · nlinarith [norm_pos_iff.mpr h0]
    exact (le_div_iff₀ hν).mpr (by linarith)
  have hmaps : MapsTo T ball ball := fun u _ ↦ by
    simp only [ball, mem_closedBall, dist_zero_right]; exact hT_norm u
  let q : ℝ := ‖B.form‖ * R / ν
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg (norm_nonneg _) hR_nn) hν.le
  have hq_lt : q < 1 := by
    dsimp only [q, R]
    rw [show ‖B.form‖ * (‖f‖ / ν) / ν = (‖B.form‖ * ‖f‖) / ν ^ 2 by field_simp [hν.ne']]
    rw [div_lt_one (by positivity : 0 < ν ^ 2)]
    nlinarith [norm_nonneg B.form, norm_nonneg f]
  have hlip : LipschitzOnWith q.toNNReal T ball := by
    refine LipschitzOnWith.of_dist_le_mul fun u₁ _ u₂ _ ↦ ?_
    rw [Real.coe_toNNReal q hq_nn, dist_eq_norm, dist_eq_norm]
    set w := T u₁ - T u₂
    have hdiff : ν * ⟪w, w⟫_ℝ + B.form u₁ w w = -B.form (u₁ - u₂) (T u₂) w := by
      have h1 := hT_spec u₁ w
      have h2 := hT_spec u₂ w
      have hbl : B.form u₁ (T u₁) w - B.form u₂ (T u₂) w =
          B.form u₁ w w + B.form (u₁ - u₂) (T u₂) w := by
        have e1 : B.form u₁ (T u₁) w = B.form u₁ w w + B.form u₁ (T u₂) w := by
          rw [show T u₁ = w + T u₂ by dsimp [w]; abel, map_add, add_apply]
        have e2 : B.form (u₁ - u₂) (T u₂) w = B.form u₁ (T u₂) w - B.form u₂ (T u₂) w := by
          simp only [map_sub, sub_apply]
        linarith
      have hin : ν * ⟪w, w⟫_ℝ = ν * ⟪T u₁, w⟫_ℝ - ν * ⟪T u₂, w⟫_ℝ := by
        dsimp only [w]; rw [inner_sub_left]; ring
      linarith
    rw [B.self_zero, add_zero, real_inner_self_eq_norm_sq] at hdiff
    have hb := B.norm_apply_le (u₁ - u₂) (T u₂) w
    have hle : ν * ‖w‖ ^ 2 ≤ ‖B.form‖ * ‖u₁ - u₂‖ * R * ‖w‖ := by
      have h1 : -B.form (u₁ - u₂) (T u₂) w ≤ |B.form (u₁ - u₂) (T u₂) w| := neg_le_abs _
      have h2 : ‖B.form‖ * ‖u₁ - u₂‖ * ‖T u₂‖ * ‖w‖ ≤ ‖B.form‖ * ‖u₁ - u₂‖ * R * ‖w‖ := by
        gcongr; exact hT_norm u₂
      linarith
    by_cases hw0 : w = 0
    · simp only [hw0, norm_zero]; positivity
    · have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hmul : ν * ‖w‖ ≤ ‖B.form‖ * R * ‖u₁ - u₂‖ := by nlinarith
      have hdiv : ‖w‖ ≤ (‖B.form‖ * R / ν) * ‖u₁ - u₂‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hν]; linarith
      exact hdiv
  have hcontr : ContractingWith q.toNNReal (hmaps.restrict T ball ball) := by
    refine ⟨Real.toNNReal_lt_one.mpr hq_lt, fun x y ↦ ?_⟩
    exact hlip x.2 y.2
  have : CompleteSpace ball := hball_complete.completeSpace_coe
  have : Nonempty ball := ⟨⟨0, h0_mem⟩⟩
  let uStar : ball := hcontr.fixedPoint (hmaps.restrict T ball ball)
  have hfix : T uStar.1 = uStar.1 :=
    congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hsol : IsNavierStokesWeakSol B ν f uStar.1 := fun v ↦ by
    have h := hT_spec uStar.1 v
    rwa [hfix] at h
  refine ⟨uStar.1, hsol, fun u hu ↦ ?_⟩
  exact (navierStokes_unique_small_data B hν f (by nlinarith [norm_nonneg B.form, norm_nonneg f])
    hsol hu).symm

omit [CompleteSpace V] in
/-- **Large-data finite-dimensional Galerkin existence** for stationary Navier–Stokes
(Temam Ch. II, Theorem 1.2) via Brouwer's fixed-point theorem (`brouwer_fixedPoint`):
holds for **arbitrary** viscosity `ν > 0` and forcing `f` (no small-data restriction!). -/
@[main_result, folklore]
theorem navierStokes_galerkin_exists (B : NavierStokesConvection V) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ V) (Vh : Submodule ℝ V) [FiniteDimensional ℝ Vh] :
    ∃ u : Vh, ∀ v : Vh, ν * ⟪(u : V), (v : V)⟫_ℝ + B.form u u v = f v := by
  let R : ℝ := ‖f‖ / ν + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let ball : Set Vh := closedBall (0 : Vh) R
  have hconv : Convex ℝ ball := convex_closedBall (0 : Vh) R
  have hcomp : IsCompact ball := isCompact_closedBall (0 : Vh) R
  have hne : ball.Nonempty := ⟨0, by simp [ball, hR_pos.le]⟩
  -- Define the Galerkin residual operator `P : Vh → Vh` via the Riesz map on `Vh`.
  let riesz := (InnerProductSpace.toDual ℝ Vh).symm
  let resDual : Vh → StrongDual ℝ Vh := fun u ↦
    (viscousForm ν (u : V)).comp Vh.subtypeL + (B.form u u).comp Vh.subtypeL - f.comp Vh.subtypeL
  let P : Vh → Vh := fun u ↦ riesz (resDual u)
  have hP_inner : ∀ u v : Vh,
      ⟪P u, v⟫_ℝ = ν * ⟪(u : V), (v : V)⟫_ℝ + B.form u u v - f v := fun u v ↦ by
    dsimp only [P, riesz]
    rw [InnerProductSpace.toDual_symm_apply]
    simp [resDual, viscousForm_apply]
  have hP_cont : Continuous P := by
    refine riesz.continuous.comp ?_
    have h1 : Continuous (fun u : Vh ↦ (viscousForm ν (u : V)).comp Vh.subtypeL) :=
      ((ContinuousLinearMap.compL ℝ Vh V ℝ).flip Vh.subtypeL).continuous.comp
        ((viscousForm ν).continuous.comp continuous_subtype_val)
    have h2 : Continuous (fun u : Vh ↦ (B.form u u).comp Vh.subtypeL) := by
      refine ((ContinuousLinearMap.compL ℝ Vh V ℝ).flip Vh.subtypeL).continuous.comp ?_
      have hdiag : Continuous (fun u : Vh ↦ (B.form (u : V), (u : V))) :=
        (B.form.continuous.comp continuous_subtype_val).prodMk continuous_subtype_val
      exact isBoundedBilinearMap_apply.continuous.comp hdiag
    exact (h1.add h2).sub continuous_const
  by_contra hno
  push Not at hno
  have hP_ne : ∀ u ∈ ball, P u ≠ 0 := fun u _ h0 ↦ by
    obtain ⟨v, hv⟩ := hno u
    have hi := hP_inner u v
    rw [h0, inner_zero_left] at hi
    exact hv (by linarith)
  -- Continuous map `g(u) = -(R / ‖P u‖) • P u` sending `ball → ball`.
  let g : Vh → Vh := fun u ↦ (-(R / ‖P u‖)) • P u
  have hg_maps : MapsTo g ball ball := fun u hu ↦ by
    have hpn : 0 < ‖P u‖ := norm_pos_iff.mpr (hP_ne u hu)
    simp only [ball, mem_closedBall, dist_zero_right, g, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hR_pos hpn)]
    rw [div_mul_cancel₀ _ hpn.ne']
  have hg_cont : ContinuousOn g ball := by
    refine ContinuousOn.smul (f := fun u ↦ -(R / ‖P u‖)) (g := P) ?_ hP_cont.continuousOn
    exact (continuousOn_const.div hP_cont.norm.continuousOn
      fun u hu ↦ (norm_pos_iff.mpr (hP_ne u hu)).ne').neg
  obtain ⟨u, hu_mem, hfix⟩ := brouwer_fixedPoint hconv hcomp hne hg_maps hg_cont
  have hpn : 0 < ‖P u‖ := norm_pos_iff.mpr (hP_ne u hu_mem)
  have hu_norm : ‖u‖ = R := by
    rw [← hfix]
    simp only [g, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hR_pos hpn)]
    exact div_mul_cancel₀ _ hpn.ne'
  -- Take inner product with `u`: LHS = `ν R² - f u > 0`, RHS = `-(‖P u‖ / R) R² < 0`.
  have h1 : ⟪P u, u⟫_ℝ = -(‖P u‖ / R) * ‖u‖ ^ 2 := by
    have hgp : ⟪P u, g u⟫_ℝ = ⟪P u, u⟫_ℝ := by rw [hfix]
    dsimp only [g] at hgp
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at hgp
    rw [← hgp, hu_norm]; field_simp [hpn.ne', hR_pos.ne']
  have hneg : ⟪P u, u⟫_ℝ < 0 := by
    rw [h1, hu_norm]
    have : 0 < (‖P u‖ / R) * R ^ 2 := by positivity
    linarith
  have hpos : 0 < ⟪P u, u⟫_ℝ := by
    rw [hP_inner u u, B.self_zero, add_zero, real_inner_self_eq_norm_sq]
    have hnorm_u : ‖(u : V)‖ = R := hu_norm
    have hf : f u ≤ ‖f‖ * R := by
      calc f u ≤ |f u| := le_abs_self _
        _ ≤ ‖f‖ * ‖(u : V)‖ := f.le_opNorm (u : V)
        _ = ‖f‖ * R := by rw [hnorm_u]
    rw [hnorm_u]
    have hνR : ν * R = ‖f‖ + ν := by dsimp [R]; field_simp [hν.ne']
    nlinarith
  linarith

end NavierStokes

end OptimizationDynamics.PDE.Elliptic
