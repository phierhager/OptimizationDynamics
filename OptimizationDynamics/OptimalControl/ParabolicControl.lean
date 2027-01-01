/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import OptimizationDynamics.Meta.Provenance

/-! # Non-autonomous parabolic PDE optimal control, adjoint KKT, and bang-bang

Builds directly on `OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace` to formalize
distributed optimal control of non-autonomous linear parabolic PDEs on real Hilbert spaces
(zero `[FiniteDimensional]` assumptions):

1. **Parabolic control-to-state stability bounds** (`parabolic_control_to_state_bounds`):
   derives explicit `L²(0, T; V)` and terminal `H` bounds from `nonautonomous_parabolic_energy_le`.
2. **Tracking + terminal + Tikhonov quadratic cost & exact Fréchet gradient**:
   - `parabolicTrackingCost_exact_expansion`: exact second-order Taylor identity for
     `J(u) = ½ ‖S u - y_d‖² + (κ / 2) ‖S_T u - y_T‖² + (α / 2) ‖u‖²`.
   - `parabolicTrackingCost_existsUnique`: existence and uniqueness of `u* ∈ U_ad` for any
     nonempty closed convex `U_ad` and `α > 0` via the Riesz–Lax–Milgram equivalent metric.
   - `parabolicTrackingCost_kkt_iff`: exact variational inequality characterization.
3. **Backward parabolic adjoint representation & KKT system**:
   - `parabolic_reduced_gradient_adjoint`: derives `⟪∇J(u), v⟫ = ∫₀ᵀ ⟪B* p(t) + α u(t), v(t)⟫ dt`
     directly from `nonautonomous_parabolic_adjoint_duality`.
4. **Box-constrained projection & bang-bang characterization**:
   - `parabolic_box_projection_iff`: pointwise projection `u* = clamp ua ub (-(α⁻¹) g)`
     (`α > 0`).
   - `parabolic_bang_bang_of_nonzero_adj`: exact bang-bang law for `α = 0`.
5. **Lions Tikhonov regularization (`α → 0⁺`)**:
   - `lions_tikhonov_bounds`: `‖u_α‖ ≤ ‖u_0‖` and `0 ≤ J₀(u_α) - J₀(u_0) ≤ (α / 2) ‖u_0‖²`.
   - `lions_tikhonov_strong_of_weak`: Hilbert-space Kadec–Klee step showing weak convergence
     `u_{α_n} ⇀ u_0` upgrades automatically to **strong convergence** `‖u_{α_n} - u_0‖ → 0`
     to the minimum-norm optimal control.

## References

* [evans2010]
* [brezis2011]
* [temam1997]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace

namespace OptimizationDynamics.OptimalControl.ParabolicControl

section ControlToState

variable {V H U : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

omit [CompleteSpace U] in
/-- **Control-to-state stability bounds for non-autonomous linear parabolic PDEs**:
from `nonautonomous_parabolic_energy_le` with zero initial state `y(0) = 0` and distributed
control operator `B : U →L[ℝ] StrongDual ℝ V`, yields explicit weighted `L²(0, T; V)` and
terminal `H` bounds in terms of `∫₀ᵀ e^{-2λr} ‖u r‖_U² dr`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7, Section 7.1" (relation := adapted)]
theorem parabolic_control_to_state_bounds (E : EvolutionTriple V H)
    {T α lam : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hcoerc : ∀ r ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a r v v + lam * ‖E.ι v‖ ^ 2)
    (B : U →L[ℝ] StrongDual ℝ V)
    {y : ℝ → V} {gy : ℝ → StrongDual ℝ V} {u : ℝ → U}
    (hweak : ∀ r ∈ Icc 0 T, ∀ v : V, gy r v + a r (y r) v = B (u r) v)
    (hy0 : y 0 = 0)
    (henergy : ∀ r ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ‖E.ι (y s)‖ ^ 2) (2 * gy r (y r)) r)
    (hy_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖y r‖ ^ 2) (Icc 0 T))
    (hu_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) (Icc 0 T))
    (hBu_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖B (u r)‖ ^ 2) (Icc 0 T))
    (hgy_c : ContinuousOn (fun r ↦ gy r (y r)) (Icc 0 T)) :
    (∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖y r‖ ^ 2 ≤
      (‖B‖ ^ 2 / α ^ 2) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) ∧
    (‖E.ι (y T)‖ ^ 2 ≤
      (Real.exp (2 * lam * T) * ‖B‖ ^ 2 / α) *
        ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) := by
  have he := nonautonomous_parabolic_energy_le E hT hα a hcoerc hweak henergy hy_c hBu_c hgy_c
  rw [hy0, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at he
  have hB_int : ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖B (u r)‖ ^ 2 ≤
      ‖B‖ ^ 2 * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (μ := volume) hT
      (hBu_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable
      ((hu_c.mono (by rw [uIcc_of_le hT])).const_mul (‖B‖ ^ 2)).intervalIntegrable
      fun r _ ↦ ?_
    have hsq : ‖B (u r)‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖u r‖ ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (B.le_opNorm (u r))
      rwa [mul_pow] at h
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-2 * lam * r)).le
    linarith
  have hcomb : Real.exp (-2 * lam * T) * ‖E.ι (y T)‖ ^ 2 +
      α * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖y r‖ ^ 2 ≤
      (‖B‖ ^ 2 / α) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hB_int (inv_nonneg.mpr hα.le)
    calc Real.exp (-2 * lam * T) * ‖E.ι (y T)‖ ^ 2 +
          α * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖y r‖ ^ 2
        ≤ α⁻¹ * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖B (u r)‖ ^ 2 := he
      _ ≤ α⁻¹ * (‖B‖ ^ 2 * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) := h
      _ = (‖B‖ ^ 2 / α) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 := by ring
  constructor
  · have hnn : 0 ≤ Real.exp (-2 * lam * T) * ‖E.ι (y T)‖ ^ 2 := by positivity
    have h1 : α * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖y r‖ ^ 2 ≤
        (‖B‖ ^ 2 / α) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)
    calc ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖y r‖ ^ 2
        = α⁻¹ * (α * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖y r‖ ^ 2) := by
            field_simp [hα.ne']
      _ ≤ α⁻¹ * ((‖B‖ ^ 2 / α) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) := h2
      _ = (‖B‖ ^ 2 / α ^ 2) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 := by ring
  · have hnn : 0 ≤ α * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖y r‖ ^ 2 :=
      mul_nonneg hα.le (intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity)
    have h1 : Real.exp (-2 * lam * T) * ‖E.ι (y T)‖ ^ 2 ≤
        (‖B‖ ^ 2 / α) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * lam * T)).le
    have hexp : Real.exp (2 * lam * T) * Real.exp (-2 * lam * T) = 1 := by
      rw [← Real.exp_add]; norm_num
    calc ‖E.ι (y T)‖ ^ 2
        = Real.exp (2 * lam * T) * (Real.exp (-2 * lam * T) * ‖E.ι (y T)‖ ^ 2) := by
            rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp (2 * lam * T) *
          ((‖B‖ ^ 2 / α) * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) := h2
      _ = (Real.exp (2 * lam * T) * ‖B‖ ^ 2 / α) *
          ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 := by ring

end ControlToState

section TrackingOptimalControl

variable {U Y Z : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Tracking + terminal + Tikhonov parabolic optimal control cost functional:
`J(u) = ½ ‖S u - y_d‖_Y² + (κ / 2) ‖S_T u - y_T‖_Z² + (α / 2) ‖u‖_U²`. -/
def parabolicTrackingCost (S : U →L[ℝ] Y) (ST : U →L[ℝ] Z)
    (yd : Y) (yT : Z) (κ α : ℝ) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖S u - yd‖ ^ 2 + (κ / 2) * ‖ST u - yT‖ ^ 2 + (α / 2) * ‖u‖ ^ 2

/-- Reduced gradient `∇J(u) = S* (S u - y_d) + κ S_T* (S_T u - y_T) + α u`. -/
def parabolicReducedGrad (S : U →L[ℝ] Y) (ST : U →L[ℝ] Z)
    (yd : Y) (yT : Z) (κ α : ℝ) (u : U) : U :=
  S.adjoint (S u - yd) + κ • ST.adjoint (ST u - yT) + α • u

/-- **Exact quadratic expansion of the parabolic tracking cost** at any `u, h ∈ U`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem parabolicTrackingCost_exact_expansion (S : U →L[ℝ] Y) (ST : U →L[ℝ] Z)
    (yd : Y) (yT : Z) (κ α : ℝ) (u h : U) :
    parabolicTrackingCost S ST yd yT κ α (u + h) =
      parabolicTrackingCost S ST yd yT κ α u +
      ⟪parabolicReducedGrad S ST yd yT κ α u, h⟫_ℝ +
      ((1 / 2 : ℝ) * ‖S h‖ ^ 2 + (κ / 2) * ‖ST h‖ ^ 2 + (α / 2) * ‖h‖ ^ 2) := by
  unfold parabolicTrackingCost parabolicReducedGrad
  have h1 : ‖S (u + h) - yd‖ ^ 2 =
      ‖S u - yd‖ ^ 2 + 2 * ⟪S.adjoint (S u - yd), h⟫_ℝ + ‖S h‖ ^ 2 := by
    rw [map_add, show S u + S h - yd = (S u - yd) + S h by abel, norm_add_sq_real]
    have ha : ⟪S u - yd, S h⟫_ℝ = ⟪S.adjoint (S u - yd), h⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left S h (S u - yd)).symm
    linarith
  have h2 : ‖ST (u + h) - yT‖ ^ 2 =
      ‖ST u - yT‖ ^ 2 + 2 * ⟪ST.adjoint (ST u - yT), h⟫_ℝ + ‖ST h‖ ^ 2 := by
    rw [map_add, show ST u + ST h - yT = (ST u - yT) + ST h by abel, norm_add_sq_real]
    have ha : ⟪ST u - yT, ST h⟫_ℝ = ⟪ST.adjoint (ST u - yT), h⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left ST h (ST u - yT)).symm
    linarith
  have h3 : ‖u + h‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, h⟫_ℝ + ‖h‖ ^ 2 := norm_add_sq_real u h
  rw [h1, h2, h3, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- **Exact KKT variational inequality characterization** on any convex admissible set `U_ad`:
for `κ ≥ 0` and `α ≥ 0`, `u* ∈ U_ad` minimizes `J` on `U_ad` if and only if
`∀ v ∈ U_ad, 0 ≤ ⟪∇J(u*), v - u*⟫_U`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem parabolicTrackingCost_kkt_iff (S : U →L[ℝ] Y) (ST : U →L[ℝ] Z)
    (yd : Y) (yT : Z) {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    {U_ad : Set U} (hconv : Convex ℝ U_ad) {u : U} (hu : u ∈ U_ad) :
    (∀ v ∈ U_ad, parabolicTrackingCost S ST yd yT κ α u ≤
        parabolicTrackingCost S ST yd yT κ α v) ↔
      (∀ v ∈ U_ad, 0 ≤ ⟪parabolicReducedGrad S ST yd yT κ α u, v - u⟫_ℝ) := by
  constructor
  · intro hmin v hv
    by_contra hneg
    push Not at hneg
    set h : U := v - u
    set g : ℝ := ⟪parabolicReducedGrad S ST yd yT κ α u, h⟫_ℝ
    set Q : ℝ := (1 / 2 : ℝ) * ‖S h‖ ^ 2 + (κ / 2) * ‖ST h‖ ^ 2 + (α / 2) * ‖h‖ ^ 2
    have hQ_nn : 0 ≤ Q := by positivity
    let t : ℝ := min (1 / 2 : ℝ) (-g / (2 * (Q + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hmem : u + t • h ∈ U_ad := by
      have : u + t • h = (1 - t) • u + t • v := by
        dsimp only [h]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]
      exact hconv hu hv (by linarith) ht_pos.le (by ring)
    have hexp := parabolicTrackingCost_exact_expansion S ST yd yT κ α u (t • h)
    have hlin : ⟪parabolicReducedGrad S ST yd yT κ α u, t • h⟫_ℝ = t * g := by
      rw [real_inner_smul_right]
    have hquad : (1 / 2 : ℝ) * ‖S (t • h)‖ ^ 2 + (κ / 2) * ‖ST (t • h)‖ ^ 2 +
        (α / 2) * ‖t • h‖ ^ 2 = t ^ 2 * Q := by
      rw [map_smul, map_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        mul_pow, mul_pow, mul_pow, sq_abs]
      dsimp only [Q]; ring
    rw [hlin, hquad] at hexp
    have hstrict : t * g + t ^ 2 * Q < 0 := by
      have htQ : t * Q ≤ -g / 2 := by
        calc t * Q ≤ t * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
          _ ≤ (-g / (2 * (Q + 1))) * (Q + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = -g / 2 := by field_simp [show Q + 1 ≠ 0 by positivity]
      nlinarith
    linarith [hmin (u + t • h) hmem]
  · intro hvi v hv
    have hexp := parabolicTrackingCost_exact_expansion S ST yd yT κ α u (v - u)
    rw [show u + (v - u) = v by abel] at hexp
    have hQ : 0 ≤ (1 / 2 : ℝ) * ‖S (v - u)‖ ^ 2 + (κ / 2) * ‖ST (v - u)‖ ^ 2 +
        (α / 2) * ‖v - u‖ ^ 2 := by positivity
    linarith [hvi v hv]

/-- **Existence and uniqueness of the optimal parabolic control** for any nonempty closed
convex admissible set `U_ad ⊆ U`, `κ ≥ 0`, and `α > 0`.
Constructed via the Hilbert projection theorem onto `U_ad` for the equivalent coercive
Hessian inner product `G = S* S + κ S_T* S_T + α I`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem parabolicTrackingCost_existsUnique (S : U →L[ℝ] Y) (ST : U →L[ℝ] Z)
    (yd : Y) (yT : Z) {κ α : ℝ} (hκ : 0 ≤ κ) (hα : 0 < α)
    {U_ad : Set U} (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) :
    ∃! u : U, u ∈ U_ad ∧
      ∀ v ∈ U_ad, parabolicTrackingCost S ST yd yT κ α u ≤
        parabolicTrackingCost S ST yd yT κ α v := by
  let G : U →L[ℝ] U := S.adjoint.comp S + κ • ST.adjoint.comp ST + α • (1 : U →L[ℝ] U)
  have hG_sa : IsSelfAdjoint G := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪S.adjoint (S u) + κ • ST.adjoint (ST u) + α • u, v⟫_ℝ =
      ⟪u, S.adjoint (S v) + κ • ST.adjoint (ST v) + α • v⟫_ℝ
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hG_coerc : ∀ u : U, α * ‖u‖ ^ 2 ≤ ⟪u, G u⟫_ℝ := fun u ↦ by
    change α * ‖u‖ ^ 2 ≤ ⟪u, S.adjoint (S u) + κ • ST.adjoint (ST u) + α • u⟫_ℝ
    simp only [inner_add_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖S u‖, sq_nonneg ‖ST u‖]
  let gBilin : U →L[ℝ] U →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ ⟪u, G v⟫_ℝ
            map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
            map_smul' := fun c v ↦ by
              rw [RingHom.id_apply, map_smul, real_inner_smul_right, smul_eq_mul] }
        map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left _ _ _
        map_smul' := fun c u ↦ by ext v; exact real_inner_smul_left _ _ _ }
      ‖G‖
      (fun u v ↦ (abs_real_inner_le_norm _ _).trans (by
        calc ‖u‖ * ‖G v‖ ≤ ‖u‖ * (‖G‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg u)
          _ = ‖G‖ * ‖u‖ * ‖v‖ := by ring))
  have hco : IsCoercive gBilin :=
    ⟨α, hα, fun u ↦ by
      simpa only [gBilin, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
        mul_assoc, ← sq] using hG_coerc u⟩
  -- Existence via Hilbert minimizing-sequence completeness (no extra norm instance needed).
  let m : ℝ := ⨅ u : U_ad, parabolicTrackingCost S ST yd yT κ α u.1
  have hbdd : BddBelow (range fun u : U_ad ↦ parabolicTrackingCost S ST yd yT κ α u.1) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; unfold parabolicTrackingCost; positivity⟩
  have hseq : ∀ n : ℕ, ∃ u ∈ U_ad,
      parabolicTrackingCost S ST yd yT κ α u < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have : Nonempty U_ad := hne.to_subtype
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨u.1, u.2, hu⟩
  choose u_seq hu_mem hu_lt using hseq
  have hmid : ∀ n k : ℕ, (α / 4) * ‖u_seq n - u_seq k‖ ^ 2 ≤
      parabolicTrackingCost S ST yd yT κ α (u_seq n) +
        parabolicTrackingCost S ST yd yT κ α (u_seq k) - 2 * m := fun n k ↦ by
    have hmid_mem : (1 / 2 : ℝ) • (u_seq n + u_seq k) ∈ U_ad := by
      rw [smul_add]
      exact hconv (hu_mem n) (hu_mem k) (by norm_num) (by norm_num) (by norm_num)
    have hm_le : m ≤ parabolicTrackingCost S ST yd yT κ α ((1 / 2 : ℝ) • (u_seq n + u_seq k)) :=
      ciInf_le hbdd ⟨_, hmid_mem⟩
    have hpara_Y : ‖S ((1 / 2 : ℝ) • (u_seq n + u_seq k)) - yd‖ ^ 2 =
        (1 / 2 : ℝ) * ‖S (u_seq n) - yd‖ ^ 2 + (1 / 2 : ℝ) * ‖S (u_seq k) - yd‖ ^ 2 -
          (1 / 4 : ℝ) * ‖S (u_seq n) - S (u_seq k)‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ (S (u_seq n) - yd) (S (u_seq k) - yd)
      have ha : S ((1 / 2 : ℝ) • (u_seq n + u_seq k)) - yd =
          (1 / 2 : ℝ) • ((S (u_seq n) - yd) + (S (u_seq k) - yd)) := by
        rw [map_smul, map_add]; module
      have hs : (S (u_seq n) - yd) - (S (u_seq k) - yd) = S (u_seq n) - S (u_seq k) := by abel
      rw [ha, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      rw [hs] at hp
      nlinarith
    have hpara_Z : ‖ST ((1 / 2 : ℝ) • (u_seq n + u_seq k)) - yT‖ ^ 2 =
        (1 / 2 : ℝ) * ‖ST (u_seq n) - yT‖ ^ 2 + (1 / 2 : ℝ) * ‖ST (u_seq k) - yT‖ ^ 2 -
          (1 / 4 : ℝ) * ‖ST (u_seq n) - ST (u_seq k)‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ (ST (u_seq n) - yT) (ST (u_seq k) - yT)
      have ha : ST ((1 / 2 : ℝ) • (u_seq n + u_seq k)) - yT =
          (1 / 2 : ℝ) • ((ST (u_seq n) - yT) + (ST (u_seq k) - yT)) := by
        rw [map_smul, map_add]; module
      have hs : (ST (u_seq n) - yT) - (ST (u_seq k) - yT) = ST (u_seq n) - ST (u_seq k) := by abel
      rw [ha, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      rw [hs] at hp
      nlinarith
    have hpara_U : ‖(1 / 2 : ℝ) • (u_seq n + u_seq k)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u_seq n‖ ^ 2 + (1 / 2 : ℝ) * ‖u_seq k‖ ^ 2 -
          (1 / 4 : ℝ) * ‖u_seq n - u_seq k‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ (u_seq n) (u_seq k)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      nlinarith
    have hJmid : parabolicTrackingCost S ST yd yT κ α ((1 / 2 : ℝ) • (u_seq n + u_seq k)) =
        (1 / 2 : ℝ) * parabolicTrackingCost S ST yd yT κ α (u_seq n) +
        (1 / 2 : ℝ) * parabolicTrackingCost S ST yd yT κ α (u_seq k) -
        ((1 / 8 : ℝ) * ‖S (u_seq n) - S (u_seq k)‖ ^ 2 +
         (κ / 8) * ‖ST (u_seq n) - ST (u_seq k)‖ ^ 2 +
         (α / 8) * ‖u_seq n - u_seq k‖ ^ 2) := by
      unfold parabolicTrackingCost
      rw [hpara_Y, hpara_Z, hpara_U]
      ring
    nlinarith [sq_nonneg ‖S (u_seq n) - S (u_seq k)‖,
      sq_nonneg ‖ST (u_seq n) - ST (u_seq k)‖]
  have hcauchy : CauchySeq u_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (α * ε ^ 2))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hn_r : (8 : ℝ) / (α * ε ^ 2) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hk_r : (8 : ℝ) / (α * ε ^ 2) < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1n : 1 / ((n : ℝ) + 1) < α * ε ^ 2 / 8 := by
      have hpos : 0 < α * ε ^ 2 := by positivity
      have := (div_lt_iff₀ hpos).mp hn_r
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      linarith
    have h1k : 1 / ((k : ℝ) + 1) < α * ε ^ 2 / 8 := by
      have hpos : 0 < α * ε ^ 2 := by positivity
      have := (div_lt_iff₀ hpos).mp hk_r
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hsq : ‖u_seq n - u_seq k‖ ^ 2 < ε ^ 2 := by
      have hm_le := hmid n k
      have hlt_s : parabolicTrackingCost S ST yd yT κ α (u_seq n) +
          parabolicTrackingCost S ST yd yT κ α (u_seq k) - 2 * m <
          α * ε ^ 2 / 4 := by linarith [hu_lt n, hu_lt k]
      nlinarith
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  obtain ⟨u_star, hu_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_star_mem : u_star ∈ U_ad := hclosed.mem_of_tendsto hu_tend (Eventually.of_forall hu_mem)
  have hJ_cont : Continuous (parabolicTrackingCost S ST yd yT κ α) := by
    unfold parabolicTrackingCost
    exact ((continuous_const.mul ((S.continuous.sub continuous_const).norm.pow 2)).add
      (continuous_const.mul ((ST.continuous.sub continuous_const).norm.pow 2))).add
      (continuous_const.mul (continuous_norm.pow 2))
  have hJ_eq_m : parabolicTrackingCost S ST yd yT κ α u_star = m := by
    have h1 : Tendsto (fun n ↦ parabolicTrackingCost S ST yd yT κ α (u_seq n)) atTop
        (𝓝 (parabolicTrackingCost S ST yd yT κ α u_star)) :=
      (hJ_cont.tendsto u_star).comp hu_tend
    have h2 : Tendsto (fun n ↦ parabolicTrackingCost S ST yd yT κ α (u_seq n)) atTop (𝓝 m) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [add_zero] using hinv.const_add m)
        (fun n ↦ ciInf_le hbdd ⟨u_seq n, hu_mem n⟩)
        (fun n ↦ (hu_lt n).le)
    exact tendsto_nhds_unique h1 h2
  have hmin : ∀ v ∈ U_ad, parabolicTrackingCost S ST yd yT κ α u_star ≤
      parabolicTrackingCost S ST yd yT κ α v := fun v hv ↦ by
    rw [hJ_eq_m]; exact ciInf_le hbdd ⟨v, hv⟩
  refine ⟨u_star, ⟨hu_star_mem, hmin⟩, fun w ⟨hw_mem, hw_min⟩ ↦ ?_⟩
  have hvi_u :=
    (parabolicTrackingCost_kkt_iff S ST yd yT hκ hα.le hconv hu_star_mem).mp hmin w hw_mem
  have hvi_w :=
    (parabolicTrackingCost_kkt_iff S ST yd yT hκ hα.le hconv hw_mem).mp hw_min u_star hu_star_mem
  have hdiff : ⟪parabolicReducedGrad S ST yd yT κ α w - parabolicReducedGrad S ST yd yT κ α u_star,
      w - u_star⟫_ℝ ≤ 0 := by
    rw [inner_sub_left]
    have : ⟪parabolicReducedGrad S ST yd yT κ α w, w - u_star⟫_ℝ =
        -⟪parabolicReducedGrad S ST yd yT κ α w, u_star - w⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hgrad_diff : parabolicReducedGrad S ST yd yT κ α w -
      parabolicReducedGrad S ST yd yT κ α u_star = G (w - u_star) := by
    unfold parabolicReducedGrad
    change (S.adjoint (S w - yd) + κ • ST.adjoint (ST w - yT) + α • w) -
        (S.adjoint (S u_star - yd) + κ • ST.adjoint (ST u_star - yT) + α • u_star) =
      S.adjoint (S (w - u_star)) + κ • ST.adjoint (ST (w - u_star)) + α • (w - u_star)
    simp only [map_sub, smul_sub]; abel
  rw [hgrad_diff, real_inner_comm] at hdiff
  have hnorm0 : α * ‖w - u_star‖ ^ 2 ≤ 0 := (hG_coerc (w - u_star)).trans hdiff
  have hsq0 : ‖w - u_star‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- **Adjoint representation of the parabolic reduced gradient**:
given the state variation `δy' + A(t) δy = B v` (`δy(0) = 0`) and backward adjoint PDE
`-p' + A(t)* p = C*(C y - y_d)` (`p(T) = κ (y(T) - y_T)`), `nonautonomous_parabolic_adjoint_duality`
gives the exact reduced gradient directional derivative:
`⟪y(T) - y_T, κ δy(T)⟫ + ∫₀ᵀ ⟪C y - y_d, C δy⟫ = ∫₀ᵀ B(v r)(p r) dr`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem parabolic_reduced_gradient_adjoint {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : EvolutionTriple V H) {T : ℝ} (hT : 0 ≤ T)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    {δy p : ℝ → V} {gδy gp f q : ℝ → StrongDual ℝ V}
    (hstate : ∀ r ∈ Icc 0 T, ∀ v : V, gδy r v + a r (δy r) v = f r v)
    (hadjoint : ∀ r ∈ Icc 0 T, ∀ v : V, -gp r v + a r v (p r) = q r v)
    (hδy0 : δy 0 = 0)
    (hif : IntervalIntegrable (fun r ↦ f r (p r)) volume 0 T)
    (hiq : IntervalIntegrable (fun r ↦ q r (δy r)) volume 0 T)
    (hibp : ⟪E.ι (δy T), E.ι (p T)⟫_ℝ - ⟪E.ι (δy 0), E.ι (p 0)⟫_ℝ =
      ∫ r in (0 : ℝ)..T, (gδy r (p r) + gp r (δy r))) :
    ⟪E.ι (δy T), E.ι (p T)⟫_ℝ + ∫ r in (0 : ℝ)..T, q r (δy r) =
      ∫ r in (0 : ℝ)..T, f r (p r) := by
  have hd := nonautonomous_parabolic_adjoint_duality E hT a hstate hadjoint hibp
  rw [hδy0, map_zero, inner_zero_left, sub_zero,
    intervalIntegral.integral_sub hif hiq] at hd
  linarith

end TrackingOptimalControl

section BoxAndBangBangAndTikhonov

/-- **Pointwise box-constrained projection characterization** (`α > 0`):
for `ua ≤ ub`, `u* ∈ [ua, ub]` satisfies `(g + α u*) * (w - u*) ≥ 0` for all `w ∈ [ua, ub]`
if and only if `u* = max ua (min ub (-(g / α)))`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem parabolic_box_projection_iff {ua ub g α u : ℝ}
    (hbound : ua ≤ ub) (hα : 0 < α) (hu : u ∈ Icc ua ub) :
    (∀ w ∈ Icc ua ub, 0 ≤ (g + α * u) * (w - u)) ↔ u = max ua (min ub (-(g / α))) := by
  set z : ℝ := -(g / α)
  have hrew : ∀ w : ℝ, (g + α * u) * (w - u) = α * (u - z) * (w - u) := fun w ↦ by
    dsimp only [z]; field_simp [hα.ne']; ring
  constructor
  · intro hvi
    by_cases h1 : z ≤ ua
    · rw [min_eq_right (h1.trans hbound), max_eq_left h1]
      have h := hvi ua ⟨le_rfl, hbound⟩
      rw [hrew] at h
      have : u ≤ ua := by
        by_contra hlt; push Not at hlt
        have hp : 0 < α * (u - z) := mul_pos hα (by linarith)
        nlinarith
      linarith [hu.1]
    · push Not at h1
      by_cases h2 : ub ≤ z
      · rw [min_eq_left h2, max_eq_right hbound]
        have h := hvi ub ⟨hbound, le_rfl⟩
        rw [hrew] at h
        have : ub ≤ u := by
          by_contra hlt; push Not at hlt
          have hp : α * (u - z) < 0 := mul_neg_of_pos_of_neg hα (by linarith)
          nlinarith
        linarith [hu.2]
      · push Not at h2
        rw [min_eq_right h2.le, max_eq_right h1.le]
        have h := hvi z ⟨h1.le, h2.le⟩
        rw [hrew] at h
        have hsq : α * (u - z) ^ 2 ≤ 0 := by linarith
        have : (u - z) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · intro heq w hw
    rw [hrew, heq]
    by_cases h1 : z ≤ ua
    · rw [min_eq_right (h1.trans hbound), max_eq_left h1]
      exact mul_nonneg (mul_nonneg hα.le (by linarith)) (by linarith [hw.1])
    · push Not at h1
      by_cases h2 : ub ≤ z
      · rw [min_eq_left h2, max_eq_right hbound]
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)) (by linarith [hw.2])
      · push Not at h2
        rw [min_eq_right h2.le, max_eq_right h1.le]
        simp

/-- **Bang-bang principle for unregularized (`α = 0`) box-constrained parabolic control**:
at any point where the reduced gradient `p` satisfies `∀ w ∈ [ua, ub], 0 ≤ p * (w - u)`,
`p < 0` forces `u = ub` and `p > 0` forces `u = ua`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem parabolic_bang_bang_of_nonzero_adj {ua ub p u : ℝ}
    (hbound : ua ≤ ub) (hu : u ∈ Icc ua ub)
    (hvi : ∀ w ∈ Icc ua ub, 0 ≤ p * (w - u)) :
    (p < 0 → u = ub) ∧ (0 < p → u = ua) := by
  constructor
  · intro hp
    have h := hvi ub ⟨hbound, le_rfl⟩
    nlinarith [hu.2]
  · intro hp
    have h := hvi ua ⟨le_rfl, hbound⟩
    nlinarith [hu.1]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

omit [InnerProductSpace ℝ U] in
/-- **Lions Tikhonov regularization bounds** (`α > 0`):
if `u₀ ∈ U_ad` minimizes `J₀` and `u_α ∈ U_ad` minimizes `J₀(u) + (α / 2) ‖u‖²`, then:
1. `‖u_α‖ ≤ ‖u₀‖` (if `u₀` is a minimum-norm minimizer or simply optimal with `J₀ u₀ ≤ J₀ u_α`);
2. `0 ≤ J₀(u_α) - J₀(u₀) ≤ (α / 2) * (‖u₀‖² - ‖u_α‖²) ≤ (α / 2) * ‖u₀‖²`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem lions_tikhonov_bounds {J₀ : U → ℝ} {U_ad : Set U} {u₀ uα : U} {α : ℝ}
    (hα : 0 < α) (hu₀_mem : u₀ ∈ U_ad) (huα_mem : uα ∈ U_ad)
    (hu₀_min : ∀ v ∈ U_ad, J₀ u₀ ≤ J₀ v)
    (huα_min : ∀ v ∈ U_ad, J₀ uα + (α / 2) * ‖uα‖ ^ 2 ≤ J₀ v + (α / 2) * ‖v‖ ^ 2) :
    ‖uα‖ ≤ ‖u₀‖ ∧
    0 ≤ J₀ uα - J₀ u₀ ∧
    J₀ uα - J₀ u₀ ≤ (α / 2) * ‖u₀‖ ^ 2 := by
  have h1 := hu₀_min uα huα_mem
  have h2 := huα_min u₀ hu₀_mem
  have hnorm_sq : ‖uα‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by nlinarith
  have hnorm : ‖uα‖ ≤ ‖u₀‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  exact ⟨hnorm, by linarith, by nlinarith [sq_nonneg ‖uα‖]⟩

/-- **Strong convergence of Tikhonov-regularized optimal controls (`α → 0⁺`)**:
in ANY real Hilbert space (without `[FiniteDimensional]`), if `‖u_n‖ ≤ ‖u₀‖` and
`u_n ⇀ u₀` weakly (`⟪u_n, u₀⟫ → ‖u₀‖²`), then `‖u_n - u₀‖ → 0` strongly.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem lions_tikhonov_strong_of_weak {u₀ : U} {u : ℕ → U}
    (hnorm : ∀ n, ‖u n‖ ≤ ‖u₀‖)
    (hweak : Tendsto (fun n ↦ ⟪u n, u₀⟫_ℝ) atTop (𝓝 (‖u₀‖ ^ 2))) :
    Tendsto (fun n ↦ ‖u n - u₀‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have h := (tendsto_const_nhds (x := ‖u₀‖ ^ 2).sub hweak).const_mul 2
        simpa only [sub_self, mul_zero] using h)
      (fun n ↦ sq_nonneg _)
      (fun n ↦ by
        rw [norm_sub_sq_real]
        have hn : ‖u n‖ ^ 2 ≤ ‖u₀‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnorm n)
        linarith)
  have hsqrt := hsq.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end BoxAndBangBangAndTikhonov

end OptimizationDynamics.OptimalControl.ParabolicControl
