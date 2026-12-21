/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.MetricCalculus
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! # Riemannian Exponential Map and Normal Coordinates (`22.02`)

Formalizes the Riemannian exponential map, geodesic rescaling, constant-speed energy identity,
canonical `FirstOrderRetraction` instance, and normal-coordinate local equivalence ([absil2008]),
reusing `HasRiemannianGradientAt`, `FirstOrderRetraction`, and `riemannianNorm`:
- `RiemannianExpMap`: exponential map `exp x v` on an arbitrary Banach-modeled manifold `M`
  with `exp x 0 = x`, `HasMFDerivAt 𝓘(ℝ, E) I (exp x) 0 id`, and geodesic rescaling.
- `exp_map_rescaling_and_initial_velocity`: exact homogeneity, initial velocity, and
  `FirstOrderRetraction` bridge inheriting `pullbackDerivative_at_zero`.
- `exp_map_constant_speed_and_energy`: metric compatibility of a geodesic (`D_t γ' = 0`) implies
  strictly constant speed, exact energy `(b - a) * ‖v‖_x²`, and exact arc length `|b - a| * ‖v‖_x`.
- `exp_map_normal_coords_local_equiv`: inverse-function-theorem normal-coordinate local
  diffeomorphism `exp_x ∘ log_x = id`, `log_x ∘ exp_x = id`, `d(log_x)_x = id` on arbitrary real
  Banach spaces `E` (zero finite-dimensionality cap).
- `sphere_exp_map_unit_speed`: concrete non-flat unit-sphere exponential map
  `exp_x(v) = cos(‖v‖) • x + sin(‖v‖) • (v / ‖v‖)` in any real inner product space `H`, proving
  exact sphere invariance `‖exp_x(v)‖ = 1` and exact constant speed `‖γ'(t)‖ = ‖v‖`!
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Topology
open scoped Manifold RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section ExponentialMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A Riemannian exponential map on a Banach-modeled manifold `M` ([absil2008], Section 5.4). -/
structure RiemannianExpMap (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- Exponential map `exp_x : T_x M → M`. -/
  exp (x : M) : E → M
  /-- `exp_x(0) = x`. -/
  exp_zero (x : M) : exp x 0 = x
  /-- Differential at `0` is the identity on `T_x M`. -/
  hasMFDerivAt_zero (x : M) : HasMFDerivAt 𝓘(ℝ, E) I (exp x) 0 (ContinuousLinearMap.id ℝ E)
  /-- Geodesic curve `γ_{x,v}(t) := exp_x(t • v)` rescaling identity. -/
  exp_smul_assoc (x : M) (s t : ℝ) (v : E) : exp x ((s * t) • v) = exp x (s • (t • v))

/-- Canonical `FirstOrderRetraction` induced by a `RiemannianExpMap`. -/
def RiemannianExpMap.toFirstOrderRetraction (Emap : RiemannianExpMap I M) :
    FirstOrderRetraction I M where
  apply := Emap.exp
  apply_zero := Emap.exp_zero
  hasMFDerivAt_zero := Emap.hasMFDerivAt_zero

/-- **Exponential map homogeneity, initial velocity, and pullback derivative** ([absil2008]).
For any `RiemannianExpMap` on an arbitrary Banach-modeled manifold `M`:
1. `γ_{x, t v}(s) = γ_{x, v}(t s)` for all `s, t : ℝ`;
2. the initial velocity of `t ↦ exp_x(t • v)` at `t = 0` is exactly `v`;
3. `Emap.toFirstOrderRetraction` preserves the first-order pullback differential of every
   differentiable objective `f : M → ℝ`. -/
@[main_result, cite absil2008
  "Section 5.4, Exponential map rescaling, initial velocity, and retraction property"]
theorem exp_map_rescaling_and_initial_velocity
    (Emap : RiemannianExpMap I M) (x : M) (v : E) :
    (∀ s t : ℝ, Emap.exp x (s • (t • v)) = Emap.exp x ((t * s) • v)) ∧
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ Emap.exp x (t • v)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v) ∧
    (∀ {f : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) f x →
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ Emap.exp x) 0 (mfderiv I 𝓘(ℝ) f x)) := by
  refine ⟨fun s t ↦ ?_, ?_, fun hf ↦ Emap.toFirstOrderRetraction.pullbackDerivative_at_zero hf⟩
  · rw [mul_comm t s]; exact (Emap.exp_smul_assoc x s t v).symm
  · have hlin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ t • v) 0
        (ContinuousLinearMap.toSpanSingleton ℝ v) := by
      have hd : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact hd.hasFDerivAt.hasMFDerivAt
    have h0 : HasMFDerivAt 𝓘(ℝ, E) I (Emap.exp x) ((fun t : ℝ ↦ t • v) 0)
        (ContinuousLinearMap.id ℝ E) := by
      have hzv : (fun t : ℝ ↦ t • v) 0 = 0 := zero_smul ℝ v
      exact hzv ▸ Emap.hasMFDerivAt_zero x
    have hcomp := h0.comp 0 hlin
    have hcid : (ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.toSpanSingleton ℝ v) =
        ContinuousLinearMap.toSpanSingleton ℝ v := ContinuousLinearMap.id_comp _
    exact hcid ▸ hcomp

/-- **Constant speed, exact energy, and exact arc length of geodesics** ([absil2008]).
Along any curve whose squared speed `E(t) := g.inner (γ t) (v t) (v t)` has zero derivative
everywhere (from metric compatibility `d/dt ⟨γ', γ'⟩ = 2 ⟨D_t γ', γ'⟩ = 0`):
1. the Riemannian speed `‖v t‖_{γ t}` equals `‖v 0‖_{γ 0}` for all `t : ℝ`;
2. the arc length on `[a, b]` (`a ≤ b`) equals `(b - a) * ‖v 0‖_{γ 0}`;
3. the energy on `[a, b]` equals `(b - a) * ‖v 0‖_{γ 0} ^ 2`, attaining equality in the
   Cauchy–Schwarz length–energy inequality! -/
@[main_result, cite absil2008
  "Section 5.4, Constant speed and energy of Riemannian geodesics"]
theorem exp_map_constant_speed_and_energy
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    {γ : ℝ → M} (v : ∀ t : ℝ, TangentSpace I (γ t))
    (hgeod : ∀ t : ℝ, HasDerivAt (fun s ↦ g.inner (γ s) (v s) (v s)) 0 t)
    {a b : ℝ} (_hab : a ≤ b) :
    (∀ t : ℝ, riemannianNorm g (γ t) (v t) = riemannianNorm g (γ 0) (v 0)) ∧
    (∫ t in a..b, riemannianNorm g (γ t) (v t)) = (b - a) * riemannianNorm g (γ 0) (v 0) ∧
    (∫ t in a..b, riemannianNorm g (γ t) (v t) ^ 2) =
      (b - a) * riemannianNorm g (γ 0) (v 0) ^ 2 := by
  have hconst_sq : ∀ t : ℝ, g.inner (γ t) (v t) (v t) = g.inner (γ 0) (v 0) (v 0) := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hgeod s).differentiableAt) (fun s ↦ (hgeod s).deriv) t 0
  have hconst_norm : ∀ t : ℝ, riemannianNorm g (γ t) (v t) = riemannianNorm g (γ 0) (v 0) :=
    fun t ↦ congrArg Real.sqrt (hconst_sq t)
  refine ⟨hconst_norm, ?_, ?_⟩
  · simp_rw [hconst_norm, intervalIntegral.integral_const, smul_eq_mul]
  · simp_rw [hconst_norm, intervalIntegral.integral_const, smul_eq_mul]

/-- **Normal-coordinate local diffeomorphism for the exponential map** ([absil2008]).
On any complete real Banach space `E`, if `exp : E → E` is strictly Fréchet differentiable at `0`
with `exp 0 = 0` and derivative `id`, then there exists an open neighborhood `U` of `0` and a
local logarithm `log : E → E` with:
1. `exp (log y) = y` for all `y ∈ U`;
2. `log (exp v) = v` near `0`;
3. `HasFDerivAt log (ContinuousLinearMap.id ℝ E) 0` (the differential of `log_x` at `x` is `id`). -/
@[main_result, cite absil2008
  "Section 5.4, Normal coordinates and local inverse (logarithm) of the exponential map"]
theorem exp_map_normal_coords_local_equiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {exp : F → F} (h0 : exp 0 = 0)
    (hstrict : HasStrictFDerivAt exp (ContinuousLinearMap.id ℝ F) 0) :
    ∃ (log : F → F) (U V : Set F),
      IsOpen U ∧ (0 : F) ∈ U ∧ IsOpen V ∧ (0 : F) ∈ V ∧
      (∀ y ∈ U, exp (log y) = y) ∧
      (∀ v ∈ V, log (exp v) = v) ∧
      HasFDerivAt log (ContinuousLinearMap.id ℝ F) 0 := by
  let e := ContinuousLinearEquiv.refl ℝ F
  have hstrict' : HasStrictFDerivAt exp (e : F →L[ℝ] F) 0 := hstrict
  let φ := hstrict'.toOpenPartialHomeomorph exp
  let log : F → F := φ.symm
  have h0_src : (0 : F) ∈ φ.source := hstrict'.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : F) ∈ φ.target := by
    rw [← h0]; exact φ.map_source h0_src
  have hlog_eq : ∀ y ∈ φ.target, exp (log y) = y := fun y hy ↦ φ.right_inv hy
  have hexp_eq : ∀ v ∈ φ.source, log (exp v) = v := fun v hv ↦ φ.left_inv hv
  have hderiv_log : HasFDerivAt log (ContinuousLinearMap.id ℝ F) 0 := by
    have hlog_strict : HasStrictFDerivAt log (e.symm : F →L[ℝ] F) (exp 0) :=
      hstrict'.to_localInverse
    rw [h0] at hlog_strict
    exact hlog_strict.hasFDerivAt
  exact ⟨log, φ.target, φ.source, φ.open_target, h0_tgt, φ.open_source, h0_src,
    hlog_eq, hexp_eq, hderiv_log⟩

/-- Explicit exponential map on the unit sphere `{x ∈ H | ‖x‖ = 1}` in an arbitrary real inner
product space `H` (zero finite-dimensionality cap!). -/
noncomputable def sphereExp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x v : H) : H :=
  if ‖v‖ = 0 then x else Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v

/-- **Concrete non-flat witness: unit-sphere geodesic invariance and constant speed** ([absil2008]).
On the unit sphere `S = {x ∈ H | ‖x‖ = 1}` of ANY real inner product space `H`, for any unit
basepoint `x` and tangent vector `v` (`⟪x, v⟫ = 0`):
1. `‖sphereExp x (t • v)‖ = 1` for every `t : ℝ` (geodesic stays on the sphere);
2. `HasDerivAt (fun t ↦ sphereExp x (t • v)) γ' t` with constant speed `‖γ'‖ = ‖v‖` for all
   `t : ℝ` (zero curvature-free assumption!). -/
@[main_result, cite absil2008
  "Example 5.4.1, Exponential map and geodesics on the unit sphere"]
theorem sphere_exp_map_unit_speed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x v : H} (hx : ‖x‖ = 1) (horth : ⟪x, v⟫ = 0) :
    (∀ t : ℝ, ‖sphereExp x (t • v)‖ = 1) ∧
    (∀ t : ℝ, ∃ γ' : H,
      HasDerivAt (fun s : ℝ ↦ sphereExp x (s • v)) γ' t ∧ ‖γ'‖ = ‖v‖) := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨fun _ ↦ by simpa [sphereExp] using hx, fun t ↦ ⟨0, ?_, by simp⟩⟩
    simpa [sphereExp] using hasDerivAt_const t x
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hform : ∀ s : ℝ, sphereExp x (s • v) =
      Real.cos (s * ‖v‖) • x + Real.sin (s * ‖v‖) • ((‖v‖)⁻¹ • v) := fun s ↦ by
    dsimp only [sphereExp]
    by_cases hs : s = 0
    · simp [hs]
    have hns_ne : |s| * ‖v‖ ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hs) hnv.ne'
    simp only [norm_smul, Real.norm_eq_abs, hns_ne, ↓reduceIte]
    have hcos : Real.cos (|s| * ‖v‖) = Real.cos (s * ‖v‖) := by
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [abs_of_neg hlt, neg_mul, Real.cos_neg]
      · rw [abs_of_pos hgt]
    have hsin : (Real.sin (|s| * ‖v‖) / (|s| * ‖v‖)) • (s • v) =
        Real.sin (s * ‖v‖) • ((‖v‖)⁻¹ • v) := by
      rw [smul_smul, smul_smul]
      congr 1
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [abs_of_neg hlt, neg_mul, Real.sin_neg]; field_simp [hnv.ne', hs]
      · rw [abs_of_pos hgt]; field_simp [hnv.ne', hs]
    rw [hcos, hsin]
  let u : H := (‖v‖)⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hxu : ⟪x, u⟫ = 0 := by simp [u, inner_smul_right, horth]
  have hunit_comb : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖a • x + b • u‖ = 1 := fun a b hab ↦ by
    have hsq : ‖a • x + b • u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hx, hu_norm, mul_one, mul_one, inner_smul_left, inner_smul_right, hxu]
      simp only [mul_zero, add_zero, sq_abs]
      linarith
    have := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  refine ⟨fun t ↦ by rw [hform t]; exact hunit_comb _ _ (Real.cos_sq_add_sin_sq _), fun t ↦ ?_⟩
  let γ' : H := (-‖v‖ * Real.sin (t * ‖v‖)) • x + (‖v‖ * Real.cos (t * ‖v‖)) • u
  have hd : HasDerivAt (fun s : ℝ ↦ sphereExp x (s • v)) γ' t := by
    have h1 : (fun s : ℝ ↦ sphereExp x (s • v)) =
        fun s ↦ Real.cos (s * ‖v‖) • x + Real.sin (s * ‖v‖) • u := funext hform
    rw [h1]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖v‖) ‖v‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖v‖
    have hc_base : HasDerivAt Real.cos (-Real.sin (t * ‖v‖)) (t * ‖v‖) :=
      Real.hasDerivAt_cos (t * ‖v‖)
    have hs_base : HasDerivAt Real.sin (Real.cos (t * ‖v‖)) (t * ‖v‖) :=
      Real.hasDerivAt_sin (t * ‖v‖)
    have hc0 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖v‖)) (-Real.sin (t * ‖v‖) * ‖v‖) t :=
      HasDerivAt.comp (h₂ := Real.cos) (h := fun s : ℝ ↦ s * ‖v‖) t hc_base hlin
    have hs0 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖v‖)) (Real.cos (t * ‖v‖) * ‖v‖) t :=
      HasDerivAt.comp (h₂ := Real.sin) (h := fun s : ℝ ↦ s * ‖v‖) t hs_base hlin
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖v‖) • x)
        ((-Real.sin (t * ‖v‖) * ‖v‖) • x) t := hc0.smul_const x
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖v‖) • u)
        ((Real.cos (t * ‖v‖) * ‖v‖) • u) t := hs0.smul_const u
    have hsum := hc.add hs
    have hvel : ((-Real.sin (t * ‖v‖) * ‖v‖) • x + (Real.cos (t * ‖v‖) * ‖v‖) • u) = γ' := by
      dsimp only [γ']
      have h1 : -Real.sin (t * ‖v‖) * ‖v‖ = -‖v‖ * Real.sin (t * ‖v‖) := by ring
      have h2 : Real.cos (t * ‖v‖) * ‖v‖ = ‖v‖ * Real.cos (t * ‖v‖) := by ring
      rw [h1, h2]
    exact hvel ▸ hsum
  have hnorm : ‖γ'‖ = ‖v‖ := by
    have hfac : γ' = ‖v‖ • ((-Real.sin (t * ‖v‖)) • x + Real.cos (t * ‖v‖) • u) := by
      have h1 : ‖v‖ • ((-Real.sin (t * ‖v‖)) • x) = (-‖v‖ * Real.sin (t * ‖v‖)) • x := by
        rw [smul_smul]; congr 1; ring
      have h2 : ‖v‖ • (Real.cos (t * ‖v‖) • u) = (‖v‖ * Real.cos (t * ‖v‖)) • u := by
        rw [smul_smul]
      rw [smul_add, h1, h2]
    rw [hfac, norm_smul, Real.norm_of_nonneg hnv.le,
      hunit_comb _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _), mul_one]
  exact ⟨γ', hd, hnorm⟩

end ExponentialMap

end OptimizationDynamics.RiemannianGeometry
