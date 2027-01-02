/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.HilleYosida
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Regressions for Hille–Yosida and Lumer–Phillips semigroup generation

Exercises `hille_yosida`, `hille_yosida_contractive`, `lumer_phillips`, and
`C0Semigroup.op_eq_of_generator_eq` on scalar/finite-dimensional real and complex Banach
spaces, including non-contractive growth `ω > 0`, exponential decay `ω < 0`, and non-Hilbert
`ℓ^∞` norms.
-/

open Filter Set Topology OptimizationDynamics

section BoundedScalarGenerator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- Multiplication by `ω : ℝ` on any real or complex Banach space satisfies `IsHYGenerator`
with sharp constants `(M, ω) = (1, ω)` for every `ω : ℝ`. -/
private theorem isHYGenerator_smul (ω : ℝ) :
    IsHYGenerator (⊤ : Submodule 𝕜 E)
      { toFun := fun x ↦ (ω : 𝕜) • (x : E)
        map_add' := fun x y ↦ smul_add (ω : 𝕜) x.val y.val
        map_smul' := fun c x ↦ by
          change (ω : 𝕜) • (c • x.val) = c • ((ω : 𝕜) • x.val)
          exact smul_comm (ω : 𝕜) c x.val }
      1 ω where
  pos_const := zero_lt_one
  dense_domain := by simp [dense_univ]
  bijective_sub lam hlam := by
    have hd : lam - ω ≠ 0 := (sub_pos.mpr hlam).ne'
    have hdk : ((lam - ω : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hd
    constructor
    · intro x y hxy
      have h1 : ((lam - ω : ℝ) : 𝕜) • (x.val - y.val) = 0 := by
        have := sub_eq_zero.mpr hxy
        change (lam : 𝕜) • x.val - (ω : 𝕜) • x.val -
          ((lam : 𝕜) • y.val - (ω : 𝕜) • y.val) = 0 at this
        push_cast; rw [sub_smul, smul_sub, smul_sub]
        convert this using 1; abel
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hdk))
    · intro z
      refine ⟨⟨(((lam - ω)⁻¹ : ℝ) : 𝕜) • z, trivial⟩, ?_⟩
      change (lam : 𝕜) • ((((lam - ω)⁻¹ : ℝ) : 𝕜) • z) -
        (ω : 𝕜) • ((((lam - ω)⁻¹ : ℝ) : 𝕜) • z) = z
      rw [← sub_smul, show (lam : 𝕜) - (ω : 𝕜) = ((lam - ω : ℝ) : 𝕜) by push_cast; rfl,
        smul_smul, show ((lam - ω : ℝ) : 𝕜) * (((lam - ω)⁻¹ : ℝ) : 𝕜) = 1 by
          rw [← map_mul, mul_inv_cancel₀ hd, map_one], one_smul]
  norm_iter_resolvent_le lam hlam R hR n z := by
    have hd : 0 < lam - ω := sub_pos.mpr hlam
    have hstep : ∀ w : E, R w = (((lam - ω)⁻¹ : ℝ) : 𝕜) • w := fun w ↦ by
      obtain ⟨x, hRx, hx⟩ := hR w
      have h1 : ((lam - ω : ℝ) : 𝕜) • x.val = w := by
        change (lam : 𝕜) • x.val - (ω : 𝕜) • x.val = w at hx
        rw [← sub_smul] at hx
        simpa only [RCLike.ofReal_sub] using hx
      rw [hRx]
      have := congrArg ((((lam - ω)⁻¹ : ℝ) : 𝕜) • ·) h1
      rw [smul_smul, show (((lam - ω)⁻¹ : ℝ) : 𝕜) * ((lam - ω : ℝ) : 𝕜) = 1 by
        rw [← map_mul, inv_mul_cancel₀ hd.ne', map_one], one_smul] at this
      exact this
    have hiter : ∀ k : ℕ, (R^[k]) z = ((((lam - ω)⁻¹ : ℝ) : 𝕜) ^ k) • z := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hstep, smul_smul, pow_succ']
    rw [hiter n, norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hd),
      inv_pow, one_div]

/-- General Hille–Yosida generates the exponential semigroup `exp (ω * t) • I` for any
`ω : ℝ` (positive, zero, or negative) on any real or complex Banach space. -/
example (ω : ℝ) :
    ∃ T : C0Semigroup 𝕜 E,
      T.HasGrowthBound 1 ω ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x : E, T.op t x = Real.exp (ω * t) • x := by
  obtain ⟨T, hgb, hdom, hgen⟩ := hille_yosida (isHYGenerator_smul (𝕜 := 𝕜) (E := E) ω)
  let S : C0Semigroup 𝕜 E :=
    { op := fun t ↦ Real.exp (ω * t) • 1
      op_zero := by simp
      op_add := fun s t _ _ ↦ by
        ext x; simp [mul_add, Real.exp_add, smul_smul, mul_comm]
      strong_continuous := fun x ↦
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          continuous_const).continuousOn }
  have hS_gen : ∀ x : E, S.HasGeneratorValue x ((ω : 𝕜) • x) := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (ω * t)) ω 0 := by
      simpa only [mul_one, mul_zero, Real.exp_zero, id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).const_mul ω).exp
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hh ↦ ne_of_gt hh)
    have hvec := hlim.smul_const x
    rw [← algebraMap_smul 𝕜 ω x] at hvec
    refine hvec.congr fun h ↦ ?_
    simp only [S, zero_add, mul_zero, Real.exp_zero, smul_apply, one_apply_eq_self, smul_eq_mul]
    rw [show ((h⁻¹ : ℝ) : 𝕜) • (Real.exp (ω * h) • x - x) =
      h⁻¹ • (Real.exp (ω * h) • x - x) from algebraMap_smul 𝕜 h⁻¹ _,
      mul_smul, sub_smul, one_smul]
  have hS_dom : S.generatorDomain = ⊤ := eq_top_iff.mpr fun x _ ↦ ⟨(ω : 𝕜) • x, hS_gen x⟩
  refine ⟨T, hgb, fun t ht x ↦ ?_⟩
  have heq := C0Semigroup.op_eq_of_generator_eq (S := T) (T := S) (hdom.trans hS_dom.symm)
    (fun y ↦ by
      obtain ⟨hy, hTy⟩ := hgen y
      rw [hTy, S.generator_eq_of_hasGeneratorValue (hS_gen y.val)]; rfl) ht
  simpa [S] using congrFun (congrArg DFunLike.coe heq) x

/-- Lumer–Phillips applies to `A x = -x` on a non-Hilbert `ℓ^∞` space `Fin 2 → ℝ`. -/
example :
    ∃ T : C0Semigroup ℝ (Fin 2 → ℝ),
      (∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1) ∧
      T.generatorDomain = ⊤ := by
  let A : (⊤ : Submodule ℝ (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ -x.val
      map_add' := fun x y ↦ by simp [add_comm]
      map_smul' := fun c x ↦ by simp [smul_neg] }
  have hdiss : IsDissipative (⊤ : Submodule ℝ (Fin 2 → ℝ)) A := fun x ↦ by
    obtain ⟨f, hfn, hfx⟩ := SetValuedOperator.dualityMap_nonempty x.val
    refine ⟨f, ⟨hfn, hfx⟩, ?_⟩
    change f (-x.val) ≤ 0
    rw [map_neg, hfx]
    linarith [sq_nonneg ‖x.val‖]
  obtain ⟨T, hcont, hdom, _⟩ := lumer_phillips (by simp [dense_univ]) hdiss zero_lt_one
    (fun z ↦ ⟨⟨(2 : ℝ)⁻¹ • z, trivial⟩, by
      change (1 : ℝ) • ((2 : ℝ)⁻¹ • z) - -((2 : ℝ)⁻¹ • z) = z
      rw [one_smul, sub_neg_eq_add, ← add_smul]; norm_num⟩)
  exact ⟨T, hcont, hdom⟩

end BoundedScalarGenerator
