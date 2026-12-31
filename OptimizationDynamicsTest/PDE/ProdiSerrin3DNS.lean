/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for 3D Euler Beltrami ABC Flow & Prodi–Serrin Exponents

Concrete genuine **3D steady Euler solution** with nonzero helicity:
**ABC / Beltrami flow** `u(x) = (sin x₂ + cos x₁, sin x₀ + cos x₂, sin x₁ + cos x₀)`:
1. `abcFlow_div_zero`: `div3 abcFlow x = 0` for ALL `x ∈ ℝ³`!
2. `abcFlow_beltrami`: `curl3 abcFlow x = abcFlow x` for ALL `x ∈ ℝ³` (**Beltrami eigenvector!**)!
3. `abcFlow_lamb_vanishes`: `cross3 (curl3 abcFlow x) (abcFlow x) = 0` (**steady 3D Euler!**)!
4. `prodi_serrin_pairs`: verifies exact `2 / p + 3 / q = 1` for `(4, 6), (8, 4), (5, 5)`!
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.Parabolic.ProdiSerrin3DNS

open OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS

/-- Classic 3D Arnold–Beltrami–Childress (ABC) flow with `A = B = C = 1`. -/
noncomputable def abcFlow (x : Vec3) : Vec3 :=
  ![Real.sin (x 2) + Real.cos (x 1),
    Real.sin (x 0) + Real.cos (x 2),
    Real.sin (x 1) + Real.cos (x 0)]

private lemma partial3_sin_add_cos (i j₁ j₂ : Fin 3) (x : Vec3) :
    partial3 i (fun y : Vec3 ↦ Real.sin (y j₁) + Real.cos (y j₂)) x =
      (if j₁ = i then Real.cos (x j₁) else 0) +
      (if j₂ = i then -Real.sin (x j₂) else 0) := by
  have h1 : HasFDerivAt (fun y : Vec3 ↦ Real.sin (y j₁))
      (Real.cos (x j₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₁) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (x j₁)).comp_hasFDerivAt x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₁).hasFDerivAt (x := x))
  have h2 : HasFDerivAt (fun y : Vec3 ↦ Real.cos (y j₂))
      (-Real.sin (x j₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₂) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (x j₂)).comp_hasFDerivAt x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₂).hasFDerivAt (x := x))
  have hsum : HasFDerivAt (fun y : Vec3 ↦ Real.sin (y j₁) + Real.cos (y j₂)) _ x := h1.add h2
  unfold partial3
  rw [hsum.fderiv, add_apply, smul_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **ABC flow is globally divergence-free** on `ℝ³`! -/
theorem abcFlow_div_zero (x : Vec3) : div3 abcFlow x = 0 := by
  simp [div3, abcFlow, partial3_sin_add_cos]

/-- **ABC flow is an exact 3D Beltrami eigenvector**: `∇ × u = u` for ALL `x ∈ ℝ³`! -/
theorem abcFlow_beltrami (x : Vec3) : curl3 abcFlow x = abcFlow x := by
  ext k; fin_cases k <;> simp [curl3, abcFlow, partial3_sin_add_cos] <;> ring

/-- **ABC flow solves the steady 3D incompressible Euler equations** (`(∇ × u) × u = 0`)! -/
theorem abcFlow_lamb_vanishes (x : Vec3) : cross3 (curl3 abcFlow x) (abcFlow x) = 0 := by
  rw [abcFlow_beltrami]
  ext k; fin_cases k <;> simp [cross3] <;> ring

/-- Exact Prodi–Serrin scaling pairs `(4, 6), (8, 4), (5, 5)`. -/
theorem prodi_serrin_pairs :
    (2 : ℝ) / 4 + 3 / 6 = 1 ∧ (2 : ℝ) / 8 + 3 / 4 = 1 ∧ (2 : ℝ) / 5 + 3 / 5 = 1 := by
  norm_num

/-- Concrete verification of `torusIntegral3_partial3_eq_zero` on `sin(x₀)` over `[0, 2π]³`. -/
theorem abc_partial3_zero_torus :
    torusIntegral3 (2 * Real.pi) (partial3 0 (fun x ↦ Real.sin (x 0))) = 0 := by
  have hpi : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hp : ∀ x : Vec3, partial3 0 (fun y ↦ Real.sin (y 0)) x = Real.cos (x 0) := fun x ↦ by
    unfold partial3
    have h := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt (x := x))
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (Pi.single 0 1)) h.fderiv |>.trans (by simp)
  refine torusIntegral3_partial3_eq_zero hpi
    (fun p _ ↦ Real.differentiableAt_sin.comp _
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).differentiableAt)
    (by
      refine (Real.continuous_cos.comp continuous_fst).continuousOn.congr fun p _ ↦ ?_
      rw [hp]; rfl)
    (fun x i ↦ by fin_cases i <;> simp [Real.sin_two_pi])

/-- Concrete verification of `torus_sobolev_l6_scalar` on the constant function `1` over `[0, 1]³`.
-/
theorem torus_sobolev_const_one :
    torusLpNorm 1 6 (fun _ ↦ (1 : ℝ)) ≤
      (1 : ℝ)⁻¹ * torusLpNorm 1 2 (fun _ ↦ (1 : ℝ)) +
      4 * Real.sqrt (torusIntegral3 1 (fun x ↦
        partial3 0 (fun _ ↦ (1 : ℝ)) x ^ 2 +
        partial3 1 (fun _ ↦ (1 : ℝ)) x ^ 2 +
        partial3 2 (fun _ ↦ (1 : ℝ)) x ^ 2)) :=
  torus_sobolev_l6_scalar one_pos (fun _ _ ↦ differentiableAt_const 1) continuousOn_const
    (fun i ↦ by
      have : (fun p : Tri3 ↦ partial3 i (fun _ ↦ (1 : ℝ)) (toVec3 p)) = fun _ ↦ 0 := by
        funext p; simp [partial3]
      rw [this]; exact continuousOn_const)

end OptimizationDynamics.Test.PDE.Parabolic.ProdiSerrin3DNS
