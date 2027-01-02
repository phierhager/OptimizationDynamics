/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ControlledRoughPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Smoke tests for Gubinelli controlled rough paths and rough integration:
1. **Pure Lévy-area sensitivity:** `pureAreaRP 7` and `pureAreaRP 0` share the identical zero
   level-1 trace path `X ≡ 0`, yet their rough integrals differ by `7`.
2. **Exact self-integration** on any 2D rough path `RP`:
   `∫_0^1 X^0 d𝐗^1 = X_0^0 (X_1^1 - X_0^1) + 𝕏_{0,1}^{0,1}`.
3. **Smooth `C_b^2` composition** of `f(u) = sin u` with a controlled rough path `(X · 0, e_0)`.
-/

open OptimizationDynamics.Foundations.Analysis

/-- **Identical trace `X ≡ 0`, strictly different rough integrals (`7 ≠ 0`).** -/
example :
    (pureAreaRP 7).X = (pureAreaRP 0).X ∧
    roughIntegral (pureAreaRP 7) (fun _ ↦ 0) (fun _ i ↦ if i = 0 then 1 else 0) 1 0 1 = 7 ∧
    roughIntegral (pureAreaRP 0) (fun _ ↦ 0) (fun _ i ↦ if i = 0 then 1 else 0) 1 0 1 = 0 :=
  ⟨rfl, pureArea_integral_eq 7, pureArea_integral_eq 0⟩

/-- **Exact self-integration identity** on any rough path `RP : RoughPathN 2 0 1 (1/2)`. -/
example (RP : RoughPathN 2 0 1 (1 / 2)) :
    roughIntegral RP (fun r ↦ RP.X r 0) (fun _ i ↦ if i = 0 then 1 else 0) 1 0 1 =
      RP.X 0 0 * (RP.X 1 1 - RP.X 0 1) + RP.𝕏 0 1 0 1 :=
  roughIntegral_self RP 0 1 le_rfl (by norm_num) le_rfl

/-- **Smooth `C_b^2` composition** `(sin ∘ X_0, cos(X_0) e_0) ∈ 𝒟_X^{2α}`. -/
example (RP : RoughPathN 2 0 1 (1 / 2)) :
    IsControlledRP RP (fun t ↦ Real.sin (RP.X t 0))
      (fun t i ↦ Real.cos (RP.X t 0) * if i = 0 then 1 else 0)
      (1 * RP.M_X * 1 + 1 * 0)
      (1 * 0 + 1 * RP.M_X ^ 2) :=
  isControlledRP_comp (f := Real.sin) (f' := Real.cos) (M₁ := 1) (M₂ := 1)
    zero_le_one zero_le_one Real.hasDerivAt_sin Real.abs_cos_le_one
    (fun u v ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w _ ↦ (Real.hasDerivAt_cos w).hasDerivWithinAt)
        (fun w _ ↦ by
          rw [Real.norm_eq_abs, abs_neg]
          exact Real.abs_sin_le_one w)
        convex_univ (Set.mem_univ u) (Set.mem_univ v)
      simpa [Real.norm_eq_abs] using hmvt)
    (isControlledRP_coord RP 0)
    (fun _ _ _ i ↦ by split_ifs <;> norm_num)
    (fun s t has hst htb ↦ RP.bound_X s t has hst htb 0)
    zero_le_one RP.hMX_nn
