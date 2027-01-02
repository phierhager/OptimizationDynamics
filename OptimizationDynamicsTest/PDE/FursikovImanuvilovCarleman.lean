/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Tests for `d`-dimensional Fursikov–Imanuvilov Carleman estimate -/

open OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman

example : 4 / (2 : ℝ) ^ 2 ≤ fiTheta 2 1 :=
  fiTheta_lower_bound (by norm_num) (by norm_num)

example :
    (∑ i : Fin 3, (if i = i then (-2 : ℝ) else 0)) = -2 * (3 : ℝ) :=
  (fi_ball_weight_admissible (d := 3) (r := 1) (R := 2) (by norm_num) (by norm_num)).2.2.2.2

example (s lam φ : ℝ) :
    s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ _i : Fin 4, (0 : ℝ) ^ 2) ^ 2 = 0 :=
  fi_center_zero_grad_counterexample (d := 4) s lam φ

example :
    HasDerivAt (deriv (fiTheta 2))
      ((6 * (1 : ℝ) ^ 2 - 6 * 1 * 2 + 2 * 2 ^ 2) * fiTheta 2 1 ^ 3) 1 ∧
    |(6 * (1 : ℝ) ^ 2 - 6 * 1 * 2 + 2 * 2 ^ 2) * fiTheta 2 1 ^ 3| ≤
      2 * (2 : ℝ) ^ 2 * fiTheta 2 1 ^ 3 :=
  fiTheta_deriv2_bound (by norm_num) (by norm_num)

example (s : ℝ) (α y : ℝ → (Fin 2 → ℝ) → ℝ)
    (hα : ContDiff ℝ 2 (Function.uncurry α)) (hy : ContDiff ℝ 2 (Function.uncurry y))
    (t : ℝ) (x : Fin 2 → ℝ) :
    let w : ℝ → (Fin 2 → ℝ) → ℝ := fun r z ↦ Real.exp (s * α r z) * y r z
    Real.exp (s * α t x) * (pt y t x + lap (y t) x) =
      fiP1Full s (pt α t x) (fun i ↦ pd (α t) i x) (w t x) (fun i ↦ pd (pd (w t) i) i x) +
      fiP2Full s (lap (α t) x) (fun i ↦ pd (α t) i x) (w t x) (pt w t x)
        (fun i ↦ pd (w t) i x) +
      s * lap (α t) x * w t x :=
  fi_conj_heat_real s hα hy t x

example (s : ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    let α : ℝ → (Fin 2 → ℝ) → ℝ := fun _ z ↦ -(z 0 ^ 2 + z 1 ^ 2)
    let w : ℝ → (Fin 2 → ℝ) → ℝ := fun r z ↦ r * z 0 * z 1
    let αg : Fin 2 → ℝ := fun i ↦ pd (α t) i x
    let αgt : Fin 2 → ℝ := fun i ↦ pt (fun r y ↦ pd (α r) i y) t x
    let αH : Fin 2 → Fin 2 → ℝ := fun i j ↦ pd (pd (α t) j) i x
    let wg : Fin 2 → ℝ := fun i ↦ pd (w t) i x
    let wH : Fin 2 → Fin 2 → ℝ := fun i j ↦ pd (pd (w t) j) i x
    let bulk : ℝ :=
      (2 * s * (∑ i : Fin 2, ∑ j : Fin 2, αH i j * wg i * wg j) +
        s * lap (α t) x * (∑ i : Fin 2, wg i ^ 2)) +
      (2 * s ^ 3 * (∑ i : Fin 2, ∑ j : Fin 2, αg i * αg j * αH i j) -
        s ^ 3 * lap (α t) x * (∑ i : Fin 2, αg i ^ 2) +
        s ^ 2 * pt α t x * lap (α t) x -
        2 * s ^ 2 * (∑ i : Fin 2, αg i * αgt i) +
        (1 / 2 : ℝ) * s * pt (pt α) t x -
        s * lap (lap (α t)) x) * (w t x) ^ 2
    fiP1Full s (pt α t x) αg (w t x) (fun i ↦ wH i i) *
        fiP2Full s (lap (α t) x) αg (w t x) (pt w t x) wg =
      pt (fiFluxK s α w) t x +
        (∑ i : Fin 2, pd (fiFluxJ s α w i t) i x) + bulk := by
  have hα : ContDiff ℝ 4 (Function.uncurry fun (_ : ℝ) (z : Fin 2 → ℝ) ↦ -(z 0 ^ 2 + z 1 ^ 2)) :=
    ((((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd).pow 2).add
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd).pow 2)).neg
  have hw : ContDiff ℝ 3 (Function.uncurry fun (r : ℝ) (z : Fin 2 → ℝ) ↦ r * z 0 * z 1) :=
    (contDiff_fst.mul ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd)).mul
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd)
  exact fi_d_commutator_real s hα hw t x

example (s : ℝ) (α w : ℝ → (Fin 2 → ℝ) → ℝ) (t : ℝ) (x : Fin 2 → ℝ)
    (hw : w t x = 0) (hwt : pt w t x = 0) (hw1 : pd (w t) 1 x = 0) :
    fiFluxJ s α w 0 t x = -s * pd (α t) 0 x * (pd (w t) 0 x) ^ 2 :=
  fiFluxJ_dirichlet_face s α w 0 t x hw hwt (fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · exact hw1)
