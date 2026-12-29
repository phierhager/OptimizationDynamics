/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.StateConstrainedTorus
import OptimizationDynamics.Meta.Provenance

/-! # Tests for unconditional Casas (1986) state-constrained elliptic control on `𝕋^d` (`d ≤ 3`) -/

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.StateConstrainedTorus

example (x : TorusD 2) :
    torusH2ToCont 2 (by norm_num) (lp.single 2 (0 : Fin 2 → ℤ) ((3 : ℝ) : ℂ)) x = 3 :=
  torusH2ToCont_single_zero 2 (by norm_num) 3 x

example (x : TorusD 3) :
    torusH2ToCont 3 (by norm_num) (lp.single 2 (0 : Fin 3 → ℤ) ((-2 : ℝ) : ℂ)) x = -2 :=
  torusH2ToCont_single_zero 3 (by norm_num) (-2) x

example (y_d : TorusHs 2 0) (ψ : C(TorusD 2, ℝ)) :
    ∃ e : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0,
      (e : TorusHs 2 2 →L[ℝ] TorusHs 2 0) = torusEllipticOp 2 (fun _ ↦ 1) 1 0 :=
  let ⟨e, he, _⟩ := casas_torus_2d (c₀ := 1) (α := 1) zero_lt_one zero_lt_one y_d ψ
  ⟨e, he⟩

example (y_d : TorusHs 3 0) (ψ : C(TorusD 3, ℝ)) :
    ∃ e : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
      (e : TorusHs 3 2 →L[ℝ] TorusHs 3 0) = torusEllipticOp 3 (fun _ ↦ 1) 1 0 :=
  let ⟨e, he, _⟩ := casas_torus_3d (c₀ := 1) (α := 1) zero_lt_one zero_lt_one y_d ψ
  ⟨e, he⟩
