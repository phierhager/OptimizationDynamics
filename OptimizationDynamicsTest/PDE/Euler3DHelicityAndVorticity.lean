/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.Euler3DHelicityAndVorticity

/-!
# Tests for 3D Euler/Navier–Stokes Helicity & Exact ABC–Beltrami Solutions

Concrete verification:
1. Full 3D nonlinear Navier–Stokes ABC solution `(A, B, C) = (1, 2, 3), ν = 1/2`:
   exact incompressibility, exact PDE, and exact helicity `e^{-t} ‖u_{1,2,3}(x)‖²`!
2. Inviscid 3D Euler (`ν = 0`): exact **constant positive helicity** at `x = 0`
   (`u_{1,2,3}(0) = (3, 1, 2)` ⇒ **`u · ω = 14 > 0`** for ALL `t ∈ ℝ`)!
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.Parabolic.Euler3DHelicityAndVorticity

open OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
open OptimizationDynamics.PDE.Parabolic.Euler3DHelicityAndVorticity

/-- Full 3D nonlinear Navier–Stokes solution for `(A, B, C) = (1, 2, 3), ν = 1/2`! -/
theorem abc123_viscous_ns_exact (t : ℝ) (x : Vec3) :
    div3 (abcNSFlow 1 2 3 (1 / 2) t) x = 0 ∧
    dot3 (abcNSFlow 1 2 3 (1 / 2) t x) (curl3 (abcNSFlow 1 2 3 (1 / 2) t) x) =
      Real.exp (-t) * normSq3 (abcParamFlow 1 2 3 x) := by
  have h := abcNS_exact_solution 1 2 3 (1 / 2) t x
  refine ⟨h.1, ?_⟩
  have heq : -2 * (1 / 2 : ℝ) * t = -t := by ring
  simpa [heq] using h.2.2

/-- Exact inviscid 3D Euler (`ν = 0`) solution with **constant strictly positive helicity `14`**
at `x = 0` for ALL `t ∈ ℝ`! -/
theorem abc123_euler_constant_helicity (t : ℝ) :
    dot3 (abcNSFlow 1 2 3 0 t 0) (curl3 (abcNSFlow 1 2 3 0 t) 0) = 14 := by
  have h := (abcNS_exact_solution 1 2 3 0 t 0).2.2
  rw [h]
  simp [abcParamFlow, normSq3, dot3]
  norm_num

/-- Exact **integral helicity conservation** for inviscid 3D Euler ABC flow `(1, 2, 3)` on
`[0, 2π]³`: `ℋ(t) = 112 π³ > 0` for ALL `t ∈ ℝ`! -/
theorem abc123_torus_euler_constant_helicity (t : ℝ) :
    helicityTorus (2 * Real.pi) (abcNSFlow 1 2 3 0 t) = 112 * Real.pi ^ 3 ∧
    0 < helicityTorus (2 * Real.pi) (abcNSFlow 1 2 3 0 t) := by
  have h := abcNS_torus_helicity_exact 1 2 3 0 t
  have heq : helicityTorus (2 * Real.pi) (abcNSFlow 1 2 3 0 t) = 112 * Real.pi ^ 3 := by
    rw [h]; norm_num; ring
  exact ⟨heq, by rw [heq]; positivity⟩

/-- Exact **integral helicity decay** for viscous 3D Navier–Stokes ABC flow `(1, 2, 3), ν = 1/2`
on `[0, 2π]³`: `ℋ(t) = e^{-t} · 112 π³` for ALL `t ∈ ℝ`! -/
theorem abc123_torus_viscous_helicity (t : ℝ) :
    helicityTorus (2 * Real.pi) (abcNSFlow 1 2 3 (1 / 2) t) =
      Real.exp (-t) * (112 * Real.pi ^ 3) := by
  rw [abcNS_torus_helicity_exact]
  have heq : -2 * (1 / 2 : ℝ) * t = -t := by ring
  rw [heq]; ring

end OptimizationDynamics.Test.PDE.Parabolic.Euler3DHelicityAndVorticity
