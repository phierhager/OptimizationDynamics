/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Singular transport–damping

The Hamiltonian is defined as a real-valued expression. Its interpretation as
a singular PDE uses positive spatial derivatives or an explicit slope clamp.
-/

@[expose] public section

namespace OptimizationDynamics.TransportDamping

/-- The drift `A − B (z − μ) / p`, where `p` is the spatial derivative. -/
noncomputable def drift (A B μ z p : ℝ) : ℝ :=
  A - B * (z - μ) / p

/-- The Hamiltonian in `∂ₜu + H(x, u, ∂ₓu) = 0` for the transport–damping drift. -/
noncomputable def hamiltonian (A B μ : ℝ → ℝ) (x z p : ℝ) : ℝ :=
  -drift (A x) (B x) (μ x) z p

/-- The singular transport–damping Hamiltonian at a positive slope `u`. -/
noncomputable abbrev singularH (A B μ : ℝ → ℝ) (c z u : ℝ) : ℝ := -A c + B c * (z - μ c) / u

end OptimizationDynamics.TransportDamping
