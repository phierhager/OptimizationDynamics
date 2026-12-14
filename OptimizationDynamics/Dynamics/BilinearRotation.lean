/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Gradient descent-ascent and extragradient updates on the rotation game

The two update maps come from the bilinear payoff `⟪x, y⟫`. The simultaneous
step rotates and rescales, and the extragradient step uses the predicted field
at a common anchor.
-/

@[expose] public section

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of *simultaneous gradient descent-ascent* with step `η` on the bilinear game
`⟪x, y⟫` (`x` minimizes, `y` maximizes): `(x, y) ↦ (x - η y, y + η x)`. -/
def rotationGDA (η : ℝ) (z : H × H) : H × H :=
  (z.1 - η • z.2, z.2 + η • z.1)

/-- One step of *extragradient* with step `η` on the bilinear game `⟪x, y⟫`: the prediction
`(x̃, ỹ)` is one step of gradient descent-ascent, and the correction is
`(x - η ỹ, y + η x̃)`, from the same anchor `(x, y)`. -/
def rotationExtragradient (η : ℝ) (z : H × H) : H × H :=
  (z.1 - η • (rotationGDA η z).2, z.2 + η • (rotationGDA η z).1)

/-- Closed form of the extragradient step:
`(x, y) ↦ ((1 - η²) x - η y, η x + (1 - η²) y)`. -/
theorem rotationExtragradient_eq (η : ℝ) (z : H × H) :
    rotationExtragradient η z = ((1 - η ^ 2) • z.1 - η • z.2, η • z.1 + (1 - η ^ 2) • z.2) := by
  simp only [rotationExtragradient, rotationGDA, Prod.mk.injEq]
  constructor <;> module

end OptimizationDynamics
