/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.BilinearRotation
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import OptimizationDynamics.Meta.Taxonomy

/-!
# Gradient descent-ascent and extragradient on the rotation game

On the bilinear zero-sum game `f(x, y) = ⟪x, y⟫` over a real inner product space `H` (`x`
minimizes, `y` maximizes; the unique saddle point is `(0, 0)`), the game operator
`(x, y) ↦ (y, -x)` is a rotation and both classical first-order methods have exact closed forms.

* *Simultaneous gradient descent-ascent* `(x, y) ↦ (x - η y, y + η x)` multiplies
  `‖x‖² + ‖y‖²` by exactly `1 + η²` in every step, so for `η ≠ 0` it diverges from every starting
  point other than the saddle point: the discrete rotation over-rotates and spirals outward. This
  is a negative result.
* *Extragradient* (equivalently, Euclidean anchored mirror-prox: the prediction is one step of
  gradient descent-ascent and the correction uses the field at the prediction from the same anchor)
  maps `(x, y)` to `((1 - η²) x - η y, η x + (1 - η²) y)` and multiplies `‖x‖² + ‖y‖²` by exactly
  `1 - η² + η⁴`. For `|η| ≤ 1` it is nonexpansive, for `0 < |η| < 1` it converges geometrically to
  the saddle point, and at `|η| = 1` it is an exact rotation by a quarter turn.

So on one game, from one starting point and with one step size in `(0, 1)`, deleting the
correction step turns a convergent method into a divergent one. This separates the two methods on
this instance; it is not a lower bound for all single-call methods.

## Main definitions

* `rotationGDA η`: one step of simultaneous gradient descent-ascent on `⟪x, y⟫`.
* `rotationExtragradient η`: one step of extragradient on `⟪x, y⟫`.

## Main results

* `gda_rotation_energy_growth`, `gda_rotation_diverges`: the exact
  growth factor `1 + η²` and divergence of gradient descent-ascent.
* `extragradient_rotation_energy`: the exact factor `1 - η² + η⁴` of
  extragradient; `extragradient_rotation_energy_nonincrease` (nonexpansiveness),
  `extragradient_rotation_converges` (convergence to the saddle point),
  `extragradient_rotation_borderline_cycle` (the borderline step `η = 1`).

## References

* [daskalakis2018], Proposition 1, for the divergence of gradient descent-ascent on `xᵀ y`.
-/

@[expose] public section

open Filter Topology

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The identity `‖a - η b‖² + ‖b + η a‖² = (1 + η²) (‖a‖² + ‖b‖²)` behind both methods. -/
private theorem norm_sq_sub_smul_add_norm_sq_add_smul (η : ℝ) (a b : H) :
    ‖a - η • b‖ ^ 2 + ‖b + η • a‖ ^ 2 = (1 + η ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_add_sq_real, inner_smul_right, inner_smul_right,
    real_inner_comm b a]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem rotationGDA_norm_sq (η : ℝ) (z : H × H) :
    ‖(rotationGDA η z).1‖ ^ 2 + ‖(rotationGDA η z).2‖ ^ 2 =
      (1 + η ^ 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
  norm_sq_sub_smul_add_norm_sq_add_smul η z.1 z.2

private theorem rotationExtragradient_norm_sq (η : ℝ) (z : H × H) :
    ‖(rotationExtragradient η z).1‖ ^ 2 + ‖(rotationExtragradient η z).2‖ ^ 2 =
      (1 - η ^ 2 + η ^ 4) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  rw [rotationExtragradient_eq, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    RCLike.conj_to_real, real_inner_comm z.2 z.1]
  ring

omit [InnerProductSpace ℝ H] in
private theorem iterate_norm_sq {f : H × H → H × H} {c : ℝ}
    (hf : ∀ z, ‖(f z).1‖ ^ 2 + ‖(f z).2‖ ^ 2 = c * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) (z : H × H) (t : ℕ) :
    ‖(f^[t] z).1‖ ^ 2 + ‖(f^[t] z).2‖ ^ 2 = c ^ t * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ]; ring

omit [InnerProductSpace ℝ H] in
private theorem norm_sq_add_norm_sq_pos {z : H × H} (hz : z ≠ 0) : 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rcases eq_or_ne z.1 0 with h₁ | h₁
  · have h₂ : z.2 ≠ 0 := fun h₂ ↦ hz (Prod.ext h₁ h₂)
    have := norm_pos_iff.mpr h₂
    positivity
  · have := norm_pos_iff.mpr h₁
    positivity

/-! ### Gradient descent-ascent diverges -/

/-- **Gradient descent-ascent multiplies the squared norm by `1 + η²`.** On the game `⟪x, y⟫`, the
iterates of simultaneous gradient descent-ascent satisfy
`‖x t‖² + ‖y t‖² = (1 + η²)ᵗ (‖x 0‖² + ‖y 0‖²)`. For `η ≠ 0` and a nonzero initial point,
the iterates move away from the saddle point `(0, 0)` at each step.

The identity is the computation in the proof of [daskalakis2018], Proposition 1 (Appendix D.3),
there for `xᵀ y` on `ℝⁿ`; it holds verbatim in every real inner product space. -/
@[cite daskalakis2018 "Proposition 1 (proof in Appendix D.3)" (relation := generalizes),
  convergence (problem := bilinear) (algorithm := gradientDescentAscent) (mode := nonConvergence)
    (rate := "Squared distance factor (1 + η²)^t")]
theorem gda_rotation_energy_growth (η : ℝ) (z : H × H) (t : ℕ) :
    ‖((rotationGDA η)^[t] z).1‖ ^ 2 + ‖((rotationGDA η)^[t] z).2‖ ^ 2 =
      (1 + η ^ 2) ^ t * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
  iterate_norm_sq (rotationGDA_norm_sq η) z t

/-- **Gradient descent-ascent moves away from the saddle point.** For `η ≠ 0` and a starting point
other than the saddle point `(0, 0)`, the squared distance `‖x t‖² + ‖y t‖²` of the iterates of
gradient descent-ascent on `⟪x, y⟫` to the saddle point is strictly increasing. This is a negative
result ([daskalakis2018], Proposition 1, generalized from `ℝⁿ` to real inner product spaces). -/
@[cite daskalakis2018 "Proposition 1" (relation := generalizes),
  convergence (problem := bilinear) (algorithm := gradientDescentAscent) (mode := nonConvergence)]
theorem gda_rotation_moves_away_from_saddle {η : ℝ} (hη : η ≠ 0) {z : H × H} (hz : z ≠ 0) :
    StrictMono fun t ↦ ‖((rotationGDA η)^[t] z).1‖ ^ 2 + ‖((rotationGDA η)^[t] z).2‖ ^ 2 := by
  have hc := norm_sq_add_norm_sq_pos hz
  have h1 : 1 < 1 + η ^ 2 := by have := pow_pos (abs_pos.mpr hη) 2; rw [sq_abs] at this; linarith
  have e := gda_rotation_energy_growth η z
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  simp only [e]
  rw [pow_succ (1 + η ^ 2) t]
  have := pow_pos (by linarith : (0 : ℝ) < 1 + η ^ 2) t
  nlinarith [mul_pos (mul_pos this hc) (sub_pos.2 h1)]

/-- **Gradient descent-ascent diverges on the rotation game.** For `η ≠ 0` and every starting
point other than the saddle point, `‖x t‖² + ‖y t‖² → ∞` along gradient descent-ascent on
`⟪x, y⟫`. This is a negative result: [daskalakis2018], Proposition 1, generalized from `ℝⁿ` to
real inner product spaces and to every nonzero step size. -/
@[main_result, cite daskalakis2018 "Proposition 1" (relation := generalizes),
  convergence (problem := bilinear) (algorithm := gradientDescentAscent) (mode := nonConvergence)]
theorem gda_rotation_diverges {η : ℝ} (hη : η ≠ 0) {z : H × H} (hz : z ≠ 0) :
    Tendsto (fun t ↦ ‖((rotationGDA η)^[t] z).1‖ ^ 2 + ‖((rotationGDA η)^[t] z).2‖ ^ 2)
      atTop atTop := by
  have hc := norm_sq_add_norm_sq_pos hz
  have h1 : 1 < 1 + η ^ 2 := by have := pow_pos (abs_pos.mpr hη) 2; rw [sq_abs] at this; linarith
  simpa only [gda_rotation_energy_growth] using
    (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const hc

/-! ### Extragradient converges -/

/-- **Extragradient multiplies the squared norm by `1 - η² + η⁴`.** On the game `⟪x, y⟫`, the
iterates of extragradient satisfy `‖x t‖² + ‖y t‖² = (1 - η² + η⁴)ᵗ (‖x 0‖² + ‖y 0‖²)`. -/
@[folklore,
  convergence (problem := bilinear) (algorithm := extragradient) (mode := lastIterate)
    (rate := "Exact squared distance factor (1 − η² + η⁴)^t")]
theorem extragradient_rotation_energy (η : ℝ) (z : H × H) (t : ℕ) :
    ‖((rotationExtragradient η)^[t] z).1‖ ^ 2 + ‖((rotationExtragradient η)^[t] z).2‖ ^ 2 =
      (1 - η ^ 2 + η ^ 4) ^ t * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
  iterate_norm_sq (rotationExtragradient_norm_sq η) z t

private theorem factor_pos (η : ℝ) : 0 < 1 - η ^ 2 + η ^ 4 := by
  nlinarith [sq_nonneg (η ^ 2 - 1 / 2)]

/-- **Extragradient is nonexpansive on the rotation game** for `|η| ≤ 1`:
`‖x t‖² + ‖y t‖² ≤ ‖x 0‖² + ‖y 0‖²`. -/
@[folklore, convergence (problem := bilinear) (algorithm := extragradient) (mode := lastIterate)]
theorem extragradient_rotation_energy_nonincrease {η : ℝ} (hη : |η| ≤ 1) (z : H × H)
    (t : ℕ) :
    ‖((rotationExtragradient η)^[t] z).1‖ ^ 2 + ‖((rotationExtragradient η)^[t] z).2‖ ^ 2 ≤
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [extragradient_rotation_energy]
  have hη2 : η ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg η]
  have hle : 1 - η ^ 2 + η ^ 4 ≤ 1 := by nlinarith [sq_nonneg η]
  have hp : (1 - η ^ 2 + η ^ 4) ^ t ≤ 1 := pow_le_one₀ (factor_pos η).le hle
  have : 0 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
  nlinarith

/-- **Extragradient converges on the rotation game.** For `0 < |η| < 1`, the extragradient
iterates on `⟪x, y⟫` converge to the saddle point `(0, 0)` from every starting point, with
`‖x t‖² + ‖y t‖²` decaying like `(1 - η² + η⁴)ᵗ`. -/
@[main_result, folklore,
  convergence (problem := bilinear) (algorithm := extragradient) (mode := lastIterate)
    (rate := "Squared distance factor (1 − η² + η⁴)^t for 0 < |η| < 1")]
theorem extragradient_rotation_converges {η : ℝ} (hη₀ : η ≠ 0) (hη : |η| < 1) (z : H × H) :
    Tendsto (fun t ↦ (rotationExtragradient η)^[t] z) atTop (𝓝 0) := by
  have hpos : 0 < η ^ 2 := by positivity
  have hη2 : η ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg η]
  have hlt : 1 - η ^ 2 + η ^ 4 < 1 := by nlinarith
  have hsq : Tendsto (fun t ↦ ‖((rotationExtragradient η)^[t] z).1‖ ^ 2 +
      ‖((rotationExtragradient η)^[t] z).2‖ ^ 2) atTop (𝓝 0) := by
    simpa only [extragradient_rotation_energy, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (factor_pos η).le hlt).mul_const
        (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsqrt
  have h₁ := sq_nonneg ‖((rotationExtragradient η)^[t] z).1‖
  have h₂ := sq_nonneg ‖((rotationExtragradient η)^[t] z).2‖
  rw [Prod.norm_def]
  exact max_le (Real.le_sqrt_of_sq_le (by linarith)) (Real.le_sqrt_of_sq_le (by linarith))

/-- **Energy conservation at the borderline step.** At `η = 1`, the update on `⟪x, y⟫`
is the quarter turn `(x, y) ↦ (-y, x)`, by `rotationExtragradient_eq`. The initial
squared distance to the saddle is preserved along the orbit. -/
@[folklore, convergence (problem := bilinear) (algorithm := extragradient) (mode := nonConvergence)]
theorem extragradient_rotation_borderline_cycle (z : H × H) (t : ℕ) :
    ‖((rotationExtragradient 1)^[t] z).1‖ ^ 2 + ‖((rotationExtragradient 1)^[t] z).2‖ ^ 2 =
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [extragradient_rotation_energy]
  norm_num

@[deprecated (since := "2026-12-13")]
alias tendsto_rotationGDA_iterate_atTop := gda_rotation_diverges

@[deprecated (since := "2026-12-13")]
alias strictMono_rotationGDA_iterate := gda_rotation_moves_away_from_saddle

@[deprecated (since := "2026-12-13")]
alias norm_sq_add_norm_sq_rotationGDA_iterate := gda_rotation_energy_growth

@[deprecated (since := "2026-12-13")]
alias tendsto_rotationExtragradient_iterate := extragradient_rotation_converges

@[deprecated (since := "2026-12-13")]
alias norm_sq_add_norm_sq_rotationExtragradient_iterate :=
  extragradient_rotation_energy

@[deprecated (since := "2026-12-13")]
alias norm_sq_add_norm_sq_rotationExtragradient_one_iterate :=
  extragradient_rotation_borderline_cycle

@[deprecated (since := "2026-12-13")]
alias norm_sq_add_norm_sq_rotationExtragradient_iterate_le :=
  OptimizationDynamics.extragradient_rotation_energy_nonincrease

@[deprecated (since := "2026-12-13")]
alias extragradient_rotation_borderlineCycle :=
  OptimizationDynamics.extragradient_rotation_borderline_cycle

@[deprecated (since := "2026-12-13")]
alias extragradient_rotation_energyNonincrease :=
  OptimizationDynamics.extragradient_rotation_energy_nonincrease

@[deprecated (since := "2026-12-13")]
alias gda_rotation_energyGrowth := OptimizationDynamics.gda_rotation_energy_growth

@[deprecated (since := "2026-12-13")]
alias gda_rotation_movesAwayFromSaddle := OptimizationDynamics.gda_rotation_moves_away_from_saddle

end OptimizationDynamics
