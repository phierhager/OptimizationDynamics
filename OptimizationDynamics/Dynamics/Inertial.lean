/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Feedback
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance

/-!
# Inertial gradient systems and heavy-ball

The first-order phase-space system for position and velocity gives the kinetic
plus potential energy identity. Its semi-implicit Euler step is exactly the
heavy-ball recurrence after encoding velocity by consecutive positions.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Position and velocity solve the second-order gradient equation on the time domain. -/
structure IsInertialGradientFlowOn (F : H → H) (c : ℝ → ℝ) (s : Set ℝ)
    (x v : ℝ → H) : Prop where
  position : ∀ t ∈ s, HasDerivWithinAt x (v t) s t
  velocity : ∀ t ∈ s, HasDerivWithinAt v (-(c t • v t) - F (x t)) s t

/-- Kinetic plus potential energy along a damped gradient trajectory has dissipation
    c(t) times the squared speed. This is the heavy-ball energy of [alvarez2000]. -/
@[main_result, cite alvarez2000 "Equation (1) and the associated energy" (relation := exact)]
theorem IsInertialGradientFlowOn.energy_dissipation
    {F : H → H} {c : ℝ → ℝ} {s : Set ℝ} {x v : ℝ → H}
    (h : IsInertialGradientFlowOn F c s x v) {f : H → ℝ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun a ↦ f (x a) + ‖v a‖ ^ 2 / 2) (-(c t * ‖v t‖ ^ 2)) s t := by
  have hp := (hf (x t)).comp_hasDerivWithinAt t (h.position t ht)
  have hk := (h.velocity t ht).norm_sq.div_const 2
  have he : HasDerivWithinAt (fun a ↦ f (x a) + ‖v a‖ ^ 2 / 2)
      (⟪F (x t), v t⟫_ℝ + (2 * ⟪v t, -(c t • v t) - F (x t)⟫_ℝ) / 2) s t := hp.add hk
  convert he using 1
  simp only [inner_sub_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (F (x t)) (v t)]
  ring

/-- A semi-implicit Euler step updates velocity using the old position, then
updates position using the new velocity. -/
def heavyBallEuler (F : H → H) (h c : ℝ) (p : H × H) : H × H :=
  let v' := (1 - h * c) • p.2 - h • F p.1
  (p.1 + h • v', v')

/-- The velocity corresponding to the two consecutive positions of a momentum state. -/
noncomputable def momentumPhase (h : ℝ) (p : H × H) : H × H :=
  (p.1, h⁻¹ • (p.1 - p.2))

/-- The semi-implicit discretization of the heavy-ball equation with step h has momentum
    1 - h c and gradient stepsize h² in the recurrence of [polyak1964]. -/
@[main_result, cite polyak1964 "Heavy-ball iteration" (relation := specializes)]
theorem momentumPhase_semiconj_heavyBallEuler (F : H → H) {h : ℝ} (hh : h ≠ 0) (c : ℝ) :
    Function.Semiconj (momentumPhase h) ((momentumPlant H (h ^ 2) (1 - h * c) 0).step F)
      (heavyBallEuler F h c) := by
  intro p
  let β := 1 - h * c
  rw [momentumPlant_step]
  simp only [zero_smul, add_zero, momentumPhase, heavyBallEuler]
  apply Prod.ext
  · have hc : h * β * h⁻¹ = β := by field_simp
    change p.1 + β • (p.1 - p.2) - h ^ 2 • F p.1 =
      p.1 + h • (β • (h⁻¹ • (p.1 - p.2)) - h • F p.1)
    rw [show h • (β • (h⁻¹ • (p.1 - p.2)) - h • F p.1) =
      β • (p.1 - p.2) - h ^ 2 • F p.1 by
        rw [smul_sub, smul_smul, smul_smul, smul_smul, hc, ← pow_two]]
    abel
  · have hc : h⁻¹ * h ^ 2 = h := by field_simp
    change h⁻¹ • (p.1 + β • (p.1 - p.2) - h ^ 2 • F p.1 - p.1) =
      β • (h⁻¹ • (p.1 - p.2)) - h • F p.1
    rw [show p.1 + β • (p.1 - p.2) - h ^ 2 • F p.1 - p.1 =
      β • (p.1 - p.2) - h ^ 2 • F p.1 by abel,
      smul_sub, smul_smul, smul_smul, smul_smul, hc, mul_comm h⁻¹ β]

/-- The extrapolation of [su2016] at step `k`. At `k = 0` the previous and
current positions agree, so the first step uses zero extrapolation. -/
noncomputable def nesterovMomentum (k : ℕ) : ℝ := max 0 (((k : ℝ) - 1) / ((k : ℝ) + 2))

theorem nesterovMomentum_nonneg (k : ℕ) : 0 ≤ nesterovMomentum k := le_max_left _ _

theorem nesterovMomentum_le_one (k : ℕ) : nesterovMomentum k ≤ 1 :=
  max_le zero_le_one ((div_le_one (by positivity)).mpr (by linarith))

/-- A Nesterov step in position and finite-difference velocity coordinates.
The gradient is evaluated at the extrapolated point. -/
noncomputable def nesterovPhaseStep (F : H → H) (h : ℝ) (k : ℕ) (p : H × H) : H × H :=
  let b := nesterovMomentum k
  let v' := b • p.2 - h • F (p.1 + (h * b) • p.2)
  (p.1 + h • v', v')

/-- In the difference-velocity coordinates the actual Nesterov update of
[su2016] is `nesterovPhaseStep`, with gradient stepsize `h²`. -/
@[main_result, cite su2016 "Equation (2), Nesterov's accelerated gradient method"
  (relation := exact)]
theorem momentumPhase_semiconj_nesterovPhaseStep (F : H → H) {h : ℝ} (hh : h ≠ 0) (k : ℕ) :
    Function.Semiconj (momentumPhase h)
      ((momentumPlant H (h ^ 2) (nesterovMomentum k) (nesterovMomentum k)).step F)
      (nesterovPhaseStep F h k) := by
  intro p
  rw [momentumPlant_step]
  let b := nesterovMomentum k
  let Y := p.1 + b • (p.1 - p.2)
  have hb : (h * b) * h⁻¹ = b := by field_simp
  have he : p.1 + (h * b) • (h⁻¹ • (p.1 - p.2)) = Y := by rw [smul_smul, hb]
  change (p.1 + b • (p.1 - p.2) - h ^ 2 • F Y,
      h⁻¹ • (p.1 + b • (p.1 - p.2) - h ^ 2 • F Y - p.1)) =
    (p.1 + h • (b • (h⁻¹ • (p.1 - p.2)) - h • F (p.1 + (h * b) • (h⁻¹ • (p.1 - p.2)))),
      b • (h⁻¹ • (p.1 - p.2)) - h • F (p.1 + (h * b) • (h⁻¹ • (p.1 - p.2))))
  rw [he]
  have hh' : h⁻¹ * h ^ 2 = h := by field_simp
  congr 1
  · rw [show h • (b • (h⁻¹ • (p.1 - p.2)) - h • F Y) =
        b • (p.1 - p.2) - h ^ 2 • F Y by
      rw [smul_sub, smul_smul b, smul_smul h, smul_smul h, ← mul_assoc h b, hb, ← pow_two]]
    abel
  · rw [show p.1 + b • (p.1 - p.2) - h ^ 2 • F Y - p.1 =
      b • (p.1 - p.2) - h ^ 2 • F Y by abel,
      smul_sub, smul_smul, smul_smul, smul_smul, hh', mul_comm h⁻¹ b]

/-- Nesterov's phase trajectory, initialized at rest. -/
noncomputable def nesterovPhase (F : H → H) (h : ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, 0)
  | k + 1 => nesterovPhaseStep F h k (nesterovPhase F h x₀ k)

@[simp]
theorem nesterovPhase_zero (F : H → H) (h : ℝ) (x₀ : H) :
    nesterovPhase F h x₀ 0 = (x₀, 0) := by simp [nesterovPhase]

/-- In the Su–Boyd–Candès equation, the momentum t³v solves the Euler–Lagrange equation
for the quadratic Bregman Lagrangian with time weight t³. See [wibisono2016]. -/
@[main_result, cite wibisono2016 "Section 2, polynomial family and Euclidean example"
  (relation := specializes)]
theorem IsInertialGradientFlowOn.acceleratedFlow_eulerLagrangeMomentum
    {F : H → H} {x v : ℝ → H} (h : IsInertialGradientFlowOn F (fun t ↦ 3 / t) (Ioi 0) x v)
    {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun s ↦ s ^ 3 • v s) (-(t ^ 3 • F (x t))) (Ioi 0) t := by
  have hp := ((hasDerivAt_id' t).pow 3).hasDerivWithinAt (s := Ioi 0)
  have hd : HasDerivWithinAt (fun s ↦ s ^ 3 • v s)
      (t ^ 3 • (-((3 / t) • v t) - F (x t)) + (3 * t ^ 2 * 1) • v t) (Ioi 0) t :=
    hp.smul (h.velocity t ht)
  convert hd using 1
  have hc : t ^ 3 * (3 / t) = 3 * t ^ 2 := by field_simp
  simp only [smul_sub, smul_neg, smul_smul, hc, mul_one]
  abel

@[deprecated (since := "2026-12-13")]
alias IsInertialGradientFlowOn.hasDerivWithinAt_energy :=
  IsInertialGradientFlowOn.energy_dissipation

@[deprecated (since := "2026-12-13")]
alias IsInertialGradientFlowOn.hasDerivWithinAt_cubic_momentum :=
  OptimizationDynamics.IsInertialGradientFlowOn.acceleratedFlow_eulerLagrangeMomentum

@[deprecated (since := "2026-12-13")]
alias IsInertialGradientFlowOn.energyDissipation :=
  OptimizationDynamics.IsInertialGradientFlowOn.energy_dissipation

end OptimizationDynamics
