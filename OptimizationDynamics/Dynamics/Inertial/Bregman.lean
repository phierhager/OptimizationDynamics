/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Bregman
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# The Bregman Lagrangian

The kinetic term uses the Bregman divergence from the position to the
velocity-extrapolated point. Under ideal scaling the Euler--Lagrange equation
is expressed by the position velocity and the derivative of the dual
coordinate of the extrapolated point.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Bregman Lagrangian of [wibisono2016] at fixed values of the three
time-dependent scalar parameters. -/
noncomputable def bregmanLagrangian (ψ : BregmanRegularizer E) (f : E → ℝ)
    (α β γ : ℝ) (x v : E) : ℝ :=
  Real.exp (α + γ) * (ψ.divergence (x + Real.exp (-α) • v) x - Real.exp β * f x)

/-- The derivative of the Bregman Lagrangian with respect to velocity is the
scaled difference of the extrapolated and current dual coordinates. -/
theorem hasFDerivAt_bregmanLagrangian_velocity
    (ψ : BregmanRegularizer E) (f : E → ℝ) (α β γ : ℝ) (x v : E)
    (hψ : HasFDerivAt ψ.potential (ψ.gradient (x + Real.exp (-α) • v))
      (x + Real.exp (-α) • v)) :
    HasFDerivAt (bregmanLagrangian ψ f α β γ x)
      (Real.exp γ • (ψ.gradient (x + Real.exp (-α) • v) - ψ.gradient x)) v := by
  let c := Real.exp (-α)
  have hc : HasFDerivAt (fun d : E ↦ c • d) (c • ContinuousLinearMap.id ℝ E) v :=
    (hasFDerivAt_id v).const_smul c
  have hp := (hψ.comp v (hc.const_add x)).sub_const (ψ.potential x)
  have hd := (ψ.gradient x).hasFDerivAt.comp v hc
  have hs := ((hp.sub hd).sub_const (Real.exp β * f x)).const_mul (Real.exp (α + γ))
  convert hs using 1
  · funext d
    simp [bregmanLagrangian, BregmanRegularizer.divergence, c]
  · ext d
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
    have hscale : Real.exp (α + γ) * c = Real.exp γ := by
      dsimp only [c]
      rw [← Real.exp_add, show α + γ + -α = γ by ring]
    rw [← hscale]
    ring

/-- The position derivative in the Bregman Lagrangian. The term
`H.flip (exp (-α) • v)` applies the derivative of the regularizer's gradient
to the velocity shift in its second slot. -/
theorem hasFDerivAt_bregmanLagrangian_position
    (ψ : BregmanRegularizer E) (f : E → ℝ) (α β γ : ℝ) (x v : E)
    {F : StrongDual ℝ E} {H : E →L[ℝ] StrongDual ℝ E}
    (hψ : ∀ z, HasFDerivAt ψ.potential (ψ.gradient z) z)
    (hf : HasFDerivAt f F x) (hH : HasFDerivAt ψ.gradient H x) :
    HasFDerivAt (fun u ↦ bregmanLagrangian ψ f α β γ u v)
      (Real.exp (α + γ) • (ψ.gradient (x + Real.exp (-α) • v) -
        ψ.gradient x - H.flip (Real.exp (-α) • v) - Real.exp β • F)) x := by
  let b := Real.exp (-α) • v
  have h₁ := (hψ (x + b)).comp x ((hasFDerivAt_id x).add_const b)
  have h₂ := hH.clm_apply (hasFDerivAt_const b x)
  have h₃ := (((h₁.sub (hψ x)).sub h₂).sub (hf.const_mul (Real.exp β))).const_mul
    (Real.exp (α + γ))
  convert h₃ using 1
  · funext u
    simp [bregmanLagrangian, BregmanRegularizer.divergence, b]
  · ext d
    simp [b]

/-- Under ideal scaling of `γ`, the dual-coordinate momentum equation implies
the Euler--Lagrange equation for the Bregman Lagrangian of [wibisono2016]. -/
@[main_result, cite wibisono2016 "Euler–Lagrange equation under ideal scaling"
  (relation := generalizes)]
theorem hasDerivAt_bregmanLagrangian_momentum
    (ψ : BregmanRegularizer E) {f : E → ℝ} {α β γ : ℝ → ℝ}
    {x v : ℝ → E} {t : ℝ} {F : StrongDual ℝ E} {H : E →L[ℝ] StrongDual ℝ E}
    (hψ : ∀ u, HasFDerivAt ψ.potential (ψ.gradient u) u)
    (hf : HasFDerivAt f F (x t)) (hH : HasFDerivAt ψ.gradient H (x t))
    (hsymm : ∀ u d, H u d = H d u) (hx : HasDerivAt x (v t) t)
    (hγ : HasDerivAt γ (Real.exp (α t)) t)
    (hm : HasDerivAt (fun s ↦ ψ.gradient (x s + Real.exp (-α s) • v s))
      (-(Real.exp (α t + β t) • F)) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (bregmanLagrangian ψ f (α s) (β s) (γ s) (x s)) (v s))
      (fderiv ℝ (fun u ↦ bregmanLagrangian ψ f (α t) (β t) (γ t) u (v t)) (x t)) t := by
  have hvel (s : ℝ) := hasFDerivAt_bregmanLagrangian_velocity ψ f
    (α s) (β s) (γ s) (x s) (v s) (hψ _)
  simp_rw [(hvel _).fderiv]
  rw [(hasFDerivAt_bregmanLagrangian_position ψ f (α t) (β t) (γ t) (x t) (v t)
    hψ hf hH).fderiv]
  have hd := hγ.exp.smul (hm.sub (hH.comp_hasDerivAt t hx))
  apply hd.congr_deriv
  ext d
  simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.flip_apply,
    smul_eq_mul, Pi.sub_apply, Function.comp_apply, map_smul]
  rw [hsymm d (v t), Real.exp_add (α t) (γ t), Real.exp_add (α t) (β t)]
  have hscale : Real.exp (α t) * Real.exp (-α t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination Real.exp (γ t) * (H (v t)) d * hscale

/-- The Bregman Lagrangian evolution in the coordinates `x` and `z`, where
`z = x + exp(-α) • x'`. The momentum equation is the ideal-scaling
Euler--Lagrange equation of [wibisono2016]. -/
structure IsBregmanLagrangianFlowOn (ψ : BregmanRegularizer E) (F : E → StrongDual ℝ E)
    (α β : ℝ → ℝ) (s : Set ℝ) (x z : ℝ → E) : Prop where
  position : ∀ t ∈ s, HasDerivWithinAt x (Real.exp (α t) • (z t - x t)) s t
  extrapolated : DifferentiableOn ℝ z s
  momentum : ∀ t ∈ s, HasDerivWithinAt (ψ.gradient ∘ z)
    (-(Real.exp (α t + β t) • F (x t))) s t

/-- The Lyapunov energy of the Bregman Lagrangian flow. -/
noncomputable def bregmanLagrangianEnergy (ψ : BregmanRegularizer E) (f : E → ℝ)
    (β : ℝ → ℝ) (x z : ℝ → E) (p : E) (t : ℝ) : ℝ :=
  ψ.divergence p (z t) + Real.exp (β t) * (f (x t) - f p)

/-- The derivative identity for the Bregman Lagrangian energy of
[wibisono2016]. Both the derivative of the extrapolated position and its
regularizer potential cancel against the gradient pairing. -/
@[main_result, cite wibisono2016 "Bregman Lagrangian energy under ideal scaling"
  (relation := exact)]
theorem IsBregmanLagrangianFlowOn.energy_dissipation
    {ψ : BregmanRegularizer E} {f : E → ℝ} {F : E → StrongDual ℝ E}
    {α β : ℝ → ℝ} {x z : ℝ → E} {s : Set ℝ}
    (h : IsBregmanLagrangianFlowOn ψ F α β s x z)
    (hψ : ∀ u, HasFDerivAt ψ.potential (ψ.gradient u) u)
    (hf : ∀ u, HasFDerivAt f (F u) u) (p : E) {t b : ℝ} (ht : t ∈ s)
    (hβ : HasDerivWithinAt β b s t) :
    HasDerivWithinAt (bregmanLagrangianEnergy ψ f β x z p)
      (Real.exp (β t) * (b * (f (x t) - f p) + Real.exp (α t) * F (x t) (p - x t))) s t := by
  have hz := (h.extrapolated t ht).hasDerivWithinAt
  have hh := (hψ (z t)).comp_hasDerivWithinAt t hz
  have hp : HasDerivWithinAt (fun u ↦ p - z u) (-(derivWithin z s t)) s t :=
    (hasDerivWithinAt_const t s p).sub hz |>.congr_deriv (zero_sub _)
  have hg := (h.momentum t ht).clm_apply hp
  have hD : HasDerivWithinAt (fun u ↦ ψ.divergence p (z u))
      (Real.exp (α t + β t) * F (x t) (p - z t)) s t := by
    unfold BregmanRegularizer.divergence
    convert ((hasDerivWithinAt_const t s (ψ.potential p)).sub hh).sub hg using 1
    · rfl
    · simp only [Function.comp_apply, neg_apply, smul_apply, smul_eq_mul, map_neg]
      ring
  have hF := ((hf (x t)).comp_hasDerivWithinAt t (h.position t ht)).sub_const (f p)
  unfold bregmanLagrangianEnergy
  convert hD.add (hβ.exp.mul hF) using 1
  · rfl
  · rw [Real.exp_add]
    simp only [Function.comp_apply, map_smul, smul_eq_mul, map_sub]
    ring

alias bregmanLagrangian_eulerLagrangeMomentum :=
  hasDerivAt_bregmanLagrangian_momentum

@[deprecated (since := "2026-12-13")]
alias IsBregmanLagrangianFlowOn.hasDerivWithinAt_energy :=
  IsBregmanLagrangianFlowOn.energy_dissipation

@[deprecated (since := "2026-12-13")]
alias IsBregmanLagrangianFlowOn.energyDissipation :=
  OptimizationDynamics.IsBregmanLagrangianFlowOn.energy_dissipation

end OptimizationDynamics
