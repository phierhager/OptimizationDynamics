/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.On
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Linear convergence of Mirror-Prox

A relative strong Minty inequality gives dissipation in the Bregman divergence. If the predictor
retains enough of the current divergence up to an absorbable error, the one-step contraction
iterates to a geometric bound. The set-relative prox oracle allows the comparison point to lie
on the boundary of the regularizer's gradient domain.

## References

* [cohen2021], Proposition 3 (Appendix D.1).
-/

public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ProxOracleOn E}
  {F : E → StrongDual ℝ E} {η a b μ C δ : ℝ} {x₀ z : E}

/-- **Geometric last-iterate bound of set-relative Mirror-Prox.** Suppose `F` is relatively
Lipschitz and `μ D(z, y) ≤ F y (y - z)` for admissible `y`. If the predictor `p t` retains
`D(z, p t) ≥ (1 - δ) D(z, x t) - C D(p t, x t)` and the one-step error is absorbable, then
`D(z, x n) ≤ (1 - η μ (1 - δ)) ^ n D(z, x₀)`. This is a linear rate when the factor is below one.
The setting differs from [cohen2021], Proposition 3, by using a one-point inequality and
set-relative proximal geometry with an explicit predictor stability bound. -/
@[main_result, cite cohen2021 "Proposition 3 (Appendix D.1)" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := mirrorProx) (mode := lastIterate)
    (rate := "Geometric when 1 - η μ (1 - δ) < 1")]
theorem mirrorProxOn_last_iterate_bregman_rate_of_strong_minty (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain)
    (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain) (hz : z ∈ P.feasible)
    (hμ : ∀ y ∈ P.domain, μ * P.regularizer.divergence z y ≤ F y (y - z)) (hμ0 : 0 ≤ μ)
    (hstab : ∀ t, (1 - δ) * P.regularizer.divergence z (mirrorProxOn P F (fun _ ↦ η) x₀ t) -
        C * P.regularizer.divergence (mirrorProxPredictorOn P F (fun _ ↦ η) x₀ t)
          (mirrorProxOn P F (fun _ ↦ η) x₀ t) ≤
      P.regularizer.divergence z (mirrorProxPredictorOn P F (fun _ ↦ η) x₀ t))
    (hη : 0 ≤ η) (hb : η * b ≤ 1) (habsorb : η * μ * C ≤ 1 - η * a)
    (hfactor : 0 ≤ 1 - η * μ * (1 - δ)) (n : ℕ) :
    P.regularizer.divergence z (mirrorProxOn P F (fun _ ↦ η) x₀ n) ≤
      (1 - η * μ * (1 - δ)) ^ n * P.regularizer.divergence z x₀ := by
  simpa using le_pow_mul_of_le_mul (u := fun t ↦ P.regularizer.divergence z
    (mirrorProxOn P F (fun _ ↦ η) x₀ t)) hfactor (fun t ↦
      divergence_mirrorProxOn_succ_le_mul (η := fun _ ↦ η) hP hx₀ hF hz hμ hη hμ0 hb
        habsorb (hstab t)) n

@[deprecated (since := "2026-12-13")]
alias divergence_mirrorProxOn_le_pow :=
  OptimizationDynamics.mirrorProxOn_last_iterate_bregman_rate_of_strong_minty

@[deprecated (since := "2026-12-13")]
alias mirrorProxOn_lastIterateBregmanRate_of_strongMinty :=
  OptimizationDynamics.mirrorProxOn_last_iterate_bregman_rate_of_strong_minty

end OptimizationDynamics
