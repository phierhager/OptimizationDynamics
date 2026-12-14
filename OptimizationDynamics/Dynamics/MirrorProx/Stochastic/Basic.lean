/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.On

/-!
# Stochastic Mirror-Prox with two oracle calls

The predictor and update use oracle answers at different query points. Both prox steps are based
at the current iterate. The two-call estimate records how the update noise and the difference of
the two oracle errors enter the change in Bregman divergence.

## References

* [juditsky2011], proof of Lemma 4(b).
-/

@[expose] public section

namespace OptimizationDynamics

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The processes `x` (iterates) and `z` (extrapolated points) follow *stochastic mirror-prox* for
the set-relative prox oracle `P`, the mean operator `F` and the step sizes `η`, with oracle errors
`ξ₁` (extrapolation call) and `ξ₂` (update call): the initial point lies in the domain of `P`,
`z t = prox_{x t} (η t • (F (x t) + ξ₁ t))` and `x (t + 1) = prox_{x t} (η t • (F (z t) + ξ₂ t))`,
for every round `t` and sample `ω`. -/
structure IsStochasticMirrorProxOn (P : ProxOracleOn E) (F : E → StrongDual ℝ E) (η : ℕ → ℝ)
    (ξ₁ ξ₂ : ℕ → Ω → StrongDual ℝ E) (x z : ℕ → Ω → E) : Prop where
  /-- The initial point is a center of the domain. -/
  mem_zero : ∀ ω, x 0 ω ∈ P.domain
  /-- The extrapolation step, with the error `ξ₁` of the first oracle call. -/
  predictor_eq : ∀ t ω, z t ω = P.prox (x t ω) (η t • (F (x t ω) + ξ₁ t ω))
  /-- The update step, anchored at `x t`, with the error `ξ₂` of the second oracle call. -/
  succ_eq : ∀ t ω, x (t + 1) ω = P.prox (x t ω) (η t • (F (z t ω) + ξ₂ t ω))

/-- *Stochastic mirror-prox* driven by random oracles `G₁, G₂ : ℕ → Ω → E → StrongDual ℝ E` (the
answers of the two oracle calls of round `t` at a query point), with step sizes `η` and a random
initial point `x₀`: `x 0 = x₀` and `x (t + 1) = prox_{x t} (η t • G₂ t (z t))` with
`z t = prox_{x t} (η t • G₁ t (x t))`. -/
def stochasticMirrorProxOn (P : ProxOracleOn E) (G₁ G₂ : ℕ → Ω → E → StrongDual ℝ E)
    (η : ℕ → ℝ) (x₀ : Ω → E) : ℕ → Ω → E
  | 0 => x₀
  | t + 1 => fun ω ↦ P.prox (stochasticMirrorProxOn P G₁ G₂ η x₀ t ω)
      (η t • G₂ t ω (P.extrapolate (G₁ t ω) (η t) (stochasticMirrorProxOn P G₁ G₂ η x₀ t ω)))

/-- The extrapolated points `z t = prox_{x t} (η t • G₁ t (x t))` of stochastic mirror-prox. -/
def stochasticMirrorProxPredictorOn (P : ProxOracleOn E) (G₁ G₂ : ℕ → Ω → E → StrongDual ℝ E)
    (η : ℕ → ℝ) (x₀ : Ω → E) (t : ℕ) (ω : Ω) : E :=
  P.extrapolate (G₁ t ω) (η t) (stochasticMirrorProxOn P G₁ G₂ η x₀ t ω)

section Recursion

variable {P : ProxOracleOn E} {G₁ G₂ : ℕ → Ω → E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ : Ω → E}

@[simp]
theorem stochasticMirrorProxOn_zero : stochasticMirrorProxOn P G₁ G₂ η x₀ 0 = x₀ := rfl

theorem stochasticMirrorProxOn_succ (t : ℕ) (ω : Ω) :
    stochasticMirrorProxOn P G₁ G₂ η x₀ (t + 1) ω =
      P.prox (stochasticMirrorProxOn P G₁ G₂ η x₀ t ω)
        (η t • G₂ t ω (stochasticMirrorProxPredictorOn P G₁ G₂ η x₀ t ω)) := rfl

/-- **The recursion satisfies the defining equations** of stochastic mirror-prox with the realized
oracle errors `ξ₁ t ω = G₁ t ω (x t ω) - F (x t ω)` and `ξ₂ t ω = G₂ t ω (z t ω) - F (z t ω)`, for
every mean operator `F`. -/
theorem isStochasticMirrorProxOn_stochasticMirrorProxOn (hx₀ : ∀ ω, x₀ ω ∈ P.domain)
    (F : E → StrongDual ℝ E) :
    IsStochasticMirrorProxOn P F η
      (fun t ω ↦ G₁ t ω (stochasticMirrorProxOn P G₁ G₂ η x₀ t ω) -
        F (stochasticMirrorProxOn P G₁ G₂ η x₀ t ω))
      (fun t ω ↦ G₂ t ω (stochasticMirrorProxPredictorOn P G₁ G₂ η x₀ t ω) -
        F (stochasticMirrorProxPredictorOn P G₁ G₂ η x₀ t ω))
      (stochasticMirrorProxOn P G₁ G₂ η x₀) (stochasticMirrorProxPredictorOn P G₁ G₂ η x₀) where
  mem_zero := hx₀
  predictor_eq t ω := by simp [stochasticMirrorProxPredictorOn, ProxOracleOn.extrapolate]
  succ_eq t ω := by simp [stochasticMirrorProxOn_succ]

/-- **Deterministic mirror-prox is the error-free case**: the iterates and extrapolated points of
`mirrorProxOn`, as constant processes, follow stochastic mirror-prox with zero errors. -/
theorem isStochasticMirrorProxOn_mirrorProxOn {F : E → StrongDual ℝ E} {x₀ : E}
    (hx₀ : x₀ ∈ P.domain) :
    IsStochasticMirrorProxOn (Ω := Ω) P F η 0 0 (fun t _ ↦ mirrorProxOn P F η x₀ t)
      (fun t _ ↦ mirrorProxPredictorOn P F η x₀ t) where
  mem_zero _ := hx₀
  predictor_eq t _ := by simp [mirrorProxPredictorOn, ProxOracleOn.extrapolate]
  succ_eq t _ := by
    simp [mirrorProxOn_succ, ProxOracleOn.mirrorProxStep, mirrorProxPredictorOn]

end Recursion

namespace IsStochasticMirrorProxOn

variable {P : ProxOracleOn E} {F : E → StrongDual ℝ E} {η : ℕ → ℝ}
  {ξ₁ ξ₂ : ℕ → Ω → StrongDual ℝ E} {x z : ℕ → Ω → E}
  (h : IsStochasticMirrorProxOn P F η ξ₁ ξ₂ x z)
include h

/-- The iterates stay in the domain. -/
theorem mem (t : ℕ) (ω : Ω) : x t ω ∈ P.domain := by
  induction t with
  | zero => exact h.mem_zero ω
  | succ t ih => rw [h.succ_eq]; exact P.prox_mem ih _

/-- The extrapolated points stay in the domain. -/
theorem predictor_mem (t : ℕ) (ω : Ω) : z t ω ∈ P.domain := by
  rw [h.predictor_eq]; exact P.prox_mem (h.mem t ω) _

theorem mem_feasible (t : ℕ) (ω : Ω) : x t ω ∈ P.feasible := P.domain_subset (h.mem t ω)

theorem predictor_mem_feasible (t : ℕ) (ω : Ω) : z t ω ∈ P.feasible :=
  P.domain_subset (h.predictor_mem t ω)

/-- **The noisy basic estimate.** For every feasible `u`,
`D(u, x⁺) ≤ D(u, x) - D(z, x) - D(x⁺, z) - η F z (z - u) + η (F x - F z) (x⁺ - z)
  + η ξ₂ (u - z) + η (ξ₁ - ξ₂) (x⁺ - z)`,
with `x = x t ω`, `z = z t ω`, `x⁺ = x (t + 1) ω`, `η = η t`, `ξᵢ = ξᵢ t ω`. The term
`η ξ₂ (u - z)` is centered when the second oracle call is conditionally unbiased given `z`; the
term `η (ξ₁ - ξ₂) (x⁺ - z)` is absorbed by `D(x⁺, z)`. -/
theorem divergence_succ_le (hP : P.FirstOrderOptimal) {u : E} (hu : u ∈ P.feasible) (t : ℕ)
    (ω : Ω) :
    P.regularizer.divergence u (x (t + 1) ω) ≤
      P.regularizer.divergence u (x t ω) - P.regularizer.divergence (z t ω) (x t ω) -
        P.regularizer.divergence (x (t + 1) ω) (z t ω) - η t * F (z t ω) (z t ω - u) +
        η t * (F (x t ω) - F (z t ω)) (x (t + 1) ω - z t ω) +
        η t * ξ₂ t ω (u - z t ω) + η t * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) := by
  have key := P.divergence_prox_prox_le hP (h.mem t ω) hu (η t • (F (x t ω) + ξ₁ t ω))
    (η t • (F (z t ω) + ξ₂ t ω))
  rw [← h.predictor_eq, ← h.succ_eq] at key
  have e : -(η t • (F (z t ω) + ξ₂ t ω)) (z t ω - u) +
      (η t • (F (x t ω) + ξ₁ t ω) - η t • (F (z t ω) + ξ₂ t ω)) (x (t + 1) ω - z t ω) =
      -(η t * F (z t ω) (z t ω - u)) + η t * (F (x t ω) - F (z t ω)) (x (t + 1) ω - z t ω) +
        η t * ξ₂ t ω (u - z t ω) + η t * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) := by
    simp only [sub_apply, smul_apply,
      add_apply, smul_eq_mul, map_sub]
    ring
  linarith

end IsStochasticMirrorProxOn

end OptimizationDynamics
