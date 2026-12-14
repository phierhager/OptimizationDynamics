/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.On
import OptimizationDynamics.Meta.Provenance

/-!
# The mirror-prox method

Let `P` be a Bregman prox oracle on a real normed space `E`, with feasible set `X`, regularizer
`ψ`, Bregman divergence `D` and prox map `prox x g ∈ argmin_{u ∈ X} (g u + D(u, x))`, and let
`F : E → StrongDual ℝ E` be an operator. *Mirror-prox* ([nemirovski2004]) with step sizes `η t`
alternates an *extrapolation* (predictor) step and an *update* (corrector) step, both anchored at
the current iterate `x t`:

* `z t = prox_{x t} (η t • F (x t))`,
* `x (t + 1) = prox_{x t} (η t • F (z t))`.

With the Euclidean regularizer on a Hilbert space it is the projected extragradient method of
[korpelevich1976] (`OptimizationDynamics.Dynamics.MirrorProx.Extragradient`).

## Main definitions

* `ProxOracle.extrapolate P F η x`: the extrapolation step `prox_x (η • F x)`.
* `ProxOracle.mirrorProxStep P F η x`: one mirror-prox step `prox_x (η • F (extrapolate x))`.
* `mirrorProx P F η x₀ t`: the iterates `x t`, an explicit recursion from `x₀`.
* `mirrorProxPredictor P F η x₀ t`: the extrapolated points `z t`.
* `mirrorProxAverage P F η x₀ T`: the `η`-weighted average of `z 0, …, z (T - 1)`, the ergodic
  output of the method.

## Main results

* `ProxOracle.extrapolate_inequality`, `ProxOracle.mirrorProxStep_inequality`: the three-point
  prox inequalities of the two half-steps.
* `ProxOracle.divergence_mirrorProxStep_le`: the basic estimate of the method,
  `D(u, x⁺) ≤ D(u, x) - D(z, x) - D(x⁺, z) - η F z (z - u) + η (F x - F z) (x⁺ - z)` for every
  feasible `u` ([cohen2021], proof of Proposition 1 in arXiv v2).
* `eq_mirrorProx_of_forall`: every sequence following the mirror-prox recursion is the mirror-prox
  sequence of its initial point.
* `mirrorProxOn_toOn`: mirror-prox for a global oracle is set-relative mirror-prox
  (`OptimizationDynamics.Dynamics.MirrorProx.On`) for `ProxOracle.toOn`. That module proves the
  estimates above.

## References

* [cohen2021], Proposition 1 in arXiv v2, for the one-step estimate
* [nemirovski2004] and [korpelevich1976] for the history of mirror-prox and extragradient
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ProxOracle

variable (P : ProxOracle E) (F : E → StrongDual ℝ E) (η : ℝ)

/-- The *extrapolation* (predictor) step of mirror-prox: `prox_x (η • F x)`. -/
def extrapolate (x : E) : E :=
  P.prox x (η • F x)

/-- One *mirror-prox step* from `x`: the update `prox_x (η • F z)` anchored at `x`, with the
operator evaluated at the extrapolated point `z = prox_x (η • F x)`. -/
def mirrorProxStep (x : E) : E :=
  P.prox x (η • F (P.extrapolate F η x))

variable {P F η} {x u : E}

theorem extrapolate_mem (hx : x ∈ P.feasible) : P.extrapolate F η x ∈ P.feasible :=
  P.prox_mem hx _

theorem mirrorProxStep_mem (hx : x ∈ P.feasible) : P.mirrorProxStep F η x ∈ P.feasible :=
  P.prox_mem hx _

/-- The three-point inequality of the extrapolation step `z = prox_x (η F x)`:
`η F x (z - u) ≤ D(u, x) - D(u, z) - D(z, x)` for feasible `u`. -/
theorem extrapolate_inequality (hP : P.FirstOrderOptimal) (hx : x ∈ P.feasible)
    (hu : u ∈ P.feasible) :
    η * F x (P.extrapolate F η x - u) ≤
      P.regularizer.divergence u x - P.regularizer.divergence u (P.extrapolate F η x) -
        P.regularizer.divergence (P.extrapolate F η x) x :=
  ProxOracleOn.extrapolate_inequality (P := P.toOn) hP.toOn hx hu

/-- The three-point inequality of the update step `x⁺ = prox_x (η F z)`:
`η F z (x⁺ - u) ≤ D(u, x) - D(u, x⁺) - D(x⁺, x)` for feasible `u`. -/
theorem mirrorProxStep_inequality (hP : P.FirstOrderOptimal) (hx : x ∈ P.feasible)
    (hu : u ∈ P.feasible) :
    η * F (P.extrapolate F η x) (P.mirrorProxStep F η x - u) ≤
      P.regularizer.divergence u x - P.regularizer.divergence u (P.mirrorProxStep F η x) -
        P.regularizer.divergence (P.mirrorProxStep F η x) x :=
  ProxOracleOn.mirrorProxStep_inequality (P := P.toOn) hP.toOn hx hu

/-- **The basic mirror-prox estimate.** For a feasible `x`, with `z = extrapolate x` and
`x⁺ = mirrorProxStep x`, and every feasible `u`,
`D(u, x⁺) ≤ D(u, x) - D(z, x) - D(x⁺, z) - η F z (z - u) + η (F x - F z) (x⁺ - z)`.
It is the sum of the two three-point inequalities, the extrapolation one tested at `x⁺`
([cohen2021], proof of Proposition 1 in arXiv v2). -/
@[main_result, cite cohen2021 "Proposition 1, inequalities (3)–(4) (arXiv v2)"
  (relation := generalizes)]
theorem divergence_mirrorProxStep_le (hP : P.FirstOrderOptimal) (hx : x ∈ P.feasible)
    (hu : u ∈ P.feasible) :
    P.regularizer.divergence u (P.mirrorProxStep F η x) ≤
      P.regularizer.divergence u x - P.regularizer.divergence (P.extrapolate F η x) x -
        P.regularizer.divergence (P.mirrorProxStep F η x) (P.extrapolate F η x) -
        η * F (P.extrapolate F η x) (P.extrapolate F η x - u) +
        η * (F x - F (P.extrapolate F η x))
          (P.mirrorProxStep F η x - P.extrapolate F η x) :=
  ProxOracleOn.divergence_mirrorProxStep_le (P := P.toOn) hP.toOn hx hu

end ProxOracle

/-- The *mirror-prox iterates* `x t` with step sizes `η t` from the initial point `x₀`:
`x 0 = x₀` and `x (t + 1) = prox_{x t} (η t • F (z t))` with `z t = prox_{x t} (η t • F (x t))`. -/
def mirrorProx (P : ProxOracle E) (F : E → StrongDual ℝ E) (η : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => P.mirrorProxStep F (η t) (mirrorProx P F η x₀ t)

/-- The *extrapolated points* (predictors) `z t = prox_{x t} (η t • F (x t))` of mirror-prox, at
which the operator is evaluated for the update. -/
def mirrorProxPredictor (P : ProxOracle E) (F : E → StrongDual ℝ E) (η : ℕ → ℝ) (x₀ : E)
    (t : ℕ) : E :=
  P.extrapolate F (η t) (mirrorProx P F η x₀ t)

/-- The *ergodic average* of mirror-prox after `T` steps: the `η`-weighted average
`(∑_{t < T} η t)⁻¹ ∑_{t < T} η t z t` of the extrapolated points. -/
noncomputable def mirrorProxAverage (P : ProxOracle E) (F : E → StrongDual ℝ E) (η : ℕ → ℝ) (x₀ : E)
    (T : ℕ) : E :=
  (range T).centerMass η (mirrorProxPredictor P F η x₀)

variable {P : ProxOracle E} {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ : E}

@[simp]
theorem mirrorProx_zero : mirrorProx P F η x₀ 0 = x₀ := rfl

theorem mirrorProx_succ (t : ℕ) :
    mirrorProx P F η x₀ (t + 1) = P.mirrorProxStep F (η t) (mirrorProx P F η x₀ t) := rfl

theorem mirrorProx_succ_eq_prox (t : ℕ) :
    mirrorProx P F η x₀ (t + 1) =
      P.prox (mirrorProx P F η x₀ t) (η t • F (mirrorProxPredictor P F η x₀ t)) := rfl

theorem mirrorProxPredictor_eq_prox (t : ℕ) :
    mirrorProxPredictor P F η x₀ t =
      P.prox (mirrorProx P F η x₀ t) (η t • F (mirrorProx P F η x₀ t)) := rfl

/-- The mirror-prox iterates from a feasible point are feasible. -/
theorem mirrorProx_mem (hx₀ : x₀ ∈ P.feasible) : ∀ t, mirrorProx P F η x₀ t ∈ P.feasible
  | 0 => hx₀
  | t + 1 => ProxOracle.mirrorProxStep_mem (mirrorProx_mem hx₀ t)

/-- The extrapolated points of mirror-prox from a feasible point are feasible. -/
theorem mirrorProxPredictor_mem (hx₀ : x₀ ∈ P.feasible) (t : ℕ) :
    mirrorProxPredictor P F η x₀ t ∈ P.feasible :=
  ProxOracle.extrapolate_mem (mirrorProx_mem hx₀ t)

/-- The ergodic average lies in the feasible set if the latter is convex, the weights are
nonnegative and their sum is positive. -/
theorem mirrorProxAverage_mem (hconv : Convex ℝ P.feasible) (hx₀ : x₀ ∈ P.feasible)
    (hη : ∀ t, 0 ≤ η t) {T : ℕ} (hT : 0 < ∑ t ∈ range T, η t) :
    mirrorProxAverage P F η x₀ T ∈ P.feasible :=
  hconv.centerMass_mem (fun t _ ↦ hη t) hT fun t _ ↦ mirrorProxPredictor_mem hx₀ t

/-- The ergodic average minus a point is the average of the differences. -/
theorem mirrorProxAverage_sub {T : ℕ} (hT : ∑ t ∈ range T, η t ≠ 0) (u : E) :
    mirrorProxAverage P F η x₀ T - u =
      (∑ t ∈ range T, η t)⁻¹ • ∑ t ∈ range T, η t • (mirrorProxPredictor P F η x₀ t - u) := by
  simp only [mirrorProxAverage, Finset.centerMass, smul_sub, sum_sub_distrib, ← sum_smul,
    smul_smul, inv_mul_cancel₀ hT, one_smul]

/-- **Uniqueness of mirror-prox orbits.** A sequence following the mirror-prox recursion is the
mirror-prox sequence of its initial point. -/
theorem eq_mirrorProx_of_forall {x : ℕ → E}
    (h : ∀ t, x (t + 1) = P.mirrorProxStep F (η t) (x t)) : x = mirrorProx P F η (x 0) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [h t, ih, mirrorProx_succ]

/-! ### Global oracles as set-relative oracles -/

@[simp]
theorem ProxOracle.toOn_extrapolate (x : E) (r : ℝ) :
    P.toOn.extrapolate F r x = P.extrapolate F r x := rfl

@[simp]
theorem ProxOracle.toOn_mirrorProxStep (x : E) (r : ℝ) :
    P.toOn.mirrorProxStep F r x = P.mirrorProxStep F r x := rfl

/-- Mirror-prox for a global oracle is set-relative mirror-prox for `P.toOn`. -/
@[simp]
theorem mirrorProxOn_toOn : mirrorProxOn P.toOn F η x₀ = mirrorProx P F η x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [mirrorProxOn_succ, ih]; rfl

@[simp]
theorem mirrorProxPredictorOn_toOn :
    mirrorProxPredictorOn P.toOn F η x₀ = mirrorProxPredictor P F η x₀ := by
  funext t
  rw [mirrorProxPredictorOn, mirrorProxOn_toOn]
  rfl

@[simp]
theorem mirrorProxAverageOn_toOn :
    mirrorProxAverageOn P.toOn F η x₀ = mirrorProxAverage P F η x₀ := by
  funext T
  rw [mirrorProxAverageOn, mirrorProxPredictorOn_toOn]
  rfl

/-- The basic mirror-prox estimate along the iterates: for every feasible `u`,
`D(u, x (t + 1)) ≤ D(u, x t) - D(z t, x t) - D(x (t + 1), z t) - η t F (z t) (z t - u)
  + η t (F (x t) - F (z t)) (x (t + 1) - z t)`. -/
theorem divergence_mirrorProx_succ_le (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.feasible)
    {u : E} (hu : u ∈ P.feasible) (t : ℕ) :
    P.regularizer.divergence u (mirrorProx P F η x₀ (t + 1)) ≤
      P.regularizer.divergence u (mirrorProx P F η x₀ t) -
        P.regularizer.divergence (mirrorProxPredictor P F η x₀ t) (mirrorProx P F η x₀ t) -
        P.regularizer.divergence (mirrorProx P F η x₀ (t + 1)) (mirrorProxPredictor P F η x₀ t) -
        η t * F (mirrorProxPredictor P F η x₀ t) (mirrorProxPredictor P F η x₀ t - u) +
        η t * (F (mirrorProx P F η x₀ t) - F (mirrorProxPredictor P F η x₀ t))
          (mirrorProx P F η x₀ (t + 1) - mirrorProxPredictor P F η x₀ t) :=
  ProxOracle.divergence_mirrorProxStep_le hP (mirrorProx_mem hx₀ t) hu

end OptimizationDynamics
