/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Basic
import OptimizationDynamics.Sequences.Descent
public import OptimizationDynamics.Operator.RelativeLipschitz

/-!
# Mirror-prox with set-relative prox oracles

Legendre-type regularizers such as the negative entropy on the simplex have a gradient only on a
domain (the relative interior), so their prox oracles are `ProxOracleOn`s: centers stay in the
domain, test points range over the feasible set. This file develops mirror-prox for such
oracles: the iteration, the basic estimate, relative Lipschitzness, the descent inequality, the
regret bound, Bregman–Fejér monotonicity at Minty solutions, and the one-step contraction. The
results for global oracles (`ProxOracle`) are the case `ProxOracle.toOn`
(`OptimizationDynamics.Dynamics.MirrorProx.Basic`), and the entropic oracle `entropicProxOracle`
gives mirror-prox with multiplicative weights on the simplex.

## Main definitions

* `ProxOracleOn.extrapolate`, `ProxOracleOn.mirrorProxStep`: the two half-steps.
* `mirrorProxOn P F η x₀`, `mirrorProxPredictorOn`, `mirrorProxAverageOn`: iterates, extrapolated
  points and their `η`-weighted average.

## Main results

* `ProxOracleOn.divergence_mirrorProxStep_le`: the basic estimate of mirror-prox.
* `mirrorProxOn_descent`, `mul_apply_mirrorProxPredictorOn_le`: descent and per-step regret.
* `mirrorProxOn_descent_of_isMintySolution`, `antitone_divergence_mirrorProxOn`,
  `exists_tendsto_divergence_mirrorProxOn`, `sum_movement_add_divergence_mirrorProxOn_le`:
  Bregman–Fejér monotonicity and the telescoped movement bound at Minty solutions.
* `divergence_mirrorProxOn_succ_le_mul`: the one-step contraction under strong variational
  stability relative to `ψ` and prox stability.
-/

@[expose] public section

open Filter Finset Topology

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The iteration -/

namespace ProxOracleOn

variable (P : ProxOracleOn E) (F : E → StrongDual ℝ E) (η : ℝ)

/-- The extrapolation step `prox_x (η • F x)` of a set-relative prox oracle. -/
def extrapolate (x : E) : E :=
  P.prox x (η • F x)

/-- One mirror-prox step `prox_x (η • F (prox_x (η • F x)))` of a set-relative prox oracle. -/
def mirrorProxStep (x : E) : E :=
  P.prox x (η • F (P.extrapolate F η x))

variable {P F η} {x u : E}

theorem extrapolate_mem (hx : x ∈ P.domain) : P.extrapolate F η x ∈ P.domain :=
  P.prox_mem hx _

theorem mirrorProxStep_mem (hx : x ∈ P.domain) : P.mirrorProxStep F η x ∈ P.domain :=
  P.prox_mem hx _

/-- The three-point inequality of the extrapolation step `z = prox_x (η F x)`. -/
theorem extrapolate_inequality (hP : P.FirstOrderOptimal) (hx : x ∈ P.domain)
    (hu : u ∈ P.feasible) :
    η * F x (P.extrapolate F η x - u) ≤
      P.regularizer.divergence u x - P.regularizer.divergence u (P.extrapolate F η x) -
        P.regularizer.divergence (P.extrapolate F η x) x := by
  simpa [extrapolate] using P.prox_inequality hP hx hu (η • F x)

/-- The three-point inequality of the update step `x⁺ = prox_x (η F z)`. -/
theorem mirrorProxStep_inequality (hP : P.FirstOrderOptimal) (hx : x ∈ P.domain)
    (hu : u ∈ P.feasible) :
    η * F (P.extrapolate F η x) (P.mirrorProxStep F η x - u) ≤
      P.regularizer.divergence u x - P.regularizer.divergence u (P.mirrorProxStep F η x) -
        P.regularizer.divergence (P.mirrorProxStep F η x) x := by
  simpa [mirrorProxStep] using P.prox_inequality hP hx hu (η • F (P.extrapolate F η x))

/-- **The basic mirror-prox estimate** for set-relative oracles: for a center `x` of the domain,
`z = extrapolate x`, `x⁺ = mirrorProxStep x` and every feasible `u`,
`D(u, x⁺) ≤ D(u, x) - D(z, x) - D(x⁺, z) - η F z (z - u) + η (F x - F z) (x⁺ - z)`
([cohen2021], proof of Proposition 1). -/
theorem divergence_mirrorProxStep_le (hP : P.FirstOrderOptimal) (hx : x ∈ P.domain)
    (hu : u ∈ P.feasible) :
    P.regularizer.divergence u (P.mirrorProxStep F η x) ≤
      P.regularizer.divergence u x - P.regularizer.divergence (P.extrapolate F η x) x -
        P.regularizer.divergence (P.mirrorProxStep F η x) (P.extrapolate F η x) -
        η * F (P.extrapolate F η x) (P.extrapolate F η x - u) +
        η * (F x - F (P.extrapolate F η x))
          (P.mirrorProxStep F η x - P.extrapolate F η x) := by
  have h₁ := extrapolate_inequality (F := F) (η := η) hP hx
    (P.domain_subset (mirrorProxStep_mem (F := F) (η := η) hx))
  have h₂ := mirrorProxStep_inequality (F := F) (η := η) hP hx hu
  set z := P.extrapolate F η x
  set y := P.mirrorProxStep F η x
  have e₁ : F x (z - y) = (F x - F z) (z - y) + F z (z - y) := by simp
  have e₂ : (F x - F z) (y - z) = -((F x - F z) (z - y)) := by rw [← map_neg, neg_sub]
  have e₃ : F z (z - u) = F z (z - y) + F z (y - u) := by rw [← map_add, sub_add_sub_cancel]
  rw [e₁] at h₁
  rw [e₂, e₃]
  nlinarith

end ProxOracleOn

/-- The mirror-prox iterates of a set-relative prox oracle: `x 0 = x₀` and
`x (t + 1) = prox_{x t} (η t • F (z t))` with `z t = prox_{x t} (η t • F (x t))`. -/
def mirrorProxOn (P : ProxOracleOn E) (F : E → StrongDual ℝ E) (η : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => P.mirrorProxStep F (η t) (mirrorProxOn P F η x₀ t)

/-- The extrapolated points `z t = prox_{x t} (η t • F (x t))` of set-relative mirror-prox. -/
def mirrorProxPredictorOn (P : ProxOracleOn E) (F : E → StrongDual ℝ E) (η : ℕ → ℝ) (x₀ : E)
    (t : ℕ) : E :=
  P.extrapolate F (η t) (mirrorProxOn P F η x₀ t)

/-- The `η`-weighted average of the first `T` extrapolated points of set-relative mirror-prox. -/
noncomputable def mirrorProxAverageOn (P : ProxOracleOn E) (F : E → StrongDual ℝ E)
    (η : ℕ → ℝ) (x₀ : E) (T : ℕ) : E :=
  (range T).centerMass η (mirrorProxPredictorOn P F η x₀)

variable {P : ProxOracleOn E} {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ : E} {a b κ κ' : ℝ}

@[simp]
theorem mirrorProxOn_zero : mirrorProxOn P F η x₀ 0 = x₀ := rfl

theorem mirrorProxOn_succ (t : ℕ) :
    mirrorProxOn P F η x₀ (t + 1) = P.mirrorProxStep F (η t) (mirrorProxOn P F η x₀ t) := rfl

/-- The iterates from a center of the domain stay in the domain. -/
theorem mirrorProxOn_mem (hx₀ : x₀ ∈ P.domain) : ∀ t, mirrorProxOn P F η x₀ t ∈ P.domain
  | 0 => hx₀
  | t + 1 => ProxOracleOn.mirrorProxStep_mem (mirrorProxOn_mem hx₀ t)

theorem mirrorProxPredictorOn_mem (hx₀ : x₀ ∈ P.domain) (t : ℕ) :
    mirrorProxPredictorOn P F η x₀ t ∈ P.domain :=
  ProxOracleOn.extrapolate_mem (mirrorProxOn_mem (F := F) (η := η) hx₀ t)

/-- The ergodic average lies in the feasible set if the latter is convex, the weights are
nonnegative and their sum is positive. -/
theorem mirrorProxAverageOn_mem (hconv : Convex ℝ P.feasible) (hx₀ : x₀ ∈ P.domain)
    (hη : ∀ t, 0 ≤ η t) {T : ℕ} (hT : 0 < ∑ t ∈ range T, η t) :
    mirrorProxAverageOn P F η x₀ T ∈ P.feasible :=
  hconv.centerMass_mem (fun t _ ↦ hη t) hT fun t _ ↦
    P.domain_subset (mirrorProxPredictorOn_mem (F := F) (η := η) hx₀ t)

/-- The ergodic average minus a point is the average of the differences. -/
theorem mirrorProxAverageOn_sub {T : ℕ} (hT : ∑ t ∈ range T, η t ≠ 0) (u : E) :
    mirrorProxAverageOn P F η x₀ T - u =
      (∑ t ∈ range T, η t)⁻¹ • ∑ t ∈ range T, η t • (mirrorProxPredictorOn P F η x₀ t - u) := by
  simp only [mirrorProxAverageOn, Finset.centerMass, smul_sub, sum_sub_distrib, ← sum_smul,
    smul_smul, inv_mul_cancel₀ hT, one_smul]

/-- The basic mirror-prox estimate along the iterates of set-relative mirror-prox. -/
theorem divergence_mirrorProxOn_succ_le (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    {u : E} (hu : u ∈ P.feasible) (t : ℕ) :
    P.regularizer.divergence u (mirrorProxOn P F η x₀ (t + 1)) ≤
      P.regularizer.divergence u (mirrorProxOn P F η x₀ t) -
        P.regularizer.divergence (mirrorProxPredictorOn P F η x₀ t) (mirrorProxOn P F η x₀ t) -
        P.regularizer.divergence (mirrorProxOn P F η x₀ (t + 1))
          (mirrorProxPredictorOn P F η x₀ t) -
        η t * F (mirrorProxPredictorOn P F η x₀ t) (mirrorProxPredictorOn P F η x₀ t - u) +
        η t * (F (mirrorProxOn P F η x₀ t) - F (mirrorProxPredictorOn P F η x₀ t))
          (mirrorProxOn P F η x₀ (t + 1) - mirrorProxPredictorOn P F η x₀ t) :=
  ProxOracleOn.divergence_mirrorProxStep_le hP (mirrorProxOn_mem (F := F) (η := η) hx₀ t) hu

/-! ### Descent -/

/-- **Descent inequality of set-relative mirror-prox.** If `F` is relatively Lipschitz with
constants `(a, b)` on the domain, `η t ≥ 0` and `u` is feasible, then
`D(u, x (t + 1)) + (1 - η t a) D(z t, x t) + (1 - η t b) D(x (t + 1), z t)
  + η t F (z t) (z t - u) ≤ D(u, x t)`. -/
theorem mirrorProxOn_descent (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain) {t : ℕ} (hη : 0 ≤ η t) {u : E}
    (hu : u ∈ P.feasible) :
    P.regularizer.divergence u (mirrorProxOn P F η x₀ (t + 1)) +
        (1 - η t * a) * P.regularizer.divergence (mirrorProxPredictorOn P F η x₀ t)
          (mirrorProxOn P F η x₀ t) +
        (1 - η t * b) * P.regularizer.divergence (mirrorProxOn P F η x₀ (t + 1))
          (mirrorProxPredictorOn P F η x₀ t) +
        η t * F (mirrorProxPredictorOn P F η x₀ t) (mirrorProxPredictorOn P F η x₀ t - u) ≤
      P.regularizer.divergence u (mirrorProxOn P F η x₀ t) := by
  have h₁ := divergence_mirrorProxOn_succ_le (F := F) (η := η) hP hx₀ hu t
  have h₂ := hF.mul_apply_le hη (mirrorProxOn_mem (F := F) (η := η) hx₀ t)
    (mirrorProxPredictorOn_mem (F := F) (η := η) hx₀ t)
    (mirrorProxOn_mem (F := F) (η := η) hx₀ (t + 1))
  linarith

/-- The descent inequality with uniform bounds `η t a ≤ κ`, `η t b ≤ κ'`. -/
theorem mirrorProxOn_descent' (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain) {t : ℕ} (hη : 0 ≤ η t)
    (ha : η t * a ≤ κ) (hb : η t * b ≤ κ') {u : E} (hu : u ∈ P.feasible) :
    P.regularizer.divergence u (mirrorProxOn P F η x₀ (t + 1)) +
        (1 - κ) * P.regularizer.divergence (mirrorProxPredictorOn P F η x₀ t)
          (mirrorProxOn P F η x₀ t) +
        (1 - κ') * P.regularizer.divergence (mirrorProxOn P F η x₀ (t + 1))
          (mirrorProxPredictorOn P F η x₀ t) +
        η t * F (mirrorProxPredictorOn P F η x₀ t) (mirrorProxPredictorOn P F η x₀ t - u) ≤
      P.regularizer.divergence u (mirrorProxOn P F η x₀ t) := by
  have h := mirrorProxOn_descent hP hx₀ hF hη hu
  have hz := mirrorProxPredictorOn_mem (F := F) (η := η) hx₀ t
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1)
    (P.regularizer.divergence_nonneg (P.domain_subset hz)
      (mirrorProxOn_mem (F := F) (η := η) hx₀ t))
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hb 1)
    (P.regularizer.divergence_nonneg (P.domain_subset (mirrorProxOn_mem (F := F) (η := η) hx₀
      (t + 1))) hz)
  linarith

/-- **Per-step regret bound** for set-relative mirror-prox: if `η t a ≤ 1` and `η t b ≤ 1`, then
`η t F (z t) (z t - u) ≤ D(u, x t) - D(u, x (t + 1))` for feasible `u`. -/
theorem mul_apply_mirrorProxPredictorOn_le (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain) {t : ℕ} (hη : 0 ≤ η t)
    (ha : η t * a ≤ 1) (hb : η t * b ≤ 1) {u : E} (hu : u ∈ P.feasible) :
    η t * F (mirrorProxPredictorOn P F η x₀ t) (mirrorProxPredictorOn P F η x₀ t - u) ≤
      P.regularizer.divergence u (mirrorProxOn P F η x₀ t) -
        P.regularizer.divergence u (mirrorProxOn P F η x₀ (t + 1)) := by
  have h := mirrorProxOn_descent' hP hx₀ hF hη ha hb hu
  simp only [sub_self, zero_mul, add_zero] at h
  linarith

section Fejer

variable {xStar : E}

/-- **Descent at a Minty solution** for set-relative mirror-prox. -/
theorem mirrorProxOn_descent_of_isMintySolution (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hxStar : IsMintySolution F P.feasible xStar) {t : ℕ} (hη : 0 ≤ η t) (ha : η t * a ≤ κ)
    (hb : η t * b ≤ κ') :
    P.regularizer.divergence xStar (mirrorProxOn P F η x₀ (t + 1)) +
        ((1 - κ) * P.regularizer.divergence (mirrorProxPredictorOn P F η x₀ t)
          (mirrorProxOn P F η x₀ t) +
        (1 - κ') * P.regularizer.divergence (mirrorProxOn P F η x₀ (t + 1))
          (mirrorProxPredictorOn P F η x₀ t)) ≤
      P.regularizer.divergence xStar (mirrorProxOn P F η x₀ t) := by
  have h := mirrorProxOn_descent' hP hx₀ hF hη ha hb hxStar.1
  have h₀ := mul_nonneg hη
    (hxStar.2 (P.domain_subset (mirrorProxPredictorOn_mem (F := F) (η := η) hx₀ t)))
  linarith

/-- **Bregman–Fejér monotonicity** of set-relative mirror-prox at a Minty solution. -/
theorem antitone_divergence_mirrorProxOn (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hxStar : IsMintySolution F P.feasible xStar) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ 1)
    (hb : ∀ t, η t * b ≤ 1) :
    Antitone fun t ↦ P.regularizer.divergence xStar (mirrorProxOn P F η x₀ t) :=
  antitone_nat_of_succ_le fun t ↦ by
    have h := mirrorProxOn_descent_of_isMintySolution hP hx₀ hF hxStar (hη t) (ha t) (hb t)
    simp only [sub_self, zero_mul, add_zero] at h
    exact h

/-- **Bregman profiles converge** for set-relative mirror-prox at a Minty solution. -/
theorem exists_tendsto_divergence_mirrorProxOn (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hxStar : IsMintySolution F P.feasible xStar) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ 1)
    (hb : ∀ t, η t * b ≤ 1) :
    ∃ L, Tendsto (fun t ↦ P.regularizer.divergence xStar (mirrorProxOn P F η x₀ t)) atTop
      (𝓝 L) :=
  ⟨_, tendsto_atTop_ciInf (antitone_divergence_mirrorProxOn hP hx₀ hF hxStar hη ha hb)
    ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact P.regularizer.divergence_nonneg hxStar.1 (mirrorProxOn_mem (F := F) (η := η) hx₀ t)⟩⟩

/-- **Telescoped movement bound** for set-relative mirror-prox at a Minty solution. -/
theorem sum_movement_add_divergence_mirrorProxOn_le (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hxStar : IsMintySolution F P.feasible xStar) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ κ)
    (hb : ∀ t, η t * b ≤ κ') (T : ℕ) :
    ∑ t ∈ range T, ((1 - κ) * P.regularizer.divergence (mirrorProxPredictorOn P F η x₀ t)
          (mirrorProxOn P F η x₀ t) +
        (1 - κ') * P.regularizer.divergence (mirrorProxOn P F η x₀ (t + 1))
          (mirrorProxPredictorOn P F η x₀ t))
        + P.regularizer.divergence xStar (mirrorProxOn P F η x₀ T) ≤
      P.regularizer.divergence xStar x₀ := by
  simpa using sum_range_add_le_of_add_le_add (p := 0)
    (V := fun t ↦ P.regularizer.divergence xStar (mirrorProxOn P F η x₀ t))
    (fun t ↦ by
      simpa using mirrorProxOn_descent_of_isMintySolution hP hx₀ hF hxStar (hη t) (ha t) (hb t))
    T

end Fejer

/-- **One-step contraction of set-relative mirror-prox.** Let `F` be relatively Lipschitz with
constants `(a, b)` on the domain and strongly variationally stable relative to `ψ` at a feasible
`x⋆`: `μ (D(z, x⋆) + D(x⋆, z)) ≤ F z (z - x⋆)` for `z` in the domain. If the prox stability
`(1 - δ) D(x⋆, x t) - C D(z t, x t) ≤ D(x⋆, z t)` holds, `η t, μ ≥ 0`, `η t b ≤ 1` and
`η t μ C ≤ 1 - η t a`, then `D(x⋆, x (t + 1)) ≤ (1 - η t μ (1 - δ)) D(x⋆, x t)`. The divergence
`D(z, x⋆)` is not needed to be nonnegative, so `x⋆` may lie on the boundary of the domain. -/
theorem divergence_mirrorProxOn_succ_le_mul {xStar : E} {μ C δ : ℝ} (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hxStar : xStar ∈ P.feasible)
    (hμ : ∀ z ∈ P.domain, μ * P.regularizer.divergence xStar z ≤ F z (z - xStar))
    {t : ℕ} (hη : 0 ≤ η t) (hμ0 : 0 ≤ μ) (hb : η t * b ≤ 1)
    (habsorb : η t * μ * C ≤ 1 - η t * a)
    (hstab : (1 - δ) * P.regularizer.divergence xStar (mirrorProxOn P F η x₀ t) -
        C * P.regularizer.divergence (mirrorProxPredictorOn P F η x₀ t) (mirrorProxOn P F η x₀ t)
        ≤ P.regularizer.divergence xStar (mirrorProxPredictorOn P F η x₀ t)) :
    P.regularizer.divergence xStar (mirrorProxOn P F η x₀ (t + 1)) ≤
      (1 - η t * μ * (1 - δ)) * P.regularizer.divergence xStar (mirrorProxOn P F η x₀ t) := by
  set D := P.regularizer.divergence
  set x := mirrorProxOn P F η x₀ t
  set z := mirrorProxPredictorOn P F η x₀ t
  set y := mirrorProxOn P F η x₀ (t + 1)
  have hzd : z ∈ P.domain := mirrorProxPredictorOn_mem hx₀ t
  have hxd : x ∈ P.domain := mirrorProxOn_mem hx₀ t
  have hyd : y ∈ P.domain := mirrorProxOn_mem hx₀ (t + 1)
  have hdesc := mirrorProxOn_descent' hP hx₀ hF (u := xStar) hη (le_refl (η t * a)) hb hxStar
  have hdir := hμ z hzd
  have hημ : 0 ≤ η t * μ := mul_nonneg hη hμ0
  have h1 : η t * μ * D xStar z ≤ η t * F z (z - xStar) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdir hη
  have h3 := mul_le_mul_of_nonneg_left hstab hημ
  have h4 : 0 ≤ (1 - η t * a - η t * μ * C) * D z x :=
    mul_nonneg (by linarith) (P.regularizer.divergence_nonneg (P.domain_subset hzd) hxd)
  have h6 : 0 ≤ (1 - η t * b) * D y z :=
    mul_nonneg (by linarith) (P.regularizer.divergence_nonneg (P.domain_subset hyd) hzd)
  nlinarith

end OptimizationDynamics
