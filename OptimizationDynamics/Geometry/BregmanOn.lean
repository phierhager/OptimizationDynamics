/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Set-relative Bregman regularizers and prox oracles

`BregmanRegularizer E` asks for a potential with a designated gradient at *every* point of `E`
and the gradient inequality between *all* pairs of points. Legendre-type potentials such as the
negative Shannon entropy on the simplex are differentiable only on a *domain* `t` (the relative
interior), where their gradient blows up at the boundary, and they are convex only on a feasible
set `s`. No global regularizer reproduces their Bregman divergence (for the entropy see
`OptimizationDynamics.not_exists_bregmanRegularizer_divergence_eq_relativeEntropy`).

This file provides the set-relative versions of the core prox API:

* `BregmanRegularizerOn E s t`: a potential and a designated gradient with the gradient
  inequality `ψ y + ψ' y (x - y) ≤ ψ x` for `x ∈ s` and `y ∈ t`;
* `ProxOracleOn E`: a feasible set, a domain of centers contained in it, a set-relative
  regularizer and a prox map that keeps centers in the domain and minimizes
  `u ↦ g u + D(u, x)` over the feasible set.

The algebra of mirror methods carries over verbatim: the three-point identity
(`BregmanRegularizerOn.three_point`) and the three-point prox inequality
(`ProxOracleOn.prox_inequality`). Global regularizers and oracles embed through
`BregmanRegularizer.toOn` and `ProxOracle.toOn`.

## Main definitions

* `BregmanRegularizerOn E s t`, `BregmanRegularizerOn.divergence`,
  `BregmanRegularizerOn.CoercivePowerOn`.
* `ProxOracleOn E`, `ProxOracleOn.FirstOrderOptimal`.
* `BregmanRegularizer.toOn`, `ProxOracle.toOn`.

## Main results

* `BregmanRegularizerOn.three_point`: `(ψ' y - ψ' x) (u - y) = D(u, x) - D(u, y) - D(y, x)`.
* `ProxOracleOn.prox_inequality`: `g (prox x g - u) ≤ D(u, x) - D(u, prox x g) - D(prox x g, x)`
  for centers `x` in the domain and feasible `u`.

## Implementation notes

This is the deferred Phase-1 decision 5 of `docs/PORTING_LEDGER.md` (set-relative regularizers).
The module is generic and is placed next to its first instance, the entropic regularizer.
-/

@[expose] public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A *Bregman regularizer relative to `(s, t)`*: a potential with a designated gradient on the
domain `t` satisfying the gradient inequality `ψ y + ψ' y (x - y) ≤ ψ x` for `x ∈ s`, `y ∈ t`.
For the negative entropy on the simplex, `s` is the simplex and `t` its relative interior. -/
structure BregmanRegularizerOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s t : Set E) where
  /-- The potential (distance-generating function). -/
  potential : E → ℝ
  /-- The designated gradient of the potential; only its values on the domain `t` matter. -/
  gradient : E → StrongDual ℝ E
  /-- The gradient inequality between points of `s` and points of the domain `t`. -/
  divergence_nonneg' : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ t →
    0 ≤ potential x - potential y - gradient y (x - y)

namespace BregmanRegularizerOn

variable {s t : Set E} (ψ : BregmanRegularizerOn E s t)

/-- The *Bregman divergence* `D(x, y) = ψ x - ψ y - ψ' y (x - y)`. -/
def divergence (x y : E) : ℝ :=
  ψ.potential x - ψ.potential y - ψ.gradient y (x - y)

@[simp]
theorem divergence_self (x : E) : ψ.divergence x x = 0 := by
  simp [divergence]

theorem divergence_nonneg {x y : E} (hx : x ∈ s) (hy : y ∈ t) : 0 ≤ ψ.divergence x y :=
  ψ.divergence_nonneg' hx hy

/-- The *three-point identity* `(ψ' y - ψ' x) (u - y) = D(u, x) - D(u, y) - D(y, x)`; it is pure
algebra and holds for all points. -/
theorem three_point (u x y : E) :
    (ψ.gradient y - ψ.gradient x) (u - y) =
      ψ.divergence u x - ψ.divergence u y - ψ.divergence y x := by
  simp only [divergence, sub_apply, map_sub]
  abel

/-- The symmetrized divergence is the gradient increment paired with the primal increment. -/
theorem divergence_add_divergence_swap (x y : E) :
    ψ.divergence x y + ψ.divergence y x = (ψ.gradient x - ψ.gradient y) (x - y) := by
  simp only [divergence, sub_apply, map_sub]
  ring

/-- `ψ` is *`(a, p)`-coercive*: `a ‖x - y‖ ^ p ≤ D(x, y)` for `x ∈ s` and `y ∈ t`. -/
def CoercivePowerOn (a p : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ t → a * ‖x - y‖ ^ p ≤ ψ.divergence x y

/-- **Absorption of a dual error.** If `D(u, z) ≥ c ‖u - z‖²`, then
`η h (u - z) ≤ θ D(u, z) + η² ‖h‖² / (4 θ c)` for positive `θ` and `c`. -/
theorem mul_apply_le_of_coercivePowerOn_two {c θ : ℝ} (hD : ψ.CoercivePowerOn c 2) (hc : 0 < c)
    (hθ : 0 < θ) {u z : E} (hu : u ∈ s) (hz : z ∈ t) (η : ℝ) (h : StrongDual ℝ E) :
    η * h (u - z) ≤ θ * ψ.divergence u z + η ^ 2 * ‖h‖ ^ 2 / (4 * θ * c) := by
  let d : StrongDual ℝ E := η • h
  have hco := hD hu hz
  rw [Real.rpow_two] at hco
  have hnorm := (le_abs_self (d (u - z))).trans (d.le_opNorm (u - z))
  have hcost : ‖d‖ ^ 2 = η ^ 2 * ‖h‖ ^ 2 := by simp [d, norm_smul, mul_pow, sq_abs]
  have hyoung : ‖d‖ * ‖u - z‖ - θ * c * ‖u - z‖ ^ 2 ≤ ‖d‖ ^ 2 / (4 * θ * c) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (2 * θ * c * ‖u - z‖ - ‖d‖)]
  change d (u - z) ≤ _
  rw [← hcost]
  nlinarith [mul_le_mul_of_nonneg_left hco hθ.le]

/-- Restrict a set-relative regularizer to smaller sets. -/
def mono {s' t' : Set E} (hs : s' ⊆ s) (ht : t' ⊆ t) : BregmanRegularizerOn E s' t' where
  potential := ψ.potential
  gradient := ψ.gradient
  divergence_nonneg' _ hx _ hy := ψ.divergence_nonneg' (hs hx) (ht hy)

@[simp]
theorem mono_divergence {s' t' : Set E} (hs : s' ⊆ s) (ht : t' ⊆ t) :
    (ψ.mono hs ht).divergence = ψ.divergence := rfl

end BregmanRegularizerOn

/-- A global Bregman regularizer is a regularizer relative to any pair of sets. -/
def BregmanRegularizer.toOn (ψ : BregmanRegularizer E) (s t : Set E) :
    BregmanRegularizerOn E s t where
  potential := ψ.potential
  gradient := ψ.gradient
  divergence_nonneg' x _ y _ := ψ.divergence_nonneg' x y

@[simp]
theorem BregmanRegularizer.toOn_divergence (ψ : BregmanRegularizer E) (s t : Set E) :
    (ψ.toOn s t).divergence = ψ.divergence := rfl

/-- A *set-relative Bregman prox oracle*: a feasible set, a domain of admissible centers inside
it, a regularizer relative to `(feasible, domain)`, and a prox map
`prox x g ∈ argmin_{u ∈ feasible} (g u + D(u, x))` that maps centers of the domain into the
domain. For the entropy, the domain is the relative interior of the simplex and the prox map is
the multiplicative weights update. -/
structure ProxOracleOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The feasible set. -/
  feasible : Set E
  /-- The domain of admissible centers, where the regularizer has a gradient. -/
  domain : Set E
  /-- Centers are feasible. -/
  domain_subset : domain ⊆ feasible
  /-- The regularizer defining the proximity term. -/
  regularizer : BregmanRegularizerOn E feasible domain
  /-- The prox map `(x, g) ↦ argmin_{u ∈ feasible} (g u + D(u, x))`. -/
  prox : E → StrongDual ℝ E → E
  /-- Prox steps from centers of the domain stay in the domain. -/
  prox_mem : ∀ ⦃x⦄, x ∈ domain → ∀ g, prox x g ∈ domain
  /-- Prox steps minimize `u ↦ g u + D(u, x)` over the feasible set. -/
  prox_le : ∀ ⦃x⦄, x ∈ domain → ∀ g ⦃u⦄, u ∈ feasible →
    g (prox x g) + regularizer.divergence (prox x g) x ≤ g u + regularizer.divergence u x

namespace ProxOracleOn

variable (P : ProxOracleOn E)

/-- The prox oracle satisfies the *first-order optimality condition* of its prox steps:
`0 ≤ (g + ψ' (prox x g) - ψ' x) (u - prox x g)` for centers `x` and feasible `u`. -/
def FirstOrderOptimal : Prop :=
  ∀ ⦃x⦄, x ∈ P.domain → ∀ g : StrongDual ℝ E, ∀ ⦃u⦄, u ∈ P.feasible →
    0 ≤ (g + P.regularizer.gradient (P.prox x g) - P.regularizer.gradient x) (u - P.prox x g)

theorem prox_mem_feasible {x : E} (hx : x ∈ P.domain) (g : StrongDual ℝ E) :
    P.prox x g ∈ P.feasible :=
  P.domain_subset (P.prox_mem hx g)

/-- **Three-point prox inequality.** If the prox steps satisfy first-order optimality, then
`g (prox x g - u) ≤ D(u, x) - D(u, prox x g) - D(prox x g, x)` for centers `x` and feasible `u`
([chen1993], [nemirovski2004]). -/
theorem prox_inequality (hP : P.FirstOrderOptimal) {x u : E} (hx : x ∈ P.domain)
    (hu : u ∈ P.feasible) (g : StrongDual ℝ E) :
    g (P.prox x g - u) ≤
      P.regularizer.divergence u x - P.regularizer.divergence u (P.prox x g) -
        P.regularizer.divergence (P.prox x g) x := by
  set y := P.prox x g
  have hopt := hP hx g hu
  have h3 := P.regularizer.three_point u x y
  simp only [add_sub_assoc, add_apply] at hopt
  have hyu : g (y - u) = -g (u - y) := by rw [← map_neg, neg_sub]
  linarith

/-- **The two-call estimate.** For a center `x` of the domain, arbitrary dual vectors `g₁, g₂`,
`z = prox_x g₁`, `x⁺ = prox_x g₂` and every feasible `u`,
`D(u, x⁺) ≤ D(u, x) - D(z, x) - D(x⁺, z) - g₂ (z - u) + (g₁ - g₂) (x⁺ - z)`.

This is the inequality in the proof of [juditsky2011], Lemma 4(b), before the strong convexity of
the regularizer is used; the estimate here applies to set-relative regularizers. -/
@[cite juditsky2011 "proof of Lemma 4(b)" (relation := generalizes)]
theorem divergence_prox_prox_le (hP : P.FirstOrderOptimal) {x u : E} (hx : x ∈ P.domain)
    (hu : u ∈ P.feasible) (g₁ g₂ : StrongDual ℝ E) :
    P.regularizer.divergence u (P.prox x g₂) ≤
      P.regularizer.divergence u x - P.regularizer.divergence (P.prox x g₁) x -
        P.regularizer.divergence (P.prox x g₂) (P.prox x g₁) - g₂ (P.prox x g₁ - u) +
        (g₁ - g₂) (P.prox x g₂ - P.prox x g₁) := by
  have h₁ := P.prox_inequality hP hx (P.prox_mem_feasible hx g₂) g₁
  have h₂ := P.prox_inequality hP hx hu g₂
  set z := P.prox x g₁
  set y := P.prox x g₂
  have e₁ : g₂ (z - u) = g₂ (z - y) + g₂ (y - u) := by rw [← map_add, sub_add_sub_cancel]
  have e₂ : (g₁ - g₂) (y - z) = -(g₁ (z - y)) + g₂ (z - y) := by
    rw [sub_apply, ← neg_sub z y, map_neg, map_neg]
    ring
  rw [e₁, e₂]
  linarith

end ProxOracleOn

/-- The potential of a global Bregman regularizer is convex: it is the supremum of its
linearizations. -/
theorem BregmanRegularizer.convexOn_potential (ψ : BregmanRegularizer E) :
    ConvexOn ℝ Set.univ ψ.potential := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set w := a • x + b • y
  have hx := ψ.divergence_nonneg' x w
  have hy := ψ.divergence_nonneg' y w
  have hlin : a * ψ.gradient w (x - w) + b * ψ.gradient w (y - w) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    convert map_zero (ψ.gradient w)
    obtain rfl : b = 1 - a := by linarith
    simp only [w]
    module
  simp only [smul_eq_mul]
  have hw : ψ.potential w = (a + b) * ψ.potential w := by rw [hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- A global prox oracle is a set-relative prox oracle whose domain is the whole feasible set. -/
def ProxOracle.toOn (P : ProxOracle E) : ProxOracleOn E where
  feasible := P.feasible
  domain := P.feasible
  domain_subset := subset_rfl
  regularizer := P.regularizer.toOn P.feasible P.feasible
  prox := P.prox
  prox_mem := P.prox_mem
  prox_le := P.prox_le

@[simp]
theorem ProxOracle.toOn_prox (P : ProxOracle E) : P.toOn.prox = P.prox := rfl

theorem ProxOracle.FirstOrderOptimal.toOn {P : ProxOracle E} (hP : P.FirstOrderOptimal) :
    P.toOn.FirstOrderOptimal :=
  hP

end OptimizationDynamics
