/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.PopulationDynamics
public import OptimizationDynamics.Game.MixedExtension

/-!
# Classical Population Game Dynamics (`11.13`–`11.16`)

Definitions, vector fields, Lyapunov potentials, and solution predicates for four classical
evolutionary and game-learning continuous-time dynamics on the probability simplex:

1. `11.13` Continuous best-response dynamics in finite potential games (`multilinearPotential`,
   `IsPotentialBestResponseFlow`).
2. `11.14` Brown–von Neumann–Nash (BNN) excess-payoff dynamics (`bnnExcess`, `bnnField`,
   `bnnLyapunov`).
3. `11.15` Smith pairwise-comparison dynamics (`smithField`, `smithLyapunov`).
4. `11.16` Euclidean projection dynamics on the simplex (`euclideanSimplex`, `simplexNegField`),
   connecting `IsPopulationNash` and `IsStablePopulationGame` to `ProjectedFlow`.
-/

@[expose] public section

open Finset Set Matrix

namespace OptimizationDynamics.Game

section PotentialBestResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Multilinear extension of a finite-profile potential `Φ : (∀ j, A j) → ℝ` to mixed
strategy profiles `x : ∀ i, A i → ℝ`. -/
noncomputable def multilinearPotential (Φ : (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ) : ℝ :=
  ∑ a : ∀ j, A j, (∏ j, x j (a j)) * Φ a

/-- Sum of players' best-response Nash gaps at mixed profile `x`. -/
noncomputable def nashGapProfile (ℓ : ι → (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ)
    (b : ∀ i, A i → ℝ) : ℝ :=
  ∑ i, (expectedLoss ℓ i x - expectedLoss ℓ i (deviate x i (b i)))

/-- Solution predicate for continuous-time best-response dynamics `x'(t) = b(t) - x(t)` with
each `b(t) i ∈ argmin_{y ∈ Δ(A_i)} E[ℓ_i(y, x_{-i}(t))]`. -/
structure IsPotentialBestResponseFlow (ℓ : ι → (∀ j, A j) → ℝ) (x : ℝ → ∀ i, A i → ℝ)
    (b : ℝ → ∀ i, A i → ℝ) : Prop where
  /-- Profile remains in the product simplex for all `t ≥ 0`. -/
  mem_simplex : ∀ t ≥ 0, ∀ i, x t i ∈ simplex (A i)
  /-- Best-response target remains in the product simplex for all `t ≥ 0`. -/
  br_mem_simplex : ∀ t ≥ 0, ∀ i, b t i ∈ simplex (A i)
  /-- `b t i` minimizes player `i`'s expected loss against `x t`. -/
  is_br : ∀ t ≥ 0, ∀ i, ∀ y ∈ simplex (A i),
    expectedLoss ℓ i (deviate (x t) i (b t i)) ≤ expectedLoss ℓ i (deviate (x t) i y)
  /-- Coordinatewise right derivative `x'(t) = b(t) - x(t)` on `[0, ∞)`. -/
  hasDeriv : ∀ t ≥ 0, ∀ i c,
    HasDerivWithinAt (fun s ↦ x s i c) (b t i c - x t i c) (Ici 0) t

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
lemma isPotential_sub_loss_const {ℓ : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ}
    (hΦ : ∀ a i c, ℓ i (deviate a i c) - ℓ i a = Φ (deviate a i c) - Φ a)
    (i : ι) (c₀ : A i) (a : ∀ j, A j) :
    Φ a = ℓ i a + (Φ (deviate a i c₀) - ℓ i (deviate a i c₀)) := by
  have h := hΦ a i c₀
  linarith

end PotentialBestResponse

section BNNAndSmith

variable {ι : Type*} [Fintype ι]

/-- Positive excess payoff of action `i` over the population average payoff at `p`:
`max (v p i - ∑ j, p j * v p j) 0`. -/
def bnnExcess (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  max (v p i - ∑ j, p j * v p j) 0

/-- Brown–von Neumann–Nash vector field: `x'_i = e_i - p_i ∑_j e_j`. -/
def bnnField (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  bnnExcess v p i - p i * ∑ j, bnnExcess v p j

/-- Brown–von Neumann–Nash Lyapunov potential `1/2 ∑_i e_i^2`. -/
noncomputable def bnnLyapunov (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, bnnExcess v p i ^ 2

/-- Smith pairwise-comparison vector field:
`x'_i = ∑_j p_j [v_i - v_j]_+ - p_i ∑_j [v_j - v_i]_+`. -/
def smithField (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, p j * max (v p i - v p j) 0) - p i * ∑ j, max (v p j - v p i) 0

/-- Smith Lyapunov potential `1/2 ∑_i p_i ∑_j [v_j - v_i]_+^2`. -/
noncomputable def smithLyapunov (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, p i * ∑ j, max (v p j - v p i) 0 ^ 2

/-- A payoff field `v` is *differentiably stable* along a solution `x` of `x'(t) = field (x t)`
if `t ↦ v (x t)` has derivative `vDeriv t` on `[0, ∞)` satisfying
`∑ i, field (x t) i * vDeriv t i ≤ 0`. Every stable matrix game `v p = A *ᵥ p` satisfies this. -/
structure IsPopulationODEDerivStable (v : (ι → ℝ) → ι → ℝ) (field : (ι → ℝ) → ι → ℝ)
    (vDeriv : ℝ → ι → ℝ) (x : ℝ → ι → ℝ) : Prop where
  /-- Trajectory remains in the probability simplex for `t ≥ 0`. -/
  mem_simplex : ∀ t ≥ 0, x t ∈ simplex ι
  /-- Coordinatewise derivative `x'(t) = field (x t)` within `[0, ∞)`. -/
  hasDeriv : ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ x s i) (field (x t) i) (Ici 0) t
  /-- Coordinatewise derivative of `v ∘ x` within `[0, ∞)`. -/
  v_hasDeriv : ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ v (x s) i) (vDeriv t i) (Ici 0) t
  /-- Negative semidefiniteness (monotone-loss stability) along the velocity direction. -/
  stable : ∀ t ≥ 0, ∑ i, field (x t) i * vDeriv t i ≤ 0

lemma sum_bnnField_eq_zero {v : (ι → ℝ) → ι → ℝ} {p : ι → ℝ} (hp : p ∈ simplex ι) :
    ∑ i, bnnField v p i = 0 := by
  simp only [bnnField, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sub_self]

lemma sum_smithField_eq_zero (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) :
    ∑ i, smithField v p i = 0 := by
  simp only [smithField, sum_sub_distrib, mul_sum]
  rw [sum_comm]
  exact sub_self _

lemma matrixField_hasDerivWithinAt {A : Matrix ι ι ℝ} {x x' : ℝ → ι → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivWithinAt (fun s ↦ x s i) (x' t i) (Ici 0) t) (i : ι) :
    HasDerivWithinAt (fun s ↦ (A *ᵥ x s) i) ((A *ᵥ x' t) i) (Ici 0) t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivWithinAt.fun_sum fun j _ ↦ (hx j).const_mul (A i j)

lemma stableMatrix_tangent_nonpos {A : Matrix ι ι ℝ}
    (hA : IsStablePopulationGame (fun p ↦ A *ᵥ p))
    {p q : ι → ℝ} (hp : p ∈ simplex ι) (hq : ∑ i, q i = 0)
    (hnonneg : ∃ δ > 0, ∀ i, 0 ≤ p i + δ * q i) :
    ∑ i, q i * (A *ᵥ q) i ≤ 0 := by
  obtain ⟨δ, hδ, hpos⟩ := hnonneg
  have hp_mem : p + δ • q ∈ simplex ι := by
    refine ⟨fun i ↦ hpos i, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, hp.2, ← mul_sum, hq,
      mul_zero, add_zero]
  have hst := hA hp_mem hp
  have heq : ∑ i, ((p + δ • q) i - p i) * ((A *ᵥ (p + δ • q)) i - (A *ᵥ p) i) =
      δ ^ 2 * ∑ i, q i * (A *ᵥ q) i := by
    have hmul : A *ᵥ (p + δ • q) - A *ᵥ p = δ • (A *ᵥ q) := by
      rw [Matrix.mulVec_add, add_sub_cancel_left, Matrix.mulVec_smul]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hi := congr_fun hmul i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [hi]
    ring
  rw [heq] at hst
  exact nonpos_of_mul_nonpos_right hst (pow_pos hδ 2)

end BNNAndSmith

section ProjectionSimplex

variable {ι : Type*} [Fintype ι]

/-- Map a vector `p : ι → ℝ` into `EuclideanSpace ℝ ι`. -/
noncomputable def toEuclidean (p : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 p

/-- The probability simplex embedded in `EuclideanSpace ℝ ι`. -/
def euclideanSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  toEuclidean '' simplex ι

/-- Negative payoff operator `-v` on `EuclideanSpace ℝ ι`, matching the `ProjectedFlow`
convention `x'(t) = P_{T(x(t))}(-F(x(t)))`. -/
noncomputable def simplexNegField (v : (ι → ℝ) → ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  toEuclidean (-v x.ofLp)

lemma mem_euclideanSimplex_iff (x : EuclideanSpace ℝ ι) :
    x ∈ euclideanSimplex ι ↔ x.ofLp ∈ simplex ι := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hx
    exact ⟨x.ofLp, hx, rfl⟩

lemma isCompact_euclideanSimplex : IsCompact (euclideanSimplex ι) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  have hc : Continuous (fun p : ι → ℝ ↦ toEuclidean p) := e.continuous
  exact isCompact_simplex.image hc

lemma isClosed_euclideanSimplex : IsClosed (euclideanSimplex ι) :=
  isCompact_euclideanSimplex.isClosed

lemma convex_euclideanSimplex : Convex ℝ (euclideanSimplex ι) := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclideanSimplex_iff] at hx hy ⊢
  exact convex_simplex hx hy ha hb hab

lemma nonempty_euclideanSimplex [Nonempty ι] : (euclideanSimplex ι).Nonempty :=
  ⟨toEuclidean (simplexBarycenter ι), simplexBarycenter ι, simplexBarycenter_mem_simplex, rfl⟩

lemma isMonotoneOn_simplexNegField_iff (v : (ι → ℝ) → ι → ℝ) :
    IsStablePopulationGame v ↔
      ∀ x ∈ euclideanSimplex ι, ∀ y ∈ euclideanSimplex ι,
        0 ≤ inner ℝ (simplexNegField v x - simplexNegField v y) (x - y) := by
  have heq (x y : EuclideanSpace ℝ ι) :
      inner ℝ (simplexNegField v x - simplexNegField v y) (x - y) =
        -(∑ i, (x.ofLp i - y.ofLp i) * (v x.ofLp i - v y.ofLp i)) := by
    rw [PiLp.inner_apply]
    simp only [simplexNegField, toEuclidean, PiLp.sub_apply, Pi.neg_apply,
      RCLike.inner_apply, conj_trivial]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  constructor
  · intro hv x hx y hy
    rw [heq, neg_nonneg]
    exact hv ((mem_euclideanSimplex_iff x).mp hx) ((mem_euclideanSimplex_iff y).mp hy)
  · intro h p hp q hq
    have hxy := h (toEuclidean p) ⟨p, hp, rfl⟩ (toEuclidean q) ⟨q, hq, rfl⟩
    rw [heq, neg_nonneg] at hxy
    exact hxy

end ProjectionSimplex

end OptimizationDynamics.Game
