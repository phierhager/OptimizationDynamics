/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
public import OptimizationDynamics.Game.Hodge.HarmonicFlow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Meta.Provenance

/-!
# Heterogeneous Timescales, Nonconvergence, and Chaos in Games (`11.26`–`11.27`)

This module defines the dynamical systems and algebraic identities for:
* `11.26` Heterogeneous step sizes:
  * `weightedFenchelEnergy`: inverse-learning-rate weighted Fenchel energy `∑ i, ηᵢ⁻¹ Fᵢ(qᵢ, yᵢ(t))`
    for multi-player continuous-time FTRL across arbitrary normed spaces `(E i)`.
  * `asymOptimisticBilinearState`, `asymOptimisticBilinearX`, `asymOptimisticBilinearY`:
    asymmetric-timescale `(η₁, η₂)` simultaneous optimistic FTRL in arbitrary bilinear games.
  * `twoTimescaleGDAStep`: heterogeneous-step `(η₁, η₂)` gradient descent–ascent on arbitrary
    real Hilbert spaces `H₁ × H₂` for coupled strongly monotone / saddle operators.
* `11.27` Nonconvergence and chaotic learning:
  * `fenchelCoupling_zerosum_step_expansion`: general Banach-space Bailey–Piliouras Fenchel step
    identity (`[bailey2018]`).
  * `rpsLoss`: two-player 3-action Rock–Paper–Scissors normal-form loss game.
  * `logisticMap`: 2-strategy discrete replicator chaotic map `p ↦ 4 p (1 - p)` on `[0, 1]` with
    exact trigonometric semi-conjugacy `logisticMap^[n] (sin θ ^ 2) = sin (2^n * θ) ^ 2`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

section HeterogeneousTimescales

/-- Inverse-learning-rate weighted Fenchel energy `∑ i, ηᵢ⁻¹ Fᵢ(qᵢ, yᵢ(t))` for multi-player
continuous-time learning across arbitrary normed spaces `(E i)` (`11.26`). -/
noncomputable def weightedFenchelEnergy {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, Set (E i)} (M : ∀ i, MirrorMapOn (E i) (K i))
    (η : ι → ℝ) (q : ∀ i, E i) (y : (i : ι) → ℝ → StrongDual ℝ (E i)) (t : ℝ) : ℝ :=
  ∑ i, (1 / η i) * (M i).fenchelCoupling (q i) (y i t)

section AsymOptimistic

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}

/-- Constructive trajectory of two-player simultaneous optimistic FTRL with heterogeneous step
sizes `(η₁, η₂)` and previous-gradient predictions on a bilinear game `(x, y) ↦ B x y`
(`11.26`). -/
noncomputable def asymOptimisticBilinearState (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (η₁ η₂ : ℝ) : ℕ → OptimisticBilinearState E₁ E₂
  | 0 => ⟨y₀₁, y₀₂, 0, 0⟩
  | n + 1 =>
    let st := asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ n
    let x := M₁.choice (st.score₁ - η₁ • st.pred₁)
    let y := M₂.choice (st.score₂ - η₂ • st.pred₂)
    let g₁ := B.flip y
    let g₂ := -(B x)
    ⟨st.score₁ - η₁ • g₁, st.score₂ - η₂ • g₂, g₁, g₂⟩

/-- Player 1 iterate in asymmetric-timescale `(η₁, η₂)` optimistic FTRL bilinear self-play. -/
noncomputable def asymOptimisticBilinearX (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (η₁ η₂ : ℝ) (n : ℕ) : E₁ :=
  let st := asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ n
  M₁.choice (st.score₁ - η₁ • st.pred₁)

/-- Player 2 iterate in asymmetric-timescale `(η₁, η₂)` optimistic FTRL bilinear self-play. -/
noncomputable def asymOptimisticBilinearY (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (η₁ η₂ : ℝ) (n : ℕ) : E₂ :=
  let st := asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ n
  M₂.choice (st.score₂ - η₂ • st.pred₂)

theorem asymOptimisticBilinearX_eq_optimisticFTRL (M₁ : MirrorMapOn E₁ K₁)
    (M₂ : MirrorMapOn E₂ K₂) (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η₁ η₂ : ℝ) (n : ℕ) :
    asymOptimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η₁ η₂ n =
      optimisticFTRL M₁ y₀₁
        (fun k ↦ η₁ • B.flip (asymOptimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k))
        (fun k ↦ η₁ • (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k).pred₁) n := by
  have hscore : ∀ m : ℕ,
      (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ m).score₁ =
        dualAveragingScore y₀₁
          (fun k ↦ η₁ • B.flip (asymOptimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k)) m := by
    intro m
    induction m with
    | zero => simp [asymOptimisticBilinearState, dualAveragingScore]
    | succ m ih =>
      simp only [asymOptimisticBilinearState, dualAveragingScore_succ, ih,
        asymOptimisticBilinearY]
  dsimp only [asymOptimisticBilinearX, optimisticFTRL]
  rw [hscore n]

theorem asymOptimisticBilinearY_eq_optimisticFTRL (M₁ : MirrorMapOn E₁ K₁)
    (M₂ : MirrorMapOn E₂ K₂) (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η₁ η₂ : ℝ) (n : ℕ) :
    asymOptimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η₁ η₂ n =
      optimisticFTRL M₂ y₀₂
        (fun k ↦ η₂ • (-(B (asymOptimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k))))
        (fun k ↦ η₂ • (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k).pred₂) n := by
  have hscore : ∀ m : ℕ,
      (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ m).score₂ =
        dualAveragingScore y₀₂
          (fun k ↦ η₂ • (-(B (asymOptimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k)))) m := by
    intro m
    induction m with
    | zero => simp [asymOptimisticBilinearState, dualAveragingScore]
    | succ m ih =>
      simp only [asymOptimisticBilinearState, dualAveragingScore_succ, ih,
        asymOptimisticBilinearX]
  dsimp only [asymOptimisticBilinearY, optimisticFTRL]
  rw [hscore n]

theorem asymOptimisticBilinearState_pred₁_eq (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (η₁ η₂ : ℝ) :
    (fun k ↦ (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k).pred₁) =
      fun k ↦ match k with
        | 0 => 0
        | m + 1 => B.flip (asymOptimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η₁ η₂ m) := by
  funext k
  cases k <;> rfl

theorem asymOptimisticBilinearState_pred₂_eq (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (η₁ η₂ : ℝ) :
    (fun k ↦ (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ k).pred₂) =
      fun k ↦ match k with
        | 0 => 0
        | m + 1 => -(B (asymOptimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η₁ η₂ m)) := by
  funext k
  cases k <;> rfl

end AsymOptimistic

section TwoTimescaleGDA

/-- One step of two-timescale gradient descent–ascent `(x, y) ↦ (x - η₁ (F₁ x + M† y),
y - η₂ (F₂ y - M x))` on arbitrary real Hilbert spaces `H₁ × H₂` (`11.26`). -/
noncomputable def twoTimescaleGDAStep {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (F₁ : H₁ → H₁) (F₂ : H₂ → H₂) (M : H₁ →L[ℝ] H₂) (η₁ η₂ : ℝ) :
    H₁ × H₂ → H₁ × H₂ :=
  fun z ↦ (z.1 - η₁ • (F₁ z.1 + M.adjoint z.2), z.2 - η₂ • (F₂ z.2 - M z.1))

end TwoTimescaleGDA

end HeterogeneousTimescales

section NonconvergenceAndChaos

section BaileyPiliouras

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- **Exact Bailey–Piliouras Fenchel step-expansion identity (`11.27`).** On any real normed
space `E` and convex set `K ⊆ E`, for any mirror map `M` and update `y' = y - η • g x` where
`x = M.choice y`, every comparator `u : E` satisfies
`F(u, y') = F(u, y) + F(x, y') - η (g x)(x - u)` ([bailey2018], Theorem 3.1). -/
@[main_result,
  cite bailey2018 "Theorem 3.1 (Fenchel expansion of multiplicative weights / FTRL)"
    (relation := generalizes)]
theorem fenchelCoupling_zerosum_step_expansion (M : MirrorMapOn E K)
    (g : E → StrongDual ℝ E) (η : ℝ) (u : E) (y : StrongDual ℝ E) :
    let x := M.choice y
    let y' := y - η • g x
    M.fenchelCoupling u y' =
      M.fenchelCoupling u y + M.fenchelCoupling x y' - η * (g x) (x - u) := by
  dsimp only
  have hx : M.fenchelCoupling (M.choice y) y = 0 := M.fenchelCoupling_choice y
  unfold MirrorMapOn.fenchelCoupling at hx ⊢
  simp only [sub_apply, smul_apply, smul_eq_mul, map_sub]
  linarith

end BaileyPiliouras

section RockPaperScissors

/-- Canonical zero-sum Rock–Paper–Scissors payoff matrix (in loss convention: Player 0 pays
`rpsMatrix a₀ a₁`, Player 1 pays `-rpsMatrix a₀ a₁`). -/
def rpsMatrix (a₀ a₁ : Fin 3) : ℝ :=
  match a₀, a₁ with
  | 0, 1 => -1
  | 0, 2 => 1
  | 1, 0 => 1
  | 1, 2 => -1
  | 2, 0 => -1
  | 2, 1 => 1
  | _, _ => 0

/-- Two-player 3-action Rock–Paper–Scissors normal-form loss game (`11.27`). -/
def rpsLoss (i : Fin 2) (a : ∀ _ : Fin 2, Fin 3) : ℝ :=
  if i = 0 then rpsMatrix (a 0) (a 1) else -rpsMatrix (a 0) (a 1)

/-- Rock–Paper–Scissors is uniformly harmonic around the symmetric barycenter `(1/3, 1/3, 1/3)`. -/
theorem isHarmonicFor_rpsLoss :
    IsHarmonicFor rpsLoss (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 3 : ℝ)) := by
  intro a
  rw [Fin.sum_univ_two]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hfin3 (a 0) with h0 | h0 | h0 <;> rcases hfin3 (a 1) with h1 | h1 | h1 <;>
    simp [rpsLoss, Fin.sum_univ_three, rpsMatrix, deviate, h0, h1]

end RockPaperScissors

section LogisticChaos

/-- The chaotic 2-strategy replicator / logistic map `g(p) = 4 p (1 - p)` on `[0, 1]` (`11.27`). -/
def logisticMap (p : ℝ) : ℝ :=
  4 * p * (1 - p)

theorem logisticMap_mapsTo_Icc : Set.MapsTo logisticMap (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro p hp
  rcases hp with ⟨h0, h1⟩
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)
  · dsimp only [logisticMap]
    nlinarith [sq_nonneg (2 * p - 1)]

/-- Exact trigonometric semi-conjugacy `logisticMap^[n] (sin θ ^ 2) = sin (2^n * θ) ^ 2`
for all `n : ℕ` and `θ : ℝ` (`11.27`). -/
theorem logisticMap_iterate_sin_sq (n : ℕ) (θ : ℝ) :
    logisticMap^[n] (Real.sin θ ^ 2) = Real.sin ((2 : ℝ) ^ n * θ) ^ 2 := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hcos : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hstep : logisticMap (Real.sin θ ^ 2) = Real.sin (2 * θ) ^ 2 := by
      dsimp only [logisticMap]
      rw [hcos, Real.sin_two_mul]
      ring
    rw [hstep, ih (2 * θ)]
    congr 2
    ring

end LogisticChaos

end NonconvergenceAndChaos

end OptimizationDynamics.Game
