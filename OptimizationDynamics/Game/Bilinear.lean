/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic
public import OptimizationDynamics.Game.ZeroSum
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sion

/-!
# Bilinear zero-sum games and matrix games

A *bilinear zero-sum game* has a payoff `B : M →ₗ[ℝ] N →ₗ[ℝ] ℝ` that the first player minimizes
and the second maximizes. Its operator, paired with a direction, is
`bilinPair B z w = B w.1 z.2 - B z.1 w.2` (the saddle operator of `B`, see
`Game.saddleOperator_bilinear`), which is skew: `bilinPair B z z = 0`. Because the payoff is affine
in each argument for the *linear* (mixture) structure, averaged iterates are ordinary vector-space
averages, and a bound on the cumulative saddle residuals of a learning dynamic becomes a bound on
the duality gap of the averages.

A *matrix game* is the bilinear game `x ⬝ᵥ A *ᵥ y` on the simplices of mixed strategies; this is
the mixed extension of a finite two-player zero-sum game with loss matrix `A` for the first
player. Von Neumann's minimax theorem guarantees a saddle point.

## Main definitions

* `Game.bilinPair B z w`: the pairing `B w.1 z.2 - B z.1 w.2` of a bilinear game.

## Main results

* `Game.bilinPair_self`, `Game.bilinPair_regret`: skewness and the regret identity.
* `Game.saddleOperator_bilinear`: `bilinPair` is the saddle operator of a continuous bilinear
  payoff.
* `Game.bilinear_average_sub_eq`: the saddle residual of the averages is the average saddle
  residual.
* `Game.bilinear_ergodic_duality_gap_le_of_saddle_residuals` and
  `Game.dualityGap_bilinear_average_le`: cumulative
  saddle residuals at most `C` give a duality gap at most `C / T` for the averages.
* `Game.exists_isSaddlePointOn_matrix` (*von Neumann's minimax theorem*): every matrix game has a
  saddle point in mixed strategies; `Game.exists_isNashEquilibrium_matrix` phrases it as a Nash
  equilibrium of the zero-sum game.

## References

* [vonneumann1928] for the origin of the finite-game minimax theorem.
* [sion1958], Theorem 3.4, for the general minimax theorem used here via mathlib's
  `Sion.exists_isSaddlePointOn` (Antoine Chambert-Loir and Anatole Dedecker).
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

/-! ### Bilinear games -/

section Bilinear

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (B : M →ₗ[ℝ] N →ₗ[ℝ] ℝ)

/-- The pairing of a bilinear zero-sum game with payoff `B`: for profiles `z = (x, y)` and
`w = (u, v)`, `bilinPair B z w = B u y - B x v`. It is the game operator at `z` applied to `w`. -/
def bilinPair (z w : M × N) : ℝ :=
  B w.1 z.2 - B z.1 w.2

/-- The operator of a bilinear game is skew. -/
@[simp]
theorem bilinPair_self (z : M × N) : bilinPair B z z = 0 := by
  simp [bilinPair]

/-- The regret of a profile `z` against a comparator `w` is the saddle residual
`B z.1 w.2 - B w.1 z.2`. -/
theorem bilinPair_regret (z w : M × N) :
    bilinPair B z z - bilinPair B z w = B z.1 w.2 - B w.1 z.2 := by
  simp [bilinPair]

/-- The pairing is linear in the direction. -/
theorem bilinPair_sub_right (z w w' : M × N) :
    bilinPair B z (w - w') = bilinPair B z w - bilinPair B z w' := by
  simp only [bilinPair, Prod.fst_sub, Prod.snd_sub, map_sub, LinearMap.sub_apply]
  ring

/-- The operator of a bilinear game is monotone with equality:
`(F z - F z') (z - z') = 0`. -/
theorem bilinPair_sub_sub (z z' : M × N) :
    bilinPair B z (z - z') - bilinPair B z' (z - z') = 0 := by
  simp only [bilinPair, Prod.fst_sub, Prod.snd_sub, map_sub, LinearMap.sub_apply]
  ring

/-- The payoff of an average against a fixed strategy is the average payoff. -/
theorem apply_average_left (x : ℕ → M) (T : ℕ) (v : N) :
    B ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) v = (T : ℝ)⁻¹ * ∑ t ∈ range T, B (x t) v := by
  simp [map_sum, LinearMap.sum_apply]

/-- The payoff against an average is the average payoff. -/
theorem apply_average_right (y : ℕ → N) (T : ℕ) (u : M) :
    B u ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) = (T : ℝ)⁻¹ * ∑ t ∈ range T, B u (y t) := by
  simp [map_sum]

/-- **Saddle residual of the averages.** For a bilinear payoff, the saddle residual of the
averaged iterates equals the average saddle residual. -/
theorem bilinear_average_sub_eq (x : ℕ → M) (y : ℕ → N) (T : ℕ) (u : M) (v : N) :
    B ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) v - B u ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, (B (x t) v - B u (y t)) := by
  rw [apply_average_left, apply_average_right, sum_sub_distrib, mul_sub]

/-- The average of a constant sequence is that constant. -/
theorem average_const {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ • ∑ _t ∈ range T, v = v := by
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hT',
    one_smul]

variable {B} {U : Set M} {V : Set N}

/-- **Fixed-comparator bound.** If the cumulative saddle residual of iterates `(x t, y t)` against
a comparator `(u, v)` is at most `C`, the averaged iterates satisfy
`B x̄ v - B u ȳ ≤ C / T`. -/
theorem bilinear_average_sub_le_of_sum_le {x : ℕ → M} {y : ℕ → N} {T : ℕ} (hT : 0 < T)
    {u : M} {v : N} {C : ℝ} (hC : ∑ t ∈ range T, (B (x t) v - B u (y t)) ≤ C) :
    B ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) v - B u ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤ C / T := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [bilinear_average_sub_eq, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hC hT'.le

/-- **Duality gap of the averages of a bilinear game.** If the cumulative saddle residuals
against every comparator in `U × V` are at most `C`, the averaged iterates have duality gap at
most `C / T`. The iterates need not be feasible; for convex `U`, `V` and feasible iterates the
averages are feasible (`Game.average_mem_of_convex`). -/
@[main_result, folklore]
theorem bilinear_ergodic_duality_gap_le_of_saddle_residuals
    {x : ℕ → M} {y : ℕ → N} {T : ℕ} (hT : 0 < T)
    {C : ℝ} (hC : ∀ u ∈ U, ∀ v ∈ V, ∑ t ∈ range T, (B (x t) v - B u (y t)) ≤ C) :
    DualityGapLE U V (fun x y ↦ B x y) ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t)
      ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) (C / T) :=
  fun u hu v hv ↦ bilinear_average_sub_le_of_sum_le hT (hC u hu v hv)

/-- **Duality gap of the averages, supremum form.** For nonempty comparator sets, cumulative
saddle residuals at most `C` against every comparator give
`sup_{v ∈ V} B x̄ v - inf_{u ∈ U} B u ȳ ≤ C / T`. As the comparator ranges over all of `U × V`,
`C` plays the role of a *diameter* of `U × V` (in a regret bound such as `D(w, z₀) / η`), not of a
distance to a solution. -/
theorem dualityGap_bilinear_average_le (hU : U.Nonempty) (hV : V.Nonempty) {x : ℕ → M}
    {y : ℕ → N} {T : ℕ} (hT : 0 < T) {C : ℝ}
    (hC : ∀ u ∈ U, ∀ v ∈ V, ∑ t ∈ range T, (B (x t) v - B u (y t)) ≤ C) :
    dualityGap U V (fun x y ↦ B x y) ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t)
      ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤ C / T :=
  (bilinear_ergodic_duality_gap_le_of_saddle_residuals hT hC).dualityGap_le hU hV

end Bilinear

/-- For a continuous bilinear payoff on normed spaces, `bilinPair` is the saddle operator. -/
theorem saddleOperator_bilinear {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (B : M →L[ℝ] N →L[ℝ] ℝ) (z w : M × N) :
    saddleOperator (fun x y ↦ B x y) z w =
      bilinPair ((ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap) z w := by
  rw [saddleOperator_apply, bilinPair]
  have h1 : fderiv ℝ (fun u ↦ B u z.2) z.1 = B.flip z.2 := (B.flip z.2).fderiv
  have h2 : fderiv ℝ (fun v ↦ B z.1 v) z.2 = B z.1 := (B z.1).fderiv
  rw [h1, h2]
  rfl

/-! ### Matrix games -/

section Matrix

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)

/-- The payoff of a matrix game at a pair of pure strategies is the matrix entry. -/
theorem single_dotProduct_mulVec_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    Pi.single i 1 ⬝ᵥ A *ᵥ Pi.single j 1 = A i j := by
  simp

/-- The payoff of a mixed strategy against a pure strategy `j` is the `x`-average of column `j`.
-/
theorem dotProduct_mulVec_single [DecidableEq n] (x : m → ℝ) (j : n) :
    x ⬝ᵥ A *ᵥ Pi.single j 1 = ∑ i, x i * A i j := by
  simp [dotProduct]

/-- **Von Neumann's minimax theorem.** Every matrix game has a saddle point in mixed strategies:
there are mixed strategies `x`, `y` with `x' ⬝ᵥ A *ᵥ y ≥ x ⬝ᵥ A *ᵥ y ≥ x ⬝ᵥ A *ᵥ y'` for all mixed
strategies `x'`, `y'`. The statement differs from [vonneumann1928] by expressing finite minimax
as an attained saddle point with the row player minimizing. The proof uses mathlib's saddle-point
form of [sion1958], Theorem 3.4. -/
@[main_result, cite vonneumann1928 "Finite zero-sum minimax theorem" (relation := adapted)]
theorem exists_isSaddlePointOn_matrix [Nonempty m] [Nonempty n] :
    ∃ x ∈ simplex m, ∃ y ∈ simplex n,
      IsSaddlePointOn (simplex m) (simplex n) (fun x y ↦ x ⬝ᵥ A *ᵥ y) x y := by
  classical
  set B : (m → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ := Matrix.toLinearMap₂' ℝ A
  have hB : ∀ x y, x ⬝ᵥ A *ᵥ y = B x y := fun x y ↦ (Matrix.toLinearMap₂'_apply' A x y).symm
  simp only [hB]
  refine Sion.exists_isSaddlePointOn ⟨_, simplexBarycenter_mem_simplex⟩ convex_simplex
    isCompact_simplex (fun y _ ↦ ?_) (fun y _ ↦ ?_) convex_simplex
    ⟨_, simplexBarycenter_mem_simplex⟩ isCompact_simplex (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · exact (LinearMap.continuous_of_finiteDimensional (B.flip y)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  · exact ((B.flip y).convexOn convex_simplex).quasiconvexOn
  · exact (LinearMap.continuous_of_finiteDimensional (B x)).upperSemicontinuous
      |>.upperSemicontinuousOn _
  · exact ((B x).concaveOn convex_simplex).quasiconcaveOn

/-- **Von Neumann's minimax theorem, game form.** The two-player zero-sum game in which the row
player minimizes `x ⬝ᵥ A *ᵥ y` over mixed strategies has a Nash equilibrium. -/
theorem exists_isNashEquilibrium_matrix {m n : Type} [Fintype m] [Fintype n] [Nonempty m]
    [Nonempty n] (A : Matrix m n ℝ) :
    ∃ x y, (zeroSum (simplex m) (simplex n)
      (fun x y ↦ x ⬝ᵥ A *ᵥ y)).IsNashEquilibrium (zeroSumProfile x y) := by
  obtain ⟨x, hx, y, hy, h⟩ := exists_isSaddlePointOn_matrix A
  exact ⟨x, y, isNashEquilibrium_zeroSum_iff.mpr ⟨hx, hy, h⟩⟩

end Matrix

end OptimizationDynamics.Game

namespace OptimizationDynamics

alias Game.vonNeumannMinimax := Game.exists_isSaddlePointOn_matrix

@[deprecated (since := "2026-12-13")]
alias Game.dualityGapLE_bilinear_average_of_sum_le :=
  OptimizationDynamics.Game.bilinear_ergodic_duality_gap_le_of_saddle_residuals

@[deprecated (since := "2026-12-13")]
alias Game.bilinear_ergodicDualityGap_le_of_saddleResiduals :=
  OptimizationDynamics.Game.bilinear_ergodic_duality_gap_le_of_saddle_residuals

end OptimizationDynamics
