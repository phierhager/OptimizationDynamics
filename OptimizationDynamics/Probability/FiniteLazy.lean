/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import OptimizationDynamics.Foundations.LinearAlgebra.Matrix.Primitive
import OptimizationDynamics.Probability.FiniteKernelMatrix
public import OptimizationDynamics.Probability.FinitePoisson

/-! # Lazification of original finite transition matrices

Adding an independent probability one-half holding step preserves exactly the
original invariant probabilities. Native quiver path mapping preserves original
reachability, and the positive holding entries then construct native primitivity.
-/

@[expose] public section

open Finset Function

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Hold with probability one-half and otherwise use the original transition. -/
noncomputable def lazyTransition (K : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 / 2 : ℝ) • (1 + K)

/-- Native row-stochasticity is preserved by the original holding mixture. -/
theorem lazyTransition_rows_stochastic {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)
    (s : S) : lazyTransition K s ∈ simplex S := by
  have hone := matrix_rows_stochastic_iff.mp (Matrix.rowStochastic ℝ S).one_mem s
  have h := convex_simplex hone (hK s) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  convert h using 1
  ext t
  simp [lazyTransition, mul_add]

/-- Actual distribution updates under holding are the original update averaged
with the original input distribution. -/
theorem mix_lazyTransition (K : Matrix S S ℝ) (p : S → ℝ) :
    mix p (lazyTransition K) = fun s ↦ (p s + mix p K s) / 2 := by
  change Matrix.vecMul p ((1 / 2 : ℝ) • (1 + K)) = _
  rw [Matrix.vecMul_smul, Matrix.vecMul_add, Matrix.vecMul_one]
  funext s
  change (1 / 2 : ℝ) * (p s + mix p K s) = _
  ring

/-- Lazification preserves precisely the original invariant probabilities. -/
theorem invariant_lazyTransition_iff (K : Matrix S S ℝ) (π : S → ℝ) :
    IsInvariant (lazyTransition K) π ↔ IsInvariant K π := by
  simp only [IsInvariant, mix_lazyTransition]
  constructor
  · rintro ⟨hπ, hfix⟩
    refine ⟨hπ, funext fun s ↦ ?_⟩
    have h := congrFun hfix s
    change (π s + mix π K s) / 2 = π s at h
    linarith
  · rintro ⟨hπ, hfix⟩
    refine ⟨hπ, funext fun s ↦ ?_⟩
    rw [hfix]
    ring

/-- The holding operator is the average of the identity and the original
observable operator. -/
theorem markovOperator_lazyTransition (K : Matrix S S ℝ) (f : S → ℝ) :
    markovOperator (lazyTransition K) f = fun s ↦ (f s + markovOperator K f s) / 2 := by
  change Matrix.mulVec ((1 / 2 : ℝ) • (1 + K)) f = _
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  funext s
  change (1 / 2 : ℝ) * (f s + markovOperator K f s) = _
  ring

/-- Every original holding entry is strictly positive, even when the original
chain has no self-loops. -/
theorem lazyTransition_diagonal_pos {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)
    (s : S) : 0 < lazyTransition K s s := by
  have h := (hK s).1 s
  simp only [lazyTransition, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
    smul_eq_mul]
  linarith

/-- Original positive graph paths map through the native quiver prefunctor
with their lengths unchanged, preserving native irreducibility. -/
theorem lazyTransition_irreducible {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    Matrix.IsIrreducible (lazyTransition K) := by
  let F := @Prefunctor.mk S K.toQuiver S (lazyTransition K).toQuiver id
      (fun {s t} e ↦ PLift.up (by
        have hpos := e.down
        have hnonneg : 0 ≤ (1 : Matrix S S ℝ) s t := by
          simp only [Matrix.one_apply]
          split_ifs <;> norm_num
        change 0 < (1 / 2 : ℝ) * ((1 : Matrix S S ℝ) s t + K s t)
        positivity))
  refine ⟨fun s t ↦ (lazyTransition_rows_stochastic hK s).1 t, ?_⟩
  intro s t
  obtain ⟨p, hp⟩ := hI.connected s t
  have hlen : @Quiver.Path.length S (lazyTransition K).toQuiver s t
      (@Prefunctor.mapPath S K.toQuiver S (lazyTransition K).toQuiver F s t p) =
      @Quiver.Path.length S K.toQuiver s t p := by
    clear hp
    induction p with
    | nil => rfl
    | cons p e ih => exact congrArg Nat.succ ih
  exact ⟨@Prefunctor.mapPath S K.toQuiver S (lazyTransition K).toQuiver F s t p,
    hlen.symm ▸ hp⟩

/-- Original irreducibility constructs a primitive holding chain. -/
theorem lazyTransition_primitive {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    Matrix.IsPrimitive (lazyTransition K) :=
  (lazyTransition_irreducible hK hI).primitive_of_positive_diagonal
    (lazyTransition_diagonal_pos hK)

/-- Rescaling an actual holding-chain Poisson bias by one-half gives the
original one-step Poisson residual exactly. -/
theorem poisson_lazy_rescale (K : Matrix S S ℝ) (b : S → ℝ) :
    (1 / 2 : ℝ) • b - markovOperator K ((1 / 2 : ℝ) • b) =
      b - markovOperator (lazyTransition K) b := by
  have hsmul : markovOperator K ((1 / 2 : ℝ) • b) =
      (1 / 2 : ℝ) • markovOperator K b := Matrix.mulVec_smul K _ b
  rw [hsmul, markovOperator_lazyTransition]
  funext s
  change (1 / 2 : ℝ) * b s - (1 / 2 : ℝ) * markovOperator K b s =
    b s - (b s + markovOperator K b s) / 2
  ring

/-- Doubling an original Poisson bias gives exactly the holding-chain residual. -/
theorem poisson_lazy_double (K : Matrix S S ℝ) (b : S → ℝ) :
    (2 : ℝ) • b - markovOperator (lazyTransition K) ((2 : ℝ) • b) =
      b - markovOperator K b := by
  have h := poisson_lazy_rescale K ((2 : ℝ) • b)
  norm_num [smul_smul] at h
  exact h.symm

end OptimizationDynamics.FiniteProbability
