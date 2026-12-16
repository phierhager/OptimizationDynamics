/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/AcceleratedDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026w]).
Changes: existing PiLp coordinates, shared block-gradient steps, and an explicit rational
extrapolation schedule satisfying the required one-sided weight recurrence.
-/

module

public import OptimizationDynamics.Dynamics.BlockGradient
import OptimizationDynamics.Meta.Provenance

/-! # Actual accelerated sampled block-gradient states with rational extrapolation -/

@[expose] public section

namespace OptimizationDynamics

/-- Explicit extrapolation parameter with initial value `M⁻¹`. This differs from
[paperlib2026w] by using the rational schedule `2/(n+2M)` instead of a separate
Tseng square-root sequence. Its one-sided weight recurrence suffices for acceleration. -/
@[cite paperlib2026w (relation := adapted)]
noncomputable def blockAccelerationParameter (M n : ℕ) : ℝ := 2 / ((n : ℝ) + 2 * M)

/-- The initial extrapolation parameter is the inverse number of blocks. -/
@[simp]
theorem blockAccelerationParameter_zero (M : ℕ) : blockAccelerationParameter M 0 = (M : ℝ)⁻¹ := by
  simp only [blockAccelerationParameter, Nat.cast_zero, zero_add, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Positive block counts give positive extrapolation parameters. -/
theorem blockAccelerationParameter_pos {M : ℕ} (hM : 0 < M) (n : ℕ) :
    0 < blockAccelerationParameter M n := by unfold blockAccelerationParameter; positivity

/-- The extrapolation is a convex combination for every positive block count. -/
theorem blockAccelerationParameter_le_one {M : ℕ} (hM : 0 < M) (n : ℕ) :
    blockAccelerationParameter M n ≤ 1 := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold blockAccelerationParameter
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Exact slack in the scalar acceleration recurrence for the rational schedule. -/
theorem blockAccelerationParameter_recurrence {M : ℕ} (hM : 0 < M) (n : ℕ) :
    (1 - blockAccelerationParameter M (n + 1)) /
        blockAccelerationParameter M (n + 1) ^ 2 =
      1 / blockAccelerationParameter M n ^ 2 - 1 / 4 := by
  have hd : (n : ℝ) + 2 * M ≠ 0 := by positivity
  have hd' : (n : ℝ) + 1 + 2 * M ≠ 0 := by positivity
  unfold blockAccelerationParameter
  push_cast
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- The actual accelerated sampled state `(y,z)`. Its first coordinate reuses the existing
block-gradient step at the extrapolated point; its second coordinate takes the scaled
momentum step. This differs from [paperlib2026w] by using ordinary `PiLp.single` and no
additional block-family, projection, or gradient object. -/
@[cite paperlib2026w (relation := adapted)]
noncomputable def acceleratedBlockGradientStep (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (θ : ℝ) (i : ι) (p : PiLp 2 E × PiLp 2 E) : PiLp 2 E × PiLp 2 E :=
  let v := (1 - θ) • p.1 + θ • p.2
  (blockGradientStep L g i v,
    p.2 - PiLp.single 2 i (((Fintype.card ι : ℝ) * θ * L i)⁻¹ • g v i))

/-- The actual accelerated path driven by independently sampled indices when equipped
with the existing infinite product law. This differs from [paperlib2026w] by using the
rational extrapolation schedule and shared coordinate-gradient update directly. -/
@[cite paperlib2026w (relation := adapted)]
noncomputable def acceleratedBlockGradient (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (p₀ : PiLp 2 E × PiLp 2 E) (ω : ℕ → ι) : ℕ → PiLp 2 E × PiLp 2 E
  | 0 => p₀
  | n + 1 => acceleratedBlockGradientStep L g (blockAccelerationParameter (Fintype.card ι) n)
      (ω n) (acceleratedBlockGradient L g p₀ ω n)

/-- The actual accelerated path starts at the supplied pair. -/
@[simp]
theorem acceleratedBlockGradient_zero (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (p₀ : PiLp 2 E × PiLp 2 E) (ω : ℕ → ι) : acceleratedBlockGradient L g p₀ ω 0 = p₀ := rfl

/-- Each successor performs the actual accelerated selected-coordinate update. -/
theorem acceleratedBlockGradient_succ (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (p₀ : PiLp 2 E × PiLp 2 E) (ω : ℕ → ι) (n : ℕ) :
    acceleratedBlockGradient L g p₀ ω (n + 1) =
      acceleratedBlockGradientStep L g (blockAccelerationParameter (Fintype.card ι) n)
        (ω n) (acceleratedBlockGradient L g p₀ ω n) := rfl

end OptimizationDynamics
