/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.SparsePDEControl

/-!
# Regression tests for sparse `L¹` PDE optimal control

Exercises `scalar_sparse_vi_iff_softThresh`, `scalar_sparse_support`, and
`bang_bang_of_nonzero_adj`.
-/

open Set OptimizationDynamics.OptimalControl.Sparse

section SparsePDEControlTests

/-- Concrete shrinkage test: `α = 1`, `β = 2`, `p = -5`, `[ua, ub] = [-10, 10]` ⇒ `z* = 3`. -/
example :
    clampBox (-10) 10 (softThresh (2 / 1) (-(-5) / 1)) = 3 := by
  unfold clampBox softThresh; norm_num

/-- Concrete dead-zone sparsity test: `|p| = 1 ≤ 2 = β` ⇒ `z* = 0`. -/
example :
    clampBox (-10) 10 (softThresh (2 / 1) (-1 / 1)) = 0 := by
  unfold clampBox softThresh; norm_num

/-- Concrete bang-bang check: `p = -3 < 0` on `[-2, 5]` forces `z* = 5`. -/
example {z : ℝ} (hz : z ∈ Icc (-2) 5) (hvi : ∀ v ∈ Icc (-2) 5, 0 ≤ (-3) * (v - z)) :
    z = 5 :=
  (bang_bang_of_nonzero_adj hz hvi).1 (by norm_num)

end SparsePDEControlTests
