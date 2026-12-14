/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics

open OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → StrongDual ℝ E} {K : Set E} {x : E}

-- A solution of a variational inequality belongs to the feasible set.
example (hx : VI.IsVISolution F K x) : x ∈ K :=
  hx.mem

#check OptimizationDynamics.VI.isVISolution_iff_isMintySolution
#check OptimizationDynamics.VI.naturalResidual_eq_zero_iff
#check OptimizationDynamics.BregmanRegularizerOn
#check OptimizationDynamics.mirrorProxOn
#check OptimizationDynamics.condExp_apply_eq_zero
