/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Lions–Magenes evolution triple embedding (`LionsMagenesTrace`) -/

open Set OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace

@[expose] public section

/-- Trivial Hilbert triple `(ℝ, ℝ, id)`. -/
def realTriple : EvolutionTriple ℝ ℝ where
  ι := ContinuousLinearMap.id ℝ ℝ
  ι_injective := Function.injective_id
  ι_dense := denseRange_id

example : Function.Injective realTriple.dualEmbed :=
  realTriple.dualEmbed_injective

example :
    ‖realTriple.ι (1 : ℝ)‖ ^ 2 - ‖realTriple.ι (0 : ℝ)‖ ^ 2 =
      2 * ∫ r in (0 : ℝ)..1, realTriple.dualEmbed (realTriple.ι 1) r :=
  lionsMagenes_chain_rule_of_hasDerivAt realTriple (T := 1) (s := 0) (t := 1)
    (by norm_num) (by norm_num) (u := id) (u' := fun _ ↦ 1)
    (fun r _ ↦ hasDerivAt_id' r)
    (by
      change ContinuousOn (fun r : ℝ ↦ 2 * (r * 1)) (Icc 0 1)
      exact (continuous_const.mul (continuous_id.mul continuous_const)).continuousOn)

example :
    HasDerivAt (steklovAvg 1 (fun r : ℝ ↦ r)) ((1 : ℝ)⁻¹ • ((2 + 1) - 2)) 2 :=
  steklovAvg_hasDerivAt one_ne_zero continuous_id 2
