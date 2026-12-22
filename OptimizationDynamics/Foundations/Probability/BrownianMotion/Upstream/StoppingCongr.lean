/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected proofs from Mathlib/Probability/Process/Stopping.lean in leanprover-community/mathlib4,
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (see [mathlib2026calculus]).
Source: https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Stopping.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes for Lean/mathlib v4.34.1: select the missing proved support statements; reuse the pinned
native limit-process definition and existing measurable/Lp results; use the native almost-sure
set-equality spelling. No upstream definition is replaced.
-/

/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Rémy Degenne
-/
module

public import OptimizationDynamics.Foundations.Probability.BrownianMotion.Upstream.CompleteFiltration
public import Mathlib.Probability.Process.Stopping

/-! # Stopping times under almost sure equality

A complete native filtration makes a random time almost surely equal to an original stopping
time a stopping time. The supplied completeness hypothesis is explicit.
-/

@[expose] public section

open MeasureTheory
namespace MeasureTheory
variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- If a filtration `f` is complete with respect to `μ`, then a random time that is `μ`-almost
everywhere equal to a stopping time is a stopping time. -/
theorem IsStoppingTime.congr_ae [Preorder ι] {f : Filtration ι m} {μ : Measure Ω} [f.IsComplete μ]
    {τ σ : Ω → WithTop ι} (hσ : IsStoppingTime f σ) (h : τ =ᵐ[μ] σ) :
    IsStoppingTime f τ :=
  fun i ↦ Filtration.IsComplete.measurableSet_of_ae_eq (hσ i)
    (by filter_upwards [h] with ω hω; simp [hω])

end MeasureTheory
