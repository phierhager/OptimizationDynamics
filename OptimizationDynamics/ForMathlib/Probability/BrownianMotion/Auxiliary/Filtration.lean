/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected proofs from BrownianMotion/Auxiliary/Filtration.lean in raphaelrrcoelho/brownian-motion,
commit 5c2a915460b5616089741b52c1d7fe9ed1b37b23 (see [brownian2026calculus]).
Source: https://github.com/raphaelrrcoelho/brownian-motion/blob/5c2a915460b5616089741b52c1d7fe9ed1b37b23/BrownianMotion/Auxiliary/Filtration.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes for Lean/mathlib v4.34.1: project import paths; native measurable-set, norm, sum and
set-extensionality APIs; express the native uniform-integrability bound equivalently by its
finite supremum. Select proved results only: unfinished bounds, limit theorems, general
submartingale sampling and dependent statements are omitted.
-/

/-
Copyright (c) 2025 Thomas Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Zhu
-/
module

public import Mathlib.Probability.Process.Adapted

/-! # Monotone changes of a filtration index

Monotone index maps transport the native filtration, its sigma-finiteness and strong adaptation.
The original sigma algebras and process values are retained.
-/

@[expose] public section

namespace MeasureTheory

section Comp

variable {ι ι' Ω : Type*} [Preorder ι] [Preorder ι'] {mΩ : MeasurableSpace Ω}

/-- Given a filtration on `ι` and a monotone mapping `ι' → ι`, construct a filtration on `ι'`.
This is most commonly used to restrict a filtration to a subset of the index set. -/
@[simps]
def Filtration.indexComap (𝓕 : Filtration ι mΩ) {f : ι' → ι} (hf : Monotone f) :
    Filtration ι' mΩ where
  seq k := 𝓕 (f k)
  mono' := 𝓕.mono'.comp hf
  le' i := 𝓕.le (f i)

variable {𝓕 : Filtration ι mΩ} {f : ι' → ι} (hf : Monotone f)

instance {μ : Measure Ω} [SigmaFiniteFiltration μ 𝓕] :
    SigmaFiniteFiltration μ (𝓕.indexComap hf) where
  SigmaFinite i := SigmaFiniteFiltration.SigmaFinite (f i)

variable {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}

lemma StronglyAdapted.indexComap (hX : StronglyAdapted 𝓕 X) (hf : Monotone f) :
    StronglyAdapted (𝓕.indexComap hf) (X ∘ f) := fun i ↦ hX (f i)

end Comp

end MeasureTheory
