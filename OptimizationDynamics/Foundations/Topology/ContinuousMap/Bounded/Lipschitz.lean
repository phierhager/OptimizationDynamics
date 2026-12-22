/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import OptimizationDynamics.Meta.Provenance

/-!
# Compact families of Lipschitz functions

On a compact (pseudo-extended) metric space `α`, the bounded continuous functions `α →ᵇ β` with
values in a compact set `s` and a common Lipschitz constant `K` form a compact set for the topology
of uniform convergence (Arzelà–Ascoli). In game-theoretic applications these are compact sets of
Lipschitz strategies (for instance, `K`-Lipschitz bid schedules on a compact type space).

## Main results

* `BoundedContinuousFunction.isClosed_setOfPred_lipschitzWith`,
  `BoundedContinuousFunction.isClosed_setOfPred_antilipschitzWith`,
  `BoundedContinuousFunction.isClosed_setOfPred_forall_mem` (all `protected`, to avoid clashing
  with mathlib's root lemmas under `open BoundedContinuousFunction`): these conditions are
  closed, so they cut compact subsets out of the compact Lipschitz families (for instance,
  uniformly increasing strategies).
* `BoundedContinuousFunction.arzelaAscoli_lipschitz`: the Arzelà–Ascoli compactness.
-/

@[expose] public section

open Set
open scoped NNReal BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {α β : Type*} [PseudoEMetricSpace α] [PseudoMetricSpace β]

/-- Being `K`-Lipschitz is a closed condition on bounded continuous functions: the preimage of
mathlib's `isClosed_setOfPred_lipschitzWith` under the coercion to functions. -/
protected theorem isClosed_setOfPred_lipschitzWith (K : ℝ≥0) :
    IsClosed {f : α →ᵇ β | LipschitzWith K f} :=
  IsClosed.preimage (f := fun f : α →ᵇ β ↦ (f : α → β)) continuous_coe
    (_root_.isClosed_setOfPred_lipschitzWith K)

/-- Being `K`-antilipschitz (`edist x y ≤ K * edist (f x) (f y)`) is a closed condition on bounded
continuous functions. -/
protected theorem isClosed_setOfPred_antilipschitzWith (K : ℝ≥0) :
    IsClosed {f : α →ᵇ β | AntilipschitzWith K f} := by
  have : {f : α →ᵇ β | AntilipschitzWith K f} =
      ⋂ x : α, ⋂ y : α, {f : α →ᵇ β | edist x y ≤ K * edist (f x) (f y)} := by
    ext f
    simp [AntilipschitzWith]
  rw [this]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le continuous_const
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      ((continuous_eval_const x).edist (continuous_eval_const y)))

/-- Taking values in a closed set is a closed condition on bounded continuous functions. -/
protected theorem isClosed_setOfPred_forall_mem {s : Set β} (hs : IsClosed s) :
    IsClosed {f : α →ᵇ β | ∀ x, f x ∈ s} := by
  convert IsClosed.preimage (f := fun f : α →ᵇ β ↦ (f : α → β)) (t := univ.pi fun _ ↦ s)
    continuous_coe (isClosed_set_pi fun _ _ ↦ hs) using 1
  ext f
  simp

/-- **Arzelà–Ascoli for Lipschitz functions.** On a compact space, the bounded continuous functions
with values in a compact set `s` and Lipschitz constant `K` form a compact set. -/
@[main_result, folklore]
theorem arzelaAscoli_lipschitz {β : Type*} [MetricSpace β] [CompactSpace α] {s : Set β}
    (hs : IsCompact s)
    (K : ℝ≥0) : IsCompact {f : α →ᵇ β | (∀ x, f x ∈ s) ∧ LipschitzWith K f} := by
  refine arzela_ascoli₂ s hs _ ?_ (fun f x hf ↦ hf.1 x) ?_
  · simpa only [ofPred_and] using
      (BoundedContinuousFunction.isClosed_setOfPred_forall_mem hs.isClosed).inter
        (BoundedContinuousFunction.isClosed_setOfPred_lipschitzWith K)
  · exact (LipschitzWith.uniformEquicontinuous _ K fun f ↦ f.2.2).equicontinuous

end BoundedContinuousFunction

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias _root_.BoundedContinuousFunction.isCompact_setOfPred_lipschitzWith :=
  BoundedContinuousFunction.arzelaAscoli_lipschitz

end OptimizationDynamics
