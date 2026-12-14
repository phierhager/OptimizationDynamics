/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorFlow.Basic
public import OptimizationDynamics.Dynamics.OnlineLearning.Entropy
public import OptimizationDynamics.Geometry.Simplex.Fisher
public import OptimizationDynamics.VI.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Population games, monotone variational inequalities, and replicator dynamics

A finite-strategy, single-population payoff field is decreasing in the pairing of the simplex
precisely when its associated loss operator is monotone. The entropy mirror flow of that operator
induces the replicator trajectory, and the Fenchel coupling to a Minty solution is its relative
entropy Lyapunov function.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι]

/-- The loss operator of a population payoff field. -/
noncomputable def populationLoss (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) :
    StrongDual ℝ (ι → ℝ) :=
  -simplexPairing (v p)

/-- Stability of a one-population game in the sense of [hofbauer2009]. -/
def IsStablePopulationGame (v : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ ⦃p⦄, p ∈ simplex ι → ∀ ⦃q⦄, q ∈ simplex ι →
    (∑ i, (p i - q i) * (v p i - v q i)) ≤ 0

/-- A population Nash equilibrium maximizes its own frozen linear payoff over the simplex. -/
def IsPopulationNash (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) : Prop :=
  p ∈ simplex ι ∧ ∀ ⦃q⦄, q ∈ simplex ι →
    (∑ i, q i * v p i) ≤ ∑ i, p i * v p i

/-- Stable population games are exactly the population payoff fields with monotone loss operators.
    This is the single-population form of the condition in [hofbauer2009]. -/
@[main_result, cite hofbauer2009 "Section 2, Definition 2.1" (relation := specializes)]
theorem Game.stableGame_iff_monotone (v : (ι → ℝ) → ι → ℝ) :
    IsStablePopulationGame v ↔ IsMonotoneOn (populationLoss v) (simplex ι) := by
  have heq (p q : ι → ℝ) : (populationLoss v p - populationLoss v q) (p - q) =
      -(∑ i, (p i - q i) * (v p i - v q i)) := by
    simp only [populationLoss, sub_apply, simplexPairing_apply, Pi.sub_apply,
      neg_sub_neg, ← sum_sub_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  constructor <;> intro h p hp q hq
  · rw [heq]
    exact neg_nonneg.mpr (h hp hq)
  · have hh := h hp hq
    rw [heq] at hh
    exact neg_nonneg.mp hh

/-- The population Nash condition of [hofbauer2009] is the Stampacchia VI of its loss. -/
@[main_result, cite hofbauer2009 "Section 2, Nash equilibrium in variational form"
  (relation := specializes)]
theorem isPopulationNash_iff_isVISolution {v : (ι → ℝ) → ι → ℝ} {p : ι → ℝ} :
    IsPopulationNash v p ↔ IsVISolution (populationLoss v) (simplex ι) p := by
  have heq (q : ι → ℝ) : populationLoss v p (q - p) =
      (∑ i, p i * v p i) - ∑ i, q i * v p i := by
    simp only [populationLoss, neg_apply, simplexPairing_apply, Pi.sub_apply,
      mul_sub, sum_sub_distrib, neg_sub]
    simp only [mul_comm (v p _)]
  simp only [IsPopulationNash, IsVISolution, heq, sub_nonneg]

/-- Action-independent payoff shifts are invisible to the replicator field on the simplex. -/
theorem replicator_add_const {p : ι → ℝ} (hp : p ∈ simplex ι) (g : ι → ℝ) (c : ℝ) :
    replicator p (fun i ↦ g i + c) = replicator p g := by
  ext i
  have hsum : (∑ j, p j * (g j + c)) = (∑ j, p j * g j) + c := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]
  simp only [replicator, hsum, add_sub_add_right_eq_sub]

variable [DecidableEq ι] [Nonempty ι]

/-- The primal trajectory of the entropy mirror flow solves the replicator equation, including
    the right derivative at the initial time. This is the one-population entropic specialization
    of the reinforcement dynamics in [mertikopoulos2016]. -/
@[main_result, cite mertikopoulos2016 "Entropic regularizer and replicator dynamics"
  (relation := specializes)]
theorem IsMirrorFlow.entropyChoice_hasReplicatorVelocity {v : (ι → ℝ) → ι → ℝ}
    {y : ℝ → StrongDual ℝ (ι → ℝ)}
    (h : IsMirrorFlow (entropyMirrorMap ι) (populationLoss v) y)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivWithinAt (fun s ↦ (entropyMirrorMap ι).choice (y s) i)
      (replicator ((entropyMirrorMap ι).choice (y t)) (v ((entropyMirrorMap ι).choice (y t))) i)
      (Ici 0) t := by
  have hs : HasDerivWithinAt (fun s ↦ simplexScore (y s))
      (v ((entropyMirrorMap ι).choice (y t))) (Ici 0) t := by
    have hd := (simplexScore (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt ht)
    rw [show -(populationLoss v ((entropyMirrorMap ι).choice (y t))) =
      simplexPairing (v ((entropyMirrorMap ι).choice (y t))) by simp [populationLoss],
      simplexScore_simplexPairing] at hd
    exact hd
  simpa only [entropyMirrorMap_choice] using hasDerivWithinAt_softmax_of_scores hs i

/-- Relative entropy from a Minty solution is nonincreasing along the entropy mirror flow. -/
theorem IsMirrorFlow.antitoneOn_relativeEntropy {v : (ι → ℝ) → ι → ℝ}
    {y : ℝ → StrongDual ℝ (ι → ℝ)} {p : ι → ℝ}
    (h : IsMirrorFlow (entropyMirrorMap ι) (populationLoss v) y)
    (hp : IsMintySolution (populationLoss v) (simplex ι) p) :
    AntitoneOn (fun t ↦ relativeEntropy p ((entropyMirrorMap ι).choice (y t))) (Ici 0) := by
  simpa only [entropyMirrorMap_fenchelCoupling hp.mem] using
    h.antitoneOn_fenchelCoupling entropyMirrorMap_hasConjugateGradient
      (fun t _ ↦ hp.2 ((entropyMirrorMap ι).choice_mem (y t)))

/-- In a stable population game a Nash equilibrium provides the relative entropy comparator. -/
theorem IsMirrorFlow.antitoneOn_relativeEntropy_of_stable {v : (ι → ℝ) → ι → ℝ}
    {y : ℝ → StrongDual ℝ (ι → ℝ)} {p : ι → ℝ}
    (h : IsMirrorFlow (entropyMirrorMap ι) (populationLoss v) y)
    (hv : IsStablePopulationGame v) (hp : IsPopulationNash v p) :
    AntitoneOn (fun t ↦ relativeEntropy p ((entropyMirrorMap ι).choice (y t))) (Ici 0) :=
  h.antitoneOn_relativeEntropy
    ((isPopulationNash_iff_isVISolution.mp hp).isMintySolution
      ((Game.stableGame_iff_monotone v).mp hv))

@[deprecated (since := "2026-12-13")]
alias isStablePopulationGame_iff_isMonotoneOn := Game.stableGame_iff_monotone

@[deprecated (since := "2026-12-13")]
alias IsMirrorFlow.hasDerivWithinAt_entropyChoice :=
  OptimizationDynamics.IsMirrorFlow.entropyChoice_hasReplicatorVelocity

end OptimizationDynamics
