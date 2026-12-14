/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FictitiousPlay
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Limits of fictitious play

If the empirical marginals converge, strictly suboptimal actions at their
limit must eventually stop being played. The limit therefore is a Nash equilibrium.
-/

public section

open Filter Topology

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {ℓ : ι → (∀ j, A j) → ℝ}

/-- Whenever the empirical marginals of ordinary fictitious play converge, their limit is a
    mixed Nash equilibrium. This differs from [fudenberg1998] by spelling out the simultaneous
    pure-choice convention and allowing an arbitrary initial pure play. -/
@[main_result, cite fudenberg1998 "Chapter 2, Fictitious Play" (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Nash limit when the empirical marginals converge")]
theorem fictitiousPlay_empirical_limit_is_nash {a : ℕ → ∀ i, A i}
    (ha : IsFictitiousPlay ℓ a) {p : ∀ i, A i → ℝ}
    (hp : Tendsto (fictitiousBeliefs a) atTop (𝓝 p)) :
    (mixedExtension ℓ).IsNashEquilibrium p := by
  rw [isNashEquilibrium_iff_mem_bestResponse]
  intro i
  rw [mem_bestResponse_mixedExtension_iff]
  have hpi := (continuous_apply i).continuousAt.tendsto.comp hp
  refine ⟨isClosed_simplex.mem_of_tendsto hpi ?_, fun b hb c ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact empiricalDistribution_mem (fun t ↦ a t i) hn
  by_contra! hbc
  have hlt : ∀ᶠ n in atTop,
      lossVector ℓ i (fictitiousBeliefs a n) c < lossVector ℓ i (fictitiousBeliefs a n) b :=
    Filter.Tendsto.eventually_lt ((continuous_lossVector ℓ i c).continuousAt.tendsto.comp hp)
      ((continuous_lossVector ℓ i b).continuousAt.tendsto.comp hp) hbc
  have hzero : (fun n ↦ (Pi.single (a n i) 1 : A i → ℝ) b) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [hlt, eventually_gt_atTop 0] with n hn hn₀
    have hne : a n i ≠ b := by
      intro h
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
      subst n
      have hbest := ha m i c
      exact (not_le_of_gt hn) (h ▸ hbest)
    simp [Ne.symm hne]
  have hm : Tendsto (fun n ↦ (Pi.single (a n i) 1 : A i → ℝ) b) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' hzero.symm
  have hc : Tendsto (fun n ↦ fictitiousBeliefs a n i b) atTop (𝓝 0) := hm.cesaro
  exact hb (tendsto_nhds_unique ((continuous_apply b).continuousAt.tendsto.comp hpi) hc)

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.isNashEquilibrium_of_tendsto_fictitiousBeliefs :=
  OptimizationDynamics.Game.fictitiousPlay_empirical_limit_is_nash

@[deprecated (since := "2026-12-13")]
alias Game.fictitiousPlay_empiricalLimit_isNash :=
  OptimizationDynamics.Game.fictitiousPlay_empirical_limit_is_nash

end OptimizationDynamics
