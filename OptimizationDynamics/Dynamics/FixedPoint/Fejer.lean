/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Fejér monotonicity and Opial's lemma

A sequence is Fejér monotone with respect to a set if the distances to each of its points decrease.
The Hilbert-space argument compares the two squared-distance profiles along weakly convergent
subsequences. If all weak subsequential limits are in the set, there is only one possible limit.

## References

* [opial1967]
* [bauschke2017], Fejér monotonicity and weak convergence.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] {x : ℕ → H} {S : Set H}

/-- `x` is Fejér monotone with respect to `S` when the distance to each `p ∈ S` decreases. -/
def FejerMonotone (x : ℕ → H) (S : Set H) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ n, ‖x (n + 1) - p‖ ≤ ‖x n - p‖

theorem FejerMonotone.antitone_norm_sub (hx : FejerMonotone x S) {p : H} (hp : p ∈ S) :
    Antitone (fun n ↦ ‖x n - p‖) := antitone_nat_of_succ_le (hx hp)

theorem FejerMonotone.isBounded_range (hx : FejerMonotone x S) (hS : S.Nonempty) :
    IsBounded (range x) := by
  obtain ⟨p, hp⟩ := hS
  refine (Metric.isBounded_closedBall (x := p) (r := ‖x 0 - p‖)).subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hx.antitone_norm_sub hp (Nat.zero_le n)

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The distance-profile form of Opial's criterion. A bounded sequence with
convergent distances to every candidate and all weak subsequential limits among
the candidates has a unique weak limit. See [bauschke2017]. -/
@[cite bauschke2017 "Weak convergence criterion for quasi-Fejér sequences" (relation := exact)]
theorem exists_tendsto_toWeakSpace_of_tendsto_distances (hb : IsBounded (range x))
    (hd : ∀ p ∈ S, ∃ l, Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 l))
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H p)) → p ∈ S) :
    ∃ p ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
  obtain ⟨p, φ, hφ, hp⟩ := NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hb
  have hpS := hlim φ hφ p hp
  refine ⟨p, hpS, NormedSpace.IsReflexive.tendsto_toWeakSpace_of_unique hb ?_⟩
  intro ψ hψ q hq
  have hqS := hlim ψ hψ q hq
  obtain ⟨P, hP⟩ := hd p hpS
  obtain ⟨Q, hQ⟩ := hd q hqS
  have hD := (hP.pow 2).sub (hQ.pow 2)
  have hf (w : H) : ‖w - p‖ ^ 2 - ‖w - q‖ ^ 2 =
      2 * ⟪w, q - p⟫_ℝ + (‖p‖ ^ 2 - ‖q‖ ^ 2) := by
    simp only [norm_sub_sq_real, inner_sub_right]
    ring
  have hcomp (σ : ℕ → ℕ) {u : H}
      (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (x (σ n))) atTop (𝓝 (toWeakSpace ℝ H u))) :
      Tendsto (fun n ↦ ‖x (σ n) - p‖ ^ 2 - ‖x (σ n) - q‖ ^ 2) atTop
        (𝓝 (‖u - p‖ ^ 2 - ‖u - q‖ ^ 2)) := by
    have hi := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hu (q - p)
    simpa only [hf] using (hi.const_mul 2).add_const (‖p‖ ^ 2 - ‖q‖ ^ 2)
  have e₁ := tendsto_nhds_unique (hD.comp hφ.tendsto_atTop) (hcomp φ hp)
  have e₂ := tendsto_nhds_unique (hD.comp hψ.tendsto_atTop) (hcomp ψ hq)
  have he : ‖q - p‖ ^ 2 = 0 := by
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub, norm_sub_rev p q] at e₁
    rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at e₂
    linarith
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at he

/-- **Fejér convergence criterion (Opial's lemma in Hilbert space).** If a sequence is Fejér
monotone with respect to a nonempty set and all its weak subsequential limits lie in that set, it
converges weakly to a point of the set. This is the distance-profile criterion used in [opial1967]
and stated for Fejér sequences in [bauschke2017]. -/
@[main_result, cite bauschke2017 "Fejér monotonicity and weak convergence" (relation := exact)]
theorem FejerMonotone.weak_convergence (hx : FejerMonotone x S) (hS : S.Nonempty)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H p)) → p ∈ S) :
    ∃ p ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
  refine exists_tendsto_toWeakSpace_of_tendsto_distances (hx.isBounded_range hS) ?_ hlim
  intro u hu
  have hanti := hx.antitone_norm_sub hu
  have hB : BddBelow (range fun n ↦ ‖x n - u‖) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  exact ⟨_, tendsto_atTop_ciInf hanti hB⟩

alias opial_weakConvergence := exists_tendsto_toWeakSpace_of_tendsto_distances

alias FejerMonotone.opial_weakConvergence := FejerMonotone.weak_convergence

@[deprecated (since := "2026-12-13")]
alias FejerMonotone.exists_tendsto_toWeakSpace :=
  OptimizationDynamics.FejerMonotone.weak_convergence

alias FejerMonotone.opialWeakConvergence := OptimizationDynamics.FejerMonotone.weak_convergence

end OptimizationDynamics
