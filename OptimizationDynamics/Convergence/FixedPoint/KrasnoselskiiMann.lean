/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FixedPoint.KrasnoselskiiMann
public import OptimizationDynamics.Operator.Nonexpansive
import OptimizationDynamics.Dynamics.FixedPoint.Demiclosed
import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.RobbinsSiegmund
import OptimizationDynamics.Sequences.Descent
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Weak convergence of Krasnosel'skiĭ–Mann iteration

The relaxation weights satisfy `0 ≤ θ n ≤ 1` and `∑ θ n (1 - θ n) = ∞`. The Fejér inequality
and monotonicity of the residual give asymptotic regularity. Demiclosedness identifies weak
cluster points, and the Fejér convergence criterion gives convergence of the sequence.

## References

* [opial1967]
* [bauschke2017], Krasnosel'skiĭ–Mann iteration.
-/

public section

open Filter Function Set Topology

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H → H} {θ : ℕ → ℝ} {x₀ : H}

/-- **Krasnosel'skiĭ–Mann convergence.** For a nonexpansive map with a fixed point and
`θ n ∈ [0,1]`, `∑ θ n (1 - θ n) = ∞`, the iterates converge weakly to a fixed point and the
norm of the fixed-point residual tends to zero. This is the whole-space case of the
Krasnosel'skiĭ–Mann theorem in [bauschke2017]. -/
@[main_result, cite bauschke2017 "Krasnosel'skiĭ–Mann iteration" (relation := specializes),
  convergence (problem := general) (algorithm := krasnoselskiiMann) (mode := lastIterate)]
theorem krasnoselskiiMann_weak_convergence (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (hθ : ∀ n, θ n ∈ Icc 0 1)
    (hweight : ¬ Summable fun n ↦ θ n * (1 - θ n)) :
    let x := krasnoselskiiMann T θ x₀
    (∃ p ∈ fixedPoints T, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop
      (𝓝 (toWeakSpace ℝ H p))) ∧ Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) := by
  dsimp only
  let x := krasnoselskiiMann T θ x₀
  let w := fun n ↦ θ n * (1 - θ n)
  let r := fun n ↦ ‖x n - T (x n)‖
  have hw n : 0 ≤ w n := mul_nonneg (hθ n).1 (sub_nonneg.mpr (hθ n).2)
  have hstep {p : H} (hp : p ∈ fixedPoints T) (n : ℕ) :
      ‖x (n + 1) - p‖ ^ 2 + w n * r n ^ 2 ≤ ‖x n - p‖ ^ 2 := by
    simpa only [x, w, r, krasnoselskiiMann_succ] using
      norm_mannStep_sub_sq_add_le (x := x n) hT (mem_fixedPoints_iff.mp hp) (hθ n).1 (hθ n).2
  have hf : FejerMonotone x (fixedPoints T) := fun p hp n ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (mul_nonneg (hw n) (sq_nonneg _))).trans (hstep hp n))
  obtain ⟨p, hp⟩ := hfix
  have hsum : Summable fun n ↦ w n * r n ^ 2 :=
    summable_of_add_le_add (p := 0) (V := fun n ↦ ‖x n - p‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (fun n ↦ mul_nonneg (hw n) (sq_nonneg _)) (fun _ ↦ le_rfl) summable_zero
      (fun n ↦ by simpa using hstep hp n)
  have hanti : Antitone r := antitone_nat_of_succ_le fun n ↦ by
    simpa only [r, x, krasnoselskiiMann_succ] using
      norm_mannStep_sub_apply_le (x := x n) hT (hθ n).1 (hθ n).2
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
    have hs := tendsto_zero_of_not_summable_of_summable_mul (fun _ ↦ sq_nonneg _) hw hweight
      (hlim.pow 2) hsum
    simpa [r] using hs.sqrt
  refine ⟨hf.weak_convergence ⟨p, hp⟩ ?_, hr0⟩
  intro φ hφ q hq
  exact mem_fixedPoints_iff.mpr (demiclosednessPrinciple hT hq
    (hr0.comp hφ.tendsto_atTop))

/-- **Picard iteration of an averaged operator.** With a fixed point, the Picard iterates of an
averaged operator converge weakly to a fixed point. This is the constant-relaxation case of the
Krasnosel'skiĭ–Mann theorem of [bauschke2017]. -/
@[main_result, cite bauschke2017 "Krasnosel'skiĭ–Mann iteration" (relation := specializes),
  convergence (problem := general) (algorithm := picard) (mode := lastIterate)]
theorem IsAveraged.iterate_weak_convergence {a : ℝ} (hT : IsAveraged a T)
    (hfix : (fixedPoints T).Nonempty) (x₀ : H) :
    ∃ p ∈ fixedPoints T, Tendsto (fun n ↦ toWeakSpace ℝ H (T^[n] x₀)) atTop
      (𝓝 (toWeakSpace ℝ H p)) := by
  obtain ⟨ha0, ha1, R, hRL, hR⟩ := hT
  have hfix_iff (p : H) : p ∈ fixedPoints T ↔ p ∈ fixedPoints R := by
    rw [mem_fixedPoints_iff, mem_fixedPoints_iff, hR p]
    constructor
    · intro h
      have he : a • (R p - p) = (1 - a) • p + a • R p - p := by module
      rw [h, sub_self] at he
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left ha0.ne')
    · intro h
      rw [h]
      module
  have hfix' : (fixedPoints R).Nonempty := hfix.mono fun p hp ↦ (hfix_iff p).mp hp
  have hθ (n : ℕ) : (fun _ : ℕ ↦ a) n ∈ Icc 0 1 := ⟨ha0.le, ha1.le⟩
  obtain ⟨⟨p, hp, hlim⟩, -⟩ := krasnoselskiiMann_weak_convergence (x₀ := x₀) hRL hfix' hθ
    (not_summable_const (mul_pos ha0 (sub_pos.mpr ha1)))
  have he (n : ℕ) : krasnoselskiiMann R (fun _ ↦ a) x₀ n = T^[n] x₀ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [krasnoselskiiMann_succ, ih, Function.iterate_succ_apply', hR (T^[n] x₀)]
  exact ⟨p, (hfix_iff p).mpr hp, by simpa only [he] using hlim⟩

alias averagedPicard_weakConvergence := OptimizationDynamics.IsAveraged.iterate_weak_convergence

end OptimizationDynamics
