/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Castaing
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableMaximum
import OptimizationDynamics.Foundations.Topology.SetValued
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Measurable selections beyond continuous or compact-fiber selection

The source need not have a topology. Moving unbounded closed rays have dense measurable
selectors; compact optimization admits discontinuous parameter costs and discontinuous
unique optimizers. Compactness alone does not replace continuity in the choice variable.
-/

open Set OptimizationDynamics.Correspondence OptimizationDynamics.ParametricOptimization

namespace OptimizationDynamicsTest.MeasurableSelection

private theorem lowerHemicontinuous_ray : LowerHemicontinuous (fun r : ℝ ↦ Ici r) := by
  have h := lowerHemicontinuous_parametricImage (Ici (0 : ℝ))
    (fun p : ℝ × ℝ ↦ p.1 + p.2) (by fun_prop)
  convert! h using 1
  funext r
  ext y
  constructor
  · intro hy
    change r ≤ y at hy
    exact ⟨y - r, by change 0 ≤ y - r; linarith, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    change 0 ≤ z at hz
    change r ≤ r + z
    exact le_add_of_nonneg_right hz

-- Arbitrary measurable source; no compactness or boundedness of the closed fibers.
example {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} (ha : Measurable a) :
    ∃ σ : ℕ → Ω → ℝ, (∀ n, Measurable (σ n)) ∧ (∀ n ω, a ω ≤ σ n ω) ∧
      ∀ ω, Ici (a ω) = closure (range fun n ↦ σ n ω) := by
  have hm := IsEffrosMeasurable.comp_measurable
    (isEffrosMeasurable_of_lowerHemicontinuous lowerHemicontinuous_ray) ha
  exact exists_castaing_seq (Φ := fun ω ↦ Ici (a ω))
    (fun ω ↦ ⟨a ω, by change a ω ≤ a ω; exact le_refl _⟩) (fun _ ↦ isClosed_Ici) hm

-- Empty parameter and target spaces require no artificial nonempty-target hypothesis.
example : ∃ f : Empty → Empty, Measurable f ∧ ∀ x, f x ∈ (∅ : Set Empty) := by
  exact exists_measurable_forall_mem (fun x ↦ nomatch x) (fun x ↦ nomatch x)
    (isEffrosMeasurable_const ∅)

private noncomputable def signal (r : ℝ) : ℝ := if r = 0 then 1 else 0

private theorem signal_measurable : Measurable signal :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

private theorem signal_mem (r : ℝ) : signal r ∈ Icc (0 : ℝ) 1 := by
  by_cases h : r = 0 <;> simp [signal, h]

private theorem cost_measurable (x : ℝ) :
    Measurable (fun r ↦ -(x - signal r) ^ 2) :=
  ((measurable_const.sub signal_measurable).pow_const 2).neg

private theorem cost_continuous (r : ℝ) : Continuous (fun x : ℝ ↦ -(x - signal r) ^ 2) := by
  fun_prop

private theorem maximizer_eq_signal {r x : ℝ}
    (hx : x ∈ maximizers (fun _ : ℝ ↦ Icc (0 : ℝ) 1)
      (Function.uncurry (fun r x ↦ -(x - signal r) ^ 2)) r) : x = signal r := by
  have hv := (mem_maximizers _ _).mp hx
  have h := le_maximumValue_const isCompact_Icc
    (fun r ↦ (cost_continuous r).continuousOn) r (signal_mem r)
  rw [← hv.2] at h
  change -(signal r - signal r) ^ 2 ≤ -(x - signal r) ^ 2 at h
  have he : (x - signal r) ^ 2 = 0 := by nlinarith [sq_nonneg (x - signal r)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

-- The theorem constructs a measurable optimizer even though the unique optimizer jumps at zero.
example : ∃ σ : ℝ → ℝ, Measurable σ ∧ ∀ r, σ r = signal r := by
  obtain ⟨σ, hm, hσ⟩ := exists_measurable_maximizer_const isCompact_Icc
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by simp⟩)
    (fun x _ ↦ cost_measurable x) (fun r ↦ (cost_continuous r).continuousOn)
  exact ⟨σ, hm, fun r ↦ maximizer_eq_signal (hσ r)⟩

-- No continuous optimizer exists for the same compact, uniquely optimized problem.
example : ¬ ∃ σ : ℝ → ℝ, Continuous σ ∧ ∀ r,
    σ r ∈ maximizers (fun _ : ℝ ↦ Icc (0 : ℝ) 1)
      (Function.uncurry (fun r x ↦ -(x - signal r) ^ 2)) r := by
  rintro ⟨σ, hc, hσ⟩
  have he : σ = signal := funext fun r ↦ maximizer_eq_signal (hσ r)
  have hs : IsOpen (signal ⁻¹' Ioi (1 / 2 : ℝ)) := he ▸ isOpen_Ioi.preimage hc
  have hpre : signal ⁻¹' Ioi (1 / 2 : ℝ) = {0} := by
    ext r
    by_cases h : r = 0 <;> norm_num [signal, h]
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ hs)

-- A source with no topology, and continuity only on the feasible set, still admit minimizers.
example {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} (ha : Measurable a) :
    ∃ σ : Ω → ℝ, Measurable σ ∧ ∀ ω,
      σ ω ∈ minimizers (fun _ : Ω ↦ Icc (0 : ℝ) 1)
        (Function.uncurry (fun ω x ↦ if x ∈ Icc (0 : ℝ) 1 then (x - a ω) ^ 2 else x)) ω := by
  apply exists_measurable_minimizer_const isCompact_Icc ⟨0, by simp⟩
  · intro x hx
    have hm : Measurable (fun ω ↦ (x - a ω) ^ 2) :=
      ((show Measurable (fun _ : Ω ↦ x) from measurable_const).sub ha).pow_const 2
    simpa only [ite_eq_left hx] using hm
  · intro ω
    apply (show ContinuousOn (fun x : ℝ ↦ (x - a ω) ^ 2) (Icc 0 1) by fun_prop).congr
    intro x hx
    simp only [ite_eq_left hx]

-- Dropping choice continuity permits nonattainment even on the compact interval.
example : ¬ ∃ x ∈ Icc (0 : ℝ) 1, IsMaxOn (fun y : ℝ ↦ if y < 1 then y else 0)
    (Icc 0 1) x := by
  rintro ⟨x, hx, hmax⟩
  by_cases h : x < 1
  · have hy : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
    have hlt : (x + 1) / 2 < 1 := by linarith
    have hb := hmax hy
    change (if (x + 1) / 2 < 1 then (x + 1) / 2 else 0) ≤
      (if x < 1 then x else 0) at hb
    simp only [ite_eq_left h, ite_eq_left hlt] at hb
    linarith
  · have hb := hmax (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    change (if (1 / 2 : ℝ) < 1 then 1 / 2 else 0) ≤ (if x < 1 then x else 0) at hb
    norm_num [ite_eq_right h] at hb

end OptimizationDynamicsTest.MeasurableSelection
