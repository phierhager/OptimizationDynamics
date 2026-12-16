/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: actual recursively constructed trajectories and compact linear minima, the
shared smoothness theorem and VI gap certificate, and an attained objective minimum.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe
public import OptimizationDynamics.VI.Gap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.ForMathlib.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Primal and VI gap rates for the actual canonical Frank–Wolfe path -/

@[expose] public section

open Set
open Filter Topology
open scoped BigOperators

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

private lemma atom_gapLE (hC : IsCompact C) (hne : C.Nonempty) (x : E) :
    GapLE D C x (D x (x - frankWolfeAtom hC hne (D x))) := by
  intro y hy
  have hh := isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne (D x)) y hy
  simp only [map_sub]
  linarith

private lemma step_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x : E} (hx : x ∈ C)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (frankWolfeStep hC hne D η x) ≤
      f x - η * D x (x - frankWolfeAtom hC hne (D x)) +
        ((L : ℝ) * Metric.diam C ^ 2) / 2 * η ^ 2 := by
  let s := frankWolfeAtom hC hne (D x)
  let y := frankWolfeStep hC hne D η x
  have hy := frankWolfeStep_mem hC hne hconv D hη hx
  have hq := descentLemma_fderiv hconv hx hy hF hLip
  have hy_sub : y - x = η • (s - x) := by dsimp [y, s, frankWolfeStep]; module
  have hnorm : ‖y - x‖ ≤ η * Metric.diam C := by
    rw [hy_sub, norm_smul, Real.norm_of_nonneg hη.1]
    apply mul_le_mul_of_nonneg_left _ hη.1
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC.isBounded (frankWolfeAtom_mem hC hne (D x)) hx
  have hsquare := pow_le_pow_left₀ (norm_nonneg (y - x)) hnorm 2
  have hterm := mul_le_mul_of_nonneg_left hsquare (L.coe_nonneg : (0 : ℝ) ≤ L)
  have hlin : D x (y - x) = -η * D x (x - s) := by
    rw [hy_sub, map_smul, smul_eq_mul, map_sub, map_sub]
    ring
  change f y ≤ _ at hq ⊢
  rw [hlin] at hq
  dsimp only [s] at hq
  nlinarith only [hq, hterm]

private lemma one_step_sub_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x₀ z : E} (hx₀ : x₀ ∈ C) (hz : z ∈ C) (k : ℕ) :
    f (frankWolfe hC hne D x₀ (k + 1)) - f z ≤
      (1 - frankWolfeStepSize k) * (f (frankWolfe hC hne D x₀ k) - f z) +
        ((L : ℝ) * Metric.diam C ^ 2) / 2 * frankWolfeStepSize k ^ 2 := by
  let x := frankWolfe hC hne D x₀ k
  have hx := frankWolfe_mem hC hne hf.1 D hx₀ k
  have hq := step_objective_le hC hne hf.1 hF hLip hx
    ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
  have hgap := atom_gapLE (D := D) hC hne x hz
  have hsupp := hf.fderiv_apply_sub_le hx hz (hF _ hx)
  have hneg : D x (z - x) = -D x (x - z) := by rw [← map_neg, neg_sub]
  change D x (z - x) ≤ _ at hsupp
  rw [hneg] at hsupp
  have hmul := mul_le_mul_of_nonneg_left (show f x - f z ≤
    D x (x - frankWolfeAtom hC hne (D x)) by linarith) (frankWolfeStepSize_pos k).le
  change f (frankWolfeStep hC hne D (frankWolfeStepSize k) x) - f z ≤ _
  dsimp only [x] at hq hmul ⊢
  linarith

/-- The actual canonical path has objective error at most `2 L diam(C)^2/(n+2)`
against every feasible comparator for `n ≥ 1`. This differs from [paperlib2026z]
by constructing every linear minimum and iterate, and deriving the quadratic model
from the shared Lipschitz-derivative theorem rather than assuming curvature or a path.
The ambient real normed space need not be complete or finite dimensional; `L = 0` is allowed. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Objective error at most 2 L diam(C)^2/(n+2) for the actual canonical path")]
theorem frankWolfe_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x₀ z : E} (hx₀ : x₀ ∈ C) (hz : z ∈ C)
    {n : ℕ} (hn : 1 ≤ n) :
    f (frankWolfe hC hne D x₀ n) - f z ≤
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2) := by
  let A := (L : ℝ) * Metric.diam C ^ 2
  have hA : 0 ≤ A := by positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have h0 := one_step_sub_le hC hne hf hF hLip hx₀ hz 0
    rw [frankWolfeStepSize_zero] at h0
    norm_num at h0 ⊢
    linarith
  | succ m ihm =>
    have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
    have hstep := one_step_sub_le hC hne hf hF hLip hx₀ hz (m + 1)
    set d : ℝ := (m + 1 : ℕ) + 2
    have hd_pos : 0 < d := by positivity
    have hη_eq : frankWolfeStepSize (m + 1) = 2 / d := rfl
    have h1mη : 0 ≤ 1 - frankWolfeStepSize (m + 1) :=
      sub_nonneg.mpr (frankWolfeStepSize_le_one (m + 1))
    have hcomb : f (frankWolfe hC hne D x₀ (m + 1 + 1)) - f z ≤
        2 * A * (d - 1) / d ^ 2 := by
      have hm_step := mul_le_mul_of_nonneg_left hprev h1mη
      have halg : (1 - 2 / d) * (2 * A / d) + A / 2 * (2 / d) ^ 2 =
          2 * A * (d - 1) / d ^ 2 := by field_simp; ring
      rw [hη_eq] at hstep hm_step
      change _ ≤ (1 - 2 / d) * _ + A / 2 * (2 / d) ^ 2 at hstep
      linarith
    refine hcomb.trans ?_
    have hd_next : ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 := by simp only [d]; push_cast; ring
    rw [hd_next, div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    have hsq : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
    change 2 * A * (d - 1) * (d + 1) ≤ 2 * A * d ^ 2
    nlinarith

/-- Some actual iterate between `K` and `2K` has VI gap at most
`9 L diam(C)^2/(2(K+1))`. This differs from [paperlib2026z] by constructing the
objective minimum from compactness and continuity, using the actual canonical path,
and returning the existing `GapLE` certificate. No minimizer, oracle, scalar supremum,
curvature predicate, or trajectory is supplied. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := bestIterate)
    (rate := "VI gap at most 9 L diam(C)^2/(2(K+1)) at an actual iterate in [K,2K]")]
theorem frankWolfe_exists_gap_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x₀ : E} (hx₀ : x₀ ∈ C)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), GapLE D C (frankWolfe hC hne D x₀ k)
      (9 * ((L : ℝ) * Metric.diam C ^ 2) / (2 * ((K : ℝ) + 1))) := by
  classical
  let x := frankWolfe hC hne D x₀
  let A := (L : ℝ) * Metric.diam C ^ 2
  let g (k : ℕ) := D (x k) (x k - frankWolfeAtom hC hne (D (x k)))
  have hA : 0 ≤ A := by positivity
  have hx (k : ℕ) : x k ∈ C := frankWolfe_mem hC hne hf.1 D hx₀ k
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  have hIcc_ne : (Finset.Icc K (2 * K)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨kMin, hkMin, hleast⟩ := Finset.exists_min_image (Finset.Icc K (2 * K)) g hIcc_ne
  refine ⟨kMin, hkMin, (atom_gapLE hC hne (x kMin)).mono_bound ?_⟩
  set m := g kMin
  have hm : 0 ≤ m := by
    have hh := atom_gapLE (D := D) hC hne (x kMin) (hx kMin)
    simpa [m, g] using hh
  have hgap_step (k : ℕ) : frankWolfeStepSize k * g k ≤
      (f (x k) - f z) - (f (x (k + 1)) - f z) + A / 2 * frankWolfeStepSize k ^ 2 := by
    have hh := step_objective_le hC hne hf.1 hF hLip (hx k)
      ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
    change f (x (k + 1)) ≤ f (x k) - frankWolfeStepSize k * g k +
      A / 2 * frankWolfeStepSize k ^ 2 at hh
    linarith
  have hsum_lhs : m ≤ ∑ k ∈ Finset.Icc K (2 * K), frankWolfeStepSize k * g k := by
    have hh : ∑ _k ∈ Finset.Icc K (2 * K), (1 / ((K : ℝ) + 1)) * m ≤
        ∑ k ∈ Finset.Icc K (2 * K), frankWolfeStepSize k * g k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_hi : k ≤ 2 * K := (Finset.mem_Icc.mp hk).2
      have hstep : 1 / ((K : ℝ) + 1) ≤ frankWolfeStepSize k := by
        rw [frankWolfeStepSize, div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hk_hi
        linarith
      exact mul_le_mul hstep (hleast k hk) hm (frankWolfeStepSize_pos k).le
    rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - K = K + 1 by omega,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hh
    have heq : ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1) * m) = m := by field_simp
    rwa [heq] at hh
  have hsum_rhs : ∑ k ∈ Finset.Icc K (2 * K),
      ((f (x k) - f z) - (f (x (k + 1)) - f z) + A / 2 * frankWolfeStepSize k ^ 2) ≤
      2 * A / ((K : ℝ) + 2) + 2 * A * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have htel : ∑ k ∈ Finset.Icc K (2 * K),
        ((f (x k) - f z) - (f (x (k + 1)) - f z)) =
        (f (x K) - f z) - (f (x (2 * K + 1)) - f z) := by
      have hh := Finset.sum_Icc_sub (m := K) (n := 2 * K) (by omega)
        (fun k ↦ -(f (x k) - f z))
      simpa [sub_eq_add_neg, add_comm] using hh
    rw [htel]
    have hrate : f (x K) - f z ≤ 2 * A / ((K : ℝ) + 2) :=
      frankWolfe_objective_le hC hne hf hF hLip hx₀ hz hK
    have hend : 0 ≤ f (x (2 * K + 1)) - f z := sub_nonneg.mpr (hmin (hx _))
    have hsquare : ∑ k ∈ Finset.Icc K (2 * K), A / 2 * frankWolfeStepSize k ^ 2 ≤
        2 * A * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 := by
      have hh : ∑ k ∈ Finset.Icc K (2 * K), A / 2 * frankWolfeStepSize k ^ 2 ≤
          ∑ _k ∈ Finset.Icc K (2 * K), A / 2 * (2 / ((K : ℝ) + 2)) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lo : K ≤ k := (Finset.mem_Icc.mp hk).1
        have hstep : frankWolfeStepSize k ≤ 2 / ((K : ℝ) + 2) := by
          rw [frankWolfeStepSize]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right hk_lo 2
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (frankWolfeStepSize_pos k).le hstep 2) (by positivity)
      refine hh.trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - K = K + 1 by omega,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    linarith
  have hmid := hsum_lhs.trans ((Finset.sum_le_sum fun k _ ↦ hgap_step k).trans hsum_rhs)
  change m ≤ _
  refine hmid.trans ?_
  have heq : 2 * A / ((K : ℝ) + 2) + 2 * A * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 =
      2 * A * (2 * (K : ℝ) + 3) / ((K : ℝ) + 2) ^ 2 := by field_simp; ring
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hA, Nat.cast_nonneg (α := ℝ) K]

/-- Compactness constructs a minimum and the actual canonical objective values converge
to it. This differs from [paperlib2026z] by constructing the minimum and deriving the
limit from the proved actual-path rate, without an assumed optimizing trajectory. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual objective values converge to a constructed compact-domain minimum")]
theorem frankWolfe_exists_minimum_tendsto (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ z ∈ C, IsMinOn f C z ∧
      Tendsto (fun n ↦ f (frankWolfe hC hne D x₀ n)) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  refine ⟨z, hz, hmin, ?_⟩
  have hr : Tendsto (fun n : ℕ ↦
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ((L : ℝ) * Metric.diam C ^ 2))).comp
        (tendsto_add_atTop_nat 2)
  have hgap : Tendsto (fun n ↦ f (frankWolfe hC hne D x₀ n) - f z) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      sub_nonneg.mpr (hmin (frankWolfe_mem hC hne hf.1 D hx₀ n))) ?_ hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact frankWolfe_objective_le hC hne hf hF hLip hx₀ hz hn
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (f z)

end OptimizationDynamics
