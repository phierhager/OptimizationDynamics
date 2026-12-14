/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.VI.KKT.Basic
import OptimizationDynamics.VI.KKT.Saddle

/-!
# KKT multipliers under Slater's condition

Slater's condition gives multipliers at a primal minimizer by separating the open
strict upper image of the objective and constraint values.
-/

@[expose] public section

open Set Filter Topology
open Finset hiding Ici mem_Ici

namespace OptimizationDynamics.VI

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

variable {s : Set E} {f : E → ℝ} {g : I → E → ℝ} {x : E} {μ : I → ℝ}

/-- Slater's condition supplies nonnegative KKT multipliers at every attained
minimum of the convex inequality program. This is the finite-constraint
separation argument in [rockafellar1970b] with the base set kept in the
stationarity condition. -/
@[main_result, cite rockafellar1970b "Section 28, existence of Kuhn–Tucker vectors"
  (relation := specializes)]
theorem _root_.OptimizationDynamics.slater_kktMultiplierExistence
    (hf : ConvexOn ℝ s f) (hg : ∀ i, ConvexOn ℝ s (g i))
    (hdf : DifferentiableAt ℝ f x) (hdg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hx : x ∈ s) (hfeas : ∀ i, g i x ≤ 0) (hmin : IsMinOn f {y ∈ s | ∀ i, g i y ≤ 0} x)
    (hslater : ∃ z ∈ s, ∀ i, g i z < 0) :
    ∃ μ : I → ℝ, IsInequalityKKT s f g x μ := by
  classical
  let W := ℝ × (I → ℝ)
  let U : Set W := {w | ∃ y ∈ s, f y - f x < w.1 ∧ ∀ i, g i y < w.2 i}
  have hUopen : IsOpen U := by
    have hUeq : U = ⋃ y : s, {w : W | f y - f x < w.1} ∩ ⋂ i, {w | g i y < w.2 i} := by
      ext w
      simp only [U, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Subtype.exists]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩⟩
    rw [hUeq]
    exact isOpen_iUnion (fun y ↦ (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
        ((continuous_apply i).comp continuous_snd)))
  have hUconv : Convex ℝ U := by
    rintro a ⟨y, hy, hya, hga⟩ b ⟨z, hz, hzb, hgz⟩ c d hc hd hcd
    refine ⟨c • y + d • z, hf.1 hy hz hc hd hcd, ?_, fun i ↦ ?_⟩
    · change f (c • y + d • z) - f x < c * a.1 + d * b.1
      have hh := hf.2 hy hz hc hd hcd
      simp only [smul_eq_mul] at hh
      have hlt : c * (f y - f x) + d * (f z - f x) < c * a.1 + d * b.1 := by
        rcases hc.eq_or_lt with hc₀ | hc₀
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hya.le hc)
            (mul_lt_mul_of_pos_left hzb (by linarith))
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hya hc₀)
            (mul_le_mul_of_nonneg_left hzb.le hd)
      nlinarith only [hh, hlt, congrArg (· * f x) hcd]
    · change g i (c • y + d • z) < c * a.2 i + d * b.2 i
      have hh := (hg i).2 hy hz hc hd hcd
      simp only [smul_eq_mul] at hh
      apply hh.trans_lt
      rcases hc.eq_or_lt with hc₀ | hc₀
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hga i).le hc)
          (mul_lt_mul_of_pos_left (hgz i) (by linarith))
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hga i) hc₀)
          (mul_le_mul_of_nonneg_left (hgz i).le hd)
  have hno : (0 : W) ∉ U := by
    rintro ⟨y, hy, hval, hgy⟩
    have hh : f x ≤ f y := hmin ⟨hy, fun i ↦ le_of_lt (hgy i)⟩
    change f y - f x < 0 at hval
    linarith
  obtain ⟨P, hP⟩ := geometric_hahn_banach_open_point hUconv hUopen hno
  let L : StrongDual ℝ W := -P
  have hL (w : W) (hw : w ∈ U) : 0 < L w := by
    have hh := hP w hw
    rw [map_zero] at hh
    exact neg_pos.mpr hh
  let B (y : E) : W := (f y - f x, fun i ↦ g i y)
  let e : W := (1, fun _ ↦ 1)
  have hB (y : E) (hy : y ∈ s) : 0 ≤ L (B y) := by
    have hlim : Tendsto (fun ε : ℝ ↦ L (B y + ε • e)) (𝓝[>] 0) (𝓝 (L (B y))) := by
      have hc : Continuous (fun ε : ℝ ↦ L (B y + ε • e)) :=
        L.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hh := hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Ioi 0)
      simpa only [zero_smul, add_zero] using hh.tendsto
    apply ge_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    apply (hL _ ⟨y, hy, ?_, fun i ↦ ?_⟩).le
    · change f y - f x < f y - f x + ε * 1
      linarith only [show 0 < ε from hε]
    · change g i y < g i y + ε * 1
      linarith only [show 0 < ε from hε]
  have hdir (a : W) (ha₁ : 0 ≤ a.1) (ha₂ : ∀ i, 0 ≤ a.2 i) : 0 ≤ L a := by
    by_contra! hneg
    let w : W := (1, fun i ↦ g i x + 1)
    have hw : w ∈ U := ⟨x, hx, by simp [w], fun i ↦ by simp [w]⟩
    let r := L w / (-L a) + 1
    have hr : 0 < r := add_pos_of_nonneg_of_pos
      (div_nonneg (hL w hw).le (neg_pos.mpr hneg).le) one_pos
    have hwr : w + r • a ∈ U := by
      refine ⟨x, hx, ?_, fun i ↦ ?_⟩
      · change f x - f x < 1 + r * a.1
        linarith only [mul_nonneg hr.le ha₁]
      · change g i x < g i x + 1 + r * a.2 i
        linarith only [mul_nonneg hr.le (ha₂ i)]
    have hh := hL _ hwr
    rw [map_add, map_smul, smul_eq_mul] at hh
    have hrval : r * (-L a) = L w + (-L a) := by
      dsimp [r]
      rw [add_mul, div_mul_cancel₀ _ (neg_pos.mpr hneg).ne', one_mul]
    linarith only [hh, hrval, hneg]
  let e₀ : W := (1, 0)
  let ei (i : I) : W := (0, Pi.single i 1)
  let r := L e₀
  have hr₀ : 0 ≤ r := hdir e₀ zero_le_one fun _ ↦ le_rfl
  have hr : 0 < r := by
    by_contra! hle
    obtain ⟨z, hz, hgz⟩ := hslater
    have hpos := hL ((f z - f x + 1) • e₀) ⟨z, hz,
      by change f z - f x < (f z - f x + 1) * 1; linarith,
      fun i ↦ by
        change g i z < (f z - f x + 1) * 0
        rw [mul_zero]
        exact hgz i⟩
    have hzero : r = 0 := le_antisymm hle hr₀
    rw [map_smul, smul_eq_mul, show L e₀ = 0 from hzero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  let μ : I → ℝ := fun i ↦ L (ei i) / r
  have hμ : 0 ≤ μ := fun i ↦ div_nonneg
    (hdir (ei i) le_rfl fun j ↦ by
      change 0 ≤ (Pi.single i 1 : I → ℝ) j
      simp only [Pi.single_apply]
      split_ifs <;> norm_num) hr.le
  have hcoords (w : W) : L w = r * w.1 + ∑ i, L (ei i) * w.2 i := by
    have hw : w = w.1 • e₀ + ∑ i, w.2 i • ei i := by
      apply Prod.ext
      · change w.1 = w.1 * 1 + (∑ i, (w.2 i • ei i)).1
        rw [Prod.fst_sum]
        simp only [show ∀ i, (w.2 i • ei i).1 = 0 from fun i ↦ mul_zero (w.2 i),
          sum_const_zero, add_zero, mul_one]
      · rw [Prod.snd_add, Prod.snd_sum]
        have h₀ : (w.1 • e₀).2 = 0 := smul_zero _
        have h₁ (i : I) : (w.2 i • ei i).2 = (Pi.single i (w.2 i) : I → ℝ) := by
          change w.2 i • (Pi.single i (1 : ℝ) : I → ℝ) = _
          funext j
          simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs <;> simp
        simp only [h₀, h₁, zero_add]
        symm
        exact Finset.univ_sum_single w.2
    conv_lhs => rw [hw]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, r, mul_comm]
  have hval (y : E) (hy : y ∈ s) : f x ≤ inequalityLagrangian f g y μ := by
    have hh := hB y hy
    rw [hcoords] at hh
    change 0 ≤ r * (f y - f x) + ∑ i, L (ei i) * g i y at hh
    have hc (i : I) : r * (μ i * g i y) = L (ei i) * g i y := by
      dsimp [μ]
      field_simp [hr.ne']
    have hv : r * (inequalityLagrangian f g y μ - f x) =
        r * (f y - f x) + ∑ i, L (ei i) * g i y := by
      rw [inequalityLagrangian, add_sub_right_comm, mul_add, mul_sum]
      simp only [hc]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rwa [hv]) hr)
  have hsad : IsSaddlePointOn s (Ici 0) (inequalityLagrangian f g) x μ := by
    intro y hy ν hν
    have hsum : ∑ i, ν i * g i x ≤ 0 := sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hν i) (hfeas i)
    exact (add_le_of_nonpos_right hsum : inequalityLagrangian f g x ν ≤ f x).trans (hval y hy)
  have hdiff : DifferentiableAt ℝ (fun y ↦ inequalityLagrangian f g y μ) x := by
    exact hdf.add (DifferentiableAt.fun_sum fun i _ ↦ (hdg i).const_mul (μ i))
  exact ⟨μ, (kkt_iff_lagrangianSaddlePoint hf hg hdiff).mpr ⟨hx, hμ, hsad⟩⟩

end OptimizationDynamics.VI

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias VI.exists_isInequalityKKT_of_slater := slater_kktMultiplierExistence

@[deprecated (since := "2026-12-13")]
alias exists_isInequalityKKT_of_slater := slater_kktMultiplierExistence

end OptimizationDynamics
