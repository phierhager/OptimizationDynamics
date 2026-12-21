/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.HJB
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# HJB Crandall–Lions Comparison Principle and Uniqueness

This module formalizes **13.21** (uniqueness/comparison half) for deterministic Bolza optimal
control:

* `hjb_viscosity_comparison_uniqueness`: Crandall–Lions variable-doubling comparison principle on
  `[0, T] × H` for bounded uniformly continuous viscosity sub/supersolutions in finite-dimensional
  real Hilbert spaces.
* `hjb_viscosity_uniqueness`: Uniqueness of bounded uniformly continuous viscosity solutions of the
  backward terminal-value HJB problem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics
namespace OptimalControl

/-! ### 13.21 Crandall–Lions Comparison Principle and Uniqueness -/

section ViscosityComparison

section HilbertHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
lemma hasDerivAt_sub_sq (s₀ t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r - s₀) ^ 2) (2 * (t - s₀)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r - s₀) 1 t := (hasDerivAt_id t).sub_const s₀
  exact (HasDerivAt.pow h1 2).congr_deriv (by simp)

lemma hasFDerivAt_norm_sq_sub (y₀ x : H) :
    HasFDerivAt (fun z : H ↦ ‖z - y₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - y₀)) x := by
  have h1 : HasFDerivAt (fun z : H ↦ z - y₀) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const y₀
  have h2 := HasFDerivAt.inner ℝ h1 h1
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [fderivInnerCLM_apply, _root_.smul_apply, innerSL_apply_apply,
      real_inner_comm (x - y₀) v, inner_sub_left]
    ring
  · exact (real_inner_self_eq_norm_sq (z - y₀)).symm

lemma contDiff_norm_sq_sub (y₀ : H) :
    ContDiff ℝ 1 (fun z : H ↦ ‖z - y₀‖ ^ 2) := by
  have heq : (fun z : H ↦ ‖z - y₀‖ ^ 2) = fun z : H ↦ ⟪z - y₀, z - y₀⟫_ℝ :=
    funext fun z ↦ (real_inner_self_eq_norm_sq (z - y₀)).symm
  rw [heq]
  exact ContDiff.inner ℝ (contDiff_id.sub contDiff_const) (contDiff_id.sub contDiff_const)

lemma hasJointDeriv_barrier (δ lam T : ℝ) (t : ℝ) (x : H) :
    HasJointDeriv
      (fun r z ↦ δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2))
      (fun r z ↦ -lam * (δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2)))
      (fun r z ↦ (2 * δ * Real.exp (lam * (T - r))) • z)
      t x := by
  let a : ℝ → ℝ := fun r ↦ δ * Real.exp (lam * (T - r))
  let g : H → ℝ := fun z ↦ 1 + ‖z‖ ^ 2
  have ha : HasDerivAt a (-lam * a t) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ lam * (T - r)) (-lam) t := by
      have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1) t := (hasDerivAt_id t).const_sub T
      convert hsub.const_mul lam using 1; ring
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (lam * (T - r)))
        (Real.exp (lam * (T - t)) * (-lam)) t := (Real.hasDerivAt_exp _).comp t h1
    exact (hexp.const_mul δ).congr_deriv (by dsimp [a]; ring)
  have hg : HasFDerivAt g ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 := (hasFDerivAt_norm_sq_sub (0 : H) x).const_add (1 : ℝ)
    simpa [g, sub_zero] using h0
  have haF : HasFDerivAt (fun p : ℝ × H ↦ a p.1)
      ((-lam * a t) • ContinuousLinearMap.fst ℝ ℝ H) (t, x) := by
    have hcomp := ha.hasFDerivAt.comp (t, x) (ContinuousLinearMap.fst ℝ ℝ H).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
    simp [_root_.smul_apply, smul_eq_mul, mul_comm]
  have hgF : HasFDerivAt (g ∘ ContinuousLinearMap.snd ℝ ℝ H)
      (((2 : ℝ) • innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ H)) (t, x) :=
    hg.comp (t, x) (ContinuousLinearMap.snd ℝ ℝ H).hasFDerivAt
  have hmul := haF.mul hgF
  refine hmul.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  dsimp only [a, g, Function.comp]
  ring

lemma contDiff_barrier (δ lam T : ℝ) :
    ContDiff ℝ 1
      (Function.uncurry fun r (z : H) ↦ δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2)) := by
  have heq : (Function.uncurry fun r (z : H) ↦ δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2)) =
      fun p : ℝ × H ↦ (δ * Real.exp (lam * (T - p.1))) * (1 + ‖p.2 - 0‖ ^ 2) := by
    ext ⟨r, z⟩; simp [sub_zero]
  rw [heq]
  have ha : ContDiff ℝ 1 (fun p : ℝ × H ↦ δ * Real.exp (lam * (T - p.1))) :=
    contDiff_const.mul (ContDiff.exp (contDiff_const.mul (contDiff_const.sub contDiff_fst)))
  have hg : ContDiff ℝ 1 (fun p : ℝ × H ↦ 1 + ‖p.2 - 0‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq_sub (0 : H)).comp contDiff_snd)
  exact ha.mul hg

lemma hasJointDeriv_doubling_phi
    (c₀ ε δ lam T η s₀ t : ℝ) (y₀ x : H) :
    HasJointDeriv
      (fun r z ↦ c₀ + (1 / (2 * ε)) * (‖z - y₀‖ ^ 2 + (r - s₀) ^ 2) +
        δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2) - η * r - η * s₀)
      (fun r z ↦ (t - s₀) / ε -
        lam * (δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2)) - η)
      (fun r z ↦ (1 / ε) • (x - y₀) +
        (2 * δ * Real.exp (lam * (T - r))) • z)
      t x := by
  have h1 : HasJointDeriv (fun _ (_ : H) ↦ c₀ - η * s₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) t x := by
    simpa [HasJointDeriv] using hasFDerivAt_const (𝕜 := ℝ) (c₀ - η * s₀) (t, x)
  have h2 : HasJointDeriv
      (fun r z ↦ (1 / (2 * ε)) * (‖z - y₀‖ ^ 2 + (r - s₀) ^ 2))
      (fun _ _ ↦ (t - s₀) / ε) (fun _ _ ↦ (1 / ε) • (x - y₀)) t x := by
    have hz := (hasFDerivAt_norm_sq_sub y₀ x).comp (t, x)
      (ContinuousLinearMap.snd ℝ ℝ H).hasFDerivAt
    have hr := (hasDerivAt_sub_sq s₀ t).hasFDerivAt.comp (t, x)
      (ContinuousLinearMap.fst ℝ ℝ H).hasFDerivAt
    have hsum := (hz.add hr).const_mul (1 / (2 * ε))
    refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp, Pi.add_apply]; rfl)
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  have h3 := hasJointDeriv_barrier δ lam T t x
  have h4 : HasJointDeriv (fun r (_ : H) ↦ η * r) (fun _ _ ↦ η) (fun _ _ ↦ 0) t x := by
    have hf := (hasDerivAt_id t).const_mul η
    have hF := hf.hasFDerivAt.comp (t, x) (ContinuousLinearMap.fst ℝ ℝ H).hasFDerivAt
    refine hF.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
    simp [_root_.smul_apply, smul_eq_mul, mul_comm]
  have hcomb := ((h1.add h2).add h3).sub h4
  refine (hcomb.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
    dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  ring

lemma hasJointDeriv_doubling_psi
    (c₀ ε δ lam T η t₀ s : ℝ) (x₀ y : H) :
    HasJointDeriv
      (fun r z ↦ c₀ - (1 / (2 * ε)) * (‖x₀ - z‖ ^ 2 + (t₀ - r) ^ 2) -
        δ * Real.exp (lam * (T - t₀)) * (1 + ‖x₀‖ ^ 2) -
        δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2) + η * t₀ + η * r)
      (fun r z ↦ (t₀ - s) / ε +
        lam * (δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2)) + η)
      (fun r z ↦ (1 / ε) • (x₀ - y) -
        (2 * δ * Real.exp (lam * (T - r))) • z)
      s y := by
  let k₀ := c₀ - δ * Real.exp (lam * (T - t₀)) * (1 + ‖x₀‖ ^ 2) + η * t₀
  have h1 : HasJointDeriv (fun _ (_ : H) ↦ k₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) s y := by
    simpa [HasJointDeriv] using hasFDerivAt_const k₀ (s, y)
  have h2 : HasJointDeriv
      (fun r z ↦ (1 / (2 * ε)) * (‖z - x₀‖ ^ 2 + (r - t₀) ^ 2))
      (fun _ _ ↦ (s - t₀) / ε) (fun _ _ ↦ (1 / ε) • (y - x₀)) s y := by
    have hz := (hasFDerivAt_norm_sq_sub x₀ y).comp (s, y)
      (ContinuousLinearMap.snd ℝ ℝ H).hasFDerivAt
    have hr := (hasDerivAt_sub_sq t₀ s).hasFDerivAt.comp (s, y)
      (ContinuousLinearMap.fst ℝ ℝ H).hasFDerivAt
    have hsum := (hz.add hr).const_mul (1 / (2 * ε))
    refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp, Pi.add_apply]; rfl)
    refine ContinuousLinearMap.ext fun ⟨ds, dy⟩ ↦ ?_
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  have h3 := hasJointDeriv_barrier δ lam T s y
  have h4 : HasJointDeriv (fun r (_ : H) ↦ η * r) (fun _ _ ↦ η) (fun _ _ ↦ 0) s y := by
    have hf := (hasDerivAt_id s).const_mul η
    have hF := hf.hasFDerivAt.comp (s, y) (ContinuousLinearMap.fst ℝ ℝ H).hasFDerivAt
    refine hF.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨ds, dy⟩ ↦ ?_
    simp [_root_.smul_apply, smul_eq_mul, mul_comm]
  have hcomb := ((h1.sub h2).sub h3).add h4
  refine (hcomb.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  · refine ContinuousLinearMap.ext fun ⟨ds, dy⟩ ↦ ?_
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_zero_left,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  · dsimp only [k₀, Pi.add_apply, Pi.sub_apply]
    rw [norm_sub_rev p.2 x₀]
    ring

lemma hjbHamiltonian_diff_le {U : Type*} (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (U_set : Set U) (hU_ne : U_set.Nonempty)
    {t s : ℝ} {x y p q : H}
    (h1_bdd : BddBelow ((fun v ↦ ⟪p, f t x v⟫_ℝ + L t x v) '' U_set))
    (_h2_bdd : BddBelow ((fun v ↦ ⟪q, f s y v⟫_ℝ + L s y v) '' U_set))
    {C : ℝ}
    (hpt : ∀ v ∈ U_set, (⟪p, f t x v⟫_ℝ + L t x v) - (⟪q, f s y v⟫_ℝ + L s y v) ≤ C) :
    hjbHamiltonian f L U_set t x p - hjbHamiltonian f L U_set s y q ≤ C := by
  dsimp only [hjbHamiltonian]
  refine le_of_forall_pos_lt_add fun α hα ↦ ?_
  have hS2_ne : ((fun v ↦ ⟪q, f s y v⟫_ℝ + L s y v) '' U_set).Nonempty := hU_ne.image _
  obtain ⟨r2, ⟨v, hvU, rfl⟩, hr2⟩ := exists_lt_of_csInf_lt hS2_ne (lt_add_of_pos_right _ hα)
  have hr1 : sInf ((fun v ↦ ⟪p, f t x v⟫_ℝ + L t x v) '' U_set) ≤ ⟪p, f t x v⟫_ℝ + L t x v :=
    csInf_le h1_bdd ⟨v, hvU, rfl⟩
  linarith [hpt v hvU]

private def doublingBarrier (δ lam T : ℝ) (r : ℝ) (z : H) : ℝ :=
  δ * Real.exp (lam * (T - r)) * (1 + ‖z‖ ^ 2)

private def doublingPsi (u v : ℝ → H → ℝ) (δ lam T η ε : ℝ)
    (p : (ℝ × H) × (ℝ × H)) : ℝ :=
  u p.1.1 p.1.2 - v p.2.1 p.2.2 -
    (1 / (2 * ε)) * (‖p.1.2 - p.2.2‖ ^ 2 + (p.1.1 - p.2.1) ^ 2) -
    doublingBarrier δ lam T p.1.1 p.1.2 - doublingBarrier δ lam T p.2.1 p.2.2 +
    η * p.1.1 + η * p.2.1

omit [InnerProductSpace ℝ H] in
private lemma doublingBarrier_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (lam T r : ℝ) (z : H) :
    0 ≤ doublingBarrier δ lam T r z := by
  dsimp [doublingBarrier]; positivity

omit [InnerProductSpace ℝ H] in
private lemma doublingBarrier_ge {δ : ℝ} (hδ : 0 ≤ δ) {lam T r : ℝ} (hlam : 0 ≤ lam)
    (hr : r ≤ T) (z : H) :
    δ * (1 + ‖z‖ ^ 2) ≤ doublingBarrier δ lam T r z := by
  dsimp [doublingBarrier]
  have hexp : 1 ≤ Real.exp (lam * (T - r)) :=
    Real.one_le_exp (mul_nonneg hlam (sub_nonneg.mpr hr))
  have hmul : δ ≤ δ * Real.exp (lam * (T - r)) := by
    simpa using mul_le_mul_of_nonneg_left hexp hδ
  exact mul_le_mul_of_nonneg_right hmul (by positivity)

omit [InnerProductSpace ℝ H] in
private lemma doublingPsi_le_bound {u v : ℝ → H → ℝ} {T δ lam η ε M_u M_v : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hη : 0 ≤ η)
    {p : (ℝ × H) × (ℝ × H)} (hp1 : p.1.1 ∈ Icc 0 T) (hp2 : p.2.1 ∈ Icc 0 T)
    (hu : |u p.1.1 p.1.2| ≤ M_u) (hv : |v p.2.1 p.2.2| ≤ M_v) :
    doublingPsi u v δ lam T η ε p ≤ M_u + M_v + 2 * η * T := by
  have hb1 := doublingBarrier_nonneg hδ lam T p.1.1 p.1.2
  have hb2 := doublingBarrier_nonneg hδ lam T p.2.1 p.2.2
  have hu_le : u p.1.1 p.1.2 ≤ M_u := (abs_le.mp hu).2
  have hv_ge : -M_v ≤ v p.2.1 p.2.2 := (abs_le.mp hv).1
  have hη_le : η * p.1.1 + η * p.2.1 ≤ 2 * η * T := by nlinarith [hp1.2, hp2.2]
  have hpen_nn : 0 ≤ (1 / (2 * ε)) * (‖p.1.2 - p.2.2‖ ^ 2 + (p.1.1 - p.2.1) ^ 2) := by positivity
  dsimp [doublingPsi]; linarith

omit [InnerProductSpace ℝ H] in
private lemma doublingPsi_continuousOn
    (u v : ℝ → H → ℝ) (T δ lam η ε R : ℝ)
    (hu_uc : UniformContinuousOn (Function.uncurry u) ((Icc 0 T) ×ˢ univ))
    (hv_uc : UniformContinuousOn (Function.uncurry v) ((Icc 0 T) ×ˢ univ)) :
    let K : Set (ℝ × H) := Icc 0 T ×ˢ Metric.closedBall (0 : H) R
    ContinuousOn (doublingPsi u v δ lam T η ε) (K ×ˢ K) := by
  intro K
  have hu_c : ContinuousOn (fun p : (ℝ × H) × (ℝ × H) ↦ u p.1.1 p.1.2) (K ×ˢ K) :=
    hu_uc.continuousOn.comp continuous_fst.continuousOn fun p hp ↦ ⟨hp.1.1, mem_univ _⟩
  have hv_c : ContinuousOn (fun p : (ℝ × H) × (ℝ × H) ↦ v p.2.1 p.2.2) (K ×ˢ K) :=
    hv_uc.continuousOn.comp continuous_snd.continuousOn fun p hp ↦ ⟨hp.2.1, mem_univ _⟩
  have hpen_c : Continuous (fun p : (ℝ × H) × (ℝ × H) ↦
      (1 / (2 * ε)) * (‖p.1.2 - p.2.2‖ ^ 2 + (p.1.1 - p.2.1) ^ 2)) :=
    continuous_const.mul
      (((((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd)).norm).pow 2).add
        (((continuous_fst.comp continuous_fst).sub
          (continuous_fst.comp continuous_snd)).pow 2))
  have hb1_c : Continuous (fun p : (ℝ × H) × (ℝ × H) ↦ doublingBarrier δ lam T p.1.1 p.1.2) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (continuous_fst.comp continuous_fst))))).mul
      (continuous_const.add (((continuous_snd.comp continuous_fst).norm).pow 2))
  have hb2_c : Continuous (fun p : (ℝ × H) × (ℝ × H) ↦ doublingBarrier δ lam T p.2.1 p.2.2) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (continuous_fst.comp continuous_snd))))).mul
      (continuous_const.add (((continuous_snd.comp continuous_snd).norm).pow 2))
  have hlin1_c : Continuous (fun p : (ℝ × H) × (ℝ × H) ↦ η * p.1.1) :=
    continuous_const.mul (continuous_fst.comp continuous_fst)
  have hlin2_c : Continuous (fun p : (ℝ × H) × (ℝ × H) ↦ η * p.2.1) :=
    continuous_const.mul (continuous_fst.comp continuous_snd)
  exact (((((hu_c.sub hv_c).sub hpen_c.continuousOn).sub hb1_c.continuousOn).sub
    hb2_c.continuousOn).add hlin1_c.continuousOn).add hlin2_c.continuousOn

end HilbertHelpers

/-- **13.21 Crandall–Lions Comparison Principle for Viscosity Sub/Supersolutions.**
In a finite-dimensional real Hilbert space `H` (`[0, T]` with `T ≥ 0`), let `u` be a bounded
uniformly continuous viscosity subsolution and `v` be a bounded uniformly continuous viscosity
supersolution of the backward terminal-value HJB equation with `u(T, ·) ≤ v(T, ·)`. Under linear
growth + joint Lipschitz continuity of `f` and uniform continuity of `L` uniformly in `v ∈ U_set`,
comparison holds on all of `[0, T] × H`: `u(t, x) ≤ v(t, x)`. -/
@[main_result, folklore]
theorem hjb_viscosity_comparison_uniqueness
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (U_set : Set U) (T : ℝ) (_hT : 0 ≤ T)
    (hU_ne : U_set.Nonempty)
    (u v : ℝ → H → ℝ)
    (hu_sub : IsHJBViscositySubsolution f L U_set T u)
    (hv_sup : IsHJBViscositySupersolution f L U_set T v)
    (huv_term : ∀ x : H, u T x ≤ v T x)
    (hu_bdd : ∃ M_u : ℝ, ∀ t ∈ Icc 0 T, ∀ x : H, |u t x| ≤ M_u)
    (hv_bdd : ∃ M_v : ℝ, ∀ t ∈ Icc 0 T, ∀ x : H, |v t x| ≤ M_v)
    (hu_uc : UniformContinuousOn (Function.uncurry u) ((Icc 0 T) ×ˢ univ))
    (hv_uc : UniformContinuousOn (Function.uncurry v) ((Icc 0 T) ×ˢ univ))
    (hf_growth : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ t ∈ Icc 0 T, ∀ x : H, ∀ w ∈ U_set,
      ‖f t x w‖ ≤ K₀ * (1 + ‖x‖))
    (hf_lip : ∃ K_f : ℝ, 0 ≤ K_f ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : H, ∀ w ∈ U_set,
      ‖f t x w - f s y w‖ ≤ K_f * (|t - s| + ‖x - y‖))
    (hL_uc : ∀ ε > 0, ∃ r > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : H, ∀ w ∈ U_set,
      |t - s| + ‖x - y‖ ≤ r → |L t x w - L s y w| ≤ ε)
    (hH_bdd : ∀ t ∈ Ico 0 T, ∀ x p : H,
      BddBelow ((fun w ↦ ⟪p, f t x w⟫_ℝ + L t x w) '' U_set)) :
    ∀ t ∈ Icc 0 T, ∀ x : H, u t x ≤ v t x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀, x₀, hgt⟩ := hnot
  set c : ℝ := u t₀ x₀ - v t₀ x₀
  have hc_pos : 0 < c := sub_pos.mpr hgt
  obtain ⟨M_u, hMu⟩ := hu_bdd
  obtain ⟨M_v, hMv⟩ := hv_bdd
  have hMu_nn : 0 ≤ M_u := (abs_nonneg (u t₀ x₀)).trans (hMu t₀ ht₀ x₀)
  have hMv_nn : 0 ≤ M_v := (abs_nonneg (v t₀ x₀)).trans (hMv t₀ ht₀ x₀)
  obtain ⟨K₀, hK₀, hf_bd⟩ := hf_growth
  obtain ⟨K_f, hKf, hf_lip_bd⟩ := hf_lip
  obtain ⟨lam, hlam_eq⟩ : ∃ lam : ℝ, lam = 4 * K₀ + 1 := ⟨_, rfl⟩
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨η, hη_eq⟩ : ∃ η : ℝ, η = c / (8 * (T + 1)) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have h2ηT : 2 * η * T ≤ c / 4 := by
    rw [hη_eq]
    have hT_nn : 0 ≤ T := ht₀.1.trans ht₀.2
    have hdiv : T / (T + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc 2 * (c / (8 * (T + 1))) * T
        = (c / 4) * (T / (T + 1)) := by field_simp; ring
      _ ≤ (c / 4) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = c / 4 := mul_one _
  obtain ⟨denom, hdenom_eq⟩ : ∃ denom : ℝ, denom = 8 * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) :=
    ⟨_, rfl⟩
  have hdenom_pos : 0 < denom := by rw [hdenom_eq]; positivity
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = c / denom := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have h2δx₀ : 2 * δ * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) = c / 4 := by
    rw [hδ_eq, hdenom_eq]; field_simp; ring
  obtain ⟨B_val, hB_eq⟩ : ∃ B_val : ℝ, B_val = M_u + M_v + c / 4 := ⟨_, rfl⟩
  have hB_pos : 0 < B_val := by linarith
  obtain ⟨R, hR_eq⟩ : ∃ R : ℝ, R = max ‖x₀‖ (Real.sqrt (B_val / δ) + 1) := ⟨_, rfl⟩
  have hR_pos : 0 < R := by
    rw [hR_eq]
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let K : Set (ℝ × H) := Icc 0 T ×ˢ Metric.closedBall (0 : H) R
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : H) R)
  have ht₀x₀_K : (t₀, x₀) ∈ K :=
    ⟨ht₀, Metric.mem_closedBall.mpr (by rw [dist_zero_right, hR_eq]; exact le_max_left _ _)⟩
  let b : ℝ → H → ℝ := doublingBarrier δ lam T
  have hb_nn : ∀ r z, 0 ≤ b r z := fun r z ↦ doublingBarrier_nonneg hδ_pos.le lam T r z
  have hb_ge : ∀ r ∈ Icc 0 T, ∀ z : H, δ * (1 + ‖z‖ ^ 2) ≤ b r z :=
    fun r hr z ↦ doublingBarrier_ge hδ_pos.le hlam_pos.le hr.2 z
  let Ψ : ℝ → (ℝ × H) × (ℝ × H) → ℝ := doublingPsi u v δ lam T η
  have hΨ_base : ∀ ε > 0, (3 / 4 : ℝ) * c ≤ Ψ ε ((t₀, x₀), (t₀, x₀)) := by
    intro ε _
    have hexp : Real.exp (lam * (T - t₀)) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht₀.1]) hlam_pos.le)
    have hb₀ : b t₀ x₀ ≤ δ * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) := by
      dsimp [b, doublingBarrier]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp hδ_pos.le) (by positivity)
    dsimp [Ψ, doublingPsi]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero, sub_zero]
    linarith [mul_nonneg hη_pos.le ht₀.1]
  have hΨ_out : ∀ ε > 0, ∀ p ∈ (Icc 0 T ×ˢ (univ : Set H)) ×ˢ (Icc 0 T ×ˢ (univ : Set H)),
      p ∉ K ×ˢ K → Ψ ε p < (3 / 4 : ℝ) * c := by
    intro ε hε p hp hp_out
    rcases hp with ⟨⟨htp, _⟩, ⟨hsp, _⟩⟩
    have hR_sq : B_val / δ < R ^ 2 := by
      have hs : Real.sqrt (B_val / δ) < R := by
        rw [hR_eq]
        exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      calc B_val / δ = (Real.sqrt (B_val / δ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < R ^ 2 := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num)
    have hnorm_big : R < ‖p.1.2‖ ∨ R < ‖p.2.2‖ := by
      by_contra hle
      push Not at hle
      exact hp_out ⟨⟨htp, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle.1)⟩,
        ⟨hsp, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle.2)⟩⟩
    have hb_big : B_val < b p.1.1 p.1.2 + b p.2.1 p.2.2 := by
      have hB_lt : B_val < δ * R ^ 2 := (div_lt_iff₀ hδ_pos).mp hR_sq |>.trans_eq (mul_comm _ _)
      rcases hnorm_big with h1 | h2
      · have hsq : R ^ 2 < ‖p.1.2‖ ^ 2 := pow_lt_pow_left₀ h1 hR_pos.le (by norm_num)
        have hb1 : B_val < δ * (1 + ‖p.1.2‖ ^ 2) :=
          hB_lt.trans (mul_lt_mul_of_pos_left (by linarith) hδ_pos)
        linarith [hb_ge p.1.1 htp p.1.2, hb_nn p.2.1 p.2.2]
      · have hsq : R ^ 2 < ‖p.2.2‖ ^ 2 := pow_lt_pow_left₀ h2 hR_pos.le (by norm_num)
        have hb2 : B_val < δ * (1 + ‖p.2.2‖ ^ 2) :=
          hB_lt.trans (mul_lt_mul_of_pos_left (by linarith) hδ_pos)
        linarith [hb_ge p.2.1 hsp p.2.2, hb_nn p.1.1 p.1.2]
    have hu_le : u p.1.1 p.1.2 ≤ M_u := (abs_le.mp (hMu p.1.1 htp p.1.2)).2
    have hv_ge : -M_v ≤ v p.2.1 p.2.2 := (abs_le.mp (hMv p.2.1 hsp p.2.2)).1
    have hη_le : η * p.1.1 + η * p.2.1 ≤ 2 * η * T := by
      have h1 := mul_le_mul_of_nonneg_left htp.2 hη_pos.le
      have h2 := mul_le_mul_of_nonneg_left hsp.2 hη_pos.le
      linarith
    have hpen_nn : 0 ≤ (1 / (2 * ε)) * (‖p.1.2 - p.2.2‖ ^ 2 + (p.1.1 - p.2.1) ^ 2) := by
      positivity
    dsimp [Ψ, doublingPsi]; linarith
  have hΨ_cont : ∀ ε : ℝ, ContinuousOn (Ψ ε) (K ×ˢ K) := fun ε ↦
    doublingPsi_continuousOn u v T δ lam η ε R hu_uc hv_uc
  have hex_max : ∀ ε > 0, ∃ p_ε ∈ K ×ˢ K,
      ∀ q ∈ (Icc 0 T ×ˢ (univ : Set H)) ×ˢ (Icc 0 T ×ˢ (univ : Set H)),
        Ψ ε q ≤ Ψ ε p_ε := by
    intro ε hε
    obtain ⟨p_ε, hp_K, hp_max⟩ := (hK_compact.prod hK_compact).exists_isMaxOn
      ⟨((t₀, x₀), (t₀, x₀)), mem_prod.mpr ⟨ht₀x₀_K, ht₀x₀_K⟩⟩ (hΨ_cont ε)
    refine ⟨p_ε, hp_K, fun q hq ↦ ?_⟩
    by_cases hqK : q ∈ K ×ˢ K
    · exact hp_max hqK
    · have hlt := hΨ_out ε hε q hq hqK
      have hge := hΨ_base ε hε
      have hmem : ((t₀, x₀), (t₀, x₀)) ∈ K ×ˢ K := ⟨ht₀x₀_K, ht₀x₀_K⟩
      have hle := hp_max hmem
      exact (hlt.trans_le (hge.trans hle)).le
  let M : ℝ → ℝ := fun ε ↦ sSup ((fun p ↦ Ψ ε p) '' (K ×ˢ K))
  have hM_eq : ∀ ε > 0, ∀ p_ε ∈ K ×ˢ K,
      (∀ q ∈ K ×ˢ K, Ψ ε q ≤ Ψ ε p_ε) → M ε = Ψ ε p_ε := by
    intro ε _ p_ε hp_K hmax
    refine le_antisymm (csSup_le ⟨_, ⟨_, hp_K, rfl⟩⟩ fun r ⟨q, hqK, hr⟩ ↦ ?_)
      (le_csSup ?_ ⟨p_ε, hp_K, rfl⟩)
    · rw [← hr]; exact hmax q hqK
    · exact ⟨Ψ ε p_ε, fun r ⟨q, hqK, hr⟩ ↦ hr ▸ hmax q hqK⟩
  have hM_mono : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → M ε₁ ≤ M ε₂ := by
    intro ε₁ ε₂ hε₁ hε₁₂
    obtain ⟨p₁, hp₁K, hp₁_max⟩ := hex_max ε₁ hε₁
    obtain ⟨p₂, hp₂K, hp₂_max⟩ := hex_max ε₂ (lt_of_lt_of_le hε₁ hε₁₂)
    rw [hM_eq ε₁ hε₁ p₁ hp₁K (fun q hq ↦ hp₁_max q ⟨⟨hq.1.1, mem_univ _⟩, ⟨hq.2.1, mem_univ _⟩⟩),
      hM_eq ε₂ (lt_of_lt_of_le hε₁ hε₁₂) p₂ hp₂K
        (fun q hq ↦ hp₂_max q ⟨⟨hq.1.1, mem_univ _⟩, ⟨hq.2.1, mem_univ _⟩⟩)]
    have hpen_mono : (1 / (2 * ε₂)) * (‖p₁.1.2 - p₁.2.2‖ ^ 2 + (p₁.1.1 - p₁.2.1) ^ 2) ≤
        (1 / (2 * ε₁)) * (‖p₁.1.2 - p₁.2.2‖ ^ 2 + (p₁.1.1 - p₁.2.1) ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hle12 : Ψ ε₁ p₁ ≤ Ψ ε₂ p₁ := by dsimp [Ψ, doublingPsi]; linarith
    exact hle12.trans (hp₂_max p₁ ⟨⟨hp₁K.1.1, mem_univ _⟩, ⟨hp₁K.2.1, mem_univ _⟩⟩)
  have hM_ge : ∀ ε > 0, (3 / 4 : ℝ) * c ≤ M ε := by
    intro ε hε
    obtain ⟨p_ε, hp_K, hp_max⟩ := hex_max ε hε
    rw [hM_eq ε hε p_ε hp_K (fun q hq ↦ hp_max q ⟨⟨hq.1.1, mem_univ _⟩, ⟨hq.2.1, mem_univ _⟩⟩)]
    exact (hΨ_base ε hε).trans (hp_max _ ⟨⟨ht₀, mem_univ _⟩, ⟨ht₀, mem_univ _⟩⟩)
  have hu_uc_ball : ∃ r_u > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : H,
      |t - s| + ‖x - y‖ ≤ r_u → |u t x - u s y| ≤ c / 8 := by
    rw [Metric.uniformContinuousOn_iff] at hu_uc
    obtain ⟨δu, hδu, hdu⟩ := hu_uc (c / 8) (by positivity)
    refine ⟨δu / 2, by positivity, fun t ht s hs x y hdist ↦ ?_⟩
    have hlt : dist (t, x) (s, y) < δu := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact (max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)).trans_lt
        (hdist.trans_lt (by linarith))
    exact (hdu (t, x) ⟨ht, mem_univ _⟩ (s, y) ⟨hs, mem_univ _⟩ hlt).le
  have hv_uc_ball : ∃ r_v > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : H,
      |t - s| + ‖x - y‖ ≤ r_v → |v t x - v s y| ≤ c / 8 := by
    rw [Metric.uniformContinuousOn_iff] at hv_uc
    obtain ⟨δv, hδv, hdv⟩ := hv_uc (c / 8) (by positivity)
    refine ⟨δv / 2, by positivity, fun t ht s hs x y hdist ↦ ?_⟩
    have hlt : dist (t, x) (s, y) < δv := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact (max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)).trans_lt
        (hdist.trans_lt (by linarith))
    exact (hdv (t, x) ⟨ht, mem_univ _⟩ (s, y) ⟨hs, mem_univ _⟩ hlt).le
  obtain ⟨r_u, hru, huc_u⟩ := hu_uc_ball
  obtain ⟨r_v, hrv, huc_v⟩ := hv_uc_ball
  obtain ⟨r_L, hrL, huc_L⟩ := hL_uc (η / 4) (by positivity)
  obtain ⟨tol_pen, htol_eq⟩ : ∃ tol_pen : ℝ, tol_pen = η / (6 * (K_f + 1)) := ⟨_, rfl⟩
  have htol_pen : 0 < tol_pen := by rw [htol_eq]; positivity
  let L_M : ℝ := sInf (M '' Ioi 0)
  have hM_bdd_below : BddBelow (M '' Ioi 0) :=
    ⟨(3 / 4 : ℝ) * c, fun _ ⟨ε, hε, hEq⟩ ↦ hEq ▸ hM_ge ε hε⟩
  obtain ⟨_, ⟨ε₀, (hε₀_pos : 0 < ε₀), rfl⟩, hε₀_lt⟩ :=
    exists_lt_of_csInf_lt (⟨M 1, ⟨1, zero_lt_one, rfl⟩⟩ : (M '' Ioi 0).Nonempty)
      (lt_add_of_pos_right L_M htol_pen)
  obtain ⟨r_min, hr_min_eq⟩ : ∃ r_min : ℝ, r_min = min r_u (min r_v r_L) := ⟨_, rfl⟩
  have hr_min : 0 < r_min := by rw [hr_min_eq]; exact lt_min hru (lt_min hrv hrL)
  obtain ⟨ε, hε_eq⟩ : ∃ ε : ℝ, ε = min (ε₀ / 4) (r_min ^ 2 / (32 * B_val + 1)) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by
    rw [hε_eq]
    exact lt_min (by linarith) (div_pos (sq_pos_of_pos hr_min) (by linarith [hB_pos]))
  have h2ε_lt : 2 * ε < ε₀ := by
    have h1 : ε ≤ ε₀ / 4 := by rw [hε_eq]; exact min_le_left _ _
    linarith
  have hM_gap : M (2 * ε) - M ε < tol_pen := by
    have hL_le : L_M ≤ M ε := csInf_le hM_bdd_below ⟨ε, hε_pos, rfl⟩
    have hM2_le : M (2 * ε) ≤ M ε₀ := hM_mono (by positivity) h2ε_lt.le
    linarith
  obtain ⟨⟨⟨t_ε, x_ε⟩, ⟨s_ε, y_ε⟩⟩, hp_K, hp_max⟩ := hex_max ε hε_pos
  have ht_Icc : t_ε ∈ Icc 0 T := hp_K.1.1
  have hs_Icc : s_ε ∈ Icc 0 T := hp_K.2.1
  obtain ⟨d_sq, hd_sq_eq⟩ : ∃ d_sq : ℝ, d_sq = ‖x_ε - y_ε‖ ^ 2 + (t_ε - s_ε) ^ 2 := ⟨_, rfl⟩
  have hd_sq_nn : 0 ≤ d_sq := by rw [hd_sq_eq]; positivity
  have hd_sq_pen : d_sq / (4 * ε) ≤ M (2 * ε) - M ε := by
    obtain ⟨p₂, hp₂K, hp₂_max⟩ := hex_max (2 * ε) (by positivity)
    have hM1 : M ε = Ψ ε ((t_ε, x_ε), (s_ε, y_ε)) :=
      hM_eq ε hε_pos _ hp_K (fun q hq ↦ hp_max q ⟨⟨hq.1.1, mem_univ _⟩, ⟨hq.2.1, mem_univ _⟩⟩)
    have hM2 : M (2 * ε) = Ψ (2 * ε) p₂ :=
      hM_eq (2 * ε) (by positivity) _ hp₂K
        (fun q hq ↦ hp₂_max q ⟨⟨hq.1.1, mem_univ _⟩, ⟨hq.2.1, mem_univ _⟩⟩)
    have hle : Ψ (2 * ε) ((t_ε, x_ε), (s_ε, y_ε)) ≤ M (2 * ε) := by
      rw [hM2]; exact hp₂_max _ ⟨⟨ht_Icc, mem_univ _⟩, ⟨hs_Icc, mem_univ _⟩⟩
    have hdiff : Ψ (2 * ε) ((t_ε, x_ε), (s_ε, y_ε)) - Ψ ε ((t_ε, x_ε), (s_ε, y_ε)) =
        d_sq / (4 * ε) := by
      dsimp [Ψ, doublingPsi]; rw [hd_sq_eq]; field_simp; ring
    linarith
  have hd_sq_small : d_sq < 4 * ε * tol_pen := by
    have hdiv : d_sq / (4 * ε) < tol_pen := hd_sq_pen.trans_lt hM_gap
    calc d_sq = (d_sq / (4 * ε)) * (4 * ε) := by field_simp
      _ < tol_pen * (4 * ε) := mul_lt_mul_of_pos_right hdiv (by positivity)
      _ = 4 * ε * tol_pen := by ring
  have hd_sq_r : d_sq ≤ r_min ^ 2 / 8 := by
    have hM_up : M (2 * ε) ≤ B_val := by
      obtain ⟨p₂, hp₂K, hp₂_max⟩ := hex_max (2 * ε) (by positivity)
      rw [hM_eq (2 * ε) (by positivity) _ hp₂K
        (fun q hq ↦ hp₂_max q ⟨⟨hq.1.1, mem_univ _⟩, ⟨hq.2.1, mem_univ _⟩⟩)]
      have hbd := doublingPsi_le_bound (lam := lam) hδ_pos.le (show 0 < 2 * ε by positivity)
        hη_pos.le hp₂K.1.1 hp₂K.2.1 (hMu p₂.1.1 hp₂K.1.1 p₂.1.2) (hMv p₂.2.1 hp₂K.2.1 p₂.2.2)
      linarith
    have hM_lo : (3 / 4 : ℝ) * c ≤ M ε := hM_ge ε hε_pos
    have hd_bd : d_sq ≤ 4 * ε * B_val := by
      have hdiv : d_sq / (4 * ε) ≤ B_val := hd_sq_pen.trans (by linarith)
      calc d_sq = (d_sq / (4 * ε)) * (4 * ε) := by field_simp
        _ ≤ B_val * (4 * ε) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = 4 * ε * B_val := by ring
    have hε_r : ε ≤ r_min ^ 2 / (32 * B_val + 1) := by rw [hε_eq]; exact min_le_right _ _
    have hB_nn : 0 ≤ B_val := hB_pos.le
    have hmul_bd : 4 * ε * B_val ≤ 4 * (r_min ^ 2 / (32 * B_val + 1)) * B_val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_r (by norm_num)) hB_nn
    have hfrac : (32 * B_val) / (32 * B_val + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    calc d_sq ≤ 4 * (r_min ^ 2 / (32 * B_val + 1)) * B_val := hd_bd.trans hmul_bd
      _ = (r_min ^ 2 * ((32 * B_val) / (32 * B_val + 1))) / 8 := by ring
      _ ≤ (r_min ^ 2 * 1) / 8 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)) (by norm_num)
      _ = r_min ^ 2 / 8 := by ring
  have hdist_r : |t_ε - s_ε| + ‖x_ε - y_ε‖ ≤ r_min := by
    have h2ab : 2 * |t_ε - s_ε| * ‖x_ε - y_ε‖ ≤ (t_ε - s_ε) ^ 2 + ‖x_ε - y_ε‖ ^ 2 := by
      have h := two_mul_le_add_sq |t_ε - s_ε| ‖x_ε - y_ε‖
      simpa [sq_abs] using h
    have hsq : (|t_ε - s_ε| + ‖x_ε - y_ε‖) ^ 2 ≤ r_min ^ 2 := by
      calc (|t_ε - s_ε| + ‖x_ε - y_ε‖) ^ 2
          = (t_ε - s_ε) ^ 2 + ‖x_ε - y_ε‖ ^ 2 + 2 * |t_ε - s_ε| * ‖x_ε - y_ε‖ := by
              rw [add_sq, sq_abs]; ring
        _ ≤ 2 * d_sq := by rw [hd_sq_eq]; linarith
        _ ≤ 2 * (r_min ^ 2 / 8) := by linarith
        _ ≤ r_min ^ 2 := by linarith [sq_nonneg r_min]
    exact (abs_le_of_sq_le_sq' hsq hr_min.le).2
  have hnot_T : t_ε < T ∧ s_ε < T := by
    have ht_not : t_ε ≠ T := by
      intro htT
      have hv_diff : |v s_ε y_ε - v T x_ε| ≤ c / 8 := by
        refine huc_v s_ε hs_Icc T ⟨ht₀.1.trans ht₀.2, le_rfl⟩ y_ε x_ε ?_
        have hdist_r' : |s_ε - T| + ‖y_ε - x_ε‖ ≤ r_v := by
          rw [abs_sub_comm, norm_sub_rev, ← htT]
          calc |t_ε - s_ε| + ‖x_ε - y_ε‖ ≤ r_min := hdist_r
            _ = min r_u (min r_v r_L) := hr_min_eq
            _ ≤ min r_v r_L := min_le_right _ _
            _ ≤ r_v := min_le_left _ _
        exact hdist_r'
      have hu_v_le : u T x_ε - v s_ε y_ε ≤ c / 8 := by
        have h1 : v T x_ε - v s_ε y_ε ≤ c / 8 :=
          (le_abs_self _).trans (by rw [abs_sub_comm]; exact hv_diff)
        linarith [huv_term x_ε]
      have hb1 := hb_nn T x_ε
      have hb2 := hb_nn s_ε y_ε
      have hpen : 0 ≤ (1 / (2 * ε)) * (‖x_ε - y_ε‖ ^ 2 + (T - s_ε) ^ 2) := by positivity
      have hη_bd : η * T + η * s_ε ≤ 2 * η * T := by
        have hsT := mul_le_mul_of_nonneg_left hs_Icc.2 hη_pos.le
        linarith
      have hbase := (hΨ_base ε hε_pos).trans
        (hp_max ((t₀, x₀), (t₀, x₀)) ⟨⟨ht₀, mem_univ _⟩, ⟨ht₀, mem_univ _⟩⟩)
      rw [htT] at hbase
      dsimp [Ψ, doublingPsi] at hbase
      linarith
    have hs_not : s_ε ≠ T := by
      intro hsT
      have hu_diff : |u t_ε x_ε - u T y_ε| ≤ c / 8 := by
        refine huc_u t_ε ht_Icc T ⟨ht₀.1.trans ht₀.2, le_rfl⟩ x_ε y_ε ?_
        have hdist_r' : |t_ε - T| + ‖x_ε - y_ε‖ ≤ r_u := by
          rw [← hsT]
          calc |t_ε - s_ε| + ‖x_ε - y_ε‖ ≤ r_min := hdist_r
            _ = min r_u (min r_v r_L) := hr_min_eq
            _ ≤ r_u := min_le_left _ _
        exact hdist_r'
      have hu_v_le : u t_ε x_ε - v T y_ε ≤ c / 8 := by
        have h1 : u t_ε x_ε - u T y_ε ≤ c / 8 := (le_abs_self _).trans hu_diff
        linarith [huv_term y_ε]
      have hb1 := hb_nn t_ε x_ε
      have hb2 := hb_nn T y_ε
      have hpen : 0 ≤ (1 / (2 * ε)) * (‖x_ε - y_ε‖ ^ 2 + (t_ε - T) ^ 2) := by positivity
      have hη_bd : η * t_ε + η * T ≤ 2 * η * T := by
        have htT := mul_le_mul_of_nonneg_left ht_Icc.2 hη_pos.le
        linarith
      have hbase := (hΨ_base ε hε_pos).trans
        (hp_max ((t₀, x₀), (t₀, x₀)) ⟨⟨ht₀, mem_univ _⟩, ⟨ht₀, mem_univ _⟩⟩)
      rw [hsT] at hbase
      dsimp [Ψ, doublingPsi] at hbase
      linarith
    exact ⟨lt_of_le_of_ne ht_Icc.2 ht_not, lt_of_le_of_ne hs_Icc.2 hs_not⟩
  have ht_Ico : t_ε ∈ Ico 0 T := ⟨ht_Icc.1, hnot_T.1⟩
  have hs_Ico : s_ε ∈ Ico 0 T := ⟨hs_Icc.1, hnot_T.2⟩
  let φ : ℝ → H → ℝ := fun r z ↦
    v s_ε y_ε + (1 / (2 * ε)) * (‖z - y_ε‖ ^ 2 + (r - s_ε) ^ 2) +
      b r z + b s_ε y_ε - η * r - η * s_ε
  let ψ : ℝ → H → ℝ := fun r z ↦
    u t_ε x_ε - (1 / (2 * ε)) * (‖x_ε - z‖ ^ 2 + (t_ε - r) ^ 2) -
      b t_ε x_ε - b r z + η * t_ε + η * r
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := by
    have heq : (Function.uncurry φ) = fun p : ℝ × H ↦
        (v s_ε y_ε + b s_ε y_ε - η * s_ε) +
          (1 / (2 * ε)) * (‖p.2 - y_ε‖ ^ 2 + (p.1 - s_ε) ^ 2) +
          (δ * Real.exp (lam * (T - p.1)) * (1 + ‖p.2‖ ^ 2)) - η * p.1 := by
      ext ⟨r, z⟩; dsimp [φ, b, doublingBarrier]; ring
    rw [heq]
    have hpen : ContDiff ℝ 1 (fun p : ℝ × H ↦
        (1 / (2 * ε)) * (‖p.2 - y_ε‖ ^ 2 + (p.1 - s_ε) ^ 2)) :=
      contDiff_const.mul (((contDiff_norm_sq_sub y_ε).comp contDiff_snd).add
        ((contDiff_fst.sub contDiff_const).pow 2))
    exact ((contDiff_const.add hpen).add (contDiff_barrier δ lam T)).sub
      (contDiff_const.mul contDiff_fst)
  have hψ_c1 : ContDiff ℝ 1 (Function.uncurry ψ) := by
    have heq : (Function.uncurry ψ) = fun p : ℝ × H ↦
        (u t_ε x_ε - b t_ε x_ε + η * t_ε) -
          (1 / (2 * ε)) * (‖p.2 - x_ε‖ ^ 2 + (p.1 - t_ε) ^ 2) -
          (δ * Real.exp (lam * (T - p.1)) * (1 + ‖p.2‖ ^ 2)) + η * p.1 := by
      ext ⟨r, z⟩; dsimp [ψ, b, doublingBarrier]; rw [norm_sub_rev z x_ε]; ring
    rw [heq]
    have hpen : ContDiff ℝ 1 (fun p : ℝ × H ↦
        (1 / (2 * ε)) * (‖p.2 - x_ε‖ ^ 2 + (p.1 - t_ε) ^ 2)) :=
      contDiff_const.mul (((contDiff_norm_sq_sub x_ε).comp contDiff_snd).add
        ((contDiff_fst.sub contDiff_const).pow 2))
    exact ((contDiff_const.sub hpen).sub (contDiff_barrier δ lam T)).add
      (contDiff_const.mul contDiff_fst)
  let p_ε : H := (1 / ε) • (x_ε - y_ε)
  let q_t : H := p_ε + (2 * δ * Real.exp (lam * (T - t_ε))) • x_ε
  let q_s : H := p_ε - (2 * δ * Real.exp (lam * (T - s_ε))) • y_ε
  have hsub_ineq : 0 ≤ ((t_ε - s_ε) / ε - lam * b t_ε x_ε - η) +
      hjbHamiltonian f L U_set t_ε x_ε q_t := by
    refine hu_sub φ ((t_ε - s_ε) / ε - lam * b t_ε x_ε - η) q_t
      t_ε x_ε ht_Ico hφ_c1 ?_ ⟨1, zero_lt_one, fun t ht x _ _ ↦ ?_⟩
    · have hd := hasJointDeriv_doubling_phi (v s_ε y_ε + b s_ε y_ε) ε δ lam T η s_ε t_ε y_ε x_ε
      dsimp only [HasJointDeriv, φ, b, doublingBarrier, q_t, p_ε] at hd ⊢
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun ⟨r, z⟩ ↦ by
        dsimp only [Function.uncurry]; ring)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
      simp [sub_eq_add_neg, add_assoc]
    · have hmax := hp_max ((t, x), (s_ε, y_ε)) ⟨⟨Ico_subset_Icc_self ht, mem_univ _⟩,
        ⟨hs_Icc, mem_univ _⟩⟩
      dsimp [Ψ, doublingPsi, φ] at hmax ⊢; linarith
  have hsup_ineq : ((t_ε - s_ε) / ε + lam * b s_ε y_ε + η) +
      hjbHamiltonian f L U_set s_ε y_ε q_s ≤ 0 := by
    refine hv_sup ψ ((t_ε - s_ε) / ε + lam * b s_ε y_ε + η) q_s
      s_ε y_ε hs_Ico hψ_c1 ?_ ⟨1, zero_lt_one, fun s hs y _ _ ↦ ?_⟩
    · have hd := hasJointDeriv_doubling_psi (u t_ε x_ε) ε δ lam T η t_ε s_ε x_ε y_ε
      dsimp only [HasJointDeriv, ψ, b, doublingBarrier, q_s, p_ε] at hd ⊢
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun ⟨r, z⟩ ↦ by
        dsimp only [Function.uncurry])).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨ds, dy⟩ ↦ ?_
      simp [sub_eq_add_neg, add_assoc]
    · have hmax := hp_max ((t_ε, x_ε), (s, y)) ⟨⟨ht_Icc, mem_univ _⟩,
        ⟨Ico_subset_Icc_self hs, mem_univ _⟩⟩
      dsimp [Ψ, doublingPsi, ψ] at hmax ⊢; linarith
  have hH_diff_bd : hjbHamiltonian f L U_set t_ε x_ε q_t -
      hjbHamiltonian f L U_set s_ε y_ε q_s ≤
      (3 / 2 : ℝ) * K_f * (d_sq / ε) + 4 * K₀ * (b t_ε x_ε + b s_ε y_ε) + η / 4 := by
    refine hjbHamiltonian_diff_le f L U_set hU_ne (hH_bdd t_ε ht_Ico x_ε q_t)
      (hH_bdd s_ε hs_Ico y_ε q_s) fun w hwU ↦ ?_
    have hsplit : (⟪q_t, f t_ε x_ε w⟫_ℝ + L t_ε x_ε w) -
        (⟪q_s, f s_ε y_ε w⟫_ℝ + L s_ε y_ε w) =
        ⟪p_ε, f t_ε x_ε w - f s_ε y_ε w⟫_ℝ +
          ⟪(2 * δ * Real.exp (lam * (T - t_ε))) • x_ε, f t_ε x_ε w⟫_ℝ +
          ⟪(2 * δ * Real.exp (lam * (T - s_ε))) • y_ε, f s_ε y_ε w⟫_ℝ +
          (L t_ε x_ε w - L s_ε y_ε w) := by
      dsimp [q_t, q_s]
      rw [inner_add_left, inner_sub_left, inner_sub_right]
      ring
    have h1 : ⟪p_ε, f t_ε x_ε w - f s_ε y_ε w⟫_ℝ ≤ (3 / 2 : ℝ) * K_f * (d_sq / ε) := by
      have hp_norm : ‖p_ε‖ = (1 / ε) * ‖x_ε - y_ε‖ := by
        dsimp [p_ε]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hlip := hf_lip_bd t_ε ht_Icc s_ε hs_Icc x_ε y_ε w hwU
      have hprod : ‖x_ε - y_ε‖ * (|t_ε - s_ε| + ‖x_ε - y_ε‖) ≤ (3 / 2 : ℝ) * d_sq := by
        have h2ab : 2 * (‖x_ε - y_ε‖ * |t_ε - s_ε|) ≤ ‖x_ε - y_ε‖ ^ 2 + (t_ε - s_ε) ^ 2 := by
          have h := two_mul_le_add_sq ‖x_ε - y_ε‖ |t_ε - s_ε|
          rw [sq_abs] at h
          linarith
        have hmul_eq : ‖x_ε - y_ε‖ * (|t_ε - s_ε| + ‖x_ε - y_ε‖) =
            ‖x_ε - y_ε‖ * |t_ε - s_ε| + ‖x_ε - y_ε‖ ^ 2 := by ring
        rw [hmul_eq, hd_sq_eq]
        linarith [sq_nonneg (t_ε - s_ε)]
      calc ⟪p_ε, f t_ε x_ε w - f s_ε y_ε w⟫_ℝ
          ≤ ‖p_ε‖ * ‖f t_ε x_ε w - f s_ε y_ε w‖ := real_inner_le_norm _ _
        _ ≤ ((1 / ε) * ‖x_ε - y_ε‖) * (K_f * (|t_ε - s_ε| + ‖x_ε - y_ε‖)) := by
            rw [hp_norm]
            exact mul_le_mul_of_nonneg_left hlip (by positivity)
        _ = (K_f / ε) * (‖x_ε - y_ε‖ * (|t_ε - s_ε| + ‖x_ε - y_ε‖)) := by ring
        _ ≤ (K_f / ε) * ((3 / 2 : ℝ) * d_sq) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (3 / 2 : ℝ) * K_f * (d_sq / ε) := by ring
    have h2 : ⟪(2 * δ * Real.exp (lam * (T - t_ε))) • x_ε, f t_ε x_ε w⟫_ℝ ≤
        4 * K₀ * b t_ε x_ε := by
      have hfx := hf_bd t_ε ht_Icc x_ε w hwU
      have hquad : ‖x_ε‖ * (1 + ‖x_ε‖) ≤ 2 * (1 + ‖x_ε‖ ^ 2) := by
        have h0 : 0 ≤ (‖x_ε‖ - 1) ^ 2 := sq_nonneg _
        rw [mul_add, mul_one, ← sq]
        linarith [sub_sq ‖x_ε‖ (1 : ℝ), norm_nonneg x_ε]
      calc ⟪(2 * δ * Real.exp (lam * (T - t_ε))) • x_ε, f t_ε x_ε w⟫_ℝ
          ≤ ‖(2 * δ * Real.exp (lam * (T - t_ε))) • x_ε‖ * ‖f t_ε x_ε w‖ :=
              real_inner_le_norm _ _
        _ = (2 * δ * Real.exp (lam * (T - t_ε)) * ‖x_ε‖) * ‖f t_ε x_ε w‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 * δ * Real.exp (lam * (T - t_ε)) * ‖x_ε‖) * (K₀ * (1 + ‖x_ε‖)) :=
              mul_le_mul_of_nonneg_left hfx (by positivity)
        _ = 2 * K₀ * (δ * Real.exp (lam * (T - t_ε))) * (‖x_ε‖ * (1 + ‖x_ε‖)) := by ring
        _ ≤ 2 * K₀ * (δ * Real.exp (lam * (T - t_ε))) * (2 * (1 + ‖x_ε‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = 4 * K₀ * b t_ε x_ε := by dsimp [b, doublingBarrier]; ring
    have h3 : ⟪(2 * δ * Real.exp (lam * (T - s_ε))) • y_ε, f s_ε y_ε w⟫_ℝ ≤
        4 * K₀ * b s_ε y_ε := by
      have hfy := hf_bd s_ε hs_Icc y_ε w hwU
      have hquad : ‖y_ε‖ * (1 + ‖y_ε‖) ≤ 2 * (1 + ‖y_ε‖ ^ 2) := by
        have h0 : 0 ≤ (‖y_ε‖ - 1) ^ 2 := sq_nonneg _
        rw [mul_add, mul_one, ← sq]
        linarith [sub_sq ‖y_ε‖ (1 : ℝ), norm_nonneg y_ε]
      calc ⟪(2 * δ * Real.exp (lam * (T - s_ε))) • y_ε, f s_ε y_ε w⟫_ℝ
          ≤ ‖(2 * δ * Real.exp (lam * (T - s_ε))) • y_ε‖ * ‖f s_ε y_ε w‖ :=
              real_inner_le_norm _ _
        _ = (2 * δ * Real.exp (lam * (T - s_ε)) * ‖y_ε‖) * ‖f s_ε y_ε w‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 * δ * Real.exp (lam * (T - s_ε)) * ‖y_ε‖) * (K₀ * (1 + ‖y_ε‖)) :=
              mul_le_mul_of_nonneg_left hfy (by positivity)
        _ = 2 * K₀ * (δ * Real.exp (lam * (T - s_ε))) * (‖y_ε‖ * (1 + ‖y_ε‖)) := by ring
        _ ≤ 2 * K₀ * (δ * Real.exp (lam * (T - s_ε))) * (2 * (1 + ‖y_ε‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = 4 * K₀ * b s_ε y_ε := by dsimp [b, doublingBarrier]; ring
    have h4 : L t_ε x_ε w - L s_ε y_ε w ≤ η / 4 :=
      (le_abs_self _).trans (huc_L t_ε ht_Icc s_ε hs_Icc x_ε y_ε w hwU
        (by
          calc |t_ε - s_ε| + ‖x_ε - y_ε‖ ≤ r_min := hdist_r
            _ = min r_u (min r_v r_L) := hr_min_eq
            _ ≤ min r_v r_L := min_le_right _ _
            _ ≤ r_L := min_le_right _ _))
    linarith
  have hpen_eta : (3 / 2 : ℝ) * K_f * (d_sq / ε) ≤ η := by
    have hd_e : d_sq / ε < 4 * tol_pen := by
      rw [div_lt_iff₀ hε_pos]; linarith
    calc (3 / 2 : ℝ) * K_f * (d_sq / ε)
        ≤ (3 / 2 : ℝ) * K_f * (4 * tol_pen) :=
            mul_le_mul_of_nonneg_left hd_e.le (by positivity)
      _ = η * (K_f / (K_f + 1)) := by rw [htol_eq]; field_simp; ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            hη_pos.le
      _ = η := mul_one _
  have hlam_cancel : (4 * K₀) * (b t_ε x_ε + b s_ε y_ε) ≤ lam * (b t_ε x_ε + b s_ε y_ε) :=
    mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hb_nn t_ε x_ε) (hb_nn s_ε y_ε))
  linarith

/-- **13.21 Uniqueness of Bounded Uniformly Continuous HJB Viscosity Solutions.**
Two bounded uniformly continuous viscosity solutions of the same HJB terminal-value problem coincide
identically on `[0, T] × H`. -/
@[main_result, folklore]
theorem hjb_viscosity_uniqueness
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Φ : H → ℝ) (U_set : Set U) (T : ℝ) (hT : 0 ≤ T)
    (hU_ne : U_set.Nonempty)
    (u v : ℝ → H → ℝ)
    (hu : IsHJBViscositySolution f L Φ U_set T u)
    (hv : IsHJBViscositySolution f L Φ U_set T v)
    (hu_bdd : ∃ M_u : ℝ, ∀ t ∈ Icc 0 T, ∀ x : H, |u t x| ≤ M_u)
    (hv_bdd : ∃ M_v : ℝ, ∀ t ∈ Icc 0 T, ∀ x : H, |v t x| ≤ M_v)
    (hu_uc : UniformContinuousOn (Function.uncurry u) ((Icc 0 T) ×ˢ univ))
    (hv_uc : UniformContinuousOn (Function.uncurry v) ((Icc 0 T) ×ˢ univ))
    (hf_growth : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ t ∈ Icc 0 T, ∀ x : H, ∀ w ∈ U_set,
      ‖f t x w‖ ≤ K₀ * (1 + ‖x‖))
    (hf_lip : ∃ K_f : ℝ, 0 ≤ K_f ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : H, ∀ w ∈ U_set,
      ‖f t x w - f s y w‖ ≤ K_f * (|t - s| + ‖x - y‖))
    (hL_uc : ∀ ε > 0, ∃ r > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : H, ∀ w ∈ U_set,
      |t - s| + ‖x - y‖ ≤ r → |L t x w - L s y w| ≤ ε)
    (hH_bdd : ∀ t ∈ Ico 0 T, ∀ x p : H,
      BddBelow ((fun w ↦ ⟪p, f t x w⟫_ℝ + L t x w) '' U_set)) :
    ∀ t ∈ Icc 0 T, ∀ x : H, u t x = v t x := by
  have huv := hjb_viscosity_comparison_uniqueness f L U_set T hT hU_ne u v
    hu.subsolution hv.supersolution (fun x ↦ by rw [hu.terminal x, hv.terminal x])
    hu_bdd hv_bdd hu_uc hv_uc hf_growth hf_lip hL_uc hH_bdd
  have hvu := hjb_viscosity_comparison_uniqueness f L U_set T hT hU_ne v u
    hv.subsolution hu.supersolution (fun x ↦ by rw [hv.terminal x, hu.terminal x])
    hv_bdd hu_bdd hv_uc hu_uc hf_growth hf_lip hL_uc hH_bdd
  exact fun t ht x ↦ le_antisymm (huv t ht x) (hvu t ht x)

end ViscosityComparison

end OptimalControl
end OptimizationDynamics
