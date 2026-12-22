/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Hyperbolic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Regression tests for second-order hyperbolic PDEs and optimal control (`24.05`)

1. Conservative harmonic oscillator (`γ = 0`, `a u v = u * v` on `V = H = ℝ`):
   - Recovers the exact trajectory `W(t) ⟨1, 0⟩ = ⟨Real.cos t, -Real.sin t⟩` via
     `eqOn_mildWaveVec_of_isWeakWaveSolution`.
   - Verifies exact energy conservation `waveSemigroup_energy_conserved`.
   - Verifies constrained optimal control at `0 ∈ Iic 0` via
     `isMinOn_reducedObjective_iff`, computing the exact backward wave adjoint velocity
     `p(t).vel = -Real.sin (1 - t)`.
2. Damped wave operator (`γ = 2`):
   - Verifies strict energy dissipation `‖W(1) ⟨0, 1⟩‖ < ‖⟨0, 1⟩‖` from
     `waveSemigroup_energy_identity`.
3. Infinite-dimensional separable Hilbert space instantiation (`lp (fun _ : ℕ ↦ ℝ) 2`) for
   `existsUnique_hyperbolic_optimal_control` and `hyperbolic_optimal_control_perturbation`.
4. Axiom verification (`#print axioms`) confirming only standard Lean axioms.
-/

noncomputable section

open Filter MeasureTheory Set
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Hyperbolic
open OptimizationDynamics.OptimalControl
open OptimizationDynamics.OptimalControl.Hyperbolic
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.HyperbolicControl

section ScalarWave

private def idOp : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

private theorem idOp_inj : Function.Injective idOp := fun _ _ h ↦ h

private theorem idOp_dense : DenseRange idOp := denseRange_id

private def unitForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ

private theorem unitForm_symm : IsSymmetric unitForm := fun u v ↦ by
  change ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ
  exact real_inner_comm v u

private theorem unitForm_coercive : IsCoercive unitForm := by
  refine ⟨1, one_pos, fun v ↦ ?_⟩
  change 1 * |v| * |v| ≤ v * v
  nlinarith only [sq_abs v]

private theorem harmonic_trajectory_eq {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mildWaveVec idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 0 le_rfl
        (⟨1, 0⟩ : EnergySpace ℝ unitForm_symm unitForm_coercive) (fun _ ↦ 0) t =
      ⟨Real.cos t, -Real.sin t⟩ := by
  let x₀ : EnergySpace ℝ unitForm_symm unitForm_coercive := ⟨1, 0⟩
  have hcont : ContinuousOn (fun s ↦ (⟨Real.cos s, -Real.sin s⟩ :
      EnergySpace ℝ unitForm_symm unitForm_coercive)) (Icc 0 T) := by
    have heq : (fun s : ℝ ↦ (⟨Real.cos s, -Real.sin s⟩ :
          EnergySpace ℝ unitForm_symm unitForm_coercive)) =
        fun s ↦ Real.cos s • (⟨1, 0⟩ : EnergySpace ℝ unitForm_symm unitForm_coercive) +
          (-Real.sin s) • (⟨0, 1⟩ : EnergySpace ℝ unitForm_symm unitForm_coercive) := by
      ext s <;> simp
    rw [heq]
    exact ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.neg.smul continuous_const)).continuousOn
  have hweak : IsWeakWaveSolution idOp unitForm_symm unitForm_coercive 0 T x₀
      (fun _ ↦ 0) Real.cos (fun s ↦ -Real.sin s) := by
    refine ⟨hcont, by simp [x₀], by simp [x₀], fun s _ ↦ ?_, fun s _ φ ↦ ?_⟩
    · have hint : ∫ r in (0 : ℝ)..s, (-Real.sin r) = Real.cos s - 1 := by
        have hderiv : ∀ r ∈ uIcc 0 s, HasDerivAt Real.cos (-Real.sin r) r := fun r _ ↦
          Real.hasDerivAt_cos r
        simpa [Real.cos_zero] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (Real.continuous_sin.neg.intervalIntegrable 0 s)
      change Real.cos s = 1 + ∫ r in (0 : ℝ)..s, (-Real.sin r)
      linarith [hint]
    · have hint : ∫ r in (0 : ℝ)..s, (unitForm (Real.cos r) φ + 0 * ⟪-Real.sin r, idOp φ⟫_ℝ) =
          Real.sin s * φ := by
        have hcongr : (fun r ↦ unitForm (Real.cos r) φ + 0 * ⟪-Real.sin r, idOp φ⟫_ℝ) =
            fun r ↦ Real.cos r * φ := by
          ext r
          change ⟪Real.cos r, φ⟫_ℝ + 0 * ⟪-Real.sin r, idOp φ⟫_ℝ = Real.cos r * φ
          simp only [RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
          ring
        rw [hcongr, intervalIntegral.integral_mul_const]
        have hderiv : ∀ r ∈ uIcc 0 s, HasDerivAt Real.sin (Real.cos r) r := fun r _ ↦
          Real.hasDerivAt_sin r
        have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Real.continuous_cos.intervalIntegrable 0 s)
        simpa [Real.sin_zero] using congrArg (· * φ) hs
      change ⟪-Real.sin s, idOp φ⟫_ℝ - ⟪(0 : ℝ), idOp φ⟫_ℝ +
          ∫ r in (0 : ℝ)..s, (unitForm (Real.cos r) φ + 0 * ⟪-Real.sin r, idOp φ⟫_ℝ) =
        ∫ _ in (0 : ℝ)..s, ⟪(0 : ℝ), idOp φ⟫_ℝ
      rw [hint, inner_zero_left, sub_zero]
      simp only [idOp, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
        intervalIntegral.integral_zero]
      ring
  exact (eqOn_mildWaveVec_of_isWeakWaveSolution idOp idOp_inj idOp_dense unitForm_symm
    unitForm_coercive 0 le_rfl hT x₀ integrableOn_zero hweak ht).symm

private theorem waveSemigroup_harmonic {t : ℝ} (ht : 0 ≤ t) :
    waveSemigroup idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 0 le_rfl t
        (⟨1, 0⟩ : EnergySpace ℝ unitForm_symm unitForm_coercive) =
      ⟨Real.cos t, -Real.sin t⟩ := by
  have h := harmonic_trajectory_eq ht (right_mem_Icc.mpr ht)
  simpa only [mildWaveVec, map_zero, intervalIntegral.integral_zero, add_zero] using h

private theorem undamped_energy_exact (T : ℝ) (hT : 0 ≤ T)
    (x₀ : EnergySpace ℝ unitForm_symm unitForm_coercive) :
    ‖waveSemigroup idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 0 le_rfl T x₀‖ =
      ‖x₀‖ :=
  waveSemigroup_energy_conserved idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive x₀ hT

private theorem damped_strict_energy_dissipation :
    ‖waveSemigroup idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 2 (by norm_num) 1
        (⟨0, 1⟩ : EnergySpace ℝ unitForm_symm unitForm_coercive)‖ <
      ‖(⟨0, 1⟩ : EnergySpace ℝ unitForm_symm unitForm_coercive)‖ := by
  let x₀ : EnergySpace ℝ unitForm_symm unitForm_coercive := ⟨0, 1⟩
  let v (t : ℝ) : ℝ :=
    (waveSemigroup idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 2
      (by norm_num) t x₀).vel
  have hid := waveSemigroup_energy_identity idOp idOp_inj idOp_dense unitForm_symm
    unitForm_coercive 2 (by norm_num) x₀ zero_le_one
  have hv_cont : ContinuousOn (fun t ↦ ‖v t‖ ^ 2) (Icc 0 1) := by
    have h1 : ContinuousOn v (Icc 0 1) :=
      (velProj (H := ℝ) unitForm_symm unitForm_coercive).continuous.comp_continuousOn
        ((continuousOn_waveSemigroup_apply idOp idOp_inj idOp_dense unitForm_symm
          unitForm_coercive 2 (by norm_num) x₀).mono fun _ ht ↦ ht.1)
    exact h1.norm.pow 2
  have hv0 : ‖v 0‖ ^ 2 = 1 := by
    simp [v, x₀, waveSemigroup_zero]
  have htend := (hv_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto
  rw [hv0] at htend
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp htend (1 / 2 : ℝ) (by norm_num)
  let δ' : ℝ := min 1 (δ / 2)
  have hδ'_pos : 0 < δ' := lt_min one_pos (half_pos hδ_pos)
  have hδ'_le : δ' ≤ 1 := min_le_left _ _
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
    have hint_all : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 1 :=
      hv_cont.intervalIntegrable_of_Icc zero_le_one
    have hmono : ∫ t in (0 : ℝ)..δ', ‖v t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hδ'_pos.le hδ'_le
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_all
    have hlow : (1 / 2 : ℝ) * δ' ≤ ∫ t in (0 : ℝ)..δ', ‖v t‖ ^ 2 := by
      have hiδ : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 δ' :=
        hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (mem_uIcc.mpr (Or.inl ⟨hδ'_pos.le, hδ'_le⟩)))
      have hconst : ∫ _ in (0 : ℝ)..δ', (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..δ', ‖v t‖ ^ 2 :=
        intervalIntegral.integral_mono_on hδ'_pos.le intervalIntegrable_const hiδ fun t ht ↦ ?_
      · simpa [mul_comm] using hconst
      · have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ'_le⟩
        have hdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
        have hlt := hδ_ball ht_icc hdist
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).1]
    have hprod : 0 < (1 / 2 : ℝ) * δ' := mul_pos (by norm_num) hδ'_pos
    linarith only [hprod, hlow, hmono]
  have hsq : ‖waveSemigroup idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 2
      (by norm_num) 1 x₀‖ ^ 2 < ‖x₀‖ ^ 2 := by
    change (1 / 2 : ℝ) * ‖waveSemigroup idOp idOp_inj idOp_dense unitForm_symm
        unitForm_coercive 2 (by norm_num) 1 x₀‖ ^ 2 +
        2 * ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 = (1 / 2 : ℝ) * ‖x₀‖ ^ 2 at hid
    linarith only [hid, hint_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

private def constLp : ℝ →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_const u).toLp (fun _ ↦ u)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_const (u + v) :
            MemLp (fun _ : ℝ ↦ u + v) 2 (volume.restrict (Icc 0 1))),
          MemLp.coeFn_toLp (memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))),
          MemLp.coeFn_toLp (memLp_const v :
            MemLp (fun _ : ℝ ↦ v) 2 (volume.restrict (Icc 0 1))),
          Lp.coeFn_add ((memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u))
            ((memLp_const v :
              MemLp (fun _ : ℝ ↦ v) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ v))]
          with t h1 h2 h3 hadd
        rw [h1, hadd, Pi.add_apply, h2, h3]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_const (c • u) :
            MemLp (fun _ : ℝ ↦ c • u) 2 (volume.restrict (Icc 0 1))),
          MemLp.coeFn_toLp (memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))),
          Lp.coeFn_smul c ((memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u))]
          with t h1 h2 hsm
        rw [RingHom.id_apply, h1, hsm, Pi.smul_apply, h2] }
    1
    (fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hc : (fun _ : ℝ ↦ u) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          ((memLp_const u : MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp
            (fun _ ↦ u)) :=
        (MemLp.coeFn_toLp _).symm
      have hcongr :
          (fun t : ℝ ↦ ⟪((memLp_const u :
              MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u)) t,
            ((memLp_const u :
              MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u)) t⟫_ℝ)
            =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ u ^ 2 := by
        filter_upwards [hc] with t ht
        rw [← ht]
        change u * u = u ^ 2
        ring
      rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const]
      simp [Measure.real, Real.volume_Icc])

private theorem wave_zero_state_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Hyperbolic.state idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 0 le_rfl constLp
        0 0 0 t = 0 := by
  have huniq := Hyperbolic.state_unique idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive
    0 le_rfl constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (0 : EnergySpace ℝ unitForm_symm unitForm_coercive) zero_le_one (0 : ℝ)
    (y := fun _ ↦ (0 : ℝ)) (z := fun _ ↦ (0 : ℝ))
  have his : IsWeakWaveSolution idOp unitForm_symm unitForm_coercive 0 1 0
      (fun s ↦ (constLp (0 : ℝ) + 0) s) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨continuousOn_const, rfl, rfl, fun s _ ↦ by simp, fun s hs φ ↦ ?_⟩
    have hae : (constLp (0 : ℝ) + (0 : Lp ℝ 2 _) : Lp ℝ 2 _) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        0 := by
      rw [map_zero, add_zero]
      exact Lp.coeFn_zero _ 2 (volume.restrict (Icc (0 : ℝ) 1))
    have hcongr : ∫ r in (0 : ℝ)..s, ⟪(constLp (0 : ℝ) + 0 : Lp ℝ 2 _) r, idOp φ⟫_ℝ = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hs.1, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hae] with r hr
      rw [hr]
      simp
    rw [hcongr]
    simp
  have heq := huniq his ht
  change (⟨0, 0⟩ : EnergySpace ℝ unitForm_symm unitForm_coercive) = _ at heq
  exact heq.symm

private theorem wave_constrained_boundary_optimum :
    let E := EnergySpace ℝ unitForm_symm unitForm_coercive
    IsMinOn (Hyperbolic.reducedObjective idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive
      (T := (1 : ℝ)) 0 le_rfl zero_le_one constLp
      (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : E)
      (0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ)
      (ContinuousLinearMap.id ℝ E) ⟨1, 0⟩ (1 : ℝ)) (Iic (0 : ℝ)) (0 : ℝ) := by
  intro E
  refine (Hyperbolic.isMinOn_reducedObjective_iff idOp idOp_inj idOp_dense unitForm_symm
    unitForm_coercive (T := (1 : ℝ)) 0 le_rfl zero_le_one constLp
    (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : E)
    (0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ)
    (ContinuousLinearMap.id ℝ E) ⟨1, 0⟩ (1 : ℝ) (convex_Iic 0) zero_le_one
    (mem_Iic.mpr le_rfl)).mpr fun v hv ↦ ?_
  have hst : Hyperbolic.state idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 0 le_rfl
      constLp 0 0 0 1 = 0 :=
    wave_zero_state_zero 1 (right_mem_Icc.mpr zero_le_one)
  have h_adj_nonneg :
      0 ≤ ⟪constLp.adjoint (Hyperbolic.adjointStateVelL2 idOp idOp_inj idOp_dense unitForm_symm
        unitForm_coercive (T := (1 : ℝ)) 0 le_rfl zero_le_one constLp
        (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : E)
        (0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ)
        (ContinuousLinearMap.id ℝ E) ⟨1, 0⟩ (0 : ℝ)), v - 0⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    have hconst := MemLp.coeFn_toLp (memLp_const (v - 0) :
      MemLp (fun _ : ℝ ↦ v - 0) 2 (volume.restrict (Icc (0 : ℝ) 1)))
    have hadj_ae := Hyperbolic.adjointStateVelL2_ae_eq idOp idOp_inj idOp_dense unitForm_symm
      unitForm_coercive (T := (1 : ℝ)) 0 le_rfl zero_le_one constLp
      (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : E)
      (0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ)
      (ContinuousLinearMap.id ℝ E) ⟨1, 0⟩ (0 : ℝ)
    have hcongr :
        (fun t : ℝ ↦ ⟪Hyperbolic.adjointStateVelL2 idOp idOp_inj idOp_dense unitForm_symm
            unitForm_coercive (T := (1 : ℝ)) 0 le_rfl zero_le_one constLp
            (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : E)
            (0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ)
            (ContinuousLinearMap.id ℝ E) ⟨1, 0⟩ (0 : ℝ) t, constLp (v - 0) t⟫_ℝ)
          =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun t : ℝ ↦ (-Real.sin (1 - t)) * (v - 0) := by
      filter_upwards [hadj_ae, hconst, ae_restrict_mem measurableSet_Icc] with t hat hct ht
      have hconst_pt : constLp (v - 0) t = v - 0 := hct
      rw [hat, hconst_pt]
      have hvel_val :
          (Hyperbolic.adjointState idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive
            (T := (1 : ℝ)) 0 le_rfl zero_le_one constLp
            (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : E)
            (0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ)
            (ContinuousLinearMap.id ℝ E) ⟨1, 0⟩ (0 : ℝ) t).vel = -Real.sin (1 - t) := by
        dsimp [Hyperbolic.adjointState]
        have hzero_lp :
            ((ContinuousLinearMap.adjoint
              (0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ))
              ((0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ)
                (Hyperbolic.stateL2 idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive
                  0 le_rfl constLp 0 0 zero_le_one 0) - 0)) = 0 := by simp
        rw [hst, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.id_apply, zero_sub, hzero_lp]
        dsimp only [backwardWaveVec]
        have hsrc_ae :
            ((0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → E)
              =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
          Lp.coeFn_zero _ 2 (volume.restrict (Icc (0 : ℝ) 1))
        have hint0 :
            ∫ s in t..1, timeFlip unitForm_symm unitForm_coercive
              (waveSemigroup idOp idOp_inj idOp_dense unitForm_symm unitForm_coercive 0 le_rfl
                (s - t) (timeFlip unitForm_symm unitForm_coercive
                  ((0 : Lp E 2 (volume.restrict (Icc (0 : ℝ) 1))) s))) = 0 := by
          refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
          rw [uIoc_of_le ht.2, ← ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) hsrc_ae] with s hs
          rw [hs, Pi.zero_apply]
          ext <;> simp [show ({ pos := 0, vel := 0 } : E) = 0 from rfl]
        rw [hint0, add_zero]
        have htf_neg : timeFlip unitForm_symm unitForm_coercive
            (-(⟨1, 0⟩ : E)) = -(⟨1, 0⟩ : E) := by
          ext <;> simp
        rw [htf_neg, map_neg, waveSemigroup_harmonic (sub_nonneg.mpr ht.2), map_neg, timeFlip_apply]
        simp [neg_neg]
      rw [hvel_val]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [MeasureTheory.integral_congr_ae hcongr]
    have hint_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (-Real.sin (1 - t)) * (v - 0) := by
      refine MeasureTheory.integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hsin : 0 ≤ Real.sin (1 - t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2)
          (by linarith [ht.1, Real.two_le_pi])
      have hv0 : v - 0 ≤ 0 := by simpa using hv
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hsin) hv0
    exact hint_nn
  simpa only [smul_eq_mul, mul_zero, add_zero] using h_adj_nonneg

end ScalarWave

section InfiniteDimHilbert

private abbrev SeqHilbert := lp (fun _ : ℕ ↦ ℝ) 2

private theorem infdim_hyperbolic_control_exists_unique
    {T : ℝ} (hT : 0 ≤ T)
    (a : SeqHilbert →L[ℝ] SeqHilbert →L[ℝ] ℝ)
    (ha_symm : IsSymmetric a) (ha : IsCoercive a) (γ : ℝ) (hγ : 0 ≤ γ)
    (B : SeqHilbert →L[ℝ] Lp SeqHilbert 2 (volume.restrict (Icc 0 T)))
    (f : Lp SeqHilbert 2 (volume.restrict (Icc 0 T)))
    (x₀ yd yT : EnergySpace SeqHilbert ha_symm ha)
    (C : Lp (EnergySpace SeqHilbert ha_symm ha) 2 (volume.restrict (Icc 0 T)) →L[ℝ]
      EnergySpace SeqHilbert ha_symm ha)
    (CT : EnergySpace SeqHilbert ha_symm ha →L[ℝ] EnergySpace SeqHilbert ha_symm ha) :
    ∃! u, u ∈ (Metric.closedBall (0 : SeqHilbert) 1) ∧
      IsMinOn (Hyperbolic.reducedObjective (ContinuousLinearMap.id ℝ SeqHilbert)
        (fun _ _ h ↦ h) denseRange_id ha_symm ha γ hγ hT B f x₀ C yd CT yT 1)
        (Metric.closedBall (0 : SeqHilbert) 1) u :=
  Hyperbolic.existsUnique_hyperbolic_optimal_control (ContinuousLinearMap.id ℝ SeqHilbert)
    (fun _ _ h ↦ h) denseRange_id ha_symm ha γ hγ hT B f x₀ C yd CT yT 1
    (convex_closedBall 0 1) Metric.isClosed_closedBall
    (Metric.nonempty_closedBall.mpr zero_le_one) one_pos

end InfiniteDimHilbert

#print axioms OptimizationDynamics.PDE.Hyperbolic.waveOperator_isMaximallyMonotone
#print axioms OptimizationDynamics.PDE.Hyperbolic.waveOperator_closure_domain
#print axioms OptimizationDynamics.PDE.Hyperbolic.waveSemigroup_adjoint
#print axioms OptimizationDynamics.PDE.Hyperbolic.waveSemigroup_energy_identity
#print axioms OptimizationDynamics.PDE.Hyperbolic.waveSemigroup_energy_conserved
#print axioms OptimizationDynamics.PDE.Hyperbolic.mildWaveVec_isWeakWaveSolution
#print axioms OptimizationDynamics.PDE.Hyperbolic.eqOn_mildWaveVec_of_isWeakWaveSolution
#print axioms OptimizationDynamics.PDE.Hyperbolic.wave_state_adjoint_duality
#print axioms OptimizationDynamics.OptimalControl.Hyperbolic.hasFDerivAt_reducedObjective
#print axioms OptimizationDynamics.OptimalControl.Hyperbolic.isMinOn_reducedObjective_iff
#print axioms OptimizationDynamics.OptimalControl.Hyperbolic.existsUnique_hyperbolic_optimal_control
#print axioms OptimizationDynamics.OptimalControl.Hyperbolic.hyperbolic_optimal_control_perturbation

end OptimizationDynamicsTest.HyperbolicControl
