/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Hyperbolic.L2Operators
public import OptimizationDynamics.OptimalControl.Parabolic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Optimal control of second-order hyperbolic variational PDEs

This module formalizes the optimal control of damped or conservative second-order wave
equations

  `y''(t) + γ y'(t) + A y(t) = B u(t) + f(t),  (y(0), y'(0)) = (y₀, y₁)`

driven by a bounded control-to-forcing operator `B : U →L[ℝ] L²(0, T; H)`, written as a
first-order evolution in the energy Hilbert space `EnergySpace H ha_symm ha`:
- Well-posedness, continuity, uniqueness, and stability of the weak hyperbolic state
  `(statePos u, stateVel u)`.
- Well-posedness and `L²`-representation of the backward wave adjoint velocity component
  `adjointStateVelL2 u` via the time-reversed wave semigroup.
- Fréchet differentiability of the reduced distributed-plus-terminal quadratic tracking
  objective, variational inequality optimality characterization, existence and uniqueness
  of optimal controls on nonempty closed convex subsets `K ⊆ U`, and target perturbation
  stability.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Hyperbolic
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl.Hyperbolic

section StateWellPosedness

variable {V H U : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)
  (γ : ℝ) (hγ : 0 ≤ γ)
  {T : ℝ}
  (B : U →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T)))
  (f : Lp H 2 (volume.restrict (Icc 0 T)))
  (x₀ : EnergySpace H ha_symm ha)

/-- Free (uncontrolled) wave energy trajectory solving `y'' + γ y' + A y = f`. -/
def freeState (t : ℝ) : EnergySpace H ha_symm ha :=
  mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ f t

/-- Controlled wave energy trajectory solving `y'' + γ y' + A y = B u + f`. -/
def state (u : U) (t : ℝ) : EnergySpace H ha_symm ha :=
  mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ (fun s ↦ (B u + f) s) t

/-- Position component `y(t) ∈ V` of the controlled wave state. -/
def statePos (u : U) (t : ℝ) : V :=
  (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u t).pos

/-- Velocity component `y'(t) ∈ H` of the controlled wave state. -/
def stateVel (u : U) (t : ℝ) : H :=
  (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u t).vel

/-- Free wave energy state in `L²(0, T; EnergySpace)`. -/
def freeStateL2 (hT : 0 ≤ T) :
    Lp (EnergySpace H ha_symm ha) 2 (volume.restrict (Icc 0 T)) :=
  (memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT x₀
    (wave_integrableOn_of_lp f)).toLp _

/-- Controlled wave energy state `freeStateL2 + waveDuhamelL2 (B u)` in
`L²(0, T; EnergySpace)`. -/
def stateL2 (hT : 0 ≤ T) (u : U) :
    Lp (EnergySpace H ha_symm ha) 2 (volume.restrict (Icc 0 T)) :=
  freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT +
    waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT (B u)

@[simp]
theorem state_initial (u : U) :
    state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u 0 = x₀ :=
  mildWaveVec_initial ι hι_inj hι_dense ha_symm ha γ hγ x₀ _

theorem state_continuousOn (u : U) :
    ContinuousOn (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u) (Icc 0 T) :=
  continuousOn_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀
    (wave_integrableOn_of_lp (B u + f))

/-- **Existence of the controlled weak hyperbolic state.** For every control `u ∈ U`,
`(statePos u, stateVel u)` satisfies the second-order variational wave equation on `[0, T]`. -/
theorem state_spec (hT : 0 ≤ T) (u : U) :
    IsWeakWaveSolution ι ha_symm ha γ T x₀ (fun s ↦ (B u + f) s)
      (statePos ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u)
      (stateVel ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u) :=
  mildWaveVec_isWeakWaveSolution ι hι_inj hι_dense ha_symm ha γ hγ hT x₀
    (wave_integrableOn_of_lp (B u + f))

/-- **Uniqueness of the controlled weak hyperbolic state.** -/
theorem state_unique (hT : 0 ≤ T) (u : U) {y : ℝ → V} {z : ℝ → H}
    (hyz : IsWeakWaveSolution ι ha_symm ha γ T x₀ (fun s ↦ (B u + f) s) y z) :
    EqOn (fun t ↦ (⟨y t, z t⟩ : EnergySpace H ha_symm ha))
      (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u) (Icc 0 T) :=
  eqOn_mildWaveVec_of_isWeakWaveSolution ι hι_inj hι_dense ha_symm ha γ hγ hT x₀
    (wave_integrableOn_of_lp (B u + f)) hyz

private theorem eventual_uIoc_of_Icc {E : Type*}
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {φ₁ φ₂ : ℝ → E}
    (hφ : φ₁ =ᵐ[volume.restrict (Icc 0 T)] φ₂) :
    ∀ᵐ s : ℝ, s ∈ uIoc 0 t → φ₁ s = φ₂ s := by
  rw [uIoc_of_le ht0, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)) hφ

theorem stateL2_ae_eq (hT : 0 ≤ T) (u : U) :
    (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u :
        ℝ → EnergySpace H ha_symm ha) =ᵐ[volume.restrict (Icc 0 T)]
      state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u := by
  have hfree := MemLp.coeFn_toLp
    (memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT x₀
      (wave_integrableOn_of_lp f))
  have hduh := waveDuhamelL2_ae_eq ι hι_inj hι_dense ha_symm ha γ hγ hT (B u)
  have hadd := Lp.coeFn_add (freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT)
    (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT (B u))
  filter_upwards [hfree, hduh, hadd, ae_restrict_mem measurableSet_Icc] with
      t hft hdt hat ht
  dsimp only [stateL2, freeStateL2] at hat ⊢
  rw [hat, Pi.add_apply, hft, hdt]
  have hsum := mildWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ x₀ 0
    (f : ℝ → H) (B u : ℝ → H) ht.1 ht.2
    (wave_integrableOn_of_lp f) (wave_integrableOn_of_lp (B u))
  rw [add_zero] at hsum
  rw [← hsum, state]
  dsimp [mildWaveVec]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventual_uIoc_of_Icc ht.1 ht.2 (Lp.coeFn_add (B u) f)] with s hs_ae hs
  congr 2
  exact (add_comm ((f : ℝ → H) s) ((B u : ℝ → H) s)).trans (hs_ae hs).symm

theorem state_terminal_eq_free_add_duhamel (hT : 0 ≤ T) (u : U) :
    state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T =
      freeState ι hι_inj hι_dense ha_symm ha γ hγ f x₀ T +
        waveTerminal ι hι_inj hι_dense ha_symm ha γ hγ hT (B u) := by
  have hsum := mildWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ x₀ 0
    (f : ℝ → H) (B u : ℝ → H) hT le_rfl
    (wave_integrableOn_of_lp f) (wave_integrableOn_of_lp (B u))
  rw [add_zero] at hsum
  change state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T =
    mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ (f : ℝ → H) T +
      mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ 0 (B u : ℝ → H) T
  rw [← hsum, state]
  dsimp [mildWaveVec]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventual_uIoc_of_Icc hT le_rfl (Lp.coeFn_add (B u) f)] with s hs_ae hs
  congr 2
  exact (hs_ae hs).trans (by simp [add_comm])

/-- Pointwise stability of the wave energy state with respect to control perturbations. -/
theorem state_stability (hT : 0 ≤ T) (u₁ u₂ : U) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u₁ t -
        state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u₂ t‖ ≤
      Real.sqrt T * ‖B‖ * ‖u₁ - u₂‖ := by
  have hb := mildWaveVec_stability ι hι_inj hι_dense ha_symm ha γ hγ x₀ x₀ ht0 htT
    (wave_integrableOn_of_lp (B u₁ + f)) (wave_integrableOn_of_lp (B u₂ + f))
  rw [sub_self, norm_zero, zero_add] at hb
  have hsub_ae : (fun s ↦ (B u₁ + f) s - (B u₂ + f) s) =ᵐ[volume.restrict (Icc 0 T)]
      ⇑(B (u₁ - u₂)) := by
    have h1 := Lp.coeFn_add (B u₁) f
    have h2 := Lp.coeFn_add (B u₂) f
    have h3 := Lp.coeFn_sub (B u₁) (B u₂)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    simp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3
    rw [map_sub, hs1, hs2, hs3]
    abel
  have hint_eq : ∫ s in (0 : ℝ)..t, ‖(B u₁ + f) s - (B u₂ + f) s‖ =
      ∫ s in (0 : ℝ)..t, ‖B (u₁ - u₂) s‖ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [eventual_uIoc_of_Icc ht0 htT hsub_ae] with s hs_ae hs
    rw [hs_ae hs]
  have hi_T : IntervalIntegrable (fun s ↦ ‖B (u₁ - u₂) s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (wave_integrableOn_of_lp (B (u₁ - u₂))).norm
  have hmono : ∫ s in (0 : ℝ)..t, ‖B (u₁ - u₂) s‖ ≤ ∫ s in (0 : ℝ)..T, ‖B (u₁ - u₂) s‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht0 htT
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hi_T
  have hcs := wave_norm_integral_lp_le hT (B (u₁ - u₂))
  have hop : Real.sqrt T * ‖B (u₁ - u₂)‖ ≤ Real.sqrt T * (‖B‖ * ‖u₁ - u₂‖) :=
    mul_le_mul_of_nonneg_left (B.le_opNorm (u₁ - u₂)) (Real.sqrt_nonneg T)
  calc ‖state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u₁ t -
          state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u₂ t‖
    _ ≤ ∫ s in (0 : ℝ)..t, ‖(B u₁ + f) s - (B u₂ + f) s‖ := hb
    _ = ∫ s in (0 : ℝ)..t, ‖B (u₁ - u₂) s‖ := hint_eq
    _ ≤ ∫ s in (0 : ℝ)..T, ‖B (u₁ - u₂) s‖ := hmono
    _ ≤ Real.sqrt T * ‖B (u₁ - u₂)‖ := hcs
    _ ≤ Real.sqrt T * (‖B‖ * ‖u₁ - u₂‖) := hop
    _ = Real.sqrt T * ‖B‖ * ‖u₁ - u₂‖ := (mul_assoc _ _ _).symm

end StateWellPosedness

section OptimalControl

variable {V H U Yd YT : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Yd] [InnerProductSpace ℝ Yd] [CompleteSpace Yd]
  [NormedAddCommGroup YT] [InnerProductSpace ℝ YT] [CompleteSpace YT]
  (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)
  (γ : ℝ) (hγ : 0 ≤ γ)
  {T : ℝ} (hT : 0 ≤ T)
  (B : U →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T)))
  (f : Lp H 2 (volume.restrict (Icc 0 T)))
  (x₀ : EnergySpace H ha_symm ha)
  (C : Lp (EnergySpace H ha_symm ha) 2 (volume.restrict (Icc 0 T)) →L[ℝ] Yd) (yd : Yd)
  (CT : EnergySpace H ha_symm ha →L[ℝ] YT) (yT : YT)

/-- Backward wave adjoint energy trajectory associated to control `u ∈ U`, solving the
time-reversed wave evolution with distributed forcing `C* (C x(u) - yd)` and terminal datum
`p(T) = CT* (CT x(u)(T) - yT)`. -/
def adjointState (u : U) (t : ℝ) : EnergySpace H ha_symm ha :=
  backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T
    (CT.adjoint (CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT))
    (C.adjoint (C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd)) t

/-- The `L²(0, T; H)` velocity component of the backward wave adjoint state, which enters the
reduced control gradient `B* p_vel(u) + α u`. -/
def adjointStateVelL2 (u : U) : Lp H 2 (volume.restrict (Icc 0 T)) :=
  backwardWaveTerminalL2 ι hι_inj hι_dense ha_symm ha γ hγ hT
      (CT.adjoint (CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT)) +
    backwardWaveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT
      (C.adjoint (C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd))

omit [CompleteSpace U] in
@[simp]
theorem adjointState_terminal (u : U) :
    adjointState ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT u T =
      CT.adjoint (CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT) :=
  backwardWaveVec_terminal ι hι_inj hι_dense ha_symm ha γ hγ T _ _

omit [CompleteSpace U] in
theorem adjointState_continuousOn (u : U) :
    ContinuousOn
      (adjointState ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT u) (Icc 0 T) :=
  continuousOn_backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ _
    (wave_integrableOn_of_lp _)

omit [CompleteSpace U] in
theorem adjointStateVelL2_ae_eq (u : U) :
    (adjointStateVelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT u :
        ℝ → H) =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ (adjointState ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT u t).vel := by
  let pT := CT.adjoint (CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT)
  let r := C.adjoint (C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd)
  have h1 := backwardWaveTerminalL2_ae_eq ι hι_inj hι_dense ha_symm ha γ hγ hT pT
  have h2 := backwardWaveDuhamelL2_ae_eq ι hι_inj hι_dense ha_symm ha γ hγ hT r
  have hadd := Lp.coeFn_add (backwardWaveTerminalL2 ι hι_inj hι_dense ha_symm ha γ hγ hT pT)
    (backwardWaveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT r)
  filter_upwards [h1, h2, hadd, ae_restrict_mem measurableSet_Icc] with t h1t h2t hat ht
  dsimp only [pT, r] at h1t h2t
  rw [adjointStateVelL2, hat, Pi.add_apply, h1t, h2t]
  have hb := backwardWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ pT 0
    (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) (r : ℝ → EnergySpace H ha_symm ha)
    ht.1 ht.2
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) (Icc 0 T))
    (wave_integrableOn_of_lp r)
  rw [add_zero] at hb
  have hzr : (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) +
      (r : ℝ → EnergySpace H ha_symm ha) = (r : ℝ → EnergySpace H ha_symm ha) := by
    funext _
    simp
  rw [hzr] at hb
  simpa [adjointState, pT, r] using congrArg EnergySpace.vel hb.symm

/-- Control-to-observation bounded linear map into `WithLp 2 (Yd × YT)` for the homogeneous
wave sensitivity `u ↦ (C x_hom(u), CT x_hom(u)(T))`. -/
def controlToObsOp : U →L[ℝ] WithLp 2 (Yd × YT) :=
  prodObs ((C.comp (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B)
    ((CT.comp (waveTerminal ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B)

/-- Shifted target `(yd - C freeStateL2, yT - CT (freeState T))` in `WithLp 2 (Yd × YT)`. -/
def targetShift : WithLp 2 (Yd × YT) :=
  WithLp.toLp 2 (yd - C (freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT),
    yT - CT (freeState ι hι_inj hι_dense ha_symm ha γ hγ f x₀ T))

/-- Reduced quadratic distributed-plus-terminal tracking objective for the second-order
wave equation. -/
def reducedObjective (α : ℝ) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd‖ ^ 2 +
    (1 / 2 : ℝ) * ‖CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT‖ ^ 2 +
    α / 2 * ‖u‖ ^ 2

/-- Reduced Riesz gradient computed from the backward wave adjoint velocity component:
`∇J(u) = B* p_vel(u) + α u`. -/
def reducedGradient (α : ℝ) (u : U) : U :=
  B.adjoint (adjointStateVelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT u) +
    α • u

omit [CompleteSpace U] [CompleteSpace Yd] [CompleteSpace YT] in
theorem reducedObjective_eq_trackingObjective (α : ℝ) (u : U) :
    reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α u =
      trackingObjective
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT) α u := by
  have hd1 : (C.comp (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B u -
      (yd - C (freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT)) =
      C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd := by
    simp only [stateL2, ContinuousLinearMap.comp_apply, map_add]
    abel
  have hd2 : (CT.comp (waveTerminal ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B u -
      (yT - CT (freeState ι hι_inj hι_dense ha_symm ha γ hγ f x₀ T)) =
      CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT := by
    rw [state_terminal_eq_free_add_duhamel ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u]
    simp only [ContinuousLinearMap.comp_apply, map_add]
    abel
  have hsq : ‖controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT u -
      targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT‖ ^ 2 =
      ‖C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd‖ ^ 2 +
        ‖CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT‖ ^ 2 := by
    rw [controlToObsOp, targetShift, prodObs_apply]
    have hsub : WithLp.toLp 2
          ((C.comp (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B u,
           (CT.comp (waveTerminal ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B u) -
        WithLp.toLp 2
          (yd - C (freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT),
           yT - CT (freeState ι hι_inj hι_dense ha_symm ha γ hγ f x₀ T)) =
        WithLp.toLp 2
          (C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd,
           CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT) := by
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, hd1, hd2]
    rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  simp only [trackingObjective, reducedObjective, hsq]
  ring

theorem trackingGradient_eq_reducedGradient (α : ℝ) (u : U) :
    trackingGradient
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT) α u =
      reducedGradient ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α u := by
  have hd1 : (C.comp (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B u -
      (yd - C (freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT)) =
      C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd := by
    simp only [stateL2, ContinuousLinearMap.comp_apply, map_add]
    abel
  have hd2 : (CT.comp (waveTerminal ι hι_inj hι_dense ha_symm ha γ hγ hT)).comp B u -
      (yT - CT (freeState ι hι_inj hι_dense ha_symm ha γ hγ f x₀ T)) =
      CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT := by
    rw [state_terminal_eq_free_add_duhamel ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u]
    simp only [ContinuousLinearMap.comp_apply, map_add]
    abel
  have hdiff : controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT u -
      targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT =
      WithLp.toLp 2
        (C (stateL2 ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ hT u) - yd,
         CT (state ι hι_inj hι_dense ha_symm ha γ hγ B f x₀ u T) - yT) := by
    rw [controlToObsOp, targetShift, prodObs_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk, hd1, hd2]
  rw [trackingGradient, hdiff]
  simp only [reducedGradient, controlToObsOp, prodObs_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    waveDuhamelL2_adjoint, waveTerminal_adjoint, adjointStateVelL2, map_add]
  abel

/-- **Fréchet derivative of the reduced hyperbolic tracking objective.** The derivative at `u`
is represented by `B* p_vel(u) + α u` from the backward wave adjoint velocity component. -/
@[main_result, folklore]
theorem hasFDerivAt_reducedObjective (α : ℝ) (u : U) :
    HasFDerivAt (reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α)
      (innerSL ℝ
        (reducedGradient ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α u)) u := by
  have h := hasFDerivAt_trackingObjective
    (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
    (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT) α u
  rw [trackingGradient_eq_reducedGradient] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦
    reducedObjective_eq_trackingObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀
      C yd CT yT α v)

/-- **First-order optimality condition for hyperbolic optimal control.** On any convex
admissible control set `K ⊆ U`, `u ∈ K` minimizes `reducedObjective` if and only if
`⟪B* p_vel(u) + α u, v - u⟫ ≥ 0` for all `v ∈ K`. -/
@[main_result, folklore]
theorem isMinOn_reducedObjective_iff (α : ℝ) {K : Set U} (hK : Convex ℝ K) (hα : 0 ≤ α)
    {u : U} (hu : u ∈ K) :
    IsMinOn (reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α) K u ↔
      ∀ v ∈ K, 0 ≤ ⟪B.adjoint
          (adjointStateVelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT u) +
        α • u, v - u⟫_ℝ := by
  have hfun : reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α =
      trackingObjective
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT) α := by
    ext v
    exact reducedObjective_eq_trackingObjective ι hι_inj hι_dense ha_symm ha γ hγ hT
      B f x₀ C yd CT yT α v
  rw [hfun, isMinOn_trackingObjective_iff _ _ α hK hα hu]
  constructor
  · intro hvis v hv
    have h1 := hvis.2 hv
    change 0 ≤ ⟪trackingGradient
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT) α u,
      v - u⟫_ℝ at h1
    rw [trackingGradient_eq_reducedGradient] at h1
    exact h1
  · intro hvi
    refine ⟨hu, fun v hv ↦ ?_⟩
    change 0 ≤ ⟪trackingGradient
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT) α u,
      v - u⟫_ℝ
    rw [trackingGradient_eq_reducedGradient]
    exact hvi v hv

/-- **Existence and uniqueness of optimal hyperbolic controls.** For every `α > 0` and every
nonempty closed convex admissible control set `K ⊆ U`, there exists a unique optimal control
`u* ∈ K` minimizing the reduced wave tracking objective. -/
@[main_result, folklore]
theorem existsUnique_hyperbolic_optimal_control (α : ℝ) {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧
      IsMinOn (reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α)
        K u := by
  have hfun : reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd CT yT α =
      trackingObjective
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT) α := by
    ext v
    exact reducedObjective_eq_trackingObjective ι hι_inj hι_dense ha_symm ha γ hγ hT
      B f x₀ C yd CT yT α v
  rw [hfun]
  exact existsUnique_tracking_minimizer
    (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
    (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd CT yT)
    α hconv hclosed hne hα

/-- **Stability of optimal hyperbolic controls with respect to targets.** Perturbing
the distributed target `yd` or terminal energy target `yT` changes the optimal control by
at most `α⁻¹ ‖(controlToObsOp)* (yd₁ - yd₂, yT₁ - yT₂)‖`. -/
@[main_result, folklore]
theorem hyperbolic_optimal_control_perturbation (yd₁ yd₂ : Yd) (yT₁ yT₂ : YT) (α : ℝ)
    {K : Set U} (hK : Convex ℝ K) (hα : 0 < α) {u₁ u₂ : U}
    (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hmin₁ :
      IsMinOn (reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd₁ CT yT₁ α)
        K u₁)
    (hmin₂ :
      IsMinOn (reducedObjective ι hι_inj hι_dense ha_symm ha γ hγ hT B f x₀ C yd₂ CT yT₂ α)
        K u₂) :
    ‖u₁ - u₂‖ ≤ α⁻¹ *
      ‖(controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT).adjoint
        (WithLp.toLp 2 (yd₁ - yd₂, yT₁ - yT₂))‖ := by
  have h1 : IsMinOn (trackingObjective
      (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
      (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd₁ CT yT₁) α) K u₁ := by
    intro v hv
    simpa only [Set.mem_ofPred_eq, reducedObjective_eq_trackingObjective] using hmin₁ hv
  have h2 : IsMinOn (trackingObjective
      (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
      (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd₂ CT yT₂) α) K u₂ := by
    intro v hv
    simpa only [Set.mem_ofPred_eq, reducedObjective_eq_trackingObjective] using hmin₂ hv
  have hb := tracking_minimizer_perturbation
    (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
    (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd₁ CT yT₁) α
    (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
    (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd₂ CT yT₂)
    hK hα hu₁ hu₂ h1 h2
  have hgrad : trackingGradient
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd₁ CT yT₁) α u₂ -
      trackingGradient
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT)
        (targetShift ι hι_inj hι_dense ha_symm ha γ hγ hT f x₀ C yd₂ CT yT₂) α u₂ =
      -((controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT).adjoint
        (WithLp.toLp 2 (yd₁ - yd₂, yT₁ - yT₂))) := by
    simp only [trackingGradient, targetShift]
    rw [add_sub_add_right_eq_sub, ← map_sub]
    have hs : (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT u₂ -
          WithLp.toLp 2 (yd₁ - C (freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT),
            yT₁ - CT (freeState ι hι_inj hι_dense ha_symm ha γ hγ f x₀ T))) -
        (controlToObsOp ι hι_inj hι_dense ha_symm ha γ hγ hT B C CT u₂ -
          WithLp.toLp 2 (yd₂ - C (freeStateL2 ι hι_inj hι_dense ha_symm ha γ hγ f x₀ hT),
            yT₂ - CT (freeState ι hι_inj hι_dense ha_symm ha γ hγ f x₀ T))) =
        -(WithLp.toLp 2 (yd₁ - yd₂, yT₁ - yT₂)) := by
      rw [sub_sub_sub_cancel_left]
      rw [← WithLp.toLp_sub, ← WithLp.toLp_neg, Prod.mk_sub_mk, Prod.neg_mk]
      congr 1
      ext <;> simp
    rw [hs, map_neg]
  rwa [hgrad, norm_neg] at hb

end OptimalControl

end OptimizationDynamics.OptimalControl.Hyperbolic
