/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.WienerMRT
public import OptimizationDynamics.OptimalControl.Stochastic.BSDE
public import OptimizationDynamics.OptimalControl.Stochastic.BSDEStability
import OptimizationDynamics.Probability.WienerItoProcess
import OptimizationDynamics.Probability.WienerEulerIntegrals
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessPredictable
import OptimizationDynamics.Meta.Provenance

/-! # Reflected Backward SDEs, Penalization, and Snell Envelope Optimal Stopping

This module develops reflected backward stochastic differential equations (RBSDEs) on canonical
Wiener space `(C(ℝ≥0, ℝ), wienerFiltration, wienerMeasure)`, building directly on the
unconditional Pardoux–Peng theorem `existsUnique_wiener_bsde` from `WienerMRT.lean`
([pardouxpeng1990], Theorem 3.1; [karatzasshreve1991], Chapter 3; El Karoui–Kapoudjian–Pardoux–
Peng–Quenez 1997, *Ann. Probab.* 25(2):702–737).

*(Note: `elkaroui1997` is not yet registered in `docs/references.bib`; citations below use
existing verified keys `pardouxpeng1990` and `karatzasshreve1991`.)*

## Main definitions and results

* `IsReflectedWienerBSDESolution`: strong predictable `L²` solution `(Y, Z, β, Y₀, K)` to the
  reflected BSDE
  `Y_t = ξ + ∫_t^T f(s, Y_s, Z_s) ds + (K_T - K_t) - ∫_t^T Z_s dW_s`, `Y_t ≥ S_t`,
  with continuous nondecreasing adapted push process `K` (`K_0 = 0`) satisfying the Skorokhod
  flat-off minimality condition.
* `IsReflectedWienerBSDESolution.backward_eq`: backward integral representation on `[t, T]`.
* `penalizedDriver` / `penalizedPush`: penalization `f_n(t, ω, y, z) = f(t, ω, y, z) + n (S - y)⁺`
  and its continuous nondecreasing push process `K_n(t, ω) = n ∫₀ᵗ (S_s - Y_n(s))⁺ ds`.
* `existsUnique_penalized_wiener_bsde`: unconditional existence and uniqueness of the penalized
  Wiener BSDE for every `n : ℕ` (no `HasMartingaleRepresentation` hypothesis!), together with
  exact push-process properties (`K_n(0) = 0`, monotone, continuous, `L²`, flat when `Y_n ≥ S`).
* `reflected_bsde_supermartingale_ineq`: `Y_t + ∫₀ᵗ β_s ds` is a supermartingale on `[0, T]`.
* `reflected_bsde_expectation_ge_deterministic`: lower bound against all deterministic times.
* `reflected_bsde_optimal_stopping_time_ge`: discrete Snell-envelope upper bound over arbitrary
  finite-grid stopping times `τ ≤ T`.
* `reflected_bsde_hitting_time_exact`: pathwise exact optimal hitting time `τ*` with
  `K(τ*) = 0`, `τ* < T → Y(τ*) = S(τ*)`, and exact martingale-minus-payoff identity at `t = 0`.
* `reflected_bsde_const_driver_unique`: unconditional uniqueness of `(Y, Z, β, Y₀, K)` for any
  RBSDE with obstacle-independent driver `f(t, ω)` (via supermartingale/hitting-time comparison).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open scoped NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE

/-! ### 1. Reflected Wiener BSDE specification and backward equation -/

/-- A strong predictable `L²` solution `(Y, Z, β, Y₀, K)` to the reflected BSDE on `[0, T]`:
`Y_t = ξ + ∫_t^T f(s, Y_s, Z_s) ds + (K_T - K_t) - ∫_t^T Z_s dW_s`, `Y_t ≥ S_t`,
where `K` is a continuous nondecreasing adapted push process with `K_0 = 0` that stays flat on
every closed subinterval `[s, t] ⊆ [0, T]` where `S < Y` (Skorokhod minimality condition). -/
structure IsReflectedWienerBSDESolution (T : ℝ≥0)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ) (ξ : C(ℝ≥0, ℝ) → ℝ)
    (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (Z β : PredictableL2 wienerMeasure wienerFiltration T)
    (Y₀ : C(ℝ≥0, ℝ) → ℝ) (K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) : Prop where
  init_meas : StronglyMeasurable[wienerFiltration 0] Y₀
  init_memLp : MemLp Y₀ 2 wienerMeasure
  push_zero : ∀ᵐ ω ∂wienerMeasure, K 0 ω = 0
  push_mono : ∀ᵐ ω ∂wienerMeasure, MonotoneOn (fun t ↦ K t ω) (Set.Icc 0 T)
  push_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ K t ω) (Set.Icc 0 T)
  push_adapted : ∀ t ≤ T, StronglyMeasurable[wienerFiltration t] (K t)
  push_memLp : MemLp (K T) 2 wienerMeasure
  process_eq : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
    Y t ω = Y₀ ω - wienerDriftProcess T β t ω - K t ω + wienerItoIntegralProcess T Z t ω
  driver_ae : ⇑β =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
    fun z ↦ f z.1 z.2 (Y z.1 z.2) (Z z)
  terminal_ae : Y T =ᵐ[wienerMeasure] ξ
  obstacle_le : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, S t ω ≤ Y t ω
  skorokhod_flat : ∀ᵐ ω ∂wienerMeasure, ∀ s t, s ≤ t → t ≤ T →
    (∀ r ∈ Set.Icc s t, S r ω < Y r ω) → K t ω = K s ω

/-- Any ordinary Wiener BSDE solution whose state stays above the obstacle `S` is a reflected
BSDE solution with zero push process `K = 0`. -/
theorem IsWienerBSDESolution.toReflected_of_ge {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} (hsol : IsWienerBSDESolution T f ξ Y Z β Y₀)
    (hge : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, S t ω ≤ Y t ω) :
    IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ (fun _ _ ↦ 0) where
  init_meas := hsol.init_meas
  init_memLp := hsol.init_memLp
  push_zero := ae_of_all _ fun _ ↦ rfl
  push_mono := ae_of_all _ fun _ _ _ _ _ _ ↦ le_rfl
  push_cont := ae_of_all _ fun _ ↦ continuousOn_const
  push_adapted _ _ := stronglyMeasurable_const
  push_memLp := memLp_const 0
  process_eq := hsol.process_eq.mono fun ω hω t ht ↦ by simpa using hω t ht
  driver_ae := hsol.driver_ae
  terminal_ae := hsol.terminal_ae
  obstacle_le := hge
  skorokhod_flat := ae_of_all _ fun _ _ _ _ _ _ ↦ rfl

private lemma wienerDriftProcess_sub_ae {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (β : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun ω ↦ wienerDriftProcess T β t ω - wienerDriftProcess T β s ω) =ᵐ[wienerMeasure]
      fun ω ↦ ∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure := by
  have hsT : s ≤ T := hst.trans htT
  have hDall := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval β
  have hβ_slice := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β)).integrable one_le_two |>.prod_left_ae
  filter_upwards [hDall, hβ_slice] with ω hall hbω
  have hI : IntegrableOn (fun r ↦ β (r, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact hbω.restrict
  have hsplit : (∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure) =
      (∫ r in Set.Ioc 0 s, β (r, ω) ∂brownianTimeMeasure) +
        (∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hI.mono_set (Set.Ioc_subset_Ioc_right hst))
      (hI.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ s)))
  have hDs' : wienerDriftProcess T β s ω = ∫ r in Set.Ioc 0 s, β (r, ω) ∂brownianTimeMeasure :=
    hall s hsT
  have hDt' : wienerDriftProcess T β t ω = ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure :=
    hall t htT
  rw [hDt', hDs', hsplit]; ring

/-- Backward integral equation on `[t, T]` for any reflected Wiener BSDE solution. -/
theorem IsReflectedWienerBSDESolution.backward_eq {T t : ℝ≥0} (htT : t ≤ T)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K) :
    (fun ω ↦ Y t ω) =ᵐ[wienerMeasure] fun ω ↦
      ξ ω + (∫ s in Set.Ioc t T, β (s, ω) ∂brownianTimeMeasure) + (K T ω - K t ω) -
        (wienerItoIntegralProcess T Z T ω - wienerItoIntegralProcess T Z t ω) := by
  filter_upwards [hsol.process_eq, hsol.terminal_ae, wienerDriftProcess_sub_ae htT le_rfl β]
    with ω hω hT hsub
  have ht := hω t htT
  have hTeq := hω T le_rfl
  linarith

/-- Forward-interval equation on `[s, t]` (`s ≤ t ≤ T`) for any reflected Wiener BSDE solution. -/
theorem IsReflectedWienerBSDESolution.interval_eq {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K) :
    (fun ω ↦ Y s ω) =ᵐ[wienerMeasure] fun ω ↦
      Y t ω + (∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure) + (K t ω - K s ω) -
        (wienerItoIntegralProcess T Z t ω - wienerItoIntegralProcess T Z s ω) := by
  have hsT : s ≤ T := hst.trans htT
  filter_upwards [hsol.process_eq, wienerDriftProcess_sub_ae hst htT β] with ω hω hsub
  have hs := hω s hsT
  have ht := hω t htT
  linarith

/-! ### 2. Penalized Wiener BSDEs and push-process properties -/

/-- Penalized BSDE generator `f_n(t, ω, y, z) = f(t, ω, y, z) + n * max (S(t, ω) - y) 0`. -/
def penalizedDriver (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ) (S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (n : ℕ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) : ℝ :=
  f t ω y z + (n : ℝ) * max (S t ω - y) 0

/-- Continuous nondecreasing push process associated with a penalized BSDE solution:
`K_n(t, ω) = n * ∫_{(0, t]} max (S(s, ω) - Y(s, ω)) 0 ds`. -/
def penalizedPush (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  (n : ℝ) * ∫ s in Set.Ioc 0 t, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure

lemma penalizedDriver_lipschitz {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (n : ℕ)
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|) :
    ∀ t ω y₁ y₂ z₁ z₂,
      |penalizedDriver f S n t ω y₁ z₁ - penalizedDriver f S n t ω y₂ z₂| ≤
        ((Ly + n : ℝ≥0) : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂| := by
  intro t ω y₁ y₂ z₁ z₂
  have hmax_lip : |max (S t ω - y₁) 0 - max (S t ω - y₂) 0| ≤ |y₁ - y₂| := by
    have h1 := abs_max_sub_max_le_abs (S t ω - y₁) (S t ω - y₂) 0
    have h2 : |(S t ω - y₁) - (S t ω - y₂)| = |y₁ - y₂| := by
      rw [show (S t ω - y₁) - (S t ω - y₂) = -(y₁ - y₂) by ring, abs_neg]
    exact h2 ▸ h1
  calc |penalizedDriver f S n t ω y₁ z₁ - penalizedDriver f S n t ω y₂ z₂|
      = |(f t ω y₁ z₁ - f t ω y₂ z₂) +
          (n : ℝ) * (max (S t ω - y₁) 0 - max (S t ω - y₂) 0)| := by
        dsimp only [penalizedDriver]; ring_nf
    _ ≤ |f t ω y₁ z₁ - f t ω y₂ z₂| +
          |(n : ℝ) * (max (S t ω - y₁) 0 - max (S t ω - y₂) 0)| := abs_add_le _ _
    _ ≤ ((Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|) +
          (n : ℝ) * |max (S t ω - y₁) 0 - max (S t ω - y₂) 0| := by
        gcongr
        · exact hf_lip t ω y₁ y₂ z₁ z₂
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ ((Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|) + (n : ℝ) * |y₁ - y₂| := by
        gcongr
    _ = ((Ly + n : ℝ≥0) : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂| := by
        push_cast; ring

lemma penalizedPush_zero (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) (ω : C(ℝ≥0, ℝ)) :
    penalizedPush S Y n 0 ω = 0 := by
  simp [penalizedPush]

lemma penalizedPush_nonneg (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    0 ≤ penalizedPush S Y n t ω :=
  mul_nonneg (Nat.cast_nonneg n) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ le_max_right _ _)

lemma penalizedPush_flat_of_le (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ)
    {ω : C(ℝ≥0, ℝ)} {s t : ℝ≥0} (hst : s ≤ t)
    (hint : IntegrableOn (fun r ↦ max (S r ω - Y r ω) 0) (Set.Ioc 0 t) brownianTimeMeasure)
    (hge : ∀ r ∈ Set.Icc s t, S r ω ≤ Y r ω) :
    penalizedPush S Y n t ω = penalizedPush S Y n s ω := by
  dsimp only [penalizedPush]
  congr 1
  rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Set.Ioc_subset_Ioc_right hst))
      (hint.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ s)))]
  have hzero : ∫ r in Set.Ioc s t, max (S r ω - Y r ω) 0 ∂brownianTimeMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
      max_eq_right (sub_nonpos.mpr (hge r ⟨hr.1.le, hr.2⟩))
  rw [hzero, add_zero]

lemma penalizedPush_mono_of_integrableOn (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) {T : ℝ≥0}
    {ω : C(ℝ≥0, ℝ)}
    (hint : IntegrableOn (fun r ↦ max (S r ω - Y r ω) 0) (Set.Ioc 0 T) brownianTimeMeasure) :
    MonotoneOn (fun t ↦ penalizedPush S Y n t ω) (Set.Icc 0 T) := by
  intro s _ t ht hst
  dsimp only [penalizedPush]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  exact setIntegral_mono_set (hint.mono_set (Set.Ioc_subset_Ioc_right ht.2))
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hst))

/-- **Unconditional existence and uniqueness of the penalized Wiener BSDE** for every `n : ℕ`
([pardouxpeng1990], Theorem 3.1; El Karoui et al. 1997, Section 6).
Follows directly from `existsUnique_wiener_bsde` (`WienerMRT.lean`) with **no**
`HasMartingaleRepresentation` hypothesis.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997 "Theorem 3.1 (Penalized reflected BSDE approximation)"
  (relation := adapted)]
theorem existsUnique_penalized_wiener_bsde {T Ly Lz : ℝ≥0} (n : ℕ)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2) 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure) :
    (∃ Y Z β Y₀,
        IsWienerBSDESolution T (penalizedDriver f S n) ξ Y Z β Y₀ ∧
        IsStronglyPredictable wienerFiltration Y) ∧
      ∀ Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀,
        IsWienerBSDESolution T (penalizedDriver f S n) ξ Y₁ Z₁ β₁ Y₁₀ →
        IsWienerBSDESolution T (penalizedDriver f S n) ξ Y₂ Z₂ β₂ Y₂₀ →
        (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧
          Z₁ = Z₂ ∧ β₁ = β₂ ∧ (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  have hfn_meas : ∀ y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ penalizedDriver f S n p.1 p.2 y z) := fun y z ↦ by
    let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
    have hS' : StronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ S p.1 p.2) := hS_sp
    have hpos : StronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2 - y) 0) :=
      (hS'.sub stronglyMeasurable_const).sup stronglyMeasurable_const
    exact (hf_meas y z).add (stronglyMeasurable_const.mul hpos)
  have hfn_lip := penalizedDriver_lipschitz (S := S) n hf_lip
  have hfn0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ penalizedDriver f S n p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
    have heq : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ penalizedDriver f S n p.1 p.2 0 0) =
        fun p ↦ f p.1 p.2 0 0 + (n : ℝ) * max (S p.1 p.2) 0 := by
      ext p; simp [penalizedDriver]
    rw [heq]
    exact hf0.add (hS_mem.const_mul (n : ℝ))
  exact existsUnique_wiener_bsde hfn_meas hfn_lip hfn0 hξ_meas hξ_mem

/-! ### 3. Supermartingale property and Snell envelope optimal stopping -/

private lemma wienerItoIntegralProcess_memLp {T t : ℝ≥0} (htT : t ≤ T)
    (Z : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (wienerItoIntegralProcess T Z t) 2 wienerMeasure :=
  (Lp.memLp (wienerItoIntegralAt T t Z)).ae_eq (wienerItoIntegralProcess_modification T Z htT).symm

private lemma wienerDriftProcess_memLp {T t : ℝ≥0} (htT : t ≤ T)
    (β : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (wienerDriftProcess T β t) 2 wienerMeasure := by
  have h1 : wienerDriftProcess T β t =ᵐ[wienerMeasure]
      fun ω ↦ ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure :=
    (MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval β).mono fun _ h ↦ h t htT
  have hβ_int : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β p) 2
      ((timeMeasureT T).prod wienerMeasure) :=
    memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)
  have hle_m : brownianTimeMeasure.restrict (Set.Ioc 0 t) ≤ timeMeasureT T := by
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact Measure.restrict_le_self
  have hdom : Integrable
      (fun ω ↦ (t : ℝ) * ∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 ∂brownianTimeMeasure)
      wienerMeasure :=
    ((hβ_int.integrable_sq.mono_measure
      (Measure.prod_mono hle_m le_rfl)).integral_prod_right).const_mul (t : ℝ)
  have hsm : StronglyMeasurable (fun ω ↦ wienerDriftProcess T β t ω) :=
    ((MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
      T ContinuousMap.measurable_eval β).stronglyAdapted t).mono (wienerFiltration.le t)
  have hβ_sq_slice := hβ_int.integrable_sq.prod_left_ae
  have hβ_lin_slice := (hβ_int.integrable one_le_two).prod_left_ae
  have hmem_int : MemLp (fun ω ↦ ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure)
      2 wienerMeasure := by
    refine (memLp_two_iff_integrable_sq (hsm.aestronglyMeasurable.congr h1)).mpr ?_
    refine hdom.mono' ((hsm.aestronglyMeasurable.congr h1).pow 2) ?_
    filter_upwards [hβ_sq_slice, hβ_lin_slice] with ω hω2 hω1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
    · rw [← h0]; simp
    · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast hpos
      have hI2 : Integrable (fun r ↦ (β (r, ω)) ^ 2)
          (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]; exact hω2.restrict
      have hI1 : Integrable (fun r ↦ β (r, ω))
          (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]; exact hω1.restrict
      let s1 : ℝ := ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure
      let c : ℝ := s1 / (t : ℝ)
      have hbt_Ioc : brownianTimeMeasure (Set.Ioc (0 : ℝ≥0) t) = ENNReal.ofReal (t : ℝ) := by
        rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
          MathFin.ItoIntegralL2.timeMeasure_Ioc]; simp
      have hmeas : (brownianTimeMeasure.restrict (Set.Ioc 0 t)).real Set.univ = (t : ℝ) := by
        simp [Measure.real, hbt_Ioc]
      have : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 t)) :=
        ⟨by simp [hbt_Ioc]⟩
      have hconst_int : Integrable (fun _ : ℝ≥0 ↦ c ^ 2)
          (brownianTimeMeasure.restrict (Set.Ioc 0 t)) :=
        integrable_const (c ^ 2)
      have hvar_nn : 0 ≤ ∫ r in Set.Ioc 0 t, (β (r, ω) - c) ^ 2 ∂brownianTimeMeasure :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ r in Set.Ioc 0 t, (β (r, ω) - c) ^ 2 ∂brownianTimeMeasure =
          (∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 ∂brownianTimeMeasure) - 2 * c * s1 +
            (t : ℝ) * c ^ 2 := by
        have hrew : (fun r : ℝ≥0 ↦ (β (r, ω) - c) ^ 2) =
            fun r ↦ ((β (r, ω)) ^ 2 - (2 * c) * β (r, ω)) + c ^ 2 := by
          ext r; ring
        have h12 : Integrable (fun r : ℝ≥0 ↦ (β (r, ω)) ^ 2 - (2 * c) * β (r, ω))
            (brownianTimeMeasure.restrict (Set.Ioc 0 t)) :=
          hI2.sub (hI1.const_mul (2 * c))
        rw [hrew, integral_add h12 hconst_int,
          integral_sub hI2 (hI1.const_mul (2 * c)), integral_const_mul,
          integral_const, smul_eq_mul, hmeas]
      have hcs : s1 ^ 2 ≤ (t : ℝ) * ∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 ∂brownianTimeMeasure := by
        have h1' : 0 ≤ (∫ r in Set.Ioc 0 t, (β (r, ω)) ^ 2 ∂brownianTimeMeasure) -
            s1 ^ 2 / (t : ℝ) := by
          have : 2 * c * s1 - (t : ℝ) * c ^ 2 = s1 ^ 2 / (t : ℝ) := by
            dsimp only [c]; field_simp [ht_pos.ne']; ring
          linarith [hvar_nn, hexp]
        have := mul_le_mul_of_nonneg_left (sub_nonneg.mp h1') ht_pos.le
        field_simp [ht_pos.ne'] at this
        linarith
      exact hcs
  exact hmem_int.ae_eq h1.symm

lemma wienerItoIntegralProcess_setIntegral_eq {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (Z : PredictableL2 wienerMeasure wienerFiltration T)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[wienerFiltration s] A) :
    ∫ ω in A, (wienerItoIntegralProcess T Z t ω - wienerItoIntegralProcess T Z s ω)
      ∂wienerMeasure = 0 := by
  have hsT : s ≤ T := hst.trans htT
  have hm := wienerItoIntegralProcess_martingale T Z
  have hEq : ∫ ω in A, wienerItoIntegralProcess T Z t ω ∂wienerMeasure =
      ∫ ω in A, wienerItoIntegralProcess T Z s ω ∂wienerMeasure :=
    (hm.setIntegral_eq (i := ⟨s, hsT⟩) (j := ⟨t, htT⟩) hst hA).symm
  rw [integral_sub ((wienerItoIntegralProcess_memLp htT Z).integrable one_le_two).integrableOn
      ((wienerItoIntegralProcess_memLp hsT Z).integrable one_le_two).integrableOn,
    hEq, sub_self]

/-- **Supermartingale inequality for reflected Wiener BSDEs**
(El Karoui et al. 1997, Section 2; [pardouxpeng1990]).
For every `0 ≤ s ≤ t ≤ T` and every `wienerFiltration s`-measurable event `A`,
`∫_A Y_s dμ ≥ ∫_A (Y_t + ∫_{(s, t]} β_r dr) dμ`.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997 "Theorem 3.1 (Supermartingale property of reflected BSDE)"
  (relation := adapted)]
theorem reflected_bsde_supermartingale_ineq {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[wienerFiltration s] A) :
    ∫ ω in A, (Y t ω + ∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure ≤
      ∫ ω in A, Y s ω ∂wienerMeasure := by
  have hsT : s ≤ T := hst.trans htT
  have hK_mono_le : ∀ᵐ ω ∂wienerMeasure, 0 ≤ K t ω - K s ω :=
    hsol.push_mono.mono fun ω hm ↦ sub_nonneg.mpr (hm ⟨zero_le, hsT⟩ ⟨zero_le, htT⟩ hst)
  have hK_int : ∀ u ≤ T, Integrable (K u) wienerMeasure := fun u hu ↦ by
    refine ((hsol.push_memLp.integrable one_le_two).norm).mono'
      ((hsol.push_adapted u hu).mono (wienerFiltration.le u)).aestronglyMeasurable ?_
    filter_upwards [hsol.push_zero, hsol.push_mono] with ω h0 hm
    have h1 : 0 ≤ K u ω := h0 ▸ hm ⟨zero_le, zero_le⟩ ⟨zero_le, hu⟩ zero_le
    have h2 : K u ω ≤ K T ω := hm ⟨zero_le, hu⟩ ⟨zero_le, le_rfl⟩ hu
    rw [Real.norm_eq_abs, abs_of_nonneg h1, Real.norm_eq_abs, abs_of_nonneg (h1.trans h2)]
    exact h2
  have hD_int : Integrable (fun ω ↦ ∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure)
      wienerMeasure :=
    (((wienerDriftProcess_memLp htT β).sub (wienerDriftProcess_memLp hsT β)).integrable
      one_le_two).congr (wienerDriftProcess_sub_ae hst htT β)
  have hY_int : ∀ u ≤ T, Integrable (Y u) wienerMeasure := fun u hu ↦ by
    refine ((((hsol.init_memLp.integrable one_le_two).sub
      ((wienerDriftProcess_memLp hu β).integrable one_le_two)).sub (hK_int u hu)).add
      ((wienerItoIntegralProcess_memLp hu Z).integrable one_le_two)).congr ?_
    filter_upwards [hsol.process_eq] with ω hω
    exact (hω u hu).symm
  have hI_int := ((wienerItoIntegralProcess_memLp htT Z).sub
    (wienerItoIntegralProcess_memLp hsT Z)).integrable one_le_two
  have hdiff_eq : ∫ ω in A, Y s ω ∂wienerMeasure =
      ∫ ω in A, (Y t ω + ∫ r in Set.Ioc s t, β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure +
        ∫ ω in A, (K t ω - K s ω) ∂wienerMeasure -
        ∫ ω in A, (wienerItoIntegralProcess T Z t ω - wienerItoIntegralProcess T Z s ω)
          ∂wienerMeasure := by
    rw [setIntegral_congr_ae (wienerFiltration.le s A hA)
      ((hsol.interval_eq hst htT).mono fun ω h _ ↦ h)]
    have h1 := ((hY_int t htT).add hD_int).integrableOn (s := A)
    have h2 := ((hK_int t htT).sub (hK_int s hsT)).integrableOn (s := A)
    have h3 := hI_int.integrableOn (s := A)
    exact (integral_sub (h1.add h2) h3).trans (congrArg (· - _) (integral_add h1 h2))
  rw [hdiff_eq, wienerItoIntegralProcess_setIntegral_eq hst htT Z hA, sub_zero]
  have hnn : 0 ≤ ∫ ω in A, (K t ω - K s ω) ∂wienerMeasure :=
    integral_nonneg_of_ae (hK_mono_le.filter_mono ae_restrict_le)
  linarith

/-- **Deterministic lower bound for reflected Wiener BSDEs:**
`E[Y_0] ≥ E[∫_{(0, t]} β_r dr + S_t]` for every `t ∈ [0, T]`. -/
theorem reflected_bsde_expectation_ge_deterministic {T t : ℝ≥0} (htT : t ≤ T)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K)
    (hS_int : Integrable (S t) wienerMeasure) :
    ∫ ω, (S t ω + ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure ≤
      ∫ ω, Y 0 ω ∂wienerMeasure := by
  have hsup := reflected_bsde_supermartingale_ineq zero_le htT hsol
    (A := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hsup
  have hD_int : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure)
      wienerMeasure :=
    (((wienerDriftProcess_memLp htT β).sub (wienerDriftProcess_memLp zero_le β)).integrable
      one_le_two).congr (wienerDriftProcess_sub_ae zero_le htT β)
  have hK_int : Integrable (K t) wienerMeasure := by
    refine ((hsol.push_memLp.integrable one_le_two).norm).mono'
      ((hsol.push_adapted t htT).mono (wienerFiltration.le t)).aestronglyMeasurable ?_
    filter_upwards [hsol.push_zero, hsol.push_mono] with ω h0 hm
    have h1 : 0 ≤ K t ω := h0 ▸ hm ⟨zero_le, zero_le⟩ ⟨zero_le, htT⟩ zero_le
    have h2 : K t ω ≤ K T ω := hm ⟨zero_le, htT⟩ ⟨zero_le, le_rfl⟩ htT
    rw [Real.norm_eq_abs, abs_of_nonneg h1, Real.norm_eq_abs, abs_of_nonneg (h1.trans h2)]
    exact h2
  have hY_int : Integrable (Y t) wienerMeasure := by
    refine ((((hsol.init_memLp.integrable one_le_two).sub
      ((wienerDriftProcess_memLp htT β).integrable one_le_two)).sub hK_int).add
      ((wienerItoIntegralProcess_memLp htT Z).integrable one_le_two)).congr ?_
    filter_upwards [hsol.process_eq] with ω hω; exact (hω t htT).symm
  have hobs : ∫ ω, (S t ω + ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure ≤
      ∫ ω, (Y t ω + ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure :=
    integral_mono_ae (hS_int.add hD_int) (hY_int.add hD_int)
      (hsol.obstacle_le.mono fun ω hω ↦ add_le_add (hω t htT) le_rfl)
  exact hobs.trans hsup

/-- **Discrete Snell-envelope upper bound over stopping times on any finite grid**
`t 0 ≤ t 1 ≤ … ≤ t k = T`.
For every adapted stopping time `τ : C(ℝ≥0, ℝ) → ℝ≥0` taking values in `{t 0, …, t k}`,
`E[Y_0] ≥ E[∫_{(0, τ]} β_r dr + (if τ = T then ξ else S_τ)]`.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "Chapter 3 (Discrete Snell envelope upper bound for reflected BSDEs)"
  (relation := adapted)]
theorem reflected_bsde_optimal_stopping_time_ge {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K)
    {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht_mono : StrictMono t)
    (ht0 : t 0 = 0) (ht_end : t (Fin.last k) = T)
    (hS_int : ∀ i : Fin (k + 1), Integrable (S (t i)) wienerMeasure)
    (hξ_int : Integrable ξ wienerMeasure)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ_mem : ∀ ω, ∃ i : Fin (k + 1), τ ω = t i)
    (hτ_meas : ∀ i : Fin (k + 1), MeasurableSet[wienerFiltration (t i)] {ω | τ ω = t i}) :
    let reward : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
      (if τ ω = T then ξ ω else S (τ ω) ω) +
        ∫ r in Set.Ioc 0 (τ ω), β (r, ω) ∂brownianTimeMeasure
    ∫ ω, reward ω ∂wienerMeasure ≤ ∫ ω, Y 0 ω ∂wienerMeasure := by
  intro reward
  have ht_le : ∀ i : Fin (k + 1), t i ≤ T := fun i ↦ ht_end ▸ ht_mono.monotone (Fin.le_last i)
  have hK_int : ∀ u ≤ T, Integrable (K u) wienerMeasure := fun u hu ↦ by
    refine ((hsol.push_memLp.integrable one_le_two).norm).mono'
      ((hsol.push_adapted u hu).mono (wienerFiltration.le u)).aestronglyMeasurable ?_
    filter_upwards [hsol.push_zero, hsol.push_mono] with ω h0 hm
    have h1 : 0 ≤ K u ω := h0 ▸ hm ⟨zero_le, zero_le⟩ ⟨zero_le, hu⟩ zero_le
    have h2 : K u ω ≤ K T ω := hm ⟨zero_le, hu⟩ ⟨zero_le, le_rfl⟩ hu
    rw [Real.norm_eq_abs, abs_of_nonneg h1, Real.norm_eq_abs, abs_of_nonneg (h1.trans h2)]
    exact h2
  have hY_int : ∀ u ≤ T, Integrable (Y u) wienerMeasure := fun u hu ↦ by
    refine ((((hsol.init_memLp.integrable one_le_two).sub
      ((wienerDriftProcess_memLp hu β).integrable one_le_two)).sub (hK_int u hu)).add
      ((wienerItoIntegralProcess_memLp hu Z).integrable one_le_two)).congr ?_
    filter_upwards [hsol.process_eq] with ω hω; exact (hω u hu).symm
  have hD_int : ∀ u ≤ T,
      Integrable (fun ω ↦ ∫ r in Set.Ioc 0 u, β (r, ω) ∂brownianTimeMeasure) wienerMeasure :=
    fun u hu ↦
      (((wienerDriftProcess_memLp hu β).sub (wienerDriftProcess_memLp zero_le β)).integrable
        one_le_two).congr (wienerDriftProcess_sub_ae zero_le hu β)
  have hD_sub_int : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      Integrable (fun ω ↦ ∫ r in Set.Ioc u v, β (r, ω) ∂brownianTimeMeasure) wienerMeasure :=
    fun {u v} huv hvT ↦
      (((wienerDriftProcess_memLp hvT β).sub
          (wienerDriftProcess_memLp (huv.trans hvT) β)).integrable
        one_le_two).congr (wienerDriftProcess_sub_ae huv hvT β)
  have hD_split : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      ∀ᵐ ω ∂wienerMeasure,
        (∫ r in Set.Ioc 0 v, β (r, ω) ∂brownianTimeMeasure) =
          (∫ r in Set.Ioc 0 u, β (r, ω) ∂brownianTimeMeasure) +
            (∫ r in Set.Ioc u v, β (r, ω) ∂brownianTimeMeasure) := fun {u v} huv hvT ↦ by
    have hβ_slice := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp β)).integrable one_le_two |>.prod_left_ae
    filter_upwards [hβ_slice] with ω hbω
    have hI : IntegrableOn (fun r ↦ β (r, ω)) (Set.Ioc 0 v) brownianTimeMeasure := by
      dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hvT]
      exact hbω.restrict
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ u) huv]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hI.mono_set (Set.Ioc_subset_Ioc_right huv))
      (hI.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ u)))
  -- Backward induction on `j`: `∫_{t_j ≤ τ} reward ≤ ∫_{t_j ≤ τ} (Y_{t_j} + ∫_0^{t_j} β)`
  have hback : ∀ (m : ℕ) (hm : m ≤ k),
      let j : Fin (k + 1) := ⟨k - m, by omega⟩
      ∫ ω in {ω | t j ≤ τ ω}, reward ω ∂wienerMeasure ≤
        ∫ ω in {ω | t j ≤ τ ω},
          (Y (t j) ω + ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure := by
    intro m
    induction m with
    | zero =>
      intro _ j
      have hj : j = Fin.last k := Fin.ext (by simp [j])
      have htj : t j = T := by rw [hj, ht_end]
      have hA_m : MeasurableSet {ω | t j ≤ τ ω} := by
        have : {ω | t j ≤ τ ω} = {ω | τ ω = T} := by
          ext ω; constructor
          · intro hle; obtain ⟨i, hi⟩ := hτ_mem ω
            exact le_antisymm (hi ▸ ht_le i) (htj ▸ hle)
          · intro heq; change t j ≤ τ ω; exact le_of_eq (htj.trans heq.symm)
        rw [this, ← ht_end]; exact wienerFiltration.le (t (Fin.last k)) _ (hτ_meas _)
      refine integral_mono_ae ?_ ?_ ?_
      · have heq : ∀ᵐ ω ∂(wienerMeasure.restrict {ω | t j ≤ τ ω}),
            reward ω = ξ ω + ∫ r in Set.Ioc 0 T, β (r, ω) ∂brownianTimeMeasure := by
          filter_upwards [ae_restrict_mem hA_m] with ω hω
          have hτT : τ ω = T := by
            obtain ⟨i, hi⟩ := hτ_mem ω
            exact le_antisymm (hi ▸ ht_le i) (htj ▸ hω)
          simp [reward, hτT]
        exact (hξ_int.add (hD_int T le_rfl)).integrableOn.congr (heq.mono fun _ h ↦ h.symm)
      · exact ((hY_int (t j) (ht_le j)).add (hD_int (t j) (ht_le j))).integrableOn
      · filter_upwards [ae_restrict_mem hA_m, hsol.terminal_ae.filter_mono ae_restrict_le]
          with ω hω hT
        have hτT : τ ω = T := by
          obtain ⟨i, hi⟩ := hτ_mem ω
          exact le_antisymm (hi ▸ ht_le i) (htj ▸ hω)
        dsimp only [reward]
        rw [hτT, htj, ite_eq_left rfl, ← hT]
    | succ m ih =>
      intro hm j
      let j1 : Fin (k + 1) := ⟨k - m, by omega⟩
      have hjj1_lt : j < j1 := by change k - (m + 1) < k - m; omega
      have htle : t j < t j1 := ht_mono hjj1_lt
      let A := {ω | t j ≤ τ ω}
      let A_eq := {ω | τ ω = t j}
      let A_gt := {ω | t j1 ≤ τ ω}
      have hA_gt_filt : MeasurableSet[wienerFiltration (t j)] A_gt := by
        have hcompl : A_gt = (⋃ i : {i : Fin (k + 1) // i < j1}, {ω | τ ω = t i.1})ᶜ := by
          ext ω; constructor
          · intro hge
            simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
            rintro ⟨i, hi⟩ heq
            exact not_lt.mpr (heq ▸ hge) (ht_mono hi)
          · intro hnot
            obtain ⟨i, hi⟩ := hτ_mem ω
            change t j1 ≤ τ ω
            rw [hi]
            by_contra hlt; push Not at hlt
            have hij : i < j1 := by
              by_contra hge; push Not at hge
              exact not_lt.mpr (ht_mono.monotone hge) hlt
            exact hnot (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩)
        rw [hcompl]
        refine MeasurableSet.compl (MeasurableSet.iUnion fun ⟨i, hi⟩ ↦ ?_)
        have hij : t i ≤ t j := ht_mono.monotone (by
          change i.1 ≤ k - (m + 1)
          have : i.1 < k - m := hi
          omega)
        exact wienerFiltration.mono hij _ (hτ_meas i)
      have hdisj : Disjoint A_eq A_gt := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        have h1' : τ ω = t j := h1
        have h2' : t j1 ≤ τ ω := h2
        rw [h1'] at h2'
        exact not_le.mpr htle h2'
      have hunion : A = A_eq ∪ A_gt := by
        ext ω; constructor
        · intro hge
          obtain ⟨i, hi⟩ := hτ_mem ω
          by_cases he : τ ω = t j
          · exact Or.inl he
          · refine Or.inr ?_
            have : j1 ≤ i := by
              by_contra hlt; push Not at hlt
              have hij : i ≤ j := by
                change i.1 ≤ k - (m + 1)
                have : i.1 < k - m := hlt
                omega
              have hle : τ ω ≤ t j := hi ▸ ht_mono.monotone hij
              exact he (le_antisymm hle hge)
            change t j1 ≤ τ ω
            rw [hi]; exact ht_mono.monotone this
        · rintro (he | hge)
          · change t j ≤ τ ω
            exact le_of_eq (show τ ω = t j from he).symm
          · exact htle.le.trans hge
      have hA_eq_m : MeasurableSet A_eq := wienerFiltration.le (t j) A_eq (hτ_meas j)
      have hA_gt_m : MeasurableSet A_gt := wienerFiltration.le (t j) A_gt hA_gt_filt
      have hrew_eq_int : IntegrableOn reward A_eq wienerMeasure := by
        have hae : ∀ᵐ ω ∂(wienerMeasure.restrict A_eq),
            reward ω = (if t j = T then ξ ω else S (t j) ω) +
              ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure :=
          (ae_restrict_mem hA_eq_m).mono fun ω hω ↦ by
            have hω' : τ ω = t j := hω
            dsimp only [reward]; rw [hω']
        have hpay : Integrable (fun ω ↦ if t j = T then ξ ω else S (t j) ω) wienerMeasure := by
          split_ifs
          · exact hξ_int
          · exact hS_int j
        exact (hpay.add (hD_int (t j) (ht_le j))).integrableOn.congr (hae.mono fun _ h ↦ h.symm)
      have hrew_gt_int : IntegrableOn reward A_gt wienerMeasure := by
        have hsum_int : Integrable (fun ω ↦ ∑ i : Fin (k + 1),
            (|ξ ω| + |S (t i) ω| + |∫ r in Set.Ioc 0 (t i), β (r, ω) ∂brownianTimeMeasure|))
            wienerMeasure :=
          integrable_finsetSum Finset.univ fun i _ ↦
            (hξ_int.norm.add (hS_int i).norm).add (hD_int (t i) (ht_le i)).norm
        let firstHit : Fin (k + 1) → Set C(ℝ≥0, ℝ) := fun i ↦
          {ω | τ ω = t i ∧ ∀ l : Fin (k + 1), l < i → τ ω ≠ t l}
        have hfh_m : ∀ i : Fin (k + 1), MeasurableSet (firstHit i) := fun i ↦ by
          have heq : firstHit i = {ω | τ ω = t i} ∩
              ⋂ l : {l : Fin (k + 1) // l < i}, {ω | τ ω = t l.1}ᶜ := by
            ext ω; simp [firstHit]
          rw [heq]
          exact (wienerFiltration.le (t i) _ (hτ_meas i)).inter
            (MeasurableSet.iInter fun l ↦ (wienerFiltration.le (t l.1) _ (hτ_meas l.1)).compl)
        have hrew_decomp : reward = fun ω ↦ ∑ i : Fin (k + 1),
            (firstHit i).indicator (fun ω ↦
              (if t i = T then ξ ω else S (t i) ω) +
                ∫ r in Set.Ioc 0 (t i), β (r, ω) ∂brownianTimeMeasure) ω := by
          ext ω
          let hitSet : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ τ ω = t i
          have hne : hitSet.Nonempty := by
            obtain ⟨i, hi⟩ := hτ_mem ω
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          let i₀ := hitSet.min' hne
          have hi₀_eq : τ ω = t i₀ := (Finset.mem_filter.mp (Finset.min'_mem hitSet hne)).2
          have hi₀_mem : ω ∈ firstHit i₀ := ⟨hi₀_eq, fun l hl hτl ↦
            not_le.mpr hl (Finset.min'_le hitSet l
              (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hτl⟩))⟩
          rw [Finset.sum_eq_single i₀]
          · simp [Set.indicator_of_mem hi₀_mem, reward, hi₀_eq]
          · intro i _ hne'
            have hnot : ω ∉ firstHit i := fun ⟨h1, h2⟩ ↦ by
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · exact not_le.mpr hlt (Finset.min'_le hitSet i
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
              · exact h2 i₀ hgt hi₀_eq
            simp [Set.indicator_of_notMem hnot]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hrew_m : AEStronglyMeasurable reward wienerMeasure := by
          rw [hrew_decomp]
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
          have hpay : AEStronglyMeasurable (fun ω ↦ if t i = T then ξ ω else S (t i) ω)
              wienerMeasure := by
            split_ifs
            · exact hξ_int.aestronglyMeasurable
            · exact (hS_int i).aestronglyMeasurable
          exact (hpay.add (hD_int (t i) (ht_le i)).aestronglyMeasurable).indicator (hfh_m i)
        refine hsum_int.integrableOn.mono' hrew_m.restrict (ae_of_all _ fun ω ↦ ?_)
        obtain ⟨i, hi⟩ := hτ_mem ω
        have hsingle : ‖reward ω‖ ≤
            |ξ ω| + |S (t i) ω| + |∫ r in Set.Ioc 0 (t i), β (r, ω) ∂brownianTimeMeasure| := by
          dsimp only [reward]; rw [hi, Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          split_ifs <;> linarith [abs_nonneg (ξ ω), abs_nonneg (S (t i) ω)]
        have hnn : ∀ l ∈ (Finset.univ : Finset (Fin (k + 1))),
            0 ≤ |ξ ω| + |S (t l) ω| +
              |∫ r in Set.Ioc 0 (t l), β (r, ω) ∂brownianTimeMeasure| := fun l _ ↦
          add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        exact hsingle.trans (Finset.single_le_sum hnn (Finset.mem_univ i))
      have h1 : ∫ ω in A_eq, reward ω ∂wienerMeasure ≤
          ∫ ω in A_eq, (Y (t j) ω + ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure)
            ∂wienerMeasure := by
        refine integral_mono_ae hrew_eq_int
          ((hY_int (t j) (ht_le j)).add (hD_int (t j) (ht_le j))).integrableOn ?_
        filter_upwards [ae_restrict_mem hA_eq_m, hsol.obstacle_le.filter_mono ae_restrict_le,
          hsol.terminal_ae.filter_mono ae_restrict_le] with ω hω hobs hT
        dsimp only [reward]; rw [hω]
        split_ifs with heq
        · rw [heq, ← hT]
        · linarith [hobs (t j) (ht_le j)]
      have h2 : ∫ ω in A_gt, reward ω ∂wienerMeasure ≤
          ∫ ω in A_gt, (Y (t j) ω + ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure)
            ∂wienerMeasure := by
        have hih := ih (by omega)
        have hsup := reflected_bsde_supermartingale_ineq htle.le (ht_le j1) hsol hA_gt_filt
        have hsplit_eq : ∫ ω in A_gt,
              (Y (t j1) ω + ∫ r in Set.Ioc 0 (t j1), β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure =
            ∫ ω in A_gt,
              (Y (t j1) ω + ∫ r in Set.Ioc (t j) (t j1), β (r, ω) ∂brownianTimeMeasure)
              ∂wienerMeasure +
            ∫ ω in A_gt, (∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure)
              ∂wienerMeasure := by
          have hint_a : IntegrableOn
              (fun ω ↦ Y (t j1) ω + ∫ r in Set.Ioc (t j) (t j1), β (r, ω) ∂brownianTimeMeasure)
              A_gt wienerMeasure :=
            ((hY_int (t j1) (ht_le j1)).add (hD_sub_int htle.le (ht_le j1))).integrableOn
          have hint_b : IntegrableOn
              (fun ω ↦ ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure)
              A_gt wienerMeasure :=
            (hD_int (t j) (ht_le j)).integrableOn
          rw [← integral_add hint_a hint_b]
          exact integral_congr_ae ((hD_split htle.le (ht_le j1)).filter_mono ae_restrict_le |>.mono
            fun ω hω ↦ by dsimp only; rw [hω]; ring)
        have hrhs_split : ∫ ω in A_gt,
              (Y (t j) ω + ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure =
            ∫ ω in A_gt, Y (t j) ω ∂wienerMeasure +
            ∫ ω in A_gt, (∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure) ∂wienerMeasure :=
          integral_add (hY_int (t j) (ht_le j)).integrableOn (hD_int (t j) (ht_le j)).integrableOn
        linarith
      have hYrhs_int : Integrable (fun ω ↦ Y (t j) ω +
          ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure) wienerMeasure :=
        (hY_int (t j) (ht_le j)).add (hD_int (t j) (ht_le j))
      change ∫ ω in A, reward ω ∂wienerMeasure ≤
        ∫ ω in A, (Y (t j) ω + ∫ r in Set.Ioc 0 (t j), β (r, ω) ∂brownianTimeMeasure)
          ∂wienerMeasure
      rw [hunion, setIntegral_union hdisj hA_gt_m hrew_eq_int hrew_gt_int,
        setIntegral_union hdisj hA_gt_m hYrhs_int.integrableOn hYrhs_int.integrableOn]
      linarith
  have h0 := hback k le_rfl
  dsimp only at h0
  have hA0 : {ω | t ⟨k - k, by omega⟩ ≤ τ ω} = Set.univ := by
    ext ω; simp only [Nat.sub_self, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hτ_mem ω
    rw [hi]; exact ht_mono.monotone (Fin.zero_le i)
  have ht0' : t ⟨k - k, by omega⟩ = 0 := by
    have : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
    rw [this, ht0]
  rw [hA0, ht0', Measure.restrict_univ] at h0
  simpa using h0

/-- **Pathwise exact optimal hitting time for reflected Wiener BSDEs**
(El Karoui et al. 1997, Proposition 2.3).
On the full-measure event where `S, Y, K` are continuous on `[0, T]`, `S ≤ Y`, `Y_T = ξ`,
and `K` is flat on `{S < Y}`, the first hitting time
`τ*(ω) = sInf ({t ∈ [0, T] | Y_t(ω) = S_t(ω)} ∪ {T})` satisfies:
1. `0 ≤ τ*(ω) ≤ T`;
2. `K_{τ*(ω)}(ω) = 0` (no reflection occurs strictly before `τ*`);
3. if `τ*(ω) < T`, then `Y_{τ*(ω)}(ω) = S_{τ*(ω)}(ω)`;
4. `Y_0(ω) = (if τ*(ω) = T then ξ(ω) else S_{τ*(ω)}(ω)) + ∫_{(0, τ*]} β_r dr - I_{τ*}(Z)`.
Adapted from [elkaroui1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite elkaroui1997
  "Chapter 3 (Pathwise optimal hitting time for reflected BSDEs)"
  (relation := adapted)]
theorem reflected_bsde_hitting_time_exact {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K)
    (hS_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ S t ω) (Set.Icc 0 T)) :
    let τStar : C(ℝ≥0, ℝ) → ℝ≥0 := fun ω ↦
      sInf ({t : ℝ≥0 | t ∈ Set.Icc 0 T ∧ Y t ω = S t ω} ∪ {T})
    ∀ᵐ ω ∂wienerMeasure,
      τStar ω ≤ T ∧
      K (τStar ω) ω = 0 ∧
      (τStar ω < T → Y (τStar ω) ω = S (τStar ω) ω) ∧
      Y 0 ω = (if τStar ω = T then ξ ω else S (τStar ω) ω) +
        (∫ r in Set.Ioc 0 (τStar ω), β (r, ω) ∂brownianTimeMeasure) -
        wienerItoIntegralProcess T Z (τStar ω) ω := by
  intro τStar
  have hD_all : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerDriftProcess T β t ω = ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure :=
    MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all T ContinuousMap.measurable_eval β
  have hI0 : wienerItoIntegralProcess T Z 0 =ᵐ[wienerMeasure] 0 := by
    have hmod := wienerItoIntegralProcess_modification T Z zero_le
    have hEq : wienerItoIntegralAt T 0 = 0 := by
      refine ext_rectangleIndicators ?_
      rintro _ ⟨u, v, huv, hvT, F, hF, rfl⟩
      apply Lp.ext
      have hrect := wienerItoIntegralAt_predictableIndicator T 0 u v huv hvT F hF
      rw [min_eq_right zero_le, min_eq_right zero_le] at hrect
      have hind_eq : predictableIndicator wienerMeasure wienerFiltration T u v huv hvT F hF =
          simpleAssemblyT (μ := wienerMeasure) T wienerFiltration
            (iocSPT wienerFiltration huv hvT hF) := rfl
      rw [hind_eq] at hrect
      filter_upwards [hrect, Lp.coeFn_zero ℝ 2 wienerMeasure] with ω hr hz
      simpa [hz] using hr
    have h0 : wienerItoIntegralAt T 0 Z = 0 := by rw [hEq]; rfl
    rw [h0] at hmod
    exact hmod.trans (Lp.coeFn_zero ℝ 2 wienerMeasure)
  have hY_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
    filter_upwards [hsol.process_eq, hsol.push_cont,
      MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
      wienerItoIntegralProcess_continuousOn T Z] with ω hω hK hD hI
    refine (((continuousOn_const.sub hD).sub hK).add hI).congr fun t ht ↦ hω t ht.2
  filter_upwards [hsol.push_zero, hsol.push_mono, hsol.push_cont, hsol.process_eq,
    hsol.terminal_ae, hsol.obstacle_le, hsol.skorokhod_flat, hS_cont, hY_cont,
    hD_all, hI0] with ω hK0 _hKm hKc hpeq hT hobs hflat hSc hYc hD hI0ω
  let Hset : Set ℝ≥0 := {t : ℝ≥0 | t ∈ Set.Icc 0 T ∧ Y t ω = S t ω} ∪ {T}
  have hH_ne : Hset.Nonempty := ⟨T, Or.inr rfl⟩
  have hτ_le : τStar ω ≤ T := csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (Or.inr rfl)
  have hH_closed : IsClosed Hset := by
    have h1 : IsClosed {t : ℝ≥0 | t ∈ Set.Icc 0 T ∧ Y t ω = S t ω} := by
      have heq : {t : ℝ≥0 | t ∈ Set.Icc 0 T ∧ Y t ω = S t ω} =
          Set.Icc 0 T ∩ (fun t ↦ Y t ω - S t ω) ⁻¹' {0} := by
        ext t; simp [sub_eq_zero]
      rw [heq]
      exact (hYc.sub hSc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact h1.union isClosed_singleton
  have hτ_mem : τStar ω ∈ Hset := hH_closed.csInf_mem hH_ne ⟨0, fun _ _ ↦ zero_le⟩
  have hlt_strict : ∀ r : ℝ≥0, r < τStar ω → S r ω < Y r ω := fun r hr ↦ by
    have hle : S r ω ≤ Y r ω := hobs r (hr.le.trans hτ_le)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hrH : r ∈ Hset := Or.inl ⟨⟨zero_le, hr.le.trans hτ_le⟩, heq.symm⟩
    exact not_le.mpr hr (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hrH)
  have hKτ : K (τStar ω) ω = 0 := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ τStar ω) with h0 | hpos
    · rw [← h0, hK0]
    · have hflat_lt : ∀ r : ℝ≥0, r < τStar ω → K r ω = 0 := fun r hr ↦ by
        have := hflat 0 r zero_le (hr.le.trans hτ_le) fun u hu ↦
          hlt_strict u (lt_of_le_of_lt hu.2 hr)
        rw [this, hK0]
      have : (𝓝[<] (τStar ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      have hcont_at : Tendsto (fun r ↦ K r ω) (𝓝[<] (τStar ω)) (𝓝 (K (τStar ω) ω)) :=
        (hKc.continuousWithinAt ⟨zero_le, hτ_le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_id.mono_left nhdsWithin_le_nhds)
            (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : r < τStar ω) ↦
              ⟨zero_le, hr.le.trans hτ_le⟩))
      have hzero_lim : Tendsto (fun r ↦ K r ω) (𝓝[<] (τStar ω)) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r hr ↦
          (hflat_lt r hr).symm)
      exact tendsto_nhds_unique hcont_at hzero_lim
  have hhit : τStar ω < T → Y (τStar ω) ω = S (τStar ω) ω := fun hlt ↦ by
    rcases hτ_mem with ⟨_, heq⟩ | hT'
    · exact heq
    · exact absurd hT' hlt.ne
  have hY0 : Y 0 ω = Y₀ ω := by
    have h := hpeq 0 zero_le
    have hI0' : wienerItoIntegralProcess T Z 0 ω = 0 := hI0ω
    rw [hD 0 zero_le, hK0, hI0'] at h
    simpa using h
  refine ⟨hτ_le, hKτ, hhit, ?_⟩
  have hτ_eq := hpeq (τStar ω) hτ_le
  rw [hD (τStar ω) hτ_le, hKτ, sub_zero] at hτ_eq
  have hval : Y (τStar ω) ω = if τStar ω = T then ξ ω else S (τStar ω) ω := by
    split_ifs with heq
    · rw [heq, hT]
    · exact hhit (lt_of_le_of_ne hτ_le heq)
  linarith

end OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
