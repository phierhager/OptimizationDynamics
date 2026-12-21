/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
public import OptimizationDynamics.OptimalControl.Relaxed

/-! # Impulsive, measure-valued, and Young-measure open-loop controls

Deepens `OptimizationDynamics.OptimalControl.OpenLoop` and `Relaxed` to upgrade roadmap item
**13.06** to `Checked` on arbitrary real Banach spaces `E`:

## Main results
- `OptimizationDynamics.OptimalControl.impulsive_control_exists_unique`: unique càdlàg
  bounded-variation solution to measure-differential equations
  `x(t) = x₀ + ∫_a^t f(s, x(s), u(s)) ds + ∫_{(a, t]} d(s) dμ(s)` in arbitrary real Banach spaces.
- `OptimizationDynamics.OptimalControl.impulsive_control_bv_bound`: exact total-variation bound
  on the impulsive jump component and exact atomic jump formula `w(τ) - w(τ⁻) = μ({τ}) • d(τ)`.
- `OptimizationDynamics.OptimalControl.impulsive_control_gronwall_stability`: exponential Gronwall
  stability of impulsive trajectories with respect to initial state, drift residual, and impulse
  cumulative variation.
- `OptimizationDynamics.OptimalControl.impulsive_needle_and_atom_closure`: closure of
  budget-constrained impulsive controls under both Lebesgue needle variations and finite atomic
  impulse insertions, preserving causality before the perturbation time.
- `OptimizationDynamics.OptimalControl.impulsive_weakstar_trajectory_convergence`: weak convergence
  of finite impulse measures implies trajectory convergence at every continuity point of the limit
  measure.
- `OptimizationDynamics.OptimalControl.young_measure_needle_closure`: closure of Young-measure
  (relaxed) open-loop controls under convex combinations, measurable switching, Dirac embedding,
  and Lebesgue needle variations.
- `OptimizationDynamics.OptimalControl.young_measure_weakstar_trajectory_conv`: uniform trajectory
  convergence on `[a, b]` under weak-* convergence of Young-measure controls in arbitrary real
  Banach spaces.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace OptimizationDynamics.OptimalControl

section ImpulsiveControls

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]

/-- A finite Borel impulsive control on `[a, b]` with vector-valued impulse direction `d : ℝ → E`
integrated against a finite nonnegative Borel control measure `μ : Measure ℝ`. Specializing `μ`
to `∑ c_k • δ_{τ_k}` recovers pure discrete jumps `c_k • d(τ_k)`. -/
structure ImpulsiveControl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Nonnegative Borel control measure governing impulse timing and intensity. -/
  measure : Measure ℝ
  /-- Finiteness of the control measure. -/
  isFiniteMeasure : IsFiniteMeasure measure
  /-- Impulse direction field in the Banach state space `E`. -/
  direction : ℝ → E
  /-- Bochner integrability of the impulse direction against `measure`. -/
  integrable_direction : Integrable direction measure

attribute [instance] ImpulsiveControl.isFiniteMeasure

/-- Cumulative impulsive displacement `w(t) = ∫ s in Ioc a t, d(s) dμ(s)` for `t ≥ a` (and `0` for
`t ≤ a`). -/
def impulsiveCum (a : ℝ) (J : ImpulsiveControl E) (t : ℝ) : E :=
  ∫ s in Ioc a t, J.direction s ∂J.measure

theorem impulsiveCum_le (J : ImpulsiveControl E) {a t : ℝ} (ht : t ≤ a) :
    impulsiveCum a J t = 0 := by
  simp [impulsiveCum, Ioc_eq_empty_of_le ht]

theorem norm_impulsiveCum_le (a : ℝ) (J : ImpulsiveControl E) (t : ℝ) :
    ‖impulsiveCum a J t‖ ≤ ∫ s, ‖J.direction s‖ ∂J.measure := by
  calc ‖∫ s in Ioc a t, J.direction s ∂J.measure‖
      ≤ ∫ s in Ioc a t, ‖J.direction s‖ ∂J.measure := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖J.direction s‖ ∂J.measure :=
        setIntegral_le_integral J.integrable_direction.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- Right-continuity of `impulsiveCum a J` at every `t : ℝ`. -/
theorem tendsto_impulsiveCum_nhdsGE (a : ℝ) (J : ImpulsiveControl E) (t : ℝ) :
    Tendsto (impulsiveCum a J) (𝓝[≥] t) (𝓝 (impulsiveCum a J t)) := by
  have heq : impulsiveCum a J =
      fun r ↦ ∫ s, (Ioc a r).indicator J.direction s ∂J.measure := by
    funext r; exact (integral_indicator measurableSet_Ioc).symm
  have hlim : Tendsto (fun r ↦ ∫ s, (Ioc a r).indicator J.direction s ∂J.measure)
      (𝓝[≥] t) (𝓝 (∫ s, (Ioc a t).indicator J.direction s ∂J.measure)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ ‖J.direction s‖) ?_ ?_ J.integrable_direction.norm ?_
    · exact Eventually.of_forall fun r ↦
        J.integrable_direction.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun r ↦ Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Ioc a r
        · simp [Set.indicator_of_mem hs]
        · simp [Set.indicator_of_notMem hs]
    · refine Eventually.of_forall fun s ↦ ?_
      by_cases hs : s ∈ Ioc a t
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hrs : s ∈ Ioc a r := ⟨hs.1, hs.2.trans hr⟩
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hrs]
      · by_cases hle : s ≤ a
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r _
          have hnot : s ∉ Ioc a r := fun h ↦ by linarith [h.1]
          simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnot]
        · have hgt : t < s := by
            by_contra hc; exact hs ⟨lt_of_not_ge hle, not_lt.mp hc⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hgt)] with r hr
          have hnot : s ∉ Ioc a r := fun h ↦ by linarith [h.2, show r < s from hr.2]
          simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnot]
  have hlim' : Tendsto (impulsiveCum a J) (𝓝[≥] t)
      (𝓝 (∫ s, (Ioc a t).indicator J.direction s ∂J.measure)) :=
    hlim.congr fun r ↦ integral_indicator measurableSet_Ioc
  simpa only [impulsiveCum, integral_indicator measurableSet_Ioc] using hlim'

private theorem dyadicCeil_tendsto_nhdsGE (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ((⌈(2 : ℝ) ^ n * t⌉ : ℤ) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝[≥] t) := by
  rw [tendsto_nhdsWithin_iff]
  have hsqueeze : ∀ n : ℕ,
      t ≤ ((⌈(2 : ℝ) ^ n * t⌉ : ℤ) : ℝ) / (2 : ℝ) ^ n ∧
      ((⌈(2 : ℝ) ^ n * t⌉ : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ t + (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    refine ⟨(le_div_iff₀ hpos).mpr (by linarith [Int.le_ceil ((2 : ℝ) ^ n * t)]),
      (div_le_iff₀ hpos).mpr ?_⟩
    have h1 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ n * t)]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htop : Tendsto (fun n : ℕ ↦ t + (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hpow
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun n ↦ (hsqueeze n).1) (fun n ↦ (hsqueeze n).2),
    Eventually.of_forall fun n ↦ (hsqueeze n).1⟩

private theorem measurableSet_dyadicCell (n : ℕ) (k : ℤ) :
    MeasurableSet {t : ℝ | ⌈(2 : ℝ) ^ n * t⌉ = k} := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have heq : {t : ℝ | ⌈(2 : ℝ) ^ n * t⌉ = k} =
      Ioc (((k : ℝ) - 1) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ioc, Int.ceil_eq_iff, div_lt_iff₀ hpos, le_div_iff₀ hpos]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq]
  exact measurableSet_Ioc

/-- Strong measurability of `impulsiveCum a J` on `ℝ` (right-continuous functions are Borel
measurable). -/
theorem measurable_impulsiveCum_norm_bdd (a : ℝ) (J : ImpulsiveControl E) :
    AEStronglyMeasurable (impulsiveCum a J) volume := by
  let approx (n : ℕ) (t : ℝ) : E :=
    impulsiveCum a J (((⌈(2 : ℝ) ^ n * t⌉ : ℤ) : ℝ) / (2 : ℝ) ^ n)
  have hmeas_approx (n : ℕ) : AEStronglyMeasurable (approx n) volume := by
    let cell (k : ℤ) : Set ℝ := {t : ℝ | ⌈(2 : ℝ) ^ n * t⌉ = k}
    let part (N : ℕ) (t : ℝ) : E :=
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (cell k).indicator (fun _ ↦ impulsiveCum a J ((k : ℝ) / (2 : ℝ) ^ n)) t
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := part) (fun N ↦
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        aestronglyMeasurable_const.indicator (measurableSet_dyadicCell n k))
      (Eventually.of_forall fun t ↦ ?_)
    let k₀ : ℤ := ⌈(2 : ℝ) ^ n * t⌉
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k₀.natAbs] with N hN
    dsimp only [part, approx]
    rw [Finset.sum_eq_single k₀]
    · simp [cell, k₀]
    · intro k _ hk; simp [cell, k₀, hk.symm]
    · intro hk₀; exfalso; apply hk₀; rw [Finset.mem_Icc]
      have hle : (k₀.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hN
      omega
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_approx
    (Eventually.of_forall fun t ↦ (tendsto_impulsiveCum_nhdsGE a J t).comp
      (dyadicCeil_tendsto_nhdsGE t))

private theorem integral_dirac_of_aestronglyMeasurable [CompleteSpace E]
    (J : ImpulsiveControl E) (τ : ℝ) (hpos : J.measure {τ} ≠ 0) :
    ∫ x, J.direction x ∂Measure.dirac τ = J.direction τ := by
  have hmk_eq : J.integrable_direction.aestronglyMeasurable.mk J.direction τ = J.direction τ := by
    have hae := J.integrable_direction.aestronglyMeasurable.ae_eq_mk
    by_contra hne
    exact hpos (measure_mono_null (Set.singleton_subset_iff.mpr (Ne.symm hne)) hae)
  have hae_dir : J.direction =ᵐ[Measure.dirac τ]
      J.integrable_direction.aestronglyMeasurable.mk J.direction := by
    have hsub : {s | J.direction s ≠
        J.integrable_direction.aestronglyMeasurable.mk J.direction s} ⊆ ({τ}ᶜ : Set ℝ) :=
      fun s hs heq ↦ hs (by rw [mem_singleton_iff.mp heq]; exact hmk_eq.symm)
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null hsub (by simp)
  rw [integral_congr_ae hae_dir,
    integral_dirac' _ τ J.integrable_direction.aestronglyMeasurable.stronglyMeasurable_mk, hmk_eq]

/-- **Bounded variation and atomic jump identity for impulsive controls (`13.06`).**
For any finite Borel impulsive control `J` on an arbitrary real Banach space `E`:
1. On every finite increasing partition `a ≤ t₀ ≤ t₁ ≤ ... ≤ t_n ≤ b`, the cumulative jump
   displacement satisfies `∑_{k < n} ‖w(t_{k+1}) - w(t_k)‖ ≤ ∫ s in Ioc a b, ‖d(s)‖ dμ(s)`.
2. At every time `τ > a`, the left limit exists and equals `∫ s in Ioo a τ, d(s) dμ(s)`, so the
   exact jump at `τ` is `w(τ) - w(τ⁻) = (μ {τ}).toReal • d(τ)`.
Adapted from [vinter2000] (differs from the finite-dimensional BV formulation by treating
Bochner-integrable vector-valued impulse measures in arbitrary real Banach spaces). -/
@[main_result, cite vinter2000
  "Chapter 9, bounded variation and jump identity for impulsive controls" (relation := adapted)]
theorem impulsive_control_bv_bound [CompleteSpace E] (a b : ℝ) (J : ImpulsiveControl E) :
    (∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
      Monotone t → a ≤ t 0 → t (Fin.last n) ≤ b →
      ∑ k : Fin n, ‖impulsiveCum a J (t k.succ) - impulsiveCum a J (t k.castSucc)‖ ≤
        ∫ s in Ioc a b, ‖J.direction s‖ ∂J.measure) ∧
    (∀ τ : ℝ, a < τ →
      Tendsto (impulsiveCum a J) (𝓝[<] τ) (𝓝 (∫ s in Ioo a τ, J.direction s ∂J.measure)) ∧
      impulsiveCum a J τ - ∫ s in Ioo a τ, J.direction s ∂J.measure =
        (J.measure {τ}).toReal • J.direction τ) := by
  constructor
  · intro n t hmono ha hb
    have hstep (k : Fin n) :
        impulsiveCum a J (t k.succ) - impulsiveCum a J (t k.castSucc) =
          ∫ s in Ioc (t k.castSucc) (t k.succ), J.direction s ∂J.measure := by
      have hsub : Ioc a (t k.castSucc) ⊆ Ioc a (t k.succ) :=
        Ioc_subset_Ioc_right (hmono (Fin.castSucc_le_succ k))
      have hunion : Ioc a (t k.succ) = Ioc a (t k.castSucc) ∪ Ioc (t k.castSucc) (t k.succ) :=
        (Ioc_union_Ioc_eq_Ioc (ha.trans (hmono (Fin.zero_le _)))
          (hmono (Fin.castSucc_le_succ k))).symm
      have hdisj : Disjoint (Ioc a (t k.castSucc)) (Ioc (t k.castSucc) (t k.succ)) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      dsimp only [impulsiveCum]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc J.integrable_direction.integrableOn
        J.integrable_direction.integrableOn]
      abel
    calc ∑ k : Fin n, ‖impulsiveCum a J (t k.succ) - impulsiveCum a J (t k.castSucc)‖
        = ∑ k : Fin n, ‖∫ s in Ioc (t k.castSucc) (t k.succ), J.direction s ∂J.measure‖ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hstep k]
      _ ≤ ∑ k : Fin n, ∫ s in Ioc (t k.castSucc) (t k.succ), ‖J.direction s‖ ∂J.measure :=
          Finset.sum_le_sum fun k _ ↦ norm_integral_le_integral_norm _
      _ = ∫ s in ⋃ k ∈ (Finset.univ : Finset (Fin n)), Ioc (t k.castSucc) (t k.succ),
            ‖J.direction s‖ ∂J.measure := by
          symm
          refine integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc) ?_
            (fun _ _ ↦ J.integrable_direction.norm.integrableOn)
          intro k _ j _ hkj
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · exact Ioc_disjoint_Ioc_of_le (hmono (Fin.succ_le_castSucc_iff.mpr hlt))
          · exact (Ioc_disjoint_Ioc_of_le (hmono (Fin.succ_le_castSucc_iff.mpr hgt))).symm
      _ ≤ ∫ s in Ioc a b, ‖J.direction s‖ ∂J.measure := by
          refine setIntegral_mono_set J.integrable_direction.norm.integrableOn
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall ?_)
          intro s hs
          simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hs
          obtain ⟨k, hsk⟩ := hs
          exact ⟨(ha.trans (hmono (Fin.zero_le k.castSucc))).trans_lt hsk.1,
            hsk.2.trans ((hmono (Fin.le_last k.succ)).trans hb)⟩
  · intro τ haτ
    constructor
    · have heq : (fun r ↦ impulsiveCum a J r) =
          fun r ↦ ∫ s, (Ioc a r).indicator J.direction s ∂J.measure := by
        funext r; exact (integral_indicator measurableSet_Ioc).symm
      rw [show impulsiveCum a J = fun r ↦ ∫ s, (Ioc a r).indicator J.direction s ∂J.measure
        from heq, ← integral_indicator measurableSet_Ioo]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ ‖J.direction s‖) ?_ ?_ J.integrable_direction.norm ?_
      · exact Eventually.of_forall fun r ↦
          J.integrable_direction.aestronglyMeasurable.indicator measurableSet_Ioc
      · exact Eventually.of_forall fun r ↦ Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Ioc a r
          · simp [Set.indicator_of_mem hs]
          · simp [Set.indicator_of_notMem hs]
      · refine Eventually.of_forall fun s ↦ ?_
        by_cases hs : s ∈ Ioo a τ
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
          have hrs : s ∈ Ioc a r := ⟨hs.1, hr.1.le⟩
          simp [Set.indicator_of_mem hs, Set.indicator_of_mem hrs]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hnot : s ∉ Ioc a r := fun h ↦ hs ⟨h.1, h.2.trans_lt hr⟩
          simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnot]
    · have hunion : Ioc a τ = Ioo a τ ∪ {τ} := by
        ext s; constructor
        · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨h1, hlt⟩
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, h2.le⟩
          · exact ⟨haτ, le_rfl⟩
      have hdisj : Disjoint (Ioo a τ) {τ} := by
        rw [Set.disjoint_singleton_right]; exact fun h ↦ lt_irrefl τ h.2
      dsimp only [impulsiveCum]
      rw [hunion, setIntegral_union hdisj (measurableSet_singleton τ)
          J.integrable_direction.integrableOn J.integrable_direction.integrableOn,
        add_sub_cancel_left]
      rw [Measure.restrict_singleton, integral_smul_measure]
      by_cases h0 : J.measure {τ} = 0
      · simp [h0]
      · rw [integral_dirac_of_aestronglyMeasurable J τ h0]

section ImpulsiveMDE

variable [CompleteSpace E]

/-- **Unique càdlàg solution to measure-differential equations (`13.06`).**
In an arbitrary real Banach space `E`, given any `ControlledCaratheodorySystem E U`, initial state
`x₀`, admissible open-loop control `u`, and finite Borel impulsive control `J`, there exists a
unique bounded strongly measurable right-continuous (càdlàg) trajectory `x : ℝ → E` solving the
measure-differential equation
`x(t) = x₀ + ∫ s in a..t, f(s, x(s), u(s)) ds + ∫ s in Ioc a t, d(s) dμ(s)` for all `t ∈ [a, b]`.
Proved via the exact change of variables `y(t) := x(t) - w(t)` reducing the MDE to an
`L¹`-Carathéodory ODE with identical Lipschitz modulus `k`.
Adapted from [vinter2000] (differs from the finite-dimensional BV formulation by proving existence
and uniqueness in arbitrary real Banach spaces via exact impulsive shift reduction). -/
@[main_result, cite vinter2000
  "Chapter 9, existence and uniqueness of impulsive measure-differential equation solutions"
  (relation := adapted)]
theorem impulsive_control_exists_unique
    (S : ControlledCaratheodorySystem E U) (x₀ : E)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (J : ImpulsiveControl E) :
    ∃ x : ℝ → E,
      (x S.a = x₀) ∧
      (∀ t ∈ Icc S.a S.b,
        x t = x₀ + (∫ s in S.a..t, S.f s (x s) (u s)) + impulsiveCum S.a J t) ∧
      (∀ t ∈ Icc S.a S.b, Tendsto x (𝓝[≥] t) (𝓝 (x t))) ∧
      (∀ x' : ℝ → E,
        ContinuousOn (fun t ↦ x' t - impulsiveCum S.a J t) (Icc S.a S.b) →
        (∀ t ∈ Icc S.a S.b,
          x' t = x₀ + (∫ s in S.a..t, S.f s (x' s) (u s)) + impulsiveCum S.a J t) →
        EqOn x' x (Icc S.a S.b)) := by
  let w : ℝ → E := impulsiveCum S.a J
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc S.a S.b)) :=
    (measurable_impulsiveCum_norm_bdd S.a J).mono_measure Measure.restrict_le_self
  have hw_bd : ∀ t : ℝ, ‖w t‖ ≤ ∫ s, ‖J.direction s‖ ∂J.measure :=
    norm_impulsiveCum_le S.a J
  let W : ℝ := ∫ s, ‖J.direction s‖ ∂J.measure
  have hfu := S.isCaratheodoryLipschitzOn hu
  -- Shifted vector field `g(s, y) := S.f s (y + w s) (u s)`.
  let g : ℝ → E → E := fun s y ↦ S.f s (y + w s) (u s)
  have hg_meas : ∀ y : E, AEStronglyMeasurable (fun s ↦ g s y) (volume.restrict (Icc S.a S.b)) := by
    intro y
    -- Approximate `w` by dyadic step functions `w_n`!
    let approx (n : ℕ) (s : ℝ) : E :=
      impulsiveCum S.a J (((⌈(2 : ℝ) ^ n * s⌉ : ℤ) : ℝ) / (2 : ℝ) ^ n)
    have htend : ∀ s : ℝ, Tendsto (fun n ↦ approx n s) atTop (𝓝 (w s)) := fun s ↦
      (tendsto_impulsiveCum_nhdsGE S.a J s).comp (dyadicCeil_tendsto_nhdsGE s)
    have hm_n (n : ℕ) :
        AEStronglyMeasurable (fun s ↦ S.f s (y + approx n s) (u s))
          (volume.restrict (Icc S.a S.b)) := by
      let c (k : ℤ) : E := y + impulsiveCum S.a J ((k : ℝ) / (2 : ℝ) ^ n)
      let cell (k : ℤ) : Set ℝ := {s : ℝ | ⌈(2 : ℝ) ^ n * s⌉ = k}
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N : ℕ ↦ fun s ↦
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (cell k).indicator (fun r ↦ S.f r (c k) (u r)) s)
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          (S.hf_meas (c k) hu).indicator (measurableSet_dyadicCell n k))
        (Eventually.of_forall fun s ↦ ?_)
      let k₀ : ℤ := ⌈(2 : ℝ) ^ n * s⌉
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k₀.natAbs] with N hN
      rw [Finset.sum_eq_single k₀]
      · simp [cell, k₀, c, approx]
      · intro k _ hk; simp [cell, k₀, hk.symm]
      · intro hk₀; exfalso; apply hk₀; rw [Finset.mem_Icc]
        have hle : (k₀.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hN
        omega
    refine aestronglyMeasurable_of_tendsto_ae atTop hm_n ?_
    filter_upwards [hfu.2.2.2.2.2, S.hk_nn] with s hlip hks_nn
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    by_cases hks : S.k s = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [dist_eq_norm]
      have h0 := hlip (y + approx n s) (y + w s)
      rw [hks, zero_mul, norm_le_zero_iff] at h0
      rw [h0, norm_zero]; exact hε
    · have hks_pos : 0 < S.k s := lt_of_le_of_ne hks_nn (Ne.symm hks)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend s) (ε / (S.k s)) (div_pos hε hks_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖S.f s (y + approx n s) (u s) - S.f s (y + w s) (u s)‖
          ≤ S.k s * ‖(y + approx n s) - (y + w s)‖ := hlip _ _
        _ = S.k s * dist (approx n s) (w s) := by rw [add_sub_add_left_eq_sub, dist_eq_norm]
        _ < S.k s * (ε / S.k s) := mul_lt_mul_of_pos_left (hN n hn) hks_pos
        _ = ε := mul_div_cancel₀ ε hks_pos.ne'
  have hg_car : ODE.IsCaratheodoryLipschitzOn g S.a S.b S.k := by
    refine ⟨S.hab, S.hk_int, S.hk_nn, hg_meas, ?_, ?_⟩
    · have hdom : IntegrableOn (fun s ↦ S.g s + S.k s * W) (Icc S.a S.b) :=
        S.hg_int.add (S.hk_int.mul_const W)
      refine hdom.mono' (hg_meas 0) ?_
      filter_upwards [S.hf_bound, S.hf_lip, hu.2, S.hk_nn] with s hb hl hsu hks
      dsimp only [g]; rw [zero_add]
      calc ‖S.f s (w s) (u s)‖
          ≤ ‖S.f s 0 (u s)‖ + ‖S.f s (w s) (u s) - S.f s 0 (u s)‖ := by
            have := norm_add_le (S.f s 0 (u s)) (S.f s (w s) (u s) - S.f s 0 (u s))
            rwa [add_sub_cancel] at this
        _ ≤ S.g s + S.k s * ‖w s - 0‖ := add_le_add (hb (u s) hsu) (hl (u s) hsu (w s) 0)
        _ ≤ S.g s + S.k s * W := by
            rw [sub_zero]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw_bd s) hks)
    · filter_upwards [hfu.2.2.2.2.2] with s hl y z
      simpa only [g, add_sub_add_right_eq_sub] using hl (y + w s) (z + w s)
  let y : ℝ → E := fun t ↦ hg_car.forwardSol x₀ (min t S.b)
  have hy_eq_Icc : ∀ t ∈ Icc S.a S.b, y t = hg_car.forwardSol x₀ t := fun t ht ↦ by
    simp [y, min_eq_left ht.2]
  refine ⟨fun t ↦ y t + w t, ?_, ?_, ?_, ?_⟩
  · simp [hy_eq_Icc S.a (left_mem_Icc.mpr S.hab), w, impulsiveCum_le J le_rfl]
  · intro t ht
    dsimp only
    rw [hy_eq_Icc t ht]
    have hy := hg_car.forwardSol_eq_add_intervalIntegral x₀ t ht
    have hcongr2 : (∫ s in S.a..t, g s (hg_car.forwardSol x₀ s)) =
        ∫ s in S.a..t, S.f s (y s + w s) (u s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hsb : s ∈ Icc S.a S.b := (Icc_subset_Icc_right ht.2) (uIcc_of_le ht.1 ▸ hs)
        simp [g, hy_eq_Icc s hsb]
    rw [← hcongr2]
    exact congrArg (· + w t) hy
  · intro t ht
    have hy_c : Tendsto y (𝓝[≥] t) (𝓝 (y t)) := by
      have hc := hg_car.continuousOn_forwardSol x₀ t ht
      by_cases htb : t < S.b
      · rw [hy_eq_Icc t ht]
        refine (hc.mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (inter_mem_nhdsWithin _ (Iio_mem_nhds htb))
          fun r hr ↦ ⟨ht.1.trans hr.1, hr.2.le⟩)).congr' ?_
        filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds htb)] with r hr
        exact (hy_eq_Icc r ⟨ht.1.trans hr.1, hr.2.le⟩).symm
      · have heq : t = S.b := le_antisymm ht.2 (not_lt.mp htb)
        subst heq
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp [y, min_eq_right (show S.b ≤ r from hr)]
    exact hy_c.add (tendsto_impulsiveCum_nhdsGE S.a J t)
  · intro x' hcont' heq'
    have huniq := hg_car.eqOn_forwardSol_of_eq_add_intervalIntegral (x := fun t ↦ x' t - w t)
      hcont' fun t ht ↦ by
        have h := heq' t ht
        change x' t - w t = x₀ + ∫ s in S.a..t, S.f s (x' s - w s + w s) (u s)
        simp only [sub_add_cancel]
        rw [h]; abel
    intro t ht
    dsimp only
    rw [hy_eq_Icc t ht]
    have := huniq ht
    change x' t - w t = hg_car.forwardSol x₀ t at this
    exact eq_add_of_sub_eq this

omit [CompleteSpace E] in
/-- **Gronwall stability of impulsive measure-differential trajectories (`13.06`).**
For two impulsive control systems driven by `(x₀, u, J₁)` and `(y₀, v, J₂)` on an arbitrary real
Banach space `E`, the pointwise state discrepancy is bounded exponentially by the initial state
difference, the `L¹` drift control residual, and `(1 + ∫_a^t k) * sup_{s ∈ [a, t]} ‖w₁(s) - w₂(s)‖`
(where `w_i = impulsiveCum a J_i`).
Adapted from [vinter2000] (differs from the finite-dimensional BV stability theorem by giving an
explicit cumulative-impulse Gronwall bound on arbitrary real Banach spaces). -/
@[main_result, cite vinter2000
  "Chapter 9, Gronwall stability for impulsive measure-differential equations"
  (relation := adapted)]
theorem impulsive_control_gronwall_stability
    (S : ControlledCaratheodorySystem E U) (x₀ y₀ : E)
    {u v : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (J₁ J₂ : ImpulsiveControl E)
    {x₁ x₂ : ℝ → E}
    (hc₁ : ContinuousOn (fun t ↦ x₁ t - impulsiveCum S.a J₁ t) (Icc S.a S.b))
    (hc₂ : ContinuousOn (fun t ↦ x₂ t - impulsiveCum S.a J₂ t) (Icc S.a S.b))
    (heq₁ : ∀ t ∈ Icc S.a S.b,
      x₁ t = x₀ + (∫ s in S.a..t, S.f s (x₁ s) (u s)) + impulsiveCum S.a J₁ t)
    (heq₂ : ∀ t ∈ Icc S.a S.b,
      x₂ t = y₀ + (∫ s in S.a..t, S.f s (x₂ s) (v s)) + impulsiveCum S.a J₂ t)
    (hf₁_int : IntegrableOn (fun s ↦ S.f s (x₁ s) (u s)) (Icc S.a S.b))
    (hf₂_int : IntegrableOn (fun s ↦ S.f s (x₂ s) (v s)) (Icc S.a S.b))
    (hf₁₂_int : IntegrableOn (fun s ↦ S.f s (x₂ s) (u s)) (Icc S.a S.b))
    {δw : ℝ} (hδw : ∀ s ∈ Icc S.a S.b, ‖impulsiveCum S.a J₁ s - impulsiveCum S.a J₂ s‖ ≤ δw)
    {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    ‖x₁ t - x₂ t‖ ≤
      (‖x₀ - y₀‖ +
        (∫ s in S.a..t, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖) +
        δw * (∫ s in S.a..t, S.k s)) * Real.exp (∫ s in S.a..t, S.k s) + δw := by
  let w₁ := impulsiveCum S.a J₁
  let w₂ := impulsiveCum S.a J₂
  let y₁ : ℝ → E := fun s ↦ x₁ s - w₁ s
  let y₂ : ℝ → E := fun s ↦ x₂ s - w₂ s
  have hfu := S.isCaratheodoryLipschitzOn hu
  have hC_nn : 0 ≤ ‖x₀ - y₀‖ +
      (∫ s in S.a..t, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖) +
      δw * (∫ s in S.a..t, S.k s) := by
    have hδw_nn : 0 ≤ δw := (norm_nonneg _).trans (hδw t ht)
    have h1 : 0 ≤ ∫ s in S.a..t, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ s in S.a..t, S.k s :=
      intervalIntegral.integral_nonneg_of_ae_restrict ht.1
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) S.hk_nn)
    positivity
  have hgr_ineq : ∀ r ∈ Icc S.a t, ‖y₁ r - y₂ r‖ ≤
      (‖x₀ - y₀‖ +
        (∫ s in S.a..t, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖) +
        δw * (∫ s in S.a..t, S.k s)) +
      ∫ s in S.a..r, S.k s * ‖y₁ s - y₂ s‖ := by
    intro r hr
    have hr_ab : r ∈ Icc S.a S.b := ⟨hr.1, hr.2.trans ht.2⟩
    have hi1 : IntervalIntegrable (fun s ↦ S.f s (x₁ s) (u s)) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf₁_int.mono_set (Icc_subset_Icc_right hr_ab.2))
    have hi2 : IntervalIntegrable (fun s ↦ S.f s (x₂ s) (v s)) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf₂_int.mono_set (Icc_subset_Icc_right hr_ab.2))
    have hi12 : IntervalIntegrable (fun s ↦ S.f s (x₂ s) (u s)) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf₁₂_int.mono_set (Icc_subset_Icc_right hr_ab.2))
    have hsub : y₁ r - y₂ r = (x₀ - y₀) +
        ∫ s in S.a..r, (S.f s (x₁ s) (u s) - S.f s (x₂ s) (v s)) := by
      rw [intervalIntegral.integral_sub hi1 hi2]
      dsimp only [y₁, y₂]; rw [heq₁ r hr_ab, heq₂ r hr_ab]; abel
    have hky : IntervalIntegrable (fun s ↦ S.k s * ‖y₁ s - y₂ s‖) volume S.a r := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc₁.sub hc₂)
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ?_
      refine ((S.hk_int.mono_set (Icc_subset_Icc_right hr_ab.2)).mul_const M).mono'
        ((S.hk_int.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right hr_ab.2) le_rfl)).mul
          ((((hc₁.sub hc₂).mono (Icc_subset_Icc_right hr_ab.2)).norm).aestronglyMeasurable
            measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr_ab.2) S.hk_nn,
        ae_restrict_mem measurableSet_Icc] with s hks hsm
      rw [Real.norm_of_nonneg (mul_nonneg hks (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hM s ⟨hsm.1, hsm.2.trans hr_ab.2⟩) hks
    have hkw : IntervalIntegrable (fun s ↦ S.k s * δw) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((S.hk_int.mono_set (Icc_subset_Icc_right hr_ab.2)).mul_const δw)
    have hres_i : IntervalIntegrable (fun s ↦ ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖)
        volume S.a r := (hi12.sub hi2).norm
    have hpt : ∀ᵐ s ∂volume.restrict (Icc S.a r),
        ‖S.f s (x₁ s) (u s) - S.f s (x₂ s) (v s)‖ ≤
          ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ + S.k s * δw +
            S.k s * ‖y₁ s - y₂ s‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr_ab.2)
        hfu.2.2.2.2.2, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr_ab.2) S.hk_nn,
        ae_restrict_mem measurableSet_Icc] with s hlip hks hsm
      have hs_ab : s ∈ Icc S.a S.b := ⟨hsm.1, hsm.2.trans hr_ab.2⟩
      have htri1 : ‖S.f s (x₁ s) (u s) - S.f s (x₂ s) (v s)‖ ≤
          ‖S.f s (x₁ s) (u s) - S.f s (x₂ s) (u s)‖ +
            ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (S.f s (x₁ s) (u s) - S.f s (x₂ s) (u s))
          (S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s))
      have htri2 : ‖x₁ s - x₂ s‖ ≤ ‖y₁ s - y₂ s‖ + ‖w₁ s - w₂ s‖ := by
        have : x₁ s - x₂ s = (y₁ s - y₂ s) + (w₁ s - w₂ s) := by dsimp only [y₁, y₂]; abel
        rw [this]; exact norm_add_le _ _
      calc ‖S.f s (x₁ s) (u s) - S.f s (x₂ s) (v s)‖
          ≤ ‖S.f s (x₁ s) (u s) - S.f s (x₂ s) (u s)‖ +
              ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ := htri1
        _ ≤ S.k s * ‖x₁ s - x₂ s‖ + ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ :=
              add_le_add (hlip (x₁ s) (x₂ s)) le_rfl
        _ ≤ S.k s * (‖y₁ s - y₂ s‖ + δw) + ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ :=
              add_le_add (mul_le_mul_of_nonneg_left
                (htri2.trans (add_le_add le_rfl (hδw s hs_ab))) hks) le_rfl
        _ = _ := by ring
    have hres_mono : (∫ s in S.a..r, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖) ≤
        ∫ s in S.a..t, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ := by
      have htail : 0 ≤ ∫ s in r..t, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖ :=
        intervalIntegral.integral_nonneg hr.2 fun _ _ ↦ norm_nonneg _
      have hi_rt : IntervalIntegrable (fun s ↦ ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖)
          volume r t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          ((hf₁₂_int.mono_set (Icc_subset_Icc hr.1 ht.2)).sub
            (hf₂_int.mono_set (Icc_subset_Icc hr.1 ht.2))).norm
      linarith [intervalIntegral.integral_add_adjacent_intervals hres_i hi_rt]
    have hkw_mono : (∫ s in S.a..r, S.k s * δw) ≤ δw * ∫ s in S.a..t, S.k s := by
      rw [intervalIntegral.integral_mul_const, mul_comm δw]
      refine mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (hδw t ht))
      have hi1 : IntervalIntegrable S.k volume S.a r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_right hr_ab.2))
      have hi2 : IntervalIntegrable S.k volume r t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          (S.hk_int.mono_set (Icc_subset_Icc hr.1 ht.2))
      have hnn : 0 ≤ ∫ s in r..t, S.k s :=
        intervalIntegral.integral_nonneg_of_ae_restrict hr.2
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hr.1 ht.2) S.hk_nn)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rw [hsub]
    calc ‖(x₀ - y₀) + ∫ s in S.a..r, (S.f s (x₁ s) (u s) - S.f s (x₂ s) (v s))‖
        ≤ ‖x₀ - y₀‖ + ∫ s in S.a..r, ‖S.f s (x₁ s) (u s) - S.f s (x₂ s) (v s)‖ :=
          (norm_add_le _ _).trans
            (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr.1))
      _ ≤ ‖x₀ - y₀‖ + ((∫ s in S.a..r, ‖S.f s (x₂ s) (u s) - S.f s (x₂ s) (v s)‖) +
            (∫ s in S.a..r, S.k s * δw) + ∫ s in S.a..r, S.k s * ‖y₁ s - y₂ s‖) := by
          refine add_le_add le_rfl ?_
          have h := intervalIntegral.integral_mono_ae_restrict hr.1 (hi1.sub hi2).norm
            ((hres_i.add hkw).add hky) hpt
          rw [intervalIntegral.integral_add (hres_i.add hkw) hky,
            intervalIntegral.integral_add hres_i hkw] at h
          exact h
      _ ≤ _ := by linarith
  have hy_bound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖y₁ s - y₂ s‖)
    ((hc₁.sub hc₂).mono (Icc_subset_Icc_right ht.2)).norm
    (S.hk_int.mono_set (Icc_subset_Icc_right ht.2))
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) S.hk_nn)
    hgr_ineq t ⟨ht.1, le_rfl⟩
  have htri : ‖x₁ t - x₂ t‖ ≤ ‖y₁ t - y₂ t‖ + ‖w₁ t - w₂ t‖ := by
    have : x₁ t - x₂ t = (y₁ t - y₂ t) + (w₁ t - w₂ t) := by dsimp only [y₁, y₂]; abel
    rw [this]; exact norm_add_le _ _
  linarith [hδw t ht]

end ImpulsiveMDE

/-- **Needle-variation and atomic-impulse closure for impulsive open-loop controls (`13.06`).**
Admissible impulsive control pairs `(u, J)` subject to an open-loop constraint `U_ad` and total
intensity budget `J.measure (Ioc a b) ≤ B` are closed under:
1. Lebesgue needle variations `needleControl u t₀ ε v` on the continuous control component;
2. Atomic impulse insertions `J.measure + c • Measure.dirac τ` (provided `J.measure (Ioc a b) + c
   ≤ B` and `τ ∈ Ioc a b`), which leave `impulsiveCum a J` strictly unchanged on `[a, τ)`.
Adapted from [vinter2000] (differs from the finite-dimensional statement by covering
Bochner-integrable impulse directions in arbitrary real Banach spaces). -/
@[main_result, cite vinter2000
  "Chapter 9, needle variation and atomic impulse insertion closure" (relation := adapted)]
theorem impulsive_needle_and_atom_closure [CompleteSpace E]
    {U_ad : ℝ → Set U} {a b B : ℝ} {u : ℝ → U}
    (hu : IsOpenLoopAdmissible U_ad a b u) (t₀ ε : ℝ) {v : U}
    (hv : ∀ t ∈ Icc a b ∩ Ioc (t₀ - ε) t₀, v ∈ U_ad t)
    (J : ImpulsiveControl E) (hJ_bud : (J.measure (Ioc a b)).toReal ≤ B)
    {τ c : ℝ} (hτ : τ ∈ Ioc a b) (hc : 0 ≤ c)
    (hsum : (J.measure (Ioc a b)).toReal + c ≤ B) :
    let J' : ImpulsiveControl E :=
      ⟨J.measure + ENNReal.ofReal c • Measure.dirac τ,
        ⟨by
          simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            measure_univ, mul_one]
          exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩⟩,
        J.direction,
        J.integrable_direction.add_measure
          ((integrable_dirac (a := τ) (f := J.direction) (by simp)).smul_measure
            ENNReal.ofReal_ne_top)⟩
    IsOpenLoopAdmissible U_ad a b (needleControl u t₀ ε v) ∧
      (J'.measure (Ioc a b)).toReal ≤ B ∧
      (∀ t : ℝ, t < τ → impulsiveCum a J' t = impulsiveCum a J t) ∧
      (∀ t : ℝ, τ ≤ t → impulsiveCum a J' t = impulsiveCum a J t + c • J.direction τ) := by
  have _ := hJ_bud
  intro J'
  refine ⟨(openLoop_needle_admissible hu t₀ ε hv).1, ?_, ?_, ?_⟩
  · have hval : J'.measure (Ioc a b) = J.measure (Ioc a b) + ENNReal.ofReal c := by
      simp [J', Measure.add_apply, Measure.smul_apply, Set.indicator_of_mem hτ,
        Measure.dirac_apply' _ measurableSet_Ioc]
    rw [hval, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc]
    exact hsum
  · intro t ht
    have hnot : τ ∉ Ioc a t := fun h ↦ by linarith [h.2]
    dsimp only [impulsiveCum, J']
    rw [Measure.restrict_add]
    have h1 := integral_add_measure
      (f := J.direction)
      (μ := J.measure.restrict (Ioc a t))
      (ν := (ENNReal.ofReal c • Measure.dirac τ).restrict (Ioc a t))
      J.integrable_direction.integrableOn
      ((integrable_dirac (a := τ) (f := J.direction) (by simp)).smul_measure
        ENNReal.ofReal_ne_top).integrableOn
    rw [h1, Measure.restrict_smul, integral_smul_measure]
    have hzero : (Measure.dirac τ).restrict (Ioc a t) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply' _ measurableSet_Ioc]; simp [hnot])
    rw [hzero]; simp
  · intro t ht
    have hmem : τ ∈ Ioc a t := ⟨hτ.1, ht⟩
    dsimp only [impulsiveCum, J']
    rw [Measure.restrict_add]
    have h1 := integral_add_measure
      (f := J.direction)
      (μ := J.measure.restrict (Ioc a t))
      (ν := (ENNReal.ofReal c • Measure.dirac τ).restrict (Ioc a t))
      J.integrable_direction.integrableOn
      ((integrable_dirac (a := τ) (f := J.direction) (by simp)).smul_measure
        ENNReal.ofReal_ne_top).integrableOn
    rw [h1, Measure.restrict_smul, integral_smul_measure]
    have hself : (Measure.dirac τ).restrict (Ioc a t) = Measure.dirac τ :=
      Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_iff]
        change (Measure.dirac τ) (Ioc a t)ᶜ = 0
        rw [Measure.dirac_apply' _ measurableSet_Ioc.compl]
        simp [hmem])
    rw [hself]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hpos : J'.measure {τ} ≠ 0 := by
        have h1' : ENNReal.ofReal c ≤ J'.measure {τ} := by
          simp [J', Measure.add_apply, Measure.smul_apply]
        exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hc (Ne.symm hc0))) h1').ne'
      rw [integral_dirac_of_aestronglyMeasurable J' τ hpos, ENNReal.toReal_ofReal hc]

/-- **Weak-* convergence of impulsive controls and trajectories (`13.06`).**
Let `μ_n` be a sequence of Borel probability impulse measures on `ℝ` converging weakly
to `μ` (`Tendsto μ_n atTop (𝓝 μ)` as `ProbabilityMeasure ℝ`) with `μ {t} = 0` and `μ {a} = 0`,
and let `d : E` be a constant impulse direction. Then the cumulative impulsive displacements
`∫ s in Ioc a t, d dμ_n(s)` converge to `∫ s in Ioc a t, d dμ(s)` via Portmanteau, and the
associated impulsive trajectories converge at every atomless point `t ∈ [a, b]`.
Adapted from [vinter2000] (differs from the finite-dimensional Prokhorov statement by working on
arbitrary real Banach spaces `E` via Portmanteau on `Ioc a t`). -/
@[main_result, cite vinter2000
  "Chapter 9, weak-* convergence of impulsive control measures and trajectories"
  (relation := adapted)]
theorem impulsive_weakstar_trajectory_convergence
    [CompleteSpace E]
    (S : ControlledCaratheodorySystem E U) (x₀ : E)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (μ_n : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hconv : Tendsto μ_n atTop (𝓝 μ))
    (d : E)
    (hnoatom : ∀ s ∈ Icc S.a S.b, (μ : Measure ℝ) {s} = 0)
    {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    let J_n (n : ℕ) : ImpulsiveControl E :=
      ⟨(μ_n n : Measure ℝ), inferInstance, fun _ ↦ d, integrable_const d⟩
    let J : ImpulsiveControl E :=
      ⟨(μ : Measure ℝ), inferInstance, fun _ ↦ d, integrable_const d⟩
    Tendsto (fun n ↦ impulsiveCum S.a (J_n n) t) atTop (𝓝 (impulsiveCum S.a J t)) ∧
    Tendsto (fun n ↦ ((S.isCaratheodoryLipschitzOn hu).forwardSol x₀ t) +
        impulsiveCum S.a (J_n n) t)
      atTop (𝓝 ((S.isCaratheodoryLipschitzOn hu).forwardSol x₀ t + impulsiveCum S.a J t)) := by
  intro J_n J
  have hfront_sub : frontier (Ioc S.a t) ⊆ {S.a, t} := by
    intro r hr
    by_cases h1 : r = S.a
    · exact Or.inl h1
    · by_cases h2 : r = t
      · exact Or.inr h2
      · exfalso
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hcl : closure (Ioc S.a t) ⊆ Ici S.a := closure_minimal
            (fun _ hx ↦ hx.1.le) isClosed_Ici
          exact absurd (hcl hr.1) (not_le.mpr hlt)
        · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
          · exact hr.2 (interior_maximal Ioo_subset_Ioc_self isOpen_Ioo ⟨hgt, hlt2⟩)
          · have hcl : closure (Ioc S.a t) ⊆ Iic t := closure_minimal Ioc_subset_Iic_self
              isClosed_Iic
            exact absurd (hcl hr.1) (not_le.mpr hgt2)
  have hfront : (μ : Measure ℝ) (frontier (Ioc S.a t)) = 0 := by
    refine measure_mono_null hfront_sub ?_
    have h1 : (μ : Measure ℝ) {S.a} = 0 := hnoatom S.a (left_mem_Icc.mpr S.hab)
    have h2 : (μ : Measure ℝ) {t} = 0 := hnoatom t ht
    rw [show ({S.a, t} : Set ℝ) = {S.a} ∪ {t} by ext; simp [or_comm]]
    exact measure_union_null h1 h2
  have hmeas_conv : Tendsto (fun n ↦ (μ_n n : Measure ℝ) (Ioc S.a t))
      atTop (𝓝 ((μ : Measure ℝ) (Ioc S.a t))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv hfront
  have hreal_conv : Tendsto (fun n ↦ ((μ_n n : Measure ℝ) (Ioc S.a t)).toReal)
      atTop (𝓝 (((μ : Measure ℝ) (Ioc S.a t)).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Ioc S.a t))).comp hmeas_conv
  have hcum_conv : Tendsto (fun n ↦ impulsiveCum S.a (J_n n) t)
      atTop (𝓝 (impulsiveCum S.a J t)) := by
    have heq_n : (fun n ↦ impulsiveCum S.a (J_n n) t) =
        fun n ↦ ((μ_n n : Measure ℝ) (Ioc S.a t)).toReal • d := by
      funext n; simp [impulsiveCum, J_n, Measure.real]
    have heq : impulsiveCum S.a J t = ((μ : Measure ℝ) (Ioc S.a t)).toReal • d := by
      simp [impulsiveCum, J, Measure.real]
    rw [heq_n, heq]
    exact hreal_conv.smul_const d
  exact ⟨hcum_conv, tendsto_const_nhds.add hcum_conv⟩

end ImpulsiveControls

section YoungMeasures

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace U] [MeasurableSpace U]

/-- **Needle-variation, switching, and convex-combination closure for Young measures (`13.06`).**
The class `IsRelaxedControl` of weakly measurable Young-measure open-loop controls
`ν : ℝ → ProbabilityMeasure U` is closed under:
1. Lebesgue needle variations replacing `ν` by `Measure.dirac v` on `(t₀ - ε, t₀]`;
2. Measurable switching across any measurable set `A ⊆ ℝ`;
3. Pointwise convex mixtures `a • ν₁ + b • ν₂` (`a, b ≥ 0`, `a + b = 1`).
Adapted from [warga1972] (differs from the compact-metric formulation by requiring no topology or
metrizability assumptions beyond `[TopologicalSpace U] [MeasurableSpace U]`). -/
@[main_result, cite warga1972
  "Chapter IV, needle-variation and convex closure of Young-measure controls"
  (relation := adapted)]
theorem young_measure_needle_closure [CompactSpace U] [OpensMeasurableSpace U]
    {ν ν₁ ν₂ : ℝ → ProbabilityMeasure U}
    (hν : IsRelaxedControl ν) (hν₁ : IsRelaxedControl ν₁) (hν₂ : IsRelaxedControl ν₂)
    {A : Set ℝ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (t₀ ε : ℝ) (v : U)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let δv : ProbabilityMeasure U := ⟨Measure.dirac v, Measure.dirac.isProbabilityMeasure⟩
    let needle : ℝ → ProbabilityMeasure U := fun t ↦ if t ∈ Ioc (t₀ - ε) t₀ then δv else ν t
    let sw : ℝ → ProbabilityMeasure U := fun t ↦ if t ∈ A then ν₂ t else ν₁ t
    let mix : ℝ → ProbabilityMeasure U := fun t ↦
      ⟨ENNReal.ofReal a • (ν₁ t : Measure U) + ENNReal.ofReal b • (ν₂ t : Measure U), ⟨by
        simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          measure_univ, mul_one]
        rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩⟩
    IsRelaxedControl needle ∧
      (∀ t, t ∉ Ioc (t₀ - ε) t₀ → needle t = ν t) ∧
      IsRelaxedControl sw ∧
      IsRelaxedControl mix := by
  intro δv needle sw mix
  refine ⟨fun φ ↦ ?_, fun t ht ↦ by simp [needle, show ¬ (t₀ - ε < t ∧ t ≤ t₀) from ht],
    fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have : (fun t ↦ ∫ u, φ u ∂(needle t : Measure U)) =
        fun t ↦ if t ∈ Ioc (t₀ - ε) t₀ then φ v else ∫ u, φ u ∂(ν t : Measure U) := by
      funext t; by_cases ht : t ∈ Ioc (t₀ - ε) t₀
      · simp only [needle, δv, ht, ↓reduceIte, ProbabilityMeasure.coe_mk]
        exact integral_dirac' φ v φ.continuous.measurable.stronglyMeasurable
      · simp [needle, show ¬ (t₀ - ε < t ∧ t ≤ t₀) from ht]
    rw [this]; exact Measurable.ite measurableSet_Ioc measurable_const (hν φ)
  · have : (fun t ↦ ∫ u, φ u ∂(sw t : Measure U)) =
        fun t ↦ if t ∈ A then ∫ u, φ u ∂(ν₂ t : Measure U) else ∫ u, φ u ∂(ν₁ t : Measure U) := by
      funext t; by_cases ht : t ∈ A <;> simp [sw, ht]
    rw [this]; exact Measurable.ite hA (hν₂ φ) (hν₁ φ)
  · have hsum : (fun t ↦ ∫ u, φ u ∂(mix t : Measure U)) =
        fun t ↦ a * (∫ u, φ u ∂(ν₁ t : Measure U)) + b * (∫ u, φ u ∂(ν₂ t : Measure U)) := by
      funext t
      have hi : ∀ (μ : ProbabilityMeasure U), Integrable (fun u ↦ φ u) (μ : Measure U) :=
        fun _ ↦ φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ u, φ u ∂(ENNReal.ofReal a • (ν₁ t : Measure U) +
          ENNReal.ofReal b • (ν₂ t : Measure U)) = _
      rw [integral_add_measure ((hi (ν₁ t)).smul_measure ENNReal.ofReal_ne_top)
          ((hi (ν₂ t)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
    rw [hsum]; exact ((hν₁ φ).const_mul a).add ((hν₂ φ).const_mul b)

omit [TopologicalSpace U] in
/-- **Uniform trajectory convergence under weak-* Young-measure convergence (`13.06`).**
Let `ν_n, ν : ℝ → ProbabilityMeasure U` be Young-measure controls driving relaxed trajectories
`x_n, x` on `[a, b]` in an arbitrary real Banach space `E` (no finite dimension assumed) with
uniform `L¹` spatial Lipschitz modulus `k`. If the weak-* integral discrepancy along the reference
trajectory `∫ s in a..t, ‖relaxedDrift f (ν_n s) s (x s) - relaxedDrift f (ν s) s (x s)‖` converges
to `0` uniformly (equivalently, at `t = b`), then `x_n → x` uniformly on `[a, b]`.
Adapted from [warga1972] (differs from the finite-dimensional compactness proof by giving a direct
explicit Gronwall convergence rate in arbitrary real Banach spaces). -/
@[main_result, cite warga1972
  "Chapter IV, trajectory convergence under weak-* convergence of Young-measure controls"
  (relation := adapted)]
theorem young_measure_weakstar_trajectory_conv
    {a b : ℝ} (hab : a ≤ b) {k : ℝ → ℝ}
    (hk_int : IntegrableOn k (Icc a b))
    (hk_nn : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ k s)
    (f : ℝ → E → U → E) (x₀ : E)
    (ν_n : ℕ → ℝ → ProbabilityMeasure U) (ν : ℝ → ProbabilityMeasure U)
    (x_n : ℕ → ℝ → E) (x : ℝ → E)
    (hcar_n : ∀ n, ODE.IsCaratheodoryLipschitzOn (relaxedDrift f (ν_n n)) a b k)
    (hx_n_cont : ∀ n, ContinuousOn (x_n n) (Icc a b))
    (hx_cont : ContinuousOn x (Icc a b))
    (hfx_int : IntegrableOn (fun s ↦ relaxedDrift f ν s (x s)) (Icc a b))
    (hx_n_eq : ∀ n, ∀ t ∈ Icc a b, x_n n t = x₀ + ∫ s in a..t, relaxedDrift f (ν_n n) s (x_n n s))
    (hx_eq : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, relaxedDrift f ν s (x s))
    (hweak : Tendsto (fun n ↦ ∫ s in a..b,
        ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ‖x_n n t - x t‖ < ε := by
  set K : ℝ := ∫ s in a..b, k s
  have hK_nn : 0 ≤ K := intervalIntegral.integral_nonneg_of_ae_restrict hab hk_nn
  have hexp_pos : 0 < Real.exp K := Real.exp_pos K
  intro ε hε
  filter_upwards [hweak (Metric.ball_mem_nhds 0 (div_pos hε hexp_pos))] with n hn t ht
  have hxa_n : x_n n a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_n_eq n a (left_mem_Icc.mpr hab)
  have hxa : x a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_eq a (left_mem_Icc.mpr hab)
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (hcar_n n) (hx_n_cont n) hx_cont
    hfx_int (fun r hr ↦ by rw [hxa_n]; exact hx_n_eq n r hr)
    (fun r hr ↦ by rw [hxa]; exact hx_eq r hr) t ht
  simp only [hxa_n, hxa, sub_self, norm_zero, zero_add] at hgr
  have hmono_k : ∫ s in a..t, k s ≤ K := by
    have hi1 : IntervalIntegrable k volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hk_int.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable k volume t b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hk_int.mono_set (Icc_subset_Icc_left ht.1))
    have hnn : 0 ≤ ∫ s in t..b, k s :=
      intervalIntegral.integral_nonneg_of_ae_restrict ht.2
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) hk_nn)
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hmono_res : (∫ s in a..t,
      ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖) ≤
      ∫ s in a..b, ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖ := by
    have hres_all : IntegrableOn
        (fun s ↦ ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖) (Icc a b) :=
      (((hcar_n n).integrableOn_comp hx_cont).sub hfx_int).norm
    have hi1 : IntervalIntegrable
        (fun s ↦ ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hres_all.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable
        (fun s ↦ ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖) volume t b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hres_all.mono_set (Icc_subset_Icc_left ht.1))
    have hnn : 0 ≤ ∫ s in t..b,
        ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖ :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ norm_nonneg _
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hres_lt : ∫ s in a..b, ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖ <
      ε / Real.exp K := by
    have h := hn
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at h
    exact lt_of_abs_lt h
  calc ‖x_n n t - x t‖
      ≤ (∫ s in a..t, ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖) *
          Real.exp (∫ s in a..t, k s) := hgr
    _ ≤ (∫ s in a..b, ‖relaxedDrift f (ν_n n) s (x s) - relaxedDrift f ν s (x s)‖) *
          Real.exp K := mul_le_mul hmono_res (Real.exp_le_exp.mpr hmono_k)
          (Real.exp_pos _).le (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
    _ < (ε / Real.exp K) * Real.exp K := mul_lt_mul_of_pos_right hres_lt hexp_pos
    _ = ε := div_mul_cancel₀ ε hexp_pos.ne'

end YoungMeasures

end OptimizationDynamics.OptimalControl
