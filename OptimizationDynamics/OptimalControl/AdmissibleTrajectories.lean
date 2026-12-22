/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Relaxed
public import OptimizationDynamics.OptimalControl.GeneralSystem
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
import Mathlib.MeasureTheory.Function.Floor
import OptimizationDynamics.Meta.Provenance

/-! # Admissible control trajectories (`13.03`)

This module unifies ordinary measurable, `L^p`-constrained, piecewise-constant (switching), and
relaxed Young-measure admissible control trajectories over arbitrary complete real Banach state
spaces `E` (without `FiniteDimensional E`):

* **Abstract admissible trajectory classes (`AdmissibleTrajectoryClass T U`):** closed under
  sub-interval restriction and pasting (`pasteControl`).
* **Concrete control classes:**
  - `openLoopTrajectoryClass`: measurable a.e.-constrained open-loop controls
    (`IsOpenLoopAdmissible`).
  - `IsLpControlAdmissible` / `lpTrajectoryClass`: `L^p` measurable controls with pointwise a.e.
    constraints on arbitrary real normed spaces `U` (`1 ≤ p ≤ ∞`); closed under restriction,
    pasting, and convex combinations for convex `U_ad t`.
  - `IsPiecewiseConstAdmissible`: finitely switching step controls taking values in `U_ad`.
  - `IsRelaxedAdmissible` (`relaxedControl_dirac`, `relaxedControl_convex_comb`,
    `relaxedControl_paste`): Young-measure controls supported a.e. on `U_ad t` over compact metric
    Borel `U`, reusing `Relaxed.lean`'s `IsRelaxedControl`.
* **Banach-space relaxed trajectory well-posedness (`exists_unique_relaxed_state_banach`):**
  every relaxed control driving a Carathéodory–Lipschitz field `f : ℝ → E → U → E` into an
  arbitrary complete real Banach space `E` yields a unique absolutely continuous trajectory with
  Gronwall stability (`relaxed_state_norm_sub_le`).
* **Piecewise-constant trajectory approximation (`exists_piecewise_const_trajectory_approx`):**
  on arbitrary complete real Banach spaces `E`, any continuous admissible open-loop control `u` on
  `[a, b]` is approximated uniformly in state trajectory (`sup_{t ∈ [a,b]} ‖x_step t - x t‖ ≤ ε`)
  by a piecewise-constant admissible step control.
* **State-control admissible pairs (`IsAdmissibleTrajectoryPair`):**
  splicing (`admissible_pair_concat`) and pointwise uniqueness (`admissible_pair_state_eq_state`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace OptimizationDynamics.OptimalControl

/-! ### Abstract admissible trajectory classes -/

/-- An abstract family of admissible control trajectories on ordered intervals `[t₀, t₁]`, closed
under sub-interval restriction and pasting at intermediate switching times. -/
structure AdmissibleTrajectoryClass (T U : Type*) [PartialOrder T]
    [DecidableRel (· < · : T → T → Prop)] where
  /-- Membership predicate for control trajectories on `[t₀, t₁]`. -/
  mem : T → T → (T → U) → Prop
  /-- Closure under restriction to `[s₀, s₁] ⊆ [t₀, t₁]`. -/
  restrict : ∀ {t₀ s₀ s₁ t₁} {u : T → U},
    t₀ ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ t₁ → mem t₀ t₁ u → mem s₀ s₁ u
  /-- Closure under pasting at `t₁ ∈ [t₀, t₂]`. -/
  paste : ∀ {t₀ t₁ t₂} {u v : T → U},
    t₀ ≤ t₁ → t₁ ≤ t₂ → mem t₀ t₁ u → mem t₁ t₂ v → mem t₀ t₂ (pasteControl t₁ u v)

/-- The open-loop measurable admissible control class (`IsOpenLoopAdmissible`) as an instance of
`AdmissibleTrajectoryClass ℝ U`. -/
def openLoopTrajectoryClass {U : Type*} [MeasurableSpace U] (U_ad : ℝ → Set U) :
    AdmissibleTrajectoryClass ℝ U where
  mem := IsOpenLoopAdmissible U_ad
  restrict h0 _ h2 hu :=
    ⟨hu.1, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc h0 h2) hu.2⟩
  paste := fun {t₀ t₁ t₂ u v} h01 h12 hu hv ↦ by
    refine ⟨Measurable.ite measurableSet_Iio hu.1 hv.1, ?_⟩
    have hsplit : Icc t₀ t₂ = Icc t₀ t₁ ∪ Icc t₁ t₂ := (Icc_union_Icc_eq_Icc h01 h12).symm
    rw [hsplit, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · have hne : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), s ≠ t₁ := by
        rw [ae_iff]
        have : {s : ℝ | ¬ s ≠ t₁} = {t₁} := by ext s; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton t₁)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      filter_upwards [hu.2, hne, ae_restrict_mem measurableSet_Icc] with s hsu hne' hsI
      rw [pasteControl_of_lt (lt_of_le_of_ne hsI.2 hne')]; exact hsu
    · filter_upwards [hv.2, ae_restrict_mem measurableSet_Icc] with s hsv hsI
      rw [pasteControl_of_not_lt (not_lt_of_ge hsI.1)]; exact hsv

/-! ### `L^p` admissible control trajectories on arbitrary Banach spaces -/

section LpControls

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]

/-- An `L^p`-admissible control trajectory on `[a, b]`: measurable, takes values in `U_ad t` for
a.e. `t ∈ [a, b]`, and belongs to `L^p([a, b]; U)`. -/
def IsLpControlAdmissible (U_ad : ℝ → Set U) (p : ℝ≥0∞) (a b : ℝ) (u : ℝ → U) : Prop :=
  IsOpenLoopAdmissible U_ad a b u ∧ MemLp u p (volume.restrict (Icc a b))

/-- **Convexity of `L^p` admissible controls.** If `U_ad t` is convex a.e. on `[a, b]`, then any
convex combination `θ • u + (1 - θ) • v` (`θ ∈ [0, 1]`) of `L^p`-admissible controls is again
`L^p`-admissible. -/
@[folklore]
theorem isLpControlAdmissible_convex_comb [MeasurableConstSMul ℝ U] [MeasurableAdd₂ U]
    {U_ad : ℝ → Set U} {p : ℝ≥0∞} {a b : ℝ}
    (hconv : ∀ᵐ t ∂volume.restrict (Icc a b), Convex ℝ (U_ad t))
    {u v : ℝ → U} (hu : IsLpControlAdmissible U_ad p a b u)
    (hv : IsLpControlAdmissible U_ad p a b v)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsLpControlAdmissible U_ad p a b (fun t ↦ θ • u t + (1 - θ) • v t) := by
  refine ⟨⟨(hu.1.1.const_smul θ).add (hv.1.1.const_smul (1 - θ)), ?_⟩,
    (hu.2.const_smul θ).add (hv.2.const_smul (1 - θ))⟩
  filter_upwards [hconv, hu.1.2, hv.1.2] with t hc htu htv
  exact hc htu htv hθ0 (by linarith) (by ring)

/-- `L^p`-admissible controls form an `AdmissibleTrajectoryClass ℝ U` for every `p : ℝ≥0∞`. -/
def lpTrajectoryClass (U_ad : ℝ → Set U) (p : ℝ≥0∞) : AdmissibleTrajectoryClass ℝ U where
  mem := IsLpControlAdmissible U_ad p
  restrict h0 _ h2 hu :=
    ⟨(openLoopTrajectoryClass U_ad).restrict h0 ‹_› h2 hu.1,
      hu.2.mono_measure (Measure.restrict_mono (Icc_subset_Icc h0 h2) le_rfl)⟩
  paste := fun {t₀ t₁ t₂ u v} h01 h12 hu hv ↦ by
    refine ⟨(openLoopTrajectoryClass U_ad).paste h01 h12 hu.1 hv.1, ?_⟩
    have hsplit : Icc t₀ t₂ = Icc t₀ t₁ ∪ Icc t₁ t₂ := (Icc_union_Icc_eq_Icc h01 h12).symm
    rw [hsplit]
    have hleft : MemLp (pasteControl t₁ u v) p (volume.restrict (Icc t₀ t₁)) := by
      refine hu.2.ae_eq ?_
      have hne : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), s ≠ t₁ := by
        rw [ae_iff]
        have : {s : ℝ | ¬ s ≠ t₁} = {t₁} := by ext s; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton t₁)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with s hne' hsI
      exact (pasteControl_of_lt (lt_of_le_of_ne hsI.2 hne') u v).symm
    have hright : MemLp (pasteControl t₁ u v) p (volume.restrict (Icc t₁ t₂)) := by
      refine hv.2.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsI
      exact (pasteControl_of_not_lt (not_lt_of_ge hsI.1) u v).symm
    have hadd : MemLp (pasteControl t₁ u v) p
        (volume.restrict (Icc t₀ t₁) + volume.restrict (Icc t₁ t₂)) := by
      have haesm : AEStronglyMeasurable (pasteControl t₁ u v)
          (volume.restrict (Icc t₀ t₁) + volume.restrict (Icc t₁ t₂)) :=
        aestronglyMeasurable_add_measure_iff.mpr
          ⟨hleft.aestronglyMeasurable, hright.aestronglyMeasurable⟩
      rw [memLp_iff]
      by_cases hp0 : p = 0
      · rw [hp0, eLpNorm_exponent_zero haesm]; exact ENNReal.zero_lt_top
      · by_cases hptop : p = ⊤
        · subst hptop
          have h1 : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁),
              ‖pasteControl t₁ u v s‖ₑ ≤ eLpNormEssSup (pasteControl t₁ u v)
                (volume.restrict (Icc t₀ t₁)) := ae_le_eLpNormEssSup
          have h2 : ∀ᵐ s ∂volume.restrict (Icc t₁ t₂),
              ‖pasteControl t₁ u v s‖ₑ ≤ eLpNormEssSup (pasteControl t₁ u v)
                (volume.restrict (Icc t₁ t₂)) := ae_le_eLpNormEssSup
          have hbd : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁) + volume.restrict (Icc t₁ t₂)),
              ‖pasteControl t₁ u v s‖ₑ ≤ max
                (eLpNormEssSup (pasteControl t₁ u v) (volume.restrict (Icc t₀ t₁)))
                (eLpNormEssSup (pasteControl t₁ u v) (volume.restrict (Icc t₁ t₂))) := by
            rw [ae_add_measure_iff]
            exact ⟨h1.mono fun s hs ↦ hs.trans (le_max_left _ _),
              h2.mono fun s hs ↦ hs.trans (le_max_right _ _)⟩
          have hl1 : eLpNormEssSup (pasteControl t₁ u v) (volume.restrict (Icc t₀ t₁)) < ⊤ :=
            eLpNormEssSup_le_eLpNorm_top.trans_lt hleft.eLpNorm_lt_top
          have hl2 : eLpNormEssSup (pasteControl t₁ u v) (volume.restrict (Icc t₁ t₂)) < ⊤ :=
            eLpNormEssSup_le_eLpNorm_top.trans_lt hright.eLpNorm_lt_top
          rw [eLpNorm_exponent_top haesm]
          exact (eLpNormEssSup_le_of_ae_enorm_bound hbd).trans_lt (max_lt hl1 hl2)
        · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
          have hinv : 0 < 1 / p.toReal := one_div_pos.mpr hpr
          have hlt1 :
              ∫⁻ s, ‖pasteControl t₁ u v s‖ₑ ^ p.toReal ∂volume.restrict (Icc t₀ t₁) < ⊤ := by
            have := hleft.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hleft.aestronglyMeasurable]
              at this
            exact (ENNReal.rpow_lt_top_iff_of_pos hinv).mp this
          have hlt2 :
              ∫⁻ s, ‖pasteControl t₁ u v s‖ₑ ^ p.toReal ∂volume.restrict (Icc t₁ t₂) < ⊤ := by
            have := hright.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hright.aestronglyMeasurable]
              at this
            exact (ENNReal.rpow_lt_top_iff_of_pos hinv).mp this
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop haesm, lintegral_add_measure]
          exact (ENNReal.rpow_lt_top_iff_of_pos hinv).mpr (ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩)
    exact hadd.mono_measure (Measure.restrict_union_le _ _)

end LpControls

/-! ### Piecewise-constant controls and uniform Banach-space trajectory approximation -/

section PiecewiseConst

/-- Uniform step-function discretization of a control `u : ℝ → U` on `[a, b]` into `N` equal
subintervals (evaluated at the left endpoint of each subinterval). -/
noncomputable def uniformStepControl {U : Type*} (a b : ℝ) (N : ℕ) (u : ℝ → U) (t : ℝ) : U :=
  if N = 0 ∨ b ≤ a then u a
  else
    let k := min (N - 1) ⌊(t - a) / (b - a) * N⌋₊
    u (a + (k : ℝ) / (N : ℝ) * (b - a))

/-- A uniform step discretization is measurable when `U` is a measurable space. -/
@[folklore]
theorem measurable_uniformStepControl {U : Type*} [MeasurableSpace U]
    (a b : ℝ) (N : ℕ) (u : ℝ → U) :
    Measurable (uniformStepControl a b N u) := by
  unfold uniformStepControl
  split_ifs with h
  · exact measurable_const
  · have hidx : Measurable (fun t : ℝ ↦ min (N - 1) ⌊(t - a) / (b - a) * N⌋₊) :=
      measurable_const.min (Nat.measurable_floor.comp
        (((measurable_id.sub_const a).div_const (b - a)).mul_const (N : ℝ)))
    exact (measurable_of_countable (fun k : ℕ ↦ u (a + (k : ℝ) / (N : ℝ) * (b - a)))).comp hidx

/-- Every uniform step discretization takes values in `C` whenever `u` maps `[a, b]` into `C`. -/
@[folklore]
theorem uniformStepControl_mem {U : Type*} {C : Set U} {a b : ℝ} (hab : a ≤ b)
    (N : ℕ) {u : ℝ → U} (hu : ∀ t ∈ Icc a b, u t ∈ C) (t : ℝ) :
    uniformStepControl a b N u t ∈ C := by
  unfold uniformStepControl
  split_ifs with h
  · exact hu a ⟨le_rfl, hab⟩
  · push Not at h
    have hN : 0 < N := Nat.pos_of_ne_zero h.1
    have hba : 0 < b - a := sub_pos.mpr h.2
    set k := min (N - 1) ⌊(t - a) / (b - a) * N⌋₊
    refine hu _ ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) * (b - a) := by positivity
      linarith
    · have hk : (k : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (min_le_left (N - 1) _).trans (Nat.sub_le N 1)
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN').mpr hk
      nlinarith

/-- **Uniform approximation of continuous controls by piecewise-constant step controls.**
For any continuous control `u : ℝ → U` on `[a, b]` into a metric space `U` and any `δ > 0`, there
exists `N ≥ 1` such that `uniformStepControl a b N u` takes values in `u '' Icc a b` and
approximates `u` uniformly within `δ` on `[a, b]`. This differs from [warga1972], Chapter IV, by
giving an explicit left-endpoint uniform partition on arbitrary pseudometric spaces `U`. -/
@[main_result, cite warga1972 "Chapter IV, Piecewise-constant approximation" (relation := adapted)]
theorem exists_uniform_step_control_dist_lt {U : Type*} [PseudoMetricSpace U]
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → U} (hu : ContinuousOn u (Icc a b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc a b, dist (uniformStepControl a b N u t) (u t) < δ := by
  by_cases hlt : a < b
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hu
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hη_bound⟩ := huc δ hδ
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / η)
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (b - a) / η := by positivity
      exact_mod_cast this.trans hN_gt
    have hstep_lt : (b - a) / (N : ℝ) < η := by
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN_pos
      exact (div_lt_iff₀ hN').mpr (by have := (div_lt_iff₀ hη).mp hN_gt; linarith)
    refine ⟨N, hN_pos, fun t ht ↦ ?_⟩
    have hnot : ¬ (N = 0 ∨ b ≤ a) := by
      push Not; exact ⟨hN_pos.ne', hlt⟩
    simp only [uniformStepControl, hnot, ↓reduceIte]
    set k := min (N - 1) ⌊(t - a) / (b - a) * N⌋₊
    set s := a + (k : ℝ) / (N : ℝ) * (b - a)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hs_mem : s ∈ Icc a b := by
      constructor
      · have : 0 ≤ (k : ℝ) / (N : ℝ) * (b - a) := by positivity
        linarith
      · have hk : (k : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (min_le_left (N - 1) _).trans (Nat.sub_le N 1)
        have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN').mpr hk
        nlinarith
    have hdist_st : dist s t < η := by
      rw [Real.dist_eq, abs_lt]
      set r := (t - a) / (b - a) * (N : ℝ)
      have hr_nn : 0 ≤ r := by
        have : 0 ≤ t - a := sub_nonneg.mpr ht.1
        positivity
      have hr_le : r ≤ (N : ℝ) := by
        have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2])
        nlinarith
      have hfl_le : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_nn
      have hlt_succ : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
      have hk_le : (k : ℝ) ≤ r :=
        (Nat.cast_le.mpr (min_le_right (N - 1) ⌊r⌋₊)).trans hfl_le
      have hk_gt : r - 1 ≤ (k : ℝ) := by
        by_cases hfl : ⌊r⌋₊ ≤ N - 1
        · have : k = ⌊r⌋₊ := min_eq_right hfl
          rw [this]; linarith
        · have hfl' : N ≤ ⌊r⌋₊ := by omega
          have hN_le_r : (N : ℝ) ≤ r := (Nat.cast_le.mpr hfl').trans hfl_le
          have hfl_ge : N - 1 ≤ ⌊(t - a) / (b - a) * (N : ℝ)⌋₊ := by
            change N - 1 ≤ ⌊r⌋₊; omega
          have : k = N - 1 := min_eq_left hfl_ge
          rw [this, Nat.cast_sub hN_pos, Nat.cast_one]
          linarith
      have hst_eq : t - s = (r - (k : ℝ)) * ((b - a) / (N : ℝ)) := by
        dsimp only [s, r]; field_simp; ring
      have hts_nn : 0 ≤ t - s := by
        rw [hst_eq]
        exact mul_nonneg (sub_nonneg.mpr hk_le) (div_pos hba hN').le
      have hts_le : t - s ≤ (b - a) / (N : ℝ) := by
        have hdiff : r - (k : ℝ) ≤ 1 := by linarith
        rw [hst_eq]
        nlinarith [div_pos hba hN']
      constructor <;> linarith
    exact hη_bound s hs_mem t ht hdist_st
  · have heq : a = b := le_antisymm hab (le_of_not_gt hlt)
    subst heq
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    simp [uniformStepControl, hδ]

/-- **Uniform Banach-space trajectory approximation by piecewise-constant controls.**
If `f` is uniformly `L_u`-Lipschitz in the control variable over `C`, then every continuous
admissible control `u : ℝ → U` on `[a, b]` admits a piecewise-constant `C`-valued control `u_step`
whose Carathéodory trajectory on an arbitrary complete real Banach space `E` tracks `S.state x₀ hu`
uniformly within any prescribed `ε > 0`. This differs from [warga1972], Chapter IV, by working on
arbitrary infinite-dimensional Banach state spaces `E`. -/
@[main_result, cite warga1972 "Chapter IV, Piecewise-constant approximation" (relation := adapted)]
theorem exists_piecewise_const_trajectory_approx {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace U] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) {C : Set U}
    (hC : ∀ t, S.admissible t = C)
    {L_u : ℝ} (hL_nn : 0 ≤ L_u)
    (hL_lip : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ u₁ ∈ C, ∀ u₂ ∈ C, ∀ x, ‖S.f t x u₁ - S.f t x u₂‖ ≤ L_u * dist u₁ u₂)
    (x₀ : E) {u : ℝ → U} (hu_cont : ContinuousOn u (Icc S.a S.b))
    (hu_mem : ∀ t ∈ Icc S.a S.b, u t ∈ C)
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hv : IsOpenLoopAdmissible S.admissible S.a S.b (uniformStepControl S.a S.b N u)),
      0 < N ∧ ∀ t ∈ Icc S.a S.b,
        ‖S.state x₀ hv t - S.state x₀ hu t‖ < ε := by
  let M : ℝ := (L_u * (S.b - S.a) + 1) * Real.exp (∫ s in S.a..S.b, S.k s)
  have hM_pos : 0 < M := by
    have hba : 0 ≤ S.b - S.a := sub_nonneg.mpr S.hab
    positivity
  obtain ⟨N, hN_pos, hdist⟩ :=
    exists_uniform_step_control_dist_lt S.hab hu_cont (div_pos hε hM_pos)
  let v := uniformStepControl S.a S.b N u
  have hv_mem (t : ℝ) : v t ∈ C := uniformStepControl_mem S.hab N hu_mem t
  have hv : IsOpenLoopAdmissible S.admissible S.a S.b v :=
    ⟨measurable_uniformStepControl S.a S.b N u,
      Eventually.of_forall fun t ↦ by rw [hC t]; exact hv_mem t⟩
  refine ⟨N, hv, hN_pos, fun t ht ↦ ?_⟩
  have hL_lip' : ∀ᵐ s ∂volume.restrict (Icc S.a S.b),
      ∀ u₁ ∈ S.admissible s, ∀ u₂ ∈ S.admissible s, ∀ x,
        ‖S.f s x u₁ - S.f s x u₂‖ ≤ L_u * dist u₁ u₂ := by
    filter_upwards [hL_lip] with s hs u₁ hu₁ u₂ hu₂ x
    exact hs u₁ (hC s ▸ hu₁) u₂ (hC s ▸ hu₂) x
  have hdist_int : IntegrableOn (fun s ↦ L_u * dist (v s) (u s)) (Icc S.a S.b) := by
    have hm_dist : AEStronglyMeasurable (fun s ↦ dist (v s) (u s))
        (volume.restrict (Icc S.a S.b)) := by
      by_cases hlt : S.a < S.b
      · have hnot : ¬ (N = 0 ∨ S.b ≤ S.a) := by push Not; exact ⟨hN_pos.ne', hlt⟩
        let idx : ℝ → ℕ := fun s ↦ min (N - 1) ⌊(s - S.a) / (S.b - S.a) * N⌋₊
        have hidx_meas : Measurable idx :=
          measurable_const.min (Nat.measurable_floor.comp
            (((measurable_id.sub_const S.a).div_const (S.b - S.a)).mul_const (N : ℝ)))
        have hsum : (fun s ↦ dist (v s) (u s)) =
            fun s ↦ ∑ k ∈ Finset.range N,
              (idx ⁻¹' {k}).indicator
                (fun r ↦ dist (u (S.a + (k : ℝ) / (N : ℝ) * (S.b - S.a))) (u r)) s := by
          funext s
          have hk_mem : idx s ∈ Finset.range N := Finset.mem_range.mpr (by
            have : idx s ≤ N - 1 := min_le_left _ _
            omega)
          rw [Finset.sum_eq_single (idx s)]
          · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _)),
              v, uniformStepControl, hnot, ↓reduceIte, idx]
          · intro k _ hne
            exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
          · intro h; exact (h hk_mem).elim
        rw [hsum]
        refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
        have hcont_k : ContinuousOn
            (fun r ↦ dist (u (S.a + (k : ℝ) / (N : ℝ) * (S.b - S.a))) (u r)) (Icc S.a S.b) :=
          continuous_dist.comp_continuousOn (continuousOn_const.prodMk hu_cont)
        exact (hcont_k.aestronglyMeasurable measurableSet_Icc).indicator
          (hidx_meas (measurableSet_singleton k))
      · have heq : S.a = S.b := le_antisymm S.hab (le_of_not_gt hlt)
        have hvol : volume.restrict (Icc S.a S.b) = 0 := by
          rw [heq, Icc_self]; exact Measure.restrict_eq_zero.mpr Real.volume_singleton
        rw [hvol]; exact aestronglyMeasurable_zero_measure _
    have hm : AEStronglyMeasurable (fun s ↦ L_u * dist (v s) (u s))
        (volume.restrict (Icc S.a S.b)) := hm_dist.const_mul L_u
    exact Integrable.of_bound hm (L_u * (ε / M)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg hL_nn dist_nonneg)]
      exact mul_le_mul_of_nonneg_left (hdist s hs).le hL_nn)
  have hbound := S.controlToState_lipschitz_in_control hL_lip' x₀ x₀ hv hu hdist_int ht
  rw [sub_self, norm_zero, zero_add] at hbound
  have hint_le : (∫ s in S.a..t, L_u * dist (v s) (u s)) ≤ L_u * (ε / M) * (S.b - S.a) := by
    calc ∫ s in S.a..t, L_u * dist (v s) (u s)
        ≤ ∫ _ in S.a..t, L_u * (ε / M) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (hdist_int.mono_set (Icc_subset_Icc_right ht.2)))
            intervalIntegrable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact mul_le_mul_of_nonneg_left (hdist s ⟨hs.1, hs.2.trans ht.2⟩).le hL_nn
      _ = (t - S.a) * (L_u * (ε / M)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (S.b - S.a) * (L_u * (ε / M)) :=
          mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
      _ = L_u * (ε / M) * (S.b - S.a) := by ring
  have hk_int_le : (∫ s in S.a..t, S.k s) ≤ ∫ s in S.a..S.b, S.k s := by
    refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr S.hk_int)
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self S.hk_nn
  have hexp_le : Real.exp (∫ s in S.a..t, S.k s) ≤ Real.exp (∫ s in S.a..S.b, S.k s) :=
    Real.exp_le_exp.mpr hk_int_le
  have hprod_lt : L_u * (ε / M) * (S.b - S.a) * Real.exp (∫ s in S.a..S.b, S.k s) < ε := by
    have h1 : L_u * (S.b - S.a) < L_u * (S.b - S.a) + 1 := by linarith
    have hepos : 0 < Real.exp (∫ s in S.a..S.b, S.k s) := Real.exp_pos _
    have h2 : L_u * (S.b - S.a) * Real.exp (∫ s in S.a..S.b, S.k s) < M := by
      dsimp only [M]; exact mul_lt_mul_of_pos_right h1 hepos
    calc L_u * (ε / M) * (S.b - S.a) * Real.exp (∫ s in S.a..S.b, S.k s)
        = (ε / M) * (L_u * (S.b - S.a) * Real.exp (∫ s in S.a..S.b, S.k s)) := by ring
      _ < (ε / M) * M := mul_lt_mul_of_pos_left h2 (div_pos hε hM_pos)
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  calc ‖S.state x₀ hv t - S.state x₀ hu t‖
      ≤ (∫ s in S.a..t, L_u * dist (v s) (u s)) * Real.exp (∫ s in S.a..t, S.k s) := hbound
    _ ≤ (L_u * (ε / M) * (S.b - S.a)) * Real.exp (∫ s in S.a..S.b, S.k s) :=
        mul_le_mul hint_le hexp_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg hL_nn (div_pos hε hM_pos).le) (sub_nonneg.mpr S.hab))
    _ < ε := hprod_lt

end PiecewiseConst

/-! ### Relaxed Young-measure admissible trajectories and Banach-space state flows -/

section RelaxedControls

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- A relaxed (Young-measure) control `ν : ℝ → ProbabilityMeasure U` is admissible for constraint
sets `U_ad : ℝ → Set U` on `[a, b]` if it is weakly measurable (`IsRelaxedControl ν`) and assigns
full measure to `U_ad t` for a.e. `t ∈ [a, b]`. -/
def IsRelaxedAdmissible (U_ad : ℝ → Set U) (a b : ℝ) (ν : ℝ → ProbabilityMeasure U) : Prop :=
  IsRelaxedControl ν ∧ ∀ᵐ t ∂volume.restrict (Icc a b), (ν t : Measure U) (U_ad t)ᶜ = 0

/-- **Embedding of ordinary measurable controls into relaxed Young-measure controls.**
Preserves admissibility (when `U_ad t` is measurable a.e.) and recovers the exact pointwise drift
and running cost. This differs from [warga1972], Chapter IV, by stating the embedding directly for
Mathlib `ProbabilityMeasure U` controls. -/
@[main_result, cite warga1972 "Chapter IV, Relaxed controls" (relation := adapted)]
theorem ordinary_embeds_in_relaxed {U_ad : ℝ → Set U} {a b : ℝ}
    (hmeas : ∀ᵐ t ∂volume.restrict (Icc a b), MeasurableSet (U_ad t))
    {u : ℝ → U} (hu : IsOpenLoopAdmissible U_ad a b u) :
    let ν : ℝ → ProbabilityMeasure U := fun t ↦ ⟨Measure.dirac (u t), inferInstance⟩
    IsRelaxedAdmissible U_ad a b ν ∧
      (∀ (f : ℝ → E → U → E) t x, relaxedDrift f ν t x = f t x (u t)) ∧
      (∀ (L : ℝ → E → U → ℝ) t x, relaxedCost L ν t x = L t x (u t)) := by
  refine ⟨⟨?_, ?_⟩, fun f t x ↦ ?_, fun L t x ↦ ?_⟩
  · intro φ
    change Measurable fun t ↦ ∫ z, φ z ∂Measure.dirac (u t)
    simp_rw [integral_dirac (fun z ↦ φ z)]
    exact φ.continuous.measurable.comp hu.1
  · filter_upwards [hu.2, hmeas] with t htu hm
    change Measure.dirac (u t) (U_ad t)ᶜ = 0
    rw [Measure.dirac_apply' _ hm.compl, Set.indicator_of_notMem (by simp [htu])]
  · change ∫ z, f t x z ∂Measure.dirac (u t) = f t x (u t)
    exact integral_dirac (f t x) (u t)
  · change ∫ z, L t x z ∂Measure.dirac (u t) = L t x (u t)
    exact integral_dirac (L t x) (u t)

/-- Convex combination of two probability measures on `U`. -/
noncomputable def convexCombProb {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (μ₁ μ₂ : ProbabilityMeasure U) : ProbabilityMeasure U :=
  ⟨ENNReal.ofReal θ • (μ₁ : Measure U) + ENNReal.ofReal (1 - θ) • (μ₂ : Measure U), by
    refine ⟨?_⟩
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hθ0 (by linarith), show θ + (1 - θ) = 1 by ring, ENNReal.ofReal_one]⟩

/-- **Convexity of relaxed admissible controls (even for nonconvex `U_ad`).**
For any `θ ∈ [0, 1]` and any two relaxed-admissible controls `ν₁, ν₂`, their pointwise mixture
`θ ν₁ + (1 - θ) ν₂` is relaxed-admissible with NO convexity assumption on `U_ad t`.
This differs from [warga1972], Chapter IV, by working directly with Mathlib
`ProbabilityMeasure U`. -/
@[main_result, cite warga1972 "Chapter IV, Convexity of relaxed controls" (relation := adapted)]
theorem is_relaxed_admissible_convex_comb {U_ad : ℝ → Set U} {a b : ℝ}
    {ν₁ ν₂ : ℝ → ProbabilityMeasure U}
    (h₁ : IsRelaxedAdmissible U_ad a b ν₁) (h₂ : IsRelaxedAdmissible U_ad a b ν₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsRelaxedAdmissible U_ad a b (fun t ↦ convexCombProb hθ0 hθ1 (ν₁ t) (ν₂ t)) := by
  refine ⟨fun φ ↦ ?_, ?_⟩
  · have hfun : (fun t ↦ ∫ u, φ u ∂(convexCombProb hθ0 hθ1 (ν₁ t) (ν₂ t) : Measure U)) =
        fun t ↦ θ * ∫ u, φ u ∂(ν₁ t : Measure U) + (1 - θ) * ∫ u, φ u ∂(ν₂ t : Measure U) := by
      funext t
      have hi1 : Integrable (fun u ↦ φ u) (ν₁ t : Measure U) :=
        φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u ↦ φ u) (ν₂ t : Measure U) :=
        φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ u, φ u ∂(ENNReal.ofReal θ • (ν₁ t : Measure U) +
          ENNReal.ofReal (1 - θ) • (ν₂ t : Measure U)) = _
      rw [integral_add_measure (hi1.smul_measure ENNReal.ofReal_lt_top.ne)
            (hi2.smul_measure ENNReal.ofReal_lt_top.ne),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hθ0, ENNReal.toReal_ofReal (by linarith)]
      simp [smul_eq_mul]
    rw [hfun]
    exact ((h₁.1 φ).const_mul θ).add ((h₂.1 φ).const_mul (1 - θ))
  · filter_upwards [h₁.2, h₂.2] with t ht₁ ht₂
    change (ENNReal.ofReal θ • (ν₁ t : Measure U) +
        ENNReal.ofReal (1 - θ) • (ν₂ t : Measure U)) (U_ad t)ᶜ = 0
    simp [Measure.add_apply, Measure.smul_apply, ht₁, ht₂]

omit [CompleteSpace E] in
/-- **Banach-space Bochner norm bound for relaxed drift.** -/
@[folklore]
theorem norm_relaxedDrift_le {f : ℝ → E → U → E} {t : ℝ} {x : E} {M : ℝ}
    (ν : ℝ → ProbabilityMeasure U)
    (hcont : Continuous (fun u ↦ f t x u))
    (hbound : ∀ u, ‖f t x u‖ ≤ M) :
    ‖relaxedDrift f ν t x‖ ≤ M := by
  have hi : Integrable (fun u ↦ f t x u) (ν t : Measure U) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only [relaxedDrift]
  calc ‖∫ u, f t x u ∂(ν t : Measure U)‖
      ≤ ∫ u, ‖f t x u‖ ∂(ν t : Measure U) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, M ∂(ν t : Measure U) := integral_mono hi.norm (integrable_const M) hbound
    _ = M := by simp [measureReal_def, measure_univ]

omit [CompleteSpace E] in
/-- **Banach-space Bochner Lipschitz bound for relaxed drift.** -/
@[folklore]
theorem norm_relaxedDrift_sub_le {f : ℝ → E → U → E} {t : ℝ} {x y : E} {k : ℝ}
    (ν : ℝ → ProbabilityMeasure U)
    (hcont_x : Continuous (fun u ↦ f t x u)) (hcont_y : Continuous (fun u ↦ f t y u))
    (hlip : ∀ u, ‖f t x u - f t y u‖ ≤ k * ‖x - y‖) :
    ‖relaxedDrift f ν t x - relaxedDrift f ν t y‖ ≤ k * ‖x - y‖ := by
  have hix : Integrable (fun u ↦ f t x u) (ν t : Measure U) :=
    hcont_x.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiy : Integrable (fun u ↦ f t y u) (ν t : Measure U) :=
    hcont_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only [relaxedDrift]
  rw [← integral_sub hix hiy]
  calc ‖∫ u, (f t x u - f t y u) ∂(ν t : Measure U)‖
      ≤ ∫ u, ‖f t x u - f t y u‖ ∂(ν t : Measure U) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, k * ‖x - y‖ ∂(ν t : Measure U) :=
        integral_mono (hix.sub hiy).norm (integrable_const _) hlip
    _ = k * ‖x - y‖ := by simp [measureReal_def, measure_univ]

/-- **Infinite-dimensional Banach-space relaxed trajectory well-posedness.**
Without any `FiniteDimensional E` assumption, if `ν` is a relaxed control whose induced relaxed
drift `t ↦ ∫ u, f t x u ∂(ν t)` is `AEStronglyMeasurable` for each `x`, and `f` satisfies
Carathéodory–Lipschitz bounds on `[a, b]`, there exists a **unique** continuous absolutely
continuous state trajectory `x` solving `x(t) = x₀ + ∫_a^t ∫_U f(s, x(s), u) dν_s(u) ds`.
This differs from [warga1972], Chapter IV, by establishing well-posedness directly on an arbitrary
complete real Banach space `E`. -/
@[main_result, cite warga1972 "Chapter IV, Relaxed trajectories" (relation := adapted)]
theorem exists_unique_relaxed_state_banach
    {f : ℝ → E → U → E} {a b : ℝ} (hab : a ≤ b) {k g : ℝ → ℝ}
    (hk_int : IntegrableOn k (Icc a b))
    (hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hg_int : IntegrableOn g (Icc a b))
    (ν : ℝ → ProbabilityMeasure U)
    (hf_ucont : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, Continuous (fun u ↦ f t x u))
    (hf_bound : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u, ‖f t 0 u‖ ≤ g t)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u x y, ‖f t x u - f t y u‖ ≤ k t * ‖x - y‖)
    (hf_meas : ∀ x, AEStronglyMeasurable (fun t ↦ relaxedDrift f ν t x)
      (volume.restrict (Icc a b)))
    (x₀ : E) :
    ∃! x : C(Icc a b, E), ∀ t : Icc a b,
      x t = x₀ + ∫ s in a..(t : ℝ), relaxedDrift f ν s (IccExtend hab x s) := by
  have hcar : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ relaxedDrift f ν t x) a b k := by
    refine ⟨hab, hk_int, hk_nn, hf_meas, ?_, ?_⟩
    · refine hg_int.mono' (hf_meas 0) ?_
      filter_upwards [hf_bound, hf_ucont] with t hb hc
      exact norm_relaxedDrift_le ν (hc 0) hb
    · filter_upwards [hf_lip, hf_ucont] with t hl hc x y
      exact norm_relaxedDrift_sub_le ν (hc x) (hc y) (fun u ↦ hl u x y)
  exact hcar.existsUnique_forward_solution x₀

end RelaxedControls

/-! ### Admissible state-control trajectory pairs -/

section TrajectoryPairs

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace U]

/-- A state-control admissible trajectory pair `(x, u)` on `[a, b]` with initial state `x₀`,
state constraint `X_ad : ℝ → Set E`, and control constraint `U_ad : ℝ → Set U`. -/
def IsAdmissibleTrajectoryPair (f : ℝ → E → U → E)
    (X_ad : ℝ → Set E) (U_ad : ℝ → Set U) (a b : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsOpenLoopAdmissible U_ad a b u ∧
    x a = x₀ ∧
    AbsolutelyContinuousOnInterval x a b ∧
    (∀ t ∈ Icc a b, x t ∈ X_ad t) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t)

/-- **Uniqueness of the state trajectory in an admissible state-control pair.**
For a `ControlledCaratheodorySystem E U` on any complete real Banach space `E`, the state `x` in
any `IsAdmissibleTrajectoryPair` agrees pointwise on `[S.a, S.b]` with `S.state x₀ hu`. -/
@[main_result, folklore]
theorem admissible_pair_state_eq_state (S : ControlledCaratheodorySystem E U)
    {X_ad : ℝ → Set E} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (hp : IsAdmissibleTrajectoryPair S.f X_ad S.admissible S.a S.b x₀ x u) :
    EqOn x (S.state x₀ hp.1) (Icc S.a S.b) :=
  S.eqOn_state_of_ae_hasDerivAt x₀ hp.1 hp.2.2.1 hp.2.2.2.2 hp.2.1

private lemma ac_glue {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : AbsolutelyContinuousOnInterval f a c)
    (h2 : AbsolutelyContinuousOnInterval f c b) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at h1 h2 ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, H₂⟩ := h2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hE_len ↦ ?_⟩
  rcases hE with ⟨hE_mem, hE_disj⟩
  let L : ℕ → ℝ × ℝ := fun i ↦ (min (E.2 i).1 c, min (E.2 i).2 c)
  let R : ℕ → ℝ × ℝ := fun i ↦ (max (E.2 i).1 c, max (E.2 i).2 c)
  have hL_sub : ∀ i, uIoc (L i).1 (L i).2 ⊆ uIoc (E.2 i).1 (E.2 i).2 := by
    intro i x hx; dsimp only [L] at hx
    rcases le_total (E.2 i).1 (E.2 i).2 with h | h
    · have hm : min (E.2 i).1 c ≤ min (E.2 i).2 c := min_le_min_right c h
      rw [uIoc_of_le hm] at hx; rw [uIoc_of_le h]
      exact ⟨(lt_of_le_of_lt (by
        rcases le_total (E.2 i).1 c with h1 | h1
        · rw [min_eq_left h1]
        · rw [min_eq_right h1, min_eq_right (h1.trans h)] at hx
          exfalso; linarith [hx.1, hx.2]) hx.1), hx.2.trans (min_le_left _ _)⟩
    · have hm : min (E.2 i).2 c ≤ min (E.2 i).1 c := min_le_min_right c h
      rw [uIoc_comm, uIoc_of_le hm] at hx; rw [uIoc_comm, uIoc_of_le h]
      exact ⟨(lt_of_le_of_lt (by
        rcases le_total (E.2 i).2 c with h2 | h2
        · rw [min_eq_left h2]
        · rw [min_eq_right h2, min_eq_right (h2.trans h)] at hx
          exfalso; linarith [hx.1, hx.2]) hx.1), hx.2.trans (min_le_left _ _)⟩
  have hR_sub : ∀ i, uIoc (R i).1 (R i).2 ⊆ uIoc (E.2 i).1 (E.2 i).2 := by
    intro i x hx; dsimp only [R] at hx
    rcases le_total (E.2 i).1 (E.2 i).2 with h | h
    · have hm : max (E.2 i).1 c ≤ max (E.2 i).2 c := max_le_max_right c h
      rw [uIoc_of_le hm] at hx; rw [uIoc_of_le h]
      exact ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans (by
        rcases le_total (E.2 i).2 c with h2 | h2
        · rw [max_eq_right h2, max_eq_right (h.trans h2)] at hx
          exfalso; linarith [hx.1, hx.2]
        · rw [max_eq_left h2])⟩
    · have hm : max (E.2 i).2 c ≤ max (E.2 i).1 c := max_le_max_right c h
      rw [uIoc_comm, uIoc_of_le hm] at hx; rw [uIoc_comm, uIoc_of_le h]
      exact ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans (by
        rcases le_total (E.2 i).1 c with h1 | h1
        · rw [max_eq_right h1, max_eq_right (h.trans h1)] at hx
          exfalso; linarith [hx.1, hx.2]
        · rw [max_eq_left h1])⟩
  have hL_dist : ∀ i, dist (L i).1 (L i).2 ≤ dist (E.2 i).1 (E.2 i).2 := fun i ↦ by
    dsimp only [L]; rw [Real.dist_eq, Real.dist_eq]
    rcases le_total (E.2 i).1 c with h1 | h1 <;> rcases le_total (E.2 i).2 c with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
  have hR_dist : ∀ i, dist (R i).1 (R i).2 ≤ dist (E.2 i).1 (E.2 i).2 := fun i ↦ by
    dsimp only [R]; rw [Real.dist_eq, Real.dist_eq]
    rcases le_total c (E.2 i).1 with h1 | h1 <;> rcases le_total c (E.2 i).2 with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2]
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
  have h_tri : ∀ i, dist (f (E.2 i).1) (f (E.2 i).2) ≤
      dist (f (L i).1) (f (L i).2) + dist (f (R i).1) (f (R i).2) := fun i ↦ by
    dsimp only [L, R]
    rcases le_total (E.2 i).1 c with h1 | h1 <;> rcases le_total (E.2 i).2 c with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2, dist_self, add_zero]
    · rw [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2]
      exact dist_triangle _ _ _
    · rw [min_eq_right h1, min_eq_left h2, max_eq_left h1, max_eq_right h2]
      rw [add_comm]; exact dist_triangle _ _ _
    · rw [min_eq_right h1, min_eq_right h2, max_eq_left h1, max_eq_left h2, dist_self, zero_add]
  have h_sum1 : ∑ i ∈ Finset.range E.1, dist (f (L i).1) (f (L i).2) < ε / 2 :=
    H₁ (E.1, L) ⟨by
      intro i hi
      have hm := hE_mem i hi
      rw [uIcc_of_le (hac.trans hcb)] at hm
      rw [uIcc_of_le hac]
      exact ⟨⟨le_min hm.1.1 hac, min_le_right _ _⟩, ⟨le_min hm.2.1 hac, min_le_right _ _⟩⟩,
      fun i hi j hj hij ↦ (hE_disj hi hj hij).mono (hL_sub i) (hL_sub j)⟩
      ((Finset.sum_le_sum fun i _ ↦ hL_dist i).trans_lt (hE_len.trans_le (min_le_left _ _)))
  have h_sum2 : ∑ i ∈ Finset.range E.1, dist (f (R i).1) (f (R i).2) < ε / 2 :=
    H₂ (E.1, R) ⟨by
      intro i hi
      have hm := hE_mem i hi
      rw [uIcc_of_le (hac.trans hcb)] at hm
      rw [uIcc_of_le hcb]
      exact ⟨⟨le_max_right _ _, max_le hm.1.2 hcb⟩, ⟨le_max_right _ _, max_le hm.2.2 hcb⟩⟩,
      fun i hi j hj hij ↦ (hE_disj hi hj hij).mono (hR_sub i) (hR_sub j)⟩
      ((Finset.sum_le_sum fun i _ ↦ hR_dist i).trans_lt (hE_len.trans_le (min_le_right _ _)))
  calc ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1, (dist (f (L i).1) (f (L i).2) + dist (f (R i).1) (f (R i).2)) :=
        Finset.sum_le_sum fun i _ ↦ h_tri i
    _ = ∑ i ∈ Finset.range E.1, dist (f (L i).1) (f (L i).2) +
        ∑ i ∈ Finset.range E.1, dist (f (R i).1) (f (R i).2) := Finset.sum_add_distrib
    _ < ε / 2 + ε / 2 := add_lt_add h_sum1 h_sum2
    _ = ε := add_halves ε

omit [CompleteSpace E] in
/-- **Splicing (concatenation) of admissible state-control trajectory pairs.**
Given an admissible pair `(x₁, u₁)` on `[a, τ]` and an admissible pair `(x₂, u₂)` on `[τ, b]`
satisfying the matching condition `x₂ τ = x₁ τ`, the pasted pair `(pasteControl τ x₁ x₂,
pasteControl τ u₁ u₂)` is admissible on `[a, b]`. -/
@[main_result, folklore]
theorem admissible_pair_concat {f : ℝ → E → U → E}
    {X_ad : ℝ → Set E} {U_ad : ℝ → Set U} {a τ b : ℝ} (haτ : a ≤ τ) (hτb : τ ≤ b)
    {x₀ : E} {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U}
    (hp₁ : IsAdmissibleTrajectoryPair f X_ad U_ad a τ x₀ x₁ u₁)
    (hp₂ : IsAdmissibleTrajectoryPair f X_ad U_ad τ b (x₁ τ) x₂ u₂) :
    IsAdmissibleTrajectoryPair f X_ad U_ad a b x₀
      (pasteControl τ x₁ x₂) (pasteControl τ u₁ u₂) := by
  refine ⟨(openLoopTrajectoryClass U_ad).paste haτ hτb hp₁.1 hp₂.1, ?_, ?_, ?_, ?_⟩
  · by_cases hlt : a < τ
    · rw [pasteControl_of_lt hlt, hp₁.2.1]
    · have haeq : a = τ := le_antisymm haτ (le_of_not_gt hlt)
      subst haeq
      rw [pasteControl_of_not_lt (lt_irrefl a), hp₂.2.1, hp₁.2.1]
  · have hleft_eq : EqOn (pasteControl τ x₁ x₂) x₁ (Icc a τ) := fun t ht ↦ by
      by_cases hlt : t < τ
      · exact pasteControl_of_lt hlt x₁ x₂
      · have heq : t = τ := le_antisymm ht.2 (le_of_not_gt hlt)
        subst heq
        rw [pasteControl_of_not_lt (lt_irrefl t), hp₂.2.1]
    have hright_eq : EqOn (pasteControl τ x₁ x₂) x₂ (Icc τ b) := fun t ht ↦
      pasteControl_of_not_lt (not_lt_of_ge ht.1) x₁ x₂
    have hac1 : AbsolutelyContinuousOnInterval (pasteControl τ x₁ x₂) a τ :=
      hp₁.2.2.1.congr (by rw [uIcc_of_le haτ]; exact hleft_eq.symm)
    have hac2 : AbsolutelyContinuousOnInterval (pasteControl τ x₁ x₂) τ b :=
      hp₂.2.2.1.congr (by rw [uIcc_of_le hτb]; exact hright_eq.symm)
    exact ac_glue haτ hτb hac1 hac2
  · intro t ht
    by_cases hlt : t < τ
    · rw [pasteControl_of_lt hlt]; exact hp₁.2.2.2.1 t ⟨ht.1, hlt.le⟩
    · rw [pasteControl_of_not_lt hlt]; exact hp₂.2.2.2.1 t ⟨le_of_not_gt hlt, ht.2⟩
  · have hsplit : Icc a b = Icc a τ ∪ Icc τ b := (Icc_union_Icc_eq_Icc haτ hτb).symm
    rw [hsplit, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · have hne : ∀ᵐ s ∂volume.restrict (Icc a τ), s ≠ τ := by
        rw [ae_iff]
        have : {s : ℝ | ¬ s ≠ τ} = {τ} := by ext s; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton τ)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      filter_upwards [hp₁.2.2.2.2, hne, ae_restrict_mem measurableSet_Icc] with s hs hne' hsI
      have hlt : s < τ := lt_of_le_of_ne hsI.2 hne'
      have hnhd : pasteControl τ x₁ x₂ =ᶠ[𝓝 s] x₁ :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun r hr ↦ pasteControl_of_lt hr x₁ x₂
      rw [pasteControl_of_lt hlt, pasteControl_of_lt hlt]
      exact hs.congr_of_eventuallyEq hnhd
    · have hne : ∀ᵐ s ∂volume.restrict (Icc τ b), s ≠ τ := by
        rw [ae_iff]
        have : {s : ℝ | ¬ s ≠ τ} = {τ} := by ext s; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton τ)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      filter_upwards [hp₂.2.2.2.2, hne, ae_restrict_mem measurableSet_Icc] with s hs hne' hsI
      have hgt : τ < s := lt_of_le_of_ne hsI.1 hne'.symm
      have hnhd : pasteControl τ x₁ x₂ =ᶠ[𝓝 s] x₂ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun r hr ↦
          pasteControl_of_not_lt (not_lt_of_ge hr.le) x₁ x₂
      rw [pasteControl_of_not_lt (not_lt_of_ge hsI.1), pasteControl_of_not_lt (not_lt_of_ge hsI.1)]
      exact hs.congr_of_eventuallyEq hnhd

end TrajectoryPairs

end OptimizationDynamics.OptimalControl
