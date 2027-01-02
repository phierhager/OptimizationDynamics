/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Foundations.MeasureTheory.Integral.BirkhoffErgodicTheorem

/-!
# Fekete's Lemma, Kingman's Subadditive Ergodic Theorem, and Furstenberg–Kesten Theorem

Three pillars of subadditive ergodic theory built directly on `BirkhoffErgodicTheorem`:

1. **Fekete's Subadditive Lemma**:
   - `fekete_subadditive_ereal`: for any `a : ℕ → ℝ` with `a (m + n) ≤ a m + a n` (`m, n ≥ 1`),
     `(a n / n : EReal) → ⨅ n ≥ 1, (a n / n : EReal)`.
   - `fekete_subadditive_tendsto`: real-valued limit `sInf {a n / n | n ≥ 1}` when bounded below
     (`∃ C, ∀ n ≥ 1, -C * n ≤ a n`).

2. **Kingman's Subadditive Ergodic Theorem (1968, Steele's 1989 proof)**:
   - `kingman_nonpos_subadditive_ergodic`: for ANY `[MeasurableSpace α]`, `[IsFiniteMeasure μ]`,
     `MeasurePreserving f μ μ`, and nonpositive integrable a.e.-subadditive cocycle `h : ℕ → α → ℝ`,
     produces a measurable `f`-invariant `EReal`-valued limit `hStar ≤ 0` with a.e. convergence
     `(h n x / n : EReal) → hStar x`, plus `L¹` convergence, integrability of `hStar.toReal`,
     and `(∫ h n) / n → ∫ hStar.toReal` when `inf_{n ≥ 1} (∫ h n) / n > -∞`.
   - `kingman_subadditive_ergodic`: general integrable a.e.-subadditive cocycle `g : ℕ → α → ℝ`
     via reduction `h n x := g n x - birkhoffSum f (g 1) n x ≤ 0` and
     `birkhoff_ergodic_pointwise_and_l1`.
   - `kingman_ergodic_ae_const`: for `[IsProbabilityMeasure μ]` and `Ergodic f μ` with finite
     lower bound `L > -∞`, `g n x / n → sInf {(∫ g n) / n | n ≥ 1}` a.e. and in `L¹(μ)`.

3. **Furstenberg–Kesten Theorem (1960)**:
   - `cocycleProd`: ordered product `A (f^[n-1] x) * ... * A (f x) * A x` in ANY unital normed
     ring `[NormedRing R] [NormOneClass R]`.
   - `furstenberg_kesten_lyapunov`: for ANY `A : α → R` with measurable norm and
     `Integrable (fun x ↦ Real.posLog ‖A x‖) μ` (allowing singular/zero elements via `e^{-Kn}`
     truncation), proves a.e. convergence of `erealLog ‖cocycleProd A f n x‖ / n` to an
     `f`-invariant top Lyapunov exponent `lyap x : EReal`.
   - `furstenberg_kesten_ergodic_const`: constant top Lyapunov exponent for `Ergodic f μ` when
     `Integrable (fun x ↦ Real.log ‖cocycleProd A f n x‖) μ` for all `n ≥ 1` and bounded below.

## References
* Existing key in `docs/references.bib`: `kallenberg2021` (3rd ed., Chapter 25: Stationary
  Processes and Ergodic Theory).
-/

@[expose] public section

set_option linter.style.longFile 2200

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.Foundations.MeasureTheory.KingmanSubadditiveErgodic

open OptimizationDynamics.Foundations.MeasureTheory.BirkhoffErgodicTheorem

/-! ### Private Measure-Theory & `EReal` Helpers -/

private lemma integrable_comp_mp' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    {g : α → ℝ} (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure (hf.map_eq.symm ▸ hg.aestronglyMeasurable)
    hf.measurable.aemeasurable).mp (hf.map_eq.symm ▸ hg)

private lemma integral_comp_mp' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    {φ : α → ℝ} (hf : MeasurePreserving f μ μ) (hφ : AEStronglyMeasurable φ μ) :
    ∫ x, φ (f x) ∂μ = ∫ x, φ x ∂μ := by
  have h := MeasureTheory.integral_map (μ := μ) (φ := f) (f := φ)
    hf.measurable.aemeasurable (hf.map_eq.symm ▸ hφ)
  rw [hf.map_eq] at h
  exact h.symm

private lemma measurePreserving_restrict_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} (hf : MeasurePreserving f μ μ) {A : Set α}
    (hA_m : MeasurableSet A) (hA_inv : f ⁻¹' A = A) :
    MeasurePreserving f (μ.restrict A) (μ.restrict A) :=
  ⟨hf.measurable, by
    ext s hs
    rw [Measure.map_apply hf.measurable hs,
        Measure.restrict_apply (hf.measurable hs),
        Measure.restrict_apply hs,
        show f ⁻¹' s ∩ A = f ⁻¹' (s ∩ A) by rw [preimage_inter, hA_inv],
        hf.measure_preimage (hs.inter hA_m).nullMeasurableSet]⟩

private lemma measurable_ereal_toReal : Measurable EReal.toReal :=
  measurable_of_Ioi fun a ↦ by
    have heq : EReal.toReal ⁻¹' Ioi a =
        (Ioo ((a : ℝ) : EReal) ⊤) ∪ (if a < 0 then {⊥, ⊤} else ∅) := by
      ext z; cases z <;> split_ifs <;> simp <;> linarith
    rw [heq]
    exact measurableSet_Ioo.union (by split_ifs <;> simp)

private lemma measurable_ereal_max_coe (c : ℝ) :
    Measurable (fun z : EReal ↦ max z (c : EReal)) :=
  measurable_id.sup measurable_const

private lemma ereal_max_coe (r c : ℝ) :
    max ((r : ℝ) : EReal) ((c : ℝ) : EReal) = ((max r c : ℝ) : EReal) := by
  rcases le_total r c with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma ereal_tendsto_add_coe {a b : ℕ → ℝ} {z : EReal} {c : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop (𝓝 z))
    (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((a n + b n : ℝ) : EReal)) atTop (𝓝 (z + (c : EReal))) := by
  cases z with
  | bot =>
    change Tendsto (fun n : ℕ ↦ ((a n + b n : ℝ) : EReal)) atTop (𝓝 ⊥)
    refine tendsto_order.mpr ⟨fun w hw ↦ absurd hw not_lt_bot, fun w hw ↦ ?_⟩
    cases w with
    | bot => exact absurd hw (lt_irrefl _)
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe u =>
      have ha' := (tendsto_order.mp ha).2 ((u - c - 1 : ℝ) : EReal) (EReal.bot_lt_coe _)
      have hb' := hb.eventually (gt_mem_nhds (show c < c + 1 by linarith))
      filter_upwards [ha', hb'] with n han hbn
      exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp han])
  | top =>
    change Tendsto (fun n : ℕ ↦ ((a n + b n : ℝ) : EReal)) atTop (𝓝 ⊤)
    refine tendsto_order.mpr ⟨fun w hw ↦ ?_, fun w hw ↦ absurd hw not_top_lt⟩
    cases w with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hw (lt_irrefl _)
    | coe u =>
      have ha' := (tendsto_order.mp ha).1 ((u - c + 1 : ℝ) : EReal) (EReal.coe_lt_top _)
      have hb' := hb.eventually (lt_mem_nhds (show c - 1 < c by linarith))
      filter_upwards [ha', hb'] with n han hbn
      exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp han])
  | coe r =>
    have ha_r : Tendsto a atTop (𝓝 r) := by
      simpa [Function.comp_def] using
        (EReal.tendsto_toReal (EReal.coe_ne_top r) (EReal.coe_ne_bot r)).comp ha
    rw [← EReal.coe_add]
    exact (continuous_coe_real_ereal.tendsto (r + c)).comp (ha_r.add hb)

private lemma ereal_limsup_le_of_affine_shift {a b : ℕ → ℝ} {c : ℝ}
    (hstep : ∀ n : ℕ, 1 ≤ n →
      a (n + 1) ≤ ((n : ℝ) / (n + 1 : ℝ)) * b n + c / (n + 1 : ℝ)) :
    Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop ≤
    Filter.limsup (fun n : ℕ ↦ ((b n : ℝ) : EReal)) atTop := by
  have hshift : ∀ P : ℕ → Prop, (∃ᶠ n in atTop, P (n + 1)) ↔ ∃ᶠ n in atTop, P n := fun P ↦ by
    simp only [Filter.frequently_atTop]
    refine ⟨fun h N ↦ let ⟨n, hn, hP⟩ := h N; ⟨n + 1, by omega, hP⟩, fun h N ↦ ?_⟩
    obtain ⟨n, hn, hP⟩ := h (N + 1)
    exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hchar : ∀ (u : ℝ) (s : ℕ → ℝ),
      ((u : ℝ) : EReal) < Filter.limsup (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop ↔
        ∃ v : ℝ, u < v ∧ ∃ᶠ n : ℕ in atTop, v < s n := fun u s ↦ by
    constructor
    · intro hlt
      obtain ⟨w, hw1, hw2⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨v, hv1, hv2⟩ := exists_between (EReal.coe_lt_coe_iff.mp hw1)
      refine ⟨v, hv1, ?_⟩
      by_contra hnf; rw [Filter.not_frequently] at hnf
      have hle : Filter.limsup (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop ≤ ((v : ℝ) : EReal) :=
        Filter.limsup_le_of_le (by isBoundedDefault)
          (hnf.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp hn))
      exact not_lt_of_ge hle ((EReal.coe_lt_coe_iff.mpr hv2).trans hw2)
    · rintro ⟨v, huv, hfreq⟩
      have hle : ((v : ℝ) : EReal) ≤ Filter.limsup (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop :=
        Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
          (by isBoundedDefault)
      exact (EReal.coe_lt_coe_iff.mpr huv).trans_le hle
  refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
  induction z with
  | bot => exact bot_le
  | top => exact absurd hz not_top_lt
  | coe u =>
    obtain ⟨v, huv, hfreq⟩ := (hchar u a).mp hz
    let w : ℝ := (u + v) / 2
    have hwu : u < w := by dsimp [w]; linarith
    have hwv : w < v := by dsimp [w]; linarith
    have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ)) * v - c / (n : ℝ)) atTop (𝓝 v) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]
        simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' heq.symm
      have h2 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (h1.mul_const v).sub h2
    have hev : ∀ᶠ n : ℕ in atTop, w < ((n + 1 : ℝ) / (n : ℝ)) * v - c / (n : ℝ) :=
      htend.eventually (lt_mem_nhds hwv)
    have hfreq' : ∃ᶠ n : ℕ in atTop, v < a (n + 1) := (hshift _).mpr hfreq
    have hfreq_b : ∃ᶠ n : ℕ in atTop, w < b n :=
      (hfreq'.and_eventually (hev.and (eventually_ge_atTop 1))).mono fun n ⟨han, hwn, hn1⟩ ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1n_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hbn : ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) - c / (n : ℝ) ≤ b n := by
          have hs := hstep n hn1
          have hmul : (n + 1 : ℝ) * a (n + 1) ≤ (n : ℝ) * b n + c := by
            have := mul_le_mul_of_nonneg_left hs h1n_pos.le
            have hr : (n + 1 : ℝ) * (((n : ℝ) / (n + 1 : ℝ)) * b n + c / (n + 1 : ℝ)) =
                (n : ℝ) * b n + c := by field_simp [h1n_pos.ne']
            linarith
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [show ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) - c / (n : ℝ) =
              ((n + 1 : ℝ) * a (n + 1) - c) / (n : ℝ) by field_simp [hn0]]
          rw [div_le_iff₀ hpos]; linarith
        have hlt : ((n + 1 : ℝ) / (n : ℝ)) * v < ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) :=
          mul_lt_mul_of_pos_left han (by positivity)
        linarith
    exact ((hchar u b).mpr ⟨w, hwu, hfreq_b⟩).le

private lemma ereal_liminf_le_of_affine_shift {a b : ℕ → ℝ} {c : ℝ}
    (hstep : ∀ n : ℕ, 1 ≤ n →
      a (n + 1) ≤ ((n : ℝ) / (n + 1 : ℝ)) * b n + c / (n + 1 : ℝ)) :
    Filter.liminf (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop ≤
    Filter.liminf (fun n : ℕ ↦ ((b n : ℝ) : EReal)) atTop := by
  have hshift : ∀ P : ℕ → Prop, (∀ᶠ n in atTop, P (n + 1)) ↔ ∀ᶠ n in atTop, P n := fun P ↦ by
    simp only [Filter.eventually_atTop]
    exact ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun n hn ↦ by
        have := hN (n - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this⟩,
      fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩⟩
  have hchar : ∀ (u : ℝ) (s : ℕ → ℝ),
      ((u : ℝ) : EReal) < Filter.liminf (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop ↔
        ∃ v : ℝ, u < v ∧ ∀ᶠ n : ℕ in atTop, v < s n := fun u s ↦ by
    constructor
    · intro hlt
      obtain ⟨w, hw1, hw2⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨v, hv1, hv2⟩ := exists_between (EReal.coe_lt_coe_iff.mp hw1)
      refine ⟨v, hv1, ?_⟩
      have hfreq : ∀ᶠ n : ℕ in atTop, ((v : ℝ) : EReal) < ((s n : ℝ) : EReal) :=
        Filter.eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hv2).trans hw2)
          (by isBoundedDefault)
      exact hfreq.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
    · rintro ⟨v, huv, hev⟩
      have hle : ((v : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop :=
        Filter.le_liminf_of_le (by isBoundedDefault)
          (hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
      exact (EReal.coe_lt_coe_iff.mpr huv).trans_le hle
  refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
  induction z with
  | bot => exact bot_le
  | top => exact absurd hz not_top_lt
  | coe u =>
    obtain ⟨v, huv, hev_a⟩ := (hchar u a).mp hz
    let w : ℝ := (u + v) / 2
    have hwu : u < w := by dsimp [w]; linarith
    have hwv : w < v := by dsimp [w]; linarith
    have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ)) * v - c / (n : ℝ)) atTop (𝓝 v) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]
        simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' heq.symm
      have h2 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (h1.mul_const v).sub h2
    have hev_w : ∀ᶠ n : ℕ in atTop, w < ((n + 1 : ℝ) / (n : ℝ)) * v - c / (n : ℝ) :=
      htend.eventually (lt_mem_nhds hwv)
    have hev_a' : ∀ᶠ n : ℕ in atTop, v < a (n + 1) := (hshift _).mpr hev_a
    have hev_b : ∀ᶠ n : ℕ in atTop, w < b n := by
      filter_upwards [hev_a', hev_w, eventually_ge_atTop 1] with n han hwn hn1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1n_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hbn : ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) - c / (n : ℝ) ≤ b n := by
        have hs := hstep n hn1
        have hmul : (n + 1 : ℝ) * a (n + 1) ≤ (n : ℝ) * b n + c := by
          have := mul_le_mul_of_nonneg_left hs h1n_pos.le
          have hr : (n + 1 : ℝ) * (((n : ℝ) / (n + 1 : ℝ)) * b n + c / (n + 1 : ℝ)) =
              (n : ℝ) * b n + c := by field_simp [h1n_pos.ne']
          linarith
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [show ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) - c / (n : ℝ) =
            ((n + 1 : ℝ) * a (n + 1) - c) / (n : ℝ) by field_simp [hn0]]
        rw [div_le_iff₀ hpos]; linarith
      have hlt : ((n + 1 : ℝ) / (n : ℝ)) * v < ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) :=
        mul_lt_mul_of_pos_left han (by positivity)
      linarith
    exact ((hchar u b).mpr ⟨w, hwu, hev_b⟩).le

private lemma ae_eq_comp_of_ae_le_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → α} (hf : MeasurePreserving f μ μ)
    {φ : α → EReal} (hφ : Measurable φ) (hle : ∀ᵐ x ∂μ, φ x ≤ φ (f x)) :
    φ ∘ f =ᵐ[μ] φ := by
  have hq : ∀ q : ℚ, ∀ᵐ x ∂μ,
      ¬ (φ x ≤ ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < φ (f x)) := fun q ↦ by
    set S : Set α := {x | ((q : ℝ) : EReal) < φ x}
    have hS_m : MeasurableSet S := measurableSet_lt measurable_const hφ
    have hsub : S ≤ᵐ[μ] f ⁻¹' S := by
      filter_upwards [hle] with x hle' hx
      exact lt_of_lt_of_le hx hle'
    have hmeas_eq : μ (f ⁻¹' S) = μ S := hf.measure_preimage hS_m.nullMeasurableSet
    have hae_eq : S =ᵐ[μ] f ⁻¹' S :=
      ae_eq_of_ae_subset_of_measure_ge hsub hmeas_eq.le
        hS_m.nullMeasurableSet (measure_ne_top μ (f ⁻¹' S))
    have hdiff : μ (f ⁻¹' S \ S) = 0 :=
      (ae_eq_set.mp hae_eq.symm).1
    exact ae_iff.mpr (measure_mono_null (fun x hx ↦ by
      simp only [not_not, mem_ofPred_eq] at hx
      exact ⟨hx.2, not_lt_of_ge hx.1⟩) hdiff)
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ,
      ¬ (φ x ≤ ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < φ (f x)) := ae_all_iff.mpr hq
  filter_upwards [hle, hall] with x hle' hno
  refine le_antisymm ?_ hle'
  by_contra hlt; push Not at hlt
  have hr_ex : ∃ q : ℚ, φ x < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < φ (f x) := by
    cases hx : φ x with
    | bot =>
      cases hfx : φ (f x) with
      | bot => simp [hx, hfx] at hlt
      | top => exact ⟨0, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
      | coe r =>
        obtain ⟨q, _, hq2⟩ := exists_rat_btwn (show r - 1 < r by linarith)
        exact ⟨q, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr hq2⟩
    | top => simp [hx] at hlt
    | coe r₁ =>
      cases hfx : φ (f x) with
      | bot => simp [hx, hfx] at hlt
      | top =>
        obtain ⟨q, hq1, _⟩ := exists_rat_btwn (show r₁ < r₁ + 1 by linarith)
        exact ⟨q, EReal.coe_lt_coe_iff.mpr hq1, EReal.coe_lt_top _⟩
      | coe r₂ =>
        have hr12 : r₁ < r₂ := EReal.coe_lt_coe_iff.mp
          (by change φ x < φ (f x) at hlt; rwa [hx, hfx] at hlt)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr12
        exact ⟨q, EReal.coe_lt_coe_iff.mpr hq1, EReal.coe_lt_coe_iff.mpr hq2⟩
  obtain ⟨q, hq1, hq2⟩ := hr_ex
  exact hno q ⟨hq1.le, hq2⟩

/-! ### Part 1: Fekete's Subadditive Lemma -/

/-- **Fekete's Subadditive Lemma (`EReal` form)**: for any sequence `a : ℕ → ℝ` satisfying
`a (m + n) ≤ a m + a n` for all `m, n ≥ 1`, `(a n / n : EReal)` converges to
`⨅ n : {n : ℕ // 1 ≤ n}, (a n / n : EReal)`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Fekete's subadditive lemma)"]
theorem fekete_subadditive_ereal {a : ℕ → ℝ}
    (hsub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n) :
    Tendsto (fun n : ℕ ↦ ((a n / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (⨅ n : {n : ℕ // 1 ≤ n}, ((a n.1 / (n.1 : ℝ) : ℝ) : EReal))) := by
  set L : EReal := ⨅ n : {n : ℕ // 1 ≤ n}, ((a n.1 / (n.1 : ℝ) : ℝ) : EReal)
  have hmul : ∀ m q : ℕ, 1 ≤ m → 1 ≤ q → a (q * m) ≤ (q : ℝ) * a m := fun m q hm hq ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hstep : a ((k + 1 + 1) * m) ≤ a ((k + 1) * m) + a m := by
        rw [show (k + 1 + 1) * m = (k + 1) * m + m by ring]
        exact hsub _ _ (Nat.mul_pos hk1 hm) hm
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith [ih hk1]
  have hliminf : L ≤ Filter.liminf (fun n : ℕ ↦ ((a n / (n : ℝ) : ℝ) : EReal)) atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact iInf_le (fun k : {k : ℕ // 1 ≤ k} ↦ ((a k.1 / (k.1 : ℝ) : ℝ) : EReal)) ⟨n, hn⟩)
  have hlimsup : Filter.limsup (fun n : ℕ ↦ ((a n / (n : ℝ) : ℝ) : EReal)) atTop ≤ L := by
    refine le_iInf fun ⟨m, hm⟩ ↦ ?_
    set C : ℝ := (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ fun r ↦ |a r|
    have hC_ge : ∀ r : ℕ, 1 ≤ r → r ≤ m → a r ≤ C := fun r hr1 hrm ↦
      (le_abs_self (a r)).trans (Finset.le_sup' (f := fun r ↦ |a r|)
        (Finset.mem_Icc.mpr ⟨hr1, hrm⟩))
    have hbd : ∀ n : ℕ, m ≤ n →
        a n / (n : ℝ) ≤ (1 - (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) +
          max (a m / (m : ℝ)) 0 * ((m : ℝ) / (n : ℝ)) + C / (n : ℝ) := fun n hn ↦ by
      set q := n / m
      set r := n % m
      have hdiv : q * m + r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
      have hq1 : 1 ≤ q := Nat.div_pos hn hm
      have hr_lt : r < m := Nat.mod_lt n hm
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hn)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have han : a n ≤ (q : ℝ) * a m + C := by
        by_cases hr0 : r = 0
        · rw [hr0, add_zero] at hdiv
          have := hmul m q hm hq1; rw [hdiv] at this
          have hC0 : 0 ≤ C := (abs_nonneg (a 1)).trans (Finset.le_sup' (f := fun r ↦ |a r|)
            (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))
          linarith
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          calc a n = a (q * m + r) := by rw [hdiv]
            _ ≤ a (q * m) + a r := hsub _ _ (Nat.mul_pos hq1 hm) hr1
            _ ≤ (q : ℝ) * a m + C := add_le_add (hmul m q hm hq1) (hC_ge r hr1 hr_lt.le)
      have hqm_eq : (q : ℝ) * (m : ℝ) = (n : ℝ) - (r : ℝ) := by
        have : (q : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
        linarith
      have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_lt.le
      have hterm : ((q : ℝ) * a m) / (n : ℝ) ≤
          (1 - (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) +
            max (a m / (m : ℝ)) 0 * ((m : ℝ) / (n : ℝ)) := by
        have hl : ((q : ℝ) * a m) / (n : ℝ) =
            (1 - (r : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) := by
          field_simp [hn_pos.ne', hm_pos.ne']
          rw [show (q : ℝ) * a m * (m : ℝ) = (q : ℝ) * (m : ℝ) * a m by ring, hqm_eq]
          ring
        rw [hl]
        have hdiff_nn : 0 ≤ ((m : ℝ) - (r : ℝ)) / (n : ℝ) :=
          div_nonneg (by linarith) hn_pos.le
        have h1 : (1 - (r : ℝ) / (n : ℝ)) =
            (1 - (m : ℝ) / (n : ℝ)) + ((m : ℝ) - (r : ℝ)) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        have h2 : ((m : ℝ) - (r : ℝ)) / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) hn_pos.le
        have hbd_step : ((m : ℝ) - (r : ℝ)) / (n : ℝ) * (a m / (m : ℝ)) ≤
            max (a m / (m : ℝ)) 0 * ((m : ℝ) / (n : ℝ)) :=
          calc ((m : ℝ) - (r : ℝ)) / (n : ℝ) * (a m / (m : ℝ))
              ≤ ((m : ℝ) - (r : ℝ)) / (n : ℝ) * max (a m / (m : ℝ)) 0 :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) hdiff_nn
            _ ≤ (m : ℝ) / (n : ℝ) * max (a m / (m : ℝ)) 0 :=
                mul_le_mul_of_nonneg_right h2 (le_max_right _ _)
            _ = max (a m / (m : ℝ)) 0 * ((m : ℝ) / (n : ℝ)) := mul_comm _ _
        rw [h1, add_mul]; linarith
      have hdiv_le : a n / (n : ℝ) ≤ ((q : ℝ) * a m) / (n : ℝ) + C / (n : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right han hn_pos.le
      linarith
    have htend_rhs : Tendsto (fun n : ℕ ↦
        (1 - (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) +
          max (a m / (m : ℝ)) 0 * ((m : ℝ) / (n : ℝ)) + C / (n : ℝ))
        atTop (𝓝 (a m / (m : ℝ))) := by
      have hmn : Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (m : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hCn : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hmn).mul_const (a m / (m : ℝ)) |>.add
        ((tendsto_const_nhds (x := max (a m / (m : ℝ)) 0)).mul hmn)).add hCn
    refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    induction z with
    | bot => exact absurd hz not_lt_bot
    | top => exact le_top
    | coe u =>
      have hlt : a m / (m : ℝ) < u := EReal.coe_lt_coe_iff.mp hz
      have hev : ∀ᶠ n : ℕ in atTop,
          (1 - (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) +
            max (a m / (m : ℝ)) 0 * ((m : ℝ) / (n : ℝ)) + C / (n : ℝ) < u :=
        htend_rhs.eventually (gt_mem_nhds hlt)
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev, eventually_ge_atTop m] with n hnu hmn
      exact EReal.coe_le_coe_iff.mpr ((hbd n hmn).trans hnu.le)
  have hll : Filter.liminf (fun n : ℕ ↦ ((a n / (n : ℝ) : ℝ) : EReal)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ ((a n / (n : ℝ) : ℝ) : EReal)) atTop :=
    Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  exact tendsto_of_liminf_eq_limsup (le_antisymm (hll.trans hlimsup) hliminf)
    (le_antisymm hlimsup (hliminf.trans hll))

/-- **Fekete's Subadditive Lemma (`ℝ` form)**: when `a n / n` is bounded below
(`∃ C, ∀ n ≥ 1, -C * n ≤ a n`), `a n / n → sInf {a n / n | n ≥ 1}`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Fekete's subadditive lemma, real form)"]
theorem fekete_subadditive_tendsto {a : ℕ → ℝ}
    (hsub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ a n) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop
      (𝓝 (sInf {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n / (n : ℝ)})) := by
  obtain ⟨C, hC⟩ := hbdd
  have hL_er := fekete_subadditive_ereal hsub
  set S : Set ℝ := {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n / (n : ℝ)}
  have hS_ne : S.Nonempty := ⟨a 1 / (1 : ℕ), 1, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨-C, by
    rintro _ ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (le_div_iff₀ hn_pos).mpr (by linarith [hC n hn])⟩
  have hinf_eq : (⨅ n : {n : ℕ // 1 ≤ n}, ((a n.1 / (n.1 : ℝ) : ℝ) : EReal)) =
      ((sInf S : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      induction z with
      | bot => exact absurd hz not_lt_bot
      | top => exact le_top
      | coe u =>
        have hlt : sInf S < u := EReal.coe_lt_coe_iff.mp hz
        obtain ⟨x, ⟨n, hn, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hS_ne hlt
        exact (iInf_le (fun k : {k : ℕ // 1 ≤ k} ↦ ((a k.1 / (k.1 : ℝ) : ℝ) : EReal)) ⟨n, hn⟩).trans
          (EReal.coe_le_coe_iff.mpr hx.le)
    · refine le_iInf fun ⟨n, hn⟩ ↦ EReal.coe_le_coe_iff.mpr (csInf_le hS_bdd ⟨n, hn, rfl⟩)
  rw [hinf_eq] at hL_er
  simpa [Function.comp_def] using
    (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp hL_er

/-! ### Part 2: Kingman's Subadditive Ergodic Theorem (Steele's 1989 Proof) -/

section Kingman

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}

/-- **Kingman's Subadditive Ergodic Theorem (nonpositive case, Steele's 1989 proof)**:
for ANY `[IsFiniteMeasure μ]`, `MeasurePreserving f μ μ`, and nonpositive integrable
a.e.-subadditive cocycle `h : ℕ → α → ℝ`, there exists a measurable `f`-invariant
`hStar : α → EReal` with `hStar ≤ 0` such that `(h n x / n : EReal) → hStar x` a.e.
Moreover, whenever `inf_{n ≥ 1} (∫ h n) / n > -∞`, `hStar.toReal` is integrable,
`h n x / n → (hStar x).toReal` both a.e. and in `L¹(μ)`, and
`(∫ h n) / n → ∫ (hStar x).toReal ∂μ`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Kingman's subadditive ergodic theorem)"]
theorem kingman_nonpos_subadditive_ergodic [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {h : ℕ → α → ℝ}
    (hh_int : ∀ n : ℕ, 1 ≤ n → Integrable (h n) μ)
    (hh_nonpos : ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂μ, h n x ≤ 0)
    (hh_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ᵐ x ∂μ, h (m + n) x ≤ h m x + h n (f^[m] x)) :
    ∃ hStar : α → EReal,
      Measurable hStar ∧
      (∀ x, hStar x ≤ 0) ∧
      (hStar ∘ f =ᵐ[μ] hStar) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ ((h n x / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 (hStar x))) ∧
      ((∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, h n x ∂μ) →
        Integrable (fun x ↦ (hStar x).toReal) μ ∧
        (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ h n x / (n : ℝ)) atTop (𝓝 (hStar x).toReal)) ∧
        Tendsto (fun n : ℕ ↦ ∫ x, |h n x / (n : ℝ) - (hStar x).toReal| ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (∫ x, h n x ∂μ) / (n : ℝ)) atTop (𝓝 (∫ x, (hStar x).toReal ∂μ))) := by
  -- Step 1: Replace each `h n` (`n ≥ 1`) by a measurable nonpositive a.e.-equal version `h' n`.
  let h' : ℕ → α → ℝ := fun n x ↦
    if hn : 1 ≤ n then min ((hh_int n hn).aestronglyMeasurable.mk (h n) x) 0 else 0
  have hh'_m : ∀ n : ℕ, Measurable (h' n) := fun n ↦ by
    dsimp [h']
    split_ifs with hn
    · exact (hh_int n hn).aestronglyMeasurable.stronglyMeasurable_mk.measurable.inf measurable_const
    · exact measurable_const
  have hh'_nonpos : ∀ n x, h' n x ≤ 0 := fun n x ↦ by
    dsimp [h']; split_ifs <;> simp
  have hh'_eq : ∀ n : ℕ, 1 ≤ n → h n =ᵐ[μ] h' n := fun n hn ↦ by
    filter_upwards [(hh_int n hn).aestronglyMeasurable.ae_eq_mk, hh_nonpos n hn] with x hx hnp
    simp only [h', dite_eq_left hn, ← hx, min_eq_left hnp]
  have hh'_int : ∀ n : ℕ, 1 ≤ n → Integrable (h' n) μ := fun n hn ↦
    (hh_int n hn).congr (hh'_eq n hn)
  have hh'_orbit_eq : ∀ᵐ x ∂μ, ∀ n : ℕ, 1 ≤ n → h n x = h' n x :=
    ae_all_iff.mpr fun n ↦ if hn : 1 ≤ n then (hh'_eq n hn).mono fun _ hx _ ↦ hx
      else Eventually.of_forall fun _ h ↦ absurd h hn
  have hh'_sub_ae : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∀ᵐ x ∂μ, h' (m + n) x ≤ h' m x + h' n (f^[m] x) := fun m n hm hn ↦ by
    filter_upwards [hh_sub m n hm hn, hh'_eq (m + n) (by omega), hh'_eq m hm,
      (hf.iterate m).quasiMeasurePreserving.ae_eq_comp (hh'_eq n hn)] with x hs h1 h2 h3
    change h n (f^[m] x) = h' n (f^[m] x) at h3
    rw [← h1, ← h2, ← h3]; exact hs
  have hsub_all : ∀ᵐ x ∂μ, ∀ k m n : ℕ, 1 ≤ m → 1 ≤ n →
      h' (m + n) (f^[k] x) ≤ h' m (f^[k] x) + h' n (f^[k + m] x) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      if hm : 1 ≤ m then
        if hn : 1 ≤ n then
          ((hf.iterate k).quasiMeasurePreserving.ae (hh'_sub_ae m n hm hn)).mono
            fun x hx _ _ ↦ by
              rwa [show f^[m] (f^[k] x) = f^[k + m] x by
                rw [← Function.iterate_add_apply, add_comm]] at hx
        else Eventually.of_forall fun _ _ h ↦ absurd h hn
      else Eventually.of_forall fun _ h _ ↦ absurd h hm
  -- Step 2: Define `L_sup` and `L_inf` in `EReal`, prove invariance a.e.
  let L_sup : α → EReal := fun x ↦
    Filter.limsup (fun n : ℕ ↦ ((h' n x / (n : ℝ) : ℝ) : EReal)) atTop
  let L_inf : α → EReal := fun x ↦
    Filter.liminf (fun n : ℕ ↦ ((h' n x / (n : ℝ) : ℝ) : EReal)) atTop
  have hLsup_m : Measurable L_sup := Measurable.limsup fun n ↦
    continuous_coe_real_ereal.measurable.comp ((hh'_m n).div_const (n : ℝ))
  have hLinf_m : Measurable L_inf := Measurable.liminf fun n ↦
    continuous_coe_real_ereal.measurable.comp ((hh'_m n).div_const (n : ℝ))
  have hLsup_nonpos : ∀ x, L_sup x ≤ 0 := fun x ↦
    Filter.limsup_le_of_le (by isBoundedDefault) (by
      filter_upwards [eventually_ge_atTop 1] with n _
      exact EReal.coe_le_coe_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (hh'_nonpos n x) (by positivity)))
  have hLinf_nonpos : ∀ x, L_inf x ≤ 0 := fun x ↦
    (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (hLsup_nonpos x)
  have hstep_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, 1 ≤ n →
      h' (n + 1) x / (n + 1 : ℝ) ≤
        ((n : ℝ) / (n + 1 : ℝ)) * (h' n (f x) / (n : ℝ)) + h' 1 x / (n + 1 : ℝ) := by
    filter_upwards [hsub_all] with x hx n hn
    have h1 := hx 0 1 n le_rfl hn
    simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one] at h1
    have h1' : h' (n + 1) x ≤ h' n (f x) + h' 1 x := by rw [add_comm n 1]; linarith
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1n_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc h' (n + 1) x / (n + 1 : ℝ)
        ≤ (h' n (f x) + h' 1 x) / (n + 1 : ℝ) := div_le_div_of_nonneg_right h1' h1n_pos.le
      _ = ((n : ℝ) / (n + 1 : ℝ)) * (h' n (f x) / (n : ℝ)) + h' 1 x / (n + 1 : ℝ) := by
          field_simp [hn0, h1n_pos.ne']
  have hLsup_inv : L_sup ∘ f =ᵐ[μ] L_sup :=
    ae_eq_comp_of_ae_le_comp hf hLsup_m (hstep_ae.mono fun x hx ↦
      ereal_limsup_le_of_affine_shift (a := fun n ↦ h' n x / (n : ℝ))
        (b := fun n ↦ h' n (f x) / (n : ℝ)) (c := h' 1 x)
        (fun n hn ↦ by simpa [Nat.cast_add, Nat.cast_one] using hx n hn))
  have hLinf_inv : L_inf ∘ f =ᵐ[μ] L_inf :=
    ae_eq_comp_of_ae_le_comp hf hLinf_m (hstep_ae.mono fun x hx ↦
      ereal_liminf_le_of_affine_shift (a := fun n ↦ h' n x / (n : ℝ))
        (b := fun n ↦ h' n (f x) / (n : ℝ)) (c := h' 1 x)
        (fun n hn ↦ by simpa [Nat.cast_add, Nat.cast_one] using hx n hn))
  -- Step 3: Upper bound `L_sup ≤ ψ_m` via Birkhoff on `f^[m]`.
  have hupper_set : ∀ (A : Set α) (_hA_m : MeasurableSet A) (_hA_inv : f ⁻¹' A = A)
      (m : ℕ) (_hm : 1 ≤ m),
      ∃ ψ : α → ℝ, Integrable ψ μ ∧ (∀ x, ψ x ≤ 0) ∧
        (∀ᵐ x ∂μ, L_sup x ≤ (ψ x : EReal)) ∧
        ∫ x in A, ψ x ∂μ = (∫ x in A, h' m x ∂μ) / (m : ℝ) := by
    intro A hA_m hA_inv m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let φm : α → ℝ := fun x ↦ h' m x / (m : ℝ)
    have hφm_int : Integrable φm μ := (hh'_int m hm).div_const (m : ℝ)
    have hφm_np : ∀ x, φm x ≤ 0 := fun x ↦
      div_nonpos_of_nonpos_of_nonneg (hh'_nonpos m x) hm_pos.le
    obtain ⟨ψ₀, hψ₀_int, _, hψ₀_ae, _, hψ₀_I⟩ :=
      birkhoff_ergodic_pointwise_and_l1 (hf.iterate m) hφm_int
    let ψ : α → ℝ := fun x ↦ min (ψ₀ x) 0
    have hψ_np : ∀ x, ψ x ≤ 0 := fun x ↦ min_le_right _ _
    have hψ_eq_ae : ψ =ᵐ[μ] ψ₀ := hψ₀_ae.mono fun x hx ↦ min_eq_left <|
      le_of_tendsto hx (Eventually.of_forall fun q ↦ by
        by_cases hq : q = 0
        · subst hq; simp [birkhoffAverage]
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
        simp only [birkhoffAverage, smul_eq_mul, birkhoffSum]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hq_pos.le)
          (Finset.sum_nonpos fun j _ ↦ hφm_np _))
    have hψ_int : Integrable ψ μ := hψ₀_int.congr hψ_eq_ae.symm
    have hAm_inv : ∀ k : ℕ, f^[k] ⁻¹' A = A := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ, preimage_comp, ih, hA_inv]
    have hψ_I : ∫ x in A, ψ x ∂μ = (∫ x in A, h' m x ∂μ) / (m : ℝ) := by
      rw [integral_congr_ae hψ_eq_ae.restrict, hψ₀_I A hA_m (hAm_inv m)]
      exact integral_div (m : ℝ) (fun x ↦ h' m x)
    have hle_ae : ∀ᵐ x ∂μ, L_sup x ≤ (ψ x : EReal) := by
      filter_upwards [hsub_all, hψ₀_ae, hψ_eq_ae] with x hsubx hconv hpeq
      have hmul_x : ∀ q : ℕ, 1 ≤ q →
          h' (q * m) x ≤ ∑ j ∈ Finset.range q, h' m ((f^[m])^[j] x) := fun q hq ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
        induction k with
        | zero => simp
        | succ k ih =>
          have hk1 : 1 ≤ k + 1 := by omega
          have h1 := hsubx 0 ((k + 1) * m) m (Nat.mul_pos hk1 hm) hm
          simp only [Function.iterate_zero_apply, zero_add] at h1
          rw [Finset.sum_range_succ, ← Function.iterate_mul, Nat.mul_comm m (k + 1),
              show (k + 1 + 1) * m = (k + 1) * m + m by ring]
          linarith [ih hk1]
      have havg_x : ∀ n : ℕ, m ≤ n →
          h' n x / (n : ℝ) ≤
            (((n / m : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) * birkhoffAverage ℝ (f^[m]) φm (n / m) x :=
        fun n hn ↦ by
          set q := n / m
          set r := n % m
          have hdiv : q * m + r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
          have hq1 : 1 ≤ q := Nat.div_pos hn hm
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hn)
          have hle1 : h' n x ≤ ∑ j ∈ Finset.range q, h' m ((f^[m])^[j] x) := by
            by_cases hr0 : r = 0
            · rw [hr0, add_zero] at hdiv; rw [← hdiv]; exact hmul_x q hq1
            · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
              have hs := hsubx 0 (q * m) r (Nat.mul_pos hq1 hm) hr1
              simp only [Function.iterate_zero_apply, zero_add] at hs
              rw [hdiv] at hs
              linarith [hs, hmul_x q hq1, hh'_nonpos r (f^[q * m] x)]
          have hsum_eq : (((q : ℝ) * (m : ℝ)) / (n : ℝ)) * birkhoffAverage ℝ (f^[m]) φm q x =
              (∑ j ∈ Finset.range q, h' m ((f^[m])^[j] x)) / (n : ℝ) := by
            simp only [birkhoffAverage, smul_eq_mul, birkhoffSum, φm, ← Finset.sum_div]
            field_simp [hq_pos.ne', hm_pos.ne', hn_pos.ne']
          rw [hsum_eq]
          exact div_le_div_of_nonneg_right hle1 hn_pos.le
      have hq_top : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun K ↦ ⟨K * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm).mpr hn⟩
      have hratio : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have hrem : Tendsto (fun n : ℕ ↦ 1 - ((n / m : ℕ) : ℝ) * (m : ℝ) / (n : ℝ))
            atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) atTop (𝓝 0) by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (m : ℝ))).mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
          filter_upwards [eventually_ge_atTop m] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hn)
          have hdiv : (n / m) * m + n % m = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
          have hsub : 1 - ((n / m : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) = ((n % m : ℕ) : ℝ) / (n : ℝ) := by
            have hd : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
              exact_mod_cast hdiv
            field_simp [hn_pos.ne']; linarith
          rw [hsub, Real.norm_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt n hm).le) hn_pos.le
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrem
      have hrhs_t : Tendsto (fun n : ℕ ↦
          (((n / m : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) * birkhoffAverage ℝ (f^[m]) φm (n / m) x)
          atTop (𝓝 (ψ x)) := by
        simpa [hpeq] using hratio.mul (hconv.comp hq_top)
      refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      induction z with
      | bot => exact absurd hz not_lt_bot
      | top => exact le_top
      | coe u =>
        have hlt : ψ x < u := EReal.coe_lt_coe_iff.mp hz
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hrhs_t.eventually (gt_mem_nhds hlt), eventually_ge_atTop m] with n hnu hmn
        exact EReal.coe_le_coe_iff.mpr ((havg_x n hmn).trans hnu.le)
    exact ⟨ψ, hψ_int, hψ_np, hle_ae, hψ_I⟩
  -- Step 4: Steele's (1989) strong-induction lower bound on ANY measurable `f`-invariant set `A`.
  have hsteele : ∀ (A : Set α) (_hA_m : MeasurableSet A) (_hA_inv : f ⁻¹' A = A)
      (M : ℝ) (_hM : 0 < M),
      (⨅ k : {k : ℕ // 1 ≤ k}, (((∫ x in A, h' k.1 x ∂μ) / (k.1 : ℝ) : ℝ) : EReal)) ≤
        ((∫ x in A, (max (L_inf x) ((-(M : ℝ) : ℝ) : EReal)).toReal ∂μ : ℝ) : EReal) := by
    intro A hA_m hA_inv M hM
    let gM : α → ℝ := fun x ↦ (max (L_inf x) ((-(M : ℝ) : ℝ) : EReal)).toReal
    have hgM_m : Measurable gM :=
      (measurable_ereal_toReal.comp (measurable_ereal_max_coe (-M))).comp hLinf_m
    have hgM_lo : ∀ x, -M ≤ gM x := fun x ↦ by
      dsimp [gM]
      cases hz : L_inf x with
      | bot => simp
      | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
      | coe r =>
        rw [← EReal.coe_neg, ereal_max_coe r (-M), EReal.toReal_coe]; exact le_max_right _ _
    have hgM_hi : ∀ x, gM x ≤ 0 := fun x ↦ by
      dsimp [gM]
      cases hz : L_inf x with
      | bot => simp; linarith
      | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
      | coe r =>
        have hr : r ≤ 0 := EReal.coe_le_coe_iff.mp (hz ▸ hLinf_nonpos x)
        rw [← EReal.coe_neg, ereal_max_coe r (-M), EReal.toReal_coe]; exact max_le hr (by linarith)
    have hgM_int : Integrable gM μ := (integrable_const M).mono' hgM_m.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonpos (hgM_hi x)]; linarith [hgM_lo x])
    have hgM_inv : ∀ᵐ x ∂μ, ∀ k : ℕ, gM (f^[k] x) = gM x := by
      have h1 : gM ∘ f =ᵐ[μ] gM := hLinf_inv.mono fun x hx ↦ by
        simp only [gM, Function.comp_apply] at hx ⊢; rw [hx]
      have hall : ∀ k : ℕ, (fun x ↦ gM (f^[k] x)) =ᵐ[μ] gM := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hstep := (hf.iterate k).quasiMeasurePreserving.ae_eq_comp h1
          filter_upwards [ih, hstep] with x hx1 hx2
          rw [Function.iterate_succ_apply']; exact hx2.trans hx1
      exact ae_all_iff.mpr hall
    have hmpA : MeasurePreserving f (μ.restrict A) (μ.restrict A) :=
      measurePreserving_restrict_inv hf hA_m hA_inv
    have hsub_A : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        ∫ x in A, h' (m + n) x ∂μ ≤ (∫ x in A, h' m x ∂μ) + (∫ x in A, h' n x ∂μ) := by
      intro m n hm hn
      calc ∫ x in A, h' (m + n) x ∂μ
          ≤ ∫ x in A, (h' m x + h' n (f^[m] x)) ∂μ :=
            integral_mono_ae (hh'_int (m + n) (by omega)).integrableOn
              ((hh'_int m hm).add (integrable_comp_mp' (hf.iterate m) (hh'_int n hn))).integrableOn
              ((hh'_sub_ae m n hm hn).filter_mono ae_restrict_le)
        _ = (∫ x in A, h' m x ∂μ) + ∫ x in A, h' n (f^[m] x) ∂μ :=
            integral_add (hh'_int m hm).integrableOn
              (integrable_comp_mp' (hf.iterate m) (hh'_int n hn)).integrableOn
        _ = (∫ x in A, h' m x ∂μ) + ∫ x in A, h' n x ∂μ := by
            rw [integral_comp_mp' (hmpA.iterate m) (hh'_int n hn).integrableOn.aestronglyMeasurable]
    have hfek := fekete_subadditive_ereal (a := fun n ↦ ∫ x in A, h' n x ∂μ) hsub_A
    have hbound_eps : ∀ ε : ℝ, 0 < ε →
        (⨅ k : {k : ℕ // 1 ≤ k}, (((∫ x in A, h' k.1 x ∂μ) / (k.1 : ℝ) : ℝ) : EReal)) ≤
          (((∫ x in A, gM x ∂μ) + ε * μ.real A : ℝ) : EReal) := by
      intro ε hε
      let EN : ℕ → Set α := fun N ↦ {x | ∃ k ∈ Finset.Icc 1 N, h' k x ≤ (k : ℝ) * (gM x + ε)}
      have hEN_m : ∀ N, MeasurableSet (EN N) := fun N ↦ by
        have heq : EN N = ⋃ k ∈ Finset.Icc 1 N, {x | h' k x ≤ (k : ℝ) * (gM x + ε)} := by
          ext x; simp [EN]
        rw [heq]
        exact Finset.measurableSet_biUnion _ fun k _ ↦
          measurableSet_le (hh'_m k) (measurable_const.mul (hgM_m.add measurable_const))
      have hEN_mono : Monotone EN := fun N₁ N₂ hN x ⟨k, hk, hle⟩ ↦
        ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hN⟩, hle⟩
      have hEN_full : ∀ᵐ x ∂μ, x ∈ ⋃ N : ℕ, EN N := by
        filter_upwards with x
        have hlt : L_inf x < ((gM x + ε : ℝ) : EReal) := by
          dsimp [gM]
          cases hz : L_inf x with
          | bot => exact EReal.bot_lt_coe _
          | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
          | coe r =>
            rw [← EReal.coe_neg, ereal_max_coe r (-M), EReal.toReal_coe]
            exact EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left r (-M)])
        have hfreq : ∃ᶠ k : ℕ in atTop,
            ((h' k x / (k : ℝ) : ℝ) : EReal) < ((gM x + ε : ℝ) : EReal) :=
          Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
        obtain ⟨k, hkl, hk1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hle : h' k x ≤ (k : ℝ) * (gM x + ε) := by
          have := EReal.coe_lt_coe_iff.mp hkl
          rw [div_lt_iff₀ hk_pos] at this; linarith
        exact mem_iUnion.mpr ⟨k, k, Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩, hle⟩
      have hN_bound : ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, 1 ≤ n →
          (∫ x in A, h' n x ∂μ) / (n : ℝ) ≤
            (∫ x in A, gM x ∂μ) + ε * μ.real A +
              M * (N : ℝ) * μ.real A / (n : ℝ) + M * μ.real (A \ EN N) := by
        intro N _hN
        let bN : α → ℝ := (EN N)ᶜ.indicator fun _ ↦ M
        have hbN_m : Measurable bN := measurable_const.indicator (hEN_m N).compl
        have hbN_nn : ∀ x, 0 ≤ bN x := fun x ↦ by
          dsimp [bN]; by_cases hx : x ∈ (EN N)ᶜ <;> simp [hx, hM.le]
        have hbN_int : Integrable bN μ := (integrable_const M).mono' hbN_m.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hbN_nn x)]
            dsimp [bN]; by_cases hx : x ∈ (EN N)ᶜ <;> simp [hx, hM.le])
        have hcore : ∀ x : α,
            (∀ k m n : ℕ, 1 ≤ m → 1 ≤ n →
              h' (m + n) (f^[k] x) ≤ h' m (f^[k] x) + h' n (f^[k + m] x)) →
            (∀ k : ℕ, gM (f^[k] x) = gM x) →
            ∀ n : ℕ, 1 ≤ n → ∀ s : ℕ,
              h' n (f^[s] x) ≤ (n : ℝ) * (gM x + ε) + M * (N : ℝ) +
                ∑ j ∈ Finset.range n, bN (f^[s + j] x) := by
          intro x hsubx hgx n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            intro hn s
            by_cases hleN : n ≤ N
            · have h1 : -M ≤ gM x + ε := by linarith [hgM_lo x]
              have h2 : -(n : ℝ) * M ≤ (n : ℝ) * (gM x + ε) := by
                have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n); linarith
              have h3 : (n : ℝ) * M ≤ M * (N : ℝ) := by
                have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hleN; nlinarith
              have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, bN (f^[s + j] x) :=
                Finset.sum_nonneg fun j _ ↦ hbN_nn _
              linarith [hh'_nonpos n (f^[s] x)]
            · push Not at hleN
              by_cases hgood : f^[s] x ∈ EN N
              · obtain ⟨k, hk, hkle⟩ := hgood
                have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
                have hnk1 : 1 ≤ n - k := by omega
                have hsp : h' n (f^[s] x) ≤ h' k (f^[s] x) + h' (n - k) (f^[s + k] x) := by
                  have := hsubx s k (n - k) hk1 hnk1
                  rwa [show k + (n - k) = n by omega] at this
                have hih := ih (n - k) (by omega) hnk1 (s + k)
                have hsum_sub : ∑ j ∈ Finset.range (n - k), bN (f^[s + k + j] x) ≤
                    ∑ j ∈ Finset.range n, bN (f^[s + j] x) := by
                  have hshift_eq : ∑ j ∈ Finset.range (n - k), bN (f^[s + k + j] x) =
                      ∑ j ∈ Finset.Ico k n, bN (f^[s + j] x) := by
                    refine Finset.sum_bij (fun j _ ↦ k + j) ?_ ?_ ?_ ?_
                    · intro j hj; simp only [Finset.mem_range] at hj
                      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
                    · intro j₁ _ j₂ _ heq; omega
                    · intro j hj; simp only [Finset.mem_Ico] at hj
                      exact ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
                    · intro j _; rw [add_assoc]
                  rw [hshift_eq]
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                    (fun _ _ _ ↦ hbN_nn _)
                have hkl' : h' k (f^[s] x) ≤ (k : ℝ) * (gM x + ε) := by rwa [hgx s] at hkle
                have hkn : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
                  exact_mod_cast (show k + (n - k) = n by omega)
                have hmul_eq : (k : ℝ) * (gM x + ε) + ((n - k : ℕ) : ℝ) * (gM x + ε) =
                    (n : ℝ) * (gM x + ε) := by rw [← add_mul, hkn]
                linarith [hsp, hih, hkl', hsum_sub, hmul_eq]
              · have hnk1 : 1 ≤ n - 1 := by omega
                have hsp : h' n (f^[s] x) ≤ h' 1 (f^[s] x) + h' (n - 1) (f^[s + 1] x) := by
                  have := hsubx s 1 (n - 1) le_rfl hnk1
                  rwa [show 1 + (n - 1) = n by omega] at this
                have hih := ih (n - 1) (by omega) hnk1 (s + 1)
                have hb0 : bN (f^[s] x) = M := by
                  simp [bN, Set.indicator_of_mem (show f^[s] x ∈ (EN N)ᶜ from hgood)]
                have h1bd : h' 1 (f^[s] x) ≤ gM x + ε + bN (f^[s] x) := by
                  rw [hb0]; linarith [hh'_nonpos 1 (f^[s] x), hgM_lo x]
                have hsum_eq : bN (f^[s] x) +
                    ∑ j ∈ Finset.range (n - 1), bN (f^[s + 1 + j] x) =
                    ∑ j ∈ Finset.range n, bN (f^[s + j] x) := by
                  have hr : n = (n - 1) + 1 := by omega
                  conv_rhs => rw [hr, Finset.sum_range_succ']
                  simp only [add_zero, add_comm (bN (f^[s] x))]
                  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by congr 2; omega
                have h1n : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
                  exact_mod_cast (show 1 + (n - 1) = n by omega)
                have hmul_eq : (gM x + ε) + ((n - 1 : ℕ) : ℝ) * (gM x + ε) =
                    (n : ℝ) * (gM x + ε) := by
                  calc (gM x + ε) + ((n - 1 : ℕ) : ℝ) * (gM x + ε)
                      = ((1 : ℝ) + ((n - 1 : ℕ) : ℝ)) * (gM x + ε) := by ring
                    _ = (n : ℝ) * (gM x + ε) := by rw [h1n]
                linarith [hsp, hih, h1bd, hsum_eq, hmul_eq]
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hpt : ∀ᵐ x ∂μ, h' n x ≤ (n : ℝ) * (gM x + ε) + M * (N : ℝ) +
            ∑ j ∈ Finset.range n, bN (f^[j] x) := by
          filter_upwards [hsub_all, hgM_inv] with x hsubx hgx
          simpa using hcore x hsubx hgx n hn 0
        have hI1 : Integrable (fun x ↦ (n : ℝ) * (gM x + ε) + M * (N : ℝ)) (μ.restrict A) :=
          (((hgM_int.add (integrable_const ε)).const_mul (n : ℝ)).add
            (integrable_const (M * (N : ℝ)))).integrableOn
        have hI2 : Integrable (fun x ↦ ∑ j ∈ Finset.range n, bN (f^[j] x)) (μ.restrict A) :=
          (integrable_finsetSum _ fun j _ ↦ integrable_comp_mp' (hf.iterate j) hbN_int).integrableOn
        have hI := integral_mono_ae (hh'_int n hn).integrableOn (hI1.add hI2)
          (hpt.filter_mono ae_restrict_le)
        have hsum_I : ∫ x in A, (∑ j ∈ Finset.range n, bN (f^[j] x)) ∂μ =
            (n : ℝ) * M * μ.real (A \ EN N) := by
          rw [integral_finsetSum _ fun j _ ↦
            (integrable_comp_mp' (hf.iterate j) hbN_int).integrableOn]
          have hterm : ∀ j, ∫ x in A, bN (f^[j] x) ∂μ = M * μ.real (A \ EN N) := fun j ↦ by
            rw [integral_comp_mp' (hmpA.iterate j) hbN_int.integrableOn.aestronglyMeasurable]
            simp only [bN]
            rw [setIntegral_indicator (hEN_m N).compl, setIntegral_const, smul_eq_mul, mul_comm]
            rfl
          simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hI1a : Integrable (fun x ↦ (n : ℝ) * (gM x + ε)) (μ.restrict A) :=
          ((hgM_int.add (integrable_const ε)).const_mul (n : ℝ)).integrableOn
        have hI1b : Integrable (fun _ : α ↦ M * (N : ℝ)) (μ.restrict A) :=
          (integrable_const (M * (N : ℝ))).integrableOn
        have hI_rhs : ∫ x in A, ((n : ℝ) * (gM x + ε) + M * (N : ℝ) +
              ∑ j ∈ Finset.range n, bN (f^[j] x)) ∂μ =
            (n : ℝ) * ((∫ x in A, gM x ∂μ) + μ.real A * ε) + μ.real A * (M * (N : ℝ)) +
              (n : ℝ) * M * μ.real (A \ EN N) := by
          rw [integral_add hI1 hI2, integral_add hI1a hI1b, integral_const_mul,
              integral_add hgM_int.integrableOn (integrable_const ε).integrableOn,
              setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hsum_I]
        replace hI := hI.trans_eq hI_rhs
        rw [div_le_iff₀ hn_pos]
        have : ((∫ x in A, gM x ∂μ) + ε * μ.real A + M * (N : ℝ) * μ.real A / (n : ℝ) +
            M * μ.real (A \ EN N)) * (n : ℝ) =
            (n : ℝ) * ((∫ x in A, gM x ∂μ) + μ.real A * ε) + μ.real A * (M * (N : ℝ)) +
            (n : ℝ) * M * μ.real (A \ EN N) := by
          field_simp [hn_pos.ne']
        linarith
      have hdiff_zero : Tendsto (fun N : ℕ ↦ μ.real (A \ EN N)) atTop (𝓝 0) := by
        have hanti : Antitone (fun N : ℕ ↦ A \ EN N) := fun N₁ N₂ hN x ⟨hxA, hxn⟩ ↦
          ⟨hxA, fun hx1 ↦ hxn (hEN_mono hN hx1)⟩
        have hmeas_t := tendsto_measure_iInter_atTop (μ := μ)
          (fun N ↦ (hA_m.diff (hEN_m N)).nullMeasurableSet) hanti
          ⟨0, measure_ne_top μ _⟩
        have hInter0 : μ (⋂ N : ℕ, A \ EN N) = 0 := by
          refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hEN_full)
          simp only [mem_iInter, Set.mem_sdiff, mem_iUnion] at hx ⊢
          rintro ⟨N, hN⟩; exact (hx N).2 hN
        rw [hInter0] at hmeas_t
        simpa [Measure.real, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_t
      have hLA_N : ∀ N : ℕ, 1 ≤ N →
          (⨅ k : {k : ℕ // 1 ≤ k}, (((∫ x in A, h' k.1 x ∂μ) / (k.1 : ℝ) : ℝ) : EReal)) ≤
            (((∫ x in A, gM x ∂μ) + ε * μ.real A + M * μ.real (A \ EN N) : ℝ) : EReal) := by
        intro N hN
        have hMN : Tendsto (fun n : ℕ ↦
            (∫ x in A, gM x ∂μ) + ε * μ.real A +
              M * (N : ℝ) * μ.real A / (n : ℝ) + M * μ.real (A \ EN N))
            atTop (𝓝 ((∫ x in A, gM x ∂μ) + ε * μ.real A + M * μ.real (A \ EN N))) := by
          have h0 : Tendsto (fun n : ℕ ↦ M * (N : ℝ) * μ.real A / (n : ℝ)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M * (N : ℝ) * μ.real A)).mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa using (tendsto_const_nhds.add h0).add tendsto_const_nhds
        exact le_of_tendsto_of_tendsto hfek (continuous_coe_real_ereal.tendsto _ |>.comp hMN)
          ((eventually_ge_atTop 1).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (hN_bound N hN n hn))
      have htN : Tendsto (fun N : ℕ ↦ (∫ x in A, gM x ∂μ) + ε * μ.real A + M * μ.real (A \ EN N))
          atTop (𝓝 ((∫ x in A, gM x ∂μ) + ε * μ.real A)) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := M)).mul hdiff_zero)
      exact ge_of_tendsto (continuous_coe_real_ereal.tendsto _ |>.comp htN)
        ((eventually_ge_atTop 1).mono fun N hN ↦ hLA_N N hN)
    refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    induction z with
    | bot => exact absurd hz not_lt_bot
    | top => exact le_top
    | coe u =>
      have hlt : ∫ x in A, gM x ∂μ < u := EReal.coe_lt_coe_iff.mp hz
      by_cases hμ0 : μ.real A = 0
      · have := hbound_eps 1 one_pos
        rw [hμ0, mul_zero, add_zero] at this
        exact this.trans (EReal.coe_le_coe_iff.mpr hlt.le)
      · have hμp : 0 < μ.real A := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
        have hεp : 0 < (u - ∫ x in A, gM x ∂μ) / μ.real A := div_pos (by linarith) hμp
        have := hbound_eps _ hεp
        have heq : (∫ x in A, gM x ∂μ) + (u - ∫ x in A, gM x ∂μ) / μ.real A * μ.real A = u := by
          field_simp [hμp.ne']; ring
        rwa [heq] at this
  -- Step 5: Finite-`L` conclusion on ANY measurable `f`-invariant set `A` with `L_A ≥ -C`.
  have hfinite_A : ∀ (A : Set α) (_hA_m : MeasurableSet A) (_hA_inv : f ⁻¹' A = A)
      (C : ℝ) (_hC : ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x in A, h' n x ∂μ),
      IntegrableOn (fun x ↦ (L_inf x).toReal) A μ ∧
      (∀ᵐ x ∂μ.restrict A, L_inf x ≠ ⊥ ∧ L_inf x = L_sup x) ∧
      (∫ x in A, (L_inf x).toReal ∂μ : ℝ) =
        sInf {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (∫ x in A, h' n x ∂μ) / (n : ℝ)} := by
    intro A hA_m hA_inv C hC
    let S : Set ℝ := {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (∫ x in A, h' n x ∂μ) / (n : ℝ)}
    have hS_ne : S.Nonempty := ⟨(∫ x in A, h' 1 x ∂μ) / (1 : ℕ), 1, le_rfl, rfl⟩
    have hS_bdd : BddBelow S := ⟨-C, by
      rintro r ⟨n, hn, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn_pos]; linarith [hC n hn]⟩
    have hL_ge : ((-C : ℝ) : EReal) ≤
        ⨅ k : {k : ℕ // 1 ≤ k}, (((∫ x in A, h' k.1 x ∂μ) / (k.1 : ℝ) : ℝ) : EReal) :=
      le_iInf fun ⟨k, hk⟩ ↦ EReal.coe_le_coe_iff.mpr (by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        rw [le_div_iff₀ hk_pos]; linarith [hC k hk])
    have hL_eq_sInf :
        (⨅ k : {k : ℕ // 1 ≤ k}, (((∫ x in A, h' k.1 x ∂μ) / (k.1 : ℝ) : ℝ) : EReal)) =
          ((sInf S : ℝ) : EReal) := by
      refine le_antisymm ?_ (le_iInf fun ⟨k, hk⟩ ↦
        EReal.coe_le_coe_iff.mpr (csInf_le hS_bdd ⟨k, hk, rfl⟩))
      refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      induction z with
      | bot => exact absurd hz not_lt_bot
      | top => exact le_top
      | coe u =>
        obtain ⟨r, ⟨k, hk, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne (EReal.coe_lt_coe_iff.mp hz)
        exact (iInf_le (fun j : {j : ℕ // 1 ≤ j} ↦
          (((∫ x in A, h' j.1 x ∂μ) / (j.1 : ℝ) : ℝ) : EReal)) ⟨k, hk⟩).trans
          (EReal.coe_le_coe_iff.mpr hr.le)
    -- Bound `∫⁻_A (-L_inf).toENNReal ≤ ENNReal.ofReal C` by MCT.
    have htrunc_le : ∀ m : ℕ, 1 ≤ m →
        ∫⁻ x in A, ENNReal.ofReal (-(max (L_inf x) ((-(m : ℝ) : ℝ) : EReal)).toReal) ∂μ ≤
          ENNReal.ofReal C := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      let gM : α → ℝ := fun x ↦ (max (L_inf x) ((-(m : ℝ) : ℝ) : EReal)).toReal
      have hgM_m : Measurable gM :=
        (measurable_ereal_toReal.comp (measurable_ereal_max_coe (-(m : ℝ)))).comp hLinf_m
      have hgM_hi : ∀ x, gM x ≤ 0 := fun x ↦ by
        dsimp [gM]; cases hz : L_inf x with
        | bot =>
          rw [max_eq_right bot_le, ← EReal.coe_natCast, ← EReal.coe_neg, EReal.toReal_coe]
          linarith
        | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
        | coe r =>
          have hr : r ≤ 0 := EReal.coe_le_coe_iff.mp (hz ▸ hLinf_nonpos x)
          have heq : max ((r : ℝ) : EReal) ((-(m : ℝ) : ℝ) : EReal) =
              ((max r (-(m : ℝ)) : ℝ) : EReal) := ereal_max_coe r (-(m : ℝ))
          change (max ((r : ℝ) : EReal) ((-(m : ℝ) : ℝ) : EReal)).toReal ≤ 0
          rw [heq, EReal.toReal_coe]; exact max_le hr (by linarith)
      have hgM_lo : ∀ x, -(m : ℝ) ≤ gM x := fun x ↦ by
        dsimp [gM]; cases hz : L_inf x with
        | bot =>
          rw [max_eq_right bot_le, ← EReal.coe_natCast, ← EReal.coe_neg, EReal.toReal_coe]
        | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
        | coe r =>
          have heq : max ((r : ℝ) : EReal) ((-(m : ℝ) : ℝ) : EReal) =
              ((max r (-(m : ℝ)) : ℝ) : EReal) := ereal_max_coe r (-(m : ℝ))
          change -(m : ℝ) ≤ (max ((r : ℝ) : EReal) ((-(m : ℝ) : ℝ) : EReal)).toReal
          rw [heq, EReal.toReal_coe]; exact le_max_right _ _
      have hgM_int : IntegrableOn gM A μ :=
        ((integrable_const (m : ℝ)).mono' hgM_m.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonpos (hgM_hi x)]; linarith [hgM_lo x])).integrableOn
      have hst := hL_ge.trans (hsteele A hA_m hA_inv (m : ℝ) hm_pos)
      have hI_ge : -C ≤ ∫ x in A, gM x ∂μ := EReal.coe_le_coe_iff.mp hst
      have hof := ofReal_integral_eq_lintegral_ofReal hgM_int.neg
        (Eventually.of_forall fun x ↦ neg_nonneg.mpr (hgM_hi x))
      rw [show (fun x ↦ ENNReal.ofReal (-(max (L_inf x) ((-(m : ℝ) : ℝ) : EReal)).toReal)) =
          fun x ↦ ENNReal.ofReal ((-gM) x) from rfl, ← hof]
      rw [show ∫ x in A, (-gM) x ∂μ = -∫ x in A, gM x ∂μ from integral_neg gM]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let negER : EReal → ℝ≥0∞ := fun z ↦ if z = ⊥ then ⊤ else ENNReal.ofReal (-z.toReal)
    have hsup_eq : ∀ x, negER (L_inf x) =
        ⨆ m : ℕ, ENNReal.ofReal (-(max (L_inf x) ((-(m + 1 : ℕ) : ℝ) : EReal)).toReal) := fun x ↦ by
      cases hz : L_inf x with
      | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
      | bot =>
        simp only [negER, ite_true]
        refine (eq_top_iff.mpr (le_of_forall_lt fun r hr ↦ ?_)).symm
        obtain ⟨m, hm⟩ := exists_nat_gt r.toReal
        have hlt : r < ENNReal.ofReal ((m + 1 : ℕ) : ℝ) := by
          rw [← ENNReal.ofReal_toReal hr.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; linarith)
        have hval : ENNReal.ofReal (-(max (⊥ : EReal) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal) =
            ENNReal.ofReal ((m + 1 : ℕ) : ℝ) := by
          rw [max_eq_right bot_le, EReal.toReal_coe, neg_neg]
        exact lt_of_lt_of_le hlt (hval ▸ le_iSup_of_le m le_rfl)
      | coe r =>
        have hr : r ≤ 0 := EReal.coe_le_coe_iff.mp (hz ▸ hLinf_nonpos x)
        simp only [negER, EReal.coe_ne_bot, ite_false, EReal.toReal_coe]
        refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
        · obtain ⟨m, hm⟩ := exists_nat_gt (-r)
          refine le_iSup_of_le m ?_
          have hmax : max ((r : ℝ) : EReal) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal) =
              ((r : ℝ) : EReal) :=
            by rw [ereal_max_coe, max_eq_left (by push_cast; linarith)]
          rw [hmax, EReal.toReal_coe]
        · have hmax := ereal_max_coe r (-((m + 1 : ℕ) : ℝ))
          rw [hmax, EReal.toReal_coe]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left r (-((m + 1 : ℕ) : ℝ))])
    have hmono_fn : Monotone fun m : ℕ ↦ fun x : α ↦
        ENNReal.ofReal (-(max (L_inf x) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal) := by
      intro m₁ m₂ hm x
      dsimp only
      have hle_c : (-((m₂ + 1 : ℕ) : ℝ)) ≤ (-((m₁ + 1 : ℕ) : ℝ)) :=
        neg_le_neg (Nat.cast_le.mpr (Nat.add_le_add_right hm 1))
      cases hz : L_inf x with
      | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
      | bot =>
        have hv1 : (max (⊥ : EReal) ((-((m₁ + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal =
            -((m₁ + 1 : ℕ) : ℝ) := by rw [max_eq_right bot_le, EReal.toReal_coe]
        have hv2 : (max (⊥ : EReal) ((-((m₂ + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal =
            -((m₂ + 1 : ℕ) : ℝ) := by rw [max_eq_right bot_le, EReal.toReal_coe]
        change ENNReal.ofReal (-(max (⊥ : EReal) ((-((m₁ + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal) ≤
          ENNReal.ofReal (-(max (⊥ : EReal) ((-((m₂ + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal)
        rw [hv1, hv2]; exact ENNReal.ofReal_le_ofReal (by linarith)
      | coe r =>
        have h1 : max ((r : ℝ) : EReal) ((-((m₁ + 1 : ℕ) : ℝ) : ℝ) : EReal) =
            ((max r (-((m₁ + 1 : ℕ) : ℝ)) : ℝ) : EReal) := ereal_max_coe _ _
        have h2 : max ((r : ℝ) : EReal) ((-((m₂ + 1 : ℕ) : ℝ) : ℝ) : EReal) =
            ((max r (-((m₂ + 1 : ℕ) : ℝ)) : ℝ) : EReal) := ereal_max_coe _ _
        change ENNReal.ofReal (-(max ((r : ℝ) : EReal) ((-((m₁ + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal)
          ≤ ENNReal.ofReal (-(max ((r : ℝ) : EReal) ((-((m₂ + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal)
        rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (by linarith [max_le_max_left r hle_c])
    have hlint_le : ∫⁻ x in A, negER (L_inf x) ∂μ ≤ ENNReal.ofReal C := by
      have hsup_fun : (fun x ↦ negER (L_inf x)) = fun x ↦
          ⨆ m : ℕ, ENNReal.ofReal (-(max (L_inf x) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal) :=
        funext hsup_eq
      let F : ℕ → α → ℝ≥0∞ := fun m x ↦
        ENNReal.ofReal (-(max (L_inf x) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal)
      have hF_m : ∀ m, Measurable (F m) := fun m ↦
        ENNReal.measurable_ofReal.comp ((measurable_ereal_toReal.comp
          (measurable_ereal_max_coe (-((m + 1 : ℕ) : ℝ)))).comp hLinf_m).neg
      have hsup_F : (fun x ↦ negER (L_inf x)) = fun x ↦ ⨆ m : ℕ, F m x := funext hsup_eq
      rw [hsup_F, lintegral_iSup hF_m hmono_fn]
      exact iSup_le fun m ↦ htrunc_le (m + 1) (by omega)
    have hfin_Linf : ∀ᵐ x ∂μ.restrict A, L_inf x ≠ ⊥ := by
      have hne_top : ∫⁻ x in A, negER (L_inf x) ∂μ ≠ ⊤ :=
        (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
      have hae_fin := ae_lt_top (by
        have heq : (fun x ↦ negER (L_inf x)) = fun x ↦
            ⨆ m : ℕ, ENNReal.ofReal (-(max (L_inf x) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal) :=
          funext hsup_eq
        rw [heq]
        exact Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp
          ((measurable_ereal_toReal.comp
            (measurable_ereal_max_coe (-((m + 1 : ℕ) : ℝ)))).comp hLinf_m).neg) hne_top
      exact hae_fin.mono fun x hx hbot ↦ by simp [negER, hbot] at hx
    have hLinf_int : IntegrableOn (fun x ↦ (L_inf x).toReal) A μ := by
      refine ⟨(measurable_ereal_toReal.comp hLinf_m).aestronglyMeasurable, ?_⟩
      have heq : (fun x ↦ ‖(L_inf x).toReal‖ₑ) =ᵐ[μ.restrict A] fun x ↦ negER (L_inf x) :=
        hfin_Linf.mono fun x hx ↦ by
          have hnp : (L_inf x).toReal ≤ 0 := by
            cases hz : L_inf x with
            | bot => exact absurd hz hx
            | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
            | coe r => simpa using EReal.coe_le_coe_iff.mp (hz ▸ hLinf_nonpos x)
          simp only [negER, hx, ite_false, Real.enorm_eq_ofReal_abs, abs_of_nonpos hnp]
      exact (lintegral_congr_ae heq).trans_lt (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)
    have hLsup_int : IntegrableOn (fun x ↦ (L_sup x).toReal) A μ := by
      refine hLinf_int.neg.mono' (measurable_ereal_toReal.comp hLsup_m).aestronglyMeasurable ?_
      filter_upwards [hfin_Linf] with x hx
      have h1 : (L_inf x).toReal ≤ (L_sup x).toReal := by
        cases hli : L_inf x with
        | bot => exact absurd hli hx
        | top => exact absurd (hli ▸ hLinf_nonpos x) (by simp)
        | coe r₁ =>
          cases hls : L_sup x with
          | bot =>
            have hll : L_inf x ≤ L_sup x :=
              Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
            rw [hli, hls] at hll; exact absurd hll (by simp)
          | top => exact absurd (hls ▸ hLsup_nonpos x) (by simp)
          | coe r₂ =>
            have hll : L_inf x ≤ L_sup x :=
              Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
            rw [hli, hls] at hll; exact EReal.coe_le_coe_iff.mp hll
      have h2 : (L_sup x).toReal ≤ 0 := by
        cases hls : L_sup x with
        | bot => simp
        | top => exact absurd (hls ▸ hLsup_nonpos x) (by simp)
        | coe r => simpa using EReal.coe_le_coe_iff.mp (hls ▸ hLsup_nonpos x)
      rw [Real.norm_eq_abs, abs_of_nonpos h2]
      change -(L_sup x).toReal ≤ -(L_inf x).toReal; linarith
    -- `sInf S ≤ ∫_A L_inf.toReal` by DCT on `gM → L_inf.toReal`!
    have hsInf_le : sInf S ≤ ∫ x in A, (L_inf x).toReal ∂μ := by
      have ht : Tendsto (fun m : ℕ ↦
          ∫ x in A, (max (L_inf x) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal ∂μ)
          atTop (𝓝 (∫ x in A, (L_inf x).toReal ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ |(L_inf x).toReal|)
          (fun m ↦ ((measurable_ereal_toReal.comp
            (measurable_ereal_max_coe (-((m + 1 : ℕ) : ℝ)))).comp hLinf_m).aestronglyMeasurable)
          hLinf_int.abs (fun m ↦ hfin_Linf.mono fun x hx ↦ by
            cases hz : L_inf x with
            | bot => exact absurd hz hx
            | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
            | coe r =>
              have hr : r ≤ 0 := EReal.coe_le_coe_iff.mp (hz ▸ hLinf_nonpos x)
              have hm0 : -((m + 1 : ℕ) : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
              rw [ereal_max_coe r (-((m + 1 : ℕ) : ℝ)), EReal.toReal_coe,
                  EReal.toReal_coe, Real.norm_eq_abs,
                  abs_of_nonpos (max_le hr hm0), abs_of_nonpos hr]
              linarith [le_max_left r (-((m + 1 : ℕ) : ℝ))])
          (hfin_Linf.mono fun x hx ↦ by
            cases hz : L_inf x with
            | bot => exact absurd hz hx
            | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
            | coe r =>
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [eventually_ge_atTop (Nat.ceil (-r))] with m hm
              have hle : -((m + 1 : ℕ) : ℝ) ≤ r := by
                have := (Nat.le_ceil (-r)).trans (Nat.cast_le.mpr hm)
                push_cast; linarith
              rw [show max ((r : ℝ) : EReal) ((-((m + 1 : ℕ) : ℝ) : ℝ) : EReal) = ((r : ℝ) : EReal)
                by rw [ereal_max_coe, max_eq_left hle], EReal.toReal_coe])
      exact ge_of_tendsto ht (Eventually.of_forall fun m ↦ by
        have := hL_eq_sInf ▸ hsteele A hA_m hA_inv ((m + 1 : ℕ) : ℝ) (by positivity)
        exact EReal.coe_le_coe_iff.mp this)
    -- `∫_A L_sup.toReal ≤ sInf S` from `hupper_set`!
    have hLsup_le_sInf : ∫ x in A, (L_sup x).toReal ∂μ ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro r ⟨m, hm, rfl⟩
      obtain ⟨ψ, hψ_int, _, hψ_ge, hψ_I⟩ := hupper_set A hA_m hA_inv m hm
      calc ∫ x in A, (L_sup x).toReal ∂μ
          ≤ ∫ x in A, ψ x ∂μ := integral_mono_ae hLsup_int hψ_int.integrableOn
            (by
              filter_upwards [hfin_Linf, hψ_ge.filter_mono ae_restrict_le] with x hnb hx
              cases hls : L_sup x with
              | bot =>
                have hli_le : L_inf x ≤ ⊥ := hls ▸ (Filter.liminf_le_limsup : L_inf x ≤ L_sup x)
                exact absurd (le_antisymm hli_le bot_le) hnb
              | top => exact absurd (hls ▸ hLsup_nonpos x) (by simp)
              | coe r' =>
                rw [hls] at hx; exact EReal.coe_le_coe_iff.mp hx)
        _ = (∫ x in A, h' m x ∂μ) / (m : ℝ) := hψ_I
    have hpt_le : ∀ᵐ x ∂μ.restrict A, (L_inf x).toReal ≤ (L_sup x).toReal :=
      hfin_Linf.mono fun x hx ↦ by
        cases hli : L_inf x with
        | bot => exact absurd hli hx
        | top => exact absurd (hli ▸ hLinf_nonpos x) (by simp)
        | coe r₁ =>
          cases hls : L_sup x with
          | bot =>
            have hll : L_inf x ≤ L_sup x :=
              Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
            rw [hli, hls] at hll; exact absurd hll (by simp)
          | top => exact absurd (hls ▸ hLsup_nonpos x) (by simp)
          | coe r₂ =>
            have hll : L_inf x ≤ L_sup x :=
              Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
            rw [hli, hls] at hll; exact EReal.coe_le_coe_iff.mp hll
    have hI_le : ∫ x in A, (L_inf x).toReal ∂μ ≤ ∫ x in A, (L_sup x).toReal ∂μ :=
      integral_mono_ae hLinf_int hLsup_int hpt_le
    have hI_eq : ∫ x in A, (L_inf x).toReal ∂μ = ∫ x in A, (L_sup x).toReal ∂μ :=
      le_antisymm hI_le (hLsup_le_sInf.trans hsInf_le)
    have hdiff0 : (fun x ↦ (L_sup x).toReal - (L_inf x).toReal) =ᵐ[μ.restrict A] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hpt_le.mono fun _ h ↦ sub_nonneg.mpr h)
        (hLsup_int.sub hLinf_int)).mp (by rw [integral_sub hLsup_int hLinf_int, hI_eq, sub_self])
    have heq_ae : ∀ᵐ x ∂μ.restrict A, L_inf x ≠ ⊥ ∧ L_inf x = L_sup x := by
      filter_upwards [hfin_Linf, hdiff0] with x hx hd
      refine ⟨hx, ?_⟩
      have hre : (L_sup x).toReal = (L_inf x).toReal := sub_eq_zero.mp hd
      cases hli : L_inf x with
      | bot => exact absurd hli hx
      | top => exact absurd (hli ▸ hLinf_nonpos x) (by simp)
      | coe r₁ =>
        cases hls : L_sup x with
        | bot =>
          have hll : L_inf x ≤ L_sup x :=
            Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
          rw [hli, hls] at hll; exact absurd hll (by simp)
        | top => exact absurd (hls ▸ hLsup_nonpos x) (by simp)
        | coe r₂ =>
          rw [hli, hls, EReal.toReal_coe, EReal.toReal_coe] at hre
          rw [hre]
    exact ⟨hLinf_int, heq_ae, le_antisymm (hI_le.trans hLsup_le_sInf) hsInf_le⟩
  -- Step 6: Conclude `L_inf =ᵐ[μ] L_sup` globally via invariant sets `AK'`.
  have hglobal_eq : ∀ᵐ x ∂μ, L_inf x = L_sup x := by
    have hK_eq : ∀ K : ℕ, ∀ᵐ x ∂μ, ((-(K : ℝ) : ℝ) : EReal) < L_sup x → L_inf x = L_sup x := by
      intro K
      let B : Set α := {x | ((-(K : ℝ) : ℝ) : EReal) < L_sup x}
      have hLsup_all : ∀ᵐ x ∂μ, ∀ k : ℕ, L_sup (f^[k] x) = L_sup x :=
        ae_all_iff.mpr fun k ↦ by
          induction k with
          | zero => exact Eventually.of_forall fun _ ↦ rfl
          | succ k ih =>
            have hs := (hf.iterate k).quasiMeasurePreserving.ae_eq_comp hLsup_inv
            filter_upwards [ih, hs] with x hx1 hx2
            rw [Function.iterate_succ_apply']; exact hx2.trans hx1
      let AK' : Set α := {x | ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ((-(K : ℝ) : ℝ) : EReal) < L_sup (f^[k] x)}
      have hAK'_m : MeasurableSet AK' := by
        have : AK' = ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), f^[k] ⁻¹' B := by ext x; simp [AK', B]
        rw [this]
        exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
          MeasurableSet.iInter fun _ ↦
            (measurableSet_lt measurable_const hLsup_m).preimage (hf.measurable.iterate k)
      have hAK'_inv : f ⁻¹' AK' = AK' := by
        ext x; simp only [AK', mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨N, hN⟩; refine ⟨N + 1, fun k hk ↦ ?_⟩
          have h1 := hN (k - 1) (by omega)
          rwa [show f^[k - 1] (f x) = f^[k] x by
            rw [← Function.iterate_succ_apply f (k - 1) x, Nat.succ_eq_add_one,
                Nat.sub_add_cancel (by omega)]] at h1
        · rintro ⟨N, hN⟩; refine ⟨N, fun k hk ↦ ?_⟩
          have h1 := hN (k + 1) (by omega)
          rwa [Function.iterate_succ_apply f k x] at h1
      have hAK'_eq_B : AK' =ᵐ[μ] B := by
        filter_upwards [hLsup_all] with x hx
        simp only [AK', B, mem_ofPred_eq, eq_iff_iff]
        exact ⟨fun ⟨N, hN⟩ ↦ by simpa [hx N] using hN N le_rfl,
          fun h ↦ ⟨0, fun k _ ↦ by rwa [hx k]⟩⟩
      have hCK : ∀ n : ℕ, 1 ≤ n → -((K : ℝ) * μ.real AK') * (n : ℝ) ≤ ∫ x in AK', h' n x ∂μ := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        obtain ⟨ψ, hψ_int, _, hψ_ge, hψ_I⟩ := hupper_set AK' hAK'_m hAK'_inv n hn
        have hψ_lb : ∀ᵐ x ∂μ.restrict AK', -(K : ℝ) ≤ ψ x := by
          filter_upwards [(hψ_ge.filter_mono ae_restrict_le),
            (hAK'_eq_B.filter_mono ae_restrict_le), ae_restrict_mem hAK'_m] with x hge hxb hxA
          have hxB : ((-(K : ℝ) : ℝ) : EReal) < L_sup x := by
            have : x ∈ B := hxb.mp hxA; exact this
          exact EReal.coe_le_coe_iff.mp (hxB.le.trans hge)
        have hI_lb : -(K : ℝ) * μ.real AK' ≤ ∫ x in AK', ψ x ∂μ := by
          have := integral_mono_ae (integrable_const (-(K : ℝ))).integrableOn
            hψ_int.integrableOn hψ_lb
          rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
        rw [hψ_I, le_div_iff₀ hn_pos] at hI_lb
        linarith
      obtain ⟨_, heq_AK', _⟩ := hfinite_A AK' hAK'_m hAK'_inv ((K : ℝ) * μ.real AK') hCK
      have heq' : ∀ᵐ x ∂μ, x ∈ AK' → L_inf x = L_sup x :=
        (ae_restrict_iff' hAK'_m).mp (heq_AK'.mono fun _ h ↦ h.2)
      filter_upwards [heq', hAK'_eq_B] with x hx hxb hxB
      exact hx (hxb.mpr hxB)
    have hallK : ∀ᵐ x ∂μ, ∀ K : ℕ, ((-(K : ℝ) : ℝ) : EReal) < L_sup x → L_inf x = L_sup x :=
      ae_all_iff.mpr hK_eq
    filter_upwards [hallK] with x hx
    cases hls : L_sup x with
    | bot =>
      have hll := Filter.liminf_le_limsup (f := atTop)
        (u := fun n : ℕ ↦ ((h' n x / (n : ℝ) : ℝ) : EReal))
        (by isBoundedDefault) (by isBoundedDefault)
      exact le_antisymm (hls ▸ hll) bot_le
    | top => exact absurd (hls ▸ hLsup_nonpos x) (by simp)
    | coe r =>
      obtain ⟨K, hK⟩ := exists_nat_gt (-r)
      exact (hx K (by rw [hls, EReal.coe_lt_coe_iff]; linarith)).trans hls
  refine ⟨L_inf, hLinf_m, hLinf_nonpos, hLinf_inv, ?_, ?_⟩
  · filter_upwards [hglobal_eq, hh'_orbit_eq] with x heq horb
    have ht : Tendsto (fun n : ℕ ↦ ((h' n x / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 (L_inf x)) :=
      tendsto_of_liminf_eq_limsup rfl heq.symm
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [horb n hn]
  · rintro ⟨C, hC⟩
    have hC' : ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x in univ, h' n x ∂μ := fun n hn ↦ by
      rw [Measure.restrict_univ, ← integral_congr_ae (hh'_eq n hn)]
      exact hC n hn
    obtain ⟨hInt₀, hfin_eq, hI_sInf⟩ := hfinite_A univ MeasurableSet.univ rfl C hC'
    have hInt : Integrable (fun x ↦ (L_inf x).toReal) μ := integrableOn_univ.mp hInt₀
    simp only [Measure.restrict_univ] at hfin_eq hI_sInf
    have hae_real : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ h n x / (n : ℝ)) atTop (𝓝 (L_inf x).toReal) := by
      filter_upwards [hfin_eq, hh'_orbit_eq] with x ⟨hnb, heq⟩ horb
      have hnt : L_inf x ≠ ⊤ := fun ht ↦ absurd (ht ▸ hLinf_nonpos x) (by simp)
      have ht_er : Tendsto (fun n : ℕ ↦ ((h' n x / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 (L_inf x)) :=
        tendsto_of_liminf_eq_limsup rfl heq.symm
      have ht_r : Tendsto (fun n : ℕ ↦ h' n x / (n : ℝ)) atTop (𝓝 (L_inf x).toReal) := by
        simpa [Function.comp_def] using (EReal.tendsto_toReal hnt hnb).comp ht_er
      refine ht_r.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [horb n hn]
    have ht_int : Tendsto (fun n : ℕ ↦ (∫ x, h n x ∂μ) / (n : ℝ)) atTop
        (𝓝 (∫ x, (L_inf x).toReal ∂μ)) := by
      have hsub_I : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
          ∫ x, h' (m + n) x ∂μ ≤ (∫ x, h' m x ∂μ) + (∫ x, h' n x ∂μ) := fun m n hm hn ↦
        calc ∫ x, h' (m + n) x ∂μ
            ≤ ∫ x, (h' m x + h' n (f^[m] x)) ∂μ :=
              integral_mono_ae (hh'_int (m + n) (by omega))
                ((hh'_int m hm).add (integrable_comp_mp' (hf.iterate m) (hh'_int n hn)))
                (hh'_sub_ae m n hm hn)
          _ = (∫ x, h' m x ∂μ) + ∫ x, h' n (f^[m] x) ∂μ :=
              integral_add (hh'_int m hm) (integrable_comp_mp' (hf.iterate m) (hh'_int n hn))
          _ = (∫ x, h' m x ∂μ) + ∫ x, h' n x ∂μ := by
              rw [integral_comp_mp' (hf.iterate m) (hh'_int n hn).aestronglyMeasurable]
      have hfek := fekete_subadditive_tendsto (a := fun n ↦ ∫ x, h' n x ∂μ) hsub_I
        ⟨C, fun n hn ↦ by rw [← integral_congr_ae (hh'_eq n hn)]; exact hC n hn⟩
      rw [← hI_sInf] at hfek
      refine hfek.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [integral_congr_ae (hh'_eq n hn)]
    -- `L¹` convergence via Scheffé's lemma for nonpositive sequences!
    have hL1 : Tendsto (fun n : ℕ ↦ ∫ x, |h n x / (n : ℝ) - (L_inf x).toReal| ∂μ) atTop (𝓝 0) := by
      let u : α → ℝ := fun x ↦ -(L_inf x).toReal
      let un : ℕ → α → ℝ := fun n x ↦ -(h n x / (n : ℝ))
      have hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x := (hfin_eq.mono fun x ⟨hnb, _⟩ ↦ by
        dsimp [u]
        cases hz : L_inf x with
        | bot => exact absurd hz hnb
        | top => exact absurd (hz ▸ hLinf_nonpos x) (by simp)
        | coe r => simpa using EReal.coe_le_coe_iff.mp (hz ▸ hLinf_nonpos x))
      have hun_nn : ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂μ, 0 ≤ un n x := fun n hn ↦
        (hh_nonpos n hn).mono fun x hx ↦
          neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg n))
      have hpos_int : Tendsto (fun n : ℕ ↦ ∫ x, max (u x - un n x) 0 ∂μ) atTop (𝓝 0) := by
        have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ max (u x - un n x) 0) μ := fun n ↦ by
          by_cases hn : 1 ≤ n
          · exact (hInt.aestronglyMeasurable.neg.sub
              ((hh_int n hn).div_const (n : ℝ)).aestronglyMeasurable.neg).sup
              (aestronglyMeasurable_const (b := (0 : ℝ)))
          · have hn0 : n = 0 := by omega
            subst hn0
            refine (hInt.aestronglyMeasurable.neg.sup
              (aestronglyMeasurable_const (b := (0 : ℝ)))).congr ?_
            exact Eventually.of_forall fun x ↦ by simp [u, un]
        have h := tendsto_integral_of_dominated_convergence (fun x ↦ |u x|) hmeas hInt.neg.abs
          (fun n ↦ by
            by_cases hn : 1 ≤ n
            · filter_upwards [hu_nn, hun_nn n hn] with x hu0 hun0
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (u x - un n x) 0),
                  abs_of_nonneg hu0]
              exact max_le (by linarith) hu0
            · have hn0 : n = 0 := by omega
              subst hn0
              filter_upwards [hu_nn] with x hu0
              simp only [un, Nat.cast_zero, div_zero, neg_zero, sub_zero, Real.norm_eq_abs,
                max_eq_left hu0, abs_of_nonneg hu0, le_refl])
          (hae_real.mono fun x hx ↦ by
            have hs : Tendsto (fun n ↦ u x - un n x) atTop (𝓝 (0 : ℝ)) := by
              have := hx.neg; simpa [u, un] using (tendsto_const_nhds (x := u x)).sub this
            simpa [Function.comp_def] using
              ((continuous_id (X := ℝ)).sup (continuous_const (y := (0 : ℝ)))).tendsto 0 |>.comp hs)
        rw [show (∫ _a : α, (0 : ℝ) ∂μ) = 0 from by simp] at h
        exact h
      have hcomb : Tendsto (fun n : ℕ ↦
          2 * (∫ x, max (u x - un n x) 0 ∂μ) + (∫ x, un n x ∂μ) - (∫ x, u x ∂μ))
          atTop (𝓝 0) := by
        have hun_t : Tendsto (fun n : ℕ ↦ ∫ x, un n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
          have h1 : Tendsto (fun n : ℕ ↦ -((∫ x, h n x ∂μ) / (n : ℝ))) atTop (𝓝 (∫ x, u x ∂μ)) :=
            by simpa [u, integral_neg] using ht_int.neg
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n _
          dsimp [un]; rw [integral_neg, integral_div]
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hpos_int).add hun_t |>.sub
          (tendsto_const_nhds (x := ∫ x, u x ∂μ))
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hun_i : Integrable (un n) μ := ((hh_int n hn).div_const (n : ℝ)).neg
      have hpos_i : Integrable (fun x ↦ max (u x - un n x) 0) μ :=
        (hInt.neg.sub hun_i).sup (integrable_zero _ _ _)
      have hpt : ∀ x, |h n x / (n : ℝ) - (L_inf x).toReal| =
          2 * max (u x - un n x) 0 + un n x - u x := fun x ↦ by
        have heq : h n x / (n : ℝ) - (L_inf x).toReal = u x - un n x := by dsimp [u, un]; ring
        rw [heq]
        rcases le_total 0 (u x - un n x) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      simp_rw [hpt]
      have h1 : Integrable (fun x ↦ 2 * max (u x - un n x) 0 + un n x) μ :=
        (hpos_i.const_mul 2).add hun_i
      have h2 : Integrable u μ := hInt.neg
      rw [integral_sub h1 h2, integral_add (hpos_i.const_mul 2) hun_i, integral_const_mul]
    exact ⟨hInt, hae_real, hL1, ht_int⟩

/-- **Kingman's Subadditive Ergodic Theorem (1968, general integrable cocycle)**:
for ANY `[MeasurableSpace α]`, `[IsFiniteMeasure μ]`, `MeasurePreserving f μ μ`, and ANY
integrable a.e.-subadditive cocycle `g : ℕ → α → ℝ` (`g (m + n) x ≤ g m x + g n (f^[m] x)` a.e.
for all `m, n ≥ 1`), produces a measurable `f`-invariant `gStar : α → EReal` (with `gStar < ⊤`
everywhere) such that `(g n x / n : EReal) → gStar x` a.e.
Whenever `∃ C, ∀ n ≥ 1, -C * n ≤ ∫ g n`, `gStar.toReal` is integrable, `g n x / n → gStar.toReal`
both a.e. and in `L¹(μ)`, and `(∫ g n) / n → ∫ gStar.toReal`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Kingman's subadditive ergodic theorem)"]
theorem kingman_subadditive_ergodic [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : ℕ → α → ℝ}
    (hg_int : ∀ n : ℕ, 1 ≤ n → Integrable (g n) μ)
    (hg_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (f^[m] x)) :
    ∃ gStar : α → EReal,
      Measurable gStar ∧
      (∀ x, gStar x ≠ ⊤) ∧
      (gStar ∘ f =ᵐ[μ] gStar) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ ((g n x / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 (gStar x))) ∧
      ((∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, g n x ∂μ) →
        Integrable (fun x ↦ (gStar x).toReal) μ ∧
        (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / (n : ℝ)) atTop (𝓝 (gStar x).toReal)) ∧
        Tendsto (fun n : ℕ ↦ ∫ x, |g n x / (n : ℝ) - (gStar x).toReal| ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (∫ x, g n x ∂μ) / (n : ℝ)) atTop (𝓝 (∫ x, (gStar x).toReal ∂μ))) := by
  let h : ℕ → α → ℝ := fun n x ↦ g n x - birkhoffSum f (g 1) n x
  have hsum_int : ∀ n : ℕ, Integrable (birkhoffSum f (g 1) n) μ := fun n ↦
    (integrable_finsetSum (Finset.range n) fun k _ ↦
      integrable_comp_mp' (hf.iterate k) (hg_int 1 le_rfl)).congr
      (Eventually.of_forall fun x ↦ by simp [birkhoffSum])
  have hh_int : ∀ n : ℕ, 1 ≤ n → Integrable (h n) μ := fun n hn ↦
    (hg_int n hn).sub (hsum_int n)
  have hh_nonpos : ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂μ, h n x ≤ 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => exact Eventually.of_forall fun x ↦ by simp [h, birkhoffSum_one_apply]
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hsp := hg_sub (k + 1) 1 hk1 le_rfl
      filter_upwards [ih hk1, hsp] with x hix hsx
      have hsum_sp : birkhoffSum f (g 1) (k + 1 + 1) x =
          birkhoffSum f (g 1) (k + 1) x + g 1 (f^[k + 1] x) :=
        birkhoffSum_succ_apply f (g 1) (k + 1) x
      simp only [h] at hix ⊢; linarith
  have hh_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ᵐ x ∂μ, h (m + n) x ≤ h m x + h n (f^[m] x) := by
    intro m n hm hn
    filter_upwards [hg_sub m n hm hn] with x hx
    have hsum_sp : birkhoffSum f (g 1) (m + n) x =
        birkhoffSum f (g 1) m x + birkhoffSum f (g 1) n (f^[m] x) :=
      birkhoffSum_add_right_apply f (g 1) m n x
    simp only [h]; linarith
  obtain ⟨hStar, hhS_m, hhS_np, hhS_inv, hhS_ae, hhS_fin⟩ :=
    kingman_nonpos_subadditive_ergodic hf hh_int hh_nonpos hh_sub
  obtain ⟨bStar, hbS_int, hbS_inv, hbS_ae, hbS_l1, hbS_I⟩ :=
    birkhoff_ergodic_pointwise_and_l1 hf (hg_int 1 le_rfl)
  let b' : α → ℝ := hbS_int.aestronglyMeasurable.mk bStar
  have hb'_m : Measurable b' := hbS_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hb'_eq : bStar =ᵐ[μ] b' := hbS_int.aestronglyMeasurable.ae_eq_mk
  let gStar : α → EReal := fun x ↦ hStar x + (b' x : EReal)
  have hgS_m : Measurable gStar := by
    refine Measurable.add hhS_m (continuous_coe_real_ereal.measurable.comp hb'_m)
  have hgS_ne_top : ∀ x, gStar x ≠ ⊤ := fun x ht ↦ by
    cases hz : hStar x with
    | bot => simp [gStar, hz] at ht
    | top => exact absurd (hz ▸ hhS_np x) (by simp)
    | coe r => simp [gStar, hz, ← EReal.coe_add] at ht
  have hgS_inv : gStar ∘ f =ᵐ[μ] gStar := by
    filter_upwards [hhS_inv, hbS_inv, hb'_eq,
      hf.quasiMeasurePreserving.ae_eq_comp hb'_eq] with x hh hb h1 h2
    simp only [gStar, Function.comp_apply] at hh hb h2 ⊢
    rw [hh, ← h2, hb, h1]
  have hsum_eq : ∀ n : ℕ, ∀ x, (g n x / (n : ℝ)) =
      h n x / (n : ℝ) + birkhoffAverage ℝ f (g 1) n x := fun n x ↦ by
    simp only [h, birkhoffAverage, smul_eq_mul, sub_div, inv_mul_eq_div]; ring
  have hadd_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ ((g n x / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (gStar x)) := by
    filter_upwards [hhS_ae, hbS_ae, hb'_eq] with x h1 h2 h3
    have h2' : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ f (g 1) n x) atTop (𝓝 (b' x)) := by
      rwa [← h3]
    have hsum_t : Tendsto (fun n : ℕ ↦
        ((h n x / (n : ℝ) + birkhoffAverage ℝ f (g 1) n x : ℝ) : EReal))
        atTop (𝓝 (hStar x + ((b' x : ℝ) : EReal))) :=
      ereal_tendsto_add_coe h1 h2'
    exact hsum_t.congr fun n ↦ by rw [hsum_eq n x]
  refine ⟨gStar, hgS_m, hgS_ne_top, hgS_inv, hadd_ae, ?_⟩
  rintro ⟨C, hC⟩
  have hC_h : ∃ C' : ℝ, ∀ n : ℕ, 1 ≤ n → -C' * (n : ℝ) ≤ ∫ x, h n x ∂μ := by
    refine ⟨C + |∫ x, g 1 x ∂μ|, fun n hn ↦ ?_⟩
    have hsum_I : ∫ x, birkhoffSum f (g 1) n x ∂μ = (n : ℝ) * ∫ x, g 1 x ∂μ := by
      have heq : (fun x ↦ birkhoffSum f (g 1) n x) =
          fun x ↦ ∑ k ∈ Finset.range n, g 1 (f^[k] x) := rfl
      rw [heq, integral_finsetSum _ fun k _ ↦ integrable_comp_mp' (hf.iterate k) (hg_int 1 le_rfl)]
      have hterm : ∀ k, ∫ x, g 1 (f^[k] x) ∂μ = ∫ x, g 1 x ∂μ := fun k ↦
        integral_comp_mp' (hf.iterate k) (hg_int 1 le_rfl).aestronglyMeasurable
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hI : ∫ x, h n x ∂μ = (∫ x, g n x ∂μ) - (n : ℝ) * ∫ x, g 1 x ∂μ := by
      dsimp [h]; rw [integral_sub (hg_int n hn) (hsum_int n), hsum_I]
    rw [hI]; nlinarith [hC n hn, le_abs_self (∫ x, g 1 x ∂μ), Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hh_int_lim, hh_ae_r, hh_l1, hh_I_t⟩ := hhS_fin hC_h
  have htoReal_eq : ∀ᵐ x ∂μ, (gStar x).toReal = (hStar x).toReal + b' x := by
    filter_upwards [hh_ae_r, hadd_ae, hbS_ae, hb'_eq] with x hh hg hb h3
    have hlim_r : Tendsto (fun n : ℕ ↦ g n x / (n : ℝ)) atTop (𝓝 ((hStar x).toReal + b' x)) := by
      have h2 := h3 ▸ hb
      exact (hh.add h2).congr fun n ↦ (hsum_eq n x).symm
    have hlim_er : Tendsto (fun n : ℕ ↦ ((g n x / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 (((hStar x).toReal + b' x : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hlim_r
    have heq := tendsto_nhds_unique hg hlim_er
    rw [heq, EReal.toReal_coe]
  have hb'_int : Integrable b' μ := hbS_int.congr hb'_eq
  have hgS_int : Integrable (fun x ↦ (gStar x).toReal) μ :=
    (hh_int_lim.add hb'_int).congr (htoReal_eq.mono fun _ h ↦ h.symm)
  have hgS_ae_r : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / (n : ℝ)) atTop (𝓝 (gStar x).toReal) := by
    filter_upwards [hh_ae_r, hbS_ae, hb'_eq, htoReal_eq] with x hh hb h3 htr
    rw [htr, ← h3]
    exact (hh.add hb).congr fun n ↦ (hsum_eq n x).symm
  have hgS_l1 : Tendsto (fun n : ℕ ↦ ∫ x, |g n x / (n : ℝ) - (gStar x).toReal| ∂μ) atTop (𝓝 0) := by
    have hsum_t : Tendsto (fun n : ℕ ↦
        (∫ x, |h n x / (n : ℝ) - (hStar x).toReal| ∂μ) +
        (∫ x, |birkhoffAverage ℝ f (g 1) n x - bStar x| ∂μ)) atTop (𝓝 0) := by
      simpa using hh_l1.add hbS_l1
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsum_t
    by_cases hn : 1 ≤ n
    · have h1i : Integrable (fun x ↦ |h n x / (n : ℝ) - (hStar x).toReal|) μ :=
        (((hh_int n hn).div_const (n : ℝ)).sub hh_int_lim).abs
      have h2i : Integrable (fun x ↦ |birkhoffAverage ℝ f (g 1) n x - bStar x|) μ := by
        have hAi : Integrable (birkhoffAverage ℝ f (g 1) n) μ :=
          (hsum_int n).const_mul (n : ℝ)⁻¹
        exact (hAi.sub hbS_int).abs
      have hg_i : Integrable (fun x ↦ |g n x / (n : ℝ) - (gStar x).toReal|) μ :=
        (((hg_int n hn).div_const (n : ℝ)).sub hgS_int).abs
      calc ∫ x, |g n x / (n : ℝ) - (gStar x).toReal| ∂μ
          ≤ ∫ x, (|h n x / (n : ℝ) - (hStar x).toReal| +
              |birkhoffAverage ℝ f (g 1) n x - bStar x|) ∂μ :=
            integral_mono_ae hg_i (h1i.add h2i) (by
              filter_upwards [htoReal_eq, hb'_eq] with x htr hbe
              rw [hsum_eq n x, htr, ← hbe]
              have : h n x / (n : ℝ) + birkhoffAverage ℝ f (g 1) n x -
                  ((hStar x).toReal + bStar x) =
                  (h n x / (n : ℝ) - (hStar x).toReal) +
                  (birkhoffAverage ℝ f (g 1) n x - bStar x) := by ring
              rw [this]; exact abs_add_le _ _)
        _ = (∫ x, |h n x / (n : ℝ) - (hStar x).toReal| ∂μ) +
              (∫ x, |birkhoffAverage ℝ f (g 1) n x - bStar x| ∂μ) := integral_add h1i h2i
    · have hn0 : n = 0 := by omega
      subst hn0
      simp only [Nat.cast_zero, div_zero, zero_sub, abs_neg, birkhoffAverage,
        inv_zero, zero_smul]
      calc ∫ x, |(gStar x).toReal| ∂μ
          ≤ ∫ x, (|(hStar x).toReal| + |bStar x|) ∂μ :=
            integral_mono_ae hgS_int.abs (hh_int_lim.abs.add hbS_int.abs) (by
              filter_upwards [htoReal_eq, hb'_eq] with x htr hbe
              rw [htr, ← hbe]; exact abs_add_le _ _)
        _ = (∫ x, |(hStar x).toReal| ∂μ) + ∫ x, |bStar x| ∂μ :=
            integral_add hh_int_lim.abs hbS_int.abs
  have hgS_I_t : Tendsto (fun n : ℕ ↦ (∫ x, g n x ∂μ) / (n : ℝ)) atTop
      (𝓝 (∫ x, (gStar x).toReal ∂μ)) := by
    have hbI : ∫ x, b' x ∂μ = ∫ x, g 1 x ∂μ := by
      rw [← integral_congr_ae hb'_eq]
      simpa [Measure.restrict_univ] using hbS_I univ MeasurableSet.univ rfl
    have hlim_eq : ∫ x, (gStar x).toReal ∂μ = (∫ x, (hStar x).toReal ∂μ) + ∫ x, g 1 x ∂μ := by
      rw [integral_congr_ae htoReal_eq, integral_add hh_int_lim hb'_int, hbI]
    rw [hlim_eq]
    have ht := hh_I_t.add (tendsto_const_nhds (x := ∫ x, g 1 x ∂μ))
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_I : ∫ x, birkhoffSum f (g 1) n x ∂μ = (n : ℝ) * ∫ x, g 1 x ∂μ := by
      have heq : (fun x ↦ birkhoffSum f (g 1) n x) =
          fun x ↦ ∑ k ∈ Finset.range n, g 1 (f^[k] x) := rfl
      rw [heq, integral_finsetSum _ fun k _ ↦ integrable_comp_mp' (hf.iterate k) (hg_int 1 le_rfl)]
      have hterm : ∀ k, ∫ x, g 1 (f^[k] x) ∂μ = ∫ x, g 1 x ∂μ := fun k ↦
        integral_comp_mp' (hf.iterate k) (hg_int 1 le_rfl).aestronglyMeasurable
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hI : ∫ x, h n x ∂μ = (∫ x, g n x ∂μ) - (n : ℝ) * ∫ x, g 1 x ∂μ := by
      dsimp [h]; rw [integral_sub (hg_int n hn) (hsum_int n), hsum_I]
    rw [hI]; field_simp [hn_pos.ne']; ring
  exact ⟨hgS_int, hgS_ae_r, hgS_l1, hgS_I_t⟩

/-- **Kingman's Subadditive Ergodic Theorem (Ergodic Case)**: for `[IsProbabilityMeasure μ]`,
`Ergodic f μ`, and integrable a.e.-subadditive cocycle `g : ℕ → α → ℝ` with
`∃ C, ∀ n ≥ 1, -C * n ≤ ∫ g n`, the normalized cocycle `g n x / n` converges both a.e. and in
`L¹(μ)` to the constant `sInf {(∫ x, g n x ∂μ) / n | n ≥ 1}`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Kingman ergodic theorem for ergodic maps)"]
theorem kingman_ergodic_ae_const [IsProbabilityMeasure μ]
    (hf : Ergodic f μ) {g : ℕ → α → ℝ}
    (hg_int : ∀ n : ℕ, 1 ≤ n → Integrable (g n) μ)
    (hg_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (f^[m] x))
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, g n x ∂μ) :
    let L : ℝ := sInf {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (∫ x, g n x ∂μ) / (n : ℝ)}
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / (n : ℝ)) atTop (𝓝 L)) ∧
    Tendsto (fun n : ℕ ↦ ∫ x, |g n x / (n : ℝ) - L| ∂μ) atTop (𝓝 0) := by
  intro L
  obtain ⟨gStar, _, _, hgS_inv, _, hgS_fin⟩ :=
    kingman_subadditive_ergodic hf.toMeasurePreserving hg_int hg_sub
  obtain ⟨hgS_int, hgS_ae, hgS_l1, hgS_I_t⟩ := hgS_fin hbdd
  have hreal_inv : (fun x ↦ (gStar x).toReal) ∘ f =ᵐ[μ] fun x ↦ (gStar x).toReal :=
    hgS_inv.mono fun x hx ↦ congrArg EReal.toReal hx
  obtain ⟨c, hc⟩ := hf.ae_eq_const_of_ae_eq_comp_ae hgS_int.aestronglyMeasurable hreal_inv
  have hsub_I : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∫ x, g (m + n) x ∂μ ≤ (∫ x, g m x ∂μ) + (∫ x, g n x ∂μ) := fun m n hm hn ↦
    calc ∫ x, g (m + n) x ∂μ
        ≤ ∫ x, (g m x + g n (f^[m] x)) ∂μ :=
          integral_mono_ae (hg_int (m + n) (by omega))
            ((hg_int m hm).add (integrable_comp_mp' (hf.toMeasurePreserving.iterate m)
              (hg_int n hn))) (hg_sub m n hm hn)
      _ = (∫ x, g m x ∂μ) + ∫ x, g n (f^[m] x) ∂μ :=
          integral_add (hg_int m hm)
            (integrable_comp_mp' (hf.toMeasurePreserving.iterate m) (hg_int n hn))
      _ = (∫ x, g m x ∂μ) + ∫ x, g n x ∂μ := by
          rw [integral_comp_mp' (hf.toMeasurePreserving.iterate m)
            (hg_int n hn).aestronglyMeasurable]
  have hfek : Tendsto (fun n : ℕ ↦ (∫ x, g n x ∂μ) / (n : ℝ)) atTop (𝓝 L) :=
    fekete_subadditive_tendsto hsub_I hbdd
  have hIc : ∫ x, (gStar x).toReal ∂μ = L := tendsto_nhds_unique hgS_I_t hfek
  have hcL : c = L := by
    have h1 : ∫ x, (gStar x).toReal ∂μ = c := by
      rw [integral_congr_ae hc, show Function.const α c = fun _ ↦ c from rfl,
          integral_const, probReal_univ, one_smul]
    linarith
  subst hcL
  constructor
  · filter_upwards [hgS_ae, hc] with x hx hxc
    have : (gStar x).toReal = L := hxc
    rwa [this] at hx
  · refine hgS_l1.congr fun n ↦ integral_congr_ae (hc.mono fun x hxc ↦ ?_)
    have : (gStar x).toReal = L := hxc
    rw [this]

end Kingman

/-! ### Part 3: Furstenberg–Kesten Theorem (1960) on Any Unital Normed Ring -/

section FurstenbergKesten

/-- Extended-real logarithm with `erealLog 0 = ⊥`. -/
noncomputable def erealLog (r : ℝ) : EReal :=
  if r = 0 then ⊥ else ((Real.log r : ℝ) : EReal)

/-- Ordered cocycle product `A (f^[n - 1] x) * ... * A (f x) * A x` in any unital normed ring. -/
def cocycleProd {α R : Type*} [MulOneClass R] (A : α → R) (f : α → α) : ℕ → α → R
  | 0, _ => 1
  | n + 1, x => cocycleProd A f n (f x) * A x

lemma cocycleProd_add {α R : Type*} [Monoid R] (A : α → R) (f : α → α) (m n : ℕ) (x : α) :
    cocycleProd A f (m + n) x = cocycleProd A f n (f^[m] x) * cocycleProd A f m x := by
  induction m generalizing x with
  | zero => simp [cocycleProd]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, cocycleProd, ih (f x),
        Function.iterate_succ_apply, cocycleProd, mul_assoc]

lemma norm_cocycleProd_le {α R : Type*} [NormedRing R] [NormOneClass R]
    (A : α → R) (f : α → α) (n : ℕ) (x : α) :
    ‖cocycleProd A f n x‖ ≤ ∏ k ∈ Finset.range n, ‖A (f^[k] x)‖ := by
  induction n generalizing x with
  | zero => simp [cocycleProd]
  | succ n ih =>
    rw [cocycleProd, Finset.prod_range_succ', Function.iterate_zero_apply]
    calc ‖cocycleProd A f n (f x) * A x‖
        ≤ ‖cocycleProd A f n (f x)‖ * ‖A x‖ := norm_mul_le _ _
      _ ≤ (∏ k ∈ Finset.range n, ‖A (f^[k] (f x))‖) * ‖A x‖ :=
          mul_le_mul_of_nonneg_right (ih (f x)) (norm_nonneg _)
      _ = (∏ k ∈ Finset.range n, ‖A (f^[k + 1] x)‖) * ‖A x‖ := by
          congr 1

/-- **Furstenberg–Kesten Theorem (1960)** in ANY unital normed ring
`[NormedRing R] [NormOneClass R]`
(including matrix algebras `Matrix (Fin d) (Fin d) ℝ` with submultiplicative operator norm):
for ANY `[MeasurableSpace α]`, `[IsFiniteMeasure μ]`, `MeasurePreserving f μ μ`, and ANY
`A : α → R` with `AEStronglyMeasurable (fun x ↦ ‖cocycleProd A f n x‖) μ` for all `n ≥ 1` and
`Integrable (fun x ↦ Real.posLog ‖A x‖) μ`,
allowing singular/zero elements (`erealLog 0 = ⊥`) and `∫ log ‖A‖ = -∞`, there exists a
measurable `f`-invariant top Lyapunov exponent `lyap : α → EReal` (`lyap < ⊤`) such that
`erealLog ‖cocycleProd A f n x‖ / (n : EReal) → lyap x` a.e. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Furstenberg–Kesten theorem)"]
theorem furstenberg_kesten_lyapunov {α R : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → α} (hf : MeasurePreserving f μ μ)
    [NormedRing R] [NormOneClass R] {A : α → R}
    (hA_m : ∀ n : ℕ, 1 ≤ n → AEStronglyMeasurable (fun x ↦ ‖cocycleProd A f n x‖) μ)
    (hA_int : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    ∃ lyap : α → EReal,
      Measurable lyap ∧
      (∀ x, lyap x ≠ ⊤) ∧
      (lyap ∘ f =ᵐ[μ] lyap) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal))
        atTop (𝓝 (lyap x))) := by
  let gK : ℕ → ℕ → α → ℝ := fun K n x ↦
    Real.log (max ‖cocycleProd A f n x‖ (Real.exp (-(K : ℝ) * (n : ℝ))))
  have hlog_bd : ∀ (K n : ℕ) (x : α), -(K : ℝ) * (n : ℝ) ≤ gK K n x ∧
      gK K n x ≤ ∑ j ∈ Finset.range n, Real.posLog ‖A (f^[j] x)‖ := fun K n x ↦ by
    constructor
    · dsimp [gK]
      have hpos : 0 < Real.exp (-(K : ℝ) * (n : ℝ)) := Real.exp_pos _
      calc -(K : ℝ) * (n : ℝ) = Real.log (Real.exp (-(K : ℝ) * (n : ℝ))) := (Real.log_exp _).symm
        _ ≤ Real.log (max ‖cocycleProd A f n x‖ (Real.exp (-(K : ℝ) * (n : ℝ)))) :=
            Real.log_le_log hpos (le_max_right _ _)
    · dsimp [gK]
      have hmax_pos : 0 < max ‖cocycleProd A f n x‖ (Real.exp (-(K : ℝ) * (n : ℝ))) :=
        lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
      have h1 : max ‖cocycleProd A f n x‖ (Real.exp (-(K : ℝ) * (n : ℝ))) ≤
          max ‖cocycleProd A f n x‖ 1 :=
        max_le_max_left _ (Real.exp_le_one_iff.mpr (by
          nlinarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) n]))
      have h2 : Real.log (max ‖cocycleProd A f n x‖ 1) ≤ Real.posLog ‖cocycleProd A f n x‖ := by
        rw [Real.posLog_eq_log_max_one (norm_nonneg _), max_comm]
      have h3 : Real.posLog ‖cocycleProd A f n x‖ ≤
          ∑ j ∈ Finset.range n, Real.posLog ‖A (f^[j] x)‖ := by
        calc Real.posLog ‖cocycleProd A f n x‖
            ≤ Real.posLog (∏ j ∈ Finset.range n, ‖A (f^[j] x)‖) := by
              rw [Real.posLog_eq_log_max_one (norm_nonneg _),
                  Real.posLog_eq_log_max_one (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
              exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
                (max_le_max_left 1 (norm_cocycleProd_le A f n x))
          _ ≤ ∑ j ∈ Finset.range n, Real.posLog ‖A (f^[j] x)‖ :=
              Real.posLog_prod _ _
      exact (Real.log_le_log hmax_pos h1).trans (h2.trans h3)
  have hgK_int : ∀ K n : ℕ, 1 ≤ n → Integrable (gK K n) μ := fun K n hn ↦ by
    have hsum_i : Integrable (fun x ↦ ∑ j ∈ Finset.range n, Real.posLog ‖A (f^[j] x)‖) μ :=
      integrable_finsetSum _ fun j _ ↦ integrable_comp_mp' (hf.iterate j) hA_int
    have hdom : Integrable (fun x ↦ (K : ℝ) * (n : ℝ) +
        ∑ j ∈ Finset.range n, Real.posLog ‖A (f^[j] x)‖) μ :=
      (integrable_const _).add hsum_i
    have hmeas : AEStronglyMeasurable (gK K n) μ :=
      Real.measurable_log.comp_aemeasurable
        ((hA_m n hn).aemeasurable.sup aemeasurable_const) |>.aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    have ⟨hlo, hhi⟩ := hlog_bd K n x
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, Real.posLog ‖A (f^[j] x)‖ :=
      Finset.sum_nonneg fun j _ ↦ Real.posLog_nonneg
    rw [Real.norm_eq_abs, abs_le]
    have hkn_nn : 0 ≤ (K : ℝ) * (n : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hgK_sub : ∀ K m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∀ᵐ x ∂μ, gK K (m + n) x ≤ gK K m x + gK K n (f^[m] x) := fun K m n _ _ ↦
    Eventually.of_forall fun x ↦ by
      dsimp [gK]
      have hpm : 0 < max ‖cocycleProd A f m x‖ (Real.exp (-(K : ℝ) * (m : ℝ))) :=
        lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
      have hpn : 0 < max ‖cocycleProd A f n (f^[m] x)‖ (Real.exp (-(K : ℝ) * (n : ℝ))) :=
        lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
      rw [← Real.log_mul hpm.ne' hpn.ne']
      refine Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)) ?_
      refine max_le ?_ ?_
      · calc ‖cocycleProd A f (m + n) x‖
            = ‖cocycleProd A f n (f^[m] x) * cocycleProd A f m x‖ := by rw [cocycleProd_add]
          _ ≤ ‖cocycleProd A f n (f^[m] x)‖ * ‖cocycleProd A f m x‖ := norm_mul_le _ _
          _ = ‖cocycleProd A f m x‖ * ‖cocycleProd A f n (f^[m] x)‖ := mul_comm _ _
          _ ≤ max ‖cocycleProd A f m x‖ (Real.exp (-(K : ℝ) * (m : ℝ))) *
              max ‖cocycleProd A f n (f^[m] x)‖ (Real.exp (-(K : ℝ) * (n : ℝ))) :=
              mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) hpm.le
      · have hexp : Real.exp (-(K : ℝ) * ((m + n : ℕ) : ℝ)) =
            Real.exp (-(K : ℝ) * (m : ℝ)) * Real.exp (-(K : ℝ) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp]
        exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (Real.exp_pos _).le hpm.le
  have hex : ∀ K : ℕ, ∃ lK : α → ℝ,
      Measurable lK ∧ Integrable lK μ ∧ (lK ∘ f =ᵐ[μ] lK) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ gK K n x / (n : ℝ)) atTop (𝓝 (lK x))) := fun K ↦ by
    obtain ⟨gS, hgS_m, _, hgS_inv, _, hgS_fin⟩ :=
      kingman_subadditive_ergodic hf (hgK_int K) (hgK_sub K)
    have hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, gK K n x ∂μ :=
      ⟨(K : ℝ) * μ.real univ, fun n hn ↦ by
        have h := integral_mono (integrable_const (-(K : ℝ) * (n : ℝ))) (hgK_int K n hn)
          fun x ↦ (hlog_bd K n x).1
        rw [integral_const, smul_eq_mul] at h; linarith⟩
    obtain ⟨hInt, hae, _, _⟩ := hgS_fin hbdd
    let lK : α → ℝ := hInt.aestronglyMeasurable.mk (fun x ↦ (gS x).toReal)
    have hlK_m : Measurable lK := hInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hlK_eq : (fun x ↦ (gS x).toReal) =ᵐ[μ] lK := hInt.aestronglyMeasurable.ae_eq_mk
    refine ⟨lK, hlK_m, hInt.congr hlK_eq, ?_, ?_⟩
    · filter_upwards [hgS_inv, hlK_eq, hf.quasiMeasurePreserving.ae_eq_comp hlK_eq] with x hi h1 h2
      simp only [Function.comp_apply] at hi h2 ⊢
      rw [← h2, ← h1, hi]
    · filter_upwards [hae, hlK_eq] with x hx heq
      rwa [← heq]
  choose lK hlK_m _hlK_int hlK_inv hlK_ae using hex
  let lyap : α → EReal := fun x ↦ ⨅ K : ℕ, ((lK K x : ℝ) : EReal)
  have hlyap_m : Measurable lyap := Measurable.iInf fun K ↦
    continuous_coe_real_ereal.measurable.comp (hlK_m K)
  have hlyap_ne_top : ∀ x, lyap x ≠ ⊤ := fun x ht ↦ by
    have hle : lyap x ≤ ((lK 0 x : ℝ) : EReal) :=
      iInf_le (fun K : ℕ ↦ ((lK K x : ℝ) : EReal)) 0
    rw [ht] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  have hlyap_inv : lyap ∘ f =ᵐ[μ] lyap := by
    have hall := ae_all_iff.mpr hlK_inv
    filter_upwards [hall] with x hx
    simp only [lyap, Function.comp_apply] at hx ⊢
    exact iInf_congr fun K ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (hx K)
  have hconv : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal)) atTop (𝓝 (lyap x)) := by
    have hall_ae := ae_all_iff.mpr hlK_ae
    filter_upwards [hall_ae] with x hx
    have hle_K : ∀ K n : ℕ, 1 ≤ n →
        erealLog ‖cocycleProd A f n x‖ / (n : EReal) ≤ ((gK K n x / (n : ℝ) : ℝ) : EReal) := by
      intro K n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp [erealLog, gK]
      have hnc : (n : EReal) = ((n : ℝ) : EReal) := by norm_cast
      by_cases h0 : ‖cocycleProd A f n x‖ = 0
      · rw [h0, ite_eq_left rfl, hnc,
            EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hn_pos) (EReal.coe_ne_top _)]
        exact bot_le
      · rw [ite_eq_right h0, hnc, ← EReal.coe_div]
        exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
          (Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) (le_max_left _ _))
          hn_pos.le)
    have hlimsup : Filter.limsup
        (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal)) atTop ≤ lyap x := by
      refine le_iInf fun K ↦ ?_
      refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      induction z with
      | bot => exact absurd hz not_lt_bot
      | top => exact le_top
      | coe u =>
        have hlt : lK K x < u := EReal.coe_lt_coe_iff.mp hz
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [(hx K).eventually (gt_mem_nhds hlt), eventually_ge_atTop 1] with n hnu hn1
        exact (hle_K K n hn1).trans (EReal.coe_le_coe_iff.mpr hnu.le)
    have hliminf : lyap x ≤ Filter.liminf
        (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal)) atTop := by
      cases hlx : lyap x with
      | bot => exact bot_le
      | top => exact absurd hlx (hlyap_ne_top x)
      | coe r =>
        obtain ⟨K, hK⟩ := exists_nat_gt (-r)
        have hlt : -(K : ℝ) < lK K x := by
          have hr_le : ((r : ℝ) : EReal) ≤ ((lK K x : ℝ) : EReal) :=
            hlx ▸ iInf_le (fun j : ℕ ↦ ((lK j x : ℝ) : EReal)) K
          linarith [EReal.coe_le_coe_iff.mp hr_le]
        have heq_ev : (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal)) =ᶠ[atTop]
            fun n : ℕ ↦ ((gK K n x / (n : ℝ) : ℝ) : EReal) := by
          filter_upwards [(hx K).eventually (lt_mem_nhds hlt), eventually_ge_atTop 1] with n hng hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hgt : Real.exp (-(K : ℝ) * (n : ℝ)) <
              max ‖cocycleProd A f n x‖ (Real.exp (-(K : ℝ) * (n : ℝ))) := by
            have h1 : -(K : ℝ) * (n : ℝ) < gK K n x := by
              rw [lt_div_iff₀ hn_pos] at hng; linarith
            calc Real.exp (-(K : ℝ) * (n : ℝ))
                < Real.exp (gK K n x) := Real.exp_lt_exp.mpr h1
              _ = max ‖cocycleProd A f n x‖ (Real.exp (-(K : ℝ) * (n : ℝ))) :=
                  Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
          have hnorm_gt : Real.exp (-(K : ℝ) * (n : ℝ)) < ‖cocycleProd A f n x‖ := by
            by_contra hle; push Not at hle
            rw [max_eq_right hle] at hgt; exact lt_irrefl _ hgt
          have hne0 : ‖cocycleProd A f n x‖ ≠ 0 := (lt_trans (Real.exp_pos _) hnorm_gt).ne'
          have hnc : (n : EReal) = ((n : ℝ) : EReal) := by norm_cast
          simp only [erealLog, hne0, ite_false, gK, max_eq_left hnorm_gt.le, hnc, EReal.coe_div]
        have hli_K : ((lK K x : ℝ) : EReal) = Filter.liminf
            (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal)) atTop := by
          rw [Filter.liminf_congr heq_ev]
          exact ((continuous_coe_real_ereal.tendsto _).comp (hx K)).liminf_eq.symm
        rw [← hli_K]
        exact hlx ▸ iInf_le (fun j : ℕ ↦ ((lK j x : ℝ) : EReal)) K
    have hll := Filter.liminf_le_limsup (f := atTop)
      (u := fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal))
      (by isBoundedDefault) (by isBoundedDefault)
    exact tendsto_of_liminf_eq_limsup (le_antisymm (hll.trans hlimsup) hliminf)
      (le_antisymm hlimsup (hliminf.trans hll))
  exact ⟨lyap, hlyap_m, hlyap_ne_top, hlyap_inv, hconv⟩

private lemma ae_eq_const_ereal_of_ae_eq_comp_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → α} (hf : Ergodic f μ) {φ : α → EReal}
    (hφ : Measurable φ) (hinv : φ ∘ f =ᵐ[μ] φ) :
    ∃ c : EReal, φ =ᵐ[μ] Function.const α c := by
  let enc : EReal → ℝ := fun z ↦
    if z = ⊥ then -2 else if z = ⊤ then 2 else z.toReal / (1 + |z.toReal|)
  have henc_lt : ∀ r : ℝ, |r / (1 + |r|)| < 1 := fun r ↦ by
    have hpos : 0 < 1 + |r| := by positivity
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
    linarith
  have henc_inj : Function.Injective enc := fun x y hxy ↦ by
    cases x with
    | bot =>
      cases y with
      | bot => rfl
      | top => simp [enc] at hxy; norm_num at hxy
      | coe s =>
        simp only [enc, ↓reduceIte, EReal.coe_ne_bot, EReal.coe_ne_top, EReal.toReal_coe] at hxy
        have h1 : |s / (1 + |s|)| = 2 := by rw [← hxy]; norm_num
        linarith [henc_lt s]
    | top =>
      cases y with
      | bot => simp [enc] at hxy; norm_num at hxy
      | top => rfl
      | coe s =>
        simp only [enc, top_ne_bot, ↓reduceIte, EReal.coe_ne_bot, EReal.coe_ne_top,
          EReal.toReal_coe] at hxy
        have h1 : |s / (1 + |s|)| = 2 := by rw [← hxy]; norm_num
        linarith [henc_lt s]
    | coe r =>
      cases y with
      | bot =>
        simp only [enc, ↓reduceIte, EReal.coe_ne_bot, EReal.coe_ne_top, EReal.toReal_coe] at hxy
        have h1 : |r / (1 + |r|)| = 2 := by rw [hxy]; norm_num
        linarith [henc_lt r]
      | top =>
        simp only [enc, top_ne_bot, ↓reduceIte, EReal.coe_ne_bot, EReal.coe_ne_top,
          EReal.toReal_coe] at hxy
        have h1 : |r / (1 + |r|)| = 2 := by rw [hxy]; norm_num
        linarith [henc_lt r]
      | coe s =>
        simp only [enc, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe] at hxy
        have hpr : 0 < 1 + |r| := by positivity
        have hps : 0 < 1 + |s| := by positivity
        have hmul : r * (1 + |s|) = s * (1 + |r|) := (div_eq_div_iff hpr.ne' hps.ne').mp hxy
        have hr_sgn : 0 ≤ r ↔ 0 ≤ s := by
          constructor <;> intro h
          · nlinarith [mul_nonneg h hps.le]
          · nlinarith [mul_nonneg h hpr.le]
        congr 1
        by_cases hr : 0 ≤ r
        · have hs : 0 ≤ s := hr_sgn.mp hr
          rw [abs_of_nonneg hr, abs_of_nonneg hs] at hmul; linarith
        · have hs : s < 0 := not_le.mp (mt hr_sgn.mpr hr)
          rw [abs_of_neg (not_le.mp hr), abs_of_neg hs] at hmul; linarith
  have henc_m : Measurable enc := by
    refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
    refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
    exact measurable_ereal_toReal.div
      (measurable_const.add (continuous_abs.measurable.comp measurable_ereal_toReal))
  have hinv_r : (enc ∘ φ) ∘ f =ᵐ[μ] (enc ∘ φ) := hinv.mono fun x hx ↦ congrArg enc hx
  obtain ⟨c₀, hc₀⟩ := hf.ae_eq_const_of_ae_eq_comp_ae (henc_m.comp hφ).aestronglyMeasurable hinv_r
  obtain ⟨x₀, hx₀⟩ := hc₀.exists
  refine ⟨φ x₀, hc₀.mono fun x hx ↦ henc_inj ?_⟩
  exact hx.trans hx₀.symm

/-- **Furstenberg–Kesten Theorem (Ergodic Case, general `EReal` form)**:
for `[IsProbabilityMeasure μ]`, `Ergodic f μ`, ANY unital normed ring
`[NormedRing R] [NormOneClass R]`, and ANY `A : α → R` with measurable cocycle norms and
`Integrable (fun x ↦ Real.posLog ‖A x‖) μ` (allowing singular/zero elements and `lam = ⊥`),
there exists a deterministic constant `lam : EReal` (`lam < ⊤`) such that
`erealLog ‖cocycleProd A f n x‖ / (n : EReal) → lam` a.e. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Ergodic Furstenberg–Kesten theorem, EReal form)"]
theorem furstenberg_kesten_ergodic_ereal_const {α R : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → α} (hf : Ergodic f μ)
    [NormedRing R] [NormOneClass R] {A : α → R}
    (hA_m : ∀ n : ℕ, 1 ≤ n → AEStronglyMeasurable (fun x ↦ ‖cocycleProd A f n x‖) μ)
    (hA_int : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    ∃ lam : EReal,
      lam ≠ ⊤ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal))
        atTop (𝓝 lam)) := by
  obtain ⟨lyap, hlyap_m, hlyap_ne_top, hlyap_inv, hconv⟩ :=
    furstenberg_kesten_lyapunov hf.toMeasurePreserving hA_m hA_int
  obtain ⟨lam, hlam⟩ := ae_eq_const_ereal_of_ae_eq_comp_ae hf hlyap_m hlyap_inv
  obtain ⟨x₀, hx₀⟩ := hlam.exists
  have hlam_ne_top : lam ≠ ⊤ := by
    have : lam = lyap x₀ := hx₀.symm
    exact this ▸ hlyap_ne_top x₀
  refine ⟨lam, hlam_ne_top, ?_⟩
  filter_upwards [hconv, hlam] with x hx heq
  have : lyap x = lam := heq
  rwa [this] at hx

/-- **Furstenberg–Kesten Theorem (Ergodic Case, finite Lyapunov exponent)**:
when `[IsProbabilityMeasure μ]`, `Ergodic f μ`, `log ‖cocycleProd A f n‖ ∈ L¹(μ)` for all
`n ≥ 1`, and `∃ C, ∀ n ≥ 1, -C * n ≤ ∫ log ‖cocycleProd A f n‖`, the normalized log-norms
converge a.e. and in `L¹(μ)` to the constant top Lyapunov exponent
`sInf {(∫ x, Real.log ‖cocycleProd A f n x‖ ∂μ) / n | n ≥ 1}`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Furstenberg–Kesten ergodic Lyapunov exponent)",
  nolint unusedArguments]
theorem furstenberg_kesten_ergodic_const {α R : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → α} (hf : Ergodic f μ)
    [NormedRing R] [NormOneClass R] {A : α → R}
    (hlog_int : ∀ n : ℕ, 1 ≤ n → Integrable (fun x ↦ Real.log ‖cocycleProd A f n x‖) μ)
    (hpos : ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂μ, 0 < ‖cocycleProd A f n x‖)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, Real.log ‖cocycleProd A f n x‖ ∂μ) :
    let lam : ℝ := sInf {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      r = (∫ x, Real.log ‖cocycleProd A f n x‖ ∂μ) / (n : ℝ)}
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ Real.log ‖cocycleProd A f n x‖ / (n : ℝ)) atTop (𝓝 lam)) ∧
    Tendsto (fun n : ℕ ↦ ∫ x, |Real.log ‖cocycleProd A f n x‖ / (n : ℝ) - lam| ∂μ) atTop (𝓝 0) :=
  kingman_ergodic_ae_const hf hlog_int (fun m n hm hn ↦ by
    filter_upwards [hpos (m + n) (by omega), hpos m hm,
      (hf.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae (hpos n hn)]
      with x hmn hm' hn'
    rw [← Real.log_mul hm'.ne' hn'.ne']
    refine Real.log_le_log hmn ?_
    rw [cocycleProd_add, mul_comm]
    exact norm_mul_le _ _) hbdd

section MatrixCorollaries

open scoped Matrix.Norms.Operator

private lemma aestronglyMeasurable_norm_cocycleProd_of_entrywise {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → α} (hf : MeasurePreserving f μ μ)
    {d : ℕ} {A : α → Matrix (Fin d) (Fin d) ℝ}
    (hA_m : ∀ i j : Fin d, AEMeasurable (fun x ↦ A x i j) μ) :
    ∀ n : ℕ, 1 ≤ n → AEStronglyMeasurable (fun x ↦ ‖cocycleProd A f n x‖) μ := by
  have hent : ∀ (n : ℕ) (i j : Fin d),
      AEMeasurable (fun x ↦ cocycleProd A f n x i j) μ := fun n ↦ by
    induction n with
    | zero => intro i j; exact aemeasurable_const
    | succ n ih =>
      intro i j
      have heq : (fun x ↦ cocycleProd A f (n + 1) x i j) =
          fun x ↦ ∑ k : Fin d, cocycleProd A f n (f x) i k * A x k j := by
        funext x; simp [cocycleProd, Matrix.mul_apply]
      rw [heq]
      have hsum_m : ∀ S : Finset (Fin d),
          AEMeasurable (fun x ↦ ∑ k ∈ S, cocycleProd A f n (f x) i k * A x k j) μ := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert k s hks ihs =>
          simp_rw [Finset.sum_insert hks]
          exact (((ih i k).comp_quasiMeasurePreserving hf.quasiMeasurePreserving).mul
            (hA_m k j)).add ihs
      exact hsum_m Finset.univ
  intro n _
  have hnn : AEMeasurable (fun x ↦ ‖cocycleProd A f n x‖) μ := by
    have heq : (fun x ↦ ‖cocycleProd A f n x‖) =
        fun x ↦ (((Finset.univ : Finset (Fin d)).sup
          fun i : Fin d ↦ ∑ j : Fin d, ‖cocycleProd A f n x i j‖₊ : ℝ≥0) : ℝ) := by
      funext x; exact Matrix.linfty_opNorm_def (cocycleProd A f n x)
    rw [heq]
    have hrow : ∀ (i : Fin d) (S : Finset (Fin d)),
        AEMeasurable (fun x ↦ ∑ j ∈ S, ‖cocycleProd A f n x i j‖₊) μ := fun i S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ihs =>
        simp_rw [Finset.sum_insert hjs]
        exact (hent n i j).nnnorm.add ihs
    have hsup_aux : ∀ S : Finset (Fin d),
        AEMeasurable (fun x ↦ S.sup
          fun i : Fin d ↦ ∑ j : Fin d, ‖cocycleProd A f n x i j‖₊) μ := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i s his ihs =>
        simp_rw [Finset.sup_insert]
        exact (hrow i Finset.univ).sup ihs
    exact NNReal.continuous_coe.measurable.comp_aemeasurable (hsup_aux Finset.univ)
  exact hnn.aestronglyMeasurable

/-- **Classical Furstenberg–Kesten (1960) Theorem for `d × d` Real Matrices**:
for any nonempty dimension `d` (`[NeZero d]`), measure-preserving `f : α → α` on a finite measure
space, and random matrix `A : α → Matrix (Fin d) (Fin d) ℝ` with a.e.-measurable entries and
`Integrable (fun x ↦ Real.posLog ‖A x‖) μ` (under the `ℓ^∞` operator norm, allowing singular or
zero matrices), `erealLog ‖A(f^{n-1} x) ⋯ A(x)‖ / n` converges a.e. to an `f`-invariant top
Lyapunov exponent `lyap x : EReal`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Furstenberg–Kesten matrix cocycle)"]
theorem furstenberg_kesten_matrix_lyapunov {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → α} (hf : MeasurePreserving f μ μ)
    {d : ℕ} [NeZero d] {A : α → Matrix (Fin d) (Fin d) ℝ}
    (hA_m : ∀ i j : Fin d, AEMeasurable (fun x ↦ A x i j) μ)
    (hA_int : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    ∃ lyap : α → EReal,
      Measurable lyap ∧
      (∀ x, lyap x ≠ ⊤) ∧
      (lyap ∘ f =ᵐ[μ] lyap) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal))
        atTop (𝓝 (lyap x))) :=
  furstenberg_kesten_lyapunov hf
    (aestronglyMeasurable_norm_cocycleProd_of_entrywise hf hA_m) hA_int

/-- **Ergodic Furstenberg–Kesten (1960) Theorem for `d × d` Real Matrices (`EReal` form)**:
when `f : α → α` is ergodic on a probability space, `A : α → Matrix (Fin d) (Fin d) ℝ` has
a.e.-measurable entries and `Integrable (fun x ↦ Real.posLog ‖A x‖) μ` (allowing singular or zero
matrices and `lam = ⊥`), `erealLog ‖A(f^{n-1} x) ⋯ A(x)‖ / n` converges a.e. to a deterministic
top Lyapunov exponent `lam : EReal` with `lam ≠ ⊤`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Ergodic Furstenberg–Kesten matrix cocycle, EReal)"]
theorem furstenberg_kesten_matrix_ergodic_ereal_const {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → α} (hf : Ergodic f μ)
    {d : ℕ} [NeZero d] {A : α → Matrix (Fin d) (Fin d) ℝ}
    (hA_m : ∀ i j : Fin d, AEMeasurable (fun x ↦ A x i j) μ)
    (hA_int : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    ∃ lam : EReal,
      lam ≠ ⊤ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ erealLog ‖cocycleProd A f n x‖ / (n : EReal))
        atTop (𝓝 lam)) :=
  furstenberg_kesten_ergodic_ereal_const hf
    (aestronglyMeasurable_norm_cocycleProd_of_entrywise hf.toMeasurePreserving hA_m) hA_int

/-- **Ergodic Furstenberg–Kesten (1960) Theorem for `d × d` Real Matrices (finite `L¹` case)**:
when `f : α → α` is ergodic on a probability space, `Real.log ‖cocycleProd A f n x‖` is integrable
with positive norm a.e. for all `n ≥ 1`, and the mean log-norm grows at least linearly below
(`-C * n ≤ ∫ log ‖cocycleProd A f n x‖`), the normalized log-norm converges a.e. and in `L¹` to
the deterministic constant `lam = inf_{n ≥ 1} (1/n) ∫ log ‖cocycleProd A f n x‖ dμ`.
Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 25 (Ergodic Furstenberg–Kesten matrix cocycle)"]
theorem furstenberg_kesten_matrix_ergodic_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → α} (hf : Ergodic f μ)
    {d : ℕ} [NeZero d] {A : α → Matrix (Fin d) (Fin d) ℝ}
    (hlog_int : ∀ n : ℕ, 1 ≤ n → Integrable (fun x ↦ Real.log ‖cocycleProd A f n x‖) μ)
    (hpos : ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂μ, 0 < ‖cocycleProd A f n x‖)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, Real.log ‖cocycleProd A f n x‖ ∂μ) :
    let lam : ℝ := sInf {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      r = (∫ x, Real.log ‖cocycleProd A f n x‖ ∂μ) / (n : ℝ)}
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ Real.log ‖cocycleProd A f n x‖ / (n : ℝ)) atTop (𝓝 lam)) ∧
    Tendsto (fun n : ℕ ↦ ∫ x, |Real.log ‖cocycleProd A f n x‖ / (n : ℝ) - lam| ∂μ) atTop (𝓝 0) :=
  furstenberg_kesten_ergodic_const hf hlog_int hpos hbdd

end MatrixCorollaries

end FurstenbergKesten

end OptimizationDynamics.Foundations.MeasureTheory.KingmanSubadditiveErgodic
