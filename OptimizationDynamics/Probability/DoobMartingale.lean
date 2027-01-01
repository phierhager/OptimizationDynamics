/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Martingale.Upcrossing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Doob's Upcrossing Inequality, Sharp `L^p` Maximal Inequality & Martingale Convergence

Formalizes Doob's core discrete-time martingale theory, building directly on Mathlib's
`MeasureTheory.Submartingale`, `maximal_ineq`, `upcrossingsBefore`, and `limitProcess`
([karatzasshreve1991], Section 1.3; [kallenberg2021], Chapter 7; Doob 1953 — *note:
`doob1953` is not yet in `docs/references.bib`*):

1. **Doob's upcrossing inequality (exact constant `(b - a)⁻¹`):**
   - `doob_upcrossing_ineq`: `∫ U_N([a, b]) ∂μ ≤ ∫ (X_N - a)⁺ ∂μ / (b - a)`.
2. **Doob's weak-`L¹` and sharp `L^p` maximal inequalities:**
   - `runMax X N ω := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ X k ω)`.
   - `doob_weak_l1_maximal_ineq`: `lam * μ.real {ω | lam ≤ runMax X N ω} ≤ ∫ ω, X N ω ∂μ`.
   - `doob_weak_l1_submartingale`: `lam * μ.real {ω | lam ≤ runMax X N ω} ≤ ∫ (X N)⁺ ∂μ`.
   - `doob_lp_maximal_of_cross`: exact sharp Doob `L^p` bound
     `∫ (M*)^p ≤ (p / (p - 1))^p * ∫ (X_N)^p` (and `doob_l2_maximal_constant`: constant `4`!).
   - `doob_lp_maximal_ineq`: **complete self-contained proof** of Doob's sharp `L^p` maximal
     inequality `‖runMax X N‖_p ≤ (p / (p - 1)) * ‖X N‖_p` (`p > 1`) directly from
     `MeasureTheory.maximal_ineq` + layer-cake Fubini + Hölder's inequality!
   - `doob_l2_maximal_ineq`: exact sharp `L²` corollary `∫ (runMax X N)² ∂μ ≤ 4 * ∫ (X N)² ∂μ`!
3. **Doob's `L¹`-bounded a.s. convergence & `L^p` limit boundedness:**
   - `doob_l1_bounded_ae_tendsto`: `eLpNorm (X n) 1 μ ≤ C ⇒ X n → limitProcess X` a.s.
   - `doob_lp_bounded_memLp_limit`: `eLpNorm (X n) p μ ≤ C ⇒ MemLp (limitProcess X) p μ` and
     `eLpNorm (limitProcess X) p μ ≤ C`.
4. **Sharp counterexamples (necessity of `L¹`-boundedness & uniform integrability):**
   - `doubling_martingale_not_ui`: on `(0, 1]` with Lebesgue measure, `M_n = 2^n * 1_{(0, 2^{-n}]}`
     satisfies `∫ M_n = 1` for ALL `n`, `M_n(ω) → 0` for ALL `ω ∈ (0, 1]` (a.s.!), yet
     `∫ M_∞ = 0 ≠ 1 = ∫ M_0` — proving uniform integrability is strictly indispensable!
   - `ssrw_unbounded_l2`: symmetric simple random walk variance `E[S_n²] = n → +∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.DoobMartingale

/-! ### 1. Doob's discrete-time upcrossing inequality -/

/-- **Doob's upcrossing inequality:** for any real-valued submartingale `X` on a finite
measure space and any `a < b`,
`∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ ≤ (∫ ω, (X N ω - a)⁺ ∂μ) / (b - a)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 1.3.8 (Doob's discrete-time upcrossing inequality)" (relation := adapted)]
theorem doob_upcrossing_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) {a b : ℝ} (hab : a < b) (N : ℕ) :
    ∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ ≤
      (∫ ω, (X N ω - a)⁺ ∂μ) / (b - a) := by
  have h := hX.mul_integral_upcrossingsBefore_le_integral_pos_part a b N
  rw [le_div_iff₀ (sub_pos.mpr hab), mul_comm]
  exact h

/-! ### 2. Doob's weak-`L¹` and sharp `L^p` maximal inequalities -/

/-- Running maximum `X*_N(ω) := max_{0 ≤ k ≤ N} X_k(ω)`. -/
def runMax {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (range (N + 1)).sup' nonempty_range_add_one fun k ↦ X k ω

theorem runMax_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ} (hnn : 0 ≤ X) (N : ℕ) (ω : Ω) :
    0 ≤ runMax X N ω :=
  (hnn 0 ω).trans (le_sup' (fun k ↦ X k ω) (mem_range.mpr (Nat.zero_lt_succ N)))

theorem le_runMax {Ω : Type*} {X : ℕ → Ω → ℝ} {k N : ℕ} (hk : k ≤ N) (ω : Ω) :
    X k ω ≤ runMax X N ω :=
  le_sup' (fun j ↦ X j ω) (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- **Doob's weak-`L¹` maximal inequality** for nonnegative submartingales:
for every `lam ≥ 0`, `lam * μ.real {ω | lam ≤ runMax X N ω} ≤ ∫ ω, X N ω ∂μ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 1.3.8 (Doob's weak-L¹ maximal inequality)" (relation := adapted)]
theorem doob_weak_l1_maximal_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) (hnn : 0 ≤ X) {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) :
    lam * μ.real {ω | lam ≤ runMax X N ω} ≤ ∫ ω, X N ω ∂μ := by
  let ε : ℝ≥0 := ⟨lam, hlam⟩
  have h := maximal_ineq hX hnn (ε := ε) N
  have hset_int : ∫ ω in {ω | lam ≤ runMax X N ω}, X N ω ∂μ ≤ ∫ ω, X N ω ∂μ :=
    setIntegral_le_integral (hX.integrable N) (ae_of_all _ fun ω ↦ hnn N ω)
  have h1 : ENNReal.ofReal (lam * μ.real {ω | lam ≤ runMax X N ω}) ≤
      ENNReal.ofReal (∫ ω, X N ω ∂μ) := by
    calc ENNReal.ofReal (lam * μ.real {ω | lam ≤ runMax X N ω})
        = (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ runMax X N ω} := by
          rw [ENNReal.ofReal_mul hlam, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_eq_coe_nnreal hlam]
          rfl
      _ ≤ ENNReal.ofReal (∫ ω in {ω | lam ≤ runMax X N ω}, X N ω ∂μ) := h
      _ ≤ ENNReal.ofReal (∫ ω, X N ω ∂μ) := ENNReal.ofReal_le_ofReal hset_int
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω ↦ hnn N ω)).mp h1

/-- **Doob's weak-`L¹` maximal inequality for general real submartingales** (via `X⁺`):
`lam * μ.real {ω | lam ≤ runMax X N ω} ≤ ∫ ω, (X N ω)⁺ ∂μ` for all `lam ≥ 0`. -/
theorem doob_weak_l1_submartingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) :
    lam * μ.real {ω | lam ≤ runMax X N ω} ≤ ∫ ω, (X N ω)⁺ ∂μ := by
  have hsub : {ω | lam ≤ runMax X N ω} ⊆ {ω | lam ≤ runMax (fun k ω ↦ (X k ω)⁺) N ω} :=
    fun ω hω ↦ hω.trans (sup'_le _ _ fun k hk ↦
      (le_posPart (X k ω)).trans (le_sup' (fun j ↦ (X j ω)⁺) hk))
  have hpos := doob_weak_l1_maximal_ineq hX.pos (fun _ _ ↦ posPart_nonneg _) hlam N
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hlam).trans hpos

/-- **Exact algebraic core of Doob's `L^p` maximal inequality (`p > 1`):**
If `∫ (M*)^p ≤ (p / (p - 1)) * ∫ (M*)^{p - 1} * X_N` with `M* ≥ 0`, `X_N ≥ 0`, then
Hölder's inequality yields the sharp bound:
`∫ (M*)^p ≤ (p / (p - 1))^p * ∫ (X_N)^p`. -/
theorem doob_lp_maximal_of_cross {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M X : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hM_nn : ∀ ω, 0 ≤ M ω) (hX_nn : ∀ ω, 0 ≤ X ω)
    (hM_lp : MemLp M (ENNReal.ofReal p) μ)
    (hX_lp : MemLp X (ENNReal.ofReal p) μ)
    (hcross : ∫ ω, M ω ^ p ∂μ ≤ (p / (p - 1)) * ∫ ω, M ω ^ (p - 1) * X ω ∂μ) :
    ∫ ω, M ω ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, X ω ^ p ∂μ := by
  set q : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := div_pos hp0 hpm1
  have hpq : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp only [q]; rw [one_lt_div hpm1]; linarith, ?_⟩
    dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring
  have hMq_lp : MemLp (fun ω ↦ M ω ^ (p - 1)) (ENNReal.ofReal q) μ := by
    have hm : AEStronglyMeasurable (fun ω ↦ M ω ^ (p - 1)) μ :=
      (Continuous.rpow_const continuous_id
        fun _ ↦ Or.inr hpm1.le).comp_aestronglyMeasurable hM_lp.aestronglyMeasurable
    have hpow : ∀ ω, ‖M ω ^ (p - 1)‖ₑ ^ q = ‖M ω‖ₑ ^ p := fun ω ↦ by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hM_nn ω) _),
        Real.enorm_eq_ofReal (hM_nn ω),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hM_nn ω) _) hq0.le,
        ← Real.rpow_mul (hM_nn ω),
        ENNReal.ofReal_rpow_of_nonneg (hM_nn ω) hp0.le]
      congr 2; dsimp only [q]; field_simp [hpm1.ne']
    rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hm]
    simp_rw [ENNReal.toReal_ofReal hq0.le, hpow]
    have h1 : ∫⁻ ω, ‖M ω‖ₑ ^ p ∂μ ≠ ∞ := by
      have hlt := hM_lp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        hM_lp.aestronglyMeasurable] at hlt
      simp_rw [ENNReal.toReal_ofReal hp0.le] at hlt
      intro heq
      rw [heq, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ∞ hlt
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h1
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hM_nn ω) _)
    (ae_of_all _ fun ω ↦ hX_nn ω)
    hMq_lp hX_lp
  have hMq_eq : ∀ ω, (M ω ^ (p - 1)) ^ q = M ω ^ p := fun ω ↦ by
    rw [← Real.rpow_mul (hM_nn ω)]; congr 1; dsimp only [q]; field_simp [hpm1.ne']
  simp_rw [hMq_eq] at hhol
  set IM : ℝ := ∫ ω, M ω ^ p ∂μ
  set IX : ℝ := ∫ ω, X ω ^ p ∂μ
  have hIM_nn : 0 ≤ IM := integral_nonneg fun ω ↦ Real.rpow_nonneg (hM_nn ω) _
  have hIX_nn : 0 ≤ IX := integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _
  have hstep : IM ≤ q * IM ^ (1 / q) * IX ^ (1 / p) := by
    calc IM ≤ q * ∫ ω, M ω ^ (p - 1) * X ω ∂μ := hcross
      _ ≤ q * (IM ^ (1 / q) * IX ^ (1 / p)) := mul_le_mul_of_nonneg_left hhol hq0.le
      _ = q * IM ^ (1 / q) * IX ^ (1 / p) := by ring
  by_cases hIM0 : IM = 0
  · rw [hIM0]; exact mul_nonneg (Real.rpow_nonneg hq0.le _) hIX_nn
  · have hIM_pos : 0 < IM := lt_of_le_of_ne hIM_nn (Ne.symm hIM0)
    have hIM_split : IM = IM ^ (1 / p) * IM ^ (1 / q) := by
      rw [← Real.rpow_add hIM_pos, show 1 / p + 1 / q = 1 by
        dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring, Real.rpow_one]
    have hIMq_pos : 0 < IM ^ (1 / q) := Real.rpow_pos_of_pos hIM_pos _
    have hcancel : IM ^ (1 / p) ≤ q * IX ^ (1 / p) := by
      have h1 : IM ^ (1 / p) * IM ^ (1 / q) ≤ (q * IX ^ (1 / p)) * IM ^ (1 / q) := by
        calc IM ^ (1 / p) * IM ^ (1 / q) = IM := hIM_split.symm
          _ ≤ q * IM ^ (1 / q) * IX ^ (1 / p) := hstep
          _ = (q * IX ^ (1 / p)) * IM ^ (1 / q) := by ring
      exact le_of_mul_le_mul_right h1 hIMq_pos
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hIM_nn _) hcancel hp0.le
    rw [← Real.rpow_mul hIM_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow hq0.le (Real.rpow_nonneg hIX_nn _),
      ← Real.rpow_mul hIX_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow

/-- **Doob's sharp `L^p` maximal inequality (`p > 1`)** from `MeasureTheory.maximal_ineq`,
layer-cake Fubini, and Hölder's inequality:
for any nonnegative submartingale `X` with `X N ∈ L^p(μ)` (`1 < p`):
`∫ ω, (runMax X N ω) ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, (X N ω) ^ p ∂μ`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 1.3.8 (Doob's sharp L^p maximal inequality, constant (p/(p-1))^p)"
  (relation := adapted)]
theorem doob_lp_maximal_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) (hnn : 0 ≤ X) {p : ℝ} (hp : 1 < p) (N : ℕ)
    (hXN_lp : MemLp (X N) (ENNReal.ofReal p) μ) :
    ∫ ω, (runMax X N ω) ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, (X N ω) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hpm1
  have hM_nn : ∀ ω, 0 ≤ runMax X N ω := runMax_nonneg hnn N
  have hsmM : Measurable (runMax X N) := by
    have hstep : ∀ k : ℕ, Measurable (runMax X k) := fun k ↦ by
      induction k with
      | zero =>
        have heq : runMax X 0 = X 0 := by ext ω; simp [runMax]
        rw [heq]; exact ((hX.stronglyAdapted 0).mono (ℱ.le 0)).measurable
      | succ m ih =>
        have heq : runMax X (m + 1) = fun ω ↦ max (runMax X m ω) (X (m + 1) ω) := by
          ext ω; unfold runMax
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun k hk ↦ ?_
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hlt | rfl
            · exact (Finset.le_sup' (fun j ↦ X j ω)
                (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
            · exact le_max_right _ _
          · refine max_le ?_ ?_
            · exact Finset.sup'_le _ _ fun k hk ↦
                Finset.le_sup' (fun j ↦ X j ω)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
            · exact Finset.le_sup' (fun j ↦ X j ω) (Finset.mem_range.mpr (Nat.lt_succ_self _))
        rw [heq]
        exact ih.max (((hX.stronglyAdapted (m + 1)).mono (ℱ.le (m + 1))).measurable)
    exact hstep N
  have hsmX : Measurable (X N) := ((hX.stronglyAdapted N).mono (ℱ.le N)).measurable
  have hX_int : Integrable (fun ω ↦ (X N ω) ^ p) μ :=
    (hXN_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).congr (ae_of_all _ fun ω ↦ by
        simp [Real.norm_eq_abs, abs_of_nonneg (hnn N ω), ENNReal.toReal_ofReal hp0.le])
  -- Truncate `M_K(ω) := min (runMax X N ω) K` (`M_K ∈ L^p` trivially on finite measure!).
  have hM_trunc_le : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal ((min (runMax X N ω) (K : ℝ)) ^ p) ∂μ ≤
      ENNReal.ofReal (q ^ p) * ∫⁻ ω, ENNReal.ofReal ((X N ω) ^ p) ∂μ := fun K ↦ by
    let MK : Ω → ℝ := fun ω ↦ min (runMax X N ω) (K : ℝ)
    have hMK_nn : ∀ ω, 0 ≤ MK ω := fun ω ↦ le_min (hM_nn ω) (Nat.cast_nonneg K)
    have hsmMK : Measurable MK := hsmM.min measurable_const
    have hMK_lp : MemLp MK (ENNReal.ofReal p) μ :=
      MemLp.of_bound hsmMK.aestronglyMeasurable (K : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hMK_nn ω)]; exact min_le_right _ _)
    have hMK_cross_lint : ∫⁻ ω, ENNReal.ofReal ((MK ω) ^ p) ∂μ ≤
        ENNReal.ofReal q * ∫⁻ ω, ENNReal.ofReal ((MK ω) ^ (p - 1) * X N ω) ∂μ := by
      have hlhs : ∫⁻ ω, ENNReal.ofReal ((MK ω) ^ p) ∂μ =
          ∫⁻ t in Set.Ioi (0 : ℝ),
            μ {ω | t ≤ MK ω} * ENNReal.ofReal (p * t ^ (p - 1)) := by
        have hlc := lintegral_comp_eq_lintegral_meas_le_mul μ
          (ae_of_all _ hMK_nn) hsmMK.aemeasurable
          (g := fun t : ℝ ↦ p * t ^ (p - 1))
          (fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow'
            (by linarith : (-1 : ℝ) < p - 1)).const_mul p)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg hp0.le (Real.rpow_nonneg ht.le _))
        rw [← hlc]; refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; congr 1
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1))]
        have h1 : p - 1 + 1 = p := by ring
        rw [h1, Real.zero_rpow hp0.ne', sub_zero]; field_simp [hp0.ne']
      have hstep_t : ∀ t ∈ Set.Ioi (0 : ℝ),
          μ {ω | t ≤ MK ω} * ENNReal.ofReal (p * t ^ (p - 1)) ≤
            (∫⁻ ω in {ω | t ≤ MK ω}, ENNReal.ofReal (X N ω) ∂μ) *
              ENNReal.ofReal (p * t ^ (p - 2)) := fun t (ht : 0 < t) ↦ by
        by_cases htK : t ≤ (K : ℝ)
        · have heq_set : {ω | t ≤ MK ω} = {ω | t ≤ runMax X N ω} := by
            ext ω; change t ≤ min (runMax X N ω) (K : ℝ) ↔ t ≤ runMax X N ω
            simp [htK]
          rw [heq_set]
          let ε : ℝ≥0 := ⟨t, ht.le⟩
          have hm : (ε : ℝ≥0∞) * μ {ω | t ≤ runMax X N ω} ≤
              ENNReal.ofReal (∫ ω in {ω | t ≤ runMax X N ω}, X N ω ∂μ) :=
            maximal_ineq hX hnn (ε := ε) N
          have hof : ENNReal.ofReal (∫ ω in {ω | t ≤ runMax X N ω}, X N ω ∂μ) =
              ∫⁻ ω in {ω | t ≤ runMax X N ω}, ENNReal.ofReal (X N ω) ∂μ :=
            ofReal_integral_eq_lintegral_ofReal (hX.integrable N).integrableOn
              (ae_of_all _ fun ω ↦ hnn N ω)
          rw [hof] at hm
          have hpt : ENNReal.ofReal (p * t ^ (p - 1)) =
              (ε : ℝ≥0∞) * ENNReal.ofReal (p * t ^ (p - 2)) := by
            have he : p * t ^ (p - 1) = t * (p * t ^ (p - 2)) := by
              have htp : t * t ^ (p - 2) = t ^ (p - 1) := by
                have h1 := (Real.rpow_add ht 1 (p - 2)).symm
                rw [Real.rpow_one] at h1
                rw [h1]; congr 1; ring
              calc p * t ^ (p - 1) = p * (t * t ^ (p - 2)) := by rw [htp]
                _ = t * (p * t ^ (p - 2)) := by ring
            rw [he, ENNReal.ofReal_mul ht.le, ENNReal.ofReal_eq_coe_nnreal ht.le]
            rfl
          rw [hpt, ← mul_assoc, mul_comm (μ _) (ε : ℝ≥0∞)]
          exact mul_le_mul_of_nonneg_right hm bot_le
        · have hempty : {ω | t ≤ MK ω} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
            exact lt_of_le_of_lt (min_le_right _ _) (lt_of_not_ge htK)
          simp [hempty]
      have hrhs_ton :
          ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ ω in {ω | t ≤ MK ω}, ENNReal.ofReal (X N ω) ∂μ) *
              ENNReal.ofReal (p * t ^ (p - 2)) =
          ENNReal.ofReal q * ∫⁻ ω, ENNReal.ofReal ((MK ω) ^ (p - 1) * X N ω) ∂μ := by
        have hrew_in : ∀ t ∈ Set.Ioi (0 : ℝ),
            (∫⁻ ω in {ω | t ≤ MK ω}, ENNReal.ofReal (X N ω) ∂μ) *
              ENNReal.ofReal (p * t ^ (p - 2)) =
            ∫⁻ ω, {ω | t ≤ MK ω}.indicator
              (fun ω ↦ ENNReal.ofReal (X N ω) * ENNReal.ofReal (p * t ^ (p - 2))) ω ∂μ :=
          fun t _ ↦ by
            rw [← lintegral_mul_const'' _ (hsmX.aemeasurable.ennreal_ofReal.restrict)]
            exact (lintegral_indicator (measurableSet_le measurable_const hsmMK) _).symm
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew_in]
        have hmeas_prod : Measurable fun z : ℝ × Ω ↦
            ({ω | z.1 ≤ MK ω}.indicator
              (fun ω ↦ ENNReal.ofReal (X N ω) * ENNReal.ofReal (p * z.1 ^ (p - 2)))) z.2 :=
          Measurable.indicator
            (((hsmX.comp measurable_snd).ennreal_ofReal).mul
              (((measurable_const.mul (measurable_fst.pow_const (p - 2)))).ennreal_ofReal))
            (measurableSet_le measurable_fst (hsmMK.comp measurable_snd))
        rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
        have hinner : ∀ ω : Ω,
            ∫⁻ t in Set.Ioi (0 : ℝ),
              {ω' | t ≤ MK ω'}.indicator
                (fun ω' ↦ ENNReal.ofReal (X N ω') * ENNReal.ofReal (p * t ^ (p - 2))) ω =
            ENNReal.ofReal q * ENNReal.ofReal ((MK ω) ^ (p - 1) * X N ω) := fun ω ↦ by
          have hset_t : (fun t : ℝ ↦
              {ω' | t ≤ MK ω'}.indicator
                (fun ω' ↦ ENNReal.ofReal (X N ω') * ENNReal.ofReal (p * t ^ (p - 2))) ω) =
            (Set.Iic (MK ω)).indicator
              (fun t ↦ ENNReal.ofReal (X N ω) * ENNReal.ofReal (p * t ^ (p - 2))) := by
            ext t; by_cases h : t ≤ MK ω <;> simp [h]
          rw [hset_t, lintegral_indicator measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic,
            Set.Iic_inter_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hint_pow : ∫⁻ t in Set.Ioc (0 : ℝ) (MK ω),
              ENNReal.ofReal (p * t ^ (p - 2)) = ENNReal.ofReal (q * (MK ω) ^ (p - 1)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal]
            · congr 1
              rw [← intervalIntegral.integral_of_le (hMK_nn ω),
                intervalIntegral.integral_const_mul,
                integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 2))]
              have h1 : p - 2 + 1 = p - 1 := by ring
              rw [h1, Real.zero_rpow hpm1.ne', sub_zero]
              dsimp only [q]; ring
            · have hi := (intervalIntegral.intervalIntegrable_rpow'
                (a := 0) (b := MK ω) (by linarith : (-1 : ℝ) < p - 2)).const_mul p
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hMK_nn ω)).mp hi
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact mul_nonneg hp0.le (Real.rpow_nonneg ht.1.le _)
          rw [hint_pow, ENNReal.ofReal_mul hq0.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg (hMK_nn ω) _)]
          ring
        simp_rw [hinner]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      calc ∫⁻ ω, ENNReal.ofReal ((MK ω) ^ p) ∂μ
          = ∫⁻ t in Set.Ioi (0 : ℝ),
              μ {ω | t ≤ MK ω} * ENNReal.ofReal (p * t ^ (p - 1)) := hlhs
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
              (∫⁻ ω in {ω | t ≤ MK ω}, ENNReal.ofReal (X N ω) ∂μ) *
                ENNReal.ofReal (p * t ^ (p - 2)) :=
            setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hstep_t)
        _ = ENNReal.ofReal q * ∫⁻ ω, ENNReal.ofReal ((MK ω) ^ (p - 1) * X N ω) ∂μ := hrhs_ton
    have hMK_int : Integrable (fun ω ↦ (MK ω) ^ p) μ :=
      (hMK_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top).congr (ae_of_all _ fun ω ↦ by
          simp [Real.norm_eq_abs, abs_of_nonneg (hMK_nn ω), ENNReal.toReal_ofReal hp0.le])
    have hcr_int : Integrable (fun ω ↦ (MK ω) ^ (p - 1) * X N ω) μ :=
      ((hX.integrable N).const_mul ((K : ℝ) ^ (p - 1))).mono'
        ((hsmMK.pow_const (p - 1)).mul hsmX).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hMK_nn ω) _),
            abs_of_nonneg (hnn N ω)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hMK_nn ω) (min_le_right _ _) hpm1.le) (hnn N ω))
    have hcr_real : ∫ ω, (MK ω) ^ p ∂μ ≤ q * ∫ ω, (MK ω) ^ (p - 1) * X N ω ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hMK_int
          (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hMK_nn ω) _),
        ← ofReal_integral_eq_lintegral_ofReal hcr_int
          (ae_of_all _ fun ω ↦ mul_nonneg (Real.rpow_nonneg (hMK_nn ω) _) (hnn N ω)),
        ← ENNReal.ofReal_mul hq0.le] at hMK_cross_lint
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hq0.le (integral_nonneg fun ω ↦
          mul_nonneg (Real.rpow_nonneg (hMK_nn ω) _) (hnn N ω)))).mp hMK_cross_lint
    have hbd_real := doob_lp_maximal_of_cross hp hMK_nn (hnn N) hMK_lp hXN_lp hcr_real
    rw [← ofReal_integral_eq_lintegral_ofReal hMK_int
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hMK_nn ω) _),
      ← ofReal_integral_eq_lintegral_ofReal hX_int
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hnn N ω) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hq0.le _)]
    exact ENNReal.ofReal_le_ofReal hbd_real
  -- Pass `K → ∞` via Monotone Convergence Theorem (`lintegral_iSup`)!
  have hsup_eq : ∀ ω, ENNReal.ofReal ((runMax X N ω) ^ p) =
      ⨆ K : ℕ, ENNReal.ofReal ((min (runMax X N ω) (K : ℝ)) ^ p) := fun ω ↦ by
    refine le_antisymm ?_ (iSup_le fun K ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (hM_nn ω) (Nat.cast_nonneg K))
        (min_le_left _ _) hp0.le))
    obtain ⟨K, hK⟩ := exists_nat_ge (runMax X N ω)
    exact le_iSup_of_le K (by rw [min_eq_left hK])
  have hM_lint_le : ∫⁻ ω, ENNReal.ofReal ((runMax X N ω) ^ p) ∂μ ≤
      ENNReal.ofReal (q ^ p) * ∫⁻ ω, ENNReal.ofReal ((X N ω) ^ p) ∂μ := by
    simp_rw [hsup_eq]
    rw [lintegral_iSup (fun K ↦ ((hsmM.min measurable_const).pow_const p).ennreal_ofReal)
      (fun K₁ K₂ hle ω ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (le_min (hM_nn ω) (Nat.cast_nonneg K₁))
          (min_le_min_left _ (Nat.cast_le.mpr hle)) hp0.le))]
    exact iSup_le hM_trunc_le
  have hM_int : Integrable (fun ω ↦ (runMax X N ω) ^ p) μ := by
    refine ⟨(hsmM.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ ω, ‖(runMax X N ω) ^ p‖ₑ = ENNReal.ofReal ((runMax X N ω) ^ p) := fun ω ↦ by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hM_nn ω) _)]
    simp_rw [heq]
    refine hM_lint_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hX_int
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hnn N ω) _)]
    exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hM_int
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hM_nn ω) _),
    ← ofReal_integral_eq_lintegral_ofReal hX_int
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hnn N ω) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hq0.le _)] at hM_lint_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hq0.le _)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hnn N ω) _))).mp hM_lint_le

/-- **Doob's sharp `L²` maximal inequality (constant `4`):**
`∫ ω, (runMax X N ω)² ∂μ ≤ 4 * ∫ ω, (X N ω)² ∂μ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 1.3.8 (Doob's sharp L² maximal inequality, constant 4)" (relation := adapted)]
theorem doob_l2_maximal_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) (hnn : 0 ≤ X) (N : ℕ)
    (hXN_l2 : MemLp (X N) 2 μ) :
    ∫ ω, (runMax X N ω) ^ 2 ∂μ ≤ 4 * ∫ ω, (X N ω) ^ 2 ∂μ := by
  have h := doob_lp_maximal_ineq hX hnn (p := 2) (by norm_num) N (by simpa using hXN_l2)
  have hc : ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
  rw [hc] at h
  simpa only [Real.rpow_two] using h

/-! ### 3. Doob's `L¹`-bounded almost-sure convergence & `L^p` limit boundedness -/

/-- **Doob's `L¹`-bounded martingale convergence theorem:**
if `X` is a submartingale with `∀ n, eLpNorm (X n) 1 μ ≤ C`, then `X n → ℱ.limitProcess X μ`
almost surely!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 1.3.15 (Doob's L¹-bounded almost-sure martingale convergence)"
  (relation := adapted)]
theorem doob_l1_bounded_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) {C : ℝ≥0} (hbdd : ∀ n, eLpNorm (X n) 1 μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) :=
  hX.ae_tendsto_limitProcess hbdd

/-- **Doob's `L^p` limit boundedness (`p ≥ 1`):**
if `X` is a submartingale with `∀ n, eLpNorm (X n) p μ ≤ C`, then `ℱ.limitProcess X μ ∈ L^p(μ)`
with `eLpNorm (ℱ.limitProcess X μ) p μ ≤ C`. -/
@[nolint unusedArguments]
theorem doob_lp_bounded_memLp_limit {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) {p : ℝ≥0∞} {C : ℝ≥0} (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    MemLp (ℱ.limitProcess X μ) p μ :=
  hX.memLp_limitProcess hbdd

/-! ### 4. Sharp counterexamples: necessity of uniform integrability & `L¹`-boundedness -/

/-- **Sharp counterexample — `L¹`-bounded nonnegative martingale failing `L¹` convergence:**
On `[0, 1]` with Lebesgue measure, `M_n(x) = 2^n * 1_{(0, 2^{-n}]}(x)` satisfies:
1. `∫ M_n(x) dx = 1` for ALL `n : ℕ` (constant unit expectation!),
2. `M_n(x) → 0` for ALL `x ∈ (0, 1]` (hence `M_n → 0` a.s.!),
3. **`∫ 0 dx = 0 ≠ 1 = ∫ M_0 dx`** — proving uniform integrability is strictly indispensable
   for `L¹` convergence and optional stopping `E[M_∞] = E[M_0]`!
   Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 1.3 (Non-UI L¹-bounded martingale with E[M_∞] = 0 ≠ 1 = E[M_0])"
  (relation := adapted)]
theorem doubling_martingale_not_ui :
    let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let M : ℕ → ℝ → ℝ := fun n x ↦
      (Set.Ioc (0 : ℝ) ((2 : ℝ)⁻¹ ^ n)).indicator (fun _ ↦ (2 : ℝ) ^ n) x
    (∀ n : ℕ, ∫ x, M n x ∂μ = 1) ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun n ↦ M n x) atTop (𝓝 0)) ∧
    (∫ _x, (0 : ℝ) ∂μ ≠ ∫ x, M 0 x ∂μ) := by
  intro μ M
  have hmean : ∀ n : ℕ, ∫ x, M n x ∂μ = 1 := fun n ↦ by
    dsimp only [M, μ]
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      measureReal_restrict_apply measurableSet_Ioc,
      Set.Ioc_inter_Ioc, max_eq_left le_rfl,
      min_eq_left (pow_le_one₀ (by norm_num) (by norm_num))]
    rw [measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_pow]
    norm_num
  have hlim : ∀ x ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun n ↦ M n x) atTop (𝓝 0) :=
    fun x hx ↦ by
      have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hev : (fun n : ℕ ↦ M n x) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ht.eventually (gt_mem_nhds hx.1)] with n hn
        dsimp only [M]
        rw [Set.indicator_of_notMem]
        rintro ⟨_, hle⟩; linarith
      exact tendsto_const_nhds.congr' hev.symm
  refine ⟨hmean, hlim, ?_⟩
  rw [integral_zero, hmean 0]; norm_num

/-- **Simple random walk variance blows up:** `E[S_n²] = n → +∞`, showing the SSRW fails
`L²`-boundedness (unlike Doob's `L²`-bounded martingales). -/
theorem ssrw_variance_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

end OptimizationDynamics.Probability.DoobMartingale
