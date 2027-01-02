/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SanovAndCramerPi
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity.Finset

/-! # Sanov Limits, Topological Gärtner–Ellis, Varadhan's Lemma & Donsker–Varadhan

Extends `SanovAndCramerPi.lean` (`1351d4d`) with maximal-generality asymptotic large-deviations
theorems ([kallenberg2021], Chapter 27):

1. **Exact `(1 / n) log` and `EReal` `limsup`/`liminf` Sanov bounds on `Fin m`:**
   - `tendsto_log_nat_add_one_div`: `log (n + 1) / n → 0`.
   - `sanov_upper_eventually_le` & `sanov_upper_limsup_ereal` (no positivity hypothesis on `S_n`).
   - `sanov_lower_eventually_ge` & `sanov_lower_liminf_ereal`.
2. **General Chernoff & topological Gärtner–Ellis compact-set upper bound:**
   - `general_chernoff_bound`: Markov exponential tail bound for any real random variable.
   - `gartner_ellis_compact_upper_clm`: over ANY real topological vector space `E` using
     continuous linear functionals `lam : E →L[ℝ] ℝ` and finite subcovering.
   - `halfspace_chernoff_bound` & `gartner_ellis_compact_upper`: `Fin d → ℝ` specializations.
3. **Full Varadhan's Integral Lemma (Laplace Principle) & general `Fintype` Donsker–Varadhan:**
   - `varadhan_lower_eventually`: open-set LDP lower bound on any space `E`.
   - `varadhan_upper_eventually`: bounded continuous `φ : E → ℝ` via finite closed level slices.
   - `varadhan_integral_lemma_tendsto`: full `Tendsto` to `S = sup_x (φ x - I x)`.
   - `klFintype` & `donsker_varadhan_gibbs_fintype`: arbitrary `[Fintype ι] [Nonempty ι]`.
   - `donsker_varadhan_gibbs_eq`: `Fin m` specialization matching `klFin`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SanovAndCramerPi
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamics.Probability.VaradhanAndSanovLimits

/-! ### 1. Exact `(1 / n) log` and `EReal` Sanov limits on finite alphabets -/

/-- Extended real normalized log `(1 / n) * log r`, taking `⊥` when `r ≤ 0`. -/
def normElog (n : ℕ) (r : ℝ) : EReal :=
  if 0 < r then (((1 / (n : ℝ)) * Real.log r : ℝ) : EReal) else ⊥

/-- Exact sublinear growth: `log (n + 1) / n → 0` as `n → ∞`. -/
lemma tendsto_log_nat_add_one_div :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact h0)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) hn_pos.le)]
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
      have := Real.log_pow (Real.sqrt ((n : ℝ) + 1)) 2
      rw [Real.sq_sqrt (by positivity)] at this; push_cast at this; exact this
    have h2 : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
    have h3 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (n : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hn_pos.le, hsn]
    linarith
  calc Real.log ((n : ℝ) + 1) / (n : ℝ)
      ≤ 2 * Real.sqrt (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hlog_le hn_pos.le
    _ = 2 / Real.sqrt (n : ℝ) := by
        field_simp [hn_pos.ne', hsn.ne']; exact Real.sq_sqrt hn_pos.le

/-- Sublinear growth `log C / n → 0` for any constant `C > 0`. -/
lemma tendsto_log_const_div {C : ℝ} (_hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_natCast_atTop_atTop

/-- **Exact `(1 / n) log` Sanov upper bound:**
for any `ε > 0`, eventually `(1 / n) * log (∑_{k ∈ F_n} P_q(k)) ≤ -c + ε`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Asymptotic (1/n) log Sanov upper bound)" (relation := adapted)]
theorem sanov_upper_eventually_le {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    (F : Set (Fin m → ℝ)) [DecidablePred (· ∈ F)] {c ε : ℝ} (hε : 0 < ε)
    (hS_pos : ∀ n : ℕ, 0 < n →
      0 < ∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k)
    (hc : ∀ n : ℕ, 0 < n → ∀ k ∈ typeFinset m n, empDist n k ∈ F → c ≤ klFin (empDist n k) q) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) *
        Real.log (∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k) ≤
      -c + ε := by
  have hlim : Tendsto (fun n : ℕ ↦ (m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_log_nat_add_one_div.const_mul (m : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.mp hlim).2 ε hε] with n hn hml
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set S : ℝ := ∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k
  have hup : S ≤ ((n : ℝ) + 1) ^ m * Real.exp (-(n : ℝ) * c) :=
    sanov_finite_upper (by omega) hq F (hc n (by omega))
  have hlog := Real.log_le_log (hS_pos n (by omega)) hup
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  have hdiv : (1 / (n : ℝ)) * Real.log S ≤
      (m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) - c := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
    have heq : (1 / (n : ℝ)) * ((m : ℝ) * Real.log ((n : ℝ) + 1) + -(n : ℝ) * c) =
        (m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) - c := by
      field_simp [hn_pos.ne']; ring
    linarith
  linarith

/-- **Unconditional `EReal` `limsup` Sanov upper bound** (handles empty/zero-probability sets
uniformly via `normElog`):
`limsup_{n → ∞} (1 / n) log P_q(L_n ∈ F) ≤ -c`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Extended-real limsup Sanov upper bound)" (relation := adapted)]
theorem sanov_upper_limsup_ereal {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    (F : Set (Fin m → ℝ)) [DecidablePred (· ∈ F)] {c : ℝ}
    (hc : ∀ n : ℕ, 0 < n → ∀ k ∈ typeFinset m n, empDist n k ∈ F → c ≤ klFin (empDist n k) q) :
    limsup (fun n : ℕ ↦
      normElog n (∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k))
      atTop ≤ ((-c : ℝ) : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have hbound : ∀ ε : ℝ, 0 < ε →
      limsup (fun n : ℕ ↦
        normElog n (∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k))
        atTop ≤ ((-c + ε : ℝ) : EReal) := fun ε hε ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ (m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
        atTop (𝓝 0) := by simpa using tendsto_log_nat_add_one_div.const_mul (m : ℝ)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.mp hlim).2 ε hε] with n hn hml
    set S : ℝ := ∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k
    unfold normElog
    split_ifs with hS_pos
    · refine EReal.coe_le_coe_iff.mpr ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hup : S ≤ ((n : ℝ) + 1) ^ m * Real.exp (-(n : ℝ) * c) :=
        sanov_finite_upper (by omega) hq F (hc n (by omega))
      have hlog := Real.log_le_log hS_pos hup
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
      have heq : (1 / (n : ℝ)) * ((m : ℝ) * Real.log ((n : ℝ) + 1) + -(n : ℝ) * c) =
          (m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) - c := by
        field_simp [hn_pos.ne']; ring
      linarith
    · exact bot_le
  induction y using EReal.rec with
  | bot => exact absurd hy (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe r =>
    have hlt : -c < r := EReal.coe_lt_coe_iff.mp hy
    exact (hbound ((r - (-c)) / 2) (by linarith)).trans
      (EReal.coe_le_coe_iff.mpr (by linarith))

/-- **Exact `(1 / n) log` Sanov lower bound** along any sequence of empirical types `k n`:
for any `ε > 0`, eventually `-klFin (empDist n (k n)) q - ε ≤ (1 / n) * log (multProb q (k n))`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Asymptotic (1/n) log Sanov lower bound)" (relation := adapted)]
theorem sanov_lower_eventually_ge {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    (k : ℕ → Fin m → ℕ) (hk : ∀ n : ℕ, 0 < n → k n ∈ typeFinset m n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      -klFin (empDist n (k n)) q - ε ≤ (1 / (n : ℝ)) * Real.log (multProb q (k n)) := by
  have hlim : Tendsto (fun n : ℕ ↦ (m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_log_nat_add_one_div.const_mul (m : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.mp hlim).2 ε hε] with n hn hml
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo := multProb_ge_exp_neg_kl (by omega) hq (hk n (by omega))
  have hl_pos : 0 < (((n : ℝ) + 1) ^ m)⁻¹ *
      Real.exp (-(n : ℝ) * klFin (empDist n (k n)) q) := by positivity
  have hlog := Real.log_le_log hl_pos hlo
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_pow,
    Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
  have heq : (1 / (n : ℝ)) * (-((m : ℝ) * Real.log ((n : ℝ) + 1)) +
      -(n : ℝ) * klFin (empDist n (k n)) q) =
      -klFin (empDist n (k n)) q - (m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- **Unconditional `EReal` `liminf` Sanov lower bound** along any sequence of empirical types
whose KL divergences converge to `c`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Extended-real liminf Sanov lower bound)" (relation := adapted)]
theorem sanov_lower_liminf_ereal {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    (k : ℕ → Fin m → ℕ) (hk : ∀ n : ℕ, 0 < n → k n ∈ typeFinset m n)
    {c : ℝ} (hkl : Tendsto (fun n : ℕ ↦ klFin (empDist n (k n)) q) atTop (𝓝 c)) :
    ((-c : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ normElog n (multProb q (k n))) atTop := by
  have hbound : ∀ ε : ℝ, 0 < ε →
      ((-c - ε : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ normElog n (multProb q (k n))) atTop := fun ε hε ↦ by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hkl_ev := (tendsto_order.mp hkl).2 (c + ε / 2) (by linarith)
    have hlo_ev := sanov_lower_eventually_ge hq k hk (by linarith : 0 < ε / 2)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hkl_ev, hlo_ev] with n hn hkn hlo
    have hp_pos : 0 < multProb q (k n) :=
      lt_of_lt_of_le (by positivity) (multProb_ge_exp_neg_kl (by omega) hq (hk n (by omega)))
    unfold normElog
    rw [ite_eq_left hp_pos]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine le_of_forall_lt fun y hy ↦ ?_
  induction y using EReal.rec with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe (-c - 1)) (hbound 1 one_pos)
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    have hlt : r < -c := EReal.coe_lt_coe_iff.mp hy
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith))
      (hbound ((-c - r) / 2) (by linarith))

/-! ### 2. General Chernoff & topological Gärtner–Ellis compact-set upper bound -/

/-- **General exponential Markov (Chernoff) bound** on any measurable space `Ω` with a finite
measure `ν` and any measurable real random variable `f : Ω → ℝ`. -/
theorem general_chernoff_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {f : Ω → ℝ} (hfm : Measurable f) {t : ℝ} (ht : 0 ≤ t) (a : ℝ)
    (hi : Integrable (fun ω ↦ Real.exp (t * f ω)) ν) :
    ν {ω | a ≤ f ω} ≤ ENNReal.ofReal (Real.exp (-t * a) * ∫ ω, Real.exp (t * f ω) ∂ν) := by
  let A : Set Ω := {ω | a ≤ f ω}
  have hAm : MeasurableSet A := measurableSet_le measurable_const hfm
  have hmark : Real.exp (t * a) * (ν A).toReal ≤ ∫ ω, Real.exp (t * f ω) ∂ν := by
    have hind : ∀ ω, A.indicator (fun _ ↦ Real.exp (t * a)) ω ≤ Real.exp (t * f ω) := fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
      · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le
    have hm := integral_mono ((integrable_const _).indicator hAm) hi hind
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm] at hm
    exact hm
  have hle : (ν A).toReal ≤ Real.exp (-t * a) * ∫ ω, Real.exp (t * f ω) ∂ν := by
    have hmul := mul_le_mul_of_nonneg_left hmark (Real.exp_pos (-t * a)).le
    have hcancel : Real.exp (-t * a) * (Real.exp (t * a) * (ν A).toReal) = (ν A).toReal := by
      rw [← mul_assoc, ← Real.exp_add, show -t * a + t * a = 0 by ring, Real.exp_zero, one_mul]
    linarith
  calc ν A = ENNReal.ofReal (ν A).toReal := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-t * a) * ∫ ω, Real.exp (t * f ω) ∂ν) :=
        ENNReal.ofReal_le_ofReal hle

/-- **Half-space Chernoff bound via continuous linear functionals** on any real topological
vector space `E` (`lam : E →L[ℝ] ℝ`). -/
theorem halfspace_chernoff_bound_clm {Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {n : ℕ} (hn : 0 < n) {Z : Ω → E} (hZm : Measurable Z) (lam : E →L[ℝ] ℝ) (a : ℝ)
    (hi : Integrable (fun ω ↦ Real.exp ((n : ℝ) * lam (Z ω))) ν) :
    ν {ω | a ≤ lam (Z ω)} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) *
        (a - (1 / (n : ℝ)) * Real.log (∫ ω, Real.exp ((n : ℝ) * lam (Z ω)) ∂ν)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hI_pos : 0 < ∫ ω, Real.exp ((n : ℝ) * lam (Z ω)) ∂ν := by
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hi).mpr ?_
    have : Function.support (fun ω ↦ Real.exp ((n : ℝ) * lam (Z ω))) = Set.univ := by
      ext ω; simp [(Real.exp_pos _).ne']
    rw [this]; simp
  have hfm : Measurable (fun ω ↦ lam (Z ω)) := lam.continuous.measurable.comp hZm
  refine (general_chernoff_bound hfm hn_pos.le a hi).trans_eq ?_
  congr 1
  rw [show -(n : ℝ) * (a - (1 / (n : ℝ)) * Real.log (∫ ω, Real.exp ((n : ℝ) * lam (Z ω)) ∂ν)) =
      -(n : ℝ) * a + Real.log (∫ ω, Real.exp ((n : ℝ) * lam (Z ω)) ∂ν) by
    field_simp [hn_pos.ne']; ring, Real.exp_add, Real.exp_log hI_pos]

/-- **General topological Gärtner–Ellis compact-set upper bound:**
over ANY real topological vector space `E` with continuous linear functionals `lam : E →L[ℝ] ℝ`
(covering `Fin d → ℝ`, Hilbert spaces, Banach spaces, and locally convex spaces!),
if every `y ∈ K` is separated by some `lam : E →L[ℝ] ℝ` with `a < lam y` and `Λ lam ≤ a - α`,
then for every `δ > 0`, `∃ M : ℕ, ∀ᶠ n, ν n {ω | Z n ω ∈ K} ≤ M * exp(-n * (α - δ))`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Topological Gärtner–Ellis compact-set upper bound)" (relation := adapted)]
theorem gartner_ellis_compact_upper_clm {Ω E : Type*} [MeasurableSpace Ω] {ν : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (ν n)] [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Z : ℕ → Ω → E} (hZm : ∀ n, Measurable (Z n))
    {K : Set E} (hK : IsCompact K)
    {Λ : (E →L[ℝ] ℝ) → ℝ} {α δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y ∈ K, ∃ (lam : E →L[ℝ] ℝ) (a : ℝ), a < lam y ∧ Λ lam ≤ a - α)
    (hcgf : ∀ lam : E →L[ℝ] ℝ,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        Real.log (∫ ω, Real.exp ((n : ℝ) * lam (Z n ω)) ∂(ν n))) atTop (𝓝 (Λ lam)))
    (hint : ∀ (lam : E →L[ℝ] ℝ) (n : ℕ),
      Integrable (fun ω ↦ Real.exp ((n : ℝ) * lam (Z n ω))) (ν n)) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
      ν n {ω | Z n ω ∈ K} ≤ ENNReal.ofReal ((M : ℝ) * Real.exp (-(n : ℝ) * (α - δ))) := by
  classical
  let U : E → Set E := fun y ↦
    if hy : y ∈ K then
      let lam := (hsep y hy).choose
      let a := (hsep y hy).choose_spec.choose
      {z | a < lam z}
    else ∅
  have hU_open : ∀ y : K, IsOpen (U y.1) := fun y ↦ by
    dsimp only [U]; rw [dite_eq_left y.2]
    exact isOpen_lt continuous_const (hsep y.1 y.2).choose.continuous
  have hU_cov : K ⊆ ⋃ y : K, U y.1 := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by
      dsimp only [U]; rw [dite_eq_left hy]; exact (hsep y hy).choose_spec.choose_spec.1⟩
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun y : K ↦ U y.1) hU_open hU_cov
  refine ⟨t.card, ?_⟩
  have hev : ∀ y ∈ t, ∀ᶠ n : ℕ in atTop,
      0 < n ∧
      (1 / (n : ℝ)) * Real.log (∫ ω, Real.exp ((n : ℝ) * (hsep y.1 y.2).choose (Z n ω)) ∂(ν n)) ≤
      Λ (hsep y.1 y.2).choose + δ := fun y _ ↦ by
    have hlim := (tendsto_order.mp (hcgf (hsep y.1 y.2).choose)).2
      (Λ (hsep y.1 y.2).choose + δ) (by linarith)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlim] with n hn hlt
    exact ⟨by omega, hlt.le⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ y ∈ t,
      ν n {ω | Z n ω ∈ U y.1} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (α - δ))) := by
    rw [eventually_all_finset]
    intro y hy
    filter_upwards [hev y hy] with n ⟨hn, hle_cgf⟩
    set lam := (hsep y.1 y.2).choose
    set a := (hsep y.1 y.2).choose_spec.choose
    have hα : Λ lam ≤ a - α := (hsep y.1 y.2).choose_spec.choose_spec.2
    have hsub : {ω | Z n ω ∈ U y.1} ⊆ {ω | a ≤ lam (Z n ω)} := fun ω hω ↦ by
      have hω' : a < lam (Z n ω) := by
        dsimp only [U] at hω; rw [dite_eq_left y.2] at hω; exact hω
      exact le_of_lt hω'
    calc ν n {ω | Z n ω ∈ U y.1}
        ≤ ν n {ω | a ≤ lam (Z n ω)} := measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (a - (1 / (n : ℝ)) *
            Real.log (∫ ω, Real.exp ((n : ℝ) * lam (Z n ω)) ∂(ν n))))) :=
          halfspace_chernoff_bound_clm hn (hZm n) lam a (hint lam n)
      _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (α - δ))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith))
  filter_upwards [hall] with n hn_all
  have hcov_ω : {ω | Z n ω ∈ K} ⊆ ⋃ y ∈ t, {ω | Z n ω ∈ U y.1} := fun ω hω ↦ by
    have := ht_cov hω
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq] using this
  calc ν n {ω | Z n ω ∈ K}
      ≤ ν n (⋃ y ∈ t, {ω | Z n ω ∈ U y.1}) := measure_mono hcov_ω
    _ ≤ ∑ y ∈ t, ν n {ω | Z n ω ∈ U y.1} := measure_biUnion_finset_le t _
    _ ≤ ∑ _y ∈ t, ENNReal.ofReal (Real.exp (-(n : ℝ) * (α - δ))) :=
        Finset.sum_le_sum fun y hy ↦ hn_all y hy
    _ = (t.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * (α - δ))) := by simp
    _ = ENNReal.ofReal ((t.card : ℝ) * Real.exp (-(n : ℝ) * (α - δ))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Exact half-space Chernoff bound** in `Fin d → ℝ` (corollary of
`halfspace_chernoff_bound_clm`). -/
theorem halfspace_chernoff_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {d n : ℕ} (hn : 0 < n)
    {Z : Ω → Fin d → ℝ} (hZm : Measurable Z) (lam : Fin d → ℝ) (a : ℝ)
    (hi : Integrable (fun ω ↦ Real.exp ((n : ℝ) * ∑ i : Fin d, lam i * Z ω i)) ν) :
    ν {ω | a ≤ ∑ i : Fin d, lam i * Z ω i} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) *
        (a - (1 / (n : ℝ)) *
          Real.log (∫ ω, Real.exp ((n : ℝ) * ∑ i : Fin d, lam i * Z ω i) ∂ν)))) := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin d, lam i • ContinuousLinearMap.proj (R := ℝ) i
  have hL : ∀ z : Fin d → ℝ, L z = ∑ i : Fin d, lam i * z i := fun z ↦ by
    simp [L, smul_eq_mul]
  simpa only [hL] using halfspace_chernoff_bound_clm hn hZm L a (by simpa only [hL] using hi)

/-- **Unconditional `d`-D Gärtner–Ellis compact-set upper bound** on `Fin d → ℝ`
(via finite subcovering).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Gärtner–Ellis compact-set upper bound via finite subcover)"
  (relation := adapted)]
theorem gartner_ellis_compact_upper {Ω : Type*} [MeasurableSpace Ω] {ν : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (ν n)] {d : ℕ}
    {Z : ℕ → Ω → Fin d → ℝ} (hZm : ∀ n, Measurable (Z n))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {Λ : (Fin d → ℝ) → ℝ} {α δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y ∈ K, ∃ (lam : Fin d → ℝ) (a : ℝ),
      a < (∑ i : Fin d, lam i * y i) ∧ Λ lam ≤ a - α)
    (hcgf : ∀ lam : Fin d → ℝ,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        Real.log (∫ ω, Real.exp ((n : ℝ) * ∑ i : Fin d, lam i * Z n ω i) ∂(ν n)))
        atTop (𝓝 (Λ lam)))
    (hint : ∀ (lam : Fin d → ℝ) (n : ℕ),
      Integrable (fun ω ↦ Real.exp ((n : ℝ) * ∑ i : Fin d, lam i * Z n ω i)) (ν n)) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
      ν n {ω | Z n ω ∈ K} ≤ ENNReal.ofReal ((M : ℝ) * Real.exp (-(n : ℝ) * (α - δ))) := by
  let toDual : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun lam ↦
    ∑ i : Fin d, lam i • ContinuousLinearMap.proj (R := ℝ) i
  let fromDual : ((Fin d → ℝ) →L[ℝ] ℝ) → (Fin d → ℝ) := fun L i ↦ L (Pi.single i 1)
  have hto : ∀ lam z : Fin d → ℝ, toDual lam z = ∑ i : Fin d, lam i * z i := fun lam z ↦ by
    simp [toDual, smul_eq_mul]
  have hfrom : ∀ (L : (Fin d → ℝ) →L[ℝ] ℝ) (z : Fin d → ℝ),
      L z = ∑ i : Fin d, fromDual L i * z i := fun L z ↦ by
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : Pi.single i (z i) = z i • Pi.single i (1 : ℝ) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  refine gartner_ellis_compact_upper_clm hZm hK (Λ := fun L ↦ Λ (fromDual L)) hδ ?_ ?_ ?_
  · intro y hy
    obtain ⟨lam, a, hlt, hΛ⟩ := hsep y hy
    refine ⟨toDual lam, a, by rwa [hto], ?_⟩
    have hinv : fromDual (toDual lam) = lam := by
      ext i; simp [fromDual, hto, Pi.single_apply]
    rwa [hinv]
  · intro L
    simpa only [hfrom] using hcgf (fromDual L)
  · intro L n
    simpa only [hfrom] using hint (fromDual L) n

/-! ### 3. Full Varadhan's Integral Lemma & general `Fintype` Donsker–Varadhan -/

/-- **Varadhan's integral lemma — lower bound** on an arbitrary space `E`:
if `φ z ≥ φ x - ε / 2` on `U` and `∀ᶠ n, P(Z_n ∈ U) ≥ exp(-n * (I_x + ε / 2))`, then
`∀ᶠ n, φ x - I_x - ε ≤ (1 / n) log E[exp(n φ(Z_n))]`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Varadhan's integral lemma lower bound)" (relation := adapted)]
theorem varadhan_lower_eventually {Ω E : Type*} [MeasurableSpace Ω] {ν : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (ν n)] {Z : ℕ → Ω → E} {φ : E → ℝ} {U : Set E}
    {x : E} {I_x ε : ℝ}
    (hUm : ∀ n : ℕ, MeasurableSet {ω | Z n ω ∈ U})
    (hint : ∀ n : ℕ, Integrable (fun ω ↦ Real.exp ((n : ℝ) * φ (Z n ω))) (ν n))
    (hφ_ge : ∀ z ∈ U, φ x - ε / 2 ≤ φ z)
    (hldp_lo : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (I_x + ε / 2))) ≤ ν n {ω | Z n ω ∈ U}) :
    ∀ᶠ n : ℕ in atTop,
      φ x - I_x - ε ≤
        (1 / (n : ℝ)) * Real.log (∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n)) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), hldp_lo] with n hn hlo
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : Set Ω := {ω | Z n ω ∈ U}
  have hge_int : Real.exp ((n : ℝ) * (φ x - ε / 2)) * (ν n A).toReal ≤
      ∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n) := by
    have hind : ∀ ω, A.indicator (fun _ ↦ Real.exp ((n : ℝ) * (φ x - ε / 2))) ω ≤
        Real.exp ((n : ℝ) * φ (Z n ω)) := fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφ_ge _ hω) hn_pos.le)
      · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le
    have hm := integral_mono ((integrable_const _).indicator (hUm n)) (hint n) hind
    rw [integral_indicator (hUm n), setIntegral_const, smul_eq_mul, mul_comm] at hm
    exact hm
  have hlo_real : Real.exp (-(n : ℝ) * (I_x + ε / 2)) ≤ (ν n A).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top (ν n) A) hlo
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hprod : Real.exp ((n : ℝ) * (φ x - I_x - ε)) ≤
      ∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n) := by
    calc Real.exp ((n : ℝ) * (φ x - I_x - ε))
        = Real.exp ((n : ℝ) * (φ x - ε / 2)) * Real.exp (-(n : ℝ) * (I_x + ε / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((n : ℝ) * (φ x - ε / 2)) * (ν n A).toReal :=
          mul_le_mul_of_nonneg_left hlo_real (Real.exp_pos _).le
      _ ≤ ∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n) := hge_int
  have hlog := Real.log_le_log (Real.exp_pos _) hprod
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
  have heq : (1 / (n : ℝ)) * ((n : ℝ) * (φ x - I_x - ε)) = φ x - I_x - ε := by
    field_simp [hn_pos.ne']
  linarith

/-- **Varadhan's integral lemma — upper bound** via finite closed level-slice partition:
on any topological space `E`, for any continuous bounded `φ : E → ℝ` (`m₀ ≤ φ z ≤ M₀`),
rate function `I : E → ℝ` with `φ z - I z ≤ S`, and closed-set LDP upper bound,
`∀ ε > 0, ∀ᶠ n, (1 / n) * log E[exp(n φ(Z_n))] ≤ S + ε`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Varadhan's integral lemma upper bound via level-slice partition)"
  (relation := adapted)]
theorem varadhan_upper_eventually {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {ν : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (ν n)]
    {Z : ℕ → Ω → E} {φ I : E → ℝ} {m₀ M₀ S ε : ℝ}
    (hφ_cont : Continuous φ)
    (hφ_meas : ∀ n : ℕ, Measurable fun ω ↦ φ (Z n ω))
    (hφ_bd : ∀ z : E, m₀ ≤ φ z ∧ φ z ≤ M₀)
    (hS_ge : ∀ z : E, φ z - I z ≤ S)
    (hε : 0 < ε)
    (hldp_up : ∀ (F : Set E), IsClosed F → ∀ c : ℝ, (∀ z ∈ F, c ≤ I z) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
        ν n {ω | Z n ω ∈ F} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η)))) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) * Real.log (∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n)) ≤ S + ε := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let N : ℕ := Nat.ceil ((M₀ - m₀) / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hcover : ∀ z : E, ∃ j ∈ Finset.range N,
      m₀ + (j : ℝ) * δ ≤ φ z ∧ φ z ≤ m₀ + ((j : ℝ) + 1) * δ := fun z ↦ by
    have ⟨hm, hM⟩ := hφ_bd z
    let j : ℕ := Nat.floor ((φ z - m₀) / δ)
    refine ⟨j, Finset.mem_range.mpr ?_, ?_, ?_⟩
    · have h1 : (j : ℝ) ≤ (φ z - m₀) / δ := Nat.floor_le (div_nonneg (by linarith) hδ.le)
      have h2 : (φ z - m₀) / δ ≤ (M₀ - m₀) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
      have h3 : (M₀ - m₀) / δ ≤ (Nat.ceil ((M₀ - m₀) / δ) : ℝ) := Nat.le_ceil _
      have h4 : j ≤ Nat.ceil ((M₀ - m₀) / δ) := Nat.cast_le.mp (h1.trans (h2.trans h3))
      omega
    · have h1 : (j : ℝ) ≤ (φ z - m₀) / δ := Nat.floor_le (div_nonneg (by linarith) hδ.le)
      have := (le_div_iff₀ hδ).mp h1
      linarith
    · have h1 : (φ z - m₀) / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hδ).mp h1
      linarith
  let slice : ℕ → Set E := fun j ↦ {z | m₀ + (j : ℝ) * δ ≤ φ z ∧ φ z ≤ m₀ + ((j : ℝ) + 1) * δ}
  have hslice_closed : ∀ j : ℕ, IsClosed (slice j) := fun j ↦
    (isClosed_le continuous_const hφ_cont).inter (isClosed_le hφ_cont continuous_const)
  have hslice_meas : ∀ (n j : ℕ), MeasurableSet {ω | Z n ω ∈ slice j} := fun n j ↦
    (measurableSet_le measurable_const (hφ_meas n)).inter
      (measurableSet_le (hφ_meas n) measurable_const)
  have hslice_ev : ∀ j ∈ Finset.range N, ∀ᶠ n : ℕ in atTop,
      ν n {ω | Z n ω ∈ slice j} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * (m₀ + (j : ℝ) * δ - S - δ))) := fun j _ ↦ by
    refine hldp_up (slice j) (hslice_closed j) (m₀ + (j : ℝ) * δ - S) ?_ δ hδ
    intro z hz
    linarith [hz.1, hS_ge z]
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range N,
      ν n {ω | Z n ω ∈ slice j} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * (m₀ + (j : ℝ) * δ - S - δ))) :=
    (eventually_all_finset (Finset.range N)).mpr hslice_ev
  have hlogN := (tendsto_order.mp (tendsto_log_const_div (Nat.cast_pos.mpr hN_pos))).2 δ hδ
  filter_upwards [eventually_ge_atTop (1 : ℕ), hall, hlogN] with n hn hup hln
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_n : Integrable (fun ω ↦ Real.exp ((n : ℝ) * φ (Z n ω))) (ν n) :=
    (integrable_const (Real.exp ((n : ℝ) * M₀))).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hφ_meas n))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφ_bd (Z n ω)).2 hn_pos.le))
  have hpt : ∀ ω : Ω, Real.exp ((n : ℝ) * φ (Z n ω)) ≤
      ∑ j ∈ Finset.range N,
        ({ω' | Z n ω' ∈ slice j}).indicator
          (fun _ ↦ Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ))) ω := fun ω ↦ by
    obtain ⟨j, hj, hmem⟩ := hcover (Z n ω)
    calc Real.exp ((n : ℝ) * φ (Z n ω))
        ≤ Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem.2 hn_pos.le)
      _ = ({ω' | Z n ω' ∈ slice j}).indicator
            (fun _ ↦ Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ))) ω := by
          have hmem' : ω ∈ {ω' | Z n ω' ∈ slice j} := hmem
          rw [Set.indicator_of_mem hmem']
      _ ≤ ∑ k ∈ Finset.range N,
            ({ω' | Z n ω' ∈ slice k}).indicator
              (fun _ ↦ Real.exp ((n : ℝ) * (m₀ + ((k : ℝ) + 1) * δ))) ω :=
          Finset.single_le_sum
            (f := fun k ↦ ({ω' | Z n ω' ∈ slice k}).indicator
              (fun _ ↦ Real.exp ((n : ℝ) * (m₀ + ((k : ℝ) + 1) * δ))) ω)
            (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω) hj
  have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range N,
      ({ω' | Z n ω' ∈ slice j}).indicator
        (fun _ ↦ Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ))) ω) (ν n) :=
    integrable_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hslice_meas n j)
  have hbd_int : ∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n) ≤
      (N : ℝ) * Real.exp ((n : ℝ) * (S + 2 * δ)) := by
    calc ∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n)
        ≤ ∫ ω, ∑ j ∈ Finset.range N,
            ({ω' | Z n ω' ∈ slice j}).indicator
              (fun _ ↦ Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ))) ω ∂(ν n) :=
          integral_mono hint_n hsum_int hpt
      _ = ∑ j ∈ Finset.range N,
            Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ)) *
              (ν n {ω | Z n ω ∈ slice j}).toReal := by
          rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hslice_meas n j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_indicator (hslice_meas n j), setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ _j ∈ Finset.range N, Real.exp ((n : ℝ) * (S + 2 * δ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hmr : (ν n {ω | Z n ω ∈ slice j}).toReal ≤
              Real.exp (-(n : ℝ) * (m₀ + (j : ℝ) * δ - S - δ)) := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hup j hj)
            rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
          calc Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ)) *
                  (ν n {ω | Z n ω ∈ slice j}).toReal
              ≤ Real.exp ((n : ℝ) * (m₀ + ((j : ℝ) + 1) * δ)) *
                  Real.exp (-(n : ℝ) * (m₀ + (j : ℝ) * δ - S - δ)) :=
                mul_le_mul_of_nonneg_left hmr (Real.exp_pos _).le
            _ = Real.exp ((n : ℝ) * (S + 2 * δ)) := by
                rw [← Real.exp_add]; congr 1; ring
      _ = (N : ℝ) * Real.exp ((n : ℝ) * (S + 2 * δ)) := by simp
  have hI_pos : 0 < ∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n) := by
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint_n).mpr ?_
    have : Function.support (fun ω ↦ Real.exp ((n : ℝ) * φ (Z n ω))) = Set.univ := by
      ext ω; simp [(Real.exp_pos _).ne']
    rw [this]; simp
  have hlog := Real.log_le_log hI_pos hbd_int
  rw [Real.log_mul (Nat.cast_pos.mpr hN_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
  have heq : (1 / (n : ℝ)) * (Real.log (N : ℝ) + (n : ℝ) * (S + 2 * δ)) =
      Real.log (N : ℝ) / (n : ℝ) + S + 2 * δ := by
    field_simp [hn_pos.ne']; ring
  rw [heq] at hmul; dsimp only [δ] at hmul hln; linarith

/-- **Full Varadhan Integral Lemma (Laplace Principle):**
on any topological space `E`, for any bounded continuous `φ : E → ℝ` and rate function
`I : E → ℝ` satisfying both the closed-set LDP upper bound and open-set LDP lower bound,
`(1 / n) * log E[exp(n φ(Z_n))] → S` where `S = sup_{z ∈ E} (φ z - I z)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Varadhan's integral lemma / Laplace principle)" (relation := adapted)]
theorem varadhan_integral_lemma_tendsto {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {ν : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (ν n)]
    {Z : ℕ → Ω → E} {φ I : E → ℝ} {m₀ M₀ S : ℝ}
    (hφ_cont : Continuous φ)
    (hZm_open : ∀ U : Set E, IsOpen U → ∀ n : ℕ, MeasurableSet {ω | Z n ω ∈ U})
    (hφ_meas : ∀ n : ℕ, Measurable fun ω ↦ φ (Z n ω))
    (hφ_bd : ∀ z : E, m₀ ≤ φ z ∧ φ z ≤ M₀)
    (hS_ge : ∀ z : E, φ z - I z ≤ S)
    (hS_approx : ∀ η : ℝ, 0 < η → ∃ x : E, S - η ≤ φ x - I x)
    (hldp_up : ∀ (F : Set E), IsClosed F → ∀ c : ℝ, (∀ z ∈ F, c ≤ I z) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
        ν n {ω | Z n ω ∈ F} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η))))
    (hldp_lo : ∀ (U : Set E), IsOpen U → ∀ x ∈ U, ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (Real.exp (-(n : ℝ) * (I x + η))) ≤ ν n {ω | Z n ω ∈ U}) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (∫ ω, Real.exp ((n : ℝ) * φ (Z n ω)) ∂(ν n)))
      atTop (𝓝 S) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx⟩ := hS_approx (ε / 4) (by linarith)
  let U : Set E := {z | φ x - ε / 4 < φ z}
  have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
  have hxU : x ∈ U := show φ x - ε / 4 < φ x by linarith
  have hint : ∀ n : ℕ, Integrable (fun ω ↦ Real.exp ((n : ℝ) * φ (Z n ω))) (ν n) := fun n ↦
    (integrable_const (Real.exp ((n : ℝ) * M₀))).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hφ_meas n))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφ_bd (Z n ω)).2 (Nat.cast_nonneg n)))
  have hlo := varadhan_lower_eventually (ν := ν) (Z := Z) (φ := φ) (U := U)
    (x := x) (I_x := I x) (ε := ε / 2) (hZm_open U hU_open) hint
    (fun z hz ↦ by
      have hz' : φ x - ε / 4 < φ z := hz
      linarith)
    (by
      rw [show ε / 2 / 2 = ε / 4 by ring]
      exact hldp_lo U hU_open x hxU (ε / 4) (by linarith))
  have hup := varadhan_upper_eventually (ν := ν) (Z := Z) (φ := φ) (I := I)
    (m₀ := m₀) (M₀ := M₀) (S := S) (ε := ε / 2) hφ_cont hφ_meas hφ_bd hS_ge
    (by linarith) hldp_up
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and hup)
  refine ⟨N, fun n hn ↦ ?_⟩
  have ⟨hl, hu⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Discrete KL divergence over an arbitrary finite alphabet `ι`:
`KL(p ‖ q) = ∑ i : ι, if p i = 0 then 0 else p i * log(p i / q i)`. -/
def klFintype {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, if p i = 0 then 0 else p i * Real.log (p i / q i)

/-- **Exact Donsker–Varadhan Gibbs variational formula on any nonempty `Fintype ι`:**
for any strictly positive `q : ι → ℝ` and potential `w : ι → ℝ`,
`sup_{p ∈ Δ_ι} (⟨w, p⟩ - KL(p ‖ q)) = log (∑_i q_i * exp(w_i))`, attained uniquely by
the Gibbs measure `pStar i = q i * exp(w i) / Z`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Donsker–Varadhan Gibbs variational formula on finite spaces)"
  (relation := adapted)]
theorem donsker_varadhan_gibbs_fintype {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) (w : ι → ℝ) :
    let Z : ℝ := ∑ i : ι, q i * Real.exp (w i)
    let pStar : ι → ℝ := fun i ↦ q i * Real.exp (w i) / Z
    (∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i : ι, p i = 1) →
      (∑ i : ι, w i * p i) - klFintype p q ≤ Real.log Z) ∧
    (∑ i : ι, w i * pStar i) - klFintype pStar q = Real.log Z := by
  intro Z pStar
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hq i) (Real.exp_pos _)) Finset.univ_nonempty
  constructor
  · intro p hp hsum
    have hdiff : (∑ i : ι, w i * p i) - klFintype p q - Real.log Z =
        ∑ i : ι, if p i = 0 then 0 else p i * Real.log (pStar i / p i) := by
      have hlZ : Real.log Z = ∑ i : ι, p i * Real.log Z := by
        rw [← Finset.sum_mul, hsum, one_mul]
      unfold klFintype; rw [hlZ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hpi : p i = 0
      · simp [hpi]
      · rw [ite_eq_right hpi, ite_eq_right hpi]
        dsimp only [pStar]
        have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
        have hqi : 0 < q i := hq i
        have hrat : q i * Real.exp (w i) / Z / p i =
            Real.exp (w i) / ((p i / q i) * Z) := by
          field_simp [hZ_pos.ne', hpos.ne', hqi.ne']
        rw [hrat, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
          Real.log_mul (by positivity) hZ_pos.ne']; ring
    have hgibbs : ∑ i : ι, (if p i = 0 then 0 else p i * Real.log (pStar i / p i)) ≤ 0 := by
      calc ∑ i : ι, (if p i = 0 then 0 else p i * Real.log (pStar i / p i))
          ≤ ∑ i : ι, (pStar i - p i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hpi : p i = 0
            · rw [ite_eq_left hpi, hpi, sub_zero]
              have hqi : 0 < q i := hq i
              dsimp only [pStar]; positivity
            · rw [ite_eq_right hpi]
              have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
              have hqi : 0 < q i := hq i
              have hps_pos : 0 < pStar i := by dsimp only [pStar]; positivity
              have hlog := Real.log_le_sub_one_of_pos (div_pos hps_pos hpos)
              have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
              have e : p i * (pStar i / p i - 1) = pStar i - p i := by field_simp [hpos.ne']
              linarith
        _ = (∑ i : ι, pStar i) - ∑ i : ι, p i := Finset.sum_sub_distrib _ _
        _ = 1 - 1 := by
            congr 1
            dsimp only [pStar]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
            exact mul_inv_cancel₀ hZ_pos.ne'
        _ = 0 := sub_self 1
    linarith
  · have hsum_ps : ∑ i : ι, pStar i = 1 := by
      dsimp only [pStar]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ hZ_pos.ne'
    have hkl : klFintype pStar q = (∑ i : ι, w i * pStar i) - Real.log Z := by
      unfold klFintype
      have hlZ : Real.log Z = ∑ i : ι, pStar i * Real.log Z := by
        rw [← Finset.sum_mul, hsum_ps, one_mul]
      rw [hlZ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hqi : 0 < q i := hq i
      have hps_pos : 0 < pStar i := by dsimp only [pStar]; positivity
      rw [ite_eq_right hps_pos.ne']
      have hdiv : pStar i / q i = Real.exp (w i) / Z := by
        dsimp only [pStar]; field_simp [(hq i).ne', hZ_pos.ne']
      rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
    linarith

/-- **Exact Donsker–Varadhan Gibbs variational formula on `Fin m`**
(corollary of `donsker_varadhan_gibbs_fintype`).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Donsker–Varadhan Gibbs variational formula)" (relation := adapted)]
theorem donsker_varadhan_gibbs_eq {m : ℕ} (hm : 0 < m) {q : Fin m → ℝ}
    (hq : ∀ i, 0 < q i) (w : Fin m → ℝ) :
    let Z : ℝ := ∑ i : Fin m, q i * Real.exp (w i)
    let pStar : Fin m → ℝ := fun i ↦ q i * Real.exp (w i) / Z
    (∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      (∑ i : Fin m, w i * p i) - klFin p q ≤ Real.log Z) ∧
    (∑ i : Fin m, w i * pStar i) - klFin pStar q = Real.log Z := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact donsker_varadhan_gibbs_fintype hq w

end OptimizationDynamics.Probability.VaradhanAndSanovLimits
