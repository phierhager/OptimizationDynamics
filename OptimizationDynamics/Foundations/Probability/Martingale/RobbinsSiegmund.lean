/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted
import OptimizationDynamics.Foundations.Probability.Martingale.Convergence
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Robbins–Siegmund theorem

Let `V n, a n, b n, c n` be nonnegative processes adapted to a filtration `ℱ` with `V n` integrable,
and suppose that `V` is an *almost supermartingale*:
`μ[V (n + 1) | ℱ n] ≤ (1 + a n) V n + b n - c n` almost everywhere. Robbins and Siegmund proved
that, almost everywhere on the event `{∑ a n < ∞, ∑ b n < ∞}`, the sequence `V n` converges to a
finite limit and `∑ c n < ∞`.

## Main results

* `MeasureTheory.robbinsSiegmund`: the Robbins–Siegmund theorem.

## Implementation notes

Dividing by the predictable products `π n = ∏ k < n, (1 + a k)` reduces to `a = 0`. The process
`W n - ∑ k < n, (β k - γ k)` (with `W = V / π`, `β = b / π`, `γ = c / π`) is then a
supermartingale whenever it is integrable, but `b` and `c` need not be integrable. We localize: on
the `ℱ n`-measurable event `{∑ k ≤ n, β k ≤ C}` the increments are integrable and the process
stopped at the first exit time is a supermartingale bounded below by `-C`, hence converges almost
everywhere (`MeasureTheory.Supermartingale.exists_ae_tendsto_of_bddBelow`). Exhausting by
`C = 0, 1, 2, …` gives the theorem on `{∑ b n < ∞}`.

The source states the theorem for nonnegative random variables with conditional expectations in
the extended sense; here `V n` is assumed integrable, so that `μ[V (n + 1) | ℱ n]` is mathlib's
conditional expectation. The coefficients `a`, `b`, `c` need not be integrable.

## References

* [robbins1971]
-/

public section

open Filter Finset
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {V a b c : ℕ → Ω → ℝ}

namespace RobbinsSiegmund

/-! ### The normalized processes -/

/-- The products `π n = ∏ k < n, (1 + a k)` used to remove the multiplicative perturbation. -/
private noncomputable def prodA (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ range n, (1 + a k ω)

/-- The normalized process `W n = V n / π n`. -/
private noncomputable def normV (V a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  V n ω / prodA a n ω

/-- A normalized coefficient `x n / π (n + 1)` (used for `b` and `c`). -/
private noncomputable def normC (x a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  x n ω / prodA a (n + 1) ω

/-- The accumulated normalized perturbation `∑ k ≤ n, b k / π (k + 1)`. -/
private noncomputable def accB (a b : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range (n + 1), normC b a k ω

/-- The localizing event `{∑ k ≤ n, b k / π (k + 1) ≤ C}`. -/
private def good (a b : ℕ → Ω → ℝ) (C : ℝ) (n : ℕ) : Set Ω :=
  {ω | accB a b n ω ≤ C}

/-- The one-step upper bound `W n + β n - γ n` for `μ[W (n + 1) | ℱ n]`. -/
private noncomputable def bound (V a b c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  normV V a n ω + normC b a n ω - normC c a n ω

/-- The localized increment. -/
private noncomputable def incr (V a b c : ℕ → Ω → ℝ) (C : ℝ) (n : ℕ) : Ω → ℝ :=
  (good a b C n).indicator (normV V a (n + 1)) - (good a b C n).indicator (bound V a b c n)

/-- The localized compensated process, a supermartingale bounded below by `-C`. -/
private noncomputable def proc (V a b c : ℕ → Ω → ℝ) (C : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  normV V a 0 ω + ∑ k ∈ range n, incr V a b c C k ω

/-! ### Deterministic facts -/

private lemma one_le_prodA (ha : ∀ n ω, 0 ≤ a n ω) (n : ℕ) (ω : Ω) : 1 ≤ prodA a n ω :=
  Finset.one_le_prod₀ fun k _ ↦ by linarith [ha k ω]

private lemma prodA_pos (ha : ∀ n ω, 0 ≤ a n ω) (n : ℕ) (ω : Ω) : 0 < prodA a n ω :=
  zero_lt_one.trans_le (one_le_prodA ha n ω)

private lemma prodA_succ (n : ℕ) (ω : Ω) : prodA a (n + 1) ω = prodA a n ω * (1 + a n ω) :=
  Finset.prod_range_succ _ _

private lemma normV_nonneg (hV : ∀ n ω, 0 ≤ V n ω) (ha : ∀ n ω, 0 ≤ a n ω) (n : ℕ) (ω : Ω) :
    0 ≤ normV V a n ω :=
  div_nonneg (hV n ω) (prodA_pos ha n ω).le

private lemma normC_nonneg {x : ℕ → Ω → ℝ} (hx : ∀ n ω, 0 ≤ x n ω) (ha : ∀ n ω, 0 ≤ a n ω)
    (n : ℕ) (ω : Ω) : 0 ≤ normC x a n ω :=
  div_nonneg (hx n ω) (prodA_pos ha (n + 1) ω).le

private lemma normC_le {x : ℕ → Ω → ℝ} (hx : ∀ n ω, 0 ≤ x n ω) (ha : ∀ n ω, 0 ≤ a n ω)
    (n : ℕ) (ω : Ω) : normC x a n ω ≤ x n ω :=
  div_le_self (hx n ω) (one_le_prodA ha (n + 1) ω)

private lemma abs_normV_le (ha : ∀ n ω, 0 ≤ a n ω) (n : ℕ) (ω : Ω) : |normV V a n ω| ≤ |V n ω| := by
  rw [normV, abs_div, abs_of_pos (prodA_pos ha n ω)]
  exact div_le_self (abs_nonneg _) (one_le_prodA ha n ω)

private lemma normC_le_accB (hb : ∀ n ω, 0 ≤ b n ω) (ha : ∀ n ω, 0 ≤ a n ω) (n : ℕ) (ω : Ω) :
    normC b a n ω ≤ accB a b n ω :=
  Finset.single_le_sum (f := fun k ↦ normC b a k ω) (fun k _ ↦ normC_nonneg hb ha k ω)
    (Finset.self_mem_range_succ n)

private lemma accB_mono (hb : ∀ n ω, 0 ≤ b n ω) (ha : ∀ n ω, 0 ≤ a n ω) (ω : Ω) :
    Monotone fun n ↦ accB a b n ω :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr
    (Nat.succ_le_succ hmn)) fun k _ _ ↦ normC_nonneg hb ha k ω

/-- While the localizing events hold, the localized process is the compensated process. -/
private lemma proc_eq (C : ℝ) (ω : Ω) :
    ∀ n, (∀ k < n, ω ∈ good a b C k) →
      proc V a b c C n ω = normV V a n ω - ∑ k ∈ range n, normC b a k ω +
        ∑ k ∈ range n, normC c a k ω := by
  intro n
  induction n with
  | zero => intro _; simp [proc]
  | succ n ih =>
    intro hgood
    have hn : ω ∈ good a b C n := hgood n (Nat.lt_succ_self n)
    have hprev : proc V a b c C n ω = normV V a n ω - ∑ k ∈ range n, normC b a k ω +
        ∑ k ∈ range n, normC c a k ω := ih fun k hk ↦ hgood k (hk.trans (Nat.lt_succ_self n))
    have hstep : proc V a b c C (n + 1) ω = proc V a b c C n ω + incr V a b c C n ω := by
      simp [proc, Finset.sum_range_succ, add_assoc]
    rw [hstep, hprev, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [incr, Pi.sub_apply, Set.indicator_of_mem hn, bound]
    ring

/-- The localized process is bounded below by `-C`. -/
private lemma neg_le_proc (hV : ∀ n ω, 0 ≤ V n ω) (ha : ∀ n ω, 0 ≤ a n ω)
    (hb : ∀ n ω, 0 ≤ b n ω) (hc : ∀ n ω, 0 ≤ c n ω) {C : ℝ} (hC : 0 ≤ C) (ω : Ω) :
    ∀ n, -C ≤ proc V a b c C n ω := by
  intro n
  induction n with
  | zero => simpa [proc] using (neg_nonpos.mpr hC).trans (normV_nonneg hV ha 0 ω)
  | succ n ih =>
    by_cases hn : ω ∈ good a b C n
    · have hall : ∀ k < n + 1, ω ∈ good a b C k := fun k hk ↦
        (accB_mono hb ha ω (Nat.lt_succ_iff.mp hk)).trans hn
      rw [proc_eq C ω (n + 1) hall]
      have h1 : ∑ k ∈ range (n + 1), normC b a k ω ≤ C := hn
      have h2 : 0 ≤ ∑ k ∈ range (n + 1), normC c a k ω :=
        Finset.sum_nonneg fun k _ ↦ normC_nonneg hc ha k ω
      linarith [normV_nonneg hV ha (n + 1) ω]
    · have hstep : proc V a b c C (n + 1) ω = proc V a b c C n ω := by
        simp [proc, Finset.sum_range_succ, incr, Set.indicator_of_notMem hn]
      rw [hstep]
      exact ih

/-! ### Measurability and integrability -/

section Measurability

variable (hVm : StronglyAdapted ℱ V) (ham : StronglyAdapted ℱ a) (hbm : StronglyAdapted ℱ b)
  (hcm : StronglyAdapted ℱ c)
include ham

private lemma measurable_prodA {n i : ℕ} (hni : n ≤ i + 1) : Measurable[ℱ i] (prodA a n) := by
  refine Finset.measurable_prod _ fun k hk ↦ ?_
  have hki : k ≤ i := by have := Finset.mem_range.mp hk; omega
  exact measurable_const.add ((ham k).measurable.mono (ℱ.mono hki) le_rfl)

include hVm in
private lemma measurable_normV (n : ℕ) : Measurable[ℱ n] (normV V a n) :=
  (hVm n).measurable.div (measurable_prodA ham (by omega))

private lemma measurable_normC {x : ℕ → Ω → ℝ} (hxm : StronglyAdapted ℱ x) {n i : ℕ}
    (hni : n ≤ i) : Measurable[ℱ i] (normC x a n) :=
  ((hxm n).measurable.mono (ℱ.mono hni) le_rfl).div (measurable_prodA ham (by omega))

include hbm in
private lemma measurableSet_good (C : ℝ) (n : ℕ) : MeasurableSet[ℱ n] (good a b C n) := by
  refine measurableSet_le ?_ measurable_const
  exact Finset.measurable_sum _ fun k hk ↦
    measurable_normC ham hbm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

include hVm hbm hcm in
private lemma measurable_bound (n : ℕ) : Measurable[ℱ n] (bound V a b c n) :=
  ((measurable_normV hVm ham n).add (measurable_normC ham hbm le_rfl)).sub
    (measurable_normC ham hcm le_rfl)

include hVm hbm hcm in
private lemma measurable_incr (C : ℝ) (n : ℕ) : Measurable[ℱ (n + 1)] (incr V a b c C n) := by
  refine Measurable.sub ?_ ?_
  · exact (measurable_normV hVm ham (n + 1)).indicator
      (ℱ.mono (Nat.le_succ n) _ (measurableSet_good ham hbm C n))
  · exact ((measurable_bound hVm ham hbm hcm n).mono (ℱ.mono (Nat.le_succ n)) le_rfl).indicator
      (ℱ.mono (Nat.le_succ n) _ (measurableSet_good ham hbm C n))

include hVm hbm hcm in
private lemma measurable_proc (C : ℝ) (n : ℕ) : Measurable[ℱ n] (proc V a b c C n) := by
  refine ((measurable_normV hVm ham 0).mono (ℱ.mono (Nat.zero_le n)) le_rfl).add ?_
  exact Finset.measurable_sum _ fun k hk ↦ (measurable_incr hVm ham hbm hcm C k).mono
    (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl

end Measurability

section Integrability

variable [IsFiniteMeasure μ] (hVm : StronglyAdapted ℱ V) (ham : StronglyAdapted ℱ a)
  (hbm : StronglyAdapted ℱ b) (hcm : StronglyAdapted ℱ c)
  (hV : ∀ n ω, 0 ≤ V n ω) (ha : ∀ n ω, 0 ≤ a n ω) (hb : ∀ n ω, 0 ≤ b n ω)
  (hc : ∀ n ω, 0 ≤ c n ω) (hVi : ∀ n, Integrable (V n) μ)
  (hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n ω) * V n ω + b n ω - c n ω)

omit [IsFiniteMeasure μ] in
include hVm ham ha hVi in
private lemma integrable_normV (n : ℕ) : Integrable (normV V a n) μ := by
  refine (hVi n).mono ((measurable_normV hVm ham n).mono (ℱ.le n) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_normV_le ha n ω

omit [IsFiniteMeasure μ] in
include hV ha hstep in
/-- The normalized decrease is dominated by the normalized state and perturbation. -/
private lemma normC_c_le (n : ℕ) :
    ∀ᵐ ω ∂μ, normC c a n ω ≤ normV V a n ω + normC b a n ω := by
  have hnn : 0 ≤ᵐ[μ] μ[V (n + 1) | ℱ n] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ hV (n + 1) ω)
  filter_upwards [hnn, hstep n] with ω h0 h1
  have hπ := prodA_pos ha n ω
  have hπ1 := prodA_pos ha (n + 1) ω
  have hle : c n ω ≤ (1 + a n ω) * V n ω + b n ω := by
    have : (0 : ℝ) ≤ μ[V (n + 1) | ℱ n] ω := h0
    linarith
  have e : normV V a n ω + normC b a n ω =
      ((1 + a n ω) * V n ω + b n ω) / prodA a (n + 1) ω := by
    have ha1 : 0 < 1 + a n ω := by linarith [ha n ω]
    rw [normV, normC, prodA_succ]
    field_simp
  rw [e, normC]
  exact div_le_div_of_nonneg_right hle hπ1.le

include hVm ham hbm hcm hV ha hb hc hVi hstep in
private lemma integrable_indicator_bound {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    Integrable ((good a b C n).indicator (bound V a b c n)) μ := by
  have hmeas : AEStronglyMeasurable ((good a b C n).indicator (bound V a b c n)) μ :=
    (((measurable_bound hVm ham hbm hcm n).indicator (measurableSet_good ham hbm C n)).mono
      (ℱ.le n) le_rfl).aestronglyMeasurable
  refine ((integrable_normV hVm ham ha hVi n).add (integrable_const C)).mono' hmeas ?_
  filter_upwards [normC_c_le hV ha hstep n] with ω hω
  by_cases hg : ω ∈ good a b C n
  · rw [Set.indicator_of_mem hg, Real.norm_eq_abs, bound, Pi.add_apply]
    have hβ : normC b a n ω ≤ C := (normC_le_accB hb ha n ω).trans hg
    have hγ := normC_nonneg hc ha n ω
    have hW := normV_nonneg hV ha n ω
    rw [abs_le]
    constructor <;> linarith
  · rw [Set.indicator_of_notMem hg, norm_zero, Pi.add_apply]
    linarith [normV_nonneg hV ha n ω]

include hVm ham hbm hcm hV ha hb hc hVi hstep in
private lemma integrable_incr {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    Integrable (incr V a b c C n) μ :=
  ((integrable_normV hVm ham ha hVi (n + 1)).indicator
      (ℱ.le n _ (measurableSet_good ham hbm C n))).sub
    (integrable_indicator_bound hVm ham hbm hcm hV ha hb hc hVi hstep hC n)

include hVm ham hbm hcm hV ha hb hc hVi hstep in
private lemma integrable_proc {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    Integrable (proc V a b c C n) μ := by
  refine ((integrable_normV hVm ham ha hVi 0).add (integrable_finsetSum' (range n)
    fun k _ ↦ integrable_incr hVm ham hbm hcm hV ha hb hc hVi hstep hC k)).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp [proc]

omit [IsFiniteMeasure μ] in
include hVm ham ha hVi hstep in
/-- The one-step almost-supermartingale inequality for the normalized process. -/
private lemma condExp_normV_succ_le (n : ℕ) :
    μ[normV V a (n + 1) | ℱ n] ≤ᵐ[μ] bound V a b c n := by
  have hf : StronglyMeasurable[ℱ n] (fun ω ↦ (prodA a (n + 1) ω)⁻¹) :=
    (measurable_prodA ham (le_refl (n + 1))).inv.stronglyMeasurable
  have heq : normV V a (n + 1) = (fun ω ↦ (prodA a (n + 1) ω)⁻¹) * V (n + 1) := by
    funext ω; simp [normV, div_eq_inv_mul]
  have hpull := condExp_mul_of_stronglyMeasurable_left hf
    (heq ▸ integrable_normV hVm ham ha hVi (n + 1)) (hVi (n + 1))
  rw [heq]
  filter_upwards [hpull, hstep n] with ω h1 h2
  rw [h1, Pi.mul_apply]
  have hπ := prodA_pos ha n ω
  have ha1 : 0 < 1 + a n ω := by linarith [ha n ω]
  calc (prodA a (n + 1) ω)⁻¹ * μ[V (n + 1) | ℱ n] ω
      ≤ (prodA a (n + 1) ω)⁻¹ * ((1 + a n ω) * V n ω + b n ω - c n ω) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (prodA_pos ha (n + 1) ω).le)
    _ = bound V a b c n ω := by
        rw [bound, normV, normC, normC, prodA_succ]
        field_simp

include hVm ham hbm hcm hV ha hb hc hVi hstep in
private lemma condExp_incr_nonpos {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    μ[incr V a b c C n | ℱ n] ≤ᵐ[μ] 0 := by
  have hG := measurableSet_good ham hbm C n
  have hWi := integrable_normV hVm ham ha hVi (n + 1)
  have hBi := integrable_indicator_bound hVm ham hbm hcm hV ha hb hc hVi hstep hC n
  have hsub := condExp_sub (m := ℱ n) (hWi.indicator (ℱ.le n _ hG)) hBi
  have hind := condExp_indicator (m := ℱ n) hWi hG
  have hself : μ[(good a b C n).indicator (bound V a b c n) | ℱ n] =
      (good a b C n).indicator (bound V a b c n) :=
    condExp_of_stronglyMeasurable (ℱ.le n)
      ((measurable_bound hVm ham hbm hcm n).indicator hG).stronglyMeasurable hBi
  filter_upwards [hsub, hind, condExp_normV_succ_le hVm ham ha hVi hstep n]
    with ω h1 h2 h3
  rw [incr, h1, Pi.sub_apply, h2, hself, Pi.zero_apply, sub_nonpos]
  exact Set.indicator_le_indicator h3

include hVm ham hbm hcm hV ha hb hc hVi hstep in
private lemma supermartingale_proc {C : ℝ} (hC : 0 ≤ C) :
    Supermartingale (proc V a b c C) ℱ μ := by
  refine supermartingale_nat (fun n ↦ (measurable_proc hVm ham hbm hcm C n).stronglyMeasurable)
    (integrable_proc hVm ham hbm hcm hV ha hb hc hVi hstep hC) fun n ↦ ?_
  have heq : proc V a b c C (n + 1) = proc V a b c C n + incr V a b c C n := by
    funext ω; simp [proc, Finset.sum_range_succ, add_assoc]
  have hadd := condExp_add (m := ℱ n)
    (integrable_proc hVm ham hbm hcm hV ha hb hc hVi hstep hC n)
    (integrable_incr hVm ham hbm hcm hV ha hb hc hVi hstep hC n)
  have hself : μ[proc V a b c C n | ℱ n] = proc V a b c C n :=
    condExp_of_stronglyMeasurable (ℱ.le n) (measurable_proc hVm ham hbm hcm C n).stronglyMeasurable
      (integrable_proc hVm ham hbm hcm hV ha hb hc hVi hstep hC n)
  rw [heq]
  filter_upwards [hadd, condExp_incr_nonpos hVm ham hbm hcm hV ha hb hc hVi hstep hC n]
    with ω h1 h2
  rw [h1, Pi.add_apply, hself]
  linarith [show μ[incr V a b c C n | ℱ n] ω ≤ 0 from h2]

include hVm ham hbm hcm hV ha hb hc hVi hstep in
/-- On the event where the accumulated normalized perturbation stays below `C`, the compensated
normalized process converges almost everywhere. -/
private lemma ae_tendsto_compensated {C : ℝ} (hC : 0 ≤ C) :
    ∀ᵐ ω ∂μ, (∀ n, accB a b n ω ≤ C) → ∃ l, Tendsto (fun n ↦ normV V a n ω -
      ∑ k ∈ range n, normC b a k ω + ∑ k ∈ range n, normC c a k ω) atTop (𝓝 l) := by
  have hsup := supermartingale_proc hVm ham hbm hcm hV ha hb hc hVi hstep hC
  filter_upwards [hsup.exists_ae_tendsto_of_bddBelow (C := -C)
    fun n ↦ ae_of_all _ fun ω ↦ neg_le_proc hV ha hb hc hC ω n] with ω ⟨l, hl⟩ hgood
  exact ⟨l, hl.congr fun n ↦ proc_eq C ω n fun k _ ↦ hgood k⟩

end Integrability

end RobbinsSiegmund

open RobbinsSiegmund in
/-- **The Robbins–Siegmund theorem.** Let `V`, `a`, `b`, `c` be nonnegative real processes adapted
to `ℱ`, with `V n` integrable, such that
`μ[V (n + 1) | ℱ n] ≤ (1 + a n) V n + b n - c n` almost everywhere. Then for almost every `ω` with
`∑ a n ω < ∞` and `∑ b n ω < ∞`, the sequence `V n ω` converges to a finite limit and
`∑ c n ω < ∞`.

This is the main theorem of [robbins1971], in the form in which it is usually quoted (the source
itself is paywalled and has not been checked, hence no locator). It differs from the source by
assuming `V n` integrable, so that conditional expectations are mathlib's (the source allows
extended conditional expectations of nonnegative variables); `a`, `b`, `c` need not be
integrable. -/
@[main_result, cite robbins1971 (relation := adapted)]
theorem robbinsSiegmund [IsFiniteMeasure μ]
    (hVm : StronglyAdapted ℱ V) (ham : StronglyAdapted ℱ a) (hbm : StronglyAdapted ℱ b)
    (hcm : StronglyAdapted ℱ c) (hV : 0 ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hVi : ∀ n, Integrable (V n) μ)
    (hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n ω) * V n ω + b n ω - c n ω) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ a n ω) → Summable (fun n ↦ b n ω) →
      (∃ l, Tendsto (fun n ↦ V n ω) atTop (𝓝 l)) ∧ Summable (fun n ↦ c n ω) := by
  have hV' : ∀ n ω, 0 ≤ V n ω := fun n ω ↦ hV n ω
  have ha' : ∀ n ω, 0 ≤ a n ω := fun n ω ↦ ha n ω
  have hb' : ∀ n ω, 0 ≤ b n ω := fun n ω ↦ hb n ω
  have hc' : ∀ n ω, 0 ≤ c n ω := fun n ω ↦ hc n ω
  have hall := ae_all_iff.2 fun m : ℕ ↦
    ae_tendsto_compensated hVm ham hbm hcm hV' ha' hb' hc' hVi hstep (Nat.cast_nonneg (α := ℝ) m)
  filter_upwards [hall] with ω hω hsa hsb
  -- the normalized perturbation is summable, hence bounded by some integer `m`
  have hβs : Summable fun k ↦ normC b a k ω :=
    Summable.of_nonneg_of_le (normC_nonneg hb' ha' · ω) (normC_le hb' ha' · ω) hsb
  obtain ⟨m, hm⟩ := exists_nat_ge (∑' k, normC b a k ω)
  have hacc : ∀ n, accB a b n ω ≤ m := fun n ↦
    (hβs.sum_le_tsum _ fun k _ ↦ normC_nonneg hb' ha' k ω).trans hm
  obtain ⟨l, hl⟩ := hω m hacc
  -- hence `W n + ∑ k < n, γ k` converges, so `γ` is summable and `W` converges
  have hY : Tendsto (fun n ↦ normV V a n ω + ∑ k ∈ range n, normC c a k ω) atTop
      (𝓝 (l + ∑' k, normC b a k ω)) :=
    (hl.add hβs.hasSum.tendsto_sum_nat).congr fun n ↦ by ring
  obtain ⟨M, hM⟩ := hY.bddAbove_range
  have hγs : Summable fun k ↦ normC c a k ω := by
    refine summable_of_sum_range_le (c := M) (normC_nonneg hc' ha' · ω) fun n ↦ ?_
    exact (le_add_of_nonneg_left (normV_nonneg hV' ha' n ω)).trans (hM ⟨n, rfl⟩)
  have hW : Tendsto (fun n ↦ normV V a n ω) atTop
      (𝓝 (l + ∑' k, normC b a k ω - ∑' k, normC c a k ω)) :=
    (hY.sub hγs.hasSum.tendsto_sum_nat).congr fun n ↦ by ring
  -- the products converge since `∑ a < ∞`
  have hπ : Tendsto (fun n ↦ prodA a n ω) atTop (𝓝 (∏' k, (1 + a k ω))) :=
    (Real.multipliable_one_add_of_summable hsa).tendsto_prod_tprod_nat
  have hπle : ∀ n, prodA a n ω ≤ Real.exp (∑' k, a k ω) := fun n ↦
    (Real.prod_one_add_le_exp_sum _ (ha' · ω)).trans
      (Real.exp_le_exp.mpr (hsa.sum_le_tsum _ fun k _ ↦ ha' k ω))
  refine ⟨⟨_, (hW.mul hπ).congr fun n ↦ ?_⟩, ?_⟩
  · rw [normV, div_mul_cancel₀ _ (prodA_pos ha' n ω).ne']
  · refine Summable.of_nonneg_of_le (hc' · ω) (fun k ↦ ?_)
      (hγs.mul_right (Real.exp (∑' k, a k ω)))
    calc c k ω = normC c a k ω * prodA a (k + 1) ω := by
          rw [normC, div_mul_cancel₀ _ (prodA_pos ha' (k + 1) ω).ne']
      _ ≤ normC c a k ω * Real.exp (∑' k, a k ω) :=
          mul_le_mul_of_nonneg_left (hπle (k + 1)) (normC_nonneg hc' ha' k ω)

end MeasureTheory

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias _root_.MeasureTheory.ae_tendsto_and_summable_of_condExp_le := MeasureTheory.robbinsSiegmund

end OptimizationDynamics
