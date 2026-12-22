/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Martingale.Basic
import OptimizationDynamics.Foundations.Probability.Martingale.MartingaleType
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Convergence

/-!
# Convergence of one-sided bounded supermartingales and of martingale series

Mathlib's almost everywhere martingale convergence theorem
(`MeasureTheory.Submartingale.exists_ae_tendsto_of_bdd`) assumes a uniform `L¹` bound. For a
supermartingale that is bounded below (equivalently a submartingale bounded above) such a bound is
automatic, since `|x| ≤ x + 2 |C|` whenever `C ≤ x` and expectations of a supermartingale
decrease. For a series of square integrable martingale differences the bound follows from the
Pythagorean identity `E (∑ k < n, d k)² = ∑ k < n, E (d k)²`.

## Main results

* `MeasureTheory.Supermartingale.exists_ae_tendsto_of_bddBelow`: a supermartingale bounded below
  by a constant converges almost everywhere.
* `MeasureTheory.Submartingale.exists_ae_tendsto_of_bddAbove`: a submartingale bounded above by a
  constant converges almost everywhere.
* `MeasureTheory.martingale_sum_range`: partial sums of martingale differences form a martingale.
* `MeasureTheory.ae_tendsto_sum_range_of_summable_integral_sq`: a series of square integrable
  martingale differences with summable second moments converges almost everywhere.
* `MeasureTheory.ae_tendsto_sum_range_of_condExp_sq_le`: the same under summable bounds on the
  conditional second moments.
* `MeasureTheory.condExp_sq_le_condExp_abs_rpow_rpow`: the conditional Lyapunov inequality
  `μ[X² | m] ≤ μ[|X| ^ q | m] ^ (2 / q)` for `q ≥ 2`, and its consequence
  `MeasureTheory.ae_tendsto_sum_range_of_condExp_abs_rpow_le`.
-/

public section

open Filter
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}

/-- A supermartingale bounded below by a constant is bounded in `L¹`:
`∫ |f n| ≤ ∫ f 0 + 2 |C| μ(Ω)`. -/
theorem Supermartingale.integral_abs_le_of_bddBelow [IsFiniteMeasure μ]
    (hf : Supermartingale f ℱ μ) {C : ℝ} (hC : ∀ n, ∀ᵐ ω ∂μ, C ≤ f n ω) (n : ℕ) :
    ∫ ω, |f n ω| ∂μ ≤ ∫ ω, f 0 ω ∂μ + 2 * |C| * μ.real Set.univ := by
  have hle : ∫ ω, |f n ω| ∂μ ≤ ∫ ω, (f n ω + 2 * |C|) ∂μ := by
    refine integral_mono_ae (hf.integrable n).abs ((hf.integrable n).add (integrable_const _)) ?_
    filter_upwards [hC n] with ω hω
    rcases le_or_gt 0 (f n ω) with h | h
    · rw [abs_of_nonneg h]; linarith [abs_nonneg C]
    · rw [abs_of_neg h]; linarith [neg_abs_le C]
  have hmono : ∫ ω, f n ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
    simpa using hf.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  rw [integral_add (hf.integrable n) (integrable_const _), integral_const, smul_eq_mul] at hle
  linarith

/-- A supermartingale bounded below by a constant converges almost everywhere. -/
theorem Supermartingale.exists_ae_tendsto_of_bddBelow [IsFiniteMeasure μ]
    (hf : Supermartingale f ℱ μ) {C : ℝ} (hC : ∀ n, ∀ᵐ ω ∂μ, C ≤ f n ω) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n ↦ f n ω) atTop (𝓝 c) := by
  set R : ℝ := ∫ ω, f 0 ω ∂μ + 2 * |C| * μ.real Set.univ
  have hbdd : ∀ n, eLpNorm ((-f) n) 1 μ ≤ R.toNNReal := by
    intro n
    have hint : Integrable ((-f) n) μ := (hf.integrable n).neg
    rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hint, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, ‖(-f) n ω‖ ∂μ = ∫ ω, |f n ω| ∂μ := by simp [Real.norm_eq_abs]
      _ ≤ R := hf.integral_abs_le_of_bddBelow hC n
      _ ≤ R.toNNReal := Real.le_coe_toNNReal R
  filter_upwards [hf.neg.exists_ae_tendsto_of_bdd hbdd] with ω ⟨c, hc⟩
  exact ⟨-c, by simpa using hc.neg⟩

/-- A submartingale bounded above by a constant converges almost everywhere. -/
theorem Submartingale.exists_ae_tendsto_of_bddAbove [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) {C : ℝ} (hC : ∀ n, ∀ᵐ ω ∂μ, f n ω ≤ C) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n ↦ f n ω) atTop (𝓝 c) := by
  have hneg : ∀ n, ∀ᵐ ω ∂μ, -C ≤ (-f) n ω := fun n ↦ by
    filter_upwards [hC n] with ω hω
    simpa using hω
  filter_upwards [hf.neg.exists_ae_tendsto_of_bddBelow hneg] with ω ⟨c, hc⟩
  exact ⟨-c, by simpa using hc.neg⟩

/-! ### Series of martingale differences -/

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Partial sums of a martingale difference sequence (`d k` is `ℱ (k + 1)`-measurable, integrable
and `μ[d k | ℱ k] = 0`) form a martingale. -/
theorem martingale_sum_range [IsFiniteMeasure μ] {d : ℕ → Ω → E}
    (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (hint : ∀ k, Integrable (d k) μ)
    (hc : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, d k ω) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun n ↦ ?_)
    (fun n ↦ integrable_finsetSum _ fun k _ ↦ hint k) fun n ↦ ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ (hd k).mono
      (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  · have : ((fun n ω ↦ ∑ k ∈ Finset.range n, d k ω) (n + 1) -
        (fun n ω ↦ ∑ k ∈ Finset.range n, d k ω) n) = d n := by
      funext ω; simp [Finset.sum_range_succ]
    rw [this]
    exact hc n

/-- **Convergence of martingale series.** If `d k` are square integrable martingale differences
with `∑ k, E (d k)² < ∞`, then `∑ k < n, d k` converges almost everywhere. -/
theorem ae_tendsto_sum_range_of_summable_integral_sq [IsFiniteMeasure μ] {d : ℕ → Ω → ℝ}
    (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (hd2 : ∀ k, MemLp (d k) 2 μ)
    (hc : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) (hsum : Summable fun k ↦ ∫ ω, d k ω ^ 2 ∂μ) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 l) := by
  set M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
  have hM : Martingale M ℱ μ := martingale_sum_range hd (fun k ↦ (hd2 k).integrable one_le_two) hc
  have hM2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ memLp_finsetSum _ fun k _ ↦ hd2 k
  set V := ∑' k, ∫ ω, d k ω ^ 2 ∂μ
  have hsq : ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ V := by
    intro n
    have h := hM.integral_norm_sq_eq hM2 n
    simp only [Real.norm_eq_abs, sq_abs, M, Finset.range_zero, Finset.sum_empty, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, zero_add] at h
    rw [h]
    refine (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_).trans
      (hsum.sum_le_tsum _ fun k _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
    congr 1
    funext ω
    simp [Finset.sum_range_succ]
  have hbdd : ∀ n, eLpNorm (M n) 1 μ ≤ (V + μ.real Set.univ).toNNReal := by
    intro n
    have hint : Integrable (M n) μ := (hM2 n).integrable one_le_two
    rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hint, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, ‖M n ω‖ ∂μ ≤ ∫ ω, (M n ω ^ 2 + 1) ∂μ := by
          refine integral_mono hint.norm ((hM2 n).integrable_sq.add (integrable_const 1))
            fun ω ↦ ?_
          rw [Real.norm_eq_abs]
          nlinarith [sq_abs (M n ω), sq_nonneg (|M n ω| - 1), abs_nonneg (M n ω)]
      _ = ∫ ω, M n ω ^ 2 ∂μ + μ.real Set.univ := by
          rw [integral_add (hM2 n).integrable_sq (integrable_const 1), integral_const,
            smul_eq_mul, mul_one]
      _ ≤ V + μ.real Set.univ := by linarith [hsq n]
      _ ≤ _ := Real.le_coe_toNNReal _
  exact hM.submartingale.exists_ae_tendsto_of_bdd hbdd

/-- **Convergence of martingale series under conditional second moment bounds.** If `d k` are
square integrable martingale differences with `μ[d k ^ 2 | ℱ k] ≤ b k` and `∑ b k < ∞`, then
`∑ k < n, d k` converges almost everywhere. -/
theorem ae_tendsto_sum_range_of_condExp_sq_le [IsFiniteMeasure μ] {d : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (hd2 : ∀ k, MemLp (d k) 2 μ)
    (hc : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) (hb : Summable b)
    (hcond : ∀ k, μ[fun ω ↦ d k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ b k) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 l) := by
  refine ae_tendsto_sum_range_of_summable_integral_sq hd hd2 hc ?_
  refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _) (fun k ↦ ?_)
    (hb.mul_right (μ.real Set.univ))
  rw [← integral_condExp (ℱ.le k)]
  calc ∫ ω, μ[fun ω ↦ d k ω ^ 2 | ℱ k] ω ∂μ ≤ ∫ _ω, b k ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const _) (hcond k)
    _ = b k * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- **Conditional Lyapunov inequality.** For `q ≥ 2` and `X ∈ L²` with `|X| ^ q` integrable,
`μ[X² | m] ≤ μ[|X| ^ q | m] ^ (2 / q)` almost everywhere. -/
theorem condExp_sq_le_condExp_abs_rpow_rpow {m : MeasurableSpace Ω} (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {X : Ω → ℝ} {q : ℝ} (hq : 2 ≤ q) (hX2 : MemLp X 2 μ)
    (hXq : Integrable (fun ω ↦ |X ω| ^ q) μ) :
    μ[fun ω ↦ X ω ^ 2 | m] ≤ᵐ[μ] fun ω ↦ (μ[fun ω ↦ |X ω| ^ q | m] ω) ^ (2 / q) := by
  have hqpos : 0 < q := by linarith
  have hr0 : 0 ≤ 2 / q := by positivity
  have hr1 : 2 / q ≤ 1 := by rw [div_le_iff₀ hqpos]; linarith
  have hcomp : (fun y : ℝ ↦ y ^ (2 / q)) ∘ (fun ω ↦ |X ω| ^ q) = fun ω ↦ X ω ^ 2 := by
    funext ω
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hqpos.ne', Real.rpow_two, sq_abs]
  have hj := (Real.concaveOn_rpow hr0 hr1).condExp_map_le (m := m) hm
    ((Real.continuous_rpow_const hr0).upperSemicontinuous.upperSemicontinuousOn _)
    (ae_of_all _ fun ω ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (abs_nonneg (X ω)) q)) isClosed_Ici
    hXq (by rw [hcomp]; exact hX2.integrable_sq)
  rwa [hcomp] at hj

/-- **Convergence of martingale series under conditional `q`-th moment bounds**, `q ≥ 2`: if
`μ[|d k| ^ q | ℱ k] ≤ b k` with `∑ b k ^ (2 / q) < ∞`, then `∑ k < n, d k` converges almost
everywhere. -/
theorem ae_tendsto_sum_range_of_condExp_abs_rpow_le [IsFiniteMeasure μ] {d : ℕ → Ω → ℝ}
    {b : ℕ → ℝ} {q : ℝ} (hq : 2 ≤ q) (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd2 : ∀ k, MemLp (d k) 2 μ) (hdq : ∀ k, Integrable (fun ω ↦ |d k ω| ^ q) μ)
    (hc : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) (hb : Summable fun k ↦ b k ^ (2 / q))
    (hcond : ∀ k, μ[fun ω ↦ |d k ω| ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ b k) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 l) := by
  refine ae_tendsto_sum_range_of_condExp_sq_le hd hd2 hc hb fun k ↦ ?_
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ |d k ω| ^ q | ℱ k] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
  filter_upwards [condExp_sq_le_condExp_abs_rpow_rpow (ℱ.le k) hq (hd2 k) (hdq k), hnn, hcond k]
    with ω h1 h2 h3
  exact h1.trans (Real.rpow_le_rpow h2 h3 (by positivity))

/-- Variant of `MeasureTheory.ae_tendsto_sum_range_of_condExp_abs_rpow_le` assuming only
`d k ∈ L^q`, `q ≥ 2` (square integrability and integrability of `|d k| ^ q` follow). -/
theorem ae_tendsto_sum_range_of_memLp_of_condExp_abs_rpow_le [IsFiniteMeasure μ]
    {d : ℕ → Ω → ℝ} {b : ℕ → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (hdq : ∀ k, MemLp (d k) (ENNReal.ofReal q) μ)
    (hc : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) (hb : Summable fun k ↦ b k ^ (2 / q))
    (hcond : ∀ k, μ[fun ω ↦ |d k ω| ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ b k) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 l) := by
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hq
  refine ae_tendsto_sum_range_of_condExp_abs_rpow_le hq hd (fun k ↦ (hdq k).mono_exponent h2)
    (fun k ↦ ?_) hc hb hcond
  simpa [Real.norm_eq_abs] using (hdq k).integrable_norm_rpow_ofReal (by linarith)

end Series

end MeasureTheory
