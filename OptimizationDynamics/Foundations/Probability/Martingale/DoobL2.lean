/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The finite sorted-index reduction reuses the attributed reduction in
ContinuousVille.lean, adapted from BrownianMotion/StochasticIntegral/DoobLp.lean,
raphaelrrcoelho/brownian-motion, commit 5c2a915460b5616089741b52c1d7fe9ed1b37b23.
Source: https://github.com/raphaelrrcoelho/brownian-motion/blob/5c2a915460b5616089741b52c1d7fe9ed1b37b23/BrownianMotion/StochasticIntegral/DoobLp.lean
Released under Apache-2.0. Original notice:
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Authors: Rémy Degenne, Thomas Zhu
The strong L2 bounds below are proved here by a quadratic Abel inequality,
conditional expectation, Cauchy–Schwarz and an almost-sure limit argument.
No unfinished upstream strong maximal inequality is imported or assumed.
-/

module

import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Foundations.Probability.BrownianMotion.Auxiliary.Martingale

/-! # Strong scalar Doob L2 maximal inequalities

A finite quadratic Abel inequality and conditional-expectation pull-out give
`E[max f_k²] ≤ 4 E[f_N²]` for nonnegative square-integrable submartingales.
Sorting handles arbitrary observation times. Almost surely continuous paths
on compact separable time spaces identify the actual path supremum with a
measurable countable approximation. Fatou derives its L2 membership and bound.
The measure is finite; the filtration needs no usual-conditions hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- A finite running maximum of actual L2 random variables is itself in L2. -/
theorem partialSups_memLp_two (hf : ∀ n, MemLp (f n) 2 μ) (n : ℕ) :
    MemLp (partialSups f n) 2 μ := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih => simpa using ih.sup (hf (n + 1))

/-- A running maximum uses only past process values. -/
theorem partialSups_stronglyAdapted (hf : StronglyAdapted ℱ f) :
    StronglyAdapted ℱ (partialSups f) := by
  intro n
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
    have ih' : StronglyMeasurable[ℱ (n + 1)] (partialSups f n) :=
      ih.mono (ℱ.mono n.le_succ)
    rw [show partialSups f (n + 1) = partialSups f n ⊔ f (n + 1) from partialSups_succ f n]
    let : MeasurableSpace Ω := ℱ (n + 1)
    exact ih'.sup (hf (n + 1))

/-- The quadratic Abel bound controlling a running maximum by its terminal value
and the predictable weighted increments of the original sequence. -/
theorem partialSups_sq_le_abel (a : ℕ → ℝ) (n : ℕ) :
    partialSups a n ^ 2 ≤ 2 * partialSups a n * a n -
      2 * ∑ k ∈ Finset.range n, partialSups a k * (a (k + 1) - a k) := by
  induction n with
  | zero => simp only [partialSups_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      sub_zero]; nlinarith [sq_nonneg (a 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ, show partialSups a (n + 1) =
      max (partialSups a n) (a (n + 1)) by exact partialSups_succ a n]
    rcases le_total (a (n + 1)) (partialSups a n) with h | h
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (a (n + 1) - partialSups a n)]

/-- The expected product of a nonnegative past-measurable L2 weight and an actual
submartingale increment is nonnegative. Product integrability follows from L2. -/
theorem Submartingale.integral_mul_sub_nonneg_of_memLp (hf : Submartingale f ℱ μ) (n : ℕ)
    {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ n] g) (hg2 : MemLp g 2 μ)
    (hg0 : ∀ ω, 0 ≤ g ω) (hf2 : ∀ n, MemLp (f n) 2 μ) :
    0 ≤ ∫ ω, g ω * (f (n + 1) ω - f n ω) ∂μ := by
  have hi : Integrable (f (n + 1) - f n) μ := (hf.integrable _).sub (hf.integrable _)
  have hprod : Integrable (g * (f (n + 1) - f n)) μ :=
    hg2.integrable_mul ((hf2 _).sub (hf2 _))
  rw [← integral_condExp (ℱ.le n)]
  apply integral_nonneg_of_ae
  filter_upwards [hf.condExp_sub_nonneg n.le_succ,
    condExp_mul_of_stronglyMeasurable_left hg hprod hi] with ω hω heq
  change 0 ≤ μ[g * (f (n + 1) - f n) | ℱ n] ω
  rw [heq]
  exact mul_nonneg (hg0 ω) hω

/-- **Finite scalar Doob L2 inequality.** The actual maximum over every time up
to the terminal index has expected square at most four times the terminal
second moment. No maximal estimate is a hypothesis. -/
@[main_result, folklore]
theorem Submartingale.doob_l2_finite (hf : Submartingale f ℱ μ)
    (hf0 : ∀ n ω, 0 ≤ f n ω) (hf2 : ∀ n, MemLp (f n) 2 μ) (n : ℕ) :
    ∫ ω, (partialSups (f · ω) n) ^ 2 ∂μ ≤ 4 * ∫ ω, f n ω ^ 2 ∂μ := by
  let S : ℕ → Ω → ℝ := partialSups f
  have hS2 : ∀ n, MemLp (S n) 2 μ := partialSups_memLp_two hf2
  have hSad : StronglyAdapted ℱ S := partialSups_stronglyAdapted hf.stronglyAdapted
  have hS0 (n : ℕ) (ω : Ω) : 0 ≤ S n ω :=
    (hf0 n ω).trans (le_partialSups f n ω)
  have hweight (k : ℕ) :
      0 ≤ ∫ ω, S k ω * (f (k + 1) ω - f k ω) ∂μ :=
    hf.integral_mul_sub_nonneg_of_memLp k (hSad k) (hS2 k) (hS0 k) hf2
  have hproducts (k : ℕ) : Integrable (fun ω ↦ S k ω *
      (f (k + 1) ω - f k ω)) μ := (hS2 k).integrable_mul ((hf2 _).sub (hf2 _))
  have hsum := integrable_finsetSum (Finset.range n) (fun k _ ↦ hproducts k)
  have hbound : (∫ ω, S n ω ^ 2 ∂μ) ≤
      2 * ∫ ω, S n ω * f n ω ∂μ := by
    have hi := integral_mono ((hS2 n).integrable_sq)
      ((((hS2 n).integrable_mul (hf2 n)).const_mul 2).sub (hsum.const_mul 2))
      (fun ω ↦ by simpa only [S, Pi.sub_apply, Pi.mul_apply,
        Finset.sum_apply, Pi.partialSups_apply, mul_assoc] using partialSups_sq_le_abel (f · ω) n)
    change (∫ ω, S n ω ^ 2 ∂μ) ≤
      ∫ ω, 2 * (S n ω * f n ω) -
        2 * ∑ k ∈ Finset.range n, S k ω * (f (k + 1) ω - f k ω) ∂μ at hi
    rw [integral_sub (f := fun ω ↦ 2 * (S n ω * f n ω)) (g := fun ω ↦
      2 * ∑ k ∈ Finset.range n, S k ω * (f (k + 1) ω - f k ω))
      (((hS2 n).integrable_mul (hf2 n)).const_mul 2)
      (hsum.const_mul 2), integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun k _ ↦ hproducts k)] at hi
    have hs : 0 ≤ ∑ k ∈ Finset.range n,
        ∫ ω, S k ω * (f (k + 1) ω - f k ω) ∂μ :=
      Finset.sum_nonneg (fun k _ ↦ hweight k)
    linarith
  have hcs : (∫ ω, S n ω * f n ω ∂μ) ≤
      Real.sqrt (∫ ω, S n ω ^ 2 ∂μ) * Real.sqrt (∫ ω, f n ω ^ 2 ∂μ) :=
    (integral_mono ((hS2 n).integrable_mul (hf2 n))
      ((hS2 n).integrable_mul (hf2 n)).abs (fun _ ↦ le_abs_self _)).trans
        (MathFin.integral_abs_mul_le_sqrt_mul_sqrt (hS2 n) (hf2 n))
  have hsqrt := Real.sq_sqrt (integral_nonneg (μ := μ) (fun ω ↦ sq_nonneg (S n ω)))
  have hfsqrt := Real.sq_sqrt (integral_nonneg (μ := μ) (fun ω ↦ sq_nonneg (f n ω)))
  have hroot : Real.sqrt (∫ ω, S n ω ^ 2 ∂μ) ≤
      2 * Real.sqrt (∫ ω, f n ω ^ 2 ∂μ) := by
    nlinarith [Real.sqrt_nonneg (∫ ω, S n ω ^ 2 ∂μ),
      Real.sqrt_nonneg (∫ ω, f n ω ^ 2 ∂μ)]
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (∫ ω, S n ω ^ 2 ∂μ)) hroot 2
  simpa only [S, Pi.partialSups_apply] using (by nlinarith :
    (∫ ω, S n ω ^ 2 ∂μ) ≤ 4 * ∫ ω, f n ω ^ 2 ∂μ)

end MeasureTheory



namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Fatou transfers a uniform actual second-moment bound to an almost-sure limit,
including genuine L2 membership of that limit. -/
theorem memLp_two_and_integral_sq_le_of_ae_tendsto {s : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hs : ∀ n, MemLp (s n) 2 μ) (hg : AEStronglyMeasurable g μ)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ s n ω) atTop (𝓝 (g ω)))
    (hbound : ∀ n, ∫ ω, s n ω ^ 2 ∂μ ≤ C) :
    MemLp g 2 μ ∧ ∫ ω, g ω ^ 2 ∂μ ≤ C := by
  have hnorm (n : ℕ) : eLpNorm (fun ω ↦ s n ω ^ 2) 1 μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_one_eq_lintegral_enorm (f := fun ω ↦ s n ω ^ 2)
      ((hs n).aestronglyMeasurable.pow 2),
      ← ofReal_integral_norm_eq_lintegral_enorm (hs n).integrable_sq]
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
      ENNReal.ofReal_le_ofReal (hbound n)
  have hlim := Lp.eLpNorm_le_of_ae_tendsto (p := 1)
    (Eventually.of_forall hnorm) (fun n ↦ (hs n).aestronglyMeasurable.pow 2)
    (g := fun ω ↦ g ω ^ 2) (hg.pow 2) (hconv.mono fun ω hω ↦ hω.pow 2)
  have hLp : MemLp (fun ω ↦ g ω ^ 2) 1 μ :=
    hlim.trans_lt ENNReal.ofReal_lt_top
  have hi := memLp_one_iff_integrable.mp hLp
  refine ⟨(memLp_two_iff_integrable_sq hg).mpr hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm (f := fun ω ↦ g ω ^ 2) (hg.pow 2),
    ← ofReal_integral_norm_eq_lintegral_enorm hi] at hlim
  simp only [Real.norm_eq_abs, abs_pow, sq_abs] at hlim
  have hC : 0 ≤ C := (integral_nonneg (fun ω ↦ sq_nonneg (s 0 ω))).trans (hbound 0)
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlim

end MeasureTheory

namespace MeasureTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderTop ι] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} {f : ι → Ω → ℝ}

/-- Arbitrary finite observations of a nonnegative scalar submartingale obey
the terminal Doob L2 bound, without requiring their enumeration to be monotone. -/
theorem Submartingale.doob_l2_arbitrary_sequence (hf : Submartingale f ℱ μ)
    (hf0 : ∀ t ω, 0 ≤ f t ω) (hf2 : ∀ t, MemLp (f t) 2 μ) (u : ℕ → ι) (N : ℕ) :
    ∫ ω, partialSups (fun k ↦ f (u k) ω) N ^ 2 ∂μ ≤ 4 * ∫ ω, f ⊤ ω ^ 2 ∂μ := by
  classical
  let J := insert ⊤ ((Finset.range (N + 1)).image u)
  let v (k : ℕ) : ι := if hk : k < J.card then J.orderEmbOfFin rfl ⟨k, hk⟩ else ⊤
  have hv : Monotone v := by
    intro k l hkl
    dsimp [v]
    split_ifs with hk hl hl
    · exact (J.orderEmbOfFin rfl).monotone hkl
    · exact le_top
    · omega
    · exact le_rfl
  have hvtop : v J.card = ⊤ := by simp [v]
  have hle (ω : Ω) : partialSups (fun k ↦ f (u k) ω) N ≤
      partialSups (fun k ↦ f (v k) ω) J.card := by
    apply partialSups_le
    intro k hk
    have hkJ : u k ∈ J := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hkrange : u k ∈ Set.range (J.orderEmbOfFin rfl) := by
      simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hkJ
    obtain ⟨l, hl⟩ := hkrange
    have heq : v l = u k := by simpa only [v, dite_eq_left l.isLt] using hl
    rw [← heq]
    exact le_partialSups_of_le (fun k ↦ f (v k) ω) l.isLt.le
  have hleft : MemLp (fun ω ↦ partialSups (fun k ↦ f (u k) ω) N) 2 μ := by
    convert partialSups_memLp_two (fun k ↦ hf2 (u k)) N using 1
    funext ω
    exact (Pi.partialSups_apply (fun k ↦ f (u k)) N ω).symm
  have hright : MemLp (fun ω ↦ partialSups (fun k ↦ f (v k) ω) J.card) 2 μ := by
    convert partialSups_memLp_two (fun k ↦ hf2 (v k)) J.card using 1
    funext ω
    exact (Pi.partialSups_apply (fun k ↦ f (v k)) J.card ω).symm
  have hbound := (hf.indexComap hv).doob_l2_finite
    (fun k ↦ hf0 (v k)) (fun k ↦ hf2 (v k)) J.card
  simp only [Function.comp_apply, hvtop] at hbound
  refine (integral_mono hleft.integrable_sq hright.integrable_sq ?_).trans hbound
  intro ω
  exact pow_le_pow_left₀ ((hf0 (u N) ω).trans
    (le_partialSups (fun k ↦ f (u k) ω) N)) (hle ω) 2

end MeasureTheory

namespace MeasureTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderTop ι] [TopologicalSpace ι]
  [CompactSpace ι] [SeparableSpace ι] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} {f : ι → Ω → ℝ}

/-- **Continuous scalar submartingale Doob L2 inequality.** The actual path
supremum is in L2 and has the terminal factor-four bound on any compact
separable linearly ordered time space. Continuity is needed only almost surely. -/
@[main_result, folklore]
theorem Submartingale.doob_l2_continuous (hf : Submartingale f ℱ μ)
    (hf0 : ∀ t ω, 0 ≤ f t ω) (hf2 : ∀ t, MemLp (f t) 2 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω)) :
    MemLp (fun ω ↦ ⨆ t, f t ω) 2 μ ∧
      (∫ ω, (⨆ t, f t ω) ^ 2 ∂μ) ≤ 4 * ∫ ω, f ⊤ ω ^ 2 ∂μ := by
  let u := denseSeq ι
  let S (n : ℕ) (ω : Ω) := partialSups (fun k ↦ f (u k) ω) n
  have hSm (n : ℕ) : StronglyMeasurable (S n) := by
    have hmeas : StronglyMeasurable (partialSups (fun k ↦ f (u k)) n) := by
      induction n with
      | zero => simpa using (hf.stronglyMeasurable (u 0)).mono (ℱ.le _)
      | succ n ih => simpa using ih.sup ((hf.stronglyMeasurable (u (n + 1))).mono (ℱ.le _))
    convert hmeas using 1
    funext ω
    exact (Pi.partialSups_apply (fun k ↦ f (u k)) n ω).symm
  have hS2 (n : ℕ) : MemLp (S n) 2 μ := by
    convert partialSups_memLp_two (fun k ↦ hf2 (u k)) n using 1
    funext ω
    exact (Pi.partialSups_apply (fun k ↦ f (u k)) n ω).symm
  let g (ω : Ω) := limUnder atTop (fun n ↦ S n ω)
  have hgm : StronglyMeasurable g := StronglyMeasurable.limUnder hSm
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ S n ω) atTop (𝓝 (⨆ t, f t ω)) := by
    filter_upwards [hcont] with ω hω
    have hb : BddAbove (Set.range (fun t ↦ f t ω)) := (isCompact_range hω).bddAbove
    have hle (n : ℕ) : S n ω ≤ ⨆ t, f t ω :=
      partialSups_le _ _ _ (fun k _ ↦ le_ciSup hb (u k))
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨t, ht⟩ := (lt_ciSup_iff hb).mp ha
      obtain ⟨k, hk⟩ := (denseRange_denseSeq ι).exists_mem_open
        (isOpen_Ioi.preimage hω) ⟨t, ht⟩
      filter_upwards [eventually_ge_atTop k] with n hn
      exact hk.trans_le (le_partialSups_of_le (fun k ↦ f (u k) ω) hn)
    · intro b hb
      exact Eventually.of_forall (fun n ↦ (hle n).trans_lt hb)
  have heq : g =ᵐ[μ] (fun ω ↦ ⨆ t, f t ω) := htend.mono (fun _ h ↦ h.limUnder_eq)
  have htendg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ S n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [htend, heq] with ω hω heqω
    rwa [heqω]
  have h := memLp_two_and_integral_sq_le_of_ae_tendsto hS2 hgm.aestronglyMeasurable htendg
    (fun n ↦ hf.doob_l2_arbitrary_sequence hf0 hf2 u n)
  refine ⟨h.1.ae_eq heq, ?_⟩
  exact (integral_congr_ae (heq.mono (fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h))).symm.trans_le h.2

/-- **Continuous scalar martingale Doob L2 inequality.** The actual supremum of
absolute path values is in L2, with expected square at most four times the
terminal second moment. Neither a supplied supremum bound nor a completed
or right-continuous filtration is required. -/
@[main_result, folklore]
theorem Martingale.doob_l2_continuous (hf : Martingale f ℱ μ)
    (hf2 : ∀ t, MemLp (f t) 2 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω)) :
    MemLp (fun ω ↦ ⨆ t, |f t ω|) 2 μ ∧
      (∫ ω, (⨆ t, |f t ω|) ^ 2 ∂μ) ≤ 4 * ∫ ω, f ⊤ ω ^ 2 ∂μ := by
  have habs : Submartingale (fun t ω ↦ |f t ω|) ℱ μ := by
    convert hf.submartingale.sup hf.neg.submartingale using 1
    funext t ω
    exact abs_eq_max_neg
  have h := habs.doob_l2_continuous (fun _ _ ↦ abs_nonneg _) (fun t ↦ (hf2 t).abs)
    (hcont.mono fun _ h ↦ h.abs)
  simpa only [sq_abs] using h

end MeasureTheory
