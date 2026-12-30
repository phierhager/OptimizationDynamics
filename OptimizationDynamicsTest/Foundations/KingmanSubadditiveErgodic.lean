/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.KingmanSubadditiveErgodic

/-!
# Tests for Fekete's Lemma, Kingman's Subadditive Ergodic Theorem, and Furstenberg–Kesten Theorem

1. **`fekete_linear_plus_sqrt`**: `a n = n + √n` is strictly subadditive and bounded below, so
   `fekete_subadditive_tendsto` yields `a n / n → 1` (exact infimum `1`).
2. **`kingman_additive_recovers_birkhoff`**: additive cocycle `g n x = birkhoffSum f h n x`
   recovers a.e. and `L¹` convergence from `kingman_subadditive_ergodic`.
3. **`kingman_strictly_subadditive_alternating`**: non-additive strictly subadditive cocycle
   `g n x = n * c + (if Even n then 0 else 1)` has limit `c` strictly below `∫ g 1 = c + 1`.
4. **`furstenberg_kesten_diag_strict_gap`**: on `Bool` with ergodic swap `Bool.not`, uniform
   probability measure, and diagonal cocycle `A : Bool → ℝ × ℝ` with
   `A true = (e, e⁻¹)`, `A false = (e⁻¹, e)` (in the sup-norm unital normed ring `ℝ × ℝ`),
   `furstenberg_kesten_ergodic_const` yields exact Lyapunov exponent `λ = 0`, strictly below
   `∫ log ‖A‖ = 1` (strict subadditivity gap!).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.Test.Foundations.KingmanSubadditiveErgodic

open OptimizationDynamics.Foundations.MeasureTheory.KingmanSubadditiveErgodic

/-- **Fekete test**: `a n = n + √n` is subadditive (`√(m + n) ≤ √m + √n`) and satisfies
`a n / n → 1` with `sInf {a n / n | n ≥ 1} = 1`. -/
theorem fekete_linear_plus_sqrt :
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) + Real.sqrt (n : ℝ)
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 1) := by
  intro a
  have hsub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n := fun m n _ _ ↦ by
    dsimp [a]
    push_cast
    have hsqrt : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt (m : ℝ) + Real.sqrt (n : ℝ) := by
      have hl : 0 ≤ Real.sqrt ((m : ℝ) + (n : ℝ)) := Real.sqrt_nonneg _
      have hr : 0 ≤ Real.sqrt (m : ℝ) + Real.sqrt (n : ℝ) := by positivity
      have hsq : (Real.sqrt ((m : ℝ) + (n : ℝ))) ^ 2 ≤
          (Real.sqrt (m : ℝ) + Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (Nat.cast_nonneg m),
            Real.sq_sqrt (Nat.cast_nonneg n)]
        have : 0 ≤ 2 * Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ) := by positivity
        linarith
      nlinarith
    linarith
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ a n :=
    ⟨0, fun n _ ↦ by
      dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n, Real.sqrt_nonneg (n : ℝ)]⟩
  have hfek := fekete_subadditive_tendsto hsub hbdd
  have hlim : sInf {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n / (n : ℝ)} = 1 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt ((1 / (u - 1)) ^ 2)
      have hn1 : 1 ≤ max n 1 := le_max_right n 1
      have hbdd_S : BddBelow {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n / (n : ℝ)} :=
        ⟨0, by rintro _ ⟨k, _, rfl⟩; dsimp [a]; positivity⟩
      refine (csInf_le hbdd_S ⟨max n 1, hn1, rfl⟩).trans ?_
      have hpos : (0 : ℝ) < (max n 1 : ℕ) := Nat.cast_pos.mpr hn1
      have hgt : (1 / (u - 1)) ^ 2 < ((max n 1 : ℕ) : ℝ) :=
        hn.trans_le (Nat.cast_le.mpr (le_max_left n 1))
      have hsq : 1 / (u - 1) < Real.sqrt ((max n 1 : ℕ) : ℝ) := by
        have hpos_u : 0 < 1 / (u - 1) := div_pos one_pos (by linarith)
        rw [← Real.sqrt_sq hpos_u.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
      have hinv : 1 / Real.sqrt ((max n 1 : ℕ) : ℝ) < u - 1 := by
        have hsp : 0 < Real.sqrt ((max n 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
        rw [div_lt_iff₀ (show 0 < u - 1 by linarith)] at hsq
        rw [div_lt_iff₀ hsp]; linarith
      dsimp [a]
      have heq : (((max n 1 : ℕ) : ℝ) + Real.sqrt ((max n 1 : ℕ) : ℝ)) / ((max n 1 : ℕ) : ℝ) =
          1 + 1 / Real.sqrt ((max n 1 : ℕ) : ℝ) := by
        have hsp : 0 < Real.sqrt ((max n 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
        field_simp [hpos.ne', hsp.ne']
        nlinarith [Real.sq_sqrt hpos.le]
      rw [heq]; linarith
    · refine le_csInf ⟨a 1 / (1 : ℕ), 1, le_rfl, rfl⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp [a]; rw [le_div_iff₀ hn_pos]; linarith [Real.sqrt_nonneg (n : ℝ)]
  rwa [hlim] at hfek

/-- **Additive reduction**: applying `kingman_subadditive_ergodic` to `g n x = birkhoffSum f h n x`
recovers a.e. and `L¹` convergence of Birkhoff averages for any `Integrable h μ`. -/
theorem kingman_additive_recovers_birkhoff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → α} (hf : MeasurePreserving f μ μ)
    {h : α → ℝ} (hh : Integrable h μ) :
    ∃ gStar : α → ℝ,
      Integrable gStar μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ f h n x) atTop (𝓝 (gStar x))) ∧
      Tendsto (fun n : ℕ ↦ ∫ x, |birkhoffAverage ℝ f h n x - gStar x| ∂μ) atTop (𝓝 0) := by
  let g : ℕ → α → ℝ := fun n x ↦ birkhoffSum f h n x
  have hg_int : ∀ n : ℕ, 1 ≤ n → Integrable (g n) μ := fun n _ ↦ by
    have hj : ∀ j : ℕ, Integrable (fun x ↦ h (f^[j] x)) μ := fun j ↦
      (integrable_map_measure ((hf.iterate j).map_eq.symm ▸ hh.aestronglyMeasurable)
        (hf.iterate j).measurable.aemeasurable).mp ((hf.iterate j).map_eq.symm ▸ hh)
    exact (integrable_finsetSum (Finset.range n) fun j _ ↦ hj j).congr
      (Eventually.of_forall fun x ↦ by simp [g, birkhoffSum])
  have hg_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (f^[m] x) := fun m n _ _ ↦
    Eventually.of_forall fun x ↦ (birkhoffSum_add_right_apply f h m n x).le
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, g n x ∂μ := by
    refine ⟨|∫ x, h x ∂μ|, fun n _ ↦ ?_⟩
    have hj : ∀ j : ℕ, Integrable (fun x ↦ h (f^[j] x)) μ := fun j ↦
      (integrable_map_measure ((hf.iterate j).map_eq.symm ▸ hh.aestronglyMeasurable)
        (hf.iterate j).measurable.aemeasurable).mp ((hf.iterate j).map_eq.symm ▸ hh)
    have hI : ∫ x, g n x ∂μ = (n : ℝ) * ∫ x, h x ∂μ := by
      have heq : g n = fun x ↦ ∑ j ∈ Finset.range n, h (f^[j] x) := rfl
      rw [heq, integral_finsetSum _ fun j _ ↦ hj j]
      have ht : ∀ j : ℕ, ∫ x, h (f^[j] x) ∂μ = ∫ x, h x ∂μ := fun j ↦ by
        have hm := MeasureTheory.integral_map (μ := μ) (φ := f^[j]) (f := h)
          (hf.iterate j).measurable.aemeasurable
          ((hf.iterate j).map_eq.symm ▸ hh.aestronglyMeasurable)
        rw [(hf.iterate j).map_eq] at hm; exact hm.symm
      simp_rw [ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hI]; nlinarith [neg_abs_le (∫ x, h x ∂μ), Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨gS, _, _, _, _, hfin⟩ := kingman_subadditive_ergodic hf hg_int hg_sub
  obtain ⟨hInt, hae, hl1, _⟩ := hfin hbdd
  refine ⟨fun x ↦ (gS x).toReal, hInt, ?_, ?_⟩
  · refine hae.mono fun x hx ↦ hx.congr fun n ↦ ?_
    simp [g, birkhoffAverage, smul_eq_mul, inv_mul_eq_div]
  · refine hl1.congr fun n ↦ ?_
    congr 1; funext x
    simp [g, birkhoffAverage, smul_eq_mul, inv_mul_eq_div]

/-- **Strictly subadditive non-additive cocycle**: on any probability space,
`g n x = n * c + (if Even n then 0 else 1)` is strictly subadditive with limit `c < c + 1`. -/
theorem kingman_strictly_subadditive_alternating {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → α} (hf : Ergodic f μ) (c : ℝ) :
    let g : ℕ → α → ℝ := fun n _ ↦ (n : ℝ) * c + (if Even n then 0 else 1)
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / (n : ℝ)) atTop (𝓝 c)) ∧
    c < ∫ x, g 1 x ∂μ := by
  intro g
  have hg_int : ∀ n : ℕ, 1 ≤ n → Integrable (g n) μ := fun n _ ↦ integrable_const _
  have hg_sub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (f^[m] x) := fun m n _ _ ↦
    Eventually.of_forall fun _ ↦ by
      dsimp [g]; push_cast
      by_cases hm : Even m <;> by_cases hn : Even n
      · have : Even (m + n) := hm.add hn; simp [hm, hn, this]; linarith
      · have : ¬ Even (m + n) := by
          rw [Nat.even_add]; exact fun h ↦ absurd (h.mp hm) hn
        simp [hm, hn, this]; linarith
      · have : ¬ Even (m + n) := by
          rw [Nat.even_add]; exact fun h ↦ absurd (h.mpr hn) hm
        simp [hm, hn, this]; linarith
      · have : Even (m + n) := by
          rw [Nat.even_add]; exact ⟨fun h ↦ absurd h hm, fun h ↦ absurd h hn⟩
        simp [hm, hn, this]; linarith
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ≤ ∫ x, g n x ∂μ :=
    ⟨|c|, fun n _ ↦ by
      have hI : ∫ x, g n x ∂μ = (n : ℝ) * c + (if Even n then 0 else 1) := by
        simp [g, integral_const, probReal_univ]
      rw [hI]
      have hnn : (0 : ℝ) ≤ if Even n then 0 else 1 := by split_ifs <;> norm_num
      nlinarith [neg_abs_le c, Nat.cast_nonneg (α := ℝ) n]⟩
  have hk := (kingman_ergodic_ae_const hf hg_int hg_sub hbdd).1
  have hinf : sInf {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (∫ x, g n x ∂μ) / (n : ℝ)} = c := by
    refine le_antisymm ?_ ?_
    · have hbdd_S : BddBelow {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (∫ x, g n x ∂μ) / (n : ℝ)} :=
        ⟨c, by
          rintro _ ⟨n, hn, rfl⟩
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hI : ∫ x, g n x ∂μ = (n : ℝ) * c + (if Even n then 0 else 1) := by
            simp [g, integral_const, probReal_univ]
          rw [hI, le_div_iff₀ hn_pos]
          have hnn : (0 : ℝ) ≤ if Even n then 0 else 1 := by split_ifs <;> norm_num
          linarith⟩
      have hmem : c ∈ {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (∫ x, g n x ∂μ) / (n : ℝ)} :=
        ⟨2, by omega, by simp [g, integral_const, probReal_univ]⟩
      exact csInf_le hbdd_S hmem
    · refine le_csInf ⟨(∫ x, g 1 x ∂μ) / (1 : ℕ), 1, le_rfl, rfl⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hI : ∫ x, g n x ∂μ = (n : ℝ) * c + (if Even n then 0 else 1) := by
        simp [g, integral_const, probReal_univ]
      rw [hI, le_div_iff₀ hn_pos]
      have hnn : (0 : ℝ) ≤ if Even n then 0 else 1 := by split_ifs <;> norm_num
      linarith
  rw [hinf] at hk
  refine ⟨hk, ?_⟩
  simp [g, integral_const, probReal_univ]

/-- **Furstenberg–Kesten strict subadditivity gap**: on `Bool` with ergodic swap `Bool.not`,
uniform probability measure `μ = (1/2) δ_true + (1/2) δ_false`, and diagonal cocycle
`A : Bool → ℝ × ℝ` with `A true = (e, e⁻¹)`, `A false = (e⁻¹, e)` (in the sup-norm unital
normed ring `ℝ × ℝ`), `furstenberg_kesten_ergodic_const` gives exact Lyapunov exponent `λ = 0`,
strictly smaller than `∫ log ‖A‖ = 1`! -/
theorem furstenberg_kesten_diag_strict_gap :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let A : Bool → ℝ × ℝ := fun b ↦
      if b then (Real.exp 1, Real.exp (-1)) else (Real.exp (-1), Real.exp 1)
    (∀ᵐ b ∂μ, Tendsto (fun n : ℕ ↦ Real.log ‖cocycleProd A Bool.not n b‖ / (n : ℝ))
      atTop (𝓝 0)) ∧
    ∫ b, Real.log ‖A b‖ ∂μ = 1 ∧
    (0 : ℝ) < ∫ b, Real.log ‖A b‖ ∂μ := by
  intro μ A
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _
      MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    simp only [one_div]; exact ENNReal.inv_two_add_inv_two⟩
  have hmp : MeasurePreserving Bool.not μ μ := ⟨measurable_of_countable _, by
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs]
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage (measurable_of_countable _))]
    rw [add_comm]
    congr 1⟩
  have herg : Ergodic Bool.not μ := ⟨hmp, ⟨fun s _ hinv ↦ eventuallyEmptyOrUniv_iff'.mpr (by
    by_cases ht : true ∈ s
    · right
      have hf : false ∈ s := by
        have : Bool.not false ∈ s := by simpa using ht
        exact (Set.ext_iff.mp hinv false).mp this
      have huniv : s = univ := by ext b; cases b <;> simp [ht, hf]
      rw [huniv]
    · left
      have hf : false ∉ s := fun hf ↦ ht <| by
        have : Bool.not true ∈ s := by simpa using hf
        exact (Set.ext_iff.mp hinv true).mp this
      have hemp : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [hemp])⟩⟩
  have hprod_val : ∀ n : ℕ, ∀ b : Bool,
      cocycleProd A Bool.not n b =
        if Even n then (1, 1) else A b := fun n b ↦ by
    induction n generalizing b with
    | zero => simp [cocycleProd]; rfl
    | succ n ih =>
      rw [cocycleProd, ih (Bool.not b)]
      by_cases hn : Even n
      · have hodd : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
        simp only [hn, hodd, ite_true, ite_false]; ext <;> simp
      · have heven : Even (n + 1) := by simpa [Nat.even_add_one] using hn
        simp only [hn, ite_false, heven, ite_true]
        cases b <;> simp [A, Prod.mk_mul_mk, ← Real.exp_add]
  have hnorm_val : ∀ n : ℕ, ∀ b : Bool,
      ‖cocycleProd A Bool.not n b‖ = if Even n then 1 else Real.exp 1 := fun n b ↦ by
    rw [hprod_val n b]
    by_cases hn : Even n
    · simp [hn, Prod.norm_def]
    · simp only [hn, ite_false]
      cases b <;> simp [A, Prod.norm_def, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 1)]
  have hlog_val : ∀ n : ℕ, ∀ b : Bool,
      Real.log ‖cocycleProd A Bool.not n b‖ = if Even n then 0 else 1 := fun n b ↦ by
    rw [hnorm_val n b]; split_ifs <;> simp [Real.log_exp]
  have hlog_int : ∀ n : ℕ, 1 ≤ n → Integrable (fun b ↦ Real.log ‖cocycleProd A Bool.not n b‖) μ :=
    fun n _ ↦ by
      have : (fun b ↦ Real.log ‖cocycleProd A Bool.not n b‖) =
          fun _ ↦ (if Even n then (0 : ℝ) else 1) := funext (hlog_val n)
      rw [this]; exact integrable_const _
  have hpos : ∀ n : ℕ, 1 ≤ n → ∀ᵐ b ∂μ, 0 < ‖cocycleProd A Bool.not n b‖ := fun n _ ↦
    Eventually.of_forall fun b ↦ by
      rw [hnorm_val n b]; split_ifs <;> positivity
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      -C * (n : ℝ) ≤ ∫ b, Real.log ‖cocycleProd A Bool.not n b‖ ∂μ :=
    ⟨0, fun n _ ↦ by
      simp_rw [hlog_val n]; rw [integral_const, probReal_univ, one_smul]
      split_ifs <;> norm_num⟩
  have hfk := (furstenberg_kesten_ergodic_const herg hlog_int hpos hbdd).1
  have hlam : sInf {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      r = (∫ b, Real.log ‖cocycleProd A Bool.not n b‖ ∂μ) / (n : ℝ)} = 0 := by
    refine le_antisymm ?_ ?_
    · have hbdd_S : BddBelow {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          r = (∫ b, Real.log ‖cocycleProd A Bool.not n b‖ ∂μ) / (n : ℝ)} :=
        ⟨0, by
          rintro _ ⟨n, _, rfl⟩
          simp_rw [hlog_val n]; rw [integral_const, probReal_univ, one_smul]
          split_ifs <;> positivity⟩
      refine csInf_le hbdd_S ⟨2, by omega, ?_⟩
      simp_rw [hlog_val 2]; simp
    · refine le_csInf ⟨(∫ b, Real.log ‖cocycleProd A Bool.not 1 b‖ ∂μ) / (1 : ℕ), 1, le_rfl, rfl⟩ ?_
      rintro _ ⟨n, _, rfl⟩
      simp_rw [hlog_val n]; rw [integral_const, probReal_univ, one_smul]
      split_ifs <;> positivity
  rw [hlam] at hfk
  have hI1 : ∫ b, Real.log ‖A b‖ ∂μ = 1 := by
    have : ∀ b : Bool, Real.log ‖A b‖ = 1 := fun b ↦ by
      cases b <;> simp [A, Prod.norm_def, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 1)]
    simp_rw [this]; rw [integral_const, probReal_univ, one_smul]
  exact ⟨hfk, hI1, by linarith⟩

end OptimizationDynamics.Test.Foundations.KingmanSubadditiveErgodic
