/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Meta.Provenance

/-!
# Stochastic Coordinate Quantization (`21.18`)

This module defines unbiased stochastic compressors and proves the tight coordinatewise
Bernoulli variance bound for `s`-level `QSGD` quantization (`[alistarh2017]`, Lemma 3.1) on
`EuclideanSpace ℝ (Fin d)`.
-/

@[expose] public section

namespace OptimizationDynamics.Distributed

noncomputable section

open OptimizationDynamics MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section QSGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An unbiased stochastic compressor `Q : Ω → H → H` over `(Ω, ℙ)` with variance parameter
`ω_q ≥ 0` (`[alistarh2017]`): for every `x : H`, `𝔼[Q(·, x)] = x` and
`𝔼[‖Q(·, x)‖²] ≤ (1 + ω_q) ‖x‖²`. -/
def IsUnbiasedCompressor {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : Ω → H → H) (ω_q : ℝ) : Prop :=
  (∀ x, Integrable (fun ω ↦ Q ω x) ℙ) ∧
  (∀ x, ∫ ω, Q ω x ∂ℙ = x) ∧
  (∀ x, Integrable (fun ω ↦ ‖Q ω x‖ ^ 2) ℙ) ∧
  (∀ x, ∫ ω, ‖Q ω x‖ ^ 2 ∂ℙ ≤ (1 + ω_q) * ‖x‖ ^ 2)

/-- `s`-level stochastic coordinate quantizer (`[alistarh2017]`) on `EuclideanSpace ℝ (Fin d)`
driven by independent uniform threshold draws `ω ∈ [0, 1]^d`. For `v ≠ 0`, each coordinate `j`
stochastically rounds `s |v_j| / ‖v‖` between adjacent integer quantization levels `⌊·⌋` and
`⌊·⌋ + 1`. -/
def stochasticQuantize {d : ℕ} (s : ℕ) (ω : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if v = 0 then 0
  else
    WithLp.equiv 2 (Fin d → ℝ) |>.symm fun j ↦
      let r := (s : ℝ) * |v j| / ‖v‖
      let l : ℝ := (Nat.floor r : ℝ)
      let p := r - l
      let q := if ω j ≤ p then l + 1 else l
      (‖v‖ * Real.sign (v j) / (s : ℝ)) * q

private lemma integral_Icc_zero_one_threshold {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, (if t ≤ p then a else b) ∂volume = p * a + (1 - p) * b := by
  have hdisj : Disjoint (Set.Icc (0 : ℝ) p) (Set.Ioc p 1) := by
    rw [Set.disjoint_iff]
    intro x ⟨⟨_, hxp⟩, hxgt, _⟩
    linarith
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) p ∪ Set.Ioc p 1 := by
    ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ⟨h0, h1⟩
      by_cases h : x ≤ p
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨hgt, h1⟩)
      · exact ⟨h0, h.trans hp1⟩
      · exact ⟨hp0.trans hgt.le, h1⟩
  have hm1 : MeasurableSet (Set.Icc (0 : ℝ) p) := measurableSet_Icc
  have hm2 : MeasurableSet (Set.Ioc p 1) := measurableSet_Ioc
  have hi1 : IntegrableOn (fun t : ℝ ↦ if t ≤ p then a else b) (Set.Icc 0 p) volume :=
    ((integrableOn_const (C := a) (hs := by simp)).congr_fun
      (fun t ht ↦ by simp [ht.2]) hm1)
  have hi2 : IntegrableOn (fun t : ℝ ↦ if t ≤ p then a else b) (Set.Ioc p 1) volume :=
    ((integrableOn_const (C := b) (hs := by simp)).congr_fun
      (fun t ht ↦ by simp [not_le.mpr ht.1]) hm2)
  rw [hunion, setIntegral_union hdisj hm2 hi1 hi2]
  have hA : ∫ t in Set.Icc (0 : ℝ) p, (if t ≤ p then a else b) ∂volume = p * a := by
    have hcon : ∫ t in Set.Icc (0 : ℝ) p, (if t ≤ p then a else b) ∂volume =
        ∫ _t in Set.Icc (0 : ℝ) p, a ∂volume :=
      setIntegral_congr_fun hm1 fun _ ht ↦ by
        split_ifs with h
        · rfl
        · exact absurd ht.2 h
    rw [hcon, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp0), sub_zero]
  have hB : ∫ t in Set.Ioc p 1, (if t ≤ p then a else b) ∂volume = (1 - p) * b := by
    have hcon : ∫ t in Set.Ioc p 1, (if t ≤ p then a else b) ∂volume =
        ∫ _t in Set.Ioc p 1, b ∂volume :=
      setIntegral_congr_fun hm2 fun _ ht ↦ by
        split_ifs with h
        · exact absurd ht.1 (not_lt.mpr h)
        · rfl
    rw [hcon, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  rw [hA, hB]

private lemma integrable_Icc_zero_one_threshold (p a b : ℝ) :
    Integrable (fun t : ℝ ↦ if t ≤ p then a else b) (volume.restrict (Set.Icc 0 1)) := by
  have hm : Measurable (fun t : ℝ ↦ if t ≤ p then a else b) :=
    Measurable.ite (measurableSet_Iic) measurable_const measurable_const
  exact Integrable.of_bound hm.aestronglyMeasurable (max |a| |b|)
    (ae_of_all _ fun t ↦ by split_ifs <;> simp)

/-- The `s`-level stochastic coordinate quantizer `stochasticQuantize` (`s ≥ 1`) over the uniform
product measure on `[0, 1]^d` satisfies `IsUnbiasedCompressor` with variance parameter
`ω_q = d / (4 s²)` (`[alistarh2017]` Lemma 3.1).
This theorem differs from `[alistarh2017]` Lemma 3.1 by using the tight coordinatewise Bernoulli
variance bound `p_j (1 - p_j) ≤ 1/4` directly for `ℓ₂`-normalized `EuclideanSpace ℝ (Fin d)`
vectors, yielding `ω_q = d / (4 s²)` without coordinate-sparsity assumptions. -/
@[main_result, cite alistarh2017 "Lemma 3.1, QSGD unbiased stochastic quantization variance"
    (relation := adapted)]
theorem stochasticQuantize_isUnbiasedCompressor {d s : ℕ} (hs : 0 < s) :
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let ℙ : Measure (Fin d → ℝ) := Measure.pi (fun _ ↦ μ₀)
    IsUnbiasedCompressor ℙ (stochasticQuantize s) ((d : ℝ) / (4 * (s : ℝ) ^ 2)) := by
  intro μ₀ ℙ
  have hμ₀ : IsProbabilityMeasure μ₀ :=
    ⟨by simp [μ₀, Real.volume_Icc]⟩
  have : IsProbabilityMeasure ℙ := ⟨by simp [ℙ]⟩
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let coordQ (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) : ℝ :=
    let r := (s : ℝ) * |v j| / ‖v‖
    let l : ℝ := (Nat.floor r : ℝ)
    let p := r - l
    let q := if t ≤ p then l + 1 else l
    (‖v‖ * Real.sign (v j) / (s : ℝ)) * q
  have hcoord_int : ∀ v j, Integrable (coordQ v j) μ₀ := fun v j ↦ by
    dsimp only [coordQ]
    exact (integrable_Icc_zero_one_threshold _ _ _).const_mul _
  have hcoord_sq_int : ∀ v j, Integrable (fun t ↦ (coordQ v j t) ^ 2) μ₀ := fun v j ↦ by
    dsimp only [coordQ]
    have hmeas : Measurable (fun t : ℝ ↦ ((‖v‖ * Real.sign (v j) / (s : ℝ)) *
        if t ≤ (s : ℝ) * |v j| / ‖v‖ - (Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) then
          (Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) + 1 else
          (Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ)) ^ 2) :=
      ((Measurable.ite measurableSet_Iic measurable_const measurable_const).const_mul _).pow_const
        2
    have hbd : ∀ t, ‖((‖v‖ * Real.sign (v j) / (s : ℝ)) *
        if t ≤ (s : ℝ) * |v j| / ‖v‖ - (Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) then
          (Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) + 1 else
          (Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ)) ^ 2‖ ≤
        (|(‖v‖ * Real.sign (v j) / (s : ℝ))| *
          ((Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) + 1)) ^ 2 := fun t ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_mul]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) 2
      split_ifs with hle
      · rw [abs_of_nonneg (by positivity)]
      · rw [abs_of_nonneg (by positivity)]; linarith
    exact Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hbd)
  have hcoord_eval : ∀ v (hv : v ≠ 0) j,
      ∫ t, coordQ v j t ∂μ₀ = v j ∧
        ∫ t, (coordQ v j t - v j) ^ 2 ∂μ₀ ≤ ‖v‖ ^ 2 / (4 * (s : ℝ) ^ 2) := fun v hv j ↦ by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set r := (s : ℝ) * |v j| / ‖v‖
    set l : ℝ := (Nat.floor r : ℝ)
    set p := r - l
    set c := ‖v‖ * Real.sign (v j) / (s : ℝ)
    have hr_nn : 0 ≤ r := by positivity
    have hp0 : 0 ≤ p := sub_nonneg.mpr (Nat.floor_le hr_nn)
    have hp1 : p ≤ 1 := by linarith [Nat.lt_floor_add_one r]
    have hmean_eq : c * r = v j := by
      have hsign : Real.sign (v j) * |v j| = v j := by
        rcases lt_trichotomy (v j) 0 with h | h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · rw [h, Real.sign_zero, abs_zero]; ring
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      dsimp only [c, r]
      calc
        (‖v‖ * Real.sign (v j) / (s : ℝ)) * ((s : ℝ) * |v j| / ‖v‖)
          = Real.sign (v j) * |v j| := by field_simp [hv_pos.ne', hs_pos.ne']
        _ = v j := hsign
    have hI : ∫ t, coordQ v j t ∂μ₀ = v j := by
      have hsplit : ∀ t, coordQ v j t =
          if t ≤ p then c * (l + 1) else c * l := fun t ↦ by
        dsimp only [coordQ, r, l, p, c]; split_ifs <;> ring
      simp_rw [hsplit]
      rw [integral_Icc_zero_one_threshold hp0 hp1]
      have hl1 : p * (c * (l + 1)) + (1 - p) * (c * l) = c * (l + p) := by ring
      rw [hl1, show l + p = r by dsimp only [p]; ring, hmean_eq]
    have hsub : ∀ t, (coordQ v j t - v j) ^ 2 =
        if t ≤ p then c ^ 2 * (1 - p) ^ 2 else c ^ 2 * p ^ 2 := fun t ↦ by
      have h1 : coordQ v j t - v j = if t ≤ p then c * (1 - p) else -(c * p) := by
        have hq_eq : coordQ v j t = c * (if t ≤ p then l + 1 else l) := rfl
        rw [hq_eq, ← hmean_eq]
        have hrp : r = l + p := by dsimp only [p]; ring
        rw [hrp]
        split_ifs <;> ring
      rw [h1]
      split_ifs <;> ring
    have hvar_eq : ∫ t, (coordQ v j t - v j) ^ 2 ∂μ₀ =
        p * (1 - p) * c ^ 2 := by
      simp_rw [hsub]
      rw [integral_Icc_zero_one_threshold hp0 hp1]
      ring
    have hp_bd : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hc_bd : c ^ 2 ≤ ‖v‖ ^ 2 / (s : ℝ) ^ 2 := by
      have hsign_sq : (Real.sign (v j)) ^ 2 ≤ 1 := by
        rcases lt_trichotomy (v j) 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      have heq : c ^ 2 = (Real.sign (v j)) ^ 2 * (‖v‖ ^ 2 / (s : ℝ) ^ 2) := by
        dsimp only [c]; ring
      rw [heq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsign_sq (by positivity)
    refine ⟨hI, ?_⟩
    rw [hvar_eq]
    calc
      p * (1 - p) * c ^ 2 ≤ (1 / 4 : ℝ) * (‖v‖ ^ 2 / (s : ℝ) ^ 2) :=
          mul_le_mul hp_bd hc_bd (sq_nonneg c) (by norm_num)
      _ = ‖v‖ ^ 2 / (4 * (s : ℝ) ^ 2) := by ring
  have hq_meas : ∀ v (hv : v ≠ 0) j, Measurable (fun ω : Fin d → ℝ ↦ coordQ v j (ω j)) :=
    fun v _ j ↦ by
      dsimp only [coordQ]
      exact ((Measurable.ite measurableSet_Iic measurable_const measurable_const).const_mul _).comp
        (measurable_pi_apply j)
  have h_all_int : ∀ v, Integrable (fun ω ↦ stochasticQuantize s ω v) ℙ := fun v ↦ by
    by_cases hv : v = 0
    · simp [stochasticQuantize, hv]
    · have heq : (fun ω ↦ stochasticQuantize s ω v) =
          fun ω ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
            (fun j ↦ coordQ v j (ω j)) := by
        ext ω j; simp [stochasticQuantize, hv, coordQ]
      rw [heq]
      have hmeas_vec : AEStronglyMeasurable (fun ω : Fin d → ℝ ↦
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
            (fun j ↦ coordQ v j (ω j))) ℙ :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
          |>.comp_aestronglyMeasurable
          (measurable_pi_iff.mpr fun j ↦ hq_meas v hv j).stronglyMeasurable.aestronglyMeasurable
      let B : ℝ := Real.sqrt (∑ j : Fin d, (|(‖v‖ * Real.sign (v j) / (s : ℝ))| *
        ((Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) + 1)) ^ 2)
      refine Integrable.of_bound hmeas_vec B (ae_of_all _ fun ω ↦ ?_)
      refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change (coordQ v j (ω j)) ^ 2 ≤ _
      rw [← sq_abs, abs_mul]
      dsimp only [coordQ]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) 2
      split_ifs <;> (rw [abs_of_nonneg (by positivity)]; try linarith)
  have h_mean : ∀ v, ∫ ω, stochasticQuantize s ω v ∂ℙ = v := fun v ↦ by
    by_cases hv : v = 0
    · simp [stochasticQuantize, hv]
    · ext j
      let Lproj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
      have hproj := Lproj.integral_comp_comm (h_all_int v)
      have hL_eval : ∀ x : EuclideanSpace ℝ (Fin d), Lproj x = x j := fun x ↦ rfl
      have hsub : (fun ω ↦ Lproj (stochasticQuantize s ω v)) =
          fun ω ↦ coordQ v j (ω j) := by
        ext ω; simp [Lproj, stochasticQuantize, hv, coordQ]
      have hcoord_meas : StronglyMeasurable (coordQ v j) := by
        dsimp only [coordQ]
        exact ((Measurable.ite measurableSet_Iic measurable_const
          measurable_const).const_mul _).stronglyMeasurable
      have hmp : ∫ ω, coordQ v j (ω j) ∂ℙ = ∫ t, coordQ v j t ∂μ₀ := by
        rw [← (measurePreserving_eval (fun _ : Fin d ↦ μ₀) j).map_eq,
          integral_map (measurable_pi_apply j).aemeasurable hcoord_meas.aestronglyMeasurable]
      rw [← hL_eval _, ← hproj, hsub, hmp, (hcoord_eval v hv j).1]
  have h_sq_int : ∀ v, Integrable (fun ω ↦ ‖stochasticQuantize s ω v‖ ^ 2) ℙ := fun v ↦ by
    by_cases hv : v = 0
    · simp [stochasticQuantize, hv]
    · have hmeas : AEStronglyMeasurable (fun ω ↦ ‖stochasticQuantize s ω v‖ ^ 2) ℙ :=
        (h_all_int v).aestronglyMeasurable.norm.pow 2
      let B : ℝ := ∑ j : Fin d, (|(‖v‖ * Real.sign (v j) / (s : ℝ))| *
        ((Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) + 1)) ^ 2
      refine Integrable.of_bound hmeas B (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcoord : stochasticQuantize s ω v j = coordQ v j (ω j) := by
        simp [stochasticQuantize, hv, coordQ]
      rw [hcoord, ← sq_abs]
      dsimp only [coordQ]
      rw [abs_mul]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) 2
      split_ifs <;> (rw [abs_of_nonneg (by positivity)]; try linarith)
  have h_var : ∀ v, ∫ ω, ‖stochasticQuantize s ω v‖ ^ 2 ∂ℙ ≤
      (1 + (d : ℝ) / (4 * (s : ℝ) ^ 2)) * ‖v‖ ^ 2 := fun v ↦ by
    by_cases hv : v = 0
    · simp [stochasticQuantize, hv]
    · have hdiff_int : Integrable (fun ω ↦ ‖stochasticQuantize s ω v - v‖ ^ 2) ℙ := by
        have h1 : ∀ ω, ‖stochasticQuantize s ω v - v‖ ^ 2 ≤
            2 * ‖stochasticQuantize s ω v‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun ω ↦ by
          have htri := norm_sub_le (stochasticQuantize s ω v) v
          nlinarith [sq_nonneg (‖stochasticQuantize s ω v‖ - ‖v‖),
            norm_nonneg (stochasticQuantize s ω v - v), norm_nonneg (stochasticQuantize s ω v),
            norm_nonneg v]
        refine Integrable.mono' ((h_sq_int v).const_mul 2 |>.add (integrable_const (2 * ‖v‖ ^ 2)))
          (((h_all_int v).sub (integrable_const v)).aestronglyMeasurable.norm.pow 2) ?_
        exact ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact h1 ω
      have hcoord_sub_int : ∀ j : Fin d,
          Integrable (fun ω ↦ (coordQ v j (ω j) - v j) ^ 2) ℙ := fun j ↦ by
        have hbd : ∀ ω : Fin d → ℝ, ‖(coordQ v j (ω j) - v j) ^ 2‖ ≤
            (|(‖v‖ * Real.sign (v j) / (s : ℝ))| *
              ((Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) + 1) + |v j|) ^ 2 := fun ω ↦ by
          have hle : |coordQ v j (ω j)| ≤ |(‖v‖ * Real.sign (v j) / (s : ℝ))| *
              ((Nat.floor ((s : ℝ) * |v j| / ‖v‖) : ℝ) + 1) := by
            dsimp only [coordQ]; rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            split_ifs <;> (rw [abs_of_nonneg (by positivity)]; try linarith)
          rw [Real.norm_eq_abs, abs_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          linarith [abs_sub (coordQ v j (ω j)) (v j), hle]
        exact Integrable.of_bound
          (((hq_meas v hv j).sub measurable_const).pow_const 2).aestronglyMeasurable _
          (ae_of_all _ hbd)
      have hdiff_eq : ∀ ω, ‖stochasticQuantize s ω v - v‖ ^ 2 =
          ∑ j : Fin d, (coordQ v j (ω j) - v j) ^ 2 := fun ω ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [stochasticQuantize, hv, coordQ]
      have hdiff_bd : ∫ ω, ‖stochasticQuantize s ω v - v‖ ^ 2 ∂ℙ ≤
          ((d : ℝ) / (4 * (s : ℝ) ^ 2)) * ‖v‖ ^ 2 := by
        simp_rw [hdiff_eq]
        rw [integral_finsetSum _ fun j _ ↦ hcoord_sub_int j]
        calc
          ∑ j : Fin d, ∫ ω, (coordQ v j (ω j) - v j) ^ 2 ∂ℙ
            = ∑ j : Fin d, ∫ t, (coordQ v j t - v j) ^ 2 ∂μ₀ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hm : StronglyMeasurable (fun t ↦ (coordQ v j t - v j) ^ 2) := by
                  dsimp only [coordQ]
                  exact (((Measurable.ite measurableSet_Iic measurable_const
                    measurable_const).const_mul _).sub measurable_const).pow_const
                      2 |>.stronglyMeasurable
                rw [← (measurePreserving_eval (fun _ : Fin d ↦ μ₀) j).map_eq,
                  integral_map (measurable_pi_apply j).aemeasurable hm.aestronglyMeasurable]
          _ ≤ ∑ _j : Fin d, ‖v‖ ^ 2 / (4 * (s : ℝ) ^ 2) :=
                Finset.sum_le_sum fun j _ ↦ (hcoord_eval v hv j).2
          _ = ((d : ℝ) / (4 * (s : ℝ) ^ 2)) * ‖v‖ ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hcross_int : Integrable (fun ω ↦ ⟪stochasticQuantize s ω v, v⟫_ℝ) ℙ := by
        let Linner : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (innerSL ℝ).flip v
        exact Linner.integrable_comp (h_all_int v)
      have hcross_eq : ∫ ω, ⟪stochasticQuantize s ω v, v⟫_ℝ ∂ℙ = ‖v‖ ^ 2 := by
        let Linner : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (innerSL ℝ).flip v
        have hc := Linner.integral_comp_comm (h_all_int v)
        have hev : ∫ ω, ⟪stochasticQuantize s ω v, v⟫_ℝ ∂ℙ =
            Linner (∫ ω, stochasticQuantize s ω v ∂ℙ) := hc
        rw [hev, h_mean v]
        exact real_inner_self_eq_norm_sq v
      have hsplit : ∀ ω, ‖stochasticQuantize s ω v‖ ^ 2 =
          (‖stochasticQuantize s ω v - v‖ ^ 2 + 2 * ⟪stochasticQuantize s ω v, v⟫_ℝ) -
            ‖v‖ ^ 2 := fun ω ↦ by
        rw [norm_sub_sq_real]; ring
      simp_rw [hsplit]
      have hsub_int := integral_sub (hdiff_int.add (hcross_int.const_mul 2))
        (integrable_const (‖v‖ ^ 2))
      have hadd_int := integral_add hdiff_int (hcross_int.const_mul 2)
      simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
        one_mul, hcross_eq] at hadd_int hsub_int
      linarith [hsub_int, hadd_int, hdiff_bd]
  exact ⟨h_all_int, h_mean, h_sq_int, h_var⟩

end QSGD

end

end OptimizationDynamics.Distributed
