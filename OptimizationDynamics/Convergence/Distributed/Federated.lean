/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.GradientHelpers
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Process.Filtration
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.MartingaleDifference
import OptimizationDynamics.Sequences.Recurrence

/-!
# Federated Averaging (`FedAvg`) and Client Heterogeneity (`SCAFFOLD`, `21.15`–`21.16`)

This module formalizes convergence of Federated Learning with `E ≥ 1` local SGD steps per round
on heterogeneous clients `i : V` over an arbitrary real Hilbert space `H`:
- `IsFedAvg` & `fedavg_expected_convergence` (`[mcmahan2017]`, `[stich2019]`): proves expected
  contraction of `𝔼[‖x_R - xStar‖²]` with linear speedup `8 η σ² / (μ |V|)`, local SGD variance
  drift `72 η² E L² σ² / μ²`, and the explicit client-heterogeneity drift penalty
  `648 η² E² L² ζ_*² / μ²` proportional to `ζ_*² = |V|⁻¹ ∑_i ‖F_i(xStar)‖²`.
- `IsScaffold` & `scaffold_expected_convergence` (`[karimireddy2020]`): adds per-client control
  variates `c_{r,i}` updated via round-averaged stochastic gradients (Option II), completely
  eliminating the `ζ_*²` heterogeneity drift and establishing linear convergence when `σ = 0` and
  a heterogeneity-free `O(η σ² / (μ |V|) + η² E L² σ² / μ²)` neighborhood in general.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section Federated

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Trajectory predicate for Federated Averaging (`FedAvg` / Local SGD, `[mcmahan2017]`,
`[stich2019]`): in each round `r`, every client `i : V` runs `E` local stochastic gradient steps
starting from `x r` with stepsize `η`, and the server averages the final local states. -/
def IsFedAvg (E : ℕ) (η : ℝ) (F : V → H → H)
    (x : ℕ → Ω → H) (u : ℕ → ℕ → Ω → V → H) (ξ : ℕ → ℕ → V → Ω → H) : Prop :=
  (∀ r ω i, u r 0 ω i = x r ω) ∧
  (∀ r e ω i, u r (e + 1) ω i = u r e ω i - η • (F i (u r e ω i) + ξ r e i ω)) ∧
  (∀ r ω, x (r + 1) ω = avgVec (fun i ↦ u r E ω i))

/-- Trajectory predicate for `SCAFFOLD` (`[karimireddy2020]`, Option II): each client `i : V`
performs `E` variance-reduced local steps correcting for drift via control variates `c r · i` and
updating `c (r + 1) · i` from its round-averaged local gradient estimators. -/
def IsScaffold (E : ℕ) (η : ℝ) (F : V → H → H)
    (x : ℕ → Ω → H) (c : ℕ → Ω → V → H)
    (u : ℕ → ℕ → Ω → V → H) (ξ : ℕ → ℕ → V → Ω → H) : Prop :=
  (∀ r ω i, u r 0 ω i = x r ω) ∧
  (∀ r e ω i, u r (e + 1) ω i =
    u r e ω i - η • (F i (u r e ω i) + ξ r e i ω - c r ω i + avgVec (c r ω))) ∧
  (∀ r ω, x (r + 1) ω = avgVec (fun i ↦ u r E ω i)) ∧
  (∀ r ω i, c (r + 1) ω i =
    (E : ℝ)⁻¹ • ∑ e ∈ Finset.range E, (F i (u r e ω i) + ξ r e i ω))

private lemma fed_sum_norm_sub_avgVec_sq_le (z : V → H) :
    ∑ i : V, ‖z i - avgVec z‖ ^ 2 ≤ ∑ i : V, ‖z i‖ ^ 2 := by
  have h1 := sum_norm_sub_eq_add z (0 : H)
  simp only [sub_zero, consensusEnergy] at h1
  have hnn : 0 ≤ (Fintype.card V : ℝ) * ‖avgVec z‖ ^ 2 := by positivity
  linarith

private lemma fed_avgVec_norm_sq_le (z : V → H) :
    ‖avgVec z‖ ^ 2 ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖z i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := sum_norm_sub_eq_add z (0 : H)
  simp only [sub_zero, consensusEnergy] at h1
  have hnn : 0 ≤ ∑ i : V, ‖z i - avgVec z‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : (Fintype.card V : ℝ) * ‖avgVec z‖ ^ 2 ≤ ∑ i : V, ‖z i‖ ^ 2 := by linarith
  exact (le_inv_mul_iff₀ hn_pos).mpr (by linarith)

omit [Fintype V] [Nonempty V] in
private lemma fed_young_step_bound (a b : H) {E : ℕ} (hE : 0 < E)
    {η B : ℝ} (hη_pos : 0 < η) (hb : ‖b‖ ^ 2 ≤ B) :
    ‖a - η • b‖ ^ 2 ≤
      (1 + (2 * (E : ℝ))⁻¹) * ‖a‖ ^ 2 + (1 + 2 * (E : ℝ)) * η ^ 2 * B := by
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hy := young_sub_sq a (η • b) (by positivity : 0 < (2 * (E : ℝ))⁻¹)
  have hnorm_sm : ‖η • b‖ ^ 2 = η ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
  rw [hnorm_sm, inv_inv] at hy
  have h12E : 0 ≤ 1 + 2 * (E : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hb (mul_nonneg h12E (sq_nonneg η))
  linarith

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma fed_tri3_sq (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (by linarith [norm_add_le a b])
  nlinarith [norm_nonneg (a + b + c), norm_nonneg a, norm_nonneg b, norm_nonneg c,
    sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma fed_tri4_sq (a b c d : H) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 + 4 * ‖d‖ ^ 2 := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  nlinarith [norm_nonneg (a + b + c + d), norm_nonneg a, norm_nonneg b, norm_nonneg c,
    norm_nonneg d, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

omit [Nonempty V] in
private lemma fed_avgVec_memLp_two {ℙ : Measure Ω}
    {z : V → Ω → H} (hz : ∀ i, MemLp (z i) 2 ℙ) :
    MemLp (fun ω ↦ avgVec (fun i ↦ z i ω)) 2 ℙ := by
  convert (memLp_finsetSum Finset.univ fun i _ ↦ hz i).const_smul (Fintype.card V : ℝ)⁻¹ using 1
  ext ω; simp [avgVec]

omit [Nonempty V] in
private lemma fed_avgVec_stronglyMeasurable {m : MeasurableSpace Ω}
    {z : V → Ω → H} (hz : ∀ i, StronglyMeasurable[m] (z i)) :
    StronglyMeasurable[m] (fun ω ↦ avgVec (fun i ↦ z i ω)) := by
  convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hz i).const_smul
    (Fintype.card V : ℝ)⁻¹ using 1
  ext ω; simp [avgVec]

omit [Nonempty V] [InnerProductSpace ℝ H] in
private lemma fed_lipschitz_memLp_two {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {G : H → H} {L : NNReal} (hL : LipschitzWith L G)
    {y : Ω → H} (hy : MemLp y 2 ℙ) (y₀ : H) :
    MemLp (fun ω ↦ G (y ω)) 2 ℙ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ G (y ω)) ℙ :=
    hL.continuous.comp_aestronglyMeasurable hy.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ ‖G y₀‖ + (L : ℝ) * (‖y ω‖ + ‖y₀‖)) 2 ℙ :=
    (memLp_const ‖G y₀‖).add ((hy.norm.add (memLp_const ‖y₀‖)).const_mul (L : ℝ))
  refine hdom.mono hmeas (ae_of_all ℙ fun ω ↦ ?_)
  have hlip : ‖G (y ω) - G y₀‖ ≤ (L : ℝ) * ‖y ω - y₀‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul (y ω) y₀
  have h1 : ‖G (y ω)‖ ≤ ‖G (y ω) - G y₀‖ + ‖G y₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (G (y ω) - G y₀) (G y₀)
  have h2 : ‖y ω - y₀‖ ≤ ‖y ω‖ + ‖y₀‖ := norm_sub_le _ _
  have hnn2 : 0 ≤ ‖G y₀‖ + (L : ℝ) * (‖y ω‖ + ‖y₀‖) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn2]
  nlinarith [L.coe_nonneg]

omit [Fintype V] [Nonempty V] in
private lemma fed_dual_integrable {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {ξ : Ω → H} (hξ : MemLp ξ 2 ℙ) :
    Integrable (fun ω ↦ innerSL ℝ (ξ ω)) ℙ := by
  have hmem : MemLp (fun ω ↦ innerSL ℝ (ξ ω)) 2 ℙ :=
    hξ.mono ((innerSL ℝ (E := H)).continuous.comp_aestronglyMeasurable hξ.aestronglyMeasurable)
      (ae_of_all ℙ fun ω ↦ by simp)
  exact hmem.integrable one_le_two

private lemma fed_avg_noise_variance
    {ℙ : Measure Ω}
    {ξ : V → Ω → H} {σ : ℝ}
    (hL2 : ∀ i, MemLp (ξ i) 2 ℙ)
    (hvar : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ = 0) :
    Integrable (fun ω ↦ ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2) ℙ ∧
      ∫ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 ∂ℙ ≤ σ ^ 2 / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have havg_mem : MemLp (fun ω ↦ avgVec (fun i ↦ ξ i ω)) 2 ℙ := fed_avgVec_memLp_two hL2
  have hint_avg : Integrable (fun ω ↦ ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2) ℙ :=
    havg_mem.norm.integrable_sq
  have hint_pair : ∀ i j : V, Integrable (fun ω ↦ ⟪ξ i ω, ξ j ω⟫_ℝ) ℙ := fun i j ↦
    ((hL2 i).norm.integrable_mul (hL2 j).norm).mono'
      ((hL2 i).aestronglyMeasurable.inner (hL2 j).aestronglyMeasurable)
      (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hexpand : ∀ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 =
      (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ i : V, ∑ j : V, ⟪ξ i ω, ξ j ω⟫_ℝ := fun ω ↦ by
    simp only [avgVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hcalc : ∫ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 ∂ℙ =
      (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ i : V, ∑ j : V, ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ := by
    simp_rw [hexpand]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_pair i j)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_pair i j
  have hdiag : ∑ i : V, ∑ j : V, ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ = ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ := by
    classical
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Finset.sum_eq_single i (fun j _ hji ↦ huncorr i j hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    simp_rw [real_inner_self_eq_norm_sq]
  rw [hcalc, hdiag]
  refine ⟨hint_avg, ?_⟩
  have hsum_le : ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ ≤ (Fintype.card V : ℝ) * σ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hvar i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])

private lemma fed_det_avg_step
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_ub : η ≤ (L : ℝ)⁻¹)
    (z : V → H) :
    ‖avgVec z - η • avgVec (fun i ↦ F i (z i)) - xStar‖ ^ 2 ≤
      (1 - η * μ / 2) * ‖avgVec z - xStar‖ ^ 2 +
        (3 * η * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) * consensusEnergy z := by
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  set zBar := avgVec z
  set gBar := avgVec (fun i ↦ F i (z i))
  set gAvg := FAvg F zBar
  have hgrad_bd : ‖zBar - η • gAvg - xStar‖ ^ 2 ≤ (1 - η * μ) * ‖zBar - xStar‖ ^ 2 := by
    have havg_sc := avg_strongConvexOn hf
    have havg_fderiv : ∀ y, HasFDerivAt (fAvg f) (innerSL ℝ (FAvg F y)) y := avg_hasFDerivAt hF
    have havg_lip := avg_lipschitzWith hL
    have hsec := strongSmooth_sector_bound havg_sc havg_fderiv havg_lip hμ hμL zBar xStar
    rw [hxStar, sub_zero] at hsec
    have hnorm_sq : ‖zBar - η • gAvg - xStar‖ ^ 2 =
        ‖zBar - xStar‖ ^ 2 - 2 * η * ⟪gAvg, zBar - xStar⟫_ℝ + η ^ 2 * ‖gAvg‖ ^ 2 := by
      have heq : zBar - η • gAvg - xStar = (zBar - xStar) - η • gAvg := by abel
      rw [heq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg hη_pos.le, mul_pow]
      ring
    have h_quad : (2 * η * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖zBar - xStar‖ ^ 2 +
        (2 * η / ((L : ℝ) + μ)) * ‖gAvg‖ ^ 2 ≤ 2 * η * ⟪gAvg, zBar - xStar⟫_ℝ := by
      have hLpμ : 0 < (L : ℝ) + μ := by linarith
      have h1 := mul_le_mul_of_nonneg_left hsec (show 0 ≤ 2 * η / ((L : ℝ) + μ) by positivity)
      have hlhs : (2 * η / ((L : ℝ) + μ)) *
          (μ * (L : ℝ) * ‖zBar - xStar‖ ^ 2 + ‖gAvg‖ ^ 2) =
          (2 * η * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖zBar - xStar‖ ^ 2 +
            (2 * η / ((L : ℝ) + μ)) * ‖gAvg‖ ^ 2 := by ring
      have hrhs : (2 * η / ((L : ℝ) + μ)) * (((L : ℝ) + μ) * ⟪gAvg, zBar - xStar⟫_ℝ) =
          2 * η * ⟪gAvg, zBar - xStar⟫_ℝ := by field_simp [hLpμ.ne']
      rw [hlhs, hrhs] at h1
      exact h1
    have hη_le_g : η ^ 2 * ‖gAvg‖ ^ 2 ≤ (2 * η / ((L : ℝ) + μ)) * ‖gAvg‖ ^ 2 := by
      have h2L : η ≤ 2 / ((L : ℝ) + μ) :=
        hη_ub.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hL_pos (by linarith)]; linarith)
      have hη2 : η ^ 2 ≤ 2 * η / ((L : ℝ) + μ) := by
        have hmul := mul_le_mul_of_nonneg_left h2L hη_pos.le
        have hrhs : η * (2 / ((L : ℝ) + μ)) = 2 * η / ((L : ℝ) + μ) := by ring
        rw [← sq] at hmul
        exact hmul.trans_eq hrhs
      exact mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
    have hμ_ge : η * μ * ‖zBar - xStar‖ ^ 2 ≤
        (2 * η * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖zBar - xStar‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ (by linarith)]
      have hημ_pos : 0 ≤ η * μ := mul_nonneg hη_pos.le hμ.le
      nlinarith
    linarith
  have herr_bd : ‖gAvg - gBar‖ ^ 2 ≤ (L : ℝ) ^ 2 / (Fintype.card V : ℝ) * consensusEnergy z := by
    have h := norm_avg_grad_sub_sq_le hL z
    rw [norm_sub_rev] at h
    exact h.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hε_pos : 0 < η * μ / 2 := by positivity
  have hyoung := young_add_sq (zBar - η • gAvg - xStar) (η • (gAvg - gBar)) hε_pos
  have hsplit : zBar - η • gBar - xStar = (zBar - η • gAvg - xStar) + η • (gAvg - gBar) := by
    rw [smul_sub]; abel
  have hc1 : (1 + η * μ / 2) * (1 - η * μ) ≤ 1 - η * μ / 2 := by
    nlinarith [sq_nonneg (η * μ)]
  have hημ : η * μ ≤ 1 := by
    have h1 : η * μ ≤ (L : ℝ)⁻¹ * (L : ℝ) := mul_le_mul hη_ub hμL hμ.le (by positivity)
    simpa only [inv_mul_cancel₀ hL_pos.ne'] using h1
  have h2 : (1 + (η * μ / 2)⁻¹) * η ^ 2 = η ^ 2 + 2 * η / μ := by field_simp [hη_pos.ne', hμ.ne']
  have h3 : η ^ 2 ≤ η / μ := by rw [le_div_iff₀ hμ]; nlinarith only [hη_pos, hημ]
  have hc2 : (1 + (η * μ / 2)⁻¹) * η ^ 2 ≤ 3 * η / μ := by
    linarith [h2, h3, show η / μ + 2 * η / μ = 3 * η / μ by ring]
  have hnorm_e : ‖η • (gAvg - gBar)‖ ^ 2 = η ^ 2 * ‖gAvg - gBar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
  rw [hsplit]
  have h1 := mul_le_mul_of_nonneg_left hgrad_bd (show 0 ≤ 1 + η * μ / 2 by positivity)
  have h2' := mul_le_mul_of_nonneg_left (hnorm_e ▸ mul_le_mul_of_nonneg_left herr_bd (sq_nonneg η))
    (show 0 ≤ 1 + (η * μ / 2)⁻¹ by positivity)
  have h3' := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖zBar - xStar‖)
  have h4' := mul_le_mul_of_nonneg_right hc2
    (show 0 ≤ (L : ℝ) ^ 2 / (Fintype.card V : ℝ) * consensusEnergy z by
      unfold consensusEnergy; positivity)
  have ha1 : (1 + η * μ / 2) * ((1 - η * μ) * ‖zBar - xStar‖ ^ 2) =
      ((1 + η * μ / 2) * (1 - η * μ)) * ‖zBar - xStar‖ ^ 2 := by ring
  have ha2 : (1 + (η * μ / 2)⁻¹) * (η ^ 2 * ((L : ℝ) ^ 2 / (Fintype.card V : ℝ) *
        consensusEnergy z)) =
      ((1 + (η * μ / 2)⁻¹) * η ^ 2) * ((L : ℝ) ^ 2 / (Fintype.card V : ℝ) *
        consensusEnergy z) := by ring
  have ha3 : (3 * η / μ) * ((L : ℝ) ^ 2 / (Fintype.card V : ℝ) * consensusEnergy z) =
      (3 * η * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) * consensusEnergy z := by ring
  linarith [hyoung, h1, h2', h3', h4', ha1, ha2, ha3]

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma fed_one_minus_pow_le {E : ℕ} {t : ℝ} (ht_nn : 0 ≤ t)
    (ht_ub : (E : ℝ) * t ≤ 1) (k : ℕ) (hk : k ≤ E) :
    (1 - t) ^ k ≤ 1 - (k : ℝ) * t / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
      have hm_le : m ≤ E := Nat.le_of_succ_le hk
      have ihm := ih hm_le
      have hm_t : (m : ℝ) * t ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) ht_nn).trans ht_ub
      have h1t_nn : 0 ≤ 1 - t := by
        cases E with
        | zero => simp at hk
        | succ E' =>
            have hE : (1 : ℝ) ≤ (E'.succ : ℝ) := by exact_mod_cast Nat.succ_pos E'
            nlinarith
      have hstep : (1 - t) ^ (m + 1) ≤ (1 - t) * (1 - (m : ℝ) * t / 2) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ihm h1t_nn
      have hquad : (1 - t) * (1 - (m : ℝ) * t / 2) ≤ 1 - ((m + 1 : ℕ) : ℝ) * t / 2 := by
        push_cast; nlinarith [sq_nonneg t]
      exact hstep.trans hquad

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma fed_growth_bound {E : ℕ} (hE : 0 < E) {d : ℕ → ℝ} {b : ℝ}
    (hd0 : d 0 = 0) (hb_nn : 0 ≤ b)
    (hstep : ∀ e, e < E → d (e + 1) ≤ (1 + (E : ℝ)⁻¹) * d e + b) :
    ∀ e, e ≤ E → d e ≤ 3 * (E : ℝ) * b := by
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hexp_le : (1 + (E : ℝ)⁻¹) ^ E ≤ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity)
      (show 1 + (E : ℝ)⁻¹ ≤ Real.exp (E : ℝ)⁻¹ by linarith [Real.add_one_le_exp (E : ℝ)⁻¹]) E
    have heq : (Real.exp (E : ℝ)⁻¹) ^ E = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hE_pos.ne']
    linarith [Real.exp_one_lt_d9, hpow, heq]
  have hq_ge1 : (1 : ℝ) ≤ 1 + (E : ℝ)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hE_pos.le)
  have hbound : ∀ e, e ≤ E → d e ≤ (e : ℝ) * (1 + (E : ℝ)⁻¹) ^ e * b := fun e he ↦ by
    induction e with
    | zero => simp [hd0]
    | succ m ih =>
        have hm : m < E := Nat.lt_of_succ_le he
        have hpow_nn : 0 ≤ (1 + (E : ℝ)⁻¹) ^ (m + 1) := zero_le_one.trans (one_le_pow₀ hq_ge1)
        have h1 : (1 + (E : ℝ)⁻¹) * ((m : ℝ) * (1 + (E : ℝ)⁻¹) ^ m * b) =
            (m : ℝ) * (1 + (E : ℝ)⁻¹) ^ (m + 1) * b := by rw [pow_succ']; ring
        have hm_mul := mul_le_mul_of_nonneg_left (ih hm.le) (zero_le_one.trans hq_ge1)
        rw [h1] at hm_mul
        have hmono : (m : ℝ) * (1 + (E : ℝ)⁻¹) ^ (m + 1) * b + b ≤
            ((m + 1 : ℕ) : ℝ) * (1 + (E : ℝ)⁻¹) ^ (m + 1) * b := by
          have heq : ((m + 1 : ℕ) : ℝ) * (1 + (E : ℝ)⁻¹) ^ (m + 1) * b =
              (m : ℝ) * (1 + (E : ℝ)⁻¹) ^ (m + 1) * b + (1 + (E : ℝ)⁻¹) ^ (m + 1) * b := by
            push_cast; ring
          have hge : b ≤ (1 + (E : ℝ)⁻¹) ^ (m + 1) * b := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hq_ge1) hb_nn
          linarith [heq, hge]
        linarith [hstep m hm, hm_mul, hmono]
  intro e he
  exact (hbound e he).trans <| mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr he)
    ((pow_le_pow_right₀ hq_ge1 he).trans hexp_le) (by positivity) hE_pos.le) hb_nn |>.trans_eq
    (by ring)

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma fed_affine_unroll {E : ℕ} {a : ℕ → ℝ} {q c : ℝ}
    (hq_nn : 0 ≤ q) (hq_le : q ≤ 1) (hc_nn : 0 ≤ c)
    (hstep : ∀ e, e < E → a (e + 1) ≤ q * a e + c) :
    a E ≤ q ^ E * a 0 + (E : ℝ) * c := by
  have hbound : ∀ k, k ≤ E → a k ≤ q ^ k * a 0 + (k : ℝ) * c := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
        have hm : m < E := Nat.lt_of_succ_le hk
        have hqc : q * ((m : ℝ) * c) + c ≤ ((m + 1 : ℕ) : ℝ) * c := by
          push_cast
          linarith [mul_le_mul_of_nonneg_right hq_le (by positivity : 0 ≤ (m : ℝ) * c)]
        have hm_mul := mul_le_mul_of_nonneg_left (ih hm.le) hq_nn
        have hpow_eq : q * (q ^ m * a 0 + (m : ℝ) * c) + c =
            q ^ (m + 1) * a 0 + (q * ((m : ℝ) * c) + c) := by rw [pow_succ']; ring
        linarith [hstep m hm, hqc, hm_mul, hpow_eq]
  exact hbound E le_rfl

private lemma fed_local_step_mse
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ)
    {d e_n ξ : Ω → H} {η : ℝ}
    (hd_L2 : MemLp d 2 ℙ) (he_L2 : MemLp e_n 2 ℙ) (hξ_L2 : MemLp ξ 2 ℙ)
    (hd_meas : StronglyMeasurable[m] d)
    (hξ_zero : ℙ[fun ω ↦ innerSL ℝ (ξ ω) | m] =ᵐ[ℙ] 0)
    (he_eq : ∀ ω, e_n ω = η • ξ ω) :
    ∫ ω, ‖d ω - e_n ω‖ ^ 2 ∂ℙ =
      (∫ ω, ‖d ω‖ ^ 2 ∂ℙ) + η ^ 2 * ∫ ω, ‖ξ ω‖ ^ 2 ∂ℙ := by
  have hd_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) ℙ := hd_L2.norm.integrable_sq
  have he_int : Integrable (fun ω ↦ ‖e_n ω‖ ^ 2) ℙ := he_L2.norm.integrable_sq
  have hcross_int : Integrable (fun ω ↦ ⟪e_n ω, d ω⟫_ℝ) ℙ :=
    (he_L2.norm.integrable_mul hd_L2.norm).mono'
      (he_L2.aestronglyMeasurable.inner hd_L2.aestronglyMeasurable)
      (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hcross_0 : ∫ ω, ⟪e_n ω, d ω⟫_ℝ ∂ℙ = 0 := by
    have hint_raw : Integrable (fun ω ↦ ⟪ξ ω, d ω⟫_ℝ) ℙ :=
      (hξ_L2.norm.integrable_mul hd_L2.norm).mono'
        (hξ_L2.aestronglyMeasurable.inner hd_L2.aestronglyMeasurable)
        (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have h0 : ∫ ω, ⟪ξ ω, d ω⟫_ℝ ∂ℙ = 0 := by
      simpa only [innerSL_apply_apply] using
        integral_apply_eq_zero hm hd_meas hint_raw (fed_dual_integrable hξ_L2) hξ_zero
    have heq : ∀ ω, ⟪e_n ω, d ω⟫_ℝ = η * ⟪ξ ω, d ω⟫_ℝ := fun ω ↦ by
      rw [he_eq ω, real_inner_smul_left]
    simp_rw [heq, integral_const_mul, h0, mul_zero]
  have hpt : ∀ ω, ‖d ω - e_n ω‖ ^ 2 = ‖d ω‖ ^ 2 - 2 * ⟪e_n ω, d ω⟫_ℝ + ‖e_n ω‖ ^ 2 :=
    fun ω ↦ by rw [norm_sub_sq_real, real_inner_comm]
  have hint_eq : ∫ ω, ‖d ω - e_n ω‖ ^ 2 ∂ℙ =
      (∫ ω, ‖d ω‖ ^ 2 ∂ℙ) - 2 * (∫ ω, ⟪e_n ω, d ω⟫_ℝ ∂ℙ) + ∫ ω, ‖e_n ω‖ ^ 2 ∂ℙ := by
    simp_rw [hpt]
    have hadd := integral_add (f := fun ω ↦ ‖d ω‖ ^ 2 - 2 * ⟪e_n ω, d ω⟫_ℝ)
      (g := fun ω ↦ ‖e_n ω‖ ^ 2) (hd_int.sub (hcross_int.const_mul 2)) he_int
    have hsub := integral_sub hd_int (hcross_int.const_mul 2)
    simpa only [Pi.add_apply, Pi.sub_apply, integral_const_mul] using
      hadd.trans (congrArg (· + ∫ ω, ‖e_n ω‖ ^ 2 ∂ℙ) hsub)
  have he_sq : ∫ ω, ‖e_n ω‖ ^ 2 ∂ℙ = η ^ 2 * ∫ ω, ‖ξ ω‖ ^ 2 ∂ℙ := by
    have h1 : ∀ ω, ‖e_n ω‖ ^ 2 = η ^ 2 * ‖ξ ω‖ ^ 2 := fun ω ↦ by
      rw [he_eq ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [h1, integral_const_mul]
  rw [hint_eq, hcross_0, mul_zero, sub_zero, he_sq]

private lemma fed_avg_z_step
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {E : ℕ} {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {η σ : ℝ} (hη_pos : 0 < η) (hη_L : η ≤ (L : ℝ)⁻¹)
    {u : ℕ → Ω → V → H} {ξ : ℕ → V → Ω → H} {x_r : Ω → H}
    (r e : ℕ) (_he : e < E)
    (hu_adapt : ∀ i, StronglyMeasurable[ℱ (r * E + e)] (fun ω ↦ u e ω i))
    (hu_L2 : ∀ i, MemLp (fun ω ↦ u e ω i) 2 ℙ)
    (hx_L2 : MemLp x_r 2 ℙ)
    (hξ_L2 : ∀ i, MemLp (ξ e i) 2 ℙ)
    (hξ_zero : ∀ i, ℙ[fun ω ↦ innerSL ℝ (ξ e i ω) | ℱ (r * E + e)] =ᵐ[ℙ] 0)
    (hvar : ∀ i, ∫ ω, ‖ξ e i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ e i ω, ξ e j ω⟫_ℝ ∂ℙ = 0)
    (hz_next : ∀ ω, avgVec (u (e + 1) ω) =
      avgVec (u e ω) - η • avgVec (fun i ↦ F i (u e ω i)) - η • avgVec (fun i ↦ ξ e i ω))
    {drift_e : ℝ} (hdrift_bd : (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, ∫ ω, ‖u e ω i - x_r ω‖ ^ 2 ∂ℙ ≤ drift_e) :
    (∫ ω, ‖avgVec (u (e + 1) ω) - xStar‖ ^ 2 ∂ℙ) ≤
      (1 - η * μ / 2) * (∫ ω, ‖avgVec (u e ω) - xStar‖ ^ 2 ∂ℙ) +
        (3 * η * (L : ℝ) ^ 2 / μ) * drift_e + η ^ 2 * σ ^ 2 / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let z_e := fun ω ↦ avgVec (u e ω)
  let d := fun ω ↦ z_e ω - η • avgVec (fun i ↦ F i (u e ω i)) - xStar
  let e_n := fun ω ↦ η • avgVec (fun i ↦ ξ e i ω)
  have hz_L2 : MemLp z_e 2 ℙ := fed_avgVec_memLp_two hu_L2
  have hF_L2 : ∀ i, MemLp (fun ω ↦ F i (u e ω i)) 2 ℙ := fun i ↦
    fed_lipschitz_memLp_two (hL i) (hu_L2 i) xStar
  have hF_avg_L2 : MemLp (fun ω ↦ avgVec (fun i ↦ F i (u e ω i))) 2 ℙ :=
    fed_avgVec_memLp_two hF_L2
  have hd_L2 : MemLp d 2 ℙ := (hz_L2.sub (hF_avg_L2.const_smul η)).sub (memLp_const xStar)
  have hd_meas : StronglyMeasurable[ℱ (r * E + e)] d := by
    have hz_m := fed_avgVec_stronglyMeasurable hu_adapt
    have hF_m := fed_avgVec_stronglyMeasurable fun i ↦
      (hL i).continuous.comp_stronglyMeasurable (hu_adapt i)
    exact (hz_m.sub (hF_m.const_smul η)).sub stronglyMeasurable_const
  have he_var := fed_avg_noise_variance hξ_L2 hvar huncorr
  have he_L2 : MemLp e_n 2 ℙ := by
    have he1 : e_n = η • (fun ω ↦ avgVec (fun i ↦ ξ e i ω)) := by ext ω; simp [e_n]
    rw [he1]; exact (fed_avgVec_memLp_two hξ_L2).const_smul η
  have hcross_int : Integrable (fun ω ↦ ⟪e_n ω, d ω⟫_ℝ) ℙ :=
    (he_L2.norm.integrable_mul hd_L2.norm).mono'
      (he_L2.aestronglyMeasurable.inner hd_L2.aestronglyMeasurable)
      (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hcross_0 : ∫ ω, ⟪e_n ω, d ω⟫_ℝ ∂ℙ = 0 := by
    have hint_i : ∀ i, Integrable (fun ω ↦ ⟪ξ e i ω, d ω⟫_ℝ) ℙ := fun i ↦
      ((hξ_L2 i).norm.integrable_mul hd_L2.norm).mono'
        ((hξ_L2 i).aestronglyMeasurable.inner hd_L2.aestronglyMeasurable)
        (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have h0_i : ∀ i, ∫ ω, ⟪ξ e i ω, d ω⟫_ℝ ∂ℙ = 0 := fun i ↦ by
      simpa only [innerSL_apply_apply] using
        integral_apply_eq_zero (ℱ.le (r * E + e)) hd_meas (hint_i i)
          (fed_dual_integrable (hξ_L2 i)) (hξ_zero i)
    have heq : ∀ ω, ⟪e_n ω, d ω⟫_ℝ = (η * (Fintype.card V : ℝ)⁻¹) * ∑ i : V, ⟪ξ e i ω, d ω⟫_ℝ :=
      fun ω ↦ by simp only [e_n, avgVec, real_inner_smul_left, sum_inner]; ring
    simp_rw [heq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i,
      Finset.sum_eq_zero (fun i _ ↦ h0_i i), mul_zero]
  have hpt_eq : ∀ ω, ‖avgVec (u (e + 1) ω) - xStar‖ ^ 2 =
      ‖d ω‖ ^ 2 - 2 * ⟪e_n ω, d ω⟫_ℝ + ‖e_n ω‖ ^ 2 := fun ω ↦ by
    have h1 : avgVec (u (e + 1) ω) - xStar = d ω - e_n ω := by
      rw [hz_next ω]; dsimp only [d, e_n, z_e]; abel
    rw [h1, norm_sub_sq_real, real_inner_comm]
  have hd_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) ℙ := hd_L2.norm.integrable_sq
  have he_int : Integrable (fun ω ↦ ‖e_n ω‖ ^ 2) ℙ := he_L2.norm.integrable_sq
  have hint_eq : ∫ ω, ‖avgVec (u (e + 1) ω) - xStar‖ ^ 2 ∂ℙ =
      (∫ ω, ‖d ω‖ ^ 2 ∂ℙ) - 2 * (∫ ω, ⟪e_n ω, d ω⟫_ℝ ∂ℙ) + ∫ ω, ‖e_n ω‖ ^ 2 ∂ℙ := by
    simp_rw [hpt_eq]
    have hadd := integral_add (f := fun ω ↦ ‖d ω‖ ^ 2 - 2 * ⟪e_n ω, d ω⟫_ℝ)
      (g := fun ω ↦ ‖e_n ω‖ ^ 2) (hd_int.sub (hcross_int.const_mul 2)) he_int
    have hsub := integral_sub hd_int (hcross_int.const_mul 2)
    simpa only [Pi.add_apply, Pi.sub_apply, integral_const_mul] using
      hadd.trans (congrArg (· + ∫ ω, ‖e_n ω‖ ^ 2 ∂ℙ) hsub)
  have hcons_le : ∀ ω, consensusEnergy (u e ω) ≤ ∑ i : V, ‖u e ω i - x_r ω‖ ^ 2 := fun ω ↦ by
    have hs := fed_sum_norm_sub_avgVec_sq_le (fun i ↦ u e ω i - x_r ω)
    have ha : avgVec (fun j ↦ u e ω j - x_r ω) = z_e ω - x_r ω := by
      simp only [avgVec, z_e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), smul_sub, smul_smul,
        inv_mul_cancel₀ hn_pos.ne', one_smul]
    calc
      consensusEnergy (u e ω) = ∑ i : V, ‖u e ω i - z_e ω‖ ^ 2 := rfl
      _ = ∑ i : V, ‖(u e ω i - x_r ω) - avgVec (fun j ↦ u e ω j - x_r ω)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [ha]; abel_nf
      _ ≤ ∑ i : V, ‖u e ω i - x_r ω‖ ^ 2 := hs
  have hz_int : Integrable (fun ω ↦ ‖z_e ω - xStar‖ ^ 2) ℙ :=
    ((hz_L2.sub (memLp_const xStar)).norm).integrable_sq
  have hcons_u_int : Integrable (fun ω ↦ consensusEnergy (u e ω)) ℙ :=
    integrable_finsetSum _ fun i _ ↦ ((hu_L2 i).sub hz_L2).norm.integrable_sq
  have hd_bd : ∫ ω, ‖d ω‖ ^ 2 ∂ℙ ≤
      (1 - η * μ / 2) * (∫ ω, ‖z_e ω - xStar‖ ^ 2 ∂ℙ) +
        (3 * η * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) *
          ∫ ω, consensusEnergy (u e ω) ∂ℙ := by
    have hrhs_int : Integrable (fun ω ↦ (1 - η * μ / 2) * ‖z_e ω - xStar‖ ^ 2 +
        (3 * η * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) * consensusEnergy (u e ω)) ℙ :=
      (hz_int.const_mul _).add (hcons_u_int.const_mul _)
    have hm := integral_mono hd_int hrhs_int fun ω ↦
      fed_det_avg_step hf hF hL hμ hμL hxStar hη_pos hη_L (u e ω)
    rw [integral_add (hz_int.const_mul _) (hcons_u_int.const_mul _),
      integral_const_mul, integral_const_mul] at hm
    exact hm
  have hcons_int_le : ∫ ω, consensusEnergy (u e ω) ∂ℙ ≤ (Fintype.card V : ℝ) * drift_e := by
    have hsum_int : Integrable (fun ω ↦ ∑ i : V, ‖u e ω i - x_r ω‖ ^ 2) ℙ :=
      integrable_finsetSum _ fun i _ ↦ ((hu_L2 i).sub hx_L2).norm.integrable_sq
    have hm := integral_mono hcons_u_int hsum_int hcons_le
    have hsum_eq : ∫ ω, ∑ i : V, ‖u e ω i - x_r ω‖ ^ 2 ∂ℙ =
        ∑ i : V, ∫ ω, ‖u e ω i - x_r ω‖ ^ 2 ∂ℙ :=
      integral_finsetSum _ fun i _ ↦ ((hu_L2 i).sub hx_L2).norm.integrable_sq
    rw [hsum_eq] at hm
    have h2 : ∑ i : V, ∫ ω, ‖u e ω i - x_r ω‖ ^ 2 ∂ℙ ≤ (Fintype.card V : ℝ) * drift_e :=
      (inv_mul_le_iff₀ hn_pos).mp hdrift_bd
    exact hm.trans h2
  have hterm_drift : (3 * η * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) *
      ∫ ω, consensusEnergy (u e ω) ∂ℙ ≤ (3 * η * (L : ℝ) ^ 2 / μ) * drift_e := by
    have h1 := mul_le_mul_of_nonneg_left hcons_int_le
      (by positivity : 0 ≤ 3 * η * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ)))
    have heq : (3 * η * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) *
        ((Fintype.card V : ℝ) * drift_e) = (3 * η * (L : ℝ) ^ 2 / μ) * drift_e := by
      field_simp [hn_pos.ne', hμ.ne']
    exact h1.trans_eq heq
  have he_bd : ∫ ω, ‖e_n ω‖ ^ 2 ∂ℙ ≤ η ^ 2 * σ ^ 2 / (Fintype.card V : ℝ) := by
    have heq : ∫ ω, ‖e_n ω‖ ^ 2 ∂ℙ = η ^ 2 * ∫ ω, ‖avgVec (fun i ↦ ξ e i ω)‖ ^ 2 ∂ℙ := by
      simp only [e_n, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left he_var.2 (sq_nonneg η)).trans_eq (by ring)
  rw [hint_eq, hcross_0, mul_zero, sub_zero]
  linarith

/-- Expected convergence of Federated Averaging (`FedAvg` / Local SGD, `[stich2019]`; algorithm
from `[mcmahan2017]`) for `μ`-strongly convex, `L`-smooth heterogeneous clients over a real Hilbert
space `H`.
The bound exhibits three distinct regimes: linear speedup `8 η σ² / (μ |V|)`, local SGD variance
drift `72 η² E L² σ² / μ²`, and the client-heterogeneity drift penalty `648 η² E² L² ζ_*² / μ²`
(`ζ_*² = |V|⁻¹ ∑_i ‖F_i(xStar)‖²`).
This theorem differs from `[stich2019]` Theorem 3.2 by treating non-i.i.d. heterogeneous client
objectives in an arbitrary real Hilbert space `H` with explicit constant-stepsize variance and
heterogeneity neighborhoods. -/
@[main_result, cite stich2019 "Theorem 3.2, Local SGD convergence" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Contraction (1 − η E μ / 8)^R to O(η σ²/(μ|V|) + η² E L² σ²/μ² + η² E² L² ζ_*²/μ²)")]
theorem fedavg_expected_convergence
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {E : ℕ} (hE : 0 < E)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {ζSq σ : ℝ} (hζ : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i xStar‖ ^ 2 ≤ ζSq)
    {x : ℕ → Ω → H} {u : ℕ → ℕ → Ω → V → H} {ξ : ℕ → ℕ → V → Ω → H}
    (hu_adapt : ∀ r e i, e ≤ E → StronglyMeasurable[ℱ (r * E + e)] (fun ω ↦ u r e ω i))
    (hu_L2 : ∀ r e i, e ≤ E → MemLp (fun ω ↦ u r e ω i) 2 ℙ)
    (hξ_L2 : ∀ r e i, MemLp (ξ r e i) 2 ℙ)
    (hξ_zero : ∀ r e i, ℙ[fun ω ↦ innerSL ℝ (ξ r e i ω) | ℱ (r * E + e)] =ᵐ[ℙ] 0)
    (hvar : ∀ r e i, ∫ ω, ‖ξ r e i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ r e i j, i ≠ j → ∫ ω, ⟪ξ r e i ω, ξ r e j ω⟫_ℝ ∂ℙ = 0)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_ub1 : η * (E : ℝ) * (L : ℝ) ≤ 1 / 6)
    (hη_ub2 : η * (E : ℝ) * (L : ℝ) ^ 2 ≤ μ / 26)
    (hfed : IsFedAvg E η F x u ξ) (R : ℕ) :
    let n : ℝ := Fintype.card V
    let q : ℝ := 1 - η * (E : ℝ) * μ / 8
    (∫ ω, ‖x R ω - xStar‖ ^ 2 ∂ℙ) ≤
      q ^ R * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂ℙ) +
        (8 * η * σ ^ 2 / (μ * n) +
          72 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ ^ 2 +
          648 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ ^ 2) := by
  intro n q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have hη_L : η ≤ (L : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hL_pos]
    have h1E : (1 : ℝ) ≤ E := by exact_mod_cast hE
    nlinarith [mul_nonneg hη_pos.le L.coe_nonneg]
  have hηEμ : (E : ℝ) * (η * μ / 2) ≤ 1 := by
    have hEL : 0 ≤ η * (E : ℝ) := mul_nonneg hη_pos.le hE_pos.le
    nlinarith
  have hζ_nn : 0 ≤ ζSq :=
    le_trans (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hζ
  have hσ2_nn : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hround : ∀ r : ℕ,
      (∫ ω, ‖x (r + 1) ω - xStar‖ ^ 2 ∂ℙ) ≤
        q * (∫ ω, ‖x r ω - xStar‖ ^ 2 ∂ℙ) +
          η * (E : ℝ) * (η * σ ^ 2 / n +
            9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ +
            81 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ) := by
    intro r
    let D_r := ∫ ω, ‖x r ω - xStar‖ ^ 2 ∂ℙ
    have hx_L2 : ∀ r' : ℕ, MemLp (x r') 2 ℙ := fun r' ↦ by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      have heq : x r' = fun ω ↦ u r' 0 ω i₀ := by ext ω; exact (hfed.1 r' ω i₀).symm
      rw [heq]; exact hu_L2 r' 0 i₀ (Nat.zero_le E)
    have hx_meas : StronglyMeasurable[ℱ (r * E)] (x r) := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      have heq : x r = fun ω ↦ u r 0 ω i₀ := by ext ω; exact (hfed.1 r ω i₀).symm
      rw [heq]; simpa only [add_zero] using hu_adapt r 0 i₀ (Nat.zero_le E)
    have hD_int : Integrable (fun ω ↦ ‖x r ω - xStar‖ ^ 2) ℙ :=
      ((hx_L2 r).sub (memLp_const xStar)).norm.integrable_sq
    let drift : ℕ → ℝ := fun e ↦
      n⁻¹ * ∑ i : V, ∫ ω, ‖u r e ω i - x r ω‖ ^ 2 ∂ℙ
    have hdrift_step : ∀ e, e < E →
        drift (e + 1) ≤ (1 + (E : ℝ)⁻¹) * drift e +
          (9 * (E : ℝ) * η ^ 2 * ((L : ℝ) ^ 2 * D_r + ζSq) + η ^ 2 * σ ^ 2) := by
      intro e he
      have hu_e_int : ∀ i, Integrable (fun ω ↦ ‖u r e ω i - x r ω‖ ^ 2) ℙ := fun i ↦
        ((hu_L2 r e i he.le).sub (hx_L2 r)).norm.integrable_sq
      have h_i_step : ∀ i : V,
          ∫ ω, ‖u r (e + 1) ω i - x r ω‖ ^ 2 ∂ℙ ≤
            (1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
                (∫ ω, ‖u r e ω i - x r ω‖ ^ 2 ∂ℙ) +
              (1 + 2 * (E : ℝ)) * η ^ 2 * (3 * (L : ℝ) ^ 2 * D_r + 3 * ‖F i xStar‖ ^ 2) +
              η ^ 2 * σ ^ 2 := fun i ↦ by
        let di := fun ω ↦ u r e ω i - x r ω - η • F i (u r e ω i)
        let ei := fun ω ↦ η • ξ r e i ω
        have hF_L2 := fed_lipschitz_memLp_two (hL i) (hu_L2 r e i he.le) xStar
        have hdi_L2 : MemLp di 2 ℙ := ((hu_L2 r e i he.le).sub (hx_L2 r)).sub (hF_L2.const_smul η)
        have hdi_meas : StronglyMeasurable[ℱ (r * E + e)] di :=
          ((hu_adapt r e i he.le).sub (hx_meas.mono (ℱ.mono (Nat.le_add_right _ e)))).sub
            (((hL i).continuous.comp_stronglyMeasurable (hu_adapt r e i he.le)).const_smul η)
        have hmse := fed_local_step_mse (ℱ.le (r * E + e)) hdi_L2
          ((hξ_L2 r e i).const_smul η) (hξ_L2 r e i) hdi_meas (hξ_zero r e i) (fun _ ↦ rfl)
        have hsub_eq : ∀ ω, u r (e + 1) ω i - x r ω = di ω - ei ω := fun ω ↦ by
          rw [hfed.2.1 r e ω i]; dsimp only [di, ei]; rw [smul_add]; abel
        simp_rw [hsub_eq]
        have hdi_pt : ∀ ω, ‖di ω‖ ^ 2 ≤
            (1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
                ‖u r e ω i - x r ω‖ ^ 2 +
              (1 + 2 * (E : ℝ)) * η ^ 2 *
                (3 * (L : ℝ) ^ 2 * ‖x r ω - xStar‖ ^ 2 + 3 * ‖F i xStar‖ ^ 2) := by
          intro ω
          have heqF : F i (u r e ω i) =
              (F i (u r e ω i) - F i (x r ω)) + (F i (x r ω) - F i xStar) + F i xStar := by abel
          have hL1 : ‖F i (u r e ω i) - F i (x r ω)‖ ≤ (L : ℝ) * ‖u r e ω i - x r ω‖ := by
            simpa only [dist_eq_norm] using (hL i).dist_le_mul (u r e ω i) (x r ω)
          have hL2 : ‖F i (x r ω) - F i xStar‖ ≤ (L : ℝ) * ‖x r ω - xStar‖ := by
            simpa only [dist_eq_norm] using (hL i).dist_le_mul (x r ω) xStar
          have hF_sq : ‖F i (u r e ω i)‖ ^ 2 ≤ 3 * (L : ℝ) ^ 2 * ‖u r e ω i - x r ω‖ ^ 2 +
              3 * (L : ℝ) ^ 2 * ‖x r ω - xStar‖ ^ 2 + 3 * ‖F i xStar‖ ^ 2 := by
            have hsq1 := mul_self_le_mul_self (norm_nonneg _) hL1
            have hsq2 := mul_self_le_mul_self (norm_nonneg _) hL2
            have htri := fed_tri3_sq (F i (u r e ω i) - F i (x r ω))
              (F i (x r ω) - F i xStar) (F i xStar)
            rw [← heqF] at htri
            linarith
          have hy := fed_young_step_bound (u r e ω i - x r ω) (F i (u r e ω i)) hE hη_pos hF_sq
          dsimp only [di]
          linarith
        have hadd2 := integral_add (hD_int.const_mul (3 * (L : ℝ) ^ 2))
          (integrable_const (3 * ‖F i xStar‖ ^ 2))
        have hg_int := ((hD_int.const_mul (3 * (L : ℝ) ^ 2)).add
          (integrable_const (3 * ‖F i xStar‖ ^ 2))).const_mul ((1 + 2 * (E : ℝ)) * η ^ 2)
        have hadd1 := integral_add ((hu_e_int i).const_mul
            (1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2)) hg_int
        have hdi_int_bd := integral_mono hdi_L2.norm.integrable_sq
          (((hu_e_int i).const_mul _).add hg_int) hdi_pt
        simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
          one_mul] at hadd1 hadd2
        have hdi_bd : ∫ ω, ‖di ω‖ ^ 2 ∂ℙ ≤
            (1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
                (∫ ω, ‖u r e ω i - x r ω‖ ^ 2 ∂ℙ) +
              (1 + 2 * (E : ℝ)) * η ^ 2 * (3 * (L : ℝ) ^ 2 * D_r + 3 * ‖F i xStar‖ ^ 2) := by
          rw [hadd2] at hadd1; exact hdi_int_bd.trans_eq hadd1
        have hei_bd := mul_le_mul_of_nonneg_left (hvar r e i) (sq_nonneg η)
        simp only [Pi.smul_apply] at hmse; linarith only [hmse, hdi_bd, hei_bd]
      have hsum_i : ∑ i : V, ∫ ω, ‖u r (e + 1) ω i - x r ω‖ ^ 2 ∂ℙ ≤
          (1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
              (∑ i : V, ∫ ω, ‖u r e ω i - x r ω‖ ^ 2 ∂ℙ) +
            (1 + 2 * (E : ℝ)) * η ^ 2 *
              (n * (3 * (L : ℝ) ^ 2 * D_r) + 3 * ∑ i : V, ‖F i xStar‖ ^ 2) +
            n * (η ^ 2 * σ ^ 2) := by
        refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_i_step i).trans_eq ?_
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        dsimp only [n]; ring
      have h1E : (1 : ℝ) ≤ E := by exact_mod_cast hE
      have h12E : 1 + 2 * (E : ℝ) ≤ 3 * (E : ℝ) := by linarith
      have hcoeff_u : 1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2 ≤
          1 + (E : ℝ)⁻¹ := by
        have hsq : η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
          have := mul_self_le_mul_self (by positivity) hη_ub1; nlinarith
        have h1 : 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2 ≤
            9 * (E : ℝ) * η ^ 2 * (L : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg (L : ℝ))]
        have h3 : 9 * (E : ℝ) * η ^ 2 * (L : ℝ) ^ 2 ≤ (2 * (E : ℝ))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
          have h18 : 9 * (E : ℝ) * η ^ 2 * (L : ℝ) ^ 2 * (2 * (E : ℝ)) =
              18 * (η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2) := by ring
          linarith
        have hhalf : (2 * (E : ℝ))⁻¹ + (2 * (E : ℝ))⁻¹ = (E : ℝ)⁻¹ := by
          field_simp [hE_pos.ne']; ring
        linarith
      have hF_bd : ∑ i : V, ‖F i xStar‖ ^ 2 ≤ n * ζSq := (inv_mul_le_iff₀ hn_pos).mp hζ
      have hdrift_nn : 0 ≤ drift e := mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      have hmul_sum := mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr hn_pos.le)
      have hterm1 := mul_le_mul_of_nonneg_right hcoeff_u hdrift_nn
      have hterm2 : n⁻¹ * ((1 + 2 * (E : ℝ)) * η ^ 2 * (3 * ∑ i : V, ‖F i xStar‖ ^ 2)) ≤
          9 * (E : ℝ) * η ^ 2 * ζSq := by
        have h1 : 3 * ∑ i : V, ‖F i xStar‖ ^ 2 ≤ 3 * (n * ζSq) :=
          mul_le_mul_of_nonneg_left hF_bd (by norm_num)
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_right h12E (sq_nonneg η)) h1
          (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn_pos.le)
        exact h3.trans_eq (by field_simp [hn_pos.ne']; ring)
      have hterm3 : (1 + 2 * (E : ℝ)) * η ^ 2 * (3 * (L : ℝ) ^ 2 * D_r) ≤
          9 * (E : ℝ) * η ^ 2 * ((L : ℝ) ^ 2 * D_r) := by
        have hD_nn : 0 ≤ D_r := integral_nonneg fun _ ↦ sq_nonneg _
        linarith [mul_le_mul_of_nonneg_right h12E
          (by positivity : 0 ≤ η ^ 2 * (3 * (L : ℝ) ^ 2 * D_r))]
      dsimp only [drift] at hmul_sum hterm1 ⊢
      have hsimp : n⁻¹ * ((1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
            (∑ i : V, ∫ ω, ‖u r e ω i - x r ω‖ ^ 2 ∂ℙ) + (1 + 2 * (E : ℝ)) * η ^ 2 *
            (n * (3 * (L : ℝ) ^ 2 * D_r) + 3 * ∑ i : V, ‖F i xStar‖ ^ 2) +
            n * (η ^ 2 * σ ^ 2)) =
          (1 + (2 * (E : ℝ))⁻¹ + 3 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
            (n⁻¹ * ∑ i : V, ∫ ω, ‖u r e ω i - x r ω‖ ^ 2 ∂ℙ) + (1 + 2 * (E : ℝ)) * η ^ 2 *
            (3 * (L : ℝ) ^ 2 * D_r) + n⁻¹ * ((1 + 2 * (E : ℝ)) * η ^ 2 *
            (3 * ∑ i : V, ‖F i xStar‖ ^ 2)) + η ^ 2 * σ ^ 2 := by
        field_simp [hn_pos.ne']; ring
      rw [hsimp] at hmul_sum; linarith only [hmul_sum, hterm1, hterm2, hterm3]
    have hdrift0 : drift 0 = 0 := by
      dsimp only [drift]
      have hz : ∀ i : V, ∫ ω, ‖u r 0 ω i - x r ω‖ ^ 2 ∂ℙ = 0 := fun i ↦ by simp [hfed.1 r _ i]
      simp [hz]
    have hD_nn : 0 ≤ D_r := integral_nonneg fun _ ↦ sq_nonneg _
    have hdrift_bd : ∀ e, e ≤ E → drift e ≤
        27 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + ζSq) + 3 * η ^ 2 * (E : ℝ) * σ ^ 2 :=
      fun e he ↦ (fed_growth_bound hE hdrift0 (by positivity) hdrift_step e he).trans_eq (by ring)
    have hz0 : ∀ ω, avgVec (u r 0 ω) = x r ω := fun ω ↦ by
      simp only [hfed.1 r ω, avgVec, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    have hzE : ∀ ω, avgVec (u r E ω) = x (r + 1) ω := fun ω ↦ (hfed.2.2 r ω).symm
    have hz_step : ∀ e, e < E →
        (∫ ω, ‖avgVec (u r (e + 1) ω) - xStar‖ ^ 2 ∂ℙ) ≤
          (1 - η * μ / 2) * (∫ ω, ‖avgVec (u r e ω) - xStar‖ ^ 2 ∂ℙ) +
            (81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
              81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ +
              9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ + η ^ 2 * σ ^ 2 / n) := by
      intro e he
      have hz_next : ∀ ω, avgVec (u r (e + 1) ω) =
          avgVec (u r e ω) - η • avgVec (fun i ↦ F i (u r e ω i)) -
            η • avgVec (fun i ↦ ξ r e i ω) := fun ω ↦ by
        simp only [avgVec, hfed.2.1 r e ω, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          smul_add, smul_sub]
        have h1 : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, η • F i (u r e ω i) =
            η • (Fintype.card V : ℝ)⁻¹ • ∑ i : V, F i (u r e ω i) := by
          rw [← Finset.smul_sum, smul_comm]
        have h2 : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, η • ξ r e i ω =
            η • (Fintype.card V : ℝ)⁻¹ • ∑ i : V, ξ r e i ω := by
          rw [← Finset.smul_sum, smul_comm]
        rw [h1, h2]; abel
      have hzs := fed_avg_z_step hf hF hL hμ hμL hxStar hη_pos hη_L (u := u r) (ξ := ξ r)
        (x_r := x r) r e he (fun i ↦ hu_adapt r e i he.le)
        (fun i ↦ hu_L2 r e i he.le) (hx_L2 r) (hξ_L2 r e)
        (hξ_zero r e) (hvar r e) (huncorr r e) hz_next (hdrift_bd e he.le)
      have heq : (3 * η * (L : ℝ) ^ 2 / μ) *
          (27 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + ζSq) + 3 * η ^ 2 * (E : ℝ) * σ ^ 2) =
          81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
            81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ +
            9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ := by ring
      linarith only [hzs, mul_le_mul_of_nonneg_left (hdrift_bd e he.le)
        (by positivity : 0 ≤ 3 * η * (L : ℝ) ^ 2 / μ), heq]
    have hq_step_nn : 0 ≤ 1 - η * μ / 2 := by
      have h1E : (1 : ℝ) ≤ E := by exact_mod_cast hE
      have h1 : η * (E : ℝ) * μ ≤ η * (E : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hμL (mul_nonneg hη_pos.le hE_pos.le)
      nlinarith only [h1E, h1, hη_ub1, hη_pos, hμ]
    have hunroll := fed_affine_unroll (a := fun e ↦ ∫ ω, ‖avgVec (u r e ω) - xStar‖ ^ 2 ∂ℙ)
      hq_step_nn (by linarith [mul_pos hη_pos hμ]) (by positivity) hz_step
    simp_rw [hz0, hzE] at hunroll
    have hpow_le : (1 - η * μ / 2) ^ E ≤ 1 - η * (E : ℝ) * μ / 4 := by
      have h1 := fed_one_minus_pow_le (by positivity) hηEμ E le_rfl; linarith
    have hsq_L2 : η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 ≤ (μ / 26) ^ 2 := by
      have h1 := mul_self_le_mul_self (by positivity) hη_ub2
      linarith only [h1, show (η * (E : ℝ) * (L : ℝ) ^ 2) ^ 2 = η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4
        from by ring]
    have hD_extra : (E : ℝ) * (81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r) ≤
        (η * (E : ℝ) * μ / 8) * D_r := by
      have hcoeff : 81 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4 / μ ≤ η * (E : ℝ) * μ / 8 := by
        rw [div_le_div_iff₀ hμ (by norm_num : (0 : ℝ) < 8)]
        have hm1 : 648 * (η * (E : ℝ)) * (η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4) ≤
            648 * (η * (E : ℝ)) * (μ / 26) ^ 2 := mul_le_mul_of_nonneg_left hsq_L2 (by positivity)
        have hmu : 648 * (η * (E : ℝ)) * (μ / 26) ^ 2 ≤ η * (E : ℝ) * μ * μ := by
          nlinarith only [show 0 ≤ η * (E : ℝ) * μ ^ 2 from by positivity,
            show (648 : ℝ) / 26 ^ 2 ≤ 1 from by norm_num]
        linarith only [hm1, hmu, show (81 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4) * 8 =
          648 * (η * (E : ℝ)) * (η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4) from by ring]
      exact (mul_le_mul_of_nonneg_right hcoeff hD_nn).trans_eq' (by ring)
    have hbase := mul_le_mul_of_nonneg_right hpow_le hD_nn
    have hD_expand : (E : ℝ) * (81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
          81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ +
          9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ + η ^ 2 * σ ^ 2 / n) =
        (E : ℝ) * (81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r) +
          η * (E : ℝ) * (η * σ ^ 2 / n + 9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ +
            81 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ) := by ring
    have hq_def : q * D_r = (1 - η * (E : ℝ) * μ / 4) * D_r + (η * (E : ℝ) * μ / 8) * D_r := by
      dsimp only [q]; ring
    let D_next := ∫ ω, ‖x (r + 1) ω - xStar‖ ^ 2 ∂ℙ
    have hunroll' : D_next ≤ (1 - η * μ / 2) ^ E * D_r +
        (E : ℝ) * (81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
          81 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ +
          9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ + η ^ 2 * σ ^ 2 / n) := hunroll
    change D_next ≤ q * D_r + η * (E : ℝ) * (η * σ ^ 2 / n +
      9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ +
      81 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ)
    linarith only [hunroll', hbase, hD_extra, hD_expand, hq_def]
  have hq_nn : 0 ≤ q := by
    have h1 := mul_le_mul_of_nonneg_left hμL (mul_nonneg hη_pos.le hE_pos.le)
    dsimp only [q]; linarith only [h1, hη_ub1]
  have hrec := le_pow_mul_add_one_sub_pow_mul_div (u := fun r ↦ ∫ ω, ‖x r ω - xStar‖ ^ 2 ∂ℙ)
    hq_nn (by dsimp only [q]; linarith [mul_pos (mul_pos hη_pos hE_pos) hμ]) hround R
  have hdiv : (η * (E : ℝ) * (η * σ ^ 2 / n + 9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ +
        81 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ)) / (1 - q) =
      8 * η * σ ^ 2 / (μ * n) + 72 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ ^ 2 +
        648 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * ζSq / μ ^ 2 := by
    rw [show 1 - q = η * (E : ℝ) * μ / 8 from by dsimp only [q]; ring]
    field_simp [hη_pos.ne', hE_pos.ne', hμ.ne', hn_pos.ne']; ring
  have hle_b := mul_le_of_le_one_left (show 0 ≤ _ / (1 - q) from by rw [hdiv]; positivity)
    (show 1 - q ^ R ≤ 1 from by linarith [pow_nonneg hq_nn R])
  rw [hdiv] at hle_b hrec; linarith only [hrec, hle_b]

private lemma fed_scaffold_C_next
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {E : ℕ} (hE : 0 < E) {F : V → H → H} {L : NNReal} (hL : ∀ i, LipschitzWith L (F i))
    {xStar : H} {η σ : ℝ} (hη_pos : 0 < η) (hη_ub1 : η * (E : ℝ) * (L : ℝ) ≤ 1 / 24)
    {x_r : Ω → H} {c_next : Ω → V → H} {u_r : ℕ → Ω → V → H} {ξ_r : ℕ → V → Ω → H}
    (r : ℕ) (hx_L2 : MemLp x_r 2 ℙ)
    (hc_next_L2 : ∀ i, MemLp (fun ω ↦ c_next ω i) 2 ℙ)
    (hu_L2 : ∀ e i, e ≤ E → MemLp (fun ω ↦ u_r e ω i) 2 ℙ)
    (hξ_adapt : ∀ e i, StronglyMeasurable[ℱ (r * E + e + 1)] (ξ_r e i))
    (hξ_L2 : ∀ e i, MemLp (ξ_r e i) 2 ℙ)
    (hξ_zero : ∀ e i, ℙ[fun ω ↦ innerSL ℝ (ξ_r e i ω) | ℱ (r * E + e)] =ᵐ[ℙ] 0)
    (hvar : ∀ e i, ∫ ω, ‖ξ_r e i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hc_upd : ∀ ω i, c_next ω i =
      (E : ℝ)⁻¹ • ∑ e ∈ Finset.range E, (F i (u_r e ω i) + ξ_r e i ω))
    {drift : ℕ → ℝ} {D_r C_r : ℝ}
    (hdrift_bd : ∀ e, e ≤ E → drift e ≤
      36 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) + 3 * η ^ 2 * (E : ℝ) * σ ^ 2)
    (hdrift_def : ∀ e, drift e =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ)
    (hD_def : D_r = ∫ ω, ‖x_r ω - xStar‖ ^ 2 ∂ℙ)
    (hC_nn : 0 ≤ C_r) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ω, ‖c_next ω i - F i xStar‖ ^ 2 ∂ℙ ≤
      5 * (L : ℝ) ^ 2 * D_r + (1 / 2 : ℝ) * C_r + 3 * σ ^ 2 / (E : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hD_int : Integrable (fun ω ↦ ‖x_r ω - xStar‖ ^ 2) ℙ :=
    ((hx_L2.sub (memLp_const xStar)).norm).integrable_sq
  have hD_nn : 0 ≤ D_r := by rw [hD_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hσ2_nn : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hξ_step_orth : ∀ e s i, e ≠ s → e < E → s < E →
      ∫ ω, ⟪ξ_r e i ω, ξ_r s i ω⟫_ℝ ∂ℙ = 0 := fun e s i hne _ _ ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmeas : StronglyMeasurable[ℱ (r * E + s)] (ξ_r e i) :=
        (hξ_adapt e i).mono (ℱ.mono (by omega))
      have hint : Integrable (fun ω ↦ ⟪ξ_r s i ω, ξ_r e i ω⟫_ℝ) ℙ :=
        ((hξ_L2 s i).norm.integrable_mul (hξ_L2 e i).norm).mono'
          ((hξ_L2 s i).aestronglyMeasurable.inner (hξ_L2 e i).aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      simpa only [real_inner_comm, innerSL_apply_apply] using
        integral_apply_eq_zero (ℱ.le (r * E + s)) hmeas hint
          (fed_dual_integrable (hξ_L2 s i)) (hξ_zero s i)
    · have hmeas : StronglyMeasurable[ℱ (r * E + e)] (ξ_r s i) :=
        (hξ_adapt s i).mono (ℱ.mono (by omega))
      have hint : Integrable (fun ω ↦ ⟪ξ_r e i ω, ξ_r s i ω⟫_ℝ) ℙ :=
        ((hξ_L2 e i).norm.integrable_mul (hξ_L2 s i).norm).mono'
          ((hξ_L2 e i).aestronglyMeasurable.inner (hξ_L2 s i).aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      simpa only [innerSL_apply_apply] using
        integral_apply_eq_zero (ℱ.le (r * E + e)) hmeas hint
          (fed_dual_integrable (hξ_L2 e i)) (hξ_zero e i)
  have h_ci : ∀ i : V, ∫ ω, ‖c_next ω i - F i xStar‖ ^ 2 ∂ℙ ≤
      2 * (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E,
        (2 * (L : ℝ) ^ 2 * (∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) + 2 * (L : ℝ) ^ 2 * D_r) +
        2 * σ ^ 2 / (E : ℝ) := fun i ↦ by
    let aᵢ := fun ω ↦ (E : ℝ)⁻¹ • ∑ e ∈ Finset.range E, (F i (u_r e ω i) - F i xStar)
    let bᵢ := fun ω ↦ (E : ℝ)⁻¹ • ∑ e ∈ Finset.range E, ξ_r e i ω
    have hF_diff_L2 : ∀ e ∈ Finset.range E, MemLp (fun ω ↦ F i (u_r e ω i) - F i xStar) 2 ℙ :=
      fun e he ↦ (fed_lipschitz_memLp_two (hL i) (hu_L2 e i (Finset.mem_range.mp he).le) xStar).sub
        (memLp_const (F i xStar))
    have ha_L2 : MemLp aᵢ 2 ℙ :=
      (memLp_finsetSum (Finset.range E) hF_diff_L2).const_smul (E : ℝ)⁻¹
    have hb_L2 : MemLp bᵢ 2 ℙ :=
      (memLp_finsetSum (Finset.range E) fun e _ ↦ hξ_L2 e i).const_smul (E : ℝ)⁻¹
    have hpt_split : ∀ ω, c_next ω i - F i xStar = aᵢ ω + bᵢ ω := fun ω ↦ by
      rw [hc_upd ω i]
      have hsum_F : ∑ _e ∈ Finset.range E, F i xStar = (E : ℝ) • F i xStar := by
        simp [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ E]
      dsimp only [aᵢ, bᵢ]
      rw [Finset.sum_add_distrib, smul_add, Finset.sum_sub_distrib, smul_sub, hsum_F, smul_smul,
        inv_mul_cancel₀ hE_pos.ne', one_smul]; abel
    have hpt_le : ∀ ω, ‖c_next ω i - F i xStar‖ ^ 2 ≤ 2 * ‖aᵢ ω‖ ^ 2 + 2 * ‖bᵢ ω‖ ^ 2 := fun ω ↦ by
      rw [hpt_split ω]; have htri := norm_add_le (aᵢ ω) (bᵢ ω)
      nlinarith [sq_nonneg (‖aᵢ ω‖ - ‖bᵢ ω‖), norm_nonneg (aᵢ ω + bᵢ ω),
        norm_nonneg (aᵢ ω), norm_nonneg (bᵢ ω)]
    have hc_next_int : Integrable (fun ω ↦ ‖c_next ω i - F i xStar‖ ^ 2) ℙ :=
      ((hc_next_L2 i).sub (memLp_const (F i xStar))).norm.integrable_sq
    have hint_le_raw := integral_mono hc_next_int
      ((ha_L2.norm.integrable_sq.const_mul 2).add (hb_L2.norm.integrable_sq.const_mul 2)) hpt_le
    have hadd_ab := integral_add (ha_L2.norm.integrable_sq.const_mul 2)
      (hb_L2.norm.integrable_sq.const_mul 2)
    simp only [integral_const_mul] at hadd_ab
    have hint_le : ∫ ω, ‖c_next ω i - F i xStar‖ ^ 2 ∂ℙ ≤
        2 * ∫ ω, ‖aᵢ ω‖ ^ 2 ∂ℙ + 2 * ∫ ω, ‖bᵢ ω‖ ^ 2 ∂ℙ :=
      hint_le_raw.trans_eq hadd_ab
    have ha_pt : ∀ ω, ‖aᵢ ω‖ ^ 2 ≤ (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E,
        (2 * (L : ℝ) ^ 2 * ‖u_r e ω i - x_r ω‖ ^ 2 +
          2 * (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2) := fun ω ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range E) (fun _ ↦ (1 : ℝ))
        (fun e ↦ ‖F i (u_r e ω i) - F i xStar‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at hcs
      have hnorm_a : ‖aᵢ ω‖ ^ 2 ≤ (E : ℝ)⁻¹ ^ 2 *
          (∑ e ∈ Finset.range E, ‖F i (u_r e ω i) - F i xStar‖) ^ 2 := by
        dsimp only [aᵢ]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hE_pos.le), mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (sq_nonneg _)
      have hnorm_a2 : ‖aᵢ ω‖ ^ 2 ≤ (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E,
          ‖F i (u_r e ω i) - F i xStar‖ ^ 2 := by
        calc
          ‖aᵢ ω‖ ^ 2 ≤ (E : ℝ)⁻¹ ^ 2 *
              ((E : ℝ) * ∑ e ∈ Finset.range E, ‖F i (u_r e ω i) - F i xStar‖ ^ 2) :=
              hnorm_a.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
          _ = (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E, ‖F i (u_r e ω i) - F i xStar‖ ^ 2 := by
              field_simp [hE_pos.ne']
      have hF_bd : ∀ e ∈ Finset.range E, ‖F i (u_r e ω i) - F i xStar‖ ^ 2 ≤
          2 * (L : ℝ) ^ 2 * ‖u_r e ω i - x_r ω‖ ^ 2 +
            2 * (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2 := fun e _ ↦ by
        have heq : F i (u_r e ω i) - F i xStar =
            (F i (u_r e ω i) - F i (x_r ω)) + (F i (x_r ω) - F i xStar) := by abel
        have htri := norm_add_le (F i (u_r e ω i) - F i (x_r ω)) (F i (x_r ω) - F i xStar)
        have h1 : ‖F i (u_r e ω i) - F i (x_r ω)‖ ≤ (L : ℝ) * ‖u_r e ω i - x_r ω‖ := by
          simpa only [dist_eq_norm] using (hL i).dist_le_mul (u_r e ω i) (x_r ω)
        have h2 : ‖F i (x_r ω) - F i xStar‖ ≤ (L : ℝ) * ‖x_r ω - xStar‖ := by
          simpa only [dist_eq_norm] using (hL i).dist_le_mul (x_r ω) xStar
        have hsq := mul_self_le_mul_self (norm_nonneg _) (heq ▸ htri)
        nlinarith [sq_nonneg (‖F i (u_r e ω i) - F i (x_r ω)‖ - ‖F i (x_r ω) - F i xStar‖),
          mul_self_le_mul_self (norm_nonneg _) h1, mul_self_le_mul_self (norm_nonneg _) h2]
      exact hnorm_a2.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum hF_bd) (inv_nonneg.mpr hE_pos.le))
    have ha_rhs_int : Integrable (fun ω ↦ (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E,
        (2 * (L : ℝ) ^ 2 * ‖u_r e ω i - x_r ω‖ ^ 2 +
          2 * (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2)) ℙ :=
      (integrable_finsetSum _ fun e he ↦
        (((hu_L2 e i (Finset.mem_range.mp he).le).sub hx_L2).norm.integrable_sq.const_mul
          _).add (hD_int.const_mul _)).const_mul _
    have ha_int_bd : ∫ ω, ‖aᵢ ω‖ ^ 2 ∂ℙ ≤ (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E,
        (2 * (L : ℝ) ^ 2 * (∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) + 2 * (L : ℝ) ^ 2 * D_r) := by
      have hm := integral_mono ha_L2.norm.integrable_sq ha_rhs_int ha_pt
      have hsum_eq : ∫ ω, ∑ e ∈ Finset.range E, (2 * (L : ℝ) ^ 2 * ‖u_r e ω i - x_r ω‖ ^ 2 +
            2 * (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2) ∂ℙ = ∑ e ∈ Finset.range E, ∫ ω,
            (2 * (L : ℝ) ^ 2 * ‖u_r e ω i - x_r ω‖ ^ 2 +
              2 * (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2) ∂ℙ :=
        integral_finsetSum _ fun e he ↦ (((hu_L2 e i (Finset.mem_range.mp he).le).sub
          hx_L2).norm.integrable_sq.const_mul _).add (hD_int.const_mul _)
      rw [integral_const_mul, hsum_eq] at hm
      refine hm.trans_eq (congrArg _ (Finset.sum_congr rfl fun e he ↦ ?_))
      have hadd := integral_add (((hu_L2 e i (Finset.mem_range.mp he).le).sub
        hx_L2).norm.integrable_sq.const_mul (2 * (L : ℝ) ^ 2)) (hD_int.const_mul (2 * (L : ℝ) ^ 2))
      simpa only [Pi.sub_apply, integral_const_mul, hD_def] using hadd
    have hb_bd : ∫ ω, ‖bᵢ ω‖ ^ 2 ∂ℙ ≤ σ ^ 2 / (E : ℝ) := by
      have hint_pair : ∀ e s : ℕ, Integrable (fun ω ↦ ⟪ξ_r e i ω, ξ_r s i ω⟫_ℝ) ℙ := fun e s ↦
        ((hξ_L2 e i).norm.integrable_mul (hξ_L2 s i).norm).mono'
          ((hξ_L2 e i).aestronglyMeasurable.inner (hξ_L2 s i).aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have hexp : ∀ ω, ‖bᵢ ω‖ ^ 2 = (E : ℝ)⁻¹ ^ 2 *
          ∑ e ∈ Finset.range E, ∑ s ∈ Finset.range E, ⟪ξ_r e i ω, ξ_r s i ω⟫_ℝ := fun ω ↦ by
        simp only [bᵢ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        congr 1; rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun e _ ↦ inner_sum _ _ _
      have hcalc : ∫ ω, ‖bᵢ ω‖ ^ 2 ∂ℙ = (E : ℝ)⁻¹ ^ 2 * ∑ e ∈ Finset.range E,
          ∑ s ∈ Finset.range E, ∫ ω, ⟪ξ_r e i ω, ξ_r s i ω⟫_ℝ ∂ℙ := by
        simp_rw [hexp]; rw [integral_const_mul, integral_finsetSum _ fun e _ ↦
          integrable_finsetSum _ fun s _ ↦ hint_pair e s]
        exact congrArg _ (Finset.sum_congr rfl fun e _ ↦
          integral_finsetSum _ fun s _ ↦ hint_pair e s)
      have hdiag : ∑ e ∈ Finset.range E, ∑ s ∈ Finset.range E, ∫ ω, ⟪ξ_r e i ω, ξ_r s i ω⟫_ℝ ∂ℙ =
          ∑ e ∈ Finset.range E, ∫ ω, ‖ξ_r e i ω‖ ^ 2 ∂ℙ :=
        Finset.sum_congr rfl fun e he ↦ (Finset.sum_eq_single e (fun s hs hne ↦
          hξ_step_orth e s i hne.symm (Finset.mem_range.mp he) (Finset.mem_range.mp hs))
          (fun hnot ↦ absurd he hnot)).trans (by simp_rw [real_inner_self_eq_norm_sq])
      rw [hcalc, hdiag]
      have hsum_le : ∑ e ∈ Finset.range E, ∫ ω, ‖ξ_r e i ω‖ ^ 2 ∂ℙ ≤ (E : ℝ) * σ ^ 2 :=
        (Finset.sum_le_sum fun e _ ↦ hvar e i).trans_eq (by simp [Finset.card_range, nsmul_eq_mul])
      exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hE_pos.ne'])
    have h2a := mul_le_mul_of_nonneg_left ha_int_bd (by norm_num : (0 : ℝ) ≤ 2)
    have h2b := mul_le_mul_of_nonneg_left hb_bd (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_assoc] at h2a
    have h2b' : 2 * (σ ^ 2 / (E : ℝ)) = 2 * σ ^ 2 / (E : ℝ) := by ring
    linarith
  have hsum_c : ∑ i : V, ∫ ω, ‖c_next ω i - F i xStar‖ ^ 2 ∂ℙ ≤
      2 * (E : ℝ)⁻¹ * ∑ i : V, ∑ e ∈ Finset.range E,
          (2 * (L : ℝ) ^ 2 * (∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) + 2 * (L : ℝ) ^ 2 * D_r) +
        (Fintype.card V : ℝ) * (2 * σ ^ 2 / (E : ℝ)) := by
    refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_ci i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_c (inv_nonneg.mpr hn_pos.le)
  have hswap : (Fintype.card V : ℝ)⁻¹ * (2 * (E : ℝ)⁻¹ * ∑ i : V, ∑ e ∈ Finset.range E,
        (2 * (L : ℝ) ^ 2 * (∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) + 2 * (L : ℝ) ^ 2 * D_r)) =
      4 * (L : ℝ) ^ 2 * (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E, drift e + 4 * (L : ℝ) ^ 2 * D_r := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Finset.card_range, nsmul_eq_mul, hdrift_def]
    field_simp [hn_pos.ne', hE_pos.ne']; ring
  have hdrift_sum_le : ∑ e ∈ Finset.range E, drift e ≤
      (E : ℝ) * (36 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) +
        3 * η ^ 2 * (E : ℝ) * σ ^ 2) := by
    calc
      ∑ e ∈ Finset.range E, drift e
        ≤ ∑ _e ∈ Finset.range E, (36 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) +
            3 * η ^ 2 * (E : ℝ) * σ ^ 2) :=
            Finset.sum_le_sum fun e he ↦ hdrift_bd e (Finset.mem_range.mp he).le
      _ = (E : ℝ) * (36 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) +
            3 * η ^ 2 * (E : ℝ) * σ ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hC_sum_coeff : 4 * (L : ℝ) ^ 2 * (E : ℝ)⁻¹ * ((E : ℝ) *
        (36 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) +
          3 * η ^ 2 * (E : ℝ) * σ ^ 2)) =
      144 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 * D_r +
        288 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * C_r +
        12 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 := by field_simp [hE_pos.ne']; ring
  have hsq_L : η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hη_ub1; nlinarith
  have hcD : 144 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 * D_r ≤ (L : ℝ) ^ 2 * D_r :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (L : ℝ)]) hD_nn
  have hcC : 288 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * C_r ≤ (1 / 2 : ℝ) * C_r :=
    mul_le_mul_of_nonneg_right (by linarith) hC_nn
  have hcσ : 12 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 ≤ σ ^ 2 / (E : ℝ) := by
    have h1 : 12 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hσ2_nn
    rw [le_div_iff₀ hE_pos]
    linarith [h2, show 12 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 * (E : ℝ) =
      12 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * σ ^ 2 from by ring]
  have hdrift_mul : 4 * (L : ℝ) ^ 2 * (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E, drift e ≤
      144 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 * D_r +
        288 * η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 * C_r +
        12 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hdrift_sum_le
      (by positivity : 0 ≤ 4 * (L : ℝ) ^ 2 * (E : ℝ)⁻¹)).trans_eq hC_sum_coeff
  have hrhs_simp :
      (Fintype.card V : ℝ)⁻¹ * (2 * (E : ℝ)⁻¹ * ∑ i : V, ∑ e ∈ Finset.range E,
          (2 * (L : ℝ) ^ 2 * (∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) + 2 * (L : ℝ) ^ 2 * D_r) +
        (Fintype.card V : ℝ) * (2 * σ ^ 2 / (E : ℝ))) =
      4 * (L : ℝ) ^ 2 * (E : ℝ)⁻¹ * ∑ e ∈ Finset.range E, drift e + 4 * (L : ℝ) ^ 2 * D_r +
        2 * σ ^ 2 / (E : ℝ) := by
    rw [mul_add, hswap]
    have hlast : (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * (2 * σ ^ 2 / (E : ℝ))) =
        2 * σ ^ 2 / (E : ℝ) := by field_simp [hn_pos.ne']
    linarith
  rw [hrhs_simp] at hmul
  have hdiv_sum : 2 * σ ^ 2 / (E : ℝ) + σ ^ 2 / (E : ℝ) = 3 * σ ^ 2 / (E : ℝ) := by ring
  linarith

private lemma fed_scaffold_drift_step
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {E : ℕ} (hE : 0 < E) {F : V → H → H} {L : NNReal} (hL : ∀ i, LipschitzWith L (F i))
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {η σ : ℝ} (hη_pos : 0 < η) (hη_ub1 : η * (E : ℝ) * (L : ℝ) ≤ 1 / 24)
    {x_r : Ω → H} {c_r : Ω → V → H} {u_r : ℕ → Ω → V → H} {ξ_r : ℕ → V → Ω → H}
    (r e : ℕ) (_he : e < E)
    (hx_L2 : MemLp x_r 2 ℙ) (hx_meas : StronglyMeasurable[ℱ (r * E)] x_r)
    (hc_L2 : ∀ i, MemLp (fun ω ↦ c_r ω i) 2 ℙ)
    (hc_adapt : ∀ i, StronglyMeasurable[ℱ (r * E)] (fun ω ↦ c_r ω i))
    (hu_adapt : ∀ i, StronglyMeasurable[ℱ (r * E + e)] (fun ω ↦ u_r e ω i))
    (hu_L2 : ∀ i, MemLp (fun ω ↦ u_r e ω i) 2 ℙ)
    (hξ_L2 : ∀ i, MemLp (ξ_r e i) 2 ℙ)
    (hξ_zero : ∀ i, ℙ[fun ω ↦ innerSL ℝ (ξ_r e i ω) | ℱ (r * E + e)] =ᵐ[ℙ] 0)
    (hvar : ∀ i, ∫ ω, ‖ξ_r e i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hu_upd : ∀ ω i, u_r (e + 1) ω i =
      u_r e ω i - η • (F i (u_r e ω i) + ξ_r e i ω - c_r ω i + avgVec (c_r ω)))
    (D_r C_r : ℝ)
    (hD_def : D_r = ∫ ω, ‖x_r ω - xStar‖ ^ 2 ∂ℙ)
    (hC_def : C_r = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ω, ‖c_r ω i - F i xStar‖ ^ 2 ∂ℙ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ω, ‖u_r (e + 1) ω i - x_r ω‖ ^ 2 ∂ℙ ≤
      (1 + (E : ℝ)⁻¹) *
          ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) +
        (12 * (E : ℝ) * η ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) + η ^ 2 * σ ^ 2) := by
  let n : ℝ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hD_int : Integrable (fun ω ↦ ‖x_r ω - xStar‖ ^ 2) ℙ :=
    ((hx_L2.sub (memLp_const xStar)).norm).integrable_sq
  have hC_int : ∀ i, Integrable (fun ω ↦ ‖c_r ω i - F i xStar‖ ^ 2) ℙ := fun i ↦
    ((hc_L2 i).sub (memLp_const (F i xStar))).norm.integrable_sq
  have hc_avg_L2 : MemLp (fun ω ↦ avgVec (c_r ω)) 2 ℙ := fed_avgVec_memLp_two hc_L2
  have hc_avg_meas : StronglyMeasurable[ℱ (r * E)] (fun ω ↦ avgVec (c_r ω)) :=
    fed_avgVec_stronglyMeasurable hc_adapt
  have hu_e_int : ∀ i, Integrable (fun ω ↦ ‖u_r e ω i - x_r ω‖ ^ 2) ℙ := fun i ↦
    ((hu_L2 i).sub hx_L2).norm.integrable_sq
  have hc_avg_bd_int : ∀ ω, ‖avgVec (c_r ω)‖ ^ 2 ≤
      n⁻¹ * ∑ j : V, ‖c_r ω j - F j xStar‖ ^ 2 := fun ω ↦ by
    have hshift : avgVec (c_r ω) = avgVec (fun j ↦ c_r ω j - F j xStar) := by
      simp only [avgVec, Finset.sum_sub_distrib, smul_sub]
      have h0 : (Fintype.card V : ℝ)⁻¹ • ∑ j : V, F j xStar = 0 := hxStar
      rw [h0, sub_zero]
    rw [hshift]; exact fed_avgVec_norm_sq_le _
  have h_i_step : ∀ i : V,
      ∫ ω, ‖u_r (e + 1) ω i - x_r ω‖ ^ 2 ∂ℙ ≤
        (1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
            (∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) +
          (1 + 2 * (E : ℝ)) * η ^ 2 *
            (4 * (L : ℝ) ^ 2 * D_r + 4 * (∫ ω, ‖c_r ω i - F i xStar‖ ^ 2 ∂ℙ) + 4 * C_r) +
          η ^ 2 * σ ^ 2 := fun i ↦ by
    let di := fun ω ↦ u_r e ω i - x_r ω - η • (F i (u_r e ω i) - c_r ω i + avgVec (c_r ω))
    let ei := fun ω ↦ η • ξ_r e i ω
    have hF_L2 := fed_lipschitz_memLp_two (hL i) (hu_L2 i) xStar
    have hdi_L2 : MemLp di 2 ℙ :=
      ((hu_L2 i).sub hx_L2).sub (((hF_L2.sub (hc_L2 i)).add hc_avg_L2).const_smul η)
    have hdi_meas : StronglyMeasurable[ℱ (r * E + e)] di :=
      ((hu_adapt i).sub (hx_meas.mono (ℱ.mono (Nat.le_add_right _ e)))).sub
        (((((hL i).continuous.comp_stronglyMeasurable (hu_adapt i)).sub
          ((hc_adapt i).mono (ℱ.mono (Nat.le_add_right _ e)))).add
            (hc_avg_meas.mono (ℱ.mono (Nat.le_add_right _ e)))).const_smul η)
    have hmse := fed_local_step_mse (ℱ.le (r * E + e)) hdi_L2
      ((hξ_L2 i).const_smul η) (hξ_L2 i) hdi_meas (hξ_zero i) (fun _ ↦ rfl)
    have hsub_eq : ∀ ω, u_r (e + 1) ω i - x_r ω = di ω - ei ω := fun ω ↦ by
      rw [hu_upd ω i]; dsimp only [di, ei]; simp only [smul_add, smul_sub]; abel
    simp_rw [hsub_eq]
    have hdi_pt : ∀ ω, ‖di ω‖ ^ 2 ≤
        (1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
            ‖u_r e ω i - x_r ω‖ ^ 2 +
          (1 + 2 * (E : ℝ)) * η ^ 2 *
            (4 * (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2 + 4 * ‖c_r ω i - F i xStar‖ ^ 2 +
              4 * (n⁻¹ * ∑ j : V, ‖c_r ω j - F j xStar‖ ^ 2)) := fun ω ↦ by
      have heqF : F i (u_r e ω i) - c_r ω i + avgVec (c_r ω) =
          (F i (u_r e ω i) - F i (x_r ω)) + (F i (x_r ω) - F i xStar) +
            (-(c_r ω i - F i xStar)) + avgVec (c_r ω) := by abel
      have hL1 : ‖F i (u_r e ω i) - F i (x_r ω)‖ ≤ (L : ℝ) * ‖u_r e ω i - x_r ω‖ := by
        simpa only [dist_eq_norm] using (hL i).dist_le_mul (u_r e ω i) (x_r ω)
      have hL2 : ‖F i (x_r ω) - F i xStar‖ ≤ (L : ℝ) * ‖x_r ω - xStar‖ := by
        simpa only [dist_eq_norm] using (hL i).dist_le_mul (x_r ω) xStar
      have hF_sq : ‖F i (u_r e ω i) - c_r ω i + avgVec (c_r ω)‖ ^ 2 ≤
          4 * (L : ℝ) ^ 2 * ‖u_r e ω i - x_r ω‖ ^ 2 +
            4 * (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2 +
            4 * ‖c_r ω i - F i xStar‖ ^ 2 +
            4 * (n⁻¹ * ∑ j : V, ‖c_r ω j - F j xStar‖ ^ 2) := by
        have hsq1 := mul_self_le_mul_self (norm_nonneg _) hL1
        have hsq2 := mul_self_le_mul_self (norm_nonneg _) hL2
        have h4 := hc_avg_bd_int ω
        have htri := fed_tri4_sq (F i (u_r e ω i) - F i (x_r ω)) (F i (x_r ω) - F i xStar)
          (-(c_r ω i - F i xStar)) (avgVec (c_r ω))
        rw [← heqF, norm_neg] at htri
        linarith only [htri, hsq1, hsq2, h4,
          show ((L : ℝ) * ‖u_r e ω i - x_r ω‖) ^ 2 = (L : ℝ) ^ 2 * ‖u_r e ω i - x_r ω‖ ^ 2
            from by ring,
          show ((L : ℝ) * ‖x_r ω - xStar‖) ^ 2 = (L : ℝ) ^ 2 * ‖x_r ω - xStar‖ ^ 2
            from by ring]
      have hy := fed_young_step_bound (u_r e ω i - x_r ω)
        (F i (u_r e ω i) - c_r ω i + avgVec (c_r ω)) hE hη_pos hF_sq
      dsimp only [di]
      linarith only [hy]
    have hsum_C_int : Integrable (fun ω ↦ n⁻¹ * ∑ j : V, ‖c_r ω j - F j xStar‖ ^ 2) ℙ :=
      (integrable_finsetSum _ fun j _ ↦ hC_int j).const_mul _
    have hsum_C_eq : n⁻¹ * ∫ ω, ∑ j : V, ‖c_r ω j - F j xStar‖ ^ 2 ∂ℙ = C_r := by
      rw [hC_def, integral_finsetSum _ fun j _ ↦ hC_int j]
    have hadd_C := (hD_int.const_mul (4 * (L : ℝ) ^ 2)).add ((hC_int i).const_mul 4)
    have hadd_sumC := hadd_C.add (hsum_C_int.const_mul 4)
    have hdi_int_bd := integral_mono hdi_L2.norm.integrable_sq
      (((hu_e_int i).const_mul _).add (hadd_sumC.const_mul _)) hdi_pt
    have hadd1 := integral_add
      ((hu_e_int i).const_mul (1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2))
      (hadd_sumC.const_mul ((1 + 2 * (E : ℝ)) * η ^ 2))
    have hadd2 := integral_add hadd_C (hsum_C_int.const_mul 4)
    have hadd3 := integral_add (hD_int.const_mul (4 * (L : ℝ) ^ 2)) ((hC_int i).const_mul 4)
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2 hadd3
    rw [hsum_C_eq] at hadd2; rw [← hD_def] at hadd3
    have hdi_bd : ∫ ω, ‖di ω‖ ^ 2 ∂ℙ ≤
        (1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
            (∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) +
          (1 + 2 * (E : ℝ)) * η ^ 2 *
            (4 * (L : ℝ) ^ 2 * D_r + 4 * (∫ ω, ‖c_r ω i - F i xStar‖ ^ 2 ∂ℙ) + 4 * C_r) := by
      rw [hadd3] at hadd2; rw [hadd2] at hadd1
      exact hdi_int_bd.trans_eq hadd1
    have hei_bd := mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg η)
    simp only [Pi.smul_apply] at hmse; linarith only [hmse, hdi_bd, hei_bd]
  have hsum_i : ∑ i : V, ∫ ω, ‖u_r (e + 1) ω i - x_r ω‖ ^ 2 ∂ℙ ≤
      (1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
          (∑ i : V, ∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) +
        (1 + 2 * (E : ℝ)) * η ^ 2 *
          (n * (4 * (L : ℝ) ^ 2 * D_r) + 4 * (∑ i : V, ∫ ω, ‖c_r ω i - F i xStar‖ ^ 2 ∂ℙ) +
            n * (4 * C_r)) + n * (η ^ 2 * σ ^ 2) := by
    refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_i_step i).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; dsimp only [n]; ring
  have h1E : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have h12E : 1 + 2 * (E : ℝ) ≤ 3 * (E : ℝ) := by linarith
  have hcoeff_u : 1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2 ≤
      1 + (E : ℝ)⁻¹ := by
    have hsq : η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hη_ub1; nlinarith
    have h1 : 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2 ≤ 12 * (E : ℝ) * η ^ 2 * (L : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg (L : ℝ))]
    have h3 : 12 * (E : ℝ) * η ^ 2 * (L : ℝ) ^ 2 ≤ (2 * (E : ℝ))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith [show 12 * (E : ℝ) * η ^ 2 * (L : ℝ) ^ 2 * (2 * (E : ℝ)) =
        24 * (η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2) from by ring]
    have hhalf : (2 * (E : ℝ))⁻¹ + (2 * (E : ℝ))⁻¹ = (E : ℝ)⁻¹ := by field_simp [hE_pos.ne']; ring
    linarith
  have hsum_C_def : ∑ i : V, ∫ ω, ‖c_r ω i - F i xStar‖ ^ 2 ∂ℙ = n * C_r := by
    rw [hC_def]; dsimp only [n]; field_simp [hn_pos.ne']
  rw [hsum_C_def] at hsum_i
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr hn_pos.le)
  have hdrift_nn : 0 ≤ n⁻¹ * ∑ i : V, ∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hterm1 := mul_le_mul_of_nonneg_right hcoeff_u hdrift_nn
  have hD_nn : 0 ≤ D_r := by rw [hD_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C_r := by
    rw [hC_def]; exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hterm2 : (1 + 2 * (E : ℝ)) * η ^ 2 * (4 * (L : ℝ) ^ 2 * D_r + 8 * C_r) ≤
      12 * (E : ℝ) * η ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) := by
    linarith [mul_le_mul_of_nonneg_right h12E
      (by positivity : 0 ≤ η ^ 2 * (4 * ((L : ℝ) ^ 2 * D_r + 2 * C_r)))]
  have hsimp : n⁻¹ * ((1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
        (∑ i : V, ∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) + (1 + 2 * (E : ℝ)) * η ^ 2 *
        (n * (4 * (L : ℝ) ^ 2 * D_r) + 4 * (n * C_r) + n * (4 * C_r)) + n * (η ^ 2 * σ ^ 2)) =
      (1 + (2 * (E : ℝ))⁻¹ + 4 * (1 + 2 * (E : ℝ)) * η ^ 2 * (L : ℝ) ^ 2) *
        (n⁻¹ * ∑ i : V, ∫ ω, ‖u_r e ω i - x_r ω‖ ^ 2 ∂ℙ) +
        (1 + 2 * (E : ℝ)) * η ^ 2 * (4 * (L : ℝ) ^ 2 * D_r + 8 * C_r) + η ^ 2 * σ ^ 2 := by
    field_simp [hn_pos.ne']; ring
  rw [hsimp] at hmul_sum
  dsimp only [n] at hmul_sum hterm1
  linarith only [hmul_sum, hterm1, hterm2]

/-- Heterogeneity-eliminating expected convergence of `SCAFFOLD` (`[karimireddy2020]`) for
`μ`-strongly convex, `L`-smooth heterogeneous clients over a real Hilbert space `H`.
By maintaining per-client control variates `c_{r,i}` updated with round-averaged local gradients,
`SCAFFOLD` completely eliminates the `ζ_*² = |V|⁻¹ ∑_i ‖F_i(xStar)‖²` client-drift penalty of
`FedAvg`, converging linearly when `σ = 0` and reaching a heterogeneity-free neighborhood
`O(η σ² / (μ |V|) + η² E L² σ² / μ²)`.
This theorem differs from `[karimireddy2020]` Theorem VII by treating full-participation Option II
updates over an arbitrary real Hilbert space `H` with explicit constant-stepsize contraction. -/
@[main_result, cite karimireddy2020 "Theorem VII, SCAFFOLD convergence without heterogeneity drift"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Contraction (1 − η E μ / 8)^R to heterogeneity-free O(η σ²/(μ|V|) + η² E L² σ²/μ²)")]
theorem scaffold_expected_convergence
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {E : ℕ} (hE : 0 < E)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {σ : ℝ}
    {x : ℕ → Ω → H} {c : ℕ → Ω → V → H}
    {u : ℕ → ℕ → Ω → V → H} {ξ : ℕ → ℕ → V → Ω → H}
    (hu_adapt : ∀ r e i, e ≤ E → StronglyMeasurable[ℱ (r * E + e)] (fun ω ↦ u r e ω i))
    (hc_adapt : ∀ r i, StronglyMeasurable[ℱ (r * E)] (fun ω ↦ c r ω i))
    (hξ_adapt : ∀ r e i, StronglyMeasurable[ℱ (r * E + e + 1)] (ξ r e i))
    (hu_L2 : ∀ r e i, e ≤ E → MemLp (fun ω ↦ u r e ω i) 2 ℙ)
    (hc_L2 : ∀ r i, MemLp (fun ω ↦ c r ω i) 2 ℙ)
    (hξ_L2 : ∀ r e i, MemLp (ξ r e i) 2 ℙ)
    (hξ_zero : ∀ r e i, ℙ[fun ω ↦ innerSL ℝ (ξ r e i ω) | ℱ (r * E + e)] =ᵐ[ℙ] 0)
    (hvar : ∀ r e i, ∫ ω, ‖ξ r e i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ r e i j, i ≠ j → ∫ ω, ⟪ξ r e i ω, ξ r e j ω⟫_ℝ ∂ℙ = 0)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_ub1 : η * (E : ℝ) * (L : ℝ) ≤ 1 / 24)
    (hη_ub2 : η * (E : ℝ) * (L : ℝ) ^ 2 ≤ μ / 160)
    (hscaf : IsScaffold E η F x c u ξ) (R : ℕ) :
    let n : ℝ := Fintype.card V
    let wC : ℝ := 576 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 2 / μ
    let q : ℝ := 1 - η * (E : ℝ) * μ / 8
    let Φ (r : ℕ) : ℝ :=
      (∫ ω, ‖x r ω - xStar‖ ^ 2 ∂ℙ) +
        wC * (n⁻¹ * ∑ i : V, ∫ ω, ‖c r ω i - F i xStar‖ ^ 2 ∂ℙ)
    Φ R ≤ q ^ R * Φ 0 +
      (8 * η * σ ^ 2 / (μ * n) + 13896 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ ^ 2) := by
  intro n wC q Φ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have hwC_nn : 0 ≤ wC := by dsimp only [wC]; positivity
  have hη_L : η ≤ (L : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hL_pos]
    have h1E : (1 : ℝ) ≤ E := by exact_mod_cast hE
    nlinarith [mul_nonneg hη_pos.le L.coe_nonneg]
  have hηEμ : (E : ℝ) * (η * μ / 2) ≤ 1 := by
    have hEL : 0 ≤ η * (E : ℝ) := mul_nonneg hη_pos.le hE_pos.le
    nlinarith
  have hstep : ∀ r : ℕ, Φ (r + 1) ≤ q * Φ r +
      η * (E : ℝ) * (η * σ ^ 2 / n + 1737 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ) := by
    intro r
    let D_r := ∫ ω, ‖x r ω - xStar‖ ^ 2 ∂ℙ
    let C_r := n⁻¹ * ∑ i : V, ∫ ω, ‖c r ω i - F i xStar‖ ^ 2 ∂ℙ
    have hx_L2 : ∀ r' : ℕ, MemLp (x r') 2 ℙ := fun r' ↦ by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      have heq : x r' = fun ω ↦ u r' 0 ω i₀ := by ext ω; exact (hscaf.1 r' ω i₀).symm
      rw [heq]; exact hu_L2 r' 0 i₀ (Nat.zero_le E)
    have hx_meas : StronglyMeasurable[ℱ (r * E)] (x r) := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      have heq : x r = fun ω ↦ u r 0 ω i₀ := by ext ω; exact (hscaf.1 r ω i₀).symm
      rw [heq]; simpa only [add_zero] using hu_adapt r 0 i₀ (Nat.zero_le E)
    have hD_int : Integrable (fun ω ↦ ‖x r ω - xStar‖ ^ 2) ℙ :=
      ((hx_L2 r).sub (memLp_const xStar)).norm.integrable_sq
    have hC_int : ∀ i, Integrable (fun ω ↦ ‖c r ω i - F i xStar‖ ^ 2) ℙ := fun i ↦
      ((hc_L2 r i).sub (memLp_const (F i xStar))).norm.integrable_sq
    have hc_avg_L2 : MemLp (fun ω ↦ avgVec (c r ω)) 2 ℙ := fed_avgVec_memLp_two (hc_L2 r)
    have hc_avg_meas : StronglyMeasurable[ℱ (r * E)] (fun ω ↦ avgVec (c r ω)) :=
      fed_avgVec_stronglyMeasurable (hc_adapt r)
    let drift : ℕ → ℝ := fun e ↦ n⁻¹ * ∑ i : V, ∫ ω, ‖u r e ω i - x r ω‖ ^ 2 ∂ℙ
    have hdrift_step : ∀ e, e < E →
        drift (e + 1) ≤ (1 + (E : ℝ)⁻¹) * drift e +
          (12 * (E : ℝ) * η ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) + η ^ 2 * σ ^ 2) :=
      fun e he ↦ fed_scaffold_drift_step hE hL hxStar hη_pos hη_ub1 r e he (hx_L2 r) hx_meas
        (hc_L2 r) (hc_adapt r) (fun i ↦ hu_adapt r e i he.le) (fun i ↦ hu_L2 r e i he.le)
        (hξ_L2 r e) (hξ_zero r e) (hvar r e) (hscaf.2.1 r e) D_r C_r rfl rfl
    have hdrift0 : drift 0 = 0 := by
      dsimp only [drift]
      have hz : ∀ i : V, ∫ ω, ‖u r 0 ω i - x r ω‖ ^ 2 ∂ℙ = 0 := fun i ↦ by
        simp [hscaf.1 r _ i]
      simp [hz]
    have hD_nn : 0 ≤ D_r := integral_nonneg fun _ ↦ sq_nonneg _
    have hC_nn : 0 ≤ C_r := mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hdrift_bd : ∀ e, e ≤ E → drift e ≤
        36 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) + 3 * η ^ 2 * (E : ℝ) * σ ^ 2 :=
      fun e he ↦ (fed_growth_bound hE hdrift0 (by positivity) hdrift_step e he).trans_eq (by ring)
    have hz0 : ∀ ω, avgVec (u r 0 ω) = x r ω := fun ω ↦ by
      simp only [hscaf.1 r ω, avgVec, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    have hzE : ∀ ω, avgVec (u r E ω) = x (r + 1) ω := fun ω ↦ (hscaf.2.2.1 r ω).symm
    have hz_step : ∀ e, e < E →
        (∫ ω, ‖avgVec (u r (e + 1) ω) - xStar‖ ^ 2 ∂ℙ) ≤
          (1 - η * μ / 2) * (∫ ω, ‖avgVec (u r e ω) - xStar‖ ^ 2 ∂ℙ) +
            (108 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
              216 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 / μ * C_r +
              9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ + η ^ 2 * σ ^ 2 / n) := by
      intro e he
      have hz_next : ∀ ω, avgVec (u r (e + 1) ω) =
          avgVec (u r e ω) - η • avgVec (fun i ↦ F i (u r e ω i)) -
            η • avgVec (fun i ↦ ξ r e i ω) := fun ω ↦ by
        have hsum_c : ∑ i : V, (c r ω i - avgVec (c r ω)) = 0 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, avgVec,
            ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), smul_smul]
          rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul, sub_self]
        dsimp only [avgVec]
        simp_rw [hscaf.2.1 r e ω]
        have hstep_sum : ∑ i : V, (u r e ω i -
              η • (F i (u r e ω i) + ξ r e i ω - c r ω i + avgVec (c r ω))) =
            ∑ i : V, ((u r e ω i - (η • F i (u r e ω i) + η • ξ r e i ω)) +
              η • (c r ω i - avgVec (c r ω))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [smul_add, smul_sub]; abel
        rw [hstep_sum, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_c, smul_zero, add_zero]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub]
        have h1 : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, η • F i (u r e ω i) =
            η • (Fintype.card V : ℝ)⁻¹ • ∑ i : V, F i (u r e ω i) := by
          rw [← Finset.smul_sum, smul_comm]
        have h2 : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, η • ξ r e i ω =
            η • (Fintype.card V : ℝ)⁻¹ • ∑ i : V, ξ r e i ω := by
          rw [← Finset.smul_sum, smul_comm]
        rw [smul_add, h1, h2]; abel
      have hzs := fed_avg_z_step hf hF hL hμ hμL hxStar hη_pos hη_L (u := u r) (ξ := ξ r)
        (x_r := x r) r e he (fun i ↦ hu_adapt r e i he.le)
        (fun i ↦ hu_L2 r e i he.le) (hx_L2 r) (hξ_L2 r e)
        (hξ_zero r e) (hvar r e) (huncorr r e) hz_next (hdrift_bd e he.le)
      have heq : (3 * η * (L : ℝ) ^ 2 / μ) *
          (36 * η ^ 2 * (E : ℝ) ^ 2 * ((L : ℝ) ^ 2 * D_r + 2 * C_r) +
            3 * η ^ 2 * (E : ℝ) * σ ^ 2) =
          108 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
            216 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 / μ * C_r +
            9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ := by ring
      linarith only [hzs, mul_le_mul_of_nonneg_left (hdrift_bd e he.le)
        (by positivity : 0 ≤ 3 * η * (L : ℝ) ^ 2 / μ), heq]
    have hq_step_nn : 0 ≤ 1 - η * μ / 2 := by
      have hEημ : η * (E : ℝ) * μ ≤ (1 / 24 : ℝ) := by
        have h1 : η * (E : ℝ) * μ ≤ η * (E : ℝ) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hμL (mul_nonneg hη_pos.le hE_pos.le)
        linarith only [h1, hη_ub1]
      have h1E : (1 : ℝ) ≤ E := by exact_mod_cast hE
      have h1 : η ≤ η * (E : ℝ) := le_mul_of_one_le_right hη_pos.le h1E
      have h2 : η * μ ≤ η * (E : ℝ) * μ := mul_le_mul_of_nonneg_right h1 hμ.le
      linarith only [h2, hEημ]
    have hq_step_le1 : 1 - η * μ / 2 ≤ 1 := by linarith [mul_pos hη_pos hμ]
    have hc_step_nn : 0 ≤ 108 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
        216 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 / μ * C_r +
        9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ + η ^ 2 * σ ^ 2 / n := by positivity
    have hD_unroll := fed_affine_unroll (a := fun e ↦ ∫ ω, ‖avgVec (u r e ω) - xStar‖ ^ 2 ∂ℙ)
      hq_step_nn hq_step_le1 hc_step_nn hz_step
    simp_rw [hz0, hzE] at hD_unroll
    have hpow_le : (1 - η * μ / 2) ^ E ≤ 1 - η * (E : ℝ) * μ / 4 := by
      have h1 := fed_one_minus_pow_le (by positivity) hηEμ E le_rfl; linarith
    let D_next := ∫ ω, ‖x (r + 1) ω - xStar‖ ^ 2 ∂ℙ
    let C_next := n⁻¹ * ∑ i : V, ∫ ω, ‖c (r + 1) ω i - F i xStar‖ ^ 2 ∂ℙ
    have hD_next : D_next ≤
        (1 - η * (E : ℝ) * μ / 4) * D_r +
          108 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4 / μ * D_r +
          216 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 2 / μ * C_r +
          η * (E : ℝ) * (η * σ ^ 2 / n + 9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ) := by
      have h1 := mul_le_mul_of_nonneg_right hpow_le hD_nn
      have hD_expand : (E : ℝ) * (108 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
            216 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 / μ * C_r +
            9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ + η ^ 2 * σ ^ 2 / n) =
          108 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4 / μ * D_r +
            216 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 2 / μ * C_r +
            η * (E : ℝ) * (η * σ ^ 2 / n + 9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ) := by
        ring
      have hD_unroll' : D_next ≤ (1 - η * μ / 2) ^ E * D_r +
          (E : ℝ) * (108 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 / μ * D_r +
            216 * η ^ 3 * (E : ℝ) ^ 2 * (L : ℝ) ^ 2 / μ * C_r +
            9 * η ^ 3 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ + η ^ 2 * σ ^ 2 / n) := hD_unroll
      linarith only [hD_unroll', h1, hD_expand]
    have hC_next : C_next ≤
        5 * (L : ℝ) ^ 2 * D_r + (1 / 2 : ℝ) * C_r + 3 * σ ^ 2 / (E : ℝ) :=
      fed_scaffold_C_next hE hL hη_pos hη_ub1 r (hx_L2 r) (hc_L2 (r + 1)) (hu_L2 r)
        (hξ_adapt r) (hξ_L2 r) (hξ_zero r) (hvar r) (hscaf.2.2.2 r) hdrift_bd
        (fun _ ↦ rfl) rfl hC_nn
    have hcoeff_D : (1 - η * (E : ℝ) * μ / 4) +
        (108 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4 / μ + wC * (5 * (L : ℝ) ^ 2)) ≤ q := by
      have hprod : 108 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4 / μ + wC * (5 * (L : ℝ) ^ 2) =
          2988 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4 / μ := by dsimp only [wC]; ring
      have hsq : η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 ≤ (μ / 160) ^ 2 := by
        linarith only [mul_self_le_mul_self (by positivity) hη_ub2,
          show (η * (E : ℝ) * (L : ℝ) ^ 2) ^ 2 = η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4 from by ring]
      have h4 : 2988 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4 / μ ≤ η * (E : ℝ) * μ / 8 := by
        rw [div_le_div_iff₀ hμ (by norm_num : (0 : ℝ) < 8)]
        have hm1 : 23904 * (η * (E : ℝ)) * (η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4) ≤
            23904 * (η * (E : ℝ)) * (μ / 160) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        have hmu : 23904 * (η * (E : ℝ)) * (μ / 160) ^ 2 ≤ η * (E : ℝ) * μ * μ := by
          nlinarith only [show 0 ≤ η * (E : ℝ) * μ ^ 2 from by positivity,
            show (23904 : ℝ) / 160 ^ 2 ≤ 1 from by norm_num]
        linarith only [hm1, hmu, show (2988 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 4) * 8 =
          23904 * (η * (E : ℝ)) * (η ^ 2 * (E : ℝ) ^ 2 * (L : ℝ) ^ 4) from by ring]
      dsimp only [q]; linarith only [hprod, h4]
    have hcoeff_C : 216 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 2 / μ + wC * (1 / 2 : ℝ) ≤ q * wC := by
      have heq : 216 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 2 / μ + wC * (1 / 2 : ℝ) =
          (7 / 8 : ℝ) * wC := by dsimp only [wC]; ring
      have hq_lb : (7 / 8 : ℝ) ≤ q := by
        have hEL : 0 ≤ η * (E : ℝ) := mul_nonneg hη_pos.le hE_pos.le
        dsimp only [q]; nlinarith
      rw [heq]; exact mul_le_mul_of_nonneg_right hq_lb hwC_nn
    have hnoise_eq : η * (E : ℝ) * (η * σ ^ 2 / n + 9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ) +
        wC * (3 * σ ^ 2 / (E : ℝ)) =
        η * (E : ℝ) * (η * σ ^ 2 / n + 1737 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ) := by
      have hE_cancel : (E : ℝ) ^ 3 * (E : ℝ)⁻¹ = (E : ℝ) ^ 2 := by
        rw [show (E : ℝ) ^ 3 = (E : ℝ) ^ 2 * (E : ℝ) from by ring, mul_assoc,
          mul_inv_cancel₀ hE_pos.ne', mul_one]
      dsimp only [wC]
      simp only [div_eq_mul_inv]
      calc
        η * (E : ℝ) * (η * σ ^ 2 * n⁻¹ + 9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 * μ⁻¹) +
            576 * η ^ 3 * (E : ℝ) ^ 3 * (L : ℝ) ^ 2 * μ⁻¹ * (3 * σ ^ 2 * (E : ℝ)⁻¹)
          = η * (E : ℝ) * (η * σ ^ 2 * n⁻¹ + 9 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 * μ⁻¹) +
              1728 * η ^ 3 * (L : ℝ) ^ 2 * σ ^ 2 * μ⁻¹ * ((E : ℝ) ^ 3 * (E : ℝ)⁻¹) := by ring
        _ = η * (E : ℝ) *
              (η * σ ^ 2 * n⁻¹ + 1737 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 * μ⁻¹) := by
            rw [hE_cancel]; ring
    have hcomb := add_le_add hD_next (mul_le_mul_of_nonneg_left hC_next hwC_nn)
    have hcD_m := mul_le_mul_of_nonneg_right hcoeff_D hD_nn
    have hcC_m := mul_le_mul_of_nonneg_right hcoeff_C hC_nn
    linarith only [hcomb, hcD_m, hcC_m, hnoise_eq,
      show Φ r = D_r + wC * C_r from rfl, show Φ (r + 1) = D_next + wC * C_next from rfl,
      show q * (D_r + wC * C_r) = q * D_r + (q * wC) * C_r from by ring]
  have hq_nn : 0 ≤ q := by
    have h1 := mul_le_mul_of_nonneg_left hμL (mul_nonneg hη_pos.le hE_pos.le)
    dsimp only [q]; linarith only [h1, hη_ub1]
  have hrec := le_pow_mul_add_one_sub_pow_mul_div (u := Φ) hq_nn
    (by dsimp only [q]; linarith [mul_pos (mul_pos hη_pos hE_pos) hμ]) hstep R
  have hdiv : (η * (E : ℝ) * (η * σ ^ 2 / n + 1737 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ)) /
        (1 - q) = 8 * η * σ ^ 2 / (μ * n) +
        13896 * η ^ 2 * (E : ℝ) * (L : ℝ) ^ 2 * σ ^ 2 / μ ^ 2 := by
    rw [show 1 - q = η * (E : ℝ) * μ / 8 from by dsimp only [q]; ring]
    field_simp [hη_pos.ne', hE_pos.ne', hμ.ne', hn_pos.ne']; ring
  have hle_b := mul_le_of_le_one_left (show 0 ≤ _ / (1 - q) from by rw [hdiv]; positivity)
    (show 1 - q ^ R ≤ 1 from by linarith [pow_nonneg hq_nn R])
  rw [hdiv] at hle_b hrec; linarith only [hrec, hle_b]

end Federated

end

end OptimizationDynamics.Convergence.Distributed
