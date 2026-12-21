/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.EmpiricalWasserstein
import Mathlib.Probability.Moments.Variance
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Transport.PropagationOfChaos

/-!
# General Polish/Hilbert Empirical Law and Cost Convergence (`20.18`)

This module proves `general_polish_empirical_law_and_cost_convergence` (`20.18`): on any
second-countable standard Borel metric space `X` with finite `W₂` reference measure `μ`,
the empirical measure `μ̂_N` satisfies:

* `E[W₂(μ̂_N, μ)²] → 0`
* `E[W₁(μ̂_N, μ)] → 0`
* `E[|(1/N) ∑ᵢ c(Xᵢ, μ̂_N) - ∫ c(x, μ) dμ|] → 0`

for every `(Lx, Lμ)`-Lipschitz mean-field observable `c : X → P₂(X) → ℝ`.
-/

public section

open scoped Topology NNReal MeasureTheory ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace OptimizationDynamics.Game.MeanField

/-- `L²`-to-`L¹` Cauchy–Schwarz domination on a probability space: `E[|f|] ≤ √E[f²]`. -/
lemma integrable_abs_sq_l1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_m : AEStronglyMeasurable f P)
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) :
    Integrable f P ∧ (∫ ω, |f ω| ∂P) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hint : Integrable f P := by
    refine ((integrable_const (1 : ℝ)).add hf).mono' hf_m (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [_root_.sq_abs (f ω), sq_nonneg (|f ω| - 1)]
  have hcs := OptimizationDynamics.Transport.integral_mul_le_sqrt_mul_sqrt P
    (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ |f ω|)
    (integrable_const _) (by simpa only [_root_.sq_abs] using hf)
    (by simpa only [one_mul] using hint.abs) (fun _ ↦ zero_le_one) (fun _ ↦ abs_nonneg _)
  have h1 : (∫ _ : Ω, (1 : ℝ) ^ 2 ∂P) = 1 := by
    simp only [one_pow, integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
      ENNReal.toReal_one]
  rw [h1, Real.sqrt_one, one_mul] at hcs
  simp_rw [one_mul, _root_.sq_abs] at hcs
  exact ⟨hint, hcs⟩

/-- Square-integrability of `W₂(μ̂_N, μ)` under i.i.d. sampling `μ^{⊗ N}`. -/
lemma integrable_prod_w2_dist_sq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Fact ((1 : ℝ) ≤ 2)]
    {o : X} (μ : WassersteinPProbability 2 o) (N : ℕ) [NeZero N] :
    Integrable (fun x : Fin N → X ↦
        dist (OptimizationDynamics.Transport.empiricalW2 o x) μ ^ 2)
      (Measure.pi fun _ : Fin N ↦ (μ.toProbabilityMeasure : Measure X)) := by
  let Pμ : Measure (Fin N → X) :=
    Measure.pi fun _ : Fin N ↦ (μ.toProbabilityMeasure : Measure X)
  let diracO := WassersteinPProbability.dirac (p := 2) (by norm_num) o o
  have hmom := OptimizationDynamics.Transport.integrable_dist_sq_of_w2 μ
  have hdom_j (j : Fin N) : Integrable (fun x : Fin N → X ↦ dist (x j) o ^ 2) Pμ := by
    refine ⟨((measurable_pi_apply j).dist measurable_const |>.pow_const
        2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hm := (measurePreserving_eval
      (fun _ : Fin N ↦ (μ.toProbabilityMeasure : Measure X)) j).map_eq
    have hlm := lintegral_map (μ := Pμ) (g := Function.eval j)
      (by fun_prop : Measurable fun y : X ↦ ‖dist y o ^ 2‖ₑ) (measurable_pi_apply j)
    rw [hm] at hlm
    change (∫⁻ x : Fin N → X, ‖dist (x j) o ^ 2‖ₑ ∂Pμ) < ∞
    rw [← hlm]
    exact hmom.hasFiniteIntegral
  have heq_o :
      OptimizationDynamics.Transport.empiricalW2 o (fun _ : Fin N ↦ o) = diracO := by
    apply WassersteinPProbability.ext; apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    rw [OptimizationDynamics.Transport.empiricalW2_toProbabilityMeasure,
      OptimizationDynamics.Transport.empiricalMeasure_apply _ hs]
    change _ = (Measure.dirac o : Measure X) s
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h0 : o ∈ s
    · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
        inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
    · simp only [Set.indicator_of_notMem h0, mul_zero]
  have hdom : Integrable (fun x : Fin N → X ↦
      2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, dist (x j) o ^ 2) + 2 * dist diracO μ ^ 2) Pμ :=
    ((integrable_finsetSum _ fun j _ ↦ hdom_j j).const_mul _ |>.const_mul _).add
      (integrable_const _)
  refine hdom.mono' (((OptimizationDynamics.Transport.continuous_empiricalW2 o).dist
      continuous_const).pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hdx0 := OptimizationDynamics.Transport.empiricalW2_dist_sq_le_avg o x (fun _ : Fin N ↦ o)
  rw [heq_o] at hdx0
  have htri := dist_triangle (OptimizationDynamics.Transport.empiricalW2 o x) diracO μ
  have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
    nlinarith [sq_nonneg (a₁ - a₂)]
  linarith [pow_le_pow_left₀ dist_nonneg htri 2,
    hsq2 (dist (OptimizationDynamics.Transport.empiricalW2 o x) diracO) (dist diracO μ)]

private lemma continuous_w1_toReal_w2 {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Fact ((1 : ℝ) ≤ 2)]
    {o : X} (μ : WassersteinPProbability 2 o) :
    Continuous (fun ν : WassersteinPProbability 2 o ↦
      (wassersteinOneEDist (ν.toProbabilityMeasure : Measure X)
        (μ.toProbabilityMeasure : Measure X)).toReal) := by
  rw [Metric.continuous_iff]
  intro ν ε hε
  refine ⟨ε, hε, fun ν' hν' ↦ ?_⟩
  have hfin (η : WassersteinPProbability 2 o) :
      wassersteinOneEDist (η.toProbabilityMeasure : Measure X)
        (μ.toProbabilityMeasure : Measure X) ≠ ⊤ := by
    have hle := wassersteinOneEDist_le_wassersteinPEDist (p := (2 : ℝ)) (by norm_num)
      (μ := (η.toProbabilityMeasure : Measure X)) (ν := (μ.toProbabilityMeasure : Measure X))
    have hne : wassersteinPEDist (2 : ℝ) (η.toProbabilityMeasure : Measure X)
        (μ.toProbabilityMeasure : Measure X) ≠ ⊤ := edist_ne_top η μ
    exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hne)).ne
  have hfin12 :
      wassersteinOneEDist (ν'.toProbabilityMeasure : Measure X)
        (ν.toProbabilityMeasure : Measure X) ≠ ⊤ := by
    have hle := wassersteinOneEDist_le_wassersteinPEDist (p := (2 : ℝ)) (by norm_num)
      (μ := (ν'.toProbabilityMeasure : Measure X)) (ν := (ν.toProbabilityMeasure : Measure X))
    have hne : wassersteinPEDist (2 : ℝ) (ν'.toProbabilityMeasure : Measure X)
        (ν.toProbabilityMeasure : Measure X) ≠ ⊤ := edist_ne_top ν' ν
    exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hne)).ne
  have hw12_le :
      (wassersteinOneEDist (ν'.toProbabilityMeasure : Measure X)
        (ν.toProbabilityMeasure : Measure X)).toReal ≤ dist ν' ν := by
    have hle := wassersteinOneEDist_le_wassersteinPEDist (p := (2 : ℝ)) (by norm_num)
      (μ := (ν'.toProbabilityMeasure : Measure X)) (ν := (ν.toProbabilityMeasure : Measure X))
    have hne : wassersteinPEDist (2 : ℝ) (ν'.toProbabilityMeasure : Measure X)
        (ν.toProbabilityMeasure : Measure X) ≠ ⊤ := edist_ne_top ν' ν
    exact ENNReal.toReal_mono hne hle
  have htri1 :
      (wassersteinOneEDist (ν'.toProbabilityMeasure : Measure X)
        (μ.toProbabilityMeasure : Measure X)).toReal ≤
        (wassersteinOneEDist (ν'.toProbabilityMeasure : Measure X)
          (ν.toProbabilityMeasure : Measure X)).toReal +
        (wassersteinOneEDist (ν.toProbabilityMeasure : Measure X)
          (μ.toProbabilityMeasure : Measure X)).toReal := by
    have ht := wassersteinOneEDist_triangle
      (p := (ν'.toProbabilityMeasure : Measure X)) (q := (ν.toProbabilityMeasure : Measure X))
      (r := (μ.toProbabilityMeasure : Measure X))
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin12, hfin ν⟩) ht).trans_eq
      (ENNReal.toReal_add hfin12 (hfin ν))
  have htri2 :
      (wassersteinOneEDist (ν.toProbabilityMeasure : Measure X)
        (μ.toProbabilityMeasure : Measure X)).toReal ≤
        (wassersteinOneEDist (ν.toProbabilityMeasure : Measure X)
          (ν'.toProbabilityMeasure : Measure X)).toReal +
        (wassersteinOneEDist (ν'.toProbabilityMeasure : Measure X)
          (μ.toProbabilityMeasure : Measure X)).toReal := by
    have ht := wassersteinOneEDist_triangle
      (p := (ν.toProbabilityMeasure : Measure X)) (q := (ν'.toProbabilityMeasure : Measure X))
      (r := (μ.toProbabilityMeasure : Measure X))
    have hfin21 :
        wassersteinOneEDist (ν.toProbabilityMeasure : Measure X)
          (ν'.toProbabilityMeasure : Measure X) ≠ ⊤ := by
      rwa [wassersteinOneEDist_comm]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin21, hfin ν'⟩) ht).trans_eq
      (ENNReal.toReal_add hfin21 (hfin ν'))
  rw [wassersteinOneEDist_comm (ν.toProbabilityMeasure : Measure X)
    (ν'.toProbabilityMeasure : Measure X)] at htri2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **General Polish/Hilbert empirical law and Lipschitz cost convergence (`20.18`)**:
for any second-countable standard Borel metric space `X`, any probability measure `μ ∈ P₂(X)`,
and any `(Lx, Lμ)`-Lipschitz mean-field observable `c : X → P₂(X) → ℝ`:
1. `E[W₂(μ̂_{n+1}, μ)²] → 0`.
2. `E[W₁(μ̂_{n+1}, μ)] → 0`.
3. `E[|(n + 1)⁻¹ ∑ᵢ c(Xᵢ, μ̂_{n+1}) - ∫ c(x, μ) dμ|] → 0`.

This formalization differs from [carmonadelarue2018] by establishing `W₁`, `W₂²`, and
mean-field cost convergence directly on arbitrary second-countable Borel metric spaces `X`
with finite second moment (no compactness or `R^d` coordinate assumptions), using `ballQuantize`
empirical quantization and i.i.d. `L²` variance cancellation. -/
@[main_result, cite carmonadelarue2018
  "Vol. I, Chapter 5 (Empirical law and cost convergence)"
  (relation := adapted)]
theorem general_polish_empirical_law_and_cost_convergence {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] [Fact ((1 : ℝ) ≤ 2)] (o : X) (μ : WassersteinPProbability 2 o)
    (c : X → WassersteinPProbability 2 o → ℝ) (Lx Lμ : ℝ) (_hLx : 0 ≤ Lx) (hLμ : 0 ≤ Lμ)
    (hc_lip : ∀ x x' ν ν', |c x ν - c x' ν'| ≤ Lx * dist x x' + Lμ * dist ν ν') :
    let P (n : ℕ) : Measure (Fin (n + 1) → X) :=
      Measure.pi fun _ : Fin (n + 1) ↦ (μ.toProbabilityMeasure : Measure X)
    Tendsto (fun n ↦ ∫ x : Fin (n + 1) → X,
      dist (OptimizationDynamics.Transport.empiricalW2 o x) μ ^ 2 ∂P n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ x : Fin (n + 1) → X,
      (wassersteinOneEDist
        (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
        (μ.toProbabilityMeasure : Measure X)).toReal ∂P n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ x : Fin (n + 1) → X,
      |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          c (x i) (OptimizationDynamics.Transport.empiricalW2 o x) -
        ∫ y : X, c y μ ∂(μ.toProbabilityMeasure : Measure X)| ∂P n) atTop (𝓝 0) := by
  intro P
  have hw2 : Tendsto (fun n ↦ ∫ x : Fin (n + 1) → X,
      dist (OptimizationDynamics.Transport.empiricalW2 o x) μ ^ 2 ∂P n) atTop (𝓝 0) :=
    OptimizationDynamics.Transport.empirical_wassersteinTwo_sq_convergence o μ
  have hw2_sqrt : Tendsto (fun n ↦ Real.sqrt (∫ x : Fin (n + 1) → X,
      dist (OptimizationDynamics.Transport.empiricalW2 o x) μ ^ 2 ∂P n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hw2.sqrt
  have hw1_le (n : ℕ) :
      (∫ x : Fin (n + 1) → X,
        (wassersteinOneEDist
          (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
          (μ.toProbabilityMeasure : Measure X)).toReal ∂P n) ≤
        Real.sqrt (∫ x : Fin (n + 1) → X,
          dist (OptimizationDynamics.Transport.empiricalW2 o x) μ ^ 2 ∂P n) := by
    have hpt (x : Fin (n + 1) → X) :
        (wassersteinOneEDist
          (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
          (μ.toProbabilityMeasure : Measure X)).toReal ≤
          dist (OptimizationDynamics.Transport.empiricalW2 o x) μ := by
      have h12 := wassersteinOneEDist_le_wassersteinPEDist (p := (2 : ℝ)) (by norm_num)
        (μ := (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure)
        (ν := (μ.toProbabilityMeasure : Measure X))
      have hne : wassersteinPEDist (2 : ℝ)
          (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
          (μ.toProbabilityMeasure : Measure X) ≠ ⊤ :=
        edist_ne_top (OptimizationDynamics.Transport.empiricalW2 o x) μ
      exact ENNReal.toReal_mono hne h12
    have hl1 := integrable_abs_sq_l1 (P n)
      (((OptimizationDynamics.Transport.continuous_empiricalW2 o).dist
        continuous_const).measurable.aestronglyMeasurable)
      (integrable_prod_w2_dist_sq μ (n + 1))
    have hmeas_w1 : Measurable (fun x : Fin (n + 1) → X ↦
        (wassersteinOneEDist
          (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
          (μ.toProbabilityMeasure : Measure X)).toReal) :=
      ((continuous_w1_toReal_w2 μ).comp
        (OptimizationDynamics.Transport.continuous_empiricalW2 o)).measurable
    have hint_w1 : Integrable (fun x : Fin (n + 1) → X ↦
        (wassersteinOneEDist
          (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
          (μ.toProbabilityMeasure : Measure X)).toReal) (P n) := by
      refine hl1.1.abs.mono' hmeas_w1.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg dist_nonneg]
      exact hpt x
    have hmono : (∫ x : Fin (n + 1) → X,
        (wassersteinOneEDist
          (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
          (μ.toProbabilityMeasure : Measure X)).toReal ∂P n) ≤
        ∫ x : Fin (n + 1) → X,
          |dist (OptimizationDynamics.Transport.empiricalW2 o x) μ| ∂P n :=
      integral_mono hint_w1 hl1.1.abs fun x ↦ by
        rw [abs_of_nonneg dist_nonneg]
        exact hpt x
    exact hmono.trans hl1.2
  have hw1 : Tendsto (fun n ↦ ∫ x : Fin (n + 1) → X,
      (wassersteinOneEDist
        (OptimizationDynamics.Transport.empiricalW2 o x).toProbabilityMeasure
        (μ.toProbabilityMeasure : Measure X)).toReal ∂P n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw2_sqrt
      (fun n ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) hw1_le
  let g : X → ℝ := fun y ↦ c y μ
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (Lx + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip := hc_lip y x μ μ
    simp only [dist_self, mul_zero, add_zero] at hlip
    calc |g y - g x| ≤ Lx * dist y x := hlip
      _ ≤ (Lx + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (Lx + 1) * (ε / (Lx + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := by field_simp [(by linarith : Lx + 1 ≠ 0)]
  have hg_sq_int : Integrable (fun y : X ↦ g y ^ 2) (μ.toProbabilityMeasure : Measure X) := by
    have hmom := OptimizationDynamics.Transport.integrable_dist_sq_of_w2 μ
    refine ((integrable_const (2 * g o ^ 2)).add
        (hmom.const_mul (2 * Lx ^ 2))).mono'
      (hg_cont.pow 2).measurable.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have hlip := hc_lip y o μ μ
    simp only [dist_self, mul_zero, add_zero] at hlip
    have hbound : |g y| ≤ |g o| + Lx * dist y o := by
      have htri := abs_sub_abs_le_abs_sub (g y) (g o)
      linarith
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [_root_.sq_abs] at hpow
    calc g y ^ 2 ≤ (|g o| + Lx * dist y o) ^ 2 := hpow
      _ ≤ 2 * (|g o| ^ 2 + (Lx * dist y o) ^ 2) := hsq2 _ _
      _ = 2 * g o ^ 2 + 2 * Lx ^ 2 * dist y o ^ 2 := by rw [_root_.sq_abs]; ring
  have hg_memLp : MemLp g 2 (μ.toProbabilityMeasure : Measure X) :=
    (memLp_two_iff_integrable_sq hg_cont.measurable.aestronglyMeasurable).mpr hg_sq_int
  have hg_int : Integrable g (μ.toProbabilityMeasure : Measure X) :=
    hg_memLp.integrable (by norm_num)
  let v := variance g (μ.toProbabilityMeasure : Measure X)
  have havg_var_bound (n : ℕ) :
      (∫ x : Fin (n + 1) → X,
        |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i) -
          ∫ y : X, g y ∂(μ.toProbabilityMeasure : Measure X)| ∂P n) ≤
        Real.sqrt (v / (n + 1 : ℝ)) := by
    let avg : (Fin (n + 1) → X) → ℝ :=
      fun x ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i)
    have havg_cont : Continuous avg :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hg_cont.comp (continuous_apply i))
    have hmean_i (i : Fin (n + 1)) :
        (∫ x : Fin (n + 1) → X, g (x i) ∂P n) =
          ∫ y : X, g y ∂(μ.toProbabilityMeasure : Measure X) := by
      have hm := (measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ (μ.toProbabilityMeasure : Measure X)) i).map_eq
      have him := integral_map (μ := P n) (φ := Function.eval i)
        (measurable_pi_apply i).aemeasurable hg_cont.measurable.aestronglyMeasurable
      rw [hm] at him
      exact him.symm
    have hint_i (i : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → X ↦ g (x i)) (P n) := by
      have hm := (measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ (μ.toProbabilityMeasure : Measure X)) i).map_eq
      exact (integrable_map_measure hg_cont.measurable.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp (hm.symm ▸ hg_int)
    have hint_sq_i (i : Fin (n + 1)) :
        Integrable (fun x : Fin (n + 1) → X ↦ g (x i) ^ 2) (P n) := by
      have hm := (measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ (μ.toProbabilityMeasure : Measure X)) i).map_eq
      exact (integrable_map_measure (hg_cont.pow 2).measurable.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp (hm.symm ▸ hg_sq_int)
    have havg_mean :
        (∫ x : Fin (n + 1) → X, avg x ∂P n) =
          ∫ y : X, g y ∂(μ.toProbabilityMeasure : Measure X) := by
      dsimp only [avg]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
      simp_rw [hmean_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact inv_mul_cancel_left₀ hN _
    have havg_var :
        variance avg (P n) = v / (n + 1 : ℝ) := by
      dsimp only [avg]
      rw [variance_const_mul]
      have hv_sum := variance_sum_pi
        (μ := fun _ : Fin (n + 1) ↦ (μ.toProbabilityMeasure : Measure X))
        (X := fun _ ↦ g) (fun _ ↦ hg_memLp)
      change variance (∑ i : Fin (n + 1), fun x : Fin (n + 1) → X ↦ g (x i)) (P n) = _ at hv_sum
      have hsum_eq : (∑ i : Fin (n + 1), fun x : Fin (n + 1) → X ↦ g (x i)) =
          (fun x : Fin (n + 1) → X ↦ ∑ i : Fin (n + 1), g (x i)) := by
        funext x; exact Finset.sum_apply x Finset.univ (fun i (x : Fin (n + 1) → X) ↦ g (x i))
      rw [hsum_eq] at hv_sum
      rw [hv_sum]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hN : (n + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hN]
      ring
    have hdiff_sq_int :
        Integrable (fun x : Fin (n + 1) → X ↦
          (avg x - ∫ y : X, g y ∂(μ.toProbabilityMeasure : Measure X)) ^ 2) (P n) := by
      have hsum_sq : Integrable (fun x : Fin (n + 1) → X ↦ avg x ^ 2) (P n) := by
        refine ((integrable_finsetSum Finset.univ fun i _ ↦ hint_sq_i i).const_mul
            (n + 1 : ℝ)⁻¹).mono'
          (havg_cont.pow 2).measurable.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun i ↦ g (x i))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one] at hsq
        dsimp only [avg]
        rw [mul_pow]
        have hN : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        calc (n + 1 : ℝ)⁻¹ ^ 2 * (∑ i : Fin (n + 1), g (x i)) ^ 2
            ≤ (n + 1 : ℝ)⁻¹ ^ 2 * (↑(n + 1) * ∑ i : Fin (n + 1), g (x i) ^ 2) := by gcongr
          _ = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i) ^ 2 := by
              simp only [Nat.cast_add, Nat.cast_one]
              field_simp [hN.ne']
      refine (hsum_sq.add
          (integrable_const ((∫ y : X, g y ∂(μ.toProbabilityMeasure : Measure X)) ^ 2))
          |>.const_mul 2).mono'
        ((havg_cont.sub continuous_const).pow 2).measurable.aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (avg x + ∫ y : X, g y ∂(μ.toProbabilityMeasure : Measure X))]
    have hvar_eq := variance_eq_integral (μ := P n) havg_cont.measurable.aemeasurable
    rw [havg_mean] at hvar_eq
    have hl1 := (integrable_abs_sq_l1 (P n)
      (havg_cont.sub continuous_const).measurable.aestronglyMeasurable hdiff_sq_int).2
    dsimp only [Pi.sub_apply] at hl1
    rwa [← hvar_eq, havg_var] at hl1
  have hcost_tendsto :
      Tendsto (fun n ↦ ∫ x : Fin (n + 1) → X,
        |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            c (x i) (OptimizationDynamics.Transport.empiricalW2 o x) -
          ∫ y : X, c y μ ∂(μ.toProbabilityMeasure : Measure X)| ∂P n) atTop (𝓝 0) := by
    have hv_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (v / (n + 1 : ℝ))) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun n : ℕ ↦ v / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnat
      simpa only [Real.sqrt_zero] using hdiv.sqrt
    have hcomb_tendsto :
        Tendsto (fun n : ℕ ↦
          Lμ * Real.sqrt (∫ x : Fin (n + 1) → X,
            dist (OptimizationDynamics.Transport.empiricalW2 o x) μ ^ 2 ∂P n) +
            Real.sqrt (v / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hw2_sqrt).add hv_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomb_tendsto
      (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
    let fEmp : (Fin (n + 1) → X) → ℝ := fun x ↦
      (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        c (x i) (OptimizationDynamics.Transport.empiricalW2 o x)
    let fAvg : (Fin (n + 1) → X) → ℝ := fun x ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g (x i)
    let c0 : ℝ := ∫ y : X, g y ∂(μ.toProbabilityMeasure : Measure X)
    have hfEmp_cont : Continuous fEmp := by
      rw [Metric.continuous_iff]
      intro x ε hε
      let C : ℝ := Lx + Lμ + 1
      have hC : 0 < C := by linarith
      refine ⟨ε / C, div_pos hε hC, fun x' hx' ↦ ?_⟩
      have hxi (i : Fin (n + 1)) : dist (x' i) (x i) < ε / C :=
        (dist_le_pi_dist x' x i).trans_lt hx'
      have hW : dist (OptimizationDynamics.Transport.empiricalW2 o x')
          (OptimizationDynamics.Transport.empiricalW2 o x) ≤ dist x' x := by
        simpa [NNReal.coe_one, one_mul] using
          (OptimizationDynamics.Transport.lipschitzWith_empiricalW2 o).dist_le_mul x' x
      rw [Real.dist_eq]
      have hN : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc |fEmp x' - fEmp x|
          = |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
              (c (x' i) (OptimizationDynamics.Transport.empiricalW2 o x') -
                c (x i) (OptimizationDynamics.Transport.empiricalW2 o x))| := by
            dsimp only [fEmp]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = (n + 1 : ℝ)⁻¹ * |∑ i : Fin (n + 1),
              (c (x' i) (OptimizationDynamics.Transport.empiricalW2 o x') -
                c (x i) (OptimizationDynamics.Transport.empiricalW2 o x))| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
              |c (x' i) (OptimizationDynamics.Transport.empiricalW2 o x') -
                c (x i) (OptimizationDynamics.Transport.empiricalW2 o x)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
              (Lx * dist (x' i) (x i) + Lμ * dist
                (OptimizationDynamics.Transport.empiricalW2 o x')
                (OptimizationDynamics.Transport.empiricalW2 o x)) := by
            gcongr with i _; exact hc_lip _ _ _ _
        _ ≤ (n + 1 : ℝ)⁻¹ * ∑ _i : Fin (n + 1), (Lx * (ε / C) + Lμ * (ε / C)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            exact add_le_add (mul_le_mul_of_nonneg_left (hxi i).le _hLx)
              (mul_le_mul_of_nonneg_left (hW.trans hx'.le) hLμ)
        _ = (Lx + Lμ) * (ε / C) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            field_simp [hN.ne']
        _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC)
        _ = ε := by field_simp [hC.ne']
    have hdiff_emp (x : Fin (n + 1) → X) :
        |fEmp x - fAvg x| ≤ Lμ * dist (OptimizationDynamics.Transport.empiricalW2 o x) μ := by
      have hN : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc |fEmp x - fAvg x|
          = |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
              (c (x i) (OptimizationDynamics.Transport.empiricalW2 o x) - c (x i) μ)| := by
            dsimp only [fEmp, fAvg, g]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = (n + 1 : ℝ)⁻¹ * |∑ i : Fin (n + 1),
              (c (x i) (OptimizationDynamics.Transport.empiricalW2 o x) - c (x i) μ)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
              |c (x i) (OptimizationDynamics.Transport.empiricalW2 o x) - c (x i) μ| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (n + 1 : ℝ)⁻¹ * ∑ _i : Fin (n + 1),
              (Lμ * dist (OptimizationDynamics.Transport.empiricalW2 o x) μ) := by
            gcongr with i _
            have hlip := hc_lip (x i) (x i) (OptimizationDynamics.Transport.empiricalW2 o x) μ
            simpa only [dist_self, mul_zero, zero_add] using hlip
        _ = Lμ * dist (OptimizationDynamics.Transport.empiricalW2 o x) μ := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            field_simp [hN.ne']
    have hfAvg_cont : Continuous fAvg :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hg_cont.comp (continuous_apply i))
    have hl1_w2 := integrable_abs_sq_l1 (P n)
      (((OptimizationDynamics.Transport.continuous_empiricalW2 o).dist
        continuous_const).measurable.aestronglyMeasurable)
      (integrable_prod_w2_dist_sq μ (n + 1))
    have hint_diff1 : Integrable (fun x ↦ |fEmp x - fAvg x|) (P n) := by
      refine (hl1_w2.1.abs.const_mul Lμ).mono'
        (hfEmp_cont.sub hfAvg_cont).abs.measurable.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg dist_nonneg]
      exact hdiff_emp x
    have hint_i (i : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → X ↦ g (x i)) (P n) := by
      have hm := (measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ (μ.toProbabilityMeasure : Measure X)) i).map_eq
      exact (integrable_map_measure hg_cont.measurable.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp (hm.symm ▸ hg_int)
    have hint_diff2 : Integrable (fun x ↦ |fAvg x - c0|) (P n) :=
      (((integrable_finsetSum _ fun i _ ↦ hint_i i).const_mul _).sub
        (integrable_const c0)).abs
    have hint_all : Integrable (fun x ↦ |fEmp x - c0|) (P n) := by
      refine (hint_diff1.add hint_diff2).mono'
        (hfEmp_cont.sub continuous_const).abs.measurable.aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      dsimp only [Pi.add_apply]
      exact abs_sub_le _ _ _
    have htri_all (x : Fin (n + 1) → X) :
        |fEmp x - c0| ≤ |fEmp x - fAvg x| + |fAvg x - c0| := abs_sub_le _ _ _
    calc ∫ x : Fin (n + 1) → X, |fEmp x - c0| ∂P n
        ≤ ∫ x : Fin (n + 1) → X, (|fEmp x - fAvg x| + |fAvg x - c0|) ∂P n :=
          integral_mono hint_all (hint_diff1.add hint_diff2) htri_all
      _ = (∫ x : Fin (n + 1) → X, |fEmp x - fAvg x| ∂P n) +
            ∫ x : Fin (n + 1) → X, |fAvg x - c0| ∂P n :=
          integral_add hint_diff1 hint_diff2
      _ ≤ Lμ * (∫ x : Fin (n + 1) → X,
            |dist (OptimizationDynamics.Transport.empiricalW2 o x) μ| ∂P n) +
            Real.sqrt (v / (n + 1 : ℝ)) := by
          refine add_le_add ?_ (havg_var_bound n)
          rw [← integral_const_mul]
          exact integral_mono hint_diff1 (hl1_w2.1.abs.const_mul Lμ) fun x ↦ by
            rw [abs_of_nonneg dist_nonneg]; exact hdiff_emp x
      _ ≤ Lμ * Real.sqrt (∫ x : Fin (n + 1) → X,
            dist (OptimizationDynamics.Transport.empiricalW2 o x) μ ^ 2 ∂P n) +
            Real.sqrt (v / (n + 1 : ℝ)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hl1_w2.2 hLμ) le_rfl
  exact ⟨hw2, hw1, hcost_tendsto⟩

end OptimizationDynamics.Game.MeanField

end
