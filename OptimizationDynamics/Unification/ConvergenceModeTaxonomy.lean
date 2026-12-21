/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Taxonomy of weak, strong, and distributional convergence modes (`27.11`)

Formalizes the exact logical hierarchy and strict separation witnesses distinguishing norm
(strong), weak, almost-sure, `L^p`, in-measure (in-probability), and distributional convergence:

1. **Hilbert-space modes (`[brezis2011]`):**
   - `strong_implies_weak_convergence_hilbert`: strong convergence in any real inner product
     space `H` implies weak convergence `∀ y, ⟪x n, y⟫_ℝ → ⟪x, y⟫_ℝ`.
   - `strong_iff_weak_and_norm_hilbert`: Radon–Riesz / Kadec–Klee equivalence on any real inner
     product space `H` — strong convergence holds iff weak convergence and norm convergence hold.
   - `weak_not_implies_strong_hilbert_separation`: explicit infinite-dimensional separation on
     `ℓ²(ℕ, ℝ)` via the orthonormal basis `e_n = lp.single 2 n 1`, which satisfies `e_n ⇀ 0`
     weakly yet `‖e_n‖ = 1` for all `n` (converges strongly to no point in `ℓ²`).
2. **Probabilistic modes (`[kallenberg2021]`):**
   - `lp_implies_in_measure_convergence`: on any probability space `(Ω, μ)`, `L^p` convergence
     (`p ≥ 1`) implies convergence in measure (`TendstoInMeasure`) via Markov's inequality.
   - `as_implies_in_measure_and_bounded_lipschitz_law`: almost-sure convergence implies
     convergence in measure, which implies convergence in distribution tested against every
     bounded Lipschitz function `f : ℝ → ℝ`.
   - `in_distribution_not_in_measure_separation`: explicit Bernoulli(1/2) separation witness
     where `Y_n = 1 - X` has the exact same law as `X` for every `n` (hence converges in
     distribution to `X`), yet `μ {ω | ‖Y_n ω - X ω‖ ≥ 1/2} = 1` (fails to converge in measure,
     almost surely, or in `L¹`).
-/

@[expose] public section

open Filter MeasureTheory Topology Set
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamics.Unification

/-- Weak convergence of a sequence `x : ℕ → H` to `x₀ : H` in a real inner product space `H`. -/
def WeaklyConverges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (x₀ : H) : Prop :=
  ∀ y : H, Tendsto (fun n ↦ ⟪x n, y⟫_ℝ) atTop (𝓝 ⟪x₀, y⟫_ℝ)

/-- Convergence in distribution of real-valued random variables tested against all bounded
Lipschitz functions `f : ℝ → ℝ` (equivalent to weak convergence of laws on `ℝ` by Portmanteau). -/
def ConvergesInDistribution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (M L : ℝ), 0 ≤ M → 0 ≤ L →
    (∀ u, |f u| ≤ M) → (∀ u v, |f u - f v| ≤ L * |u - v|) →
    Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂μ) atTop (𝓝 (∫ ω, f (Y ω) ∂μ))

/-- **Strong convergence implies weak convergence on Hilbert spaces (`27.11`, `[brezis2011]`).**
On any real inner product space `H` (possibly infinite-dimensional), `x_n → x₀` in norm implies
`WeaklyConverges x x₀`. This differs from `[brezis2011]` by working directly on arbitrary real
inner product spaces without requiring completeness. -/
@[main_result, cite brezis2011 "Section 3.3, weak vs strong convergence" (relation := adapted)]
theorem strong_implies_weak_convergence_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {x₀ : H} (h : Tendsto x atTop (𝓝 x₀)) :
    WeaklyConverges x x₀ := by
  intro y
  have hnorm : Tendsto (fun n ↦ ‖x n - x₀‖ * ‖y‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖x n - x₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h
    simpa only [zero_mul] using h0.mul_const ‖y‖
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm
  simpa only [Real.norm_eq_abs, inner_sub_left] using abs_real_inner_le_norm (x n - x₀) y

/-- **Radon–Riesz / Kadec–Klee equivalence on Hilbert spaces (`27.11`, `[brezis2011]`).**
On any real inner product space `H`, `x_n → x₀` strongly if and only if `x_n ⇀ x₀` weakly and
`‖x_n‖ → ‖x₀‖`. This differs from `[brezis2011]` by avoiding completeness via direct inner-product
norm expansion. -/
@[main_result, cite brezis2011 "Proposition 3.32, Radon-Riesz property" (relation := adapted)]
theorem strong_iff_weak_and_norm_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (x₀ : H) :
    Tendsto x atTop (𝓝 x₀) ↔
      WeaklyConverges x x₀ ∧ Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x₀‖) := by
  constructor
  · intro h
    exact ⟨strong_implies_weak_convergence_hilbert h, h.norm⟩
  · rintro ⟨hw, hn⟩
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hsq : Tendsto (fun n ↦ ‖x n - x₀‖ ^ 2) atTop (𝓝 0) := by
      have hexp : (fun n ↦ ‖x n - x₀‖ ^ 2) =
          fun n ↦ ‖x n‖ ^ 2 - 2 * ⟪x n, x₀⟫_ℝ + ‖x₀‖ ^ 2 := by
        ext n
        exact norm_sub_sq_real (x n) x₀
      rw [hexp]
      have h1 : Tendsto (fun n ↦ ‖x n‖ ^ 2) atTop (𝓝 (‖x₀‖ ^ 2)) := hn.pow 2
      have h2 : Tendsto (fun n ↦ 2 * ⟪x n, x₀⟫_ℝ) atTop (𝓝 (2 * ⟪x₀, x₀⟫_ℝ)) :=
        (hw x₀).const_mul 2
      have hlim : ‖x₀‖ ^ 2 - 2 * ⟪x₀, x₀⟫_ℝ + ‖x₀‖ ^ 2 = 0 := by
        rw [real_inner_self_eq_norm_sq]; ring
      have ht := (h1.sub h2).add_const (‖x₀‖ ^ 2)
      rwa [hlim] at ht
    have hrt := hsq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt

/-- **Weak does not imply strong convergence on `ℓ²(ℕ, ℝ)` (`27.11`, `[brezis2011]`).**
The standard orthonormal basis `e_n = lp.single 2 n 1` in `ℓ²(ℕ, ℝ)` converges weakly to `0`,
yet has unit norm `‖e_n‖ = 1` for every `n`, so it fails to converge strongly to any limit in
`ℓ²(ℕ, ℝ)`. This differs from `[brezis2011]` by constructing the explicit `lp (fun _ : ℕ ↦ ℝ) 2`
witness directly in Lean. -/
@[main_result, cite brezis2011 "Example 3.3, orthonormal basis converges weakly not strongly"
  (relation := adapted)]
theorem weak_not_implies_strong_hilbert_separation :
    let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
    WeaklyConverges e 0 ∧ (∀ n, ‖e n‖ = 1) ∧
      ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, ¬Tendsto e atTop (𝓝 z) := by
  intro e
  have hnorm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    dsimp only [e]
    simpa only [norm_one] using
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) n (1 : ℝ)
  have hweak : WeaklyConverges e 0 := by
    intro y
    have hsumm : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ)) := by
      have hmem := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      simpa only [ENNReal.toReal_ofNat] using hmem
    have hy0 : Tendsto (fun n : ℕ ↦ ‖y n‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Real.rpow_two] using hsumm.tendsto_atTop_zero
    have hyn : Tendsto (fun n : ℕ ↦ ‖y n‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hy0.sqrt
    have hinner : ∀ n, ⟪e n, y⟫_ℝ = y n := fun n ↦ by
      dsimp only [e]
      rw [lp.inner_eq_tsum]
      rw [tsum_eq_single n]
      · simp [lp.single_apply]
      · intro k hk
        simp [lp.single_apply, hk]
    simp_rw [hinner, inner_zero_left]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hyn)
  refine ⟨hweak, hnorm, fun z hz ↦ ?_⟩
  have hzw : WeaklyConverges e z := strong_implies_weak_convergence_hilbert hz
  have hz0 : z = 0 := by
    have hinner0 : ⟪z, z⟫_ℝ = ⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), z⟫_ℝ :=
      tendsto_nhds_unique (hzw z) (hweak z)
    rw [inner_zero_left, real_inner_self_eq_norm_sq] at hinner0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner0)
  subst hz0
  have h10 : (1 : ℝ) = 0 := by
    have hn : Tendsto (fun n ↦ ‖e n‖) atTop (𝓝 ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖) := hz.norm
    have hconst : (fun n ↦ ‖e n‖) = fun _ ↦ (1 : ℝ) := funext hnorm
    rw [hconst, norm_zero] at hn
    exact tendsto_nhds_unique tendsto_const_nhds hn
  norm_num at h10

/-- **`L^p` convergence implies convergence in measure (`27.11`, `[kallenberg2021]`).**
On any measure space `(Ω, μ)`, if `X n` and `Y` are `AEStronglyMeasurable` and
`∫ ‖X n ω - Y ω‖^p ∂μ → 0` with `p ≥ 1`, then `TendstoInMeasure μ X atTop Y` via Markov's
inequality. This differs from `[kallenberg2021]` by stating the exact `L^p`-norm moment
hypothesis directly without requiring `μ` to be a probability measure. -/
@[main_result, cite kallenberg2021 "Lemma 5.2, convergence in Lp implies in probability"
  (relation := adapted)]
theorem lp_implies_in_measure_convergence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hY : AEStronglyMeasurable Y μ)
    (hint : ∀ n, Integrable (fun ω ↦ ‖X n ω - Y ω‖ ^ p) μ)
    (hconv : Tendsto (fun n ↦ ∫ ω, ‖X n ω - Y ω‖ ^ p ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop Y := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hrhs : Tendsto (fun n ↦ ENNReal.ofReal ((ε ^ p)⁻¹ * ∫ ω, ‖X n ω - Y ω‖ ^ p ∂μ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (ε ^ p)⁻¹ * ∫ ω, ‖X n ω - Y ω‖ ^ p ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hconv.const_mul (ε ^ p)⁻¹
    have hc := ENNReal.continuous_ofReal.tendsto 0
    rw [ENNReal.ofReal_zero] at hc
    exact hc.comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  have hset : {ω | ε ≤ ‖X n ω - Y ω‖} ⊆
      {ω | ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (‖X n ω - Y ω‖ ^ p)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le hω hp_pos.le)
  have hlhs : ENNReal.ofReal (ε ^ p) * μ {ω | ε ≤ ‖X n ω - Y ω‖} ≤
      ∫⁻ ω, ENNReal.ofReal (‖X n ω - Y ω‖ ^ p) ∂μ := by
    refine (mul_le_mul_right (measure_mono hset) _).trans ?_
    have heq : (fun ω ↦ (ENNReal.ofReal ‖X n ω - Y ω‖) ^ p) =
        fun ω ↦ ENNReal.ofReal (‖X n ω - Y ω‖ ^ p) := by
      ext ω
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (X n ω - Y ω)) hp_pos.le
    have hnorm_m : AEStronglyMeasurable (fun ω ↦ ‖X n ω - Y ω‖) μ := ((hX n).sub hY).norm
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal ‖X n ω - Y ω‖) μ :=
      (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hnorm_m).aemeasurable
    have hm' := mul_meas_ge_le_lintegral₀ (hm.pow_const p) (ENNReal.ofReal (ε ^ p))
    have hset_eq : {ω | ENNReal.ofReal (ε ^ p) ≤ (ENNReal.ofReal ‖X n ω - Y ω‖) ^ p} =
        {ω | ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (‖X n ω - Y ω‖ ^ p)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, congrFun heq ω]
    have hlint_eq : (∫⁻ ω, (ENNReal.ofReal ‖X n ω - Y ω‖) ^ p ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (‖X n ω - Y ω‖ ^ p) ∂μ := by simp_rw [heq]
    rwa [hset_eq, hlint_eq] at hm'
  have hlint : ∫⁻ ω, ENNReal.ofReal (‖X n ω - Y ω‖ ^ p) ∂μ =
      ENNReal.ofReal (∫ ω, ‖X n ω - Y ω‖ ^ p ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p)).symm
  rw [hlint] at hlhs
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hεp_pos.le), ENNReal.ofReal_inv_of_pos hεp_pos]
  calc μ {ω | ε ≤ ‖X n ω - Y ω‖}
      = (ENNReal.ofReal (ε ^ p))⁻¹ * (ENNReal.ofReal (ε ^ p) * μ {ω | ε ≤ ‖X n ω - Y ω‖}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hεp_pos).ne'
            ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (ε ^ p))⁻¹ * ENNReal.ofReal (∫ ω, ‖X n ω - Y ω‖ ^ p ∂μ) :=
          mul_le_mul_right hlhs _

/-- **Almost-sure implies in-measure implies distributional convergence (`27.11`,
`[kallenberg2021]`).**
On any finite measure space `(Ω, μ)`, almost-sure convergence of `AEStronglyMeasurable` real
random variables implies `TendstoInMeasure`, and `TendstoInMeasure` implies
`ConvergesInDistribution` against every bounded Lipschitz test function. This differs from
`[kallenberg2021]` by proving the bounded-Lipschitz test-function bound directly via measure
splitting without invoking Prokhorov compactness. -/
@[main_result, cite kallenberg2021 "Lemma 5.2, a.s. implies in probability implies in law"
  (relation := adapted)]
theorem as_implies_in_measure_and_bounded_lipschitz_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hY : AEStronglyMeasurable Y μ) :
    ((∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) → TendstoInMeasure μ X atTop Y) ∧
    (TendstoInMeasure μ X atTop Y → ConvergesInDistribution μ X Y) := by
  refine ⟨fun has ↦ tendstoInMeasure_of_tendsto_ae hX has, fun hm f M L hM hL hfb hfl ↦ ?_⟩
  have hf_cont : Continuous f := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
    refine ⟨ε / (L + 1), by positivity, fun v hv ↦ ?_⟩
    rw [Real.dist_eq] at hv ⊢
    calc |f v - f u| ≤ L * |v - u| := hfl v u
      _ ≤ (L + 1) * |v - u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by positivity]
  have hintX : ∀ n, Integrable (fun ω ↦ f (X n ω)) μ := fun n ↦
    Integrable.of_bound (hf_cont.comp_aestronglyMeasurable (hX n)) M
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hfb (X n ω))
  have hintY : Integrable (fun ω ↦ f (Y ω)) μ :=
    Integrable.of_bound (hf_cont.comp_aestronglyMeasurable hY) M
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hfb (Y ω))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmass_pos : 0 < (μ Set.univ).toReal + 1 := by positivity
  let δ : ℝ := ε / (2 * (L + 1) * ((μ Set.univ).toReal + 1))
  have hδ : 0 < δ := by positivity
  have hprob : Tendsto (fun n ↦ (μ {ω | δ ≤ ‖X n ω - Y ω‖}).toReal) atTop (𝓝 0) := by
    have htm := (tendstoInMeasure_iff_norm.mp hm) δ hδ
    have hc := ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) ENNReal.zero_ne_top
    rw [ENNReal.toReal_zero] at hc
    exact hc.comp htm
  let η : ℝ := ε / (4 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hprob) η hη
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbad_lt : (μ {ω | δ ≤ ‖X n ω - Y ω‖}).toReal < η := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    exact h
  let bad : Set Ω := {ω' | δ ≤ ‖X n ω' - Y ω'‖}
  have hpt : ∀ ω, |f (X n ω) - f (Y ω)| ≤
      L * δ + (2 * M) * bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hmem : ω ∈ bad
    · rw [Set.indicator_of_mem hmem, mul_one]
      have h1 : |f (X n ω) - f (Y ω)| ≤ |f (X n ω)| + |f (Y ω)| := abs_sub _ _
      have h2 := hfb (X n ω)
      have h3 := hfb (Y ω)
      nlinarith [mul_nonneg hL hδ.le]
    · rw [Set.indicator_of_notMem hmem, mul_zero, add_zero]
      have hlt : ‖X n ω - Y ω‖ < δ := lt_of_not_ge hmem
      rw [Real.norm_eq_abs] at hlt
      exact (hfl (X n ω) (Y ω)).trans (mul_le_mul_of_nonneg_left hlt.le hL)
  have hmeas_bad : NullMeasurableSet bad μ := by
    exact nullMeasurableSet_le aemeasurable_const ((hX n).sub hY).norm.aemeasurable
  have hint_ind : Integrable (fun ω ↦
      L * δ + (2 * M) * bad.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    refine (integrable_const (L * δ)).add ?_
    refine Integrable.const_mul ?_ (2 * M)
    have h1 : IntegrableOn (fun _ : Ω ↦ (1 : ℝ)) bad μ :=
      integrableOn_const (hs := measure_ne_top μ _)
    exact h1.integrable_indicator₀ hmeas_bad
  have hint_rhs : ∫ ω, (L * δ + (2 * M) * bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
      L * δ * (μ Set.univ).toReal + (2 * M) * (μ bad).toReal := by
    have h1_ind : Integrable (bad.indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
      (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator₀ hmeas_bad
    rw [integral_add (integrable_const _) (h1_ind.const_mul (2 * M))]
    rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm (μ Set.univ).toReal (L * δ)]
    congr 1
    rw [integral_const_mul, integral_indicator₀ hmeas_bad, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def]
  rw [Real.dist_eq, ← integral_sub (hintX n) hintY]
  have hbound : |∫ ω, (f (X n ω) - f (Y ω)) ∂μ| ≤
      L * δ * (μ Set.univ).toReal + (2 * M) * (μ bad).toReal := by
    calc |∫ ω, (f (X n ω) - f (Y ω)) ∂μ|
        ≤ ∫ ω, |f (X n ω) - f (Y ω)| ∂μ := by
            have := norm_integral_le_integral_norm (μ := μ) (fun ω ↦ f (X n ω) - f (Y ω))
            simpa only [Real.norm_eq_abs] using this
      _ ≤ ∫ ω, (L * δ + (2 * M) * bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              hint_ind (Eventually.of_forall hpt)
      _ = L * δ * (μ Set.univ).toReal + (2 * M) * (μ bad).toReal := hint_rhs
  have ht1 : L * δ * (μ Set.univ).toReal < ε / 2 := by
    have hL1 : L < L + 1 := by linarith
    have hm1 : (μ Set.univ).toReal < (μ Set.univ).toReal + 1 := by linarith
    have hmul : L * (μ Set.univ).toReal < (L + 1) * ((μ Set.univ).toReal + 1) := by nlinarith
    have heq : ((L + 1) * ((μ Set.univ).toReal + 1)) * δ = ε / 2 := by
      dsimp only [δ]; field_simp [show (L + 1 : ℝ) ≠ 0 by positivity, hmass_pos.ne']
    nlinarith [hδ]
  have ht2 : (2 * M) * (μ bad).toReal < ε / 2 := by
    have heq : (2 * (M + 1)) * η = ε / 2 := by
      dsimp only [η]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; ring
    nlinarith [hM, ENNReal.toReal_nonneg (a := μ bad)]
  linarith

/-- **Distributional convergence does not imply convergence in measure (`27.11`,
`[kallenberg2021]`).**
On the symmetric Bernoulli probability space `(Bool, μ)` with `μ {true} = μ {false} = 1/2`, the
constant sequence `Y_n(b) = 1 - X(b)` has the exact same distribution as `X(b) = if b then 1 else 0`
(hence converges in distribution to `X`), yet `μ {b | ‖Y_n b - X b‖ ≥ 1/2} = 1` for every `n`,
so it fails to converge in measure (and therefore also fails to converge almost surely or in `L¹`).
This differs from `[kallenberg2021]` by giving a completely explicit two-point probability space
witness with zero external machinery. -/
@[main_result, cite kallenberg2021 "Chapter 5, convergence in law strictly weaker than in prob"
  (relation := adapted)]
theorem in_distribution_not_in_measure_separation :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    let Y : ℕ → Bool → ℝ := fun _ b ↦ if b then 0 else 1
    IsProbabilityMeasure μ ∧ ConvergesInDistribution μ Y X ∧
      (∀ n, μ {b | (1 / 2 : ℝ) ≤ ‖Y n b - X b‖} = 1) ∧ ¬TendstoInMeasure μ Y atTop X := by
  intro μ X Y
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Measure.dirac_apply']
    norm_num [ENNReal.inv_two_add_inv_two]
  have hlaw : ConvergesInDistribution μ Y X := by
    intro f _ _ _ _ _ _
    have heq : ∀ n, ∫ b, f (Y n b) ∂μ = ∫ b, f (X b) ∂μ := fun n ↦ by
      have h1 : ∀ g : Bool → ℝ, ∫ b, g b ∂μ =
          (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := fun g ↦ by
        have hft : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
          ⟨by simp [Measure.dirac_apply']⟩
        have hff : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
          ⟨by simp [Measure.dirac_apply']⟩
        have hbound : ∀ b : Bool, ‖g b‖ ≤ max |g true| |g false| := fun b ↦ by
          cases b <;> simp [Real.norm_eq_abs]
        have hit : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
          Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable)
            (max |g true| |g false|) (Eventually.of_forall hbound)
        have hif : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
          Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable)
            (max |g true| |g false|) (Eventually.of_forall hbound)
        dsimp only [μ]
        rw [integral_add_measure hit hif,
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [h1 (fun b ↦ f (Y n b)), h1 (fun b ↦ f (X b))]
      simp only [X, Y, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [heq]
    exact tendsto_const_nhds
  have hgap : ∀ n, μ {b | (1 / 2 : ℝ) ≤ ‖Y n b - X b‖} = 1 := fun n ↦ by
    have hset : {b : Bool | (1 / 2 : ℝ) ≤ ‖Y n b - X b‖} = Set.univ := by
      ext b; cases b <;> simp [X, Y] <;> norm_num
    rw [hset, hprob.measure_univ]
  have hnot_tm : ¬TendstoInMeasure μ Y atTop X := by
    intro hm
    have h0 := (tendstoInMeasure_iff_norm.mp hm) (1 / 2 : ℝ) (by norm_num)
    simp_rw [hgap] at h0
    have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    exact one_ne_zero h10
  exact ⟨hprob, hlaw, hgap, hnot_tm⟩

end OptimizationDynamics.Unification
