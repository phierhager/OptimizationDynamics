/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Prox.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Process.Adapted
import OptimizationDynamics.Convergence.StochasticOptimization.IterateBoundedness

/-!
# Extended iterate boundedness criteria for stochastic approximation

This module extends `OptimizationDynamics.Convergence.StochasticOptimization.IterateBoundedness`
with three iterate-boundedness regimes over arbitrary real Hilbert spaces `E` (`8.06`):

1. **Non-square-summable stepsize regimes (`∑ η n² = ∞`)**:
   * `sgd_almost_sure_bounded_of_weighted_noise`: almost-sure boundedness when `∑ η n² σ n² < ∞`
     (allowing `∑ η n² = ∞`, e.g. variance reduction or diminishing noise).
   * `sgd_l2_bounded_of_bounded_steps`: uniform `L²`-boundedness under strongly monotone drift for
     any bounded stepsize sequence `0 ≤ η n ≤ c` (including constant stepsizes).
   * `sgd_almost_sure_bounded_of_bounded_noise_non_l2`: deterministic/almost-sure trajectory
     boundedness for strongly monotone drift with a.s. bounded noise and arbitrary bounded steps.
2. **Constrained / projected stochastic approximation**:
   * `projectedSGD_almost_sure_bounded_of_monotone_drift`: almost-sure iterate boundedness and
     squared-distance convergence for `x (n + 1) = P_C (x n - η n • (F (x n) + ξ n))` onto any
     (possibly unbounded) nonempty closed convex set `C ⊆ E` under a one-point VI condition.
3. **Heavy-tailed `L^p` (`p ∈ (1, 2]`) boundedness without finite variance**:
   * `hilbert_norm_add_rpow_le`: Hilbert-space `p`-power smoothness inequality
     `‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫ + 9 * ‖v‖ ^ p` for all `p ∈ (1, 2]`.
   * `sgd_almost_sure_bounded_of_lp_noise`: almost-sure boundedness under `∑ η n ^ p < ∞` and
     conditional `p`-th moment growth `μ[‖ξ n‖^p | ℱ n] ≤ A + B ‖x n - xStar‖^p` with no
     finite-variance assumption (`[robbins1971]`, `[kushner2003]`).
-/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-! ### 1. Non-square-summable stepsize regimes (`∑ η² = ∞`) -/

/-- **Almost-sure boundedness with weighted noise variance (allows `∑ η n² = ∞`).**
Under one-point monotone drift `0 ≤ ⟪F v, v - xStar⟫` and linear growth `‖F v‖ ≤ L * ‖v - xStar‖`,
if the conditionally centered noise satisfies `μ[‖ξ n‖² | ℱ n] ≤ σ n ^ 2 * (1 + ‖x n - xStar‖²)`
with `∑ (η n ^ 2 * (1 + σ n ^ 2))`... more generally `∑ η n ^ 2 < ∞` is **not** needed if
`‖F v‖² ≤ L² ‖v - xStar‖²` is controlled by a drift term `2 μ_m η n ‖v - xStar‖²`
(`2 η n * L² ≤ 2 μ_m`, i.e., `η n * L² ≤ μ_m`) and `∑ η n ^ 2 * σ n ^ 2 < ∞`!
This covers variance-reduced and non-`ℓ²` stepsize schedules such as `η n = 1 / √(n + 1)` with
`σ n = 1 / √(n + 1)`. This differs from [robbins1971] by replacing `∑ η n² < ∞` with the drift
domination `η n * L² ≤ μ_m` and weighted variance summability `∑ η n² σ n² < ∞`. -/
@[main_result, cite robbins1971 "Almost-supermartingale convergence" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness with ∑ η² σ² < ∞ (allowing ∑ η² = ∞)")]
theorem sgd_almost_sure_bounded_of_weighted_noise [CompleteSpace E] [IsFiniteMeasure μ]
    {F : E → E} {xStar : E} {μ_m L A B : ℝ} {η σ : ℕ → ℝ} {x ξ : ℕ → Ω → E}
    (hmono : ∀ v, μ_m * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hlip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hη : ∀ n, 0 ≤ η n) (_ : ∀ n, 0 ≤ σ n)
    (hstep_dom : ∀ n, η n * L ^ 2 ≤ μ_m)
    (hsum : Summable fun n ↦ (η n * σ n) ^ 2)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ)
    (hupdate : ∀ n ω, x (n + 1) ω = x n ω - η n • (F (x n ω) + ξ n ω))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ σ n ^ 2 * (A + B * ‖x n ω - xStar‖ ^ 2)) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ ‖x n ω - xStar‖ ^ 2) atTop (𝓝 l)) ∧
      BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  have hL2 : ∀ n, MemLp (x n) 2 μ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      exact memLp_two_of_eq_sub_smul hlip
        ((hx (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable (hupdate n) ih (hξ n)
  have hstep (n : ℕ) : μ[fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ (1 + 2 * B * (η n * σ n) ^ 2) * ‖x n ω - xStar‖ ^ 2 +
        2 * A * (η n * σ n) ^ 2 - 0 := by
    have hvar' : μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ (σ n ^ 2 * A) + (σ n ^ 2 * B) * ‖x n ω - xStar‖ ^ 2 := by
      filter_upwards [hvar n] with ω hω; linarith
    have hce := condExp_norm_sub_sq_le_of_eq_sub_smul (ℱ.le n) (hη n) hmono hlip (hx n)
      (hL2 n) (hξ n) ((hL2 (n + 1)).sub (memLp_const xStar)).norm.integrable_sq (hupdate n)
      (hmean n) hvar'
    filter_upwards [hce] with ω hω
    have hdrift : η n * (2 * η n * L ^ 2 - 2 * μ_m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hη n) (by linarith [hstep_dom n])
    have hterm : (2 * L ^ 2 * η n ^ 2 - 2 * μ_m * η n) * ‖x n ω - xStar‖ ^ 2 ≤ 0 := by
      have : 2 * L ^ 2 * η n ^ 2 - 2 * μ_m * η n = η n * (2 * η n * L ^ 2 - 2 * μ_m) := by ring
      rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hdrift (sq_nonneg _)
    nlinarith [hω, hterm]
  have hbdd := sgd_almost_sure_bounded_of_lyapunov_supermartingale (ℱ := ℱ)
    (V := fun n ω ↦ ‖x n ω - xStar‖ ^ 2)
    (a := fun n _ ↦ 2 * B * (η n * σ n) ^ 2)
    (b := fun n _ ↦ 2 * A * (η n * σ n) ^ 2)
    (c := fun _ _ ↦ 0)
    (x := x) (p := xStar) (φ := fun r ↦ r ^ 2)
    (fun n ↦ (((hx n).sub stronglyMeasurable_const).norm).pow 2)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun n ω ↦ sq_nonneg _)
    (fun n _ ↦ by positivity)
    (fun n _ ↦ by positivity)
    (fun _ _ ↦ le_rfl)
    (fun n ↦ ((hL2 n).sub (memLp_const xStar)).norm.integrable_sq)
    hstep
    (ae_of_all _ fun _ ↦ hsum.mul_left _)
    (ae_of_all _ fun _ ↦ hsum.mul_left _)
    (fun _ _ ↦ le_rfl)
    (fun R ↦ ⟨max R 1, fun r hr ↦ by
      by_cases hr1 : r ≤ 1
      · exact hr1.trans (le_max_right R 1)
      · exact (show r ≤ r ^ 2 by nlinarith).trans (hr.trans (le_max_left R 1))⟩)
  filter_upwards [hbdd] with ω ⟨hlim, _, hrange⟩
  exact ⟨hlim, hrange⟩

/-- **Uniform `L²` iterate boundedness for non-square-summable stepsizes.**
Under `μ_m`-strongly monotone drift (`0 < μ_m`) with linear growth `‖F v‖ ≤ L * ‖v - xStar‖`,
for **any** bounded nonnegative stepsize sequence `0 ≤ η n ≤ c` (including constant stepsizes
where `∑ η n² = ∞`) satisfying `2 * c * (L² + B) ≤ μ_m`, the mean-square iterates remain
uniformly bounded:
`∫ ‖x n - xStar‖² ∂μ ≤ max (∫ ‖x 0 - xStar‖² ∂μ) (2 * A * c / μ_m)` for all `n : ℕ`.
This differs from [kushner2003] Chapter 5 by giving an explicit non-asymptotic uniform `L²`
envelope in an arbitrary complete real Hilbert space. -/
@[main_result, cite kushner2003 "Chapter 5, stability and boundedness" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Uniform L² bound max(E‖x₀-x*‖², 2Ac/μ) for any bounded steps 0 ≤ η ≤ c")]
theorem sgd_l2_bounded_of_bounded_steps [CompleteSpace E] [IsProbabilityMeasure μ]
    {F : E → E} {xStar : E} {μ_m L A B c : ℝ} {η : ℕ → ℝ} {x ξ : ℕ → Ω → E}
    (hμ : 0 < μ_m) (hmono : ∀ v, μ_m * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hlip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hη : ∀ n, 0 ≤ η n) (hη_le : ∀ n, η n ≤ c) (hc_nn : 0 ≤ c)
    (hstep_cond : 2 * c * (L ^ 2 + B) ≤ μ_m)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ)
    (hupdate : ∀ n ω, x (n + 1) ω = x n ω - η n • (F (x n ω) + ξ n ω))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω - xStar‖ ^ 2) :
    ∀ n, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ ≤
      max (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) (2 * A * c / μ_m) := by
  by_cases hsub : Subsingleton E
  · intro n
    have h0 : ∀ ω, ‖x n ω - xStar‖ ^ 2 = 0 := fun ω ↦ by
      rw [Subsingleton.elim (x n ω) xStar, sub_self, norm_zero, zero_pow two_ne_zero]
    simp_rw [h0]; simp only [integral_zero]
    exact le_max_of_le_right (by positivity)
  have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hμL : μ_m ≤ L := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hm := hmono (xStar + e)
    have hl := hlip (xStar + e)
    simp only [add_sub_cancel_left] at hm hl
    exact le_of_mul_le_mul_right
      (by nlinarith [real_inner_le_norm (F (xStar + e)) e, norm_nonneg e] :
        μ_m * ‖e‖ ^ 2 ≤ L * ‖e‖ ^ 2)
      (sq_pos_of_pos (norm_pos_iff.mpr he))
  have hL_nn : 0 ≤ L := hμ.le.trans hμL
  have hμ2 : μ_m ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hμ.le hL_nn).mpr hμL
  have h2c : 2 * c * μ_m ≤ 1 := by nlinarith [hstep_cond, hB, hc_nn, hμ]
  have hL2 : ∀ n, MemLp (x n) 2 μ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      exact memLp_two_of_eq_sub_smul hlip
        ((hx (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable (hupdate n) ih (hξ n)
  let M := max (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) (2 * A * c / μ_m)
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hce := condExp_norm_sub_sq_le_of_eq_sub_smul (ℱ.le n) (hη n) hmono hlip (hx n)
      (hL2 n) (hξ n) ((hL2 (n + 1)).sub (memLp_const xStar)).norm.integrable_sq (hupdate n)
      (hmean n) (hvar n)
    have hcoeff : 1 - 2 * μ_m * η n + 2 * (L ^ 2 + B) * η n ^ 2 ≤ 1 - μ_m * η n := by
      have h1 : 2 * η n * (L ^ 2 + B) ≤ μ_m := by
        have hLB : 0 ≤ L ^ 2 + B := by positivity
        nlinarith [hη_le n, hstep_cond]
      nlinarith [hη n, h1]
    have hrate_nn : 0 ≤ 1 - μ_m * η n := by nlinarith [hη_le n, hη n, hμ, h2c]
    have hint_n : Integrable (fun ω ↦ ‖x n ω - xStar‖ ^ 2) μ :=
      ((hL2 n).sub (memLp_const xStar)).norm.integrable_sq
    have hint_n1 : Integrable (fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2) μ :=
      ((hL2 (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
    have hint_rhs : Integrable
        (fun ω ↦ (1 - μ_m * η n) * ‖x n ω - xStar‖ ^ 2 + 2 * A * η n ^ 2) μ :=
      (hint_n.const_mul _).add (integrable_const _)
    have hce_lin : μ[fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ (1 - μ_m * η n) * ‖x n ω - xStar‖ ^ 2 + 2 * A * η n ^ 2 := by
      filter_upwards [hce] with ω hω
      nlinarith [hω, hcoeff, sq_nonneg ‖x n ω - xStar‖]
    have htow : ∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ ≤
        ∫ ω, ((1 - μ_m * η n) * ‖x n ω - xStar‖ ^ 2 + 2 * A * η n ^ 2) ∂μ := by
      rw [← integral_condExp (ℱ.le n)]
      exact integral_mono_ae integrable_condExp hint_rhs hce_lin
    rw [integral_add (hint_n.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at htow
    have h2 : 2 * A * η n ^ 2 ≤ η n * (2 * A * c) := by
      have h1 := mul_le_mul_of_nonneg_left (hη_le n)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) (hη n))
      linarith
    have hM_ge : 2 * A * c ≤ μ_m * M :=
      (div_le_iff₀' hμ).mp (le_max_right _ _)
    calc ∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ
        ≤ (1 - μ_m * η n) * ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ + 2 * A * η n ^ 2 := htow
      _ ≤ (1 - μ_m * η n) * M + η n * (2 * A * c) := by
          linarith [mul_le_mul_of_nonneg_left ih hrate_nn, h2]
      _ ≤ (1 - μ_m * η n) * M + η n * (μ_m * M) := by
          linarith [mul_le_mul_of_nonneg_left hM_ge (hη n)]
      _ = M := by ring

/-- **Almost-sure boundedness for non-`ℓ²` stepsizes under bounded noise.**
Under `μ_m`-strongly monotone drift (`0 < μ_m`) with linear growth `‖F v‖ ≤ L * ‖v - xStar‖`
and almost-surely bounded noise `‖ξ n ω‖ ≤ M_ξ` (no zero-mean or `∑ η n² < ∞` requirement!),
for **any** bounded stepsize sequence `0 ≤ η n ≤ c` satisfying `c * L ^ 2 ≤ μ_m`, the iterates
remain uniformly bounded almost surely:
`‖x n ω - xStar‖ ≤ max ‖x 0 ω - xStar‖ ((1 + c * L) * (2 * M_ξ / μ_m) + c * M_ξ)`.
This differs from [kushner2003] Chapter 5 by giving a sharp deterministic absorbing-ball bound
for arbitrary non-square-summable (including constant) stepsizes on real Hilbert spaces. -/
@[main_result, cite kushner2003 "Chapter 5, stability and boundedness" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Uniform almost-sure absorbing ball under bounded noise for any 0 ≤ η ≤ c")]
theorem sgd_almost_sure_bounded_of_bounded_noise_non_l2
    {F : E → E} {xStar : E} {μ_m L M_ξ c : ℝ} {η : ℕ → ℝ} {x ξ : ℕ → Ω → E}
    (hμ : 0 < μ_m) (hL : 0 ≤ L) (hM : 0 ≤ M_ξ) (hc : 0 ≤ c)
    (hmono : ∀ v, μ_m * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hlip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hη : ∀ n, 0 ≤ η n) (hη_le : ∀ n, η n ≤ c)
    (hstep_dom : c * L ^ 2 ≤ μ_m)
    (hupdate : ∀ n ω, x (n + 1) ω = x n ω - η n • (F (x n ω) + ξ n ω))
    (hξ_bd : ∀ n, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ M_ξ) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  by_cases hsub : Subsingleton E
  · refine ae_of_all _ fun ω ↦ ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hz : x n ω = 0 := Subsingleton.elim _ _
    simp [hz]
  have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hcμ : c * μ_m ≤ 1 := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hm := hmono (xStar + e)
    have hl := hlip (xStar + e)
    simp only [add_sub_cancel_left] at hm hl
    have hμL : μ_m ≤ L := le_of_mul_le_mul_right
      (by nlinarith [real_inner_le_norm (F (xStar + e)) e, norm_nonneg e] :
        μ_m * ‖e‖ ^ 2 ≤ L * ‖e‖ ^ 2)
      (sq_pos_of_pos (norm_pos_iff.mpr he))
    have hμ2 : μ_m ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hμ.le hL).mpr hμL
    nlinarith [hstep_dom, hc, hμ]
  have hall : ∀ᵐ ω ∂μ, ∀ n, ‖ξ n ω‖ ≤ M_ξ := ae_all_iff.mpr hξ_bd
  filter_upwards [hall] with ω hω
  let R₀ := max ‖x 0 ω - xStar‖ ((1 + c * L) * (2 * M_ξ / μ_m) + c * M_ξ)
  have hbound : ∀ n, ‖x n ω - xStar‖ ≤ R₀ := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have hdiff : x (n + 1) ω - xStar = (x n ω - xStar - η n • F (x n ω)) - η n • ξ n ω := by
        rw [hupdate n ω, smul_add]; abel
      have htri : ‖x (n + 1) ω - xStar‖ ≤
          ‖x n ω - xStar - η n • F (x n ω)‖ + η n * M_ξ := by
        calc ‖x (n + 1) ω - xStar‖
            = ‖(x n ω - xStar - η n • F (x n ω)) - η n • ξ n ω‖ := by rw [hdiff]
          _ ≤ ‖x n ω - xStar - η n • F (x n ω)‖ + ‖η n • ξ n ω‖ := norm_sub_le _ _
          _ = ‖x n ω - xStar - η n • F (x n ω)‖ + η n * ‖ξ n ω‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hη n)]
          _ ≤ ‖x n ω - xStar - η n • F (x n ω)‖ + η n * M_ξ := by
              linarith [mul_le_mul_of_nonneg_left (hω n) (hη n)]
      by_cases hbig : 2 * M_ξ / μ_m ≤ ‖x n ω - xStar‖
      · have hsq : ‖x n ω - xStar - η n • F (x n ω)‖ ^ 2 ≤
            (1 - η n * μ_m / 2) ^ 2 * ‖x n ω - xStar‖ ^ 2 := by
          have hexp : ‖x n ω - xStar - η n • F (x n ω)‖ ^ 2 =
              ‖x n ω - xStar‖ ^ 2 - 2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ +
                η n ^ 2 * ‖F (x n ω)‖ ^ 2 := by
            rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
              Real.norm_of_nonneg (hη n), mul_pow]; ring
          have hF2 : ‖F (x n ω)‖ ^ 2 ≤ L ^ 2 * ‖x n ω - xStar‖ ^ 2 := by
            have h1 := (sq_le_sq₀ (norm_nonneg (F (x n ω)))
              (mul_nonneg hL (norm_nonneg (x n ω - xStar)))).mpr (hlip (x n ω))
            rwa [mul_pow] at h1
          have hc1 : 1 - 2 * η n * μ_m + η n ^ 2 * L ^ 2 ≤ (1 - η n * μ_m / 2) ^ 2 := by
            have hL_le : η n * L ^ 2 ≤ μ_m :=
              (mul_le_mul_of_nonneg_right (hη_le n) (sq_nonneg L)).trans hstep_dom
            have hηL : η n ^ 2 * L ^ 2 ≤ η n * μ_m := by
              simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_left hL_le (hη n)
            nlinarith [sq_nonneg (η n * μ_m)]
          have hle1 : ‖x n ω - xStar - η n • F (x n ω)‖ ^ 2 ≤
              (1 - 2 * η n * μ_m + η n ^ 2 * L ^ 2) * ‖x n ω - xStar‖ ^ 2 := by
            rw [hexp]
            have h1 := mul_le_mul_of_nonneg_left (hmono (x n ω))
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hη n))
            have h2 := mul_le_mul_of_nonneg_left hF2 (sq_nonneg (η n))
            linarith
          exact hle1.trans (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
        have h1_nn : 0 ≤ 1 - η n * μ_m / 2 := by nlinarith [hη_le n, hη n, hμ, hcμ]
        have hdet : ‖x n ω - xStar - η n • F (x n ω)‖ ≤
            (1 - η n * μ_m / 2) * ‖x n ω - xStar‖ :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1_nn (norm_nonneg _))).mp
            (by rwa [mul_pow])
        have hM_le : M_ξ ≤ (μ_m / 2) * ‖x n ω - xStar‖ := by
          have := (div_le_iff₀' hμ).mp hbig; linarith
        calc ‖x (n + 1) ω - xStar‖
            ≤ (1 - η n * μ_m / 2) * ‖x n ω - xStar‖ + η n * M_ξ := by linarith
          _ ≤ ‖x n ω - xStar‖ := by
              nlinarith [mul_le_mul_of_nonneg_left hM_le (hη n)]
          _ ≤ R₀ := ih
      · have hsmall : ‖x n ω - xStar‖ ≤ 2 * M_ξ / μ_m := (lt_of_not_ge hbig).le
        have hdet : ‖x n ω - xStar - η n • F (x n ω)‖ ≤ (1 + c * L) * (2 * M_ξ / μ_m) := by
          calc ‖x n ω - xStar - η n • F (x n ω)‖
              ≤ ‖x n ω - xStar‖ + η n * ‖F (x n ω)‖ := by
                have := norm_sub_le (x n ω - xStar) (η n • F (x n ω))
                rwa [norm_smul, Real.norm_of_nonneg (hη n)] at this
            _ ≤ ‖x n ω - xStar‖ + η n * (L * ‖x n ω - xStar‖) := by
                linarith [mul_le_mul_of_nonneg_left (hlip (x n ω)) (hη n)]
            _ = (1 + η n * L) * ‖x n ω - xStar‖ := by ring
            _ ≤ (1 + c * L) * (2 * M_ξ / μ_m) :=
                mul_le_mul (by nlinarith [hη_le n, hL]) hsmall (norm_nonneg _) (by positivity)
        calc ‖x (n + 1) ω - xStar‖
            ≤ (1 + c * L) * (2 * M_ξ / μ_m) + c * M_ξ := by
              linarith [htri, hdet, mul_le_mul_of_nonneg_right (hη_le n) hM]
          _ ≤ R₀ := le_max_right _ _
  refine ⟨R₀ + ‖xStar‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc ‖x n ω‖ = ‖(x n ω - xStar) + xStar‖ := by congr 1; abel
    _ ≤ ‖x n ω - xStar‖ + ‖xStar‖ := norm_add_le _ _
    _ ≤ R₀ + ‖xStar‖ := by linarith [hbound n]

/-! ### 2. Projected stochastic approximation boundedness -/

/-- **Almost-sure boundedness of projected stochastic approximation.**
Let `C ⊆ E` be a nonempty closed convex set (possibly **unbounded**) in a complete real Hilbert
space `E`, with metric projection `P_C = metricProjection C`. For the projected recursion
`x (n + 1) = P_C (x n - η n • (F (x n) + ξ n))` with `xStar ∈ C`, one-point variational inequality
`0 ≤ ⟪F v, v - xStar⟫` on `C`, linear growth `‖F v‖ ≤ L * ‖v - xStar‖`, square-summable stepsizes
`∑ η n² < ∞`, and conditionally centered noise `μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - xStar‖²`,
the squared distance `‖x n - xStar‖²` converges almost surely to a finite limit and the iterates
remain almost surely bounded. This differs from [kushner2003] Chapter 5 by allowing unbounded
closed convex constraint sets in arbitrary real Hilbert spaces. -/
@[main_result,
  cite kushner2003 "Chapter 5, projected stochastic approximation" (relation := adapted),
  convergence (problem := minty) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness and distance convergence for projected SA")]
theorem projectedSGD_almost_sure_bounded_of_monotone_drift [CompleteSpace E] [IsFiniteMeasure μ]
    {C : Set E} (hne : C.Nonempty) (hC : IsClosed C) (hconv : Convex ℝ C)
    {F : E → E} {xStar : E} (hxStar : xStar ∈ C) {L A B : ℝ} {η : ℕ → ℝ} {x ξ : ℕ → Ω → E}
    (hmono : ∀ v, 0 ≤ ⟪F v, v - xStar⟫_ℝ) (hlip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hFc : Continuous F)
    (hη : ∀ n, 0 ≤ η n) (hη2 : Summable fun n ↦ η n ^ 2)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ)
    (hupdate : ∀ n ω, x (n + 1) ω = metricProjection C (x n ω - η n • (F (x n ω) + ξ n ω)))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω - xStar‖ ^ 2) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ ‖x n ω - xStar‖ ^ 2) atTop (𝓝 l)) ∧
      BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  have hP : IsMetricProjection C (metricProjection C) :=
    isMetricProjection_metricProjection hne hC.isComplete hconv
  let y : ℕ → Ω → E := fun n ω ↦ x n ω - η n • (F (x n ω) + ξ n ω)
  have hL2 : ∀ n, MemLp (x n) 2 μ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      have hym : AEStronglyMeasurable (y n) μ :=
        ((hx n).mono (ℱ.le n)).aestronglyMeasurable.sub
          (((hFc.comp_stronglyMeasurable ((hx n).mono (ℱ.le n))).aestronglyMeasurable.add
            (hξ n).aestronglyMeasurable).const_smul (η n))
      have hy_lp : MemLp (y n) 2 μ :=
        memLp_two_of_eq_sub_smul hlip hym (fun _ ↦ rfl) ih (hξ n)
      refine ((hy_lp.sub (memLp_const xStar)).norm.add (memLp_const ‖xStar‖)).of_le
        ((hx (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hproj : ‖x (n + 1) ω - xStar‖ ≤ ‖y n ω - xStar‖ := by
        rw [hupdate n ω]
        calc ‖metricProjection C (y n ω) - xStar‖
            = ‖metricProjection C (y n ω) - metricProjection C xStar‖ := by
              rw [hP.apply_of_mem hxStar]
          _ ≤ ‖y n ω - xStar‖ := hP.norm_sub_le (y n ω) xStar
      change ‖x (n + 1) ω‖ ≤ ‖‖y n ω - xStar‖ + ‖xStar‖‖
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc ‖x (n + 1) ω‖ = ‖(x (n + 1) ω - xStar) + xStar‖ := by congr 1; abel
        _ ≤ ‖x (n + 1) ω - xStar‖ + ‖xStar‖ := norm_add_le _ _
        _ ≤ ‖y n ω - xStar‖ + ‖xStar‖ := by linarith
  have hmono' (v : E) : 0 * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ := by
    rw [zero_mul]; exact hmono v
  have hstep (n : ℕ) : μ[fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ (1 + 2 * (L ^ 2 + B) * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 +
        2 * A * η n ^ 2 - 0 := by
    have hpt : (fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2) ≤ᵐ[μ] fun ω ↦ ‖y n ω - xStar‖ ^ 2 :=
      ae_of_all _ fun ω ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
        rw [hupdate n ω]
        calc ‖metricProjection C (y n ω) - xStar‖
            = ‖metricProjection C (y n ω) - metricProjection C xStar‖ := by
              rw [hP.apply_of_mem hxStar]
          _ ≤ ‖y n ω - xStar‖ := hP.norm_sub_le (y n ω) xStar
    have hiy : MemLp (y n) 2 μ := by
      have hm : AEStronglyMeasurable (y n) μ :=
        (((hx n).mono (ℱ.le n)).aestronglyMeasurable.sub
          ((((hFc.comp_stronglyMeasurable ((hx n).mono (ℱ.le n))).aestronglyMeasurable).add
            (hξ n).aestronglyMeasurable).const_smul (η n)))
      exact memLp_two_of_eq_sub_smul hlip hm (fun _ ↦ rfl) (hL2 n) (hξ n)
    have hce_mono := condExp_mono (m := ℱ n)
      ((hL2 (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
      ((hiy.sub (memLp_const xStar)).norm.integrable_sq) hpt
    have hce_y := condExp_norm_sub_sq_le_of_eq_sub_smul (ℱ.le n) (hη n) hmono' hlip (hx n)
      (hL2 n) (hξ n) ((hiy.sub (memLp_const xStar)).norm.integrable_sq) (fun _ ↦ rfl)
      (hmean n) (hvar n)
    filter_upwards [hce_mono, hce_y] with ω hm hy
    have hm' : μ[fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2 | ℱ n] ω ≤
        μ[fun ω ↦ ‖y n ω - xStar‖ ^ 2 | ℱ n] ω := hm
    have hy' : μ[fun ω ↦ ‖y n ω - xStar‖ ^ 2 | ℱ n] ω ≤
        (1 + 2 * (L ^ 2 + B) * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 + 2 * A * η n ^ 2 -
          2 * 0 * η n * ‖x n ω - xStar‖ ^ 2 := hy
    linarith
  have hbdd := sgd_almost_sure_bounded_of_lyapunov_supermartingale (ℱ := ℱ)
    (V := fun n ω ↦ ‖x n ω - xStar‖ ^ 2)
    (a := fun n _ ↦ 2 * (L ^ 2 + B) * η n ^ 2)
    (b := fun n _ ↦ 2 * A * η n ^ 2)
    (c := fun _ _ ↦ 0)
    (x := x) (p := xStar) (φ := fun r ↦ r ^ 2)
    (fun n ↦ (((hx n).sub stronglyMeasurable_const).norm).pow 2)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun n ω ↦ sq_nonneg _)
    (fun n _ ↦ by positivity)
    (fun n _ ↦ by positivity)
    (fun _ _ ↦ le_rfl)
    (fun n ↦ ((hL2 n).sub (memLp_const xStar)).norm.integrable_sq)
    hstep
    (ae_of_all _ fun _ ↦ hη2.mul_left _)
    (ae_of_all _ fun _ ↦ hη2.mul_left _)
    (fun _ _ ↦ le_rfl)
    (fun R ↦ ⟨max R 1, fun r hr ↦ by
      by_cases hr1 : r ≤ 1
      · exact hr1.trans (le_max_right R 1)
      · exact (show r ≤ r ^ 2 by nlinarith).trans (hr.trans (le_max_left R 1))⟩)
  filter_upwards [hbdd] with ω ⟨hlim, _, hrange⟩
  exact ⟨hlim, hrange⟩

/-! ### 3. Heavy-tailed `L^p` (`p ∈ (1, 2]`) iterate boundedness -/

/-- **Hilbert-space `p`-power smoothness inequality (`1 < p ≤ 2`).**
For any real inner-product space `E`, any `p ∈ (1, 2]`, and all `u, v : E`,
`‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫ + 9 * ‖v‖ ^ p`
(with the convention `0 ^ (p - 2) = 0`, where the linear term vanishes at `u = 0`).
This is the Hilbert-space engine behind Von Bahr–Esseen / heavy-tailed `L^p` stochastic
approximation boundedness without finite variance. -/
@[folklore, nolint taxonomy]
theorem hilbert_norm_add_rpow_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (u v : E) :
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ + 9 * ‖v‖ ^ p := by
  have hp0 : 0 < p := by linarith
  by_cases hlarge : ‖u‖ ≤ 2 * ‖v‖
  · have hadd : ‖u + v‖ ≤ 3 * ‖v‖ := by linarith [norm_add_le u v]
    have hpow1 : ‖u + v‖ ^ p ≤ 9 * ‖v‖ ^ p := by
      calc ‖u + v‖ ^ p ≤ (3 * ‖v‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hadd hp0.le
        _ = (3 : ℝ) ^ p * ‖v‖ ^ p := Real.mul_rpow (by norm_num) (norm_nonneg _)
        _ ≤ (3 : ℝ) ^ (2 : ℝ) * ‖v‖ ^ p :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = 9 * ‖v‖ ^ p := by norm_num
    by_cases hu0 : u = 0
    · subst hu0; simp only [zero_add, norm_zero, inner_zero_left, mul_zero,
        Real.zero_rpow hp0.ne', add_zero]
      have : (1 : ℝ) ≤ 9 := by norm_num
      nlinarith [Real.rpow_nonneg (norm_nonneg v) p]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hlin : -p * ‖u‖ ^ (p - 1) * ‖v‖ ≤ p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ := by
        have hcs : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := by
          have := neg_le_of_abs_le (abs_real_inner_le_norm u v); linarith
        have hnn_c : 0 ≤ p * ‖u‖ ^ (p - 2) := mul_nonneg hp0.le (Real.rpow_nonneg hun.le (p - 2))
        have hmul := mul_le_mul_of_nonneg_left hcs hnn_c
        have hrp : ‖u‖ ^ (p - 2) * ‖u‖ = ‖u‖ ^ (p - 1) := by
          rw [← Real.rpow_add_one hun.ne']; congr 1; ring
        have heq : p * ‖u‖ ^ (p - 2) * (-(‖u‖ * ‖v‖)) = -p * ‖u‖ ^ (p - 1) * ‖v‖ := by
          calc p * ‖u‖ ^ (p - 2) * (-(‖u‖ * ‖v‖))
              = -p * (‖u‖ ^ (p - 2) * ‖u‖) * ‖v‖ := by ring
            _ = -p * ‖u‖ ^ (p - 1) * ‖v‖ := by rw [hrp]
        linarith
      have hmax : (‖u‖ + ‖v‖) ^ p - ‖u‖ ^ p + p * ‖u‖ ^ (p - 1) * ‖v‖ ≤ 9 * ‖v‖ ^ p := by
        by_cases hv0 : ‖v‖ = 0
        · rw [hv0, mul_zero] at hlarge
          exact absurd (le_antisymm hlarge hun.le) hun.ne'
        · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
          set t := ‖u‖ / ‖v‖
          have ht0 : 0 ≤ t := div_nonneg hun.le hv_pos.le
          have ht2 : t ≤ 2 := (div_le_iff₀ hv_pos).mpr hlarge
          have hfact : (‖u‖ + ‖v‖) ^ p - ‖u‖ ^ p + p * ‖u‖ ^ (p - 1) * ‖v‖ =
              ((t + 1) ^ p - t ^ p + p * t ^ (p - 1)) * ‖v‖ ^ p := by
            have hu_eq : ‖u‖ = t * ‖v‖ := (div_mul_cancel₀ _ hv_pos.ne').symm
            rw [hu_eq, show t * ‖v‖ + ‖v‖ = (t + 1) * ‖v‖ by ring,
              Real.mul_rpow (by linarith) hv_pos.le, Real.mul_rpow ht0 hv_pos.le,
              Real.mul_rpow ht0 hv_pos.le]
            have hrp : ‖v‖ ^ (p - 1) * ‖v‖ = ‖v‖ ^ p := by
              rw [← Real.rpow_add_one hv_pos.ne']; congr 1; ring
            calc (t + 1) ^ p * ‖v‖ ^ p - t ^ p * ‖v‖ ^ p + p * (t ^ (p - 1) * ‖v‖ ^ (p - 1)) * ‖v‖
                = (t + 1) ^ p * ‖v‖ ^ p - t ^ p * ‖v‖ ^ p +
                    p * t ^ (p - 1) * (‖v‖ ^ (p - 1) * ‖v‖) := by ring
              _ = ((t + 1) ^ p - t ^ p + p * t ^ (p - 1)) * ‖v‖ ^ p := by rw [hrp]; ring
          rw [hfact]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv_pos.le _)
          have hdiff_le : (t + 1) ^ p - t ^ p ≤ (3 : ℝ) ^ p - (2 : ℝ) ^ p := by
            have hmono : MonotoneOn (fun s : ℝ ↦ (s + 1) ^ p - s ^ p) (Icc 0 2) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) ?_ ?_ ?_
              · exact fun s _ ↦ (((continuous_id.add continuous_const).rpow_const
                  (fun _ ↦ Or.inr hp0.le)).sub
                  (continuous_id.rpow_const
                    (fun _ ↦ Or.inr hp0.le))).continuousAt.continuousWithinAt
              · intro s hs
                have hs0 : 0 < s :=
                  (interior_Icc (a := (0 : ℝ)) (b := 2) ▸ hs).1
                have hd1 := ((hasDerivAt_id' s).add_const (1 : ℝ)).rpow_const (p := p)
                  (Or.inl (by linarith))
                have hd2 := (hasDerivAt_id' s).rpow_const (p := p) (Or.inl hs0.ne')
                exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
              · intro s hs
                have hs0 : 0 < s :=
                  (interior_Icc (a := (0 : ℝ)) (b := 2) ▸ hs).1
                have hd1 := ((hasDerivAt_id' s).add_const (1 : ℝ)).rpow_const (p := p)
                  (Or.inl (by linarith))
                have hd2 := (hasDerivAt_id' s).rpow_const (p := p) (Or.inl hs0.ne')
                have hder := (hd1.sub hd2).deriv
                change deriv (fun s : ℝ ↦ (s + 1) ^ p - s ^ p) s = _ at hder
                rw [hder]
                have hle_p : s ^ (p - 1) ≤ (s + 1) ^ (p - 1) :=
                  Real.rpow_le_rpow hs0.le (by linarith) (by linarith)
                simp only [one_mul]
                linarith [mul_le_mul_of_nonneg_left hle_p hp0.le]
            have := hmono ⟨ht0, ht2⟩ ⟨by norm_num, le_rfl⟩ ht2
            norm_num at this; linarith [this]
          have hterm_le : p * t ^ (p - 1) ≤ p * (2 : ℝ) ^ (p - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht2 (by linarith)) hp0.le
          have h3_le : (3 : ℝ) ^ p ≤ 9 := by
            calc (3 : ℝ) ^ p ≤ (3 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
              _ = 9 := by norm_num
          have h2_diff : p * (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p := by
            have : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
              rw [show (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) by
                norm_num, ← Real.rpow_add (by norm_num)]; congr 1; ring
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 1)]
          linarith
      have htri_p : ‖u + v‖ ^ p ≤ (‖u‖ + ‖v‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le u v) hp0.le
      linarith
  · -- Small perturbation regime: 2 * ‖v‖ < ‖u‖, so ‖u + s • v‖ ≥ ‖u‖ / 2 > 0 for all s ∈ [0, 1]
    have hsmall : 2 * ‖v‖ < ‖u‖ := lt_of_not_ge hlarge
    have hu_pos : 0 < ‖u‖ := by linarith [norm_nonneg v]
    let g : ℝ → ℝ := fun s ↦ ‖u + s • v‖ ^ p
    let g' : ℝ → ℝ := fun s ↦ p * ‖u + s • v‖ ^ (p - 2) * ⟪u + s • v, v⟫_ℝ
    have hnorm_pos : ∀ s ∈ Icc (0 : ℝ) 1, ‖u‖ / 2 ≤ ‖u + s • v‖ := fun s hs ↦ by
      have h1 : ‖u‖ ≤ ‖u + s • v‖ + ‖s • v‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (u + s • v) (s • v)
      have h2 : ‖s • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2
      linarith
    have hsq_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ ‖u + τ • v‖ ^ 2) (2 * ⟪u + s • v, v⟫_ℝ) s :=
      fun s ↦ by
        have heq : (fun τ : ℝ ↦ ‖u + τ • v‖ ^ 2) =
            fun τ ↦ ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ * τ + ‖v‖ ^ 2 * τ ^ 2 := by
          ext τ; rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]; ring
        rw [heq]
        have h1 := ((hasDerivAt_id s).const_mul (2 * ⟪u, v⟫_ℝ)).const_add (‖u‖ ^ 2)
        have h2 := (hasDerivAt_pow 2 s).const_mul (‖v‖ ^ 2)
        have hadd := h1.add h2
        have hfun : (fun τ : ℝ ↦ ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ * τ + ‖v‖ ^ 2 * τ ^ 2) =
            ((fun x ↦ ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ * id x) + fun y ↦ ‖v‖ ^ 2 * y ^ 2) := rfl
        rw [hfun]
        convert hadd using 1
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
      have hpos : 0 < ‖u + s • v‖ ^ 2 :=
        sq_pos_of_pos (lt_of_lt_of_le (by positivity) (hnorm_pos s hs))
      have heq : g = fun τ ↦ (‖u + τ • v‖ ^ 2) ^ (p / 2) := by
        ext τ; dsimp [g]; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      rw [heq]
      have hd := (hsq_deriv s).rpow_const (p := p / 2) (Or.inl hpos.ne')
      convert hd using 1
      dsimp [g']
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : (2 : ℕ) * (p / 2 - 1) = p - 2 := by push_cast; ring
      rw [hexp]; ring
    have hupper_deriv : ∀ s ∈ Icc (0 : ℝ) 1, g' s ≤ g' 0 + p * ‖v‖ ^ p * s := by
      intro s hs
      have hlip : g' s - g' 0 ≤ p * ‖v‖ ^ p * s := by
        let h : ℝ → ℝ := fun τ ↦ g' 0 + p * ‖v‖ ^ p * τ - g' τ
        have hder_g' : ∀ τ ∈ Icc (0 : ℝ) 1,
            HasDerivAt g' (p * ‖u + τ • v‖ ^ (p - 2) * ‖v‖ ^ 2 +
              p * (p - 2) * ‖u + τ • v‖ ^ (p - 4) * ⟪u + τ • v, v⟫_ℝ ^ 2) τ := fun τ hτ ↦ by
          have hpos_sq : 0 < ‖u + τ • v‖ ^ 2 :=
            sq_pos_of_pos (lt_of_lt_of_le (by positivity) (hnorm_pos τ hτ))
          have hd_pow : HasDerivAt (fun r : ℝ ↦ (‖u + r • v‖ ^ 2) ^ ((p - 2) / 2))
              ((p - 2) * ‖u + τ • v‖ ^ (p - 4) * ⟪u + τ • v, v⟫_ℝ) τ := by
            have h0 := (hsq_deriv τ).rpow_const (p := (p - 2) / 2) (Or.inl hpos_sq.ne')
            convert h0 using 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
            have hexp : (2 : ℕ) * ((p - 2) / 2 - 1) = p - 4 := by push_cast; ring
            rw [hexp]; ring
          have hd_in : HasDerivAt (fun r : ℝ ↦ ⟪u + r • v, v⟫_ℝ) (‖v‖ ^ 2) τ := by
            have heq : (fun r : ℝ ↦ ⟪u + r • v, v⟫_ℝ) = fun r ↦ ⟪u, v⟫_ℝ + r * ‖v‖ ^ 2 := by
              ext r; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
            rw [heq]; simpa using ((hasDerivAt_id τ).mul_const (‖v‖ ^ 2)).const_add ⟪u, v⟫_ℝ
          have hprod := (hd_pow.mul hd_in).const_mul p
          have hgeq : g' = fun r ↦ p * ((‖u + r • v‖ ^ 2) ^ ((p - 2) / 2) * ⟪u + r • v, v⟫_ℝ) := by
            ext r; dsimp [g']; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
            have hexp : (2 : ℕ) * ((p - 2) / 2) = p - 2 := by push_cast; ring
            rw [hexp]; ring
          rw [hgeq]
          convert hprod using 1
          rw [← Real.rpow_natCast ‖u + τ • v‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          have hexp : (2 : ℕ) * ((p - 2) / 2) = p - 2 := by push_cast; ring
          rw [hexp]; ring
        have hmono : MonotoneOn h (Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun τ hτ ↦ (((hasDerivAt_id τ).const_mul _).const_add _ |>.sub (hder_g' τ hτ))
              |>.continuousAt.continuousWithinAt)
            (fun τ hτ ↦ (((hasDerivAt_id τ).const_mul _).const_add _
              |>.sub (hder_g' τ (interior_subset hτ))).differentiableAt.differentiableWithinAt)
            fun τ hτ ↦ ?_
          have hτI := interior_subset hτ
          have hdd := (((hasDerivAt_id' τ).const_mul (p * ‖v‖ ^ p)).const_add (g' 0)).sub
            (hder_g' τ hτI)
          have hder := hdd.deriv
          change deriv h τ = _ at hder
          rw [hder, mul_one]
          have hsec_nonpos : p * (p - 2) * ‖u + τ • v‖ ^ (p - 4) * ⟪u + τ • v, v⟫_ℝ ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp0.le (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _))
              (sq_nonneg _)
          have hbd_v : ‖u + τ • v‖ ^ (p - 2) * ‖v‖ ^ 2 ≤ ‖v‖ ^ p := by
            by_cases hv0 : ‖v‖ = 0
            · simp [hv0, Real.zero_rpow hp0.ne']
            · have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
              have hge : ‖v‖ ≤ ‖u + τ • v‖ := by linarith [hnorm_pos τ hτI, hsmall]
              have hle : ‖u + τ • v‖ ^ (p - 2) ≤ ‖v‖ ^ (p - 2) :=
                Real.rpow_le_rpow_of_nonpos hvp hge (by linarith)
              calc ‖u + τ • v‖ ^ (p - 2) * ‖v‖ ^ 2
                  ≤ ‖v‖ ^ (p - 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
                _ = ‖v‖ ^ p := by
                    rw [← Real.rpow_natCast, ← Real.rpow_add hvp]; congr 1; push_cast; ring
          have := mul_le_mul_of_nonneg_left hbd_v hp0.le
          linarith
        have h0s := hmono (left_mem_Icc.mpr zero_le_one) hs hs.1
        dsimp [h] at h0s; linarith
      linarith
    have hphi_mono : MonotoneOn (fun s : ℝ ↦ g 0 + g' 0 * s + (p / 2) * ‖v‖ ^ p * s ^ 2 - g s)
        (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · intro s hs
        have h1 := ((hasDerivAt_id s).const_mul (g' 0)).const_add (g 0)
        have h2 := (hasDerivAt_pow 2 s).const_mul ((p / 2) * ‖v‖ ^ p)
        exact ((h1.add h2).sub (hg_deriv s hs)).continuousAt.continuousWithinAt
      · intro s hs
        have h1 := ((hasDerivAt_id s).const_mul (g' 0)).const_add (g 0)
        have h2 := (hasDerivAt_pow 2 s).const_mul ((p / 2) * ‖v‖ ^ p)
        exact ((h1.add h2).sub (hg_deriv s (interior_subset hs))).differentiableAt
          |>.differentiableWithinAt
      · intro s hs
        have hsI := interior_subset hs
        have h1 := ((hasDerivAt_id' s).const_mul (g' 0)).const_add (g 0)
        have h2 := (hasDerivAt_pow 2 s).const_mul ((p / 2) * ‖v‖ ^ p)
        have hder := ((h1.add h2).sub (hg_deriv s hsI)).deriv
        change deriv (fun s : ℝ ↦ g 0 + g' 0 * s + (p / 2) * ‖v‖ ^ p * s ^ 2 - g s) s = _ at hder
        rw [hder]
        have := hupper_deriv s hsI
        have hring : (p / 2) * ‖v‖ ^ p * (↑2 * s ^ (2 - 1)) = p * ‖v‖ ^ p * s := by push_cast; ring
        have hring1 : g' 0 * 1 = g' 0 := mul_one _
        linarith
    have h01 := hphi_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp [g, g'] at h01
    simp only [zero_smul, add_zero, one_smul, mul_zero, mul_one, sq, add_zero] at h01
    have h9 : p / 2 ≤ 9 := by linarith
    nlinarith [h01, h9, Real.rpow_nonneg (norm_nonneg v) p]

/-- **Almost-sure iterate boundedness under heavy-tailed `L^p` noise (`1 < p ≤ 2`).**
Without assuming finite variance (`MemLp (ξ n) 2` is **not** required!), if `∑ η n ^ p < ∞`,
`0 ≤ ⟪F v, v - xStar⟫`, `‖F v‖ ≤ L * ‖v - xStar‖`, `μ[ξ n | ℱ n] = 0`, and the conditional `p`-th
moment satisfies `μ[‖ξ n‖ ^ p | ℱ n] ≤ A + B * ‖x n - xStar‖ ^ p`, then almost surely
`‖x n - xStar‖ ^ p` converges to a finite limit and the iterates `x n` remain bounded.
This differs from [robbins1971] and [kushner2003] by replacing finite-variance noise and
`∑ η n² < ∞` with heavy-tailed `L^p` moments (`p ∈ (1, 2]`) and `∑ η n ^ p < ∞` on arbitrary
complete real Hilbert spaces. -/
@[main_result, cite kushner2003 "Chapter 5, heavy-tailed stochastic approximation"
    (relation := adapted),
  convergence (problem := minty) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness under L^p noise (p ∈ (1, 2]) and ∑ η^p < ∞")]
theorem sgd_almost_sure_bounded_of_lp_noise [CompleteSpace E] [IsFiniteMeasure μ]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {F : E → E} {xStar : E} {L A B : ℝ} {η : ℕ → ℝ} {x ξ : ℕ → Ω → E}
    (hmono : ∀ v, 0 ≤ ⟪F v, v - xStar⟫_ℝ) (hlip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hL_nn : 0 ≤ L) (hFc : Continuous F)
    (hη : ∀ n, 0 ≤ η n) (hηp : Summable fun n ↦ η n ^ p)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) (ENNReal.ofReal p) μ)
    (hupdate : ∀ n ω, x (n + 1) ω = x n ω - η n • (F (x n ω) + ξ n ω))
    (hξ : ∀ n, MemLp (ξ n) (ENNReal.ofReal p) μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ p | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω - xStar‖ ^ p) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ ‖x n ω - xStar‖ ^ p) atTop (𝓝 l)) ∧
      BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  have hp0 : 0 < p := by linarith
  have hLp_x : ∀ n, MemLp (x n) (ENNReal.ofReal p) μ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      have hd_lp : MemLp (fun ω ↦ F (x n ω)) (ENNReal.ofReal p) μ :=
        ((ih.sub (memLp_const xStar)).norm.const_mul L).of_le
          ((hFc.comp_stronglyMeasurable ((hx n).mono (ℱ.le n))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]
            exact hlip (x n ω))
      have hsub_lp : MemLp (fun ω ↦ x n ω - η n • (F (x n ω) + ξ n ω)) (ENNReal.ofReal p) μ :=
        ih.sub ((hd_lp.add (hξ n)).const_smul (η n))
      exact hsub_lp.ae_eq (ae_of_all _ fun ω ↦ (hupdate n ω).symm)
  have hint_p : ∀ {f : Ω → E}, MemLp f (ENNReal.ofReal p) μ →
      Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := fun {f} hf ↦ by
    have h1 := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le] using h1
  let V : ℕ → Ω → ℝ := fun n ω ↦ ‖x n ω - xStar‖ ^ p
  let a : ℕ → Ω → ℝ := fun n _ ↦ 9 * (L ^ p + B) * η n ^ p
  let b : ℕ → Ω → ℝ := fun n _ ↦ 9 * A * η n ^ p
  have hstep (n : ℕ) : μ[V (n + 1) | ℱ n] ≤ᵐ[μ]
      fun ω ↦ (1 + a n ω) * V n ω + b n ω - 0 := by
    let u : Ω → E := fun ω ↦ (x n ω - xStar) - η n • F (x n ω)
    let v : Ω → E := fun ω ↦ -(η n • ξ n ω)
    have hpt : ∀ ω, V (n + 1) ω ≤
        (‖u ω‖ ^ p) + p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ + 9 * η n ^ p * ‖ξ n ω‖ ^ p := by
      intro ω
      have huv : x (n + 1) ω - xStar = u ω + v ω := by
        dsimp [u, v]; rw [hupdate n ω, smul_add]; abel
      have hnorm_v : ‖v ω‖ ^ p = η n ^ p * ‖ξ n ω‖ ^ p := by
        dsimp [v]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη n),
          Real.mul_rpow (hη n) (norm_nonneg _)]
      have h := hilbert_norm_add_rpow_le hp1 hp2 (u ω) (v ω)
      rw [← huv, hnorm_v] at h
      dsimp [V]; linarith
    have hdet : ∀ ω, ‖u ω‖ ^ p ≤ (1 + 9 * L ^ p * η n ^ p) * V n ω := by
      intro ω
      have h := hilbert_norm_add_rpow_le hp1 hp2 (x n ω - xStar) (-(η n • F (x n ω)))
      have heq : (x n ω - xStar) + -(η n • F (x n ω)) = u ω := by dsimp [u]; abel
      rw [heq] at h
      have hlin_le : p * ‖x n ω - xStar‖ ^ (p - 2) * ⟪x n ω - xStar, -(η n • F (x n ω))⟫_ℝ ≤ 0 := by
        rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
        have h1 : 0 ≤ η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ :=
          mul_nonneg (hη n) (hmono (x n ω))
        have h2 : 0 ≤ p * ‖x n ω - xStar‖ ^ (p - 2) :=
          mul_nonneg hp0.le (Real.rpow_nonneg (norm_nonneg _) _)
        nlinarith
      have hFv : ‖-(η n • F (x n ω))‖ ^ p ≤ (L ^ p * η n ^ p) * V n ω := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη n),
          Real.mul_rpow (hη n) (norm_nonneg _)]
        have h1 : ‖F (x n ω)‖ ^ p ≤ (L * ‖x n ω - xStar‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hlip (x n ω)) hp0.le
        rw [Real.mul_rpow hL_nn (norm_nonneg _)] at h1
        have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (hη n) p)
        dsimp [V]; linarith
      dsimp [V] at hFv ⊢; linarith
    have hu_m : StronglyMeasurable[ℱ n] u :=
      ((hx n).sub stronglyMeasurable_const).sub
        ((hFc.comp_stronglyMeasurable (hx n)).const_smul (η n))
    have hu_lp : MemLp u (ENNReal.ofReal p) μ := by
      have hd_lp : MemLp (fun ω ↦ F (x n ω)) (ENNReal.ofReal p) μ :=
        (((hLp_x n).sub (memLp_const xStar)).norm.const_mul L).of_le
          ((hFc.comp_stronglyMeasurable ((hx n).mono (ℱ.le n))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]
            exact hlip (x n ω))
      exact ((hLp_x n).sub (memLp_const xStar)).sub (hd_lp.const_smul (η n))
    let w : Ω → E := fun ω ↦ (p * ‖u ω‖ ^ (p - 2)) • u ω
    have hw_m : StronglyMeasurable[ℱ n] w :=
      (((hu_m.norm.measurable.pow_const (p - 2)).stronglyMeasurable).const_mul p).smul hu_m
    have hconj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) := by
      have hrc : Real.HolderConjugate p (p / (p - 1)) :=
        Real.holderConjugate_iff.mpr ⟨hp1, by
          field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]; ring⟩
      exact hrc.ennrealOfReal
    have hw_lq : MemLp w (ENNReal.ofReal (p / (p - 1))) μ := by
      have hq_pos : 0 < p / (p - 1) := div_pos hp0 (by linarith)
      have hnorm_w : ∀ ω, ‖w ω‖ = p * ‖u ω‖ ^ (p - 1) := fun ω ↦ by
        dsimp [w]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (norm_nonneg _) _))]
        by_cases hu0 : ‖u ω‖ = 0
        · simp [hu0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · rw [mul_assoc, ← Real.rpow_add_one hu0]; congr 2; ring
      have hint_w : Integrable (fun ω ↦ ‖w ω‖ ^ (p / (p - 1))) μ := by
        have hrew : (fun ω ↦ ‖w ω‖ ^ (p / (p - 1))) =
            fun ω ↦ p ^ (p / (p - 1)) * ‖u ω‖ ^ p := by
          ext ω; rw [hnorm_w ω, Real.mul_rpow hp0.le (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _)]
          congr 2; field_simp [(show p - 1 ≠ 0 by linarith)]
        rw [hrew]; exact (hint_p hu_lp).const_mul _
      exact (integrable_norm_rpow_iff (hw_m.mono (ℱ.le n)).aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top).mp
        (by simpa [ENNReal.toReal_ofReal hq_pos.le] using hint_w)
    have hinner_eq : ∀ ω, p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ = ⟪w ω, v ω⟫_ℝ := fun ω ↦ by
      dsimp [w]; rw [real_inner_smul_left]
    have hv_lp : MemLp v (ENNReal.ofReal p) μ := ((hξ n).const_smul (η n)).neg
    have hce_lin_zero : μ[fun ω ↦ p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
      have heq_f : (fun ω ↦ p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ) =
          fun ω ↦ -η n * ⟪w ω, ξ n ω⟫_ℝ := by
        ext ω; rw [hinner_eq ω]; dsimp [v]; rw [inner_neg_right, real_inner_smul_right]; ring
      rw [heq_f]
      have hcond_pull : μ[fun ω ↦ -η n * ⟪w ω, ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ]
          fun ω ↦ -η n * μ[fun ω' ↦ ⟪w ω', ξ n ω'⟫_ℝ | ℱ n] ω :=
        condExp_smul (-η n) _ (ℱ n)
      have hcond_in : μ[fun ω ↦ ⟪w ω, ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
        have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := hconj.symm
        have hint_in : Integrable (fun ω ↦ ⟪w ω, ξ n ω⟫_ℝ) μ := by
          refine (hw_lq.norm.integrable_mul (hξ n).norm).mono'
            ((hw_m.mono (ℱ.le n)).aestronglyMeasurable.inner (hξ n).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
        have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := ℱ n) (innerSL ℝ)
          hw_m hint_in ((hξ n).integrable (ENNReal.one_le_ofReal.mpr hp1.le))
        filter_upwards [h1, hmean n] with ω hω h0
        change μ[fun ω' ↦ ⟪w ω', ξ n ω'⟫_ℝ | ℱ n] ω = ⟪w ω, μ[ξ n | ℱ n] ω⟫_ℝ at hω
        change μ[ξ n | ℱ n] ω = 0 at h0
        change μ[fun ω' ↦ ⟪w ω', ξ n ω'⟫_ℝ | ℱ n] ω = 0
        rw [hω, h0, inner_zero_right]
      filter_upwards [hcond_pull, hcond_in] with ω hp0' hi0'
      rw [hp0', hi0']; simp
    have hiV1 : Integrable (V (n + 1)) μ := hint_p ((hLp_x (n + 1)).sub (memLp_const xStar))
    have hiu : Integrable (fun ω ↦ ‖u ω‖ ^ p) μ := hint_p hu_lp
    have hiξ : Integrable (fun ω ↦ ‖ξ n ω‖ ^ p) μ := hint_p (hξ n)
    have hi_lin : Integrable (fun ω ↦ p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ) μ := by
      have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := hconj.symm
      have hint_wv : Integrable (fun ω ↦ ⟪w ω, v ω⟫_ℝ) μ := by
        refine (hw_lq.norm.integrable_mul hv_lp.norm).mono'
          ((hw_m.mono (ℱ.le n)).aestronglyMeasurable.inner hv_lp.aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      exact hint_wv.congr (ae_of_all _ fun ω ↦ (hinner_eq ω).symm)
    have hce_mono := condExp_mono (m := ℱ n) hiV1
      ((hiu.add hi_lin).add (hiξ.const_mul (9 * η n ^ p))) (ae_of_all _ hpt)
    have ha1 := condExp_add (m := ℱ n) (hiu.add hi_lin) (hiξ.const_mul (9 * η n ^ p))
    have ha2 := condExp_add (m := ℱ n) hiu hi_lin
    have hs_u := condExp_of_stronglyMeasurable (ℱ.le n)
      (hu_m.norm.measurable.pow_const p).stronglyMeasurable hiu
    have hs_ξ := condExp_smul (μ := μ) (9 * η n ^ p) (fun ω ↦ ‖ξ n ω‖ ^ p) (ℱ n)
    filter_upwards [hce_mono, ha1, ha2, hce_lin_zero, hs_ξ, hvar n] with ω hm h1 h2 hlz hsξ hv
    have hs_u' : μ[fun ω' ↦ ‖u ω'‖ ^ p | ℱ n] ω = ‖u ω‖ ^ p := congrFun hs_u ω
    have h1' : μ[fun ω ↦ ‖u ω‖ ^ p + p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ +
        9 * η n ^ p * ‖ξ n ω‖ ^ p | ℱ n] ω =
        ‖u ω‖ ^ p + 9 * η n ^ p * μ[fun ω ↦ ‖ξ n ω‖ ^ p | ℱ n] ω := by
      have h1a : μ[fun ω ↦ (‖u ω‖ ^ p + p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ) +
          9 * η n ^ p * ‖ξ n ω‖ ^ p | ℱ n] ω =
          μ[fun ω ↦ ‖u ω‖ ^ p + p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ | ℱ n] ω +
            μ[fun ω ↦ 9 * η n ^ p * ‖ξ n ω‖ ^ p | ℱ n] ω := h1
      have h2a : μ[fun ω ↦ ‖u ω‖ ^ p + p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ | ℱ n] ω =
          μ[fun ω ↦ ‖u ω‖ ^ p | ℱ n] ω +
            μ[fun ω ↦ p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ | ℱ n] ω := h2
      have h3a : μ[fun ω ↦ p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ | ℱ n] ω = 0 := hlz
      have h4a : μ[fun ω ↦ 9 * η n ^ p * ‖ξ n ω‖ ^ p | ℱ n] ω =
          9 * η n ^ p * μ[fun ω ↦ ‖ξ n ω‖ ^ p | ℱ n] ω := hsξ
      linarith
    have hdet' := hdet ω
    have hv' := mul_le_mul_of_nonneg_left (show μ[fun ω ↦ ‖ξ n ω‖ ^ p | ℱ n] ω ≤
      A + B * V n ω from hv)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (Real.rpow_nonneg (hη n) p))
    have hm' : μ[V (n + 1) | ℱ n] ω ≤
        μ[fun ω ↦ ‖u ω‖ ^ p + p * ‖u ω‖ ^ (p - 2) * ⟪u ω, v ω⟫_ℝ +
          9 * η n ^ p * ‖ξ n ω‖ ^ p | ℱ n] ω := hm
    have hrhs_eq : (1 + a n ω) * V n ω + b n ω - 0 =
        (1 + 9 * L ^ p * η n ^ p) * V n ω + 9 * η n ^ p * (A + B * V n ω) := by
      dsimp [a, b]; ring
    rw [hrhs_eq]
    linarith [hm', h1', hdet', hv']
  have hbdd := sgd_almost_sure_bounded_of_lyapunov_supermartingale (ℱ := ℱ)
    (V := V) (a := a) (b := b) (c := fun _ _ ↦ 0)
    (x := x) (p := xStar) (φ := fun r ↦ r ^ p)
    (fun n ↦ (((hx n).sub stronglyMeasurable_const).norm.measurable.pow_const p).stronglyMeasurable)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun n ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun n _ ↦ mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.rpow_nonneg hL_nn p) hB))
      (Real.rpow_nonneg (hη n) p))
    (fun n _ ↦ mul_nonneg (mul_nonneg (by norm_num) hA) (Real.rpow_nonneg (hη n) p))
    (fun _ _ ↦ le_rfl)
    (fun n ↦ hint_p ((hLp_x n).sub (memLp_const xStar)))
    hstep
    (ae_of_all _ fun _ ↦ hηp.mul_left _)
    (ae_of_all _ fun _ ↦ hηp.mul_left _)
    (fun _ _ ↦ le_rfl)
    (fun R ↦ ⟨max (max R 0) 1, fun r hr ↦ by
      by_cases hr1 : r ≤ 1
      · exact hr1.trans (le_max_right _ _)
      · have hr_pos : 0 < r := by linarith
        have hle : r ≤ r ^ p := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (le_of_lt (not_le.mp hr1)) hp1.le
        exact (hle.trans hr).trans ((le_max_left R 0).trans (le_max_left _ _))⟩)
  filter_upwards [hbdd] with ω ⟨hlim, _, hrange⟩
  exact ⟨hlim, hrange⟩

end OptimizationDynamics.StochasticOptimization
