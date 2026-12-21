/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RiemannianGradient.Basic
public import OptimizationDynamics.Geometry.Manifold.CurvatureComparison
public import OptimizationDynamics.Geometry.Manifold.MetricCalculus
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Riemannian Stochastic Gradient Descent (`22.10`)

Formalizes Riemannian stochastic gradient descent (RSGD) on arbitrary Banach-modeled manifolds and
arbitrary probability spaces `(Ω, mΩ, μ)` ([zhang2016], [boumal2019]), reusing
`HasQuadraticRetractionUpperBound`, `riemannianNorm`, and `zhangSraZeta` (`22.04`):
- `riemannian_sgd_one_step_descent`: exact expected one-step descent for an unbiased stochastic
  Riemannian gradient `G : Ω → E` with bounded second moment `∫ ‖G ω‖_x² ∂μ ≤ σ²`:
  `∫ f (R_x (-η • G ω)) ∂μ ≤ f x - η * ‖grad x‖_x² + (L * η² / 2) * σ²`.
- `riemannian_sgd_nonconvex_stationarity_rate`: telescoping `T`-step expected stationarity rate
  `(∑ k < T, 𝔼[‖grad (x_k)‖²]) / T ≤ (f₀ - fmin) / (η T) + (L η / 2) σ²` and optimal tuned
  `O(1 / √T)` bound `√(2 * L * (f₀ - fmin) * σ² / T)`.
- `riemannian_sgd_geodesic_convex_rate`: on a manifold with lower sectional curvature bound `-κ`
  and bounded domain diameter `D`, derives the exact Zhang–Sra expected regret rate
  `(∑ k < T, (𝔼[f (x_k)] - f*)) / T ≤ D² / (2 η T) + (η / 2) * zhangSraZeta κ D * G²`,
  directly connecting `22.10` to `22.04`'s `zhang_sra_cosine_law_comparison`!
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set
open scoped Manifold

namespace OptimizationDynamics.RiemannianGeometry

section RiemannianSGD

variable {E H M Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace Ω]

/-- **One-step expected descent for Riemannian SGD** ([zhang2016], [boumal2019]).
On any Banach-modeled Riemannian manifold and any probability space `(Ω, μ)`:
if `G : Ω → E` is an unbiased stochastic Riemannian gradient at `x`
(`∫ ω, g.inner x (grad x) (G ω) ∂μ = g.inner x (grad x) (grad x)`), with second moment bounded by
`∫ ω, ‖G ω‖_x² ∂μ ≤ σ²`, and `f` obeys the global `L`-smooth retraction upper bound (`L ≥ 0`),
then for any step size `η ≥ 0`:
`∫ ω, f (R.apply x (-η • G ω)) ∂μ ≤ f x - η * ‖grad x‖_x² + (L * η² / 2) * σ²`. -/
@[main_result, cite zhang2016
  "Section 4, One-step expected descent for Riemannian SGD",
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro)
    (mode := inExpectation)]
theorem riemannian_sgd_one_step_descent
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {R : FirstOrderRetraction I M} {f : M → ℝ} {grad : ∀ p : M, TangentSpace I p}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L η σ : ℝ} (hL : 0 ≤ L) (_hη : 0 ≤ η)
    (hmodel : HasQuadraticRetractionUpperBound g R f grad L)
    (x : M) (G : Ω → TangentSpace I x)
    (hf_int : Integrable (fun ω ↦ f (R.apply x (-η • G ω))) μ)
    (hinner_int : Integrable (fun ω ↦ g.inner x (grad x) (G ω)) μ)
    (hnorm_int : Integrable (fun ω ↦ riemannianNorm g x (G ω) ^ 2) μ)
    (hunbiased : ∫ ω, g.inner x (grad x) (G ω) ∂μ = riemannianNorm g x (grad x) ^ 2)
    (hvar : ∫ ω, riemannianNorm g x (G ω) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, f (R.apply x (-η • G ω)) ∂μ ≤
      f x - η * riemannianNorm g x (grad x) ^ 2 + L * η ^ 2 / 2 * σ ^ 2 := by
  have hpt : ∀ ω : Ω,
      f (R.apply x (-η • G ω)) ≤
        f x - η * g.inner x (grad x) (G ω) + L * η ^ 2 / 2 * riemannianNorm g x (G ω) ^ 2 :=
    fun ω ↦ by
      have h := (hmodel x).2 (-η • G ω)
      have h1 : g.inner x (grad x) (-η • G ω) = -η * g.inner x (grad x) (G ω) := by
        rw [map_smul, smul_eq_mul]
      have h2 : g.inner x (-η • G ω) (-η • G ω) = η ^ 2 * riemannianNorm g x (G ω) ^ 2 := by
        dsimp only [riemannianNorm]
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
          Real.sq_sqrt (metric_inner_self_nonneg g x (G ω))]
        ring
      rw [h1, h2] at h
      linarith
  have hrhs_int : Integrable (fun ω ↦
      f x - η * g.inner x (grad x) (G ω) + L * η ^ 2 / 2 * riemannianNorm g x (G ω) ^ 2) μ :=
    ((integrable_const (f x)).sub (hinner_int.const_mul η)).add
      (hnorm_int.const_mul (L * η ^ 2 / 2))
  have hmono := integral_mono hf_int hrhs_int hpt
  have hlin1 : ∫ ω, (f x - η * g.inner x (grad x) (G ω) +
      L * η ^ 2 / 2 * riemannianNorm g x (G ω) ^ 2) ∂μ =
      (∫ _ω, f x ∂μ) - η * (∫ ω, g.inner x (grad x) (G ω) ∂μ) +
      L * η ^ 2 / 2 * (∫ ω, riemannianNorm g x (G ω) ^ 2 ∂μ) := by
    have h_a := integral_add ((integrable_const (f x)).sub (hinner_int.const_mul η))
      (hnorm_int.const_mul (L * η ^ 2 / 2))
    have h_s := integral_sub (integrable_const (f x)) (hinner_int.const_mul η)
    have h_c1 := integral_const_mul (μ := μ) η (fun ω ↦ g.inner x (grad x) (G ω))
    have h_c2 := integral_const_mul (μ := μ) (L * η ^ 2 / 2)
      (fun ω ↦ riemannianNorm g x (G ω) ^ 2)
    have h_s' : ∫ ω, (f x - η * g.inner x (grad x) (G ω)) ∂μ =
        (∫ _ω, f x ∂μ) - η * ∫ ω, g.inner x (grad x) (G ω) ∂μ := by
      simpa only [h_c1] using h_s
    have h_a' : ∫ ω, (f x - η * g.inner x (grad x) (G ω) +
          L * η ^ 2 / 2 * riemannianNorm g x (G ω) ^ 2) ∂μ =
        (∫ ω, (f x - η * g.inner x (grad x) (G ω)) ∂μ) +
          L * η ^ 2 / 2 * ∫ ω, riemannianNorm g x (G ω) ^ 2 ∂μ := by
      exact h_a.trans (congrArg _ h_c2)
    rw [h_a', h_s']
  rw [hlin1, integral_const, probReal_univ, one_smul, hunbiased] at hmono
  have hc_nn : 0 ≤ L * η ^ 2 / 2 := by positivity
  nlinarith [hmono, mul_le_mul_of_nonneg_left hvar hc_nn]

/-- **`O(1/√T)` nonconvex stationarity rate for Riemannian SGD** ([boumal2019]).
For any sequence of random iterates `x : ℕ → Ω → M` on a probability space `(Ω, μ)` obeying the
expected one-step descent inequality (from `riemannian_sgd_one_step_descent`):
1. (Constant stepsize) for every `η > 0` and `T > 0`,
   `(∑ k ∈ Finset.range T, ∫ ‖grad (x k ω)‖² ∂μ) / T ≤ (𝔼[f (x 0)] - fmin) / (η T) + (L η / 2) σ²`;
2. (Tuned stepsize) when `η := √(2 * Δ / (L * σ² * T))` (`Δ := 𝔼[f (x 0)] - fmin > 0`,
   `L > 0`, `σ > 0`, `T > 0`), the average expected squared gradient norm is at most
   `√(2 * L * Δ * σ² / T)`. -/
@[main_result, cite boumal2019
  "Global O(1/sqrt(T)) expected stationarity rate for Riemannian SGD",
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro)
    (mode := inExpectation)]
theorem riemannian_sgd_nonconvex_stationarity_rate
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f : M → ℝ} {grad : ∀ p : M, TangentSpace I p}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : ℕ → Ω → M} {L η σ fmin : ℝ} {T : ℕ}
    (hη : 0 < η) (hT : 0 < T)
    (hfmin : ∀ p : M, fmin ≤ f p)
    (hf_int : ∀ k : ℕ, Integrable (fun ω ↦ f (x k ω)) μ)
    (hstep : ∀ k : ℕ,
      ∫ ω, f (x (k + 1) ω) ∂μ ≤
        (∫ ω, f (x k ω) ∂μ) - η * (∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ) +
          L * η ^ 2 / 2 * σ ^ 2) :
    (∑ k ∈ Finset.range T, ∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ) / T ≤
      ((∫ ω, f (x 0 ω) ∂μ) - fmin) / (η * T) + L * η / 2 * σ ^ 2 ∧
    (0 < L → 0 < σ → 0 < (∫ ω, f (x 0 ω) ∂μ) - fmin →
      η = Real.sqrt (2 * ((∫ ω, f (x 0 ω) ∂μ) - fmin) / (L * σ ^ 2 * T)) →
      (∑ k ∈ Finset.range T, ∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ) / T ≤
        Real.sqrt (2 * L * ((∫ ω, f (x 0 ω) ∂μ) - fmin) * σ ^ 2 / T)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum_step : η * ∑ k ∈ Finset.range T, ∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ ≤
      (∫ ω, f (x 0 ω) ∂μ) - (∫ ω, f (x T ω) ∂μ) + (T : ℝ) * (L * η ^ 2 / 2 * σ ^ 2) := by
    induction T with
    | zero => exact absurd hT (Nat.lt_irrefl 0)
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        change η * ∑ k ∈ Finset.range 1, _ ≤ _ - _ + ((1 : ℕ) : ℝ) * _
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul]
        linarith [hstep 0]
      · have ih' := ih (Nat.pos_of_ne_zero hm0) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
        rw [Finset.sum_range_succ, mul_add]
        have hs := hstep m
        push_cast
        linarith
  have hfT_ge : fmin ≤ ∫ ω, f (x T ω) ∂μ := by
    have h1 := integral_mono (integrable_const fmin) (hf_int T) (fun ω ↦ hfmin (x T ω))
    simpa [integral_const, probReal_univ] using h1
  have hsum_bd : η * ∑ k ∈ Finset.range T, ∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ ≤
      ((∫ ω, f (x 0 ω) ∂μ) - fmin) + (T : ℝ) * (L * η ^ 2 / 2 * σ ^ 2) := by linarith
  have hrate :
      (∑ k ∈ Finset.range T, ∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ) / T ≤
        ((∫ ω, f (x 0 ω) ∂μ) - fmin) / (η * T) + L * η / 2 * σ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hsum_bd (mul_pos hη hT_pos).le
    have hlhs : (η * ∑ k ∈ Finset.range T, ∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ) /
        (η * T) =
        (∑ k ∈ Finset.range T, ∫ ω, riemannianNorm g (x k ω) (grad (x k ω)) ^ 2 ∂μ) / T := by
      field_simp [hη.ne', hT_pos.ne']
    have hrhs : (((∫ ω, f (x 0 ω) ∂μ) - fmin) + (T : ℝ) * (L * η ^ 2 / 2 * σ ^ 2)) / (η * T) =
        ((∫ ω, f (x 0 ω) ∂μ) - fmin) / (η * T) + L * η / 2 * σ ^ 2 := by
      field_simp [hη.ne', hT_pos.ne']
    linarith
  refine ⟨hrate, fun hL hσ hΔ hη_eq ↦ ?_⟩
  let Δ := (∫ ω, f (x 0 ω) ∂μ) - fmin
  have harg_pos : 0 < 2 * Δ / (L * σ ^ 2 * T) := by positivity
  have hη_sq : η ^ 2 = 2 * Δ / (L * σ ^ 2 * T) := by
    rw [hη_eq, Real.sq_sqrt harg_pos.le]
  have hterm_eq : Δ / (η * T) + L * η / 2 * σ ^ 2 = Real.sqrt (2 * L * Δ * σ ^ 2 / T) := by
    have hboth_nn : 0 ≤ Δ / (η * T) + L * η / 2 * σ ^ 2 := by positivity
    have hsq_eq : (Δ / (η * T) + L * η / 2 * σ ^ 2) ^ 2 = 2 * L * Δ * σ ^ 2 / T := by
      have h1 : Δ / (η * T) = L * η / 2 * σ ^ 2 := by
        field_simp [hη.ne', hT_pos.ne']
        have h2 : η ^ 2 * (L * σ ^ 2 * T) = 2 * Δ := by
          rw [hη_sq]; field_simp [hL.ne', hσ.ne', hT_pos.ne']
        linarith
      rw [h1, show L * η / 2 * σ ^ 2 + L * η / 2 * σ ^ 2 = L * η * σ ^ 2 by ring,
        mul_pow, mul_pow, hη_sq]
      field_simp [hL.ne', hσ.ne', hT_pos.ne']
    have := congrArg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq hboth_nn] at this
  linarith [hrate, hterm_eq]

/-- **Expected `O(1/√T)` regret rate for geodesically convex Riemannian SGD** ([zhang2016]).
On a Riemannian manifold with lower sectional curvature bound `-κ` (`κ > 0`) and bounded domain
radius `D ≥ 0`, using `zhangSraZeta κ D` from `CurvatureComparison.lean` (`22.04`):
if the expected squared distance to a minimizer `x*` obeys the Zhang–Sra stochastic recursion
`𝔼[d(x_{k+1}, x*)²] ≤ 𝔼[d(x_k, x*)²] - 2 η (𝔼[f(x_k)] - f*) + η² * zhangSraZeta κ D * G²`,
then for all `T > 0` and `η > 0`:
1. `(∑ k < T, (𝔼[f(x_k)] - f*)) / T ≤ d₀² / (2 η T) + (η / 2) * zhangSraZeta κ D * G²`;
2. using `zhang_sra_cosine_law_comparison`, this is bounded explicitly by
   `d₀² / (2 η T) + (η / 2) * (1 + D * √κ) * G²`. -/
@[main_result, cite zhang2016
  "Theorem 13, Projected Riemannian SGD on geodesically convex sets with curvature factor",
  convergence (problem := convexOptimization) (algorithm := robbinsMonro)
    (mode := inExpectation)]
theorem riemannian_sgd_geodesic_convex_rate
    {κ D G_bd η : ℝ} {T : ℕ}
    (hκ : 0 < κ) (hD : 0 ≤ D) (hη : 0 < η) (hT : 0 < T)
    {edist_sq egap : ℕ → ℝ}
    (hdist_nn : ∀ k : ℕ, 0 ≤ edist_sq k)
    (hrec : ∀ k : ℕ,
      edist_sq (k + 1) ≤ edist_sq k - 2 * η * egap k + η ^ 2 * zhangSraZeta κ D * G_bd ^ 2) :
    (∑ k ∈ Finset.range T, egap k) / T ≤
      edist_sq 0 / (2 * η * T) + η / 2 * zhangSraZeta κ D * G_bd ^ 2 ∧
    (∑ k ∈ Finset.range T, egap k) / T ≤
      edist_sq 0 / (2 * η * T) + η / 2 * (1 + D * Real.sqrt κ) * G_bd ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum : 2 * η * ∑ k ∈ Finset.range T, egap k ≤
      edist_sq 0 - edist_sq T + (T : ℝ) * (η ^ 2 * zhangSraZeta κ D * G_bd ^ 2) := by
    induction T with
    | zero => exact absurd hT (Nat.lt_irrefl 0)
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        change 2 * η * ∑ k ∈ Finset.range 1, _ ≤ _ - _ + ((1 : ℕ) : ℝ) * _
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul]
        linarith [hrec 0]
      · have ih' := ih (Nat.pos_of_ne_zero hm0) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
        rw [Finset.sum_range_succ, mul_add]
        have hr := hrec m
        push_cast
        linarith
  have hbd : 2 * η * ∑ k ∈ Finset.range T, egap k ≤
      edist_sq 0 + (T : ℝ) * (η ^ 2 * zhangSraZeta κ D * G_bd ^ 2) := by
    linarith [hdist_nn T]
  have hdiv := div_le_div_of_nonneg_right hbd (by positivity : (0 : ℝ) ≤ 2 * η * T)
  have hlhs : (2 * η * ∑ k ∈ Finset.range T, egap k) / (2 * η * T) =
      (∑ k ∈ Finset.range T, egap k) / T := by
    field_simp [hη.ne', hT_pos.ne']
  have hrhs : (edist_sq 0 + (T : ℝ) * (η ^ 2 * zhangSraZeta κ D * G_bd ^ 2)) / (2 * η * T) =
      edist_sq 0 / (2 * η * T) + η / 2 * zhangSraZeta κ D * G_bd ^ 2 := by
    field_simp [hη.ne', hT_pos.ne']
  have hmain : (∑ k ∈ Finset.range T, egap k) / T ≤
      edist_sq 0 / (2 * η * T) + η / 2 * zhangSraZeta κ D * G_bd ^ 2 := by linarith
  have hzeta_hi : zhangSraZeta κ D ≤ 1 + D * Real.sqrt κ :=
    (zhang_sra_cosine_law_comparison hκ hD).2.1
  have hmul : η / 2 * zhangSraZeta κ D * G_bd ^ 2 ≤ η / 2 * (1 + D * Real.sqrt κ) * G_bd ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hzeta_hi (by positivity)) (sq_nonneg G_bd)
  exact ⟨hmain, by linarith [hmain, hmul]⟩

end RiemannianSGD

end OptimizationDynamics.RiemannianGeometry
