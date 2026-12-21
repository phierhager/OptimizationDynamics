/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import OptimizationDynamics.Game.MeanField.LasryLionsMonotonicity
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Moments.SubGaussian
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Entropic mirror descent on probability measure spaces

Formalizes entropic mirror descent on an arbitrary measurable space `(X, ℱ)` (`20.17`):

- Exponential-tilted mirror step `mdStep F η μ`, iterates `mirrorDescent F η μ₀`,
  and running Cesàro average `mdAverage F η μ₀` constructed via `probMix`.
- Real Kullback-Leibler divergence `kl ρ μ := ∫ x, llr ρ μ x ∂ρ` and propagation of
  absolute continuity and `llr` integrability along iterates.
- Exact KL recursion, Hoeffding bound via `hasSubgaussianMGF_of_mem_Icc`, one-step
  mirror descent inequality, and `O(kl(ρ, μ₀)/η + NηB²)` regret bound.
- Three-point identity in KL divergence.
- `O(kl(ρ, μ₀)/(ηN) + ηB²)` and `O(1/√N)` averaged and best-iterate potential bounds
  under `HasMixtureDerivative E F univ` and `IsLasryLionsMonotone F univ`.
- `O(kl(ρ, μ₀)/(ηN) + ηB²)` and `O(1/√N)` averaged weak VI gap under Lasry-Lions
  monotonicity of `F` without a potential.
- `O(1/n)` last-iterate potential error under relative smoothness (`η * L ≤ 1`).
- Non-vacuity: Donsker-Varadhan transport inequality `(∫ g dν - ∫ g dμ)² ≤ 2B_g² kl ν μ`
  and verification that the quadratic moment potential `E μ = (κ/2)(∫ g dμ)²` is
  Lasry-Lions monotone, mixture-differentiable, and `κ B_g²`-relatively smooth.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators
open OptimizationDynamics.LasryLionsMonotonicity

namespace OptimizationDynamics.MeasureMirrorDescent

section Definitions

variable {X : Type*} [MeasurableSpace X]

open Classical in
/-- Single entropic mirror descent step `μ ↦ μ.tilted (fun x ↦ -η * F μ x)` as a
`ProbabilityMeasure`, falling back to `μ` when the tilt is not integrable. -/
def mdStep (F : ProbabilityMeasure X → X → ℝ) (η : ℝ) (μ : ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  if h : Integrable (fun x ↦ Real.exp (-η * F μ x)) (μ : Measure X) then
    ⟨(μ : Measure X).tilted (fun x ↦ -η * F μ x), isProbabilityMeasure_tilted h⟩
  else μ

/-- Entropic mirror descent iterates starting from `μ₀`. -/
def mirrorDescent (F : ProbabilityMeasure X → X → ℝ) (η : ℝ)
    (μ₀ : ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  Nat.rec μ₀ (fun _ μ ↦ mdStep F η μ) n

/-- Running Cesàro average of a sequence of probability measures via `probMix`:
`μ̄₀ = μ₀`, `μ̄₁ = μ₀`, and `μ̄_{N+1} = probMix μ̄_N μ_N (1 / (N + 1))`. -/
def measureAverage (seq : ℕ → ProbabilityMeasure X) (N : ℕ) : ProbabilityMeasure X :=
  Nat.rec (seq 0) (fun n μbar ↦ probMix μbar (seq n) (1 / ((n : ℝ) + 1))) N

/-- Running Cesàro average of the entropic mirror descent iterates. -/
def mdAverage (F : ProbabilityMeasure X → X → ℝ) (η : ℝ) (μ₀ : ProbabilityMeasure X) :
    ℕ → ProbabilityMeasure X :=
  measureAverage (mirrorDescent F η μ₀)

/-- Real-valued Kullback-Leibler divergence `∫ llr ρ μ dρ` between probability measures. -/
def kl (ρ μ : ProbabilityMeasure X) : ℝ :=
  ∫ x, llr (ρ : Measure X) (μ : Measure X) x ∂(ρ : Measure X)

end Definitions

section Helpers

variable {X : Type*} [MeasurableSpace X]

private lemma nonempty_of_prob (μ : ProbabilityMeasure X) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : (μ : Measure X) Set.univ = 1 := measure_univ
  have h0 : (μ : Measure X) Set.univ = 0 := by
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
  rw [h0] at h1
  exact zero_ne_one h1

private lemma nonneg_of_abs_le (μ : ProbabilityMeasure X) {g : X → ℝ} {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : 0 ≤ C := by
  obtain ⟨x₀⟩ := nonempty_of_prob μ
  exact (abs_nonneg (g x₀)).trans (hC x₀)

private lemma integrable_of_abs_le (μ : ProbabilityMeasure X) {g : X → ℝ} {C : ℝ}
    (hm : Measurable g) (hC : ∀ x, |g x| ≤ C) : Integrable g (μ : Measure X) :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma integrable_exp_mul_of_abs_le (μ : ProbabilityMeasure X) {g : X → ℝ} {C : ℝ}
    (hm : Measurable g) (hC : ∀ x, |g x| ≤ C) (c : ℝ) :
    Integrable (fun x ↦ Real.exp (c * g x)) (μ : Measure X) := by
  refine Integrable.of_bound ((hm.const_mul c).exp.aestronglyMeasurable)
    (Real.exp (|c| * C)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc c * g x ≤ |c * g x| := le_abs_self _
    _ = |c| * |g x| := abs_mul _ _
    _ ≤ |c| * C := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

private lemma abs_integral_le_of_abs_le (μ : ProbabilityMeasure X) {g : X → ℝ} {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : |∫ x, g x ∂(μ : Measure X)| ≤ C := by
  calc |∫ x, g x ∂(μ : Measure X)|
      = ‖∫ x, g x ∂(μ : Measure X)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖g x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, C ∂(μ : Measure X) := by
        by_cases hi : Integrable (fun x ↦ ‖g x‖) (μ : Measure X)
        · exact integral_mono hi (integrable_const C) fun x ↦ by
            simpa [Real.norm_eq_abs] using hC x
        · rw [integral_undef hi, integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact nonneg_of_abs_le μ hC
    _ = C := by simp [probReal_univ]

private lemma mdStep_toMeasure_eq {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    (μ : ProbabilityMeasure X) (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B) :
    (mdStep F η μ : Measure X) = (μ : Measure X).tilted (fun x ↦ -η * F μ x) := by
  have hint : Integrable (fun x ↦ Real.exp (-η * F μ x)) (μ : Measure X) :=
    integrable_exp_mul_of_abs_le μ (hFm μ) (hFB μ) (-η)
  have hstep : mdStep F η μ =
      ⟨(μ : Measure X).tilted (fun x ↦ -η * F μ x), isProbabilityMeasure_tilted hint⟩ := by
    unfold mdStep
    exact dite_eq_left hint
  exact congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) hstep

private lemma integral_measureAverage (seq : ℕ → ProbabilityMeasure X) {g : X → ℝ} {C : ℝ}
    (hm : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    ∀ N : ℕ, 0 < N →
      ∫ x, g x ∂(measureAverage seq N : Measure X) =
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∫ x, g x ∂(seq n : Measure X)
  | 0, h0 => absurd h0 (lt_irrefl 0)
  | 1, _ => by
    simp [measureAverage, probMix_one]
  | n + 2, _ => by
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have ih := integral_measureAverage seq hm hC (n + 1) hn1
    have ht : (1 / ((n : ℝ) + 2)) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      linarith
    have hint_avg : Integrable g (measureAverage seq (n + 1) : Measure X) :=
      integrable_of_abs_le _ hm hC
    have hint_n : Integrable g (seq (n + 1) : Measure X) :=
      integrable_of_abs_le _ hm hC
    change ∫ x, g x ∂(probMix (measureAverage seq (n + 1)) (seq (n + 1))
        (1 / (((n + 1 : ℕ) : ℝ) + 1)) : Measure X) = _
    have heq_t : 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2) := by push_cast; ring
    have heq_N : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have heq_N1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hsum_rhs :
        ∑ k ∈ Finset.range (n + 2), ∫ x, g x ∂(seq k : Measure X) =
          (∑ k ∈ Finset.range (n + 1), ∫ x, g x ∂(seq k : Measure X)) +
            ∫ x, g x ∂(seq (n + 1) : Measure X) :=
      Finset.sum_range_succ _ (n + 1)
    rw [heq_t, integral_probMix ht hint_avg hint_n, ih, hsum_rhs, heq_N, heq_N1]
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private lemma kl_nonneg {ρ μ : ProbabilityMeasure X}
    (hρμ : (ρ : Measure X) ≪ (μ : Measure X))
    (hint : Integrable (llr (ρ : Measure X) (μ : Measure X)) (ρ : Measure X)) :
    0 ≤ kl ρ μ := by
  have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hρμ hint
  simp only [probReal_univ, add_sub_cancel_right] at h
  exact h

private lemma kl_self (ρ : ProbabilityMeasure X) : kl ρ ρ = 0 := by
  unfold kl
  rw [integral_congr_ae (llr_self (ρ : Measure X))]
  simp

private lemma log_integral_exp_mul_le (μ : ProbabilityMeasure X) {g : X → ℝ} {C : ℝ}
    (hm : Measurable g) (hC : ∀ x, |g x| ≤ C) (t : ℝ) :
    Real.log (∫ x, Real.exp (t * g x) ∂(μ : Measure X)) ≤
      t * ∫ x, g x ∂(μ : Measure X) + t ^ 2 * C ^ 2 / 2 := by
  set m : ℝ := ∫ x, g x ∂(μ : Measure X)
  have hC0 : 0 ≤ C := nonneg_of_abs_le μ hC
  have hsg : HasSubgaussianMGF (fun x ↦ g x - m) ((‖C - (-C)‖₊ / 2) ^ 2) (μ : Measure X) :=
    hasSubgaussianMGF_of_mem_Icc hm.aemeasurable
      (ae_of_all _ fun x ↦ ⟨neg_le_of_abs_le (hC x), le_of_abs_le (hC x)⟩)
  have hcgf : cgf (fun x ↦ g x - m) (μ : Measure X) t ≤
      (((‖C - (-C)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2 := hsg.cgf_le t
  have hnn : (((‖C - (-C)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = C ^ 2 := by
    have h2C : 0 ≤ C - (-C) := by linarith
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg h2C]
    ring
  rw [hnn] at hcgf
  have hint_exp : Integrable (fun x ↦ Real.exp (t * g x)) (μ : Measure X) :=
    integrable_exp_mul_of_abs_le μ hm hC t
  have hcgf_eq : cgf (fun x ↦ g x - m) (μ : Measure X) t =
      -t * m + Real.log (∫ x, Real.exp (t * g x) ∂(μ : Measure X)) := by
    unfold cgf mgf
    have hexp : (fun x ↦ Real.exp (t * (g x - m))) =
        fun x ↦ Real.exp (-t * m) * Real.exp (t * g x) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, integral_const_mul,
      Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hint_exp).ne', Real.log_exp]
  linarith

private lemma mirrorDescent_admissible {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X}
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X)) :
    ∀ n : ℕ,
      (ρ : Measure X) ≪ (mirrorDescent F η μ₀ n : Measure X) ∧
        Integrable (llr (ρ : Measure X) (mirrorDescent F η μ₀ n : Measure X)) (ρ : Measure X)
  | 0 => ⟨hρ₀, hint₀⟩
  | n + 1 => by
    obtain ⟨hρn, hint_n⟩ := mirrorDescent_admissible hFm hFB hρ₀ hint₀ n
    set μn := mirrorDescent F η μ₀ n
    have hstep : (mirrorDescent F η μ₀ (n + 1) : Measure X) =
        (μn : Measure X).tilted (fun x ↦ -η * F μn x) :=
      mdStep_toMeasure_eq μn hFm hFB
    have hfρ : Integrable (fun x ↦ -η * F μn x) (ρ : Measure X) :=
      (integrable_of_abs_le ρ (hFm μn) (hFB μn)).const_mul (-η)
    have hfμ : Integrable (fun x ↦ Real.exp (-η * F μn x)) (μn : Measure X) :=
      integrable_exp_mul_of_abs_le μn (hFm μn) (hFB μn) (-η)
    refine ⟨?_, ?_⟩
    · rw [hstep]
      exact hρn.trans (absolutelyContinuous_tilted hfμ)
    · rw [hstep]
      exact integrable_llr_tilted_right hρn hfρ hint_n hfμ

private lemma kl_mirrorDescent_step {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X}
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    (n : ℕ) :
    kl ρ (mirrorDescent F η μ₀ (n + 1)) =
      kl ρ (mirrorDescent F η μ₀ n) +
        η * ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X) +
        Real.log (∫ x, Real.exp (-η * F (mirrorDescent F η μ₀ n) x)
          ∂(mirrorDescent F η μ₀ n : Measure X)) := by
  obtain ⟨hρn, hint_n⟩ := mirrorDescent_admissible hFm hFB hρ₀ hint₀ n
  set μn := mirrorDescent F η μ₀ n
  have hstep : (mirrorDescent F η μ₀ (n + 1) : Measure X) =
      (μn : Measure X).tilted (fun x ↦ -η * F μn x) :=
    mdStep_toMeasure_eq μn hFm hFB
  have hfρ : Integrable (fun x ↦ -η * F μn x) (ρ : Measure X) :=
    (integrable_of_abs_le ρ (hFm μn) (hFB μn)).const_mul (-η)
  have hfμ : Integrable (fun x ↦ Real.exp (-η * F μn x)) (μn : Measure X) :=
    integrable_exp_mul_of_abs_le μn (hFm μn) (hFB μn) (-η)
  unfold kl
  rw [hstep, integral_llr_tilted_right hρn hfρ hfμ hint_n, integral_const_mul]
  ring

private lemma kl_step_self_admissible {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B) (μ : ProbabilityMeasure X) :
    (mdStep F η μ : Measure X) ≪ (μ : Measure X) ∧
      Integrable (llr (mdStep F η μ : Measure X) (μ : Measure X))
        (mdStep F η μ : Measure X) ∧
      kl (mdStep F η μ) μ =
        -η * ∫ x, F μ x ∂(mdStep F η μ : Measure X) -
          Real.log (∫ x, Real.exp (-η * F μ x) ∂(μ : Measure X)) := by
  have hstep : (mdStep F η μ : Measure X) = (μ : Measure X).tilted (fun x ↦ -η * F μ x) :=
    mdStep_toMeasure_eq μ hFm hFB
  have hf_exp : Integrable (fun x ↦ Real.exp (-η * F μ x)) (μ : Measure X) :=
    integrable_exp_mul_of_abs_le μ (hFm μ) (hFB μ) (-η)
  have hf_meas : AEMeasurable (fun x ↦ -η * F μ x) (μ : Measure X) :=
    ((hFm μ).const_mul (-η)).aemeasurable
  have hac : (mdStep F η μ : Measure X) ≪ (μ : Measure X) := by
    rw [hstep]
    exact tilted_absolutelyContinuous (μ : Measure X) _
  have hae_μ : llr (mdStep F η μ : Measure X) (μ : Measure X) =ᵐ[(μ : Measure X)]
      fun x ↦ -η * F μ x - Real.log (∫ z, Real.exp (-η * F μ z) ∂(μ : Measure X)) := by
    rw [hstep]
    filter_upwards [llr_tilted_left Measure.AbsolutelyContinuous.rfl hf_exp hf_meas,
      llr_self (μ : Measure X)] with x hx hself
    rw [hx, hself]
    simp
  have hae_step :
      llr (mdStep F η μ : Measure X) (μ : Measure X) =ᵐ[(mdStep F η μ : Measure X)]
        fun x ↦ -η * F μ x - Real.log (∫ z, Real.exp (-η * F μ z) ∂(μ : Measure X)) :=
    hac.ae_eq hae_μ
  have hint_rhs : Integrable
      (fun x ↦ -η * F μ x - Real.log (∫ z, Real.exp (-η * F μ z) ∂(μ : Measure X)))
      (mdStep F η μ : Measure X) :=
    ((integrable_of_abs_le (mdStep F η μ) (hFm μ) (hFB μ)).const_mul (-η)).sub
      (integrable_const _)
  refine ⟨hac, (integrable_congr hae_step).mpr hint_rhs, ?_⟩
  unfold kl
  rw [integral_congr_ae hae_step,
    integral_sub ((integrable_of_abs_le (mdStep F η μ) (hFm μ) (hFB μ)).const_mul (-η))
      (integrable_const _),
    integral_const_mul, integral_const]
  simp [probReal_univ]

private lemma mirrorDescent_one_step_le {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X}
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    (n : ℕ) :
    η * (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
        ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) ≤
      kl ρ (mirrorDescent F η μ₀ n) - kl ρ (mirrorDescent F η μ₀ (n + 1)) +
        η ^ 2 * B ^ 2 / 2 := by
  set μn := mirrorDescent F η μ₀ n
  have hid := kl_mirrorDescent_step (η := η) hFm hFB hρ₀ hint₀ n
  have hhoeff := log_integral_exp_mul_le μn (hFm μn) (hFB μn) (-η)
  have hsq : (-η) ^ 2 * B ^ 2 / 2 = η ^ 2 * B ^ 2 / 2 := by ring
  rw [hsq] at hhoeff
  linarith

private lemma three_point_identity {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X}
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    (n : ℕ) :
    η * (∫ x, F (mirrorDescent F η μ₀ n) x
          ∂(mirrorDescent F η μ₀ (n + 1) : Measure X) -
        ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) =
      kl ρ (mirrorDescent F η μ₀ n) - kl ρ (mirrorDescent F η μ₀ (n + 1)) -
        kl (mirrorDescent F η μ₀ (n + 1)) (mirrorDescent F η μ₀ n) := by
  have h1 := kl_mirrorDescent_step (η := η) hFm hFB hρ₀ hint₀ n
  obtain ⟨_, _, h2⟩ := kl_step_self_admissible (η := η) hFm hFB (mirrorDescent F η μ₀ n)
  dsimp only [mirrorDescent] at *
  linarith

private lemma chord_le_of_monotone_potential
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    (hE : HasMixtureDerivative E F Set.univ) (hmono : IsLasryLionsMonotone F Set.univ)
    (μ ρ : ProbabilityMeasure X) :
    E μ - E ρ ≤ ∫ x, F μ x ∂(μ : Measure X) - ∫ x, F μ x ∂(ρ : Measure X) := by
  have h𝒟 : IsMixtureConvex (Set.univ : Set (ProbabilityMeasure X)) :=
    fun _ _ _ _ _ _ ↦ Set.mem_univ _
  have hconv : IsMixtureConvexFunctional E Set.univ :=
    (mixture_convex_iff_lasry_lions_monotone h𝒟 hE).mpr hmono
  have hφ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ E (probMix μ ρ t)) :=
    hconv (Set.mem_univ μ) (Set.mem_univ ρ)
  obtain ⟨_, hderiv⟩ := hE (Set.mem_univ μ) (Set.mem_univ ρ)
  let φ (t : ℝ) : ℝ := E (probMix μ ρ t)
  let d0 : ℝ := ∫ x, F μ x ∂(ρ : Measure X) - ∫ x, F μ x ∂(μ : Measure X)
  have hd_φ : HasDerivWithinAt φ d0 (Icc (0 : ℝ) 1) 0 := by
    simpa only [probMix_zero] using hderiv 0 (by simp)
  have hslope : Tendsto (slope φ 0) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 d0) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd_φ).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
        ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩)
  have hle_chord : ∀ t ∈ Ioo (0 : ℝ) 1, slope φ 0 t ≤ φ 1 - φ 0 := by
    intro t ht
    have hc := hφ_conv.2 (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
    rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
    linarith
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm]
    exact closure_Ioo (by norm_num : (0 : ℝ) ≠ 1) ▸ (by simp : (0 : ℝ) ∈ Icc 0 1)
  have hd_le : d0 ≤ φ 1 - φ 0 :=
    le_of_tendsto hslope (eventually_nhdsWithin_of_forall hle_chord)
  have hφ0 : φ 0 = E μ := by dsimp only [φ]; rw [probMix_zero]
  have hφ1 : φ 1 = E ρ := by dsimp only [φ]; rw [probMix_one]
  linarith

private lemma potential_measureAverage_le
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    (hE : HasMixtureDerivative E F Set.univ) (hmono : IsLasryLionsMonotone F Set.univ)
    (seq : ℕ → ProbabilityMeasure X) :
    ∀ N : ℕ, 0 < N →
      E (measureAverage seq N) ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, E (seq n)
  | 0, h0 => absurd h0 (lt_irrefl 0)
  | 1, _ => by
    simp [measureAverage, probMix_one]
  | n + 2, _ => by
    have h𝒟 : IsMixtureConvex (Set.univ : Set (ProbabilityMeasure X)) :=
      fun _ _ _ _ _ _ ↦ Set.mem_univ _
    have hconv : IsMixtureConvexFunctional E Set.univ :=
      (mixture_convex_iff_lasry_lions_monotone h𝒟 hE).mpr hmono
    have ih := potential_measureAverage_le hE hmono seq (n + 1) (Nat.succ_pos n)
    push_cast at ih
    set μ := measureAverage seq (n + 1)
    set ν := seq (n + 1)
    set t : ℝ := 1 / ((n : ℝ) + 2)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      linarith
    have hφ := (hconv (Set.mem_univ μ) (Set.mem_univ ν)).2
      (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, probMix_zero, probMix_one] at hφ
    change E (probMix μ ν (1 / (((n + 1 : ℕ) : ℝ) + 1))) ≤ _
    have heq_t : 1 / (((n + 1 : ℕ) : ℝ) + 1) = t := by dsimp [t]; push_cast; ring
    rw [heq_t, Finset.sum_range_succ]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hcomb : (1 - t) * E μ + t * E ν ≤
        (1 - t) * ((1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), E (seq k)) + t * E ν :=
      add_le_add (mul_le_mul_of_nonneg_left ih h1t) le_rfl
    have hlin :
        (1 - t) * ((1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), E (seq k)) + t * E ν =
          (1 / ((n : ℝ) + 2)) * (∑ k ∈ Finset.range (n + 1), E (seq k) + E ν) := by
      dsimp [t]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    have hcast : (1 / (((n + 2 : ℕ) : ℝ))) = 1 / ((n : ℝ) + 2) := by push_cast; ring
    rw [hcast]
    exact hφ.trans (hcomb.trans_eq hlin)

end Helpers

section MainConvergence

variable {X : Type*} [MeasurableSpace X]

/-- **Regret bound for entropic mirror descent on measurable spaces (`[beck2003]`).**
For any bounded measurable loss field `F` with `|F μ x| ≤ B`, fixed step size `η > 0`, and
comparator `ρ ≪ μ₀` with `Integrable (llr ρ μ₀) ρ`, the cumulative linearized regret over
`N` steps is at most `kl ρ μ₀ / η + N * η * B² / 2`.
This differs from `[beck2003]` by replacing the finite-dimensional simplex Bregman divergence
with the Kullback-Leibler divergence `kl` on an arbitrary measurable space `(X, ℱ)`, using
Hoeffding's lemma on the tilted log-partition function. -/
@[main_result, cite beck2003 "Section 4 (Mirror descent telescoping regret bound)"
  (relation := adapted),
  convergence (problem := general) (algorithm := mirrorDescent) (mode := regret)
    (rate := "kl(ρ, μ₀)/η + NηB²/2 cumulative regret on arbitrary measurable spaces")]
theorem mirrorDescent_regret_le {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hη : 0 < η)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
          ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) ≤
      kl ρ μ₀ / η + (N : ℝ) * η * B ^ 2 / 2 := by
  have hsum : η * ∑ n ∈ Finset.range N,
      (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
        ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) ≤
      kl ρ μ₀ - kl ρ (mirrorDescent F η μ₀ N) + (N : ℝ) * (η ^ 2 * B ^ 2 / 2) := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.range N,
          η * (∫ x, F (mirrorDescent F η μ₀ n) x
              ∂(mirrorDescent F η μ₀ n : Measure X) -
            ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X))
        ≤ ∑ n ∈ Finset.range N,
            (kl ρ (mirrorDescent F η μ₀ n) - kl ρ (mirrorDescent F η μ₀ (n + 1)) +
              η ^ 2 * B ^ 2 / 2) :=
          Finset.sum_le_sum fun n _ ↦ mirrorDescent_one_step_le hFm hFB hρ₀ hint₀ n
      _ = (∑ n ∈ Finset.range N,
            (kl ρ (mirrorDescent F η μ₀ n) - kl ρ (mirrorDescent F η μ₀ (n + 1)))) +
            ∑ _ ∈ Finset.range N, (η ^ 2 * B ^ 2 / 2) := Finset.sum_add_distrib
      _ = (kl ρ (mirrorDescent F η μ₀ 0) - kl ρ (mirrorDescent F η μ₀ N)) +
            (N : ℝ) * (η ^ 2 * B ^ 2 / 2) := by
          rw [Finset.sum_range_sub' (fun n ↦ kl ρ (mirrorDescent F η μ₀ n)) N,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = kl ρ μ₀ - kl ρ (mirrorDescent F η μ₀ N) + (N : ℝ) * (η ^ 2 * B ^ 2 / 2) := rfl
  obtain ⟨hρN, hintN⟩ := mirrorDescent_admissible (η := η) hFm hFB hρ₀ hint₀ N
  have hklN : 0 ≤ kl ρ (mirrorDescent F η μ₀ N) := kl_nonneg hρN hintN
  have hηsum : η * ∑ n ∈ Finset.range N,
      (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
        ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) ≤
      kl ρ μ₀ + (N : ℝ) * (η ^ 2 * B ^ 2 / 2) := by linarith
  have hdiv := (le_div_iff₀' hη).mpr hηsum
  calc ∑ n ∈ Finset.range N,
        (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
          ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X))
      ≤ (kl ρ μ₀ + (N : ℝ) * (η ^ 2 * B ^ 2 / 2)) / η := hdiv
    _ = kl ρ μ₀ / η + (N : ℝ) * η * B ^ 2 / 2 := by
        have hη_ne : η ≠ 0 := hη.ne'
        field_simp

/-- **Averaged potential error of entropic mirror descent (`[beck2003]`).**
When `E` has mixture derivative `F` and `F` is Lasry-Lions monotone, the Cesàro average
`mdAverage F η μ₀ N` (`N ≥ 1`) satisfies
`E(μ̄_N) - E(ρ) ≤ kl ρ μ₀ / (η * N) + η * B² / 2`.
This differs from `[beck2003]` by operating on arbitrary probability measures with mixture
convexity induced by Lasry-Lions monotonicity and KL divergence regularization. -/
@[main_result, cite beck2003 "Theorem 4.2 (Convergence rate of mirror descent)"
  (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := ergodic)
    (rate := "kl(ρ, μ₀)/(ηN) + ηB²/2 averaged potential error")]
theorem mirrorDescent_averaged_potential_gap_le
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hη : 0 < η)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hE : HasMixtureDerivative E F Set.univ) (hmono : IsLasryLionsMonotone F Set.univ)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {N : ℕ} (hN : 0 < N) :
    E (mdAverage F η μ₀ N) - E ρ ≤ kl ρ μ₀ / (η * (N : ℝ)) + η * B ^ 2 / 2 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have havg := potential_measureAverage_le hE hmono (mirrorDescent F η μ₀) N hN
  have hreg := mirrorDescent_regret_le hη hFm hFB hρ₀ hint₀ N
  have hchord : ∑ n ∈ Finset.range N, (E (mirrorDescent F η μ₀ n) - E ρ) ≤
      ∑ n ∈ Finset.range N,
        (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
          ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) :=
    Finset.sum_le_sum fun n _ ↦ chord_le_of_monotone_potential hE hmono _ ρ
  have hsumE : ∑ n ∈ Finset.range N, (E (mirrorDescent F η μ₀ n) - E ρ) =
      (∑ n ∈ Finset.range N, E (mirrorDescent F η μ₀ n)) - (N : ℝ) * E ρ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, E (mirrorDescent F η μ₀ n) - E ρ ≤
      kl ρ μ₀ / (η * (N : ℝ)) + η * B ^ 2 / 2 := by
    have h1 :
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (E (mirrorDescent F η μ₀ n) - E ρ) ≤
          (1 / (N : ℝ)) * (kl ρ μ₀ / η + (N : ℝ) * η * B ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (hchord.trans hreg) (by positivity)
    have hL :
        (1 / (N : ℝ)) * ((∑ n ∈ Finset.range N, E (mirrorDescent F η μ₀ n)) -
            (N : ℝ) * E ρ) =
          (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, E (mirrorDescent F η μ₀ n) - E ρ := by
      have hN_ne : (N : ℝ) ≠ 0 := hNR.ne'
      field_simp
    have hR : (1 / (N : ℝ)) * (kl ρ μ₀ / η + (N : ℝ) * η * B ^ 2 / 2) =
        kl ρ μ₀ / (η * (N : ℝ)) + η * B ^ 2 / 2 := by
      have hN_ne : (N : ℝ) ≠ 0 := hNR.ne'
      have hη_ne : η ≠ 0 := hη.ne'
      field_simp
    rw [hsumE, hL, hR] at h1
    exact h1
  exact (sub_le_sub_right havg (E ρ)).trans hle

/-- **`O(1/√N)` averaged potential error for entropic mirror descent (`[beck2003]`).**
With horizon-dependent step size `η = c / √N` (`c > 0`, `N ≥ 1`), the Cesàro average achieves
`E(μ̄_N) - E(ρ) ≤ (kl ρ μ₀ / c + c * B² / 2) / √N`.
This differs from `[beck2003]` by adapting the `O(1/√N)` mirror step schedule to probability
measures with KL divergence on an arbitrary measurable space. -/
@[main_result, cite beck2003 "Theorem 4.2 (O(1/√N) step-size scaling)" (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := ergodic)
    (rate := "O(1/sqrt(N)) averaged potential error with step size c / sqrt(N)")]
theorem mirrorDescent_averaged_potential_gap_sqrt_le
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ} {c B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hc : 0 < c)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hE : HasMixtureDerivative E F Set.univ) (hmono : IsLasryLionsMonotone F Set.univ)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {N : ℕ} (hN : 0 < N) :
    E (mdAverage F (c / Real.sqrt N) μ₀ N) - E ρ ≤
      (kl ρ μ₀ / c + c * B ^ 2 / 2) / Real.sqrt N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hη : 0 < c / Real.sqrt N := div_pos hc hsN
  have h := mirrorDescent_averaged_potential_gap_le hη hFm hFB hE hmono hρ₀ hint₀ hN
  have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNR.le
  have hden : c / Real.sqrt N * (N : ℝ) = c * Real.sqrt N := by
    calc c / Real.sqrt N * (N : ℝ)
        = c / Real.sqrt N * Real.sqrt N ^ 2 := by rw [Real.sq_sqrt hNR.le]
      _ = c * Real.sqrt N := by
          have hs_ne : Real.sqrt N ≠ 0 := hsN.ne'
          field_simp
  have hrhs : kl ρ μ₀ / (c / Real.sqrt N * (N : ℝ)) + c / Real.sqrt N * B ^ 2 / 2 =
      (kl ρ μ₀ / c + c * B ^ 2 / 2) / Real.sqrt N := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hs_ne : Real.sqrt N ≠ 0 := hsN.ne'
    rw [hden]
    field_simp
  exact h.trans_eq hrhs

/-- **Best-iterate potential error of entropic mirror descent (`[beck2003]`).**
Under the hypotheses of `mirrorDescent_averaged_potential_gap_le`, at least one iterate `n < N`
(`N ≥ 1`) satisfies `E(μ_n) - E(ρ) ≤ kl ρ μ₀ / (η * N) + η * B² / 2`.
This differs from `[beck2003]` by working on probability measures over an arbitrary measurable
space via mixture convexity. -/
@[main_result, cite beck2003 "Theorem 4.2 (Best-iterate potential bound)" (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := bestIterate)
    (rate := "kl(ρ, μ₀)/(ηN) + ηB²/2 best-iterate potential error")]
theorem mirrorDescent_best_iterate_potential_gap_le
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hη : 0 < η)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hE : HasMixtureDerivative E F Set.univ) (hmono : IsLasryLionsMonotone F Set.univ)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {N : ℕ} (hN : 0 < N) :
    ∃ n < N, E (mirrorDescent F η μ₀ n) - E ρ ≤
      kl ρ μ₀ / (η * (N : ℝ)) + η * B ^ 2 / 2 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hreg := mirrorDescent_regret_le hη hFm hFB hρ₀ hint₀ N
  have hchord : ∑ n ∈ Finset.range N, (E (mirrorDescent F η μ₀ n) - E ρ) ≤
      ∑ n ∈ Finset.range N,
        (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
          ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) :=
    Finset.sum_le_sum fun n _ ↦ chord_le_of_monotone_potential hE hmono _ ρ
  set bound : ℝ := kl ρ μ₀ / (η * (N : ℝ)) + η * B ^ 2 / 2
  have hsum_le :
      ∑ n ∈ Finset.range N, (E (mirrorDescent F η μ₀ n) - E ρ) ≤ (N : ℝ) * bound := by
    refine (hchord.trans hreg).trans_eq ?_
    have hN_ne : (N : ℝ) ≠ 0 := hNR.ne'
    have hη_ne : η ≠ 0 := hη.ne'
    dsimp [bound]
    field_simp
  by_contra hall
  push Not at hall
  have hlt :
      (N : ℝ) * bound < ∑ n ∈ Finset.range N, (E (mirrorDescent F η μ₀ n) - E ρ) := by
    calc (N : ℝ) * bound = ∑ _ ∈ Finset.range N, bound := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ < ∑ n ∈ Finset.range N, (E (mirrorDescent F η μ₀ n) - E ρ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩
            fun n hn ↦ hall n (Finset.mem_range.mp hn)
  linarith

/-- **`O(1/√N)` best-iterate potential error of entropic mirror descent (`[beck2003]`).**
With `η = c / √N`, some iterate `n < N` achieves potential error at most
`(kl ρ μ₀ / c + c * B² / 2) / √N`.
This differs from `[beck2003]` by adapting the `O(1/√N)` best-iterate bound to entropic
mirror descent on probability measures. -/
@[cite beck2003 "Theorem 4.2 (O(1/√N) best-iterate rate)" (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := bestIterate)
    (rate := "O(1/sqrt(N)) best-iterate potential error with step size c / sqrt(N)")]
theorem mirrorDescent_best_iterate_potential_gap_sqrt_le
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ} {c B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hc : 0 < c)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hE : HasMixtureDerivative E F Set.univ) (hmono : IsLasryLionsMonotone F Set.univ)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {N : ℕ} (hN : 0 < N) :
    ∃ n < N, E (mirrorDescent F (c / Real.sqrt N) μ₀ n) - E ρ ≤
      (kl ρ μ₀ / c + c * B ^ 2 / 2) / Real.sqrt N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hη : 0 < c / Real.sqrt N := div_pos hc hsN
  obtain ⟨n, hn, hgap⟩ :=
    mirrorDescent_best_iterate_potential_gap_le hη hFm hFB hE hmono hρ₀ hint₀ hN
  have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNR.le
  have hden : c / Real.sqrt N * (N : ℝ) = c * Real.sqrt N := by
    calc c / Real.sqrt N * (N : ℝ)
        = c / Real.sqrt N * Real.sqrt N ^ 2 := by rw [Real.sq_sqrt hNR.le]
      _ = c * Real.sqrt N := by
          have hs_ne : Real.sqrt N ≠ 0 := hsN.ne'
          field_simp
  have hrhs : kl ρ μ₀ / (c / Real.sqrt N * (N : ℝ)) + c / Real.sqrt N * B ^ 2 / 2 =
      (kl ρ μ₀ / c + c * B ^ 2 / 2) / Real.sqrt N := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hs_ne : Real.sqrt N ≠ 0 := hsN.ne'
    rw [hden]
    field_simp
  exact ⟨n, hn, hgap.trans_eq hrhs⟩

/-- **Averaged weak variational-inequality gap for Lasry-Lions monotone games (`[perolat2022]`).**
Without assuming any potential `E`, if `F` is Lasry-Lions monotone on `ProbabilityMeasure X`,
then for every comparator `ρ ≪ μ₀` with `Integrable (llr ρ μ₀) ρ` and every `N ≥ 1`,
`∫ F(ρ) dμ̄_N - ∫ F(ρ) dρ ≤ kl ρ μ₀ / (η * N) + η * B² / 2`.
This differs from `[perolat2022]` by formalizing the continuous-time/discrete-time mirror
monotonicity reduction on an arbitrary measurable state space `(X, ℱ)` without finite-state
or policy-simplex structure. -/
@[main_result, cite perolat2022 "Theorem 1 (Online mirror descent for monotone MFGs)"
  (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorDescent) (mode := ergodic)
    (rate := "kl(ρ, μ₀)/(ηN) + ηB²/2 averaged weak VI gap")]
theorem mirrorDescent_averaged_vi_gap_le
    {F : ProbabilityMeasure X → X → ℝ} {η B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hη : 0 < η)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hmono : IsLasryLionsMonotone F Set.univ)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {N : ℕ} (hN : 0 < N) :
    ∫ x, F ρ x ∂(mdAverage F η μ₀ N : Measure X) - ∫ x, F ρ x ∂(ρ : Measure X) ≤
      kl ρ μ₀ / (η * (N : ℝ)) + η * B ^ 2 / 2 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have havg : ∫ x, F ρ x ∂(mdAverage F η μ₀ N : Measure X) =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        ∫ x, F ρ x ∂(mirrorDescent F η μ₀ n : Measure X) :=
    integral_measureAverage (mirrorDescent F η μ₀) (hFm ρ) (hFB ρ) N hN
  have hvi : ∑ n ∈ Finset.range N,
      (∫ x, F ρ x ∂(mirrorDescent F η μ₀ n : Measure X) -
        ∫ x, F ρ x ∂(ρ : Measure X)) ≤
      ∑ n ∈ Finset.range N,
        (∫ x, F (mirrorDescent F η μ₀ n) x ∂(mirrorDescent F η μ₀ n : Measure X) -
          ∫ x, F (mirrorDescent F η μ₀ n) x ∂(ρ : Measure X)) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hll : 0 ≤ llPairing F (mirrorDescent F η μ₀ n) ρ :=
      hmono (Set.mem_univ _) (Set.mem_univ _)
    unfold llPairing at hll
    linarith
  have hreg := mirrorDescent_regret_le hη hFm hFB hρ₀ hint₀ N
  have hmul := mul_le_mul_of_nonneg_left (hvi.trans hreg) (by positivity : 0 ≤ 1 / (N : ℝ))
  have hL : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        (∫ x, F ρ x ∂(mirrorDescent F η μ₀ n : Measure X) -
          ∫ x, F ρ x ∂(ρ : Measure X)) =
      ∫ x, F ρ x ∂(mdAverage F η μ₀ N : Measure X) -
        ∫ x, F ρ x ∂(ρ : Measure X) := by
    rw [havg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := hNR.ne'
    field_simp
  have hR : (1 / (N : ℝ)) * (kl ρ μ₀ / η + (N : ℝ) * η * B ^ 2 / 2) =
      kl ρ μ₀ / (η * (N : ℝ)) + η * B ^ 2 / 2 := by
    have hN_ne : (N : ℝ) ≠ 0 := hNR.ne'
    have hη_ne : η ≠ 0 := hη.ne'
    field_simp
  rwa [hL, hR] at hmul

/-- **`O(1/√N)` averaged weak VI gap for Lasry-Lions monotone games (`[perolat2022]`).**
With step size `η = c / √N` (`c > 0`, `N ≥ 1`), the Cesàro average achieves weak VI gap at
most `(kl ρ μ₀ / c + c * B² / 2) / √N`.
This differs from `[perolat2022]` by establishing the discrete-time `O(1/√N)` weak VI rate
for Lasry-Lions monotone operators on general measurable spaces. -/
@[main_result, cite perolat2022 "Theorem 1 (O(1/√N) ergodic VI gap)" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorDescent) (mode := ergodic)
    (rate := "O(1/sqrt(N)) averaged weak VI gap with step size c / sqrt(N)")]
theorem mirrorDescent_averaged_vi_gap_sqrt_le
    {F : ProbabilityMeasure X → X → ℝ} {c B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hc : 0 < c)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hmono : IsLasryLionsMonotone F Set.univ)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {N : ℕ} (hN : 0 < N) :
    ∫ x, F ρ x ∂(mdAverage F (c / Real.sqrt N) μ₀ N : Measure X) -
        ∫ x, F ρ x ∂(ρ : Measure X) ≤
      (kl ρ μ₀ / c + c * B ^ 2 / 2) / Real.sqrt N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hη : 0 < c / Real.sqrt N := div_pos hc hsN
  have h := mirrorDescent_averaged_vi_gap_le hη hFm hFB hmono hρ₀ hint₀ hN
  have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNR.le
  have hden : c / Real.sqrt N * (N : ℝ) = c * Real.sqrt N := by
    calc c / Real.sqrt N * (N : ℝ)
        = c / Real.sqrt N * Real.sqrt N ^ 2 := by rw [Real.sq_sqrt hNR.le]
      _ = c * Real.sqrt N := by
          have hs_ne : Real.sqrt N ≠ 0 := hsN.ne'
          field_simp
  have hrhs : kl ρ μ₀ / (c / Real.sqrt N * (N : ℝ)) + c / Real.sqrt N * B ^ 2 / 2 =
      (kl ρ μ₀ / c + c * B ^ 2 / 2) / Real.sqrt N := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hs_ne : Real.sqrt N ≠ 0 := hsN.ne'
    rw [hden]
    field_simp
  exact h.trans_eq hrhs

/-- **`O(1/n)` last-iterate potential error under relative smoothness (`[lu2018]`).**
When `E` has mixture derivative `F`, `F` is Lasry-Lions monotone, and `E` is `L`-smooth
relative to `kl`, every step size `η > 0` with `η * L ≤ 1` guarantees monotone potential
decrease and the last-iterate rate `E(μ_n) - E(ρ) ≤ kl ρ μ₀ / (η * n)` for `n ≥ 1`.
This differs from `[lu2018]`, Theorem 3.1, by working on probability measures over an arbitrary
measurable space with Kullback-Leibler divergence `kl` instead of a finite-dimensional Legendre
Bregman function. -/
@[main_result, cite lu2018 "Theorem 3.1 (Relatively smooth convex mirror descent)"
  (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := lastIterate)
    (rate := "O(1/n) last-iterate potential error under relative smoothness")]
theorem mirrorDescent_relative_smooth_last_iterate_le
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ} {η L B : ℝ}
    {μ₀ ρ : ProbabilityMeasure X} (hη : 0 < η) (hηL : η * L ≤ 1)
    (hFm : ∀ ν, Measurable (F ν)) (hFB : ∀ ν x, |F ν x| ≤ B)
    (hE : HasMixtureDerivative E F Set.univ) (hmono : IsLasryLionsMonotone F Set.univ)
    (hsmooth : ∀ μ ν : ProbabilityMeasure X,
      (ν : Measure X) ≪ (μ : Measure X) →
      Integrable (llr (ν : Measure X) (μ : Measure X)) (ν : Measure X) →
      E ν ≤ E μ +
        (∫ x, F μ x ∂(ν : Measure X) - ∫ x, F μ x ∂(μ : Measure X)) + L * kl ν μ)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {n : ℕ} (hn : 0 < n) :
    E (mirrorDescent F η μ₀ n) - E ρ ≤ kl ρ μ₀ / (η * (n : ℝ)) := by
  have hdec :
      ∀ k : ℕ, E (mirrorDescent F η μ₀ (k + 1)) ≤ E (mirrorDescent F η μ₀ k) := by
    intro k
    set μk := mirrorDescent F η μ₀ k
    set μk1 := mirrorDescent F η μ₀ (k + 1)
    obtain ⟨hac_10, hint_10, _⟩ := kl_step_self_admissible (η := η) hFm hFB μk
    change (μk1 : Measure X) ≪ (μk : Measure X) at hac_10
    change Integrable (llr (μk1 : Measure X) (μk : Measure X)) (μk1 : Measure X) at hint_10
    have hsm := hsmooth μk μk1 hac_10 hint_10
    have hkl_10_nn : 0 ≤ kl μk1 μk := kl_nonneg hac_10 hint_10
    have hLkl : L * kl μk1 μk ≤ (1 / η) * kl μk1 μk := by
      apply mul_le_mul_of_nonneg_right _ hkl_10_nn
      exact (le_div_iff₀' hη).mpr hηL
    have h3pt := three_point_identity (η := η) (μ₀ := μk) (ρ := μk)
      hFm hFB Measure.AbsolutelyContinuous.rfl
      ((integrable_congr (llr_self (μk : Measure X))).mpr (integrable_zero _ _ _)) 0
    change η * (∫ x, F μk x ∂(μk1 : Measure X) - ∫ x, F μk x ∂(μk : Measure X)) =
        kl μk μk - kl μk μk1 - kl μk1 μk at h3pt
    rw [kl_self] at h3pt
    have hstep0 : (μk1 : Measure X) = (μk : Measure X).tilted (fun x ↦ -η * F μk x) :=
      mdStep_toMeasure_eq μk hFm hFB
    have hfμk : Integrable (fun x ↦ Real.exp (-η * F μk x)) (μk : Measure X) :=
      integrable_exp_mul_of_abs_le μk (hFm μk) (hFB μk) (-η)
    have hfμk' : Integrable (fun x ↦ -η * F μk x) (μk : Measure X) :=
      (integrable_of_abs_le μk (hFm μk) (hFB μk)).const_mul (-η)
    have hac_01 : (μk : Measure X) ≪ (μk1 : Measure X) := by
      rw [hstep0]
      exact absolutelyContinuous_tilted hfμk
    have hint_01 : Integrable (llr (μk : Measure X) (μk1 : Measure X)) (μk : Measure X) := by
      rw [hstep0]
      exact integrable_llr_tilted_right Measure.AbsolutelyContinuous.rfl hfμk'
        ((integrable_congr (llr_self (μk : Measure X))).mpr (integrable_zero _ _ _)) hfμk
    have hkl_01_nn : 0 ≤ kl μk μk1 := kl_nonneg hac_01 hint_01
    have hη_sm : η * (E μk1 - E μk) ≤
        η * (∫ x, F μk x ∂(μk1 : Measure X) -
          ∫ x, F μk x ∂(μk : Measure X)) + kl μk1 μk := by
      have h1 : η * (E μk1 - E μk) ≤
          η * ((∫ x, F μk x ∂(μk1 : Measure X) - ∫ x, F μk x ∂(μk : Measure X)) +
            (1 / η) * kl μk1 μk) := by
        apply mul_le_mul_of_nonneg_left _ hη.le
        linarith
      have hη_ne : η ≠ 0 := hη.ne'
      calc η * (E μk1 - E μk) ≤
            η * ((∫ x, F μk x ∂(μk1 : Measure X) - ∫ x, F μk x ∂(μk : Measure X)) +
              (1 / η) * kl μk1 μk) := h1
        _ = η * (∫ x, F μk x ∂(μk1 : Measure X) - ∫ x, F μk x ∂(μk : Measure X)) +
              kl μk1 μk := by field_simp
    have hneg : η * (E μk1 - E μk) ≤ 0 := by linarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hneg hη)
  have hanti : ∀ j k : ℕ, j ≤ k →
      E (mirrorDescent F η μ₀ k) ≤ E (mirrorDescent F η μ₀ j) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hdec m).trans ih
  have htele : ∀ k : ℕ,
      η * (E (mirrorDescent F η μ₀ (k + 1)) - E ρ) ≤
        kl ρ (mirrorDescent F η μ₀ k) - kl ρ (mirrorDescent F η μ₀ (k + 1)) := by
    intro k
    set μk := mirrorDescent F η μ₀ k
    set μk1 := mirrorDescent F η μ₀ (k + 1)
    obtain ⟨hac_10, hint_10, _⟩ := kl_step_self_admissible (η := η) hFm hFB μk
    change (μk1 : Measure X) ≪ (μk : Measure X) at hac_10
    change Integrable (llr (μk1 : Measure X) (μk : Measure X)) (μk1 : Measure X) at hint_10
    have hsm := hsmooth μk μk1 hac_10 hint_10
    have hchord := chord_le_of_monotone_potential hE hmono μk ρ
    have hkl_10_nn : 0 ≤ kl μk1 μk := kl_nonneg hac_10 hint_10
    have hLkl : L * kl μk1 μk ≤ (1 / η) * kl μk1 μk := by
      apply mul_le_mul_of_nonneg_right _ hkl_10_nn
      exact (le_div_iff₀' hη).mpr hηL
    have h3pt := three_point_identity (η := η) hFm hFB hρ₀ hint₀ k
    have h1 : η * (E μk1 - E ρ) ≤
        η * ((∫ x, F μk x ∂(μk1 : Measure X) - ∫ x, F μk x ∂(ρ : Measure X)) +
          (1 / η) * kl μk1 μk) := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      linarith
    have hη_ne : η ≠ 0 := hη.ne'
    have h2 : η * ((∫ x, F μk x ∂(μk1 : Measure X) - ∫ x, F μk x ∂(ρ : Measure X)) +
          (1 / η) * kl μk1 μk) =
        η * (∫ x, F μk x ∂(μk1 : Measure X) -
          ∫ x, F μk x ∂(ρ : Measure X)) + kl μk1 μk := by
      field_simp
    linarith
  have hsum : η * ((n : ℝ) * (E (mirrorDescent F η μ₀ n) - E ρ)) ≤ kl ρ μ₀ := by
    have h1 : (n : ℝ) * (E (mirrorDescent F η μ₀ n) - E ρ) ≤
        ∑ k ∈ Finset.range n, (E (mirrorDescent F η μ₀ (k + 1)) - E ρ) := by
      calc (n : ℝ) * (E (mirrorDescent F η μ₀ n) - E ρ)
          = ∑ _ ∈ Finset.range n, (E (mirrorDescent F η μ₀ n) - E ρ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n, (E (mirrorDescent F η μ₀ (k + 1)) - E ρ) :=
            Finset.sum_le_sum fun k hk ↦
              sub_le_sub_right (hanti (k + 1) n (Finset.mem_range.mp hk)) (E ρ)
    have h2 : η * ∑ k ∈ Finset.range n, (E (mirrorDescent F η μ₀ (k + 1)) - E ρ) ≤
        kl ρ μ₀ - kl ρ (mirrorDescent F η μ₀ n) := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range n, η * (E (mirrorDescent F η μ₀ (k + 1)) - E ρ)
          ≤ ∑ k ∈ Finset.range n,
              (kl ρ (mirrorDescent F η μ₀ k) - kl ρ (mirrorDescent F η μ₀ (k + 1))) :=
            Finset.sum_le_sum fun k _ ↦ htele k
        _ = kl ρ (mirrorDescent F η μ₀ 0) - kl ρ (mirrorDescent F η μ₀ n) :=
            Finset.sum_range_sub' (fun k ↦ kl ρ (mirrorDescent F η μ₀ k)) n
        _ = kl ρ μ₀ - kl ρ (mirrorDescent F η μ₀ n) := rfl
    obtain ⟨hρn, hintn⟩ := mirrorDescent_admissible (η := η) hFm hFB hρ₀ hint₀ n
    have hkln : 0 ≤ kl ρ (mirrorDescent F η μ₀ n) := kl_nonneg hρn hintn
    have hmul := mul_le_mul_of_nonneg_left h1 hη.le
    linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hηn : 0 < η * (n : ℝ) := mul_pos hη hnR
  rw [← mul_assoc] at hsum
  exact (le_div_iff₀' hηn).mpr hsum

end MainConvergence

section NonVacuity

variable {X : Type*} [MeasurableSpace X]

private theorem transport_ineq {ν μ : ProbabilityMeasure X} {g : X → ℝ} {Bg : ℝ}
    (hνμ : (ν : Measure X) ≪ (μ : Measure X))
    (hint : Integrable (llr (ν : Measure X) (μ : Measure X)) (ν : Measure X))
    (hgm : Measurable g) (hgB : ∀ x, |g x| ≤ Bg) :
    (∫ x, g x ∂(ν : Measure X) - ∫ x, g x ∂(μ : Measure X)) ^ 2 ≤
      2 * Bg ^ 2 * kl ν μ := by
  set Δ : ℝ := ∫ x, g x ∂(ν : Measure X) - ∫ x, g x ∂(μ : Measure X)
  have hBg0 : 0 ≤ Bg := nonneg_of_abs_le ν hgB
  have hdv : ∀ lam : ℝ, lam * Δ - lam ^ 2 * Bg ^ 2 / 2 ≤ kl ν μ := by
    intro lam
    have hexp : Integrable (fun x ↦ Real.exp (lam * g x)) (μ : Measure X) :=
      integrable_exp_mul_of_abs_le μ hgm hgB lam
    let μlam : ProbabilityMeasure X :=
      ⟨(μ : Measure X).tilted (fun x ↦ lam * g x), isProbabilityMeasure_tilted hexp⟩
    have hac : (ν : Measure X) ≪ (μlam : Measure X) :=
      hνμ.trans (absolutelyContinuous_tilted hexp)
    have hfν : Integrable (fun x ↦ lam * g x) (ν : Measure X) :=
      (integrable_of_abs_le ν hgm hgB).const_mul lam
    have hint_lam : Integrable (llr (ν : Measure X) (μlam : Measure X)) (ν : Measure X) :=
      integrable_llr_tilted_right hνμ hfν hint hexp
    have hgibbs : 0 ≤ kl ν μlam := kl_nonneg hac hint_lam
    have hkl_eq : kl ν μlam = kl ν μ - lam * ∫ x, g x ∂(ν : Measure X) +
        Real.log (∫ x, Real.exp (lam * g x) ∂(μ : Measure X)) := by
      unfold kl
      change ∫ x, llr (ν : Measure X) ((μ : Measure X).tilted (fun x ↦ lam * g x)) x
        ∂(ν : Measure X) = _
      rw [integral_llr_tilted_right hνμ hfν hexp hint, integral_const_mul]
    have hhoeff := log_integral_exp_mul_le μ hgm hgB lam
    dsimp [Δ]
    linarith
  rcases eq_or_lt_of_le hBg0 with h0 | hpos
  · have hΔ0 : Δ = 0 := by
      have hg0 : ∀ x, g x = 0 := fun x ↦ abs_nonpos_iff.mp (h0 ▸ hgB x)
      simp [Δ, hg0]
    rw [hΔ0, ← h0]
    norm_num
  · have hopt := hdv (Δ / Bg ^ 2)
    have hB2_pos : 0 < Bg ^ 2 := sq_pos_of_pos hpos
    have hB2_ne : Bg ^ 2 ≠ 0 := hB2_pos.ne'
    have hid : (Δ / Bg ^ 2) * Δ - (Δ / Bg ^ 2) ^ 2 * Bg ^ 2 / 2 = Δ ^ 2 / (2 * Bg ^ 2) := by
      field_simp
      ring
    rw [hid, div_le_iff₀ (by positivity)] at hopt
    linarith

private theorem quadraticMoment_isLasryLionsMonotone
    (g : X → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsLasryLionsMonotone
      (fun μ x ↦ κ * (∫ y, g y ∂(μ : Measure X)) * g x) Set.univ := by
  intro μ ν _ _
  have hll : llPairing (fun η x ↦ κ * (∫ y, g y ∂(η : Measure X)) * g x) μ ν =
      κ * (∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)) ^ 2 := by
    unfold llPairing
    simp only [mul_assoc, integral_const_mul]
    ring
  rw [hll]
  exact mul_nonneg hκ (sq_nonneg _)

private theorem quadraticMoment_hasMixtureDerivative
    (g : X → ℝ) {Bg κ : ℝ} (hgm : Measurable g) (hgB : ∀ x, |g x| ≤ Bg) :
    HasMixtureDerivative
      (fun μ ↦ (κ / 2) * (∫ x, g x ∂(μ : Measure X)) ^ 2)
      (fun μ x ↦ κ * (∫ y, g y ∂(μ : Measure X)) * g x)
      Set.univ := by
  intro μ ν _ _
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · exact ⟨(integrable_of_abs_le μ hgm hgB).const_mul _,
      (integrable_of_abs_le ν hgm hgB).const_mul _⟩
  · set mμ : ℝ := ∫ x, g x ∂(μ : Measure X)
    set mν : ℝ := ∫ x, g x ∂(ν : Measure X)
    have hintμ : Integrable g (μ : Measure X) := integrable_of_abs_le μ hgm hgB
    have hintν : Integrable g (ν : Measure X) := integrable_of_abs_le ν hgm hgB
    let ψ : ℝ → ℝ := fun s ↦ (κ / 2) * ((1 - s) * mμ + s * mν) ^ 2
    have hψ_deriv : HasDerivWithinAt ψ (κ * ((1 - t) * mμ + t * mν) * (mν - mμ))
        (Icc (0 : ℝ) 1) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * mμ + s * mν) (mν - mμ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * mμ) (-1 * mμ) t :=
          ((hasDerivAt_id t).const_sub 1).mul_const mμ
        have h2 : HasDerivAt (fun s : ℝ ↦ s * mν) (1 * mν) t :=
          (hasDerivAt_id t).mul_const mν
        convert h1.add h2 using 1
        ring
      have hsq : HasDerivAt (fun s : ℝ ↦ ((1 - s) * mμ + s * mν) ^ 2)
          (2 * ((1 - t) * mμ + t * mν) ^ 1 * (mν - mμ)) t := hlin.pow 2
      have hmul := hsq.const_mul (κ / 2)
      refine hmul.hasDerivWithinAt.congr_deriv ?_
      ring
    have heq_on : ∀ s ∈ Icc (0 : ℝ) 1,
        (κ / 2) * (∫ x, g x ∂(probMix μ ν s : Measure X)) ^ 2 = ψ s := fun s hs ↦ by
      dsimp [ψ]
      rw [integral_probMix hs hintμ hintν]
    have hder_eq :
        ∫ x, κ * (∫ y, g y ∂(probMix μ ν t : Measure X)) * g x ∂(ν : Measure X) -
          ∫ x, κ * (∫ y, g y ∂(probMix μ ν t : Measure X)) * g x ∂(μ : Measure X) =
          κ * ((1 - t) * mμ + t * mν) * (mν - mμ) := by
      simp only [mul_assoc, integral_const_mul, integral_probMix ht hintμ hintν]
      dsimp [mμ, mν]
      ring
    rw [hder_eq]
    exact hψ_deriv.congr heq_on (heq_on t ht)

private theorem quadraticMoment_relativeSmooth
    (g : X → ℝ) {Bg κ : ℝ} (hκ : 0 ≤ κ)
    (hgm : Measurable g) (hgB : ∀ x, |g x| ≤ Bg) :
    ∀ μ ν : ProbabilityMeasure X,
      (ν : Measure X) ≪ (μ : Measure X) →
      Integrable (llr (ν : Measure X) (μ : Measure X)) (ν : Measure X) →
      (κ / 2) * (∫ x, g x ∂(ν : Measure X)) ^ 2 ≤
        (κ / 2) * (∫ x, g x ∂(μ : Measure X)) ^ 2 +
          (∫ x, κ * (∫ y, g y ∂(μ : Measure X)) * g x ∂(ν : Measure X) -
            ∫ x, κ * (∫ y, g y ∂(μ : Measure X)) * g x ∂(μ : Measure X)) +
          (κ * Bg ^ 2) * kl ν μ := by
  intro μ ν hνμ hint
  have htr := transport_ineq hνμ hint hgm hgB
  set mμ : ℝ := ∫ x, g x ∂(μ : Measure X)
  set mν : ℝ := ∫ x, g x ∂(ν : Measure X)
  have hid : (κ / 2) * mν ^ 2 -
      ((κ / 2) * mμ ^ 2 +
        (∫ x, κ * mμ * g x ∂(ν : Measure X) - ∫ x, κ * mμ * g x ∂(μ : Measure X))) =
      (κ / 2) * (mν - mμ) ^ 2 := by
    simp only [mul_assoc, integral_const_mul]
    dsimp [mμ, mν]
    ring
  have hmul : (κ / 2) * (mν - mμ) ^ 2 ≤ (κ / 2) * (2 * Bg ^ 2 * kl ν μ) :=
    mul_le_mul_of_nonneg_left htr (by positivity)
  have hrhs : (κ / 2) * (2 * Bg ^ 2 * kl ν μ) = (κ * Bg ^ 2) * kl ν μ := by ring
  linarith

/-- **Non-vacuity: `O(1/n)` last-iterate rate for the quadratic moment potential (`[lu2018]`).**
For any bounded measurable observable `g : X → ℝ` with `|g x| ≤ Bg` and coupling `κ ≥ 0`,
the quadratic potential `E μ = (κ / 2) * (∫ g dμ)²` with flat derivative
`F μ x = κ * (∫ g dμ) * g x` is Lasry-Lions monotone, mixture-differentiable, and
`(κ * Bg²)`-smooth relative to `kl` via the Donsker-Varadhan transport inequality.
Consequently, for `0 < η` and `η * (κ * Bg²) ≤ 1`, entropic mirror descent achieves
`E(μ_n) - E(ρ) ≤ kl ρ μ₀ / (η * n)` for all `n ≥ 1`.
This differs from `[lu2018]`, Theorem 3.1, by proving relative smoothness of a nonlinear
mean-field potential on an arbitrary measurable space from a transport inequality. -/
@[main_result, cite lu2018 "Theorem 3.1 & Section 2 (Relatively smooth quadratic potential)"
  (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := lastIterate)
    (rate := "O(1/n) last-iterate potential error for quadratic moment potential")]
theorem quadraticMoment_mirror_descent_last_iterate_le
    {g : X → ℝ} {Bg κ η : ℝ} {μ₀ ρ : ProbabilityMeasure X}
    (hκ : 0 ≤ κ) (hη : 0 < η) (hηL : η * (κ * Bg ^ 2) ≤ 1)
    (hgm : Measurable g) (hgB : ∀ x, |g x| ≤ Bg)
    (hρ₀ : (ρ : Measure X) ≪ (μ₀ : Measure X))
    (hint₀ : Integrable (llr (ρ : Measure X) (μ₀ : Measure X)) (ρ : Measure X))
    {n : ℕ} (hn : 0 < n) :
    let E : ProbabilityMeasure X → ℝ :=
      fun μ ↦ (κ / 2) * (∫ x, g x ∂(μ : Measure X)) ^ 2
    let F : ProbabilityMeasure X → X → ℝ :=
      fun μ x ↦ κ * (∫ y, g y ∂(μ : Measure X)) * g x
    E (mirrorDescent F η μ₀ n) - E ρ ≤ kl ρ μ₀ / (η * (n : ℝ)) := by
  have hBg0 : 0 ≤ Bg := nonneg_of_abs_le μ₀ hgB
  have hFm : ∀ ν : ProbabilityMeasure X,
      Measurable (fun x ↦ κ * (∫ y, g y ∂(ν : Measure X)) * g x) :=
    fun ν ↦ hgm.const_mul _
  have hFB : ∀ (ν : ProbabilityMeasure X) x,
      |κ * (∫ y, g y ∂(ν : Measure X)) * g x| ≤ κ * Bg ^ 2 := by
    intro ν x
    rw [abs_mul, abs_mul, abs_of_nonneg hκ]
    calc κ * |∫ y, g y ∂(ν : Measure X)| * |g x|
        ≤ κ * Bg * Bg := by
          gcongr
          · exact abs_integral_le_of_abs_le ν hgB
          · exact hgB x
      _ = κ * Bg ^ 2 := by ring
  exact mirrorDescent_relative_smooth_last_iterate_le hη hηL hFm hFB
    (quadraticMoment_hasMixtureDerivative g hgm hgB)
    (quadraticMoment_isLasryLionsMonotone g hκ)
    (quadraticMoment_relativeSmooth g hκ hgm hgB)
    hρ₀ hint₀ hn

end NonVacuity

end OptimizationDynamics.MeasureMirrorDescent
