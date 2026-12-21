/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.CongestionAndEfficiency
public import OptimizationDynamics.Game.CorrelatedInfinite
public import OptimizationDynamics.Game.StaticExistenceInfinite
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Roughgarden `(λ, μ)`-smoothness extensions and Bayesian/CCE PoA (`10.21`, `10.23`)

We formalize Roughgarden's universal extension theorem ([roughgarden2015]), lifting pure-strategy
`(λ, μ)`-smoothness simultaneously across all major equilibrium and learning concepts:

1. **Finite games:** `ε`-coarse correlated equilibria (`smooth_approx_cce_poa_le`), exact coarse
   correlated equilibria (`smooth_coarse_correlated_poa_le`), correlated equilibria
   (`smooth_correlated_poa_le`), mixed Nash equilibria (`smooth_mixed_poa_le`), and time-averaged
   no-regret play (`smooth_no_regret_average_poa_le`, `smooth_noRegret_empirical_poa_le`).
2. **Arbitrary measurable action spaces:** measurable coarse correlated equilibria
   (`smooth_measurable_cce_poa_le`) and measurable correlated equilibria
   (`smooth_measurable_ce_poa_le`) via Bochner integration with no finiteness or compactness
   assumptions.
3. **Bayesian games:** finite Bayesian games with arbitrary correlated priors
   (`smooth_finite_bayesian_poa_le`), general `IsBayesianSmooth` ex-post PoA
   (`smooth_bayesian_exPost_poa_le`), and Milgrom–Weber `DistributionalBayesianGame` on arbitrary
   compact Hausdorff Borel type and action spaces with correlated continuous information densities
   (`smooth_distributional_bayesian_poa_le`).
4. **Affine congestion game corollaries (`10.21`):** `(5 / 3, 1 / 3)`-smoothness lifts to
   `PoA ≤ 5 / 2` for every finite CCE/CE/mixed Nash equilibrium (`affine_congestion_cce_poa_5_2`)
   and every Bayes–Nash equilibrium of an affine Bayesian congestion game
   (`affine_congestion_bayesian_poa_5_2`).
-/

@[expose] public section

open Finset MeasureTheory

namespace OptimizationDynamics.Game

section FiniteSmoothnessExtensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Unconstrained finite normal-form `Game` associated with player loss functions `ℓ`. -/
def normalFormGame (ℓ : ι → (∀ j, A j) → ℝ) : Game ι A where
  strategies _ := Set.univ
  loss := ℓ

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma mem_normalFormGame_profiles {A : ι → Type*} (ℓ : ι → (∀ j, A j) → ℝ) (x : ∀ j, A j) :
    x ∈ (normalFormGame ℓ).profiles := fun _ _ ↦ Set.mem_univ _

omit [DecidableEq ι] in
lemma normalFormGame_socialCost {A : ι → Type*} (ℓ : ι → (∀ j, A j) → ℝ) (x : ∀ j, A j) :
    (normalFormGame ℓ).socialCost x = ∑ i : ι, ℓ i x := rfl

/-- **Approximate coarse correlated equilibrium PoA from `(λ, μ)`-smoothness (`10.23`,
[roughgarden2015]).** If `normalFormGame ℓ` is `(λ, μ)`-smooth and `μ_dist` is an `ε`-CCE, then
`(1 - μ) * E[SC(a)] ≤ λ * SC(xOpt) + |ι| * ε` for every profile `xOpt`. This differs from
[roughgarden2015] Theorem 3.2 by including the explicit additive regret slack `|ι| * ε`. -/
@[main_result, cite roughgarden2015 "Theorem 3.2, smoothness extension to CCE"
    (relation := adapted)]
theorem smooth_approx_cce_poa_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu ε : ℝ}
    (hsmooth : (normalFormGame ℓ).IsSmooth lam mu)
    {μ : (∀ j, A j) → ℝ} (hμ : IsApproxCoarseCorrelatedEquilibrium ℓ ε μ)
    (xOpt : ∀ j, A j) :
    (1 - mu) * (∑ a, μ a * ∑ i : ι, ℓ i a) ≤
      lam * (∑ i : ι, ℓ i xOpt) + (Fintype.card ι : ℝ) * ε := by
  have hdev : ∑ i : ι, ∑ a, μ a * ℓ i a ≤
      (∑ i : ι, ∑ a, μ a * ℓ i (deviate a i (xOpt i))) + (Fintype.card ι : ℝ) * ε := by
    calc
      ∑ i : ι, ∑ a, μ a * ℓ i a
          ≤ ∑ i : ι, ((∑ a, μ a * ℓ i (deviate a i (xOpt i))) + ε) :=
            Finset.sum_le_sum fun i _ ↦ hμ.2 i (xOpt i)
      _ = (∑ i : ι, ∑ a, μ a * ℓ i (deviate a i (xOpt i))) + (Fintype.card ι : ℝ) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsm : ∑ i : ι, ∑ a, μ a * ℓ i (deviate a i (xOpt i)) ≤
      lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ a, μ a * ∑ i : ι, ℓ i a) := by
    rw [Finset.sum_comm]
    calc
      ∑ a, ∑ i : ι, μ a * ℓ i (deviate a i (xOpt i))
          = ∑ a, μ a * ∑ i : ι, ℓ i (deviate a i (xOpt i)) :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a, μ a * (lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ i : ι, ℓ i a)) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (hsmooth (mem_normalFormGame_profiles ℓ a) (mem_normalFormGame_profiles ℓ xOpt))
              (nonneg_of_mem_simplex hμ.1 a)
      _ = (∑ a, μ a) * (lam * (∑ i : ι, ℓ i xOpt)) + mu * (∑ a, μ a * ∑ i : ι, ℓ i a) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ a, μ a * ∑ i : ι, ℓ i a) := by
            rw [sum_eq_one_of_mem_simplex hμ.1, one_mul]
  have hswap : ∑ i : ι, ∑ a, μ a * ℓ i a = ∑ a, μ a * ∑ i : ι, ℓ i a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap] at hdev
  linarith

/-- **Coarse correlated equilibrium PoA from `(λ, μ)`-smoothness (`10.23`, [roughgarden2015]).**
This differs from [roughgarden2015] Theorem 3.2 by stating the exact multiplicative bound over
finite-support cost-minimization games without requiring `μ < 1`. -/
@[main_result, cite roughgarden2015 "Theorem 3.2, exact CCE extension" (relation := adapted)]
theorem smooth_coarse_correlated_poa_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : (normalFormGame ℓ).IsSmooth lam mu)
    {μ : (∀ j, A j) → ℝ} (hμ : IsCoarseCorrelatedEquilibrium ℓ μ)
    (xOpt : ∀ j, A j) :
    (1 - mu) * (∑ a, μ a * ∑ i : ι, ℓ i a) ≤ lam * (∑ i : ι, ℓ i xOpt) := by
  simpa using smooth_approx_cce_poa_le hsmooth
    (isApproxCoarseCorrelatedEquilibrium_zero_iff.mpr hμ) xOpt

/-- Ratio form of the smooth CCE PoA bound: `E_μ[SC] / SC(xOpt) ≤ λ / (1 - μ)`. -/
theorem smooth_coarseCorrelated_poa_ratio_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : (normalFormGame ℓ).IsSmooth lam mu) (hmu : mu < 1)
    {μ : (∀ j, A j) → ℝ} (hμ : IsCoarseCorrelatedEquilibrium ℓ μ)
    (xOpt : ∀ j, A j) (hpos : 0 < ∑ i : ι, ℓ i xOpt) :
    (∑ a, μ a * ∑ i : ι, ℓ i a) / (∑ i : ι, ℓ i xOpt) ≤ lam / (1 - mu) := by
  have hb := smooth_coarse_correlated_poa_le hsmooth hμ xOpt
  rw [div_le_div_iff₀ hpos (sub_pos.mpr hmu)]
  linarith

/-- **Correlated equilibrium PoA from `(λ, μ)`-smoothness (`10.23`, [roughgarden2015]).** -/
theorem smooth_correlated_poa_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : (normalFormGame ℓ).IsSmooth lam mu)
    {μ : (∀ j, A j) → ℝ} (hμ : IsCorrelatedEquilibrium ℓ μ)
    (xOpt : ∀ j, A j) :
    (1 - mu) * (∑ a, μ a * ∑ i : ι, ℓ i a) ≤ lam * (∑ i : ι, ℓ i xOpt) :=
  smooth_coarse_correlated_poa_le hsmooth hμ.isCoarseCorrelatedEquilibrium xOpt

/-- **Mixed Nash equilibrium PoA from `(λ, μ)`-smoothness (`10.23`, [roughgarden2015]).** -/
theorem smooth_mixed_poa_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : (normalFormGame ℓ).IsSmooth lam mu)
    {x : ∀ j, A j → ℝ} (hx : (mixedExtension ℓ).IsNashEquilibrium x)
    (xOpt : ∀ j, A j) :
    (1 - mu) * (∑ i : ι, expectedLoss ℓ i x) ≤ lam * (∑ i : ι, ℓ i xOpt) := by
  have h := smooth_correlated_poa_le hsmooth hx.isCorrelatedEquilibrium_productDistribution xOpt
  have hsc : ∑ a, productDistribution x a * ∑ i : ι, ℓ i a = ∑ i : ι, expectedLoss ℓ i x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_productDistribution_mul (ℓ := ℓ) x i
  rwa [hsc] at h

/-- **No-regret average play PoA from `(λ, μ)`-smoothness (`10.23`, [roughgarden2015]).**
For any sequence of distributions `μ : ℕ → (∀ j, A j) → ℝ` on pure profiles and horizon `T > 0`,
if player `i`'s cumulative external regret against every fixed action `b` is at most `R i`, then
`(1 - μ) * (T⁻¹ ∑_{t < T} E_{μ_t}[SC]) ≤ λ * SC(xOpt) + T⁻¹ ∑ i, R i`. This differs from
[roughgarden2015] Theorem 4.2 by retaining player-specific cumulative regret bounds `R i`. -/
@[main_result, cite roughgarden2015 "Theorem 4.2, average social cost of no-regret play"
    (relation := adapted)]
theorem smooth_no_regret_average_poa_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : (normalFormGame ℓ).IsSmooth lam mu)
    {μ : ℕ → (∀ j, A j) → ℝ} (hμ : ∀ t, μ t ∈ simplex (∀ j, A j))
    {T : ℕ} (hT : 0 < T) (R : ι → ℝ)
    (hreg : ∀ i (b : A i),
      ∑ t ∈ Finset.range T, ∑ a, μ t a * (ℓ i a - ℓ i (deviate a i b)) ≤ R i)
    (xOpt : ∀ j, A j) :
    (1 - mu) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ a, μ t a * ∑ i : ι, ℓ i a) ≤
      lam * (∑ i : ι, ℓ i xOpt) + (T : ℝ)⁻¹ * ∑ i : ι, R i := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hμ_avg : averageDistribution μ T ∈ simplex (∀ j, A j) := averageDistribution_mem hμ hT
  have hdev : ∑ i : ι, ∑ a, averageDistribution μ T a * ℓ i a ≤
      (∑ i : ι, ∑ a, averageDistribution μ T a * ℓ i (deviate a i (xOpt i))) +
        (T : ℝ)⁻¹ * ∑ i : ι, R i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hr := hreg i (xOpt i)
    have hmul : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∑ a, μ t a * (ℓ i a - ℓ i (deviate a i (xOpt i))) ≤ (T : ℝ)⁻¹ * R i :=
      mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hT_pos.le)
    simp only [mul_sub, Finset.sum_sub_distrib] at hmul
    rw [sum_averageDistribution_mul, sum_averageDistribution_mul]
    linarith
  have hsm : ∑ i : ι, ∑ a, averageDistribution μ T a * ℓ i (deviate a i (xOpt i)) ≤
      lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ a, averageDistribution μ T a * ∑ i : ι, ℓ i a) := by
    rw [Finset.sum_comm]
    calc
      ∑ a, ∑ i : ι, averageDistribution μ T a * ℓ i (deviate a i (xOpt i))
          = ∑ a, averageDistribution μ T a * ∑ i : ι, ℓ i (deviate a i (xOpt i)) :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a, averageDistribution μ T a * (lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ i : ι, ℓ i a)) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (hsmooth (mem_normalFormGame_profiles ℓ a) (mem_normalFormGame_profiles ℓ xOpt))
              (nonneg_of_mem_simplex hμ_avg a)
      _ = (∑ a, averageDistribution μ T a) * (lam * (∑ i : ι, ℓ i xOpt)) +
            mu * (∑ a, averageDistribution μ T a * ∑ i : ι, ℓ i a) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ a, averageDistribution μ T a * ∑ i : ι, ℓ i a) := by
            rw [sum_eq_one_of_mem_simplex hμ_avg, one_mul]
  have hswap : ∑ i : ι, ∑ a, averageDistribution μ T a * ℓ i a =
      ∑ a, averageDistribution μ T a * ∑ i : ι, ℓ i a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap] at hdev
  have havg_eq : ∑ a, averageDistribution μ T a * ∑ i : ι, ℓ i a =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ a, μ t a * ∑ i : ι, ℓ i a :=
    sum_averageDistribution_mul μ T _
  rw [havg_eq] at hdev hsm
  linarith

omit [∀ i, Fintype (A i)] in
/-- Realized pure-play specialization of `smooth_no_regret_average_poa_le`. -/
theorem smooth_noRegret_empirical_poa_le {A' : ι → Type*} [∀ i, Finite (A' i)]
    {ℓ : ι → (∀ j, A' j) → ℝ} {lam mu : ℝ}
    (hsmooth : (normalFormGame ℓ).IsSmooth lam mu)
    (a : ℕ → ∀ j, A' j) {T : ℕ} (hT : 0 < T) (R : ι → ℝ)
    (hreg : ∀ i (b : A' i),
      ∑ t ∈ Finset.range T, (ℓ i (a t) - ℓ i (deviate (a t) i b)) ≤ R i)
    (xOpt : ∀ j, A' j) :
    (1 - mu) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : ι, ℓ i (a t)) ≤
      lam * (∑ i : ι, ℓ i xOpt) + (T : ℝ)⁻¹ * ∑ i : ι, R i := by
  classical
  have : ∀ i, Fintype (A' i) := fun i ↦ Fintype.ofFinite (A' i)
  have h := smooth_no_regret_average_poa_le hsmooth
    (μ := fun t ↦ Pi.single (a t) 1) (fun t ↦ single_mem_simplex (a t)) hT R
    (fun i b ↦ by simpa [Pi.single_apply] using hreg i b) xOpt
  simpa [Pi.single_apply] using h

end FiniteSmoothnessExtensions

section MeasurableSmoothnessExtensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

/-- Roughgarden's `(λ, μ)`-smoothness condition for games on arbitrary (possibly infinite)
action spaces. -/
def IsMeasurableSmooth (ℓ : ι → (∀ j, A j) → ℝ) (lam mu : ℝ) : Prop :=
  ∀ x xOpt : ∀ j, A j,
    ∑ i : ι, ℓ i (deviate x i (xOpt i)) ≤ lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ i : ι, ℓ i x)

/-- **Measurable CCE PoA from `(λ, μ)`-smoothness (`10.23`, [roughgarden2015]).**
Lifts `(λ, μ)`-smoothness to arbitrary measurable coarse correlated equilibria `μ` on unrestricted
measurable action spaces (no finiteness, topology, or compactness assumptions). This differs from
[roughgarden2015] Theorem 3.2 by working with Bochner integrals on general measurable spaces. -/
@[main_result, cite roughgarden2015 "Theorem 3.2, measurable CCE smoothness extension"
    (relation := adapted)]
theorem smooth_measurable_cce_poa_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : IsMeasurableSmooth ℓ lam mu)
    {μ : ProbabilityMeasure (∀ j, A j)} (hμ : IsMeasurableCCE ℓ μ)
    (xOpt : ∀ j, A j)
    (hint : ∀ i, Integrable (ℓ i) (μ : Measure (∀ j, A j)))
    (hint_dev : ∀ i, Integrable (fun a ↦ ℓ i (deviate a i (xOpt i))) (μ : Measure (∀ j, A j))) :
    (1 - mu) * (∫ a, (∑ i : ι, ℓ i a) ∂(μ : Measure (∀ j, A j))) ≤
      lam * (∑ i : ι, ℓ i xOpt) := by
  let m : Measure (∀ j, A j) := (μ : Measure (∀ j, A j))
  have hsc_int : Integrable (fun a ↦ ∑ i : ι, ℓ i a) m :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint i
  have hdev_int : Integrable (fun a ↦ ∑ i : ι, ℓ i (deviate a i (xOpt i))) m :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_dev i
  have h1 : ∫ a, (∑ i : ι, ℓ i a) ∂m ≤ ∫ a, (∑ i : ι, ℓ i (deviate a i (xOpt i))) ∂m := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i,
      integral_finsetSum Finset.univ fun i _ ↦ hint_dev i]
    exact Finset.sum_le_sum fun i _ ↦ hμ i (xOpt i)
  have h2 : ∫ a, (∑ i : ι, ℓ i (deviate a i (xOpt i))) ∂m ≤
      ∫ a, (lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ i : ι, ℓ i a)) ∂m :=
    integral_mono hdev_int ((integrable_const _).add (hsc_int.const_mul mu)) fun a ↦
      hsmooth a xOpt
  have h3 : ∫ a, (lam * (∑ i : ι, ℓ i xOpt) + mu * (∑ i : ι, ℓ i a)) ∂m =
      lam * (∑ i : ι, ℓ i xOpt) + mu * ∫ a, (∑ i : ι, ℓ i a) ∂m := by
    rw [integral_add (integrable_const _) (hsc_int.const_mul mu), integral_const,
      integral_const_mul]
    simp [m]
  linarith

/-- Measurable correlated equilibrium PoA from `(λ, μ)`-smoothness. -/
theorem smooth_measurable_ce_poa_le {ℓ : ι → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : IsMeasurableSmooth ℓ lam mu)
    {μ : ProbabilityMeasure (∀ j, A j)} (hμ : IsMeasurableCE ℓ μ)
    (xOpt : ∀ j, A j)
    (hint : ∀ i, Integrable (ℓ i) (μ : Measure (∀ j, A j)))
    (hint_dev : ∀ i, Integrable (fun a ↦ ℓ i (deviate a i (xOpt i))) (μ : Measure (∀ j, A j))) :
    (1 - mu) * (∫ a, (∑ i : ι, ℓ i a) ∂(μ : Measure (∀ j, A j))) ≤
      lam * (∑ i : ι, ℓ i xOpt) :=
  smooth_measurable_cce_poa_le hsmooth hμ.isMeasurableCCE xOpt hint hint_dev

end MeasurableSmoothnessExtensions

section BayesianSmoothnessExtensions

section FiniteBayesian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T A : ι → Type*} [∀ i, Fintype (T i)] [∀ i, Fintype (A i)]

/-- Pure Bayes–Nash equilibrium for a finite Bayesian game with (possibly correlated) common prior
`π` over type profiles `∀ j, T j` and type-dependent losses `ℓ`. -/
def IsFiniteBayesNash (π : (∀ j, T j) → ℝ)
    (ℓ : ι → (∀ j, T j) → (∀ j, A j) → ℝ) (s : ∀ i, T i → A i) : Prop :=
  π ∈ simplex (∀ j, T j) ∧
    ∀ i (a' : T i → A i),
      ∑ t, π t * ℓ i t (fun j ↦ s j (t j)) ≤
        ∑ t, π t * ℓ i t (deviate (fun j ↦ s j (t j)) i (a' (t i)))

/-- **Roughgarden's Bayesian `(λ, μ)`-smoothness property** ([roughgarden2015], Definition 6.1):
for a prior `π` and deviation map `dOpt`, expected unilateral deviation cost against any realized
profile `s` is bounded by `λ E[SC(t, aOpt t)] + μ E[SC(t, s t)]`. -/
def IsBayesianSmooth (π : (∀ j, T j) → ℝ)
    (ℓ : ι → (∀ j, T j) → (∀ j, A j) → ℝ) (lam mu : ℝ) : Prop :=
  ∀ (s : ∀ i, T i → A i) (aOpt : (∀ j, T j) → (∀ j, A j)),
    ∃ dOpt : ∀ i, T i → A i,
      ∑ t, π t * ∑ i : ι, ℓ i t (deviate (fun j ↦ s j (t j)) i (dOpt i (t i))) ≤
        lam * (∑ t, π t * ∑ i : ι, ℓ i t (aOpt t)) +
          mu * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ s j (t j)))

omit [∀ i, Fintype (A i)] in
/-- **Finite Bayesian PoA from pointwise `(λ, μ)`-smoothness (`10.23`, [roughgarden2015]).**
For any (possibly correlated!) common prior `π` and any pointwise `(λ, μ)`-smooth type-dependent
loss family `ℓ`, every pure Bayes–Nash equilibrium `s` satisfies
`(1 - μ) * E_π[SC(t, s t)] ≤ λ * E_π[SC(t, sOpt t)]` against every feasible Bayesian strategy
profile `sOpt`. This differs from [roughgarden2015] Theorem 6.3 by allowing arbitrary correlated
priors when comparing against Bayesian strategy profiles `sOpt`. -/
@[main_result, cite roughgarden2015 "Theorem 6.3, Bayesian smoothness extension"
    (relation := adapted)]
theorem smooth_finite_bayesian_poa_le {π : (∀ j, T j) → ℝ}
    {ℓ : ι → (∀ j, T j) → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : ∀ t, (normalFormGame (fun i ↦ ℓ i t)).IsSmooth lam mu)
    {s : ∀ i, T i → A i} (hs : IsFiniteBayesNash π ℓ s)
    (sOpt : ∀ i, T i → A i) :
    (1 - mu) * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ s j (t j))) ≤
      lam * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ sOpt j (t j))) := by
  have h1 : ∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ s j (t j)) ≤
      ∑ t, π t * ∑ i : ι, ℓ i t (deviate (fun j ↦ s j (t j)) i (sOpt i (t i))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ i : ι, ∑ t, π t * ℓ i t (fun j ↦ s j (t j))
          ≤ ∑ i : ι, ∑ t, π t * ℓ i t (deviate (fun j ↦ s j (t j)) i (sOpt i (t i))) :=
            Finset.sum_le_sum fun i _ ↦ hs.2 i (sOpt i)
      _ = ∑ t, ∑ i : ι, π t * ℓ i t (deviate (fun j ↦ s j (t j)) i (sOpt i (t i))) :=
            Finset.sum_comm
  have h2 : ∑ t, π t * ∑ i : ι, ℓ i t (deviate (fun j ↦ s j (t j)) i (sOpt i (t i))) ≤
      lam * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ sOpt j (t j))) +
        mu * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ s j (t j))) := by
    calc
      ∑ t, π t * ∑ i : ι, ℓ i t (deviate (fun j ↦ s j (t j)) i (sOpt i (t i)))
          ≤ ∑ t, π t * (lam * (∑ i : ι, ℓ i t (fun j ↦ sOpt j (t j))) +
              mu * (∑ i : ι, ℓ i t (fun j ↦ s j (t j)))) :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
              (hsmooth t (mem_normalFormGame_profiles _ _) (mem_normalFormGame_profiles _ _))
              (nonneg_of_mem_simplex hs.1 t)
      _ = lam * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ sOpt j (t j))) +
            mu * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ s j (t j))) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun t _ ↦ by ring_nf
            · exact Finset.sum_congr rfl fun t _ ↦ by ring_nf
  linarith

omit [∀ i, Fintype (A i)] in
/-- **Ex-post Bayesian PoA from `IsBayesianSmooth` (`10.23`, [roughgarden2015]).**
Compares any pure Bayes–Nash equilibrium `s` against an arbitrary ex-post optimal profile `aOpt`
that may depend on the full type profile `t`. -/
theorem smooth_bayesian_exPost_poa_le {π : (∀ j, T j) → ℝ}
    {ℓ : ι → (∀ j, T j) → (∀ j, A j) → ℝ} {lam mu : ℝ}
    (hsmooth : IsBayesianSmooth π ℓ lam mu)
    {s : ∀ i, T i → A i} (hs : IsFiniteBayesNash π ℓ s)
    (aOpt : (∀ j, T j) → (∀ j, A j)) :
    (1 - mu) * (∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ s j (t j))) ≤
      lam * (∑ t, π t * ∑ i : ι, ℓ i t (aOpt t)) := by
  obtain ⟨dOpt, hd⟩ := hsmooth s aOpt
  have h1 : ∑ t, π t * ∑ i : ι, ℓ i t (fun j ↦ s j (t j)) ≤
      ∑ t, π t * ∑ i : ι, ℓ i t (deviate (fun j ↦ s j (t j)) i (dOpt i (t i))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ i : ι, ∑ t, π t * ℓ i t (fun j ↦ s j (t j))
          ≤ ∑ i : ι, ∑ t, π t * ℓ i t (deviate (fun j ↦ s j (t j)) i (dOpt i (t i))) :=
            Finset.sum_le_sum fun i _ ↦ hs.2 i (dOpt i)
      _ = ∑ t, ∑ i : ι, π t * ℓ i t (deviate (fun j ↦ s j (t j)) i (dOpt i (t i))) :=
            Finset.sum_comm
  linarith

end FiniteBayesian

section DistributionalBayesianSmoothness

/-- Helper: pushing a distributional strategy `δ` with type marginal `typePrior` onto the graph
of a measurable pure policy `s : T → A` leaves any integrand independent of `a_i` unchanged. -/
private lemma integral_pi_deviate_policy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T A : ι → Type*}
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (A i)]
    (δ : ∀ j, ProbabilityMeasure (T j × A j))
    (i : ι) (s_i : T i → A i) (hs_i : Measurable s_i)
    (g : (∀ j, T j × A j) → ℝ)
    (hg_int : Integrable g (Measure.pi fun j ↦ (δ j : Measure (T j × A j))))
    (hg_indep : ∀ p (a' : A i), g (Function.update p i ((p i).1, a')) = g p)
    (hg_meas : Measurable g) :
    let δ_i' : ProbabilityMeasure (T i × A i) :=
      ((δ i).map Prod.fst).map (fun t ↦ (t, s_i t))
    ∫ p, g p ∂(Measure.pi fun j ↦ (Function.update δ i δ_i' j : Measure (T j × A j))) =
      ∫ p, g p ∂(Measure.pi fun j ↦ (δ j : Measure (T j × A j))) := by
  intro δ_i'
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun j ↦ T j × A j) (fun j ↦ j = i)
  let m := fun j ↦ (δ j : Measure (T j × A j))
  let m' := fun j ↦ (Function.update δ i δ_i' j : Measure (T j × A j))
  have hm_mp : MeasurePreserving e (Measure.pi m)
      ((@Measure.pi {j // j = i} (fun j ↦ T j.1 × A j.1) (Subtype.fintype _) _
        (fun j ↦ m j.1)).prod
        (Measure.pi fun j : {j // ¬ j = i} ↦ m j.1)) :=
    measurePreserving_piEquivPiSubtypeProd m (fun j ↦ j = i)
  have hm'_mp : MeasurePreserving e (Measure.pi m')
      ((@Measure.pi {j // j = i} (fun j ↦ T j.1 × A j.1) (Subtype.fintype _) _
        (fun j ↦ m' j.1)).prod
        (Measure.pi fun j : {j // ¬ j = i} ↦ m' j.1)) :=
    measurePreserving_piEquivPiSubtypeProd m' (fun j ↦ j = i)
  let e1 : (∀ j : {j // j = i}, T j.1 × A j.1) ≃ᵐ (T i × A i) :=
    { toFun := fun x ↦ x ⟨i, rfl⟩
      invFun := fun y ⟨j, hj⟩ ↦ hj ▸ y
      left_inv := fun x ↦ by funext ⟨j, hj⟩; cases hj; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_apply (⟨i, rfl⟩ : {j // j = i})
      measurable_invFun := measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ by cases hj; exact measurable_id }
  let e_tot : (∀ j, T j × A j) ≃ᵐ (T i × A i) × (∀ j : {j // ¬ j = i}, T j.1 × A j.1) :=
    e.trans (e1.prodCongr (MeasurableEquiv.refl _))
  have h1_mp : MeasurePreserving e1
      (@Measure.pi {j // j = i} (fun j ↦ T j.1 × A j.1) (Subtype.fintype _) _ (fun j ↦ m j.1))
      (m i) := by
    let _ : Fintype {j // j = i} := Subtype.fintype _
    have _ : Unique {j : ι // j = i} :=
      { default := ⟨i, rfl⟩, uniq := fun ⟨j, hj⟩ ↦ Subtype.ext hj }
    exact measurePreserving_eval (fun j : {j // j = i} ↦ m j.1) ⟨i, rfl⟩
  have h1'_mp : MeasurePreserving e1
      (@Measure.pi {j // j = i} (fun j ↦ T j.1 × A j.1) (Subtype.fintype _) _ (fun j ↦ m' j.1))
      (m' i) := by
    let _ : Fintype {j // j = i} := Subtype.fintype _
    have _ : Unique {j : ι // j = i} :=
      { default := ⟨i, rfl⟩, uniq := fun ⟨j, hj⟩ ↦ Subtype.ext hj }
    exact measurePreserving_eval (fun j : {j // j = i} ↦ m' j.1) ⟨i, rfl⟩
  let μ_other := Measure.pi fun j : {j // ¬ j = i} ↦ m j.1
  have hother_eq : (Measure.pi fun j : {j // ¬ j = i} ↦ m' j.1) = μ_other := by
    congr 1; funext ⟨j, hj⟩
    exact congrArg ProbabilityMeasure.toMeasure (Function.update_of_ne hj δ_i' δ)
  let φ : (T i × A i) × (∀ j : {j // ¬ j = i}, T j.1 × A j.1) → ℝ :=
    fun z ↦ g (e_tot.symm z)
  have he_symm_self : ∀ (x : T i × A i) (y : ∀ j : {j // ¬ j = i}, T j.1 × A j.1),
      e_tot.symm (x, y) i = x := fun x y ↦ by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun j ↦ T j × A j) (fun j ↦ j = i)).symm
      (e1.symm x, y) i = x
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e1]
  have he_symm_ne : ∀ (x : T i × A i) (y : ∀ j : {j // ¬ j = i}, T j.1 × A j.1)
      {j : ι} (hj : j ≠ i), e_tot.symm (x, y) j = y ⟨j, hj⟩ := fun x y j hj ↦ by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun j ↦ T j × A j) (fun j ↦ j = i)).symm
      (e1.symm x, y) j = y ⟨j, hj⟩
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
  have hφ_eq : ∀ (x : T i × A i) (a' : A i) (y : ∀ j : {j // ¬ j = i}, T j.1 × A j.1),
      φ ((x.1, a'), y) = φ (x, y) := by
    intro x a' y
    have hupd : e_tot.symm ((x.1, a'), y) =
        Function.update (e_tot.symm (x, y)) i (x.1, a') := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [he_symm_self, Function.update_self]
      · rw [he_symm_ne _ _ hj, Function.update_of_ne hj, he_symm_ne _ _ hj]
    have hself : (e_tot.symm (x, y) i).1 = x.1 := by rw [he_symm_self]
    dsimp [φ]; rw [hupd, ← hself, hg_indep]
  have hφ_meas : Measurable φ := hg_meas.comp e_tot.symm.measurable
  have hmp_tot : MeasurePreserving e_tot (Measure.pi m) ((m i).prod μ_other) :=
    (h1_mp.prod (MeasurePreserving.id μ_other)).comp hm_mp
  have hmp_tot' : MeasurePreserving e_tot (Measure.pi m') ((m' i).prod μ_other) :=
    (h1'_mp.prod (hother_eq ▸ MeasurePreserving.id μ_other)).comp hm'_mp
  have hφ_comp : φ ∘ e_tot = g := by funext p; simp [φ]
  have hφ_int : Integrable φ ((m i).prod μ_other) :=
    (hmp_tot.integrable_comp_emb e_tot.measurableEmbedding (g := φ)).mp (hφ_comp.symm ▸ hg_int)
  have hmap_eq : m' i = ((m i).map Prod.fst).map (fun t ↦ (t, s_i t)) := by
    simp only [m', Function.update_self, δ_i', ProbabilityMeasure.toMeasure_map]; rfl
  have hm_fst_eq : m' i = (m i).map (fun x ↦ (x.1, s_i x.1)) := by
    rw [hmap_eq]
    have hm_pair : Measurable (fun t : T i ↦ (t, s_i t)) := measurable_id.prodMk hs_i
    rw [Measure.map_map hm_pair measurable_fst]
    rfl
  have hφ_int' : Integrable φ ((m' i).prod μ_other) := by
    have hmap_prod : ((m' i).prod μ_other) =
        ((m i).prod μ_other).map (Prod.map (fun x ↦ (x.1, s_i x.1)) id) := by
      have hm_dev : Measurable (fun x : T i × A i ↦ (x.1, s_i x.1)) :=
        measurable_fst.prodMk (hs_i.comp measurable_fst)
      rw [hm_fst_eq, ← Measure.map_prod_map (m i) μ_other hm_dev measurable_id, Measure.map_id]
    have hm_pm : Measurable (Prod.map (fun x : T i × A i ↦ (x.1, s_i x.1))
        (id : (∀ j : {j // ¬ j = i}, T j.1 × A j.1) → _)) :=
      (measurable_fst.prodMk (hs_i.comp measurable_fst)).prodMap measurable_id
    rw [hmap_prod, integrable_map_measure hφ_meas.aestronglyMeasurable hm_pm.aemeasurable]
    have hcomp : φ ∘ Prod.map (fun x : T i × A i ↦ (x.1, s_i x.1)) id = φ := by
      funext ⟨x, y⟩; exact hφ_eq x (s_i x.1) y
    rw [hcomp]; exact hφ_int
  have heq_rhs : ∫ p, g p ∂(Measure.pi m) = ∫ z, φ z ∂((m i).prod μ_other) := by
    rw [← hφ_comp]; exact hmp_tot.integral_comp' φ
  have heq_lhs : ∫ p, g p ∂(Measure.pi m') = ∫ z, φ z ∂((m' i).prod μ_other) := by
    rw [← hφ_comp]; exact hmp_tot'.integral_comp' φ
  rw [heq_lhs, heq_rhs, integral_prod_symm φ hφ_int', integral_prod_symm φ hφ_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hm_dev : Measurable (fun x : T i × A i ↦ (x.1, s_i x.1)) :=
    measurable_fst.prodMk (hs_i.comp measurable_fst)
  rw [hm_fst_eq]
  rw [integral_map hm_dev.aemeasurable
    (f := fun x ↦ φ (x, y))
    (hφ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hφ_eq x (s_i x.1) y)

/-- **Infinite/continuous-type distributional Bayesian PoA (`10.23`, [roughgarden2015]).**
For any `DistributionalBayesianGame` on arbitrary compact Hausdorff Borel type and action spaces
(with possibly correlated continuous `infoDensity`), if the stage loss is pointwise `(λ, μ)`-smooth,
then every distributional Bayes–Nash equilibrium `δ` satisfies
`(1 - μ) * ∑ i, G.expectedLoss i δ ≤ λ * ∑ i, G.expectedLoss i δOpt`
against every measurable pure policy profile `sOpt`
(`δOpt i = (G.typePrior i).map (t ↦ (t, sOpt i t))`).
This differs from [roughgarden2015] Theorem 6.3 by lifting smoothness to continuous Milgrom–Weber
distributional games with correlated information densities. -/
@[main_result, cite roughgarden2015 "Theorem 6.3, continuous distributional Bayesian PoA"
    (relation := adapted)]
theorem smooth_distributional_bayesian_poa_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T A : ι → Type*}
    [∀ i, TopologicalSpace (T i)] [∀ i, CompactSpace (T i)] [∀ i, MeasurableSpace (T i)]
    [OpensMeasurableSpace (∀ j, T j)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableEq (A i)]
    [OpensMeasurableSpace ((∀ j, T j) × (∀ j, A j))]
    [BorelSpace (∀ j, T j × A j)]
    (G : DistributionalBayesianGame ι T A) {lam mu : ℝ}
    (hsmooth : ∀ t a aOpt,
      ∑ i : ι, G.loss i (t, deviate a i (aOpt i)) ≤
        lam * (∑ i : ι, G.loss i (t, aOpt)) + mu * (∑ i : ι, G.loss i (t, a)))
    {δ : ∀ j, ProbabilityMeasure (T j × A j)}
    (hδ_marg : ∀ i, isDistributionalStrategy (G.typePrior i) (δ i))
    (hδ_ne : ∀ i (δ' : ProbabilityMeasure (T i × A i)),
      isDistributionalStrategy (G.typePrior i) δ' →
        G.expectedLoss i δ ≤ G.expectedLoss i (Function.update δ i δ'))
    (sOpt : ∀ i, T i → A i) (hsOpt : ∀ i, Measurable (sOpt i)) :
    let δOpt : ∀ j, ProbabilityMeasure (T j × A j) :=
      fun j ↦ (G.typePrior j).map (fun t ↦ (t, sOpt j t))
    (1 - mu) * (∑ i : ι, G.expectedLoss i δ) ≤ lam * (∑ i : ι, G.expectedLoss i δOpt) := by
  intro δOpt
  let m : Measure (∀ j, T j × A j) := Measure.pi fun j ↦ (δ j : Measure (T j × A j))
  have hcont_int : ∀ (f : C(∀ j, T j × A j, ℝ)), Integrable f m := fun f ↦
    (BoundedContinuousFunction.mkOfCompact f).integrable (μ := m)
  have hopt_marg : ∀ i, isDistributionalStrategy (G.typePrior i) (δOpt i) := fun i ↦ by
    unfold isDistributionalStrategy δOpt
    have hm_t : Measurable (fun t : T i ↦ (t, sOpt i t)) := measurable_id.prodMk (hsOpt i)
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst hm_t]
    change (G.typePrior i : Measure (T i)).map id = (G.typePrior i : Measure (T i))
    exact Measure.map_id
  let g_dev : ι → (∀ j, T j × A j) → ℝ := fun i p ↦
    G.infoDensity (fun j ↦ (p j).1) *
      G.loss i (fun j ↦ (p j).1, deviate (fun j ↦ (p j).2) i (sOpt i (p i).1))
  have hg_dev_meas : ∀ i, Measurable (g_dev i) := fun i ↦ by
    have ht : Measurable (fun p : ∀ j, T j × A j ↦ fun j ↦ (p j).1) :=
      measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
    have ha_dev : Measurable (fun p : ∀ j, T j × A j ↦
        deviate (fun j ↦ (p j).2) i (sOpt i (p i).1)) :=
      measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj
          have heq : (fun p : ∀ k, T k × A k ↦ deviate (fun k ↦ (p k).2) j (sOpt j (p j).1) j) =
              fun p ↦ sOpt j (p j).1 := funext fun p ↦ deviate_same ..
          rw [heq]; exact (hsOpt j).comp (measurable_fst.comp (measurable_pi_apply j))
        · have heq : (fun p : ∀ k, T k × A k ↦ deviate (fun k ↦ (p k).2) i (sOpt i (p i).1) j) =
              fun p ↦ (p j).2 := funext fun p ↦ deviate_of_ne _ hj _
          rw [heq]; exact measurable_snd.comp (measurable_pi_apply j)
    exact (G.infoDensity.continuous.measurable.comp ht).mul
      ((G.loss i).continuous.measurable.comp (ht.prodMk ha_dev))
  have h_dev_int : ∀ i, Integrable (g_dev i) m := fun i ↦ by
    let bη := BoundedContinuousFunction.mkOfCompact G.infoDensity
    let bl := BoundedContinuousFunction.mkOfCompact (G.loss i)
    refine Integrable.mono' (integrable_const (‖bη‖ * ‖bl‖))
      (hg_dev_meas i).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bη.norm_coe_le_norm _) (bl.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
  have hdev_eq : ∀ i, ∫ p, g_dev i p ∂m = G.expectedLoss i (Function.update δ i (δOpt i)) := by
    intro i
    have hm_t : Measurable (fun t : T i ↦ (t, sOpt i t)) := measurable_id.prodMk (hsOpt i)
    have hδ_eq : δOpt i = ((δ i).map Prod.fst).map (fun t ↦ (t, sOpt i t)) :=
      congrArg (fun ν : ProbabilityMeasure (T i) ↦ ν.map (fun t ↦ (t, sOpt i t)))
        (hδ_marg i).symm
    have h1 := integral_pi_deviate_policy δ i (sOpt i) (hsOpt i) (g_dev i) (h_dev_int i)
      (fun p a' ↦ by
        dsimp [g_dev]
        have ht : (fun j ↦ (Function.update p i ((p i).1, a') j).1) = fun j ↦ (p j).1 := by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have ha : deviate (fun j ↦ (Function.update p i ((p i).1, a') j).2) i
            (sOpt i (Function.update p i ((p i).1, a') i).1) =
            deviate (fun j ↦ (p j).2) i (sOpt i (p i).1) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [deviate_same]
          · simp [deviate_of_ne _ hj, Function.update_of_ne hj]
        rw [ht, ha])
      (hg_dev_meas i)
    rw [← h1]
    change _ = ∫ p, G.weightedLoss i p
      ∂(Measure.pi fun j ↦ (Function.update δ i (δOpt i) j : Measure (T j × A j)))
    rw [hδ_eq]
    -- Under `δOpt i`, `(p i).2 = sOpt i (p i).1` a.e.
    let m' := fun j ↦ (Function.update δ i (((δ i).map Prod.fst).map (fun t ↦ (t, sOpt i t))) j :
      Measure (T j × A j))
    have hae : ∀ᵐ p ∂(Measure.pi m'), (p i).2 = sOpt i (p i).1 := by
      have hprob : (Measure.pi m') {p : ∀ j, T j × A j | (p i).2 = sOpt i (p i).1}ᶜ = 0 := by
        have hpre : {p : ∀ j, T j × A j | (p i).2 = sOpt i (p i).1}ᶜ =
            Function.eval i ⁻¹' {x : T i × A i | x.2 ≠ sOpt i x.1} := by
          ext p; simp
        rw [hpre]
        have heval := measurePreserving_eval m' i
        have hms : MeasurableSet {x : T i × A i | x.2 ≠ sOpt i x.1} :=
          (measurableSet_eq_fun measurable_snd ((hsOpt i).comp measurable_fst)).compl
        rw [heval.measure_preimage hms.nullMeasurableSet]
        simp only [m', Function.update_self, ProbabilityMeasure.toMeasure_map]
        rw [Measure.map_apply hm_t hms]
        have hempty : (fun t ↦ (t, sOpt i t)) ⁻¹' {x : T i × A i | x.2 ≠ sOpt i x.1} = ∅ := by
          ext t; simp
        simp [hempty]
      exact measure_mono_null (fun _ h ↦ h) hprob
    refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
    dsimp [g_dev, DistributionalBayesianGame.weightedLoss]
    have ha : deviate (fun j ↦ (p j).2) i (sOpt i (p i).1) = fun j ↦ (p j).2 := by
      funext j; by_cases hj : j = i <;>
        [ (subst hj; simp [deviate_same, hp]); simp [deviate_of_ne _ hj] ]
    rw [ha]
  have hbn : ∑ i : ι, G.expectedLoss i δ ≤ ∑ i : ι, ∫ p, g_dev i p ∂m :=
    Finset.sum_le_sum fun i _ ↦ (hdev_eq i).symm ▸ hδ_ne i (δOpt i) (hopt_marg i)
  let g_opt : ι → (∀ j, T j × A j) → ℝ := fun i p ↦
    G.infoDensity (fun j ↦ (p j).1) * G.loss i (fun j ↦ (p j).1, fun j ↦ sOpt j (p j).1)
  have hg_opt_meas : ∀ i, Measurable (g_opt i) := fun i ↦ by
    have ht : Measurable (fun p : ∀ j, T j × A j ↦ fun j ↦ (p j).1) :=
      measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
    have ha : Measurable (fun p : ∀ j, T j × A j ↦ fun j ↦ sOpt j (p j).1) :=
      measurable_pi_iff.mpr fun j ↦ (hsOpt j).comp (measurable_fst.comp (measurable_pi_apply j))
    exact (G.infoDensity.continuous.measurable.comp ht).mul
      ((G.loss i).continuous.measurable.comp (ht.prodMk ha))
  have hg_opt_int : ∀ i, Integrable (g_opt i) m := fun i ↦ by
    let bη := BoundedContinuousFunction.mkOfCompact G.infoDensity
    let bl := BoundedContinuousFunction.mkOfCompact (G.loss i)
    refine Integrable.mono' (integrable_const (‖bη‖ * ‖bl‖))
      (hg_opt_meas i).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bη.norm_coe_le_norm _) (bl.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
  have hopt_eq : ∀ i, ∫ p, g_opt i p ∂m = G.expectedLoss i δOpt := by
    intro i
    -- Inductively replace each coordinate `j` with `δOpt j` via `integral_pi_deviate_policy`
    let step : ∀ (S : Finset ι), (∀ j, ProbabilityMeasure (T j × A j)) := fun S j ↦
      if j ∈ S then δOpt j else δ j
    have hstep_int : ∀ S : Finset ι,
        Integrable (g_opt i) (Measure.pi fun j ↦ (step S j : Measure (T j × A j))) := by
      intro S
      let bη := BoundedContinuousFunction.mkOfCompact G.infoDensity
      let bl := BoundedContinuousFunction.mkOfCompact (G.loss i)
      refine Integrable.mono' (integrable_const (‖bη‖ * ‖bl‖))
        (hg_opt_meas i).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (bη.norm_coe_le_norm _) (bl.norm_coe_le_norm _) (abs_nonneg _)
        (norm_nonneg _)
    have hinv : ∀ S : Finset ι,
        ∫ p, g_opt i p ∂(Measure.pi fun j ↦ (step S j : Measure (T j × A j))) =
          ∫ p, g_opt i p ∂m := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [step, m]
      | insert j S hj ih =>
        have hupd : step (insert j S) = Function.update (step S) j (δOpt j) := by
          funext k; by_cases hk : k = j
          · subst hk; simp [step]
          · simp [step, hk]
        have hmarg_j : (step S j).map Prod.fst = G.typePrior j := by
          change (if j ∈ S then δOpt j else δ j).map Prod.fst = G.typePrior j
          rw [ite_eq_right hj]; exact hδ_marg j
        have hrep := integral_pi_deviate_policy (step S) j (sOpt j) (hsOpt j) (g_opt i)
          (hstep_int S)
          (fun p a' ↦ by
            dsimp [g_opt]
            have ht : (fun k ↦ (Function.update p j ((p j).1, a') k).1) = fun k ↦ (p k).1 := by
              funext k; by_cases hk : k = j
              · subst hk; simp
              · simp [Function.update_of_ne hk]
            have hst : (fun k ↦ sOpt k (Function.update p j ((p j).1, a') k).1) =
                fun k ↦ sOpt k (p k).1 := funext fun k ↦ congrArg (sOpt k) (congrFun ht k)
            rw [ht, hst])
          (hg_opt_meas i)
        rw [hupd]
        have hδj : δOpt j = ((step S j).map Prod.fst).map (fun t ↦ (t, sOpt j t)) :=
          congrArg (fun ν : ProbabilityMeasure (T j) ↦ ν.map (fun t ↦ (t, sOpt j t)))
            hmarg_j.symm
        rw [hδj, hrep, ih]
    have hfull : step Finset.univ = δOpt := by funext j; simp [step]
    rw [← hinv Finset.univ, hfull]
    -- Now under `Measure.pi δOpt`, `(p j).2 = sOpt j (p j).1` a.e. for all `j`!
    have hae : ∀ᵐ p ∂(Measure.pi fun j ↦ (δOpt j : Measure (T j × A j))),
        ∀ j : ι, (p j).2 = sOpt j (p j).1 := by
      rw [ae_all_iff]
      intro j
      have hm_t : Measurable (fun t : T j ↦ (t, sOpt j t)) := measurable_id.prodMk (hsOpt j)
      have hprob : (Measure.pi fun k ↦ (δOpt k : Measure (T k × A k)))
          {p : ∀ k, T k × A k | (p j).2 = sOpt j (p j).1}ᶜ = 0 := by
        have hpre : {p : ∀ k, T k × A k | (p j).2 = sOpt j (p j).1}ᶜ =
            Function.eval j ⁻¹' {x : T j × A j | x.2 ≠ sOpt j x.1} := by
          ext p; simp
        rw [hpre]
        have heval := measurePreserving_eval (fun k ↦ (δOpt k : Measure (T k × A k))) j
        have hms : MeasurableSet {x : T j × A j | x.2 ≠ sOpt j x.1} :=
          (measurableSet_eq_fun measurable_snd ((hsOpt j).comp measurable_fst)).compl
        rw [heval.measure_preimage hms.nullMeasurableSet]
        simp only [δOpt, ProbabilityMeasure.toMeasure_map]
        rw [Measure.map_apply hm_t hms]
        have hempty : (fun t ↦ (t, sOpt j t)) ⁻¹' {x : T j × A j | x.2 ≠ sOpt j x.1} = ∅ := by
          ext t; simp
        simp [hempty]
      exact measure_mono_null (fun _ h ↦ h) hprob
    exact integral_congr_ae (hae.mono fun p hp ↦ by
      dsimp [g_opt, DistributionalBayesianGame.weightedLoss]
      have ha : (fun j ↦ sOpt j (p j).1) = fun j ↦ (p j).2 := funext fun j ↦ (hp j).symm
      rw [ha])
  have hpoint : ∀ p : ∀ j, T j × A j,
      ∑ i : ι, g_dev i p ≤
        lam * (∑ i : ι, g_opt i p) + mu * (∑ i : ι, G.weightedLoss i p) := by
    intro p
    have hη : 0 ≤ G.infoDensity (fun j ↦ (p j).1) := G.infoDensity_nonneg _
    have hs := mul_le_mul_of_nonneg_left
      (hsmooth (fun j ↦ (p j).1) (fun j ↦ (p j).2) (fun j ↦ sOpt j (p j).1)) hη
    simp only [g_dev, g_opt, DistributionalBayesianGame.weightedLoss, Finset.mul_sum, mul_add]
      at hs ⊢
    calc
      ∑ i : ι, G.infoDensity (fun j ↦ (p j).1) *
          G.loss i (fun j ↦ (p j).1, deviate (fun j ↦ (p j).2) i (sOpt i (p i).1))
          ≤ (∑ i : ι, G.infoDensity (fun j ↦ (p j).1) *
              (lam * G.loss i (fun j ↦ (p j).1, fun j ↦ sOpt j (p j).1))) +
            ∑ i : ι, G.infoDensity (fun j ↦ (p j).1) *
              (mu * G.loss i (fun j ↦ (p j).1, fun j ↦ (p j).2)) := by
            simpa only [Finset.sum_add_distrib] using hs
      _ = (∑ i : ι, lam * (G.infoDensity (fun j ↦ (p j).1) *
              G.loss i (fun j ↦ (p j).1, fun j ↦ sOpt j (p j).1))) +
            ∑ i : ι, mu * (G.infoDensity (fun j ↦ (p j).1) *
              G.loss i (fun j ↦ (p j).1, fun j ↦ (p j).2)) := by
            congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_sc : Integrable (fun p ↦ ∑ i : ι, G.weightedLoss i p) m :=
    integrable_finsetSum Finset.univ fun i _ ↦ hcont_int (G.weightedLoss i)
  have hint_opt_s : Integrable (fun p ↦ ∑ i : ι, g_opt i p) m :=
    integrable_finsetSum Finset.univ fun i _ ↦ hg_opt_int i
  have hint_dev_s : Integrable (fun p ↦ ∑ i : ι, g_dev i p) m :=
    integrable_finsetSum Finset.univ fun i _ ↦ h_dev_int i
  have hmono : ∫ p, (∑ i : ι, g_dev i p) ∂m ≤
      ∫ p, (lam * (∑ i : ι, g_opt i p) + mu * (∑ i : ι, G.weightedLoss i p)) ∂m :=
    integral_mono hint_dev_s ((hint_opt_s.const_mul lam).add (hint_sc.const_mul mu)) hpoint
  rw [integral_finsetSum Finset.univ fun i _ ↦ h_dev_int i,
    integral_add (hint_opt_s.const_mul lam) (hint_sc.const_mul mu),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hg_opt_int i,
    integral_finsetSum Finset.univ fun i _ ↦ hcont_int (G.weightedLoss i)] at hmono
  have hopt_sum : ∑ i : ι, ∫ p, g_opt i p ∂m = ∑ i : ι, G.expectedLoss i δOpt :=
    Finset.sum_congr rfl fun i _ ↦ hopt_eq i
  have hsc_sum : ∑ i : ι, ∫ p, G.weightedLoss i p ∂m = ∑ i : ι, G.expectedLoss i δ := rfl
  rw [hopt_sum, hsc_sum] at hmono
  linarith

end DistributionalBayesianSmoothness

end BayesianSmoothnessExtensions

section ConcreteSmoothnessCorollaries

/-- Every finite atomic congestion game with nonnegative nondecreasing affine latencies is
`(5 / 3, 1 / 3)`-smooth. -/
theorem affine_congestion_isSmooth_5_3_1_3 {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq R] (C : CongestionGame ι R) (a b : R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hcost : ∀ r k, C.cost r k = a r * (k : ℝ) + b r) :
    C.toGame.IsSmooth (5 / 3) (1 / 3) := by
  have hsc_eq : ∀ x ∈ C.toGame.profiles,
      C.toGame.socialCost x =
        ∑ r ∈ C.resources, (C.congestion x r : ℝ) * C.cost r (C.congestion x r) := by
    intro x hx
    change (∑ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r)) = _
    have hsub : ∀ i : ι, x i ⊆ C.resources :=
      fun i ↦ C.subset_resources i (x i) ((C.toGame.mem_profiles.mp hx) i)
    calc
      ∑ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r)
          = ∑ i : ι, ∑ r ∈ C.resources,
              if r ∈ x i then C.cost r (C.congestion x r) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : C.resources.filter (fun r ↦ r ∈ x i) = x i := by
              ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub i h, h⟩⟩
            rw [hfilt]
      _ = ∑ r ∈ C.resources, ∑ i : ι,
            if r ∈ x i then C.cost r (C.congestion x r) else 0 := Finset.sum_comm
      _ = ∑ r ∈ C.resources, (C.congestion x r : ℝ) * C.cost r (C.congestion x r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  intro x xOpt hx hxOpt
  have hsub_opt : ∀ i : ι, xOpt i ⊆ C.resources :=
    fun i ↦ C.subset_resources i (xOpt i) ((C.toGame.mem_profiles.mp hxOpt) i)
  have hdev_le : ∀ i : ι, ∀ r ∈ xOpt i,
      C.cost r (C.congestion (deviate x i (xOpt i)) r) ≤ C.cost r (C.congestion x r + 1) := by
    intro i r hr
    rw [hcost, hcost]
    have hcard : C.congestion (deviate x i (xOpt i)) r ≤ C.congestion x r + 1 := by
      have hleave := C.congestion_eq_leaveOut_add x i (xOpt i) r
      simp only [hr, ite_true] at hleave; rw [hleave]
      have hc_le : (Finset.univ.filter fun j ↦ j ≠ i ∧ r ∈ x j).card ≤ C.congestion x r :=
        Finset.card_le_card fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
      omega
    have hc_real : (C.congestion (deviate x i (xOpt i)) r : ℝ) ≤ (C.congestion x r : ℝ) + 1 := by
      exact_mod_cast hcard
    push_cast; nlinarith [ha r]
  have hsum1 : ∑ i : ι, C.toGame.loss i (deviate x i (xOpt i)) ≤
      ∑ r ∈ C.resources, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := by
    calc
      ∑ i : ι, C.toGame.loss i (deviate x i (xOpt i))
          = ∑ i : ι, ∑ r ∈ xOpt i, C.cost r (C.congestion (deviate x i (xOpt i)) r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (∑ r ∈ deviate x i (xOpt i) i, C.cost r _) = _; rw [deviate_same]
      _ ≤ ∑ i : ι, ∑ r ∈ xOpt i, C.cost r (C.congestion x r + 1) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r hr ↦ hdev_le i r hr
      _ = ∑ i : ι, ∑ r ∈ C.resources,
            if r ∈ xOpt i then C.cost r (C.congestion x r + 1) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : C.resources.filter (fun r ↦ r ∈ xOpt i) = xOpt i := by
              ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub_opt i h, h⟩⟩
            rw [hfilt]
      _ = ∑ r ∈ C.resources, ∑ i : ι,
            if r ∈ xOpt i then C.cost r (C.congestion x r + 1) else 0 := Finset.sum_comm
      _ = ∑ r ∈ C.resources, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have hpt : ∀ r : R, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) ≤
      (5 / 3 : ℝ) * ((C.congestion xOpt r : ℝ) * C.cost r (C.congestion xOpt r)) +
        (1 / 3 : ℝ) * ((C.congestion x r : ℝ) * C.cost r (C.congestion x r)) := by
    intro r
    rw [hcost, hcost, hcost]; push_cast
    let m : ℕ := C.congestion xOpt r
    let k : ℕ := C.congestion x r
    have hnat : 3 * m * (k + 1) ≤ 5 * m ^ 2 + k ^ 2 := by
      rcases m with _ | m'
      · simp
      · rcases m' with _ | m''
        · rcases k with _ | _ | k' <;> nlinarith
        · have h1 : (0 : ℤ) ≤ (2 * (k : ℤ) - 3 * (m'' + 2 : ℤ)) ^ 2 := sq_nonneg _
          have h2 : (0 : ℤ) ≤ (11 * (m'' + 2 : ℤ) - 12) * (m'' + 2 : ℤ) := by nlinarith
          zify; linarith
    have hreal : (3 : ℝ) * (m : ℝ) * ((k : ℝ) + 1) ≤ 5 * (m : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
      exact_mod_cast hnat
    nlinarith [ha r, hb r, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  calc
    ∑ i : ι, C.toGame.loss i (deviate x i (xOpt i))
        ≤ ∑ r ∈ C.resources,
            (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := hsum1
    _ ≤ ∑ r ∈ C.resources,
          ((5 / 3 : ℝ) * ((C.congestion xOpt r : ℝ) * C.cost r (C.congestion xOpt r)) +
            (1 / 3 : ℝ) * ((C.congestion x r : ℝ) * C.cost r (C.congestion x r))) :=
          Finset.sum_le_sum fun r _ ↦ hpt r
    _ = (5 / 3 : ℝ) * C.toGame.socialCost xOpt + (1 / 3 : ℝ) * C.toGame.socialCost x := by
          rw [hsc_eq xOpt hxOpt, hsc_eq x hx, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]

/-- **Affine congestion game CCE PoA `5 / 2` (`10.21`, [roughgarden2015]).**
Every coarse correlated equilibrium (and hence every correlated equilibrium and mixed Nash
equilibrium) of a finite affine congestion game has expected social cost at most `5 / 2` times the
optimal social cost. This differs from [roughgarden2015] Section 3 by packaging the finite-support
CCE consequence directly over `CongestionGame`. -/
@[main_result, cite roughgarden2015 "Section 3, affine congestion game CCE PoA"
    (relation := adapted)]
theorem affine_congestion_cce_poa_5_2 {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (C : CongestionGame ι R) (a b : R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hcost : ∀ r k, C.cost r k = a r * (k : ℝ) + b r)
    {μ : (∀ i : ι, C.strategies i) → ℝ}
    (hμ : IsCoarseCorrelatedEquilibrium
      (fun i (s : ∀ j : ι, C.strategies j) ↦ C.loss i (fun j ↦ (s j).1)) μ)
    (xOpt : ∀ i : ι, C.strategies i) :
    ∑ s, μ s * ∑ i : ι, C.loss i (fun j ↦ (s j).1) ≤
      (5 / 2 : ℝ) * ∑ i : ι, C.loss i (fun j ↦ (xOpt j).1) := by
  let ℓ : ι → (∀ j : ι, C.strategies j) → ℝ := fun i s ↦ C.loss i (fun j ↦ (s j).1)
  have hsm_base := affine_congestion_isSmooth_5_3_1_3 C a b ha hb hcost
  have hsm : (normalFormGame ℓ).IsSmooth (5 / 3) (1 / 3) := by
    intro s sOpt _ _
    have hmem_s : (fun j ↦ (s j).1) ∈ C.toGame.profiles := fun j _ ↦ (s j).2
    have hmem_o : (fun j ↦ (sOpt j).1) ∈ C.toGame.profiles := fun j _ ↦ (sOpt j).2
    have h := hsm_base hmem_s hmem_o
    have hdev : ∀ i : ι, ℓ i (deviate s i (sOpt i)) =
        C.toGame.loss i (deviate (fun j ↦ (s j).1) i (sOpt i).1) := by
      intro i; dsimp [ℓ, CongestionGame.toGame]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [deviate_same]
      · simp [deviate_of_ne _ hj]
    simpa only [hdev, normalFormGame, socialCost, CongestionGame.toGame, ℓ] using h
  have hbnd := smooth_coarse_correlated_poa_le hsm hμ xOpt
  linarith

/-- **Bayesian affine congestion game PoA `5 / 2` (`10.21`, [roughgarden2015]).**
For any finite Bayesian affine congestion game with an arbitrary (possibly correlated!) common prior
`π` and type-dependent nonnegative affine resource latencies `a t r * k + b t r`, every pure
Bayes–Nash equilibrium `s` satisfies `E_π[SC(t, s t)] ≤ (5 / 2) * E_π[SC(t, sOpt t)]` against
every feasible Bayesian routing strategy `sOpt`. This differs from [roughgarden2015] Section 6
by allowing correlated priors over type-dependent affine latency profiles. -/
@[main_result, cite roughgarden2015 "Section 6, Bayesian affine congestion PoA"
    (relation := adapted)]
theorem affine_congestion_bayesian_poa_5_2 {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    {T : ι → Type*} [∀ i, Fintype (T i)]
    (π : (∀ j, T j) → ℝ)
    (C : (∀ j, T j) → CongestionGame ι R)
    (a b : (∀ j, T j) → R → ℝ)
    (ha : ∀ t r, 0 ≤ a t r) (hb : ∀ t r, 0 ≤ b t r)
    (hcost : ∀ t r k, (C t).cost r k = a t r * (k : ℝ) + b t r)
    (hstr : ∀ t₁ t₂ i, (C t₁).strategies i = (C t₂).strategies i)
    (t₀ : ∀ j, T j)
    {s : ∀ i, T i → (C t₀).strategies i}
    (hs : IsFiniteBayesNash π
      (fun i t (x : ∀ j, (C t₀).strategies j) ↦ (C t).loss i (fun j ↦ (x j).1)) s)
    (sOpt : ∀ i, T i → (C t₀).strategies i) :
    ∑ t, π t * ∑ i : ι, (C t).loss i (fun j ↦ (s j (t j)).1) ≤
      (5 / 2 : ℝ) * ∑ t, π t * ∑ i : ι, (C t).loss i (fun j ↦ (sOpt j (t j)).1) := by
  let ℓ : ι → (∀ j, T j) → (∀ j, (C t₀).strategies j) → ℝ :=
    fun i t x ↦ (C t).loss i (fun j ↦ (x j).1)
  have hsm : ∀ t, (normalFormGame (fun i ↦ ℓ i t)).IsSmooth (5 / 3) (1 / 3) := by
    intro t x xOpt _ _
    have hsm_t := affine_congestion_isSmooth_5_3_1_3 (C t) (a t) (b t) (ha t) (hb t) (hcost t)
    have hx_mem : (fun j ↦ (x j).1) ∈ (C t).toGame.profiles := fun j _ ↦ by
      change (x j).1 ∈ ((C t).strategies j : Set (Finset R))
      exact Finset.mem_coe.mpr (hstr t₀ t j ▸ (x j).2)
    have ho_mem : (fun j ↦ (xOpt j).1) ∈ (C t).toGame.profiles := fun j _ ↦ by
      change (xOpt j).1 ∈ ((C t).strategies j : Set (Finset R))
      exact Finset.mem_coe.mpr (hstr t₀ t j ▸ (xOpt j).2)
    have h := hsm_t hx_mem ho_mem
    have hdev : ∀ i : ι, ℓ i t (deviate x i (xOpt i)) =
        (C t).toGame.loss i (deviate (fun j ↦ (x j).1) i (xOpt i).1) := by
      intro i; dsimp [ℓ, CongestionGame.toGame]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [deviate_same]
      · simp [deviate_of_ne _ hj]
    simpa only [hdev, normalFormGame, socialCost, CongestionGame.toGame, ℓ] using h
  have hbnd := smooth_finite_bayesian_poa_le hsm hs sOpt
  linarith

end ConcreteSmoothnessCorollaries

end OptimizationDynamics.Game
