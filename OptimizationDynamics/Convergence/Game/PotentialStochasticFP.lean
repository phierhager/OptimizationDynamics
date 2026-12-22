/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OptimizationDynamics.Foundations.Probability.Martingale.Convergence
import OptimizationDynamics.Foundations.Probability.Martingale.RobbinsSiegmund
import OptimizationDynamics.Operator.SmoothGradient
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.MixedExtension
public import OptimizationDynamics.Game.Potential
import OptimizationDynamics.Game.BestResponse

/-!
# Stochastic fictitious play in finite multiplayer exact-potential games (`11.03`)

Complements the zero-sum matrix theorems of `QuantitativeFictitiousPlay` by formalizing
**non-zero-sum multiplayer** stochastic fictitious play in arbitrary finite exact-potential games
`(normalForm ℓ).IsPotential P`:

1. `IsStochasticPotentialFP`: Robbins–Monro belief recursion
   `x (n + 1) ω = x n ω + η n • (q n ω - x n ω + ξ n ω)` with arbitrary mixed/pure best-response
   selections `q n ω` (arbitrary tie-breaking), diminishing nonsummable square-summable stepsizes,
   and centered `L²` martingale-difference noise `ξ n`.
2. **`stochasticPotentialFP_almost_sure_convergence` (`[monderer1996a]`, `[benaim1999]`)**:
   Almost surely, the expected potential `Φ(x_n)` converges to a finite limit, the weighted
   best-response improvement gaps are summable (`∑ η_n e_n < ∞`), the gap vanishes (`e_n → 0`),
   every cluster point of `(x_n ω)` is a mixed Nash equilibrium, and `(x_n ω)` approaches the
   set of mixed Nash equilibria (`𝓝ˢ`).
3. **`stochasticPotentialFP_expected_best_gap_le` (`[monderer1996a]`, `[benaim1999]`)**:
   Finite-time expected weighted Nash-gap bound
   `∑_{k < T} η_k E[e_k] ≤ Φ(x₀) - Φ_min + (L / 2) ∑_{k < T} η_k² (B² + σ_k²)`,
   yielding explicit `O(1 / √T)` expected minimum Nash-gap decay at `η_k = 1 / √T`.
-/

public section

open Finset Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OptimizationDynamics.Game

section PotentialStochasticFP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] {ℓ : ι → (∀ j, A j) → ℝ} {P : (∀ j, A j) → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Multilinear expected potential `Φ(x) = ∑ b, (∏ i, x i (b i)) * P b`. -/
def expectedPotential (P : (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ) : ℝ :=
  ∑ b : (∀ i, A i), (∏ i, x i (b i)) * P b

/-- Exact loss-vector difference identity for finite exact-potential games. -/
private lemma lossVec_sub_eq_potential (hP : (normalForm ℓ).IsPotential P)
    (x : ∀ i, A i → ℝ) (i : ι) (b c : A i) :
    lossVector ℓ i x b - lossVector ℓ i x c =
      lossVector (fun _ ↦ P) i x b - lossVector (fun _ ↦ P) i x c := by
  simp only [lossVector_eq_sum, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun r _ ↦ ?_
  let a := (Equiv.piSplitAt i A).symm (c, r)
  have he : deviate a i b = (Equiv.piSplitAt i A).symm (b, r) := by
    ext j; by_cases hj : j = i
    · subst j; simp only [deviate, Function.update_self, piSplitAt_symm_apply_self]
    · simp only [a, deviate, Function.update_of_ne hj, piSplitAt_symm_apply_of_ne _ _ _ hj]
  have h := hP (x := a) (by intro j _; exact Set.mem_univ _) i (y := b) (Set.mem_univ _)
  change ℓ i (deviate a i b) - ℓ i a = P (deviate a i b) - P a at h
  rw [he] at h; rw [h]

omit [(i : ι) → DecidableEq (A i)] in
private lemma expectedPotential_contDiff :
    ContDiff ℝ 2 (expectedPotential (A := A) P) := by
  unfold expectedPotential
  apply ContDiff.sum; intro b _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod; intro i _
  let Pr : (∀ j, A j → ℝ) →L[ℝ] (A i → ℝ) := ContinuousLinearMap.proj i
  let Ev : (A i → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (b i)
  exact (Ev.comp Pr).contDiff

private lemma expectedPotential_fderiv_gain (z w : ∀ i, A i → ℝ) :
    -(fderiv ℝ (expectedPotential (A := A) P) z (w - z)) =
      ∑ i : ι, (expectedPotential P z - ∑ b : A i, w i b * lossVector (fun _ ↦ P) i z b) := by
  have hΦ := expectedPotential_contDiff (A := A) (P := P)
  have hg' : (mixedExtension (fun _ : ι ↦ P)).operator z =
      fderiv ℝ (expectedPotential (A := A) P) z := by
    apply operator_eq_fderiv_of_potential (Φ := expectedPotential P) _
      (hΦ.differentiable (by decide) z)
    intro i u; rfl
  rw [← hg', operator_mixedExtension_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  change -(∑ b : A i, (w i b - z i b) * lossVector (fun _ ↦ P) i z b) = _
  rw [show expectedPotential P z = expectedLoss (fun _ ↦ P) i z from rfl,
    expectedLoss_eq_sum_mul_lossVector]
  simp only [sub_mul, sum_sub_distrib, neg_sub]

/-- **Stochastic fictitious play in a finite multiplayer exact-potential game (`11.03`).**
Iterates `x n ω` lie in the product simplex `(mixedExtension ℓ).profiles`, best-response choices
`q n ω` are arbitrary mixed (or pure) best responses against `x n ω`, stepsizes `η n` satisfy
Robbins–Monro conditions, and `ξ n` is centered `L²` martingale-difference noise adapted to `ℱ`. -/
structure IsStochasticPotentialFP (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (ℓ : ι → (∀ j, A j) → ℝ) (η : ℕ → ℝ)
    (x q ξ : ℕ → Ω → (∀ i, A i → ℝ)) : Prop where
  x_mem : ∀ n ω, x n ω ∈ (mixedExtension ℓ).profiles
  q_mem : ∀ n ω, q n ω ∈ (mixedExtension ℓ).profiles
  q_best : ∀ n ω i (b : A i),
    ∑ a : A i, q n ω i a * lossVector ℓ i (x n ω) a ≤ lossVector ℓ i (x n ω) b
  step_pos : ∀ n, 0 < η n
  step_not_summable : ¬ Summable η
  step_sq_summable : Summable fun n ↦ η n ^ 2
  x_adapted : StronglyAdapted ℱ x
  q_adapted : StronglyAdapted ℱ q
  ξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)
  ξ_L2 : ∀ n, MemLp (ξ n) 2 μ
  ξ_zero : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0
  ξ_var_sum : Summable fun n ↦ ∫ ω, η n ^ 2 * ‖ξ n ω‖ ^ 2 ∂μ
  recursion : ∀ n ω, x (n + 1) ω = x n ω + η n • (q n ω - x n ω + ξ n ω)

attribute [nolint provenance taxonomy]
  IsStochasticPotentialFP.x_mem IsStochasticPotentialFP.q_mem IsStochasticPotentialFP.q_best
  IsStochasticPotentialFP.step_pos IsStochasticPotentialFP.step_not_summable
  IsStochasticPotentialFP.step_sq_summable IsStochasticPotentialFP.x_adapted
  IsStochasticPotentialFP.q_adapted IsStochasticPotentialFP.ξ_meas
  IsStochasticPotentialFP.ξ_L2 IsStochasticPotentialFP.ξ_zero
  IsStochasticPotentialFP.ξ_var_sum IsStochasticPotentialFP.recursion

/-- Total best-response improvement gap `∑ i, (E[ℓ_i(x)] - ∑_a q_i(a) lossVector_i(x)(a))`,
which equals `-∇Φ(x)(q - x)` in an exact-potential game and upper bounds every player's unilateral
deviation gain. -/
noncomputable def potentialBRGap (P : (∀ j, A j) → ℝ) (x q : ∀ i, A i → ℝ) : ℝ :=
  -(fderiv ℝ (expectedPotential (A := A) P) x (q - x))

private lemma potentialBRGap_eq_sum_nonneg (hP : (normalForm ℓ).IsPotential P)
    {x q : ∀ i, A i → ℝ} (hx : x ∈ (mixedExtension ℓ).profiles)
    (hq : q ∈ (mixedExtension ℓ).profiles)
    (hbest : ∀ i (b : A i), ∑ a : A i, q i a * lossVector ℓ i x a ≤ lossVector ℓ i x b) :
    0 ≤ potentialBRGap P x q ∧
      (∀ i (b : A i), expectedLoss ℓ i x - lossVector ℓ i x b ≤ potentialBRGap P x q) ∧
      (∀ w ∈ (mixedExtension ℓ).profiles,
        -(fderiv ℝ (expectedPotential (A := A) P) x (w - x)) ≤ potentialBRGap P x q) := by
  have hchoice (i : ι) (b : A i) :
      ∑ a : A i, q i a * lossVector (fun _ ↦ P) i x a ≤ lossVector (fun _ ↦ P) i x b := by
    have hqi := (mem_profiles_mixedExtension ℓ).mp hq i
    have hsub := sum_congr (s₁ := univ) rfl fun a _ ↦ congrArg (fun r ↦ q i a * r)
      (lossVec_sub_eq_potential hP x i a b)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hqi.2, one_mul] at hsub
    linarith [hbest i b]
  have hterm_nn (i : ι) :
      0 ≤ expectedPotential P x - ∑ a : A i, q i a * lossVector (fun _ ↦ P) i x a := by
    have hxi := (mem_profiles_mixedExtension ℓ).mp hx i
    have hs := sum_le_sum (s := (univ : Finset (A i))) fun b _ ↦
      mul_le_mul_of_nonneg_left (by
        have := hchoice i b; exact this) (hxi.1 b)
    rw [← sum_mul, hxi.2, one_mul] at hs
    have hx_eq : expectedPotential P x = ∑ b : A i, x i b * lossVector (fun _ ↦ P) i x b := by
      change expectedLoss (fun _ ↦ P) i x = _
      exact expectedLoss_eq_sum_mul_lossVector _ _ _
    linarith
  have heq : potentialBRGap P x q =
      ∑ i : ι, (expectedPotential P x - ∑ a : A i, q i a * lossVector (fun _ ↦ P) i x a) :=
    expectedPotential_fderiv_gain x q
  refine ⟨by rw [heq]; exact sum_nonneg fun i _ ↦ hterm_nn i, fun i b ↦ ?_, fun w hw ↦ ?_⟩
  · have hxi := (mem_profiles_mixedExtension ℓ).mp hx i
    have hsub := sum_congr (s₁ := univ) rfl fun a _ ↦ congrArg (fun r ↦ x i a * r)
      (lossVec_sub_eq_potential hP x i a b)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hxi.2, one_mul,
      ← expectedLoss_eq_sum_mul_lossVector] at hsub
    rw [hsub, heq]
    have hle : expectedPotential P x - lossVector (fun _ ↦ P) i x b ≤
        expectedPotential P x - ∑ a : A i, q i a * lossVector (fun _ ↦ P) i x a :=
      sub_le_sub_left (hchoice i b) _
    exact hle.trans (single_le_sum (fun j _ ↦ hterm_nn j) (mem_univ i))
  · rw [expectedPotential_fderiv_gain, heq]
    refine sum_le_sum fun i _ ↦ sub_le_sub_left ?_ _
    have hwi := (mem_profiles_mixedExtension ℓ).mp hw i
    have hsum := sum_le_sum (s := (univ : Finset (A i))) fun b _ ↦
      mul_le_mul_of_nonneg_left (hchoice i b) (hwi.1 b)
    rwa [← sum_mul, hwi.2, one_mul] at hsum

/-- **Almost-sure convergence of multiplayer stochastic fictitious play in finite exact-potential
games (`11.03`, `[monderer1996a]`, `[benaim1999]`).**
On a probability space `(Ω, ℱ, μ)` with arbitrary `L²` martingale-difference noise `ξ` and
Robbins–Monro stepsizes `η`, almost surely:
1. the expected potential `Φ(x_n)` converges to a finite limit,
2. the weighted best-response improvement gaps are summable (`∑ η_n e_n < ∞`),
3. `e_n → 0`,
4. every cluster point of `(x_n ω)` is a mixed Nash equilibrium, and
5. `x_n ω` approaches the set of mixed Nash equilibria (`𝓝ˢ`).

This differs from `[monderer1996a]` by handling general non-zero-sum multiplayer stochastic
fictitious play with arbitrary mixed best-response tie-breaking and `L²` martingale-difference
noise via Robbins–Siegmund and the potential descent inequality. -/
@[main_result, cite monderer1996a "Fictitious play property for finite identical-interest games"
    (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := almostSure)]
theorem stochasticPotentialFP_almost_sure_convergence [IsProbabilityMeasure μ]
    (hP : (normalForm ℓ).IsPotential P)
    {η : ℕ → ℝ} {x q ξ : ℕ → Ω → (∀ i, A i → ℝ)}
    (hfp : IsStochasticPotentialFP ℱ μ ℓ η x q ξ) :
    ∀ᵐ ω ∂μ,
      (∃ l : ℝ, Tendsto (fun n ↦ expectedPotential P (x n ω)) atTop (𝓝 l)) ∧
      Summable (fun n ↦ η n * potentialBRGap P (x n ω) (q n ω)) ∧
      Tendsto (fun n ↦ potentialBRGap P (x n ω) (q n ω)) atTop (𝓝 0) ∧
      (∀ p, MapClusterPt p atTop (fun n ↦ x n ω) → (mixedExtension ℓ).IsNashEquilibrium p) ∧
      Tendsto (fun n ↦ x n ω) atTop (𝓝ˢ {p | (mixedExtension ℓ).IsNashEquilibrium p}) := by
  let E := ∀ i, A i → ℝ
  let S : Set E := (mixedExtension ℓ).profiles
  let Φ : E → ℝ := expectedPotential P
  let F := fderiv ℝ Φ
  have hSconv : Convex ℝ S := convex_pi fun _ _ ↦ convex_simplex
  have hScomp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_simplex
  have hSclosed : IsClosed S := hScomp.isClosed
  have hSne : S.Nonempty := by
    have : Nonempty Ω := by
      by_contra h; rw [not_nonempty_iff] at h
      have hu := measure_univ (μ := μ)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu
      exact zero_ne_one hu
    exact ⟨x 0 (Classical.arbitrary _), hfp.x_mem 0 _⟩
  have hΦ : ContDiff ℝ 2 Φ := expectedPotential_contDiff
  have hF : ContDiff ℝ 1 F := hΦ.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero hSconv hScomp
  have hg : ContDiff ℝ 1 (fun z : E × E ↦ -(F z.1 (z.2 - z.1))) :=
    (hF.comp contDiff_fst |>.clm_apply (contDiff_snd.sub contDiff_fst)).neg
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (hSconv.prod hSconv) (hScomp.prod hScomp)
  obtain ⟨C, hC⟩ := hScomp.isBounded.exists_norm_le
  let B : ℝ := max (2 * C) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hqx_bd (n : ℕ) (ω : Ω) : ‖q n ω - x n ω‖ ≤ B :=
    (norm_sub_le _ _).trans ((add_le_add (hC _ (hfp.q_mem n ω)) (hC _ (hfp.x_mem n ω))).trans
      (by dsimp [B]; linarith [le_max_left (2 * C) 0]))
  obtain ⟨zMin, _, hzMin⟩ := hScomp.exists_isMinOn hSne hΦ.continuous.continuousOn
  obtain ⟨zMax, _, hzMax⟩ := hScomp.exists_isMaxOn hSne hΦ.continuous.continuousOn
  let V : ℕ → Ω → ℝ := fun n ω ↦ Φ (x n ω) - Φ zMin
  let e : ℕ → Ω → ℝ := fun n ω ↦ potentialBRGap P (x n ω) (q n ω)
  let b : ℕ → Ω → ℝ := fun n ω ↦ (L : ℝ) * η n ^ 2 * (B ^ 2 + ‖ξ n ω‖ ^ 2)
  let c : ℕ → Ω → ℝ := fun n ω ↦ η n * e n ω
  have hV_m : StronglyAdapted ℱ V := fun n ↦
    (hΦ.continuous.comp_stronglyMeasurable (hfp.x_adapted n)).sub stronglyMeasurable_const
  have hV_nn : ∀ n ω, 0 ≤ V n ω := fun n ω ↦ sub_nonneg.mpr (hzMin (hfp.x_mem n ω))
  have hV_int (n : ℕ) : Integrable (V n) μ :=
    Integrable.of_bound ((hV_m n).mono (ℱ.le n)).aestronglyMeasurable (Φ zMax - Φ zMin)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hV_nn n ω)]
        exact sub_le_sub_right (hzMax (hfp.x_mem n ω)) _)
  have he_m : StronglyAdapted ℱ e := fun n ↦ by
    have hp : StronglyMeasurable[ℱ n] (fun ω ↦ (x n ω, q n ω)) :=
      (hfp.x_adapted n).prodMk (hfp.q_adapted n)
    exact hg.continuous.comp_stronglyMeasurable hp
  have he_nn : ∀ n ω, 0 ≤ e n ω := fun n ω ↦
    (potentialBRGap_eq_sum_nonneg hP (hfp.x_mem n ω) (hfp.q_mem n ω) (hfp.q_best n ω)).1
  have hF_bd : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ z ∈ S, ‖F z‖ ≤ MF := by
    obtain ⟨M₀, hM₀⟩ := (hScomp.image (hF.continuous.norm)).isBounded.exists_norm_le
    exact ⟨max M₀ 0, le_max_right _ _, fun z hz ↦ by
      have := hM₀ ‖F z‖ (mem_image_of_mem _ hz)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)⟩
  obtain ⟨MF, hMF_nn, hMF⟩ := hF_bd
  have hpt (n : ℕ) (ω : Ω) :
      V (n + 1) ω ≤ V n ω + η n * F (x n ω) (ξ n ω) + b n ω - c n ω := by
    have hd := descentLemma_fderiv hSconv (hfp.x_mem n ω) (hfp.x_mem (n + 1) ω)
      (fun z _ ↦ (hΦ.differentiable (by decide) z).hasFDerivAt) hL
    have hdiff : x (n + 1) ω - x n ω = η n • (q n ω - x n ω + ξ n ω) := by
      rw [hfp.recursion n ω]; abel
    have hlin : F (x n ω) (x (n + 1) ω - x n ω) = -c n ω + η n * F (x n ω) (ξ n ω) := by
      rw [hdiff, map_smul, map_add, smul_eq_mul]; dsimp [c, e, potentialBRGap]; ring
    have hsq : ‖x (n + 1) ω - x n ω‖ ^ 2 ≤ 2 * η n ^ 2 * (B ^ 2 + ‖ξ n ω‖ ^ 2) := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (hfp.step_pos n).le, mul_pow]
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (q n ω - x n ω) (ξ n ω)) 2
      have h2 : ‖q n ω - x n ω + ξ n ω‖ ^ 2 ≤ 2 * (B ^ 2 + ‖ξ n ω‖ ^ 2) := by
        have hq := pow_le_pow_left₀ (norm_nonneg _) (hqx_bd n ω) 2
        nlinarith [sq_nonneg (‖q n ω - x n ω‖ - ‖ξ n ω‖)]
      nlinarith [sq_nonneg (η n)]
    dsimp [V, b]
    have hLmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (L : ℝ) / 2 by positivity)
    linarith [hd, hlin, hLmul]
  have hinner_int (n : ℕ) : Integrable (fun ω ↦ F (x n ω) (ξ n ω)) μ := by
    have hdom := ((hfp.ξ_L2 n).norm.integrable one_le_two).const_mul MF
    have hsm : StronglyMeasurable (fun ω ↦ F (x n ω) (ξ n ω)) := by
      have hdecomp (ω : Ω) : F (x n ω) (ξ n ω) =
          ∑ i : ι, ∑ a : A i, F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a := by
        have hvec : ξ n ω =
            ∑ i : ι, ∑ a : A i, ξ n ω i a • Pi.single i (Pi.single a (1 : ℝ)) := by
          ext j b
          rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
          · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
            rw [Finset.sum_eq_single b]
            · simp
            · intro a _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro i _ hne
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne),
              Pi.zero_apply, smul_zero, Finset.sum_const_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        conv_lhs => rw [hvec]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      rw [show (fun ω ↦ F (x n ω) (ξ n ω)) =
          fun ω ↦ ∑ i : ι, ∑ a : A i, F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a
        from funext hdecomp]
      refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun a _ ↦ ?_
      let ev : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : ι ↦ A j → ℝ) i)
      let cf : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (Pi.single a 1))
      exact ((cf.continuous.comp hF.continuous).comp_stronglyMeasurable
        ((hfp.x_adapted n).mono (ℱ.le n))).mul
        (ev.continuous.comp_stronglyMeasurable ((hfp.ξ_meas n).mono (ℱ.le (n + 1))))
    refine hdom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    exact ((F (x n ω)).le_opNorm (ξ n ω)).trans
      (mul_le_mul_of_nonneg_right (hMF _ (hfp.x_mem n ω)) (norm_nonneg _))
  have hinner_zero (n : ℕ) : μ[fun ω ↦ F (x n ω) (ξ n ω) | ℱ n] =ᵐ[μ] 0 := by
    have hdecomp : (fun ω ↦ F (x n ω) (ξ n ω)) =
        ∑ i : ι, ∑ a : A i,
          fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a := by
      ext ω
      simp only [Finset.sum_apply]
      have hvec : ξ n ω =
          ∑ i : ι, ∑ a : A i, ξ n ω i a • Pi.single i (Pi.single a (1 : ℝ)) := by
        ext j b
        rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
        · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro i _ hne
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne),
            Pi.zero_apply, smul_zero, Finset.sum_const_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_lhs => rw [hvec]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    have hterm_int (i : ι) (a : A i) :
        Integrable (fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a) μ := by
      let ev : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : ι ↦ A j → ℝ) i)
      let cf : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (Pi.single a 1))
      have hsm := ((cf.continuous.comp hF.continuous).comp_stronglyMeasurable
        ((hfp.x_adapted n).mono (ℱ.le n))).mul
        (ev.continuous.comp_stronglyMeasurable ((hfp.ξ_meas n).mono (ℱ.le (n + 1))))
      have hnb : ‖(Pi.single i (Pi.single a (1 : ℝ)) : E)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
        by_cases hj : j = i
        · subst hj; simp only [Pi.single_eq_same]
          refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_
          by_cases hb : b = a <;> simp [hb]
        · simp [Pi.single_eq_of_ne hj]
      refine (((hfp.ξ_L2 n).norm.integrable one_le_two).const_mul MF).mono'
        hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |F (x n ω) (Pi.single i (Pi.single a 1))| ≤ MF :=
        ((F (x n ω)).le_opNorm _).trans
          ((mul_le_mul (hMF _ (hfp.x_mem n ω)) hnb (norm_nonneg _) hMF_nn).trans_eq (mul_one _))
      have h2 : |ξ n ω i a| ≤ ‖ξ n ω‖ :=
        (norm_le_pi_norm (ξ n ω i) a).trans (norm_le_pi_norm (ξ n ω) i)
      exact mul_le_mul h1 h2 (abs_nonneg _) hMF_nn
    have hterm_zero (i : ι) (a : A i) :
        μ[fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a | ℱ n] =ᵐ[μ] 0 := by
      let ev : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : ι ↦ A j → ℝ) i)
      let cf : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (Pi.single a 1))
      have hXm : StronglyMeasurable[ℱ n] (fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1))) :=
        (cf.continuous.comp hF.continuous).comp_stronglyMeasurable (hfp.x_adapted n)
      have hev_int : Integrable (fun ω ↦ ev (ξ n ω)) μ :=
        ev.integrable_comp ((hfp.ξ_L2 n).integrable one_le_two)
      have hpull := condExp_mul_of_stronglyMeasurable_left hXm (hterm_int i a) hev_int
      have hc := ev.comp_condExp_comm ((hfp.ξ_L2 n).integrable one_le_two) (m := ℱ n)
      filter_upwards [hpull, hc, hfp.ξ_zero n] with ω h1 h2 h3
      have hpull' : μ[fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a | ℱ n] ω =
          F (x n ω) (Pi.single i (Pi.single a 1)) * μ[fun ω ↦ ev (ξ n ω) | ℱ n] ω := h1
      have h2' : μ[fun ω ↦ ev (ξ n ω) | ℱ n] ω = ev (μ[ξ n | ℱ n] ω) := h2.symm
      change μ[ξ n | ℱ n] ω = 0 at h3
      change μ[fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a | ℱ n] ω = 0
      rw [hpull', h2', h3, map_zero, mul_zero]
    rw [hdecomp]
    have hsum1 := condExp_finsetSum (μ := μ) (m := ℱ n) (s := Finset.univ)
      (f := fun i : ι ↦ ∑ a : A i, fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a)
      (fun i _ ↦ (integrable_finsetSum Finset.univ fun a _ ↦ hterm_int i a).congr
        (ae_of_all _ fun ω ↦ by simp [Finset.sum_apply]))
    have hsum2 (i : ι) := condExp_finsetSum (μ := μ) (m := ℱ n) (s := Finset.univ)
      (f := fun a : A i ↦ fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a)
      (fun a _ ↦ hterm_int i a)
    filter_upwards [hsum1, ae_all_iff.mpr hsum2,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun a ↦ hterm_zero i a] with ω h1 h2 h3
    change μ[∑ i : ι, ∑ a : A i,
      fun ω ↦ F (x n ω) (Pi.single i (Pi.single a 1)) * ξ n ω i a | ℱ n] ω = 0
    rw [h1]; simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [h2 i]; simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ ↦ h3 i a
  have hb_int (n : ℕ) : Integrable (b n) μ :=
    ((integrable_const (B ^ 2)).add (hfp.ξ_L2 n).norm.integrable_sq).const_mul _
  have hc_int (n : ℕ) : Integrable (c n) μ :=
    Integrable.of_bound (((he_m n).const_mul (η n)).mono (ℱ.le n)).aestronglyMeasurable
      (η n * (MF * B))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hfp.step_pos n).le (he_nn n ω))]
        refine mul_le_mul_of_nonneg_left ?_ (hfp.step_pos n).le
        have h1 : |-(F (x n ω) (q n ω - x n ω))| ≤ MF * B := by
          rw [abs_neg]
          exact ((F (x n ω)).le_opNorm _).trans
            (mul_le_mul (hMF _ (hfp.x_mem n ω)) (hqx_bd n ω) (norm_nonneg _) hMF_nn)
        exact (le_abs_self _).trans h1)
  let bP : ℕ → Ω → ℝ := fun n ω ↦ max 0 (μ[b n | ℱ n] ω)
  have hbP_m : StronglyAdapted ℱ bP := fun n ↦
    continuous_max.comp_stronglyMeasurable
      (stronglyMeasurable_const.prodMk (stronglyMeasurable_condExp (m := ℱ n)))
  have hbP_nn : ∀ n ω, 0 ≤ bP n ω := fun _ _ ↦ le_max_left _ _
  have hbP_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦ bP n ω) := by
    have hsum_int : Summable fun n ↦ ∫ ω, bP n ω ∂μ := by
      have heq (n : ℕ) : ∫ ω, bP n ω ∂μ = ∫ ω, b n ω ∂μ := by
        have hnn : 0 ≤ᵐ[μ] μ[b n | ℱ n] :=
          condExp_nonneg (ae_of_all _ fun _ ↦ by dsimp [b]; positivity)
        have hae : bP n =ᵐ[μ] μ[b n | ℱ n] := hnn.mono fun ω hω ↦ max_eq_right hω
        rw [integral_congr_ae hae, integral_condExp (ℱ.le n)]
      simp_rw [heq]
      have hrew (n : ℕ) : ∫ ω, b n ω ∂μ =
          (L : ℝ) * B ^ 2 * η n ^ 2 + (L : ℝ) * ∫ ω, η n ^ 2 * ‖ξ n ω‖ ^ 2 ∂μ := by
        dsimp [b]
        have ha := integral_add (integrable_const (B ^ 2)) (hfp.ξ_L2 n).norm.integrable_sq
        rw [integral_const_mul, ha, integral_const, smul_eq_mul, probReal_univ, one_mul,
          integral_const_mul]
        ring
      simp_rw [hrew]
      exact (hfp.step_sq_summable.mul_left ((L : ℝ) * B ^ 2)).add (hfp.ξ_var_sum.mul_left (L : ℝ))
    have hlint : ∫⁻ ω, ∑' n, ENNReal.ofReal (bP n ω) ∂μ ≠ ∞ := by
      have hm (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (bP n ω)) μ :=
        (ENNReal.measurable_ofReal.comp ((hbP_m n).mono (ℱ.le n)).measurable).aemeasurable
      rw [lintegral_tsum hm]
      have heq (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (bP n ω) ∂μ = ENNReal.ofReal (∫ ω, bP n ω ∂μ) := by
        have hi : Integrable (bP n) μ :=
          (integrable_const 0).sup integrable_condExp
        exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hbP_nn n))).symm
      simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ integral_nonneg (hbP_nn n)) hsum_int]
      exact ENNReal.ofReal_ne_top
    have hae := ae_lt_top (Measurable.tsum fun n ↦
      ENNReal.measurable_ofReal.comp ((hbP_m n).mono (ℱ.le n)).measurable) hlint
    filter_upwards [hae] with ω hω
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hbP_nn _ ω)] using
      ENNReal.summable_toReal hω.ne
  have hV_step (n : ℕ) :
      μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + (0 : ℝ)) * V n ω + bP n ω - c n ω := by
    have hi1 := hV_int n
    have hi2 := (hinner_int n).const_mul (η n)
    have hi3 := hb_int n
    have hi4 := hc_int n
    have hmono := condExp_mono (m := ℱ n) (hV_int (n + 1)) (((hi1.add hi2).add hi3).sub hi4)
      (ae_of_all _ (hpt n))
    have hs1 := condExp_sub ((hi1.add hi2).add hi3) hi4 (ℱ n)
    have ha1 := condExp_add (hi1.add hi2) hi3 (ℱ n)
    have ha2 := condExp_add hi1 hi2 (ℱ n)
    filter_upwards [hmono, hs1, ha1, ha2, hinner_zero n,
      condExp_congr_ae (m := ℱ n) (ae_of_all _ fun ω ↦
        (smul_eq_mul (η n) (F (x n ω) (ξ n ω))).symm),
      condExp_smul (μ := μ) (m := ℱ n) (η n) (fun ω ↦ F (x n ω) (ξ n ω))]
      with ω h0 hS1 hA1 hA2 hI hc1 hM1
    have hVce := congrArg (fun f : Ω → ℝ ↦ f ω)
      (condExp_of_stronglyMeasurable (ℱ.le n) (hV_m n) (hV_int n))
    have hc_m : StronglyMeasurable[ℱ n] (c n) := (he_m n).const_mul (η n)
    have hCce := congrArg (fun f : Ω → ℝ ↦ f ω)
      (condExp_of_stronglyMeasurable (ℱ.le n) hc_m (hc_int n))
    have hm1 := hc1.trans hM1
    have hbp : μ[b n | ℱ n] ω ≤ bP n ω := le_max_right _ _
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
    have hrew := hS1.trans (by rw [hA1, hA2, hVce, hm1, hI, hCce])
    linarith
  have hRS := MeasureTheory.robbinsSiegmund (ℱ := ℱ) (V := V) (a := fun _ _ ↦ 0) (b := bP) (c := c)
    hV_m (fun _ ↦ stronglyMeasurable_const) hbP_m (fun n ↦ (he_m n).const_mul (η n))
    hV_nn (fun _ _ ↦ le_rfl) hbP_nn (fun n ω ↦ mul_nonneg (hfp.step_pos n).le (he_nn n ω))
    hV_int hV_step
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hfp.step_sq_summable.tendsto_atTop_zero
    simpa [Function.comp_def, Real.sqrt_sq (hfp.step_pos _).le] using hrt
  have hM_conv : ∀ᵐ ω ∂μ, ∃ l : E, Tendsto (fun n ↦ ∑ k ∈ range n, η k • ξ k ω) atTop (𝓝 l) := by
    have hcoord (i : ι) (a : A i) : ∀ᵐ ω ∂μ, ∃ l : ℝ,
        Tendsto (fun n ↦ ∑ k ∈ range n, η k * ξ k ω i a) atTop (𝓝 l) := by
      let ev : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : ι ↦ A j → ℝ) i)
      have hev_norm (v : E) : |ev v| ≤ ‖v‖ :=
        (norm_le_pi_norm (v i) a).trans (norm_le_pi_norm v i)
      have hmem2 (n : ℕ) : MemLp (fun ω ↦ η n * ev (ξ n ω)) 2 μ :=
        (((hfp.ξ_L2 n).norm).mono'
          ((ev.continuous.comp_stronglyMeasurable ((hfp.ξ_meas n).mono (ℱ.le (n + 1))))
            |>.aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hev_norm (ξ n ω))).const_mul (η n)
      have hce0 (n : ℕ) : μ[fun ω ↦ η n * ev (ξ n ω) | ℱ n] =ᵐ[μ] 0 := by
        have hc := ev.comp_condExp_comm ((hfp.ξ_L2 n).integrable one_le_two) (m := ℱ n)
        filter_upwards [condExp_congr_ae (m := ℱ n) (ae_of_all _ fun ω ↦
            (smul_eq_mul (η n) (ev (ξ n ω))).symm),
          condExp_smul (μ := μ) (m := ℱ n) (η n) (fun ω ↦ ev (ξ n ω)),
          hc, hfp.ξ_zero n] with ω h1 h2 h3 h4
        change μ[fun ω ↦ η n * ev (ξ n ω) | ℱ n] ω = 0
        have h3' : μ[fun ω ↦ ev (ξ n ω) | ℱ n] ω = ev (μ[ξ n | ℱ n] ω) := h3.symm
        change μ[ξ n | ℱ n] ω = 0 at h4
        have h1' : μ[fun ω ↦ η n * ev (ξ n ω) | ℱ n] ω =
            μ[η n • fun ω ↦ ev (ξ n ω) | ℱ n] ω := h1
        dsimp only [Pi.smul_apply, smul_eq_mul] at h2
        rw [h1', h2, h3', h4, map_zero, mul_zero]
      have hsum_i : Summable fun n ↦ ∫ ω, (η n * ev (ξ n ω)) ^ 2 ∂μ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
          hfp.ξ_var_sum
        refine integral_mono (hmem2 n).integrable_sq
          ((hfp.ξ_L2 n).norm.integrable_sq.const_mul (η n ^ 2)) fun ω ↦ ?_
        have hsq : (ev (ξ n ω)) ^ 2 ≤ ‖ξ n ω‖ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hev_norm (ξ n ω)) 2
          rwa [sq_abs] at this
        nlinarith [sq_nonneg (η n)]
      exact ae_tendsto_sum_range_of_summable_integral_sq (ℱ := ℱ)
        (fun n ↦ (ev.continuous.comp_stronglyMeasurable (hfp.ξ_meas n)).const_mul (η n))
        hmem2 hce0 hsum_i
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun a ↦ hcoord i a] with ω hω
    choose l hl using hω
    exact ⟨l, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun a ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hl i a⟩
  -- Use `e (n+1) ≤ e n + K * ‖x (n+1) - x n‖` and the Cauchy noise sequence `∑ η_k ξ_k`!
  filter_upwards [hRS, hbP_sum, hM_conv] with ω hωRS hωb ⟨lM, hlM⟩
  have ⟨⟨lV, hlV⟩, hcsum⟩ := hωRS summable_zero hωb
  have hΦ_lim : ∃ l : ℝ, Tendsto (fun n ↦ Φ (x n ω)) atTop (𝓝 l) :=
    ⟨lV + Φ zMin, by simpa [V] using hlV.add_const (Φ zMin)⟩
  have he_zero : Tendsto (fun n ↦ e n ω) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∀ N, ∃ n ≥ N, ε ≤ e n ω := fun N ↦ by
      obtain ⟨n, hn, h⟩ := hfreq N
      exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (he_nn n ω)] using h⟩
    have hlow : ∀ N, ∃ m ≥ N, e m ω < ε / 2 := fun N ↦ by
      by_contra hall; push Not at hall
      have hle : ∀ n, η (N + n) ≤ (2 / ε) * (η (N + n) * e (N + n) ω) := fun n ↦ by
        have h1 := mul_le_mul_of_nonneg_left
          (hall (N + n) (Nat.le_add_right _ _)) (hfp.step_pos (N + n)).le
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        nlinarith [h1]
      have htail : Summable fun n ↦ η (N + n) :=
        Summable.of_nonneg_of_le (fun _ ↦ (hfp.step_pos _).le) hle
          ((hcsum.comp_injective (add_right_injective N)).mul_left (2 / ε))
      exact hfp.step_not_summable ((summable_nat_add_iff N).mp (by simpa [add_comm] using htail))
    let δ : ℝ := ε / (4 * ((K : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have htail_e : Tendsto (fun N ↦ ∑' k : ℕ, η (N + k) * e (N + k) ω) atTop (𝓝 0) := by
      simpa only [add_comm] using tendsto_sum_nat_add (fun k ↦ η k * e k ω)
    have htail_mul : Tendsto (fun N ↦ 2 * B / ε * ∑' k : ℕ, η (N + k) * e (N + k) ω)
        atTop (𝓝 0) := by
      simpa using htail_e.const_mul (2 * B / ε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (htail_mul.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4)))
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hlM.cauchySeq (δ / 2) (half_pos hδ)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      ((hη_zero.mul_const B).eventually (gt_mem_nhds (by simp [hδ] : 0 * B < δ / 4)))
    let N : ℕ := max N₁ (max N₂ N₃)
    obtain ⟨m, hmN, hem⟩ := hlow N
    obtain ⟨n₀, hn₀m, hen₀⟩ := hfreq' (m + 1)
    have hex : ∃ n, m < n ∧ ε ≤ e n ω := ⟨n₀, by omega, hen₀⟩
    let n : ℕ := Nat.find hex
    have hn_gt : m < n := (Nat.find_spec hex).1
    have hen : ε ≤ e n ω := (Nat.find_spec hex).2
    let S := (Finset.Ico m n).filter (fun j ↦ e j ω < ε / 2)
    have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hn_gt⟩, hem⟩⟩
    let j : ℕ := S.max' hSne
    have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hmj : m ≤ j := (Finset.mem_Ico.mp hj_mem.1).1
    have hjn : j < n := (Finset.mem_Ico.mp hj_mem.1).2
    have hej : e j ω < ε / 2 := hj_mem.2
    have hmid : ∀ k, j < k → k < n → ε / 2 ≤ e k ω := fun k hjk hkn ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (Finset.le_max' S k
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hkn⟩, hlt⟩)) (not_le.mpr hjk)
    have hdx_lt : ‖x n ω - x j ω‖ < δ := by
      have htel : x n ω - x j ω =
          (∑ k ∈ Finset.Ico j n, η k • (q k ω - x k ω)) +
          (∑ k ∈ Finset.Ico j n, η k • ξ k ω) := by
        have hind : ∀ d : ℕ, x (j + d) ω - x j ω =
            (∑ k ∈ Finset.Ico j (j + d), η k • (q k ω - x k ω)) +
            (∑ k ∈ Finset.Ico j (j + d), η k • ξ k ω) := fun d ↦ by
          induction d with
          | zero => simp
          | succ d ih =>
            rw [show j + (d + 1) = (j + d) + 1 by omega, hfp.recursion (j + d) ω,
              sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), smul_add,
              show x (j + d) ω + (η (j + d) • (q (j + d) ω - x (j + d) ω) +
                η (j + d) • ξ (j + d) ω) - x j ω =
                (x (j + d) ω - x j ω) + (η (j + d) • (q (j + d) ω - x (j + d) ω) +
                η (j + d) • ξ (j + d) ω) by abel, ih]
            abel
        simpa [show j + (n - j) = n by omega] using hind (n - j)
      have hdrift : ‖∑ k ∈ Finset.Ico j n, η k • (q k ω - x k ω)‖ < δ / 2 := by
        have h1 : ‖∑ k ∈ Finset.Ico j n, η k • (q k ω - x k ω)‖ ≤
            B * ∑ k ∈ Finset.Ico j n, η k := by
          calc _ ≤ ∑ k ∈ Finset.Ico j n, ‖η k • (q k ω - x k ω)‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.Ico j n, η k * B := sum_le_sum fun k _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (hfp.step_pos k).le]
                exact mul_le_mul_of_nonneg_left (hqx_bd k ω) (hfp.step_pos k).le
            _ = _ := by rw [mul_comm, sum_mul]
        have hsplit : Finset.Ico j n = insert j (Finset.Ico (j + 1) n) := by
          ext k; simp [Finset.mem_Ico]; omega
        have h2 : ∑ k ∈ Finset.Ico (j + 1) n, η k ≤
            (2 / ε) * ∑' k : ℕ, η (N₁ + k) * e (N₁ + k) ω := by
          have ha : ∑ k ∈ Finset.Ico (j + 1) n, η k ≤
              (2 / ε) * ∑ k ∈ Finset.Ico (j + 1) n, η k * e k ω := by
            rw [mul_sum]; refine sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            have := mul_le_mul_of_nonneg_left (hmid k (by omega) hk.2) (hfp.step_pos k).le
            rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
          have hb : ∑ k ∈ Finset.Ico (j + 1) n, η k * e k ω ≤
              ∑' k : ℕ, η (N₁ + k) * e (N₁ + k) ω := by
            have hsub : Finset.Ico (j + 1) n ⊆ (range (n - N₁)).image (fun k ↦ N₁ + k) :=
              fun k hk ↦ by
                rw [Finset.mem_Ico] at hk; rw [Finset.mem_image]
                exact ⟨k - N₁, mem_range.mpr (by omega), by omega⟩
            calc _ ≤ ∑ k ∈ (range (n - N₁)).image (fun k ↦ N₁ + k), η k * e k ω :=
                  sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                    mul_nonneg (hfp.step_pos k).le (he_nn k ω)
              _ = ∑ k ∈ range (n - N₁), η (N₁ + k) * e (N₁ + k) ω :=
                  Finset.sum_image fun _ _ _ _ hab ↦ by omega
              _ ≤ _ := (hcsum.comp_injective (add_right_injective N₁)).sum_le_tsum _
                  fun _ _ ↦ mul_nonneg (hfp.step_pos _).le (he_nn _ ω)
          exact ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))
        have hB_lt : B * η j < δ / 4 := by
          simpa [mul_comm] using hN₃ j (by omega)
        have ht_lt : B * ((2 / ε) * ∑' k : ℕ, η (N₁ + k) * e (N₁ + k) ω) < δ / 4 := by
          have h := hN₁ N₁ le_rfl
          have heq : B * ((2 / ε) * ∑' k : ℕ, η (N₁ + k) * e (N₁ + k) ω) =
              (2 * B / ε) * ∑' k : ℕ, η (N₁ + k) * e (N₁ + k) ω := by ring
          linarith
        have hsum_bd : B * ∑ k ∈ Finset.Ico j n, η k < δ / 2 := by
          rw [hsplit, sum_insert (by simp), mul_add]
          linarith [hB_lt, ht_lt, mul_le_mul_of_nonneg_left h2 hB_nn]
        exact h1.trans_lt hsum_bd
      have hnoise : ‖∑ k ∈ Finset.Ico j n, η k • ξ k ω‖ < δ / 2 := by
        have hdiff : ∑ k ∈ Finset.Ico j n, η k • ξ k ω =
            (∑ k ∈ range n, η k • ξ k ω) - (∑ k ∈ range j, η k • ξ k ω) := by
          rw [← sum_range_add_sum_Ico (fun k ↦ η k • ξ k ω) hjn.le]; abel
        rw [hdiff, ← dist_eq_norm]; exact hN₂ n (by omega) j (by omega)
      rw [htel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hstep_e : e n ω ≤ e j ω + (K : ℝ) * ‖x n ω - x j ω‖ := by
      have hdist := hK.dist_le_mul (x n ω, q n ω) ⟨hfp.x_mem n ω, hfp.q_mem n ω⟩
        (x j ω, q n ω) ⟨hfp.x_mem j ω, hfp.q_mem n ω⟩
      change dist (e n ω) (-(F (x j ω) (q n ω - x j ω))) ≤
        (K : ℝ) * max (dist (x n ω) (x j ω)) (dist (q n ω) (q n ω)) at hdist
      rw [Real.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm] at hdist
      have hmax := (potentialBRGap_eq_sum_nonneg hP (hfp.x_mem j ω) (hfp.q_mem j ω)
        (hfp.q_best j ω)).2.2 (q n ω) (hfp.q_mem n ω)
      linarith [(le_abs_self _).trans hdist]
    have hKδ : (K : ℝ) * δ ≤ ε / 4 := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hdx_lt.le K.coe_nonneg]
  have hclust : ∀ p, MapClusterPt p atTop (fun n ↦ x n ω) →
      (mixedExtension ℓ).IsNashEquilibrium p := by
    intro p hp
    obtain ⟨φ, hφ, hmp⟩ := hp.tendsto_subseq
    rw [isNashEquilibrium_mixedExtension_iff]
    refine ⟨(mem_profiles_mixedExtension ℓ).mp
      (hSclosed.mem_of_tendsto hmp (Eventually.of_forall fun j ↦ hfp.x_mem (φ j) ω)), fun i b ↦ ?_⟩
    have hcont : Continuous fun z : E ↦ expectedLoss ℓ i z - lossVector ℓ i z b :=
      (by unfold expectedLoss; fun_prop : Continuous (expectedLoss ℓ i)).sub
        (continuous_lossVector ℓ i b)
    have hdev (n : ℕ) : expectedLoss ℓ i (x n ω) - lossVector ℓ i (x n ω) b ≤ e n ω :=
      (potentialBRGap_eq_sum_nonneg hP (hfp.x_mem n ω) (hfp.q_mem n ω) (hfp.q_best n ω)).2.1 i b
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto' (hcont.continuousAt.tendsto.comp hmp)
      (he_zero.comp hφ.tendsto_atTop) (fun j ↦ hdev (φ j)))
  refine ⟨hΦ_lim, hcsum, he_zero, hclust,
    hScomp.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall fun n ↦ hfp.x_mem n ω)
      (fun p _ hp ↦ hclust p hp)⟩

/-- **Finite-time expected weighted best-response / Nash-gap rate for multiplayer stochastic
fictitious play in finite exact-potential games (`11.03`, `[monderer1996a]`, `[benaim1999]`).**
Given an `L`-smooth expected potential `Φ` on the product simplex `S`, diameter bound `‖q - x‖ ≤ B`,
and variance bounds `E[‖ξ_k‖²] ≤ σ_k²`, proves the exact telescoping bound
`∑_{k < T} η_k E[e_k] ≤ (Φ(x₀) - Φ_min) + L ∑_{k < T} η_k² (B² + σ_k²)`
(where `e_k = potentialBRGap P (x_k) (q_k)` upper bounds every player's unilateral deviation gain),
yielding `O(1 / √T)` expected minimum Nash gap at `η_k = 1 / √T`.

This differs from `[monderer1996a]` by proving an explicit finite-time expected gap bound under
`L²` martingale-difference noise for non-zero-sum multiplayer potential stochastic fictitious
play. -/
@[main_result, cite monderer1996a "Finite-time expected potential fictitious play bound"
    (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := inExpectation)]
theorem stochasticPotentialFP_expected_best_gap_le [IsProbabilityMeasure μ]
    (hP : (normalForm ℓ).IsPotential P)
    {η σSq : ℕ → ℝ} {L : NNReal} {B ΦMin : ℝ}
    {x q ξ : ℕ → Ω → (∀ i, A i → ℝ)}
    (hfp : IsStochasticPotentialFP ℱ μ ℓ η x q ξ)
    (hL : LipschitzOnWith L (fderiv ℝ (expectedPotential (A := A) P)) (mixedExtension ℓ).profiles)
    (hB : ∀ n ω, ‖q n ω - x n ω‖ ≤ B)
    (hLow : ∀ z ∈ (mixedExtension ℓ).profiles, ΦMin ≤ expectedPotential P z)
    (hσ : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σSq k) (T : ℕ) :
    ∑ k ∈ range T, η k * ∫ ω, potentialBRGap P (x k ω) (q k ω) ∂μ ≤
      (∫ ω, (expectedPotential P (x 0 ω) - ΦMin) ∂μ) +
        (L : ℝ) * ∑ k ∈ range T, η k ^ 2 * (B ^ 2 + σSq k) := by
  let E := ∀ i, A i → ℝ
  let S : Set E := (mixedExtension ℓ).profiles
  let Φ : E → ℝ := expectedPotential P
  let F := fderiv ℝ Φ
  have hSconv : Convex ℝ S := convex_pi fun _ _ ↦ convex_simplex
  have hScomp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_simplex
  have hΦ : ContDiff ℝ 2 Φ := expectedPotential_contDiff
  have hF : ContDiff ℝ 1 F := hΦ.fderiv_right (by norm_num)
  have hSne : S.Nonempty := by
    have : Nonempty Ω := by
      by_contra h; rw [not_nonempty_iff] at h
      have hu := measure_univ (μ := μ)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu
      exact zero_ne_one hu
    exact ⟨x 0 (Classical.arbitrary _), hfp.x_mem 0 _⟩
  obtain ⟨zMax, _, hzMax⟩ := hScomp.exists_isMaxOn hSne hΦ.continuous.continuousOn
  obtain ⟨MF, hMF_nn, hMF⟩ : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ z ∈ S, ‖F z‖ ≤ MF := by
    obtain ⟨M₀, hM₀⟩ := (hScomp.image hF.continuous.norm).isBounded.exists_norm_le
    exact ⟨max M₀ 0, le_max_right _ _, fun z hz ↦ by
      have := hM₀ ‖F z‖ (mem_image_of_mem _ hz)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)⟩
  let V : ℕ → Ω → ℝ := fun n ω ↦ Φ (x n ω) - ΦMin
  let e : ℕ → Ω → ℝ := fun n ω ↦ potentialBRGap P (x n ω) (q n ω)
  have hV_int (n : ℕ) : Integrable (V n) μ :=
    Integrable.of_bound
      ((hΦ.continuous.comp_stronglyMeasurable ((hfp.x_adapted n).mono (ℱ.le n))).sub
        stronglyMeasurable_const).aestronglyMeasurable (Φ zMax - ΦMin)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hLow _ (hfp.x_mem n ω)))]
        exact sub_le_sub_right (hzMax (hfp.x_mem n ω)) _)
  have he_int (n : ℕ) : Integrable (e n) μ := by
    have hg : ContDiff ℝ 1 (fun z : E × E ↦ -(F z.1 (z.2 - z.1))) :=
      (hF.comp contDiff_fst |>.clm_apply (contDiff_snd.sub contDiff_fst)).neg
    have he_nn (ω : Ω) : 0 ≤ e n ω :=
      (potentialBRGap_eq_sum_nonneg hP (hfp.x_mem n ω) (hfp.q_mem n ω) (hfp.q_best n ω)).1
    have hsm := hg.continuous.comp_stronglyMeasurable
      (((hfp.x_adapted n).mono (ℱ.le n)).prodMk ((hfp.q_adapted n).mono (ℱ.le n)))
    refine Integrable.of_bound hsm.aestronglyMeasurable (MF * max B 0) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (he_nn ω)]
    exact (le_abs_self _).trans (by
      dsimp [e, potentialBRGap]; rw [abs_neg]
      exact ((F (x n ω)).le_opNorm _).trans
        (mul_le_mul (hMF _ (hfp.x_mem n ω)) ((hB n ω).trans (le_max_left _ _))
          (norm_nonneg _) hMF_nn))
  have hEstep (k : ℕ) :
      η k * ∫ ω, e k ω ∂μ ≤
        ∫ ω, V k ω ∂μ - ∫ ω, V (k + 1) ω ∂μ + (L : ℝ) * η k ^ 2 * (B ^ 2 + σSq k) := by
    have hpt (ω : Ω) : V (k + 1) ω + η k * e k ω ≤
        V k ω + η k * F (x k ω) (ξ k ω) + (L : ℝ) * η k ^ 2 * (B ^ 2 + ‖ξ k ω‖ ^ 2) := by
      have hd := descentLemma_fderiv hSconv (hfp.x_mem k ω) (hfp.x_mem (k + 1) ω)
        (fun z _ ↦ (hΦ.differentiable (by decide) z).hasFDerivAt) hL
      have hdiff : x (k + 1) ω - x k ω = η k • (q k ω - x k ω + ξ k ω) := by
        rw [hfp.recursion k ω]; abel
      have hlin : F (x k ω) (x (k + 1) ω - x k ω) = -(η k * e k ω) + η k * F (x k ω) (ξ k ω) := by
        rw [hdiff, map_smul, map_add, smul_eq_mul]; dsimp [e, potentialBRGap]; ring
      have hsq : ‖x (k + 1) ω - x k ω‖ ^ 2 ≤ 2 * η k ^ 2 * (B ^ 2 + ‖ξ k ω‖ ^ 2) := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (hfp.step_pos k).le, mul_pow]
        have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (q k ω - x k ω) (ξ k ω)) 2
        have hq := pow_le_pow_left₀ (norm_nonneg _) (hB k ω) 2
        nlinarith [sq_nonneg (‖q k ω - x k ω‖ - ‖ξ k ω‖), sq_nonneg (η k)]
      have hLm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (L : ℝ) / 2 by positivity)
      dsimp [V]; linarith [hd, hlin, hLm]
    have hinner_int : Integrable (fun ω ↦ F (x k ω) (ξ k ω)) μ := by
      have hdecomp (ω : Ω) : F (x k ω) (ξ k ω) =
          ∑ i : ι, ∑ a : A i, F (x k ω) (Pi.single i (Pi.single a 1)) * ξ k ω i a := by
        have hvec : ξ k ω =
            ∑ i : ι, ∑ a : A i, ξ k ω i a • Pi.single i (Pi.single a (1 : ℝ)) := by
          ext j b
          rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
          · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
            rw [Finset.sum_eq_single b]
            · simp
            · intro a _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro i _ hne
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne),
              Pi.zero_apply, smul_zero, Finset.sum_const_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        conv_lhs => rw [hvec]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      have hsm : StronglyMeasurable (fun ω ↦ F (x k ω) (ξ k ω)) := by
        rw [show (fun ω ↦ F (x k ω) (ξ k ω)) =
            fun ω ↦ ∑ i : ι, ∑ a : A i, F (x k ω) (Pi.single i (Pi.single a 1)) * ξ k ω i a
          from funext hdecomp]
        refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.stronglyMeasurable_fun_sum _ fun a _ ↦ ?_
        let ev : E →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : ι ↦ A j → ℝ) i)
        let cf : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (Pi.single i (Pi.single a 1))
        exact ((cf.continuous.comp hF.continuous).comp_stronglyMeasurable
          ((hfp.x_adapted k).mono (ℱ.le k))).mul
          (ev.continuous.comp_stronglyMeasurable ((hfp.ξ_meas k).mono (ℱ.le (k + 1))))
      exact (((hfp.ξ_L2 k).norm.integrable one_le_two).const_mul MF).mono'
        hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ((F (x k ω)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hMF _ (hfp.x_mem k ω)) (norm_nonneg _)))
    have hinner_zero : ∫ ω, F (x k ω) (ξ k ω) ∂μ = 0 := by
      have hdecomp : (fun ω ↦ F (x k ω) (ξ k ω)) =
          fun ω ↦ ∑ i : ι, ∑ a : A i, F (x k ω) (Pi.single i (Pi.single a 1)) * ξ k ω i a := by
        ext ω
        have hvec : ξ k ω =
            ∑ i : ι, ∑ a : A i, ξ k ω i a • Pi.single i (Pi.single a (1 : ℝ)) := by
          ext j b
          rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
          · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
            rw [Finset.sum_eq_single b]
            · simp
            · intro a _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro i _ hne
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne),
              Pi.zero_apply, smul_zero, Finset.sum_const_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        conv_lhs => rw [hvec]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      have hterm_int (i : ι) (a : A i) :
          Integrable (fun ω ↦ F (x k ω) (Pi.single i (Pi.single a 1)) * ξ k ω i a) μ := by
        let ev : E →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : ι ↦ A j → ℝ) i)
        let cf : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (Pi.single i (Pi.single a 1))
        have hsm := ((cf.continuous.comp hF.continuous).comp_stronglyMeasurable
          ((hfp.x_adapted k).mono (ℱ.le k))).mul
          (ev.continuous.comp_stronglyMeasurable ((hfp.ξ_meas k).mono (ℱ.le (k + 1))))
        have hnb : ‖(Pi.single i (Pi.single a (1 : ℝ)) : E)‖ ≤ 1 := by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
          by_cases hj : j = i
          · subst hj; simp only [Pi.single_eq_same]
            refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_
            by_cases hb : b = a <;> simp [hb]
          · simp [Pi.single_eq_of_ne hj]
        refine (((hfp.ξ_L2 k).norm.integrable one_le_two).const_mul MF).mono'
          hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |F (x k ω) (Pi.single i (Pi.single a 1))| ≤ MF :=
          ((F (x k ω)).le_opNorm _).trans
            ((mul_le_mul (hMF _ (hfp.x_mem k ω)) hnb (norm_nonneg _) hMF_nn).trans_eq (mul_one _))
        have h2 : |ξ k ω i a| ≤ ‖ξ k ω‖ :=
          (norm_le_pi_norm (ξ k ω i) a).trans (norm_le_pi_norm (ξ k ω) i)
        exact mul_le_mul h1 h2 (abs_nonneg _) hMF_nn
      rw [hdecomp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hterm_int i a]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_finsetSum _ fun a _ ↦ hterm_int i a]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← integral_condExp (ℱ.le k)]
      let ev : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : ι ↦ A j → ℝ) i)
      let cf : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single i (Pi.single a 1))
      have hXm : StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω) (Pi.single i (Pi.single a 1))) :=
        (cf.continuous.comp hF.continuous).comp_stronglyMeasurable (hfp.x_adapted k)
      have hev_int : Integrable (fun ω ↦ ev (ξ k ω)) μ :=
        ev.integrable_comp ((hfp.ξ_L2 k).integrable one_le_two)
      have hpull := condExp_mul_of_stronglyMeasurable_left hXm (hterm_int i a) hev_int
      have hc := ev.comp_condExp_comm ((hfp.ξ_L2 k).integrable one_le_two) (m := ℱ k)
      have hz : μ[fun ω ↦ F (x k ω) (Pi.single i (Pi.single a 1)) * ξ k ω i a | ℱ k] =ᵐ[μ] 0 := by
        filter_upwards [hpull, hc, hfp.ξ_zero k] with ω h1 h2 h3
        have hpull' : μ[fun ω ↦ F (x k ω) (Pi.single i (Pi.single a 1)) * ξ k ω i a | ℱ k] ω =
            F (x k ω) (Pi.single i (Pi.single a 1)) * μ[fun ω ↦ ev (ξ k ω) | ℱ k] ω := h1
        have h2' : μ[fun ω ↦ ev (ξ k ω) | ℱ k] ω = ev (μ[ξ k | ℱ k] ω) := h2.symm
        change μ[ξ k | ℱ k] ω = 0 at h3
        change μ[fun ω ↦ F (x k ω) (Pi.single i (Pi.single a 1)) * ξ k ω i a | ℱ k] ω = 0
        rw [hpull', h2', h3, map_zero, mul_zero]
      rw [integral_congr_ae hz]; simp
    have hiL := (hV_int (k + 1)).add ((he_int k).const_mul (η k))
    have hiR := ((hV_int k).add (hinner_int.const_mul (η k))).add
      (((integrable_const (B ^ 2)).add (hfp.ξ_L2 k).norm.integrable_sq).const_mul
        ((L : ℝ) * η k ^ 2))
    have hi := integral_mono hiL hiR hpt
    have hL1 := integral_add (hV_int (k + 1)) ((he_int k).const_mul (η k))
    have hR1 := integral_add ((hV_int k).add (hinner_int.const_mul (η k)))
      (((integrable_const (B ^ 2)).add (hfp.ξ_L2 k).norm.integrable_sq).const_mul
        ((L : ℝ) * η k ^ 2))
    have hR2 := integral_add (hV_int k) (hinner_int.const_mul (η k))
    have hR3 := integral_add (integrable_const (B ^ 2)) (hfp.ξ_L2 k).norm.integrable_sq
    dsimp only [Pi.add_apply] at hL1 hR1 hR2 hR3 hi
    rw [hL1, hR1, hR2, integral_const_mul, integral_const_mul, integral_const_mul,
      hR3, integral_const, smul_eq_mul, probReal_univ, one_mul, hinner_zero, mul_zero,
      add_zero] at hi
    have hmul_σ := mul_le_mul_of_nonneg_left (hσ k) (by positivity : 0 ≤ (L : ℝ) * η k ^ 2)
    linarith
  have htel : ∑ k ∈ range T, η k * ∫ ω, e k ω ∂μ + ∫ ω, V T ω ∂μ ≤
      ∫ ω, V 0 ω ∂μ + (L : ℝ) * ∑ k ∈ range T, η k ^ 2 * (B ^ 2 + σSq k) := by
    induction T with
    | zero => simp
    | succ T ih => rw [sum_range_succ, sum_range_succ]; linarith [hEstep T]
  have hVT_nn : 0 ≤ ∫ ω, V T ω ∂μ := integral_nonneg fun ω ↦ sub_nonneg.mpr (hLow _ (hfp.x_mem T ω))
  linarith

end PotentialStochasticFP

end OptimizationDynamics.Game
