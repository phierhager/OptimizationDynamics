/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.LowerBound.Nonconvex.ZeroChain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Randomized first-order oracle lower bounds and Yao's minimax principle (`9.14`)

Formalizes randomized first-order oracle complexity lower bounds:

1. `yao_minimax_principle`: general measure-theoretic Yao minimax principle over arbitrary
   probability spaces `(Ω, P)` (algorithm random seeds) and `(ℐ, ν)` (hard-instance prior):
   `⨅ a, ∫⁻ i, loss a i ∂ν ≤ ⨆ i, ∫⁻ ω, loss ω i ∂P`, plus `yao_minimax_exists_hard_instance`
   attaining a single hard instance on any finite family `ℐ`.
2. `randomized_nonconvex_zero_chain_lower_bound`: for any `Δ, L, ε > 0` with
   `T = ⌊Δ * L / (46400 * ε ^ 2)⌋ ≥ 1`, any query norm bound `B > 0`, any failure probability
   `δ ∈ (0, 1)`, and any dimension `d` with `d ≥ T + 4 * T ^ 2 * (B / b) ^ 2 / δ`
   (`b = 20 * ε * 58 / L`), against **ANY** randomized `T`-query algorithm (arbitrary probability
   space `(Ω, P)` with measurable queries of norm `≤ B` and **NO** linear-span restriction), there
   exists a single `L`-smooth objective `f : EuclideanSpace ℝ (Fin d) → ℝ` with `∀ z, f 0 - f z ≤ Δ`
   such that `P({ω | ∀ k < T, ε ≤ ‖g (x k ω)‖}) ≥ 1 - δ` (`[carmon2020]`).
-/

@[expose] public section

open Finset MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace OptimizationDynamics

section YaoMinimax

/-- **General measure-theoretic Yao minimax principle.** For any probability space `(Ω, P)` of
algorithm random seeds, any probability space `(ℐ, ν)` of problem instances, and any jointly
measurable nonnegative loss `loss : Ω → ℐ → ℝ≥0∞`, the minimax randomized expected loss is at least
the best deterministic expected loss against the prior `ν`:
`⨅ ω, ∫⁻ i, loss ω i ∂ν ≤ ⨆ i, ∫⁻ ω, loss ω i ∂P`.
This differs from `[carmon2020]` by holding for arbitrary measurable spaces and arbitrary
probability measures via Tonelli's theorem. -/
@[main_result, cite carmon2020 "Yao minimax principle for randomized oracle lower bounds"
  (relation := adapted)]
theorem yao_minimax_principle {Ω ℐ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℐ]
    (P : Measure Ω) (ν : Measure ℐ) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {loss : Ω → ℐ → ℝ≥0∞} (hmeas : Measurable (Function.uncurry loss)) :
    (⨅ a : Ω, ∫⁻ i, loss a i ∂ν) ≤ ⨆ i : ℐ, ∫⁻ ω, loss ω i ∂P := by
  let c : ℝ≥0∞ := ⨅ a : Ω, ∫⁻ i, loss a i ∂ν
  calc c = ∫⁻ _ : Ω, c ∂P := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω : Ω, (∫⁻ i : ℐ, loss ω i ∂ν) ∂P :=
        lintegral_mono fun ω ↦ iInf_le (fun a : Ω ↦ ∫⁻ i : ℐ, loss a i ∂ν) ω
    _ = ∫⁻ i : ℐ, (∫⁻ ω : Ω, loss ω i ∂P) ∂ν :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ _ : ℐ, (⨆ j : ℐ, ∫⁻ ω : Ω, loss ω j ∂P) ∂ν :=
        lintegral_mono fun i ↦ le_iSup (fun j : ℐ ↦ ∫⁻ ω : Ω, loss ω j ∂P) i
    _ = ⨆ j : ℐ, ∫⁻ ω : Ω, loss ω j ∂P := by rw [lintegral_const, measure_univ, mul_one]

/-- Finite-prior corollary of `yao_minimax_principle`: on any nonempty finite family `ℐ` with
uniform counting prior, there exists a **single** hard instance `i* ∈ ℐ` whose expected loss under
the randomized algorithm is at least the average loss of the best deterministic algorithm. -/
lemma yao_minimax_exists_hard_instance {Ω ℐ : Type*} [MeasurableSpace Ω] [Fintype ℐ]
    [Nonempty ℐ] (P : Measure Ω) [IsProbabilityMeasure P]
    {loss : Ω → ℐ → ℝ} (hmeas : ∀ i : ℐ, Integrable (fun ω ↦ loss ω i) P)
    {B : ℝ} (hdet : ∀ a : Ω, B ≤ (∑ i : ℐ, loss a i) / (Fintype.card ℐ : ℝ)) :
    ∃ i : ℐ, B ≤ ∫ ω, loss ω i ∂P := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ℐ : ℝ) := by positivity
  have hsum : B * (Fintype.card ℐ : ℝ) ≤ ∑ i : ℐ, ∫ ω, loss ω i ∂P := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hmeas i]
    calc B * (Fintype.card ℐ : ℝ)
        = ∫ _ : Ω, (B * (Fintype.card ℐ : ℝ)) ∂P := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω : Ω, (∑ i : ℐ, loss ω i) ∂P := by
          refine integral_mono (integrable_const _) (integrable_finsetSum _ fun i _ ↦ hmeas i)
            fun ω ↦ ?_
          exact (le_div_iff₀ hcard_pos).mp (hdet ω)
  by_contra h
  push Not at h
  have hlt : ∑ i : ℐ, ∫ ω, loss ω i ∂P < ∑ _ : ℐ, B :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hlt
  linarith

end YaoMinimax

section RandomizedZeroChain

/-- Arbitrary deterministic `T`-query algorithm on `EuclideanSpace ℝ (Fin d)` producing queries
`x_0, …, x_{T-1}` from past observations `(x_j, f(x_j), ∇f(x_j))`. -/
structure BoundedFirstOrderAlg (d T : ℕ) (B : ℝ) where
  /-- Next query rule given the transcript of the first `k < T` observations. -/
  query : ∀ k : ℕ, k < T →
    (Fin k → EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d)
  /-- Uniform query norm bound `‖query k hk hist‖ ≤ B`. -/
  norm_le : ∀ k hk hist, ‖query k hk hist‖ ≤ B

/-- Embed a `T`-coordinate zero-chain vector into `EuclideanSpace ℝ (Fin d)` along an injection
`π : Fin T ↪ Fin d`. -/
noncomputable def coordPullback {d T : ℕ} (π : Fin T ↪ Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun j : Fin T ↦ z (π j)

/-- Linear map form of `coordPullback`. -/
noncomputable def coordPullbackCLM {d T : ℕ} (π : Fin T ↪ Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin T ↦
      (ContinuousLinearMap.proj (R := ℝ) (π j)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap)

/-- Push a `T`-coordinate gradient back into `EuclideanSpace ℝ (Fin d)` along `π : Fin T ↪ Fin d`.
-/
noncomputable def coordPush {d T : ℕ} (π : Fin T ↪ Fin d)
    (u : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin T, u j • EuclideanSpace.single (π j) (1 : ℝ)

lemma coordPullback_norm_le {d T : ℕ} (π : Fin T ↪ Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ‖coordPullbackCLM π z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc ∑ j : Fin T, (z (π j)) ^ 2
      = ∑ i ∈ Finset.univ.image π, (z i) ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
    _ ≤ ∑ i : Fin d, (z i) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (z i)

lemma coordPush_norm_eq {d T : ℕ} (π : Fin T ↪ Fin d)
    (u : EuclideanSpace ℝ (Fin T)) : ‖coordPush π u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  dsimp only [coordPush]
  rw [sum_inner]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  have heq : ∑ j : Fin T, ⟪EuclideanSpace.single (π i) (1 : ℝ),
      u j • EuclideanSpace.single (π j) (1 : ℝ)⟫_ℝ =
      ∑ j : Fin T, if i = j then u i else 0 := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : π j ≠ π i := fun he ↦ h (π.injective he).symm
      rw [ite_eq_right hne.symm]; simp [h]
  rw [heq, Finset.sum_ite_eq Finset.univ i]; simp [sq]

lemma coordPush_inner {d T : ℕ} (π : Fin T ↪ Fin d)
    (u : EuclideanSpace ℝ (Fin T)) (w : EuclideanSpace ℝ (Fin d)) :
    ⟪coordPush π u, w⟫_ℝ = ⟪u, coordPullbackCLM π w⟫_ℝ := by
  rw [coordPush, sum_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
  change u j * (1 * w (π j)) = w (π j) * u j; ring

/-- Embedded nonconvex zero-chain objective on `EuclideanSpace ℝ (Fin d)` along `π`. -/
noncomputable def randZeroChain {d T : ℕ} (hT : 1 ≤ T) (b s : ℝ)
    (π : Fin T ↪ Fin d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  s * nonconvexZeroChain T hT (b⁻¹ • coordPullbackCLM π z)

/-- Embedded nonconvex zero-chain gradient on `EuclideanSpace ℝ (Fin d)` along `π`. -/
noncomputable def randZeroChainGrad {d T : ℕ} (hT : 1 ≤ T) (b s : ℝ)
    (π : Fin T ↪ Fin d) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (s * b⁻¹) • coordPush π (nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π z))

/-- Scalar block properties needed for the causality/coupling lemma. -/
private lemma zeroChainPsi_eq_zero_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    zeroChainPsi t = 0 ∧ zeroChainPsi (-t) = 0 ∧
    zeroChainPsiDeriv t = 0 ∧ zeroChainPsiDeriv (-t) = 0 := by
  have h1 : t - 1 / 2 ≤ 0 := by linarith [(abs_le.mp ht).2]
  have h2 : -t - 1 / 2 ≤ 0 := by linarith [(abs_le.mp ht).1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [zeroChainPsi, zeroChainPsiDeriv]; rw [max_eq_left (by linarith)]; norm_num)

private lemma zeroChainPsi_bounds (t : ℝ) :
    0 ≤ zeroChainPsi t ∧ zeroChainPsi t < 1 ∧
    0 ≤ zeroChainPsiDeriv t ∧ zeroChainPsiDeriv t ≤ 2 := by
  refine ⟨by dsimp [zeroChainPsi]; positivity, ?_, by dsimp [zeroChainPsiDeriv]; positivity, ?_⟩
  · dsimp [zeroChainPsi]; rw [div_lt_one (by positivity)]; linarith
  · dsimp [zeroChainPsiDeriv]
    let u := max 0 (t - 1 / 2)
    have hu : 0 ≤ u := le_max_left _ _
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (u - 1 / 2)])

private lemma zeroChainPhi_bounds (t : ℝ) :
    0 < zeroChainPhi t ∧ zeroChainPhi t < 2 ∧
    0 < zeroChainPhiDeriv t ∧ zeroChainPhiDeriv t ≤ 1 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hp
  have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨?_, ?_, by dsimp [zeroChainPhiDeriv]; positivity, ?_⟩
  · dsimp [zeroChainPhi]
    have : -1 < t / Real.sqrt (1 + t ^ 2) := (lt_div_iff₀ hs).mpr (by linarith [neg_abs_le t])
    linarith
  · dsimp [zeroChainPhi]
    have : t / Real.sqrt (1 + t ^ 2) < 1 := (div_lt_one hs).mpr ((le_abs_self t).trans_lt hlt)
    linarith
  · dsimp [zeroChainPhiDeriv]
    have h1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    have h2 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt h1
    exact inv_le_one_of_one_le₀ (by nlinarith)

private lemma hasDerivAt_zeroChainPsi' (t : ℝ) :
    HasDerivAt zeroChainPsi (zeroChainPsiDeriv t) t := by
  have hposSq : HasDerivAt (fun r : ℝ ↦ (max 0 (r - 1 / 2)) ^ 2) (2 * max 0 (t - 1 / 2)) t := by
    by_cases hgt : 1 / 2 < t
    · have hev : (fun r : ℝ ↦ (max 0 (r - 1 / 2)) ^ 2) =ᶠ[𝓝 t] fun r ↦ (r - 1 / 2) ^ 2 := by
        filter_upwards [eventually_gt_nhds hgt] with r hr
        rw [max_eq_right (sub_nonneg.mpr hr.le)]
      rw [max_eq_right (sub_nonneg.mpr hgt.le)]
      exact (((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 2 |>.congr_deriv (by ring))
        |>.congr_of_eventuallyEq hev
    · by_cases hlt : t < 1 / 2
      · have hev : (fun r : ℝ ↦ (max 0 (r - 1 / 2)) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_lt_nhds hlt] with r hr
          rw [max_eq_left (sub_nonpos.mpr hr.le)]; norm_num
        rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have heq : t = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq
        rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto]
        have hle : ∀ r : ℝ,
            ‖r - 1 / 2‖⁻¹ * ‖(max 0 (r - 1 / 2)) ^ 2 - (max 0 (1 / 2 - 1 / 2)) ^ 2 -
              (r - 1 / 2) • (0 : ℝ)‖ ≤ ‖r - 1 / 2‖ := fun r ↦ by
          simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            sub_zero, smul_zero, Real.norm_eq_abs]
          have hsq : |(max 0 (r - 1 / 2)) ^ 2| ≤ |r - 1 / 2| ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _)]
            have hm : max 0 (r - 1 / 2) ≤ |r - 1 / 2| := max_le (abs_nonneg _) (le_abs_self _)
            exact pow_le_pow_left₀ (le_max_left _ _) hm 2
          by_cases hr0 : |r - 1 / 2| = 0
          · rw [hr0, inv_zero, zero_mul]
          · calc |r - 1 / 2|⁻¹ * |(max 0 (r - 1 / 2)) ^ 2|
                ≤ |r - 1 / 2|⁻¹ * |r - 1 / 2| ^ 2 := by gcongr
              _ = |r - 1 / 2| := by field_simp [hr0]
        have hcomp : Tendsto (fun r : ℝ ↦ ‖r - 1 / 2‖) (𝓝 (1 / 2 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun r : ℝ ↦ ‖r - 1 / 2‖) :=
            (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ))).norm
          simpa using hc.tendsto (1 / 2 : ℝ)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          hcomp (fun _ ↦ by positivity) hle
  have hdiv := hposSq.div (hposSq.const_add (1 : ℝ)) (by positivity)
  exact hdiv.congr_deriv (by dsimp only [zeroChainPsiDeriv]; ring)

private lemma hasDerivAt_zeroChainPhi' (t : ℝ) :
    HasDerivAt zeroChainPhi (zeroChainPhiDeriv t) t := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hin : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
    ((hasDerivAt_pow 2 t).const_add (1 : ℝ)).congr_deriv (by simp)
  have hsqrt := hin.sqrt hp.ne'
  have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hadd := ((hasDerivAt_id' t).div hsqrt hs_ne).const_add (1 : ℝ)
  exact hadd.congr_deriv (by
    dsimp only [zeroChainPhiDeriv]
    have hsq := Real.mul_self_sqrt hp.le
    field_simp [hs_ne, hp.ne']; nlinarith [hsq])

private lemma lipschitz_zeroChainPsiDeriv' : LipschitzWith 6 zeroChainPsiDeriv := by
  let g : ℝ → ℝ := fun u ↦ (2 * u) / (1 + u ^ 2) ^ 2
  have hg_d : ∀ u : ℝ, HasDerivAt g ((2 * (1 - 3 * u ^ 2)) / (1 + u ^ 2) ^ 3) u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by simpa using (hasDerivAt_id' u).const_mul 2
    have hin : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * u) u :=
      ((hasDerivAt_pow 2 u).const_add (1 : ℝ)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (2 * (1 + u ^ 2) * (2 * u)) u :=
      (hin.pow 2).congr_deriv (by ring)
    exact (h1.div h2 (by positivity)).congr_deriv (by field_simp; ring)
  have hg_lip : LipschitzWith 6 g :=
    lipschitzWith_of_nnnorm_deriv_le (fun u ↦ (hg_d u).differentiableAt) fun u ↦ by
      rw [(hg_d u).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      have hge : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
      have h3 : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 3 := by
        simpa using pow_le_pow_right₀ hge (by norm_num : 1 ≤ 3)
      have hnum : |2 * (1 - 3 * u ^ 2)| ≤ 6 * (1 + u ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |1 - 3 * u ^ 2| ≤ 3 * (1 + u ^ 2) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        linarith
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 3), div_le_iff₀ (by positivity)]
      have h6 : 6 * (1 + u ^ 2) ≤ (6 : ℝ) * (1 + u ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      exact hnum.trans (by simpa using h6)
  have hu_lip : LipschitzWith 1 (fun t : ℝ ↦ max 0 (t - 1 / 2)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [abs_le]
      constructor <;> cases max_cases (0 : ℝ) (x - 1 / 2) <;>
        cases max_cases (0 : ℝ) (y - 1 / 2) <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hcomp := hg_lip.comp hu_lip
  have heq : zeroChainPsiDeriv = g ∘ (fun t : ℝ ↦ max 0 (t - 1 / 2)) := rfl
  rw [heq]; simpa only [mul_one] using hcomp

private lemma lipschitz_zeroChainPhiDeriv' : LipschitzWith 3 zeroChainPhiDeriv := by
  have hd : ∀ t : ℝ,
      HasDerivAt zeroChainPhiDeriv (-3 * t / ((1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2))) t := by
    intro t
    have hp : 0 < 1 + t ^ 2 := by positivity
    have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hin : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add (1 : ℝ)).congr_deriv (by simp)
    have hprod := hin.mul (hin.sqrt hp.ne')
    exact (hprod.inv (mul_ne_zero hp.ne' hs_ne)).congr_deriv (by
      have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
      change -(2 * t * Real.sqrt (1 + t ^ 2) +
          (1 + t ^ 2) * (2 * t / (2 * Real.sqrt (1 + t ^ 2)))) /
          ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) ^ 2 = _
      field_simp [hs_ne, hp.ne']
      rw [hsq]; ring)
  exact lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hd t).differentiableAt) fun t ↦ by
    rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    have hp : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    have hs : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt hp
    have ht_le : |t| ≤ (1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2) := by
      have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1 / 2), sq_abs t]
      nlinarith [sq_nonneg (1 + t ^ 2)]
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2)),
      div_le_iff₀ (by positivity)]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left ht_le (by norm_num)

private lemma nonconvexZeroChain_eq_sum_fin {T : ℕ} (hT : 1 ≤ T)
    (u : EuclideanSpace ℝ (Fin T)) :
    nonconvexZeroChain T hT u = -zeroChainPsi 1 * zeroChainPhi (u ⟨0, hT⟩) +
      ∑ i : Fin T, (if hi : 1 ≤ i.1 then
        zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
          zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i) else 0) := by
  dsimp only [nonconvexZeroChain]
  congr 1
  calc ∑ i : Fin (T - 1),
        (zeroChainPsi (-u ⟨i.1, by omega⟩) * zeroChainPhi (-u ⟨i.1 + 1, by omega⟩) -
         zeroChainPsi (u ⟨i.1, by omega⟩) * zeroChainPhi (u ⟨i.1 + 1, by omega⟩))
      = ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ 1 ≤ j.1),
          (zeroChainPsi (-u ⟨j.1 - 1, by omega⟩) * zeroChainPhi (-u j) -
           zeroChainPsi (u ⟨j.1 - 1, by omega⟩) * zeroChainPhi (u j)) := by
        refine Finset.sum_bij (fun i _ ↦ (⟨i.1 + 1, by omega⟩ : Fin T)) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro a _ b _ h
          have hv : a.1 + 1 = b.1 + 1 := congrArg Fin.val h; exact Fin.ext (by omega)
        · intro j hj; have hj' : 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro i _; rfl
    _ = _ := by
        rw [Finset.sum_filter]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma nonconvexZeroChain_hasFDerivAt {T : ℕ} (hT : 1 ≤ T)
    (u : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (nonconvexZeroChain T hT) (innerSL ℝ (nonconvexZeroChainGrad T hT u)) u := by
  have hcoord : ∀ j : Fin T,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) ↦ w j)
        ((ContinuousLinearMap.proj (R := ℝ) j).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)).toContinuousLinearMap) u :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)).toContinuousLinearMap).hasFDerivAt
  have h0 := (((hasDerivAt_zeroChainPhi' (u ⟨0, hT⟩)).comp_hasFDerivAt u (hcoord ⟨0, hT⟩)).const_mul
    (-zeroChainPsi 1))
  have hterms : ∀ i : Fin T, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) ↦
      if hi : 1 ≤ i.1 then
        zeroChainPsi (-w ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-w i) -
         zeroChainPsi (w ⟨i.1 - 1, by omega⟩) * zeroChainPhi (w i)
      else 0)
      (if hi : 1 ≤ i.1 then
        ((-zeroChainPsiDeriv (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
          zeroChainPsiDeriv (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i)) •
          ((ContinuousLinearMap.proj (R := ℝ) ⟨i.1 - 1, by omega⟩).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)).toContinuousLinearMap)) +
        ((-zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u i) -
          zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (u i)) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ ℝ)).toContinuousLinearMap))
      else 0) u := fun i ↦ by
    by_cases hi : 1 ≤ i.1
    · simp only [dite_eq_left hi]
      have hpm := (hasDerivAt_zeroChainPsi' (-u ⟨i.1 - 1, by omega⟩)).comp_hasFDerivAt u
        (hcoord ⟨i.1 - 1, by omega⟩).neg
      have hfm := (hasDerivAt_zeroChainPhi' (-u i)).comp_hasFDerivAt u (hcoord i).neg
      have hpp := (hasDerivAt_zeroChainPsi' (u ⟨i.1 - 1, by omega⟩)).comp_hasFDerivAt u
        (hcoord ⟨i.1 - 1, by omega⟩)
      have hfp := (hasDerivAt_zeroChainPhi' (u i)).comp_hasFDerivAt u (hcoord i)
      have hd := (hpm.mul hfm).sub (hpp.mul hfp)
      refine hd.congr_fderiv ?_
      ext v
      simp only [sub_apply, add_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, Function.comp_apply, Pi.neg_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_apply]
      ring
    · simp only [dite_eq_right hi]
      exact hasFDerivAt_const (0 : ℝ) u
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterms i
  have htot := h0.add hsum
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv ?_
  · exact nonconvexZeroChain_eq_sum_fin hT w
  · ext v
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, add_apply, smul_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hsplit : ∑ i : Fin T, (if hi : 1 ≤ i.1 then
        ((-zeroChainPsiDeriv (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
          zeroChainPsiDeriv (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i)) *
          v ⟨i.1 - 1, by omega⟩) +
        ((-zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u i) -
          zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (u i)) * v i)
        else 0) =
      (∑ j : Fin T, (if hjin : 1 ≤ j.1 then
        -zeroChainPsi (-u ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u j) -
         zeroChainPsi (u ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (u j) else 0) * v j) +
      (∑ j : Fin T, (if hjout : j.1 + 1 < T then
        -zeroChainPsiDeriv (-u j) * zeroChainPhi (-u ⟨j.1 + 1, hjout⟩) -
         zeroChainPsiDeriv (u j) * zeroChainPhi (u ⟨j.1 + 1, hjout⟩) else 0) * v j) := by
      have hA : ∑ i : Fin T, (if hi : 1 ≤ i.1 then
          (-zeroChainPsiDeriv (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
           zeroChainPsiDeriv (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i)) *
            v ⟨i.1 - 1, by omega⟩ else 0) =
          ∑ j : Fin T, (if hjout : j.1 + 1 < T then
            -zeroChainPsiDeriv (-u j) * zeroChainPhi (-u ⟨j.1 + 1, hjout⟩) -
             zeroChainPsiDeriv (u j) * zeroChainPhi (u ⟨j.1 + 1, hjout⟩) else 0) * v j := by
        have hl : ∑ i : Fin T, (if hi : 1 ≤ i.1 then
            (-zeroChainPsiDeriv (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
             zeroChainPsiDeriv (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i)) *
              v ⟨i.1 - 1, by omega⟩ else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ 1 ≤ i.1),
            (-zeroChainPsiDeriv (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
             zeroChainPsiDeriv (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i)) *
              v ⟨i.1 - 1, by omega⟩ := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases h : 1 ≤ j.1
          · rw [ite_eq_left h, dite_eq_left h]
          · rw [ite_eq_right h, dite_eq_right h]
        have hr : ∑ j : Fin T, (if hjout : j.1 + 1 < T then
            -zeroChainPsiDeriv (-u j) * zeroChainPhi (-u ⟨j.1 + 1, hjout⟩) -
             zeroChainPsiDeriv (u j) * zeroChainPhi (u ⟨j.1 + 1, hjout⟩) else 0) * v j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j.1 + 1 < T),
            (if hjout : j.1 + 1 < T then
              -zeroChainPsiDeriv (-u j) * zeroChainPhi (-u ⟨j.1 + 1, hjout⟩) -
               zeroChainPsiDeriv (u j) * zeroChainPhi (u ⟨j.1 + 1, hjout⟩) else 0) * v j := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases h : j.1 + 1 < T
          · rw [ite_eq_left h]
          · rw [ite_eq_right h, dite_eq_right h, zero_mul]
        rw [hl, hr]
        refine Finset.sum_bij (fun i hi ↦ (⟨i.1 - 1, by
            have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin T)) ?_ ?_ ?_ ?_
        · intro i hi; simp; have := (Finset.mem_filter.mp hi).2; omega
        · intro a ha b hb h
          have ha' : 1 ≤ a.1 := (Finset.mem_filter.mp ha).2
          have hb' : 1 ≤ b.1 := (Finset.mem_filter.mp hb).2
          have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j hj; have hj' := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 + 1, hj'⟩, by simp, Fin.ext (by simp)⟩
        · intro i hi
          have hi' : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
          have h1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin T) = i := Fin.ext (by dsimp; omega)
          have hlt : i.1 - 1 + 1 < T := by omega
          rw [dite_eq_left hlt]
          simp only [h1]
      have hB : ∑ i : Fin T, (if hi : 1 ≤ i.1 then
          (-zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u i) -
           zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (u i)) * v i else 0) =
          ∑ j : Fin T, (if hjin : 1 ≤ j.1 then
            -zeroChainPsi (-u ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u j) -
             zeroChainPsi (u ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (u j) else 0) * v j :=
        sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      have hC : ∑ i : Fin T, (if hi : 1 ≤ i.1 then
          ((-zeroChainPsiDeriv (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
            zeroChainPsiDeriv (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i)) *
            v ⟨i.1 - 1, by omega⟩) +
          ((-zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u i) -
            zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (u i)) * v i)
          else 0) =
          (∑ i : Fin T, if hi : 1 ≤ i.1 then
            (-zeroChainPsiDeriv (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
             zeroChainPsiDeriv (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i)) *
              v ⟨i.1 - 1, by omega⟩ else 0) +
          (∑ i : Fin T, if hi : 1 ≤ i.1 then
            (-zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u i) -
             zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhiDeriv (u i)) * v i else 0) := by
        rw [← Finset.sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hC, hA, hB, add_comm]
    have h0_eq : -zeroChainPsi 1 * (zeroChainPhiDeriv (u ⟨0, hT⟩) * v ⟨0, hT⟩) =
        ∑ j : Fin T, (if hj0 : j.1 = 0 then
          -zeroChainPsi 1 * zeroChainPhiDeriv (u ⟨0, hT⟩) else 0) * v j := by
      have : ∀ j : Fin T, (if hj0 : j.1 = 0 then
          -zeroChainPsi 1 * zeroChainPhiDeriv (u ⟨0, hT⟩) else 0) * v j =
          if j = ⟨0, hT⟩ then -zeroChainPsi 1 * (zeroChainPhiDeriv (u ⟨0, hT⟩) * v ⟨0, hT⟩)
          else 0 := fun j ↦ by
        by_cases h : j = ⟨0, hT⟩
        · subst h; simp [mul_assoc]
        · rw [ite_eq_right h, dite_eq_right (fun hj0 ↦ h (Fin.ext hj0)), zero_mul]
      simp_rw [this]; simp
    have hsum_eq : ∑ j : Fin T, v j * nonconvexZeroChainGrad T hT u j =
        (∑ j : Fin T, (if hj0 : j.1 = 0 then
          -zeroChainPsi 1 * zeroChainPhiDeriv (u ⟨0, hT⟩) else 0) * v j) +
        (∑ j : Fin T, (if hjin : 1 ≤ j.1 then
          -zeroChainPsi (-u ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u j) -
           zeroChainPsi (u ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (u j) else 0) * v j) +
        (∑ j : Fin T, (if hjout : j.1 + 1 < T then
          -zeroChainPsiDeriv (-u j) * zeroChainPhi (-u ⟨j.1 + 1, hjout⟩) -
           zeroChainPsiDeriv (u j) * zeroChainPhi (u ⟨j.1 + 1, hjout⟩) else 0) * v j) := by
      simp_rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      change v j * (_ + _ + _) = _; ring
    change _ = ∑ j : Fin T, v j * nonconvexZeroChainGrad T hT u j
    rw [hsum_eq, ← h0_eq, add_assoc]
    congr 1
    convert hsplit using 1
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 1 ≤ i.1
    · rw [dite_eq_left hi, dite_eq_left hi]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_apply, smul_eq_mul]
    · rw [dite_eq_right hi, dite_eq_right hi, zero_apply]

private lemma nonconvexZeroChain_zero_sub_le' {T : ℕ} (hT : 1 ≤ T)
    (u : EuclideanSpace ℝ (Fin T)) :
    nonconvexZeroChain T hT 0 - nonconvexZeroChain T hT u ≤ 2 * (T : ℝ) := by
  have h0_le : nonconvexZeroChain T hT 0 = -(1 / 5 : ℝ) := by
    simp only [nonconvexZeroChain, zeroChainPsi, zeroChainPhi, one_div, PiLp.zero_apply,
      neg_zero, sub_self, Finset.sum_const_zero, add_zero, zero_div]
    norm_num
  have hterm0 : -(2 / 5 : ℝ) ≤ -zeroChainPsi 1 * zeroChainPhi (u ⟨0, hT⟩) := by
    have hp1 : zeroChainPsi 1 = 1 / 5 := by dsimp [zeroChainPsi]; norm_num
    have hphi := (zeroChainPhi_bounds (u ⟨0, hT⟩)).2.1
    rw [hp1]; linarith
  have hterm_i : ∀ i : Fin T, -(2 : ℝ) ≤
      (if hi : 1 ≤ i.1 then
        zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
         zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i) else 0) := fun i ↦ by
    split_ifs with hi
    · have hp := zeroChainPsi_bounds
      have hf := zeroChainPhi_bounds
      by_cases hpos : 0 ≤ u ⟨i.1 - 1, by omega⟩
      · have hneg0 : zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) = 0 := by
          dsimp [zeroChainPsi]; rw [max_eq_left (by linarith)]; norm_num
        rw [hneg0]; nlinarith [(hp (u ⟨i.1 - 1, by omega⟩)).2.1, (hf (u i)).2.1,
          (hp (u ⟨i.1 - 1, by omega⟩)).1, (hf (u i)).1]
      · have hpos0 : zeroChainPsi (u ⟨i.1 - 1, by omega⟩) = 0 := by
          dsimp [zeroChainPsi]; rw [max_eq_left (by linarith)]; norm_num
        rw [hpos0]; nlinarith [(hp (-u ⟨i.1 - 1, by omega⟩)).2.1, (hf (-u i)).2.1,
          (hp (-u ⟨i.1 - 1, by omega⟩)).1, (hf (-u i)).1]
    · norm_num
  have hge : -(2 * (T : ℝ)) ≤ nonconvexZeroChain T hT u := by
    rw [nonconvexZeroChain_eq_sum_fin hT u]
    have hsum : -((T - 1 : ℕ) : ℝ) * 2 ≤
        ∑ i : Fin T, (if hi : 1 ≤ i.1 then
          zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
           zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i) else 0) := by
      have hcard : (Finset.univ.filter (fun i : Fin T ↦ 1 ≤ i.1)).card = T - 1 := by
        have hcomp : Finset.univ.filter (fun i : Fin T ↦ ¬(1 ≤ i.1)) = {⟨0, hT⟩} := by
          ext i; simp [Fin.ext_iff]
        have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin T ↦ 1 ≤ i.1)
        rw [hcomp, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hadd
        omega
      calc -((T - 1 : ℕ) : ℝ) * 2
          = ∑ _ ∈ Finset.univ.filter (fun i : Fin T ↦ 1 ≤ i.1), (-2 : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ 1 ≤ i.1),
              (if hi : 1 ≤ i.1 then
                zeroChainPsi (-u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (-u i) -
                 zeroChainPsi (u ⟨i.1 - 1, by omega⟩) * zeroChainPhi (u i) else 0) :=
            Finset.sum_le_sum fun i _ ↦ hterm_i i
        _ = _ := by rw [Finset.sum_filter]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub hT, Nat.cast_one]
    rw [hcast] at hsum
    linarith
  linarith

private lemma nonconvexZeroChainGrad_lipschitz' {T : ℕ} (hT : 1 ≤ T) :
    LipschitzWith 58 (nonconvexZeroChainGrad T hT) := by
  have hpsi_lip : LipschitzWith 2 zeroChainPsi :=
    lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_zeroChainPsi' t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_zeroChainPsi' t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
          abs_of_nonneg (zeroChainPsi_bounds t).2.2.1]
        exact (zeroChainPsi_bounds t).2.2.2
  have hphi_lip : LipschitzWith 1 zeroChainPhi :=
    lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_zeroChainPhi' t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_zeroChainPhi' t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
          abs_of_pos (zeroChainPhi_bounds t).2.2.1]
        exact (zeroChainPhi_bounds t).2.2.2
  have hpp (a₁ a₂ b₁ b₂ : ℝ) :
      |zeroChainPsiDeriv a₁ * zeroChainPhi b₁ - zeroChainPsiDeriv a₂ * zeroChainPhi b₂| ≤
        12 * |a₁ - a₂| + 2 * |b₁ - b₂| := by
    have hs : zeroChainPsiDeriv a₁ * zeroChainPhi b₁ - zeroChainPsiDeriv a₂ * zeroChainPhi b₂ =
        (zeroChainPsiDeriv a₁ - zeroChainPsiDeriv a₂) * zeroChainPhi b₁ +
          zeroChainPsiDeriv a₂ * (zeroChainPhi b₁ - zeroChainPhi b₂) := by ring
    have h1 : |zeroChainPsiDeriv a₁ - zeroChainPsiDeriv a₂| ≤ 6 * |a₁ - a₂| := by
      simpa [Real.dist_eq] using lipschitz_zeroChainPsiDeriv'.dist_le_mul a₁ a₂
    have h2 : |zeroChainPhi b₁ - zeroChainPhi b₂| ≤ 1 * |b₁ - b₂| := by
      simpa [Real.dist_eq] using hphi_lip.dist_le_mul b₁ b₂
    have hb1 : |zeroChainPhi b₁| ≤ 2 := by
      rw [abs_of_pos (zeroChainPhi_bounds b₁).1]; exact (zeroChainPhi_bounds b₁).2.1.le
    have hb2 : |zeroChainPsiDeriv a₂| ≤ 2 := by
      rw [abs_of_nonneg (zeroChainPsi_bounds a₂).2.2.1]; exact (zeroChainPsi_bounds a₂).2.2.2
    rw [hs]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have ha := mul_le_mul h1 hb1 (abs_nonneg _) (by positivity)
    have hb := mul_le_mul hb2 h2 (abs_nonneg _) (by positivity)
    linarith
  have hpf (a₁ a₂ b₁ b₂ : ℝ) :
      |zeroChainPsi a₁ * zeroChainPhiDeriv b₁ - zeroChainPsi a₂ * zeroChainPhiDeriv b₂| ≤
        2 * |a₁ - a₂| + 3 * |b₁ - b₂| := by
    have hs : zeroChainPsi a₁ * zeroChainPhiDeriv b₁ - zeroChainPsi a₂ * zeroChainPhiDeriv b₂ =
        (zeroChainPsi a₁ - zeroChainPsi a₂) * zeroChainPhiDeriv b₁ +
          zeroChainPsi a₂ * (zeroChainPhiDeriv b₁ - zeroChainPhiDeriv b₂) := by ring
    have h1 : |zeroChainPsi a₁ - zeroChainPsi a₂| ≤ 2 * |a₁ - a₂| := by
      simpa [Real.dist_eq] using hpsi_lip.dist_le_mul a₁ a₂
    have h2 : |zeroChainPhiDeriv b₁ - zeroChainPhiDeriv b₂| ≤ 3 * |b₁ - b₂| := by
      simpa [Real.dist_eq] using lipschitz_zeroChainPhiDeriv'.dist_le_mul b₁ b₂
    have hb1 : |zeroChainPhiDeriv b₁| ≤ 1 := by
      rw [abs_of_pos (zeroChainPhi_bounds b₁).2.2.1]; exact (zeroChainPhi_bounds b₁).2.2.2
    have hb2 : |zeroChainPsi a₂| ≤ 1 := by
      rw [abs_of_nonneg (zeroChainPsi_bounds a₂).1]; exact (zeroChainPsi_bounds a₂).2.1.le
    rw [hs]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have ha := mul_le_mul h1 hb1 (abs_nonneg _) (by positivity)
    have hb := mul_le_mul hb2 h2 (abs_nonneg _) (by positivity)
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ j : Fin T,
      (nonconvexZeroChainGrad T hT x j - nonconvexZeroChainGrad T hT y j) ^ 2 ≤
        3 * ((if h : 1 ≤ j.1 then 16 * (x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) ^ 2 else 0) +
          1089 * (x j - y j) ^ 2 +
          (if h : j.1 + 1 < T then 16 * (x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩) ^ 2 else 0)) := fun j ↦ by
    let p0 := |(if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hT⟩) else 0) -
               (if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (y ⟨0, hT⟩) else 0)|
    let p1 := |(if hjin : 1 ≤ j.1 then
                  -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
                   zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) else 0) -
               (if hjin : 1 ≤ j.1 then
                  -zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j) -
                   zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j) else 0)|
    let p2 := |(if hjout : j.1 + 1 < T then
                  -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
                   zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) else 0) -
               (if hjout : j.1 + 1 < T then
                  -zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩) -
                   zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩) else 0)|
    have hp0 : p0 ≤ 3 * |x j - y j| := by
      dsimp only [p0]; split_ifs with hj0
      · rw [show (⟨0, hT⟩ : Fin T) = j from Fin.ext hj0.symm,
          show -zeroChainPsi 1 * zeroChainPhiDeriv (x j) -
            (-zeroChainPsi 1 * zeroChainPhiDeriv (y j)) =
            -zeroChainPsi 1 * (zeroChainPhiDeriv (x j) - zeroChainPhiDeriv (y j)) by ring,
          abs_mul, abs_neg, abs_of_nonneg (zeroChainPsi_bounds 1).1]
        have hl : |zeroChainPhiDeriv (x j) - zeroChainPhiDeriv (y j)| ≤ 3 * |x j - y j| := by
          simpa [Real.dist_eq] using lipschitz_zeroChainPhiDeriv'.dist_le_mul (x j) (y j)
        exact (mul_le_mul (zeroChainPsi_bounds 1).2.1.le hl (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · rw [sub_self, abs_zero]; positivity
    have hp1 : p1 ≤ (if h : 1 ≤ j.1 then
          4 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| else 0) + 6 * |x j - y j| := by
      dsimp only [p1]; split_ifs with hjin
      · have h1 := hpf (-x ⟨j.1 - 1, by omega⟩) (-y ⟨j.1 - 1, by omega⟩) (-x j) (-y j)
        have h2 := hpf (x ⟨j.1 - 1, by omega⟩) (y ⟨j.1 - 1, by omega⟩) (x j) (y j)
        have he1 : |-x ⟨j.1 - 1, by omega⟩ - -y ⟨j.1 - 1, by omega⟩| =
            |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| := by
          rw [show -x ⟨j.1 - 1, by omega⟩ - -y ⟨j.1 - 1, by omega⟩ =
            -(x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) by ring, abs_neg]
        have he2 : |-x j - -y j| = |x j - y j| := by
          rw [show -x j - -y j = -(x j - y j) by ring, abs_neg]
        rw [he1, he2] at h1
        have htri : |(-zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
            zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j)) -
            (-zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j) -
            zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j))| ≤
            |zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
              zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j)| +
            |zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
              zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j)| := by
          rw [show _ - _ =
            -(zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
              zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j)) -
            (zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
              zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j)) by ring]
          exact (abs_sub _ _).trans_eq (by rw [abs_neg])
        linarith
      · rw [sub_self, abs_zero, zero_add]; positivity
    have hp2 : p2 ≤ 24 * |x j - y j| +
        (if h : j.1 + 1 < T then 4 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| else 0) := by
      dsimp only [p2]; split_ifs with hjout
      · have h1 := hpp (-x j) (-y j) (-x ⟨j.1 + 1, hjout⟩) (-y ⟨j.1 + 1, hjout⟩)
        have h2 := hpp (x j) (y j) (x ⟨j.1 + 1, hjout⟩) (y ⟨j.1 + 1, hjout⟩)
        have he1 : |-x j - -y j| = |x j - y j| := by
          rw [show -x j - -y j = -(x j - y j) by ring, abs_neg]
        have he2 : |-x ⟨j.1 + 1, hjout⟩ - -y ⟨j.1 + 1, hjout⟩| =
            |x ⟨j.1 + 1, hjout⟩ - y ⟨j.1 + 1, hjout⟩| := by
          rw [show -x ⟨j.1 + 1, hjout⟩ - -y ⟨j.1 + 1, hjout⟩ =
            -(x ⟨j.1 + 1, hjout⟩ - y ⟨j.1 + 1, hjout⟩) by ring, abs_neg]
        rw [he1, he2] at h1
        have htri : |(-zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
            zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩)) -
            (-zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩) -
            zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩))| ≤
            |zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩)| +
            |zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩)| := by
          rw [show _ - _ =
            -(zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩)) -
            (zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩)) by ring]
          exact (abs_sub _ _).trans_eq (by rw [abs_neg])
        linarith
      · rw [sub_self, abs_zero, add_zero]; positivity
    have hsum_le : |nonconvexZeroChainGrad T hT x j - nonconvexZeroChainGrad T hT y j| ≤
        (if h : 1 ≤ j.1 then 4 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| else 0) +
        33 * |x j - y j| +
        (if h : j.1 + 1 < T then 4 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| else 0) := by
      have htri : |nonconvexZeroChainGrad T hT x j - nonconvexZeroChainGrad T hT y j| ≤
          p0 + p1 + p2 := by
        change |(_ + _ + _) - (_ + _ + _)| ≤ _
        rw [show ∀ a b c a' b' c' : ℝ, (a + b + c) - (a' + b' + c') =
          (a - a') + (b - b') + (c - c') from fun _ _ _ _ _ _ ↦ by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc (nonconvexZeroChainGrad T hT x j - nonconvexZeroChainGrad T hT y j) ^ 2
        = |nonconvexZeroChainGrad T hT x j - nonconvexZeroChainGrad T hT y j| ^ 2 := (sq_abs _).symm
      _ ≤ ((if h : 1 ≤ j.1 then 4 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| else 0) +
            33 * |x j - y j| +
            (if h : j.1 + 1 < T then 4 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| else 0)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
      _ ≤ 3 * ((if h : 1 ≤ j.1 then
            4 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| else 0) ^ 2 +
            (33 * |x j - y j|) ^ 2 +
            (if h : j.1 + 1 < T then 4 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| else 0) ^ 2) :=
          hsq3 _ _ _
      _ = _ := by
          congr 1; congr 1
          · congr 1
            · by_cases h : 1 ≤ j.1
              · rw [dite_eq_left h, dite_eq_left h, mul_pow, sq_abs]; norm_num
              · rw [dite_eq_right h, dite_eq_right h]; norm_num
            · rw [mul_pow, sq_abs]; norm_num
          · by_cases h : j.1 + 1 < T
            · rw [dite_eq_left h, dite_eq_left h, mul_pow, sq_abs]; norm_num
            · rw [dite_eq_right h, dite_eq_right h]; norm_num
  have hprev : ∑ j : Fin T, (if h : 1 ≤ j.1 then (x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) ^ 2
      else 0) ≤ ∑ j : Fin T, (x j - y j) ^ 2 := by
    have heq : ∑ j : Fin T, (if h : 1 ≤ j.1 then (x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) ^ 2
        else 0) = ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ 1 ≤ j.1),
        (x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) ^ 2 := by
      rw [Finset.sum_filter]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [heq]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ 1 ≤ j.1),
            (x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) ^ 2
        = ∑ i ∈ (Finset.univ.filter (fun j : Fin T ↦ 1 ≤ j.1)).image
            (fun j : Fin T ↦ (⟨j.1 - 1, by omega⟩ : Fin T)), (x i - y i) ^ 2 := by
          rw [Finset.sum_image (fun a ha b hb h ↦ by
            have ha' : 1 ≤ a.1 := (Finset.mem_filter.mp ha).2
            have hb' : 1 ≤ b.1 := (Finset.mem_filter.mp hb).2
            have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h
            exact Fin.ext (by omega))]
      _ ≤ ∑ i : Fin T, (x i - y i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hnext : ∑ j : Fin T, (if h : j.1 + 1 < T then (x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩) ^ 2
      else 0) ≤ ∑ j : Fin T, (x j - y j) ^ 2 := by
    calc ∑ j : Fin T, (if h : j.1 + 1 < T then (x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩) ^ 2 else 0)
        = ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j.1 + 1 < T),
            (if h : j.1 + 1 < T then (x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩) ^ 2 else 0) := by
          symm; rw [Finset.sum_filter]
          exact sum_congr rfl fun j _ ↦ by
            by_cases h : j.1 + 1 < T
            · rw [ite_eq_left h]
            · rw [ite_eq_right h, dite_eq_right h]
      _ = ∑ i ∈ Finset.univ.filter (fun j : Fin T ↦ 1 ≤ j.1), (x i - y i) ^ 2 := by
          refine Finset.sum_bij (fun j hj ↦ (⟨j.1 + 1, (Finset.mem_filter.mp hj).2⟩ : Fin T))
            ?_ ?_ ?_ ?_
          · intro j _; simp
          · intro a _ b _ h
            have hv : a.1 + 1 = b.1 + 1 := congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro i hi
            have hi1 : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.1 - 1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
          · intro j hj
            rw [dite_eq_left (Finset.mem_filter.mp hj).2]
      _ ≤ ∑ i : Fin T, (x i - y i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hcoord j
  have hrew : ∑ j : Fin T, 3 *
      ((if h : 1 ≤ j.1 then 16 * (x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) ^ 2 else 0) +
        1089 * (x j - y j) ^ 2 +
        (if h : j.1 + 1 < T then 16 * (x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩) ^ 2 else 0)) =
      48 * (∑ j : Fin T, if h : 1 ≤ j.1 then
        (x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩) ^ 2 else 0) +
      3267 * (∑ j : Fin T, (x j - y j) ^ 2) +
      48 * (∑ j : Fin T, if h : j.1 + 1 < T then
        (x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩) ^ 2 else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hrew] at hsum
  have hnn : 0 ≤ ∑ i : Fin T, (x i - y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change ∑ i : Fin T, (nonconvexZeroChainGrad T hT x i - nonconvexZeroChainGrad T hT y i) ^ 2 ≤
    58 ^ 2 * ∑ i : Fin T, (x i - y i) ^ 2
  linarith

private lemma nonconvexZeroChainGrad_norm_ge' {T : ℕ} (hT : 1 ≤ T)
    {u : EuclideanSpace ℝ (Fin T)} (hlast : |u ⟨T - 1, by omega⟩| < 1) :
    (1 / 20 : ℝ) ≤ ‖nonconvexZeroChainGrad T hT u‖ := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < T, |u ⟨k, hk⟩| < 1 := ⟨T - 1, by omega, hlast⟩
  let j0 : Fin T := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  have hj0_lt : |u j0| < 1 := (Nat.find_spec hex).2
  have hphi_ge_quarter : ∀ t : ℝ, |t| ≤ 1 → (1 / 4 : ℝ) ≤ zeroChainPhiDeriv t := fun t ht ↦ by
    dsimp [zeroChainPhiDeriv]
    have ht2 : t ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
    have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 2 := by
      calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq zero_le_two
    have hprod : (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) ≤ 4 := by
      nlinarith [Real.sqrt_nonneg (1 + t ^ 2)]
    exact (by norm_num : (1 / 4 : ℝ) = 4⁻¹).trans_le (inv_anti₀ (by positivity) hprod)
  have hphi1 : (1 / 4 : ℝ) ≤ zeroChainPhiDeriv (u j0) := hphi_ge_quarter _ hj0_lt.le
  have hphi2 : (1 / 4 : ℝ) ≤ zeroChainPhiDeriv (-u j0) :=
    hphi_ge_quarter _ (by rw [abs_neg]; exact hj0_lt.le)
  have hin : (if hj0 : j0.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (u ⟨0, hT⟩) else 0) +
      (if hjin : 1 ≤ j0.1 then
        -zeroChainPsi (-u ⟨j0.1 - 1, by omega⟩) * zeroChainPhiDeriv (-u j0) -
         zeroChainPsi (u ⟨j0.1 - 1, by omega⟩) * zeroChainPhiDeriv (u j0) else 0) ≤ -(1 / 20) := by
    by_cases h0 : j0.1 = 0
    · rw [dite_eq_left h0, dite_eq_right (by omega), add_zero,
        show (⟨0, hT⟩ : Fin T) = j0 from Fin.ext h0.symm,
        show zeroChainPsi 1 = 1 / 5 by dsimp [zeroChainPsi]; norm_num]
      linarith
    · have h1 : 1 ≤ j0.1 := by omega
      have hprev : 1 ≤ |u ⟨j0.1 - 1, by omega⟩| := by
        by_contra hlt; push Not at hlt
        have hj0_lt_T : j0.1 < T := (Nat.find_spec hex).1
        have hlt_find : j0.1 - 1 < Nat.find hex := by
          change Nat.find hex - 1 < Nat.find hex
          have h1' : 1 ≤ Nat.find hex := h1
          omega
        have hlt_T : j0.1 - 1 < T := lt_trans hlt_find hj0_lt_T
        exact Nat.find_min hex hlt_find ⟨hlt_T, hlt⟩
      rw [dite_eq_right h0, dite_eq_left h1, zero_add]
      have hmono : Monotone zeroChainPsi :=
        monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_zeroChainPsi' t).differentiableAt)
          fun t ↦ by rw [(hasDerivAt_zeroChainPsi' t).deriv]; exact (zeroChainPsi_bounds t).2.2.1
      have hp1 : zeroChainPsi 1 = 1 / 5 := by dsimp [zeroChainPsi]; norm_num
      rcases le_abs.mp hprev with hpos | hneg
      · have hps := hp1.symm.trans_le (hmono hpos)
        have hns : zeroChainPsi (-u ⟨j0.1 - 1, by omega⟩) = 0 := by
          dsimp [zeroChainPsi]; rw [max_eq_left (by linarith)]; norm_num
        rw [hns]; nlinarith
      · have hns := hp1.symm.trans_le (hmono (by linarith :
          1 ≤ -u ⟨j0.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j0.2⟩))
        have hps : zeroChainPsi (u ⟨j0.1 - 1, by omega⟩) = 0 := by
          dsimp [zeroChainPsi]; rw [max_eq_left (by linarith)]; norm_num
        rw [hps]; nlinarith
  have hout : (if hjout : j0.1 + 1 < T then
      -zeroChainPsiDeriv (-u j0) * zeroChainPhi (-u ⟨j0.1 + 1, hjout⟩) -
       zeroChainPsiDeriv (u j0) * zeroChainPhi (u ⟨j0.1 + 1, hjout⟩) else 0) ≤ 0 := by
    split_ifs with hjout
    · nlinarith [(zeroChainPsi_bounds (-u j0)).2.2.1,
        (zeroChainPhi_bounds (-u ⟨j0.1 + 1, hjout⟩)).1,
        (zeroChainPsi_bounds (u j0)).2.2.1, (zeroChainPhi_bounds (u ⟨j0.1 + 1, hjout⟩)).1]
    · exact le_rfl
  have hle : nonconvexZeroChainGrad T hT u j0 ≤ -(1 / 20) := by change _ + _ ≤ _; linarith
  have habs : (1 / 20 : ℝ) ≤ |nonconvexZeroChainGrad T hT u j0| := by
    linarith [neg_le_abs (nonconvexZeroChainGrad T hT u j0)]
  exact habs.trans (by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (nonconvexZeroChainGrad T hT u) j0)

/-- Execute a deterministic algorithm `alg` on the embedded zero-chain
`(randZeroChain, randZeroChainGrad)` for `k` steps. -/
noncomputable def runAlg {d T : ℕ} (hT : 1 ≤ T) (b s : ℝ) {B : ℝ}
    (alg : BoundedFirstOrderAlg d T B) (π : Fin T ↪ Fin d) :
    ∀ k : ℕ, k < T → EuclideanSpace ℝ (Fin d)
  | k, hk =>
      alg.query k hk fun j : Fin k ↦
        let xj := runAlg hT b s alg π j.1 (lt_trans j.2 hk)
        (xj, randZeroChain hT b s π xj, randZeroChainGrad hT b s π xj)
termination_by k _ => k

/-- Truncated zero-chain evaluation using only prefix `p : Fin k ↪ Fin d`. -/
noncomputable def truncValFn {d : ℕ} (b s : ℝ) (k : ℕ) (p : Fin k ↪ Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hk1 : 1 ≤ k then randZeroChain hk1 b s p z else 0

/-- Truncated zero-chain gradient using only prefix `p : Fin k ↪ Fin d`. -/
noncomputable def truncGradFn {d : ℕ} (b s : ℝ) (k : ℕ) (p : Fin k ↪ Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if hk1 : 1 ≤ k then randZeroChainGrad hk1 b s p z else 0

/-- Execute `alg` using only the prefix `p : Fin k ↪ Fin d` for the first `k` queries. -/
noncomputable def runTrunc {d T : ℕ} (b s : ℝ) {B : ℝ}
    (alg : BoundedFirstOrderAlg d T B) :
    ∀ k : ℕ, k < T → (Fin k ↪ Fin d) → EuclideanSpace ℝ (Fin d)
  | k, hk, p =>
      alg.query k hk fun j : Fin k ↦
        let pj : Fin j.1 ↪ Fin d :=
          ⟨fun r ↦ p ⟨r.1, lt_trans r.2 j.2⟩,
            fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (p.injective h))⟩
        let xj := runTrunc b s alg j.1 (lt_trans j.2 hk) pj
        let pj1 : Fin (j.1 + 1) ↪ Fin d :=
          ⟨fun r ↦ p ⟨r.1, by omega⟩,
            fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (p.injective h))⟩
        (xj, truncValFn b s (j.1 + 1) pj1 xj, truncGradFn b s (j.1 + 1) pj1 xj)
termination_by k _ _ => k

lemma runTrunc_norm_le {d T : ℕ} (b s : ℝ) {B : ℝ}
    (alg : BoundedFirstOrderAlg d T B) (k : ℕ) (hk : k < T) (p : Fin k ↪ Fin d) :
    ‖runTrunc b s alg k hk p‖ ≤ B := by
  rw [runTrunc]
  exact alg.norm_le k hk _

/-- **Carmon–Duchi–Hinder–Sidford randomized nonconvex zero-chain lower bound (`[carmon2020]`).**
For any `Δ, L, ε > 0` with `T := ⌊Δ * L / (46400 * ε ^ 2)⌋ ≥ 1`, any query norm bound `B > 0`,
any failure probability `δ ∈ (0, 1)`, and any sufficiently large ambient dimension `d` satisfying
`T < d` and `4 * T ^ 2 * (B / (20 * ε * 58 / L)) ^ 2 ≤ δ * (d - T)`, against **ANY** randomized
`T`-query algorithm (arbitrary probability space `(Ω, P)` with measurable indicator of success and
NO linear-span assumption), there exists a **single** `L`-smooth function
`f : EuclideanSpace ℝ (Fin d) → ℝ` with gradient `g` and `∀ z, f 0 - f z ≤ Δ` such that
`1 - δ ≤ (P {ω | ∀ k < T, ε ≤ ‖g (runAlg ... (alg ω) π k hk)‖}).toReal`.
This differs from `[carmon2020]` by using the finite uniform random-coordinate embedding
`Fin T ↪ Fin d` with exact Markov/counting union bound and Yao's minimax principle. -/
@[main_result, cite carmon2020 "Randomized Omega(Delta L eps^{-2}) nonconvex lower bound"
  (relation := adapted)]
theorem randomized_nonconvex_zero_chain_lower_bound
    {Δ L ε B δ : ℝ} (hΔ : 0 < Δ) (hL : 0 < L) (hε : 0 < ε)
    (hB : 0 < B) (_hδ0 : 0 < δ)
    (hT : 1 ≤ Nat.floor (Δ * L / (46400 * ε ^ 2)))
    {d : ℕ}
    (hd_gt : Nat.floor (Δ * L / (46400 * ε ^ 2)) < d)
    (hd_large : 4 * (Nat.floor (Δ * L / (46400 * ε ^ 2)) : ℝ) ^ 2 *
        (B / (20 * ε * (58 / L))) ^ 2 ≤
        δ * ((d : ℝ) - (Nat.floor (Δ * L / (46400 * ε ^ 2)) : ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (alg : Ω → BoundedFirstOrderAlg d (Nat.floor (Δ * L / (46400 * ε ^ 2))) B)
    (hmeas : ∀ π : Fin (Nat.floor (Δ * L / (46400 * ε ^ 2))) ↪ Fin d,
      MeasurableSet {ω : Ω | ∀ (k : ℕ) (hk : k < Nat.floor (Δ * L / (46400 * ε ^ 2))),
        ε ≤ ‖randZeroChainGrad hT (20 * ε * (58 / L)) (58 * (20 * ε) ^ 2 / L) π
          (runAlg hT (20 * ε * (58 / L)) (58 * (20 * ε) ^ 2 / L) (alg ω) π k hk)‖}) :
    let T := Nat.floor (Δ * L / (46400 * ε ^ 2))
    let b := 20 * ε * (58 / L)
    let s := 58 * (20 * ε) ^ 2 / L
    ∃ π : Fin T ↪ Fin d,
      (∀ z, HasFDerivAt (randZeroChain hT b s π)
        (innerSL ℝ (randZeroChainGrad hT b s π z)) z) ∧
      LipschitzWith (Real.toNNReal L) (randZeroChainGrad hT b s π) ∧
      (∀ z, randZeroChain hT b s π 0 - randZeroChain hT b s π z ≤ Δ) ∧
      1 - δ ≤ (P {ω : Ω | ∀ (k : ℕ) (hk : k < T),
        ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s (alg ω) π k hk)‖}).toReal := by
  intro T b s
  have hb_pos : 0 < b := by positivity
  have hs_pos : 0 < s := by positivity
  have : Nonempty (Fin T ↪ Fin d) :=
    ⟨⟨fun j ↦ ⟨j.1, lt_trans j.2 hd_gt⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  -- Prefix-truncation invariance whenever `|b⁻¹ * z (p r)| ≤ 1/2` for all `r ≥ m`.
  have hval_trunc : ∀ (m : ℕ) (hm : m < T) (π : Fin T ↪ Fin d) (z : EuclideanSpace ℝ (Fin d)),
      (∀ (j : Fin T), m ≤ j.1 → |b⁻¹ * z (π j)| ≤ 1 / 2) →
      randZeroChain hT b s π z =
        truncValFn b s (m + 1) ⟨fun r ↦ π ⟨r.1, by omega⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (π.injective h))⟩ z := by
    intro m hm π z hsmall
    dsimp only [truncValFn]; rw [dite_eq_left (by omega)]
    dsimp only [randZeroChain]; congr 1
    rw [nonconvexZeroChain_eq_sum_fin (by omega : 1 ≤ m + 1), nonconvexZeroChain_eq_sum_fin hT]
    congr 1
    symm
    calc ∑ i : Fin (m + 1), (if hi : 1 ≤ i.1 then
            zeroChainPsi (-(b⁻¹ * z (π ⟨i.1 - 1, by omega⟩))) *
              zeroChainPhi (-(b⁻¹ * z (π ⟨i.1, by omega⟩))) -
            zeroChainPsi (b⁻¹ * z (π ⟨i.1 - 1, by omega⟩)) *
              zeroChainPhi (b⁻¹ * z (π ⟨i.1, by omega⟩)) else 0)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 ≤ m),
            (if hi : 1 ≤ i.1 then
              zeroChainPsi (-(b⁻¹ * z (π ⟨i.1 - 1, by omega⟩))) *
                zeroChainPhi (-(b⁻¹ * z (π i))) -
              zeroChainPsi (b⁻¹ * z (π ⟨i.1 - 1, by omega⟩)) *
                zeroChainPhi (b⁻¹ * z (π i)) else 0) :=
          Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin T)) (fun r _ ↦ by simp; omega)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi ↦ ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
              Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      _ = ∑ i : Fin T, (if hi : 1 ≤ i.1 then
            zeroChainPsi (-(b⁻¹ * z (π ⟨i.1 - 1, by omega⟩))) *
              zeroChainPhi (-(b⁻¹ * z (π i))) -
            zeroChainPsi (b⁻¹ * z (π ⟨i.1 - 1, by omega⟩)) *
              zeroChainPhi (b⁻¹ * z (π i)) else 0) := by
          rw [Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
          split_ifs with h1 h2
          · rfl
          · rfl
          · have hs := zeroChainPsi_eq_zero_of_abs_le_half
              (hsmall ⟨i.1 - 1, by omega⟩ (by dsimp; omega))
            rw [hs.1, hs.2.1]; ring
          · rfl
  have hgrad_trunc : ∀ (m : ℕ) (hm : m < T) (π : Fin T ↪ Fin d) (z : EuclideanSpace ℝ (Fin d)),
      (∀ (j : Fin T), m ≤ j.1 → |b⁻¹ * z (π j)| ≤ 1 / 2) →
      randZeroChainGrad hT b s π z =
        truncGradFn b s (m + 1) ⟨fun r ↦ π ⟨r.1, by omega⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (π.injective h))⟩ z := by
    intro m hm π z hsmall
    let pm : Fin (m + 1) ↪ Fin d :=
      ⟨fun r ↦ π ⟨r.1, by omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (π.injective h))⟩
    dsimp only [truncGradFn]; rw [dite_eq_left (by omega)]
    dsimp only [randZeroChainGrad]; congr 1
    dsimp only [coordPush]; symm
    calc ∑ r : Fin (m + 1),
          nonconvexZeroChainGrad (m + 1) (by omega)
            (b⁻¹ • coordPullbackCLM pm z) r •
            EuclideanSpace.single (pm r) (1 : ℝ)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.1 ≤ m),
            nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π z) i •
              EuclideanSpace.single (π i) (1 : ℝ) := by
          refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin T)) (fun r _ ↦ by simp; omega)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi ↦ ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
              Finset.mem_univ _, rfl⟩) fun r _ ↦ ?_
          have hgr_eq : nonconvexZeroChainGrad (m + 1) (by omega)
              (b⁻¹ • coordPullbackCLM pm z) r =
              nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π z) ⟨r.1, by omega⟩ := by
            unfold nonconvexZeroChainGrad
            change ((if hj0 : r.1 = 0 then _ else _) +
                (if hjin : 1 ≤ r.1 then _ else _)) +
                (if hjout : r.1 + 1 < m + 1 then _ else _) =
              ((if hj0 : r.1 = 0 then _ else _) +
                (if hjin : 1 ≤ r.1 then _ else _)) +
                (if hjout : r.1 + 1 < T then _ else _)
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
            · by_cases h0 : r.1 = 0
              · rw [dite_eq_left h0, dite_eq_left h0]; rfl
              · rw [dite_eq_right h0, dite_eq_right h0]
            · by_cases h1 : 1 ≤ r.1
              · rw [dite_eq_left h1, dite_eq_left h1]; rfl
              · rw [dite_eq_right h1, dite_eq_right h1]
            · by_cases h1 : r.1 + 1 < m + 1
              · have h2 : r.1 + 1 < T := by omega
                rw [dite_eq_left h1, dite_eq_left h2]; rfl
              · rw [dite_eq_right h1]
                by_cases h2 : r.1 + 1 < T
                · rw [dite_eq_left h2]
                  have hs := zeroChainPsi_eq_zero_of_abs_le_half
                    (hsmall ⟨r.1, by omega⟩ (by dsimp; omega))
                  change 0 = -zeroChainPsiDeriv (-(b⁻¹ * z (π ⟨r.1, by omega⟩))) * _ -
                    zeroChainPsiDeriv (b⁻¹ * z (π ⟨r.1, by omega⟩)) * _
                  rw [hs.2.2.1, hs.2.2.2]; ring
                · rw [dite_eq_right h2]
          exact congrArg (fun c : ℝ ↦ c • EuclideanSpace.single (π ⟨r.1, by omega⟩) (1 : ℝ)) hgr_eq
      _ = ∑ i : Fin T, nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π z) i •
            EuclideanSpace.single (π i) (1 : ℝ) := by
          rw [Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · rfl
          · have hgt : m < i.1 := by omega
            have hgr : nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π z) i = 0 := by
              unfold nonconvexZeroChainGrad
              have h0 : ¬(i.1 = 0) := by omega
              have h1 : 1 ≤ i.1 := by omega
              have hsp := zeroChainPsi_eq_zero_of_abs_le_half
                (hsmall ⟨i.1 - 1, by omega⟩ (by dsimp; omega))
              have hsc := zeroChainPsi_eq_zero_of_abs_le_half (hsmall i (by omega))
              change ((if hj0 : i.1 = 0 then _ else _) +
                  (if hjin : 1 ≤ i.1 then _ else _)) +
                  (if hjout : i.1 + 1 < T then _ else _) = 0
              rw [dite_eq_right h0, dite_eq_left h1]
              change 0 + (-zeroChainPsi (-(b⁻¹ * z (π ⟨i.1 - 1, by omega⟩))) * _ -
                zeroChainPsi (b⁻¹ * z (π ⟨i.1 - 1, by omega⟩)) * _) + _ = 0
              rw [hsp.1, hsp.2.1]
              simp only [neg_zero, zero_mul, sub_self, zero_add]
              split_ifs with hout
              · change -zeroChainPsiDeriv (-(b⁻¹ * z (π i))) * _ -
                   zeroChainPsiDeriv (b⁻¹ * z (π i)) * _ = 0
                rw [hsc.2.2.1, hsc.2.2.2]; ring
              · rfl
            rw [hgr, zero_smul]
  -- Deterministic lower bound: for any `a : BoundedFirstOrderAlg d T B`,
  -- at least `(1 - δ)` fraction of `π : Fin T ↪ Fin d` satisfy `∀ k < T, ε ≤ ‖g_π(x_k)‖`.
  have hdet : ∀ a : BoundedFirstOrderAlg d T B,
      1 - δ ≤ (∑ π : Fin T ↪ Fin d,
        if (∀ (k : ℕ) (hk : k < T), ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s a π k hk)‖)
        then (1 : ℝ) else 0) / (Fintype.card (Fin T ↪ Fin d) : ℝ) := by
    intro a
    let prefixOf (k : ℕ) (hk : k ≤ T) (π : Fin T ↪ Fin d) : Fin k ↪ Fin d :=
      ⟨fun r ↦ π ⟨r.1, by omega⟩, fun _ _ h ↦
        Fin.ext (by simpa using congrArg Fin.val (π.injective h))⟩
    let isBad (π : Fin T ↪ Fin d) : Prop :=
      ∃ (k : ℕ) (hk : k < T) (j : Fin T), k ≤ j.1 ∧
        1 / 2 < |b⁻¹ * runTrunc b s a k hk (prefixOf k hk.le π) (π j)|
    let : DecidablePred isBad := Classical.decPred _
    have hgood_imp : ∀ π : Fin T ↪ Fin d, ¬isBad π →
        ∀ (k : ℕ) (hk : k < T), ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s a π k hk)‖ := by
      intro π hnb
      have hsmall : ∀ (k : ℕ) (hk : k < T) (j : Fin T), k ≤ j.1 →
          |b⁻¹ * runTrunc b s a k hk (prefixOf k hk.le π) (π j)| ≤ 1 / 2 := fun k hk j hkj ↦ by
        by_contra hgt; push Not at hgt; exact hnb ⟨k, hk, j, hkj, hgt⟩
      have hagree : ∀ (k : ℕ) (hk : k < T),
          runAlg hT b s a π k hk = runTrunc b s a k hk (prefixOf k hk.le π) := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
            intro hk
            rw [runAlg, runTrunc]
            congr 1; funext j
            have hxj := ih j.1 j.2 (lt_trans j.2 hk)
            have hv := hval_trunc j.1 (lt_trans j.2 hk) π
              (runTrunc b s a j.1 (lt_trans j.2 hk) (prefixOf j.1 (lt_trans j.2 hk).le π))
              (hsmall j.1 (lt_trans j.2 hk))
            have hg := hgrad_trunc j.1 (lt_trans j.2 hk) π
              (runTrunc b s a j.1 (lt_trans j.2 hk) (prefixOf j.1 (lt_trans j.2 hk).le π))
              (hsmall j.1 (lt_trans j.2 hk))
            have hpref_eq : (⟨fun r : Fin j.1 ↦ prefixOf k hk.le π ⟨r.1, lt_trans r.2 j.2⟩,
                fun _ _ h ↦ Fin.ext
                  (by simpa using congrArg Fin.val ((prefixOf k hk.le π).injective h))⟩ :
                Fin j.1 ↪ Fin d) = prefixOf j.1 (lt_trans j.2 hk).le π := rfl
            have hpref1_eq : (⟨fun r : Fin (j.1 + 1) ↦ prefixOf k hk.le π ⟨r.1, by omega⟩,
                fun _ _ h ↦ Fin.ext
                  (by simpa using congrArg Fin.val ((prefixOf k hk.le π).injective h))⟩ :
                Fin (j.1 + 1) ↪ Fin d) = ⟨fun r ↦ π ⟨r.1, by omega⟩,
                fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (π.injective h))⟩ := rfl
            dsimp only
            rw [hpref_eq, hpref1_eq, hxj, hv, hg]
      intro k hk
      rw [hagree k hk]
      have hlast : |(b⁻¹ • coordPullbackCLM π (runTrunc b s a k hk (prefixOf k hk.le π)))
          ⟨T - 1, by omega⟩| < 1 := by
        have hle := hsmall k hk ⟨T - 1, by omega⟩ (by dsimp; omega)
        change |b⁻¹ * runTrunc b s a k hk (prefixOf k hk.le π) (π ⟨T - 1, by omega⟩)| < 1
        linarith
      have hge := nonconvexZeroChainGrad_norm_ge' hT hlast
      dsimp only [randZeroChainGrad]
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s * b⁻¹), coordPush_norm_eq]
      have hsb : s * b⁻¹ = 20 * ε := by dsimp only [s, b]; field_simp [hL.ne', hε.ne']
      rw [hsb]; nlinarith [hge, hε]
    -- Exact counting bound for `isBad` via Markov over unrevealed coordinates.
    have hbad_pair : ∀ (k : ℕ) (hk : k < T) (j : Fin T), k ≤ j.1 →
        ((Finset.univ.filter fun π : Fin T ↪ Fin d ↦
          1 / 2 < |b⁻¹ * runTrunc b s a k hk (prefixOf k hk.le π) (π j)|).card : ℝ) *
          ((d - k : ℕ) : ℝ) ≤
        4 * (B / b) ^ 2 * (Fintype.card (Fin T ↪ Fin d) : ℝ) := by
      intro k hk j hkj
      -- Group by prefix `p = prefixOf k hk.le π`.
      let extSet (p : Fin k ↪ Fin d) : Finset (Fin T ↪ Fin d) :=
        Finset.univ.filter fun π ↦ prefixOf k hk.le π = p
      let badExt (p : Fin k ↪ Fin d) : Finset (Fin T ↪ Fin d) :=
        (extSet p).filter fun π ↦ 1 / 2 < |b⁻¹ * runTrunc b s a k hk p (π j)|
      have hbad_part : (Finset.univ.filter fun π : Fin T ↪ Fin d ↦
          1 / 2 < |b⁻¹ * runTrunc b s a k hk (prefixOf k hk.le π) (π j)|).card =
          ∑ p : Fin k ↪ Fin d, (badExt p).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext π; simp [badExt, extSet]
        · intro p₁ _ p₂ _ hne
          exact Finset.disjoint_left.mpr fun π h1 h2 ↦ hne
            (((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2).symm.trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
      have htot_part : Fintype.card (Fin T ↪ Fin d) = ∑ p : Fin k ↪ Fin d, (extSet p).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext π; simp [extSet]
        · intro p₁ _ p₂ _ hne
          exact Finset.disjoint_left.mpr fun π h1 h2 ↦ hne
            (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbad_part, htot_part, Nat.cast_sum, Finset.sum_mul, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      let rem : Finset (Fin d) := Finset.univ \ Finset.univ.image p
      have hrem_card : rem.card = d - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]
      -- By symmetry (swapping `π j` with any `c ∈ rem`), every `c ∈ rem` appears equally often.
      let slice (c : Fin d) : Finset (Fin T ↪ Fin d) := (extSet p).filter fun π ↦ π j = c
      have hslice_eq : ∀ c₁ ∈ rem, ∀ c₂ ∈ rem, (slice c₁).card = (slice c₂).card := by
        intro c₁ hc₁ c₂ hc₂
        refine Finset.card_bij (fun π _ ↦ (Equiv.swap c₁ c₂).toEmbedding |> π.trans) ?_ ?_ ?_
        · intro π hπ
          have hp_eq : prefixOf k hk.le π = p :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
          have hj_eq : π j = c₁ := (Finset.mem_filter.mp hπ).2
          have hc1_ne : ∀ r : Fin k, p r ≠ c₁ := fun r hr ↦
            (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
          have hc2_ne : ∀ r : Fin k, p r ≠ c₂ := fun r hr ↦
            (Finset.mem_sdiff.mp hc₂).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · refine DFunLike.ext _ _ fun r ↦ ?_
            change Equiv.swap c₁ c₂ (π ⟨r.1, by omega⟩) = p r
            have hpr : π ⟨r.1, by omega⟩ = p r := congrFun (congrArg DFunLike.coe hp_eq) r
            rw [hpr, Equiv.swap_apply_of_ne_of_ne (hc1_ne r) (hc2_ne r)]
          · change Equiv.swap c₁ c₂ (π j) = c₂; rw [hj_eq, Equiv.swap_apply_left]
        · intro π₁ _ π₂ _ h
          refine DFunLike.ext _ _ fun r ↦ ?_
          exact (Equiv.swap c₁ c₂).injective (congrFun (congrArg DFunLike.coe h) r)
        · intro π hπ
          have hp_eq : prefixOf k hk.le π = p :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
          have hj_eq : π j = c₂ := (Finset.mem_filter.mp hπ).2
          have hc1_ne : ∀ r : Fin k, p r ≠ c₁ := fun r hr ↦
            (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
          have hc2_ne : ∀ r : Fin k, p r ≠ c₂ := fun r hr ↦
            (Finset.mem_sdiff.mp hc₂).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
          refine ⟨π.trans (Equiv.swap c₁ c₂).toEmbedding, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · refine DFunLike.ext _ _ fun r ↦ ?_
              change Equiv.swap c₁ c₂ (π ⟨r.1, by omega⟩) = p r
              have hpr : π ⟨r.1, by omega⟩ = p r := congrFun (congrArg DFunLike.coe hp_eq) r
              rw [hpr, Equiv.swap_apply_of_ne_of_ne (hc1_ne r) (hc2_ne r)]
            · change Equiv.swap c₁ c₂ (π j) = c₁; rw [hj_eq, Equiv.swap_apply_right]
          · refine DFunLike.ext _ _ fun r ↦ ?_
            change Equiv.swap c₁ c₂ (Equiv.swap c₁ c₂ (π r)) = π r
            exact Equiv.swap_apply_self _ _ _
      let badCoord : Finset (Fin d) :=
        rem.filter fun c ↦ 1 / 2 < |b⁻¹ * runTrunc b s a k hk p c|
      have hbad_eq : (badExt p).card = ∑ c ∈ badCoord, (slice c).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext π
          simp only [badExt, badCoord, slice, Finset.mem_filter, Finset.mem_biUnion, extSet]
          constructor
          · rintro ⟨⟨_, hp⟩, hgt⟩
            refine ⟨π j, ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hgt⟩,
              ⟨⟨Finset.mem_univ _, hp⟩, rfl⟩⟩
            intro hm
            rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
            have hpr : π ⟨r.1, by omega⟩ = p r := congrFun (congrArg DFunLike.coe hp) r
            have hv : r.1 = j.1 := congrArg Fin.val (π.injective (hpr.trans hr))
            omega
          · rintro ⟨c, ⟨_, hgt⟩, ⟨⟨_, hp⟩, hjc⟩⟩
            exact ⟨⟨Finset.mem_univ _, hp⟩, hjc ▸ hgt⟩
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_left.mpr fun π h1 h2 ↦
            hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      have htot_eq : (extSet p).card = ∑ c ∈ rem, (slice c).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext π
          simp only [extSet, slice, Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨_, hp⟩
            refine ⟨π j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
              ⟨⟨Finset.mem_univ _, hp⟩, rfl⟩⟩
            intro hm
            rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
            have hpr : π ⟨r.1, by omega⟩ = p r := congrFun (congrArg DFunLike.coe hp) r
            have hv : r.1 = j.1 := congrArg Fin.val (π.injective (hpr.trans hr))
            omega
          · rintro ⟨_, _, ⟨⟨_, hp⟩, _⟩⟩; exact ⟨Finset.mem_univ _, hp⟩
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_left.mpr fun π h1 h2 ↦
            hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      have hrem_ne : rem.Nonempty := Finset.card_pos.mp (by rw [hrem_card]; omega)
      obtain ⟨c0, hc0⟩ := hrem_ne
      have hbad_c : (badExt p).card = badCoord.card * (slice c0).card := by
        rw [hbad_eq]
        calc ∑ c ∈ badCoord, (slice c).card
            = ∑ _ ∈ badCoord, (slice c0).card :=
              Finset.sum_congr rfl fun c hc ↦ hslice_eq c (Finset.mem_filter.mp hc).1 c0 hc0
          _ = badCoord.card * (slice c0).card := by rw [Finset.sum_const, smul_eq_mul]
      have htot_c : (extSet p).card = (d - k) * (slice c0).card := by
        rw [htot_eq]
        calc ∑ c ∈ rem, (slice c).card
            = ∑ _ ∈ rem, (slice c0).card :=
              Finset.sum_congr rfl fun c hc ↦ hslice_eq c hc c0 hc0
          _ = rem.card * (slice c0).card := by rw [Finset.sum_const, smul_eq_mul]
          _ = (d - k) * (slice c0).card := by rw [hrem_card]
      have hmarkov : (badCoord.card : ℝ) ≤ 4 * (B / b) ^ 2 := by
        have h1 : (badCoord.card : ℝ) * (1 / 4 : ℝ) ≤
            ∑ c ∈ badCoord, (b⁻¹ * runTrunc b s a k hk p c) ^ 2 := by
          calc (badCoord.card : ℝ) * (1 / 4 : ℝ)
              = ∑ _ ∈ badCoord, (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ c ∈ badCoord, (b⁻¹ * runTrunc b s a k hk p c) ^ 2 :=
                Finset.sum_le_sum fun c hc ↦ by
                  have hgt := (Finset.mem_filter.mp hc).2
                  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hgt.le 2
                  rw [sq_abs] at hsq; linarith
        have h2 : ∑ c ∈ badCoord, (b⁻¹ * runTrunc b s a k hk p c) ^ 2 ≤ (B / b) ^ 2 := by
          calc ∑ c ∈ badCoord, (b⁻¹ * runTrunc b s a k hk p c) ^ 2
              ≤ ∑ c : Fin d, (b⁻¹ * runTrunc b s a k hk p c) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            _ = (b⁻¹) ^ 2 * ‖runTrunc b s a k hk p‖ ^ 2 := by
                rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
                exact sum_congr rfl fun _ _ ↦ by ring
            _ ≤ (b⁻¹) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (runTrunc_norm_le b s a k hk p) 2) (sq_nonneg _)
            _ = (B / b) ^ 2 := by rw [div_eq_inv_mul, mul_pow]
        linarith
      rw [hbad_c, htot_c, Nat.cast_mul, Nat.cast_mul]
      calc ((badCoord.card : ℝ) * ((slice c0).card : ℝ)) * ((d - k : ℕ) : ℝ)
          = (badCoord.card : ℝ) * (((d - k : ℕ) : ℝ) * ((slice c0).card : ℝ)) := by ring
        _ ≤ (4 * (B / b) ^ 2) * (((d - k : ℕ) : ℝ) * ((slice c0).card : ℝ)) :=
            mul_le_mul_of_nonneg_right hmarkov (by positivity)
    -- Union bound over all `(k, j)` with `k ≤ j < T`.
    let badAll := Finset.univ.filter isBad
    have hbad_union : (badAll.card : ℝ) ≤ δ * (Fintype.card (Fin T ↪ Fin d) : ℝ) := by
      have hsub : badAll ⊆ Finset.univ.biUnion fun p : Fin T × Fin T ↦
          if p.1.1 ≤ p.2.1 then
            Finset.univ.filter fun π : Fin T ↪ Fin d ↦
              1 / 2 < |b⁻¹ * runTrunc b s a p.1.1 p.1.2 (prefixOf p.1.1 p.1.2.le π) (π p.2)|
          else ∅ := by
        intro π hπ
        rcases (Finset.mem_filter.mp hπ).2 with ⟨k, hk, j, hkj, hgt⟩
        refine Finset.mem_biUnion.mpr ⟨(⟨k, hk⟩, j), Finset.mem_univ _, ?_⟩
        rw [ite_eq_left hkj]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hcard_le : (badAll.card : ℝ) ≤
          ∑ p : Fin T × Fin T, if p.1.1 ≤ p.2.1 then
            ((Finset.univ.filter fun π : Fin T ↪ Fin d ↦
              1 / 2 < |b⁻¹ *
                runTrunc b s a p.1.1 p.1.2 (prefixOf p.1.1 p.1.2.le π) (π p.2)|).card : ℝ)
          else 0 := by
        calc (badAll.card : ℝ)
            ≤ ((Finset.univ.biUnion fun p : Fin T × Fin T ↦
                if p.1.1 ≤ p.2.1 then
                  Finset.univ.filter fun π : Fin T ↪ Fin d ↦
                    1 / 2 < |b⁻¹ * runTrunc b s a p.1.1 p.1.2 (prefixOf p.1.1 p.1.2.le π) (π p.2)|
                else ∅).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ ∑ p : Fin T × Fin T,
                ((if p.1.1 ≤ p.2.1 then
                  Finset.univ.filter fun π : Fin T ↪ Fin d ↦
                    1 / 2 < |b⁻¹ * runTrunc b s a p.1.1 p.1.2 (prefixOf p.1.1 p.1.2.le π) (π p.2)|
                else ∅).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ = _ := sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      have hdt_pos : (0 : ℝ) < (d : ℝ) - (T : ℝ) := by
        have : (T : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt
        linarith
      have hpair_le : ∀ p : Fin T × Fin T,
          (if p.1.1 ≤ p.2.1 then
            ((Finset.univ.filter fun π : Fin T ↪ Fin d ↦
              1 / 2 < |b⁻¹ *
                runTrunc b s a p.1.1 p.1.2 (prefixOf p.1.1 p.1.2.le π) (π p.2)|).card : ℝ)
          else 0) ≤ 4 * (B / b) ^ 2 / ((d : ℝ) - (T : ℝ)) *
            (Fintype.card (Fin T ↪ Fin d) : ℝ) := fun p ↦ by
        split_ifs with hle
        · have hb := hbad_pair p.1.1 p.1.2 p.2 hle
          have hdk : (d : ℝ) - (T : ℝ) ≤ ((d - p.1.1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            have : (p.1.1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast p.1.2.le
            linarith
          have hle1 : ((Finset.univ.filter fun π : Fin T ↪ Fin d ↦
              1 / 2 < |b⁻¹ *
                runTrunc b s a p.1.1 p.1.2 (prefixOf p.1.1 p.1.2.le π) (π p.2)|).card : ℝ) *
              ((d : ℝ) - (T : ℝ)) ≤ 4 * (B / b) ^ 2 * (Fintype.card (Fin T ↪ Fin d) : ℝ) :=
            (mul_le_mul_of_nonneg_left hdk (Nat.cast_nonneg _)).trans hb
          rw [div_mul_eq_mul_div, le_div_iff₀ hdt_pos]
          exact hle1
        · positivity
      calc (badAll.card : ℝ)
          ≤ ∑ _ : Fin T × Fin T, (4 * (B / b) ^ 2 / ((d : ℝ) - (T : ℝ)) *
              (Fintype.card (Fin T ↪ Fin d) : ℝ)) :=
            hcard_le.trans (Finset.sum_le_sum fun p _ ↦ hpair_le p)
        _ = (T : ℝ) ^ 2 * (4 * (B / b) ^ 2 / ((d : ℝ) - (T : ℝ))) *
              (Fintype.card (Fin T ↪ Fin d) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
        _ ≤ δ * (Fintype.card (Fin T ↪ Fin d) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [show (T : ℝ) ^ 2 * (4 * (B / b) ^ 2 / ((d : ℝ) - (T : ℝ))) =
              (4 * (T : ℝ) ^ 2 * (B / b) ^ 2) / ((d : ℝ) - (T : ℝ)) by ring,
              div_le_iff₀ hdt_pos]
            exact hd_large
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin T ↪ Fin d) : ℝ) := by positivity
    have hgood_card : (Fintype.card (Fin T ↪ Fin d) : ℝ) - (badAll.card : ℝ) ≤
        ∑ π : Fin T ↪ Fin d,
          if (∀ (k : ℕ) (hk : k < T), ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s a π k hk)‖)
          then (1 : ℝ) else 0 := by
      have h1 : (Finset.univ.filter fun π ↦ ¬isBad π).card ≤
          (Finset.univ.filter fun π : Fin T ↪ Fin d ↦
            ∀ (k : ℕ) (hk : k < T),
              ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s a π k hk)‖).card :=
        Finset.card_le_card fun π hπ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_imp π (Finset.mem_filter.mp hπ).2⟩
      have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := isBad)
      rw [Finset.card_univ] at h2
      have h3 : ∑ π : Fin T ↪ Fin d,
          (if (∀ (k : ℕ) (hk : k < T), ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s a π k hk)‖)
           then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun π : Fin T ↪ Fin d ↦
            ∀ (k : ℕ) (hk : k < T),
              ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s a π k hk)‖).card : ℝ) := by
        rw [Finset.sum_boole]
      rw [h3]
      have h1r : ((Finset.univ.filter fun π ↦ ¬isBad π).card : ℝ) ≤
          ((Finset.univ.filter fun π : Fin T ↪ Fin d ↦
            ∀ (k : ℕ) (hk : k < T),
              ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s a π k hk)‖).card : ℝ) := by
        exact_mod_cast h1
      have h2r : (badAll.card : ℝ) + ((Finset.univ.filter fun π ↦ ¬isBad π).card : ℝ) =
          (Fintype.card (Fin T ↪ Fin d) : ℝ) := by exact_mod_cast h2
      linarith
    rw [le_div_iff₀ hcard_pos]; linarith
  -- Apply finite Yao minimax principle!
  let loss : Ω → (Fin T ↪ Fin d) → ℝ := fun ω π ↦
    ({ω' : Ω | ∀ (k : ℕ) (hk : k < T),
      ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s (alg ω') π k hk)‖}).indicator
      (fun _ ↦ (1 : ℝ)) ω
  have hloss_int : ∀ π, Integrable (fun ω ↦ loss ω π) P := fun π ↦
    (integrable_const (1 : ℝ)).indicator (hmeas π)
  obtain ⟨π, hπ⟩ := yao_minimax_exists_hard_instance P hloss_int (fun ω ↦ by
    have h := hdet (alg ω)
    refine h.trans_eq ?_
    congr 1; refine sum_congr rfl fun π _ ↦ ?_
    dsimp only [loss]; rw [Set.indicator_apply]; simp)
  have hprob_eq : ∫ ω, loss ω π ∂P =
      (P {ω : Ω | ∀ (k : ℕ) (hk : k < T),
        ε ≤ ‖randZeroChainGrad hT b s π (runAlg hT b s (alg ω) π k hk)‖}).toReal := by
    dsimp only [loss]
    rw [integral_indicator (hmeas π), setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [hprob_eq] at hπ
  refine ⟨π, ?_, ?_, ?_, hπ⟩
  · intro z
    have hsmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ b⁻¹ • coordPullbackCLM π w)
        (b⁻¹ • coordPullbackCLM π) z :=
      (b⁻¹ • coordPullbackCLM π).hasFDerivAt
    have hcomp := (nonconvexZeroChain_hasFDerivAt hT (b⁻¹ • coordPullbackCLM π z)).comp z hsmul
    refine (hcomp.const_mul s).congr_fderiv ?_
    ext w
    simp only [randZeroChainGrad, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
    rw [coordPush_inner]; ring
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le]
    dsimp only [randZeroChainGrad]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s * b⁻¹),
      show coordPush π (nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π u)) -
          coordPush π (nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π v)) =
          coordPush π (nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π u) -
            nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π v)) by
        dsimp only [coordPush]; rw [← Finset.sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by
          rw [PiLp.sub_apply, sub_smul],
      coordPush_norm_eq]
    have hlip := (nonconvexZeroChainGrad_lipschitz' hT).dist_le_mul
      (b⁻¹ • coordPullbackCLM π u) (b⁻¹ • coordPullbackCLM π v)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)] at hlip
    have hpull := coordPullback_norm_le π (u - v)
    have hcoeff : (s * b⁻¹) * (58 * b⁻¹) = L := by dsimp only [s, b]; field_simp [hL.ne', hε.ne']
    calc (s * b⁻¹) * ‖nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π u) -
            nonconvexZeroChainGrad T hT (b⁻¹ • coordPullbackCLM π v)‖
        ≤ (s * b⁻¹) * (58 * (b⁻¹ * ‖coordPullbackCLM π (u - v)‖)) := by gcongr
      _ ≤ (s * b⁻¹) * (58 * (b⁻¹ * ‖u - v‖)) := by gcongr
      _ = ((s * b⁻¹) * (58 * b⁻¹)) * ‖u - v‖ := by ring
      _ = L * ‖u - v‖ := by rw [hcoeff]
  · intro z
    dsimp only [randZeroChain]
    rw [map_zero, smul_zero, ← mul_sub]
    have hgap := nonconvexZeroChain_zero_sub_le' hT (b⁻¹ • coordPullbackCLM π z)
    have hT_le : (T : ℝ) ≤ Δ * L / (46400 * ε ^ 2) := Nat.floor_le (by positivity)
    have hs_eq : s * 2 = 46400 * ε ^ 2 / L := by dsimp only [s]; ring
    calc s * (nonconvexZeroChain T hT 0 - nonconvexZeroChain T hT (b⁻¹ • coordPullbackCLM π z))
        ≤ s * (2 * (T : ℝ)) := by gcongr
      _ = (46400 * ε ^ 2 / L) * (T : ℝ) := by rw [← mul_assoc, hs_eq]
      _ ≤ (46400 * ε ^ 2 / L) * (Δ * L / (46400 * ε ^ 2)) := by gcongr
      _ = Δ := by field_simp [hL.ne', hε.ne']

end RandomizedZeroChain

end OptimizationDynamics
