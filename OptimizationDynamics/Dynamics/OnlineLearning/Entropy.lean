/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Hedge
public import OptimizationDynamics.Dynamics.OnlineLearning.FTRL
public import OptimizationDynamics.Geometry.Simplex.Entropy
import OptimizationDynamics.Meta.Provenance

/-!
# Exponential weights as entropy mirror descent and FTRL

The negative entropy has softmax as its choice map and relative entropy as its
Bregman divergence at positive simplex centers. The gradient of entropy at a
softmax differs from the score by a constant vector, which disappears when
paired with a feasible displacement.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι]

/-- The linear functional represented by a finite coordinate vector. -/
noncomputable def simplexPairing (g : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  ∑ i, g i • ContinuousLinearMap.proj i

theorem simplexPairing_apply (g x : ι → ℝ) : simplexPairing g x = ∑ i, g i * x i := by
  simp [simplexPairing]

/-- The ambient differential of negative entropy on the positive simplex. -/
noncomputable def entropyGradient (x : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  simplexPairing (fun i ↦ Real.log (x i) + 1)

theorem hasFDerivAt_negEntropy_entropyGradient {x : ι → ℝ} (hx : x ∈ positiveSimplex ι) :
    HasFDerivAt negEntropy (entropyGradient x) x := hasFDerivAt_negEntropy hx

private theorem entropy_remainder {u x : ι → ℝ} (hu : u ∈ simplex ι)
    (hx : x ∈ positiveSimplex ι) :
    negEntropy u - negEntropy x - entropyGradient x (u - x) = relativeEntropy u x := by
  rw [entropyGradient, simplexPairing_apply, negEntropy, negEntropy, relativeEntropy,
    ← sum_sub_distrib, ← sum_sub_distrib]
  calc
    _ = ∑ i, (u i * (Real.log (u i) - Real.log (x i)) - (u i - x i)) :=
      sum_congr rfl fun i _ ↦ by rw [Pi.sub_apply]; ring
    _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, hu.2, hx.2, sub_self, sub_zero]

/-- Negative entropy, with the whole simplex feasible and its positive part as center domain. -/
noncomputable def entropyRegularizerOn (ι : Type*) [Fintype ι] :
    BregmanRegularizerOn (ι → ℝ) (simplex ι) (positiveSimplex ι) where
  potential := negEntropy
  gradient := entropyGradient
  divergence_nonneg' {u} hu {x} hx := by
    rw [entropy_remainder hu hx]
    exact relativeEntropy_nonneg_of_mem hu hx

/-- The Bregman divergence of negative entropy on the simplex is relative entropy. -/
theorem entropyRegularizerOn_divergence {u x : ι → ℝ} (hu : u ∈ simplex ι)
    (hx : x ∈ positiveSimplex ι) :
    (entropyRegularizerOn ι).divergence u x = relativeEntropy u x := entropy_remainder hu hx

variable [DecidableEq ι]

/-- Recover the coefficients of a dual vector by evaluating it on the coordinate vectors. -/
noncomputable def simplexScore : StrongDual ℝ (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)))

theorem simplexScore_apply (y : StrongDual ℝ (ι → ℝ)) (i : ι) :
    simplexScore y i = y (Pi.single i 1) := rfl

/-- The finite-dimensional coordinate pairing evaluates any dual vector. -/
theorem dual_apply_eq_sum_simplexScore (y : StrongDual ℝ (ι → ℝ)) (u : ι → ℝ) :
    y u = ∑ i, simplexScore y i * u i := by
  have hu : ∑ i, (u i) • (Pi.single i (1 : ℝ) : ι → ℝ) = u := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, ite_true]
  conv_lhs => rw [← hu, map_sum]
  simp only [map_smul, smul_eq_mul, simplexScore_apply, mul_comm]

@[simp]
theorem simplexScore_simplexPairing (y : ι → ℝ) : simplexScore (simplexPairing y) = y := by
  ext i
  rw [simplexScore_apply, simplexPairing_apply]
  simp [Pi.single_apply, mul_ite]

variable [Nonempty ι]

/-- The negative-entropy mirror map is precisely softmax in the dual coordinates. -/
noncomputable def entropyMirrorMap (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    MirrorMapOn (ι → ℝ) (simplex ι) where
  regularizer := negEntropy
  choice y := softmax (simplexScore y)
  choice_mem y := softmax_mem_simplex (simplexScore y)
  le_choice y u hu := by
    have h := sum_mul_sub_negEntropy_le_logSumExp hu (simplexScore y)
    rw [logSumExp_eq_sum_softmax_mul_sub_negEntropy] at h
    simpa only [dual_apply_eq_sum_simplexScore, mul_comm] using h

theorem entropyMirrorMap_choice (y : StrongDual ℝ (ι → ℝ)) :
    (entropyMirrorMap ι).choice y = softmax (simplexScore y) := rfl

/-- The conjugate restricted to the simplex is the log-partition function. -/
theorem entropyMirrorMap_conjugate (y : StrongDual ℝ (ι → ℝ)) :
    (entropyMirrorMap ι).conjugate y = logSumExp (simplexScore y) := by
  simp only [MirrorMapOn.conjugate, entropyMirrorMap, dual_apply_eq_sum_simplexScore]
  rw [logSumExp_eq_sum_softmax_mul_sub_negEntropy]
  simp only [mul_comm]

theorem entropyMirrorMap_fenchelCoupling {u : ι → ℝ} (hu : u ∈ simplex ι)
    (y : StrongDual ℝ (ι → ℝ)) :
    (entropyMirrorMap ι).fenchelCoupling u y =
      relativeEntropy u ((entropyMirrorMap ι).choice y) := by
  unfold MirrorMapOn.fenchelCoupling
  rw [entropyMirrorMap_conjugate, entropyMirrorMap_choice, relativeEntropy_softmax hu.2,
    dual_apply_eq_sum_simplexScore]
  change negEntropy u + _ - _ = _
  simp only [mul_comm]
  ring

theorem entropyMirrorMap_isStrict : (entropyMirrorMap ι).IsStrict := by
  intro y u hu heq
  have hzero : (entropyMirrorMap ι).fenchelCoupling u y = 0 := by
    unfold MirrorMapOn.fenchelCoupling
    linarith only [heq]
  rw [entropyMirrorMap_fenchelCoupling hu] at hzero
  have hq := softmax_mem_positiveSimplex (simplexScore y)
  exact (relativeEntropy_eq_zero_iff hu.1 hq.1 (hu.2.trans hq.2.symm)).mp hzero

/-- Differentiating the log-partition conjugate gives the softmax choice map. -/
theorem entropyMirrorMap_hasConjugateGradient : (entropyMirrorMap ι).HasConjugateGradient := by
  intro y
  have hd := (hasFDerivAt_logSumExp (simplexScore y)).comp y simplexScore.hasFDerivAt
  rw [show (entropyMirrorMap ι).conjugate = logSumExp ∘ simplexScore by
    funext a; exact entropyMirrorMap_conjugate a]
  convert hd using 1
  ext a
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, entropyMirrorMap_choice,
    dual_apply_eq_sum_simplexScore, mul_comm]

/-- On the simplex, the score and the gradient at its softmax give the same pairing on every
    feasible direction from the softmax. -/
theorem entropyGradient_choice_pairing (y : StrongDual ℝ (ι → ℝ))
    {u : ι → ℝ} (hu : u ∈ simplex ι) :
    let x := (entropyMirrorMap ι).choice y
    entropyGradient x (u - x) = y (u - x) := by
  let x := softmax (simplexScore y)
  change entropyGradient x (u - x) = y (u - x)
  rw [entropyGradient, simplexPairing_apply, dual_apply_eq_sum_simplexScore, ← sub_eq_zero,
    ← sum_sub_distrib]
  simp only [Pi.sub_apply, ← sub_mul]
  exact sum_mul_sub_eq_zero_of_forall_eq
    (fun i ↦ show Real.log (x i) + 1 - simplexScore y i = 1 - logSumExp (simplexScore y) by
      rw [log_softmax]; ring) (hu.2.trans (sum_softmax _).symm)

/-- Proximal mirror step given by the entropy regularizer and its exact Gibbs minimizer. -/
noncomputable def entropyProxOracle (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ProxOracleOn (ι → ℝ) where
  feasible := simplex ι
  domain := positiveSimplex ι
  domain_subset := positiveSimplex_subset_simplex
  regularizer := entropyRegularizerOn ι
  prox x d := (entropyMirrorMap ι).choice (entropyGradient x - d)
  prox_mem {x} _ d := softmax_mem_positiveSimplex _
  prox_le {x} hx d {u} hu := by
    let q := (entropyMirrorMap ι).choice (entropyGradient x - d)
    have h := (entropyMirrorMap ι).le_choice (entropyGradient x - d) u hu
    change d q + (entropyRegularizerOn ι).divergence q x ≤
      d u + (entropyRegularizerOn ι).divergence u x
    change (entropyGradient x - d) u - negEntropy u ≤ (entropyGradient x - d) q - negEntropy q at h
    simp only [sub_apply] at h
    simp only [BregmanRegularizerOn.divergence, entropyRegularizerOn, map_sub]
    linarith only [h]

/-- The entropy prox step multiplies each coordinate by an exponential and normalizes.
    This is the exponentiated-gradient update of [kivinen1997] for linear loss. -/
@[main_result, cite kivinen1997 "Exponentiated gradient update" (relation := specializes)]
theorem entropyProxOracle_prox_apply {x : ι → ℝ} (hx : x ∈ positiveSimplex ι)
    (d : StrongDual ℝ (ι → ℝ)) (i : ι) :
    (entropyProxOracle ι).prox x d i =
      x i * Real.exp (-simplexScore d i) / ∑ j, x j * Real.exp (-simplexScore d j) := by
  have hscore : simplexScore (entropyGradient x - d) =
      (fun i ↦ (Real.log (x i) - simplexScore d i) + 1) := by
    rw [map_sub, entropyGradient, simplexScore_simplexPairing]
    ext j
    simp only [Pi.sub_apply]
    ring
  change softmax (simplexScore (entropyGradient x - d)) i = _
  rw [hscore, softmax_add_const, softmax_apply]
  simp only [sub_eq_add_neg, Real.exp_add, Real.exp_log (hx.1 _)]

/-- On the positive simplex, an entropy mirror-descent step with the scaled loss covector
`η • simplexPairing ℓ` is exactly the normalized exponentiated-gradient step of [kivinen1997]. -/
theorem entropyMirrorDescentStep_eq_exponentiatedGradientStep {x : ι → ℝ}
    (hx : x ∈ positiveSimplex ι) (η : ℝ) (ℓ : ι → ℝ) :
    (entropyProxOracle ι).prox x (η • simplexPairing ℓ) =
      OnlineLearning.exponentiatedGradientStep η ℓ x := by
  funext i
  simp only [entropyProxOracle_prox_apply hx, OnlineLearning.exponentiatedGradientStep,
    OnlineLearning.hedgeStep, map_smul, simplexScore_simplexPairing, Pi.smul_apply, smul_eq_mul,
    neg_mul]

/-- Hedge from [freund1997] is linearized FTRL with negative entropy and zero initial score. -/
@[main_result, cite freund1997 "Hedge update, equal initial weights" (relation := specializes)]
theorem hedge_eq_entropyFTRL (η : ℝ) (ℓ : ℕ → ι → ℝ) (n : ℕ) :
    hedge η ℓ n = linearizedFTRL (entropyMirrorMap ι) 0 (fun k ↦ η • simplexPairing (ℓ k)) n := by
  unfold linearizedFTRL
  rw [entropyMirrorMap_choice]
  have heq : simplexScore (dualAveragingScore 0 (fun k ↦ η • simplexPairing (ℓ k)) n) =
      (fun i ↦ -η * ∑ k ∈ range n, ℓ k i) := by
    simp only [dualAveragingScore, zero_sub, map_neg, map_sum, map_smul,
      simplexScore_simplexPairing]
    ext i
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum, neg_mul]
  rw [heq]
  rfl

/-- Hedge and Bregman mirror descent with the entropy prox oracle have the same iterates.
    This is the update of [kivinen1997] with uniform initial weights. -/
@[main_result, cite kivinen1997 "Exponentiated gradient update" (relation := specializes)]
theorem hedge_eq_entropyMirrorDescent (η : ℝ) (ℓ : ℕ → ι → ℝ) (n : ℕ) :
    hedge η ℓ n = mirrorDescentOn (entropyProxOracle ι)
      (fun k _ ↦ η • simplexPairing (ℓ k)) (fun _ ↦ 1) (simplexBarycenter ι) n := by
  have h₀ : (entropyMirrorMap ι).choice 0 = simplexBarycenter ι := by
    rw [entropyMirrorMap_choice, map_zero]
    exact softmax_const 0
  rw [← h₀, hedge_eq_entropyFTRL]
  exact (mirrorDescent_eq_ftrl (P := entropyProxOracle ι)
    (entropyMirrorMap ι) (fun _ _ ↦ rfl)
    entropyMirrorMap_isStrict 0 _ (fun y ↦ softmax_mem_positiveSimplex (simplexScore y))
    (fun y _ hu ↦ entropyGradient_choice_pairing y hu) n).symm

@[deprecated (since := "2026-12-13")]
alias hedge_eq_linearizedFTRL_entropy := hedge_eq_entropyFTRL

@[deprecated (since := "2026-12-13")]
alias hedge_eq_mirrorDescentOn_entropy := hedge_eq_entropyMirrorDescent

alias exponentiatedGradient_update_formula := entropyProxOracle_prox_apply

end OptimizationDynamics
