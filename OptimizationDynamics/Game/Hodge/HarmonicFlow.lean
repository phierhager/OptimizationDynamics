/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.Entropy
public import OptimizationDynamics.Game.MixedExtension
import OptimizationDynamics.Meta.Provenance

/-!
# Conservation for weighted harmonic games

The weights of a finite harmonic game can be written as a mass per
population times a probability vector over its actions. Averaging the
pure-profile harmonic identity under independent mixed play gives the
zero-dissipation identity for the same weights and comparator. For
entropic reinforcement this conserves their weighted relative entropy.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {ℓ : ι → (∀ j, A j) → ℝ} {m : ι → ℝ} {q : ∀ i, A i → ℝ}

/-- The weighted harmonic identity on pure profiles, in the normalization of
[legacci2024], with action weights m(i) q(i,a). Uniform action weights give
the harmonic identity of [candogan2011]. -/
def IsHarmonicFor (ℓ : ι → (∀ j, A j) → ℝ) (m : ι → ℝ) (q : ∀ i, A i → ℝ) : Prop :=
  ∀ a : (∀ j, A j),
    (∑ i, m i * (ℓ i a - ∑ b, q i b * ℓ i (deviate a i b))) = 0

private theorem sum_profile_deviate_eq_lossVector {x : ∀ i, A i → ℝ} (i : ι)
    (hx : x i ∈ simplex (A i)) (b : A i) :
    (∑ a, (∏ j, x j (a j)) * ℓ i (deviate a i b)) = lossVector ℓ i x b := by
  rw [lossVector_eq_sum, sum_prod_mul_eq_sum_mul _ i]
  simp only [deviate_piSplitAt_symm, ← sum_mul, hx.2, one_mul]

/-- The pure-profile harmonic condition gives zero total weighted dissipation
against the action distributions q under independent mixed play. -/
theorem IsHarmonicFor.sum_pairing_eq_zero (h : IsHarmonicFor ℓ m q)
    {x : ∀ i, A i → ℝ} (hx : ∀ i, x i ∈ simplex (A i)) :
    (∑ i, m i * simplexPairing (lossVector ℓ i x) (x i - q i)) = 0 := by
  let P := fun a : (∀ j, A j) ↦ ∏ j, x j (a j)
  have heq (i : ι) : simplexPairing (lossVector ℓ i x) (x i - q i) =
      expectedLoss ℓ i x - ∑ b, q i b * lossVector ℓ i x b := by
    rw [simplexPairing_apply, expectedLoss_eq_sum_mul_lossVector]
    simp only [Pi.sub_apply, mul_comm (lossVector ℓ i x _), sub_mul, sum_sub_distrib]
  have hdev (i : ι) : (∑ b, q i b * lossVector ℓ i x b) =
      ∑ a, P a * ∑ b, q i b * ℓ i (deviate a i b) := by
    simp only [← sum_profile_deviate_eq_lossVector i (hx i), P, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  calc
    _ = ∑ i, ∑ a, P a * (m i * (ℓ i a - ∑ b, q i b * ℓ i (deviate a i b))) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [heq i, expectedLoss, hdev i]
      change m i * ((∑ a, P a * ℓ i a) - ∑ a, P a * ∑ b, q i b * ℓ i (deviate a i b)) = _
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a, P a * (∑ i, m i * (ℓ i a - ∑ b, q i b * ℓ i (deviate a i b))) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = 0 := sum_eq_zero fun a _ ↦ by rw [h a, mul_zero]

variable [∀ i, Nonempty (A i)]

/-- The mixed profile played by the population score paths under the entropy mirror map. -/
noncomputable def entropicProfile (y : (i : ι) → ℝ → StrongDual ℝ (A i → ℝ))
    (t : ℝ) : ∀ i, A i → ℝ := fun i ↦ (entropyMirrorMap (A i)).choice (y i t)

/-- Weighted relative entropy from the harmonic reference distribution is
conserved along the discrete-strategy game’s continuous-time entropic
reinforcement dynamics. This is the entropy specialization of the
Fenchel-coupling conservation in [legacci2024]. -/
@[main_result, cite legacci2024 "Conserved quantity for continuous-time FTRL in harmonic games"
  (relation := specializes)]
theorem IsHarmonicFor.relativeEntropy_conserved (h : IsHarmonicFor ℓ m q)
    (hq : ∀ i, q i ∈ simplex (A i)) {y : (i : ι) → ℝ → StrongDual ℝ (A i → ℝ)}
    (hy : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i)
      (-simplexPairing (lossVector ℓ i (entropicProfile y t))) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, m i * relativeEntropy (q i) (entropicProfile y t i)) =
      ∑ i, m i * relativeEntropy (q i) (entropicProfile y 0 i) := by
  let E := fun s ↦ ∑ i, m i * relativeEntropy (q i) (entropicProfile y s i)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt E 0 (Ici 0) s := by
    have hc (i : ι) : HasDerivWithinAt
        (fun τ ↦ m i * relativeEntropy (q i) (entropicProfile y τ i))
        (-(m i * simplexPairing (lossVector ℓ i (entropicProfile y s))
          (entropicProfile y s i - q i))) (Ici 0) s := by
      have hh := (entropyMirrorMap (A i)).hasDerivWithinAt_fenchelCoupling
        entropyMirrorMap_hasConjugateGradient (q i) (hy i s hs)
      simpa only [entropyMirrorMap_fenchelCoupling (hq i), neg_apply, mul_neg, entropicProfile]
        using hh.const_mul (m i)
    have hsum : (∑ i, -(m i * simplexPairing (lossVector ℓ i (entropicProfile y s))
        (entropicProfile y s i - q i))) = 0 := by
      have hmem (i : ι) : entropicProfile y s i ∈ simplex (A i) :=
        (entropyMirrorMap (A i)).choice_mem (y i s)
      rw [sum_neg_distrib, h.sum_pairing_eq_zero hmem, neg_zero]
    simpa only [hsum] using HasDerivWithinAt.fun_sum (u := univ) (fun i _ ↦ hc i)
  have hc : ContinuousOn E (Icc 0 t) := fun s hs ↦
    (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  exact constant_of_has_deriv_right_zero hc
    (fun s hs ↦ (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.IsHarmonicFor.sum_relativeEntropy_eq_initial :=
  Game.IsHarmonicFor.relativeEntropy_conserved

end OptimizationDynamics
