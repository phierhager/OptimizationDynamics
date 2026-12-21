/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.Irreducible
public import Mathlib.Probability.Kernel.Invariance
import OptimizationDynamics.Meta.Provenance

/-!
# General-state irreducibility, small and petite sets, `d`-cycles, and aperiodicity

For an arbitrary Markov kernel `K : Kernel S S` on a measurable space `(S, 𝒮)` (with no
topology, separability, compactness, or countably generated σ-algebra assumed), this module
formalizes the core structural theory of [meyntweedie2009], Chapters 4–5:

* **Positive-time irreducibility and resolvent characterization**: `Kernel.IsPosIrreducible`,
  connecting positive-step reachability to Mathlib's `Kernel.IsIrreducible` and to strict
  positivity of the geometric resolvent kernel `∑' n, θ ^ n * (K ^ n) x A`.
* **Maximal irreducibility measure**: `Kernel.maximalIrreducibilityMeasure φ K`, proving that
  it is a probability measure (when `φ` is), satisfies `φ ≪ ψ`, makes `K` `ψ`-irreducible,
  dominates every other irreducibility measure `μ ≪ ψ`, and satisfies `ψ ≪ π` for every
  nonzero invariant measure `π`.
* **Absorbing sets**: `Kernel.IsAbsorbing`, closure under kernel powers, and `φ Aᶜ = 0` for
  nonempty absorbing sets under `φ`-irreducibility.
* **Small and petite sets**: `Kernel.IsSmallSet` and `Kernel.IsPetiteSet`, pullback closure,
  every small set is petite, self-minorization additive closure, and induced irreducibility.
* **Strict `d`-cycles and period calculus**: `Kernel.IsDCycle`, power cycling, divisor
  reduction, and elimination of nontrivial cycles by a `(1, α, ν)`-small set with `ν C > 0`.
* **Return-time semigroup, `setGcd`, and aperiodicity**: Schur's lemma for positive additive
  subsemigroups of `ℕ`, the exact equivalence between `gcd(E) = 1`, eventual membership, and
  consecutive returns, and its application to `Kernel.returnTimeSet K C ν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-! ### Helper lemmas for ENNReal series and kernel powers -/

private lemma ennr_tsum_pos_iff {f : ℕ → ℝ≥0∞} : (0 < ∑' n, f n) ↔ ∃ n, 0 < f n := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hz : ∑' n, f n = 0 := ENNReal.tsum_eq_zero.mpr fun n ↦ le_antisymm (hnone n) zero_le
    exact h.ne' hz
  · rintro ⟨n, hn⟩
    exact hn.trans_le (ENNReal.le_tsum n)

/-- Every power of a Markov kernel is a Markov kernel. -/
instance instIsMarkovKernelPow (K : Kernel S S) [IsMarkovKernel K] :
    ∀ n : ℕ, IsMarkovKernel (K ^ n)
  | 0 => show IsMarkovKernel (Kernel.id) from inferInstance
  | n + 1 => by
    have := instIsMarkovKernelPow K n
    change IsMarkovKernel ((K ^ n) ∘ₖ K)
    infer_instance

/-- `(K ^ 0) x = Measure.dirac x`. -/
theorem pow_zero_apply (K : Kernel S S) (x : S) : (K ^ 0) x = Measure.dirac x := by
  rw [pow_zero]
  change Kernel.id x = Measure.dirac x
  exact Kernel.id_apply x

/-- Pushing a measure along `K ^ n` preserves invariance of `K`. -/
theorem Invariant.pow {K : Kernel S S} {π : Measure S} (hπ : K.Invariant π) (n : ℕ) :
    (K ^ n).Invariant π := by
  induction n with
  | zero =>
    rw [Invariant, pow_zero]
    change (Kernel.id ∘ₘ π) = π
    exact Measure.id_comp
  | succ n ih =>
    rw [Invariant, pow_succ]
    change ((K ^ n) ∘ₖ K) ∘ₘ π = π
    rw [← Measure.comp_assoc, hπ.def, ih.def]

/-- `K ^ n` applied to `x` equals iterating `K ∘ₘ ·` on `dirac x`. -/
theorem pow_apply_eq_iterate_comp (K : Kernel S S) (n : ℕ) (x : S) :
    (K ^ n) x = (fun μ : Measure S ↦ K ∘ₘ μ)^[n] (Measure.dirac x) := by
  induction n generalizing x with
  | zero => exact pow_zero_apply K x
  | succ n ih =>
    rw [pow_succ', iterate_succ_apply']
    change (K ∘ₖ (K ^ n)) x = K ∘ₘ ((fun μ ↦ K ∘ₘ μ)^[n] (Measure.dirac x))
    rw [comp_apply, ih]

/-! ### Positive-time irreducibility and geometric resolvent -/

/-- Strictly positive-time `φ`-irreducibility: every `φ`-positive measurable set is reached
from every state in some positive number of steps `n ≥ 1`. -/
def IsPosIrreducible (φ : Measure S) (K : Kernel S S) : Prop :=
  ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < φ A → ∀ x : S, ∃ n : ℕ, 0 < n ∧ 0 < (K ^ n) x A

/-- Positive-time irreducibility implies Mathlib's `Kernel.IsIrreducible`. -/
theorem IsPosIrreducible.isIrreducible {φ : Measure S} {K : Kernel S S}
    (h : IsPosIrreducible φ K) : Kernel.IsIrreducible φ K where
  irreducible _A hA hφA x :=
    let ⟨n, _, hn⟩ := h hA hφA x
    ⟨n, hn⟩

/-- The geometric resolvent kernel series `∑' n, θ ^ n * (K ^ n) x A`. -/
noncomputable def resolventEval (K : Kernel S S) (θ : ℝ≥0∞) (x : S) (A : Set S) : ℝ≥0∞ :=
  ∑' n : ℕ, θ ^ n * (K ^ n) x A

/-- The strictly positive-time geometric resolvent series
`∑' n, θ ^ (n + 1) * (K ^ (n + 1)) x A`. -/
noncomputable def posResolventEval (K : Kernel S S) (θ : ℝ≥0∞) (x : S) (A : Set S) : ℝ≥0∞ :=
  ∑' n : ℕ, θ ^ (n + 1) * (K ^ (n + 1)) x A

/-- `Kernel.IsIrreducible` is equivalent to strict positivity of the geometric resolvent for any
`θ ∈ (0, ∞)`. -/
theorem isIrreducible_iff_resolvent_pos {φ : Measure S} {K : Kernel S S}
    {θ : ℝ≥0∞} (hθ0 : 0 < θ) :
    Kernel.IsIrreducible φ K ↔
      ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < φ A → ∀ x : S, 0 < resolventEval K θ x A := by
  rw [Kernel.isIrreducible_iff]
  constructor
  · intro h A hA hφA x
    obtain ⟨n, hn⟩ := h hA hφA x
    rw [resolventEval, ennr_tsum_pos_iff]
    exact ⟨n, ENNReal.mul_pos (ENNReal.pow_pos hθ0 n).ne' hn.ne'⟩
  · intro h A hA hφA x
    have hpos := h hA hφA x
    rw [resolventEval, ennr_tsum_pos_iff] at hpos
    obtain ⟨n, hn⟩ := hpos
    exact ⟨n, pos_iff_ne_zero.mpr fun hz ↦ by simp [hz] at hn⟩

/-- `IsPosIrreducible` is equivalent to strict positivity of the strictly positive-time
geometric resolvent for any `θ ∈ (0, ∞)`. -/
theorem isPosIrreducible_iff_posResolvent_pos {φ : Measure S} {K : Kernel S S}
    {θ : ℝ≥0∞} (hθ0 : 0 < θ) :
    IsPosIrreducible φ K ↔
      ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < φ A → ∀ x : S, 0 < posResolventEval K θ x A := by
  constructor
  · intro h A hA hφA x
    obtain ⟨n, hn, hpos⟩ := h hA hφA x
    rw [posResolventEval, ennr_tsum_pos_iff]
    refine ⟨n - 1, ?_⟩
    have heq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [heq]
    exact ENNReal.mul_pos (ENNReal.pow_pos hθ0 n).ne' hpos.ne'
  · intro h A hA hφA x
    have hpos := h hA hφA x
    rw [posResolventEval, ennr_tsum_pos_iff] at hpos
    obtain ⟨n, hn⟩ := hpos
    exact ⟨n + 1, Nat.succ_pos n, pos_iff_ne_zero.mpr fun hz ↦ by simp [hz] at hn⟩

/-! ### Maximal irreducibility measure -/

/-- The standard weighted occupation measure `ψ = ∑' n, 2^{-(n+1)} (K ^ n ∘ₘ φ)`.
Under `φ`-irreducibility (with `φ ≠ 0`), this is a maximal irreducibility measure in the sense
of [meyntweedie2009], Proposition 4.2.2. -/
noncomputable def maximalIrreducibilityMeasure (φ : Measure S) (K : Kernel S S) : Measure S :=
  Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • ((K ^ n) ∘ₘ φ))

/-- If `φ` is a probability measure and `K` is a Markov kernel, the maximal irreducibility
measure is a probability measure. -/
instance isProbabilityMeasure_maximalIrreducibilityMeasure
    (φ : Measure S) [IsProbabilityMeasure φ] (K : Kernel S S) [IsMarkovKernel K] :
    IsProbabilityMeasure (maximalIrreducibilityMeasure φ K) := by
  constructor
  rw [maximalIrreducibilityMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (n : ℕ) :
      (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • ((K ^ n) ∘ₘ φ)) univ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
    simp [ENNReal.inv_pow]
  simp_rw [hterm]
  have hsum : ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) =
      (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
    simp_rw [pow_succ']
    exact ENNReal.tsum_mul_left
  rw [hsum, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.add_sub_cancel_right (a := (2 : ℝ≥0∞)⁻¹) (b := 2⁻¹) (by simp)]
    simp [ENNReal.inv_two_add_inv_two]
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- The seed measure `φ` is absolutely continuous with respect to
`maximalIrreducibilityMeasure φ K`. -/
theorem absolutelyContinuous_maximalIrreducibilityMeasure (φ : Measure S) (K : Kernel S S) :
    φ ≪ maximalIrreducibilityMeasure φ K := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hψA ↦ ?_
  have h0 : (((2 : ℝ≥0∞) ^ (0 + 1))⁻¹ • (((Kernel.id : Kernel S S) ∘ₘ φ))) A = 0 := by
    have hle : (((2 : ℝ≥0∞) ^ (0 + 1))⁻¹ • ((K ^ 0 : Kernel S S) ∘ₘ φ)) A ≤
        maximalIrreducibilityMeasure φ K A := by
      rw [maximalIrreducibilityMeasure, Measure.sum_apply _ hA]
      exact ENNReal.le_tsum (f := fun n : ℕ ↦ (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • ((K ^ n) ∘ₘ φ)) A) 0
    have hle' : (((2 : ℝ≥0∞) ^ (0 + 1))⁻¹ • (((Kernel.id : Kernel S S) ∘ₘ φ))) A ≤
        maximalIrreducibilityMeasure φ K A := by
      simpa [pow_zero, show (1 : Kernel S S) = Kernel.id from rfl] using hle
    exact le_antisymm (hle'.trans_eq hψA) zero_le
  have hid : (Kernel.id : Kernel S S) ∘ₘ φ = φ := Measure.id_comp
  simp only [hid, Measure.smul_apply, smul_eq_mul, zero_add, pow_one] at h0
  rcases mul_eq_zero.mp h0 with hc | hφ
  · simp at hc
  · exact hφ

/-- If `K` is `φ`-irreducible, then `K` is also irreducible with respect to
`maximalIrreducibilityMeasure φ K`. -/
theorem isIrreducible_maximalIrreducibilityMeasure {φ : Measure S} {K : Kernel S S}
    (hI : Kernel.IsIrreducible φ K) :
    Kernel.IsIrreducible (maximalIrreducibilityMeasure φ K) K where
  irreducible A hA hψA x := by
    rw [maximalIrreducibilityMeasure, Measure.sum_apply _ hA, gt_iff_lt, ennr_tsum_pos_iff] at hψA
    obtain ⟨m, hm⟩ := hψA
    simp only [Measure.smul_apply, smul_eq_mul] at hm
    have hcomp : 0 < ((K ^ m) ∘ₘ φ) A :=
      pos_iff_ne_zero.mpr fun hz ↦ by simp [hz] at hm
    rw [Measure.bind_apply hA (K ^ m).aemeasurable] at hcomp
    have hB_meas : MeasurableSet {y : S | 0 < (K ^ m) y A} :=
      measurableSet_lt measurable_const (Kernel.measurable_coe (K ^ m) hA)
    have hφB : 0 < φ {y : S | 0 < (K ^ m) y A} := by
      by_contra hle
      have h0 : φ {y : S | 0 < (K ^ m) y A} = 0 := le_antisymm (not_lt.mp hle) zero_le
      have hae : ∀ᵐ y ∂φ, (K ^ m) y A = 0 := by
        rw [ae_iff]
        have heq : {y : S | ¬(K ^ m) y A = 0} = {y : S | 0 < (K ^ m) y A} := by
          ext y
          simp [pos_iff_ne_zero]
        rw [heq]
        exact h0
      exact hcomp.ne' ((lintegral_eq_zero_iff (Kernel.measurable_coe (K ^ m) hA)).mpr hae)
    obtain ⟨n, hn⟩ := hI.irreducible hB_meas hφB x
    refine ⟨n + m, ?_⟩
    rw [Kernel.pow_add_apply_eq_lintegral K n m x hA]
    have hsub : {y : S | 0 < (K ^ m) y A} =
        ⋃ k : ℕ, {y : S | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K ^ m) y A} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hy.ne'
        exact ⟨k, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)).trans hk.le⟩
      · rintro ⟨k, hk⟩
        exact (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).trans_le hk
    have hmeas_k (k : ℕ) : MeasurableSet {y : S | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K ^ m) y A} :=
      measurableSet_le measurable_const (Kernel.measurable_coe (K ^ m) hA)
    rw [hsub] at hn
    have hex_k : ∃ k : ℕ, 0 < (K ^ n) x {y | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K ^ m) y A} := by
      by_contra hnone
      push Not at hnone
      have h0 : (K ^ n) x (⋃ k : ℕ, {y | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K ^ m) y A}) = 0 :=
        measure_iUnion_null fun k ↦ le_antisymm (hnone k) zero_le
      exact hn.ne' h0
    obtain ⟨k, hk⟩ := hex_k
    have hle : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        (K ^ n) x {y | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K ^ m) y A} ≤
        ∫⁻ y, (K ^ m) y A ∂(K ^ n) x := by
      rw [← MeasureTheory.setLIntegral_const]
      calc ∫⁻ _ in {y | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K ^ m) y A},
              ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ∂(K ^ n) x
          ≤ ∫⁻ y in {y | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K ^ m) y A}, (K ^ m) y A ∂(K ^ n) x :=
            setLIntegral_mono' (hmeas_k k) fun _ hy ↦ hy
        _ ≤ ∫⁻ y, (K ^ m) y A ∂(K ^ n) x := setLIntegral_le_lintegral _ _
    exact (ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne' hk.ne').trans_le hle

/-- **Maximality of the irreducibility measure** ([meyntweedie2009], Proposition 4.2.2).
If `φ ≠ 0` and `K` is `φ`-irreducible, then every measure `μ` for which `K` is `μ`-irreducible
is absolutely continuous with respect to `maximalIrreducibilityMeasure φ K`. -/
@[main_result, cite meyntweedie2009 "Proposition 4.2.2" (relation := generalizes)]
theorem isIrreducible_maximality {φ μ : Measure S} {K : Kernel S S}
    (hφ0 : φ ≠ 0) (_hIφ : Kernel.IsIrreducible φ K) (hIμ : Kernel.IsIrreducible μ K) :
    μ ≪ maximalIrreducibilityMeasure φ K := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hψA ↦ ?_
  by_contra hμA
  have hμpos : 0 < μ A := pos_iff_ne_zero.mpr hμA
  have hterm (n : ℕ) : ((K ^ n) ∘ₘ φ) A = 0 := by
    have hle : (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • ((K ^ n) ∘ₘ φ)) A ≤
        maximalIrreducibilityMeasure φ K A := by
      rw [maximalIrreducibilityMeasure, Measure.sum_apply _ hA]
      exact ENNReal.le_tsum (f := fun i : ℕ ↦ (((2 : ℝ≥0∞) ^ (i + 1))⁻¹ • ((K ^ i) ∘ₘ φ)) A) n
    have h0 : (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • ((K ^ n) ∘ₘ φ)) A = 0 :=
      le_antisymm (hle.trans_eq hψA) zero_le
    simp only [Measure.smul_apply, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with hc | hz
    · simp at hc
    · exact hz
  have hae (n : ℕ) : ∀ᵐ x ∂φ, (K ^ n) x A = 0 := by
    have h := hterm n
    rw [Measure.bind_apply hA (K ^ n).aemeasurable] at h
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe (K ^ n) hA)).mp h
  have hae_all : ∀ᵐ x ∂φ, ∀ n : ℕ, (K ^ n) x A = 0 := ae_all_iff.mpr hae
  have hne : ∃ x : S, ∀ n : ℕ, (K ^ n) x A = 0 := by
    by_contra hnone
    push Not at hnone
    have : φ univ = 0 := by
      have hsub : (univ : Set S) ⊆ {x | ¬ ∀ n : ℕ, (K ^ n) x A = 0} := by
        intro x _ hall
        obtain ⟨n, hn⟩ := hnone x
        exact hn (hall n)
      exact le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp hae_all)) zero_le
    exact hφ0 (Measure.measure_univ_eq_zero.mp this)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn⟩ := hIμ.irreducible hA hμpos x
  exact hn.ne' (hx n)

/-- Every irreducibility measure is absolutely continuous with respect to every nonzero invariant
measure of `K`. -/
theorem absolutelyContinuous_invariant_of_isIrreducible {φ π : Measure S} {K : Kernel S S}
    (hI : Kernel.IsIrreducible φ K) (hπ : K.Invariant π) (hπ0 : π ≠ 0) :
    φ ≪ π := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_
  by_contra hφA
  have hφpos : 0 < φ A := pos_iff_ne_zero.mpr hφA
  have hae (n : ℕ) : ∀ᵐ x ∂π, (K ^ n) x A = 0 := by
    have h0 : ((K ^ n) ∘ₘ π) A = 0 := by rw [(hπ.pow n).def, hπA]
    rw [Measure.bind_apply hA (K ^ n).aemeasurable] at h0
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe (K ^ n) hA)).mp h0
  have hae_all : ∀ᵐ x ∂π, ∀ n : ℕ, (K ^ n) x A = 0 := ae_all_iff.mpr hae
  have hne : ∃ x : S, ∀ n : ℕ, (K ^ n) x A = 0 := by
    by_contra hnone
    push Not at hnone
    have : π univ = 0 := by
      have hsub : (univ : Set S) ⊆ {x | ¬ ∀ n : ℕ, (K ^ n) x A = 0} := by
        intro x _ hall
        obtain ⟨n, hn⟩ := hnone x
        exact hn (hall n)
      exact le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp hae_all)) zero_le
    exact hπ0 (Measure.measure_univ_eq_zero.mp this)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn⟩ := hI.irreducible hA hφpos x
  exact hn.ne' (hx n)

/-- The maximal irreducibility measure is absolutely continuous with respect to every nonzero
invariant measure of `K`. -/
theorem maximalIrreducibilityMeasure_absolutelyContinuous_invariant
    {φ π : Measure S} {K : Kernel S S}
    (hI : Kernel.IsIrreducible φ K) (hπ : K.Invariant π) (hπ0 : π ≠ 0) :
    maximalIrreducibilityMeasure φ K ≪ π := by
  have hφπ := absolutelyContinuous_invariant_of_isIrreducible hI hπ hπ0
  refine Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_
  rw [maximalIrreducibilityMeasure, Measure.sum_apply _ hA]
  refine ENNReal.tsum_eq_zero.mpr fun n ↦ ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  have h0 : ((K ^ n) ∘ₘ φ) A = 0 := by
    have hB0 : ((K ^ n) ∘ₘ π) A = 0 := by rw [(hπ.pow n).def, hπA]
    rw [Measure.bind_apply hA (K ^ n).aemeasurable] at hB0 ⊢
    have hae := (lintegral_eq_zero_iff (Kernel.measurable_coe (K ^ n) hA)).mp hB0
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe (K ^ n) hA)).mpr (hφπ.ae_le hae)
  simp [h0]

/-! ### Absorbing sets -/

/-- A measurable set `A` is absorbing (closed) for `K` if every step from `A` stays in `A`
with probability `1`. -/
def IsAbsorbing (K : Kernel S S) (A : Set S) : Prop :=
  MeasurableSet A ∧ ∀ x ∈ A, K x A = 1

/-- Every power of `K` preserves an absorbing set with probability `1`. -/
theorem IsAbsorbing.pow_apply_eq_one {K : Kernel S S} [IsMarkovKernel K]
    {A : Set S} (hA : IsAbsorbing K A) (n : ℕ) :
    ∀ x ∈ A, (K ^ n) x A = 1 := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero_apply, Measure.dirac_apply' x hA.1, indicator_of_mem hx, Pi.one_apply]
  | succ n ih =>
    intro x hx
    rw [Kernel.pow_succ_apply_eq_lintegral K n x hA.1]
    have hcompl : (K ^ n) x Aᶜ = 0 := by
      rw [measure_compl hA.1 (measure_ne_top _ _), ih x hx, measure_univ, tsub_self]
    have hae : ∀ᵐ y ∂(K ^ n) x, K y A = 1 := by
      rw [ae_iff]
      have hsub : {y | K y A ≠ 1} ⊆ Aᶜ := fun y hy hyA ↦ hy (hA.2 y hyA)
      exact le_antisymm ((measure_mono hsub).trans_eq hcompl) zero_le
    rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one]

/-- Under `φ`-irreducibility, the complement of any nonempty absorbing set is `φ`-null. -/
theorem IsAbsorbing.compl_measure_zero {φ : Measure S} {K : Kernel S S} [IsMarkovKernel K]
    (hI : Kernel.IsIrreducible φ K) {A : Set S} (hA : IsAbsorbing K A) (hne : A.Nonempty) :
    φ Aᶜ = 0 := by
  by_contra hpos
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn⟩ := hI.irreducible hA.1.compl (pos_iff_ne_zero.mpr hpos) x
  have h0 : (K ^ n) x Aᶜ = 0 := by
    rw [measure_compl hA.1 (measure_ne_top _ _), hA.pow_apply_eq_one n x hx,
      measure_univ, tsub_self]
  exact hn.ne' h0

/-! ### Small and petite sets -/

/-- A set `C` is `(m, α, ν)`-small for `K` if `m > 0`, `α > 0`, `ν` is a probability measure,
and `(K ^ m) x ≥ α • ν` for every `x ∈ C`. -/
def IsSmallSet (K : Kernel S S) (C : Set S) (m : ℕ) (α : ℝ≥0) (ν : Measure S) : Prop :=
  0 < m ∧ 0 < α ∧ IsProbabilityMeasure ν ∧ ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ (K ^ m) x

/-- A set `C` is `(a, ν)`-petite for `K` if `a : ℕ → ℝ≥0∞` sums to `1`, `ν ≠ 0`, and the
sampled kernel `∑' n, a n • (K ^ n) x` minorizes `ν` on `C`. -/
def IsPetiteSet (K : Kernel S S) (C : Set S) (a : ℕ → ℝ≥0∞) (ν : Measure S) : Prop :=
  (∑' n : ℕ, a n = 1) ∧ ν ≠ 0 ∧ ∀ x ∈ C, ν ≤ Measure.sum (fun n : ℕ ↦ a n • (K ^ n) x)

theorem IsSmallSet.subset {K : Kernel S S} {C D : Set S} {m : ℕ} {α : ℝ≥0} {ν : Measure S}
    (h : IsSmallSet K C m α ν) (hDC : D ⊆ C) : IsSmallSet K D m α ν :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ h.2.2.2 x (hDC hx)⟩

theorem IsPetiteSet.subset {K : Kernel S S} {C D : Set S} {a : ℕ → ℝ≥0∞} {ν : Measure S}
    (h : IsPetiteSet K C a ν) (hDC : D ⊆ C) : IsPetiteSet K D a ν :=
  ⟨h.1, h.2.1, fun x hx ↦ h.2.2 x (hDC hx)⟩

/-- Every small set is petite (take the Dirac sampling distribution at `m`). -/
theorem IsSmallSet.isPetiteSet {K : Kernel S S} {C : Set S} {m : ℕ} {α : ℝ≥0} {ν : Measure S}
    (h : IsSmallSet K C m α ν) :
    IsPetiteSet K C (fun n ↦ if n = m then 1 else 0) ((α : ℝ≥0∞) • ν) := by
  refine ⟨by simp, ?_, fun x hx ↦ ?_⟩
  · have := h.2.2.1
    intro hz
    have h1 := congrArg (fun μ : Measure S ↦ μ univ) hz
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, Measure.coe_zero,
      Pi.zero_apply] at h1
    exact h.2.1.ne' (by exact_mod_cast h1)
  · refine (h.2.2.2 x hx).trans ?_
    refine Measure.le_intro fun A hA _ ↦ ?_
    rw [Measure.sum_apply _ hA]
    have hle := ENNReal.le_tsum
      (f := fun n : ℕ ↦ ((if n = m then (1 : ℝ≥0∞) else 0) • (K ^ n) x) A) m
    simpa only [↓reduceIte, one_smul] using hle

/-- Uniform pullback of a small set: if `C` is `(m, α, ν)`-small and every `x ∈ D` hits `C`
in `k` steps with probability at least `β > 0`, then `D` is `(k + m, β * α, ν)`-small. -/
theorem IsSmallSet.pullback {K : Kernel S S} {C D : Set S} {m k : ℕ} {α β : ℝ≥0}
    {ν : Measure S} (hC : IsSmallSet K C m α ν) (hCm : MeasurableSet C)
    (hβ : 0 < β) (hhit : ∀ x ∈ D, (β : ℝ≥0∞) ≤ (K ^ k) x C) :
    IsSmallSet K D (k + m) (β * α) ν := by
  refine ⟨by have := hC.1; omega, mul_pos hβ hC.2.1, hC.2.2.1, fun x hx ↦ ?_⟩
  refine Measure.le_intro fun A hA _ ↦ ?_
  rw [Kernel.pow_add_apply_eq_lintegral K k m x hA]
  calc (((β * α : ℝ≥0) : ℝ≥0∞) • ν) A
      = (β : ℝ≥0∞) * ((α : ℝ≥0∞) * ν A) := by
          simp [Measure.smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    _ ≤ (K ^ k) x C * ((α : ℝ≥0∞) * ν A) := by gcongr; exact hhit x hx
    _ = ∫⁻ _ in C, (α : ℝ≥0∞) * ν A ∂(K ^ k) x := by
          rw [MeasureTheory.setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in C, (K ^ m) y A ∂(K ^ k) x :=
          setLIntegral_mono' hCm fun y hy ↦ by simpa [Measure.smul_apply] using hC.2.2.2 y hy A
    _ ≤ ∫⁻ y, (K ^ m) y A ∂(K ^ k) x := setLIntegral_le_lintegral _ _

/-- **Self-minorization additive closure.** If `C` is both `(m₁, α₁, ν)`-small and
`(m₂, α₂, ν)`-small with `0 < ν C`, then `C` is `(m₁ + m₂, α₁ * α₂ * (ν C).toNNReal, ν)`-small. -/
theorem IsSmallSet.add {K : Kernel S S} {C : Set S} {m₁ m₂ : ℕ} {α₁ α₂ : ℝ≥0}
    {ν : Measure S} (h₁ : IsSmallSet K C m₁ α₁ ν) (h₂ : IsSmallSet K C m₂ α₂ ν)
    (hCm : MeasurableSet C) (hνC : 0 < ν C) :
    IsSmallSet K C (m₁ + m₂) (α₁ * α₂ * (ν C).toNNReal) ν := by
  have := h₁.2.2.1
  have hνC_top : ν C ≠ ∞ := measure_ne_top ν C
  have hβ : 0 < α₁ * (ν C).toNNReal :=
    mul_pos h₁.2.1 (ENNReal.toNNReal_pos hνC.ne' hνC_top)
  have hhit : ∀ x ∈ C, ((α₁ * (ν C).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (K ^ m₁) x C := fun x hx ↦ by
    calc ((α₁ * (ν C).toNNReal : ℝ≥0) : ℝ≥0∞)
        = (α₁ : ℝ≥0∞) * ν C := by simp [ENNReal.coe_mul, ENNReal.coe_toNNReal hνC_top]
      _ = ((α₁ : ℝ≥0∞) • ν) C := by simp [Measure.smul_apply]
      _ ≤ (K ^ m₁) x C := h₁.2.2.2 x hx C
  have hres := h₂.pullback hCm hβ hhit
  convert hres using 1
  ring

/-- A measurable small set hit from every state with positive probability certifies
positive-time `ν`-irreducibility (hence `Kernel.IsIrreducible ν K`). -/
theorem IsSmallSet.isPosIrreducible_of_hits {K : Kernel S S} {C : Set S} {m : ℕ} {α : ℝ≥0}
    {ν : Measure S} (hC : IsSmallSet K C m α ν) (hCm : MeasurableSet C)
    (hhits : ∀ x : S, ∃ k : ℕ, 0 < (K ^ k) x C) :
    IsPosIrreducible ν K := by
  intro A hA hνA x
  obtain ⟨k, hk⟩ := hhits x
  refine ⟨k + m, by have := hC.1; omega, ?_⟩
  rw [Kernel.pow_add_apply_eq_lintegral K k m x hA]
  calc 0 < (K ^ k) x C * ((α : ℝ≥0∞) * ν A) :=
        ENNReal.mul_pos hk.ne' (ENNReal.mul_pos (by exact_mod_cast hC.2.1.ne') hνA.ne').ne'
    _ = ∫⁻ _ in C, (α : ℝ≥0∞) * ν A ∂(K ^ k) x := by
          rw [MeasureTheory.setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in C, (K ^ m) y A ∂(K ^ k) x :=
          setLIntegral_mono' hCm fun y hy ↦ by simpa [Measure.smul_apply] using hC.2.2.2 y hy A
    _ ≤ ∫⁻ y, (K ^ m) y A ∂(K ^ k) x := setLIntegral_le_lintegral _ _

/-! ### Strict `d`-cycles -/

/-- A strict `d`-cycle for `K` consists of `d ≥ 1` pairwise disjoint measurable sets `D i`
(`i : Fin d`) such that `K x (D ((i + 1) mod d)) = 1` for every `x ∈ D i`. -/
def IsDCycle (K : Kernel S S) (d : ℕ) (D : Fin d → Set S) : Prop :=
  ∃ hd : 0 < d, (∀ i, MeasurableSet (D i)) ∧ Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    ∀ i : Fin d, ∀ x ∈ D i, K x (D ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩) = 1

/-- Under a strict `d`-cycle, `n` steps from `D i` land in `D ((i + n) mod d)` with
probability `1`. -/
theorem IsDCycle.pow_apply_eq_one {K : Kernel S S} [IsMarkovKernel K]
    {d : ℕ} {D : Fin d → Set S} (hD : IsDCycle K d D) (n : ℕ) :
    ∀ i : Fin d, ∀ x ∈ D i, (K ^ n) x (D ⟨(i.val + n) % d, Nat.mod_lt _ hD.1⟩) = 1 := by
  obtain ⟨hd, hmeas, _hdisj, hstep⟩ := hD
  induction n with
  | zero =>
    intro i x hx
    have hidx : (⟨(i.val + 0) % d, Nat.mod_lt _ hd⟩ : Fin d) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    rw [hidx, pow_zero_apply, Measure.dirac_apply' x (hmeas i), indicator_of_mem hx, Pi.one_apply]
  | succ n ih =>
    intro i x hx
    rw [Kernel.pow_succ_apply_eq_lintegral K n x (hmeas _)]
    let cur : Fin d := ⟨(i.val + n) % d, Nat.mod_lt _ hd⟩
    let nxt : Fin d := ⟨(i.val + (n + 1)) % d, Nat.mod_lt _ hd⟩
    have hnxt_eq : nxt = ⟨(cur.val + 1) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext
      dsimp [cur, nxt]
      rw [Nat.mod_add_mod]
      congr 1
    have hcompl : (K ^ n) x (D cur)ᶜ = 0 := by
      rw [measure_compl (hmeas cur) (measure_ne_top _ _), ih i x hx, measure_univ, tsub_self]
    have hae : ∀ᵐ y ∂(K ^ n) x, K y (D nxt) = 1 := by
      rw [ae_iff]
      have hsub : {y | K y (D nxt) ≠ 1} ⊆ (D cur)ᶜ := fun y hy hyD ↦ by
        rw [hnxt_eq] at hy
        exact hy (hstep cur y hyD)
      exact le_antisymm ((measure_mono hsub).trans_eq hcompl) zero_le
    rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one]

/-- Under a strict `d`-cycle, returning to the same cycle class is impossible at times
not divisible by `d`. -/
theorem IsDCycle.pow_apply_self_eq_zero {K : Kernel S S} [IsMarkovKernel K]
    {d : ℕ} {D : Fin d → Set S} (hD : IsDCycle K d D)
    {n : ℕ} (hndvd : ¬ d ∣ n) {i : Fin d} {x : S} (hx : x ∈ D i) :
    (K ^ n) x (D i) = 0 := by
  let nxt : Fin d := ⟨(i.val + n) % d, Nat.mod_lt _ hD.1⟩
  have hne : i ≠ nxt := by
    intro heq
    have hval : i.val = (i.val + n) % d := congrArg Fin.val heq
    have hmod : n % d = 0 := by
      have hlt : i.val < d := i.isLt
      have : (i.val + n % d) % d = i.val := by simpa [Nat.add_mod_mod] using hval.symm
      have hlt2 : n % d < d := Nat.mod_lt n hD.1
      by_cases hsum : i.val + n % d < d
      · rw [Nat.mod_eq_of_lt hsum] at this; omega
      · have hsub : (i.val + n % d) % d = i.val + n % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    exact hndvd (Nat.dvd_of_mod_eq_zero hmod)
  have hsub : D i ⊆ (D nxt)ᶜ := (hD.2.2.1 hne).subset_compl_right
  have hcompl : (K ^ n) x (D nxt)ᶜ = 0 := by
    rw [measure_compl (hD.2.1 nxt) (measure_ne_top _ _), hD.pow_apply_eq_one n i x hx,
      measure_univ, tsub_self]
  exact le_antisymm ((measure_mono hsub).trans_eq hcompl) zero_le

/-- Grouping a `d`-cycle modulo a positive divisor `k ∣ d` yields a `k`-cycle. -/
theorem IsDCycle.of_dvd {K : Kernel S S} [IsMarkovKernel K] {d k : ℕ} {D : Fin d → Set S}
    (hD : IsDCycle K d D) (hk : 0 < k) (hdvd : k ∣ d) :
    IsDCycle K k (fun j : Fin k ↦ ⋃ (i : Fin d) (_ : i.val % k = j.val), D i) := by
  obtain ⟨hd, hmeas, hdisj, hstep⟩ := hD
  refine ⟨hk, fun j ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hmeas i, ?_, ?_⟩
  · intro j₁ j₂ hj
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    intro i₂ hi₂ i₁ hi₁
    apply hdisj
    intro heq
    subst heq
    exact hj (Fin.ext (hi₁.symm.trans hi₂))
  · intro j x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    let i1 : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩
    have hmod : i1.val % k = (j.val + 1) % k := by
      dsimp [i1]
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hi, Nat.add_mod_mod]
    have hsub : D i1 ⊆ ⋃ (i' : Fin d) (_ : i'.val % k = (j.val + 1) % k), D i' :=
      fun y hy ↦ mem_iUnion.mpr ⟨i1, mem_iUnion.mpr ⟨hmod, hy⟩⟩
    exact le_antisymm prob_le_one ((hstep i x hxi).symm.trans_le (measure_mono hsub))

/-- A `(1, α, ν)`-small set `C` with `0 < ν C` contained in a strict `d`-cycle forces `d = 1`
(strong aperiodicity rules out all nontrivial cycles). -/
theorem IsDCycle.eq_one_of_smallSet_one {K : Kernel S S} [IsMarkovKernel K]
    {d : ℕ} {D : Fin d → Set S} (hD : IsDCycle K d D)
    {C : Set S} {α : ℝ≥0} {ν : Measure S} (hC : IsSmallSet K C 1 α ν)
    (hνC : 0 < ν C) (hCsub : C ⊆ ⋃ i : Fin d, D i) : d = 1 := by
  obtain ⟨hd, hmeas, hdisj, hstep⟩ := hD
  have := hC.2.2.1
  let succFin (i : Fin d) : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩
  have hCne : C.Nonempty := nonempty_of_measure_ne_zero hνC.ne'
  obtain ⟨x₀, hx₀⟩ := hCne
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hCsub hx₀)
  have hαpos : (0 : ℝ≥0∞) < α := by exact_mod_cast hC.2.1
  have hν_compl (i : Fin d) (x : S) (hxC : x ∈ C) (hxD : x ∈ D i) : ν (D (succFin i))ᶜ = 0 := by
    have h0 : K x (D (succFin i))ᶜ = 0 := by
      rw [measure_compl (hmeas _) (measure_ne_top _ _), hstep i x hxD, measure_univ, tsub_self]
    have hle : (α : ℝ≥0∞) * ν (D (succFin i))ᶜ ≤ 0 := by
      have h := hC.2.2.2 x hxC (D (succFin i))ᶜ
      simpa [pow_one, Measure.smul_apply, h0] using h
    rcases mul_eq_zero.mp (le_antisymm hle zero_le) with ha | hz
    · exact absurd ha hαpos.ne'
    · exact hz
  have hν_compl₀ : ν (D (succFin i₀))ᶜ = 0 := hν_compl i₀ x₀ hx₀ hi₀
  have hν_one : ν (D (succFin i₀)) = 1 := by
    have h := measure_add_measure_compl (hmeas (succFin i₀)) (μ := ν)
    simpa [hν_compl₀] using h
  have hC_in_i₀ : C ⊆ D i₀ := fun y hy ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCsub hy)
    have hν_compl_j : ν (D (succFin j))ᶜ = 0 := hν_compl j y hy hj
    have heq_s : succFin i₀ = succFin j := by
      by_contra hne
      have h0 : ν (D (succFin i₀)) = 0 :=
        le_antisymm ((measure_mono (hdisj hne).subset_compl_right).trans_eq hν_compl_j) zero_le
      exact one_ne_zero (hν_one.symm.trans h0)
    have heq : i₀ = j := by
      apply Fin.ext
      have hval : (i₀.val + 1) % d = (j.val + 1) % d := congrArg Fin.val heq_s
      have h1 := i₀.isLt
      have h2 := j.isLt
      by_cases hi : i₀.val + 1 < d <;> by_cases hj' : j.val + 1 < d
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj'] at hval; omega
      · rw [Nat.mod_eq_of_lt hi] at hval
        have hjv : j.val + 1 = d := by omega
        rw [hjv, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt hj'] at hval
        have hiv : i₀.val + 1 = d := by omega
        rw [hiv, Nat.mod_self] at hval; omega
      · omega
    exact heq ▸ hj
  have hνi₀ : 0 < ν (D i₀) := hνC.trans_le (measure_mono hC_in_i₀)
  by_contra hd1
  have hne : i₀ ≠ succFin i₀ := by
    intro heq
    have hval : i₀.val = (i₀.val + 1) % d := congrArg Fin.val heq
    have hlt := i₀.isLt
    by_cases hi : i₀.val + 1 < d
    · rw [Nat.mod_eq_of_lt hi] at hval; omega
    · have : i₀.val + 1 = d := by omega
      rw [this, Nat.mod_self] at hval; omega
  have h0 : ν (D i₀) = 0 :=
    le_antisymm ((measure_mono (hdisj hne).subset_compl_right).trans_eq hν_compl₀) zero_le
  exact hνi₀.ne' h0

/-! ### Set gcd, Schur's lemma, and aperiodicity calculus -/

/-- The greatest common divisor of a set `E ⊆ ℕ`: the least positive natural number in the
additive subgroup of `ℤ` generated by `E` (and `0` if `E` contains no positive integer). -/
noncomputable def setGcd (E : Set ℕ) : ℕ := by
  classical
  exact if h : ∃ n ∈ E, 0 < n then
    sInf {d : ℕ | 0 < d ∧ (d : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E)}
  else 0

private lemma setGcd_mem_spec {E : Set ℕ} (h : ∃ n ∈ E, 0 < n) :
    0 < setGcd E ∧ (setGcd E : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E) := by
  have hne : {d : ℕ | 0 < d ∧ (d : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E)}.Nonempty := by
    obtain ⟨n, hnE, hnpos⟩ := h
    exact ⟨n, hnpos, AddSubgroup.subset_closure ⟨n, hnE, rfl⟩⟩
  have hmem := Nat.sInf_mem hne
  have heq : setGcd E = sInf {d : ℕ | 0 < d ∧ (d : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E)} := by
    classical
    simp [setGcd, h]
  rwa [heq]

theorem setGcd_pos {E : Set ℕ} (h : ∃ n ∈ E, 0 < n) : 0 < setGcd E :=
  (setGcd_mem_spec h).1

theorem setGcd_mem_closure {E : Set ℕ} (h : ∃ n ∈ E, 0 < n) :
    (setGcd E : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E) :=
  (setGcd_mem_spec h).2

/-- `setGcd E` divides every element of `E`. -/
theorem setGcd_dvd {E : Set ℕ} {n : ℕ} (hn : n ∈ E) : setGcd E ∣ n := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have hne : ∃ m ∈ E, 0 < m := ⟨n, hn, Nat.pos_of_ne_zero hn0⟩
  have hspec := setGcd_mem_spec hne
  set d := setGcd E
  set r := n % d
  by_cases hr : r = 0
  · exact Nat.dvd_of_mod_eq_zero hr
  exfalso
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have hrlt : r < d := Nat.mod_lt n hspec.1
  have hrmem : (r : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E) := by
    have h1 : (n : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E) :=
      AddSubgroup.subset_closure ⟨n, hn, rfl⟩
    have h2 : (n / d : ℕ) • (d : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E) :=
      nsmul_mem hspec.2 (n / d)
    have h3 : (n : ℤ) - (n / d : ℕ) • (d : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E) :=
      sub_mem h1 h2
    have hdiv : (n : ℤ) - (n / d : ℕ) • (d : ℤ) = (r : ℤ) := by
      have hn_eq : d * (n / d) + r = n := Nat.div_add_mod n d
      change (n : ℤ) - ((n / d : ℕ) : ℤ) * (d : ℤ) = (r : ℤ)
      have : (d : ℤ) * ((n / d : ℕ) : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast hn_eq
      linarith
    rwa [hdiv] at h3
  have hdle : d ≤ r := by
    have hinf := Nat.sInf_le (s := {k : ℕ | 0 < k ∧ (k : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E)})
      ⟨hrpos, hrmem⟩
    have heq : d = sInf {k : ℕ | 0 < k ∧ (k : ℤ) ∈ AddSubgroup.closure (Int.ofNat '' E)} := by
      classical
      simp [d, setGcd, hne]
    rwa [← heq] at hinf
  omega

/-- Every common divisor of `E` divides `setGcd E`. -/
theorem dvd_setGcd {E : Set ℕ} {k : ℕ} (hk : ∀ n ∈ E, k ∣ n) : k ∣ setGcd E := by
  by_cases h : ∃ n ∈ E, 0 < n
  · have hmem := setGcd_mem_closure h
    have hdvd_closure : ∀ z ∈ AddSubgroup.closure (Int.ofNat '' E), (k : ℤ) ∣ z := by
      intro z hz
      refine AddSubgroup.closure_induction (fun x hx ↦ ?_) (dvd_zero _)
        (fun _ _ _ _ hx hy ↦ dvd_add hx hy) (fun _ _ hx ↦ dvd_neg.mpr hx) hz
      obtain ⟨n, hn, rfl⟩ := hx
      exact Int.natCast_dvd_natCast.mpr (hk n hn)
    exact Int.natCast_dvd_natCast.mp (hdvd_closure _ hmem)
  · have heq : setGcd E = 0 := by
      classical
      simp [setGcd, h]
    rw [heq]
    exact dvd_zero k

/-- Every element of `AddSubgroup.closure (Int.ofNat '' E)` is a difference `a - b` of elements
of the additive subsemigroup generated by `E` (plus `0`). -/
private lemma exists_sub_of_mem_closure_subsemigroup {E : Set ℕ}
    (hadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E) {z : ℤ}
    (hz : z ∈ AddSubgroup.closure (Int.ofNat '' E)) :
    ∃ a b : ℕ, (a = 0 ∨ a ∈ E) ∧ (b = 0 ∨ b ∈ E) ∧ z = (a : ℤ) - (b : ℤ) := by
  have hadd0 : ∀ a b : ℕ, (a = 0 ∨ a ∈ E) → (b = 0 ∨ b ∈ E) → (a + b = 0 ∨ a + b ∈ E) := by
    rintro a b (rfl | ha) (rfl | hb)
    · left; rfl
    · right; simpa
    · right; simpa
    · right; exact hadd a ha b hb
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, 0, Or.inr hn, Or.inl rfl, by simp⟩
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp⟩
  · rintro x y _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, hadd0 a₁ a₂ ha₁ ha₂, hadd0 b₁ b₂ hb₁ hb₂, by push_cast; ring⟩
  · rintro x _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, a, hb, ha, by ring⟩

/-- **Schur's lemma for positive additive subsemigroups of `ℕ`.**
If `E` is a nonempty subset of positive natural numbers closed under addition with
`d = setGcd E`, then `E` contains all sufficiently large multiples of `d`. -/
theorem exists_mul_mem_of_add_closed {E : Set ℕ} (hne : E.Nonempty)
    (hpos : ∀ n ∈ E, 0 < n) (hadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → m * setGcd E ∈ E := by
  have hex : ∃ n ∈ E, 0 < n := let ⟨n, hn⟩ := hne; ⟨n, hn, hpos n hn⟩
  set d := setGcd E
  have hdpos : 0 < d := setGcd_pos hex
  have hmem_mul (x : ℕ) (hx : x ∈ E) (k : ℕ) (hk : 0 < k) : k * x ∈ E := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hx
      | succ k =>
        rw [Nat.succ_mul]
        exact hadd _ (ih (Nat.succ_pos k)) _ hx
  obtain ⟨a, b, ha, hb, heq⟩ := exists_sub_of_mem_closure_subsemigroup hadd (setGcd_mem_closure hex)
  rcases hb with rfl | hbE
  · have had : a = d := by omega
    rw [had] at ha
    have hdE : d ∈ E := ha.resolve_left hdpos.ne'
    exact ⟨1, fun m hm ↦ hmem_mul d hdE m (by omega)⟩
  · rcases ha with rfl | haE
    · omega
    have hab : a = b + d := by omega
    have hdb : d ∣ b := setGcd_dvd hbE
    obtain ⟨q, hbq⟩ := hdb
    have hqpos : 0 < q := by
      have := hpos b hbE
      rw [hbq] at this
      exact Nat.pos_of_mul_pos_left this
    refine ⟨q * q, fun m hm ↦ ?_⟩
    set t := (m - q * q) / q
    set r := (m - q * q) % q
    have hrlt : r < q := Nat.mod_lt _ hqpos
    have hdiv : q * t + r = m - q * q := Nat.div_add_mod _ q
    have hle : r ≤ t + q := hrlt.le.trans (Nat.le_add_left q t)
    have hmd : m * d = (t + q - r) * b + r * a := by
      have hm_eq : m = q * q + (q * t + r) := by omega
      rw [hm_eq, hab, hbq]
      zify [hle]
      ring
    rw [hmd]
    have hc1 : 0 < t + q - r := Nat.sub_pos_of_lt (hrlt.trans_le (Nat.le_add_left q t))
    have hterm1 : (t + q - r) * b ∈ E := hmem_mul b hbE (t + q - r) hc1
    by_cases hr0 : r = 0
    · simpa [hr0] using hterm1
    · exact hadd _ hterm1 _ (hmem_mul a haE r (Nat.pos_of_ne_zero hr0))

/-- **Aperiodicity equivalence for positive additive subsemigroups of `ℕ`.** -/
theorem setGcd_eq_one_tfae {E : Set ℕ} (hne : E.Nonempty)
    (hpos : ∀ n ∈ E, 0 < n) (hadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E) :
    List.TFAE [setGcd E = 1, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ E, ∃ n : ℕ, n ∈ E ∧ n + 1 ∈ E] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    obtain ⟨N, hN⟩ := exists_mul_mem_of_add_closed hne hpos hadd
    exact ⟨N, fun n hn ↦ by simpa [h1] using hN n hn⟩
  tfae_have 2 → 3 := fun ⟨N, hN⟩ ↦ ⟨N, hN N le_rfl, hN (N + 1) (Nat.le_succ N)⟩
  tfae_have 3 → 1 := fun ⟨n, hn, hn1⟩ ↦ by
    have hd1 : setGcd E ∣ n := setGcd_dvd hn
    have hd2 : setGcd E ∣ n + 1 := setGcd_dvd hn1
    have hd_one : setGcd E ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    exact Nat.dvd_one.mp hd_one
  tfae_finish

/-! ### Small-set return-time semigroup and aperiodicity -/

/-- The set of positive times at which `K ^ n` uniformly minorizes `C` with respect to `ν`. -/
def returnTimeSet (K : Kernel S S) (C : Set S) (ν : Measure S) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ α : ℝ≥0, 0 < α ∧ ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ (K ^ n) x}

/-- When `C` is measurable and `0 < ν C`, `returnTimeSet K C ν` is closed under addition. -/
theorem returnTimeSet_add_mem {K : Kernel S S} {C : Set S} {ν : Measure S}
    (hνprob : IsProbabilityMeasure ν) (hCm : MeasurableSet C) (hνC : 0 < ν C)
    {m₁ m₂ : ℕ} (h₁ : m₁ ∈ returnTimeSet K C ν) (h₂ : m₂ ∈ returnTimeSet K C ν) :
    m₁ + m₂ ∈ returnTimeSet K C ν := by
  obtain ⟨hm₁, α₁, hα₁, hmin₁⟩ := h₁
  obtain ⟨hm₂, α₂, hα₂, hmin₂⟩ := h₂
  have hsmall := IsSmallSet.add (⟨hm₁, hα₁, hνprob, hmin₁⟩ : IsSmallSet K C m₁ α₁ ν)
    ⟨hm₂, hα₂, hνprob, hmin₂⟩ hCm hνC
  exact ⟨hsmall.1, α₁ * α₂ * (ν C).toNNReal, hsmall.2.1, hsmall.2.2.2⟩

/-- The period of a small set `(C, ν)`: the greatest common divisor of its minorization
return times. -/
noncomputable def smallSetPeriod (K : Kernel S S) (C : Set S) (ν : Measure S) : ℕ :=
  setGcd (returnTimeSet K C ν)

/-- **General-state aperiodicity characterization for small sets**
([meyntweedie2009], Section 5.4.3).
If `C` is a measurable small set with `0 < ν C`, then the following are equivalent:
1. `smallSetPeriod K C ν = 1` (period `1`, i.e., aperiodic),
2. eventually every power `K ^ n` uniformly minorizes `C` with respect to `ν`,
3. two consecutive powers `K ^ n` and `K ^ (n + 1)` minorize `C` with respect to `ν`. -/
@[main_result, cite meyntweedie2009 "Section 5.4.3, aperiodicity" (relation := generalizes)]
theorem smallSetPeriod_eq_one_tfae {K : Kernel S S} {C : Set S} {m : ℕ} {α : ℝ≥0}
    {ν : Measure S} (hC : IsSmallSet K C m α ν) (hCm : MeasurableSet C) (hνC : 0 < ν C) :
    List.TFAE
      [smallSetPeriod K C ν = 1,
       ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ returnTimeSet K C ν,
       ∃ n : ℕ, n ∈ returnTimeSet K C ν ∧ n + 1 ∈ returnTimeSet K C ν] :=
  setGcd_eq_one_tfae
    ⟨m, hC.1, α, hC.2.1, hC.2.2.2⟩
    (fun _ hn ↦ hn.1)
    (fun _ ha _ hb ↦ returnTimeSet_add_mem hC.2.2.1 hCm hνC ha hb)

/-- Every small set has `returnTimeSet` containing all sufficiently large multiples of its
period `smallSetPeriod K C ν`. -/
theorem exists_mul_smallSetPeriod_mem {K : Kernel S S} {C : Set S} {m : ℕ} {α : ℝ≥0}
    {ν : Measure S} (hC : IsSmallSet K C m α ν) (hCm : MeasurableSet C) (hνC : 0 < ν C) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → k * smallSetPeriod K C ν ∈ returnTimeSet K C ν :=
  exists_mul_mem_of_add_closed
    ⟨m, hC.1, α, hC.2.1, hC.2.2.2⟩
    (fun _ hn ↦ hn.1)
    (fun _ ha _ hb ↦ returnTimeSet_add_mem hC.2.2.1 hCm hνC ha hb)

end ProbabilityTheory.Kernel
