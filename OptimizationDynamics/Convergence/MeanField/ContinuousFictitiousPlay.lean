/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.ContinuousPotentialControl
import Mathlib.NumberTheory.Harmonic.Bounds
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Continuous-state mean-field fictitious play (`20.16`)

Fictitious play for continuous-state discounted mean-field games on compact Polish state-action
spaces, run on discounted state-action occupancy measures.

## Abstract measure Frank–Wolfe

For a measurable space `Z`, a mixture-convex set `𝒞 ⊆ ProbabilityMeasure Z`, a potential `E`
with flat derivative `F` (`HasMixtureDerivative`) and a linear cost `c₀`, the measure
Frank–Wolfe iteration `ν_{n+1} = (1 - α_n) ν_n + α_n br(ν_n)` uses best responses `br(m)` of
the frozen linear cost `ρ ↦ ∫ (c₀ + F m) dρ`. Under Lasry–Lions monotonicity of `F` and
mixture smoothness (`IsMixtureSmooth`, a Lipschitz frozen derivative along mixtures) we prove the
descent inequality, the potential recursion `h_{n+1} ≤ (1 - α_n) h_n + L α_n² / 2`, and the
weighted-gap telescoping bound.

## Continuous-state fictitious play

`bestResponseOccupancy G μ` is the discounted occupancy of a Borel-measurable Bellman-optimal
stationary policy (`bestResponsePolicy G μ`) against the frozen population `μ`; it minimizes the
frozen linear cost over the compact occupancy set. `continuousFictitiousPlay G α ν₀` averages
these best responses with an arbitrary schedule `α`. `exploitability G ν` is the gap between the
occupancy cost of `ν` and the optimal representative-agent value under the population of `ν`; it
bounds every full-history deviation gain.

For continuous potential MFGs (`IsContinuousPotentialMFG`) with Lasry–Lions monotone and
mixture-smooth coupling:

- `continuousFictitiousPlay_potential_le_two_div`: `O(1/n)` potential error for weights `2/(n+2)`;
- `continuousFictitiousPlay_potential_le_inv_succ`: `O(log n / n)` potential error for classical
  equal weights `1/(n+1)`;
- `continuousFictitiousPlay_exists_exploitability_le_two_div` and
  `continuousFictitiousPlay_exists_exploitability_le_inv_succ`: best-iterate exploitability and
  full-history deviation bounds on every window `[K, 2K]`;
- `continuousFictitiousPlay_tendsto_equilibrium_two_div` and
  `continuousFictitiousPlay_tendsto_equilibrium_inv_succ`: potential values converge to a
  constructed mean-field equilibrium value, and a subsequence drives exploitability to zero with
  every weak cluster point being a continuous-state mean-field equilibrium.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open OptimizationDynamics.LasryLionsMonotonicity OptimizationDynamics.VariationalMFG

namespace OptimizationDynamics.ContinuousMFG

section SegmentCalculus

/-- Comparison principle on `[0, 1]`: if `φ' ≤ ψ'` on `(0, 1)`, then the increments satisfy
`φ t - φ 0 ≤ ψ t - ψ 0`. -/
private theorem sub_le_sub_of_hasDerivWithinAt_Icc {φ ψ φ' ψ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t)
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t)
    (hle : ∀ t ∈ Ioo (0 : ℝ) 1, φ' t ≤ ψ' t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ t - φ 0 ≤ ψ t - ψ 0 := by
  have hanti : AntitoneOn (fun s ↦ φ s - ψ s) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun s ↦ φ' s - ψ' s) ?_ ?_ ?_
    · intro s hs
      exact ((hφ s hs).sub (hψ s hs)).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs ⊢
      exact ((hφ s ⟨hs.1.le, hs.2.le⟩).sub
        (hψ s ⟨hs.1.le, hs.2.le⟩)).mono Ioo_subset_Icc_self
    · intro s hs
      rw [interior_Icc] at hs
      exact sub_nonpos.mpr (hle s hs)
  have h := hanti ⟨le_rfl, zero_le_one⟩ ht ht.1
  simp only at h
  linarith

private theorem hasDerivAt_affine_mix (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
  have h1 := ((hasDerivAt_id' t).const_sub 1).mul_const a
  have h2 := (hasDerivAt_id' t).mul_const b
  convert h1.add h2 using 1
  ring

private theorem hasDerivAt_linear_add_quadratic (K L t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * K + L / 2 * (s * s)) (K + L * t) t := by
  have h1 := (hasDerivAt_id' t).mul_const K
  have h2 := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (L / 2)
  convert h1.add h2 using 1
  ring

end SegmentCalculus

section MeasureFrankWolfe

variable {Z : Type*} [MeasurableSpace Z]

/-- Frozen linear cost `ρ ↦ ∫ c₀ dρ + ∫ F(m) dρ` faced by a representative agent when the
population is frozen at `m`. -/
def frozenCost (c₀ : Z → ℝ) (F : ProbabilityMeasure Z → Z → ℝ)
    (m ρ : ProbabilityMeasure Z) : ℝ :=
  ∫ z, c₀ z ∂(ρ : Measure Z) + ∫ z, F m z ∂(ρ : Measure Z)

/-- Directional flat derivative `∫ F(m_t) dν - ∫ F(m_t) dμ` along the mixture
`m_t = probMix μ ν t`. -/
def mixtureSlope (F : ProbabilityMeasure Z → Z → ℝ)
    (μ ν : ProbabilityMeasure Z) (t : ℝ) : ℝ :=
  ∫ z, F (probMix μ ν t) z ∂(ν : Measure Z) -
    ∫ z, F (probMix μ ν t) z ∂(μ : Measure Z)

/-- Mixture smoothness with constant `L` (a Lipschitz frozen derivative along mixtures): along
every segment of `𝒞`, the directional flat derivative grows at most linearly. -/
def IsMixtureSmooth (F : ProbabilityMeasure Z → Z → ℝ) (𝒞 : Set (ProbabilityMeasure Z))
    (L : ℝ) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure Z⦄, μ ∈ 𝒞 → ν ∈ 𝒞 → ∀ t ∈ Icc (0 : ℝ) 1,
    mixtureSlope F μ ν t - mixtureSlope F μ ν 0 ≤ L * t

private theorem mixtureSlope_zero (F : ProbabilityMeasure Z → Z → ℝ)
    (μ ν : ProbabilityMeasure Z) :
    mixtureSlope F μ ν 0 =
      ∫ z, F μ z ∂(ν : Measure Z) - ∫ z, F μ z ∂(μ : Measure Z) := by
  simp only [mixtureSlope, probMix_zero]

/-- A uniform Lipschitz bound of the field along mixtures yields mixture smoothness. -/
private theorem isMixtureSmooth_of_abs_sub_le {F : ProbabilityMeasure Z → Z → ℝ}
    {𝒞 : Set (ProbabilityMeasure Z)} {K : ℝ}
    (hint : ∀ μ ν : ProbabilityMeasure Z, Integrable (F μ) (ν : Measure Z))
    (hK : ∀ ⦃μ ν : ProbabilityMeasure Z⦄, μ ∈ 𝒞 → ν ∈ 𝒞 →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, |F (probMix μ ν t) z - F μ z| ≤ K * t) :
    IsMixtureSmooth F 𝒞 (2 * K) := by
  intro μ ν hμ hν t ht
  have hb : ∀ ρ : ProbabilityMeasure Z,
      |∫ z, F (probMix μ ν t) z ∂(ρ : Measure Z) -
        ∫ z, F μ z ∂(ρ : Measure Z)| ≤ K * t := by
    intro ρ
    rw [← integral_sub (hint _ ρ) (hint _ ρ), ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := (ρ : Measure Z))
      (f := fun z ↦ F (probMix μ ν t) z - F μ z) (C := K * t)
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hK hμ hν t ht z)
    simpa using h
  rw [mixtureSlope_zero]
  simp only [mixtureSlope]
  have h1 := (abs_le.1 (hb ν)).2
  have h2 := (abs_le.1 (hb μ)).1
  linarith

variable {E : ProbabilityMeasure Z → ℝ} {F : ProbabilityMeasure Z → Z → ℝ}
  {c₀ : Z → ℝ} {𝒞 : Set (ProbabilityMeasure Z)}

/-- Derivative of the potential `E + ∫ c₀` along a mixture segment. -/
private theorem hasDerivWithinAt_potential_probMix (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure Z)) {μ ν : ProbabilityMeasure Z}
    (hμ : μ ∈ 𝒞) (hν : ν ∈ 𝒞) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s ↦ E (probMix μ ν s) + ∫ z, c₀ z ∂(probMix μ ν s : Measure Z))
      (mixtureSlope F μ ν t +
        (∫ z, c₀ z ∂(ν : Measure Z) - ∫ z, c₀ z ∂(μ : Measure Z)))
      (Icc (0 : ℝ) 1) t := by
  have hlin : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ z, c₀ z ∂(probMix μ ν s : Measure Z) =
        (1 - s) * ∫ z, c₀ z ∂(μ : Measure Z) + s * ∫ z, c₀ z ∂(ν : Measure Z) :=
    fun s hs ↦ integral_probMix hs (hc₀ μ hμ) (hc₀ ν hν)
  have hd_lin : HasDerivWithinAt (fun s ↦ ∫ z, c₀ z ∂(probMix μ ν s : Measure Z))
      (∫ z, c₀ z ∂(ν : Measure Z) - ∫ z, c₀ z ∂(μ : Measure Z)) (Icc (0 : ℝ) 1) t :=
    (hasDerivAt_affine_mix _ _ t).hasDerivWithinAt.congr hlin (hlin t ht)
  exact ((hE hμ hν).2 t ht).add hd_lin

private theorem slope_potential_zero (F : ProbabilityMeasure Z → Z → ℝ) (c₀ : Z → ℝ)
    (μ ν : ProbabilityMeasure Z) :
    mixtureSlope F μ ν 0 +
        (∫ z, c₀ z ∂(ν : Measure Z) - ∫ z, c₀ z ∂(μ : Measure Z)) =
      frozenCost c₀ F μ ν - frozenCost c₀ F μ μ := by
  rw [mixtureSlope_zero]
  simp only [frozenCost]
  ring

/-- **Descent lemma along mixtures.** Mixture smoothness bounds the potential on a segment by
its first-order model plus `L t² / 2`. -/
private theorem potential_probMix_le (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure Z)) {L : ℝ}
    (hsm : IsMixtureSmooth F 𝒞 L) {μ ν : ProbabilityMeasure Z} (hμ : μ ∈ 𝒞)
    (hν : ν ∈ 𝒞) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    E (probMix μ ν t) + ∫ z, c₀ z ∂(probMix μ ν t : Measure Z) ≤
      E μ + ∫ z, c₀ z ∂(μ : Measure Z) +
        t * (frozenCost c₀ F μ ν - frozenCost c₀ F μ μ) + L / 2 * t ^ 2 := by
  set K := mixtureSlope F μ ν 0 +
    (∫ z, c₀ z ∂(ν : Measure Z) - ∫ z, c₀ z ∂(μ : Measure Z))
  have hcmp := sub_le_sub_of_hasDerivWithinAt_Icc
    (φ := fun s ↦ E (probMix μ ν s) + ∫ z, c₀ z ∂(probMix μ ν s : Measure Z))
    (ψ := fun s ↦ s * K + L / 2 * (s * s))
    (fun s hs ↦ hasDerivWithinAt_potential_probMix hE hc₀ hμ hν hs)
    (fun s _ ↦ (hasDerivAt_linear_add_quadratic K L s).hasDerivWithinAt)
    (fun s hs ↦ by
      have h := hsm hμ hν s ⟨hs.1.le, hs.2.le⟩
      simp only [K]
      linarith) ht
  simp only [probMix_zero] at hcmp
  rw [← slope_potential_zero F c₀ μ ν]
  nlinarith [hcmp]

private theorem llPairing_probMix_left (hE : HasMixtureDerivative E F 𝒞)
    {μ ν : ProbabilityMeasure Z}
    (hμ : μ ∈ 𝒞) (hν : ν ∈ 𝒞) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    llPairing F μ (probMix μ ν s) =
      s * (mixtureSlope F μ ν s - mixtureSlope F μ ν 0) := by
  obtain ⟨hint, _⟩ := hE hμ hν
  have h0 := hint 0 (by simp)
  rw [probMix_zero] at h0
  have hs' := hint s hs
  rw [mixtureSlope_zero]
  simp only [llPairing, mixtureSlope]
  rw [integral_probMix hs h0.1 h0.2, integral_probMix hs hs'.1 hs'.2]
  ring

/-- **Convexity inequality from Lasry–Lions monotonicity.** The potential lies above its
first-order model: `ℓ_μ(ν) - ℓ_μ(μ) ≤ P(ν) - P(μ)`. -/
private theorem frozenCost_sub_le_potential_sub (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure Z)) (h𝒞 : IsMixtureConvex 𝒞)
    (hmono : IsLasryLionsMonotone F 𝒞) {μ ν : ProbabilityMeasure Z} (hμ : μ ∈ 𝒞)
    (hν : ν ∈ 𝒞) :
    frozenCost c₀ F μ ν - frozenCost c₀ F μ μ ≤
      (E ν + ∫ z, c₀ z ∂(ν : Measure Z)) - (E μ + ∫ z, c₀ z ∂(μ : Measure Z)) := by
  set K := mixtureSlope F μ ν 0 +
    (∫ z, c₀ z ∂(ν : Measure Z) - ∫ z, c₀ z ∂(μ : Measure Z))
  have hcmp := sub_le_sub_of_hasDerivWithinAt_Icc
    (φ := fun s ↦ s * K + 0 / 2 * (s * s))
    (ψ := fun s ↦ E (probMix μ ν s) + ∫ z, c₀ z ∂(probMix μ ν s : Measure Z))
    (fun s _ ↦ (hasDerivAt_linear_add_quadratic K 0 s).hasDerivWithinAt)
    (fun s hs ↦ hasDerivWithinAt_potential_probMix hE hc₀ hμ hν hs)
    (fun s hs ↦ by
      have hll := hmono hμ (h𝒞 hμ hν s ⟨hs.1.le, hs.2.le⟩)
      rw [llPairing_probMix_left hE hμ hν ⟨hs.1.le, hs.2.le⟩] at hll
      have h := (mul_nonneg_iff_of_pos_left hs.1).mp hll
      simp only [K]
      linarith) (t := 1) ⟨zero_le_one, le_rfl⟩
  simp only [probMix_zero, probMix_one] at hcmp
  rw [← slope_potential_zero F c₀ μ ν]
  linarith

/-- `br` returns, for every population `m ∈ 𝒞`, a minimizer over `𝒞` of the frozen
linear cost `ρ ↦ frozenCost c₀ F m ρ`. -/
def IsBestResponseMap (c₀ : Z → ℝ) (F : ProbabilityMeasure Z → Z → ℝ)
    (𝒞 : Set (ProbabilityMeasure Z))
    (br : ProbabilityMeasure Z → ProbabilityMeasure Z) : Prop :=
  ∀ m ∈ 𝒞, br m ∈ 𝒞 ∧
    ∀ ρ ∈ 𝒞, frozenCost c₀ F m (br m) ≤ frozenCost c₀ F m ρ

/-- Measure Frank–Wolfe (generalized fictitious play) iterates
`ν_{n+1} = probMix ν_n (br ν_n) (α n)`. -/
def measureFrankWolfe (br : ProbabilityMeasure Z → ProbabilityMeasure Z) (α : ℕ → ℝ)
    (ν₀ : ProbabilityMeasure Z) : ℕ → ProbabilityMeasure Z
  | 0 => ν₀
  | n + 1 => probMix (measureFrankWolfe br α ν₀ n) (br (measureFrankWolfe br α ν₀ n)) (α n)

/-- Frank–Wolfe gap `ℓ_m(m) - ℓ_m(br m)` of a population `m`. -/
def frankWolfeGap (c₀ : Z → ℝ) (F : ProbabilityMeasure Z → Z → ℝ)
    (br : ProbabilityMeasure Z → ProbabilityMeasure Z) (m : ProbabilityMeasure Z) : ℝ :=
  frozenCost c₀ F m m - frozenCost c₀ F m (br m)

variable {br : ProbabilityMeasure Z → ProbabilityMeasure Z} {α : ℕ → ℝ}
  {ν₀ : ProbabilityMeasure Z}

private theorem measureFrankWolfe_mem (h𝒞 : IsMixtureConvex 𝒞)
    (hbr : IsBestResponseMap c₀ F 𝒞 br) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hν₀ : ν₀ ∈ 𝒞) (n : ℕ) :
    measureFrankWolfe br α ν₀ n ∈ 𝒞 := by
  induction n with
  | zero => exact hν₀
  | succ n ih => exact h𝒞 ih (hbr _ ih).1 (α n) (hα n)

private theorem frankWolfeGap_nonneg (hbr : IsBestResponseMap c₀ F 𝒞 br)
    {m : ProbabilityMeasure Z}
    (hm : m ∈ 𝒞) : 0 ≤ frankWolfeGap c₀ F br m :=
  sub_nonneg.mpr ((hbr m hm).2 m hm)

/-- The potential error of any feasible population is bounded by its Frank–Wolfe gap. -/
private theorem potential_sub_le_frankWolfeGap (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure Z)) (h𝒞 : IsMixtureConvex 𝒞)
    (hmono : IsLasryLionsMonotone F 𝒞) (hbr : IsBestResponseMap c₀ F 𝒞 br)
    {m z : ProbabilityMeasure Z} (hm : m ∈ 𝒞) (hz : z ∈ 𝒞) :
    (E m + ∫ x, c₀ x ∂(m : Measure Z)) - (E z + ∫ x, c₀ x ∂(z : Measure Z)) ≤
      frankWolfeGap c₀ F br m := by
  have h1 := frozenCost_sub_le_potential_sub hE hc₀ h𝒞 hmono hm hz
  have h2 := (hbr m hm).2 z hz
  simp only [frankWolfeGap]
  linarith

/-- **One-step Frank–Wolfe descent.** -/
private theorem measureFrankWolfe_potential_succ_le (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure Z)) (h𝒞 : IsMixtureConvex 𝒞)
    {L : ℝ} (hsm : IsMixtureSmooth F 𝒞 L) (hbr : IsBestResponseMap c₀ F 𝒞 br)
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hν₀ : ν₀ ∈ 𝒞) (n : ℕ) :
    E (measureFrankWolfe br α ν₀ (n + 1)) +
        ∫ x, c₀ x ∂(measureFrankWolfe br α ν₀ (n + 1) : Measure Z) ≤
      E (measureFrankWolfe br α ν₀ n) +
          ∫ x, c₀ x ∂(measureFrankWolfe br α ν₀ n : Measure Z) -
        α n * frankWolfeGap c₀ F br (measureFrankWolfe br α ν₀ n) + L / 2 * α n ^ 2 := by
  have hmem := measureFrankWolfe_mem h𝒞 hbr hα hν₀ n
  have h := potential_probMix_le hE hc₀ hsm hmem (hbr _ hmem).1 (hα n)
  simp only [frankWolfeGap]
  dsimp only [measureFrankWolfe]
  linarith

/-- **Frank–Wolfe potential recursion** `h_{n+1} ≤ (1 - α_n) h_n + L α_n² / 2` against every
feasible comparator. -/
private theorem measureFrankWolfe_recursion (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure Z)) (h𝒞 : IsMixtureConvex 𝒞)
    (hmono : IsLasryLionsMonotone F 𝒞) {L : ℝ} (hsm : IsMixtureSmooth F 𝒞 L)
    (hbr : IsBestResponseMap c₀ F 𝒞 br) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hν₀ : ν₀ ∈ 𝒞) {z : ProbabilityMeasure Z} (hz : z ∈ 𝒞) (n : ℕ) :
    (E (measureFrankWolfe br α ν₀ (n + 1)) +
        ∫ x, c₀ x ∂(measureFrankWolfe br α ν₀ (n + 1) : Measure Z)) -
        (E z + ∫ x, c₀ x ∂(z : Measure Z)) ≤
      (1 - α n) * ((E (measureFrankWolfe br α ν₀ n) +
        ∫ x, c₀ x ∂(measureFrankWolfe br α ν₀ n : Measure Z)) -
          (E z + ∫ x, c₀ x ∂(z : Measure Z))) + L / 2 * α n ^ 2 := by
  have hmem := measureFrankWolfe_mem h𝒞 hbr hα hν₀ n
  have hstep := measureFrankWolfe_potential_succ_le hE hc₀ h𝒞 hsm hbr hα hν₀ n
  have hgap := potential_sub_le_frankWolfeGap hE hc₀ h𝒞 hmono hbr hmem hz
  have hα0 := (hα n).1
  nlinarith [mul_le_mul_of_nonneg_left hgap hα0]

end MeasureFrankWolfe

section RealRecursions

/-- `O(1/n)` solution of the Frank–Wolfe recursion with weights `2/(n+2)`. -/
private theorem le_two_div_of_recursion {h : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hrec : ∀ n : ℕ, h (n + 1) ≤ (1 - 2 / ((n : ℝ) + 2)) * h n +
      L / 2 * (2 / ((n : ℝ) + 2)) ^ 2) :
    ∀ n : ℕ, 1 ≤ n → h n ≤ 2 * L / ((n : ℝ) + 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h0 := hrec 0
    norm_num at h0
    norm_num
    linarith
  | succ n hn ih =>
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : 0 ≤ 1 - 2 / ((n : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have h1 := hrec n
    have h2 := mul_le_mul_of_nonneg_left ih hc
    have key : (1 - 2 / ((n : ℝ) + 2)) * (2 * L / ((n : ℝ) + 2)) +
        L / 2 * (2 / ((n : ℝ) + 2)) ^ 2 = 2 * L * ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 := by
      field_simp
      ring
    have key2 : 2 * L * ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 ≤ 2 * L / ((n : ℝ) + 1 + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

/-- `O(log n / n)` solution of the Frank–Wolfe recursion with equal weights `1/(n+1)`:
`n h_n ≤ (L/2) H_n` with `H_n` the harmonic number. -/
private theorem mul_le_harmonic_of_recursion {h : ℕ → ℝ} {L : ℝ}
    (hrec : ∀ n : ℕ, h (n + 1) ≤ (1 - 1 / ((n : ℝ) + 1)) * h n +
      L / 2 * (1 / ((n : ℝ) + 1)) ^ 2) :
    ∀ n : ℕ, (n : ℝ) * h n ≤ L / 2 * (harmonic n : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hrec n) hpos.le
    have e1 : ((n : ℝ) + 1) * ((1 - 1 / ((n : ℝ) + 1)) * h n +
        L / 2 * (1 / ((n : ℝ) + 1)) ^ 2) = (n : ℝ) * h n + L / 2 * ((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    rw [harmonic_succ]
    push_cast
    linarith

private theorem le_log_div_of_recursion {h : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hrec : ∀ n : ℕ, h (n + 1) ≤ (1 - 1 / ((n : ℝ) + 1)) * h n +
      L / 2 * (1 / ((n : ℝ) + 1)) ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    h n ≤ L * (1 + Real.log n) / (2 * n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := mul_le_harmonic_of_recursion hrec n
  have h2 : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]

private theorem tendsto_log_div_bound (L : ℝ) :
    Tendsto (fun n : ℕ ↦ L * (1 + Real.log n) / (2 * n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogn : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsum := (hinv.add hlogn).const_mul (L / 2)
  simp only [add_zero, mul_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

private theorem tendsto_two_div_bound (L : ℝ) :
    Tendsto (fun n : ℕ ↦ 2 * L / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using ht.const_mul (2 * L)

private theorem tendsto_log_div_K_bound (L : ℝ) :
    Tendsto (fun K : ℕ ↦ L * (2 + Real.log K) / K) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogn : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hsum := (hinv.add hlogn).const_mul L
  simp only [add_zero, mul_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  field_simp

/-- Telescoping of the descent inequality over a window. -/
private theorem add_sum_le_of_descent {h g α : ℕ → ℝ} {L : ℝ}
    (hstep : ∀ n, h (n + 1) ≤ h n - α n * g n + L / 2 * α n ^ 2) (N m : ℕ) :
    h (N + m) + ∑ k ∈ Finset.range m, α (N + k) * g (N + k) ≤
      h N + L / 2 * ∑ k ∈ Finset.range m, α (N + k) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc N m 1]
    have := hstep (N + m)
    linarith

/-- If a positively weighted average of `g` over a window is at most `c`, some term is. -/
private theorem exists_le_of_weighted_sum_le {g α : ℕ → ℝ} {N m : ℕ} {c : ℝ}
    (hm : 1 ≤ m)
    (hα : ∀ k, 0 < α k)
    (hsum : ∑ k ∈ Finset.range m, α (N + k) * g (N + k) ≤
      c * ∑ k ∈ Finset.range m, α (N + k)) :
    ∃ k < m, g (N + k) ≤ c := by
  by_contra hcon
  push Not at hcon
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  have hpos : 0 < ∑ k ∈ Finset.range m, α (N + k) * (g (N + k) - c) :=
    Finset.sum_pos (fun k hk ↦ mul_pos (hα _) (sub_pos.mpr (hcon k (Finset.mem_range.mp hk))))
      hne
  have heq : ∑ k ∈ Finset.range m, α (N + k) * (g (N + k) - c) =
      ∑ k ∈ Finset.range m, α (N + k) * g (N + k) -
        c * ∑ k ∈ Finset.range m, α (N + k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- Best-iterate gap bound on the window `[K, 2K]` for weights `2/(k+2)`. -/
private theorem exists_gap_le_two_div {h g : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ n, 0 ≤ h n)
    (hstep : ∀ n, h (n + 1) ≤ h n - 2 / ((n : ℝ) + 2) * g n +
      L / 2 * (2 / ((n : ℝ) + 2)) ^ 2)
    (hrate : ∀ n, 1 ≤ n → h n ≤ 2 * L / ((n : ℝ) + 2)) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), g k ≤ 4 * L / ((K : ℝ) + 2) := by
  set α : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 2)
  have hα : ∀ k, 0 < α k := fun k ↦ by positivity
  have htel := add_sum_le_of_descent (α := α) (g := g) (h := h) hstep K (K + 1)
  have hKpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hsq : ∑ k ∈ Finset.range (K + 1), α (K + k) ^ 2 ≤ 4 / ((K : ℝ) + 2) := by
    calc ∑ k ∈ Finset.range (K + 1), α (K + k) ^ 2
        ≤ ∑ _k ∈ Finset.range (K + 1), (2 / ((K : ℝ) + 2)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : α (K + k) ≤ 2 / ((K : ℝ) + 2) := by
            simp only [α]
            push_cast
            exact div_le_div_of_nonneg_left (by norm_num) hKpos
              (by linarith [k.cast_nonneg (α := ℝ)])
          exact pow_le_pow_left₀ (hα _).le hle 2
      _ = ((K : ℝ) + 1) * (4 / ((K : ℝ) + 2) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
          ring
      _ ≤ 4 / ((K : ℝ) + 2) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hKpos]
          nlinarith
  have hsum1 : 1 ≤ ∑ k ∈ Finset.range (K + 1), α (K + k) := by
    calc (1 : ℝ) = ∑ _k ∈ Finset.range (K + 1), 1 / ((K : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ ∑ k ∈ Finset.range (K + 1), α (K + k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : (k : ℝ) ≤ K := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [α]
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hrK := hrate K hK
  have hh2 := hh (K + (K + 1))
  have hc : 0 ≤ 4 * L / ((K : ℝ) + 2) := by positivity
  obtain ⟨k, hk, hgk⟩ := exists_le_of_weighted_sum_le (g := g) (N := K) (m := K + 1)
    (c := 4 * L / ((K : ℝ) + 2)) (by omega) hα (by
      have e : 2 * L / ((K : ℝ) + 2) + L / 2 * (4 / ((K : ℝ) + 2)) =
          4 * L / ((K : ℝ) + 2) := by
        field_simp
        ring
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ L / 2),
        mul_le_mul_of_nonneg_left hsum1 hc])
  exact ⟨K + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgk⟩

/-- Best-iterate gap bound on the window `[K, 2K]` for equal weights `1/(k+1)`. -/
private theorem exists_gap_le_inv_succ {h g : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ n, 0 ≤ h n)
    (hstep : ∀ n, h (n + 1) ≤ h n - 1 / ((n : ℝ) + 1) * g n +
      L / 2 * (1 / ((n : ℝ) + 1)) ^ 2)
    (hrate : ∀ n, 1 ≤ n → h n ≤ L * (1 + Real.log n) / (2 * n)) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), g k ≤ L * (2 + Real.log K) / K := by
  set α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα : ∀ k, 0 < α k := fun k ↦ by positivity
  have htel := add_sum_le_of_descent (α := α) (g := g) (h := h) hstep K (K + 1)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsq : ∑ k ∈ Finset.range (K + 1), α (K + k) ^ 2 ≤ 1 / ((K : ℝ) + 1) := by
    calc ∑ k ∈ Finset.range (K + 1), α (K + k) ^ 2
        ≤ ∑ _k ∈ Finset.range (K + 1), (1 / ((K : ℝ) + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : α (K + k) ≤ 1 / ((K : ℝ) + 1) := by
            simp only [α]
            push_cast
            exact div_le_div_of_nonneg_left (by norm_num) hKpos
              (by linarith [k.cast_nonneg (α := ℝ)])
          exact pow_le_pow_left₀ (hα _).le hle 2
      _ = 1 / ((K : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  have hsum1 : 1 / 2 ≤ ∑ k ∈ Finset.range (K + 1), α (K + k) := by
    calc (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) * (1 / (2 * (K : ℝ) + 1)) := by
          rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
      _ = ∑ _k ∈ Finset.range (K + 1), 1 / (2 * (K : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ k ∈ Finset.range (K + 1), α (K + k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : (k : ℝ) ≤ K := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [α]
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hrK := hrate K hK
  have hh2 := hh (K + (K + 1))
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hc : 0 ≤ L * (2 + Real.log K) / K := by positivity
  have hbound : L * (1 + Real.log K) / (2 * K) + L / 2 * (1 / ((K : ℝ) + 1)) ≤
      L * (2 + Real.log K) / K / 2 := by
    have e1 : L / 2 * (1 / ((K : ℝ) + 1)) ≤ L / 2 * (1 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (by linarith)) (by linarith)
    have e2 : L * (1 + Real.log K) / (2 * K) + L / 2 * (1 / (K : ℝ)) =
        L * (2 + Real.log K) / K / 2 := by
      field_simp
      ring
    linarith
  obtain ⟨k, hk, hgk⟩ := exists_le_of_weighted_sum_le (g := g) (N := K) (m := K + 1)
    (c := L * (2 + Real.log K) / K) (by omega) hα (by
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ L / 2),
        mul_le_mul_of_nonneg_left hsum1 hc])
  exact ⟨K + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgk⟩

/-- Extract a strictly monotone subsequence along which `g (φ m) ≤ b (φ' m)` and
`g (φ m) → 0` when every window `[K, 2K]` contains a point with `g k ≤ b K` and `b K → 0`. -/
private theorem exists_subseq_tendsto_zero {g b : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hwin : ∀ K : ℕ, 1 ≤ K → ∃ k ∈ Finset.Icc K (2 * K), g k ≤ b K)
    (hb : Tendsto b atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ g (φ m)) atTop (𝓝 0) := by
  have hstep : ∀ N : ℕ, ∃ k ≥ N + 1, g k ≤ b (N + 1) := by
    intro N
    obtain ⟨k, hk, hgk⟩ := hwin (N + 1) (by omega)
    exact ⟨k, (Finset.mem_Icc.mp hk).1, hgk⟩
  let Kseq : ℕ → ℕ := Nat.rec 1 (fun _ K ↦ (hstep K).choose + 1)
  let φ : ℕ → ℕ := fun m ↦ (hstep (Kseq m)).choose
  have hK_le : ∀ m, Kseq m + 1 ≤ φ m := fun m ↦ (hstep (Kseq m)).choose_spec.1
  have hK_ge : ∀ m, 1 ≤ Kseq m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      change 1 ≤ (hstep (Kseq m)).choose + 1
      omega
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    change φ m < φ (m + 1)
    have h1 := hK_le (m + 1)
    have h2 : Kseq (m + 1) = φ m + 1 := rfl
    omega
  have hφ_ge : ∀ m, m + 1 ≤ φ m := by
    intro m
    induction m with
    | zero =>
      have h0 := hK_le 0
      change 1 + 1 ≤ φ 0 at h0
      omega
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ_strict (Nat.lt_succ_self m)))
  have hK_tend : Tendsto (fun m ↦ Kseq m + 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ ?_⟩
    cases m with
    | zero =>
      have : N = 0 := by omega
      subst this
      change 0 ≤ 1 + 1
      omega
    | succ m =>
      have h1 : m + 1 ≤ φ m := hφ_ge m
      change N ≤ φ m + 1 + 1
      omega
  have hb' : Tendsto (fun m ↦ b (Kseq m + 1)) atTop (𝓝 0) := hb.comp hK_tend
  have hle : ∀ m, g (φ m) ≤ b (Kseq m + 1) := fun m ↦ (hstep (Kseq m)).choose_spec.2
  exact ⟨φ, hφ_strict, squeeze_zero (fun m ↦ hg (φ m)) hle hb'⟩

end RealRecursions

section ContinuousStateFictitiousPlay

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [Nonempty A] [MeasurableSpace A] [BorelSpace A]

/-- Classical equal-weight fictitious-play step size `1 / (n + 1)`. -/
def equalWeightSchedule (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Canonical Frank–Wolfe step size `2 / (n + 2)`. -/
def twoDivSchedule (n : ℕ) : ℝ := 2 / ((n : ℝ) + 2)

private theorem equalWeightSchedule_mem_Icc (n : ℕ) :
    equalWeightSchedule n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold equalWeightSchedule; positivity, ?_⟩
  unfold equalWeightSchedule
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

private theorem twoDivSchedule_mem_Icc (n : ℕ) : twoDivSchedule n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold twoDivSchedule; positivity, ?_⟩
  unfold twoDivSchedule
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

/-- Measurable Bellman-optimal stationary policy against a frozen population `μ`. -/
def bestResponsePolicy (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) : X → A :=
  (exists_measurable_optimal_policy G μ).choose

private theorem measurable_bestResponsePolicy (G : ContinuousStateMFG X A)
    (μ : ProbabilityMeasure X) :
    Measurable (bestResponsePolicy G μ) :=
  (exists_measurable_optimal_policy G μ).choose_spec.1

private theorem bestResponsePolicy_optimal (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (x : X) :
    bellmanQ G μ (representativeValue G μ) x (bestResponsePolicy G μ x) =
      representativeValue G μ x :=
  (exists_measurable_optimal_policy G μ).choose_spec.2 x

/-- Best-response discounted occupancy measure against a frozen population `μ`, constructed from a
Borel-measurable Bellman-optimal stationary policy. -/
def bestResponseOccupancy (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (X × A) :=
  policyOccupancy G μ (bestResponsePolicy G μ)
    (exists_measurable_optimal_policy G μ).choose_spec.1

private theorem bestResponseOccupancy_isDiscountedOccupancy (G : ContinuousStateMFG X A)
    (μ : ProbabilityMeasure X) :
    IsDiscountedOccupancy G μ (bestResponseOccupancy G μ) :=
  policyOccupancy_isDiscountedOccupancy G μ (bestResponsePolicy G μ)
    (measurable_bestResponsePolicy G μ)

private theorem bestResponseOccupancy_cost_eq (G : ContinuousStateMFG X A)
    (μ : ProbabilityMeasure X) :
    ∫ p, G.cost p.1 p.2 μ ∂(bestResponseOccupancy G μ : Measure (X × A)) =
      (1 - G.discount) * ∫ x, representativeValue G μ x ∂(G.init : Measure X) := by
  have hcont_c : Continuous fun p : X × A ↦ G.cost p.1 p.2 μ :=
    G.cost_continuous.comp (continuous_id.prodMk continuous_const)
  change ∫ p, G.cost p.1 p.2 μ ∂(policyOccupancy G μ (bestResponsePolicy G μ)
    (measurable_bestResponsePolicy G μ) : Measure (X × A)) = _
  rw [policyOccupancy_integral_eq G μ _ _ hcont_c]
  exact historyReturn_stationary_optimal_eq G μ (measurable_bestResponsePolicy G μ)
    (bestResponsePolicy_optimal G μ)

private theorem bestResponseOccupancy_cost_le (G : ContinuousStateMFG X A)
    (μ : ProbabilityMeasure X)
    {ν : ProbabilityMeasure (X × A)} (hν : IsDiscountedOccupancy G μ ν) :
    ∫ p, G.cost p.1 p.2 μ ∂(bestResponseOccupancy G μ : Measure (X × A)) ≤
      ∫ p, G.cost p.1 p.2 μ ∂(ν : Measure (X × A)) := by
  rw [bestResponseOccupancy_cost_eq G μ]
  exact occupancy_cost_ge_representativeValue G μ hν

/-- Continuous-state fictitious play on discounted occupancy measures:
`ν_{n+1} = (1 - α_n) ν_n + α_n bestResponseOccupancy G (marginalX ν_n)`. -/
def continuousFictitiousPlay (G : ContinuousStateMFG X A) (α : ℕ → ℝ)
    (ν₀ : ProbabilityMeasure (X × A)) : ℕ → ProbabilityMeasure (X × A) :=
  measureFrankWolfe (fun m ↦ bestResponseOccupancy G (marginalX m)) α ν₀

/-- Frozen best-response exploitability gap of an occupancy measure `ν`:
`∫ c(·, ·, marginalX ν) dν - (1 - γ) ∫ V_{marginalX ν} dμ₀`. -/
def exploitability (G : ContinuousStateMFG X A) (ν : ProbabilityMeasure (X × A)) : ℝ :=
  ∫ p, G.cost p.1 p.2 (marginalX ν) ∂(ν : Measure (X × A)) -
    (1 - G.discount) * ∫ x, representativeValue G (marginalX ν) x ∂(G.init : Measure X)

private theorem continuous_exploitability (G : ContinuousStateMFG X A) :
    Continuous (exploitability G) := by
  have h1 : Continuous fun ν : ProbabilityMeasure (X × A) ↦
      ∫ p, G.cost p.1 p.2 (marginalX ν) ∂(ν : Measure (X × A)) :=
    (continuous_cost_integral G).comp (continuous_marginalX.prodMk continuous_id)
  have h2 : Continuous fun ν : ProbabilityMeasure (X × A) ↦
      (1 - G.discount) * ∫ x, representativeValue G (marginalX ν) x ∂(G.init : Measure X) := by
    have hint_v : Continuous fun v : C(X, ℝ) ↦ ∫ x, v x ∂(G.init : Measure X) :=
      (continuous_integral_param (Z := C(X, ℝ)) (W := X) continuous_eval).comp
        (continuous_id.prodMk continuous_const)
    exact continuous_const.mul
      (hint_v.comp ((continuous_representativeValue G).comp continuous_marginalX))
  exact h1.sub h2

private theorem exploitability_nonneg (G : ContinuousStateMFG X A)
    {ν : ProbabilityMeasure (X × A)}
    (hν : IsDiscountedOccupancy G (marginalX ν) ν) : 0 ≤ exploitability G ν :=
  sub_nonneg.mpr (occupancy_cost_ge_representativeValue G (marginalX ν) hν)

private theorem exploitability_eq_zero_iff_equilibrium (G : ContinuousStateMFG X A)
    {ν : ProbabilityMeasure (X × A)} (hν : IsDiscountedOccupancy G (marginalX ν) ν) :
    exploitability G ν = 0 ↔ IsContinuousMFGEquilibrium G (marginalX ν) ν := by
  rw [continuous_mfg_equilibrium_iff_bellman G (marginalX ν) ν]
  have h0 := exploitability_nonneg G hν
  simp only [exploitability] at h0 ⊢
  constructor
  · intro heq
    exact ⟨trivial, hν, by linarith⟩
  · rintro ⟨_, _, hle⟩
    linarith

private theorem historyReturn_le_add_exploitability (G : ContinuousStateMFG X A)
    (ν : ProbabilityMeasure (X × A)) (σ : HistoryPolicy X A) :
    ∫ p, G.cost p.1 p.2 (marginalX ν) ∂(ν : Measure (X × A)) ≤
      historyReturn G (marginalX ν) σ + exploitability G ν := by
  have hbell := bellman_verification_history G (marginalX ν) σ
  simp only [exploitability]
  linarith

end ContinuousStateFictitiousPlay

section LiftMixtureSmooth

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

/-- State-space mixture smoothness lifts through the state marginal to any set of state-action
distributions. -/
private theorem isMixtureSmooth_liftField {F : ProbabilityMeasure X → X → ℝ}
    (hF : ∀ μ, Measurable (F μ)) {L : ℝ}
    (hsm : IsMixtureSmooth F univ L) (𝒞 : Set (ProbabilityMeasure (X × A))) :
    IsMixtureSmooth (liftField (A := A) F) 𝒞 L := by
  intro ν₁ ν₂ _ _ t ht
  have hm : ∀ s ∈ Icc (0 : ℝ) 1,
      mixtureSlope (liftField (A := A) F) ν₁ ν₂ s =
        mixtureSlope F (marginalX ν₁) (marginalX ν₂) s := by
    intro s hs
    simp only [mixtureSlope, liftField]
    rw [marginalX_probMix ν₁ ν₂ hs, integral_comp_fst_eq ν₂ (hF _),
      integral_comp_fst_eq ν₁ (hF _)]
  rw [hm t ht, hm 0 ⟨le_rfl, zero_le_one⟩]
  exact hsm (mem_univ _) (mem_univ _) t ht

end LiftMixtureSmooth

section ContinuousStateFictitiousPlay2

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [Nonempty A] [MeasurableSpace A] [BorelSpace A]

private theorem isMixtureSmooth_nonneg {Z : Type*} [MeasurableSpace Z]
    {F : ProbabilityMeasure Z → Z → ℝ} {𝒞 : Set (ProbabilityMeasure Z)}
    (h𝒞 : 𝒞.Nonempty) {L : ℝ} (hsm : IsMixtureSmooth F 𝒞 L) : 0 ≤ L := by
  obtain ⟨μ, hμ⟩ := h𝒞
  have h := hsm hμ hμ 1 ⟨zero_le_one, le_rfl⟩
  simp only [mixtureSlope, probMix_zero, probMix_one, sub_self, mul_one] at h
  exact h

section PotentialGameConvergence

variable (G : ContinuousStateMFG X A) {c₀ : X × A → ℝ} {Φ : ProbabilityMeasure X → ℝ}
  {F : ProbabilityMeasure X → X → ℝ}

private theorem frozenCost_liftField_eq (hG : IsContinuousPotentialMFG G c₀ Φ F)
    (m ρ : ProbabilityMeasure (X × A)) :
    frozenCost c₀ (liftField (A := A) F) m ρ =
      ∫ p, G.cost p.1 p.2 (marginalX m) ∂(ρ : Measure (X × A)) := by
  have h1 := integrable_of_continuous_compact hG.continuous_c₀ ρ
  have h2 := integrable_of_continuous_compact
    ((hG.continuous_field (marginalX m)).comp continuous_fst) ρ
  simp only [frozenCost, liftField]
  change ∫ z, c₀ z ∂(ρ : Measure (X × A)) +
      ∫ z, (F (marginalX m) ∘ Prod.fst) z ∂(ρ : Measure (X × A)) = _
  rw [← integral_add h1 h2]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [Function.comp_apply, hG.cost_eq, Prod.mk.eta]

private theorem isBestResponseMap_bestResponseOccupancy
    (hG : IsContinuousPotentialMFG G c₀ Φ F) :
    IsBestResponseMap c₀ (liftField (A := A) F)
      {ν : ProbabilityMeasure (X × A) | IsDiscountedOccupancy G G.init ν}
      (fun m ↦ bestResponseOccupancy G (marginalX m)) := by
  intro m _
  refine ⟨?_, fun ρ hρ ↦ ?_⟩
  · change IsDiscountedOccupancy G G.init (bestResponseOccupancy G (marginalX m))
    rw [isDiscountedOccupancy_congr G hG.transition_indep G.init (marginalX m)]
    exact bestResponseOccupancy_isDiscountedOccupancy G (marginalX m)
  · rw [frozenCost_liftField_eq G hG m, frozenCost_liftField_eq G hG m]
    have hρ' : IsDiscountedOccupancy G (marginalX m) ρ := by
      rwa [isDiscountedOccupancy_congr G hG.transition_indep (marginalX m) G.init]
    exact bestResponseOccupancy_cost_le G (marginalX m) hρ'

private theorem frankWolfeGap_bestResponseOccupancy (hG : IsContinuousPotentialMFG G c₀ Φ F)
    (ν : ProbabilityMeasure (X × A)) :
    frankWolfeGap c₀ (liftField (A := A) F) (fun m ↦ bestResponseOccupancy G (marginalX m)) ν =
      exploitability G ν := by
  simp only [frankWolfeGap, exploitability, frozenCost_liftField_eq G hG,
    bestResponseOccupancy_cost_eq]

private theorem continuousFictitiousPlay_isDiscountedOccupancy
    (hG : IsContinuousPotentialMFG G c₀ Φ F)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) {ν₀ : ProbabilityMeasure (X × A)}
    (hν₀ : IsDiscountedOccupancy G G.init ν₀) (n : ℕ) :
    IsDiscountedOccupancy G G.init (continuousFictitiousPlay G α ν₀ n) :=
  measureFrankWolfe_mem (isMixtureConvex_occupancy G G.init)
    (isBestResponseMap_bestResponseOccupancy G hG) hα hν₀ n

private theorem continuousFictitiousPlay_recursion_setup (hG : IsContinuousPotentialMFG G c₀ Φ F)
    (hmono : IsLasryLionsMonotone F univ) {L : ℝ} (hsm : IsMixtureSmooth F univ L)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {ν₀ z : ProbabilityMeasure (X × A)}
    (hν₀ : IsDiscountedOccupancy G G.init ν₀) (hz : IsDiscountedOccupancy G G.init z) :
    (∀ n, potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ (n + 1)) -
        potentialValue Φ c₀ z ≤
      (1 - α n) * (potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ n) -
        potentialValue Φ c₀ z) + L / 2 * α n ^ 2) ∧
    (∀ n, potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ (n + 1)) -
        potentialValue Φ c₀ z ≤
      (potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ n) - potentialValue Φ c₀ z) -
        α n * exploitability G (continuousFictitiousPlay G α ν₀ n) + L / 2 * α n ^ 2) := by
  let 𝒞 : Set (ProbabilityMeasure (X × A)) := {ν | IsDiscountedOccupancy G G.init ν}
  have h𝒞 : IsMixtureConvex 𝒞 := isMixtureConvex_occupancy G G.init
  have hE : HasMixtureDerivative (fun ν ↦ Φ (marginalX ν)) (liftField (A := A) F) 𝒞 :=
    hasMixtureDerivative_liftField hG.hasMixtureDerivative 𝒞
  have hc₀ : ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure (X × A)) := fun ν _ ↦
    integrable_of_continuous_compact hG.continuous_c₀ ν
  have hmono_l : IsLasryLionsMonotone (liftField (A := A) F) 𝒞 :=
    isLasryLionsMonotone_liftField hG.measurable_field hmono 𝒞
  have hsm_l : IsMixtureSmooth (liftField (A := A) F) 𝒞 L :=
    isMixtureSmooth_liftField hG.measurable_field hsm 𝒞
  have hbr := isBestResponseMap_bestResponseOccupancy G hG
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa only [potentialValue, continuousFictitiousPlay] using
      measureFrankWolfe_recursion hE hc₀ h𝒞 hmono_l hsm_l hbr hα hν₀ hz n
  · have hstep := measureFrankWolfe_potential_succ_le hE hc₀ h𝒞 hsm_l hbr hα hν₀ n
    rw [frankWolfeGap_bestResponseOccupancy G hG] at hstep
    change potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ (n + 1)) ≤
      potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ n) -
        α n * exploitability G (continuousFictitiousPlay G α ν₀ n) + L / 2 * α n ^ 2 at hstep
    linarith

/-- **O(1/n) potential convergence for weighted continuous-state fictitious play (`20.16`,
`[cardaliaguet2017]`).**
For a continuous-state discounted potential MFG with Lasry–Lions monotone and `L`-mixture-smooth
coupling, discounted occupancy fictitious play with Frank–Wolfe weights `2/(n+2)` achieves
`potentialValue Φ c₀ (ν n) - potentialValue Φ c₀ z ≤ 2 L / (n + 2)` against every feasible
occupancy comparator `z`.
This differs from `[cardaliaguet2017]` by operating on discounted state-action occupancy measures
over compact Polish spaces with weights `2/(n+2)` rather than finite-horizon PDE densities with
equal weights. -/
@[main_result, cite cardaliaguet2017
    "Theorem 3.1 (Fictitious play convergence for potential MFGs)" (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Potential error at most 2 L / (n + 2) for occupancy weights 2/(n+2)")]
theorem continuousFictitiousPlay_potential_le_two_div (hG : IsContinuousPotentialMFG G c₀ Φ F)
    (hmono : IsLasryLionsMonotone F univ) {L : ℝ} (hsm : IsMixtureSmooth F univ L)
    {ν₀ z : ProbabilityMeasure (X × A)} (hν₀ : IsDiscountedOccupancy G G.init ν₀)
    (hz : IsDiscountedOccupancy G G.init z) {n : ℕ} (hn : 1 ≤ n) :
    potentialValue Φ c₀ (continuousFictitiousPlay G twoDivSchedule ν₀ n) -
        potentialValue Φ c₀ z ≤ 2 * L / ((n : ℝ) + 2) := by
  have hL : 0 ≤ L := isMixtureSmooth_nonneg
    (⟨(Measure.dirac (Classical.arbitrary X)).toProbabilityMeasure, mem_univ _⟩) hsm
  have hrec := (continuousFictitiousPlay_recursion_setup G hG hmono hsm
    twoDivSchedule_mem_Icc hν₀ hz).1
  exact le_two_div_of_recursion
    (h := fun k ↦ potentialValue Φ c₀ (continuousFictitiousPlay G twoDivSchedule ν₀ k) -
      potentialValue Φ c₀ z) hL (by simpa only [twoDivSchedule] using hrec) n hn

/-- **O(log n / n) potential convergence for equal-weight continuous-state fictitious play
(`20.16`, `[cardaliaguet2017]`).**
For a continuous-state discounted potential MFG with Lasry–Lions monotone and `L`-mixture-smooth
coupling, classical equal-weight occupancy fictitious play with weights `1/(n+1)` achieves
`potentialValue Φ c₀ (ν n) - potentialValue Φ c₀ z ≤ L (1 + log n) / (2 n)` (`n ≥ 1`),
so the potential error tends to `0`.
This differs from `[cardaliaguet2017]` by giving an explicit `O(log n / n)` rate for discounted
state-action occupancy averages on compact Polish spaces without PDE regularity. -/
@[main_result, cite cardaliaguet2017
    "Theorem 3.1 (Equal-weight fictitious play for potential MFGs)" (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Potential error at most L (1 + log n) / (2 n) for equal weights 1/(n+1)")]
theorem continuousFictitiousPlay_potential_le_inv_succ (hG : IsContinuousPotentialMFG G c₀ Φ F)
    (hmono : IsLasryLionsMonotone F univ) {L : ℝ} (hsm : IsMixtureSmooth F univ L)
    {ν₀ z : ProbabilityMeasure (X × A)} (hν₀ : IsDiscountedOccupancy G G.init ν₀)
    (hz : IsDiscountedOccupancy G G.init z) {n : ℕ} (hn : 1 ≤ n) :
    potentialValue Φ c₀ (continuousFictitiousPlay G equalWeightSchedule ν₀ n) -
        potentialValue Φ c₀ z ≤ L * (1 + Real.log n) / (2 * n) := by
  have hL : 0 ≤ L := isMixtureSmooth_nonneg
    (⟨(Measure.dirac (Classical.arbitrary X)).toProbabilityMeasure, mem_univ _⟩) hsm
  have hrec := (continuousFictitiousPlay_recursion_setup G hG hmono hsm
    equalWeightSchedule_mem_Icc hν₀ hz).1
  exact le_log_div_of_recursion
    (h := fun k ↦ potentialValue Φ c₀
        (continuousFictitiousPlay G equalWeightSchedule ν₀ k) -
      potentialValue Φ c₀ z)
    hL (by simpa only [equalWeightSchedule] using hrec) hn

/-- **Best-iterate exploitability and full-history deviation bound for weighted fictitious play
(`20.16`, `[cardaliaguet2017]`).**
On every window `[K, 2K]` (`K ≥ 1`), weighted continuous-state fictitious play (`2/(n+2)`)
visits an occupancy `ν k` whose frozen best-response exploitability and full-history deviation
gain against every `HistoryPolicy X A` are at most `4 L / (K + 2)`.
This differs from `[cardaliaguet2017]` by giving a non-asymptotic `O(1/K)` best-iterate
exploitability and full-history verification bound in the discounted occupancy formulation. -/
@[main_result, cite cardaliaguet2017
    "Section 3 (Best-response exploitability under fictitious play)" (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := bestIterate)
    (rate := "Exploitability and full-history deviation gap at most 4 L / (K + 2) in [K, 2K]")]
theorem continuousFictitiousPlay_exists_exploitability_le_two_div
    (hG : IsContinuousPotentialMFG G c₀ Φ F) (hΦ : Continuous Φ)
    (hmono : IsLasryLionsMonotone F univ) {L : ℝ} (hsm : IsMixtureSmooth F univ L)
    {ν₀ : ProbabilityMeasure (X × A)} (hν₀ : IsDiscountedOccupancy G G.init ν₀)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K),
      exploitability G (continuousFictitiousPlay G twoDivSchedule ν₀ k) ≤
        4 * L / ((K : ℝ) + 2) ∧
      ∀ σ : HistoryPolicy X A,
        ∫ p, G.cost p.1 p.2 (marginalX (continuousFictitiousPlay G twoDivSchedule ν₀ k))
            ∂(continuousFictitiousPlay G twoDivSchedule ν₀ k : Measure (X × A)) ≤
          historyReturn G (marginalX (continuousFictitiousPlay G twoDivSchedule ν₀ k)) σ +
            4 * L / ((K : ℝ) + 2) := by
  obtain ⟨z, hz, hz_min, _⟩ := hG.exists_equilibrium hΦ G.init
  have hL : 0 ≤ L := isMixtureSmooth_nonneg
    (⟨(Measure.dirac (Classical.arbitrary X)).toProbabilityMeasure, mem_univ _⟩) hsm
  have hstep := (continuousFictitiousPlay_recursion_setup G hG hmono hsm
    twoDivSchedule_mem_Icc hν₀ hz).2
  have hh : ∀ n,
      0 ≤ potentialValue Φ c₀ (continuousFictitiousPlay G twoDivSchedule ν₀ n) -
        potentialValue Φ c₀ z := fun n ↦ sub_nonneg.mpr
    (hz_min (continuousFictitiousPlay_isDiscountedOccupancy G hG twoDivSchedule_mem_Icc hν₀ n))
  have hrate : ∀ n, 1 ≤ n →
      potentialValue Φ c₀ (continuousFictitiousPlay G twoDivSchedule ν₀ n) -
        potentialValue Φ c₀ z ≤ 2 * L / ((n : ℝ) + 2) := fun n hn ↦
    continuousFictitiousPlay_potential_le_two_div G hG hmono hsm hν₀ hz hn
  obtain ⟨k, hk, hgap⟩ := exists_gap_le_two_div hL hh
    (by simpa only [twoDivSchedule] using hstep) hrate hK
  refine ⟨k, hk, hgap, fun σ ↦ ?_⟩
  linarith [historyReturn_le_add_exploitability G
    (continuousFictitiousPlay G twoDivSchedule ν₀ k) σ]

/-- **Best-iterate exploitability and full-history deviation bound for equal-weight fictitious play
(`20.16`, `[cardaliaguet2017]`).**
On every window `[K, 2K]` (`K ≥ 1`), equal-weight continuous-state fictitious play (`1/(n+1)`)
visits an occupancy `ν k` whose frozen best-response exploitability and full-history deviation
gain against every `HistoryPolicy X A` are at most `L (2 + log K) / K`.
This differs from `[cardaliaguet2017]` by giving an explicit `O(log K / K)` best-iterate
exploitability and full-history verification bound in the discounted occupancy formulation. -/
@[main_result, cite cardaliaguet2017
    "Section 3 (Equal-weight fictitious play exploitability)" (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := bestIterate)
    (rate := "Exploitability and full-history deviation gap at most L (2 + log K) / K in [K, 2K]")]
theorem continuousFictitiousPlay_exists_exploitability_le_inv_succ
    (hG : IsContinuousPotentialMFG G c₀ Φ F) (hΦ : Continuous Φ)
    (hmono : IsLasryLionsMonotone F univ) {L : ℝ} (hsm : IsMixtureSmooth F univ L)
    {ν₀ : ProbabilityMeasure (X × A)} (hν₀ : IsDiscountedOccupancy G G.init ν₀)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K),
      exploitability G (continuousFictitiousPlay G equalWeightSchedule ν₀ k) ≤
        L * (2 + Real.log K) / K ∧
      ∀ σ : HistoryPolicy X A,
        ∫ p, G.cost p.1 p.2 (marginalX (continuousFictitiousPlay G equalWeightSchedule ν₀ k))
            ∂(continuousFictitiousPlay G equalWeightSchedule ν₀ k : Measure (X × A)) ≤
          historyReturn G (marginalX (continuousFictitiousPlay G equalWeightSchedule ν₀ k)) σ +
            L * (2 + Real.log K) / K := by
  obtain ⟨z, hz, hz_min, _⟩ := hG.exists_equilibrium hΦ G.init
  have hL : 0 ≤ L := isMixtureSmooth_nonneg
    (⟨(Measure.dirac (Classical.arbitrary X)).toProbabilityMeasure, mem_univ _⟩) hsm
  have hstep := (continuousFictitiousPlay_recursion_setup G hG hmono hsm
    equalWeightSchedule_mem_Icc hν₀ hz).2
  have hh : ∀ n,
      0 ≤ potentialValue Φ c₀ (continuousFictitiousPlay G equalWeightSchedule ν₀ n) -
        potentialValue Φ c₀ z := fun n ↦ sub_nonneg.mpr
    (hz_min
      (continuousFictitiousPlay_isDiscountedOccupancy G hG equalWeightSchedule_mem_Icc hν₀ n))
  have hrate : ∀ n, 1 ≤ n →
      potentialValue Φ c₀ (continuousFictitiousPlay G equalWeightSchedule ν₀ n) -
        potentialValue Φ c₀ z ≤ L * (1 + Real.log n) / (2 * n) := fun n hn ↦
    continuousFictitiousPlay_potential_le_inv_succ G hG hmono hsm hν₀ hz hn
  obtain ⟨k, hk, hgap⟩ := exists_gap_le_inv_succ hL hh
    (by simpa only [equalWeightSchedule] using hstep) hrate hK
  refine ⟨k, hk, hgap, fun σ ↦ ?_⟩
  linarith [historyReturn_le_add_exploitability G
    (continuousFictitiousPlay G equalWeightSchedule ν₀ k) σ]

private theorem equilibrium_convergence_of_bounds
    (hG : IsContinuousPotentialMFG G c₀ Φ F) (hΦ : Continuous Φ)
    {α bPot bGap : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {ν₀ : ProbabilityMeasure (X × A)} (hν₀ : IsDiscountedOccupancy G G.init ν₀)
    (hpot : ∀ z, IsDiscountedOccupancy G G.init z → ∀ n, 1 ≤ n →
      potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ n) -
        potentialValue Φ c₀ z ≤ bPot n)
    (hbPot : Tendsto bPot atTop (𝓝 0))
    (hwin : ∀ K : ℕ, 1 ≤ K → ∃ k ∈ Finset.Icc K (2 * K),
      exploitability G (continuousFictitiousPlay G α ν₀ k) ≤ bGap K)
    (hbGap : Tendsto bGap atTop (𝓝 0)) :
    (∃ ν_eq : ProbabilityMeasure (X × A),
      IsContinuousMFGEquilibrium G (marginalX ν_eq) ν_eq ∧
      Tendsto (fun n ↦ potentialValue Φ c₀ (continuousFictitiousPlay G α ν₀ n)) atTop
        (𝓝 (potentialValue Φ c₀ ν_eq))) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ exploitability G (continuousFictitiousPlay G α ν₀ (φ m)))
        atTop (𝓝 0) ∧
      ∃ ν_lim : ProbabilityMeasure (X × A),
        MapClusterPt ν_lim atTop (fun m ↦ continuousFictitiousPlay G α ν₀ (φ m)) ∧
        IsContinuousMFGEquilibrium G (marginalX ν_lim) ν_lim) := by
  let ν := continuousFictitiousPlay G α ν₀
  have hmem : ∀ n, IsDiscountedOccupancy G G.init (ν n) :=
    continuousFictitiousPlay_isDiscountedOccupancy G hG hα hν₀
  have hmem_m : ∀ n, IsDiscountedOccupancy G (marginalX (ν n)) (ν n) := fun n ↦
    (isDiscountedOccupancy_congr G hG.transition_indep
      (marginalX (ν n)) G.init (ν n)).mpr (hmem n)
  obtain ⟨ν_eq, hν_eq, hmin, heq⟩ := hG.exists_equilibrium hΦ G.init
  have hsub_tend : Tendsto (fun n ↦ potentialValue Φ c₀ (ν n) - potentialValue Φ c₀ ν_eq)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ sub_nonneg.mpr (hmin (hmem n)))
      (eventually_atTop.mpr ⟨1, fun n hn ↦ hpot ν_eq hν_eq n hn⟩) hbPot
  have hpot_tend : Tendsto (fun n ↦ potentialValue Φ c₀ (ν n)) atTop
      (𝓝 (potentialValue Φ c₀ ν_eq)) := by
    simpa using hsub_tend.add_const (potentialValue Φ c₀ ν_eq)
  obtain ⟨φ, hφ_mono, hgap_tend⟩ := exists_subseq_tendsto_zero
    (fun n ↦ exploitability_nonneg G (hmem_m n)) hwin hbGap
  have hsub_mem : ∀ m,
      ν (φ m) ∈ {ρ : ProbabilityMeasure (X × A) | IsDiscountedOccupancy G G.init ρ} :=
    fun m ↦ hmem (φ m)
  obtain ⟨ν_lim, hν_lim_mem, hclust⟩ :=
    (isCompact_isDiscountedOccupancy G G.init).exists_mapClusterPt_of_frequently (l := atTop)
      (Filter.Frequently.of_forall hsub_mem)
  have hclust_exp :
      MapClusterPt (exploitability G ν_lim) atTop (fun m ↦ exploitability G (ν (φ m))) :=
    hclust.continuousAt_comp (continuous_exploitability G).continuousAt
  have hexp_zero : exploitability G ν_lim = 0 :=
    eq_of_nhds_neBot (x := exploitability G ν_lim) (y := 0)
      (ClusterPt.mono hclust_exp hgap_tend).neBot
  have hν_lim_m : IsDiscountedOccupancy G (marginalX ν_lim) ν_lim :=
    (isDiscountedOccupancy_congr G hG.transition_indep (marginalX ν_lim) G.init ν_lim).mpr
      hν_lim_mem
  have heq_lim : IsContinuousMFGEquilibrium G (marginalX ν_lim) ν_lim :=
    (exploitability_eq_zero_iff_equilibrium G hν_lim_m).mp hexp_zero
  exact ⟨⟨ν_eq, heq, hpot_tend⟩, ⟨φ, hφ_mono, hgap_tend, ν_lim, hclust, heq_lim⟩⟩

/-- **Potential value convergence and subsequential equilibrium convergence for weighted
fictitious play (`20.16`, `[cardaliaguet2017]`).**
When the potential `Φ` is weakly continuous, weighted continuous-state fictitious play (`2/(n+2)`)
drives the potential values of the entire sequence to a constructed equilibrium potential value,
and admits a subsequence along which exploitability converges to `0` and whose weak cluster
points are genuine continuous-state mean-field equilibria.
This differs from `[cardaliaguet2017]` by operating on discounted state-action occupancy measures
over compact Polish spaces and proving weak subsequential equilibrium attainment via Prokhorov
compactness. -/
@[main_result, cite cardaliaguet2017
    "Theorem 3.1 (Convergence of fictitious play for potential MFGs)" (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := subsequential)
    (rate :=
      "Potential converges to equilibrium value; exploitability vanishes along a subsequence")]
theorem continuousFictitiousPlay_tendsto_equilibrium_two_div
    (hG : IsContinuousPotentialMFG G c₀ Φ F) (hΦ : Continuous Φ)
    (hmono : IsLasryLionsMonotone F univ) {L : ℝ} (hsm : IsMixtureSmooth F univ L)
    {ν₀ : ProbabilityMeasure (X × A)} (hν₀ : IsDiscountedOccupancy G G.init ν₀) :
    (∃ ν_eq : ProbabilityMeasure (X × A),
      IsContinuousMFGEquilibrium G (marginalX ν_eq) ν_eq ∧
      Tendsto (fun n ↦ potentialValue Φ c₀ (continuousFictitiousPlay G twoDivSchedule ν₀ n))
        atTop (𝓝 (potentialValue Φ c₀ ν_eq))) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ exploitability G (continuousFictitiousPlay G twoDivSchedule ν₀ (φ m)))
        atTop (𝓝 0) ∧
      ∃ ν_lim : ProbabilityMeasure (X × A),
        MapClusterPt ν_lim atTop
          (fun m ↦ continuousFictitiousPlay G twoDivSchedule ν₀ (φ m)) ∧
        IsContinuousMFGEquilibrium G (marginalX ν_lim) ν_lim) :=
  equilibrium_convergence_of_bounds G hG hΦ twoDivSchedule_mem_Icc hν₀
    (fun _ hz _ hn ↦ continuousFictitiousPlay_potential_le_two_div G hG hmono hsm hν₀ hz hn)
    (tendsto_two_div_bound L)
    (fun _ hK ↦ by
      obtain ⟨k, hk, hgap, _⟩ :=
        continuousFictitiousPlay_exists_exploitability_le_two_div G hG hΦ hmono hsm hν₀ hK
      exact ⟨k, hk, hgap⟩)
    (tendsto_two_div_bound (2 * L) |>.congr fun K ↦ by ring)

/-- **Potential value convergence and subsequential equilibrium convergence for equal-weight
fictitious play (`20.16`, `[cardaliaguet2017]`).**
When the potential `Φ` is weakly continuous, classical equal-weight continuous-state fictitious
play (`1/(n+1)`) drives the potential values of the entire sequence to a constructed equilibrium
potential value, and admits a subsequence along which exploitability converges to `0` and whose
weak cluster points are genuine continuous-state mean-field equilibria.
This differs from `[cardaliaguet2017]` by proving weak subsequential equilibrium attainment and
potential convergence for discounted occupancy measures on compact Polish spaces. -/
@[main_result, cite cardaliaguet2017
    "Theorem 3.1 (Equal-weight fictitious play convergence)" (relation := adapted),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := subsequential)
    (rate :=
      "Potential converges to equilibrium value; exploitability vanishes along a subsequence")]
theorem continuousFictitiousPlay_tendsto_equilibrium_inv_succ
    (hG : IsContinuousPotentialMFG G c₀ Φ F) (hΦ : Continuous Φ)
    (hmono : IsLasryLionsMonotone F univ) {L : ℝ} (hsm : IsMixtureSmooth F univ L)
    {ν₀ : ProbabilityMeasure (X × A)} (hν₀ : IsDiscountedOccupancy G G.init ν₀) :
    (∃ ν_eq : ProbabilityMeasure (X × A),
      IsContinuousMFGEquilibrium G (marginalX ν_eq) ν_eq ∧
      Tendsto
        (fun n ↦ potentialValue Φ c₀ (continuousFictitiousPlay G equalWeightSchedule ν₀ n))
        atTop (𝓝 (potentialValue Φ c₀ ν_eq))) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto
        (fun m ↦ exploitability G (continuousFictitiousPlay G equalWeightSchedule ν₀ (φ m)))
        atTop (𝓝 0) ∧
      ∃ ν_lim : ProbabilityMeasure (X × A),
        MapClusterPt ν_lim atTop
          (fun m ↦ continuousFictitiousPlay G equalWeightSchedule ν₀ (φ m)) ∧
        IsContinuousMFGEquilibrium G (marginalX ν_lim) ν_lim) :=
  equilibrium_convergence_of_bounds G hG hΦ equalWeightSchedule_mem_Icc hν₀
    (fun _ hz _ hn ↦ continuousFictitiousPlay_potential_le_inv_succ G hG hmono hsm hν₀ hz hn)
    (tendsto_log_div_bound L)
    (fun _ hK ↦ by
      obtain ⟨k, hk, hgap, _⟩ :=
        continuousFictitiousPlay_exists_exploitability_le_inv_succ G hG hΦ hmono hsm hν₀ hK
      exact ⟨k, hk, hgap⟩)
    (tendsto_log_div_K_bound L)

end PotentialGameConvergence

end ContinuousStateFictitiousPlay2

end OptimizationDynamics.ContinuousMFG
