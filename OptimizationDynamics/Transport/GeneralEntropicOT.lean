/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.GeneralSinkhorn
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import OptimizationDynamics.Meta.Provenance

/-!
# General Measure-Space Entropic Optimal Transport (23.06)

Entropic optimal transport on arbitrary measurable probability spaces `(α, μ)` and `(β, ν)`
with bounded measurable cost `|c(x, y)| ≤ M` and regularization parameter `ε > 0`, together with
zero-regularization (`ε → 0⁺`) convergence to unregularized optimal transport on general Polish
metric Borel spaces.

Using the bounded measurable Schrödinger potentials `(φ_*, ψ_*)` constructed in `GeneralSinkhorn`,
we establish:
1. **Measure-space KL Pythagorean identity**: for every coupling `π` with finite KL divergence,
   `∫ c dπ + ε klDiv(π, μ ⊗ ν) = ∫ φ_* dμ + ∫ ψ_* dν + ε klDiv(π, π_*)`.
2. **Primal existence and a.e./measure uniqueness**: `π_*` uniquely minimizes the entropic OT
   objective over all couplings `π` of `μ` and `ν`.
3. **Weak and strong duality**: `entropicDualObj c μ ν ε φ ψ ≤ entropicOTCost c μ ν ε π` for all
   bounded measurable potentials `(φ, ψ)`, with equality at `(φ_*, ψ_*)` and `π_*`.
4. **Zero-regularization convergence (`ε → 0⁺`)**: on Polish metric Borel spaces with bounded
   continuous cost, finite-partition block-smoothing constructs finite-KL couplings approaching
   unregularized optimal transport, proving `OT_ε(μ, ν) → OT(μ, ν)` as `ε → 0⁺` and optimality of
   weak cluster points of `π_ε`.

## Mathematical boundaries

Existence and uniqueness on arbitrary measurable spaces use bounded measurable cost `|c| ≤ M`
inherited from `GeneralSinkhorn`. The zero-regularization limit and weak compactness of cluster
points use Polish metric Borel hypotheses (`CompleteSpace`, `SecondCountableTopology`,
`BorelSpace`) and continuity of `c`, matching Prokhorov/tightness requirements.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped ENNReal NNReal BigOperators Topology

namespace OptimizationDynamics.Transport

section EntropicOTDefs

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Primal entropic optimal transport objective `∫ c dπ + ε * klDiv(π, μ ⊗ ν).toReal`. -/
def entropicOTCost (c : α × β → ℝ) (μ : Measure α) (ν : Measure β) (ε : ℝ)
    (π : Measure (α × β)) : ℝ :=
  (∫ p, c p ∂π) + ε * (klDiv π (μ.prod ν)).toReal

/-- Dual entropic optimal transport objective with exponential penalty. -/
def entropicDualObj (c : α × β → ℝ) (μ : Measure α) (ν : Measure β) (ε : ℝ)
    (φ : α → ℝ) (ψ : β → ℝ) : ℝ :=
  (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) -
    ε * (∫ p, Real.exp ((φ p.1 + ψ p.2 - c p) / ε) ∂(μ.prod ν) - 1)

/-- Optimal entropic OT row Schrödinger potential `φ_*` constructed via Sinkhorn limits. -/
def entropicPotentialRow (c : α × β → ℝ) (μ : Measure α) (ν : Measure β) (ε : ℝ) (x : α) : ℝ :=
  ε * Real.log (sinkhornLimitRow (gibbsKernel c ε) μ ν (fun _ ↦ 1) x)

/-- Optimal entropic OT column Schrödinger potential `ψ_*` constructed via Sinkhorn limits. -/
def entropicPotentialCol (c : α × β → ℝ) (μ : Measure α) (ν : Measure β) (ε : ℝ) (y : β) : ℝ :=
  ε * Real.log (sinkhornLimitCol (gibbsKernel c ε) μ ν (fun _ ↦ 1) y)

/-- Optimal entropic OT coupling `π_*` constructed as the Sinkhorn limit Gibbs plan. -/
def entropicOTPlan (c : α × β → ℝ) (μ : Measure α) (ν : Measure β) (ε : ℝ) :
    Measure (α × β) :=
  sinkhornLimitPlan (gibbsKernel c ε) μ ν (fun _ ↦ 1)

end EntropicOTDefs

section PythagoreanAndDuality

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem coupling_potential_integrals {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (α × β)}
    (hπ : IsCoupling π μ ν) {φ : α → ℝ} {ψ : β → ℝ}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    {B : ℝ} (hφB : ∀ x, |φ x| ≤ B) (hψB : ∀ y, |ψ y| ≤ B) :
    Integrable (fun p : α × β ↦ φ p.1) π ∧
      Integrable (fun p : α × β ↦ ψ p.2) π ∧
      Integrable φ μ ∧ Integrable ψ ν ∧
      (∫ p, φ p.1 ∂π = ∫ x, φ x ∂μ) ∧ (∫ p, ψ p.2 ∂π = ∫ y, ψ y ∂ν) := by
  have := hπ.isProbabilityMeasure
  have hφ_int_π : Integrable (fun p : α × β ↦ φ p.1) π :=
    Integrable.of_bound (hφ_meas.comp measurable_fst).aestronglyMeasurable B
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hφB p.1)
  have hψ_int_π : Integrable (fun p : α × β ↦ ψ p.2) π :=
    Integrable.of_bound (hψ_meas.comp measurable_snd).aestronglyMeasurable B
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hψB p.2)
  have hφ_int_μ : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφB x)
  have hψ_int_ν : Integrable ψ ν :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable B
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hψB y)
  have h1 : ∫ p, φ p.1 ∂π = ∫ x, φ x ∂μ := by
    calc ∫ p, φ p.1 ∂π = ∫ x, φ x ∂(π.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hφ_meas.aestronglyMeasurable).symm
      _ = ∫ x, φ x ∂μ := by rw [hπ.map_fst]
  have h2 : ∫ p, ψ p.2 ∂π = ∫ y, ψ y ∂ν := by
    calc ∫ p, ψ p.2 ∂π = ∫ y, ψ y ∂(π.map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hψ_meas.aestronglyMeasurable).symm
      _ = ∫ y, ψ y ∂ν := by rw [hπ.map_snd]
  exact ⟨hφ_int_π, hψ_int_π, hφ_int_μ, hψ_int_ν, h1, h2⟩

/-- For bounded measurable cost `|c| ≤ M`, `entropicOTPlan c μ ν ε` equals `(μ.prod ν).tilted f`
with `f p = (φ_* p.1 + ψ_* p.2 - c p) / ε` and normalizing constant `∫ exp f d(μ⊗ν) = 1`. -/
private theorem entropicOTPlan_eq_tilted (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α × β → ℝ} (hc_meas : Measurable c) {M ε : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M)
    (hε : 0 < ε) :
    let hK := gibbsKernelBounds hc_meas hM hε
    let _ha := sinkhornLimitRowBounded hK μ ν (boundedPosMeasurableOne (γ := β))
    let _hb := sinkhornLimitColBounded hK μ ν (boundedPosMeasurableOne (γ := β))
    let f : α × β → ℝ := fun p ↦
      (entropicPotentialRow c μ ν ε p.1 + entropicPotentialCol c μ ν ε p.2 - c p) / ε
    Measurable f ∧
      (∃ Bf : ℝ, ∀ p, |f p| ≤ Bf) ∧
      Integrable (fun p ↦ Real.exp (f p)) (μ.prod ν) ∧
      (∫ p, Real.exp (f p) ∂(μ.prod ν) = 1) ∧
      entropicOTPlan c μ ν ε = (μ.prod ν).tilted f ∧
      IsCoupling (entropicOTPlan c μ ν ε) μ ν := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  dsimp only
  let hK := gibbsKernelBounds hc_meas hM hε
  let a := sinkhornLimitRow (gibbsKernel c ε) μ ν (fun _ ↦ 1)
  let b := sinkhornLimitCol (gibbsKernel c ε) μ ν (fun _ ↦ 1)
  have ha := sinkhornLimitRowBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hb := sinkhornLimitColBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hfix := sinkhornLimit_fixedPoint hK μ ν (boundedPosMeasurableOne (γ := β))
  let φ := entropicPotentialRow c μ ν ε
  let ψ := entropicPotentialCol c μ ν ε
  let f : α × β → ℝ := fun p ↦ (φ p.1 + ψ p.2 - c p) / ε
  have hφ_meas : Measurable φ := measurable_const.mul ha.measurable.log
  have hψ_meas : Measurable ψ := measurable_const.mul hb.measurable.log
  have hf_meas : Measurable f :=
    ((hφ_meas.comp measurable_fst).add (hψ_meas.comp measurable_snd)).sub hc_meas |>.div_const ε
  have hexp_eq (p : α × β) : Real.exp (f p) = a p.1 * gibbsKernel c ε p * b p.2 := by
    dsimp [f, φ, ψ, entropicPotentialRow, entropicPotentialCol, gibbsKernel, a, b]
    rw [show (ε * Real.log (sinkhornLimitRow (gibbsKernel c ε) μ ν (fun _ ↦ 1) p.1) +
        ε * Real.log (sinkhornLimitCol (gibbsKernel c ε) μ ν (fun _ ↦ 1) p.2) - c p) / ε =
        Real.log (sinkhornLimitRow (gibbsKernel c ε) μ ν (fun _ ↦ 1) p.1) + (-c p / ε) +
        Real.log (sinkhornLimitCol (gibbsKernel c ε) μ ν (fun _ ↦ 1) p.2) by
      field_simp [hε.ne']; ring,
      Real.exp_add, Real.exp_add, Real.exp_log (ha.pos p.1), Real.exp_log (hb.pos p.2)]
  let Bf : ℝ := (ε * max |Real.log ha.uMin| |Real.log ha.uMax| +
    ε * max |Real.log hb.uMin| |Real.log hb.uMax| + M) / ε
  have hBf : ∀ p, |f p| ≤ Bf := fun ⟨x, y⟩ ↦ by
    have haB : |φ x| ≤ ε * max |Real.log ha.uMin| |Real.log ha.uMax| := by
      dsimp [φ, entropicPotentialRow]
      rw [abs_mul, abs_of_pos hε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have hlo := Real.log_le_log ha.huMin (ha.le_u x)
      have hhi := Real.log_le_log (ha.pos x) (ha.u_le x)
      have hm1 := le_max_left |Real.log ha.uMin| |Real.log ha.uMax|
      have hm2 := le_max_right |Real.log ha.uMin| |Real.log ha.uMax|
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ha.uMin)],
        by linarith [le_abs_self (Real.log ha.uMax)]⟩
    have hbB : |ψ y| ≤ ε * max |Real.log hb.uMin| |Real.log hb.uMax| := by
      dsimp [ψ, entropicPotentialCol]
      rw [abs_mul, abs_of_pos hε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have hlo := Real.log_le_log hb.huMin (hb.le_u y)
      have hhi := Real.log_le_log (hb.pos y) (hb.u_le y)
      have hm1 := le_max_left |Real.log hb.uMin| |Real.log hb.uMax|
      have hm2 := le_max_right |Real.log hb.uMin| |Real.log hb.uMax|
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log hb.uMin)],
        by linarith [le_abs_self (Real.log hb.uMax)]⟩
    dsimp [f, Bf]
    rw [abs_div, abs_of_pos hε]
    refine div_le_div_of_nonneg_right ?_ hε.le
    calc |φ x + ψ y - c (x, y)| ≤ |φ x + ψ y| + |c (x, y)| := abs_sub _ _
      _ ≤ |φ x| + |ψ y| + |c (x, y)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add haB hbB) (hM x y)
  have hf_exp_int : Integrable (fun p ↦ Real.exp (f p)) (μ.prod ν) :=
    Integrable.of_bound hf_meas.exp.aestronglyMeasurable (Real.exp Bf)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hBf p)))
  have hplan_wd : entropicOTPlan c μ ν ε =
      (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (f p))) := by
    rw [entropicOTPlan, sinkhornLimitPlan, tiltedPlan]
    congr 1; funext p; exact congrArg ENNReal.ofReal (hexp_eq p).symm
  have := hfix.2.2.isProbabilityMeasure
  have hexp_int_one : ∫ p, Real.exp (f p) ∂(μ.prod ν) = 1 := by
    have h1 : ENNReal.ofReal (∫ p, Real.exp (f p) ∂(μ.prod ν)) = 1 := by
      have huniv : ∫⁻ p, ENNReal.ofReal (Real.exp (f p)) ∂(μ.prod ν) =
          (entropicOTPlan c μ ν ε) univ := by
        rw [hplan_wd, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rw [ofReal_integral_eq_lintegral_ofReal hf_exp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), huniv]
      exact measure_univ (μ := sinkhornLimitPlan (gibbsKernel c ε) μ ν (fun _ ↦ 1))
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_one] at h2
  have htilted : entropicOTPlan c μ ν ε = (μ.prod ν).tilted f := by
    rw [hplan_wd, Measure.tilted]
    simp_rw [hexp_int_one, div_one]
  exact ⟨hf_meas, ⟨Bf, hBf⟩, hf_exp_int, hexp_int_one, htilted, hfix.2.2⟩

/-- **Measure-space KL Pythagorean identity for entropic optimal transport (23.06).**
Generalizes [peyre2019] Proposition 4.2 to arbitrary probability spaces `(α, μ)` and `(β, ν)`
with bounded measurable cost `|c| ≤ M`: for every coupling `π` with finite KL divergence against
`μ ⊗ ν`, `entropicOTCost c μ ν ε π = (∫ φ_* dμ + ∫ ψ_* dν) + ε * (klDiv π π_*).toReal`. -/
@[main_result, cite peyre2019 "Proposition 4.2" (relation := generalizes)]
theorem entropic_ot_pythagorean_identity (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α × β → ℝ} (hc_meas : Measurable c) {M ε : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M)
    (hε : 0 < ε) {π : Measure (α × β)} (hπ : IsCoupling π μ ν) :
    (klDiv π (μ.prod ν) ≠ ⊤ ↔ klDiv π (entropicOTPlan c μ ν ε) ≠ ⊤) ∧
      (klDiv π (μ.prod ν) ≠ ⊤ →
        entropicOTCost c μ ν ε π =
          (∫ x, entropicPotentialRow c μ ν ε x ∂μ + ∫ y, entropicPotentialCol c μ ν ε y ∂ν) +
            ε * (klDiv π (entropicOTPlan c μ ν ε)).toReal) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  rcases entropicOTPlan_eq_tilted μ ν hc_meas hM hε with
    ⟨hf_meas, ⟨Bf, hBf⟩, hf_exp_int, hexp_one, htilted, hcp_lim⟩
  set piStar := entropicOTPlan c μ ν ε
  let f : α × β → ℝ := fun p ↦
    (entropicPotentialRow c μ ν ε p.1 + entropicPotentialCol c μ ν ε p.2 - c p) / ε
  have := hπ.isProbabilityMeasure
  have := hcp_lim.isProbabilityMeasure
  have hf_int_π : Integrable f π :=
    Integrable.of_bound hf_meas.aestronglyMeasurable Bf
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hBf p)
  have hac_iff : π ≪ μ.prod ν ↔ π ≪ piStar := by
    rw [show piStar = (μ.prod ν).tilted f from htilted]
    exact ⟨fun h ↦ h.trans (absolutelyContinuous_tilted hf_exp_int),
      fun h ↦ h.trans (tilted_absolutelyContinuous _ _)⟩
  have hfin_iff : klDiv π (μ.prod ν) ≠ ⊤ ↔ klDiv π piStar ≠ ⊤ := by
    rw [klDiv_ne_top_iff, klDiv_ne_top_iff]
    constructor
    · rintro ⟨hac, hint⟩
      refine ⟨hac_iff.mp hac, ?_⟩
      rw [show piStar = (μ.prod ν).tilted f from htilted]
      exact integrable_llr_tilted_right hac hf_int_π hint hf_exp_int
    · rintro ⟨hac, hint⟩
      have hac0 : π ≪ μ.prod ν := hac_iff.mpr hac
      refine ⟨hac0, ?_⟩
      rw [show piStar = (μ.prod ν).tilted f from htilted] at hint
      have h_llr := llr_tilted_right hac0 hf_exp_int
      have hsub : (fun p ↦ llr π (μ.prod ν) p) =ᵐ[π]
          fun p ↦ llr π ((μ.prod ν).tilted f) p +
            (f p - Real.log (∫ z, Real.exp (f z) ∂μ.prod ν)) := by
        filter_upwards [h_llr] with p hp; linarith
      rw [integrable_congr hsub]
      exact hint.add (hf_int_π.sub (integrable_const _))
  refine ⟨hfin_iff, fun hfin ↦ ?_⟩
  have h_ne := (klDiv_ne_top_iff).mp hfin
  have h_ne_lim := (klDiv_ne_top_iff).mp (hfin_iff.mp hfin)
  have h_int_llr : ∫ p, llr π piStar p ∂π = ∫ p, llr π (μ.prod ν) p ∂π - ∫ p, f p ∂π := by
    rw [show piStar = (μ.prod ν).tilted f from htilted,
      integral_llr_tilted_right h_ne.1 hf_int_π hf_exp_int h_ne.2,
      hexp_one, Real.log_one, add_zero]
  have hkl1 : (klDiv π (μ.prod ν)).toReal = ∫ p, llr π (μ.prod ν) p ∂π :=
    toReal_klDiv_of_measure_eq h_ne.1 (by simp)
  have hkl2 : (klDiv π piStar).toReal = ∫ p, llr π piStar p ∂π :=
    toReal_klDiv_of_measure_eq h_ne_lim.1 (by simp)
  let hK := gibbsKernelBounds hc_meas hM hε
  have ha := sinkhornLimitRowBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hb := sinkhornLimitColBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  let Bφ := ε * max |Real.log ha.uMin| |Real.log ha.uMax|
  let Bψ := ε * max |Real.log hb.uMin| |Real.log hb.uMax|
  have hφ_meas : Measurable (entropicPotentialRow c μ ν ε) :=
    measurable_const.mul ha.measurable.log
  have hψ_meas : Measurable (entropicPotentialCol c μ ν ε) :=
    measurable_const.mul hb.measurable.log
  have hφB : ∀ x, |entropicPotentialRow c μ ν ε x| ≤ Bφ := fun x ↦ by
    dsimp [entropicPotentialRow, Bφ]; rw [abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have hlo := Real.log_le_log ha.huMin (ha.le_u x)
    have hhi := Real.log_le_log (ha.pos x) (ha.u_le x)
    have hm1 := le_max_left |Real.log ha.uMin| |Real.log ha.uMax|
    have hm2 := le_max_right |Real.log ha.uMin| |Real.log ha.uMax|
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ha.uMin)],
      by linarith [le_abs_self (Real.log ha.uMax)]⟩
  have hψB : ∀ y, |entropicPotentialCol c μ ν ε y| ≤ Bψ := fun y ↦ by
    dsimp [entropicPotentialCol, Bψ]; rw [abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have hlo := Real.log_le_log hb.huMin (hb.le_u y)
    have hhi := Real.log_le_log (hb.pos y) (hb.u_le y)
    have hm1 := le_max_left |Real.log hb.uMin| |Real.log hb.uMax|
    have hm2 := le_max_right |Real.log hb.uMin| |Real.log hb.uMax|
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log hb.uMin)],
      by linarith [le_abs_self (Real.log hb.uMax)]⟩
  let B := max Bφ Bψ
  rcases coupling_potential_integrals hπ hφ_meas hψ_meas
      (fun x ↦ (hφB x).trans (le_max_left _ _))
      (fun y ↦ (hψB y).trans (le_max_right _ _)) with
    ⟨hφ_π, hψ_π, _, _, hφ_eq, hψ_eq⟩
  have hc_int_π : Integrable c π :=
    Integrable.of_bound hc_meas.aestronglyMeasurable M
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hM p.1 p.2)
  have hf_int_split : ∫ p, f p ∂π =
      (∫ x, entropicPotentialRow c μ ν ε x ∂μ + ∫ y, entropicPotentialCol c μ ν ε y ∂ν -
        ∫ p, c p ∂π) / ε := by
    have hdiv : (fun p : α × β ↦ f p) = fun p ↦
        (entropicPotentialRow c μ ν ε p.1 + entropicPotentialCol c μ ν ε p.2 - c p) * ε⁻¹ := by
      funext p; dsimp [f]; rw [div_eq_mul_inv]
    have hadd : ∫ p, (entropicPotentialRow c μ ν ε p.1 + entropicPotentialCol c μ ν ε p.2) ∂π =
        ∫ p, entropicPotentialRow c μ ν ε p.1 ∂π +
          ∫ p, entropicPotentialCol c μ ν ε p.2 ∂π :=
      integral_add hφ_π hψ_π
    have hsub : ∫ p, (entropicPotentialRow c μ ν ε p.1 + entropicPotentialCol c μ ν ε p.2 -
        c p) ∂π =
        ∫ p, (entropicPotentialRow c μ ν ε p.1 + entropicPotentialCol c μ ν ε p.2) ∂π -
          ∫ p, c p ∂π :=
      integral_sub (hφ_π.add hψ_π) hc_int_π
    rw [hdiv, integral_mul_const, hsub, hadd, hφ_eq, hψ_eq, div_eq_mul_inv]
  rw [entropicOTCost, hkl1, hkl2, h_int_llr, hf_int_split]
  field_simp [hε.ne']
  ring

/-- **Existence and uniqueness of the entropic optimal transport plan (23.06).**
Generalizes [cuturi2013] Theorem 1 and [peyre2019] Proposition 4.1 to arbitrary measurable
probability spaces `(α, μ)` and `(β, ν)` with bounded measurable cost `|c| ≤ M`. -/
@[main_result, cite cuturi2013 "Lemma 2" (relation := generalizes)]
theorem entropic_ot_exists_unique (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α × β → ℝ} (hc_meas : Measurable c) {M ε : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M)
    (hε : 0 < ε) :
    IsCoupling (entropicOTPlan c μ ν ε) μ ν ∧
      klDiv (entropicOTPlan c μ ν ε) (μ.prod ν) ≠ ⊤ ∧
      (∀ π : Measure (α × β), IsCoupling π μ ν → klDiv π (μ.prod ν) ≠ ⊤ →
        entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε) ≤ entropicOTCost c μ ν ε π) ∧
      (∀ π : Measure (α × β), IsCoupling π μ ν → klDiv π (μ.prod ν) ≠ ⊤ →
        (entropicOTCost c μ ν ε π = entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε) ↔
          π = entropicOTPlan c μ ν ε)) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  rcases entropicOTPlan_eq_tilted μ ν hc_meas hM hε with ⟨_, _, _, _, _, hcp_lim⟩
  have := hcp_lim.isProbabilityMeasure
  have hpyth_lim := entropic_ot_pythagorean_identity μ ν hc_meas hM hε hcp_lim
  have h_lim_fin : klDiv (entropicOTPlan c μ ν ε) (μ.prod ν) ≠ ⊤ :=
    hpyth_lim.1.mpr (by rw [klDiv_self]; simp)
  have hval_lim : entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε) =
      ∫ x, entropicPotentialRow c μ ν ε x ∂μ + ∫ y, entropicPotentialCol c μ ν ε y ∂ν := by
    have h := hpyth_lim.2 h_lim_fin
    simpa [klDiv_self] using h
  refine ⟨hcp_lim, h_lim_fin, ?_, ?_⟩
  · intro π hπ hfin
    have hpy := (entropic_ot_pythagorean_identity μ ν hc_meas hM hε hπ).2 hfin
    rw [hpy, hval_lim]
    exact le_add_of_nonneg_right (mul_nonneg hε.le ENNReal.toReal_nonneg)
  · intro π hπ hfin
    have := hπ.isProbabilityMeasure
    have hpy := (entropic_ot_pythagorean_identity μ ν hc_meas hM hε hπ).2 hfin
    have hfin_lim := (entropic_ot_pythagorean_identity μ ν hc_meas hM hε hπ).1.mp hfin
    constructor
    · intro heq
      rw [hpy, hval_lim] at heq
      have hkl_zero_real : (klDiv π (entropicOTPlan c μ ν ε)).toReal = 0 := by
        have : ε * (klDiv π (entropicOTPlan c μ ν ε)).toReal = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hε.ne'
      have hkl_zero : klDiv π (entropicOTPlan c μ ν ε) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hkl_zero_real |>.resolve_right hfin_lim
      exact (klDiv_eq_zero_iff).mp hkl_zero
    · rintro rfl; rfl

/-- **Weak and strong entropic OT duality on arbitrary probability spaces (23.06).**
Generalizes [peyre2019] Proposition 4.4 from finite spaces to arbitrary measurable probability
spaces `(α, μ)` and `(β, ν)`: `entropicDualObj ≤ entropicOTCost` for all bounded measurable
potentials `(φ, ψ)` and finite-KL couplings `π`, with zero duality gap at `(φ_*, ψ_*, π_*)`. -/
@[main_result, cite peyre2019 "Proposition 4.4" (relation := generalizes)]
theorem entropic_ot_weak_and_strong_duality (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α × β → ℝ} (hc_meas : Measurable c) {M ε : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M)
    (hε : 0 < ε) :
    (∀ (φ : α → ℝ) (ψ : β → ℝ) (B : ℝ),
      Measurable φ → Measurable ψ → (∀ x, |φ x| ≤ B) → (∀ y, |ψ y| ≤ B) →
      ∀ π : Measure (α × β), IsCoupling π μ ν → klDiv π (μ.prod ν) ≠ ⊤ →
        entropicDualObj c μ ν ε φ ψ ≤ entropicOTCost c μ ν ε π) ∧
      entropicDualObj c μ ν ε (entropicPotentialRow c μ ν ε) (entropicPotentialCol c μ ν ε) =
        entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  constructor
  · intro φ ψ B hφ_meas hψ_meas hφB hψB π hπ hfin
    have := hπ.isProbabilityMeasure
    let f : α × β → ℝ := fun p ↦ (φ p.1 + ψ p.2 - c p) / ε
    have hf_meas : Measurable f :=
      ((hφ_meas.comp measurable_fst).add (hψ_meas.comp measurable_snd)).sub hc_meas |>.div_const ε
    have hfB (p : α × β) : |f p| ≤ (B + B + M) / ε := by
      dsimp [f]; rw [abs_div, abs_of_pos hε]
      refine div_le_div_of_nonneg_right ?_ hε.le
      calc |φ p.1 + ψ p.2 - c p| ≤ |φ p.1 + ψ p.2| + |c p| := abs_sub _ _
        _ ≤ |φ p.1| + |ψ p.2| + |c p| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ B + B + M := add_le_add (add_le_add (hφB p.1) (hψB p.2)) (hM p.1 p.2)
    have hf_int_π : Integrable f π :=
      Integrable.of_bound hf_meas.aestronglyMeasurable ((B + B + M) / ε)
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hfB p)
    have hf_exp_int : Integrable (fun p ↦ Real.exp (f p)) (μ.prod ν) :=
      Integrable.of_bound hf_meas.exp.aestronglyMeasurable (Real.exp ((B + B + M) / ε))
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hfB p)))
    have h_ne := (klDiv_ne_top_iff).mp hfin
    have := isProbabilityMeasure_tilted hf_exp_int
    have h_llr_int : Integrable (llr π ((μ.prod ν).tilted f)) π :=
      integrable_llr_tilted_right h_ne.1 hf_int_π h_ne.2 hf_exp_int
    have h_nonneg : 0 ≤ ∫ p, llr π ((μ.prod ν).tilted f) p ∂π := by
      have h0 := integral_llr_add_sub_measure_univ_nonneg
        (h_ne.1.trans (absolutelyContinuous_tilted hf_exp_int)) h_llr_int
      simpa using h0
    rw [integral_llr_tilted_right h_ne.1 hf_int_π hf_exp_int h_ne.2] at h_nonneg
    have hkl : (klDiv π (μ.prod ν)).toReal = ∫ p, llr π (μ.prod ν) p ∂π :=
      toReal_klDiv_of_measure_eq h_ne.1 (by simp)
    have hlog_le : Real.log (∫ p, Real.exp (f p) ∂μ.prod ν) ≤
        ∫ p, Real.exp (f p) ∂μ.prod ν - 1 :=
      Real.log_le_sub_one_of_pos (integral_exp_pos hf_exp_int)
    rcases coupling_potential_integrals hπ hφ_meas hψ_meas hφB hψB with
      ⟨hφ_π, hψ_π, _, _, hφ_eq, hψ_eq⟩
    have hc_int_π : Integrable c π :=
      Integrable.of_bound hc_meas.aestronglyMeasurable M
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hM p.1 p.2)
    have hf_split : ∫ p, f p ∂π = (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν - ∫ p, c p ∂π) / ε := by
      have hdiv : f = fun p ↦ (φ p.1 + ψ p.2 - c p) * ε⁻¹ := by
        funext p; dsimp [f]; rw [div_eq_mul_inv]
      have hadd : ∫ p, (φ p.1 + ψ p.2) ∂π = ∫ p, φ p.1 ∂π + ∫ p, ψ p.2 ∂π :=
        integral_add hφ_π hψ_π
      have hsub : ∫ p, (φ p.1 + ψ p.2 - c p) ∂π = ∫ p, (φ p.1 + ψ p.2) ∂π - ∫ p, c p ∂π :=
        integral_sub (hφ_π.add hψ_π) hc_int_π
      rw [hdiv, integral_mul_const, hsub, hadd, hφ_eq, hψ_eq, div_eq_mul_inv]
    rw [entropicDualObj, entropicOTCost, hkl]
    have hdv : ∫ p, f p ∂π - (∫ p, Real.exp (f p) ∂μ.prod ν - 1) ≤ ∫ p, llr π (μ.prod ν) p ∂π := by
      linarith
    have hdv_mul := mul_le_mul_of_nonneg_left hdv hε.le
    rw [mul_sub, hf_split] at hdv_mul
    have hcancel : ε * ((∫ x, φ x ∂μ + ∫ y, ψ y ∂ν - ∫ p, c p ∂π) / ε) =
        ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν - ∫ p, c p ∂π := by field_simp [hε.ne']
    linarith
  · rcases entropicOTPlan_eq_tilted μ ν hc_meas hM hε with ⟨_, _, _, hexp_one, _, hcp_lim⟩
    have := hcp_lim.isProbabilityMeasure
    have hpy := (entropic_ot_pythagorean_identity μ ν hc_meas hM hε hcp_lim).2
      ((entropic_ot_exists_unique μ ν hc_meas hM hε).2.1)
    rw [hpy, klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero, entropicDualObj]
    change (∫ x, entropicPotentialRow c μ ν ε x ∂μ + ∫ y, entropicPotentialCol c μ ν ε y ∂ν) -
        ε * ((∫ p, Real.exp ((entropicPotentialRow c μ ν ε p.1 +
          entropicPotentialCol c μ ν ε p.2 - c p) / ε) ∂μ.prod ν) - 1) = _
    rw [hexp_one, sub_self, mul_zero, sub_zero]

end PythagoreanAndDuality

section ZeroRegularization

/-- Partition a metric Borel space into `m` measurable subsets of a compact `K` with diameter
`< 2 * r`, plus the remainder `Kᶜ`. -/
private theorem exists_compact_ball_partition {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (K : Set Z) (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, ∃ A : Fin (m + 1) → Set Z,
      (∀ i, MeasurableSet (A i)) ∧
      (⋃ i, A i = univ) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (A (Fin.last m) = Kᶜ) ∧
      (∀ i : Fin m, A (Fin.castSucc i) ⊆ K ∧
        ∀ z₁ z₂, z₁ ∈ A (Fin.castSucc i) → z₂ ∈ A (Fin.castSucc i) → dist z₁ z₂ < 2 * r) := by
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x r := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hr⟩
  obtain ⟨t, _, htfin, htcov⟩ := hK.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball) hcov
  let ft := htfin.toFinset
  let m := ft.card
  let s : Fin m → Z := fun i ↦ (ft.equivFin.symm i : Z)
  let A : Fin (m + 1) → Set Z := Fin.lastCases Kᶜ fun i ↦
    (K ∩ Metric.ball (s i) r) \ ⋃ j : {j : Fin m // j < i}, Metric.ball (s j.1) r
  have hA_last : A (Fin.last m) = Kᶜ := Fin.lastCases_last
  have hA_cast (i : Fin m) : A (Fin.castSucc i) =
      (K ∩ Metric.ball (s i) r) \ ⋃ j : {j : Fin m // j < i}, Metric.ball (s j.1) r :=
    Fin.lastCases_castSucc i
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hA_last]; exact hK.isClosed.measurableSet.compl
    · rw [hA_cast]
      exact (hK.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet).diff
        (MeasurableSet.iUnion fun k ↦ Metric.isOpen_ball.measurableSet)
  have hA_sub (i : Fin m) : A (Fin.castSucc i) ⊆ K := fun z hz ↦ by
    rw [hA_cast] at hz; exact hz.1.1
  have hA_diam (i : Fin m) (z₁ z₂ : Z) (h1 : z₁ ∈ A (Fin.castSucc i))
      (h2 : z₂ ∈ A (Fin.castSucc i)) : dist z₁ z₂ < 2 * r := by
    rw [hA_cast] at h1 h2
    have d1 : dist z₁ (s i) < r := Metric.mem_ball.mp h1.1.2
    have d2 : dist (s i) z₂ < r := by
      rw [dist_comm]; exact Metric.mem_ball.mp h2.1.2
    exact (dist_triangle z₁ (s i) z₂).trans_lt (by linarith)
  have hA_univ : ⋃ i, A i = univ := by
    ext z; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hzK : z ∈ K
    · have hz_cov : ∃ i : Fin m, z ∈ Metric.ball (s i) r := by
        have hmem := htcov hzK
        simp only [mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨x, hxt, hball⟩
        refine ⟨ft.equivFin ⟨x, htfin.mem_toFinset.mpr hxt⟩, ?_⟩
        simpa [s] using hball
      classical
      let P : ℕ → Prop := fun k ↦ ∃ hk : k < m, z ∈ Metric.ball (s ⟨k, hk⟩) r
      have hP : ∃ k, P k := by rcases hz_cov with ⟨⟨k, hk⟩, h⟩; exact ⟨k, hk, h⟩
      let k₀ := Nat.find hP
      obtain ⟨hk₀, hball₀⟩ := Nat.find_spec hP
      refine ⟨Fin.castSucc ⟨k₀, hk₀⟩, ?_⟩
      rw [hA_cast]
      refine ⟨⟨hzK, hball₀⟩, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro ⟨⟨j, hj⟩, hji⟩ hjb
      exact Nat.find_min hP hji ⟨Nat.lt_trans hji hk₀, hjb⟩
    · exact ⟨Fin.last m, by rw [hA_last]; exact hzK⟩
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    by_cases hi : i = Fin.last m
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (hi ▸ hij.symm)
      rw [hi, hA_last]
      exact disjoint_compl_left.mono_right (hA_sub j')
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      by_cases hj : j = Fin.last m
      · rw [hj, hA_last]
        exact disjoint_compl_right.mono_left (hA_sub i')
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        have hne : i' ≠ j' := fun h ↦ hij (by rw [h])
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [hA_cast] at hz1 hz2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hz2.2 (mem_iUnion.mpr ⟨⟨i', hlt⟩, hz1.1.2⟩)
        · exact hz1.2 (mem_iUnion.mpr ⟨⟨j', hgt⟩, hz2.1.2⟩)
  exact ⟨m, A, hA_meas, hA_univ, hA_disj, hA_last, fun i ↦ ⟨hA_sub i, hA_diam i⟩⟩

/-- Block-smoothed density with respect to `μ ⊗ ν` over finite measurable partitions `A` and `B`,
matching the block probabilities of `π₀`. -/
private def blockSmoothDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (π₀ : Measure (X × Y))
    {m n : ℕ} (A : Fin (m + 1) → Set X) (B : Fin (n + 1) → Set Y) (p : X × Y) : ℝ :=
  letI := Classical.propDecidable
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    if p.1 ∈ A i ∧ p.2 ∈ B j then
      (if μ (A i) = 0 ∨ ν (B j) = 0 then 0
      else (π₀ (A i ×ˢ B j)).toReal / ((μ (A i)).toReal * (ν (B j)).toReal))
    else 0

private theorem blockSmoothDensity_props {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π₀ : Measure (X × Y)} (hπ₀ : IsCoupling π₀ μ ν)
    {m n : ℕ} (A : Fin (m + 1) → Set X) (B : Fin (n + 1) → Set Y)
    (hAm : ∀ i, MeasurableSet (A i)) (hBm : ∀ j, MeasurableSet (B j))
    (hAu : ⋃ i, A i = univ) (hBu : ⋃ j, B j = univ)
    (hAd : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hBd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    let d := blockSmoothDensity μ ν π₀ A B
    let πs := (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (d p))
    Measurable d ∧
      IsCoupling πs μ ν ∧
      klDiv πs (μ.prod ν) ≠ ⊤ ∧
      ∀ i j, πs (A i ×ˢ B j) = π₀ (A i ×ˢ B j) := by
  have := hπ₀.isProbabilityMeasure
  let w : Fin (m + 1) → Fin (n + 1) → ℝ := fun i j ↦
    if μ (A i) = 0 ∨ ν (B j) = 0 then 0
    else (π₀ (A i ×ˢ B j)).toReal / ((μ (A i)).toReal * (ν (B j)).toReal)
  have hw_nonneg (i : Fin (m + 1)) (j : Fin (n + 1)) : 0 ≤ w i j := by
    dsimp [w]; split_ifs
    · exact le_rfl
    · exact div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  let d := blockSmoothDensity μ ν π₀ A B
  let πs := (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (d p))
  have hd_meas : Measurable d := by
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact Measurable.ite ((hAm i).prod (hBm j)) measurable_const measurable_const
  have hd_nonneg (p : X × Y) : 0 ≤ d p := by
    dsimp [d, blockSmoothDensity]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · exact le_rfl
  let Bw : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), w i j
  have hd_le (p : X × Y) : d p ≤ Bw := by
    dsimp [d, blockSmoothDensity, Bw, w]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs <;> first | exact le_rfl | positivity
  -- Unique block membership helper
  have huniq_X (x : X) : ∃! i, x ∈ A i := by
    have hmem : x ∈ ⋃ i, A i := hAu.symm ▸ mem_univ x
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    exact ⟨i, hi, fun k hk ↦ by_contra fun hki ↦ Set.disjoint_left.mp (hAd hki) hk hi⟩
  have huniq_Y (y : Y) : ∃! j, y ∈ B j := by
    have hmem : y ∈ ⋃ j, B j := hBu.symm ▸ mem_univ y
    rcases mem_iUnion.mp hmem with ⟨j, hj⟩
    exact ⟨j, hj, fun k hk ↦ by_contra fun hkj ↦ Set.disjoint_left.mp (hBd hkj) hk hj⟩
  have hd_on (i : Fin (m + 1)) (j : Fin (n + 1)) {p : X × Y} (hp : p ∈ A i ×ˢ B j) :
      d p = w i j := by
    classical
    dsimp [d, blockSmoothDensity]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [hp.1, hp.2, and_self, ite_true]
      by_cases h0 : μ (A i) = 0 ∨ ν (B j) = 0 <;> simp [w, h0]
    · intro j' _ hj'
      have hnot : p.2 ∉ B j' := fun hb ↦ Set.disjoint_left.mp (hBd hj') hb hp.2
      simp [hnot]
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hnot : p.1 ∉ A i' := fun ha ↦ Set.disjoint_left.mp (hAd hi') ha hp.1
      simp [hnot]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Exact block mass formula for any `E ⊆ A i` and `F ⊆ B j`
  have h_sub_block (i : Fin (m + 1)) (j : Fin (n + 1)) {E : Set X} {F : Set Y}
      (hEm : MeasurableSet E) (hFm : MeasurableSet F) (hEA : E ⊆ A i) (hFB : F ⊆ B j) :
      πs (E ×ˢ F) = ENNReal.ofReal (w i j) * μ E * ν F := by
    rw [withDensity_apply _ (hEm.prod hFm)]
    have hcongr : Set.EqOn (fun p ↦ ENNReal.ofReal (d p)) (fun _ ↦ ENNReal.ofReal (w i j))
        (E ×ˢ F) := fun p hp ↦ congrArg ENNReal.ofReal (hd_on i j ⟨hEA hp.1, hFB hp.2⟩)
    rw [setLIntegral_congr_fun (hEm.prod hFm) hcongr, setLIntegral_const, Measure.prod_prod,
      mul_assoc]
  -- Exact coupling identity on rectangles `E × F`
  have hw_mul (i : Fin (m + 1)) (j : Fin (n + 1)) :
      ENNReal.ofReal (w i j) * μ (A i) * ν (B j) = π₀ (A i ×ˢ B j) := by
    dsimp [w]
    by_cases h0 : μ (A i) = 0 ∨ ν (B j) = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)), ENNReal.ofReal_zero, zero_mul, zero_mul]
      refine (le_antisymm ?_ zero_le).symm
      rcases h0 with hA0 | hB0
      · calc π₀ (A i ×ˢ B j) ≤ π₀ (Prod.fst ⁻¹' A i) := measure_mono (fun p hp ↦ hp.1)
          _ = μ (A i) := by rw [← Measure.map_apply measurable_fst (hAm i), hπ₀.map_fst]
          _ = 0 := hA0
      · calc π₀ (A i ×ˢ B j) ≤ π₀ (Prod.snd ⁻¹' B j) := measure_mono (fun p hp ↦ hp.2)
          _ = ν (B j) := by rw [← Measure.map_apply measurable_snd (hBm j), hπ₀.map_snd]
          _ = 0 := hB0
    · push Not at h0
      rw [ite_eq_right_iff.mpr
        (fun h ↦ False.elim (by rcases h with h1 | h2 <;> [exact h0.1 h1; exact h0.2 h2]))]
      have hA_ne : μ (A i) ≠ ⊤ := measure_ne_top μ _
      have hB_ne : ν (B j) ≠ ⊤ := measure_ne_top ν _
      have hAB_ne : π₀ (A i ×ˢ B j) ≠ ⊤ := measure_ne_top π₀ _
      have hposA : (μ (A i)).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0.1, hA_ne⟩
      have hposB : (ν (B j)).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0.2, hB_ne⟩
      calc ENNReal.ofReal ((π₀ (A i ×ˢ B j)).toReal / ((μ (A i)).toReal * (ν (B j)).toReal)) *
            μ (A i) * ν (B j)
          = ENNReal.ofReal ((π₀ (A i ×ˢ B j)).toReal / ((μ (A i)).toReal * (ν (B j)).toReal)) *
              ENNReal.ofReal (μ (A i)).toReal * ENNReal.ofReal (ν (B j)).toReal := by
            rw [ENNReal.ofReal_toReal hA_ne, ENNReal.ofReal_toReal hB_ne]
        _ = ENNReal.ofReal (((π₀ (A i ×ˢ B j)).toReal / ((μ (A i)).toReal * (ν (B j)).toReal)) *
              (μ (A i)).toReal * (ν (B j)).toReal) := by
            rw [← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
              ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg ENNReal.toReal_nonneg
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg)]
        _ = ENNReal.ofReal (π₀ (A i ×ˢ B j)).toReal := by
            rw [show (π₀ (A i ×ˢ B j)).toReal / ((μ (A i)).toReal * (ν (B j)).toReal) *
              (μ (A i)).toReal * (ν (B j)).toReal = (π₀ (A i ×ˢ B j)).toReal by
              field_simp [hposA, hposB]]
        _ = π₀ (A i ×ˢ B j) := ENNReal.ofReal_toReal hAB_ne
  have hblock (i : Fin (m + 1)) (j : Fin (n + 1)) : πs (A i ×ˢ B j) = π₀ (A i ×ˢ B j) := by
    rw [h_sub_block i j (hAm i) (hBm j) subset_rfl subset_rfl, hw_mul i j]
  have hcp : IsCoupling πs μ ν := by
    refine ⟨Measure.ext fun s hs ↦ ?_, Measure.ext fun t ht ↦ ?_⟩
    · rw [Measure.map_apply measurable_fst hs]
      have hpre : Prod.fst ⁻¹' s = ⋃ p : Fin (m + 1) × Fin (n + 1), (s ∩ A p.1) ×ˢ B p.2 := by
        ext ⟨x, y⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_inter_iff]
        constructor
        · intro hx
          obtain ⟨i, hi, _⟩ := huniq_X x
          obtain ⟨j, hj, _⟩ := huniq_Y y
          exact ⟨(i, j), ⟨hx, hi⟩, hj⟩
        · rintro ⟨⟨i, j⟩, ⟨hx, _⟩, _⟩; exact hx
      have hdisj : Pairwise
          (fun p q : Fin (m + 1) × Fin (n + 1) ↦
            Disjoint ((s ∩ A p.1) ×ˢ B p.2) ((s ∩ A q.1) ×ˢ B q.2)) := by
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
        rw [Set.disjoint_left]
        rintro ⟨x, y⟩ ⟨⟨_, hA₁⟩, hB₁⟩ ⟨⟨_, hA₂⟩, hB₂⟩
        apply hne; apply Prod.ext
        · exact by_contra fun hi ↦ Set.disjoint_left.mp (hAd hi) hA₁ hA₂
        · exact by_contra fun hj ↦ Set.disjoint_left.mp (hBd hj) hB₁ hB₂
      rw [hpre, measure_iUnion hdisj fun p ↦ (hs.inter (hAm p.1)).prod (hBm p.2),
        tsum_fintype, Fintype.sum_prod_type]
      have hrow (i : Fin (m + 1)) :
          ∑ j : Fin (n + 1), πs ((s ∩ A i) ×ˢ B j) = μ (s ∩ A i) := by
        have h_eq : ∀ j, πs ((s ∩ A i) ×ˢ B j) =
            (if μ (A i) = 0 then 0 else μ (s ∩ A i) / μ (A i)) * π₀ (A i ×ˢ B j) := fun j ↦ by
          rw [h_sub_block i j (hs.inter (hAm i)) (hBm j) inter_subset_right subset_rfl]
          by_cases hAi : μ (A i) = 0
          · have h0 : μ (s ∩ A i) = 0 :=
              le_antisymm ((measure_mono inter_subset_right).trans hAi.le) zero_le
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hAi)), h0, mul_zero, zero_mul, zero_mul]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hAi h))]
            have hA_ne : μ (A i) ≠ ⊤ := measure_ne_top μ _
            rw [← hw_mul i j]
            have : μ (s ∩ A i) = (μ (s ∩ A i) / μ (A i)) * μ (A i) :=
              (ENNReal.div_mul_cancel hAi hA_ne).symm
            conv_lhs => rw [this]
            ring
        simp_rw [h_eq, ← Finset.mul_sum]
        have hsum_row : ∑ j : Fin (n + 1), π₀ (A i ×ˢ B j) = μ (A i) := by
          have hunion : A i ×ˢ univ = ⋃ j : Fin (n + 1), A i ×ˢ B j := by
            ext ⟨x, y⟩; simp only [mem_prod, mem_univ, and_true, mem_iUnion]
            constructor
            · intro hx; obtain ⟨j, hj, _⟩ := huniq_Y y; exact ⟨j, hx, hj⟩
            · rintro ⟨j, hx, _⟩; exact hx
          have hdisj_j :
              Pairwise (fun j₁ j₂ : Fin (n + 1) ↦ Disjoint (A i ×ˢ B j₁) (A i ×ˢ B j₂)) :=
            fun j₁ j₂ hj ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
              Set.disjoint_left.mp (hBd hj) h1.2 h2.2
          have h1 : μ (A i) = π₀ (A i ×ˢ univ) := by
            have hpre : (Prod.fst ⁻¹' A i : Set (X × Y)) = A i ×ˢ univ := by ext ⟨x, y⟩; simp
            rw [← hπ₀.map_fst, Measure.map_apply measurable_fst (hAm i), hpre]
          rw [h1, hunion, measure_iUnion hdisj_j fun j ↦ (hAm i).prod (hBm j), tsum_fintype]
        rw [hsum_row]
        by_cases hAi : μ (A i) = 0
        · have h0 : μ (s ∩ A i) = 0 :=
            le_antisymm ((measure_mono inter_subset_right).trans hAi.le) zero_le
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hAi)), h0, zero_mul]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hAi h)),
            ENNReal.div_mul_cancel hAi (measure_ne_top μ _)]
      simp_rw [hrow]
      have hs_union : s = ⋃ i : Fin (m + 1), s ∩ A i := by
        ext x; simp only [mem_iUnion, mem_inter_iff]
        constructor
        · intro hx; obtain ⟨i, hi, _⟩ := huniq_X x; exact ⟨i, hx, hi⟩
        · rintro ⟨i, hx, _⟩; exact hx
      have hs_disj : Pairwise (fun i₁ i₂ : Fin (m + 1) ↦ Disjoint (s ∩ A i₁) (s ∩ A i₂)) :=
        fun i₁ i₂ hi ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ Set.disjoint_left.mp (hAd hi) h1.2 h2.2
      conv_rhs => rw [hs_union, measure_iUnion hs_disj fun i ↦ hs.inter (hAm i), tsum_fintype]
    · rw [Measure.map_apply measurable_snd ht]
      have hpre : Prod.snd ⁻¹' t = ⋃ p : Fin (m + 1) × Fin (n + 1), A p.1 ×ˢ (t ∩ B p.2) := by
        ext ⟨x, y⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_inter_iff]
        constructor
        · intro hy
          obtain ⟨i, hi, _⟩ := huniq_X x
          obtain ⟨j, hj, _⟩ := huniq_Y y
          exact ⟨(i, j), hi, hy, hj⟩
        · rintro ⟨⟨i, j⟩, _, hy, _⟩; exact hy
      have hdisj : Pairwise
          (fun p q : Fin (m + 1) × Fin (n + 1) ↦
            Disjoint (A p.1 ×ˢ (t ∩ B p.2)) (A q.1 ×ˢ (t ∩ B q.2))) := by
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
        rw [Set.disjoint_left]
        rintro ⟨x, y⟩ ⟨hA₁, _, hB₁⟩ ⟨hA₂, _, hB₂⟩
        apply hne; apply Prod.ext
        · exact by_contra fun hi ↦ Set.disjoint_left.mp (hAd hi) hA₁ hA₂
        · exact by_contra fun hj ↦ Set.disjoint_left.mp (hBd hj) hB₁ hB₂
      rw [hpre, measure_iUnion hdisj fun p ↦ (hAm p.1).prod (ht.inter (hBm p.2)),
        tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
      have hcol (j : Fin (n + 1)) :
          ∑ i : Fin (m + 1), πs (A i ×ˢ (t ∩ B j)) = ν (t ∩ B j) := by
        have h_eq : ∀ i, πs (A i ×ˢ (t ∩ B j)) =
            (if ν (B j) = 0 then 0 else ν (t ∩ B j) / ν (B j)) * π₀ (A i ×ˢ B j) := fun i ↦ by
          rw [h_sub_block i j (hAm i) (ht.inter (hBm j)) subset_rfl inter_subset_right]
          by_cases hBj : ν (B j) = 0
          · have h0 : ν (t ∩ B j) = 0 :=
              le_antisymm ((measure_mono inter_subset_right).trans hBj.le) zero_le
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hBj)), h0, zero_mul, mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hBj h))]
            have hB_ne : ν (B j) ≠ ⊤ := measure_ne_top ν _
            rw [← hw_mul i j]
            have : ν (t ∩ B j) = (ν (t ∩ B j) / ν (B j)) * ν (B j) :=
              (ENNReal.div_mul_cancel hBj hB_ne).symm
            conv_lhs => rw [this]
            ring
        simp_rw [h_eq, ← Finset.mul_sum]
        have hsum_col : ∑ i : Fin (m + 1), π₀ (A i ×ˢ B j) = ν (B j) := by
          have hunion : univ ×ˢ B j = ⋃ i : Fin (m + 1), A i ×ˢ B j := by
            ext ⟨x, y⟩; simp only [mem_prod, mem_univ, true_and, mem_iUnion]
            constructor
            · intro hy; obtain ⟨i, hi, _⟩ := huniq_X x; exact ⟨i, hi, hy⟩
            · rintro ⟨i, _, hy⟩; exact hy
          have hdisj_i :
              Pairwise (fun i₁ i₂ : Fin (m + 1) ↦ Disjoint (A i₁ ×ˢ B j) (A i₂ ×ˢ B j)) :=
            fun i₁ i₂ hi ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
              Set.disjoint_left.mp (hAd hi) h1.1 h2.1
          have h1 : ν (B j) = π₀ (univ ×ˢ B j) := by
            have hpre : (Prod.snd ⁻¹' B j : Set (X × Y)) = univ ×ˢ B j := by ext ⟨x, y⟩; simp
            rw [← hπ₀.map_snd, Measure.map_apply measurable_snd (hBm j), hpre]
          rw [h1, hunion, measure_iUnion hdisj_i fun i ↦ (hAm i).prod (hBm j), tsum_fintype]
        rw [hsum_col]
        by_cases hBj : ν (B j) = 0
        · have h0 : ν (t ∩ B j) = 0 :=
            le_antisymm ((measure_mono inter_subset_right).trans hBj.le) zero_le
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hBj)), h0, zero_mul]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hBj h)),
            ENNReal.div_mul_cancel hBj (measure_ne_top ν _)]
      simp_rw [hcol]
      have ht_union : t = ⋃ j : Fin (n + 1), t ∩ B j := by
        ext y; simp only [mem_iUnion, mem_inter_iff]
        constructor
        · intro hy; obtain ⟨j, hj, _⟩ := huniq_Y y; exact ⟨j, hy, hj⟩
        · rintro ⟨j, hy, _⟩; exact hy
      have ht_disj : Pairwise (fun j₁ j₂ : Fin (n + 1) ↦ Disjoint (t ∩ B j₁) (t ∩ B j₂)) :=
        fun j₁ j₂ hj ↦ Set.disjoint_left.mpr fun y h1 h2 ↦ Set.disjoint_left.mp (hBd hj) h1.2 h2.2
      conv_rhs => rw [ht_union, measure_iUnion ht_disj fun j ↦ ht.inter (hBm j), tsum_fintype]
  have hfin_kl : klDiv πs (μ.prod ν) ≠ ⊤ := by
    have := hcp.isProbabilityMeasure
    have hac : πs ≪ μ.prod ν := withDensity_absolutelyContinuous _ _
    have hrn : πs.rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] fun p ↦ ENNReal.ofReal (d p) :=
      Measure.rnDeriv_withDensity (μ.prod ν) hd_meas.ennreal_ofReal
    have hkl_int : Integrable (fun p ↦ klFun (πs.rnDeriv (μ.prod ν) p).toReal) (μ.prod ν) := by
      have h_ae : (fun p ↦ klFun (πs.rnDeriv (μ.prod ν) p).toReal) =ᵐ[μ.prod ν]
          fun p ↦ klFun (d p) := by
        filter_upwards [hrn] with p hp; rw [hp, ENNReal.toReal_ofReal (hd_nonneg p)]
      rw [integrable_congr h_ae]
      refine Integrable.of_bound ((continuous_klFun.measurable.comp hd_meas).aestronglyMeasurable)
        ((Bw + 1) ^ 2) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (klFun_nonneg (hd_nonneg p))]
      have hkl_sq : klFun (d p) ≤ (d p - 1) ^ 2 := by
        rcases eq_or_lt_of_le (hd_nonneg p) with h0 | hpos
        · rw [← h0, klFun_zero]; norm_num
        · rw [klFun]; have hlog := Real.log_le_sub_one_of_pos hpos; nlinarith
      have hBw0 : 0 ≤ Bw :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hw_nonneg i j
      exact hkl_sq.trans (sq_le_sq' (by linarith [hd_nonneg p]) (by linarith [hd_le p]))
    exact (klDiv_ne_top_iff).mpr ⟨hac, (integrable_klFun_rnDeriv_iff hac).mp hkl_int⟩
  exact ⟨hd_meas, hcp, hfin_kl, hblock⟩

/-- **Zero-regularization convergence (`ε → 0⁺`) of entropic OT on Polish spaces (23.06).**
Generalizes [peyre2019] Proposition 4.1 from finite spaces to arbitrary Polish metric Borel
probability spaces `(X, μ)` and `(Y, ν)` with bounded continuous cost `|c| ≤ M`: both the
entropic OT value and the expected transport cost of `entropicOTPlan` converge as `ε → 0⁺` to
the exact unregularized optimal transport value. -/
@[main_result, cite peyre2019 "Proposition 4.1" (relation := generalizes)]
theorem entropic_ot_zero_regularization_limit {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {c : X × Y → ℝ} (hc_cont : Continuous c) {M : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M) :
    let C : X × Y → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c p + M)
    have hC : LowerSemicontinuous C :=
      (ENNReal.continuous_ofReal.comp (hc_cont.add continuous_const)).lowerSemicontinuous
    let π_OT := optimalProbabilityCoupling μ ν C hC
    (∀ {ε : ℝ}, 0 < ε →
      ∫ p, c p ∂(π_OT : Measure (X × Y)) ≤ ∫ p, c p ∂(entropicOTPlan c μ ν ε) ∧
        ∫ p, c p ∂(entropicOTPlan c μ ν ε) ≤
          entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε)) ∧
      Tendsto (fun ε ↦ entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε)) (𝓝[>] 0)
        (𝓝 (∫ p, c p ∂(π_OT : Measure (X × Y)))) ∧
      Tendsto (fun ε ↦ ∫ p, c p ∂(entropicOTPlan c μ ν ε)) (𝓝[>] 0)
        (𝓝 (∫ p, c p ∂(π_OT : Measure (X × Y)))) := by
  dsimp only
  let C : X × Y → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c p + M)
  have hC : LowerSemicontinuous C :=
    (ENNReal.continuous_ofReal.comp (hc_cont.add continuous_const)).lowerSemicontinuous
  let π_OT := optimalProbabilityCoupling μ ν C hC
  have hπ_OT_cp : IsCoupling (π_OT : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) :=
    isCoupling_optimalProbabilityCoupling μ ν C hC
  have hc_int (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : Integrable c ρ :=
    Integrable.of_bound hc_cont.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hM p.1 p.2)
  have hOT_le (ρ : Measure (X × Y)) (hρ : IsCoupling ρ (μ : Measure X) (ν : Measure Y)) :
      ∫ p, c p ∂(π_OT : Measure (X × Y)) ≤ ∫ p, c p ∂ρ := by
    have := hρ.isProbabilityMeasure
    have hmin := optimalProbabilityCoupling_minimal μ ν C hC ρ hρ
    have heq (σ : Measure (X × Y)) [IsProbabilityMeasure σ] :
        ∫⁻ p, C p ∂σ = ENNReal.ofReal (∫ p, c p ∂σ + M) := by
      have hnn : ∀ p : X × Y, 0 ≤ c p + M := fun p ↦ by linarith [(abs_le.mp (hM p.1 p.2)).1]
      dsimp [C]
      have h_add : Integrable (fun p ↦ c p + M) σ := (hc_int σ).add (integrable_const M)
      rw [← ofReal_integral_eq_lintegral_ofReal h_add (Eventually.of_forall hnn),
        integral_add (hc_int σ) (integrable_const M)]
      simp
    rw [heq (π_OT : Measure (X × Y)), heq ρ] at hmin
    have h_nn (σ : Measure (X × Y)) [IsProbabilityMeasure σ] : 0 ≤ ∫ p, c p ∂σ + M := by
      have this1 := integral_mono (integrable_const (-M)) (hc_int σ)
        fun p ↦ (abs_le.mp (hM p.1 p.2)).1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this1
      linarith
    have := (ENNReal.ofReal_le_ofReal_iff (h_nn ρ)).mp hmin
    linarith
  have hlower : ∀ {ε : ℝ}, 0 < ε →
      ∫ p, c p ∂(π_OT : Measure (X × Y)) ≤ ∫ p, c p ∂(entropicOTPlan c μ ν ε) ∧
        ∫ p, c p ∂(entropicOTPlan c μ ν ε) ≤
          entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε) := fun {ε} hε ↦ by
    have hex := entropic_ot_exists_unique (μ : Measure X) (ν : Measure Y)
      hc_cont.measurable hM hε
    exact ⟨hOT_le _ hex.1, le_add_of_nonneg_right (mul_nonneg hε.le ENNReal.toReal_nonneg)⟩
  have hupper_tendsto :
      Tendsto (fun ε ↦ entropicOTCost c μ ν ε (entropicOTPlan c μ ν ε)) (𝓝[>] 0)
        (𝓝 (∫ p, c p ∂(π_OT : Measure (X × Y)))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have : Nonempty X := Measure.nonempty_of_neZero (μ : Measure X)
    have : Nonempty Y := Measure.nonempty_of_neZero (ν : Measure Y)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary X) (Classical.arbitrary Y))
    let η : ℝ := δ / (16 * (M + 1))
    have hη_pos : 0 < η := div_pos hδ (by positivity)
    have htightX := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (μ : Measure X))) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη_pos)
    have htightY := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (ν : Measure Y))) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη_pos)
    rcases htightX with ⟨KX, hKX_comp, hKX_compl⟩
    rcases htightY with ⟨KY, hKY_comp, hKY_compl⟩
    have hKX_le : (μ : Measure X) KXᶜ ≤ ENNReal.ofReal η := hKX_compl _ rfl
    have hKY_le : (ν : Measure Y) KYᶜ ≤ ENNReal.ofReal η := hKY_compl _ rfl
    have huc : UniformContinuousOn c (KX ×ˢ KY) :=
      (hKX_comp.prod hKY_comp).uniformContinuousOn_of_continuous hc_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨ρ_uc, hρ_uc, huc_bound⟩ := huc (δ / 8) (by linarith)
    let r : ℝ := ρ_uc / 4
    have hr_pos : 0 < r := div_pos hρ_uc (by norm_num)
    obtain ⟨m, A, hAm, hAu, hAd, hAlast, hA_prop⟩ :=
      exists_compact_ball_partition KX hKX_comp hr_pos
    obtain ⟨n, B, hBm, hBu, hBd, hBlast, hB_prop⟩ :=
      exists_compact_ball_partition KY hKY_comp hr_pos
    let hAsub := fun i ↦ (hA_prop i).1
    let hAdiam := fun i ↦ (hA_prop i).2
    let hBsub := fun j ↦ (hB_prop j).1
    let hBdiam := fun j ↦ (hB_prop j).2
    rcases blockSmoothDensity_props (μ : Measure X) (ν : Measure Y) hπ_OT_cp A B
        hAm hBm hAu hBu hAd hBd with
      ⟨_, hcp_s, hfin_s, hblock⟩
    let πs := ((μ : Measure X).prod (ν : Measure Y)).withDensity
      (fun p ↦ ENNReal.ofReal (blockSmoothDensity (μ : Measure X) (ν : Measure Y)
        (π_OT : Measure (X × Y)) A B p))
    have := hcp_s.isProbabilityMeasure
    -- Split `∫ c dπs - ∫ c dπ_OT` across the `Fin (m+1) × Fin (n+1)` block partition
    let S_fn : Fin (m + 1) × Fin (n + 1) → Set (X × Y) := fun ij ↦ A ij.1 ×ˢ B ij.2
    have hS_meas (ij : Fin (m + 1) × Fin (n + 1)) : MeasurableSet (S_fn ij) :=
      (hAm ij.1).prod (hBm ij.2)
    have hS_disj : Pairwise (fun ij₁ ij₂ : Fin (m + 1) × Fin (n + 1) ↦
        Disjoint (S_fn ij₁) (S_fn ij₂)) := by
      intro ij₁ ij₂ hne
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
      apply hne; apply Prod.ext
      · exact by_contra fun hi ↦ Set.disjoint_left.mp (hAd hi) hx1 hx2
      · exact by_contra fun hj ↦ Set.disjoint_left.mp (hBd hj) hy1 hy2
    have hS_univ : ⋃ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))), S_fn ij = univ := by
      ext ⟨x, y⟩; simp only [mem_iUnion, Finset.mem_univ, exists_true_left,
        mem_univ, iff_true, S_fn, mem_prod]
      have hx : x ∈ ⋃ i, A i := hAu.symm ▸ mem_univ x
      have hy : y ∈ ⋃ j, B j := hBu.symm ▸ mem_univ y
      rcases mem_iUnion.mp hx with ⟨i, hi⟩
      rcases mem_iUnion.mp hy with ⟨j, hj⟩
      exact ⟨(i, j), hi, hj⟩
    have h_split (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
        ∫ p, c p ∂ρ = ∑ ij : Fin (m + 1) × Fin (n + 1), ∫ p in S_fn ij, c p ∂ρ := by
      rw [← setIntegral_univ, ← hS_univ,
        integral_biUnion_finset Finset.univ (fun ij _ ↦ hS_meas ij)
          (fun _ _ _ _ h ↦ hS_disj h) (fun _ _ ↦ (hc_int ρ).integrableOn)]
    have hblock_diff (ij : Fin (m + 1) × Fin (n + 1)) :
        (∫ p in S_fn ij, c p ∂πs) - ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y)) ≤
          if ij.1 = Fin.last m ∨ ij.2 = Fin.last n then
            2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal
          else (δ / 4) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal := by
      by_cases hbad : ij.1 = Fin.last m ∨ ij.2 = Fin.last n
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hbad))]
        have b1 : ∫ p in S_fn ij, c p ∂πs ≤ M * (πs (S_fn ij)).toReal := by
          calc ∫ p in S_fn ij, c p ∂πs
              ≤ ∫ _ in S_fn ij, M ∂πs := setIntegral_mono_on (hc_int πs).integrableOn
                  (integrableOn_const (hs := (measure_ne_top πs _))) (hS_meas ij)
                  fun p _ ↦ (abs_le.mp (hM p.1 p.2)).2
            _ = M * (πs (S_fn ij)).toReal := by
                simp [smul_eq_mul, mul_comm, measureReal_def]
        have b2 : -(M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal) ≤
            ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y)) := by
          calc -(M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal)
              = ∫ _ in S_fn ij, (-M) ∂(π_OT : Measure (X × Y)) := by
                simp [smul_eq_mul, mul_comm, measureReal_def]
            _ ≤ ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y)) :=
                setIntegral_mono_on (integrableOn_const (hs := (measure_ne_top _ _)))
                  (hc_int _).integrableOn (hS_meas ij) fun p _ ↦ (abs_le.mp (hM p.1 p.2)).1
        rw [hblock ij.1 ij.2] at b1
        linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hbad h))]
        push Not at hbad
        obtain ⟨i₀, hi₀⟩ := Fin.exists_castSucc_eq.mpr hbad.1
        obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr hbad.2
        by_cases hne : (S_fn ij).Nonempty
        · obtain ⟨z₀, hz₀⟩ := hne
          have hclose : ∀ z ∈ S_fn ij, |c z - c z₀| ≤ δ / 8 := fun z hz ↦ by
            refine (huc_bound z ⟨?_, ?_⟩ z₀ ⟨?_, ?_⟩ ?_).le
            · exact (hi₀ ▸ hAsub i₀) hz.1
            · exact (hj₀ ▸ hBsub j₀) hz.2
            · exact (hi₀ ▸ hAsub i₀) hz₀.1
            · exact (hj₀ ▸ hBsub j₀) hz₀.2
            · have dx : dist z.1 z₀.1 < 2 * r :=
                hAdiam i₀ z.1 z₀.1 (hi₀.symm ▸ hz.1) (hi₀.symm ▸ hz₀.1)
              have dy : dist z.2 z₀.2 < 2 * r :=
                hBdiam j₀ z.2 z₀.2 (hj₀.symm ▸ hz.2) (hj₀.symm ▸ hz₀.2)
              exact max_lt dx dy |>.trans (by dsimp [r]; linarith)
          have b1 : ∫ p in S_fn ij, c p ∂πs ≤ (c z₀ + δ / 8) * (πs (S_fn ij)).toReal := by
            calc ∫ p in S_fn ij, c p ∂πs
                ≤ ∫ _ in S_fn ij, (c z₀ + δ / 8) ∂πs :=
                  setIntegral_mono_on (hc_int πs).integrableOn
                    (integrableOn_const (hs := measure_ne_top _ _)) (hS_meas ij)
                    fun z hz ↦ by linarith [(abs_le.mp (hclose z hz)).2]
              _ = (c z₀ + δ / 8) * (πs (S_fn ij)).toReal := by
                  simp [smul_eq_mul, mul_comm, measureReal_def]
          have b2 : (c z₀ - δ / 8) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal ≤
              ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y)) := by
            calc (c z₀ - δ / 8) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal
                = ∫ _ in S_fn ij, (c z₀ - δ / 8) ∂(π_OT : Measure (X × Y)) := by
                  simp [smul_eq_mul, mul_comm, measureReal_def]
              _ ≤ ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y)) :=
                  setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                    (hc_int _).integrableOn (hS_meas ij)
                    fun z hz ↦ by linarith [(abs_le.mp (hclose z hz)).1]
          rw [hblock ij.1 ij.2] at b1
          linarith
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          simp
    -- Sum `hblock_diff` over all blocks
    have hsum_diff : ∫ p, c p ∂πs - ∫ p, c p ∂(π_OT : Measure (X × Y)) ≤ δ / 2 := by
      rw [h_split πs, h_split (π_OT : Measure (X × Y)), ← Finset.sum_sub_distrib]
      have h_le_sum : ∑ ij : Fin (m + 1) × Fin (n + 1),
          (∫ p in S_fn ij, c p ∂πs - ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y))) ≤
          ∑ ij : Fin (m + 1) × Fin (n + 1),
            if ij.1 = Fin.last m ∨ ij.2 = Fin.last n then
              2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal
            else (δ / 4) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal :=
        Finset.sum_le_sum fun ij _ ↦ hblock_diff ij
      have h_le_split : (∑ ij : Fin (m + 1) × Fin (n + 1),
            if ij.1 = Fin.last m ∨ ij.2 = Fin.last n then
              2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal
            else (δ / 4) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal) ≤
          2 * M * ((∑ j : Fin (n + 1), ((π_OT : Measure (X × Y)) (S_fn (Fin.last m, j))).toReal) +
            ∑ i : Fin (m + 1), ((π_OT : Measure (X × Y)) (S_fn (i, Fin.last n))).toReal) +
          (δ / 4) * ∑ ij : Fin (m + 1) × Fin (n + 1),
            ((π_OT : Measure (X × Y)) (S_fn ij)).toReal := by
        have h_pt (ij : Fin (m + 1) × Fin (n + 1)) :
            (if ij.1 = Fin.last m ∨ ij.2 = Fin.last n then
              2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal
            else (δ / 4) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal) ≤
            (if ij.1 = Fin.last m then 2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal else 0) +
            (if ij.2 = Fin.last n then 2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal else 0) +
            (δ / 4) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal := by
          have hm1 : 0 ≤ 2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal :=
            mul_nonneg (by positivity) ENNReal.toReal_nonneg
          have hd1 : 0 ≤ (δ / 4) * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal :=
            mul_nonneg (by positivity) ENNReal.toReal_nonneg
          by_cases h1 : ij.1 = Fin.last m <;> by_cases h2 : ij.2 = Fin.last n <;>
            simp [h1, h2] <;> linarith
        refine (Finset.sum_le_sum fun ij _ ↦ h_pt ij).trans ?_
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hrow_sum : (∑ ij : Fin (m + 1) × Fin (n + 1),
            if ij.1 = Fin.last m then 2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal else 0) =
            2 * M * ∑ j : Fin (n + 1),
              ((π_OT : Measure (X × Y)) (S_fn (Fin.last m, j))).toReal := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last m)]
          · simp [Finset.mul_sum]
          · intro i _ hi; simp [hi]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hcol_sum : (∑ ij : Fin (m + 1) × Fin (n + 1),
            if ij.2 = Fin.last n then 2 * M * ((π_OT : Measure (X × Y)) (S_fn ij)).toReal else 0) =
            2 * M * ∑ i : Fin (m + 1),
              ((π_OT : Measure (X × Y)) (S_fn (i, Fin.last n))).toReal := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (Fin.last n)]
          · simp [Finset.mul_sum]
          · intro j _ hj; simp [hj]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        rw [hrow_sum, hcol_sum]; linarith
      have h_sum_row : ∑ j : Fin (n + 1), ((π_OT : Measure (X × Y)) (S_fn (Fin.last m, j))).toReal =
          ((μ : Measure X) KXᶜ).toReal := by
        have hunion : A (Fin.last m) ×ˢ univ = ⋃ j : Fin (n + 1), S_fn (Fin.last m, j) := by
          ext ⟨x, y⟩; simp only [S_fn, mem_prod, mem_univ, and_true, mem_iUnion]
          constructor
          · intro hx
            have hy : y ∈ ⋃ j, B j := hBu.symm ▸ mem_univ y
            rcases mem_iUnion.mp hy with ⟨j, hj⟩; exact ⟨j, hx, hj⟩
          · rintro ⟨j, hx, _⟩; exact hx
        have hdisj_j : Pairwise (fun j₁ j₂ : Fin (n + 1) ↦
            Disjoint (S_fn (Fin.last m, j₁)) (S_fn (Fin.last m, j₂))) :=
          fun j₁ j₂ hj ↦ hS_disj (by simp [hj])
        have h1 : (μ : Measure X) KXᶜ = (π_OT : Measure (X × Y)) (A (Fin.last m) ×ˢ univ) := by
          have hpre : (Prod.fst ⁻¹' A (Fin.last m) : Set (X × Y)) = A (Fin.last m) ×ˢ univ := by
            ext ⟨x, y⟩; simp
          rw [← hAlast, ← hπ_OT_cp.map_fst, Measure.map_apply measurable_fst (hAm _), hpre]
        rw [h1, hunion, measure_iUnion hdisj_j fun j ↦ hS_meas _, tsum_fintype,
          ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)]
      have h_sum_col : ∑ i : Fin (m + 1), ((π_OT : Measure (X × Y)) (S_fn (i, Fin.last n))).toReal =
          ((ν : Measure Y) KYᶜ).toReal := by
        have hunion : univ ×ˢ B (Fin.last n) = ⋃ i : Fin (m + 1), S_fn (i, Fin.last n) := by
          ext ⟨x, y⟩; simp only [S_fn, mem_prod, mem_univ, true_and, mem_iUnion]
          constructor
          · intro hy
            have hx : x ∈ ⋃ i, A i := hAu.symm ▸ mem_univ x
            rcases mem_iUnion.mp hx with ⟨i, hi⟩; exact ⟨i, hi, hy⟩
          · rintro ⟨i, _, hy⟩; exact hy
        have hdisj_i : Pairwise (fun i₁ i₂ : Fin (m + 1) ↦
            Disjoint (S_fn (i₁, Fin.last n)) (S_fn (i₂, Fin.last n))) :=
          fun i₁ i₂ hi ↦ hS_disj (by simp [hi])
        have h1 : (ν : Measure Y) KYᶜ = (π_OT : Measure (X × Y)) (univ ×ˢ B (Fin.last n)) := by
          have hpre : (Prod.snd ⁻¹' B (Fin.last n) : Set (X × Y)) = univ ×ˢ B (Fin.last n) := by
            ext ⟨x, y⟩; simp
          rw [← hBlast, ← hπ_OT_cp.map_snd, Measure.map_apply measurable_snd (hBm _), hpre]
        rw [h1, hunion, measure_iUnion hdisj_i fun i ↦ hS_meas _, tsum_fintype,
          ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
      have h_sum_all : ∑ ij : Fin (m + 1) × Fin (n + 1),
          ((π_OT : Measure (X × Y)) (S_fn ij)).toReal = 1 := by
        have huniv : univ = ⋃ ij : Fin (m + 1) × Fin (n + 1), S_fn ij := by
          rw [← hS_univ]; ext z; simp
        have h1 : (π_OT : Measure (X × Y)) univ = 1 := measure_univ
        conv_rhs => rw [← ENNReal.toReal_one, ← h1, huniv,
          measure_iUnion hS_disj hS_meas, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      have hKX_r : ((μ : Measure X) KXᶜ).toReal ≤ η := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKX_le
        rwa [ENNReal.toReal_ofReal hη_pos.le] at this
      have hKY_r : ((ν : Measure Y) KYᶜ).toReal ≤ η := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKY_le
        rwa [ENNReal.toReal_ofReal hη_pos.le] at this
      have hM_eta : 2 * M * (η + η) ≤ δ / 4 := by
        dsimp [η]
        have hpos1 : (0 : ℝ) < M + 1 := by linarith
        have h_eq : 2 * M * (δ / (16 * (M + 1)) + δ / (16 * (M + 1))) =
            (δ / 4) * (M / (M + 1)) := by field_simp [hpos1.ne']; ring
        rw [h_eq]
        exact mul_le_of_le_one_right (by linarith) ((div_le_one hpos1).mpr (by linarith))
      have h_bound1 : ∑ ij : Fin (m + 1) × Fin (n + 1),
          (∫ p in S_fn ij, c p ∂πs - ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y))) ≤
          2 * M * (((μ : Measure X) KXᶜ).toReal + ((ν : Measure Y) KYᶜ).toReal) +
            (δ / 4) * 1 := by
        have h12 := h_le_sum.trans h_le_split
        rw [h_sum_row, h_sum_col, h_sum_all] at h12
        exact h12
      calc ∑ ij : Fin (m + 1) × Fin (n + 1),
              (∫ p in S_fn ij, c p ∂πs - ∫ p in S_fn ij, c p ∂(π_OT : Measure (X × Y)))
          ≤ 2 * M * (((μ : Measure X) KXᶜ).toReal + ((ν : Measure Y) KYᶜ).toReal) + (δ / 4) * 1 :=
            h_bound1
        _ ≤ 2 * M * (η + η) + δ / 4 := by
            nlinarith [add_le_add hKX_r hKY_r]
        _ ≤ δ / 2 := by linarith
    -- Choose `ε₀ := δ / (2 * ((klDiv πs (μ.prod ν)).toReal + 1))`
    let K_val : ℝ := (klDiv πs ((μ : Measure X).prod (ν : Measure Y))).toReal
    have hK_nn : 0 ≤ K_val := ENNReal.toReal_nonneg
    refine ⟨δ / (2 * (K_val + 1)), div_pos hδ (by positivity), fun {ε} hε_mem hε_dist ↦ ?_⟩
    have hε_pos : 0 < ε := hε_mem
    have hε_lt : ε < δ / (2 * (K_val + 1)) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
      exact hε_dist
    have hopt := (entropic_ot_exists_unique (μ : Measure X) (ν : Measure Y)
      hc_cont.measurable hM hε_pos).2.2.1 πs hcp_s hfin_s
    have hlo : ∫ p, c p ∂(π_OT : Measure (X × Y)) ≤
        entropicOTCost c (μ : Measure X) (ν : Measure Y) ε
          (entropicOTPlan c (μ : Measure X) (ν : Measure Y) ε) :=
      (hlower hε_pos).1.trans (hlower hε_pos).2
    have hhi : entropicOTCost c (μ : Measure X) (ν : Measure Y) ε
          (entropicOTPlan c (μ : Measure X) (ν : Measure Y) ε) <
        ∫ p, c p ∂(π_OT : Measure (X × Y)) + δ := by
      have h1 : entropicOTCost c (μ : Measure X) (ν : Measure Y) ε πs =
          ∫ p, c p ∂πs + ε * K_val := rfl
      have h2 : ε * K_val < δ / 2 := by
        by_cases hK0 : K_val = 0
        · rw [hK0, mul_zero]; exact div_pos hδ two_pos
        · have hKpos : 0 < K_val := lt_of_le_of_ne hK_nn (Ne.symm hK0)
          calc ε * K_val < (δ / (2 * (K_val + 1))) * K_val :=
                mul_lt_mul_of_pos_right hε_lt hKpos
            _ = (δ / 2) * (K_val / (K_val + 1)) := by
                field_simp [(by positivity : 0 < K_val + 1).ne']
            _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
            _ = δ / 2 := mul_one _
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hlower, hupper_tendsto, ?_⟩
  -- Sandwich `∫ c dπ_ε` between `∫ c dπ_OT` and `OT_ε`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hlower hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hlower hε).2

/-- **Weak compactness and unregularized OT optimality of zero-regularization cluster points
(23.06).** Generalizes [carlier2017] Theorem 2.7 to Polish metric Borel spaces `(X, μ)` and
`(Y, ν)` with bounded continuous cost `|c| ≤ M`: along any vanishing sequence `ε_k → 0⁺`,
`entropicOTPlan` has a weakly convergent subsequence, and every weak cluster point is an exact
unregularized optimal transport coupling. -/
@[main_result, cite carlier2017 "Theorem 2.7" (relation := generalizes)]
theorem entropic_ot_cluster_point_optimal {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {c : X × Y → ℝ} (hc_cont : Continuous c) {M : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (π_seq : ℕ → ProbabilityMeasure (X × Y))
    (hπ_seq : ∀ k, (π_seq k : Measure (X × Y)) =
      entropicOTPlan c (μ : Measure X) (ν : Measure Y) (ε k)) :
    (∃ π_lim ∈ probabilityCouplings μ ν, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ π_seq (φ k)) atTop (𝓝 π_lim)) ∧
      (∀ (π_lim : ProbabilityMeasure (X × Y)) (φ : ℕ → ℕ),
        StrictMono φ →
        Tendsto (fun k ↦ π_seq (φ k)) atTop (𝓝 π_lim) →
        IsCoupling (π_lim : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) ∧
          ∀ ρ : Measure (X × Y), IsCoupling ρ (μ : Measure X) (ν : Measure Y) →
            ∫ p, c p ∂(π_lim : Measure (X × Y)) ≤ ∫ p, c p ∂ρ) := by
  let C : X × Y → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c p + M)
  have hC : LowerSemicontinuous C :=
    (ENNReal.continuous_ofReal.comp (hc_cont.add continuous_const)).lowerSemicontinuous
  let π_OT := optimalProbabilityCoupling μ ν C hC
  have hc_int (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : Integrable c ρ :=
    Integrable.of_bound hc_cont.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hM p.1 p.2)
  have h_mem (k : ℕ) : π_seq k ∈ probabilityCouplings μ ν := by
    have hcp := (entropic_ot_exists_unique (μ : Measure X) (ν : Measure Y)
      hc_cont.measurable hM (hε_pos k)).1
    change IsCoupling (π_seq k : Measure (X × Y)) (μ : Measure X) (ν : Measure Y)
    rw [hπ_seq k]; exact hcp
  constructor
  · exact (isCompact_probabilityCouplings μ ν).isSeqCompact fun k ↦ h_mem k
  · intro π_lim φ hφ hweak
    have hclosed := isClosed_probabilityCouplings μ ν
    have hlim_mem : π_lim ∈ probabilityCouplings μ ν :=
      hclosed.mem_of_tendsto hweak (Eventually.of_forall fun k ↦ h_mem (φ k))
    have hcp_lim : IsCoupling (π_lim : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) := hlim_mem
    refine ⟨hcp_lim, fun ρ hρ ↦ ?_⟩
    let f_bcf : BoundedContinuousFunction (X × Y) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨c, hc_cont⟩ (2 * M) fun p y ↦ by
        rw [Real.dist_eq]
        calc |c p - c y| ≤ |c p| + |c y| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM p.1 p.2) (hM y.1 y.2)
          _ = 2 * M := by ring
    have h_int_weak : Tendsto (fun k ↦ ∫ p, c p ∂(entropicOTPlan c (μ : Measure X) (ν : Measure Y)
        (ε (φ k)))) atTop (𝓝 (∫ p, c p ∂(π_lim : Measure (X × Y)))) := by
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f_bcf
      have h_eq : (fun k ↦ ∫ p, f_bcf p ∂(π_seq (φ k) : Measure (X × Y))) =
          fun k ↦ ∫ p, c p ∂(entropicOTPlan c (μ : Measure X) (ν : Measure Y) (ε (φ k))) := by
        funext k; rw [hπ_seq (φ k)]; rfl
      have h_rhs : ∫ p, f_bcf p ∂(π_lim : Measure (X × Y)) =
          ∫ p, c p ∂(π_lim : Measure (X × Y)) := rfl
      rwa [h_eq, h_rhs] at h1
    have h_zero := (entropic_ot_zero_regularization_limit μ ν hc_cont hM).2.2
    have hε_within : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto.comp hφ.tendsto_atTop,
        Eventually.of_forall fun k ↦ hε_pos (φ k)⟩
    have h_int_OT := h_zero.comp hε_within
    have heq_val : ∫ p, c p ∂(π_lim : Measure (X × Y)) =
        ∫ p, c p ∂(π_OT : Measure (X × Y)) :=
      tendsto_nhds_unique h_int_weak h_int_OT
    rw [heq_val]
    have := hρ.isProbabilityMeasure
    have hmin := optimalProbabilityCoupling_minimal μ ν C hC ρ hρ
    have heq_lint (σ : Measure (X × Y)) [IsProbabilityMeasure σ] :
        ∫⁻ p, C p ∂σ = ENNReal.ofReal (∫ p, c p ∂σ + M) := by
      have hnn : ∀ p : X × Y, 0 ≤ c p + M := fun p ↦ by linarith [(abs_le.mp (hM p.1 p.2)).1]
      dsimp [C]
      have h_add : Integrable (fun p ↦ c p + M) σ := (hc_int σ).add (integrable_const M)
      rw [← ofReal_integral_eq_lintegral_ofReal h_add (Eventually.of_forall hnn),
        integral_add (hc_int σ) (integrable_const M)]
      simp
    rw [heq_lint (π_OT : Measure (X × Y)), heq_lint ρ] at hmin
    have h_nn : 0 ≤ ∫ p, c p ∂ρ + M := by
      have this1 := integral_mono (integrable_const (-M)) (hc_int ρ)
        fun p ↦ (abs_le.mp (hM p.1 p.2)).1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this1
      linarith
    linarith [(ENNReal.ofReal_le_ofReal_iff h_nn).mp hmin]

end ZeroRegularization

end OptimizationDynamics.Transport
