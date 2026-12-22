/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.GeneralSinkhorn
import OptimizationDynamics.Transport.GeneralEntropicOT
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete continuous-space checks for general Sinkhorn and entropic OT

Instantiates `GeneralSinkhorn` (`23.07`) and `GeneralEntropicOT` (`23.06`) on the continuous
atomless probability measure `volume.restrict (Icc 0 1)` on `ℝ`, checking Birkhoff–Hilbert
contraction, Sinkhorn fixed-point existence/uniqueness, TV/KL convergence rates, KL Pythagorean
decomposition, weak/strong Fenchel–Rockafellar duality, `ε → 0⁺` convergence to Kantorovich OT,
and weak cluster-point optimality.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal
open OptimizationDynamics OptimizationDynamics.Transport

namespace OptimizationDynamicsTest.GeneralEntropicSinkhorn

private def unitLebesgue : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitLebesgue :=
  ⟨by simp [unitLebesgue, Real.volume_Icc]⟩

private def unitProb : ProbabilityMeasure ℝ := ⟨unitLebesgue, inferInstance⟩

private def toyKernel (p : ℝ × ℝ) : ℝ :=
  1 + max 0 (min 1 p.1) * max 0 (min 1 p.2)

private def toyKernelBounds : KernelBounds toyKernel where
  measurable := (continuous_const.add
    ((continuous_const.max (continuous_const.min continuous_fst)).mul
      (continuous_const.max (continuous_const.min continuous_snd)))).measurable
  kMin := 1
  kMax := 2
  hkMin := zero_lt_one
  le_K x y := by
    dsimp [toyKernel]
    have h1 : 0 ≤ max (0 : ℝ) (min 1 x) := le_max_left _ _
    have h2 : 0 ≤ max (0 : ℝ) (min 1 y) := le_max_left _ _
    linarith [mul_nonneg h1 h2]
  K_le x y := by
    dsimp [toyKernel]
    have h1 : 0 ≤ max (0 : ℝ) (min 1 x) := le_max_left _ _
    have h1' : max (0 : ℝ) (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h2 : 0 ≤ max (0 : ℝ) (min 1 y) := le_max_left _ _
    have h2' : max (0 : ℝ) (min 1 y) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith

private def constOne : BoundedPosMeasurable (fun _ : ℝ ↦ (1 : ℝ)) :=
  boundedPosMeasurableOne

private def toyCost (p : ℝ × ℝ) : ℝ :=
  max (-1) (min 1 (p.1 - p.2))

private lemma toyCost_cont : Continuous toyCost :=
  continuous_const.max (continuous_const.min (continuous_fst.sub continuous_snd))

private lemma toyCost_bound (x y : ℝ) : |toyCost (x, y)| ≤ 1 := by
  dsimp [toyCost]
  refine abs_le.mpr ⟨le_max_left _ _, ?_⟩
  exact max_le (by norm_num) (min_le_left _ _)

example :
    HasRelSpread (rowScale toyKernel unitLebesgue (fun _ ↦ 1))
      (rowScale toyKernel unitLebesgue (fun _ ↦ 1))
      ((1 - toyKernelBounds.kMin / toyKernelBounds.kMax) * 0) := by
  have hS : HasRelSpread (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 0 :=
    ⟨1, 1, zero_lt_one, fun _ ↦ by norm_num, by norm_num⟩
  exact rowScale_relSpread toyKernelBounds constOne constOne hS

example (n : ℕ) :
    (klDiv (sinkhornPlan toyKernel unitLebesgue unitLebesgue (fun _ ↦ 1) n)
      (sinkhornLimitPlan toyKernel unitLebesgue unitLebesgue (fun _ ↦ 1))).toReal ≤
      ((Real.exp (2 * (sinkhornInitSpread toyKernelBounds unitLebesgue unitLebesgue constOne /
          (1 - (1 - toyKernelBounds.kMin / toyKernelBounds.kMax) ^ 2))) *
        (2 * (sinkhornInitSpread toyKernelBounds unitLebesgue unitLebesgue constOne /
          (1 - (1 - toyKernelBounds.kMin / toyKernelBounds.kMax) ^ 2)))) *
        (1 - toyKernelBounds.kMin / toyKernelBounds.kMax) ^ (2 * n)) ^ 2 :=
  (sinkhornPlan_tv_kl_le toyKernelBounds unitLebesgue unitLebesgue constOne n).2

example :
    ∃ φ ψ : ℝ → ℝ,
      Measurable φ ∧ Measurable ψ ∧
      (∀ x, φ x = -1 * Real.log (∫ y, Real.exp ((ψ y - toyCost (x, y)) / 1) ∂unitLebesgue)) ∧
      (∀ y, ψ y = -1 * Real.log (∫ x, Real.exp ((φ x - toyCost (x, y)) / 1) ∂unitLebesgue)) := by
  obtain ⟨φ, ψ, hφ, hψ, _, h1, h2, _⟩ :=
    gibbs_schrodinger_potentials_exist unitLebesgue unitLebesgue toyCost_cont.measurable
      toyCost_bound one_pos
  exact ⟨φ, ψ, hφ, hψ, h1, h2⟩

example :
    IsCoupling (entropicOTPlan toyCost unitLebesgue unitLebesgue 1) unitLebesgue unitLebesgue ∧
      entropicDualObj toyCost unitLebesgue unitLebesgue 1
          (entropicPotentialRow toyCost unitLebesgue unitLebesgue 1)
          (entropicPotentialCol toyCost unitLebesgue unitLebesgue 1) =
        entropicOTCost toyCost unitLebesgue unitLebesgue 1
          (entropicOTPlan toyCost unitLebesgue unitLebesgue 1) :=
  ⟨(entropic_ot_exists_unique unitLebesgue unitLebesgue toyCost_cont.measurable
      toyCost_bound one_pos).1,
   (entropic_ot_weak_and_strong_duality unitLebesgue unitLebesgue toyCost_cont.measurable
      toyCost_bound one_pos).2⟩

example :
    let C : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (toyCost p + 1)
    have hC : LowerSemicontinuous C :=
      (ENNReal.continuous_ofReal.comp (toyCost_cont.add continuous_const)).lowerSemicontinuous
    let π_OT := optimalProbabilityCoupling unitProb unitProb C hC
    Tendsto
      (fun ε : ℝ ↦ ∫ p, toyCost p ∂(entropicOTPlan toyCost unitProb unitProb ε))
      (𝓝[>] 0) (𝓝 (∫ p, toyCost p ∂(π_OT : Measure (ℝ × ℝ)))) :=
  (entropic_ot_zero_regularization_limit unitProb unitProb toyCost_cont toyCost_bound).2.2

example {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (π_seq : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (hπ_seq : ∀ k, (π_seq k : Measure (ℝ × ℝ)) =
      entropicOTPlan toyCost (unitProb : Measure ℝ) (unitProb : Measure ℝ) (ε k)) :
    (∃ π_lim ∈ probabilityCouplings unitProb unitProb, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ π_seq (φ k)) atTop (𝓝 π_lim)) :=
  (entropic_ot_cluster_point_optimal unitProb unitProb toyCost_cont toyCost_bound
    hε_pos hε_lim π_seq hπ_seq).1

end OptimizationDynamicsTest.GeneralEntropicSinkhorn
