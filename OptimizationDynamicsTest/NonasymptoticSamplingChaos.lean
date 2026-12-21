/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.HilbertSampling
import OptimizationDynamics.Transport.EuclideanGibbs
import OptimizationDynamics.Transport.GaussianSmoothing
import OptimizationDynamics.Transport.MalaInvariance
import OptimizationDynamics.Transport.NonasymptoticLangevin
import OptimizationDynamics.Transport.EmpiricalWasserstein
import OptimizationDynamics.Transport.PropagationOfChaos
import OptimizationDynamics.Transport.ContinuousPropagationOfChaos
import OptimizationDynamics.Game.MeanField.GeneralEmpiricalConvergence
import OptimizationDynamics.Game.MeanField.GeneralApproxNash
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests and axiom checks for nonasymptotic sampling, chaos, and Polish MFGs

Covers roadmap items `23.20`, `23.21`, `20.04`, `20.18`, and `20.19`:
* `23.20`: Hilbert ULA contraction, MALA Gibbs invariance, Durmus–Moulines bias & `W₂` bound
* `23.21` / `20.04`: empirical `W₂` LLN, discrete & continuous McKean–Vlasov propagation of chaos
* `20.18` / `20.19`: general Polish empirical cost convergence, MFE fixed point, `ε_N`-Nash
* Axiom audit (`#print axioms`) on every headline theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Topology
open OptimizationDynamics.Transport OptimizationDynamics.Game.MeanField
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.NonasymptoticSamplingChaos

private local instance instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

section SamplingTests

private def quadU : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2

private lemma quadU_stronglyConvexSmooth :
    IsStronglyConvexSmooth quadU (id : EuclideanSpace ℝ (Fin 1) → _) 1 1 where
  hm_pos := by norm_num
  hm_le_L := by norm_num
  hasFDeriv x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x) x := by
      simpa using (hasFDerivAt_id x).norm_sq
    have h1 : HasFDerivAt quadU ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x)) x :=
      h0.const_mul (1 / 2 : ℝ)
    convert h1 using 1
    ext v
    simp [two_smul]
    ring
  strong_mono x y := by simp
  lip x y := by simp

example (k : ℕ) :
    let μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin 1)) :=
      WassersteinPProbability.dirac (by norm_num) 0 0
    dist (ulaIterate quadU_stronglyConvexSmooth (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 1) μ₀ k)
      (gibbsMeasure quadU quadU_stronglyConvexSmooth) ≤
      (3 / 4 : ℝ) ^ k * dist μ₀ (gibbsMeasure quadU quadU_stronglyConvexSmooth) + 4 := by
  intro μ₀
  have h := nonasymptotic_ula_gibbs_wassersteinTwo_le quadU_stronglyConvexSmooth
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 1) μ₀ k
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  norm_num [hsq4] at h ⊢
  exact h

example :
    dist (ulaInvariant quadU_stronglyConvexSmooth (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 1))
      (gibbsMeasure quadU quadU_stronglyConvexSmooth) ≤ 2 := by
  have h := gibbsMeasure_ula_bias_le quadU_stronglyConvexSmooth
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 1)
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  norm_num [hsq4] at h ⊢
  exact h

example :
    ProbabilityTheory.Kernel.Invariant
      (malaKernel quadU (id : EuclideanSpace ℝ (Fin 1) → _) (1 / 4))
      ((gibbsMeasure quadU quadU_stronglyConvexSmooth).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin 1))) :=
  malaKernel_invariant_gibbsMeasure quadU_stronglyConvexSmooth (by norm_num)

end SamplingTests

section ChaosTests

private def δ₀ : WassersteinPProbability 2 (0 : ℝ) :=
  WassersteinPProbability.dirac (by norm_num) 0 0

private def lawDependentSys : DiscreteMcKeanVlasov ℝ ℝ where
  F x μ ξ := (1 / 4 : ℝ) * x + (1 / 4 : ℝ) * dist μ δ₀ + ξ
  ν := Measure.dirac 1
  instProb := inferInstance
  Lx := 1 / 4
  Lμ := 1 / 4
  hLx := by norm_num
  hLμ := by norm_num
  hLip x y μ μ' ξ := by
    have h1 : (1 / 4 : ℝ) * x + (1 / 4 : ℝ) * dist μ δ₀ + ξ -
        ((1 / 4 : ℝ) * y + (1 / 4 : ℝ) * dist μ' δ₀ + ξ) =
        (1 / 4 : ℝ) * (x - y) + (1 / 4 : ℝ) * (dist μ δ₀ - dist μ' δ₀) := by ring
    rw [h1, Real.norm_eq_abs]
    calc |(1 / 4 : ℝ) * (x - y) + (1 / 4 : ℝ) * (dist μ δ₀ - dist μ' δ₀)|
        ≤ |(1 / 4 : ℝ) * (x - y)| + |(1 / 4 : ℝ) * (dist μ δ₀ - dist μ' δ₀)| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * ‖x - y‖ + (1 / 4 : ℝ) * |dist μ δ₀ - dist μ' δ₀| := by
          simp [abs_mul, Real.norm_eq_abs]
      _ ≤ (1 / 4 : ℝ) * ‖x - y‖ + (1 / 4 : ℝ) * dist μ μ' := by
          gcongr; exact abs_dist_sub_le μ μ' δ₀
  hMeas x μ := by fun_prop
  hMom := integrable_dirac (by norm_num)

example : ∃ μs : WassersteinPProbability 2 (0 : ℝ),
    lawDependentSys.mckeanVlasovStep μs = μs ∧
    (∀ (n k : ℕ) (i : Fin (n + 1)),
      ∫ ω : NoiseSpace ℝ ℝ (n + 1) k,
        ‖lawDependentSys.coupledState k ω i - lawDependentSys.limitState μs k ω i‖ ^ 2
          ∂noiseMeasure lawDependentSys.ν μs (n + 1) k ≤
        (lawDependentSys.Lμ / (1 - (lawDependentSys.Lx + lawDependentSys.Lμ))) ^ 2 *
          (∫ z : Fin (n + 1) → ℝ, dist (empiricalW2 (0 : ℝ) z) μs ^ 2
            ∂Measure.pi fun _ : Fin (n + 1) ↦ (μs.toProbabilityMeasure : Measure ℝ))) ∧
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (k : ℕ) (i : Fin (n + 1)),
      ∫ ω : NoiseSpace ℝ ℝ (n + 1) k,
        ‖lawDependentSys.coupledState k ω i - lawDependentSys.limitState μs k ω i‖ ^ 2
          ∂noiseMeasure lawDependentSys.ν μs (n + 1) k < ε) :=
  DiscreteMcKeanVlasov.discrete_mckeanVlasov_uniform_chaos lawDependentSys (by
    change (1 / 4 : ℝ) + 1 / 4 < 1; norm_num)

private def contSys : ContinuousMcKeanVlasov ℝ where
  T := 1
  hT := by norm_num
  b _ _ μ := dist μ δ₀
  Lx := 0
  Lμ := 1
  hLx := by norm_num
  hLμ := by norm_num
  hb_lip _ _ _ _ μ μ' := by
    rw [Real.norm_eq_abs, zero_mul, zero_add, one_mul]
    exact abs_dist_sub_le μ μ' δ₀
  μ _ := δ₀
  hμ_cont := continuous_const
  M2 := 0
  hM2 := by norm_num
  hμ_mom _ _ := by
    have hdir : (δ₀.toProbabilityMeasure : Measure ℝ) = Measure.dirac 0 := rfl
    simp [hdir]

private def contFam : SynchronousCouplingFamily contSys where
  Ω _ := PUnit
  instMeas _ := inferInstance
  P _ := Measure.dirac PUnit.unit
  instProb _ := inferInstance
  X _ _ _ _ := 0
  Xbar _ _ _ _ := 0
  hX_cont _ _ := continuous_const
  hXbar_cont _ _ := continuous_const
  hX_meas _ _ := measurable_const
  hXbar_meas _ _ := measurable_const
  hXbar_law n t _ := by
    have hdir : (δ₀.toProbabilityMeasure : Measure ℝ) = Measure.dirac 0 := rfl
    have hmap : (Measure.dirac PUnit.unit).map (fun _ : PUnit ↦ (0 : Fin (n + 1) → ℝ)) =
        Measure.dirac (0 : Fin (n + 1) → ℝ) := by
      simp
    have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ Measure.dirac (0 : ℝ)) =
        Measure.dirac (0 : Fin (n + 1) → ℝ) := by
      refine Measure.pi_eq
        (μ := fun _ : Fin (n + 1) ↦ Measure.dirac (0 : ℝ)) fun s _ ↦ ?_
      classical
      simp only [Measure.dirac_apply, Set.indicator, Pi.one_apply]
      split_ifs with hm
      · exact (Finset.prod_eq_one fun i _ ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (hm i trivial) h).symm
      · simp only [Set.mem_univ_pi, not_forall] at hm
        obtain ⟨i, hi⟩ := hm
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (ite_eq_right_iff.mpr fun h ↦ absurd h hi)).symm
    change (Measure.dirac PUnit.unit).map (fun _ : PUnit ↦ (0 : Fin (n + 1) → ℝ)) =
      Measure.pi fun _ : Fin (n + 1) ↦ (δ₀.toProbabilityMeasure : Measure ℝ)
    rw [hmap, hdir, hpi]
  hdrift_cont n _ _ := by
    change Continuous fun _ : ℝ ↦
      dist (empiricalW2 (0 : ℝ) (fun _ : Fin (n + 1) ↦ 0)) δ₀ - dist δ₀ δ₀
    exact continuous_const
  hsync_eq n _ _ t _ := by
    have hemp : empiricalW2 (0 : ℝ) (fun _ : Fin (n + 1) ↦ (0 : ℝ)) = δ₀ := by
      apply WassersteinPProbability.ext
      apply Subtype.ext
      ext s hs
      change (empiricalMeasure (fun _ : Fin (n + 1) ↦ (0 : ℝ)) : Measure ℝ) s =
        Measure.dirac (0 : ℝ) s
      rw [empiricalMeasure_apply _ hs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← mul_assoc, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul,
        Measure.dirac_apply' _ hs]
    change (0 : ℝ) - 0 = ∫ s in (0 : ℝ)..t,
      (dist (empiricalW2 (0 : ℝ) (fun _ : Fin (n + 1) ↦ (0 : ℝ))) δ₀ - dist δ₀ δ₀)
    simp [hemp]

example (n : ℕ) (ω : contFam.Ω n) :
    sSup ((fun t ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
      ‖contFam.X n t ω i - contFam.Xbar n t ω i‖ ^ 2) '' Set.Icc 0 contSys.T) ≤
      (3 * contSys.T * contSys.Lμ ^ 2 *
        Real.exp (3 * contSys.T * (contSys.Lx ^ 2 + contSys.Lμ ^ 2) * contSys.T)) *
        ∫ s in (0 : ℝ)..contSys.T,
          dist (empiricalW2 (0 : ℝ) (contFam.Xbar n s ω)) (contSys.μ s) ^ 2 :=
  (continuous_mckeanVlasov_pathSpace_chaos contSys contFam).1 n ω

end ChaosTests

section MFGTests

example :
    let P (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
      Measure.pi fun _ : Fin (n + 1) ↦ (δ₀.toProbabilityMeasure : Measure ℝ)
    Tendsto (fun n : ℕ ↦
        ∫ x : Fin (n + 1) → ℝ, dist (empiricalW2 (0 : ℝ) x) δ₀ ^ 2 ∂P n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
        ∫ x : Fin (n + 1) → ℝ,
          (wassersteinOneEDist (empiricalW2 (0 : ℝ) x).toProbabilityMeasure
            (δ₀.toProbabilityMeasure : Measure ℝ)).toReal ∂P n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
        ∫ x : Fin (n + 1) → ℝ,
          |(n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), (x i + dist (empiricalW2 (0 : ℝ) x) δ₀) -
            ∫ y : ℝ, (y + dist δ₀ δ₀) ∂(δ₀.toProbabilityMeasure : Measure ℝ)| ∂P n)
      atTop (𝓝 0) :=
  general_polish_empirical_law_and_cost_convergence (0 : ℝ) δ₀
    (fun x ν ↦ x + dist ν δ₀) 1 1 (by norm_num) (by norm_num) (fun x x' ν ν' ↦ by
      have h1 : x + dist ν δ₀ - (x' + dist ν' δ₀) = (x - x') + (dist ν δ₀ - dist ν' δ₀) := by ring
      rw [h1, one_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add (by simp [Real.dist_eq]) (abs_dist_sub_le ν ν' δ₀)))

example :
    ∃ μStar : Fin 1 → WassersteinPProbability 2 (0 : ℝ),
      Function.IsFixedPt (fun _ : Fin 1 → WassersteinPProbability 2 (0 : ℝ) ↦ fun _ ↦ δ₀) μStar ∧
      Tendsto (fun m ↦ (fun _ : Fin 1 → WassersteinPProbability 2 (0 : ℝ) ↦ fun _ ↦ δ₀)^[m]
        (fun _ ↦ δ₀)) atTop (𝓝 μStar) := by
  have hcon : ContractingWith (0 : ℝ≥0)
      (fun _ : Fin 1 → WassersteinPProbability 2 (0 : ℝ) ↦ fun _ : Fin 1 ↦ δ₀) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    simp
  exact mfe_exists_of_contraction (0 : ℝ) 0 hcon (fun _ ↦ δ₀)

private def testMFG : DynamicHilbertMFG ℝ ℝ ℝ where
  T := 0
  μ₀ := δ₀
  ν := Measure.dirac 0
  instProb := inferInstance
  a₀ := 0
  f _ x a μ ξ := (1 / 4 : ℝ) * x + (1 / 4 : ℝ) * a + (1 / 4 : ℝ) * dist μ δ₀ + ξ
  Lx := 1 / 4
  La := 1 / 4
  Lμ := 1 / 4
  hLx := by norm_num
  hLa := by norm_num
  hLμ := by norm_num
  hf_lip _ x x' a a' μ μ' ξ := by
    have h1 : (1 / 4 : ℝ) * x + (1 / 4 : ℝ) * a + (1 / 4 : ℝ) * dist μ δ₀ + ξ -
        ((1 / 4 : ℝ) * x' + (1 / 4 : ℝ) * a' + (1 / 4 : ℝ) * dist μ' δ₀ + ξ) =
        (1 / 4 : ℝ) * (x - x') + (1 / 4 : ℝ) * (a - a') +
          (1 / 4 : ℝ) * (dist μ δ₀ - dist μ' δ₀) := by ring
    rw [h1, Real.norm_eq_abs]
    calc |(1 / 4 : ℝ) * (x - x') + (1 / 4 : ℝ) * (a - a') +
            (1 / 4 : ℝ) * (dist μ δ₀ - dist μ' δ₀)|
        ≤ |(1 / 4 : ℝ) * (x - x') + (1 / 4 : ℝ) * (a - a')| +
            |(1 / 4 : ℝ) * (dist μ δ₀ - dist μ' δ₀)| := abs_add_le _ _
      _ ≤ |(1 / 4 : ℝ) * (x - x')| + |(1 / 4 : ℝ) * (a - a')| +
            |(1 / 4 : ℝ) * (dist μ δ₀ - dist μ' δ₀)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (1 / 4 : ℝ) * ‖x - x'‖ + (1 / 4 : ℝ) * dist a a' + (1 / 4 : ℝ) * dist μ μ' := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.norm_eq_abs,
            Real.dist_eq]
          gcongr; exact abs_dist_sub_le μ μ' δ₀
  hf_meas _ _ _ _ := by fun_prop
  hf_mom _ := integrable_dirac enorm_lt_top
  cost _ _ a _ := |a|
  cx := 0
  ca := 1
  cμ := 0
  hcx := by norm_num
  hca := by norm_num
  hcμ := by norm_num
  hc_lip _ _ _ a a' _ _ := by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a a'

example :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, (testMFG.mfgGame (n + 1) 1).IsApproxNashEquilibrium (ε n)
        (fun _ ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ measurable_const, fun _ _ ↦ by simp,
          fun _ _ ↦ by simp [testMFG]⟩) := by
  let αStar : testMFG.AdmissibleControl 1 :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ measurable_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp [testMFG]⟩
  let μStar : ℕ → WassersteinPProbability 2 (0 : ℝ) := fun _ ↦ δ₀
  have hMFE : testMFG.IsMFE αStar μStar := by
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        change (δ₀.toProbabilityMeasure : Measure ℝ) =
          (singleNoiseMeas testMFG.ν δ₀ 0).map id
        exact Measure.map_id.symm
      | succ k => simp [testMFG] at hk
    · intro b
      change ∑ k ∈ Finset.range (0 + 1),
          ∫ (w : SingleNoise ℝ ℝ k), |αStar.act k w| ∂singleNoiseMeas testMFG.ν δ₀ k ≤
        ∑ k ∈ Finset.range (0 + 1),
          ∫ (w : SingleNoise ℝ ℝ k), |b.act k w| ∂singleNoiseMeas testMFG.ν δ₀ k
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have h0 : ∀ w : SingleNoise ℝ ℝ 0, |αStar.act 0 w| = 0 := fun _ ↦ by simp [αStar]
      simp only [h0]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ le_rfl) ?_
        (ae_of_all _ fun _ ↦ abs_nonneg _)
      have hint : Integrable (fun w : SingleNoise ℝ ℝ 0 ↦ dist (b.act 0 w) (0 : ℝ) ^ 2)
          (singleNoiseMeas testMFG.ν δ₀ 0) := b.hInt 0 (by simp [testMFG])
      have hsub : Integrable (fun w : SingleNoise ℝ ℝ 0 ↦ 1 + dist (b.act 0 w) (0 : ℝ) ^ 2)
          (singleNoiseMeas testMFG.ν δ₀ 0) := by
        change Integrable (fun w : ℝ ↦ 1 + dist (b.act 0 w) (0 : ℝ) ^ 2)
          (δ₀.toProbabilityMeasure : Measure ℝ)
        exact (integrable_const _).add hint
      refine hsub.mono' ?_ (ae_of_all _ fun w ↦ ?_)
      · exact ((b.hMeas 0 (by simp [testMFG])).norm).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs, Real.dist_eq, sub_zero, sq_abs]
        have hsq : |b.act 0 w| ^ 2 = b.act 0 w ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|b.act 0 w| - 1)]
  exact DynamicHilbertMFG.hilbert_mfg_approx_nash testMFG (by norm_num) αStar μStar hMFE

end MFGTests

section AxiomAudit

#print axioms hilbert_contractive_sampler_convergence
#print axioms hilbert_ula_contractive_convergence
#print axioms malaKernel_invariant_gibbsMeasure
#print axioms gibbsMeasure_ula_bias_le
#print axioms nonasymptotic_ula_gibbs_wassersteinTwo_le
#print axioms empirical_wassersteinTwo_sq_convergence
#print axioms DiscreteMcKeanVlasov.discrete_mckeanVlasov_propagation_of_chaos
#print axioms DiscreteMcKeanVlasov.discrete_mckeanVlasov_uniform_chaos
#print axioms continuous_mckeanVlasov_pathSpace_chaos
#print axioms general_polish_empirical_law_and_cost_convergence
#print axioms mfe_exists_of_contraction
#print axioms DynamicHilbertMFG.hilbert_mfg_approx_nash

end AxiomAudit

end OptimizationDynamicsTest.NonasymptoticSamplingChaos
