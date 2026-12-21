/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Transport.MultidimLangevinDiffusion
public import OptimizationDynamics.Transport.NonasymptoticLangevin
import OptimizationDynamics.Transport.MultidimLangevinBias

/-!
# Continuous-time Gibbs invariance, uniqueness, and sharp ULA bias lower bounds (`23.18`, `23.19`)

Passing the time-uniform Euler–Maruyama coupling bound of
`OptimizationDynamics.Transport.MultidimLangevinBias` along `h_k = t / (k + 1) → 0⁺` together
with `NonasymptoticLangevin.nonasymptotic_ula_gibbs_wassersteinTwo_le` establishes:

* `multidimLangevin_gibbs_invariant`: exact invariance of `gibbsMeasure U hU` under the
  constructed continuous-time multidimensional Langevin semigroup for every `t ≥ 0`.
* `multidimLangevin_exists_unique_invariant_gibbs`: global uniqueness in `P₂(ℝ^d)` for every
  `t > 0` and exponential `W₂` convergence `W₂(P_t μ₀, π) ≤ exp(-m t) W₂(μ₀, π)`.
* `multidim_ula_vs_langevin_from_gibbs_le`: uniform-in-horizon `8 (L / m) √(d h)` comparison.
* `multidim_ula_gibbs_bias_tendsto_zero`: vanishing multidimensional ULA stationary bias as
  `h → 0⁺`.
* `multidim_gaussian_ula_bias_lower_bound`: explicit sharp `√(d m) h / 4` lower bound proving
  `π_h ≠ π` for isotropic `d`-dimensional Gaussians (`[dalalyan2017]`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Function Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology BigOperators

namespace OptimizationDynamics.Transport

variable {d : ℕ}

/-! ### 3. Exact continuous-time Gibbs invariance and uniqueness (`23.18`) -/

/-- **Exact Gibbs invariance of the multidimensional nonquadratic Langevin semigroup (23.18).**
For any `C¹` `m`-strongly convex, `L`-smooth potential `U` on `ℝ^d` and every time `t : ℝ≥0`,
`gibbsMeasure U hU` is strictly invariant under `multidimLangevinPush hU t` [durmusmoulines2019].

Adaptation: differs from [durmusmoulines2019] by deducing continuous-time Gibbs invariance via the
Euler–Maruyama discretization limit `h_k = t / (k + 1) → 0⁺` combined with
`gibbsMeasure_ula_bias_le` and synchronous `W₂` contraction. -/
@[main_result, cite durmusmoulines2019 "Section 2" (relation := adapted)]
theorem multidimLangevin_gibbs_invariant [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (t : ℝ≥0) :
    multidimLangevinPush hU t (gibbsMeasure U hU) = gibbsMeasure U hU := by
  by_cases ht0 : t = 0
  · subst ht0
    apply WassersteinPProbability.ext
    apply ProbabilityMeasure.toMeasure_injective
    let := isMarkovKernel_multidimLangevinKernel hU 0
    change multidimLangevinKernel gradU L 0 ∘ₘ ((gibbsMeasure U hU).toProbabilityMeasure :
      Measure _) = _
    rw [multidimLangevinKernel_zero hU, Measure.id_comp]
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm (by exact_mod_cast ht0))
  obtain ⟨xStar, hstar⟩ := hU.exists_grad_eq_zero
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  let μg := gibbsMeasure U hU
  let K : ℕ := ⌈(t : ℝ) * L⌉₊
  have hstep_le (n : ℕ) : (t : ℝ) / ((K + n + 1 : ℕ) : ℝ) ≤ 1 / L := by
    have hK_ge : (t : ℝ) * L ≤ (K : ℝ) := Nat.le_ceil _
    have hden_pos : (0 : ℝ) < ((K + n + 1 : ℕ) : ℝ) := by positivity
    have hden_ge : (t : ℝ) * L ≤ ((K + n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_div_iff₀ hden_pos hL0]; linarith
  have hstep_pos (n : ℕ) : 0 < (t : ℝ) / ((K + n + 1 : ℕ) : ℝ) := by positivity
  let M_g : ℝ := ∫ x, ‖x - xStar‖ ^ 2 ∂(μg.toProbabilityMeasure : Measure _)
  have hbound (n : ℕ) :
      dist (multidimLangevinPush hU t μg) μg ≤
        2 * (4 * (L / m) * Real.sqrt ((d : ℝ) * ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)))) +
          (L / m) * Real.sqrt (2 * (d : ℝ) * ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)) +
            L ^ 2 * (M_g + 2 * (d : ℝ) / m) *
              ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)) ^ 2) := by
    let k : ℕ := K + n + 1
    let h_n : ℝ≥0 := ⟨(t : ℝ) / (k : ℝ), (hstep_pos n).le⟩
    have hh0 : 0 < (h_n : ℝ) := hstep_pos n
    have hhL : (h_n : ℝ) ≤ 1 / L := hstep_le n
    have hkh : k • h_n = t := by
      apply NNReal.coe_injective
      rw [NNReal.coe_nsmul, nsmul_eq_mul]
      dsimp [h_n]
      exact mul_div_cancel₀ _ (by positivity)
    have hdisc : dist (ulaIterate hU hh0 hhL μg k) (multidimLangevinPush hU t μg) ≤
        (L / m) * Real.sqrt (2 * (d : ℝ) * (h_n : ℝ) +
          L ^ 2 * (M_g + 2 * (d : ℝ) / m) * (h_n : ℝ) ^ 2) := by
      simpa [hkh] using multidim_ula_vs_langevin_wasserstein_two_le hU hstar hh0 hhL μg k
    have hula : dist (ulaIterate hU hh0 hhL μg k) μg ≤
        8 * (L / m) * Real.sqrt ((d : ℝ) * (h_n : ℝ)) := by
      have hraw := nonasymptotic_ula_gibbs_wassersteinTwo_le hU hh0 hhL μg k
      have hdist0 : dist μg (gibbsMeasure U hU) = 0 := dist_self _
      rw [hdist0, mul_zero, zero_add] at hraw
      exact hraw
    have htri := dist_triangle (multidimLangevinPush hU t μg) (ulaIterate hU hh0 hhL μg k) μg
    rw [dist_comm (multidimLangevinPush hU t μg) (ulaIterate hU hh0 hhL μg k)] at htri
    change dist (ulaIterate hU hh0 hhL μg k) (multidimLangevinPush hU t μg) ≤
      (L / m) * Real.sqrt (2 * (d : ℝ) * ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)) +
        L ^ 2 * (M_g + 2 * (d : ℝ) / m) * ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)) ^ 2) at hdisc
    change dist (ulaIterate hU hh0 hhL μg k) μg ≤
      8 * (L / m) * Real.sqrt ((d : ℝ) * ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ))) at hula
    linarith
  have hlim : Tendsto (fun n : ℕ ↦
      2 * (4 * (L / m) * Real.sqrt ((d : ℝ) * ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)))) +
        (L / m) * Real.sqrt (2 * (d : ℝ) * ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)) +
          L ^ 2 * (M_g + 2 * (d : ℝ) / m) *
            ((t : ℝ) / ((K + n + 1 : ℕ) : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((K + n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ ↦ ((K + n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (K + 1) |> fun h ↦ by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h)
      exact tendsto_const_nhds.div_atTop ht1
    have hcont : Continuous (fun s : ℝ ↦
        2 * (4 * (L / m) * Real.sqrt ((d : ℝ) * s)) +
          (L / m) * Real.sqrt (2 * (d : ℝ) * s +
            L ^ 2 * (M_g + 2 * (d : ℝ) / m) * s ^ 2)) := by fun_prop
    have h0 : 2 * (4 * (L / m) * Real.sqrt ((d : ℝ) * 0)) +
        (L / m) * Real.sqrt (2 * (d : ℝ) * 0 + L ^ 2 * (M_g + 2 * (d : ℝ) / m) * (0 : ℝ) ^ 2) =
        0 := by simp
    simpa only [Function.comp_def, h0] using (hcont.tendsto 0).comp hzero
  exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) dist_nonneg)

/-- **Global uniqueness and exponential `W₂` convergence to `gibbsMeasure U hU` (23.18).**
For every `C¹` `m`-strongly convex, `L`-smooth potential `U` on `ℝ^d`:
1. `gibbsMeasure U hU` is invariant for every `P_t` (`t ≥ 0`),
2. for every `t > 0`, `gibbsMeasure U hU` is the UNIQUE invariant measure in `P₂(ℝ^d)`,
3. for every `t ≥ 0` and every `μ₀ ∈ P₂(ℝ^d)`,
   `W₂(P_t μ₀, gibbsMeasure U hU) ≤ exp(-m t) * W₂(μ₀, gibbsMeasure U hU)`
   [durmusmoulines2019].

Adaptation: differs from [durmusmoulines2019] by establishing uniqueness and exponential `W₂`
convergence for the constructed continuous-time multidimensional diffusion semigroup. -/
@[main_result, cite durmusmoulines2019 "Section 2" (relation := adapted)]
theorem multidimLangevin_exists_unique_invariant_gibbs [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    (∀ t : ℝ≥0, multidimLangevinPush hU t (gibbsMeasure U hU) = gibbsMeasure U hU) ∧
    (∀ t : ℝ≥0, 0 < t → ∀ ν : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)),
      multidimLangevinPush hU t ν = ν → ν = gibbsMeasure U hU) ∧
    (∀ t : ℝ≥0, ∀ μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)),
      dist (multidimLangevinPush hU t μ₀) (gibbsMeasure U hU) ≤
        Real.exp (-m * (t : ℝ)) * dist μ₀ (gibbsMeasure U hU)) := by
  have hinv := multidimLangevin_gibbs_invariant hU
  refine ⟨hinv, fun t ht ν hν ↦ ?_, fun t μ₀ ↦ ?_⟩
  · have hc := multidimLangevin_wasserstein_two_contraction hU t ν (gibbsMeasure U hU)
    rw [hν, hinv t] at hc
    have hlt : Real.exp (-m * (t : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [hU.hm_pos, (show (0 : ℝ) < t from ht)])
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := ν) (y := gibbsMeasure U hU)])
  · simpa [hinv t] using multidimLangevin_wasserstein_two_contraction hU t μ₀ (gibbsMeasure U hU)

/-! ### 4. Multidimensional ULA bias corollaries and sharp Gaussian lower bound (`23.19`) -/

/-- **Uniform-in-horizon ULA-vs-Langevin `W₂` bound starting from Gibbs (23.19).**
For all `k : ℕ` and `0 < h ≤ 1 / L`,
`W₂(ulaIterate hU hh0 hhL π k, multidimLangevinPush hU (k • h) π) ≤ 8 (L / m) √(d h)`
[durmusmoulines2019].

Adaptation: differs from [durmusmoulines2019] by combining the nonasymptotic ULA bound with
continuous-time Gibbs invariance. -/
@[main_result, cite durmusmoulines2019 "Corollary 1" (relation := adapted)]
theorem multidim_ula_vs_langevin_from_gibbs_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {h : ℝ≥0} (hh0 : 0 < (h : ℝ)) (hhL : (h : ℝ) ≤ 1 / L) (k : ℕ) :
    dist (ulaIterate hU hh0 hhL (gibbsMeasure U hU) k)
      (multidimLangevinPush hU (k • h) (gibbsMeasure U hU)) ≤
        8 * (L / m) * Real.sqrt ((d : ℝ) * (h : ℝ)) := by
  rw [multidimLangevin_gibbs_invariant hU (k • h)]
  simpa using nonasymptotic_ula_gibbs_wassersteinTwo_le hU hh0 hhL (gibbsMeasure U hU) k

/-- **Vanishing multidimensional ULA stationary bias as `h → 0⁺` (23.19).**
For any `C¹` `m`-strongly convex, `L`-smooth potential `U` on `ℝ^d`,
`W₂(ulaInvariant h, gibbsMeasure U hU) → 0` as `h → 0⁺` [durmusmoulines2019].

Adaptation: differs from [durmusmoulines2019] by formulating the vanishing-bias limit along
`𝓝[>] 0` directly from `gibbsMeasure_ula_bias_le`. -/
@[main_result, cite durmusmoulines2019 "Theorem 5" (relation := adapted)]
theorem multidim_ula_gibbs_bias_tendsto_zero [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    Tendsto (fun h : ℝ ↦
      if hh : 0 < h ∧ h ≤ 1 / L then
        dist (ulaInvariant hU hh.1 hh.2) (gibbsMeasure U hU)
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun h : ℝ ↦ 4 * (L / m) * Real.sqrt ((d : ℝ) * h))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ 4 * (L / m) * Real.sqrt ((d : ℝ) * h)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun h ↦ by
      split_ifs
      · exact dist_nonneg
      · exact le_rfl)
    ?_ hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos one_pos hU.hL_pos))] with h hh0 hhL
  have hh : 0 < h ∧ h ≤ 1 / L := ⟨hh0, hhL.le⟩
  rw [dite_eq_left hh]
  exact gibbsMeasure_ula_bias_le hU hh.1 hh.2

/-- **Sharp `√d · h` lower bound and strict Gibbs non-invariance for isotropic `d`-dimensional
Gaussians (23.19).** For `U(x) = (m / 2) ‖x‖²` (`m > 0`), `d ≥ 1`, and `0 < h < 1 / m`,
`W₂(ulaInvariant h, gibbsMeasure U hU) ≥ √(d * m) * h / 4 > 0`, proving `π_h ≠ π` and matching
the dimension scaling of `gibbsMeasure_ula_bias_le` [dalalyan2017].

Adaptation: differs from [dalalyan2017] by proving the explicit `√(d m) h / 4` lower bound via
the stationary second-moment identity and the `W₂` triangle inequality against `δ₀`. -/
@[main_result, cite dalalyan2017 "Section 2" (relation := adapted)]
theorem multidim_gaussian_ula_bias_lower_bound [Fact ((1 : ℝ) ≤ 2)]
    {m : ℝ} (hm : 0 < m) (hd : 1 ≤ d) {h : ℝ} (hh0 : 0 < h) (hhm : h < 1 / m) :
    let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (m / 2) * ‖x‖ ^ 2
    let gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ m • x
    let hU : IsStronglyConvexSmooth U gradU m m :=
      ⟨hm, le_rfl,
        fun x ↦ by
          have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
              ((2 : ℝ) • innerSL ℝ x) x := by
            have := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
            convert this using 1
            · funext y; exact (real_inner_self_eq_norm_sq y).symm
            · ext v; simp [real_inner_comm x v]; ring
          convert hsq.const_mul (m / 2) using 1
          ext v; simp [gradU]; ring,
        fun x y ↦ by
          rw [← smul_sub, inner_smul_left, real_inner_self_eq_norm_sq]
          simp,
        fun x y ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm.le]⟩
    Real.sqrt ((d : ℝ) * m) * h / 4 ≤
        dist (ulaInvariant hU hh0 hhm.le) (gibbsMeasure U hU) ∧
      ulaInvariant hU hh0 hhm.le ≠ gibbsMeasure U hU := by
  intro U gradU hU
  let δ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨(Measure.dirac 0).toProbabilityMeasure, by simp⟩
  have hdist_zero (μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
      dist μ δ₀ = Real.sqrt (∫ x, ‖x‖ ^ 2
        ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have hcost_eq : wassersteinPCost 2
        (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) =
        ∫⁻ x, edist x 0 ^ (2 : ℝ)
          ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine le_antisymm ?_ (le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_)
      · let coup :=
          (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))).prod
            (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
        have hfst_c : Measure.map Prod.fst coup =
            (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
          simp [coup]
        have hsnd_c : Measure.map Prod.snd coup = Measure.dirac 0 := by
          simp [coup]
        calc wassersteinPCost 2 _ _
            ≤ ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂coup :=
              wassersteinPCost_le_lintegral ⟨hfst_c, hsnd_c⟩
          _ = ∫⁻ x, edist x 0 ^ (2 : ℝ)
                ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
              have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                  edist p.1 p.2 ^ (2 : ℝ)) := by fun_prop
              rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
              simp_rw [lintegral_dirac]
      · have hzero : ∀ᵐ p ∂γ, p.2 = 0 := by
          have hs := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν {0}ᶜ) hγ.2
          rw [Measure.map_apply measurable_snd (measurableSet_singleton 0).compl,
            Measure.dirac_apply' 0 (measurableSet_singleton 0).compl] at hs
          rw [ae_iff]
          convert hs using 2
          · ext p; simp
          · simp
        refine le_of_eq ?_
        calc ∫⁻ x, edist x 0 ^ (2 : ℝ)
                ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
            = ∫⁻ p, edist p.1 0 ^ (2 : ℝ) ∂γ := by
                rw [← hγ.1, MeasureTheory.lintegral_map (by fun_prop) measurable_fst]
          _ = ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂γ := by
                refine lintegral_congr_ae ?_
                filter_upwards [hzero] with p hp; rw [hp]
    have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
      convert μ.2 using 2 with x
      simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have hsq : dist μ δ₀ ^ 2 = ∫ x, ‖x‖ ^ 2
        ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [show dist μ δ₀ ^ 2 = dist μ δ₀ ^ (2 : ℝ) from (Real.rpow_two _).symm,
        WassersteinPProbability.dist_rpow_eq_cost]
      change (wassersteinPCost 2
        (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) (Measure.dirac 0)).toReal = _
      rw [hcost_eq,
        show (∫⁻ x, edist x 0 ^ (2 : ℝ)
            ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))) =
          ENNReal.ofReal (∫ x, ‖x‖ ^ 2
            ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))) by
          rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun x ↦ ?_
          simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)],
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  have hM_gibbs : ∫ x, ‖x‖ ^ 2
      ∂((gibbsMeasure U hU).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) / m := by
    have heq : ((gibbsMeasure U hU).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) =
        (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))).map
          (fun z ↦ (Real.sqrt m)⁻¹ • z) := by
      have hm_sqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
      rw [gibbsMeasure_coe, stdNormalVec_eq_withDensity]
      have hscale (x : EuclideanSpace ℝ (Fin d)) :
          Real.exp (-U x) = Real.exp (-(‖Real.sqrt m • x‖ ^ 2 / 2)) := by
        dsimp [U]
        rw [norm_smul, Real.norm_of_nonneg hm_sqrt.le, mul_pow, Real.sq_sqrt hm.le]
        ring_nf
      have hcv := euclidean_integral_affine_smul d 0 hm_sqrt
        (f := fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖z‖ ^ 2 / 2)))
        (by fun_prop : Continuous _).aestronglyMeasurable
      have hstd_Z : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(‖z‖ ^ 2 / 2)) ∂volume =
          (2 * Real.pi) ^ ((d : ℝ) / 2) := by
        have := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν Set.univ)
          (stdNormalVec_eq_withDensity d)
        simp only [measure_univ] at this
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
        have hint_e : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-‖z‖ ^ 2 / 2)) volume := by
          have h0 := euclidean_integrable_norm_pow_exp_neg_sq d 0 0 (by norm_num : (0 : ℝ) < 1 / 2)
          exact h0.congr (ae_of_all _ fun z ↦ by
            simp only [pow_zero, one_mul, sub_zero]; congr 1; ring)
        have hcd_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ d := by positivity
        have hl : (∫⁻ z : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2))
              ∂volume) =
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
              ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / 2) ∂volume) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_e.const_mul _)
            (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
        rw [hl] at this
        have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ^ d *
            ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / 2) ∂volume = 1 := by
          have := congrArg ENNReal.toReal this.symm
          rwa [ENNReal.toReal_ofReal (mul_nonneg hcd_pos.le
            (integral_nonneg fun _ ↦ by positivity)), ENNReal.toReal_one] at this
        have hsqrt_pow : (Real.sqrt (2 * Real.pi)) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        have hinv : (Real.sqrt (2 * Real.pi)) ^ d * (Real.sqrt (2 * Real.pi))⁻¹ ^ d = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_pow]
        have hstd_eq : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / 2) ∂volume =
            (2 * Real.pi) ^ ((d : ℝ) / 2) := by
          calc ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / 2) ∂volume
              = (Real.sqrt (2 * Real.pi)) ^ d * ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
                  ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / 2) ∂volume) := by
                  rw [← mul_assoc, hinv, one_mul]
            _ = (2 * Real.pi) ^ ((d : ℝ) / 2) := by rw [h1, mul_one, hsqrt_pow]
        simpa only [show ∀ z : EuclideanSpace ℝ (Fin d), -(‖z‖ ^ 2 / 2) = -‖z‖ ^ 2 / 2
          from fun _ ↦ by ring] using hstd_eq
      have hZ : gibbsPartition U =
          ((Real.sqrt m) ^ d)⁻¹ * (2 * Real.pi) ^ ((d : ℝ) / 2) := by
        rw [gibbsPartition]
        simp_rw [hscale]
        have hcv' : ∫ x : EuclideanSpace ℝ (Fin d),
              Real.exp (-(‖Real.sqrt m • x‖ ^ 2 / 2)) ∂volume =
            ((Real.sqrt m) ^ d)⁻¹ *
              ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(‖z‖ ^ 2 / 2)) ∂volume := by
          simpa using hcv
        rw [hcv', hstd_Z]
      ext A hA
      rw [withDensity_apply _ hA, Measure.map_apply (continuous_const_smul _).measurable hA,
        withDensity_apply _ ((continuous_const_smul _).measurable hA),
        ← lintegral_indicator hA,
        ← lintegral_indicator ((continuous_const_smul _).measurable hA)]
      have hvol := euclidean_volume_map_affine d 0 (inv_pos.mpr hm_sqrt)
      simp only [zero_add] at hvol
      have hgd_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (gibbsDensity U y)) := by
        refine ENNReal.measurable_ofReal.comp ?_
        unfold gibbsDensity
        dsimp [U]
        fun_prop
      have hmap_lhs : ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal (gibbsDensity U y)) x ∂volume =
          ENNReal.ofReal ((Real.sqrt m) ^ d)⁻¹ *
            ∫⁻ z, ((fun z ↦ (Real.sqrt m)⁻¹ • z) ⁻¹' A).indicator
              (fun z ↦ ENNReal.ofReal (gibbsDensity U ((Real.sqrt m)⁻¹ • z))) z ∂volume := by
        have h1 := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (f := A.indicator (fun y ↦ ENNReal.ofReal (gibbsDensity U y)))
          (g := fun z ↦ (Real.sqrt m)⁻¹ • z)
          (hgd_meas.indicator hA)
          (continuous_const_smul _).measurable
        rw [hvol, lintegral_smul_measure, smul_eq_mul, inv_pow, inv_inv] at h1
        have hmul : ENNReal.ofReal ((Real.sqrt m) ^ d)⁻¹ *
            ENNReal.ofReal ((Real.sqrt m) ^ d) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
            ENNReal.ofReal_one]
        calc ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal (gibbsDensity U y)) x ∂volume
            = ENNReal.ofReal ((Real.sqrt m) ^ d)⁻¹ *
                (ENNReal.ofReal ((Real.sqrt m) ^ d) *
                  ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal (gibbsDensity U y)) x ∂volume) := by
                rw [← mul_assoc, hmul, one_mul]
          _ = ENNReal.ofReal ((Real.sqrt m) ^ d)⁻¹ *
                ∫⁻ z, A.indicator (fun y ↦ ENNReal.ofReal (gibbsDensity U y))
                  ((Real.sqrt m)⁻¹ • z) ∂volume := by rw [h1]
          _ = _ := rfl
      rw [hmap_lhs]
      have hpull_ind : ENNReal.ofReal ((Real.sqrt m) ^ d)⁻¹ *
            ∫⁻ z, ((fun z ↦ (Real.sqrt m)⁻¹ • z) ⁻¹' A).indicator
              (fun z ↦ ENNReal.ofReal (gibbsDensity U ((Real.sqrt m)⁻¹ • z))) z ∂volume =
          ∫⁻ z, ((fun z ↦ (Real.sqrt m)⁻¹ • z) ⁻¹' A).indicator
              (fun z ↦ ENNReal.ofReal (((Real.sqrt m) ^ d)⁻¹ *
                gibbsDensity U ((Real.sqrt m)⁻¹ • z))) z ∂volume := by
        have hmf : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
            ((fun z ↦ (Real.sqrt m)⁻¹ • z) ⁻¹' A).indicator
              (fun z ↦ ENNReal.ofReal (gibbsDensity U ((Real.sqrt m)⁻¹ • z))) z) :=
          (hgd_meas.comp (continuous_const_smul _).measurable).indicator
            ((continuous_const_smul _).measurable hA)
        rw [← lintegral_const_mul _ hmf]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : (Real.sqrt m)⁻¹ • z ∈ A
        · simp only [Set.indicator_of_mem (show z ∈ (fun z ↦ (Real.sqrt m)⁻¹ • z) ⁻¹' A from hz)]
          exact (ENNReal.ofReal_mul (by positivity)).symm
        · simp [hz]
      rw [hpull_ind]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : (Real.sqrt m)⁻¹ • z ∈ A
      · simp only [Set.indicator_of_mem (show z ∈ (fun z ↦ (Real.sqrt m)⁻¹ • z) ⁻¹' A from hz)]
        congr 1
        dsimp [gibbsDensity]
        rw [hZ, hscale, smul_smul, mul_inv_cancel₀ hm_sqrt.ne', one_smul]
        have hsqrt_pow : (Real.sqrt (2 * Real.pi)) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rw [inv_pow, hsqrt_pow, show -(‖z‖ ^ 2 / 2) = -‖z‖ ^ 2 / 2 by ring]
        field_simp [(show (Real.sqrt m) ^ d ≠ 0 by positivity),
          (show (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 by positivity)]
      · simp [hz]
    rw [heq,
      integral_map (continuous_const_smul _).aemeasurable
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 2).aestronglyMeasurable]
    have hsq (z : EuclideanSpace ℝ (Fin d)) : ‖(Real.sqrt m)⁻¹ • z‖ ^ 2 = m⁻¹ * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hm.le]
    simp_rw [hsq, integral_const_mul, integral_norm_sq_stdNormalVec]
    ring
  have hM_ula : ∫ x, ‖x‖ ^ 2
      ∂((ulaInvariant hU hh0 hhm.le).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) =
      ((d : ℝ) / m) / (1 - m * h / 2) := by
    let π_h := ulaInvariant hU hh0 hhm.le
    let E := EuclideanSpace ℝ (Fin d)
    have hinv : (π_h.toProbabilityMeasure : Measure E) =
        ((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E)).map
          (fun q ↦ langevinStep h gradU q.1 q.2) := by
      have := congrArg (fun ν : WassersteinPProbability 2 0 ↦
        (ν.toProbabilityMeasure : Measure E)) (ulaInvariant_iterate_eq hU hh0 hhm.le 1)
      rw [ulaIterate_succ, ulaIterate_zero] at this
      have h1 : (π_h.toProbabilityMeasure : Measure E) =
          ((ulaIterate hU hh0 hhm.le π_h 1).toProbabilityMeasure : Measure E) :=
        this.symm
      rw [h1]
      ext A hA
      let := isMarkovKernel_ulaKernel hU h
      have hF : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep h gradU q.1 q.2) := measurable_ulaMap hU h measurable_id
      change (ulaKernel gradU h ∘ₘ (π_h.toProbabilityMeasure : Measure E)) A = _
      rw [Measure.bind_apply hA (ulaKernel gradU h).aemeasurable,
        Measure.map_apply hF hA, Measure.prod_apply (hF hA), ← h1]
      refine lintegral_congr fun x ↦ ?_
      rw [ulaKernel_apply_eq hU x]
      exact Measure.map_apply (hF.comp (measurable_prodMk_left (x := x))) hA
    have hstat : ∫ x, ‖x‖ ^ 2 ∂(π_h.toProbabilityMeasure : Measure E) =
        (1 - m * h) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂(π_h.toProbabilityMeasure : Measure E) +
          2 * (d : ℝ) * h := by
      have hF : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep h gradU q.1 q.2) := measurable_ulaMap hU h measurable_id
      conv_lhs => rw [hinv]
      rw [integral_map hF.aemeasurable
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 2).aestronglyMeasurable]
      have hstep (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
          ‖langevinStep h gradU q.1 q.2‖ ^ 2 =
            (1 - m * h) ^ 2 * ‖q.1‖ ^ 2 +
              2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪q.1, q.2⟫ +
              (2 * h) * ‖q.2‖ ^ 2 := by
        have hlin : langevinStep h gradU q.1 q.2 =
            (1 - m * h) • q.1 + Real.sqrt (2 * h) • q.2 := by
          dsimp [langevinStep, gradientStep, gradU]; module
        have hmh : m * h < 1 := by rwa [lt_div_iff₀' hm] at hhm
        rw [hlin, norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr hmh.le),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          inner_smul_left, inner_smul_right]
        simp only [conj_trivial]; ring
      simp_rw [hstep]
      have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
          (π_h.toProbabilityMeasure : Measure E) := by
        refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
        convert π_h.2 using 2 with x
        simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      have hint_1 := (hint_x.comp_fst (stdNormalVec d : Measure E)).const_mul ((1 - m * h) ^ 2)
      have hint_3 := ((stdNormalVec_norm_pow_integrable d 2).comp_snd
        (π_h.toProbabilityMeasure : Measure E)).const_mul (2 * h)
      have h1mh : 0 ≤ 1 - m * h := by
        have : m * h < 1 := by rwa [lt_div_iff₀' hm] at hhm
        linarith
      have hint_2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪q.1, q.2⟫)
          ((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E)) := by
        refine Integrable.mono' (hint_1.add hint_3)
          (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦ _).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            have hcs := abs_real_inner_le_norm q.1 q.2
            have hmul_cs : 2 * (1 - m * h) * Real.sqrt (2 * h) * |⟪q.1, q.2⟫| ≤
                2 * (1 - m * h) * Real.sqrt (2 * h) * (‖q.1‖ * ‖q.2‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            change _ ≤ (1 - m * h) ^ 2 * ‖q.1‖ ^ 2 + 2 * h * ‖q.2‖ ^ 2
            nlinarith [sq_nonneg ((1 - m * h) * ‖q.1‖ - Real.sqrt (2 * h) * ‖q.2‖),
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * h), hmul_cs])
      have h12 : ∫ q, ((1 - m * h) ^ 2 * ‖q.1‖ ^ 2 +
            2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪q.1, q.2⟫ +
            2 * h * ‖q.2‖ ^ 2)
          ∂((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E)) =
          (∫ q, ((1 - m * h) ^ 2 * ‖q.1‖ ^ 2 +
            2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪q.1, q.2⟫)
            ∂((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E))) +
          ∫ q, 2 * h * ‖q.2‖ ^ 2
            ∂((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E)) := by
        simpa only [Pi.add_apply] using integral_add (hint_1.add hint_2) hint_3
      have h12' : ∫ q, ((1 - m * h) ^ 2 * ‖q.1‖ ^ 2 +
            2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪q.1, q.2⟫)
          ∂((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E)) =
          (∫ q, (1 - m * h) ^ 2 * ‖q.1‖ ^ 2
            ∂((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E))) +
          ∫ q, 2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪q.1, q.2⟫
            ∂((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E)) := by
        simpa only [Pi.add_apply] using integral_add hint_1 hint_2
      rw [h12, h12']
      have hcr0 : ∫ q, 2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪q.1, q.2⟫
          ∂((π_h.toProbabilityMeasure : Measure E).prod (stdNormalVec d : Measure E)) = 0 := by
        rw [MeasureTheory.integral_prod _ hint_2]
        have hi (x : EuclideanSpace ℝ (Fin d)) :
            ∫ z, 2 * (1 - m * h) * Real.sqrt (2 * h) * ⟪x, z⟫
              ∂(stdNormalVec d : Measure E) = 0 := by
          rw [integral_const_mul]
          have hlin : ∫ z, ⟪x, z⟫ ∂(stdNormalVec d : Measure E) =
              ⟪x, ∫ z, z ∂(stdNormalVec d : Measure E)⟫ :=
            (innerSL ℝ x).integral_comp_comm (stdNormalVec_integrable_id d)
          rw [hlin, integral_stdNormalVec_eq_zero, inner_zero_right, mul_zero]
        simp_rw [hi]
        simp
      rw [hcr0, add_zero, integral_const_mul, integral_const_mul,
        MeasureTheory.integral_prod _ (hint_x.comp_fst _),
        MeasureTheory.integral_prod _ ((stdNormalVec_norm_pow_integrable d 2).comp_snd _)]
      simp only [integral_const, smul_eq_mul, integral_norm_sq_stdNormalVec, probReal_univ,
        one_mul]
      ring
    have hmh_lt : m * h < 1 := by rwa [lt_div_iff₀' hm] at hhm
    have hden_pos : 0 < 1 - m * h / 2 := by linarith
    have hcoeff : 1 - (1 - m * h) ^ 2 = 2 * m * h * (1 - m * h / 2) := by ring
    have hmul : (2 * m * h * (1 - m * h / 2)) *
        ∫ x, ‖x‖ ^ 2 ∂(π_h.toProbabilityMeasure : Measure E) = 2 * (d : ℝ) * h := by
      linarith [hstat, hcoeff]
    calc ∫ x, ‖x‖ ^ 2 ∂(π_h.toProbabilityMeasure : Measure E)
        = (2 * (d : ℝ) * h) / (2 * m * h * (1 - m * h / 2)) :=
          eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact hmul)
      _ = ((d : ℝ) / m) / (1 - m * h / 2) := by
          field_simp [hm.ne', hh0.ne', hden_pos.ne']
  have htri : dist (ulaInvariant hU hh0 hhm.le) δ₀ - dist (gibbsMeasure U hU) δ₀ ≤
      dist (ulaInvariant hU hh0 hhm.le) (gibbsMeasure U hU) := by
    linarith [dist_triangle (ulaInvariant hU hh0 hhm.le) (gibbsMeasure U hU) δ₀]
  have hmh_lt : m * h < 1 := by rwa [lt_div_iff₀' hm] at hhm
  have hden_pos : 0 < 1 - m * h / 2 := by linarith
  have hgap : Real.sqrt ((d : ℝ) * m) * h / 4 ≤
      Real.sqrt (((d : ℝ) / m) / (1 - m * h / 2)) - Real.sqrt ((d : ℝ) / m) := by
    have hfact : Real.sqrt (((d : ℝ) / m) / (1 - m * h / 2)) - Real.sqrt ((d : ℝ) / m) =
        Real.sqrt ((d : ℝ) / m) * (1 / Real.sqrt (1 - m * h / 2) - 1) := by
      rw [Real.sqrt_div (by positivity), mul_sub, mul_one, mul_one_div]
    have hinv_ge : m * h / 4 ≤ 1 / Real.sqrt (1 - m * h / 2) - 1 := by
      have hs_pos : 0 < Real.sqrt (1 - m * h / 2) := Real.sqrt_pos.mpr hden_pos
      have hs_le : Real.sqrt (1 - m * h / 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith [mul_pos hm hh0])
      have hrat : 1 / Real.sqrt (1 - m * h / 2) - 1 =
          (m * h / 2) / (Real.sqrt (1 - m * h / 2) * (1 + Real.sqrt (1 - m * h / 2))) := by
        have hsq := Real.sq_sqrt hden_pos.le
        have hsum_pos : 0 < 1 + Real.sqrt (1 - m * h / 2) := by positivity
        rw [eq_div_iff (mul_pos hs_pos hsum_pos).ne', sub_mul, ← mul_assoc,
          one_div_mul_cancel hs_pos.ne', one_mul, one_mul]
        nlinarith [hsq]
      rw [hrat]
      have hden_le : Real.sqrt (1 - m * h / 2) * (1 + Real.sqrt (1 - m * h / 2)) ≤ 2 := by
        nlinarith [hs_le, hs_pos]
      calc m * h / 4 = (m * h / 2) / 2 := by ring
        _ ≤ (m * h / 2) / (Real.sqrt (1 - m * h / 2) * (1 + Real.sqrt (1 - m * h / 2))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    rw [hfact]
    calc Real.sqrt ((d : ℝ) * m) * h / 4
        = Real.sqrt ((d : ℝ) / m) * (m * h / 4) := by
          have h1 : Real.sqrt ((d : ℝ) * m) = Real.sqrt ((d : ℝ) / m) * m := by
            rw [Real.sqrt_div (Nat.cast_nonneg d)]
            calc Real.sqrt ((d : ℝ) * m)
                = Real.sqrt (d : ℝ) * Real.sqrt m := Real.sqrt_mul (Nat.cast_nonneg d) m
              _ = Real.sqrt (d : ℝ) / Real.sqrt m * (Real.sqrt m * Real.sqrt m) := by
                  field_simp [(Real.sqrt_pos.mpr hm).ne']
              _ = Real.sqrt (d : ℝ) / Real.sqrt m * m := by rw [Real.mul_self_sqrt hm.le]
          rw [h1]; ring
      _ ≤ Real.sqrt ((d : ℝ) / m) * (1 / Real.sqrt (1 - m * h / 2) - 1) :=
          mul_le_mul_of_nonneg_left hinv_ge (Real.sqrt_nonneg _)
  have hlow : Real.sqrt ((d : ℝ) * m) * h / 4 ≤
      dist (ulaInvariant hU hh0 hhm.le) (gibbsMeasure U hU) := by
    rw [hdist_zero, hdist_zero, hM_ula, hM_gibbs] at htri
    exact hgap.trans htri
  have hpos : 0 < Real.sqrt ((d : ℝ) * m) * h / 4 := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
    positivity
  refine ⟨hlow, fun heq ↦ ?_⟩
  rw [heq, dist_self] at hlow
  linarith

end OptimizationDynamics.Transport
