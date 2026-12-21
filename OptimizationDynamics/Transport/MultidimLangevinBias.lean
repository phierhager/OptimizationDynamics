/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.MultidimLangevinDiffusion
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Transport.NonasymptoticLangevin

/-!
# Multidimensional Gibbs invariance and ULA discretization bias (`23.18`, `23.19`)

Building on the constructed multidimensional overdamped Langevin diffusion
(`OptimizationDynamics.Transport.MultidimLangevinDiffusion`) and the Durmus–Moulines
nonasymptotic bias bound (`OptimizationDynamics.Transport.NonasymptoticLangevin`), this module
completes roadmap items `23.18` and `23.19` for arbitrary dimension `d : ℕ` and arbitrary `C¹`
`m`-strongly convex, `L`-smooth (nonquadratic) potentials `U : EuclideanSpace ℝ (Fin d) → ℝ`:

1. **Synchronous Euler–Maruyama coupling (`23.19`)**: driving the discrete ULA recursion
   `eulerPath` and continuous-time Langevin path `multidimLangevinPath` by the same canonical
   `d`-dimensional Brownian motion `stdBrownian d`, we prove:
   * exact marginal law identification `eulerPath_hasLaw_ulaIterate`,
   * uniform-in-`k` second-moment bound `eulerPath_second_moment_le`,
   * time-uniform `O(√(d h))` `W₂` discretization error
     `multidim_ula_vs_langevin_wasserstein_two_le` (`[durmusmoulines2019]`).
2. **Continuous-time Gibbs invariance and uniqueness (`23.18`)**: passing `h_k = t / (k + 1) → 0⁺`
   through `gibbsMeasure_ula_bias_le` and `multidim_ula_vs_langevin_wasserstein_two_le` proves:
   * exact invariance `multidimLangevin_gibbs_invariant`: `P_t ∘ₘ π = π` for all `t ≥ 0`,
   * global uniqueness in `P₂(ℝ^d)` and exponential `W₂` convergence
     `multidimLangevin_exists_unique_invariant_gibbs` (`[durmusmoulines2019]`).
3. **Multidimensional ULA discretization bias (`23.19`)**:
   * uniform-in-horizon `W₂(ulaIterate π k, P_{k h} π) ≤ 8 (L / m) √(d h)`
     (`multidim_ula_vs_langevin_from_gibbs_le`),
   * vanishing bias `W₂(ulaInvariant h, gibbsMeasure U hU) → 0` as `h → 0⁺`
     (`multidim_ula_gibbs_bias_tendsto_zero`),
   * explicit sharp `√d · h` lower bound for isotropic `d`-dimensional Gaussians
     `W₂(π_h, π) ≥ √(d m) h / 4 > 0`, proving `π_h ≠ π`
     (`multidim_gaussian_ula_bias_lower_bound`, `[dalalyan2017]`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Function Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology BigOperators

namespace OptimizationDynamics.Transport

variable {d : ℕ}

/-! ### 1. Synchronous Euler–Maruyama recursion and exact ULA marginal law -/

/-- Discrete-time Euler–Maruyama / ULA recursion driven by the canonical `d`-dimensional Brownian
path `ω` with step size `h : ℝ≥0`. -/
def eulerPath (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → WienerPath d → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | k + 1, ω =>
    let xk := eulerPath gradU h x₀ k ω
    xk - (h : ℝ) • gradU xk +
      Real.sqrt 2 • (stdBrownian d ((k + 1) • h) ω - stdBrownian d (k • h) ω)

/-- Continuous piecewise-Euler interpolation on `[k h, (k + 1) h]` driven by the same Brownian
path `ω`. -/
def eulerInterp (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (u : ℝ) (ω : WienerPath d) :
    EuclideanSpace ℝ (Fin d) :=
  let xk := eulerPath gradU h x₀ k ω
  xk - (u - (k : ℝ) * (h : ℝ)) • gradU xk +
    Real.sqrt 2 • (stdBrownian d u.toNNReal ω - stdBrownian d (k • h) ω)

lemma eulerPath_succ_eq_langevinStep
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : ℝ≥0} (hh : 0 < h) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : WienerPath d) :
    eulerPath gradU h x₀ (k + 1) ω =
      langevinStep (h : ℝ) gradU (eulerPath gradU h x₀ k ω)
        ((Real.sqrt (h : ℝ))⁻¹ •
          (stdBrownian d ((k + 1) • h) ω - stdBrownian d (k • h) ω)) := by
  have hsqrt : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  simp only [eulerPath, langevinStep, gradientStep, smul_smul]
  congr 1
  congr 1
  have h1 : Real.sqrt (2 * (h : ℝ)) * (Real.sqrt (h : ℝ))⁻¹ = Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, mul_inv_cancel₀ hsqrt, mul_one]
  exact h1.symm

lemma measurable_eulerPath_pair
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (h : ℝ≥0) (k : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
      eulerPath gradU h p.1 k p.2) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    have hgrad : Continuous gradU :=
      (continuous_of_lip hU.lip)
    have hB1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
        stdBrownian d ((k + 1) • h) p.2) :=
      (measurable_stdBrownian d ((k + 1) • h)).comp measurable_snd
    have hB0 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
        stdBrownian d (k • h) p.2) :=
      (measurable_stdBrownian d (k • h)).comp measurable_snd
    have hdrift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
        (h : ℝ) • gradU (eulerPath gradU h p.1 k p.2)) :=
      (continuous_const_smul (h : ℝ)).measurable.comp (hgrad.measurable.comp ih)
    have hnoise : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
        Real.sqrt 2 • (stdBrownian d ((k + 1) • h) p.2 - stdBrownian d (k • h) p.2)) :=
      (continuous_const_smul (Real.sqrt 2)).measurable.comp (hB1.sub hB0)
    exact (ih.sub hdrift).add hnoise

lemma eulerPath_clamp_eq
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : WienerPath d) :
    eulerPath gradU h x₀ k (mdimPathClamp d (k • h) ω) = eulerPath gradU h x₀ k ω := by
  have hgen (j : ℕ) (hj : j ≤ k) :
      eulerPath gradU h x₀ j (mdimPathClamp d (k • h) ω) = eulerPath gradU h x₀ j ω := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have h1 : (j + 1) • h ≤ k • h := nsmul_le_nsmul_left h.2 hj
      have h0 : j • h ≤ k • h := nsmul_le_nsmul_left h.2 hj_le
      simp only [eulerPath, ih hj_le]
      congr 2
      have hB1 : stdBrownian d ((j + 1) • h) (mdimPathClamp d (k • h) ω) =
          stdBrownian d ((j + 1) • h) ω := by
        ext i
        have hle : ((j : ℝ≥0) + 1) * h ≤ (k : ℝ≥0) * h := by
          simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h1
        simp [stdBrownian, mdimPathClamp, pathClamp1D, min_eq_left hle]
      have hB0 : stdBrownian d (j • h) (mdimPathClamp d (k • h) ω) =
          stdBrownian d (j • h) ω := by
        ext i
        have hle : (j : ℝ≥0) * h ≤ (k : ℝ≥0) * h := by
          simpa [nsmul_eq_mul] using h0
        simp [stdBrownian, mdimPathClamp, pathClamp1D, min_eq_left hle]
      rw [hB1, hB0]
  exact hgen k le_rfl

/-- Exact independence of `eulerPath gradU h x₀ k` from the normalized increment
`Δ_k = (√h)⁻¹ • (B_{(k+1)h} - B_{k h})`, yielding the exact product law with `stdNormalVec d`. -/
lemma eulerPath_prod_increment_map
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {h : ℝ≥0} (hh : 0 < h) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) :
    (μ₀.prod (multidimWienerMeasure d)).map
        (fun p ↦ (eulerPath gradU h p.1 k p.2,
          (Real.sqrt (h : ℝ))⁻¹ •
            (stdBrownian d ((k + 1) • h) p.2 - stdBrownian d (k • h) p.2))) =
      ((μ₀.prod (multidimWienerMeasure d)).map (fun p ↦ eulerPath gradU h p.1 k p.2)).prod
        (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
  let inc : WienerPath d → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (Real.sqrt (h : ℝ))⁻¹ • (stdBrownian d ((k + 1) • h) ω - stdBrownian d (k • h) ω)
  let g : WienerPath d → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (Real.sqrt (h : ℝ))⁻¹ • stdBrownian d h ω
  have hinc_eq : inc = g ∘ mdimPathShift d (k • h) := by
    ext ω i
    have hadd : (k + 1) • h = k • h + h := by rw [add_nsmul, one_nsmul]
    simp [inc, g, stdBrownian, mdimPathShift, pathShift1D, hadd]
  have hg_meas : Measurable g :=
    (continuous_const_smul _).measurable.comp (measurable_stdBrownian d h)
  have hinc_meas : Measurable inc := hinc_eq ▸ hg_meas.comp (measurable_mdimPathShift d (k • h))
  have hg_map : (multidimWienerMeasure d).map g =
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [show (multidimWienerMeasure d).map g = (multidimWienerMeasure d).map inc by
      rw [hinc_eq, ← Measure.map_map hg_meas (measurable_mdimPathShift d (k • h)),
        multidimWienerMeasure_map_mdimPathShift]]
    have hadd : (k + 1) • h = k • h + h := by rw [add_nsmul, one_nsmul]
    simpa [inc, hadd] using stdBrownian_increment_map_eq d (k • h) hh
  ext S hS
  have hpair_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
      (eulerPath gradU h p.1 k p.2, inc p.2)) :=
    (measurable_eulerPath_pair hU h k).prodMk (hinc_meas.comp measurable_snd)
  change ((μ₀.prod (multidimWienerMeasure d)).map
      (fun p ↦ (eulerPath gradU h p.1 k p.2, inc p.2))) S = _
  rw [Measure.map_apply hpair_m hS, Measure.prod_apply (hpair_m hS), Measure.prod_apply hS]
  have hslice (x : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (eulerPath gradU h x k ω, inc ω)
          ∂multidimWienerMeasure d =
        ∫⁻ y, (stdNormalVec d : Measure _) (Prod.mk y ⁻¹' S)
          ∂((multidimWienerMeasure d).map (fun ω ↦ eulerPath gradU h x k ω)) := by
    let F : WienerPath d → EuclideanSpace ℝ (Fin d) := fun ω ↦ eulerPath gradU h x k ω
    have hF : Measurable F :=
      (measurable_eulerPath_pair hU h k).comp (measurable_const.prodMk measurable_id)
    have hF_clamp : (fun ω ↦ F (mdimPathClamp d (k • h) ω)) = F := by
      funext ω; exact eulerPath_clamp_eq gradU h x k ω
    have hpair := multidimWienerMeasure_map_past_shift d (k • h) hF
    have hpair' : (multidimWienerMeasure d).map (fun ω ↦ (F ω, mdimPathShift d (k • h) ω)) =
        ((multidimWienerMeasure d).map F).prod (multidimWienerMeasure d) := by
      simpa only [F, eulerPath_clamp_eq] using hpair
    have hpair_inc : (multidimWienerMeasure d).map (fun ω ↦ (F ω, inc ω)) =
        ((multidimWienerMeasure d).map F).prod
          (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
      calc (multidimWienerMeasure d).map (fun ω ↦ (F ω, inc ω))
          = ((multidimWienerMeasure d).map (fun ω ↦ (F ω, mdimPathShift d (k • h) ω))).map
              (Prod.map id g) := by
              rw [Measure.map_map (measurable_id.prodMap hg_meas)
                (hF.prodMk (measurable_mdimPathShift d (k • h))), hinc_eq]
              rfl
        _ = (((multidimWienerMeasure d).map F).prod (multidimWienerMeasure d)).map
              (Prod.map id g) := congrArg (Measure.map (Prod.map id g)) hpair'
        _ = ((multidimWienerMeasure d).map F).prod
              (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
              rw [← Measure.map_prod_map _ _ measurable_id hg_meas, Measure.map_id, hg_map]
    calc ∫⁻ ω, Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (F ω, inc ω) ∂multidimWienerMeasure d
        = ((multidimWienerMeasure d).map (fun ω ↦ (F ω, inc ω))) S := by
            rw [Measure.map_apply (hF.prodMk hinc_meas) hS,
              ← lintegral_indicator_one ((hF.prodMk hinc_meas) hS)]
            rfl
      _ = (((multidimWienerMeasure d).map F).prod (stdNormalVec d : Measure _)) S := by
            rw [hpair_inc]
      _ = ∫⁻ y, (stdNormalVec d : Measure _) (Prod.mk y ⁻¹' S)
            ∂((multidimWienerMeasure d).map F) := Measure.prod_apply hS
  have hlhs : ∫⁻ x, multidimWienerMeasure d (Prod.mk x ⁻¹'
      ((fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
        (eulerPath gradU h p.1 k p.2, inc p.2)) ⁻¹' S)) ∂μ₀ =
      ∫⁻ x, ∫⁻ y, (stdNormalVec d : Measure _) (Prod.mk y ⁻¹' S)
        ∂((multidimWienerMeasure d).map (fun ω ↦ eulerPath gradU h x k ω)) ∂μ₀ := by
    refine lintegral_congr fun x ↦ ?_
    rw [← hslice x]
    have hm : MeasurableSet ((fun ω ↦ (eulerPath gradU h x k ω, inc ω)) ⁻¹' S) :=
      ((measurable_eulerPath_pair hU h k).comp measurable_prodMk_left |>.prodMk hinc_meas) hS
    exact (lintegral_indicator_one hm).symm
  rw [hlhs]
  have hmeas_ν : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (stdNormalVec d : Measure _) (Prod.mk y ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  have hcomp_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
      (stdNormalVec d : Measure _) (Prod.mk (eulerPath gradU h p.1 k p.2) ⁻¹' S)) :=
    hmeas_ν.comp (measurable_eulerPath_pair hU h k)
  calc ∫⁻ x, ∫⁻ y, (stdNormalVec d : Measure _) (Prod.mk y ⁻¹' S)
          ∂((multidimWienerMeasure d).map (fun ω ↦ eulerPath gradU h x k ω)) ∂μ₀
      = ∫⁻ x, ∫⁻ ω, (stdNormalVec d : Measure _) (Prod.mk (eulerPath gradU h x k ω) ⁻¹' S)
          ∂multidimWienerMeasure d ∂μ₀ := by
          refine lintegral_congr fun x ↦ ?_
          exact MeasureTheory.lintegral_map hmeas_ν
            ((measurable_eulerPath_pair hU h k).comp measurable_prodMk_left)
    _ = ∫⁻ p, (stdNormalVec d : Measure _) (Prod.mk (eulerPath gradU h p.1 k p.2) ⁻¹' S)
          ∂(μ₀.prod (multidimWienerMeasure d)) :=
          (MeasureTheory.lintegral_prod _ hcomp_m.aemeasurable).symm
    _ = ∫⁻ y, (stdNormalVec d : Measure _) (Prod.mk y ⁻¹' S)
          ∂((μ₀.prod (multidimWienerMeasure d)).map (fun p ↦ eulerPath gradU h p.1 k p.2)) :=
          (MeasureTheory.lintegral_map hmeas_ν (measurable_eulerPath_pair hU h k)).symm

/-- Exact marginal law theorem: under `μ₀ × multidimWienerMeasure d`, `eulerPath gradU h p.1 k p.2`
has exact law `ulaIterate hU hh0 hhL μ₀ k` for every `k : ℕ`. -/
theorem eulerPath_hasLaw_ulaIterate
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {h : ℝ≥0} (hh0 : 0 < (h : ℝ)) (hhL : (h : ℝ) ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    ((μ₀.toProbabilityMeasure : Measure _).prod (multidimWienerMeasure d)).map
        (fun p ↦ eulerPath gradU h p.1 k p.2) =
      ((ulaIterate hU hh0 hhL μ₀ k).toProbabilityMeasure : Measure _) := by
  induction k with
  | zero =>
    rw [ulaIterate_zero]
    change ((μ₀.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))).prod
      (multidimWienerMeasure d)).map Prod.fst = _
    simp
  | succ k ih =>
    have hh : 0 < h := by exact_mod_cast hh0
    have hstep_map : (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
        eulerPath gradU h p.1 (k + 1) p.2) =
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep (h : ℝ) gradU q.1 q.2) ∘
        (fun p ↦ (eulerPath gradU h p.1 k p.2,
          (Real.sqrt (h : ℝ))⁻¹ •
            (stdBrownian d ((k + 1) • h) p.2 - stdBrownian d (k • h) p.2))) := by
      funext p; exact eulerPath_succ_eq_langevinStep gradU hh p.1 k p.2
    have hF : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        langevinStep (h : ℝ) gradU q.1 q.2) := measurable_ulaMap hU (h : ℝ) measurable_id
    have hinc_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
        (Real.sqrt (h : ℝ))⁻¹ •
          (stdBrownian d ((k + 1) • h) p.2 - stdBrownian d (k • h) p.2)) :=
      (continuous_const_smul _).measurable.comp
        (((measurable_stdBrownian d ((k + 1) • h)).comp measurable_snd).sub
          ((measurable_stdBrownian d (k • h)).comp measurable_snd))
    rw [hstep_map,
      ← Measure.map_map hF ((measurable_eulerPath_pair hU h k).prodMk hinc_meas),
      eulerPath_prod_increment_map hU hh (μ₀.toProbabilityMeasure : Measure _) k, ih,
      ulaIterate_succ]
    ext A hA
    let := isMarkovKernel_ulaKernel hU (h : ℝ)
    change (((ulaIterate hU hh0 hhL μ₀ k).toProbabilityMeasure : Measure _).prod
        (stdNormalVec d : Measure _)).map (fun q ↦ langevinStep (h : ℝ) gradU q.1 q.2) A =
      (ulaKernel gradU (h : ℝ) ∘ₘ
        ((ulaIterate hU hh0 hhL μ₀ k).toProbabilityMeasure : Measure _)) A
    rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA),
      Measure.bind_apply hA (ulaKernel gradU (h : ℝ)).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [ulaKernel_apply_eq hU x]
    exact (Measure.map_apply (hF.comp measurable_prodMk_left) hA).symm

/-! ### 2. Uniform-in-horizon `W₂` Euler–Maruyama discretization bound (`23.19`) -/

/-- Exact uniform-in-`k` second-moment bound for ULA iterates around the unique minimizer `xStar`
of `U`: `E[‖X̄_k - xStar‖²] ≤ E_{μ₀}[‖x - xStar‖²] + 2 d / m`. -/
lemma eulerPath_second_moment_le
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {xStar : EuclideanSpace ℝ (Fin d)} (hstar : gradU xStar = 0)
    {h : ℝ≥0} (hh0 : 0 < (h : ℝ)) (hhL : (h : ℝ) ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂((ulaIterate hU hh0 hhL μ₀ k).toProbabilityMeasure : Measure _) ≤
      (∫ x, ‖x - xStar‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure _)) + 2 * (d : ℝ) / m := by
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  have h1mh_nn : 0 ≤ 1 - m * (h : ℝ) := by
    have : m * (h : ℝ) ≤ L * (1 / L) := mul_le_mul hU.hm_le_L hhL hh0.le hL0.le
    rw [mul_one_div_cancel hL0.ne'] at this; linarith
  have h1mh_le : 1 - m * (h : ℝ) ≤ 1 := by linarith [mul_pos hm0 hh0]
  have hint_sq (μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
      Integrable (fun x ↦ ‖x - xStar‖ ^ 2) (μ.toProbabilityMeasure : Measure _) := by
    have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        (μ.toProbabilityMeasure : Measure _) := by
      refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
      have hμ2 : ∫⁻ x, edist x 0 ^ (2 : ℝ)
          ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) < ∞ := μ.2
      convert hμ2 using 2 with x
      simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    refine Integrable.mono' ((h0.const_mul 2).add (integrable_const (2 * ‖xStar‖ ^ 2)))
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x - xStar‖ ^ 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖x - xStar‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖xStar‖ ^ 2
    have htri : ‖x - xStar‖ ≤ ‖x‖ + ‖xStar‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖x‖ - ‖xStar‖), norm_nonneg (x - xStar)]
  induction k with
  | zero =>
    rw [ulaIterate_zero]
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg d)) hm0.le]
  | succ k ih =>
    let ν := ulaIterate hU hh0 hhL μ₀ k
    let ν₁ := ulaIterate hU hh0 hhL μ₀ (k + 1)
    have hstep_law : (ν₁.toProbabilityMeasure : Measure _) =
        ((ν.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)).map
          (fun q ↦ langevinStep (h : ℝ) gradU q.1 q.2) := by
      rw [show ν₁ = ulaIterate hU hh0 hhL ν 1 from ulaIterate_succ hU hh0 hhL μ₀ k]
      ext A hA
      let := isMarkovKernel_ulaKernel hU (h : ℝ)
      have hF : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep (h : ℝ) gradU q.1 q.2) := measurable_ulaMap hU (h : ℝ) measurable_id
      change (ulaKernel gradU (h : ℝ) ∘ₘ (ν.toProbabilityMeasure : Measure _)) A = _
      rw [Measure.bind_apply hA (ulaKernel gradU (h : ℝ)).aemeasurable,
        Measure.map_apply hF hA, Measure.prod_apply (hF hA)]
      refine lintegral_congr fun x ↦ ?_
      rw [ulaKernel_apply_eq hU x]
      exact Measure.map_apply (hF.comp measurable_prodMk_left) hA
    have hF : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        langevinStep (h : ℝ) gradU q.1 q.2) := measurable_ulaMap hU (h : ℝ) measurable_id
    have hM_step : ∫ x, ‖x - xStar‖ ^ 2 ∂(ν₁.toProbabilityMeasure : Measure _) ≤
        (1 - m * (h : ℝ)) * ∫ x, ‖x - xStar‖ ^ 2 ∂(ν.toProbabilityMeasure : Measure _) +
          2 * (d : ℝ) * (h : ℝ) := by
      rw [hstep_law,
        integral_map hF.aemeasurable
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x - xStar‖ ^ 2).aestronglyMeasurable]
      have hsq_exp (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
          ‖langevinStep (h : ℝ) gradU q.1 q.2 - xStar‖ ^ 2 =
            ‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2 +
            2 * Real.sqrt (2 * (h : ℝ)) *
              ⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫ +
            (2 * (h : ℝ)) * ‖q.2‖ ^ 2 := by
        have hfix : gradientStep (h : ℝ) gradU xStar = xStar := by
          simp [gradientStep, hstar]
        have heq : langevinStep (h : ℝ) gradU q.1 q.2 - xStar =
            (gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar) +
              Real.sqrt (2 * (h : ℝ)) • q.2 := by
          rw [hfix, langevinStep]; abel
        rw [heq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by positivity), inner_smul_right]
        ring
      simp_rw [hsq_exp]
      have hgs_bd (x : EuclideanSpace ℝ (Fin d)) :
          ‖gradientStep (h : ℝ) gradU x - gradientStep (h : ℝ) gradU xStar‖ ≤
            (1 - m * (h : ℝ)) * ‖x - xStar‖ :=
        hU.gradientStep_lipschitz hh0.le hhL x xStar
      have hgs_c : Continuous (gradientStep (h : ℝ) gradU) := by
        unfold gradientStep
        exact continuous_id.sub ((continuous_const_smul (h : ℝ)).comp (continuous_of_lip hU.lip))
      have hint_gs : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2)
          ((ν.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) := by
        have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 - m * (h : ℝ)) ^ 2 * ‖q.1 - xStar‖ ^ 2)
            ((ν.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) :=
          ((hint_sq ν).comp_fst (ν := (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))))
            ).const_mul ((1 - m * (h : ℝ)) ^ 2)
        refine hdom.mono'
          (((hgs_c.comp continuous_fst).sub continuous_const).norm.pow 2).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hle : ‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2 ≤
                ((1 - m * (h : ℝ)) * ‖q.1 - xStar‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hgs_bd q.1) 2
            rw [mul_pow] at hle
            exact hle)
      have hint_z : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (2 * (h : ℝ)) * ‖q.2‖ ^ 2)
          ((ν.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) :=
        ((stdNormalVec_norm_pow_integrable d 2).comp_snd
          (μ := (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))))).const_mul
          (2 * (h : ℝ))
      have hint_cross : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * Real.sqrt (2 * (h : ℝ)) *
            ⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫)
          ((ν.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) := by
        refine Integrable.mono' ((hint_gs.add hint_z).const_mul 1)
          (by
            have hc : Continuous gradU := (continuous_of_lip hU.lip)
            exact (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin d) ×
              EuclideanSpace ℝ (Fin d) ↦
              2 * Real.sqrt (2 * (h : ℝ)) *
                ⟪gradientStep (h : ℝ) gradU q.1 -
                  gradientStep (h : ℝ) gradU xStar, q.2⟫).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ by
            have hcs := abs_real_inner_le_norm
              (gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar) q.2
            rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            have hsq_s := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (h : ℝ))
            have hle_cs : 2 * Real.sqrt (2 * (h : ℝ)) *
                |⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫| ≤
                2 * Real.sqrt (2 * (h : ℝ)) *
                  (‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ * ‖q.2‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
            change _ ≤ ‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2 +
              2 * (h : ℝ) * ‖q.2‖ ^ 2
            nlinarith [sq_nonneg (‖gradientStep (h : ℝ) gradU q.1 -
              gradientStep (h : ℝ) gradU xStar‖ - Real.sqrt (2 * (h : ℝ)) * ‖q.2‖),
              norm_nonneg (gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar),
              norm_nonneg q.2, Real.sqrt_nonneg (2 * (h : ℝ))])
      have hcross_zero : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * Real.sqrt (2 * (h : ℝ)) *
            ⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫
          ∂((ν.toProbabilityMeasure : Measure _).prod (stdNormalVec d : Measure _)) = 0 := by
        rw [MeasureTheory.integral_prod _ hint_cross]
        have hinner0 (x : EuclideanSpace ℝ (Fin d)) :
            ∫ z, 2 * Real.sqrt (2 * (h : ℝ)) *
              ⟪gradientStep (h : ℝ) gradU x - gradientStep (h : ℝ) gradU xStar, z⟫
              ∂(stdNormalVec d : Measure _) = 0 := by
          rw [integral_const_mul]
          have hlin : ∫ z, ⟪gradientStep (h : ℝ) gradU x - gradientStep (h : ℝ) gradU xStar, z⟫
              ∂(stdNormalVec d : Measure _) =
              ⟪gradientStep (h : ℝ) gradU x - gradientStep (h : ℝ) gradU xStar,
                ∫ z, z ∂(stdNormalVec d : Measure _)⟫ :=
            (innerSL ℝ (gradientStep (h : ℝ) gradU x -
              gradientStep (h : ℝ) gradU xStar)).integral_comp_comm (stdNormalVec_integrable_id d)
          rw [hlin, integral_stdNormalVec_eq_zero, inner_zero_right, mul_zero]
        simp_rw [hinner0]
        simp
      let μprod : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))).prod
          (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d)))
      have h12 : ∫ q, (‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2 +
            2 * Real.sqrt (2 * (h : ℝ)) *
              ⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫ +
            (2 * (h : ℝ)) * ‖q.2‖ ^ 2) ∂μprod =
          (∫ q, (‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2 +
            2 * Real.sqrt (2 * (h : ℝ)) *
              ⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫) ∂μprod) +
          ∫ q, (2 * (h : ℝ)) * ‖q.2‖ ^ 2 ∂μprod := by
        simpa only [Pi.add_apply] using integral_add (hint_gs.add hint_cross) hint_z
      have h12' : ∫ q, (‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2 +
            2 * Real.sqrt (2 * (h : ℝ)) *
              ⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫) ∂μprod =
          (∫ q, ‖gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar‖ ^ 2 ∂μprod) +
          ∫ q, 2 * Real.sqrt (2 * (h : ℝ)) *
              ⟪gradientStep (h : ℝ) gradU q.1 - gradientStep (h : ℝ) gradU xStar, q.2⟫ ∂μprod := by
        simpa only [Pi.add_apply] using integral_add hint_gs hint_cross
      rw [h12, h12', hcross_zero, add_zero]
      dsimp only [μprod]
      rw [MeasureTheory.integral_prod _ hint_gs, MeasureTheory.integral_prod _ hint_z]
      simp_rw [integral_const_mul]
      simp only [integral_const, smul_eq_mul, integral_norm_sq_stdNormalVec, probReal_univ,
        one_mul]
      have hmono : ∫ x, ‖gradientStep (h : ℝ) gradU x - gradientStep (h : ℝ) gradU xStar‖ ^ 2
            ∂(ν.toProbabilityMeasure : Measure _) ≤
          (1 - m * (h : ℝ)) * ∫ x, ‖x - xStar‖ ^ 2 ∂(ν.toProbabilityMeasure : Measure _) := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((hint_sq ν).const_mul _) (ae_of_all _ fun x ↦ ?_)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hgs_bd x) 2
        rw [mul_pow] at h1
        have h2 : (1 - m * (h : ℝ)) ^ 2 ≤ 1 - m * (h : ℝ) := by nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      linarith
    have hmul := mul_le_mul_of_nonneg_left ih h1mh_nn
    have halg : (1 - m * (h : ℝ)) *
        ((∫ x, ‖x - xStar‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure _)) + 2 * (d : ℝ) / m) +
        2 * (d : ℝ) * (h : ℝ) =
        (1 - m * (h : ℝ)) * (∫ x, ‖x - xStar‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure _)) +
        2 * (d : ℝ) / m := by
      field_simp [hm0.ne']; ring
    have hM0_nn : 0 ≤ ∫ x, ‖x - xStar‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure _) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [mul_le_mul_of_nonneg_right h1mh_le hM0_nn]

/-- Pathwise exponential-weighted Gronwall inequality comparing the continuous-time Langevin
diffusion `X_{k h}` and synchronously coupled Euler–Maruyama iterate `X̄_k`. -/
lemma euler_vs_langevin_pathwise_gronwall
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (h : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) {ω : WienerPath d}
    (hω0 : ∀ i : Fin d, ω i 0 = 0) (k : ℕ) :
    Real.exp (m * ((k : ℝ) * (h : ℝ))) *
        ‖multidimLangevinPath gradU L x₀ (k • h) ω - eulerPath gradU h x₀ k ω‖ ^ 2 ≤
      (L ^ 2 / m) * ∑ j ∈ Finset.range k,
        ∫ u in ((j : ℝ) * (h : ℝ))..(((j + 1 : ℕ) : ℝ) * (h : ℝ)),
          Real.exp (m * u) *
            ‖eulerInterp gradU h x₀ j u ω - eulerPath gradU h x₀ j ω‖ ^ 2 := by
  have hm0 := hU.hm_pos
  have hw0 : langevinDriving d ω 0 = 0 := by
    ext i; simp [langevinDriving, stdBrownian, hω0 i]
  have hgrad_cont : Continuous gradU :=
    (continuous_of_lip hU.lip)
  have hX_cont : Continuous (fun u : ℝ ↦ multidimLangevinPath gradU L x₀ u.toNNReal ω) :=
    (continuous_multidimLangevinPath hU x₀ ω).comp continuous_real_toNNReal
  induction k with
  | zero =>
    simp only [zero_smul, Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, one_mul,
      Finset.range_zero, Finset.sum_empty]
    have hX0 := globalLangevinSol_integral_eq hU.hL_pos.le hU.lip x₀ (langevinDriving d ω) hw0 0
    have hX0' : globalLangevinSol gradU L x₀ (langevinDriving d ω) 0 = x₀ := by
      simpa [hw0] using hX0
    rw [multidimLangevinPath, eulerPath, hX0', sub_self, norm_zero]
    norm_num
  | succ k ih =>
    set t₀ : ℝ := (k : ℝ) * (h : ℝ)
    set t₁ : ℝ := ((k + 1 : ℕ) : ℝ) * (h : ℝ)
    have ht01 : t₀ ≤ t₁ := by dsimp [t₀, t₁]; push_cast; nlinarith [NNReal.coe_nonneg h]
    let xk := eulerPath gradU h x₀ k ω
    let E : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦
      multidimLangevinPath gradU L x₀ t₀.toNNReal ω - xk -
        ∫ s in t₀..u, (gradU (multidimLangevinPath gradU L x₀ s.toNNReal ω) - gradU xk)
    let fE : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
      gradU (multidimLangevinPath gradU L x₀ s.toNNReal ω) - gradU xk
    have hfE_cont : Continuous fE := (hgrad_cont.comp hX_cont).sub continuous_const
    have hE_eq (u : ℝ) (hu : u ∈ Set.Icc t₀ t₁) :
        E u = multidimLangevinPath gradU L x₀ u.toNNReal ω - eulerInterp gradU h x₀ k u ω := by
      have hX_u := globalLangevinSol_integral_eq hU.hL_pos.le hU.lip x₀ (langevinDriving d ω)
        hw0 u.toNNReal
      have hX_t0 := globalLangevinSol_integral_eq hU.hL_pos.le hU.lip x₀ (langevinDriving d ω)
        hw0 t₀.toNNReal
      have ht0_nn : t₀.toNNReal = k • h := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_nsmul, nsmul_eq_mul]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hgrad_cont.comp hX_cont).intervalIntegrable (μ := volume) (0 : ℝ) t₀)
        ((hgrad_cont.comp hX_cont).intervalIntegrable (μ := volume) t₀ u)
      have hint_sub : ∫ s in t₀..u, fE s =
          (∫ s in t₀..u, gradU (multidimLangevinPath gradU L x₀ s.toNNReal ω)) -
            (u - t₀) • gradU xk := by
        dsimp [fE]
        rw [intervalIntegral.integral_sub
          (f := fun s : ℝ ↦ gradU (multidimLangevinPath gradU L x₀ s.toNNReal ω))
          (g := fun _ : ℝ ↦ gradU xk)
          ((hgrad_cont.comp hX_cont).intervalIntegrable (μ := volume) t₀ u)
          (continuous_const.intervalIntegrable (μ := volume) t₀ u), intervalIntegral.integral_const]
      dsimp [fE, multidimLangevinPath] at hint_sub
      dsimp [E, eulerInterp, multidimLangevinPath]
      have ht0_nn_le : 0 ≤ t₀ := by dsimp [t₀]; positivity
      have hu_nn_le : 0 ≤ u := by linarith [hu.1, ht0_nn_le]
      dsimp [Function.comp_def, multidimLangevinPath] at hsplit
      rw [hint_sub, hX_u, hX_t0, Real.coe_toNNReal _ hu_nn_le, Real.coe_toNNReal _ ht0_nn_le,
        ← hsplit, ht0_nn]
      have hW_u : langevinDriving d ω u.toNNReal = Real.sqrt 2 • stdBrownian d u.toNNReal ω := rfl
      have hW_k : langevinDriving d ω (k • h) = Real.sqrt 2 • stdBrownian d (k • h) ω := rfl
      rw [hW_u, hW_k]
      dsimp only [t₀, xk]
      rw [smul_sub]
      abel
    let G : ℝ → ℝ := fun u ↦ Real.exp (m * u) * ‖E u‖ ^ 2
    have hE_deriv (u : ℝ) : HasDerivAt E (-fE u) u := by
      have hi : HasDerivAt (fun r ↦ ∫ s in t₀..r, fE s) (fE u) u :=
        intervalIntegral.integral_hasDerivAt_right
          (hfE_cont.intervalIntegrable (μ := volume) t₀ u)
          hfE_cont.stronglyMeasurable.stronglyMeasurableAtFilter hfE_cont.continuousAt
      convert (hasDerivAt_const u (multidimLangevinPath gradU L x₀ t₀.toNNReal ω - xk)).sub hi
        using 1
      simp
    have hG_deriv (u : ℝ) :
        HasDerivAt G (Real.exp (m * u) * (m * ‖E u‖ ^ 2 - 2 * ⟪fE u, E u⟫)) u := by
      have hexp : HasDerivAt (fun r ↦ Real.exp (m * r)) (Real.exp (m * u) * m) u := by
        simpa using HasDerivAt.exp ((hasDerivAt_id u).const_mul m)
      have hnorm : HasDerivAt (fun r ↦ ‖E r‖ ^ 2) (2 * ⟪E u, -fE u⟫) u := by
        have h := (hE_deriv u).inner ℝ (hE_deriv u)
        convert h using 1
        · funext r; exact (real_inner_self_eq_norm_sq _).symm
        · rw [real_inner_comm (-fE u) (E u)]; ring
      convert hexp.mul hnorm using 1
      rw [inner_neg_right, real_inner_comm (E u) (fE u)]; ring
    have hderiv_le (u : ℝ) (hu : u ∈ Set.Icc t₀ t₁) :
        Real.exp (m * u) * (m * ‖E u‖ ^ 2 - 2 * ⟪fE u, E u⟫) ≤
          (L ^ 2 / m) * (Real.exp (m * u) * ‖eulerInterp gradU h x₀ k u ω - xk‖ ^ 2) := by
      let X := multidimLangevinPath gradU L x₀ u.toNNReal ω
      let Xt := eulerInterp gradU h x₀ k u ω
      have hEu : E u = X - Xt := hE_eq u hu
      have hsplit : fE u = (gradU X - gradU Xt) + (gradU Xt - gradU xk) := by
        dsimp [fE]; abel
      have hmono := hU.strong_mono X Xt
      have hlip := hU.lip Xt xk
      have hcs := abs_real_inner_le_norm (gradU Xt - gradU xk) (X - Xt)
      have hinner_ge : ⟪fE u, E u⟫ ≥
          m * ‖X - Xt‖ ^ 2 - L * ‖Xt - xk‖ * ‖X - Xt‖ := by
        rw [hEu, hsplit, inner_add_left]
        have h1 : -⟪gradU Xt - gradU xk, X - Xt⟫ ≤ L * ‖Xt - xk‖ * ‖X - Xt‖ := by
          have := (neg_le_abs _).trans hcs
          exact this.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
        linarith
      have hcore : m * ‖E u‖ ^ 2 - 2 * ⟪fE u, E u⟫ ≤ (L ^ 2 / m) * ‖Xt - xk‖ ^ 2 := by
        rw [hEu] at hinner_ge ⊢
        have hamgm : 2 * L * ‖Xt - xk‖ * ‖X - Xt‖ ≤
            m * ‖X - Xt‖ ^ 2 + (L ^ 2 / m) * ‖Xt - xk‖ ^ 2 := by
          have hsq : 0 ≤ (m * ‖X - Xt‖ - L * ‖Xt - xk‖) ^ 2 := sq_nonneg _
          have hdiv : 0 ≤ (m * ‖X - Xt‖ - L * ‖Xt - xk‖) ^ 2 / m := div_nonneg hsq hm0.le
          have heq : (m * ‖X - Xt‖ - L * ‖Xt - xk‖) ^ 2 / m =
              m * ‖X - Xt‖ ^ 2 + (L ^ 2 / m) * ‖Xt - xk‖ ^ 2 -
                2 * L * ‖Xt - xk‖ * ‖X - Xt‖ := by field_simp [hm0.ne']; ring
          linarith
        linarith
      calc Real.exp (m * u) * (m * ‖E u‖ ^ 2 - 2 * ⟪fE u, E u⟫)
          ≤ Real.exp (m * u) * ((L ^ 2 / m) * ‖Xt - xk‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le
        _ = (L ^ 2 / m) * (Real.exp (m * u) * ‖Xt - xk‖ ^ 2) := by ring
    have hcont_rhs : Continuous (fun u : ℝ ↦
        (L ^ 2 / m) * (Real.exp (m * u) * ‖eulerInterp gradU h x₀ k u ω - xk‖ ^ 2)) := by
      have hB : Continuous (fun u : ℝ ↦ stdBrownian d u.toNNReal ω) :=
        (continuous_stdBrownian d ω).comp continuous_real_toNNReal
      unfold eulerInterp; fun_prop
    have hcont_lhs : Continuous (fun u : ℝ ↦
        Real.exp (m * u) * (m * ‖E u‖ ^ 2 - 2 * ⟪fE u, E u⟫)) := by
      have hEc : Continuous E := continuous_iff_continuousAt.mpr fun u ↦ (hE_deriv u).continuousAt
      fun_prop
    have hftc : G t₁ - G t₀ = ∫ u in t₀..t₁,
        Real.exp (m * u) * (m * ‖E u‖ ^ 2 - 2 * ⟪fE u, E u⟫) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hG_deriv u)
        (hcont_lhs.intervalIntegrable t₀ t₁)).symm
    have hstep_int : G t₁ - G t₀ ≤
        (L ^ 2 / m) * ∫ u in t₀..t₁,
          Real.exp (m * u) * ‖eulerInterp gradU h x₀ k u ω - xk‖ ^ 2 := by
      rw [hftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht01
        (hcont_lhs.intervalIntegrable t₀ t₁) (hcont_rhs.intervalIntegrable t₀ t₁)
        fun u hu ↦ hderiv_le u hu
    have hGt0 : G t₀ = Real.exp (m * t₀) *
        ‖multidimLangevinPath gradU L x₀ (k • h) ω - eulerPath gradU h x₀ k ω‖ ^ 2 := by
      have ht0_nn : t₀.toNNReal = k • h := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_nsmul, nsmul_eq_mul]
      dsimp [G, E]; rw [intervalIntegral.integral_same, sub_zero, ht0_nn]
    have hGt1 : G t₁ = Real.exp (m * t₁) *
        ‖multidimLangevinPath gradU L x₀ ((k + 1) • h) ω -
          eulerPath gradU h x₀ (k + 1) ω‖ ^ 2 := by
      have ht1_nn : t₁.toNNReal = (k + 1) • h := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_nsmul, nsmul_eq_mul]
      have ht0_nn : t₀.toNNReal = k • h := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_nsmul, nsmul_eq_mul]
      have hsub : t₁ - t₀ = (h : ℝ) := by dsimp [t₀, t₁]; push_cast; ring
      have ht1_sub : t₁ - (k : ℝ) * (h : ℝ) = (h : ℝ) := hsub
      dsimp [G]
      rw [hE_eq t₁ ⟨ht01, le_rfl⟩, ht1_nn]
      congr 2; dsimp [eulerInterp]; rw [ht1_nn, ht1_sub]; rfl
    rw [Finset.sum_range_succ, mul_add]
    linarith [hGt0, hGt1, ih, hstep_int]

/-- **Time-uniform `O(√(d h))` `W₂` discretization error between ULA and continuous-time Langevin
diffusion (23.19).** For any `C¹` `m`-strongly convex, `L`-smooth potential `U` on `ℝ^d` with
minimizer `xStar`, any step size `0 < h ≤ 1 / L`, any initial law `μ₀ ∈ P₂(ℝ^d)`, and every
iteration `k : ℕ`:
`W₂(ulaIterate hU hh0 hhL μ₀ k, multidimLangevinPush hU (k • h) μ₀) ≤
  (L / m) * √(2 * d * h + L² * (E_{μ₀}[‖x - xStar‖²] + 2 * d / m) * h²)` [durmusmoulines2019].

Adaptation: differs from [durmusmoulines2019] by proving a time-uniform `O(√(d h))` strong `L²`
Euler–Maruyama bound via synchronous Brownian coupling directly on `WienerPath d`. -/
@[main_result, cite durmusmoulines2019 "Section 3" (relation := adapted)]
theorem multidim_ula_vs_langevin_wasserstein_two_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    {xStar : EuclideanSpace ℝ (Fin d)} (hstar : gradU xStar = 0)
    {h : ℝ≥0} (hh0 : 0 < (h : ℝ)) (hhL : (h : ℝ) ≤ 1 / L)
    (μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    let M₀ : ℝ := ∫ x, ‖x - xStar‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure _)
    dist (ulaIterate hU hh0 hhL μ₀ k) (multidimLangevinPush hU (k • h) μ₀) ≤
      (L / m) * Real.sqrt (2 * (d : ℝ) * (h : ℝ) +
        L ^ 2 * (M₀ + 2 * (d : ℝ) / m) * (h : ℝ) ^ 2) := by
  intro M₀
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  have hh : 0 < h := by exact_mod_cast hh0
  let P₀ : Measure (EuclideanSpace ℝ (Fin d) × WienerPath d) :=
    (μ₀.toProbabilityMeasure : Measure _).prod (multidimWienerMeasure d)
  let pairMap : EuclideanSpace ℝ (Fin d) × WienerPath d →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (eulerPath gradU h p.1 k p.2, multidimLangevinPath gradU L p.1 (k • h) p.2)
  have hpair_meas : Measurable pairMap :=
    (measurable_eulerPath_pair hU h k).prodMk (measurable_multidimLangevinPath_pair hU (k • h))
  let coup := P₀.map pairMap
  have hfst : coup.map Prod.fst =
      ((ulaIterate hU hh0 hhL μ₀ k).toProbabilityMeasure : Measure _) := by
    rw [Measure.map_map measurable_fst hpair_meas]
    exact eulerPath_hasLaw_ulaIterate hU hh0 hhL μ₀ k
  have hsnd : coup.map Prod.snd =
      ((multidimLangevinPush hU (k • h) μ₀).toProbabilityMeasure : Measure _) := by
    rw [Measure.map_map measurable_snd hpair_meas]
    ext A hA
    let := isMarkovKernel_multidimLangevinKernel hU (k • h)
    change P₀.map (fun p ↦ multidimLangevinPath gradU L p.1 (k • h) p.2) A =
      (multidimLangevinKernel gradU L (k • h) ∘ₘ (μ₀.toProbabilityMeasure : Measure _)) A
    rw [Measure.map_apply (measurable_multidimLangevinPath_pair hU (k • h)) hA,
      Measure.prod_apply ((measurable_multidimLangevinPath_pair hU (k • h)) hA),
      Measure.bind_apply hA (multidimLangevinKernel gradU L (k • h)).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [multidimLangevinKernel_apply hU (k • h) x]
    exact (Measure.map_apply (measurable_multidimLangevinPath_right hU (k • h) x) hA).symm
  let Bval : ℝ := 2 * (d : ℝ) * (h : ℝ) + L ^ 2 * (M₀ + 2 * (d : ℝ) / m) * (h : ℝ) ^ 2
  have hM0_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ Bval := by positivity
  -- Bound the expected squared increment on each interval [jh, (j+1)h] at every u
  have hterm (j : ℕ) (u : ℝ) (hu : u ∈ Set.Ioc ((j : ℝ) * (h : ℝ)) (((j + 1 : ℕ) : ℝ) * (h : ℝ))) :
      ∫⁻ p, ENNReal.ofReal (‖eulerInterp gradU h p.1 j u p.2 - eulerPath gradU h p.1 j p.2‖ ^ 2)
        ∂P₀ ≤ ENNReal.ofReal Bval := by
    set δ : ℝ := u - (j : ℝ) * (h : ℝ)
    have hδ0 : 0 ≤ δ := by linarith [hu.1]
    have hδh : δ ≤ (h : ℝ) := by dsimp [δ]; push_cast at hu; linarith [hu.2]
    let dNN : ℝ≥0 := ⟨δ, hδ0⟩
    have hu_eq : u.toNNReal = j • h + dNN := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (by linarith [hu.1, (show 0 ≤ (j : ℝ) * h by positivity)]),
        NNReal.coe_add, NNReal.coe_nsmul, nsmul_eq_mul]
      change u = (j : ℝ) * h + δ; dsimp [δ]; ring
    let Δ : WienerPath d → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ stdBrownian d u.toNNReal ω - stdBrownian d (j • h) ω
    have hΔ_law : (multidimWienerMeasure d).map Δ =
        (multidimWienerMeasure d).map (stdBrownian d dNN) := by
      have heq : Δ = stdBrownian d dNN ∘ mdimPathShift d (j • h) := by
        ext ω i; simp [Δ, stdBrownian, mdimPathShift, pathShift1D, hu_eq]
      rw [heq,
        ← Measure.map_map (measurable_stdBrownian d dNN) (measurable_mdimPathShift d (j • h)),
        multidimWienerMeasure_map_mdimPathShift]
    have hΔ_int_sq : ∫ ω, ‖Δ ω‖ ^ 2 ∂multidimWienerMeasure d = (d : ℝ) * δ := by
      have hΔ_m : Measurable Δ :=
        (measurable_stdBrownian d u.toNNReal).sub (measurable_stdBrownian d (j • h))
      have h1 := integral_map (μ := multidimWienerMeasure d) hΔ_m.aemeasurable
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 2).aestronglyMeasurable
      rw [← h1, hΔ_law,
        integral_map (μ := multidimWienerMeasure d) (measurable_stdBrownian d dNN).aemeasurable
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x‖ ^ 2).aestronglyMeasurable,
        integral_norm_sq_stdBrownian]
      rfl
    have hΔ_pair : P₀.map (fun p ↦ (eulerPath gradU h p.1 j p.2, Δ p.2)) =
        ((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _).prod
          ((multidimWienerMeasure d).map (stdBrownian d dNN)) := by
      have hΔ_meas : Measurable Δ :=
        (measurable_stdBrownian d u.toNNReal).sub (measurable_stdBrownian d (j • h))
      ext S hS
      have hpair_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
          (eulerPath gradU h p.1 j p.2, Δ p.2)) :=
        (measurable_eulerPath_pair hU h j).prodMk (hΔ_meas.comp measurable_snd)
      change (P₀.map (fun p ↦ (eulerPath gradU h p.1 j p.2, Δ p.2))) S = _
      rw [Measure.map_apply hpair_m hS, Measure.prod_apply (hpair_m hS), Measure.prod_apply hS]
      have hslice (x : EuclideanSpace ℝ (Fin d)) :
          ∫⁻ ω, Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (eulerPath gradU h x j ω, Δ ω)
              ∂multidimWienerMeasure d =
            ∫⁻ y, ((multidimWienerMeasure d).map (stdBrownian d dNN)) (Prod.mk y ⁻¹' S)
              ∂((multidimWienerMeasure d).map (fun ω ↦ eulerPath gradU h x j ω)) := by
        let F : WienerPath d → EuclideanSpace ℝ (Fin d) := fun ω ↦ eulerPath gradU h x j ω
        have hF : Measurable F :=
          (measurable_eulerPath_pair hU h j).comp (measurable_const.prodMk measurable_id)
        have hF_c : (fun ω ↦ F (mdimPathClamp d (j • h) ω)) = F := by
          funext ω; exact eulerPath_clamp_eq gradU h x j ω
        have hpair := multidimWienerMeasure_map_past_shift d (j • h) hF
        have hpair' : (multidimWienerMeasure d).map (fun ω ↦ (F ω, mdimPathShift d (j • h) ω)) =
            ((multidimWienerMeasure d).map F).prod (multidimWienerMeasure d) := by
          convert hpair using 2
          · funext ω; exact Prod.ext (eulerPath_clamp_eq gradU h x j ω).symm rfl
          · exact congrArg (fun G ↦ Measure.map G (multidimWienerMeasure d)) hF_c.symm
        have hΔ_eq : Δ = stdBrownian d dNN ∘ mdimPathShift d (j • h) := by
          ext ω i; simp [Δ, stdBrownian, mdimPathShift, pathShift1D, hu_eq]
        have hmap_p : (multidimWienerMeasure d).map (fun ω ↦ (F ω, Δ ω)) =
            ((multidimWienerMeasure d).map F).prod
              ((multidimWienerMeasure d).map (stdBrownian d dNN)) := by
          calc (multidimWienerMeasure d).map (fun ω ↦ (F ω, Δ ω))
              = ((multidimWienerMeasure d).map (fun ω ↦ (F ω, mdimPathShift d (j • h) ω))).map
                  (Prod.map id (stdBrownian d dNN)) := by
                  rw [Measure.map_map (measurable_id.prodMap (measurable_stdBrownian d dNN))
                    (hF.prodMk (measurable_mdimPathShift d (j • h))), hΔ_eq]; rfl
            _ = _ := by
                rw [hpair', ← Measure.map_prod_map ((multidimWienerMeasure d).map F)
                  (multidimWienerMeasure d) measurable_id (measurable_stdBrownian d dNN),
                  Measure.map_id]
        calc ∫⁻ ω, Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (F ω, Δ ω) ∂multidimWienerMeasure d
            = ((multidimWienerMeasure d).map (fun ω ↦ (F ω, Δ ω))) S := by
                rw [Measure.map_apply (hF.prodMk hΔ_meas) hS,
                  ← lintegral_indicator_one ((hF.prodMk hΔ_meas) hS)]; rfl
          _ = (((multidimWienerMeasure d).map F).prod
                ((multidimWienerMeasure d).map (stdBrownian d dNN))) S := by rw [hmap_p]
          _ = _ := Measure.prod_apply hS
      have hlhs : ∫⁻ x, multidimWienerMeasure d (Prod.mk x ⁻¹'
          ((fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
            (eulerPath gradU h p.1 j p.2, Δ p.2)) ⁻¹' S))
          ∂(μ₀.toProbabilityMeasure : Measure _) =
          ∫⁻ x, ∫⁻ y, ((multidimWienerMeasure d).map (stdBrownian d dNN)) (Prod.mk y ⁻¹' S)
            ∂((multidimWienerMeasure d).map (fun ω ↦ eulerPath gradU h x j ω))
            ∂(μ₀.toProbabilityMeasure : Measure _) := by
        refine lintegral_congr fun x ↦ ?_
        rw [← hslice x]
        have hm := ((measurable_eulerPath_pair hU h j).comp (measurable_prodMk_left (x := x))
          |>.prodMk hΔ_meas) hS
        exact (lintegral_indicator_one hm).symm
      rw [hlhs, ← eulerPath_hasLaw_ulaIterate hU hh0 hhL μ₀ j]
      have hmeas_ν : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ((multidimWienerMeasure d).map (stdBrownian d dNN)) (Prod.mk y ⁻¹' S)) :=
        measurable_measure_prodMk_left hS
      have hcomp_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
          ((multidimWienerMeasure d).map (stdBrownian d dNN))
            (Prod.mk (eulerPath gradU h p.1 j p.2) ⁻¹' S)) :=
        hmeas_ν.comp (measurable_eulerPath_pair hU h j)
      calc ∫⁻ x, ∫⁻ y, ((multidimWienerMeasure d).map (stdBrownian d dNN)) (Prod.mk y ⁻¹' S)
              ∂((multidimWienerMeasure d).map (fun ω ↦ eulerPath gradU h x j ω))
              ∂(μ₀.toProbabilityMeasure : Measure _)
          = ∫⁻ x, ∫⁻ ω, ((multidimWienerMeasure d).map (stdBrownian d dNN))
              (Prod.mk (eulerPath gradU h x j ω) ⁻¹' S) ∂multidimWienerMeasure d
              ∂(μ₀.toProbabilityMeasure : Measure _) := by
              refine lintegral_congr fun x ↦ ?_
              exact MeasureTheory.lintegral_map hmeas_ν
                ((measurable_eulerPath_pair hU h j).comp measurable_prodMk_left)
        _ = ∫⁻ p, ((multidimWienerMeasure d).map (stdBrownian d dNN))
              (Prod.mk (eulerPath gradU h p.1 j p.2) ⁻¹' S) ∂P₀ :=
              (MeasureTheory.lintegral_prod _ hcomp_m.aemeasurable).symm
        _ = ∫⁻ y, ((multidimWienerMeasure d).map (stdBrownian d dNN)) (Prod.mk y ⁻¹' S)
              ∂(P₀.map (fun p ↦ eulerPath gradU h p.1 j p.2)) :=
              (MeasureTheory.lintegral_map hmeas_ν (measurable_eulerPath_pair hU h j)).symm
    have hdiff_eq (p : EuclideanSpace ℝ (Fin d) × WienerPath d) :
        eulerInterp gradU h p.1 j u p.2 - eulerPath gradU h p.1 j p.2 =
          -(δ • gradU (eulerPath gradU h p.1 j p.2)) + Real.sqrt 2 • Δ p.2 := by
      dsimp [eulerInterp, δ, Δ]; abel
    have hpt_sq (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        ‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2 ≤
          2 * δ ^ 2 * ‖gradU q.1‖ ^ 2 + 4 * ‖q.2‖ ^ 2 := by
      have h1 : ‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ≤
          δ * ‖gradU q.1‖ + Real.sqrt 2 * ‖q.2‖ := by
        calc _ ≤ ‖-(δ • gradU q.1)‖ + ‖Real.sqrt 2 • q.2‖ := norm_add_le _ _
          _ = δ * ‖gradU q.1‖ + Real.sqrt 2 * ‖q.2‖ := by
              rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hδ0,
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [sq_nonneg (δ * ‖gradU q.1‖ - Real.sqrt 2 * ‖q.2‖),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        norm_nonneg (-(δ • gradU q.1) + Real.sqrt 2 • q.2)]
    -- Actually, use cross-term = 0 so the coefficient on 2 d h is 2 (not 4)!
    have hgrad_int_bd : ∫ x, ‖gradU x‖ ^ 2
        ∂((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) ≤
        L ^ 2 * (M₀ + 2 * (d : ℝ) / m) := by
      have hM_j := eulerPath_second_moment_le hU hstar hh0 hhL μ₀ j
      have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - xStar‖ ^ 2)
          ((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) := by
        have h0' : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
            ((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) := by
          refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x‖ ^ 2).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
          convert (ulaIterate hU hh0 hhL μ₀ j).2 using 2 with x
          simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
        refine Integrable.mono' ((h0'.const_mul 2).add (integrable_const (2 * ‖xStar‖ ^ 2)))
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x - xStar‖ ^ 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change ‖x - xStar‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖xStar‖ ^ 2
        nlinarith [norm_sub_le x xStar, sq_nonneg (‖x‖ - ‖xStar‖), norm_nonneg (x - xStar)]
      calc ∫ x, ‖gradU x‖ ^ 2 ∂((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _)
          ≤ ∫ x, L ^ 2 * ‖x - xStar‖ ^ 2
              ∂((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (h0.const_mul _) (ae_of_all _ fun x ↦ ?_)
            have hlip := hU.lip x xStar
            rw [hstar, sub_zero] at hlip
            dsimp only
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = L ^ 2 * ∫ x, ‖x - xStar‖ ^ 2
              ∂((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) :=
            integral_const_mul _ _
        _ ≤ L ^ 2 * (M₀ + 2 * (d : ℝ) / m) := mul_le_mul_of_nonneg_left hM_j (sq_nonneg _)
    -- Exact expectation via product law (cross term vanishes because E[stdBrownian] = 0!)
    let Q :=
      ((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((multidimWienerMeasure d).map (stdBrownian d dNN))
    have hQ_prob : IsProbabilityMeasure Q := by
      have : IsProbabilityMeasure ((multidimWienerMeasure d).map (stdBrownian d dNN)) :=
        ⟨by rw [Measure.map_apply (measurable_stdBrownian d dNN) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      infer_instance
    have hB_int_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
        ((multidimWienerMeasure d).map (stdBrownian d dNN)) := by
      refine (integrable_map_measure (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ 2).aestronglyMeasurable (measurable_stdBrownian d dNN).aemeasurable).mpr
        (integrable_norm_sq_stdBrownian d dNN)
    have hB_int_id : Integrable id ((multidimWienerMeasure d).map (stdBrownian d dNN)) := by
      rw [stdBrownian_map_eq]
      refine (integrable_map_measure continuous_id.aestronglyMeasurable
        (continuous_const_smul _).aemeasurable).mpr ?_
      exact (stdNormalVec_integrable_id d).smul (Real.sqrt (dNN : ℝ))
    have hB_mean0 : ∫ z, z ∂((multidimWienerMeasure d).map (stdBrownian d dNN)) = 0 := by
      rw [stdBrownian_map_eq,
        integral_map (μ := (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))))
          (f := fun z : EuclideanSpace ℝ (Fin d) ↦ z)
          (continuous_const_smul _).aemeasurable continuous_id.aestronglyMeasurable]
      rw [integral_smul, integral_stdNormalVec_eq_zero, smul_zero]
    have hB_var : ∫ z, ‖z‖ ^ 2 ∂((multidimWienerMeasure d).map (stdBrownian d dNN)) =
        (d : ℝ) * δ := by
      rw [integral_map (μ := multidimWienerMeasure d) (measurable_stdBrownian d dNN).aemeasurable
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 2).aestronglyMeasurable, integral_norm_sq_stdBrownian]
      rfl
    have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradU x‖ ^ 2)
        ((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) := by
      have h0' : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
          ((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) := by
        refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
        convert (ulaIterate hU hh0 hhL μ₀ j).2 using 2 with x
        simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      refine Integrable.mono'
        (((h0'.const_mul 2).add (integrable_const (2 * ‖xStar‖ ^ 2))).const_mul
        (L ^ 2)) (by
          have hc : Continuous gradU := (continuous_of_lip hU.lip)
          exact (hc.norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hlip := hU.lip x xStar
          rw [hstar, sub_zero] at hlip
          have h1 : ‖gradU x‖ ^ 2 ≤ L ^ 2 * ‖x - xStar‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
          have h2 : ‖x - xStar‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖xStar‖ ^ 2 := by
            nlinarith [norm_sub_le x xStar, sq_nonneg (‖x‖ - ‖xStar‖), norm_nonneg (x - xStar)]
          change ‖gradU x‖ ^ 2 ≤ L ^ 2 * (2 * ‖x‖ ^ 2 + 2 * ‖xStar‖ ^ 2)
          nlinarith [sq_nonneg L])
    have hgrad_Q : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        δ ^ 2 * ‖gradU q.1‖ ^ 2) Q :=
      (hg_int.comp_fst _).const_mul _
    have hB_Q : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ‖q.2‖ ^ 2) Q :=
      (hB_int_sq.comp_snd _).const_mul _
    have hcross_Q : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        -2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫) Q := by
      refine Integrable.mono' (hgrad_Q.add hB_Q)
        (by
          have hc : Continuous gradU := (continuous_of_lip hU.lip)
          exact (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦
            -2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ by
          have hcs := abs_real_inner_le_norm (gradU q.1) q.2
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hδ0,
            abs_of_nonneg (Real.sqrt_nonneg _), show |(-2 : ℝ)| = 2 by norm_num]
          have hle_cs : 2 * δ * Real.sqrt 2 * |⟪gradU q.1, q.2⟫| ≤
              2 * δ * Real.sqrt 2 * (‖gradU q.1‖ * ‖q.2‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
          change _ ≤ δ ^ 2 * ‖gradU q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2
          nlinarith [sq_nonneg (δ * ‖gradU q.1‖ - Real.sqrt 2 * ‖q.2‖),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            norm_nonneg (gradU q.1), norm_nonneg q.2, Real.sqrt_nonneg 2])
    have hsq_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2) Q := by
      refine ((hgrad_Q.add hcross_Q).add hB_Q).congr (ae_of_all _ fun q ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [norm_add_sq_real, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg hδ0, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, Real.sq_sqrt (by norm_num), inner_neg_left,
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; ring
    have hQ_val : ∫ q, ‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2 ∂Q =
        δ ^ 2 * (∫ x, ‖gradU x‖ ^ 2
          ∂((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _)) +
          2 * (d : ℝ) * δ := by
      have hexp (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
          ‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2 =
            δ ^ 2 * ‖gradU q.1‖ ^ 2 + (-2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫) +
              2 * ‖q.2‖ ^ 2 := by
        rw [norm_add_sq_real, norm_neg, norm_smul, norm_smul,
          Real.norm_of_nonneg hδ0, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, mul_pow, Real.sq_sqrt (by norm_num), inner_neg_left,
          inner_smul_left, inner_smul_right]
        simp only [conj_trivial]; ring
      simp_rw [hexp]
      have hsum1 : ∫ q, (δ ^ 2 * ‖gradU q.1‖ ^ 2 + (-2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫) +
            2 * ‖q.2‖ ^ 2) ∂Q =
          (∫ q, (δ ^ 2 * ‖gradU q.1‖ ^ 2 + (-2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫)) ∂Q) +
            ∫ q, 2 * ‖q.2‖ ^ 2 ∂Q :=
        integral_add (hgrad_Q.add hcross_Q) hB_Q
      have hsum2 : ∫ q, (δ ^ 2 * ‖gradU q.1‖ ^ 2 +
            (-2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫)) ∂Q =
          (∫ q, δ ^ 2 * ‖gradU q.1‖ ^ 2 ∂Q) +
            ∫ q, -2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫ ∂Q :=
        integral_add hgrad_Q hcross_Q
      rw [hsum1, hsum2]
      have hcr0 : ∫ q, -2 * δ * Real.sqrt 2 * ⟪gradU q.1, q.2⟫ ∂Q = 0 := by
        rw [MeasureTheory.integral_prod _ hcross_Q]
        have hi (x : EuclideanSpace ℝ (Fin d)) :
            ∫ z, -2 * δ * Real.sqrt 2 * ⟪gradU x, z⟫
              ∂((multidimWienerMeasure d).map (stdBrownian d dNN)) = 0 := by
          rw [integral_const_mul]
          have hlin : ∫ z, ⟪gradU x, z⟫ ∂((multidimWienerMeasure d).map (stdBrownian d dNN)) =
              ⟪gradU x, ∫ z, z ∂((multidimWienerMeasure d).map (stdBrownian d dNN))⟫ :=
            (innerSL ℝ (gradU x)).integral_comp_comm hB_int_id
          rw [hlin, hB_mean0, inner_zero_right, mul_zero]
        simp_rw [hi]
        simp
      rw [hcr0, add_zero, integral_const_mul, integral_const_mul,
        MeasureTheory.integral_prod _ (hg_int.comp_fst _),
        MeasureTheory.integral_prod _ (hB_int_sq.comp_snd _)]
      simp only [integral_const, smul_eq_mul, hB_var, probReal_univ, one_mul]
      ring
    have hΔ_meas : Measurable Δ :=
      (measurable_stdBrownian d u.toNNReal).sub (measurable_stdBrownian d (j • h))
    have hmeas_q : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2)) := by
      have hc : Continuous gradU := (continuous_of_lip hU.lip)
      exact ENNReal.measurable_ofReal.comp (by fun_prop)
    calc ∫⁻ p, ENNReal.ofReal (‖eulerInterp gradU h p.1 j u p.2 -
              eulerPath gradU h p.1 j p.2‖ ^ 2) ∂P₀
        = ∫⁻ p, ENNReal.ofReal (‖-(δ • gradU (eulerPath gradU h p.1 j p.2)) +
              Real.sqrt 2 • Δ p.2‖ ^ 2) ∂P₀ := by
            refine lintegral_congr fun p ↦ by rw [hdiff_eq p]
      _ = ∫⁻ q, ENNReal.ofReal (‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2) ∂Q := by
            have hQ_eq : Q = P₀.map (fun p ↦ (eulerPath gradU h p.1 j p.2, Δ p.2)) := hΔ_pair.symm
            rw [hQ_eq]
            exact (MeasureTheory.lintegral_map
              (f := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                ENNReal.ofReal (‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2))
              hmeas_q
              ((measurable_eulerPath_pair hU h j).prodMk (hΔ_meas.comp measurable_snd))).symm
      _ = ENNReal.ofReal (∫ q, ‖-(δ • gradU q.1) + Real.sqrt 2 • q.2‖ ^ 2 ∂Q) :=
            (ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal Bval := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hQ_val]
            have hδ2 : δ ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδh 2
            have hg_nn : 0 ≤ ∫ x, ‖gradU x‖ ^ 2
                ∂((ulaIterate hU hh0 hhL μ₀ j).toProbabilityMeasure : Measure _) :=
              integral_nonneg fun _ ↦ sq_nonneg _
            dsimp [Bval]
            nlinarith [mul_le_mul_of_nonneg_right hδ2 hg_nn,
              mul_le_mul_of_nonneg_left hgrad_int_bd (sq_nonneg (h : ℝ)),
              mul_le_mul_of_nonneg_left hδh (show 0 ≤ 2 * (d : ℝ) by positivity)]
  -- Integrate pathwise Gronwall over P₀ via Tonelli
  have hcost_le : wassersteinPCost 2
      ((ulaIterate hU hh0 hhL μ₀ k).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
      ((multidimLangevinPush hU (k • h) μ₀).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (((L / m) * Real.sqrt Bval) ^ 2) := by
    have hpt_enn : ∀ᵐ p ∂P₀,
        ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
          edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ≤
        ENNReal.ofReal (L ^ 2 / m) * ∑ j ∈ Finset.range k,
          ∫⁻ u in Set.Ioc ((j : ℝ) * (h : ℝ)) (((j + 1 : ℕ) : ℝ) * (h : ℝ)),
            ENNReal.ofReal (Real.exp (m * u)) *
              ENNReal.ofReal (‖eulerInterp gradU h p.1 j u p.2 -
                eulerPath gradU h p.1 j p.2‖ ^ 2) ∂volume := by
      have hae : ∀ᵐ p ∂P₀, ∀ i : Fin d, p.2 i 0 = 0 :=
        Measure.quasiMeasurePreserving_snd.ae (multidimWienerMeasure_ae_zero d)
      filter_upwards [hae] with p hp0
      have hg := euler_vs_langevin_pathwise_gronwall hU h p.1 hp0 k
      simp only [pairMap, edist_dist, dist_eq_norm, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [norm_sub_rev, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      calc ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ))) *
              ‖multidimLangevinPath gradU L p.1 (k • h) p.2 - eulerPath gradU h p.1 k p.2‖ ^ 2)
          ≤ ENNReal.ofReal ((L ^ 2 / m) * ∑ j ∈ Finset.range k,
              ∫ u in ((j : ℝ) * (h : ℝ))..(((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                Real.exp (m * u) *
                  ‖eulerInterp gradU h p.1 j u p.2 - eulerPath gradU h p.1 j p.2‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal hg
        _ = ENNReal.ofReal (L ^ 2 / m) * ∑ j ∈ Finset.range k,
              ∫⁻ u in Set.Ioc ((j : ℝ) * (h : ℝ)) (((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                ENNReal.ofReal (Real.exp (m * u)) *
                  ENNReal.ofReal (‖eulerInterp gradU h p.1 j u p.2 -
                    eulerPath gradU h p.1 j p.2‖ ^ 2) ∂volume := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
                (fun j _ ↦ intervalIntegral.integral_nonneg (by push_cast; linarith [h.2])
                  fun _ _ ↦ by positivity)]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj01 : (j : ℝ) * (h : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (h : ℝ) := by
                push_cast; linarith [h.2]
              have hcont_u : Continuous (fun u : ℝ ↦
                  Real.exp (m * u) *
                    ‖eulerInterp gradU h p.1 j u p.2 - eulerPath gradU h p.1 j p.2‖ ^ 2) := by
                have hB : Continuous (fun u : ℝ ↦ stdBrownian d u.toNNReal p.2) :=
                  (continuous_stdBrownian d p.2).comp continuous_real_toNNReal
                unfold eulerInterp; fun_prop
              rw [intervalIntegral.integral_of_le hj01,
                ofReal_integral_eq_lintegral_ofReal
                  (hcont_u.intervalIntegrable (μ := volume) _ _).1
                  (ae_of_all _ fun _ ↦ by positivity)]
              exact lintegral_congr fun u ↦ ENNReal.ofReal_mul (Real.exp_pos _).le
    have hmeas_term (j : ℕ) : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
        ENNReal.ofReal (Real.exp (m * q.2)) *
          ENNReal.ofReal (‖eulerInterp gradU h q.1.1 j q.2 q.1.2 -
            eulerPath gradU h q.1.1 j q.1.2‖ ^ 2)) := by
      have hB : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
          stdBrownian d q.2.toNNReal q.1.2) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
        refine Measurable.of_eval fun i ↦ ?_
        have hev : Measurable (fun r : C(ℝ≥0, ℝ) × ℝ≥0 ↦ r.1 r.2) :=
          (continuous_eval (X := ℝ≥0) (Y := ℝ)).measurable
        let evalMap : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ → C(ℝ≥0, ℝ) × ℝ≥0 :=
          fun q ↦ (q.1.2 i, q.2.toNNReal)
        have hmap : Measurable evalMap :=
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
            (continuous_real_toNNReal.measurable.comp measurable_snd)
        exact hev.comp hmap
      have heu : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
          eulerPath gradU h q.1.1 j q.1.2) :=
        (measurable_eulerPath_pair hU h j).comp measurable_fst
      have hgrad : Continuous gradU := continuous_of_lip hU.lip
      have hB0 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
          stdBrownian d (j • h) q.1.2) :=
        (measurable_stdBrownian d (j • h)).comp (measurable_snd.comp measurable_fst)
      have hdrift : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
          (q.2 - (j : ℝ) * (h : ℝ)) • gradU (eulerPath gradU h q.1.1 j q.1.2)) :=
        (measurable_snd.sub measurable_const).smul (hgrad.measurable.comp heu)
      have hnoise : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
          Real.sqrt 2 • (stdBrownian d q.2.toNNReal q.1.2 - stdBrownian d (j • h) q.1.2)) :=
        (continuous_const_smul (Real.sqrt 2)).measurable.comp (hB.sub hB0)
      have hdiff : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
          eulerInterp gradU h q.1.1 j q.2 q.1.2 - eulerPath gradU h q.1.1 j q.1.2) := by
        have heq : (fun q : (EuclideanSpace ℝ (Fin d) × WienerPath d) × ℝ ↦
            eulerInterp gradU h q.1.1 j q.2 q.1.2 - eulerPath gradU h q.1.1 j q.1.2) =
          (fun q ↦ Real.sqrt 2 • (stdBrownian d q.2.toNNReal q.1.2 -
            stdBrownian d (j • h) q.1.2) -
            (q.2 - (j : ℝ) * (h : ℝ)) • gradU (eulerPath gradU h q.1.1 j q.1.2)) := by
          funext q; unfold eulerInterp; module
        rw [heq]; exact hnoise.sub hdrift
      exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_snd))).mul
        (ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.comp hdiff))
    have hmul_le : ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
        (∫⁻ p, edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ∂P₀) ≤
        ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
          ENNReal.ofReal (((L / m) * Real.sqrt Bval) ^ 2) := by
      calc ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
              (∫⁻ p, edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ∂P₀)
          = ∫⁻ p, ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
              edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ∂P₀ :=
              (lintegral_const_mul _ (by fun_prop)).symm
        _ ≤ ∫⁻ p, ENNReal.ofReal (L ^ 2 / m) * ∑ j ∈ Finset.range k,
              ∫⁻ u in Set.Ioc ((j : ℝ) * (h : ℝ)) (((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                ENNReal.ofReal (Real.exp (m * u)) *
                  ENNReal.ofReal (‖eulerInterp gradU h p.1 j u p.2 -
                    eulerPath gradU h p.1 j p.2‖ ^ 2) ∂volume ∂P₀ := lintegral_mono_ae hpt_enn
        _ = ENNReal.ofReal (L ^ 2 / m) * ∑ j ∈ Finset.range k,
              ∫⁻ u in Set.Ioc ((j : ℝ) * (h : ℝ)) (((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                ENNReal.ofReal (Real.exp (m * u)) *
                  (∫⁻ p, ENNReal.ofReal (‖eulerInterp gradU h p.1 j u p.2 -
                    eulerPath gradU h p.1 j p.2‖ ^ 2) ∂P₀) ∂volume := by
              rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦
                Measurable.lintegral_prod_right' (hmeas_term j)),
                lintegral_finsetSum _ fun j _ ↦
                  Measurable.lintegral_prod_right' (hmeas_term j)]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [MeasureTheory.lintegral_lintegral_swap (hmeas_term j).aemeasurable]
              refine lintegral_congr fun u ↦ ?_
              have hmu : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                  ENNReal.ofReal (‖eulerInterp gradU h p.1 j u p.2 -
                    eulerPath gradU h p.1 j p.2‖ ^ 2)) := by
                have heu : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                    eulerPath gradU h p.1 j p.2) := measurable_eulerPath_pair hU h j
                have hB : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                    stdBrownian d u.toNNReal p.2) :=
                  (measurable_stdBrownian d u.toNNReal).comp measurable_snd
                have hB0 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                    stdBrownian d (j • h) p.2) :=
                  (measurable_stdBrownian d (j • h)).comp measurable_snd
                have hgrad : Continuous gradU := continuous_of_lip hU.lip
                have hdrift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                    (u - (j : ℝ) * (h : ℝ)) • gradU (eulerPath gradU h p.1 j p.2)) :=
                  (continuous_const_smul (u - (j : ℝ) * (h : ℝ))).measurable.comp
                    (hgrad.measurable.comp heu)
                have hnoise : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                    Real.sqrt 2 • (stdBrownian d u.toNNReal p.2 - stdBrownian d (j • h) p.2)) :=
                  (continuous_const_smul (Real.sqrt 2)).measurable.comp (hB.sub hB0)
                have hdiff : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                    eulerInterp gradU h p.1 j u p.2 - eulerPath gradU h p.1 j p.2) := by
                  have heq : (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                      eulerInterp gradU h p.1 j u p.2 - eulerPath gradU h p.1 j p.2) =
                    (fun p ↦ Real.sqrt 2 • (stdBrownian d u.toNNReal p.2 -
                      stdBrownian d (j • h) p.2) -
                      (u - (j : ℝ) * (h : ℝ)) • gradU (eulerPath gradU h p.1 j p.2)) := by
                    funext p; unfold eulerInterp; module
                  rw [heq]; exact hnoise.sub hdrift
                exact ENNReal.measurable_ofReal.comp
                  ((continuous_norm.pow 2).measurable.comp hdiff)
              exact lintegral_const_mul (ENNReal.ofReal (Real.exp (m * u))) hmu
        _ ≤ ENNReal.ofReal (L ^ 2 / m) * ∑ j ∈ Finset.range k,
              ∫⁻ u in Set.Ioc ((j : ℝ) * (h : ℝ)) (((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                ENNReal.ofReal (Real.exp (m * u)) * ENNReal.ofReal Bval ∂volume := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) zero_le
              exact setLIntegral_mono' measurableSet_Ioc fun u hu ↦
                mul_le_mul_of_nonneg_left (hterm j u hu) zero_le
        _ = ENNReal.ofReal (L ^ 2 / m * Bval *
              ∑ j ∈ Finset.range k,
                ∫ u in ((j : ℝ) * (h : ℝ))..(((j + 1 : ℕ) : ℝ) * (h : ℝ)), Real.exp (m * u)) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
                  intervalIntegral.integral_nonneg (by push_cast; linarith [h.2])
                    fun _ _ ↦ (Real.exp_pos _).le)]
              have hpull : ∑ j ∈ Finset.range k,
                  ∫⁻ u in Set.Ioc ((j : ℝ) * (h : ℝ)) (((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                    ENNReal.ofReal (Real.exp (m * u)) * ENNReal.ofReal Bval ∂volume =
                  ENNReal.ofReal Bval * ∑ j ∈ Finset.range k,
                    ENNReal.ofReal (∫ u in ((j : ℝ) * (h : ℝ))..(((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                      Real.exp (m * u)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hj01 : (j : ℝ) * (h : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (h : ℝ) := by
                  push_cast; linarith [h.2]
                rw [lintegral_mul_const _ (by fun_prop), mul_comm,
                  intervalIntegral.integral_of_le hj01,
                  ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ Real.exp (m * x))
                    (Real.continuous_exp.comp (continuous_const.mul continuous_id)
                      |>.intervalIntegrable (μ := volume) _ _).1
                    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
              rw [hpull, ← mul_assoc]
        _ ≤ ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
              ENNReal.ofReal (((L / m) * Real.sqrt Bval) ^ 2) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsum : ∑ j ∈ Finset.range k,
                  ∫ u in ((j : ℝ) * (h : ℝ))..(((j + 1 : ℕ) : ℝ) * (h : ℝ)),
                    Real.exp (m * u) =
                  ∫ u in (0 : ℝ)..((k : ℝ) * (h : ℝ)), Real.exp (m * u) := by
                simpa using intervalIntegral.sum_integral_adjacent_intervals
                  (a := fun j : ℕ ↦ (j : ℝ) * (h : ℝ)) (f := fun u : ℝ ↦ Real.exp (m * u))
                  fun j _ ↦ (Real.continuous_exp.comp
                    (continuous_const.mul continuous_id)).intervalIntegrable _ _
              have hval : ∫ u in (0 : ℝ)..((k : ℝ) * (h : ℝ)), Real.exp (m * u) =
                  (Real.exp (m * ((k : ℝ) * (h : ℝ))) - 1) / m := by
                rw [intervalIntegral.integral_comp_mul_left Real.exp hm0.ne',
                  integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
              rw [hsum, hval, mul_pow, div_pow, Real.sq_sqrt hB_nn]
              have hle : (Real.exp (m * ((k : ℝ) * (h : ℝ))) - 1) / m ≤
                  Real.exp (m * ((k : ℝ) * (h : ℝ))) / m :=
                div_le_div_of_nonneg_right (by linarith) hm0.le
              calc L ^ 2 / m * Bval * ((Real.exp (m * ((k : ℝ) * (h : ℝ))) - 1) / m)
                  ≤ L ^ 2 / m * Bval * (Real.exp (m * ((k : ℝ) * (h : ℝ))) / m) :=
                    mul_le_mul_of_nonneg_left hle (by positivity)
                _ = Real.exp (m * ((k : ℝ) * (h : ℝ))) * (L ^ 2 / m ^ 2 * Bval) := by ring
    have hpos : ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hfin : ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) ≠ ∞ := ENNReal.ofReal_ne_top
    have hint_le : ∫⁻ p, edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ∂P₀ ≤
        ENNReal.ofReal (((L / m) * Real.sqrt Bval) ^ 2) := by
      calc ∫⁻ p, edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ∂P₀
          = (ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))))⁻¹ *
              (ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
                ∫⁻ p, edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ∂P₀) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
        _ ≤ (ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))))⁻¹ *
              (ENNReal.ofReal (Real.exp (m * ((k : ℝ) * (h : ℝ)))) *
                ENNReal.ofReal (((L / m) * Real.sqrt Bval) ^ 2)) :=
              mul_le_mul_of_nonneg_left hmul_le zero_le
        _ = ENNReal.ofReal (((L / m) * Real.sqrt Bval) ^ 2) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
    calc wassersteinPCost 2 _ _
        ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂coup := wassersteinPCost_le_lintegral ⟨hfst, hsnd⟩
      _ = ∫⁻ p, edist (pairMap p).1 (pairMap p).2 ^ (2 : ℝ) ∂P₀ :=
          MeasureTheory.lintegral_map (by fun_prop) hpair_meas
      _ ≤ ENNReal.ofReal (((L / m) * Real.sqrt Bval) ^ 2) := hint_le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost_le
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ← WassersteinPProbability.dist_rpow_eq_cost,
    Real.rpow_two] at hreal
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hreal

end OptimizationDynamics.Transport
