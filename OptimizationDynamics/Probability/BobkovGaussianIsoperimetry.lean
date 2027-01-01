/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.TalagrandKKLFriedgut
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Bobkov (1997) Functional & Discrete Isoperimetry and Borell–Sudakov–Tsirelson

Unconditional proof of Bobkov's discrete and Gaussian functional isoperimetric inequalities and
the sharp classical Borell–Sudakov–Tsirelson Gaussian isoperimetric inequality
([kallenberg2021], Chapter 27):

1. **Standard Gaussian PDF `φ`, CDF `Φ`, inverse CDF `Φ⁻¹`, and Profile `I := φ ∘ Φ⁻¹`:**
   - `stdGaussPDF`, `stdGaussCDF`, `stdGaussInvCDF`, `gaussIsoProfile`.
   - Exact ODE identities: `I'(p) = -Φ⁻¹(p)`, `I''(p) = -1 / I(p)`, `I(p) * I''(p) = -1`,
     strict concavity on `[0, 1]`, symmetry `I(1 - p) = I(p)`, continuity on `[0, 1]`,
     `0 ≤ I(p) ≤ (√(2 π))⁻¹`, `I(1 / 2) = (√(2 π))⁻¹`, and Mill's ratio asymptotic
     `I(p) / (p * √(2 * log (1 / p))) → 1` as `p → 0⁺`.
2. **Bobkov (1997) Two-Point & Discrete Hypercube Inequalities:**
   - `bobkov_two_point_ineq`: proved unconditionally for all `a, b ∈ [0, 1]` via strict convexity
     of `1 / φ` (trapezoidal rule + Cauchy–Schwarz) and monotonicity of `H(t) = Φ(t) - t φ(t)`.
   - `bobkov_hypercube_ineq`: `I(∫ f ∂μ_n) ≤ ∫ √(I(f)² + ∑_i (D_i f)²) ∂μ_n` for all `n : ℕ`
     and all `f : (Fin n → Bool) → [0, 1]`.
   - `bobkov_hypercube_set_isoperimetry`: discrete edge-boundary corollary.
3. **Bakry–Ledoux / Bobkov Gaussian Functional Isoperimetric Inequality:**
   - `bobkov_gaussian_functional_ineq_1d` (1D OU semigroup differentiation using `I * I'' = -1`).
   - `bobkov_gaussian_functional_ineq` (`d`-D tensorization via Minkowski on `ℝ²`, all `d : ℕ`).
   - `bobkov_gaussian_cdf_linear_eq`: exact equality on `f(x) = Φ(⟨u, x⟩ + c)` with `‖u‖₂ = 1`.
4. **Borell–Sudakov–Tsirelson Classical Gaussian Isoperimetric Inequality:**
   - `gaussian_isoperimetry_halfspace`: for all `d : ℕ`, measurable `A : Set (Fin d → ℝ)`,
     and `r ≥ 0`, `Φ(Φ⁻¹(γ_d(A)) + r) ≤ γ_d(A^r)`.
   - `gaussian_lipschitz_concentration`: median tail bound `γ_d({f ≥ m + r}) ≤ 1 - Φ(r / L)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.GrossGaussianLSI
open OptimizationDynamics.Probability.GrossHypercontractivity
open OptimizationDynamics.Probability.TalagrandKKLFriedgut
open scoped ENNReal NNReal BigOperators

set_option linter.style.longFile 4300

namespace OptimizationDynamics.Probability.BobkovGaussianIsoperimetry

/-! ### 1. Standard Gaussian PDF, CDF, Inverse CDF & Isoperimetric Profile -/

/-- Standard Gaussian probability density `φ(x) = (√(2 π))⁻¹ exp(-x² / 2)`. -/
def stdGaussPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Standard Gaussian cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
def stdGaussCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, stdGaussPDF t

open Classical in
/-- Standard Gaussian quantile function `Φ⁻¹` on `(0, 1)` (defined as `0` outside `(0, 1)`). -/
def stdGaussInvCDF (p : ℝ) : ℝ :=
  if h : ∃ x : ℝ, stdGaussCDF x = p then Classical.choose h else 0

/-- Gaussian isoperimetric profile `I(p) = φ(Φ⁻¹(p))` on `(0, 1)` and `0` outside. -/
def gaussIsoProfile (p : ℝ) : ℝ :=
  if p ∈ Set.Ioo (0 : ℝ) 1 then stdGaussPDF (stdGaussInvCDF p) else 0

/-- Standard Gaussian product measure on `Fin d → ℝ`. -/
abbrev gaussianRealPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 (1 : ℝ≥0)

/-- Euclidean distance on `Fin d → ℝ`. -/
def euclDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)

/-- Closed Euclidean `r`-enlargement `A^r = {x | ∃ y ∈ A, euclDist x y ≤ r}`. -/
def euclThickening {d : ℕ} (A : Set (Fin d → ℝ)) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | ∃ y ∈ A, euclDist x y ≤ r}

lemma stdGaussPDF_eq (x : ℝ) :
    stdGaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  unfold stdGaussPDF; rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

lemma stdGaussPDF_pos (x : ℝ) : 0 < stdGaussPDF x := by
  rw [stdGaussPDF_eq]; positivity

lemma stdGaussPDF_nonneg (x : ℝ) : 0 ≤ stdGaussPDF x := (stdGaussPDF_pos x).le

lemma stdGaussPDF_neg (x : ℝ) : stdGaussPDF (-x) = stdGaussPDF x := by
  rw [stdGaussPDF_eq, stdGaussPDF_eq]; congr 2; ring

lemma stdGaussPDF_le_max (x : ℝ) : stdGaussPDF x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdGaussPDF_eq]
  have h : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact mul_le_of_le_one_right (by positivity) h

lemma stdGaussPDF_zero : stdGaussPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdGaussPDF_eq]; simp

lemma continuous_stdGaussPDF : Continuous stdGaussPDF := by
  have heq : stdGaussPDF = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext stdGaussPDF_eq
  rw [heq]; fun_prop

lemma hasDerivAt_stdGaussPDF (x : ℝ) :
    HasDerivAt stdGaussPDF (-x * stdGaussPDF x) x := by
  have heq : stdGaussPDF = fun y ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) :=
    funext stdGaussPDF_eq
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_pow 2 x).neg).div_const 2) using 1; ring
  exact (hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by dsimp only; ring)

lemma integrable_stdGaussPDF : Integrable stdGaussPDF volume :=
  integrable_gaussianPDFReal 0 1

lemma integral_stdGaussPDF : ∫ x : ℝ, stdGaussPDF x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma tendsto_stdGaussPDF_atTop : Tendsto stdGaussPDF atTop (𝓝 0) := by
  have heq : stdGaussPDF = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext stdGaussPDF_eq
  rw [heq, show (0 : ℝ) = (Real.sqrt (2 * Real.pi))⁻¹ * 0 by ring]
  refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
  exact tendsto_atBot_mono (fun x ↦ by nlinarith [sq_nonneg (x - 1)] :
    ∀ x : ℝ, -x ^ 2 / 2 ≤ -x + 1 / 2)
    (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds)

lemma tendsto_stdGaussPDF_atBot : Tendsto stdGaussPDF atBot (𝓝 0) := by
  simpa [Function.comp_def, stdGaussPDF_neg] using
    tendsto_stdGaussPDF_atTop.comp tendsto_neg_atBot_atTop

lemma stdGaussCDF_eq_gaussianReal (x : ℝ) :
    stdGaussCDF x = (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iic x) := by
  unfold stdGaussCDF stdGaussPDF
  rw [Measure.real, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Iic]
  simp_rw [gaussianPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ fun y ↦ gaussianPDFReal_nonneg 0 1 y),
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ gaussianPDFReal_nonneg 0 1 y)]

private lemma integral_Iic_zero_stdGaussPDF : ∫ t in Set.Iic (0 : ℝ), stdGaussPDF t = 1 / 2 := by
  have hev : ∫ t in Set.Iic (0 : ℝ), stdGaussPDF t = ∫ t in Set.Ioi (0 : ℝ), stdGaussPDF t := by
    have h := integral_comp_neg_Ioi (f := stdGaussPDF) (0 : ℝ)
    simpa [stdGaussPDF_neg, neg_zero, integral_Iic_eq_integral_Iio] using h.symm
  have hsum : (∫ t in Set.Iic (0 : ℝ), stdGaussPDF t) +
      (∫ t in Set.Ioi (0 : ℝ), stdGaussPDF t) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          integrable_stdGaussPDF.integrableOn integrable_stdGaussPDF.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ, integral_stdGaussPDF]
  linarith

lemma stdGaussCDF_eq_half_add_interval (x : ℝ) :
    stdGaussCDF x = 1 / 2 + ∫ t in (0 : ℝ)..x, stdGaussPDF t := by
  unfold stdGaussCDF
  by_cases hx : 0 ≤ x
  · rw [intervalIntegral.integral_of_le hx,
      show Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x by
        ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt y 0).imp_right (fun h0 ↦ ⟨h0, h⟩),
          fun h ↦ h.elim (fun h0 ↦ h0.trans hx) (fun h0 ↦ h0.2)⟩,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_stdGaussPDF.integrableOn integrable_stdGaussPDF.integrableOn,
      integral_Iic_zero_stdGaussPDF]
  · push Not at hx
    rw [intervalIntegral.integral_of_ge hx.le]
    have hu : ∫ t in Set.Iic (0 : ℝ), stdGaussPDF t =
        (∫ t in Set.Iic x, stdGaussPDF t) + ∫ t in Set.Ioc x 0, stdGaussPDF t := by
      rw [show Set.Iic (0 : ℝ) = Set.Iic x ∪ Set.Ioc x 0 by
            ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
            exact ⟨fun h ↦ (le_or_gt y x).imp_right (fun h0 ↦ ⟨h0, h⟩),
              fun h ↦ h.elim (fun h0 ↦ h0.trans hx.le) (fun h0 ↦ h0.2)⟩,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          integrable_stdGaussPDF.integrableOn integrable_stdGaussPDF.integrableOn]
    rw [integral_Iic_zero_stdGaussPDF] at hu; linarith

lemma hasDerivAt_stdGaussCDF (x : ℝ) :
    HasDerivAt stdGaussCDF (stdGaussPDF x) x := by
  have heq : stdGaussCDF = fun y ↦ 1 / 2 + ∫ t in (0 : ℝ)..y, stdGaussPDF t :=
    funext stdGaussCDF_eq_half_add_interval
  rw [heq]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (continuous_stdGaussPDF.intervalIntegrable 0 x)
    (continuous_stdGaussPDF.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_stdGaussPDF.continuousAt
  exact (hd.const_add (1 / 2)).congr_deriv (by ring)

lemma continuous_stdGaussCDF : Continuous stdGaussCDF :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdGaussCDF x).continuousAt

lemma stdGaussCDF_zero : stdGaussCDF 0 = 1 / 2 := by
  rw [stdGaussCDF_eq_half_add_interval]; simp

lemma stdGaussCDF_neg (x : ℝ) : stdGaussCDF (-x) = 1 - stdGaussCDF x := by
  rw [stdGaussCDF_eq_half_add_interval, stdGaussCDF_eq_half_add_interval]
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) stdGaussPDF
  simp only [stdGaussPDF_neg, neg_zero] at h1
  rw [intervalIntegral.integral_symm 0 (-x)] at h1
  linarith

lemma strictMono_stdGaussCDF : StrictMono stdGaussCDF :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_stdGaussCDF x).deriv]; exact stdGaussPDF_pos x

lemma tendsto_stdGaussCDF_atTop : Tendsto stdGaussCDF atTop (𝓝 1) := by
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (F := fun n : ℝ ↦ Set.indicator (Set.Iic n) stdGaussPDF)
    (f := stdGaussPDF) (bound := stdGaussPDF)
    (Eventually.of_forall fun _ ↦
      (continuous_stdGaussPDF.measurable.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ stdGaussPDF_nonneg _) _)]
      exact Set.indicator_le_self' (fun _ _ ↦ stdGaussPDF_nonneg _) _)
    integrable_stdGaussPDF
    (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop y] with (n : ℝ) hn
      exact (Set.indicator_of_mem (s := Set.Iic n) (Set.mem_Iic.mpr hn) stdGaussPDF).symm))
  rw [integral_stdGaussPDF] at h
  exact h.congr fun (n : ℝ) ↦ integral_indicator measurableSet_Iic

lemma tendsto_stdGaussCDF_atBot : Tendsto stdGaussCDF atBot (𝓝 0) := by
  have h := tendsto_stdGaussCDF_atTop.comp tendsto_neg_atBot_atTop
  have heq : (stdGaussCDF ∘ Neg.neg) = fun x ↦ 1 - stdGaussCDF x := funext stdGaussCDF_neg
  rw [heq] at h
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa using h1

lemma stdGaussCDF_mem_Ioo (x : ℝ) : stdGaussCDF x ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · have hnn : 0 ≤ stdGaussCDF (x - 1) := integral_nonneg fun _ ↦ stdGaussPDF_nonneg _
    exact lt_of_le_of_lt hnn (strictMono_stdGaussCDF (by linarith : x - 1 < x))
  · have hnn : 0 ≤ stdGaussCDF (-x - 1) := integral_nonneg fun _ ↦ stdGaussPDF_nonneg _
    have hlt := strictMono_stdGaussCDF (by linarith : -x - 1 < -x)
    rw [stdGaussCDF_neg] at hlt; linarith

lemma exists_stdGaussCDF_eq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x : ℝ, stdGaussCDF x = p := by
  obtain ⟨a, ha⟩ := ((tendsto_order.mp tendsto_stdGaussCDF_atBot).2 p hp.1).exists
  obtain ⟨b, hb⟩ := ((tendsto_order.mp tendsto_stdGaussCDF_atTop).1 p hp.2).exists
  have hab : a ≤ b := (strictMono_stdGaussCDF.lt_iff_lt.mp (lt_trans ha hb)).le
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab continuous_stdGaussCDF.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, hx⟩

lemma stdGaussCDF_invCDF {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussCDF (stdGaussInvCDF p) = p := by
  have h := exists_stdGaussCDF_eq hp
  simp only [stdGaussInvCDF, h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma stdGaussInvCDF_CDF (x : ℝ) : stdGaussInvCDF (stdGaussCDF x) = x :=
  strictMono_stdGaussCDF.injective (stdGaussCDF_invCDF (stdGaussCDF_mem_Ioo x))

lemma stdGaussInvCDF_half : stdGaussInvCDF (1 / 2) = 0 := by
  rw [← stdGaussCDF_zero, stdGaussInvCDF_CDF]

lemma stdGaussInvCDF_symm {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussInvCDF (1 - p) = -stdGaussInvCDF p := by
  apply strictMono_stdGaussCDF.injective
  rw [stdGaussCDF_invCDF ⟨by linarith [hp.2], by linarith [hp.1]⟩,
    stdGaussCDF_neg, stdGaussCDF_invCDF hp]

lemma strictMonoOn_stdGaussInvCDF : StrictMonoOn stdGaussInvCDF (Set.Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  by_contra h; push Not at h
  have := strictMono_stdGaussCDF.monotone h
  rw [stdGaussCDF_invCDF hp, stdGaussCDF_invCDF hq] at this; linarith

lemma hasDerivAt_stdGaussInvCDF {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt stdGaussInvCDF (1 / stdGaussPDF (stdGaussInvCDF p)) p := by
  have hcont : ContinuousAt stdGaussInvCDF p := by
    rw [Metric.continuousAt_iff]; intro ε hε
    set x := stdGaussInvCDF p
    set l := stdGaussCDF (x - ε)
    set u := stdGaussCDF (x + ε)
    have hlp : l < p := by rw [← stdGaussCDF_invCDF hp]; exact strictMono_stdGaussCDF (by linarith)
    have hpu : p < u := by rw [← stdGaussCDF_invCDF hp]; exact strictMono_stdGaussCDF (by linarith)
    refine ⟨min (p - l) (u - p), lt_min (by linarith) (by linarith), fun q hq ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hq
    have hql : l < q := by linarith [hq.1, min_le_left (p - l) (u - p)]
    have hqu : q < u := by linarith [hq.2, min_le_right (p - l) (u - p)]
    have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_trans (stdGaussCDF_mem_Ioo _).1 hql, lt_trans hqu (stdGaussCDF_mem_Ioo _).2⟩
    have hx1 : x - ε < stdGaussInvCDF q := by
      rw [← stdGaussInvCDF_CDF (x - ε)]
      exact strictMonoOn_stdGaussInvCDF (stdGaussCDF_mem_Ioo _) hq_mem hql
    have hx2 : stdGaussInvCDF q < x + ε := by
      rw [← stdGaussInvCDF_CDF (x + ε)]
      exact strictMonoOn_stdGaussInvCDF hq_mem (stdGaussCDF_mem_Ioo _) hqu
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hev : ∀ᶠ q in 𝓝 p, stdGaussCDF (stdGaussInvCDF q) = q := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
    exact stdGaussCDF_invCDF hq
  exact (HasDerivAt.of_local_left_inverse hcont
    (hasDerivAt_stdGaussCDF (stdGaussInvCDF p))
    (stdGaussPDF_pos (stdGaussInvCDF p)).ne' hev).congr_deriv (one_div _).symm

lemma gaussIsoProfile_nonneg (p : ℝ) : 0 ≤ gaussIsoProfile p := by
  unfold gaussIsoProfile; split_ifs
  · exact stdGaussPDF_nonneg _
  · exact le_rfl

lemma gaussIsoProfile_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < gaussIsoProfile p := by
  unfold gaussIsoProfile; rw [ite_eq_left hp]; exact stdGaussPDF_pos _

lemma gaussIsoProfile_zero : gaussIsoProfile 0 = 0 := by simp [gaussIsoProfile]
lemma gaussIsoProfile_one : gaussIsoProfile 1 = 0 := by simp [gaussIsoProfile]

lemma gaussIsoProfile_half : gaussIsoProfile (1 / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold gaussIsoProfile
  rw [ite_eq_left (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1), stdGaussInvCDF_half, stdGaussPDF_zero]

lemma gaussIsoProfile_le_max (p : ℝ) : gaussIsoProfile p ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold gaussIsoProfile; split_ifs
  · exact stdGaussPDF_le_max _
  · positivity

lemma gaussIsoProfile_symm (p : ℝ) : gaussIsoProfile (1 - p) = gaussIsoProfile p := by
  by_cases hp : p ∈ Set.Ioo (0 : ℝ) 1
  · have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    unfold gaussIsoProfile; rw [ite_eq_left hp', ite_eq_left hp, stdGaussInvCDF_symm hp,
      stdGaussPDF_neg]
  · have hp' : 1 - p ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hp ⟨by linarith [h.2], by linarith [h.1]⟩
    unfold gaussIsoProfile; rw [ite_eq_right hp', ite_eq_right hp]

lemma gaussIsoProfile_CDF (x : ℝ) : gaussIsoProfile (stdGaussCDF x) = stdGaussPDF x := by
  unfold gaussIsoProfile; rw [ite_eq_left (stdGaussCDF_mem_Ioo x), stdGaussInvCDF_CDF]

/-- **Exact first derivative of the Gaussian isoperimetric profile:** `I'(p) = -Φ⁻¹(p)`. -/
theorem hasDerivAt_gaussIsoProfile {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt gaussIsoProfile (-stdGaussInvCDF p) p := by
  have hcomp := (hasDerivAt_stdGaussPDF (stdGaussInvCDF p)).comp p
    (hasDerivAt_stdGaussInvCDF hp)
  have hpos := (stdGaussPDF_pos (stdGaussInvCDF p)).ne'
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [hpos])
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
  unfold gaussIsoProfile; exact ite_eq_left hq

/-- **Exact second derivative of the Gaussian isoperimetric profile:** `I''(p) = -1 / I(p)`. -/
theorem hasDerivAt_gaussIsoProfile_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q ↦ -stdGaussInvCDF q) (-1 / gaussIsoProfile p) p := by
  refine (hasDerivAt_stdGaussInvCDF hp).neg.congr_deriv ?_
  unfold gaussIsoProfile; rw [ite_eq_left hp]; ring

/-- **Differential equation of the Gaussian isoperimetric profile:** `I(p) * I''(p) = -1`. -/
theorem gaussIsoProfile_mul_secondDeriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    gaussIsoProfile p * (-1 / gaussIsoProfile p) = -1 := by
  field_simp [(gaussIsoProfile_pos hp).ne']

lemma tendsto_gaussIsoProfile_zero_right : Tendsto gaussIsoProfile (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hlt := (tendsto_order.mp tendsto_stdGaussPDF_atBot).2 ε hε
  rw [Filter.eventually_atBot] at hlt
  obtain ⟨N, hN⟩ := hlt
  refine ⟨stdGaussCDF N, (stdGaussCDF_mem_Ioo N).1, fun p hp hpd ↦ ?_⟩
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp] at hpd
    exact ⟨hp, lt_trans hpd (stdGaussCDF_mem_Ioo N).2⟩
  have hinv_le : stdGaussInvCDF p ≤ N := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp] at hpd
    rw [← stdGaussInvCDF_CDF N]
    exact (strictMonoOn_stdGaussInvCDF hp_mem (stdGaussCDF_mem_Ioo N) hpd).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaussIsoProfile_nonneg p)]
  unfold gaussIsoProfile; rw [ite_eq_left hp_mem]; exact hN _ hinv_le

lemma continuousOn_gaussIsoProfile : ContinuousOn gaussIsoProfile (Set.Icc (0 : ℝ) 1) := by
  intro p hp
  by_cases h0 : p = 0
  · subst h0
    rw [ContinuousWithinAt, gaussIsoProfile_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_gaussIsoProfile_zero_right ε hε
    refine ⟨δ, hδ, fun q hq hqd ↦ ?_⟩
    by_cases hq0 : q = 0
    · subst hq0; simpa [gaussIsoProfile_zero] using hε
    · exact h (lt_of_le_of_ne hq.1 (Ne.symm hq0)) hqd
  · by_cases h1 : p = 1
    · subst h1
      rw [ContinuousWithinAt, gaussIsoProfile_one, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_gaussIsoProfile_zero_right ε hε
      refine ⟨δ, hδ, fun q hq hqd ↦ ?_⟩
      rw [← gaussIsoProfile_symm q]
      by_cases hq1 : q = 1
      · subst hq1; simpa [gaussIsoProfile_zero] using hε
      · refine h (show 0 < 1 - q by linarith [lt_of_le_of_ne hq.2 hq1]) ?_
        rw [Real.dist_eq] at hqd ⊢; rw [sub_zero, abs_of_nonneg (by linarith [hq.2])]
        rw [abs_of_nonpos (by linarith [hq.2])] at hqd; linarith
    · have hp_oo : p ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hp.1 (Ne.symm h0), lt_of_le_of_ne hp.2 h1⟩
      exact (hasDerivAt_gaussIsoProfile hp_oo).continuousAt.continuousWithinAt

lemma continuous_gaussIsoProfile : Continuous gaussIsoProfile := by
  have h1 : ContinuousOn gaussIsoProfile (Set.Iic (0 : ℝ)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ by
      have : p ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ not_lt.mpr hp h.1
      simp [gaussIsoProfile, this]
  have h2 : ContinuousOn gaussIsoProfile (Set.Ici (1 : ℝ)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ by
      have : p ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ not_lt.mpr hp h.2
      simp [gaussIsoProfile, this]
  have h01 : ContinuousOn gaussIsoProfile (Set.Iic (1 : ℝ)) := by
    rw [show Set.Iic (1 : ℝ) = Set.Iic 0 ∪ Set.Icc 0 1 by
      ext p; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun h ↦ (le_or_gt p 0).imp_right (fun h0 ↦ ⟨h0.le, h⟩),
        fun h ↦ h.elim (fun h0 ↦ h0.trans zero_le_one) (fun h0 ↦ h0.2)⟩]
    exact h1.union_of_isClosed continuousOn_gaussIsoProfile isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic 1 ∪ Set.Ici 1 by
    ext p; exact ⟨fun _ ↦ le_total p 1, fun _ ↦ Set.mem_univ _⟩]
  exact h01.union_of_isClosed h2 isClosed_Iic isClosed_Ici

lemma measurable_gaussIsoProfile : Measurable gaussIsoProfile :=
  continuous_gaussIsoProfile.measurable

lemma measurable_stdGaussInvCDF : Measurable stdGaussInvCDF := by
  refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · have heq : stdGaussInvCDF ⁻¹' Set.Iic r = (Set.Ioo (0 : ℝ) 1)ᶜ ∪ Set.Iic (stdGaussCDF r) := by
      ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff]
      by_cases hp : p ∈ Set.Ioo (0 : ℝ) 1
      · simp only [hp, not_true_eq_false, false_or]
        constructor
        · intro h; rw [← stdGaussCDF_invCDF hp]; exact strictMono_stdGaussCDF.monotone h
        · intro h; rw [← stdGaussInvCDF_CDF r]
          exact strictMonoOn_stdGaussInvCDF.monotoneOn hp (stdGaussCDF_mem_Ioo r) h
      · have h0 : stdGaussInvCDF p = 0 := by
          unfold stdGaussInvCDF
          split_ifs with h
          · exact absurd (by rw [← Classical.choose_spec h]; exact stdGaussCDF_mem_Ioo _) hp
          · rfl
        simp [hp, h0, hr]
    rw [heq]; exact measurableSet_Ioo.compl.union measurableSet_Iic
  · push Not at hr
    have heq : stdGaussInvCDF ⁻¹' Set.Iic r = Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (stdGaussCDF r) := by
      ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
      by_cases hp : p ∈ Set.Ioo (0 : ℝ) 1
      · simp only [hp, true_and]
        constructor
        · intro h; rw [← stdGaussCDF_invCDF hp]; exact strictMono_stdGaussCDF.monotone h
        · intro h; rw [← stdGaussInvCDF_CDF r]
          exact strictMonoOn_stdGaussInvCDF.monotoneOn hp (stdGaussCDF_mem_Ioo r) h
      · have h0 : stdGaussInvCDF p = 0 := by
          unfold stdGaussInvCDF
          split_ifs with h
          · exact absurd (by rw [← Classical.choose_spec h]; exact stdGaussCDF_mem_Ioo _) hp
          · rfl
        simp [hp, h0, not_le.mpr hr]
    rw [heq]; exact measurableSet_Ioo.inter measurableSet_Iic

lemma gaussIsoProfile_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) gaussIsoProfile := by
  have hd : StrictAntiOn (deriv gaussIsoProfile) (Set.Ioo (0 : ℝ) 1) := by
    intro p hp q hq hpq
    rw [(hasDerivAt_gaussIsoProfile hp).deriv, (hasDerivAt_gaussIsoProfile hq).deriv]
    exact neg_lt_neg (strictMonoOn_stdGaussInvCDF hp hq hpq)
  exact (by rw [interior_Icc]; exact hd :
    StrictAntiOn (deriv gaussIsoProfile) _).strictConcaveOn_of_deriv
    (convex_Icc 0 1) continuousOn_gaussIsoProfile

/-- **Two-sided Mill's ratio:** for all `x > 0`,
`(x / (x² + 1)) * φ(x) ≤ Φ(-x) ≤ φ(x) / x`. -/
theorem mills_ratio_bounds {x : ℝ} (hx : 0 < x) :
    x / (x ^ 2 + 1) * stdGaussPDF x ≤ stdGaussCDF (-x) ∧
      stdGaussCDF (-x) ≤ stdGaussPDF x / x := by
  have hcdf_eq : stdGaussCDF (-x) = ∫ t in Set.Ioi x, stdGaussPDF t := by
    have h1 := integral_comp_neg_Ioi (f := stdGaussPDF) x
    have h2 : ∫ t in Set.Ioi x, stdGaussPDF t = ∫ t in Set.Iio (-x), stdGaussPDF t := by
      simpa [stdGaussPDF_neg, integral_Iic_eq_integral_Iio] using h1
    rw [h2]; unfold stdGaussCDF; rw [integral_Iic_eq_integral_Iio]
  have hup : stdGaussCDF (-x) ≤ stdGaussPDF x / x := by
    have hftc : ∀ R : ℝ, x ≤ R → ∫ t in x..R, stdGaussPDF t ≤
        (stdGaussPDF x / x) - (stdGaussPDF R / R) := fun R hR ↦ by
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 + 1 / t ^ 2) * stdGaussPDF t) (Set.uIcc x R) := by
        rw [Set.uIcc_of_le hR]
        intro t ht
        have htp : 0 < t := lt_of_lt_of_le hx ht.1
        exact ((continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
          fun s hs ↦ (pow_pos (lt_of_lt_of_le hx hs.1) 2).ne')).mul
          continuous_stdGaussPDF.continuousOn) t ht
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := R)
        (f := fun t ↦ -(stdGaussPDF t / t))
        (f' := fun t ↦ (1 + 1 / t ^ 2) * stdGaussPDF t)
        (fun t ht ↦ by
          have htp : 0 < t := lt_of_lt_of_le hx (by rw [Set.uIcc_of_le hR] at ht; exact ht.1)
          have h1 := ((hasDerivAt_stdGaussPDF t).div (hasDerivAt_id t) htp.ne').neg
          exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [htp.ne']; ring))
        hcont.intervalIntegrable
      have hmono : ∫ t in x..R, stdGaussPDF t ≤
          ∫ t in x..R, (1 + 1 / t ^ 2) * stdGaussPDF t :=
        intervalIntegral.integral_mono_on hR
          (continuous_stdGaussPDF.intervalIntegrable x R)
          hcont.intervalIntegrable
          fun t _ ↦ le_mul_of_one_le_left (stdGaussPDF_nonneg t)
            (by linarith [show 0 ≤ 1 / t ^ 2 by positivity])
      rw [hsub] at hmono; linarith
    have htL : Tendsto (fun R : ℝ ↦ ∫ t in x..R, stdGaussPDF t) atTop
        (𝓝 (∫ t in Set.Ioi x, stdGaussPDF t)) :=
      intervalIntegral_tendsto_integral_Ioi x integrable_stdGaussPDF.integrableOn tendsto_id
    have htR : Tendsto (fun R : ℝ ↦ stdGaussPDF x / x - stdGaussPDF R / R) atTop
        (𝓝 (stdGaussPDF x / x)) := by
      have h0 : Tendsto (fun R : ℝ ↦ stdGaussPDF R / R) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_stdGaussPDF_atTop.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa using tendsto_const_nhds.sub h0
    rw [hcdf_eq]
    exact le_of_tendsto_of_tendsto htL htR (by
      filter_upwards [Filter.eventually_ge_atTop x] with R hR using hftc R hR)
  have hlo : x / (x ^ 2 + 1) * stdGaussPDF x ≤ stdGaussCDF (-x) := by
    have hftc : ∀ R : ℝ, x ≤ R →
        (x / (x ^ 2 + 1)) * stdGaussPDF x - (R / (R ^ 2 + 1)) * stdGaussPDF R ≤
        ∫ t in x..R, stdGaussPDF t := fun R hR ↦ by
      have hcont : Continuous (fun t : ℝ ↦ (1 - 2 / (t ^ 2 + 1) ^ 2) * stdGaussPDF t) :=
        (continuous_const.sub (continuous_const.div
          (((continuous_pow 2).add continuous_const).pow 2)
          fun t ↦ (pow_pos (by positivity : (0 : ℝ) < t ^ 2 + 1) 2).ne')).mul continuous_stdGaussPDF
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := R)
        (f := fun t ↦ -(t / (t ^ 2 + 1)) * stdGaussPDF t)
        (f' := fun t ↦ (1 - 2 / (t ^ 2 + 1) ^ 2) * stdGaussPDF t)
        (fun t _ ↦ by
          have hd : 0 < t ^ 2 + 1 := by positivity
          have h1 := (((hasDerivAt_id t).div ((hasDerivAt_pow 2 t).add_const 1) hd.ne').neg).mul
            (hasDerivAt_stdGaussPDF t)
          exact h1.congr_deriv (by
            simp only [id_eq, Pi.neg_apply, Pi.div_apply]; field_simp [hd.ne']; ring))
        (hcont.intervalIntegrable x R)
      have hmono : ∫ t in x..R, (1 - 2 / (t ^ 2 + 1) ^ 2) * stdGaussPDF t ≤
          ∫ t in x..R, stdGaussPDF t :=
        intervalIntegral.integral_mono_on hR
          (hcont.intervalIntegrable x R)
          (continuous_stdGaussPDF.intervalIntegrable x R)
          fun t _ ↦ mul_le_of_le_one_left (stdGaussPDF_nonneg t) (by
            have : 0 ≤ 2 / (t ^ 2 + 1) ^ 2 := by positivity
            linarith)
      rw [hsub] at hmono; linarith
    have htR : Tendsto (fun R : ℝ ↦ ∫ t in x..R, stdGaussPDF t) atTop
        (𝓝 (∫ t in Set.Ioi x, stdGaussPDF t)) :=
      intervalIntegral_tendsto_integral_Ioi x integrable_stdGaussPDF.integrableOn tendsto_id
    have htL : Tendsto (fun R : ℝ ↦
        (x / (x ^ 2 + 1)) * stdGaussPDF x - (R / (R ^ 2 + 1)) * stdGaussPDF R) atTop
        (𝓝 ((x / (x ^ 2 + 1)) * stdGaussPDF x)) := by
      have h0 : Tendsto (fun R : ℝ ↦ (R / (R ^ 2 + 1)) * stdGaussPDF R) atTop (𝓝 0) :=
        squeeze_zero_norm (a := fun R ↦ stdGaussPDF R) (fun R ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussPDF_nonneg R)]
          refine mul_le_of_le_one_left (stdGaussPDF_nonneg R) ?_
          rw [abs_div, abs_of_pos (by positivity : 0 < R ^ 2 + 1), div_le_one (by positivity)]
          nlinarith [sq_nonneg (|R| - 1), sq_abs R]) tendsto_stdGaussPDF_atTop
      simpa using tendsto_const_nhds.sub h0
    rw [hcdf_eq]
    exact le_of_tendsto_of_tendsto htL htR (by
      filter_upwards [Filter.eventually_ge_atTop x] with R hR using hftc R hR)
  exact ⟨hlo, hup⟩

/-! ### 2. Bobkov (1997) Two-Point & Discrete Hypercube Inequalities -/

/-- Key integral inequality from convexity of `1 / φ` and Cauchy–Schwarz:
`((Φ(v) - Φ(u)) / 2) * (1 / φ(v) + 1 / φ(u)) ≥ v - u` for all `u ≤ v`. -/
private lemma cdf_diff_mul_inv_pdf_ge {u v : ℝ} (huv : u ≤ v) :
    v - u ≤ ((stdGaussCDF v - stdGaussCDF u) / 2) *
      (1 / stdGaussPDF v + 1 / stdGaussPDF u) := by
  by_cases heq : u = v
  · subst heq; simp
  have hlt : u < v := lt_of_le_of_ne huv heq
  have hvu : 0 < v - u := sub_pos.mpr hlt
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ 1 / stdGaussPDF t) := by
    have h1 : deriv (fun s : ℝ ↦ 1 / stdGaussPDF s) = fun s ↦ s / stdGaussPDF s :=
      funext fun s ↦ (((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_stdGaussPDF s)
        (stdGaussPDF_pos s).ne').congr_deriv (by
          have hp := (stdGaussPDF_pos s).ne'; field_simp [hp]; ring)).deriv
    refine convexOn_of_deriv2_nonneg convex_univ
      (continuous_const.div continuous_stdGaussPDF fun t ↦ (stdGaussPDF_pos t).ne').continuousOn
      (fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_stdGaussPDF t)
        (stdGaussPDF_pos t).ne').differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        rw [h1]
        exact ((hasDerivAt_id t).div (hasDerivAt_stdGaussPDF t)
          (stdGaussPDF_pos t).ne').differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_one, h1]
        have hd : HasDerivAt (fun s : ℝ ↦ s / stdGaussPDF s) ((1 + t ^ 2) / stdGaussPDF t) t :=
          ((hasDerivAt_id t).div (hasDerivAt_stdGaussPDF t) (stdGaussPDF_pos t).ne').congr_deriv
            (by simp only [id_eq]; have hp := (stdGaussPDF_pos t).ne'; field_simp [hp]; ring)
        rw [hd.deriv]; exact div_nonneg (by positivity) (stdGaussPDF_pos t).le)
  have htrap : ∫ t in u..v, (1 / stdGaussPDF t) ≤
      (v - u) * ((1 / stdGaussPDF u + 1 / stdGaussPDF v) / 2) := by
    have hline : ∀ t ∈ Set.Icc u v, 1 / stdGaussPDF t ≤
        ((v - t) / (v - u)) * (1 / stdGaussPDF u) +
        ((t - u) / (v - u)) * (1 / stdGaussPDF v) := fun t ht ↦ by
      have ha : 0 ≤ (v - t) / (v - u) := div_nonneg (by linarith [ht.2]) hvu.le
      have hb : 0 ≤ (t - u) / (v - u) := div_nonneg (by linarith [ht.1]) hvu.le
      have hab : (v - t) / (v - u) + (t - u) / (v - u) = 1 := by field_simp [hvu.ne']; ring
      have hc := hconv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
      have harg : ((v - t) / (v - u)) • u + ((t - u) / (v - u)) • v = t := by
        simp only [smul_eq_mul]; field_simp [hvu.ne']; ring
      simp only [smul_eq_mul] at hc harg
      rw [harg] at hc; exact hc
    have hcont_lin : Continuous (fun t : ℝ ↦
        ((v - t) / (v - u)) * (1 / stdGaussPDF u) +
        ((t - u) / (v - u)) * (1 / stdGaussPDF v)) := by fun_prop
    have hmono := intervalIntegral.integral_mono_on huv
      ((continuous_const.div continuous_stdGaussPDF
        fun t ↦ (stdGaussPDF_pos t).ne').intervalIntegrable (μ := volume) u v)
      (hcont_lin.intervalIntegrable (μ := volume) u v) hline
    refine hmono.trans_eq ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
      (f := fun t : ℝ ↦
        (-((v - t) ^ 2 / (2 * (v - u)))) * (1 / stdGaussPDF u) +
        ((t - u) ^ 2 / (2 * (v - u))) * (1 / stdGaussPDF v))
      (f' := fun t : ℝ ↦
        ((v - t) / (v - u)) * (1 / stdGaussPDF u) +
        ((t - u) / (v - u)) * (1 / stdGaussPDF v))
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ -((v - s) ^ 2 / (2 * (v - u))))
            ((v - t) / (v - u)) t :=
          (((((hasDerivAt_const t v).sub (hasDerivAt_id t)).pow 2).div_const
            (2 * (v - u))).neg).congr_deriv (by
              simp only [id_eq, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
              field_simp [hvu.ne']; ring)
        have h2 : HasDerivAt (fun s : ℝ ↦ (s - u) ^ 2 / (2 * (v - u)))
            ((t - u) / (v - u)) t :=
          ((((hasDerivAt_id t).sub_const u).pow 2).div_const
            (2 * (v - u))).congr_deriv (by
              simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
              field_simp [hvu.ne'])
        exact (h1.mul_const _).add (h2.mul_const _))
      (hcont_lin.intervalIntegrable u v)
    rw [hftc]; field_simp [hvu.ne']; ring
  have hcs : (v - u) ^ 2 ≤
      (∫ t in u..v, stdGaussPDF t) * (∫ t in u..v, 1 / stdGaussPDF t) := by
    have hquad : ∀ s : ℝ, 0 ≤ ∫ t in u..v, (Real.sqrt (stdGaussPDF t) -
        s / Real.sqrt (stdGaussPDF t)) ^ 2 := fun s ↦
      intervalIntegral.integral_nonneg huv fun _ _ ↦ sq_nonneg _
    have hexp : ∀ s : ℝ, ∫ t in u..v, (Real.sqrt (stdGaussPDF t) -
          s / Real.sqrt (stdGaussPDF t)) ^ 2 =
        (∫ t in u..v, stdGaussPDF t) - 2 * s * (v - u) +
          s ^ 2 * (∫ t in u..v, 1 / stdGaussPDF t) := fun s ↦ by
      have hcongr : Set.EqOn
          (fun t ↦ (Real.sqrt (stdGaussPDF t) - s / Real.sqrt (stdGaussPDF t)) ^ 2)
          (fun t ↦ (stdGaussPDF t - 2 * s) + s ^ 2 * (1 / stdGaussPDF t)) (Set.uIcc u v) :=
        fun t _ ↦ by
          have hp := stdGaussPDF_pos t
          have hs := (Real.sqrt_pos.mpr hp).ne'
          field_simp [hs, hp.ne']
          rw [Real.sq_sqrt hp.le]; ring
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (f := fun t ↦ stdGaussPDF t - 2 * s)
          (g := fun t ↦ s ^ 2 * (1 / stdGaussPDF t))
          ((continuous_stdGaussPDF.sub continuous_const).intervalIntegrable u v)
          ((continuous_const.mul (continuous_const.div continuous_stdGaussPDF
            fun t ↦ (stdGaussPDF_pos t).ne')).intervalIntegrable u v),
        intervalIntegral.integral_sub (continuous_stdGaussPDF.intervalIntegrable u v)
          intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp [smul_eq_mul]; ring
    have hpos2 : 0 < ∫ t in u..v, 1 / stdGaussPDF t := by
      have hge : 0 < (v - u) * Real.sqrt (2 * Real.pi) :=
        mul_pos hvu (Real.sqrt_pos.mpr (by positivity))
      have hlo : (v - u) * Real.sqrt (2 * Real.pi) ≤ ∫ t in u..v, 1 / stdGaussPDF t := by
        refine (show (v - u) * Real.sqrt (2 * Real.pi) =
            ∫ _t in u..v, Real.sqrt (2 * Real.pi) by
              rw [intervalIntegral.integral_const, smul_eq_mul]).trans_le
          (intervalIntegral.integral_mono_on huv intervalIntegrable_const
            ((continuous_const.div continuous_stdGaussPDF
              fun t ↦ (stdGaussPDF_pos t).ne').intervalIntegrable u v) fun t _ ↦ by
            rw [le_div_iff₀ (stdGaussPDF_pos t)]
            have := mul_le_mul_of_nonneg_left (stdGaussPDF_le_max t)
              (Real.sqrt_nonneg (2 * Real.pi))
            rwa [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'] at this)
      exact lt_of_lt_of_le hge hlo
    have hq_spec := hquad ((v - u) / ∫ t in u..v, 1 / stdGaussPDF t)
    rw [hexp] at hq_spec
    have := mul_le_mul_of_nonneg_right hq_spec hpos2.le
    field_simp [hpos2.ne'] at this; linarith
  have hcdf_int : ∫ t in u..v, stdGaussPDF t = stdGaussCDF v - stdGaussCDF u := by
    rw [stdGaussCDF_eq_half_add_interval, stdGaussCDF_eq_half_add_interval]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (continuous_stdGaussPDF.intervalIntegrable (μ := volume) 0 u)
      (continuous_stdGaussPDF.intervalIntegrable (μ := volume) u v)]
  rw [hcdf_int] at hcs
  have hcomb : (v - u) ^ 2 ≤ (stdGaussCDF v - stdGaussCDF u) *
      ((v - u) * ((1 / stdGaussPDF u + 1 / stdGaussPDF v) / 2)) :=
    hcs.trans (mul_le_mul_of_nonneg_left htrap (by linarith [strictMono_stdGaussCDF hlt]))
  nlinarith only [hvu, hcomb]

/-- **Bobkov (1997) Two-Point Functional Isoperimetric Inequality:**
for all `a, b ∈ [0, 1]`,
`I((a + b) / 2) ≤ (√(I(a)² + ((a - b) / 2)²) + √(I(b)² + ((a - b) / 2)²)) / 2`.
Adapted from [bobkov1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bobkov1997
  "Lemma 2.1 (Two-point functional isoperimetric inequality)" (relation := adapted)]
theorem bobkov_two_point_ineq {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    gaussIsoProfile ((a + b) / 2) ≤
      (Real.sqrt ((gaussIsoProfile a) ^ 2 + ((a - b) / 2) ^ 2) +
       Real.sqrt ((gaussIsoProfile b) ^ 2 + ((a - b) / 2) ^ 2)) / 2 := by
  set m : ℝ := (a + b) / 2
  set r₀ : ℝ := |a - b| / 2
  have hr₀_nn : 0 ≤ r₀ := by positivity
  have hsym : (Real.sqrt ((gaussIsoProfile a) ^ 2 + ((a - b) / 2) ^ 2) +
      Real.sqrt ((gaussIsoProfile b) ^ 2 + ((a - b) / 2) ^ 2)) / 2 =
      (Real.sqrt ((gaussIsoProfile (m + r₀)) ^ 2 + r₀ ^ 2) +
       Real.sqrt ((gaussIsoProfile (m - r₀)) ^ 2 + r₀ ^ 2)) / 2 := by
    have hsq : ((a - b) / 2) ^ 2 = r₀ ^ 2 := by
      dsimp only [r₀]; rw [div_pow, div_pow, sq_abs]
    rw [hsq]
    by_cases hab : b ≤ a
    · have : m + r₀ = a ∧ m - r₀ = b := by
        dsimp only [m, r₀]; rw [abs_of_nonneg (by linarith)]; exact ⟨by ring, by ring⟩
      rw [this.1, this.2]
    · push Not at hab
      have : m + r₀ = b ∧ m - r₀ = a := by
        dsimp only [m, r₀]; rw [abs_of_neg (by linarith)]; exact ⟨by ring, by ring⟩
      rw [this.1, this.2]; ring
  rw [hsym]
  by_cases hr₀_zero : r₀ = 0
  · simp [hr₀_zero, Real.sqrt_sq (gaussIsoProfile_nonneg m)]
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nn (Ne.symm hr₀_zero)
  have hmr_lo : 0 ≤ m - r₀ := by
    dsimp only [m, r₀]; by_cases h : b ≤ a
    · rw [abs_of_nonneg (by linarith)]; linarith [hb.1]
    · rw [abs_of_neg (by linarith)]; linarith [ha.1]
  have hmr_hi : m + r₀ ≤ 1 := by
    dsimp only [m, r₀]; by_cases h : b ≤ a
    · rw [abs_of_nonneg (by linarith)]; linarith [ha.2]
    · rw [abs_of_neg (by linarith)]; linarith [hb.2]
  let g : ℝ → ℝ := fun t ↦
    (Real.sqrt ((gaussIsoProfile (m + t)) ^ 2 + t ^ 2) +
     Real.sqrt ((gaussIsoProfile (m - t)) ^ 2 + t ^ 2)) / 2
  have hg_cont : ContinuousOn g (Set.Icc 0 r₀) :=
    (Continuous.div_const (Continuous.add
      (Real.continuous_sqrt.comp
        (((continuous_gaussIsoProfile.comp (continuous_const.add continuous_id)).pow 2).add
          (continuous_pow 2)))
      (Real.continuous_sqrt.comp
        (((continuous_gaussIsoProfile.comp (continuous_const.sub continuous_id)).pow 2).add
          (continuous_pow 2)))) 2).continuousOn
  have hg_deriv_nn : ∀ t ∈ Set.Ioo 0 r₀, ∃ d : ℝ, HasDerivAt g d t ∧ 0 ≤ d := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have htr : t < r₀ := ht.2
    have hu : m + t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hv : m - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    set x := stdGaussInvCDF (m + t)
    set z := -stdGaussInvCDF (m - t)
    set φx := stdGaussPDF x
    set φz := stdGaussPDF z
    have hφx_p : 0 < φx := stdGaussPDF_pos x
    have hφz_p : 0 < φz := stdGaussPDF_pos z
    have hφx : gaussIsoProfile (m + t) = φx := by
      dsimp only [φx, x]; unfold gaussIsoProfile; exact ite_eq_left hu
    have hφz : gaussIsoProfile (m - t) = φz := by
      dsimp only [φz, z]; rw [stdGaussPDF_neg]; unfold gaussIsoProfile; exact ite_eq_left hv
    set Dx := Real.sqrt (φx ^ 2 + t ^ 2)
    set Dz := Real.sqrt (φz ^ 2 + t ^ 2)
    have hDx_sq_p : 0 < φx ^ 2 + t ^ 2 := by positivity
    have hDz_sq_p : 0 < φz ^ 2 + t ^ 2 := by positivity
    have hDx_p : 0 < Dx := Real.sqrt_pos.mpr hDx_sq_p
    have hDz_p : 0 < Dz := Real.sqrt_pos.mpr hDz_sq_p
    have hdp : HasDerivAt (fun s ↦ Real.sqrt ((gaussIsoProfile (m + s)) ^ 2 + s ^ 2))
        ((t - x * φx) / Dx) t := by
      have hg1 : HasDerivAt (fun s ↦ gaussIsoProfile (m + s)) (-x) t :=
        ((hasDerivAt_gaussIsoProfile hu).comp t ((hasDerivAt_id t).const_add m)).congr_deriv
          (by dsimp only [x]; ring)
      have h1 : HasDerivAt (fun s ↦ (gaussIsoProfile (m + s)) ^ 2 + s ^ 2)
          (2 * φx * (-x) + 2 * t) t :=
        ((hg1.pow 2).add (hasDerivAt_pow 2 t)).congr_deriv
          (by simp only [hφx, Nat.cast_ofNat, Nat.reduceSub, pow_one])
      have hne : (gaussIsoProfile (m + t)) ^ 2 + t ^ 2 ≠ 0 := by rw [hφx]; exact hDx_sq_p.ne'
      exact (h1.sqrt hne).congr_deriv (by
        rw [hφx]; change (2 * φx * (-x) + 2 * t) / (2 * Dx) = _; field_simp [hDx_p.ne']; ring)
    have hdm : HasDerivAt (fun s ↦ Real.sqrt ((gaussIsoProfile (m - s)) ^ 2 + s ^ 2))
        ((t - z * φz) / Dz) t := by
      have hg1 : HasDerivAt (fun s ↦ gaussIsoProfile (m - s)) (-z) t :=
        ((hasDerivAt_gaussIsoProfile hv).comp t
          ((hasDerivAt_const t m).sub (hasDerivAt_id t))).congr_deriv (by dsimp only [z]; ring)
      have h1 : HasDerivAt (fun s ↦ (gaussIsoProfile (m - s)) ^ 2 + s ^ 2)
          (2 * φz * (-z) + 2 * t) t :=
        ((hg1.pow 2).add (hasDerivAt_pow 2 t)).congr_deriv
          (by simp only [hφz, Nat.cast_ofNat, Nat.reduceSub, pow_one])
      have hne : (gaussIsoProfile (m - t)) ^ 2 + t ^ 2 ≠ 0 := by rw [hφz]; exact hDz_sq_p.ne'
      exact (h1.sqrt hne).congr_deriv (by
        rw [hφz]; change (2 * φz * (-z) + 2 * t) / (2 * Dz) = _; field_simp [hDz_p.ne']; ring)
    refine ⟨((t - x * φx) / Dx + (t - z * φz) / Dz) / 2, (hdp.add hdm).div_const 2, ?_⟩
    have hxz : -z < x := by
      dsimp only [x, z]; rw [neg_neg]
      exact strictMonoOn_stdGaussInvCDF hv hu (by linarith)
    have ht_eq : t = (stdGaussCDF x - stdGaussCDF (-z)) / 2 := by
      dsimp only [x, z]; rw [neg_neg, stdGaussCDF_invCDF hu, stdGaussCDF_invCDF hv]; ring
    set X := t - x * φx
    set Y := t - z * φz
    have hsum_nn : 0 ≤ X + Y := by
      let H : ℝ → ℝ := fun s ↦ stdGaussCDF s - s * stdGaussPDF s
      have hH_d : ∀ s, HasDerivAt H (s ^ 2 * stdGaussPDF s) s := fun s ↦
        ((hasDerivAt_stdGaussCDF s).sub ((hasDerivAt_id s).mul
          (hasDerivAt_stdGaussPDF s))).congr_deriv (by dsimp only [id_eq]; ring)
      have hH_mono : Monotone H := monotone_of_deriv_nonneg
        (fun s ↦ (hH_d s).differentiableAt)
        fun s ↦ by rw [(hH_d s).deriv]; exact mul_nonneg (sq_nonneg s) (stdGaussPDF_nonneg s)
      have hmono := hH_mono hxz.le
      have hH_eq : H (-z) = stdGaussCDF (-z) + z * φz := by
        dsimp only [H, φz]; rw [stdGaussPDF_neg]; ring
      have hH_x : H x = stdGaussCDF x - x * φx := rfl
      rw [hH_eq, hH_x] at hmono
      dsimp only [X, Y]; linarith [ht_eq, hmono]
    have hcross_nn : 0 ≤ Y * φx + X * φz := by
      have hc := cdf_diff_mul_inv_pdf_ge hxz.le
      rw [stdGaussPDF_neg] at hc
      have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg hφx_p.le hφz_p.le)
      have hsimp : (stdGaussCDF x - stdGaussCDF (-z)) / 2 *
            (1 / φx + 1 / φz) * (φx * φz) = t * (φz + φx) := by
        rw [← ht_eq]; field_simp [hφx_p.ne', hφz_p.ne']
      change (x - -z) * (φx * φz) ≤
        (stdGaussCDF x - stdGaussCDF (-z)) / 2 * (1 / φx + 1 / φz) * (φx * φz) at hmul
      rw [hsimp] at hmul
      have hlin : Y * φx + X * φz = t * (φz + φx) - (x - -z) * (φx * φz) := by
        dsimp only [X, Y]; ring
      linarith [hmul, hlin]
    have hpos_sum : 0 ≤ X / Dx + Y / Dz := by
      by_cases hX : 0 ≤ X
      · by_cases hY : 0 ≤ Y
        · exact add_nonneg (div_nonneg hX hDx_p.le) (div_nonneg hY hDz_p.le)
        · push Not at hY
          have h1 : (-Y) * φx ≤ X * φz := by linarith only [hcross_nn]
          have h2 : (-Y) ≤ X := by linarith only [hsum_nn]
          have hsq1 : ((-Y) * φx) ^ 2 ≤ (X * φz) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by linarith only [hY]) hφx_p.le) h1 2
          have hsq2 : (-Y) ^ 2 * t ^ 2 ≤ X ^ 2 * t ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hY]) h2 2) (sq_nonneg t)
          have hsq : ((-Y) * Dx) ^ 2 ≤ (X * Dz) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hDx_sq_p.le, Real.sq_sqrt hDz_sq_p.le]
            nlinarith only [hsq1, hsq2]
          have hmul : (-Y) * Dx ≤ X * Dz :=
            le_of_sq_le_sq hsq (mul_nonneg hX hDz_p.le)
          have hle : (-Y) / Dz ≤ X / Dx := (div_le_div_iff₀ hDz_p hDx_p).mpr hmul
          have hneg : (-Y) / Dz = -(Y / Dz) := neg_div Dz Y
          linarith only [hle, hneg]
      · push Not at hX
        have hY : 0 < Y := by linarith only [hsum_nn, hX]
        have h1 : (-X) * φz ≤ Y * φx := by linarith only [hcross_nn]
        have h2 : (-X) ≤ Y := by linarith only [hsum_nn]
        have hsq1 : ((-X) * φz) ^ 2 ≤ (Y * φx) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith only [hX]) hφz_p.le) h1 2
        have hsq2 : (-X) ^ 2 * t ^ 2 ≤ Y ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hX]) h2 2) (sq_nonneg t)
        have hsq : ((-X) * Dz) ^ 2 ≤ (Y * Dx) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hDz_sq_p.le, Real.sq_sqrt hDx_sq_p.le]
          nlinarith only [hsq1, hsq2]
        have hmul : (-X) * Dz ≤ Y * Dx :=
          le_of_sq_le_sq hsq (mul_nonneg hY.le hDx_p.le)
        have hle : (-X) / Dx ≤ Y / Dz := (div_le_div_iff₀ hDx_p hDz_p).mpr hmul
        have hneg : (-X) / Dx = -(X / Dx) := neg_div Dx X
        linarith only [hle, hneg]
    exact div_nonneg hpos_sum (by norm_num)
  have hmono : g 0 ≤ g r₀ := by
    by_contra hlt; push Not at hlt
    let g' : ℝ → ℝ := fun t ↦
      if h : t ∈ Set.Ioo 0 r₀ then Classical.choose (hg_deriv_nn t h) else 0
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g g' hr₀_pos hg_cont fun t ht ↦ by
      simp only [g', ht, ↓reduceDIte]
      exact (Classical.choose_spec (hg_deriv_nn t ht)).1
    have hnn : 0 ≤ g' c := by
      simp only [g', hc, ↓reduceDIte]
      exact (Classical.choose_spec (hg_deriv_nn c hc)).2
    have hneg : (g r₀ - g 0) / (r₀ - 0) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hr₀_pos)
    linarith only [hcd, hnn, hneg]
  have hg0 : g 0 = gaussIsoProfile m := by
    dsimp only [g]; simp [Real.sqrt_sq (gaussIsoProfile_nonneg m)]
  rw [← hg0]; exact hmono

private lemma minkowski_r2_sum {u₁ u₂ v₁ v₂ : ℝ} :
    Real.sqrt ((u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2) ≤
      Real.sqrt (u₁ ^ 2 + u₂ ^ 2) + Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
  have hsq : (u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2 ≤
      (Real.sqrt (u₁ ^ 2 + u₂ ^ 2) + Real.sqrt (v₁ ^ 2 + v₂ ^ 2)) ^ 2 := by
    rw [add_sq (Real.sqrt (u₁ ^ 2 + u₂ ^ 2)) (Real.sqrt (v₁ ^ 2 + v₂ ^ 2)),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hcs : u₁ * v₁ + u₂ * v₂ ≤
        Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
      have : (u₁ * v₁ + u₂ * v₂) ^ 2 ≤ (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) := by
        nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le this
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

@[nolint unusedArguments]
private lemma minkowski_r2_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (huv : Integrable (fun x ↦ Real.sqrt ((u x) ^ 2 + (v x) ^ 2)) μ) :
    Real.sqrt ((∫ x, u x ∂μ) ^ 2 + (∫ x, v x ∂μ) ^ 2) ≤
      ∫ x, Real.sqrt ((u x) ^ 2 + (v x) ^ 2) ∂μ := by
  set U := ∫ x, u x ∂μ; set V := ∫ x, v x ∂μ
  set R := Real.sqrt (U ^ 2 + V ^ 2)
  by_cases hR : R = 0
  · rw [hR]; exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hRp : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
  have hkey : R = ∫ x, (U * u x + V * v x) / R ∂μ := by
    rw [integral_div, integral_add (hu.const_mul U) (hv.const_mul V),
      integral_const_mul, integral_const_mul]
    field_simp [hRp.ne']
    rw [show R ^ 2 = U ^ 2 + V ^ 2 from Real.sq_sqrt (by positivity)]
    change U ^ 2 + V ^ 2 = U * U + V * V; ring
  rw [hkey]
  refine integral_mono (((hu.const_mul U).add (hv.const_mul V)).div_const R) huv fun x ↦ ?_
  rw [div_le_iff₀ hRp]
  have hcs : (U * u x + V * v x) ^ 2 ≤ (U ^ 2 + V ^ 2) * ((u x) ^ 2 + (v x) ^ 2) := by
    nlinarith [sq_nonneg (U * v x - V * u x)]
  have hle := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (by positivity)] at hle; linarith

/-- **Bobkov (1997) Discrete Hypercube Functional Isoperimetric Inequality:**
for all `n : ℕ` and all `f : (Fin n → Bool) → [0, 1]`,
`I(𝔼 f) ≤ 𝔼[√(I(f)² + ∑_i (D_i f)²)]`.
Adapted from [bobkov1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bobkov1997
  "Theorem 2.1 (Discrete hypercube functional isoperimetric inequality)" (relation := adapted)]
theorem bobkov_hypercube_ineq : ∀ (n : ℕ) {f : (Fin n → Bool) → ℝ},
    (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
    gaussIsoProfile (∫ x, f x ∂(uniformBoolPi n)) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 +
        ∑ i : Fin n, (discreteDeriv n i f x) ^ 2) ∂(uniformBoolPi n)
  | 0, f, _ => by
    let x₀ : Fin 0 → Bool := fun i ↦ i.elim0
    have hconst : ∀ h : (Fin 0 → Bool) → ℝ, ∫ x, h x ∂(uniformBoolPi 0) = h x₀ := fun h ↦ by
      rw [show h = fun _ ↦ h x₀ from funext fun x ↦ congrArg h (funext fun i ↦ i.elim0),
        integral_const]; simp
    rw [hconst f, hconst (fun x ↦ Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + _))]
    simp [Real.sqrt_sq (gaussIsoProfile_nonneg (f x₀))]
  | k + 1, f, hf => by
    have : IsProbabilityMeasure uniformBool := ⟨by
      simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
        mul_one]
      rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
        show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ uniformBool) 0).symm e
    let f₀ : (Fin k → Bool) → ℝ := fun y ↦ f (e.symm (false, y))
    let f₁ : (Fin k → Bool) → ℝ := fun y ↦ f (e.symm (true, y))
    let a : ℝ := ∫ y, f₀ y ∂(uniformBoolPi k)
    let b : ℝ := ∫ y, f₁ y ∂(uniformBoolPi k)
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨integral_nonneg fun y ↦ (hf _).1,
       (integral_mono Integrable.of_finite (integrable_const 1) fun y ↦ (hf _).2).trans_eq
         (by simp)⟩
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨integral_nonneg fun y ↦ (hf _).1,
       (integral_mono Integrable.of_finite (integrable_const 1) fun y ↦ (hf _).2).trans_eq
         (by simp)⟩
    have hu_eq : ∀ h : Bool → ℝ, ∫ s : Bool, h s ∂uniformBool = (h true + h false) / 2 := fun h ↦ by
      rw [uniformBool, integral_add_measure
          ((integrable_dirac (by simp)).smul_measure (by norm_num))
          ((integrable_dirac (by simp)).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring
    have hmean : ∫ x, f x ∂(uniformBoolPi (k + 1)) = (a + b) / 2 := by
      rw [uniformBoolPi, ← hmp.integral_comp' f, integral_prod _ Integrable.of_finite, hu_eq]
      dsimp only [a, b, f₀, f₁, uniformBoolPi]; ring
    have h2pt := bobkov_two_point_ineq ha_mem hb_mem
    rw [← hmean] at h2pt
    have hih₀ := bobkov_hypercube_ineq k (f := f₀) fun y ↦ hf _
    have hih₁ := bobkov_hypercube_ineq k (f := f₁) fun y ↦ hf _
    have hd_eq : (a - b) / 2 = ∫ y, (f₀ y - f₁ y) / 2 ∂(uniformBoolPi k) := by
      rw [integral_div, integral_sub Integrable.of_finite Integrable.of_finite]
    have hbnd : ∀ (g : (Fin k → Bool) → ℝ),
        gaussIsoProfile (∫ y, g y ∂(uniformBoolPi k)) ≤
          ∫ y, Real.sqrt ((gaussIsoProfile (g y)) ^ 2 +
            ∑ i : Fin k, (discreteDeriv k i g y) ^ 2) ∂(uniformBoolPi k) →
        Real.sqrt ((gaussIsoProfile (∫ y, g y ∂(uniformBoolPi k))) ^ 2 +
          ((a - b) / 2) ^ 2) ≤
        ∫ y, Real.sqrt ((gaussIsoProfile (g y)) ^ 2 +
          ∑ i : Fin k, (discreteDeriv k i g y) ^ 2 + ((f₀ y - f₁ y) / 2) ^ 2)
          ∂(uniformBoolPi k) := fun g hih ↦ by
      have h1 : Real.sqrt ((gaussIsoProfile (∫ y, g y ∂(uniformBoolPi k))) ^ 2 +
            ((a - b) / 2) ^ 2) ≤
          Real.sqrt ((∫ y, Real.sqrt ((gaussIsoProfile (g y)) ^ 2 +
            ∑ i : Fin k, (discreteDeriv k i g y) ^ 2) ∂(uniformBoolPi k)) ^ 2 +
            (∫ y, (f₀ y - f₁ y) / 2 ∂(uniformBoolPi k)) ^ 2) := by
        rw [hd_eq]; refine Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)
        exact pow_le_pow_left₀ (gaussIsoProfile_nonneg _) hih 2
      refine h1.trans ((minkowski_r2_integral (uniformBoolPi k)
        Integrable.of_finite Integrable.of_finite Integrable.of_finite).trans_eq ?_)
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    have hu0 : ∀ (s : Bool) (y : Fin k → Bool) (t : Bool),
        Function.update (e.symm (s, y)) 0 t = e.symm (t, y) := fun s y t ↦ by
      apply e.injective; rw [e.apply_symm_apply]; apply Prod.ext
      · change Function.update (e.symm (s, y)) 0 t 0 = t; simp
      · funext r; change Function.update (e.symm (s, y)) 0 t r.succ = y r
        rw [Function.update_of_ne (Fin.succ_ne_zero r)]
        simp [e, MeasurableEquiv.piFinSuccAbove]
    have hus : ∀ (s : Bool) (y : Fin k → Bool) (i : Fin k) (t : Bool),
        Function.update (e.symm (s, y)) i.succ t = e.symm (s, Function.update y i t) :=
      fun s y i t ↦ by
        apply e.injective; rw [e.apply_symm_apply]; apply Prod.ext
        · change Function.update (e.symm (s, y)) i.succ t 0 = s
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          simp [e, MeasurableEquiv.piFinSuccAbove]
        · funext r; change Function.update (e.symm (s, y)) i.succ t r.succ =
            Function.update y i t r
          by_cases hr : r = i
          · subst hr; simp
          · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hr), Function.update_of_ne hr]
            simp [e, MeasurableEquiv.piFinSuccAbove]
    have hsplit_sum : ∀ (s : Bool) (y : Fin k → Bool),
        ∑ i : Fin (k + 1), (discreteDeriv (k + 1) i f (e.symm (s, y))) ^ 2 =
        ((f₀ y - f₁ y) / 2) ^ 2 +
          ∑ i : Fin k, (discreteDeriv k i (fun z ↦ f (e.symm (s, z))) y) ^ 2 := fun s y ↦ by
      rw [Fin.sum_univ_succ]; congr 1
      · unfold discreteDeriv; rw [hu0, hu0]
      · refine Finset.sum_congr rfl fun i _ ↦ by
          unfold discreteDeriv; rw [hus, hus]
    have hRHS : ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 +
          ∑ i : Fin (k + 1), (discreteDeriv (k + 1) i f x) ^ 2) ∂(uniformBoolPi (k + 1)) =
        ((∫ y, Real.sqrt ((gaussIsoProfile (f₀ y)) ^ 2 +
            ∑ i : Fin k, (discreteDeriv k i f₀ y) ^ 2 + ((f₀ y - f₁ y) / 2) ^ 2)
            ∂(uniformBoolPi k)) +
         (∫ y, Real.sqrt ((gaussIsoProfile (f₁ y)) ^ 2 +
            ∑ i : Fin k, (discreteDeriv k i f₁ y) ^ 2 + ((f₀ y - f₁ y) / 2) ^ 2)
            ∂(uniformBoolPi k))) / 2 := by
      rw [uniformBoolPi, ← hmp.integral_comp', integral_prod _ Integrable.of_finite, hu_eq]
      have hrew : ∀ (s : Bool) (y : Fin k → Bool),
          Real.sqrt ((gaussIsoProfile (f (e.symm (s, y)))) ^ 2 +
            ∑ i : Fin (k + 1), (discreteDeriv (k + 1) i f (e.symm (s, y))) ^ 2) =
          Real.sqrt ((gaussIsoProfile (f (e.symm (s, y)))) ^ 2 +
            ∑ i : Fin k, (discreteDeriv k i (fun z ↦ f (e.symm (s, z))) y) ^ 2 +
            ((f₀ y - f₁ y) / 2) ^ 2) := fun s y ↦ by
        rw [hsplit_sum s y]; congr 1; ring
      simp_rw [hrew]; dsimp only [f₀, f₁, uniformBoolPi]; ring
    rw [hRHS]; exact h2pt.trans (by linarith [hbnd f₀ hih₀, hbnd f₁ hih₁])

open Classical in
/-- **Bobkov (1997) Discrete Hypercube Set Isoperimetry:** for any `A : Set (Fin n → Bool)`,
`I(μ_n(A)) ≤ (1 / 2) * 𝔼[√(deg_A(x))]` where `deg_A(x)` is the number of disagreeing neighbors.
Adapted from [bobkov1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bobkov1997
  "Corollary 2.1 (Discrete hypercube set isoperimetry)" (relation := adapted)]
theorem bobkov_hypercube_set_isoperimetry {n : ℕ} (A : Set (Fin n → Bool)) :
    gaussIsoProfile ((uniformBoolPi n).real A) ≤
      (1 / 2) * ∫ x, Real.sqrt ((Finset.univ.filter
        (fun i : Fin n ↦ (x ∈ A) ≠ (Function.update x i (!x i) ∈ A))).card : ℝ)
        ∂(uniformBoolPi n) := by
  classical
  let f : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  have hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  have hmean : ∫ x, f x ∂(uniformBoolPi n) = (uniformBoolPi n).real A := by
    have : f = Set.indicator A (fun _ ↦ (1 : ℝ)) := funext fun x ↦ by
      dsimp only [f]; by_cases hx : x ∈ A <;> simp [hx]
    rw [this, integral_indicator (Set.toFinite _).measurableSet,
      setIntegral_const, smul_eq_mul, mul_one]
  have hbb := bobkov_hypercube_ineq n hf
  rw [hmean] at hbb
  refine hbb.trans_eq ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hI0 : gaussIsoProfile (f x) = 0 := by
    dsimp only [f]; split_ifs <;> simp [gaussIsoProfile_one, gaussIsoProfile_zero]
  dsimp only
  rw [hI0, zero_pow two_ne_zero, zero_add]
  have hd : ∀ i : Fin n, (discreteDeriv n i f x) ^ 2 =
      if (x ∈ A) ≠ (Function.update x i (!x i) ∈ A) then (1 / 4 : ℝ) else 0 := fun i ↦ by
    have hneq : ((x ∈ A) ≠ (Function.update x i (!x i) ∈ A)) ↔
        ((Function.update x i false ∈ A) ≠ (Function.update x i true ∈ A)) := by
      cases hxi : x i
      · rw [show Function.update x i false = x by
          rw [← hxi]; exact Function.update_eq_self i x]; simp
      · rw [show Function.update x i true = x by
          rw [← hxi]; exact Function.update_eq_self i x]
        simp only [Bool.not_true, ne_eq, not_iff_not]; exact eq_comm
    unfold discreteDeriv; dsimp only [f]
    by_cases h0 : Function.update x i false ∈ A <;> by_cases h1 : Function.update x i true ∈ A <;>
      simp [hneq, h0, h1] <;> norm_num
  simp_rw [hd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [show ((Finset.univ.filter fun i : Fin n ↦
        (x ∈ A) ≠ (Function.update x i (!x i) ∈ A)).card : ℝ) * (1 / 4) =
      (1 / 2) ^ 2 * ((Finset.univ.filter fun i : Fin n ↦
        (x ∈ A) ≠ (Function.update x i (!x i) ∈ A)).card : ℝ) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-! ### 3. Bakry–Ledoux / Bobkov Gaussian Functional Isoperimetric Inequality -/

/-- Differentiating `ouSemigroup r φ` for `r > 0` via Gaussian integration by parts (requires only
measurability and boundedness of `φ`, yielding `C^∞` smoothing). -/
lemma hasDerivAt_ouSemigroup_bdd {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} {B : ℝ}
    (hφm : Measurable φ) (hB : ∀ y, |φ y| ≤ B) (x : ℝ) :
    let c := Real.exp (-r)
    let s := Real.sqrt (1 - Real.exp (-2 * r))
    HasDerivAt (ouSemigroup r φ)
      ((c / s) * ∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)) x ∧
    |(c / s) * ∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)| ≤ (c / s) * max B 0 := by
  intro c s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    have : Real.exp (-2 * r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith)
  have hc_pos : 0 < c := Real.exp_pos _
  have hBm : 0 ≤ max B 0 := le_max_right _ _
  have hB' : ∀ y, |φ y| ≤ max B 0 := fun y ↦ (hB y).trans (le_max_left _ _)
  have hchg : ∀ y : ℝ, ouSemigroup r φ y =
      (1 / s) * ∫ w : ℝ, φ w * stdGaussPDF ((w - c * y) / s) := fun y ↦ by
    unfold ouSemigroup
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have h1 : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • φ (c * y + s * z)) =
        fun z ↦ φ (c * y + s * z) * stdGaussPDF z := funext fun z ↦ by
      rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), mul_comm]
      rfl
    rw [h1]
    have hsc : ∫ z : ℝ, φ (c * y + s * z) * stdGaussPDF z =
        s⁻¹ * ∫ w : ℝ, φ (c * y + w) * stdGaussPDF (w / s) := by
      have h := Measure.integral_comp_mul_left (fun w : ℝ ↦ φ (c * y + w) * stdGaussPDF (w / s)) s
      rw [abs_inv, abs_of_pos hs_pos, smul_eq_mul] at h
      simpa [mul_div_cancel_left₀ _ hs_pos.ne'] using h
    have htr2 : ∫ w : ℝ, φ (c * y + w) * stdGaussPDF (w / s) =
        ∫ w : ℝ, φ w * stdGaussPDF ((w - c * y) / s) := by
      simpa [add_sub_cancel_left] using MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun w : ℝ ↦ φ w * stdGaussPDF ((w - c * y) / s)) (c * y)
    rw [hsc, htr2, one_div]
  have hpdf_d : ∀ w y : ℝ, HasDerivAt (fun u : ℝ ↦ φ w * stdGaussPDF ((w - c * u) / s))
      ((c / s) * (φ w * ((w - c * y) / s * stdGaussPDF ((w - c * y) / s)))) y := fun w y ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ (w - c * u) / s) (-c / s) y :=
      ((((hasDerivAt_const y w).sub ((hasDerivAt_id y).const_mul c)).div_const s)).congr_deriv
        (by ring)
    exact (((hasDerivAt_stdGaussPDF _).comp y hinner).const_mul (φ w)).congr_deriv (by ring)
  have hdom : ∀ y ∈ Metric.ball x (s / c), ∀ w : ℝ,
      ‖(c / s) * (φ w * ((w - c * y) / s * stdGaussPDF ((w - c * y) / s)))‖ ≤
      (c / s) * max B 0 * (max (|w - c * x| / s + 1) 0 *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(max (|w - c * x| / s - 1) 0) ^ 2 / 2))) :=
    fun y hy w ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hd_le : |((w - c * y) / s) - ((w - c * x) / s)| ≤ 1 := by
        rw [show (w - c * y) / s - (w - c * x) / s = c * (x - y) / s by ring,
          abs_div, abs_mul, abs_of_pos hc_pos, abs_of_pos hs_pos,
          abs_sub_comm x y, div_le_one hs_pos]
        exact ((lt_div_iff₀' hc_pos).mp hy).le
      have h1 : |(w - c * y) / s| ≤ |w - c * x| / s + 1 := by
        have htri := abs_add_le ((w - c * x) / s) ((w - c * y) / s - (w - c * x) / s)
        have hcancel : (w - c * x) / s + ((w - c * y) / s - (w - c * x) / s) = (w - c * y) / s := by
          ring
        have hnx : |(w - c * x) / s| = |w - c * x| / s := by rw [abs_div, abs_of_pos hs_pos]
        rw [hcancel, hnx] at htri; linarith only [htri, hd_le]
      have h2 : max (|w - c * x| / s - 1) 0 ≤ |(w - c * y) / s| := by
        refine max_le ?_ (abs_nonneg _)
        have htri := abs_sub_abs_le_abs_sub ((w - c * x) / s) ((w - c * y) / s)
        have hcomm : |(w - c * x) / s - (w - c * y) / s| = |(w - c * y) / s - (w - c * x) / s| :=
          abs_sub_comm _ _
        rw [abs_div, abs_of_pos hs_pos] at htri
        linarith only [htri, hcomm, hd_le]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hc_pos hs_pos),
        abs_of_pos (stdGaussPDF_pos _), stdGaussPDF_eq, mul_assoc (c / s)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle_m : |φ w| * |(w - c * y) / s| ≤ max B 0 * max (|w - c * x| / s + 1) 0 :=
        mul_le_mul (hB' w) (h1.trans (le_max_left _ _)) (abs_nonneg _) hBm
      have hexp : Real.exp (-((w - c * y) / s) ^ 2 / 2) ≤
          Real.exp (-(max (|w - c * x| / s - 1) 0) ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by
          have hsq := pow_le_pow_left₀ (le_max_right _ _) h2 2
          rw [sq_abs] at hsq; linarith)
      rw [← mul_assoc |φ w|, ← mul_assoc (max B 0)]
      exact mul_le_mul hle_m
        (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity)
  have hbound_int : Integrable (fun w : ℝ ↦
      (c / s) * max B 0 * (max (|w - c * x| / s + 1) 0 *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(max (|w - c * x| / s - 1) 0) ^ 2 / 2))))
      volume := by
    refine Integrable.const_mul ?_ _
    have hshift : Integrable (fun u : ℝ ↦
        max (|u| + 1) 0 * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(max (|u| - 1) 0) ^ 2 / 2))) volume := by
      have hbase : Integrable (fun u : ℝ ↦ (|u| + 2) * Real.exp (-(u ^ 2) / 4)) volume := by
        have h1 : Integrable (fun u : ℝ ↦ (u ^ 2 + 3) * Real.exp (-((1 / 4 : ℝ) * u ^ 2)))
            volume := by
          have ha : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-((1 / 4 : ℝ) * u ^ 2))) volume :=
            (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (s := (2 : ℝ))
              (by norm_num) (by norm_num)).congr (ae_of_all _ fun u ↦ by
                dsimp only; rw [Real.rpow_two, neg_mul])
          have hb : Integrable (fun u : ℝ ↦ 3 * Real.exp (-((1 / 4 : ℝ) * u ^ 2))) volume :=
            ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 3).congr
              (ae_of_all _ fun u ↦ by dsimp only; rw [neg_mul])
          exact (ha.add hb).congr (ae_of_all _ fun u ↦ by
            simp only [Pi.add_apply]; ring)
        refine h1.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
          show -(u ^ 2) / 4 = -((1 / 4 : ℝ) * u ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|u| - 1), sq_abs u])
          (Real.exp_pos _).le
      refine (hbase.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1)).mono'
        (by fun_prop) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hmax1 : max (|u| + 1) 0 ≤ |u| + 2 := max_le (by linarith) (by positivity)
      have hquad : -(max (|u| - 1) 0) ^ 2 / 2 ≤ 1 - u ^ 2 / 4 := by
        by_cases hu : 1 ≤ |u|
        · rw [max_eq_left (by linarith)]
          nlinarith [sq_nonneg (|u| - 2), sq_abs u]
        · push Not at hu; rw [max_eq_right (by linarith)]
          have : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
          linarith
      calc max (|u| + 1) 0 * ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(max (|u| - 1) 0) ^ 2 / 2))
          ≤ (|u| + 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 - u ^ 2 / 4)) :=
            mul_le_mul hmax1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad)
              (by positivity)) (by positivity) (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1 *
              ((|u| + 2) * Real.exp (-(u ^ 2) / 4)) := by
            rw [show 1 - u ^ 2 / 4 = 1 + (-(u ^ 2) / 4) by ring, Real.exp_add]; ring
    exact ((hshift.comp_mul_left' (inv_ne_zero hs_pos.ne')).comp_sub_right (c * x)).congr
      (ae_of_all _ fun w ↦ by
        dsimp only
        rw [show s⁻¹ * (w - c * x) = (w - c * x) / s by field_simp [hs_pos.ne'],
          abs_div, abs_of_pos hs_pos])
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w ↦ φ w * stdGaussPDF ((w - c * y) / s))
    (F' := fun y w ↦ (c / s) * (φ w * ((w - c * y) / s * stdGaussPDF ((w - c * y) / s))))
    (Metric.ball_mem_nhds x (div_pos hs_pos hc_pos))
    (Eventually.of_forall fun y ↦ (hφm.mul (continuous_stdGaussPDF.measurable.comp
      ((measurable_id.sub measurable_const).div_const s))).aestronglyMeasurable)
    (by
      have hi : Integrable (fun w : ℝ ↦ stdGaussPDF ((w - c * x) / s)) volume :=
        ((integrable_stdGaussPDF.comp_mul_left' (inv_ne_zero hs_pos.ne')).comp_sub_right
          (c * x)).congr (ae_of_all _ fun w ↦ by simp [div_eq_mul_inv, mul_comm])
      exact (hi.const_mul (max B 0)).mono'
        (hφm.mul (continuous_stdGaussPDF.measurable.comp
          ((measurable_id.sub measurable_const).div_const s))).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPDF_pos _)]
          exact mul_le_mul_of_nonneg_right (hB' w) (stdGaussPDF_nonneg _)))
    ((measurable_const.mul (hφm.mul ((((measurable_id.sub measurable_const).div_const s)).mul
      (continuous_stdGaussPDF.measurable.comp
        ((measurable_id.sub measurable_const).div_const s))))).aestronglyMeasurable)
    (ae_of_all _ fun w y hy ↦ hdom y hy w)
    hbound_int
    (ae_of_all _ fun w y _ ↦ hpdf_d w y)
  have hback : (1 / s) * ∫ w : ℝ, φ w * ((w - c * x) / s * stdGaussPDF ((w - c * x) / s)) =
      ∫ z : ℝ, φ (c * x + s * z) * z ∂(gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have h1 : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • (φ (c * x + s * z) * z)) =
        fun z ↦ φ (c * x + s * z) * (z * stdGaussPDF z) := funext fun z ↦ by
      rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      change stdGaussPDF z * (φ (c * x + s * z) * z) = _; ring
    rw [h1]
    have hsc : ∫ z : ℝ, φ (c * x + s * z) * (z * stdGaussPDF z) =
        s⁻¹ * ∫ w : ℝ, φ (c * x + w) * (w / s * stdGaussPDF (w / s)) := by
      have h := Measure.integral_comp_mul_left
        (fun w : ℝ ↦ φ (c * x + w) * (w / s * stdGaussPDF (w / s))) s
      rw [abs_inv, abs_of_pos hs_pos, smul_eq_mul] at h
      simpa [mul_div_cancel_left₀ _ hs_pos.ne'] using h
    have htr2 : ∫ w : ℝ, φ (c * x + w) * (w / s * stdGaussPDF (w / s)) =
        ∫ w : ℝ, φ w * ((w - c * x) / s * stdGaussPDF ((w - c * x) / s)) := by
      simpa [add_sub_cancel_left] using MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun w : ℝ ↦ φ w * ((w - c * x) / s * stdGaussPDF ((w - c * x) / s))) (c * x)
    rw [hsc, htr2, one_div]
  have hres := ((hderiv.2.const_mul (1 / s)).congr_of_eventuallyEq
    (Eventually.of_forall hchg)).congr_deriv (by rw [integral_const_mul, mul_left_comm, hback])
  have hbd : |(c / s) * ∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)| ≤ (c / s) * max B 0 := by
    rw [abs_mul, abs_of_pos (div_pos hc_pos hs_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hiz : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
      have hsq : Integrable (fun z : ℝ ↦ z ^ 2 + 1) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2 (μ := (0 : ℝ)) (v := 1)).integrable_sq.add (integrable_const 1)
      refine hsq.mono' continuous_abs.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_abs]; nlinarith [sq_nonneg (|z| - 1), sq_abs z])
    have hle1 : ∫ z : ℝ, |z| ∂(gaussianReal 0 1) ≤ 1 := by
      have hsq_int : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
        have h := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral aemeasurable_id] at h
        simpa [integral_id_gaussianReal] using h
      have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
        (ae_of_all _ fun z ↦ abs_nonneg z) hiz
        ((memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.congr
          (ae_of_all _ fun z ↦ (sq_abs z).symm))
      have : (∫ z : ℝ, |z| ∂(gaussianReal 0 1)) ^ 2 ≤ 1 := by
        refine hj.trans_eq ?_
        simp [hsq_int]
      nlinarith [integral_nonneg (μ := gaussianReal 0 1) fun z : ℝ ↦ abs_nonneg z]
    have hfi : Integrable (fun z : ℝ ↦ |φ (c * x + s * z) * z|) (gaussianReal 0 1) :=
      (hiz.const_mul (max B 0)).mono'
        (continuous_abs.measurable.comp
          ((hφm.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
            measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hB' _) (abs_nonneg z))
    calc |∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)|
        ≤ ∫ z, |φ (c * x + s * z) * z| ∂(gaussianReal 0 1) := abs_integral_le_integral_abs
      _ ≤ ∫ z, max B 0 * |z| ∂(gaussianReal 0 1) :=
          integral_mono hfi (hiz.const_mul (max B 0)) fun z ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB' _) (abs_nonneg z)
      _ = max B 0 * ∫ z, |z| ∂(gaussianReal 0 1) := integral_const_mul _ _
      _ ≤ max B 0 * 1 := mul_le_mul_of_nonneg_left hle1 hBm
      _ = max B 0 := mul_one _
  exact ⟨hres, hbd⟩

/-- **Bobkov (1997) 1D Gaussian Functional Isoperimetric Inequality** (Bakry–Ledoux OU semigroup
proof): for all `C²` `f : ℝ → [m, M] ⊂ (0, 1)` with bounded `f', f''`,
`I(∫ f ∂γ₁) ≤ ∫ √(I(f)² + (f')²) ∂γ₁`. -/
theorem bobkov_gaussian_functional_ineq_1d {f f' f'' : ℝ → ℝ}
    (hf_d : ∀ x, HasDerivAt f (f' x) x) (hf'_d : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_m : Measurable f'') {m M C₁ C₂ : ℝ} (hm : 0 < m) (hM : M < 1)
    (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M) (hf'_bd : ∀ x, |f' x| ≤ C₁) (hf''_bd : ∀ x, |f'' x| ≤ C₂) :
    gaussIsoProfile (∫ x, f x ∂(gaussianReal 0 1)) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + (f' x) ^ 2) ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 (1 : ℝ≥0)
  have hfm : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf_d x).continuousAt).measurable
  have hf'm : Measurable f' :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf'_d x).continuousAt).measurable
  have hf_abs : ∀ y, |f y| ≤ 1 := fun y ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd y).1)]; linarith [(hf_bd y).2]
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (hf'_bd 0)
  have hC2 : 0 ≤ C₂ := (abs_nonneg _).trans (hf''_bd 0)
  let c : ℝ → ℝ := fun r ↦ Real.exp (-r)
  let s : ℝ → ℝ := fun r ↦ Real.sqrt (1 - Real.exp (-2 * r))
  let u := fun r x ↦ ouSemigroup r f x
  let ux := fun r x ↦ c r * ouSemigroup r f' x
  let uxx := fun r x ↦ (c r) ^ 2 * ouSemigroup r f'' x
  let J := fun r x ↦ Real.sqrt ((gaussIsoProfile (u r x)) ^ 2 + (ux r x) ^ 2)
  have h_m : ∀ r x {φ : ℝ → ℝ}, Measurable φ → Measurable fun z ↦ φ (c r * x + s r * z) :=
    fun _ _ _ hφ ↦ hφ.comp (measurable_const.add (measurable_const.mul measurable_id))
  have h_i : ∀ r x {φ : ℝ → ℝ} {B : ℝ}, Measurable φ → (∀ y, |φ y| ≤ B) →
      Integrable (fun z ↦ φ (c r * x + s r * z)) γ := fun r x _ _ hφ hB ↦
    (integrable_const (max _ 0)).mono' (h_m r x hφ).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact (hB _).trans (le_max_left _ _))
  have hub : ∀ r x, m ≤ u r x ∧ u r x ≤ M := fun r x ↦
    ⟨(by simp : m = ∫ _z : ℝ, m ∂γ).trans_le
        (integral_mono (integrable_const m) (h_i r x hfm hf_abs) fun _ ↦ (hf_bd _).1),
     (integral_mono (h_i r x hfm hf_abs) (integrable_const M) fun _ ↦ (hf_bd _).2).trans_eq
        (by simp)⟩
  have huxb : ∀ r, 0 ≤ r → ∀ x, |ux r x| ≤ C₁ := fun r hr x ↦ by
    dsimp only [ux]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |ouSemigroup r f' x| ≤ C₁ := abs_integral_le_integral_abs.trans
      ((integral_mono (h_i r x hf'm hf'_bd).abs (integrable_const C₁) fun _ ↦ hf'_bd _).trans_eq
        (by simp))
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left hC1 (Real.exp_le_one_iff.mpr (by linarith)))
  have huxxb : ∀ r, 0 ≤ r → ∀ x, |uxx r x| ≤ C₂ := fun r hr x ↦ by
    dsimp only [uxx]; rw [abs_mul, abs_of_pos (sq_pos_of_pos (Real.exp_pos _))]
    have h1 : |ouSemigroup r f'' x| ≤ C₂ := abs_integral_le_integral_abs.trans
      ((integral_mono (h_i r x hf''_m hf''_bd).abs (integrable_const C₂) fun _ ↦ hf''_bd _).trans_eq
        (by simp))
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans
      (mul_le_of_le_one_left hC2 (pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith))))
  have hm_le_M : m ≤ M := le_trans (hf_bd 0).1 (hf_bd 0).2
  have hI_min_pos : 0 < min (gaussIsoProfile m) (gaussIsoProfile M) :=
    lt_min (gaussIsoProfile_pos ⟨hm, lt_of_le_of_lt hm_le_M hM⟩)
      (gaussIsoProfile_pos ⟨lt_of_lt_of_le hm hm_le_M, hM⟩)
  set Imin := min (gaussIsoProfile m) (gaussIsoProfile M)
  have hI_ge : ∀ r x, Imin ≤ gaussIsoProfile (u r x) := fun r x ↦ by
    have hu := hub r x
    by_cases heq : m = M
    · have : u r x = m := le_antisymm (hu.2.trans_eq heq.symm) hu.1
      rw [this]; exact min_le_left _ _
    have hMm : 0 < M - m := sub_pos.mpr (lt_of_le_of_ne hm_le_M heq)
    have ht_mem : (u r x - m) / (M - m) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hu.1]) hMm.le,
       (div_le_one hMm).mpr (by linarith [hu.2])⟩
    have hc := gaussIsoProfile_strictConcaveOn.concaveOn.2
      ⟨hm.le, hm_le_M.trans hM.le⟩ ⟨hm.le.trans hm_le_M, hM.le⟩
      (by linarith [ht_mem.2] : 0 ≤ 1 - (u r x - m) / (M - m)) ht_mem.1 (by ring)
    have harg : (1 - (u r x - m) / (M - m)) • m + ((u r x - m) / (M - m)) • M = u r x := by
      simp only [smul_eq_mul]; field_simp [hMm.ne']; ring
    simp only [smul_eq_mul] at hc harg
    rw [harg] at hc
    nlinarith [min_le_left (gaussIsoProfile m) (gaussIsoProfile M),
      min_le_right (gaussIsoProfile m) (gaussIsoProfile M), ht_mem.1, ht_mem.2]
  have hJ_ge : ∀ r x, Imin ≤ J r x := fun r x ↦
    (Real.sqrt_sq (le_of_lt hI_min_pos)).symm.trans_le
      (Real.sqrt_le_sqrt ((pow_le_pow_left₀ hI_min_pos.le (hI_ge r x) 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))))
  have hJ_le : ∀ r, 0 ≤ r → ∀ x, J r x ≤ (Real.sqrt (2 * Real.pi))⁻¹ + C₁ := fun r hr x ↦ by
    have hux_sq : (ux r x) ^ 2 ≤ C₁ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (huxb r hr x) 2
    have hsq : ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 + C₁ ^ 2 ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ + C₁) ^ 2 := by
      nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _) (gaussIsoProfile_le_max _) 2)
      hux_sq).trans hsq
  have hu_dx : ∀ r x, HasDerivAt (u r) (ux r x) x := fun r x ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
      (F := fun y z ↦ f (c r * y + s r * z))
      (F' := fun y z ↦ c r * f' (c r * y + s r * z))
      (bound := fun _ ↦ |c r| * C₁) (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y ↦ (h_m r y hfm).aestronglyMeasurable)
      (h_i r x hfm hf_abs)
      (measurable_const.mul (h_m r x hf'm)).aestronglyMeasurable
      (ae_of_all _ fun _ _ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hf'_bd _) (abs_nonneg _))
      (integrable_const _)
      (ae_of_all _ fun z y _ ↦ ((hf_d _).comp y
        (((hasDerivAt_id y).const_mul _).add_const _)).congr_deriv
        (by dsimp only [id_eq]; ring))).2.congr_deriv (integral_const_mul _ _)
  have hux_dx : ∀ r x, HasDerivAt (ux r) (uxx r x) x := fun r x ↦
    (((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
      (F := fun y z ↦ f' (c r * y + s r * z))
      (F' := fun y z ↦ c r * f'' (c r * y + s r * z))
      (bound := fun _ ↦ |c r| * C₂) (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y ↦ (h_m r y hf'm).aestronglyMeasurable)
      (h_i r x hf'm hf'_bd)
      (measurable_const.mul (h_m r x hf''_m)).aestronglyMeasurable
      (ae_of_all _ fun _ _ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hf''_bd _) (abs_nonneg _))
      (integrable_const _)
      (ae_of_all _ fun z y _ ↦ ((hf'_d _).comp y
        (((hasDerivAt_id y).const_mul _).add_const _)).congr_deriv
        (by dsimp only [id_eq]; ring))).2.congr_deriv (integral_const_mul _ _)).const_mul
      (c r)).congr_deriv (by
        dsimp only [uxx, ouSemigroup, c]; rw [← mul_assoc, ← sq])
  have h_inv_bd : ∀ p ∈ Set.Icc m M, |stdGaussInvCDF p| ≤
      max |stdGaussInvCDF m| |stdGaussInvCDF M| := fun p hp ↦ by
    have hm_oo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm, lt_of_le_of_lt hm_le_M hM⟩
    have hM_oo : M ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hm hm_le_M, hM⟩
    have hp_oo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hm hp.1, lt_of_le_of_lt hp.2 hM⟩
    have h1 := strictMonoOn_stdGaussInvCDF.monotoneOn hm_oo hp_oo hp.1
    have h2 := strictMonoOn_stdGaussInvCDF.monotoneOn hp_oo hM_oo hp.2
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_trans (neg_le_neg (le_max_left (abs (stdGaussInvCDF m)) (abs (stdGaussInvCDF M))))
        ((neg_abs_le (stdGaussInvCDF m)).trans h1)
    · exact h2.trans ((le_abs_self (stdGaussInvCDF M)).trans
        (le_max_right (abs (stdGaussInvCDF m)) (abs (stdGaussInvCDF M))))
  set Kinv := max |stdGaussInvCDF m| |stdGaussInvCDF M|
  have hiz : Integrable (fun x : ℝ ↦ |x|) γ := by
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2 + 1) γ :=
      (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add (integrable_const 1)
    exact hsq.mono' continuous_abs.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]; nlinarith [sq_nonneg (|x| - 1), sq_abs x])
  have hum : ∀ r, Measurable (u r) := fun r ↦
    StronglyMeasurable.integral_prod_right (f := fun x z ↦ f (c r * x + s r * z))
      (hfm.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))).stronglyMeasurable |>.measurable
  have huxm : ∀ r, Measurable (ux r) := fun r ↦ measurable_const.mul
    (StronglyMeasurable.integral_prod_right (f := fun x z ↦ f' (c r * x + s r * z))
      (hf'm.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))).stronglyMeasurable |>.measurable)
  have huxxm : ∀ r, Measurable (uxx r) := fun r ↦ measurable_const.mul
    (StronglyMeasurable.integral_prod_right (f := fun x z ↦ f'' (c r * x + s r * z))
      (hf''_m.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))).stronglyMeasurable |>.measurable)
  have hJm : ∀ r, Measurable (J r) := fun r ↦
    Real.continuous_sqrt.measurable.comp
      (((measurable_gaussIsoProfile.comp (hum r)).pow_const 2).add
        ((huxm r).pow_const 2))
  have h_time_d : ∀ (φ φ' φ'' : ℝ → ℝ) (B₁ B₂ : ℝ),
      (∀ y, HasDerivAt φ (φ' y) y) → (∀ y, HasDerivAt φ' (φ'' y) y) → Measurable φ'' →
      (∀ y, |φ y| ≤ B₁) → (∀ y, |φ' y| ≤ B₁) → (∀ y, |φ'' y| ≤ B₂) →
      ∀ r, 0 < r → ∀ x,
      HasDerivAt (fun w ↦ ouSemigroup w φ x)
        (Real.exp (-2 * r) * ouSemigroup r φ'' x - x * (Real.exp (-r) * ouSemigroup r φ' x)) r :=
    fun φ φ' φ'' B₁ B₂ hφd hφ'd hφ''m hB0 hB1 hB2 r hr x ↦ by
      have hφm := (continuous_iff_continuousAt.mpr fun y ↦ (hφd y).continuousAt).measurable
      have hφ'm := (continuous_iff_continuousAt.mpr fun y ↦ (hφ'd y).continuousAt).measurable
      have hdt := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
        (F := fun w z ↦ φ (c w * x + s w * z))
        (F' := fun w z ↦ φ' (c w * x + s w * z) *
          (-c w * x + Real.exp (-2 * w) / s w * z))
        (bound := fun z ↦ max B₁ 0 * (|x| + Real.exp (-r) / s (r / 2) * |z|))
        (Metric.ball_mem_nhds r (by linarith : 0 < r / 2))
        (Eventually.of_forall fun w ↦ (h_m w x hφm).aestronglyMeasurable)
        (h_i r x hφm hB0)
        ((h_m r x hφ'm).mul (measurable_const.add
          (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun z w hw ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have hw_lo : r / 2 < w := by linarith [(abs_lt.mp hw).1]
          have hsw_pos : 0 < s w := Real.sqrt_pos.mpr (by
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * w < 0)])
          have hs_mono : s (r / 2) ≤ s w := Real.sqrt_le_sqrt (by
            linarith [Real.exp_le_exp.mpr (by linarith : -2 * w ≤ -2 * (r / 2))])
          have hcw_le : c w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h2w_le : Real.exp (-2 * w) ≤ Real.exp (-r) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ((hB1 _).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (abs_nonneg x) hcw_le
          · rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hsw_pos]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg z)
            exact div_le_div₀ (Real.exp_pos _).le h2w_le
              (Real.sqrt_pos.mpr (by
                linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * (r / 2) < 0)]))
              hs_mono)
        (((integrable_const |x|).add (hiz.const_mul _)).const_mul _)
        (ae_of_all _ fun z w hw ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have hw_lo : 0 < w := by linarith [(abs_lt.mp hw).1]
          have hsw_p : 0 < 1 - Real.exp (-2 * w) := by
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * w < 0)]
          have hc_d : HasDerivAt c (-c w) w :=
            ((hasDerivAt_neg w).exp).congr_deriv
              (by change Real.exp (-w) * (-1) = -Real.exp (-w); ring)
          have hs_d : HasDerivAt s (Real.exp (-2 * w) / s w) w := by
            have h1 : HasDerivAt (fun v ↦ 1 - Real.exp (-2 * v)) (2 * Real.exp (-2 * w)) w :=
              (((hasDerivAt_id w).const_mul (-2)).exp.const_sub 1).congr_deriv
                (by simp only [id_eq]; ring)
            exact (h1.sqrt hsw_p.ne').congr_deriv (by
              simp only [s]; field_simp [(Real.sqrt_pos.mpr hsw_p).ne'])
          exact (hφd _).comp w ((hc_d.mul_const x).add (hs_d.mul_const z)))
      have hsr_p : 0 < s r := Real.sqrt_pos.mpr (by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * r < 0)])
      have hibp := gaussian_stein_ibp (h := fun z ↦ φ' (c r * x + s r * z))
        (h' := fun z ↦ s r * φ'' (c r * x + s r * z)) (C := max B₁ 0) (C' := s r * max B₂ 0)
        (fun z ↦ ((hφ'd _).comp z
          (((hasDerivAt_id z).const_mul (s r)).const_add (c r * x))).congr_deriv
          (by dsimp only [id_eq]; ring))
        (measurable_const.mul (h_m r x hφ''m))
        (fun z ↦ (hB1 _).trans (le_max_left B₁ 0))
        (fun z ↦ by
          rw [abs_mul, abs_of_pos hsr_p]
          exact mul_le_mul_of_nonneg_left ((hB2 _).trans (le_max_left B₂ 0)) hsr_p.le)
      refine hdt.2.congr_deriv ?_
      have hzi : Integrable (fun z : ℝ ↦ z * φ' (c r * x + s r * z)) γ :=
        (hiz.const_mul (max B₁ 0)).mono'
          (measurable_id.mul (h_m r x hφ'm)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hB1 _).trans (le_max_left _ _)) (abs_nonneg z))
      rw [show (fun z ↦ φ' (c r * x + s r * z) * (-c r * x + Real.exp (-2 * r) / s r * z)) =
          fun z ↦ (-c r * x) * φ' (c r * x + s r * z) +
            (Real.exp (-2 * r) / s r) * (z * φ' (c r * x + s r * z)) from funext fun _ ↦ by ring,
        integral_add ((h_i r x hφ'm hB1).const_mul _) (hzi.const_mul _),
        integral_const_mul, integral_const_mul, hibp, integral_const_mul]
      dsimp only [ouSemigroup, c, s, γ]
      dsimp only [s] at hsr_p
      have h2r : -2 * r = -(r * 2) := by ring
      rw [h2r] at hsr_p ⊢
      field_simp [hsr_p.ne']
      ring
  let uxxx := fun r x ↦ (c r) ^ 2 * ((c r / s r) * ∫ z, f'' (c r * x + s r * z) * z ∂γ)
  have huxx_dx : ∀ r, 0 < r → ∀ x, HasDerivAt (uxx r) (uxxx r x) x := fun r hr x ↦
    ((hasDerivAt_ouSemigroup_bdd hr hf''_m hf''_bd x).1.const_mul ((c r) ^ 2))
  have huxxx_bd : ∀ r, 0 < r → ∀ x, |uxxx r x| ≤ C₂ / s r := fun r hr x ↦ by
    dsimp only [uxxx]
    have h1 := (hasDerivAt_ouSemigroup_bdd hr hf''_m hf''_bd x).2
    rw [max_eq_left hC2] at h1
    rw [abs_mul, abs_of_pos (sq_pos_of_pos (Real.exp_pos _))]
    have hc_le1 : c r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsr_p : 0 < s r := Real.sqrt_pos.mpr (by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * r < 0)])
    calc (c r) ^ 2 * |(c r / s r) * ∫ z, f'' (c r * x + s r * z) * z ∂γ|
        ≤ 1 * ((c r / s r) * C₂) :=
          mul_le_mul (pow_le_one₀ (Real.exp_pos _).le hc_le1) h1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * ((1 / s r) * C₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hc_le1 hsr_p.le) hC2) zero_le_one
      _ = C₂ / s r := by ring
  have huxxx_m : ∀ r, Measurable (uxxx r) := fun r ↦ by
    have hc0 : Measurable (Function.uncurry fun x z : ℝ ↦ f'' (c r * x + s r * z) * z) :=
      (hf''_m.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))).mul measurable_snd
    exact measurable_const.mul (measurable_const.mul
      hc0.stronglyMeasurable.integral_prod_right.measurable)
  let F : ℝ → ℝ := fun r ↦ ∫ x, J r x ∂γ
  have hanti : ∀ t₀ T : ℝ, 0 < t₀ → t₀ ≤ T → F T ≤ F t₀ := fun t₀ T ht₀ htT ↦ by
    have hux_dt : ∀ w, 0 < w → ∀ x, HasDerivAt (fun v ↦ ux v x)
        (uxxx w x - x * uxx w x - ux w x) w := fun w hw x ↦ by
      have hc_d : HasDerivAt c (-c w) w :=
        ((hasDerivAt_neg w).exp).congr_deriv (by change Real.exp (-w) * (-1) = -Real.exp (-w); ring)
      have hsr_p : 0 < s w := Real.sqrt_pos.mpr (by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * w < 0)])
      have hdt := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
        (F := fun v z ↦ f' (c v * x + s v * z))
        (F' := fun v z ↦ f'' (c v * x + s v * z) *
          (-c v * x + Real.exp (-2 * v) / s v * z))
        (bound := fun z ↦ C₂ * (|x| + Real.exp (-w) / s (w / 2) * |z|))
        (Metric.ball_mem_nhds w (by linarith : 0 < w / 2))
        (Eventually.of_forall fun v ↦ (h_m v x hf'm).aestronglyMeasurable)
        (h_i w x hf'm hf'_bd)
        ((h_m w x hf''_m).mul (measurable_const.add
          (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun z v hv ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hv
          have hv_lo : w / 2 < v := by linarith [(abs_lt.mp hv).1]
          have hsv_p : 0 < s v := Real.sqrt_pos.mpr (by
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * v < 0)])
          have hs_mono : s (w / 2) ≤ s v := Real.sqrt_le_sqrt (by
            linarith [Real.exp_le_exp.mpr (by linarith : -2 * v ≤ -2 * (w / 2))])
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul (hf''_bd _) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (abs_nonneg _) hC2
          · rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (abs_nonneg x) (Real.exp_le_one_iff.mpr (by linarith))
          · rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hsv_p]
            exact mul_le_mul_of_nonneg_right
              (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
                (Real.sqrt_pos.mpr (by
                  linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * (w / 2) < 0)]))
                hs_mono) (abs_nonneg z))
        (((integrable_const |x|).add (hiz.const_mul _)).const_mul C₂)
        (ae_of_all _ fun z v hv ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hv
          have hv_lo : 0 < v := by linarith [(abs_lt.mp hv).1]
          have hsv_p : 0 < 1 - Real.exp (-2 * v) := by
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * v < 0)]
          have hcv : HasDerivAt c (-c v) v :=
            ((hasDerivAt_neg v).exp).congr_deriv
              (by change Real.exp (-v) * (-1) = -Real.exp (-v); ring)
          have hsv : HasDerivAt s (Real.exp (-2 * v) / s v) v := by
            have h1 : HasDerivAt (fun t ↦ 1 - Real.exp (-2 * t)) (2 * Real.exp (-2 * v)) v :=
              (((hasDerivAt_id v).const_mul (-2)).exp.const_sub 1).congr_deriv
                (by simp only [id_eq]; ring)
            exact (h1.sqrt hsv_p.ne').congr_deriv (by
              simp only [s]; field_simp [(Real.sqrt_pos.mpr hsv_p).ne'])
          exact (hf'_d _).comp v ((hcv.mul_const x).add (hsv.mul_const z)))
      have hmul : HasDerivAt (c * fun n ↦ ∫ a, f' (c n * x + s n * a) ∂γ)
          (uxxx w x - x * uxx w x - ux w x) w := (hc_d.mul hdt.2).congr_deriv (by
        have hrew : (fun z ↦ f'' (c w * x + s w * z) *
              (-c w * x + Real.exp (-2 * w) / s w * z)) =
            fun z ↦ (-c w * x) * f'' (c w * x + s w * z) +
              (Real.exp (-2 * w) / s w) * (f'' (c w * x + s w * z) * z) :=
          funext fun _ ↦ by ring
        have hfz_int : Integrable (fun z : ℝ ↦ f'' (c w * x + s w * z) * z) γ :=
          (hiz.mul_const C₂).mono' ((h_m w x hf''_m).mul measurable_id).aestronglyMeasurable
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (hf''_bd _) (abs_nonneg z))
        rw [hrew, integral_add ((h_i w x hf''_m hf''_bd).const_mul _) (hfz_int.const_mul _),
          integral_const_mul, integral_const_mul]
        dsimp only [ux, uxx, uxxx, ouSemigroup, c, s, γ]
        have h2w : Real.exp (-2 * w) = Real.exp (-w) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [h2w]
        ring)
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hF_d : ∀ r ∈ Set.Ioo (t₀ / 2) (T + 1), HasDerivAt F
        (∫ x, (gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) * (uxx r x - x * ux r x) +
          ux r x * (uxxx r x - x * uxx r x - ux r x)) / J r x ∂γ) r := fun r hr ↦ by
      have hr_p : 0 < r := by linarith [hr.1]
      have hs_lo_p : 0 < s (r / 2) := Real.sqrt_pos.mpr (by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * (r / 2) < 0)])
      have hJ_dt_m : Measurable (fun x ↦
          (gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) * (uxx r x - x * ux r x) +
          ux r x * (uxxx r x - x * uxx r x - ux r x)) / J r x) := by
        have hIm : Measurable (fun x ↦ gaussIsoProfile (u r x)) :=
          measurable_gaussIsoProfile.comp (hum r)
        have hInvm : Measurable (fun x ↦ -stdGaussInvCDF (u r x)) :=
          measurable_stdGaussInvCDF.neg.comp (hum r)
        exact (((hIm.mul hInvm).mul ((huxxm r).sub (measurable_id.mul (huxm r)))).add
          ((huxm r).mul (((huxxx_m r).sub (measurable_id.mul (huxxm r))).sub (huxm r)))).div
          (hJm r)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
        (F := fun w x ↦ J w x)
        (F' := fun w x ↦
          (gaussIsoProfile (u w x) * (-stdGaussInvCDF (u w x)) * (uxx w x - x * ux w x) +
            ux w x * (uxxx w x - x * uxx w x - ux w x)) / J w x)
        (bound := fun x ↦
          ((Real.sqrt (2 * Real.pi))⁻¹ * Kinv * (C₂ + |x| * C₁) +
            C₁ * (C₂ / s (r / 2) + |x| * C₂ + C₁)) / Imin)
        (Metric.ball_mem_nhds r (by positivity : 0 < r / 2))
        (Eventually.of_forall fun w ↦ (hJm w).aestronglyMeasurable)
        ((integrable_const ((Real.sqrt (2 * Real.pi))⁻¹ + C₁)).mono'
          (hJm r).aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact hJ_le r hr_p.le x))
        hJ_dt_m.aestronglyMeasurable
        (ae_of_all _ fun x w hw ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have hw_lo : r / 2 < w := by linarith [(abs_lt.mp hw).1]
          have hw_p : 0 < w := by linarith
          have hs_mono : s (r / 2) ≤ s w := Real.sqrt_le_sqrt (by
            linarith [Real.exp_le_exp.mpr (by linarith : -2 * w ≤ -2 * (r / 2))])
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hI_min_pos (hJ_ge w x))]
          have hnum_le : |gaussIsoProfile (u w x) * (-stdGaussInvCDF (u w x)) *
                (uxx w x - x * ux w x) + ux w x * (uxxx w x - x * uxx w x - ux w x)| ≤
              (Real.sqrt (2 * Real.pi))⁻¹ * Kinv * (C₂ + |x| * C₁) +
                C₁ * (C₂ / s (r / 2) + |x| * C₂ + C₁) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_of_nonneg (gaussIsoProfile_nonneg _), abs_neg]
              exact mul_le_mul (mul_le_mul (gaussIsoProfile_le_max _)
                (h_inv_bd _ (hub w x)) (abs_nonneg _) (by positivity))
                ((abs_sub _ _).trans (add_le_add (huxxb w hw_p.le x) (by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huxb w hw_p.le x) (abs_nonneg x))))
                (abs_nonneg _) (by positivity)
            · rw [abs_mul]
              refine mul_le_mul (huxb w hw_p.le x) ?_ (abs_nonneg _) hC1
              refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_))
                (huxb w hw_p.le x))
              · exact (huxxx_bd w hw_p x).trans (div_le_div_of_nonneg_left hC2 hs_lo_p hs_mono)
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huxxb w hw_p.le x) (abs_nonneg x)
          have hB_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Kinv * (C₂ + |x| * C₁) +
              C₁ * (C₂ / s (r / 2) + |x| * C₂ + C₁) :=
            (abs_nonneg _).trans hnum_le
          exact (div_le_div_of_nonneg_right hnum_le
            (lt_of_lt_of_le hI_min_pos (hJ_ge w x)).le).trans
            (div_le_div_of_nonneg_left hB_nn hI_min_pos (hJ_ge w x)))
        ((((integrable_const C₂).add (hiz.mul_const C₁)).const_mul _).add
          (((integrable_const (C₂ / s (r / 2))).add (hiz.mul_const C₂)).add
            (integrable_const C₁) |>.const_mul C₁) |>.div_const Imin)
        (ae_of_all _ fun x w hw ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have hw_p : 0 < w := by linarith [(abs_lt.mp hw).1]
          have hu_oo : u w x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_lt_of_le hm (hub w x).1, lt_of_le_of_lt (hub w x).2 hM⟩
          have h1 := ((hasDerivAt_gaussIsoProfile hu_oo).comp w
            (h_time_d f f' f'' (max 1 C₁) C₂ hf_d hf'_d hf''_m
              (fun y ↦ (hf_abs y).trans (le_max_left _ _))
              (fun y ↦ (hf'_bd y).trans (le_max_right _ _)) hf''_bd w hw_p x)).pow 2
          have h2 := (hux_dt w hw_p x).pow 2
          have hne : (gaussIsoProfile (u w x)) ^ 2 + (ux w x) ^ 2 ≠ 0 := by
            have := gaussIsoProfile_pos hu_oo; positivity
          exact ((h1.add h2).sqrt hne).congr_deriv (by
            have hJp : 0 < J w x := lt_of_lt_of_le hI_min_pos (hJ_ge w x)
            simp only [J, u, ux, uxx, c, Function.comp_def, Pi.add_apply, Pi.pow_apply,
              Nat.cast_ofNat, Nat.reduceSub, pow_one] at hJp ⊢
            have h2w : Real.exp (-2 * w) = Real.exp (-w) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [h2w]
            field_simp [hJp.ne']))).2
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ T)
      (fun r hr ↦ (hF_d r ⟨by linarith [hr.1], by linarith [hr.2]⟩).continuousAt.continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact DifferentiableAt.differentiableWithinAt
          ((hF_d r ⟨by linarith [hr.1], by linarith [hr.2]⟩).differentiableAt))
      (fun r hr ↦ ?_) ⟨le_rfl, htT⟩ ⟨htT, le_rfl⟩ htT
    rw [interior_Icc] at hr
    have hr_p : 0 < r := by linarith [hr.1]
    rw [(hF_d r ⟨by linarith [hr.1], by linarith [hr.2]⟩).deriv]
    let N : ℝ → ℝ := fun x ↦
      gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) * ux r x + ux r x * uxx r x
    let N' : ℝ → ℝ := fun x ↦
      ((-stdGaussInvCDF (u r x)) ^ 2 - 1) * (ux r x) ^ 2 +
      gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) * uxx r x +
      (uxx r x) ^ 2 + ux r x * uxxx r x
    let J' : ℝ → ℝ := fun x ↦ N x / J r x
    let J'' : ℝ → ℝ := fun x ↦ (N' x * (J r x) ^ 2 - (N x) ^ 2) / (J r x) ^ 3
    have hJ'_d : ∀ x, HasDerivAt (J r) (J' x) x := fun x ↦ by
      have hu_oo : u r x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hm (hub r x).1, lt_of_le_of_lt (hub r x).2 hM⟩
      have h1 := ((hasDerivAt_gaussIsoProfile hu_oo).comp x (hu_dx r x)).pow 2
      have h2 := (hux_dx r x).pow 2
      have hne : (gaussIsoProfile (u r x)) ^ 2 + (ux r x) ^ 2 ≠ 0 := by
        have := gaussIsoProfile_pos hu_oo; positivity
      exact ((h1.add h2).sqrt hne).congr_deriv (by
        have hJp : 0 < J r x := lt_of_lt_of_le hI_min_pos (hJ_ge r x)
        simp only [J', N, J, Function.comp_def, Pi.add_apply, Pi.pow_apply,
          Nat.cast_ofNat, Nat.reduceSub, pow_one] at hJp ⊢
        field_simp [hJp.ne'])
    have hJ''_d : ∀ x, HasDerivAt J' (J'' x) x := fun x ↦ by
      have hu_oo : u r x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hm (hub r x).1, lt_of_le_of_lt (hub r x).2 hM⟩
      have hIp : HasDerivAt (fun y ↦ gaussIsoProfile (u r y))
          (-stdGaussInvCDF (u r x) * ux r x) x :=
        (hasDerivAt_gaussIsoProfile hu_oo).comp x (hu_dx r x)
      have hI'p : HasDerivAt (fun y ↦ -stdGaussInvCDF (u r y))
          ((-1 / gaussIsoProfile (u r x)) * ux r x) x :=
        (hasDerivAt_gaussIsoProfile_deriv hu_oo).comp x (hu_dx r x)
      have hNp : HasDerivAt N (N' x) x := by
        refine (((hIp.mul hI'p).mul (hux_dx r x)).add
          ((hux_dx r x).mul (huxx_dx r hr_p x))).congr_deriv ?_
        have hode := gaussIsoProfile_mul_secondDeriv hu_oo
        dsimp only [N']
        calc (-(stdGaussInvCDF (u r x)) * ux r x * -stdGaussInvCDF (u r x) +
                gaussIsoProfile (u r x) * (-1 / gaussIsoProfile (u r x) * ux r x)) * ux r x +
              gaussIsoProfile (u r x) * -stdGaussInvCDF (u r x) * uxx r x +
              (uxx r x * uxx r x + ux r x * uxxx r x)
            = ((-stdGaussInvCDF (u r x)) ^ 2 +
                gaussIsoProfile (u r x) * (-1 / gaussIsoProfile (u r x))) * (ux r x) ^ 2 +
              gaussIsoProfile (u r x) * -stdGaussInvCDF (u r x) * uxx r x +
              (uxx r x) ^ 2 + ux r x * uxxx r x := by ring
          _ = ((-stdGaussInvCDF (u r x)) ^ 2 - 1) * (ux r x) ^ 2 +
              gaussIsoProfile (u r x) * -stdGaussInvCDF (u r x) * uxx r x +
              (uxx r x) ^ 2 + ux r x * uxxx r x := by rw [hode]; ring
      have hJp_ne : J r x ≠ 0 := (lt_of_lt_of_le hI_min_pos (hJ_ge r x)).ne'
      exact (hNp.div (hJ'_d x) hJp_ne).congr_deriv (by
        dsimp only [J'', J']; field_simp [hJp_ne])
    have hIm : Measurable (fun x ↦ gaussIsoProfile (u r x)) :=
      measurable_gaussIsoProfile.comp (hum r)
    have hInvm : Measurable (fun x ↦ -stdGaussInvCDF (u r x)) :=
      measurable_stdGaussInvCDF.neg.comp (hum r)
    have hNm : Measurable N := ((hIm.mul hInvm).mul (huxm r)).add ((huxm r).mul (huxxm r))
    have hN'm : Measurable N' :=
      ((((hInvm.pow_const 2).sub measurable_const).mul ((huxm r).pow_const 2)).add
        ((hIm.mul hInvm).mul (huxxm r))).add ((huxxm r).pow_const 2) |>.add
        ((huxm r).mul (huxxx_m r))
    have hJ'_bd : ∀ x, |J' x| ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * Kinv * C₁ + C₁ * C₂) / Imin :=
      fun x ↦ by
        dsimp only [J', N]
        rw [abs_div, abs_of_pos (lt_of_lt_of_le hI_min_pos (hJ_ge r x))]
        refine div_le_div₀ (by positivity) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          hI_min_pos (hJ_ge r x)
        · rw [abs_mul, abs_mul, abs_of_nonneg (gaussIsoProfile_nonneg _), abs_neg]
          exact mul_le_mul (mul_le_mul (gaussIsoProfile_le_max _)
            (h_inv_bd _ (hub r x)) (abs_nonneg _) (by positivity))
            (huxb r hr_p.le x) (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul (huxb r hr_p.le x) (huxxb r hr_p.le x) (abs_nonneg _) hC1
    have hJ''_bd : ∃ B : ℝ, ∀ x, |J'' x| ≤ B := by
      let B1 : ℝ := (Kinv ^ 2 + 1) * C₁ ^ 2 + (Real.sqrt (2 * Real.pi))⁻¹ * Kinv * C₂ +
        C₂ ^ 2 + C₁ * (C₂ / s r)
      let B2 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ + C₁
      let B3 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Kinv * C₁ + C₁ * C₂
      refine ⟨(B1 * B2 ^ 2 + B3 ^ 2) / Imin ^ 3, fun x ↦ ?_⟩
      dsimp only [J'']
      have hJp : Imin ≤ J r x := hJ_ge r x
      have hJle : J r x ≤ B2 := hJ_le r hr_p.le x
      rw [abs_div, abs_of_pos (pow_pos (lt_of_lt_of_le hI_min_pos hJp) 3)]
      refine div_le_div₀ (by positivity) ?_ (pow_pos hI_min_pos 3)
        (pow_le_pow_left₀ hI_min_pos.le hJp 3)
      have hN_b : |N x| ≤ B3 := by
        dsimp only [N]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg (gaussIsoProfile_nonneg _), abs_neg]
          exact mul_le_mul (mul_le_mul (gaussIsoProfile_le_max _)
            (h_inv_bd _ (hub r x)) (abs_nonneg _) (by positivity))
            (huxb r hr_p.le x) (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul (huxb r hr_p.le x) (huxxb r hr_p.le x) (abs_nonneg _) hC1
      have hN'_b : |N' x| ≤ B1 := by
        dsimp only [N', B1]
        have hs1 : |(-stdGaussInvCDF (u r x)) ^ 2 - 1| ≤ Kinv ^ 2 + 1 := by
          refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
          rw [abs_of_nonneg (sq_nonneg _), neg_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h_inv_bd _ (hub r x)) 2
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
        · have hux_sq : (ux r x) ^ 2 ≤ C₁ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (huxb r hr_p.le x) 2
          rw [abs_mul, abs_of_nonneg (sq_nonneg (ux r x))]
          exact mul_le_mul hs1 hux_sq (sq_nonneg _) (add_nonneg (sq_nonneg _) zero_le_one)
        · rw [abs_mul, abs_mul, abs_of_nonneg (gaussIsoProfile_nonneg _), abs_neg]
          exact mul_le_mul (mul_le_mul (gaussIsoProfile_le_max _)
            (h_inv_bd _ (hub r x)) (abs_nonneg _) (by positivity))
            (huxxb r hr_p.le x) (abs_nonneg _) (by positivity)
        · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (huxxb r hr_p.le x) 2
        · rw [abs_mul]
          exact mul_le_mul (huxb r hr_p.le x) (huxxx_bd r hr_p x) (abs_nonneg _) hC1
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg (J r x))]
        exact mul_le_mul hN'_b (pow_le_pow_left₀ (Real.sqrt_nonneg _) hJle 2)
          (sq_nonneg _) (by dsimp only [B1]; positivity)
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hN_b 2
    obtain ⟨BJ'', hBJ''⟩ := hJ''_bd
    have hi_J'' : Integrable J'' γ :=
      (integrable_const (max BJ'' 0)).mono'
        (((hN'm.mul ((hJm r).pow_const 2)).sub (hNm.pow_const 2)).div
          ((hJm r).pow_const 3)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hBJ'' x).trans (le_max_left _ _))
    have hJ''_m : Measurable J'' :=
      (((hN'm.mul ((hJm r).pow_const 2)).sub (hNm.pow_const 2)).div
        ((hJm r).pow_const 3))
    have hi_xJ' : Integrable (fun x ↦ x * J' x) γ :=
      (hiz.mul_const (((Real.sqrt (2 * Real.pi))⁻¹ * Kinv * C₁ + C₁ * C₂) / Imin)).mono'
        (measurable_id.mul (hNm.div (hJm r))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hJ'_bd x) (abs_nonneg x))
    have hstein := gaussian_stein_ibp hJ''_d hJ''_m hJ'_bd hBJ''
    have hdt_int : Integrable (fun x ↦
        (gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) * (uxx r x - x * ux r x) +
          ux r x * (uxxx r x - x * uxx r x - ux r x)) / J r x) γ := by
      have hB : Integrable (fun x ↦
          ((Real.sqrt (2 * Real.pi))⁻¹ * Kinv * (C₂ + |x| * C₁) +
            C₁ * (C₂ / s r + |x| * C₂ + C₁)) / Imin) γ :=
        ((((integrable_const C₂).add (hiz.mul_const C₁)).const_mul _).add
          (((integrable_const (C₂ / s r)).add (hiz.mul_const C₂)).add
            (integrable_const C₁) |>.const_mul C₁) |>.div_const Imin)
      exact hB.mono' ((((hIm.mul hInvm).mul ((huxxm r).sub (measurable_id.mul (huxm r)))).add
          ((huxm r).mul (((huxxx_m r).sub (measurable_id.mul (huxxm r))).sub (huxm r)))).div
          (hJm r)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hI_min_pos (hJ_ge r x))]
        refine div_le_div₀ (by positivity) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          hI_min_pos (hJ_ge r x)
        · rw [abs_mul, abs_mul, abs_of_nonneg (gaussIsoProfile_nonneg _), abs_neg]
          exact mul_le_mul (mul_le_mul (gaussIsoProfile_le_max _)
            (h_inv_bd _ (hub r x)) (abs_nonneg _) (by positivity))
            ((abs_sub _ _).trans (add_le_add (huxxb r hr_p.le x) (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huxb r hr_p.le x) (abs_nonneg x))))
            (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          refine mul_le_mul (huxb r hr_p.le x) ((abs_sub _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add (huxxx_bd r hr_p x) (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huxxb r hr_p.le x) (abs_nonneg x))))
            (huxb r hr_p.le x))) (abs_nonneg _) hC1)
    have hdiff_eq : ∫ x, (gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) *
          (uxx r x - x * ux r x) +
        ux r x * (uxxx r x - x * uxx r x - ux r x)) / J r x ∂γ =
      ∫ x, ((gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) * (uxx r x - x * ux r x) +
          ux r x * (uxxx r x - x * uxx r x - ux r x)) / J r x - (J'' x - x * J' x)) ∂γ := by
      have hsub := integral_sub hdt_int (hi_J''.sub hi_xJ')
      dsimp only [Pi.sub_apply] at hsub
      rw [hsub, integral_sub hi_J'' hi_xJ', hstein, sub_self, sub_zero]
    rw [hdiff_eq]
    refine integral_nonpos fun x ↦ ?_
    have hJp : 0 < J r x := lt_of_lt_of_le hI_min_pos (hJ_ge r x)
    have hJsq : (J r x) ^ 2 = (gaussIsoProfile (u r x)) ^ 2 + (ux r x) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hbl : (gaussIsoProfile (u r x) * (-stdGaussInvCDF (u r x)) * (uxx r x - x * ux r x) +
          ux r x * (uxxx r x - x * uxx r x - ux r x)) / J r x - (J'' x - x * J' x) =
        -((gaussIsoProfile (u r x) * uxx r x -
            (-stdGaussInvCDF (u r x)) * (ux r x) ^ 2) ^ 2) / (J r x) ^ 3 := by
      dsimp only [J'', J', N', N]
      field_simp [hJp.ne']
      rw [hJsq]; ring
    rw [hbl]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (pow_pos hJp 3).le
  -- Pass t₀ → 0⁺ and T → ∞ by DCT
  have ht0_lim : Tendsto F (𝓝[>] 0)
      (𝓝 (∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + (f' x) ^ 2) ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹ + C₁)
      (Eventually.of_forall fun r ↦ (hJm r).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hJ_le r hr.le x)
      (integrable_const _) (ae_of_all _ fun x ↦ ?_)
    have hu0 : Tendsto (fun r ↦ u r x) (𝓝[>] 0) (𝓝 (f x)) := by
      have h := tendsto_integral_filter_of_dominated_convergence
        (μ := γ) (l := 𝓝[>] (0 : ℝ))
        (F := fun r z ↦ f (c r * x + s r * z)) (f := fun _ ↦ f x)
        (bound := fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun r ↦ (h_m r x hfm).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact hf_abs _)
        (integrable_const _) (ae_of_all _ fun z ↦ by
          have hcont : Continuous (fun r : ℝ ↦ f (c r * x + s r * z)) :=
            (continuous_iff_continuousAt.mpr fun y ↦ (hf_d y).continuousAt).comp
              ((Real.continuous_exp.comp continuous_neg |>.mul continuous_const).add
                ((Real.continuous_sqrt.comp (continuous_const.sub
                  (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
                  continuous_const))
          have hct : Tendsto (fun r : ℝ ↦ f (c r * x + s r * z)) (𝓝[>] 0)
              (𝓝 (f (c 0 * x + s 0 * z))) :=
            (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          simpa [c, s] using hct)
      simpa [u, ouSemigroup, c, s, neg_mul] using h
    have hux0 : Tendsto (fun r ↦ ux r x) (𝓝[>] 0) (𝓝 (f' x)) := by
      have hc0 : Tendsto c (𝓝[>] 0) (𝓝 1) := by
        have hc_cont : Continuous c := Real.continuous_exp.comp continuous_neg
        simpa [c] using (hc_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Tendsto (fun r ↦ ouSemigroup r f' x) (𝓝[>] 0) (𝓝 (f' x)) := by
        have h := tendsto_integral_filter_of_dominated_convergence
          (μ := γ) (l := 𝓝[>] (0 : ℝ))
          (F := fun r z ↦ f' (c r * x + s r * z)) (f := fun _ ↦ f' x)
          (bound := fun _ ↦ C₁)
          (Eventually.of_forall fun r ↦ (h_m r x hf'm).aestronglyMeasurable)
          (Eventually.of_forall fun r ↦ ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs]; exact hf'_bd _)
          (integrable_const _) (ae_of_all _ fun z ↦ by
            have hcont : Continuous (fun r : ℝ ↦ f' (c r * x + s r * z)) :=
              (continuous_iff_continuousAt.mpr fun y ↦ (hf'_d y).continuousAt).comp
                ((Real.continuous_exp.comp continuous_neg |>.mul continuous_const).add
                  ((Real.continuous_sqrt.comp (continuous_const.sub
                    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
                    continuous_const))
            have hct : Tendsto (fun r : ℝ ↦ f' (c r * x + s r * z)) (𝓝[>] 0)
                (𝓝 (f' (c 0 * x + s 0 * z))) :=
              (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            simpa [c, s] using hct)
        simpa [ouSemigroup, c, s, neg_mul] using h
      simpa [ux] using hc0.mul h0
    have hI0 : Tendsto (fun r ↦ gaussIsoProfile (u r x)) (𝓝[>] 0) (𝓝 (gaussIsoProfile (f x))) :=
      (hasDerivAt_gaussIsoProfile ⟨lt_of_lt_of_le hm (hf_bd x).1,
        lt_of_le_of_lt (hf_bd x).2 hM⟩).continuousAt.tendsto.comp hu0
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((hI0.pow 2).add (hux0.pow 2))
  have hT_lim : Tendsto F atTop (𝓝 (gaussIsoProfile (∫ x, f x ∂γ))) := by
    have hlim : Tendsto F atTop (𝓝 (∫ _x : ℝ, gaussIsoProfile (∫ y, f y ∂γ) ∂γ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹ + C₁)
        (Eventually.of_forall fun r ↦ (hJm r).aestronglyMeasurable)
        (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
            exact ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact hJ_le r hr x)
        (integrable_const _) (ae_of_all _ fun x ↦ ?_)
      have huT : Tendsto (fun r ↦ u r x) atTop (𝓝 (∫ y, f y ∂γ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (μ := γ) (l := atTop)
          (F := fun r z ↦ f (c r * x + s r * z)) (f := f)
          (bound := fun _ ↦ (1 : ℝ))
          (Eventually.of_forall fun r ↦ (h_m r x hfm).aestronglyMeasurable)
          (Eventually.of_forall fun r ↦ ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs]; exact hf_abs _)
          (integrable_const _) (ae_of_all _ fun z ↦ by
            have hcT : Tendsto (fun r ↦ c r * x) atTop (𝓝 0) := by
              simpa [c] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const x
            have hsT : Tendsto (fun r ↦ s r * z) atTop (𝓝 z) := by
              have h1 : Tendsto (fun r : ℝ ↦ Real.exp (-2 * r)) atTop (𝓝 0) :=
                Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
              have h1' : Tendsto (fun r : ℝ ↦ 1 - Real.exp (-2 * r)) atTop (𝓝 1) := by
                simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
              have hs1 : Tendsto s atTop (𝓝 1) := by
                simpa [Function.comp_def, s] using
                  (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp h1'
              simpa using hs1.mul_const z
            have hadd : Tendsto (fun r ↦ c r * x + s r * z) atTop (𝓝 z) := by
              simpa using hcT.add hsT
            exact (continuous_iff_continuousAt.mpr fun y ↦ (hf_d y).continuousAt).continuousAt
              (x := z) |>.tendsto.comp hadd)
      have huxT : Tendsto (fun r ↦ ux r x) atTop (𝓝 0) :=
        squeeze_zero_norm' (a := fun r ↦ Real.exp (-r) * C₁)
          (by
            filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r _
            rw [Real.norm_eq_abs]; dsimp only [ux]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 : |ouSemigroup r f' x| ≤ C₁ := abs_integral_le_integral_abs.trans
              ((integral_mono (h_i r x hf'm hf'_bd).abs (integrable_const C₁)
                fun _ ↦ hf'_bd _).trans_eq (by simp))
            exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
          (by simpa [Function.comp_def] using
            (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const C₁)
      have hf_int0 : Integrable f γ :=
        (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hf_abs y)
      have hmean_oo : ∫ y, f y ∂γ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hm ((by simp : m = ∫ _y : ℝ, m ∂γ).trans_le
            (integral_mono (integrable_const m) hf_int0 fun _ ↦ (hf_bd _).1)),
         lt_of_le_of_lt ((integral_mono hf_int0 (integrable_const M)
            fun _ ↦ (hf_bd _).2).trans_eq (by simp)) hM⟩
      have hIT := (hasDerivAt_gaussIsoProfile hmean_oo).continuousAt.tendsto.comp huT
      simpa [Function.comp_def, Real.sqrt_sq (gaussIsoProfile_nonneg _)] using
        Real.continuous_sqrt.continuousAt.tendsto.comp ((hIT.pow 2).add (huxT.pow 2))
    simpa [integral_const, probReal_univ] using hlim
  have hle_t0 : ∀ t₀ > 0, gaussIsoProfile (∫ x, f x ∂γ) ≤ F t₀ := fun t₀ ht₀ ↦
    le_of_tendsto hT_lim (by
      filter_upwards [Filter.eventually_ge_atTop t₀] with T hT using hanti t₀ T ht₀ hT)
  exact ge_of_tendsto ht0_lim (by
    filter_upwards [self_mem_nhdsWithin] with t₀ (ht₀ : 0 < t₀) using hle_t0 t₀ ht₀)

private lemma e_symm_zero' {k : ℕ} (a : ℝ) (w : Fin k → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm (a, w) 0 = a := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma e_symm_succ' {k : ℕ} (a : ℝ) (w : Fin k → ℝ) (i : Fin k) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm (a, w) i.succ = w i := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma bdd_int_g {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) : Integrable g μ :=
  (integrable_const (max B 0)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hB x).trans (le_max_left _ _))

/-- **Bobkov (1997) `d`-D Gaussian Functional Isoperimetric Inequality** (for `C²` `f` taking
values in `[m, M] ⊂ (0, 1)` with bounded coordinate first and second derivatives). -/
theorem bobkov_gaussian_functional_ineq_Ioo : ∀ (d : ℕ) {f : (Fin d → ℝ) → ℝ}
    {f' f'' : Fin d → (Fin d → ℝ) → ℝ},
    Measurable f →
    (∀ i x, HasDerivAt (fun y ↦ f (Function.update x i y)) (f' i x) (x i)) →
    (∀ i x, HasDerivAt (fun y ↦ f' i (Function.update x i y)) (f'' i x) (x i)) →
    (∀ i, Measurable (f' i)) → (∀ i, Measurable (f'' i)) →
    ∀ {m M C₁ C₂ : ℝ}, 0 < m → M < 1 →
    (∀ x, m ≤ f x ∧ f x ≤ M) → (∀ i x, |f' i x| ≤ C₁) → (∀ i x, |f'' i x| ≤ C₂) →
    gaussIsoProfile (∫ x, f x ∂(gaussianRealPi d)) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + ∑ i : Fin d, (f' i x) ^ 2)
        ∂(gaussianRealPi d)
  | 0, f, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    let x₀ : Fin 0 → ℝ := fun i ↦ i.elim0
    have hc : ∀ h : (Fin 0 → ℝ) → ℝ, ∫ x, h x ∂(gaussianRealPi 0) = h x₀ := fun h ↦ by
      rw [show h = fun _ ↦ h x₀ from funext fun x ↦ congrArg h (funext fun i ↦ i.elim0),
        integral_const]; simp
    rw [hc f, hc (fun x ↦ Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + _))]
    simp [Real.sqrt_sq (gaussIsoProfile_nonneg (f x₀))]
  | k + 1, f, f', f'', hfm, hfd, hf'd, hf'm, hf''m, m, M, C₁, C₂, hm, hM, hfb, hf'b, hf''b => by
    have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (hf'b 0 0)
    have hC2 : 0 ≤ C₂ := (abs_nonneg _).trans (hf''b 0 0)
    have hfa : ∀ x, |f x| ≤ 1 := fun x ↦ by
      rw [abs_of_pos (lt_of_lt_of_le hm (hfb x).1)]; linarith [(hfb x).2]
    let γ1 := gaussianReal 0 (1 : ℝ≥0)
    let γk := gaussianRealPi k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) 0).symm e
    let g : ℝ → ℝ := fun a ↦ ∫ w, f (e.symm (a, w)) ∂γk
    let g' : ℝ → ℝ := fun a ↦ ∫ w, f' 0 (e.symm (a, w)) ∂γk
    let g'' : ℝ → ℝ := fun a ↦ ∫ w, f'' 0 (e.symm (a, w)) ∂γk
    have hsm : ∀ a, Measurable (fun w : Fin k → ℝ ↦ e.symm (a, w)) := fun a ↦
      e.symm.measurable.comp ((measurable_const (a := a)).prodMk measurable_id)
    have hu0 : ∀ (a : ℝ) (w : Fin k → ℝ) (y : ℝ),
        Function.update (e.symm (a, w)) 0 y = e.symm (y, w) := fun a w y ↦ by
      apply e.injective; rw [e.apply_symm_apply]; apply Prod.ext
      · change Function.update (e.symm (a, w)) 0 y 0 = y; simp
      · funext r; change Function.update (e.symm (a, w)) 0 y r.succ = w r
        rw [Function.update_of_ne (Fin.succ_ne_zero r)]; exact e_symm_succ' a w r
    have hus : ∀ (a : ℝ) (w : Fin k → ℝ) (i : Fin k) (y : ℝ),
        Function.update (e.symm (a, w)) i.succ y = e.symm (a, Function.update w i y) :=
      fun a w i y ↦ by
        apply e.injective; rw [e.apply_symm_apply]; apply Prod.ext
        · change Function.update (e.symm (a, w)) i.succ y 0 = a
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; exact e_symm_zero' a w
        · funext r; change Function.update (e.symm (a, w)) i.succ y r.succ =
            Function.update w i y r
          by_cases hr : r = i
          · subst hr; simp
          · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hr), Function.update_of_ne hr]
            exact e_symm_succ' a w r
    have hg_bd : ∀ a, m ≤ g a ∧ g a ≤ M := fun a ↦
      ⟨(by simp : m = ∫ _w, m ∂γk).trans_le
          (integral_mono (integrable_const m) (bdd_int_g γk (hfm.comp (hsm a)) fun _ ↦ hfa _)
            fun _ ↦ (hfb _).1),
       (integral_mono (bdd_int_g γk (hfm.comp (hsm a)) fun _ ↦ hfa _) (integrable_const M)
          fun _ ↦ (hfb _).2).trans_eq (by simp)⟩
    have hg_d1 : ∀ (φ φ' : (Fin (k + 1) → ℝ) → ℝ) (B B' : ℝ),
        Measurable φ → Measurable φ' → (∀ x, |φ x| ≤ B) → (∀ x, |φ' x| ≤ B') →
        (∀ x, HasDerivAt (fun y ↦ φ (Function.update x 0 y)) (φ' x) (x 0)) →
        ∀ a, HasDerivAt (fun b ↦ ∫ w, φ (e.symm (b, w)) ∂γk)
          (∫ w, φ' (e.symm (a, w)) ∂γk) a := fun φ φ' B B' hφm hφ'm hB hB' hφd a ↦
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γk)
        (F := fun b w ↦ φ (e.symm (b, w))) (F' := fun b w ↦ φ' (e.symm (b, w)))
        (bound := fun _ ↦ max B' 0) (Metric.ball_mem_nhds a one_pos)
        (Eventually.of_forall fun b ↦ (hφm.comp (hsm b)).aestronglyMeasurable)
        (bdd_int_g γk (hφm.comp (hsm a)) fun _ ↦ hB _)
        (hφ'm.comp (hsm a)).aestronglyMeasurable
        (ae_of_all _ fun _ _ _ ↦ by
          rw [Real.norm_eq_abs]; exact (hB' _).trans (le_max_left _ _))
        (integrable_const _) (ae_of_all _ fun w b _ ↦ by
          have h := hφd (e.symm (b, w)); rw [e_symm_zero'] at h
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun b' ↦
            congrArg φ (hu0 b w b').symm))).2
    have hgb_fn : ∀ (φ : (Fin (k + 1) → ℝ) → ℝ) (B : ℝ),
        Measurable φ → (∀ x, |φ x| ≤ B) → ∀ a, |∫ w, φ (e.symm (a, w)) ∂γk| ≤ max B 0 :=
      fun φ B hφm hB a ↦ abs_integral_le_integral_abs.trans
        ((integral_mono (bdd_int_g γk (hφm.comp (hsm a)) fun _ ↦ hB _).abs
          (integrable_const (max B 0)) fun _ ↦ (hB _).trans (le_max_left _ _)).trans_eq (by simp))
    have hg''m : Measurable g'' :=
      (StronglyMeasurable.integral_prod_right (f := fun a w ↦ f'' 0 (e.symm (a, w)))
        ((hf''m 0).comp e.symm.measurable).stronglyMeasurable).measurable
    have h1d := bobkov_gaussian_functional_ineq_1d
      (hg_d1 f (f' 0) 1 C₁ hfm (hf'm 0) hfa (hf'b 0) (hfd 0))
      (hg_d1 (f' 0) (f'' 0) C₁ C₂ (hf'm 0) (hf''m 0) (hf'b 0) (hf''b 0) (hf'd 0))
      hg''m hm hM hg_bd (hgb_fn (f' 0) C₁ (hf'm 0) (hf'b 0))
      (hgb_fn (f'' 0) C₂ (hf''m 0) (hf''b 0))
    have hf_int : Integrable (fun q : ℝ × (Fin k → ℝ) ↦ f (e.symm q)) (γ1.prod γk) :=
      bdd_int_g (γ1.prod γk) (hfm.comp e.symm.measurable) fun _ ↦ hfa _
    have hmean_eq : ∫ x, f x ∂(gaussianRealPi (k + 1)) = ∫ a, g a ∂γ1 := by
      rw [gaussianRealPi, ← hmp.integral_comp' f, integral_prod _ hf_int]
    rw [hmean_eq]
    have hih : ∀ a, gaussIsoProfile (g a) ≤
        ∫ w, Real.sqrt ((gaussIsoProfile (f (e.symm (a, w)))) ^ 2 +
          ∑ i : Fin k, (f' i.succ (e.symm (a, w))) ^ 2) ∂γk := fun a ↦
      bobkov_gaussian_functional_ineq_Ioo k (f := fun w ↦ f (e.symm (a, w)))
        (f' := fun i w ↦ f' i.succ (e.symm (a, w)))
        (f'' := fun i w ↦ f'' i.succ (e.symm (a, w)))
        (hfm.comp (hsm a))
        (fun i w ↦ by
          have h := hfd i.succ (e.symm (a, w)); rw [e_symm_succ'] at h
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
            congrArg f (hus a w i y).symm))
        (fun i w ↦ by
          have h := hf'd i.succ (e.symm (a, w)); rw [e_symm_succ'] at h
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
            congrArg (f' i.succ) (hus a w i y).symm))
        (fun i ↦ (hf'm i.succ).comp (hsm a)) (fun i ↦ (hf''m i.succ).comp (hsm a))
        hm hM (fun _ ↦ hfb _) (fun i _ ↦ hf'b i.succ _) (fun i _ ↦ hf''b i.succ _)
    let Im : (Fin (k + 1) → ℝ) → ℝ := fun x ↦ gaussIsoProfile (f x)
    let U : (Fin (k + 1) → ℝ) → ℝ := fun x ↦
      Real.sqrt ((Im x) ^ 2 + ∑ i : Fin k, (f' i.succ x) ^ 2)
    have hIm_m : Measurable Im :=
      measurable_gaussIsoProfile.comp hfm
    have hU_m : Measurable U :=
      Real.continuous_sqrt.measurable.comp
        ((hIm_m.pow_const 2).add (Finset.measurable_sum Finset.univ fun i _ ↦
          (hf'm i.succ).pow_const 2))
    have hU_bd : ∀ x, |U x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ + Real.sqrt k * C₁ := fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsum_le : ∑ i : Fin k, (f' i.succ x) ^ 2 ≤ (k : ℝ) * C₁ ^ 2 := by
        calc ∑ i : Fin k, (f' i.succ x) ^ 2
            ≤ ∑ _i : Fin k, C₁ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf'b i.succ x) 2
          _ = (k : ℝ) * C₁ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsqk : (Real.sqrt k * C₁) ^ 2 = (k : ℝ) * C₁ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _) (gaussIsoProfile_le_max _) 2)
        hsum_le).trans (by
          nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity,
            show 0 ≤ Real.sqrt k * C₁ by positivity])
    have hV_m : Measurable (fun x ↦ Real.sqrt ((Im x) ^ 2 + ∑ i : Fin (k + 1), (f' i x) ^ 2)) :=
      Real.continuous_sqrt.measurable.comp
        ((hIm_m.pow_const 2).add (Finset.measurable_sum Finset.univ fun i _ ↦
          (hf'm i).pow_const 2))
    have hV_bd : ∀ x, |Real.sqrt ((Im x) ^ 2 + ∑ i : Fin (k + 1), (f' i x) ^ 2)| ≤
        (Real.sqrt (2 * Real.pi))⁻¹ + Real.sqrt (k + 1 : ℕ) * C₁ := fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsum_le : ∑ i : Fin (k + 1), (f' i x) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * C₁ ^ 2 := by
        calc ∑ i : Fin (k + 1), (f' i x) ^ 2
            ≤ ∑ _i : Fin (k + 1), C₁ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf'b i x) 2
          _ = ((k + 1 : ℕ) : ℝ) * C₁ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsqk : (Real.sqrt (k + 1 : ℕ) * C₁) ^ 2 = ((k + 1 : ℕ) : ℝ) * C₁ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _) (gaussIsoProfile_le_max _) 2)
        hsum_le).trans (by
          nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity,
            show 0 ≤ Real.sqrt (k + 1 : ℕ) * C₁ by positivity])
    have hpt : ∀ a, Real.sqrt ((gaussIsoProfile (g a)) ^ 2 + (g' a) ^ 2) ≤
        ∫ w, Real.sqrt ((Im (e.symm (a, w))) ^ 2 +
          ∑ i : Fin (k + 1), (f' i (e.symm (a, w))) ^ 2) ∂γk := fun a ↦ by
      have h1 : Real.sqrt ((gaussIsoProfile (g a)) ^ 2 + (g' a) ^ 2) ≤
          Real.sqrt ((∫ w, U (e.symm (a, w)) ∂γk) ^ 2 +
            (∫ w, f' 0 (e.symm (a, w)) ∂γk) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _) (hih a) 2)
          le_rfl)
      have hV_a_int : Integrable (fun w ↦
          Real.sqrt ((U (e.symm (a, w))) ^ 2 + (f' 0 (e.symm (a, w))) ^ 2)) γk := by
        refine (bdd_int_g γk (hV_m.comp (hsm a)) fun _ ↦ hV_bd _).congr (ae_of_all _ fun w ↦ ?_)
        dsimp only [U, Function.comp_def]
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
          Fin.sum_univ_succ]; congr 1; ring
      refine h1.trans ((minkowski_r2_integral γk
        (bdd_int_g γk (hU_m.comp (hsm a)) fun _ ↦ hU_bd _)
        (bdd_int_g γk ((hf'm 0).comp (hsm a)) fun _ ↦ hf'b 0 _) hV_a_int).trans_eq ?_)
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_def, U]
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
        Fin.sum_univ_succ]; congr 1; ring
    have hV_prod_int : Integrable (fun q : ℝ × (Fin k → ℝ) ↦
        Real.sqrt ((Im (e.symm q)) ^ 2 + ∑ i : Fin (k + 1), (f' i (e.symm q)) ^ 2))
        (γ1.prod γk) :=
      bdd_int_g (γ1.prod γk) (hV_m.comp e.symm.measurable) fun _ ↦ hV_bd _
    have hLHS_int : Integrable (fun a ↦
        Real.sqrt ((gaussIsoProfile (g a)) ^ 2 + (g' a) ^ 2)) γ1 := by
      have hgm : Measurable g :=
        (StronglyMeasurable.integral_prod_right (f := fun a w ↦ f (e.symm (a, w)))
          (hfm.comp e.symm.measurable).stronglyMeasurable).measurable
      have hg'm : Measurable g' :=
        (StronglyMeasurable.integral_prod_right (f := fun a w ↦ f' 0 (e.symm (a, w)))
          ((hf'm 0).comp e.symm.measurable).stronglyMeasurable).measurable
      have hIm_g : Measurable (fun a ↦ gaussIsoProfile (g a)) :=
        measurable_gaussIsoProfile.comp hgm
      exact bdd_int_g γ1 (Real.continuous_sqrt.measurable.comp
        ((hIm_g.pow_const 2).add (hg'm.pow_const 2))) (B := (Real.sqrt (2 * Real.pi))⁻¹ + C₁)
        fun a ↦ by
          have hgb0 : |g' a| ≤ C₁ := by
            simpa [max_eq_left hC1] using hgb_fn (f' 0) C₁ (hf'm 0) (hf'b 0) a
          have hsq0 : (g' a) ^ 2 ≤ C₁ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgb0 2
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          exact (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _)
            (gaussIsoProfile_le_max _) 2) hsq0).trans
            (by nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity])
    refine h1d.trans ((integral_mono hLHS_int hV_prod_int.integral_prod_left hpt).trans_eq ?_)
    rw [← integral_prod _ hV_prod_int, gaussianRealPi, ← hmp.integral_comp']

/-- **Bobkov (1997) `d`-D Gaussian Functional Isoperimetric Inequality** for all `d : ℕ` and all
`[0, 1]`-valued `f` with bounded coordinate first and second derivatives:
`I(∫ f ∂γ_d) ≤ ∫ √(I(f)² + ‖∇f‖₂²) ∂γ_d`.
Adapted from [bobkov1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bobkov1997
  "Theorem 1.1 (Gaussian functional isoperimetric inequality)" (relation := adapted)]
theorem bobkov_gaussian_functional_ineq (d : ℕ) {f : (Fin d → ℝ) → ℝ}
    {f' f'' : Fin d → (Fin d → ℝ) → ℝ} (hfm : Measurable f)
    (hfd : ∀ i x, HasDerivAt (fun y ↦ f (Function.update x i y)) (f' i x) (x i))
    (hf'd : ∀ i x, HasDerivAt (fun y ↦ f' i (Function.update x i y)) (f'' i x) (x i))
    (hf'm : ∀ i, Measurable (f' i)) (hf''m : ∀ i, Measurable (f'' i))
    {C₁ C₂ : ℝ} (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf'b : ∀ i x, |f' i x| ≤ C₁) (hf''b : ∀ i x, |f'' i x| ≤ C₂) :
    gaussIsoProfile (∫ x, f x ∂(gaussianRealPi d)) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + ∑ i : Fin d, (f' i x) ^ 2)
        ∂(gaussianRealPi d) := by
  by_cases hd0 : d = 0
  · subst hd0
    let x₀ : Fin 0 → ℝ := fun i ↦ i.elim0
    have hc : ∀ h : (Fin 0 → ℝ) → ℝ, ∫ x, h x ∂(gaussianRealPi 0) = h x₀ := fun h ↦ by
      rw [show h = fun _ ↦ h x₀ from funext fun x ↦ congrArg h (funext fun i ↦ i.elim0),
        integral_const]; simp
    rw [hc f, hc (fun x ↦ Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + _))]
    simp [Real.sqrt_sq (gaussIsoProfile_nonneg (f x₀))]
  have hdp : 0 < d := Nat.pos_of_ne_zero hd0
  have hC1' : 0 ≤ C₁ := (abs_nonneg _).trans (hf'b ⟨0, hdp⟩ 0)
  have hC2' : 0 ≤ C₂ := (abs_nonneg _).trans (hf''b ⟨0, hdp⟩ 0)
  have hstep : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4),
      gaussIsoProfile ((1 - 2 * ε) * ∫ x, f x ∂(gaussianRealPi d) + ε) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile ((1 - 2 * ε) * f x + ε)) ^ 2 +
        (1 - 2 * ε) ^ 2 * ∑ i : Fin d, (f' i x) ^ 2) ∂(gaussianRealPi d) := fun ε hε ↦ by
    have hs : 0 < 1 - 2 * ε := by linarith [hε.2]
    have hs1 : 1 - 2 * ε ≤ 1 := by linarith [hε.1]
    have hf_int : Integrable f (gaussianRealPi d) :=
      bdd_int_g (gaussianRealPi d) hfm fun x ↦ by
        rw [abs_of_nonneg (hfb x).1]; exact (hfb x).2
    have h1 := bobkov_gaussian_functional_ineq_Ioo d
      (f := fun x ↦ (1 - 2 * ε) * f x + ε)
      (f' := fun i x ↦ (1 - 2 * ε) * f' i x)
      (f'' := fun i x ↦ (1 - 2 * ε) * f'' i x)
      ((hfm.const_mul _).add measurable_const)
      (fun i x ↦ ((hfd i x).const_mul (1 - 2 * ε)).add_const ε)
      (fun i x ↦ (hf'd i x).const_mul (1 - 2 * ε))
      (fun i ↦ (hf'm i).const_mul _) (fun i ↦ (hf''m i).const_mul _)
      (m := ε) (M := 1 - ε) (C₁ := C₁) (C₂ := C₂)
      hε.1 (by linarith [hε.1])
      (fun x ↦ ⟨by nlinarith [(hfb x).1], by nlinarith [(hfb x).2]⟩)
      (fun i x ↦ by
        rw [abs_mul, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left (hf'b i x) hs.le).trans
          (mul_le_of_le_one_left hC1' hs1))
      (fun i x ↦ by
        rw [abs_mul, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left (hf''b i x) hs.le).trans
          (mul_le_of_le_one_left hC2' hs1))
    rw [integral_add (hf_int.const_mul _) (integrable_const ε),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h1
    refine h1.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only; congr 2; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmean : ∫ x, f x ∂(gaussianRealPi d) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun x ↦ (hfb x).1,
     (integral_mono (bdd_int_g _ hfm fun x ↦ by rw [abs_of_nonneg (hfb x).1]; exact (hfb x).2)
       (integrable_const 1) fun x ↦ (hfb x).2).trans_eq (by simp)⟩
  set μf := ∫ x, f x ∂(gaussianRealPi d)
  have hL : Tendsto (fun ε : ℝ ↦ gaussIsoProfile ((1 - 2 * ε) * μf + ε))
      (𝓝[>] 0) (𝓝 (gaussIsoProfile μf)) := by
    have ht : Tendsto (fun ε : ℝ ↦ (1 - 2 * ε) * μf + ε) (𝓝[>] 0) (𝓝 μf) := by
      have hc : Continuous (fun ε : ℝ ↦ (1 - 2 * ε) * μf + ε) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (continuous_gaussIsoProfile.continuousAt (x := μf)).tendsto.comp ht
  have hR : Tendsto (fun ε : ℝ ↦ ∫ x, Real.sqrt ((gaussIsoProfile ((1 - 2 * ε) * f x + ε)) ^ 2 +
        (1 - 2 * ε) ^ 2 * ∑ i : Fin d, (f' i x) ^ 2) ∂(gaussianRealPi d))
      (𝓝[>] 0) (𝓝 (∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 +
        ∑ i : Fin d, (f' i x) ^ 2) ∂(gaussianRealPi d))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹ + Real.sqrt d * C₁)
      (Eventually.of_forall fun ε ↦
        (Real.continuous_sqrt.measurable.comp
          (((measurable_gaussIsoProfile.comp
            ((hfm.const_mul _).add measurable_const)).pow_const 2).add
            (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
              (hf'm i).pow_const 2)))).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
        exact ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hs : 0 ≤ 1 - 2 * ε := by linarith [hε.2]
          have hs1 : (1 - 2 * ε) ^ 2 ≤ 1 := pow_le_one₀ hs (by linarith [hε.1])
          have hsum_le : ∑ i : Fin d, (f' i x) ^ 2 ≤ (d : ℝ) * C₁ ^ 2 := by
            calc ∑ i : Fin d, (f' i x) ^ 2
                ≤ ∑ _i : Fin d, C₁ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf'b i x) 2
              _ = (d : ℝ) * C₁ ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsq1 : (gaussIsoProfile ((1 - 2 * ε) * f x + ε)) ^ 2 +
              (1 - 2 * ε) ^ 2 * ∑ i : Fin d, (f' i x) ^ 2 ≤
              ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 + (d : ℝ) * C₁ ^ 2 :=
            add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _) (gaussIsoProfile_le_max _) 2)
              ((mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hs1).trans hsum_le)
          have hsqd : (Real.sqrt d * C₁) ^ 2 = (d : ℝ) * C₁ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          exact (Real.sqrt_le_sqrt hsq1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by
            nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity,
              show 0 ≤ Real.sqrt d * C₁ by positivity]⟩))
      (integrable_const _) (ae_of_all _ fun x ↦ ?_)
    have hI : Tendsto (fun ε : ℝ ↦ gaussIsoProfile ((1 - 2 * ε) * f x + ε))
        (𝓝[>] 0) (𝓝 (gaussIsoProfile (f x))) := by
      have hc : Continuous (fun ε : ℝ ↦ (1 - 2 * ε) * f x + ε) := by fun_prop
      have hct : Tendsto (fun ε : ℝ ↦ (1 - 2 * ε) * f x + ε) (𝓝[>] 0) (𝓝 (f x)) := by
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact (continuous_gaussIsoProfile.continuousAt (x := f x)).tendsto.comp hct
    have hc : Tendsto (fun ε : ℝ ↦ (1 - 2 * ε) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun ε : ℝ ↦ (1 - 2 * ε) ^ 2) := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsum_t : Tendsto (fun ε : ℝ ↦
        (gaussIsoProfile ((1 - 2 * ε) * f x + ε)) ^ 2 +
        (1 - 2 * ε) ^ 2 * ∑ i : Fin d, (f' i x) ^ 2) (𝓝[>] 0)
        (𝓝 ((gaussIsoProfile (f x)) ^ 2 + ∑ i : Fin d, (f' i x) ^ 2)) := by
      simpa using (hI.pow 2).add (hc.mul_const (∑ i : Fin d, (f' i x) ^ 2))
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hsum_t
  exact le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε using hstep ε hε)

/-- **Exact Gaussian CDF equality witness for Bobkov's inequality** in dimension `d ≥ 1`:
for `f(x) = Φ(a * x₀ + c)`, both sides equal `φ(c / √(1 + a²))`. -/
theorem bobkov_gaussian_cdf_linear_eq {d : ℕ} (hd : 0 < d) (a c : ℝ) :
    let f : (Fin d → ℝ) → ℝ := fun x ↦ stdGaussCDF (a * x ⟨0, hd⟩ + c)
    let f' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
      if i = ⟨0, hd⟩ then a * stdGaussPDF (a * x ⟨0, hd⟩ + c) else 0
    gaussIsoProfile (∫ x, f x ∂(gaussianRealPi d)) =
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + ∑ i : Fin d, (f' i x) ^ 2)
        ∂(gaussianRealPi d) := by
  intro f f'
  have h1d_pdf : ∀ t : ℝ, ∫ z : ℝ, stdGaussPDF (a * z + t) ∂(gaussianReal 0 1) =
      (Real.sqrt (1 + a ^ 2))⁻¹ * stdGaussPDF (t / Real.sqrt (1 + a ^ 2)) := fun t ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hrew : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • stdGaussPDF (a * z + t)) =
        fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / (2 * (1 + a ^ 2)))) *
            Real.exp (-((1 + a ^ 2) / 2) * (z + a * t / (1 + a ^ 2)) ^ 2)) := funext fun z ↦ by
      rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      change stdGaussPDF z * stdGaussPDF (a * z + t) = _
      rw [stdGaussPDF_eq, stdGaussPDF_eq]
      have hpos : 0 < 1 + a ^ 2 := by positivity
      have hexp : -z ^ 2 / 2 + -(a * z + t) ^ 2 / 2 =
          -(t ^ 2 / (2 * (1 + a ^ 2))) + -((1 + a ^ 2) / 2) * (z + a * t / (1 + a ^ 2)) ^ 2 := by
        field_simp [hpos.ne']; ring
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a * z + t) ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-z ^ 2 / 2 + -(a * z + t) ^ 2 / 2)) := by rw [Real.exp_add]; ring
        _ = _ := by rw [hexp, Real.exp_add]; ring
    rw [hrew, integral_const_mul, integral_const_mul]
    rw [MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Real.exp (-((1 + a ^ 2) / 2) * u ^ 2)) (a * t / (1 + a ^ 2))]
    rw [integral_gaussian ((1 + a ^ 2) / 2), stdGaussPDF_eq]
    have hpos : 0 < 1 + a ^ 2 := by positivity
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsqrt : Real.sqrt (Real.pi / ((1 + a ^ 2) / 2)) =
        Real.sqrt (2 * Real.pi) / Real.sqrt (1 + a ^ 2) := by
      rw [show Real.pi / ((1 + a ^ 2) / 2) = 2 * Real.pi / (1 + a ^ 2) by field_simp [hpos.ne'],
        Real.sqrt_div hpi.le]
    rw [hsqrt, show -(t / Real.sqrt (1 + a ^ 2)) ^ 2 / 2 = -(t ^ 2 / (2 * (1 + a ^ 2))) by
      rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']]
    field_simp [(Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr hpos).ne']
  have h1d_cdf : ∫ z : ℝ, stdGaussCDF (a * z + c) ∂(gaussianReal 0 1) =
      stdGaussCDF (c / Real.sqrt (1 + a ^ 2)) := by
    let ψ : ℝ → ℝ := fun t ↦ ∫ z : ℝ, stdGaussCDF (a * z + t) ∂(gaussianReal 0 1)
    let η : ℝ → ℝ := fun t ↦ stdGaussCDF (t / Real.sqrt (1 + a ^ 2))
    have hψ_d : ∀ t, HasDerivAt ψ
        ((Real.sqrt (1 + a ^ 2))⁻¹ * stdGaussPDF (t / Real.sqrt (1 + a ^ 2))) t := fun t ↦ by
      have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
        (F := fun s z ↦ stdGaussCDF (a * z + s))
        (F' := fun s z ↦ stdGaussPDF (a * z + s))
        (bound := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹)
        (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s ↦ (continuous_stdGaussCDF.measurable.comp
          (measurable_const.mul measurable_id |>.add measurable_const)).aestronglyMeasurable)
        (bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
          (measurable_const.mul measurable_id |>.add measurable_const)) fun _ ↦ by
            rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le)
        (continuous_stdGaussPDF.measurable.comp
          (measurable_const.mul measurable_id |>.add measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun _ _ _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (stdGaussPDF_pos _)]; exact stdGaussPDF_le_max _)
        (integrable_const _)
        (ae_of_all _ fun z s _ ↦ ((hasDerivAt_stdGaussCDF _).comp s
          ((hasDerivAt_id s).const_add (a * z))).congr_deriv (by dsimp only [id_eq]; ring))).2
      exact h.congr_deriv (h1d_pdf t)
    have hη_d : ∀ t, HasDerivAt η
        ((Real.sqrt (1 + a ^ 2))⁻¹ * stdGaussPDF (t / Real.sqrt (1 + a ^ 2))) t := fun t ↦
      ((hasDerivAt_stdGaussCDF _).comp t ((hasDerivAt_id t).div_const _)).congr_deriv
        (by dsimp only [id_eq]; ring)
    have hconst : ∀ t, ψ t - η t = ψ 0 - η 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ ((hψ_d s).sub (hη_d s)).differentiableAt)
        (fun s ↦ by rw [((hψ_d s).sub (hη_d s)).deriv, sub_self]) t 0
    have hψ0 : ψ 0 = 1 / 2 := by
      have heven : ∫ z : ℝ, stdGaussCDF (a * (-z)) ∂(gaussianReal 0 1) =
          ∫ z : ℝ, stdGaussCDF (a * z) ∂(gaussianReal 0 1) := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ ↦ gaussianPDF_lt_top),
          integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
        have hneg := integral_neg_eq_self (μ := volume)
          (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • stdGaussCDF (a * z))
        simpa [gaussianPDF, stdGaussPDF, gaussianPDFReal_def, neg_sq] using hneg
      have hsum : ψ 0 + ψ 0 = 1 := by
        have hi1 : Integrable (fun z : ℝ ↦ stdGaussCDF (a * z)) (gaussianReal 0 1) :=
          bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul measurable_id)) fun _ ↦ by
            rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le
        have hi2 : Integrable (fun z : ℝ ↦ stdGaussCDF (a * (-z))) (gaussianReal 0 1) :=
          bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul measurable_id.neg)) fun _ ↦ by
            rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le
        have h1 : ψ 0 = ∫ z : ℝ, stdGaussCDF (a * (-z)) ∂(gaussianReal 0 1) := by
          simpa [ψ] using heven.symm
        calc ψ 0 + ψ 0
            = (∫ z : ℝ, stdGaussCDF (a * z) ∂(gaussianReal 0 1)) +
              (∫ z : ℝ, stdGaussCDF (a * (-z)) ∂(gaussianReal 0 1)) := by
              conv_lhs => rhs; rw [h1]
              simp [ψ]
          _ = ∫ z : ℝ, (stdGaussCDF (a * z) + stdGaussCDF (a * (-z))) ∂(gaussianReal 0 1) :=
              (integral_add hi1 hi2).symm
          _ = ∫ _z : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) :=
              integral_congr_ae (ae_of_all _ fun z ↦ by
                dsimp only; rw [mul_neg, stdGaussCDF_neg]; ring)
          _ = 1 := by simp
      linarith
    have hη0 : η 0 = 1 / 2 := by simp [η, stdGaussCDF_zero]
    linarith [hconst c]
  have hproj : ∀ (g : ℝ → ℝ), Measurable g → (∀ z, |g z| ≤ 1) →
      ∫ x, g (x ⟨0, hd⟩) ∂(gaussianRealPi d) = ∫ z : ℝ, g z ∂(gaussianReal 0 1) :=
    fun g hgm hgb ↦ by
    cases d with
    | zero => omega
    | succ k =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) 0).symm e
      have hrew : ∀ (q : ℝ × (Fin k → ℝ)), g (e.symm q 0) = g q.1 := fun q ↦ by
        rw [show q = (q.1, q.2) from rfl, e_symm_zero']
      have hf_eq : (fun x : Fin (k + 1) → ℝ ↦ g (x ⟨0, hd⟩)) = fun x ↦ g (x 0) := rfl
      rw [hf_eq, gaussianRealPi, ← hmp.integral_comp' (fun x ↦ g (x 0))]
      have heq_f : (fun q : ℝ × (Fin k → ℝ) ↦ g (e.symm q 0)) = fun q ↦ g q.1 := funext hrew
      have hgi : Integrable (fun q : ℝ × (Fin k → ℝ) ↦ g q.1)
          ((gaussianReal 0 1).prod (gaussianRealPi k)) :=
        (bdd_int_g (gaussianReal 0 1) hgm (B := 1) hgb).comp_fst _
      rw [heq_f, integral_prod _ hgi]
      simp only [integral_const, probReal_univ, one_smul]
  rw [show f = fun x ↦ stdGaussCDF (a * x ⟨0, hd⟩ + c) from rfl,
    hproj (fun z ↦ stdGaussCDF (a * z + c))
      (continuous_stdGaussCDF.measurable.comp
        ((measurable_const.mul measurable_id).add measurable_const))
      (fun _ ↦ by rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le),
    h1d_cdf, gaussIsoProfile_CDF]
  have hrhs_eq : (fun x ↦ Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + ∑ i : Fin d, (f' i x) ^ 2)) =
      fun x ↦ Real.sqrt (1 + a ^ 2) * stdGaussPDF (a * x ⟨0, hd⟩ + c) := funext fun x ↦ by
    dsimp only [f, f']; rw [gaussIsoProfile_CDF]
    have hsum : ∑ i : Fin d, (if i = ⟨0, hd⟩ then a * stdGaussPDF (a * x ⟨0, hd⟩ + c) else 0) ^ 2 =
        a ^ 2 * (stdGaussPDF (a * x ⟨0, hd⟩ + c)) ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [mul_pow]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, show (stdGaussPDF (a * x ⟨0, hd⟩ + c)) ^ 2 +
        a ^ 2 * (stdGaussPDF (a * x ⟨0, hd⟩ + c)) ^ 2 =
        (1 + a ^ 2) * (stdGaussPDF (a * x ⟨0, hd⟩ + c)) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (stdGaussPDF_nonneg _)]
  rw [hrhs_eq, integral_const_mul,
    hproj (fun z ↦ stdGaussPDF (a * z + c))
      (continuous_stdGaussPDF.measurable.comp
        ((measurable_const.mul measurable_id).add measurable_const))
      (fun _ ↦ by
        rw [abs_of_pos (stdGaussPDF_pos _)]
        refine (stdGaussPDF_le_max _).trans (inv_le_one_of_one_le₀ ?_)
        exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])),
    h1d_pdf c, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-! ### 4. Borell–Sudakov–Tsirelson Classical Gaussian Isoperimetric Inequality -/

private lemma continuous_of_euclLip {d : ℕ} {f : (Fin d → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, |f x - f y| ≤ L * euclDist x y) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (L * Real.sqrt (max d 1)), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]; refine (hlip y x).trans_lt ?_
    have hd : euclDist y x ≤ Real.sqrt (max d 1) * dist y x := by
      unfold euclDist
      calc Real.sqrt (∑ i : Fin d, (y i - x i) ^ 2)
          ≤ Real.sqrt (∑ _i : Fin d, (dist y x) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
                ((dist_le_pi_dist y x i).trans_eq' (Real.dist_eq _ _).symm) 2)
        _ = Real.sqrt (d : ℝ) * dist y x := by
            simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg]
        _ ≤ Real.sqrt (max (d : ℝ) 1) * dist y x :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_max_left _ _)) dist_nonneg
    calc L * euclDist y x ≤ L * (Real.sqrt (max d 1) * dist y x) :=
          mul_le_mul_of_nonneg_left hd hL.le
      _ < L * (Real.sqrt (max d 1) * (ε / (L * Real.sqrt (max d 1)))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy (by positivity)) hL
      _ = ε := by field_simp [hL.ne', (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma hasDerivAt_ouSemigroup_deriv_bdd {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} {B : ℝ}
    (hφm : Measurable φ) (hB : ∀ y, |φ y| ≤ B) (x : ℝ) :
    let c := Real.exp (-r)
    let s := Real.sqrt (1 - Real.exp (-2 * r))
    HasDerivAt (fun y ↦ (c / s) * ∫ z, φ (c * y + s * z) * z ∂(gaussianReal 0 1))
      ((c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)) x ∧
    |(c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)| ≤
      2 * (c / s) ^ 2 * max B 0 := by
  intro c s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * r < 0)])
  have hc_pos : 0 < c := Real.exp_pos _
  have hBm : 0 ≤ max B 0 := le_max_right _ _
  have hB' : ∀ y, |φ y| ≤ max B 0 := fun y ↦ (hB y).trans (le_max_left _ _)
  have hchg : ∀ y : ℝ, ∫ z, φ (c * y + s * z) * z ∂(gaussianReal 0 1) =
      (1 / s) * ∫ w : ℝ, φ w * ((w - c * y) / s * stdGaussPDF ((w - c * y) / s)) := fun y ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have h1 : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • (φ (c * y + s * z) * z)) =
        fun z ↦ φ (c * y + s * z) * (z * stdGaussPDF z) := funext fun z ↦ by
      rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      change stdGaussPDF z * (φ (c * y + s * z) * z) = _; ring
    rw [h1]
    have hsc : ∫ z : ℝ, φ (c * y + s * z) * (z * stdGaussPDF z) =
        s⁻¹ * ∫ w : ℝ, φ (c * y + w) * (w / s * stdGaussPDF (w / s)) := by
      have h := Measure.integral_comp_mul_left
        (fun w : ℝ ↦ φ (c * y + w) * (w / s * stdGaussPDF (w / s))) s
      rw [abs_inv, abs_of_pos hs_pos, smul_eq_mul] at h
      simpa [mul_div_cancel_left₀ _ hs_pos.ne'] using h
    have htr2 : ∫ w : ℝ, φ (c * y + w) * (w / s * stdGaussPDF (w / s)) =
        ∫ w : ℝ, φ w * ((w - c * y) / s * stdGaussPDF ((w - c * y) / s)) := by
      simpa [add_sub_cancel_left] using MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun w : ℝ ↦ φ w * ((w - c * y) / s * stdGaussPDF ((w - c * y) / s))) (c * y)
    rw [hsc, htr2, one_div]
  have hpdf_d : ∀ w y : ℝ, HasDerivAt
      (fun u : ℝ ↦ φ w * ((w - c * u) / s * stdGaussPDF ((w - c * u) / s)))
      ((c / s) * (φ w * (((w - c * y) / s) ^ 2 - 1) * stdGaussPDF ((w - c * y) / s))) y :=
    fun w y ↦ by
      have hinner : HasDerivAt (fun u : ℝ ↦ (w - c * u) / s) (-c / s) y :=
        ((((hasDerivAt_const y w).sub ((hasDerivAt_id y).const_mul c)).div_const s)).congr_deriv
          (by ring)
      have h1 : HasDerivAt (fun u : ℝ ↦ u * stdGaussPDF u)
          ((1 - ((w - c * y) / s) ^ 2) * stdGaussPDF ((w - c * y) / s)) ((w - c * y) / s) :=
        ((hasDerivAt_id _).mul (hasDerivAt_stdGaussPDF _)).congr_deriv (by ring)
      have hcomp := (h1.comp y hinner).const_mul (φ w)
      exact hcomp.congr_deriv (by
        have hr : φ w * ((1 - ((w - c * y) / s) ^ 2) * stdGaussPDF ((w - c * y) / s) * (-c / s)) =
            (c / s) * (φ w * (((w - c * y) / s) ^ 2 - 1) * stdGaussPDF ((w - c * y) / s)) := by
          ring
        exact hr)
  have hdom : ∀ y ∈ Metric.ball x (s / c), ∀ w : ℝ,
      ‖(c / s) * (φ w * (((w - c * y) / s) ^ 2 - 1) * stdGaussPDF ((w - c * y) / s))‖ ≤
      (c / s) * max B 0 * (((|w - c * x| / s + 1) ^ 2 + 1) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(max (|w - c * x| / s - 1) 0) ^ 2 / 2))) :=
    fun y hy w ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hd_le : |((w - c * y) / s) - ((w - c * x) / s)| ≤ 1 := by
        rw [show (w - c * y) / s - (w - c * x) / s = c * (x - y) / s by ring,
          abs_div, abs_mul, abs_of_pos hc_pos, abs_of_pos hs_pos,
          abs_sub_comm x y, div_le_one hs_pos]
        exact ((lt_div_iff₀' hc_pos).mp hy).le
      have h1 : |(w - c * y) / s| ≤ |w - c * x| / s + 1 := by
        have htri := abs_add_le ((w - c * x) / s) ((w - c * y) / s - (w - c * x) / s)
        have hcancel : (w - c * x) / s + ((w - c * y) / s - (w - c * x) / s) = (w - c * y) / s := by
          ring
        have hnx : |(w - c * x) / s| = |w - c * x| / s := by rw [abs_div, abs_of_pos hs_pos]
        rw [hcancel, hnx] at htri; linarith only [htri, hd_le]
      have h2 : max (|w - c * x| / s - 1) 0 ≤ |(w - c * y) / s| := by
        refine max_le ?_ (abs_nonneg _)
        have htri := abs_sub_abs_le_abs_sub ((w - c * x) / s) ((w - c * y) / s)
        have hcomm : |(w - c * x) / s - (w - c * y) / s| = |(w - c * y) / s - (w - c * x) / s| :=
          abs_sub_comm _ _
        rw [abs_div, abs_of_pos hs_pos] at htri
        linarith only [htri, hcomm, hd_le]
      have hq : |((w - c * y) / s) ^ 2 - 1| ≤ (|w - c * x| / s + 1) ^ 2 + 1 := by
        refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hexp : Real.exp (-((w - c * y) / s) ^ 2 / 2) ≤
          Real.exp (-(max (|w - c * x| / s - 1) 0) ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by
          have hsq := pow_le_pow_left₀ (le_max_right _ _) h2 2
          rw [sq_abs] at hsq; linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hc_pos hs_pos),
        abs_of_pos (stdGaussPDF_pos _), stdGaussPDF_eq, mul_assoc (c / s)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_assoc |φ w|]
      exact mul_le_mul (hB' w) (mul_le_mul hq
        (mul_le_mul_of_nonneg_left hexp (by positivity))
        (by positivity) (by positivity)) (by positivity) hBm
  have hbound_int : Integrable (fun w : ℝ ↦
      (c / s) * max B 0 * (((|w - c * x| / s + 1) ^ 2 + 1) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(max (|w - c * x| / s - 1) 0) ^ 2 / 2))))
      volume := by
    refine Integrable.const_mul ?_ _
    have hshift : Integrable (fun u : ℝ ↦
        ((|u| + 1) ^ 2 + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(max (|u| - 1) 0) ^ 2 / 2))) volume := by
      have hbase : Integrable (fun u : ℝ ↦
          (2 * u ^ 2 + 4) * Real.exp (-((1 / 4 : ℝ) * u ^ 2))) volume := by
        have h1 : Integrable (fun u : ℝ ↦ (2 : ℝ) * (u ^ 2 * Real.exp (-((1 / 4 : ℝ) * u ^ 2))))
            volume :=
          ((integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (s := (2 : ℝ))
            (by norm_num) (by norm_num)).congr (ae_of_all _ fun u ↦ by
              dsimp only; rw [Real.rpow_two, neg_mul])).const_mul 2
        have h2 : Integrable (fun u : ℝ ↦ (4 : ℝ) * Real.exp (-((1 / 4 : ℝ) * u ^ 2))) volume :=
          ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4).congr
            (ae_of_all _ fun u ↦ by dsimp only; rw [neg_mul])
        exact (h1.add h2).congr (ae_of_all _ fun u ↦ by simp only [Pi.add_apply]; ring)
      refine (hbase.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1)).mono'
        (by fun_prop) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpoly : (|u| + 1) ^ 2 + 1 ≤ 2 * u ^ 2 + 4 := by
        nlinarith [sq_nonneg (|u| - 1), sq_abs u]
      have hquad : -(max (|u| - 1) 0) ^ 2 / 2 ≤ 1 - (1 / 4) * u ^ 2 := by
        by_cases hu : 1 ≤ |u|
        · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (|u| - 2), sq_abs u]
        · push Not at hu; rw [max_eq_right (by linarith)]
          have : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
          linarith
      calc ((|u| + 1) ^ 2 + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(max (|u| - 1) 0) ^ 2 / 2))
          ≤ (2 * u ^ 2 + 4) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 - (1 / 4) * u ^ 2)) :=
            mul_le_mul hpoly (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad)
              (by positivity)) (by positivity) (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1 *
              ((2 * u ^ 2 + 4) * Real.exp (-((1 / 4 : ℝ) * u ^ 2))) := by
            rw [show 1 - (1 / 4) * u ^ 2 = 1 + (-((1 / 4) * u ^ 2)) by ring, Real.exp_add]; ring
    exact ((hshift.comp_mul_left' (inv_ne_zero hs_pos.ne')).comp_sub_right (c * x)).congr
      (ae_of_all _ fun w ↦ by
        dsimp only
        rw [show s⁻¹ * (w - c * x) = (w - c * x) / s by field_simp [hs_pos.ne'],
          abs_div, abs_of_pos hs_pos])
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w ↦ φ w * ((w - c * y) / s * stdGaussPDF ((w - c * y) / s)))
    (F' := fun y w ↦
      (c / s) * (φ w * (((w - c * y) / s) ^ 2 - 1) * stdGaussPDF ((w - c * y) / s)))
    (Metric.ball_mem_nhds x (div_pos hs_pos hc_pos))
    (Eventually.of_forall fun y ↦ (hφm.mul ((((measurable_id.sub measurable_const).div_const s)).mul
      (continuous_stdGaussPDF.measurable.comp
        ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable)
    (by
      have hi_base : Integrable (fun u : ℝ ↦ |u| * stdGaussPDF u) volume := by
        have h1 : Integrable (fun u : ℝ ↦ (u ^ 2 + 1) * stdGaussPDF u) volume := by
          have ha : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-((1 / 2 : ℝ) * u ^ 2))) volume :=
            (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := (2 : ℝ))
              (by norm_num) (by norm_num)).congr (ae_of_all _ fun u ↦ by
                dsimp only; rw [Real.rpow_two, neg_mul])
          have hb : Integrable (fun u : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * u ^ 2))) volume :=
            (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
              (ae_of_all _ fun u ↦ by dsimp only; rw [neg_mul])
          exact ((ha.add hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (ae_of_all _ fun u ↦ by
            simp only [Pi.add_apply, stdGaussPDF_eq]
            rw [show -u ^ 2 / 2 = -((1 / 2 : ℝ) * u ^ 2) by ring]; ring)
        exact h1.mono' (continuous_abs.mul continuous_stdGaussPDF).aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg u) (stdGaussPDF_nonneg u))]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|u| - 1), sq_abs u])
              (stdGaussPDF_nonneg u))
      have hi : Integrable (fun w : ℝ ↦
          |(w - c * x) / s| * stdGaussPDF ((w - c * x) / s)) volume :=
        ((hi_base.comp_mul_left' (inv_ne_zero hs_pos.ne')).comp_sub_right (c * x)).congr
          (ae_of_all _ fun w ↦ by
            dsimp only; rw [show s⁻¹ * (w - c * x) = (w - c * x) / s by field_simp [hs_pos.ne']])
      exact (hi.const_mul (max B 0)).mono'
        (hφm.mul ((((measurable_id.sub measurable_const).div_const s)).mul
          (continuous_stdGaussPDF.measurable.comp
            ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPDF_pos _)]
          exact mul_le_mul_of_nonneg_right (hB' w)
            (mul_nonneg (abs_nonneg _) (stdGaussPDF_nonneg _))))
    ((measurable_const.mul ((hφm.mul
      (((((measurable_id.sub measurable_const).div_const s)).pow_const 2).sub
        measurable_const)).mul (continuous_stdGaussPDF.measurable.comp
        ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable)
    (ae_of_all _ fun w y hy ↦ hdom y hy w)
    hbound_int
    (ae_of_all _ fun w y _ ↦ hpdf_d w y)
  have hback : (1 / s) * ∫ w : ℝ, φ w * (((w - c * x) / s) ^ 2 - 1) *
        stdGaussPDF ((w - c * x) / s) =
      ∫ z : ℝ, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have h1 : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • (φ (c * x + s * z) * (z ^ 2 - 1))) =
        fun z ↦ φ (c * x + s * z) * ((z ^ 2 - 1) * stdGaussPDF z) := funext fun z ↦ by
      rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      change stdGaussPDF z * (φ (c * x + s * z) * (z ^ 2 - 1)) = _; ring
    rw [h1]
    have hsc : ∫ z : ℝ, φ (c * x + s * z) * ((z ^ 2 - 1) * stdGaussPDF z) =
        s⁻¹ * ∫ w : ℝ, φ (c * x + w) * (((w / s) ^ 2 - 1) * stdGaussPDF (w / s)) := by
      have h := Measure.integral_comp_mul_left
        (fun w : ℝ ↦ φ (c * x + w) * (((w / s) ^ 2 - 1) * stdGaussPDF (w / s))) s
      rw [abs_inv, abs_of_pos hs_pos, smul_eq_mul] at h
      simpa [mul_div_cancel_left₀ _ hs_pos.ne'] using h
    have htr2 : ∫ w : ℝ, φ (c * x + w) * (((w / s) ^ 2 - 1) * stdGaussPDF (w / s)) =
        ∫ w : ℝ, φ w * (((w - c * x) / s) ^ 2 - 1) * stdGaussPDF ((w - c * x) / s) := by
      have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun w : ℝ ↦ φ w * (((w - c * x) / s) ^ 2 - 1) * stdGaussPDF ((w - c * x) / s)) (c * x)
      simpa [add_sub_cancel_left, mul_assoc] using h
    rw [hsc, htr2, one_div]
  have hres := (((hderiv.2.const_mul (1 / s)).congr_of_eventuallyEq
    (Eventually.of_forall hchg)).const_mul (c / s)).congr_deriv (by
      rw [integral_const_mul, mul_left_comm (1 / s), hback, ← mul_assoc, ← sq])
  have hbd : |(c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)| ≤
      2 * (c / s) ^ 2 * max B 0 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos (div_pos hc_pos hs_pos))]
    have hiz2 : Integrable (fun z : ℝ ↦ z ^ 2 + 1) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add (integrable_const 1)
    have hval2 : ∫ z : ℝ, (z ^ 2 + 1) ∂(gaussianReal 0 1) = 2 := by
      have hsq : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
        have h := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral aemeasurable_id] at h
        simpa [integral_id_gaussianReal] using h
      rw [integral_add (f := fun z : ℝ ↦ z ^ 2) (g := fun _ ↦ (1 : ℝ))
        (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq
        (integrable_const 1), hsq, integral_const]; simp; norm_num
    have hfi : Integrable (fun z : ℝ ↦ |φ (c * x + s * z) * (z ^ 2 - 1)|) (gaussianReal 0 1) :=
      (hiz2.const_mul (max B 0)).mono'
        (continuous_abs.measurable.comp
          ((hφm.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
            ((measurable_id.pow_const 2).sub measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul (hB' _) ((abs_sub _ _).trans (by
            rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hBm)
    have h1 : |∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)| ≤ 2 * max B 0 :=
      calc |∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)|
          ≤ ∫ z, |φ (c * x + s * z) * (z ^ 2 - 1)| ∂(gaussianReal 0 1) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, max B 0 * (z ^ 2 + 1) ∂(gaussianReal 0 1) :=
            integral_mono hfi (hiz2.const_mul (max B 0)) fun z ↦ by
              rw [abs_mul]; exact mul_le_mul (hB' _) ((abs_sub _ _).trans (by
                rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hBm
        _ = max B 0 * ∫ z, (z ^ 2 + 1) ∂(gaussianReal 0 1) := integral_const_mul _ _
        _ = 2 * max B 0 := by rw [hval2]; ring
    calc (c / s) ^ 2 * |∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)|
        ≤ (c / s) ^ 2 * (2 * max B 0) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 2 * (c / s) ^ 2 * max B 0 := by ring
  exact ⟨hres, hbd⟩

private lemma ouSemigroupPi_lip1_smooth {d : ℕ} {hM : (Fin d → ℝ) → ℝ} {M δ : ℝ}
    (hM_pos : 0 < M) (hδ : 0 < δ)
    (hhM_bd : ∀ x, 0 ≤ hM x ∧ hM x ≤ M)
    (hhM_lip : ∀ x y, |hM x - hM y| ≤ euclDist x y) :
    let g := ouSemigroupPi d δ hM
    let c := Real.exp (-δ)
    let s := Real.sqrt (1 - Real.exp (-2 * δ))
    ∃ g1 g2 : Fin d → (Fin d → ℝ) → ℝ,
      Measurable g ∧
      (∀ i, Measurable (g1 i)) ∧
      (∀ i, Measurable (g2 i)) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ M) ∧
      (∀ i x, HasDerivAt (fun y ↦ g (Function.update x i y)) (g1 i x) (x i)) ∧
      (∀ i x, HasDerivAt (fun y ↦ g1 i (Function.update x i y)) (g2 i x) (x i)) ∧
      (∀ i x, |g1 i x| ≤ c) ∧
      (∀ i x, |g2 i x| ≤ 2 * (c / s) ^ 2 * M) ∧
      (∀ x, ∑ i : Fin d, (g1 i x) ^ 2 ≤ 1) := by
  intro g c s
  have hhM_abs : ∀ x, |hM x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hhM_bd x).1]; exact (hhM_bd x).2
  have hhM_cont : Continuous hM := continuous_of_euclLip one_pos (by simpa using hhM_lip)
  have hhM_m : Measurable hM := hhM_cont.measurable
  have hiz_pi : ∀ i : Fin d, Integrable (fun z : Fin d → ℝ ↦ |z i|) (gaussianRealPi d) :=
    fun i ↦ by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        have h1d : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add
            (integrable_const 1)).mono' continuous_abs.aestronglyMeasurable
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              dsimp only [Pi.add_apply, id_eq]
              nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z])
        rw [gaussianRealPi, ← hmp.integrable_comp_emb e.symm.measurableEmbedding]
        exact (h1d.comp_fst (gaussianRealPi k)).congr (ae_of_all _ fun q ↦ by
          change |q.1| = |Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2 i|
          rw [Fin.insertNth_apply_same])
  have hiz2_pi : ∀ i : Fin d, Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 2 + 1) (gaussianRealPi d) :=
    fun i ↦ by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        have h1d : Integrable (fun z : ℝ ↦ z ^ 2 + 1) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add (integrable_const 1)
        rw [gaussianRealPi, ← hmp.integrable_comp_emb e.symm.measurableEmbedding]
        exact (h1d.comp_fst (gaussianRealPi k)).congr (ae_of_all _ fun q ↦ by
          change q.1 ^ 2 + 1 = (Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2 i) ^ 2 + 1
          rw [Fin.insertNth_apply_same])
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * δ < 0)])
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hhM_ci : ∀ x : Fin d → ℝ, Integrable (fun z : Fin d → ℝ ↦ hM (fun j ↦ c * x j + s * z j))
      (gaussianRealPi d) := fun x ↦
    bdd_int_g _ (hhM_m.comp (measurable_pi_iff.mpr fun j ↦
      (measurable_const (a := c * x j)).add
        ((measurable_const (a := s)).mul (measurable_pi_apply j)))) fun _ ↦ hhM_abs _
  have hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ M := fun x ↦
    ⟨integral_nonneg fun _ ↦ (hhM_bd _).1,
     (integral_mono (hhM_ci x) (integrable_const M) fun _ ↦ (hhM_bd _).2).trans_eq (by simp)⟩
  have hg_lip : ∀ x y, |g x - g y| ≤ c * euclDist x y := fun x y ↦ by
    rw [show g x - g y = ∫ z, (hM (fun j ↦ c * x j + s * z j) -
        hM (fun j ↦ c * y j + s * z j)) ∂(gaussianRealPi d) from
      (integral_sub (hhM_ci x) (hhM_ci y)).symm]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono ((hhM_ci x).sub (hhM_ci y)).abs (integrable_const (c * euclDist x y))
        fun z ↦ (hhM_lip _ _).trans_eq (by
          unfold euclDist
          rw [show ∑ j : Fin d, ((c * x j + s * z j) - (c * y j + s * z j)) ^ 2 =
              c ^ 2 * ∑ j : Fin d, (x j - y j) ^ 2 by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le])).trans_eq (by simp))
  have hg_m : Measurable g :=
    (StronglyMeasurable.integral_prod_right (f := fun (x z : Fin d → ℝ) ↦
      hM (fun j ↦ c * x j + s * z j))
      (hhM_m.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply j).comp
          measurable_snd)))).stronglyMeasurable).measurable
  let g1 : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    (c / s) * ∫ z, hM (fun j ↦ c * x j + s * z j) * z i ∂(gaussianRealPi d)
  let g2 : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    (c / s) ^ 2 * ∫ z, hM (fun j ↦ c * x j + s * z j) * ((z i) ^ 2 - 1) ∂(gaussianRealPi d)
  have hg1_m : ∀ i, Measurable (g1 i) := fun i ↦
    measurable_const.mul
      (StronglyMeasurable.integral_prod_right (f := fun (x z : Fin d → ℝ) ↦
        hM (fun j ↦ c * x j + s * z j) * z i)
        ((hhM_m.comp (measurable_pi_iff.mpr fun j ↦
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))).mul
          ((measurable_pi_apply i).comp measurable_snd)).stronglyMeasurable).measurable
  have hg2_m : ∀ i, Measurable (g2 i) := fun i ↦
    measurable_const.mul
      (StronglyMeasurable.integral_prod_right (f := fun (x z : Fin d → ℝ) ↦
        hM (fun j ↦ c * x j + s * z j) * (z i ^ 2 - 1))
        ((hhM_m.comp (measurable_pi_iff.mpr fun j ↦
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))).mul
          ((((measurable_pi_apply i).comp measurable_snd).pow_const 2).sub
            measurable_const)).stronglyMeasurable).measurable
  have hg1_int : ∀ (i : Fin d) (x : Fin d → ℝ),
      Integrable (fun z : Fin d → ℝ ↦ hM (fun j ↦ c * x j + s * z j) * z i)
      (gaussianRealPi d) := fun i x ↦
    ((hiz_pi i).const_mul M).mono'
      ((hhM_m.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const (a := c * x j)).add
          ((measurable_const (a := s)).mul (measurable_pi_apply j)))).mul
        (measurable_pi_apply i)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hhM_abs _) (abs_nonneg _))
  have hg2_int : ∀ (i : Fin d) (x : Fin d → ℝ),
      Integrable (fun z : Fin d → ℝ ↦ hM (fun j ↦ c * x j + s * z j) * ((z i) ^ 2 - 1))
      (gaussianRealPi d) := fun i x ↦
    ((hiz2_pi i).const_mul M).mono'
      ((hhM_m.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const (a := c * x j)).add
          ((measurable_const (a := s)).mul (measurable_pi_apply j)))).mul
        (((measurable_pi_apply i).pow_const 2).sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hhM_abs _) ((abs_sub _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hM_pos.le)
  have hg1_lip : ∀ i x y, |g1 i x - g1 i y| ≤ (c ^ 2 / s) * euclDist x y := fun i x y ↦ by
    dsimp only [g1]; rw [← mul_sub, ← integral_sub (hg1_int i x) (hg1_int i y),
      abs_mul, abs_of_pos (div_pos hc_pos hs_pos)]
    have hiz1 : ∫ z, |z i| ∂(gaussianRealPi d) ≤ 1 := by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        rw [gaussianRealPi, ← hmp.integral_comp' (fun z : Fin (k + 1) → ℝ ↦ |z i|)]
        have hq_eq : (fun q : ℝ × (Fin k → ℝ) ↦ |e.symm q i|) = fun q ↦ |q.1| :=
          funext fun q ↦ by
            change |Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2 i| = |q.1|
            rw [Fin.insertNth_apply_same]
        rw [hq_eq]
        have h1d : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add
            (integrable_const 1)).mono' continuous_abs.aestronglyMeasurable
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              dsimp only [Pi.add_apply, id_eq]
              nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z])
        rw [integral_prod _ (h1d.comp_fst (gaussianRealPi k))]
        simp only [integral_const, probReal_univ, one_smul]
        have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
          (ae_of_all _ fun z ↦ abs_nonneg z) h1d
          ((memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.congr
            (ae_of_all _ fun z ↦ (sq_abs z).symm))
        have hsq : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
          have h := variance_id_gaussianReal (μ := 0) (v := 1)
          rw [variance_eq_integral aemeasurable_id] at h
          simpa [integral_id_gaussianReal] using h
        have : (∫ z : ℝ, |z| ∂(gaussianReal 0 1)) ^ 2 ≤ 1 := hj.trans_eq (by
          simp [sq_abs, hsq])
        nlinarith [integral_nonneg (μ := gaussianReal 0 1) fun z : ℝ ↦ abs_nonneg z]
    have h1 : |∫ z, (hM (fun j ↦ c * x j + s * z j) * z i -
          hM (fun j ↦ c * y j + s * z j) * z i) ∂(gaussianRealPi d)| ≤
        c * euclDist x y := by
      have hpt : ∀ z : Fin d → ℝ,
          |hM (fun j ↦ c * x j + s * z j) * z i - hM (fun j ↦ c * y j + s * z j) * z i| ≤
          (c * euclDist x y) * |z i| := fun z ↦ by
        rw [← sub_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ((hhM_lip _ _).trans_eq ?_) (abs_nonneg _)
        unfold euclDist
        have hsq : ∑ j : Fin d, ((c * x j + s * z j) - (c * y j + s * z j)) ^ 2 =
            c ^ 2 * ∑ j : Fin d, (x j - y j) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
      calc |∫ z, (hM (fun j ↦ c * x j + s * z j) * z i -
              hM (fun j ↦ c * y j + s * z j) * z i) ∂(gaussianRealPi d)|
          ≤ ∫ z, |hM (fun j ↦ c * x j + s * z j) * z i -
              hM (fun j ↦ c * y j + s * z j) * z i| ∂(gaussianRealPi d) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, (c * euclDist x y) * |z i| ∂(gaussianRealPi d) :=
            integral_mono ((hg1_int i x).sub (hg1_int i y)).abs
              ((hiz_pi i).const_mul (c * euclDist x y)) hpt
        _ = (c * euclDist x y) * ∫ z, |z i| ∂(gaussianRealPi d) := integral_const_mul _ _
        _ ≤ (c * euclDist x y) * 1 :=
            mul_le_mul_of_nonneg_left hiz1
              (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))
        _ = c * euclDist x y := mul_one _
    calc (c / s) * |∫ z, (hM (fun j ↦ c * x j + s * z j) * z i -
            hM (fun j ↦ c * y j + s * z j) * z i) ∂(gaussianRealPi d)|
        ≤ (c / s) * (c * euclDist x y) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c ^ 2 / s * euclDist x y := by ring
  have hg1_d : ∀ i x, HasDerivAt (fun y ↦ g (Function.update x i y)) (g1 i x) (x i) :=
    fun i x ↦ by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        let φ : (Fin k → ℝ) → ℝ → ℝ := fun w y ↦ hM (e.symm (y, w))
        have hφm : ∀ w, Measurable (φ w) := fun w ↦
          hhM_m.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
        have hφ_bd : ∀ w y, |φ w y| ≤ M := fun _ _ ↦ hhM_abs _
        have hrew : ∀ y : ℝ, g (Function.update x i y) =
            ∫ w, ouSemigroup δ (φ (fun j ↦ c * (e x).2 j + s * w j)) y ∂(gaussianRealPi k) :=
          fun y ↦ by
            dsimp only [g, ouSemigroupPi]
            rw [gaussianRealPi, ← hmp.integral_comp'
              (fun z ↦ hM (fun j ↦ c * Function.update x i y j + s * z j))]
            have hprod_i : Integrable (fun q : ℝ × (Fin k → ℝ) ↦
                hM (fun j ↦ c * Function.update x i y j + s * e.symm q j))
                ((gaussianReal 0 1).prod (gaussianRealPi k)) :=
              bdd_int_g _ (hhM_m.comp ((measurable_pi_iff.mpr fun j ↦
                (measurable_const (a := c * Function.update x i y j)).add
                  ((measurable_const (a := s)).mul (measurable_pi_apply j))).comp
                e.symm.measurable)) (B := M) fun _ ↦ hhM_abs _
            rw [integral_prod_symm _ hprod_i]
            refine integral_congr_ae (ae_of_all _ fun w ↦
              integral_congr_ae (ae_of_all _ fun z0 ↦ ?_))
            dsimp only [φ]; congr 1; funext j
            refine i.succAboveCases ?_ ?_ j
            · change c * Function.update x i y i + s *
                Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i =
                Fin.insertNth (α := fun _ ↦ ℝ) i (c * y + s * z0) _ i
              simp [Fin.insertNth_apply_same]
            · intro m
              change c * Function.update x i y (i.succAbove m) + s *
                Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m) =
                Fin.insertNth (α := fun _ ↦ ℝ) i (c * y + s * z0) _ (i.succAbove m)
              rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
                Function.update_of_ne (Fin.succAbove_ne i m)]
              rfl
        have hFm : ∀ y, Measurable (fun w : Fin k → ℝ ↦
            ouSemigroup δ (φ (fun j ↦ c * (e x).2 j + s * w j)) y) := fun y ↦
          (StronglyMeasurable.integral_prod_right (f := fun (w : Fin k → ℝ) (z0 : ℝ) ↦
            hM (e.symm (c * y + s * z0, fun j ↦ c * (e x).2 j + s * w j)))
            (hhM_m.comp (e.symm.measurable.comp
              (((measurable_const (a := c * y)).add ((measurable_const (a := s)).mul
                measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
                (measurable_const (a := c * (e x).2 j)).add
                ((measurable_const (a := s)).mul
                  ((measurable_pi_apply j).comp
                    measurable_fst)))))).stronglyMeasurable).measurable
        have hF'm : Measurable (fun w : Fin k → ℝ ↦
            (c / s) * ∫ z0, φ (fun j ↦ c * (e x).2 j + s * w j) (c * x i + s * z0) * z0
              ∂(gaussianReal 0 1)) :=
          measurable_const.mul ((hhM_m.comp (e.symm.measurable.comp
            (((measurable_const (a := c * x i)).add ((measurable_const (a := s)).mul
              measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
              (measurable_const (a := c * (e x).2 j)).add
              ((measurable_const (a := s)).mul
                ((measurable_pi_apply j).comp measurable_fst)))))).mul
            measurable_snd).stronglyMeasurable.integral_prod_right.measurable
        have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianRealPi k)
          (F := fun y w ↦ ouSemigroup δ (φ (fun j ↦ c * (e x).2 j + s * w j)) y)
          (F' := fun y w ↦ (c / s) * ∫ z0,
            φ (fun j ↦ c * (e x).2 j + s * w j) (c * y + s * z0) * z0 ∂(gaussianReal 0 1))
          (bound := fun _ ↦ (c / s) * M) (Metric.ball_mem_nhds (x i) one_pos)
          (Eventually.of_forall fun y ↦ (hFm y).aestronglyMeasurable)
          (bdd_int_g _ (hFm (x i)) (B := M) fun w ↦ by
            have hψi : Integrable (fun z0 : ℝ ↦
                φ (fun j ↦ c * (e x).2 j + s * w j) (c * x i + s * z0))
                (gaussianReal 0 1) :=
              bdd_int_g _ ((hφm _).comp (measurable_const.add
                (measurable_const.mul measurable_id))) (B := M) fun _ ↦ hφ_bd _ _
            exact abs_integral_le_integral_abs.trans
              ((integral_mono hψi.abs (integrable_const M) fun _ ↦ hφ_bd _ _).trans_eq
                (by simp)))
          hF'm.aestronglyMeasurable
          (ae_of_all _ fun w y _ ↦ by
            rw [Real.norm_eq_abs]
            have h := (hasDerivAt_ouSemigroup_bdd (φ := φ (fun j ↦ c * (e x).2 j + s * w j))
              (B := M) hδ (hφm _) (hφ_bd _) y).2
            rw [max_eq_left hM_pos.le] at h
            exact h)
          (integrable_const _)
          (ae_of_all _ fun w y _ ↦
            (hasDerivAt_ouSemigroup_bdd (φ := φ (fun j ↦ c * (e x).2 j + s * w j))
              (B := M) hδ (hφm _) (hφ_bd _) y).1)).2
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall hrew)).congr_deriv ?_
        rw [integral_const_mul]; dsimp only [g1]; congr 1
        rw [gaussianRealPi, ← hmp.integral_comp'
          (fun z ↦ hM (fun j ↦ c * x j + s * z j) * z i)]
        rw [integral_prod_symm (f := fun q : ℝ × (Fin k → ℝ) ↦
            hM (fun j ↦ c * x j + s * e.symm q j) * e.symm q i)
          (hmp.integrable_comp_of_integrable (hg1_int i x))]
        refine integral_congr_ae (ae_of_all _ fun w ↦
          integral_congr_ae (ae_of_all _ fun z0 ↦ ?_))
        dsimp only [φ, Function.comp_def]; congr 1
        · congr 1; funext j; refine i.succAboveCases ?_ ?_ j
          · change Fin.insertNth (α := fun _ ↦ ℝ) i (c * x i + s * z0) _ i =
              c * x i + s * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i
            simp [Fin.insertNth_apply_same]
          · intro m
            change Fin.insertNth (α := fun _ ↦ ℝ) i (c * x i + s * z0) _ (i.succAbove m) =
              c * x (i.succAbove m) + s * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m)
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
        · change z0 = Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i
          rw [Fin.insertNth_apply_same]
  have hg2_d : ∀ i x, HasDerivAt (fun y ↦ g1 i (Function.update x i y)) (g2 i x) (x i) :=
    fun i x ↦ by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        let φ : (Fin k → ℝ) → ℝ → ℝ := fun w y ↦ hM (e.symm (y, w))
        have hφm : ∀ w, Measurable (φ w) := fun w ↦
          hhM_m.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
        have hφ_bd : ∀ w y, |φ w y| ≤ M := fun _ _ ↦ hhM_abs _
        have hrew : ∀ y : ℝ, g1 i (Function.update x i y) =
            ∫ w, (c / s) * ∫ z0, φ (fun j ↦ c * (e x).2 j + s * w j) (c * y + s * z0) * z0
              ∂(gaussianReal 0 1) ∂(gaussianRealPi k) := fun y ↦ by
          dsimp only [g1]
          rw [gaussianRealPi, ← hmp.integral_comp'
            (fun z ↦ hM (fun j ↦ c * Function.update x i y j + s * z j) * z i)]
          rw [integral_prod_symm (f := fun q : ℝ × (Fin k → ℝ) ↦
              hM (fun j ↦ c * Function.update x i y j + s * e.symm q j) * e.symm q i)
            (hmp.integrable_comp_of_integrable (hg1_int i (Function.update x i y))),
            ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun w ↦
            congrArg ((c / s) * ·) (integral_congr_ae (ae_of_all _ fun z0 ↦ ?_)))
          dsimp only [φ, Function.comp_def]
          refine congrArg₂ (· * ·) (congrArg hM (funext fun j ↦ ?_)) ?_
          · refine i.succAboveCases ?_ ?_ j
            · change c * Function.update x i y i + s *
                Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i =
                Fin.insertNth (α := fun _ ↦ ℝ) i (c * y + s * z0) _ i
              simp [Fin.insertNth_apply_same]
            · intro m
              change c * Function.update x i y (i.succAbove m) + s *
                Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m) =
                Fin.insertNth (α := fun _ ↦ ℝ) i (c * y + s * z0) _ (i.succAbove m)
              rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
                Function.update_of_ne (Fin.succAbove_ne i m)]; rfl
          · change Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i = z0
            rw [Fin.insertNth_apply_same]
        have hFm : ∀ y, Measurable (fun w : Fin k → ℝ ↦
            (c / s) * ∫ z0, φ (fun j ↦ c * (e x).2 j + s * w j) (c * y + s * z0) * z0
              ∂(gaussianReal 0 1)) := fun y ↦
          measurable_const.mul
            (StronglyMeasurable.integral_prod_right (f := fun (w : Fin k → ℝ) (z0 : ℝ) ↦
              hM (e.symm (c * y + s * z0, fun j ↦ c * (e x).2 j + s * w j)) * z0)
              ((hhM_m.comp (e.symm.measurable.comp
                (((measurable_const (a := c * y)).add ((measurable_const (a := s)).mul
                  measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
                  (measurable_const (a := c * (e x).2 j)).add
                  ((measurable_const (a := s)).mul
                    ((measurable_pi_apply j).comp measurable_fst)))))).mul
                measurable_snd).stronglyMeasurable).measurable
        have hF'm : Measurable (fun w : Fin k → ℝ ↦
            (c / s) ^ 2 * ∫ z0, φ (fun j ↦ c * (e x).2 j + s * w j) (c * x i + s * z0) *
              (z0 ^ 2 - 1) ∂(gaussianReal 0 1)) :=
          measurable_const.mul
            (StronglyMeasurable.integral_prod_right (f := fun (w : Fin k → ℝ) (z0 : ℝ) ↦
              hM (e.symm (c * x i + s * z0, fun j ↦ c * (e x).2 j + s * w j)) * (z0 ^ 2 - 1))
              ((hhM_m.comp (e.symm.measurable.comp
                (((measurable_const (a := c * x i)).add ((measurable_const (a := s)).mul
                  measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
                  (measurable_const (a := c * (e x).2 j)).add
                  ((measurable_const (a := s)).mul
                    ((measurable_pi_apply j).comp measurable_fst)))))).mul
                ((measurable_snd.pow_const 2).sub
                  measurable_const)).stronglyMeasurable).measurable
        have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianRealPi k)
          (F := fun y w ↦ (c / s) * ∫ z0,
            φ (fun j ↦ c * (e x).2 j + s * w j) (c * y + s * z0) * z0 ∂(gaussianReal 0 1))
          (F' := fun y w ↦ (c / s) ^ 2 * ∫ z0,
            φ (fun j ↦ c * (e x).2 j + s * w j) (c * y + s * z0) * (z0 ^ 2 - 1)
            ∂(gaussianReal 0 1))
          (bound := fun _ ↦ 2 * (c / s) ^ 2 * M) (Metric.ball_mem_nhds (x i) one_pos)
          (Eventually.of_forall fun y ↦ (hFm y).aestronglyMeasurable)
          (bdd_int_g _ (hFm (x i)) (B := (c / s) * M) fun w ↦ by
            have h := (hasDerivAt_ouSemigroup_bdd (φ := φ (fun j ↦ c * (e x).2 j + s * w j))
              (B := M) hδ (hφm _) (hφ_bd _) (x i)).2
            rw [max_eq_left hM_pos.le] at h
            exact h)
          hF'm.aestronglyMeasurable
          (ae_of_all _ fun w y _ ↦ by
            rw [Real.norm_eq_abs]
            have h := (hasDerivAt_ouSemigroup_deriv_bdd
              (φ := φ (fun j ↦ c * (e x).2 j + s * w j))
              (B := M) hδ (hφm _) (hφ_bd _) y).2
            rw [max_eq_left hM_pos.le] at h
            exact h)
          (integrable_const _)
          (ae_of_all _ fun w y _ ↦
            (hasDerivAt_ouSemigroup_deriv_bdd (φ := φ (fun j ↦ c * (e x).2 j + s * w j))
              (B := M) hδ (hφm _) (hφ_bd _) y).1)).2
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall hrew)).congr_deriv ?_
        rw [integral_const_mul]; dsimp only [g2]; congr 1
        rw [gaussianRealPi, ← hmp.integral_comp'
          (fun z ↦ hM (fun j ↦ c * x j + s * z j) * ((z i) ^ 2 - 1))]
        rw [integral_prod_symm (f := fun q : ℝ × (Fin k → ℝ) ↦
            hM (fun j ↦ c * x j + s * e.symm q j) * (e.symm q i ^ 2 - 1))
          (hmp.integrable_comp_of_integrable (hg2_int i x))]
        refine integral_congr_ae (ae_of_all _ fun w ↦
          integral_congr_ae (ae_of_all _ fun z0 ↦ ?_))
        dsimp only [φ, Function.comp_def]; congr 1
        · congr 1; funext j; refine i.succAboveCases ?_ ?_ j
          · change Fin.insertNth (α := fun _ ↦ ℝ) i (c * x i + s * z0) _ i =
              c * x i + s * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i
            simp [Fin.insertNth_apply_same]
          · intro m
            change Fin.insertNth (α := fun _ ↦ ℝ) i (c * x i + s * z0) _ (i.succAbove m) =
              c * x (i.succAbove m) + s * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m)
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
        · change z0 ^ 2 - 1 = Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i ^ 2 - 1
          rw [Fin.insertNth_apply_same]
  have hg1_bd : ∀ i x, |g1 i x| ≤ (c / s) * M := fun i x ↦ by
    dsimp only [g1]; rw [abs_mul, abs_of_pos (div_pos hc_pos hs_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hiz1_i : ∫ z : Fin d → ℝ, |z i| ∂(gaussianRealPi d) ≤ 1 := by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        rw [gaussianRealPi, ← hmp.integral_comp' (fun z : Fin (k + 1) → ℝ ↦ |z i|)]
        have hq_eq : (fun q : ℝ × (Fin k → ℝ) ↦ |e.symm q i|) = fun q ↦ |q.1| :=
          funext fun q ↦ by
            change |Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2 i| = |q.1|
            rw [Fin.insertNth_apply_same]
        rw [hq_eq]
        have h1d : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add
            (integrable_const 1)).mono' continuous_abs.aestronglyMeasurable
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              dsimp only [Pi.add_apply, id_eq]
              nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z])
        rw [integral_prod _ (h1d.comp_fst (gaussianRealPi k))]
        simp only [integral_const, probReal_univ, one_smul]
        have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
          (ae_of_all _ fun z ↦ abs_nonneg z) h1d
          ((memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.congr
            (ae_of_all _ fun z ↦ (sq_abs z).symm))
        have hsq : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
          have h := variance_id_gaussianReal (μ := 0) (v := 1)
          rw [variance_eq_integral aemeasurable_id] at h
          simpa [integral_id_gaussianReal] using h
        have : (∫ z : ℝ, |z| ∂(gaussianReal 0 1)) ^ 2 ≤ 1 := hj.trans_eq (by
          simp [sq_abs, hsq])
        nlinarith [integral_nonneg (μ := gaussianReal 0 1) fun z : ℝ ↦ abs_nonneg z]
    calc |∫ z, hM (fun j ↦ c * x j + s * z j) * z i ∂(gaussianRealPi d)|
        ≤ ∫ z, |hM (fun j ↦ c * x j + s * z j) * z i| ∂(gaussianRealPi d) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, M * |z i| ∂(gaussianRealPi d) :=
          integral_mono (hg1_int i x).abs ((hiz_pi i).const_mul M) fun z ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hhM_abs _) (abs_nonneg _)
      _ = M * ∫ z, |z i| ∂(gaussianRealPi d) := integral_const_mul _ _
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hiz1_i hM_pos.le
      _ = M := mul_one _
  have hg1_le_c : ∀ i x, |g1 i x| ≤ c := fun i x ↦ by
    have h_lim := (continuous_abs.continuousAt.tendsto.comp
      ((hasDerivAt_iff_tendsto_slope.mp (hg1_d i x)).mono_left
        (nhdsWithin_mono (x i) (s := Set.Ioi (x i)) fun y hy ↦ ne_of_gt hy)))
    refine le_of_tendsto h_lim ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x i < y)
    change |slope (fun y ↦ g (Function.update x i y)) (x i) y| ≤ c
    rw [slope_def_field, abs_div, abs_of_pos (sub_pos.mpr hy),
      div_le_iff₀ (sub_pos.mpr hy), Function.update_eq_self]
    refine (hg_lip (Function.update x i y) x).trans_eq ?_
    unfold euclDist
    rw [Finset.sum_eq_single i]
    · simp [Real.sqrt_sq (sub_pos.mpr hy).le]
    · intro j _ hj; simp [Function.update_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hg2_bd : ∀ i x, |g2 i x| ≤ 2 * (c / s) ^ 2 * M := fun i x ↦ by
    cases d with
    | zero => exact i.elim0
    | succ k =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
      dsimp only [g2]
      rw [abs_mul, abs_of_pos (sq_pos_of_pos (div_pos hc_pos hs_pos))]
      have h1d : ∫ z : ℝ, (z ^ 2 + 1) ∂(gaussianReal 0 1) = 2 := by
        have h := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral aemeasurable_id] at h
        have hsq : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
          simpa [integral_id_gaussianReal] using h
        rw [integral_add (f := fun z : ℝ ↦ z ^ 2) (g := fun _ ↦ (1 : ℝ))
          (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq
          (integrable_const 1), hsq, integral_const]; simp; norm_num
      have h1d_i : Integrable (fun z : ℝ ↦ z ^ 2 + 1) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add (integrable_const 1)
      have hval : ∫ z : ℝ × (Fin k → ℝ), ((z.1) ^ 2 + 1)
          ∂((gaussianReal 0 1).prod (gaussianRealPi k)) = 2 := by
        rw [integral_prod _ (h1d_i.comp_fst (gaussianRealPi k))]
        simp only [integral_const, probReal_univ, one_smul, h1d]
      have h2 : |∫ z, hM (fun j ↦ c * x j + s * z j) * ((z i) ^ 2 - 1)
          ∂(gaussianRealPi (k + 1))| ≤
          2 * M :=
        abs_integral_le_integral_abs.trans
          ((integral_mono (hg2_int i x).abs ((hiz2_pi i).const_mul M) fun z ↦ by
            rw [abs_mul]; exact mul_le_mul (hhM_abs _) ((abs_sub _ _).trans (by
              rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hM_pos.le).trans_eq
            (by
              rw [integral_const_mul, gaussianRealPi, ← hmp.integral_comp'
                (fun z : Fin (k + 1) → ℝ ↦ (z i) ^ 2 + 1)]
              have hq_eq : (fun q : ℝ × (Fin k → ℝ) ↦ (e.symm q i) ^ 2 + 1) =
                  fun q ↦ q.1 ^ 2 + 1 := funext fun q ↦ by
                change (Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2 i) ^ 2 + 1 = q.1 ^ 2 + 1
                rw [Fin.insertNth_apply_same]
              rw [hq_eq, hval]; ring))
      calc (c / s) ^ 2 * |∫ z, hM (fun j ↦ c * x j + s * z j) * ((z i) ^ 2 - 1)
              ∂(gaussianRealPi (k + 1))|
          ≤ (c / s) ^ 2 * (2 * M) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = 2 * (c / s) ^ 2 * M := by ring
  -- Gradient norm bound: ∑ i, (g1 i x)² ≤ c² ≤ 1 via MVT telescope + hg1_lip
  have hgrad_le1 : ∀ x, ∑ i : Fin d, (g1 i x) ^ 2 ≤ 1 := fun x ↦ by
    let v : Fin d → ℝ := fun i ↦ g1 i x
    set L : ℝ := Real.sqrt (∑ i : Fin d, (v i) ^ 2)
    by_cases hL0 : L = 0
    · have : ∑ i : Fin d, (v i) ^ 2 = 0 := by
        have hsq := Real.sq_sqrt
          (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (v i))
        have : L ^ 2 = ∑ i : Fin d, (v i) ^ 2 := hsq
        rw [hL0] at this; linarith
      linarith
    have hLp : 0 < L := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hL0)
    have hL_sq : L ^ 2 = ∑ i : Fin d, (v i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
    have hbound_t : ∀ t : ℝ, 0 < t →
        L ^ 2 ≤ c * L + t * ((d : ℝ) * (c ^ 2 / s) * L ^ 2) := fun t ht ↦ by
      let p : ℕ → (Fin d → ℝ) := fun m j ↦ if j.val < m then x j + t * v j else x j
      have hp_upd : ∀ (m : ℕ) (hm : m < d),
          p (m + 1) = Function.update (p m) ⟨m, hm⟩ (x ⟨m, hm⟩ + t * v ⟨m, hm⟩) :=
        fun m hm ↦ funext fun j ↦ by
          dsimp only [p]
          by_cases hj : j = ⟨m, hm⟩
          · subst hj; simp
          · rw [Function.update_of_ne hj]
            have hne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
            have hiff : j.val < m + 1 ↔ j.val < m := by omega
            simp [hiff]
      have hstep_m : ∀ (m : ℕ) (hm : m < d),
          t * (v ⟨m, hm⟩) ^ 2 ≤
            (g (p (m + 1)) - g (p m)) + t ^ 2 * ((c ^ 2 / s) * L * |v ⟨m, hm⟩|) :=
        fun m hm ↦ by
          set i : Fin d := ⟨m, hm⟩
          have hpi : p m i = x i := by dsimp only [p, i]; simp
          by_cases hvi : v i = 0
          · have hv0 : v ⟨m, hm⟩ = 0 := hvi
            rw [hp_upd m hm, hv0, mul_zero, add_zero,
              show x ⟨m, hm⟩ = p m ⟨m, hm⟩ from hpi.symm,
              Function.update_eq_self]
            simp
          let ξ_fn : ℝ → ℝ := fun u ↦ g (Function.update (p m) i u)
          let a0 := min (x i) (x i + t * v i)
          let b0 := max (x i) (x i + t * v i)
          have hab : a0 < b0 := by
            dsimp only [a0, b0]
            rcases lt_or_gt_of_ne hvi with h | h
            · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; nlinarith
            · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]; nlinarith
          have hξ_d : ∀ u : ℝ, HasDerivAt ξ_fn (g1 i (Function.update (p m) i u)) u :=
            fun u ↦ by
              have h := hg1_d i (Function.update (p m) i u)
              rw [Function.update_self] at h
              exact h.congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ by
                dsimp only [ξ_fn]; rw [Function.update_idem])
          obtain ⟨θ, hθ, hθd⟩ := exists_hasDerivAt_eq_slope ξ_fn
            (fun u ↦ g1 i (Function.update (p m) i u)) hab
            (fun u _ ↦ (hξ_d u).continuousAt.continuousWithinAt)
            (fun u _ ↦ hξ_d u)
          have hdiff : g (p (m + 1)) - g (p m) =
              t * v i * g1 i (Function.update (p m) i θ) := by
            have h1 : ξ_fn (x i + t * v i) - ξ_fn (x i) =
                t * v i * g1 i (Function.update (p m) i θ) := by
              rcases lt_or_gt_of_ne hvi with h | h
              · have ha : a0 = x i + t * v i := min_eq_right (by nlinarith only [ht, h])
                have hb : b0 = x i := max_eq_left (by nlinarith only [ht, h])
                rw [ha, hb] at hθd
                have hne : x i - (x i + t * v i) ≠ 0 := by nlinarith only [ht, h]
                have heq := (eq_div_iff hne).mp hθd
                linarith only [heq]
              · have ha : a0 = x i := min_eq_left (by nlinarith only [ht, h])
                have hb : b0 = x i + t * v i := max_eq_right (by nlinarith only [ht, h])
                rw [ha, hb] at hθd
                have hne : x i + t * v i - x i ≠ 0 := by nlinarith only [ht, h]
                have heq := (eq_div_iff hne).mp hθd
                linarith only [heq]
            have hp_eq : Function.update (p m) i (x i) = p m := by
              rw [← hpi]; exact Function.update_eq_self i (p m)
            rw [hp_upd m hm]
            have h1' : g (Function.update (p m) i (x i + t * v i)) - g (p m) =
                t * v i * g1 i (Function.update (p m) i θ) := by
              simpa only [ξ_fn, hp_eq] using h1
            exact h1'
          have hdist_le : euclDist (Function.update (p m) i θ) x ≤ t * L := by
            unfold euclDist
            calc Real.sqrt (∑ j : Fin d, (Function.update (p m) i θ j - x j) ^ 2)
                ≤ Real.sqrt (∑ j : Fin d, (t * v j) ^ 2) :=
                  Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ by
                    by_cases hj : j = i
                    · subst hj; rw [Function.update_self]
                      have hθ_b : |θ - x i| ≤ |t * v i| := by
                        dsimp only [a0, b0] at hθ
                        rcases lt_or_gt_of_ne hvi with h | h
                        · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)] at hθ
                          rw [abs_of_neg (by linarith [hθ.2]), abs_of_neg (by nlinarith)]
                          linarith [hθ.1]
                        · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)] at hθ
                          rw [abs_of_pos (by linarith [hθ.1]), abs_of_pos (by nlinarith)]
                          linarith [hθ.2]
                      rw [← sq_abs, ← sq_abs (t * v i)]
                      exact pow_le_pow_left₀ (abs_nonneg _) hθ_b 2
                    · rw [Function.update_of_ne hj]; dsimp only [p]
                      split_ifs <;> simp [sq_nonneg])
              _ = t * L := by
                  rw [show ∑ j : Fin d, (t * v j) ^ 2 = t ^ 2 * ∑ j : Fin d, (v j) ^ 2 by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
                    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
          have hglip := (hg1_lip i (Function.update (p m) i θ) x).trans
            (mul_le_mul_of_nonneg_left hdist_le (by positivity))
          have hsub : |(t * v i) * (v i - g1 i (Function.update (p m) i θ))| ≤
              t ^ 2 * ((c ^ 2 / s) * L * |v i|) := by
            rw [abs_mul, abs_mul, abs_of_pos ht, abs_sub_comm]
            calc t * |v i| * |g1 i (Function.update (p m) i θ) - v i|
                ≤ t * |v i| * (c ^ 2 / s * (t * L)) :=
                  mul_le_mul_of_nonneg_left hglip (by positivity)
              _ = t ^ 2 * ((c ^ 2 / s) * L * |v i|) := by ring
          have : t * (v i) ^ 2 - (g (p (m + 1)) - g (p m)) =
              t * v i * (v i - g1 i (Function.update (p m) i θ)) := by rw [hdiff]; ring
          linarith [(abs_le.mp hsub).2]
      have hsum_step : t * L ^ 2 ≤
          (g (p d) - g (p 0)) + t ^ 2 * ((d : ℝ) * (c ^ 2 / s) * L ^ 2) := by
        have htel : ∑ m ∈ Finset.range d, (g (p (m + 1)) - g (p m)) = g (p d) - g (p 0) :=
          Finset.sum_range_sub (fun m ↦ g (p m)) d
        have hr_v : ∑ i : Fin d, |v i| ≤ (d : ℝ) * L := by
          calc ∑ i : Fin d, |v i|
              ≤ ∑ _i : Fin d, L := Finset.sum_le_sum fun i _ ↦ by
                rw [← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j))
                  (Finset.mem_univ i))
            _ = (d : ℝ) * L := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum_all : ∑ i : Fin d, t * (v i) ^ 2 ≤
            ∑ i : Fin d, (g (p (i.val + 1)) - g (p i.val)) +
            ∑ i : Fin d, t ^ 2 * ((c ^ 2 / s) * L * |v i|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ hstep_m i.val i.isLt
        have htel' : ∑ i : Fin d, (g (p (i.val + 1)) - g (p i.val)) = g (p d) - g (p 0) := by
          rw [← Fin.sum_univ_eq_sum_range (f := fun m ↦ g (p (m + 1)) - g (p m))] at htel
          exact htel
        rw [← Finset.mul_sum, ← hL_sq, htel', ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
        calc t * L ^ 2 ≤ (g (p d) - g (p 0)) + t ^ 2 * (c ^ 2 / s * L * ∑ i : Fin d, |v i|) :=
              hsum_all
          _ ≤ (g (p d) - g (p 0)) + t ^ 2 * (c ^ 2 / s * L * ((d : ℝ) * L)) := by gcongr
          _ = (g (p d) - g (p 0)) + t ^ 2 * ((d : ℝ) * (c ^ 2 / s) * L ^ 2) := by ring
      have hg_diff : g (p d) - g (p 0) ≤ c * t * L := by
        have hd0 : p 0 = x := funext fun j ↦ by dsimp only [p]; simp
        have hdd : p d = fun j ↦ x j + t * v j := funext fun j ↦ by
          dsimp only [p]; simp [j.isLt]
        rw [hd0, hdd]
        refine (le_abs_self _).trans ((hg_lip _ _).trans_eq ?_)
        unfold euclDist
        rw [show ∑ j : Fin d, ((x j + t * v j) - x j) ^ 2 = t ^ 2 * ∑ j : Fin d, (v j) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]; ring
      have hdiv := hsum_step.trans (add_le_add hg_diff le_rfl)
      have : t * L ^ 2 ≤ t * (c * L + t * ((d : ℝ) * (c ^ 2 / s) * L ^ 2)) := by linarith
      exact le_of_mul_le_mul_left this ht
    have hLc : L ^ 2 ≤ c * L := by
      have ht0 : Tendsto (fun t : ℝ ↦ c * L + t * ((d : ℝ) * (c ^ 2 / s) * L ^ 2))
          (𝓝[>] 0) (𝓝 (c * L)) := by
        have hct : Continuous (fun t : ℝ ↦ c * L + t * ((d : ℝ) * (c ^ 2 / s) * L ^ 2)) := by
          fun_prop
        simpa using (hct.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht0 (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using hbound_t t ht)
    have hL_le : L ≤ c := by nlinarith
    have hL_le1 : L ≤ 1 := hL_le.trans hc_le1
    rw [← hL_sq]; nlinarith
  exact ⟨g1, g2, hg_m, hg1_m, hg2_m, hg_bd, hg1_d, hg2_d, hg1_le_c, hg2_bd, hgrad_le1⟩

set_option maxHeartbeats 600000 in
-- Combines OU smoothing, Bobkov functional inequality, and DCT limits in a single proof.
/-- **Borell–Sudakov–Tsirelson Classical Gaussian Isoperimetric Inequality:**
for all `d : ℕ`, all `A : Set (Fin d → ℝ)` with `0 < γ_d.real A < 1`, and all `r ≥ 0`,
`Φ(Φ⁻¹(γ_d(A)) + r) ≤ γ_d(A^r)` where `A^r = {x | ∃ y ∈ A, euclDist x y ≤ r}`.
Adapted from [borell1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite borell1975
  "Theorem 2.1 (Gaussian isoperimetric inequality)" (relation := adapted)]
theorem gaussian_isoperimetry_halfspace (d : ℕ) {A : Set (Fin d → ℝ)} (hAm : MeasurableSet A)
    (hA_lo : 0 < (gaussianRealPi d).real A) (hA_hi : (gaussianRealPi d).real A < 1)
    {r : ℝ} (hr : 0 ≤ r) :
    stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A) + r) ≤
      (gaussianRealPi d).real (euclThickening A r) := by
  by_cases hr0 : r = 0
  · subst hr0; rw [add_zero, stdGaussCDF_invCDF ⟨hA_lo, hA_hi⟩]
    exact MeasureTheory.measureReal_mono fun x hx ↦ ⟨x, hx, by simp [euclDist]⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hAne : A.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hA_lo
  set M : ℝ := r + 1
  have hM_pos : 0 < M := by positivity
  let A_lp : Set (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 '' A
  let distA : (Fin d → ℝ) → ℝ := fun x ↦ Metric.infDist (WithLp.toLp 2 x) A_lp
  let hM : (Fin d → ℝ) → ℝ := fun x ↦ min M (distA x)
  have hdist_eq : ∀ x y : Fin d → ℝ,
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = euclDist x y := fun x y ↦ by
    rw [EuclideanSpace.dist_eq, euclDist]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]
  have hhM_bd : ∀ x, 0 ≤ hM x ∧ hM x ≤ M := fun x ↦
    ⟨le_min hM_pos.le Metric.infDist_nonneg, min_le_left _ _⟩
  have hhM_abs : ∀ x, |hM x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hhM_bd x).1]; exact (hhM_bd x).2
  have hhM_lip : ∀ x y, |hM x - hM y| ≤ euclDist x y := fun x y ↦ by
    have hd : |distA x - distA y| ≤ euclDist x y := by
      rw [← hdist_eq x y, abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · have h1 := Metric.infDist_le_infDist_add_dist (x := WithLp.toLp 2 x)
          (y := WithLp.toLp 2 y) (s := A_lp)
        dsimp only [distA]; linarith
      · have h2 := Metric.infDist_le_infDist_add_dist (x := WithLp.toLp 2 y)
          (y := WithLp.toLp 2 x) (s := A_lp)
        rw [dist_comm] at h2; dsimp only [distA]; linarith
    exact (abs_min_sub_min_le_max M (distA x) M (distA y)).trans (by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]; exact hd)
  have hhM_cont : Continuous hM := continuous_of_euclLip one_pos (by simpa using hhM_lip)
  have hhM_m : Measurable hM := hhM_cont.measurable
  have happrox : ∀ r' ∈ Set.Ioo (0 : ℝ) r,
      stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A) + r') ≤
      (gaussianRealPi d).real (euclThickening A r) := fun r' hr' ↦ by
    set ε : ℝ := (r - r') / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hr'.2]
    have hstep_a_δ : ∀ (a δ : ℝ), 0 < a → 0 < δ →
        let g := ouSemigroupPi d δ hM
        stdGaussCDF (stdGaussInvCDF (∫ x, stdGaussCDF (a * (ε - g x)) ∂(gaussianRealPi d)) +
          (a / Real.sqrt (1 + a ^ 2)) * r') ≤
        ∫ x, stdGaussCDF (a * (r' + ε - g x)) ∂(gaussianRealPi d) := by
      intro a δ ha hδ g
      set c := Real.exp (-δ)
      set s := Real.sqrt (1 - Real.exp (-2 * δ))
      have hc_le1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      obtain ⟨g1, g2, hg_m, hg1_m, hg2_m, hg_bd, hg1_d, hg2_d, hg1_le_c, hg2_bd, hgrad_le1⟩ :=
        ouSemigroupPi_lip1_smooth hM_pos hδ hhM_bd hhM_lip
      -- Apply Bobkov functional inequality to f_t(x) = Φ(a * (t - g x))
      let G : ℝ → ℝ := fun t ↦ ∫ x, stdGaussCDF (a * (t - g x)) ∂(gaussianRealPi d)
      have hG_mem : ∀ t : ℝ, G t ∈ Set.Ioo (0 : ℝ) 1 := fun t ↦ by
        have hi_f : Integrable (fun x ↦ stdGaussCDF (a * (t - g x))) (gaussianRealPi d) :=
          bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hg_m))) (B := 1) fun _ ↦ by
              rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le
        refine ⟨lt_of_lt_of_le (stdGaussCDF_mem_Ioo (a * (t - M))).1
            ((by simp : stdGaussCDF (a * (t - M)) =
                ∫ _x : Fin d → ℝ, stdGaussCDF (a * (t - M)) ∂(gaussianRealPi d)).trans_le
              (integral_mono (integrable_const _) hi_f fun x ↦
                strictMono_stdGaussCDF.monotone
                  (mul_le_mul_of_nonneg_left (by linarith [(hg_bd x).2]) ha.le))),
          lt_of_le_of_lt
            ((integral_mono hi_f (integrable_const (stdGaussCDF (a * t))) fun x ↦
              strictMono_stdGaussCDF.monotone
                (mul_le_mul_of_nonneg_left (by linarith [(hg_bd x).1]) ha.le)).trans_eq
              (by simp))
            (stdGaussCDF_mem_Ioo (a * t)).2⟩
      have hG_d : ∀ t : ℝ,
          HasDerivAt G (a * ∫ x, stdGaussPDF (a * (t - g x)) ∂(gaussianRealPi d)) t := fun t ↦ by
        have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianRealPi d)
          (F := fun u x ↦ stdGaussCDF (a * (u - g x)))
          (F' := fun u x ↦ a * stdGaussPDF (a * (u - g x)))
          (bound := fun _ ↦ a * (Real.sqrt (2 * Real.pi))⁻¹)
          (Metric.ball_mem_nhds t one_pos)
          (Eventually.of_forall fun u ↦ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hg_m))).aestronglyMeasurable)
          (bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hg_m))) fun _ ↦ by
              rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le)
          (measurable_const.mul (continuous_stdGaussPDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hg_m)))).aestronglyMeasurable
          (ae_of_all _ fun _ _ _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha, abs_of_pos (stdGaussPDF_pos _)]
            exact mul_le_mul_of_nonneg_left (stdGaussPDF_le_max _) ha.le)
          (integrable_const _)
        (ae_of_all _ fun x u _ ↦ ((hasDerivAt_stdGaussCDF _).comp u
          (((hasDerivAt_id u).sub_const (g x)).const_mul a)).congr_deriv
          (by dsimp only [id_eq]; ring))).2
        exact h.congr_deriv (integral_const_mul _ _)
      have hG_ineq : ∀ t : ℝ, a / Real.sqrt (1 + a ^ 2) ≤
          deriv (fun u ↦ stdGaussInvCDF (G u)) t := fun t ↦ by
        let ft : (Fin d → ℝ) → ℝ := fun x ↦ stdGaussCDF (a * (t - g x))
        let ft' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
          -a * stdGaussPDF (a * (t - g x)) * g1 i x
        let ft'' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
          -(a ^ 2 * (a * (t - g x)) * stdGaussPDF (a * (t - g x)) * (g1 i x) ^ 2) -
          a * stdGaussPDF (a * (t - g x)) * g2 i x
        have hbob := bobkov_gaussian_functional_ineq d (f := ft) (f' := ft') (f'' := ft'')
          (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hg_m)))
          (fun i x ↦ by
            have h := ((hasDerivAt_stdGaussCDF (a * (t - g (Function.update x i (x i))))).comp (x i)
              (((hasDerivAt_const (x i) t).sub (hg1_d i x)).const_mul a))
            rw [Function.update_eq_self] at h
            exact h.congr_deriv (by dsimp only [ft']; ring))
          (fun i x ↦ by
            have h1 := (((hasDerivAt_stdGaussPDF (a * (t - g (Function.update x i (x i))))).comp
              (x i) (((hasDerivAt_const (x i) t).sub (hg1_d i x)).const_mul a)).const_mul (-a))
            rw [Function.update_eq_self] at h1
            exact (h1.mul (hg2_d i x)).congr_deriv (by
              dsimp only [ft'']
              simp only [Function.comp_def, Pi.sub_apply, Function.update_eq_self]
              ring))
          (fun i ↦ (measurable_const.mul (continuous_stdGaussPDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hg_m)))).mul (hg1_m i))
          (fun i ↦ ((((measurable_const.mul (measurable_const.mul (measurable_const.sub hg_m))).mul
            (continuous_stdGaussPDF.measurable.comp (measurable_const.mul
              (measurable_const.sub hg_m)))).mul ((hg1_m i).pow_const 2)).neg).sub
            ((measurable_const.mul (continuous_stdGaussPDF.measurable.comp
              (measurable_const.mul (measurable_const.sub hg_m)))).mul (hg2_m i)))
          (C₁ := a * (Real.sqrt (2 * Real.pi))⁻¹)
          (C₂ := a ^ 2 * (a * (|t| + M)) * (Real.sqrt (2 * Real.pi))⁻¹ +
            a * (Real.sqrt (2 * Real.pi))⁻¹ * (2 * (c / s) ^ 2 * M))
          (fun x ↦ ⟨(stdGaussCDF_mem_Ioo _).1.le, (stdGaussCDF_mem_Ioo _).2.le⟩)
          (fun i x ↦ by
            dsimp only [ft']; rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha,
              abs_of_pos (stdGaussPDF_pos _)]
            have hnn : 0 ≤ a * stdGaussPDF (a * (t - g x)) :=
              mul_nonneg ha.le (stdGaussPDF_nonneg _)
            exact (mul_le_of_le_one_right hnn ((hg1_le_c i x).trans hc_le1)).trans
              (mul_le_mul_of_nonneg_left (stdGaussPDF_le_max _) ha.le))
          (fun i x ↦ by
            dsimp only [ft'']
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ha),
                abs_of_pos (stdGaussPDF_pos _), abs_of_nonneg (sq_nonneg (g1 i x)), abs_mul,
                abs_of_pos ha]
              have htg : |t - g x| ≤ |t| + M := (abs_sub t (g x)).trans
                (add_le_add le_rfl (by rw [abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2))
              have hg1sq : (g1 i x) ^ 2 ≤ 1 := by
                rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ((hg1_le_c i x).trans hc_le1)
              have hnn : 0 ≤ a ^ 2 * (a * |t - g x|) * stdGaussPDF (a * (t - g x)) :=
                mul_nonneg (mul_nonneg (sq_nonneg a) (mul_nonneg ha.le (abs_nonneg _)))
                  (stdGaussPDF_nonneg _)
              have h1 : a ^ 2 * (a * |t - g x|) * stdGaussPDF (a * (t - g x)) * (g1 i x) ^ 2 ≤
                  a ^ 2 * (a * |t - g x|) * stdGaussPDF (a * (t - g x)) :=
                mul_le_of_le_one_right hnn hg1sq
              exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left htg ha.le) (sq_nonneg _))
                  (stdGaussPDF_le_max _) (stdGaussPDF_nonneg _) (by positivity))
            · rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (stdGaussPDF_pos _)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (stdGaussPDF_le_max _) ha.le)
                (hg2_bd i x) (abs_nonneg _) (by positivity))
        have hpt_le : ∀ x : Fin d → ℝ,
            Real.sqrt ((gaussIsoProfile (ft x)) ^ 2 + ∑ i : Fin d, (ft' i x) ^ 2) ≤
            Real.sqrt (1 + a ^ 2) * stdGaussPDF (a * (t - g x)) := fun x ↦ by
          dsimp only [ft, ft']; rw [gaussIsoProfile_CDF]
          have hsum : ∑ i : Fin d, (-a * stdGaussPDF (a * (t - g x)) * g1 i x) ^ 2 ≤
              a ^ 2 * (stdGaussPDF (a * (t - g x))) ^ 2 := by
            rw [show ∑ i : Fin d, (-a * stdGaussPDF (a * (t - g x)) * g1 i x) ^ 2 =
                a ^ 2 * (stdGaussPDF (a * (t - g x))) ^ 2 * ∑ i : Fin d, (g1 i x) ^ 2 by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
            exact mul_le_of_le_one_right (by positivity) (hgrad_le1 x)
          refine (Real.sqrt_le_sqrt (add_le_add le_rfl hsum)).trans_eq ?_
          rw [show (stdGaussPDF (a * (t - g x))) ^ 2 +
              a ^ 2 * (stdGaussPDF (a * (t - g x))) ^ 2 =
              (1 + a ^ 2) * (stdGaussPDF (a * (t - g x))) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (stdGaussPDF_nonneg _)]
        have hbob' : gaussIsoProfile (G t) ≤
            Real.sqrt (1 + a ^ 2) * ∫ x, stdGaussPDF (a * (t - g x)) ∂(gaussianRealPi d) := by
          have hlhs_m : Measurable (fun x : Fin d → ℝ ↦
              Real.sqrt ((gaussIsoProfile (ft x)) ^ 2 + ∑ i : Fin d, (ft' i x) ^ 2)) :=
            Real.continuous_sqrt.measurable.comp
              (((measurable_gaussIsoProfile.comp (continuous_stdGaussCDF.measurable.comp
                (measurable_const.mul (measurable_const.sub hg_m)))).pow_const 2).add
                (Finset.measurable_sum Finset.univ fun i _ ↦
                  ((measurable_const.mul (continuous_stdGaussPDF.measurable.comp
                    (measurable_const.mul (measurable_const.sub hg_m)))).mul (hg1_m i)).pow_const
                    2))
          have hlhs_i : Integrable (fun x : Fin d → ℝ ↦
              Real.sqrt ((gaussIsoProfile (ft x)) ^ 2 + ∑ i : Fin d, (ft' i x) ^ 2))
              (gaussianRealPi d) :=
            bdd_int_g _ hlhs_m (B := Real.sqrt (1 + a ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹) fun x ↦ by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
              exact (hpt_le x).trans
                (mul_le_mul_of_nonneg_left (stdGaussPDF_le_max _) (Real.sqrt_nonneg _))
          have hpdf_i : Integrable (fun x : Fin d → ℝ ↦ stdGaussPDF (a * (t - g x)))
              (gaussianRealPi d) :=
            bdd_int_g _ (continuous_stdGaussPDF.measurable.comp
              (measurable_const.mul (measurable_const.sub hg_m)))
              (B := (Real.sqrt (2 * Real.pi))⁻¹) fun _ ↦ by
                rw [abs_of_pos (stdGaussPDF_pos _)]; exact stdGaussPDF_le_max _
          exact hbob.trans ((integral_mono hlhs_i (hpdf_i.const_mul _) hpt_le).trans_eq
            (integral_const_mul _ _))
        have hd_inv : HasDerivAt (fun u ↦ stdGaussInvCDF (G u))
            (1 / gaussIsoProfile (G t) *
              (a * ∫ x, stdGaussPDF (a * (t - g x)) ∂(gaussianRealPi d))) t :=
          ((hasDerivAt_stdGaussInvCDF (hG_mem t)).congr_deriv (by
            unfold gaussIsoProfile; rw [ite_eq_left (hG_mem t)])).comp t (hG_d t)
        rw [hd_inv.deriv, one_div_mul_eq_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
          (gaussIsoProfile_pos (hG_mem t))]
        nlinarith
      -- Integrate Φ⁻¹(G(t))' ≥ a / √(1 + a²) on [ε, r' + ε]
      have hdiff_d : ∀ t : ℝ, HasDerivAt
          (fun u ↦ stdGaussInvCDF (G u) - (a / Real.sqrt (1 + a ^ 2)) * u)
          (deriv (fun u ↦ stdGaussInvCDF (G u)) t - a / Real.sqrt (1 + a ^ 2)) t := fun t ↦
        (((hasDerivAt_stdGaussInvCDF (hG_mem t)).comp t (hG_d t)).differentiableAt.hasDerivAt).sub
          (((hasDerivAt_id t).const_mul _).congr_deriv (by ring))
      have hmono := monotone_of_deriv_nonneg
        (fun t ↦ (hdiff_d t).differentiableAt)
        (fun t ↦ by rw [(hdiff_d t).deriv]; linarith [hG_ineq t])
        (show ε ≤ r' + ε by linarith [hr'.1])
      have hle_inv : stdGaussInvCDF (G ε) + (a / Real.sqrt (1 + a ^ 2)) * r' ≤
          stdGaussInvCDF (G (r' + ε)) := by linarith
      calc stdGaussCDF (stdGaussInvCDF (G ε) + (a / Real.sqrt (1 + a ^ 2)) * r')
          ≤ stdGaussCDF (stdGaussInvCDF (G (r' + ε))) :=
            strictMono_stdGaussCDF.monotone hle_inv
        _ = G (r' + ε) := stdGaussCDF_invCDF (hG_mem (r' + ε))
    -- Pass δ → 0⁺ by DCT
    have hstep_a : ∀ a : ℝ, 0 < a →
        stdGaussCDF (stdGaussInvCDF (∫ x, stdGaussCDF (a * (ε - hM x)) ∂(gaussianRealPi d)) +
          (a / Real.sqrt (1 + a ^ 2)) * r') ≤
        ∫ x, stdGaussCDF (a * (r' + ε - hM x)) ∂(gaussianRealPi d) := fun a ha ↦ by
      have ht_lim : ∀ t : ℝ, Tendsto (fun δ : ℝ ↦
          ∫ x, stdGaussCDF (a * (t - ouSemigroupPi d δ hM x)) ∂(gaussianRealPi d))
          (𝓝[>] 0) (𝓝 (∫ x, stdGaussCDF (a * (t - hM x)) ∂(gaussianRealPi d))) := fun t ↦ by
        refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
          (Eventually.of_forall fun δ ↦ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul (measurable_const.sub
              (StronglyMeasurable.integral_prod_right (f := fun (x z : Fin d → ℝ) ↦
                hM (fun j ↦ Real.exp (-δ) * x j + Real.sqrt (1 - Real.exp (-2 * δ)) * z j))
                (hhM_m.comp (measurable_pi_iff.mpr fun j ↦
                  (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
                  (measurable_const.mul ((measurable_pi_apply j).comp
                    measurable_snd)))).stronglyMeasurable).measurable))).aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (stdGaussCDF_mem_Ioo _).1]
            exact (stdGaussCDF_mem_Ioo _).2.le)
          (integrable_const _) (ae_of_all _ fun x ↦ ?_)
        have hg_t : Tendsto (fun δ : ℝ ↦ ouSemigroupPi d δ hM x) (𝓝[>] 0) (𝓝 (hM x)) := by
          have h := tendsto_integral_filter_of_dominated_convergence
            (μ := gaussianRealPi d) (l := 𝓝[>] (0 : ℝ))
            (F := fun δ z ↦ hM (fun j ↦ Real.exp (-δ) * x j +
              Real.sqrt (1 - Real.exp (-2 * δ)) * z j))
            (f := fun _ ↦ hM x) (bound := fun _ ↦ M)
            (Eventually.of_forall fun δ ↦ (hhM_m.comp (measurable_pi_iff.mpr fun j ↦
              (measurable_const (a := Real.exp (-δ) * x j)).add
                ((measurable_const (a := Real.sqrt (1 - Real.exp (-2 * δ)))).mul
                  (measurable_pi_apply j)))).aestronglyMeasurable)
            (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
              rw [Real.norm_eq_abs]; exact hhM_abs _)
            (integrable_const _) (ae_of_all _ fun z ↦ by
              have hcont : Continuous (fun δ : ℝ ↦
                  hM (fun j ↦ Real.exp (-δ) * x j + Real.sqrt (1 - Real.exp (-2 * δ)) * z j)) :=
                hhM_cont.comp (continuous_pi fun j ↦
                  ((Real.continuous_exp.comp continuous_neg).mul continuous_const).add
                  ((Real.continuous_sqrt.comp (continuous_const.sub
                    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
                    continuous_const))
              simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
          simpa [ouSemigroupPi, neg_mul] using h
        exact continuous_stdGaussCDF.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub hg_t).const_mul a)
      have h0_mem : ∫ x, stdGaussCDF (a * (ε - hM x)) ∂(gaussianRealPi d) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hi_f : Integrable (fun x ↦ stdGaussCDF (a * (ε - hM x))) (gaussianRealPi d) :=
          bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hhM_m))) (B := 1) fun _ ↦ by
              rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le
        refine ⟨lt_of_lt_of_le (stdGaussCDF_mem_Ioo (a * (ε - M))).1
            ((by simp : stdGaussCDF (a * (ε - M)) =
                ∫ _x : Fin d → ℝ, stdGaussCDF (a * (ε - M)) ∂(gaussianRealPi d)).trans_le
              (integral_mono (integrable_const _) hi_f fun x ↦
                strictMono_stdGaussCDF.monotone
                  (mul_le_mul_of_nonneg_left (by linarith [(hhM_bd x).2]) ha.le))),
          lt_of_le_of_lt
            ((integral_mono hi_f (integrable_const (stdGaussCDF (a * ε))) fun x ↦
              strictMono_stdGaussCDF.monotone
                (mul_le_mul_of_nonneg_left (by linarith [(hhM_bd x).1]) ha.le)).trans_eq
              (by simp))
            (stdGaussCDF_mem_Ioo (a * ε)).2⟩
      exact le_of_tendsto_of_tendsto
        (continuous_stdGaussCDF.continuousAt.tendsto.comp
          (((hasDerivAt_stdGaussInvCDF h0_mem).continuousAt.tendsto.comp (ht_lim ε)).add
            tendsto_const_nhds))
        (ht_lim (r' + ε))
        (by filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) using hstep_a_δ a δ ha hδ)
    -- Pass a → ∞ by DCT
    have hL_lim : stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A) + r') ≤
        (gaussianRealPi d).real (euclThickening A r) := by
      have h_int_ge : ∀ a : ℝ, 0 < a →
          (gaussianRealPi d).real A * stdGaussCDF (a * ε) ≤
          ∫ x, stdGaussCDF (a * (ε - hM x)) ∂(gaussianRealPi d) := fun a _ ↦ by
        have hind : (gaussianRealPi d).real A * stdGaussCDF (a * ε) =
            ∫ x, Set.indicator A (fun _ ↦ stdGaussCDF (a * ε)) x ∂(gaussianRealPi d) := by
          rw [integral_indicator hAm, setIntegral_const, smul_eq_mul]
        rw [hind]
        refine integral_mono (bdd_int_g _ (measurable_const.indicator hAm) (B := 1) fun x ↦ by
            by_cases hx : x ∈ A
            · simp [hx, abs_of_pos (stdGaussCDF_mem_Ioo _).1, (stdGaussCDF_mem_Ioo _).2.le]
            · simp [hx])
          (bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
            (measurable_const.mul (measurable_const.sub hhM_m))) (B := 1) fun _ ↦ by
              rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le)
          fun x ↦ by
            by_cases hx : x ∈ A
            · rw [Set.indicator_of_mem hx]
              have hd0 : hM x = 0 := le_antisymm
                ((min_le_right M (distA x)).trans
                  (Metric.infDist_zero_of_mem (s := A_lp) ⟨x, hx, rfl⟩).le)
                (hhM_bd x).1
              rw [hd0, sub_zero]
            · rw [Set.indicator_of_notMem hx]; exact (stdGaussCDF_mem_Ioo _).1.le
      let S1 : Set (Fin d → ℝ) := {y | hM y ≤ r' + ε}
      let S2 : Set (Fin d → ℝ) := {y | r' + ε < hM y}
      have hm1 : MeasurableSet S1 := (isClosed_le hhM_cont continuous_const).measurableSet
      have hm2 : MeasurableSet S2 := (isOpen_lt continuous_const hhM_cont).measurableSet
      have h_int_le : ∀ a : ℝ, 0 < a →
          ∫ x, stdGaussCDF (a * (r' + ε - hM x)) ∂(gaussianRealPi d) ≤
          ∫ x, (Set.indicator S1 (fun _ ↦ (1 : ℝ)) x +
            Set.indicator S2 (fun y ↦ stdGaussCDF (a * (r' + ε - hM y))) x)
            ∂(gaussianRealPi d) := fun a _ ↦ by
        let g_a : (Fin d → ℝ) → ℝ := fun y ↦ stdGaussCDF (a * (r' + ε - hM y))
        have hg_am : Measurable g_a := continuous_stdGaussCDF.measurable.comp
          (measurable_const.mul (measurable_const.sub hhM_m))
        have hg_ab : ∀ y : Fin d → ℝ, |g_a y| ≤ 1 := fun y ↦ by
          rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le
        have hi_cdf : Integrable g_a (gaussianRealPi d) :=
          bdd_int_g (gaussianRealPi d) hg_am (B := 1) hg_ab
        have hi_1 : Integrable (Set.indicator S1 (fun _ : Fin d → ℝ ↦ (1 : ℝ)))
            (gaussianRealPi d) :=
          bdd_int_g (gaussianRealPi d) (measurable_const.indicator hm1) (B := 1) fun x ↦ by
            by_cases hx : x ∈ S1 <;> simp [hx]
        have hi_2 : Integrable (Set.indicator S2 g_a) (gaussianRealPi d) :=
          bdd_int_g (gaussianRealPi d) (hg_am.indicator hm2) (B := 1) fun x ↦ by
            by_cases hx : x ∈ S2
            · simp only [Set.indicator_of_mem hx]; exact hg_ab x
            · simp only [Set.indicator_of_notMem hx, abs_zero, zero_le_one]
        refine integral_mono hi_cdf (hi_1.add hi_2) fun x ↦ by
            by_cases hx : hM x ≤ r' + ε
            · have hx1 : x ∈ S1 := hx
              have hx2 : x ∉ S2 := not_lt.mpr hx
              rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, add_zero]
              exact (stdGaussCDF_mem_Ioo _).2.le
            · have hx1 : x ∉ S1 := hx
              have hx2 : x ∈ S2 := lt_of_not_ge hx
              rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_add]
      have hLHS_ge : ∀ a : ℝ, 0 < a →
          stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A * stdGaussCDF (a * ε)) +
            (a / Real.sqrt (1 + a ^ 2)) * r') ≤
          ∫ x, stdGaussCDF (a * (r' + ε - hM x)) ∂(gaussianRealPi d) := fun a ha ↦ by
        have hp_lo : (gaussianRealPi d).real A * stdGaussCDF (a * ε) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨mul_pos hA_lo (stdGaussCDF_mem_Ioo _).1,
           lt_of_le_of_lt (mul_le_of_le_one_right hA_lo.le (stdGaussCDF_mem_Ioo _).2.le) hA_hi⟩
        have hq_lo : ∫ x, stdGaussCDF (a * (ε - hM x)) ∂(gaussianRealPi d) ∈ Set.Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_lt_of_le hp_lo.1 (h_int_ge a ha), ?_⟩
          have hi_f : Integrable (fun x ↦ stdGaussCDF (a * (ε - hM x))) (gaussianRealPi d) :=
            bdd_int_g _ (continuous_stdGaussCDF.measurable.comp
              (measurable_const.mul (measurable_const.sub hhM_m))) (B := 1) fun _ ↦ by
                rw [abs_of_pos (stdGaussCDF_mem_Ioo _).1]; exact (stdGaussCDF_mem_Ioo _).2.le
          have hle : ∫ x, stdGaussCDF (a * (ε - hM x)) ∂(gaussianRealPi d) ≤
              stdGaussCDF (a * ε) :=
            (integral_mono hi_f (integrable_const (stdGaussCDF (a * ε))) fun x ↦
              strictMono_stdGaussCDF.monotone (mul_le_mul_of_nonneg_left
                (by linarith [(hhM_bd x).1]) ha.le)).trans_eq (by simp)
          exact lt_of_le_of_lt hle (stdGaussCDF_mem_Ioo _).2
        exact (strictMono_stdGaussCDF.monotone (add_le_add
          (strictMonoOn_stdGaussInvCDF.monotoneOn hp_lo hq_lo (h_int_ge a ha)) le_rfl)).trans
          (hstep_a a ha)
      have hL_tend : Tendsto (fun a : ℝ ↦
          stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A * stdGaussCDF (a * ε)) +
            (a / Real.sqrt (1 + a ^ 2)) * r')) atTop
          (𝓝 (stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A) + r'))) := by
        have hcdf_1 : Tendsto (fun a : ℝ ↦ stdGaussCDF (a * ε)) atTop (𝓝 1) :=
          tendsto_stdGaussCDF_atTop.comp (tendsto_id.atTop_mul_const hε_pos)
        have hrat : Tendsto (fun a : ℝ ↦ a / Real.sqrt (1 + a ^ 2)) atTop (𝓝 1) := by
          have h1 : ∀ a : ℝ, 0 < a → a / Real.sqrt (1 + a ^ 2) = 1 / Real.sqrt (1 / a ^ 2 + 1) :=
            fun a ha ↦ by
              rw [show 1 / a ^ 2 + 1 = (1 + a ^ 2) / a ^ 2 by field_simp [ha.ne'],
                Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]; field_simp [ha.ne']
          refine (tendsto_congr' (by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha using h1 a ha)).mpr ?_
          have hinv2 : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹) atTop (𝓝 0) :=
            (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          have hadd1 : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹ + 1) atTop (𝓝 1) := by
            simpa using hinv2.add (tendsto_const_nhds (x := (1 : ℝ)))
          have hden : Tendsto (fun a : ℝ ↦ Real.sqrt ((a ^ 2)⁻¹ + 1)) atTop (𝓝 1) := by
            simpa [Function.comp_def] using
              (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp hadd1
          simpa [one_div] using hden.inv₀ one_ne_zero
        exact continuous_stdGaussCDF.continuousAt.tendsto.comp
          (((hasDerivAt_stdGaussInvCDF ⟨hA_lo, hA_hi⟩).continuousAt.tendsto.comp
            (by simpa using hcdf_1.const_mul ((gaussianRealPi d).real A))).add
            (by simpa using hrat.mul_const r'))
      have hR_tend : Tendsto (fun a : ℝ ↦
          ∫ x, (Set.indicator S1 (fun _ ↦ (1 : ℝ)) x +
            Set.indicator S2 (fun y ↦ stdGaussCDF (a * (r' + ε - hM y))) x)
            ∂(gaussianRealPi d)) atTop
          (𝓝 ((gaussianRealPi d).real S1)) := by
        have hrew : (gaussianRealPi d).real S1 =
            ∫ x, Set.indicator S1 (fun _ ↦ (1 : ℝ)) x ∂(gaussianRealPi d) := by
          rw [integral_indicator hm1, setIntegral_const, smul_eq_mul, mul_one]
        rw [hrew]
        refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (2 : ℝ))
          (Eventually.of_forall fun a ↦
            ((measurable_const.indicator hm1).add
             ((continuous_stdGaussCDF.measurable.comp
               (measurable_const.mul (measurable_const.sub hhM_m))).indicator
               hm2)).aestronglyMeasurable)
          (Eventually.of_forall fun a ↦ ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ ↦ (stdGaussCDF_mem_Ioo _).1.le) _))]
            have h1 : Set.indicator S1 (fun _ ↦ (1 : ℝ)) x ≤ 1 :=
              Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
            have h2 : Set.indicator S2
                (fun y ↦ stdGaussCDF (a * (r' + ε - hM y))) x ≤ 1 := by
              by_cases hx : x ∈ S2
              · rw [Set.indicator_of_mem hx]; exact (stdGaussCDF_mem_Ioo _).2.le
              · rw [Set.indicator_of_notMem hx]; norm_num
            linarith)
          (integrable_const _) (ae_of_all _ fun x ↦ ?_)
        by_cases hx : r' + ε < hM x
        · have hx1 : x ∉ S1 := not_le.mpr hx
          have hx2 : x ∈ S2 := hx
          have heq_f : (fun a : ℝ ↦ Set.indicator S1 (fun _ ↦ (1 : ℝ)) x +
              Set.indicator S2 (fun y ↦ stdGaussCDF (a * (r' + ε - hM y))) x) =
              fun a ↦ stdGaussCDF (a * (r' + ε - hM x)) := funext fun a ↦ by
            rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_add]
          rw [heq_f, Set.indicator_of_notMem hx1]
          exact tendsto_stdGaussCDF_atBot.comp
            (tendsto_id.atTop_mul_const_of_neg (by linarith))
        · have hx2 : x ∉ S2 := hx
          have heq_f : (fun a : ℝ ↦ Set.indicator S1 (fun _ ↦ (1 : ℝ)) x +
              Set.indicator S2 (fun y ↦ stdGaussCDF (a * (r' + ε - hM y))) x) =
              fun _ ↦ Set.indicator S1 (fun _ ↦ (1 : ℝ)) x := funext fun a ↦ by
            rw [Set.indicator_of_notMem hx2, add_zero]
          rw [heq_f]; exact tendsto_const_nhds
      have hsub : S1 ⊆ euclThickening A r := fun y hy ↦ by
        have hre : r' + ε < r := by dsimp only [ε]; linarith [hr'.2]
        have hrM : r < M := by dsimp only [M]; linarith
        have hlt_M : hM y < M := lt_of_le_of_lt hy (hre.trans hrM)
        have hdist_lt : distA y < r := by
          have heq : hM y = distA y := by
            dsimp only [hM] at hlt_M ⊢
            by_cases h : distA y ≤ M
            · exact min_eq_right h
            · push Not at h; rw [min_eq_left h.le] at hlt_M; exact absurd hlt_M (lt_irrefl _)
          exact heq ▸ lt_of_le_of_lt hy hre
        obtain ⟨z, ⟨w, hwA, rfl⟩, hdw⟩ :=
          (Metric.infDist_lt_iff (hAne.image (WithLp.toLp 2))).mp hdist_lt
        exact ⟨w, hwA, by rw [← hdist_eq y w]; exact hdw.le⟩
      exact (le_of_tendsto_of_tendsto hL_tend hR_tend (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
        exact (hLHS_ge a ha).trans (h_int_le a ha))).trans
        (MeasureTheory.measureReal_mono hsub)
    exact hL_lim
  have ht_r : Tendsto (fun r' : ℝ ↦
      stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A) + r')) (𝓝[<] r)
      (𝓝 (stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A) + r))) :=
    (continuous_stdGaussCDF.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)))
  exact le_of_tendsto ht_r (by
    filter_upwards [Ioo_mem_nhdsLT hr_pos] with r' hr' using happrox r' hr')

/-- **Bobkov (1997) Gaussian Functional Isoperimetric Inequality for Lipschitz functions:**
for all `d : ℕ`, all `L ≥ 0`, and all `L`-Lipschitz `f : (Fin d → ℝ) → [0, 1]`,
`I(∫ f ∂γ_d) ≤ ∫ √(I(f)² + L²) ∂γ_d`. -/
theorem bobkov_gaussian_functional_ineq_lipschitz (d : ℕ) {f : (Fin d → ℝ) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hfb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ x y, |f x - f y| ≤ L * euclDist x y) :
    gaussIsoProfile (∫ x, f x ∂(gaussianRealPi d)) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + L ^ 2) ∂(gaussianRealPi d) := by
  by_cases hL0 : L = 0
  · subst hL0
    have hconst : f = fun _ ↦ f 0 := funext fun x ↦ by
      have h0 : |f x - f 0| ≤ 0 := by simpa using hlip x 0
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst, integral_const, integral_const]
    simp [Real.sqrt_sq (gaussIsoProfile_nonneg _)]
  have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hf_cont : Continuous f := continuous_of_euclLip hL_pos hlip
  have hf_m : Measurable f := hf_cont.measurable
  have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hfb x).1]; exact (hfb x).2
  let h : (Fin d → ℝ) → ℝ := fun x ↦ f x / L
  have hh_bd : ∀ x, 0 ≤ h x ∧ h x ≤ 1 / L := fun x ↦
    ⟨div_nonneg (hfb x).1 hL_pos.le, div_le_div_of_nonneg_right (hfb x).2 hL_pos.le⟩
  have hh_lip : ∀ x y, |h x - h y| ≤ euclDist x y := fun x y ↦ by
    dsimp only [h]; rw [← sub_div, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
    simpa [mul_comm] using hlip x y
  have hstep : ∀ δ : ℝ, 0 < δ →
      gaussIsoProfile (∫ x, ouSemigroupPi d δ f x ∂(gaussianRealPi d)) ≤
        ∫ x, Real.sqrt ((gaussIsoProfile (ouSemigroupPi d δ f x)) ^ 2 + L ^ 2)
          ∂(gaussianRealPi d) := fun δ hδ ↦ by
    obtain ⟨g1h, g2h, hgh_m, hg1h_m, hg2h_m, hgh_bd, hg1h_d, hg2h_d, hg1h_le, hg2h_bd, hgradh⟩ :=
      ouSemigroupPi_lip1_smooth (div_pos one_pos hL_pos) hδ hh_bd hh_lip
    have hg_eq : ouSemigroupPi d δ f = fun x ↦ L * ouSemigroupPi d δ h x := funext fun x ↦ by
      dsimp only [ouSemigroupPi, h]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      field_simp [hL_pos.ne']
    let g1 : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ L * g1h i x
    let g2 : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ L * g2h i x
    have hg_m : Measurable (ouSemigroupPi d δ f) := by
      rw [hg_eq]; exact measurable_const.mul hgh_m
    have hg_bd : ∀ x, 0 ≤ ouSemigroupPi d δ f x ∧ ouSemigroupPi d δ f x ≤ 1 := fun x ↦ by
      rw [hg_eq]; dsimp only
      exact ⟨mul_nonneg hL_pos.le (hgh_bd x).1, by
        have := mul_le_mul_of_nonneg_left (hgh_bd x).2 hL_pos.le
        simpa [hL_pos.ne'] using this⟩
    have hbob := bobkov_gaussian_functional_ineq d
      (f := ouSemigroupPi d δ f) (f' := g1) (f'' := g2)
      hg_m
      (fun i x ↦ by
        rw [hg_eq]; exact (hg1h_d i x).const_mul L)
      (fun i x ↦ (hg2h_d i x).const_mul L)
      (fun i ↦ measurable_const.mul (hg1h_m i))
      (fun i ↦ measurable_const.mul (hg2h_m i))
      (C₁ := L * Real.exp (-δ))
      (C₂ := L * (2 * (Real.exp (-δ) / Real.sqrt (1 - Real.exp (-2 * δ))) ^ 2 * (1 / L)))
      hg_bd
      (fun i x ↦ by
        dsimp only [g1]; rw [abs_mul, abs_of_pos hL_pos]
        exact mul_le_mul_of_nonneg_left (hg1h_le i x) hL_pos.le)
      (fun i x ↦ by
        dsimp only [g2]; rw [abs_mul, abs_of_pos hL_pos]
        exact mul_le_mul_of_nonneg_left (hg2h_bd i x) hL_pos.le)
    refine hbob.trans (integral_mono
      (bdd_int_g _ (Real.continuous_sqrt.measurable.comp
        (((measurable_gaussIsoProfile.comp hg_m).pow_const 2).add
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_const.mul (hg1h_m i)).pow_const 2)))
        (B := (Real.sqrt (2 * Real.pi))⁻¹ + L) fun x ↦ by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          have hsum : ∑ i : Fin d, (g1 i x) ^ 2 ≤ L ^ 2 := by
            rw [show ∑ i : Fin d, (g1 i x) ^ 2 = L ^ 2 * ∑ i : Fin d, (g1h i x) ^ 2 by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [g1]; ring]
            exact mul_le_of_le_one_right (sq_nonneg L) (hgradh x)
          refine (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _)
            (gaussIsoProfile_le_max _) 2) hsum)).trans
            (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
          nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity])
      (bdd_int_g _ (Real.continuous_sqrt.measurable.comp
        (((measurable_gaussIsoProfile.comp hg_m).pow_const 2).add measurable_const))
        (B := (Real.sqrt (2 * Real.pi))⁻¹ + L) fun x ↦ by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          refine (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _)
            (gaussIsoProfile_le_max _) 2) le_rfl)).trans
            (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
          nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity])
      fun x ↦ Real.sqrt_le_sqrt (add_le_add le_rfl (by
        rw [show ∑ i : Fin d, (g1 i x) ^ 2 = L ^ 2 * ∑ i : Fin d, (g1h i x) ^ 2 by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [g1]; ring]
        exact mul_le_of_le_one_right (sq_nonneg L) (hgradh x))))
  have hg_m_all : ∀ δ : ℝ, Measurable (ouSemigroupPi d δ f) := fun δ ↦
    (StronglyMeasurable.integral_prod_right (f := fun (x z : Fin d → ℝ) ↦
      f (fun j ↦ Real.exp (-δ) * x j + Real.sqrt (1 - Real.exp (-2 * δ)) * z j))
      (hf_m.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable)
      |>.measurable
  have hg_pt : ∀ x : Fin d → ℝ,
      Tendsto (fun δ : ℝ ↦ ouSemigroupPi d δ f x) (𝓝[>] 0) (𝓝 (f x)) := fun x ↦ by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := gaussianRealPi d) (l := 𝓝[>] (0 : ℝ))
      (F := fun δ z ↦ f (fun j ↦ Real.exp (-δ) * x j +
        Real.sqrt (1 - Real.exp (-2 * δ)) * z j))
      (f := fun _ ↦ f x) (bound := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun δ ↦ (hf_m.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const (a := Real.exp (-δ) * x j)).add
          ((measurable_const (a := Real.sqrt (1 - Real.exp (-2 * δ)))).mul
            (measurable_pi_apply j)))).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hf_abs _)
      (integrable_const _) (ae_of_all _ fun z ↦ by
        have hcont : Continuous (fun δ : ℝ ↦
            f (fun j ↦ Real.exp (-δ) * x j + Real.sqrt (1 - Real.exp (-2 * δ)) * z j)) :=
          hf_cont.comp (continuous_pi fun j ↦
            ((Real.continuous_exp.comp continuous_neg).mul continuous_const).add
            ((Real.continuous_sqrt.comp (continuous_const.sub
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
              continuous_const))
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    simpa [ouSemigroupPi, neg_mul] using ht
  have hmean_lim : Tendsto (fun δ : ℝ ↦ ∫ x, ouSemigroupPi d δ f x ∂(gaussianRealPi d))
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂(gaussianRealPi d))) :=
    tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun δ ↦ (hg_m_all δ).aestronglyMeasurable)
      (Eventually.of_forall fun δ ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        refine abs_integral_le_integral_abs.trans
          ((integral_mono (bdd_int_g _ (hf_m.comp (measurable_pi_iff.mpr fun j ↦
            (measurable_const (a := Real.exp (-δ) * x j)).add
              ((measurable_const (a := Real.sqrt (1 - Real.exp (-2 * δ)))).mul
                (measurable_pi_apply j)))) fun _ ↦ hf_abs _).abs
            (integrable_const 1) fun _ ↦ hf_abs _).trans_eq (by simp)))
      (integrable_const _) (ae_of_all _ hg_pt)
  have hL_lim : Tendsto (fun δ : ℝ ↦
      gaussIsoProfile (∫ x, ouSemigroupPi d δ f x ∂(gaussianRealPi d)))
      (𝓝[>] 0) (𝓝 (gaussIsoProfile (∫ x, f x ∂(gaussianRealPi d)))) :=
    continuous_gaussIsoProfile.continuousAt.tendsto.comp hmean_lim
  have hR_lim : Tendsto (fun δ : ℝ ↦
      ∫ x, Real.sqrt ((gaussIsoProfile (ouSemigroupPi d δ f x)) ^ 2 + L ^ 2) ∂(gaussianRealPi d))
      (𝓝[>] 0) (𝓝 (∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + L ^ 2) ∂(gaussianRealPi d))) :=
    tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹ + L)
      (Eventually.of_forall fun δ ↦ (Real.continuous_sqrt.measurable.comp
        (((measurable_gaussIsoProfile.comp (hg_m_all δ)).pow_const 2).add
          measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (gaussIsoProfile_nonneg _)
          (gaussIsoProfile_le_max _) 2) le_rfl)).trans
          (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity])
      (integrable_const _) (ae_of_all _ fun x ↦
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (((continuous_gaussIsoProfile.continuousAt.tendsto.comp (hg_pt x)).pow 2).add
            tendsto_const_nhds))
  exact le_of_tendsto_of_tendsto hL_lim hR_lim (by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) using hstep δ hδ)

/-- **Gaussian Median Concentration Inequality** (strict tail, valid for all `r ≥ 0`):
for any `L`-Lipschitz `f : (Fin d → ℝ) → ℝ` (`L > 0`) with median `m` (`γ_d({f ≤ m}) ≥ 1 / 2`)
and any `r ≥ 0`, `γ_d({f > m + r}) ≤ 1 - Φ(r / L)`.
Adapted from [sudakovtsirelson1974]; differs from the cited statement in formalization scope. -/
@[main_result, cite sudakovtsirelson1974
  "Gaussian concentration for Lipschitz functions" (relation := adapted)]
theorem gaussian_lipschitz_concentration (d : ℕ) {f : (Fin d → ℝ) → ℝ} {L m r : ℝ}
    (hL : 0 < L) (hr : 0 ≤ r)
    (hlip : ∀ x y, |f x - f y| ≤ L * euclDist x y)
    (hmed : (1 / 2 : ℝ) ≤ (gaussianRealPi d).real {x | f x ≤ m}) :
    (gaussianRealPi d).real {x | m + r < f x} ≤ 1 - stdGaussCDF (r / L) := by
  have hcont : Continuous f := continuous_of_euclLip hL hlip
  let A : Set (Fin d → ℝ) := {x | f x ≤ m}
  have hA_meas : MeasurableSet A := (isClosed_le hcont continuous_const).measurableSet
  by_cases hA1 : (gaussianRealPi d).real A = 1
  · have hsub : {x | m + r < f x} ⊆ Aᶜ := fun x hx ↦
      show ¬(f x ≤ m) by linarith [show m + r < f x from hx, hr]
    have hAc : (gaussianRealPi d).real Aᶜ = 0 := by
      rw [measureReal_compl hA_meas, hA1, probReal_univ, sub_self]
    have h0 : (gaussianRealPi d).real {x | m + r < f x} ≤ 0 :=
      (MeasureTheory.measureReal_mono hsub).trans_eq hAc
    linarith [(stdGaussCDF_mem_Ioo (r / L)).2]
  · have hA_hi : (gaussianRealPi d).real A < 1 :=
      lt_of_le_of_ne ((MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq
        probReal_univ) hA1
    have hA_lo : 0 < (gaussianRealPi d).real A := lt_of_lt_of_le (by norm_num) hmed
    have hinv_nn : 0 ≤ stdGaussInvCDF ((gaussianRealPi d).real A) := by
      rw [← stdGaussInvCDF_half]
      exact strictMonoOn_stdGaussInvCDF.monotoneOn (by norm_num) ⟨hA_lo, hA_hi⟩ hmed
    by_cases hr0 : r = 0
    · subst hr0; rw [zero_div, stdGaussCDF_zero]
      have hdisj : Disjoint A {x | m + 0 < f x} :=
        Set.disjoint_left.mpr fun x hxA hx ↦ by
          linarith [show f x ≤ m from hxA, show m + 0 < f x from hx]
      have hsum : (gaussianRealPi d).real A + (gaussianRealPi d).real {x | m + 0 < f x} ≤ 1 := by
        rw [← measureReal_union hdisj (isOpen_lt continuous_const hcont).measurableSet]
        exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith
    have happrox : ∀ r' ∈ Set.Ioo (0 : ℝ) (r / L),
        (gaussianRealPi d).real {x | m + r < f x} ≤ 1 - stdGaussCDF r' := fun r' hr' ↦ by
      have hiso := gaussian_isoperimetry_halfspace d hA_meas hA_lo hA_hi hr'.1.le
      have hdisj : Disjoint (euclThickening A r') {x | m + r < f x} :=
        Set.disjoint_left.mpr fun x ⟨y, hyA, hdy⟩ hx ↦ by
          have h1 : f x ≤ f y + L * r' := by
            linarith [(abs_le.mp (hlip x y)).2, mul_le_mul_of_nonneg_left hdy hL.le]
          have h2 : L * r' < r := (lt_div_iff₀' hL).mp hr'.2
          linarith [show f y ≤ m from hyA, show m + r < f x from hx]
      have hsum : (gaussianRealPi d).real (euclThickening A r') +
          (gaussianRealPi d).real {x | m + r < f x} ≤ 1 := by
        rw [← measureReal_union hdisj (isOpen_lt continuous_const hcont).measurableSet]
        exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hmono : stdGaussCDF r' ≤ stdGaussCDF (stdGaussInvCDF ((gaussianRealPi d).real A) + r') :=
        strictMono_stdGaussCDF.monotone (by linarith)
      linarith
    have ht_rhs : Tendsto (fun r' : ℝ ↦ 1 - stdGaussCDF r') (𝓝[<] (r / L))
        (𝓝 (1 - stdGaussCDF (r / L))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((continuous_stdGaussCDF.continuousAt (x := r / L)).tendsto.mono_left nhdsWithin_le_nhds)
    exact ge_of_tendsto ht_rhs (by
      filter_upwards [Ioo_mem_nhdsLT (div_pos (lt_of_le_of_ne hr (Ne.symm hr0)) hL)] with r' hr'
      exact happrox r' hr')

/-- Closed-tail Gaussian median concentration (`r > 0`):
`γ_d({f ≥ m + r}) ≤ 1 - Φ(r / L)`. -/
theorem gaussian_lipschitz_concentration_ge (d : ℕ) {f : (Fin d → ℝ) → ℝ} {L m r : ℝ}
    (hL : 0 < L) (hr : 0 < r)
    (hlip : ∀ x y, |f x - f y| ≤ L * euclDist x y)
    (hmed : (1 / 2 : ℝ) ≤ (gaussianRealPi d).real {x | f x ≤ m}) :
    (gaussianRealPi d).real {x | m + r ≤ f x} ≤ 1 - stdGaussCDF (r / L) := by
  have happrox : ∀ r' ∈ Set.Ioo (0 : ℝ) r,
      (gaussianRealPi d).real {x | m + r ≤ f x} ≤ 1 - stdGaussCDF (r' / L) := fun r' hr' ↦
    (MeasureTheory.measureReal_mono fun x hx ↦
      show m + r' < f x by linarith [show m + r ≤ f x from hx, hr'.2]).trans
      (gaussian_lipschitz_concentration d hL hr'.1.le hlip hmed)
  have ht_rhs : Tendsto (fun r' : ℝ ↦ 1 - stdGaussCDF (r' / L)) (𝓝[<] r)
      (𝓝 (1 - stdGaussCDF (r / L))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((continuous_stdGaussCDF.continuousAt (x := r / L)).tendsto.comp
        ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const L))
  exact ge_of_tendsto ht_rhs (by
    filter_upwards [Ioo_mem_nhdsLT hr] with r' hr' using happrox r' hr')

end OptimizationDynamics.Probability.BobkovGaussianIsoperimetry
