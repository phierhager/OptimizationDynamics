/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance

/-!
# Extended free-energy functionals on Polish and Euclidean spaces (`23.12`)

Constructs and analyzes combined extended free-energy functionals
`F(μ) = ∫⁻ V dμ + (1/2) ∬⁻ W d(μ × μ) + β * klDiv μ ref` on general Polish spaces `X`
with arbitrary `ℝ≥0∞`-valued lower-semicontinuous potentials `V` and interaction kernels `W`,
and relative entropy `klDiv μ ref` with respect to an arbitrary reference probability `ref`
(including `stdGaussian E` on `EuclideanSpace ℝ (Fin d)` for Boltzmann–Gibbs free energies).

Main results (`23.12`):
- `continuous_probabilityMeasure_prod` and `extended_interaction_energy_lower_semicontinuous`:
  weak continuity of product probability measures and weak lower semicontinuity of extended
  interaction energy `μ ↦ (1/2) ∬⁻ W d(μ × μ)` on second-countable metric Borel spaces.
- `donsker_varadhan_variational_formula`: Donsker–Varadhan duality
  `klDiv μ ref = ⨆ g : X →ᵇ ℝ, ENNReal.ofReal (∫ g dμ - log ∫ exp g dref)`
  on arbitrary pseudometric Borel spaces.
- `kl_div_lower_semicontinuous` and `kl_div_compact_sublevels`: weak lower semicontinuity
  of `klDiv · ref` and weak compactness of every finite `klDiv` sublevel on Polish spaces.
- `kl_div_strict_convex`: strict linear-mixture convexity of `klDiv · ref` on arbitrary
  measurable spaces.
- `extended_free_energy_lsc_and_coercive`: weak lower semicontinuity, compact
  finite sublevels, and second-moment coercivity for the full combined extended free energy.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics

section ProductContinuity

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Forming product probability measures is weakly continuous on second-countable pseudometrizable
spaces (`23.12`). -/
theorem continuous_probabilityMeasure_prod :
    Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      ((p.1 : Measure X).prod (p.2 : Measure X)).toProbabilityMeasure) := by
  have h_eq : (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      ((p.1 : Measure X).prod (p.2 : Measure X)).toProbabilityMeasure) =
      fun p ↦ p.1.prod p.2 := by
    funext p
    apply Subtype.ext
    simp
  rw [h_eq]
  exact ProbabilityMeasure.continuous_prod

/-- Weak convergence of product probability measures from convergence of the factors on any
second-countable pseudometrizable space (`23.12`). -/
theorem tendsto_probabilityMeasure_prod {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun i ↦ ((μs i : Measure X).prod (νs i : Measure X)).toProbabilityMeasure)
      l (𝓝 (((μ : Measure X).prod (ν : Measure X)).toProbabilityMeasure)) :=
  (continuous_probabilityMeasure_prod.tendsto (μ, ν)).comp (hμ.prodMk_nhds hν)

end ProductContinuity

section ExtendedPotentialAndInteraction

variable {X : Type*}

/-- Extended nonnegative potential energy `∫⁻ x, V x ∂μ` allowing `+∞` (hard constraints). -/
def extendedPotentialEnergyENNReal [MeasurableSpace X] (V : X → ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, V x ∂μ

/-- Extended nonnegative interaction energy `(1 / 2) ∬⁻ W p ∂(μ × μ)`. -/
def extendedInteractionEnergy [MeasurableSpace X] (W : X × X → ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ p : X × X, W p ∂(μ.prod μ)

variable [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X]

/-- Any lower-semicontinuous `ℝ≥0∞`-valued potential induces a weakly lower-semicontinuous
extended potential energy on `ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_extendedPotentialEnergyENNReal {V : X → ℝ≥0∞}
    (hV : LowerSemicontinuous V) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦
      extendedPotentialEnergyENNReal V (μ : Measure X)) :=
  lowerSemicontinuous_lintegral_probability hV

/-- Any lower-semicontinuous `ℝ≥0∞`-valued interaction kernel induces a weakly
lower-semicontinuous extended interaction energy on `ProbabilityMeasure X` (`23.12`). -/
@[main_result, folklore]
theorem extended_interaction_energy_lower_semicontinuous {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦
      extendedInteractionEnergy W (μ : Measure X)) := by
  have hprod : Continuous (fun μ : ProbabilityMeasure X ↦
      ((μ : Measure X).prod (μ : Measure X)).toProbabilityMeasure) :=
    continuous_probabilityMeasure_prod.comp (continuous_id.prodMk continuous_id)
  have hl : LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦
      ∫⁻ p : X × X, W p ∂((μ : Measure X).prod (μ : Measure X))) :=
    (lowerSemicontinuous_lintegral_probability hW).comp hprod
  exact (ENNReal.continuous_const_mul (a := (1 / 2 : ℝ≥0∞)) (by simp)).comp_lowerSemicontinuous hl
    (fun _ _ h ↦ mul_le_mul_right h (1 / 2 : ℝ≥0∞))

end ExtendedPotentialAndInteraction

section DonskerVaradhanAndKL

/-- Elementary Young inequality for `klFun x = x log x + 1 - x`: for all `a ≥ 0` and `y : ℝ`,
`a * y - (exp y - 1) ≤ klFun a`. -/
lemma mul_sub_exp_le_klFun {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    a * y - (Real.exp y - 1) ≤ klFun a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [klFun_zero]
    linarith [Real.exp_pos y]
  · have hpos : 0 ≤ a / Real.exp y := div_nonneg ha (Real.exp_pos y).le
    have hkl : 0 ≤ Real.exp y * klFun (a / Real.exp y) :=
      mul_nonneg (Real.exp_pos y).le (klFun_nonneg hpos)
    have hid : Real.exp y * klFun (a / Real.exp y) = klFun a + (Real.exp y - 1) - a * y := by
      rw [klFun_apply, klFun_apply, Real.log_div ha_pos.ne' (Real.exp_pos y).ne', Real.log_exp]
      have hexp : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
      field_simp [hexp]
      ring
    linarith

private lemma abs_clamp_sub_le {a b x y : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    |x - max a (min b y)| ≤ |x - y| := by
  rcases le_total y a with hya | hya
  · rw [min_eq_right (hya.trans (hxa.trans hxb)), max_eq_left hya]
    rw [abs_of_nonneg (sub_nonneg.mpr hxa), abs_of_nonneg (sub_nonneg.mpr (hya.trans hxa))]
    linarith
  · rcases le_total b y with hby | hyb
    · rw [min_eq_left hby, max_eq_right (hxa.trans hxb)]
      rw [abs_of_nonpos (sub_nonpos.mpr hxb), abs_of_nonpos (sub_nonpos.mpr (hxb.trans hby))]
      linarith
    · rw [min_eq_right hyb, max_eq_right hya]

private lemma boundedContinuous_clamp_approx {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ x, a ≤ f x ∧ f x ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ᵇ ℝ, (∀ x, a ≤ g x ∧ g x ≤ b) ∧
      (∫ x, |f x - g x| ∂μ) ≤ ε ∧ (∫ x, |f x - g x| ∂ν) ≤ ε := by
  let ρ := μ + ν
  have hρ_int : Integrable f ρ :=
    Integrable.of_mem_Icc a b hf_meas.aemeasurable (.of_forall hf_bd)
  obtain ⟨g₀, hg₀_int, _⟩ := hρ_int.exists_boundedContinuous_integral_sub_le hε
  let gFun : C(X, ℝ) := ⟨fun x ↦ max a (min b (g₀ x)), by fun_prop⟩
  have hg_bd : ∀ x, a ≤ gFun x ∧ gFun x ≤ b := fun x ↦ by
    dsimp only [gFun]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  let B : ℝ := max |a| |b|
  have hg_norm : ∀ x, ‖gFun x‖ ≤ B := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hg_bd x
    have haB : -B ≤ a := neg_le_of_abs_le (le_max_left _ _)
    have hbB : b ≤ B := (le_abs_self b).trans (le_max_right _ _)
    exact ⟨haB.trans h1.1, h1.2.trans hbB⟩
  have hg_diam : ∀ x y, dist (gFun x) (gFun y) ≤ 2 * B := fun x y ↦ by
    have h1 : ‖gFun x‖ ≤ B := hg_norm x
    have h2 : ‖gFun y‖ ≤ B := hg_norm y
    rw [Real.dist_eq, Real.norm_eq_abs] at *
    have h3 : |gFun x - gFun y| ≤ |gFun x| + |gFun y| := by
      simpa [abs_neg] using abs_sub (gFun x) (gFun y)
    linarith
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound gFun (2 * B) hg_diam
  have hg_bd' : ∀ x, a ≤ g x ∧ g x ≤ b := hg_bd
  have h_pt : ∀ x, |f x - g x| ≤ ‖f x - g₀ x‖ := fun x ↦ by
    change |f x - max a (min b (g₀ x))| ≤ |f x - g₀ x|
    exact abs_clamp_sub_le (hf_bd x).1 (hf_bd x).2
  have hg_int_ρ : Integrable (fun x ↦ |f x - g x|) ρ :=
    Integrable.of_mem_Icc 0 (b - a)
      (continuous_abs.measurable.comp (hf_meas.sub g.continuous.measurable)).aemeasurable
      (.of_forall fun x ↦ ⟨abs_nonneg _, by
        rw [abs_le]
        constructor <;> linarith [(hf_bd x).1, (hf_bd x).2, (hg_bd' x).1, (hg_bd' x).2]⟩)
  have h_le_ρ : (∫ x, |f x - g x| ∂ρ) ≤ ε := by
    have hmono : (∫ x, |f x - g x| ∂ρ) ≤ ∫ x, ‖f x - g₀ x‖ ∂ρ :=
      integral_mono hg_int_ρ (hρ_int.sub (g₀.integrable ρ)).norm h_pt
    exact hmono.trans hg₀_int
  have h_split : (∫ x, |f x - g x| ∂ρ) =
      (∫ x, |f x - g x| ∂μ) + (∫ x, |f x - g x| ∂ν) :=
    integral_add_measure (hg_int_ρ.mono_measure (Measure.le_add_right le_rfl))
      (hg_int_ρ.mono_measure (Measure.le_add_left le_rfl))
  have hnn1 : 0 ≤ ∫ x, |f x - g x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hnn2 : 0 ≤ ∫ x, |f x - g x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  exact ⟨g, hg_bd, by linarith, by linarith⟩

private lemma abs_exp_sub_exp_le_of_le {M x y : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  suffices h : ∀ a b : ℝ, a ≤ b → b ≤ M → Real.exp b - Real.exp a ≤ Real.exp M * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h x y hxy hy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h y x hyx hx
  intro a b hab hbM
  have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
  have hid : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  calc Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := hid
    _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
    _ ≤ Real.exp M * (b - a) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbM) (by linarith)

private lemma donsker_varadhan_approx_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ref : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ref]
    {K : ℝ} (hK : 0 ≤ K) {f : X → ℝ} (hf_m : Measurable f)
    (hf_bd : ∀ x, -K ≤ f x ∧ f x ≤ K) :
    ENNReal.ofReal (∫ x, f x ∂μ - Real.log (∫ x, Real.exp (f x) ∂ref)) ≤
      ⨆ g : X →ᵇ ℝ, ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ref)) := by
  let S : ℝ≥0∞ := ⨆ g : X →ᵇ ℝ,
    ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ref))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let δ : ℝ := min ((ε : ℝ) / 2) (((ε : ℝ) / 2) * Real.exp (-2 * K))
  have hδ : 0 < δ := lt_min (by positivity) (mul_pos (by positivity) (Real.exp_pos _))
  obtain ⟨g, hg_bd, hg_μ, hg_ref⟩ :=
    boundedContinuous_clamp_approx μ ref (by linarith) hf_m hf_bd hδ
  have hf_int : Integrable f μ :=
    Integrable.of_mem_Icc (-K) K hf_m.aemeasurable (.of_forall hf_bd)
  have h_int_diff : (∫ x, f x ∂μ) - (∫ x, g x ∂μ) ≤ (ε : ℝ) / 2 := by
    calc (∫ x, f x ∂μ) - (∫ x, g x ∂μ)
        = ∫ x, (f x - g x) ∂μ := (integral_sub hf_int (g.integrable μ)).symm
      _ ≤ ∫ x, |f x - g x| ∂μ :=
          integral_mono (hf_int.sub (g.integrable μ))
            ((hf_int.sub (g.integrable μ)).abs) (fun _ ↦ le_abs_self _)
      _ ≤ δ := hg_μ
      _ ≤ (ε : ℝ) / 2 := min_le_left _ _
  let expF : X → ℝ := fun x ↦ Real.exp (f x)
  let expG : X → ℝ := fun x ↦ Real.exp (g x)
  have hexpF_int : Integrable expF ref :=
    Integrable.of_mem_Icc (Real.exp (-K)) (Real.exp K)
      (Real.continuous_exp.measurable.comp hf_m).aemeasurable
      (.of_forall fun x ↦ ⟨Real.exp_le_exp.mpr (hf_bd x).1, Real.exp_le_exp.mpr (hf_bd x).2⟩)
  have hexpG_int : Integrable expG ref :=
    Integrable.of_mem_Icc (Real.exp (-K)) (Real.exp K)
      (Real.continuous_exp.measurable.comp g.continuous.measurable).aemeasurable
      (.of_forall fun x ↦ ⟨Real.exp_le_exp.mpr (hg_bd x).1, Real.exp_le_exp.mpr (hg_bd x).2⟩)
  have hA_pos : 0 < ∫ x, expF x ∂ref := by
    have h1 : Real.exp (-K) ≤ ∫ x, expF x ∂ref := by
      simpa using integral_mono (integrable_const (Real.exp (-K))) hexpF_int
        (fun x ↦ Real.exp_le_exp.mpr (hf_bd x).1)
    exact (Real.exp_pos _).trans_le h1
  have hB_pos : 0 < ∫ x, expG x ∂ref := by
    have h1 : Real.exp (-K) ≤ ∫ x, expG x ∂ref := by
      simpa using integral_mono (integrable_const (Real.exp (-K))) hexpG_int
        (fun x ↦ Real.exp_le_exp.mpr (hg_bd x).1)
    exact (Real.exp_pos _).trans_le h1
  have hexp_diff : |(∫ x, expG x ∂ref) - (∫ x, expF x ∂ref)| ≤ Real.exp K * δ := by
    have h_bd_int : Integrable (fun x ↦ Real.exp K * |f x - g x|) ref :=
      Integrable.of_mem_Icc 0 (Real.exp K * (2 * K))
        (measurable_const.mul
          (continuous_abs.measurable.comp (hf_m.sub g.continuous.measurable))).aemeasurable
        (.of_forall fun x ↦ ⟨mul_nonneg (Real.exp_pos _).le (abs_nonneg _),
          mul_le_mul_of_nonneg_left (by
            rw [abs_le]
            constructor <;> linarith [(hf_bd x).1, (hf_bd x).2, (hg_bd x).1, (hg_bd x).2])
            (Real.exp_pos _).le⟩)
    calc |(∫ x, expG x ∂ref) - (∫ x, expF x ∂ref)|
        = |∫ x, (expG x - expF x) ∂ref| := by rw [integral_sub hexpG_int hexpF_int]
      _ ≤ ∫ x, |expG x - expF x| ∂ref := abs_integral_le_integral_abs
      _ ≤ ∫ x, Real.exp K * |f x - g x| ∂ref :=
          integral_mono (hexpG_int.sub hexpF_int).abs h_bd_int fun x ↦ by
            rw [abs_sub_comm (f x) (g x)]
            exact abs_exp_sub_exp_le_of_le (hg_bd x).2 (hf_bd x).2
      _ = Real.exp K * ∫ x, |f x - g x| ∂ref := integral_const_mul _ _
      _ ≤ Real.exp K * δ := mul_le_mul_of_nonneg_left hg_ref (Real.exp_pos _).le
  have hlog_diff : Real.log (∫ x, expG x ∂ref) - Real.log (∫ x, expF x ∂ref) ≤ (ε : ℝ) / 2 := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hB_pos hA_pos)
    rw [Real.log_div hB_pos.ne' hA_pos.ne'] at hdiv
    have hA_ge : Real.exp (-K) ≤ ∫ x, expF x ∂ref := by
      simpa using integral_mono (integrable_const (Real.exp (-K))) hexpF_int
        (fun x ↦ Real.exp_le_exp.mpr (hf_bd x).1)
    have h1 : ((∫ x, expG x ∂ref) - (∫ x, expF x ∂ref)) / (∫ x, expF x ∂ref) ≤
        Real.exp (2 * K) * δ := by
      calc ((∫ x, expG x ∂ref) - (∫ x, expF x ∂ref)) / (∫ x, expF x ∂ref)
          ≤ |(∫ x, expG x ∂ref) - (∫ x, expF x ∂ref)| / Real.exp (-K) := by
            gcongr
            exact le_abs_self _
        _ ≤ (Real.exp K * δ) / Real.exp (-K) := by gcongr
        _ = Real.exp (2 * K) * δ := by
            rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_right_comm, ← Real.exp_add]
            ring_nf
    have h2 : (∫ x, expG x ∂ref) / (∫ x, expF x ∂ref) - 1 =
        ((∫ x, expG x ∂ref) - (∫ x, expF x ∂ref)) / (∫ x, expF x ∂ref) := by
      field_simp [hA_pos.ne']
    have h3 : Real.exp (2 * K) * δ ≤ (ε : ℝ) / 2 := by
      calc Real.exp (2 * K) * δ
          ≤ Real.exp (2 * K) * (((ε : ℝ) / 2) * Real.exp (-2 * K)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ = (Real.exp (2 * K) * Real.exp (-2 * K)) * ((ε : ℝ) / 2) := by ring
        _ = (ε : ℝ) / 2 := by
            rw [← Real.exp_add, show 2 * K + -2 * K = 0 by ring, Real.exp_zero, one_mul]
    linarith
  have hS_g : ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, expG x ∂ref)) ≤ S :=
    le_iSup (fun h : X →ᵇ ℝ ↦
      ENNReal.ofReal (∫ x, h x ∂μ - Real.log (∫ x, Real.exp (h x) ∂ref))) g
  calc ENNReal.ofReal (∫ x, f x ∂μ - Real.log (∫ x, expF x ∂ref))
      ≤ ENNReal.ofReal ((∫ x, g x ∂μ - Real.log (∫ x, expG x ∂ref)) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, expG x ∂ref)) + ENNReal.ofReal ε :=
        ENNReal.ofReal_add_le
    _ ≤ S + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add hS_g le_rfl

private lemma integral_rnDeriv_mul {X : Type*} [MeasurableSpace X]
    (μ ref : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ref] (hac : μ ≪ ref)
    {f : X → ℝ} :
    (∫ x, f x ∂μ) = ∫ x, (μ.rnDeriv ref x).toReal * f x ∂ref :=
  (integral_rnDeriv_smul hac).symm

private lemma lintegral_rnDeriv_toReal_eq {X : Type*} [MeasurableSpace X]
    (μ ref : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ref] (hac : μ ≪ ref) :
    (∫ x, (μ.rnDeriv ref x).toReal ∂ref) = 1 := by
  have h1 := integral_rnDeriv_mul μ ref hac (f := fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at h1
  exact h1.symm

/-- **Donsker–Varadhan variational formula (`23.12`).**
On any pseudometric Borel space `X`, for any probability measures `μ` and `ref`,
`klDiv μ ref = ⨆ g : X →ᵇ ℝ, ENNReal.ofReal (∫ g dμ - log ∫ exp g dref)`. -/
@[main_result, folklore]
theorem donsker_varadhan_variational_formula {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ref : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ref] :
    klDiv μ ref = ⨆ g : X →ᵇ ℝ,
      ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ref)) := by
  let S : ℝ≥0∞ := ⨆ g : X →ᵇ ℝ,
    ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ref))
  refine le_antisymm ?_ (iSup_le fun g ↦ ?_)
  · by_cases hac : μ ≪ ref
    · let u : X → ℝ := fun x ↦ (μ.rnDeriv ref x).toReal
      have hu_meas : Measurable u := (μ.measurable_rnDeriv ref).ennreal_toReal
      have hu_nn : ∀ x, 0 ≤ u x := fun _ ↦ ENNReal.toReal_nonneg
      have hu_int : Integrable u ref := Measure.integrable_toReal_rnDeriv
      have h_with : ref.withDensity (μ.rnDeriv ref) = μ := Measure.withDensity_rnDeriv_eq μ ref hac
      have hu_sum : (∫ x, u x ∂ref) = 1 := lintegral_rnDeriv_toReal_eq μ ref hac
      let fK : ℕ → X → ℝ := fun K x ↦
        if u x = 0 then -(K : ℝ) else max (-(K : ℝ)) (min (K : ℝ) (Real.log (u x)))
      have hfK_meas : ∀ K, Measurable (fK K) := fun K ↦
        Measurable.ite (hu_meas (MeasurableSet.singleton 0)) measurable_const
          (measurable_const.max (measurable_const.min (Real.measurable_log.comp hu_meas)))
      have hfK_bd : ∀ (K : ℕ) (x : X), -(K : ℝ) ≤ fK K x ∧ fK K x ≤ K := fun K x ↦ by
        dsimp only [fK]
        split_ifs
        · exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) K]⟩
        · exact ⟨le_max_left _ _,
            max_le (by linarith [Nat.cast_nonneg (α := ℝ) K]) (min_le_left _ _)⟩
      have hfK_exp : ∀ K : ℕ, Real.log (∫ x, Real.exp (fK K x) ∂ref) ≤ Real.exp (-(K : ℝ)) := by
        intro K
        have hexp_le : ∀ x, Real.exp (fK K x) ≤ u x + Real.exp (-(K : ℝ)) := fun x ↦ by
          dsimp only [fK]
          split_ifs with hu0
          · rw [hu0, zero_add]
          · rcases le_total (Real.log (u x)) (-(K : ℝ)) with hle | hge
            · rw [min_eq_right (hle.trans (by linarith [Nat.cast_nonneg (α := ℝ) K])),
                max_eq_left hle]
              linarith [hu_nn x]
            · rw [max_eq_right (le_min (by linarith [Nat.cast_nonneg (α := ℝ) K]) hge)]
              have hu_pos : 0 < u x := lt_of_le_of_ne (hu_nn x) (Ne.symm hu0)
              have h1 : Real.exp (min (K : ℝ) (Real.log (u x))) ≤ u x := by
                calc Real.exp (min (K : ℝ) (Real.log (u x)))
                    ≤ Real.exp (Real.log (u x)) := Real.exp_le_exp.mpr (min_le_right _ _)
                  _ = u x := Real.exp_log hu_pos
              linarith [Real.exp_pos (-(K : ℝ))]
        have hexp_fK_int : Integrable (fun x ↦ Real.exp (fK K x)) ref :=
          Integrable.of_mem_Icc 0 (Real.exp K)
            (Real.continuous_exp.measurable.comp (hfK_meas K)).aemeasurable
            (.of_forall fun x ↦ ⟨(Real.exp_pos _).le,
              Real.exp_le_exp.mpr (hfK_bd K x).2⟩)
        have h_int_le : (∫ x, Real.exp (fK K x) ∂ref) ≤ 1 + Real.exp (-(K : ℝ)) := by
          calc (∫ x, Real.exp (fK K x) ∂ref)
              ≤ ∫ x, (u x + Real.exp (-(K : ℝ))) ∂ref :=
                integral_mono hexp_fK_int (hu_int.add (integrable_const _)) hexp_le
            _ = (∫ x, u x ∂ref) + Real.exp (-(K : ℝ)) := by
                rw [integral_add hu_int (integrable_const _), integral_const]
                simp
            _ = 1 + Real.exp (-(K : ℝ)) := by rw [hu_sum]
        have h_pos : 0 < ∫ x, Real.exp (fK K x) ∂ref := by
          have h1 : Real.exp (-(K : ℝ)) ≤ ∫ x, Real.exp (fK K x) ∂ref := by
            simpa using integral_mono (integrable_const (Real.exp (-(K : ℝ)))) hexp_fK_int
              (fun x ↦ Real.exp_le_exp.mpr (hfK_bd K x).1)
          exact (Real.exp_pos _).trans_le h1
        have hlog := Real.log_le_sub_one_of_pos h_pos
        linarith
      have h_ufK_eq : ∀ K : ℕ, (∫ x, fK K x ∂μ) = ∫ x, u x * fK K x ∂ref := fun K ↦
        integral_rnDeriv_mul μ ref hac
      have h_ufK_ge_neg1 : ∀ K : ℕ, ∀ x, -1 ≤ u x * fK K x := fun K x ↦ by
        dsimp only [fK]
        split_ifs with hu0
        · simp [hu0]
        · have hu_pos : 0 < u x := lt_of_le_of_ne (hu_nn x) (Ne.symm hu0)
          have hkl : 0 ≤ u x * Real.log (u x) + 1 - u x := klFun_nonneg (hu_nn x)
          rcases le_total 1 (u x) with hu1 | hu1
          · have hlog_nn : 0 ≤ Real.log (u x) := Real.log_nonneg hu1
            have hf_nn : 0 ≤ max (-(K : ℝ)) (min (K : ℝ) (Real.log (u x))) :=
              le_max_of_le_right (le_min (by positivity) hlog_nn)
            have := mul_nonneg (hu_nn x) hf_nn
            linarith
          · have hlog_le : Real.log (u x) ≤ 0 := Real.log_nonpos (hu_nn x) hu1
            have hf_ge : Real.log (u x) ≤ max (-(K : ℝ)) (min (K : ℝ) (Real.log (u x))) := by
              rcases le_total (-(K : ℝ)) (Real.log (u x)) with h1 | h1
              · rw [min_eq_right (hlog_le.trans (by positivity)), max_eq_right h1]
              · rw [min_eq_right (hlog_le.trans (by positivity)), max_eq_left h1]
                exact h1
            have := mul_le_mul_of_nonneg_left hf_ge (hu_nn x)
            linarith
      have h_ufK_bd : ∀ K : ℕ, ∀ x, |u x * fK K x| ≤ |u x * Real.log (u x)| + 1 := fun K x ↦ by
        rw [abs_le]
        constructor
        · linarith [h_ufK_ge_neg1 K x, abs_nonneg (u x * Real.log (u x))]
        · dsimp only [fK]
          split_ifs with hu0
          · simp [hu0]
          · rcases le_total 1 (u x) with hu1 | hu1
            · have hf_le : max (-(K : ℝ)) (min (K : ℝ) (Real.log (u x))) ≤ Real.log (u x) :=
                max_le (by linarith [Real.log_nonneg hu1]) (min_le_right _ _)
              calc u x * max (-(K : ℝ)) (min (K : ℝ) (Real.log (u x)))
                  ≤ u x * Real.log (u x) := mul_le_mul_of_nonneg_left hf_le (hu_nn x)
                _ ≤ |u x * Real.log (u x)| + 1 := by linarith [le_abs_self (u x * Real.log (u x))]
            · have hlog_le : Real.log (u x) ≤ 0 := Real.log_nonpos (hu_nn x) hu1
              have hf_le : max (-(K : ℝ)) (min (K : ℝ) (Real.log (u x))) ≤ 0 :=
                max_le (by linarith) (min_le_of_right_le hlog_le)
              have := mul_nonpos_of_nonneg_of_nonpos (hu_nn x) hf_le
              linarith [abs_nonneg (u x * Real.log (u x))]
      have h_ufK_tendsto : ∀ x, Tendsto (fun K : ℕ ↦ u x * fK K x) atTop
          (𝓝 (u x * Real.log (u x))) := fun x ↦ by
        by_cases hu0 : u x = 0
        · simp [fK, hu0]
        · refine tendsto_const_nhds.mul ?_
          have hlog : ∀ᶠ K : ℕ in atTop, fK K x = Real.log (u x) := by
            obtain ⟨N, hN⟩ := exists_nat_gt |Real.log (u x)|
            rw [eventually_atTop]
            refine ⟨N, fun K hK ↦ ?_⟩
            have hK' : |Real.log (u x)| ≤ (K : ℝ) := hN.le.trans (Nat.cast_le.mpr hK)
            rcases abs_le.mp hK' with ⟨h1, h2⟩
            simp only [fK, hu0, ↓reduceIte, min_eq_right h2, max_eq_right h1]
          exact tendsto_const_nhds.congr' (hlog.mono fun _ h ↦ h.symm)
      by_cases hkl : klDiv μ ref = ∞
      · rw [hkl, top_le_iff]
        have h_lint_top : (∫⁻ x, ENNReal.ofReal (max 0 (u x * Real.log (u x))) ∂ref) = ∞ := by
          by_contra hne
          have hkl_le : klDiv μ ref ≤
              (∫⁻ x, ENNReal.ofReal (max 0 (u x * Real.log (u x)) + 1) ∂ref) := by
            rw [klDiv_eq_lintegral_klFun_of_ac hac]
            refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
            change klFun (u x) ≤ max 0 (u x * Real.log (u x)) + 1
            rw [klFun_apply]
            have := le_max_right (0 : ℝ) (u x * Real.log (u x))
            linarith [hu_nn x]
          have h_add_lt : (∫⁻ x, ENNReal.ofReal (max 0 (u x * Real.log (u x)) + 1) ∂ref) < ∞ := by
            calc _ ≤ (∫⁻ x, (ENNReal.ofReal (max 0 (u x * Real.log (u x))) + 1) ∂ref) :=
                  lintegral_mono fun x ↦ by
                    simpa using (ENNReal.ofReal_add_le
                      (p := max 0 (u x * Real.log (u x))) (q := 1))
              _ = (∫⁻ x, ENNReal.ofReal (max 0 (u x * Real.log (u x))) ∂ref) + 1 := by
                  rw [lintegral_add_right _ measurable_const]; simp
              _ < ∞ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENNReal.one_lt_top⟩
          exact (ne_top_of_le_ne_top h_add_lt.ne hkl_le) hkl
        have h_mono : Monotone (fun K : ℕ ↦ fun x : X ↦
            ENNReal.ofReal (max 0 (u x * fK K x))) := fun K₁ K₂ hK x ↦ by
          dsimp only [fK]
          split_ifs with hu0
          · simp [hu0]
          · rcases le_total 1 (u x) with hu1 | hu1
            · have hlog0 : 0 ≤ Real.log (u x) := Real.log_nonneg hu1
              have hK1_le : -(K₁ : ℝ) ≤ min (K₁ : ℝ) (Real.log (u x)) :=
                le_min (by linarith [Nat.cast_nonneg (α := ℝ) K₁])
                  (by linarith [Nat.cast_nonneg (α := ℝ) K₁])
              have hK2_le : -(K₂ : ℝ) ≤ min (K₂ : ℝ) (Real.log (u x)) :=
                le_min (by linarith [Nat.cast_nonneg (α := ℝ) K₂])
                  (by linarith [Nat.cast_nonneg (α := ℝ) K₂])
              rw [max_eq_right hK1_le, max_eq_right hK2_le]
              exact ENNReal.ofReal_le_ofReal (max_le_max le_rfl
                (mul_le_mul_of_nonneg_left (min_le_min (Nat.cast_le.mpr hK) le_rfl) (hu_nn x)))
            · have hlog_le : Real.log (u x) ≤ 0 := Real.log_nonpos (hu_nn x) hu1
              have hf₁ : u x * max (-(K₁ : ℝ)) (min (K₁ : ℝ) (Real.log (u x))) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (hu_nn x)
                  (max_le (by linarith [Nat.cast_nonneg (α := ℝ) K₁])
                    (min_le_of_right_le hlog_le))
              have hf₂ : u x * max (-(K₂ : ℝ)) (min (K₂ : ℝ) (Real.log (u x))) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (hu_nn x)
                  (max_le (by linarith [Nat.cast_nonneg (α := ℝ) K₂])
                    (min_le_of_right_le hlog_le))
              rw [max_eq_left hf₁, max_eq_left hf₂]
        have h_lim : Tendsto (fun K : ℕ ↦ ∫⁻ x, ENNReal.ofReal (max 0 (u x * fK K x)) ∂ref)
            atTop (𝓝 ∞) := by
          rw [← h_lint_top]
          refine lintegral_tendsto_of_tendsto_of_monotone
            (fun K ↦ (measurable_const.max (hu_meas.mul (hfK_meas K))).ennreal_ofReal.aemeasurable)
            (.of_forall fun x K₁ K₂ hK ↦ h_mono hK x) (.of_forall fun x ↦ ?_)
          exact ENNReal.tendsto_ofReal (tendsto_const_nhds.max (h_ufK_tendsto x))
        suffices h_bdd : ∀ C : ℝ≥0, (C : ℝ≥0∞) ≤ S by
          by_contra hlt
          change S ≠ ∞ at hlt
          have h1 := h_bdd (S.toNNReal + 1)
          rw [← ENNReal.coe_toNNReal hlt] at h1
          exact not_lt_of_ge h1 (by exact_mod_cast lt_add_one S.toNNReal)
        intro C
        obtain ⟨K, hK⟩ := (ENNReal.tendsto_nhds_top_iff_nnreal.mp h_lim (C + 3)).exists
        have h_pos_int : ((C + 3 : ℝ≥0) : ℝ) < ∫ x, max 0 (u x * fK K x) ∂ref := by
          have h_max_int : Integrable (fun x ↦ max 0 (u x * fK K x)) ref :=
            (hu_int.const_mul (K : ℝ)).mono'
              (measurable_const.max (hu_meas.mul (hfK_meas K))).aestronglyMeasurable
              (.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (le_max_left _ _)]
                exact max_le (mul_nonneg (Nat.cast_nonneg K) (hu_nn x))
                  (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hfK_bd K x).2 (hu_nn x)))
          have h_eq : ENNReal.ofReal (∫ x, max 0 (u x * fK K x) ∂ref) =
              ∫⁻ x, ENNReal.ofReal (max 0 (u x * fK K x)) ∂ref :=
            ofReal_integral_eq_lintegral_ofReal h_max_int (.of_forall fun _ ↦ le_max_left _ _)
          rw [← h_eq] at hK
          by_contra hle
          push Not at hle
          have h1 : ENNReal.ofReal (∫ x, max 0 (u x * fK K x) ∂ref) ≤ (C + 3 : ℝ≥0) := by
            simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle
          exact not_le_of_gt hK h1
        have h_ufK_int : Integrable (fun x ↦ u x * fK K x) ref :=
          (hu_int.const_mul (K : ℝ)).mono' (hu_meas.mul (hfK_meas K)).aestronglyMeasurable
            (.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn x), mul_comm]
              exact mul_le_mul_of_nonneg_right (abs_le.mpr (hfK_bd K x)) (hu_nn x))
        have h_min_ge : ∀ x, (max 0 (u x * fK K x) - 1) ≤ u x * fK K x := fun x ↦ by
          rcases le_total 0 (u x * fK K x) with h0 | h0
          · rw [max_eq_right h0]; linarith
          · rw [max_eq_left h0]; linarith [h_ufK_ge_neg1 K x]
        have h_max_int2 : Integrable (fun x ↦ max 0 (u x * fK K x) - 1) ref :=
          ((hu_int.const_mul (K : ℝ)).mono'
            (measurable_const.max (hu_meas.mul (hfK_meas K))).aestronglyMeasurable
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (le_max_left _ _)]
              exact max_le (mul_nonneg (Nat.cast_nonneg K) (hu_nn x))
                (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hfK_bd K x).2 (hu_nn x)))).sub
            (integrable_const 1)
        have h_ge : ((C + 2 : ℝ≥0) : ℝ) ≤ ∫ x, u x * fK K x ∂ref := by
          have h1 := integral_mono h_max_int2 h_ufK_int h_min_ge
          rw [integral_sub (h_max_int2.add (integrable_const 1) |>.congr (.of_forall fun _ ↦ by
            simp only [Pi.add_apply]; ring)) (integrable_const 1)] at h1
          simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
            one_smul] at h1
          push_cast at h_pos_int ⊢
          linarith
        have hexp_one : Real.log (∫ x, Real.exp (fK K x) ∂ref) ≤ 1 := by
          calc Real.log (∫ x, Real.exp (fK K x) ∂ref) ≤ Real.exp (-(K : ℝ)) := hfK_exp K
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
            _ = 1 := Real.exp_zero
        have h_ap := donsker_varadhan_approx_le μ ref (Nat.cast_nonneg K) (hfK_meas K) (hfK_bd K)
        rw [h_ufK_eq K] at h_ap
        have h_diff_ge : (C : ℝ) ≤
            (∫ x, u x * fK K x ∂ref) - Real.log (∫ x, Real.exp (fK K x) ∂ref) := by
          push_cast at h_ge
          linarith
        calc (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_coe_nnreal.symm
          _ ≤ ENNReal.ofReal
                ((∫ x, u x * fK K x ∂ref) - Real.log (∫ x, Real.exp (fK K x) ∂ref)) :=
              ENNReal.ofReal_le_ofReal h_diff_ge
          _ ≤ S := h_ap
      · have hac_int : Integrable (llr μ ref) μ := by
          by_contra h
          exact hkl (klDiv_of_not_integrable h)
        have h_kl_int : Integrable (fun x ↦ klFun (u x)) ref :=
          (integrable_klFun_rnDeriv_iff hac).mpr hac_int
        have h_ulog_int : Integrable (fun x ↦ u x * Real.log (u x)) ref := by
          have h_eq : (fun x ↦ u x * Real.log (u x)) = fun x ↦ klFun (u x) + u x - 1 := by
            ext x; rw [klFun_apply]; ring
          rw [h_eq]
          exact (h_kl_int.add hu_int).sub (integrable_const 1)
        have h_dom : Integrable (fun x ↦ |u x * Real.log (u x)| + 1) ref :=
          h_ulog_int.abs.add (integrable_const 1)
        have h_tend : Tendsto (fun K : ℕ ↦ ∫ x, u x * fK K x ∂ref) atTop
            (𝓝 (∫ x, u x * Real.log (u x) ∂ref)) :=
          tendsto_integral_of_dominated_convergence (fun x ↦ |u x * Real.log (u x)| + 1)
            (fun K ↦ (hu_meas.mul (hfK_meas K)).aestronglyMeasurable) h_dom
            (fun K ↦ .of_forall fun x ↦ by
              rw [Real.norm_eq_abs]; exact h_ufK_bd K x)
            (.of_forall h_ufK_tendsto)
        have h_kl_eq : (klDiv μ ref).toReal = ∫ x, u x * Real.log (u x) ∂ref := by
          rw [toReal_klDiv_eq_integral_klFun hac]
          have h_eq : (fun x ↦ klFun (u x)) = fun x ↦ (u x * Real.log (u x)) + (1 - u x) := by
            ext x; rw [klFun_apply]; ring
          have hsub_int : Integrable (fun x ↦ 1 - u x) ref := (integrable_const 1).sub hu_int
          change (∫ x, klFun (u x) ∂ref) = _
          rw [h_eq, integral_add h_ulog_int hsub_int,
            integral_sub (integrable_const 1) hu_int, integral_const, hu_sum]
          simp
        have h_rhs_tend : Tendsto (fun K : ℕ ↦
            ENNReal.ofReal ((∫ x, u x * fK K x ∂ref) - Real.exp (-(K : ℝ)))) atTop
            (𝓝 (ENNReal.ofReal (klDiv μ ref).toReal)) := by
          have h1 : Tendsto (fun K : ℕ ↦ (∫ x, u x * fK K x ∂ref) - Real.exp (-(K : ℝ))) atTop
              (𝓝 ((∫ x, u x * Real.log (u x) ∂ref) - 0)) :=
            h_tend.sub ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
              tendsto_natCast_atTop_atTop)
          rw [sub_zero, ← h_kl_eq] at h1
          exact ENNReal.tendsto_ofReal h1
        have h_le_S : ∀ K : ℕ,
            ENNReal.ofReal ((∫ x, u x * fK K x ∂ref) - Real.exp (-(K : ℝ))) ≤ S := fun K ↦ by
          have h1 := donsker_varadhan_approx_le μ ref (Nat.cast_nonneg K) (hfK_meas K) (hfK_bd K)
          rw [h_ufK_eq K] at h1
          calc ENNReal.ofReal ((∫ x, u x * fK K x ∂ref) - Real.exp (-(K : ℝ)))
              ≤ ENNReal.ofReal
                  ((∫ x, u x * fK K x ∂ref) - Real.log (∫ x, Real.exp (fK K x) ∂ref)) :=
                ENNReal.ofReal_le_ofReal (by linarith [hfK_exp K])
            _ ≤ S := h1
        rw [← ENNReal.ofReal_toReal hkl]
        exact le_of_tendsto h_rhs_tend (.of_forall h_le_S)
    · rw [klDiv_of_not_ac hac, top_le_iff]
      obtain ⟨A, hAm, hAref, hAμ⟩ : ∃ A : Set X, MeasurableSet A ∧ ref A = 0 ∧ μ A ≠ 0 := by
        by_contra h
        push Not at h
        exact hac (Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ h s hs h0)
      have hA_pos : 0 < μ.real A := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        exact ⟨pos_iff_ne_zero.mpr hAμ, measure_lt_top μ A⟩
      suffices h_bdd : ∀ C : ℝ≥0, (C : ℝ≥0∞) ≤ S by
        by_contra hlt
        change S ≠ ∞ at hlt
        have h1 := h_bdd (S.toNNReal + 1)
        rw [← ENNReal.coe_toNNReal hlt] at h1
        exact not_lt_of_ge h1 (by exact_mod_cast lt_add_one S.toNNReal)
      intro C
      let N : ℝ := ((C : ℝ) + 1) / μ.real A
      have hN : 0 ≤ N := by positivity
      let f : X → ℝ := A.indicator (fun _ ↦ N)
      have hf_m : Measurable f := measurable_const.indicator hAm
      have hf_bd : ∀ x, -N ≤ f x ∧ f x ≤ N := fun x ↦ by
        dsimp only [f]
        by_cases hx : x ∈ A <;> simp [hx] <;> linarith
      have h_int_f : (∫ x, f x ∂μ) = (C : ℝ) + 1 := by
        dsimp only [f, N]
        rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, Measure.real_def]
        rw [Measure.real_def] at hA_pos
        field_simp [hA_pos.ne']
      have h_exp_f : (∫ x, Real.exp (f x) ∂ref) = 1 := by
        have hae : (fun x ↦ Real.exp (f x)) =ᵐ[ref] fun _ ↦ (1 : ℝ) := by
          have h0 : f =ᵐ[ref] 0 := Set.indicator_ae_eq_zero.mpr
            (measure_mono_null Set.inter_subset_left hAref)
          filter_upwards [h0] with x hx
          simp [hx]
        rw [integral_congr_ae hae, integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, one_smul]
      have h_ap := donsker_varadhan_approx_le μ ref hN hf_m hf_bd
      rw [h_int_f, h_exp_f, Real.log_one, sub_zero] at h_ap
      calc (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ ≤ ENNReal.ofReal ((C : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ S := h_ap
  · by_cases hkl : klDiv μ ref = ∞
    · simp [hkl]
    have hac : μ ≪ ref := by
      by_contra h
      exact hkl (klDiv_of_not_ac h)
    have h_int_llr : Integrable (llr μ ref) μ := by
      by_contra h
      exact hkl (klDiv_of_not_integrable h)
    have h_kl_int : Integrable (fun x ↦ klFun (μ.rnDeriv ref x).toReal) ref :=
      (integrable_klFun_rnDeriv_iff hac).mpr h_int_llr
    have h_kl_eq : (klDiv μ ref).toReal = ∫ x, klFun (μ.rnDeriv ref x).toReal ∂ref :=
      toReal_klDiv_eq_integral_klFun hac
    let hexp : X → ℝ := fun x ↦ Real.exp (g x)
    have hexp_int : Integrable hexp ref := by
      refine Integrable.of_mem_Icc 0 (Real.exp ‖g‖)
        (Real.continuous_exp.comp g.continuous).measurable.aemeasurable (.of_forall fun x ↦ ?_)
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x))⟩
    have hexp_pos : 0 < ∫ x, hexp x ∂ref := by
      have hmin : ∀ x, Real.exp (-‖g‖) ≤ hexp x := fun x ↦
        Real.exp_le_exp.mpr (neg_le_of_abs_le
          (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x))
      have h1 : Real.exp (-‖g‖) ≤ ∫ x, hexp x ∂ref := by
        calc Real.exp (-‖g‖) = ∫ _ : X, Real.exp (-‖g‖) ∂ref := by simp
          _ ≤ ∫ x, hexp x ∂ref := integral_mono (integrable_const _) hexp_int hmin
      exact lt_of_lt_of_le (Real.exp_pos _) h1
    let c := Real.log (∫ x, hexp x ∂ref)
    have h_with : ref.withDensity (μ.rnDeriv ref) = μ := Measure.withDensity_rnDeriv_eq μ ref hac
    let u : X → ℝ := fun x ↦ (μ.rnDeriv ref x).toReal
    have hu_int : Integrable u ref := Measure.integrable_toReal_rnDeriv
    have h_ug_int : Integrable (fun x ↦ u x * (g x - c)) ref := by
      refine (hu_int.const_mul (‖g‖ + |c|)).mono'
        (hu_int.aestronglyMeasurable.mul (g.continuous.sub continuous_const).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        mul_comm (‖g‖ + |c|) _]
      have hgc : |g x - c| ≤ ‖g‖ + |c| :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x)
          le_rfl)
      exact mul_le_mul_of_nonneg_left hgc ENNReal.toReal_nonneg
    have h_expc_int : Integrable (fun x ↦ Real.exp (g x - c) - 1) ref := by
      have h1 : Integrable (fun x ↦ Real.exp (-c) * hexp x) ref := hexp_int.const_mul _
      have h2 : (fun x ↦ Real.exp (g x - c) - 1) = fun x ↦ Real.exp (-c) * hexp x - 1 := by
        ext x; dsimp only [hexp]; rw [← Real.exp_add, neg_add_eq_sub]
      rw [h2]
      exact h1.sub (integrable_const _)
    have h_pt : ∀ x, u x * (g x - c) - (Real.exp (g x - c) - 1) ≤ klFun (u x) := fun x ↦
      mul_sub_exp_le_klFun ENNReal.toReal_nonneg (g x - c)
    have h_int_mono : (∫ x, u x * (g x - c) ∂ref) - (∫ x, (Real.exp (g x - c) - 1) ∂ref) ≤
        ∫ x, klFun (u x) ∂ref := by
      rw [← integral_sub h_ug_int h_expc_int]
      exact integral_mono (h_ug_int.sub h_expc_int) h_kl_int h_pt
    have h_expc_zero : (∫ x, (Real.exp (g x - c) - 1) ∂ref) = 0 := by
      have h2 : (fun x ↦ Real.exp (-c) * hexp x) = fun x ↦ Real.exp (g x - c) := by
        ext x; dsimp only [hexp]; rw [← Real.exp_add, neg_add_eq_sub]
      have h1 : Integrable (fun x ↦ Real.exp (g x - c)) ref := by
        rw [← h2]; exact hexp_int.const_mul _
      rw [integral_sub h1 (integrable_const _), ← h2, integral_const_mul, Real.exp_neg]
      have hc_exp : Real.exp c = ∫ x, hexp x ∂ref := Real.exp_log hexp_pos
      rw [hc_exp, inv_mul_cancel₀ hexp_pos.ne']
      simp
    have h_lhs : (∫ x, u x * (g x - c) ∂ref) = ∫ x, g x ∂μ - c := by
      have hgc_int : Integrable (fun x ↦ g x - c) μ :=
        (g.integrable μ).sub (integrable_const _)
      have h_id := integral_rnDeriv_mul μ ref hac (f := fun x ↦ g x - c)
      rw [← h_id, integral_sub (g.integrable μ) (integrable_const _)]
      simp
    rw [h_expc_zero, sub_zero, h_lhs, ← h_kl_eq] at h_int_mono
    calc ENNReal.ofReal (∫ x, g x ∂μ - c) ≤ ENNReal.ofReal (klDiv μ ref).toReal :=
          ENNReal.ofReal_le_ofReal h_int_mono
      _ = klDiv μ ref := ENNReal.ofReal_toReal hkl

/-- Weak lower semicontinuity of `μ ↦ klDiv μ ref` on `ProbabilityMeasure X` (`23.12`). -/
@[main_result, folklore]
theorem kl_div_lower_semicontinuous {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ref : ProbabilityMeasure X) :
    LowerSemicontinuous
      (fun μ : ProbabilityMeasure X ↦ klDiv (μ : Measure X) (ref : Measure X)) := by
  have h_eq : (fun μ : ProbabilityMeasure X ↦ klDiv (μ : Measure X) (ref : Measure X)) =
      fun μ : ProbabilityMeasure X ↦ ⨆ g : X →ᵇ ℝ,
        ENNReal.ofReal (∫ x, g x ∂(μ : Measure X) -
          Real.log (∫ x, Real.exp (g x) ∂(ref : Measure X))) := by
    funext μ
    exact donsker_varadhan_variational_formula (μ : Measure X) (ref : Measure X)
  rw [h_eq]
  refine lowerSemicontinuous_iSup fun g ↦ ?_
  have hcont : Continuous (fun μ : ProbabilityMeasure X ↦
      ∫ x, g x ∂(μ : Measure X) - Real.log (∫ x, Real.exp (g x) ∂(ref : Measure X))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).sub continuous_const
  exact (ENNReal.continuous_ofReal.comp hcont).lowerSemicontinuous

/-- **Compactness of KL-divergence sublevels (`23.12`).**
On any Polish metric space `X`, for any reference probability `ref` and `M < ∞`,
`{μ : ProbabilityMeasure X | klDiv μ ref ≤ M}` is weakly compact via Young's inequality
`c * μ A ≤ klDiv μ ref + exp(c) * ref A` and Prokhorov's theorem. -/
@[main_result, folklore]
theorem kl_div_compact_sublevels {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (ref : ProbabilityMeasure X)
    {M : ℝ≥0∞} (hM : M < ∞) :
    IsCompact {μ : ProbabilityMeasure X | klDiv (μ : Measure X) (ref : Measure X) ≤ M} := by
  let S : Set (ProbabilityMeasure X) :=
    {μ : ProbabilityMeasure X | klDiv (μ : Measure X) (ref : Measure X) ≤ M}
  have hclosed : IsClosed S := (kl_div_lower_semicontinuous ref).isClosed_preimage M
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ∞
    · refine ⟨∅, isCompact_empty, fun _ _ ↦ by simp [hεtop]⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    let m : ℝ := M.toReal + 1
    have hm : 0 < m := by positivity
    let c : ℝ := (2 * m) / ε.toReal
    have hc : 0 < c := by positivity
    let δ : ℝ≥0∞ := ENNReal.ofReal (m / Real.exp c)
    have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
    have href_tight : IsTightMeasureSet ({(ref : Measure X)} : Set (Measure X)) :=
      isTightMeasureSet_singleton
    obtain ⟨K, hKc, hKref⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp href_tight) δ hδ
    have hKref' : (ref : Measure X) Kᶜ ≤ δ := hKref (ref : Measure X) (mem_singleton _)
    refine ⟨K, hKc, ?_⟩
    rintro _ ⟨μ, hμS, rfl⟩
    have hkl : klDiv (μ : Measure X) (ref : Measure X) ≤ M := hμS
    have hkl_lt : klDiv (μ : Measure X) (ref : Measure X) < ∞ := hkl.trans_lt hM
    have hac : (μ : Measure X) ≪ (ref : Measure X) := by
      by_contra h
      exact hkl_lt.ne (klDiv_of_not_ac h)
    have h_young_ae : ∀ᵐ x ∂(ref : Measure X),
        ENNReal.ofReal c * (μ : Measure X).rnDeriv (ref : Measure X) x ≤
          ENNReal.ofReal (klFun ((μ : Measure X).rnDeriv (ref : Measure X) x).toReal) +
            ENNReal.ofReal (Real.exp c) := by
      filter_upwards [(μ : Measure X).rnDeriv_lt_top (ref : Measure X)] with x hx
      let a := ((μ : Measure X).rnDeriv (ref : Measure X) x).toReal
      have hle := mul_sub_exp_le_klFun (a := a) ENNReal.toReal_nonneg c
      have h1 : c * a ≤ klFun a + Real.exp c := by linarith
      calc ENNReal.ofReal c * (μ : Measure X).rnDeriv (ref : Measure X) x
          = ENNReal.ofReal c * ENNReal.ofReal a := by rw [ENNReal.ofReal_toReal hx.ne]
        _ = ENNReal.ofReal (c * a) := (ENNReal.ofReal_mul hc.le).symm
        _ ≤ ENNReal.ofReal (klFun a + Real.exp c) := ENNReal.ofReal_le_ofReal h1
        _ ≤ ENNReal.ofReal (klFun a) + ENNReal.ofReal (Real.exp c) := ENNReal.ofReal_add_le
    have hKc_meas : MeasurableSet Kᶜ := hKc.measurableSet.compl
    have h_mul_le : ENNReal.ofReal c * (μ : Measure X) Kᶜ ≤ ENNReal.ofReal (2 * m) := by
      calc ENNReal.ofReal c * (μ : Measure X) Kᶜ
          = ENNReal.ofReal c * ∫⁻ x in Kᶜ, (μ : Measure X).rnDeriv (ref : Measure X) x
              ∂(ref : Measure X) := by rw [Measure.setLIntegral_rnDeriv hac Kᶜ]
        _ = ∫⁻ x in Kᶜ, ENNReal.ofReal c * (μ : Measure X).rnDeriv (ref : Measure X) x
              ∂(ref : Measure X) :=
            (lintegral_const_mul _ ((μ : Measure X).measurable_rnDeriv (ref : Measure X))).symm
        _ ≤ ∫⁻ x in Kᶜ,
              (ENNReal.ofReal (klFun ((μ : Measure X).rnDeriv (ref : Measure X) x).toReal) +
                ENNReal.ofReal (Real.exp c)) ∂(ref : Measure X) :=
            lintegral_mono_ae (ae_restrict_of_ae h_young_ae)
        _ = (∫⁻ x in Kᶜ, ENNReal.ofReal (klFun ((μ : Measure X).rnDeriv (ref : Measure X) x).toReal)
              ∂(ref : Measure X)) +
            (∫⁻ x in Kᶜ, ENNReal.ofReal (Real.exp c) ∂(ref : Measure X)) :=
            lintegral_add_right _ measurable_const
        _ ≤ klDiv (μ : Measure X) (ref : Measure X) +
              ENNReal.ofReal (Real.exp c) * (ref : Measure X) Kᶜ := by
            refine add_le_add ?_ ?_
            · rw [klDiv_eq_lintegral_klFun_of_ac hac]
              exact setLIntegral_le_lintegral Kᶜ _
            · rw [setLIntegral_const]
        _ ≤ M + ENNReal.ofReal (Real.exp c) * δ := add_le_add hkl (mul_le_mul_right hKref' _)
        _ ≤ ENNReal.ofReal m + ENNReal.ofReal m := by
            refine add_le_add ?_ ?_
            · rw [← ENNReal.ofReal_toReal hM.ne]
              exact ENNReal.ofReal_le_ofReal (by dsimp [m]; linarith)
            · rw [← ENNReal.ofReal_mul (Real.exp_pos c).le,
                mul_div_cancel₀ _ (Real.exp_pos c).ne']
        _ = ENNReal.ofReal (2 * m) := by
            rw [← ENNReal.ofReal_add hm.le hm.le, two_mul]
    have hc_eq : ENNReal.ofReal (2 * m) = ENNReal.ofReal c * ε := by
      rw [← ENNReal.ofReal_toReal hεtop, ← ENNReal.ofReal_mul hc.le]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hε_pos.ne']
    rw [hc_eq] at h_mul_le
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
      h_mul_le
  have hc := isCompact_closure_of_isTightMeasureSet (S := S) htight
  rwa [hclosed.closure_eq] at hc

/-- **Strict linear-mixture convexity of KL divergence (`23.12`).**
On any measurable space `X`, for any probability `ref`, distinct probabilities `μ₁ ≠ μ₂`
with finite `klDiv` wrt `ref`, and `t ∈ Ioo (0 : ℝ) 1`,
`klDiv ((1 - t) • μ₁ + t • μ₂) ref < (1 - t) * klDiv μ₁ ref + t * klDiv μ₂ ref`. -/
@[main_result, folklore]
theorem kl_div_strict_convex {X : Type*} [MeasurableSpace X] (ref : Measure X)
    [IsProbabilityMeasure ref] {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hne : μ₁ ≠ μ₂) (h₁ : klDiv μ₁ ref < ∞) (h₂ : klDiv μ₂ ref < ∞)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let μt : Measure X := ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂
    klDiv μt ref < ENNReal.ofReal (1 - t) * klDiv μ₁ ref + ENNReal.ofReal t * klDiv μ₂ ref := by
  intro μt
  have : IsProbabilityMeasure μt := ⟨by
    simp only [μt, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) ht0.le]
    norm_num⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • μ₁) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal t • μ₂) := ⟨by simp⟩
  have hac₁ : μ₁ ≪ ref := by by_contra h; exact h₁.ne (klDiv_of_not_ac h)
  have hac₂ : μ₂ ≪ ref := by by_contra h; exact h₂.ne (klDiv_of_not_ac h)
  have hac_t : μt ≪ ref := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    simp [μt, hac₁ h0, hac₂ h0]
  have hint₁ : Integrable (llr μ₁ ref) μ₁ := by by_contra h; exact h₁.ne (klDiv_of_not_integrable h)
  have hint₂ : Integrable (llr μ₂ ref) μ₂ := by by_contra h; exact h₂.ne (klDiv_of_not_integrable h)
  have hkl₁ : Integrable (fun x ↦ klFun (μ₁.rnDeriv ref x).toReal) ref :=
    (integrable_klFun_rnDeriv_iff hac₁).mpr hint₁
  have hkl₂ : Integrable (fun x ↦ klFun (μ₂.rnDeriv ref x).toReal) ref :=
    (integrable_klFun_rnDeriv_iff hac₂).mpr hint₂
  let u₁ : X → ℝ := fun x ↦ (μ₁.rnDeriv ref x).toReal
  let u₂ : X → ℝ := fun x ↦ (μ₂.rnDeriv ref x).toReal
  let ut : X → ℝ := fun x ↦ (μt.rnDeriv ref x).toReal
  have hae_ut : ∀ᵐ x ∂ref, ut x = (1 - t) * u₁ x + t * u₂ x := by
    have h_add := Measure.rnDeriv_add (ENNReal.ofReal (1 - t) • μ₁) (ENNReal.ofReal t • μ₂) ref
    have h_sm₁ := Measure.rnDeriv_smul_left_of_ne_top μ₁ ref
      (ENNReal.ofReal_ne_top : ENNReal.ofReal (1 - t) ≠ ∞)
    have h_sm₂ := Measure.rnDeriv_smul_left_of_ne_top μ₂ ref
      (ENNReal.ofReal_ne_top : ENNReal.ofReal t ≠ ∞)
    filter_upwards [h_add, h_sm₁, h_sm₂, μ₁.rnDeriv_lt_top ref, μ₂.rnDeriv_lt_top ref]
      with x hx hx₁ hx₂ htop₁ htop₂
    dsimp only [ut, u₁, u₂, μt]
    rw [hx, Pi.add_apply, hx₁, hx₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop₁.ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop₂.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0.le]
  have h_pt_le : ∀ᵐ x ∂ref,
      klFun (ut x) ≤ (1 - t) * klFun (u₁ x) + t * klFun (u₂ x) := by
    filter_upwards [hae_ut] with x hx
    rw [hx]
    have hcvx := @convexOn_klFun.2 (u₁ x) (mem_Ici.mpr ENNReal.toReal_nonneg)
      (u₂ x) (mem_Ici.mpr ENNReal.toReal_nonneg) (1 - t) t (by linarith) ht0.le (by ring)
    simpa [smul_eq_mul] using hcvx
  have hsum_int : Integrable (fun x ↦ (1 - t) * klFun (u₁ x) + t * klFun (u₂ x)) ref :=
    (hkl₁.const_mul (1 - t)).add (hkl₂.const_mul t)
  have hkl_t_int : Integrable (fun x ↦ klFun (ut x)) ref := by
    refine hsum_int.mono'
      (continuous_klFun.measurable.comp
        ((μt.measurable_rnDeriv ref).ennreal_toReal)).aestronglyMeasurable ?_
    filter_upwards [h_pt_le] with x hx
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    exact hx
  let D : X → ℝ := fun x ↦ (1 - t) * klFun (u₁ x) + t * klFun (u₂ x) - klFun (ut x)
  have hD_int : Integrable D ref := hsum_int.sub hkl_t_int
  have hD_nn : 0 ≤ᵐ[ref] D := by
    filter_upwards [h_pt_le] with x hx
    exact sub_nonneg.mpr hx
  have hD_pos : 0 < ∫ x, D x ∂ref := by
    by_contra hle
    push Not at hle
    have hzero : (∫ x, D x ∂ref) = 0 := le_antisymm hle (integral_nonneg_of_ae hD_nn)
    have hae_zero : D =ᵐ[ref] 0 := (integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).mp hzero
    have hae_u : u₁ =ᵐ[ref] u₂ := by
      filter_upwards [hae_ut, hae_zero] with x hx hDx
      by_contra hneq
      have hsc := @strictConvexOn_klFun.2 (u₁ x) (mem_Ici.mpr ENNReal.toReal_nonneg)
        (u₂ x) (mem_Ici.mpr ENNReal.toReal_nonneg) hneq (1 - t) t (by linarith) ht0 (by ring)
      simp only [smul_eq_mul] at hsc
      dsimp only [D, Pi.zero_apply] at hDx
      rw [hx] at hDx
      linarith
    have hae_rn : μ₁.rnDeriv ref =ᵐ[ref] μ₂.rnDeriv ref := by
      filter_upwards [hae_u, μ₁.rnDeriv_lt_top ref, μ₂.rnDeriv_lt_top ref] with x hx h1t h2t
      exact (ENNReal.toReal_eq_toReal_iff' h1t.ne h2t.ne).mp hx
    have heq : μ₁ = μ₂ := by
      rw [← Measure.withDensity_rnDeriv_eq μ₁ ref hac₁,
        ← Measure.withDensity_rnDeriv_eq μ₂ ref hac₂]
      exact MeasureTheory.withDensity_congr_ae hae_rn
    exact hne heq
  have h_real_lt : (klDiv μt ref).toReal <
      (1 - t) * (klDiv μ₁ ref).toReal + t * (klDiv μ₂ ref).toReal := by
    rw [toReal_klDiv_eq_integral_klFun hac_t, toReal_klDiv_eq_integral_klFun hac₁,
      toReal_klDiv_eq_integral_klFun hac₂]
    have h_diff : (1 - t) * (∫ x, klFun (u₁ x) ∂ref) + t * (∫ x, klFun (u₂ x) ∂ref) -
        (∫ x, klFun (ut x) ∂ref) = ∫ x, D x ∂ref := by
      dsimp only [D]
      rw [integral_sub hsum_int hkl_t_int,
        integral_add (hkl₁.const_mul (1 - t)) (hkl₂.const_mul t), integral_const_mul,
        integral_const_mul]
    linarith
  have hkl_t_lt : klDiv μt ref < ∞ := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac_t,
      ← ofReal_integral_eq_lintegral_ofReal hkl_t_int
        (.of_forall fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hrhs_lt : ENNReal.ofReal (1 - t) * klDiv μ₁ ref + ENNReal.ofReal t * klDiv μ₂ ref < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂⟩
  have hrhs_eq : ENNReal.ofReal ((1 - t) * (klDiv μ₁ ref).toReal + t * (klDiv μ₂ ref).toReal) =
      ENNReal.ofReal (1 - t) * klDiv μ₁ ref + ENNReal.ofReal t * klDiv μ₂ ref := by
    rw [ENNReal.ofReal_add (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
      (mul_nonneg ht0.le ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul ht0.le,
      ENNReal.ofReal_toReal h₁.ne, ENNReal.ofReal_toReal h₂.ne]
  rw [← ENNReal.ofReal_toReal hkl_t_lt.ne, ← hrhs_eq]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ENNReal.toReal_nonneg) |>.mpr h_real_lt

end DonskerVaradhanAndKL

section CombinedFreeEnergy

/-- Combined extended free-energy functional `F(μ)` over an arbitrary measurable space (`23.12`). -/
def extendedFreeEnergy {X : Type*} [MeasurableSpace X]
    (V : X → ℝ≥0∞) (W : X × X → ℝ≥0∞) (ref : Measure X) (β : ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  extendedPotentialEnergyENNReal V μ + extendedInteractionEnergy W μ + β * klDiv μ ref

/-- **Extended free-energy lower semicontinuity, compactness, and `P₂` coercivity (`23.12`).**
Generalizes [jordan1998] to arbitrary Polish metric spaces `X`, lower-semicontinuous
`V : X → ℝ≥0∞` and `W : X × X → ℝ≥0∞`, any reference probability `ref`, and `β ∈ Ioo 0 ∞`:
1. `extendedFreeEnergy V W ref β` is weakly lower semicontinuous on `ProbabilityMeasure X`;
2. every finite sublevel `{μ : ProbabilityMeasure X | extendedFreeEnergy V W ref β μ ≤ M}` is
   weakly compact;
3. if `exp(α * dist x o ^ 2) ∈ L¹(ref)` for some `α > 0`, every measure `μ` with
   `extendedFreeEnergy V W ref β μ ≤ M < ∞` satisfies a uniform second-moment bound
   `∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ ≤ C`. -/
@[main_result, cite jordan1998 "Weak lsc and P2 coercivity of extended free energy"
  (relation := generalizes)]
theorem extended_free_energy_lsc_and_coercive {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X]
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦
        extendedFreeEnergy V W (ref : Measure X) β (μ : Measure X)) ∧
      (∀ M : ℝ≥0∞, M < ∞ →
        IsCompact {μ : ProbabilityMeasure X |
          extendedFreeEnergy V W (ref : Measure X) β (μ : Measure X) ≤ M}) ∧
      (∀ (o : X) {α : ℝ}, 0 < α →
        Integrable (fun x ↦ Real.exp (α * dist x o ^ 2)) (ref : Measure X) →
        ∀ M : ℝ≥0∞, M < ∞ →
        ∃ C : ℝ, ∀ μ : Measure X, IsProbabilityMeasure μ →
          extendedFreeEnergy V W (ref : Measure X) β μ ≤ M →
          (∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ) ≤ ENNReal.ofReal C) := by
  have hLsc : LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦
      extendedFreeEnergy V W (ref : Measure X) β (μ : Measure X)) := by
    have h1 := lowerSemicontinuous_extendedPotentialEnergyENNReal hV
    have h2 := extended_interaction_energy_lower_semicontinuous hW
    have h3 := (ENNReal.continuous_const_mul hβtop).comp_lowerSemicontinuous
      (kl_div_lower_semicontinuous ref) (fun _ _ h ↦ mul_le_mul_right h β)
    exact (h1.add h2).add h3
  refine ⟨hLsc, fun M hM ↦ ?_, fun o α hα hexp M hM ↦ ?_⟩
  · have hclosed : IsClosed {μ : ProbabilityMeasure X |
        extendedFreeEnergy V W (ref : Measure X) β (μ : Measure X) ≤ M} :=
      hLsc.isClosed_preimage M
    have hsub : {μ : ProbabilityMeasure X |
          extendedFreeEnergy V W (ref : Measure X) β (μ : Measure X) ≤ M} ⊆
        {μ : ProbabilityMeasure X | klDiv (μ : Measure X) (ref : Measure X) ≤ M / β} := by
      intro μ hμ
      have hkl : β * klDiv (μ : Measure X) (ref : Measure X) ≤ M :=
        (le_add_of_nonneg_left zero_le).trans hμ
      exact (ENNReal.le_div_iff_mul_le (Or.inl hβ0) (Or.inl hβtop)).mpr (by rwa [mul_comm])
    have hMdiv : M / β < ∞ := ENNReal.div_lt_top hM.ne hβ0
    exact (kl_div_compact_sublevels ref hMdiv).of_isClosed_subset hclosed hsub
  · let logZ := Real.log (∫ x, Real.exp (α * dist x o ^ 2) ∂(ref : Measure X))
    let C : ℝ := ((M / β).toReal + 1 + max 0 logZ) / α
    refine ⟨C, fun μ hμ hμM ↦ ?_⟩
    have hkl : klDiv μ (ref : Measure X) ≤ M / β := by
      have h1 : β * klDiv μ (ref : Measure X) ≤ M :=
        (le_add_of_nonneg_left zero_le).trans hμM
      exact (ENNReal.le_div_iff_mul_le (Or.inl hβ0) (Or.inl hβtop)).mpr (by rwa [mul_comm])
    have hMdiv : M / β < ∞ := ENNReal.div_lt_top hM.ne hβ0
    have hkl_lt : klDiv μ (ref : Measure X) < ∞ := hkl.trans_lt hMdiv
    have hac : μ ≪ (ref : Measure X) := by by_contra h; exact hkl_lt.ne (klDiv_of_not_ac h)
    have hac_int : Integrable (llr μ (ref : Measure X)) μ := by
      by_contra h; exact hkl_lt.ne (klDiv_of_not_integrable h)
    let u : X → ℝ := fun x ↦ (μ.rnDeriv (ref : Measure X) x).toReal
    have hu_meas : Measurable u := (μ.measurable_rnDeriv (ref : Measure X)).ennreal_toReal
    have h_with : (ref : Measure X).withDensity (μ.rnDeriv (ref : Measure X)) = μ :=
      Measure.withDensity_rnDeriv_eq μ (ref : Measure X) hac
    have hI_pos : 0 < ∫ x, Real.exp (α * dist x o ^ 2) ∂(ref : Measure X) := by
      have h1 : 1 ≤ ∫ x, Real.exp (α * dist x o ^ 2) ∂(ref : Measure X) := by
        simpa using integral_mono (integrable_const 1) hexp
          (fun x ↦ Real.one_le_exp (mul_nonneg hα.le (sq_nonneg _)))
      linarith
    have hkl_real : ∫ x, klFun (u x) ∂(ref : Measure X) = (klDiv μ (ref : Measure X)).toReal :=
      (toReal_klDiv_eq_integral_klFun hac).symm
    have h_kl_int : Integrable (fun x ↦ klFun (u x)) (ref : Measure X) :=
      (integrable_klFun_rnDeriv_iff hac).mpr hac_int
    have h_young_pt : ∀ x, α * dist x o ^ 2 * u x ≤
        klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ) + max 0 logZ * u x := fun x ↦ by
      have hy := mul_sub_exp_le_klFun ENNReal.toReal_nonneg (α * dist x o ^ 2 - logZ) (a := u x)
      have hlog_le : logZ * u x ≤ max 0 logZ * u x :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg
      linarith
    have h_exp_shift_int : Integrable (fun x ↦ Real.exp (α * dist x o ^ 2 - logZ))
        (ref : Measure X) := by
      have h_eq : (fun x ↦ Real.exp (α * dist x o ^ 2 - logZ)) =
          fun x ↦ Real.exp (-logZ) * Real.exp (α * dist x o ^ 2) := by
        ext x; rw [sub_eq_neg_add, Real.exp_add]
      exact (hexp.const_mul (Real.exp (-logZ))).congr (.of_forall fun x ↦ by rw [h_eq])
    have h_exp_shift_one : (∫ x, Real.exp (α * dist x o ^ 2 - logZ) ∂(ref : Measure X)) = 1 := by
      have h_eq : (fun x ↦ Real.exp (α * dist x o ^ 2 - logZ)) =
          fun x ↦ Real.exp (-logZ) * Real.exp (α * dist x o ^ 2) := by
        ext x; rw [sub_eq_neg_add, Real.exp_add]
      simp_rw [h_eq, integral_const_mul]
      rw [Real.exp_neg, Real.exp_log hI_pos, inv_mul_cancel₀ hI_pos.ne']
    have hu_sum : (∫ x, u x ∂(ref : Measure X)) = 1 :=
      lintegral_rnDeriv_toReal_eq μ (ref : Measure X) hac
    have h_rhs_int : Integrable (fun x ↦ klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ) +
        max 0 logZ * u x) (ref : Measure X) :=
      (h_kl_int.add h_exp_shift_int).add (Measure.integrable_toReal_rnDeriv.const_mul _)
    have h_rhs_nn : ∀ x, 0 ≤ klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ) +
        max 0 logZ * u x := fun x ↦
      add_nonneg (add_nonneg (klFun_nonneg ENNReal.toReal_nonneg) (Real.exp_pos _).le)
        (mul_nonneg (le_max_left _ _) ENNReal.toReal_nonneg)
    have h_rhs_val : (∫ x, (klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ) +
        max 0 logZ * u x) ∂(ref : Measure X)) ≤ (M / β).toReal + 1 + max 0 logZ := by
      have h12 : Integrable (fun x ↦ klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ))
          (ref : Measure X) := h_kl_int.add h_exp_shift_int
      have h3 : Integrable (fun x ↦ max 0 logZ * u x) (ref : Measure X) :=
        Measure.integrable_toReal_rnDeriv.const_mul _
      rw [integral_add h12 h3, integral_add h_kl_int h_exp_shift_int, integral_const_mul,
        hkl_real, h_exp_shift_one, hu_sum, mul_one]
      have hkl_toReal : (klDiv μ (ref : Measure X)).toReal ≤ (M / β).toReal :=
        ENNReal.toReal_mono hMdiv.ne hkl
      linarith
    have h_lint : (∫⁻ x, ENNReal.ofReal (α * dist x o ^ 2) ∂μ) ≤
        ENNReal.ofReal ((M / β).toReal + 1 + max 0 logZ) := by
      rw [← h_with, lintegral_withDensity_eq_lintegral_mul₀
        (μ.measurable_rnDeriv (ref : Measure X)).aemeasurable (by fun_prop)]
      have h_pt2 : ∀ᵐ x ∂(ref : Measure X),
          μ.rnDeriv (ref : Measure X) x * ENNReal.ofReal (α * dist x o ^ 2) ≤
            ENNReal.ofReal (klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ) +
              max 0 logZ * u x) := by
        filter_upwards [μ.rnDeriv_lt_top (ref : Measure X)] with x hx
        rw [mul_comm, ← ENNReal.ofReal_toReal hx.ne,
          ← ENNReal.ofReal_mul (mul_nonneg hα.le (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (h_young_pt x)
      calc (∫⁻ x, μ.rnDeriv (ref : Measure X) x * ENNReal.ofReal (α * dist x o ^ 2)
              ∂(ref : Measure X))
          ≤ ∫⁻ x, ENNReal.ofReal (klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ) +
              max 0 logZ * u x) ∂(ref : Measure X) := lintegral_mono_ae h_pt2
        _ = ENNReal.ofReal (∫ x, (klFun (u x) + Real.exp (α * dist x o ^ 2 - logZ) +
              max 0 logZ * u x) ∂(ref : Measure X)) :=
            (ofReal_integral_eq_lintegral_ofReal h_rhs_int (.of_forall h_rhs_nn)).symm
        _ ≤ ENNReal.ofReal ((M / β).toReal + 1 + max 0 logZ) := ENNReal.ofReal_le_ofReal h_rhs_val
    have h_split : (∫⁻ x, ENNReal.ofReal (α * dist x o ^ 2) ∂μ) =
        ENNReal.ofReal α * ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_mul hα.le]
    have h_rhs_eq : ENNReal.ofReal ((M / β).toReal + 1 + max 0 logZ) =
        ENNReal.ofReal α * ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_mul hα.le]
      dsimp only [C]
      rw [mul_div_cancel₀ _ hα.ne']
    rw [h_split, h_rhs_eq] at h_lint
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hα).ne'
      ENNReal.ofReal_ne_top).mp h_lint

end CombinedFreeEnergy

section EuclideanGibbs

open scoped MatrixOrder

/-- Exponential quadratic moment integrability `exp(α * ‖x‖²) ∈ L¹(stdGaussian E)` for
`α < 1/2` on `E := EuclideanSpace ℝ (Fin d)` (`23.12`). -/
lemma integrable_exp_sq_stdGaussian (d : ℕ) {α : ℝ} (hα2 : α < 1 / 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (α * dist x 0 ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h_map : (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
      (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  rw [← h_map, integrable_map_measure (by fun_prop) (by fun_prop)]
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (α * dist x 0 ^ 2)) ∘
      (WithLp.toLp 2) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (α * x i ^ 2) := by
    ext x
    dsimp only [Function.comp_apply]
    rw [dist_zero_right, EuclideanSpace.norm_sq_eq]
    simp [Finset.mul_sum, Real.exp_sum]
  rw [h_eq]
  refine Integrable.fintype_prod (f := fun _ (r : ℝ) ↦ Real.exp (α * r ^ 2)) (fun _ ↦ ?_)
  have hg : Integrable (fun r : ℝ ↦ Real.exp (α * r ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (.of_forall fun _ ↦ gaussianPDF_lt_top)]
    have h_dens : (fun r : ℝ ↦ Real.exp (α * r ^ 2) * (gaussianPDF 0 1 r).toReal) =
        fun r : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - α) * r ^ 2) := by
      ext r
      rw [mul_comm, toReal_gaussianPDF r, gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one, one_div]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [h_dens]
    exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  exact hg

/-- Relative Gibbs–Boltzmann free energy wrt `stdGaussian (EuclideanSpace ℝ (Fin d))`:
shorthand for `extendedFreeEnergy V W (stdGaussian E) β` on `EuclideanSpace ℝ (Fin d)`. -/
def euclideanGibbsFreeEnergy {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (W : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (β : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  extendedFreeEnergy V W (stdGaussian (EuclideanSpace ℝ (Fin d))) β μ

/-- Sublevels of `euclideanGibbsFreeEnergy` are weakly compact and automatically satisfy a uniform
`P₂` second-moment bound via `klDiv · (stdGaussian E)` (`23.12`). -/
theorem euclideanGibbsFreeEnergy_coercive_and_compact {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hW : LowerSemicontinuous W)
    {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞) {M : ℝ≥0∞} (hM : M < ∞) :
    IsCompact {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        euclideanGibbsFreeEnergy V W β (μ : Measure _) ≤ M} ∧
      ∃ C : ℝ, ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ →
        euclideanGibbsFreeEnergy V W β μ ≤ M →
        (∫⁻ x, edist x 0 ^ 2 ∂μ) ≤ ENNReal.ofReal C := by
  let ref : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    (stdGaussian (EuclideanSpace ℝ (Fin d))).toProbabilityMeasure
  obtain ⟨_, hcomp, hP2⟩ := extended_free_energy_lsc_and_coercive hV hW ref hβ0 hβtop
  refine ⟨hcomp M hM, ?_⟩
  obtain ⟨C, hC⟩ := hP2 0 (α := 1 / 4) (by norm_num)
    (integrable_exp_sq_stdGaussian d (by norm_num)) M hM
  refine ⟨C, fun μ hμ hμM ↦ ?_⟩
  have h1 := hC μ hμ hμM
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ edist x 0 ^ 2) =
      fun x ↦ ENNReal.ofReal (dist x 0 ^ 2) := by
    ext x; rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  rwa [h_eq]

end EuclideanGibbs

end OptimizationDynamics
