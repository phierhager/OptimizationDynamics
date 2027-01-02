/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Sequences.TimeMesh
import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.MinimizingMovement.Basic
public import OptimizationDynamics.Dynamics.OptimalTransport.MultidimContinuity
public import OptimizationDynamics.Dynamics.OptimalTransport.Potential
import OptimizationDynamics.Dynamics.OptimalTransport.JKOFokkerPlanckLimit
import OptimizationDynamics.Dynamics.OptimalTransport.Variational
import OptimizationDynamics.Dynamics.OptimalTransport.WassersteinGradientFlow
import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoComplete

/-!
# Continuum JKO Weak Continuity Limit and Entropic JKO Euler–Lagrange Theory

Extends `OptimizationDynamics.Dynamics.OptimalTransport.JKOFokkerPlanckLimit` toward the full
Jordan–Kinderlehrer–Otto theorem (`[jordan1998]`, Theorem 5.1; `[ambrosio2008]`, Chapter 11):

1. **`W₂` Lipschitz duality (`abs_integral_sub_le_mul_dist_w2`)**:
   For any `K`-Lipschitz `ψ : E → ℝ` and `μ, ν ∈ P₂(E)`,
   `|∫ ψ dμ - ∫ ψ dν| ≤ K * dist μ ν` via optimal couplings and Cauchy–Schwarz.
2. **Uniform-in-`k` grid convergence (`dist_iterate_minimizingMovementLimit_le`)**:
   Extracts the uniform `W₂` rate `dist ((step τ)^[k] μ₀) (U (k * τ)) ≤ M * √(k * τ²)` from
   `minimizingMovement_meshComparison` and `minimizingMovement_convergence`.
3. **Full `β = 0` continuum weak continuity limit (`[jordan1998]`, `[ambrosio2008]`)**:
   - `potential_jko_limit_integral_continuity`: passes `potential_jko_telescoping_continuity` to
     the limit `τ_m = t / (m + 1) → 0` for any `φ : BoundedC2Test E` with `K`-Lipschitz
     `y ↦ ⟪∇ φ y, ∇ V y⟫` (covers all compactly supported `φ` even for quadratic `V`).
   - `potential_jko_limit_isWeakContinuity`: for bounded `L`-Lipschitz `∇V`, proves the full
     weak continuity PDE
     `IsWeakFokkerPlanck (fun t ↦ (U t).toProbabilityMeasure) (fun _ y ↦ -gradV y) 0 (Ioi 0)`.
4. **Jacobian first variation & `β > 0` entropic JKO Euler–Lagrange (`[jordan1998]`)**:
   - `hasDerivAt_det_one_add_smul`, `hasDerivAt_log_det_one_add_smul`:
     `(d/dε)|_{ε=0} det (1 + ε • A) = trace A` and `(d/dε)|_{ε=0} log det (1 + ε • A) = trace A`
     via elementary permutation expansion.
   - `jko_entropy_euler_lagrange`: exact discrete Euler–Lagrange equation
     `∫ ⟪y - x, ζ(y)⟫ dπ + τ ∫ ⟪∇V(y), ζ(y)⟫ dμ' - τ β ∫ div ζ(y) dμ' = 0`.
   - `jko_entropy_discrete_fokker_planck`: setting `ζ = ∇φ` yields the `O(W₂²)` discrete weak
     Fokker–Planck estimate
     `|(∫ φ dμ') - (∫ φ dμ) + τ ∫ (⟪∇φ, ∇V⟫ - β Δφ) dμ'| ≤ (φ.bound₂ / 2) * ∫ ‖y - x‖² dπ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal Gradient Laplacian RealInnerProductSpace BigOperators
open OptimizationDynamics.JKOFokkerPlanckLimit

namespace OptimizationDynamics.JKOFokkerPlanckContinuum

section PrivateHelpers

private lemma isClosed_epigraph_of_lsc' {Z : Type*} [TopologicalSpace Z] {φ : Z → ℝ}
    (hφ : LowerSemicontinuous φ) :
    IsClosed {p : Z × ℝ | p.1 ∈ (univ : Set Z) ∧ φ p.1 ≤ p.2} := by
  rw [← isOpen_compl_iff]
  have hcompl : ({p : Z × ℝ | p.1 ∈ (univ : Set Z) ∧ φ p.1 ≤ p.2})ᶜ =
      ⋃ q : ℚ, {z : Z | (q : ℝ) < φ z} ×ˢ {r : ℝ | r < (q : ℝ)} := by
    ext ⟨z, r⟩
    simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, true_and, not_le, mem_iUnion, mem_prod]
    constructor
    · intro h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact ⟨q, hq2, hq1⟩
    · rintro ⟨q, hq1, hq2⟩
      exact hq2.trans hq1
  rw [hcompl]
  exact isOpen_iUnion fun q ↦ (hφ.isOpen_preimage q).prod isOpen_Iio

@[nolint unusedArguments]
private lemma lowerSemicontinuous_potential_w2' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (o : H) {V : H → ℝ} (hV : Continuous V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2)) :
    LowerSemicontinuous (fun μ : WassersteinTwoProbability o ↦
      ∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) := by
  have hL := (lowerSemicontinuous_lintegral_probability
    ((ENNReal.continuous_ofReal.comp hV).lowerSemicontinuous)).comp
    (WassersteinTwoProbability.continuous_toProbabilityMeasure o)
  dsimp only [Function.comp_def] at hL
  have heq : (fun μ : WassersteinTwoProbability o ↦
      ∫⁻ x, ENNReal.ofReal (V x) ∂(μ.toProbabilityMeasure : Measure H)) =
      fun μ ↦ ENNReal.ofReal (∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) :=
    funext fun μ ↦ (ofReal_integral_eq_lintegral_ofReal
      (integrable_potential_of_quadratic_bound hV hnonneg C hbound μ)
      (.of_forall hnonneg)).symm
  rw [heq] at hL
  intro μ y hy
  by_cases hy0 : y < 0
  · exact Eventually.of_forall fun ν ↦ lt_of_lt_of_le hy0 (integral_nonneg hnonneg)
  · have h_enn := hL μ (ENNReal.ofReal y)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hy0)).mpr hy)
    filter_upwards [h_enn] with ν hν
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hy0)).mp hν

private lemma convexOn_of_lambda_convex' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (o : H) {V : H → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x o ^ 2)) :
    ConvexOn ℝ univ V := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hc := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  have hq : dist (a • x + b • y) o ^ 2 ≤ a * dist x o ^ 2 + b * dist y o ^ 2 := by
    have hlin : a • x + b • y - o = a • (x - o) + b • (y - o) := by
      have ho : o = (a + b) • o := by rw [hab, one_smul]
      conv_lhs => rw [ho]
      module
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hlin, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow,
      real_inner_smul_left, real_inner_smul_right]
    have hcs : inner ℝ (x - o) (y - o) ≤ ‖x - o‖ * ‖y - o‖ := real_inner_le_norm _ _
    have hsq : 0 ≤ a * b * (‖x - o‖ - ‖y - o‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have h2 : a ^ 2 * ‖x - o‖ ^ 2 + 2 * a * b * (‖x - o‖ * ‖y - o‖) + b ^ 2 * ‖y - o‖ ^ 2 ≤
        a * ‖x - o‖ ^ 2 + b * ‖y - o‖ ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq] at hsq ⊢
      nlinarith
    have h1 : 2 * (a * (b * inner ℝ (x - o) (y - o))) ≤ 2 * a * b * (‖x - o‖ * ‖y - o‖) := by
      have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
      nlinarith
    linarith
  have hκ2 : 0 ≤ κ / 2 := by positivity
  simp only [smul_eq_mul] at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_left hq hκ2]

private lemma integrable_dist_sq_optimalPlan' {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {o : E}
    (μ ν : WassersteinTwoProbability o) :
    let π := ((WassersteinTwoProbability.optimalPlan μ ν : ProbabilityMeasure (E × E)) :
      Measure (E × E))
    Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) π ∧
      ∫ p : E × E, dist p.1 p.2 ^ 2 ∂π = dist μ ν ^ 2 := by
  intro π
  have hopt := WassersteinTwoProbability.optimalPlan_cost μ ν
  have hcost_eq : wassersteinTwoCost (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E) = ENNReal.ofReal (dist μ ν ^ 2) := by
    have heq_e : edist μ ν ^ 2 = wassersteinTwoCost (μ.toProbabilityMeasure : Measure E)
        (ν.toProbabilityMeasure : Measure E) := by
      change (wassersteinTwoCost _ _ ^ (1 / 2 : ℝ)) ^ 2 = _
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [← heq_e, ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
  have hfin : ∫⁻ p : E × E, edist p.1 p.2 ^ 2 ∂π < ∞ := by
    rw [hopt, hcost_eq]; exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) π :=
    ⟨(by fun_prop : Measurable fun p : E × E ↦ dist p.1 p.2 ^ 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr
        (by simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hfin)⟩
  refine ⟨hint, ?_⟩
  have h1 : ENNReal.ofReal (∫ p : E × E, dist p.1 p.2 ^ 2 ∂π) = ENNReal.ofReal (dist μ ν ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have heq : (∫⁻ p : E × E, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π) =
        ∫⁻ p : E × E, edist p.1 p.2 ^ 2 ∂π := by
      congr 1; funext p; rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
    rw [heq, hopt, hcost_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp h1

@[nolint unusedArguments]
private lemma cauchy_schwarz_prob {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π]
    {a b : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω)
    (ha_m : StronglyMeasurable a) (hb_m : StronglyMeasurable b)
    (ha2 : Integrable (fun ω ↦ a ω ^ 2) π) (hb2 : Integrable (fun ω ↦ b ω ^ 2) π) :
    Integrable (fun ω ↦ a ω * b ω) π ∧
      ∫ ω, a ω * b ω ∂π ≤ Real.sqrt (∫ ω, a ω ^ 2 ∂π) * Real.sqrt (∫ ω, b ω ^ 2 ∂π) := by
  have hab : Integrable (fun ω ↦ a ω * b ω) π := by
    refine ((ha2.add hb2).const_mul (1 / 2 : ℝ)).mono' (ha_m.mul hb_m).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ha ω) (hb ω))]
    change a ω * b ω ≤ 1 / 2 * (a ω ^ 2 + b ω ^ 2)
    nlinarith [sq_nonneg (a ω - b ω)]
  refine ⟨hab, ?_⟩
  set A : ℝ := ∫ ω, a ω ^ 2 ∂π
  set B : ℝ := ∫ ω, b ω ^ 2 ∂π
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * (∫ ω, a ω * b ω ∂π) + B := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * a ω - b ω) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (t * a ω - b ω) ^ 2 ∂π = t ^ 2 * A - 2 * t * (∫ ω, a ω * b ω ∂π) + B := by
      have hfn : (fun ω ↦ (t * a ω - b ω) ^ 2) =
          fun ω ↦ (t ^ 2 * a ω ^ 2 - (2 * t) * (a ω * b ω)) + b ω ^ 2 := by funext ω; ring
      have h1 : ∫ ω, (t ^ 2 * a ω ^ 2 - (2 * t) * (a ω * b ω)) + b ω ^ 2 ∂π =
          (∫ ω, t ^ 2 * a ω ^ 2 - (2 * t) * (a ω * b ω) ∂π) + ∫ ω, b ω ^ 2 ∂π :=
        integral_add ((ha2.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))) hb2
      have h2 : ∫ ω, (t ^ 2 * a ω ^ 2 - (2 * t) * (a ω * b ω)) ∂π =
          (∫ ω, t ^ 2 * a ω ^ 2 ∂π) - ∫ ω, (2 * t) * (a ω * b ω) ∂π :=
        integral_sub (ha2.const_mul (t ^ 2)) (hab.const_mul (2 * t))
      rw [hfn, h1, h2, integral_const_mul, integral_const_mul]
    linarith
  have hsq : (∫ ω, a ω * b ω ∂π) ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have h0 : ∀ t : ℝ, 0 ≤ -2 * t * (∫ ω, a ω * b ω ∂π) + B := fun t ↦ by
        simpa [hA0] using hquad t
      have hI : ∫ ω, a ω * b ω ∂π = 0 := by
        by_contra hne
        have hpos : 0 < (∫ ω, a ω * b ω ∂π) ^ 2 := sq_pos_of_ne_zero hne
        specialize h0 ((B + 1) / (2 * ∫ ω, a ω * b ω ∂π))
        have hcancel : 2 * ((B + 1) / (2 * ∫ ω, a ω * b ω ∂π)) * (∫ ω, a ω * b ω ∂π) = B + 1 := by
          field_simp [hne]
        linarith
      simp [hI, hA0]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      specialize hquad ((∫ ω, a ω * b ω ∂π) / A)
      have hmul := mul_le_mul_of_nonneg_left hquad hApos.le
      have hsimp : A * (((∫ ω, a ω * b ω ∂π) / A) ^ 2 * A -
          2 * ((∫ ω, a ω * b ω ∂π) / A) * (∫ ω, a ω * b ω ∂π) + B) =
          A * B - (∫ ω, a ω * b ω ∂π) ^ 2 := by field_simp [hApos.ne']; ring
      linarith
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hsq

private lemma potential_initial_slope_le' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (o : H) {V : H → ℝ} (hV : Continuous V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    {g : H → H} (hg_sub : ∀ x y, V x - V y ≤ inner ℝ (g x) (x - y))
    {μ₀ : WassersteinTwoProbability o} (hg_m : StronglyMeasurable g)
    (hg_lp2 : MemLp g 2 (μ₀.toProbabilityMeasure : Measure H))
    (z : WassersteinTwoProbability o) :
    (∫ x, V x ∂(μ₀.toProbabilityMeasure : Measure H)) -
        (∫ x, V x ∂(z.toProbabilityMeasure : Measure H)) ≤
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure H)) * dist μ₀ z := by
  let π := ((WassersteinTwoProbability.optimalPlan μ₀ z : ProbabilityMeasure (H × H)) :
    Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_optimalPlan μ₀ z
  have hi_0 := integrable_potential_of_quadratic_bound hV hnonneg C hbound μ₀
  have hi_z := integrable_potential_of_quadratic_bound hV hnonneg C hbound z
  have hi_fst : Integrable (fun p : H × H ↦ V p.1) π :=
    (integrable_map_measure hV.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hπ.map_fst ▸ hi_0)
  have hi_snd : Integrable (fun p : H × H ↦ V p.2) π :=
    (integrable_map_measure hV.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (hπ.map_snd ▸ hi_z)
  have hg2 : Integrable (fun x : H ↦ ‖g x‖ ^ 2) (μ₀.toProbabilityMeasure : Measure H) :=
    hg_lp2.norm.integrable_sq
  have hi_g2 : Integrable (fun p : H × H ↦ ‖g p.1‖ ^ 2) π :=
    (integrable_map_measure
      ((continuous_pow 2).comp_stronglyMeasurable hg_m.norm).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hπ.map_fst ▸ hg2)
  obtain ⟨hi_d2, hd_eq⟩ := integrable_dist_sq_optimalPlan' μ₀ z
  obtain ⟨hi_cs, hcs⟩ := cauchy_schwarz_prob π
    (a := fun p : H × H ↦ ‖g p.1‖) (b := fun p : H × H ↦ dist p.1 p.2)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ dist_nonneg)
    ((hg_m.comp_measurable measurable_fst).norm) (by fun_prop) hi_g2 hi_d2
  have hpt : ∀ p : H × H, V p.1 - V p.2 ≤ ‖g p.1‖ * dist p.1 p.2 := fun p ↦
    (hg_sub p.1 p.2).trans ((real_inner_le_norm _ _).trans (by rw [dist_eq_norm]))
  have hint := integral_mono (hi_fst.sub hi_snd) hi_cs hpt
  have h1 : (∫ p : H × H, V p.1 ∂π) = ∫ x, V x ∂(μ₀.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hV.aestronglyMeasurable]
  have h2 : (∫ p : H × H, V p.2 ∂π) = ∫ x, V x ∂(z.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable hV.aestronglyMeasurable]
  have hg_eq : (∫ p : H × H, ‖g p.1‖ ^ 2 ∂π) =
      ∫ x, ‖g x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_fst]
    exact (integral_map measurable_fst.aemeasurable
      ((continuous_pow 2).comp_stronglyMeasurable hg_m.norm).aestronglyMeasurable
      (f := fun x : H ↦ ‖g x‖ ^ 2)).symm
  have hsub_eq : ∫ p : H × H, (V p.1 - V p.2) ∂π =
      (∫ p : H × H, V p.1 ∂π) - (∫ p : H × H, V p.2 ∂π) := integral_sub hi_fst hi_snd
  dsimp only [Pi.sub_apply] at hint
  rw [hg_eq, hd_eq, Real.sqrt_sq dist_nonneg] at hcs
  linarith

end PrivateHelpers

section WassersteinLipschitzDuality

/-- For any `K`-Lipschitz function `ψ : E → ℝ` on a separable complete metric space,
`|∫ ψ dμ - ∫ ψ dν| ≤ K * dist μ ν` in `WassersteinTwoProbability o`. -/
theorem abs_integral_sub_le_mul_dist_w2 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {o : E}
    {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (μ ν : WassersteinTwoProbability o) :
    |(∫ x, ψ x ∂(μ.toProbabilityMeasure : Measure E)) -
      (∫ y, ψ y ∂(ν.toProbabilityMeasure : Measure E))| ≤ (K : ℝ) * dist μ ν := by
  have hψ_int : ∀ η : WassersteinTwoProbability o,
      Integrable ψ (η.toProbabilityMeasure : Measure E) := fun η ↦ by
    have hsq : Integrable (fun x : E ↦ dist x o ^ 2) (η.toProbabilityMeasure : Measure E) := by
      refine ⟨(by fun_prop : Measurable fun x : E ↦ dist x o ^ 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr ?_⟩
      simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using η.finiteMoment
    have hdom : Integrable (fun x : E ↦ |ψ o| + (K : ℝ) * (1 + dist x o ^ 2))
        (η.toProbabilityMeasure : Measure E) :=
      (integrable_const _).add (((integrable_const _).add hsq).const_mul _)
    refine hdom.mono' hψ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hlip := hψ.dist_le_mul x o
    rw [Real.dist_eq] at hlip
    have htri : |ψ x| ≤ |ψ x - ψ o| + |ψ o| := by
      simpa only [sub_add_cancel] using abs_add_le (ψ x - ψ o) (ψ o)
    have h1 : dist x o ≤ 1 + dist x o ^ 2 := by nlinarith [sq_nonneg (dist x o - 1 / 2)]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := K.2
    have hmul : (K : ℝ) * dist x o ≤ (K : ℝ) * (1 + dist x o ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hK_nn
    change |ψ x| ≤ |ψ o| + (K : ℝ) * (1 + dist x o ^ 2)
    linarith [hlip, htri, hmul]
  let π := ((WassersteinTwoProbability.optimalPlan μ ν : ProbabilityMeasure (E × E)) :
    Measure (E × E))
  have hπ := WassersteinTwoProbability.isCoupling_optimalPlan μ ν
  have h1 : Integrable (fun p : E × E ↦ ψ p.1) π :=
    (integrable_map_measure hψ.continuous.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hπ.map_fst ▸ hψ_int μ)
  have h2 : Integrable (fun p : E × E ↦ ψ p.2) π :=
    (integrable_map_measure hψ.continuous.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (hπ.map_snd ▸ hψ_int ν)
  obtain ⟨hsq_int, hsq_eq⟩ := integrable_dist_sq_optimalPlan' μ ν
  obtain ⟨hdist_int, hcs⟩ := cauchy_schwarz_prob π
    (a := fun _ ↦ (1 : ℝ)) (b := fun p : E × E ↦ dist p.1 p.2)
    (fun _ ↦ zero_le_one) (fun _ ↦ dist_nonneg)
    stronglyMeasurable_const (by fun_prop) (integrable_const _) hsq_int
  have hcs' : ∫ p : E × E, dist p.1 p.2 ∂π ≤ dist μ ν := by
    rw [hsq_eq, Real.sqrt_sq dist_nonneg] at hcs
    simpa only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Real.sqrt_one] using hcs
  have hμ_eq : ∫ x, ψ x ∂(μ.toProbabilityMeasure : Measure E) = ∫ p, ψ p.1 ∂π := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hψ.continuous.aestronglyMeasurable]
  have hν_eq : ∫ y, ψ y ∂(ν.toProbabilityMeasure : Measure E) = ∫ p, ψ p.2 ∂π := by
    rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable hψ.continuous.aestronglyMeasurable]
  rw [hμ_eq, hν_eq, ← integral_sub h1 h2]
  calc |∫ p, (ψ p.1 - ψ p.2) ∂π|
      ≤ ∫ p, |ψ p.1 - ψ p.2| ∂π := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun p : E × E ↦ ψ p.1 - ψ p.2)
    _ ≤ ∫ p, (K : ℝ) * dist p.1 p.2 ∂π :=
        integral_mono (h1.sub h2).abs
          ((hdist_int.congr (ae_of_all _ fun _ ↦ one_mul _)).const_mul _)
          fun p ↦ by simpa only [Real.dist_eq] using hψ.dist_le_mul p.1 p.2
    _ = (K : ℝ) * ∫ p, dist p.1 p.2 ∂π := integral_const_mul _ _
    _ ≤ (K : ℝ) * dist μ ν := mul_le_mul_of_nonneg_left hcs' K.2

end WassersteinLipschitzDuality

section PotentialJKOContinuumLimit

/-- Uniform-mesh minimizing-movement limit curve (definitionally identical to
`minimizingMovementLimit`, exposed locally so `JKOFokkerPlanckContinuum` can prove uniform
grid error rates and Lipschitz continuity without modifying `MinimizingMovement/Limit.lean`). -/
def jkoLimitCurve {Z : Type*} [TopologicalSpace Z] (step : ℝ → Z → Z) (x : Z) (t : ℝ) : Z :=
  letI : Nonempty Z := ⟨x⟩
  if 0 < t then limUnder atTop (fun n : ℕ ↦ (step (uniformTimeStep t n))^[n + 1] x) else x

@[simp]
theorem jkoLimitCurve_zero {Z : Type*} [TopologicalSpace Z] (step : ℝ → Z → Z) (x : Z) :
    jkoLimitCurve step x 0 = x := by
  simp [jkoLimitCurve]

/-- Uniform-in-`k` `W₂` error estimate between `(step τ)^[k] x` and `jkoLimitCurve step x`
at time `k * τ`, derived from `minimizingMovement_meshComparison` and
`minimizingMovement_convergence`. -/
theorem dist_iterate_jkoLimitCurve_le {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {S : Set Z} {G : AnchoredGeodesicSpace Z} {φ : Z → ℝ} {M : ℝ} {x : Z}
    {step : ℝ → Z → Z}
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z)
    (hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep φ S τ z (step τ z))
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    dist ((step τ)^[k] x) (jkoLimitCurve step x ((k : ℝ) * τ)) ≤
      M * Real.sqrt ((k : ℝ) * τ ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [jkoLimitCurve_zero]
  let t : ℝ := (k : ℝ) * τ
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hτ
  have hconv := minimizingMovement_convergence hd hS hclosed hφ hx hM hs ht
    (fun m z ↦ hstep (uniformTimeStep t m) (uniformTimeStep_pos ht m) z)
  let p : Z := jkoLimitCurve step x t
  have hp : Tendsto (fun m : ℕ ↦ (step (uniformTimeStep t m))^[m + 1] x) atTop (𝓝 p) := by
    dsimp only [p, jkoLimitCurve]
    rw [ite_eq_left ht]
    apply tendsto_nhds_limUnder
    obtain ⟨q, _, hq⟩ := hconv
    exact ⟨q, hq⟩
  have hDlim : Tendsto (fun m : ℕ ↦
      dist ((step τ)^[k] x) ((step (uniformTimeStep t m))^[m + 1] x) ^ 2)
      atTop (𝓝 (dist ((step τ)^[k] x) p ^ 2)) :=
    (tendsto_const_nhds.dist hp).pow 2
  have hRlim : Tendsto (fun m : ℕ ↦ M ^ 2 * ((k : ℝ) * τ ^ 2 + t * uniformTimeStep t m))
      atTop (𝓝 (M ^ 2 * ((k : ℝ) * τ ^ 2))) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_uniformTimeStep t).const_mul t).const_add ((k : ℝ) * τ ^ 2)).const_mul (M ^ 2)
  have hsq : dist ((step τ)^[k] x) p ^ 2 ≤ M ^ 2 * ((k : ℝ) * τ ^ 2) := by
    refine le_of_tendsto_of_tendsto' hDlim hRlim fun m ↦ ?_
    have hh := minimizingMovement_meshComparison hd hS hφ hτ (uniformTimeStep_pos ht m)
      (hstep τ hτ) (hstep (uniformTimeStep t m) (uniformTimeStep_pos ht m)) hx hM hs k (m + 1)
    have hm1 : ((m : ℝ) + 1) * uniformTimeStep t m = t := mul_uniformTimeStep t m
    have hmsq : ((m : ℝ) + 1) * uniformTimeStep t m ^ 2 = t * uniformTimeStep t m := by
      rw [pow_two, ← mul_assoc, hm1]
    have hdiff : (k : ℝ) * τ - ((m : ℝ) + 1) * uniformTimeStep t m = 0 := by
      rw [hm1]; dsimp [t]; ring
    simpa only [hdiff, zero_pow two_ne_zero, zero_add, Nat.cast_add, Nat.cast_one, hmsq] using hh
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  exact Real.le_sqrt_of_sq_le hsq

/-- Global `M`-Lipschitz continuity of `jkoLimitCurve step x` on `Ici 0`. -/
theorem jkoLimitCurve_dist_le {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {S : Set Z} {G : AnchoredGeodesicSpace Z} {φ : Z → ℝ} {M : ℝ} {x : Z}
    {step : ℝ → Z → Z}
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z)
    (hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep φ S τ z (step τ z))
    {s t : ℝ} (hs_nn : 0 ≤ s) (ht_nn : 0 ≤ t) :
    dist (jkoLimitCurve step x s) (jkoLimitCurve step x t) ≤ M * |s - t| := by
  have h_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      dist (jkoLimitCurve step x a) (jkoLimitCurve step x b) ≤ M * (b - a) := fun {a b} ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [jkoLimitCurve_zero, sub_zero]
      have hconv := minimizingMovement_convergence hd hS hclosed hφ hx hM hs hlt
        (fun m z ↦ hstep (uniformTimeStep b m) (uniformTimeStep_pos hlt m) z)
      have hp : Tendsto (fun m : ℕ ↦ (step (uniformTimeStep b m))^[m + 1] x)
          atTop (𝓝 (jkoLimitCurve step x b)) := by
        dsimp only [jkoLimitCurve]; rw [ite_eq_left hlt]
        exact tendsto_nhds_limUnder (let ⟨q, _, hq⟩ := hconv; ⟨q, hq⟩)
      have hR : Tendsto (fun m : ℕ ↦ M * Real.sqrt (b ^ 2 + b * uniformTimeStep b m))
          atTop (𝓝 (M * b)) := by
        have h1 := (((tendsto_uniformTimeStep b).const_mul b).const_add (b ^ 2)).sqrt.const_mul M
        simpa only [mul_zero, add_zero, Real.sqrt_sq hlt.le] using h1
      refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hp) hR fun m ↦ ?_
      have hh := minimizingMovement_meshComparison hd hS hφ (uniformTimeStep_pos hlt m)
        (uniformTimeStep_pos hlt m) (hstep _ (uniformTimeStep_pos hlt m))
        (hstep _ (uniformTimeStep_pos hlt m)) hx hM hs 0 (m + 1)
      have hm1 : ((m : ℝ) + 1) * uniformTimeStep b m = b := mul_uniformTimeStep b m
      have hmsq : ((m : ℝ) + 1) * uniformTimeStep b m ^ 2 = b * uniformTimeStep b m := by
        rw [pow_two, ← mul_assoc, hm1]
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul,
        Nat.cast_add, Nat.cast_one, hm1, hmsq] at hh
      rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
      exact Real.le_sqrt_of_sq_le (by linarith [show (-b) ^ 2 = b ^ 2 by ring])
    · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      have hca := minimizingMovement_convergence hd hS hclosed hφ hx hM hs ha_pos
        (fun m z ↦ hstep (uniformTimeStep a m) (uniformTimeStep_pos ha_pos m) z)
      have hcb := minimizingMovement_convergence hd hS hclosed hφ hx hM hs hb_pos
        (fun m z ↦ hstep (uniformTimeStep b m) (uniformTimeStep_pos hb_pos m) z)
      have hpa : Tendsto (fun m : ℕ ↦ (step (uniformTimeStep a m))^[m + 1] x)
          atTop (𝓝 (jkoLimitCurve step x a)) := by
        dsimp only [jkoLimitCurve]; rw [ite_eq_left ha_pos]
        exact tendsto_nhds_limUnder (let ⟨q, _, hq⟩ := hca; ⟨q, hq⟩)
      have hpb : Tendsto (fun m : ℕ ↦ (step (uniformTimeStep b m))^[m + 1] x)
          atTop (𝓝 (jkoLimitCurve step x b)) := by
        dsimp only [jkoLimitCurve]; rw [ite_eq_left hb_pos]
        exact tendsto_nhds_limUnder (let ⟨q, _, hq⟩ := hcb; ⟨q, hq⟩)
      have hR : Tendsto (fun m : ℕ ↦ M * Real.sqrt ((a - b) ^ 2 +
          a * uniformTimeStep a m + b * uniformTimeStep b m)) atTop (𝓝 (M * (b - a))) := by
        have h1 := ((((tendsto_uniformTimeStep a).const_mul a).const_add ((a - b) ^ 2)).add
          ((tendsto_uniformTimeStep b).const_mul b)).sqrt.const_mul M
        simpa only [mul_zero, add_zero, show (a - b) ^ 2 = (b - a) ^ 2 by ring,
          Real.sqrt_sq (sub_nonneg.mpr hab)] using h1
      refine le_of_tendsto_of_tendsto' (hpa.dist hpb) hR fun m ↦ ?_
      have hh := minimizingMovement_meshComparison hd hS hφ (uniformTimeStep_pos ha_pos m)
        (uniformTimeStep_pos hb_pos m) (hstep _ (uniformTimeStep_pos ha_pos m))
        (hstep _ (uniformTimeStep_pos hb_pos m)) hx hM hs (m + 1) (m + 1)
      have hma : ((m : ℝ) + 1) * uniformTimeStep a m = a := mul_uniformTimeStep a m
      have hmb : ((m : ℝ) + 1) * uniformTimeStep b m = b := mul_uniformTimeStep b m
      have hsqa : ((m : ℝ) + 1) * uniformTimeStep a m ^ 2 = a * uniformTimeStep a m := by
        rw [pow_two, ← mul_assoc, hma]
      have hsqb : ((m : ℝ) + 1) * uniformTimeStep b m ^ 2 = b * uniformTimeStep b m := by
        rw [pow_two, ← mul_assoc, hmb]
      simp only [Nat.cast_add, Nat.cast_one, hma, hmb, hsqa, hsqb] at hh
      rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
      exact Real.le_sqrt_of_sq_le (by linarith)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; exact h_le hs_nn hst
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact h_le ht_nn hts

/-- **Right-endpoint Riemann sum convergence for continuous functions on `[0, t]`.** -/
lemma tendsto_right_riemann_sum' {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun m : ℕ ↦
      (t / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1),
        f (((k + 1 : ℕ) : ℝ) * (t / ((m : ℝ) + 1))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  have huc : UniformContinuousOn f (Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * t)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  refine ⟨N, fun m hm ↦ ?_⟩
  set h : ℝ := t / ((m : ℝ) + 1)
  have hh_pos : 0 < h := div_pos ht (by positivity)
  have hh_lt : h < δ := by
    have hm1 : t / δ < (m : ℝ) + 1 := lt_of_lt_of_le hN (by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ).mp hm1])
  have hsum_eq : h * ∑ k ∈ Finset.range (m + 1), f (((k + 1 : ℕ) : ℝ) * h) =
      ∑ k ∈ Finset.range (m + 1),
        ∫ _s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f (((k + 1 : ℕ) : ℝ) * h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1; push_cast; ring
  have hint_eq : ∫ s in (0 : ℝ)..t, f s =
      ∑ k ∈ Finset.range (m + 1),
        ∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f s := by
    have hsub_int : ∀ k < m + 1,
        IntervalIntegrable f volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := fun k hk ↦ by
      have hk_le : k + 1 ≤ m + 1 := Nat.succ_le_of_lt hk
      refine (hf.mono ?_).intervalIntegrable_of_Icc (by push_cast; linarith)
      intro s hs
      refine ⟨le_trans (by positivity) hs.1, hs.2.trans ?_⟩
      calc ((k + 1 : ℕ) : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh_pos.le
        _ = t := by dsimp [h]; push_cast; field_simp
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals hsub_int
    have h0 : ((0 : ℕ) : ℝ) * h = 0 := by simp
    have ht_eq : ((m + 1 : ℕ) : ℝ) * h = t := by dsimp [h]; push_cast; field_simp
    simpa only [h0, ht_eq] using hsplit.symm
  rw [Real.dist_eq, hsum_eq, hint_eq, ← Finset.sum_sub_distrib]
  have hcell : ∀ k ∈ Finset.range (m + 1),
      |(∫ _s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f (((k + 1 : ℕ) : ℝ) * h)) -
        (∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f s)| ≤ (ε / (2 * t)) * h := fun k hk ↦ by
    have hk_le : k + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    have hint_f : IntervalIntegrable f volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
      refine (hf.mono ?_).intervalIntegrable_of_Icc hle
      intro s hs
      refine ⟨le_trans (by positivity) hs.1, hs.2.trans ?_⟩
      calc ((k + 1 : ℕ) : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh_pos.le
        _ = t := by dsimp [h]; push_cast; field_simp
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_f]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * t))
      (f := fun s ↦ f (((k + 1 : ℕ) : ℝ) * h) - f s) fun s hs ↦ by
      rw [uIoc_of_le hle] at hs
      have hmem1 : ((k + 1 : ℕ) : ℝ) * h ∈ Icc 0 t := by
        refine ⟨by positivity, ?_⟩
        calc ((k + 1 : ℕ) : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh_pos.le
          _ = t := by dsimp [h]; push_cast; field_simp
      have hmem2 : s ∈ Icc 0 t := ⟨le_trans (by positivity) hs.1.le, hs.2.trans hmem1.2⟩
      have hd_lt : dist (((k + 1 : ℕ) : ℝ) * h) s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        have : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
        linarith [hs.1]
      simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ_uc _ hmem1 _ hmem2 hd_lt).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm
    have hlen : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
    rwa [hlen] at hnorm
  have hsum_le : |∑ k ∈ Finset.range (m + 1),
        ((∫ _s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f (((k + 1 : ℕ) : ℝ) * h)) -
          (∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f s))| ≤ ε / 2 := by
    calc _ ≤ ∑ _k ∈ Finset.range (m + 1), (ε / (2 * t)) * h :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [h]; push_cast; field_simp [ht.ne']
  linarith

private lemma convex_subgrad_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : E → ℝ} {gradV : E → E}
    (hV : ∀ x, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hcvx0 : ConvexOn ℝ univ V) (x y : E) :
    V x - V y ≤ inner ℝ (gradV x) (x - y) := by
  let f : ℝ → ℝ := fun s ↦ V (x + s • (y - x))
  have hf_d : HasDerivAt f (inner ℝ (gradV x) (y - x)) 0 := by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hx' : HasFDerivAt V (innerSL ℝ (gradV x)) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hV x
    exact hx'.comp_hasDerivAt 0 hl
  have hlim : Tendsto (fun s : ℝ ↦ (f s - f 0) / s) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradV x) (y - x))) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hf_d).mono_left
      (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt hs)
    refine hd.congr fun s ↦ ?_
    change s⁻¹ • (f (0 + s) - f 0) = (f s - f 0) / s
    rw [zero_add, smul_eq_mul, div_eq_inv_mul]
  have hle : inner ℝ (gradV x) (y - x) ≤ V y - V x :=
    le_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hc := hcvx0.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
      have heq : (1 - s) • x + s • y = x + s • (y - x) := by module
      rw [heq] at hc
      have h0 : f 0 = V x := by simp [f]
      have hfs : f s ≤ (1 - s) * V x + s * V y := by
        simpa only [f, smul_eq_mul] using hc
      rw [h0]
      exact (div_le_iff₀ hs.1).mpr (by linarith))
  have hneg : -inner ℝ (gradV x) (y - x) = inner ℝ (gradV x) (x - y) := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- **Full `β = 0` JKO discrete-to-continuous integral weak continuity limit**
(`[jordan1998]`, `[ambrosio2008]` Ch. 11).
For any `C¹` `κ`-convex (`κ ≥ 0`) nonnegative potential `V : E → ℝ` with quadratic upper bound,
`μ₀ ∈ P₂(E)`, and `φ : BoundedC2Test E` such that `y ↦ ⟪∇ φ y, ∇ V y⟫` is `K`-Lipschitz,
the continuum `W₂` EVI gradient flow `U` satisfies the exact weak continuity integral equation
`(∫ φ d(U t)) - (∫ φ dμ₀) = -∫ s in 0..t, ∫ ⟪∇ φ, ∇ V⟫ d(U s)` for all `t ≥ 0`.
Adapted; differs from [ambrosio2008] in formalization scope. -/
@[main_result, cite ambrosio2008
  "Chapter 11 (Potential JKO discrete-to-continuous weak continuity limit)" (relation := adapted)]
theorem potential_jko_limit_integral_continuity {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hV_cont : Continuous V) (hnonneg : ∀ x, 0 ≤ V x)
    (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x 0 ^ 2))
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x 0 ^ 2))
    (hcvx0 : ConvexOn ℝ univ V)
    (μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)))
    (hgradV_m : StronglyMeasurable gradV)
    (hgradV_lp2 : MemLp gradV 2 (μ₀.toProbabilityMeasure : Measure _))
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    {K : ℝ≥0}
    (hpair_lip : LipschitzWith K (fun y ↦ inner ℝ (gradient φ y) (gradV y))) :
    let step : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
        WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) :=
      fun τ μ ↦ if hτ : 0 < τ then potentialJKOStep hV_cont hcvx0 hτ μ else μ
    let U := jkoLimitCurve step μ₀
    ∀ t : ℝ, 0 ≤ t →
      (∫ x, φ x ∂((U t).toProbabilityMeasure : Measure _)) -
        (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure _)) =
      -∫ s in (0 : ℝ)..t,
        ∫ y, inner ℝ (gradient φ y) (gradV y) ∂((U s).toProbabilityMeasure : Measure _) := by
  intro step U t ht_nn
  rcases eq_or_lt_of_le ht_nn with rfl | ht
  · simp [U, jkoLimitCurve_zero]
  let E := EuclideanSpace ℝ (Fin d)
  let energy : WassersteinTwoProbability (0 : E) → ℝ :=
    fun μ ↦ ∫ x, V x ∂(μ.toProbabilityMeasure : Measure E)
  let M : ℝ := Real.sqrt (∫ x, ‖gradV x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure E))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hsub : ∀ x y : E, V x - V y ≤ inner ℝ (gradV x) (x - y) :=
    convex_subgrad_of_hasFDerivAt hV hcvx0
  have hS : (wassersteinTwoAnchoredGeodesicSpace (0 : E)).InterpClosed (univ : Set _) :=
    fun _ _ _ _ _ _ _ _ ↦ mem_univ _
  have hφ_κ :=
    potential_strong_geodesic_convex_of_lambda_convex 0 hV_cont hnonneg C hbound hκ hconv
  have hφ0 :
      (wassersteinTwoAnchoredGeodesicSpace (0 : E)).StrongGeodesicConvexOn univ 0 energy := by
    intro b y hy z hz r hr hr'
    have hn : 0 ≤ κ / 2 * r * (1 - r) *
        (wassersteinTwoAnchoredGeodesicSpace (0 : E)).dsq y z :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr) (sub_nonneg.mpr hr'))
        ((wassersteinTwoAnchoredGeodesicSpace (0 : E)).dsq_nonneg y z)
    simpa only [zero_div, zero_mul, sub_zero] using
      (hφ_κ b hy hz r hr hr').trans (sub_le_self _ hn)
  have hs : ∀ z ∈ (univ : Set (WassersteinTwoProbability (0 : E))),
      energy μ₀ - energy z ≤ M * dist μ₀ z :=
    fun z _ ↦ potential_initial_slope_le' 0 hV_cont hnonneg C hbound hsub hgradV_m hgradV_lp2 z
  have hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep energy univ τ z (step τ z) := by
    intro τ hτ z
    have heq : step τ z = potentialJKOStep hV_cont hcvx0 hτ z := dite_eq_left hτ
    rw [heq]
    exact IsJKOStep.isMinimizingMovementStep
      (isJKOStep_potentialJKOStep hV_cont hcvx0 hnonneg C hbound hτ z)
  have hU_cont : ContinuousOn U (Icc 0 t) := by
    have hL : LipschitzOnWith ⟨M, hM⟩ U (Icc 0 t) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs_m r hr_m ↦ ?_
      change dist (U s) (U r) ≤ M * dist s r
      rw [Real.dist_eq]
      exact jkoLimitCurve_dist_le (wassersteinTwoAnchoredGeodesicSpace_dsq (0 : E))
        hS isClosed_univ hφ0 (mem_univ μ₀) hM hs hstep hs_m.1 hr_m.1
    exact hL.continuousOn
  have hφ_lip : LipschitzWith ⟨φ.bound₁, φ.nonneg₁⟩ (φ : E → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := (φ : E → ℝ)) (f' := fderiv ℝ φ) (C := φ.bound₁)
      (fun z _ ↦ (φ.differentiable z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ ↦ φ.le_bound₁ z) (mem_univ y) (mem_univ x)
    rw [Real.norm_eq_abs] at h
    exact h
  let ψ : E → ℝ := fun y ↦ inner ℝ (gradient φ y) (gradV y)
  let f : ℝ → ℝ := fun s ↦ ∫ y, ψ y ∂((U s).toProbabilityMeasure : Measure E)
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    refine Metric.continuousOn_iff.mpr fun s hs_m ε hε ↦ ?_
    by_cases hK0 : (K : ℝ) = 0
    · refine ⟨1, one_pos, fun r _ _ ↦ ?_⟩
      have hd := abs_integral_sub_le_mul_dist_w2 hpair_lip (U r) (U s)
      rw [hK0, zero_mul] at hd
      exact lt_of_le_of_lt (by simpa [Real.dist_eq, f, ψ] using hd) hε
    have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK0)
    obtain ⟨δ, hδ, hδ_U⟩ := Metric.continuousOn_iff.mp hU_cont s hs_m (ε / (K : ℝ))
      (div_pos hε hKpos)
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hd := abs_integral_sub_le_mul_dist_w2 hpair_lip (U r) (U s)
    calc dist (f r) (f s) ≤ (K : ℝ) * dist (U r) (U s) := by simpa [Real.dist_eq, f, ψ] using hd
      _ < (K : ℝ) * (ε / (K : ℝ)) := mul_lt_mul_of_pos_left (hδ_U r hr hdist) hKpos
      _ = ε := by field_simp [hKpos.ne']
  have hriem := tendsto_right_riemann_sum' ht hf_cont
  have hgrid : ∀ m : ℕ,
      let τ := t / ((m : ℝ) + 1)
      |(∫ x, φ x ∂((U t).toProbabilityMeasure : Measure E)) -
        (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
        τ * ∑ k ∈ Finset.range (m + 1), f (((k + 1 : ℕ) : ℝ) * τ)| ≤
      φ.bound₁ * (M * Real.sqrt (t * τ)) +
        t * (K : ℝ) * (M * Real.sqrt (t * τ)) +
        φ.bound₂ * τ * energy μ₀ := fun m ↦ by
    intro τ
    have hτ : 0 < τ := div_pos ht (by positivity)
    have hstep_eq : step τ = potentialJKOStep hV_cont hcvx0 hτ := by
      funext z; exact dite_eq_left hτ
    have htel := potential_jko_telescoping_continuity hV hV_cont hcvx0 hnonneg C hbound
      hτ μ₀ φ (m + 1)
    rw [← hstep_eq] at htel
    have hτ_mul : ((m + 1 : ℕ) : ℝ) * τ = t := by dsimp [τ]; push_cast; field_simp
    have hdist_k : ∀ k : ℕ, k ≤ m + 1 →
        dist ((step τ)^[k] μ₀) (U ((k : ℝ) * τ)) ≤ M * Real.sqrt (t * τ) := fun k hk ↦ by
      have hd := dist_iterate_jkoLimitCurve_le
        (wassersteinTwoAnchoredGeodesicSpace_dsq (0 : E))
        hS isClosed_univ hφ0 (mem_univ μ₀) hM hs hstep hτ k
      refine hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM)
      calc (k : ℝ) * τ ^ 2 = ((k : ℝ) * τ) * τ := by ring
        _ ≤ (((m + 1 : ℕ) : ℝ) * τ) * τ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hτ.le) hτ.le
        _ = t * τ := by rw [hτ_mul]
    have h_end : |(∫ x, φ x ∂((U t).toProbabilityMeasure : Measure E)) -
        (∫ x, φ x ∂(((step τ)^[m + 1] μ₀).toProbabilityMeasure : Measure E))| ≤
        φ.bound₁ * (M * Real.sqrt (t * τ)) := by
      have h1 := abs_integral_sub_le_mul_dist_w2 hφ_lip (U t) ((step τ)^[m + 1] μ₀)
      rw [dist_comm] at h1
      have h2 := hdist_k (m + 1) le_rfl
      rw [hτ_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 φ.nonneg₁)
    have h_sum_diff : |τ * ∑ k ∈ Finset.range (m + 1),
          (f (((k + 1 : ℕ) : ℝ) * τ) -
            ∫ y, ψ y ∂(((step τ)^[k + 1] μ₀).toProbabilityMeasure : Measure E))| ≤
        t * (K : ℝ) * (M * Real.sqrt (t * τ)) := by
      rw [abs_mul, abs_of_pos hτ]
      calc τ * |∑ k ∈ Finset.range (m + 1),
              (f (((k + 1 : ℕ) : ℝ) * τ) -
                ∫ y, ψ y ∂(((step τ)^[k + 1] μ₀).toProbabilityMeasure : Measure E))|
          ≤ τ * ∑ k ∈ Finset.range (m + 1),
              |f (((k + 1 : ℕ) : ℝ) * τ) -
                ∫ y, ψ y ∂(((step τ)^[k + 1] μ₀).toProbabilityMeasure : Measure E)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hτ.le
        _ ≤ τ * ∑ _k ∈ Finset.range (m + 1), (K : ℝ) * (M * Real.sqrt (t * τ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hτ.le
            have hk_le : k + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
            have h1 := abs_integral_sub_le_mul_dist_w2 hpair_lip
              (U (((k + 1 : ℕ) : ℝ) * τ)) ((step τ)^[k + 1] μ₀)
            rw [dist_comm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (hdist_k (k + 1) hk_le) K.2)
        _ = t * (K : ℝ) * (M * Real.sqrt (t * τ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              show τ * (((m + 1 : ℕ) : ℝ) * ((K : ℝ) * (M * Real.sqrt (t * τ)))) =
                (((m + 1 : ℕ) : ℝ) * τ) * (K : ℝ) * (M * Real.sqrt (t * τ)) by ring, hτ_mul]
    have h_tel' : |(∫ x, φ x ∂(((step τ)^[m + 1] μ₀).toProbabilityMeasure : Measure E)) -
        (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
        τ * ∑ k ∈ Finset.range (m + 1),
          ∫ y, ψ y ∂(((step τ)^[k + 1] μ₀).toProbabilityMeasure : Measure E)| ≤
        φ.bound₂ * τ * energy μ₀ := by
      refine htel.trans ?_
      have hVn : 0 ≤ energy ((step τ)^[m + 1] μ₀) := integral_nonneg hnonneg
      have hcoeff : 0 ≤ φ.bound₂ * τ := mul_nonneg φ.nonneg₂ hτ.le
      nlinarith
    have hdecomp :
        (∫ x, φ x ∂((U t).toProbabilityMeasure : Measure E)) -
          (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
          τ * ∑ k ∈ Finset.range (m + 1), f (((k + 1 : ℕ) : ℝ) * τ) =
        ((∫ x, φ x ∂((U t).toProbabilityMeasure : Measure E)) -
          (∫ x, φ x ∂(((step τ)^[m + 1] μ₀).toProbabilityMeasure : Measure E))) +
        (τ * ∑ k ∈ Finset.range (m + 1),
          (f (((k + 1 : ℕ) : ℝ) * τ) -
            ∫ y, ψ y ∂(((step τ)^[k + 1] μ₀).toProbabilityMeasure : Measure E))) +
        ((∫ x, φ x ∂(((step τ)^[m + 1] μ₀).toProbabilityMeasure : Measure E)) -
          (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
          τ * ∑ k ∈ Finset.range (m + 1),
            ∫ y, ψ y ∂(((step τ)^[k + 1] μ₀).toProbabilityMeasure : Measure E)) := by
      rw [Finset.sum_sub_distrib, mul_sub]; ring
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h_end h_sum_diff)) h_tel')
  have hτ_tend : Tendsto (fun m : ℕ ↦ t / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_uniformTimeStep t
  have hsqrt_tend : Tendsto (fun m : ℕ ↦ M * Real.sqrt (t * (t / ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
    have h1 := ((hτ_tend.const_mul t).sqrt).const_mul M
    simpa only [mul_zero, Real.sqrt_zero] using h1
  have hrhs_tend : Tendsto (fun m : ℕ ↦
      φ.bound₁ * (M * Real.sqrt (t * (t / ((m : ℝ) + 1)))) +
        t * (K : ℝ) * (M * Real.sqrt (t * (t / ((m : ℝ) + 1)))) +
        φ.bound₂ * (t / ((m : ℝ) + 1)) * energy μ₀) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((hsqrt_tend.const_mul φ.bound₁).add (hsqrt_tend.const_mul (t * (K : ℝ)))).add
        ((hτ_tend.const_mul φ.bound₂).mul_const (energy μ₀))
  have hlhs_tend : Tendsto (fun m : ℕ ↦
      |(∫ x, φ x ∂((U t).toProbabilityMeasure : Measure E)) -
        (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
        (t / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1),
          f (((k + 1 : ℕ) : ℝ) * (t / ((m : ℝ) + 1)))|)
      atTop
      (𝓝 |(∫ x, φ x ∂((U t).toProbabilityMeasure : Measure E)) -
        (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
        ∫ s in (0 : ℝ)..t, f s|) :=
    (tendsto_const_nhds.add hriem).abs
  have habs_zero : |(∫ x, φ x ∂((U t).toProbabilityMeasure : Measure E)) -
      (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
      ∫ s in (0 : ℝ)..t, f s| ≤ 0 :=
    le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hgrid
  linarith [abs_eq_zero.mp (le_antisymm habs_zero (abs_nonneg _))]

/-- **Full `β = 0` JKO → weak continuity PDE (`IsWeakFokkerPlanck`)**
(`[jordan1998]`, `[ambrosio2008]` Ch. 11).
When `gradV` is bounded and `L`-Lipschitz, `U := minimizingMovementLimit step μ₀` solves the
exact weak continuity equation `d/dt ∫ φ d(U t) = -∫ ⟪∇ φ, ∇ V⟫ d(U t)` on `Ioi 0` for every
`φ : BoundedC2Test E`. Adapted; differs from [ambrosio2008] in formalization scope. -/
@[main_result, cite ambrosio2008
  "Chapter 11 (Potential JKO limit solves weak continuity PDE)" (relation := adapted)]
theorem potential_jko_limit_isWeakContinuity {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hV_cont : Continuous V) (hnonneg : ∀ x, 0 ≤ V x)
    (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x 0 ^ 2))
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x 0 ^ 2))
    (hcvx0 : ConvexOn ℝ univ V)
    {L : ℝ≥0} (hgradV_lip : LipschitzWith L gradV)
    {B : ℝ} (hB_nn : 0 ≤ B) (hgradV_bdd : ∀ x, ‖gradV x‖ ≤ B)
    (μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) :
    let step : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
        WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) :=
      fun τ μ ↦ if hτ : 0 < τ then potentialJKOStep hV_cont hcvx0 hτ μ else μ
    let U := jkoLimitCurve step μ₀
    IsWeakFokkerPlanck (fun t ↦ (U t).toProbabilityMeasure) (fun _ y ↦ -gradV y) 0 (Ioi 0) := by
  intro step U φ t ht
  let E := EuclideanSpace ℝ (Fin d)
  let K : ℝ≥0 := ⟨φ.bound₂ * B + φ.bound₁ * (L : ℝ), by
    have := φ.nonneg₂; have := φ.nonneg₁; positivity⟩
  have hK_lip : LipschitzWith K (fun y : E ↦ inner ℝ (gradient φ y) (gradV y)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hsplit : inner ℝ (gradient φ x) (gradV x) - inner ℝ (gradient φ y) (gradV y) =
        inner ℝ (gradient φ x - gradient φ y) (gradV x) +
        inner ℝ (gradient φ y) (gradV x - gradV y) := by
      rw [inner_sub_left, inner_sub_right]; ring
    have hgrad_lip : ‖gradient φ x - gradient φ y‖ ≤ φ.bound₂ * ‖x - y‖ := by
      have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fderiv ℝ φ) (f' := fderiv ℝ (fderiv ℝ φ)) (C := φ.bound₂)
        (fun z _ ↦ (φ.differentiable_fderiv z).hasFDerivAt.hasFDerivWithinAt)
        (fun z _ ↦ φ.le_bound₂ z) (mem_univ y) (mem_univ x)
      have heq : ‖gradient φ x - gradient φ y‖ = ‖fderiv ℝ φ x - fderiv ℝ φ y‖ := by
        simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
      rwa [heq]
    have hgrad_bdd : ‖gradient φ y‖ ≤ φ.bound₁ := by
      rw [gradient, LinearIsometryEquiv.norm_map]; exact φ.le_bound₁ y
    rw [hsplit]
    calc |inner ℝ (gradient φ x - gradient φ y) (gradV x) +
            inner ℝ (gradient φ y) (gradV x - gradV y)|
        ≤ |inner ℝ (gradient φ x - gradient φ y) (gradV x)| +
          |inner ℝ (gradient φ y) (gradV x - gradV y)| := abs_add_le _ _
      _ ≤ ‖gradient φ x - gradient φ y‖ * ‖gradV x‖ +
          ‖gradient φ y‖ * ‖gradV x - gradV y‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (φ.bound₂ * ‖x - y‖) * B + φ.bound₁ * ((L : ℝ) * ‖x - y‖) := by
          have h1 := mul_le_mul hgrad_lip (hgradV_bdd x) (norm_nonneg _) (by positivity [φ.nonneg₂])
          have h2 := mul_le_mul hgrad_bdd
            (by simpa only [dist_eq_norm] using hgradV_lip.dist_le_mul x y)
            (norm_nonneg _) φ.nonneg₁
          exact add_le_add h1 h2
      _ = (K : ℝ) * ‖x - y‖ := by
          change φ.bound₂ * ‖x - y‖ * B + φ.bound₁ * ((L : ℝ) * ‖x - y‖) =
            (φ.bound₂ * B + φ.bound₁ * (L : ℝ)) * ‖x - y‖
          ring
  have hgradV_lp2 : MemLp gradV 2 (μ₀.toProbabilityMeasure : Measure E) :=
    MemLp.of_bound hgradV_lip.continuous.aestronglyMeasurable B (ae_of_all _ hgradV_bdd)
  have hfp_eq : fpGenerator (fun (_ : ℝ) (y : E) ↦ -gradV y) 0 φ t =
      fun y ↦ -inner ℝ (gradient φ y) (gradV y) := by
    funext y; simp [fpGenerator]
  have hint_fp : Integrable (fpGenerator (fun (_ : ℝ) (y : E) ↦ -gradV y) 0 φ t)
      ((U t).toProbabilityMeasure : Measure E) := by
    rw [hfp_eq]
    refine (integrable_const (φ.bound₁ * B)).mono'
      ((continuous_inner.comp ((continuous_gradient_of_boundedC2Test φ).prodMk
        hgradV_lip.continuous)).neg).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_neg, Real.norm_eq_abs]
    calc |inner ℝ (gradient φ y) (gradV y)|
        ≤ ‖gradient φ y‖ * ‖gradV y‖ := abs_real_inner_le_norm _ _
      _ ≤ φ.bound₁ * B := mul_le_mul
          (by rw [gradient, LinearIsometryEquiv.norm_map]; exact φ.le_bound₁ y)
          (hgradV_bdd y) (norm_nonneg _) φ.nonneg₁
  refine ⟨hint_fp, ?_⟩
  let g : ℝ → ℝ := fun s ↦ -∫ y, inner ℝ (gradient φ y) (gradV y)
    ∂((U s).toProbabilityMeasure : Measure E)
  have h_eq_on : ∀ s ∈ Ioi (0 : ℝ),
      (∫ x, φ x ∂((U s).toProbabilityMeasure : Measure E)) =
      (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) + ∫ r in (0 : ℝ)..s, g r := fun s hs ↦ by
    have hi := potential_jko_limit_integral_continuity hV hV_cont hnonneg C hbound hκ hconv hcvx0
      μ₀ hgradV_lip.continuous.stronglyMeasurable hgradV_lp2 φ hK_lip s hs.le
    rw [show ∫ r in (0 : ℝ)..s, g r =
      -∫ r in (0 : ℝ)..s, ∫ y, inner ℝ (gradient φ y) (gradV y)
        ∂((U r).toProbabilityMeasure : Measure E) from intervalIntegral.integral_neg]
    linarith
  have hS : (wassersteinTwoAnchoredGeodesicSpace (0 : E)).InterpClosed (univ : Set _) :=
    fun _ _ _ _ _ _ _ _ ↦ mem_univ _
  have hφ_κ :=
    potential_strong_geodesic_convex_of_lambda_convex 0 hV_cont hnonneg C hbound hκ hconv
  have hφ0 : (wassersteinTwoAnchoredGeodesicSpace (0 : E)).StrongGeodesicConvexOn univ 0
      (fun μ ↦ ∫ x, V x ∂(μ.toProbabilityMeasure : Measure E)) := by
    intro b y hy z hz r hr hr'
    have hn : 0 ≤ κ / 2 * r * (1 - r) *
        (wassersteinTwoAnchoredGeodesicSpace (0 : E)).dsq y z :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr) (sub_nonneg.mpr hr'))
        ((wassersteinTwoAnchoredGeodesicSpace (0 : E)).dsq_nonneg y z)
    simpa only [zero_div, zero_mul, sub_zero] using
      (hφ_κ b hy hz r hr hr').trans (sub_le_self _ hn)
  have hM := potential_initial_slope_le' 0 hV_cont hnonneg C hbound
    (convex_subgrad_of_hasFDerivAt hV hcvx0)
    hgradV_lip.continuous.stronglyMeasurable hgradV_lp2
  have hstep : ∀ τ > 0, ∀ z,
      IsMinimizingMovementStep (fun μ ↦ ∫ x, V x ∂(μ.toProbabilityMeasure : Measure E))
        univ τ z (step τ z) := fun τ hτ z ↦ by
    rw [show step τ z = potentialJKOStep hV_cont hcvx0 hτ z from dite_eq_left hτ]
    exact IsJKOStep.isMinimizingMovementStep
      (isJKOStep_potentialJKOStep hV_cont hcvx0 hnonneg C hbound hτ z)
  have hU_cont : ContinuousOn U (Ici 0) := by
    let M : ℝ := Real.sqrt (∫ x, ‖gradV x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure E))
    have hL : LipschitzOnWith ⟨M, Real.sqrt_nonneg _⟩ U (Ici 0) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs_m r hr_m ↦ ?_
      change dist (U s) (U r) ≤ M * dist s r
      rw [Real.dist_eq]
      exact jkoLimitCurve_dist_le (wassersteinTwoAnchoredGeodesicSpace_dsq (0 : E))
        hS isClosed_univ hφ0 (mem_univ μ₀) (Real.sqrt_nonneg _) (fun z _ ↦ hM z) hstep hs_m hr_m
    exact hL.continuousOn
  have hg_cont : ContinuousOn g (Ici 0) := by
    refine (Metric.continuousOn_iff.mpr fun s hs ε hε ↦ ?_).neg
    by_cases hK0 : (K : ℝ) = 0
    · refine ⟨1, one_pos, fun r _ _ ↦ ?_⟩
      have hd := abs_integral_sub_le_mul_dist_w2 hK_lip (U r) (U s)
      rw [hK0, zero_mul] at hd
      exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hd) hε
    have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK0)
    obtain ⟨δ, hδ, hδ_U⟩ := Metric.continuousOn_iff.mp hU_cont s hs
      (ε / (K : ℝ)) (div_pos hε hKpos)
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    calc dist (∫ y, inner ℝ (gradient φ y) (gradV y) ∂((U r).toProbabilityMeasure : Measure E))
            (∫ y, inner ℝ (gradient φ y) (gradV y) ∂((U s).toProbabilityMeasure : Measure E))
        ≤ (K : ℝ) * dist (U r) (U s) := by
          simpa [Real.dist_eq] using abs_integral_sub_le_mul_dist_w2 hK_lip (U r) (U s)
      _ < (K : ℝ) * (ε / (K : ℝ)) := mul_lt_mul_of_pos_left (hδ_U r hr hdist) hKpos
      _ = ε := by field_simp [hKpos.ne']
  have hftc : HasDerivAt (fun s ↦ (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E)) +
      ∫ r in (0 : ℝ)..s, g r) (g t) t := by
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume := by
      have hw := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ici t
      rwa [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)] at hw
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono fun _ hr ↦ hr.1).intervalIntegrable_of_Icc ht.le)
      hsm
      (hg_cont.continuousAt (Ici_mem_nhds ht))
    simpa only [zero_add] using h1.const_add (∫ x, φ x ∂(μ₀.toProbabilityMeasure : Measure E))
  have hval_eq : ∫ y, fpGenerator (fun (_ : ℝ) (y : E) ↦ -gradV y) 0 φ t y
      ∂((U t).toProbabilityMeasure : Measure E) = g t := by
    rw [hfp_eq, integral_neg]
  rw [hval_eq]
  exact hftc.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact h_eq_on s hs)

end PotentialJKOContinuumLimit

section EntropicJKOEulerLagrange

/-- Exact derivative of the Jacobian determinant `(d/dε)|_{ε=0} det (1 + ε • A) = trace A`
via elementary Leibniz permutation expansion. -/
theorem hasDerivAt_det_one_add_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (1 + ε • A).det) (Matrix.trace A) 0 := by
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      HasDerivAt (fun ε : ℝ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (1 + ε • A) (σ i) i)
        (if σ = 1 then Matrix.trace A else 0) 0 := fun σ ↦ by
    have hprod : ∀ i : Fin d, HasDerivAt (fun ε : ℝ ↦ (1 + ε • A) (σ i) i) (A (σ i) i) 0 :=
      fun i ↦ by
        have hlin := ((hasDerivAt_id (0 : ℝ)).mul_const (A (σ i) i)).const_add
          ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i)
        refine hlin.congr_deriv (one_mul _) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun ε ↦ ?_)
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq]
    have hfd := HasDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ hprod i)
    have hmul := hfd.const_mul (Equiv.Perm.sign σ : ℝ)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
      simp only [Finset.prod_apply]) |>.congr_deriv ?_
    by_cases hσ : σ = 1
    · subst hσ
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Matrix.trace,
        Matrix.diag, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp1 : ∏ j ∈ Finset.univ.erase i, (1 + (0 : ℝ) • A) j j = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp
      simp only [Equiv.Perm.one_apply, hp1, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim)]
      have hne : ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧ σ i₁ ≠ i₁ ∧ σ i₂ ≠ i₂ := by
        obtain ⟨i₁, hi₁⟩ : ∃ i : Fin d, σ i ≠ i := by
          by_contra h; push Not at h; exact hσ (Equiv.ext h)
        have h2 : σ (σ i₁) ≠ σ i₁ := fun h ↦ hi₁ (σ.injective h)
        exact ⟨i₁, σ i₁, hi₁.symm, hi₁, h2⟩
      obtain ⟨i₁, i₂, hne12, h1, h2⟩ := hne
      have hsum0 : ∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, (1 + (0 : ℝ) • A) (σ j) j) •
          A (σ i) i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hex : ∃ j ∈ Finset.univ.erase i, (1 + (0 : ℝ) • A) (σ j) j = 0 := by
          by_cases hi : i = i₁
          · exact ⟨i₂, Finset.mem_erase.mpr ⟨by rw [hi]; exact hne12.symm, Finset.mem_univ _⟩,
              by simp [h2]⟩
          · exact ⟨i₁, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩,
              by simp [h1]⟩
        obtain ⟨j, hj, h0⟩ := hex
        have hprod0 : ∏ k ∈ Finset.univ.erase i, (1 + (0 : ℝ) • A) (σ k) k = 0 :=
          Finset.prod_eq_zero hj h0
        rw [hprod0, zero_smul]
      rw [hsum0, mul_zero]
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun σ _ ↦ hterm σ)
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv (by simp)
  rw [Matrix.det_apply]
  simp only [Finset.sum_apply, Units.smul_def, zsmul_eq_mul]

/-- Exact derivative `(d/dε)|_{ε=0} log det (1 + ε • A) = trace A`. -/
theorem hasDerivAt_log_det_one_add_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ Real.log (1 + ε • A).det) (Matrix.trace A) 0 := by
  have hd := hasDerivAt_det_one_add_smul A
  have h1 : (1 + (0 : ℝ) • A).det = 1 := by simp
  have hlog : HasDerivAt (fun ε : ℝ ↦ Real.log (1 + ε • A).det)
      (((1 + (0 : ℝ) • A).det)⁻¹ * Matrix.trace A) 0 :=
    (Real.hasDerivAt_log (by rw [h1]; exact one_ne_zero)).comp 0 hd
  simpa only [h1, inv_one, one_mul] using hlog

/-- **Exact discrete Euler–Lagrange equation for entropic JKO minimizers** (`[jordan1998]`,
Theorem 5.1).
For any minimizer `(μ', π)` of the `β`-entropic JKO step (`W₂²/(2τ) + ∫ V + β * Ent`) whose
first variations along smooth compactly supported perturbations `Φ_ε(y) = y + ε • ζ(y)` satisfy
optimality `0 ≤ (1/τ) ∫ ⟪y - x, ζ y⟫ dπ + ∫ ⟪∇V y, ζ y⟫ dμ' - β ∫ div ζ y dμ'` for both `ζ` and
`-ζ`, the exact discrete Fokker–Planck Euler–Lagrange identity holds.
Adapted; differs from [jordan1998] in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Entropic JKO discrete Euler-Lagrange equation)"
  (relation := adapted)]
theorem jko_entropy_euler_lagrange {d : ℕ} {τ β : ℝ} (hτ : 0 < τ)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ' : Measure (EuclideanSpace ℝ (Fin d))}
    {gradV ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {divζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hvar_pos : 0 ≤ τ⁻¹ * (∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) +
      (∫ y, inner ℝ (gradV y) (ζ y) ∂μ') - β * (∫ y, divζ y ∂μ'))
    (hvar_neg : 0 ≤ τ⁻¹ * (∫ p, inner ℝ (p.2 - p.1) (-ζ p.2) ∂π) +
      (∫ y, inner ℝ (gradV y) (-ζ y) ∂μ') - β * (∫ y, -divζ y ∂μ')) :
    (∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) +
      τ * (∫ y, inner ℝ (gradV y) (ζ y) ∂μ') -
      τ * β * (∫ y, divζ y ∂μ') = 0 := by
  have h1 : (∫ p, inner ℝ (p.2 - p.1) (-ζ p.2) ∂π) = -(∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) := by
    simp_rw [inner_neg_right, integral_neg]
  have h2 : (∫ y, inner ℝ (gradV y) (-ζ y) ∂μ') = -(∫ y, inner ℝ (gradV y) (ζ y) ∂μ') := by
    simp_rw [inner_neg_right, integral_neg]
  have h3 : (∫ y, -divζ y ∂μ') = -(∫ y, divζ y ∂μ') := integral_neg _
  rw [h1, h2, h3] at hvar_neg
  have heq : τ⁻¹ * (∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) +
      (∫ y, inner ℝ (gradV y) (ζ y) ∂μ') - β * (∫ y, divζ y ∂μ') = 0 := by linarith
  have hmul := congrArg (fun r : ℝ ↦ τ * r) heq
  simp only [mul_zero, mul_sub, mul_add, mul_inv_cancel_left₀ hτ.ne', ← mul_assoc] at hmul
  exact hmul

/-- **Discrete weak Fokker–Planck estimate for entropic JKO steps (`[jordan1998]`, Theorem 5.1).**
Choosing `ζ = ∇φ` (`div ζ = Δφ`) in `jko_entropy_euler_lagrange` and applying
`boundedC2Test_taylor_rem_le` yields the exact `O(W₂²)` weak Fokker–Planck estimate:
`|(∫ φ dμ') - (∫ φ dμ) + τ * (∫ ⟪∇φ, ∇V⟫ dμ' - β * ∫ Δφ dμ')| ≤ (φ.bound₂ / 2) * ∫ ‖y - x‖² dπ`.
Adapted; differs from [jordan1998] in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Discrete weak Fokker-Planck estimate)"
  (relation := adapted)]
theorem jko_entropy_discrete_fokker_planck {d : ℕ} {τ β : ℝ}
    {μ μ' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π (μ : Measure _) (μ' : Measure _))
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hel : (∫ p, inner ℝ (p.2 - p.1) (gradient φ p.2) ∂π) +
      τ * (∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure _)) -
      τ * β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ' : Measure _)) = 0)
    (hsq_int : Integrable (fun p ↦ ‖p.2 - p.1‖ ^ 2) π)
    (hinner_int : Integrable (fun p ↦ inner ℝ (p.2 - p.1) (gradient φ p.2)) π) :
    |(∫ y, φ y ∂(μ' : Measure _)) - (∫ x, φ x ∂(μ : Measure _)) +
      τ * ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure _)) -
        β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ' : Measure _)))| ≤
      (φ.bound₂ / 2) * ∫ p, ‖p.2 - p.1‖ ^ 2 ∂π := by
  let E := EuclideanSpace ℝ (Fin d)
  have hprob : IsProbabilityMeasure π := ⟨by
    have hu := congrArg (fun m : Measure E ↦ m univ) hπ.map_fst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hu
    exact hu.trans measure_univ⟩
  have hφ1 : Integrable (fun p : E × E ↦ φ p.1) π :=
    (integrable_map_measure φ.continuous.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hπ.map_fst ▸ φ.integrable_of_finiteMeasure _)
  have hφ2 : Integrable (fun p : E × E ↦ φ p.2) π :=
    (integrable_map_measure φ.continuous.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (hπ.map_snd ▸ φ.integrable_of_finiteMeasure _)
  have hinner_comm_int : Integrable (fun p : E × E ↦ inner ℝ (gradient φ p.2) (p.2 - p.1)) π :=
    hinner_int.congr (ae_of_all _ fun p ↦ real_inner_comm (gradient φ p.2) (p.2 - p.1))
  have hm1 : ∫ x, φ x ∂(μ : Measure E) = ∫ p, φ p.1 ∂π := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable]
  have hm2 : ∫ y, φ y ∂(μ' : Measure E) = ∫ p, φ p.2 ∂π := by
    rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable]
  have hsub_eq : τ * ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure E)) -
      β * (∫ y, Δ (φ : E → ℝ) y ∂(μ' : Measure E))) =
      -(∫ p, inner ℝ (p.2 - p.1) (gradient φ p.2) ∂π) := by linarith
  have hcomm_eq : ∫ p : E × E, inner ℝ (p.2 - p.1) (gradient φ p.2) ∂π =
      ∫ p : E × E, inner ℝ (gradient φ p.2) (p.2 - p.1) ∂π :=
    integral_congr_ae (ae_of_all _ fun p ↦ real_inner_comm (gradient φ p.2) (p.2 - p.1))
  have hlhs : (∫ y, φ y ∂(μ' : Measure E)) - (∫ x, φ x ∂(μ : Measure E)) +
      τ * ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure E)) -
        β * (∫ y, Δ (φ : E → ℝ) y ∂(μ' : Measure E))) =
      ∫ p, (φ p.2 - φ p.1 - inner ℝ (gradient φ p.2) (p.2 - p.1)) ∂π := by
    rw [hm1, hm2, hsub_eq, hcomm_eq, ← sub_eq_add_neg,
      ← integral_sub hφ2 hφ1]
    exact (integral_sub (hφ2.sub hφ1) hinner_comm_int).symm
  rw [hlhs]
  calc |∫ p, (φ p.2 - φ p.1 - inner ℝ (gradient φ p.2) (p.2 - p.1)) ∂π|
      ≤ ∫ p, |φ p.2 - φ p.1 - inner ℝ (gradient φ p.2) (p.2 - p.1)| ∂π := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun p : E × E ↦ φ p.2 - φ p.1 - inner ℝ (gradient φ p.2) (p.2 - p.1))
    _ ≤ ∫ p, (φ.bound₂ / 2) * ‖p.2 - p.1‖ ^ 2 ∂π := by
        refine integral_mono ((hφ2.sub hφ1).sub hinner_comm_int).abs
          (hsq_int.const_mul _) fun p ↦ ?_
        have htay := boundedC2Test_taylor_rem_le φ p.1 p.2
        have heq : |φ p.2 - φ p.1 - inner ℝ (gradient φ p.2) (p.2 - p.1)| =
            |φ p.1 - φ p.2 - inner ℝ (gradient φ p.2) (p.1 - p.2)| := by
          have hsign : inner ℝ (gradient φ p.2) (p.2 - p.1) =
              -inner ℝ (gradient φ p.2) (p.1 - p.2) := by
            rw [← inner_neg_right, neg_sub]
          rw [← abs_neg, show -(φ p.2 - φ p.1 - inner ℝ (gradient φ p.2) (p.2 - p.1)) =
            φ p.1 - φ p.2 + inner ℝ (gradient φ p.2) (p.2 - p.1) by ring,
            hsign, ← sub_eq_add_neg]
        rw [heq, norm_sub_rev]
        exact htay
    _ = (φ.bound₂ / 2) * ∫ p, ‖p.2 - p.1‖ ^ 2 ∂π := integral_const_mul _ _

end EntropicJKOEulerLagrange

end OptimizationDynamics.JKOFokkerPlanckContinuum
