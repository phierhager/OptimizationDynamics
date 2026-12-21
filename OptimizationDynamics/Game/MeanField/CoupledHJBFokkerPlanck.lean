/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.MultidimFokkerPlanck
public import OptimizationDynamics.Game.MeanField.VariationalMFG
public import OptimizationDynamics.Game.MeanField.HilbertLions
public import OptimizationDynamics.OptimalControl.MeanFieldLinearQuadratic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import OptimizationDynamics.Meta.Provenance

/-!
# Multidimensional coupled HJB–Fokker–Planck systems (`20.11`)

Advances Section 20 entry `20.11` from real 1D zero-diffusion LQ to general multidimensional
(`EuclideanSpace ℝ (Fin d)`) and nonzero-diffusion (`ν ≥ 0`, including `ν > 0`) coupled
Hamilton–Jacobi–Bellman and Fokker–Planck systems:

1. **General viscous coupled HJB–Fokker–Planck predicate (`IsCoupledHJBFokkerPlanck`)**,
   time-dependent `BoundedC2Test` integration-by-parts (`hasDerivAt_integral_timeBoundedC2Test`),
   and **Lasry–Lions uniqueness** (`coupled_hjb_fp_uniqueness`, `[lasry2007]`) via exact
   cancellation of the `ν Δ` diffusion operator in the weak duality pairing (`VariationalMFG`).
2. **Constructive multidimensional viscous LQ coupled HJB–Fokker–Planck existence
   (`multidim_viscous_lq_mfg_exists`, `[huang2006]`)**: for any dimension `d`, diffusivity `ν ≥ 0`,
   terminal weight `c ≥ 0`, horizon `T ≥ 0`, and initial `P₂` law `μ₀`, constructs the exact
   viscous value `u(t, x)`, feedback `-∇ u(t, x)`, and Gaussian convolution population `m(t)`
   solving both backward viscous HJB and forward weak Fokker–Planck PDEs, together with exact
   cost attainment and Eulerian verification against competing weak Fokker–Planck drift flows.
3. **Nonlinear bounded-coupling viscous HJB via multidimensional Cole–Hopf
   (`cole_hopf_nonlinear_viscous_hjb`, `[evans2010]`)**: constructs exact solutions of the
   `d`-dimensional viscous quadratic-Hamiltonian HJB PDE for arbitrary bounded `C²` terminal
   couplings `g : BoundedC2Test E` when `ν > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Laplacian BoundedContinuousFunction RealInnerProductSpace
open OptimizationDynamics.LasryLionsMonotonicity OptimizationDynamics.VariationalMFG
  OptimizationDynamics.HilbertLions

namespace OptimizationDynamics.CoupledHJBFokkerPlanck

section TimeDependentTestAndDuality

/-- A time-indexed family of bounded `C²` test functions `Φ : ℝ → BoundedC2Test E` together with
a continuous bounded time derivative `dtFun : ℝ → E → ℝ` satisfying uniform equicontinuity in `x`
for the slope limit along probability measures. -/
structure TimeBoundedC2Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Spatial bounded `C²` test function at each time `t`. -/
  slice : ℝ → BoundedC2Test E
  /-- Pointwise time derivative `∂_t (slice t x)`. -/
  dtFun : ℝ → E → ℝ
  /-- `HasDerivAt` in `t` at every spatial point `x`. -/
  hasDerivAt_t : ∀ t x, HasDerivAt (fun s ↦ slice s x) (dtFun t x) t
  /-- Spatial continuity of `dtFun t`. -/
  continuous_dtFun : ∀ t, Continuous (dtFun t)
  /-- Uniform bound on `|dtFun t x|`. -/
  dtBound : ℝ → ℝ
  /-- Nonnegativity of `dtBound t`. -/
  nonneg_dtBound : ∀ t, 0 ≤ dtBound t
  /-- Pointwise domination of `|dtFun t x|`. -/
  le_dtBound : ∀ t x, |dtFun t x| ≤ dtBound t
  /-- Uniform-in-`x` continuity of `s ↦ dtFun s x` at each `t`. -/
  dtFun_equicont : ∀ t ε, 0 < ε → ∃ δ > 0, ∀ s, |s - t| < δ → ∀ x, |dtFun s x - dtFun t x| < ε

private lemma continuousOn_integral_timeBoundedC2Test {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hm_cont : ContinuousOn μ (Icc a b))
    (Φ : TimeBoundedC2Test (EuclideanSpace ℝ (Fin d))) :
    ContinuousOn (fun s ↦ ∫ x, Φ.slice s x ∂(μ s : Measure (EuclideanSpace ℝ (Fin d))))
      (Icc a b) := by
  let E := EuclideanSpace ℝ (Fin d)
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, h_eq0⟩ := Φ.dtFun_equicont t₀ 1 one_pos
  let B : ℝ := Φ.dtBound t₀ + 1
  have hB : 0 < B := by linarith [Φ.nonneg_dtBound t₀]
  let bcf₀ : BoundedContinuousFunction E ℝ :=
    ⟨⟨Φ.slice t₀, (Φ.slice t₀).continuous⟩, ⟨2 * (Φ.slice t₀).bound₀ + 1, fun x y ↦ by
      have hx := (Φ.slice t₀).le_bound₀ x
      have hy := (Φ.slice t₀).le_bound₀ y
      have hnn := (Φ.slice t₀).nonneg₀
      calc dist (Φ.slice t₀ x) (Φ.slice t₀ y) = |Φ.slice t₀ x - Φ.slice t₀ y| := Real.dist_eq _ _
        _ ≤ |Φ.slice t₀ x| + |Φ.slice t₀ y| := abs_sub _ _
        _ ≤ 2 * (Φ.slice t₀).bound₀ + 1 := by linarith⟩⟩
  have hμ_cont : ContinuousWithinAt
      (fun s ↦ ∫ x, Φ.slice t₀ x ∂(μ s : Measure E)) (Icc a b) t₀ :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      bcf₀).continuousAt.comp_continuousWithinAt (hm_cont t₀ ht₀)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 hμ_cont (ε / 2) (half_pos hε)
  let δ₂ : ℝ := ε / (4 * B)
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun s hs_mem hs_dist ↦ ?_⟩
  have hs0 : |s - t₀| < δ₀ := by
    rw [Real.dist_eq] at hs_dist; exact hs_dist.trans_le (min_le_left _ _)
  have hs1 : dist s t₀ < δ₁ :=
    hs_dist.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs2 : |s - t₀| < δ₂ := by
    rw [Real.dist_eq] at hs_dist
    exact hs_dist.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have h_pt : ∀ x : E, |Φ.slice s x - Φ.slice t₀ x| ≤ |s - t₀| * B := by
    intro x
    rcases lt_trichotomy t₀ s with hts | rfl | hst
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ.slice r x)
        (Φ.dtFun · x) hts
        (fun r _ ↦ (Φ.hasDerivAt_t r x).continuousAt.continuousWithinAt)
        (fun r _ ↦ Φ.hasDerivAt_t r x)
      have hξ_d : |ξ - t₀| < δ₀ := by
        rw [abs_of_pos (sub_pos.mpr hξ.1)]
        exact (sub_lt_sub_right hξ.2 t₀).trans (by rwa [abs_of_pos (sub_pos.mpr hts)] at hs0)
      have hξ_b : |Φ.dtFun ξ x| ≤ B := by
        have h1 := h_eq0 ξ hξ_d x
        have h2 := Φ.le_dtBound t₀ x
        exact abs_le.2 ⟨by linarith [(abs_lt.1 h1).1, (abs_le.1 h2).1],
          by linarith [(abs_lt.1 h1).2, (abs_le.1 h2).2]⟩
      have h_sub : Φ.slice s x - Φ.slice t₀ x = Φ.dtFun ξ x * (s - t₀) := by
        have hne : s - t₀ ≠ 0 := (sub_pos.mpr hts).ne'
        calc Φ.slice s x - Φ.slice t₀ x = ((Φ.slice s x - Φ.slice t₀ x) / (s - t₀)) * (s - t₀) := by
              field_simp [hne]
          _ = Φ.dtFun ξ x * (s - t₀) := by rw [← hξ_eq]
      rw [h_sub, abs_mul, mul_comm |Φ.dtFun ξ x| |s - t₀|]
      exact mul_le_mul_of_nonneg_left hξ_b (abs_nonneg _)
    · simp
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ.slice r x)
        (Φ.dtFun · x) hst
        (fun r _ ↦ (Φ.hasDerivAt_t r x).continuousAt.continuousWithinAt)
        (fun r _ ↦ Φ.hasDerivAt_t r x)
      have hξ_d : |ξ - t₀| < δ₀ := by
        rw [abs_of_neg (sub_neg.mpr hξ.2)]
        have hlt : t₀ - ξ < t₀ - s := sub_lt_sub_left hξ.1 t₀
        rw [abs_of_neg (sub_neg.mpr hst)] at hs0
        linarith
      have hξ_b : |Φ.dtFun ξ x| ≤ B := by
        have h1 := h_eq0 ξ hξ_d x
        have h2 := Φ.le_dtBound t₀ x
        exact abs_le.2 ⟨by linarith [(abs_lt.1 h1).1, (abs_le.1 h2).1],
          by linarith [(abs_lt.1 h1).2, (abs_le.1 h2).2]⟩
      have h_sub : Φ.slice s x - Φ.slice t₀ x = -Φ.dtFun ξ x * (t₀ - s) := by
        have hne : t₀ - s ≠ 0 := (sub_pos.mpr hst).ne'
        calc Φ.slice s x - Φ.slice t₀ x
            = -((Φ.slice t₀ x - Φ.slice s x) / (t₀ - s)) * (t₀ - s) := by
              field_simp [hne]; ring
          _ = -Φ.dtFun ξ x * (t₀ - s) := by rw [← hξ_eq]
      rw [h_sub, abs_mul, abs_neg, abs_sub_comm t₀ s, mul_comm |Φ.dtFun ξ x| |s - t₀|]
      exact mul_le_mul_of_nonneg_left hξ_b (abs_nonneg _)
  have hint_s : Integrable (fun x ↦ Φ.slice s x) (μ s : Measure E) :=
    (Φ.slice s).integrable_of_finiteMeasure (μ s : Measure E)
  have hint_t₀ : Integrable (fun x ↦ Φ.slice t₀ x) (μ s : Measure E) :=
    (Φ.slice t₀).integrable_of_finiteMeasure (μ s : Measure E)
  have hdiff_s : |∫ x, Φ.slice s x ∂(μ s : Measure E) - ∫ x, Φ.slice t₀ x ∂(μ s : Measure E)| ≤
      ε / 4 := by
    rw [← integral_sub hint_s hint_t₀, ← Real.norm_eq_abs]
    have hbd : ∀ x, ‖Φ.slice s x - Φ.slice t₀ x‖ ≤ |s - t₀| * B := fun x ↦ by
      rw [Real.norm_eq_abs]; exact h_pt x
    have hn := norm_integral_le_of_norm_le_const (μ := (μ s : Measure E))
      (f := fun x ↦ Φ.slice s x - Φ.slice t₀ x) (ae_of_all _ hbd)
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hn
    have hmul : |s - t₀| * B ≤ (ε / (4 * B)) * B :=
      mul_le_mul_of_nonneg_right hs2.le hB.le
    have hBne : B ≠ 0 := hB.ne'
    have heq : (ε / (4 * B)) * B = ε / 4 := by field_simp [hBne]
    exact hn.trans (hmul.trans_eq heq)
  have h1' : |∫ x, Φ.slice t₀ x ∂(μ s : Measure E) - ∫ x, Φ.slice t₀ x ∂(μ t₀ : Measure E)| <
      ε / 2 := by
    simpa [Real.dist_eq] using h1 hs_mem hs1
  rw [Real.dist_eq]
  calc |∫ x, Φ.slice s x ∂(μ s : Measure E) - ∫ x, Φ.slice t₀ x ∂(μ t₀ : Measure E)|
      ≤ |∫ x, Φ.slice s x ∂(μ s : Measure E) - ∫ x, Φ.slice t₀ x ∂(μ s : Measure E)| +
          |∫ x, Φ.slice t₀ x ∂(μ s : Measure E) - ∫ x, Φ.slice t₀ x ∂(μ t₀ : Measure E)| :=
        abs_sub_le _ _ _
    _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hdiff_s h1'
    _ < ε := by linarith

/-- Product rule for `t ↦ ∫ Φ(t, x) dμ_t(x)` along any weakly continuous weak Fokker–Planck
solution `IsWeakFokkerPlanck μ v ν I`. -/
theorem hasDerivAt_integral_timeBoundedC2Test {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ} {I : Set ℝ} (hfp : IsWeakFokkerPlanck μ v ν I)
    (Φ : TimeBoundedC2Test (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ∈ I)
    (hm_cont : ContinuousAt μ t) :
    HasDerivAt (fun s ↦ ∫ x, Φ.slice s x ∂(μ s : Measure (EuclideanSpace ℝ (Fin d))))
      ((∫ x, Φ.dtFun t x ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))) +
        ∫ x, fpGenerator v ν (Φ.slice t) t x ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))) t := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ → ℝ := fun s ↦ ∫ x, Φ.slice s x ∂(μ s : Measure E)
  let g : ℝ → ℝ := fun s ↦ ∫ x, Φ.slice t x ∂(μ s : Measure E)
  let L₁ : ℝ := ∫ x, Φ.dtFun t x ∂(μ t : Measure E)
  let L₂ : ℝ := ∫ x, fpGenerator v ν (Φ.slice t) t x ∂(μ t : Measure E)
  have hg : HasDerivAt g L₂ t := (hfp (Φ.slice t) t ht).2
  have hdt_int : ∀ s : ℝ, Integrable (Φ.dtFun t) (μ s : Measure E) := fun s ↦
    (integrable_const (Φ.dtBound t)).mono' (Φ.continuous_dtFun t).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Φ.le_dtBound t x)
  have hg_cont : ContinuousAt (fun s ↦ ∫ x, Φ.dtFun t x ∂(μ s : Measure E)) t := by
    let M : ℝ := Φ.dtBound t
    let bcf : BoundedContinuousFunction E ℝ :=
      ⟨⟨Φ.dtFun t, Φ.continuous_dtFun t⟩, ⟨2 * M + 1, fun x y ↦ by
        have hx : |Φ.dtFun t x| ≤ M := Φ.le_dtBound t x
        have hy : |Φ.dtFun t y| ≤ M := Φ.le_dtBound t y
        have hM : 0 ≤ M := Φ.nonneg_dtBound t
        calc dist (Φ.dtFun t x) (Φ.dtFun t y) = |Φ.dtFun t x - Φ.dtFun t y| := Real.dist_eq _ _
          _ ≤ |Φ.dtFun t x| + |Φ.dtFun t y| := abs_sub _ _
          _ ≤ 2 * M + 1 := by linarith⟩⟩
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf).continuousAt.comp
      hm_cont
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hg_cont (ε / 3) hε3
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hg)
    (ε / 3) hε3
  obtain ⟨δ₃, hδ₃, h3⟩ := Φ.dtFun_equicont t (ε / 3) hε3
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun s hs_ne hs_dist ↦ ?_⟩
  rw [Real.dist_eq] at hs_dist
  have hs1 : dist s t < δ₁ := lt_of_lt_of_le hs_dist (min_le_left _ _)
  have hs2 : dist s t < δ₂ := lt_of_lt_of_le hs_dist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs3 : dist s t < δ₃ :=
    lt_of_lt_of_le hs_dist (le_trans (min_le_right _ _) (min_le_right _ _))
  have h1' : |(∫ x, Φ.dtFun t x ∂(μ s : Measure E)) - L₁| < ε / 3 := by
    simpa [Real.dist_eq] using h1 hs1
  have h2' : |slope g t s - L₂| < ε / 3 := by
    simpa [Real.dist_eq] using h2 hs_ne hs2
  have hint_s : Integrable (fun x ↦ Φ.slice s x) (μ s : Measure E) :=
    (Φ.slice s).integrable_of_finiteMeasure (μ s : Measure E)
  have hint_t : Integrable (fun x ↦ Φ.slice t x) (μ s : Measure E) :=
    (Φ.slice t).integrable_of_finiteMeasure (μ s : Measure E)
  have h_slope_split : slope F t s - (L₁ + L₂) =
      (∫ x, ((s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) - Φ.dtFun t x) ∂(μ s : Measure E)) +
        ((∫ x, Φ.dtFun t x ∂(μ s : Measure E)) - L₁) +
        (slope g t s - L₂) := by
    have h_diff_int : Integrable (fun x ↦ (s - t)⁻¹ * (Φ.slice s x - Φ.slice t x))
        (μ s : Measure E) := (hint_s.sub hint_t).const_mul (s - t)⁻¹
    rw [integral_sub h_diff_int (hdt_int s), integral_const_mul, integral_sub hint_s hint_t]
    simp only [slope_def_field, F, g]
    ring
  have h_mvt_pt : ∀ x : E, |(s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) - Φ.dtFun t x| ≤ ε / 3 := by
    intro x
    rcases lt_trichotomy t s with hts | rfl | hst
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ.slice r x)
        (Φ.dtFun · x) hts
        (fun r _ ↦ (Φ.hasDerivAt_t r x).continuousAt.continuousWithinAt)
        (fun r _ ↦ Φ.hasDerivAt_t r x)
      have hξ_dist : |ξ - t| < δ₃ := by
        have hlt : |ξ - t| < |s - t| := by
          rw [abs_of_pos (sub_pos.mpr hξ_mem.1), abs_of_pos (sub_pos.mpr hts)]
          exact sub_lt_sub_right hξ_mem.2 t
        exact hlt.trans (by simpa [Real.dist_eq] using hs3)
      have hslope : (s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) = Φ.dtFun ξ x := by
        rw [← div_eq_inv_mul, eq_comm]; exact hξ_eq
      rw [hslope]
      exact (h3 ξ hξ_dist x).le
    · exact False.elim (hs_ne rfl)
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ.slice r x)
        (Φ.dtFun · x) hst
        (fun r _ ↦ (Φ.hasDerivAt_t r x).continuousAt.continuousWithinAt)
        (fun r _ ↦ Φ.hasDerivAt_t r x)
      have hξ_dist : |ξ - t| < δ₃ := by
        have hlt : |ξ - t| < |s - t| := by
          rw [abs_of_neg (sub_neg.mpr hξ_mem.2), abs_of_neg (sub_neg.mpr hst)]
          linarith [hξ_mem.1]
        exact hlt.trans (by simpa [Real.dist_eq] using hs3)
      have hslope : (s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) = Φ.dtFun ξ x := by
        calc (s - t)⁻¹ * (Φ.slice s x - Φ.slice t x)
            = (Φ.slice t x - Φ.slice s x) / (t - s) := by
              rw [← div_eq_inv_mul, ← neg_div_neg_eq, neg_sub, neg_sub]
          _ = Φ.dtFun ξ x := hξ_eq.symm
      rw [hslope]
      exact (h3 ξ hξ_dist x).le
  have h0' : |∫ x, ((s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) - Φ.dtFun t x)
      ∂(μ s : Measure E)| ≤ ε / 3 := by
    rw [← Real.norm_eq_abs]
    have hnorm := norm_integral_le_of_norm_le_const (μ := (μ s : Measure E))
      (f := fun x ↦ (s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) - Φ.dtFun t x)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h_mvt_pt x)
    simpa [Measure.real, measure_univ] using hnorm
  rw [Real.dist_eq, h_slope_split]
  calc |(∫ x, ((s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) - Φ.dtFun t x) ∂(μ s : Measure E)) +
        ((∫ x, Φ.dtFun t x ∂(μ s : Measure E)) - L₁) + (slope g t s - L₂)|
      ≤ |(∫ x, ((s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) - Φ.dtFun t x) ∂(μ s : Measure E)) +
          ((∫ x, Φ.dtFun t x ∂(μ s : Measure E)) - L₁)| + |slope g t s - L₂| := abs_add_le _ _
    _ ≤ (|∫ x, ((s - t)⁻¹ * (Φ.slice s x - Φ.slice t x) - Φ.dtFun t x) ∂(μ s : Measure E)| +
          |(∫ x, Φ.dtFun t x ∂(μ s : Measure E)) - L₁|) + |slope g t s - L₂| := by
        gcongr; exact abs_add_le _ _
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-- Coupled multidimensional viscous (`ν ≥ 0`) Hamilton–Jacobi–Bellman and weak Fokker–Planck
mean-field game system on `E := EuclideanSpace ℝ (Fin d)` over `[0, T]`. -/
structure IsCoupledHJBFokkerPlanck {d : ℕ} (T ν : ℝ)
    (Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Initial distribution condition `m 0 = μ₀`. -/
  init : m 0 = μ₀
  /-- Weak continuity of the population flow `m` on `[0, T]`. -/
  continuous_m : ContinuousOn m (Icc 0 T)
  /-- Spatial `C²` regularity of the value function `u t`. -/
  u_contDiff : ∀ t, ContDiff ℝ 2 (u t)
  /-- Terminal HJB value condition `u(T, x) = G(m(T), x)`. -/
  terminal : ∀ x, u T x = G (m T) x
  /-- Backward viscous HJB PDE on `Ioc 0 T`:
  `∂_t u(t, x) - Ham t x (∇ u t x) + ν Δ (u t) x + F t (m t) x = 0`. -/
  hjb : ∀ t ∈ Ioc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    HasDerivAt (fun s ↦ u s x)
      (Ham t x (gradient (u t) x) - ν * Δ (u t) x - F t (m t) x) t
  /-- Forward weak Fokker–Planck PDE `IsWeakFokkerPlanck m (-gradHam(∇ u)) ν (Ioc 0 T)`. -/
  fp : IsWeakFokkerPlanck m (fun t x ↦ -gradHam t x (gradient (u t) x)) ν (Ioc 0 T)

/-- **Lasry–Lions uniqueness for multidimensional viscous coupled HJB–FP systems (`20.11`).**
Given any two coupled viscous (`ν ≥ 0`) solutions `(u₁, m₁)` and `(u₂, m₂)` of
`IsCoupledHJBFokkerPlanck` on `EuclideanSpace ℝ (Fin d)` whose value difference `u₁ - u₂` admits a
`TimeBoundedC2Test` representation, if `F` and `G` are strictly Lasry–Lions monotone on `𝒟` and
`Ham` is strictly convex in `p`, then:
1. the two population flows coincide at every time `t ∈ [0, T]` (`m₁ t = m₂ t`);
2. the optimal feedback gradients coincide almost everywhere (`∇ u₁ t x = ∇ u₂ t x`).
Extends `[lasry2007]` to multidimensional viscous (`ν ≥ 0`) weak Fokker–Planck solutions via exact
cancellation of `ν Δ (u₁ - u₂)` in the weak duality pairing. -/
@[main_result, cite lasry2007 "Lasry-Lions uniqueness for multidimensional viscous HJB-FP systems"
  (relation := generalizes)]
theorem coupled_hjb_fp_uniqueness {d : ℕ} {T ν : ℝ} (hT : 0 < T)
    {𝒟 : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))}
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {G : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m₁ m₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsCoupledHJBFokkerPlanck T ν Ham gradHam F G μ₀ u₁ m₁)
    (h₂ : IsCoupledHJBFokkerPlanck T ν Ham gradHam F G μ₀ u₂ m₂)
    (hm₁_mem : ∀ t ∈ Icc 0 T, m₁ t ∈ 𝒟)
    (hm₂_mem : ∀ t ∈ Icc 0 T, m₂ t ∈ 𝒟)
    (Φ : TimeBoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hΦ : ∀ t x, Φ.slice t x = u₁ t x - u₂ t x)
    (hm_cont_ioo : ∀ t ∈ Ioc 0 T, ContinuousAt m₁ t ∧ ContinuousAt m₂ t)
    (hG_strict : IsStrictLasryLionsMonotone G 𝒟)
    (hF_strict : ∀ t ∈ Ioc 0 T, IsStrictLasryLionsMonotone (F t) 𝒟)
    (hHam_strict : ∀ t ∈ Ioc 0 T, ∀ x p q, p ≠ q → 0 < bregmanHam Ham gradHam t x p q)
    (hi_G1 : Integrable (G (m₁ T)) (m₁ T : Measure _) ∧
      Integrable (G (m₁ T)) (m₂ T : Measure _))
    (hi_G2 : Integrable (G (m₂ T)) (m₁ T : Measure _) ∧
      Integrable (G (m₂ T)) (m₂ T : Measure _))
    (hi_H1 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦ Ham t x (gradient (u₁ t) x)) (m₁ t : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (u₁ t) x)) (m₂ t : Measure _))
    (hi_H2 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦ Ham t x (gradient (u₂ t) x)) (m₁ t : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (u₂ t) x)) (m₂ t : Measure _))
    (hi_F1 : ∀ t ∈ Ioc 0 T, Integrable (F t (m₁ t)) (m₁ t : Measure _) ∧
      Integrable (F t (m₁ t)) (m₂ t : Measure _))
    (hi_F2 : ∀ t ∈ Ioc 0 T, Integrable (F t (m₂ t)) (m₁ t : Measure _) ∧
      Integrable (F t (m₂ t)) (m₂ t : Measure _))
    (hi_g1 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (u₁ t) x)) (gradient (u₁ t) x - gradient (u₂ t) x))
      (m₁ t : Measure _))
    (hi_g2 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (u₂ t) x)) (gradient (u₁ t) x - gradient (u₂ t) x))
      (m₂ t : Measure _))
    (hi_diff : IntervalIntegrable (fun t ↦
      (∫ x, Φ.dtFun t x ∂(m₁ t : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (u₁ s) x)) ν (Φ.slice t) t x
          ∂(m₁ t : Measure _)) -
      (∫ x, Φ.dtFun t x ∂(m₂ t : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (u₂ s) x)) ν (Φ.slice t) t x
          ∂(m₂ t : Measure _))) volume 0 T)
    (hi_breg_t : IntegrableOn (fun t ↦
      llPairing (F t) (m₁ t) (m₂ t) +
        (∫ x, bregmanHam Ham gradHam t x (gradient (u₁ t) x) (gradient (u₂ t) x)
          ∂(m₁ t : Measure _)) +
        (∫ x, bregmanHam Ham gradHam t x (gradient (u₂ t) x) (gradient (u₁ t) x)
          ∂(m₂ t : Measure _))) (Ioc 0 T)) :
    (∀ t ∈ Icc 0 T, m₁ t = m₂ t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        (∀ᵐ x ∂(m₁ t : Measure _), gradient (u₁ t) x = gradient (u₂ t) x) ∧
        (∀ᵐ x ∂(m₂ t : Measure _), gradient (u₁ t) x = gradient (u₂ t) x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let p₁ : ℝ → E → E := fun t x ↦ gradient (u₁ t) x
  let p₂ : ℝ → E → E := fun t x ↦ gradient (u₂ t) x
  have hΦ_eq : ∀ t, (Φ.slice t : E → ℝ) = fun x ↦ u₁ t x - u₂ t x := fun t ↦ funext (hΦ t)
  have hΦ_dt : ∀ t ∈ Ioc 0 T, ∀ x : E,
      Φ.dtFun t x = (Ham t x (p₁ t x) - ν * Δ (u₁ t) x - F t (m₁ t) x) -
        (Ham t x (p₂ t x) - ν * Δ (u₂ t) x - F t (m₂ t) x) := fun t ht x ↦ by
    have hL : HasDerivAt (fun s ↦ u₁ s x - u₂ s x) (Φ.dtFun t x) t := by
      have heq : (fun s ↦ u₁ s x - u₂ s x) = fun s ↦ Φ.slice s x := funext fun s ↦ (hΦ s x).symm
      rw [heq]; exact Φ.hasDerivAt_t t x
    exact hL.unique ((h₁.hjb t ht x).sub (h₂.hjb t ht x))
  have hΦ_grad : ∀ t x, gradient (Φ.slice t : E → ℝ) x = p₁ t x - p₂ t x := fun t x ↦ by
    have hfd : fderiv ℝ (fun y ↦ u₁ t y - u₂ t y) x = fderiv ℝ (u₁ t) x - fderiv ℝ (u₂ t) x :=
      fderiv_sub ((h₁.u_contDiff t).differentiable (by decide) x)
        ((h₂.u_contDiff t).differentiable (by decide) x)
    rw [hΦ_eq t, gradient, hfd, map_sub]
    rfl
  have hΦ_lap : ∀ t x, Δ (Φ.slice t : E → ℝ) x = Δ (u₁ t) x - Δ (u₂ t) x := fun t x ↦ by
    rw [hΦ_eq t, laplacian_eq_sum_fderiv_two, laplacian_eq_sum_fderiv_two,
      laplacian_eq_sum_fderiv_two]
    have h1 := ((h₁.u_contDiff t).fderiv_right (m := 1) (by decide)).differentiable (by decide) x
    have h2 := ((h₂.u_contDiff t).fderiv_right (m := 1) (by decide)).differentiable (by decide) x
    have hfd : fderiv ℝ (fun y ↦ u₁ t y - u₂ t y) = fun y ↦ fderiv ℝ (u₁ t) y - fderiv ℝ (u₂ t) y :=
      funext fun y ↦ fderiv_sub ((h₁.u_contDiff t).differentiable (by decide) y)
        ((h₂.u_contDiff t).differentiable (by decide) y)
    have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ u₁ t y - u₂ t y)) x =
        fderiv ℝ (fderiv ℝ (u₁ t)) x - fderiv ℝ (fderiv ℝ (u₂ t)) x := by
      rw [hfd]
      exact fderiv_sub h1 h2
    simp only [hfd2, sub_apply, Finset.sum_sub_distrib]
  let ψ : ℝ → ℝ := fun t ↦
    (∫ x, Φ.slice t x ∂(m₁ t : Measure E)) - ∫ x, Φ.slice t x ∂(m₂ t : Measure E)
  have hψ_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt ψ
        ((∫ x, Φ.dtFun t x ∂(m₁ t : Measure E) +
          ∫ x, fpGenerator (fun s x ↦ -gradHam s x (p₁ s x)) ν (Φ.slice t) t x
            ∂(m₁ t : Measure E)) -
        (∫ x, Φ.dtFun t x ∂(m₂ t : Measure E) +
          ∫ x, fpGenerator (fun s x ↦ -gradHam s x (p₂ s x)) ν (Φ.slice t) t x
            ∂(m₂ t : Measure E))) t := fun t ht ↦ by
    have ht_ioc : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
    exact (hasDerivAt_integral_timeBoundedC2Test h₁.fp Φ ht_ioc (hm_cont_ioo t ht_ioc).1).sub
      (hasDerivAt_integral_timeBoundedC2Test h₂.fp Φ ht_ioc (hm_cont_ioo t ht_ioc).2)
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (continuousOn_integral_timeBoundedC2Test h₁.continuous_m Φ).sub
      (continuousOn_integral_timeBoundedC2Test h₂.continuous_m Φ)
  have hduality :
      (∫ x, (u₁ T x - u₂ T x) ∂(m₁ T : Measure E) -
          ∫ x, (u₁ T x - u₂ T x) ∂(m₂ T : Measure E)) -
        (∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₁ 0 : Measure E) -
          ∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₂ 0 : Measure E)) =
      ∫ t in Ioc (0 : ℝ) T,
        (∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure E) -
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure E) -
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure E) +
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure E)) := by
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hψ_cont
      (fun t ht ↦ hψ_deriv t ht) hi_diff
    rw [intervalIntegral.integral_of_le hT.le] at h_ftc
    have hlhs : ψ T - ψ 0 =
        (∫ x, (u₁ T x - u₂ T x) ∂(m₁ T : Measure E) -
          ∫ x, (u₁ T x - u₂ T x) ∂(m₂ T : Measure E)) -
        (∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₁ 0 : Measure E) -
          ∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₂ 0 : Measure E)) := by
      simp only [ψ, hΦ]
    rw [hlhs] at h_ftc
    rw [← h_ftc]
    refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun t ht ↦ ?_)
    have hdt1 : Integrable (Φ.dtFun t) (m₁ t : Measure E) :=
      (integrable_const (Φ.dtBound t)).mono' (Φ.continuous_dtFun t).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Φ.le_dtBound t x)
    have hdt2 : Integrable (Φ.dtFun t) (m₂ t : Measure E) :=
      (integrable_const (Φ.dtBound t)).mono' (Φ.continuous_dtFun t).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Φ.le_dtBound t x)
    have hfp1 : Integrable (fpGenerator (fun s x ↦ -gradHam s x (p₁ s x)) ν (Φ.slice t) t)
        (m₁ t : Measure E) := (h₁.fp (Φ.slice t) t ht).1
    have hfp2 : Integrable (fpGenerator (fun s x ↦ -gradHam s x (p₂ s x)) ν (Φ.slice t) t)
        (m₂ t : Measure E) := (h₂.fp (Φ.slice t) t ht).1
    have h_m1_eq : ∫ x, Φ.dtFun t x ∂(m₁ t : Measure E) +
          ∫ x, fpGenerator (fun s x ↦ -gradHam s x (p₁ s x)) ν (Φ.slice t) t x
            ∂(m₁ t : Measure E) =
        ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure E) -
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure E) := by
      rw [← integral_add hdt1 hfp1]
      have h_sub_rhs : ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure E) -
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure E) =
          ∫ x, ((Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x)) -
            inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x)) ∂(m₁ t : Measure E) :=
        (integral_sub (((hi_H1 t ht).1.sub (hi_H2 t ht).1).sub ((hi_F1 t ht).1.sub (hi_F2 t ht).1))
          (hi_g1 t ht)).symm
      rw [h_sub_rhs]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [fpGenerator, hΦ_dt t ht x, hΦ_grad t x, hΦ_lap t x, inner_neg_right,
        real_inner_comm (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x)]
      ring
    have h_m2_eq : ∫ x, Φ.dtFun t x ∂(m₂ t : Measure E) +
          ∫ x, fpGenerator (fun s x ↦ -gradHam s x (p₂ s x)) ν (Φ.slice t) t x
            ∂(m₂ t : Measure E) =
        ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure E) -
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure E) := by
      rw [← integral_add hdt2 hfp2]
      have h_sub_rhs : ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure E) -
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure E) =
          ∫ x, ((Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x)) -
            inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x)) ∂(m₂ t : Measure E) :=
        (integral_sub (((hi_H1 t ht).2.sub (hi_H2 t ht).2).sub ((hi_F1 t ht).2.sub (hi_F2 t ht).2))
          (hi_g2 t ht)).symm
      rw [h_sub_rhs]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [fpGenerator, hΦ_dt t ht x, hΦ_grad t x, hΦ_lap t x, inner_neg_right,
        real_inner_comm (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x)]
      ring
    rw [h_m1_eq, h_m2_eq]
    ring
  exact ⟨hjb_fokker_planck_mfg_unique_measures hT hm₁_mem hm₂_mem h₁.continuous_m h₂.continuous_m
      (h₁.init.trans h₂.init.symm) h₁.terminal h₂.terminal hG_strict hF_strict
      (fun t ht x p q ↦ by
        by_cases hpq : p = q
        · subst hpq; simp [bregmanHam]
        · exact (hHam_strict t ht x p q hpq).le)
      hi_G1 hi_G2 hi_H1 hi_H2 hi_F1 hi_F2 hi_g1 hi_g2 hi_breg_t hduality,
    hjb_fokker_planck_mfg_unique_gradients hm₁_mem hm₂_mem (h₁.init.trans h₂.init.symm)
      h₁.terminal h₂.terminal hT.le
      hG_strict.isLasryLionsMonotone (fun t ht ↦ (hF_strict t ht).isLasryLionsMonotone)
      hHam_strict hi_G1 hi_G2 hi_H1 hi_H2 hi_F1 hi_F2 hi_g1 hi_g2 hi_breg_t hduality⟩

end TimeDependentTestAndDuality

section MultidimViscousLQC

private lemma hasFDerivAt_half_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m₀ x : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) (innerSL ℝ (x - m₀)) x := by
  have h1 : HasFDerivAt (fun z : E ↦ z - m₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const m₀
  have h2 := (h1.inner ℝ h1).const_mul (1 / 2 : ℝ)
  have heq : (fun z : E ↦ (1 / 2 : ℝ) * inner ℝ (z - m₀) (z - m₀)) =
      fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2 := by
    funext z; rw [real_inner_self_eq_norm_sq]
  rw [← heq]
  convert h2 using 1
  ext v
  simp only [map_sub, sub_apply, coe_innerSL_apply, one_div, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply, smul_eq_mul]
  rw [← inner_sub_left, real_inner_comm, ← one_div]
  ring

private lemma gradient_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m₀ x : E) :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) x = x - m₀ := by
  rw [gradient, (hasFDerivAt_half_norm_sub_sq m₀ x).fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl

private lemma laplacian_half_norm_sub_sq {d : ℕ} (m₀ x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) x = (d : ℝ) := by
  rw [laplacian_eq_sum_fderiv_two]
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) =
      fun z ↦ innerSL ℝ (z - m₀) := funext fun z ↦ (hasFDerivAt_half_norm_sub_sq m₀ z).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2))
      x = (innerSL ℝ).comp (ContinuousLinearMap.id ℝ _) := by
    rw [hfd]
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ (z - m₀))
        ((innerSL ℝ).comp (ContinuousLinearMap.id ℝ _)) x :=
      (innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const m₀)
    exact hlin.fderiv
  rw [hfd2]
  have hdiag : ∀ i : Fin d,
      inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) =
        (1 : ℝ) := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i, one_pow]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- **Multidimensional viscous LQ coupled HJB–Fokker–Planck existence and verification
(`20.11`).**
For any dimension `d : ℕ`, diffusivity `ν ≥ 0` (covering both nonzero diffusion `ν > 0` and
zero diffusion `ν = 0`), finite horizon `T ≥ 0`, terminal tracking weight `c ≥ 0`, and arbitrary
`P₂` initial law `μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))`:
1. Constructs the explicit viscous value `u(t, x)`, optimal feedback `-∇ u(t, x)`, and Gaussian
   convolution population flow `m(t) := gaussianKernelFlow μ₀ a ha σ t`;
2. Proves `(u, m)` solves `IsCoupledHJBFokkerPlanck T ν Ham gradHam 0 G μ₀ u m`, preserves the
   population mean `∫ x, x ∂(m t) = meanVec μ₀`, and has finite second moments on `[0, T]`;
3. Proves Eulerian verification against every competing flow `ρ` whose expected value satisfies
   the weak Fokker–Planck energy identity (`ρ 0 = μ₀`), showing `∫ u(0, x) dμ₀ ≤ J(ρ, β)` with
   exact quadratic feedback gap `(1/2) ∫_0^T ∫ ‖β + ∇ u‖² dρ_t dt`.
Generalizes `[huang2006]` and `MeanFieldLQ.exists_coupled_equilibrium` to arbitrary Euclidean
dimension `d` and nonzero diffusion `ν > 0`. -/
@[main_result, cite huang2006 "Multidimensional viscous LQ coupled HJB-Fokker-Planck solution"
  (relation := generalizes)]
theorem multidim_viscous_lq_mfg_exists {d : ℕ} {c T ν : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hν : 0 ≤ ν) (μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let m₀ : E := meanVec μ₀
    let Ham : ℝ → E → E → ℝ := fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let gradHam : ℝ → E → E → E := fun _ _ p ↦ p
    let G : ProbabilityMeasure E → E → ℝ :=
      fun m x ↦ (c / 2) * ‖x - ∫ y, y ∂(m : Measure E)‖ ^ 2
    let u : ℝ → E → ℝ := fun t x ↦
      (MeanFieldLQ.riccati c (T - t) / 2) * ‖x - m₀‖ ^ 2 +
        ν * (d : ℝ) * Real.log (1 + c * (T - t))
    let a : ℝ → E → E := fun t x₀ ↦
      m₀ + ((1 + c * (T - t)) / (1 + c * T)) • (x₀ - m₀)
    have ha : ∀ t, Measurable (a t) := fun t ↦
      measurable_const.add
        ((measurable_id.sub_const m₀).const_smul ((1 + c * (T - t)) / (1 + c * T)))
    let σ : ℝ → ℝ := fun t ↦
      Real.sqrt (max 0 (2 * ν * t * (1 + c * (T - t)) / (1 + c * T)))
    let m : ℝ → ProbabilityMeasure E := gaussianKernelFlow μ₀.toProbabilityMeasure a ha σ
    IsCoupledHJBFokkerPlanck T ν Ham gradHam (fun _ _ _ ↦ 0) G μ₀.toProbabilityMeasure u m ∧
      (∀ t ∈ Icc 0 T, (∫ x, x ∂(m t : Measure E)) = m₀) ∧
      (∀ t ∈ Icc 0 T, (m t : Measure E) ∈ secondMomentProbabilities (0 : E)) ∧
      (∀ (ρ : ℝ → ProbabilityMeasure E) (β : ℝ → E → E),
        ρ 0 = μ₀.toProbabilityMeasure →
        ContinuousOn (fun t ↦ ∫ x, u t x ∂(ρ t : Measure E)) (Icc 0 T) →
        (∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ ∫ x, u s x ∂(ρ s : Measure E))
            (∫ x, ((1 / 2 : ℝ) * ‖gradient (u t) x‖ ^ 2 - ν * Δ (u t) x +
              inner ℝ (gradient (u t) x) (β t x) + ν * Δ (u t) x) ∂(ρ t : Measure E)) t) →
        IntervalIntegrable (fun t ↦ ∫ x, (1 / 2 : ℝ) * ‖β t x‖ ^ 2 ∂(ρ t : Measure E))
          volume 0 T →
        IntervalIntegrable (fun t ↦
          ∫ x, (1 / 2 : ℝ) * ‖β t x + gradient (u t) x‖ ^ 2 ∂(ρ t : Measure E)) volume 0 T →
        (∀ t ∈ Ioo 0 T,
          Integrable (fun x ↦ (1 / 2 : ℝ) * ‖β t x‖ ^ 2) (ρ t : Measure E) ∧
          Integrable (fun x ↦ (1 / 2 : ℝ) * ‖β t x + gradient (u t) x‖ ^ 2) (ρ t : Measure E)) →
        (∫ x, u 0 x ∂(μ₀.toProbabilityMeasure : Measure E)) +
          (∫ t in (0 : ℝ)..T,
            ∫ x, (1 / 2 : ℝ) * ‖β t x + gradient (u t) x‖ ^ 2 ∂(ρ t : Measure E)) =
          (∫ t in (0 : ℝ)..T, ∫ x, (1 / 2 : ℝ) * ‖β t x‖ ^ 2 ∂(ρ t : Measure E)) +
            ∫ x, G (m T) x ∂(ρ T : Measure E)) := by
  intro E m₀ Ham gradHam G u a ha σ m
  have hden_pos : 0 < 1 + c * T := by positivity
  have hm₀_mom : (μ₀.toProbabilityMeasure : Measure E) ∈ secondMomentProbabilities (0 : E) :=
    ⟨inferInstance, μ₀.finiteMoment⟩
  have hm₀_int : Integrable (fun x : E ↦ x) (μ₀.toProbabilityMeasure : Measure E) :=
    (memLp_id μ₀).integrable one_le_two
  have hm_init : m 0 = μ₀.toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    have ha0 : a 0 = id := by
      funext x₀
      dsimp only [a]
      rw [sub_zero, div_self hden_pos.ne', one_smul]
      abel
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hmap0 : (fun p : E × E ↦ a 0 p.1 + σ 0 • p.2) = Prod.fst := by
      funext p
      rw [ha0, hσ0, zero_smul, add_zero, id_eq]
    dsimp only [m]
    rw [coe_gaussianKernelFlow, hmap0, Measure.map_fst_prod]
    simp
  have hm_mean : ∀ t ∈ Icc 0 T, (∫ x, x ∂(m t : Measure E)) = m₀ := fun t _ ↦ by
    have hmap_m : Measurable (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
      ((ha t).comp measurable_fst).add (measurable_snd.const_smul (σ t))
    dsimp only [m]
    rw [coe_gaussianKernelFlow,
      integral_map (f := fun x : E ↦ x) hmap_m.aemeasurable continuous_id.aestronglyMeasurable]
    have hz_int : Integrable (fun z : E ↦ z) (stdGaussian E) :=
      (IsGaussian.memLp_id (μ := stdGaussian E) 2 (by norm_num)).integrable one_le_two
    have ha_int : Integrable (a t) (μ₀.toProbabilityMeasure : Measure E) := by
      have heq : a t = fun x₀ ↦
          ((1 - (1 + c * (T - t)) / (1 + c * T)) • m₀) +
            ((1 + c * (T - t)) / (1 + c * T)) • x₀ := by
        funext x₀; dsimp only [a]; module
      rw [heq]
      exact (integrable_const ((1 - (1 + c * (T - t)) / (1 + c * T)) • m₀)).add
        (Integrable.smul ((1 + c * (T - t)) / (1 + c * T)) hm₀_int)
    rw [integral_add (f := fun p : E × E ↦ a t p.1) (g := fun p : E × E ↦ σ t • p.2)
      (ha_int.comp_fst (ν := stdGaussian E))
      ((Integrable.smul (σ t) hz_int).comp_snd (μ := (μ₀.toProbabilityMeasure : Measure E)))]
    rw [integral_prod (fun p : E × E ↦ a t p.1) (ha_int.comp_fst (ν := stdGaussian E)),
      integral_prod_symm (fun p : E × E ↦ σ t • p.2)
        ((Integrable.smul (σ t) hz_int).comp_snd (μ := (μ₀.toProbabilityMeasure : Measure E)))]
    simp only [integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_smul, integral_id_stdGaussian, smul_zero, add_zero]
    have h_sub_zero : ∫ x₀ : E, (x₀ - m₀) ∂(μ₀.toProbabilityMeasure : Measure E) = 0 := by
      rw [integral_sub hm₀_int (integrable_const m₀)]
      simp [m₀, meanVec]
    have ha_split : a t = fun x₀ ↦ m₀ + ((1 + c * (T - t)) / (1 + c * T)) • (x₀ - m₀) := rfl
    have h_lin_int : Integrable
        (fun x₀ ↦ ((1 + c * (T - t)) / (1 + c * T)) • (x₀ - m₀))
        (μ₀.toProbabilityMeasure : Measure E) :=
      Integrable.smul ((1 + c * (T - t)) / (1 + c * T)) (hm₀_int.sub (integrable_const m₀))
    rw [ha_split, integral_add (f := fun _ : E ↦ m₀)
      (g := fun x₀ ↦ ((1 + c * (T - t)) / (1 + c * T)) • (x₀ - m₀))
      (integrable_const m₀) h_lin_int, integral_smul, h_sub_zero, smul_zero, add_zero]
    simp
  have hm_cont : Continuous m := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro φ
    have heq : (fun t ↦ ∫ x, φ x ∂(m t : Measure E)) =
        fun t ↦ ∫ p : E × E, φ (a t p.1 + σ t • p.2)
          ∂((μ₀.toProbabilityMeasure : Measure E).prod (stdGaussian E)) := by
      funext t
      have hmap_m : Measurable (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
        ((ha t).comp measurable_fst).add (measurable_snd.const_smul (σ t))
      dsimp only [m]
      rw [coe_gaussianKernelFlow,
        integral_map hmap_m.aemeasurable φ.continuous.aestronglyMeasurable]
    rw [heq, continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt]
    have ha_cont : ∀ t : ℝ, Continuous (a t) := fun t ↦
      continuous_const.add
        ((continuous_id.sub continuous_const).const_smul ((1 + c * (T - t)) / (1 + c * T)))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun p ↦
        φ.norm_coe_le_norm _) (integrable_const _) ?_
    · intro t
      have hcont_p : Continuous (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
        ((ha_cont t).comp continuous_fst).add (continuous_snd.const_smul (σ t))
      exact (φ.continuous.comp hcont_p).aestronglyMeasurable
    · refine ae_of_all _ fun p ↦ ?_
      have hcont_a : Continuous (fun t : ℝ ↦ a t p.1) :=
        continuous_const.add
          (((continuous_const.add (continuous_const.mul
            (continuous_const.sub continuous_id))).div_const (1 + c * T)).smul continuous_const)
      have hcont_σ : Continuous σ :=
        Real.continuous_sqrt.comp (continuous_const.max (by fun_prop))
      exact (φ.continuous.comp (hcont_a.add (hcont_σ.smul continuous_const))).continuousAt
  have hm_mom : ∀ t ∈ Icc 0 T, (m t : Measure E) ∈ secondMomentProbabilities (0 : E) := by
    intro t _
    refine ⟨inferInstance, ?_⟩
    have hmap_m : Measurable (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
      ((ha t).comp measurable_fst).add (measurable_snd.const_smul (σ t))
    have hed_m : Measurable (fun y : E ↦ edist y 0 ^ 2) :=
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const 2
    dsimp only [m]
    rw [coe_gaussianKernelFlow, lintegral_map hed_m hmap_m]
    have hz_sq : Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) :=
      (IsGaussian.memLp_id (μ := stdGaussian E) 2 (by norm_num)).norm.integrable_sq
    have hx₀_sq : Integrable (fun x₀ : E ↦ ‖x₀‖ ^ 2) (μ₀.toProbabilityMeasure : Measure E) :=
      (memLp_id μ₀).norm.integrable_sq
    have ha_cont : Continuous (a t) :=
      continuous_const.add
        ((continuous_id.sub continuous_const).const_smul ((1 + c * (T - t)) / (1 + c * T)))
    have h_int_p : Integrable (fun p : E × E ↦ ‖a t p.1 + σ t • p.2‖ ^ 2)
        ((μ₀.toProbabilityMeasure : Measure E).prod (stdGaussian E)) := by
      let C₁ : ℝ := ‖m₀‖ + |(1 + c * (T - t)) / (1 + c * T)| * ‖m₀‖
      let C₂ : ℝ := |(1 + c * (T - t)) / (1 + c * T)|
      have h_dom : Integrable (fun p : E × E ↦
          3 * C₁ ^ 2 + 3 * C₂ ^ 2 * ‖p.1‖ ^ 2 + 3 * σ t ^ 2 * ‖p.2‖ ^ 2)
          ((μ₀.toProbabilityMeasure : Measure E).prod (stdGaussian E)) :=
        ((integrable_const _).add ((hx₀_sq.comp_fst (ν := stdGaussian E)).const_mul _)).add
          ((hz_sq.comp_snd (μ := (μ₀.toProbabilityMeasure : Measure E))).const_mul _)
      refine h_dom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hcont_p : Continuous (fun p : E × E ↦ ‖a t p.1 + σ t • p.2‖ ^ 2) :=
          (((ha_cont.comp continuous_fst).add (continuous_snd.const_smul (σ t))).norm).pow 2
        exact hcont_p.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖a t p.1 + σ t • p.2‖ ≤ C₁ + C₂ * ‖p.1‖ + |σ t| * ‖p.2‖ := by
          have ha_bd : ‖a t p.1‖ ≤ C₁ + C₂ * ‖p.1‖ := by
            dsimp only [a, C₁, C₂]
            calc ‖m₀ + ((1 + c * (T - t)) / (1 + c * T)) • (p.1 - m₀)‖
                ≤ ‖m₀‖ + ‖((1 + c * (T - t)) / (1 + c * T)) • (p.1 - m₀)‖ := norm_add_le _ _
              _ = ‖m₀‖ + |(1 + c * (T - t)) / (1 + c * T)| * ‖p.1 - m₀‖ := by
                  rw [norm_smul, Real.norm_eq_abs]
              _ ≤ ‖m₀‖ + |(1 + c * (T - t)) / (1 + c * T)| * (‖p.1‖ + ‖m₀‖) := by
                  gcongr; exact norm_sub_le _ _
              _ = C₁ + C₂ * ‖p.1‖ := by dsimp only [C₁, C₂]; ring
          calc ‖a t p.1 + σ t • p.2‖ ≤ ‖a t p.1‖ + ‖σ t • p.2‖ := norm_add_le _ _
            _ ≤ (C₁ + C₂ * ‖p.1‖) + |σ t| * ‖p.2‖ := by
                gcongr; rw [norm_smul, Real.norm_eq_abs]
            _ = C₁ + C₂ * ‖p.1‖ + |σ t| * ‖p.2‖ := by ring
        have h3sq : (C₁ + C₂ * ‖p.1‖ + |σ t| * ‖p.2‖) ^ 2 ≤
            3 * C₁ ^ 2 + 3 * C₂ ^ 2 * ‖p.1‖ ^ 2 + 3 * σ t ^ 2 * ‖p.2‖ ^ 2 := by
          nlinarith [sq_nonneg (C₁ - C₂ * ‖p.1‖), sq_nonneg (C₁ - |σ t| * ‖p.2‖),
            sq_nonneg (C₂ * ‖p.1‖ - |σ t| * ‖p.2‖), sq_abs (σ t)]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h3sq
    have h_eq : (fun p : E × E ↦ edist (a t p.1 + σ t • p.2) 0 ^ 2) =
        fun p ↦ ENNReal.ofReal (‖a t p.1 + σ t • p.2‖ ^ 2) := by
      ext p; rw [edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal h_int_p (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hu_eq : ∀ t : ℝ, u t = fun x ↦
      MeanFieldLQ.riccati c (T - t) • ((1 / 2 : ℝ) * ‖x - m₀‖ ^ 2) +
        ν * (d : ℝ) * Real.log (1 + c * (T - t)) := fun t ↦ by
    funext x; simp [u, smul_eq_mul]; ring
  have hu_grad : ∀ t (x : E), gradient (u t) x = MeanFieldLQ.riccati c (T - t) • (x - m₀) := by
    intro t x
    have hfd : HasFDerivAt (u t)
        (MeanFieldLQ.riccati c (T - t) • innerSL ℝ (x - m₀)) x := by
      rw [hu_eq t]
      exact ((hasFDerivAt_half_norm_sub_sq m₀ x).const_smul
        (MeanFieldLQ.riccati c (T - t))).add_const _
    rw [gradient, hfd.fderiv, map_smul]
    congr 1
    exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl
  have hu_lap : ∀ t (x : E), Δ (u t) x = MeanFieldLQ.riccati c (T - t) * (d : ℝ) := by
    intro t x
    rw [hu_eq t]
    have hq_c2 : ContDiff ℝ 2 (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have hfd1 : fderiv ℝ (fun z : E ↦
        MeanFieldLQ.riccati c (T - t) • ((1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) +
          ν * (d : ℝ) * Real.log (1 + c * (T - t))) =
        fun z ↦ MeanFieldLQ.riccati c (T - t) •
          fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - m₀‖ ^ 2) z := by
      funext z
      have hd := (hq_c2.differentiable (by norm_num) z).hasFDerivAt
      exact ((hd.const_smul (MeanFieldLQ.riccati c (T - t))).add_const _).fderiv
    have hfd2 : fderiv ℝ (fun z ↦ MeanFieldLQ.riccati c (T - t) •
        fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - m₀‖ ^ 2) z) x =
        MeanFieldLQ.riccati c (T - t) •
          fderiv ℝ (fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - m₀‖ ^ 2)) x := by
      have hd2 :=
        ((hq_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      exact (hd2.const_smul (MeanFieldLQ.riccati c (T - t))).fderiv
    rw [laplacian_eq_sum_fderiv_two, hfd1, hfd2]
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← laplacian_eq_sum_fderiv_two, laplacian_half_norm_sub_sq]
  have hu_c2 : ∀ t, ContDiff ℝ 2 (u t) := fun t ↦ by
    rw [hu_eq t]
    exact (((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).const_smul
      (MeanFieldLQ.riccati c (T - t))).add contDiff_const
  have hu_term : ∀ x, u T x = G (m T) x := fun x ↦ by
    dsimp only [u, G]
    rw [sub_self, MeanFieldLQ.riccati, mul_zero, add_zero, Real.log_one, mul_zero, add_zero,
      hm_mean T ⟨hT, le_rfl⟩]
    ring
  have hu_hjb : ∀ t ∈ Ioc 0 T, ∀ x : E,
      HasDerivAt (fun s ↦ u s x)
        (Ham t x (gradient (u t) x) - ν * Δ (u t) x - (0 : ℝ)) t := by
    intro t ht x
    have hTt : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have h1ct : 0 < 1 + c * (T - t) := by positivity
    have h_ric := (MeanFieldLQ.hasDerivAt_riccati hc hTt).comp t ((hasDerivAt_id t).const_sub T)
    have h_q : HasDerivAt (fun s ↦ (MeanFieldLQ.riccati c (T - s) / 2) * ‖x - m₀‖ ^ 2)
        ((MeanFieldLQ.riccati c (T - t) ^ 2 / 2) * ‖x - m₀‖ ^ 2) t := by
      convert ((h_ric.div_const 2).mul_const (‖x - m₀‖ ^ 2)) using 1
      · simp
      · ring
    have h_lin : HasDerivAt (fun s ↦ 1 + c * (T - s)) (-c) t := by
      convert (((hasDerivAt_id t).const_sub T).const_mul c).const_add 1 using 1
      · funext s; simp
      · ring
    have h_log : HasDerivAt (fun s ↦ ν * (d : ℝ) * Real.log (1 + c * (T - s)))
        (ν * (d : ℝ) * (-c / (1 + c * (T - t)))) t := by
      convert ((h_lin.log h1ct.ne').const_mul (ν * (d : ℝ))) using 1
    convert h_q.add h_log using 1
    dsimp only [Ham]
    rw [hu_grad t x, hu_lap t x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sub_zero]
    simp only [MeanFieldLQ.riccati]
    field_simp [h1ct.ne']
    ring
  have hm_fp : IsWeakFokkerPlanck m (fun t x ↦ -gradHam t x (gradient (u t) x)) ν (Ioc 0 T) := by
    intro φ t ht
    have hv_eq_t : ∀ r x, -gradHam r x (gradient (u r) x) =
        (-MeanFieldLQ.riccati c (T - r)) • (x - m₀) := fun r x ↦ by
      simp [gradHam, hu_grad r x, neg_smul]
    have hv_eq : (fun r x ↦ -gradHam r x (gradient (u r) x)) =
        fun r x ↦ (-MeanFieldLQ.riccati c (T - r)) • (x - m₀) := by
      funext r x; exact hv_eq_t r x
    have h_fp_int : Integrable
        (fun x ↦ fpGenerator (fun r y ↦ -gradHam r y (gradient (u r) y)) ν φ t x)
        (m t : Measure E) := by
      have hm_norm : Integrable (fun x : E ↦ ‖x‖) (m t : Measure E) := by
        refine ⟨continuous_norm.aestronglyMeasurable, ?_⟩
        have h_le : ∀ x : E, ‖x‖ₑ ≤ 1 + edist x 0 ^ 2 := fun x ↦ by
          have hr : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
          calc ‖x‖ₑ = ENNReal.ofReal ‖x‖ := (ofReal_norm x).symm
            _ ≤ ENNReal.ofReal (1 + ‖x‖ ^ 2) := ENNReal.ofReal_le_ofReal hr
            _ = 1 + ENNReal.ofReal ‖x‖ ^ 2 := by
                rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
                  ENNReal.ofReal_pow (norm_nonneg _)]
            _ = 1 + edist x 0 ^ 2 := by rw [edist_zero_right, ofReal_norm]
        change (∫⁻ x : E, ‖‖x‖‖ₑ ∂(m t : Measure E)) < ∞
        calc ∫⁻ x : E, ‖‖x‖‖ₑ ∂(m t : Measure E)
            ≤ ∫⁻ x : E, (1 + edist x 0 ^ 2) ∂(m t : Measure E) :=
              lintegral_mono fun x ↦ by rw [enorm_norm]; exact h_le x
          _ = 1 + ∫⁻ x : E, edist x 0 ^ 2 ∂(m t : Measure E) := by
              rw [lintegral_add_left measurable_const]; simp [measure_univ]
          _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, (hm_mom t ⟨ht.1.le, ht.2⟩).2⟩
      have h_v_int : Integrable
          (fun x ↦ inner ℝ (gradient (φ : E → ℝ) x) (-gradHam t x (gradient (u t) x)))
          (m t : Measure E) := by
        refine ((hm_norm.add (integrable_const ‖m₀‖)).const_mul
            (φ.bound₁ * |MeanFieldLQ.riccati c (T - t)|)).mono' ?_ ?_
        · have hv_c : Continuous (fun x : E ↦ -gradHam t x (gradient (u t) x)) := by
            simp_rw [hv_eq_t t]
            exact ((continuous_id (X := E)).sub continuous_const).const_smul
              (-MeanFieldLQ.riccati c (T - t))
          exact ((continuous_gradient_of_boundedC2Test φ).inner hv_c).aestronglyMeasurable
        · filter_upwards with x
          rw [hv_eq_t t x, inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
          calc ‖fderiv ℝ φ x ((-MeanFieldLQ.riccati c (T - t)) • (x - m₀))‖
              ≤ ‖fderiv ℝ φ x‖ * ‖(-MeanFieldLQ.riccati c (T - t)) • (x - m₀)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ φ.bound₁ * (|MeanFieldLQ.riccati c (T - t)| * (‖x‖ + ‖m₀‖)) := by
                refine mul_le_mul (φ.le_bound₁ _) ?_ (norm_nonneg _) φ.nonneg₁
                rw [norm_smul, Real.norm_eq_abs, abs_neg]
                exact mul_le_mul_of_nonneg_left (norm_sub_le x m₀) (abs_nonneg _)
            _ = φ.bound₁ * |MeanFieldLQ.riccati c (T - t)| * (‖x‖ + ‖m₀‖) := by ring
      exact h_v_int.add ((φ.integrable_laplacian (m t : Measure E)).const_mul ν)
    refine ⟨h_fp_int, ?_⟩
    let a' : ℝ → E → E := fun _ x₀ ↦ (-c / (1 + c * T)) • (x₀ - m₀)
    have ha_deriv' : ∀ r : ℝ, ∀ x₀ : E, HasDerivAt (fun τ ↦ a τ x₀) (a' r x₀) r := fun r x₀ ↦ by
      have h1 : HasDerivAt (fun τ ↦ 1 + c * (T - τ)) (-c) r := by
        convert (((hasDerivAt_id r).const_sub T).const_mul c).const_add 1 using 1
        · funext τ; simp
        · ring
      have h_frac := h1.div_const (1 + c * T)
      dsimp only [a, a']
      convert (hasDerivAt_const r m₀).add (h_frac.smul_const (x₀ - m₀)) using 1
      simp
    let b_dom : E → ℝ := fun x₀ ↦ (c / (1 + c * T)) * ‖x₀ - m₀‖
    have hb_int : Integrable b_dom (μ₀.toProbabilityMeasure : Measure E) :=
      ((hm₀_int.sub (integrable_const m₀)).norm).const_mul _
    have ha'_bound : ∀ r : ℝ, ∀ x₀ : E, ‖a' r x₀‖ ≤ b_dom x₀ := fun r x₀ ↦ by
      dsimp only [a', b_dom]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hc,
        abs_of_pos hden_pos]
    let μ0 : Measure E := μ₀.toProbabilityMeasure
    let μprod : Measure (E × E) := μ0.prod (stdGaussian E)
    have hmap_t : Measurable (fun p : E × E ↦ a t p.1 + σ t • p.2) :=
      ((ha t).comp measurable_fst).add (measurable_snd.const_smul (σ t))
    have h_stein := fun x₀ : E ↦ multidim_gaussian_stein_identity φ (a t x₀) (σ t)
    have h_int_stein :
        (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ t • p.2) ∂μprod) =
          σ t ^ 2 * ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod := by
      have hz_norm : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
        (IsGaussian.integrable_id (μ := stdGaussian E)).norm
      have hL_int : Integrable
          (fun p : E × E ↦ inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ t • p.2)) μprod := by
        refine (hz_norm.comp_snd (μ := μ0) |>.const_mul (φ.bound₁ * |σ t|)).mono' ?_ ?_
        · exact (continuous_inner.measurable.comp
            (((continuous_gradient_of_boundedC2Test φ).measurable.comp hmap_t).prodMk
              (measurable_snd.const_smul (σ t)))).aestronglyMeasurable
        · filter_upwards with p
          rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
          calc ‖fderiv ℝ φ (a t p.1 + σ t • p.2) (σ t • p.2)‖
              ≤ ‖fderiv ℝ φ (a t p.1 + σ t • p.2)‖ * ‖σ t • p.2‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ φ.bound₁ * (|σ t| * ‖p.2‖) := by
                refine mul_le_mul (φ.le_bound₁ _) ?_ (norm_nonneg _) φ.nonneg₁
                rw [norm_smul, Real.norm_eq_abs]
            _ = φ.bound₁ * |σ t| * ‖p.2‖ := by ring
      have hR_int : Integrable (fun p : E × E ↦ Δ (φ : E → ℝ) (a t p.1 + σ t • p.2)) μprod := by
        refine (integrable_const ((d : ℝ) * φ.bound₂)).mono' ?_ ?_
        · exact (φ.continuous_laplacian.measurable.comp hmap_t).aestronglyMeasurable
        · filter_upwards with p
          exact φ.norm_laplacian_le _
      rw [integral_prod _ hL_int, integral_prod _ hR_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
      dsimp only
      have hs := h_stein x₀
      have h_pull : (∫ z : E, inner ℝ (gradient φ (a t x₀ + σ t • z)) (σ t • z) ∂stdGaussian E) =
          σ t * ∫ z : E, inner ℝ (gradient φ (a t x₀ + σ t • z)) z ∂stdGaussian E := by
        simp_rw [real_inner_smul_right]
        exact integral_const_mul (σ t) _
      rw [h_pull, hs]
      ring
    have ha'_t_meas : Measurable (a' t) :=
      ((continuous_id.sub continuous_const).const_smul (-c / (1 + c * T))).measurable
    rcases eq_or_lt_of_le hν with rfl | hν_pos
    · have hσ_zero : σ = fun _ ↦ (0 : ℝ) := by
        funext r; simp [σ]
      have h_kern := hasDerivAt_integral_gaussianKernelFlow μ₀.toProbabilityMeasure a a' ha σ
        (fun _ ↦ (0 : ℝ)) (t := t) Filter.univ_mem b_dom hb_int 0 (fun r _ x₀ ↦ ha_deriv' r x₀)
        ha'_t_meas
        (fun r _ x₀ ↦ ha'_bound r x₀) (fun r _ ↦ by rw [hσ_zero]; exact hasDerivAt_const r 0)
        (fun _ _ ↦ by simp) φ
      convert h_kern using 1
      dsimp only [m]
      rw [coe_gaussianKernelFlow, integral_map hmap_t.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        have hσt0 : σ t = 0 := by rw [hσ_zero]
        have ha_id : a' t p.1 = -MeanFieldLQ.riccati c (T - t) • (a t p.1 - m₀) := by
          dsimp only [a', a, MeanFieldLQ.riccati]
          have hTt : 0 ≤ T - t := sub_nonneg.mpr ht.2
          have h1ct : 1 + c * (T - t) ≠ 0 := (by positivity : 0 < 1 + c * (T - t)).ne'
          rw [add_sub_cancel_left, smul_smul]
          congr 1
          field_simp [hden_pos.ne', h1ct]
        simp only [fpGenerator, hσt0, zero_smul, add_zero, zero_mul, hv_eq_t t, ha_id,
          neg_smul]
      · have hv_c : Continuous (fun x : E ↦ -gradHam t x (gradient (u t) x)) := by
          simp_rw [hv_eq_t t]
          exact ((continuous_id (X := E)).sub continuous_const).const_smul
            (-MeanFieldLQ.riccati c (T - t))
        exact (((continuous_gradient_of_boundedC2Test φ).inner hv_c).add
          (continuous_const.mul φ.continuous_laplacian)).aestronglyMeasurable
    · let δ : ℝ := min (t / 2) (1 / (2 * (c + 1)))
      have hδ : 0 < δ := lt_min (half_pos ht.1) (by positivity)
      let s : Set ℝ := Ioo (t - δ) (t + δ)
      have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      let q : ℝ → ℝ := fun r ↦ 2 * ν * r * (1 + c * (T - r)) / (1 + c * T)
      let q' : ℝ → ℝ := fun r ↦ 2 * ν * (1 + c * (T - r) - c * r) / (1 + c * T)
      let σ' : ℝ → ℝ := fun r ↦ (q' r) / (2 * σ r)
      have hq_pos : ∀ r ∈ s, 0 < q r := fun r hr ↦ by
        have hr_pos : 0 < r := by
          have : t / 2 < r := by linarith [hr.1, min_le_left (t / 2) (1 / (2 * (c + 1)))]
          linarith [ht.1]
        have h1cr : 0 < 1 + c * (T - r) := by
          have h1 : 1 + c * (T - t) ≥ 1 := by nlinarith [ht.2]
          have h2 : r - t < 1 / (2 * (c + 1)) := by
            linarith [hr.2, min_le_right (t / 2) (1 / (2 * (c + 1)))]
          have h3 : c * (r - t) < 1 / 2 := by
            calc c * (r - t) ≤ c * (1 / (2 * (c + 1))) := mul_le_mul_of_nonneg_left h2.le hc
              _ < 1 / 2 := by
                rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
                linarith
          nlinarith
        dsimp only [q]
        positivity
      have hσ_deriv : ∀ r ∈ s, HasDerivAt σ (σ' r) r := fun r hr ↦ by
        have hq_deriv : HasDerivAt q (q' r) r := by
          have h1 : HasDerivAt (fun τ ↦ 2 * ν * τ * (1 + c * (T - τ)))
              ((2 * ν) * (1 + c * (T - r)) + (2 * ν * r) * (-c)) r := by
            have hd1 : HasDerivAt (fun τ ↦ 2 * ν * τ) (2 * ν) r := by
              simpa using (hasDerivAt_id r).const_mul (2 * ν)
            have hd2 : HasDerivAt (fun τ ↦ 1 + c * (T - τ)) (-c) r := by
              convert (((hasDerivAt_id r).const_sub T).const_mul c).const_add 1 using 1
              · funext τ; simp
              · ring
            exact hd1.mul hd2
          convert h1.div_const (1 + c * T) using 1
          dsimp only [q']; ring
        have h_eq : σ =ᶠ[𝓝 r] (fun τ ↦ Real.sqrt (q τ)) := by
          have hs_n : s ∈ 𝓝 r := (isOpen_Ioo.mem_nhds hr)
          filter_upwards [hs_n] with τ hτ
          dsimp only [σ]
          rw [max_eq_right (hq_pos τ hτ).le]
        have h_sq_eq : Real.sqrt (q r) = σ r := by
          dsimp only [σ]; rw [max_eq_right (hq_pos r hr).le]
        have h_d := (hq_deriv.sqrt (hq_pos r hr).ne')
        rw [h_sq_eq] at h_d
        exact h_d.congr_of_eventuallyEq h_eq
      have hq_lo : ∃ c₀ > 0, ∀ r ∈ s, c₀ ≤ q r := by
        let r₀ : ℝ := t - δ
        have hr₀ : 0 < r₀ := by
          dsimp only [r₀, δ]; linarith [min_le_left (t / 2) (1 / (2 * (c + 1))), ht.1]
        have hc₀_pos : 0 < 2 * ν * r₀ * (1 / 2) / (1 + c * T) := by positivity
        refine ⟨2 * ν * r₀ * (1 / 2) / (1 + c * T), hc₀_pos, fun r hr ↦ ?_⟩
        have hr_ge : r₀ ≤ r := hr.1.le
        have h1cr : 1 / 2 ≤ 1 + c * (T - r) := by
          have h1 : 1 ≤ 1 + c * (T - t) := by nlinarith [ht.2]
          have h2 : r - t ≤ 1 / (2 * (c + 1)) := by
            linarith [hr.2, min_le_right (t / 2) (1 / (2 * (c + 1)))]
          have h3 : c * (r - t) ≤ 1 / 2 := by
            calc c * (r - t) ≤ c * (1 / (2 * (c + 1))) := mul_le_mul_of_nonneg_left h2 hc
              _ ≤ 1 / 2 := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
          linarith
        dsimp only [q]
        have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr_ge
        gcongr
      obtain ⟨c₀, hc₀, hq_lb⟩ := hq_lo
      let Mq : ℝ := 2 * ν * (1 + c * T + 2 * c * (t + δ)) / (1 + c * T)
      let M : ℝ := Mq / (2 * Real.sqrt c₀)
      have hMq_nn : 0 ≤ Mq := by
        have htδ : 0 ≤ t + δ := by linarith [ht.1, hδ]
        dsimp only [Mq]; positivity
      have hσ'_bound : ∀ r ∈ s, |σ' r| ≤ M := fun r hr ↦ by
        have hr0 : 0 < r := by
          dsimp only [s, δ] at hr
          linarith [hr.1, min_le_left (t / 2) (1 / (2 * (c + 1))), ht.1]
        have hq'bd : |q' r| ≤ Mq := by
          dsimp only [q', Mq]
          rw [abs_div, abs_of_pos hden_pos]
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          rw [abs_mul, abs_of_nonneg (by linarith)]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have h1 : |1 + c * (T - r) - c * r| ≤ (1 + c * T) + 2 * c * (t + δ) := by
            have hT1 : 1 + c * (T - r) - c * r = 1 + c * T - 2 * c * r := by ring
            have hr_hi : r ≤ t + δ := hr.2.le
            have h1c : |1 + c * T - 2 * c * r| ≤ (1 + c * T) + 2 * c * r := by
              calc |1 + c * T - 2 * c * r| ≤ |1 + c * T| + |2 * c * r| := abs_sub _ _
                _ = (1 + c * T) + 2 * c * r := by
                    rw [abs_of_pos hden_pos, abs_of_nonneg (by positivity)]
            rw [hT1]
            linarith [mul_le_mul_of_nonneg_left hr_hi hc]
          linarith
        have hσ_lb : Real.sqrt c₀ ≤ σ r := by
          dsimp only [σ]
          rw [max_eq_right (hq_pos r hr).le]
          exact Real.sqrt_le_sqrt (hq_lb r hr)
        dsimp only [σ', M]
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hc₀) hσ_lb)]
        exact div_le_div₀ hMq_nn hq'bd (by positivity) (by linarith)
      have h_kern := hasDerivAt_integral_gaussianKernelFlow μ₀.toProbabilityMeasure a a' ha σ σ'
        (t := t) hs b_dom hb_int M (fun r _ x₀ ↦ ha_deriv' r x₀) ha'_t_meas
        (fun r _ x₀ ↦ ha'_bound r x₀) hσ_deriv hσ'_bound φ
      convert h_kern using 1
      have hσt_pos : 0 < σ t := by
        dsimp only [σ]
        rw [max_eq_right (hq_pos t (mem_Ioo.mpr ⟨by linarith, by linarith⟩)).le]
        exact Real.sqrt_pos.mpr (hq_pos t (mem_Ioo.mpr ⟨by linarith, by linarith⟩))
      have ha'_t_cont : Continuous (a' t) :=
        ((continuous_id (X := E)).sub continuous_const).const_smul (-c / (1 + c * T))
      have h_rhs_split :
          (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2)
            ∂μprod) =
          (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1) ∂μprod) +
            (σ' t / σ t) *
              (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ t • p.2) ∂μprod) := by
        have h_int_a' : Integrable
            (fun p : E × E ↦ inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1)) μprod := by
          refine ((hb_int.comp_fst (ν := stdGaussian E)).const_mul φ.bound₁).mono' ?_ ?_
          · exact (continuous_inner.measurable.comp
              (((continuous_gradient_of_boundedC2Test φ).measurable.comp hmap_t).prodMk
                (ha'_t_cont.measurable.comp measurable_fst))).aestronglyMeasurable
          · filter_upwards with p
            rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (φ.le_bound₁ _) (ha'_bound t p.1) (norm_nonneg _) φ.nonneg₁)
        have h_int_σ' : Integrable
            (fun p : E × E ↦ inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ' t • p.2)) μprod := by
          have hz_norm : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
            (IsGaussian.integrable_id (μ := stdGaussian E)).norm
          refine (hz_norm.comp_snd (μ := μ0) |>.const_mul (φ.bound₁ * |σ' t|)).mono' ?_ ?_
          · exact (continuous_inner.measurable.comp
              (((continuous_gradient_of_boundedC2Test φ).measurable.comp hmap_t).prodMk
                (measurable_snd.const_smul (σ' t)))).aestronglyMeasurable
          · filter_upwards with p
            rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
            calc ‖fderiv ℝ φ (a t p.1 + σ t • p.2) (σ' t • p.2)‖
                ≤ ‖fderiv ℝ φ (a t p.1 + σ t • p.2)‖ * ‖σ' t • p.2‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ φ.bound₁ * (|σ' t| * ‖p.2‖) := by
                  refine mul_le_mul (φ.le_bound₁ _) ?_ (norm_nonneg _) φ.nonneg₁
                  rw [norm_smul, Real.norm_eq_abs]
              _ = φ.bound₁ * |σ' t| * ‖p.2‖ := by ring
        have heq₁ : ∀ p : E × E,
            inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2) =
              inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1) +
                inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ' t • p.2) :=
          fun p ↦ inner_add_right _ _ _
        have heq₂ : ∀ p : E × E,
            inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ' t • p.2) =
              (σ' t / σ t) * inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ t • p.2) := fun p ↦ by
          simp only [real_inner_smul_right]
          field_simp [hσt_pos.ne']
        simp_rw [heq₁]
        rw [integral_add h_int_a' h_int_σ']
        simp_rw [heq₂]
        rw [integral_const_mul]
      have h_fp_map :
          (∫ x, fpGenerator (fun r y ↦ -gradHam r y (gradient (u r) y)) ν φ t x
            ∂(m t : Measure E)) =
          (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2))
              ((-MeanFieldLQ.riccati c (T - t)) • (a t p.1 - m₀)) ∂μprod) +
            (-MeanFieldLQ.riccati c (T - t)) *
              (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ t • p.2) ∂μprod) +
            ν * ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod := by
        have hv_c : Continuous (fun x : E ↦ -gradHam t x (gradient (u t) x)) := by
          simp_rw [hv_eq_t t]
          exact ((continuous_id (X := E)).sub continuous_const).const_smul
            (-MeanFieldLQ.riccati c (T - t))
        have h_fpc : Continuous (fpGenerator (fun r x ↦ -gradHam r x (gradient (u r) x)) ν φ t) :=
          ((continuous_gradient_of_boundedC2Test φ).inner hv_c).add
            (continuous_const.mul φ.continuous_laplacian)
        dsimp only [m]
        rw [coe_gaussianKernelFlow, integral_map hmap_t.aemeasurable h_fpc.aestronglyMeasurable]
        have h_v_int : Integrable (fun p : E × E ↦
            inner ℝ (gradient φ (a t p.1 + σ t • p.2))
              ((-MeanFieldLQ.riccati c (T - t)) • ((a t p.1 + σ t • p.2) - m₀))) μprod := by
          have hv_c : Continuous (fun x : E ↦ -gradHam t x (gradient (u t) x)) := by
            simp_rw [hv_eq_t t]
            exact ((continuous_id (X := E)).sub continuous_const).const_smul
              (-MeanFieldLQ.riccati c (T - t))
          have h_fpi := h_fp_int
          dsimp only [m] at h_fpi
          rw [coe_gaussianKernelFlow, integrable_map_measure h_fpc.aestronglyMeasurable
            hmap_t.aemeasurable] at h_fpi
          have hΔ_int :
              Integrable (fun p : E × E ↦ ν * Δ (φ : E → ℝ) (a t p.1 + σ t • p.2)) μprod :=
            ((integrable_const ((d : ℝ) * φ.bound₂)).mono'
              (φ.continuous_laplacian.measurable.comp hmap_t).aestronglyMeasurable
              (ae_of_all _ fun p ↦ φ.norm_laplacian_le _)).const_mul ν
          have heq_fp : (fun p : E × E ↦
              inner ℝ (gradient φ (a t p.1 + σ t • p.2))
                ((-MeanFieldLQ.riccati c (T - t)) • ((a t p.1 + σ t • p.2) - m₀))) =
              (fun p : E × E ↦
                fpGenerator (fun r x ↦ -gradHam r x (gradient (u r) x)) ν φ t
                  (a t p.1 + σ t • p.2) - ν * Δ (φ : E → ℝ) (a t p.1 + σ t • p.2)) := by
            funext p; dsimp only [fpGenerator]; rw [hv_eq_t t]; ring
          rw [heq_fp]
          exact h_fpi.sub hΔ_int
        have hΔ_int : Integrable (fun p : E × E ↦ ν * Δ (φ : E → ℝ) (a t p.1 + σ t • p.2)) μprod :=
          ((integrable_const ((d : ℝ) * φ.bound₂)).mono'
            (φ.continuous_laplacian.measurable.comp hmap_t).aestronglyMeasurable
            (ae_of_all _ fun p ↦ φ.norm_laplacian_le _)).const_mul ν
        have heq_fp₀ : ∀ p : E × E,
            fpGenerator (fun r x ↦ -gradHam r x (gradient (u r) x)) ν φ t
              (a t p.1 + σ t • p.2) =
              inner ℝ (gradient φ (a t p.1 + σ t • p.2))
                ((-MeanFieldLQ.riccati c (T - t)) • ((a t p.1 + σ t • p.2) - m₀)) +
                ν * Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) := by
          intro p; dsimp only [fpGenerator]; rw [hv_eq_t t]
        simp_rw [heq_fp₀]
        rw [integral_add h_v_int hΔ_int, integral_const_mul]
        have h_int_a : Integrable (fun p : E × E ↦
            inner ℝ (gradient φ (a t p.1 + σ t • p.2))
              ((-MeanFieldLQ.riccati c (T - t)) • (a t p.1 - m₀))) μprod := by
          have ha_t_cont : Continuous (a t) :=
            continuous_const.add (((continuous_id (X := E)).sub continuous_const).const_smul
              ((1 + c * (T - t)) / (1 + c * T)))
          have ha_mom : Integrable (fun x₀ : E ↦ ‖a t x₀ - m₀‖) μ0 := by
            refine ((hm₀_int.sub (integrable_const m₀)).norm.const_mul
              |(1 + c * (T - t)) / (1 + c * T)|).mono' ?_ (ae_of_all _ fun x₀ ↦ ?_)
            · exact (ha_t_cont.sub continuous_const).norm.aestronglyMeasurable
            · dsimp only [a]
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
                abs_abs, abs_of_nonneg (norm_nonneg _)]
              exact le_rfl
          refine ((ha_mom.comp_fst (ν := stdGaussian E)).const_mul
              (φ.bound₁ * |MeanFieldLQ.riccati c (T - t)|)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
          · exact (continuous_inner.measurable.comp
              (((continuous_gradient_of_boundedC2Test φ).measurable.comp hmap_t).prodMk
                ((((ha_t_cont.sub continuous_const).const_smul
                  (-MeanFieldLQ.riccati c (T - t))).comp
                  continuous_fst).measurable))).aestronglyMeasurable
          · rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
            calc ‖fderiv ℝ φ (a t p.1 + σ t • p.2)
                  ((-MeanFieldLQ.riccati c (T - t)) • (a t p.1 - m₀))‖
                ≤ ‖fderiv ℝ φ (a t p.1 + σ t • p.2)‖ *
                    ‖(-MeanFieldLQ.riccati c (T - t)) • (a t p.1 - m₀)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ φ.bound₁ * (|MeanFieldLQ.riccati c (T - t)| * ‖a t p.1 - m₀‖) := by
                  refine mul_le_mul (φ.le_bound₁ _) ?_ (norm_nonneg _) φ.nonneg₁
                  rw [norm_smul, Real.norm_eq_abs, abs_neg]
              _ = φ.bound₁ * |MeanFieldLQ.riccati c (T - t)| * ‖a t p.1 - m₀‖ := by ring
        have h_int_z : Integrable (fun p : E × E ↦
            (-MeanFieldLQ.riccati c (T - t)) *
              inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ t • p.2)) μprod := by
          have hz_norm : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
            (IsGaussian.integrable_id (μ := stdGaussian E)).norm
          refine ((hz_norm.comp_snd (μ := μ0)).const_mul
              (|MeanFieldLQ.riccati c (T - t)| * φ.bound₁ * |σ t|)).mono' ?_
              (ae_of_all _ fun p ↦ ?_)
          · exact ((continuous_inner.measurable.comp
              (((continuous_gradient_of_boundedC2Test φ).measurable.comp hmap_t).prodMk
                (measurable_snd.const_smul (σ t)))).const_mul _).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_neg, inner_gradient_eq_fderiv,
              ← Real.norm_eq_abs]
            calc |MeanFieldLQ.riccati c (T - t)| *
                  ‖fderiv ℝ φ (a t p.1 + σ t • p.2) (σ t • p.2)‖
                ≤ |MeanFieldLQ.riccati c (T - t)| *
                    (‖fderiv ℝ φ (a t p.1 + σ t • p.2)‖ * ‖σ t • p.2‖) := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ |MeanFieldLQ.riccati c (T - t)| * (φ.bound₁ * (|σ t| * ‖p.2‖)) := by
                  refine mul_le_mul_of_nonneg_left
                    (mul_le_mul (φ.le_bound₁ _)
                      (le_of_eq (by rw [norm_smul, Real.norm_eq_abs]))
                      (norm_nonneg _) φ.nonneg₁)
                    (abs_nonneg _)
              _ = |MeanFieldLQ.riccati c (T - t)| * φ.bound₁ * |σ t| * ‖p.2‖ := by ring
        have h_split_v : ∀ p : E × E,
            inner ℝ (gradient φ (a t p.1 + σ t • p.2))
              ((-MeanFieldLQ.riccati c (T - t)) • ((a t p.1 + σ t • p.2) - m₀)) =
              inner ℝ (gradient φ (a t p.1 + σ t • p.2))
                ((-MeanFieldLQ.riccati c (T - t)) • (a t p.1 - m₀)) +
                (-MeanFieldLQ.riccati c (T - t)) *
                  inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (σ t • p.2) := fun p ↦ by
          have hvec : (-MeanFieldLQ.riccati c (T - t)) • ((a t p.1 + σ t • p.2) - m₀) =
              (-MeanFieldLQ.riccati c (T - t)) • (a t p.1 - m₀) +
                (-MeanFieldLQ.riccati c (T - t)) • (σ t • p.2) := by
            module
          rw [hvec, inner_add_right]
          simp only [real_inner_smul_right]
        simp_rw [h_split_v]
        rw [integral_add h_int_a h_int_z, integral_const_mul]
      rw [h_fp_map, h_rhs_split, h_int_stein]
      have ha_id : ∀ x₀ : E, a' t x₀ = (-MeanFieldLQ.riccati c (T - t)) • (a t x₀ - m₀) := by
        intro x₀
        dsimp only [a', a, MeanFieldLQ.riccati]
        have hTt : 0 ≤ T - t := sub_nonneg.mpr ht.2
        have h1ct : 1 + c * (T - t) ≠ 0 := (by positivity : 0 < 1 + c * (T - t)).ne'
        rw [add_sub_cancel_left, smul_smul]
        congr 1
        field_simp [hden_pos.ne', h1ct]
      simp_rw [ha_id]
      have h_coeff : (σ' t / σ t) * σ t ^ 2 =
          (-MeanFieldLQ.riccati c (T - t)) * σ t ^ 2 + ν := by
        have hσt_sq : σ t ^ 2 = q t := by
          dsimp only [σ]
          rw [max_eq_right (hq_pos t (mem_Ioo.mpr ⟨by linarith, by linarith⟩)).le]
          exact Real.sq_sqrt (hq_pos t (mem_Ioo.mpr ⟨by linarith, by linarith⟩)).le
        have hTt : 0 ≤ T - t := sub_nonneg.mpr ht.2
        have h1ct : 1 + c * (T - t) ≠ 0 := (by positivity : 0 < 1 + c * (T - t)).ne'
        calc (σ' t / σ t) * σ t ^ 2 = σ t * σ' t := by field_simp [hσt_pos.ne']
          _ = q' t / 2 := by dsimp only [σ']; field_simp [hσt_pos.ne']
          _ = -MeanFieldLQ.riccati c (T - t) * q t + ν := by
              dsimp only [q', q, MeanFieldLQ.riccati]
              field_simp [hden_pos.ne', h1ct]
              ring
          _ = -MeanFieldLQ.riccati c (T - t) * σ t ^ 2 + ν := by rw [hσt_sq]
      have h_cancel :
          (σ' t / σ t) * (σ t ^ 2 * ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod) =
            (-MeanFieldLQ.riccati c (T - t)) *
              (σ t ^ 2 * ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod) +
              ν * ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod := by
        calc (σ' t / σ t) * (σ t ^ 2 *
                ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod)
            = ((σ' t / σ t) * σ t ^ 2) *
                ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod := by ring
          _ = ((-MeanFieldLQ.riccati c (T - t)) * σ t ^ 2 + ν) *
                ∫ p : E × E, Δ (φ : E → ℝ) (a t p.1 + σ t • p.2) ∂μprod := by rw [h_coeff]
          _ = _ := by ring
      linarith [h_cancel]
  refine ⟨⟨hm_init, hm_cont.continuousOn, hu_c2, hu_term, hu_hjb, hm_fp⟩,
    hm_mean, hm_mom, ?_⟩
  intro ρ β hρ0 hcont hderiv hint1 hint2 hint_pt
  let g : ℝ → ℝ := fun t ↦
    ∫ x, ((1 / 2 : ℝ) * ‖gradient (u t) x‖ ^ 2 - ν * Δ (u t) x +
      inner ℝ (gradient (u t) x) (β t x) + ν * Δ (u t) x) ∂(ρ t : Measure E)
  have h_pt_eq : ∀ t ∈ Ioo 0 T,
      g t = (∫ x, (1 / 2 : ℝ) * ‖β t x + gradient (u t) x‖ ^ 2 ∂(ρ t : Measure E)) -
        ∫ x, (1 / 2 : ℝ) * ‖β t x‖ ^ 2 ∂(ρ t : Measure E) := fun t ht ↦ by
    have hsub : (∫ x, (1 / 2 : ℝ) * ‖β t x + gradient (u t) x‖ ^ 2 ∂(ρ t : Measure E)) -
          ∫ x, (1 / 2 : ℝ) * ‖β t x‖ ^ 2 ∂(ρ t : Measure E) =
        ∫ x, ((1 / 2 : ℝ) * ‖β t x + gradient (u t) x‖ ^ 2 -
          (1 / 2 : ℝ) * ‖β t x‖ ^ 2) ∂(ρ t : Measure E) :=
      (integral_sub (hint_pt t ht).2 (hint_pt t ht).1).symm
    rw [hsub]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]
    rw [norm_add_sq_real (β t x) (gradient (u t) x), real_inner_comm (β t x) (gradient (u t) x)]
    ring
  have hg_ii : IntervalIntegrable g volume 0 T := by
    refine (hint2.sub hint1).congr_ae ?_
    have h_ae_ne : ∀ᵐ t ∂(volume.restrict (uIoc 0 T)), t ≠ T :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_uIoc, h_ae_ne] with t ht_mem hne
    rw [uIoc_of_le hT] at ht_mem
    exact (h_pt_eq t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩).symm
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv hg_ii
  have h_int_eq : (∫ t in (0 : ℝ)..T, g t) =
      (∫ t in (0 : ℝ)..T,
        ∫ x, (1 / 2 : ℝ) * ‖β t x + gradient (u t) x‖ ^ 2 ∂(ρ t : Measure E)) -
      (∫ t in (0 : ℝ)..T, ∫ x, (1 / 2 : ℝ) * ‖β t x‖ ^ 2 ∂(ρ t : Measure E)) := by
    rw [← intervalIntegral.integral_sub hint2 hint1]
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae_ne' : ∀ᵐ t ∂volume, t ≠ T := ae_iff.mpr (by simp)
    filter_upwards [h_ae_ne'] with t hne ht_mem
    rw [uIoc_of_le hT] at ht_mem
    exact h_pt_eq t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩
  rw [h_int_eq, hρ0] at h_ftc
  have h_term_eq : (∫ x, u T x ∂(ρ T : Measure E)) = ∫ x, G (m T) x ∂(ρ T : Measure E) :=
    integral_congr_ae (ae_of_all _ fun x ↦ hu_term x)
  rw [h_term_eq] at h_ftc
  linarith

end MultidimViscousLQC

end OptimizationDynamics.CoupledHJBFokkerPlanck
