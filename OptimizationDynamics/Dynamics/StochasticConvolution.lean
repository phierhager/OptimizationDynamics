/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.SpectralStability
public import OptimizationDynamics.Probability.ItoIntegral
public import OptimizationDynamics.Probability.WienerItoProcess
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonIntegral
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessGeneral
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.SDEGlobal
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Da Prato–Zabczyk Stochastic Convolution and Semilinear SPDE Mild Solutions

This module develops Hilbert-space stochastic convolutions
`W_A(t) = ∫₀ᵗ S(t - s) B dW(s)` driven by a countable family of orthogonal 1D filtered Brownian
motions `W : ℕ → ℝ≥0 → Ω → ℝ` and a `C₀`-semigroup `S : C0Semigroup ℝ H` on any real Hilbert
space `H` with a countable Hilbert basis `e : HilbertBasis ℕ ℝ H`, together with Banach
fixed-point well-posedness for semilinear SPDE mild solutions
`X(t) = S(t) x₀ + ∫₀ᵗ S(t - s) F(s, X(s)) ds + W_A(t)` ([pazy1983], Chapters 1 and 6;
[karatzasshreve1991], Chapter 3; Da Prato–Zabczyk, *Stochastic Equations in Infinite Dimensions*,
2nd ed., Cambridge, 2014, Chapters 4, 5, and 7).

*(Note: this module lives in `Dynamics` rather than `Probability` because `Probability` is a
`FOUNDATION_AREA` prohibited from importing `Dynamics.SpectralStability`. `daprato2014` is not
yet registered in `docs/references.bib`; citations use verified keys `pazy1983` and
`karatzasshreve1991`.)*

## Main definitions and results

* `IsCountableOrthoBrownian`: countable orthogonal filtered Brownian family `W : ℕ → ℝ≥0 → Ω → ℝ`.
* `infiniteWienerMeasure`, `infiniteWienerFiltration`, `infiniteWienerCoord`: canonical
  infinite-dimensional product Wiener space `ℕ → C(ℝ≥0, ℝ)` via `Measure.infinitePi`.
* `detPred`, `detPred_coeFn`, `detPred_band_norm_sq`: deterministic predictable integrand lift.
* `stochConv`: Da Prato–Zabczyk stochastic convolution `W_A(t) : Lp H 2 μ`.
* `stochConv_ito_isometry`: exact Itô isometry
  `‖W_A(t)‖² = ∫ s in Ioc 0 t, ∑' k, ‖S.op (t - s) (b k)‖²`.
* `stochConv_l2_bound` and `stochConv_uniform_l2_bound_of_expStable`.
* `stochConv_zero`, `stochConv_mean_zero`.
* `IsSPDEMildSolution`, `existsUnique_semilinear_spde_mild`: global existence, uniqueness, and
  explicit Bielecki stability estimate in `(x₀, W_noise)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral
open OptimizationDynamics
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Dynamics.StochasticConvolution

/-- Time measure alias for Bochner stochastic integration. -/
abbrev btMeasure : Measure ℝ≥0 := MathFin.ItoIntegralL2.timeMeasure

/-! ### 1. Orthogonal series in Hilbert spaces, `L²` helpers, and rank-1 embeddings -/

@[nolint unusedArguments]
private lemma lp_two_norm_sq_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq (f ω))

private lemma timeMeasure_Ioc_eq (t : ℝ≥0) :
    btMeasure (Set.Ioc (0 : ℝ≥0) t) = ENNReal.ofReal (t : ℝ) := by
  rw [btMeasure, MathFin.ItoIntegralL2.timeMeasure_Ioc]; simp

private lemma isFiniteMeasure_timeMeasureT (T : ℝ≥0) :
    IsFiniteMeasure (timeMeasureT T) :=
  ⟨by
    rw [timeMeasureT, Measure.restrict_apply_univ, timeMeasure_Ioc_eq]
    exact ENNReal.ofReal_lt_top⟩

private lemma semigroup_op_norm_le_Icc {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) {T r : ℝ}
    (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    ‖S.op r‖ ≤ M * Real.exp (max a 0 * T) :=
  (hG.2 r hr0).trans <| mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (le_max_left a 0) hr0).trans
      (mul_le_mul_of_nonneg_left hrT (le_max_right a 0))) hG.1.le

/-- Pairwise orthogonal family with summable squared norms is unconditionally summable in any
complete real Hilbert space, with exact Pythagorean norm identity. -/
lemma summable_of_pairwise_orthogonal {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : ι → E) (horth : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0)
    (hsum : Summable fun i ↦ ‖v i‖ ^ 2) :
    Summable v ∧ ‖∑' i, v i‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  classical
  have hfin_sq : ∀ s : Finset ι, ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq (v i)
    · intro j _ hji; exact horth hji.symm
    · intro hni; exact absurd hi hni
  have hsumm : Summable v := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hsum) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s₀, fun t hdisj ↦ ?_⟩
    have h1 := hfin_sq t
    have h2 : |∑ i ∈ t, ‖v i‖ ^ 2| < ε ^ 2 := by
      simpa [Real.norm_eq_abs] using hs₀ t hdisj
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
    nlinarith [norm_nonneg (∑ i ∈ t, v i)]
  have hnorm : ‖∑' i, v i‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 :=
    tendsto_nhds_unique (hsumm.hasSum.norm.pow 2) (hsum.hasSum.congr fun s ↦ (hfin_sq s).symm)
  exact ⟨hsumm, hnorm⟩

/-- Rank-1 continuous linear embedding `X ↦ (ω ↦ X(ω) • v)` from `Lp ℝ 2 μ` into `Lp H 2 μ`. -/
@[nolint unusedArguments]
def smulRightLpCLM {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v : H) :
    Lp ℝ 2 μ →L[ℝ] Lp H 2 μ :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).compLpL 2 μ

lemma smulRightLpCLM_coeFn {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v : H)
    (X : Lp ℝ 2 μ) :
    (smulRightLpCLM v X : Ω → H) =ᵐ[μ] fun ω ↦ X ω • v :=
  ContinuousLinearMap.coeFn_compLpL _ X

lemma inner_smulRightLpCLM {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u v : H) (X Y : Lp ℝ 2 μ) :
    ⟪smulRightLpCLM u X, smulRightLpCLM v Y⟫ = ⟪u, v⟫ * ⟪X, Y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (∫ ω, ⟪smulRightLpCLM u X ω, smulRightLpCLM v Y ω⟫ ∂μ) =
      ∫ ω, ⟪u, v⟫ * ⟪X ω, Y ω⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [smulRightLpCLM_coeFn u X, smulRightLpCLM_coeFn v Y] with ω hX hY
    rw [hX, hY, real_inner_smul_left, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
    ring
  rw [h1, integral_const_mul]

lemma norm_smulRightLpCLM {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : H) (X : Lp ℝ 2 μ) :
    ‖smulRightLpCLM v X‖ = ‖v‖ * ‖X‖ := by
  have hsq : ‖smulRightLpCLM v X‖ ^ 2 = (‖v‖ * ‖X‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_smulRightLpCLM,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]
  nlinarith [norm_nonneg (smulRightLpCLM v X), mul_nonneg (norm_nonneg v) (norm_nonneg X)]

@[nolint unusedArguments]
lemma integral_smulRightLpCLM {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : H) (X : Lp ℝ 2 μ) :
    ∫ ω, smulRightLpCLM v X ω ∂μ = (∫ ω, X ω ∂μ) • v := by
  rw [integral_congr_ae (smulRightLpCLM_coeFn v X), integral_smul_const]

/-! ### 2. Countable orthogonal Brownian family and deterministic predictable lifts -/

/-- A countable family `W : ℕ → ℝ≥0 → Ω → ℝ` of standard 1D filtered Brownian motions whose
Itô integrals against distinct coordinates are orthogonal in `L²(μ)`. -/
structure IsCountableOrthoBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (W : ℕ → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Prop where
  brownian : ∀ k : ℕ, IsFilteredPreBrownian (W k) ℱ μ
  measurable : ∀ k : ℕ, ∀ t : ℝ≥0, Measurable (W k t)
  continuous_eval : ∀ k : ℕ, ∀ ω : Ω, Continuous (fun t ↦ W k t ω)
  cross_integral_eq_zero : ∀ {j k : ℕ}, j ≠ k → ∀ (T t : ℝ≥0)
    (φ ψ : PredictableL2 μ ℱ T),
    ∫ ω, (itoProcessCLM (brownian j) T t (measurable j) φ ω) *
      (itoProcessCLM (brownian k) T t (measurable k) ψ ω) ∂μ = 0

/-- Canonical countable product path space `ℕ → C(ℝ≥0, ℝ)`. -/
abbrev InfiniteWienerPath := ℕ → C(ℝ≥0, ℝ)

/-- Canonical countable product Wiener measure on `ℕ → C(ℝ≥0, ℝ)`. -/
def infiniteWienerMeasure : Measure InfiniteWienerPath :=
  Measure.infinitePi (fun _ : ℕ ↦ wienerMeasure)

instance : IsProbabilityMeasure infiniteWienerMeasure := by
  dsimp only [infiniteWienerMeasure]; infer_instance

/-- Canonical product filtration on `ℕ → C(ℝ≥0, ℝ)`. -/
def infiniteWienerFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace InfiniteWienerPath) where
  seq t := ⨆ k : ℕ, (wienerFiltration t).comap (fun ω : InfiniteWienerPath ↦ ω k)
  mono' _ _ hst := iSup_mono fun _ ↦ MeasurableSpace.comap_mono (wienerFiltration.mono hst)
  le' t := iSup_le fun k ↦
    (MeasurableSpace.comap_mono (wienerFiltration.le t)).trans (measurable_pi_apply k).comap_le

/-- Coordinate `k` Brownian motion on `InfiniteWienerPath`. -/
def infiniteWienerCoord (k : ℕ) (t : ℝ≥0) (ω : InfiniteWienerPath) : ℝ := ω k t

lemma measurable_fst_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : Measurable[ℱ.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  refine Measurable.of_comap_le ?_
  rw [show NNReal.measurableSpace = borel ℝ≥0 from BorelSpace.measurable_eq,
    borel_eq_generateFrom_Ioi ℝ≥0, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  rw [show (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Set.Ioi a = Set.Ioi a ×ˢ (Set.univ : Set Ω) by
    ext ⟨x, y⟩; simp]
  exact MeasureTheory.measurableSet_predictable_Ioi_prod (i := a) MeasurableSet.univ

lemma exists_Lp_trim_of_memLp {α E : Type*} {m m0 : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : @Measure α m0} {f : α → E} {p : ℝ≥0∞}
    (hm : m ≤ m0) (hf : StronglyMeasurable[m] f) (hmem : MemLp (m0 := m0) f p μ) :
    let : MeasurableSpace α := m
    ∃ g : Lp E p (μ.trim hm), (g : α → E) =ᵐ[μ.trim hm] f := by
  let : MeasurableSpace α := m
  have hm' : MemLp f p (μ.trim hm) := by
    rw [memLp_iff, eLpNorm_trim hm hf]
    exact hmem.eLpNorm_lt_top
  exact ⟨hm'.toLp f, hm'.coeFn_toLp⟩

lemma detPred_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hgm : Measurable g) (hg_mem : MemLp g 2 (timeMeasureT T)) :
    ∃ f : PredictableL2 μ ℱ T,
      (f : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p : ℝ≥0 × Ω ↦ g p.1 := by
  have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ g p.1) :=
    (hgm.comp (measurable_fst_predictable ℱ)).stronglyMeasurable
  have hmp : MeasurePreserving (Prod.fst : ℝ≥0 × Ω → ℝ≥0)
      ((timeMeasureT T).prod μ) (timeMeasureT T) :=
    ⟨measurable_fst, by
      ext s hs
      rw [Measure.map_apply measurable_fst hs,
        show (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' s = s ×ˢ Set.univ by ext ⟨a, b⟩; simp,
        Measure.prod_prod, measure_univ, mul_one]⟩
  have hmem_prod : MemLp (fun p : ℝ≥0 × Ω ↦ g p.1) 2 ((timeMeasureT T).prod μ) :=
    hg_mem.comp_measurePreserving hmp
  exact exists_Lp_trim_of_memLp ℱ.predictable_le_prod hsm hmem_prod

/-- **Deterministic predictable integrand.** Lifts a Borel-measurable `g : ℝ≥0 → ℝ` in
`L²(timeMeasureT T)` to `PredictableL2 μ ℱ T`. -/
def detPred {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hgm : Measurable g) (hg_mem : MemLp g 2 (timeMeasureT T)) :
    PredictableL2 μ ℱ T :=
  (detPred_aux (μ := μ) (ℱ := ℱ) T g hgm hg_mem).choose

lemma detPred_coeFn {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hgm : Measurable g) (hg_mem : MemLp g 2 (timeMeasureT T)) :
    (detPred (μ := μ) (ℱ := ℱ) T g hgm hg_mem : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ g p.1 :=
  (detPred_aux (μ := μ) (ℱ := ℱ) T g hgm hg_mem).choose_spec

lemma detPred_band_norm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (htT : t ≤ T)
    (g : ℝ≥0 → ℝ) (hgm : Measurable g) (hg_mem : MemLp g 2 (timeMeasureT T)) :
    ∫ z in (Set.Ioc 0 t ×ˢ (Set.univ : Set Ω)),
        (detPred (μ := μ) (ℱ := ℱ) T g hgm hg_mem z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (g s) ^ 2 ∂btMeasure := by
  have hae := (detPred_coeFn (μ := μ) (ℱ := ℱ) T g hgm hg_mem).filter_mono
    (ae_restrict_le (μ := trimMeasureT (μ := μ) T ℱ) (s := Set.Ioc 0 t ×ˢ Set.univ))
  rw [integral_congr_ae (hae.mono fun p hp ↦ congrArg (· ^ 2) hp)]
  have hband : MeasurableSet[ℱ.predictable] (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ
  have hsm_sq : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (g p.1) ^ 2) :=
    ((hgm.comp (measurable_fst_predictable ℱ)).pow_const 2).stronglyMeasurable
  have h1 : ∫ a : ℝ≥0 × Ω, (g a.1) ^ 2 ∂((trimMeasureT (μ := μ) T ℱ).restrict
        (Set.Ioc 0 t ×ˢ Set.univ)) =
      ∫ a : ℝ≥0 × Ω, (g a.1) ^ 2 ∂(((timeMeasureT T).prod μ).restrict
        (Set.Ioc 0 t ×ˢ Set.univ)) := by
    rw [trimMeasureT, restrict_trim ℱ.predictable_le_prod ((timeMeasureT T).prod μ) hband]
    exact (integral_trim ℱ.predictable_le_prod hsm_sq).symm
  rw [h1]
  have hprod_eq : ((timeMeasureT T).prod μ).restrict (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)) =
      (btMeasure.restrict (Set.Ioc 0 t)).prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
  rw [hprod_eq]
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ (g p.1) ^ 2)
      ((btMeasure.restrict (Set.Ioc 0 t)).prod μ) := by
    have hmp : MeasurePreserving (Prod.fst : ℝ≥0 × Ω → ℝ≥0)
        ((btMeasure.restrict (Set.Ioc 0 t)).prod μ) (btMeasure.restrict (Set.Ioc 0 t)) :=
      ⟨measurable_fst, by
        ext s hs
        rw [Measure.map_apply measurable_fst hs,
          show (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' s = s ×ˢ Set.univ by ext ⟨a, b⟩; simp,
          Measure.prod_prod, measure_univ, mul_one]⟩
    have hg_r : MemLp g 2 (btMeasure.restrict (Set.Ioc 0 t)) := by
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
      exact hg_mem.restrict _
    exact (hg_r.comp_measurePreserving hmp).integrable_sq
  rw [integral_prod _ hint]
  simp

/-- Helper converting `∫ s in Set.Ioc (0 : ℝ≥0) t, f (s : ℝ) ∂btMeasure` to
`∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x ∂volume`. -/
lemma setIntegral_btMeasure_eq_volume {t : ℝ≥0} (f : ℝ → ℝ)
    (hfm : AEStronglyMeasurable f volume) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, f (s : ℝ) ∂btMeasure =
      ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x := by
  have hemb := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) btMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [btMeasure,
      show MathFin.ItoIntegralL2.timeMeasure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume from rfl]
    exact hemb.map_comap volume
  have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
    fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hres : (Measure.map ((↑) : ℝ≥0 → ℝ) btMeasure).restrict (Set.Ioc 0 (t : ℝ)) =
      volume.restrict (Set.Ioc 0 (t : ℝ)) := by
    rw [hmap, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have hpre : ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) btMeasure) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, f (s : ℝ) ∂btMeasure := by
    rw [setIntegral_map (s := Set.Ioc (0 : ℝ) (t : ℝ)) measurableSet_Ioc
        (hfm.mono_measure (by rw [hmap]; exact Measure.restrict_le_self))
        hemb.measurable.aemeasurable,
      show NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t by
        ext s; simp [NNReal.coe_pos]]
  rw [← hpre, hres]

/-! ### 3. Da Prato–Zabczyk Hilbert-space stochastic convolution -/

section StochConv

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Deterministic mode kernel `s ↦ if s ≤ t then ⟪S.op (t - s) (b k), e j⟫ else 0`. -/
def convKernel (S : C0Semigroup ℝ H) (e : HilbertBasis ℕ ℝ H) (b : ℕ → H)
    (t : ℝ≥0) (k j : ℕ) (s : ℝ≥0) : ℝ :=
  if s ≤ t then ⟪S.op ((t : ℝ) - (s : ℝ)) (b k), e j⟫ else 0

omit [CompleteSpace H] in
lemma convKernel_measurable (S : C0Semigroup ℝ H) (e : HilbertBasis ℕ ℝ H) (b : ℕ → H)
    (t : ℝ≥0) (k j : ℕ) : Measurable (convKernel S e b t k j) := by
  have hcont : ContinuousOn (fun s : ℝ≥0 ↦ ⟪S.op ((t : ℝ) - (s : ℝ)) (b k), e j⟫) (Set.Iic t) :=
    ((S.strong_continuous (b k)).comp (continuous_const.sub NNReal.continuous_coe).continuousOn
      fun s hs ↦ sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)).inner continuousOn_const
  exact hcont.measurable_piecewise continuousOn_const measurableSet_Iic

omit [CompleteSpace H] in
lemma convKernel_memLp {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) {T t : ℝ≥0} (htT : t ≤ T) (k j : ℕ) :
    MemLp (convKernel S e b t k j) 2 (timeMeasureT T) := by
  have := isFiniteMeasure_timeMeasureT T
  let C : ℝ := M * Real.exp (max a 0 * (T : ℝ)) * ‖b k‖
  have hbd : ∀ s : ℝ≥0, ‖convKernel S e b t k j s‖ ≤ C := fun s ↦ by
    dsimp only [convKernel]
    split_ifs with hst
    · rw [Real.norm_eq_abs]
      calc |⟪S.op ((t : ℝ) - (s : ℝ)) (b k), e j⟫|
          ≤ ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ * ‖e j‖ := abs_real_inner_le_norm _ _
        _ = ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ := by rw [e.orthonormal.1 j, mul_one]
        _ ≤ ‖S.op ((t : ℝ) - (s : ℝ))‖ * ‖b k‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C := mul_le_mul_of_nonneg_right
            (semigroup_op_norm_le_Icc S hG (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
              ((sub_le_self _ s.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT))) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hG.1.le (Real.exp_pos _).le) (norm_nonneg _)
  exact MemLp.of_bound (convKernel_measurable S e b t k j).aestronglyMeasurable C
    (ae_of_all _ hbd)

/-- Single `(k, j)` mode term `smulRightLpCLM (e j) (∫₀ᵗ ⟪S(t - s)(b k), e j⟫ dW_k(s))`
of the stochastic convolution in `Lp H 2 μ`. -/
def stochConvTerm {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hW : IsCountableOrthoBrownian W ℱ μ)
    (T t : ℝ≥0) (htT : t ≤ T) (p : ℕ × ℕ) : Lp H 2 μ :=
  smulRightLpCLM (e p.2)
    (itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1)
      (detPred (μ := μ) (ℱ := ℱ) T (convKernel S e b t p.1 p.2)
        (convKernel_measurable S e b t p.1 p.2)
        (convKernel_memLp S hG e b htT p.1 p.2)))

/-- Pairwise orthogonality of all `(k, j)` terms of `stochConvTerm` in `Lp H 2 μ`. -/
lemma stochConvTerm_pairwise_orthogonal {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hW : IsCountableOrthoBrownian W ℱ μ)
    (T t : ℝ≥0) (htT : t ≤ T) :
    Pairwise fun p q : ℕ × ℕ ↦
      ⟪stochConvTerm S hG e b hW T t htT p, stochConvTerm S hG e b hW T t htT q⟫ = 0 := by
  intro p q hpq
  dsimp only [stochConvTerm]
  rw [inner_smulRightLpCLM]
  by_cases hj : p.2 = q.2
  · have hk : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h hj)
    let φ := detPred (μ := μ) (ℱ := ℱ) T (convKernel S e b t p.1 p.2)
      (convKernel_measurable S e b t p.1 p.2)
      (convKernel_memLp S hG e b htT p.1 p.2)
    let ψ := detPred (μ := μ) (ℱ := ℱ) T (convKernel S e b t q.1 q.2)
      (convKernel_measurable S e b t q.1 q.2)
      (convKernel_memLp S hG e b htT q.1 q.2)
    have h0 : ⟪itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) φ,
        itoProcessCLM (hW.brownian q.1) T t (hW.measurable q.1) ψ⟫ = 0 := by
      rw [L2.inner_def]
      have hc : (∫ ω, ⟪itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) φ ω,
            itoProcessCLM (hW.brownian q.1) T t (hW.measurable q.1) ψ ω⟫ ∂μ) =
          ∫ ω, itoProcessCLM (hW.brownian p.1) T t (hW.measurable p.1) φ ω *
            itoProcessCLM (hW.brownian q.1) T t (hW.measurable q.1) ψ ω ∂μ :=
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      rw [hc]
      exact hW.cross_integral_eq_zero hk T t φ ψ
    rw [h0, mul_zero]
  · rw [e.orthonormal.2 hj, zero_mul]

/-- Exact squared norm of a single `(k, j)` mode term. -/
lemma stochConvTerm_norm_sq {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hW : IsCountableOrthoBrownian W ℱ μ)
    (T t : ℝ≥0) (htT : t ≤ T) (p : ℕ × ℕ) :
    ‖stochConvTerm S hG e b hW T t htT p‖ ^ 2 =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (convKernel S e b t p.1 p.2 s) ^ 2 ∂btMeasure := by
  dsimp only [stochConvTerm]
  rw [norm_smulRightLpCLM, e.orthonormal.1 p.2, one_mul,
    itoProcessCLM_norm_sq (hW.brownian p.1) htT (hW.measurable p.1),
    detPred_band_norm_sq htT]

omit [CompleteSpace H] in
private lemma parseval_convKernel {S : C0Semigroup ℝ H} {e : HilbertBasis ℕ ℝ H} {b : ℕ → H}
    {t s : ℝ≥0} (hs : s ≤ t) (k : ℕ) :
    Summable (fun j : ℕ ↦ (convKernel S e b t k j s) ^ 2) ∧
      (∑' j : ℕ, (convKernel S e b t k j s) ^ 2) = ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 := by
  have hrepr : ∀ j : ℕ, (e.repr (S.op ((t : ℝ) - (s : ℝ)) (b k))) j =
      convKernel S e b t k j s := fun j ↦ by
    dsimp only [convKernel]; rw [ite_eq_left hs, e.repr_apply_apply]; exact real_inner_comm _ _
  have hs' := (lp.memℓp (e.repr (S.op ((t : ℝ) - (s : ℝ)) (b k)))).summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hps : Summable (fun j : ℕ ↦ (convKernel S e b t k j s) ^ 2) :=
    hs'.congr fun j ↦ by simp [hrepr, Real.norm_eq_abs, sq_abs]
  have hnorm := e.repr.norm_map (S.op ((t : ℝ) - (s : ℝ)) (b k))
  have htsum : (∑' j : ℕ, (convKernel S e b t k j s) ^ 2) =
      ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (e.repr (S.op ((t : ℝ) - (s : ℝ)) (b k)))
    simpa [hrepr, Real.norm_eq_abs, sq_abs, hnorm] using this.symm
  exact ⟨hps, htsum⟩

/-- Exact summability and energy identity for the `(k, j)` mode family of `stochConv`. -/
lemma stochConvTerm_summable {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hb : Summable fun k ↦ ‖b k‖ ^ 2)
    (hW : IsCountableOrthoBrownian W ℱ μ) (T t : ℝ≥0) (htT : t ≤ T) :
    Summable (stochConvTerm S hG e b hW T t htT) ∧
      Summable (fun p : ℕ × ℕ ↦ ‖stochConvTerm S hG e b hW T t htT p‖ ^ 2) ∧
      (∑' p : ℕ × ℕ, ‖stochConvTerm S hG e b hW T t htT p‖ ^ 2) =
        ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2
          ∂btMeasure := by
  let B : ℝ := M * Real.exp (max a 0 * (T : ℝ))
  have hB_nn : 0 ≤ B := mul_nonneg hG.1.le (Real.exp_pos _).le
  have hnorm_k_le : ∀ k : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
      ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 ≤ B ^ 2 * ‖b k‖ ^ 2 := fun k s hs ↦ by
    have hn : ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ≤ B * ‖b k‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul_of_nonneg_right
          (semigroup_op_norm_le_Icc S hG (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))
            ((sub_le_self _ s.coe_nonneg).trans (NNReal.coe_le_coe.mpr htT))) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
  have hcm_k : ∀ k : ℕ, ContinuousOn
      (fun s : ℝ≥0 ↦ ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2) (Set.Iic t) := fun k ↦
    (((S.strong_continuous (b k)).comp (continuous_const.sub NNReal.continuous_coe).continuousOn
      fun s hs ↦ sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)).norm).pow 2
  have hfin_k : ∀ k : ℕ, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t,
      ENNReal.ofReal (‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2) ∂btMeasure) ≠ ⊤ := fun k ↦ by
    refine ne_top_of_le_ne_top ?_
      (setLIntegral_mono' measurableSet_Ioc fun s hs ↦
        ENNReal.ofReal_le_ofReal (hnorm_k_le k s hs))
    rw [setLIntegral_const, timeMeasure_Ioc_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hlint_mode : ∀ k : ℕ,
      (∑' j : ℕ, ENNReal.ofReal (‖stochConvTerm S hG e b hW T t htT (k, j)‖ ^ 2)) =
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) t,
          ENNReal.ofReal (‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2) ∂btMeasure := fun k ↦ by
    have hof : ∀ j : ℕ, ENNReal.ofReal (‖stochConvTerm S hG e b hW T t htT (k, j)‖ ^ 2) =
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ENNReal.ofReal ((convKernel S e b t k j s) ^ 2)
          ∂btMeasure := fun j ↦ by
      rw [stochConvTerm_norm_sq]
      refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)
      dsimp only [IntegrableOn]
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
      exact (convKernel_memLp S hG e b htT k j).integrable_sq.restrict
    simp_rw [hof]
    rw [← lintegral_tsum fun j ↦
      (((convKernel_measurable S e b t k j).pow_const 2).ennreal_ofReal).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    obtain ⟨hps, htp⟩ := parseval_convKernel (S := S) (e := e) (b := b) hs.2 k
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hps, htp]
  have hmode_eq : ∀ k : ℕ,
      (∑' j : ℕ, ‖stochConvTerm S hG e b hW T t htT (k, j)‖ ^ 2) =
        ∫ s in Set.Ioc (0 : ℝ≥0) t, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2
          ∂btMeasure := fun k ↦ by
    have hfin_j : ∀ j : ℕ, ENNReal.ofReal (‖stochConvTerm S hG e b hW T t htT (k, j)‖ ^ 2) ≠ ⊤ :=
      fun _ ↦ ENNReal.ofReal_ne_top
    have h1 := (ENNReal.tsum_toReal_eq hfin_j).symm
    simp_rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    rw [h1, hlint_mode k, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (((hcm_k k).mono Set.Ioc_subset_Iic_self).aestronglyMeasurable measurableSet_Ioc)]
  have hsum_k : Summable fun k : ℕ ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 ∂btMeasure := by
    have hfin_m : IsFiniteMeasure (btMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc_eq]; exact ENNReal.ofReal_lt_top⟩
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hb.mul_left (B ^ 2 * (t : ℝ)))
    have hI : IntegrableOn (fun s : ℝ≥0 ↦ ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2)
        (Set.Ioc 0 t) btMeasure :=
      (integrable_const (B ^ 2 * ‖b k‖ ^ 2)).mono'
        (((hcm_k k).mono Set.Ioc_subset_Iic_self).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hnorm_k_le k s hs)
    calc ∫ s in Set.Ioc (0 : ℝ≥0) t, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 ∂btMeasure
        ≤ ∫ _ in Set.Ioc (0 : ℝ≥0) t, B ^ 2 * ‖b k‖ ^ 2 ∂btMeasure :=
          setIntegral_mono_on hI (integrable_const _) measurableSet_Ioc (hnorm_k_le k)
      _ = B ^ 2 * (t : ℝ) * ‖b k‖ ^ 2 := by simp [Measure.real, timeMeasure_Ioc_eq]; ring
  have hsumm_sq : Summable fun p : ℕ × ℕ ↦ ‖stochConvTerm S hG e b hW T t htT p‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
      ⟨fun k ↦ (ENNReal.summable_toReal (hlint_mode k ▸ hfin_k k)).congr
          fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _),
       by simpa only [hmode_eq] using hsum_k⟩
  have htsum_eq : (∑' p : ℕ × ℕ, ‖stochConvTerm S hG e b hW T t htT p‖ ^ 2) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2
        ∂btMeasure := by
    rw [hsumm_sq.tsum_prod]
    simp_rw [hmode_eq]
    have hl_k : ∀ k : ℕ,
        (∫ s in Set.Ioc (0 : ℝ≥0) t, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 ∂btMeasure) =
          (∫⁻ s in Set.Ioc (0 : ℝ≥0) t,
            ENNReal.ofReal (‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2)
            ∂btMeasure).toReal := fun k ↦
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (((hcm_k k).mono Set.Ioc_subset_Iic_self).aestronglyMeasurable measurableSet_Ioc)
    simp_rw [hl_k]
    rw [← ENNReal.tsum_toReal_eq hfin_k,
      ← lintegral_tsum fun k ↦
        (((hcm_k k).mono Set.Ioc_subset_Iic_self).aestronglyMeasurable measurableSet_Ioc
          |>.aemeasurable.ennreal_ofReal)]
    have hsm_tsum : AEStronglyMeasurable
        (fun s : ℝ≥0 ↦ ∑' k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2)
        (btMeasure.restrict (Set.Ioc 0 t)) :=
      AEStronglyMeasurable.tsum fun k ↦
        ((hcm_k k).mono Set.Ioc_subset_Iic_self).aestronglyMeasurable measurableSet_Ioc
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      hsm_tsum]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsk : Summable fun k : ℕ ↦ ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ hnorm_k_le k s hs) (hb.mul_left _)
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsk).symm
  exact ⟨(summable_of_pairwise_orthogonal _
    (stochConvTerm_pairwise_orthogonal S hG e b hW T t htT) hsumm_sq).1, hsumm_sq, htsum_eq⟩

/-- **Da Prato–Zabczyk Hilbert-space stochastic convolution**
`W_A(t) = ∫₀ᵗ S(t - s) B dW(s) ∈ Lp H 2 μ`. -/
def stochConv {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hW : IsCountableOrthoBrownian W ℱ μ)
    (T t : ℝ≥0) (htT : t ≤ T) : Lp H 2 μ :=
  ∑' p : ℕ × ℕ, stochConvTerm S hG e b hW T t htT p

/-- **Exact Da Prato–Zabczyk Itô isometry**
([pazy1983], [karatzasshreve1991]; Da Prato–Zabczyk 2014, Proposition 4.20 / Theorem 5.2):
`‖W_A(t)‖² = ∫ s in Ioc 0 t, ∑' k, ‖S(t - s)(b k)‖²`.
Adapted; differs from [pazy1983] in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 1 (Hilbert-space stochastic convolution Itô isometry)"
  (relation := adapted)]
theorem stochConv_ito_isometry {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hb : Summable fun k ↦ ‖b k‖ ^ 2)
    (hW : IsCountableOrthoBrownian W ℱ μ) (T t : ℝ≥0) (htT : t ≤ T) :
    ‖stochConv S hG e b hW T t htT‖ ^ 2 =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2
        ∂btMeasure := by
  obtain ⟨_, hsq, htsum⟩ := stochConvTerm_summable S hG e b hb hW T t htT
  exact (summable_of_pairwise_orthogonal _
    (stochConvTerm_pairwise_orthogonal S hG e b hW T t htT) hsq).2.trans htsum

/-- **Quantitative `L²` growth bound** for the stochastic convolution:
`‖W_A(t)‖² ≤ M² * (∫₀ᵗ e^{2 a s} ds) * ∑' k, ‖b k‖²`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 1 (Exponential growth bound for stochastic convolution)"
  (relation := adapted)]
theorem stochConv_l2_bound {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hb : Summable fun k ↦ ‖b k‖ ^ 2)
    (hW : IsCountableOrthoBrownian W ℱ μ) (T t : ℝ≥0) (htT : t ≤ T) :
    ‖stochConv S hG e b hW T t htT‖ ^ 2 ≤
      M ^ 2 * (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (2 * a * (s : ℝ)) ∂btMeasure) *
        ∑' k : ℕ, ‖b k‖ ^ 2 := by
  rw [stochConv_ito_isometry S hG e b hb hW T t htT]
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
      (∑' k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2) ≤
        M ^ 2 * Real.exp (2 * a * ((t : ℝ) - (s : ℝ))) * ∑' k : ℕ, ‖b k‖ ^ 2 := fun s hs ↦ by
    have hle : ∀ k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2 ≤
        M ^ 2 * Real.exp (2 * a * ((t : ℝ) - (s : ℝ))) * ‖b k‖ ^ 2 := fun k ↦ by
      have hn : ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ≤
          M * Real.exp (a * ((t : ℝ) - (s : ℝ))) * ‖b k‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hG.2 _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2)))
            (norm_nonneg _))
      calc ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2
          ≤ (M * Real.exp (a * ((t : ℝ) - (s : ℝ))) * ‖b k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = M ^ 2 * (Real.exp (a * ((t : ℝ) - (s : ℝ)))) ^ 2 * ‖b k‖ ^ 2 := by ring
        _ = M ^ 2 * Real.exp (2 * a * ((t : ℝ) - (s : ℝ))) * ‖b k‖ ^ 2 := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    exact ((Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (hb.mul_left _)).tsum_le_tsum
      hle (hb.mul_left _)).trans_eq tsum_mul_left
  have hfin : IsFiniteMeasure (btMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc_eq]; exact ENNReal.ofReal_lt_top⟩
  have hrhs_int : IntegrableOn
      (fun s : ℝ≥0 ↦ M ^ 2 * Real.exp (2 * a * ((t : ℝ) - (s : ℝ))) * ∑' k : ℕ, ‖b k‖ ^ 2)
      (Set.Ioc 0 t) btMeasure :=
    (integrable_const (M ^ 2 * Real.exp (2 * max a 0 * (t : ℝ)) * ∑' k : ℕ, ‖b k‖ ^ 2)).mono'
      ((((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub NNReal.continuous_coe)))).mul
          continuous_const).aestronglyMeasurable).restrict)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hnn : 0 ≤ M ^ 2 * Real.exp (2 * a * ((t : ℝ) - (s : ℝ))) * ∑' k : ℕ, ‖b k‖ ^ 2 :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            (tsum_nonneg fun _ ↦ sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have h1 : 2 * a * ((t : ℝ) - (s : ℝ)) ≤ 2 * max a 0 * (t : ℝ) := by
          have h2 : a * ((t : ℝ) - (s : ℝ)) ≤ max a 0 * (t : ℝ) :=
            (mul_le_mul_of_nonneg_right (le_max_left a 0)
              (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))).trans
              (mul_le_mul_of_nonneg_left (sub_le_self _ s.coe_nonneg) (le_max_right a 0))
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (sq_nonneg M))
          (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hlhs_int : IntegrableOn
      (fun s : ℝ≥0 ↦ ∑' k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2)
      (Set.Ioc 0 t) btMeasure :=
    hrhs_int.mono'
      (AEStronglyMeasurable.tsum fun k ↦
        ((((S.strong_continuous (b k)).comp
          (continuous_const.sub NNReal.continuous_coe).continuousOn
          fun s hs ↦ sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)).norm).pow 2).mono
          Set.Ioc_subset_Iic_self |>.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hpt s hs)
  have hrev : ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (2 * a * ((t : ℝ) - (s : ℝ)))
        ∂btMeasure =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (2 * a * (s : ℝ)) ∂btMeasure := by
    rw [setIntegral_btMeasure_eq_volume (fun x ↦ Real.exp (2 * a * ((t : ℝ) - x)))
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          |>.aestronglyMeasurable),
      setIntegral_btMeasure_eq_volume (fun x ↦ Real.exp (2 * a * x))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable),
      ← intervalIntegral.integral_of_le t.coe_nonneg,
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ Real.exp (2 * a * x)) (t : ℝ) (a := 0) (b := (t : ℝ))
  calc ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖S.op ((t : ℝ) - (s : ℝ)) (b k)‖ ^ 2
          ∂btMeasure
      ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t,
          M ^ 2 * Real.exp (2 * a * ((t : ℝ) - (s : ℝ))) * ∑' k : ℕ, ‖b k‖ ^ 2
          ∂btMeasure := setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc hpt
    _ = M ^ 2 * (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (2 * a * ((t : ℝ) - (s : ℝ)))
          ∂btMeasure) * ∑' k : ℕ, ‖b k‖ ^ 2 := by
        rw [integral_mul_const, integral_const_mul]
    _ = M ^ 2 * (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (2 * a * (s : ℝ)) ∂btMeasure) *
          ∑' k : ℕ, ‖b k‖ ^ 2 := by rw [hrev]

/-- **Uniform-in-time `L²` bound under exponential stability** (`‖S(t)‖ ≤ M e^{-ω t}`, `ω > 0`):
`‖W_A(t)‖² ≤ (M² / (2 ω)) * ∑' k, ‖b k‖²` for all `0 ≤ t ≤ T`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 1 (Uniform L² bound under exponential stability)"
  (relation := adapted)]
theorem stochConv_uniform_l2_bound_of_expStable {M ω : ℝ} (hω : 0 < ω)
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M (-ω))
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hb : Summable fun k ↦ ‖b k‖ ^ 2)
    (hW : IsCountableOrthoBrownian W ℱ μ) (T t : ℝ≥0) (htT : t ≤ T) :
    ‖stochConv S hG e b hW T t htT‖ ^ 2 ≤ (M ^ 2 / (2 * ω)) * ∑' k : ℕ, ‖b k‖ ^ 2 := by
  refine (stochConv_l2_bound S hG e b hb hW T t htT).trans ?_
  have hint_eq : (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (2 * (-ω) * (s : ℝ)) ∂btMeasure) =
      (1 - Real.exp (-2 * ω * (t : ℝ))) / (2 * ω) := by
    rw [setIntegral_btMeasure_eq_volume (fun x ↦ Real.exp (2 * (-ω) * x))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable),
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun u : ℝ ↦ -(Real.exp (-2 * ω * u) / (2 * ω)))
          (Real.exp (2 * (-ω) * x)) x := fun x _ ↦ by
      have h1 := (((hasDerivAt_id x).const_mul (-2 * ω)).exp).div_const (2 * ω) |>.neg
      have heq : -(Real.exp (-2 * ω * id x) * (-2 * ω * 1) / (2 * ω)) =
          Real.exp (2 * (-ω) * x) := by
        simp only [id_eq, mul_one]; field_simp [hω.ne']
      exact heq ▸ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp; ring
  rw [hint_eq]
  have hle1 : (1 - Real.exp (-2 * ω * (t : ℝ))) / (2 * ω) ≤ 1 / (2 * ω) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * ω * (t : ℝ))]) (by positivity)
  have hb_nn : 0 ≤ ∑' k : ℕ, ‖b k‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  calc M ^ 2 * ((1 - Real.exp (-2 * ω * (t : ℝ))) / (2 * ω)) * ∑' k : ℕ, ‖b k‖ ^ 2
      ≤ M ^ 2 * (1 / (2 * ω)) * ∑' k : ℕ, ‖b k‖ ^ 2 := by gcongr
    _ = (M ^ 2 / (2 * ω)) * ∑' k : ℕ, ‖b k‖ ^ 2 := by ring

/-- At `t = 0`, the stochastic convolution vanishes identically in `Lp H 2 μ`. -/
theorem stochConv_zero {M a : ℝ} (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (e : HilbertBasis ℕ ℝ H) (b : ℕ → H) (hb : Summable fun k ↦ ‖b k‖ ^ 2)
    (hW : IsCountableOrthoBrownian W ℱ μ) (T : ℝ≥0) :
    stochConv S hG e b hW T 0 zero_le = 0 := by
  have h := stochConv_ito_isometry S hG e b hb hW T 0 zero_le
  simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (stochConv S hG e b hW T 0 zero_le)])

/-! ### 4. Semilinear SPDE mild solutions via Bielecki weighted Banach contraction -/

/-- A mild solution `X ∈ C([0, T], L²(μ; H))` to the semilinear SPDE with additive noise
`dX(t) = (A X(t) + F(t, X(t))) dt + B dW(t)`, `X(0) = x₀`. -/
def IsSPDEMildSolution (S : C0Semigroup ℝ H) (T : ℝ≥0)
    (F : ℝ → Lp H 2 μ → Lp H 2 μ) (x₀ : Lp H 2 μ)
    (W_noise : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ))
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
    X t = (S.op t.1).compLpL 2 μ x₀ +
      (∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) +
      W_noise t

private def bieleckiMap (T : ℝ≥0) (γ : ℝ) :
    C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) ≃L[ℝ] C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) where
  toFun X := ⟨fun t ↦ Real.exp (-γ * t.1) • X t,
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul X.continuous)⟩
  invFun Y := ⟨fun t ↦ Real.exp (γ * t.1) • Y t,
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul Y.continuous)⟩
  left_inv X := by ext t; simp [smul_smul, ← Real.exp_add]
  right_inv Y := by ext t; simp [smul_smul, ← Real.exp_add]
  map_add' X Y := by ext t; simp [smul_add]
  map_smul' c X := by ext t; simp [smul_comm c]
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul continuous_eval
  continuous_invFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul continuous_eval

omit [IsProbabilityMeasure μ] in
private lemma tendsto_compLpL_semigroup {M a T : ℝ} (S : C0Semigroup ℝ H)
    (hG : S.HasGrowthBound M a) (y : Lp H 2 μ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {f : ι → ℝ} {r : ℝ} (hf_lim : Tendsto f l (𝓝 r))
    (hf_in : ∀ᶠ i in l, 0 ≤ f i ∧ f i ≤ T) (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    Tendsto (fun i ↦ (S.op (f i)).compLpL 2 μ y) l (𝓝 ((S.op r).compLpL 2 μ y)) := by
  let B : ℝ := M * Real.exp (max a 0 * T)
  have hsq : Tendsto (fun i ↦ ‖(S.op (f i)).compLpL 2 μ y - (S.op r).compLpL 2 μ y‖ ^ 2)
      l (𝓝 0) := by
    have hrew : ∀ i, ‖(S.op (f i)).compLpL 2 μ y - (S.op r).compLpL 2 μ y‖ ^ 2 =
        ∫ ω, ‖S.op (f i) (y ω) - S.op r (y ω)‖ ^ 2 ∂μ := fun i ↦ by
      rw [lp_two_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((S.op (f i)).compLpL 2 μ y) ((S.op r).compLpL 2 μ y),
        ContinuousLinearMap.coeFn_compLpL (S.op (f i)) y,
        ContinuousLinearMap.coeFn_compLpL (S.op r) y] with ω hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    simp_rw [hrew]
    have hy2 : Integrable (fun ω ↦ ‖y ω‖ ^ 2) μ := by
      simpa using (Lp.memLp y).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (2 * B) ^ 2 * ‖y ω‖ ^ 2)
      (Eventually.of_forall fun i ↦
        ((Lp.aestronglyMeasurable ((S.op (f i)).compLpL 2 μ y -
          (S.op r).compLpL 2 μ y)).norm.pow 2).congr (by
            filter_upwards [Lp.coeFn_sub ((S.op (f i)).compLpL 2 μ y) ((S.op r).compLpL 2 μ y),
              ContinuousLinearMap.coeFn_compLpL (S.op (f i)) y,
              ContinuousLinearMap.coeFn_compLpL (S.op r) y] with ω hs h1 h2
            simp only [Pi.pow_apply]; rw [hs, Pi.sub_apply, h1, h2]))
      (hf_in.mono fun i ⟨hi0, hiT⟩ ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖S.op (f i) (y ω) - S.op r (y ω)‖ ≤ 2 * B * ‖y ω‖ := by
          have hb1 := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (semigroup_op_norm_le_Icc S hG hi0 hiT) (norm_nonneg (y ω)))
          have hb2 := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (semigroup_op_norm_le_Icc S hG hr0 hrT) (norm_nonneg (y ω)))
          linarith [norm_sub_le (S.op (f i) (y ω)) (S.op r (y ω))]
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring))
      (hy2.const_mul ((2 * B) ^ 2))
      (ae_of_all _ fun ω ↦ by
        have hc := ((S.strong_continuous (y ω)).continuousWithinAt hr0).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf_lim
            (hf_in.mono fun _ h ↦ h.1))
        simpa using ((hc.sub (tendsto_const_nhds (x := S.op r (y ω)))).norm).pow 2)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt)

omit [IsProbabilityMeasure μ] in
/-- **Global existence, uniqueness, and stability of semilinear SPDE mild solutions**
(Da Prato–Zabczyk 2014, Theorem 7.2; [pazy1983], Chapter 6, Theorem 1.2).
Adapted; differs from [pazy1983] in formalization scope. -/
@[main_result, cite pazy1983
  "Chapter 6, Theorem 1.2 (Semilinear evolution mild solution via Banach fixed point)"
  (relation := adapted)]
theorem existsUnique_semilinear_spde_mild {M a : ℝ} {L : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (T : ℝ≥0)
    (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (hF_lip : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y : Lp H 2 μ,
      ‖F s x - F s y‖ ≤ (L : ℝ) * ‖x - y‖)
    (x₀ : Lp H 2 μ)
    (W_noise : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) :
    (∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      IsSPDEMildSolution S T F x₀ W_noise X) ∧
    ∀ (x₁ x₂ : Lp H 2 μ) (W₁ W₂ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ))
      (X₁ X₂ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
      IsSPDEMildSolution S T F x₁ W₁ X₁ →
      IsSPDEMildSolution S T F x₂ W₂ X₂ →
      let γ : ℝ := max a 0 + 2 * M * (L : ℝ) + 1
      ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
        ‖X₁ t - X₂ t‖ ≤ 2 * Real.exp (γ * t.1) * (M * ‖x₁ - x₂‖ + ‖W₁ - W₂‖) := by
  let γ : ℝ := max a 0 + 2 * M * (L : ℝ) + 1
  let B : ℝ := M * Real.exp (max a 0 * (T : ℝ))
  have hB_pos : 0 < B := mul_pos hG.1 (Real.exp_pos _)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; linarith [le_max_right a 0, mul_nonneg hG.1.le L.coe_nonneg]
  have hconv_cont : ∀ (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
      ContinuousOn (fun s : ℝ ↦
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) (Set.Icc (0 : ℝ) t) := by
    intro X t ht s hs
    have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans ht.2⟩
    let g : ℝ → Lp H 2 μ := fun u ↦
      if hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) then F u (X ⟨u, hu⟩) else 0
    have hS_lim : ContinuousWithinAt (fun u : ℝ ↦ (S.op (t - u)).compLpL 2 μ (g s))
        (Set.Icc (0 : ℝ) t) s :=
      tendsto_compLpL_semigroup S hG (g s)
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
        (Filter.mem_of_superset self_mem_nhdsWithin fun u hu ↦
          ⟨sub_nonneg.mpr hu.2, (sub_le_self _ hu.1).trans ht.2⟩)
        (sub_nonneg.mpr hs.2) ((sub_le_self _ hs.1).trans ht.2)
    have hg_lim : ContinuousWithinAt g (Set.Icc (0 : ℝ) t) s :=
      ((hF_cont X).mono (Set.Icc_subset_Icc_right ht.2)) s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp hS_lim (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp hg_lim (ε / (2 * (B + 1)))
      (div_pos hε (by linarith))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hd ↦ ?_⟩
    have huT : u ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hu.1, hu.2.trans ht.2⟩
    rw [dite_eq_left huT, dite_eq_left hsT, dist_eq_norm]
    have hgu : F u (X ⟨u, huT⟩) = g u := by dsimp only [g]; rw [dite_eq_left huT]
    have hgs : F s (X ⟨s, hsT⟩) = g s := by dsimp only [g]; rw [dite_eq_left hsT]
    rw [hgu, hgs]
    have htri : ‖(S.op (t - u)).compLpL 2 μ (g u) - (S.op (t - s)).compLpL 2 μ (g s)‖ ≤
        ‖(S.op (t - u)).compLpL 2 μ (g u - g s)‖ +
          ‖(S.op (t - u)).compLpL 2 μ (g s) - (S.op (t - s)).compLpL 2 μ (g s)‖ := by
      have : (S.op (t - u)).compLpL 2 μ (g u) - (S.op (t - s)).compLpL 2 μ (g s) =
          (S.op (t - u)).compLpL 2 μ (g u - g s) +
            ((S.op (t - u)).compLpL 2 μ (g s) - (S.op (t - s)).compLpL 2 μ (g s)) := by
        rw [map_sub]; abel
      rw [this]; exact norm_add_le _ _
    have ht1 : ‖(S.op (t - u)).compLpL 2 μ (g u - g s)‖ < ε / 2 :=
      calc _ ≤ B * ‖g u - g s‖ := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.norm_compLpL_le _).trans
                (semigroup_op_norm_le_Icc S hG (sub_nonneg.mpr hu.2)
                  ((sub_le_self _ hu.1).trans ht.2))) (norm_nonneg _))
        _ ≤ (B + 1) * ‖g u - g s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_left
            (by simpa [dist_eq_norm] using hb₂ hu (lt_of_lt_of_le hd (min_le_right _ _)))
            (by linarith)
        _ = ε / 2 := by field_simp [show B + 1 ≠ 0 by linarith]
    have ht2 : ‖(S.op (t - u)).compLpL 2 μ (g s) - (S.op (t - s)).compLpL 2 μ (g s)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hb₁ hu (lt_of_lt_of_le hd (min_le_left _ _))
    linarith
  have hduhamel_cont : ∀ (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
      Continuous (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
        ∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) := by
    intro X
    let g : ℝ → Lp H 2 μ := fun s ↦
      if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, ⟨le_rfl, T.coe_nonneg⟩⟩ : (Set.Icc (0 : ℝ) (T : ℝ)).Nonempty) (hF_cont X).norm
    let K : ℝ := ‖g s₀‖
    have hK_nn : 0 ≤ K := norm_nonneg _
    let D : ℝ → ℝ → Lp H 2 μ := fun u s ↦
      if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
        (S.op (u - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0
    have hD_bd : ∀ (r : Set.Icc (0 : ℝ) (T : ℝ)) {s : ℝ}, 0 ≤ s → s ≤ r.1 →
        ‖D r.1 s‖ ≤ B * K := fun r {s} hs0 hsr ↦ by
      have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs0, hsr.trans r.2.2⟩
      dsimp only [D]; rw [dite_eq_left hsT]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul ((ContinuousLinearMap.norm_compLpL_le _).trans
          (semigroup_op_norm_le_Icc S hG (sub_nonneg.mpr hsr) ((sub_le_self _ hs0).trans r.2.2)))
          (by
            have hle : ‖if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0‖ ≤ K :=
              hs₀ hsT
            rwa [dite_eq_left hsT] at hle)
          (norm_nonneg _) hB_pos.le
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hsplit : ∀ (r₁ r₂ : Set.Icc (0 : ℝ) (T : ℝ)), r₁.1 ≤ r₂.1 →
        ‖(∫ s in (0 : ℝ)..r₂.1, D r₂.1 s) - (∫ s in (0 : ℝ)..r₁.1, D r₁.1 s)‖ ≤
          B * K * (r₂.1 - r₁.1) + ∫ s in (0 : ℝ)..r₁.1, ‖D r₂.1 s - D r₁.1 s‖ := fun r₁ r₂ hr ↦ by
      have hi1 := ((hconv_cont X r₂.1 r₂.2).mono
        (Set.Icc_subset_Icc_right hr)).intervalIntegrable_of_Icc (μ := volume) r₁.2.1
      have hi2 := ((hconv_cont X r₂.1 r₂.2).mono
        (Set.Icc_subset_Icc_left r₁.2.1)).intervalIntegrable_of_Icc (μ := volume) hr
      have hi3 := (hconv_cont X r₁.1 r₁.2).intervalIntegrable_of_Icc (μ := volume) r₁.2.1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hrew : (∫ s in (0 : ℝ)..r₁.1, D r₂.1 s) + (∫ s in r₁.1..r₂.1, D r₂.1 s) -
            (∫ s in (0 : ℝ)..r₁.1, D r₁.1 s) =
          (∫ s in r₁.1..r₂.1, D r₂.1 s) +
            ((∫ s in (0 : ℝ)..r₁.1, D r₂.1 s) - (∫ s in (0 : ℝ)..r₁.1, D r₁.1 s)) := by abel
      rw [hrew]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖∫ s in r₁.1..r₂.1, D r₂.1 s‖
            ≤ ∫ s in r₁.1..r₂.1, ‖D r₂.1 s‖ := intervalIntegral.norm_integral_le_integral_norm hr
          _ ≤ ∫ _ in r₁.1..r₂.1, (B * K) := intervalIntegral.integral_mono_on hr
              (((hconv_cont X r₂.1 r₂.2).mono
                (Set.Icc_subset_Icc_left r₁.2.1)).norm.intervalIntegrable_of_Icc hr)
              intervalIntegrable_const fun s hs ↦ hD_bd r₂ (r₁.2.1.trans hs.1) hs.2
          _ = B * K * (r₂.1 - r₁.1) := by simp [intervalIntegral.integral_const]; ring
      · rw [← intervalIntegral.integral_sub hi1 hi3]
        exact intervalIntegral.norm_integral_le_integral_norm r₁.2.1
    have htail : Tendsto (fun u : Set.Icc (0 : ℝ) (T : ℝ) ↦
        ∫ s in Set.Ioc (0 : ℝ) t.1,
          (Set.Ioc (0 : ℝ) (min u.1 t.1)).indicator (fun s ↦ ‖D u.1 s - D t.1 s‖) s)
        (𝓝 t) (𝓝 0) := by
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Set.Ioc (0 : ℝ) t.1, (0 : ℝ)) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * B * K) ?_ ?_
        (integrable_const _) ?_
      · exact Eventually.of_forall fun u ↦ by
          have hc : ContinuousOn (fun s ↦ ‖D u.1 s - D t.1 s‖) (Set.Icc (0 : ℝ) (min u.1 t.1)) :=
            (((hconv_cont X u.1 u.2).mono (Set.Icc_subset_Icc_right (min_le_left _ _))).sub
              ((hconv_cont X t.1 t.2).mono (Set.Icc_subset_Icc_right (min_le_right _ _)))).norm
          refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr ?_
          rw [Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (min_le_right _ _))]
          exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · exact Eventually.of_forall fun u ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs with hm
          · rw [abs_of_nonneg (norm_nonneg _)]
            linarith [norm_sub_le (D u.1 s) (D t.1 s),
              hD_bd u hs.1.le (hm.2.trans (min_le_left _ _)), hD_bd t hs.1.le hs.2]
          · simp only [abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) hB_pos.le) hK_nn
      · have hIoo : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) t.1)), s ∈ Set.Ioo (0 : ℝ) t.1 := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact ae_restrict_mem measurableSet_Ioo
        refine hIoo.mono fun s hs ↦ ?_
        have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
        have hmem : ∀ᶠ u : Set.Icc (0 : ℝ) (T : ℝ) in 𝓝 t, s < u.1 :=
          (continuous_subtype_val.tendsto t).eventually (lt_mem_nhds hs.2)
        have hlim := tendsto_compLpL_semigroup S hG (F s (X ⟨s, hsT⟩))
          ((continuous_subtype_val.tendsto t).sub (tendsto_const_nhds (x := s)))
          (hmem.mono fun u hsu ↦ ⟨sub_nonneg.mpr hsu.le, (sub_le_self _ hs.1.le).trans u.2.2⟩)
          (sub_nonneg.mpr hs.2.le) ((sub_le_self _ hs.1.le).trans t.2.2)
        refine (tendsto_iff_norm_sub_tendsto_zero.mp hlim).congr' (hmem.mono fun u hsu ↦ ?_)
        have hm : s ∈ Set.Ioc (0 : ℝ) (min u.1 t.1) := ⟨hs.1, le_min hsu.le hs.2.le⟩
        dsimp only
        rw [Set.indicator_of_mem hm]
        dsimp only [D]
        rw [dite_eq_left hsT, dite_eq_left hsT]
    have hsum_lim : Tendsto (fun u : Set.Icc (0 : ℝ) (T : ℝ) ↦
        B * K * |u.1 - t.1| +
          ∫ s in Set.Ioc (0 : ℝ) t.1,
            (Set.Ioc (0 : ℝ) (min u.1 t.1)).indicator (fun s ↦ ‖D u.1 s - D t.1 s‖) s)
        (𝓝 t) (𝓝 0) := by
      have h1 : Tendsto (fun u : Set.Icc (0 : ℝ) (T : ℝ) ↦ B * K * |u.1 - t.1|) (𝓝 t) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := B * K)).mul
          ((continuous_subtype_val.tendsto t).sub (tendsto_const_nhds (x := t.1))).abs
      simpa using h1.add htail
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hsum_lim.eventually (gt_mem_nhds hε))
    refine ⟨δ, hδ, fun u hd ↦ ?_⟩
    rw [dist_eq_norm]
    have hmin_eq : (∫ s in (0 : ℝ)..(min u.1 t.1), ‖D u.1 s - D t.1 s‖) =
        ∫ s in Set.Ioc (0 : ℝ) t.1,
          (Set.Ioc (0 : ℝ) (min u.1 t.1)).indicator (fun s ↦ ‖D u.1 s - D t.1 s‖) s := by
      rw [intervalIntegral.integral_of_le (le_min u.2.1 t.2.1),
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (min_le_right _ _))]
    have hle : ‖(∫ s in (0 : ℝ)..u.1, D u.1 s) - (∫ s in (0 : ℝ)..t.1, D t.1 s)‖ ≤
        B * K * |u.1 - t.1| + ∫ s in (0 : ℝ)..(min u.1 t.1), ‖D u.1 s - D t.1 s‖ := by
      rcases le_total t.1 u.1 with htu | hut
      · have h := hsplit t u htu
        rw [min_eq_right htu, abs_of_nonneg (sub_nonneg.mpr htu)]; exact h
      · have h := hsplit u t hut
        rw [norm_sub_rev, min_eq_left hut, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hut)]
        have heq : (∫ s in (0 : ℝ)..u.1, ‖D t.1 s - D u.1 s‖) =
            ∫ s in (0 : ℝ)..u.1, ‖D u.1 s - D t.1 s‖ :=
          intervalIntegral.integral_congr fun _ _ ↦ norm_sub_rev _ _
        linarith
    exact hle.trans_lt (hmin_eq ▸ hball hd)
  let Φ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) → C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) := fun X ↦
    ⟨fun t ↦ (S.op t.1).compLpL 2 μ x₀ +
        (∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) +
        W_noise t,
      ((continuous_iff_continuousAt.mpr fun t ↦
          tendsto_compLpL_semigroup S hG x₀ (continuous_subtype_val.tendsto t)
            (Eventually.of_forall fun u ↦ u.2) t.2.1 t.2.2).add
        (hduhamel_cont X)).add W_noise.continuous⟩
  have hΦ_lip : ∀ (X Y : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) (t : Set.Icc (0 : ℝ) (T : ℝ)),
      Real.exp (-γ * t.1) * ‖Φ X t - Φ Y t‖ ≤ (1 / 2 : ℝ) * ‖bieleckiMap T γ (X - Y)‖ := by
    intro X Y t
    have hsub : Φ X t - Φ Y t =
        ∫ s in (0 : ℝ)..t.1,
          ((if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) -
           (if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0)) := by
      dsimp only [Φ]
      have hcancel : ((S.op t.1).compLpL 2 μ x₀ +
          (∫ s in (0 : ℝ)..t.1,
            if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) + W_noise t) -
          ((S.op t.1).compLpL 2 μ x₀ +
            (∫ s in (0 : ℝ)..t.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0) + W_noise t) =
          (∫ s in (0 : ℝ)..t.1,
            if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) -
          (∫ s in (0 : ℝ)..t.1,
            if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0) := by abel
      exact hcancel.trans (intervalIntegral.integral_sub
        ((hconv_cont X t.1 t.2).intervalIntegrable_of_Icc t.2.1)
        ((hconv_cont Y t.1 t.2).intervalIntegrable_of_Icc t.2.1)).symm
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t.1,
        ‖(if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) -
         (if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0)‖ ≤
          M * (L : ℝ) * Real.exp (max a 0 * (t.1 - s) + γ * s) * ‖bieleckiMap T γ (X - Y)‖ := by
      intro s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [dite_eq_left hsT, dite_eq_left hsT, ← map_sub]
      have hXY : ‖X ⟨s, hsT⟩ - Y ⟨s, hsT⟩‖ ≤ Real.exp (γ * s) * ‖bieleckiMap T γ (X - Y)‖ := by
        have hb := ContinuousMap.norm_coe_le_norm (bieleckiMap T γ (X - Y)) ⟨s, hsT⟩
        change ‖Real.exp (-γ * s) • (X ⟨s, hsT⟩ - Y ⟨s, hsT⟩)‖ ≤ ‖bieleckiMap T γ (X - Y)‖ at hb
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
        have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_pos (γ * s)).le
        rw [← mul_assoc, ← Real.exp_add] at hmul
        simpa using hmul
      calc ‖(S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hsT⟩) - F s (Y ⟨s, hsT⟩))‖
          ≤ M * Real.exp (max a 0 * (t.1 - s)) * ‖F s (X ⟨s, hsT⟩) - F s (Y ⟨s, hsT⟩)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans <|
              mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.norm_compLpL_le _).trans
                  ((hG.2 (t.1 - s) (sub_nonneg.mpr hs.2)).trans
                    (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr
                        (mul_le_mul_of_nonneg_right (le_max_left a 0) (sub_nonneg.mpr hs.2)))
                      hG.1.le)))
                (norm_nonneg _)
        _ ≤ M * Real.exp (max a 0 * (t.1 - s)) * ((L : ℝ) * ‖X ⟨s, hsT⟩ - Y ⟨s, hsT⟩‖) :=
            mul_le_mul_of_nonneg_left (hF_lip s hsT _ _)
              (mul_nonneg hG.1.le (Real.exp_pos _).le)
        _ ≤ M * Real.exp (max a 0 * (t.1 - s)) *
              ((L : ℝ) * (Real.exp (γ * s) * ‖bieleckiMap T γ (X - Y)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hXY L.coe_nonneg)
              (mul_nonneg hG.1.le (Real.exp_pos _).le)
        _ = M * (L : ℝ) * Real.exp (max a 0 * (t.1 - s) + γ * s) * ‖bieleckiMap T γ (X - Y)‖ := by
            rw [Real.exp_add]; ring
    have hgap : 2 * M * (L : ℝ) ≤ γ - max a 0 := by dsimp only [γ]; linarith
    have hgap_pos : 0 < γ - max a 0 := by
      dsimp only [γ]; linarith [mul_nonneg hG.1.le L.coe_nonneg]
    have hint_exp : ∫ s in (0 : ℝ)..t.1, Real.exp ((γ - max a 0) * s) =
        (Real.exp ((γ - max a 0) * t.1) - 1) / (γ - max a 0) := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t.1,
          HasDerivAt (fun u : ℝ ↦ Real.exp ((γ - max a 0) * u) / (γ - max a 0))
            (Real.exp ((γ - max a 0) * x)) x := fun x _ ↦ by
        have h1 := (((hasDerivAt_id x).const_mul (γ - max a 0)).exp).div_const (γ - max a 0)
        have heq : Real.exp ((γ - max a 0) * id x) * ((γ - max a 0) * 1) / (γ - max a 0) =
            Real.exp ((γ - max a 0) * x) := by
          simp only [id_eq]; field_simp [hgap_pos.ne']
        exact heq ▸ h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp; ring
    have hnorm_le : ‖Φ X t - Φ Y t‖ ≤
        M * (L : ℝ) * Real.exp (max a 0 * t.1) *
          ((Real.exp ((γ - max a 0) * t.1) - 1) / (γ - max a 0)) *
          ‖bieleckiMap T γ (X - Y)‖ := by
      rw [hsub]
      calc ‖∫ s in (0 : ℝ)..t.1, _‖
          ≤ ∫ s in (0 : ℝ)..t.1,
              ‖(if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                  (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) -
               (if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                  (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0)‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..t.1,
              M * (L : ℝ) * Real.exp (max a 0 * (t.1 - s) + γ * s) * ‖bieleckiMap T γ (X - Y)‖ :=
            intervalIntegral.integral_mono_on t.2.1
              (((hconv_cont X t.1 t.2).sub (hconv_cont Y t.1 t.2)).norm.intervalIntegrable_of_Icc
                t.2.1)
              (((continuous_const.mul (Real.continuous_exp.comp
                ((continuous_const.mul (continuous_const.sub continuous_id)).add
                  (continuous_const.mul continuous_id)))).mul continuous_const).intervalIntegrable
                _ _) hpt
        _ = (M * (L : ℝ) * Real.exp (max a 0 * t.1) *
              ∫ s in (0 : ℝ)..t.1, Real.exp ((γ - max a 0) * s)) *
              ‖bieleckiMap T γ (X - Y)‖ := by
            rw [intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
            congr 1
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            have : max a 0 * (t.1 - s) + γ * s = max a 0 * t.1 + (γ - max a 0) * s := by ring
            rw [this, Real.exp_add]; ring
        _ = _ := by rw [hint_exp]
    have hcoeff : Real.exp (-γ * t.1) *
        (M * (L : ℝ) * Real.exp (max a 0 * t.1) *
          ((Real.exp ((γ - max a 0) * t.1) - 1) / (γ - max a 0))) ≤ 1 / 2 := by
      have h1 : Real.exp (-γ * t.1) * Real.exp (max a 0 * t.1) *
          (Real.exp ((γ - max a 0) * t.1) - 1) =
          1 - Real.exp (-(γ - max a 0) * t.1) := by
        rw [← Real.exp_add, mul_sub, mul_one, ← Real.exp_add]
        have he1 : -γ * t.1 + max a 0 * t.1 + (γ - max a 0) * t.1 = 0 := by ring
        have he2 : -γ * t.1 + max a 0 * t.1 = -(γ - max a 0) * t.1 := by ring
        rw [he1, he2, Real.exp_zero]
      have h3 : M * (L : ℝ) / (γ - max a 0) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hgap_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      calc _ = (M * (L : ℝ) / (γ - max a 0)) *
            (Real.exp (-γ * t.1) * Real.exp (max a 0 * t.1) *
              (Real.exp ((γ - max a 0) * t.1) - 1)) := by ring
        _ = (M * (L : ℝ) / (γ - max a 0)) * (1 - Real.exp (-(γ - max a 0) * t.1)) := by rw [h1]
        _ ≤ (M * (L : ℝ) / (γ - max a 0)) * 1 := by
            gcongr
            · exact div_nonneg (mul_nonneg hG.1.le L.coe_nonneg) hgap_pos.le
            · linarith [Real.exp_pos (-(γ - max a 0) * t.1)]
        _ = M * (L : ℝ) / (γ - max a 0) := mul_one _
        _ ≤ 1 / 2 := h3
    calc Real.exp (-γ * t.1) * ‖Φ X t - Φ Y t‖
        ≤ (Real.exp (-γ * t.1) *
            (M * (L : ℝ) * Real.exp (max a 0 * t.1) *
              ((Real.exp ((γ - max a 0) * t.1) - 1) / (γ - max a 0)))) *
            ‖bieleckiMap T γ (X - Y)‖ := by
          linarith [mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos (-γ * t.1)).le]
      _ ≤ (1 / 2 : ℝ) * ‖bieleckiMap T γ (X - Y)‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  let Ψ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) → C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) :=
    fun Y ↦ bieleckiMap T γ (Φ ((bieleckiMap T γ).symm Y))
  have hΨ_contract : ContractingWith (1 / 2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun t ↦ ?_
    have heq : (Ψ Y₁ - Ψ Y₂) t = Real.exp (-γ * t.1) •
        (Φ ((bieleckiMap T γ).symm Y₁) t - Φ ((bieleckiMap T γ).symm Y₂) t) := by
      dsimp only [Ψ, bieleckiMap]; simp [smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := hΦ_lip ((bieleckiMap T γ).symm Y₁) ((bieleckiMap T γ).symm Y₂) t
    have hrew : bieleckiMap T γ ((bieleckiMap T γ).symm Y₁ - (bieleckiMap T γ).symm Y₂) =
        Y₁ - Y₂ := by rw [← map_sub, ContinuousLinearEquiv.apply_symm_apply]
    rw [hrew] at h
    exact h.trans_eq (by norm_num)
  have hex_uniq : ∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      IsSPDEMildSolution S T F x₀ W_noise X := by
    obtain ⟨Ystar, hYfix, _, _⟩ := hΨ_contract.exists_fixedPoint 0 (edist_lt_top _ _).ne
    let Xstar := (bieleckiMap T γ).symm Ystar
    have hXfix : Φ Xstar = Xstar := by
      have := congrArg (bieleckiMap T γ).symm hYfix
      simpa [Ψ, Xstar] using this
    refine ⟨Xstar, fun t ↦ (congrFun (congrArg DFunLike.coe hXfix) t).symm, fun X hX ↦ ?_⟩
    have hΦX : Φ X = X := ContinuousMap.ext fun t ↦ (hX t).symm
    have hΨX : Ψ (bieleckiMap T γ X) = bieleckiMap T γ X := by
      dsimp only [Ψ]; rw [ContinuousLinearEquiv.symm_apply_apply, hΦX]
    have hfeq : bieleckiMap T γ X = Ystar :=
      (hΨ_contract.fixedPoint_unique hΨX).trans (hΨ_contract.fixedPoint_unique hYfix).symm
    have hxeq := congrArg (bieleckiMap T γ).symm hfeq
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hxeq
  refine ⟨hex_uniq, fun x₁ x₂ W₁ W₂ X₁ X₂ hX₁ hX₂ t ↦ ?_⟩
  have hnorm_le : ‖bieleckiMap T γ (X₁ - X₂)‖ ≤ 2 * (M * ‖x₁ - x₂‖ + ‖W₁ - W₂‖) := by
    have hpt_all : ∀ u : Set.Icc (0 : ℝ) (T : ℝ),
        Real.exp (-γ * u.1) * ‖X₁ u - X₂ u‖ ≤
          M * ‖x₁ - x₂‖ + ‖W₁ - W₂‖ + (1 / 2 : ℝ) * ‖bieleckiMap T γ (X₁ - X₂)‖ := fun u ↦ by
      have hdiff : X₁ u - X₂ u =
          ((S.op u.1).compLpL 2 μ (x₁ - x₂)) +
          ((∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₁ ⟨s, hs⟩)) else 0) -
           (∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₂ ⟨s, hs⟩)) else 0)) +
          (W₁ u - W₂ u) := by
        rw [hX₁ u, hX₂ u, map_sub]; abel
      have htri : ‖X₁ u - X₂ u‖ ≤
          ‖(S.op u.1).compLpL 2 μ (x₁ - x₂)‖ +
          ‖(∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₁ ⟨s, hs⟩)) else 0) -
           (∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₂ ⟨s, hs⟩)) else 0)‖ +
          ‖W₁ u - W₂ u‖ := by
        rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hinit : Real.exp (-γ * u.1) * ‖(S.op u.1).compLpL 2 μ (x₁ - x₂)‖ ≤ M * ‖x₁ - x₂‖ := by
        calc _ ≤ Real.exp (-γ * u.1) * (M * Real.exp (max a 0 * u.1) * ‖x₁ - x₂‖) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans <|
                mul_le_mul_of_nonneg_right
                  ((ContinuousLinearMap.norm_compLpL_le _).trans <|
                    (hG.2 u.1 u.2.1).trans (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 0) u.2.1))
                      hG.1.le))
                  (norm_nonneg _)) (Real.exp_pos _).le
          _ = M * Real.exp ((max a 0 - γ) * u.1) * ‖x₁ - x₂‖ := by
              rw [show Real.exp (-γ * u.1) * (M * Real.exp (max a 0 * u.1) * ‖x₁ - x₂‖) =
                M * (Real.exp (-γ * u.1) * Real.exp (max a 0 * u.1)) * ‖x₁ - x₂‖ by ring,
                ← Real.exp_add]; congr 3; ring
          _ ≤ M * 1 * ‖x₁ - x₂‖ := by
              gcongr
              · exact hG.1.le
              · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
                  dsimp only [γ]; linarith [mul_nonneg hG.1.le L.coe_nonneg]) u.2.1)
          _ = M * ‖x₁ - x₂‖ := by ring
      have hnoise : Real.exp (-γ * u.1) * ‖W₁ u - W₂ u‖ ≤ ‖W₁ - W₂‖ :=
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) u.2.1))
          (norm_nonneg _)).trans
          (by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm (W₁ - W₂) u)
      have hduh : Real.exp (-γ * u.1) *
          ‖(∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₁ ⟨s, hs⟩)) else 0) -
           (∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₂ ⟨s, hs⟩)) else 0)‖ ≤
          (1 / 2 : ℝ) * ‖bieleckiMap T γ (X₁ - X₂)‖ := by
        have h := hΦ_lip X₁ X₂ u
        have heq : Φ X₁ u - Φ X₂ u =
            (∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₁ ⟨s, hs⟩)) else 0) -
            (∫ s in (0 : ℝ)..u.1,
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (u.1 - s)).compLpL 2 μ (F s (X₂ ⟨s, hs⟩)) else 0) := by
          change ((S.op u.1).compLpL 2 μ x₀ + _ + W_noise u) -
            ((S.op u.1).compLpL 2 μ x₀ + _ + W_noise u) = _
          abel
        rwa [heq] at h
      linarith [mul_le_mul_of_nonneg_left htri (Real.exp_pos (-γ * u.1)).le]
    have hsup : ‖bieleckiMap T γ (X₁ - X₂)‖ ≤
        M * ‖x₁ - x₂‖ + ‖W₁ - W₂‖ + (1 / 2 : ℝ) * ‖bieleckiMap T γ (X₁ - X₂)‖ :=
      (ContinuousMap.norm_le _ (by
        have hM : 0 ≤ M := hG.1.le
        positivity)).mpr fun u ↦ by
        change ‖Real.exp (-γ * u.1) • (X₁ u - X₂ u)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hpt_all u
    linarith
  have hbt := ContinuousMap.norm_coe_le_norm (bieleckiMap T γ (X₁ - X₂)) t
  change ‖Real.exp (-γ * t.1) • (X₁ t - X₂ t)‖ ≤ ‖bieleckiMap T γ (X₁ - X₂)‖ at hbt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hbt
  have hmul := mul_le_mul_of_nonneg_left (hbt.trans hnorm_le) (Real.exp_pos (γ * t.1)).le
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have : γ * t.1 + -γ * t.1 = 0 := by ring
  rw [this, Real.exp_zero, one_mul] at hmul
  linarith

end StochConv

end OptimizationDynamics.Dynamics.StochasticConvolution
