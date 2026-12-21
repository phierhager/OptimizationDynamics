/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.EulerGrid
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.Multidim.GlobalMultiSDE

/-! # Strong `L²` Convergence of Multidimensional Time-Dependent Euler–Maruyama (`4.25`)

Builds on `EulerGrid` to prove strong `O(h)` squared-error / `O(√h)` `L²` convergence
for multidimensional time-dependent Euler–Maruyama schemes with general `ℱ₀`-measurable
`L²` initial states `X₀`, spatial Lipschitz coefficients, and time-Hölder-`1/2` drift
and diffusion fields:

* `multi_sde_increment_second_moment_le`: `𝔼‖X_t - X_s‖² ≤ C (t - s)` for `s ≤ t ≤ T`
* `multi_sde_euler_strong_l2_error`: continuous interpolation `L²` error `≤ C h` on `[0, N h]`
* `multi_sde_euler_grid_l2_error`: discrete grid `L²` error `≤ C h` at `t_K = K h`
* `multi_sde_euler_uniform_grid_error`: uniform step size `h = T / N` convergence at horizon `T`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section IncrementsAndMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Second moment of increments of `multiItoIntegralAt` equals the band `L²` integral on
`(s, t]`. -/
lemma multiItoIntegralAt_norm_sq_sub_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ ω, ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖ ^ 2 ∂μ =
      ∑ a : Fin d, ∑ j : Fin m,
        ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω), (H a j z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) := by
  have hsT : s ≤ T := hst.trans htT
  let Mt := multiItoIntegralAt hW T H t
  let Ms := multiItoIntegralAt hW T H s
  have hMt_mem : MemLp Mt 2 μ := multiItoIntegralAt_memLp hW T H htT
  have hMs_mem : MemLp Ms 2 μ := multiItoIntegralAt_memLp hW T H hsT
  have hint_s : Integrable (fun ω ↦ ‖Ms ω‖ ^ 2) μ := hMs_mem.norm.integrable_sq
  have hint_d : Integrable (fun ω ↦ ‖Mt ω - Ms ω‖ ^ 2) μ := (hMt_mem.sub hMs_mem).norm.integrable_sq
  have hint_c : Integrable (fun ω ↦ ⟪Ms ω, Mt ω - Ms ω⟫) μ := by
    have h_eq_c : (fun ω ↦ ⟪Ms ω, Mt ω - Ms ω⟫) =
        fun ω ↦ ∑ a : Fin d, Ms ω a * (Mt ω a - Ms ω a) := by
      ext ω
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [h_eq_c]
    refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
    have hMs_a : MemLp (fun ω ↦ Ms ω a) 2 μ :=
      hMs_mem.norm.mono' ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_aestronglyMeasurable
        hMs_mem.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Ms ω) a)
    have hMt_a : MemLp (fun ω ↦ Mt ω a) 2 μ :=
      hMt_mem.norm.mono' ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_aestronglyMeasurable
        hMt_mem.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Mt ω) a)
    exact hMs_a.integrable_mul (hMt_a.sub hMs_a)
  have h_id : ∀ ω, ‖Mt ω‖ ^ 2 = ‖Ms ω‖ ^ 2 + ‖Mt ω - Ms ω‖ ^ 2 + 2 * ⟪Ms ω, Mt ω - Ms ω⟫ := by
    intro ω
    have hnorm : Mt ω = Ms ω + (Mt ω - Ms ω) := by abel
    calc ‖Mt ω‖ ^ 2 = ‖Ms ω + (Mt ω - Ms ω)‖ ^ 2 := by rw [← hnorm]
      _ = ‖Ms ω‖ ^ 2 + 2 * ⟪Ms ω, Mt ω - Ms ω⟫ + ‖Mt ω - Ms ω‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖Ms ω‖ ^ 2 + ‖Mt ω - Ms ω‖ ^ 2 + 2 * ⟪Ms ω, Mt ω - Ms ω⟫ := by ring
  have h_int_eq : ∫ ω, ‖Mt ω‖ ^ 2 ∂μ =
      (∫ ω, ‖Ms ω‖ ^ 2 ∂μ) + ∫ ω, ‖Mt ω - Ms ω‖ ^ 2 ∂μ := by
    have h_sum := (integral_congr_ae (ae_of_all _ h_id)).trans
      (integral_add (hint_s.add hint_d) (hint_c.const_mul 2))
    rw [integral_add hint_s hint_d, integral_const_mul] at h_sum
    have horth : ∫ ω, ⟪Ms ω, Mt ω - Ms ω⟫ ∂μ = 0 :=
      multiItoIntegralAt_orthogonal_past hW T H hst htT
        (multiItoIntegralAt_stronglyAdapted hW T H s) hMs_mem
    linarith
  have h_diff_eq : ∫ ω, ‖Mt ω - Ms ω‖ ^ 2 ∂μ =
      (∫ ω, ‖Mt ω‖ ^ 2 ∂μ) - ∫ ω, ‖Ms ω‖ ^ 2 ∂μ := by linarith
  rw [h_diff_eq, multiItoIntegralAt_isometry hW T H htT, multiItoIntegralAt_isometry hW T H hsT,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h_split : Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω) =
      (Set.Ioc 0 s ×ˢ Set.univ) ∪ (Set.Ioc s t ×ˢ Set.univ) := by
    rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst]
  have h_disj : Disjoint (Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω))
      (Set.Ioc s t ×ˢ Set.univ) :=
    Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le (le_refl s)))
  have h_int_lp : Integrable (fun z ↦ (H a j z) ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
    (Lp.memLp (H a j)).integrable_sq
  rw [h_split, setIntegral_union h_disj (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ)
    h_int_lp.integrableOn h_int_lp.integrableOn]
  ring

/-- Second-moment increment estimate for any `multiItoProcess` on `s ≤ t ≤ T`. -/
lemma multiItoProcess_norm_sq_sub_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (X₀ : Ω → MultiState d)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ ω, ‖multiItoProcess hW T X₀ b H t ω - multiItoProcess hW T X₀ b H s ω‖ ^ 2 ∂μ ≤
      2 * ((t : ℝ) - s) * ∑ a : Fin d,
        ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω), (b a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
      2 * ∑ a : Fin d, ∑ j : Fin m,
        ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω), (H a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
  have hsT : s ≤ T := hst.trans htT
  have hd_mem : MemLp (fun ω ↦ multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω) 2 μ :=
    multiDriftProcess_memLp_sub T ℱ b hst htT
  have hi_mem : MemLp (fun ω ↦
      multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω) 2 μ :=
    (multiItoIntegralAt_memLp hW T H htT).sub (multiItoIntegralAt_memLp hW T H hsT)
  have hd_int : Integrable (fun ω ↦
      ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2) μ :=
    hd_mem.norm.integrable_sq
  have hi_int : Integrable (fun ω ↦
      ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖ ^ 2) μ :=
    hi_mem.norm.integrable_sq
  have hdiff_int : Integrable (fun ω ↦
      ‖multiItoProcess hW T X₀ b H t ω - multiItoProcess hW T X₀ b H s ω‖ ^ 2) μ :=
    (hd_mem.add hi_mem).norm.integrable_sq.congr (ae_of_all _ fun ω ↦ by
      simp only [multiItoProcess, Pi.add_apply]; abel_nf)
  have h_pt : ∀ ω, ‖multiItoProcess hW T X₀ b H t ω - multiItoProcess hW T X₀ b H s ω‖ ^ 2 ≤
      2 * ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2 +
        2 * ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖ ^ 2 := by
    intro ω
    have heq : multiItoProcess hW T X₀ b H t ω - multiItoProcess hW T X₀ b H s ω =
        (multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω) +
          (multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω) := by
      simp only [multiItoProcess]; abel
    rw [heq]
    have htri := norm_add_le (multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω)
      (multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω)
    have hsq : (‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ +
        ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖) ^ 2 ≤
        2 * ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2 +
          2 * ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ -
        ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖)]
    exact ((sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact htri)).trans hsq)
  calc ∫ ω, ‖multiItoProcess hW T X₀ b H t ω - multiItoProcess hW T X₀ b H s ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2 +
          2 * ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖ ^ 2) ∂μ :=
        integral_mono hdiff_int ((hd_int.const_mul 2).add (hi_int.const_mul 2)) h_pt
    _ = 2 * ∫ ω, ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2 ∂μ +
          2 * ∫ ω, ‖multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω‖ ^ 2 ∂μ := by
        rw [integral_add (hd_int.const_mul 2) (hi_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (((t : ℝ) - s) * ∑ a : Fin d, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
            (b a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) +
          2 * ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
            (H a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (multiDriftProcess_norm_sq_sub_le T ℱ b hst htT) (by norm_num))
          (le_of_eq (congrArg (2 * ·) (multiItoIntegralAt_norm_sq_sub_eq hW T H hst htT)))
    _ = 2 * ((t : ℝ) - s) * ∑ a : Fin d, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
            (b a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
          2 * ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
            (H a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by ring

private lemma trimMeasureT_restrict_Ioc_prod {T s t : ℝ≥0} (htT : t ≤ T) :
    (trimMeasureT (μ := μ) T ℱ).restrict (Set.Ioc s t ×ˢ (Set.univ : Set Ω)) =
      ((timeMeasure.restrict (Set.Ioc s t)).prod μ).trim ℱ.predictable_le_prod := by
  have hS : MeasurableSet[ℱ.predictable] (Set.Ioc s t ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod s t MeasurableSet.univ
  have hsub : Set.Ioc s t ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc bot_le htT
  rw [trimMeasureT_eq_restrict, Measure.restrict_restrict hS,
    Set.prod_inter_prod, Set.univ_inter, Set.inter_eq_left.mpr hsub,
    MeasureTheory.restrict_trim ℱ.predictable_le_prod _ hS,
    ← Measure.restrict_prod_eq_prod_univ]

/-- Shared Fubini helper: if `φ : Fin d → PredictableL2 μ ℱ T` agrees a.e. on
`Set.Ioc a b ×ˢ Set.univ` with coordinates of `f : ℝ≥0 → Ω → MultiState d`, and
`∀ u ∈ Set.Ioc a b, ∫ ω, ‖f u ω‖² ≤ B u`, then
`∑ i, ∫_{(a, b] × Ω} (φ i z)² ∂trimMeasureT ≤ ∫_{u ∈ (a, b]} B u ∂timeMeasure`. -/
private lemma predictableL2_fin_band_sq_le {T a b : ℝ≥0} (hbT : b ≤ T)
    (φ : Fin d → PredictableL2 μ ℱ T) (f : ℝ≥0 → Ω → MultiState d)
    (h_ae : ∀ i : Fin d, ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω))), ⇑(φ i) z = f z.1 z.2 i)
    (B : ℝ≥0 → ℝ) (hB_int : IntegrableOn B (Set.Ioc a b) timeMeasure)
    (hB : ∀ u ∈ Set.Ioc a b, ∫ ω, ‖f u ω‖ ^ 2 ∂μ ≤ B u) :
    ∑ i : Fin d, ∫ z in Set.Ioc a b ×ˢ (Set.univ : Set Ω), (φ i z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤
      ∫ u in Set.Ioc a b, B u ∂timeMeasure := by
  let φ₀ : Fin d → ℝ≥0 × Ω → ℝ := fun i ↦ (Lp.aestronglyMeasurable (φ i)).mk (⇑(φ i))
  have hφ₀_sm : ∀ i : Fin d, StronglyMeasurable[ℱ.predictable] (φ₀ i) := fun i ↦
    (Lp.aestronglyMeasurable (φ i)).stronglyMeasurable_mk
  have hφ₀_ae : ∀ i : Fin d, (⇑(φ i) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ] φ₀ i :=
    fun i ↦ (Lp.aestronglyMeasurable (φ i)).ae_eq_mk
  have hi_φ : ∀ i : Fin d, IntegrableOn (fun z ↦ (φ i z) ^ 2)
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω)) (trimMeasureT (μ := μ) T ℱ) := fun i ↦
    (Lp.memLp (φ i)).integrable_sq.integrableOn
  have h_sum_eq : ∑ i : Fin d, ∫ z in Set.Ioc a b ×ˢ (Set.univ : Set Ω), (φ i z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) =
      ∫ z, ∑ i : Fin d, (φ₀ i z) ^ 2
        ∂((timeMeasure.restrict (Set.Ioc a b)).prod μ) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_φ i]
    have h_congr : ∫ z in Set.Ioc a b ×ˢ (Set.univ : Set Ω), ∑ i : Fin d, (φ i z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, ∑ i : Fin d, (φ₀ i z) ^ 2
          ∂((trimMeasureT (μ := μ) T ℱ).restrict (Set.Ioc a b ×ˢ (Set.univ : Set Ω))) := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_all_iff.mpr hφ₀_ae] with z hz
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]
    rw [h_congr, trimMeasureT_restrict_Ioc_prod hbT]
    have h_sm_sum : StronglyMeasurable[ℱ.predictable] (fun z ↦ ∑ i : Fin d, (φ₀ i z) ^ 2) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hφ₀_sm i).pow 2
    exact (integral_trim (μ := (timeMeasure.restrict (Set.Ioc a b)).prod μ)
      ℱ.predictable_le_prod h_sm_sum).symm
  have h_prod_int : Integrable (fun z : ℝ≥0 × Ω ↦ ∑ i : Fin d, (φ₀ i z) ^ 2)
      ((timeMeasure.restrict (Set.Ioc a b)).prod μ) := by
    have h_each : ∀ i : Fin d, Integrable (fun z ↦ (φ₀ i z) ^ 2)
        ((timeMeasure.restrict (Set.Ioc a b)).prod μ) := by
      intro i
      have h_amb : Integrable (fun z ↦ (φ i z) ^ 2) ((timeMeasureT T).prod μ) :=
        (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (φ i))).integrable_sq
      refine (h_amb.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl)).congr ?_
      exact ae_mono (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc bot_le hbT) le_rfl) le_rfl)
        ((ae_eq_of_ae_eq_trim (hφ₀_ae i)).mono fun z hz ↦ by dsimp only; rw [hz])
    exact integrable_finsetSum Finset.univ fun i _ ↦ h_each i
  have h_slice_ae : ∀ᵐ u ∂(timeMeasure.restrict (Set.Ioc a b)),
      ∀ᵐ ω ∂μ, ∀ i : Fin d, φ₀ i (u, ω) = f u ω i := by
    have h_trim : ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
        (Set.Ioc a b ×ˢ (Set.univ : Set Ω))), ∀ i : Fin d, φ₀ i z = f z.1 z.2 i := by
      filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hφ₀_ae), ae_all_iff.mpr h_ae]
        with z hz1 hz2 i
      exact (hz1 i).symm.trans (hz2 i)
    rw [trimMeasureT_restrict_Ioc_prod hbT] at h_trim
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_trim ℱ.predictable_le_prod h_trim)
  rw [h_sum_eq, integral_prod _ h_prod_int]
  refine integral_mono_ae h_prod_int.integral_prod_left hB_int ?_
  filter_upwards [h_slice_ae, (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ hu)]
    with u hu hu_mem
  have h_omega_eq : (fun ω ↦ ∑ i : Fin d, (φ₀ i (u, ω)) ^ 2) =ᵐ[μ] fun ω ↦ ‖f u ω‖ ^ 2 := by
    filter_upwards [hu] with ω hω
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
  rw [integral_congr_ae h_omega_eq]
  exact hB u hu_mem

/-- Shared helper bounding a band `L²` integral `∑ a, ∫_{(s, t] × Ω} (G a z)²` for any
Lipschitz / time-Hölder-`1/2` field evaluated along `X`. -/
private lemma multi_sde_coeff_band_sq_le
    {T : ℝ≥0} {M_sol : ℝ} (hM_nn : 0 ≤ M_sol)
    {X : ℝ≥0 → Ω → MultiState d} (hX_mom : ∀ u ≤ T, ∫ ω, ‖X u ω‖ ^ 2 ∂μ ≤ M_sol)
    (g : ℝ → MultiState d → MultiState d) (L : ℝ≥0) (K_t : ℝ) (hK_nn : 0 ≤ K_t)
    (hg_lip : ∀ t : ℝ, LipschitzWith L (g t))
    (hg_time : ∀ s t : ℝ, ∀ x : MultiState d, ‖g t x - g s x‖ ≤ K_t * (1 + ‖x‖) * Real.sqrt |t - s|)
    (G : Fin d → PredictableL2 μ ℱ T)
    (hG_ae : ∀ a : Fin d, ⇑(G a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ g (z.1 : ℝ) (X z.1 z.2) a)
    (hX_mem_u : ∀ u ≤ T, MemLp (X u) 2 μ)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∑ a : Fin d, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω), (G a z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤
      ((t : ℝ) - s) * (2 * (L : ℝ) ^ 2 * M_sol + 4 * (‖g 0 0‖ ^ 2 + K_t ^ 2 * (T : ℝ))) := by
  let C0 : ℝ := 4 * (‖g 0 0‖ ^ 2 + K_t ^ 2 * (T : ℝ))
  let B : ℝ := 2 * (L : ℝ) ^ 2 * M_sol + C0
  have hC0_nn : 0 ≤ C0 := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have h_const_int : IntegrableOn (fun _ : ℝ≥0 ↦ B) (Set.Ioc s t) timeMeasure := by
    rw [IntegrableOn, integrable_const_iff]
    exact Or.inr ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine (predictableL2_fin_band_sq_le htT G (fun u ω ↦ g (u : ℝ) (X u ω))
    (fun a ↦ ae_restrict_of_ae (hG_ae a)) (fun _ ↦ B) h_const_int fun u hu ↦ ?_).trans ?_
  · have huT : u ≤ T := hu.2.trans htT
    have hXu_int : Integrable (fun ω ↦ ‖X u ω‖ ^ 2) μ := (hX_mem_u u huT).norm.integrable_sq
    have h_const_u : Integrable (fun _ : Ω ↦ C0) μ := integrable_const C0
    have h_pt : ∀ ω, ‖g (u : ℝ) (X u ω)‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * ‖X u ω‖ ^ 2 + C0 := by
      intro ω
      have hlip := (hg_lip (u : ℝ)).dist_le_mul (X u ω) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
      have htime := hg_time 0 (u : ℝ) 0
      rw [norm_zero, add_zero, mul_one, sub_zero, abs_of_nonneg u.coe_nonneg] at htime
      have h0_le : ‖g (u : ℝ) 0‖ ≤ ‖g 0 0‖ + K_t * Real.sqrt (u : ℝ) := by
        calc ‖g (u : ℝ) 0‖ = ‖g 0 0 + (g (u : ℝ) 0 - g 0 0)‖ := by abel_nf
          _ ≤ ‖g 0 0‖ + ‖g (u : ℝ) 0 - g 0 0‖ := norm_add_le _ _
          _ ≤ ‖g 0 0‖ + K_t * Real.sqrt (u : ℝ) := add_le_add le_rfl htime
      have h_tri : ‖g (u : ℝ) (X u ω)‖ ≤
          (L : ℝ) * ‖X u ω‖ + (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ)) := by
        calc ‖g (u : ℝ) (X u ω)‖
            = ‖g (u : ℝ) 0 + (g (u : ℝ) (X u ω) - g (u : ℝ) 0)‖ := by abel_nf
          _ ≤ ‖g (u : ℝ) 0‖ + ‖g (u : ℝ) (X u ω) - g (u : ℝ) 0‖ := norm_add_le _ _
          _ ≤ (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ)) + (L : ℝ) * ‖X u ω‖ := add_le_add h0_le hlip
          _ = (L : ℝ) * ‖X u ω‖ + (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ)) := by ring
      have hsq1 : ((L : ℝ) * ‖X u ω‖ + (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ))) ^ 2 ≤
          2 * ((L : ℝ) * ‖X u ω‖) ^ 2 + 2 * (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((L : ℝ) * ‖X u ω‖ - (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ)))]
      have hsq2 : (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ)) ^ 2 ≤
          2 * ‖g 0 0‖ ^ 2 + 2 * (K_t * Real.sqrt (u : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (‖g 0 0‖ - K_t * Real.sqrt (u : ℝ))]
      have hsq3 : (K_t * Real.sqrt (u : ℝ)) ^ 2 ≤ K_t ^ 2 * (T : ℝ) := by
        rw [mul_pow, Real.sq_sqrt u.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr huT) (sq_nonneg K_t)
      refine (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact h_tri)).trans (hsq1.trans ?_)
      calc 2 * ((L : ℝ) * ‖X u ω‖) ^ 2 + 2 * (‖g 0 0‖ + K_t * Real.sqrt (u : ℝ)) ^ 2
          ≤ 2 * (L : ℝ) ^ 2 * ‖X u ω‖ ^ 2 +
              2 * (2 * ‖g 0 0‖ ^ 2 + 2 * (K_t ^ 2 * (T : ℝ))) :=
            add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
              (hsq2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq3 (by norm_num))))
              (by norm_num))
        _ = 2 * (L : ℝ) ^ 2 * ‖X u ω‖ ^ 2 + C0 := by simp only [C0]; ring
    have h_gXu_int : Integrable (fun ω ↦ ‖g (u : ℝ) (X u ω)‖ ^ 2) μ := by
      have h_asm : AEStronglyMeasurable (fun ω ↦ g (u : ℝ) (X u ω)) μ :=
        (hg_lip (u : ℝ)).continuous.comp_aestronglyMeasurable (hX_mem_u u huT).aestronglyMeasurable
      refine ((hXu_int.const_mul (2 * (L : ℝ) ^ 2)).add h_const_u).mono' (h_asm.norm.pow 2)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact h_pt ω
    calc ∫ ω, ‖g (u : ℝ) (X u ω)‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * (L : ℝ) ^ 2 * ‖X u ω‖ ^ 2 + C0) ∂μ :=
          integral_mono h_gXu_int ((hXu_int.const_mul _).add h_const_u) h_pt
      _ = 2 * (L : ℝ) ^ 2 * ∫ ω, ‖X u ω‖ ^ 2 ∂μ + C0 := by
          rw [integral_add (hXu_int.const_mul _) h_const_u, integral_const_mul, integral_const,
            smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      _ ≤ B := by
          have := mul_le_mul_of_nonneg_left (hX_mom u huT) (by positivity : 0 ≤ 2 * (L : ℝ) ^ 2)
          linarith
  · rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]

/-- **Second-moment Hölder-`1/2` increment bound for multidimensional nonautonomous SDEs
(`4.25`):** For any strong solution `(X, bZ, HZ)` to `MultiSDEEulerTimeData` on `[0, T]` with
`L²` initial state `X₀`, there exists `C ≥ 0` such that `𝔼‖X_t - X_s‖² ≤ C (t - s)` for all
`0 ≤ s ≤ t ≤ T`.

Adapted from [mathfin2026calculus]: differs from 1D scalar autonomous increment bounds by
handling `d`-dimensional `m`-noise nonautonomous time-Hölder coefficients and `L²` initial data. -/
@[main_result, cite mathfin2026calculus "WienerEulerEnergy: increment second-moment bound"
  (relation := adapted)]
theorem multi_sde_increment_second_moment_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T (S.toSDEData ℱ μ) X₀ X bZ HZ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T →
      ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂μ ≤ C * ((t : ℝ) - s) := by
  let Sd := S.toSDEData ℱ μ
  let M_sol : ℝ := (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
      6 * ((T : ℝ) * ∫ z, ‖Sd.drift z.1 z.2 0‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
        ∑ j : Fin m, ∫ z, ‖Sd.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))) *
    Real.exp (6 * ((T : ℝ) * (Sd.driftLip : ℝ) ^ 2 + (m : ℝ) * (Sd.diffLip : ℝ) ^ 2) * T)
  have hM_nn : 0 ≤ M_sol := by
    refine mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))))
      (Real.exp_pos _).le
  have hX_mom : ∀ u ≤ T, ∫ ω, ‖X u ω‖ ^ 2 ∂μ ≤ M_sol := fun u huT ↦ by
    have hmom := multi_sde_l2_moment_bound hW T Sd hX₀ hX₀_mem hX u huT
    refine hmom.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr huT) (by positivity)
    · refine add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (add_nonneg
          (mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
  have hX_mem_u : ∀ u ≤ T, MemLp (X u) 2 μ := fun u huT ↦
    (multiItoProcess_memLp hW T hX₀_mem bZ HZ huT).ae_eq
      (hX.equation.mono fun ω hω ↦ (hω u huT).symm)
  let Bb : ℝ := 2 * (S.driftLip : ℝ) ^ 2 * M_sol + 4 * (‖S.drift 0 0‖ ^ 2 +
    S.timeHolder ^ 2 * (T : ℝ))
  let Bσ : Fin m → ℝ := fun j ↦
    2 * (S.diffLip : ℝ) ^ 2 * M_sol + 4 * (‖S.diff 0 0 j‖ ^ 2 + S.timeHolder ^ 2 * (T : ℝ))
  let C : ℝ := 2 * (T : ℝ) * Bb + 2 * ∑ j : Fin m, Bσ j
  have hBb_nn : 0 ≤ Bb := by positivity
  have hBσ_nn : ∀ j, 0 ≤ Bσ j := fun j ↦ by positivity
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) hBb_nn)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ hBσ_nn j))
  refine ⟨C, hC_nn, fun {s t} hst htT ↦ ?_⟩
  have hsT : s ≤ T := hst.trans htT
  have heq : ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂μ =
      ∫ ω, ‖multiItoProcess hW T X₀ bZ HZ t ω - multiItoProcess hW T X₀ bZ HZ s ω‖ ^ 2 ∂μ := by
    refine integral_congr_ae (hX.equation.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω t htT, hω s hsT]
  rw [heq]
  have h_proc := multiItoProcess_norm_sq_sub_le hW T X₀ bZ HZ hst htT
  have h_drift := multi_sde_coeff_band_sq_le hM_nn hX_mom S.drift S.driftLip
    S.timeHolder S.timeHolder_nonneg S.drift_lip S.drift_time_holder bZ hX.drift_ae hX_mem_u hst htT
  have h_diff : ∀ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
        (HZ a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤ ((t : ℝ) - s) * Bσ j := fun j ↦
    multi_sde_coeff_band_sq_le hM_nn hX_mom (fun r x ↦ S.diff r x j) S.diffLip
      S.timeHolder S.timeHolder_nonneg (fun r ↦ S.diff_lip r j)
      (fun r₁ r₂ x ↦ S.diff_time_holder r₁ r₂ x j) (fun a ↦ HZ a j) (fun a ↦ hX.diff_ae a j)
      hX_mem_u hst htT
  have h_diff_sum : ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
        (HZ a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
      ((t : ℝ) - s) * ∑ j : Fin m, Bσ j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ h_diff j
  have hts_nn : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have h_ts_T : (t : ℝ) - s ≤ T := by
    linarith [show (0 : ℝ) ≤ s from s.coe_nonneg, show (t : ℝ) ≤ T from NNReal.coe_le_coe.mpr htT]
  calc ∫ ω, ‖multiItoProcess hW T X₀ bZ HZ t ω - multiItoProcess hW T X₀ bZ HZ s ω‖ ^ 2 ∂μ
      ≤ 2 * ((t : ℝ) - s) * ∑ a : Fin d, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
            (bZ a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
          2 * ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω),
            (HZ a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := h_proc
    _ ≤ 2 * ((t : ℝ) - s) * (((t : ℝ) - s) * Bb) + 2 * (((t : ℝ) - s) * ∑ j : Fin m, Bσ j) :=
        add_le_add (mul_le_mul_of_nonneg_left h_drift (by positivity))
          (mul_le_mul_of_nonneg_left h_diff_sum (by norm_num))
    _ ≤ 2 * (T : ℝ) * (((t : ℝ) - s) * Bb) + 2 * (((t : ℝ) - s) * ∑ j : Fin m, Bσ j) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_ts_T (by norm_num)) (mul_nonneg hts_nn hBb_nn)) le_rfl
    _ = C * ((t : ℝ) - s) := by simp only [C]; ring

end IncrementsAndMoments

section EulerConvergenceProof

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma lp_finset_sum_coeFn {T : ℝ≥0} {ι : Type*} (s : Finset ι)
    (f : ι → PredictableL2 μ ℱ T) :
    (⇑(∑ k ∈ s, f k) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ ∑ k ∈ s, f k z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero (E := ℝ) 2 (trimMeasureT (μ := μ) T ℱ)).mono fun z hz ↦ by
      simpa using hz
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks]
    filter_upwards [Lp.coeFn_add (f k) (∑ j ∈ s, f j), ih] with z hz hih
    rw [Finset.sum_insert hks]
    simpa [Pi.add_apply] using hz.trans (congrArg (f k z + ·) hih)

omit [IsProbabilityMeasure μ] in
private lemma euler_sum_ae_on_cell {T h : ℝ≥0} {N : ℕ}
    (c : Fin N → Ω → ℝ) (cell : Fin N → PredictableL2 μ ℱ T)
    (h_cell_ae : ∀ j : Fin N, (⇑(cell j) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      (Set.Ioc (multiEulerTime h j.val)
        (multiEulerTime h (j.val + 1)) ×ˢ (Set.univ : Set Ω)).indicator
        (fun z ↦ c j z.2))
    (k : Fin N) :
    ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
        (Set.Ioc (multiEulerTime h k.val) (multiEulerTime h (k.val + 1)) ×ˢ (Set.univ : Set Ω))),
      (⇑(∑ j : Fin N, cell j) : ℝ≥0 × Ω → ℝ) z = c k z.2 := by
  have hS : MeasurableSet[ℱ.predictable]
      (Set.Ioc (multiEulerTime h k.val) (multiEulerTime h (k.val + 1)) ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod _ _ MeasurableSet.univ
  filter_upwards [ae_restrict_of_ae (lp_finset_sum_coeFn Finset.univ cell),
    ae_restrict_of_ae (ae_all_iff.mpr h_cell_ae), ae_restrict_mem hS] with z hsum hcells hz_mem
  rw [hsum]
  have h_eq : ∀ j : Fin N, cell j z = if j = k then c k z.2 else 0 := by
    intro j
    rw [hcells j]
    by_cases hjk : j = k
    · subst hjk
      simp [hz_mem]
    · rw [ite_eq_right hjk]
      have hdisj : Disjoint
          (Set.Ioc (multiEulerTime h j.val) (multiEulerTime h (j.val + 1)))
          (Set.Ioc (multiEulerTime h k.val) (multiEulerTime h (k.val + 1))) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · exact Set.Ioc_disjoint_Ioc_of_le (multiEulerTime_mono h (Nat.succ_le_of_lt hlt))
        · exact (Set.Ioc_disjoint_Ioc_of_le (multiEulerTime_mono h (Nat.succ_le_of_lt hgt))).symm
      have hnot : z ∉ Set.Ioc (multiEulerTime h j.val) (multiEulerTime h (j.val + 1)) ×ˢ
          (Set.univ : Set Ω) := fun hmem ↦ hdisj.notMem_of_mem_left hmem.1 hz_mem.1
      rw [Set.indicator_of_notMem hnot]
  simp [h_eq]

omit [IsProbabilityMeasure μ] in
private lemma setIntegral_Ioc_split_grid {T h : ℝ≥0} {N : ℕ} {t : ℝ≥0}
    (ht : t ≤ multiEulerTime h N) (f : ℝ≥0 × Ω → ℝ)
    (hf : Integrable f (trimMeasureT (μ := μ) T ℱ)) :
    ∫ z in Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω), f z ∂(trimMeasureT (μ := μ) T ℱ) =
      ∑ k : Fin N, ∫ z in (Set.Ioc (min (multiEulerTime h k.val) t)
        (min (multiEulerTime h (k.val + 1)) t)) ×ˢ (Set.univ : Set Ω), f z
          ∂(trimMeasureT (μ := μ) T ℱ) := by
  let I : Fin N → Set (ℝ≥0 × Ω) := fun k ↦
    Set.Ioc (min (multiEulerTime h k.val) t) (min (multiEulerTime h (k.val + 1)) t) ×ˢ Set.univ
  have hI_meas : ∀ k : Fin N, MeasurableSet[ℱ.predictable] (I k) := fun k ↦
    measurableSet_predictable_Ioc_prod _ _ MeasurableSet.univ
  have h_union : Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω) =
      ⋃ k ∈ (Finset.univ : Finset (Fin N)), I k := by
    ext ⟨u, ω⟩
    simp only [I, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true, Set.mem_iUnion,
      Finset.mem_univ, exists_true_left]
    constructor
    · rintro ⟨hu0, hut⟩
      have huN : u ≤ multiEulerTime h N := hut.trans ht
      have h_ex : ∀ n : ℕ, u ≤ multiEulerTime h n →
          ∃ k : ℕ, k < n ∧ multiEulerTime h k < u ∧ u ≤ multiEulerTime h (k + 1) := by
        intro n hun
        induction n with
        | zero =>
          simp only [multiEulerTime_zero, le_zero_iff] at hun
          subst hun
          exact (lt_irrefl 0 hu0).elim
        | succ n ihn =>
          by_cases hle : u ≤ multiEulerTime h n
          · obtain ⟨k, hkn, hk1, hk2⟩ := ihn hle
            exact ⟨k, hkn.trans (Nat.lt_succ_self n), hk1, hk2⟩
          · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hle, hun⟩
      obtain ⟨k, hkN, hk1, hk2⟩ := h_ex N huN
      exact ⟨⟨k, hkN⟩, lt_of_le_of_lt (min_le_left _ _) hk1, le_min hk2 hut⟩
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨(zero_le (a := min (multiEulerTime h k.val) t)).trans_lt hk1,
        hk2.trans (min_le_right _ _)⟩
  have h_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) I := by
    intro i _ j _ hij
    refine Set.disjoint_prod.mpr (Or.inl ?_)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact Set.Ioc_disjoint_Ioc_of_le
        (min_le_min (multiEulerTime_mono h (Nat.succ_le_of_lt hlt)) le_rfl)
    · exact (Set.Ioc_disjoint_Ioc_of_le
        (min_le_min (multiEulerTime_mono h (Nat.succ_le_of_lt hgt)) le_rfl)).symm
  rw [h_union]
  exact integral_biUnion_finset Finset.univ (fun k _ ↦ hI_meas k) h_disj
    (fun k _ ↦ hf.integrableOn)

/-- Shared single-cell `L²` discrepancy bound for either drift or a diffusion column over
`Set.Ioc a b ×ˢ Set.univ`, where `t_k ≤ a ≤ b ≤ t_{k+1}`. -/
private lemma multi_sde_euler_cell_diff_le
    {T h : ℝ≥0} {N : ℕ} (hNT : multiEulerTime h N ≤ T)
    (X Xbar : ℝ≥0 → Ω → MultiState d)
    (hX_t_mem : ∀ u ≤ T, MemLp (X u) 2 μ)
    {M_sol C_inc : ℝ} (_hM_nn : 0 ≤ M_sol) (hC_inc_nn : 0 ≤ C_inc)
    (hX_mom : ∀ u ≤ T, ∫ ω, ‖X u ω‖ ^ 2 ∂μ ≤ M_sol)
    (hX_inc : ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T → ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂μ ≤ C_inc * ((t : ℝ) - s))
    (g : ℝ → MultiState d → MultiState d) (L : ℝ≥0) (K_t : ℝ) (hK_nn : 0 ≤ K_t)
    (hg_lip : ∀ r : ℝ, LipschitzWith L (g r))
    (hg_time : ∀ r₁ r₂ : ℝ, ∀ x : MultiState d,
      ‖g r₂ x - g r₁ x‖ ≤ K_t * (1 + ‖x‖) * Real.sqrt |r₂ - r₁|)
    (G GE : Fin d → PredictableL2 μ ℱ T)
    (hG_ae : ∀ a : Fin d, ⇑(G a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ g (z.1 : ℝ) (X z.1 z.2) a)
    (k : Fin N) (Xcell : Ω → MultiState d) (hXcell_mem : MemLp Xcell 2 μ)
    (hXcell_ae : Xcell =ᵐ[μ] Xbar (multiEulerTime h k.val))
    (hGE_ae : ∀ a : Fin d, ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
        (Set.Ioc (multiEulerTime h k.val) (multiEulerTime h (k.val + 1)) ×ˢ (Set.univ : Set Ω))),
      GE a z = g (multiEulerTime h k.val : ℝ) (Xcell z.2) a)
    {a b : ℝ≥0} (hka : multiEulerTime h k.val ≤ a) (hab : a ≤ b)
    (hbk1 : b ≤ multiEulerTime h (k.val + 1)) :
    ∑ i : Fin d, ∫ z in Set.Ioc a b ×ˢ (Set.univ : Set Ω), (G i z - GE i z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤
      ((b : ℝ) - a) * (6 * K_t ^ 2 * (1 + M_sol) * (h : ℝ) +
        3 * (L : ℝ) ^ 2 * C_inc * (h : ℝ) +
        3 * (L : ℝ) ^ 2 * ∫ ω, ‖X (multiEulerTime h k.val) ω -
          Xbar (multiEulerTime h k.val) ω‖ ^ 2 ∂μ) := by
  let tk := multiEulerTime h k.val
  let tk1 := multiEulerTime h (k.val + 1)
  have htk1T : tk1 ≤ T := (multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT
  have htkT : tk ≤ T := (multiEulerTime_mono h (Nat.le_succ k.val)).trans htk1T
  have hbT : b ≤ T := hbk1.trans htk1T
  have hI_sub : Set.Ioc a b ×ˢ (Set.univ : Set Ω) ⊆ Set.Ioc tk tk1 ×ˢ (Set.univ : Set Ω) :=
    Set.prod_mono (Set.Ioc_subset_Ioc hka hbk1) Set.Subset.rfl
  let B : ℝ := 6 * K_t ^ 2 * (1 + M_sol) * (h : ℝ) + 3 * (L : ℝ) ^ 2 * C_inc * (h : ℝ) +
    3 * (L : ℝ) ^ 2 * ∫ ω, ‖X tk ω - Xbar tk ω‖ ^ 2 ∂μ
  have hB_int : IntegrableOn (fun _ : ℝ≥0 ↦ B) (Set.Ioc a b) timeMeasure := by
    rw [IntegrableOn, integrable_const_iff]
    exact Or.inr ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have h_diff_ae : ∀ i : Fin d, ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω))),
      ⇑(G i - GE i) z = (g (z.1 : ℝ) (X z.1 z.2) i - g (tk : ℝ) (Xcell z.2) i) := by
    intro i
    have hGE_res := ae_mono (Measure.restrict_mono hI_sub le_rfl) (hGE_ae i)
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (G i) (GE i)),
      ae_restrict_of_ae (hG_ae i), hGE_res] with z hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have h_norm_eq : ∑ i : Fin d, ∫ z in Set.Ioc a b ×ˢ (Set.univ : Set Ω), (G i z - GE i z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) =
      ∑ i : Fin d, ∫ z in Set.Ioc a b ×ˢ (Set.univ : Set Ω), ((G i - GE i) z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) := by
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_restrict_of_ae ?_)
    exact (Lp.coeFn_sub (G i) (GE i)).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz]; rfl
  rw [h_norm_eq]
  refine (predictableL2_fin_band_sq_le hbT (fun i ↦ G i - GE i)
    (fun u ω ↦ g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)) h_diff_ae (fun _ ↦ B) hB_int
    fun u hu ↦ ?_).trans ?_
  · have htu : tk ≤ u := hka.trans hu.1.le
    have hutk1 : u ≤ tk1 := hu.2.trans hbk1
    have huT : u ≤ T := hu.2.trans hbT
    have h_utk_le : (u : ℝ) - tk ≤ h := by
      have h1 : (u : ℝ) ≤ tk1 := NNReal.coe_le_coe.mpr hutk1
      have h2 := multiEulerTime_succ_sub h k.val
      dsimp only [tk, tk1] at h1 h2 ⊢
      linarith
    have hXu_mem := hX_t_mem u huT
    have hXtk_mem := hX_t_mem tk htkT
    let f1 : Ω → ℝ := fun ω ↦ 6 * K_t ^ 2 * (1 + ‖X u ω‖ ^ 2) * (h : ℝ)
    let f2 : Ω → ℝ := fun ω ↦ 3 * (L : ℝ) ^ 2 * ‖X u ω - X tk ω‖ ^ 2
    let f3 : Ω → ℝ := fun ω ↦ 3 * (L : ℝ) ^ 2 * ‖X tk ω - Xcell ω‖ ^ 2
    have hi1 : Integrable f1 μ :=
      ((integrable_const (1 : ℝ)).add hXu_mem.norm.integrable_sq).const_mul _ |>.mul_const _
    have hi2 : Integrable f2 μ := ((hXu_mem.sub hXtk_mem).norm.integrable_sq).const_mul _
    have hi3 : Integrable f3 μ := ((hXtk_mem.sub hXcell_mem).norm.integrable_sq).const_mul _
    have h_pt : ∀ ω, ‖g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)‖ ^ 2 ≤
        f1 ω + f2 ω + f3 ω := by
      intro ω
      have d1 := hg_time (tk : ℝ) (u : ℝ) (X u ω)
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htu))] at d1
      have d2 := (hg_lip (tk : ℝ)).dist_le_mul (X u ω) (X tk ω)
      have d3 := (hg_lip (tk : ℝ)).dist_le_mul (X tk ω) (Xcell ω)
      rw [dist_eq_norm, dist_eq_norm] at d2 d3
      have htri : ‖g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)‖ ≤
          K_t * (1 + ‖X u ω‖) * Real.sqrt ((u : ℝ) - tk) +
            (L : ℝ) * ‖X u ω - X tk ω‖ + (L : ℝ) * ‖X tk ω - Xcell ω‖ := by
        have h_id : g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω) =
            (g (u : ℝ) (X u ω) - g (tk : ℝ) (X u ω)) +
              (g (tk : ℝ) (X u ω) - g (tk : ℝ) (X tk ω)) +
              (g (tk : ℝ) (X tk ω) - g (tk : ℝ) (Xcell ω)) := by abel
        rw [h_id]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add d1 d2) d3)
      have hsq3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := fun x y z ↦ by
        nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
      have h_t1' : 3 * (K_t * (1 + ‖X u ω‖) * Real.sqrt ((u : ℝ) - tk)) ^ 2 ≤ f1 ω := by
        have h12 : (1 + ‖X u ω‖) ^ 2 ≤ 2 * (1 + ‖X u ω‖ ^ 2) := by
          nlinarith [sq_nonneg (1 - ‖X u ω‖)]
        have hr_sq : (Real.sqrt ((u : ℝ) - tk)) ^ 2 ≤ (h : ℝ) := by
          rw [Real.sq_sqrt (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htu))]
          exact h_utk_le
        calc 3 * (K_t * (1 + ‖X u ω‖) * Real.sqrt ((u : ℝ) - tk)) ^ 2
            = 3 * K_t ^ 2 * (1 + ‖X u ω‖) ^ 2 * (Real.sqrt ((u : ℝ) - tk)) ^ 2 := by ring
          _ ≤ 3 * K_t ^ 2 * (2 * (1 + ‖X u ω‖ ^ 2)) * (h : ℝ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left h12 (by positivity)) hr_sq (sq_nonneg _)
                (by positivity)
          _ = f1 ω := by simp only [f1]; ring
      have h_t2 : 3 * ((L : ℝ) * ‖X u ω - X tk ω‖) ^ 2 = f2 ω := by simp only [f2]; ring
      have h_t3 : 3 * ((L : ℝ) * ‖X tk ω - Xcell ω‖) ^ 2 = f3 ω := by simp only [f3]; ring
      have h_sq_tri : ‖g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)‖ ^ 2 ≤
          3 * (K_t * (1 + ‖X u ω‖) * Real.sqrt ((u : ℝ) - tk)) ^ 2 +
            3 * ((L : ℝ) * ‖X u ω - X tk ω‖) ^ 2 +
            3 * ((L : ℝ) * ‖X tk ω - Xcell ω‖) ^ 2 := by
        have h_abs : |‖g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)‖| ≤
            |K_t * (1 + ‖X u ω‖) * Real.sqrt ((u : ℝ) - tk) +
              (L : ℝ) * ‖X u ω - X tk ω‖ + (L : ℝ) * ‖X tk ω - Xcell ω‖| := by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact htri
        exact (sq_le_sq.mpr h_abs).trans (hsq3 _ _ _)
      linarith
    have hi_lhs : Integrable (fun ω ↦ ‖g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)‖ ^ 2) μ := by
      have h_asm : AEStronglyMeasurable (fun ω ↦ g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)) μ :=
        ((hg_lip (u : ℝ)).continuous.comp_aestronglyMeasurable hXu_mem.aestronglyMeasurable).sub
          ((hg_lip (tk : ℝ)).continuous.comp_aestronglyMeasurable hXcell_mem.aestronglyMeasurable)
      refine ((hi1.add hi2).add hi3).mono' (h_asm.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact h_pt ω
    have h_int_f1 : ∫ ω, f1 ω ∂μ ≤ 6 * K_t ^ 2 * (1 + M_sol) * (h : ℝ) := by
      have hadd1 : ∫ ω, (1 + ‖X u ω‖ ^ 2) ∂μ = 1 + ∫ ω, ‖X u ω‖ ^ 2 ∂μ := by
        rw [integral_add (integrable_const (1 : ℝ)) hXu_mem.norm.integrable_sq, integral_const,
          smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
      have hf1_eq : ∫ ω, f1 ω ∂μ = 6 * K_t ^ 2 * (1 + ∫ ω, ‖X u ω‖ ^ 2 ∂μ) * (h : ℝ) := by
        simp only [f1, integral_mul_const, integral_const_mul, hadd1]
      rw [hf1_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hX_mom u huT)) (by positivity)) h.coe_nonneg
    have h_int_f2 : ∫ ω, f2 ω ∂μ ≤ 3 * (L : ℝ) ^ 2 * C_inc * (h : ℝ) := by
      simp only [f2, integral_const_mul]
      calc 3 * (L : ℝ) ^ 2 * ∫ ω, ‖X u ω - X tk ω‖ ^ 2 ∂μ
          ≤ 3 * (L : ℝ) ^ 2 * (C_inc * ((u : ℝ) - tk)) :=
            mul_le_mul_of_nonneg_left (hX_inc htu huT) (by positivity)
        _ ≤ 3 * (L : ℝ) ^ 2 * (C_inc * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_utk_le hC_inc_nn) (by positivity)
        _ = 3 * (L : ℝ) ^ 2 * C_inc * (h : ℝ) := by ring
    have h_int_f3 : ∫ ω, f3 ω ∂μ = 3 * (L : ℝ) ^ 2 * ∫ ω, ‖X tk ω - Xbar tk ω‖ ^ 2 ∂μ := by
      simp only [f3, integral_const_mul]
      congr 1
      refine integral_congr_ae (hXcell_ae.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω]
    have h_int_sum : ∫ ω, (f1 ω + f2 ω + f3 ω) ∂μ =
        (∫ ω, f1 ω ∂μ) + (∫ ω, f2 ω ∂μ) + (∫ ω, f3 ω ∂μ) := by
      rw [integral_add (f := fun ω ↦ f1 ω + f2 ω) (hi1.add hi2) hi3, integral_add hi1 hi2]
    calc ∫ ω, ‖g (u : ℝ) (X u ω) - g (tk : ℝ) (Xcell ω)‖ ^ 2 ∂μ
        ≤ ∫ ω, (f1 ω + f2 ω + f3 ω) ∂μ := integral_mono hi_lhs ((hi1.add hi2).add hi3) h_pt
      _ = (∫ ω, f1 ω ∂μ) + (∫ ω, f2 ω ∂μ) + (∫ ω, f3 ω ∂μ) := h_int_sum
      _ ≤ B := by simp only [B]; linarith
  · rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]

/-- **Strong `L²` convergence of continuous-time multidimensional Euler–Maruyama (`4.25`):**
For any horizon `T ≥ 0`, any `MultiSDEEulerTimeData S`, any `ℱ₀`-measurable `L²` initial state
`X₀`, and any strong SDE solution `(X, bZ, HZ)` on `[0, T]`, there exists a step-independent
constant `C ≥ 0` (depending only on `T`, `d`, `m`, `S`, and `𝔼‖X₀‖²`) such that for every step
size `h ≥ 0` and step count `N` with `N * h ≤ T`, the continuous Euler interpolation
`X̄ := multiEulerContinuous hW T S hX₀ hX₀_mem h N hNT` satisfies
`𝔼‖X_t - X̄_t‖² ≤ C * h` uniformly for all `t ≤ N * h`.

Adapted from [mathfin2026calculus]: differs from 1D scalar autonomous Euler convergence by
proving `O(h)` squared-error / `O(√h)` `L²` convergence for `d`-dimensional `m`-noise
nonautonomous time-Hölder SDEs with `L²` initial data. -/
@[main_result, cite mathfin2026calculus "WienerEulerConvergence: continuous strong L2 error"
  (relation := adapted)]
theorem multi_sde_euler_strong_l2_error
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T (S.toSDEData ℱ μ) X₀ X bZ HZ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (N : ℕ) (hNT : multiEulerTime h N ≤ T),
      ∀ t ≤ multiEulerTime h N,
        ∫ ω, ‖X t ω - multiEulerContinuous hW T S hX₀ hX₀_mem h N hNT t ω‖ ^ 2 ∂μ ≤
          C * (h : ℝ) := by
  let Sd := S.toSDEData ℱ μ
  let M_sol : ℝ := (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
      6 * ((T : ℝ) * ∫ z, ‖Sd.drift z.1 z.2 0‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
        ∑ j : Fin m, ∫ z, ‖Sd.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))) *
    Real.exp (6 * ((T : ℝ) * (Sd.driftLip : ℝ) ^ 2 + (m : ℝ) * (Sd.diffLip : ℝ) ^ 2) * T)
  have hM_nn : 0 ≤ M_sol := by
    refine mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))))
      (Real.exp_pos _).le
  have hX_mom : ∀ u ≤ T, ∫ ω, ‖X u ω‖ ^ 2 ∂μ ≤ M_sol := fun u huT ↦ by
    have hmom := multi_sde_l2_moment_bound hW T Sd hX₀ hX₀_mem hX u huT
    refine hmom.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr huT) (by positivity)
    · refine add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (add_nonneg
          (mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
  obtain ⟨C_inc, hC_inc_nn, hX_inc⟩ := multi_sde_increment_second_moment_le hW T S hX₀ hX₀_mem hX
  have hX_t_mem : ∀ u ≤ T, MemLp (X u) 2 μ := fun u huT ↦
    (multiItoProcess_memLp hW T hX₀_mem bZ HZ huT).ae_eq
      (hX.equation.mono fun ω hω ↦ (hω u huT).symm)
  let Ab : ℝ := 6 * S.timeHolder ^ 2 * (1 + M_sol) + 3 * (S.driftLip : ℝ) ^ 2 * C_inc
  let Aσ : ℝ := 6 * S.timeHolder ^ 2 * (1 + M_sol) + 3 * (S.diffLip : ℝ) ^ 2 * C_inc
  let C₁ : ℝ := 2 * (T : ℝ) ^ 2 * Ab + 2 * (m : ℝ) * (T : ℝ) * Aσ
  let C₂ : ℝ := 6 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2)
  let C : ℝ := C₁ * Real.exp (C₂ * (T : ℝ))
  have hAb_nn : 0 ≤ Ab := by positivity
  have hAσ_nn : 0 ≤ Aσ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC_nn : 0 ≤ C := mul_nonneg hC₁_nn (Real.exp_pos _).le
  refine ⟨C, hC_nn, fun h N hNT t htN ↦ ?_⟩
  let Xbar := multiEulerContinuous hW T S hX₀ hX₀_mem h N hNT
  let bE := multiEulerDriftIntegrand hW T S hX₀ hX₀_mem h N hNT
  let HE := multiEulerDiffIntegrand hW T S hX₀ hX₀_mem h N hNT
  let u : ℝ≥0 → ℝ := fun s ↦ ∫ ω, ‖X s ω - Xbar s ω‖ ^ 2 ∂μ
  have hXbar_t_mem : ∀ s ≤ T, MemLp (Xbar s) 2 μ := fun s hsT ↦
    multiEulerContinuous_memLp hW T S hX₀ hX₀_mem h N hNT hsT
  let ψ : ℝ → ℝ := fun r ↦ ∑ k : Fin N,
    if r ∈ Set.Ioc (multiEulerTime h k.val : ℝ) (multiEulerTime h (k.val + 1) : ℝ)
    then u (multiEulerTime h k.val) else 0
  have hψ_nn : ∀ r, 0 ≤ ψ r := fun r ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact integral_nonneg fun _ ↦ sq_nonneg _
    · exact le_rfl
  have h_bE_cell : ∀ (a : Fin d) (k : Fin N), ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
      (Set.Ioc (multiEulerTime h k.val) (multiEulerTime h (k.val + 1)) ×ˢ (Set.univ : Set Ω))),
      bE a z = S.drift (multiEulerTime h k.val : ℝ)
        (multiEulerState S.drift S.diff W h X₀ k.val z.2) a := fun a k ↦
    euler_sum_ae_on_cell
      (fun j : Fin N ↦ fun ω ↦ S.drift (multiEulerTime h j.val : ℝ)
        (multiEulerState S.drift S.diff W h X₀ j.val ω) a)
      (fun j : Fin N ↦ multiEulerDriftCell hW T S hX₀ hX₀_mem h j.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt j.isLt)).trans hNT) a)
      (fun j ↦ multiEulerDriftCell_ae hW T S hX₀ hX₀_mem h j.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt j.isLt)).trans hNT) a) k
  have h_HE_cell : ∀ (a : Fin d) (j : Fin m) (k : Fin N),
      ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
        (Set.Ioc (multiEulerTime h k.val) (multiEulerTime h (k.val + 1)) ×ˢ (Set.univ : Set Ω))),
      HE a j z = S.diff (multiEulerTime h k.val : ℝ)
        (multiEulerState S.drift S.diff W h X₀ k.val z.2) j a := fun a j k ↦
    euler_sum_ae_on_cell
      (fun r : Fin N ↦ fun ω ↦ S.diff (multiEulerTime h r.val : ℝ)
        (multiEulerState S.drift S.diff W h X₀ r.val ω) j a)
      (fun r : Fin N ↦ multiEulerDiffCell hW T S hX₀ hX₀_mem h r.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt r.isLt)).trans hNT) a j)
      (fun r ↦ multiEulerDiffCell_ae hW T S hX₀ hX₀_mem h r.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt r.isLt)).trans hNT) a j) k
  have h_u_ineq : ∀ s ≤ multiEulerTime h N, u s ≤
      C₁ * (h : ℝ) + C₂ * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by
    intro s hsN
    have hsT : s ≤ T := hsN.trans hNT
    have h_eq : u s = ∫ ω, ‖multiItoProcess hW T X₀ (bZ - bE) (HZ - HE) s ω -
        multiItoProcess hW T X₀ (bZ - bE) (HZ - HE) 0 ω‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hX.equation, multiDriftProcess_sub_ae T ℱ bZ bE,
        multiItoIntegralAt_sub_ae hW T HZ HE] with ω hω hd hi
      have heq_sub : X s ω - Xbar s ω =
          multiItoProcess hW T X₀ (bZ - bE) (HZ - HE) s ω -
            multiItoProcess hW T X₀ (bZ - bE) (HZ - HE) 0 ω := by
        rw [hω s hsT, multiItoProcess_zero]
        simp only [multiItoProcess, Xbar, multiEulerContinuous, ← hd s hsT, ← hi s hsT]
        abel
      rw [heq_sub]
    have h_proc : u s ≤ 2 * (s : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
          (bZ a z - bE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
        2 * ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
          (HZ a j z - HE a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
      rw [h_eq]
      have h1 := multiItoProcess_norm_sq_sub_le hW T X₀ (bZ - bE) (HZ - HE) (zero_le (a := s)) hsT
      have h_b_eq : ∀ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
            ((bZ - bE) a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
          ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), (bZ a z - bE a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) := fun a ↦
        integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_sub (bZ a) (bE a)).mono fun z hz ↦ by
          change (⇑(bZ a - bE a) z) ^ 2 = (bZ a z - bE a z) ^ 2
          rw [hz]; rfl))
      have h_H_eq : ∀ a j, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
            ((HZ - HE) a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
          ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), (HZ a j z - HE a j z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) := fun a j ↦
        integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_sub (HZ a j) (HE a j)).mono fun z hz ↦ by
          change (⇑(HZ a j - HE a j) z) ^ 2 = (HZ a j z - HE a j z) ^ 2
          rw [hz]; rfl))
      simp_rw [h_b_eq, h_H_eq] at h1
      simpa only [NNReal.coe_zero, sub_zero] using h1
    let ak : Fin N → ℝ≥0 := fun k ↦ min (multiEulerTime h k.val) s
    let bk : Fin N → ℝ≥0 := fun k ↦ min (multiEulerTime h (k.val + 1)) s
    have h_int_ψ_k : ∀ k : Fin N, (multiEulerTime h k.val ≤ s) →
        ((bk k : ℝ) - ak k) * u (multiEulerTime h k.val) =
          ∫ r in Set.Ioc (ak k : ℝ) (bk k : ℝ), ψ r := by
      intro k hk_le
      have hak : ak k = multiEulerTime h k.val := min_eq_left hk_le
      have hbk_k1 : bk k ≤ multiEulerTime h (k.val + 1) := min_le_left _ _
      have hab : ak k ≤ bk k := min_le_min (multiEulerTime_mono h (Nat.le_succ k.val)) le_rfl
      have h_on : ∀ r ∈ Set.Ioc (ak k : ℝ) (bk k : ℝ), ψ r = u (multiEulerTime h k.val) := by
        intro r hr
        have hrk : r ∈ Set.Ioc (multiEulerTime h k.val : ℝ) (multiEulerTime h (k.val + 1) : ℝ) :=
          ⟨lt_of_eq_of_lt (by rw [hak]) hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hbk_k1)⟩
        have h_term : ∀ j : Fin N, (if r ∈ Set.Ioc (multiEulerTime h j.val : ℝ)
            (multiEulerTime h (j.val + 1) : ℝ) then u (multiEulerTime h j.val) else 0) =
            if j = k then u (multiEulerTime h k.val) else 0 := by
          intro j
          by_cases hjk : j = k
          · subst hjk; simp [hrk]
          · simp only [hjk, ↓reduceIte]
            have hdisj : Disjoint
                (Set.Ioc (multiEulerTime h j.val : ℝ) (multiEulerTime h (j.val + 1) : ℝ))
                (Set.Ioc (multiEulerTime h k.val : ℝ) (multiEulerTime h (k.val + 1) : ℝ)) := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
              · exact Set.Ioc_disjoint_Ioc_of_le
                  (NNReal.coe_le_coe.mpr (multiEulerTime_mono h (Nat.succ_le_of_lt hlt)))
              · exact (Set.Ioc_disjoint_Ioc_of_le
                  (NNReal.coe_le_coe.mpr (multiEulerTime_mono h (Nat.succ_le_of_lt hgt)))).symm
            exact ite_eq_right (fun hm ↦ hdisj.notMem_of_mem_left hm hrk)
        calc ψ r = ∑ j : Fin N, (if j = k then u (multiEulerTime h k.val) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ h_term j
          _ = u (multiEulerTime h k.val) := by simp
      rw [setIntegral_congr_fun measurableSet_Ioc h_on, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.mpr hab)]
    have h_sum_ψ : ∑ k : Fin N, ((bk k : ℝ) - ak k) * u (multiEulerTime h k.val) =
        ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by
      let J : Fin N → Set ℝ := fun k ↦ Set.Ioc (ak k : ℝ) (bk k : ℝ)
      have h_eq_int : ∑ k : Fin N, ((bk k : ℝ) - ak k) * u (multiEulerTime h k.val) =
          ∑ k : Fin N, ∫ r in J k, ψ r := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hks : multiEulerTime h k.val ≤ s
        · exact h_int_ψ_k k hks
        · have hsk : s ≤ multiEulerTime h k.val := (lt_of_not_ge hks).le
          have h_ak : ak k = s := min_eq_right hsk
          have h_bk : bk k = s :=
            min_eq_right (hsk.trans (multiEulerTime_mono h (Nat.le_succ k.val)))
          simp [J, h_ak, h_bk]
      have h_union_r : Set.Ioc (0 : ℝ) (s : ℝ) = ⋃ k ∈ (Finset.univ : Finset (Fin N)), J k := by
        ext r
        simp only [J, Set.mem_Ioc, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
        constructor
        · rintro ⟨hr0, hrs⟩
          let r' : ℝ≥0 := ⟨r, hr0.le⟩
          have hr'N : r' ≤ multiEulerTime h N := (show r' ≤ s from hrs).trans hsN
          have h_ex : ∀ n : ℕ, r' ≤ multiEulerTime h n →
              ∃ k : ℕ, k < n ∧ multiEulerTime h k < r' ∧ r' ≤ multiEulerTime h (k + 1) := by
            intro n hn
            induction n with
            | zero =>
              simp only [multiEulerTime_zero, le_zero_iff] at hn
              have : r = 0 := congrArg NNReal.toReal hn
              linarith
            | succ n ihn =>
              by_cases hle : r' ≤ multiEulerTime h n
              · obtain ⟨k, hkn, hk1, hk2⟩ := ihn hle
                exact ⟨k, hkn.trans (Nat.lt_succ_self n), hk1, hk2⟩
              · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hle, hn⟩
          obtain ⟨k, hkN, hk1, hk2⟩ := h_ex N hr'N
          exact ⟨⟨k, hkN⟩, lt_of_le_of_lt (NNReal.coe_le_coe.mpr (min_le_left _ _)) hk1,
            le_min (NNReal.coe_le_coe.mpr hk2) hrs⟩
        · rintro ⟨k, hk1, hk2⟩
          exact ⟨lt_of_le_of_lt (ak k).coe_nonneg hk1,
            hk2.trans (NNReal.coe_le_coe.mpr (min_le_right _ _))⟩
      have h_disj_r : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) J := by
        intro i _ j _ hij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
            (min_le_min (multiEulerTime_mono h (Nat.succ_le_of_lt hlt)) le_rfl))
        · exact (Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
            (min_le_min (multiEulerTime_mono h (Nat.succ_le_of_lt hgt)) le_rfl))).symm
      have hψ_int : IntegrableOn ψ (Set.Ioc (0 : ℝ) (s : ℝ)) volume := by
        rw [IntegrableOn]
        refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
        have h_ind : (fun r ↦ if r ∈ Set.Ioc (multiEulerTime h k.val : ℝ)
            (multiEulerTime h (k.val + 1) : ℝ) then u (multiEulerTime h k.val) else 0) =
            (Set.Ioc (multiEulerTime h k.val : ℝ) (multiEulerTime h (k.val + 1) : ℝ)).indicator
              (fun _ ↦ u (multiEulerTime h k.val)) := by
          ext r; simp [Set.indicator_apply]
        rw [h_ind]
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (s : ℝ))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        exact (integrable_const (u (multiEulerTime h k.val))).indicator measurableSet_Ioc
      rw [h_eq_int, ← integral_biUnion_finset (Finset.univ : Finset (Fin N))
        (fun _ _ ↦ measurableSet_Ioc) h_disj_r
        (fun k _ ↦ hψ_int.mono_set (by
          rw [h_union_r]
          exact fun _ hx ↦ Set.mem_biUnion (Finset.mem_univ k) hx)), ← h_union_r]
    have h_sum_len : ∑ k : Fin N, ((bk k : ℝ) - ak k) = (s : ℝ) := by
      let J : Fin N → Set ℝ := fun k ↦ Set.Ioc (ak k : ℝ) (bk k : ℝ)
      have h_eq1 : ∑ k : Fin N, ((bk k : ℝ) - ak k) = ∑ k : Fin N, ∫ _ in J k, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hab : ak k ≤ bk k := min_le_min (multiEulerTime_mono h (Nat.le_succ k.val)) le_rfl
        rw [setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.mpr hab)]
      have h_union_r : Set.Ioc (0 : ℝ) (s : ℝ) = ⋃ k ∈ (Finset.univ : Finset (Fin N)), J k := by
        ext r
        simp only [J, Set.mem_Ioc, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
        constructor
        · rintro ⟨hr0, hrs⟩
          let r' : ℝ≥0 := ⟨r, hr0.le⟩
          have hr'N : r' ≤ multiEulerTime h N := (show r' ≤ s from hrs).trans hsN
          have h_ex : ∀ n : ℕ, r' ≤ multiEulerTime h n →
              ∃ k : ℕ, k < n ∧ multiEulerTime h k < r' ∧ r' ≤ multiEulerTime h (k + 1) := by
            intro n hn
            induction n with
            | zero =>
              simp only [multiEulerTime_zero, le_zero_iff] at hn
              have : r = 0 := congrArg NNReal.toReal hn
              linarith
            | succ n ihn =>
              by_cases hle : r' ≤ multiEulerTime h n
              · obtain ⟨k, hkn, hk1, hk2⟩ := ihn hle
                exact ⟨k, hkn.trans (Nat.lt_succ_self n), hk1, hk2⟩
              · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hle, hn⟩
          obtain ⟨k, hkN, hk1, hk2⟩ := h_ex N hr'N
          exact ⟨⟨k, hkN⟩, lt_of_le_of_lt (NNReal.coe_le_coe.mpr (min_le_left _ _)) hk1,
            le_min (NNReal.coe_le_coe.mpr hk2) hrs⟩
        · rintro ⟨k, hk1, hk2⟩
          exact ⟨lt_of_le_of_lt (ak k).coe_nonneg hk1,
            hk2.trans (NNReal.coe_le_coe.mpr (min_le_right _ _))⟩
      have h_disj_r : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) J := by
        intro i _ j _ hij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
            (min_le_min (multiEulerTime_mono h (Nat.succ_le_of_lt hlt)) le_rfl))
        · exact (Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
            (min_le_min (multiEulerTime_mono h (Nat.succ_le_of_lt hgt)) le_rfl))).symm
      rw [h_eq1, ← integral_biUnion_finset (Finset.univ : Finset (Fin N))
        (fun _ _ ↦ measurableSet_Ioc) h_disj_r
        (fun k _ ↦ integrableOn_const (by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top)), ← h_union_r, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le s.coe_nonneg, sub_zero]
    have h_cell_bnd : ∀ (g : ℝ → MultiState d → MultiState d) (L : ℝ≥0)
        (hg_lip : ∀ r : ℝ, LipschitzWith L (g r))
        (hg_time : ∀ r₁ r₂ : ℝ, ∀ x : MultiState d,
          ‖g r₂ x - g r₁ x‖ ≤ S.timeHolder * (1 + ‖x‖) * Real.sqrt |r₂ - r₁|)
        (G GE : Fin d → PredictableL2 μ ℱ T)
        (hG_ae : ∀ a : Fin d, ⇑(G a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun z ↦ g (z.1 : ℝ) (X z.1 z.2) a)
        (hGE_cell : ∀ (a : Fin d) (k : Fin N), ∀ᵐ z : ℝ≥0 × Ω ∂((trimMeasureT (μ := μ) T ℱ).restrict
          (Set.Ioc (multiEulerTime h k.val) (multiEulerTime h (k.val + 1)) ×ˢ (Set.univ : Set Ω))),
          GE a z = g (multiEulerTime h k.val : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k.val z.2) a),
        ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω), (G a z - GE a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (s : ℝ) * (6 * S.timeHolder ^ 2 * (1 + M_sol) + 3 * (L : ℝ) ^ 2 * C_inc) * (h : ℝ) +
            3 * (L : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by
      intro g L hg_lip hg_time G GE hG_ae hGE_cell
      have h_split_a : ∀ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
            (G a z - GE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
          ∑ k : Fin N, ∫ z in Set.Ioc (ak k) (bk k) ×ˢ (Set.univ : Set Ω),
            (G a z - GE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := fun a ↦
        setIntegral_Ioc_split_grid hsN (fun z ↦ (G a z - GE a z) ^ 2)
          (((Lp.memLp (G a)).sub (Lp.memLp (GE a))).integrable_sq.congr
            (ae_of_all _ fun _ ↦ rfl))
      simp_rw [h_split_a]
      rw [Finset.sum_comm]
      have h_each_k : ∀ k : Fin N, ∑ a : Fin d, ∫ z in Set.Ioc (ak k) (bk k) ×ˢ (Set.univ : Set Ω),
            (G a z - GE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
          ((bk k : ℝ) - ak k) * ((6 * S.timeHolder ^ 2 * (1 + M_sol) +
            3 * (L : ℝ) ^ 2 * C_inc) * (h : ℝ)) +
          3 * (L : ℝ) ^ 2 * (((bk k : ℝ) - ak k) * u (multiEulerTime h k.val)) := by
        intro k
        by_cases hks : multiEulerTime h k.val ≤ s
        · have hak : ak k = multiEulerTime h k.val := min_eq_left hks
          have hbk1 : bk k ≤ multiEulerTime h (k.val + 1) := min_le_left _ _
          have hab : ak k ≤ bk k := min_le_min (multiEulerTime_mono h (Nat.le_succ k.val)) le_rfl
          have htkT : multiEulerTime h k.val ≤ T :=
            ((multiEulerTime_mono h (Nat.le_succ k.val)).trans
              ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT))
          have hcell_mem := (multiEulerState_adapted_and_memLp hW T S hX₀ hX₀_mem h k.val htkT).2
          have hcell_ae :=
            (multiEulerContinuous_at_grid hW T S hX₀ hX₀_mem h N hNT k.val k.isLt.le).symm
          refine (multi_sde_euler_cell_diff_le hNT X Xbar hX_t_mem hM_nn hC_inc_nn
            hX_mom hX_inc g L S.timeHolder S.timeHolder_nonneg hg_lip hg_time G GE hG_ae k
            (multiEulerState S.drift S.diff W h X₀ k.val) hcell_mem hcell_ae
            (hGE_cell · k) hak.symm.le hab hbk1).trans_eq ?_
          ring
        · have hsk : s ≤ multiEulerTime h k.val := (lt_of_not_ge hks).le
          have h_ak : ak k = s := min_eq_right hsk
          have h_bk : bk k = s :=
            min_eq_right (hsk.trans (multiEulerTime_mono h (Nat.le_succ k.val)))
          simp [h_ak, h_bk]
      calc ∑ k : Fin N, ∑ a : Fin d, ∫ z in Set.Ioc (ak k) (bk k) ×ˢ (Set.univ : Set Ω),
              (G a z - GE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ k : Fin N, (((bk k : ℝ) - ak k) * ((6 * S.timeHolder ^ 2 * (1 + M_sol) +
              3 * (L : ℝ) ^ 2 * C_inc) * (h : ℝ)) +
              3 * (L : ℝ) ^ 2 * (((bk k : ℝ) - ak k) * u (multiEulerTime h k.val))) :=
            Finset.sum_le_sum fun k _ ↦ h_each_k k
        _ = (∑ k : Fin N, ((bk k : ℝ) - ak k)) * ((6 * S.timeHolder ^ 2 * (1 + M_sol) +
              3 * (L : ℝ) ^ 2 * C_inc) * (h : ℝ)) +
              3 * (L : ℝ) ^ 2 * ∑ k : Fin N, ((bk k : ℝ) - ak k) * u (multiEulerTime h k.val) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = (s : ℝ) * (6 * S.timeHolder ^ 2 * (1 + M_sol) + 3 * (L : ℝ) ^ 2 * C_inc) * (h : ℝ) +
              3 * (L : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by
            rw [h_sum_len, h_sum_ψ]; ring
    have hb_bnd := h_cell_bnd S.drift S.driftLip S.drift_lip S.drift_time_holder bZ bE
      hX.drift_ae h_bE_cell
    have hσ_bnd : ∀ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
          (HZ a j z - HE a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (s : ℝ) * Aσ * (h : ℝ) +
          3 * (S.diffLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := fun j ↦
      h_cell_bnd (fun r x ↦ S.diff r x j) S.diffLip (fun r ↦ S.diff_lip r j)
        (fun r₁ r₂ x ↦ S.diff_time_holder r₁ r₂ x j) (fun a ↦ HZ a j) (fun a ↦ HE a j)
        (fun a ↦ hX.diff_ae a j) (fun a k ↦ h_HE_cell a j k)
    have hsT_r : (s : ℝ) ≤ T := NNReal.coe_le_coe.mpr hsT
    have h_int_ψ_nn : 0 ≤ ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r :=
      setIntegral_nonneg measurableSet_Ioc fun r _ ↦ hψ_nn r
    have h_dr_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
        (bZ a z - bE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
        (measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
    have h_tot_d : 2 * (s : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
          (bZ a z - bE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        2 * (T : ℝ) ^ 2 * Ab * (h : ℝ) +
          6 * (T : ℝ) * (S.driftLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by
      calc 2 * (s : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
              (bZ a z - bE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ 2 * (T : ℝ) * ((s : ℝ) * Ab * (h : ℝ) +
              3 * (S.driftLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsT_r (by norm_num))
              hb_bnd h_dr_nn (by positivity)
        _ ≤ 2 * (T : ℝ) * ((T : ℝ) * Ab * (h : ℝ) +
              3 * (S.driftLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r) := by
            gcongr
        _ = 2 * (T : ℝ) ^ 2 * Ab * (h : ℝ) +
              6 * (T : ℝ) * (S.driftLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by ring
    have h_tot_σ : 2 * ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
          (HZ a j z - HE a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        2 * (m : ℝ) * (T : ℝ) * Aσ * (h : ℝ) +
          6 * (m : ℝ) * (S.diffLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by
      rw [Finset.sum_comm]
      calc 2 * ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
              (HZ a j z - HE a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ 2 * ∑ _j : Fin m, ((s : ℝ) * Aσ * (h : ℝ) +
              3 * (S.diffLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hσ_bnd j) (by norm_num)
        _ = 2 * (m : ℝ) * ((s : ℝ) * Aσ * (h : ℝ) +
              3 * (S.diffLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ 2 * (m : ℝ) * ((T : ℝ) * Aσ * (h : ℝ) +
              3 * (S.diffLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r) := by
            gcongr
        _ = 2 * (m : ℝ) * (T : ℝ) * Aσ * (h : ℝ) +
              6 * (m : ℝ) * (S.diffLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by ring
    calc u s ≤ 2 * (s : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
            (bZ a z - bE a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
          2 * ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ (Set.univ : Set Ω),
            (HZ a j z - HE a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := h_proc
      _ ≤ (2 * (T : ℝ) ^ 2 * Ab * (h : ℝ) +
            6 * (T : ℝ) * (S.driftLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r) +
          (2 * (m : ℝ) * (T : ℝ) * Aσ * (h : ℝ) +
            6 * (m : ℝ) * (S.diffLip : ℝ) ^ 2 * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r) :=
          add_le_add h_tot_d h_tot_σ
      _ = C₁ * (h : ℝ) + C₂ * ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ψ r := by
          simp only [C₁, C₂]; ring
  let tN : ℝ := (multiEulerTime h N : ℝ)
  let F : ℝ → ℝ := fun r ↦ C₁ * (h : ℝ) + C₂ * ∫ y in Set.Ioc (0 : ℝ) r, ψ y
  have hψ_int_N : IntegrableOn ψ (Set.Ioc 0 tN) volume := by
    rw [IntegrableOn]
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have h_ind : (fun r ↦ if r ∈ Set.Ioc (multiEulerTime h k.val : ℝ)
        (multiEulerTime h (k.val + 1) : ℝ) then u (multiEulerTime h k.val) else 0) =
        (Set.Ioc (multiEulerTime h k.val : ℝ)
          (multiEulerTime h (k.val + 1) : ℝ)).indicator (fun _ ↦ u (multiEulerTime h k.val)) := by
      ext r; simp [Set.indicator_apply]
    rw [h_ind]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 tN)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact (integrable_const (u (multiEulerTime h k.val))).indicator measurableSet_Ioc
  have hF_mono : MonotoneOn F (Set.Icc 0 tN) := by
    intro r₁ hr₁ r₂ hr₂ hr12
    simp only [F]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC₂_nn)
    exact setIntegral_mono_set (hψ_int_N.mono_set (Set.Ioc_subset_Ioc_right hr₂.2))
      (ae_of_all _ hψ_nn) (Eventually.of_forall fun _ hy ↦ ⟨hy.1, hy.2.trans hr12⟩)
  have hF_int : IntegrableOn F (Set.Ioc 0 tN) volume :=
    (hF_mono.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  let M_F : ℝ := F tN
  have hF_bdd : ∀ r ∈ Set.Icc 0 tN, F r ≤ M_F := fun r hr ↦
    hF_mono hr ⟨(multiEulerTime h N).coe_nonneg, le_rfl⟩ hr.2
  have hF_gron : ∀ r ∈ Set.Icc 0 tN, F r ≤ C₁ * (h : ℝ) + C₂ * ∫ y in Set.Ioc 0 r, F y := by
    intro r hr
    simp only [F]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC₂_nn)
    refine setIntegral_mono_on (hψ_int_N.mono_set (Set.Ioc_subset_Ioc_right hr.2))
      (hF_int.mono_set (Set.Ioc_subset_Ioc_right hr.2)) measurableSet_Ioc fun y hy ↦ ?_
    have hyN : (⟨y, hy.1.le⟩ : ℝ≥0) ≤ multiEulerTime h N :=
      NNReal.coe_le_coe.mp (hy.2.trans hr.2)
    have h_ex : ∀ n : ℕ, (⟨y, hy.1.le⟩ : ℝ≥0) ≤ multiEulerTime h n →
        ∃ k : ℕ, k < n ∧ (multiEulerTime h k : ℝ) < y ∧ y ≤ (multiEulerTime h (k + 1) : ℝ) := by
      intro n hn
      induction n with
      | zero =>
        simp only [multiEulerTime_zero] at hn
        have : y ≤ 0 := NNReal.coe_le_coe.mpr hn
        linarith [hy.1]
      | succ n ihn =>
        by_cases hle : (⟨y, hy.1.le⟩ : ℝ≥0) ≤ multiEulerTime h n
        · obtain ⟨k, hkn, hk1, hk2⟩ := ihn hle
          exact ⟨k, hkn.trans (Nat.lt_succ_self n), hk1, hk2⟩
        · exact ⟨n, Nat.lt_succ_self n, not_le.mp hle, hn⟩
    obtain ⟨k, hkN, hk1, hk2⟩ := h_ex N hyN
    let k' : Fin N := ⟨k, hkN⟩
    have hy_mem : y ∈ Set.Ioc (multiEulerTime h k'.val : ℝ) (multiEulerTime h (k'.val + 1) : ℝ) :=
      ⟨hk1, hk2⟩
    have h_term : ∀ j : Fin N, (if y ∈ Set.Ioc (multiEulerTime h j.val : ℝ)
        (multiEulerTime h (j.val + 1) : ℝ) then u (multiEulerTime h j.val) else 0) =
        if j = k' then u (multiEulerTime h k'.val) else 0 := by
      intro j
      by_cases hjk : j = k'
      · subst hjk; simp [hy_mem]
      · simp only [hjk, ↓reduceIte]
        have hdisj : Disjoint
            (Set.Ioc (multiEulerTime h j.val : ℝ) (multiEulerTime h (j.val + 1) : ℝ))
            (Set.Ioc (multiEulerTime h k'.val : ℝ) (multiEulerTime h (k'.val + 1) : ℝ)) := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
          · exact Set.Ioc_disjoint_Ioc_of_le
              (NNReal.coe_le_coe.mpr (multiEulerTime_mono h (Nat.succ_le_of_lt hlt)))
          · exact (Set.Ioc_disjoint_Ioc_of_le
              (NNReal.coe_le_coe.mpr (multiEulerTime_mono h (Nat.succ_le_of_lt hgt)))).symm
        exact ite_eq_right (fun hm ↦ hdisj.notMem_of_mem_left hm hy_mem)
    have hψ_eq : ψ y = u (multiEulerTime h k'.val) := by
      calc ψ y = ∑ j : Fin N, (if j = k' then u (multiEulerTime h k'.val) else 0) :=
            Finset.sum_congr rfl fun j _ ↦ h_term j
        _ = u (multiEulerTime h k'.val) := by simp
    rw [hψ_eq]
    have htkN : multiEulerTime h k'.val ≤ multiEulerTime h N := multiEulerTime_mono h hkN.le
    have h_uk_le : u (multiEulerTime h k'.val) ≤ F (multiEulerTime h k'.val : ℝ) :=
      h_u_ineq (multiEulerTime h k'.val) htkN
    have htk_mem : (multiEulerTime h k'.val : ℝ) ∈ Set.Icc 0 tN :=
      ⟨(multiEulerTime h k'.val).coe_nonneg, NNReal.coe_le_coe.mpr htkN⟩
    have hy_mem_N : y ∈ Set.Icc 0 tN := ⟨hy.1.le, hy.2.trans hr.2⟩
    exact h_uk_le.trans (hF_mono htk_mem hy_mem_N hk1.le)
  have h_gron := multi_integral_gronwall_le (mul_nonneg hC₁_nn h.coe_nonneg) hC₂_nn
    hF_int hF_bdd hF_gron (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr htN⟩
  refine (h_u_ineq t htN).trans (h_gron.trans ?_)
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr (htN.trans hNT)
  calc C₁ * (h : ℝ) * Real.exp (C₂ * (t : ℝ))
      ≤ C₁ * (h : ℝ) * Real.exp (C₂ * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hC₂_nn))
          (mul_nonneg hC₁_nn h.coe_nonneg)
    _ = C * (h : ℝ) := by simp only [C]; ring

/-- **Grid-point strong `L²` convergence of multidimensional Euler–Maruyama (`4.25`):**
For any `T ≥ 0`, `MultiSDEEulerTimeData S`, `ℱ₀`-measurable `L²` initial state `X₀`, and
strong solution `(X, bZ, HZ)` on `[0, T]`, there exists `C ≥ 0` such that at every grid point
`t_K = K * h ≤ N * h ≤ T`, the discrete Euler–Maruyama iterate satisfies
`𝔼‖X_{K h} - multiEulerState S.drift S.diff W h X₀ K‖² ≤ C * h`.

Adapted from [mathfin2026calculus]: differs from 1D scalar autonomous grid error bounds by
treating `d`-dimensional `m`-noise nonautonomous time-Hölder SDEs with `L²` initial data. -/
@[main_result, cite mathfin2026calculus "WienerEulerConvergence: discrete grid L2 error"
  (relation := adapted)]
theorem multi_sde_euler_grid_l2_error
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T (S.toSDEData ℱ μ) X₀ X bZ HZ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (N K : ℕ), multiEulerTime h N ≤ T → K ≤ N →
      ∫ ω, ‖X (multiEulerTime h K) ω - multiEulerState S.drift S.diff W h X₀ K ω‖ ^ 2 ∂μ ≤
        C * (h : ℝ) := by
  obtain ⟨C, hC_nn, hC_err⟩ := multi_sde_euler_strong_l2_error hW T S hX₀ hX₀_mem hX
  refine ⟨C, hC_nn, fun h N K hNT hKN ↦ ?_⟩
  have hgrid := multiEulerContinuous_at_grid hW T S hX₀ hX₀_mem h N hNT K hKN
  have h_ae : (fun ω ↦ ‖X (multiEulerTime h K) ω -
        multiEulerState S.drift S.diff W h X₀ K ω‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖X (multiEulerTime h K) ω -
        multiEulerContinuous hW T S hX₀ hX₀_mem h N hNT (multiEulerTime h K) ω‖ ^ 2 :=
    hgrid.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [← hω]
  rw [integral_congr_ae h_ae]
  exact hC_err h N hNT (multiEulerTime h K) (multiEulerTime_mono h hKN)

/-- **Uniform-mesh strong `L²` convergence at horizon `T` (`4.25`):**
Specializing `multi_sde_euler_grid_l2_error` to step size `h_N = T / N` (`N ≥ 1`), there
exists `C ≥ 0` independent of `N` such that
`𝔼‖X_T - multiEulerState S.drift S.diff W (T / N) X₀ N‖² ≤ C * (T / N)`.

Adapted from [mathfin2026calculus]: differs from 1D scalar uniform-mesh convergence by treating
`d`-dimensional `m`-noise nonautonomous time-Hölder SDEs with `L²` initial data. -/
@[main_result, cite mathfin2026calculus "WienerEulerConvergence: uniform-grid Euler error"
  (relation := adapted)]
theorem multi_sde_euler_uniform_grid_error
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T (S.toSDEData ℱ μ) X₀ X bZ HZ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      ∫ ω, ‖X T ω - multiEulerState S.drift S.diff W (T / (N : ℝ≥0)) X₀ N ω‖ ^ 2 ∂μ ≤
        C * ((T : ℝ) / (N : ℝ)) := by
  obtain ⟨C, hC_nn, hC_grid⟩ := multi_sde_euler_grid_l2_error hW T S hX₀ hX₀_mem hX
  refine ⟨C, hC_nn, fun N hN ↦ ?_⟩
  have hTN : multiEulerTime (T / (N : ℝ≥0)) N = T := by
    simp only [multiEulerTime]
    exact mul_div_cancel₀ (T : ℝ≥0) (Nat.cast_ne_zero.mpr hN.ne')
  have h_res := hC_grid (T / (N : ℝ≥0)) N N hTN.le le_rfl
  rw [hTN] at h_res
  simpa only [NNReal.coe_div, NNReal.coe_natCast] using h_res

end EulerConvergenceProof

end OptimizationDynamics.Probability.Multidim
