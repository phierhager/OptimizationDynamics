/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ControlledSDE
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Meta.Provenance

/-! # Multidimensional non-Lipschitz controlled SDEs and control stability (`16.04`)

This module extends `OptimizationDynamics.Probability.ControlledSDE` to:

* **Non-Lipschitz (locally Lipschitz + linear growth) controlled multidimensional SDEs:**
  - `radialRetract`: radial projection onto the closed ball of radius `R` in `MultiState d`,
    proved `2`-Lipschitz on all of `MultiState d` with `‖radialRetract R x‖ ≤ min R ‖x‖`.
  - `LocallyLipschitzControlledSDEData`: predictable drift and diffusion fields that are
    Lipschitz on every closed ball `{‖x‖ ≤ R}` and satisfy a global linear-growth bound
    `‖b(t, ω, x, u)‖, ‖σ_j(t, ω, x, u)‖ ≤ growth * (1 + ‖x‖ + ‖u‖)`.
  - `exists_unique_truncated_locally_lipschitz_multi_sde`: global `[0, ∞)` existence and pathwise
    uniqueness for every radial truncation `X_R`.
  - `truncated_multi_sde_uniform_l2_bound`: **uniform-in-`R`** exponential `L²` moment bound
    depending only on `X₀`, `growth`, and `‖u‖_{L²}`, completely independent of the truncation
    radius `R`.
* **Control-to-state `L²` stability:**
  - `controlled_multi_sde_control_stability`: explicit Grönwall `L²` stability estimate in both
    initial state `X₀` and predictable control `u`.

Global untruncated locally Lipschitz solutions (stopping-time consistency, Markov non-explosion,
and pasting) are formalized in
`OptimizationDynamics.OptimalControl.Stochastic.MultidimLocallyLipschitzGlobal`, and coupled
multidimensional jump-diffusion controlled SDEs in
`OptimizationDynamics.OptimalControl.Stochastic.MultidimJumpDiffusion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2 (timeMeasure)
open OptimizationDynamics.Probability.Multidim
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

section RadialRetraction

variable {d : ℕ}

/-- Radial retraction onto the closed ball of radius `R` in `MultiState d`. -/
noncomputable def radialRetract (R : ℝ≥0) (x : MultiState d) : MultiState d :=
  if ‖x‖ ≤ (R : ℝ) then x else ((R : ℝ) / ‖x‖) • x

theorem norm_radialRetract_le_self (R : ℝ≥0) (x : MultiState d) :
    ‖radialRetract R x‖ ≤ ‖x‖ := by
  unfold radialRetract
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt R.coe_nonneg (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg R.coe_nonneg hpos.le),
      div_mul_cancel₀ _ hpos.ne']
    exact (lt_of_not_ge h).le

theorem norm_radialRetract_le_radius (R : ℝ≥0) (x : MultiState d) :
    ‖radialRetract R x‖ ≤ (R : ℝ) := by
  unfold radialRetract
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt R.coe_nonneg (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg R.coe_nonneg hpos.le),
      div_mul_cancel₀ _ hpos.ne']

theorem radialRetract_eq_self {R : ℝ≥0} {x : MultiState d} (hx : ‖x‖ ≤ (R : ℝ)) :
    radialRetract R x = x := by
  simp [radialRetract, hx]

/-- `radialRetract R` is globally `2`-Lipschitz on any normed space (and hence on `MultiState d`).
-/
theorem lipschitzWith_radialRetract (R : ℝ≥0) :
    LipschitzWith 2 (radialRetract (d := d) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖radialRetract R x - radialRetract R y‖ ≤ 2 * ‖x - y‖
  have hbound : ∀ a b : MultiState d, ‖a‖ ≤ (R : ℝ) → (R : ℝ) < ‖b‖ →
      ‖a - ((R : ℝ) / ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := fun a b ha hb ↦ by
    have hbpos : 0 < ‖b‖ := lt_of_le_of_lt R.coe_nonneg hb
    have hsplit : a - ((R : ℝ) / ‖b‖) • b = (a - b) + (1 - (R : ℝ) / ‖b‖) • b := by
      rw [sub_smul, one_smul]; abel
    have hcoef_nn : 0 ≤ 1 - (R : ℝ) / ‖b‖ :=
      sub_nonneg.mpr ((div_le_one hbpos).mpr hb.le)
    calc ‖a - ((R : ℝ) / ‖b‖) • b‖
        ≤ ‖a - b‖ + ‖(1 - (R : ℝ) / ‖b‖) • b‖ := hsplit ▸ norm_add_le _ _
      _ = ‖a - b‖ + (1 - (R : ℝ) / ‖b‖) * ‖b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef_nn]
      _ = ‖a - b‖ + (‖b‖ - (R : ℝ)) := by
          congr 1; rw [sub_mul, one_mul, div_mul_cancel₀ _ hbpos.ne']
      _ ≤ ‖a - b‖ + (‖b‖ - ‖a‖) := by linarith
      _ ≤ ‖a - b‖ + ‖b - a‖ := add_le_add le_rfl (norm_sub_norm_le b a)
      _ = 2 * ‖a - b‖ := by rw [norm_sub_rev b a]; ring
  by_cases hx : ‖x‖ ≤ (R : ℝ) <;> by_cases hy : ‖y‖ ≤ (R : ℝ)
  · simp only [radialRetract, hx, hy, ↓reduceIte]
    linarith [norm_nonneg (x - y)]
  · simp only [radialRetract, hx, hy, ↓reduceIte]
    exact hbound x y hx (lt_of_not_ge hy)
  · simp only [radialRetract, hx, hy, ↓reduceIte]
    rw [norm_sub_rev, norm_sub_rev x y]
    exact hbound y x hy (lt_of_not_ge hx)
  · simp only [radialRetract, hx, hy, ↓reduceIte]
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt R.coe_nonneg (lt_of_not_ge hx)
    have hypos : 0 < ‖y‖ := lt_of_le_of_lt R.coe_nonneg (lt_of_not_ge hy)
    have hsplit : ((R : ℝ) / ‖x‖) • x - ((R : ℝ) / ‖y‖) • y =
        ((R : ℝ) / ‖x‖) • (x - y) + ((R : ℝ) / ‖x‖ - (R : ℝ) / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    have hr1 : (R : ℝ) / ‖x‖ ≤ 1 := (div_le_one hxpos).mpr (lt_of_not_ge hx).le
    have hterm1 : ‖((R : ℝ) / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg R.coe_nonneg hxpos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) hr1
    have hterm2 : ‖((R : ℝ) / ‖x‖ - (R : ℝ) / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hdiff : (R : ℝ) / ‖x‖ - (R : ℝ) / ‖y‖ = (R : ℝ) * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
        field_simp
      rw [hdiff, abs_div, abs_mul, abs_of_nonneg R.coe_nonneg,
        abs_of_pos (mul_pos hxpos hypos)]
      calc (R : ℝ) * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖
          = ((R : ℝ) / ‖x‖) * |‖y‖ - ‖x‖| := by field_simp
        _ ≤ 1 * |‖y‖ - ‖x‖| := mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
        _ = |‖x‖ - ‖y‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    calc ‖((R : ℝ) / ‖x‖) • x - ((R : ℝ) / ‖y‖) • y‖
        ≤ ‖((R : ℝ) / ‖x‖) • (x - y)‖ + ‖((R : ℝ) / ‖x‖ - (R : ℝ) / ‖y‖) • y‖ :=
          hsplit ▸ norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add hterm1 hterm2
      _ = 2 * ‖x - y‖ := by ring

theorem continuous_radialRetract (R : ℝ≥0) : Continuous (radialRetract (d := d) R) :=
  (lipschitzWith_radialRetract R).continuous

end RadialRetraction

section NonLipschitzControlledSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **16.04 Locally Lipschitz, linear-growth controlled multidimensional SDE data.**
Relaxes global Lipschitz continuity to ball-wise Lipschitz continuity with radius-dependent
constants `driftLip R`, `diffLip R`, paired with a global linear-growth bound in `(x, u)`. -/
structure LocallyLipschitzControlledSDEData (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (d m : ℕ) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  /-- Controlled drift field `(t, ω, x, u) ↦ b(t, ω, x, u) ∈ ℝ^d`. -/
  drift : ℝ≥0 → Ω → MultiState d → U → MultiState d
  /-- Controlled diffusion columns `(t, ω, x, u, j) ↦ σ_j(t, ω, x, u)`. -/
  diff : ℝ≥0 → Ω → MultiState d → U → Fin m → MultiState d
  /-- Local spatial Lipschitz constant for `drift` on the closed ball of radius `R`. -/
  driftLip : ℝ≥0 → ℝ≥0
  /-- Local spatial Lipschitz constant for `diff` on the closed ball of radius `R`. -/
  diffLip : ℝ≥0 → ℝ≥0
  /-- Global linear-growth constant. -/
  growth : ℝ≥0
  /-- Spatial Lipschitz bound on `{‖x‖ ≤ R}`. -/
  drift_lipschitz_ball : ∀ (R : ℝ≥0) t ω u {x y : MultiState d},
    ‖x‖ ≤ (R : ℝ) → ‖y‖ ≤ (R : ℝ) →
    ‖drift t ω x u - drift t ω y u‖ ≤ (driftLip R : ℝ) * ‖x - y‖
  /-- Spatial Lipschitz bound on `{‖x‖ ≤ R}` for each diffusion column. -/
  diff_lipschitz_ball : ∀ (R : ℝ≥0) t ω u j {x y : MultiState d},
    ‖x‖ ≤ (R : ℝ) → ‖y‖ ≤ (R : ℝ) →
    ‖diff t ω x u j - diff t ω y u j‖ ≤ (diffLip R : ℝ) * ‖x - y‖
  /-- Global linear growth of the drift field. -/
  drift_growth : ∀ t ω x u, ‖drift t ω x u‖ ≤ (growth : ℝ) * (1 + ‖x‖ + ‖u‖)
  /-- Global linear growth of each diffusion column. -/
  diff_growth : ∀ t ω x u j, ‖diff t ω x u j‖ ≤ (growth : ℝ) * (1 + ‖x‖ + ‖u‖)
  /-- Predictability under composition with any strongly predictable state and control pair. -/
  drift_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d} {u : ℝ≥0 → Ω → U},
    IsStronglyPredictable ℱ X → IsStronglyPredictable ℱ u →
    StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ drift z.1 z.2 (X z.1 z.2) (u z.1 z.2))
  /-- Predictability of each diffusion column under any predictable state and control pair. -/
  diff_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d} {u : ℝ≥0 → Ω → U},
    IsStronglyPredictable ℱ X → IsStronglyPredictable ℱ u → ∀ j : Fin m,
    StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ diff z.1 z.2 (X z.1 z.2) (u z.1 z.2) j)
  /-- Local `L²` integrability of `drift(t, ω, 0, u(t, ω))` for every predictable control `u`. -/
  drift_zero_memLp : ∀ (T : ℝ≥0) {u : ℝ≥0 → Ω → U}, IsStronglyPredictable ℱ u →
    MemLp (fun z : ℝ≥0 × Ω ↦ drift z.1 z.2 0 (u z.1 z.2)) 2 (trimMeasureT (μ := μ) T ℱ)
  /-- Local `L²` integrability of `diff(t, ω, 0, u(t, ω), j)` for every predictable control `u`. -/
  diff_zero_memLp : ∀ (T : ℝ≥0) {u : ℝ≥0 → Ω → U}, IsStronglyPredictable ℱ u → ∀ j : Fin m,
    MemLp (fun z : ℝ≥0 × Ω ↦ diff z.1 z.2 0 (u z.1 z.2) j) 2 (trimMeasureT (μ := μ) T ℱ)

/-- Truncate locally Lipschitz controlled SDE data to the ball of radius `R` via `radialRetract`,
obtaining globally Lipschitz `ControlledMultiSDEData`. -/
noncomputable def LocallyLipschitzControlledSDEData.truncate
    (C : LocallyLipschitzControlledSDEData ℱ μ d m U) (R : ℝ≥0) :
    ControlledMultiSDEData ℱ μ d m U where
  drift t ω x u := C.drift t ω (radialRetract R x) u
  diff t ω x u j := C.diff t ω (radialRetract R x) u j
  driftLip := 2 * C.driftLip R
  diffLip := 2 * C.diffLip R
  drift_lipschitz t ω u := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖C.drift t ω (radialRetract R x) u - C.drift t ω (radialRetract R y) u‖
        ≤ (C.driftLip R : ℝ) * ‖radialRetract R x - radialRetract R y‖ :=
          C.drift_lipschitz_ball R t ω u
            (norm_radialRetract_le_radius R x) (norm_radialRetract_le_radius R y)
      _ ≤ (C.driftLip R : ℝ) * (2 * ‖x - y‖) := by
          gcongr
          simpa [dist_eq_norm] using (lipschitzWith_radialRetract (d := d) R).dist_le_mul x y
      _ = ((2 * C.driftLip R : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  diff_lipschitz t ω u j := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖C.diff t ω (radialRetract R x) u j - C.diff t ω (radialRetract R y) u j‖
        ≤ (C.diffLip R : ℝ) * ‖radialRetract R x - radialRetract R y‖ :=
          C.diff_lipschitz_ball R t ω u j
            (norm_radialRetract_le_radius R x) (norm_radialRetract_le_radius R y)
      _ ≤ (C.diffLip R : ℝ) * (2 * ‖x - y‖) := by
          gcongr
          simpa [dist_eq_norm] using (lipschitzWith_radialRetract (d := d) R).dist_le_mul x y
      _ = ((2 * C.diffLip R : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  drift_predictable := fun {X u} hX hu ↦
    C.drift_predictable (X := fun t ω ↦ radialRetract R (X t ω))
      ((continuous_radialRetract R).comp_stronglyMeasurable hX) hu
  diff_predictable := fun {X u} hX hu j ↦
    C.diff_predictable (X := fun t ω ↦ radialRetract R (X t ω))
      ((continuous_radialRetract R).comp_stronglyMeasurable hX) hu j
  drift_zero_memLp := fun T {u} hu ↦ by
    have hz : radialRetract (d := d) R 0 = 0 := radialRetract_eq_self (by simp)
    simpa only [hz] using C.drift_zero_memLp T hu
  diff_zero_memLp := fun T {u} hu j ↦ by
    have hz : radialRetract (d := d) R 0 = 0 := radialRetract_eq_self (by simp)
    simpa only [hz] using C.diff_zero_memLp T hu j

/-- **Global existence and pathwise uniqueness for radial truncations of locally Lipschitz
multidimensional controlled SDEs (`16.04`).** This differs from Chapter 1, Theorem 6.16 of
[yongzhou1999] by formalizing the radial-retraction global Lipschitz truncation explicitly over
arbitrary `m`-dimensional orthogonal filtered Brownian systems. -/
@[main_result, cite yongzhou1999 "Chapter 1, Section 6.3, Theorem 6.16" (relation := adapted)]
theorem exists_unique_truncated_locally_lipschitz_multi_sde {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (C : LocallyLipschitzControlledSDEData ℱ μ d m U)
    (R : ℝ≥0)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ X : ℝ≥0 → Ω → MultiState d,
      IsGlobalControlledSDESolution hW (C.truncate R) u X₀ X ∧
      ∀ Y : ℝ≥0 → Ω → MultiState d,
        IsGlobalControlledSDESolution hW (C.truncate R) u X₀ Y →
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, Y t ω = X t ω :=
  existsUnique_controlled_multi_sde hW (C.truncate R) u hX₀ hX₀_mem

/-- Helper: time-measure slice integral equals Lebesgue integral on `(0, t]`. -/
lemma setIntegral_timeMeasure_eq_vol {f : ℝ → ℝ} (t : ℝ≥0) :
    (∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂timeMeasure) = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      NNReal.continuous_coe NNReal.coe_injective
      (NNReal.isClosedEmbedding_coe.isClosedMap)).measurableEmbedding
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [timeMeasure, hemb.map_comap]
  have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
    fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
    ext r; simp
  calc ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂timeMeasure
      = ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ), f s ∂timeMeasure := by rw [hpre]
    _ = ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) :=
        (hemb.setIntegral_map (s := Set.Ioc (0 : ℝ) (t : ℝ)) f).symm
    _ = ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x := by
        rw [hmap, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]

lemma integrableOn_vol_of_timeMeasure {f : ℝ → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn (fun s : ℝ≥0 ↦ f s) (Set.Ioc 0 T) timeMeasure) :
    IntegrableOn f (Set.Ioc (0 : ℝ) (T : ℝ)) volume := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasureT T) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    ext s hs
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs, Measure.restrict_apply hs,
      timeMeasureT, Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
      timeMeasure, hemb.comap_apply]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨r, ⟨hr, hrT⟩, rfl⟩; exact ⟨hr, hrT.1, hrT.2⟩
    · rintro ⟨hxs, hx0, hxT⟩; exact ⟨⟨x, hx0.le⟩, ⟨hxs, hx0, hxT⟩, rfl⟩
  rw [IntegrableOn, ← hmap, hemb.integrable_map_iff]
  exact hf

/-- **Uniform-in-radius `L²` moment bound for truncated locally Lipschitz controlled SDEs.**
For any truncation radius `R : ℝ≥0`, the global linear-growth condition implies a uniform
exponential `L²` bound on `[0, T]` independent of `R`. This differs from Chapter 1, Theorem 6.16
of [yongzhou1999] by extracting the explicit radius-free linear-growth Grönwall constant. -/
@[main_result, cite yongzhou1999 "Chapter 1, Section 6.3, Theorem 6.16" (relation := adapted)]
theorem truncated_multi_sde_uniform_l2_bound {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : LocallyLipschitzControlledSDEData ℱ μ d m U)
    (R : ℝ≥0)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    (hu_mem : MemLp (Function.uncurry u.control) 2 (trimMeasureT (μ := μ) T ℱ))
    {X₀ : Ω → MultiState d} (_hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T ((C.truncate R).toNonautonomousData u.predictable)
      X₀ X bZ HZ) :
    ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤
      (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
        6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) *
          (2 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)))) *
        Real.exp (6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) * t) := by
  let S : NonautonomousMultiSDEData ℱ μ d m :=
    (C.truncate R).toNonautonomousData u.predictable
  let ZX : PredictableMultiL2 μ ℱ T d := hX.memLp.toLp (Function.uncurry X)
  have hZX_ae : ⇑ZX =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry X := hX.memLp.coeFn_toLp
  let U2 : ℝ := 2 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))
  have hmass : (trimMeasureT (μ := μ) T ℱ).real Set.univ = (T : ℝ) := by
    rw [Measure.real, trimMeasureT, trim_measurableSet_eq _ MeasurableSet.univ,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := μ), mul_one, timeMeasureT,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact T.coe_nonneg),
      NNReal.coe_zero, sub_zero]
  have h1_u_int : Integrable (fun z : ℝ≥0 × Ω ↦ (1 + ‖u.control z.1 z.2‖) ^ 2)
      (trimMeasureT (μ := μ) T ℱ) :=
    ((memLp_const (1 : ℝ)).add hu_mem.norm).integrable_sq
  have h1_u_le : ∫ z, (1 + ‖u.control z.1 z.2‖) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤ U2 := by
    have hi_rhs : Integrable (fun z : ℝ≥0 × Ω ↦ 2 * (1 + ‖u.control z.1 z.2‖ ^ 2))
        (trimMeasureT (μ := μ) T ℱ) :=
      ((integrable_const (1 : ℝ)).add hu_mem.norm.integrable_sq).const_mul 2
    calc ∫ z, (1 + ‖u.control z.1 z.2‖) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
        ≤ ∫ z, 2 * (1 + ‖u.control z.1 z.2‖ ^ 2) ∂(trimMeasureT (μ := μ) T ℱ) :=
          integral_mono h1_u_int hi_rhs fun z ↦ by nlinarith [sq_nonneg (1 - ‖u.control z.1 z.2‖)]
      _ = 2 * (∫ _z : ℝ≥0 × Ω, (1 : ℝ) ∂(trimMeasureT (μ := μ) T ℱ) +
            ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) := by
          rw [integral_const_mul,
            integral_add (f := fun _ : ℝ≥0 × Ω ↦ (1 : ℝ))
              (g := fun z : ℝ≥0 × Ω ↦ ‖u.control z.1 z.2‖ ^ 2)
              (integrable_const 1) hu_mem.norm.integrable_sq]
      _ = U2 := by simp [U2, hmass]
  let G2 : ℝ := 2 * (C.growth : ℝ) ^ 2
  let A : ℝ := 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 6 * ((T : ℝ) + (m : ℝ)) * G2 * U2
  let K : ℝ := 6 * ((T : ℝ) + (m : ℝ)) * G2
  have hU2_nn : 0 ≤ U2 := by
    have : 0 ≤ ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [U2]; positivity
  have hA_nn : 0 ≤ A := by
    have : 0 ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [A, G2]; positivity
  have hK_nn : 0 ≤ K := by dsimp only [K, G2]; positivity
  let M : ℝ := 3 * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + (T : ℝ) * ∑ a : Fin d, ‖bZ a‖ ^ 2 +
    ∑ a : Fin d, ∑ j : Fin m, ‖HZ a j‖ ^ 2)
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖X (Real.toNNReal s) ω‖ ^ 2 ∂μ
  have h_three_of : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤
      3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 3 * ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ := by
    intro t htT
    have hi0 := hX₀_mem.norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ bZ (zero_le (a := t)) htT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T HZ htT).norm.integrable_sq
    have hiX : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X t ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖multiItoProcess hW T X₀ bZ HZ t ω‖ ^ 2 :=
        hX.equation.mono fun ω hω ↦ by simp only [multiItoProcess, hω t htT]
      exact (multiItoProcess_memLp hW T hX₀_mem bZ HZ htT).norm.integrable_sq.congr h_eq.symm
    have hsum_int : Integrable (fun ω ↦ 3 * ‖X₀ ω‖ ^ 2 +
        3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 +
        3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2) μ :=
      ((hi0.const_mul 3).add (hid.const_mul 3)).add (hii.const_mul 3)
    have h_int_eq : ∫ ω, (3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 +
          3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2) ∂μ =
        3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 3 * ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ +
          3 * ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ := by
      rw [integral_add
        (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2)
        (g := fun ω ↦ 3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2)
        ((hi0.const_mul 3).add (hid.const_mul 3)) (hii.const_mul 3),
        integral_add (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2)
        (g := fun ω ↦ 3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2)
        (hi0.const_mul 3) (hid.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [← h_int_eq]
    refine integral_mono_ae hiX hsum_int (hX.equation.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω t htT]
    have htri : ‖X₀ ω + multiDriftProcess T ℱ bZ t ω + multiItoIntegralAt hW T HZ t ω‖ ≤
        ‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ t ω‖ + ‖multiItoIntegralAt hW T HZ t ω‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsq : (‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ t ω‖ +
        ‖multiItoIntegralAt hW T HZ t ω‖) ^ 2 ≤ 3 * ‖X₀ ω‖ ^ 2 +
        3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 + 3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖X₀ ω‖ - ‖multiDriftProcess T ℱ bZ t ω‖),
        sq_nonneg (‖X₀ ω‖ - ‖multiItoIntegralAt hW T HZ t ω‖),
        sq_nonneg (‖multiDriftProcess T ℱ bZ t ω‖ - ‖multiItoIntegralAt hW T HZ t ω‖)]
    exact (sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact htri)).trans hsq
  have h_pt_ineq : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ A + K * multiBandEnergy T t ZX := by
    intro t htT
    have h_rhs_int : IntegrableOn (fun z : ℝ≥0 × Ω ↦
        G2 * (1 + ‖u.control z.1 z.2‖) ^ 2 + G2 * ‖ZX z‖ ^ 2) (Set.Ioc 0 t ×ˢ Set.univ)
        (trimMeasureT (μ := μ) T ℱ) :=
      ((h1_u_int.const_mul G2).add ((Lp.memLp ZX).norm.integrable_sq.const_mul G2)).integrableOn
    have h_rhs_le : ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
        (G2 * (1 + ‖u.control z.1 z.2‖) ^ 2 + G2 * ‖ZX z‖ ^ 2)
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * (U2 + multiBandEnergy T t ZX) := by
      rw [integral_add (h1_u_int.const_mul G2).integrableOn
          ((Lp.memLp ZX).norm.integrable_sq.const_mul G2).integrableOn,
        integral_const_mul, integral_const_mul]
      have h0_le : ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (1 + ‖u.control z.1 z.2‖) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤ U2 :=
        (setIntegral_le_integral h1_u_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans h1_u_le
      calc G2 * ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (1 + ‖u.control z.1 z.2‖) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) + G2 * multiBandEnergy T t ZX
          ≤ G2 * U2 + G2 * multiBandEnergy T t ZX :=
            add_le_add (mul_le_mul_of_nonneg_left h0_le (by dsimp only [G2]; positivity)) le_rfl
        _ = G2 * (U2 + multiBandEnergy T t ZX) := by ring
    have hb_band : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (bZ a z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * (U2 + multiBandEnergy T t ZX) := by
      have hi_ba : ∀ a : Fin d, IntegrableOn (fun z ↦ (bZ a z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun a ↦
        (Lp.memLp (bZ a)).integrable_sq.integrableOn
      refine (show ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (bZ a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
            (G2 * (1 + ‖u.control z.1 z.2‖) ^ 2 + G2 * ‖ZX z‖ ^ 2)
            ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans h_rhs_le
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_ba a]
      refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_ba a)
        h_rhs_int (ae_restrict_of_ae ?_)
      filter_upwards [ae_all_iff.mpr hX.drift_ae, hZX_ae] with z hbz hzx
      have hsum : ∑ a : Fin d, (bZ a z) ^ 2 = ‖S.drift z.1 z.2 (X z.1 z.2)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hbz a]
      rw [hsum]
      have h1 := C.drift_growth z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2)
      have h2 := norm_radialRetract_le_self R (X z.1 z.2)
      have h3 : ‖S.drift z.1 z.2 (X z.1 z.2)‖ ≤
          (C.growth : ℝ) * ((1 + ‖u.control z.1 z.2‖) + ‖ZX z‖) := by
        have hxz : ‖X z.1 z.2‖ = ‖ZX z‖ := by rw [hzx]; rfl
        rw [← hxz]
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) C.growth.coe_nonneg)
      dsimp only [G2]
      nlinarith [norm_nonneg (S.drift z.1 z.2 (X z.1 z.2)),
        sq_nonneg ((1 + ‖u.control z.1 z.2‖) - ‖ZX z‖)]
    have hH_band : ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (HZ a j z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ (m : ℝ) * (G2 * (U2 + multiBandEnergy T t ZX)) := by
      rw [Finset.sum_comm]
      have h_each_j : ∀ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (HZ a j z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * (U2 + multiBandEnergy T t ZX) := fun j ↦ by
        have hi_Ha : ∀ a : Fin d, IntegrableOn (fun z ↦ (HZ a j z) ^ 2)
            (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun a ↦
          (Lp.memLp (HZ a j)).integrable_sq.integrableOn
        refine (show ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (HZ a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) ≤
            ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
              (G2 * (1 + ‖u.control z.1 z.2‖) ^ 2 + G2 * ‖ZX z‖ ^ 2)
              ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans h_rhs_le
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_Ha a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_Ha a)
          h_rhs_int (ae_restrict_of_ae ?_)
        filter_upwards [ae_all_iff.mpr fun a ↦ hX.diff_ae a j, hZX_ae] with z hHz hzx
        have hsum : ∑ a : Fin d, (HZ a j z) ^ 2 = ‖S.diff z.1 z.2 (X z.1 z.2) j‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hHz a]
        rw [hsum]
        have h1 := C.diff_growth z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2) j
        have h2 := norm_radialRetract_le_self R (X z.1 z.2)
        have h3 : ‖S.diff z.1 z.2 (X z.1 z.2) j‖ ≤
            (C.growth : ℝ) * ((1 + ‖u.control z.1 z.2‖) + ‖ZX z‖) := by
          have hxz : ‖X z.1 z.2‖ = ‖ZX z‖ := by rw [hzx]; rfl
          rw [← hxz]
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) C.growth.coe_nonneg)
        dsimp only [G2]
        nlinarith [norm_nonneg (S.diff z.1 z.2 (X z.1 z.2) j),
          sq_nonneg ((1 + ‖u.control z.1 z.2‖) - ‖ZX z‖)]
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (HZ a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (G2 * (U2 + multiBandEnergy T t ZX)) :=
            Finset.sum_le_sum fun j _ ↦ h_each_j j
        _ = (m : ℝ) * (G2 * (U2 + multiBandEnergy T t ZX)) := by
            simp [Finset.sum_const, Fintype.card_fin]
    have hd_bnd : ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (G2 * (U2 + multiBandEnergy T t ZX)) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ bZ (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have h_sum_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
          (bZ a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      exact h0.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast htT) h_sum_nn).trans
        (mul_le_mul_of_nonneg_left hb_band (by positivity)))
    have hi_bnd : ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (G2 * (U2 + multiBandEnergy T t ZX)) := by
      rw [multiItoIntegralAt_isometry hW T HZ htT]
      exact hH_band
    calc ∫ ω, ‖X t ω‖ ^ 2 ∂μ
        ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 3 * ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ +
            3 * ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ := h_three_of t htT
      _ ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 3 * ((T : ℝ) * (G2 * (U2 + multiBandEnergy T t ZX))) +
            3 * ((m : ℝ) * (G2 * (U2 + multiBandEnergy T t ZX))) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_bnd (by norm_num)))
            (mul_le_mul_of_nonneg_left hi_bnd (by norm_num))
      _ ≤ A + K * multiBandEnergy T t ZX := by
          have hmb_nn : 0 ≤ multiBandEnergy T t ZX :=
            setIntegral_nonneg (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ)
              fun _ _ ↦ sq_nonneg _
          dsimp only [A, K]
          nlinarith [mul_nonneg (add_nonneg T.coe_nonneg (Nat.cast_nonneg m))
            (by dsimp only [G2]; positivity : 0 ≤ G2)]
  have h_bdd : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ M := fun t htT ↦ by
    have hd_le : ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * ∑ a : Fin d, ‖bZ a‖ ^ 2 := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ bZ (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      refine h0.trans (mul_le_mul (by exact_mod_cast htT) (Finset.sum_le_sum fun a _ ↦
        (setIntegral_le_integral (Lp.memLp (bZ a)).integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq (MathFin.lp_two_norm_sq (bZ a)).symm)
        (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) fun _ _ ↦ sq_nonneg _)
        (by positivity))
    have hi_le : ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ ≤
        ∑ a : Fin d, ∑ j : Fin m, ‖HZ a j‖ ^ 2 := by
      rw [multiItoIntegralAt_isometry hW T HZ htT]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦
        (setIntegral_le_integral (Lp.memLp (HZ a j)).integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq (MathFin.lp_two_norm_sq (HZ a j)).symm
    have h3 := h_three_of t htT
    dsimp only [M]; linarith
  have hZX_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
    (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp ZX)).norm.integrable_sq.congr
      ((ae_eq_of_ae_eq_trim hX.memLp.coeFn_toLp).mono fun z hz ↦ by
        change ZX z = Function.uncurry X z at hz
        dsimp only [Function.uncurry] at hz
        dsimp only; rw [hz])
  have h_time_int : IntegrableOn (fun s : ℝ≥0 ↦ φ s) (Set.Ioc 0 T) timeMeasure := by
    have h1 := hZX_prod.integral_prod_left
    change IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω‖ ^ 2 ∂μ) (Set.Ioc 0 T) timeMeasure at h1
    exact h1.congr_fun (fun s _ ↦ by simp [φ]) measurableSet_Ioc
  have h_gron := multi_integral_gronwall_le (T := (T : ℝ)) (A := A) (K := K) (M := M)
    hA_nn hK_nn (integrableOn_vol_of_timeMeasure h_time_int)
    (fun s hs ↦ by
      simp only [φ]
      exact h_bdd (Real.toNNReal s) (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (fun s hs ↦ by
      simp only [φ]
      let s' : ℝ≥0 := ⟨s, hs.1⟩
      have hsT : s' ≤ T := hs.2
      have hband : multiBandEnergy T s' ZX = ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u := by
        rw [multiBandEnergy_eq_slices T hsT ZX hX.memLp.coeFn_toLp,
          ← setIntegral_timeMeasure_eq_vol (f := φ) s']
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [φ]
      have hrew : Real.toNNReal s = s' := Real.toNNReal_of_nonneg hs.1
      change ∫ ω, ‖X (Real.toNNReal s) ω‖ ^ 2 ∂μ ≤
        A + K * ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u
      rw [hrew, ← hband]
      exact h_pt_ineq s' hsT)
  intro t htT
  have hgt := h_gron (t : ℝ) ⟨t.coe_nonneg, htT⟩
  simpa [φ, A, K, G2, U2] using hgt

end NonLipschitzControlledSDE

section ControlStability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Control-to-state `L²` stability for controlled multidimensional SDEs (`16.04`).**
If the drift and diffusion columns are jointly Lipschitz in `(x, u)` with spatial constants
`(driftLip, diffLip)` and control constants `(uDriftLip, uDiffLip)`, then any two strong solutions
driven by admissible controls `u₁, u₂` and initial states `X₁₀, X₂₀` satisfy an explicit Grönwall
`L²` stability bound. This differs from Chapter 1, Theorem 6.16 of [yongzhou1999] by isolating the
exact joint `(X₀, u)` stability constant on `m`-dimensional orthogonal filtered Brownian systems.
-/
@[main_result, cite yongzhou1999 "Chapter 1, Section 6.3, Theorem 6.16" (relation := adapted)]
theorem controlled_multi_sde_control_stability {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : ControlledMultiSDEData ℱ μ d m U)
    {uDriftLip uDiffLip : ℝ≥0}
    (huDrift : ∀ t ω x u₁ u₂, ‖C.drift t ω x u₁ - C.drift t ω x u₂‖ ≤
      (uDriftLip : ℝ) * ‖u₁ - u₂‖)
    (huDiff : ∀ t ω x u₁ u₂ j, ‖C.diff t ω x u₁ j - C.diff t ω x u₂ j‖ ≤
      (uDiffLip : ℝ) * ‖u₁ - u₂‖)
    {c₁ c₂ : ℝ≥0 → Ω → Set U}
    (u₁ : Probability.Multidim.AdmissibleControl ℱ U c₁)
    (u₂ : Probability.Multidim.AdmissibleControl ℱ U c₂)
    (hu₁_mem : MemLp (Function.uncurry u₁.control) 2 (trimMeasureT (μ := μ) T ℱ))
    (hu₂_mem : MemLp (Function.uncurry u₂.control) 2 (trimMeasureT (μ := μ) T ℱ))
    {X₁₀ X₂₀ : Ω → MultiState d}
    (_hX₁₀ : StronglyMeasurable[ℱ 0] X₁₀) (hX₁₀_mem : MemLp X₁₀ 2 μ)
    (_hX₂₀ : StronglyMeasurable[ℱ 0] X₂₀) (hX₂₀_mem : MemLp X₂₀ 2 μ)
    {X₁ X₂ : ℝ≥0 → Ω → MultiState d}
    {b₁ b₂ : Fin d → PredictableL2 μ ℱ T}
    {H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX₁ : IsMultiSDESolution hW T (C.toNonautonomousData u₁.predictable) X₁₀ X₁ b₁ H₁)
    (hX₂ : IsMultiSDESolution hW T (C.toNonautonomousData u₂.predictable) X₂₀ X₂ b₂ H₂) :
    ∀ t ≤ T, ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂μ ≤
      (3 * (∫ ω, ‖X₁₀ ω - X₂₀ ω‖ ^ 2 ∂μ) +
        6 * ((T : ℝ) * (uDriftLip : ℝ) ^ 2 + (m : ℝ) * (uDiffLip : ℝ) ^ 2) *
          ∫ z, ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ)) *
        Real.exp (6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 + (m : ℝ) * (C.diffLip : ℝ) ^ 2) * t) := by
  let Z₁ := hX₁.memLp.toLp (Function.uncurry X₁)
  let Z₂ := hX₂.memLp.toLp (Function.uncurry X₂)
  let Δb := b₁ - b₂
  let ΔH := H₁ - H₂
  let Udiff : ℝ := ∫ z, ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2
    ∂(trimMeasureT (μ := μ) T ℱ)
  let A : ℝ := 3 * (∫ ω, ‖X₁₀ ω - X₂₀ ω‖ ^ 2 ∂μ) +
    6 * ((T : ℝ) * (uDriftLip : ℝ) ^ 2 + (m : ℝ) * (uDiffLip : ℝ) ^ 2) * Udiff
  let K : ℝ := 6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 + (m : ℝ) * (C.diffLip : ℝ) ^ 2)
  have hU_nn : 0 ≤ Udiff := integral_nonneg fun _ ↦ sq_nonneg _
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hU_nn)
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num) (by positivity)
  have hdu_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2)
      (trimMeasureT (μ := μ) T ℱ) := (hu₁_mem.sub hu₂_mem).norm.integrable_sq
  have hΔX_ae : ⇑(Z₁ - Z₂) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry fun s ω ↦ X₁ s ω - X₂ s ω := by
    filter_upwards [Lp.coeFn_sub Z₁ Z₂, hX₁.memLp.coeFn_toLp, hX₂.memLp.coeFn_toLp] with z hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]; rfl
  have h_pt : ∀ t ≤ T, ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂μ ≤ A + K * multiBandEnergy T t (Z₁ - Z₂) := by
    intro t htT
    have h_ae_diff : (fun ω ↦ X₁ t ω - X₂ t ω) =ᵐ[μ] fun ω ↦
        (X₁₀ ω - X₂₀ ω) + multiDriftProcess T ℱ Δb t ω + multiItoIntegralAt hW T ΔH t ω := by
      filter_upwards [hX₁.equation, hX₂.equation,
        multiDriftProcess_sub_ae T ℱ b₁ b₂, multiItoIntegralAt_sub_ae hW T H₁ H₂]
        with ω hx₁ hx₂ hd hi
      rw [hx₁ t htT, hx₂ t htT]
      unfold multiItoProcess
      have h1 : (X₁₀ ω + multiDriftProcess T ℱ b₁ t ω + multiItoIntegralAt hW T H₁ t ω) -
          (X₂₀ ω + multiDriftProcess T ℱ b₂ t ω + multiItoIntegralAt hW T H₂ t ω) =
          (X₁₀ ω - X₂₀ ω) + (multiDriftProcess T ℱ b₁ t ω - multiDriftProcess T ℱ b₂ t ω) +
            (multiItoIntegralAt hW T H₁ t ω - multiItoIntegralAt hW T H₂ t ω) := by abel
      rw [h1, hd t htT, hi t htT]
    have hi0 := (hX₁₀_mem.sub hX₂₀_mem).norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := t)) htT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T ΔH htT).norm.integrable_sq
    have hiΔX : Integrable (fun ω ↦ ‖X₁ t ω - X₂ t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X₁ t ω - X₂ t ω‖ ^ 2) =ᵐ[μ] fun ω ↦
          ‖(X₁₀ ω - X₂₀ ω) + multiDriftProcess T ℱ Δb t ω +
            multiItoIntegralAt hW T ΔH t ω‖ ^ 2 :=
        h_ae_diff.mono fun ω hω ↦ by simp only [hω]
      exact (((hX₁₀_mem.sub hX₂₀_mem).add
        (by simpa [multiDriftProcess_zero] using
          multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := t)) htT)).add
        (multiItoIntegralAt_memLp hW T ΔH htT)).norm.integrable_sq.congr h_eq.symm
    have hsplit : ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂μ ≤
        3 * ∫ ω, ‖X₁₀ ω - X₂₀ ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ := by
      have h_int_eq : ∫ ω, (3 * ‖X₁₀ ω - X₂₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2) ∂μ =
          3 * ∫ ω, ‖X₁₀ ω - X₂₀ ω‖ ^ 2 ∂μ +
          3 * ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ +
          3 * ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ := by
        rw [integral_add
          (f := fun ω ↦ 3 * ‖X₁₀ ω - X₂₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2)
          ((hi0.const_mul 3).add (hid.const_mul 3)) (hii.const_mul 3),
          integral_add (f := fun ω ↦ 3 * ‖X₁₀ ω - X₂₀ ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2)
          (hi0.const_mul 3) (hid.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [← h_int_eq]
      refine integral_mono_ae hiΔX (((hi0.const_mul 3).add (hid.const_mul 3)).add (hii.const_mul 3))
        (h_ae_diff.mono fun ω hω ↦ ?_)
      dsimp only at hω ⊢; rw [hω]
      have htri : ‖(X₁₀ ω - X₂₀ ω) + multiDriftProcess T ℱ Δb t ω +
          multiItoIntegralAt hW T ΔH t ω‖ ≤
          ‖X₁₀ ω - X₂₀ ω‖ + ‖multiDriftProcess T ℱ Δb t ω‖ +
            ‖multiItoIntegralAt hW T ΔH t ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖X₁₀ ω - X₂₀ ω‖ + ‖multiDriftProcess T ℱ Δb t ω‖ +
          ‖multiItoIntegralAt hW T ΔH t ω‖) ^ 2 ≤
          3 * ‖X₁₀ ω - X₂₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X₁₀ ω - X₂₀ ω‖ - ‖multiDriftProcess T ℱ Δb t ω‖),
          sq_nonneg (‖X₁₀ ω - X₂₀ ω‖ - ‖multiItoIntegralAt hW T ΔH t ω‖),
          sq_nonneg (‖multiDriftProcess T ℱ Δb t ω‖ - ‖multiItoIntegralAt hW T ΔH t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact htri)).trans hsq
    have h_rhs_bd (cu cx : ℝ) (hcu : 0 ≤ cu) (hcx : 0 ≤ cx) :
        ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
          (2 * cu ^ 2 * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2 +
            2 * cx ^ 2 * ‖(Z₁ - Z₂) z‖ ^ 2) ∂(trimMeasureT (μ := μ) T ℱ) ≤
        2 * cu ^ 2 * Udiff + 2 * cx ^ 2 * multiBandEnergy T t (Z₁ - Z₂) := by
      have hi1 := (hdu_int.const_mul (2 * cu ^ 2))
      have hi2 := ((Lp.memLp (Z₁ - Z₂)).norm.integrable_sq.const_mul (2 * cx ^ 2))
      rw [integral_add hi1.integrableOn hi2.integrableOn, integral_const_mul, integral_const_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hdu_int (ae_of_all _ fun _ ↦ sq_nonneg _)) (by positivity))
        le_rfl
    have h_drift_bd : ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (2 * (uDriftLip : ℝ) ^ 2 * Udiff +
          2 * (C.driftLip : ℝ) ^ 2 * multiBandEnergy T t (Z₁ - Z₂)) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ Δb (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (Δb a z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
        (Lp.memLp (Δb a)).integrable_sq.integrableOn
      have hi_r : IntegrableOn (fun z ↦
          2 * (uDriftLip : ℝ) ^ 2 * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2 +
            2 * (C.driftLip : ℝ) ^ 2 * ‖(Z₁ - Z₂) z‖ ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
        ((hdu_int.const_mul _).add
          ((Lp.memLp (Z₁ - Z₂)).norm.integrable_sq.const_mul _)).integrableOn
      have hb_sum : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (Δb a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          2 * (uDriftLip : ℝ) ^ 2 * Udiff +
            2 * (C.driftLip : ℝ) ^ 2 * multiBandEnergy T t (Z₁ - Z₂) := by
        refine (show _ ≤ ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
            (2 * (uDriftLip : ℝ) ^ 2 * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2 +
              2 * (C.driftLip : ℝ) ^ 2 * ‖(Z₁ - Z₂) z‖ ^ 2)
            ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans
          (h_rhs_bd uDriftLip C.driftLip uDriftLip.coe_nonneg C.driftLip.coe_nonneg)
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          hi_r (ae_restrict_of_ae ?_)
        have hae : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            Δb a z = C.drift z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) a -
              C.drift z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2) a :=
          ae_all_iff.mpr fun a : Fin d ↦ by
            filter_upwards [Lp.coeFn_sub (b₁ a) (b₂ a), hX₁.drift_ae a, hX₂.drift_ae a]
              with z hsub hb₁ hb₂
            change (b₁ a - b₂ a) z = _
            rw [hsub, Pi.sub_apply, hb₁, hb₂]; rfl
        filter_upwards [hae, hΔX_ae] with z hbz hz
        have hsum : ∑ a : Fin d, (Δb a z) ^ 2 =
            ‖C.drift z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) -
              C.drift z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hbz a]; rfl
        have hstep : ‖C.drift z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) -
            C.drift z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2)‖ ≤
            (C.driftLip : ℝ) * ‖(Z₁ - Z₂) z‖ +
              (uDriftLip : ℝ) * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ := by
          have htri : C.drift z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) -
              C.drift z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2) =
              (C.drift z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) -
                C.drift z.1 z.2 (X₂ z.1 z.2) (u₁.control z.1 z.2)) +
              (C.drift z.1 z.2 (X₂ z.1 z.2) (u₁.control z.1 z.2) -
                C.drift z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2)) := by abel
          rw [htri, show ‖(Z₁ - Z₂) z‖ = ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ by rw [hz]; rfl]
          refine (norm_add_le _ _).trans (add_le_add ?_ (huDrift _ _ _ _ _))
          simpa [dist_eq_norm] using
            (C.drift_lipschitz z.1 z.2 (u₁.control z.1 z.2)).dist_le_mul (X₁ z.1 z.2) (X₂ z.1 z.2)
        rw [hsum]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hstep 2
        nlinarith [sq_nonneg ((C.driftLip : ℝ) * ‖(Z₁ - Z₂) z‖ -
          (uDriftLip : ℝ) * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖)]
      have h_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (Δb a z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      exact h0.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast htT) h_nn).trans
        (mul_le_mul_of_nonneg_left hb_sum T.coe_nonneg))
    have h_diff_bd : ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (2 * (uDiffLip : ℝ) ^ 2 * Udiff +
          2 * (C.diffLip : ℝ) ^ 2 * multiBandEnergy T t (Z₁ - Z₂)) := by
      rw [multiItoIntegralAt_isometry hW T ΔH htT, Finset.sum_comm]
      have hper_j (j : Fin m) : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (ΔH a j z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          2 * (uDiffLip : ℝ) ^ 2 * Udiff +
            2 * (C.diffLip : ℝ) ^ 2 * multiBandEnergy T t (Z₁ - Z₂) := by
        have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (ΔH a j z) ^ 2)
            (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
          (Lp.memLp (ΔH a j)).integrable_sq.integrableOn
        have hi_r : IntegrableOn (fun z ↦
            2 * (uDiffLip : ℝ) ^ 2 * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2 +
              2 * (C.diffLip : ℝ) ^ 2 * ‖(Z₁ - Z₂) z‖ ^ 2)
            (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
          ((hdu_int.const_mul _).add
            ((Lp.memLp (Z₁ - Z₂)).norm.integrable_sq.const_mul _)).integrableOn
        refine (show _ ≤ ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
            (2 * (uDiffLip : ℝ) ^ 2 * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2 +
              2 * (C.diffLip : ℝ) ^ 2 * ‖(Z₁ - Z₂) z‖ ^ 2)
            ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans
          (h_rhs_bd uDiffLip C.diffLip uDiffLip.coe_nonneg C.diffLip.coe_nonneg)
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          hi_r (ae_restrict_of_ae ?_)
        have hae : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            ΔH a j z = C.diff z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) j a -
              C.diff z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2) j a :=
          ae_all_iff.mpr fun a : Fin d ↦ by
            filter_upwards [Lp.coeFn_sub (H₁ a j) (H₂ a j), hX₁.diff_ae a j, hX₂.diff_ae a j]
              with z hsub hh₁ hh₂
            change (H₁ a j - H₂ a j) z = _
            rw [hsub, Pi.sub_apply, hh₁, hh₂]; rfl
        filter_upwards [hae, hΔX_ae] with z hhz hz
        have hsum : ∑ a : Fin d, (ΔH a j z) ^ 2 =
            ‖C.diff z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) j -
              C.diff z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2) j‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hhz a]; rfl
        have hstep : ‖C.diff z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) j -
            C.diff z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2) j‖ ≤
            (C.diffLip : ℝ) * ‖(Z₁ - Z₂) z‖ +
              (uDiffLip : ℝ) * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ := by
          have htri : C.diff z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) j -
              C.diff z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2) j =
              (C.diff z.1 z.2 (X₁ z.1 z.2) (u₁.control z.1 z.2) j -
                C.diff z.1 z.2 (X₂ z.1 z.2) (u₁.control z.1 z.2) j) +
              (C.diff z.1 z.2 (X₂ z.1 z.2) (u₁.control z.1 z.2) j -
                C.diff z.1 z.2 (X₂ z.1 z.2) (u₂.control z.1 z.2) j) := by abel
          rw [htri, show ‖(Z₁ - Z₂) z‖ = ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ by rw [hz]; rfl]
          refine (norm_add_le _ _).trans (add_le_add ?_ (huDiff _ _ _ _ _ j))
          simpa [dist_eq_norm] using
            (C.diff_lipschitz z.1 z.2 (u₁.control z.1 z.2) j).dist_le_mul (X₁ z.1 z.2) (X₂ z.1 z.2)
        rw [hsum]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hstep 2
        nlinarith [sq_nonneg ((C.diffLip : ℝ) * ‖(Z₁ - Z₂) z‖ -
          (uDiffLip : ℝ) * ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖)]
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (ΔH a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (2 * (uDiffLip : ℝ) ^ 2 * Udiff +
              2 * (C.diffLip : ℝ) ^ 2 * multiBandEnergy T t (Z₁ - Z₂)) :=
            Finset.sum_le_sum fun j _ ↦ hper_j j
        _ = (m : ℝ) * (2 * (uDiffLip : ℝ) ^ 2 * Udiff +
              2 * (C.diffLip : ℝ) ^ 2 * multiBandEnergy T t (Z₁ - Z₂)) := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
    dsimp only [A, K]
    linarith
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖X₁ (Real.toNNReal s) ω - X₂ (Real.toNNReal s) ω‖ ^ 2 ∂μ
  let M : ℝ := A + K * ∫ z, ‖(Z₁ - Z₂) z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
  have h_bdd : ∀ t ≤ T, ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂μ ≤ M := fun t htT ↦ by
    have hmb : multiBandEnergy T t (Z₁ - Z₂) ≤
        ∫ z, ‖(Z₁ - Z₂) z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      setIntegral_le_integral (Lp.memLp (Z₁ - Z₂)).norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact (h_pt t htT).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmb hK_nn))
  have hΔX_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2)
      ((timeMeasureT T).prod μ) :=
    (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (Z₁ - Z₂))).norm.integrable_sq.congr
      ((ae_eq_of_ae_eq_trim hΔX_ae).mono fun z hz ↦ by
        change (Z₁ - Z₂) z = Function.uncurry (fun s ω ↦ X₁ s ω - X₂ s ω) z at hz
        dsimp only [Function.uncurry] at hz
        dsimp only; rw [hz])
  have h_time_int : IntegrableOn (fun s : ℝ≥0 ↦ φ s) (Set.Ioc 0 T) timeMeasure := by
    have h1 : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, ‖X₁ s ω - X₂ s ω‖ ^ 2 ∂μ)
        (Set.Ioc 0 T) timeMeasure := hΔX_prod.integral_prod_left
    exact h1.congr_fun (fun s _ ↦ by simp [φ]) measurableSet_Ioc
  have h_gron := multi_integral_gronwall_le (T := (T : ℝ)) (A := A) (K := K) (M := M)
    hA_nn hK_nn (integrableOn_vol_of_timeMeasure h_time_int)
    (fun s hs ↦ h_bdd (Real.toNNReal s) (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (fun s hs ↦ by
      let s' : ℝ≥0 := ⟨s, hs.1⟩
      have hband : multiBandEnergy T s' (Z₁ - Z₂) = ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u := by
        rw [multiBandEnergy_eq_slices T hs.2 (Z₁ - Z₂) hΔX_ae,
          ← setIntegral_timeMeasure_eq_vol (f := φ) s']
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [φ]
      change ∫ ω, ‖X₁ (Real.toNNReal s) ω - X₂ (Real.toNNReal s) ω‖ ^ 2 ∂μ ≤
        A + K * ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u
      rw [Real.toNNReal_of_nonneg hs.1, ← hband]
      exact h_pt s' hs.2)
  intro t htT
  simpa [φ, A, K, Udiff] using h_gron (t : ℝ) ⟨t.coe_nonneg, htT⟩

end ControlStability

end OptimizationDynamics.OptimalControl.Stochastic
