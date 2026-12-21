/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDE
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEEnergy
import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple

/-! # Pardoux–Peng Global Existence for Multidimensional Lipschitz BSDEs (`16.15`)

This module proves global existence and uniqueness of strong predictable `L²` solutions to
`d`-dimensional, `m`-Brownian Lipschitz BSDEs on arbitrary finite horizons `T : ℝ≥0` under the
multidimensional Brownian martingale representation property `HasMultiMRT hW T`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

namespace OptimizationDynamics.OptimalControl.Stochastic.Multidim


/-! ### 3. Pardoux–Peng Global Existence and Markovian PDE Representation -/

section ExistenceAndPDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Helper converting a `PredictableL2` family into the weighted Hilbert space
`WithLp 2 (WithLp 2 (Fin d → PredictableL2 μ ℱ T) ×`
`WithLp 2 (Fin d → Fin m → PredictableL2 μ ℱ T))`. -/
abbrev MultiBSDEState (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (d m : ℕ) : Type _ :=
  WithLp 2 (WithLp 2 (Fin d → PredictableL2 μ ℱ T) ×
    WithLp 2 (Fin d → WithLp 2 (Fin m → PredictableL2 μ ℱ T)))

omit [IsProbabilityMeasure μ] in
lemma multiBSDEState_norm_sq {T : ℝ≥0} (x : MultiBSDEState μ ℱ T d m) :
    ‖x‖ ^ 2 = (∑ a : Fin d, ‖x.ofLp.1 a‖ ^ 2) + ∑ a : Fin d, ∑ j : Fin m, ‖x.ofLp.2 a j‖ ^ 2 := by
  have h1 : ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h2 : ‖x.ofLp.1‖ ^ 2 = ∑ a : Fin d, ‖x.ofLp.1 a‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  have h3 : ‖x.ofLp.2‖ ^ 2 = ∑ a : Fin d, ‖x.ofLp.2 a‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  have h4 : ∀ a : Fin d, ‖x.ofLp.2 a‖ ^ 2 = ∑ j : Fin m, ‖x.ofLp.2 a j‖ ^ 2 := fun a ↦
    PiLp.norm_sq_eq_of_L2 _ _
  rw [h1, h2, h3]; simp_rw [h4]

omit [IsProbabilityMeasure μ] in
lemma multiBSDEState_completeSpace (T : ℝ≥0) :
    CompleteSpace (MultiBSDEState μ ℱ T d m) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hY_c : ∀ a : Fin d, CauchySeq (fun n ↦ (u n).ofLp.1 a) := fun a ↦
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        refine ⟨N, fun k hk l hl ↦ lt_of_le_of_lt ?_ (hN k hk l hl)⟩
        rw [dist_eq_norm, dist_eq_norm]
        refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
        rw [← sq, ← sq, multiBSDEState_norm_sq]
        have h1 : ‖(u k).ofLp.1 a - (u l).ofLp.1 a‖ ^ 2 ≤
            ∑ b : Fin d, ‖(u k - u l).ofLp.1 b‖ ^ 2 :=
          Finset.single_le_sum (f := fun b ↦ ‖(u k - u l).ofLp.1 b‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
        have h2 : 0 ≤ ∑ b : Fin d, ∑ j : Fin m, ‖(u k - u l).ofLp.2 b j‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
    have hZ_c : ∀ (a : Fin d) (j : Fin m), CauchySeq (fun n ↦ (u n).ofLp.2 a j) := fun a j ↦
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        refine ⟨N, fun k hk l hl ↦ lt_of_le_of_lt ?_ (hN k hk l hl)⟩
        rw [dist_eq_norm, dist_eq_norm]
        refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
        rw [← sq, ← sq, multiBSDEState_norm_sq]
        have h1 : ‖(u k).ofLp.2 a j - (u l).ofLp.2 a j‖ ^ 2 ≤
            ∑ i : Fin m, ‖(u k - u l).ofLp.2 a i‖ ^ 2 :=
          Finset.single_le_sum (f := fun i ↦ ‖(u k - u l).ofLp.2 a i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have h2 : ∑ i : Fin m, ‖(u k - u l).ofLp.2 a i‖ ^ 2 ≤
            ∑ b : Fin d, ∑ i : Fin m, ‖(u k - u l).ofLp.2 b i‖ ^ 2 :=
          Finset.single_le_sum (f := fun b ↦ ∑ i : Fin m, ‖(u k - u l).ofLp.2 b i‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
        have h3 : 0 ≤ ∑ b : Fin d, ‖(u k - u l).ofLp.1 b‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
    choose yLim hyLim using fun a ↦ cauchySeq_tendsto_of_complete (hY_c a)
    choose zLim hzLim using fun a j ↦ cauchySeq_tendsto_of_complete (hZ_c a j)
    let lim : MultiBSDEState μ ℱ T d m := (WithLp.equiv 2 _).symm
      ((WithLp.equiv 2 _).symm yLim,
       (WithLp.equiv 2 _).symm fun a ↦ (WithLp.equiv 2 _).symm (zLim a))
    refine ⟨lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let δ : ℝ := ε / Real.sqrt (((d + d * m : ℕ) : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hN_y : ∀ a : Fin d, ∃ N, ∀ n ≥ N, dist ((u n).ofLp.1 a) (yLim a) < δ :=
      fun a ↦ Metric.tendsto_atTop.mp (hyLim a) δ hδ
    have hN_z : ∀ (a : Fin d) (j : Fin m), ∃ N, ∀ n ≥ N, dist ((u n).ofLp.2 a j) (zLim a j) < δ :=
      fun a j ↦ Metric.tendsto_atTop.mp (hzLim a j) δ hδ
    choose Ny hNy using hN_y
    choose Nz hNz using hN_z
    let N : ℕ := max (Finset.univ.sup Ny) (Finset.univ.sup fun a ↦ Finset.univ.sup (Nz a))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_not_ge fun hge ↦ ?_
    have hsq_ge : ε ^ 2 ≤ ‖u n - lim‖ ^ 2 := by nlinarith
    have hy_bd : ∑ a : Fin d, ‖(u n).ofLp.1 a - lim.ofLp.1 a‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      calc ∑ a : Fin d, ‖(u n).ofLp.1 a - lim.ofLp.1 a‖ ^ 2
          ≤ ∑ _a : Fin d, δ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            have hn' : Ny a ≤ n := (Finset.le_sup (f := Ny) (Finset.mem_univ a)).trans
              ((le_max_left _ _).trans hn)
            have hd := hNy a n hn'; rw [dist_eq_norm] at hd
            exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2
        _ = (d : ℝ) * δ ^ 2 := by simp
    have hz_bd : ∑ a : Fin d, ∑ j : Fin m, ‖(u n).ofLp.2 a j - lim.ofLp.2 a j‖ ^ 2 ≤
        (d * m : ℝ) * δ ^ 2 := by
      calc ∑ a : Fin d, ∑ j : Fin m, ‖(u n).ofLp.2 a j - lim.ofLp.2 a j‖ ^ 2
          ≤ ∑ _a : Fin d, ∑ _j : Fin m, δ ^ 2 := Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun j _ ↦ by
              have hn' : Nz a j ≤ n :=
                ((Finset.le_sup (f := Nz a) (Finset.mem_univ j)).trans
                  (Finset.le_sup (f := fun b ↦ Finset.univ.sup (Nz b)) (Finset.mem_univ a))).trans
                  ((le_max_right _ _).trans hn)
              have hd := hNz a j n hn'; rw [dist_eq_norm] at hd
              exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2
        _ = (d * m : ℝ) * δ ^ 2 := by simp; ring
    have hδsq : δ ^ 2 = ε ^ 2 / ((d : ℝ) + (d : ℝ) * (m : ℝ) + 1) := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hden_pos : 0 < (d : ℝ) + (d : ℝ) * (m : ℝ) + 1 := by positivity
    have hlt : ((d : ℝ) + (d : ℝ) * (m : ℝ)) * δ ^ 2 < ε ^ 2 := by
      rw [hδsq, ← mul_div_assoc, div_lt_iff₀ hden_pos]; nlinarith [sq_pos_of_pos hε]
    have hsum_le : ‖u n - lim‖ ^ 2 ≤ ((d : ℝ) + (d : ℝ) * (m : ℝ)) * δ ^ 2 := by
      calc ‖u n - lim‖ ^ 2
          = (∑ a : Fin d, ‖(u n).ofLp.1 a - lim.ofLp.1 a‖ ^ 2) +
              ∑ a : Fin d, ∑ j : Fin m, ‖(u n).ofLp.2 a j - lim.ofLp.2 a j‖ ^ 2 :=
            multiBSDEState_norm_sq (u n - lim)
        _ ≤ (d : ℝ) * δ ^ 2 + (d * m : ℝ) * δ ^ 2 := add_le_add hy_bd hz_bd
        _ = ((d : ℝ) + (d : ℝ) * (m : ℝ)) * δ ^ 2 := by ring
    linarith [hsq_ge, hsum_le, hlt]

/-- Package a predictable `MultiState d`-valued process `Y` with `L²` coordinates into
`Fin d → PredictableL2 μ ℱ T`. -/
lemma multiItoProcess_toPredictableL2 (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {Y₀ : Ω → MultiState d} (hY₀_sm : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T) (a : Fin d) :
    MemLp (fun p : ℝ≥0 × Ω ↦ multiItoProcess hW T Y₀ b H p.1 p.2 a) 2
      (trimMeasureT (μ := μ) T ℱ) := by
  have hsm_p : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ multiItoProcess hW T Y₀ b H p.1 p.2 a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
      (multiItoProcess_isStronglyPredictable hW T hY₀_sm b H)
  have hmem_prod := multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
    hY₀_sm hY₀_mem b H a
  have hnorm : ∫⁻ p, ‖multiItoProcess hW T Y₀ b H p.1 p.2 a‖ₑ ^ (2 : ℝ)
        ∂(trimMeasureT (μ := μ) T ℱ) =
      ∫⁻ p, ‖multiItoProcess hW T Y₀ b H p.1 p.2 a‖ₑ ^ (2 : ℝ) ∂((timeMeasureT T).prod μ) := by
    unfold trimMeasureT
    rw [lintegral_trim ℱ.predictable_le_prod (hsm_p.enorm.pow_const (2 : ℝ))]
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hsm_p.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [hnorm]
  have hlt := hmem_prod.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hmem_prod.aestronglyMeasurable] at hlt
  simpa only [ENNReal.toReal_ofNat, timeMeasureT] using hlt

omit [IsProbabilityMeasure μ] in
/-- Predictability of a uniformly Lipschitz Carathéodory generator composed with predictable
`(Y, Z)` processes. -/
lemma multiLipComp_stronglyMeasurable {T : ℝ≥0} {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    (hf_sm : ∀ y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 y z))
    (hf_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖f s ω y₁ z₁ - f s ω y₂ z₂‖ ≤
        (Ly : ℝ) * ‖y₁ - y₂‖ + (Lz : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ z₁ a j - z₂ a j)))
    {Y : ℝ≥0 → Ω → MultiState d} (hY_p : IsStronglyPredictable ℱ Y)
    (Z : Fin d → Fin m → PredictableL2 μ ℱ T) (a : Fin d) :
    StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (Y p.1 p.2) (fun b j ↦ ⇑(Z b j) p) a) := by
  let E := MultiState d × (Fin d → Fin m → ℝ)
  let Φ : ℝ≥0 × Ω → E := fun p ↦ (Y p.1 p.2, fun b j ↦ ⇑(Z b j) p)
  have hΦ_m : Measurable[ℱ.predictable] Φ := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hY_p.measurable.prodMk
      (Measurable.of_eval fun b ↦ Measurable.of_eval fun j ↦
        (Lp.stronglyMeasurable (Z b j)).measurable)
  have hcont : ∀ p : ℝ≥0 × Ω, Continuous (fun q : E ↦ f p.1 p.2 q.1 q.2 a) := by
    intro p
    refine continuous_iff_continuousAt.mpr fun q ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let C : ℝ := (Ly : ℝ) + (Lz : ℝ) * Real.sqrt ((d * m : ℕ) : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun r hr ↦ ?_⟩
    rw [Prod.dist_eq] at hr
    have h1 : ‖r.1 - q.1‖ < ε / C := by simpa [dist_eq_norm] using (max_lt_iff.mp hr).1
    have h2 : ∀ b j, |r.2 b j - q.2 b j| ≤ ε / C := fun b j ↦
      ((dist_le_pi_dist (r.2 b) (q.2 b) j).trans (dist_le_pi_dist r.2 q.2 b)).trans
        (max_lt_iff.mp hr).2.le
    have hfr : Real.sqrt (frobNormSq fun b j ↦ r.2 b j - q.2 b j) ≤
        Real.sqrt ((d * m : ℕ) : ℝ) * (ε / C) := by
      rw [frobNormSq_eq_sum_sq]
      have hsum : ∑ b : Fin d, ∑ j : Fin m, (r.2 b j - q.2 b j) ^ 2 ≤
          ((d * m : ℕ) : ℝ) * (ε / C) ^ 2 := by
        calc ∑ b : Fin d, ∑ j : Fin m, (r.2 b j - q.2 b j) ^ 2
            ≤ ∑ _b : Fin d, ∑ _j : Fin m, (ε / C) ^ 2 :=
              Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun j _ ↦ by
                have h := abs_le.mp (h2 b j)
                exact sq_le_sq' (by linarith) h.2
          _ = ((d * m : ℕ) : ℝ) * (ε / C) ^ 2 := by simp [Nat.cast_mul]; ring
      calc Real.sqrt _ ≤ Real.sqrt (((d * m : ℕ) : ℝ) * (ε / C) ^ 2) :=
            Real.sqrt_le_sqrt hsum
        _ = Real.sqrt ((d * m : ℕ) : ℝ) * (ε / C) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (div_pos hε hC_pos).le]
    rw [Real.dist_eq]
    calc |f p.1 p.2 r.1 r.2 a - f p.1 p.2 q.1 q.2 a|
        ≤ ‖f p.1 p.2 r.1 r.2 - f p.1 p.2 q.1 q.2‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using
            PiLp.norm_apply_le (f p.1 p.2 r.1 r.2 - f p.1 p.2 q.1 q.2) a
      _ ≤ (Ly : ℝ) * ‖r.1 - q.1‖ +
            (Lz : ℝ) * Real.sqrt (frobNormSq fun b j ↦ r.2 b j - q.2 b j) :=
          hf_lip p.1 p.2 r.1 q.1 r.2 q.2
      _ ≤ (Ly : ℝ) * (ε / C) + (Lz : ℝ) * (Real.sqrt ((d * m : ℕ) : ℝ) * (ε / C)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1.le Ly.coe_nonneg)
            (mul_le_mul_of_nonneg_left hfr Lz.coe_nonneg)
      _ < C * (ε / C) := by
          have hlt : (Ly : ℝ) + (Lz : ℝ) * Real.sqrt ((d * m : ℕ) : ℝ) < C := by
            dsimp only [C]; linarith
          calc _ = ((Ly : ℝ) + (Lz : ℝ) * Real.sqrt ((d * m : ℕ) : ℝ)) * (ε / C) := by ring
            _ < C * (ε / C) := mul_lt_mul_of_pos_right hlt (div_pos hε hC_pos)
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq E
  classical
  let idx (n : ℕ) (p : ℝ≥0 × Ω) : ℕ :=
    Nat.find (hu_dense.exists_dist_lt (Φ p) (show (0 : ℝ) < 1 / (n + 1) by positivity))
  let g : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦ f p.1 p.2 (u (idx n p)).1 (u (idx n p)).2 a
  have hg_m : ∀ n, Measurable (g n) := fun n ↦ by
    have hidx_m : Measurable (idx n) := by
      refine measurable_to_countable' fun k ↦ ?_
      have heq : idx n ⁻¹' {k} =
          (Φ ⁻¹' Metric.ball (u k) (1 / (n + 1))) ∩
          ⋂ j < k, (Φ ⁻¹' Metric.ball (u j) (1 / (n + 1)))ᶜ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Metric.mem_ball, idx, Nat.find_eq_iff, not_lt]
      rw [heq]
      exact (hΦ_m Metric.isOpen_ball.measurableSet).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          (hΦ_m Metric.isOpen_ball.measurableSet).compl)
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : g n ⁻¹' U = ⋃ k : ℕ, (idx n ⁻¹' {k}) ∩
        ((fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (u k).1 (u k).2 a) ⁻¹' U) := by
      ext p; simp [g]
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hidx_m (measurableSet_singleton k)).inter
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
          (hf_sm (u k).1 (u k).2)).measurable hU.measurableSet)
  have hg_tendsto : ∀ p : ℝ≥0 × Ω, Tendsto (fun n ↦ g n p) atTop
      (𝓝 (f p.1 p.2 (Φ p).1 (Φ p).2 a)) := fun p ↦ by
    refine (hcont p).continuousAt.tendsto.comp ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hd := Nat.find_spec (hu_dense.exists_dist_lt (Φ p)
      (show (0 : ℝ) < 1 / (n + 1) by positivity))
    rw [dist_comm] at hd; exact hd.le
  exact (measurable_of_tendsto_metrizable hg_m (tendsto_pi_nhds.mpr hg_tendsto))
    |>.stronglyMeasurable

/-- **Pardoux–Peng theorem for multidimensional Lipschitz BSDEs (`16.15`, [pardouxpeng1990]).**
On an arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` carrying an `m`-dimensional orthogonal
Brownian motion `W` satisfying `HasMultiMRT hW T`, every `d`-dimensional `(Ly, Lz)`-Lipschitz
BSDE with `L²` terminal datum `ξ` and `L²` zero-input generator admits a unique strong
predictable `L²` solution `(Y, Z, β, Y₀)` on any finite horizon `T : ℝ≥0`.

Adapted from [pardouxpeng1990]: differs from Theorem 3.1 by constructing the contraction directly
on the exponentially weighted `WithLp 2` product of `PredictableL2` Hilbert spaces under
`HasMultiMRT hW T`, yielding both existence and global uniqueness on arbitrary finite horizons. -/
@[main_result, cite pardouxpeng1990 "Theorem 3.1, Existence and uniqueness of Lipschitz BSDEs"
  (relation := adapted)]
theorem existsUnique_multi_bsde_pardoux_peng
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} {Ly Lz : ℝ≥0}
    (hmrt : HasMultiMRT (d := d) hW T)
    {f : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {ξ : Ω → MultiState d}
    (hf_sm : ∀ y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 y z))
    (hf_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖f s ω y₁ z₁ - f s ω y₂ z₂‖ ≤
        (Ly : ℝ) * ‖y₁ - y₂‖ + (Lz : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ z₁ a j - z₂ a j)))
    (hf0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0 0 a) 2 (trimMeasureT (μ := μ) T ℱ))
    (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_mem : MemLp ξ 2 μ) :
    (∃ Y Z β Y₀, IsMultiBSDESolution hW T f ξ Y Z β Y₀ ∧
        IsStronglyPredictable ℱ Y) ∧
      ∀ Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀,
        IsMultiBSDESolution hW T f ξ Y₁ Z₁ β₁ Y₁₀ →
        IsMultiBSDESolution hW T f ξ Y₂ Z₂ β₂ Y₂₀ →
        (Y₁₀ =ᵐ[μ] Y₂₀) ∧ (∀ a j, Z₁ a j = Z₂ a j) ∧ (∀ a, β₁ a = β₂ a) ∧
          (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  let c : ℝ := 8 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) + 1
  let ρ : ℝ := c + 1
  have hc_pos : 0 < c := by positivity
  have hρ_pos : 0 < ρ := by linarith
  let E := MultiBSDEState μ ℱ T d m
  -- Build the backward Picard operator `Φ : E → E` via `HasMultiMRT`.
  have step_spec : ∀ x : E,
      ∃ (β : Fin d → PredictableL2 μ ℱ T) (Zout : Fin d → Fin m → PredictableL2 μ ℱ T)
        (Y₀ : Ω → MultiState d),
        StronglyMeasurable[ℱ 0] Y₀ ∧ MemLp Y₀ 2 μ ∧
        (∀ a : Fin d, ⇑(β a) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦
          f p.1 p.2 (multiVecOf fun b ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x.ofLp.1 b)) p)
            (fun b j ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x.ofLp.2 b j)) p) a) ∧
        ((fun ω ↦ ξ ω + multiDriftProcess T ℱ β T ω) =ᵐ[μ]
          fun ω ↦ Y₀ ω + multiItoIntegralAt hW T Zout T ω) := by
    intro x
    let Yin : Fin d → PredictableL2 μ ℱ T := fun a ↦ scaleMultiPred T (-(ρ / 2)) (x.ofLp.1 a)
    let Zin : Fin d → Fin m → PredictableL2 μ ℱ T :=
      fun a j ↦ scaleMultiPred T (-(ρ / 2)) (x.ofLp.2 a j)
    let β : Fin d → PredictableL2 μ ℱ T := fun a ↦
      (multiLipComp_memLp f hf_sm hf_lip hf0 Yin Zin a).toLp _
    have hβ_ae : ∀ a, ⇑(β a) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦
        f p.1 p.2 (multiVecOf fun b ↦ ⇑(Yin b) p) (fun b j ↦ ⇑(Zin b j) p) a :=
      fun a ↦ MemLp.coeFn_toLp _
    have h_sm_T : StronglyMeasurable[ℱ T] (fun ω ↦ ξ ω + multiDriftProcess T ℱ β T ω) :=
      hξ_sm.add (multiDriftProcess_stronglyAdapted T ℱ β T)
    have h_mem_T : MemLp (fun ω ↦ ξ ω + multiDriftProcess T ℱ β T ω) 2 μ := by
      have hdm : MemLp (multiDriftProcess T ℱ β T) 2 μ := by
        have := multiDriftProcess_memLp_sub T ℱ β (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
        simpa [multiDriftProcess_zero] using this
      exact hξ_mem.add hdm
    obtain ⟨Y₀, Zout, hY₀_sm, hY₀_mem, hrep⟩ := hmrt _ h_sm_T h_mem_T
    exact ⟨β, Zout, Y₀, hY₀_sm, hY₀_mem, hβ_ae, hrep⟩
  let βOf (x : E) := (step_spec x).choose
  let ZOf (x : E) := (step_spec x).choose_spec.choose
  let Y₀Of (x : E) := (step_spec x).choose_spec.choose_spec.choose
  have hY₀_sm (x : E) := (step_spec x).choose_spec.choose_spec.choose_spec.1
  have hY₀_mem (x : E) := (step_spec x).choose_spec.choose_spec.choose_spec.2.1
  have hβ_ae (x : E) := (step_spec x).choose_spec.choose_spec.choose_spec.2.2.1
  have hrep (x : E) := (step_spec x).choose_spec.choose_spec.choose_spec.2.2.2
  let POf (x : E) : ℝ≥0 → Ω → MultiState d :=
    multiItoProcess hW T (Y₀Of x) (fun a ↦ -βOf x a) (ZOf x)
  have hP_term (x : E) : POf x T =ᵐ[μ] ξ := by
    have hDneg : ∀ a : Fin d, ∀ᵐ ω ∂μ, scalarDriftMod T ℱ (-βOf x a) T ω =
        -scalarDriftMod T ℱ (βOf x a) T ω := fun a ↦ by
      have hprod := ae_prod_of_ae_trim (Lp.stronglyMeasurable (-βOf x a))
        (Lp.stronglyMeasurable (βOf x a)).neg (Lp.coeFn_neg (βOf x a))
      have hsw : ∀ᵐ ω ∂μ, ∀ᵐ r ∂(timeMeasureT T), ⇑(-βOf x a) (r, ω) = -⇑(βOf x a) (r, ω) :=
        Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
            |>.quasiMeasurePreserving.ae hprod)
      filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (-βOf x a),
        scalarDriftMod_eq_setIntegral_all T ℱ (βOf x a), hsw] with ω h1 h2 hs
      rw [h1 T le_rfl, h2 T le_rfl, ← integral_neg]
      exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hs)
    filter_upwards [hrep x, ae_all_iff.mpr hDneg] with ω hω hD
    have hDeq : multiDriftProcess T ℱ (fun a ↦ -βOf x a) T ω =
        -multiDriftProcess T ℱ (βOf x) T ω := by
      ext a; exact hD a
    dsimp only [POf, multiItoProcess]
    rw [hDeq]
    have h1 : Y₀Of x ω + multiItoIntegralAt hW T (ZOf x) T ω =
        ξ ω + multiDriftProcess T ℱ (βOf x) T ω := hω.symm
    have h2 : Y₀Of x ω + -multiDriftProcess T ℱ (βOf x) T ω +
        multiItoIntegralAt hW T (ZOf x) T ω =
        (Y₀Of x ω + multiItoIntegralAt hW T (ZOf x) T ω) -
        multiDriftProcess T ℱ (βOf x) T ω := by abel
    rw [h2, h1, add_sub_cancel_right]
  let YPred (x : E) (a : Fin d) : PredictableL2 μ ℱ T :=
    (multiItoProcess_toPredictableL2 hW T (hY₀_sm x) (hY₀_mem x)
      (fun b ↦ -βOf x b) (ZOf x) a).toLp _
  let Φ : E → E := fun x ↦
    (WithLp.equiv 2 _).symm
      ((WithLp.equiv 2 _).symm fun a ↦ scaleMultiPred T (ρ / 2) (YPred x a),
       (WithLp.equiv 2 _).symm fun a ↦
         (WithLp.equiv 2 _).symm fun j ↦ scaleMultiPred T (ρ / 2) (ZOf x a j))
  -- Prove `Φ` is a (1/2)-contraction!
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ ?_⟩
    have hE := multi_bsde_diff_exp_energy_subinterval hW (zero_le : (0 : ℝ≥0) ≤ T) ρ
      (hY₀_sm x₁) (hY₀_sm x₂) (hY₀_mem x₁) (hY₀_mem x₂) (βOf x₁) (βOf x₂) (ZOf x₁) (ZOf x₂)
    dsimp only at hE
    have ht0 : ∫ ω, ‖POf x₁ T ω - POf x₂ T ω‖ ^ 2 ∂μ = 0 := by
      have : (fun ω ↦ ‖POf x₁ T ω - POf x₂ T ω‖ ^ 2) =ᵐ[μ] 0 := by
        filter_upwards [hP_term x₁, hP_term x₂] with ω h1 h2
        simp [h1, h2]
      simp [integral_congr_ae this]
    have hnn0 : 0 ≤ Real.exp (ρ * (0 : ℝ)) * ∫ ω, ‖POf x₁ 0 ω - POf x₂ 0 ω‖ ^ 2 ∂μ :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [ht0, mul_zero, zero_add] at hE
    let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc 0 T)
    have : IsFiniteMeasure μr :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    -- Apply Young's inequality: `2 ⟪ΔP, Δβ⟫ ≤ c ‖ΔP‖² + c⁻¹ ‖Δβ‖²`.
    have hY_sq_r : Integrable (fun r ↦ ∫ ω, ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 ∂μ) μr :=
      ((integrable_finsetSum Finset.univ fun a _ ↦
        ((multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
            (hY₀_sm x₁) (hY₀_mem x₁) (fun a ↦ -βOf x₁ a) (ZOf x₁) a).sub
         (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
            (hY₀_sm x₂) (hY₀_mem x₂) (fun a ↦ -βOf x₂ a) (ZOf x₂) a))
          |>.integrable_sq).congr (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, (POf x₁ p.1 p.2 a - POf x₂ p.1 p.2 a) ^ 2 =
              ‖POf x₁ p.1 p.2 - POf x₂ p.1 p.2‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq]; rfl)).integral_prod_left
    have hβ_sq_r : Integrable (fun r ↦ ∫ ω, ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ)
        μr :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        predictableL2_mul_integrable_Ioc (s := 0) le_rfl (βOf x₁ a - βOf x₂ a)
          (βOf x₁ a - βOf x₂ a)).integral_prod_left.congr
        (ae_of_all _ fun r ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
          simp_rw [sq]))
    have hZ_sq_r : Integrable (fun r ↦ ∫ ω,
        frobNormSq (fun a j ↦ ⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ∂μ) μr :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          predictableL2_mul_integrable_Ioc (s := 0) le_rfl (ZOf x₁ a j - ZOf x₂ a j)
            (ZOf x₁ a j - ZOf x₂ a j)).integral_prod_left
    have hPβ_r : Integrable (fun r ↦ ∫ ω, 2 * ⟪POf x₁ r ω - POf x₂ r ω,
        multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)⟫ ∂μ) μr :=
      ((integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul
          ((multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
              (hY₀_sm x₁) (hY₀_mem x₁) (fun a ↦ -βOf x₁ a) (ZOf x₁) a).sub
           (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
              (hY₀_sm x₂) (hY₀_mem x₂) (fun a ↦ -βOf x₂ a) (ZOf x₂) a))
          ((predictableL2_memLp_prod (βOf x₁ a - βOf x₂ a)).mono_measure
            (Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl))).const_mul 2
        |>.congr (ae_of_all _ fun p ↦ by
          change 2 * ∑ a : Fin d, (POf x₁ p.1 p.2 a - POf x₂ p.1 p.2 a) *
              ⇑(βOf x₁ a - βOf x₂ a) p =
            2 * ⟪POf x₁ p.1 p.2 - POf x₂ p.1 p.2, multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) p⟫
          rw [PiLp.inner_apply]
          exact congrArg (2 * ·) (Finset.sum_congr rfl fun a _ ↦ by
            simp [multiVecOf_apply, mul_comm]))).integral_prod_left
    have hmul_int : ∀ {g : ℝ≥0 → ℝ}, Integrable g μr →
        Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) * g r) μr := fun hg ↦
      (hg.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
        ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
          |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg r.coe_nonneg]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ))))
            (norm_nonneg _))
    have h_young_int : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, 2 * ⟪POf x₁ r ω - POf x₂ r ω,
            multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)⟫ ∂μ) ∂timeMeasure ≤
        ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (c * (∫ ω, ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 ∂μ) +
            c⁻¹ * (∫ ω, ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ)) ∂timeMeasure := by
      refine integral_mono_ae (hmul_int hPβ_r)
        (hmul_int ((hY_sq_r.const_mul c).add (hβ_sq_r.const_mul c⁻¹))) ?_
      have hPβ_p := ((integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul
          ((multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
              (hY₀_sm x₁) (hY₀_mem x₁) (fun a ↦ -βOf x₁ a) (ZOf x₁) a).sub
           (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
              (hY₀_sm x₂) (hY₀_mem x₂) (fun a ↦ -βOf x₂ a) (ZOf x₂) a))
          ((predictableL2_memLp_prod (βOf x₁ a - βOf x₂ a)).mono_measure
            (Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl))).const_mul 2
        |>.congr (ae_of_all _ fun p ↦ by
          change 2 * ∑ a : Fin d, (POf x₁ p.1 p.2 a - POf x₂ p.1 p.2 a) *
              ⇑(βOf x₁ a - βOf x₂ a) p =
            2 * ⟪POf x₁ p.1 p.2 - POf x₂ p.1 p.2, multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) p⟫
          rw [PiLp.inner_apply]
          exact congrArg (2 * ·) (Finset.sum_congr rfl fun a _ ↦ by
            simp [multiVecOf_apply, mul_comm])))
      have hY_p := (integrable_finsetSum Finset.univ fun a _ ↦
        ((multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
            (hY₀_sm x₁) (hY₀_mem x₁) (fun a ↦ -βOf x₁ a) (ZOf x₁) a).sub
         (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
            (hY₀_sm x₂) (hY₀_mem x₂) (fun a ↦ -βOf x₂ a) (ZOf x₂) a))
          |>.integrable_sq).congr (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, (POf x₁ p.1 p.2 a - POf x₂ p.1 p.2 a) ^ 2 =
              ‖POf x₁ p.1 p.2 - POf x₂ p.1 p.2‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq]; rfl)
      have hβ_p := integrable_finsetSum Finset.univ fun a _ ↦
        predictableL2_mul_integrable_Ioc (s := 0) le_rfl (βOf x₁ a - βOf x₂ a)
          (βOf x₁ a - βOf x₂ a)
      filter_upwards [hPβ_p.prod_right_ae, hY_p.prod_right_ae, hβ_p.prod_right_ae]
        with r h1 h2 h3
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h3' : Integrable (fun ω ↦ ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2) μ :=
        h3.congr (ae_of_all _ fun ω ↦ by simp_rw [sq])
      have hm := integral_mono_ae h1
        (integrable_add_pt (h2.const_mul c) (h3'.const_mul c⁻¹))
        (ae_of_all _ fun ω ↦ by
          have hcs := real_inner_le_norm (POf x₁ r ω - POf x₂ r ω)
            (multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω))
          have hnsq := multiVecOf_norm_sq (fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω))
          have hsq : 0 ≤ (Real.sqrt c * ‖POf x₁ r ω - POf x₂ r ω‖ -
              (Real.sqrt c)⁻¹ * ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖) ^ 2 :=
            sq_nonneg _
          have hc1 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
          have hc2 : (Real.sqrt c)⁻¹ ^ 2 = c⁻¹ := by rw [inv_pow, hc1]
          have hc3 : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hc_pos)
          have hy : 2 * ‖POf x₁ r ω - POf x₂ r ω‖ *
                ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖ ≤
              c * ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 +
              c⁻¹ * ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖ ^ 2 := by
            have hexp := by
              calc (Real.sqrt c * ‖POf x₁ r ω - POf x₂ r ω‖ -
                    (Real.sqrt c)⁻¹ * ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖) ^ 2
                  = Real.sqrt c ^ 2 * ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 -
                    2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * ‖POf x₁ r ω - POf x₂ r ω‖ *
                      ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖ +
                    (Real.sqrt c)⁻¹ ^ 2 *
                      ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖ ^ 2 := by ring
                _ = c * ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 -
                    2 * ‖POf x₁ r ω - POf x₂ r ω‖ *
                      ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖ +
                    c⁻¹ * ‖multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)‖ ^ 2 := by
                    rw [hc1, hc2, hc3]; ring
            linarith
          dsimp only; rw [← hnsq]
          linarith)
      rw [int_add_pt (h2.const_mul c) (h3'.const_mul c⁻¹),
        integral_const_mul c, integral_const_mul c⁻¹] at hm
      exact hm
    -- Conclude: `‖Φ x₁ - Φ x₂‖² ≤ c⁻¹ ∑_a ‖scale(ρ/2)(β₁ a - β₂ a)‖² ≤ (1/4) ‖x₁ - x₂‖²`.
    have h_lhs_eq : ‖Φ x₁ - Φ x₂‖ ^ 2 =
        (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure) +
        (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, frobNormSq (fun a j ↦ ⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ∂μ) ∂timeMeasure) := by
      have h2ρ : 2 * (ρ / 2) = ρ := by ring
      rw [multiBSDEState_norm_sq]
      have hY_term : ∑ a : Fin d, ‖scaleMultiPred T (ρ / 2) (YPred x₁ a) -
            scaleMultiPred T (ρ / 2) (YPred x₂ a)‖ ^ 2 =
          ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            (∫ ω, ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure := by
        simp_rw [← scaleMultiPred_sub, scaleMultiPred_norm_sq_eq, h2ρ]
        have hi_a : ∀ a : Fin d, Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
            ∫ ω, (⇑(YPred x₁ a - YPred x₂ a) (r, ω)) ^ 2 ∂μ) μr := fun a ↦
          hmul_int ((predictableL2_mul_integrable_Ioc (s := 0) le_rfl (YPred x₁ a - YPred x₂ a)
            (YPred x₁ a - YPred x₂ a)).integral_prod_left.congr (ae_of_all _ fun r ↦
              integral_congr_ae (ae_of_all _ fun ω ↦ (sq _).symm)))
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_a a]
        refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
        have hY_eq_a : ∀ a : Fin d, ∀ᵐ p : ℝ≥0 × Ω ∂(μr.prod μ),
            ⇑(YPred x₁ a - YPred x₂ a) p = (POf x₁ p.1 p.2 - POf x₂ p.1 p.2) a := fun a ↦ by
          have htrim : ⇑(YPred x₁ a - YPred x₂ a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
              fun p ↦ (POf x₁ p.1 p.2 - POf x₂ p.1 p.2) a := by
            filter_upwards [Lp.coeFn_sub (YPred x₁ a) (YPred x₂ a),
              MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T (hY₀_sm x₁) (hY₀_mem x₁)
                (fun b ↦ -βOf x₁ b) (ZOf x₁) a),
              MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T (hY₀_sm x₂) (hY₀_mem x₂)
                (fun b ↦ -βOf x₂ b) (ZOf x₂) a)] with p hs h1 h2
            rw [hs, Pi.sub_apply, h1, h2, PiLp.sub_apply]
          have hsm_rhs : StronglyMeasurable[ℱ.predictable]
              (fun p : ℝ≥0 × Ω ↦ (POf x₁ p.1 p.2 - POf x₂ p.1 p.2) a) :=
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
              ((multiItoProcess_isStronglyPredictable hW T (hY₀_sm x₁)
                  (fun b ↦ -βOf x₁ b) (ZOf x₁)).sub
                (multiItoProcess_isStronglyPredictable hW T (hY₀_sm x₂)
                  (fun b ↦ -βOf x₂ b) (ZOf x₂)))
          exact ae_mono (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right le_rfl)
            le_rfl) le_rfl) (ae_prod_of_ae_trim (Lp.stronglyMeasurable (YPred x₁ a - YPred x₂ a))
              hsm_rhs htrim)
        have hY_r_a : ∀ a : Fin d, ∀ᵐ r ∂μr, ∀ᵐ ω ∂μ,
            ⇑(YPred x₁ a - YPred x₂ a) (r, ω) = (POf x₁ r ω - POf x₂ r ω) a := fun a ↦ by
          have hsm_rhs : StronglyMeasurable[ℱ.predictable]
              (fun p : ℝ≥0 × Ω ↦ (POf x₁ p.1 p.2 - POf x₂ p.1 p.2) a) :=
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
              ((multiItoProcess_isStronglyPredictable hW T (hY₀_sm x₁)
                  (fun b ↦ -βOf x₁ b) (ZOf x₁)).sub
                (multiItoProcess_isStronglyPredictable hW T (hY₀_sm x₂)
                  (fun b ↦ -βOf x₂ b) (ZOf x₂)))
          have hms : MeasurableSet {p : ℝ≥0 × Ω |
              ⇑(YPred x₁ a - YPred x₂ a) p = (POf x₁ p.1 p.2 - POf x₂ p.1 p.2) a} :=
            measurableSet_eq_fun
              ((Lp.stronglyMeasurable (YPred x₁ a - YPred x₂ a)).mono
                ℱ.predictable_le_prod).measurable
              (hsm_rhs.mono ℱ.predictable_le_prod).measurable
          exact (Measure.ae_prod_iff_ae_ae hms).mp (hY_eq_a a)
        have hY_int_a : ∀ a : Fin d, Integrable (fun p : ℝ≥0 × Ω ↦
            ((POf x₁ p.1 p.2 - POf x₂ p.1 p.2) a) ^ 2) (μr.prod μ) := fun a ↦
          ((multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
              (hY₀_sm x₁) (hY₀_mem x₁) (fun b ↦ -βOf x₁ b) (ZOf x₁) a).sub
           (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
              (hY₀_sm x₂) (hY₀_mem x₂) (fun b ↦ -βOf x₂ b) (ZOf x₂) a)).integrable_sq
        filter_upwards [ae_all_iff.mpr hY_r_a,
          ae_all_iff.mpr fun a ↦ (hY_int_a a).prod_right_ae] with r hr hi
        rw [← Finset.mul_sum]; congr 1
        have h_congr : ∀ a : Fin d, ∫ ω, (⇑(YPred x₁ a - YPred x₂ a) (r, ω)) ^ 2 ∂μ =
            ∫ ω, ((POf x₁ r ω - POf x₂ r ω) a) ^ 2 ∂μ := fun a ↦
          integral_congr_ae ((hr a).mono fun ω hω ↦ by dsimp only; rw [hω])
        simp_rw [h_congr]
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi a]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ (EuclideanSpace.real_norm_sq_eq _).symm)
      have hZ_term : ∑ a : Fin d, ∑ j : Fin m, ‖scaleMultiPred T (ρ / 2) (ZOf x₁ a j) -
            scaleMultiPred T (ρ / 2) (ZOf x₂ a j)‖ ^ 2 =
          ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            (∫ ω, frobNormSq (fun a j ↦ ⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ∂μ) ∂timeMeasure := by
        simp_rw [← scaleMultiPred_sub, scaleMultiPred_norm_sq_eq, h2ρ]
        have hi_aj : ∀ a j, Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
            ∫ ω, (⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ^ 2 ∂μ) μr := fun a j ↦
          hmul_int ((predictableL2_mul_integrable_Ioc (s := 0) le_rfl
            (ZOf x₁ a j - ZOf x₂ a j) (ZOf x₁ a j - ZOf x₂ a j)).integral_prod_left.congr
            (ae_of_all _ fun r ↦ integral_congr_ae (ae_of_all _ fun ω ↦ (sq _).symm)))
        have hsum_j : ∀ a : Fin d,
            ∑ j : Fin m, ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
              (∫ ω, (⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ^ 2 ∂μ) ∂timeMeasure =
            ∫ r in Set.Ioc 0 T, ∑ j : Fin m, Real.exp (ρ * (r : ℝ)) *
              (∫ ω, (⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ^ 2 ∂μ) ∂timeMeasure := fun a ↦
          (int_finset_sum Finset.univ fun j _ ↦ hi_aj a j).symm
        simp_rw [hsum_j]
        rw [← int_finset_sum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hi_aj a j]
        refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
        filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
          (predictableL2_mul_integrable_Ioc (s := 0) le_rfl (ZOf x₁ a j - ZOf x₂ a j)
            (ZOf x₁ a j - ZOf x₂ a j)).prod_right_ae] with r hr
        simp_rw [← Finset.mul_sum]; congr 1
        have hsum_j' : ∀ a : Fin d,
            ∑ j : Fin m, ∫ ω, (⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ^ 2 ∂μ =
            ∫ ω, ∑ j : Fin m, (⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ^ 2 ∂μ := fun a ↦
          (int_finset_sum Finset.univ fun j _ ↦
            (hr a j).congr (ae_of_all _ fun _ ↦ (sq _).symm)).symm
        simp_rw [hsum_j']
        rw [← int_finset_sum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            (hr a j).congr (ae_of_all _ fun _ ↦ (sq _).symm)]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ (frobNormSq_eq_sum_sq _).symm)
      have hdiff_1 : ∀ a, (Φ x₁ - Φ x₂).ofLp.1 a = scaleMultiPred T (ρ / 2) (YPred x₁ a) -
          scaleMultiPred T (ρ / 2) (YPred x₂ a) := fun _ ↦ rfl
      have hdiff_2 : ∀ a j, (Φ x₁ - Φ x₂).ofLp.2 a j = scaleMultiPred T (ρ / 2) (ZOf x₁ a j) -
          scaleMultiPred T (ρ / 2) (ZOf x₂ a j) := fun _ _ ↦ rfl
      simp_rw [hdiff_1, hdiff_2]
      rw [hY_term, hZ_term]
    have h_rhs_bd : c⁻¹ * ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ) ∂timeMeasure ≤
        (1 / 4 : ℝ) * ‖x₁ - x₂‖ ^ 2 := by
      have hβ_lip : ∀ᵐ p : ℝ≥0 × Ω ∂(trimMeasureT (μ := μ) T ℱ),
          ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) p) ^ 2 ≤
            2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) *
              ((∑ a : Fin d, (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.1 a - x₂.ofLp.1 a)) p) ^ 2) +
               ∑ a : Fin d, ∑ j : Fin m,
                 (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.2 a j - x₂.ofLp.2 a j)) p) ^ 2) := by
        filter_upwards [ae_all_iff.mpr fun a ↦ Lp.coeFn_sub (βOf x₁ a) (βOf x₂ a),
          ae_all_iff.mpr (hβ_ae x₁), ae_all_iff.mpr (hβ_ae x₂),
          ae_all_iff.mpr fun a ↦ scaleMultiPred_coe_ae T (-(ρ / 2)) (x₁.ofLp.1 a - x₂.ofLp.1 a),
          ae_all_iff.mpr fun a ↦ scaleMultiPred_coe_ae T (-(ρ / 2)) (x₁.ofLp.1 a),
          ae_all_iff.mpr fun a ↦ scaleMultiPred_coe_ae T (-(ρ / 2)) (x₂.ofLp.1 a),
          ae_all_iff.mpr fun a ↦ Lp.coeFn_sub (x₁.ofLp.1 a) (x₂.ofLp.1 a),
          ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
            scaleMultiPred_coe_ae T (-(ρ / 2)) (x₁.ofLp.2 a j - x₂.ofLp.2 a j),
          ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
            scaleMultiPred_coe_ae T (-(ρ / 2)) (x₁.ofLp.2 a j),
          ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
            scaleMultiPred_coe_ae T (-(ρ / 2)) (x₂.ofLp.2 a j),
          ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
            Lp.coeFn_sub (x₁.ofLp.2 a j) (x₂.ofLp.2 a j)]
          with p hsub hb1 hb2 hsy hs1y hs2y hsuby hsz hs1z hs2z hsubz
        have hLHS : ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) p) ^ 2 =
            ‖f p.1 p.2 (multiVecOf fun b ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.1 b)) p)
              (fun b j ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.2 b j)) p) -
             f p.1 p.2 (multiVecOf fun b ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₂.ofLp.1 b)) p)
              (fun b j ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₂.ofLp.2 b j)) p)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [hsub a, Pi.sub_apply, hb1 a, hb2 a, PiLp.sub_apply]
        rw [hLHS]
        let y₁p := multiVecOf fun b ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.1 b)) p
        let y₂p := multiVecOf fun b ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₂.ofLp.1 b)) p
        let z₁p := fun b j ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.2 b j)) p
        let z₂p := fun b j ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₂.ofLp.2 b j)) p
        have hl := hf_lip p.1 p.2 y₁p y₂p z₁p z₂p
        have hsq_l : ‖f p.1 p.2 y₁p z₁p - f p.1 p.2 y₂p z₂p‖ ^ 2 ≤
            2 * (Ly : ℝ) ^ 2 * ‖y₁p - y₂p‖ ^ 2 +
            2 * (Lz : ℝ) ^ 2 * frobNormSq (fun a j ↦ z₁p a j - z₂p a j) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hl 2
          have h3 : Real.sqrt (frobNormSq (fun a j ↦ z₁p a j - z₂p a j)) ^ 2 =
              frobNormSq (fun a j ↦ z₁p a j - z₂p a j) :=
            Real.sq_sqrt (frobNormSq_nonneg _)
          nlinarith [sq_nonneg ((Ly : ℝ) * ‖y₁p - y₂p‖ -
            (Lz : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ z₁p a j - z₂p a j))), h3]
        have hY_eq : ‖multiVecOf (fun b ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.1 b)) p) -
              multiVecOf (fun b ↦ ⇑(scaleMultiPred T (-(ρ / 2)) (x₂.ofLp.1 b)) p)‖ ^ 2 =
            ∑ a : Fin d, (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.1 a - x₂.ofLp.1 a)) p) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by
            simp only [PiLp.sub_apply, multiVecOf_apply, hs1y a, hs2y a, hsy a, hsuby a,
              Pi.sub_apply]
            ring
        have hZ_eq : frobNormSq (fun a j ↦
              ⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.2 a j)) p -
                ⇑(scaleMultiPred T (-(ρ / 2)) (x₂.ofLp.2 a j)) p) =
            ∑ a : Fin d, ∑ j : Fin m,
              (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.2 a j - x₂.ofLp.2 a j)) p) ^ 2 := by
          rw [frobNormSq_eq_sum_sq]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp only [hs1z a j, hs2z a j, hsz a j, hsubz a j, Pi.sub_apply]; ring
        rw [hY_eq, hZ_eq] at hsq_l
        nlinarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
            sq_nonneg (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.1 a - x₂.ofLp.1 a)) p),
          Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
            Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
              sq_nonneg (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.2 a j - x₂.ofLp.2 a j)) p)]
      -- Integrate against `e^{ρ r}` and notice `e^{ρ r} * (e^{-(ρ/2) r})² = 1`!
      have h_int_eq : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            (∫ ω, ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ) ∂timeMeasure =
          ∑ a : Fin d, ‖scaleMultiPred T (ρ / 2) (βOf x₁ a - βOf x₂ a)‖ ^ 2 := by
        have h2ρ : 2 * (ρ / 2) = ρ := by ring
        simp_rw [scaleMultiPred_norm_sq_eq, h2ρ]
        have hi_a : ∀ a : Fin d, Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
            ∫ ω, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ) μr := fun a ↦
          hmul_int ((predictableL2_mul_integrable_Ioc (s := 0) le_rfl (βOf x₁ a - βOf x₂ a)
            (βOf x₁ a - βOf x₂ a)).integral_prod_left.congr (ae_of_all _ fun r ↦
              integral_congr_ae (ae_of_all _ fun ω ↦ (sq _).symm)))
        rw [← int_finset_sum Finset.univ fun a _ ↦ hi_a a]
        refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
        filter_upwards [ae_all_iff.mpr fun a ↦
          (predictableL2_mul_integrable_Ioc (s := 0) le_rfl (βOf x₁ a - βOf x₂ a)
            (βOf x₁ a - βOf x₂ a)).prod_right_ae] with r hr
        rw [← Finset.mul_sum]; congr 1
        exact int_finset_sum Finset.univ fun a _ ↦
          (hr a).congr (ae_of_all _ fun ω ↦ (sq _).symm)
      rw [h_int_eq]
      have h_scale_bd : ∑ a : Fin d, ‖scaleMultiPred T (ρ / 2) (βOf x₁ a - βOf x₂ a)‖ ^ 2 ≤
          2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) * ‖x₁ - x₂‖ ^ 2 := by
        have hLHS_t : ∑ a : Fin d, ‖scaleMultiPred T (ρ / 2) (βOf x₁ a - βOf x₂ a)‖ ^ 2 =
            ∫ p, ∑ a : Fin d, (Real.exp ((ρ / 2) * (p.1 : ℝ)) * ⇑(βOf x₁ a - βOf x₂ a) p) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) := by
          have h1 : ∀ a : Fin d, ‖scaleMultiPred T (ρ / 2) (βOf x₁ a - βOf x₂ a)‖ ^ 2 =
              ∫ p, (Real.exp ((ρ / 2) * (p.1 : ℝ)) * ⇑(βOf x₁ a - βOf x₂ a) p) ^ 2
                ∂(trimMeasureT (μ := μ) T ℱ) := fun a ↦ by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            exact integral_congr_ae
              ((scaleMultiPred_coe_ae T (ρ / 2) (βOf x₁ a - βOf x₂ a)).mono fun p hp ↦ by
                dsimp only
                rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
          simp_rw [h1]
          exact (integral_finsetSum Finset.univ fun a _ ↦
            (Lp.memLp (scaleMultiPred T (ρ / 2) (βOf x₁ a - βOf x₂ a))).integrable_sq.congr
              ((scaleMultiPred_coe_ae T (ρ / 2) _).mono fun p hp ↦ by
                dsimp only; rw [hp])).symm
        have hRHS_t : ‖x₁ - x₂‖ ^ 2 =
            ∫ p, (∑ a : Fin d, (⇑(x₁.ofLp.1 a - x₂.ofLp.1 a) p) ^ 2) +
              ∑ a : Fin d, ∑ j : Fin m, (⇑(x₁.ofLp.2 a j - x₂.ofLp.2 a j) p) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) := by
          rw [multiBSDEState_norm_sq]
          have h1 : ∀ a : Fin d, ‖x₁.ofLp.1 a - x₂.ofLp.1 a‖ ^ 2 =
              ∫ p, (⇑(x₁.ofLp.1 a - x₂.ofLp.1 a) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := fun a ↦ by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [sq])
          have h2 : ∀ a j, ‖x₁.ofLp.2 a j - x₂.ofLp.2 a j‖ ^ 2 =
              ∫ p, (⇑(x₁.ofLp.2 a j - x₂.ofLp.2 a j) p) ^ 2
                ∂(trimMeasureT (μ := μ) T ℱ) := fun a j ↦ by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [sq])
          change (∑ a, ‖x₁.ofLp.1 a - x₂.ofLp.1 a‖ ^ 2) +
              ∑ a, ∑ j, ‖x₁.ofLp.2 a j - x₂.ofLp.2 a j‖ ^ 2 = _
          simp_rw [h1, h2]
          rw [← integral_finsetSum Finset.univ fun a _ ↦
            (Lp.memLp (x₁.ofLp.1 a - x₂.ofLp.1 a)).integrable_sq]
          simp_rw [← integral_finsetSum Finset.univ fun j _ ↦
            (Lp.memLp (x₁.ofLp.2 _ j - x₂.ofLp.2 _ j)).integrable_sq]
          rw [← integral_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              (Lp.memLp (x₁.ofLp.2 a j - x₂.ofLp.2 a j)).integrable_sq]
          exact (integral_add (integrable_finsetSum Finset.univ fun a _ ↦
              (Lp.memLp (x₁.ofLp.1 a - x₂.ofLp.1 a)).integrable_sq)
            (integrable_finsetSum Finset.univ fun a _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦
                (Lp.memLp (x₁.ofLp.2 a j - x₂.ofLp.2 a j)).integrable_sq)).symm
        rw [hLHS_t, hRHS_t, ← integral_const_mul]
        refine integral_mono_ae
          (integrable_finsetSum Finset.univ fun a _ ↦
            (Lp.memLp (scaleMultiPred T (ρ / 2) (βOf x₁ a - βOf x₂ a))).integrable_sq.congr
              ((scaleMultiPred_coe_ae T (ρ / 2) _).mono fun p hp ↦ by
                dsimp only; rw [hp]))
          (((integrable_finsetSum Finset.univ fun a _ ↦
              (Lp.memLp (x₁.ofLp.1 a - x₂.ofLp.1 a)).integrable_sq).add
            (integrable_finsetSum Finset.univ fun a _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦
                (Lp.memLp (x₁.ofLp.2 a j - x₂.ofLp.2 a j)).integrable_sq)).const_mul _) ?_
        filter_upwards [hβ_lip,
          ae_all_iff.mpr fun a ↦ scaleMultiPred_coe_ae T (-(ρ / 2)) (x₁.ofLp.1 a - x₂.ofLp.1 a),
          ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
            scaleMultiPred_coe_ae T (-(ρ / 2)) (x₁.ofLp.2 a j - x₂.ofLp.2 a j)]
          with p hpl hsy hsz
        have hcan : ∀ u : ℝ, (Real.exp ((ρ / 2) * (p.1 : ℝ)) *
            (Real.exp (-(ρ / 2) * (p.1 : ℝ)) * u)) ^ 2 = u ^ 2 := fun u ↦ by
          rw [← mul_assoc, ← Real.exp_add]
          simp
        have hmul_e : ∑ a : Fin d, (Real.exp ((ρ / 2) * (p.1 : ℝ)) * ⇑(βOf x₁ a - βOf x₂ a) p) ^ 2 =
            (Real.exp ((ρ / 2) * (p.1 : ℝ))) ^ 2 *
              ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) p) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hmul_e]
        calc (Real.exp ((ρ / 2) * (p.1 : ℝ))) ^ 2 *
                ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) p) ^ 2
            ≤ (Real.exp ((ρ / 2) * (p.1 : ℝ))) ^ 2 *
                (2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) *
                  ((∑ a : Fin d,
                      (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.1 a - x₂.ofLp.1 a)) p) ^ 2) +
                   ∑ a : Fin d, ∑ j : Fin m,
                     (⇑(scaleMultiPred T (-(ρ / 2)) (x₁.ofLp.2 a j - x₂.ofLp.2 a j)) p) ^ 2)) :=
              mul_le_mul_of_nonneg_left hpl (sq_nonneg _)
          _ = 2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) *
                ((∑ a : Fin d, (⇑(x₁.ofLp.1 a - x₂.ofLp.1 a) p) ^ 2) +
                 ∑ a : Fin d, ∑ j : Fin m, (⇑(x₁.ofLp.2 a j - x₂.ofLp.2 a j) p) ^ 2) := by
              have hsc : ∀ (u : ℝ), (Real.exp ((ρ / 2) * (p.1 : ℝ))) ^ 2 *
                  (Real.exp (-(ρ / 2) * (p.1 : ℝ)) * u) ^ 2 = u ^ 2 := fun u ↦ by
                rw [← mul_pow]; exact hcan u
              calc _ = 2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) *
                    ((∑ a : Fin d, (Real.exp ((ρ / 2) * (p.1 : ℝ))) ^ 2 *
                        (Real.exp (-(ρ / 2) * (p.1 : ℝ)) * ⇑(x₁.ofLp.1 a - x₂.ofLp.1 a) p) ^ 2) +
                     ∑ a : Fin d, ∑ j : Fin m, (Real.exp ((ρ / 2) * (p.1 : ℝ))) ^ 2 *
                        (Real.exp (-(ρ / 2) * (p.1 : ℝ)) *
                          ⇑(x₁.ofLp.2 a j - x₂.ofLp.2 a j) p) ^ 2) := by
                    simp_rw [hsy, hsz, mul_add, Finset.mul_sum]
                    congr 1
                    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
                    · exact Finset.sum_congr rfl fun _ _ ↦
                        Finset.sum_congr rfl fun _ _ ↦ by ring
                _ = _ := by simp_rw [hsc]
      have hconst : c⁻¹ * (2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2)) ≤ 1 / 4 := by
        rw [inv_mul_le_iff₀ hc_pos]; dsimp only [c]; linarith
      calc c⁻¹ * ∑ a : Fin d, ‖scaleMultiPred T (ρ / 2) (βOf x₁ a - βOf x₂ a)‖ ^ 2
          ≤ c⁻¹ * (2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) * ‖x₁ - x₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_scale_bd (inv_nonneg.mpr hc_pos.le)
        _ = (c⁻¹ * (2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2))) * ‖x₁ - x₂‖ ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * ‖x₁ - x₂‖ ^ 2 := mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
    have hsub_int : (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (ρ * (∫ ω, ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 ∂μ) +
            ∫ ω, frobNormSq (fun a j ↦ ⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ∂μ) ∂timeMeasure) -
        (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (c * (∫ ω, ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 ∂μ) +
            c⁻¹ * (∫ ω, ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ)) ∂timeMeasure) =
        ‖Φ x₁ - Φ x₂‖ ^ 2 - c⁻¹ * ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ) ∂timeMeasure := by
      rw [h_lhs_eq, ← int_add_pt (hmul_int hY_sq_r) (hmul_int hZ_sq_r), ← integral_const_mul,
        ← integral_sub (hmul_int (integrable_add_pt (hY_sq_r.const_mul ρ) hZ_sq_r))
          (hmul_int (integrable_add_pt (hY_sq_r.const_mul c) (hβ_sq_r.const_mul c⁻¹))),
        ← integral_sub (integrable_add_pt (hmul_int hY_sq_r) (hmul_int hZ_sq_r))
          ((hmul_int hβ_sq_r).const_mul c⁻¹)]
      exact integral_congr_ae (ae_of_all _ fun r ↦ by
        dsimp only [ρ]; ring_nf)
    have hsq_final : ‖Φ x₁ - Φ x₂‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x₁ - x₂‖) ^ 2 := by
      have hE' : (∫ ω, ‖POf x₁ 0 ω - POf x₂ 0 ω‖ ^ 2 ∂μ) +
          ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            (ρ * (∫ ω, ‖POf x₁ r ω - POf x₂ r ω‖ ^ 2 ∂μ) +
              ∫ ω, frobNormSq (fun a j ↦ ⇑(ZOf x₁ a j - ZOf x₂ a j) (r, ω)) ∂μ) ∂timeMeasure =
          ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            (∫ ω, 2 * ⟪POf x₁ r ω - POf x₂ r ω,
              multiVecOf fun a ↦ ⇑(βOf x₁ a - βOf x₂ a) (r, ω)⟫ ∂μ) ∂timeMeasure := by
        simpa only [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul] using hE
      have h0_nn : 0 ≤ ∫ ω, ‖POf x₁ 0 ω - POf x₂ 0 ω‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : ‖Φ x₁ - Φ x₂‖ ^ 2 -
          c⁻¹ * ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            (∫ ω, ∑ a : Fin d, (⇑(βOf x₁ a - βOf x₂ a) (r, ω)) ^ 2 ∂μ) ∂timeMeasure ≤ 0 := by
        linarith [hE', h0_nn, h_young_int, hsub_int]
      nlinarith [h1, h_rhs_bd]
    rw [dist_eq_norm, dist_eq_norm]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity)
      (by simpa only [sq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hsq_final)
  have : CompleteSpace E := multiBSDEState_completeSpace T
  obtain ⟨x, hx_fix, _, _⟩ := hcontract.exists_fixedPoint (0 : E) (edist_lt_top (0 : E) (Φ 0)).ne
  let Y := POf x
  let Z := ZOf x
  let β := βOf x
  let Y₀ := Y₀Of x
  have hY_eq_in : ∀ a : Fin d, scaleMultiPred T (-(ρ / 2)) (x.ofLp.1 a) = YPred x a := fun a ↦ by
    have h1 : (Φ x).ofLp.1 a = x.ofLp.1 a := congrArg (fun z : E ↦ z.ofLp.1 a) hx_fix
    have h2 : scaleMultiPred T (-(ρ / 2)) (scaleMultiPred T (ρ / 2) (YPred x a)) = YPred x a :=
      scaleMultiPred_cancel T (ρ / 2) (YPred x a)
    exact (congrArg (scaleMultiPred T (-(ρ / 2))) h1.symm).trans h2
  have hZ_eq_in : ∀ a j, scaleMultiPred T (-(ρ / 2)) (x.ofLp.2 a j) = Z a j := fun a j ↦ by
    have h1 : (Φ x).ofLp.2 a j = x.ofLp.2 a j := congrArg (fun z : E ↦ z.ofLp.2 a j) hx_fix
    have h2 : scaleMultiPred T (-(ρ / 2)) (scaleMultiPred T (ρ / 2) (Z a j)) = Z a j :=
      scaleMultiPred_cancel T (ρ / 2) (Z a j)
    exact (congrArg (scaleMultiPred T (-(ρ / 2))) h1.symm).trans h2
  have hsol : IsMultiBSDESolution hW T f ξ Y Z β Y₀ := by
    refine ⟨hY₀_sm x, hY₀_mem x, ae_of_all _ fun _ _ _ ↦ rfl, hP_term x, ?_, ?_⟩
    · intro a
      filter_upwards [hβ_ae x a,
        ae_all_iff.mpr fun b ↦ MemLp.coeFn_toLp
          (multiItoProcess_toPredictableL2 hW T (hY₀_sm x) (hY₀_mem x) (fun c ↦ -β c) Z b)]
        with p hp hYp
      rw [hp]
      simp_rw [hY_eq_in, hZ_eq_in]
      have hvec : (multiVecOf fun b ↦ ⇑(YPred x b) p) = Y p.1 p.2 := by
        ext b; exact hYp b
      rw [hvec]
    · intro a
      have htrim : ⇑(β a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun p ↦ f p.1 p.2 (Y p.1 p.2) (fun b j ↦ ⇑(Z b j) p) a := by
        filter_upwards [hβ_ae x a,
          ae_all_iff.mpr fun b ↦ MemLp.coeFn_toLp
            (multiItoProcess_toPredictableL2 hW T (hY₀_sm x) (hY₀_mem x) (fun c ↦ -β c) Z b)]
          with p hp hYp
        rw [hp]; simp_rw [hY_eq_in, hZ_eq_in]
        have hvec : (multiVecOf fun b ↦ ⇑(YPred x b) p) = Y p.1 p.2 := by
          ext b; exact hYp b
        rw [hvec]
      have hsm_f : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (Y p.1 p.2) (fun b j ↦ ⇑(Z b j) p) a) :=
        multiLipComp_stronglyMeasurable hf_sm hf_lip
          (multiItoProcess_isStronglyPredictable hW T (hY₀_sm x) (fun c ↦ -β c) Z) Z a
      exact ae_prod_of_ae_trim (Lp.stronglyMeasurable (β a)) hsm_f htrim
  have hY_pred : IsStronglyPredictable ℱ Y :=
    multiItoProcess_isStronglyPredictable hW T (hY₀_sm x) (fun c ↦ -β c) Z
  exact ⟨⟨Y, Z, β, Y₀, hsol, hY_pred⟩, fun Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀ hS₁ hS₂ ↦
    multi_bsde_uniqueness_of_lipschitz hW hf_lip hS₁ hS₂⟩

end ExistenceAndPDE

end OptimizationDynamics.OptimalControl.Stochastic.Multidim
