/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/CaratheodoryMarchaud.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ae]).
Changes: native upper hemicontinuity, standard continuous-map compactness,
native Lipschitz differentiation, and proved existence before any solution selection.
-/

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import OptimizationDynamics.Meta.Provenance

/-! # Constructed solutions of bounded differential inclusions

Euler selections, compactness of standard continuous maps, and convex averaged
velocities construct actual trajectories from the original correspondence data.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology NNReal

namespace ODE

private noncomputable def eulerIdx (a b : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min n ⌊((n : ℝ) + 1) * (s - a) / (b - a)⌋₊

private lemma measurable_eulerIdx (a b : ℝ) (n : ℕ) : Measurable (eulerIdx a b n) :=
  measurable_const.min
    (((measurable_const.mul (measurable_id.sub measurable_const)).div_const (b - a)).nat_floor)

private lemma eulerIdx_le (a b : ℝ) (n : ℕ) (s : ℝ) : eulerIdx a b n s ≤ n := min_le_left _ _

private lemma eulerIdx_eq_of_mem_Ico {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k ≤ n) {s : ℝ}
    (hs1 : a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ s)
    (hs2 : s < a + ((k + 1 : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1))) :
    eulerIdx a b n s = k := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu1 : (k : ℝ) ≤ u := by
    rw [le_div_iff₀ hba]
    have hcancel : ((n : ℝ) + 1) * ((k : ℝ) * ((b - a) / ((n : ℝ) + 1))) = (k : ℝ) * (b - a) := by
      field_simp [hn1.ne']
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hs1) hn1.le]
  have hu2 : u < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hba]
    have hsub : s - a < ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) := by push_cast at hs2; linarith
    have hcancel : ((n : ℝ) + 1) * (((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) =
        ((k : ℝ) + 1) * (b - a) := by field_simp [hn1.ne']
    linarith [mul_lt_mul_of_pos_left hsub hn1]
  have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hu1)).mpr ⟨hu1, hu2⟩
  simp only [eulerIdx, u] at hfl ⊢; rw [hfl, min_eq_right hk]

private lemma dist_eulerGrid_le {a b : ℝ} (hab : a < b) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    dist s (a + (eulerIdx a b n s : ℝ) * ((b - a) / ((n : ℝ) + 1))) ≤
      (b - a) / ((n : ℝ) + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := (b - a) / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hba hn1
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hn1.le (sub_nonneg.mpr hs.1)) hba.le
  have hu_le : u ≤ (n : ℝ) + 1 := by rw [div_le_iff₀ hba]; nlinarith [hs.2]
  have hidx_le : (eulerIdx a b n s : ℝ) ≤ u :=
    le_trans (by exact_mod_cast min_le_right n ⌊u⌋₊) (Nat.floor_le hu0)
  have hu_sub : u - (eulerIdx a b n s : ℝ) ≤ 1 := by
    dsimp only [eulerIdx]
    by_cases hfl : ⌊u⌋₊ ≤ n
    · rw [min_eq_right hfl]; linarith [Nat.lt_floor_add_one u]
    · rw [min_eq_left (le_of_not_ge hfl)]; linarith
  have hs_eq : s - a = u * h := by dsimp only [u, h]; field_simp [hba.ne', hn1.ne']
  rw [Real.dist_eq, show s - (a + (eulerIdx a b n s : ℝ) * h) = (u - eulerIdx a b n s) * h by
    linarith, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hidx_le) hh.le)]
  exact (mul_le_mul_of_nonneg_right hu_sub hh.le).trans (by rw [one_mul])

private lemma eulerGrid_mem_Icc {a b : ℝ} (hab : a < b) {n k : ℕ} (hk : k ≤ n + 1) :
    a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
  have hmul : (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ b - a := by
    calc (k : ℝ) * ((b - a) / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
      _ = b - a := by field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le], by linarith⟩

private theorem upperHemicontinuous_exists_delta {E : Type*} [NormedAddCommGroup E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, dist y x < δ → F y ⊆ thickening ε (F x) := by
  have h := hF.forall_isOpen x (thickening ε (F x)) isOpen_thickening
    (self_subset_thickening hε (F x))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨δ, hδ, fun y hy ↦ hsub (mem_ball.mpr hy)⟩

private theorem lipschitzWith_integral_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E} {M : NNReal}
    (hv : ∀ a b, IntervalIntegrable v volume a b) (hbound : ∀ t, ‖v t‖ ≤ M)
    (a : ℝ) (x₀ : E) : LipschitzWith M (fun t ↦ x₀ + ∫ s in a..t, v s) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hv a s) (hv a t), Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae (.of_forall fun u _ ↦ hbound u)

private theorem exists_lipschitz_uniform_limit {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {a b : ℝ} (hab : a < b) {M : NNReal} {x₀ : E} {γn : ℕ → ℝ → E}
    (hLip : ∀ n, LipschitzWith M (γn n)) (ha : ∀ n, γn n a = x₀) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E), StrictMono φ ∧ LipschitzWith M γ ∧ γ a = x₀ ∧
      TendstoUniformlyOn (fun n ↦ γn (φ n)) γ atTop (Icc a b) := by
  let f : ℕ → C(Icc a b, E) := fun n ↦
    ⟨fun t ↦ γn n t, (hLip n).continuous.comp continuous_subtype_val⟩
  have hmem (n : ℕ) (t : Icc a b) : f n t ∈ closedBall x₀ ((M : ℝ) * (b - a)) := by
    apply mem_closedBall.mpr
    change dist (γn n t) x₀ ≤ _
    rw [← ha n]
    refine ((hLip n).dist_le_mul t a).trans (mul_le_mul_of_nonneg_left ?_ M.coe_nonneg)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.2.1)]
    linarith [t.2.2]
  have heq : Equicontinuous (fun n ↦ ⇑(f n)) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / ((M : ℝ) + 1), by positivity, fun u hut n ↦ ?_⟩
    have hsmall : dist (t : ℝ) u < ε / ((M : ℝ) + 1) := by
      simpa only [Subtype.dist_eq, dist_comm] using hut
    calc dist (f n t) (f n u)
      _ ≤ (M : ℝ) * dist (t : ℝ) u := (hLip n).dist_le_mul t u
      _ ≤ ((M : ℝ) + 1) * dist (t : ℝ) u := by gcongr; linarith
      _ < ((M : ℝ) + 1) * (ε / ((M : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hsmall (by positivity)
      _ = ε := by field_simp
  have hc := ContinuousMap.isCompact_closure_range_of_equicontinuous
    (isCompact_closedBall x₀ ((M : ℝ) * (b - a))) heq hmem
  obtain ⟨g, _, φ, hφ, hlim⟩ := hc.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hpt (t : Icc a b) : Tendsto (fun n ↦ f (φ n) t) atTop (𝓝 (g t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hlim
  have hg : LipschitzWith M g := LipschitzWith.of_dist_le_mul fun s t ↦
    le_of_tendsto ((hpt s).dist (hpt t)) (.of_forall fun n ↦ (hLip (φ n)).dist_le_mul s t)
  let γ := IccExtend hab.le g
  have hγ : LipschitzWith M γ := by
    simpa only [γ, IccExtend, mul_one, Function.comp_def] using
      hg.comp (LipschitzWith.projIcc hab.le)
  have hγa : γ a = x₀ := by
    dsimp only [γ]
    rw [IccExtend_of_mem hab.le g (left_mem_Icc.mpr hab.le)]
    apply tendsto_nhds_unique (hpt ⟨a, left_mem_Icc.mpr hab.le⟩)
    exact tendsto_const_nhds.congr fun n ↦ (ha (φ n)).symm
  refine ⟨φ, γ, hφ, hγ, hγa, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
  have hd := (ContinuousMap.dist_apply_le_dist (f := f (φ n)) (g := g) ⟨t, ht⟩).trans_lt
    (hN n hn)
  rw [dist_comm] at hd
  simpa only [γ, IccExtend_of_mem hab.le g ht, f, ContinuousMap.coe_mk] using hd

private theorem exists_small_slope_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {t b c ε : ℝ} {v : E} (htb : t < b) (hc : 0 < c) (hε : 0 < ε)
    (hd : HasDerivAt γ v t) :
    ∃ h : ℝ, 0 < h ∧ h < b - t ∧ h < c ∧ dist (h⁻¹ • (γ (t + h) - γ t)) v < ε := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (b - t) := Ioo_mem_nhdsGT (sub_pos.mpr htb)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 c := Ioo_mem_nhdsGT hc
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ (t + h) - γ t)) v < ε :=
    (hd.tendsto_slope_zero_right.eventually (Metric.ball_mem_nhds v hε)).mono
      fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨h, hh1.1, hh1.2, hh2.2, hh3⟩

private theorem velocity_mem_of_uniform_euler_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → Set E}
    (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {a b : ℝ} (hab : a < b) {M : NNReal}
    {γ : ℝ → E} {γn z v : ℕ → ℝ → E} {err : ℕ → ℝ} {φ : ℕ → ℕ}
    (hv : ∀ n, IntervalIntegrable (v n) volume a b)
    (hdiff : ∀ n s t, γn n t - γn n s = ∫ r in s..t, v n r)
    (hmem : ∀ n r, v n r ∈ F (z n r))
    (hgrid : ∀ n r, r ∈ Icc a b → dist (z n r) (γn n r) ≤ err n)
    (herr : Tendsto (fun n ↦ err (φ n)) atTop (𝓝 0))
    (hunif : TendstoUniformlyOn (fun n ↦ γn (φ n)) γ atTop (Icc a b))
    (hLip : LipschitzWith M γ) {t : ℝ} {w : E} (ht : t ∈ Icc a b) (htb : t ≠ b)
    (hd : HasDerivAt γ w t) : w ∈ F (γ t) := by
  rw [(hclosed (γ t)).mem_iff_infDist_zero (hne (γ t))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hU⟩ := upperHemicontinuous_exists_delta hF (γ t) (half_pos hε)
  obtain ⟨h, hh, hhb, hhδ, hslope⟩ := exists_small_slope_step
    (ht.2.lt_of_ne htb) (show 0 < (δ / 3) / ((M : ℝ) + 1) by positivity) (half_pos hε) hd
  have hth : t + h ∈ Icc a b := ⟨by linarith [ht.1], by linarith⟩
  have hsub : uIcc t (t + h) ⊆ uIcc a b := by
    rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hab.le]
    exact Icc_subset_Icc ht.1 hth.2
  have havg_lim : Tendsto (fun n ↦ h⁻¹ • (∫ r in t..(t + h), v (φ n) r)) atTop
      (𝓝 (h⁻¹ • (γ (t + h) - γ t))) := by
    simp_rw [← hdiff]
    exact ((hunif.tendsto_at hth).sub (hunif.tendsto_at ht)).const_smul h⁻¹
  have hlim_mem : h⁻¹ • (γ (t + h) - γ t) ∈ closure (thickening (ε / 2) (F (γ t))) := by
    apply isClosed_closure.mem_of_tendsto havg_lim
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (δ / 3) (by positivity),
      herr.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))] with n hn herrn
    have hzero : volume (Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr hh).ne'
    have htop : volume (Ioc t (t + h)) ≠ ⊤ := measure_Ioc_lt_top.ne
    have hvel : ∀ᵐ r ∂volume.restrict (Ioc t (t + h)),
        v (φ n) r ∈ thickening (ε / 2) (F (γ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrI : r ∈ Icc a b := ⟨ht.1.trans hr.1.le, hr.2.trans hth.2⟩
      have hrt : dist r t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
        linarith [hr.2]
      have hγdist : dist (γ r) (γ t) < δ / 3 := by
        have hM : (M : ℝ) ≤ M + 1 := by linarith
        calc dist (γ r) (γ t)
          _ ≤ (M : ℝ) * dist r t := hLip.dist_le_mul r t
          _ ≤ ((M : ℝ) + 1) * h := mul_le_mul hM hrt dist_nonneg (by positivity)
          _ < ((M : ℝ) + 1) * ((δ / 3) / ((M : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hhδ (by positivity)
          _ = δ / 3 := by field_simp
      have hpath : dist (γn (φ n) r) (γ r) < δ / 3 := by
        rw [dist_comm]
        exact hn r hrI
      have hclose : dist (z (φ n) r) (γ t) < δ := by
        linarith [dist_triangle (z (φ n) r) (γn (φ n) r) (γ t),
          dist_triangle (γn (φ n) r) (γ r) (γ t), hgrid (φ n) r hrI]
      exact hU _ hclose (hmem (φ n) r)
    have havg := ((hconv (γ t)).thickening (ε / 2)).set_average_mem_closure
      hzero htop hvel ((hv (φ n)).mono_set hsub).1
    have heq : (⨍ r in Ioc t (t + h), v (φ n) r ∂volume) =
        h⁻¹ • ∫ r in t..(t + h), v (φ n) r := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    rwa [← heq]
  have hdist : infDist (h⁻¹ • (γ (t + h) - γ t)) (F (γ t)) ≤ ε / 2 := by
    rw [infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| mem_cthickening_iff.mp <|
      closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening hlim_mem
  have hdist' : infDist w (F (γ t)) ≤ infDist (h⁻¹ • (γ (t + h) - γ t)) (F (γ t)) +
      dist w (h⁻¹ • (γ (t + h) - γ t)) := infDist_le_infDist_add_dist
  rw [dist_comm] at hdist'
  linarith

/-- **Constructed finite-interval existence for bounded differential inclusions.**
Original upper-hemicontinuous, nonempty closed convex correspondence data construct an
actual Lipschitz and absolutely continuous trajectory satisfying the inclusion a.e.
This differs from [paperlib2026ae] by using native correspondence and curve predicates,
standard continuous-map compactness and native differentiation, with no input solution. -/
@[main_result, cite paperlib2026ae "CaratheodoryMarchaudExistence" (relation := adapted)]
theorem exists_bounded_differential_inclusion_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {M : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ M)
    {a b : ℝ} (hab : a < b) (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧ LipschitzWith M γ ∧ AbsolutelyContinuousOnInterval γ a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
  classical
  let sel := fun x ↦ (hne x).choose
  have hsel (x : E) : sel x ∈ F x := (hne x).choose_spec
  have hsel_bound (x : E) : ‖sel x‖ ≤ M := hbound x _ (hsel x)
  let step := fun n : ℕ ↦ (b - a) / ((n : ℝ) + 1)
  have hstep (n : ℕ) : 0 < step n := div_pos (sub_pos.mpr hab) (by positivity)
  let grid := fun n k : ℕ ↦ a + (k : ℝ) * step n
  let z : ℕ → ℕ → E := fun n ↦ Nat.rec x₀ (fun _ x ↦ x + step n • sel x)
  let frozen := fun n r ↦ z n (eulerIdx a b n r)
  let vel := fun n r ↦ sel (frozen n r)
  have hvel_meas (n : ℕ) : StronglyMeasurable (vel n) :=
    (StronglyMeasurable.of_discrete (f := fun k ↦ sel (z n k))).comp_measurable
      (measurable_eulerIdx a b n)
  have hvel_int (n : ℕ) (s t : ℝ) : IntervalIntegrable (vel n) volume s t := by
    have hOn : IntegrableOn (vel n) (Icc (min s t) (max s t)) :=
      (integrableOn_const (C := (M : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (hvel_meas n).aestronglyMeasurable (.of_forall fun r ↦ hsel_bound (frozen n r))
    exact hOn.intervalIntegrable
  let γn := fun n t ↦ x₀ + ∫ r in a..t, vel n r
  have hγn (n : ℕ) : LipschitzWith M (γn n) :=
    lipschitzWith_integral_of_bounded (hvel_int n) (fun r ↦ hsel_bound (frozen n r)) a x₀
  have hγn_a (n : ℕ) : γn n a = x₀ := by simp [γn]
  have hγn_grid : ∀ n k, k ≤ n + 1 → γn n (grid n k) = z n k := by
    intro n k hk
    induction k with
    | zero => simp [γn, grid, z]
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hkk : grid n k ≤ grid n (k + 1) := by
        dsimp [grid]
        push_cast
        nlinarith [hstep n]
      have hcell : (∫ r in (grid n k)..(grid n (k + 1)), vel n r) = step n • sel (z n k) := by
        have heq : (∫ r in (grid n k)..(grid n (k + 1)), vel n r) =
            ∫ _ in (grid n k)..(grid n (k + 1)), sel (z n k) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [show ∀ᵐ r : ℝ, r ≠ grid n (k + 1) by
            simp [ae_iff, measure_singleton]] with r hr hmem
          rw [uIoc_of_le hkk] at hmem
          have hidx := eulerIdx_eq_of_mem_Ico hab n k hkn hmem.1.le
            (lt_of_le_of_ne hmem.2 hr)
          simp only [vel, frozen, hidx]
        rw [heq, intervalIntegral.integral_const]
        congr 1
        dsimp [grid]
        push_cast
        ring
      calc γn n (grid n (k + 1))
        _ = γn n (grid n k) + ∫ r in (grid n k)..(grid n (k + 1)), vel n r := by
          dsimp only [γn]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hvel_int n a (grid n k)) (hvel_int n (grid n k) (grid n (k + 1))), add_assoc]
        _ = z n k + step n • sel (z n k) := by
          rw [ih (hkn.trans (Nat.le_succ n)), hcell]
        _ = z n (k + 1) := rfl
  obtain ⟨φ, γ, hφ, hγ, hγa, hunif⟩ := exists_lipschitz_uniform_limit hab hγn hγn_a
  have hgrid_error : ∀ n r, r ∈ Icc a b →
      dist (frozen n r) (γn n r) ≤ (M : ℝ) * step n := by
    intro n r hr
    have hk : eulerIdx a b n r ≤ n + 1 := (eulerIdx_le a b n r).trans (Nat.le_succ n)
    rw [show frozen n r = γn n (grid n (eulerIdx a b n r)) from (hγn_grid n _ hk).symm,
      dist_comm]
    exact ((hγn n).dist_le_mul r (grid n (eulerIdx a b n r))).trans
      (mul_le_mul_of_nonneg_left (dist_eulerGrid_le hab n hr) M.coe_nonneg)
  have herr : Tendsto (fun n ↦ (M : ℝ) * step (φ n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    simpa only [step, div_eq_mul_inv, mul_zero] using
      (hinv.const_mul (b - a)).const_mul (M : ℝ)
  have hdiff : ∀ n s t, γn n t - γn n s = ∫ r in s..t, vel n r := by
    intro n s t
    dsimp only [γn]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hvel_int n a t) (hvel_int n a s)]
  refine ⟨γ, hγa, hγ, hγ.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  have hderiv : ∀ᵐ t : ℝ, DifferentiableAt ℝ γ t := hγ.ae_differentiableAt
  have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hderiv, ae_restrict_of_ae hne_b,
    ae_restrict_mem measurableSet_Icc] with t hd htb ht
  exact ⟨deriv γ t, hd.hasDerivAt,
    velocity_mem_of_uniform_euler_limit hF hne hclosed hconv hab
      (fun n ↦ hvel_int n a b) hdiff (fun n r ↦ hsel (frozen n r)) hgrid_error
      herr hunif hγ ht htb hd.hasDerivAt⟩

/-- An actual bounded-inclusion trajectory chosen from public proved finite-interval
existence. This differs from [paperlib2026ae] by exposing the selected standard curve
only after deriving existence from original correspondence data. -/
@[expose, cite paperlib2026ae "CaratheodoryMarchaudExistence" (relation := adapted)]
noncomputable def boundedDifferentialInclusionSolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {M : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ M)
    {a b : ℝ} (hab : a < b) (x₀ : E) : ℝ → E :=
  (exists_bounded_differential_inclusion_solution hF hne hclosed hconv hbound hab x₀).choose

/-- The actual chosen curve has its initial value, global Lipschitz bound, native absolute
continuity and original a.e. inclusion on the prescribed interval. -/
theorem boundedDifferentialInclusionSolution_spec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {M : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ M)
    {a b : ℝ} (hab : a < b) (x₀ : E) :
    let γ := boundedDifferentialInclusionSolution hF hne hclosed hconv hbound hab x₀
    γ a = x₀ ∧ LipschitzWith M γ ∧ AbsolutelyContinuousOnInterval γ a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) :=
  (exists_bounded_differential_inclusion_solution hF hne hclosed hconv hbound hab x₀).choose_spec

end ODE
