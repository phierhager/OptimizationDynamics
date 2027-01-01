/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance

/-!
# 1D `W^{1,p}` Sobolev Embeddings: Morrey–Hölder, Poincaré, and Rellich–Kondrachov

This module formalizes the classical one-dimensional Sobolev embeddings on a compact interval
`[a, b]` for `1 < p < ∞` (Brezis 2011, Theorem 8.2 & Theorem 8.8; Evans 2010, §5.6):

- **Weak-FTC `W^{1,p}(a, b)` predicate**: `IsW1p1D a b p u du` (`u y - u x = ∫ t in x..y, du t`,
  `du ∈ L^p(Icc a b)`).
- **Sharp Morrey–Hölder embedding** (`w1p1D_morrey_holder_le`, `w1p1D_holderOnWith`):
  `|u y - u x| ≤ |y - x| ^ (1 - 1 / p) * (∫ t in Icc a b, |du t| ^ p) ^ (1 / p)`.
- **`W^{1,p}_0` `L^∞` and Poincaré inequalities** (`w1p1D_linfty_le`, `w1p1D_poincare_le`):
  for `u a = 0`, `|u x| ≤ (b - a) ^ (1 - 1 / p) * ‖du‖_{L^p}` and
  `(∫ t in Icc a b, |u t| ^ p) ^ (1 / p) ≤ (b - a) * (∫ t in Icc a b, |du t| ^ p) ^ (1 / p)`.
- **Rellich–Kondrachov compact embedding** (`w1p1D_rellich_kondrachov_compact`):
  any bounded sequence in `W^{1,p}(a, b)` (`1 < p < ∞`) has compact closure in `C(Icc a b, ℝ)`
  (and hence a uniformly convergent subsequence), proved directly from
  `ContinuousMap.isCompact_closure_range_of_equicontinuous`.

Standard background references include [brezis2011] and [evans2010].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.PDE.Elliptic

section SobolevW1p1D

/-- `L^p` norm on `Icc a b`: `(∫ t in Icc a b, |f t| ^ p) ^ (1 / p)`. -/
def lpNormIcc (a b p : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in Icc a b, |f t| ^ p) ^ (1 / p)

/-- Predicate asserting that `u` belongs to `W^{1,p}(a, b)` with weak derivative `du`:
`u` satisfies the interval FTC against `du` on `[a, b]` and `du ∈ L^p(Icc a b)`. -/
structure IsW1p1D (a b p : ℝ) (u du : ℝ → ℝ) : Prop where
  /-- Interval integrability of `du` on `[a, b]`. -/
  int_du : IntegrableOn du (Icc a b) volume
  /-- `L^p` integrability of `du` on `[a, b]`. -/
  int_du_pow : IntegrableOn (fun t ↦ |du t| ^ p) (Icc a b) volume
  /-- Fundamental theorem of calculus representation on `[a, b]`. -/
  ftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, u y - u x = ∫ t in x..y, du t

lemma lpNormIcc_nonneg (a b p : ℝ) (f : ℝ → ℝ) : 0 ≤ lpNormIcc a b p f :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- **Sharp 1D Morrey–Hölder inequality** (`W^{1,p}(a, b) ↪ C^{0, 1 - 1/p}([a, b])`):
for `1 < p < ∞` and `x, y ∈ [a, b]`,
`|u y - u x| ≤ |y - x| ^ (1 - 1 / p) * lpNormIcc a b p du`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 8.2, 1D Morrey–Sobolev embedding"
  (relation := adapted)]
theorem w1p1D_morrey_holder_le {a b p : ℝ} (hp : 1 < p) {u du : ℝ → ℝ}
    (hu : IsW1p1D a b p u du) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |u y - u x| ≤ |y - x| ^ (1 - 1 / p) * lpNormIcc a b p du := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  let q : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp only [q]
    field_simp [(sub_pos.mpr hp).ne', hp_pos.ne']
    ring
  have hq_inv : 1 / q = 1 - 1 / p := by
    have hinv := hconj.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  have hordered : ∀ r s : ℝ, r ∈ Icc a b → s ∈ Icc a b → r ≤ s →
      |u s - u r| ≤ (s - r) ^ (1 - 1 / p) * lpNormIcc a b p du := fun r s hr hs hrs ↦ by
    have hsub : Ioc r s ⊆ Icc a b := fun t ht ↦ ⟨hr.1.trans ht.1.le, ht.2.trans hs.2⟩
    have hftc := hu.ftc r hr s hs
    rw [hftc, intervalIntegral.integral_of_le hrs]
    have h1 : |∫ t in Ioc r s, du t| ≤ ∫ t in Ioc r s, |du t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioc r s)) du
    have hdu_mem : MemLp (fun t ↦ |du t|) (ENNReal.ofReal p) (volume.restrict (Ioc r s)) := by
      have hmeas : AEStronglyMeasurable (fun t ↦ |du t|) (volume.restrict (Ioc r s)) :=
        (hu.int_du.aestronglyMeasurable.mono_set hsub).norm
      have hfin := (hu.int_du_pow.mono_set hsub).hasFiniteIntegral
      have hlt : eLpNorm (fun t ↦ |du t|) (ENNReal.ofReal p) (volume.restrict (Ioc r s)) < ⊤ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hmeas]
        rw [ENNReal.toReal_ofReal hp_pos.le]
        have hli : ∫⁻ t in Ioc r s, ‖|du t|‖ₑ ^ p < ⊤ := by
          simp only [HasFiniteIntegral] at hfin
          refine lt_of_eq_of_lt (lintegral_congr fun t ↦ ?_) hfin
          have hnn : 0 ≤ |du t| ^ p := Real.rpow_nonneg (abs_nonneg _) _
          rw [show ‖|du t|‖ₑ = ENNReal.ofReal |du t| from
                Real.enorm_eq_ofReal (abs_nonneg _),
            show ‖|du t| ^ p‖ₑ = ENNReal.ofReal (|du t| ^ p) from
                Real.enorm_eq_ofReal hnn,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hli.ne
      exact hlt
    have hconst_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal q)
        (volume.restrict (Ioc r s)) := by
      have : IsFiniteMeasure (volume.restrict (Ioc r s)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      exact memLp_const 1
    have hhoelder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Filter.Eventually.of_forall fun t ↦ abs_nonneg (du t))
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      hdu_mem hconst_mem
    have hvol : ∫ _ in Ioc r s, (1 : ℝ) ^ q = s - r := by
      simp [hrs]
    have hmono : ∫ t in Ioc r s, |du t| ^ p ≤ ∫ t in Icc a b, |du t| ^ p :=
      setIntegral_mono_set hu.int_du_pow
        (Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Filter.Eventually.of_forall hsub)
    calc |∫ t in Ioc r s, du t|
        ≤ ∫ t in Ioc r s, |du t| * (1 : ℝ) := by simpa using h1
      _ ≤ (∫ t in Ioc r s, |du t| ^ p) ^ (1 / p) * (∫ _ in Ioc r s, (1 : ℝ) ^ q) ^ (1 / q) :=
          hhoelder
      _ = (∫ t in Ioc r s, |du t| ^ p) ^ (1 / p) * (s - r) ^ (1 - 1 / p) := by
          rw [hvol, hq_inv]
      _ ≤ lpNormIcc a b p du * (s - r) ^ (1 - 1 / p) := by
          unfold lpNormIcc
          gcongr
      _ = (s - r) ^ (1 - 1 / p) * lpNormIcc a b p du := mul_comm _ _
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hordered x y hx hy hxy
  · rw [abs_sub_comm (u y) (u x), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered y x hy hx hyx

/-- `HolderOnWith` packaging of the 1D Morrey–Hölder embedding on `Icc a b`. -/
theorem w1p1D_holderOnWith {a b p : ℝ} (hp : 1 < p) {u du : ℝ → ℝ}
    (hu : IsW1p1D a b p u du) :
    HolderOnWith (lpNormIcc a b p du).toNNReal (1 - 1 / p).toNNReal u (Icc a b) := by
  have hα : 0 ≤ 1 - 1 / p := by
    have hp_pos : 0 < p := lt_trans zero_lt_one hp
    rw [sub_nonneg, div_le_one hp_pos]; exact hp.le
  intro x hx y hy
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have h := w1p1D_morrey_holder_le hp hu hx hy
  have hcast : ((lpNormIcc a b p du).toNNReal : ℝ≥0∞) = ENNReal.ofReal (lpNormIcc a b p du) :=
    rfl
  rw [hcast, Real.coe_toNNReal _ hα]
  calc ENNReal.ofReal |u x - u y|
      ≤ ENNReal.ofReal (|x - y| ^ (1 - 1 / p) * lpNormIcc a b p du) :=
        ENNReal.ofReal_le_ofReal (by rw [abs_sub_comm (u x), abs_sub_comm x]; exact h)
    _ = ENNReal.ofReal (lpNormIcc a b p du) * ENNReal.ofReal |x - y| ^ (1 - 1 / p) := by
        rw [mul_comm, ENNReal.ofReal_mul (lpNormIcc_nonneg a b p du),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα]

lemma w1p1D_continuousOn {a b p : ℝ} (hp : 1 < p) {u du : ℝ → ℝ}
    (hu : IsW1p1D a b p u du) :
    ContinuousOn u (Icc a b) := by
  have hα : 0 < 1 - 1 / p := by
    have hp_pos : 0 < p := lt_trans zero_lt_one hp
    rw [sub_pos, div_lt_one hp_pos]; exact hp
  exact (w1p1D_holderOnWith hp hu).continuousOn (Real.toNNReal_pos.mpr hα)

/-- **1D `W^{1,p}_0` `L^∞` Sobolev inequality**: if `u a = 0`, then for all `x ∈ [a, b]`,
`|u x| ≤ (b - a) ^ (1 - 1 / p) * lpNormIcc a b p du`. -/
theorem w1p1D_linfty_le {a b p : ℝ} (hab : a ≤ b) (hp : 1 < p) {u du : ℝ → ℝ}
    (hu : IsW1p1D a b p u du) (h0 : u a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤ (b - a) ^ (1 - 1 / p) * lpNormIcc a b p du := by
  have hα : 0 ≤ 1 - 1 / p := by
    have hp_pos : 0 < p := lt_trans zero_lt_one hp
    rw [sub_nonneg, div_le_one hp_pos]; exact hp.le
  have h := w1p1D_morrey_holder_le hp hu ⟨le_rfl, hab⟩ hx
  rw [h0, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (lpNormIcc_nonneg a b p du))
  exact Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (by linarith [hx.2]) hα

/-- **1D `W^{1,p}_0` Poincaré inequality** (`1 < p < ∞`): if `u a = 0`, then
`lpNormIcc a b p u ≤ (b - a) * lpNormIcc a b p du`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 8.13, 1D W^{1,p}_0 Poincaré inequality"
  (relation := adapted)]
theorem w1p1D_poincare_le {a b p : ℝ} (hab : a ≤ b) (hp : 1 < p) {u du : ℝ → ℝ}
    (hu : IsW1p1D a b p u du) (h0 : u a = 0) :
    lpNormIcc a b p u ≤ (b - a) * lpNormIcc a b p du := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  let M : ℝ := (b - a) ^ (1 - 1 / p) * lpNormIcc a b p du
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
    (lpNormIcc_nonneg a b p du)
  have hpt : ∀ x ∈ Icc a b, |u x| ^ p ≤ M ^ p := fun x hx ↦
    Real.rpow_le_rpow (abs_nonneg _) (w1p1D_linfty_le hab hp hu h0 hx) hp_pos.le
  have hu_cont : ContinuousOn u (Icc a b) := w1p1D_continuousOn hp hu
  have hu_pow_int : IntegrableOn (fun x ↦ |u x| ^ p) (Icc a b) volume :=
    ((hu_cont.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le)).integrableOn_Icc
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M ^ p) (Icc a b) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hint_le : ∫ x in Icc a b, |u x| ^ p ≤ (b - a) * M ^ p := by
    calc ∫ x in Icc a b, |u x| ^ p
        ≤ ∫ _ in Icc a b, M ^ p := setIntegral_mono_on hu_pow_int hconst_int
            measurableSet_Icc hpt
      _ = (b - a) * M ^ p := by
          simp [hab]
  unfold lpNormIcc
  calc (∫ x in Icc a b, |u x| ^ p) ^ (1 / p)
      ≤ ((b - a) * M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hint_le (by positivity)
    _ = (b - a) ^ (1 / p) * M := by
        rw [Real.mul_rpow (sub_nonneg.mpr hab) (Real.rpow_nonneg hM_nn _),
          ← Real.rpow_mul hM_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = ((b - a) ^ (1 / p) * (b - a) ^ (1 - 1 / p)) * lpNormIcc a b p du := by
        dsimp only [M]; ring
    _ = (b - a) * lpNormIcc a b p du := by
        congr 1
        by_cases hba : b - a = 0
        · rw [hba, Real.zero_rpow (by positivity), zero_mul]
        · have hpos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
          rw [← Real.rpow_add hpos, show 1 / p + (1 - 1 / p) = 1 by ring, Real.rpow_one]

/-- **1D Rellich–Kondrachov compact embedding** (`W^{1,p}(a, b) ↪ C([a, b])` for `1 < p < ∞`):
any family `u : ι → ℝ → ℝ` with weak derivatives `du` satisfying `|u i a| ≤ R` and
`lpNormIcc a b p (du i) ≤ R` has compact closure in `C(Icc a b, ℝ)` (and hence every sequence has
a uniformly convergent subsequence on `[a, b]`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 8.8, 1D Rellich–Kondrachov compact embedding"
  (relation := adapted)]
theorem w1p1D_rellich_kondrachov_compact {ι : Type*} {a b p R : ℝ}
    (hab : a ≤ b) (hp : 1 < p) (hR : 0 ≤ R)
    {u du : ι → ℝ → ℝ}
    (hw1p : ∀ i, IsW1p1D a b p (u i) (du i))
    (hinit : ∀ i, |u i a| ≤ R)
    (hgrad : ∀ i, lpNormIcc a b p (du i) ≤ R) :
    let f : ι → C(Icc a b, ℝ) := fun i ↦
      ⟨fun x ↦ u i x.1, (w1p1D_continuousOn hp (hw1p i)).domRestrict⟩
    IsCompact (closure (range f)) := by
  intro f
  have hα_pos : 0 < 1 - 1 / p := by
    have hp_pos : 0 < p := lt_trans zero_lt_one hp
    rw [sub_pos, div_lt_one hp_pos]; exact hp
  let M : ℝ := R + (b - a) ^ (1 - 1 / p) * R
  have hbound : ∀ i (x : Icc a b), f i x ∈ Icc (-M) M := fun i x ↦ by
    have hdiff := w1p1D_morrey_holder_le hp (hw1p i) ⟨le_rfl, hab⟩ x.2
    rw [abs_of_nonneg (sub_nonneg.mpr x.2.1)] at hdiff
    have hle : |u i x.1 - u i a| ≤ (b - a) ^ (1 - 1 / p) * R := by
      refine hdiff.trans (mul_le_mul ?_ (hgrad i) (lpNormIcc_nonneg a b p (du i))
        (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
      exact Real.rpow_le_rpow (sub_nonneg.mpr x.2.1) (by linarith [x.2.2]) hα_pos.le
    have habs : |u i x.1| ≤ M := by
      calc |u i x.1| = |(u i x.1 - u i a) + u i a| := by ring_nf
        _ ≤ |u i x.1 - u i a| + |u i a| := abs_add_le _ _
        _ ≤ (b - a) ^ (1 - 1 / p) * R + R := add_le_add hle (hinit i)
        _ = M := by dsimp [M]; ring
    exact abs_le.mp habs
  have hequi : Equicontinuous (fun i ↦ ⇑(f i)) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    by_cases hR0 : R = 0
    · refine ⟨1, one_pos, fun y _ i ↦ ?_⟩
      have hd := w1p1D_morrey_holder_le hp (hw1p i) x.2 y.2
      have h0 : lpNormIcc a b p (du i) = 0 :=
        le_antisymm (hR0 ▸ hgrad i) (lpNormIcc_nonneg a b p (du i))
      rw [h0, mul_zero] at hd
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt hd hε
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      let δ : ℝ := (ε / (2 * R)) ^ (1 / (1 - 1 / p))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
      refine ⟨δ, hδ_pos, fun y hy i ↦ ?_⟩
      have hxy : |y.1 - x.1| < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hy
      have hd := w1p1D_morrey_holder_le hp (hw1p i) x.2 y.2
      have hpow : |y.1 - x.1| ^ (1 - 1 / p) ≤ ε / (2 * R) := by
        have h1 := Real.rpow_le_rpow (abs_nonneg _) hxy.le hα_pos.le
        have h2 : δ ^ (1 - 1 / p) = ε / (2 * R) := by
          dsimp only [δ]
          rw [← Real.rpow_mul (div_pos hε (by positivity)).le,
            one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        exact h1.trans_eq h2
      rw [Real.dist_eq, abs_sub_comm]
      calc |u i y.1 - u i x.1|
          ≤ |y.1 - x.1| ^ (1 - 1 / p) * lpNormIcc a b p (du i) := hd
        _ ≤ (ε / (2 * R)) * R := mul_le_mul hpow (hgrad i) (lpNormIcc_nonneg a b p (du i))
            (by positivity)
        _ = ε / 2 := by field_simp [hR_pos.ne']
        _ < ε := half_lt_self hε
  exact ContinuousMap.isCompact_closure_range_of_equicontinuous isCompact_Icc hequi hbound

end SobolevW1p1D

end OptimizationDynamics.PDE.Elliptic
