/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OptimizationDynamics.OptimalControl.SparsePDEControl
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance

/-! # Bang-bang and directional-sparsity elliptic PDE control

Builds directly on `OptimizationDynamics.OptimalControl.SparsePDEControl` (reusing `softThresh`,
`clampBox`, `sparseObj`, `sparseAdjoint`, `bang_bang_of_nonzero_adj`) to formalize the exact
Tröltzsch (2010, Ch. 2.8) / Casas (2012) / Wachsmuth (2013) bang-bang structural growth theory:

1. **Pointwise bang-bang, sparse bang-off-bang, and Lipschitz stability**:
   - `bb_pointwise_iff`: `β = 0, α = 0` variational inequality characterizes `u* = a` (`p > 0`)
     and `u* = b` (`p < 0`);
   - `bb_sparse_pointwise`: `β = 0, α > 0` gives exact bang-off-bang structure with dead zone
     `|p| < α ⇒ u* = 0` and global threshold `‖p‖_∞ ≤ α ⇒ u* ≡ 0`;
   - `bb_softThresh_lipschitz`: exact `β⁻¹`-Lipschitz stability of `p ↦ clampBox a b (β⁻¹ S_α(-p))`.
2. **Casas (2012) structural measure assumption & exact `L¹` growth condition**:
   - `casas_structural_growth_kappa1`: under `μ { x | |p x| ≤ ε } ≤ C ε`, proves the exact
     quadratic `L¹` growth inequality `(4 M C)⁻¹ (∫ |u - u*| dμ)² ≤ ∫ p (u - u*) dμ`;
   - `casas_structural_growth`: general `κ > 0` exponent `μ { x | |p x| ≤ ε } ≤ C ε^κ` gives
     exact `L¹` growth `(2 (2 M C)^{1/κ})⁻¹ ‖u - u*‖_{L¹}^{1 + 1/κ} ≤ ∫ p (u - u*) dμ`;
   - `casas_quadratic_tracking_growth`: upgrades the linear VI bound to the full quadratic tracking
     objective `J(u) - J(u*) = ∫ p (u - u*) dμ + ½ ‖S (u - u*)‖²`;
   - `casas_implies_ae_unique`: any competing optimal control agrees with `u*` a.e.
3. **Concrete 1D verification & singular-arc counterexample**:
   - `linear_adjoint_casas_measure`: `p(x) = x - 1/2` on `[0, 1]` satisfies
     `volume { x ∈ [0, 1] | |x - 1/2| ≤ ε } ≤ 2 ε` (`C = 2, κ = 1`);
   - `singular_arc_nonunique_counterexample`: when `p ≡ 0`, the interior control `(a + b) / 2`
     is optimal alongside both bang-bang endpoints `a` and `b`.

## References

* [evans2010]
* [brezis2011]
* [troltzsch2010]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open OptimizationDynamics.OptimalControl.Sparse

namespace OptimizationDynamics.OptimalControl.BangBangEllipticControl

section PointwiseAndLipschitz

/-- **Pointwise bang-bang characterization** (`α = 0, β = 0`):
for `a < b`, `uStar ∈ Icc a b`, and `p ≠ 0`, the variational inequality
`∀ v ∈ Icc a b, 0 ≤ p * (v - uStar)` holds iff `(0 < p → uStar = a) ∧ (p < 0 → uStar = b)`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem bb_pointwise_iff {a b p uStar : ℝ} (hab : a < b) (hu : uStar ∈ Icc a b) (hp : p ≠ 0) :
    (∀ v ∈ Icc a b, 0 ≤ p * (v - uStar)) ↔ (0 < p → uStar = a) ∧ (p < 0 → uStar = b) := by
  constructor
  · intro hvi
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · have := hvi a ⟨le_rfl, hab.le⟩
      exact le_antisymm (by nlinarith) hu.1
    · have := hvi b ⟨hab.le, le_rfl⟩
      exact le_antisymm hu.2 (by nlinarith)
  · rintro ⟨ha, hb⟩ v hv
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · rw [hb hneg]; exact mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith [hv.2])
    · rw [ha hpos]; exact mul_nonneg hpos.le (by linarith [hv.1])

/-- **Pointwise sparse bang-off-bang optimality** (`β = 0, α > 0`):
for `a < 0 < b` and any global minimizer `uStar ∈ Icc a b` of `v ↦ p * v + α * |v|`,
we have `p > α ⇒ uStar = a`, `|p| < α ⇒ uStar = 0`, and `p < -α ⇒ uStar = b`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem bb_sparse_pointwise {a b α p uStar : ℝ}
    (ha : a < 0) (hb : 0 < b) (_hα : 0 < α) (hu : uStar ∈ Icc a b)
    (hmin : ∀ v ∈ Icc a b, p * uStar + α * |uStar| ≤ p * v + α * |v|) :
    (α < p → uStar = a) ∧ (|p| < α → uStar = 0) ∧ (p < -α → uStar = b) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h := hmin a ⟨le_rfl, (ha.trans hb).le⟩
    rw [abs_of_neg ha] at h
    have hlo : -uStar ≤ |uStar| := neg_le_abs uStar
    exact le_antisymm (by nlinarith) hu.1
  · have h := hmin 0 ⟨ha.le, hb.le⟩
    simp only [mul_zero, abs_zero, add_zero] at h
    have hpu : -(|p| * |uStar|) ≤ p * uStar := by
      have := neg_abs_le (p * uStar); rwa [abs_mul] at this
    by_contra hne
    have habs_pos : 0 < |uStar| := abs_pos.mpr hne
    nlinarith
  · have h := hmin b ⟨(ha.trans hb).le, le_rfl⟩
    rw [abs_of_pos hb] at h
    have hlo : uStar ≤ |uStar| := le_abs_self uStar
    exact le_antisymm hu.2 (by nlinarith)

/-- **Global sparse dead-zone threshold** (`β = 0, α ≥ 0`):
if `|p| ≤ α`, then `u* = 0` minimizes `v ↦ p * v + α * |v|` over every interval containing `0`. -/
theorem bb_sparse_dead_zone {α p v : ℝ} (h : |p| ≤ α) :
    0 ≤ p * v + α * |v| := by
  have h1 : -(|p| * |v|) ≤ p * v := by
    have := neg_abs_le (p * v); rwa [abs_mul] at this
  nlinarith [abs_nonneg v]

private lemma softThresh_lipschitz (α z₁ z₂ : ℝ) (hα : 0 ≤ α) :
    |softThresh α z₁ - softThresh α z₂| ≤ |z₁ - z₂| := by
  unfold softThresh
  rw [abs_le]
  rcases le_total z₁ z₂ with h | h
  · have := abs_of_nonneg (sub_nonneg.mpr h)
    rw [abs_sub_comm z₁ z₂, this]
    simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith
  · have := abs_of_nonneg (sub_nonneg.mpr h)
    rw [this]
    simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith

private lemma clampBox_lipschitz {a b : ℝ} (_hab : a ≤ b) (z₁ z₂ : ℝ) :
    |clampBox a b z₁ - clampBox a b z₂| ≤ |z₁ - z₂| := by
  unfold clampBox
  have h1 : ∀ u v : ℝ, |min b u - min b v| ≤ |u - v| := fun u v ↦ by
    rw [abs_le]
    rcases le_total u v with h | h
    · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [min_def]; split_ifs <;> constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [min_def]; split_ifs <;> constructor <;> linarith
  have h2 : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := fun u v ↦ by
    rw [abs_le]
    rcases le_total u v with h | h
    · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [max_def]; split_ifs <;> constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [max_def]; split_ifs <;> constructor <;> linarith
  exact (h2 _ _).trans (h1 _ _)

/-- **Exact `β⁻¹`-Lipschitz stability** of the regularized sparse optimal control operator
`p ↦ clampBox a b (β⁻¹ * softThresh α (-p))` (reusing `SparsePDEControl.softThresh` and
`clampBox`).
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem bb_softThresh_lipschitz {a b α β : ℝ} (hab : a ≤ b) (hα : 0 ≤ α) (hβ : 0 < β)
    (p₁ p₂ : ℝ) :
    |clampBox a b (β⁻¹ * softThresh α (-p₁)) - clampBox a b (β⁻¹ * softThresh α (-p₂))| ≤
      β⁻¹ * |p₁ - p₂| := by
  calc |clampBox a b (β⁻¹ * softThresh α (-p₁)) - clampBox a b (β⁻¹ * softThresh α (-p₂))|
      ≤ |β⁻¹ * softThresh α (-p₁) - β⁻¹ * softThresh α (-p₂)| := clampBox_lipschitz hab _ _
    _ = β⁻¹ * |softThresh α (-p₁) - softThresh α (-p₂)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hβ)]
    _ ≤ β⁻¹ * |(-p₁) - (-p₂)| :=
          mul_le_mul_of_nonneg_left (softThresh_lipschitz α (-p₁) (-p₂) hα) (inv_nonneg.mpr hβ.le)
    _ = β⁻¹ * |p₁ - p₂| := by rw [show (-p₁) - (-p₂) = -(p₁ - p₂) by ring, abs_neg]

end PointwiseAndLipschitz

section CasasStructuralGrowth

/-- **Casas (2012) general-`κ` structural `L¹` growth condition** for bang-bang control:
on any measure space `(X, μ)`, if `u*, u ∈ [a, b]` (`M := b - a > 0`), `p (u - u*) = |p| |u - u*|`
pointwise (bang-bang optimality), and `μ { x | |p x| ≤ ε } ≤ C ε^κ` (`C, κ > 0`), then:
`(2 * (2 * M * C) ^ (1 / κ))⁻¹ * (∫ |u - u*| dμ) ^ (1 + 1 / κ) ≤ ∫ p (u - u*) dμ`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem casas_structural_growth {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b C κ : ℝ} (hab : a < b) (hC : 0 < C) (hκ : 0 < κ)
    {p u uStar : X → ℝ}
    (hp_m : Measurable p)
    (hu_bd : ∀ x, u x ∈ Icc a b) (huStar_bd : ∀ x, uStar x ∈ Icc a b)
    (hbb : ∀ x, p x * (u x - uStar x) = |p x| * |u x - uStar x|)
    (hint_diff : Integrable (fun x ↦ |u x - uStar x|) μ)
    (hint_prod : Integrable (fun x ↦ p x * (u x - uStar x)) μ)
    (hmeas : ∀ ε : ℝ, 0 < ε → (μ { x | |p x| ≤ ε }).toReal ≤ C * ε ^ κ)
    (hfin : ∀ ε : ℝ, 0 < ε → μ { x | |p x| ≤ ε } ≠ ⊤) :
    let M : ℝ := b - a
    let L1 : ℝ := ∫ x, |u x - uStar x| ∂μ
    (2 * (2 * M * C) ^ (1 / κ))⁻¹ * L1 ^ (1 + 1 / κ) ≤ ∫ x, p x * (u x - uStar x) ∂μ := by
  intro M L1
  have hM : 0 < M := sub_pos.mpr hab
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ ↦ abs_nonneg _
  have hprod_nn : 0 ≤ ∫ x, p x * (u x - uStar x) ∂μ :=
    integral_nonneg fun x ↦ by rw [hbb x]; positivity
  by_cases hzero : L1 = 0
  · rw [hzero, Real.zero_rpow (by positivity : 1 + 1 / κ ≠ 0), mul_zero]
    exact hprod_nn
  have hL1_pos : 0 < L1 := lt_of_le_of_ne hL1_nn (Ne.symm hzero)
  let ε : ℝ := (L1 / (2 * M * C)) ^ (1 / κ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεκ : ε ^ κ = L1 / (2 * M * C) := by
    dsimp only [ε]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ.ne', Real.rpow_one]
  let S : Set X := { x | |p x| ≤ ε }
  have hS_m : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp hp_m) measurable_const
  -- Split `L1 = ∫_S |u - u*| + ∫_{Sᶜ} |u - u*|`.
  have hsplit : L1 = (∫ x in S, |u x - uStar x| ∂μ) + (∫ x in Sᶜ, |u x - uStar x| ∂μ) :=
    (integral_add_compl hS_m hint_diff).symm
  have hsmall : ∫ x in S, |u x - uStar x| ∂μ ≤ L1 / 2 := by
    have hpt : ∀ x, |u x - uStar x| ≤ M := fun x ↦ by
      rw [abs_le]
      exact ⟨by linarith [(hu_bd x).1, (huStar_bd x).2],
             by linarith [(hu_bd x).2, (huStar_bd x).1]⟩
    calc ∫ x in S, |u x - uStar x| ∂μ
        ≤ ∫ _x in S, M ∂μ :=
          setIntegral_mono_on hint_diff.integrableOn
            (integrableOn_const (hfin ε hε_pos)) hS_m (fun x _ ↦ hpt x)
      _ = (μ S).toReal * M := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (C * ε ^ κ) * M := mul_le_mul_of_nonneg_right (hmeas ε hε_pos) hM.le
      _ = L1 / 2 := by rw [hεκ]; field_simp [hM.ne', hC.ne']
  have hbig : ε * ∫ x in Sᶜ, |u x - uStar x| ∂μ ≤ ∫ x, p x * (u x - uStar x) ∂μ := by
    have h1 : ε * ∫ x in Sᶜ, |u x - uStar x| ∂μ = ∫ x in Sᶜ, ε * |u x - uStar x| ∂μ :=
      (integral_const_mul ε _).symm
    have h2 : ∫ x in Sᶜ, ε * |u x - uStar x| ∂μ ≤ ∫ x in Sᶜ, p x * (u x - uStar x) ∂μ :=
      setIntegral_mono_on (hint_diff.const_mul ε).integrableOn hint_prod.integrableOn hS_m.compl
        fun x hx ↦ by
          have hgt : ε < |p x| := lt_of_not_ge hx
          rw [hbb x]
          exact mul_le_mul_of_nonneg_right hgt.le (abs_nonneg _)
    have h3 : ∫ x in Sᶜ, p x * (u x - uStar x) ∂μ ≤ ∫ x, p x * (u x - uStar x) ∂μ :=
      setIntegral_le_integral hint_prod (Eventually.of_forall fun x ↦ by
        change 0 ≤ p x * (u x - uStar x); rw [hbb x]; positivity)
    linarith
  have hhalf : ε * (L1 / 2) ≤ ∫ x, p x * (u x - uStar x) ∂μ := by
    have hcomp_ge : L1 / 2 ≤ ∫ x in Sᶜ, |u x - uStar x| ∂μ := by linarith
    exact (mul_le_mul_of_nonneg_left hcomp_ge hε_pos.le).trans hbig
  refine le_trans ?_ hhalf
  have hpow : L1 ^ (1 + 1 / κ) = L1 * L1 ^ (1 / κ) := by
    rw [Real.rpow_add hL1_pos, Real.rpow_one]
  have hε_eq : ε = L1 ^ (1 / κ) / (2 * M * C) ^ (1 / κ) := by
    dsimp only [ε]; exact Real.div_rpow hL1_pos.le (by positivity) _
  rw [hpow, hε_eq]
  ring_nf
  exact le_rfl

/-- **Sharp `κ = 1` quadratic `L¹` growth corollary** (Casas 2012):
`(4 (b - a) C)⁻¹ (∫ |u - u*| dμ)² ≤ ∫ p (u - u*) dμ`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem casas_structural_growth_kappa1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b C : ℝ} (hab : a < b) (hC : 0 < C)
    {p u uStar : X → ℝ}
    (hp_m : Measurable p)
    (hu_bd : ∀ x, u x ∈ Icc a b) (huStar_bd : ∀ x, uStar x ∈ Icc a b)
    (hbb : ∀ x, p x * (u x - uStar x) = |p x| * |u x - uStar x|)
    (hint_diff : Integrable (fun x ↦ |u x - uStar x|) μ)
    (hint_prod : Integrable (fun x ↦ p x * (u x - uStar x)) μ)
    (hmeas : ∀ ε : ℝ, 0 < ε → (μ { x | |p x| ≤ ε }).toReal ≤ C * ε)
    (hfin : ∀ ε : ℝ, 0 < ε → μ { x | |p x| ≤ ε } ≠ ⊤) :
    (4 * (b - a) * C)⁻¹ * (∫ x, |u x - uStar x| ∂μ) ^ 2 ≤ ∫ x, p x * (u x - uStar x) ∂μ := by
  have h := casas_structural_growth (κ := 1) hab hC zero_lt_one hp_m hu_bd huStar_bd hbb
    hint_diff hint_prod (fun ε hε ↦ by simpa only [Real.rpow_one] using hmeas ε hε) hfin
  dsimp only at h
  rw [div_one, Real.rpow_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hcoef : (2 * (2 * (b - a) * C))⁻¹ = (4 * (b - a) * C)⁻¹ := by congr 1; ring
  rwa [hcoef] at h

/-- **Uniqueness corollary**: under Casas's structural assumption, any feasible control `u` with
`∫ p (u - u*) dμ ≤ 0` agrees with `u*` almost everywhere! -/
theorem casas_implies_ae_unique {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b C κ : ℝ} (hab : a < b) (hC : 0 < C) (hκ : 0 < κ)
    {p u uStar : X → ℝ}
    (hp_m : Measurable p)
    (hu_bd : ∀ x, u x ∈ Icc a b) (huStar_bd : ∀ x, uStar x ∈ Icc a b)
    (hbb : ∀ x, p x * (u x - uStar x) = |p x| * |u x - uStar x|)
    (hint_diff : Integrable (fun x ↦ |u x - uStar x|) μ)
    (hint_prod : Integrable (fun x ↦ p x * (u x - uStar x)) μ)
    (hmeas : ∀ ε : ℝ, 0 < ε → (μ { x | |p x| ≤ ε }).toReal ≤ C * ε ^ κ)
    (hfin : ∀ ε : ℝ, 0 < ε → μ { x | |p x| ≤ ε } ≠ ⊤)
    (hopt : ∫ x, p x * (u x - uStar x) ∂μ ≤ 0) :
    u =ᵐ[μ] uStar := by
  have h := casas_structural_growth hab hC hκ hp_m hu_bd huStar_bd hbb hint_diff hint_prod
    hmeas hfin
  dsimp only at h
  have hL1_nn : 0 ≤ ∫ x, |u x - uStar x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hM : 0 < b - a := sub_pos.mpr hab
  have hcoef : 0 < (2 * (2 * (b - a) * C) ^ (1 / κ))⁻¹ := by positivity
  have hpow_le : (∫ x, |u x - uStar x| ∂μ) ^ (1 + 1 / κ) ≤ 0 := by nlinarith
  have hL1_eq : ∫ x, |u x - uStar x| ∂μ = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x, |u x - uStar x| ∂μ := lt_of_le_of_ne hL1_nn (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (1 + 1 / κ)).not_ge hpow_le
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_diff).mp hL1_eq
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

end CasasStructuralGrowth

section ConcreteExampleAndCounterexample

/-- **Concrete 1D verification of Casas's structural assumption (`κ = 1, C = 2`)**:
for `p(x) = x - 1/2` on `[0, 1]`, the Lebesgue measure of `{ x ∈ [0, 1] | |x - 1/2| ≤ ε }`
is at most `2 ε` for every `ε > 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 5" (relation := adapted)]
theorem linear_adjoint_casas_measure {ε : ℝ} (hε : 0 < ε) :
    (volume { x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ |x - 1 / 2| ≤ ε }).toReal ≤ 2 * ε := by
  have hsub : { x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ |x - 1 / 2| ≤ ε } ⊆
      Icc (1 / 2 - ε) (1 / 2 + ε) := fun x ⟨_, hx⟩ ↦ by
    have := abs_le.mp hx; exact ⟨by linarith, by linarith⟩
  have hle : volume { x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ |x - 1 / 2| ≤ ε } ≤
      volume (Icc (1 / 2 - ε) (1 / 2 + ε)) := measure_mono hsub
  have hfin : volume (Icc (1 / 2 - ε) (1 / 2 + ε)) ≠ ⊤ := by simp [Real.volume_Icc]
  calc (volume { x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ |x - 1 / 2| ≤ ε }).toReal
      ≤ (volume (Icc (1 / 2 - ε) (1 / 2 + ε))).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = 2 * ε := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

/-- **Singular-arc counterexample — non-uniqueness and non-bang-bang optimality**:
when the adjoint vanishes identically (`p = 0`), for `a < b`, the strictly interior control
`(a + b) / 2` achieves the exact same optimal linear cost `0` as both endpoints `a` and `b`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem singular_arc_nonunique_counterexample {a b : ℝ} (hab : a < b) :
    let uMid : ℝ := (a + b) / 2
    uMid ∈ Ioo a b ∧
    (0 : ℝ) * uMid = (0 : ℝ) * a ∧
    (0 : ℝ) * uMid = (0 : ℝ) * b ∧
    uMid ≠ a ∧ uMid ≠ b := by
  intro uMid
  exact ⟨⟨by dsimp only [uMid]; linarith, by dsimp only [uMid]; linarith⟩,
    by ring, by ring, by dsimp only [uMid]; linarith, by dsimp only [uMid]; linarith⟩

end ConcreteExampleAndCounterexample

section EllipticTrackingGrowth

open scoped ENNReal InnerProductSpace

/-- **Casas (2012) general-`κ` `L¹` + tracking-error growth for elliptic PDE box control**
(wired directly to `SparsePDEControl.sparseObj`, `sparseAdjoint`, and `boxAdmissible` — **zero**
assumed `hbb`, `hint_diff`, `hint_prod`, or `hfin`!):
for any finite measure space `(X, μ)`, any Hilbert space `Y`, any bounded linear control-to-state
operator `S : Lp ℝ 2 μ →L[ℝ] Y`, any target `yd : Y`, and any global minimizer
`uStar ∈ boxAdmissible a b` of `sparseObj S yd 0 0` whose adjoint `p = sparseAdjoint S yd uStar`
satisfies the structural measure bound `μ { x | |p x| ≤ ε } ≤ C ε^κ`:
`(2 * (2 * (b - a) * C) ^ (1 / κ))⁻¹ * (∫ |u - u*| dμ) ^ (1 + 1 / κ) + ½ ‖S (u - u*)‖² ≤
  J(u) - J(u*)`, and `u*` is the **unique** global minimizer in `Lp ℝ 2 μ`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem casas_elliptic_tracking_growth {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y)
    {a b C κ : ℝ} (hab : a < b) (hC : 0 < C) (hκ : 0 < κ)
    {uStar : Lp ℝ 2 μ} (huStar : uStar ∈ boxAdmissible a b)
    (hmin : ∀ v ∈ boxAdmissible a b, sparseObj S yd 0 0 uStar ≤ sparseObj S yd 0 0 v)
    (hmeas : ∀ ε : ℝ, 0 < ε →
      (μ { x | |(sparseAdjoint S yd uStar) x| ≤ ε }).toReal ≤ C * ε ^ κ) :
    let M : ℝ := b - a
    (∀ u ∈ boxAdmissible a b,
      (2 * (2 * M * C) ^ (1 / κ))⁻¹ * (∫ x, |u x - uStar x| ∂μ) ^ (1 + 1 / κ) +
        (1 / 2 : ℝ) * ‖S (u - uStar)‖ ^ 2 ≤
        sparseObj S yd 0 0 u - sparseObj S yd 0 0 uStar) ∧
    (∀ u ∈ boxAdmissible a b, sparseObj S yd 0 0 u ≤ sparseObj S yd 0 0 uStar → u = uStar) := by
  intro M
  let p := sparseAdjoint S yd uStar
  have hvi : ∀ v ∈ boxAdmissible a b, 0 ≤ inner ℝ p (v - uStar) := fun v hv ↦ by
    by_contra hneg
    push Not at hneg
    set d : Lp ℝ 2 μ := v - uStar
    set L : ℝ := inner ℝ p d
    set Q : ℝ := ‖S d‖ ^ 2
    let t0 : ℝ := min (1 / 2) ((-L) / (Q + 1))
    have ht_pos : 0 < t0 := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht_le1 : t0 ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let w : Lp ℝ 2 μ := uStar + t0 • d
    have hw_adm : w ∈ boxAdmissible a b := by
      change ∀ᵐ x ∂μ, w x ∈ Icc a b
      filter_upwards [Lp.coeFn_add uStar (t0 • d), Lp.coeFn_smul t0 d,
        Lp.coeFn_sub v uStar, huStar, hv] with x ha hs hsub hxs hxv
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply]
      exact ⟨by nlinarith [hxs.1, hxv.1], by nlinarith [hxs.2, hxv.2]⟩
    have hw_sub : w - uStar = t0 • d := by simp [w]
    have hexp := sparseObj_exact_expansion S yd 0 0 uStar w
    rw [hw_sub, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
      real_inner_smul_right] at hexp
    have hge : 0 ≤ sparseObj S yd 0 0 w - sparseObj S yd 0 0 uStar := sub_nonneg.mpr (hmin w hw_adm)
    have hlt : t0 * L + (1 / 2 : ℝ) * (t0 ^ 2 * Q) < 0 := by
      have ht_bd : t0 * (Q + 1) ≤ -L := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith [ht_pos, sq_nonneg ‖S d‖]
    have : 0 ≤ t0 * L + (1 / 2 : ℝ) * (t0 ^ 2 * Q) := by
      simpa [p, L, Q] using hge.trans_eq hexp
    linarith
  -- `p` vanishes only on a `μ`-null set by letting `ε → 0⁺` in `hmeas`.
  have hp_nz : ∀ᵐ x ∂μ, p x ≠ 0 := by
    have hzero_set : μ { x | p x = 0 } = 0 := by
      have hle : ∀ n : ℕ, (μ { x | p x = 0 }).toReal ≤ C * (1 / ((n : ℝ) + 1)) ^ κ := fun n ↦ by
        have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hsub : { x | p x = 0 } ⊆ { x | |p x| ≤ 1 / ((n : ℝ) + 1) } := fun x hx ↦ by
          change |p x| ≤ 1 / ((n : ℝ) + 1)
          have hpx : p x = 0 := hx
          rw [hpx, abs_zero]; exact hε.le
        exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans (hmeas _ hε)
      have ht : Tendsto (fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1)) ^ κ) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ κ) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.zero_rpow hκ.ne'] using
            ((Real.continuous_rpow_const hκ.le).tendsto 0).comp h1
        simpa using h2.const_mul C
      have htr : (μ { x | p x = 0 }).toReal = 0 :=
        le_antisymm (ge_of_tendsto ht (Eventually.of_forall hle)) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right (measure_ne_top μ _)
    exact measure_mono_null (fun x hx ↦ not_not.mp hx) hzero_set
  -- Derive pointwise a.e. bang-bang sign identity `p x * (u x - uStar x) = |p x| * |u x - uStar x|`
  -- directly from the global VI (no assumed `hbb`!).
  have hbb_ae : ∀ u ∈ boxAdmissible a b,
      ∀ᵐ x ∂μ, p x * (u x - uStar x) = |p x| * |u x - uStar x| := fun u hu ↦ by
    have hpos_ae : ∀ᵐ x ∂μ, 0 < p x → uStar x = a := by
      let E : Set X := { x | 0 < p x ∧ a < uStar x }
      have hEm : MeasurableSet E :=
        (measurableSet_lt measurable_const (Lp.stronglyMeasurable p).measurable).inter
          (measurableSet_lt measurable_const (Lp.stronglyMeasurable uStar).measurable)
      let vfn : X → ℝ := fun x ↦ if x ∈ E then a else uStar x
      have hv_m : MemLp vfn 2 μ := by
        refine MemLp.of_bound
          ((measurable_const.ite hEm (Lp.stronglyMeasurable uStar).measurable).aestronglyMeasurable)
          (max |a| |b|) ?_
        filter_upwards [huStar] with x hx
        dsimp only [vfn]; split_ifs
        · rw [Real.norm_eq_abs]; exact le_max_left _ _
        · rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
            by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
      let v : Lp ℝ 2 μ := hv_m.toLp vfn
      have hv_adm : v ∈ boxAdmissible a b := by
        change ∀ᵐ x ∂μ, v x ∈ Icc a b
        filter_upwards [MemLp.coeFn_toLp hv_m, huStar] with x hx hxs
        rw [hx]; dsimp only [vfn]
        split_ifs
        · exact ⟨le_rfl, hab.le⟩
        · exact hxs
      have hvi_v := hvi v hv_adm
      have heq_int : inner ℝ p (v - uStar) =
          ∫ x in E, -(p x * (uStar x - a)) ∂μ := by
        rw [L2.inner_def, ← integral_indicator hEm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub v uStar, MemLp.coeFn_toLp hv_m] with x hsub hvx
        change ⟪p x, (v - uStar) x⟫_ℝ = E.indicator (fun x ↦ -(p x * (uStar x - a))) x
        rw [hsub, Pi.sub_apply, hvx, RCLike.inner_apply, conj_trivial]
        dsimp only [vfn]
        by_cases hx : x ∈ E
        · simp [hx]; ring
        · simp [hx]
      rw [heq_int] at hvi_v
      have hnonneg_E : ∫ x in E, p x * (uStar x - a) ∂μ ≤ 0 := by
        have := integral_neg (μ := μ.restrict E) (fun x ↦ p x * (uStar x - a))
        linarith
      have hint_E : IntegrableOn (fun x ↦ p x * (uStar x - a)) E μ := by
        have hi_p : Integrable p μ := (Lp.memLp p).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hi_pu : Integrable (fun x ↦ p x * (uStar x - a)) μ :=
          (hi_p.norm.const_mul (b - a)).mono'
            ((Lp.stronglyMeasurable p).measurable.mul
              ((Lp.stronglyMeasurable uStar).measurable.sub measurable_const)).aestronglyMeasurable
            (by filter_upwards [huStar] with x hx
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (abs_le.mpr ⟨by linarith [hx.1, hx.2, hab], by linarith [hx.1, hx.2, hab]⟩)
                  (abs_nonneg _))
        exact hi_pu.integrableOn
      have hzero_E : ∫ x in E, p x * (uStar x - a) ∂μ = 0 :=
        le_antisymm hnonneg_E (setIntegral_nonneg hEm fun x hx ↦
          mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
      have hae_E := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hEm] with x hx
            exact mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) hint_E).mp hzero_E
      have hnull_E : μ E = 0 := by
        have hsub_E : ∀ᵐ x ∂(μ.restrict E), False := by
          filter_upwards [hae_E, ae_restrict_mem hEm] with x hx hxE
          exact (mul_pos hxE.1 (sub_pos.mpr hxE.2)).ne' hx
        rw [ae_iff] at hsub_E
        simpa [Measure.restrict_apply MeasurableSet.univ] using hsub_E
      have hnotE : ∀ᵐ x ∂μ, x ∉ E := by rw [ae_iff]; simpa using hnull_E
      filter_upwards [hnotE, huStar] with x hx hxs
      intro hp_pos
      exact le_antisymm (le_of_not_gt fun hgt ↦ hx ⟨hp_pos, hgt⟩) hxs.1
    have hneg_ae : ∀ᵐ x ∂μ, p x < 0 → uStar x = b := by
      let E : Set X := { x | p x < 0 ∧ uStar x < b }
      have hEm : MeasurableSet E :=
        (measurableSet_lt (Lp.stronglyMeasurable p).measurable measurable_const).inter
          (measurableSet_lt (Lp.stronglyMeasurable uStar).measurable measurable_const)
      let vfn : X → ℝ := fun x ↦ if x ∈ E then b else uStar x
      have hv_m : MemLp vfn 2 μ := by
        refine MemLp.of_bound
          ((measurable_const.ite hEm (Lp.stronglyMeasurable uStar).measurable).aestronglyMeasurable)
          (max |a| |b|) ?_
        filter_upwards [huStar] with x hx
        dsimp only [vfn]; split_ifs
        · rw [Real.norm_eq_abs]; exact le_max_right _ _
        · rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
            by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
      let v : Lp ℝ 2 μ := hv_m.toLp vfn
      have hv_adm : v ∈ boxAdmissible a b := by
        change ∀ᵐ x ∂μ, v x ∈ Icc a b
        filter_upwards [MemLp.coeFn_toLp hv_m, huStar] with x hx hxs
        rw [hx]; dsimp only [vfn]
        split_ifs
        · exact ⟨hab.le, le_rfl⟩
        · exact hxs
      have hvi_v := hvi v hv_adm
      have heq_int : inner ℝ p (v - uStar) =
          ∫ x in E, -((-p x) * (b - uStar x)) ∂μ := by
        rw [L2.inner_def, ← integral_indicator hEm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub v uStar, MemLp.coeFn_toLp hv_m] with x hsub hvx
        change ⟪p x, (v - uStar) x⟫_ℝ = E.indicator (fun x ↦ -((-p x) * (b - uStar x))) x
        rw [hsub, Pi.sub_apply, hvx, RCLike.inner_apply, conj_trivial]
        dsimp only [vfn]
        by_cases hx : x ∈ E
        · simp [hx]; ring
        · simp [hx]
      rw [heq_int] at hvi_v
      have hnonneg_E : ∫ x in E, (-p x) * (b - uStar x) ∂μ ≤ 0 := by
        have := integral_neg (μ := μ.restrict E) (fun x ↦ (-p x) * (b - uStar x))
        linarith
      have hint_E : IntegrableOn (fun x ↦ (-p x) * (b - uStar x)) E μ := by
        have hi_p : Integrable p μ := (Lp.memLp p).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hi_pu : Integrable (fun x ↦ (-p x) * (b - uStar x)) μ :=
          (hi_p.norm.const_mul (b - a)).mono'
            (((Lp.stronglyMeasurable p).measurable.neg).mul
              (measurable_const.sub (Lp.stronglyMeasurable uStar).measurable)).aestronglyMeasurable
            (by filter_upwards [huStar] with x hx
                rw [norm_mul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (abs_le.mpr ⟨by linarith [hx.1, hx.2, hab], by linarith [hx.1, hx.2, hab]⟩)
                  (abs_nonneg _))
        exact hi_pu.integrableOn
      have hzero_E : ∫ x in E, (-p x) * (b - uStar x) ∂μ = 0 :=
        le_antisymm hnonneg_E (setIntegral_nonneg hEm fun x hx ↦
          mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr hx.2.le))
      have hae_E := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hEm] with x hx
            exact mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr hx.2.le)) hint_E).mp hzero_E
      have hnull_E : μ E = 0 := by
        have hsub_E : ∀ᵐ x ∂(μ.restrict E), False := by
          filter_upwards [hae_E, ae_restrict_mem hEm] with x hx hxE
          exact (mul_pos (by linarith [hxE.1]) (sub_pos.mpr hxE.2)).ne' hx
        rw [ae_iff] at hsub_E
        simpa [Measure.restrict_apply MeasurableSet.univ] using hsub_E
      have hnotE : ∀ᵐ x ∂μ, x ∉ E := by rw [ae_iff]; simpa using hnull_E
      filter_upwards [hnotE, huStar] with x hx hxs
      intro hp_neg
      exact le_antisymm hxs.2 (le_of_not_gt fun hlt ↦ hx ⟨hp_neg, hlt⟩)
    filter_upwards [hp_nz, hpos_ae, hneg_ae, hu, huStar] with x hnz hpos hneg hux hxs
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · rw [hneg hlt, abs_of_neg hlt, abs_of_nonpos (by linarith [hux.2])]; ring
    · rw [hpos hgt, abs_of_pos hgt, abs_of_nonneg (by linarith [hux.1])]
  have hgrowth : ∀ u ∈ boxAdmissible a b,
      (2 * (2 * M * C) ^ (1 / κ))⁻¹ * (∫ x, |u x - uStar x| ∂μ) ^ (1 + 1 / κ) +
        (1 / 2 : ℝ) * ‖S (u - uStar)‖ ^ 2 ≤
        sparseObj S yd 0 0 u - sparseObj S yd 0 0 uStar := fun u hu ↦ by
    have hexp := sparseObj_exact_expansion S yd 0 0 uStar u
    have hbb := hbb_ae u hu
    -- Apply `casas_structural_growth` via `ae`-adjusted representatives `u'`, `uStar'`.
    have hL1_le : (2 * (2 * M * C) ^ (1 / κ))⁻¹ * (∫ x, |u x - uStar x| ∂μ) ^ (1 + 1 / κ) ≤
        inner ℝ p (u - uStar) := by
      have hinner_eq : inner ℝ p (u - uStar) = ∫ x, p x * (u x - uStar x) ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u uStar] with x hsub
        change ⟪p x, (u - uStar) x⟫_ℝ = _
        rw [hsub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
      rw [hinner_eq]
      let good : Set X :=
        { x | u x ∈ Icc a b ∧ uStar x ∈ Icc a b ∧ p x * (u x - uStar x) = |p x| * |u x - uStar x| }
      have hgood_ae : ∀ᵐ x ∂μ, x ∈ good := by
        filter_upwards [hu, huStar, hbb] with x h1 h2 h3; exact ⟨h1, h2, h3⟩
      let u1 : X → ℝ := fun x ↦ if x ∈ good then u x else a
      let u2 : X → ℝ := fun x ↦ if x ∈ good then uStar x else a
      have hu1_bd : ∀ x, u1 x ∈ Icc a b := fun x ↦ by
        dsimp only [u1]; split_ifs with h
        · exact h.1
        · exact ⟨le_rfl, hab.le⟩
      have hu2_bd : ∀ x, u2 x ∈ Icc a b := fun x ↦ by
        dsimp only [u2]; split_ifs with h
        · exact h.2.1
        · exact ⟨le_rfl, hab.le⟩
      have hbb_all : ∀ x, p x * (u1 x - u2 x) = |p x| * |u1 x - u2 x| := fun x ↦ by
        dsimp only [u1, u2]; split_ifs with h
        · exact h.2.2
        · simp
      have hae1 : u1 =ᵐ[μ] u := by
        filter_upwards [hgood_ae] with x hx; dsimp only [u1]; exact ite_eq_left hx
      have hae2 : u2 =ᵐ[μ] uStar := by
        filter_upwards [hgood_ae] with x hx; dsimp only [u2]; exact ite_eq_left hx
      have hint_d : Integrable (fun x ↦ |u x - uStar x|) μ :=
        (((Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).sub
          ((Lp.memLp uStar).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm
      have hint_p : Integrable (fun x ↦ p x * (u x - uStar x)) μ :=
        ((Lp.memLp p).integrable_mul ((Lp.memLp u).sub (Lp.memLp uStar))).congr
          (Eventually.of_forall fun _ ↦ rfl)
      have hint_d' : Integrable (fun x ↦ |u1 x - u2 x|) μ :=
        hint_d.congr (by filter_upwards [hae1, hae2] with x h1 h2; rw [h1, h2])
      have hint_p' : Integrable (fun x ↦ p x * (u1 x - u2 x)) μ :=
        hint_p.congr (by filter_upwards [hae1, hae2] with x h1 h2; rw [h1, h2])
      have hcs := casas_structural_growth hab hC hκ (Lp.stronglyMeasurable p).measurable
        hu1_bd hu2_bd hbb_all hint_d' hint_p' hmeas (fun _ _ ↦ measure_ne_top μ _)
      dsimp only at hcs
      have heq1 : ∫ x, |u1 x - u2 x| ∂μ = ∫ x, |u x - uStar x| ∂μ :=
        integral_congr_ae (by filter_upwards [hae1, hae2] with x h1 h2; rw [h1, h2])
      have heq2 : ∫ x, p x * (u1 x - u2 x) ∂μ = ∫ x, p x * (u x - uStar x) ∂μ :=
        integral_congr_ae (by filter_upwards [hae1, hae2] with x h1 h2; rw [h1, h2])
      rwa [heq1, heq2] at hcs
    linarith [hexp, hL1_le]
  refine ⟨hgrowth, fun u hu hle ↦ ?_⟩
  have h1 := hgrowth u hu
  have hL1_nn : 0 ≤ ∫ x, |u x - uStar x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hM : 0 < M := sub_pos.mpr hab
  have hcoef : 0 < (2 * (2 * M * C) ^ (1 / κ))⁻¹ := by positivity
  have hpow_le : (∫ x, |u x - uStar x| ∂μ) ^ (1 + 1 / κ) ≤ 0 := by
    nlinarith [sq_nonneg ‖S (u - uStar)‖]
  have hL1_eq : ∫ x, |u x - uStar x| ∂μ = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x, |u x - uStar x| ∂μ := lt_of_le_of_ne hL1_nn (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (1 + 1 / κ)).not_ge hpow_le
  have hint_d : Integrable (fun x ↦ |u x - uStar x|) μ :=
    (((Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).sub
      ((Lp.memLp uStar).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_d).mp hL1_eq
  exact Lp.ext (by filter_upwards [hae] with x hx; exact sub_eq_zero.mp (abs_eq_zero.mp hx))

/-- **Sharp `κ = 1` elliptic PDE tracking growth corollary**:
`(4 (b - a) C)⁻¹ ‖u - u*‖_{L¹}² + ½ ‖S (u - u*)‖² ≤ J(u) - J(u*)` and uniqueness.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 2" (relation := adapted)]
theorem casas_elliptic_tracking_growth_kappa1 {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y)
    {a b C : ℝ} (hab : a < b) (hC : 0 < C)
    {uStar : Lp ℝ 2 μ} (huStar : uStar ∈ boxAdmissible a b)
    (hmin : ∀ v ∈ boxAdmissible a b, sparseObj S yd 0 0 uStar ≤ sparseObj S yd 0 0 v)
    (hmeas : ∀ ε : ℝ, 0 < ε →
      (μ { x | |(sparseAdjoint S yd uStar) x| ≤ ε }).toReal ≤ C * ε) :
    (∀ u ∈ boxAdmissible a b,
      (4 * (b - a) * C)⁻¹ * (∫ x, |u x - uStar x| ∂μ) ^ 2 +
        (1 / 2 : ℝ) * ‖S (u - uStar)‖ ^ 2 ≤
        sparseObj S yd 0 0 u - sparseObj S yd 0 0 uStar) ∧
    (∀ u ∈ boxAdmissible a b, sparseObj S yd 0 0 u ≤ sparseObj S yd 0 0 uStar → u = uStar) := by
  have ⟨hg, hu⟩ := casas_elliptic_tracking_growth S yd (κ := 1) hab hC zero_lt_one huStar hmin
    (fun ε hε ↦ by simpa only [Real.rpow_one] using hmeas ε hε)
  refine ⟨fun u hmem ↦ ?_, hu⟩
  have h := hg u hmem
  rw [div_one, Real.rpow_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hcoef : (2 * (2 * (b - a) * C))⁻¹ = (4 * (b - a) * C)⁻¹ := by congr 1; ring
  rwa [hcoef] at h

end EllipticTrackingGrowth

end OptimizationDynamics.OptimalControl.BangBangEllipticControl
