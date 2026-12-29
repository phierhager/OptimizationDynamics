/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Multidimensional Morrey Inequality and W^{1,p}(ℝ^d) ↪ C^{0, 1 - d/p}(ℝ^d) Embedding (p > d)

Formalizes the classical multidimensional Morrey inequality and `L^∞` Sobolev embedding on
`Fin d → ℝ` for **all dimensions `d ≥ 1` and all exponents `p > d`** (Evans §5.6.2, Theorem 4;
Brezis, Theorem 9.12), using axis-aligned cubes `Q(x₀, r) = ∏_i [x₀ i, x₀ i + r]` and the `ℓ¹`
gradient norm `gradL1 u w = ∑ i : Fin d, |fderiv ℝ u w (Pi.single i 1)|`:

1. **Exact pointwise-to-average cube oscillation bound (`morrey_pointwise_sub_avg_cube`)**:
   for any `C¹` function `u : (Fin d → ℝ) → ℝ`, `p > d`, `r > 0`, and `x ∈ Q(x₀, r)`:
   `|u x - r^(-d) ∫_Q u| ≤ (p / (p - d)) * r^(1 - d/p) * (∫_Q (gradL1 u)^p)^(1/p)`.
   Proved directly by 1D FTC along segments `t ↦ x + t • (z - x)`, Tonelli/Fubini swap, scaling
   Jacobian `t^d` into `Q_t ⊆ Q`, Hölder's inequality (`1/p + 1/q = 1`), and the exact 1D
   integral `∫_0^1 t^(-d/p) dt = p / (p - d)`.
2. **Global `d`-D Morrey Hölder inequality (`morrey_holder_le`)**:
   for all `x, y : Fin d → ℝ` and all `C¹` `u` with `(gradL1 u)^p ∈ L¹(ℝ^d)`:
   `|u x - u y| ≤ (2 * p / (p - d)) * ‖x - y‖^(1 - d/p) * (∫ (gradL1 u)^p)^(1/p)`.
3. **Global `d`-D `L^∞` Sobolev embedding (`morrey_linfty_le`)**:
   for all `x : Fin d → ℝ` and all `C¹` `u` with `|u|^p, (gradL1 u)^p ∈ L¹(ℝ^d)`:
   `|u x| ≤ (∫ |u|^p)^(1/p) + (p / (p - d)) * (∫ (gradL1 u)^p)^(1/p)`.

Background references: [evans2010] and [brezis2011].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace OptimizationDynamics.PDE.Elliptic.MorreySobolev

/-- The axis-aligned closed cube `Q(x₀, r) = ∏_i [x₀ i, x₀ i + r]` in `Fin d → ℝ`. -/
def cube {d : ℕ} (x₀ : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  Set.pi univ fun i : Fin d ↦ Icc (x₀ i) (x₀ i + r)

/-- The `ℓ¹` norm of the Fréchet gradient `∑_i |∂_i u(w)|` on `Fin d → ℝ`. -/
def gradL1 {d : ℕ} (u : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |fderiv ℝ u w (Pi.single i 1)|

/-- The cube average `avg_Q u := (r ^ d)⁻¹ * ∫ z in Q(x₀, r), u z`. -/
def cubeAvg {d : ℕ} (x₀ : Fin d → ℝ) (r : ℝ) (u : (Fin d → ℝ) → ℝ) : ℝ :=
  (r ^ d)⁻¹ * ∫ z in cube x₀ r, u z

lemma cube_isCompact {d : ℕ} (x₀ : Fin d → ℝ) (r : ℝ) : IsCompact (cube x₀ r) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma cube_measurableSet {d : ℕ} (x₀ : Fin d → ℝ) (r : ℝ) : MeasurableSet (cube x₀ r) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma cube_convex {d : ℕ} (x₀ : Fin d → ℝ) (r : ℝ) : Convex ℝ (cube x₀ r) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

lemma volume_cube {d : ℕ} (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (cube x₀ r) = ENNReal.ofReal (r ^ d) := by
  unfold cube
  have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    rfl
  rw [hpi, Measure.pi_pi]
  have hterm : ∀ i : Fin d, volume (Icc (x₀ i) (x₀ i + r)) = ENNReal.ofReal r := fun i ↦ by
    rw [Real.volume_Icc]; congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hr]

lemma volume_cube_toReal {d : ℕ} (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (cube x₀ r)).toReal = r ^ d := by
  rw [volume_cube x₀ hr, ENNReal.toReal_ofReal (pow_nonneg hr d)]

lemma norm_sub_le_of_mem_cube {d : ℕ} {x₀ x z : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cube x₀ r) (hz : z ∈ cube x₀ r) : ‖z - x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  have hxi := hx i (mem_univ i)
  have hzi := hz i (mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hxi.2, hzi.1], by linarith [hxi.1, hzi.2]⟩

lemma gradL1_nonneg {d : ℕ} (u : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) : 0 ≤ gradL1 u w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma abs_fderiv_le_gradL1_mul_norm {d : ℕ} (u : (Fin d → ℝ) → ℝ) (w h : Fin d → ℝ) :
    |fderiv ℝ u w h| ≤ gradL1 u w * ‖h‖ := by
  have hdecomp : h = ∑ i : Fin d, h i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp, map_sum]
  calc |∑ i : Fin d, fderiv ℝ u w (h i • Pi.single i 1)|
      ≤ ∑ i : Fin d, |fderiv ℝ u w (h i • Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |h i| * |fderiv ℝ u w (Pi.single i 1)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ i : Fin d, ‖h‖ * |fderiv ℝ u w (Pi.single i 1)| :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h i) (abs_nonneg _)
    _ = gradL1 u w * ‖h‖ := by rw [← Finset.mul_sum]; unfold gradL1; ring

lemma continuous_gradL1 {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (gradL1 u) := by
  unfold gradL1
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by decide)
  exact continuous_finsetSum _ fun i _ ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp hfd).abs

/-- Exact 1D power integral `∫ t in Ioc 0 1, t ^ (-α) = (1 - α)⁻¹` for `α < 1`. -/
lemma integral_Ioc_rpow_neg {α : ℝ} (hα : α < 1) :
    ∫ t in Ioc (0 : ℝ) 1, t ^ (-α) = (1 - α)⁻¹ := by
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := -α) (Or.inl (by linarith))
  have h0 : (0 : ℝ) ^ (-α + 1) = 0 := Real.zero_rpow (by linarith)
  rw [h, Real.one_rpow, h0, sub_zero, show -α + 1 = 1 - α by ring, one_div]

/-- Exact Hölder bound on a finite-measure set `S`:
`∫ w in S, g w ≤ (volume S).toReal ^ (1 - 1 / p) * (∫ w in S, g w ^ p) ^ (1 / p)`
for `p > 1` and nonnegative `g`. -/
lemma setIntegral_le_holder_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {g : α → ℝ} {p : ℝ}
    (hp : 1 < p) (hS_fin : μ S ≠ ⊤)
    (hg_nn : ∀ w, 0 ≤ g w)
    (hg_int : IntegrableOn (fun w ↦ g w ^ p) S μ)
    (hg_m : AEStronglyMeasurable g (μ.restrict S)) :
    ∫ w in S, g w ∂μ ≤
      (μ S).toReal ^ (1 - p⁻¹) * (∫ w in S, g w ^ p ∂μ) ^ p⁻¹ := by
  have hp_pos : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by dsimp [q]; field_simp [(sub_pos.mpr hp).ne', hp_pos.ne']; ring⟩
  have hq_inv : q⁻¹ = 1 - p⁻¹ := by
    dsimp [q]; field_simp [(sub_pos.mpr hp).ne', hp_pos.ne']
  have hmem_g : MemLp g (ENNReal.ofReal p) (μ.restrict S) := by
    have hlt : ∫⁻ w in S, ‖g w‖ₑ ^ p ∂μ < ⊤ := by
      have heq : (fun w ↦ ‖g w‖ₑ ^ p) = fun w ↦ ‖g w ^ p‖ₑ := by
        funext w
        rw [Real.enorm_eq_ofReal (hg_nn w), Real.enorm_eq_ofReal (Real.rpow_nonneg (hg_nn w) p),
          ← ENNReal.ofReal_rpow_of_nonneg (hg_nn w) hp_pos.le]
      rw [heq]; exact hg_int.2
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
    · simp only [ENNReal.toReal_ofReal hp_pos.le]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
    · exact hg_m
  have : IsFiniteMeasure (μ.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hS_fin.lt_top⟩
  have hmem_1 : MemLp (fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal q) (μ.restrict S) :=
    memLp_const 1
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall hg_nn) (Eventually.of_forall fun _ ↦ zero_le_one) hmem_g hmem_1
  simp only [mul_one, one_div, Real.one_rpow, setIntegral_const, smul_eq_mul,
    Measure.real_def] at hhold
  rw [hq_inv] at hhold
  linarith [mul_comm ((∫ w in S, g w ^ p ∂μ) ^ p⁻¹) ((μ S).toReal ^ (1 - p⁻¹))]

/-- **Exact scaling Jacobian for `z ↦ x + t • (z - x)` on `Fin d → ℝ`**:
for any `t > 0`, measurable `S`, and nonnegative `g`,
`∫ z in S, g (x + t • (z - x)) = (t ^ d)⁻¹ * ∫ w in (fun z ↦ x + t • (z - x)) '' S, g w`. -/
lemma setIntegral_homothety {d : ℕ} (x : Fin d → ℝ) {t : ℝ} (ht : 0 < t)
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    {g : (Fin d → ℝ) → ℝ} (_hg_nn : ∀ w, 0 ≤ g w) :
    ∫ z in S, g (x + t • (z - x)) =
      (t ^ d)⁻¹ * ∫ w in (fun z ↦ x + t • (z - x)) '' S, g w := by
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦ x + t • (z - x)
  have hφ_eq : φ = fun z ↦ t • z + (x - t • x) := by
    funext z; ext i; dsimp [φ]; ring
  have hind : ∫ z in S, g (φ z) = ∫ z, (φ '' S).indicator g (φ z) := by
    rw [← integral_indicator hS]
    congr 1; funext z
    by_cases hz : z ∈ S
    · have hmem : φ z ∈ φ '' S := ⟨z, hz, rfl⟩
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hmem]
    · have hnot : φ z ∉ φ '' S := by
        rintro ⟨w, hw, heq⟩
        apply hz
        have h1 : t • (w - x) = t • (z - x) := add_left_cancel heq
        have h2 : w - x = z - x := smul_right_injective _ ht.ne' h1
        have h3 : w = z := sub_left_injective h2
        rwa [← h3]
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hnot]
  have hsmul := Measure.integral_comp_smul
    (μ := (volume : Measure (Fin d → ℝ)))
    (fun y : Fin d → ℝ ↦ (φ '' S).indicator g (y + (x - t • x))) t
  have htr : ∫ y : Fin d → ℝ, (φ '' S).indicator g (y + (x - t • x)) =
      ∫ w : Fin d → ℝ, (φ '' S).indicator g w :=
    MeasureTheory.integral_add_right_eq_self ((φ '' S).indicator g) (x - t • x)
  have hφ_meas : MeasurableSet (φ '' S) := by
    let e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
      { toFun := φ
        invFun := fun w ↦ x + t⁻¹ • (w - x)
        left_inv := fun z ↦ by dsimp [φ]; simp [inv_smul_smul₀ ht.ne']
        right_inv := fun w ↦ by dsimp [φ]; simp [smul_inv_smul₀ ht.ne']
        continuous_toFun := by dsimp [φ]; fun_prop
        continuous_invFun := by fun_prop }
    exact e.toMeasurableEquiv.measurableSet_image.mpr hS
  calc ∫ z in S, g (φ z)
      = ∫ z, (φ '' S).indicator g (t • z + (x - t • x)) := by rw [hind, hφ_eq]
    _ = |(t ^ Module.finrank ℝ (Fin d → ℝ))⁻¹| •
          ∫ y, (φ '' S).indicator g (y + (x - t • x)) := hsmul
    _ = (t ^ d)⁻¹ * ∫ w in φ '' S, g w := by
        rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos ht d)), smul_eq_mul, htr,
          integral_indicator hφ_meas]

/-- **Unconditional `d`-D Morrey pointwise-to-average cube oscillation bound**
(Evans §5.6.2, Theorem 4; cube version for ALL `d ≥ 1`, ALL `p > d`, and ALL `r > 0`):
`|u x - cubeAvg x₀ r u| ≤ (p / (p - d)) * r ^ (1 - d / p) * (∫ w in Q, (gradL1 u w) ^ p) ^ p⁻¹`!
-/
@[main_result, cite evans2010 "Section 5.6.2, Theorem 4 (Morrey's inequality)"
  (relation := adapted)]
theorem morrey_pointwise_sub_avg_cube {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    {x₀ x : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (hx : x ∈ cube x₀ r) :
    |u x - cubeAvg x₀ r u| ≤
      (p / (p - (d : ℝ))) * r ^ (1 - (d : ℝ) / p) *
        (∫ w in cube x₀ r, (gradL1 u w) ^ p) ^ p⁻¹ := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_gt1 : 1 < p := lt_of_le_of_lt hd_real hp
  have hp_pos : 0 < p := by linarith
  have hpd_pos : 0 < p - (d : ℝ) := sub_pos.mpr hp
  set Q : Set (Fin d → ℝ) := cube x₀ r
  have hQ_cpt : IsCompact Q := cube_isCompact x₀ r
  have hQ_meas : MeasurableSet Q := cube_measurableSet x₀ r
  have hQ_vol : volume Q = ENNReal.ofReal (r ^ d) := volume_cube x₀ hr.le
  have hQ_fin : volume Q ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
  have hG_cont : Continuous (gradL1 u) := continuous_gradL1 hu
  have hu_int : IntegrableOn u Q volume := hu.continuous.continuousOn.integrableOn_compact hQ_cpt
  have hGp_cont : Continuous (fun w ↦ (gradL1 u w) ^ p) :=
    hG_cont.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hGp_int : IntegrableOn (fun w ↦ (gradL1 u w) ^ p) Q volume :=
    hGp_cont.continuousOn.integrableOn_compact hQ_cpt
  -- Step 1: Express `u x - avg_Q u = (r^d)⁻¹ ∫_Q (u x - u z) dz`.
  have hdiff_avg : u x - cubeAvg x₀ r u = (r ^ d)⁻¹ * ∫ z in Q, (u x - u z) := by
    unfold cubeAvg
    rw [integral_sub (integrableOn_const (C := u x) (hs := hQ_fin)) hu_int, setIntegral_const,
      smul_eq_mul, Measure.real_def, volume_cube_toReal x₀ hr.le]
    field_simp [(pow_pos hr d).ne']
    rfl
  have hftc_pt : ∀ z ∈ Q,
      |u x - u z| ≤ r * ∫ t in Ioc (0 : ℝ) 1, gradL1 u (x + t • (z - x)) := fun z hz ↦ by
    let γ : ℝ → (Fin d → ℝ) := fun t ↦ x + t • (z - x)
    have hγ_d : ∀ t : ℝ, HasDerivAt γ (z - x) t := fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    have hc_d : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (z - x)) t := fun t _ ↦
      ((hu.differentiable (by decide) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_d t)
    have hc_i : IntervalIntegrable (fun t ↦ fderiv ℝ u (γ t) (z - x)) volume 0 1 :=
      ((ContinuousLinearMap.apply ℝ ℝ (z - x)).continuous.comp
        ((hu.continuous_fderiv (by decide)).comp (by dsimp [γ]; fun_prop))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hc_d hc_i
    have hgi : IntervalIntegrable (fun t ↦ gradL1 u (γ t)) volume 0 1 :=
      (hG_cont.comp (by dsimp [γ]; fun_prop)).intervalIntegrable 0 1
    calc |u x - u z| = |u (γ 1) - u (γ 0)| := by
          simp only [γ, one_smul, add_sub_cancel, zero_smul, add_zero, abs_sub_comm]
      _ = |∫ t in (0 : ℝ)..1, fderiv ℝ u (γ t) (z - x)| := by rw [hftc]; rfl
      _ ≤ ∫ t in (0 : ℝ)..1, |fderiv ℝ u (γ t) (z - x)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, gradL1 u (γ t) * r :=
          intervalIntegral.integral_mono_on zero_le_one hc_i.norm (hgi.mul_const r) fun t _ ↦
            (abs_fderiv_le_gradL1_mul_norm u (γ t) (z - x)).trans
              (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_cube hr.le hx hz)
                (gradL1_nonneg u (γ t)))
      _ = r * ∫ t in Ioc (0 : ℝ) 1, gradL1 u (γ t) := by
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), mul_comm]
  have hprod_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ gradL1 u (x + p.2 • (p.1 - x)))
      ((volume.restrict Q).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hc : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ gradL1 u (x + p.2 • (p.1 - x))) :=
      hG_cont.comp
        (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
    have hi := hc.continuousOn.integrableOn_compact
      (μ := (volume : Measure ((Fin d → ℝ) × ℝ)))
      (hQ_cpt.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    rw [Measure.prod_restrict]
    exact hi.mono_set (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hstep3 : ∫ z in Q, |u x - u z| ≤
      r * ∫ t in Ioc (0 : ℝ) 1, (∫ z in Q, gradL1 u (x + t • (z - x))) := by
    have hhi_int : IntegrableOn
        (fun z ↦ r * ∫ t in Ioc (0 : ℝ) 1, gradL1 u (x + t • (z - x))) Q volume :=
      (hprod_int.integral_prod_left).const_mul r
    calc ∫ z in Q, |u x - u z|
        ≤ ∫ z in Q, r * ∫ t in Ioc (0 : ℝ) 1, gradL1 u (x + t • (z - x)) :=
          setIntegral_mono_on
            ((integrableOn_const (C := u x) (hs := hQ_fin)).sub hu_int).norm hhi_int hQ_meas
            hftc_pt
      _ = r * ∫ z in Q, ∫ t in Ioc (0 : ℝ) 1, gradL1 u (x + t • (z - x)) :=
          integral_const_mul _ _
      _ = r * ∫ t in Ioc (0 : ℝ) 1, ∫ z in Q, gradL1 u (x + t • (z - x)) := by
          rw [MeasureTheory.integral_integral_swap hprod_int]
  set I_gp : ℝ := (∫ w in Q, (gradL1 u w) ^ p) ^ p⁻¹
  have hI_gp_nn : 0 ≤ I_gp := Real.rpow_nonneg
    (setIntegral_nonneg hQ_meas fun w _ ↦ Real.rpow_nonneg (gradL1_nonneg u w) p) p⁻¹
  have hinner_bd : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∫ z in Q, gradL1 u (x + t • (z - x)) ≤
        (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp) * t ^ (-((d : ℝ) / p)) := fun t ⟨ht_pos, ht_le1⟩ ↦ by
    let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦ x + t • (z - x)
    let Qt : Set (Fin d → ℝ) := φ '' Q
    have hQt_sub : Qt ⊆ Q := by
      rintro w ⟨z, hz, rfl⟩
      have heq : φ z = (1 - t) • x + t • z := by
        dsimp [φ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]; exact cube_convex x₀ r hx hz (by linarith) ht_pos.le (by ring)
    have hQt_vol : volume Qt = ENNReal.ofReal ((t * r) ^ d) := by
      let x₀t : Fin d → ℝ := fun i ↦ x i + t * (x₀ i - x i)
      have hQt_eq : Qt = cube x₀t (t * r) := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩ i _
          have hzi := hz i (mem_univ i)
          dsimp [φ, x₀t]; exact ⟨by nlinarith [hzi.1], by nlinarith [hzi.2]⟩
        · intro hw
          refine ⟨fun i ↦ x i + t⁻¹ * (w i - x i), fun i _ ↦ ?_, ?_⟩
          · have hwi := hw i (mem_univ i)
            dsimp [x₀t] at hwi
            have h1 : t * (x₀ i - x i) ≤ w i - x i := by linarith [hwi.1]
            have h2 : w i - x i ≤ t * (x₀ i - x i + r) := by linarith [hwi.2]
            have hm1 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht_pos).le
            have hm2 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr ht_pos).le
            rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hm1 hm2
            exact ⟨by linarith, by linarith⟩
          · ext i; dsimp [φ]; field_simp [ht_pos.ne']; ring
      rw [hQt_eq, volume_cube x₀t (mul_pos ht_pos hr).le]
    have hQt_fin : volume Qt ≠ ⊤ := by rw [hQt_vol]; exact ENNReal.ofReal_ne_top
    have hQt_meas : MeasurableSet Qt := by
      let e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
        { toFun := φ
          invFun := fun w ↦ x + t⁻¹ • (w - x)
          left_inv := fun z ↦ by dsimp [φ]; simp [inv_smul_smul₀ ht_pos.ne']
          right_inv := fun w ↦ by dsimp [φ]; simp [smul_inv_smul₀ ht_pos.ne']
          continuous_toFun := by dsimp [φ]; fun_prop
          continuous_invFun := by fun_prop }
      exact e.toMeasurableEquiv.measurableSet_image.mpr hQ_meas
    have hsc := setIntegral_homothety x ht_pos hQ_meas (gradL1_nonneg u)
    have hhold := setIntegral_le_holder_rpow hp_gt1 hQt_fin (gradL1_nonneg u)
      (hGp_int.mono_set hQt_sub) hG_cont.aestronglyMeasurable
    have hgp_le : (∫ w in Qt, (gradL1 u w) ^ p) ^ p⁻¹ ≤ I_gp :=
      Real.rpow_le_rpow
        (setIntegral_nonneg hQt_meas fun w _ ↦ Real.rpow_nonneg (gradL1_nonneg u w) p)
        (setIntegral_mono_set hGp_int
          (Eventually.of_forall fun w ↦ Real.rpow_nonneg (gradL1_nonneg u w) p)
          (Eventually.of_forall hQt_sub))
        (inv_nonneg.mpr hp_pos.le)
    have hvol_pow : (volume Qt).toReal ^ (1 - p⁻¹) =
        t ^ ((d : ℝ) * (1 - p⁻¹)) * r ^ ((d : ℝ) * (1 - p⁻¹)) := by
      rw [hQt_vol, ENNReal.toReal_ofReal (pow_nonneg (mul_pos ht_pos hr).le d),
        mul_pow, Real.mul_rpow (pow_nonneg ht_pos.le d) (pow_nonneg hr.le d),
        ← Real.rpow_natCast t d, ← Real.rpow_natCast r d,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul hr.le]
    have ht_exp : (t ^ d)⁻¹ * t ^ ((d : ℝ) * (1 - p⁻¹)) = t ^ (-((d : ℝ) / p)) := by
      rw [← Real.rpow_natCast t d, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1; ring
    calc ∫ z in Q, gradL1 u (φ z)
        = (t ^ d)⁻¹ * ∫ w in Qt, gradL1 u w := hsc
      _ ≤ (t ^ d)⁻¹ * ((volume Qt).toReal ^ (1 - p⁻¹) * I_gp) :=
          mul_le_mul_of_nonneg_left
            (hhold.trans (mul_le_mul_of_nonneg_left hgp_le
              (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
            (inv_nonneg.mpr (pow_nonneg ht_pos.le d))
      _ = ((t ^ d)⁻¹ * t ^ ((d : ℝ) * (1 - p⁻¹))) * (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp) := by
          rw [hvol_pow]; ring
      _ = (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp) * t ^ (-((d : ℝ) / p)) := by
          rw [ht_exp]; ring
  have hα_lt1 : (d : ℝ) / p < 1 := (div_lt_one hp_pos).mpr hp
  have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((d : ℝ) / p))) (Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hstep4 : ∫ t in Ioc (0 : ℝ) 1, (∫ z in Q, gradL1 u (x + t • (z - x))) ≤
      (p / (p - (d : ℝ))) * (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp) := by
    calc ∫ t in Ioc (0 : ℝ) 1, (∫ z in Q, gradL1 u (x + t • (z - x)))
        ≤ ∫ t in Ioc (0 : ℝ) 1,
            (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp) * t ^ (-((d : ℝ) / p)) :=
          setIntegral_mono_on hprod_int.integral_prod_right
            (ht_int.const_mul _) measurableSet_Ioc hinner_bd
      _ = (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp) * ∫ t in Ioc (0 : ℝ) 1, t ^ (-((d : ℝ) / p)) :=
          integral_const_mul _ _
      _ = (p / (p - (d : ℝ))) * (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp) := by
          rw [integral_Ioc_rpow_neg hα_lt1]
          have : (1 - (d : ℝ) / p)⁻¹ = p / (p - (d : ℝ)) := by
            field_simp [hp_pos.ne', hpd_pos.ne']
          rw [this]; ring
  have hr_exp : (r ^ d)⁻¹ * r * r ^ ((d : ℝ) * (1 - p⁻¹)) = r ^ (1 - (d : ℝ) / p) := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_neg hr.le, ← Real.rpow_add_one hr.ne',
      ← Real.rpow_add hr]
    congr 1; ring
  calc |u x - cubeAvg x₀ r u|
      = (r ^ d)⁻¹ * |∫ z in Q, (u x - u z)| := by
        rw [hdiff_avg, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hr d))]
    _ ≤ (r ^ d)⁻¹ * ∫ z in Q, |u x - u z| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
          (inv_nonneg.mpr (pow_nonneg hr.le d))
    _ ≤ (r ^ d)⁻¹ * (r * ((p / (p - (d : ℝ))) * (r ^ ((d : ℝ) * (1 - p⁻¹)) * I_gp))) :=
        mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hstep4 hr.le))
          (inv_nonneg.mpr (pow_nonneg hr.le d))
    _ = (p / (p - (d : ℝ))) * ((r ^ d)⁻¹ * r * r ^ ((d : ℝ) * (1 - p⁻¹))) * I_gp := by ring
    _ = (p / (p - (d : ℝ))) * r ^ (1 - (d : ℝ) / p) * I_gp := by rw [hr_exp]

/-- **Unconditional Global `d`-D Morrey Hölder Inequality** (`W^{1,p}(ℝ^d) ↪ C^{0, 1 - d/p}(ℝ^d)`):
for ALL `d ≥ 1`, ALL `p > d`, ALL `C¹` `u : (Fin d → ℝ) → ℝ` with `(gradL1 u)^p ∈ L¹(ℝ^d)`,
and ALL `x, y : Fin d → ℝ`:
**`|u x - u y| ≤ (2 * p / (p - d)) * ‖x - y‖ ^ (1 - d / p) * (∫ w, (gradL1 u w) ^ p) ^ p⁻¹`**. -/
@[main_result, cite evans2010 "Section 5.6.2, Theorem 4 (Morrey's inequality)"
  (relation := adapted)]
theorem morrey_holder_le {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hGp_int : Integrable (fun w ↦ (gradL1 u w) ^ p) volume)
    (x y : Fin d → ℝ) :
    |u x - u y| ≤
      (2 * p / (p - (d : ℝ))) * ‖x - y‖ ^ (1 - (d : ℝ) / p) *
        (∫ w, (gradL1 u w) ^ p) ^ p⁻¹ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hpd_pos : 0 < p - (d : ℝ) := sub_pos.mpr hp
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero]
    have hG_nn : 0 ≤ (∫ w, (gradL1 u w) ^ p) ^ p⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun w ↦ Real.rpow_nonneg (gradL1_nonneg u w) p) p⁻¹
    positivity
  set r : ℝ := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let x₀ : Fin d → ℝ := fun i ↦ min (x i) (y i)
  have hx_mem : x ∈ cube x₀ r := fun i _ ↦ by
    have hi : |x i - y i| ≤ r := by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i
    have hb := abs_le.mp hi
    exact ⟨min_le_left _ _, by
      dsimp [x₀]
      rcases le_total (x i) (y i) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [hb.2]⟩
  have hy_mem : y ∈ cube x₀ r := fun i _ ↦ by
    have hi : |x i - y i| ≤ r := by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i
    have hb := abs_le.mp hi
    exact ⟨min_le_right _ _, by
      dsimp [x₀]
      rcases le_total (x i) (y i) with h | h
      · rw [min_eq_left h]; linarith [hb.1]
      · rw [min_eq_right h]; linarith⟩
  have h1 := morrey_pointwise_sub_avg_cube hd hp hu hr hx_mem
  have h2 := morrey_pointwise_sub_avg_cube hd hp hu hr hy_mem
  have hmono : (∫ w in cube x₀ r, (gradL1 u w) ^ p) ^ p⁻¹ ≤ (∫ w, (gradL1 u w) ^ p) ^ p⁻¹ :=
    Real.rpow_le_rpow
      (setIntegral_nonneg (cube_measurableSet x₀ r) fun w _ ↦
        Real.rpow_nonneg (gradL1_nonneg u w) p)
      (setIntegral_le_integral hGp_int
        (Eventually.of_forall fun w ↦ Real.rpow_nonneg (gradL1_nonneg u w) p))
      (inv_nonneg.mpr hp_pos.le)
  have htri : |u x - u y| ≤ |u x - cubeAvg x₀ r u| + |u y - cubeAvg x₀ r u| := by
    have := abs_sub_le (u x) (cubeAvg x₀ r u) (u y)
    rwa [abs_sub_comm (cubeAvg x₀ r u) (u y)] at this
  have hC2_nn : 0 ≤ (2 * p / (p - (d : ℝ))) * r ^ (1 - (d : ℝ) / p) := by positivity
  calc |u x - u y|
      ≤ |u x - cubeAvg x₀ r u| + |u y - cubeAvg x₀ r u| := htri
    _ ≤ (p / (p - (d : ℝ))) * r ^ (1 - (d : ℝ) / p) * (∫ w in cube x₀ r, (gradL1 u w) ^ p) ^ p⁻¹ +
        (p / (p - (d : ℝ))) * r ^ (1 - (d : ℝ) / p) * (∫ w in cube x₀ r, (gradL1 u w) ^ p) ^ p⁻¹ :=
        add_le_add h1 h2
    _ = (2 * p / (p - (d : ℝ))) * r ^ (1 - (d : ℝ) / p) *
        (∫ w in cube x₀ r, (gradL1 u w) ^ p) ^ p⁻¹ := by ring
    _ ≤ (2 * p / (p - (d : ℝ))) * r ^ (1 - (d : ℝ) / p) * (∫ w, (gradL1 u w) ^ p) ^ p⁻¹ :=
        mul_le_mul_of_nonneg_left hmono hC2_nn

/-- **Unconditional Global `d`-D `W^{1,p}(ℝ^d) ↪ L^∞(ℝ^d)` Sobolev Embedding** (`p > d`):
for ALL `d ≥ 1`, ALL `p > d`, ALL `C¹` `u : (Fin d → ℝ) → ℝ` with `|u|^p, (gradL1 u)^p ∈ L¹(ℝ^d)`,
and ALL `x : Fin d → ℝ`:
**`|u x| ≤ (∫ w, |u w| ^ p) ^ p⁻¹ + (p / (p - d)) * (∫ w, (gradL1 u w) ^ p) ^ p⁻¹`**. -/
@[main_result, cite brezis2011 "Theorem 9.12, Morrey–Sobolev embedding"
  (relation := adapted)]
theorem morrey_linfty_le {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_int : Integrable (fun w ↦ |u w| ^ p) volume)
    (hGp_int : Integrable (fun w ↦ (gradL1 u w) ^ p) volume)
    (x : Fin d → ℝ) :
    |u x| ≤ (∫ w, |u w| ^ p) ^ p⁻¹ +
      (p / (p - (d : ℝ))) * (∫ w, (gradL1 u w) ^ p) ^ p⁻¹ := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_gt1 : 1 < p := lt_of_le_of_lt hd_real hp
  have hp_pos : 0 < p := by linarith
  have hx_mem : x ∈ cube x 1 := fun i _ ↦ ⟨le_rfl, by linarith⟩
  have hosc := morrey_pointwise_sub_avg_cube hd hp hu one_pos hx_mem
  have hQ_vol : volume (cube x 1) = 1 := by simp [volume_cube x zero_le_one]
  have hQ_fin : volume (cube x 1) ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.one_ne_top
  have havg_le : |cubeAvg x 1 u| ≤ (∫ w, |u w| ^ p) ^ p⁻¹ := by
    unfold cubeAvg
    rw [one_pow, inv_one, one_mul]
    calc |∫ z in cube x 1, u z|
        ≤ ∫ z in cube x 1, |u z| := abs_integral_le_integral_abs
      _ ≤ (volume (cube x 1)).toReal ^ (1 - p⁻¹) * (∫ z in cube x 1, |u z| ^ p) ^ p⁻¹ :=
          setIntegral_le_holder_rpow hp_gt1 hQ_fin (fun _ ↦ abs_nonneg _)
            hu_int.integrableOn hu.continuous.abs.aestronglyMeasurable
      _ = (∫ z in cube x 1, |u z| ^ p) ^ p⁻¹ := by simp [hQ_vol]
      _ ≤ (∫ w, |u w| ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow
            (setIntegral_nonneg (cube_measurableSet x 1) fun w _ ↦
              Real.rpow_nonneg (abs_nonneg _) p)
            (setIntegral_le_integral hu_int
              (Eventually.of_forall fun w ↦ Real.rpow_nonneg (abs_nonneg _) p))
            (inv_nonneg.mpr hp_pos.le)
  have hmono_G : (∫ w in cube x 1, (gradL1 u w) ^ p) ^ p⁻¹ ≤ (∫ w, (gradL1 u w) ^ p) ^ p⁻¹ :=
    Real.rpow_le_rpow
      (setIntegral_nonneg (cube_measurableSet x 1) fun w _ ↦
        Real.rpow_nonneg (gradL1_nonneg u w) p)
      (setIntegral_le_integral hGp_int
        (Eventually.of_forall fun w ↦ Real.rpow_nonneg (gradL1_nonneg u w) p))
      (inv_nonneg.mpr hp_pos.le)
  have htri : |u x| ≤ |cubeAvg x 1 u| + |u x - cubeAvg x 1 u| := by
    have := abs_add_le (cubeAvg x 1 u) (u x - cubeAvg x 1 u)
    simpa [add_sub_cancel] using this
  have hC_nn : 0 ≤ p / (p - (d : ℝ)) := by have : 0 < p - (d : ℝ) := sub_pos.mpr hp; positivity
  have hosc' : |u x - cubeAvg x 1 u| ≤ (p / (p - (d : ℝ))) * (∫ w, (gradL1 u w) ^ p) ^ p⁻¹ := by
    rw [Real.one_rpow, mul_one] at hosc
    exact hosc.trans (mul_le_mul_of_nonneg_left hmono_G hC_nn)
  linarith

end OptimizationDynamics.PDE.Elliptic.MorreySobolev
