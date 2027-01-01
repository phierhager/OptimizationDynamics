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
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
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
   `|u x - r^(-d) ∫_Q u| ≤ (p / (p - d)) * r^(1 - d/p) * (∫_Q (gradL1 u)^p)^(1/p)`.
2. **Global `d`-D Morrey Hölder & `L^∞` inequalities for `C¹` (`morrey_holder_le`,
   `morrey_linfty_le`)**.
3. **Full weak Sobolev `W^{1,p}(ℝ^d) ↪ C^{0, 1 - d/p}(ℝ^d) ∩ L^∞(ℝ^d)` embedding**
   (**NO `ContDiff` assumption!** Proved via `ContDiffBump` mollification, exact weak-derivative
   commutation `∂_i (η_n ⋆ u) = η_n ⋆ g_i`, Young/Jensen `L^p` contraction on `weakGradL1`,
   Lebesgue differentiation, and dense Cauchy extension on the full-measure convergence set `S`):
   - `morrey_holder_w1p_ae`, `morrey_linfty_w1p_ae`
   - `morrey_sobolev_w1p_representative`: **unique** continuous representative `uTilde =ᵐ u`
     defined everywhere on `ℝ^d` obeying both the global Hölder and `L^∞` Morrey estimates!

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
Adapted from [evans2010]; differs from the cited statement in formalization scope.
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
            field_simp [hp_pos.ne', (sub_pos.mpr hp).ne']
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
**`|u x - u y| ≤ (2 * p / (p - d)) * ‖x - y‖ ^ (1 - d / p) * (∫ w, (gradL1 u w) ^ p) ^ p⁻¹`**.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
**`|u x| ≤ (∫ w, |u w| ^ p) ^ p⁻¹ + (p / (p - d)) * (∫ w, (gradL1 u w) ^ p) ^ p⁻¹`**.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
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

/-! ### Full Weak Sobolev `W^{1,p}(ℝ^d) ↪ C^{0, 1 - d/p}(ℝ^d) ∩ L^∞(ℝ^d)` Extension (`p > d`) -/

open scoped Convolution

/-- Weak partial derivative `∂_i u = g` in the sense of distributions on `ℝ^d`:
for every compactly supported `C¹` test function `φ`,
`∫ u(x) (fderiv ℝ φ x (Pi.single i 1)) dx = -∫ g(x) φ(x) dx`. -/
def HasWeakPartial {d : ℕ} (u g : (Fin d → ℝ) → ℝ) (i : Fin d) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x : Fin d → ℝ, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x : Fin d → ℝ, g x * φ x

/-- Membership in the Sobolev space `W^{1,p}(ℝ^d)` with weak gradient `g`. -/
def MemW1p {d : ℕ} (p : ℝ) (u : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) volume ∧
  (∀ i : Fin d, MemLp (g i) (ENNReal.ofReal p) volume) ∧
  (∀ i : Fin d, HasWeakPartial u (g i) i)

/-- The `ℓ¹` norm of a weak gradient `∑_i |g_i(w)|` on `Fin d → ℝ`. -/
def weakGradL1 {d : ℕ} (g : Fin d → (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |g i w|

lemma weakGradL1_nonneg {d : ℕ} (g : Fin d → (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) :
    0 ≤ weakGradL1 g w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma memLp_weakGradL1 {d : ℕ} {p : ℝ} (_hp : 1 ≤ p) {g : Fin d → (Fin d → ℝ) → ℝ}
    (hg : ∀ i : Fin d, MemLp (g i) (ENNReal.ofReal p) volume) :
    MemLp (weakGradL1 g) (ENNReal.ofReal p) volume := by
  unfold weakGradL1
  refine memLp_finsetSum _ fun i _ ↦ ?_
  exact (hg i).norm

private def morreyBump (d : ℕ) (n : ℕ) : ContDiffBump (0 : Fin d → ℝ) :=
  { rIn := (2 * ((n : ℝ) + 1))⁻¹
    rOut := ((n : ℝ) + 1)⁻¹
    rIn_pos := by positivity
    rIn_lt_rOut := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith }

private lemma morreyBump_rOut_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (morreyBump d n).rOut) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by
    dsimp [morreyBump]; exact one_div _

private lemma morreyBump_ratio (d n : ℕ) :
    (morreyBump d n).rOut ≤ 2 * (morreyBump d n).rIn := by
  dsimp [morreyBump]
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [h.ne']; exact le_rfl

private lemma fderiv_mollify_eq {d : ℕ} (φ : ContDiffBump (0 : Fin d → ℝ))
    {u g : (Fin d → ℝ) → ℝ} {i : Fin d}
    (hu_loc : LocallyIntegrable u volume) (hweak : HasWeakPartial u g i) (x : Fin d → ℝ) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x (Pi.single i 1) =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  set η : (Fin d → ℝ) → ℝ := φ.normed volume
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hη_cs : HasCompactSupport η := φ.hasCompactSupport_normed
  have hη_c1 : ContDiff ℝ 1 η := φ.contDiff_normed
  have hfderiv := hη_cs.hasFDerivAt_convolution_left L hη_c1 hu_loc x
  have hint_fd : Integrable (fun y : Fin d → ℝ ↦
      L.precompL (Fin d → ℝ) (fderiv ℝ η y) (u (x - y))) volume :=
    (hη_cs.fderiv ℝ).convolutionExists_left (L.precompL (Fin d → ℝ))
      (hη_c1.continuous_fderiv (by decide)) hu_loc x
  have hpd_lhs : fderiv ℝ (η ⋆[L, volume] u) x (Pi.single i 1) =
      ∫ y : Fin d → ℝ, fderiv ℝ η y (Pi.single i 1) * u (x - y) := by
    rw [hfderiv.fderiv]
    change (∫ y : Fin d → ℝ, L.precompL (Fin d → ℝ) (fderiv ℝ η y) (u (x - y)))
      (Pi.single i 1) = _
    rw [ContinuousLinearMap.integral_apply hint_fd]
    simp [L, ContinuousLinearMap.precompL_apply, mul_comm]
  let ψ : (Fin d → ℝ) → ℝ := fun z ↦ η (x - z)
  have hψ_c1 : ContDiff ℝ 1 ψ := hη_c1.comp (contDiff_const.sub contDiff_id)
  have hψ_cs : HasCompactSupport ψ := hη_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hpd_ψ : ∀ z : Fin d → ℝ,
      fderiv ℝ ψ z (Pi.single i 1) = -fderiv ℝ η (x - z) (Pi.single i 1) := fun z ↦ by
    have hs : HasFDerivAt (fun w : Fin d → ℝ ↦ x - w) (-ContinuousLinearMap.id ℝ _) z := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
    have hc := (hη_c1.differentiable (by decide) (x - z)).hasFDerivAt.comp z hs
    change (fderiv ℝ (η ∘ fun w ↦ x - w) z) (Pi.single i 1) = _
    rw [hc.fderiv]; simp
  calc fderiv ℝ (η ⋆[L, volume] u) x (Pi.single i 1)
      = ∫ y : Fin d → ℝ, fderiv ℝ η y (Pi.single i 1) * u (x - y) := hpd_lhs
    _ = ∫ z : Fin d → ℝ, fderiv ℝ η (x - z) (Pi.single i 1) * u z :=
        (integral_sub_left_eq_self (fun y ↦ fderiv ℝ η y (Pi.single i 1) * u (x - y))
          volume x).symm |> fun h ↦ by simpa only [sub_sub_cancel] using h
    _ = -∫ z : Fin d → ℝ, u z * fderiv ℝ ψ z (Pi.single i 1) := by
        rw [← integral_neg]; congr 1; funext z; rw [hpd_ψ z]; ring
    _ = ∫ z : Fin d → ℝ, g z * ψ z := by rw [hweak ψ hψ_c1 hψ_cs, neg_neg]
    _ = ∫ y : Fin d → ℝ, η y * g (x - y) := by
        rw [← integral_sub_left_eq_self (fun z ↦ g z * ψ z) volume x]
        congr 1; funext y; dsimp [ψ]; rw [sub_sub_cancel, mul_comm]
    _ = (η ⋆[L, volume] g) x := rfl

private lemma integral_rpow_mollify_le {d : ℕ} (φ : ContDiffBump (0 : Fin d → ℝ))
    {p : ℝ} (hp : 1 < p) {g : (Fin d → ℝ) → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (hg_nn : ∀ w, 0 ≤ g w) :
    Integrable (fun w ↦
      |(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) w| ^ p) volume ∧
    ∫ w, |(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) w| ^ p ≤
      ∫ w, g w ^ p := by
  set η : (Fin d → ℝ) → ℝ := φ.normed volume
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let gm : (Fin d → ℝ) → ℝ := hg.aestronglyMeasurable.mk g
  have hgm_meas : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_ae : g =ᵐ[volume] gm := hg.aestronglyMeasurable.ae_eq_mk
  have hp_pos : 0 < p := by linarith
  have hη_nn : ∀ y, 0 ≤ η y := fun y ↦ φ.nonneg_normed y
  have hη_one : ∫⁻ y : Fin d → ℝ, ‖η y‖ₑ = 1 := by
    have heq : (fun y : Fin d → ℝ ↦ ‖η y‖ₑ) = fun y ↦ ENNReal.ofReal (η y) :=
      funext fun y ↦ Real.enorm_eq_ofReal (hη_nn y)
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (Eventually.of_forall hη_nn),
      φ.integral_normed, ENNReal.ofReal_one]
  have hη_m : Measurable (fun y : Fin d → ℝ ↦ ‖η y‖ₑ) := φ.continuous_normed.measurable.enorm
  have hconv_eq : ∀ x : Fin d → ℝ, (η ⋆[L, volume] g) x = (η ⋆[L, volume] gm) x := fun x ↦ by
    refine integral_congr_ae ?_
    have hmp := (volume : Measure (Fin d → ℝ)).measurePreserving_sub_left x
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hgm_ae] with y hy
    exact congrArg (L (η y)) hy
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp)
  have hqp : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (sub_pos.mpr hp)).mpr (by linarith), ?_⟩
    dsimp [q]; field_simp [(sub_pos.mpr hp).ne', hp_pos.ne']; ring
  have hpt : ∀ x : Fin d → ℝ,
      ‖(η ⋆[L, volume] gm) x‖ₑ ^ p ≤ ∫⁻ y : Fin d → ℝ, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := fun x ↦ by
    have h1 : ‖(η ⋆[L, volume] gm) x‖ₑ ≤ ∫⁻ y : Fin d → ℝ, ‖η y‖ₑ * ‖gm (x - y)‖ₑ := by
      calc ‖∫ y, η y * gm (x - y)‖ₑ
          ≤ ∫⁻ y, ‖η y * gm (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ := lintegral_congr fun y ↦ enorm_mul _ _
    have hgm_x : AEMeasurable (fun y : Fin d → ℝ ↦ ‖gm (x - y)‖ₑ) volume :=
      (hgm_meas.comp (measurable_const.sub measurable_id)).enorm.aemeasurable
    have hsplit : ∀ y : Fin d → ℝ,
        ‖η y‖ₑ * ‖gm (x - y)‖ₑ = ‖η y‖ₑ ^ (1 / q) * (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ) := fun y ↦ by
      have hadd : 1 / q + 1 / p = 1 := by simpa only [one_div] using hqp.inv_add_inv_eq_one
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        hadd, ENNReal.rpow_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp
      (hη_m.aemeasurable.pow_const (1 / q)) ((hη_m.aemeasurable.pow_const (1 / p)).mul hgm_x)
    have hpow1 : ∫⁻ y, (‖η y‖ₑ ^ (1 / q)) ^ q = 1 := by
      have heq : (fun y ↦ (‖η y‖ₑ ^ (1 / q)) ^ q) = fun y ↦ ‖η y‖ₑ := funext fun y ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      rw [heq, hη_one]
    have hpow2 : ∫⁻ y, (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ) ^ p =
        ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := lintegral_congr fun y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hhold' : ∫⁻ y, ‖η y‖ₑ ^ (1 / q) * (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ) ≤
        (∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p) ^ (1 / p) := by
      simpa only [Pi.mul_apply, hpow1, ENNReal.one_rpow, one_mul, hpow2] using hhold
    have hhold := hhold'
    calc ‖(η ⋆[L, volume] gm) x‖ₑ ^ p
        ≤ (∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp_pos.le
      _ = (∫⁻ y, ‖η y‖ₑ ^ (1 / q) * (‖η y‖ₑ ^ (1 / p) * ‖gm (x - y)‖ₑ)) ^ p := by
          simp_rw [hsplit]
      _ ≤ ((∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hhold hp_pos.le
      _ = ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hprod_m : AEMeasurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ‖η z.2‖ₑ * ‖gm (z.1 - z.2)‖ₑ ^ p) (volume.prod volume) :=
    ((hη_m.comp measurable_snd).mul
      ((hgm_meas.comp (measurable_fst.sub measurable_snd)).enorm.pow_const p)).aemeasurable
  have hlint : ∫⁻ x : Fin d → ℝ, ‖(η ⋆[L, volume] g) x‖ₑ ^ p ≤ ∫⁻ x : Fin d → ℝ, ‖g x‖ₑ ^ p := by
    simp_rw [hconv_eq]
    rw [show ∫⁻ x, ‖g x‖ₑ ^ p = ∫⁻ x, ‖gm x‖ₑ ^ p from
      lintegral_congr_ae (hgm_ae.mono fun x hx ↦ by dsimp only; rw [hx])]
    calc ∫⁻ x, ‖(η ⋆[L, volume] gm) x‖ₑ ^ p
        ≤ ∫⁻ x, ∫⁻ y, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := lintegral_mono hpt
      _ = ∫⁻ y, ∫⁻ x, ‖η y‖ₑ * ‖gm (x - y)‖ₑ ^ p := lintegral_lintegral_swap hprod_m
      _ = ∫⁻ y, ‖η y‖ₑ * ∫⁻ x, ‖gm (x - y)‖ₑ ^ p :=
          lintegral_congr fun y ↦ lintegral_const_mul'' _
            ((hgm_meas.comp (measurable_id.sub measurable_const)).enorm.pow_const p).aemeasurable
      _ = ∫⁻ y, ‖η y‖ₑ * ∫⁻ z, ‖gm z‖ₑ ^ p :=
          lintegral_congr fun y ↦ by
            congr 1; exact lintegral_sub_right_eq_self (fun z ↦ ‖gm z‖ₑ ^ p) y
      _ = (∫⁻ y, ‖η y‖ₑ) * ∫⁻ z, ‖gm z‖ₑ ^ p := lintegral_mul_const'' _ hη_m.aemeasurable
      _ = ∫⁻ z, ‖gm z‖ₑ ^ p := by rw [hη_one, one_mul]
  have hconv_c : Continuous (η ⋆[L, volume] g) :=
    (φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed
      (hg.locallyIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le))
      (n := 1)).continuous
  have hg_lt : ∫⁻ x : Fin d → ℝ, ‖g x‖ₑ ^ p < ⊤ := by
    have h := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofReal hp_pos.le, one_div] at h
    have hp_lt := ENNReal.rpow_lt_top_of_nonneg hp_pos.le h.ne
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hp_lt
  have hconv_int : Integrable (fun w ↦ |(η ⋆[L, volume] g) w| ^ p) volume := by
    refine ⟨(hconv_c.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable, ?_⟩
    have heq : (fun w ↦ ‖|(η ⋆[L, volume] g) w| ^ p‖ₑ) =
        fun w ↦ ‖(η ⋆[L, volume] g) w‖ₑ ^ p := funext fun w ↦ by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, ← Real.enorm_eq_ofReal_abs]
    change ∫⁻ w, ‖|(η ⋆[L, volume] g) w| ^ p‖ₑ < ⊤
    rw [heq]; exact hlint.trans_lt hg_lt
  have hg_int : Integrable (fun w ↦ g w ^ p) volume := by
    refine ⟨(((continuous_id.abs.rpow_const fun _ ↦ Or.inr hp_pos.le)).comp_aestronglyMeasurable
      hg.aestronglyMeasurable).congr
      (Eventually.of_forall fun w ↦ by simp [abs_of_nonneg (hg_nn w)]), ?_⟩
    have heq : (fun w ↦ ‖g w ^ p‖ₑ) = fun w ↦ ‖g w‖ₑ ^ p := funext fun w ↦ by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hg_nn w) _),
        ← ENNReal.ofReal_rpow_of_nonneg (hg_nn w) hp_pos.le, ← Real.enorm_eq_ofReal (hg_nn w)]
    change ∫⁻ w, ‖g w ^ p‖ₑ < ⊤
    rw [heq]; exact hg_lt
  refine ⟨hconv_int, ?_⟩
  have hL : ENNReal.ofReal (∫ w, |(η ⋆[L, volume] g) w| ^ p) =
      ∫⁻ w, ‖(η ⋆[L, volume] g) w‖ₑ ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hconv_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun w ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, ← Real.enorm_eq_ofReal_abs]
  have hR : ENNReal.ofReal (∫ w, g w ^ p) = ∫⁻ w, ‖g w‖ₑ ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun w ↦ Real.rpow_nonneg (hg_nn w) _)]
    refine lintegral_congr fun w ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (hg_nn w) hp_pos.le, ← Real.enorm_eq_ofReal (hg_nn w)]
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun w ↦ Real.rpow_nonneg (hg_nn w) _),
    hL, hR]
  exact hlint

private lemma gradL1_mollify_le {d : ℕ} (φ : ContDiffBump (0 : Fin d → ℝ))
    {p : ℝ} (hp : 1 < p) {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemW1p p u g) (x : Fin d → ℝ) :
    gradL1 (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x ≤
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] weakGradL1 g) x := by
  set η : (Fin d → ℝ) → ℝ := φ.normed volume
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hu_loc : LocallyIntegrable u volume := hu.1.locallyIntegrable hp_ge1
  have hgi_int : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ ↦ η y * |g i (x - y)|) volume :=
    fun i ↦ by
      have hi : Integrable (fun y : Fin d → ℝ ↦ η y * g i (x - y)) volume :=
        φ.hasCompactSupport_normed.convolutionExists_left L φ.continuous_normed
          ((hu.2.1 i).locallyIntegrable hp_ge1) x
      refine hi.norm.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp [η]; rw [abs_mul, abs_of_nonneg (φ.nonneg_normed y)]
  calc gradL1 (η ⋆[L, volume] u) x
      = ∑ i : Fin d, |(η ⋆[L, volume] g i) x| := by
        unfold gradL1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_mollify_eq φ hu_loc (hu.2.2 i) x]
    _ ≤ ∑ i : Fin d, ∫ y : Fin d → ℝ, η y * |g i (x - y)| :=
        Finset.sum_le_sum fun i _ ↦ by
          refine (abs_integral_le_integral_abs).trans_eq ?_
          congr 1; funext y; dsimp [L]; rw [abs_mul, abs_of_nonneg (φ.nonneg_normed y)]
    _ = ∫ y : Fin d → ℝ, ∑ i : Fin d, η y * |g i (x - y)| :=
        (integral_finsetSum _ fun i _ ↦ hgi_int i).symm
    _ = (η ⋆[L, volume] weakGradL1 g) x := by
        unfold MeasureTheory.convolution weakGradL1
        congr 1; funext y; simp [L]

/-- **Full `W^{1,p}(ℝ^d) ↪ C^{0, 1 - d/p}(ℝ^d) ∩ L^∞(ℝ^d)` Morrey–Sobolev Embedding**
(Evans §5.6.2, Theorem 4; Brezis, Theorem 9.12 — **ALL `d ≥ 1`, ALL `p > d`, NO `ContDiff`
assumption!**): every `u ∈ W^{1,p}(ℝ^d)` with weak gradient `g` admits a **unique** continuous
representative `uTilde =ᵐ[volume] u` defined everywhere on `ℝ^d` obeying both the global Morrey
`L^∞` bound and the global `(1 - d/p)`-Hölder estimate! Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Theorem 9.12 (W^{1,p}(R^d) -> C^{0, 1-d/p} Morrey–Sobolev)"]
theorem morrey_sobolev_w1p_representative {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ} (hu : MemW1p p u g) :
    ∃! uTilde : (Fin d → ℝ) → ℝ,
      Continuous uTilde ∧
      (uTilde =ᵐ[volume] u) ∧
      (∀ x : Fin d → ℝ,
        |uTilde x| ≤ (∫ w, |u w| ^ p) ^ p⁻¹ +
          (p / (p - (d : ℝ))) * (∫ w, weakGradL1 g w ^ p) ^ p⁻¹) ∧
      (∀ x y : Fin d → ℝ,
        |uTilde x - uTilde y| ≤
          (2 * p / (p - (d : ℝ))) * ‖x - y‖ ^ (1 - (d : ℝ) / p) *
            (∫ w, weakGradL1 g w ^ p) ^ p⁻¹) := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_gt1 : 1 < p := lt_of_le_of_lt hd_real hp
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < 1 - (d : ℝ) / p := by
    rw [sub_pos, div_lt_one hp_pos]; exact hp
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_gt1.le
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hu_loc : LocallyIntegrable u volume := hu.1.locallyIntegrable hp_ge1
  have hG_lp : MemLp (weakGradL1 g) (ENNReal.ofReal p) volume := memLp_weakGradL1 hp_gt1.le hu.2.1
  let un : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ (morreyBump d n).normed volume ⋆[L, volume] u
  have hun_c1 : ∀ n, ContDiff ℝ 1 (un n) := fun n ↦
    (morreyBump d n).hasCompactSupport_normed.contDiff_convolution_left L
      (morreyBump d n).contDiff_normed hu_loc
  have hun_int_u : ∀ n, Integrable (fun w ↦ |un n w| ^ p) volume ∧
      ∫ w, |un n w| ^ p ≤ ∫ w, |u w| ^ p := fun n ↦ by
    have h := integral_rpow_mollify_le (morreyBump d n) hp_gt1 hu.1.norm (fun _ ↦ abs_nonneg _)
    refine ⟨?_, ?_⟩
    · have hle : ∀ w, |un n w| ^ p ≤
          |((morreyBump d n).normed volume ⋆[L, volume] fun z ↦ |u z|) w| ^ p := fun w ↦ by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
        have h1 : |(un n) w| ≤ ∫ y, (morreyBump d n).normed volume y * |u (w - y)| := by
          refine abs_integral_le_integral_abs.trans_eq ?_
          congr 1; funext y; dsimp [L]
          rw [abs_mul, abs_of_nonneg ((morreyBump d n).nonneg_normed y)]
        exact h1.trans (le_abs_self _)
      refine h.1.mono' (((hun_c1 n).continuous.abs.rpow_const
        fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hle w
    · refine (integral_mono ?_ h.1 fun w ↦ ?_).trans h.2
      · have hle : ∀ w, |un n w| ^ p ≤
            |((morreyBump d n).normed volume ⋆[L, volume] fun z ↦ |u z|) w| ^ p := fun w ↦ by
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
          have h1 : |(un n) w| ≤ ∫ y, (morreyBump d n).normed volume y * |u (w - y)| := by
            refine abs_integral_le_integral_abs.trans_eq ?_
            congr 1; funext y; dsimp [L]
            rw [abs_mul, abs_of_nonneg ((morreyBump d n).nonneg_normed y)]
          exact h1.trans (le_abs_self _)
        refine h.1.mono' (((hun_c1 n).continuous.abs.rpow_const
          fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hle w
      · refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
        have h1 : |(un n) w| ≤ ∫ y, (morreyBump d n).normed volume y * |u (w - y)| := by
          refine abs_integral_le_integral_abs.trans_eq ?_
          congr 1; funext y; dsimp [L]
          rw [abs_mul, abs_of_nonneg ((morreyBump d n).nonneg_normed y)]
        exact h1.trans (le_abs_self _)
  have hun_int_G : ∀ n, Integrable (fun w ↦ gradL1 (un n) w ^ p) volume ∧
      ∫ w, gradL1 (un n) w ^ p ≤ ∫ w, weakGradL1 g w ^ p := fun n ↦ by
    have h := integral_rpow_mollify_le (morreyBump d n) hp_gt1 hG_lp (weakGradL1_nonneg g)
    have hpt : ∀ w, gradL1 (un n) w ^ p ≤
        |((morreyBump d n).normed volume ⋆[L, volume] weakGradL1 g) w| ^ p := fun w ↦
      Real.rpow_le_rpow (gradL1_nonneg _ _)
        ((gradL1_mollify_le (morreyBump d n) hp_gt1 hu w).trans (le_abs_self _)) hp_pos.le
    have hi : Integrable (fun w ↦ gradL1 (un n) w ^ p) volume := by
      refine h.1.mono' (((continuous_gradL1 (hun_c1 n)).rpow_const
        fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (gradL1_nonneg _ _) _)]; exact hpt w
    exact ⟨hi, (integral_mono hi h.1 hpt).trans h.2⟩
  set M_inf : ℝ := (∫ w, |u w| ^ p) ^ p⁻¹ +
    (p / (p - (d : ℝ))) * (∫ w, weakGradL1 g w ^ p) ^ p⁻¹
  set C_hol : ℝ := (2 * p / (p - (d : ℝ))) * (∫ w, weakGradL1 g w ^ p) ^ p⁻¹
  have hC_nn : 0 ≤ C_hol :=
    mul_nonneg (by positivity)
      (Real.rpow_nonneg (integral_nonneg fun w ↦ Real.rpow_nonneg (weakGradL1_nonneg g w) p) _)
  have hun_linf : ∀ n x, |un n x| ≤ M_inf := fun n x ↦ by
    have h := morrey_linfty_le hd hp (hun_c1 n) (hun_int_u n).1 (hun_int_G n).1 x
    have hm1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hun_int_u n).2 (inv_nonneg.mpr hp_pos.le)
    have hm2 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (gradL1_nonneg _ _) _)
      (hun_int_G n).2 (inv_nonneg.mpr hp_pos.le)
    have hcoef_nn : 0 ≤ p / (p - (d : ℝ)) := by positivity
    linarith [h, hm1, mul_le_mul_of_nonneg_left hm2 hcoef_nn]
  have hun_hol : ∀ n x y, |un n x - un n y| ≤ C_hol * ‖x - y‖ ^ (1 - (d : ℝ) / p) := fun n x y ↦ by
    have h := morrey_holder_le hd hp (hun_c1 n) (hun_int_G n).1 x y
    have hm := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (gradL1_nonneg _ _) _)
      (hun_int_G n).2 (inv_nonneg.mpr hp_pos.le)
    calc |un n x - un n y|
        ≤ (2 * p / (p - (d : ℝ))) * ‖x - y‖ ^ (1 - (d : ℝ) / p) *
            (∫ w, gradL1 (un n) w ^ p) ^ p⁻¹ := h
      _ ≤ (2 * p / (p - (d : ℝ))) * ‖x - y‖ ^ (1 - (d : ℝ) / p) *
            (∫ w, weakGradL1 g w ^ p) ^ p⁻¹ :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = C_hol * ‖x - y‖ ^ (1 - (d : ℝ) / p) := by dsimp [C_hol]; ring
  -- Full-measure convergence set `S := {x | un n x → u x}` is dense in `ℝ^d`
  set S : Set (Fin d → ℝ) := {x | Tendsto (fun n ↦ un n x) atTop (𝓝 (u x))}
  have hS_ae : ∀ᵐ x : Fin d → ℝ, x ∈ S :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := morreyBump d) (K := 2) (morreyBump_rOut_tendsto d)
      (Eventually.of_forall (morreyBump_ratio d)) hu_loc
  have hS_dense : Dense S := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hdisj
    have hsub : U ⊆ Sᶜ := fun x hx hxs ↦ hdisj ⟨x, hx, hxs⟩
    have h0 : volume U = 0 := measure_mono_null hsub (ae_iff.mp hS_ae)
    exact (hU.measure_pos volume hUne).ne' h0
  have hu_linf_S : ∀ x ∈ S, |u x| ≤ M_inf := fun x hx ↦
    le_of_tendsto hx.abs (Eventually.of_forall fun n ↦ hun_linf n x)
  have hu_hol_S : ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ C_hol * ‖x - y‖ ^ (1 - (d : ℝ) / p) :=
    fun x hx y hy ↦ le_of_tendsto (hx.sub hy).abs (Eventually.of_forall fun n ↦ hun_hol n x y)
  -- Define `uTilde` everywhere on `ℝ^d` as the unique continuous extension of `u|_S`
  have hseq_S : ∀ x : Fin d → ℝ, ∃ y : ℕ → Fin d → ℝ,
      (∀ k, y k ∈ S) ∧ Tendsto y atTop (𝓝 x) := fun x ↦ by
    have hmem : ∀ k : ℕ, ∃ z ∈ S, dist z x < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      obtain ⟨z, hzB, hzS⟩ := (dense_iff_inter_open.mp hS_dense)
        (Metric.ball x ((k : ℝ) + 1)⁻¹) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self (by positivity)⟩
      exact ⟨z, hzS, Metric.mem_ball.mp hzB⟩
    choose y hyS hyd using hmem
    refine ⟨y, hyS, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun k hk ↦ (hyd k).trans ?_⟩
    have : ε⁻¹ < (k : ℝ) + 1 := by
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact (inv_lt_comm₀ hε (by positivity)).mp this
  have hex_lim : ∀ x : Fin d → ℝ, ∃ L : ℝ, ∀ y : ℕ → Fin d → ℝ,
      (∀ k, y k ∈ S) → Tendsto y atTop (𝓝 x) → Tendsto (fun k ↦ u (y k)) atTop (𝓝 L) := by
    intro x
    obtain ⟨y₀, hy₀S, hy₀lim⟩ := hseq_S x
    have hcauchy : CauchySeq (fun k ↦ u (y₀ k)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim0 : Tendsto (fun d0 : ℝ ↦ C_hol * d0 ^ (1 - (d : ℝ) / p)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun d0 : ℝ ↦ C_hol * d0 ^ (1 - (d : ℝ) / p)) :=
          continuous_const.mul (continuous_id'.rpow_const fun _ ↦ Or.inr hα_pos.le)
        simpa [Real.zero_rpow hα_pos.ne'] using hc.continuousAt.tendsto (x := 0)
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp (hlim0.eventually (Iio_mem_nhds hε))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy₀lim (δ / 2) (half_pos hδ)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hd : ‖y₀ m - y₀ n‖ < δ := by
        calc ‖y₀ m - y₀ n‖ = dist (y₀ m) (y₀ n) := (dist_eq_norm _ _).symm
          _ ≤ dist (y₀ m) x + dist (y₀ n) x := dist_triangle_right _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add (hN m hm) (hN n hn)
          _ = δ := by ring
      have hb := hδb (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (y₀ m - y₀ n))])
      exact (hu_hol_S (y₀ m) (hy₀S m) (y₀ n) (hy₀S n)).trans_lt hb
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, fun y hyS hylim ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim0 : Tendsto (fun d0 : ℝ ↦ C_hol * d0 ^ (1 - (d : ℝ) / p)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun d0 : ℝ ↦ C_hol * d0 ^ (1 - (d : ℝ) / p)) :=
        continuous_const.mul (continuous_id'.rpow_const fun _ ↦ Or.inr hα_pos.le)
      simpa [Real.zero_rpow hα_pos.ne'] using hc.continuousAt.tendsto (x := 0)
    obtain ⟨δ, hδ, hδb⟩ :=
      Metric.eventually_nhds_iff.mp (hlim0.eventually (Iio_mem_nhds (half_pos hε)))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hylim (δ / 2) (half_pos hδ)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hy₀lim (δ / 2) (half_pos hδ)
    refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
    have hd : ‖y k - y₀ k‖ < δ := by
      calc ‖y k - y₀ k‖ = dist (y k) (y₀ k) := (dist_eq_norm _ _).symm
        _ ≤ dist (y k) x + dist (y₀ k) x := dist_triangle_right _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add
            (hN₂ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk)))
            (hN₃ k ((le_max_right _ _).trans ((le_max_right _ _).trans hk)))
        _ = δ := by ring
    have h1 : |u (y k) - u (y₀ k)| < ε / 2 :=
      (hu_hol_S (y k) (hyS k) (y₀ k) (hy₀S k)).trans_lt
        (hδb (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]))
    have h2 : dist (u (y₀ k)) L < ε / 2 := hN₁ k ((le_max_left _ _).trans hk)
    rw [Real.dist_eq] at h2 ⊢
    exact (abs_sub_le (u (y k)) (u (y₀ k)) L).trans_lt (by linarith)
  choose uTilde huTilde using hex_lim
  have huTilde_eq_S : ∀ x ∈ S, uTilde x = u x := fun x hx ↦
    tendsto_nhds_unique
      (huTilde x (fun _ ↦ x) (fun _ ↦ hx) tendsto_const_nhds) tendsto_const_nhds
  have huTilde_ae : uTilde =ᵐ[volume] u := hS_ae.mono fun x hx ↦ huTilde_eq_S x hx
  have huTilde_linf : ∀ x : Fin d → ℝ, |uTilde x| ≤ M_inf := fun x ↦ by
    obtain ⟨y, hyS, hylim⟩ := hseq_S x
    exact le_of_tendsto (huTilde x y hyS hylim).abs
      (Eventually.of_forall fun k ↦ hu_linf_S _ (hyS k))
  have huTilde_hol : ∀ x y : Fin d → ℝ,
      |uTilde x - uTilde y| ≤ C_hol * ‖x - y‖ ^ (1 - (d : ℝ) / p) := fun x y ↦ by
    obtain ⟨zx, hzxS, hzx⟩ := hseq_S x
    obtain ⟨zy, hzyS, hzy⟩ := hseq_S y
    have hl : Tendsto (fun k ↦ |u (zx k) - u (zy k)|) atTop (𝓝 |uTilde x - uTilde y|) :=
      ((huTilde x zx hzxS hzx).sub (huTilde y zy hzyS hzy)).abs
    have hr : Tendsto (fun k ↦ C_hol * ‖zx k - zy k‖ ^ (1 - (d : ℝ) / p)) atTop
        (𝓝 (C_hol * ‖x - y‖ ^ (1 - (d : ℝ) / p))) :=
      ((continuous_const.mul ((continuous_id.norm).rpow_const
        fun _ ↦ Or.inr hα_pos.le)).tendsto (x - y)).comp (hzx.sub hzy)
    exact le_of_tendsto_of_tendsto' hl hr fun k ↦ hu_hol_S (zx k) (hzxS k) (zy k) (hzyS k)
  have huTilde_cont : Continuous uTilde := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim0 : Tendsto (fun d0 : ℝ ↦ C_hol * d0 ^ (1 - (d : ℝ) / p)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun d0 : ℝ ↦ C_hol * d0 ^ (1 - (d : ℝ) / p)) :=
        continuous_const.mul (continuous_id'.rpow_const fun _ ↦ Or.inr hα_pos.le)
      simpa [Real.zero_rpow hα_pos.ne'] using hc.continuousAt.tendsto (x := 0)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp (hlim0.eventually (Iio_mem_nhds hε))
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hd : ‖y - x‖ < δ := by rwa [← dist_eq_norm]
    exact (huTilde_hol y x).trans_lt
      (hδb (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]))
  refine ⟨uTilde, ⟨huTilde_cont, huTilde_ae, huTilde_linf, fun x y ↦
    (huTilde_hol x y).trans_eq (by dsimp [C_hol]; ring)⟩, ?_⟩
  rintro v ⟨hv_cont, hv_ae, _, _⟩
  funext x
  by_contra hne
  have hopen : IsOpen {y : Fin d → ℝ | v y ≠ uTilde y} :=
    isOpen_ne_fun hv_cont huTilde_cont
  have hpos : 0 < volume {y : Fin d → ℝ | v y ≠ uTilde y} :=
    hopen.measure_pos volume ⟨x, hne⟩
  have hzero : volume {y : Fin d → ℝ | v y ≠ uTilde y} = 0 :=
    ae_iff.mp ((hv_ae.trans huTilde_ae.symm).mono fun _ h ↦ h)
  exact hpos.ne' hzero

/-- **Almost-everywhere Global `W^{1,p}(ℝ^d)` Morrey Hölder Inequality** (`p > d`, ALL `d ≥ 1`;
see [evans2010], Section 5.6.2, Theorem 4). -/
@[main_result, cite evans2010 "Section 5.6.2, Theorem 4 (W^{1,p} Morrey's inequality)"]
theorem morrey_holder_w1p_ae {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ} (hu : MemW1p p u g) :
    ∀ᵐ x : Fin d → ℝ, ∀ᵐ y : Fin d → ℝ,
      |u x - u y| ≤ (2 * p / (p - (d : ℝ))) * ‖x - y‖ ^ (1 - (d : ℝ) / p) *
        (∫ w, weakGradL1 g w ^ p) ^ p⁻¹ := by
  obtain ⟨uTilde, ⟨_, hae, _, hhol⟩, _⟩ := morrey_sobolev_w1p_representative hd hp hu
  filter_upwards [hae] with x hx
  filter_upwards [hae] with y hy
  rw [← hx, ← hy]
  exact hhol x y

/-- **Almost-everywhere Global `W^{1,p}(ℝ^d) ↪ L^∞(ℝ^d)` Sobolev Embedding** (`p > d`, ALL `d ≥ 1`;
see [brezis2011], Theorem 9.12). -/
@[main_result, cite brezis2011 "Theorem 9.12 (W^{1,p}(R^d) -> L^∞(R^d) embedding)"]
theorem morrey_linfty_w1p_ae {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ} (hu : MemW1p p u g) :
    ∀ᵐ x : Fin d → ℝ,
      |u x| ≤ (∫ w, |u w| ^ p) ^ p⁻¹ +
        (p / (p - (d : ℝ))) * (∫ w, weakGradL1 g w ^ p) ^ p⁻¹ := by
  obtain ⟨uTilde, ⟨_, hae, hlinf, _⟩, _⟩ := morrey_sobolev_w1p_representative hd hp hu
  filter_upwards [hae] with x hx
  rw [← hx]
  exact hlinf x

end OptimizationDynamics.PDE.Elliptic.MorreySobolev
