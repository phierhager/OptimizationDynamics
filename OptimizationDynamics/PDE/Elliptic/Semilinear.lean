/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev1D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.VI.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import OptimizationDynamics.VI.StrongMonotone

/-!
# Strongly Monotone Semilinear Elliptic PDEs and Linearized Derivatives

This module establishes existence, uniqueness, Lipschitz load stability, and Fréchet
differentiability of weak solutions to strongly monotone semilinear elliptic PDEs:

1. **Abstract Hilbert-space semilinear variational equations**:
   For a coercive bounded bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` and a monotone hemicontinuous
   nonlinearity `N : V → StrongDual ℝ V`, `a y v + N y v = ℓ v` admits a unique weak solution
   `semilinearSolution` via `VI.existsUnique_isVISolution_of_isStronglyMonotoneOn`, with
   Lipschitz dependence on `ℓ` and Fréchet derivative equal to the linearized elliptic
   `solutionOperator (a + DN)` whenever `HasFDerivAt N DN y` with `0 ≤ DN h h`.
2. **Concrete arbitrary-dimension (`d = n + 1`) Nemytskii monotone elliptic PDEs** on
   `BoxH1Zero a b`: weak solutions to `-div(κ ∇y) + c₀ y + φ(y) = f` for any globally
   Lipschitz monotone `φ : ℝ → ℝ`.
3. **Concrete 1D `C¹` semilinear elliptic PDEs** on `BoxH1Zero1D α β`: via `H¹₀(α, β) ↪ L^∞`,
   any continuous monotone `φ : ℝ → ℝ` (with no growth restriction) gives a well-posed
   semilinear state map, and any `φ ∈ C¹(ℝ)` with `φ' ≥ 0` yields a Fréchet-differentiable
   Nemytskii operator and linearized state derivative `f ↦ y(f)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal

namespace OptimizationDynamics.PDE.Elliptic

section AbstractSemilinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Total nonlinear variational operator `y ↦ a y + N y` as a dual-valued map
`V → StrongDual ℝ V`. -/
def semilinearOp (a : V →L[ℝ] V →L[ℝ] ℝ) (N : V → StrongDual ℝ V) (y : V) : StrongDual ℝ V :=
  a y + N y

omit [CompleteSpace V] in
@[simp]
lemma semilinearOp_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (N : V → StrongDual ℝ V) (y v : V) :
    semilinearOp a N y v = a y v + N y v := rfl

omit [CompleteSpace V] in
/-- Adding a monotone operator `N` to a `c`-coercive bilinear form `a` preserves `c`-strong
monotonicity on `Set.univ`. -/
lemma semilinearOp_isStronglyMonotone (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ}
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) {N : V → StrongDual ℝ V}
    (hN_mono : IsMonotoneOn N univ) :
    IsStronglyMonotoneOn c (semilinearOp a N) univ := by
  intro x _ y _
  have ha := hco (x - y)
  have hm := hN_mono (mem_univ x) (mem_univ y)
  simp only [sub_apply, semilinearOp_apply] at hm ⊢
  have hlin : a x (x - y) - a y (x - y) = a (x - y) (x - y) := by
    rw [← sub_apply, ← map_sub]
  have hsq : c * ‖x - y‖ ^ 2 = c * ‖x - y‖ * ‖x - y‖ := by ring
  linarith

omit [CompleteSpace V] in
/-- A bounded bilinear form plus a hemicontinuous nonlinearity is hemicontinuous on `Set.univ`. -/
lemma semilinearOp_isHemicontinuous (a : V →L[ℝ] V →L[ℝ] ℝ) {N : V → StrongDual ℝ V}
    (hN_hemi : VI.IsHemicontinuousOn N univ) :
    VI.IsHemicontinuousOn (semilinearOp a N) univ := by
  intro x hx y hy
  change ContinuousWithinAt
    (fun t : ℝ ↦ a (x + t • (y - x)) (y - x) + N (x + t • (y - x)) (y - x)) (Ioc 0 1) 0
  have ha_cont : Continuous (fun t : ℝ ↦ a (x + t • (y - x)) (y - x)) := by
    have h1 : Continuous fun t : ℝ ↦ x + t • (y - x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((ContinuousLinearMap.apply ℝ ℝ (y - x)).continuous.comp a.continuous).comp h1
  exact ha_cont.continuousWithinAt.add (hN_hemi hx hy)

lemma semilinear_existsUnique (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ : StrongDual ℝ V) :
    ∃! y : V, VI.IsVISolution (fun z ↦ semilinearOp a N z - ℓ) univ y :=
  VI.existsUnique_isVISolution_of_isStronglyMonotoneOn convex_univ isClosed_univ univ_nonempty
    hc ((semilinearOp_isStronglyMonotone a hco hN_mono).sub_const ℓ)
    ((semilinearOp_isHemicontinuous a hN_hemi).sub_const ℓ)

/-- Constructed unique weak solution to the strongly monotone semilinear variational equation
`∀ v, a y v + N y v = ℓ v`. -/
def semilinearSolution (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ : StrongDual ℝ V) : V :=
  Classical.choose (semilinear_existsUnique a hc hco N hN_mono hN_hemi ℓ).exists

/-- The constructed semilinear state satisfies `a y v + N y v = ℓ v` for every test `v`. -/
@[main_result, folklore]
theorem semilinearSolution_spec (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ : StrongDual ℝ V) (v : V) :
    a (semilinearSolution a hc hco N hN_mono hN_hemi ℓ) v +
      N (semilinearSolution a hc hco N hN_mono hN_hemi ℓ) v = ℓ v := by
  have hvi := Classical.choose_spec (semilinear_existsUnique a hc hco N hN_mono hN_hemi ℓ).exists
  have hzero : semilinearOp a N (semilinearSolution a hc hco N hN_mono hN_hemi ℓ) - ℓ = 0 :=
    VI.isVISolution_univ_iff.mp hvi
  simpa [sub_eq_zero] using congrArg (fun f : StrongDual ℝ V ↦ f v) hzero

/-- Any solution of `∀ v, a y v + N y v = ℓ v` coincides with `semilinearSolution`. -/
theorem semilinearSolution_unique (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    {ℓ : StrongDual ℝ V} {y : V} (hy : ∀ v, a y v + N y v = ℓ v) :
    y = semilinearSolution a hc hco N hN_mono hN_hemi ℓ := by
  have hvi_y : VI.IsVISolution (fun z ↦ semilinearOp a N z - ℓ) univ y :=
    VI.isVISolution_univ_iff.mpr (by ext v; simp [hy v])
  have hvi_sol := Classical.choose_spec
    (semilinear_existsUnique a hc hco N hN_mono hN_hemi ℓ).exists
  exact hvi_y.eq_of_isStronglyMonotoneOn hc
    ((semilinearOp_isStronglyMonotone a hco hN_mono).sub_const ℓ) hvi_sol

/-- Inverse-coercivity Lipschitz load stability of the semilinear weak solution map. -/
theorem semilinearSolution_lipschitz (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ₁ ℓ₂ : StrongDual ℝ V) :
    ‖semilinearSolution a hc hco N hN_mono hN_hemi ℓ₁ -
      semilinearSolution a hc hco N hN_mono hN_hemi ℓ₂‖ ≤ c⁻¹ * ‖ℓ₁ - ℓ₂‖ := by
  have h1 := Classical.choose_spec (semilinear_existsUnique a hc hco N hN_mono hN_hemi ℓ₁).exists
  have h2 := Classical.choose_spec (semilinear_existsUnique a hc hco N hN_mono hN_hemi ℓ₂).exists
  exact h1.norm_sub_le_load_difference h2 hc (semilinearOp_isStronglyMonotone a hco hN_mono)

/-- **Linearized Fréchet derivative of strongly monotone semilinear PDE solution maps**:
if `HasFDerivAt N DN y₀` at `y₀ = S ℓ₀` with positive semidefinite linearization
`∀ h, 0 ≤ DN h h`, then `S` is Fréchet differentiable at `ℓ₀` with derivative
`solutionOperator (a + DN)`. -/
@[main_result, folklore]
theorem hasFDerivAt_semilinearSolution (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ₀ : StrongDual ℝ V) (DN : V →L[ℝ] StrongDual ℝ V)
    (hDN_pos : ∀ h : V, 0 ≤ DN h h)
    (hN_deriv : HasFDerivAt N DN (semilinearSolution a hc hco N hN_mono hN_hemi ℓ₀)) :
    let ha_lin : IsCoercive (a + DN) := ⟨c, hc, fun v ↦ by
      change c * ‖v‖ * ‖v‖ ≤ a v v + DN v v
      linarith [hco v, hDN_pos v]⟩
    HasFDerivAt (semilinearSolution a hc hco N hN_mono hN_hemi)
      (solutionOperator (a + DN) ha_lin) ℓ₀ := by
  intro ha_lin
  set S := semilinearSolution a hc hco N hN_mono hN_hemi
  set y₀ := S ℓ₀
  set L := solutionOperator (a + DN) ha_lin
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hN_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hN_deriv)
    (c := c ^ 2 * ε) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hN_o
  refine Metric.mem_nhds_iff.mpr ⟨c * δ, mul_pos hc hδ_pos, fun h hh ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hh
  set d := S (ℓ₀ + h) - y₀
  have hd_le : ‖d‖ ≤ c⁻¹ * ‖h‖ := by
    simpa only [d, add_sub_cancel_left] using
      semilinearSolution_lipschitz a hc hco N hN_mono hN_hemi (ℓ₀ + h) ℓ₀
  have hd_ball : d ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖d‖ ≤ c⁻¹ * ‖h‖ := hd_le
      _ < c⁻¹ * (c * δ) := mul_lt_mul_of_pos_left hh (inv_pos.mpr hc)
      _ = δ := by field_simp [hc.ne']
  have hrem := hδ hd_ball
  rw [Set.mem_ofPred_eq, add_sub_cancel] at hrem
  dsimp only [y₀, d] at hrem ⊢
  set e := d - L h
  have hpair : a e e + DN e e = -(N (S (ℓ₀ + h)) - N y₀ - DN d) e := by
    have hs1 := semilinearSolution_spec a hc hco N hN_mono hN_hemi (ℓ₀ + h) e
    have hs0 := semilinearSolution_spec a hc hco N hN_mono hN_hemi ℓ₀ e
    have hsl := solutionOperator_spec (a + DN) ha_lin h e
    change a (L h) e + DN (L h) e = h e at hsl
    have ha_e : a e e = a (S (ℓ₀ + h)) e - a y₀ e - a (L h) e := by
      change a (S (ℓ₀ + h) - y₀ - L h) e = _
      simp only [map_sub, sub_apply]
    have hdn_e : DN e e = DN d e - DN (L h) e := by
      change DN (d - L h) e = _
      simp only [map_sub, sub_apply]
    simp only [sub_apply, add_apply] at hs1 ⊢
    linarith
  have hco_e : c * ‖e‖ * ‖e‖ ≤ a e e + DN e e := by linarith [hco e, hDN_pos e]
  have hrhs_e : -(N (S (ℓ₀ + h)) - N y₀ - DN d) e ≤
      ‖N (S (ℓ₀ + h)) - N y₀ - DN d‖ * ‖e‖ := by
    simpa only [neg_apply, norm_neg] using
      (le_abs_self _).trans ((-(N (S (ℓ₀ + h)) - N y₀ - DN d)).le_opNorm e)
  have hce : c * ‖e‖ ≤ ‖N (S (ℓ₀ + h)) - N y₀ - DN d‖ := by
    by_cases he0 : ‖e‖ = 0
    · rw [he0, mul_zero]; exact norm_nonneg _
    · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
      nlinarith
  have hfinal : c * ‖e‖ ≤ c * (ε * ‖h‖) :=
    calc c * ‖e‖ ≤ ‖N (S (ℓ₀ + h)) - N y₀ - DN d‖ := hce
      _ ≤ c ^ 2 * ε * ‖d‖ := hrem
      _ ≤ c ^ 2 * ε * (c⁻¹ * ‖h‖) := mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = c * (ε * ‖h‖) := by field_simp [hc.ne']
  have he_bnd : ‖e‖ ≤ ε * ‖h‖ := by nlinarith [hc]
  exact he_bnd

end AbstractSemilinear

section CoerciveHelper

/-- Coercivity constant extracted from an `IsCoercive` witness. -/
def coerciveConst {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) : ℝ :=
  Classical.choose ha

lemma coerciveConst_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) : 0 < coerciveConst a ha :=
  (Classical.choose_spec ha).1

lemma coerciveConst_spec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) (v : V) :
    coerciveConst a ha * ‖v‖ * ‖v‖ ≤ a v v :=
  (Classical.choose_spec ha).2 v

end CoerciveHelper

section BoxSemilinear

variable {n : ℕ} (a b : Fin (n + 1) → ℝ)

lemma memLp_nemytskii (φ : ℝ → ℝ) {K : ℝ≥0} (hφ_lip : LipschitzWith K φ)
    (u : BoxH1Zero a b) :
    MemLp (fun x ↦ φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x)) 2 (boxMeasure a b) := by
  have hg : MemLp (fun x ↦ |φ 0| + (K : ℝ) * |(h1ZeroVal a b u : BoxSpace n → ℝ) x|)
      2 (boxMeasure a b) :=
    (memLp_const |φ 0|).add ((Lp.memLp (h1ZeroVal a b u)).norm.const_mul (K : ℝ))
  refine hg.mono' (hφ_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
  filter_upwards with x
  have h1 : |φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x) - φ 0| ≤
      (K : ℝ) * |(h1ZeroVal a b u : BoxSpace n → ℝ) x| := by
    simpa [Real.dist_eq, sub_zero] using hφ_lip.dist_le_mul ((h1ZeroVal a b u : BoxSpace n → ℝ) x) 0
  have h2 : |φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x)| ≤
      |φ 0| + (K : ℝ) * |(h1ZeroVal a b u : BoxSpace n → ℝ) x| := by
    linarith [abs_sub_abs_le_abs_sub (φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x)) (φ 0)]
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg K.2 (abs_nonneg _)))] using h2

/-- Nemytskii `L²(Ω)` element `x ↦ φ(u(x))` for `u : BoxH1Zero a b`. -/
def nemytskiiLp (φ : ℝ → ℝ) {K : ℝ≥0} (hφ_lip : LipschitzWith K φ)
    (u : BoxH1Zero a b) : Lp ℝ 2 (boxMeasure a b) :=
  (memLp_nemytskii a b φ hφ_lip u).toLp (fun x ↦ φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x))

/-- Nemytskii nonlinear dual operator `u ↦ (v ↦ ∫_Ω φ(u) v dx)` on `BoxH1Zero a b`. -/
def nemytskiiDual (φ : ℝ → ℝ) {K : ℝ≥0} (hφ_lip : LipschitzWith K φ)
    (u : BoxH1Zero a b) : StrongDual ℝ (BoxH1Zero a b) :=
  h1ZeroL2Dual a b (nemytskiiLp a b φ hφ_lip u)

lemma nemytskiiDual_monotone (φ : ℝ → ℝ) {K : ℝ≥0} (hφ_lip : LipschitzWith K φ)
    (hφ_mono : Monotone φ) :
    IsMonotoneOn (nemytskiiDual a b φ hφ_lip) univ := by
  intro u _ v _
  rw [sub_apply]
  dsimp only [nemytskiiDual]
  rw [h1ZeroL2Dual_apply, h1ZeroL2Dual_apply, ← inner_sub_left, (h1ZeroVal a b).map_sub u v,
    L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_sub (nemytskiiLp a b φ hφ_lip u) (nemytskiiLp a b φ hφ_lip v),
    (memLp_nemytskii a b φ hφ_lip u).coeFn_toLp,
    (memLp_nemytskii a b φ hφ_lip v).coeFn_toLp,
    Lp.coeFn_sub (h1ZeroVal a b u) (h1ZeroVal a b v)] with x hfn hu hv huv
  dsimp only [nemytskiiLp] at hfn hu hv ⊢
  change 0 ≤ ⟪_, _⟫_ℝ
  rw [hfn, huv, Pi.sub_apply, Pi.sub_apply, hu, hv]
  have hdiff : ((h1ZeroVal a b u : BoxSpace n → ℝ) x - (h1ZeroVal a b v : BoxSpace n → ℝ) x) *
      (φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x) - φ ((h1ZeroVal a b v : BoxSpace n → ℝ) x)) =
      ⟪φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x) - φ ((h1ZeroVal a b v : BoxSpace n → ℝ) x),
        (h1ZeroVal a b u : BoxSpace n → ℝ) x - (h1ZeroVal a b v : BoxSpace n → ℝ) x⟫_ℝ := by
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [← hdiff]
  rcases le_total ((h1ZeroVal a b u : BoxSpace n → ℝ) x)
      ((h1ZeroVal a b v : BoxSpace n → ℝ) x) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hφ_mono hle))
  · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hφ_mono hle))

lemma h1ZeroVal_norm_le (u : BoxH1Zero a b) : ‖h1ZeroVal a b u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [boxH1Zero_norm_sq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

lemma nemytskiiDual_lipschitz (φ : ℝ → ℝ) {K : ℝ≥0} (hφ_lip : LipschitzWith K φ) :
    LipschitzWith K (nemytskiiDual a b φ hφ_lip) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h_dual : ‖nemytskiiDual a b φ hφ_lip u - nemytskiiDual a b φ hφ_lip v‖ ≤
      ‖nemytskiiLp a b φ hφ_lip u - nemytskiiLp a b φ hφ_lip v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    simp only [sub_apply, nemytskiiDual, h1ZeroL2Dual_apply, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1ZeroVal_norm_le a b w)
      (norm_nonneg _))
  have h_lp : ‖nemytskiiLp a b φ hφ_lip u - nemytskiiLp a b φ hφ_lip v‖ ≤
      (K : ℝ) * ‖h1ZeroVal a b u - h1ZeroVal a b v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.2 (norm_nonneg _))).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow,
      ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _) ?_
    filter_upwards [(memLp_nemytskii a b φ hφ_lip u).coeFn_toLp,
      (memLp_nemytskii a b φ hφ_lip v).coeFn_toLp,
      Lp.coeFn_sub (nemytskiiLp a b φ hφ_lip u) (nemytskiiLp a b φ hφ_lip v),
      Lp.coeFn_sub (h1ZeroVal a b u) (h1ZeroVal a b v)] with x hu hv hsub hval
    dsimp only [nemytskiiLp] at hu hv hsub ⊢
    rw [hsub, Pi.sub_apply, hu, hv, hval, Pi.sub_apply]
    have hd : |φ ((h1ZeroVal a b u : BoxSpace n → ℝ) x) -
        φ ((h1ZeroVal a b v : BoxSpace n → ℝ) x)| ≤
        (K : ℝ) * |(h1ZeroVal a b u : BoxSpace n → ℝ) x - (h1ZeroVal a b v : BoxSpace n → ℝ) x| :=
      hφ_lip.dist_le_mul _ _
    have hd_sq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg K.2 (abs_nonneg _))).mpr hd
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hd_sq, mul_pow (K : ℝ)
      |(h1ZeroVal a b u : BoxSpace n → ℝ) x - (h1ZeroVal a b v : BoxSpace n → ℝ) x| 2]
  have h_val : ‖h1ZeroVal a b u - h1ZeroVal a b v‖ ≤ ‖u - v‖ := by
    rw [← map_sub]; exact h1ZeroVal_norm_le a b (u - v)
  exact h_dual.trans (h_lp.trans (mul_le_mul_of_nonneg_left h_val K.2))

/-- Constructed weak solution to `-div(κ ∇y) + c₀ y + φ(y) = f` on `BoxH1Zero a b` in
arbitrary dimension `d = n + 1` for globally Lipschitz monotone `φ : ℝ → ℝ`. -/
def boxSemilinearDirichletSolution (hab : ∀ j, a j < b j)
    (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ)
    (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
    (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
    {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
    (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
    (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
    (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
    (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
    (φ : ℝ → ℝ) {K : ℝ≥0} (hφ_lip : LipschitzWith K φ) (hφ_mono : Monotone φ)
    (f : Lp ℝ 2 (boxMeasure a b)) : BoxH1Zero a b :=
  let hco := ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
    hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd
  semilinearSolution
    (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (coerciveConst_pos _ hco) (coerciveConst_spec _ hco)
    (nemytskiiDual a b φ hφ_lip)
    (nemytskiiDual_monotone a b φ hφ_lip hφ_mono)
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskiiDual_lipschitz a b φ hφ_lip).continuous.continuousOn)
    (h1ZeroL2Dual a b f)

/-- Weak PDE characterization of `boxSemilinearDirichletSolution`. -/
@[main_result, folklore]
theorem boxSemilinearDirichletSolution_spec (hab : ∀ j, a j < b j)
    (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ)
    (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
    (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
    {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
    (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
    (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
    (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
    (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
    (φ : ℝ → ℝ) {K : ℝ≥0} (hφ_lip : LipschitzWith K φ) (hφ_mono : Monotone φ)
    (f : Lp ℝ 2 (boxMeasure a b)) (v : BoxH1Zero a b) :
    let y := boxSemilinearDirichletSolution a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd φ hφ_lip hφ_mono f
    ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd y v +
      nemytskiiDual a b φ hφ_lip y v = ⟪f, h1ZeroVal a b v⟫_ℝ := by
  let form := ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd
  let hco := ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
    hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd
  exact semilinearSolution_spec form (coerciveConst_pos form hco) (coerciveConst_spec form hco)
    (nemytskiiDual a b φ hφ_lip) (nemytskiiDual_monotone a b φ hφ_lip hφ_mono)
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskiiDual_lipschitz a b φ hφ_lip).continuous.continuousOn)
    (h1ZeroL2Dual a b f) v

end BoxSemilinear

section OneDimC1Semilinear

/-- Continuous representative of `u : BoxH1Zero1D α β` composed with `φ : ℝ → ℝ` on `ℝ`, extended
constantly outside `[α, β]` via `projIcc`. -/
def nemytskii1DContFun (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (u : BoxH1Zero1D α β) (t : ℝ) : ℝ :=
  φ ((h1ZeroToBCF α β hαβ.le u) (projIcc α β hαβ.le t))

lemma continuous_nemytskii1DContFun (α β : ℝ) (hαβ : α < β) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (u : BoxH1Zero1D α β) : Continuous (nemytskii1DContFun α β hαβ φ u) :=
  hφ.comp ((h1ZeroToBCF α β hαβ.le u).continuous.comp continuous_projIcc)

/-- Concrete `L²(Ω)` element realizing `φ(u)` for ANY continuous `φ : ℝ → ℝ`
on `BoxH1Zero1D α β`. -/
def nemytskii1DLp (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (u : BoxH1Zero1D α β) : Lp ℝ 2 (boxMeasure (const1 α) (const1 β)) :=
  (boxToIntervalL2 α β).symm
    ((memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ u)).toLp
      (nemytskii1DContFun α β hαβ φ u))

/-- Concrete dual Nemytskii operator `BoxH1Zero1D α β → StrongDual ℝ (BoxH1Zero1D α β)` for any
continuous `φ : ℝ → ℝ`, requiring no global growth bound. -/
def nemytskii1DDual (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (u : BoxH1Zero1D α β) : StrongDual ℝ (BoxH1Zero1D α β) :=
  h1ZeroL2Dual (const1 α) (const1 β) (nemytskii1DLp α β hαβ φ hφ u)

lemma nemytskii1DDual_apply (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (u v : BoxH1Zero1D α β) :
    nemytskii1DDual α β hαβ φ hφ u v =
      ⟪(memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ u)).toLp
        (nemytskii1DContFun α β hαβ φ u), h1ZeroVal1D α β v⟫_ℝ := by
  simp only [nemytskii1DDual, h1ZeroL2Dual_apply, nemytskii1DLp]
  change ⟪(boxToIntervalL2 α β).symm _, h1ZeroVal (const1 α) (const1 β) v⟫_ℝ = _
  rw [← boxToIntervalL2_inner α β, (boxToIntervalL2 α β).apply_symm_apply]; rfl

lemma nemytskii1DDual_monotone (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hφ_mono : Monotone φ) : IsMonotoneOn (nemytskii1DDual α β hαβ φ hφ) univ := by
  intro u _ v _
  rw [sub_apply, nemytskii1DDual_apply, nemytskii1DDual_apply, ← inner_sub_left,
    (h1ZeroVal1D α β).map_sub u v, L2.inner_def]
  let gU := (memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ u)).toLp
    (nemytskii1DContFun α β hαβ φ u)
  let gV := (memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ v)).toLp
    (nemytskii1DContFun α β hαβ φ v)
  refine integral_nonneg_of_ae ?_
  filter_upwards
    [Lp.coeFn_sub gU gV,
     (memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ u)).coeFn_toLp,
     (memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ v)).coeFn_toLp,
     contRep1D_ae_eq α β hαβ u, contRep1D_ae_eq α β hαβ v,
     Lp.coeFn_sub (h1ZeroVal1D α β u) (h1ZeroVal1D α β v),
     ae_restrict_mem measurableSet_Ioo] with t hfg hfu hfv hru hrv hsub ht
  have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
  have hu_t : nemytskii1DContFun α β hαβ φ u t = φ (contRep1D α β u t) := by
    change φ ((h1ZeroToBCF α β hαβ.le u) (projIcc α β hαβ.le t)) = _; rw [hpr]; rfl
  have hv_t : nemytskii1DContFun α β hαβ φ v t = φ (contRep1D α β v t) := by
    change φ ((h1ZeroToBCF α β hαβ.le v) (projIcc α β hαβ.le t)) = _; rw [hpr]; rfl
  dsimp only [gU, gV] at hfg
  change 0 ≤ ⟪_, _⟫_ℝ
  rw [hfg, hsub, Pi.sub_apply, Pi.sub_apply, hfu, hfv, hu_t, hv_t, ← hru, ← hrv]
  have hmul : (contRep1D α β u t - contRep1D α β v t) *
      (φ (contRep1D α β u t) - φ (contRep1D α β v t)) =
      ⟪φ (contRep1D α β u t) - φ (contRep1D α β v t),
        contRep1D α β u t - contRep1D α β v t⟫_ℝ := by
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [← hmul]
  rcases le_total (contRep1D α β u t) (contRep1D α β v t) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hφ_mono hle))
  · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hφ_mono hle))

private lemma h1ZeroDeriv1D_norm_le (α β : ℝ) (u : BoxH1Zero1D α β) :
    ‖h1ZeroDeriv1D α β u‖ ≤ ‖u‖ := by
  rw [h1ZeroDeriv1D_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [boxH1Zero_norm_sq, Fin.sum_univ_one]; exact le_add_of_nonneg_left (sq_nonneg _))

lemma nemytskii1DDual_continuous (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Continuous (nemytskii1DDual α β hαβ φ hφ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  have hL : 0 < β - α := sub_pos.mpr hαβ
  let R : ℝ := √(β - α) * (‖u‖ + 1)
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous (hφ.continuousOn (s := Icc (-R) R))
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif (ε / (2 * √(β - α))) (by positivity)
  let δ : ℝ := min 1 (δ₀ / √(β - α))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hδ₀_pos (Real.sqrt_pos.mpr hL))
  refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖u + (v - u)‖ := by abel_nf
      _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le u (v - u)
      _ ≤ ‖u‖ + 1 := by linarith [hv.le, min_le_left 1 (δ₀ / √(β - α))]
  have hsub_mem : ∀ w : BoxH1Zero1D α β, ‖w‖ ≤ ‖u‖ + 1 → ∀ t ∈ Icc α β,
      contRep1D α β w t ∈ Icc (-R) R := fun w hw t ht ↦ by
    have h1 := (contRep1D_abs_le α β hαβ.le w ht).trans
      (mul_le_mul_of_nonneg_left (h1ZeroDeriv1D_norm_le α β w |>.trans hw) (Real.sqrt_nonneg _))
    exact abs_le.mp h1
  have hdiff_pt : ∀ s : Icc α β, |φ (contRep1D α β v s.1) - φ (contRep1D α β u s.1)| <
      ε / (2 * √(β - α)) := fun s ↦ by
    apply hδ₀ _ (hsub_mem v hv_norm s.1 s.2) _ (hsub_mem u (by linarith) s.1 s.2)
    rw [Real.dist_eq, contRep1D_sub α β v u s.1]
    have hsup := (contRep1D_abs_le α β hαβ.le (v - u) s.2).trans
      (mul_le_mul_of_nonneg_left (h1ZeroDeriv1D_norm_le α β (v - u)) (Real.sqrt_nonneg _))
    have h1 : √(β - α) * ‖v - u‖ < δ₀ := by
      have hlt : ‖v - u‖ < δ₀ / √(β - α) := hv.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀' (Real.sqrt_pos.mpr hL)] at hlt
    exact hsup.trans_lt h1
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_).trans_lt
    (half_lt_self hε)
  simp only [sub_apply, nemytskii1DDual_apply, ← inner_sub_left]
  have hlp_le :
      ‖(memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ v)).toLp
        (nemytskii1DContFun α β hαβ φ v) -
      (memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ u)).toLp
        (nemytskii1DContFun α β hαβ φ u)‖ ≤
      √(β - α) * (ε / (2 * √(β - α))) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ t in Ioo α β,
        ⟪(((memLp_interval_of_continuous α β
            (continuous_nemytskii1DContFun α β hαβ hφ v)).toLp
            (nemytskii1DContFun α β hαβ φ v) -
          (memLp_interval_of_continuous α β
            (continuous_nemytskii1DContFun α β hαβ hφ u)).toLp
            (nemytskii1DContFun α β hαβ φ u) : Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) t,
          (((memLp_interval_of_continuous α β
            (continuous_nemytskii1DContFun α β hαβ hφ v)).toLp
            (nemytskii1DContFun α β hαβ φ v) -
          (memLp_interval_of_continuous α β
            (continuous_nemytskii1DContFun α β hαβ hφ u)).toLp
            (nemytskii1DContFun α β hαβ φ u) : Lp ℝ 2 (intervalMeasure α β)) : ℝ → ℝ) t⟫_ℝ ≤
        ∫ _ in Ioo α β, (ε / (2 * √(β - α))) ^ 2 := by
      refine integral_mono_ae (L2.integrable_inner _ _)
        ((memLp_interval_of_continuous α β continuous_const).integrable one_le_two) ?_
      let gV := (memLp_interval_of_continuous α β
        (continuous_nemytskii1DContFun α β hαβ hφ v)).toLp (nemytskii1DContFun α β hαβ φ v)
      let gU := (memLp_interval_of_continuous α β
        (continuous_nemytskii1DContFun α β hαβ hφ u)).toLp (nemytskii1DContFun α β hαβ φ u)
      filter_upwards
        [Lp.coeFn_sub gV gU,
         (memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ v)).coeFn_toLp,
         (memLp_interval_of_continuous α β (continuous_nemytskii1DContFun α β hαβ hφ u)).coeFn_toLp,
         ae_restrict_mem measurableSet_Ioo] with t hsub hfv hfu ht
      dsimp only [gV, gU] at hsub
      rw [hsub, Pi.sub_apply, hfv, hfu, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
      have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
        projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
      have h_v : nemytskii1DContFun α β hαβ φ v t = φ (contRep1D α β v t) := by
        change φ ((h1ZeroToBCF α β hαβ.le v) (projIcc α β hαβ.le t)) = _; rw [hpr]; rfl
      have h_u : nemytskii1DContFun α β hαβ φ u t = φ (contRep1D α β u t) := by
        change φ ((h1ZeroToBCF α β hαβ.le u) (projIcc α β hαβ.le t)) = _; rw [hpr]; rfl
      rw [h_v, h_u]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
        (hdiff_pt ⟨t, Ioo_subset_Icc_self ht⟩).le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hαβ.le] at hcongr
    calc _ ≤ (β - α) * (ε / (2 * √(β - α))) ^ 2 := hcongr
      _ = (√(β - α) * (ε / (2 * √(β - α)))) ^ 2 := by rw [mul_pow, Real.sq_sqrt hL.le]
  have hw_le : ‖h1ZeroVal1D α β w‖ ≤ ‖w‖ := by
    rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le (const1 α) (const1 β) w
  have hsqrt_eq : √(β - α) * (ε / (2 * √(β - α))) = ε / 2 := by
    have hsne : √(β - α) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    field_simp
  rw [hsqrt_eq] at hlp_le
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hlp_le hw_le (norm_nonneg _) (by positivity))
where
  contRep1D_sub (α β : ℝ) (v u : BoxH1Zero1D α β) (t : ℝ) :
      contRep1D α β v t - contRep1D α β u t = contRep1D α β (v - u) t := by
    have h := contRep1D_add α β (v - u) u t
    rw [sub_add_cancel] at h
    linarith

/-- Constructed weak solution to the 1D semilinear elliptic equation `-κ y'' + c₀ y + φ(y) = f`
on `BoxH1Zero1D α β` for ANY continuous monotone `φ : ℝ → ℝ` without growth restrictions. -/
def box1DSemilinearSolution (α β κ_c c₀ : ℝ) (hαβ : α < β) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hφ_mono : Monotone φ)
    (f : Lp ℝ 2 (boxMeasure (const1 α) (const1 β))) : BoxH1Zero1D α β :=
  let hco := ellipticDirichletForm_isCoercive (const1 α) (const1 β) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  semilinearSolution
    (ellipticDirichletForm (const1 α) (const1 β) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀]))
    (coerciveConst_pos _ hco) (coerciveConst_spec _ hco)
    (nemytskii1DDual α β hαβ φ hφ)
    (nemytskii1DDual_monotone α β hαβ φ hφ hφ_mono)
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α β hαβ φ hφ).continuousOn)
    (h1ZeroL2Dual (const1 α) (const1 β) f)

/-- Weak PDE characterization of `box1DSemilinearSolution`. -/
@[main_result, folklore]
theorem box1DSemilinearSolution_spec (α β κ_c c₀ : ℝ) (hαβ : α < β) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hφ_mono : Monotone φ)
    (f : Lp ℝ 2 (boxMeasure (const1 α) (const1 β))) (v : BoxH1Zero1D α β) :
    let y := box1DSemilinearSolution α β κ_c c₀ hαβ hκ hc₀ φ hφ hφ_mono f
    κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β v⟫_ℝ +
        c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β v⟫_ℝ +
        nemytskii1DDual α β hαβ φ hφ y v =
      ⟪f, h1ZeroVal (const1 α) (const1 β) v⟫_ℝ := by
  intro y
  let a := ellipticDirichletForm (const1 α) (const1 β) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  let hco := ellipticDirichletForm_isCoercive (const1 α) (const1 β) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  have hspec := semilinearSolution_spec a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
    (nemytskii1DDual α β hαβ φ hφ) (nemytskii1DDual_monotone α β hαβ φ hφ hφ_mono)
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α β hαβ φ hφ).continuousOn)
    (h1ZeroL2Dual (const1 α) (const1 β) f) v
  change ellipticDirichletForm (const1 α) (const1 β) _ _ _ _ _ _ _ _ y v +
    nemytskii1DDual α β hαβ φ hφ y v = h1ZeroL2Dual (const1 α) (const1 β) f v at hspec
  rw [ellipticDirichletForm_apply, h1ZeroL2Dual_apply, Fin.sum_univ_one] at hspec
  have hk_eq : ⟪lpMulOp (boxMeasure (const1 α) (const1 β)) (fun _ ↦ κ_c)
      aestronglyMeasurable_const hκ.le (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (h1ZeroGrad (const1 α) (const1 β) 0 y),
      h1ZeroGrad (const1 α) (const1 β) 0 v⟫_ℝ =
      κ_c * ⟪h1ZeroDeriv1D α β y, h1ZeroDeriv1D α β v⟫_ℝ := by
    change _ = κ_c * ⟪boxToIntervalL2 α β (h1ZeroGrad (const1 α) (const1 β) 0 y),
      boxToIntervalL2 α β (h1ZeroGrad (const1 α) (const1 β) 0 v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def, ← integral_const_mul κ_c]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  have hc_eq : ⟪lpMulOp (boxMeasure (const1 α) (const1 β)) (fun _ ↦ c₀)
      aestronglyMeasurable_const hc₀ (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
      (h1ZeroVal (const1 α) (const1 β) y),
      h1ZeroVal (const1 α) (const1 β) v⟫_ℝ =
      c₀ * ⟪h1ZeroVal1D α β y, h1ZeroVal1D α β v⟫_ℝ := by
    change _ = c₀ * ⟪boxToIntervalL2 α β (h1ZeroVal (const1 α) (const1 β) y),
      boxToIntervalL2 α β (h1ZeroVal (const1 α) (const1 β) v)⟫_ℝ
    rw [boxToIntervalL2_inner, inner_lpMulOp_eq_integral, L2.inner_def, ← integral_const_mul c₀]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring)
  rw [hk_eq, hc_eq] at hspec
  exact hspec

lemma contDiff1_diff_and_contDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    Differentiable ℝ φ ∧ Continuous (deriv φ) :=
  contDiff_one_iff_deriv.mp (hφ.of_le le_rfl)

/-- Continuous linear Fréchet derivative of `nemytskii1DDual` at `y : BoxH1Zero1D α β`:
`h ↦ (v ↦ ∫_α^β φ'(y(t)) h(t) v(t) dt)`. -/
def nemytskii1DFDeriv (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    (y : BoxH1Zero1D α β) : BoxH1Zero1D α β →L[ℝ] StrongDual ℝ (BoxH1Zero1D α β) :=
  let hdrv_cont := (contDiff1_diff_and_contDeriv hφ).2
  let wy : ℝ → ℝ := fun t ↦ deriv φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t))
  have hwy_cont : Continuous wy :=
    hdrv_cont.comp ((h1ZeroToBCF α β hαβ.le y).continuous.comp continuous_projIcc)
  let M : ℝ := Classical.choose
    (isCompact_univ.exists_bound_of_continuousOn
      ((hdrv_cont.comp (h1ZeroToBCF α β hαβ.le y).continuous).continuousOn (s := univ)))
  let M_nn : ℝ := max M 0
  have hM_bnd : ∀ᵐ t ∂intervalMeasure α β, |wy t| ≤ M_nn := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
    have hbd := Classical.choose_spec
      (isCompact_univ.exists_bound_of_continuousOn
        ((hdrv_cont.comp (h1ZeroToBCF α β hαβ.le y).continuous).continuousOn (s := univ)))
      ⟨t, Ioo_subset_Icc_self ht⟩ (mem_univ _)
    change |deriv φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t))| ≤ M_nn
    rw [hpr]
    exact (Real.norm_eq_abs _ ▸ hbd).trans (le_max_left M 0)
  let mulOp : Lp ℝ 2 (intervalMeasure α β) →L[ℝ] Lp ℝ 2 (intervalMeasure α β) :=
    lpMulOp (intervalMeasure α β) wy hwy_cont.aestronglyMeasurable (le_max_right M 0) hM_bnd
  ((h1ZeroL2Dual (const1 α) (const1 β)).comp
    (boxToIntervalL2 α β).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (mulOp.comp (h1ZeroVal1D α β))

lemma nemytskii1DFDeriv_apply (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (1 : ℕ∞) φ) (y h v : BoxH1Zero1D α β) :
    nemytskii1DFDeriv α β hαβ φ hφ y h v =
      ∫ t in Ioo α β, deriv φ (contRep1D α β y t) *
        (h1ZeroVal1D α β h : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t := by
  dsimp only [nemytskii1DFDeriv, ContinuousLinearMap.coe_comp, Function.comp_apply]
  change h1ZeroL2Dual (const1 α) (const1 β) ((boxToIntervalL2 α β).symm _) v = _
  rw [h1ZeroL2Dual_apply, ← boxToIntervalL2_inner α β, (boxToIntervalL2 α β).apply_symm_apply]
  change ⟪lpMulOp (intervalMeasure α β) _ _ _ _ (h1ZeroVal1D α β h), h1ZeroVal1D α β v⟫_ℝ = _
  rw [inner_lpMulOp_eq_integral]
  refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
  have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
  change deriv φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) *
      (h1ZeroVal1D α β h : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t = _
  rw [hpr]; rfl

lemma nemytskii1DFDeriv_nonneg (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
    (y h : BoxH1Zero1D α β) : 0 ≤ nemytskii1DFDeriv α β hαβ φ hφ y h h := by
  rw [nemytskii1DFDeriv_apply]
  refine setIntegral_nonneg measurableSet_Ioo fun t _ ↦ ?_
  have hsq : deriv φ (contRep1D α β y t) * (h1ZeroVal1D α β h : ℝ → ℝ) t *
      (h1ZeroVal1D α β h : ℝ → ℝ) t =
      deriv φ (contRep1D α β y t) * ((h1ZeroVal1D α β h : ℝ → ℝ) t) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (hφ'_nn _) (sq_nonneg _)

private lemma l2_abs_mul_integral_le {μ : Measure ℝ} (f g : Lp ℝ 2 μ) :
    ∫ t, |(f : ℝ → ℝ) t| * |(g : ℝ → ℝ) t| ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fA : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun t ↦ ‖(f : ℝ → ℝ) t‖)
  let gA : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun t ↦ ‖(g : ℝ → ℝ) t‖)
  have hfA : ‖fA‖ = ‖f‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with t ht
    change ⟪(fA : ℝ → ℝ) t, (fA : ℝ → ℝ) t⟫_ℝ = _
    dsimp only [fA]; rw [ht]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
    rw [← sq, ← sq, sq_abs]
  have hgA : ‖gA‖ = ‖g‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp g).norm.coeFn_toLp] with t ht
    change ⟪(gA : ℝ → ℝ) t, (gA : ℝ → ℝ) t⟫_ℝ = _
    dsimp only [gA]; rw [ht]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
    rw [← sq, ← sq, sq_abs]
  have hin : ∫ t, |(f : ℝ → ℝ) t| * |(g : ℝ → ℝ) t| ∂μ = ⟪fA, gA⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with t htf htg
    change _ = ⟪(fA : ℝ → ℝ) t, (gA : ℝ → ℝ) t⟫_ℝ
    dsimp only [fA, gA]; rw [htf, htg]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs, mul_comm]
  rw [hin, ← hfA, ← hgA]
  exact real_inner_le_norm fA gA

/-- **Concrete 1D `C¹` Nemytskii Fréchet differentiability**: for any `φ ∈ C¹(ℝ)`,
`nemytskii1DDual : H¹₀(α, β) → H⁻¹(α, β)` is Fréchet differentiable everywhere with
derivative `nemytskii1DFDeriv`. -/
@[main_result, folklore]
theorem hasFDerivAt_nemytskii1DDual (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (1 : ℕ∞) φ) (y : BoxH1Zero1D α β) :
    let hφ_cont := (contDiff1_diff_and_contDeriv hφ).1.continuous
    HasFDerivAt (nemytskii1DDual α β hαβ φ hφ_cont)
      (nemytskii1DFDeriv α β hαβ φ hφ y) y := by
  intro hφ_cont
  have hdiff := (contDiff1_diff_and_contDeriv hφ).1
  have hdrv_cont := (contDiff1_diff_and_contDeriv hφ).2
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hL : 0 < β - α := sub_pos.mpr hαβ
  let B : ℝ := √(β - α) * ‖y‖
  let R : ℝ := B + 1
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    (hdrv_cont.continuousOn (s := Icc (-R) R))
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif ε hε
  let δ : ℝ := min (1 / √(β - α)) (δ₀ / √(β - α))
  have hδ_pos : 0 < δ := lt_min (div_pos one_pos (Real.sqrt_pos.mpr hL))
    (div_pos hδ₀_pos (Real.sqrt_pos.mpr hL))
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_linf : ∀ t ∈ Icc α β, |contRep1D α β h t| < min 1 δ₀ := fun t ht ↦ by
    have h1 := (contRep1D_abs_le α β hαβ.le h ht).trans
      (mul_le_mul_of_nonneg_left (h1ZeroDeriv1D_norm_le α β h) (Real.sqrt_nonneg _))
    have h2 : √(β - α) * ‖h‖ < min 1 δ₀ := by
      rw [lt_min_iff]
      constructor
      · have := hh.trans_le (min_le_left _ _)
        rwa [lt_div_iff₀' (Real.sqrt_pos.mpr hL)] at this
      · have := hh.trans_le (min_le_right _ _)
        rwa [lt_div_iff₀' (Real.sqrt_pos.mpr hL)] at this
    exact h1.trans_lt h2
  have hy_linf : ∀ t ∈ Icc α β, |contRep1D α β y t| ≤ B := fun t ht ↦
    (contRep1D_abs_le α β hαβ.le y ht).trans
      (mul_le_mul_of_nonneg_left (h1ZeroDeriv1D_norm_le α β y) (Real.sqrt_nonneg _))
  have hpt_rem : ∀ t ∈ Ioo α β,
      |φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
          deriv φ (contRep1D α β y t) * contRep1D α β h t| ≤
        ε * |contRep1D α β h t| := fun t ht ↦ by
    have ht_icc := Ioo_subset_Icc_self ht
    set a := contRep1D α β y t
    set d := contRep1D α β h t
    have hsum_rep : contRep1D α β (y + h) t = a + d := contRep1D_add α β y h t
    rw [hsum_rep]
    let g : ℝ → ℝ := fun s ↦ φ (a + s * d)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (deriv φ (a + s * d) * d) s := fun s ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ a + r * d) d s := by
        have h := (hasDerivAt_const s a).add ((hasDerivAt_id s).mul_const d)
        exact h.congr_deriv (by simp)
      exact (hdiff (a + s * d)).hasDerivAt.comp s hlin
    have hg_cont_drv : Continuous fun s : ℝ ↦ deriv φ (a + s * d) * d :=
      (hdrv_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hg_deriv s) (hg_cont_drv.intervalIntegrable (μ := volume) 0 1)
    have hg_sub : φ (a + d) - φ a = ∫ s in (0 : ℝ)..1, deriv φ (a + s * d) * d := by
      simpa [g] using hftc.symm
    have hlin_int : deriv φ a * d = ∫ _ in (0 : ℝ)..1, deriv φ a * d := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hcomb : φ (a + d) - φ a - deriv φ a * d =
        ∫ s in (0 : ℝ)..1, (deriv φ (a + s * d) - deriv φ a) * d := by
      rw [hg_sub, hlin_int, ← intervalIntegral.integral_sub
        (hg_cont_drv.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const]
      exact intervalIntegral.integral_congr (μ := volume) fun s _ ↦ by ring
    rw [hcomb]
    have habs_int : |∫ s in (0 : ℝ)..1, (deriv φ (a + s * d) - deriv φ a) * d| ≤
        ∫ s in (0 : ℝ)..1, |(deriv φ (a + s * d) - deriv φ a) * d| :=
      intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
    have hmono : ∫ s in (0 : ℝ)..1, |(deriv φ (a + s * d) - deriv φ a) * d| ≤
        ∫ _ in (0 : ℝ)..1, ε * |d| := by
      have hcont_int : Continuous fun s : ℝ ↦ |(deriv φ (a + s * d) - deriv φ a) * d| :=
        ((hdrv_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
          continuous_const).mul continuous_const |>.abs
      refine intervalIntegral.integral_mono_on zero_le_one (hcont_int.intervalIntegrable 0 1)
        intervalIntegrable_const fun s hs ↦ ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg d)
      have hd_lt := hh_linf t ht_icc
      have ha_le := hy_linf t ht_icc
      have h_in_1 : a ∈ Icc (-R) R :=
        abs_le.mp (ha_le.trans (le_add_of_nonneg_right zero_le_one))
      have h_in_2 : a + s * d ∈ Icc (-R) R := by
        rw [mem_Icc]
        have hs01 : |s * d| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg d) hs.2).trans
            (hd_lt.le.trans (min_le_left 1 δ₀))
        have ha_ab := abs_le.mp ha_le
        have hsd_ab := abs_le.mp hs01
        exact ⟨by linarith, by linarith⟩
      refine (hδ₀ _ h_in_2 _ h_in_1 ?_).le
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg d) hs.2).trans_lt (hd_lt.trans_le (min_le_right _ _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    exact habs_int.trans hmono
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg h)) fun v ↦ ?_
  simp only [sub_apply, nemytskii1DDual_apply, nemytskii1DFDeriv_apply]
  have hrhs_int : (⟪(memLp_interval_of_continuous α β
        (continuous_nemytskii1DContFun α β hαβ hφ_cont (y + h))).toLp
        (nemytskii1DContFun α β hαβ φ (y + h)), h1ZeroVal1D α β v⟫_ℝ -
      ⟪(memLp_interval_of_continuous α β
        (continuous_nemytskii1DContFun α β hαβ hφ_cont y)).toLp
        (nemytskii1DContFun α β hαβ φ y), h1ZeroVal1D α β v⟫_ℝ -
      ∫ t in Ioo α β, deriv φ (contRep1D α β y t) *
        (h1ZeroVal1D α β h : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t) =
      ∫ t in Ioo α β,
        (φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
          deriv φ (contRep1D α β y t) * contRep1D α β h t) * (h1ZeroVal1D α β v : ℝ → ℝ) t := by
    let gYH := (memLp_interval_of_continuous α β
      (continuous_nemytskii1DContFun α β hαβ hφ_cont (y + h))).toLp
      (nemytskii1DContFun α β hαβ φ (y + h))
    let gY := (memLp_interval_of_continuous α β
      (continuous_nemytskii1DContFun α β hαβ hφ_cont y)).toLp
      (nemytskii1DContFun α β hαβ φ y)
    have h1_int : Integrable (fun t ↦
        (φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t)) *
          (h1ZeroVal1D α β v : ℝ → ℝ) t) (intervalMeasure α β) := by
      have hlp := (Lp.memLp (gYH - gY)).integrable_mul (Lp.memLp (h1ZeroVal1D α β v))
      refine hlp.congr ?_
      filter_upwards [Lp.coeFn_sub gYH gY,
        (memLp_interval_of_continuous α β
          (continuous_nemytskii1DContFun α β hαβ hφ_cont (y + h))).coeFn_toLp,
        (memLp_interval_of_continuous α β
          (continuous_nemytskii1DContFun α β hαβ hφ_cont y)).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t hsub h1 h2 ht
      have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
        projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
      have ha1 : nemytskii1DContFun α β hαβ φ (y + h) t = φ (contRep1D α β (y + h) t) := by
        change φ ((h1ZeroToBCF α β hαβ.le (y + h)) (projIcc α β hαβ.le t)) = _; rw [hpr]; rfl
      have ha2 : nemytskii1DContFun α β hαβ φ y t = φ (contRep1D α β y t) := by
        change φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) = _; rw [hpr]; rfl
      dsimp only [gYH, gY] at hsub ⊢
      rw [Pi.mul_apply, hsub, Pi.sub_apply, h1, h2, ha1, ha2]
    have h2_int : Integrable (fun t ↦ deriv φ (contRep1D α β y t) *
        (h1ZeroVal1D α β h : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t) (intervalMeasure α β) := by
      have hmem_wy : MemLp (fun t ↦ deriv φ ((h1ZeroToBCF α β hαβ.le y)
          (projIcc α β hαβ.le t))) ∞ (intervalMeasure α β) := by
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
          ((hdrv_cont.comp (h1ZeroToBCF α β hαβ.le y).continuous).continuousOn (s := univ))
        refine MemLp.of_bound (hdrv_cont.comp ((h1ZeroToBCF α β hαβ.le y).continuous.comp
          continuous_projIcc)).aestronglyMeasurable (max C 0) ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun t ht ↦ ?_
        have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
          projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
        change ‖deriv φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t))‖ ≤ max C 0
        rw [hpr]
        exact (hC ⟨t, Ioo_subset_Icc_self ht⟩ (mem_univ _)).trans (le_max_left C 0)
      have hmem_prod_lp : MemLp (fun t ↦ deriv φ ((h1ZeroToBCF α β hαβ.le y)
            (projIcc α β hαβ.le t)) * (h1ZeroVal1D α β h : ℝ → ℝ) t)
          2 (intervalMeasure α β) :=
        hmem_wy.mul (Lp.memLp (h1ZeroVal1D α β h))
      have hmem_prod := hmem_prod_lp.integrable_mul (Lp.memLp (h1ZeroVal1D α β v))
      refine hmem_prod.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
        projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
      change deriv φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) * _ * _ = _
      rw [hpr]; rfl
    have h_eq1 : ⟪gYH - gY, h1ZeroVal1D α β v⟫_ℝ =
        ∫ t in Ioo α β,
          (φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t)) *
            (h1ZeroVal1D α β v : ℝ → ℝ) t := by
      rw [L2.inner_def]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_sub gYH gY),
        (ae_restrict_iff' measurableSet_Ioo).mp
          (memLp_interval_of_continuous α β
            (continuous_nemytskii1DContFun α β hαβ hφ_cont (y + h))).coeFn_toLp,
        (ae_restrict_iff' measurableSet_Ioo).mp
          (memLp_interval_of_continuous α β
            (continuous_nemytskii1DContFun α β hαβ hφ_cont y)).coeFn_toLp] with
          t hsub h1 h2 ht
      have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
        projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
      have ha1 : nemytskii1DContFun α β hαβ φ (y + h) t =
          φ (contRep1D α β (y + h) t) := by
        change φ ((h1ZeroToBCF α β hαβ.le (y + h)) (projIcc α β hαβ.le t)) = _
        rw [hpr]; rfl
      have ha2 : nemytskii1DContFun α β hαβ φ y t = φ (contRep1D α β y t) := by
        change φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) = _
        rw [hpr]; rfl
      dsimp only [gYH, gY] at hsub
      rw [hsub ht, Pi.sub_apply, h1 ht, h2 ht, ha1, ha2]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
    rw [← inner_sub_left, h_eq1, ← integral_sub h1_int h2_int]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (contRep1D_ae_eq α β hαβ h)]
      with t hth ht
    rw [← hth ht]; ring
  rw [hrhs_int]
  have hint_abs : Integrable (fun t ↦
      |(φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
          deriv φ (contRep1D α β y t) * contRep1D α β h t) *
        (h1ZeroVal1D α β v : ℝ → ℝ) t|) (intervalMeasure α β) := by
    have hmem_e : MemLp (fun t ↦ ε * |contRep1D α β h t|) 2 (intervalMeasure α β) :=
      ((Lp.memLp (h1ZeroVal1D α β h)).norm.const_mul ε).ae_eq (by
        filter_upwards [contRep1D_ae_eq α β hαβ h] with t ht
        simp [Real.norm_eq_abs, ht])
    have hmem_rem : MemLp (fun t ↦
        φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
          deriv φ (contRep1D α β y t) * contRep1D α β h t) 2 (intervalMeasure α β) := by
      refine hmem_e.mono' ?_ ?_
      · have hcont : Continuous (fun t ↦
            φ ((h1ZeroToBCF α β hαβ.le (y + h)) (projIcc α β hαβ.le t)) -
            φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) -
            deriv φ ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) *
              ((h1ZeroToBCF α β hαβ.le h) (projIcc α β hαβ.le t))) :=
          ((hφ_cont.comp ((h1ZeroToBCF α β hαβ.le (y + h)).continuous.comp continuous_projIcc)).sub
            (hφ_cont.comp ((h1ZeroToBCF α β hαβ.le y).continuous.comp continuous_projIcc))).sub
            ((hdrv_cont.comp ((h1ZeroToBCF α β hαβ.le y).continuous.comp continuous_projIcc)).mul
              ((h1ZeroToBCF α β hαβ.le h).continuous.comp continuous_projIcc))
        refine hcont.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
          projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
        have ha1 : (h1ZeroToBCF α β hαβ.le (y + h)) (projIcc α β hαβ.le t) =
            contRep1D α β (y + h) t := by rw [hpr]; rfl
        have ha2 : (h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t) =
            contRep1D α β y t := by rw [hpr]; rfl
        have ha3 : (h1ZeroToBCF α β hαβ.le h) (projIcc α β hαβ.le t) =
            contRep1D α β h t := by rw [hpr]; rfl
        rw [ha1, ha2, ha3]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simp only [Real.norm_eq_abs]
        exact hpt_rem t ht
    exact (hmem_rem.integrable_mul (Lp.memLp (h1ZeroVal1D α β v))).abs
  have hint_bnd : Integrable (fun t ↦ ε * |(h1ZeroVal1D α β h : ℝ → ℝ) t| *
      |(h1ZeroVal1D α β v : ℝ → ℝ) t|) (intervalMeasure α β) := by
    have hmul := ((Lp.memLp (h1ZeroVal1D α β h)).norm.const_mul ε).integrable_mul
      (Lp.memLp (h1ZeroVal1D α β v)).norm
    exact hmul.congr (Eventually.of_forall fun t ↦ by
      simp only [Pi.mul_apply, Real.norm_eq_abs])
  have hle_int : ∫ t in Ioo α β,
      |(φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
          deriv φ (contRep1D α β y t) * contRep1D α β h t) * (h1ZeroVal1D α β v : ℝ → ℝ) t| ≤
      ∫ t in Ioo α β, ε * |(h1ZeroVal1D α β h : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t| := by
    refine integral_mono_ae hint_abs hint_bnd ?_
    filter_upwards [contRep1D_ae_eq α β hαβ h, ae_restrict_mem measurableSet_Ioo] with t hth ht
    rw [abs_mul, ← hth]
    exact mul_le_mul_of_nonneg_right (hpt_rem t ht) (abs_nonneg _)
  have hcs : ∫ t in Ioo α β, ε * |(h1ZeroVal1D α β h : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t| ≤
      ε * ‖h‖ * ‖v‖ := by
    have h_l2 : ∫ t in Ioo α β, |(h1ZeroVal1D α β h : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t| ≤
        ‖h1ZeroVal1D α β h‖ * ‖h1ZeroVal1D α β v‖ :=
      l2_abs_mul_integral_le (h1ZeroVal1D α β h) (h1ZeroVal1D α β v)
    have heq_mul :
        ∫ t in Ioo α β, ε * |(h1ZeroVal1D α β h : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t| =
        ε * ∫ t in Ioo α β, |(h1ZeroVal1D α β h : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t| := by
      rw [← integral_const_mul (μ := intervalMeasure α β) ε
        (fun t ↦ |(h1ZeroVal1D α β h : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t|)]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ mul_assoc _ _ _)
    rw [heq_mul]
    have hh_norm : ‖h1ZeroVal1D α β h‖ ≤ ‖h‖ := by
      rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le (const1 α) (const1 β) h
    have hv_norm : ‖h1ZeroVal1D α β v‖ ≤ ‖v‖ := by
      rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le (const1 α) (const1 β) v
    calc ε * ∫ t in Ioo α β, |(h1ZeroVal1D α β h : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t|
        ≤ ε * (‖h1ZeroVal1D α β h‖ * ‖h1ZeroVal1D α β v‖) :=
          mul_le_mul_of_nonneg_left h_l2 hε.le
      _ ≤ ε * (‖h‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hh_norm hv_norm (norm_nonneg _) (norm_nonneg _)) hε.le
      _ = ε * ‖h‖ * ‖v‖ := by ring
  have hni : ‖∫ t in Ioo α β, (φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
        deriv φ (contRep1D α β y t) * contRep1D α β h t) *
        (h1ZeroVal1D α β v : ℝ → ℝ) t‖ ≤
      ∫ t in Ioo α β, |(φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
        deriv φ (contRep1D α β y t) * contRep1D α β h t) *
        (h1ZeroVal1D α β v : ℝ → ℝ) t| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := intervalMeasure α β)
      (fun t ↦ (φ (contRep1D α β (y + h) t) - φ (contRep1D α β y t) -
        deriv φ (contRep1D α β y t) * contRep1D α β h t) * (h1ZeroVal1D α β v : ℝ → ℝ) t)
  exact hni.trans (hle_int.trans hcs)

/-- **Concrete 1D semilinear elliptic solution Fréchet differentiability**: for `φ ∈ C¹(ℝ)` with
`φ' ≥ 0`, the PDE solution map `f ↦ y(f)` (`-κ y'' + c₀ y + φ(y) = f`) is Fréchet differentiable
at every `f₀ : L²(α, β)`, with derivative given by the linearized elliptic solver for
`-κ z'' + (c₀ + φ'(y(f₀))) z = δf`. -/
@[main_result, folklore]
theorem hasFDerivAt_box1DSemilinearSolution (α β κ_c c₀ : ℝ) (hαβ : α < β) (hκ : 0 < κ_c)
    (hc₀ : 0 ≤ c₀) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
    (f₀ : Lp ℝ 2 (boxMeasure (const1 α) (const1 β))) :
    let hφ_cont := (contDiff1_diff_and_contDeriv hφ).1.continuous
    let hφ_mono : Monotone φ := monotone_of_deriv_nonneg (contDiff1_diff_and_contDeriv hφ).1 hφ'_nn
    let y₀ := box1DSemilinearSolution α β κ_c c₀ hαβ hκ hc₀ φ hφ_cont hφ_mono f₀
    let a := ellipticDirichletForm (const1 α) (const1 β) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
    let ha_lin : IsCoercive (a + nemytskii1DFDeriv α β hαβ φ hφ y₀) := by
      obtain ⟨c, hc, hco⟩ := ellipticDirichletForm_isCoercive (const1 α) (const1 β) (fun _ ↦ hαβ)
        (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
        aestronglyMeasurable_const hκ hκ.le hc₀
        (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
        (Eventually.of_forall fun _ ↦ hc₀)
        (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
      exact ⟨c, hc, fun v ↦ by
        change c * ‖v‖ * ‖v‖ ≤ a v v + nemytskii1DFDeriv α β hαβ φ hφ y₀ v v
        linarith [hco v, nemytskii1DFDeriv_nonneg α β hαβ φ hφ hφ'_nn y₀ v]⟩
    HasFDerivAt (box1DSemilinearSolution α β κ_c c₀ hαβ hκ hc₀ φ hφ_cont hφ_mono)
      ((solutionOperator (a + nemytskii1DFDeriv α β hαβ φ hφ y₀) ha_lin).comp
        (h1ZeroL2Dual (const1 α) (const1 β))) f₀ := by
  intro hφ_cont hφ_mono y₀ a ha_lin
  let hco := ellipticDirichletForm_isCoercive (const1 α) (const1 β) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  have hS := hasFDerivAt_semilinearSolution a (coerciveConst_pos a hco)
    (coerciveConst_spec a hco) (nemytskii1DDual α β hαβ φ hφ_cont)
    (nemytskii1DDual_monotone α β hαβ φ hφ_cont hφ_mono)
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α β hαβ φ hφ_cont).continuousOn)
    (h1ZeroL2Dual (const1 α) (const1 β) f₀)
    (nemytskii1DFDeriv α β hαβ φ hφ y₀)
    (nemytskii1DFDeriv_nonneg α β hαβ φ hφ hφ'_nn y₀)
    (hasFDerivAt_nemytskii1DDual α β hαβ φ hφ y₀)
  exact hS.comp f₀ (h1ZeroL2Dual (const1 α) (const1 β)).hasFDerivAt

end OneDimC1Semilinear

end OptimizationDynamics.PDE.Elliptic
