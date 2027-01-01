/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.SemismoothNewton
public import OptimizationDynamics.OptimalControl.SobolevElliptic
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev1D
import OptimizationDynamics.PDE.Elliptic.Variational
import OptimizationDynamics.Meta.Provenance

/-!
# Primal-Dual Active Set (PDAS) and Semismooth Newton for Elliptic Optimal Control

This module studies box-constrained linear-quadratic elliptic optimal control
`min_{ua ≤ u ≤ ub} ½ ‖S u - y_d‖²_{L²(Ω)} + (α / 2) ‖u‖²_{L²(Ω)}`
and establishes the complete analytical foundation for the Primal-Dual Active Set (PDAS) /
semismooth Newton method:

- `boxControlSet`: closed convex box-constraint set `{u ∈ L²(Ω) | ua ≤ u ≤ ub a.e.}`.
- `kkt_box_elliptic_iff_projection_eq`: exact equivalence between global optimality, the
  Stampacchia variational inequality, and the pointwise KKT projection equation
  `u = clamp(ua, ub, -α⁻¹ p(u))` a.e.
- `pdasActiveSets`, `pdasSlantDeriv`, and `pdas_step_eq_semismoothNewton_step`: exact
  equivalence between one semismooth Newton step on the KKT projection equation and one
  primal-dual active set update.
- `pdasSlantDeriv_equiv`: uniform Lax–Milgram invertibility of the active-set Newton
  operator `I + α⁻¹ P_I S^* S` with inverse norm bound `2 + α⁻¹ ‖S‖²`, independent of
  the iterate and the active set.
- `pdas_elliptic1D_local_superlinear`: unconditional local Q-superlinear convergence of
  PDAS/SSN for 1D box-constrained Dirichlet elliptic optimal control, using the
  `H¹₀(α₀, β₀) ↪ L^∞(α₀, β₀)` Sobolev embedding `contRep1D_abs_le` to realize the
  `L² → L^∞ → L²` norm gap.
- `pdas_finite_termination_of_nested_active`: exact finite-step termination on
  finite-dimensional index sets when active sets are monotone.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SobolevElliptic
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.PDAS

section BoxConstraintsAndKKT

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Pointwise box-constraint set `{u ∈ L²(μ) | ua ≤ u ≤ ub a.e.}`. -/
def boxControlSet (ua ub : Lp ℝ 2 μ) : Set (Lp ℝ 2 μ) :=
  {u | ∀ᵐ ω ∂μ, ua ω ≤ u ω ∧ u ω ≤ ub ω}

omit [IsFiniteMeasure μ] in
lemma boxControlSet_convex (ua ub : Lp ℝ 2 μ) : Convex ℝ (boxControlSet ua ub) := by
  intro u hu v hv s t hs ht hst
  filter_upwards [hu, hv, Lp.coeFn_add (s • u) (t • v),
    Lp.coeFn_smul s u, Lp.coeFn_smul t v] with ω huω hvω hadd hsu htv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsu htv
  rw [hadd, hsu, htv]
  constructor
  · have h1 : s * ua ω ≤ s * u ω := mul_le_mul_of_nonneg_left huω.1 hs
    have h2 : t * ua ω ≤ t * v ω := mul_le_mul_of_nonneg_left hvω.1 ht
    calc ua ω = (s + t) * ua ω := by rw [hst, one_mul]
      _ = s * ua ω + t * ua ω := add_mul s t _
      _ ≤ s * u ω + t * v ω := add_le_add h1 h2
  · have h1 : s * u ω ≤ s * ub ω := mul_le_mul_of_nonneg_left huω.2 hs
    have h2 : t * v ω ≤ t * ub ω := mul_le_mul_of_nonneg_left hvω.2 ht
    calc s * u ω + t * v ω ≤ s * ub ω + t * ub ω := add_le_add h1 h2
      _ = (s + t) * ub ω := (add_mul s t _).symm
      _ = ub ω := by rw [hst, one_mul]

private lemma norm_maxZeroLp_sub_le (u v : Lp ℝ 2 μ) :
    ‖maxZeroLp (le_refl (2 : ℝ≥0∞)) u - maxZeroLp (le_refl (2 : ℝ≥0∞)) v‖ ≤ ‖u - v‖ := by
  have h1 : ∀ a b : ℝ, |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
    intro a b
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_left ha, max_eq_left hb]
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [max_eq_right ha, max_eq_right hb]
  rw [Lp.norm_def, Lp.norm_def]
  have hmono : eLpNorm (maxZeroLp (le_refl (2 : ℝ≥0∞)) u - maxZeroLp (le_refl (2 : ℝ≥0∞)) v :
        Lp ℝ 2 μ) 2 μ ≤ eLpNorm (u - v : Lp ℝ 2 μ) 2 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (maxZeroLp (le_refl (2 : ℝ≥0∞)) u)
        (maxZeroLp (le_refl (2 : ℝ≥0∞)) v),
      maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) u,
      maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) v,
      Lp.coeFn_sub u v] with ω hs1 hu hv hs2
    rw [hs1, Pi.sub_apply, hu, hv, hs2, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact h1 (u ω) (v ω)
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top (u - v)).ne hmono

private lemma continuous_maxZeroLp_two :
    Continuous (maxZeroLp (μ := μ) (le_refl (2 : ℝ≥0∞))) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    simpa [dist_eq_norm] using norm_maxZeroLp_sub_le u v).continuous

lemma boxControlSet_isClosed (ua ub : Lp ℝ 2 μ) : IsClosed (boxControlSet ua ub) := by
  have heq : boxControlSet ua ub =
      {u : Lp ℝ 2 μ | maxZeroLp (le_refl (2 : ℝ≥0∞)) (ua - u) = 0} ∩
      {u : Lp ℝ 2 μ | maxZeroLp (le_refl (2 : ℝ≥0∞)) (u - ub) = 0} := by
    ext u
    simp only [boxControlSet, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro hu
      constructor
      · refine Lp.ext ?_
        filter_upwards [maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) (ua - u),
          Lp.coeFn_sub ua u, Lp.coeFn_zero ℝ 2 μ, hu] with ω hm hsub hz huω
        rw [hm, hsub, Pi.sub_apply, hz, Pi.zero_apply, max_eq_left (by linarith [huω.1])]
      · refine Lp.ext ?_
        filter_upwards [maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) (u - ub),
          Lp.coeFn_sub u ub, Lp.coeFn_zero ℝ 2 μ, hu] with ω hm hsub hz huω
        rw [hm, hsub, Pi.sub_apply, hz, Pi.zero_apply, max_eq_left (by linarith [huω.2])]
    · rintro ⟨h1, h2⟩
      have h1_ae : (maxZeroLp (le_refl (2 : ℝ≥0∞)) (ua - u) : Ω → ℝ) =ᵐ[μ] 0 := by
        rw [h1]; exact Lp.coeFn_zero ℝ 2 μ
      have h2_ae : (maxZeroLp (le_refl (2 : ℝ≥0∞)) (u - ub) : Ω → ℝ) =ᵐ[μ] 0 := by
        rw [h2]; exact Lp.coeFn_zero ℝ 2 μ
      filter_upwards [h1_ae, h2_ae, maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) (ua - u),
        maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) (u - ub),
        Lp.coeFn_sub ua u, Lp.coeFn_sub u ub] with ω ha1 ha2 hm1 hm2 hs1 hs2
      rw [hm1, hs1, Pi.sub_apply, Pi.zero_apply] at ha1
      rw [hm2, hs2, Pi.sub_apply, Pi.zero_apply] at ha2
      exact ⟨by linarith [le_max_right (0 : ℝ) (ua ω - u ω)],
        by linarith [le_max_right (0 : ℝ) (u ω - ub ω)]⟩
  rw [heq]
  exact (isClosed_eq (continuous_maxZeroLp_two.comp (continuous_const.sub continuous_id))
      continuous_const).inter
    (isClosed_eq (continuous_maxZeroLp_two.comp (continuous_id.sub continuous_const))
      continuous_const)

omit [IsFiniteMeasure μ] in
lemma boxControlSet_nonempty {ua ub : Lp ℝ 2 μ} (hord : ∀ᵐ ω ∂μ, ua ω ≤ ub ω) :
    (boxControlSet ua ub).Nonempty :=
  ⟨ua, hord.mono fun _ h ↦ ⟨le_rfl, h⟩⟩

/-- Pointwise projection inequality: if `ua ≤ ub` and `w = max ua (min ub (-α⁻¹ * p))`,
then `(p + α * w) * (v - w) ≥ 0` for all `v ∈ [ua, ub]`. -/
private lemma pointwise_clamp_vi {α ua ub p v : ℝ} (hα : 0 < α) (hab : ua ≤ ub)
    (hv : ua ≤ v ∧ v ≤ ub) :
    let w := max ua (min ub (-α⁻¹ * p))
    0 ≤ (p + α * w) * (v - w) := by
  intro w
  let z := -α⁻¹ * p
  have hp_eq : p = -α * z := by dsimp [z]; field_simp [hα.ne']
  rw [hp_eq]
  change 0 ≤ (-α * z + α * max ua (min ub z)) * (v - max ua (min ub z))
  rcases le_or_gt z ua with hz1 | hz1
  · have hm : max ua (min ub z) = ua := by
      rw [min_eq_right (hz1.trans hab), max_eq_left hz1]
    rw [hm]
    have h1 : 0 ≤ α * (ua - z) := mul_nonneg hα.le (by linarith)
    have h2 : 0 ≤ v - ua := by linarith [hv.1]
    nlinarith
  · rcases le_or_gt z ub with hz2 | hz2
    · have hm : max ua (min ub z) = z := by
        rw [min_eq_right hz2, max_eq_right hz1.le]
      rw [hm]; ring_nf; exact le_rfl
    · have hm : max ua (min ub z) = ub := by
        rw [min_eq_left hz2.le, max_eq_right hab]
      rw [hm]
      have h1 : α * (ub - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
      have h2 : v - ub ≤ 0 := by linarith [hv.2]
      nlinarith

/-- **Pointwise KKT projection equivalence for box-constrained `L²` variational inequalities**:
for `α > 0` and `ua ≤ ub` a.e., `u ∈ [ua, ub]` satisfies `⟪v - u, p⟫ + α ⟪u, v - u⟫ ≥ 0`
for all `v ∈ [ua, ub]` if and only if `u = clamp(ua, ub, -α⁻¹ p)` a.e. -/
theorem vi_box_iff_clamp_eq {ua ub p u : Lp ℝ 2 μ} {α : ℝ} (hα : 0 < α)
    (hord : ∀ᵐ ω ∂μ, ua ω ≤ ub ω) (hu : u ∈ boxControlSet ua ub) :
    (∀ v ∈ boxControlSet ua ub, 0 ≤ ⟪v - u, p⟫_ℝ + α * ⟪u, v - u⟫_ℝ) ↔
      u = clampLp (le_refl (2 : ℝ≥0∞)) ua ub ((-α⁻¹) • p) := by
  let w : Lp ℝ 2 μ := clampLp (le_refl (2 : ℝ≥0∞)) ua ub ((-α⁻¹) • p)
  have hw_ae : (w : Ω → ℝ) =ᵐ[μ] fun ω ↦ max (ua ω) (min (ub ω) (-α⁻¹ * p ω)) := by
    filter_upwards [Lp.coeFn_sub
        (lpMonoExp (le_refl (2 : ℝ≥0∞)) ua + maxZeroLp (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p - ua))
        (maxZeroLp (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p - ub)),
      Lp.coeFn_add (lpMonoExp (le_refl (2 : ℝ≥0∞)) ua)
        (maxZeroLp (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p - ua)),
      lpMonoExp_coeFn (le_refl (2 : ℝ≥0∞)) ua,
      maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p - ua),
      maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p - ub),
      Lp.coeFn_sub ((-α⁻¹) • p) ua, Lp.coeFn_sub ((-α⁻¹) • p) ub,
      Lp.coeFn_smul (-α⁻¹) p, hord] with ω hs1 ha1 hua hm1 hm2 hsu1 hsu2 hsm hab
    dsimp only [w, clampLp]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs1 ha1 hsu1 hsu2 hsm
    have hm_id : ∀ x : ℝ, ua ω + max 0 (x - ua ω) - max 0 (x - ub ω) =
        max (ua ω) (min (ub ω) x) := fun x ↦ by
      rcases le_or_gt x (ua ω) with h1 | h1
      · rw [max_eq_left (by linarith), max_eq_left (by linarith),
          min_eq_right (h1.trans hab), max_eq_left h1]; ring
      · rcases le_or_gt x (ub ω) with h2 | h2
        · rw [max_eq_right (by linarith), max_eq_left (by linarith),
            min_eq_right h2, max_eq_right h1.le]; ring
        · rw [max_eq_right (by linarith), max_eq_right (by linarith),
            min_eq_left h2.le, max_eq_right hab]; ring
    change ((lpMonoExp (le_refl 2) ua +
        maxZeroLp (le_refl 2) ((-α⁻¹) • p - ua) -
        maxZeroLp (le_refl 2) ((-α⁻¹) • p - ub) : Lp ℝ 2 μ) : Ω → ℝ) ω = _
    rw [hs1, ha1, hua, hm1, hm2, hsu1, hsu2, hsm]
    exact hm_id (-α⁻¹ * p ω)
  have hw_mem : w ∈ boxControlSet ua ub := by
    filter_upwards [hw_ae, hord] with ω hω hab
    rw [hω]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  constructor
  · intro hvi
    have h1 := hvi w hw_mem
    have h2 : 0 ≤ ⟪u - w, p⟫_ℝ + α * ⟪w, u - w⟫_ℝ := by
      have heq : ⟪u - w, p⟫_ℝ + α * ⟪w, u - w⟫_ℝ =
          ∫ ω, (p ω + α * w ω) * (u ω - w ω) ∂μ := by
        rw [L2.inner_def, L2.inner_def, ← integral_const_mul,
          ← integral_add (L2.integrable_inner (u - w) p)
            ((L2.integrable_inner w (u - w)).const_mul α)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u w] with ω hsub
        rw [hsub, Pi.sub_apply]
        change (p ω) * (u ω - w ω) + α * ((u ω - w ω) * w ω) = _
        ring
      rw [heq]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hw_ae, hord, hu] with ω hω hab huω
      change 0 ≤ (p ω + α * w ω) * (u ω - w ω)
      rw [hω]
      exact pointwise_clamp_vi hα hab huω
    have hsum : 0 ≤ -α * ‖u - w‖ ^ 2 := by
      have heq : (⟪w - u, p⟫_ℝ + α * ⟪u, w - u⟫_ℝ) +
          (⟪u - w, p⟫_ℝ + α * ⟪w, u - w⟫_ℝ) = -α * ‖u - w‖ ^ 2 := by
        have hw : w - u = -(u - w) := by abel
        rw [hw, inner_neg_left, inner_neg_right, ← real_inner_self_eq_norm_sq,
          inner_sub_left u w (u - w)]
        ring
      linarith
    have hnorm0 : ‖u - w‖ ^ 2 ≤ 0 := by nlinarith
    have hzero : ‖u - w‖ = 0 := by nlinarith [norm_nonneg (u - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · intro heq v hv
    rw [heq]
    have hint : ⟪v - w, p⟫_ℝ + α * ⟪w, v - w⟫_ℝ =
        ∫ ω, (p ω + α * w ω) * (v ω - w ω) ∂μ := by
      rw [L2.inner_def, L2.inner_def, ← integral_const_mul,
        ← integral_add (L2.integrable_inner (v - w) p)
          ((L2.integrable_inner w (v - w)).const_mul α)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub v w] with ω hsub
      rw [hsub, Pi.sub_apply]
      change (p ω) * (v ω - w ω) + α * ((v ω - w ω) * w ω) = _
      ring
    rw [hint]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw_ae, hord, hv] with ω hω hab hvω
    change 0 ≤ (p ω + α * w ω) * (v ω - w ω)
    rw [hω]
    exact pointwise_clamp_vi hα hab hvω

/-- **KKT projection characterization of box-constrained Dirichlet elliptic optimal control**:
`u ∈ boxControlSet ua ub` globally minimizes the `L²(Ω)` tracking objective if and only if
`u = clamp(ua, ub, -α⁻¹ p(u))` in `L²(Ω)`. Adapts [casasm1986], Theorem 3, and
[bonnans2000], Section 3.2, to box-constrained elliptic control.
Adapted; differs from [casasm1986] in formalization scope. -/
@[main_result, cite casasm1986 "Theorem 3, pointwise optimality" (relation := adapted)]
theorem kkt_box_elliptic_iff_projection_eq {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (hab : ∀ j, a j < b j)
    (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ)
    (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
    (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
    {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
    (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
    (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
    (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
    (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
    (f₀ yd ua ub : Lp ℝ 2 (boxMeasure a b)) {α : ℝ} (hα : 0 < α)
    (hord : ∀ᵐ x ∂boxMeasure a b, ua x ≤ ub x)
    {u : Lp ℝ 2 (boxMeasure a b)} (hu : u ∈ boxControlSet ua ub) :
    IsMinOn (dirichletL2Objective a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
        hκ_low hκ_bnd hc_low hc_bnd (ContinuousLinearMap.id ℝ _) f₀ yd α)
      (boxControlSet ua ub) u ↔
      u = clampLp (le_refl (2 : ℝ≥0∞)) ua ub
        ((-α⁻¹) • h1ZeroVal a b (dirichletAdjoint a b hab κ c₀ hκ_meas hc_meas
          hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd
          (ContinuousLinearMap.id ℝ _) f₀ yd u)) := by
  rw [isMinOn_dirichlet_optimal_control_iff a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
    hκ_low hκ_bnd hc_low hc_bnd (ContinuousLinearMap.id ℝ _) f₀ yd α
    (boxControlSet_convex ua ub) hα.le hu]
  simpa only [ContinuousLinearMap.id_apply] using
    vi_box_iff_clamp_eq hα hord hu

end BoxConstraintsAndKKT

section PDASAndEquivalence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Lower and upper primal-dual active sets `(A_low, A_high)` for scaling parameter `c > 0`,
primal variable `u`, dual multiplier `λ`, and box bounds `ua, ub`. Using `≤ 0` on the lower
branch matches the strict Heaviside convention `1_{x > ua}` of `clampSlantDeriv`. -/
def pdasActiveSets (c : ℝ) (ua ub u lam : Lp ℝ 2 μ) : Set Ω × Set Ω :=
  ({ω | lam ω + c * (u ω - ua ω) ≤ 0}, {ω | 0 < lam ω + c * (u ω - ub ω)})

omit [IsFiniteMeasure μ] in
lemma memLp_indicatorProj (S : Set Ω) (hS : NullMeasurableSet S μ) (h : Lp ℝ 2 μ) :
    MemLp (S.indicator (h : Ω → ℝ)) 2 μ :=
  (Lp.memLp h).norm.mono' ((Lp.aestronglyMeasurable h).indicator₀ hS)
    (Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ S
      · simp [hω]
      · simp [hω])

/-- Orthogonal projection `P_S h = 1_S h` in `Lp ℝ 2 μ` onto a null-measurable set `S`. -/
def lpIndicatorProj (S : Set Ω) (hS : NullMeasurableSet S μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_indicatorProj S hS h).toLp (S.indicator (h : Ω → ℝ))
      map_add' := fun h₁ h₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_indicatorProj S hS (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicatorProj S hS h₁).toLp _)
            ((memLp_indicatorProj S hS h₂).toLp _),
          (memLp_indicatorProj S hS h₁).coeFn_toLp,
          (memLp_indicatorProj S hS h₂).coeFn_toLp,
          Lp.coeFn_add h₁ h₂] with ω h12 hadd h1 h2 hh
        rw [h12, hadd, Pi.add_apply, h1, h2]
        by_cases hω : ω ∈ S
        · simp only [indicator_of_mem hω, hh, Pi.add_apply]
        · simp only [indicator_of_notMem hω, add_zero]
      map_smul' := fun c h ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_indicatorProj S hS (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicatorProj S hS h).toLp _),
          (memLp_indicatorProj S hS h).coeFn_toLp,
          Lp.coeFn_smul c h] with ω hch hsm h1 hh
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsm hh ⊢
        rw [hch, hsm, h1]
        by_cases hω : ω ∈ S
        · simp only [indicator_of_mem hω, hh]
        · simp only [indicator_of_notMem hω, mul_zero] }
    1 fun h ↦ by
      change ‖(memLp_indicatorProj S hS h).toLp (S.indicator (h : Ω → ℝ))‖ ≤ 1 * ‖h‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_indicatorProj S hS h).coeFn_toLp]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top h).ne ?_
      refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable h).indicator₀ hS)
        (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ S
      · simp only [indicator_of_mem hω, le_refl]
      · simp only [indicator_of_notMem hω, norm_zero, norm_nonneg]

omit [IsFiniteMeasure μ] in
lemma lpIndicatorProj_coeFn (S : Set Ω) (hS : NullMeasurableSet S μ) (h : Lp ℝ 2 μ) :
    (lpIndicatorProj S hS h : Ω → ℝ) =ᵐ[μ] S.indicator (h : Ω → ℝ) :=
  (memLp_indicatorProj S hS h).coeFn_toLp

omit [IsFiniteMeasure μ] in
/-- **Uniform Lax–Milgram invertibility of the active-set Newton operator**
`G_I(h) = h + α⁻¹ P_I (S^* S h)` on `Lp ℝ 2 μ`: for every null-measurable inactive set `I`,
every `α > 0`, and every bounded linear operator `S : Lp ℝ 2 μ →L[ℝ] H`, `G_I` is a
continuous linear equivalence whose inverse norm is bounded by `2 + α⁻¹ * ‖S‖²`,
uniformly in `I`. -/
@[main_result, folklore]
theorem pdasSlantDeriv_equiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Lp ℝ 2 μ →L[ℝ] H) {α : ℝ} (hα : 0 < α)
    (I : Set Ω) (hI : NullMeasurableSet I μ) :
    let P_I := lpIndicatorProj I hI
    let G_I : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
      ContinuousLinearMap.id ℝ _ + α⁻¹ • (P_I.comp (S.adjoint.comp S))
    ∃ e : Lp ℝ 2 μ ≃L[ℝ] Lp ℝ 2 μ,
      (e : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) = G_I ∧
      ‖(e.symm : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ≤ 2 + α⁻¹ * ‖S‖ ^ 2 := by
  intro P_I G_I
  have hP_idem : ∀ h, P_I (P_I h) = P_I h := fun h ↦ by
    refine Lp.ext ?_
    filter_upwards [lpIndicatorProj_coeFn I hI (P_I h),
      lpIndicatorProj_coeFn I hI h] with ω h1 h2
    rw [h1]
    by_cases hω : ω ∈ I
    · rw [indicator_of_mem hω, h2, indicator_of_mem hω]
    · rw [indicator_of_notMem hω, h2, indicator_of_notMem hω]
  have hA_norm : ∀ h, ‖S.adjoint (S h)‖ ≤ ‖S‖ ^ 2 * ‖h‖ := fun h ↦ by
    have hadj : ‖S.adjoint‖ = ‖S‖ := ContinuousLinearMap.adjoint.norm_map S
    calc ‖S.adjoint (S h)‖
        ≤ ‖S.adjoint‖ * ‖S h‖ := S.adjoint.le_opNorm _
      _ ≤ ‖S.adjoint‖ * (‖S‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (S.le_opNorm h) (norm_nonneg _)
      _ = ‖S‖ ^ 2 * ‖h‖ := by rw [hadj]; ring
  let W : Submodule ℝ (Lp ℝ 2 μ) := LinearMap.ker (ContinuousLinearMap.id ℝ _ - P_I).toLinearMap
  have hW_closed : IsClosed (W : Set (Lp ℝ 2 μ)) := by
    change IsClosed ((ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - P_I) ⁻¹' {0})
    exact isClosed_singleton.preimage (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - P_I).continuous
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hmem_W : ∀ h, P_I h ∈ W := fun h ↦ by
    change P_I h - P_I (P_I h) = 0
    rw [hP_idem, sub_self]
  let bI : W →L[ℝ] W →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ W (Lp ℝ 2 μ) ℝ).flip W.subtypeL).comp
      ((innerSL ℝ).comp W.subtypeL) +
    α⁻¹ • (((ContinuousLinearMap.compL ℝ W H ℝ).flip (S.comp W.subtypeL)).comp
      ((innerSL ℝ).comp (S.comp W.subtypeL)))
  have hbI_apply : ∀ v w : W, bI v w = ⟪(v : Lp ℝ 2 μ), (w : Lp ℝ 2 μ)⟫_ℝ +
      α⁻¹ * ⟪S v, S w⟫_ℝ := fun v w ↦ by
    simp [bI]
  have hbI_coerc : IsCoercive bI := by
    refine ⟨1, one_pos, fun v ↦ ?_⟩
    rw [hbI_apply, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ α⁻¹ * ‖S v‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hα.le) (sq_nonneg _)
    change ‖(v : Lp ℝ 2 μ)‖ * ‖(v : Lp ℝ 2 μ)‖ ≤ _
    rw [← sq]
    linarith
  let solW := solutionOperator bI hbI_coerc
  let dualMap : Lp ℝ 2 μ →L[ℝ] StrongDual ℝ W :=
    ((ContinuousLinearMap.compL ℝ W (Lp ℝ 2 μ) ℝ).flip W.subtypeL).comp (innerSL ℝ)
  let h_c : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ContinuousLinearMap.id ℝ _ - P_I
  let invOp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    h_c + W.subtypeL.comp (solW.comp (dualMap.comp
      (ContinuousLinearMap.id ℝ _ - α⁻¹ • (S.adjoint.comp (S.comp h_c)))))
  have hP_hc : ∀ r, P_I (h_c r) = 0 := fun r ↦ by
    simp [h_c, map_sub, hP_idem]
  have hP_self_adj : ∀ v w : Lp ℝ 2 μ, ⟪P_I v, w⟫_ℝ = ⟪v, P_I w⟫_ℝ := fun v w ↦ by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpIndicatorProj_coeFn I hI v, lpIndicatorProj_coeFn I hI w] with ω hv hw
    rw [hv, hw]
    by_cases hω : ω ∈ I <;> simp [hω]
  have hleft : ∀ h, invOp (G_I h) = h := by
    intro h
    set r := G_I h
    have hhc_eq : h_c r = h_c h := by
      dsimp only [r, G_I, h_c]
      simp [map_add, map_smul, hP_idem]
    have hW_eq : (⟨P_I h, hmem_W h⟩ : W) =
        solW (dualMap (r - α⁻¹ • S.adjoint (S (h_c r)))) := by
      refine solutionOperator_unique bI hbI_coerc fun w ↦ ?_
      have hwP : P_I (w : Lp ℝ 2 μ) = w := by
        have := w.2; change (w : Lp ℝ 2 μ) - P_I w = 0 at this
        exact (sub_eq_zero.mp this).symm
      rw [hbI_apply]
      change ⟪P_I h, (w : Lp ℝ 2 μ)⟫_ℝ + α⁻¹ * ⟪S (P_I h), S w⟫_ℝ =
        ⟪r - α⁻¹ • S.adjoint (S (h_c r)), (w : Lp ℝ 2 μ)⟫_ℝ
      rw [hhc_eq, inner_sub_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
      have hdecomp : h = P_I h + h_c h := by simp [h_c]
      have hr_inner : ⟪r, (w : Lp ℝ 2 μ)⟫_ℝ =
          ⟪P_I h, (w : Lp ℝ 2 μ)⟫_ℝ + α⁻¹ * ⟪S h, S w⟫_ℝ := by
        dsimp only [r, G_I]
        rw [add_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          inner_add_left, inner_smul_left, hP_self_adj, hwP,
          ContinuousLinearMap.adjoint_inner_left, hP_self_adj h w, hwP]
        simp [conj_trivial]
      rw [hr_inner]
      have hS_split : ⟪S h, S w⟫_ℝ = ⟪S (P_I h), S w⟫_ℝ + ⟪S (h_c h), S w⟫_ℝ := by
        conv_lhs => rw [hdecomp, map_add, inner_add_left]
      rw [hS_split]; simp [conj_trivial]; ring
    change h_c r + (solW (dualMap (r - α⁻¹ • S.adjoint (S (h_c r)))) : Lp ℝ 2 μ) = h
    rw [← hW_eq, hhc_eq]
    simp [h_c]
  have hright : ∀ r, G_I (invOp r) = r := by
    intro r
    set w : W := solW (dualMap (r - α⁻¹ • S.adjoint (S (h_c r))))
    have hwP : P_I (w : Lp ℝ 2 μ) = w := by
      have := w.2; change (w : Lp ℝ 2 μ) - P_I w = 0 at this
      exact (sub_eq_zero.mp this).symm
    have hdiff_P : P_I (G_I (invOp r) - r) = 0 := by
      apply ext_inner_right ℝ
      intro z
      rw [inner_zero_left, hP_self_adj, inner_sub_left]
      let wz : W := ⟨P_I z, hmem_W z⟩
      have hspec := solutionOperator_spec bI hbI_coerc
        (dualMap (r - α⁻¹ • S.adjoint (S (h_c r)))) wz
      rw [hbI_apply] at hspec
      change ⟪(w : Lp ℝ 2 μ), P_I z⟫_ℝ + α⁻¹ * ⟪S w, S (P_I z)⟫_ℝ =
        ⟪r - α⁻¹ • S.adjoint (S (h_c r)), P_I z⟫_ℝ at hspec
      rw [inner_sub_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at hspec
      have hGi_eq : invOp r = h_c r + (w : Lp ℝ 2 μ) := rfl
      dsimp only [G_I]
      rw [add_apply, ContinuousLinearMap.id_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hGi_eq, inner_add_left, inner_add_left,
        inner_smul_left, hP_self_adj, ContinuousLinearMap.adjoint_inner_left,
        map_add, inner_add_left]
      have hhc_orth : ⟪h_c r, P_I z⟫_ℝ = 0 := by
        rw [← hP_self_adj, hP_hc, inner_zero_left]
      simp only [conj_trivial, hhc_orth, zero_add, hP_idem] at hspec ⊢
      linarith
    have hdiff_c : h_c (G_I (invOp r) - r) = 0 := by
      have hhc_GI : ∀ x, h_c (G_I x) = h_c x := fun x ↦ by
        dsimp only [G_I, h_c]
        simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.comp_apply, sub_apply, map_add, map_smul, hP_idem,
          sub_self, smul_zero, add_zero]
      have hhi : h_c (invOp r) = h_c r := by
        change h_c (h_c r + w) = h_c r
        simp [h_c, map_add, map_sub, hP_idem, hwP]
      rw [map_sub, hhc_GI, hhi, sub_self]
    have hzero : G_I (invOp r) - r = 0 := by
      have : G_I (invOp r) - r = P_I (G_I (invOp r) - r) + h_c (G_I (invOp r) - r) := by
        simp [h_c]
      rw [this, hdiff_P, hdiff_c, add_zero]
    exact sub_eq_zero.mp hzero
  let e : Lp ℝ 2 μ ≃L[ℝ] Lp ℝ 2 μ :=
    ContinuousLinearEquiv.equivOfInverse G_I invOp hleft hright
  refine ⟨e, rfl, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r ↦ ?_
  have hhc_norm : ‖h_c r‖ ≤ ‖r‖ := by
    have hinner : ⟪P_I r, h_c r⟫_ℝ = 0 := by
      rw [hP_self_adj, hP_hc, inner_zero_right]
    have hpyth : ‖r‖ ^ 2 = ‖P_I r‖ ^ 2 + ‖h_c r‖ ^ 2 := by
      have hdecomp : r = P_I r + h_c r := by simp [h_c]
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, hinner]; ring
    nlinarith [sq_nonneg ‖P_I r‖, norm_nonneg (h_c r), norm_nonneg r]
  have hsol_norm : ‖solW (dualMap (r - α⁻¹ • S.adjoint (S (h_c r))))‖ ≤
      (1 + α⁻¹ * ‖S‖ ^ 2) * ‖r‖ := by
    have h1 := solutionOperator_norm_le bI hbI_coerc one_pos
      (fun v ↦ by
        rw [hbI_apply, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have : 0 ≤ α⁻¹ * ‖S v‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hα.le) (sq_nonneg _)
        change ‖(v : Lp ℝ 2 μ)‖ * ‖(v : Lp ℝ 2 μ)‖ ≤ _
        rw [← sq]; linarith)
      (dualMap (r - α⁻¹ • S.adjoint (S (h_c r))))
    rw [div_one] at h1
    have hdual_le : ‖dualMap (r - α⁻¹ • S.adjoint (S (h_c r)))‖ ≤
        ‖r - α⁻¹ • S.adjoint (S (h_c r))‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
        change |⟪r - α⁻¹ • S.adjoint (S (h_c r)), (w : Lp ℝ 2 μ)⟫_ℝ| ≤ _
        exact abs_real_inner_le_norm _ _
    have hrhs_le : ‖r - α⁻¹ • S.adjoint (S (h_c r))‖ ≤ (1 + α⁻¹ * ‖S‖ ^ 2) * ‖r‖ := by
      have hterm1 : α⁻¹ * ‖S.adjoint (S (h_c r))‖ ≤ α⁻¹ * (‖S‖ ^ 2 * ‖h_c r‖) :=
        mul_le_mul_of_nonneg_left (hA_norm _) (inv_nonneg.mpr hα.le)
      have hterm2 : α⁻¹ * (‖S‖ ^ 2 * ‖h_c r‖) ≤ α⁻¹ * (‖S‖ ^ 2 * ‖r‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhc_norm (sq_nonneg _)) (inv_nonneg.mpr hα.le)
      have hns := norm_sub_le r (α⁻¹ • S.adjoint (S (h_c r)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)] at hns
      linarith
    exact h1.trans (hdual_le.trans hrhs_le)
  change ‖h_c r + (solW (dualMap (r - α⁻¹ • S.adjoint (S (h_c r)))) : Lp ℝ 2 μ)‖ ≤ _
  calc ‖h_c r + (solW (dualMap (r - α⁻¹ • S.adjoint (S (h_c r)))) : Lp ℝ 2 μ)‖
      ≤ ‖h_c r‖ + ‖solW (dualMap (r - α⁻¹ • S.adjoint (S (h_c r))))‖ := norm_add_le _ _
    _ ≤ ‖r‖ + (1 + α⁻¹ * ‖S‖ ^ 2) * ‖r‖ := add_le_add hhc_norm hsol_norm
    _ = (2 + α⁻¹ * ‖S‖ ^ 2) * ‖r‖ := by ring

/-- **Exact equivalence between one semismooth Newton step and one PDAS update**:
for the reduced KKT equation `F(u) = u - clamp(ua, ub, -α⁻¹ p(u))` with affine adjoint
`p(u) = p₀ + S^* S u`, multiplier `lam(u) = -(p(u) + α u)`, and scaling `c = α > 0`,
the Newton iterate `u⁺ = u - G(u)⁻¹ F(u)` satisfies:
- `u⁺ = ua` a.e. on the lower active set `A_low(u)`,
- `u⁺ = ub` a.e. on the upper active set `A_high(u)`,
- `α u⁺ + p(u⁺) = 0` a.e. on the inactive set `(A_low(u) ∪ A_high(u))ᶜ`. -/
@[main_result, folklore]
theorem pdas_step_eq_semismoothNewton_step (A_op : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (p₀ ua ub u u_next : Lp ℝ 2 μ) {α : ℝ} (hα : 0 < α)
    (hord : ∀ᵐ ω ∂μ, ua ω ≤ ub ω)
    (hstep :
      let p_u := p₀ + A_op u
      let F_u := u - clampLp (le_refl (2 : ℝ≥0∞)) ua ub ((-α⁻¹) • p_u)
      let G_u := (u_next - u) + α⁻¹ • clampSlantDeriv (le_refl (2 : ℝ≥0∞)) ua ub
        ((-α⁻¹) • p_u) (A_op (u_next - u))
      G_u = -F_u) :
    let p_u := p₀ + A_op u
    let lam_u := -(p_u + α • u)
    let A := pdasActiveSets α ua ub u lam_u
    let p_next := p₀ + A_op u_next
    (∀ᵐ ω ∂μ, ω ∈ A.1 → u_next ω = ua ω) ∧
    (∀ᵐ ω ∂μ, ω ∈ A.2 → u_next ω = ub ω) ∧
    (∀ᵐ ω ∂μ, ω ∉ A.1 ∧ ω ∉ A.2 → α * u_next ω + p_next ω = 0) := by
  intro p_u lam_u A p_next
  have hcl_ae : (clampLp (le_refl (2 : ℝ≥0∞)) ua ub ((-α⁻¹) • p_u) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ max (ua ω) (min (ub ω) (-α⁻¹ * p_u ω)) := by
    filter_upwards [Lp.coeFn_sub
        (lpMonoExp (le_refl (2 : ℝ≥0∞)) ua + maxZeroLp (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ua))
        (maxZeroLp (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ub)),
      Lp.coeFn_add (lpMonoExp (le_refl (2 : ℝ≥0∞)) ua)
        (maxZeroLp (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ua)),
      lpMonoExp_coeFn (le_refl (2 : ℝ≥0∞)) ua,
      maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ua),
      maxZeroLp_coeFn (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ub),
      Lp.coeFn_sub ((-α⁻¹) • p_u) ua, Lp.coeFn_sub ((-α⁻¹) • p_u) ub,
      Lp.coeFn_smul (-α⁻¹) p_u, hord] with ω hs1 ha1 hua hm1 hm2 hsu1 hsu2 hsm hab
    dsimp only [clampLp]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs1 ha1 hsu1 hsu2 hsm
    change ((lpMonoExp (le_refl 2) ua +
        maxZeroLp (le_refl 2) ((-α⁻¹) • p_u - ua) -
        maxZeroLp (le_refl 2) ((-α⁻¹) • p_u - ub) : Lp ℝ 2 μ) : Ω → ℝ) ω = _
    rw [hs1, ha1, hua, hm1, hm2, hsu1, hsu2, hsm]
    rcases le_or_gt (-α⁻¹ * p_u ω) (ua ω) with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith),
        min_eq_right (h1.trans hab), max_eq_left h1]; ring
    · rcases le_or_gt (-α⁻¹ * p_u ω) (ub ω) with h2 | h2
      · rw [max_eq_right (by linarith), max_eq_left (by linarith),
          min_eq_right h2, max_eq_right h1.le]; ring
      · rw [max_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_left h2.le, max_eq_right hab]; ring
  have hsd_ae : (clampSlantDeriv (le_refl (2 : ℝ≥0∞)) ua ub ((-α⁻¹) • p_u) (A_op (u_next - u)) :
        Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ((if ua ω < -α⁻¹ * p_u ω then (A_op (u_next - u)) ω else 0) -
        (if ub ω < -α⁻¹ * p_u ω then (A_op (u_next - u)) ω else 0)) := by
    dsimp only [clampSlantDeriv]
    rw [sub_apply]
    filter_upwards [Lp.coeFn_sub
        (maxZeroSlantDeriv (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ua) (A_op (u_next - u)))
        (maxZeroSlantDeriv (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ub) (A_op (u_next - u))),
      maxZeroSlantDeriv_coeFn (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ua) _,
      maxZeroSlantDeriv_coeFn (le_refl (2 : ℝ≥0∞)) ((-α⁻¹) • p_u - ub) _,
      Lp.coeFn_sub ((-α⁻¹) • p_u) ua, Lp.coeFn_sub ((-α⁻¹) • p_u) ub,
      Lp.coeFn_smul (-α⁻¹) p_u] with ω hsub h1 h2 hsu1 hsu2 hsm
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsu1 hsu2 hsm
    rw [hsub, h1, h2, hsu1, hsu2, hsm]
    simp only [sub_pos]
  have hlam_ae : (lam_u : Ω → ℝ) =ᵐ[μ] fun ω ↦ -(p_u ω + α * u ω) := by
    filter_upwards [Lp.coeFn_neg (p_u + α • u), Lp.coeFn_add p_u (α • u),
      Lp.coeFn_smul α u] with ω hn ha hs
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn ha hs
    rw [hn, ha, hs]
  have hp_next_ae : (p_next : Ω → ℝ) =ᵐ[μ] fun ω ↦ p_u ω + (A_op (u_next - u)) ω := by
    have heq : p_next = p_u + A_op (u_next - u) := by
      dsimp only [p_next, p_u]; rw [map_sub]; abel
    rw [heq]; exact Lp.coeFn_add p_u _
  have heq_ae : ∀ᵐ ω ∂μ,
      (u_next ω - u ω) + α⁻¹ * ((if ua ω < -α⁻¹ * p_u ω then (A_op (u_next - u)) ω else 0) -
        (if ub ω < -α⁻¹ * p_u ω then (A_op (u_next - u)) ω else 0)) =
      -(u ω - max (ua ω) (min (ub ω) (-α⁻¹ * p_u ω))) := by
    let t1 : Lp ℝ 2 μ := clampSlantDeriv (le_refl (2 : ℝ≥0∞)) ua ub
      ((-α⁻¹) • p_u) (A_op (u_next - u))
    let t2 : Lp ℝ 2 μ := clampLp (le_refl (2 : ℝ≥0∞)) ua ub ((-α⁻¹) • p_u)
    have hraw : ∀ᵐ ω ∂μ, ((u_next - u) + α⁻¹ • t1 : Lp ℝ 2 μ) ω = (-(u - t2) : Lp ℝ 2 μ) ω :=
      Eventually.of_forall fun ω ↦ congrArg (fun x : Lp ℝ 2 μ ↦ x ω) hstep
    filter_upwards [hraw, Lp.coeFn_add (u_next - u) (α⁻¹ • t1), Lp.coeFn_sub u_next u,
      Lp.coeFn_smul α⁻¹ t1, hsd_ae,
      Lp.coeFn_neg (u - t2), Lp.coeFn_sub u t2, hcl_ae] with ω hr ha hsu hsm hsd hn hs2 hcl
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul] at ha hsu hsm hn hs2
    rw [ha, hsu, hsm, hsd, hn, hs2, hcl] at hr
    exact hr
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [heq_ae, hlam_ae, hord] with ω heq hl hab hmem
    have hle : -α⁻¹ * p_u ω ≤ ua ω := by
      have : -(p_u ω + α * u ω) + α * (u ω - ua ω) ≤ 0 := by
        simpa [A, pdasActiveSets, hl] using hmem
      have hpa : -p_u ω ≤ α * ua ω := by linarith
      have : -α⁻¹ * p_u ω = (-p_u ω) / α := by ring
      rw [this, div_le_iff₀ hα]; linarith
    have hle2 : -α⁻¹ * p_u ω ≤ ub ω := hle.trans hab
    rw [ite_eq_right (not_lt.mpr hle), ite_eq_right (not_lt.mpr hle2),
      min_eq_right hle2, max_eq_left hle] at heq
    linarith
  · filter_upwards [heq_ae, hlam_ae, hord] with ω heq hl hab hmem
    have hgt : ub ω < -α⁻¹ * p_u ω := by
      have : 0 < -(p_u ω + α * u ω) + α * (u ω - ub ω) := by
        simpa [A, pdasActiveSets, hl] using hmem
      have hpa : α * ub ω < -p_u ω := by linarith
      have : -α⁻¹ * p_u ω = (-p_u ω) / α := by ring
      rw [this, lt_div_iff₀ hα]; linarith
    have hgt2 : ua ω < -α⁻¹ * p_u ω := hab.trans_lt hgt
    rw [ite_eq_left hgt2, ite_eq_left hgt, min_eq_left hgt.le, max_eq_right hab] at heq
    linarith
  · filter_upwards [heq_ae, hlam_ae, hp_next_ae, hord] with ω heq hl hpn hab ⟨hn1, hn2⟩
    have hgt_a : ua ω < -α⁻¹ * p_u ω := by
      have : 0 < -(p_u ω + α * u ω) + α * (u ω - ua ω) := by
        simpa [A, pdasActiveSets, hl, not_le] using hn1
      have : -α⁻¹ * p_u ω = (-p_u ω) / α := by ring
      rw [this, lt_div_iff₀ hα]; linarith
    have hle_b : -α⁻¹ * p_u ω ≤ ub ω := by
      have : -(p_u ω + α * u ω) + α * (u ω - ub ω) ≤ 0 := by
        simpa [A, pdasActiveSets, hl, not_lt] using hn2
      have : -α⁻¹ * p_u ω = (-p_u ω) / α := by ring
      rw [this, div_le_iff₀ hα]; linarith
    have hm : max (ua ω) (min (ub ω) (-α⁻¹ * p_u ω)) = -α⁻¹ * p_u ω := by
      rw [min_eq_right hle_b, max_eq_right hgt_a.le]
    rw [hm, ite_eq_left hgt_a, ite_eq_right (not_lt.mpr hle_b), sub_zero] at heq
    rw [hpn]
    have hmul := congrArg (α * ·) heq
    field_simp [hα.ne'] at hmul
    linarith

end PDASAndEquivalence

section FiniteTermination

/-- **Finite-step exact termination of active-set methods under monotone active sets**:
if a sequence of active-set pairs `(A_low n, A_high n)` on a finite index type `ι` is
monotone nondecreasing (or nonincreasing), then the active set must stabilize in at most
`2 * Fintype.card ι` iterations. -/
@[main_result, folklore]
theorem pdas_finite_termination_of_nested_active {ι : Type*} [Fintype ι]
    (A : ℕ → Finset ι × Finset ι)
    (hmono : ∀ n, (A n).1 ⊆ (A (n + 1)).1 ∧ (A n).2 ⊆ (A (n + 1)).2) :
    ∃ n ≤ 2 * Fintype.card ι, A (n + 1) = A n := by
  by_contra h
  push Not at h
  let cardSum : ℕ → ℕ := fun n ↦ (A n).1.card + (A n).2.card
  have hstrict : ∀ n ≤ 2 * Fintype.card ι, cardSum n < cardSum (n + 1) := by
    intro n hn
    have hle1 : (A n).1.card ≤ (A (n + 1)).1.card := Finset.card_le_card (hmono n).1
    have hle2 : (A n).2.card ≤ (A (n + 1)).2.card := Finset.card_le_card (hmono n).2
    by_contra hnot
    have heq1 : (A n).1.card = (A (n + 1)).1.card := by dsimp [cardSum] at hnot; omega
    have heq2 : (A n).2.card = (A (n + 1)).2.card := by dsimp [cardSum] at hnot; omega
    have hs1 : (A n).1 = (A (n + 1)).1 := Finset.eq_of_subset_of_card_le (hmono n).1 heq1.ge
    have hs2 : (A n).2 = (A (n + 1)).2 := Finset.eq_of_subset_of_card_le (hmono n).2 heq2.ge
    exact h n hn (Prod.ext hs1.symm hs2.symm)
  have hge : ∀ k ≤ 2 * Fintype.card ι + 1, k ≤ cardSum k := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := hstrict k (by omega)
      have := ih (by omega)
      omega
  have htop := hge (2 * Fintype.card ι + 1) le_rfl
  have hbd : cardSum (2 * Fintype.card ι + 1) ≤ 2 * Fintype.card ι := by
    dsimp [cardSum]
    have h1 := Finset.card_le_univ (A (2 * Fintype.card ι + 1)).1
    have h2 := Finset.card_le_univ (A (2 * Fintype.card ι + 1)).2
    omega
  omega

end FiniteTermination

section Elliptic1DSuperlinear

lemma memLp_contRep1D_top (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (u : BoxH1Zero1D α₀ β₀) :
    MemLp (fun t ↦ contRep1D α₀ β₀ u t) ⊤ (intervalMeasure α₀ β₀) := by
  refine MemLp.of_bound
    ((Lp.aestronglyMeasurable (h1ZeroVal1D α₀ β₀ u)).congr
      (contRep1D_ae_eq α₀ β₀ hαβ u).symm)
    (√(β₀ - α₀) * ‖h1ZeroDeriv1D α₀ β₀ u‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact contRep1D_abs_le α₀ β₀ hαβ.le u (Ioo_subset_Icc_self ht)

/-- **1D Dirichlet elliptic `H¹₀(α₀, β₀) →L[ℝ] L^∞(α₀, β₀)` Sobolev embedding** constructed
from `contRep1D_abs_le`, providing the exact `L² → L^∞ → L²` smoothing norm gap for 1D
semismooth Newton / PDAS. -/
def h1Zero1DToLInf (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) :
    BoxH1Zero1D α₀ β₀ →L[ℝ] Lp ℝ ⊤ (intervalMeasure α₀ β₀) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_contRep1D_top α₀ β₀ hαβ u).toLp (fun t ↦ contRep1D α₀ β₀ u t)
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_contRep1D_top α₀ β₀ hαβ (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_contRep1D_top α₀ β₀ hαβ u).toLp _)
            ((memLp_contRep1D_top α₀ β₀ hαβ v).toLp _),
          (memLp_contRep1D_top α₀ β₀ hαβ u).coeFn_toLp,
          (memLp_contRep1D_top α₀ β₀ hαβ v).coeFn_toLp] with t h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, contRep1D_add]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_contRep1D_top α₀ β₀ hαβ (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_contRep1D_top α₀ β₀ hαβ u).toLp _),
          (memLp_contRep1D_top α₀ β₀ hαβ u).coeFn_toLp] with t hc hsm h1
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsm ⊢
        rw [hc, hsm, h1, contRep1D_smul] }
    (√(β₀ - α₀)) fun u ↦ by
      change ‖(memLp_contRep1D_top α₀ β₀ hαβ u).toLp (fun t ↦ contRep1D α₀ β₀ u t)‖ ≤ _
      rw [Lp.norm_def,
        eLpNorm_congr_ae (memLp_contRep1D_top α₀ β₀ hαβ u).coeFn_toLp,
        eLpNorm_exponent_top]
      · have hbd : eLpNormEssSup (fun t ↦ contRep1D α₀ β₀ u t) (intervalMeasure α₀ β₀) ≤
            ENNReal.ofReal (√(β₀ - α₀) * ‖h1ZeroDeriv1D α₀ β₀ u‖) := by
          refine eLpNormEssSup_le_of_ae_bound ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs]
          exact contRep1D_abs_le α₀ β₀ hαβ.le u (Ioo_subset_Icc_self ht)
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
        rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at htr
        have hd_le : ‖h1ZeroDeriv1D α₀ β₀ u‖ ≤ ‖u‖ := by
          rw [h1ZeroDeriv1D_norm]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
            rw [boxH1Zero_norm_sq, Fin.sum_univ_one]; exact le_add_of_nonneg_left (sq_nonneg _))
        exact htr.trans (mul_le_mul_of_nonneg_left hd_le (Real.sqrt_nonneg _))
      · exact (memLp_contRep1D_top α₀ β₀ hαβ u).aestronglyMeasurable

lemma h1Zero1DToLInf_mono_two (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (u : BoxH1Zero1D α₀ β₀) :
    lpMonoExp (le_top : (2 : ℝ≥0∞) ≤ ⊤) (h1Zero1DToLInf α₀ β₀ hαβ u) =
      h1ZeroVal1D α₀ β₀ u := by
  refine Lp.ext ?_
  have h1 := lpMonoExp_coeFn (le_top : (2 : ℝ≥0∞) ≤ ⊤) (h1Zero1DToLInf α₀ β₀ hαβ u)
  have h2 : (h1Zero1DToLInf α₀ β₀ hαβ u : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀]
      fun t ↦ contRep1D α₀ β₀ u t :=
    (memLp_contRep1D_top α₀ β₀ hαβ u).coeFn_toLp
  filter_upwards [h1, h2, contRep1D_ae_eq α₀ β₀ hαβ u] with t ht1 ht2 hc
  exact ht1.trans (ht2.trans hc)

private lemma isSlantDifferentiableAt_clampLp_top (α₀ β₀ : ℝ)
    (ua ub v₀ : Lp ℝ ⊤ (intervalMeasure α₀ β₀)) :
    IsSlantDifferentiableAt (clampLp (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua ub)
      (clampSlantDeriv (p := ⊤) (q := 2) (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua ub) v₀ := by
  let C_inf : ℝ := ((intervalMeasure α₀ β₀) Set.univ).toReal ^
    ((2 : ℝ≥0∞).toReal⁻¹ - (⊤ : ℝ≥0∞).toReal⁻¹)
  have hC_inf : 0 ≤ C_inf := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hlin_sub : ∀ c : Lp ℝ ⊤ (intervalMeasure α₀ β₀),
      IsSlantDifferentiableAt (fun v : Lp ℝ ⊤ (intervalMeasure α₀ β₀) ↦ v - c)
        (fun _ ↦ ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (intervalMeasure α₀ β₀))) v₀ := by
    intro c
    unfold IsSlantDifferentiableAt
    dsimp only [ContinuousLinearMap.id_apply]
    have heq : (fun h : Lp ℝ ⊤ (intervalMeasure α₀ β₀) ↦
        ‖v₀ + h - c - (v₀ - c) - h‖ / ‖h‖) = fun _ ↦ 0 := by
      ext h; simp
    rw [heq]; exact tendsto_const_nhds
  have h1 := isSlantDifferentiableAt_comp zero_le_one hC_inf (hlin_sub ua)
    (isSlantDifferentiableAt_maxZeroLp_top (q := 2) (by norm_num) (v₀ - ua))
    (Eventually.of_forall fun _ ↦ ContinuousLinearMap.norm_id_le)
    (Eventually.of_forall fun _ ↦ maxZeroSlantDeriv_opNorm_le (p := ⊤) (q := 2) le_top _)
  have h2 := isSlantDifferentiableAt_comp zero_le_one hC_inf (hlin_sub ub)
    (isSlantDifferentiableAt_maxZeroLp_top (q := 2) (by norm_num) (v₀ - ub))
    (Eventually.of_forall fun _ ↦ ContinuousLinearMap.norm_id_le)
    (Eventually.of_forall fun _ ↦ maxZeroSlantDeriv_opNorm_le (p := ⊤) (q := 2) le_top _)
  have hc1 : IsSlantDifferentiableAt
      (fun v : Lp ℝ ⊤ (intervalMeasure α₀ β₀) ↦
        maxZeroLp (p := ⊤) (q := 2) le_top (v - ua))
      (fun v : Lp ℝ ⊤ (intervalMeasure α₀ β₀) ↦
        maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (v - ua)) v₀ := by
    simpa only [ContinuousLinearMap.comp_id] using h1
  have hc2 : IsSlantDifferentiableAt
      (fun v : Lp ℝ ⊤ (intervalMeasure α₀ β₀) ↦
        maxZeroLp (p := ⊤) (q := 2) le_top (v - ub))
      (fun v : Lp ℝ ⊤ (intervalMeasure α₀ β₀) ↦
        maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (v - ub)) v₀ := by
    simpa only [ContinuousLinearMap.comp_id] using h2
  have hsum := isSlantDifferentiableAt_add
    (isSlantDifferentiableAt_const (lpMonoExp (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua) v₀) hc1
  have hsub := isSlantDifferentiableAt_sub hsum hc2
  simp only [zero_add] at hsub
  exact hsub

private lemma clampSlantDeriv_comp_eq_indicatorProj (α₀ β₀ : ℝ)
    (S : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    (S_adj_inf : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ ⊤ (intervalMeasure α₀ β₀))
    (hfac : ∀ v, lpMonoExp (le_top : (2 : ℝ≥0∞) ≤ ⊤) (S_adj_inf v) = S.adjoint v)
    (ua ub z : Lp ℝ ⊤ (intervalMeasure α₀ β₀))
    (hord : ∀ᵐ t ∂(intervalMeasure α₀ β₀), ua t ≤ ub t) {α : ℝ} :
    let I_z : Set ℝ := {t | ua t < z t ∧ z t ≤ ub t}
    let hI_meas : NullMeasurableSet I_z (intervalMeasure α₀ β₀) :=
      (nullMeasurableSet_lt (Lp.aestronglyMeasurable ua).aemeasurable
        (Lp.aestronglyMeasurable z).aemeasurable).inter
        (nullMeasurableSet_le (Lp.aestronglyMeasurable z).aemeasurable
          (Lp.aestronglyMeasurable ub).aemeasurable)
    ContinuousLinearMap.id ℝ _ + α⁻¹ •
      (clampSlantDeriv (p := ⊤) (q := 2) le_top ua ub z).comp (S_adj_inf.comp S) =
    ContinuousLinearMap.id ℝ _ +
      α⁻¹ • ((lpIndicatorProj I_z hI_meas).comp (S.adjoint.comp S)) := by
  intro I_z hI_meas
  refine ContinuousLinearMap.ext fun h ↦ ?_
  rw [add_apply, add_apply, smul_apply, smul_apply]
  congr 2
  change (clampSlantDeriv (p := ⊤) (q := 2) le_top ua ub z) (S_adj_inf (S h)) =
    lpIndicatorProj I_z hI_meas (S.adjoint (S h))
  refine Lp.ext ?_
  dsimp only [clampSlantDeriv]
  rw [sub_apply]
  have hfac_ae : (S_adj_inf (S h) : ℝ → ℝ) =ᵐ[intervalMeasure α₀ β₀]
      (S.adjoint (S h) : ℝ → ℝ) := by
    rw [← hfac (S h)]
    exact (lpMonoExp_coeFn (p := ⊤) (q := 2) le_top (S_adj_inf (S h))).symm
  filter_upwards [Lp.coeFn_sub
      (maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (z - ua) (S_adj_inf (S h)))
      (maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (z - ub) (S_adj_inf (S h))),
    maxZeroSlantDeriv_coeFn (p := ⊤) (q := 2) le_top (z - ua) (S_adj_inf (S h)),
    maxZeroSlantDeriv_coeFn (p := ⊤) (q := 2) le_top (z - ub) (S_adj_inf (S h)),
    Lp.coeFn_sub z ua, Lp.coeFn_sub z ub,
    lpIndicatorProj_coeFn I_z hI_meas (S.adjoint (S h)),
    hfac_ae, hord] with t hsub hm1 hm2 hs1 hs2 hpi hfc hab
  simp only [Pi.sub_apply] at hsub hs1 hs2
  rw [hsub, hm1, hm2, hs1, hs2, hpi, hfc]
  simp only [sub_pos, I_z]
  by_cases h1 : ua t < z t
  · by_cases h2 : ub t < z t
    · simp [h1, h2, not_le.mpr h2]
    · simp [h1, h2, not_lt.mp h2]
  · have h2 : ¬ ub t < z t := fun hlt ↦ h1 (hab.trans_lt hlt)
    simp [h1, h2]

private lemma isSlantDifferentiableAt_pdasResidual (α₀ β₀ : ℝ)
    (S : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    (S_adj_inf : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ ⊤ (intervalMeasure α₀ β₀))
    (p₀_inf ua ub : Lp ℝ ⊤ (intervalMeasure α₀ β₀)) {α : ℝ}
    (uStar : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    let F : Lp ℝ 2 (intervalMeasure α₀ β₀) → Lp ℝ 2 (intervalMeasure α₀ β₀) :=
      fun u ↦ u - clampLp (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua ub
        ((-α⁻¹) • (p₀_inf + S_adj_inf (S u)))
    let G_clm : Lp ℝ 2 (intervalMeasure α₀ β₀) →
        Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀) :=
      fun u ↦ ContinuousLinearMap.id ℝ _ + α⁻¹ •
        (clampSlantDeriv (p := ⊤) (q := 2) le_top ua ub
          ((-α⁻¹) • (p₀_inf + S_adj_inf (S u)))).comp (S_adj_inf.comp S)
    IsSlantDifferentiableAt F G_clm uStar := by
  intro F G_clm
  let L_aff : Lp ℝ 2 (intervalMeasure α₀ β₀) → Lp ℝ ⊤ (intervalMeasure α₀ β₀) :=
    fun u ↦ (-α⁻¹) • (p₀_inf + S_adj_inf (S u))
  let L_lin : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ ⊤ (intervalMeasure α₀ β₀) :=
    (-α⁻¹) • (S_adj_inf.comp S)
  have hL_sd : IsSlantDifferentiableAt L_aff (fun _ ↦ L_lin) uStar := by
    unfold IsSlantDifferentiableAt
    have heq : (fun h : Lp ℝ 2 (intervalMeasure α₀ β₀) ↦
        ‖L_aff (uStar + h) - L_aff uStar - L_lin h‖ / ‖h‖) = fun _ ↦ 0 := by
      ext h
      have hsub : L_aff (uStar + h) - L_aff uStar = L_lin h := by
        dsimp only [L_aff, L_lin]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, map_add]
        module
      simp [hsub]
    rw [heq]; exact tendsto_const_nhds
  let C_inf : ℝ := ((intervalMeasure α₀ β₀) Set.univ).toReal ^
    ((2 : ℝ≥0∞).toReal⁻¹ - (⊤ : ℝ≥0∞).toReal⁻¹)
  have hC_inf : 0 ≤ C_inf := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hclamp_sd := isSlantDifferentiableAt_clampLp_top α₀ β₀ ua ub (L_aff uStar)
  have hcomp_sd := isSlantDifferentiableAt_comp (norm_nonneg L_lin)
    (by linarith [hC_inf] : 0 ≤ 2 * C_inf)
    hL_sd hclamp_sd
    (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun d ↦ by
      dsimp only [clampSlantDeriv]
      calc ‖maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (L_aff uStar + d - ua) -
              maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (L_aff uStar + d - ub)‖
          ≤ ‖maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (L_aff uStar + d - ua)‖ +
              ‖maxZeroSlantDeriv (p := ⊤) (q := 2) le_top (L_aff uStar + d - ub)‖ :=
            norm_sub_le _ _
        _ ≤ C_inf + C_inf := add_le_add
            (maxZeroSlantDeriv_opNorm_le (p := ⊤) (q := 2) le_top _)
            (maxZeroSlantDeriv_opNorm_le (p := ⊤) (q := 2) le_top _)
        _ = 2 * C_inf := by ring)
  let E2 := Lp ℝ 2 (intervalMeasure α₀ β₀)
  have hsub := isSlantDifferentiableAt_sub
    (isSlantDifferentiableAt_clm (ContinuousLinearMap.id ℝ E2) uStar) hcomp_sd
  unfold IsSlantDifferentiableAt at hsub ⊢
  refine hsub.congr fun h ↦ ?_
  dsimp only
  have heq : G_clm (uStar + h) h =
      (ContinuousLinearMap.id ℝ E2 -
        (clampSlantDeriv (p := ⊤) (q := 2) le_top ua ub (L_aff (uStar + h))).comp L_lin) h := by
    dsimp only [G_clm, L_aff, L_lin]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      neg_smul, neg_apply, map_neg, map_smul, sub_neg_eq_add]
    rfl
  rw [heq]; rfl

private lemma pdas_elliptic1D_local_superlinear_of_equiv (α₀ β₀ : ℝ)
    (F : Lp ℝ 2 (intervalMeasure α₀ β₀) → Lp ℝ 2 (intervalMeasure α₀ β₀))
    (G_clm : Lp ℝ 2 (intervalMeasure α₀ β₀) →
      Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    {B : ℝ} (hB_pos : 0 < B)
    {uStar : Lp ℝ 2 (intervalMeasure α₀ β₀)} (hzero : F uStar = 0)
    (h0 : IsSlantDifferentiableAt F G_clm uStar)
    (G : Lp ℝ 2 (intervalMeasure α₀ β₀) →
      Lp ℝ 2 (intervalMeasure α₀ β₀) ≃L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    (hG_spec : ∀ u, (G u : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀)) =
      G_clm u)
    (hG_inv : ∀ u, ‖((G u).symm : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ]
      Lp ℝ 2 (intervalMeasure α₀ β₀))‖ ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u₀ ∈ Metric.closedBall uStar δ,
        let u n := (newtonStep F G)^[n] u₀
        (∀ n, u n ∈ Metric.closedBall uStar δ) ∧
        Tendsto (fun n ↦ ‖u n - uStar‖) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ‖u (n + 1) - uStar‖ / ‖u n - uStar‖) atTop (𝓝 0) := by
  have hF_sd : IsSlantDifferentiableAt F (fun u ↦ (G u : _ →L[ℝ] _)) uStar := by
    have hEq : (fun u ↦ (G u : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ]
        Lp ℝ 2 (intervalMeasure α₀ β₀))) = G_clm := funext hG_spec
    exact hEq.symm ▸ h0
  obtain ⟨δ, hδ_pos, _, hconv⟩ :=
    semismoothNewton_local_superlinear one_pos hB_pos hzero hF_sd (fun z _ ↦ hG_inv z)
  exact ⟨δ, hδ_pos, hconv⟩

/-- **Unconditional local Q-superlinear convergence of semismooth Newton / PDAS for 1D
box-constrained Dirichlet elliptic optimal control**:
given a bounded control-to-state map `S : L²(α₀, β₀) →L[ℝ] L²(α₀, β₀)` whose adjoint `S^*`
factors through `L^∞(α₀, β₀)` via `S_adj_inf : L² →L[ℝ] L^∞` (instantiated unconditionally
for 1D Dirichlet control by `h1Zero1DToLInf ∘ dirichletAdjoint`!), and `L^∞` box bounds
`ua, ub`, the reduced KKT equation `F(u) = u - clamp(ua, ub, -α⁻¹ (p₀ + S^* S u)) = 0` is
slant-differentiable on `L²(α₀, β₀)` with uniformly invertible slant derivative, so
semismooth Newton converges Q-superlinearly in a neighborhood of the optimal control `u*`. -/
@[main_result, folklore]
theorem pdas_elliptic1D_local_superlinear (α₀ β₀ : ℝ) (_hαβ : α₀ < β₀)
    (S : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    (S_adj_inf : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ ⊤ (intervalMeasure α₀ β₀))
    (hfac : ∀ v, lpMonoExp (le_top : (2 : ℝ≥0∞) ≤ ⊤) (S_adj_inf v) = S.adjoint v)
    (p₀_inf ua ub : Lp ℝ ⊤ (intervalMeasure α₀ β₀))
    (hord : ∀ᵐ t ∂(intervalMeasure α₀ β₀), ua t ≤ ub t) {α : ℝ} (hα : 0 < α)
    {uStar : Lp ℝ 2 (intervalMeasure α₀ β₀)}
    (hzero : uStar - clampLp (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua ub
      ((-α⁻¹) • (p₀_inf + S_adj_inf (S uStar))) = 0) :
    let F : Lp ℝ 2 (intervalMeasure α₀ β₀) → Lp ℝ 2 (intervalMeasure α₀ β₀) :=
      fun u ↦ u - clampLp (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua ub
        ((-α⁻¹) • (p₀_inf + S_adj_inf (S u)))
    ∃ (G : Lp ℝ 2 (intervalMeasure α₀ β₀) →
        Lp ℝ 2 (intervalMeasure α₀ β₀) ≃L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
      (δ : ℝ), 0 < δ ∧
      (∀ u, (G u : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀)) =
        ContinuousLinearMap.id ℝ _ + α⁻¹ •
          (clampSlantDeriv (p := ⊤) (q := 2) (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua ub
            ((-α⁻¹) • (p₀_inf + S_adj_inf (S u)))).comp (S_adj_inf.comp S)) ∧
      ∀ u₀ ∈ Metric.closedBall uStar δ,
        let u n := (newtonStep F G)^[n] u₀
        (∀ n, u n ∈ Metric.closedBall uStar δ) ∧
        Tendsto (fun n ↦ ‖u n - uStar‖) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ‖u (n + 1) - uStar‖ / ‖u n - uStar‖) atTop (𝓝 0) := by
  intro F
  have hG_equiv : ∀ u, ∃ e : Lp ℝ 2 (intervalMeasure α₀ β₀) ≃L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀),
      (e : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀)) =
        ContinuousLinearMap.id ℝ _ + α⁻¹ •
          (clampSlantDeriv (p := ⊤) (q := 2) (le_top : (2 : ℝ≥0∞) ≤ ⊤) ua ub
            ((-α⁻¹) • (p₀_inf + S_adj_inf (S u)))).comp (S_adj_inf.comp S) ∧
      ‖(e.symm : Lp ℝ 2 (intervalMeasure α₀ β₀) →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))‖ ≤
        2 + α⁻¹ * ‖S‖ ^ 2 := fun u ↦ by
    rw [clampSlantDeriv_comp_eq_indicatorProj α₀ β₀ S S_adj_inf hfac ua ub _ hord]
    exact pdasSlantDeriv_equiv S hα _ _
  obtain ⟨G, hG_all⟩ := Classical.skolem.mp hG_equiv
  have hG_spec : ∀ u, _ := fun u ↦ (hG_all u).1
  have hG_inv : ∀ u, _ := fun u ↦ (hG_all u).2
  have h0 := isSlantDifferentiableAt_pdasResidual α₀ β₀ S S_adj_inf p₀_inf ua ub (α := α) uStar
  obtain ⟨δ, hδ_pos, hconv⟩ :=
    pdas_elliptic1D_local_superlinear_of_equiv α₀ β₀ F _ (by positivity) hzero h0 G hG_spec hG_inv
  exact ⟨G, δ, hδ_pos, hG_spec, hconv⟩

end Elliptic1DSuperlinear

end OptimizationDynamics.OptimalControl.PDAS
