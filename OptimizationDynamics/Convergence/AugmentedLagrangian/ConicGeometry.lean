/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Projection
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Closed convex cone geometry and Moreau decomposition

This module develops closed convex cone geometry in arbitrary real Hilbert spaces for the conic
Augmented Lagrangian and Rockafellar Method of Multipliers:

* `polarCone K` and `IsClosedConvexCone K`.
* `moreau_cone_decomposition`, `infDist_cone_eq_norm_polar_proj`, `polarCone_polar_cone_eq`,
  `norm_polar_proj_add_le`.
* `hasFDerivAt_half_norm_polar_proj_sq` and `convexOn_half_norm_polar_proj_sq`.
* `IsConeConvex` (`(-K)`-convexity / `K`-concavity), affine special case, inner-product convexity,
  and finite Jensen inequality (`IsConeConvex.map_sum_sub_mem`).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section PolarConeAndMoreau

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The **polar cone** `K° = {μ | ∀ k ∈ K, ⟪μ, k⟫ ≤ 0}` of a subset `K ⊆ Y`.
For `K = {0}`, `K° = univ`; for `K = {y | y ≤ 0}`, `K° = {y | 0 ≤ y}`. -/
def polarCone (K : Set Y) : Set Y :=
  {μ | ∀ k ∈ K, ⟪μ, k⟫_ℝ ≤ 0}

/-- A subset `K ⊆ Y` is a nonempty closed convex cone. -/
structure IsClosedConvexCone (K : Set Y) : Prop where
  nonempty : K.Nonempty
  isClosed : IsClosed K
  convex : Convex ℝ K
  smul_mem : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃k : Y⦄, k ∈ K → t • k ∈ K

attribute [nolint provenance taxonomy]
  IsClosedConvexCone.nonempty
  IsClosedConvexCone.isClosed
  IsClosedConvexCone.convex
  IsClosedConvexCone.smul_mem

omit [CompleteSpace Y] in
/-- Every closed convex cone contains `0`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem IsClosedConvexCone.zero_mem {K : Set Y} (hK : IsClosedConvexCone K) : (0 : Y) ∈ K := by
  obtain ⟨k, hk⟩ := hK.nonempty
  simpa using hK.smul_mem le_rfl hk

omit [CompleteSpace Y] in
/-- Every closed convex cone is closed under addition. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem IsClosedConvexCone.add_mem {K : Set Y} (hK : IsClosedConvexCone K)
    {k₁ k₂ : Y} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K) : k₁ + k₂ ∈ K := by
  have hmid : (1 / 2 : ℝ) • k₁ + (1 / 2 : ℝ) • k₂ ∈ K :=
    hK.convex h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
  have h2 := hK.smul_mem (by norm_num : (0 : ℝ) ≤ 2) hmid
  rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul]
    at h2
  exact h2

omit [CompleteSpace Y] in
/-- The polar cone of any subset is a nonempty closed convex cone. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem isClosedConvexCone_polar_cone (K : Set Y) : IsClosedConvexCone (polarCone K) where
  nonempty := ⟨0, fun _ _ ↦ by simp⟩
  isClosed := by
    have heq : polarCone K = ⋂ k ∈ K, {μ : Y | ⟪μ, k⟫_ℝ ≤ 0} := by
      ext μ; simp [polarCone]
    rw [heq]
    exact isClosed_biInter fun k _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  convex := fun _ h₁ _ h₂ a b ha hb _ k hk ↦ by
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h₁ k hk))
      (mul_nonpos_of_nonneg_of_nonpos hb (h₂ k hk))
  smul_mem := fun _ ht _ hμ k hk ↦ by
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hμ k hk)

omit [CompleteSpace Y] in
/-- The polar cone of `{0}` is the whole space. -/
@[simp, convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem polarCone_singleton_zero : polarCone ({0} : Set Y) = Set.univ := by
  ext μ; simp [polarCone]

/-- Projection onto `polarCone K` always lands in `polarCone K`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem metricProjection_polar_cone_mem {K : Set Y} (v : Y) :
    metricProjection (polarCone K) v ∈ polarCone K := by
  have hc := isClosedConvexCone_polar_cone K
  exact (isMetricProjection_metricProjection hc.nonempty hc.isClosed.isComplete hc.convex).mem v

/-- **Moreau's cone decomposition theorem.** For any closed convex cone `K ⊆ Y` in a real Hilbert
space and any `v ∈ Y`:
1. `metricProjection K v ∈ K`,
2. `v - metricProjection K v ∈ polarCone K`,
3. `⟪metricProjection K v, v - metricProjection K v⟫ = 0`,
4. `metricProjection (polarCone K) v = v - metricProjection K v`, and
5. `‖v‖ ^ 2 = ‖metricProjection K v‖ ^ 2 + ‖metricProjection (polarCone K) v‖ ^ 2`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem moreau_cone_decomposition {K : Set Y} (hK : IsClosedConvexCone K) (v : Y) :
    let p := metricProjection K v
    let q := v - p
    p ∈ K ∧ q ∈ polarCone K ∧ ⟪p, q⟫_ℝ = 0 ∧
      metricProjection (polarCone K) v = q ∧
      ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  intro p q
  have hP := isMetricProjection_metricProjection hK.nonempty hK.isClosed.isComplete hK.convex
  have hpK : p ∈ K := hP.mem v
  have hvi : ∀ u ∈ K, ⟪q, u - p⟫_ℝ ≤ 0 := fun u hu ↦ hP.inner_sub_apply_le_zero v hu
  have horth : ⟪p, q⟫_ℝ = 0 := by
    have h0 : ⟪q, 0 - p⟫_ℝ ≤ 0 := hvi 0 hK.zero_mem
    have h2 : ⟪q, (2 : ℝ) • p - p⟫_ℝ ≤ 0 := hvi ((2 : ℝ) • p) (hK.smul_mem (by norm_num) hpK)
    rw [zero_sub, inner_neg_right] at h0
    rw [show (2 : ℝ) • p - p = p by module] at h2
    rw [real_inner_comm]
    linarith
  have hqP : q ∈ polarCone K := by
    intro k hk
    have hadd := hvi (p + k) (hK.add_mem hpK hk)
    simpa [add_sub_cancel_left] using hadd
  have hPpol_cone := isClosedConvexCone_polar_cone K
  have hPpol := isMetricProjection_metricProjection hPpol_cone.nonempty
    hPpol_cone.isClosed.isComplete hPpol_cone.convex
  have hproj_pol : metricProjection (polarCone K) v = q := by
    refine hPpol.eq_of_inner_le_zero hqP fun μ hμ ↦ ?_
    have hvq : v - q = p := by dsimp [q]; abel
    rw [hvq, inner_sub_right, horth, sub_zero, real_inner_comm]
    exact hμ p hpK
  have hpyth : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    have hv : v = p + q := by dsimp [q]; abel
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, horth]
    ring
  exact ⟨hpK, hqP, horth, hproj_pol, hpyth⟩

/-- `Metric.infDist v K = ‖metricProjection (polarCone K) v‖` for any closed convex cone `K`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem infDist_cone_eq_norm_polar_proj {K : Set Y} (hK : IsClosedConvexCone K) (v : Y) :
    Metric.infDist v K = ‖metricProjection (polarCone K) v‖ := by
  have hP := isMetricProjection_metricProjection hK.nonempty hK.isClosed.isComplete hK.convex
  have hm := moreau_cone_decomposition hK v
  rw [hm.2.2.2.1]
  have hinf := hP.norm_sub_apply_eq_iInf v
  rw [Metric.infDist_eq_iInf]
  simpa only [dist_eq_norm] using hinf.symm

/-- **Bipolar theorem** for closed convex cones in a real Hilbert space: `(K°)° = K`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem polarCone_polar_cone_eq {K : Set Y} (hK : IsClosedConvexCone K) :
    polarCone (polarCone K) = K := by
  ext v
  constructor
  · intro hv
    have hm := moreau_cone_decomposition hK v
    have hq_norm : ‖v - metricProjection K v‖ ^ 2 = 0 := by
      have h1 : ⟪v - metricProjection K v, v⟫_ℝ ≤ 0 := by
        rw [real_inner_comm]; exact hv _ hm.2.1
      have h2 : ⟪v - metricProjection K v, metricProjection K v⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact hm.2.2.1
      have h3 : ‖v - metricProjection K v‖ ^ 2 =
          ⟪v - metricProjection K v, v⟫_ℝ - ⟪v - metricProjection K v, metricProjection K v⟫_ℝ := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      exact le_antisymm (by linarith) (sq_nonneg _)
    have heq : v = metricProjection K v :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq_norm))
    rw [heq]; exact hm.1
  · intro hv μ hμ
    rw [real_inner_comm]
    exact hμ v hv

/-- Adding an element of `K` cannot increase `‖metricProjection (polarCone K) ·‖`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem norm_polar_proj_add_le {K : Set Y} (hK : IsClosedConvexCone K) (v : Y)
    {k : Y} (hk : k ∈ K) :
    ‖metricProjection (polarCone K) (v + k)‖ ≤ ‖metricProjection (polarCone K) v‖ := by
  have hPK := isMetricProjection_metricProjection hK.nonempty hK.isClosed.isComplete hK.convex
  rw [← infDist_cone_eq_norm_polar_proj hK, ← infDist_cone_eq_norm_polar_proj hK]
  calc Metric.infDist (v + k) K
      ≤ dist (v + k) (metricProjection K v + k) :=
        Metric.infDist_le_dist_of_mem (hK.add_mem (hPK.mem v) hk)
    _ = ‖v - metricProjection K v‖ := by simp [dist_eq_norm]
    _ = Metric.infDist v K := by
        rw [infDist_cone_eq_norm_polar_proj hK, (moreau_cone_decomposition hK v).2.2.2.1]

/-- **Distance-squared function to a closed convex cone is Fréchet differentiable** with gradient
`metricProjection (polarCone K) v`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem hasFDerivAt_half_norm_polar_proj_sq {K : Set Y} (hK : IsClosedConvexCone K) (v : Y) :
    HasFDerivAt (fun w : Y ↦ (1 / 2 : ℝ) * ‖metricProjection (polarCone K) w‖ ^ 2)
      (innerSL ℝ (metricProjection (polarCone K) v)) v := by
  let Ppol := metricProjection (polarCone K)
  have hPK := isMetricProjection_metricProjection hK.nonempty hK.isClosed.isComplete hK.convex
  have hsub (w : Y) : w - Ppol w = metricProjection K w := by
    have hq : Ppol w = w - metricProjection K w := (moreau_cone_decomposition hK w).2.2.2.1
    rw [hq]; abel
  have hlow (w : Y) :
      ⟪Ppol v, w - v⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖Ppol w‖ ^ 2 - (1 / 2 : ℝ) * ‖Ppol v‖ ^ 2 := by
    have h1 : ⟪Ppol v, metricProjection K w⟫_ℝ ≤ 0 := by
      have hm := (moreau_cone_decomposition hK v).2.1 _ (hPK.mem w)
      have hq : Ppol v = v - metricProjection K v := (moreau_cone_decomposition hK v).2.2.2.1
      rwa [hq]
    have h2 : ‖Ppol v‖ ^ 2 = ⟪Ppol v, v⟫_ℝ := by
      have hv : v = metricProjection K v + Ppol v := by rw [← hsub v]; abel
      have horth : ⟪Ppol v, metricProjection K v⟫_ℝ = 0 := by
        have hm := moreau_cone_decomposition hK v
        have hq : Ppol v = v - metricProjection K v := hm.2.2.2.1
        rw [real_inner_comm, hq]
        exact hm.2.2.1
      calc ‖Ppol v‖ ^ 2 = ⟪Ppol v, Ppol v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Ppol v, metricProjection K v⟫_ℝ + ⟪Ppol v, Ppol v⟫_ℝ := by rw [horth, zero_add]
        _ = ⟪Ppol v, metricProjection K v + Ppol v⟫_ℝ := (inner_add_right _ _ _).symm
        _ = ⟪Ppol v, v⟫_ℝ := by rw [← hv]
    have h3 : ⟪Ppol v, w - v⟫_ℝ ≤ ⟪Ppol v, Ppol w⟫_ℝ - ‖Ppol v‖ ^ 2 := by
      have hw : w = metricProjection K w + Ppol w := by rw [← hsub w]; abel
      have hvw : ⟪Ppol v, w - v⟫_ℝ = ⟪Ppol v, w⟫_ℝ - ⟪Ppol v, v⟫_ℝ := inner_sub_right _ _ _
      rw [hvw, ← h2]
      conv_lhs => rw [hw]
      rw [inner_add_right]
      linarith
    have hcs : ⟪Ppol v, Ppol w⟫_ℝ ≤ (1 / 2 : ℝ) * ‖Ppol v‖ ^ 2 + (1 / 2 : ℝ) * ‖Ppol w‖ ^ 2 := by
      have := real_inner_le_norm (Ppol v) (Ppol w)
      nlinarith [sq_nonneg (‖Ppol v‖ - ‖Ppol w‖)]
    linarith
  have hup (w : Y) :
      (1 / 2 : ℝ) * ‖Ppol w‖ ^ 2 - (1 / 2 : ℝ) * ‖Ppol v‖ ^ 2 ≤
        ⟪Ppol v, w - v⟫_ℝ + (1 / 2 : ℝ) * ‖w - v‖ ^ 2 := by
    have hnear : ‖Ppol w‖ ≤ ‖w - metricProjection K v‖ := by
      rw [show Ppol w = w - metricProjection K w from (moreau_cone_decomposition hK w).2.2.2.1]
      exact hPK.norm_sub_apply_le w (hPK.mem v)
    have hsq : ‖Ppol w‖ ^ 2 ≤ ‖w - metricProjection K v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnear 2
    have hsplit : w - metricProjection K v = Ppol v + (w - v) := by
      rw [← hsub v]; abel
    rw [hsplit, norm_add_sq_real] at hsq
    linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Y) (show 0 < 2 * ε by linarith)] with h hh
  have hnorm : ‖h‖ ≤ 2 * ε := by
    have hlt : dist h 0 < 2 * ε := Metric.mem_ball.mp hh
    rw [dist_zero_right] at hlt
    exact hlt.le
  have hl := hlow (v + h)
  have hu := hup (v + h)
  rw [add_sub_cancel_left] at hl hu
  simp only [innerSL_apply_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · linarith [sq_nonneg ‖h‖, mul_nonneg hε.le (norm_nonneg h)]
  · have : (1 / 2 : ℝ) * ‖h‖ ^ 2 ≤ ε * ‖h‖ := by nlinarith [norm_nonneg h]
    linarith

/-- For a closed convex cone `K`, `w ↦ (1 / 2) * ‖metricProjection (polarCone K) w‖ ^ 2` is
convex on `Y`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem convexOn_half_norm_polar_proj_sq {K : Set Y} (hK : IsClosedConvexCone K) :
    ConvexOn ℝ Set.univ (fun w : Y ↦ (1 / 2 : ℝ) * ‖metricProjection (polarCone K) w‖ ^ 2) := by
  let Ppol := metricProjection (polarCone K)
  have hPK := isMetricProjection_metricProjection hK.nonempty hK.isClosed.isComplete hK.convex
  have hnorm_eq (w : Y) : ‖Ppol w‖ = ‖w - metricProjection K w‖ := by
    dsimp [Ppol]
    rw [(moreau_cone_decomposition hK w).2.2.2.1]
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let p₁ := metricProjection K w₁
  let p₂ := metricProjection K w₂
  have hp_mem : a • p₁ + b • p₂ ∈ K := hK.convex (hPK.mem w₁) (hPK.mem w₂) ha hb hab
  have hle1 : ‖Ppol (a • w₁ + b • w₂)‖ ≤ ‖(a • w₁ + b • w₂) - (a • p₁ + b • p₂)‖ := by
    rw [hnorm_eq]
    exact hPK.norm_sub_apply_le _ hp_mem
  have hle2 : ‖(a • w₁ + b • w₂) - (a • p₁ + b • p₂)‖ ≤ a * ‖Ppol w₁‖ + b * ‖Ppol w₂‖ := by
    have hEq : (a • w₁ + b • w₂) - (a • p₁ + b • p₂) = a • (w₁ - p₁) + b • (w₂ - p₂) := by module
    rw [hEq]
    calc ‖a • (w₁ - p₁) + b • (w₂ - p₂)‖
        ≤ ‖a • (w₁ - p₁)‖ + ‖b • (w₂ - p₂)‖ := norm_add_le _ _
      _ = a * ‖w₁ - p₁‖ + b * ‖w₂ - p₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * ‖Ppol w₁‖ + b * ‖Ppol w₂‖ := by rw [← hnorm_eq w₁, ← hnorm_eq w₂]
  have hsq : ‖Ppol (a • w₁ + b • w₂)‖ ^ 2 ≤ (a * ‖Ppol w₁‖ + b * ‖Ppol w₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle1.trans hle2) 2
  have hconv_sq : (a * ‖Ppol w₁‖ + b * ‖Ppol w₂‖) ^ 2 ≤
      a * ‖Ppol w₁‖ ^ 2 + b * ‖Ppol w₂‖ ^ 2 := by
    have hdiff : (a + b) * (a * ‖Ppol w₁‖ ^ 2 + b * ‖Ppol w₂‖ ^ 2) -
        (a * ‖Ppol w₁‖ + b * ‖Ppol w₂‖) ^ 2 = a * b * (‖Ppol w₁‖ - ‖Ppol w₂‖) ^ 2 := by ring
    rw [hab, one_mul] at hdiff
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖Ppol w₁‖ - ‖Ppol w₂‖))]
  linarith

end PolarConeAndMoreau

section ConicAugmentedLagrangian

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A map `g : X → Y` is **`(-K)`-convex** (equivalently `K`-concave) on `s` if for all
`x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`, `g (a • x + b • y) - (a • g x + b • g y) ∈ K`.
For `K = {0}` this means `g` is affine; for `K = {y | y ≤ 0}` this means `g` is convex. -/
def IsConeConvex (K : Set Y) (g : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    g (a • x + b • y) - (a • g x + b • g y) ∈ K

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Every affine map `x ↦ A x - b` is `(-K)`-convex for any closed convex cone `K`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem isConeConvex_affine {K : Set Y} (hK : IsClosedConvexCone K)
    (A : X →L[ℝ] Y) (b : Y) (s : Set X) :
    IsConeConvex K (fun x ↦ A x - b) s := by
  intro x _ y _ a c _ _ hac
  have hzero : A (a • x + c • y) - b - (a • (A x - b) + c • (A y - b)) = 0 := by
    rw [map_add, map_smul, map_smul]
    calc a • A x + c • A y - b - (a • (A x - b) + c • (A y - b))
        = (a + c - 1) • b := by module
      _ = 0 := by rw [hac, sub_self, zero_smul]
  rw [hzero]
  exact hK.zero_mem

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Pairing a `(-K)`-convex map with any `μ ∈ polarCone K` produces a real convex function. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem IsConeConvex.convex_on_inner_left {K : Set Y} {g : X → Y} {s : Set X}
    (hs : Convex ℝ s) (hg : IsConeConvex K g s) {μ : Y} (hμ : μ ∈ polarCone K) :
    ConvexOn ℝ s (fun x ↦ ⟪μ, g x⟫_ℝ) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem := hg hx hy ha hb hab
  have hle : ⟪μ, g (a • x + b • y) - (a • g x + b • g y)⟫_ℝ ≤ 0 := hμ _ hmem
  rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right] at hle
  simp only [smul_eq_mul]
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Finite Jensen inequality for a `(-K)`-convex map:
`g (∑ i ∈ t, w i • x i) - ∑ i ∈ t, w i • g (x i) ∈ K`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem IsConeConvex.map_sum_sub_mem {K : Set Y} (hK : IsClosedConvexCone K)
    {g : X → Y} {s : Set X} (hs : Convex ℝ s) (hg : IsConeConvex K g s)
    {ι : Type*} (t : Finset ι) {w : ι → ℝ} {x : ι → X}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hx : ∀ i ∈ t, x i ∈ s) :
    g (∑ i ∈ t, w i • x i) - ∑ i ∈ t, w i • g (x i) ∈ K := by
  classical
  induction t using Finset.induction_on generalizing w with
  | empty => simp at hw1
  | @insert a t' ha ih =>
    rw [Finset.sum_insert ha] at hw1 ⊢
    rw [Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw0 a (Finset.mem_insert_self a t')
    have hsum' : 0 ≤ ∑ i ∈ t', w i :=
      Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)
    by_cases hzero : ∑ i ∈ t', w i = 0
    · have hwa1 : w a = 1 := by linarith
      have hwz : ∀ i ∈ t', w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          hw0 i (Finset.mem_insert_of_mem hi)).mp hzero
      have hsx : ∑ i ∈ t', w i • x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwz i hi]
      have hsg : ∑ i ∈ t', w i • g (x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwz i hi]
      rw [hwa1, one_smul, one_smul, hsx, hsg, add_zero, add_zero, sub_self]
      exact hK.zero_mem
    · have hpos : 0 < ∑ i ∈ t', w i := lt_of_le_of_ne hsum' (Ne.symm hzero)
      let S := ∑ i ∈ t', w i
      let w' : ι → ℝ := fun i ↦ S⁻¹ * w i
      have hw'0 : ∀ i ∈ t', 0 ≤ w' i := fun i hi ↦
        mul_nonneg (inv_nonneg.mpr hpos.le) (hw0 i (Finset.mem_insert_of_mem hi))
      have hw'1 : ∑ i ∈ t', w' i = 1 := by
        dsimp [w']; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hpos.ne'
      have hx' : ∀ i ∈ t', x i ∈ s := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
      have hcomb_mem : ∑ i ∈ t', w' i • x i ∈ s := hs.sum_mem hw'0 hw'1 hx'
      have hih : g (∑ i ∈ t', w' i • x i) - ∑ i ∈ t', w' i • g (x i) ∈ K :=
        ih hw'0 hw'1 hx'
      have hstep := hg (hx a (Finset.mem_insert_self a t')) hcomb_mem hwa hpos.le hw1
      have hEq1 : S • ∑ i ∈ t', w' i • x i = ∑ i ∈ t', w i • x i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp [w']; rw [smul_smul, mul_inv_cancel_left₀ hpos.ne']
      have hEq2 : S • ∑ i ∈ t', w' i • g (x i) = ∑ i ∈ t', w i • g (x i) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp [w']; rw [smul_smul, mul_inv_cancel_left₀ hpos.ne']
      have hscaled : S • (g (∑ i ∈ t', w' i • x i) - ∑ i ∈ t', w' i • g (x i)) ∈ K :=
        hK.smul_mem hpos.le hih
      have hadd := hK.add_mem hstep hscaled
      rw [smul_sub, hEq2] at hadd
      rw [← hEq1]
      convert hadd using 1
      abel

end ConicAugmentedLagrangian

end OptimizationDynamics
