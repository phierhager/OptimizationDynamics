/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OptimizationDynamics.Prox.RobinsonUrsescu
public import OptimizationDynamics.VI.NormalConeCharacterization
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Infinite-dimensional Lagrange multiplier theory (`2.20`)

This module proves the Zowe–Kurcyusz / Robinson Lagrange multiplier theorem (`[zowe1979]`) in
arbitrary real Banach spaces and derives its Hilbert-space adjoint KKT corollary:

* **`zowe_kurcyusz_lagrange_multipliers`**: at a local minimizer `xStar` of a Fréchet
  differentiable objective `f : X → ℝ` over `{x ∈ C | g x ∈ K}` (with closed convex `C ⊆ X`,
  closed convex cone `K ⊆ Y`, and `g` strictly Fréchet differentiable at `xStar`), if the
  Robinson–Zowe–Kurcyusz regularity condition
  `0 ∈ core (⋃ x ∈ C, ⋃ k ∈ K, {g xStar + Dg (x - xStar) - k})` holds, then there exists a
  continuous Lagrange multiplier `lam : StrongDual ℝ Y` in the dual cone (`∀ k ∈ K, 0 ≤ lam k`)
  satisfying complementary slackness `lam (g xStar) = 0` and Lagrangian stationarity
  `-(Df - lam.comp Dg) ∈ normalCone C xStar` (equivalently
  `∀ x ∈ C, 0 ≤ Df (x - xStar) - lam (Dg (x - xStar))`).
* **`zowe_kurcyusz_hilbert_adjoint_kkt`**: Hilbert-space Riesz/adjoint KKT formulation yielding
  `v : Y_H` with `∀ k ∈ K, 0 ≤ ⟪v, k⟫_ℝ`, `⟪v, g xStar⟫_ℝ = 0`, and
  `∀ x ∈ C, 0 ≤ ⟪gradf - Dg.adjoint v, x - xStar⟫_ℝ`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexAnalysis

section ZoweKurcyusz

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Linearized optimality lemma** (`[zowe1979]`): under the Zowe–Kurcyusz regularity condition,
every linearized feasible point `x ∈ C` with `g xStar + Dg (x - xStar) ∈ K` satisfies
`0 ≤ Df (x - xStar)`. Proved via `robinson_generalized_equation_stability` (`2.01`). -/
private lemma linearized_descent_nonneg
    {f : X → ℝ} {Df : StrongDual ℝ X} {g : X → Y} {Dg : X →L[ℝ] Y}
    {C : Set X} {K : Set Y} {xStar : X}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hxStar_C : xStar ∈ C) (hxStar_K : g xStar ∈ K)
    (hmin : IsLocalMinOn f {x ∈ C | g x ∈ K} xStar)
    (hf : HasFDerivAt f Df xStar) (hg : HasStrictFDerivAt g Dg xStar)
    (hcore : IsAlgebraicInterior (⋃ x ∈ C, ⋃ k ∈ K, {g xStar + Dg (x - xStar) - k}) 0) :
    ∀ x ∈ C, g xStar + Dg (x - xStar) ∈ K → 0 ≤ Df (x - xStar) := by
  classical
  let G : X → Set Y := fun u ↦ if u ∈ C then K else ∅
  have hG_graph : {p : X × Y | p.2 ∈ G p.1} = C ×ˢ K := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, G]
    by_cases hp1 : p.1 ∈ C <;> simp [hp1]
  have hGclosed : IsClosed {p : X × Y | p.2 ∈ G p.1} := by
    rw [hG_graph]
    exact hC_closed.prod hK_closed
  have hGconv : Convex ℝ {p : X × Y | p.2 ∈ G p.1} := by
    rw [hG_graph]
    exact hC_conv.prod hK_conv
  let f_neg : X → Y := fun u ↦ -g u
  let Df_neg : X →L[ℝ] Y := -Dg
  have hg_neg : HasStrictFDerivAt f_neg Df_neg xStar :=
    hasStrictFDerivAt_iff_isLittleO.mpr <|
      (hg.isLittleO.neg_left.congr_left fun p ↦ by
        simp only [f_neg, Df_neg, FunLike.coe_neg, Pi.neg_apply]
        abel)
  have h0G : -f_neg xStar ∈ G xStar := by
    simpa [f_neg, G, hxStar_C] using hxStar_K
  have hcore_neg : IsAlgebraicInterior
      (⋃ u, {y | y - (f_neg xStar + Df_neg (u - xStar)) ∈ G u}) 0 := by
    refine ⟨mem_iUnion.mpr ⟨xStar, ?_⟩, fun d ↦ ?_⟩
    · simpa [f_neg, Df_neg, G, hxStar_C] using hxStar_K
    · obtain ⟨t, htpos, htd⟩ := hcore.2 (-d)
      rw [zero_add, smul_neg] at htd
      rcases mem_iUnion₂.mp htd with ⟨x, hxC, htd'⟩
      rcases mem_iUnion₂.mp htd' with ⟨k, hkK, hEq⟩
      rw [mem_singleton_iff] at hEq
      refine ⟨t, htpos, mem_iUnion.mpr ⟨x, ?_⟩⟩
      have heq' : (0 + t • d) - (f_neg xStar + Df_neg (x - xStar)) = k := by
        have ht_neg : t • d = -(g xStar + Dg (x - xStar) - k) := by
          rw [← hEq, neg_neg]
        change (0 + t • d) - (-g xStar + (-Dg) (x - xStar)) = k
        rw [zero_add, ht_neg, FunLike.coe_neg, Pi.neg_apply]
        abel
      change (0 + t • d) - (f_neg xStar + Df_neg (x - xStar)) ∈ G x
      rw [heq']
      simp [G, hxC, hkK]
  obtain ⟨ρ, hρ_pos, κ, hκ_pos, hstab⟩ :=
    robinson_generalized_equation_stability hGclosed hGconv h0G hg_neg hcore_neg
  have hmin_nhds : ∀ᶠ z in 𝓝 xStar, z ∈ C → g z ∈ K → f xStar ≤ f z := by
    have h1 := hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at h1
    exact h1.mono fun z hz hzC hzK ↦ hz ⟨hzC, hzK⟩
  rw [Metric.eventually_nhds_iff] at hmin_nhds
  obtain ⟨δ_min, hδ_min_pos, hδ_min_spec⟩ := hmin_nhds
  intro x hxC hxlin_K
  by_contra! hneg
  let η : ℝ := (-Df (x - xStar)) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let εf : ℝ := η / ((κ + 1) * (‖x - xStar‖ + 1))
  have hεf_pos : 0 < εf := by positivity
  have hfo := hf.isLittleO.def hεf_pos
  rw [Metric.eventually_nhds_iff] at hfo
  obtain ⟨δf, hδf_pos, hδf_spec⟩ := hfo
  let εg : ℝ := min 1 (η / ((κ * (‖Df‖ + 1) + 1) * (‖x - xStar‖ + 1)))
  have hεg_pos : 0 < εg := lt_min one_pos (by positivity)
  have hgo := hg.hasFDerivAt.isLittleO.def hεg_pos
  rw [Metric.eventually_nhds_iff] at hgo
  obtain ⟨δg, hδg_pos, hδg_spec⟩ := hgo
  let M_dist : ℝ := min ρ (min δf (min δg δ_min))
  have hM_dist_pos : 0 < M_dist :=
    lt_min hρ_pos (lt_min hδf_pos (lt_min hδg_pos hδ_min_pos))
  let t : ℝ := min (1 / 2) (M_dist / (2 * (κ + 1) * (‖x - xStar‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_bound : t * (2 * (κ + 1) * (‖x - xStar‖ + 1)) ≤ M_dist :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let u₀ : X := xStar + t • (x - xStar)
  have hu₀_sub : u₀ - xStar = t • (x - xStar) := by dsimp [u₀]; abel
  have hu₀_norm : ‖u₀ - xStar‖ = t * ‖x - xStar‖ := by
    rw [hu₀_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hu₀_lt_M : ‖u₀ - xStar‖ < M_dist := by
    have ht_half : t * (κ + 1) * (‖x - xStar‖ + 1) ≤ M_dist / 2 := by
      have : 2 * (t * (κ + 1) * (‖x - xStar‖ + 1)) =
          t * (2 * (κ + 1) * (‖x - xStar‖ + 1)) := by ring
      linarith [ht_bound]
    calc ‖u₀ - xStar‖
        = t * ‖x - xStar‖ := hu₀_norm
      _ ≤ t * (κ + 1) * (‖x - xStar‖ + 1) := by
          calc t * ‖x - xStar‖
              = (t * 1) * ‖x - xStar‖ := by ring
            _ ≤ (t * (κ + 1)) * (‖x - xStar‖ + 1) := by
                gcongr <;> linarith [hκ_pos, ht_pos]
            _ = t * (κ + 1) * (‖x - xStar‖ + 1) := by ring
      _ ≤ M_dist / 2 := ht_half
      _ < M_dist := half_lt_self hM_dist_pos
  have hu₀_ball : u₀ ∈ Metric.closedBall xStar ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hu₀_lt_M.le.trans (min_le_left _ _)
  have hu₀_C : u₀ ∈ C := by
    have heq : u₀ = (1 - t) • xStar + t • x := by
      dsimp [u₀]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact hC_conv hxStar_C hxC (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  let q₀ : Y := -(g u₀ - g xStar - Dg (u₀ - xStar))
  have hq₀_bound : ‖q₀‖ ≤ εg * ‖u₀ - xStar‖ := by
    have hu₀_dg : dist u₀ xStar < δg := by
      rw [dist_eq_norm]
      exact hu₀_lt_M.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hspec := hδg_spec hu₀_dg
    simpa only [q₀, norm_neg, Real.norm_eq_abs] using hspec
  have hq₀_ball : q₀ ∈ Metric.closedBall (0 : Y) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖q₀‖
        ≤ εg * ‖u₀ - xStar‖ := hq₀_bound
      _ ≤ 1 * ‖u₀ - xStar‖ := by gcongr; exact min_le_left _ _
      _ = ‖u₀ - xStar‖ := one_mul _
      _ ≤ ρ := hu₀_lt_M.le.trans (min_le_left _ _)
  have hq₀_G : q₀ - f_neg u₀ ∈ G u₀ := by
    have hcomb : q₀ - f_neg u₀ = (1 - t) • g xStar + t • (g xStar + Dg (x - xStar)) := by
      dsimp [q₀, f_neg]
      rw [hu₀_sub, map_smul, smul_add, sub_smul, one_smul]
      abel
    have hmemK : q₀ - f_neg u₀ ∈ K := by
      rw [hcomb]
      exact hK_conv hxStar_K hxlin_K (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    simpa [G, hu₀_C] using hmemK
  have h0b : (0 : Y) ∈ Metric.closedBall (0 : Y) ρ := Metric.mem_closedBall_self hρ_pos.le
  obtain ⟨z, hzG, hz_dist⟩ := hstab u₀ q₀ 0 hu₀_ball hq₀_G hq₀_ball h0b
  have hz_CK : z ∈ C ∧ g z ∈ K := by
    dsimp [G, f_neg] at hzG
    by_cases hzC : z ∈ C
    · simp only [hzC, ↓reduceIte, zero_sub, neg_neg] at hzG
      exact ⟨hzC, hzG⟩
    · simp [hzC] at hzG
  have hz_u₀_bound : ‖z - u₀‖ ≤ κ * εg * t * ‖x - xStar‖ := by
    calc ‖z - u₀‖
        ≤ κ * ‖(0 : Y) - q₀‖ := hz_dist
      _ = κ * ‖q₀‖ := by rw [zero_sub, norm_neg]
      _ ≤ κ * (εg * ‖u₀ - xStar‖) := by gcongr
      _ = κ * εg * t * ‖x - xStar‖ := by rw [hu₀_norm]; ring
  have hz_xStar_bound : ‖z - xStar‖ ≤ (κ + 1) * t * ‖x - xStar‖ := by
    calc ‖z - xStar‖
        = ‖(z - u₀) + (u₀ - xStar)‖ := by abel_nf
      _ ≤ ‖z - u₀‖ + ‖u₀ - xStar‖ := norm_add_le _ _
      _ ≤ κ * εg * t * ‖x - xStar‖ + t * ‖x - xStar‖ :=
          add_le_add hz_u₀_bound (by rw [hu₀_norm])
      _ ≤ κ * 1 * t * ‖x - xStar‖ + t * ‖x - xStar‖ := by
          gcongr; exact min_le_left _ _
      _ = (κ + 1) * t * ‖x - xStar‖ := by ring
  have hz_lt_M : ‖z - xStar‖ < M_dist := by
    calc ‖z - xStar‖
        ≤ (κ + 1) * t * ‖x - xStar‖ := hz_xStar_bound
      _ ≤ (κ + 1) * t * (‖x - xStar‖ + 1) := by gcongr; linarith
      _ ≤ M_dist / 2 := by linarith
      _ < M_dist := half_lt_self hM_dist_pos
  have hz_min : f xStar ≤ f z := by
    have hz_dmin : dist z xStar < δ_min := by
      rw [dist_eq_norm]
      exact hz_lt_M.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    exact hδ_min_spec hz_dmin hz_CK.1 hz_CK.2
  have hDf_err : ‖Df (z - u₀)‖ ≤ t * η := by
    have hεg_le : εg ≤ η / ((κ * (‖Df‖ + 1) + 1) * (‖x - xStar‖ + 1)) := min_le_right _ _
    calc ‖Df (z - u₀)‖
        ≤ ‖Df‖ * ‖z - u₀‖ := Df.le_opNorm _
      _ ≤ ‖Df‖ * (κ * εg * t * ‖x - xStar‖) := by gcongr
      _ = t * (‖Df‖ * κ * ‖x - xStar‖ * εg) := by ring
      _ ≤ t * (‖Df‖ * κ * ‖x - xStar‖ *
            (η / ((κ * (‖Df‖ + 1) + 1) * (‖x - xStar‖ + 1)))) := by gcongr
      _ ≤ t * η := by
          refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have h1 : ‖Df‖ * κ ≤ κ * (‖Df‖ + 1) + 1 := by nlinarith [hκ_pos.le, norm_nonneg Df]
          have h2 : ‖x - xStar‖ ≤ ‖x - xStar‖ + 1 := by linarith
          calc ‖Df‖ * κ * ‖x - xStar‖ * η
              ≤ (κ * (‖Df‖ + 1) + 1) * (‖x - xStar‖ + 1) * η := by gcongr
            _ = η * ((κ * (‖Df‖ + 1) + 1) * (‖x - xStar‖ + 1)) := by ring
  have hf_err : ‖f z - f xStar - Df (z - xStar)‖ ≤ t * η := by
    have hz_df : dist z xStar < δf := by
      rw [dist_eq_norm]
      exact hz_lt_M.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hspec := hδf_spec hz_df
    have hspec' : ‖f z - f xStar - Df (z - xStar)‖ ≤ εf * ‖z - xStar‖ := by
      simpa only [Real.norm_eq_abs] using hspec
    calc ‖f z - f xStar - Df (z - xStar)‖
        ≤ εf * ‖z - xStar‖ := hspec'
      _ ≤ εf * ((κ + 1) * t * ‖x - xStar‖) := by gcongr
      _ ≤ εf * ((κ + 1) * t * (‖x - xStar‖ + 1)) := by gcongr; linarith
      _ = t * η := by
          dsimp [εf]
          field_simp [show κ + 1 ≠ 0 by positivity, show ‖x - xStar‖ + 1 ≠ 0 by positivity]
  have hdiff_split : f z - f xStar =
      t * Df (x - xStar) + Df (z - u₀) + (f z - f xStar - Df (z - xStar)) := by
    have hlin : Df (z - xStar) = t * Df (x - xStar) + Df (z - u₀) := by
      have hsub : z - xStar = t • (x - xStar) + (z - u₀) := by dsimp [u₀]; abel
      rw [hsub, map_add, map_smul, smul_eq_mul]
    linarith
  have hDf_val : t * Df (x - xStar) = -4 * t * η := by dsimp [η]; ring
  have hupper1 : Df (z - u₀) ≤ t * η :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hDf_err)
  have hupper2 : f z - f xStar - Df (z - xStar) ≤ t * η :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hf_err)
  linarith [mul_pos ht_pos hη_pos]

/-- **Zowe–Kurcyusz / Robinson Lagrange Multiplier Theorem** `[zowe1979]`:
let `X` and `Y` be real Banach spaces, `C ⊆ X` closed convex, `K ⊆ Y` a closed convex cone,
`f : X → ℝ` Fréchet differentiable at `xStar` with derivative `Df : StrongDual ℝ X`, and `g : X → Y`
strictly Fréchet differentiable at `xStar` with derivative `Dg : X →L[ℝ] Y`. Suppose `xStar`
is a local minimizer of `f` on `{x ∈ C | g x ∈ K}` and the Zowe–Kurcyusz regularity condition
`0 ∈ core (⋃ x ∈ C, ⋃ k ∈ K, {g xStar + Dg (x - xStar) - k})` holds. Then there exists
a continuous Lagrange multiplier `lam : StrongDual ℝ Y` satisfying:
1. dual cone nonnegativity: `∀ k ∈ K, 0 ≤ lam k`,
2. complementary slackness: `lam (g xStar) = 0`, and
3. Lagrangian stationarity: `-(Df - lam.comp Dg) ∈ OptimizationDynamics.VI.normalCone C xStar`
   (equivalently `∀ x ∈ C, 0 ≤ Df (x - xStar) - lam (Dg (x - xStar))`). -/
@[main_result, cite zowe1979 "Theorem 3.1, Zowe–Kurcyusz Lagrange multiplier existence"]
theorem zowe_kurcyusz_lagrange_multipliers
    {f : X → ℝ} {Df : StrongDual ℝ X} {g : X → Y} {Dg : X →L[ℝ] Y}
    {C : Set X} {K : Set Y} {xStar : X}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : ∀ k ∈ K, ∀ t : ℝ, 0 ≤ t → t • k ∈ K)
    (hxStar_C : xStar ∈ C) (hxStar_K : g xStar ∈ K)
    (hmin : IsLocalMinOn f {x ∈ C | g x ∈ K} xStar)
    (hf : HasFDerivAt f Df xStar) (hg : HasStrictFDerivAt g Dg xStar)
    (hcore : IsAlgebraicInterior (⋃ x ∈ C, ⋃ k ∈ K, {g xStar + Dg (x - xStar) - k}) 0) :
    ∃ lam : StrongDual ℝ Y,
      (∀ k ∈ K, 0 ≤ lam k) ∧
      lam (g xStar) = 0 ∧
      -(Df - lam.comp Dg) ∈ OptimizationDynamics.VI.normalCone C xStar := by
  classical
  have hlin_opt : ∀ x ∈ C, g xStar + Dg (x - xStar) ∈ K → 0 ≤ Df (x - xStar) :=
    linearized_descent_nonneg hC_closed hC_conv hK_closed hK_conv hxStar_C hxStar_K hmin hf hg hcore
  let M : Set (Y × ℝ) :=
    {p | ∃ x ∈ C, ∃ k ∈ K, p.1 = g xStar + Dg (x - xStar) - k ∧ Df (x - xStar) < p.2}
  have hM_conv : Convex ℝ M := by
    rintro ⟨y₁, r₁⟩ ⟨x₁, hx₁C, k₁, hk₁K, hy₁, hr₁⟩ ⟨y₂, r₂⟩ ⟨x₂, hx₂C, k₂, hk₂K, hy₂, hr₂⟩
      a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hC_conv hx₁C hx₂C ha hb hab,
      a • k₁ + b • k₂, hK_conv hk₁K hk₂K ha hb hab, ?_, ?_⟩
    · change a • y₁ + b • y₂ = g xStar + Dg ((a • x₁ + b • x₂) - xStar) - (a • k₁ + b • k₂)
      have hx_eq : (a • x₁ + b • x₂) - xStar = a • (x₁ - xStar) + b • (x₂ - xStar) := by
        have hx0 : (a + b) • xStar = xStar := by rw [hab, one_smul]
        calc (a • x₁ + b • x₂) - xStar
            = (a • x₁ + b • x₂) - (a + b) • xStar := by rw [hx0]
          _ = a • (x₁ - xStar) + b • (x₂ - xStar) := by rw [add_smul, smul_sub, smul_sub]; abel
      have hg0 : (a + b) • g xStar = g xStar := by rw [hab, one_smul]
      dsimp only at hy₁ hy₂
      rw [hy₁, hy₂, hx_eq, map_add, map_smul, map_smul]
      calc a • (g xStar + Dg (x₁ - xStar) - k₁) + b • (g xStar + Dg (x₂ - xStar) - k₂)
          = (a + b) • g xStar + (a • Dg (x₁ - xStar) + b • Dg (x₂ - xStar)) -
              (a • k₁ + b • k₂) := by
            simp only [add_smul, smul_add, smul_sub]; abel
        _ = g xStar + (a • Dg (x₁ - xStar) + b • Dg (x₂ - xStar)) - (a • k₁ + b • k₂) := by
            rw [hg0]
    · change Df ((a • x₁ + b • x₂) - xStar) < a • r₁ + b • r₂
      have hx_eq : (a • x₁ + b • x₂) - xStar = a • (x₁ - xStar) + b • (x₂ - xStar) := by
        have hx0 : (a + b) • xStar = xStar := by rw [hab, one_smul]
        calc (a • x₁ + b • x₂) - xStar
            = (a • x₁ + b • x₂) - (a + b) • xStar := by rw [hx0]
          _ = a • (x₁ - xStar) + b • (x₂ - xStar) := by rw [add_smul, smul_sub, smul_sub]; abel
      dsimp only at hr₁ hr₂
      rw [hx_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hr₂
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [mul_lt_mul_of_pos_left hr₁ ha_pos, mul_le_mul_of_nonneg_left hr₂.le hb]
  have h00_not_M : ((0 : Y), (0 : ℝ)) ∉ M := by
    rintro ⟨x, hxC, k, hkK, h0eq, hDf_lt⟩
    change (0 : Y) = g xStar + Dg (x - xStar) - k at h0eq
    have hKmem : g xStar + Dg (x - xStar) ∈ K := by
      have : g xStar + Dg (x - xStar) = k := sub_eq_zero.mp h0eq.symm
      rwa [this]
    have h0le := hlin_opt x hxC hKmem
    change Df (x - xStar) < (0 : ℝ) at hDf_lt
    linarith
  let F_cone : X × Y → Set Y :=
    fun p ↦ if p.1 ∈ C ∧ p.2 ∈ K then {g xStar + Dg (p.1 - xStar) - p.2} else ∅
  have hF_graph : {q : (X × Y) × Y | q.2 ∈ F_cone q.1} =
      (C ×ˢ K) ×ˢ (univ : Set Y) ∩
        {q : (X × Y) × Y | q.2 - (g xStar + Dg (q.1.1 - xStar) - q.1.2) = 0} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      F_cone]
    by_cases hck : q.1.1 ∈ C ∧ q.1.2 ∈ K
    · simp [hck, sub_eq_zero]
    · simp [hck]
  have hFclosed : IsClosed {q : (X × Y) × Y | q.2 ∈ F_cone q.1} := by
    rw [hF_graph]
    refine ((hC_closed.prod hK_closed).prod isClosed_univ).inter ?_
    refine isClosed_eq ?_ continuous_const
    exact continuous_snd.sub ((continuous_const.add
      (Dg.continuous.comp (continuous_fst.fst.sub continuous_const))).sub continuous_fst.snd)
  have hFconv : Convex ℝ {q : (X × Y) × Y | q.2 ∈ F_cone q.1} := by
    rw [hF_graph]
    refine ((hC_conv.prod hK_conv).prod convex_univ).inter ?_
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, sub_eq_zero] at hq₁ hq₂
    simp only [Set.mem_ofPred_eq, sub_eq_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd]
    have hx_eq : a • q₁.1.1 + b • q₂.1.1 - xStar =
        a • (q₁.1.1 - xStar) + b • (q₂.1.1 - xStar) := by
      have hx0 : (a + b) • xStar = xStar := by rw [hab, one_smul]
      calc a • q₁.1.1 + b • q₂.1.1 - xStar
          = a • q₁.1.1 + b • q₂.1.1 - (a + b) • xStar := by rw [hx0]
        _ = a • (q₁.1.1 - xStar) + b • (q₂.1.1 - xStar) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    have hg0 : (a + b) • g xStar = g xStar := by rw [hab, one_smul]
    rw [hx_eq, map_add, map_smul, map_smul, hq₁, hq₂]
    conv_rhs => rw [← hg0]
    simp only [add_smul, smul_add, smul_sub]
    abel
  have hF0 : (0 : Y) ∈ F_cone (xStar, g xStar) := by
    simp [F_cone, hxStar_C, hxStar_K]
  have hFcore : IsAlgebraicInterior (⋃ p, F_cone p) 0 := by
    have hEq : (⋃ p, F_cone p) = ⋃ x ∈ C, ⋃ k ∈ K, {g xStar + Dg (x - xStar) - k} := by
      ext y
      simp only [mem_iUnion, mem_singleton_iff, Prod.exists, F_cone]
      constructor
      · rintro ⟨x, k, hy⟩
        by_cases hck : x ∈ C ∧ k ∈ K
        · simp only [hck] at hy
          exact ⟨x, hck.1, k, hck.2, hy⟩
        · simp [hck] at hy
      · rintro ⟨x, hxC, k, hkK, hy⟩
        exact ⟨x, k, by simp [hxC, hkK, hy]⟩
    rwa [hEq]
  obtain ⟨r_ball, hr_ball_pos, hr_ball_sub⟩ :=
    robinson_ursescu_open_mapping hFclosed hFconv hF0 hFcore one_pos
  have hbox_sub : Metric.ball (0 : Y) r_ball ×ˢ Set.Ioi (‖Df‖ + 1) ⊆ M := by
    rintro ⟨y, r⟩ ⟨hy_ball, hr_gt⟩
    have hy_mem := hr_ball_sub (Metric.ball_subset_closedBall hy_ball)
    rcases mem_iUnion₂.mp hy_mem with ⟨⟨x, k⟩, hxk_ball, hyF⟩
    by_cases hck : x ∈ C ∧ k ∈ K
    · dsimp only [F_cone] at hyF
      have hif : (if x ∈ C ∧ k ∈ K then {g xStar + Dg (x - xStar) - k} else (∅ : Set Y)) =
          {g xStar + Dg (x - xStar) - k} := by split_ifs; rfl
      rw [hif, mem_singleton_iff] at hyF
      have hx_dist : ‖x - xStar‖ ≤ 1 := by
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, max_le_iff] at hxk_ball
        exact hxk_ball.1
      have hDf_le : Df (x - xStar) < r := by
        calc Df (x - xStar)
            ≤ ‖Df (x - xStar)‖ := le_abs_self _
          _ ≤ ‖Df‖ * ‖x - xStar‖ := Df.le_opNorm _
          _ ≤ ‖Df‖ * 1 := by gcongr
          _ = ‖Df‖ := mul_one _
          _ < ‖Df‖ + 1 := lt_add_one _
          _ < r := hr_gt
      exact ⟨x, hck.1, k, hck.2, hyF, hDf_le⟩
    · simp [F_cone, hck] at hyF
  have hM_int_ne : (interior M).Nonempty := by
    refine ⟨(0, ‖Df‖ + 2), mem_interior.mpr ⟨Metric.ball (0 : Y) r_ball ×ˢ Set.Ioi (‖Df‖ + 1),
      hbox_sub, Metric.isOpen_ball.prod isOpen_Ioi, ⟨Metric.mem_ball_self hr_ball_pos, ?_⟩⟩⟩
    change ‖Df‖ + 1 < ‖Df‖ + 2
    linarith
  have h00_not_int : ((0 : Y), (0 : ℝ)) ∉ interior M := fun h ↦ h00_not_M (interior_subset h)
  obtain ⟨φ, hφ_sep⟩ :=
    geometric_hahn_banach_point_open hM_conv.interior isOpen_interior h00_not_int
  have hφ_M : ∀ p ∈ M, 0 ≤ φ p := by
    intro p hp
    have hp_cl : p ∈ closure (interior M) := by
      rw [hM_conv.closure_interior_eq_closure_of_nonempty_interior hM_int_ne]
      exact subset_closure hp
    have hclosed_nonneg : IsClosed {q : Y × ℝ | 0 ≤ φ q} :=
      isClosed_le continuous_const φ.continuous
    have hsub : interior M ⊆ {q : Y × ℝ | 0 ≤ φ q} := fun q hq ↦ by
      have hlt := hφ_sep q hq
      have hφ0 : φ (0, 0) = 0 := map_zero φ
      rw [hφ0] at hlt
      exact hlt.le
    exact (hclosed_nonneg.closure_subset_iff.mpr hsub) hp_cl
  let ψ : StrongDual ℝ Y := φ.comp (ContinuousLinearMap.inl ℝ Y ℝ)
  let α : ℝ := φ (0, 1)
  have hφ_decomp (y : Y) (r : ℝ) : φ (y, r) = ψ y + α * r := by
    have hsplit : (y, r) = ContinuousLinearMap.inl ℝ Y ℝ y + r • ((0 : Y), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    simp [ψ, α]
    ring
  have h01_M : ((0 : Y), (1 : ℝ)) ∈ M :=
    ⟨xStar, hxStar_C, g xStar, hxStar_K, by simp, by simp⟩
  have hα_nn : 0 ≤ α := by
    simpa [α] using hφ_M (0, 1) h01_M
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nn ?_
    intro hα0
    have hα0' : α = 0 := hα0.symm
    have hψ_nonneg : ∀ x ∈ C, ∀ k ∈ K, 0 ≤ ψ (g xStar + Dg (x - xStar) - k) := by
      intro x hxC k hkK
      have hmem : (g xStar + Dg (x - xStar) - k, Df (x - xStar) + 1) ∈ M :=
        ⟨x, hxC, k, hkK, rfl, lt_add_one _⟩
      have hle := hφ_M _ hmem
      rw [hφ_decomp, hα0', zero_mul, add_zero] at hle
      exact hle
    have hψ_zero : ∀ d : Y, ψ d = 0 := by
      have hψ_all : ∀ d : Y, 0 ≤ ψ d := fun d ↦ by
        obtain ⟨t, htpos, htd⟩ := hcore.2 d
        rw [zero_add] at htd
        rcases mem_iUnion₂.mp htd with ⟨x, hxC, htd'⟩
        rcases mem_iUnion₂.mp htd' with ⟨k, hkK, hEq⟩
        rw [mem_singleton_iff] at hEq
        have h1 := hψ_nonneg x hxC k hkK
        rw [← hEq, map_smul, smul_eq_mul] at h1
        exact nonneg_of_mul_nonneg_right h1 htpos
      intro d
      have h1 := hψ_all d
      have h2 := hψ_all (-d)
      rw [map_neg, neg_nonneg] at h2
      linarith
    obtain ⟨p₀, hp₀⟩ := hM_int_ne
    have hlt := hφ_sep p₀ hp₀
    have hφ0 : φ (0, 0) = 0 := map_zero φ
    have hp₀_eq : p₀ = (p₀.1, p₀.2) := rfl
    rw [hφ0] at hlt
    rw [hp₀_eq, hφ_decomp, hψ_zero, hα0', zero_mul, add_zero] at hlt
    exact (lt_irrefl (0 : ℝ)) hlt
  let lam : StrongDual ℝ Y := (-(1 / α)) • ψ
  have hlam_K : ∀ k ∈ K, 0 ≤ lam k := by
    intro k hkK
    have hψ_le : ψ k ≤ 0 := by
      by_contra! hpos
      let t : ℝ := (ψ (g xStar) + α + 1) / ψ k
      have hmem_t : 0 ≤ max t 0 := le_max_right _ _
      have hk_t : max t 0 • k ∈ K := hK_cone k hkK (max t 0) hmem_t
      have hM_mem : (g xStar - max t 0 • k, (1 : ℝ)) ∈ M :=
        ⟨xStar, hxStar_C, max t 0 • k, hk_t, by simp, by simp⟩
      have hle := hφ_M _ hM_mem
      rw [hφ_decomp, map_sub, map_smul, smul_eq_mul, mul_one] at hle
      have hmul : max t 0 * ψ k ≤ ψ (g xStar) + α := by linarith
      have ht_le : t * ψ k ≤ max t 0 * ψ k := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
      have ht_eq : t * ψ k = ψ (g xStar) + α + 1 := by
        dsimp [t]; field_simp [hpos.ne']
      linarith
    change (-(1 / α)) * ψ k ≥ 0
    have hneg_inv : -(1 / α) ≤ 0 := by
      have : 0 ≤ 1 / α := by positivity
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos hneg_inv hψ_le
  have hlam_comp : lam (g xStar) = 0 := by
    have h0K : (0 : Y) ∈ K := by simpa using hK_cone (g xStar) hxStar_K 0 le_rfl
    have h2K : (2 : ℝ) • g xStar ∈ K := hK_cone (g xStar) hxStar_K 2 (by norm_num)
    have hψ_ge : 0 ≤ ψ (g xStar) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hM_mem : (g xStar, ε / α) ∈ M :=
        ⟨xStar, hxStar_C, 0, h0K, by simp, by simp [div_pos hε hα_pos]⟩
      have hle := hφ_M _ hM_mem
      rw [hφ_decomp, mul_div_cancel₀ _ hα_pos.ne'] at hle
      linarith
    have hψ_le : ψ (g xStar) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hM_mem : (-g xStar, ε / α) ∈ M :=
        ⟨xStar, hxStar_C, (2 : ℝ) • g xStar, h2K, by
          simp only [sub_self, map_zero, add_zero]; rw [two_smul]; abel,
          by simp [div_pos hε hα_pos]⟩
      have hle := hφ_M _ hM_mem
      rw [hφ_decomp, map_neg, mul_div_cancel₀ _ hα_pos.ne'] at hle
      linarith
    have hψ0 : ψ (g xStar) = 0 := le_antisymm hψ_le hψ_ge
    change (-(1 / α)) * ψ (g xStar) = 0
    rw [hψ0, mul_zero]
  refine ⟨lam, hlam_K, hlam_comp, fun x hxC ↦ ?_⟩
  have hlin_le : 0 ≤ Df (x - xStar) - lam (Dg (x - xStar)) := by
    have hψ_bound : 0 ≤ ψ (Dg (x - xStar)) + α * Df (x - xStar) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hM_mem' : (Dg (x - xStar), Df (x - xStar) + ε / α) ∈ M :=
        ⟨x, hxC, g xStar, hxStar_K, by abel, lt_add_of_pos_right _ (div_pos hε hα_pos)⟩
      have hle' := hφ_M _ hM_mem'
      rw [hφ_decomp] at hle'
      have hmul_eq : α * (Df (x - xStar) + ε / α) = α * Df (x - xStar) + ε := by
        rw [mul_add, mul_div_cancel₀ _ hα_pos.ne']
      linarith
    have hlam_eq : -lam (Dg (x - xStar)) = (1 / α) * ψ (Dg (x - xStar)) := by
      change -((-(1 / α)) * ψ (Dg (x - xStar))) = _
      ring
    rw [sub_eq_add_neg, hlam_eq]
    calc 0 ≤ (1 / α) * (ψ (Dg (x - xStar)) + α * Df (x - xStar)) :=
            mul_nonneg (by positivity) hψ_bound
      _ = Df (x - xStar) + (1 / α) * ψ (Dg (x - xStar)) := by
            field_simp [hα_pos.ne']; ring
  simp only [FunLike.coe_sub, ContinuousLinearMap.coe_comp, Pi.sub_apply, Function.comp_apply,
    neg_sub, sub_nonpos]
  linarith

/-- **Hilbert-space adjoint KKT theorem** (`[zowe1979]`): specialization of
`zowe_kurcyusz_lagrange_multipliers` to real Hilbert spaces `H` and `Y_H`, expressing the
Lagrange multiplier as a Hilbert-space vector `v : Y_H` in the dual cone `K^*` and Lagrangian
stationarity via the Hilbert adjoint `Dg.adjoint : Y_H →L[ℝ] H`. -/
@[main_result, cite zowe1979 "Theorem 3.1 (Hilbert-space adjoint KKT form)"]
theorem zowe_kurcyusz_hilbert_adjoint_kkt
    {H Y_H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y_H] [InnerProductSpace ℝ Y_H] [CompleteSpace Y_H]
    {f : H → ℝ} {gradf : H} {g : H → Y_H} {Dg : H →L[ℝ] Y_H}
    {C : Set H} {K : Set Y_H} {xStar : H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : ∀ k ∈ K, ∀ t : ℝ, 0 ≤ t → t • k ∈ K)
    (hxStar_C : xStar ∈ C) (hxStar_K : g xStar ∈ K)
    (hmin : IsLocalMinOn f {x ∈ C | g x ∈ K} xStar)
    (hf : HasGradientAt f gradf xStar) (hg : HasStrictFDerivAt g Dg xStar)
    (hcore : IsAlgebraicInterior (⋃ x ∈ C, ⋃ k ∈ K, {g xStar + Dg (x - xStar) - k}) 0) :
    ∃ v : Y_H,
      (∀ k ∈ K, 0 ≤ ⟪v, k⟫_ℝ) ∧
      ⟪v, g xStar⟫_ℝ = 0 ∧
      ∀ x ∈ C, 0 ≤ ⟪gradf - Dg.adjoint v, x - xStar⟫_ℝ := by
  obtain ⟨lam, hlam_K, hlam_comp, hstat⟩ := zowe_kurcyusz_lagrange_multipliers
    hC_closed hC_conv hK_closed hK_conv hK_cone hxStar_C hxStar_K hmin hf.hasFDerivAt hg hcore
  let v : Y_H := (InnerProductSpace.toDual ℝ Y_H).symm lam
  have hv_apply (y : Y_H) : ⟪v, y⟫_ℝ = lam y := by
    change InnerProductSpace.toDual ℝ Y_H v y = lam y
    simp [v]
  refine ⟨v, fun k hkK ↦ ?_, ?_, fun x hxC ↦ ?_⟩
  · rw [hv_apply]
    exact hlam_K k hkK
  · rw [hv_apply]
    exact hlam_comp
  · have hstat' := hstat hxC
    simp only [FunLike.coe_sub, ContinuousLinearMap.coe_comp, Pi.sub_apply,
      Function.comp_apply, neg_sub, sub_nonpos] at hstat'
    rw [InnerProductSpace.toDual_apply_apply] at hstat'
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hv_apply]
    linarith

end ZoweKurcyusz

end OptimizationDynamics.ConvexAnalysis
