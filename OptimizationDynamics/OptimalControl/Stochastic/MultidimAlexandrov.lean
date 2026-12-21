/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosity
import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Finite-Dimensional Jensen's Lemma and Alexandrov's Theorem (`16.12`)

Proves the two classical finite-dimensional pillars underlying the Crandall–Ishii–Lions
second-order matrix lemma (`[crandallishii1992]`, Appendix A; `[evans2010]`, Theorem 6.4)
directly on `MultiState n = EuclideanSpace ℝ (Fin n)`:

* `volume_image_eq_zero_of_lipschitzOn`: Lusin's condition (N) for Lipschitz maps on `MultiState n`,
  proved via uniqueness of Haar measure (`Measure.isAddHaarMeasure_hausdorffMeasure`) and
  `LipschitzOnWith.hausdorffMeasure_image_le`.
* `exists_subgradient_of_convexOn_open`: Hahn–Banach supporting hyperplane theorem yielding a
  Riesz subgradient `q ∈ ∂g(x)` at every interior point of an open convex domain.
* `convexOn_lipschitzOn_ball`: any continuous convex function on `closedBall x₀ r` is Lipschitz
  on `closedBall x₀ (r / 2)` (direct ray-extrapolation proof).
* `jensen_lemma_pos_measure`: **Jensen's lemma** (`[crandallishii1992]`, Lemma A.3) — if `φ` is
  continuous, `C`-semiconvex on `closedBall x₀ r`, and satisfies a strict quadratic upper bound
  at `x₀`, then its upper contact set `upperContactSet φ x₀ r δ` has strictly positive Lebesgue
  measure (proved via Fréchet differentiability on `upperContactSet` and `2C`-Lipschitzness of
  the contact slope map).
* `moreauResolvent`: Moreau–Yosida resolvent `J(z) = argmin_y (g(y) + ½ ‖y - z‖²)`, proved
  globally firmly nonexpansive (`1`-Lipschitz) with `z - J(z) ∈ ∂g(J(z))`.
* `volume_image_singular_eq_zero`: Lipschitz Sard lemma at singular points (`det DJ = 0`) via
  Vitali ball covering and orthonormal-slab volume bounds.
* `alexandrov_twice_diff_ae`: **Alexandrov's theorem** (`[crandallishii1992]`, Theorem A.2) —
  every continuous `C`-semiconvex function on an open ball in `MultiState n` is twice
  differentiable (admits a second-order Taylor expansion with symmetric Hessian matrix)
  Lebesgue-almost everywhere.

Finite dimension `MultiState n` is mathematically essential here: Lebesgue/Haar measure, Vitali
covering, and `μH[n] ∝ volume` fail in infinite-dimensional Hilbert spaces.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped InnerProductSpace Matrix ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section LusinAndSubgradient

variable {n : ℕ}

/-- **Lusin's condition (N) for Lipschitz maps on `MultiState n`.**
Any map that is Lipschitz on a subset `S ⊆ MultiState n` sends Lebesgue-null sets to
Lebesgue-null sets, because `μH[n]` is a nonzero finite scalar multiple of `volume` by
uniqueness of Haar measure and `LipschitzOnWith.hausdorffMeasure_image_le`. -/
lemma volume_image_eq_zero_of_lipschitzOn {g : MultiState n → MultiState n}
    {S : Set (MultiState n)} {K : ℝ≥0} (hg : LipschitzOnWith K g S)
    (hS : volume S = 0) : volume (g '' S) = 0 := by
  have : Measure.IsAddHaarMeasure (μH[(n : ℝ)] : Measure (MultiState n)) := by
    have hfr : (Module.finrank ℝ (MultiState n) : ℝ) = (n : ℝ) := by
      simp [MultiState]
    rw [← hfr]
    infer_instance
  let c₁ : ℝ≥0 := Measure.addHaarScalarFactor (μH[(n : ℝ)] : Measure (MultiState n)) volume
  let c₂ : ℝ≥0 := Measure.addHaarScalarFactor volume (μH[(n : ℝ)] : Measure (MultiState n))
  have h1 : (μH[(n : ℝ)] : Measure (MultiState n)) = c₁ • volume :=
    Measure.isAddLeftInvariant_eq_smul (μH[(n : ℝ)] : Measure (MultiState n)) volume
  have h2 : (volume : Measure (MultiState n)) = c₂ • μH[(n : ℝ)] :=
    Measure.isAddLeftInvariant_eq_smul volume (μH[(n : ℝ)] : Measure (MultiState n))
  have hμH_S : (μH[(n : ℝ)] : Measure (MultiState n)) S = 0 := by
    rw [h1, Measure.smul_apply, hS, smul_zero]
  have hμH_img : (μH[(n : ℝ)] : Measure (MultiState n)) (g '' S) = 0 := by
    have hle := hg.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
    rw [hμH_S, mul_zero] at hle
    exact le_antisymm hle bot_le
  rw [h2, Measure.smul_apply, hμH_img, smul_zero]

/-- **Supporting hyperplane / convex subgradient existence on `MultiState n`.**
If `g : MultiState n → ℝ` is convex and continuous on an open set `U`, then at every `x ∈ U`
there exists a Riesz subgradient `q : MultiState n` such that
`g x + ⟪q, y - x⟫_ℝ ≤ g y` for all `y ∈ U`. -/
lemma exists_subgradient_of_convexOn_open {g : MultiState n → ℝ} {U : Set (MultiState n)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hg_conv : ConvexOn ℝ U g) (hg_cont : ContinuousOn g U)
    {x : MultiState n} (hx : x ∈ U) :
    ∃ q : MultiState n, ∀ y ∈ U, g x + ⟪q, y - x⟫_ℝ ≤ g y := by
  -- Open strict epigraph `E = {(y, r) | y ∈ U ∧ g y < r}` is open, convex, avoids `(x, g x)`.
  let E : Set (MultiState n × ℝ) := {p | p.1 ∈ U ∧ g p.1 < p.2}
  have hE_open : IsOpen E := by
    have h1 : IsOpen {p : MultiState n × ℝ | p.1 ∈ U} := hU_open.preimage continuous_fst
    have hcont : ContinuousOn (fun p : MultiState n × ℝ ↦ p.2 - g p.1)
        (U ×ˢ (univ : Set ℝ)) :=
      continuous_snd.continuousOn.sub
        (hg_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1)
    have h2 : E = (U ×ˢ (univ : Set ℝ)) ∩ (fun p ↦ p.2 - g p.1) ⁻¹' Ioi 0 := by
      ext p; simp [E, sub_pos]
    rw [h2]
    exact hcont.isOpen_inter_preimage (hU_open.prod isOpen_univ) isOpen_Ioi
  have hE_conv : Convex ℝ E := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    refine ⟨hU_conv hp₁.1 hp₂.1 ha hb hab, ?_⟩
    have h1 := hg_conv.2 hp₁.1 hp₂.1 ha hb hab
    change g (a • p₁.1 + b • p₂.1) ≤ a * g p₁.1 + b * g p₂.1 at h1
    change g (a • p₁.1 + b • p₂.1) < a * p₁.2 + b * p₂.2
    have h2 : a * g p₁.1 + b * g p₂.1 < a * p₁.2 + b * p₂.2 := by
      rcases ha.eq_or_lt with rfl | hap
      · have hbp : 0 < b := by linarith
        nlinarith [hp₂.2]
      · nlinarith [hp₁.2, hp₂.2]
    exact h1.trans_lt h2
  have hnot_mem : (x, g x) ∉ E := fun h ↦ lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hE_conv hE_open hnot_mem
  -- Extract the vertical coefficient `α = f (0, 1) > 0` by testing `(x, g x + 1) ∈ E`.
  let α : ℝ := f (0, 1)
  have hα_pos : 0 < α := by
    have hmem : (x, g x + 1) ∈ E := ⟨hx, by linarith⟩
    have hlt := hf (x, g x + 1) hmem
    have heq : (x, g x + 1) = (x, g x) + (0, 1) := by ext <;> simp
    rw [heq, map_add] at hlt
    linarith
  -- Represent `y ↦ -f (y, 0) / α` as `⟪q, y⟫_ℝ` by finite-dimensional Riesz representation.
  let L : MultiState n →L[ℝ] ℝ :=
    (-(1 / α)) • (f.comp (ContinuousLinearMap.inl ℝ (MultiState n) ℝ))
  let q : MultiState n := (InnerProductSpace.toDual ℝ (MultiState n)).symm L
  have hq_apply : ∀ v : MultiState n, ⟪q, v⟫_ℝ = -(f (v, 0) / α) := fun v ↦ by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := MultiState n) (y := L) (x := v)
    rw [show ⟪q, v⟫_ℝ = L v from h]
    dsimp only [L]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    ring
  refine ⟨q, fun y hy ↦ ?_⟩
  -- For every `ε > 0`, `(y, g y + ε) ∈ E`, so `f (x, g x) < f (y, g y + ε)`.
  have hle_eps : ∀ ε > 0, g x + ⟪q, y - x⟫_ℝ ≤ g y + ε := fun ε hε ↦ by
    have hmem : (y, g y + ε) ∈ E := ⟨hy, by linarith⟩
    have hlt := hf (y, g y + ε) hmem
    have hsplit : (y, g y + ε) - (x, g x) = (y - x, 0) + (g y + ε - g x) • ((0, 1) :
        MultiState n × ℝ) := by
      ext <;> simp
    have hdiff : 0 < f ((y, g y + ε) - (x, g x)) := by rw [map_sub]; linarith
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hdiff
    have hdiv : 0 < f (y - x, 0) / α + (g y + ε - g x) := by
      have : 0 < (f (y - x, 0) + (g y + ε - g x) * α) / α := div_pos hdiff hα_pos
      have heq : (f (y - x, 0) + (g y + ε - g x) * α) / α =
          f (y - x, 0) / α + (g y + ε - g x) := by field_simp [hα_pos.ne']
      linarith
    rw [hq_apply]
    linarith
  exact le_of_forall_pos_le_add fun ε hε ↦ hle_eps ε hε

/-- **Bounded convex functions are Lipschitz on half-balls.**
If `g : MultiState n → ℝ` is convex and satisfies `|g y| ≤ M` on `closedBall x₀ r` (`r > 0`),
then `g` is `(4 * M / r)`-Lipschitz on `closedBall x₀ (r / 2)`. -/
lemma convexOn_lipschitzOn_halfBall {g : MultiState n → ℝ} {x₀ : MultiState n} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hg_conv : ConvexOn ℝ (closedBall x₀ r) g)
    (hg_bdd : ∀ y ∈ closedBall x₀ r, |g y| ≤ M) :
    LipschitzOnWith (Real.toNNReal (4 * M / r)) g (closedBall x₀ (r / 2)) := by
  have hhalf : ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
      g y - g x ≤ (4 * M / r) * ‖y - x‖ := fun x hx y hy ↦ by
    by_cases hxy : y = x
    · subst hxy; simp
    · have hd_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let t : ℝ := r / (2 * ‖y - x‖)
      have ht_pos : 0 < t := by positivity
      let z : MultiState n := y + t • (y - x)
      have hz_mem : z ∈ closedBall x₀ r := by
        rw [mem_closedBall, dist_eq_norm]
        have hrew : z - x₀ = (y - x₀) + t • (y - x) := by dsimp [z]; abel
        rw [hrew]
        have h1 : ‖y - x₀‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
        have h2 : ‖t • (y - x)‖ = r / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          dsimp [t]; field_simp [hd_pos.ne']
        calc ‖(y - x₀) + t • (y - x)‖ ≤ ‖y - x₀‖ + ‖t • (y - x)‖ := norm_add_le _ _
          _ ≤ r / 2 + r / 2 := by linarith
          _ = r := by ring
      have hx_mem : x ∈ closedBall x₀ r := closedBall_subset_closedBall (by linarith) hx
      let lam : ℝ := 1 / (1 + t)
      have hlam_pos : 0 < lam := by positivity
      have h1lam_pos : 0 < 1 - lam := by
        have : 1 - lam = t / (1 + t) := by dsimp [lam]; field_simp; ring
        rw [this]; positivity
      have hcomb : (1 - lam) • x + lam • z = y := by
        dsimp only [z]
        have heq1 : (1 - lam) = t / (1 + t) := by dsimp [lam]; field_simp; ring
        rw [heq1, smul_add, smul_smul]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [lam]
        field_simp
        ring
      have hcv := hg_conv.2 hx_mem hz_mem h1lam_pos.le hlam_pos.le (by ring)
      rw [hcomb] at hcv
      have hgx := (abs_le.mp (hg_bdd x hx_mem)).1
      have hgz := (abs_le.mp (hg_bdd z hz_mem)).2
      have hstep : g y - g x ≤ lam * (g z - g x) := by
        change g y ≤ (1 - lam) * g x + lam * g z at hcv
        linarith
      have hlam_le : lam ≤ 2 * ‖y - x‖ / r := by
        dsimp only [lam]
        rw [div_le_div_iff₀ (by positivity) hr]
        have : 1 * r = 2 * ‖y - x‖ * t := by dsimp [t]; field_simp [hd_pos.ne']
        nlinarith
      calc g y - g x ≤ lam * (g z - g x) := hstep
        _ ≤ lam * (2 * M) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
        _ ≤ (2 * ‖y - x‖ / r) * (2 * M) := mul_le_mul_of_nonneg_right hlam_le (by linarith)
        _ = (4 * M / r) * ‖y - x‖ := by ring
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := hhalf x hx y hy; rw [norm_sub_rev] at h1; linarith
  · have h1 := hhalf y hy x hx; linarith

/-- Convenience predicate: `φ` is `C`-semiconvex on `S` iff `x ↦ φ x + (C / 2) * ‖x‖²` is
convex on `S`. -/
def IsSemiconvexOn (C : ℝ) (S : Set (MultiState n)) (φ : MultiState n → ℝ) : Prop :=
  ConvexOn ℝ S (fun x ↦ φ x + (C / 2) * ‖x‖ ^ 2)

/-- Equivalent quadratic lower-bound consequence of `IsSemiconvexOn` at any interior point:
there exists a subgradient `q` with `φ x + ⟪q, y - x⟫_ℝ - (C / 2) ‖y - x‖² ≤ φ y`. -/
lemma IsSemiconvexOn.exists_subgradient_lower_bound {C : ℝ} {U : Set (MultiState n)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {φ : MultiState n → ℝ}
    (hφ_sc : IsSemiconvexOn C U φ) (hφ_cont : ContinuousOn φ U)
    {x : MultiState n} (hx : x ∈ U) :
    ∃ q : MultiState n, ∀ y ∈ U,
      φ x + ⟪q, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 ≤ φ y := by
  have hg_cont : ContinuousOn (fun y ↦ φ y + (C / 2) * ‖y‖ ^ 2) U :=
    hφ_cont.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  obtain ⟨q₀, hq₀⟩ := exists_subgradient_of_convexOn_open hU_open hU_conv hφ_sc hg_cont hx
  refine ⟨q₀ - C • x, fun y hy ↦ ?_⟩
  have h := hq₀ y hy
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have : y = x + (y - x) := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [hnorm] at h
  linarith

end LusinAndSubgradient

section JensenLemma

variable {n : ℕ}

/-- The **upper contact set** of `φ` on `closedBall x₀ r` with small slopes `p ∈ ball 0 δ`. -/
def upperContactSet (φ : MultiState n → ℝ) (x₀ : MultiState n) (r δ : ℝ) :
    Set (MultiState n) :=
  {x ∈ ball x₀ (r / 4) | ∃ p ∈ ball (0 : MultiState n) δ,
    ∀ y ∈ closedBall x₀ r, φ y - ⟪p, y⟫_ℝ ≤ φ x - ⟪p, x⟫_ℝ}

/-- **Jensen's Lemma** (`[crandallishii1992]`, Lemma A.3) on `MultiState n`.
If `φ : MultiState n → ℝ` is continuous and `C`-semiconvex (`C > 0`) on `closedBall x₀ r` (`r > 0`)
and satisfies the strict quadratic maximum bound `φ y ≤ φ x₀ - γ * ‖y - x₀‖²` (`γ > 0`) on
`closedBall x₀ r`, then for every `δ` with `0 < δ < min (γ * r / 4) (C * r / 8)`:
1. Every `x ∈ upperContactSet φ x₀ r δ` is Fréchet-differentiable with a unique upper-contact
   slope `p` satisfying `HasFDerivAt φ (innerSL ℝ p) x`.
2. The slope map `x ↦ ∇φ(x)` is `(2 * C)`-Lipschitz on `upperContactSet φ x₀ r δ` and covers
   `ball 0 δ`.
3. Consequently, **`0 < volume (upperContactSet φ x₀ r δ)`**, and hence every Lebesgue-full
   subset `S` (`volume Sᶜ = 0`) intersects `upperContactSet φ x₀ r δ`. -/
theorem jensen_lemma_pos_measure {C r γ δ : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hγ : 0 < γ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < min (γ * r / 4) (C * r / 8))
    {φ : MultiState n → ℝ} {x₀ : MultiState n}
    (hφ_cont : ContinuousOn φ (closedBall x₀ r))
    (hφ_sc : IsSemiconvexOn C (closedBall x₀ r) φ)
    (hφ_max : ∀ y ∈ closedBall x₀ r, φ y ≤ φ x₀ - γ * ‖y - x₀‖ ^ 2) :
    0 < volume (upperContactSet φ x₀ r δ) := by
  have hopen_sub : IsOpen (ball x₀ r) := isOpen_ball
  have hconv_sub : Convex ℝ (ball x₀ r) := convex_ball x₀ r
  have hsc_open : IsSemiconvexOn C (ball x₀ r) φ := hφ_sc.subset ball_subset_closedBall hconv_sub
  have hcont_open : ContinuousOn φ (ball x₀ r) := hφ_cont.mono ball_subset_closedBall
  -- Step 1: Every `x ∈ upperContactSet` has a unique slope `p` satisfying quadratic lower bound.
  have hquad_lower : ∀ {x p : MultiState n}, x ∈ ball x₀ (r / 4) →
      (∀ y ∈ closedBall x₀ r, φ y - ⟪p, y⟫_ℝ ≤ φ x - ⟪p, x⟫_ℝ) →
      ∀ y ∈ ball x₀ r, φ x + ⟪p, y - x⟫_ℝ - (C / 2) * ‖y - x‖ ^ 2 ≤ φ y := by
    intro x p hx hmax
    have hx_in : x ∈ ball x₀ r := ball_subset_ball (by linarith) hx
    obtain ⟨q, hq⟩ := hsc_open.exists_subgradient_lower_bound hopen_sub hconv_sub hcont_open hx_in
    -- Show `q = p` by testing `y = x + t • (q - p)` as `t → 0⁺`.
    have hqp : q = p := by
      by_contra hne
      have hd_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let t : ℝ := min (r / (4 * ‖q - p‖)) (1 / (C + 1))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      let y : MultiState n := x + t • (q - p)
      have hy_in : y ∈ ball x₀ r := by
        rw [mem_ball, dist_eq_norm]
        have hrew : y - x₀ = (x - x₀) + t • (q - p) := by dsimp [y]; abel
        rw [hrew]
        have hx1 : ‖x - x₀‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hx
        have ht1 : t * ‖q - p‖ ≤ r / 4 := by
          have h1 : t ≤ r / (4 * ‖q - p‖) := min_le_left _ _
          have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
          have heq : r / (4 * ‖q - p‖) * ‖q - p‖ = r / 4 := by field_simp [hd_pos.ne']
          linarith
        have hsm : ‖t • (q - p)‖ = t * ‖q - p‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc ‖(x - x₀) + t • (q - p)‖ ≤ ‖x - x₀‖ + ‖t • (q - p)‖ := norm_add_le _ _
          _ < r / 4 + r / 4 := by linarith
          _ < r := by linarith
      have hlo := hq y hy_in
      have hhi := hmax y (ball_subset_closedBall hy_in)
      have hsub : ⟪q - p, t • (q - p)⟫_ℝ ≤ (C / 2) * ‖t • (q - p)‖ ^ 2 := by
        simp only [y, add_sub_cancel_left] at hlo
        have hhi' : φ y - φ x ≤ ⟪p, t • (q - p)⟫_ℝ := by
          have : y - x = t • (q - p) := add_sub_cancel_left x _
          have hip : ⟪p, y⟫_ℝ - ⟪p, x⟫_ℝ = ⟪p, y - x⟫_ℝ := (inner_sub_right p y x).symm
          rw [this] at hip
          linarith
        rw [inner_sub_left]; linarith
      rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow] at hsub
      have ht_ub : t * C < 1 := by
        have h1 : t ≤ 1 / (C + 1) := min_le_right _ _
        have h2 : t * (C + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ C + 1)
          have heq : 1 / (C + 1) * (C + 1) = 1 := by field_simp
          linarith
        linarith
      have hpos : 0 < t * ‖q - p‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hd_pos)
      nlinarith
    rw [← hqp]; exact hq
  -- Step 2: Choose slope map `slopeMap` on `upperContactSet` and prove `(2C)`-Lipschitz.
  let K := upperContactSet φ x₀ r δ
  classical
  let slopeMap : MultiState n → MultiState n := fun x ↦
    if hx : x ∈ K then Classical.choose hx.2 else 0
  have hslope_spec : ∀ x (hx : x ∈ K),
      slopeMap x ∈ ball (0 : MultiState n) δ ∧
      ∀ y ∈ closedBall x₀ r, φ y - ⟪slopeMap x, y⟫_ℝ ≤ φ x - ⟪slopeMap x, x⟫_ℝ := by
    intro x hx
    have hsm : slopeMap x = Classical.choose hx.2 := by simp [slopeMap, hx]
    rw [hsm]
    exact Classical.choose_spec hx.2
  have hslope_lip : LipschitzOnWith (Real.toNNReal (2 * C)) slopeMap K := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ hx₁ x₂ hx₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith)]
    set p₁ := slopeMap x₁
    set p₂ := slopeMap x₂
    by_cases hp : p₁ = p₂
    · simp only [hp, sub_self, norm_zero]
      positivity
    · have hp_pos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have ⟨hp₁_b, hp₁_m⟩ := hslope_spec x₁ hx₁
      have ⟨hp₂_b, hp₂_m⟩ := hslope_spec x₂ hx₂
      let h : MultiState n := (1 / C) • (p₁ - p₂)
      have hh_norm : ‖h‖ < r / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hp1 : ‖p₁‖ < δ := by simpa [mem_ball, dist_zero_right] using hp₁_b
        have hp2 : ‖p₂‖ < δ := by simpa [mem_ball, dist_zero_right] using hp₂_b
        have hpdiff : ‖p₁ - p₂‖ < 2 * δ := (norm_sub_le p₁ p₂).trans_lt (by linarith)
        have hδC : δ < C * r / 8 := hδ_lt.trans_le (min_le_right _ _)
        calc (1 / C) * ‖p₁ - p₂‖ < (1 / C) * (2 * δ) :=
              mul_lt_mul_of_pos_left hpdiff (by positivity)
          _ < (1 / C) * (2 * (C * r / 8)) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = r / 4 := by field_simp [hC.ne']; ring
      have hy_in : x₁ + h ∈ ball x₀ r := by
        rw [mem_ball, dist_eq_norm]
        have hrew : x₁ + h - x₀ = (x₁ - x₀) + h := by abel
        rw [hrew]
        have hx1 : ‖x₁ - x₀‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hx₁.1
        calc ‖(x₁ - x₀) + h‖ ≤ ‖x₁ - x₀‖ + ‖h‖ := norm_add_le _ _
          _ < r / 4 + r / 4 := by linarith
          _ < r := by linarith
      have hx2_in : x₂ ∈ closedBall x₀ r := ball_subset_closedBall (ball_subset_ball (by linarith)
        hx₂.1)
      have hA := hquad_lower hx₁.1 hp₁_m (x₁ + h) hy_in
      have hB := hp₂_m (x₁ + h) (ball_subset_closedBall hy_in)
      have hC_max := hp₁_m x₂ hx2_in
      have hcomb : ⟪p₁ - p₂, h⟫_ℝ - (C / 2) * ‖h‖ ^ 2 ≤ ⟪p₁ - p₂, x₂ - x₁⟫_ℝ := by
        simp only [add_sub_cancel_left] at hA
        rw [inner_add_right] at hB
        have hip1 : ⟪p₁, x₂⟫_ℝ - ⟪p₁, x₁⟫_ℝ = ⟪p₁, x₂ - x₁⟫_ℝ := (inner_sub_right _ _ _).symm
        have hip2 : ⟪p₂, x₁⟫_ℝ - ⟪p₂, x₂⟫_ℝ = -⟪p₂, x₂ - x₁⟫_ℝ := by
          rw [← inner_sub_right, ← inner_neg_right, neg_sub]
        have hs1 : ⟪p₁ - p₂, h⟫_ℝ = ⟪p₁, h⟫_ℝ - ⟪p₂, h⟫_ℝ := inner_sub_left _ _ _
        have hs2 : ⟪p₁ - p₂, x₂ - x₁⟫_ℝ = ⟪p₁, x₂ - x₁⟫_ℝ - ⟪p₂, x₂ - x₁⟫_ℝ := inner_sub_left _ _ _
        linarith
      have hlhs : ⟪p₁ - p₂, h⟫_ℝ - (C / 2) * ‖h‖ ^ 2 = (1 / (2 * C)) * ‖p₁ - p₂‖ ^ 2 := by
        dsimp only [h]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg (by positivity), mul_pow]
        field_simp [hC.ne']; ring
      rw [hlhs] at hcomb
      have hcs := hcomb.trans (real_inner_le_norm (p₁ - p₂) (x₂ - x₁))
      rw [norm_sub_rev x₂ x₁] at hcs
      have hmul : (1 / (2 * C)) * ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ := by nlinarith
      have : (2 * C) * ((1 / (2 * C)) * ‖p₁ - p₂‖) = ‖p₁ - p₂‖ := by field_simp [hC.ne']
      nlinarith
  -- Step 3: `ball 0 δ ⊆ slopeMap '' K` (maximizer of `y ↦ φ y - ⟪p, y⟫` lies in `ball x₀ (r/4)`).
  have hcover : ball (0 : MultiState n) δ ⊆ slopeMap '' K := by
    intro p hp
    have hcont_p : ContinuousOn (fun y ↦ φ y - ⟪p, y⟫_ℝ) (closedBall x₀ r) :=
      hφ_cont.sub (continuous_const.inner continuous_id).continuousOn
    obtain ⟨x, hx_mem, hx_max⟩ :=
      (isCompact_closedBall x₀ r).exists_isMaxOn ⟨x₀, mem_closedBall_self hr.le⟩ hcont_p
    have hx_ball4 : x ∈ ball x₀ (r / 4) := by
      have hm := hx_max (mem_closedBall_self hr.le)
      have hq := hφ_max x hx_mem
      have hpn : ‖p‖ < δ := by simpa [mem_ball, dist_zero_right] using hp
      have hcs : -⟪p, x - x₀⟫_ℝ ≤ ‖p‖ * ‖x - x₀‖ := by
        have h := real_inner_le_norm (-p) (x - x₀)
        rw [inner_neg_left, norm_neg] at h
        exact h
      have hineq : γ * ‖x - x₀‖ ^ 2 ≤ ‖p‖ * ‖x - x₀‖ := by
        change φ x₀ - ⟪p, x₀⟫_ℝ ≤ φ x - ⟪p, x⟫_ℝ at hm
        have hip : ⟪p, x⟫_ℝ - ⟪p, x₀⟫_ℝ = ⟪p, x - x₀⟫_ℝ := (inner_sub_right _ _ _).symm
        linarith
      rw [mem_ball, dist_eq_norm]
      by_cases hx0 : x = x₀
      · subst hx0; simp; linarith
      · have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx0)
        have h1 : γ * ‖x - x₀‖ ≤ ‖p‖ := by nlinarith
        have hδγ : δ < γ * r / 4 := hδ_lt.trans_le (min_le_left _ _)
        nlinarith
    have hxK : x ∈ K := ⟨hx_ball4, p, hp, hx_max⟩
    -- Prove `slopeMap x = p` by uniqueness of the Fréchet derivative at `x`.
    have huniq : slopeMap x = p := by
      have ⟨_, hsm⟩ := hslope_spec x hxK
      set p' := slopeMap x
      by_contra hne
      have hd_pos : 0 < ‖p' - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let t : ℝ := min (r / (4 * ‖p' - p‖)) (1 / (C + 1))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      let y : MultiState n := x + t • (p' - p)
      have hy_in : y ∈ ball x₀ r := by
        rw [mem_ball, dist_eq_norm]
        have hrew : y - x₀ = (x - x₀) + t • (p' - p) := by dsimp [y]; abel
        rw [hrew]
        have hx1 : ‖x - x₀‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hx_ball4
        have ht1 : t * ‖p' - p‖ ≤ r / 4 := by
          have := mul_le_mul_of_nonneg_right
            (min_le_left _ _ : t ≤ r / (4 * ‖p' - p‖)) hd_pos.le
          have heq : r / (4 * ‖p' - p‖) * ‖p' - p‖ = r / 4 := by field_simp [hd_pos.ne']
          linarith
        have hsm' : ‖t • (p' - p)‖ = t * ‖p' - p‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc ‖(x - x₀) + t • (p' - p)‖ ≤ ‖x - x₀‖ + ‖t • (p' - p)‖ := norm_add_le _ _
          _ < r / 4 + r / 4 := by linarith
          _ < r := by linarith
      have hlo := hquad_lower hx_ball4 hsm y hy_in
      have hhi := hx_max (ball_subset_closedBall hy_in)
      have hsub : ⟪p' - p, t • (p' - p)⟫_ℝ ≤ (C / 2) * ‖t • (p' - p)‖ ^ 2 := by
        simp only [y, add_sub_cancel_left] at hlo
        have hhi' : φ y - φ x ≤ ⟪p, t • (p' - p)⟫_ℝ := by
          have hhi_val : φ y - ⟪p, y⟫_ℝ ≤ φ x - ⟪p, x⟫_ℝ := hx_max (ball_subset_closedBall hy_in)
          have : y - x = t • (p' - p) := add_sub_cancel_left x _
          have hip : ⟪p, y⟫_ℝ - ⟪p, x⟫_ℝ = ⟪p, y - x⟫_ℝ := (inner_sub_right _ _ _).symm
          rw [this] at hip
          linarith
        have hsub_l : ⟪p' - p, t • (p' - p)⟫_ℝ =
            ⟪p', t • (p' - p)⟫_ℝ - ⟪p, t • (p' - p)⟫_ℝ := inner_sub_left _ _ _
        linarith
      rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow] at hsub
      have ht_ub : t * C < 1 := by
        have h1 : t ≤ 1 / (C + 1) := min_le_right _ _
        have h2 : t * (C + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ C + 1)
          have heq : 1 / (C + 1) * (C + 1) = 1 := by field_simp
          linarith
        linarith
      have hpos : 0 < t * ‖p' - p‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hd_pos)
      nlinarith
    exact ⟨x, hxK, huniq⟩
  -- Step 4: Positive measure of `ball 0 δ` + Lusin (N) forces `0 < volume K`.
  have hball_pos : 0 < volume (ball (0 : MultiState n) δ) :=
    isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ_pos)
  by_contra hzero
  push Not at hzero
  have hK0 : volume K = 0 := le_antisymm hzero bot_le
  have himg0 : volume (slopeMap '' K) = 0 := volume_image_eq_zero_of_lipschitzOn hslope_lip hK0
  have hle : volume (ball (0 : MultiState n) δ) ≤ 0 := (measure_mono hcover).trans_eq himg0
  exact not_lt_of_ge hle hball_pos

end JensenLemma

section MoreauAndAlexandrov

variable {n : ℕ}

/-- **Convexity gives existence of the Moreau–Yosida minimizer** on all of `MultiState n` for any
continuous convex function `g : MultiState n → ℝ`. -/
lemma exists_moreau_minimizer {g : MultiState n → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (z : MultiState n) :
    ∃ x : MultiState n, ∀ y : MultiState n,
      g x + (1 / 2 : ℝ) * ‖x - z‖ ^ 2 ≤ g y + (1 / 2 : ℝ) * ‖y - z‖ ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := exists_subgradient_of_convexOn_open isOpen_univ convex_univ
    hg_conv hg_cont.continuousOn (mem_univ (0 : MultiState n))
  let F : MultiState n → ℝ := fun y ↦ g y + (1 / 2 : ℝ) * ‖y - z‖ ^ 2
  have hF_cont : Continuous F := hg_cont.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  -- Coercivity: pick `R > 0` so `F y > F z` for all `‖y - z‖ > R`.
  let R : ℝ := 2 * ‖q₀‖ + 2 * |F z - g 0 - ⟪q₀, z⟫_ℝ| + 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨x, hx_mem, hx_min⟩ := (isCompact_closedBall z R).exists_isMinOn
    ⟨z, mem_closedBall_self hR_pos.le⟩ hF_cont.continuousOn
  refine ⟨x, fun y ↦ ?_⟩
  by_cases hy : y ∈ closedBall z R
  · exact hx_min hy
  · have hxz : F x ≤ F z := hx_min (mem_closedBall_self hR_pos.le)
    have hgt : R < ‖y - z‖ := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hsub : g 0 + ⟪q₀, y⟫_ℝ ≤ g y := by simpa using hq₀ y (mem_univ y)
    have hcs : -‖q₀‖ * ‖y - z‖ ≤ ⟪q₀, y - z⟫_ℝ := by
      have h := real_inner_le_norm (-q₀) (y - z)
      rw [inner_neg_left, norm_neg] at h
      linarith
    have hsplit : ⟪q₀, y⟫_ℝ = ⟪q₀, y - z⟫_ℝ + ⟪q₀, z⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    have hdiff : F z - g 0 - ⟪q₀, z⟫_ℝ ≤ |F z - g 0 - ⟪q₀, z⟫_ℝ| := le_abs_self _
    have hFy : F z ≤ F y := by
      dsimp only [F] at hdiff ⊢
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖y - z‖ ^ 2 - ‖q₀‖ * ‖y - z‖ - |F z - g 0 - ⟪q₀, z⟫_ℝ| := by
        dsimp only [R] at hgt
        nlinarith [norm_nonneg q₀, abs_nonneg (F z - g 0 - ⟪q₀, z⟫_ℝ)]
      dsimp only [F] at h1
      have hzz : ‖z - z‖ ^ 2 = 0 := by simp
      rw [hzz]
      linarith
    exact hxz.trans hFy

/-- **Moreau–Yosida resolvent** `J_g(z) = argmin_y (g(y) + ½ ‖y - z‖²)` of a continuous convex
function `g : MultiState n → ℝ`. -/
def moreauResolvent (g : MultiState n → ℝ)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (z : MultiState n) : MultiState n :=
  Classical.choose (exists_moreau_minimizer hg_conv hg_cont z)

lemma moreauResolvent_min {g : MultiState n → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (z y : MultiState n) :
    let x := moreauResolvent g hg_conv hg_cont z
    g x + (1 / 2 : ℝ) * ‖x - z‖ ^ 2 ≤ g y + (1 / 2 : ℝ) * ‖y - z‖ ^ 2 :=
  Classical.choose_spec (exists_moreau_minimizer hg_conv hg_cont z) y

/-- First-order optimality: `z - J_g(z) ∈ ∂g(J_g(z))`. -/
lemma moreauResolvent_subgrad {g : MultiState n → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (z y : MultiState n) :
    let x := moreauResolvent g hg_conv hg_cont z
    g x + ⟪z - x, y - x⟫_ℝ ≤ g y := by
  intro x
  have hle_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ⟪z - x, y - x⟫_ℝ - (t / 2) * ‖y - x‖ ^ 2 ≤ g y - g x := fun t ht ht1 ↦ by
    let yt : MultiState n := (1 - t) • x + t • y
    have hm := moreauResolvent_min hg_conv hg_cont z yt
    have hcv := hg_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht1) ht.le (by ring)
    simp only [smul_eq_mul] at hcv
    change g ((1 - t) • x + t • y) ≤ (1 - t) * g x + t * g y at hcv
    have hyt_sub : yt - z = (x - z) + t • (y - x) := by
      dsimp only [yt]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hyt_sub, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow] at hm
    have hip : ⟪x - z, y - x⟫_ℝ = -⟪z - x, y - x⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    rw [hip] at hm
    nlinarith
  have hle_eps : ∀ ε > 0, ⟪z - x, y - x⟫_ℝ - ε ≤ g y - g x := fun ε hε ↦ by
    let t : ℝ := min 1 (2 * ε / (‖y - x‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min one_pos (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have h := hle_t t ht_pos ht_le1
    have hbd : (t / 2) * ‖y - x‖ ^ 2 ≤ ε := by
      have ht2 : t ≤ 2 * ε / (‖y - x‖ ^ 2 + 1) := min_le_right _ _
      have h1 : t * (‖y - x‖ ^ 2 + 1) ≤ 2 * ε := by
        have := mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ ‖y - x‖ ^ 2 + 1)
        have heq : 2 * ε / (‖y - x‖ ^ 2 + 1) * (‖y - x‖ ^ 2 + 1) = 2 * ε := by field_simp
        linarith
      nlinarith [sq_nonneg ‖y - x‖]
    linarith
  have hle : g x + ⟪z - x, y - x⟫_ℝ - g y ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε ↦ by linarith [hle_eps ε hε]
  linarith

/-- Uniqueness characterization of `moreauResolvent`: if `p ∈ ∂g(x)`, then `J_g(x + p) = x`. -/
lemma moreauResolvent_eq_of_subgrad {g : MultiState n → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    {x p : MultiState n} (hp : ∀ y : MultiState n, g x + ⟪p, y - x⟫_ℝ ≤ g y) :
    moreauResolvent g hg_conv hg_cont (x + p) = x := by
  let x' := moreauResolvent g hg_conv hg_cont (x + p)
  have h1 := moreauResolvent_subgrad hg_conv hg_cont (x + p) x
  have h2 := hp x'
  have hsub : ⟪(x + p) - x', x - x'⟫_ℝ + ⟪p, x' - x⟫_ℝ = ‖x - x'‖ ^ 2 := by
    rw [show (x + p) - x' = (x - x') + p by abel, inner_add_left,
      show x' - x = -(x - x') by abel, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hle : ‖x - x'‖ ^ 2 ≤ 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))).symm

/-- **Firm nonexpansiveness** of `moreauResolvent`:
`‖J_g(z₁) - J_g(z₂)‖² ≤ ⟪J_g(z₁) - J_g(z₂), z₁ - z₂⟫_ℝ`. -/
lemma moreauResolvent_firmly_nonexpansive {g : MultiState n → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (z₁ z₂ : MultiState n) :
    let J := moreauResolvent g hg_conv hg_cont
    ‖J z₁ - J z₂‖ ^ 2 ≤ ⟪J z₁ - J z₂, z₁ - z₂⟫_ℝ := by
  intro J
  have h1 : g (J z₁) + ⟪z₁ - J z₁, J z₂ - J z₁⟫_ℝ ≤ g (J z₂) :=
    moreauResolvent_subgrad hg_conv hg_cont z₁ (J z₂)
  have h2 : g (J z₂) + ⟪z₂ - J z₂, J z₁ - J z₂⟫_ℝ ≤ g (J z₁) :=
    moreauResolvent_subgrad hg_conv hg_cont z₂ (J z₁)
  have hsum : 0 ≤ ⟪(z₁ - J z₁) - (z₂ - J z₂), J z₁ - J z₂⟫_ℝ := by
    have hneg : ⟪z₁ - J z₁, J z₂ - J z₁⟫_ℝ = -⟪z₁ - J z₁, J z₁ - J z₂⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [inner_sub_left]
    linarith
  have hrew : (z₁ - J z₁) - (z₂ - J z₂) = (z₁ - z₂) - (J z₁ - J z₂) := by abel
  rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm (J z₁ - J z₂) (z₁ - z₂)] at hsum
  linarith

/-- **Global `1`-Lipschitzness** of `moreauResolvent`. -/
lemma moreauResolvent_lipschitzWith {g : MultiState n → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) :
    LipschitzWith 1 (moreauResolvent g hg_conv hg_cont) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set J := moreauResolvent g hg_conv hg_cont
  by_cases h : J z₁ = J z₂
  · simp [h]
  · have hpos : 0 < ‖J z₁ - J z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hf := moreauResolvent_firmly_nonexpansive hg_conv hg_cont z₁ z₂
    have hcs := real_inner_le_norm (J z₁ - J z₂) (z₁ - z₂)
    nlinarith

/-- **Slab volume bound on `MultiState n`.** For any unit vector `w` and radii `a, r > 0`, the set
`{y | |⟪w, y - c⟫_ℝ| ≤ a ∧ ‖y - c‖ ≤ r}` has Lebesgue measure at most
`ENNReal.ofReal (2 ^ n * a * r ^ (n - 1))`. -/
lemma volume_slab_le {c w : MultiState n} (hn : 1 ≤ n) (hw : ‖w‖ = 1)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    volume {y : MultiState n | |⟪w, y - c⟫_ℝ| ≤ a ∧ ‖y - c‖ ≤ r} ≤
      ENNReal.ofReal (2 ^ n * a * r ^ (n - 1)) := by
  have horth : Orthonormal ℝ ((↑) : ({w} : Set (MultiState n)) → MultiState n) := by
    rw [orthonormal_iff_ite]
    intro x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    have hxw : (x : MultiState n) = w := x.2
    simp [hxw, hw]
  obtain ⟨u, b, hwu, hb_coe⟩ := horth.exists_orthonormalBasis_extension
  let i₀ : u := ⟨w, hwu (mem_singleton w)⟩
  have hb0 : b i₀ = w := congrFun hb_coe i₀
  have hcard : Fintype.card u = n := by
    have h1 := b.toBasis.mk_eq_rank.symm
    have h2 : Module.finrank ℝ (MultiState n) = Fintype.card u := by
      simpa using Module.finrank_eq_card_basis b.toBasis
    have h3 : Module.finrank ℝ (MultiState n) = n := by simp [MultiState]
    omega
  let box : Set (EuclideanSpace ℝ u) :=
    {v | ∀ i : u, |v i| ≤ if i = i₀ then a else r}
  have hsub : {y : MultiState n | |⟪w, y - c⟫_ℝ| ≤ a ∧ ‖y - c‖ ≤ r} ⊆
      (fun y ↦ b.repr (y - c)) ⁻¹' box := fun y hy i ↦ by
    change |b.repr (y - c) i| ≤ if i = i₀ then a else r
    have hcoord : b.repr (y - c) i = ⟪b i, y - c⟫_ℝ := b.repr_apply_apply (y - c) i
    rw [hcoord]
    split_ifs with hi
    · subst hi; rw [hb0]; exact hy.1
    · calc |⟪b i, y - c⟫_ℝ| ≤ ‖b i‖ * ‖y - c‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖y - c‖ := by rw [b.orthonormal.1 i]
        _ ≤ r := by linarith [hy.2]
  have hmp : MeasurePreserving (fun y : MultiState n ↦ b.repr (y - c)) volume volume :=
    (b.measurePreserving_repr).comp (measurePreserving_sub_right volume c)
  have hbox_meas : MeasurableSet box := by
    have : box = ⋂ i : u, {v : EuclideanSpace ℝ u |
        |v i| ≤ if i = i₀ then a else r} := by ext v; simp [box]
    rw [this]
    refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
    exact ((EuclideanSpace.proj i).continuous.abs).measurable
  have hvol_box : volume box = ENNReal.ofReal (2 ^ n * a * r ^ (n - 1)) := by
    rw [← (PiLp.volume_preserving_toLp u).measure_preimage hbox_meas.nullMeasurableSet]
    have hpre : (WithLp.toLp 2 : (u → ℝ) → EuclideanSpace ℝ u) ⁻¹' box =
        univ.pi fun i : u ↦ Icc (-(if i = i₀ then a else r)) (if i = i₀ then a else r) := by
      ext v; simp [box, abs_le, Pi.le_def, forall_and]
    rw [hpre, volume_pi_pi]
    have hprod : ∏ i : u, volume (Icc (-(if i = i₀ then a else r))
        (if i = i₀ then a else r)) =
        ∏ i : u, ENNReal.ofReal (2 * if i = i₀ then a else r) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.volume_Icc]
      split_ifs <;> ring_nf
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by split_ifs <;> linarith)]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have herase : ∏ x ∈ Finset.univ.erase i₀, (2 * if x = i₀ then a else r) =
        (2 * r) ^ (n - 1) := by
      have : ∀ x ∈ Finset.univ.erase i₀, (2 * if x = i₀ then a else r) = 2 * r := by
        intro x hx; simp [Finset.ne_of_mem_erase hx]
      rw [Finset.prod_congr rfl this, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
    rw [herase, mul_pow]
    have hpow : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ']
    calc 2 * a * (2 ^ (n - 1) * r ^ (n - 1)) = (2 * 2 ^ (n - 1)) * a * r ^ (n - 1) := by ring
      _ = 2 ^ n * a * r ^ (n - 1) := by rw [hpow]
  calc volume {y : MultiState n | |⟪w, y - c⟫_ℝ| ≤ a ∧ ‖y - c‖ ≤ r}
      ≤ volume ((fun y ↦ b.repr (y - c)) ⁻¹' box) := measure_mono hsub
    _ = volume box := hmp.measure_preimage hbox_meas.nullMeasurableSet
    _ = ENNReal.ofReal (2 ^ n * a * r ^ (n - 1)) := hvol_box

/-- **Lipschitz Sard lemma at singular points** (`det DJ = 0`) on `MultiState n`.
If `J : MultiState n → MultiState n` is `1`-Lipschitz, then the image of the set of points where
`J` is differentiable with non-injective derivative has Lebesgue measure zero. -/
lemma volume_image_singular_eq_zero {J : MultiState n → MultiState n}
    (hJ : LipschitzWith 1 J) :
    volume (J '' {z | DifferentiableAt ℝ J z ∧ ¬ Function.Injective (fderiv ℝ J z)}) = 0 := by
  let S : Set (MultiState n) :=
    {z | DifferentiableAt ℝ J z ∧ ¬ Function.Injective (fderiv ℝ J z)}
  by_cases hn0 : n = 0
  · subst hn0
    have hSe : S = ∅ := by
      ext z; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      intro _; exact Function.injective_of_subsingleton _
    change volume (J '' S) = 0
    rw [hSe, image_empty, measure_empty]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  -- Enough to show `volume (J '' (S ∩ ball 0 (R + 1))) = 0` for every `R : ℕ`.
  have hcov_univ : J '' S ⊆ ⋃ R : ℕ, J '' (S ∩ ball (0 : MultiState n) (R + 1)) := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨Nat.ceil ‖z‖, z, ⟨hz, ?_⟩, rfl⟩
    rw [mem_ball, dist_zero_right]
    exact (Nat.le_ceil ‖z‖).trans_lt (by linarith)
  refine le_antisymm ((measure_mono hcov_univ).trans
    ((measure_iUnion_le _).trans (le_of_eq ?_))) bot_le
  have hR_zero : ∀ R : ℕ, volume (J '' (S ∩ ball (0 : MultiState n) (R + 1))) = 0 := fun R ↦ by
    let SR : Set (MultiState n) := S ∩ ball (0 : MultiState n) (R + 1)
    let ω : ℝ := (Real.sqrt Real.pi) ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
    have hω_pos : 0 < ω := by
      dsimp only [ω]
      exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n)
        (Real.Gamma_pos_of_pos (by positivity))
    have hball_vol : ∀ (c : MultiState n) (r : ℝ), 0 ≤ r →
        volume (ball c r) = ENNReal.ofReal (r ^ n * ω) := fun c r hr ↦ by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
        ← ENNReal.ofReal_mul (pow_nonneg hr n)]
    -- Show `volume (J '' SR) ≤ ENNReal.ofReal (ε * 10 ^ n / ω) * volume (ball 0 (R + 2))`.
    have hbound : ∀ ε : ℝ, 0 < ε →
        volume (J '' SR) ≤ ENNReal.ofReal (ε * 10 ^ n / ω) *
          volume (ball (0 : MultiState n) (R + 2)) := fun ε hε ↦ by
      -- For every `z ∈ SR`, pick `r_z ∈ (0, 1/5]` so `J '' ball z (5 r_z)` lies in a thin slab.
      have hloc : ∀ z ∈ SR, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 5 ∧
          volume (J '' ball z (5 * r)) ≤ ENNReal.ofReal (ε * 10 ^ n * r ^ n) := by
        intro z hz
        obtain ⟨hdiff, hninj⟩ := hz.1
        have hnsurj : ¬ Function.Surjective (fderiv ℝ J z).toLinearMap := fun hsurj ↦
          hninj (LinearMap.injective_iff_surjective.mpr hsurj)
        have hne_top : LinearMap.range (fderiv ℝ J z).toLinearMap ≠ ⊤ := fun htop ↦
          hnsurj (LinearMap.range_eq_top.mp htop)
        have hperp_ne : (LinearMap.range (fderiv ℝ J z).toLinearMap)ᗮ ≠ ⊥ := by
          intro hbot
          exact hne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
        obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
        let w : MultiState n := ‖w₀‖⁻¹ • w₀
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
        have hw_orth : ∀ v : MultiState n, ⟪w, fderiv ℝ J z v⟫_ℝ = 0 := fun v ↦ by
          dsimp only [w]
          rw [inner_smul_left, RCLike.conj_to_real]
          have : ⟪w₀, fderiv ℝ J z v⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal _ w₀).mp hw₀_mem _ ⟨v, rfl⟩
          rw [this, mul_zero]
        have hf := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt).bound hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hf
        let r : ℝ := min (1 / 5) (δ / 10)
        have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
        have hr_le : r ≤ 1 / 5 := min_le_left _ _
        refine ⟨r, hr_pos, hr_le, ?_⟩
        have hsub_slab : J '' ball z (5 * r) ⊆
            {y : MultiState n | |⟪w, y - J z⟫_ℝ| ≤ ε * (5 * r) ∧ ‖y - J z‖ ≤ 5 * r} := by
          rintro _ ⟨y, hy, rfl⟩
          have hdist : ‖y - z‖ < 5 * r := by simpa [mem_ball, dist_eq_norm] using hy
          have hdist_δ : dist (y - z) 0 < δ := by
            rw [dist_zero_right]
            have : r ≤ δ / 10 := min_le_right _ _
            linarith
          have hbd := hδ hdist_δ
          simp only [add_sub_cancel] at hbd
          refine ⟨?_, ?_⟩
          · calc |⟪w, J y - J z⟫_ℝ|
                = |⟪w, J y - J z - fderiv ℝ J z (y - z)⟫_ℝ| := by
                    rw [inner_sub_right (x := w) (y := J y - J z), hw_orth, sub_zero]
              _ ≤ ‖w‖ * ‖J y - J z - fderiv ℝ J z (y - z)‖ := abs_real_inner_le_norm _ _
              _ = ‖J y - J z - fderiv ℝ J z (y - z)‖ := by rw [hw_norm, one_mul]
              _ ≤ ε * ‖y - z‖ := hbd
              _ ≤ ε * (5 * r) := mul_le_mul_of_nonneg_left hdist.le hε.le
          · have hlip := hJ.dist_le_mul y z
            rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
            exact hlip.trans hdist.le
        refine (measure_mono hsub_slab).trans ((volume_slab_le hn hw_norm
          (by positivity) (by positivity)).trans_eq ?_)
        congr 1
        have hpow : (5 * r) * (5 * r) ^ (n - 1) = (5 * r) ^ n := by
          cases n with
          | zero => omega
          | succ k => simp [pow_succ']
        calc 2 ^ n * (ε * (5 * r)) * (5 * r) ^ (n - 1)
            = ε * 2 ^ n * ((5 * r) * (5 * r) ^ (n - 1)) := by ring
          _ = ε * 2 ^ n * (5 * r) ^ n := by rw [hpow]
          _ = ε * (2 * 5) ^ n * r ^ n := by rw [mul_pow, mul_pow]; ring
          _ = ε * 10 ^ n * r ^ n := by norm_num
      choose r hr_pos hr_le hr_vol using fun z : SR ↦ hloc z.1 z.2
      obtain ⟨u, _, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_ball
          (α := MultiState n) (ι := SR) univ (fun z ↦ z.1) r 1
          (fun z _ ↦ by linarith [hr_le z]) 5 (by norm_num)
      have hu_cnt : u.Countable := hu_disj.countable_of_isOpen
        (fun z _ ↦ isOpen_ball) (fun z _ ↦ ⟨z.1, mem_ball_self (hr_pos z)⟩)
      have hSR_cov : J '' SR ⊆ ⋃ z ∈ u, J '' ball z.1 (5 * r z) := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hzu, hmem⟩ := hu_cov (⟨y, hy⟩ : SR) (mem_univ _)
        exact mem_biUnion hzu ⟨y, hmem (mem_ball_self (hr_pos ⟨y, hy⟩)), rfl⟩
      have hsum_balls : ∑' z : u, volume (ball z.1.1 (r z.1)) ≤
          volume (ball (0 : MultiState n) (R + 2)) := by
        have hsub : (⋃ z : u, ball z.1.1 (r z.1)) ⊆ ball (0 : MultiState n) (R + 2) := by
          rintro y hy
          obtain ⟨z, hz⟩ := mem_iUnion.mp hy
          have h1 : ‖z.1.1‖ < (R : ℝ) + 1 := by
            simpa [mem_ball, dist_zero_right] using z.1.2.2
          have h2 : ‖y - z.1.1‖ < r z.1 := by simpa [mem_ball, dist_eq_norm] using hz
          have h3 : r z.1 ≤ 1 / 5 := hr_le z.1
          rw [mem_ball, dist_zero_right]
          have : ‖y‖ ≤ ‖z.1.1‖ + ‖y - z.1.1‖ := by
            simpa [add_sub_cancel] using norm_add_le z.1.1 (y - z.1.1)
          linarith
        have hpd : Pairwise (fun a b : u ↦ Disjoint (ball a.1.1 (r a.1)) (ball b.1.1 (r b.1))) :=
          fun a b hab ↦ hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
        have : Countable u := hu_cnt.to_subtype
        rw [← measure_iUnion hpd (fun _ ↦ measurableSet_ball)]
        exact measure_mono hsub
      have : Countable u := hu_cnt.to_subtype
      calc volume (J '' SR)
          ≤ volume (⋃ z ∈ u, J '' ball z.1 (5 * r z)) := measure_mono hSR_cov
        _ ≤ ∑' z : u, volume (J '' ball z.1.1 (5 * r z.1)) := by
            rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
        _ ≤ ∑' z : u, ENNReal.ofReal (ε * 10 ^ n * (r z.1) ^ n) :=
            ENNReal.tsum_le_tsum fun z ↦ hr_vol z.1
        _ = ∑' z : u, ENNReal.ofReal (ε * 10 ^ n / ω) * volume (ball z.1.1 (r z.1)) := by
            refine tsum_congr fun z ↦ ?_
            rw [hball_vol z.1.1 (r z.1) (hr_pos z.1).le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hω_pos.ne']
        _ = ENNReal.ofReal (ε * 10 ^ n / ω) * ∑' z : u, volume (ball z.1.1 (r z.1)) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (ε * 10 ^ n / ω) * volume (ball (0 : MultiState n) (R + 2)) :=
            mul_le_mul_right hsum_balls _
    have hV_fin : volume (ball (0 : MultiState n) (R + 2)) < ⊤ := by
      rw [hball_vol 0 (R + 2) (by positivity)]; exact ENNReal.ofReal_lt_top
    have hlim : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((1 / ((k : ℝ) + 1)) * 10 ^ n / ω) *
          volume (ball (0 : MultiState n) (R + 2))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k : ℕ ↦
          ((1 / ((k : ℝ) + 1)) * 10 ^ n / ω)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (h1.mul_const (10 ^ n)).div_const ω
      have henn : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal ((1 / ((k : ℝ) + 1)) * 10 ^ n / ω)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa using ENNReal.Tendsto.mul_const henn (Or.inr hV_fin.ne)
    exact le_antisymm (ge_of_tendsto hlim
      (Eventually.of_forall fun k ↦ hbound (1 / ((k : ℝ) + 1)) (by positivity))) bot_le
  simp [hR_zero]

/-- **Second-order Taylor expansion from differentiability of the gradient (convex telescoping).**
If `g : MultiState n → ℝ` is convex and continuous on `univ`, differentiable at `x` with gradient
`p`, and every subgradient `q ∈ ∂g(x + h)` satisfies `q = p + A h + o(‖h‖)` as `h → 0`, then `g`
admits the exact second-order Taylor expansion at `x` with symmetric matrix
`A_sym = (1 / 2) • (A + Aᵀ)`. -/
lemma convex_taylor_two_of_subgrad_deriv {g : MultiState n → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    {x p : MultiState n} {A : MultiState n →L[ℝ] MultiState n}
    (hgrad_diff : ∀ ε > 0, ∃ δ > 0, ∀ h : MultiState n, ‖h‖ < δ →
      ∀ q : MultiState n, (∀ y : MultiState n, g (x + h) + ⟪q, y - (x + h)⟫_ℝ ≤ g y) →
        ‖q - p - A h‖ ≤ ε * ‖h‖) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm ∧
      ∀ ε > 0, ∃ δ > 0, ∀ y : MultiState n, dist y x < δ →
        |g y - (g x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M (y - x))| ≤
          ε * ‖y - x‖ ^ 2 := by
  let A_mat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c ↦ ⟪basisVec n r, A (basisVec n c)⟫_ℝ
  let M : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A_mat + A_matᵀ)
  have hM_symm : M.IsSymm := by
    ext r c
    simp only [M, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hM_quad : ∀ v : MultiState n, matQuad M v = ⟪v, A v⟫_ℝ := fun v ↦ by
    have hsum_basis : ∀ u : MultiState n, ∑ a : Fin n, u a • basisVec n a = u := fun u ↦ by
      ext r
      have h_app : ∀ sf : Finset (Fin n),
          (∑ a ∈ sf, u a • basisVec n a) r = ∑ a ∈ sf, (u a • basisVec n a) r := fun sf ↦ by
        induction sf using Finset.induction_on with
        | empty => simp
        | @insert a sf ha ih => simp [Finset.sum_insert ha, ih]
      change (∑ a : Fin n, u a • basisVec n a) r = u r
      rw [h_app]; simp [basisVec]
    have hAv : ⟪v, A v⟫_ℝ = ∑ r : Fin n, ∑ c : Fin n, A_mat r c * v c * v r := by
      conv_lhs => rw [← hsum_basis v]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, A_mat, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]; ring
    have hAT : ∑ r : Fin n, ∑ c : Fin n, A_mat c r * v c * v r =
        ∑ r : Fin n, ∑ c : Fin n, A_mat r c * v c * v r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    calc matQuad M v
        = (1 / 2 : ℝ) * (∑ r : Fin n, ∑ c : Fin n, A_mat r c * v c * v r) +
          (1 / 2 : ℝ) * (∑ r : Fin n, ∑ c : Fin n, A_mat c r * v c * v r) := by
            simp only [matQuad, M, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
              smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ r : Fin n, ∑ c : Fin n, A_mat r c * v c * v r := by rw [hAT]; ring
      _ = ⟪v, A v⟫_ℝ := hAv.symm
  refine ⟨M, hM_symm, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbd⟩ := hgrad_diff ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  set h := y - x
  have hh_lt : ‖h‖ < δ := by simpa [dist_eq_norm] using hy
  rw [hM_quad h]
  -- Telescoping bound over `N` equal subdivisions of `[0, 1]`.
  have hstep_N : ∀ N : ℕ, 0 < N →
      |g (x + h) - (g x + ⟪p, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, A h⟫_ℝ)| ≤
        ε * ‖h‖ ^ 2 + |⟪h, A h⟫_ℝ| / (2 * (N : ℝ)) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let pt : ℕ → MultiState n := fun k ↦ x + ((k : ℝ) / (N : ℝ)) • h
    have hsub_ex : ∀ k : ℕ, ∃ q : MultiState n,
        ∀ w : MultiState n, g (pt k) + ⟪q, w - pt k⟫_ℝ ≤ g w := fun k ↦ by
      obtain ⟨q, hq⟩ := exists_subgradient_of_convexOn_open isOpen_univ convex_univ hg_conv
        hg_cont.continuousOn (mem_univ (pt k))
      exact ⟨q, fun w ↦ hq w (mem_univ w)⟩
    choose q hq using hsub_ex
    have hq_bd : ∀ k ≤ N, ‖q k - p - ((k : ℝ) / (N : ℝ)) • A h‖ ≤ ε * ‖h‖ := fun k hk ↦ by
      have ht0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have ht1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
      have hn_le : ‖((k : ℝ) / (N : ℝ)) • h‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg h) ht1
      have h1 := hbd (((k : ℝ) / (N : ℝ)) • h) (hn_le.trans_lt hh_lt) (q k) (hq k)
      rw [map_smul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hn_le hε.le)
    have hdiff_pt : ∀ k : ℕ, pt (k + 1) - pt k = ((1 : ℝ) / (N : ℝ)) • h := fun k ↦ by
      dsimp only [pt]; push_cast
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; field_simp [hN_pos.ne']; ring
    have hlo_k : ∀ k ∈ Finset.range N,
        ((1 : ℝ) / (N : ℝ)) * ⟪p, h⟫_ℝ + ((k : ℝ) / (N : ℝ) ^ 2) * ⟪h, A h⟫_ℝ -
          (ε / (N : ℝ)) * ‖h‖ ^ 2 ≤ g (pt (k + 1)) - g (pt k) := fun k hk ↦ by
      have hk_le : k ≤ N := (Finset.mem_range.mp hk).le
      have h1 := hq k (pt (k + 1))
      rw [hdiff_pt k, inner_smul_right] at h1
      have h2 := hq_bd k hk_le
      have hcs : -‖q k - p - ((k : ℝ) / (N : ℝ)) • A h‖ * ‖h‖ ≤
          ⟪q k - p - ((k : ℝ) / (N : ℝ)) • A h, h⟫_ℝ := by
        have := real_inner_le_norm (-(q k - p - ((k : ℝ) / (N : ℝ)) • A h)) h
        rw [inner_neg_left, norm_neg] at this; linarith
      rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hcs
      rw [real_inner_comm h (A h)] at hcs
      have h3 : (1 / (N : ℝ)) * (-(ε * ‖h‖ * ‖h‖)) ≤
          (1 / (N : ℝ)) * (⟪q k, h⟫_ℝ - ⟪p, h⟫_ℝ - ((k : ℝ) / (N : ℝ)) * ⟪h, A h⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg h]) (by positivity)
      have heq1 : (1 / (N : ℝ)) * (((k : ℝ) / (N : ℝ)) * ⟪h, A h⟫_ℝ) =
          ((k : ℝ) / (N : ℝ) ^ 2) * ⟪h, A h⟫_ℝ := by ring
      have heq2 : (1 / (N : ℝ)) * (-(ε * ‖h‖ * ‖h‖)) = -(ε / (N : ℝ)) * ‖h‖ ^ 2 := by ring
      linarith
    have hhi_k : ∀ k ∈ Finset.range N,
        g (pt (k + 1)) - g (pt k) ≤
          ((1 : ℝ) / (N : ℝ)) * ⟪p, h⟫_ℝ + (((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) * ⟪h, A h⟫_ℝ +
            (ε / (N : ℝ)) * ‖h‖ ^ 2 := fun k hk ↦ by
      have hk_le : k + 1 ≤ N := Finset.mem_range.mp hk
      have h1 := hq (k + 1) (pt k)
      have hrev : pt k - pt (k + 1) = -(((1 : ℝ) / (N : ℝ)) • h) := by
        rw [← hdiff_pt k, neg_sub]
      rw [hrev, inner_neg_right, inner_smul_right] at h1
      have h2 := hq_bd (k + 1) hk_le
      have hcs : ⟪q (k + 1) - p - (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • A h, h⟫_ℝ ≤
          ‖q (k + 1) - p - (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • A h‖ * ‖h‖ :=
        real_inner_le_norm _ _
      rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hcs
      rw [real_inner_comm h (A h)] at hcs
      have h3 : (1 / (N : ℝ)) * (⟪q (k + 1), h⟫_ℝ - ⟪p, h⟫_ℝ -
            (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * ⟪h, A h⟫_ℝ) ≤
          (1 / (N : ℝ)) * (ε * ‖h‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg h]) (by positivity)
      have heq1 : (1 / (N : ℝ)) * ((((k + 1 : ℕ) : ℝ) / (N : ℝ)) * ⟪h, A h⟫_ℝ) =
          (((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) * ⟪h, A h⟫_ℝ := by ring
      have heq2 : (1 / (N : ℝ)) * (ε * ‖h‖ * ‖h‖) = (ε / (N : ℝ)) * ‖h‖ ^ 2 := by ring
      linarith
    have htele : ∑ k ∈ Finset.range N, (g (pt (k + 1)) - g (pt k)) = g (x + h) - g x := by
      rw [Finset.sum_range_sub (fun k ↦ g (pt k)) N]
      simp [pt, hN_pos.ne']
    have hsum_k : ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hnat := Finset.sum_range_id_mul_two N
      have hr : (∑ k ∈ Finset.range N, (k : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
        have := congrArg (fun m : ℕ ↦ (m : ℝ)) hnat
        push_cast at this
        cases N with
        | zero => simp
        | succ m => push_cast at this ⊢; linarith
      linarith
    have hsum_k1 : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      push_cast; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, hsum_k]; ring
    have hsum_lo := Finset.sum_le_sum hlo_k
    have hsum_hi := Finset.sum_le_sum hhi_k
    rw [htele] at hsum_lo hsum_hi
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lo hsum_hi
    rw [hsum_k] at hsum_lo
    rw [hsum_k1] at hsum_hi
    have heq_lo : (N : ℝ) * 1 / (N : ℝ) * ⟪p, h⟫_ℝ +
        (N : ℝ) * ((N : ℝ) - 1) / 2 / (N : ℝ) ^ 2 * ⟪h, A h⟫_ℝ -
        (N : ℝ) * ε / (N : ℝ) * ‖h‖ ^ 2 =
        ⟪p, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, A h⟫_ℝ - ⟪h, A h⟫_ℝ / (2 * (N : ℝ)) - ε * ‖h‖ ^ 2 := by
      field_simp [hN_pos.ne']; ring
    have heq_hi : (N : ℝ) * 1 / (N : ℝ) * ⟪p, h⟫_ℝ +
        (N : ℝ) * ((N : ℝ) + 1) / 2 / (N : ℝ) ^ 2 * ⟪h, A h⟫_ℝ +
        (N : ℝ) * ε / (N : ℝ) * ‖h‖ ^ 2 =
        ⟪p, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, A h⟫_ℝ + ⟪h, A h⟫_ℝ / (2 * (N : ℝ)) + ε * ‖h‖ ^ 2 := by
      field_simp [hN_pos.ne']; ring
    rw [heq_lo] at hsum_lo
    rw [heq_hi] at hsum_hi
    have hab1 : -|⟪h, A h⟫_ℝ| / (2 * (N : ℝ)) ≤ ⟪h, A h⟫_ℝ / (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (neg_abs_le _) (by positivity)
    have hab2 : ⟪h, A h⟫_ℝ / (2 * (N : ℝ)) ≤ |⟪h, A h⟫_ℝ| / (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun k : ℕ ↦ ε * ‖h‖ ^ 2 + |⟪h, A h⟫_ℝ| / (2 * ((k : ℝ) + 1)))
      atTop (𝓝 (ε * ‖h‖ ^ 2)) := by
    have h1 : Tendsto (fun k : ℕ ↦ |⟪h, A h⟫_ℝ| / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    simpa only [add_zero] using tendsto_const_nhds.add h1
  have hfin := ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by
    have := hstep_N (k + 1) (Nat.succ_pos k)
    push_cast at this; exact this)
  have heq : x + h = y := add_sub_cancel x y
  rwa [heq] at hfin

/-- **Alexandrov's theorem for globally Lipschitz convex functions on `MultiState n`.**
Every globally Lipschitz convex function `g : MultiState n → ℝ` admits a second-order Taylor
expansion with symmetric Hessian matrix Lebesgue-almost everywhere on `MultiState n`. -/
theorem alexandrov_convex_lipschitz_ae {g : MultiState n → ℝ} {L : ℝ≥0}
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : LipschitzWith L g) :
    ∀ᵐ x : MultiState n ∂volume, ∃ (p : MultiState n) (M : Matrix (Fin n) (Fin n) ℝ),
      M.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ y : MultiState n, dist y x < δ →
        |g y - (g x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M (y - x))| ≤
          ε * ‖y - x‖ ^ 2 := by
  let J : MultiState n → MultiState n := moreauResolvent g hg_conv hg_lip.continuous
  have hJ_lip : LipschitzWith 1 J := moreauResolvent_lipschitzWith hg_conv hg_lip.continuous
  -- Null exceptional set `E = {¬ DiffAt g} ∪ J '' ({¬ DiffAt J} ∪ {DiffAt J ∧ ¬ Injective DJ})`.
  let N_g : Set (MultiState n) := {x | ¬ DifferentiableAt ℝ g x}
  let N_J : Set (MultiState n) := {z | ¬ DifferentiableAt ℝ J z}
  let S_J : Set (MultiState n) := {z | DifferentiableAt ℝ J z ∧ ¬ Function.Injective (fderiv ℝ J z)}
  have hNg0 : volume N_g = 0 := ae_iff.mp hg_lip.ae_differentiableAt
  have hNJ0 : volume N_J = 0 := ae_iff.mp hJ_lip.ae_differentiableAt
  have hJNJ0 : volume (J '' N_J) = 0 :=
    volume_image_eq_zero_of_lipschitzOn hJ_lip.lipschitzOnWith hNJ0
  have hJSJ0 : volume (J '' S_J) = 0 := volume_image_singular_eq_zero hJ_lip
  have hbad0 : volume (N_g ∪ (J '' N_J ∪ J '' S_J)) = 0 :=
    measure_union_null hNg0 (measure_union_null hJNJ0 hJSJ0)
  have hgood_ae : ∀ᵐ x : MultiState n ∂volume, x ∉ N_g ∪ (J '' N_J ∪ J '' S_J) := by
    rw [ae_iff, show {x : MultiState n | ¬ x ∉ N_g ∪ (J '' N_J ∪ J '' S_J)} =
      N_g ∪ (J '' N_J ∪ J '' S_J) by ext x; simp only [mem_ofPred_eq, not_not]]
    exact hbad0
  filter_upwards [hgood_ae] with x hx
  simp only [mem_union, not_or, N_g, mem_ofPred_eq, not_not] at hx
  obtain ⟨hg_diff, hnot_NJ, hnot_SJ⟩ := hx
  let p : MultiState n := (InnerProductSpace.toDual ℝ (MultiState n)).symm (fderiv ℝ g x)
  have hp_sub : ∀ y : MultiState n, g x + ⟪p, y - x⟫_ℝ ≤ g y := fun y ↦ by
    have hdir : ∀ t : ℝ, 0 < t → t ≤ 1 →
        (g (x + t • (y - x)) - g x) / t ≤ g y - g x := fun t ht ht1 ↦ by
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hcv := hg_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht1) ht.le (by ring)
      simp only [smul_eq_mul] at hcv
      rw [← hcomb] at hcv
      rw [div_le_iff₀ ht]; linarith
    have hhd : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) (fderiv ℝ g x (y - x)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      exact (by simpa using hg_diff.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) •
        (y - x))).comp_hasDerivAt 0 h1
    have hlim : Tendsto (fun t : ℝ ↦ (g (x + t • (y - x)) - g x) / t)
        (𝓝[>] 0) (𝓝 (fderiv ℝ g x (y - x))) := by
      have := hhd.tendsto_slope_zero_right
      simpa [slope_def_field, div_eq_inv_mul, map_sub] using this
    have hle : fderiv ℝ g x (y - x) ≤ g y - g x :=
      le_of_tendsto hlim (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with t ht ht1
        exact hdir t ht ht1.le)
    have hdual : ⟪p, y - x⟫_ℝ = fderiv ℝ g x (y - x) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := MultiState n)
    linarith
  let z : MultiState n := x + p
  have hJz : J z = x := moreauResolvent_eq_of_subgrad hg_conv hg_lip.continuous hp_sub
  have hJ_diff : DifferentiableAt ℝ J z := by
    by_contra hnd; exact hnot_NJ ⟨z, hnd, hJz⟩
  have hJ_inj : Function.Injective (fderiv ℝ J z) := by
    by_contra hni; exact hnot_SJ ⟨z, ⟨hJ_diff, hni⟩, hJz⟩
  -- Build inverse continuous linear map `B = (DJ z)⁻¹` and `A = B - I`.
  let e : MultiState n ≃ₗ[ℝ] MultiState n :=
    LinearEquiv.ofBijective (fderiv ℝ J z).toLinearMap
      ⟨hJ_inj, LinearMap.injective_iff_surjective.mp hJ_inj⟩
  let B : MultiState n →L[ℝ] MultiState n := e.symm.toLinearMap.toContinuousLinearMap
  have hB_left : ∀ v : MultiState n, B (fderiv ℝ J z v) = v := fun v ↦ e.symm_apply_apply v
  let A : MultiState n →L[ℝ] MultiState n := B - ContinuousLinearMap.id ℝ (MultiState n)
  -- Subgradients of `L`-Lipschitz `g` are bounded by `L`.
  have hsub_bdd : ∀ (u q : MultiState n),
      (∀ y : MultiState n, g u + ⟪q, y - u⟫_ℝ ≤ g y) → ‖q‖ ≤ L := fun u q hq ↦ by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have h1 := hq (u + q)
      have h2 := hg_lip.dist_le_mul (u + q) u
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h2
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
      have h3 : g (u + q) - g u ≤ (L : ℝ) * ‖q‖ := (le_abs_self _).trans h2
      nlinarith
  -- Upper semicontinuity of `∂g` at differentiable point `x`: `q ∈ ∂g(x+h) ⇒ q → p`.
  have hsub_cont : ∀ ε > 0, ∃ δ > 0, ∀ h : MultiState n, ‖h‖ < δ →
      ∀ q : MultiState n, (∀ y : MultiState n, g (x + h) + ⟪q, y - (x + h)⟫_ℝ ≤ g y) →
        ‖q - p‖ < ε := by
    intro ε hε
    by_contra hbad
    push Not at hbad
    choose hs hhs qs hqs_sub hqs_far using fun k : ℕ ↦ hbad (1 / ((k : ℝ) + 1)) (by positivity)
    have hhs_zero : Tendsto hs atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hhs k).le)
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hqs_mem : ∀ k, qs k ∈ closedBall (0 : MultiState n) L := fun k ↦ by
      rw [mem_closedBall, dist_zero_right]; exact hsub_bdd _ _ (hqs_sub k)
    obtain ⟨q_lim, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall _ _).tendsto_subseq hqs_mem
    have hq_lim_sub : ∀ y : MultiState n, g x + ⟪q_lim, y - x⟫_ℝ ≤ g y := fun y ↦ by
      have hx_t : Tendsto (fun k ↦ x + hs (φ k)) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add (hhs_zero.comp hφ_mono.tendsto_atTop)
      have hlhs : Tendsto (fun k ↦ g (x + hs (φ k)) + ⟪qs (φ k), y - (x + hs (φ k))⟫_ℝ)
          atTop (𝓝 (g x + ⟪q_lim, y - x⟫_ℝ)) :=
        (hg_lip.continuous.continuousAt.tendsto.comp hx_t).add
          (hφ_tend.inner (tendsto_const_nhds.sub hx_t))
      exact le_of_tendsto hlhs (Eventually.of_forall fun k ↦ hqs_sub (φ k) y)
    -- Uniqueness of subgradient at differentiable point `x`: `q_lim = p`.
    have hq_eq : q_lim = p := by
      by_contra hne
      have hd_pos : 0 < ‖q_lim - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hhd : HasDerivAt (fun t : ℝ ↦ g (x + t • (q_lim - p)))
          (fderiv ℝ g x (q_lim - p)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (q_lim - p)) (q_lim - p) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q_lim - p)).const_add x
        exact (by simpa using hg_diff.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x)
          (x + (0 : ℝ) • (q_lim - p))).comp_hasDerivAt 0 h1
      have hlim : Tendsto (fun t : ℝ ↦ (g (x + t • (q_lim - p)) - g x) / t)
          (𝓝[>] 0) (𝓝 (fderiv ℝ g x (q_lim - p))) := by
        simpa [slope_def_field, div_eq_inv_mul, map_sub] using hhd.tendsto_slope_zero_right
      have hge : ⟪q_lim, q_lim - p⟫_ℝ ≤ fderiv ℝ g x (q_lim - p) :=
        ge_of_tendsto hlim (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have h1 := hq_lim_sub (x + t • (q_lim - p))
          rw [add_sub_cancel_left, inner_smul_right] at h1
          rw [le_div_iff₀ ht]; linarith)
      have hdual : fderiv ℝ g x (q_lim - p) = ⟪p, q_lim - p⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := MultiState n)).symm
      rw [hdual] at hge
      have : ⟪q_lim - p, q_lim - p⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [sq_pos_of_pos hd_pos]
    have hfar_lim : ε ≤ ‖q_lim - p‖ :=
      ge_of_tendsto ((hφ_tend.sub tendsto_const_nhds).norm) (Eventually.of_forall fun k ↦
        hqs_far (φ k))
    rw [hq_eq, sub_self, norm_zero] at hfar_lim
    linarith
  -- Deduce `q - p - A h = o(‖h‖)` from differentiability of `J` at `z`.
  have hgrad_diff : ∀ ε > 0, ∃ δ > 0, ∀ h : MultiState n, ‖h‖ < δ →
      ∀ q : MultiState n, (∀ y : MultiState n, g (x + h) + ⟪q, y - (x + h)⟫_ℝ ≤ g y) →
        ‖q - p - A h‖ ≤ ε * ‖h‖ := by
    intro ε hε
    let MB : ℝ := ‖B‖ + 1
    have hMB : 0 < MB := by positivity
    let η : ℝ := min (1 / (2 * MB)) (ε / (4 * MB ^ 2))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hf := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hJ_diff.hasFDerivAt).bound hη_pos
    obtain ⟨δ₁, hδ₁, hJ_bd⟩ := Metric.eventually_nhds_iff.mp hf
    obtain ⟨δ₂, hδ₂, hq_bd⟩ := hsub_cont (δ₁ / 2) (half_pos hδ₁)
    refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun h hh q hq ↦ ?_⟩
    have hh1 : ‖h‖ < δ₁ / 2 := hh.trans_le (min_le_left _ _)
    have hqp : ‖q - p‖ < δ₁ / 2 := hq_bd h (hh.trans_le (min_le_right _ _)) q hq
    let Δw : MultiState n := h + (q - p)
    have hΔw_lt : dist Δw 0 < δ₁ := by
      rw [dist_zero_right]
      exact (norm_add_le h (q - p)).trans_lt (by linarith)
    have hJΔ := hJ_bd hΔw_lt
    have hJw : J (z + Δw) = x + h := by
      have heq : z + Δw = (x + h) + q := by dsimp only [z, Δw]; abel
      rw [heq]; exact moreauResolvent_eq_of_subgrad hg_conv hg_lip.continuous hq
    rw [hJw, hJz, add_sub_cancel_left] at hJΔ
    have hBΔ : ‖B h - Δw‖ ≤ MB * η * ‖Δw‖ := by
      have hrew : B h - Δw = B (h - fderiv ℝ J z Δw) := by
        rw [map_sub, hB_left]
      rw [hrew]
      calc ‖B (h - fderiv ℝ J z Δw)‖
          ≤ ‖B‖ * ‖h - fderiv ℝ J z Δw‖ := B.le_opNorm _
        _ ≤ MB * (η * ‖Δw‖) :=
            mul_le_mul (by linarith) hJΔ (norm_nonneg _) hMB.le
        _ = MB * η * ‖Δw‖ := by ring
    have hMBη1 : MB * η ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_left _ _ : η ≤ 1 / (2 * MB)) hMB.le
      have heq : MB * (1 / (2 * MB)) = 1 / 2 := by field_simp [hMB.ne']
      linarith
    have hMBη2 : MB * η ≤ ε / (4 * MB) := by
      have := mul_le_mul_of_nonneg_left (min_le_right _ _ : η ≤ ε / (4 * MB ^ 2)) hMB.le
      have heq : MB * (ε / (4 * MB ^ 2)) = ε / (4 * MB) := by field_simp [hMB.ne']
      linarith
    have hΔw_le : ‖Δw‖ ≤ 2 * MB * ‖h‖ := by
      have h1 : ‖Δw‖ ≤ ‖B h‖ + ‖B h - Δw‖ := by
        have := norm_add_le (B h) (Δw - B h)
        rw [norm_sub_rev] at this
        simpa [add_sub_cancel] using this
      have h2 : ‖B h - Δw‖ ≤ (1 / 2) * ‖Δw‖ :=
        hBΔ.trans (mul_le_mul_of_nonneg_right hMBη1 (norm_nonneg _))
      have h4 : ‖B h‖ ≤ MB * ‖h‖ :=
        (B.le_opNorm h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
      linarith
    have hrew : ‖q - p - A h‖ = ‖B h - Δw‖ := by
      rw [norm_sub_rev]; congr 1; dsimp only [Δw, A]
      simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
    rw [hrew]
    calc ‖B h - Δw‖ ≤ MB * η * ‖Δw‖ := hBΔ
      _ ≤ (ε / (4 * MB)) * ‖Δw‖ := mul_le_mul_of_nonneg_right hMBη2 (norm_nonneg _)
      _ ≤ (ε / (4 * MB)) * (2 * MB * ‖h‖) := mul_le_mul_of_nonneg_left hΔw_le (by positivity)
      _ = (ε / 2) * ‖h‖ := by field_simp [hMB.ne']; ring
      _ ≤ ε * ‖h‖ := by nlinarith [norm_nonneg h]
  exact ⟨p, convex_taylor_two_of_subgrad_deriv hg_conv hg_lip.continuous hgrad_diff⟩

/-- **Alexandrov's theorem for semiconvex functions on open balls in `MultiState n`**
(`[crandallishii1992]`, Theorem A.2; `[evans2010]`, Theorem 6.4).
Every continuous `C`-semiconvex function `φ : MultiState n → ℝ` on `ball x₀ R` (`R > 0`) is twice
differentiable (has a second-order Taylor expansion with symmetric Hessian matrix) Lebesgue-almost
everywhere on `ball x₀ (R / 2)`.
Proved cleanly via the global Lipschitz convex extension of `g(x) = φ(x) + (C/2)‖x‖²` from
`closedBall x₀ (3 R / 4)` and `alexandrov_convex_lipschitz_ae`. -/
theorem alexandrov_twice_diff_ae {C R : ℝ} (hR : 0 < R)
    {φ : MultiState n → ℝ} {x₀ : MultiState n}
    (hφ_sc : IsSemiconvexOn C (ball x₀ R) φ)
    (hφ_cont : ContinuousOn φ (ball x₀ R)) :
    ∀ᵐ x : MultiState n ∂volume, x ∈ ball x₀ (R / 2) →
      ∃ (p : MultiState n) (M : Matrix (Fin n) (Fin n) ℝ),
        M.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ y : MultiState n, dist y x < δ →
          |φ y - (φ x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M (y - x))| ≤
            ε * ‖y - x‖ ^ 2 := by
  let g : MultiState n → ℝ := fun x ↦ φ x + (C / 2) * ‖x‖ ^ 2
  have hg_cont : ContinuousOn g (ball x₀ R) :=
    hφ_cont.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  let B_in : Set (MultiState n) := closedBall x₀ (R / 2)
  have hB_in_sub : B_in ⊆ ball x₀ R := closedBall_subset_ball (by linarith)
  have hM_sub : ∃ M : ℝ, ∀ y ∈ closedBall x₀ (3 * R / 4), |g y| ≤ M := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ (3 * R / 4)).image_of_continuousOn
      (hg_cont.mono (closedBall_subset_ball (by linarith)))).isBounded.subset_closedBall 0
    exact ⟨max M 0, fun y hy ↦ by
      have hm := hM ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
      exact hm.trans (le_max_left M 0)⟩
  obtain ⟨M₁, hM₁⟩ := hM_sub
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ x₀ (mem_closedBall_self (by positivity)))
  -- Uniform subgradient bound on `B_in = closedBall x₀ (R / 2)` from `closedBall x₀ (3R/4)`.
  let L₁ : ℝ := 8 * M₁ / R
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hsub_ex : ∀ x ∈ B_in, ∃ q : MultiState n,
      ‖q‖ ≤ L₁ ∧ ∀ y ∈ ball x₀ R, g x + ⟪q, y - x⟫_ℝ ≤ g y := fun x hx ↦ by
    obtain ⟨q, hq⟩ := exists_subgradient_of_convexOn_open isOpen_ball (convex_ball x₀ R)
      hφ_sc hg_cont (hB_in_sub hx)
    refine ⟨q, ?_, hq⟩
    by_cases hq0 : q = 0
    · simp [hq0, hL₁_nn]
    · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      let y : MultiState n := x + (R / (4 * ‖q‖)) • q
      have hy_cb : y ∈ closedBall x₀ (3 * R / 4) := by
        rw [mem_closedBall, dist_eq_norm]
        have hrew : y - x₀ = (x - x₀) + (R / (4 * ‖q‖)) • q := by dsimp [y]; abel
        rw [hrew]
        have hx1 : ‖x - x₀‖ ≤ R / 2 := by simpa [B_in, mem_closedBall, dist_eq_norm] using hx
        have h2 : ‖(R / (4 * ‖q‖)) • q‖ = R / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hq_pos.ne']
        calc ‖(x - x₀) + (R / (4 * ‖q‖)) • q‖ ≤ ‖x - x₀‖ + ‖(R / (4 * ‖q‖)) • q‖ := norm_add_le _ _
          _ ≤ R / 2 + R / 4 := by linarith
          _ = 3 * R / 4 := by ring
      have h1 := hq y (closedBall_subset_ball (by linarith) hy_cb)
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hgx := (abs_le.mp (hM₁ x (closedBall_subset_closedBall (by linarith) hx))).1
      have hgy := (abs_le.mp (hM₁ y hy_cb)).2
      have h2 : (R / 4) * ‖q‖ ≤ 2 * M₁ := by
        have heq : R / (4 * ‖q‖) * ‖q‖ ^ 2 = (R / 4) * ‖q‖ := by field_simp [hq_pos.ne']
        have hgx' : -M₁ ≤ g x := hgx
        have hgy' : g y ≤ M₁ := hgy
        dsimp only [g] at hgx' hgy'
        linarith
      dsimp only [L₁]
      rw [le_div_iff₀ hR]
      linarith
  -- Global convex `L₁`-Lipschitz extension of `g` from `B_in`.
  let fam : Set (MultiState n × MultiState n) :=
    {p | p.1 ∈ B_in ∧ ‖p.2‖ ≤ L₁ ∧ ∀ y ∈ B_in, g p.1 + ⟪p.2, y - p.1⟫_ℝ ≤ g y}
  have hfam_ne : fam.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := hsub_ex x₀ (mem_closedBall_self (by positivity))
    exact ⟨(x₀, q), mem_closedBall_self (by positivity), hq1, fun y hy ↦ hq2 y (hB_in_sub hy)⟩
  let G : MultiState n → ℝ := fun y ↦ sSup ((fun p : MultiState n × MultiState n ↦
    g p.1 + ⟪p.2, y - p.1⟫_ℝ) '' fam)
  have hG_bdd : ∀ y : MultiState n, BddAbove ((fun p : MultiState n × MultiState n ↦
      g p.1 + ⟪p.2, y - p.1⟫_ℝ) '' fam) := fun y ↦ by
    refine ⟨M₁ + L₁ * (‖y - x₀‖ + R / 2), ?_⟩
    rintro _ ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂, _⟩, rfl⟩
    have hg1 := (abs_le.mp (hM₁ p₁ (closedBall_subset_closedBall (by linarith) hp₁))).2
    have hcs : ⟪p₂, y - p₁⟫_ℝ ≤ ‖p₂‖ * ‖y - p₁‖ := real_inner_le_norm _ _
    have hdist : ‖y - p₁‖ ≤ ‖y - x₀‖ + R / 2 := by
      have h1 : ‖p₁ - x₀‖ ≤ R / 2 := by simpa [B_in, mem_closedBall, dist_eq_norm] using hp₁
      have hrew : y - p₁ = (y - x₀) - (p₁ - x₀) := by abel
      rw [hrew]
      exact (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg p₂, norm_nonneg (y - p₁)]
  have hG_eq : ∀ y ∈ B_in, G y = g y := fun y hy ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hfam_ne.image _) ?_
      rintro _ ⟨⟨p₁, p₂⟩, ⟨_, _, hsub⟩, rfl⟩
      exact hsub y hy
    · obtain ⟨q, hq1, hq2⟩ := hsub_ex y hy
      have hmem : (y, q) ∈ fam := ⟨hy, hq1, fun z hz ↦ hq2 z (hB_in_sub hz)⟩
      have hcs := le_csSup (hG_bdd y) ⟨(y, q), hmem, rfl⟩
      simpa using hcs
  have hG_conv : ConvexOn ℝ univ G := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    refine csSup_le (hfam_ne.image _) ?_
    rintro _ ⟨⟨p₁, p₂⟩, hp, rfl⟩
    have h1 := le_csSup (hG_bdd y₁) ⟨(p₁, p₂), hp, rfl⟩
    have h2 := le_csSup (hG_bdd y₂) ⟨(p₁, p₂), hp, rfl⟩
    have hlin : g p₁ + ⟪p₂, (a • y₁ + b • y₂) - p₁⟫_ℝ =
        a * (g p₁ + ⟪p₂, y₁ - p₁⟫_ℝ) + b * (g p₁ + ⟪p₂, y₂ - p₁⟫_ℝ) := by
      have hp1_eq : p₁ = a • p₁ + b • p₁ := by rw [← add_smul, hab, one_smul]
      have : (a • y₁ + b • y₂) - p₁ = a • (y₁ - p₁) + b • (y₂ - p₁) := by
        calc (a • y₁ + b • y₂) - p₁
            = (a • y₁ + b • y₂) - (a • p₁ + b • p₁) := by rw [← hp1_eq]
          _ = a • (y₁ - p₁) + b • (y₂ - p₁) := by rw [smul_sub, smul_sub]; abel
      rw [this, inner_add_right, inner_smul_right, inner_smul_right]
      have : a * g p₁ + b * g p₁ = g p₁ := by rw [← add_mul, hab, one_mul]
      linarith
    dsimp only
    rw [hlin]
    simp only [smul_eq_mul]
    nlinarith
  have hG_lip : LipschitzWith (Real.toNNReal L₁) G := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL₁_nn]
    have hsub : ∀ u v : MultiState n, G u - G v ≤ L₁ * ‖u - v‖ := fun u v ↦ by
      have : G u ≤ G v + L₁ * ‖u - v‖ := by
        refine csSup_le (hfam_ne.image _) ?_
        rintro _ ⟨⟨p₁, p₂⟩, hp, rfl⟩
        have h1 := le_csSup (hG_bdd v) ⟨(p₁, p₂), hp, rfl⟩
        have hcs : ⟪p₂, u - v⟫_ℝ ≤ L₁ * ‖u - v‖ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp.2.1 (norm_nonneg _))
        have hsp : ⟪p₂, u - p₁⟫_ℝ = ⟪p₂, v - p₁⟫_ℝ + ⟪p₂, u - v⟫_ℝ := by
          rw [← inner_add_right]; congr 1; abel
        linarith
      linarith
    rw [abs_le]
    exact ⟨by have := hsub y₂ y₁; rw [norm_sub_rev] at this; linarith, hsub y₁ y₂⟩
  -- Apply `alexandrov_convex_lipschitz_ae` to `G` and subtract `(C / 2) * ‖·‖²`!
  filter_upwards [alexandrov_convex_lipschitz_ae hG_conv hG_lip] with x hx hx_ball
  obtain ⟨q, A, hA_symm, hA_exp⟩ := hx
  let M : Matrix (Fin n) (Fin n) ℝ := A - C • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM_symm : M.IsSymm := hA_symm.sub (Matrix.isSymm_one.smul C)
  have hM_quad : ∀ v : MultiState n, matQuad M v = matQuad A v - C * ‖v‖ ^ 2 := fun v ↦ by
    have h1 : matQuad (1 : Matrix (Fin n) (Fin n) ℝ) v = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [matQuad, Matrix.one_apply, sq]
    simp only [matQuad, M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
    calc ∑ r : Fin n, ∑ c : Fin n, (A r c - C * (1 : Matrix (Fin n) (Fin n) ℝ) r c) * v c * v r
        = (∑ r : Fin n, ∑ c : Fin n, A r c * v c * v r) -
          C * (∑ r : Fin n, ∑ c : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) r c * v c * v r) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      _ = matQuad A v - C * ‖v‖ ^ 2 := by rw [h1]; rfl
  refine ⟨q - C • x, M, hM_symm, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := hA_exp ε hε
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx_ball
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  have hy_in : y ∈ B_in := ball_subset_closedBall (hδ₂_sub (hy.trans_le (min_le_right _ _)))
  have hx_in : x ∈ B_in := ball_subset_closedBall hx_ball
  have hb := h1 y (hy.trans_le (min_le_left _ _))
  rw [hG_eq y hy_in, hG_eq x hx_in] at hb
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have : y = x + (y - x) := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hM_quad]
  have heq : φ y - (φ x + (⟪q, y - x⟫_ℝ - C * ⟪x, y - x⟫_ℝ) +
      (1 / 2 : ℝ) * (matQuad A (y - x) - C * ‖y - x‖ ^ 2)) =
      g y - (g x + ⟪q, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad A (y - x)) := by
    dsimp only [g]; rw [hnorm]; ring
  rw [heq]
  exact hb

end MoreauAndAlexandrov

end OptimizationDynamics.OptimalControl.Stochastic
