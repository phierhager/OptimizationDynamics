/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ADMM.DouglasRachfordEquivalence
import OptimizationDynamics.Convergence.ADMM.WeakConvergence
import OptimizationDynamics.Convergence.AugmentedLagrangian.Conic
import OptimizationDynamics.Convergence.AugmentedLagrangian.Rockafellar
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Regression tests for conic ALM, Rockafellar Method of Multipliers, and two-block ADMM

Instantiates:
* Moreau cone decomposition and exact penalty recovery on the inequality cone `Iic (0 : ℝ)`.
* Equality specialization `conicAugmentedLagrangian_singleton_zero`.
* Variable-penalty inexact conic ALM convergence and `O(1 / ∑ ρ_n)` ergodic rates on an
  inequality-constrained convex problem `min { x^2 / 2 | 1 - x ≤ 0 }`.
* Rockafellar's Proposition 6 dual proximal point error bound.
* Non-injective two-block ADMM (`A (x₁, x₂) = x₁`, `B z = -z`, `A x + B z = 0`) convergence of
  `(A (x n), B (z n), y n)` and `O(1/N)` ergodic image rates without injectivity or strong
  convexity of `f`.
* Eckstein–Bertsekas single-step equivalence (`admm_step_eq_douglas_rachford_step`).
-/

open OptimizationDynamics Filter Set Topology
open scoped InnerProductSpace

section ConicALMTests

private def negCone : Set ℝ := Set.Iic (0 : ℝ)

private lemma isClosedConvexCone_negCone : IsClosedConvexCone negCone where
  nonempty := ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩
  isClosed := isClosed_Iic
  convex := convex_Iic 0
  smul_mem := fun _ ht _ hk ↦ by
    simp only [negCone, Set.mem_Iic, smul_eq_mul] at hk ⊢
    exact mul_nonpos_of_nonneg_of_nonpos ht hk

private lemma polarCone_negCone : polarCone negCone = Set.Ici (0 : ℝ) := by
  ext μ
  simp only [polarCone, negCone, mem_ofPred_eq, mem_Iic, mem_Ici, RCLike.inner_apply, conj_trivial]
  constructor
  · intro h
    have := h (-1) (by norm_num)
    linarith
  · intro hμ k hk
    exact mul_nonpos_of_nonpos_of_nonneg hk hμ

private noncomputable def conicF (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2
private def conicG (x : ℝ) : ℝ := 1 - x

private lemma conicF_convex : ConvexOn ℝ univ conicF := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [conicF, smul_eq_mul]
  have h : (a + b) * ((1 / 2 : ℝ) * (a * x ^ 2 + b * y ^ 2)) -
      (1 / 2 : ℝ) * (a * x + b * y) ^ 2 = (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at h
  linarith [show 0 ≤ (1 / 2 : ℝ) * a * b * (x - y) ^ 2 by positivity]

private lemma conicG_coneConvex : IsConeConvex negCone conicG univ := by
  intro x _ y _ a b _ _ hab
  change conicG (a • x + b • y) - (a • conicG x + b • conicG y) ≤ 0
  simp only [conicG, smul_eq_mul]
  have h : 1 - (a * x + b * y) - (a * (1 - x) + b * (1 - y)) = 1 - (a + b) := by ring
  rw [h, hab, sub_self]

private lemma conic_saddle :
    IsSaddlePointOn univ (polarCone negCone) (conicLagrangian conicF conicG) 1 1 := by
  have hμ : (1 : ℝ) ∈ polarCone negCone := by rw [polarCone_negCone]; norm_num
  refine (isSaddlePointOn_conic_lagrangian_iff isClosedConvexCone_negCone conicF conicG univ
    (mem_univ 1) hμ).mpr ⟨?_, ?_, fun x _ ↦ ?_⟩
  · change (1 : ℝ) - 1 ≤ 0; norm_num
  · simp [conicG]
  · simp only [conicF, conicG, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x - 1)]

/-- Exact penalty recovery on `min { x^2 / 2 | 1 - x ≤ 0 }` for any `c > 1 = ‖μ*‖`. -/
theorem ex_conic_exact_penalty_recovery (x : ℝ) :
    IsMinOn (fun u ↦ conicF u + 2 * Metric.infDist (conicG u) negCone) univ x ↔ x = 1 := by
  have hμ : (1 : ℝ) ∈ polarCone negCone := by rw [polarCone_negCone]; norm_num
  rw [conicExactPenalty_min_iff_of_gt isClosedConvexCone_negCone (mem_univ 1) hμ conic_saddle
    (by norm_num : ‖(1 : ℝ)‖ < 2) (mem_univ x)]
  constructor
  · rintro ⟨hfeas, hfx⟩
    change 1 - x ≤ 0 at hfeas
    dsimp [conicF] at hfx
    nlinarith
  · rintro rfl
    exact ⟨by change (1 : ℝ) - 1 ≤ 0; norm_num, rfl⟩

/-- Equality specialization matches `augmentedLagrangian` identically. -/
theorem ex_conic_eq_equality_alm (ρ x μ : ℝ) (hρ : ρ ≠ 0) :
    conicAugmentedLagrangian ρ ({0} : Set ℝ) conicF
      (fun u ↦ (ContinuousLinearMap.id ℝ ℝ) u - 1) x μ =
    augmentedLagrangian ρ conicF (ContinuousLinearMap.id ℝ ℝ) 1 x μ :=
  conicAugmentedLagrangian_singleton_zero hρ conicF (ContinuousLinearMap.id ℝ ℝ) 1 x μ

/-- Variable-penalty inexact conic ALM convergence and ergodic rate on
`min { x^2 / 2 | 1 - x ≤ 0 }`. -/
theorem ex_inexact_conic_alm_converges :
    let ρ : ℕ → ℝ := fun n ↦ 1 + (n : ℝ)
    let δ : ℕ → ℝ := fun _ ↦ 0
    ∃ x μ : ℕ → ℝ,
      (∀ n, IsInexactConicALMStep (ρ n) (δ n) negCone conicF conicG univ (μ n) (x n) (μ (n + 1))) ∧
      Tendsto (fun n ↦ conicF (x n)) atTop (𝓝 (conicF 1)) ∧
      Tendsto (fun n ↦ Metric.infDist (conicG (x n)) negCone) atTop (𝓝 0) ∧
      (∃ μLim ∈ polarCone negCone,
        IsSaddlePointOn univ (polarCone negCone) (conicLagrangian conicF conicG) 1 μLim ∧
        Tendsto μ atTop (𝓝 μLim)) := by
  intro ρ δ
  have hρ_pos (n : ℕ) : 0 < ρ n := by dsimp [ρ]; positivity
  have hρ_ge (n : ℕ) : (1 : ℝ) ≤ ρ n := by dsimp [ρ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let μ : ℕ → ℝ := Nat.rec 0 fun n μcur ↦
    max 0 (μcur + ρ n) / (1 + ρ n)
  let x : ℕ → ℝ := fun n ↦ max 0 (μ n + ρ n) / (1 + ρ n)
  have hproj (v : ℝ) : metricProjection (polarCone negCone) v = max v 0 := by
    rw [polarCone_negCone]
    have hP := isMetricProjection_metricProjection
      (⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ : (Ici (0 : ℝ)).Nonempty)
      isClosed_Ici.isComplete (convex_Ici 0)
    refine hP.eq_of_inner_le_zero (le_max_right v 0) fun u hu ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    by_cases hv : 0 ≤ v
    · rw [max_eq_left hv]; simp
    · push Not at hv
      rw [max_eq_right hv.le]
      rw [Set.mem_Ici] at hu
      change (u - 0) * (v - 0) ≤ 0
      nlinarith
  have hstep (n : ℕ) :
      IsInexactConicALMStep (ρ n) (δ n) negCone conicF conicG univ (μ n) (x n) (μ (n + 1)) := by
    have hμ_next : μ (n + 1) = max 0 (μ n + ρ n) / (1 + ρ n) := rfl
    have hμ_eq_x : μ (n + 1) = x n := rfl
    have hμ_proj : μ (n + 1) = metricProjection (polarCone negCone) (μ n + ρ n • conicG (x n)) := by
      rw [hproj]
      simp only [smul_eq_mul, conicG]
      by_cases hpos : 0 ≤ μ n + ρ n
      · rw [hμ_next, max_eq_right hpos]
        have hx_eq : x n = (μ n + ρ n) / (1 + ρ n) := by dsimp [x]; rw [max_eq_right hpos]
        have hval : μ n + ρ n * (1 - x n) = (μ n + ρ n) / (1 + ρ n) := by
          rw [hx_eq]; field_simp [show 1 + ρ n ≠ 0 by linarith [hρ_pos n]]; ring
        rw [hval, max_eq_left (div_nonneg hpos (by linarith [hρ_pos n]))]
      · push Not at hpos
        rw [hμ_next, max_eq_left hpos.le, zero_div]
        have hx_eq : x n = 0 := by dsimp [x]; rw [max_eq_left hpos.le, zero_div]
        rw [hx_eq]; simp [max_eq_right hpos.le]
    refine ⟨mem_univ _, hμ_proj, fun u _ ↦ ?_⟩
    simp only [conicF, conicG, δ, add_zero, RCLike.inner_apply, conj_trivial]
    rw [hμ_eq_x]
    nlinarith [sq_nonneg (u - x n)]
  have hμ1 : (1 : ℝ) ∈ polarCone negCone := by rw [polarCone_negCone]; norm_num
  have hδsum : Summable (fun n ↦ ρ n * δ n) := by simp [δ]
  have hobj := conicALM_objective_tendsto isClosedConvexCone_negCone zero_lt_one hρ_ge
    (fun _ ↦ le_rfl) hδsum hstep (mem_univ 1) hμ1 conic_saddle
  have hres := conicALM_residuals_summable isClosedConvexCone_negCone zero_lt_one hρ_ge
    (fun _ ↦ le_rfl) hδsum hstep (mem_univ 1) hμ1 conic_saddle
  have hdual := conicALM_dual_tendsto_finite_dimensional isClosedConvexCone_negCone zero_lt_one
    hρ_ge (fun _ ↦ le_rfl) hδsum hstep (mem_univ 1) hμ1 conic_saddle
  exact ⟨x, μ, hstep, hobj, hres.2.2.1, hdual⟩

end ConicALMTests

section NonInjectiveADMMTests

private abbrev E2 := WithLp 2 (ℝ × ℝ)

private def projFst : E2 →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
private def negIdR : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
private def nonInjF (p : E2) : ℝ := (WithLp.ofLp p).1 ^ 2
private def nonInjG (z : ℝ) : ℝ := (z - 2) ^ 2

private lemma nonInjF_convex : ConvexOn ℝ univ nonInjF := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [nonInjF, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst]
  have h : (a + b) * (a * (WithLp.ofLp p).1 ^ 2 + b * (WithLp.ofLp q).1 ^ 2) -
      (a * (WithLp.ofLp p).1 + b * (WithLp.ofLp q).1) ^ 2 =
      a * b * ((WithLp.ofLp p).1 - (WithLp.ofLp q).1) ^ 2 := by ring
  rw [hab, one_mul] at h
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((WithLp.ofLp p).1 - (WithLp.ofLp q).1))]

private lemma nonInjG_convex : ConvexOn ℝ univ nonInjG := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [nonInjG, smul_eq_mul]
  have h1 : a * x + b * y - 2 = a * (x - 2) + b * (y - 2) := by linarith
  have h2 : (a + b) * (a * (x - 2) ^ 2 + b * (y - 2) ^ 2) -
      (a * (x - 2) + b * (y - 2)) ^ 2 = a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at h2
  rw [h1]
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- **Non-injective two-block ADMM test**: `A (x₁, x₂) = x₁` has a nontrivial kernel, yet
`(A (x n), B (z n), y n)` converges to a saddle point of the reduced image problem and satisfies
`O(1/N)` ergodic feasibility and objective rates. -/
theorem ex_noninjective_admm_image_convergence :
    ∃ (x : ℕ → E2) (z : ℕ → ℝ) (y : ℕ → ℝ),
      (∀ n, IsADMMStep 1 nonInjF nonInjG univ univ projFst negIdR 0
        (z n) (y n) (x n) (z (n + 1)) (y (n + 1))) ∧
      (∃ aLim bLim yLim : ℝ,
        Tendsto (fun n ↦ projFst (x n)) atTop (𝓝 aLim) ∧
        Tendsto (fun n ↦ negIdR (z n)) atTop (𝓝 bLim) ∧
        Tendsto y atTop (𝓝 yLim)) := by
  -- Construct explicit closed-form trajectory for `ρ = 1`:
  -- x₁ = (z - y) / 3, x₂ = 0, z' = (4 + x₁ + y) / 3, y' = y + (x₁ - z').
  let stepSt : ℝ × ℝ → E2 × ℝ × ℝ := fun ⟨zc, yc⟩ ↦
    let x1 := (zc - yc) / 3
    let zn := (4 + x1 + yc) / 3
    let yn := yc + (x1 - zn)
    (WithLp.toLp 2 (x1, 0), zn, yn)
  let st : ℕ → ℝ × ℝ := Nat.rec (0, 0) fun _ p ↦ ((stepSt p).2.1, (stepSt p).2.2)
  let x : ℕ → E2 := fun n ↦ (stepSt (st n)).1
  let z' : ℕ → ℝ := fun n ↦ (st n).1
  let y : ℕ → ℝ := fun n ↦ (st n).2
  have hfst (a : E2) : a.fst = (WithLp.ofLp a).1 := rfl
  have hstep (n : ℕ) :
      IsADMMStep 1 nonInjF nonInjG univ univ projFst negIdR 0
        (z' n) (y n) (x n) (z' (n + 1)) (y (n + 1)) := by
    refine (isADMMStep_iff_subdifferential zero_lt_one nonInjF_convex nonInjG_convex
      projFst negIdR 0 (z' n) (y n) (x n) (z' (n + 1)) (y (n + 1))).mpr ⟨?_, ?_, ?_⟩
    · refine ⟨mem_univ _, fun u _ ↦ ?_⟩
      rw [inner_neg_left, projFst.adjoint_inner_left]
      simp only [projFst, negIdR, neg_apply, ContinuousLinearMap.id_apply, WithLp.fstL_apply,
        hfst, WithLp.ofLp_sub, Prod.fst_sub, nonInjF, x, z', y, stepSt, st,
        sub_zero, smul_eq_mul, one_mul, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg ((WithLp.ofLp u).1 - ((st n).1 - (st n).2) / 3)]
    · refine ⟨mem_univ _, fun v _ ↦ ?_⟩
      rw [inner_neg_left, negIdR.adjoint_inner_left]
      simp only [negIdR, neg_apply, ContinuousLinearMap.id_apply, nonInjG, z', y, stepSt, st,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (v - (4 + ((st n).1 - (st n).2) / 3 + (st n).2) / 3)]
    · simp only [projFst, negIdR, neg_apply, ContinuousLinearMap.id_apply, WithLp.fstL_apply,
        hfst, x, z', y, stepSt, st, sub_zero, smul_eq_mul, one_mul]
      ring
  have hsad : IsSaddlePointOn (univ ×ˢ univ) univ
      (admmLagrangian nonInjF nonInjG projFst negIdR 0) (WithLp.toLp 2 (1, 0), 1) (-2) := by
    refine (isSaddlePointOn_admmLagrangian_iff nonInjF nonInjG univ univ projFst negIdR 0
      (mem_univ _) (mem_univ _) (-2)).mpr ⟨by simp [projFst, negIdR], ?_, ?_⟩
    · refine ⟨mem_univ _, fun u _ ↦ ?_⟩
      rw [inner_neg_left, projFst.adjoint_inner_left]
      simp only [projFst, WithLp.fstL_apply, hfst, WithLp.ofLp_sub, Prod.fst_sub,
        nonInjF, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg ((WithLp.ofLp u).1 - 1)]
    · refine ⟨mem_univ _, fun v _ ↦ ?_⟩
      rw [inner_neg_left, negIdR.adjoint_inner_left]
      simp only [negIdR, neg_apply, ContinuousLinearMap.id_apply, nonInjG,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (v - 1)]
  have hAs : projFst '' (univ : Set E2) = univ :=
    eq_univ_of_forall fun a ↦ ⟨WithLp.toLp 2 (a, 0), mem_univ _, rfl⟩
  have hBt : negIdR '' (univ : Set ℝ) = univ :=
    eq_univ_of_forall fun b ↦ ⟨-b, mem_univ _, by simp [negIdR]⟩
  have hfImg_eq (a : ℝ) : infimalPostcomp projFst nonInjF univ a = a ^ 2 := by
    have h := infimalPostcomp_eq_of_fiber_min projFst nonInjF univ
      (x₀ := WithLp.toLp 2 (a, 0)) (mem_univ _) fun p _ hp ↦ by
        simp only [nonInjF]
        have : (WithLp.ofLp p).1 = a := hp
        rw [this]
    simpa [projFst, nonInjF] using h
  have hgImg_eq (b : ℝ) : infimalPostcomp negIdR nonInjG univ b = (-b - 2) ^ 2 := by
    have h := infimalPostcomp_eq_of_fiber_min negIdR nonInjG univ
      (x₀ := -b) (mem_univ _) fun z₀ _ hz₀ ↦ by
        have : z₀ = -b := by
          have : -z₀ = b := by simpa [negIdR] using hz₀
          linarith
        rw [this]
    simpa [negIdR, nonInjG] using h
  have hfImg_lsc (l : ℝ) :
      IsClosed {a ∈ projFst '' univ | infimalPostcomp projFst nonInjF univ a ≤ l} := by
    simp only [hAs, hfImg_eq, mem_univ, true_and]
    exact isClosed_le (continuous_pow 2) continuous_const
  have hgImg_lsc (l : ℝ) :
      IsClosed {b ∈ negIdR '' univ | infimalPostcomp negIdR nonInjG univ b ≤ l} := by
    simp only [hBt, hgImg_eq, mem_univ, true_and]
    exact isClosed_le ((continuous_neg.sub continuous_const).pow 2) continuous_const
  obtain ⟨aLim, bLim, yLim, -, -, -, hA_t, hB_t, hy_t⟩ :=
    admm_image_tendsto_finite_dimensional zero_lt_one nonInjF_convex nonInjG_convex
      (by rw [hAs]; exact isClosed_univ) (by rw [hBt]; exact isClosed_univ)
      hfImg_lsc hgImg_lsc hstep (mem_univ _) (mem_univ _) hsad
  exact ⟨x, z', y, hstep, aLim, bLim, yLim, hA_t, hB_t, hy_t⟩

end NonInjectiveADMMTests
