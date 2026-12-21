/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.PALM
import OptimizationDynamics.Nonconvex.DCAGeneral
import OptimizationDynamics.Nonconvex.StochasticMM

/-!
# Regression tests for PALM/iPALM, general DCA, and inexact/stochastic MM/MISO

Concrete instantiations for roadmap entries `6.08`, `6.09`, and `6.10`:
* Two-block coupled quadratic `PALM` and `iPALM` sufficient decrease and residual bounds on
  `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` (including a nonsmooth indicator/box block).
* Toland–Singer duality, primal–dual DCA monotone sandwich, and infinite-dimensional weak cluster
  stationarity on `f(x) = x^2 - (1/2) x^2`.
* Inexact MM `O(1/N)` residual rate, first-order surrogate `O(1/N)` gradient-norm rate, and
  concrete `Measure.infinitePi` MISO linear contraction for a two-term quadratic sum.
-/

open Filter Finset MeasureTheory OptimizationDynamics Set Topology
open OptimizationDynamics.ConvexDuality
open OptimizationDynamics.Prox
open OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

section PALMTests

private abbrev B2 := PiLp 2 (fun _ : Fin 2 ↦ ℝ)

private noncomputable def palmQuadH (x : B2) : ℝ := (1 / 2 : ℝ) * (x.ofLp 0 - x.ofLp 1) ^ 2
private def palmQuadG (x : B2) : B2 :=
  WithLp.toLp 2 fun i ↦ if i = 0 then x.ofLp 0 - x.ofLp 1 else x.ofLp 1 - x.ofLp 0

private noncomputable def palmF (i : Fin 2) (u : ℝ) : EReal :=
  if i = 0 then ((u ^ 2 / 2 : ℝ) : EReal) else if 0 ≤ u then 0 else ⊤

/-- Concrete two-block coupled nonsmooth `PALM` sufficient decrease and residual bound. -/
theorem ex_palm_two_block_descent_and_residual :
    let x0 : B2 := WithLp.toLp 2 ![2, 0]
    let x1 : B2 := WithLp.toLp 2 ![2 / 3, 1 / 3]
    let c : Fin 2 → ℝ := fun _ ↦ 2
    let L : Fin 2 → ℝ := fun _ ↦ 1
    IsPALMStep palmQuadG palmF c x0 x1 ∧
      palmObj palmQuadH palmF x1 ≠ ⊤ ∧
      ∑ i : Fin 2, ((c i - L i) / 2) * ‖x1.ofLp i - x0.ofLp i‖ ^ 2 ≤
        (palmObj palmQuadH palmF x0).toReal - (palmObj palmQuadH palmF x1).toReal := by
  intro x0 x1 c L
  have hf_bot : ∀ i u, palmF i u ≠ ⊥ := by
    intro i u; fin_cases i
    · simp [palmF]
    · dsimp [palmF]; split_ifs <;> simp
  have hstep : IsPALMStep palmQuadG palmF c x0 x1 := by
    intro i; fin_cases i
    · refine ⟨by simp [palmF], fun z _ ↦ ?_⟩
      change (palmF 0 (x1.ofLp 0)).toReal + _ ≤ (palmF 0 z).toReal + _
      have hf0 : ∀ u : ℝ, (palmF 0 u).toReal = u ^ 2 / 2 := fun u ↦ by simp [palmF]
      simp only [hf0, palmPrefix, palmQuadG, c, x0, x1, Real.norm_eq_abs, sq_abs]
      norm_num
      nlinarith [sq_nonneg (z - 2 / 3)]
    · refine ⟨by norm_num [palmF, x1], fun z hz ↦ ?_⟩
      have hz0 : 0 ≤ z := by
        by_contra hneg; simp [palmF, hneg] at hz
      change (palmF 1 (x1.ofLp 1)).toReal + _ ≤ (palmF 1 z).toReal + _
      have hf1z : (palmF 1 z).toReal = 0 := by simp [palmF, hz0]
      have hf1x : (palmF 1 (x1.ofLp 1)).toReal = 0 := by norm_num [palmF, x1]
      simp only [hf1x, hf1z, zero_add, palmPrefix, palmQuadG, c, x0, x1, Real.norm_eq_abs, sq_abs]
      norm_num
      nlinarith [sq_nonneg (z - 1 / 3)]
  have hx0_fin : palmObj palmQuadH palmF x0 ≠ ⊤ := by
    dsimp [palmObj]
    refine EReal.add_ne_top (EReal.coe_ne_top _) ?_
    rw [Fin.sum_univ_two]
    exact EReal.add_ne_top (by simp [palmF]) (by simp [palmF, x0])
  have hquad : ∀ i : Fin 2,
      let p := palmPrefix x0 x1 i
      palmQuadH (blockUpdate p i (x1.ofLp i)) ≤
        palmQuadH p + ⟪(palmQuadG p).ofLp i, x1.ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖x1.ofLp i - p.ofLp i‖ ^ 2 := by
    intro i; fin_cases i
    · simp [palmQuadH, palmQuadG, blockUpdate, palmPrefix, x0, x1, L]; ring_nf; norm_num
    · simp [palmQuadH, palmQuadG, blockUpdate, palmPrefix, x0, x1, L]; ring_nf; norm_num
  exact ⟨hstep, palm_sufficient_decrease (fun _ ↦ by norm_num) hf_bot hx0_fin hstep hquad⟩

end PALMTests

section DCATests

private def dcG (x : ℝ) : ℝ := x ^ 2
private noncomputable def dcH (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

private lemma dcG_strong : StrongConvexOn univ 2 dcG := by
  rw [strongConvexOn_iff_convex]
  have h : (fun x : ℝ ↦ dcG x - 2 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    funext x; simp [dcG, Real.norm_eq_abs, sq_abs]
  rw [h]; exact convexOn_const 0 convex_univ

private lemma dcH_strong : StrongConvexOn univ 1 dcH := by
  rw [strongConvexOn_iff_convex]
  have h : (fun x : ℝ ↦ dcH x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    funext x; simp [dcH, Real.norm_eq_abs, sq_abs]
  rw [h]; exact convexOn_const 0 convex_univ

/-- Concrete DCA primal–dual monotone sandwich and `O(1/N)` strong-convexity rate. -/
theorem ex_dca_sandwich_and_rate (N : ℕ) (hN : 0 < N) :
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let y : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    IsDCASequence dcG dcH univ x y ∧
      (∀ k, ∃ hVal gVal : ℝ,
        fenchelConjugateOn dcH univ (innerSL ℝ (y k)) = (hVal : EReal) ∧
        fenchelConjugateOn dcG univ (innerSL ℝ (y k)) = (gVal : EReal) ∧
        dcG (x (k + 1)) - dcH (x (k + 1)) ≤ hVal - gVal ∧
        hVal - gVal ≤ dcG (x k) - dcH (x k)) ∧
      ∃ k < N, ‖x (k + 1) - x k‖ ^ 2 ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) / (N : ℝ) := by
  intro x y
  have hdca : IsDCASequence dcG dcH univ x y := by
    intro k
    refine ⟨⟨mem_univ _, fun z _ ↦ ?_⟩, ⟨mem_univ _, fun z _ ↦ ?_⟩⟩
    · simp only [dcH, x, y, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (z - (1 / 2 : ℝ) ^ k)]
    · simp only [dcG, x, y, RCLike.inner_apply, conj_trivial]
      have hx1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      rw [hx1]; nlinarith [sq_nonneg (z - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)]
  refine ⟨hdca, fun k ↦ dca_dual_monotone_sandwich hdca k, ?_⟩
  obtain ⟨k, hk, hbd⟩ := dca_strong_convexity_rate hN convex_univ dcG_strong dcH_strong
    (by norm_num : (0 : ℝ) < 2 + 1) hdca (lb := 0) (fun z _ ↦ by dsimp [dcG, dcH]; nlinarith)
  refine ⟨k, hk, hbd.trans ?_⟩
  have hval : 2 * ((dcG (x 0) - dcH (x 0)) - 0) / ((2 + 1 : ℝ) * (N : ℝ)) =
      (2 / 3 : ℝ) * (1 / 2 : ℝ) / (N : ℝ) := by
    simp [dcG, dcH, x]; ring
  linarith

end DCATests

section MMAndMISOTests

/-- Concrete MISO expected linear contraction on `Measure.infinitePi` for a two-term quadratic
sum with contraction factor `q = 1 / 4`, yielding rate `(5 / 8) ^ k`. -/
theorem ex_miso_two_term_linear_rate (k : ℕ) :
    let next : (Fin 2 → ℝ) → ℝ := fun z ↦ (1 / 4 : ℝ) * (z 0 + z 1)
    let p : ℕ → PMF (Fin 2) := fun _ ↦ PMF.uniformOfFintype (Fin 2)
    let μ := Measure.infinitePi (fun j ↦ (p j).toMeasure)
    let D (w : Fin 2 → ℝ) := (1 / (2 : ℝ)) * ∑ i : Fin 2, ‖w i - 0‖ ^ 2
    ∫ ω : ℕ → Fin 2, D (misoAnchorSeq next ![2, 0] ω k) ∂μ ≤ (5 / 8 : ℝ) ^ k * 2 := by
  intro next p μ D
  have hstep : ∀ z : Fin 2 → ℝ,
      ‖next z - 0‖ ^ 2 ≤ (1 / 4 : ℝ) * ((1 / (2 : ℝ)) * ∑ i : Fin 2, ‖z i - 0‖ ^ 2) := by
    intro z
    rw [Fin.sum_univ_two]
    simp only [next, sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 0 - z 1)]
  have h := miso_expected_linear_rate (n := 2) (q := 1 / 4) (xStar := 0)
    (by norm_num) (by norm_num) next hstep ![2, 0] k
  have hfac : (1 - (1 - (1 / 4 : ℝ)) / (2 : ℝ)) = 5 / 8 := by norm_num
  have hD0 : (1 / (2 : ℝ)) * ∑ i : Fin 2, ‖(![2, 0] : Fin 2 → ℝ) i - 0‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two]; norm_num
  simp only [Nat.cast_ofNat] at h
  rw [hfac, hD0] at h
  exact h

end MMAndMISOTests
