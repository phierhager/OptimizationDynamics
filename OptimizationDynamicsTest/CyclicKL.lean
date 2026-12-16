/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.CyclicKL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Constructed, nonterminating coupled coordinate descent with intrinsic KL rates -/

noncomputable section

open Filter Set Topology OptimizationDynamics
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.CyclicKL

private abbrev V := Fin 2 → ℝ
private def Q (p : V) : ℝ := p 0 ^ 2 - p 0 * p 1 + p 1 ^ 2
private def P (i : Fin 2) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
private def D (p : V) : V →L[ℝ] ℝ :=
  (2 * p 0 - p 1) • P 0 + (2 * p 1 - p 0) • P 1

private lemma Q_derivative (p : V) : HasFDerivAt Q (D p) p := by
  have hx := (P 0).hasFDerivAt (x := p)
  have hy := (P 1).hasFDerivAt (x := p)
  convert! ((hx.pow 2).sub (hx.mul hy)).add (hy.pow 2) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [D, P]
  ring

private lemma Q_diff : Differentiable ℝ Q := fun p ↦ (Q_derivative p).differentiableAt

private lemma Q_smooth (p : V) : ContDiffAt ℝ 1 Q p := by unfold Q; fun_prop

private lemma Q_strong (p : V) (i : Fin 2) :
    StrongConvexOn univ 2 (fun u ↦ Q (Function.update p i u)) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  obtain rfl := eq_sub_of_add_eq hab
  fin_cases i <;> apply le_of_eq <;> dsimp [Q, Function.update] <;>
    simp only [sq_abs] <;> ring

private lemma P_norm (i : Fin 2) : ‖P i‖ ≤ 1 := by
  apply (P i).opNorm_le_bound zero_le_one
  intro v
  simpa only [P, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v i

private lemma D_lipschitz (p q : V) : ‖D p - D q‖ ≤ 6 * ‖p - q‖ := by
  have h₀ : |p 0 - q 0| ≤ ‖p - q‖ := norm_le_pi_norm (p - q) 0
  have h₁ : |p 1 - q 1| ≤ ‖p - q‖ := norm_le_pi_norm (p - q) 1
  have ha : |2 * (p 0 - q 0) - (p 1 - q 1)| ≤ 3 * ‖p - q‖ := by
    calc
      _ ≤ |2 * (p 0 - q 0)| + |p 1 - q 1| := abs_sub _ _
      _ ≤ 3 * ‖p - q‖ := by rw [abs_mul]; norm_num; linarith
  have hb : |2 * (p 1 - q 1) - (p 0 - q 0)| ≤ 3 * ‖p - q‖ := by
    calc
      _ ≤ |2 * (p 1 - q 1)| + |p 0 - q 0| := abs_sub _ _
      _ ≤ 3 * ‖p - q‖ := by rw [abs_mul]; norm_num; linarith
  have heq : D p - D q = (2 * (p 0 - q 0) - (p 1 - q 1)) • P 0 +
      (2 * (p 1 - q 1) - (p 0 - q 0)) • P 1 := by
    ext v
    simp [D, P]
    ring
  rw [heq]
  calc
    _ ≤ ‖(2 * (p 0 - q 0) - (p 1 - q 1)) • P 0‖ +
        ‖(2 * (p 1 - q 1) - (p 0 - q 0)) • P 1‖ := norm_add_le _ _
    _ ≤ |2 * (p 0 - q 0) - (p 1 - q 1)| +
        |2 * (p 1 - q 1) - (p 0 - q 0)| := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (P_norm 0))
        (mul_le_of_le_one_right (abs_nonneg _) (P_norm 1))
    _ ≤ 6 * ‖p - q‖ := by linarith

private lemma critical_zero {p : V} (hp : fderiv ℝ Q p = 0) : p = 0 := by
  rw [(Q_derivative p).fderiv] at hp
  have hx := congrArg (fun ξ : V →L[ℝ] ℝ ↦ ξ (Pi.single 0 1)) hp
  have hy := congrArg (fun ξ : V →L[ℝ] ℝ ↦ ξ (Pi.single 1 1)) hp
  simp [D, P] at hx hy
  ext i
  fin_cases i
  · change p 0 = 0; linarith
  · change p 1 = 0; linarith

private lemma compact_initial : IsCompact {p : V | Q p ≤ Q ![0, 2]} := by
  apply (isCompact_closedBall (0 : V) 3).of_isClosed_subset
    (isClosed_le Q_diff.continuous continuous_const)
  intro p hp
  change Q p ≤ Q ![0, 2] at hp
  norm_num [Q] at hp
  have hx : |p 0| ≤ 3 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    nlinarith only [hp, sq_nonneg (p 0 - p 1), sq_nonneg (p 1)])
  have hy : |p 1| ≤ 3 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    nlinarith only [hp, sq_nonneg (p 0 - p 1), sq_nonneg (p 0)])
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> assumption

private lemma Q_gradient_bound (p : V) : Q p ≤ ‖D p‖ ^ 2 := by
  have hx := (D p).le_opNorm (Pi.single 0 1)
  have hy := (D p).le_opNorm (Pi.single 1 1)
  have hv₀ : (D p) (Pi.single 0 1) = 2 * p 0 - p 1 := by simp [D, P]
  have hv₁ : (D p) (Pi.single 1 1) = 2 * p 1 - p 0 := by simp [D, P]
  rw [hv₀, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] at hx
  rw [hv₁, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] at hy
  have hxx : (2 * p 0 - p 1) ^ 2 ≤ ‖D p‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hx
  have hyy : (2 * p 1 - p 0) ^ 2 ≤ ‖D p‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hy
  dsimp only [Q]
  nlinarith only [hxx, hyy, sq_nonneg (p 0 - p 1)]

private lemma Q_power : SatisfiesSubdiffKLOn (fun p ↦ (Q p : EReal)) univ 0 1
    (lojasiewiczProfile 1 (1 / 2)) := by
  refine ⟨isDesingularizingOn_lojasiewiczProfile one_pos (by norm_num) (by norm_num),
    fun p _ _ _ hp ξ hξ ↦ ?_⟩
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (Q_smooth p), mem_singleton_iff,
    (Q_derivative p).fderiv] at hξ
  subst ξ
  have hpos : 0 < Q p := by simpa only [EReal.toReal_coe] using hp.1
  have hs : Real.sqrt (Q p) ≤ ‖D p‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, Q_gradient_bound p⟩
  simp only [EReal.toReal_coe, sub_zero]
  rw [deriv_lojasiewiczProfile (by norm_num) hpos,
    Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  norm_num
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr (by simpa only [one_mul] using hs)

private lemma Q_power_at_critical (z : V)
    (hz : (0 : V →L[ℝ] ℝ) ∈ limitingSubdiff (fun p ↦ (Q p : EReal)) z) :
    ∃ U ∈ 𝓝 z, ∃ η A, 0 < A ∧ SatisfiesSubdiffKLOn
      (fun p ↦ (Q p : EReal)) U (Q z) η (lojasiewiczProfile A (1 / 2)) := by
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (Q_smooth z), mem_singleton_iff] at hz
  have hz0 := critical_zero hz.symm
  subst z
  exact ⟨univ, univ_mem, 1, 1, one_pos, by simpa [Q] using Q_power⟩

private lemma Q_min_eq {p : V} {i : Fin 2} {u : ℝ}
    (hu : IsMinOn (fun y ↦ (Q (Function.update p i y) : EReal)) univ u) :
    u = p (1 - i) / 2 := by
  have hh := hu (mem_univ (p (1 - i) / 2))
  change (Q (Function.update p i u) : EReal) ≤ Q (Function.update p i (p (1 - i) / 2)) at hh
  rw [EReal.coe_le_coe_iff] at hh
  have hsq : (u - p (1 - i) / 2) ^ 2 ≤ 0 := by
    fin_cases i <;> simp [Q, Function.update] at hh ⊢ <;> nlinarith only [hh]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

-- The factory receives geometry and intrinsic KL, and constructs the path and its limit.
-- Exact slice optimality shows that this path never reaches its limit at any finite time.
example : ∃ x : ℕ → V, x 0 = ![0, 2] ∧
    IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun p ↦ (Q p : EReal)) x ∧
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧ Tendsto x atTop (𝓝 0) ∧
    (∀ n, 0 < x n 1) ∧
    (∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N, ∀ n, Q (x (N + n)) ≤ K * q ^ n) ∧
    (∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N,
      ∀ n, dist (x (N + n)) 0 ≤ K * q ^ n) := by
  obtain ⟨x, hx, hseq, hsum, z, _, hlim, hcrit, _, hgeom, _⟩ :=
    cyclicBlockCoordinate_trajectory_rate_trichotomy Q_diff ![0, 2] compact_initial
      (μ := 2) (L := 6) (by norm_num) Q_strong (by norm_num)
      (fun p _ q _ ↦ by simpa only [(Q_derivative p).fderiv, (Q_derivative q).fderiv]
        using D_lipschitz p q) (by norm_num) Q_power_at_critical
  have hz := critical_zero hcrit
  subst z
  obtain ⟨hobj, hdist⟩ := hgeom (by norm_num)
  refine ⟨x, hx, hseq, hsum, hlim, ?_, by simpa [Q] using hobj, hdist⟩
  intro n
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    have h₀ := Q_min_eq (hseq.isMinOn_step n 0)
    have h₁ := Q_min_eq (hseq.isMinOn_step n 1)
    norm_num [cyclicBlockPrefix] at h₀ h₁
    change 0 < x (n + 1) 1
    rw [h₁, h₀]
    positivity

end OptimizationDynamicsTest.CyclicKL
