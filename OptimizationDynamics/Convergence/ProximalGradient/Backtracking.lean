/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Backtracking
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import OptimizationDynamics.Prox.Nonconvex
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Constructed accepted nonconvex proximal-gradient steps

Proper lower-semicontinuous nonsmooth objectives have actual proximal trial points.
A first accepted geometric-grid trial supplies a positive uniform stepsize bound, and
Lipschitz gradients give an actual composite limiting subgradient with uniform error.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

private lemma backtracking_stepsize_bounds {δ ρ initial L : ℝ} {P : ℕ → Prop} {j : ℕ}
    (hδ : δ < 1) (hρ : ρ ∈ Ioo 0 1) (hi : 0 < initial) (hL : 0 ≤ L)
    (hsafe : ∀ k, ρ ^ k * initial * L ≤ 1 - δ → P k)
    (hfirst : ∀ k < j, ¬ P k) :
    ρ ^ j * initial ∈ Icc (initial⁻¹ + L / (ρ * (1 - δ)))⁻¹ initial := by
  let κ := initial⁻¹ + L / (ρ * (1 - δ))
  have hden : 0 < ρ * (1 - δ) := mul_pos hρ.1 (sub_pos.mpr hδ)
  have hκ : 0 < κ := add_pos_of_pos_of_nonneg (inv_pos.mpr hi) (div_nonneg hL hden.le)
  have hτ : 0 < ρ ^ j * initial := mul_pos (pow_pos hρ.1 j) hi
  have hinv : (ρ ^ j * initial)⁻¹ ≤ κ := by
    cases j with
    | zero =>
      simpa only [pow_zero, one_mul] using
        (le_add_of_nonneg_right (div_nonneg hL hden.le) : initial⁻¹ ≤ κ)
    | succ m =>
      have hprev : 1 - δ < ρ ^ m * initial * L :=
        lt_of_not_ge fun hh ↦ hfirst m (Nat.lt_succ_self m) (hsafe m hh)
      have hprod : ρ * (1 - δ) ≤ (ρ ^ (m + 1) * initial) * L := by
        have hh := mul_lt_mul_of_pos_left hprev hρ.1
        rw [pow_succ]
        nlinarith only [hh]
      have hsmall : (ρ ^ (m + 1) * initial)⁻¹ ≤ L / (ρ * (1 - δ)) := by
        rw [le_div_iff₀ hden]
        have hh := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hτ.le)
        have hc : (ρ ^ (m + 1) * initial)⁻¹ * (ρ ^ (m + 1) * initial * L) = L := by
          rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
        rw [hc] at hh
        exact hh
      exact hsmall.trans (by dsimp [κ]; linarith [inv_nonneg.mpr hi.le])
  refine ⟨?_, mul_le_of_le_one_left hi.le (pow_le_one₀ hρ.1.le hρ.2.le)⟩
  change κ⁻¹ ≤ ρ ^ j * initial
  rw [inv_le_iff_one_le_mul₀ hκ]
  have hh := mul_le_mul_of_nonneg_right hinv hτ.le
  rw [inv_mul_cancel₀ hτ.ne'] at hh
  simpa only [mul_comm] using hh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- **Actual accepted proximal backtracking step.** Every geometric-grid trial has a
constructed proximal minimizer. A first accepted trial gives a positive uniform lower
stepsize bound and an actual accepted point, even for a nonconvex nonsmooth term.
This differs from [paperlib2026q] by constructing all trial minimizers and the accepted
point in the existing effective-domain proximal representation, instead of assuming trial
points or allowing a universal condition on an empty proximal fiber. -/
@[main_result, cite paperlib2026q (relation := adapted),
  convergence (problem := general) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "Finite backtracking and positive uniform stepsize bound")]
theorem proximalGradient_backtracking_stepsize_le_of_quadratic_upper
    {h : H → ℝ} {F : H → H} {g : H → EReal} {δ ρ initial L : ℝ} {x : H}
    (hδ : δ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) (hi : 0 < initial) (hL : 0 ≤ L)
    (hbot : ∀ z, g z ≠ ⊥) (hex : ∃ z, g z ≠ ⊤) (hlsc : LowerSemicontinuous g)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ g z)
    (hmodel : ∀ y, h y ≤ h x + ⟪F x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    ∃ j y, Splitting.IsProximalGradientBacktrackingUpdate h F g δ ρ initial x j y ∧
      ρ ^ j * initial ∈ Icc (initial⁻¹ + L / (ρ * (1 - δ)))⁻¹ initial := by
  classical
  choose y hy using fun j : ℕ ↦ Prox.nonempty_proximalPoints_toReal_of_lowerSemicontinuous
    (γ := ρ ^ j * initial) (mul_pos (pow_pos hρ.1 j) hi) hbot hex hlsc hbdd
    (x - (ρ ^ j * initial) • F x)
  let P : ℕ → Prop := fun j ↦ (h (y j) : EReal) + g (y j) +
    ((δ / (2 * (ρ ^ j * initial)) * ‖y j - x‖ ^ 2 : ℝ) : EReal) ≤ (h x : EReal) + g x
  have hsafe : ∀ j, ρ ^ j * initial * L ≤ 1 - δ → P j := fun j hj ↦
    Prox.apply_add_le_armijo_of_mem_proximalPoints (mul_pos (pow_pos hρ.1 j) hi)
      hbot (hmodel (y j)) hj (hy j)
  have hsome : ∃ j, P j := by
    have hlim : Tendsto (fun j : ℕ ↦ ρ ^ j * initial * L) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).mul_const initial).mul_const L
    obtain ⟨j, hj⟩ := (hlim.eventually (eventually_lt_nhds (sub_pos.mpr hδ.2))).exists
    exact ⟨j, hsafe j hj.le⟩
  let j := Nat.find hsome
  exact ⟨j, y j, ⟨hy j, Nat.find_spec hsome⟩,
    backtracking_stepsize_bounds hδ.2 hρ hi hL hsafe
      (fun k hk ↦ Nat.find_min hsome hk)⟩

/-- **Actual accepted step and relative-error witness from Lipschitz gradients.** A proper
lower-semicontinuous, real-bounded-below nonsmooth term and a globally Lipschitz gradient
construct an accepted proximal-gradient step, its norm-limiting composite subgradient,
and uniform sufficient-decrease and relative-error constants.
This differs from [paperlib2026q] by deriving the quadratic model from actual derivatives,
constructing every proximal trial and the composite subgradient, and using the standard
new-iterate/preceding-step error convention without convexity. -/
@[main_result, cite paperlib2026q (relation := adapted),
  convergence (problem := general) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "Constructed accepted step with uniform descent and relative error")]
theorem proximalGradient_backtracking_residual_le
    {h : H → ℝ} {F : H → H} {g : H → EReal} {δ ρ initial : ℝ} {L : NNReal} (x : H)
    (hδ : δ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) (hi : 0 < initial)
    (hbot : ∀ z, g z ≠ ⊥) (hex : ∃ z, g z ≠ ⊤) (hlsc : LowerSemicontinuous g)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ g z)
    (hF : ∀ z, HasFDerivAt h (innerSL ℝ (F z)) z) (hLip : LipschitzWith L F) :
    ∃ j y, Splitting.IsProximalGradientBacktrackingUpdate h F g δ ρ initial x j y ∧
      ρ ^ j * initial ∈ Icc (initial⁻¹ + (L : ℝ) / (ρ * (1 - δ)))⁻¹ initial ∧
      ∃ ξ ∈ limitingSubdiff (fun z ↦ g z + (h z : EReal)) y,
        ‖ξ‖ ≤ (initial⁻¹ + (L : ℝ) / (ρ * (1 - δ)) + L) * ‖y - x‖ ∧
        (h y : EReal) + g y + ((δ / (2 * initial) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
          (h x : EReal) + g x := by
  have hmodel : ∀ y, h y ≤ h x + ⟪F x, y - x⟫_ℝ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
    intro y
    simpa only [div_mul_eq_mul_div] using
      descentLemma (convex_univ : Convex ℝ (univ : Set H)) (mem_univ x) (mem_univ y)
        (fun z _ ↦ hF z) hLip.lipschitzOnWith
  obtain ⟨j, y, hupdate, hbound⟩ := proximalGradient_backtracking_stepsize_le_of_quadratic_upper
    hδ hρ hi L.coe_nonneg hbot hex hlsc hbdd hmodel
  let γ := ρ ^ j * initial
  let κ := initial⁻¹ + (L : ℝ) / (ρ * (1 - δ))
  have hγ : 0 < γ := mul_pos (pow_pos hρ.1 j) hi
  have hκ : 0 < κ := add_pos_of_pos_of_nonneg (inv_pos.mpr hi)
    (div_nonneg L.coe_nonneg (mul_pos hρ.1 (sub_pos.mpr hδ.2)).le)
  have hinv : γ⁻¹ ≤ κ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hκ) hbound.1
  have hpair : ‖F y - F x‖ ≤ (L : ℝ) * ‖y - x‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul y x
  obtain ⟨ξ, hξ, hξnorm⟩ := Prox.exists_mem_limitingSubdiff_add_coe_norm_le_of_mem_proximalPoints
    hγ hbot hupdate.1 (hF y) hpair
  refine ⟨j, y, hupdate, hbound, ξ, hξ, ?_, ?_⟩
  · exact hξnorm.trans (mul_le_mul_of_nonneg_right (by linarith only [hinv]) (norm_nonneg _))
  · have hcoef : δ / (2 * initial) ≤ δ / (2 * γ) := by
      rw [div_le_div_iff₀ (by positivity : 0 < 2 * initial) (by positivity : 0 < 2 * γ)]
      nlinarith [hbound.2, hδ.1]
    exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)))).trans hupdate.2

/-- **Constructed infinite backtracking trajectory.** Proper proximal fibers and smooth
Lipschitz gradients produce an actual trajectory from every initial point. Every new
iterate comes with an accepted grid index, a positive uniformly bounded stepsize, and an
actual norm-limiting composite subgradient with uniform sufficient decrease and relative
error. No trajectory or trial-minimizer selection is supplied.
This differs from [paperlib2026q] by constructing the whole sequence using the existing
proximal-point representation and the accepted-step theorem, while allowing a nonconvex
nonsmooth term and an initial point outside its effective domain. -/
@[main_result, cite paperlib2026q (relation := adapted),
  convergence (problem := general) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "Constructed trajectory with uniform descent and relative error")]
theorem proximalGradient_backtracking_trajectory_residual_le
    {h : H → ℝ} {F : H → H} {g : H → EReal} {δ ρ initial : ℝ} {L : NNReal} (x₀ : H)
    (hδ : δ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) (hi : 0 < initial)
    (hbot : ∀ z, g z ≠ ⊥) (hex : ∃ z, g z ≠ ⊤) (hlsc : LowerSemicontinuous g)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ g z)
    (hF : ∀ z, HasFDerivAt h (innerSL ℝ (F z)) z) (hLip : LipschitzWith L F) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ ∃ j : ℕ → ℕ, ∃ ξ : ℕ → H →L[ℝ] ℝ, ∀ n,
      Splitting.IsProximalGradientBacktrackingUpdate h F g δ ρ initial (x n) (j n) (x (n + 1)) ∧
      ρ ^ j n * initial ∈ Icc (initial⁻¹ + (L : ℝ) / (ρ * (1 - δ)))⁻¹ initial ∧
      ξ n ∈ limitingSubdiff (fun z ↦ g z + (h z : EReal)) (x (n + 1)) ∧
      ‖ξ n‖ ≤ (initial⁻¹ + (L : ℝ) / (ρ * (1 - δ)) + L) * ‖x (n + 1) - x n‖ ∧
      (h (x (n + 1)) : EReal) + g (x (n + 1)) +
        ((δ / (2 * initial) * ‖x (n + 1) - x n‖ ^ 2 : ℝ) : EReal) ≤
          (h (x n) : EReal) + g (x n) := by
  classical
  choose j y hupdate hbound ξ hξ hnorm hdec using fun z : H ↦
    proximalGradient_backtracking_residual_le z hδ hρ hi hbot hex hlsc hbdd hF hLip
  let x : ℕ → H := fun n ↦ y^[n] x₀
  refine ⟨x, rfl, fun n ↦ j (x n), fun n ↦ ξ (x n), fun n ↦ ?_⟩
  have hnext : x (n + 1) = y (x n) := Function.iterate_succ_apply' y n x₀
  rw [hnext]
  exact ⟨hupdate (x n), hbound (x n), hξ (x n), hnorm (x n), hdec (x n)⟩

end OptimizationDynamics
