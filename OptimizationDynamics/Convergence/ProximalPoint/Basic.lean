/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.ProximalPoint
import OptimizationDynamics.Dynamics.FixedPoint.Demiclosed
import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Sequences.Recurrence
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.Operator.Minty

/-!
# Proximal point convergence on a Hilbert space

An exact proximal point sequence with stepsizes bounded away from zero converges weakly to a
zero of a maximally monotone operator. Strong monotonicity yields a contraction and an explicit
geometric bound for constant stepsizes.

## References

* [rockafellar1976], Theorem 1 and the linear convergence result.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : SetValuedOperator H} {J : ℕ → H → H} {γ : ℕ → ℝ} {x₀ : H}

/-- **Exact proximal point convergence.** For a maximally monotone operator with a zero, if the
positive stepsizes have a uniform positive lower bound, the proximal point iterates converge
weakly to a zero. This is [rockafellar1976], Theorem 1, with exact resolvent evaluations. -/
@[main_result, cite rockafellar1976 "Theorem 1, exact iteration" (relation := specializes),
  convergence (problem := monotone) (algorithm := proximalPoint) (mode := lastIterate)]
theorem proximalPoint_weak_convergence (hA : A.IsMaximallyMonotone) (hzero : A.zeros.Nonempty)
    (hJ : ∀ n, A.IsResolvent (γ n) (J n)) {c : ℝ} (hc : 0 < c) (hγ : ∀ n, c ≤ γ n) :
    ∃ z ∈ A.zeros, Tendsto (fun n ↦ toWeakSpace ℝ H (proximalPoint J x₀ n)) atTop
      (𝓝 (toWeakSpace ℝ H z)) := by
  let x := proximalPoint J x₀
  let r := fun n ↦ ‖x n - x (n + 1)‖
  have hpos n : 0 < γ n := hc.trans_le (hγ n)
  have hdesc {z : H} (hz : z ∈ A.zeros) (n : ℕ) :
      ‖x (n + 1) - z‖ ^ 2 + r n ^ 2 ≤ ‖x n - z‖ ^ 2 := by
    have h := (hJ n).firmlyNonexpansive hA.isMonotone (hpos n).le (x n) z
    rw [((hJ n).apply_eq_self_iff hA.isMonotone (hpos n)).mpr hz] at h
    change ‖x (n + 1) - z‖ ^ 2 ≤ ⟪x (n + 1) - z, x n - z⟫_ℝ at h
    have hr : r n ^ 2 = ‖x n - z‖ ^ 2 - 2 * ⟪x (n + 1) - z, x n - z⟫_ℝ +
        ‖x (n + 1) - z‖ ^ 2 := by
      rw [show r n = ‖(x n - z) - (x (n + 1) - z)‖ by dsimp [r]; congr 1; abel,
        norm_sub_sq_real, real_inner_comm (x n - z)]
    linarith
  have hf : FejerMonotone x A.zeros := fun _ hz n ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hdesc hz n))
  obtain ⟨z, hz⟩ := hzero
  have hr2 : Tendsto (fun n ↦ r n ^ 2) atTop (𝓝 0) :=
    (summable_of_add_le_add (p := 0) (V := fun n ↦ ‖x n - z‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) summable_zero
      (fun n ↦ by simpa using hdesc hz n)).tendsto_atTop_zero
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using hr2.sqrt
  let U := hA.resolventMap (γ := 1) one_pos
  have hU : A.IsResolvent 1 U := hA.isResolvent_resolventMap one_pos
  have hUL := hU.firmlyNonexpansive hA.isMonotone zero_le_one
  have residual : Tendsto (fun n ↦ ‖x n - U (x n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hr.const_mul (2 + c⁻¹))
    let u := (γ n)⁻¹ • (x n - x (n + 1))
    have hu : u ∈ A (x (n + 1)) := proximalPoint_succ_sub_mem hJ n (hpos n).ne'
    have hu_norm : ‖u‖ ≤ c⁻¹ * r n := by
      rw [show ‖u‖ = (γ n)⁻¹ * r n by
        simp only [u, r, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le)]]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hγ n)) (norm_nonneg _)
    have heq : U (x (n + 1) + u) = x (n + 1) := hA.isMonotone.eq_of_mem_resolvent zero_le_one
      (hU _) ⟨u, hu, by simp⟩
    have hdist := hUL.norm_sub_le (x (n + 1) + u) (x n)
    rw [heq, show x (n + 1) + u - x n = (x (n + 1) - x n) + u by abel] at hdist
    have hnorm := hdist.trans (norm_add_le (x (n + 1) - x n) u)
    rw [norm_sub_rev (x (n + 1)) (x n)] at hnorm
    have htri : ‖x n - U (x n)‖ ≤ r n + ‖x (n + 1) - U (x n)‖ := by
      rw [show x n - U (x n) = (x n - x (n + 1)) + (x (n + 1) - U (x n)) by abel]
      exact norm_add_le _ _
    change ‖x (n + 1) - U (x n)‖ ≤ r n + ‖u‖ at hnorm
    nlinarith [htri, hnorm, hu_norm]
  refine hf.weak_convergence ⟨z, hz⟩ fun φ hφ p hp ↦ ?_
  exact (hU.apply_eq_self_iff hA.isMonotone one_pos).mp
    (demiclosednessPrinciple hUL.lipschitzWith_one hp
      (residual.comp hφ.tendsto_atTop))

variable {A : SetValuedOperator H} {J : H → H} {γ μ : ℝ} {z : H}

omit [CompleteSpace H] in
/-- **Geometric proximal point distance bound.** For a strongly monotone operator with modulus
`μ` and a zero `z`, constant exact steps give the factor `(1 + γ μ)⁻¹` per iteration. This bound
differs from [rockafellar1976], Theorem 2, by using global strong monotonicity and the resulting
global explicit factor for exact iterates. -/
@[main_result, cite rockafellar1976 "Theorem 2, linear convergence" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := proximalPoint) (mode := lastIterate)
    (rate := "Factor 1 / (1 + γ μ) when γ, μ > 0")]
theorem proximalPoint_linear_convergence (hA : A.IsStronglyMonotone μ) (hJ : A.IsResolvent γ J)
    (hγ : 0 < γ) (hμ : 0 ≤ μ) (hz : z ∈ A.zeros) (n : ℕ) :
    ‖proximalPoint (fun _ ↦ J) x₀ n - z‖ ≤ (1 + γ * μ)⁻¹ ^ n * ‖x₀ - z‖ := by
  have hfix := (hJ.apply_eq_self_iff (hA.isMonotone hμ) hγ).mpr hz
  have h (n : ℕ) : ‖proximalPoint (fun _ ↦ J) x₀ (n + 1) - z‖ ≤
      (1 + γ * μ)⁻¹ * ‖proximalPoint (fun _ ↦ J) x₀ n - z‖ := by
    simpa only [proximalPoint_succ, hfix] using
      hJ.contraction_of_strongMonotonicity hA hγ.le hμ (proximalPoint (fun _ ↦ J) x₀ n) z
  simpa only [proximalPoint_zero] using
    le_pow_mul_of_le_mul (u := fun k ↦ ‖proximalPoint (fun _ ↦ J) x₀ k - z‖)
      (q := (1 + γ * μ)⁻¹) (by positivity) h n

alias proximalPoint_linearDistanceBound := proximalPoint_linear_convergence

alias resolventIteration_weak_convergence := proximalPoint_weak_convergence

alias resolventIteration_linearDistanceBound := proximalPoint_linear_convergence

@[deprecated (since := "2026-12-13")]
alias proximalPoint_norm_sub_le_pow := OptimizationDynamics.proximalPoint_linear_convergence

@[deprecated (since := "2026-12-13")]
alias proximalPoint_linearConvergence := OptimizationDynamics.proximalPoint_linear_convergence

end OptimizationDynamics
