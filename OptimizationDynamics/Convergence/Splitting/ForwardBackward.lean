/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Convergence.FixedPoint.KrasnoselskiiMann
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Forward–backward convergence

For a `β`-cocoercive forward field, a step in `(0, 2β)` is averaged. Composing with the backward
resolvent gives an averaged map, so Picard iteration converges weakly to a zero of the sum.

## References

* [bauschke2017], forward–backward splitting.
-/

public section

open Filter Function Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : SetValuedOperator H} {F J : H → H} {γ β : ℝ}

/-- A forward step of a cocoercive field is averaged below twice the cocoercivity constant. -/
private theorem isAveraged_forward_step (hF : IsCocoerciveOn β (fun x ↦ innerSL ℝ (F x)) univ)
    (hγ : 0 < γ) (hstep : γ < 2 * β) : IsAveraged (γ / (2 * β)) (fun x ↦ x - γ • F x) := by
  let R := fun x ↦ x - (2 * β) • F x
  have hb : 0 < 2 * β := hγ.trans hstep
  have hRL : LipschitzWith 1 R := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show R x - R y = (x - y) - (2 * β) • (F x - F y) by dsimp [R]; simp only [smul_sub]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hb.le, real_inner_smul_right,
      real_inner_comm (F x - F y) (x - y)]
    have h := (isCocoerciveOn_innerSL_iff.mp hF) (mem_univ x) (mem_univ y)
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb.le)]
  refine ⟨div_pos hγ hb, (div_lt_one hb).mpr hstep, R, hRL, fun x ↦ ?_⟩
  dsimp only [R]
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ hb.ne']
  module

/-- **Forward–backward splitting.** The exact method converges weakly to a zero of `A + F`
when `A` is monotone with a total resolvent, `F` is `β`-cocoercive, and `0 < γ < 2β`.
This is the constant-step, unrelaxed case of [bauschke2017]. -/
@[main_result, cite bauschke2017 "Forward–backward splitting" (relation := specializes),
  convergence (problem := cocoercive) (algorithm := forwardBackward) (mode := lastIterate)]
theorem forwardBackward_weak_convergence [CompleteSpace H] (hA : A.IsMonotone)
    (hJ : A.IsResolvent γ J) (hF : IsCocoerciveOn β (fun x ↦ innerSL ℝ (F x)) univ)
    (hγ : 0 < γ) (hstep : γ < 2 * β)
    (hzero : (A.add (SetValuedOperator.ofFunction F)).zeros.Nonempty)
    (x₀ : H) :
    ∃ p ∈ (A.add (SetValuedOperator.ofFunction F)).zeros,
      Tendsto (fun n ↦ toWeakSpace ℝ H (forwardBackwardIterate γ F J x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ H p)) := by
  have h := (firmlyNonexpansive_iff_isAveraged_half.mp (hJ.firmlyNonexpansive hA hγ.le)).comp
    (isAveraged_forward_step hF hγ hstep)
  let T := forwardBackwardStep γ F J
  have hT : IsAveraged _ T := h
  have hfix : (fixedPoints T).Nonempty := hzero.mono fun _ hz ↦
    mem_fixedPoints_iff.mpr ((forwardBackwardStep_eq_self_iff hA hJ hγ).mpr hz)
  obtain ⟨p, hp, hlim⟩ := hT.iterate_weak_convergence hfix x₀
  exact ⟨p, (forwardBackwardStep_eq_self_iff hA hJ hγ).mp (mem_fixedPoints_iff.mp hp), hlim⟩

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias forwardBackward_weak_convergence := Splitting.forwardBackward_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.forwardBackward_iterate_tendsto_weak :=
  OptimizationDynamics.Splitting.forwardBackward_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.forwardBackward_weakConvergence :=
  OptimizationDynamics.Splitting.forwardBackward_weak_convergence

end OptimizationDynamics
