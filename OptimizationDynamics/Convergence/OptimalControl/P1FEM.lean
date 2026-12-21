/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.P1FEMControl
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Dynamics.ProjectedGradient
import OptimizationDynamics.Convergence.OptimalControl.Galerkin

/-!
# Uniform Projected-Gradient Convergence over Dyadic P1 FEM Subspaces

Combines `galerkinProjectedGradient_uniform_convergence` on the nested dyadic P1
hierarchy `V_{h_k}` (`N_k = 2^(k+1) - 1`) with the `O(h_k²)` optimal-control error
bound `p1_optimal_control_l2_error_le` to obtain a uniform geometric contraction factor
`ρ < 1` and combined iteration-plus-discretization error bound
`‖x_k n - u*‖ ≤ ρ^n E₀ + C_ctrl h_k²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamics.OptimalControl.Elliptic

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Uniform Dyadic P1 Projected-Gradient Convergence and Combined `ρ^n + O(h_k²)` Error**:
on the nested dyadic P1 subspaces `V_{h_k}` (`N_k = 2^(k+1) - 1`), projected gradient
achieves a uniform mesh-independent contraction rate `ρ < 1` to each discrete optimal
control `p_k ∈ K`, and satisfies `‖x_k n - u*‖ ≤ ρ^n E₀ + C_ctrl h_k²` against the
continuous optimal control `u* ∈ K`. -/
@[main_result, folklore,
  convergence (problem := convexOptimization) (algorithm := projectedGradient) (mode := lastIterate)
    (rate := "Uniform geometric rate plus O(h_k^2) P1 discretization error")]
theorem p1_dyadic_projected_gradient_uniform_convergence
    {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀))
    {K : Set U} (hK : IsClosed K) (hconv : Convex ℝ K)
    {u₀ v₀ : U} (hu₀ : u₀ ∈ K) (hv₀ : v₀ ∈ K) {α : ℝ} (hα : 0 < α)
    {γ : ℝ} (hγ : 0 < γ)
    (hstep : γ * (galerkinGradientLipschitz (p1ControlDualMap α₀ β₀ B)
        (h1ZeroVal1D α₀ β₀) (p1CoercivityConst α₀ β₀ κ_c) α : ℝ) ^ 2 < 2 * α) :
    let cmin := p1CoercivityConst α₀ β₀ κ_c
    let Bdual := p1ControlDualMap α₀ β₀ B
    let Cval := h1ZeroVal1D α₀ β₀
    let fdual := p1DualForcing α₀ β₀ f
    let L := galerkinGradientLipschitz Bdual Cval cmin α
    let ρ := projectedGradientFactor α L γ
    let E₀ := galerkinControlErrorBound Bdual Cval fdual yd cmin α u₀ v₀
    let C_ctrl := p1ControlErrorConst α₀ β₀ κ_c c₀ B f yd α v₀
    (ρ < 1) ∧
    (∀ k : ℕ, p1Space α₀ β₀ hαβ (2 ^ (k + 1) - 1) ≤
      p1Space α₀ β₀ hαβ (2 ^ (k + 2) - 1)) ∧
    (∃! uStar, uStar ∈ K ∧
      IsMinOn (p1ContinuousObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α) K uStar ∧
      ∀ k : ℕ,
        let x := p1ProjectedGradient α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α K γ u₀
          (2 ^ (k + 1) - 1)
        ∃ p, p ∈ K ∧
          IsMinOn (p1DiscreteObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α
            (2 ^ (k + 1) - 1)) K p ∧
          Tendsto x atTop (𝓝 p) ∧
          (∀ n : ℕ, ‖x n - p‖ ≤ (ρ : ℝ) ^ n * E₀) ∧
          (∀ n : ℕ, ‖x n - uStar‖ ≤
            (ρ : ℝ) ^ n * E₀ +
              C_ctrl * p1MeshSize α₀ β₀ (2 ^ (k + 1) - 1) ^ 2)) := by
  intro cmin Bdual Cval fdual L ρ E₀ C_ctrl
  have hlt : ρ < 1 := projectedGradientFactor_lt_one hγ hstep
  have hnest : ∀ k : ℕ, p1Space α₀ β₀ hαβ (2 ^ (k + 1) - 1) ≤
      p1Space α₀ β₀ hαβ (2 ^ (k + 2) - 1) := fun k ↦ p1Space_dyadic_nested hαβ k
  obtain ⟨uStar, ⟨huStar, hminStar⟩, huniqStar⟩ :=
    existsUnique_tracking_minimizer (p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B)
      (p1ContinuousTarget α₀ β₀ κ_c c₀
        hαβ hκ hc₀ f yd) α hconv hK ⟨v₀, hv₀⟩ hα
  refine ⟨hlt, hnest, ⟨uStar, ⟨huStar, hminStar, ?_⟩, ?_⟩⟩
  · intro k
    let N := 2 ^ (k + 1) - 1
    have hcmin : 0 < cmin := p1CoercivityConst_pos hκ
    obtain ⟨p, hp, hminP, htend, hrate⟩ :=
      galerkinProjectedGradient_uniform_convergence
        (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
        (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
        (p1Space α₀ β₀ hαβ N) Bdual Cval hcmin
        (p1DirichletForm_coercive_explicit hαβ hκ hc₀)
        fdual yd hK hconv hu₀ hv₀ hα hγ hstep
    have hctrl : ‖uStar - p‖ ≤ C_ctrl * p1MeshSize α₀ β₀ N ^ 2 :=
      p1_optimal_control_l2_error_le hαβ hκ hc₀ B f yd hconv hv₀ hα N
        huStar hp hminStar hminP
    refine ⟨p, hp, hminP, htend, hrate, fun n ↦ ?_⟩
    calc ‖p1ProjectedGradient α₀ β₀ κ_c c₀ hαβ hκ hc₀
            B f yd α K γ u₀ N n - uStar‖
        ≤ ‖p1ProjectedGradient α₀ β₀ κ_c c₀ hαβ hκ hc₀
              B f yd α K γ u₀ N n - p‖ +
            ‖p - uStar‖ := norm_sub_le_norm_sub_add_norm_sub _ p uStar
      _ ≤ (ρ : ℝ) ^ n * E₀ + C_ctrl * p1MeshSize α₀ β₀ N ^ 2 := by
          rw [norm_sub_rev p uStar]
          exact add_le_add (hrate n) hctrl
  · rintro w ⟨hw, hminW, -⟩
    exact huniqStar w ⟨hw, hminW⟩

end OptimizationDynamics.OptimalControl.Elliptic
