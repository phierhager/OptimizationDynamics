/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.AugmentedLagrangian.Conic
import OptimizationDynamics.Convergence.ProximalPoint.Inexact

/-!
# Rockafellar's Method of Multipliers as inexact dual proximal point

This module formalizes [rockafellar1976]'s exact dual proximal point analysis of the conic
Method of Multipliers on arbitrary real Hilbert spaces `X` and `Y`:

* `dualNegObjective` and `dualNegSubdifferential`: the negative Lagrangian dual objective
  `μ ↦ -inf_{x ∈ s} (f x + ⟪μ, g x⟫)` on `dualEffectiveDomain K f g s ⊆ polarCone K` and its
  convex subdifferential.
* `rockafellar_dual_prox_of_exact_step`: if `xBar ∈ s` minimizes
  `conicAugmentedLagrangian ρ K f g · μ`
  on `s`, then `μBar := metricProjection (polarCone K) (μ + ρ • g xBar)` is the exact `ρ`-resolvent
  (proximal point) of `dualNegSubdifferential K f g s` at `μ`.
* `rockafellar_dual_prox_error_le`: **Rockafellar (1976) Proposition 6** error bound: for any
  `δ`-approximate minimizer `x'` of `conicAugmentedLagrangian ρ K f g · μ` on `s`,
  `‖μ' - μBar‖ ≤ Real.sqrt (2 * ρ * δ)` (so `δ ≤ ε ^ 2 / (2 * ρ)` gives `‖μ' - μBar‖ ≤ ε`).
* `rockafellar_alm_weak_convergence`: **Rockafellar (1976) Theorem 4** — weak
  dual convergence (and vanishing proximal residual) under summable tolerance `ε_n` (`∑ ε_n < ∞`)
  and penalty bounded below `0 < ρMin ≤ ρ n`, via `inexactProximalPoint_weak_convergence`.
* `rockafellar_alm_linear_rate`: **Rockafellar (1976) Theorem 5** — linear
  dual convergence under dual strong monotonicity `μ_s > 0` via
  `inexactProximalPoint_strongly_monotone_bound`.
* `rockafellar_alm_superlinear_rate`: **Rockafellar (1976) Theorem 5** —
  superlinear dual convergence when `ρ n → ∞` and relative error `ε n / ‖μ n - μStar‖ → 0`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section RockafellarDual

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The set of Lagrangian values `{f x + ⟪μ, g x⟫ | x ∈ s}` at multiplier `μ`. -/
def conicLagrangianValues (f : X → ℝ) (g : X → Y) (s : Set X) (μ : Y) : Set ℝ :=
  (fun x ↦ conicLagrangian f g x μ) '' s

/-- Effective domain of the conic Lagrangian dual function inside `polarCone K`. -/
def conicDualDomain (K : Set Y) (f : X → ℝ) (g : X → Y) (s : Set X) : Set Y :=
  {μ ∈ polarCone K | (conicLagrangianValues f g s μ).Nonempty ∧
    BddBelow (conicLagrangianValues f g s μ)}

/-- Negative dual objective `μ ↦ -(inf_{x ∈ s} (f x + ⟪μ, g x⟫))` on `conicDualDomain`.
Minimizing this convex function over `conicDualDomain` is equivalent to maximizing the concave
Lagrangian dual function over `polarCone K`. -/
noncomputable def dualNegObjective (f : X → ℝ) (g : X → Y) (s : Set X) (μ : Y) : ℝ :=
  -(sInf (conicLagrangianValues f g s μ))

/-- The convex subdifferential operator of `dualNegObjective` on `conicDualDomain`. -/
def dualNegSubdifferential (K : Set Y) (f : X → ℝ) (g : X → Y) (s : Set X) :
    SetValuedOperator Y :=
  subdifferentialOn (dualNegObjective f g s) (conicDualDomain K f g s)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Y] in
/-- Zeros of `dualNegSubdifferential` are exactly the global maximizers of the dual function
on `conicDualDomain`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem dualNegSubdifferential_mem_zeros_iff {K : Set Y} {f : X → ℝ} {g : X → Y} {s : Set X}
    {μStar : Y} :
    μStar ∈ (dualNegSubdifferential K f g s).zeros ↔
      μStar ∈ conicDualDomain K f g s ∧
        ∀ ν ∈ conicDualDomain K f g s,
          sInf (conicLagrangianValues f g s ν) ≤ sInf (conicLagrangianValues f g s μStar) := by
  change (0 : Y) ∈ subdifferentialOn (dualNegObjective f g s) (conicDualDomain K f g s) μStar ↔ _
  rw [zero_mem_subdifferentialOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ν _ ↦ ?_
  dsimp [dualNegObjective]
  constructor <;> intro h <;> linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Every saddle point `(xStar, μStar)` of `conicLagrangian f g` on `s ×ˢ polarCone K` yields a
zero `μStar` of `dualNegSubdifferential K f g s`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem dualNegSubdifferential_mem_zeros_of_saddle {K : Set Y} (hK : IsClosedConvexCone K)
    {f : X → ℝ} {g : X → Y} {s : Set X} {xStar : X} (hxStar : xStar ∈ s)
    {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar) :
    μStar ∈ (dualNegSubdifferential K f g s).zeros := by
  obtain ⟨hfeas, hcs, hmin⟩ := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
  have hval_star : sInf (conicLagrangianValues f g s μStar) = f xStar :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨f xStar, xStar, hxStar, by simp [conicLagrangian, hcs]⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx)
      (fun b hb ↦ ⟨f xStar, ⟨xStar, hxStar, by simp [conicLagrangian, hcs]⟩, hb⟩)
  refine dualNegSubdifferential_mem_zeros_iff.mpr ⟨⟨hμStar,
    ⟨f xStar, xStar, hxStar, by simp [conicLagrangian, hcs]⟩,
    ⟨f xStar, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩⟩, fun ν hν ↦ ?_⟩
  rw [hval_star]
  have hle : sInf (conicLagrangianValues f g s ν) ≤ conicLagrangian f g xStar ν :=
    csInf_le hν.2.2 ⟨xStar, hxStar, rfl⟩
  have hμx : ⟪ν, g xStar⟫_ℝ ≤ 0 := hν.1 _ hfeas
  dsimp [conicLagrangian] at hle
  linarith

omit [CompleteSpace X] in
/-- **Rockafellar exact dual proximal point identity.**
If `xBar ∈ s` minimizes `conicAugmentedLagrangian ρ K f g · μ` on `s` (`ρ > 0`), then
`μBar := metricProjection (polarCone K) (μ + ρ • g xBar)` lies in the `ρ`-resolvent of
`dualNegSubdifferential K f g s` at `μ` ([rockafellar1976], Proposition 6). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Proposition 6, ALM dual step equals dual proximal point"
    (relation := exact)]
theorem rockafellar_dual_prox_of_exact_step {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    {μ : Y} {xBar : X} (hxBar : xBar ∈ s)
    (hmin : IsMinOn (fun x ↦ conicAugmentedLagrangian ρ K f g x μ) s xBar) :
    let μBar := metricProjection (polarCone K) (μ + ρ • g xBar)
    μBar ∈ (dualNegSubdifferential K f g s).resolvent ρ μ := by
  intro μBar
  have hPpol_c := isClosedConvexCone_polar_cone K
  have hPpol := isMetricProjection_metricProjection hPpol_c.nonempty
    hPpol_c.isClosed.isComplete hPpol_c.convex
  have hμBar_pol : μBar ∈ polarCone K := metricProjection_polar_cone_mem _
  have hfo := conicALM_subproblem_first_order hK hρ hf hg hxBar hmin
  have hval_bar : sInf (conicLagrangianValues f g s μBar) = conicLagrangian f g xBar μBar :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨conicLagrangian f g xBar μBar, xBar, hxBar, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hfo x hx)
      (fun b hb ↦ ⟨conicLagrangian f g xBar μBar, ⟨xBar, hxBar, rfl⟩, hb⟩)
  have hdom_bar : μBar ∈ conicDualDomain K f g s :=
    ⟨hμBar_pol, ⟨_, xBar, hxBar, rfl⟩, ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hfo x hx⟩⟩
  rw [SetValuedOperator.mem_resolvent_iff hρ.ne']
  refine ⟨hdom_bar, fun ν hν ↦ ?_⟩
  dsimp [dualNegObjective]
  rw [hval_bar]
  have hinf_le : sInf (conicLagrangianValues f g s ν) ≤ conicLagrangian f g xBar ν :=
    csInf_le hν.2.2 ⟨xBar, hxBar, rfl⟩
  have hvi : ⟪(μ + ρ • g xBar) - μBar, ν - μBar⟫_ℝ ≤ 0 := hPpol.inner_sub_apply_le_zero _ hν.1
  have hvi' : ⟪ν - μBar, g xBar⟫_ℝ ≤ ⟪ρ⁻¹ • (μBar - μ), ν - μBar⟫_ℝ := by
    have hsplit : (μ + ρ • g xBar) - μBar = ρ • g xBar - (μBar - μ) := by abel
    rw [hsplit, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hvi
    rw [inner_smul_left, RCLike.conj_to_real]
    have hmul : ⟪g xBar, ν - μBar⟫_ℝ ≤ ρ⁻¹ * ⟪μBar - μ, ν - μBar⟫_ℝ := by
      rw [le_inv_mul_iff₀ hρ]; linarith
    rwa [real_inner_comm] at hmul
  have hneg_ip : ⟪ρ⁻¹ • (μ - μBar), ν - μBar⟫_ℝ = -⟪ρ⁻¹ • (μBar - μ), ν - μBar⟫_ℝ := by
    rw [show μ - μBar = -(μBar - μ) by abel, smul_neg, inner_neg_left]
  have hdiff_L : conicLagrangian f g xBar ν - conicLagrangian f g xBar μBar =
      ⟪ν - μBar, g xBar⟫_ℝ := by
    dsimp [conicLagrangian]; rw [inner_sub_left]; ring
  linarith

omit [CompleteSpace X] in
/-- **Rockafellar's Proposition 6 approximate dual proximal point error bound.**
If `xBar ∈ s` is an exact minimizer of `conicAugmentedLagrangian ρ K f g · μ` on `s`,
`μBar = metricProjection (polarCone K) (μ + ρ • g xBar)` is the exact dual proximal point, and
`x' ∈ s` is a `δ`-approximate minimizer
(`conicAugmentedLagrangian ρ K f g x' μ ≤ conicAugmentedLagrangian ρ K f g xBar μ + δ`),
then `μ' = metricProjection (polarCone K) (μ + ρ • g x')` satisfies
`‖μ' - μBar‖ ≤ Real.sqrt (2 * ρ * δ)` ([rockafellar1976], Proposition 6). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Proposition 6, Criterion (A) dual proximal error bound"
    (relation := exact)]
theorem rockafellar_dual_prox_error_le {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    {μ : Y} {xBar x' : X} (hxBar : xBar ∈ s) (hx' : x' ∈ s)
    (hmin : IsMinOn (fun x ↦ conicAugmentedLagrangian ρ K f g x μ) s xBar)
    (happrox : conicAugmentedLagrangian ρ K f g x' μ ≤
      conicAugmentedLagrangian ρ K f g xBar μ + δ) :
    let μBar := metricProjection (polarCone K) (μ + ρ • g xBar)
    let μ' := metricProjection (polarCone K) (μ + ρ • g x')
    ‖μ' - μBar‖ ^ 2 ≤ 2 * ρ * δ ∧ ‖μ' - μBar‖ ≤ Real.sqrt (2 * ρ * δ) := by
  intro μBar μ'
  have hμBar_pol : μBar ∈ polarCone K := metricProjection_polar_cone_mem _
  have hfo := conicALM_subproblem_first_order hK hρ hf hg hxBar hmin x' hx'
  have heq_bar := conicAugmentedLagrangian_eq_dual_step hK hρ f g xBar μ
  have hgap := conicAugmentedLagrangian_max_dual_gap hK hρ f g x' μ hμBar_pol
  dsimp [conicLagrangian] at hgap
  have hle : (2 * ρ)⁻¹ * ‖μ' - μBar‖ ^ 2 ≤ δ := by
    rw [norm_sub_rev μ' μBar]
    linarith
  have hsq : ‖μ' - μBar‖ ^ 2 ≤ 2 * ρ * δ := by
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * ρ)
    have h2ρ : 2 * ρ ≠ 0 := by positivity
    have hlhs : (2 * ρ) * ((2 * ρ)⁻¹ * ‖μ' - μBar‖ ^ 2) = ‖μ' - μBar‖ ^ 2 := by
      field_simp [h2ρ]
    linarith
  refine ⟨hsq, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (μ' - μBar))]
  exact Real.sqrt_le_sqrt hsq

omit [CompleteSpace X] in
/-- **Rockafellar's Theorem 4: weak dual convergence of the inexact conic Method of Multipliers.**
Given a maximally monotone dual subdifferential `dualNegSubdifferential K f g s` with a dual
solution, variable penalties `0 < ρMin ≤ ρ n`, exact dual proximal maps `J n`, and approximate
minimizers satisfying the Rockafellar Criterion (A) tolerance
`conicAugmentedLagrangian (ρ n) K f g (x n) (μ n) ≤ inf + (ε n)^2 / (2 * ρ n)` with
`Summable ε`:
1. `(μ n)` converges weakly in `Y` to a dual optimal multiplier `μLim`
   (`μLim ∈ (dualNegSubdifferential K f g s).zeros`).
2. `‖μ n - J n (μ n)‖ → 0` and `Metric.infDist (g (x n)) K → 0` ([rockafellar1976], Theorem 4). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Theorem 4, weak dual convergence under Criterion (A)"
    (relation := exact)]
theorem rockafellar_alm_weak_convergence {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ ε : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ : ∀ n, ρMin ≤ ρ n)
    (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    (hmax : (dualNegSubdifferential K f g s).IsMaximallyMonotone)
    (hzero : (dualNegSubdifferential K f g s).zeros.Nonempty)
    {J : ℕ → Y → Y} (hJ : ∀ n, (dualNegSubdifferential K f g s).IsResolvent (ρ n) (J n))
    {x : ℕ → X} {xBar : ℕ → X} {μ : ℕ → Y}
    (hx_mem : ∀ n, x n ∈ s) (hxBar_mem : ∀ n, xBar n ∈ s)
    (hmin_bar : ∀ n, IsMinOn (fun u ↦ conicAugmentedLagrangian (ρ n) K f g u (μ n)) s (xBar n))
    (happrox : ∀ n, conicAugmentedLagrangian (ρ n) K f g (x n) (μ n) ≤
      conicAugmentedLagrangian (ρ n) K f g (xBar n) (μ n) + (ε n) ^ 2 / (2 * ρ n))
    (hμ_upd : ∀ n, μ (n + 1) = metricProjection (polarCone K) (μ n + ρ n • g (x n))) :
    (∃ μLim ∈ (dualNegSubdifferential K f g s).zeros,
      Tendsto (fun n ↦ toWeakSpace ℝ Y (μ n)) atTop (𝓝 (toWeakSpace ℝ Y μLim))) ∧
      Tendsto (fun n ↦ ‖μ n - J n (μ n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (g (x n)) K) atTop (𝓝 0) := by
  have hρ_pos (n : ℕ) : 0 < ρ n := hρMin.trans_le (hρ n)
  have hprox_err (n : ℕ) : ‖μ (n + 1) - J n (μ n)‖ ≤ ε n := by
    have hbar_mem : metricProjection (polarCone K) (μ n + ρ n • g (xBar n)) ∈
        (dualNegSubdifferential K f g s).resolvent (ρ n) (μ n) :=
      rockafellar_dual_prox_of_exact_step hK (hρ_pos n) hf hg (hxBar_mem n) (hmin_bar n)
    have hbar_eq : J n (μ n) = metricProjection (polarCone K) (μ n + ρ n • g (xBar n)) :=
      hmax.isMonotone.eq_of_mem_resolvent (hρ_pos n).le (hJ n (μ n)) hbar_mem
    have hbd := (rockafellar_dual_prox_error_le hK (hρ_pos n) hf hg (hxBar_mem n) (hx_mem n)
      (hmin_bar n) (happrox n)).2
    have hsimp : 2 * ρ n * ((ε n) ^ 2 / (2 * ρ n)) = (ε n) ^ 2 := by
      have h2ρ : 2 * ρ n ≠ 0 := mul_ne_zero two_ne_zero (hρ_pos n).ne'
      field_simp [h2ρ, (hρ_pos n).ne']
    rw [hsimp, Real.sqrt_sq (hε0 n)] at hbd
    rwa [hμ_upd n, hbar_eq]
  obtain ⟨⟨μLim, hμLim, hw⟩, hres_tend⟩ :=
    inexactProximalPoint_weak_convergence hmax hzero hJ hρMin hρ hε0 hε hprox_err
  have hstep_tend : Tendsto (fun n ↦ ‖μ (n + 1) - μ n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hε.tendsto_atTop_zero.add hres_tend)
    calc ‖μ (n + 1) - μ n‖ = ‖(μ (n + 1) - J n (μ n)) + (J n (μ n) - μ n)‖ := by abel_nf
      _ ≤ ‖μ (n + 1) - J n (μ n)‖ + ‖J n (μ n) - μ n‖ := norm_add_le _ _
      _ ≤ ε n + ‖μ n - J n (μ n)‖ := by
          rw [norm_sub_rev (J n (μ n))]; exact add_le_add (hprox_err n) le_rfl
  have hfeas_tend : Tendsto (fun n ↦ Metric.infDist (g (x n)) K) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_)
      (by simpa using hstep_tend.const_mul ρMin⁻¹)
    exact (conicALM_inf_dist_le_dual_step hK (hρ_pos n) (hμ_upd n)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hρMin (hρ n)) (norm_nonneg _))
  exact ⟨⟨μLim, hμLim, hw⟩, hres_tend, hfeas_tend⟩

omit [CompleteSpace X] in
/-- **Rockafellar's Theorem 5 (linear rate):** when `dualNegSubdifferential K f g s` is
`α`-strongly monotone (`α > 0`, e.g. under dual quadratic growth) and `0 < ρMin ≤ ρ n`, the
inexact conic Method of Multipliers satisfies the explicit linear contraction and error-convolution
bound with factor `q = (1 + α * ρMin)⁻¹ < 1` ([rockafellar1976], Theorem 5). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Theorem 5, linear dual convergence under strong monotonicity"
    (relation := exact)]
theorem rockafellar_alm_linear_rate {K : Set Y} (hK : IsClosedConvexCone K)
    {α ρMin : ℝ} (hα : 0 < α) (hρMin : 0 < ρMin)
    {ρ ε : ℕ → ℝ} (hρ : ∀ n, ρMin ≤ ρ n) (hε0 : ∀ n, 0 ≤ ε n)
    {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    (hstrong : (dualNegSubdifferential K f g s).IsStronglyMonotone α)
    {μStar : Y} (hμStar : μStar ∈ (dualNegSubdifferential K f g s).zeros)
    {J : ℕ → Y → Y} (hJ : ∀ n, (dualNegSubdifferential K f g s).IsResolvent (ρ n) (J n))
    {x : ℕ → X} {xBar : ℕ → X} {μ : ℕ → Y}
    (hx_mem : ∀ n, x n ∈ s) (hxBar_mem : ∀ n, xBar n ∈ s)
    (hmin_bar : ∀ n, IsMinOn (fun u ↦ conicAugmentedLagrangian (ρ n) K f g u (μ n)) s (xBar n))
    (happrox : ∀ n, conicAugmentedLagrangian (ρ n) K f g (x n) (μ n) ≤
      conicAugmentedLagrangian (ρ n) K f g (xBar n) (μ n) + (ε n) ^ 2 / (2 * ρ n))
    (hμ_upd : ∀ n, μ (n + 1) = metricProjection (polarCone K) (μ n + ρ n • g (x n))) :
    let q := (1 + α * ρMin)⁻¹
    (∀ n, ‖μ (n + 1) - μStar‖ ≤ q * ‖μ n - μStar‖ + ε n) ∧
      (∀ N, ‖μ N - μStar‖ ≤ q ^ N * ‖μ 0 - μStar‖ + ∑ k ∈ range N, q ^ (N - 1 - k) * ε k) := by
  have hρ_pos (n : ℕ) : 0 < ρ n := hρMin.trans_le (hρ n)
  have hmono : (dualNegSubdifferential K f g s).IsMonotone := fun _ _ _ _ hu hv ↦
    le_trans (mul_nonneg hα.le (sq_nonneg _)) (hstrong hu hv)
  have hprox_err (n : ℕ) : ‖μ (n + 1) - J n (μ n)‖ ≤ ε n := by
    have hbar_mem := rockafellar_dual_prox_of_exact_step hK (hρ_pos n) hf hg (hxBar_mem n)
      (hmin_bar n)
    have hbar_eq : J n (μ n) = metricProjection (polarCone K) (μ n + ρ n • g (xBar n)) :=
      hmono.eq_of_mem_resolvent (hρ_pos n).le (hJ n (μ n)) hbar_mem
    have hbd := (rockafellar_dual_prox_error_le hK (hρ_pos n) hf hg (hxBar_mem n) (hx_mem n)
      (hmin_bar n) (happrox n)).2
    have hsimp : 2 * ρ n * ((ε n) ^ 2 / (2 * ρ n)) = (ε n) ^ 2 := by
      have h2ρ : 2 * ρ n ≠ 0 := mul_ne_zero two_ne_zero (hρ_pos n).ne'
      field_simp [h2ρ, (hρ_pos n).ne']
    rw [hsimp, Real.sqrt_sq (hε0 n)] at hbd
    rwa [hμ_upd n, hbar_eq]
  exact inexactProximalPoint_strongly_monotone_bound hstrong hα hJ hρMin hρ hμStar hprox_err

omit [CompleteSpace X] in
/-- **Rockafellar's Theorem 5 (superlinear dual convergence):** when
`dualNegSubdifferential K f g s` is `α`-strongly monotone (`α > 0`), the penalty schedule diverges
(`ρ n → ∞`), and the subproblem error satisfies `ε n ≤ η n * ‖μ n - μStar‖` with `η n → 0`, the
dual sequence converges **Q-superlinearly**: for every `c > 0`, eventually
`‖μ (n + 1) - μStar‖ ≤ c * ‖μ n - μStar‖` ([rockafellar1976], Theorem 5). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Theorem 5, superlinear dual convergence when penalty diverges"
    (relation := exact)]
theorem rockafellar_alm_superlinear_rate {K : Set Y} (hK : IsClosedConvexCone K)
    {α : ℝ} (hα : 0 < α)
    {ρ ε η : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n) (hρ_top : Tendsto ρ atTop atTop)
    (hε0 : ∀ n, 0 ≤ ε n) (hη_tend : Tendsto η atTop (𝓝 0))
    {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    (hstrong : (dualNegSubdifferential K f g s).IsStronglyMonotone α)
    {μStar : Y} (hμStar : μStar ∈ (dualNegSubdifferential K f g s).zeros)
    {J : ℕ → Y → Y} (hJ : ∀ n, (dualNegSubdifferential K f g s).IsResolvent (ρ n) (J n))
    {x : ℕ → X} {xBar : ℕ → X} {μ : ℕ → Y}
    (hx_mem : ∀ n, x n ∈ s) (hxBar_mem : ∀ n, xBar n ∈ s)
    (hmin_bar : ∀ n, IsMinOn (fun u ↦ conicAugmentedLagrangian (ρ n) K f g u (μ n)) s (xBar n))
    (happrox : ∀ n, conicAugmentedLagrangian (ρ n) K f g (x n) (μ n) ≤
      conicAugmentedLagrangian (ρ n) K f g (xBar n) (μ n) + (ε n) ^ 2 / (2 * ρ n))
    (hrel : ∀ n, ε n ≤ η n * ‖μ n - μStar‖)
    (hμ_upd : ∀ n, μ (n + 1) = metricProjection (polarCone K) (μ n + ρ n • g (x n))) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ‖μ (n + 1) - μStar‖ ≤ c * ‖μ n - μStar‖ := by
  have hmono : (dualNegSubdifferential K f g s).IsMonotone := fun _ _ _ _ hu hv ↦
    le_trans (mul_nonneg hα.le (sq_nonneg _)) (hstrong hu hv)
  have hstep_bd (n : ℕ) :
      ‖μ (n + 1) - μStar‖ ≤ ((1 + α * ρ n)⁻¹ + η n) * ‖μ n - μStar‖ := by
    have hbar_mem := rockafellar_dual_prox_of_exact_step hK (hρ_pos n) hf hg (hxBar_mem n)
      (hmin_bar n)
    have hbar_eq : J n (μ n) = metricProjection (polarCone K) (μ n + ρ n • g (xBar n)) :=
      hmono.eq_of_mem_resolvent (hρ_pos n).le (hJ n (μ n)) hbar_mem
    have hbd := (rockafellar_dual_prox_error_le hK (hρ_pos n) hf hg (hxBar_mem n) (hx_mem n)
      (hmin_bar n) (happrox n)).2
    have hsimp : 2 * ρ n * ((ε n) ^ 2 / (2 * ρ n)) = (ε n) ^ 2 := by
      have h2ρ : 2 * ρ n ≠ 0 := mul_ne_zero two_ne_zero (hρ_pos n).ne'
      field_simp [h2ρ, (hρ_pos n).ne']
    rw [hsimp, Real.sqrt_sq (hε0 n)] at hbd
    have hprox_err : ‖μ (n + 1) - J n (μ n)‖ ≤ ε n := by rwa [hμ_upd n, hbar_eq]
    have hfix : J n μStar = μStar := (hJ n).apply_eq_self_iff hmono (hρ_pos n) |>.mpr hμStar
    have hcontr : ‖J n (μ n) - μStar‖ ≤ (1 + α * ρ n)⁻¹ * ‖μ n - μStar‖ := by
      have h := (hJ n).contraction_of_strongMonotonicity hstrong (hρ_pos n).le hα.le (μ n) μStar
      rw [hfix, mul_comm (ρ n) α] at h
      exact h
    calc ‖μ (n + 1) - μStar‖ = ‖(μ (n + 1) - J n (μ n)) + (J n (μ n) - μStar)‖ := by abel_nf
      _ ≤ ‖μ (n + 1) - J n (μ n)‖ + ‖J n (μ n) - μStar‖ := norm_add_le _ _
      _ ≤ ε n + (1 + α * ρ n)⁻¹ * ‖μ n - μStar‖ := add_le_add hprox_err hcontr
      _ ≤ η n * ‖μ n - μStar‖ + (1 + α * ρ n)⁻¹ * ‖μ n - μStar‖ := add_le_add (hrel n) le_rfl
      _ = ((1 + α * ρ n)⁻¹ + η n) * ‖μ n - μStar‖ := by ring
  have hfactor : Tendsto (fun n ↦ (1 + α * ρ n)⁻¹ + η n) atTop (𝓝 0) := by
    have hdenom : Tendsto (fun n ↦ 1 + α * ρ n) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (hρ_top.const_mul_atTop hα)
    simpa using (tendsto_inv_atTop_zero.comp hdenom).add hη_tend
  intro c hc
  filter_upwards [hfactor.eventually (Iic_mem_nhds hc)] with n hn
  exact (hstep_bd n).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

end RockafellarDual

end OptimizationDynamics
