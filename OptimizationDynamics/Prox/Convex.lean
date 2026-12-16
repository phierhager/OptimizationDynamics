/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Resolvent
import OptimizationDynamics.Meta.Provenance

/-!
# Convex subdifferentials and proximal points

A real-valued function `f` on `s` represents the extended-real function equal to `f` on its
effective domain `s` and `+∞` elsewhere. Its subdifferential has empty values outside `s`.
The scaled proximal minimizers are exactly the fibers of the subdifferential resolvent.

## References

* [moreau1965], proximity and subdifferentials.
* [bauschke2017], subdifferentials and proximity operators.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The convex subdifferential of `f` extended by `+∞` outside `s`. -/
def subdifferentialOn (f : H → ℝ) (s : Set H) : SetValuedOperator H :=
  fun x ↦ {u | x ∈ s ∧ ∀ y ∈ s, f x + ⟪u, y - x⟫_ℝ ≤ f y}

/-- The objective defining a proximal point at center `z` and parameter `γ`. -/
noncomputable def proximalObjective (γ : ℝ) (f : H → ℝ) (z y : H) : ℝ :=
  f y + γ⁻¹ * ‖y - z‖ ^ 2 / 2

/-- The set of proximal minimizers over the effective domain `s`. -/
def proximalPoints (γ : ℝ) (f : H → ℝ) (s : Set H) (z : H) : Set H :=
  {x | x ∈ s ∧ IsMinOn (proximalObjective γ f z) s x}

variable {f : H → ℝ} {s : Set H} {γ : ℝ} {x z : H}

/-- **Global Fermat rule.** A zero in the existing subdifferential graph is exactly a feasible
global minimum. This equivalence uses the global supporting inequality and needs no convexity,
closedness, completeness, or differentiability assumption on the objective. -/
@[main_result, folklore]
theorem zero_mem_subdifferentialOn_iff :
    (0 : H) ∈ subdifferentialOn f s x ↔ x ∈ s ∧ IsMinOn f s x := by
  simp only [subdifferentialOn, mem_ofPred_eq, inner_zero_left, add_zero]
  rfl

/-- The subgradient inequalities imply monotonicity of the subdifferential graph. -/
theorem isMonotone_subdifferentialOn (f : H → ℝ) (s : Set H) :
    (subdifferentialOn f s).IsMonotone := by
  intro x y u v hu hv
  change x ∈ s ∧ (∀ y ∈ s, f x + ⟪u, y - x⟫_ℝ ≤ f y) at hu
  change y ∈ s ∧ (∀ x ∈ s, f y + ⟪v, x - y⟫_ℝ ≤ f x) at hv
  have hl := hu.2 y hv.1
  rw [← neg_sub x y, inner_neg_right] at hl
  rw [inner_sub_left]
  linarith [hv.2 x hu.1]

private theorem norm_sub_sq_center (x y z : H) :
    ‖y - z‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
  rw [show y - z = (x - z) + (y - x) by abel, norm_add_sq_real]

/-- **Proximity is the resolvent of the subdifferential.** For `γ > 0`, a minimizer of
`f + ‖· - z‖² / (2γ)` on the effective domain is a point in `(Id + γ ∂f)⁻¹ z` and conversely.
See [moreau1965] for proximity and subdifferentials. -/
@[main_result, cite moreau1965 "Proximity and subdifferentials" (relation := exact)]
theorem proximalPoints_eq_resolvent_subdifferentialOn (hf : ConvexOn ℝ s f) (hγ : 0 < γ) :
    proximalPoints γ f s z = (subdifferentialOn f s).resolvent γ z := by
  ext x
  rw [SetValuedOperator.mem_resolvent_iff hγ.ne']
  change (x ∈ s ∧ IsMinOn (proximalObjective γ f z) s x) ↔ x ∈ s ∧ _
  have hinner (y : H) : ⟪γ⁻¹ • (z - x), y - x⟫_ℝ = -γ⁻¹ * ⟪x - z, y - x⟫_ℝ := by
    rw [real_inner_smul_left, ← neg_sub x z, inner_neg_left, neg_mul, mul_neg]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    let d := y - x
    let θ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
    have hθ0 n : 0 < θ n := by dsimp [θ]; positivity
    have hθ1 n : θ n ≤ 1 := (div_le_one (by positivity)).mpr (by
      linarith [Nat.cast_nonneg (α := ℝ) n])
    have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (γ⁻¹ * ‖d‖ ^ 2 / 2)
    have hlim : Tendsto (fun n ↦ f y - f x + γ⁻¹ * ⟪x - z, d⟫_ℝ +
        (γ⁻¹ * ‖d‖ ^ 2 / 2) * θ n) atTop (𝓝 (f y - f x + γ⁻¹ * ⟪x - z, d⟫_ℝ)) := by
      simpa only [θ, mul_zero, add_zero] using hl.const_add (f y - f x + γ⁻¹ * ⟪x - z, d⟫_ℝ)
    have hineq : 0 ≤ f y - f x + γ⁻¹ * ⟪x - z, d⟫_ℝ := by
      refine ge_of_tendsto' hlim fun n ↦ ?_
      let a := θ n
      let y' := (1 - a) • x + a • y
      have hsum : 1 - a + a = 1 := sub_add_cancel _ _
      have h1 : 0 ≤ 1 - a := sub_nonneg.mpr (hθ1 n)
      have h2 : y' ∈ s := hf.1 hx hy h1 (hθ0 n).le hsum
      have hconv := hf.2 hx hy h1 (hθ0 n).le hsum
      change f y' ≤ (1 - a) * f x + a * f y at hconv
      have hq : ‖y' - z‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * a * ⟪x - z, d⟫_ℝ + a ^ 2 * ‖d‖ ^ 2 := by
        rw [show y' - z = (x - z) + a • d by dsimp [y', d]; module,
          norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hθ0 n).le, real_inner_smul_right]
        ring
      have hle : proximalObjective γ f z x ≤ proximalObjective γ f z y' := hmin h2
      simp only [proximalObjective, hq] at hle
      refine nonneg_of_mul_nonneg_right ?_ (hθ0 n)
      change 0 ≤ a * (f y - f x + γ⁻¹ * ⟪x - z, d⟫_ℝ + (γ⁻¹ * ‖d‖ ^ 2 / 2) * a)
      nlinarith only [hle, hconv]
    rw [hinner]
    linarith
  · rintro ⟨hx, hsub⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h := hsub y hy
    rw [hinner] at h
    change proximalObjective γ f z x ≤ proximalObjective γ f z y
    simp only [proximalObjective]
    rw [norm_sub_sq_center x y z]
    nlinarith only [h, mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg ‖y - x‖)]

/-- A zero proximal objective on the whole space has the identity as its
subdifferential resolvent, giving the ordinary gradient step. -/
theorem isResolvent_subdifferentialOn_zero (hγ : 0 < γ) :
    (subdifferentialOn (fun _ : H ↦ 0) univ).IsResolvent γ id := by
  intro z
  refine (SetValuedOperator.mem_resolvent_iff hγ.ne').mpr ?_
  simp [subdifferentialOn]

end OptimizationDynamics.Prox

namespace OptimizationDynamics

export Prox (subdifferentialOn proximalObjective proximalPoints zero_mem_subdifferentialOn_iff
  isMonotone_subdifferentialOn
  proximalPoints_eq_resolvent_subdifferentialOn isResolvent_subdifferentialOn_zero)

alias prox_eq_resolvent_subdifferential :=
  Prox.proximalPoints_eq_resolvent_subdifferentialOn

end OptimizationDynamics
