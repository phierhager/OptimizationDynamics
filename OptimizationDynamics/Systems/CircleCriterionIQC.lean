/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OptimizationDynamics.Systems.PassivitySmallGain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Circle criterion, integral quadratic constraints, and dynamic IQC filters

Formalizes absolute stability via the circle criterion (`25.08`), integral quadratic constraints
(`25.09`), and dynamic IQC filters (`25.10`) on arbitrary complete real Hilbert spaces
`H, H_ψ, U, Y, Z`:

- **`25.08` Circle criterion**: `InSector` time-varying sector condition, exact loop-transform
  equivalence to unit-ball contraction (`[khalil2002]`), continuous-time exponential stability
  circle criterion (`[khalil2002]`), and discrete-time exponential stability circle criterion.
- **`25.09` Integral quadratic constraints (IQC)**: finite-horizon hard IQCs and discrete IQCs;
  canonical sector, bounded-gain, and passivity IQC examples; hard-IQC robust `L²` stability and
  exponential decay theorem; and quadratic homotopy scaling theorem (`[megretski1997]`).
- **`25.10` Dynamic IQC filters**: state-space dynamic IQC multipliers `DynamicIQCMultiplier`,
  augmented plant-filter interconnection `LTISystem.augmentFilter`, exact state-space dissipation
  LMI equivalence, dynamic hard-IQC robust stability, and conic multiplier composition.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

variable {H Hψ Hψ₁ Hψ₂ U Y Z Z₁ Z₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Hψ] [InnerProductSpace ℝ Hψ] [CompleteSpace Hψ]
  [NormedAddCommGroup Hψ₁] [InnerProductSpace ℝ Hψ₁] [CompleteSpace Hψ₁]
  [NormedAddCommGroup Hψ₂] [InnerProductSpace ℝ Hψ₂] [CompleteSpace Hψ₂]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Z₁] [InnerProductSpace ℝ Z₁] [CompleteSpace Z₁]
  [NormedAddCommGroup Z₂] [InnerProductSpace ℝ Z₂] [CompleteSpace Z₂]

/-! ### `25.08` Circle criterion -/

/-- Time-varying sector condition `[k₁, k₂]` on a real inner product space `U`:
`⟪φ t y - k₁ • y, φ t y - k₂ • y⟫_ℝ ≤ 0` for all `t : ℝ` and `y : U`. -/
def InSector {U₀ : Type*} [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀]
    (φ : ℝ → U₀ → U₀) (k₁ k₂ : ℝ) : Prop :=
  ∀ (t : ℝ) (y : U₀), ⟪φ t y - k₁ • y, φ t y - k₂ • y⟫_ℝ ≤ 0

omit [CompleteSpace U] in
/-- **Sector loop-transformation equivalence (`25.08`, `[khalil2002]`).**
For any `k₁ < k₂`, letting `c = (k₁ + k₂) / 2` and `r = (k₂ - k₁) / 2 > 0`, a time-varying
nonlinearity `φ : ℝ → U → U` lies in sector `[k₁, k₂]` if and only if the loop-transformed
nonlinearity `ψ t y = r⁻¹ • (φ t y - c • y)` satisfies the unit-norm contraction bound
`‖ψ t y‖ ≤ ‖y‖` for all `t : ℝ` and `y : U`.
This differs from `[khalil2002]` by operating on arbitrary real inner product spaces `U`. -/
@[main_result, cite khalil2002 "Chapter 7, Sector condition loop transformation"
    (relation := adapted)]
theorem sector_loop_transform_iff (φ : ℝ → U → U) {k₁ k₂ : ℝ} (hk : k₁ < k₂) :
    let c : ℝ := (k₁ + k₂) / 2
    let r : ℝ := (k₂ - k₁) / 2
    InSector φ k₁ k₂ ↔ ∀ (t : ℝ) (y : U), ‖r⁻¹ • (φ t y - c • y)‖ ≤ ‖y‖ := by
  intro c r
  have hr : 0 < r := by dsimp [r]; linarith
  have hident (t : ℝ) (y : U) :
      ⟪φ t y - k₁ • y, φ t y - k₂ • y⟫_ℝ = ‖φ t y - c • y‖ ^ 2 - r ^ 2 * ‖y‖ ^ 2 := by
    have h1 : φ t y - k₁ • y = (φ t y - c • y) + r • y := by
      have : -k₁ = -c + r := by dsimp [c, r]; ring
      rw [sub_eq_add_neg, ← neg_smul, this, add_smul, ← add_assoc, neg_smul, ← sub_eq_add_neg]
    have h2 : φ t y - k₂ • y = (φ t y - c • y) - r • y := by
      have : -k₂ = -c - r := by dsimp [c, r]; ring
      rw [sub_eq_add_neg, ← neg_smul, this, sub_smul, ← add_sub_assoc, neg_smul, ← sub_eq_add_neg]
    rw [h1, h2, inner_add_left,
      inner_sub_right (φ t y - c • y) (φ t y - c • y) (r • y),
      inner_sub_right (r • y) (φ t y - c • y) (r • y),
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm y (φ t y - c • y)]
    ring
  refine forall_congr' fun t ↦ forall_congr' fun y ↦ ?_
  rw [hident t y]
  have hnorm : ‖r⁻¹ • (φ t y - c • y)‖ = r⁻¹ * ‖φ t y - c • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
  rw [hnorm]
  constructor
  · intro h
    have hsq : ‖φ t y - c • y‖ ^ 2 ≤ (r * ‖y‖) ^ 2 := by
      rw [mul_pow]; linarith
    have hle : ‖φ t y - c • y‖ ≤ r * ‖y‖ := le_of_sq_le_sq hsq (by positivity)
    have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hr).le
    rwa [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at this
  · intro h
    have hle : ‖φ t y - c • y‖ ≤ r * ‖y‖ := by
      have := mul_le_mul_of_nonneg_left h hr.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at hsq
    linarith

private lemma hasDerivAt_quad_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP_sa : IsSelfAdjoint P)
    {x : ℝ → E} {v : E} {s : ℝ} (hxd : HasDerivAt x v s) :
    HasDerivAt (fun r ↦ ⟪x r, P (x r)⟫_ℝ) (2 * ⟪P (x s), v⟫_ℝ) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hxd ⊢
  have hcont : Tendsto (fun t : ℝ ↦ P (x (s + t))) (𝓝[≠] 0) (𝓝 (P (x s))) := by
    have hx_cont : ContinuousAt x s := (hasDerivAt_iff_tendsto_slope_zero.mpr hxd).continuousAt
    have hadd : Tendsto (fun t : ℝ ↦ s + t) (𝓝[≠] 0) (𝓝 s) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := s)).add hid
    exact (P.continuous.continuousAt.comp hx_cont).tendsto.comp hadd
  have hrew : (fun t : ℝ ↦ t⁻¹ • (⟪x (s + t), P (x (s + t))⟫_ℝ - ⟪x s, P (x s)⟫_ℝ)) =
      fun t : ℝ ↦ ⟪t⁻¹ • (x (s + t) - x s), P (x (s + t))⟫_ℝ +
        ⟪P (x s), t⁻¹ • (x (s + t) - x s)⟫_ℝ := by
    funext t
    have hsym : ⟪x s, P (x (s + t))⟫_ℝ = ⟪P (x s), x (s + t)⟫_ℝ := by
      have := ContinuousLinearMap.adjoint_inner_right P (x s) (x (s + t))
      rw [show P.adjoint = P from hP_sa] at this
      exact this
    have hsym0 : ⟪x s, P (x s)⟫_ℝ = ⟪P (x s), x s⟫_ℝ := by
      have := ContinuousLinearMap.adjoint_inner_right P (x s) (x s)
      rw [show P.adjoint = P from hP_sa] at this
      exact this
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, hsym,
      hsym0, smul_eq_mul]
    ring
  rw [hrew]
  have hlim : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (x (s + t) - x s), P (x (s + t))⟫_ℝ +
        ⟪P (x s), t⁻¹ • (x (s + t) - x s)⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (⟪v, P (x s)⟫_ℝ + ⟪P (x s), v⟫_ℝ)) :=
    (hxd.inner hcont).add (tendsto_const_nhds.inner hxd)
  rwa [real_inner_comm (P (x s)) v, ← two_mul] at hlim

omit [CompleteSpace U] in
/-- **Continuous-time circle criterion (`25.08`, `[khalil2002]`).**
Consider the LTI feedback loop `x'(t) = A x(t) - B φ(t, C x(t))` on an arbitrary complete real
Hilbert space `H` with output space `U`, where `φ : ℝ → U → U` lies in sector `[k₁, k₂]`
(`InSector φ k₁ k₂`). Suppose there exist a self-adjoint operator `P : H →L[ℝ] H`,
coercivity constant `c > 0`, margin `ε > 0`, and multiplier `τ ≥ 0` satisfying
`c ‖x‖² ≤ ⟪x, P x⟫_ℝ` and the circle-criterion LMI
`⟪x, (A† P + P A) x⟫ - 2 ⟪P x, B u⟫ + 2 τ ⟪u - k₁ C x, k₂ C x - u⟫ ≤ -ε ‖x‖²`
for all `(x, u) ∈ H × U`. Then every differentiable solution `x : ℝ → H` decays exponentially:
`‖x t‖ ≤ √(‖P‖ / c) * exp (-(ε / (2 * ‖P‖)) * t) * ‖x 0‖` for all `t ≥ 0`.
This differs from `[khalil2002]` by working on arbitrary complete real Hilbert spaces `H, U`. -/
@[main_result, cite khalil2002 "Theorem 7.1 (Circle criterion)" (relation := adapted)]
theorem circle_criterion_exponential_stability (sys : LTISystem H U U)
    {φ : ℝ → U → U} {k₁ k₂ c ε τ : ℝ}
    (hsec : InSector φ k₁ k₂)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P)
    (hc : 0 < c) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ)
    (hlmi : ∀ (x : H) (u : U),
      ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ - 2 * ⟪P x, sys.B u⟫_ℝ +
        2 * τ * ⟪u - k₁ • sys.C x, k₂ • sys.C x - u⟫_ℝ ≤ -ε * ‖x‖ ^ 2)
    {x : ℝ → H} (hxd : ∀ t : ℝ, HasDerivAt x (sys.A (x t) - sys.B (φ t (sys.C (x t)))) t) :
    ∀ t ≥ 0,
      ‖x t‖ ≤ Real.sqrt (‖P‖ / c) * Real.exp (-(ε / (2 * ‖P‖)) * t) * ‖x 0‖ := by
  intro t ht
  by_cases hx0 : x 0 = 0
  · by_cases hsub : Subsingleton H
    · have : x t = 0 := Subsingleton.elim _ _
      simp [this]
    · have hP_pos : 0 < ‖P‖ := by
        by_contra hle; push Not at hle
        have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
        have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
        obtain ⟨v, hv⟩ := exists_ne (0 : H)
        have h1 := hcoer v
        rw [hP0, zero_apply, inner_zero_right] at h1
        exact not_lt_of_ge h1 (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv)))
      let α : ℝ := ε / (2 * ‖P‖)
      let g : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ
      have hV_deriv (s : ℝ) : HasDerivAt (fun r ↦ ⟪x r, P (x r)⟫_ℝ)
          (2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ) s :=
        hasDerivAt_quad_form hP_sa (hxd s)
      have hV_le (s : ℝ) :
          2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ ≤
            -2 * α * ⟪x s, P (x s)⟫_ℝ := by
        have hl := hlmi (x s) (φ s (sys.C (x s)))
        have hsnn : 0 ≤ ⟪φ s (sys.C (x s)) - k₁ • sys.C (x s),
            k₂ • sys.C (x s) - φ s (sys.C (x s))⟫_ℝ := by
          have := hsec s (sys.C (x s))
          rw [← neg_sub (φ s (sys.C (x s))) (k₂ • sys.C (x s)), inner_neg_right]
          linarith
        have hident : 2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ =
            ⟪x s, (sys.A.adjoint.comp P + P.comp sys.A) (x s)⟫_ℝ -
              2 * ⟪P (x s), sys.B (φ s (sys.C (x s)))⟫_ℝ := by
          rw [inner_sub_right]
          simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
          have h1 : ⟪P (x s), sys.A (x s)⟫_ℝ = ⟪x s, sys.A.adjoint (P (x s))⟫_ℝ := by
            rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
          have h2 : ⟪P (x s), sys.A (x s)⟫_ℝ = ⟪x s, P (sys.A (x s))⟫_ℝ := by
            have := ContinuousLinearMap.adjoint_inner_right P (x s) (sys.A (x s))
            rw [show P.adjoint = P from hP_sa] at this
            exact this.symm
          linarith
        have hP_bd : ⟪x s, P (x s)⟫_ℝ ≤ ‖P‖ * ‖x s‖ ^ 2 :=
          (real_inner_le_norm _ _).trans (by
            have := mul_le_mul_of_nonneg_left (P.le_opNorm (x s)) (norm_nonneg (x s))
            linarith)
        have hrate : 2 * α * ⟪x s, P (x s)⟫_ℝ ≤ ε * ‖x s‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hP_bd (by positivity : 0 ≤ 2 * α)
          have heq : 2 * α * (‖P‖ * ‖x s‖ ^ 2) = ε * ‖x s‖ ^ 2 := by
            dsimp [α]; field_simp [hP_pos.ne']
          linarith
        nlinarith
      have hgd : ∀ s : ℝ, deriv g s ≤ 0 := fun s ↦ by
        have he : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * α * r))
            (2 * α * Real.exp (2 * α * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * α)).exp
        have hd : HasDerivAt g
            (2 * α * Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ +
              Real.exp (2 * α * s) * (2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ))
            s := he.mul (hV_deriv s)
        rw [hd.deriv]
        have h := hV_le s
        have hexp : 0 < Real.exp (2 * α * s) := Real.exp_pos _
        nlinarith
      have hg_diff : Differentiable ℝ g := fun s ↦ by
        have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (2 * α * r)) s := by fun_prop
        exact he.mul (hV_deriv s).differentiableAt
      have hg_anti : Antitone g := antitone_of_deriv_nonpos hg_diff hgd
      have hg_le : g t ≤ g 0 := hg_anti ht
      simp only [g, hx0, map_zero, inner_zero_right, mul_zero] at hg_le
      have hc0 : c * ‖x t‖ ^ 2 ≤ 0 := by
        have h2 : ⟪x t, P (x t)⟫_ℝ ≤ 0 :=
          nonpos_of_mul_nonpos_right hg_le (Real.exp_pos _)
        exact (hcoer _).trans h2
      have hsq0 : ‖x t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hc0 hc
      have hx0' : ‖x t‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x t)]) (norm_nonneg _)
      simp [hx0', hx0]
  · have hP_pos : 0 < ‖P‖ := by
      by_contra hle; push Not at hle
      have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
      have h1 := hcoer (x 0)
      rw [hP0, zero_apply, inner_zero_right] at h1
      exact not_lt_of_ge h1 (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx0)))
    let α : ℝ := ε / (2 * ‖P‖)
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ
    have hV_deriv (s : ℝ) : HasDerivAt (fun r ↦ ⟪x r, P (x r)⟫_ℝ)
        (2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ) s :=
      hasDerivAt_quad_form hP_sa (hxd s)
    have hV_le (s : ℝ) :
        2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ ≤
          -2 * α * ⟪x s, P (x s)⟫_ℝ := by
      have hl := hlmi (x s) (φ s (sys.C (x s)))
      have hsnn : 0 ≤ ⟪φ s (sys.C (x s)) - k₁ • sys.C (x s),
          k₂ • sys.C (x s) - φ s (sys.C (x s))⟫_ℝ := by
        have := hsec s (sys.C (x s))
        rw [← neg_sub (φ s (sys.C (x s))) (k₂ • sys.C (x s)), inner_neg_right]
        linarith
      have hident : 2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ =
          ⟪x s, (sys.A.adjoint.comp P + P.comp sys.A) (x s)⟫_ℝ -
            2 * ⟪P (x s), sys.B (φ s (sys.C (x s)))⟫_ℝ := by
        rw [inner_sub_right]
        simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
        have h1 : ⟪P (x s), sys.A (x s)⟫_ℝ = ⟪x s, sys.A.adjoint (P (x s))⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        have h2 : ⟪P (x s), sys.A (x s)⟫_ℝ = ⟪x s, P (sys.A (x s))⟫_ℝ := by
          have := ContinuousLinearMap.adjoint_inner_right P (x s) (sys.A (x s))
          rw [show P.adjoint = P from hP_sa] at this
          exact this.symm
        linarith
      have hP_bd : ⟪x s, P (x s)⟫_ℝ ≤ ‖P‖ * ‖x s‖ ^ 2 :=
        (real_inner_le_norm _ _).trans (by
          have := mul_le_mul_of_nonneg_left (P.le_opNorm (x s)) (norm_nonneg (x s))
          linarith)
      have hrate : 2 * α * ⟪x s, P (x s)⟫_ℝ ≤ ε * ‖x s‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hP_bd (by positivity : 0 ≤ 2 * α)
        have heq : 2 * α * (‖P‖ * ‖x s‖ ^ 2) = ε * ‖x s‖ ^ 2 := by
          dsimp [α]; field_simp [hP_pos.ne']
        linarith
      nlinarith
    have hgd : ∀ s : ℝ, deriv g s ≤ 0 := fun s ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * α * r))
          (2 * α * Real.exp (2 * α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * α)).exp
      have hd : HasDerivAt g
          (2 * α * Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ +
            Real.exp (2 * α * s) * (2 * ⟪P (x s), sys.A (x s) - sys.B (φ s (sys.C (x s)))⟫_ℝ))
          s := he.mul (hV_deriv s)
      rw [hd.deriv]
      have h := hV_le s
      have hexp : 0 < Real.exp (2 * α * s) := Real.exp_pos _
      nlinarith
    have hg_diff : Differentiable ℝ g := fun s ↦ by
      have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (2 * α * r)) s := by fun_prop
      exact he.mul (hV_deriv s).differentiableAt
    have hg_le : g t ≤ g 0 := antitone_of_deriv_nonpos hg_diff hgd ht
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_le
    have hP0_bd : ⟪x 0, P (x 0)⟫_ℝ ≤ ‖P‖ * ‖x 0‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        have := mul_le_mul_of_nonneg_left (P.le_opNorm (x 0)) (norm_nonneg (x 0))
        linarith)
    have hsq : ‖x t‖ ^ 2 ≤ (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x 0‖ ^ 2 := by
      have h1 : c * ‖x t‖ ^ 2 ≤ Real.exp (-2 * α * t) * (‖P‖ * ‖x 0‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left (hg_le.trans hP0_bd)
          (Real.exp_pos (-2 * α * t)).le
        rw [← mul_assoc, ← Real.exp_add, show -2 * α * t + 2 * α * t = 0 by ring,
          Real.exp_zero, one_mul] at hmul
        exact (hcoer (x t)).trans hmul
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
      linarith [show c⁻¹ * (Real.exp (-2 * α * t) * (‖P‖ * ‖x 0‖ ^ 2)) =
        (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x 0‖ ^ 2 by ring]
    have hrhs : (Real.sqrt (‖P‖ / c) * Real.exp (-α * t) * ‖x 0‖) ^ 2 =
        (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x 0‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le), ← Real.exp_nat_mul]
      ring_nf
    exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)

omit [CompleteSpace H] [CompleteSpace U] in
/-- **Discrete-time circle criterion (`25.08`, `[khalil2002]`).**
For any discrete-time feedback loop `x_{k+1} = A x_k - B φ(k, C x_k)` with sector-bounded
nonlinearity `InSector φ k₁ k₂`, if a coercive self-adjoint `P : H →L[ℝ] H` satisfies
`c ‖x‖² ≤ ⟪x, P x⟫_ℝ` and the discrete circle-criterion LMI
`⟪A x - B u, P (A x - B u)⟫ - ⟪x, P x⟫ + 2 τ ⟪u - k₁ C x, k₂ C x - u⟫ ≤ -ε ‖x‖²`
with `c > 0`, `ε > 0`, `τ ≥ 0`, then `‖x k‖ ≤ √(‖P‖ / c) * r ^ k * ‖x 0‖` for `r < 1`.
This differs from `[khalil2002]` by operating on arbitrary complete real Hilbert spaces `H, U`. -/
@[main_result, cite khalil2002 "Chapter 7, Discrete-time circle criterion" (relation := adapted)]
theorem circle_criterion_discrete_exponential_stability (sys : LTISystem H U U)
    {φ : ℝ → U → U} {k₁ k₂ c ε τ : ℝ}
    (hsec : InSector φ k₁ k₂)
    {P : H →L[ℝ] H} (hc : 0 < c) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ)
    (hlmi : ∀ (x : H) (u : U),
      ⟪sys.A x - sys.B u, P (sys.A x - sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ +
        2 * τ * ⟪u - k₁ • sys.C x, k₂ • sys.C x - u⟫_ℝ ≤ -ε * ‖x‖ ^ 2)
    {x : ℕ → H} (hstep : ∀ k : ℕ, x (k + 1) = sys.A (x k) - sys.B (φ (k : ℝ) (sys.C (x k)))) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖x k‖ ≤ Real.sqrt (‖P‖ / c) * r ^ k * ‖x 0‖ := by
  by_cases hsub : Subsingleton H
  · refine ⟨1 / 2, by norm_num, by norm_num, fun k ↦ ?_⟩
    have : x k = 0 := Subsingleton.elim _ _
    simp [this]
  have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  have hP_pos : 0 < ‖P‖ := by
    by_contra hle; push Not at hle
    have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h1 := hcoer v
    rw [hP0, zero_apply, inner_zero_right] at h1
    exact not_lt_of_ge h1 (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have hP_le (v : H) : ⟪v, P v⟫_ℝ ≤ ‖P‖ * ‖v‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg v)
      linarith)
  let θ : ℝ := max (1 - ε / ‖P‖) (1 / 4)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ1 : θ < 1 := max_lt (by linarith [div_pos hε hP_pos]) (by norm_num)
  have hdec (k : ℕ) : ⟪x (k + 1), P (x (k + 1))⟫_ℝ ≤ θ * ⟪x k, P (x k)⟫_ℝ := by
    rw [hstep k]
    have hl := hlmi (x k) (φ (k : ℝ) (sys.C (x k)))
    have hsnn : 0 ≤ ⟪φ (k : ℝ) (sys.C (x k)) - k₁ • sys.C (x k),
        k₂ • sys.C (x k) - φ (k : ℝ) (sys.C (x k))⟫_ℝ := by
      have := hsec (k : ℝ) (sys.C (x k))
      rw [← neg_sub (φ (k : ℝ) (sys.C (x k))) (k₂ • sys.C (x k)), inner_neg_right]
      linarith
    have h1 : (ε / ‖P‖) * ⟪x k, P (x k)⟫_ℝ ≤ ε * ‖x k‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (hP_le (x k)) (div_pos hε hP_pos).le
      have heq : (ε / ‖P‖) * (‖P‖ * ‖x k‖ ^ 2) = ε * ‖x k‖ ^ 2 := by field_simp [hP_pos.ne']
      linarith
    have h2 : ⟪sys.A (x k) - sys.B (φ (k : ℝ) (sys.C (x k))),
        P (sys.A (x k) - sys.B (φ (k : ℝ) (sys.C (x k))))⟫_ℝ ≤
        (1 - ε / ‖P‖) * ⟪x k, P (x k)⟫_ℝ := by nlinarith
    have hnn : 0 ≤ ⟪x k, P (x k)⟫_ℝ := (by positivity : 0 ≤ c * ‖x k‖ ^ 2).trans (hcoer _)
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  have hiter (k : ℕ) : ⟪x k, P (x k)⟫_ℝ ≤ θ ^ k * ⟪x 0, P (x 0)⟫_ℝ := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ⟪x (k + 1), P (x (k + 1))⟫_ℝ
          ≤ θ * ⟪x k, P (x k)⟫_ℝ := hdec k
        _ ≤ θ * (θ ^ k * ⟪x 0, P (x 0)⟫_ℝ) := mul_le_mul_of_nonneg_left ih hθ0.le
        _ = θ ^ (k + 1) * ⟪x 0, P (x 0)⟫_ℝ := by rw [pow_succ']; ring
  let r : ℝ := Real.sqrt θ
  refine ⟨r, Real.sqrt_pos.mpr hθ0, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hθ1),
    fun k ↦ ?_⟩
  have hsq : ‖x k‖ ^ 2 ≤ (‖P‖ / c) * (r ^ k) ^ 2 * ‖x 0‖ ^ 2 := by
    have hr2 : (r ^ k) ^ 2 = θ ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hθ0.le]
    rw [hr2]
    have h1 : c * ‖x k‖ ^ 2 ≤ θ ^ k * (‖P‖ * ‖x 0‖ ^ 2) :=
      (hcoer _).trans ((hiter k).trans (mul_le_mul_of_nonneg_left (hP_le _)
        (pow_nonneg hθ0.le k)))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    linarith [show c⁻¹ * (θ ^ k * (‖P‖ * ‖x 0‖ ^ 2)) = (‖P‖ / c) * θ ^ k * ‖x 0‖ ^ 2 by ring]
  have hrhs : (Real.sqrt (‖P‖ / c) * r ^ k * ‖x 0‖) ^ 2 = (‖P‖ / c) * (r ^ k) ^ 2 * ‖x 0‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le)]
  exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)

/-! ### `25.09` Integral quadratic constraints (IQC) -/

/-- Finite-horizon hard integral quadratic constraint (IQC) satisfied by signals `(v, w)`
with respect to a quadratic integrand `q : Y → U → ℝ`. -/
def SatisfiesHardIQC (q : Y → U → ℝ) (v : ℝ → Y) (w : ℝ → U) : Prop :=
  ∀ T ≥ 0, 0 ≤ ∫ τ in (0 : ℝ)..T, q (v τ) (w τ)

/-- Sector quadratic form `q(v, w) = ⟪w - k₁ v, k₂ v - w⟫_ℝ`. -/
def sectorQuadForm (k₁ k₂ : ℝ) (v : U) (w : U) : ℝ :=
  ⟪w - k₁ • v, k₂ • v - w⟫_ℝ

/-- Bounded-gain quadratic form `q(v, w) = γ² ‖v‖² - ‖w‖²`. -/
def boundedGainQuadForm (γ : ℝ) (v : Y) (w : U) : ℝ :=
  γ ^ 2 * ‖v‖ ^ 2 - ‖w‖ ^ 2

/-- Passivity quadratic form `q(v, w) = ⟪v, w⟫_ℝ`. -/
def passiveQuadForm (v : U) (w : U) : ℝ :=
  ⟪v, w⟫_ℝ

omit [CompleteSpace H] [CompleteSpace U] [CompleteSpace Y] [InnerProductSpace ℝ Y] in
/-- **Canonical hard IQC examples (`25.09`, `[megretski1997]`).**
1. Every memoryless sector-bounded nonlinearity `InSector φ k₁ k₂` satisfies the hard sector IQC
   `SatisfiesHardIQC (sectorQuadForm k₁ k₂) v (fun τ ↦ φ τ (v τ))`.
2. Every continuous signal pair obeying `HasFiniteL2GainOn v w γ 0` satisfies the hard
   bounded-gain IQC `SatisfiesHardIQC (boundedGainQuadForm γ) v w`.
3. Every passive LTI system with `V x₀ = 0` satisfies the hard passivity IQC
   `SatisfiesHardIQC passiveQuadForm u (sys.output x₀ u)`.
This differs from `[megretski1997]` by working on arbitrary real Hilbert spaces `H, U, Y`. -/
@[main_result, cite megretski1997 "Section III (Library of IQC multipliers)"
    (relation := adapted)]
theorem iqc_sector_gain_passivity_examples :
    (∀ (φ : ℝ → U → U) (k₁ k₂ : ℝ) (v : ℝ → U),
      InSector φ k₁ k₂ → SatisfiesHardIQC (sectorQuadForm k₁ k₂) v (fun τ ↦ φ τ (v τ))) ∧
    (∀ (v : ℝ → Y) (w : ℝ → U) (γ : ℝ), Continuous v → Continuous w →
      HasFiniteL2GainOn v w γ 0 → SatisfiesHardIQC (boundedGainQuadForm γ) v w) ∧
    (∀ (sys : LTISystem H U U) (V : H → ℝ) (x₀ : H) (u : ℝ → U),
      IsPassive sys V → V x₀ = 0 → Continuous u →
      SatisfiesHardIQC passiveQuadForm u (sys.output x₀ u)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ k₁ k₂ v hsec T hT
    refine intervalIntegral.integral_nonneg hT fun τ _ ↦ ?_
    have := hsec τ (v τ)
    dsimp only [sectorQuadForm]
    rw [← neg_sub (φ τ (v τ)) (k₂ • v τ), inner_neg_right]
    linarith
  · intro v w γ hv hw hgain T hT
    have h1 := hgain.2.2 T hT
    simp only [add_zero] at h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    dsimp only [l2NormOn] at hsq
    rw [mul_pow,
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)] at hsq
    have hi1 : IntervalIntegrable (fun τ ↦ γ ^ 2 * ‖v τ‖ ^ 2) volume 0 T :=
      (continuous_const.mul (hv.norm.pow 2)).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (fun τ ↦ ‖w τ‖ ^ 2) volume 0 T :=
      (hw.norm.pow 2).intervalIntegrable 0 T
    dsimp only [boundedGainQuadForm]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    linarith
  · intro sys V x₀ u hp hVx₀ hu T hT
    have hd := hp.2.2 x₀ u hu T hT
    rw [hVx₀, sub_zero] at hd
    exact (hp.1 _).trans hd

omit [CompleteSpace H] [CompleteSpace U] [CompleteSpace Y] in
/-- **Hard-IQC robust stability theorem (`25.09`, `[megretski1997]`).**
Consider an LTI system `sys : LTISystem H U Y` in feedback with a perturbation producing
continuous signal `w : ℝ → U` under external disturbance `r : ℝ → U` (`u = w + r`), where
`(y, w)` satisfies the hard IQC `SatisfiesHardIQC q y w`.
Suppose `sys` satisfies the strict `-q`-dissipation inequality with coercive storage `V`
(`c ‖x‖² ≤ V x`): `V(x(T)) - V(x₀) ≤ ∫_0^T (-q(y, w) - ε (‖x‖² + ‖w‖²) + κ ‖r‖²)`.
Then for every `T ≥ 0`, both the state and perturbation are uniformly `L²`-bounded by
`V x₀ + κ ∫_0^T ‖r‖²`, and `‖x T‖² ≤ (V x₀ + κ ∫_0^T ‖r‖²) / c`.
This differs from `[megretski1997]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite megretski1997 "Theorem 1 (IQC stability theorem)" (relation := adapted)]
theorem iqc_stability_dissipative (sys : LTISystem H U Y)
    {q : Y → U → ℝ} {V : H → ℝ} {c ε κ : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ V x)
    (x₀ : H) {u w r : ℝ → U} (hu : Continuous u) (hw : Continuous w) (hr : Continuous r)
    (hcont_x : Continuous (sys.state x₀ u))
    (hq_cont : Continuous fun τ ↦ q (sys.output x₀ u τ) (w τ))
    (hiqc : SatisfiesHardIQC q (sys.output x₀ u) w)
    (hdiss : ∀ T ≥ 0,
      V (sys.state x₀ u T) - V x₀ ≤
        ∫ τ in (0 : ℝ)..T,
          (-q (sys.output x₀ u τ) (w τ) - ε * (‖sys.state x₀ u τ‖ ^ 2 + ‖w τ‖ ^ 2) +
            κ * ‖r τ‖ ^ 2)) :
    ∀ T ≥ 0,
      ε * (∫ τ in (0 : ℝ)..T, (‖sys.state x₀ u τ‖ ^ 2 + ‖w τ‖ ^ 2)) ≤
        V x₀ + κ * (∫ τ in (0 : ℝ)..T, ‖r τ‖ ^ 2) ∧
      ‖sys.state x₀ u T‖ ^ 2 ≤ (V x₀ + κ * (∫ τ in (0 : ℝ)..T, ‖r τ‖ ^ 2)) / c := by
  have _ := hu
  intro T hT
  have hd := hdiss T hT
  have hqi := hiqc T hT
  have hi_q : IntervalIntegrable (fun τ ↦ -q (sys.output x₀ u τ) (w τ)) volume 0 T :=
    hq_cont.neg.intervalIntegrable 0 T
  have hi_xw : IntervalIntegrable
      (fun τ ↦ ε * (‖sys.state x₀ u τ‖ ^ 2 + ‖w τ‖ ^ 2)) volume 0 T :=
    (continuous_const.mul ((hcont_x.norm.pow 2).add (hw.norm.pow 2))).intervalIntegrable 0 T
  have hi_r : IntervalIntegrable (fun τ ↦ κ * ‖r τ‖ ^ 2) volume 0 T :=
    (continuous_const.mul (hr.norm.pow 2)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add (hi_q.sub hi_xw) hi_r,
    intervalIntegral.integral_sub hi_q hi_xw,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hd
  have hV_nn : 0 ≤ V (sys.state x₀ u T) :=
    (by positivity : 0 ≤ c * ‖sys.state x₀ u T‖ ^ 2).trans (hcoer _)
  have hint_nn : 0 ≤ ε * (∫ τ in (0 : ℝ)..T, (‖sys.state x₀ u τ‖ ^ 2 + ‖w τ‖ ^ 2)) :=
    mul_nonneg hε.le (intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity)
  constructor
  · linarith
  · rw [le_div_iff₀ hc]
    linarith [hcoer (sys.state x₀ u T)]

omit [CompleteSpace H] [CompleteSpace U] [CompleteSpace Y] in
/-- **Quadratic IQC homotopy scaling invariance (`25.09`, `[megretski1997]`).**
Let `q(v, w) = ⟪v, M₁₁ v⟫ + 2 ⟪v, M₁₂ w⟫ + ⟪w, M₂₂ w⟫` be a bounded quadratic IQC multiplier
with `M₁₁ ≥ 0` and `M₂₂ ≤ 0` (the standard Megretski–Rantzer sign structure covering bounded
gain, passivity, and sector `[0, k]` multipliers). Then whenever a pair `(v, w)` satisfies the
hard IQC `∫_0^T q(v, w) ≥ 0`, every homotopically scaled perturbation `(v, τ • w)` with
`τ ∈ [0, 1]` also satisfies the exact same hard IQC `∫_0^T q(v, τ • w) ≥ 0`.
This differs from `[megretski1997]` by operating on arbitrary real Hilbert spaces `U, Y`. -/
@[main_result, cite megretski1997 "Theorem 1 (Homotopy scaling condition for IQCs)"
    (relation := adapted)]
theorem iqc_homotopy_robust_stability
    (M₁₁ : Y →L[ℝ] Y) (M₁₂ : U →L[ℝ] Y) (M₂₂ : U →L[ℝ] U)
    (hM₁₁ : ∀ y : Y, 0 ≤ ⟪y, M₁₁ y⟫_ℝ)
    (hM₂₂ : ∀ u : U, ⟪u, M₂₂ u⟫_ℝ ≤ 0)
    {v : ℝ → Y} {w : ℝ → U} (hv : Continuous v) (hw : Continuous w)
    (hiqc : SatisfiesHardIQC
      (fun y u ↦ ⟪y, M₁₁ y⟫_ℝ + 2 * ⟪y, M₁₂ u⟫_ℝ + ⟪u, M₂₂ u⟫_ℝ) v w) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      SatisfiesHardIQC
        (fun y u ↦ ⟪y, M₁₁ y⟫_ℝ + 2 * ⟪y, M₁₂ u⟫_ℝ + ⟪u, M₂₂ u⟫_ℝ) v (fun t ↦ τ • w t) := by
  intro τ hτ T hT
  have h1 : IntervalIntegrable (fun t ↦ ⟪v t, M₁₁ (v t)⟫_ℝ) volume 0 T :=
    (hv.inner (M₁₁.continuous.comp hv)).intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun t ↦ 2 * ⟪v t, M₁₂ (w t)⟫_ℝ) volume 0 T :=
    (continuous_const.mul (hv.inner (M₁₂.continuous.comp hw))).intervalIntegrable 0 T
  have h3 : IntervalIntegrable (fun t ↦ ⟪w t, M₂₂ (w t)⟫_ℝ) volume 0 T :=
    (hw.inner (M₂₂.continuous.comp hw)).intervalIntegrable 0 T
  let I₁ := ∫ t in (0 : ℝ)..T, ⟪v t, M₁₁ (v t)⟫_ℝ
  let I₂ := ∫ t in (0 : ℝ)..T, 2 * ⟪v t, M₁₂ (w t)⟫_ℝ
  let I₃ := ∫ t in (0 : ℝ)..T, ⟪w t, M₂₂ (w t)⟫_ℝ
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg hT fun t _ ↦ hM₁₁ (v t)
  have hI₃_np : I₃ ≤ 0 := by
    have := intervalIntegral.integral_mono_on hT h3 intervalIntegrable_const
      (fun t _ ↦ hM₂₂ (w t))
    simpa [I₃] using this
  have hI_sum : 0 ≤ I₁ + I₂ + I₃ := by
    have h := hiqc T hT
    dsimp only [I₁, I₂, I₃]
    rwa [intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2] at h
  have hexp : ∫ t in (0 : ℝ)..T,
      (⟪v t, M₁₁ (v t)⟫_ℝ + 2 * ⟪v t, M₁₂ (τ • w t)⟫_ℝ + ⟪τ • w t, M₂₂ (τ • w t)⟫_ℝ) =
      I₁ + τ * I₂ + τ ^ 2 * I₃ := by
    have hrew : (fun t ↦ ⟪v t, M₁₁ (v t)⟫_ℝ + 2 * ⟪v t, M₁₂ (τ • w t)⟫_ℝ +
          ⟪τ • w t, M₂₂ (τ • w t)⟫_ℝ) =
        fun t ↦ (⟪v t, M₁₁ (v t)⟫_ℝ + τ * (2 * ⟪v t, M₁₂ (w t)⟫_ℝ)) +
          τ ^ 2 * ⟪w t, M₂₂ (w t)⟫_ℝ := by
      funext t
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hrew, intervalIntegral.integral_add (h1.add (h2.const_mul τ)) (h3.const_mul (τ ^ 2)),
      intervalIntegral.integral_add h1 (h2.const_mul τ),
      intervalIntegral.integral_const_mul τ (fun t ↦ 2 * ⟪v t, M₁₂ (w t)⟫_ℝ),
      intervalIntegral.integral_const_mul (τ ^ 2) (fun t ↦ ⟪w t, M₂₂ (w t)⟫_ℝ)]
  rw [hexp]
  have hconv : τ * (I₁ + I₂ + I₃) + (1 - τ) * I₁ + τ * (1 - τ) * (-I₃) =
      I₁ + τ * I₂ + τ ^ 2 * I₃ := by ring
  rw [← hconv]
  have ht1 : 0 ≤ τ * (I₁ + I₂ + I₃) := mul_nonneg hτ.1 hI_sum
  have ht2 : 0 ≤ (1 - τ) * I₁ := mul_nonneg (sub_nonneg.mpr hτ.2) hI₁_nn
  have ht3 : 0 ≤ τ * (1 - τ) * (-I₃) :=
    mul_nonneg (mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2)) (neg_nonneg.mpr hI₃_np)
  linarith

/-! ### `25.10` Dynamic IQC filters -/

/-- First projection from the `L²` Hilbert product `WithLp 2 (A × B)`. -/
def lpFst (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : WithLp 2 (A × B) →L[ℝ] A :=
  (ContinuousLinearMap.fst ℝ A B).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ A B).toContinuousLinearMap

/-- Second projection from the `L²` Hilbert product `WithLp 2 (A × B)`. -/
def lpSnd (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : WithLp 2 (A × B) →L[ℝ] B :=
  (ContinuousLinearMap.snd ℝ A B).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ A B).toContinuousLinearMap

/-- Pairing into the `L²` Hilbert product `WithLp 2 (A × B)`. -/
def lpProd {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : E →L[ℝ] A) (g : E →L[ℝ] B) : E →L[ℝ] WithLp 2 (A × B) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.toContinuousLinearMap.comp (f.prod g)

private lemma lpFst_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (p : WithLp 2 (A × B)) :
    lpFst A B p = p.ofLp.1 := rfl

private lemma lpSnd_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (p : WithLp 2 (A × B)) :
    lpSnd A B p = p.ofLp.2 := rfl

private lemma lpProd_apply {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : E →L[ℝ] A) (g : E →L[ℝ] B) (e : E) :
    lpProd f g e = WithLp.toLp 2 (f e, g e) := rfl

/-- A state-space dynamic IQC multiplier `(Ψ, M)` consisting of a filter
`Ψ : LTISystem Hψ (WithLp 2 (U × Y)) Z` and a bounded weighting operator `M : Z →L[ℝ] Z`. -/
structure DynamicIQCMultiplier (Hψ U Y Z : Type*)
    [NormedAddCommGroup Hψ] [NormedSpace ℝ Hψ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  /-- State-space filter `Ψ` taking `(u, y) ∈ WithLp 2 (U × Y)` to filtered output `z ∈ Z`. -/
  filter : LTISystem Hψ (WithLp 2 (U × Y)) Z
  /-- Weighting operator `M : Z →L[ℝ] Z` defining the quadratic form `⟪z, M z⟫_ℝ`. -/
  M : Z →L[ℝ] Z

/-- Augmented plant-filter state-space system coupling `sys : LTISystem H U Y` with a dynamic
IQC filter `ψ : LTISystem Hψ (WithLp 2 (U × Y)) Z` on the Hilbert product `WithLp 2 (H × Hψ)`,
driven by `u : U` and outputting the filtered signal `z : Z`. -/
def LTISystem.augmentFilter (sys : LTISystem H U Y)
    (ψ : LTISystem Hψ (WithLp 2 (U × Y)) Z) : LTISystem (WithLp 2 (H × Hψ)) U Z where
  A := lpProd
    (sys.A.comp (lpFst H Hψ))
    ((ψ.B.comp (lpProd 0 sys.C)).comp (lpFst H Hψ) + ψ.A.comp (lpSnd H Hψ))
  B := lpProd sys.B (ψ.B.comp (lpProd (ContinuousLinearMap.id ℝ U) sys.D))
  C := (ψ.D.comp (lpProd 0 sys.C)).comp (lpFst H Hψ) + ψ.C.comp (lpSnd H Hψ)
  D := ψ.D.comp (lpProd (ContinuousLinearMap.id ℝ U) sys.D)

/-- Finite-horizon hard dynamic IQC: starting from zero filter state `ξ(0) = 0`, the filtered
output `z = Ψ(u, y)` satisfies `∫_0^T ⟪z τ, M (z τ)⟫_ℝ ≥ 0` for all `T ≥ 0`. -/
def SatisfiesDynamicHardIQC (mult : DynamicIQCMultiplier Hψ U Y Z)
    (u : ℝ → U) (y : ℝ → Y) : Prop :=
  ∀ T ≥ 0, 0 ≤ ∫ τ in (0 : ℝ)..T,
    ⟪mult.filter.output 0 (fun s ↦ WithLp.toLp 2 (u s, y s)) τ,
      mult.M (mult.filter.output 0 (fun s ↦ WithLp.toLp 2 (u s, y s)) τ)⟫_ℝ

omit [CompleteSpace U] [CompleteSpace Y] [CompleteSpace Z] in
/-- **State-space LMI equivalence for dynamic IQC multipliers (`25.10`, `[megretski1997]`).**
Given a plant `sys : LTISystem H U Y`, a dynamic IQC multiplier `mult = (Ψ, M)`, and a
nonnegative quadratic storage `V(x, ξ) = ⟪x, P₁₁ x⟫ + 2 ⟪x, P₁₂ ξ⟫ + ⟪ξ, P₂₂ ξ⟫` on
`WithLp 2 (H × Hψ)`, the integral dissipation inequality for the augmented plant-filter
interconnection with supply rate `s(u, z) = -⟪z, M z⟫_ℝ` holds if and only if the exact
augmented KYP/LMI block inequality holds for all `(x, ξ, u) ∈ H × Hψ × U`.
This differs from `[megretski1997]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite megretski1997 "Section IV (State-space LMI for dynamic IQCs)"
    (relation := adapted)]
theorem dynamic_iqc_state_space_lmi_iff (sys : LTISystem H U Y)
    (mult : DynamicIQCMultiplier Hψ U Y Z)
    {P₁₁ : H →L[ℝ] H} {P₁₂ : Hψ →L[ℝ] H} {P₂₂ : Hψ →L[ℝ] Hψ}
    (hP₁₁_sa : IsSelfAdjoint P₁₁) (hP₂₂_sa : IsSelfAdjoint P₂₂)
    (hV_nn : ∀ (x : H) (ξ : Hψ),
      0 ≤ ⟪x, P₁₁ x⟫_ℝ + 2 * ⟪x, P₁₂ ξ⟫_ℝ + ⟪ξ, P₂₂ ξ⟫_ℝ) :
    let aug := sys.augmentFilter mult.filter
    let V : WithLp 2 (H × Hψ) → ℝ := fun p ↦
      ⟪p.ofLp.1, P₁₁ p.ofLp.1⟫_ℝ + 2 * ⟪p.ofLp.1, P₁₂ p.ofLp.2⟫_ℝ + ⟪p.ofLp.2, P₂₂ p.ofLp.2⟫_ℝ
    IsLTIDissipative aug (fun _ z ↦ -⟪z, mult.M z⟫_ℝ) V ↔
      ∀ (x : H) (ξ : Hψ) (u : U),
        2 * ⟪P₁₁ x + P₁₂ ξ, sys.A x + sys.B u⟫_ℝ +
          2 * ⟪P₁₂.adjoint x + P₂₂ ξ,
            mult.filter.A ξ + mult.filter.B (WithLp.toLp 2 (u, sys.C x + sys.D u))⟫_ℝ ≤
          -⟪aug.C (WithLp.toLp 2 (x, ξ)) + aug.D u,
            mult.M (aug.C (WithLp.toLp 2 (x, ξ)) + aug.D u)⟫_ℝ := by
  intro aug V
  have hq_cont : Continuous (Function.uncurry fun (_ : U) (z : Z) ↦ -⟪z, mult.M z⟫_ℝ) := by
    exact (continuous_snd.inner (mult.M.continuous.comp continuous_snd)).neg
  let gradV : WithLp 2 (H × Hψ) → WithLp 2 (H × Hψ) := fun p ↦
    WithLp.toLp 2 ((2 : ℝ) • (P₁₁ p.ofLp.1 + P₁₂ p.ofLp.2),
      (2 : ℝ) • (P₁₂.adjoint p.ofLp.1 + P₂₂ p.ofLp.2))
  have hV_diff : ∀ p : WithLp 2 (H × Hψ), HasFDerivAt V (innerSL ℝ (gradV p)) p := fun p ↦ by
    let x := p.ofLp.1
    let ξ := p.ofLp.2
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : ∀ h : WithLp 2 (H × Hψ), V (p + h) - V p - (innerSL ℝ (gradV p)) h =
        V h := fun h ↦ by
      let hx := h.ofLp.1
      let hξ := h.ofLp.2
      have h1 : ⟪x, P₁₁ hx⟫_ℝ = ⟪P₁₁ x, hx⟫_ℝ := by
        have := ContinuousLinearMap.adjoint_inner_right P₁₁ x hx
        rw [show P₁₁.adjoint = P₁₁ from hP₁₁_sa] at this
        exact this
      have h2 : ⟪ξ, P₂₂ hξ⟫_ℝ = ⟪P₂₂ ξ, hξ⟫_ℝ := by
        have := ContinuousLinearMap.adjoint_inner_right P₂₂ ξ hξ
        rw [show P₂₂.adjoint = P₂₂ from hP₂₂_sa] at this
        exact this
      have h3 : ⟪hx, P₁₂ ξ⟫_ℝ = ⟪P₁₂ ξ, hx⟫_ℝ := real_inner_comm _ _
      have h4 : ⟪x, P₁₂ hξ⟫_ℝ = ⟪P₁₂.adjoint x, hξ⟫_ℝ := by
        rw [real_inner_comm (P₁₂ hξ) x, ← ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      simp only [V, gradV, innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_add,
        Prod.fst_add, Prod.snd_add, map_add, inner_add_left, inner_add_right,
        real_inner_smul_left]
      have h1' : ⟪p.ofLp.1, P₁₁ h.ofLp.1⟫_ℝ = ⟪P₁₁ p.ofLp.1, h.ofLp.1⟫_ℝ := h1
      have h2' : ⟪p.ofLp.2, P₂₂ h.ofLp.2⟫_ℝ = ⟪P₂₂ p.ofLp.2, h.ofLp.2⟫_ℝ := h2
      have h3' : ⟪h.ofLp.1, P₁₂ p.ofLp.2⟫_ℝ = ⟪P₁₂ p.ofLp.2, h.ofLp.1⟫_ℝ := h3
      have h4' : ⟪p.ofLp.1, P₁₂ h.ofLp.2⟫_ℝ = ⟪P₁₂.adjoint p.ofLp.1, h.ofLp.2⟫_ℝ := h4
      rw [h1', h2', h3', h4', real_inner_comm h.ofLp.1 (P₁₁ p.ofLp.1),
        real_inner_comm h.ofLp.2 (P₂₂ p.ofLp.2)]
      ring
    simp_rw [hrem]
    let K : ℝ := ‖P₁₁‖ + 2 * ‖P₁₂‖ + ‖P₂₂‖ + 1
    have hK : 0 < K := by positivity
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : WithLp 2 (H × Hψ)) (div_pos hc hK)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (hV_nn h.ofLp.1 h.ofLp.2)]
    have hnorm_sq : ‖h.ofLp.1‖ ^ 2 + ‖h.ofLp.2‖ ^ 2 = ‖h‖ ^ 2 := by
      simpa [sq] using (WithLp.prod_norm_sq_eq_of_L2 h).symm
    have hnx : ‖h.ofLp.1‖ ≤ ‖h‖ := by
      exact le_of_sq_le_sq (by linarith [sq_nonneg ‖h.ofLp.2‖]) (norm_nonneg h)
    have hnξ : ‖h.ofLp.2‖ ≤ ‖h‖ := by
      exact le_of_sq_le_sq (by linarith [sq_nonneg ‖h.ofLp.1‖]) (norm_nonneg h)
    have hb1 : ⟪h.ofLp.1, P₁₁ h.ofLp.1⟫_ℝ ≤ ‖P₁₁‖ * ‖h‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        have := P₁₁.le_opNorm h.ofLp.1
        nlinarith [norm_nonneg h.ofLp.1, norm_nonneg P₁₁, norm_nonneg h])
    have hb2 : ⟪h.ofLp.1, P₁₂ h.ofLp.2⟫_ℝ ≤ ‖P₁₂‖ * ‖h‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        have h1 := P₁₂.le_opNorm h.ofLp.2
        have hprod : ‖h.ofLp.1‖ * ‖h.ofLp.2‖ ≤ ‖h‖ ^ 2 := by
          have := mul_le_mul hnx hnξ (norm_nonneg _) (norm_nonneg _)
          linarith [sq ‖h‖]
        nlinarith [norm_nonneg h.ofLp.1, norm_nonneg P₁₂, hprod])
    have hb3 : ⟪h.ofLp.2, P₂₂ h.ofLp.2⟫_ℝ ≤ ‖P₂₂‖ * ‖h‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        have := P₂₂.le_opNorm h.ofLp.2
        nlinarith [norm_nonneg h.ofLp.2, norm_nonneg P₂₂, norm_nonneg h])
    have hV_le : V h ≤ K * ‖h‖ ^ 2 := by
      dsimp only [V, K]; nlinarith [norm_nonneg h]
    have hc_le : K * ‖h‖ ≤ c := by
      have := (lt_div_iff₀ hK).mp hh
      linarith
    nlinarith [norm_nonneg h]
  have hV0 : V 0 = 0 := by simp [V]
  have hgrad_cont : Continuous gradV := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H Hψ
    have h1 : Continuous fun p : WithLp 2 (H × Hψ) ↦
        (2 : ℝ) • (P₁₁ p.ofLp.1 + P₁₂ p.ofLp.2) := by
      exact ((P₁₁.continuous.comp (lpFst H Hψ).continuous).add
        (P₁₂.continuous.comp (lpSnd H Hψ).continuous)).const_smul 2
    have h2 : Continuous fun p : WithLp 2 (H × Hψ) ↦
        (2 : ℝ) • (P₁₂.adjoint p.ofLp.1 + P₂₂ p.ofLp.2) := by
      exact ((P₁₂.adjoint.continuous.comp (lpFst H Hψ).continuous).add
        (P₂₂.continuous.comp (lpSnd H Hψ).continuous)).const_smul 2
    exact e.symm.continuous.comp (h1.prodMk h2)
  rw [dissipative_iff_differential_inequality aug hq_cont (fun p ↦ hV_nn p.ofLp.1 p.ofLp.2) hV0
    hV_diff hgrad_cont]
  have hinner_eq (p : WithLp 2 (H × Hψ)) (u : U) :
      ⟪gradV p, aug.A p + aug.B u⟫_ℝ =
      2 * ⟪P₁₁ p.ofLp.1 + P₁₂ p.ofLp.2, sys.A p.ofLp.1 + sys.B u⟫_ℝ +
        2 * ⟪P₁₂.adjoint p.ofLp.1 + P₂₂ p.ofLp.2,
          mult.filter.A p.ofLp.2 +
            mult.filter.B (WithLp.toLp 2 (u, sys.C p.ofLp.1 + sys.D u))⟫_ℝ := by
    have hfst : (aug.A p + aug.B u).ofLp.1 = sys.A p.ofLp.1 + sys.B u := by
      simp [aug, LTISystem.augmentFilter, lpProd_apply, lpFst_apply]
    have hsnd : (aug.A p + aug.B u).ofLp.2 =
        mult.filter.A p.ofLp.2 +
          mult.filter.B (WithLp.toLp 2 (u, sys.C p.ofLp.1 + sys.D u)) := by
      simp only [aug, LTISystem.augmentFilter, add_apply, ContinuousLinearMap.comp_apply,
        lpProd_apply, lpFst_apply, lpSnd_apply, WithLp.ofLp_add, Prod.snd_add, zero_apply,
        ContinuousLinearMap.id_apply]
      rw [add_right_comm, ← map_add, show (WithLp.toLp 2 ((0 : U), sys.C p.ofLp.1) +
        WithLp.toLp 2 (u, sys.D u) : WithLp 2 (U × Y)) =
        WithLp.toLp 2 (u, sys.C p.ofLp.1 + sys.D u) from by
        rw [← WithLp.toLp_add]; simp]
      exact add_comm _ _
    rw [WithLp.prod_inner_apply, hfst, hsnd]
    simp only [gradV, real_inner_smul_left]
  constructor
  · intro h x ξ u
    have := h (WithLp.toLp 2 (x, ξ)) u
    rw [hinner_eq] at this
    exact this
  · intro h p u
    rw [hinner_eq]
    exact h p.ofLp.1 p.ofLp.2 u

omit [CompleteSpace U] [CompleteSpace Y] [CompleteSpace Z] in
/-- **Dynamic hard-IQC robust stability (`25.10`, `[megretski1997]`).**
Suppose the augmented system `aug = sys.augmentFilter mult.filter` is strictly dissipative with
respect to `-⟪z, M z⟫_ℝ - ε (‖p‖² + ‖u‖²)` with a coercive storage `V : WithLp 2 (H × Hψ) → ℝ`
(`c ‖p‖² ≤ V p`). Then along any continuous signal `(u, y)` satisfying the hard dynamic IQC
`SatisfiesDynamicHardIQC mult u y` with zero initial filter state `ξ(0) = 0`, the augmented state
and input satisfy `ε * ∫_0^T (‖p τ‖² + ‖u τ‖²) ≤ V (toLp (x₀, 0))` and
`‖p T‖² ≤ V (toLp (x₀, 0)) / c`.
This differs from `[megretski1997]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite megretski1997 "Theorem 1 (Dynamic IQC robust stability)"
    (relation := adapted)]
theorem dynamic_iqc_hard_robust_stability (sys : LTISystem H U Y)
    (mult : DynamicIQCMultiplier Hψ U Y Z)
    {V : WithLp 2 (H × Hψ) → ℝ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hcoer : ∀ p : WithLp 2 (H × Hψ), c * ‖p‖ ^ 2 ≤ V p)
    (x₀ : H) {u : ℝ → U} (hu : Continuous u)
    (hiqc : SatisfiesDynamicHardIQC mult u (sys.output x₀ u))
    (hdiss : ∀ T ≥ 0,
      let aug := sys.augmentFilter mult.filter
      let p := aug.state (WithLp.toLp 2 (x₀, 0)) u
      let z := mult.filter.output 0 (fun s ↦ WithLp.toLp 2 (u s, sys.output x₀ u s))
      V (p T) - V (WithLp.toLp 2 (x₀, 0)) ≤
        ∫ τ in (0 : ℝ)..T,
          (-⟪z τ, mult.M (z τ)⟫_ℝ - ε * (‖p τ‖ ^ 2 + ‖u τ‖ ^ 2))) :
    let aug := sys.augmentFilter mult.filter
    let p := aug.state (WithLp.toLp 2 (x₀, 0)) u
    ∀ T ≥ 0,
      ε * (∫ τ in (0 : ℝ)..T, (‖p τ‖ ^ 2 + ‖u τ‖ ^ 2)) ≤ V (WithLp.toLp 2 (x₀, 0)) ∧
      ‖p T‖ ^ 2 ≤ V (WithLp.toLp 2 (x₀, 0)) / c := by
  intro aug p T hT
  have hd := hdiss T hT
  have hqi := hiqc T hT
  have hy_cont : Continuous (sys.output x₀ u) :=
    (sys.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt sys.A sys.B x₀ hu t).continuousAt)).add
      (sys.D.continuous.comp hu)
  have hpair_cont : Continuous (fun s ↦ WithLp.toLp 2 (u s, sys.output x₀ u s)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ U Y).symm.continuous.comp (hu.prodMk hy_cont)
  have hz_cont : Continuous
      (mult.filter.output 0 (fun s ↦ WithLp.toLp 2 (u s, sys.output x₀ u s))) :=
    (mult.filter.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt mult.filter.A mult.filter.B 0 hpair_cont t).continuousAt)).add
      (mult.filter.D.continuous.comp hpair_cont)
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt aug.A aug.B (WithLp.toLp 2 (x₀, 0)) hu t).continuousAt
  have hi_z : IntervalIntegrable
      (fun τ ↦ -⟪mult.filter.output 0 (fun s ↦ WithLp.toLp 2 (u s, sys.output x₀ u s)) τ,
        mult.M (mult.filter.output 0 (fun s ↦ WithLp.toLp 2 (u s, sys.output x₀ u s)) τ)⟫_ℝ)
      volume 0 T :=
    (hz_cont.inner (mult.M.continuous.comp hz_cont)).neg.intervalIntegrable 0 T
  have hi_e : IntervalIntegrable
      (fun τ ↦ ε * (‖p τ‖ ^ 2 + ‖u τ‖ ^ 2)) volume 0 T :=
    (continuous_const.mul ((hp_cont.norm.pow 2).add (hu.norm.pow 2))).intervalIntegrable 0 T
  dsimp only at hd
  rw [intervalIntegral.integral_sub hi_z hi_e, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hd
  have hV_nn : 0 ≤ V (p T) := (by positivity : 0 ≤ c * ‖p T‖ ^ 2).trans (hcoer (p T))
  have hint_nn : 0 ≤ ε * (∫ τ in (0 : ℝ)..T, (‖p τ‖ ^ 2 + ‖u τ‖ ^ 2)) :=
    mul_nonneg hε.le (intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity)
  constructor
  · linarith
  · rw [le_div_iff₀ hc]
    linarith [hcoer (p T)]

omit [CompleteSpace H] [CompleteSpace Hψ] [CompleteSpace U] [CompleteSpace Y]
  [CompleteSpace Z] in
/-- **Conic composition of dynamic IQC multipliers (`25.10`, `[megretski1997]`).**
Given two dynamic IQC multipliers `mult₁ = (Ψ₁, M₁)` and `mult₂ = (Ψ₂, M₂)` and nonnegative
weights `τ₁, τ₂ ≥ 0`, the parallel direct-sum multiplier on `WithLp 2 (Hψ₁ × Hψ₂)` and
`WithLp 2 (Z₁ × Z₂)` with block-diagonal weight `diag(τ₁ M₁, τ₂ M₂)` satisfies the hard dynamic
IQC whenever `mult₁` and `mult₂` both do.
This differs from `[megretski1997]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite megretski1997 "Section III (Conic combination of dynamic IQCs)"
    (relation := adapted)]
theorem dynamic_iqc_filter_composition
    (mult₁ : DynamicIQCMultiplier Hψ₁ U Y Z₁)
    (mult₂ : DynamicIQCMultiplier Hψ₂ U Y Z₂)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {u : ℝ → U} {y : ℝ → Y} (hu : Continuous u) (hy : Continuous y)
    (h₁ : SatisfiesDynamicHardIQC mult₁ u y)
    (h₂ : SatisfiesDynamicHardIQC mult₂ u y) :
    let comp : DynamicIQCMultiplier (WithLp 2 (Hψ₁ × Hψ₂)) U Y (WithLp 2 (Z₁ × Z₂)) :=
      { filter :=
          { A := lpProd
              (mult₁.filter.A.comp (lpFst Hψ₁ Hψ₂))
              (mult₂.filter.A.comp (lpSnd Hψ₁ Hψ₂))
            B := lpProd mult₁.filter.B mult₂.filter.B
            C := lpProd
              (mult₁.filter.C.comp (lpFst Hψ₁ Hψ₂))
              (mult₂.filter.C.comp (lpSnd Hψ₁ Hψ₂))
            D := lpProd mult₁.filter.D mult₂.filter.D }
        M := lpProd
          ((τ₁ • mult₁.M).comp (lpFst Z₁ Z₂))
          ((τ₂ • mult₂.M).comp (lpSnd Z₁ Z₂)) }
    SatisfiesDynamicHardIQC comp u y := by
  intro comp T hT
  let pair : ℝ → WithLp 2 (U × Y) := fun s ↦ WithLp.toLp 2 (u s, y s)
  have hpair : Continuous pair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ U Y).symm.continuous.comp (hu.prodMk hy)
  have hz₁ : Continuous (mult₁.filter.output 0 pair) :=
    (mult₁.filter.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt mult₁.filter.A mult₁.filter.B 0 hpair t).continuousAt)).add
      (mult₁.filter.D.continuous.comp hpair)
  have hz₂ : Continuous (mult₂.filter.output 0 pair) :=
    (mult₂.filter.C.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt mult₂.filter.A mult₂.filter.B 0 hpair t).continuousAt)).add
      (mult₂.filter.D.continuous.comp hpair)
  have hst_eq (t : ℝ) :
      comp.filter.state 0 pair t =
        WithLp.toLp 2 (mult₁.filter.state 0 pair t, mult₂.filter.state 0 pair t) := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ Hψ₁ Hψ₂).symm.toContinuousLinearMap
    have hsol : ∀ r : ℝ,
        HasDerivAt (fun s ↦ WithLp.toLp 2
            (mult₁.filter.state 0 pair s, mult₂.filter.state 0 pair s))
          (comp.filter.A (WithLp.toLp 2
            (mult₁.filter.state 0 pair r, mult₂.filter.state 0 pair r)) +
            comp.filter.B (pair r)) r := fun r ↦ by
      have hd := (ltiTrajectory_hasDerivAt mult₁.filter.A mult₁.filter.B 0 hpair r).prodMk
        (ltiTrajectory_hasDerivAt mult₂.filter.A mult₂.filter.B 0 hpair r)
      exact e.hasFDerivAt.comp_hasDerivAt r hd
    have huniq := (lti_state_output_solution comp.filter 0 hpair).2.1
      (fun s ↦ WithLp.toLp 2 (mult₁.filter.state 0 pair s, mult₂.filter.state 0 pair s))
      (by
        apply WithLp.ofLp_injective 2
        simp [LTISystem.state, ltiTrajectory_zero])
      hsol
    exact (congrFun huniq t).symm
  have hout_eq (t : ℝ) :
      comp.filter.output 0 pair t =
        WithLp.toLp 2 (mult₁.filter.output 0 pair t, mult₂.filter.output 0 pair t) := by
    dsimp only [LTISystem.output]
    rw [hst_eq t]
    apply WithLp.ofLp_injective 2
    rfl
  have hint_eq : (∫ t in (0 : ℝ)..T,
        ⟪comp.filter.output 0 pair t, comp.M (comp.filter.output 0 pair t)⟫_ℝ) =
      τ₁ * (∫ t in (0 : ℝ)..T,
          ⟪mult₁.filter.output 0 pair t, mult₁.M (mult₁.filter.output 0 pair t)⟫_ℝ) +
        τ₂ * (∫ t in (0 : ℝ)..T,
          ⟪mult₂.filter.output 0 pair t, mult₂.M (mult₂.filter.output 0 pair t)⟫_ℝ) := by
    have hpt (t : ℝ) :
        ⟪comp.filter.output 0 pair t, comp.M (comp.filter.output 0 pair t)⟫_ℝ =
        τ₁ * ⟪mult₁.filter.output 0 pair t, mult₁.M (mult₁.filter.output 0 pair t)⟫_ℝ +
          τ₂ * ⟪mult₂.filter.output 0 pair t, mult₂.M (mult₂.filter.output 0 pair t)⟫_ℝ := by
      rw [hout_eq t]
      simp [comp, lpProd, lpFst, lpSnd, WithLp.prod_inner_apply, real_inner_smul_right]
    simp_rw [hpt]
    have hi1 : IntervalIntegrable
        (fun t ↦ τ₁ * ⟪mult₁.filter.output 0 pair t, mult₁.M (mult₁.filter.output 0 pair t)⟫_ℝ)
        volume 0 T :=
      (continuous_const.mul (hz₁.inner (mult₁.M.continuous.comp hz₁))).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable
        (fun t ↦ τ₂ * ⟪mult₂.filter.output 0 pair t, mult₂.M (mult₂.filter.output 0 pair t)⟫_ℝ)
        volume 0 T :=
      (continuous_const.mul (hz₂.inner (mult₂.M.continuous.comp hz₂))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint_eq]
  exact add_nonneg (mul_nonneg hτ₁ (h₁ T hT)) (mul_nonneg hτ₂ (h₂ T hT))

end OptimizationDynamics.Systems
