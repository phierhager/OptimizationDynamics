/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Systems.LTIStateSpace
import OptimizationDynamics.Systems.CircleCriterionIQC

/-!
# Linear matrix inequalities and robust stability certificates

Formalizes linear matrix inequalities (`25.12`) and robust stability certificates (`25.13`) on
arbitrary complete real Hilbert spaces `H, H', U, Y` (zero finite-dimensionality caps), layering
directly on `OptimizationDynamics.Systems.{LTIStateSpace, PassivitySmallGain, CircleCriterionIQC,
KYPLemma}`:

- **`25.12` Linear matrix inequalities (`[boyd2004]`)**:
  - `lmi_schur_complement_iff`: exact Hilbert-space operator Schur complement equivalence (both PSD
    and NSD forms) via completion of squares.
  - `lmi_feasible_set_convex_and_congruence`: convexity of affine operator-LMI feasible sets over
    arbitrary real vector spaces and congruence invariance under continuous linear equivalences.
  - `lmi_s_procedure_lossless`: exact Dines–Yakubovich S-lemma on arbitrary real inner product
    spaces (proved via elementary half-angle Dines cone convexity in `ℝ × ℝ` and `sInf`
    separation, with zero finite-dimensionality or Hahn–Banach assumptions).
- **`25.13` Robust stability certificates (`[boyd2004]`, `[zhou1996]`, `[megretski1997]`)**:
  - `polytopic_lmi_simultaneous_stability`: common quadratic Lyapunov exponential stability for
    arbitrary polytopic families of continuous- and discrete-time LTI systems.
  - `norm_bounded_uncertainty_robust_stability`: exact Schur-complement equivalence between the
    scaled LMI and Riccati inequality, plus uniform exponential stability under `A + B Δ C` with
    `‖Δ‖ ≤ ρ`.
  - `structured_d_scaling_robust_stability`: multi-block diagonal `D`-scaled `L²` robust stability
    certificate on arbitrary product Hilbert spaces.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral OptimizationDynamics.OptimalControl
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamics.Systems

variable {H H' U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma selfAdjoint_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsSelfAdjoint P) (x y : E) :
    ⟪x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by
  have := ContinuousLinearMap.adjoint_inner_right P x y
  rw [show P.adjoint = P from hP] at this
  exact this

private lemma hasDerivAt_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsSelfAdjoint P)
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
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      selfAdjoint_inner_eq hP (x s) (x (s + t)), selfAdjoint_inner_eq hP (x s) (x s), smul_eq_mul]
    ring
  rw [hrew]
  have hlim : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (x (s + t) - x s), P (x (s + t))⟫_ℝ +
        ⟪P (x s), t⁻¹ • (x (s + t) - x s)⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (⟪v, P (x s)⟫_ℝ + ⟪P (x s), v⟫_ℝ)) :=
    (hxd.inner hcont).add (tendsto_const_nhds.inner hxd)
  rwa [real_inner_comm (P (x s)) v, ← two_mul] at hlim

/-! ### `25.12` Linear matrix inequalities -/

/-- **Operator Schur complement equivalence (`25.12`, `[boyd2004]`).**
Let `Q : H →L[ℝ] H`, `S : U →L[ℝ] H`, and let `R : U →L[ℝ] U` be self-adjoint and invertible
with inverse `R_inv : U →L[ℝ] U`.
1. (PSD form) If `⟪u, R u⟫_ℝ ≥ 0` for all `u`, then the block quadratic form
   `⟪x, Q x⟫ + 2 ⟪x, S u⟫ + ⟪u, R u⟫ ≥ 0` holds for all `(x, u)` if and only if
   `⟪x, (Q - S ∘ R⁻¹ ∘ S†) x⟫ ≥ 0` holds for all `x`.
2. (NSD form) If `⟪u, R u⟫_ℝ ≤ 0` for all `u`, then
   `⟪x, Q x⟫ + 2 ⟪x, S u⟫ + ⟪u, R u⟫ ≤ 0` holds for all `(x, u)` if and only if
   `⟪x, (Q - S ∘ R⁻¹ ∘ S†) x⟫ ≤ 0` holds for all `x`.
This differs from `[boyd2004]` by working on arbitrary complete real Hilbert spaces `H, U`. -/
@[main_result, cite boyd2004 "Appendix A.5.5 (Schur complement)" (relation := adapted)]
theorem lmi_schur_complement_iff (Q : H →L[ℝ] H) (S : U →L[ℝ] H)
    {R R_inv : U →L[ℝ] U} (hR_sa : IsSelfAdjoint R)
    (hRR : R.comp R_inv = ContinuousLinearMap.id ℝ U) :
    ((∀ u : U, 0 ≤ ⟪u, R u⟫_ℝ) →
      ((∀ (x : H) (u : U), 0 ≤ ⟪x, Q x⟫_ℝ + 2 * ⟪x, S u⟫_ℝ + ⟪u, R u⟫_ℝ) ↔
        ∀ x : H, 0 ≤ ⟪x, (Q - S.comp (R_inv.comp S.adjoint)) x⟫_ℝ)) ∧
    ((∀ u : U, ⟪u, R u⟫_ℝ ≤ 0) →
      ((∀ (x : H) (u : U), ⟪x, Q x⟫_ℝ + 2 * ⟪x, S u⟫_ℝ + ⟪u, R u⟫_ℝ ≤ 0) ↔
        ∀ x : H, ⟪x, (Q - S.comp (R_inv.comp S.adjoint)) x⟫_ℝ ≤ 0)) := by
  have hcomp (x : H) (u : U) :
      ⟪x, Q x⟫_ℝ + 2 * ⟪x, S u⟫_ℝ + ⟪u, R u⟫_ℝ =
      ⟪x, (Q - S.comp (R_inv.comp S.adjoint)) x⟫_ℝ +
        ⟪u + R_inv (S.adjoint x), R (u + R_inv (S.adjoint x))⟫_ℝ := by
    have hRinv : R (R_inv (S.adjoint x)) = S.adjoint x :=
      congrArg (fun T : U →L[ℝ] U ↦ T (S.adjoint x)) hRR
    have h1 : ⟪R_inv (S.adjoint x), R (R_inv (S.adjoint x))⟫_ℝ =
        ⟪x, S (R_inv (S.adjoint x))⟫_ℝ := by
      rw [hRinv, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h2 : ⟪u, R (R_inv (S.adjoint x))⟫_ℝ = ⟪x, S u⟫_ℝ := by
      rw [hRinv, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h3 : ⟪R_inv (S.adjoint x), R u⟫_ℝ = ⟪x, S u⟫_ℝ := by
      rw [selfAdjoint_inner_eq hR_sa, real_inner_comm, h2]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
      map_add, inner_add_left, inner_add_right, h1, h2, h3]
    ring
  constructor
  · intro hR_psd
    constructor
    · intro h x
      have := h x (-R_inv (S.adjoint x))
      rw [hcomp, neg_add_cancel, map_zero, inner_zero_right, add_zero] at this
      exact this
    · intro h x u
      rw [hcomp]
      exact add_nonneg (h x) (hR_psd _)
  · intro hR_nsd
    constructor
    · intro h x
      have := h x (-R_inv (S.adjoint x))
      rw [hcomp, neg_add_cancel, map_zero, inner_zero_right, add_zero] at this
      exact this
    · intro h x u
      rw [hcomp]
      exact add_nonpos (h x) (hR_nsd _)

omit [CompleteSpace H] [CompleteSpace H'] in
/-- **Convexity and congruence invariance of affine operator LMIs (`25.12`, `[boyd2004]`).**
1. For any real vector space `P`, constant operator `F₀ : H →L[ℝ] H`, and linear pencil
   `F : P →ₗ[ℝ] (H →L[ℝ] H)`, the LMI feasible set `{p : P | ∀ x : H, ⟪x, (F₀ + F p) x⟫ ≤ 0}`
   is convex.
2. For any continuous linear equivalence `T : H' ≃L[ℝ] H` and operator `Q : H →L[ℝ] H`,
   `Q ⪯ 0` holds if and only if the congruent operator `T† Q T ⪯ 0` holds on `H'`.
This differs from `[boyd2004]` by working on arbitrary real inner product spaces `H, H'` and
arbitrary real vector spaces `P`. -/
@[main_result, cite boyd2004 "Section 4.6.2 (Linear matrix inequalities)" (relation := adapted)]
theorem lmi_feasible_set_convex_and_congruence
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (F₀ : H →L[ℝ] H) (F : P →ₗ[ℝ] (H →L[ℝ] H)) :
    Convex ℝ {p : P | ∀ x : H, ⟪x, (F₀ + F p) x⟫_ℝ ≤ 0} ∧
    ∀ (T : H' ≃L[ℝ] H) (Q : H →L[ℝ] H),
      (∀ x : H, ⟪x, Q x⟫_ℝ ≤ 0) ↔
        ∀ y : H', ⟪T y, Q (T y)⟫_ℝ ≤ 0 := by
  constructor
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab x
    have hlin : (F₀ + F (a • p₁ + b • p₂)) x =
        a • (F₀ + F p₁) x + b • (F₀ + F p₂) x := by
      have hF₀ : a • F₀ x + b • F₀ x = F₀ x := by rw [← add_smul, hab, one_smul]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_add]
      have hLHS : a • F₀ x + b • F₀ x + (a • (F p₁) x + b • (F p₂) x) =
          a • F₀ x + a • (F p₁) x + (b • F₀ x + b • (F p₂) x) := by abel
      rw [hF₀] at hLHS
      exact hLHS
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hp₁ x))
      (mul_nonpos_of_nonneg_of_nonpos hb (hp₂ x))
  · intro T Q
    constructor
    · intro h y; exact h (T y)
    · intro h x
      have := h (T.symm x)
      rwa [T.apply_symm_apply] at this

private lemma dines_cone_convex {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [CompleteSpace H₀] {Q₀ Q₁ : H₀ →L[ℝ] H₀}
    (hQ₀ : IsSelfAdjoint Q₀) (hQ₁ : IsSelfAdjoint Q₁)
    (x y : H₀) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ z : H₀,
      ⟪z, Q₀ z⟫_ℝ = s * ⟪x, Q₀ x⟫_ℝ + t * ⟪y, Q₀ y⟫_ℝ ∧
      ⟪z, Q₁ z⟫_ℝ = s * ⟪x, Q₁ x⟫_ℝ + t * ⟪y, Q₁ y⟫_ℝ := by
  let x' : H₀ := Real.sqrt s • x
  let y' : H₀ := Real.sqrt t • y
  have hx'0 : ⟪x', Q₀ x'⟫_ℝ = s * ⟪x, Q₀ x⟫_ℝ := by
    simp only [x', map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt hs]
  have hx'1 : ⟪x', Q₁ x'⟫_ℝ = s * ⟪x, Q₁ x⟫_ℝ := by
    simp only [x', map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt hs]
  have hy'0 : ⟪y', Q₀ y'⟫_ℝ = t * ⟪y, Q₀ y⟫_ℝ := by
    simp only [y', map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt ht]
  have hy'1 : ⟪y', Q₁ y'⟫_ℝ = t * ⟪y, Q₁ y⟫_ℝ := by
    simp only [y', map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt ht]
  rw [← hx'0, ← hy'0, ← hx'1, ← hy'1]
  let c₀ : ℝ := (⟪x', Q₀ x'⟫_ℝ + ⟪y', Q₀ y'⟫_ℝ) / 2
  let c₁ : ℝ := (⟪x', Q₁ x'⟫_ℝ + ⟪y', Q₁ y'⟫_ℝ) / 2
  let u₀ : ℝ := (⟪x', Q₀ x'⟫_ℝ - ⟪y', Q₀ y'⟫_ℝ) / 2
  let u₁ : ℝ := (⟪x', Q₁ x'⟫_ℝ - ⟪y', Q₁ y'⟫_ℝ) / 2
  let w₀ : ℝ := ⟪x', Q₀ y'⟫_ℝ
  let w₁ : ℝ := ⟪x', Q₁ y'⟫_ℝ
  suffices h : ∃ z : H₀, ⟪z, Q₀ z⟫_ℝ = c₀ ∧ ⟪z, Q₁ z⟫_ℝ = c₁ by
    obtain ⟨z, hz0, hz1⟩ := h
    refine ⟨Real.sqrt 2 • z, ?_, ?_⟩
    · simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hz0, c₀]
      ring
    · simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hz1, c₁]
      ring
  by_cases hc : c₀ = 0 ∧ c₁ = 0
  · exact ⟨0, by simp [hc.1], by simp [hc.2]⟩
  have hnorm_pos : 0 < c₀ ^ 2 + c₁ ^ 2 := by
    by_contra hle; push Not at hle
    exact hc ⟨by nlinarith [sq_nonneg c₀, sq_nonneg c₁],
      by nlinarith [sq_nonneg c₀, sq_nonneg c₁]⟩
  let a : ℝ := -c₁ * u₀ + c₀ * u₁
  let b : ℝ := -c₁ * w₀ + c₀ * w₁
  have hdir : ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ p * a + q * b = 0 := by
    by_cases hab : a = 0 ∧ b = 0
    · exact ⟨1, 0, by norm_num, by simp [hab.1, hab.2]⟩
    · have hr_pos : 0 < a ^ 2 + b ^ 2 := by
        by_contra hle; push Not at hle
        exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b],
          by nlinarith [sq_nonneg a, sq_nonneg b]⟩
      let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      refine ⟨b / r, -a / r, ?_, by ring⟩
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hr_pos.le
      rw [div_pow, div_pow, ← add_div, hr2]
      have : (-a) ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 := by ring
      rw [add_comm (b ^ 2), this, div_self hr_pos.ne']
  obtain ⟨p, q, hpq, horth⟩ := hdir
  have hchoose : ∃ p' q' : ℝ, p' ^ 2 + q' ^ 2 = 1 ∧ p' * a + q' * b = 0 ∧
      0 < c₀ * (c₀ + p' * u₀ + q' * w₀) + c₁ * (c₁ + p' * u₁ + q' * w₁) := by
    have hsum :
        (c₀ * (c₀ + p * u₀ + q * w₀) + c₁ * (c₁ + p * u₁ + q * w₁)) +
        (c₀ * (c₀ + (-p) * u₀ + (-q) * w₀) + c₁ * (c₁ + (-p) * u₁ + (-q) * w₁)) =
        2 * (c₀ ^ 2 + c₁ ^ 2) := by ring
    by_cases hpos : 0 < c₀ * (c₀ + p * u₀ + q * w₀) + c₁ * (c₁ + p * u₁ + q * w₁)
    · exact ⟨p, q, hpq, horth, hpos⟩
    · refine ⟨-p, -q, by nlinarith, by linarith, by linarith⟩
  obtain ⟨p', q', hpq', horth', hdot_pos⟩ := hchoose
  have hp_le : p' ≤ 1 := by nlinarith [sq_nonneg q']
  have hp_ge : -1 ≤ p' := by nlinarith [sq_nonneg q']
  let α : ℝ := Real.sqrt ((1 + p') / 2)
  let β : ℝ := (if 0 ≤ q' then (1 : ℝ) else -1) * Real.sqrt ((1 - p') / 2)
  have hα2 : α ^ 2 = (1 + p') / 2 := Real.sq_sqrt (by linarith)
  have hβ2 : β ^ 2 = (1 - p') / 2 := by
    dsimp only [β]
    rw [mul_pow, show (if 0 ≤ q' then (1 : ℝ) else -1) ^ 2 = 1 by split_ifs <;> norm_num,
      one_mul, Real.sq_sqrt (by linarith)]
  have hαβ : 2 * α * β = q' := by
    have hsq_rhs : (2 * α * β) ^ 2 = q' ^ 2 := by
      calc (2 * α * β) ^ 2 = 4 * α ^ 2 * β ^ 2 := by ring
        _ = 4 * ((1 + p') / 2) * ((1 - p') / 2) := by rw [hα2, hβ2]
        _ = 1 - p' ^ 2 := by ring
        _ = q' ^ 2 := by linarith
    by_cases hq : 0 ≤ q'
    · have hβ_eq : β = Real.sqrt ((1 - p') / 2) := by simp [β, hq]
      have hnn : 0 ≤ 2 * α * β := by rw [hβ_eq]; positivity
      exact (sq_eq_sq₀ hnn hq).mp hsq_rhs
    · push Not at hq
      have hβ_eq : β = -Real.sqrt ((1 - p') / 2) := by simp [β, hq.not_ge]
      have hnn : 0 ≤ -(2 * α * β) := by
        rw [hβ_eq]
        have : 0 ≤ 2 * α * Real.sqrt ((1 - p') / 2) := by positivity
        linarith
      have hneg_q : 0 ≤ -q' := by linarith
      have heq := (sq_eq_sq₀ hnn hneg_q).mp (by rw [neg_sq, neg_sq]; exact hsq_rhs)
      linarith
  let z₀ : H₀ := α • x' + β • y'
  have hz0_eq : ⟪z₀, Q₀ z₀⟫_ℝ = c₀ + p' * u₀ + q' * w₀ := by
    have hsym : ⟪y', Q₀ x'⟫_ℝ = w₀ := by
      rw [real_inner_comm]
      exact (selfAdjoint_inner_eq hQ₀ x' y').symm
    have hcalc : ⟪z₀, Q₀ z₀⟫_ℝ =
        α ^ 2 * ⟪x', Q₀ x'⟫_ℝ + 2 * α * β * w₀ + β ^ 2 * ⟪y', Q₀ y'⟫_ℝ := by
      simp only [z₀, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hsym, w₀]
      ring
    rw [hcalc, hα2, hβ2, hαβ]
    dsimp only [c₀, u₀]; ring
  have hz1_eq : ⟪z₀, Q₁ z₀⟫_ℝ = c₁ + p' * u₁ + q' * w₁ := by
    have hsym : ⟪y', Q₁ x'⟫_ℝ = w₁ := by
      rw [real_inner_comm]
      exact (selfAdjoint_inner_eq hQ₁ x' y').symm
    have hcalc : ⟪z₀, Q₁ z₀⟫_ℝ =
        α ^ 2 * ⟪x', Q₁ x'⟫_ℝ + 2 * α * β * w₁ + β ^ 2 * ⟪y', Q₁ y'⟫_ℝ := by
      simp only [z₀, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hsym, w₁]
      ring
    rw [hcalc, hα2, hβ2, hαβ]
    dsimp only [c₁, u₁]; ring
  let lam : ℝ := (c₀ * (c₀ + p' * u₀ + q' * w₀) + c₁ * (c₁ + p' * u₁ + q' * w₁)) /
    (c₀ ^ 2 + c₁ ^ 2)
  have hlam_pos : 0 < lam := div_pos hdot_pos hnorm_pos
  have hdet : c₀ * (p' * u₁ + q' * w₁) - c₁ * (p' * u₀ + q' * w₀) = 0 := by
    have : c₀ * (p' * u₁ + q' * w₁) - c₁ * (p' * u₀ + q' * w₀) = p' * a + q' * b := by
      dsimp only [a, b]; ring
    rw [this, horth']
  have hprop0 : c₀ + p' * u₀ + q' * w₀ = lam * c₀ := by
    dsimp only [lam]; field_simp [hnorm_pos.ne']
    have h := congrArg (fun t ↦ c₁ * t) hdet
    simp only [mul_zero] at h
    linarith [show (c₀ + p' * u₀ + q' * w₀) * (c₀ ^ 2 + c₁ ^ 2) -
        (c₀ * (c₀ + p' * u₀ + q' * w₀) + c₁ * (c₁ + p' * u₁ + q' * w₁)) * c₀ =
        -(c₁ * (c₀ * (p' * u₁ + q' * w₁) - c₁ * (p' * u₀ + q' * w₀))) by ring]
  have hprop1 : c₁ + p' * u₁ + q' * w₁ = lam * c₁ := by
    dsimp only [lam]; field_simp [hnorm_pos.ne']
    have h := congrArg (fun t ↦ c₀ * t) hdet
    simp only [mul_zero] at h
    linarith [show (c₁ + p' * u₁ + q' * w₁) * (c₀ ^ 2 + c₁ ^ 2) -
        (c₀ * (c₀ + p' * u₀ + q' * w₀) + c₁ * (c₁ + p' * u₁ + q' * w₁)) * c₁ =
        c₀ * (c₀ * (p' * u₁ + q' * w₁) - c₁ * (p' * u₀ + q' * w₀)) by ring]
  refine ⟨(Real.sqrt lam)⁻¹ • z₀, ?_, ?_⟩
  · simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hlam_pos.le, hz0_eq, hprop0]
    field_simp [hlam_pos.ne']
  · simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hlam_pos.le, hz1_eq, hprop1]
    field_simp [hlam_pos.ne']

/-- **Lossless S-procedure / Yakubovich S-lemma (`25.12`, `[boyd2004]`).**
Let `Q₀, Q₁ : H →L[ℝ] H` be self-adjoint operators on an arbitrary complete real Hilbert space `H`
and assume Slater's condition `∃ x₀ : H, ⟪x₀, Q₁ x₀⟫_ℝ < 0`. Then:
`(∀ x : H, ⟪x, Q₁ x⟫_ℝ ≤ 0 → ⟪x, Q₀ x⟫_ℝ ≤ 0) ↔
  ∃ τ : ℝ, 0 ≤ τ ∧ ∀ x : H, ⟪x, Q₀ x⟫_ℝ ≤ τ * ⟪x, Q₁ x⟫_ℝ`.
Proved unconditionally via elementary half-angle Dines cone convexity in `ℝ × ℝ` and `sInf`
slope separation (zero finite-dimensionality assumptions).
This differs from `[boyd2004]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite boyd2004 "Appendix B.2 (The S-procedure)" (relation := adapted)]
theorem lmi_s_procedure_lossless {Q₀ Q₁ : H →L[ℝ] H}
    (hQ₀ : IsSelfAdjoint Q₀) (hQ₁ : IsSelfAdjoint Q₁)
    (hslater : ∃ x₀ : H, ⟪x₀, Q₁ x₀⟫_ℝ < 0) :
    (∀ x : H, ⟪x, Q₁ x⟫_ℝ ≤ 0 → ⟪x, Q₀ x⟫_ℝ ≤ 0) ↔
      ∃ τ : ℝ, 0 ≤ τ ∧ ∀ x : H, ⟪x, Q₀ x⟫_ℝ ≤ τ * ⟪x, Q₁ x⟫_ℝ := by
  constructor
  · intro himp
    obtain ⟨x₀, hx₀⟩ := hslater
    let S_neg : Set ℝ := {r : ℝ | ∃ x : H, ⟪x, Q₁ x⟫_ℝ < 0 ∧ r = ⟪x, Q₀ x⟫_ℝ / ⟪x, Q₁ x⟫_ℝ}
    have hne : S_neg.Nonempty := ⟨⟪x₀, Q₀ x₀⟫_ℝ / ⟪x₀, Q₁ x₀⟫_ℝ, x₀, hx₀, rfl⟩
    have hlb : ∀ r ∈ S_neg, 0 ≤ r := by
      rintro r ⟨x, hx1, rfl⟩
      exact div_nonneg_of_nonpos (himp x hx1.le) hx1.le
    have hbdd : BddBelow S_neg := ⟨0, hlb⟩
    let τ : ℝ := sInf S_neg
    refine ⟨τ, le_csInf hne hlb, fun x ↦ ?_⟩
    rcases lt_trichotomy ⟪x, Q₁ x⟫_ℝ 0 with hneg | hzero | hpos
    · have hle : τ ≤ ⟪x, Q₀ x⟫_ℝ / ⟪x, Q₁ x⟫_ℝ := csInf_le hbdd ⟨x, hneg, rfl⟩
      have := mul_le_mul_of_nonpos_right hle hneg.le
      rwa [div_mul_cancel₀ _ hneg.ne] at this
    · rw [hzero, mul_zero]
      exact himp x hzero.le
    · have hupper : ∀ r ∈ S_neg, ⟪x, Q₀ x⟫_ℝ / ⟪x, Q₁ x⟫_ℝ ≤ r := by
        rintro r ⟨y, hy1, rfl⟩
        obtain ⟨z, hz0, hz1⟩ := dines_cone_convex hQ₀ hQ₁ x y (by linarith : 0 ≤ -⟪y, Q₁ y⟫_ℝ)
          hpos.le
        have hz1_zero : ⟪z, Q₁ z⟫_ℝ = 0 := by rw [hz1]; ring
        have hz0_np : ⟪z, Q₀ z⟫_ℝ ≤ 0 := himp z hz1_zero.le
        rw [hz0] at hz0_np
        rw [div_le_iff₀ hpos,
          show ⟪y, Q₀ y⟫_ℝ / ⟪y, Q₁ y⟫_ℝ * ⟪x, Q₁ x⟫_ℝ =
            ⟪y, Q₀ y⟫_ℝ * ⟪x, Q₁ x⟫_ℝ / ⟪y, Q₁ y⟫_ℝ by ring,
          le_div_iff_of_neg hy1]
        linarith
      have hle : ⟪x, Q₀ x⟫_ℝ / ⟪x, Q₁ x⟫_ℝ ≤ τ := le_csInf hne hupper
      have := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
  · rintro ⟨τ, hτ, h⟩ x hx1
    exact (h x).trans (mul_nonpos_of_nonneg_of_nonpos hτ hx1)

/-! ### `25.13` Robust stability certificates -/

/-- **Polytopic common-Lyapunov robust stability (`25.13`, `[boyd2004]`).**
Let `{A_i}_{i ∈ ι}` be a finite family of bounded linear operators on an arbitrary complete real
Hilbert space `H`, and let `P : H →L[ℝ] H` be self-adjoint and coercive (`c ‖x‖² ≤ ⟪x, P x⟫`).
1. (Continuous time) If every vertex satisfies `⟪x, (A_i† P + P A_i) x⟫ ≤ -ε ‖x‖²`, then for
   every convex combination `α : ι → ℝ` (`α_i ≥ 0, ∑ α_i = 1`), every differentiable solution of
   `x' = (∑ α_i A_i) x` decays exponentially at the uniform rate `ε / (2 ‖P‖)`.
2. (Discrete time) If every vertex satisfies `⟪A_i x, P (A_i x)⟫ - ⟪x, P x⟫ ≤ -ε ‖x‖²`, then for
   every convex combination `α`, every trajectory `x_{k+1} = (∑ α_i A_i) x_k` decays at the
   uniform geometric rate `√(max (1 - ε / ‖P‖) (1 / 4)) < 1`.
This differs from `[boyd2004]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite boyd2004 "Section 4.6.2 (Simultaneous Lyapunov stability)"
    (relation := adapted)]
theorem polytopic_lmi_simultaneous_stability {ι : Type*} [Fintype ι]
    (A : ι → (H →L[ℝ] H)) {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ) :
    ((∀ (i : ι) (x : H), ⟪x, ((A i).adjoint.comp P + P.comp (A i)) x⟫_ℝ ≤ -ε * ‖x‖ ^ 2) →
      ∀ (α : ι → ℝ), (∀ i, 0 ≤ α i) → (∑ i, α i = 1) →
        ∀ (x : ℝ → H), (∀ t : ℝ, HasDerivAt x ((∑ i, α i • A i) (x t)) t) →
          ∀ t ≥ 0,
            ‖x t‖ ≤ Real.sqrt (‖P‖ / c) * Real.exp (-(ε / (2 * ‖P‖)) * t) * ‖x 0‖) ∧
    ((∀ (i : ι) (x : H), ⟪A i x, P (A i x)⟫_ℝ - ⟪x, P x⟫_ℝ ≤ -ε * ‖x‖ ^ 2) →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ (α : ι → ℝ), (∀ i, 0 ≤ α i) → (∑ i, α i = 1) →
          ∀ (x : ℕ → H), (∀ k : ℕ, x (k + 1) = (∑ i, α i • A i) (x k)) →
            ∀ k : ℕ, ‖x k‖ ≤ Real.sqrt (‖P‖ / c) * r ^ k * ‖x 0‖) := by
  have hP_le (v : H) : ⟪v, P v⟫_ℝ ≤ ‖P‖ * ‖v‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg v)
      linarith)
  have hP_nn (v : H) : 0 ≤ ⟪v, P v⟫_ℝ := (by positivity : 0 ≤ c * ‖v‖ ^ 2).trans (hcoer v)
  constructor
  · intro hv α hα hsum x hxd t ht
    by_cases hsub : Subsingleton H
    · have : x t = 0 := Subsingleton.elim _ _
      simp [this]
    have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hP_pos : 0 < ‖P‖ := by
      by_contra hle; push Not at hle
      have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
      obtain ⟨v, hv0⟩ := exists_ne (0 : H)
      have h1 := hcoer v
      rw [hP0, zero_apply, inner_zero_right] at h1
      exact not_lt_of_ge h1 (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv0)))
    let sys : LTISystem H H H :=
      { A := ∑ i, α i • A i, B := 0, C := 0, D := 0 }
    have hlmi : ∀ (v : H) (u : H),
        ⟪v, (sys.A.adjoint.comp P + P.comp sys.A) v⟫_ℝ - 2 * ⟪P v, sys.B u⟫_ℝ +
          2 * (0 : ℝ) * ⟪u - (0 : ℝ) • sys.C v, (0 : ℝ) • sys.C v - u⟫_ℝ ≤ -ε * ‖v‖ ^ 2 := by
      intro v _
      simp only [sys, zero_apply, inner_zero_right, mul_zero, zero_mul, sub_zero, add_zero]
      have hcomb : ⟪v, ((∑ i, α i • A i).adjoint.comp P + P.comp (∑ i, α i • A i)) v⟫_ℝ =
          ∑ i, α i * ⟪v, ((A i).adjoint.comp P + P.comp (A i)) v⟫_ℝ := by
        simp only [add_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul,
          sum_apply, smul_apply, inner_add_right, inner_sum, real_inner_smul_right,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hcomb]
      calc ∑ i, α i * ⟪v, ((A i).adjoint.comp P + P.comp (A i)) v⟫_ℝ
          ≤ ∑ i, α i * (-ε * ‖v‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i v) (hα i)
        _ = (∑ i, α i) * (-ε * ‖v‖ ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = -ε * ‖v‖ ^ 2 := by rw [hsum, one_mul]
    have hsec : InSector (fun (_ : ℝ) (u : H) ↦ (0 : H)) 0 0 := fun _ _ ↦ by simp
    refine circle_criterion_exponential_stability sys hsec hP_sa hc hε le_rfl hcoer hlmi ?_ t ht
    intro s; simpa [sys] using hxd s
  · intro hv
    by_cases hsub : Subsingleton H
    · refine ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ x _ k ↦ ?_⟩
      have : x k = 0 := Subsingleton.elim _ _
      simp [this]
    have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hP_pos : 0 < ‖P‖ := by
      by_contra hle; push Not at hle
      have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
      obtain ⟨v, hv0⟩ := exists_ne (0 : H)
      have h1 := hcoer v
      rw [hP0, zero_apply, inner_zero_right] at h1
      exact not_lt_of_ge h1 (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv0)))
    let θ : ℝ := max (1 - ε / ‖P‖) (1 / 4)
    have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hθ1 : θ < 1 := max_lt (by linarith [div_pos hε hP_pos]) (by norm_num)
    let r : ℝ := Real.sqrt θ
    refine ⟨r, Real.sqrt_pos.mpr hθ0, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hθ1), ?_⟩
    intro α hα hsum x hstep k
    have hquad_cvx (v : H) :
        ⟪(∑ i, α i • A i) v, P ((∑ i, α i • A i) v)⟫_ℝ ≤
          ∑ i, α i * ⟪A i v, P (A i v)⟫_ℝ := by
      have hdiff : 0 ≤ ∑ i, α i * ⟪A i v - (∑ j, α j • A j) v,
          P (A i v - (∑ j, α j • A j) v)⟫_ℝ :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hP_nn _)
      have hmean : ∑ i, α i • A i v = (∑ i, α i • A i) v := by
        simp [sum_apply, smul_apply]
      have hexp : ∑ i, α i * ⟪A i v - (∑ j, α j • A j) v,
            P (A i v - (∑ j, α j • A j) v)⟫_ℝ =
          (∑ i, α i * ⟪A i v, P (A i v)⟫_ℝ) -
            ⟪(∑ j, α j • A j) v, P ((∑ j, α j • A j) v)⟫_ℝ := by
        let μ := (∑ j, α j • A j) v
        have hterm (i : ι) :
            α i * ⟪A i v - μ, P (A i v - μ)⟫_ℝ =
            α i * ⟪A i v, P (A i v)⟫_ℝ - 2 * α i * ⟪A i v, P μ⟫_ℝ + α i * ⟪μ, P μ⟫_ℝ := by
          have hsym : ⟪μ, P (A i v)⟫_ℝ = ⟪A i v, P μ⟫_ℝ := by
            rw [selfAdjoint_inner_eq hP_sa, real_inner_comm]
          rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        have hmid : ∑ i, 2 * α i * ⟪A i v, P μ⟫_ℝ = 2 * ⟪μ, P μ⟫_ℝ := by
          have : ∑ i, 2 * α i * ⟪A i v, P μ⟫_ℝ = 2 * ∑ i, ⟪α i • A i v, P μ⟫_ℝ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_left]; ring
          rw [this, ← sum_inner, hmean]
        rw [hmid]; ring
      linarith
    have hdec (n : ℕ) : ⟪x (n + 1), P (x (n + 1))⟫_ℝ ≤ θ * ⟪x n, P (x n)⟫_ℝ := by
      rw [hstep n]
      have h1 : ⟪(∑ i, α i • A i) (x n), P ((∑ i, α i • A i) (x n))⟫_ℝ -
          ⟪x n, P (x n)⟫_ℝ ≤ -ε * ‖x n‖ ^ 2 := by
        calc ⟪(∑ i, α i • A i) (x n), P ((∑ i, α i • A i) (x n))⟫_ℝ - ⟪x n, P (x n)⟫_ℝ
            ≤ (∑ i, α i * ⟪A i (x n), P (A i (x n))⟫_ℝ) - ⟪x n, P (x n)⟫_ℝ := by
              linarith [hquad_cvx (x n)]
          _ = ∑ i, α i * (⟪A i (x n), P (A i (x n))⟫_ℝ - ⟪x n, P (x n)⟫_ℝ) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
          _ ≤ ∑ i, α i * (-ε * ‖x n‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i (x n)) (hα i)
          _ = (∑ i, α i) * (-ε * ‖x n‖ ^ 2) := (Finset.sum_mul _ _ _).symm
          _ = -ε * ‖x n‖ ^ 2 := by rw [hsum, one_mul]
      have h2 : (ε / ‖P‖) * ⟪x n, P (x n)⟫_ℝ ≤ ε * ‖x n‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (hP_le (x n)) (div_pos hε hP_pos).le
        have heq : (ε / ‖P‖) * (‖P‖ * ‖x n‖ ^ 2) = ε * ‖x n‖ ^ 2 := by field_simp [hP_pos.ne']
        linarith
      exact (by linarith : _ ≤ (1 - ε / ‖P‖) * ⟪x n, P (x n)⟫_ℝ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hP_nn _))
    have hiter (n : ℕ) : ⟪x n, P (x n)⟫_ℝ ≤ θ ^ n * ⟪x 0, P (x 0)⟫_ℝ := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc ⟪x (n + 1), P (x (n + 1))⟫_ℝ
            ≤ θ * ⟪x n, P (x n)⟫_ℝ := hdec n
          _ ≤ θ * (θ ^ n * ⟪x 0, P (x 0)⟫_ℝ) := mul_le_mul_of_nonneg_left ih hθ0.le
          _ = θ ^ (n + 1) * ⟪x 0, P (x 0)⟫_ℝ := by rw [pow_succ']; ring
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
    have hrhs : (Real.sqrt (‖P‖ / c) * r ^ k * ‖x 0‖) ^ 2 = (‖P‖ / c) * (r ^ k) ^ 2 * ‖x 0‖ ^ 2 :=
      by rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le)]
    exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)

/-- **Norm-bounded structured uncertainty robust stability (`25.13`, `[zhou1996]`).**
Consider an uncertain system `x'(t) = (A + B Δ(t) C) x(t)` on arbitrary complete real Hilbert
spaces `H, U, Y` with `‖Δ t‖ ≤ ρ` for all `t : ℝ`.
1. By `lmi_schur_complement_iff`, for any `τ > 0`, the scaled LMI
   `⟪x, (A† P + P A + τ ρ² C† C) x⟫ + 2 ⟪P x, B w⟫ - τ ‖w‖² ≤ -ε ‖x‖²` (for all `x, w`)
   is equivalent to the Riccati inequality
   `⟪x, (A† P + P A + τ ρ² C† C + τ⁻¹ P B B† P) x⟫ ≤ -ε ‖x‖²` (for all `x`).
2. Whenever this LMI holds with coercive self-adjoint `P` (`c ‖x‖² ≤ ⟪x, P x⟫`, `c > 0`, `ε > 0`),
   every differentiable trajectory decays exponentially at uniform rate `ε / (2 ‖P‖)`.
This differs from `[zhou1996]` by operating on arbitrary complete real Hilbert spaces `H, U, Y`. -/
@[main_result, cite zhou1996 "Theorem 11.4 (Small-gain robust stability)" (relation := adapted)]
theorem norm_bounded_uncertainty_robust_stability (sys : LTISystem H U Y)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P)
    {c ε ρ τ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hτ : 0 < τ)
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ) :
    ((∀ (x : H) (w : U),
        ⟪x, (sys.A.adjoint.comp P + P.comp sys.A +
            (τ * ρ ^ 2) • sys.C.adjoint.comp sys.C) x⟫_ℝ +
          2 * ⟪P x, sys.B w⟫_ℝ - τ * ‖w‖ ^ 2 ≤ -ε * ‖x‖ ^ 2) ↔
      ∀ x : H,
        ⟪x, (sys.A.adjoint.comp P + P.comp sys.A +
            (τ * ρ ^ 2) • sys.C.adjoint.comp sys.C +
            τ⁻¹ • P.comp (sys.B.comp (sys.B.adjoint.comp P))) x⟫_ℝ ≤ -ε * ‖x‖ ^ 2) ∧
    ((∀ (x : H) (w : U),
        ⟪x, (sys.A.adjoint.comp P + P.comp sys.A +
            (τ * ρ ^ 2) • sys.C.adjoint.comp sys.C) x⟫_ℝ +
          2 * ⟪P x, sys.B w⟫_ℝ - τ * ‖w‖ ^ 2 ≤ -ε * ‖x‖ ^ 2) →
      ∀ (Δ : ℝ → (Y →L[ℝ] U)), (∀ t : ℝ, ‖Δ t‖ ≤ ρ) →
        ∀ (x : ℝ → H),
          (∀ t : ℝ, HasDerivAt x (sys.A (x t) + sys.B (Δ t (sys.C (x t)))) t) →
          ∀ t ≥ 0,
            ‖x t‖ ≤ Real.sqrt (‖P‖ / c) * Real.exp (-(ε / (2 * ‖P‖)) * t) * ‖x 0‖) := by
  constructor
  · let Q : H →L[ℝ] H := sys.A.adjoint.comp P + P.comp sys.A +
      (τ * ρ ^ 2) • sys.C.adjoint.comp sys.C + ε • ContinuousLinearMap.id ℝ H
    let S : U →L[ℝ] H := P.comp sys.B
    let R : U →L[ℝ] U := (-τ) • ContinuousLinearMap.id ℝ U
    let R_inv : U →L[ℝ] U := (-τ⁻¹) • ContinuousLinearMap.id ℝ U
    have hR_sa : IsSelfAdjoint R := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      apply ContinuousLinearMap.ext; intro u
      have hid : (ContinuousLinearMap.id ℝ U).adjoint = ContinuousLinearMap.id ℝ U := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact star_one (R := U →L[ℝ] U)
      simp [R, map_smul, hid]
    have hRR : R.comp R_inv = ContinuousLinearMap.id ℝ U := by
      apply ContinuousLinearMap.ext; intro u
      simp [R, R_inv, hτ.ne']
    have hR_nsd : ∀ u : U, ⟪u, R u⟫_ℝ ≤ 0 := fun u ↦ by
      simp only [R, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖u‖]
    have hschur := (lmi_schur_complement_iff Q S hR_sa hRR).2 hR_nsd
    have hS_adj : S.adjoint = sys.B.adjoint.comp P := by
      dsimp only [S]
      rw [ContinuousLinearMap.adjoint_comp, show P.adjoint = P from hP_sa]
    constructor
    · intro hlmi x
      have h1 : ∀ (x' : H) (w : U), ⟪x', Q x'⟫_ℝ + 2 * ⟪x', S w⟫_ℝ + ⟪w, R w⟫_ℝ ≤ 0 := by
        intro x' w
        have h := hlmi x' w
        have hpx : ⟪x', S w⟫_ℝ = ⟪P x', sys.B w⟫_ℝ := selfAdjoint_inner_eq hP_sa x' (sys.B w)
        simp only [Q, R, add_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hpx]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          inner_add_right, real_inner_smul_right] at h
        linarith
      have h2 := hschur.mp h1 x
      simp only [Q, S, R_inv, hS_adj, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
        inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2 ⊢
      linarith
    · intro hric x w
      have h1 : ∀ x' : H, ⟪x', (Q - S.comp (R_inv.comp S.adjoint)) x'⟫_ℝ ≤ 0 := fun x' ↦ by
        have h := hric x'
        simp only [Q, S, R_inv, hS_adj, sub_apply, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
          inner_sub_right, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq] at h ⊢
        linarith
      have h2 := hschur.mpr h1 x w
      have hpx : ⟪x, S w⟫_ℝ = ⟪P x, sys.B w⟫_ℝ := selfAdjoint_inner_eq hP_sa x (sys.B w)
      simp only [Q, R, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hpx] at h2
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        inner_add_right, real_inner_smul_right]
      linarith
  · intro hlmi Δ hΔ x hxd t ht
    by_cases hsub : Subsingleton H
    · have : x t = 0 := Subsingleton.elim _ _
      simp [this]
    have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hP_pos : 0 < ‖P‖ := by
      by_contra hle; push Not at hle
      have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
      obtain ⟨v, hv0⟩ := exists_ne (0 : H)
      have h1 := hcoer v
      rw [hP0, zero_apply, inner_zero_right] at h1
      exact not_lt_of_ge h1 (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv0)))
    let α : ℝ := ε / (2 * ‖P‖)
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ
    have hV_deriv (s : ℝ) : HasDerivAt (fun r ↦ ⟪x r, P (x r)⟫_ℝ)
        (2 * ⟪P (x s), sys.A (x s) + sys.B (Δ s (sys.C (x s)))⟫_ℝ) s :=
      hasDerivAt_quad hP_sa (hxd s)
    have hV_le (s : ℝ) :
        2 * ⟪P (x s), sys.A (x s) + sys.B (Δ s (sys.C (x s)))⟫_ℝ ≤ -2 * α * ⟪x s, P (x s)⟫_ℝ := by
      have hl := hlmi (x s) (Δ s (sys.C (x s)))
      have hbd : ‖Δ s (sys.C (x s))‖ ^ 2 ≤ ρ ^ 2 * ‖sys.C (x s)‖ ^ 2 := by
        have h1 : ‖Δ s (sys.C (x s))‖ ≤ ρ * ‖sys.C (x s)‖ :=
          ((Δ s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hΔ s) (norm_nonneg _))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [mul_pow] at hsq
      have hC_eq : ⟪x s, sys.C.adjoint (sys.C (x s))⟫_ℝ = ‖sys.C (x s)‖ ^ 2 := by
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      have hA_eq : 2 * ⟪P (x s), sys.A (x s)⟫_ℝ =
          ⟪x s, (sys.A.adjoint.comp P + P.comp sys.A) (x s)⟫_ℝ := by
        simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
        have h1 : ⟪P (x s), sys.A (x s)⟫_ℝ = ⟪x s, sys.A.adjoint (P (x s))⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        have h2 : ⟪P (x s), sys.A (x s)⟫_ℝ = ⟪x s, P (sys.A (x s))⟫_ℝ :=
          (selfAdjoint_inner_eq hP_sa _ _).symm
        linarith
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        inner_add_right, real_inner_smul_right, hC_eq] at hl
      have hP_bd : ⟪x s, P (x s)⟫_ℝ ≤ ‖P‖ * ‖x s‖ ^ 2 :=
        (real_inner_le_norm _ _).trans (by
          have := mul_le_mul_of_nonneg_left (P.le_opNorm (x s)) (norm_nonneg (x s))
          linarith)
      have hrate : 2 * α * ⟪x s, P (x s)⟫_ℝ ≤ ε * ‖x s‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hP_bd (by positivity : 0 ≤ 2 * α)
        have heq : 2 * α * (‖P‖ * ‖x s‖ ^ 2) = ε * ‖x s‖ ^ 2 := by
          dsimp [α]; field_simp [hP_pos.ne']
        linarith
      rw [inner_add_right, mul_add, hA_eq]
      simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
      nlinarith
    have hgd : ∀ s : ℝ, deriv g s ≤ 0 := fun s ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * α * r))
          (2 * α * Real.exp (2 * α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * α)).exp
      have hd : HasDerivAt g
          (2 * α * Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ +
            Real.exp (2 * α * s) * (2 * ⟪P (x s), sys.A (x s) + sys.B (Δ s (sys.C (x s)))⟫_ℝ))
          s := he.mul (hV_deriv s)
      rw [hd.deriv]
      nlinarith [hV_le s, Real.exp_pos (2 * α * s)]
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

omit [CompleteSpace H] [CompleteSpace H'] [CompleteSpace U] [CompleteSpace Y] in
/-- **Structured diagonal `D`-scaling robust stability (`25.13`, `[megretski1997]`).**
Consider a multi-block feedback interconnection with `m` uncertainty channels on arbitrary real
normed spaces `E i` (`i : Fin m`), where each block satisfies `‖w_i τ‖ ≤ ‖y_i τ‖` pointwise (hence
the `D`-scaled hard IQC `∑_i d_i ∫_0^T (‖y_i‖² - ‖w_i‖²) ≥ 0` for any positive scalings `d_i > 0`).
If there exist positive scalings `d_i > 0` and margin `ε > 0` such that the `D`-scaled loop
satisfies `∑_i d_i ∫_0^T (‖w_i‖² - ‖y_i‖²) ≤ -(ε) ∑_i d_i ∫_0^T ‖y_i‖² + C`, then the
unweighted total `L²` output energy is uniformly bounded by
`∑_i ∫_0^T ‖y_i τ‖² ≤ C / (ε * min_i d_i)` (assuming `m > 0`).
This differs from `[megretski1997]` by operating on arbitrary real normed spaces `E i`. -/
@[main_result, cite megretski1997 "Section III (D-scaling multiplier for block uncertainty)"
    (relation := adapted)]
theorem structured_d_scaling_robust_stability {m : ℕ} (hm : 0 < m)
    {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)]
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    {ε C : ℝ} (hε : 0 < ε)
    (y w : ∀ i : Fin m, ℝ → E i)
    (_hy : ∀ i, Continuous (y i)) (_hw : ∀ i, Continuous (w i))
    (hblock : ∀ (i : Fin m) (τ : ℝ), ‖w i τ‖ ≤ ‖y i τ‖)
    (hdiss : ∀ T ≥ 0,
      ∑ i : Fin m, d i * (∫ τ in (0 : ℝ)..T, (‖y i τ‖ ^ 2 - ‖w i τ‖ ^ 2)) ≤
        -ε * (∑ i : Fin m, d i * (∫ τ in (0 : ℝ)..T, ‖y i τ‖ ^ 2)) + C) :
    let dmin : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ d
    0 < dmin ∧ ∀ T ≥ 0, ∑ i : Fin m, ∫ τ in (0 : ℝ)..T, ‖y i τ‖ ^ 2 ≤ C / (ε * dmin) := by
  intro dmin
  have hdmin_pos : 0 < dmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ d
    change 0 < Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ d
    rw [hi₀]; exact hd i₀
  refine ⟨hdmin_pos, fun T hT ↦ ?_⟩
  have hqi : 0 ≤ ∑ i : Fin m, d i * (∫ τ in (0 : ℝ)..T, (‖y i τ‖ ^ 2 - ‖w i τ‖ ^ 2)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le
      (intervalIntegral.integral_nonneg hT fun τ _ ↦ by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hblock i τ) 2
        linarith)
  have hsc_bd : ε * (∑ i : Fin m, d i * (∫ τ in (0 : ℝ)..T, ‖y i τ‖ ^ 2)) ≤ C := by
    linarith [hdiss T hT]
  have hmin_le : dmin * (∑ i : Fin m, ∫ τ in (0 : ℝ)..T, ‖y i τ‖ ^ 2) ≤
      ∑ i : Fin m, d i * (∫ τ in (0 : ℝ)..T, ‖y i τ‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i))
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  rw [le_div_iff₀ (mul_pos hε hdmin_pos)]
  have := mul_le_mul_of_nonneg_left hmin_le hε.le
  linarith

end OptimizationDynamics.Systems
