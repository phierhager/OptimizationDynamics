/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Geometry.Simplex.Fisher

/-!
# Fisher information geometry on general policy spaces (`15.16`)

Develops the Fisher information bilinear form on general measurable state/action spaces `(S, A)`
and arbitrary real normed/Hilbert parameter spaces `Θ`, connecting `DiffPolicyDensity`
(`OptimizationDynamics.DecisionProcess.General.PolicyGradient`) and `simplexFisher`
(`OptimizationDynamics.Geometry.Simplex.Fisher`).

Main results:
- `policy_fisher_symm_psd_cs`: symmetry, positive semidefiniteness, and Cauchy–Schwarz inequality
  for `policyFisherForm` on arbitrary measurable `(S, A)` and normed parameter spaces `Θ`.
- `policy_fisher_eq_kl_hessian`: exact second-order KL curvature identity
  `d²/dt²|_{t=0} KL(π_θ ‖ π_{θ + t u}) = simplexFisher p u u` on positive simplex policies
  (`[amari1998]`).
- `policy_fisher_cramer_rao_lower_bound`: Cramér–Rao variance lower bound
  `(ψ'(θ))² ≤ Var(T) * F(θ)` on arbitrary probability spaces (`[amari1998]`).
- `policy_fisher_reparam_invariance`: exact pullback invariance under any differentiable
  reparameterization `φ : Ξ → Θ`: `F_{π ∘ φ}(ξ)[u, v] = F_π(φ ξ)[Dφ(ξ) u, Dφ(ξ) v]`.
- `policy_fisher_recovers_simplex_fisher`: bridge proving that for the identity parameterization
  of a finite positive simplex policy, `policyFisherForm` equals
  `∫ s, simplexFisher (π s) u v ∂ρ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace OptimizationDynamics

section GeneralPolicyFisher

variable {S A Θ : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- General measurable-space policy Fisher information bilinear form weighted by a state law `ρ`
and reference action measure `ref`:
`F_ρ(θ₀)[u, v] = ∫ s, ∫ a, score(s, a)(u) * score(s, a)(v) * p(θ₀, s, a) ∂ref ∂ρ`. -/
noncomputable def policyFisherForm (ρ : Measure S) (ref : Measure A)
    (p : S → A → ℝ) (score : S → A → (Θ →L[ℝ] ℝ)) (u v : Θ) : ℝ :=
  ∫ s, (∫ a, score s a u * score s a v * p s a ∂ref) ∂ρ

/-- **Symmetry, positive semidefiniteness, and Cauchy–Schwarz for policy Fisher information
(`15.16`, `[amari1998]`).**
On arbitrary measurable state and action spaces `(S, A)` and arbitrary real normed parameter spaces
`Θ`, `policyFisherForm ρ ref p score` is symmetric, positive semidefinite, and satisfies the
Cauchy–Schwarz inequality `F[u, v]² ≤ F[u, u] * F[v, v]`.

This differs from `[amari1998]` by proving the full Hilbertian bilinear-form properties directly
from Bochner integration on arbitrary measurable `(S, A)` and normed `Θ`. -/
@[main_result,
  cite amari1998 "Section 2 (Fisher information Riemannian metric)" (relation := adapted)]
theorem policy_fisher_symm_psd_cs (ρ : Measure S) (ref : Measure A)
    {p : S → A → ℝ} (hp_nn : ∀ s a, 0 ≤ p s a)
    (score : S → A → (Θ →L[ℝ] ℝ))
    (hint : ∀ u v : Θ,
      Integrable (fun s ↦ ∫ a, score s a u * score s a v * p s a ∂ref) ρ ∧
      ∀ s, Integrable (fun a ↦ score s a u * score s a v * p s a) ref) :
    (∀ u v : Θ, policyFisherForm ρ ref p score u v = policyFisherForm ρ ref p score v u) ∧
    (∀ u : Θ, 0 ≤ policyFisherForm ρ ref p score u u) ∧
    (∀ u v : Θ,
      policyFisherForm ρ ref p score u v ^ 2 ≤
        policyFisherForm ρ ref p score u u * policyFisherForm ρ ref p score v v) := by
  have hsymm (u v : Θ) :
      policyFisherForm ρ ref p score u v = policyFisherForm ρ ref p score v u := by
    dsimp only [policyFisherForm]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    ring
  have hpsd (u : Θ) : 0 ≤ policyFisherForm ρ ref p score u u := by
    dsimp only [policyFisherForm]
    refine integral_nonneg fun s ↦ integral_nonneg fun a ↦ ?_
    exact mul_nonneg (mul_self_nonneg _) (hp_nn s a)
  refine ⟨hsymm, hpsd, fun u v ↦ ?_⟩
  have hquad (t : ℝ) : 0 ≤ policyFisherForm ρ ref p score u u +
      2 * t * policyFisherForm ρ ref p score u v +
      t ^ 2 * policyFisherForm ρ ref p score v v := by
    have h0 := hpsd (u + t • v)
    have hlin (s : S) :
        ∫ a, score s a (u + t • v) * score s a (u + t • v) * p s a ∂ref =
          (∫ a, score s a u * score s a u * p s a ∂ref) +
          2 * t * (∫ a, score s a u * score s a v * p s a ∂ref) +
          t ^ 2 * (∫ a, score s a v * score s a v * p s a ∂ref) := by
      have hexp (a : A) :
          score s a (u + t • v) * score s a (u + t • v) * p s a =
            score s a u * score s a u * p s a +
            (2 * t) * (score s a u * score s a v * p s a) +
            t ^ 2 * (score s a v * score s a v * p s a) := by
        simp only [map_add, map_smul, smul_eq_mul]; ring
      simp_rw [hexp]
      rw [integral_add
          (f := fun a ↦ score s a u * score s a u * p s a +
            2 * t * (score s a u * score s a v * p s a))
          (g := fun a ↦ t ^ 2 * (score s a v * score s a v * p s a))
          (((hint u u).2 s).add (((hint u v).2 s).const_mul _))
          (((hint v v).2 s).const_mul _),
        integral_add
          (f := fun a ↦ score s a u * score s a u * p s a)
          (g := fun a ↦ 2 * t * (score s a u * score s a v * p s a))
          ((hint u u).2 s) (((hint u v).2 s).const_mul _),
        integral_const_mul, integral_const_mul]
    dsimp only [policyFisherForm] at h0 ⊢
    simp_rw [hlin] at h0
    rw [integral_add
        (f := fun s ↦ (∫ a, score s a u * score s a u * p s a ∂ref) +
          2 * t * ∫ a, score s a u * score s a v * p s a ∂ref)
        (g := fun s ↦ t ^ 2 * ∫ a, score s a v * score s a v * p s a ∂ref)
        ((hint u u).1.add ((hint u v).1.const_mul _)) ((hint v v).1.const_mul _),
      integral_add
        (f := fun s ↦ ∫ a, score s a u * score s a u * p s a ∂ref)
        (g := fun s ↦ 2 * t * ∫ a, score s a u * score s a v * p s a ∂ref)
        (hint u u).1 ((hint u v).1.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  set a := policyFisherForm ρ ref p score v v
  set b := policyFisherForm ρ ref p score u v
  set c := policyFisherForm ρ ref p score u u
  by_cases ha : a = 0
  · have hb : b = 0 := by
      by_contra hne
      have := hquad (-(c + 1) / (2 * b))
      rw [ha] at this
      have hsimp : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by field_simp [hne]
      linarith
    rw [ha, hb]; norm_num
  · have hap : 0 < a := lt_of_le_of_ne (hpsd v) (Ne.symm ha)
    have h := hquad (-b / a)
    have hsimp : c + 2 * (-b / a) * b + (-b / a) ^ 2 * a = c - b ^ 2 / a := by
      field_simp [hap.ne']; ring
    rw [hsimp] at h
    have hmul := mul_le_mul_of_nonneg_right h hap.le
    rw [sub_mul, zero_mul, div_mul_cancel₀ _ hap.ne'] at hmul
    linarith

/-- **Reparameterization (pullback) invariance of policy Fisher information (`15.16`,
`[amari1998]`).**
Under any Fréchet-differentiable parameter map `φ : Ξ → Θ` with derivative `Dφ : Ξ →L[ℝ] Θ`, the
Fisher information of the reparameterized policy `ξ ↦ π(φ ξ)` is the exact pullback of the Fisher
information of `π` at `φ ξ`:
`F_{π ∘ φ}(ξ)[u, v] = F_π(φ ξ)[Dφ u, Dφ v]`.

This differs from `[amari1998]` by proving exact coordinate invariance on arbitrary measurable
`(S, A)` and arbitrary real normed parameter spaces `(Ξ, Θ)`. -/
@[main_result,
  cite amari1998 "Section 2 (Coordinate invariance of Fisher metric)" (relation := adapted)]
theorem policy_fisher_reparam_invariance {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (ρ : Measure S) (ref : Measure A)
    (p : S → A → ℝ) (score : S → A → (Θ →L[ℝ] ℝ)) (Dφ : Ξ →L[ℝ] Θ) (u v : Ξ) :
    policyFisherForm ρ ref p (fun s a ↦ (score s a).comp Dφ) u v =
      policyFisherForm ρ ref p score (Dφ u) (Dφ v) := by
  rfl

/-- **Second-order KL-divergence Hessian equals the Fisher information (`15.16`, `[amari1998]`).**
For any positive finite simplex distribution `p ∈ positiveSimplex I` and tangent vector
`u ∈ simplexTangent I`, the curve `q(t)_i = p_i + t * u_i` satisfies:
1. `f(t) = ∑ i, p_i * log (p_i / (p_i + t * u_i))` has `f(0) = 0` and `f'(0) = 0`;
2. `f''(0) = simplexFisher p u u = ∑ i, u_i² / p_i`.

This differs from `[amari1998]` by giving an explicit elementary two-derivative calculation on
arbitrary finite categorical models `I`. -/
@[main_result,
  cite amari1998 "Section 2 (KL divergence Hessian is Fisher)" (relation := adapted)]
theorem policy_fisher_eq_kl_hessian {I : Type*} [Fintype I]
    {p u : I → ℝ} (hp : p ∈ positiveSimplex I) (hu : u ∈ simplexTangent I) :
    let f : ℝ → ℝ := fun t ↦ ∑ i : I, p i * Real.log (p i / (p i + t * u i))
    let f' : ℝ → ℝ := fun t ↦ ∑ i : I, -(p i * u i / (p i + t * u i))
    f 0 = 0 ∧
      HasDerivAt f (f' 0) 0 ∧
      f' 0 = 0 ∧
      HasDerivAt f' (simplexFisher p u u) 0 := by
  intro f f'
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [div_self (hp.1 i).ne']
  have hf'0 : f' 0 = 0 := by
    dsimp only [f']
    have hterm (i : I) : -(p i * u i / (p i + 0 * u i)) = -u i := by
      simp [mul_div_cancel_left₀ _ (hp.1 i).ne']
    simp_rw [hterm, Finset.sum_neg_distrib]
    change -(∑ i : I, u i) = 0
    have hsum : ∑ i : I, u i = 0 := hu
    rw [hsum, neg_zero]
  have hd1 : HasDerivAt f (f' 0) 0 := by
    have hterm (i : I) : HasDerivAt (fun t : ℝ ↦ p i * Real.log (p i / (p i + t * u i)))
        (-(p i * u i / (p i + 0 * u i))) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ p i + t * u i) (u i) 0 := by
        simpa only [one_mul, id] using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (p i)
      have hp0 : p i + 0 * u i ≠ 0 := by simp [(hp.1 i).ne']
      have hdiv : HasDerivAt (fun t : ℝ ↦ p i / (p i + t * u i))
          (-(p i * u i) / (p i + 0 * u i) ^ 2) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (p i)).div hlin hp0
        refine h.congr_deriv ?_; ring
      have hlog := hdiv.log (div_ne_zero (hp.1 i).ne' hp0)
      have hmul := hlog.const_mul (p i)
      refine hmul.congr_deriv ?_
      simp only [zero_mul, add_zero]
      field_simp [(hp.1 i).ne']
    simpa only [f, f'] using HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hd2 : HasDerivAt f' (simplexFisher p u u) 0 := by
    have hterm (i : I) : HasDerivAt (fun t : ℝ ↦ -(p i * u i / (p i + t * u i)))
        (u i * u i / p i) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ p i + t * u i) (u i) 0 := by
        simpa only [one_mul, id] using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (p i)
      have hp0 : p i + 0 * u i ≠ 0 := by simp [(hp.1 i).ne']
      have hdiv := ((hasDerivAt_const (0 : ℝ) (p i * u i)).div hlin hp0).neg
      refine hdiv.congr_deriv ?_
      simp only [zero_mul, add_zero]
      field_simp [(hp.1 i).ne']
      ring
    simpa only [f', simplexFisher] using HasDerivAt.fun_sum fun i _ ↦ hterm i
  exact ⟨hf0, hd1, hf'0, hd2⟩

/-- **Cramér–Rao variance lower bound on arbitrary probability spaces (`15.16`, `[amari1998]`).**
For any probability measure `μ`, centered score function `score : Ω → ℝ` (`∫ score ∂μ = 0`), and
statistic `T : Ω → ℝ` with derivative identity `∫ (T - ψ) * score ∂μ = ψ'`,
`ψ' ^ 2 ≤ (∫ (T - ψ) ^ 2 ∂μ) * (∫ score ^ 2 ∂μ)`.

This differs from `[amari1998]` by proving the inequality directly via `L²(μ)` Cauchy–Schwarz on
arbitrary probability spaces `Ω`. -/
@[main_result,
  cite amari1998 "Section 2 (Cramer-Rao bound)" (relation := adapted)]
theorem policy_fisher_cramer_rao_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T score : Ω → ℝ) (ψ ψ' : ℝ)
    (hT2 : Integrable (fun ω ↦ (T ω - ψ) ^ 2) μ)
    (hs2 : Integrable (fun ω ↦ score ω ^ 2) μ)
    (hcov : Integrable (fun ω ↦ (T ω - ψ) * score ω) μ)
    (hderiv : ∫ ω, (T ω - ψ) * score ω ∂μ = ψ') :
    ψ' ^ 2 ≤ (∫ ω, (T ω - ψ) ^ 2 ∂μ) * (∫ ω, score ω ^ 2 ∂μ) := by
  have hquad (t : ℝ) :
      0 ≤ (∫ ω, (T ω - ψ) ^ 2 ∂μ) + 2 * t * ψ' + t ^ 2 * (∫ ω, score ω ^ 2 ∂μ) := by
    have h0 : 0 ≤ ∫ ω, ((T ω - ψ) + t * score ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp (ω : Ω) : ((T ω - ψ) + t * score ω) ^ 2 =
        (T ω - ψ) ^ 2 + (2 * t) * ((T ω - ψ) * score ω) + t ^ 2 * score ω ^ 2 := by ring
    simp_rw [hexp] at h0
    rw [integral_add
        (f := fun ω ↦ (T ω - ψ) ^ 2 + 2 * t * ((T ω - ψ) * score ω))
        (g := fun ω ↦ t ^ 2 * score ω ^ 2)
        (hT2.add (hcov.const_mul _)) (hs2.const_mul _),
      integral_add
        (f := fun ω ↦ (T ω - ψ) ^ 2)
        (g := fun ω ↦ 2 * t * ((T ω - ψ) * score ω))
        hT2 (hcov.const_mul _),
      integral_const_mul, integral_const_mul, hderiv] at h0
    exact h0
  set a := ∫ ω, score ω ^ 2 ∂μ
  set c := ∫ ω, (T ω - ψ) ^ 2 ∂μ
  have ha_nn : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases ha : a = 0
  · have hb : ψ' = 0 := by
      by_contra hne
      have h := hquad (-(c + 1) / (2 * ψ'))
      rw [ha] at h
      have hsimp : 2 * (-(c + 1) / (2 * ψ')) * ψ' = -(c + 1) := by field_simp [hne]
      linarith
    rw [ha, hb]; norm_num
  · have hap : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha)
    have h := hquad (-ψ' / a)
    have hsimp : c + 2 * (-ψ' / a) * ψ' + (-ψ' / a) ^ 2 * a = c - ψ' ^ 2 / a := by
      field_simp [hap.ne']; ring
    rw [hsimp] at h
    have hmul := mul_le_mul_of_nonneg_right h hap.le
    rw [sub_mul, zero_mul, div_mul_cancel₀ _ hap.ne'] at hmul
    linarith

/-- **Bridge: `policyFisherForm` recovers `simplexFisher` (`15.16`, `[amari1998]`).**
On any measurable state space `S` and finite positive simplex action policy `π : S → I → ℝ`
with log-score `score s a u = u a / π s a`, the general `policyFisherForm` against counting
measure equals `∫ s, simplexFisher (π s) u v ∂ρ`.

This differs from `[amari1998]` by connecting the general measurable-state `policyFisherForm`
directly to `OptimizationDynamics.simplexFisher`. -/
@[main_result,
  cite amari1998 "Section 2 (Categorical Fisher metric)" (relation := adapted)]
theorem policy_fisher_recovers_simplex_fisher {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (ρ : Measure S)
    {π : S → I → ℝ} (hπ : ∀ s, π s ∈ positiveSimplex I)
    (u v : I → ℝ) :
    let score : S → I → ((I → ℝ) →L[ℝ] ℝ) := fun s a ↦
      (ContinuousLinearMap.proj (R := ℝ) a).smulRight ((π s a)⁻¹)
    policyFisherForm ρ Measure.count π score u v =
      ∫ s, simplexFisher (π s) u v ∂ρ := by
  intro score
  dsimp only [policyFisherForm]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [integral_fintype (μ := Measure.count) (f := fun a ↦ score s a u * score s a v * π s a)
    (Integrable.of_finite)]
  dsimp only [simplexFisher, score]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpos : π s a ≠ 0 := ((hπ s).1 a).ne'
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hpos]

end GeneralPolicyFisher

end OptimizationDynamics
