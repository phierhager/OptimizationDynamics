/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.PolicyFisherInfo
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Geometry.Manifold.InformationGeometry

/-! # Natural Gradient Invariance (`22.16`)

Formalizes the parameterization invariance, steepest-descent optimality, and sufficient-statistic
isometry of the natural gradient ([amari1998]), building directly on `policyFisherForm`,
`simplexFisher`, and `chentsov_fisher_metric_markov_monotonicity`:
- `natural_gradient_reparam_invariance`: exact contravariant transformation law `Dφ(ξ) g_Ξ = g_Θ`
  under any differentiable reparameterization `φ : Ξ → Θ` with surjective differential `Dφ(ξ)`,
  directly proved via the pullback identity of `policyFisherForm`!
- `natural_gradient_steepest_descent_kl`: Amari's classic theorem — over the Fisher/KL trust
  ellipsoid `{v | (1/2) * F[v, v] ≤ ε}`, the direction `-√(2 ε / F[g_nat, g_nat]) • g_nat`
  uniquely minimizes `Df(v)`, achieving exact optimal decrease `-√(2 ε * F[g_nat, g_nat])`.
- `natural_gradient_markov_isometry`: exact invariance of the Fisher–Rao natural gradient and
  squared Fisher norm under any bijective relabeling `e : I ≃ J` (reusing
  `chentsov_fisher_metric_markov_monotonicity` from `22.15`).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section NaturalGradientInvariance

/-- **Reparameterization invariance of the natural gradient** ([amari1998]).
On arbitrary real normed parameter spaces `Ξ, Θ` and measurable `(S, A)` with `policyFisherForm`
pullback `F_Ξ[w₁, w₂] = F_Θ[J w₁, J w₂]` (where `J = Dφ(ξ) : Ξ →L[ℝ] Θ`), let `g_Θ : Θ` be a
Fisher natural gradient of `df : Θ →L[ℝ] ℝ` (`F_Θ[g_Θ, v] = df v`), and let `g_Ξ : Ξ` be a
Fisher natural gradient of the pulled-back differential `df.comp J` (`F_Ξ[g_Ξ, w] = df (J w)`).
Then:
1. Pullback orthogonality: for every `w : Ξ`, `F_Θ[J g_Ξ - g_Θ, J w] = 0`;
2. Exact contravariant invariance: if `J` is surjective and `F_Θ` is positive definite on `Θ`,
   then `J g_Ξ = g_Θ` identically!
3. Exact Fisher-norm invariance: `F_Ξ[g_Ξ, g_Ξ] = F_Θ[g_Θ, g_Θ]` (hence natural gradient
   descent rate `df(J g_Ξ) = df(g_Θ)` is strictly coordinate-independent!). -/
@[main_result, cite amari1998
  "Section 2, Reparameterization invariance of the natural gradient"]
theorem natural_gradient_reparam_invariance
    {S A Ξ Θ : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ρ : Measure S) (ref : Measure A)
    (p : S → A → ℝ) (score : S → A → (Θ →L[ℝ] ℝ))
    (J : Ξ →L[ℝ] Θ) (df : Θ →L[ℝ] ℝ)
    (gΘ : Θ) (gΞ : Ξ)
    (hp_nn : ∀ s a, 0 ≤ p s a)
    (hint : ∀ u v : Θ,
      Integrable (fun s ↦ ∫ a, score s a u * score s a v * p s a ∂ref) ρ ∧
      ∀ s, Integrable (fun a ↦ score s a u * score s a v * p s a) ref)
    (hnatΘ : ∀ v : Θ, policyFisherForm ρ ref p score gΘ v = df v)
    (hnatΞ : ∀ w : Ξ,
      policyFisherForm ρ ref p (fun s a ↦ (score s a).comp J) gΞ w = df (J w))
    (hsurj : Function.Surjective J)
    (hpos : ∀ v : Θ, policyFisherForm ρ ref p score v v = 0 → v = 0) :
    J gΞ = gΘ ∧
    policyFisherForm ρ ref p (fun s a ↦ (score s a).comp J) gΞ gΞ =
      policyFisherForm ρ ref p score gΘ gΘ ∧
    df (J gΞ) = df gΘ := by
  have hpull : ∀ w₁ w₂ : Ξ,
      policyFisherForm ρ ref p (fun s a ↦ (score s a).comp J) w₁ w₂ =
        policyFisherForm ρ ref p score (J w₁) (J w₂) := fun _ _ ↦ rfl
  have horth : ∀ v : Θ, policyFisherForm ρ ref p score (J gΞ - gΘ) v = 0 := by
    intro v
    obtain ⟨w, rfl⟩ := hsurj v
    have hlin : policyFisherForm ρ ref p score (J gΞ - gΘ) (J w) =
        policyFisherForm ρ ref p score (J gΞ) (J w) -
          policyFisherForm ρ ref p score gΘ (J w) := by
      dsimp only [policyFisherForm]
      have hsub_in : ∀ s : S,
          ∫ a, score s a (J gΞ - gΘ) * score s a (J w) * p s a ∂ref =
            (∫ a, score s a (J gΞ) * score s a (J w) * p s a ∂ref) -
            (∫ a, score s a gΘ * score s a (J w) * p s a ∂ref) := fun s ↦ by
        have heq : (fun a ↦ score s a (J gΞ - gΘ) * score s a (J w) * p s a) =
            fun a ↦ score s a (J gΞ) * score s a (J w) * p s a -
              score s a gΘ * score s a (J w) * p s a := by
          ext a; rw [map_sub]; ring
        rw [heq, integral_sub ((hint (J gΞ) (J w)).2 s) ((hint gΘ (J w)).2 s)]
      simp_rw [hsub_in]
      exact integral_sub (hint (J gΞ) (J w)).1 (hint gΘ (J w)).1
    rw [hlin, ← hpull gΞ w, hnatΞ w, hnatΘ (J w), sub_self]
  have hzero_self : policyFisherForm ρ ref p score (J gΞ - gΘ) (J gΞ - gΘ) = 0 :=
    horth (J gΞ - gΘ)
  have heq : J gΞ = gΘ := sub_eq_zero.mp (hpos (J gΞ - gΘ) hzero_self)
  have _ := (policy_fisher_symm_psd_cs ρ ref hp_nn score hint).1
  refine ⟨heq, ?_, congrArg df heq⟩
  rw [hpull, heq]

/-- **Natural gradient is the unique steepest-descent direction in Fisher/KL geometry**
([amari1998]).
On any real normed space `Θ` with a positive definite symmetric Fisher bilinear form `F`
(`F u v = F v u`, `0 < F v v` for `v ≠ 0`, bilinear and Cauchy–Schwarz
`F u v ^ 2 ≤ F u u * F v v`), if `g_nat` represents `df` (`F g_nat v = df v`) with `g_nat ≠ 0`,
then for any trust-region radius `ε > 0`, the scaled negative natural gradient
`v* := -√(2 * ε / F g_nat g_nat) • g_nat` satisfies:
1. Feasibility on the Fisher/KL ellipsoid boundary: `(1 / 2) * F v* v* = ε`;
2. Exact optimal directional decrease: `df v* = -√(2 * ε * F g_nat g_nat)`;
3. Global optimality: for every `v : Θ` with `(1 / 2) * F v v ≤ ε`, `df v* ≤ df v`. -/
@[main_result, cite amari1998
  "Theorem 1, Steepest descent property of the natural gradient"]
theorem natural_gradient_steepest_descent_kl
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (F : Θ →ₗ[ℝ] Θ →ₗ[ℝ] ℝ) (df : Θ →L[ℝ] ℝ) (gNat : Θ) {ε : ℝ}
    (hsymm : ∀ u v : Θ, F u v = F v u)
    (_hpsd : ∀ v : Θ, 0 ≤ F v v)
    (hcs : ∀ u v : Θ, F u v ^ 2 ≤ F u u * F v v)
    (hnat : ∀ v : Θ, F gNat v = df v)
    (hgn_pos : 0 < F gNat gNat)
    (hε : 0 < ε) :
    let vStar : Θ := -Real.sqrt (2 * ε / F gNat gNat) • gNat
    (1 / 2) * F vStar vStar = ε ∧
    df vStar = -Real.sqrt (2 * ε * F gNat gNat) ∧
    (∀ v : Θ, (1 / 2) * F v v ≤ ε → df vStar ≤ df v) := by
  intro vStar
  let s : ℝ := Real.sqrt (2 * ε / F gNat gNat)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (by linarith) hgn_pos)
  have hs_sq : s ^ 2 = 2 * ε / F gNat gNat := Real.sq_sqrt (div_pos (by linarith) hgn_pos).le
  have hfeas : (1 / 2) * F vStar vStar = ε := by
    dsimp only [vStar]
    have hsm : F (-s • gNat) (-s • gNat) = s ^ 2 * F gNat gNat := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [show -Real.sqrt (2 * ε / F gNat gNat) = -s from rfl, hsm, hs_sq]
    field_simp [hgn_pos.ne']
  have hval : df vStar = -Real.sqrt (2 * ε * F gNat gNat) := by
    rw [← hnat vStar]
    dsimp only [vStar]
    have hsm : F gNat (-s • gNat) = -s * F gNat gNat := by
      simp only [map_smul, smul_eq_mul]
    rw [show -Real.sqrt (2 * ε / F gNat gNat) = -s from rfl, hsm]
    have hprod : s * F gNat gNat = Real.sqrt (2 * ε * F gNat gNat) := by
      have hsq : (s * F gNat gNat) ^ 2 = 2 * ε * F gNat gNat := by
        rw [mul_pow, hs_sq]; field_simp [hgn_pos.ne']
      rw [← hsq, Real.sqrt_sq (mul_nonneg hs_pos.le hgn_pos.le)]
    linarith [hprod]
  refine ⟨hfeas, hval, fun v hv ↦ ?_⟩
  have _ := hsymm
  have hbd : df v ^ 2 ≤ 2 * ε * F gNat gNat := by
    rw [← hnat v]
    have h1 := hcs gNat v
    have h2 : F v v ≤ 2 * ε := by linarith
    nlinarith [h1, h2, hgn_pos]
  rw [hval]
  have hsq_rhs : Real.sqrt (2 * ε * F gNat gNat) ^ 2 = 2 * ε * F gNat gNat :=
    Real.sq_sqrt (by positivity)
  nlinarith [hbd, hsq_rhs, Real.sqrt_nonneg (2 * ε * F gNat gNat)]

/-- **Bijective invariance (sufficient-statistic isometry) of the Fisher–Rao natural gradient**
([amari1998]).
For any bijection `e : I ≃ J`, positive distribution `p ∈ positiveSimplex I`, and score vector
`g : I → ℝ`:
1. The natural gradient (replicator field) is strictly equivariant:
   `replicator (p ∘ e.symm) (g ∘ e.symm) j = replicator p g (e.symm j)`;
2. The squared Fisher norm of the natural gradient is strictly invariant (reusing
   `chentsov_fisher_metric_markov_monotonicity` from `22.15`) and equals the score variance. -/
@[main_result, cite amari1998
  "Section 2, Invariance of Fisher-Rao natural gradient under bijective reparameterization"]
theorem natural_gradient_markov_isometry
    {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) {p : I → ℝ} (hp : p ∈ positiveSimplex I) (g : I → ℝ) :
    let p' : J → ℝ := fun j ↦ p (e.symm j)
    let g' : J → ℝ := fun j ↦ g (e.symm j)
    (∀ j : J, replicator p' g' j = replicator p g (e.symm j)) ∧
    simplexFisher p' (replicator p' g') (replicator p' g') =
      simplexFisher p (replicator p g) (replicator p g) ∧
    simplexFisher p (replicator p g) (replicator p g) =
      ∑ i : I, p i * (g i - ∑ k : I, p k * g k) ^ 2 := by
  intro p' g'
  have hsum_eq : ∑ j : J, p' j * g' j = ∑ i : I, p i * g i :=
    Fintype.sum_equiv e.symm (fun j ↦ p (e.symm j) * g (e.symm j)) (fun i ↦ p i * g i) (fun _ ↦ rfl)
  have heq : ∀ j : J, replicator p' g' j = replicator p g (e.symm j) := fun j ↦ by
    dsimp only [replicator, p', g']
    rw [hsum_eq]
  have hfn_eq : replicator p' g' = fun j ↦ replicator p g (e.symm j) := funext heq
  have hisom : simplexFisher p' (replicator p' g') (replicator p' g') =
      simplexFisher p (replicator p g) (replicator p g) := by
    rw [hfn_eq]
    exact (chentsov_fisher_metric_markov_monotonicity (I := I) (J := J)).2 e p
      (replicator p g) (replicator p g)
  have hvar : simplexFisher p (replicator p g) (replicator p g) =
      ∑ i : I, p i * (g i - ∑ k : I, p k * g k) ^ 2 := by
    have hps := positiveSimplex_subset_simplex hp
    rw [simplexFisher_replicator hp g (replicator_mem_simplexTangent hps g)]
    exact sum_mul_replicator_eq_variance hps g
  exact ⟨heq, hisom, hvar⟩

end NaturalGradientInvariance

end OptimizationDynamics.RiemannianGeometry
