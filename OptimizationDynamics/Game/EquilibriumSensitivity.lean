/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MixedExtension
public import OptimizationDynamics.Game.Rosen
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Add
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.VI.StrongMonotone

/-!
# Parametric equilibrium sensitivity

Sensitivity and perturbation bounds for variational inequality solutions, strongly monotone
Nash equilibria, Rosen weighted pseudo-gradient equilibria, and finite mixed-extension
approximate Nash equilibria (`10.26`).

## Main results

* `isVISolution_norm_sub_le_operatorDiff`: any two VI solutions for `F` and `G` on the same
  domain satisfy `‖x - y‖ ≤ μ⁻¹ * ‖F y - G y‖` whenever `F` is `μ`-strongly monotone.
* `exists_parametric_lipschitz_solutionMap`: parametric existence, uniqueness, and general
  modulus sensitivity for strongly monotone hemicontinuous VIs; corollary
  `exists_lipschitzWith_parametric_solutionMap` yields global `LipschitzWith (L / μ)` maps.
* `game_nashEquilibrium_norm_sub_le`: quantitative sensitivity of Nash equilibria under
  arbitrary perturbations of differentiable games with strongly monotone pseudo-gradient.
* `rosen_normalizedEquilibrium_norm_sub_le`: Rosen weighted pseudo-gradient sensitivity in
  terms of weighted individual gradient perturbations `∑ i, r i * ‖grad₁ i - grad₂ i‖`.
* `mixedExtension_approxNash_of_lossPerturbation`: uniform loss perturbations of size `ε` map
  every `δ`-Nash equilibrium of a finite game to a `(δ + 2 * ε)`-Nash equilibrium.
-/

@[expose] public section

open Set Finset

namespace OptimizationDynamics

section VISensitivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Operator perturbation sensitivity for strongly monotone VIs (`10.26`).**
If `F` is `μ`-strongly monotone on `s` (`0 < μ`), `x` solves `VI(F, s)`, and `y` solves `VI(G, s)`
for an arbitrary perturbed operator `G`, then `‖x - y‖ ≤ μ⁻¹ * ‖F y - G y‖`. -/
@[main_result, folklore]
theorem isVISolution_norm_sub_le_operatorDiff {F G : E → StrongDual ℝ E} {s : Set E}
    {x y : E} {μ : ℝ} (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s)
    (hx : IsVISolution F s x) (hy : IsVISolution G s y) :
    ‖x - y‖ ≤ μ⁻¹ * ‖F y - G y‖ := by
  by_cases heq : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have h1 : F x (x - y) ≤ 0 := by
    have hx_vi := hx.2 hy.1
    rw [← neg_sub x y, map_neg] at hx_vi
    linarith
  have h2 : 0 ≤ G y (x - y) := hy.2 hx.1
  have hsm := hF hx.1 hy.1
  simp only [sub_apply] at hsm
  have hop : (G y - F y) (x - y) ≤ ‖F y - G y‖ * ‖x - y‖ := by
    rw [← neg_sub (F y) (G y), neg_apply]
    calc -(F y - G y) (x - y) ≤ |(F y - G y) (x - y)| := neg_le_abs _
      _ = ‖(F y - G y) (x - y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F y - G y‖ * ‖x - y‖ := (F y - G y).le_opNorm (x - y)
  simp only [sub_apply] at hop
  have hbound : μ * ‖x - y‖ * ‖x - y‖ ≤ ‖F y - G y‖ * ‖x - y‖ := by
    nlinarith [sq ‖x - y‖]
  have hmul : μ * ‖x - y‖ ≤ ‖F y - G y‖ := (mul_le_mul_iff_left₀ hpos).mp hbound
  rw [inv_mul_eq_div, le_div_iff₀ hμ]
  linarith

/-- Uniform operator-perturbation sensitivity corollary on domain `s`: if `‖F z - G z‖ ≤ ε` for
all `z ∈ s`, then `‖x - y‖ ≤ μ⁻¹ * ε`. -/
theorem isVISolution_norm_sub_le_of_uniformOperatorDiff {F G : E → StrongDual ℝ E} {s : Set E}
    {x y : E} {μ ε : ℝ} (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s)
    (hx : IsVISolution F s x) (hy : IsVISolution G s y)
    (hdiff : ∀ z ∈ s, ‖F z - G z‖ ≤ ε) :
    ‖x - y‖ ≤ μ⁻¹ * ε :=
  (isVISolution_norm_sub_le_operatorDiff hμ hF hx hy).trans
    (mul_le_mul_of_nonneg_left (hdiff y hy.1) (inv_pos.mpr hμ).le)

/-- **Parametric strongly monotone VI equilibrium sensitivity (`10.26`).**
For any parameter space `P` and family `F : P → E → StrongDual ℝ E` uniformly `μ`-strongly
monotone and hemicontinuous on a nonempty closed convex set `s` in a reflexive space `E`, if
`∀ x ∈ s, ‖F p x - F q x‖ ≤ ω p q`, there is a unique solution map `g : P → E` satisfying
`‖g p - g q‖ ≤ μ⁻¹ * ω p q` for all `p, q : P`. -/
@[main_result, folklore]
theorem exists_parametric_lipschitz_solutionMap [NormedSpace.IsReflexive ℝ E]
    {P : Type*} (F : P → E → StrongDual ℝ E) {s : Set E} {μ : ℝ} (ω : P → P → ℝ)
    (hv : Convex ℝ s) (hc : IsClosed s) (hne : s.Nonempty) (hμ : 0 < μ)
    (hF : ∀ p, IsStronglyMonotoneOn μ (F p) s) (hh : ∀ p, IsHemicontinuousOn (F p) s)
    (hmod : ∀ p q, ∀ x ∈ s, ‖F p x - F q x‖ ≤ ω p q) :
    ∃ g : P → E,
      (∀ p, IsVISolution (F p) s (g p)) ∧
      (∀ p x, IsVISolution (F p) s x → x = g p) ∧
      (∀ p q, ‖g p - g q‖ ≤ μ⁻¹ * ω p q) := by
  have hex : ∀ p : P, ∃ x : E, IsVISolution (F p) s x := fun p ↦
    (VI.existsUnique_isVISolution_of_isStronglyMonotoneOn hv hc hne hμ (hF p) (hh p)).exists
  choose g hg using hex
  refine ⟨g, hg, fun p x hx ↦ hx.eq_of_isStronglyMonotoneOn hμ (hF p) (hg p), fun p q ↦ ?_⟩
  exact isVISolution_norm_sub_le_of_uniformOperatorDiff hμ (hF p) (hg p) (hg q) (hmod p q)

/-- Lipschitz parametric solution map on any pseudometric parameter space `P` when
`‖F p x - F q x‖ ≤ L * dist p q` uniformly for `x ∈ s`. -/
theorem exists_lipschitzWith_parametric_solutionMap [NormedSpace.IsReflexive ℝ E]
    {P : Type*} [PseudoMetricSpace P] (F : P → E → StrongDual ℝ E) {s : Set E} {μ L : ℝ}
    (hv : Convex ℝ s) (hc : IsClosed s) (hne : s.Nonempty) (hμ : 0 < μ) (hL : 0 ≤ L)
    (hF : ∀ p, IsStronglyMonotoneOn μ (F p) s) (hh : ∀ p, IsHemicontinuousOn (F p) s)
    (hlip : ∀ p q, ∀ x ∈ s, ‖F p x - F q x‖ ≤ L * dist p q) :
    ∃ g : P → E,
      (∀ p, IsVISolution (F p) s (g p)) ∧
      LipschitzWith (Real.toNNReal (L / μ)) g := by
  obtain ⟨g, hg, _, hdist⟩ :=
    exists_parametric_lipschitz_solutionMap F (fun p q ↦ L * dist p q) hv hc hne hμ hF hh hlip
  refine ⟨g, hg, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have hnn : 0 ≤ L / μ := div_nonneg hL hμ.le
  rw [Real.coe_toNNReal (L / μ) hnn, dist_eq_norm]
  calc ‖g p - g q‖ ≤ μ⁻¹ * (L * dist p q) := hdist p q
    _ = L / μ * dist p q := by ring

end VISensitivity

section GameAndRosenSensitivity

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

private lemma opNorm_weightedOperator_sub_le (G₁ G₂ : Game ι E) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (x : ∀ i, E i)
    (hdiff₁ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₁.loss i (Game.deviate x i z)) (x i))
    (hdiff₂ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₂.loss i (Game.deviate x i z)) (x i)) :
    ‖(G₁.scaleLoss r).operator x - (G₂.scaleLoss r).operator x‖ ≤
      ∑ i, r i * ‖G₁.individualGradient i x - G₂.individualGradient i x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (norm_nonneg _)) fun v ↦ ?_
  rw [sub_apply, Game.operator_scaleLoss_apply G₁ r x v hdiff₁,
    Game.operator_scaleLoss_apply G₂ r x v hdiff₂, Real.norm_eq_abs, ← sum_sub_distrib]
  calc |∑ i, (r i * G₁.individualGradient i x (v i) - r i * G₂.individualGradient i x (v i))|
      ≤ ∑ i, |r i * G₁.individualGradient i x (v i) - r i * G₂.individualGradient i x (v i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, r i * ‖(G₁.individualGradient i x - G₂.individualGradient i x) (v i)‖ := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [show r i * G₁.individualGradient i x (v i) - r i * G₂.individualGradient i x (v i) =
            r i * (G₁.individualGradient i x - G₂.individualGradient i x) (v i) by
              rw [sub_apply]; ring,
          abs_mul, abs_of_nonneg (hr i), Real.norm_eq_abs]
    _ ≤ ∑ i, r i * (‖G₁.individualGradient i x - G₂.individualGradient i x‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hr i)
        exact ((G₁.individualGradient i x - G₂.individualGradient i x).le_opNorm (v i)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _))
    _ = (∑ i, r i * ‖G₁.individualGradient i x - G₂.individualGradient i x‖) * ‖v‖ := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun i _ ↦ by ring

/-- **Rosen weighted equilibrium sensitivity (`10.26`, Rosen 1965).**
For two games `G₁` and `G₂` on identical convex strategy sets and positive weights `r`, if the
weighted pseudo-gradient `(G₁.scaleLoss r).operator` is `μ`-strongly monotone (`0 < μ`), then
any Nash equilibria `x₁` of `G₁` and `x₂` of `G₂` satisfy
`‖x₁ - x₂‖ ≤ μ⁻¹ * ∑ i, r i * ‖G₁.individualGradient i x₂ - G₂.individualGradient i x₂‖`. -/
@[main_result, folklore]
theorem rosen_normalizedEquilibrium_norm_sub_le (G₁ G₂ : Game ι E) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hstrat : ∀ i, G₁.strategies i = G₂.strategies i)
    (hconv : ∀ i, Convex ℝ (G₁.strategies i)) {μ : ℝ} (hμ : 0 < μ)
    (hsm : IsStronglyMonotoneOn μ (G₁.scaleLoss r).operator G₁.profiles)
    {x₁ x₂ : ∀ i, E i} (hx₁ : G₁.IsNashEquilibrium x₁) (hx₂ : G₂.IsNashEquilibrium x₂)
    (hdiff₁_at_x₁ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₁.loss i (Game.deviate x₁ i z)) (x₁ i))
    (hdiff₁_at_x₂ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₁.loss i (Game.deviate x₂ i z)) (x₂ i))
    (hdiff₂_at_x₂ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₂.loss i (Game.deviate x₂ i z)) (x₂ i)) :
    ‖x₁ - x₂‖ ≤ μ⁻¹ * ∑ i, r i * ‖G₁.individualGradient i x₂ - G₂.individualGradient i x₂‖ := by
  have hconv₂ : ∀ i, Convex ℝ (G₂.strategies i) := fun i ↦ by rw [← hstrat i]; exact hconv i
  have hscale_diff₁ :
      ∀ i, DifferentiableAt ℝ (fun z ↦ (G₁.scaleLoss r).loss i (Game.deviate x₁ i z)) (x₁ i) :=
    fun i ↦ (hdiff₁_at_x₁ i).const_smul (r i)
  have hscale_diff₂ :
      ∀ i, DifferentiableAt ℝ (fun z ↦ (G₂.scaleLoss r).loss i (Game.deviate x₂ i z)) (x₂ i) :=
    fun i ↦ (hdiff₂_at_x₂ i).const_smul (r i)
  have hvi₁ : IsVISolution (G₁.scaleLoss r).operator G₁.profiles x₁ :=
    ((G₁.isNashEquilibrium_scaleLoss_iff r hr).mpr hx₁).isVISolution hconv hscale_diff₁
  have hprof : (G₂.scaleLoss r).profiles = G₁.profiles := by
    ext z
    simp only [Game.scaleLoss, Game.mem_profiles, hstrat]
  have hvi₂ : IsVISolution (G₂.scaleLoss r).operator G₁.profiles x₂ := by
    have hvi_g2 :=
      ((G₂.isNashEquilibrium_scaleLoss_iff r hr).mpr hx₂).isVISolution hconv₂ hscale_diff₂
    rwa [hprof] at hvi_g2
  have hdist := isVISolution_norm_sub_le_operatorDiff hμ hsm hvi₁ hvi₂
  refine hdist.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hμ).le)
  exact opNorm_weightedOperator_sub_le G₁ G₂ r (fun i ↦ (hr i).le) x₂ hdiff₁_at_x₂ hdiff₂_at_x₂

/-- **Strongly monotone Nash equilibrium sensitivity (`10.26`).**
Specializing to unit weights `r = 1`, if `G₁.operator` is `μ`-strongly monotone (`0 < μ`), then
any Nash equilibria `x₁` of `G₁` and `x₂` of `G₂` satisfy
`‖x₁ - x₂‖ ≤ μ⁻¹ * (Fintype.card ι : ℝ) * δ` whenever each player's individual gradient at `x₂`
changes by at most `δ`. -/
@[main_result, folklore]
theorem game_nashEquilibrium_norm_sub_le (G₁ G₂ : Game ι E)
    (hstrat : ∀ i, G₁.strategies i = G₂.strategies i)
    (hconv : ∀ i, Convex ℝ (G₁.strategies i)) {μ δ : ℝ} (hμ : 0 < μ)
    (hsm : IsStronglyMonotoneOn μ G₁.operator G₁.profiles)
    {x₁ x₂ : ∀ i, E i} (hx₁ : G₁.IsNashEquilibrium x₁) (hx₂ : G₂.IsNashEquilibrium x₂)
    (hdiff₁_at_x₁ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₁.loss i (Game.deviate x₁ i z)) (x₁ i))
    (hdiff₁_at_x₂ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₁.loss i (Game.deviate x₂ i z)) (x₂ i))
    (hdiff₂_at_x₂ : ∀ i, DifferentiableAt ℝ (fun z ↦ G₂.loss i (Game.deviate x₂ i z)) (x₂ i))
    (hgrad_bound : ∀ i, ‖G₁.individualGradient i x₂ - G₂.individualGradient i x₂‖ ≤ δ) :
    ‖x₁ - x₂‖ ≤ μ⁻¹ * (Fintype.card ι : ℝ) * δ := by
  have hsm_one : IsStronglyMonotoneOn μ (G₁.scaleLoss (fun _ ↦ 1)).operator G₁.profiles := by
    refine fun x hx y hy ↦ ?_
    have hm := hsm hx hy
    have hloss_eq : (G₁.scaleLoss (fun _ ↦ 1)) = G₁ := by
      cases G₁; simp [Game.scaleLoss]
    simpa [hloss_eq] using hm
  have hrosen := rosen_normalizedEquilibrium_norm_sub_le G₁ G₂ (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    hstrat hconv hμ hsm_one hx₁ hx₂ hdiff₁_at_x₁ hdiff₁_at_x₂ hdiff₂_at_x₂
  refine hrosen.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hμ).le
  calc ∑ i : ι, (1 : ℝ) * ‖G₁.individualGradient i x₂ - G₂.individualGradient i x₂‖
      ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ ↦ by simpa using hgrad_bound i
    _ = (Fintype.card ι : ℝ) * δ := by simp

end GameAndRosenSensitivity

section FiniteGamePerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma sum_prod_eq_one_of_mem_profiles {ℓ : ι → (∀ j, A j) → ℝ} {x : ∀ j, A j → ℝ}
    (hx : x ∈ (Game.mixedExtension ℓ).profiles) :
    ∑ a : (∀ j, A j), (∏ j, x j (a j)) = 1 := by
  rw [← Fintype.prod_sum fun j b ↦ x j b]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  exact Game.sum_eq_one_of_mem_simplex (hx j (Set.mem_univ j))

private lemma prod_nonneg_of_mem_profiles {ℓ : ι → (∀ j, A j) → ℝ} {x : ∀ j, A j → ℝ}
    (hx : x ∈ (Game.mixedExtension ℓ).profiles) (a : ∀ j, A j) :
    0 ≤ ∏ j, x j (a j) :=
  Finset.prod_nonneg fun j _ ↦ Game.nonneg_of_mem_simplex (hx j (Set.mem_univ j)) (a j)

/-- **Uniform loss perturbation bound for finite mixed-extension approximate equilibria (`10.26`).**
If pure losses `ℓ₁` and `ℓ₂` satisfy `∀ i a, |ℓ₁ i a - ℓ₂ i a| ≤ ε`, then:
1. Expected losses differ by at most `ε` at every mixed profile `x`;
2. Any `δ`-Nash equilibrium of `Game.mixedExtension ℓ₁` is a `(δ + 2 * ε)`-Nash equilibrium of
   `Game.mixedExtension ℓ₂`. -/
@[main_result, folklore]
theorem mixedExtension_approxNash_of_lossPerturbation (ℓ₁ ℓ₂ : ι → (∀ j, A j) → ℝ)
    {ε δ : ℝ} (hbound : ∀ i a, |ℓ₁ i a - ℓ₂ i a| ≤ ε) :
    (∀ x ∈ (Game.mixedExtension ℓ₁).profiles, ∀ i,
      |Game.expectedLoss ℓ₁ i x - Game.expectedLoss ℓ₂ i x| ≤ ε) ∧
    (∀ x : ∀ j, A j → ℝ, (Game.mixedExtension ℓ₁).IsApproxNashEquilibrium δ x →
      (Game.mixedExtension ℓ₂).IsApproxNashEquilibrium (δ + 2 * ε) x) := by
  have hexp : ∀ x ∈ (Game.mixedExtension ℓ₁).profiles, ∀ i,
      |Game.expectedLoss ℓ₁ i x - Game.expectedLoss ℓ₂ i x| ≤ ε := by
    intro x hx i
    simp only [Game.expectedLoss]
    rw [← Finset.sum_sub_distrib]
    calc |∑ a : (∀ j, A j), ((∏ j, x j (a j)) * ℓ₁ i a - (∏ j, x j (a j)) * ℓ₂ i a)|
        ≤ ∑ a : (∀ j, A j), |(∏ j, x j (a j)) * ℓ₁ i a - (∏ j, x j (a j)) * ℓ₂ i a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : (∀ j, A j), (∏ j, x j (a j)) * |ℓ₁ i a - ℓ₂ i a| := by
          refine sum_congr rfl fun a _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (prod_nonneg_of_mem_profiles hx a)]
      _ ≤ ∑ a : (∀ j, A j), (∏ j, x j (a j)) * ε := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hbound i a) (prod_nonneg_of_mem_profiles hx a)
      _ = (∑ a : (∀ j, A j), (∏ j, x j (a j))) * ε := by rw [Finset.sum_mul]
      _ = ε := by rw [sum_prod_eq_one_of_mem_profiles hx, one_mul]
  refine ⟨hexp, fun x hx ↦ ⟨hx.1, fun i y hy ↦ ?_⟩⟩
  have hdev_mem : Game.deviate x i y ∈ (Game.mixedExtension ℓ₁).profiles :=
    (Game.mixedExtension ℓ₁).deviate_mem_profiles hx.1 hy
  have hdiff1 := abs_le.mp (hexp x hx.1 i)
  have hdiff2 := abs_le.mp (hexp (Game.deviate x i y) hdev_mem i)
  have hne := hx.2 i y hy
  change Game.expectedLoss ℓ₂ i x ≤ Game.expectedLoss ℓ₂ i (Game.deviate x i y) + (δ + 2 * ε)
  change Game.expectedLoss ℓ₁ i x ≤ Game.expectedLoss ℓ₁ i (Game.deviate x i y) + δ at hne
  linarith

end FiniteGamePerturbation

end OptimizationDynamics
