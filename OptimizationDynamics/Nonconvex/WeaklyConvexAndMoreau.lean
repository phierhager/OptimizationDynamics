/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.MoreauEnvelope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Nonconvex.DCAAndMajorization

/-!
# Weakly Convex Optimization, Moreau Envelopes, Subgradient & Prox-Linear Methods

This module formalizes nonsmooth weakly convex optimization (`6.11`–`6.14`,
`[davis2019]`, `[drusvyatskiy2019]`):

1. **Weakly convex functions & composite weak convexity** (`6.11`): equivalence between
   `IsWeaklyConvexOn ρ s f` and strong convexity with negative modulus (`-ρ`), weak
   subdifferentials (`weakSubdifferentialOn`), Jacobian-Lipschitz quadratic Taylor error
   bounds, and composite weak convexity `f (c x) + r x` (`composite_isWeaklyConvexOn`).
2. **Moreau envelope of weakly convex functions** (`6.12`): exact reduction of
   `moreauEnvelope lam f s` (`lam * ρ < 1`) to the convex Moreau envelope of
   `f + (ρ / 2) * ‖·‖ ^ 2`, `C¹` differentiability via `hasGradientAt_moreauEnvelope`, and
   Davis–Drusvyatskiy near-stationarity of `prox_{lam f}(x)` (`proximalPoint_near_stationary`).
3. **Weakly convex subgradient method** (`6.13`, `[davis2019]`): one-step Moreau envelope
   decrease (`subgradient_weakly_convex_moreau_one_step`) and `O(N^{-1/2})` bound on the
   squared Moreau envelope gradient norm (`subgradient_weakly_convex_moreau_rate`).
4. **Prox-linear method** (`6.14`, `[drusvyatskiy2019]`): model upper bound
   (`proxLinear_quadratic_upper`), sufficient decrease (`proxLinear_sufficient_decrease`), and
   `O(1/N)` gradient-mapping residual rate for `f (c x) + r x` (`proxLinear_step_mapping_rate`).
-/

@[expose] public section

open Filter Set Topology
open OptimizationDynamics.Prox
open scoped InnerProductSpace

namespace OptimizationDynamics

section WeaklyConvexBasics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `f` is `ρ`-weakly convex on `s` when `x ↦ f x + (ρ / 2) * ‖x‖ ^ 2` is convex on `s`. -/
def IsWeaklyConvexOn (ρ : ℝ) (s : Set H) (f : H → ℝ) : Prop :=
  ConvexOn ℝ s (fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2)

/-- Weak convexity with modulus `ρ` is `StrongConvexOn` with modulus `-ρ`. -/
theorem isWeaklyConvexOn_iff_strongConvexOn {ρ : ℝ} {s : Set H} {f : H → ℝ} :
    IsWeaklyConvexOn ρ s f ↔ StrongConvexOn s (-ρ) f := by
  rw [IsWeaklyConvexOn, strongConvexOn_iff_convex]
  have heq : (fun x : H ↦ f x + ρ / 2 * ‖x‖ ^ 2) = fun x : H ↦ f x - (-ρ) / 2 * ‖x‖ ^ 2 := by
    ext x; ring
  rw [heq]

/-- The `ρ`-weak subdifferential of `f` on `s` at `x`: vectors `u` supporting `f` up to a
negative quadratic error `-(ρ / 2) * ‖y - x‖ ^ 2`. -/
def weakSubdifferentialOn (ρ : ℝ) (f : H → ℝ) (s : Set H) : SetValuedOperator H :=
  fun x ↦ {u | x ∈ s ∧ ∀ y ∈ s, f x + ⟪u, y - x⟫_ℝ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y}

/-- Weak subgradients of `f` correspond bijectively via `u ↦ u + ρ • x` to convex
subgradients of the convexified function `z ↦ f z + (ρ / 2) * ‖z‖ ^ 2`. -/
theorem weakSubdifferentialOn_iff_subdifferentialOn {ρ : ℝ} {f : H → ℝ} {s : Set H} {x u : H} :
    u ∈ weakSubdifferentialOn ρ f s x ↔
      u + ρ • x ∈ subdifferentialOn (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s x := by
  change (x ∈ s ∧ ∀ y ∈ s, f x + ⟪u, y - x⟫_ℝ - ρ / 2 * ‖y - x‖ ^ 2 ≤ f y) ↔
    (x ∈ s ∧ ∀ y ∈ s, f x + ρ / 2 * ‖x‖ ^ 2 + ⟪u + ρ • x, y - x⟫_ℝ ≤ f y + ρ / 2 * ‖y‖ ^ 2)
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ := by
    have hsq := norm_add_sq_real x (y - x)
    rw [add_sub_cancel] at hsq
    linarith
  rw [inner_add_left, real_inner_smul_left, hnorm]
  constructor <;> intro h <;> linarith

private lemma norm_affine_comb_sq' (x y : H) (t : ℝ) :
    ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖y - x‖ ^ 2 := by
  have h1 : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have h2 : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have hy : y = x + (y - x) := by abel
    conv_lhs => rw [hy, norm_add_sq_real]
  rw [h1, norm_add_sq_real, h2, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Quadratic Taylor residual bound for a `C¹` map `c : H → F` with `Lc`-Lipschitz Jacobian
`Dc`: `‖c y - c x - Dc x (y - x)‖ ≤ (Lc / 2) * ‖y - x‖ ^ 2`. -/
theorem jacobian_lipschitz_taylor_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : H → F} {Dc : H → H →L[ℝ] F} {Lc : ℝ}
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ x y, ‖Dc x - Dc y‖ ≤ Lc * ‖x - y‖) (x y : H) :
    ‖c y - c x - Dc x (y - x)‖ ≤ (Lc / 2) * ‖y - x‖ ^ 2 := by
  let g : ℝ → F := fun t ↦ c (x + t • (y - x)) - c x - t • Dc x (y - x)
  let g' : ℝ → F := fun t ↦ (Dc (x + t • (y - x)) - Dc x) (y - x)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hc_line : HasDerivAt (fun s ↦ c (x + s • (y - x)))
        (Dc (x + t • (y - x)) (y - x)) t :=
      (hc (x + t • (y - x))).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s ↦ s • Dc x (y - x)) (Dc x (y - x)) t := by
      simpa using (hasDerivAt_id t).smul_const (Dc x (y - x))
    exact ((hc_line.sub_const (c x)).sub hlin).congr_deriv rfl
  let φ : ℝ → ℝ := fun t ↦ (Lc / 2) * ‖y - x‖ ^ 2 * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦ Lc * ‖y - x‖ ^ 2 * t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 := (hasDerivAt_pow 2 t).const_mul ((Lc / 2) * ‖y - x‖ ^ 2)
    refine h1.congr_deriv ?_
    dsimp [φ']
    ring
  have hbound_deriv : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ φ' t := by
    intro t ht
    dsimp [g', φ']
    calc ‖(Dc (x + t • (y - x)) - Dc x) (y - x)‖
        ≤ ‖Dc (x + t • (y - x)) - Dc x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Lc * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hDc _ _) (norm_nonneg _)
      _ = Lc * ‖y - x‖ ^ 2 * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          ring
  have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := (0 : ℝ)) (b := 1) (f := g) (f' := g')
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [g, φ]) hφ_deriv hbound_deriv (right_mem_Icc.mpr zero_le_one)
  simpa [g, φ] using hmv

/-- **Composite weak convexity** `[drusvyatskiy2019]`: if `f : F → ℝ` is convex and
`Lf`-Lipschitz on `univ`, `c : H → F` has `Lc`-Lipschitz Jacobian `Dc`, and `r : H → ℝ` is
convex on convex `s`, then `x ↦ f (c x) + r x` is `(Lf * Lc)`-weakly convex on `s`. -/
@[main_result, cite drusvyatskiy2019 "Lemma 4.2, weak convexity of smooth-convex compositions"]
theorem composite_isWeaklyConvexOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ} {s : Set H} {Lf Lc : ℝ}
    (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ x y, ‖Dc x - Dc y‖ ≤ Lc * ‖x - y‖)
    (hr_conv : ConvexOn ℝ s r) :
    IsWeaklyConvexOn (Lf * Lc) s (fun x ↦ f (c x) + r x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  let z : H := (1 - b) • x + b • y
  have hxz : x - z = b • (x - y) := by
    dsimp [z]; rw [sub_smul, one_smul]; module
  have hyz : y - z = -(1 - b) • (x - y) := by
    dsimp [z]; rw [sub_smul, one_smul]; module
  have hx_err := jacobian_lipschitz_taylor_bound hc hDc z x
  have hy_err := jacobian_lipschitz_taylor_bound hc hDc z y
  have hmix : (1 - b) • c x + b • c y - c z =
      (1 - b) • (c x - c z - Dc z (x - z)) + b • (c y - c z - Dc z (y - z)) := by
    have hDc0 : (1 - b) • Dc z (x - z) + b • Dc z (y - z) = 0 := by
      rw [hxz, hyz, map_smul, map_smul, neg_smul, smul_neg, smul_smul, smul_smul]
      rw [mul_comm (1 - b) b]
      simp
    have h1 : (1 - b) • (c x - c z - Dc z (x - z)) + b • (c y - c z - Dc z (y - z)) =
        ((1 - b) • c x + b • c y) - ((1 - b) + b) • c z -
          ((1 - b) • Dc z (x - z) + b • Dc z (y - z)) := by
      simp only [smul_sub, add_smul]
      abel
    rw [h1, hab, one_smul, hDc0, sub_zero]
  have hmix_norm : ‖c z - ((1 - b) • c x + b • c y)‖ ≤
      (Lc / 2) * b * (1 - b) * ‖y - x‖ ^ 2 := by
    rw [norm_sub_rev, hmix]
    calc ‖(1 - b) • (c x - c z - Dc z (x - z)) + b • (c y - c z - Dc z (y - z))‖
        ≤ ‖(1 - b) • (c x - c z - Dc z (x - z))‖ +
            ‖b • (c y - c z - Dc z (y - z))‖ := norm_add_le _ _
      _ = (1 - b) * ‖c x - c z - Dc z (x - z)‖ + b * ‖c y - c z - Dc z (y - z)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ (1 - b) * ((Lc / 2) * ‖x - z‖ ^ 2) + b * ((Lc / 2) * ‖y - z‖ ^ 2) := by
          gcongr
      _ = (Lc / 2) * b * (1 - b) * ‖y - x‖ ^ 2 := by
          rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb,
            norm_neg, Real.norm_of_nonneg ha, norm_sub_rev x y]
          ring
  have hf_gap : f (c z) - f ((1 - b) • c x + b • c y) ≤
      Lf * ((Lc / 2) * b * (1 - b) * ‖y - x‖ ^ 2) := by
    have h1 := (abs_le.mp (hf_lip (c z) ((1 - b) • c x + b • c y))).2
    exact h1.trans (mul_le_mul_of_nonneg_left hmix_norm hLf)
  have hf_conv_z := hf_conv.2 (mem_univ (c x)) (mem_univ (c y)) ha hb hab
  have hr_conv_z := hr_conv.2 hx hy ha hb hab
  dsimp only [smul_eq_mul] at hf_conv_z hr_conv_z
  have hnorm_z := norm_affine_comb_sq' x y b
  change ‖z‖ ^ 2 = (1 - b) * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - b * (1 - b) * ‖y - x‖ ^ 2 at hnorm_z
  simp only [smul_eq_mul]
  change f (c z) + r z + Lf * Lc / 2 * ‖z‖ ^ 2 ≤
    (1 - b) * (f (c x) + r x + Lf * Lc / 2 * ‖x‖ ^ 2) +
      b * (f (c y) + r y + Lf * Lc / 2 * ‖y‖ ^ 2)
  have hquad_eq : Lf * Lc / 2 * ‖z‖ ^ 2 =
      (1 - b) * (Lf * Lc / 2 * ‖x‖ ^ 2) + b * (Lf * Lc / 2 * ‖y‖ ^ 2) -
        Lf * (Lc / 2 * b * (1 - b) * ‖y - x‖ ^ 2) := by
    rw [hnorm_z]; ring
  linarith [hf_gap, hf_conv_z, hr_conv_z]

end WeaklyConvexBasics

section WeaklyConvexMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma proximalObjective_weaklyConvex_eq {f : H → ℝ} {ρ lam : ℝ}
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x y : H) :
    proximalObjective lam f x y =
      proximalObjective (lam / (1 - lam * ρ)) (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2)
        ((1 - lam * ρ)⁻¹ • x) y - (ρ / (2 * (1 - lam * ρ))) * ‖x‖ ^ 2 := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  dsimp only [proximalObjective]
  have hnorm1 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm y x]
  have hnorm2 : ‖y - (1 - lam * ρ)⁻¹ • x‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (1 - lam * ρ)⁻¹ * ⟪x, y⟫_ℝ + (1 - lam * ρ)⁻¹ ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x y, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm1, hnorm2, inv_div]
  field_simp [hlam.ne', h1m.ne']
  ring

/-- **Proximal set correspondence for weakly convex functions**: for `lam * ρ < 1`, minimizing
`f(y) + (1/(2lam))‖y - x‖²` is identical to minimizing the convexified proximal objective of
`h(z) = f z + (ρ/2)‖z‖²` at scaled center `(1 - lam * ρ)⁻¹ • x` with parameter
`lam / (1 - lam * ρ)`. -/
theorem proximalPoints_weaklyConvex_eq {f : H → ℝ} {s : Set H} {ρ lam : ℝ}
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x : H) :
    proximalPoints lam f s x =
      proximalPoints (lam / (1 - lam * ρ)) (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s
        ((1 - lam * ρ)⁻¹ • x) := by
  ext y
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h z hz <;>
    have h1 := proximalObjective_weaklyConvex_eq (f := f) hlam hlam_ρ x y <;>
    have h2 := proximalObjective_weaklyConvex_eq (f := f) hlam hlam_ρ x z <;>
    have h3 : _ ≤ _ := h hz <;>
    · change _ ≤ _; linarith

/-- **Moreau envelope reduction for weakly convex functions** `[davis2019]`: whenever a proximal
point `p ∈ proximalPoints lam f s x` exists for `lam * ρ < 1`, `moreauEnvelope lam f s x`
reduces up to `- (ρ / (2 * (1 - lam * ρ))) * ‖x‖ ^ 2` to the convex Moreau envelope of
`h(z) = f z + (ρ / 2) * ‖z‖ ^ 2`. -/
theorem moreauEnvelope_weaklyConvex_eq {f : H → ℝ} {s : Set H} {ρ lam : ℝ} {x p : H}
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hp : p ∈ proximalPoints lam f s x) :
    moreauEnvelope lam f s x =
      moreauEnvelope (lam / (1 - lam * ρ)) (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s
        ((1 - lam * ρ)⁻¹ • x) - (ρ / (2 * (1 - lam * ρ))) * ‖x‖ ^ 2 := by
  have hp_h : p ∈ proximalPoints (lam / (1 - lam * ρ)) (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s
      ((1 - lam * ρ)⁻¹ • x) := by
    rw [← proximalPoints_weaklyConvex_eq hlam hlam_ρ x]
    exact hp
  rw [moreauEnvelope_eq_of_mem_proximalPoints hp, moreauEnvelope_eq_of_mem_proximalPoints hp_h]
  exact proximalObjective_weaklyConvex_eq hlam hlam_ρ x p

/-- **Smoothness of the weakly convex Moreau envelope** `[davis2019]`: if `f` is `ρ`-weakly
convex on `s`, `0 < lam` with `lam * ρ < 1`, and `J` is the convex resolvent of
`∂(f + (ρ / 2)‖·‖ ^ 2)` at `γ = lam / (1 - lam * ρ)`, then
`p x := J ((1 - lam * ρ)⁻¹ • x)` belongs to `proximalPoints lam f s x` and
`moreauEnvelope lam f s` is Fréchet differentiable everywhere with gradient
`lam⁻¹ • (x - p x)`. -/
@[main_result, cite davis2019 "Lemma 2.2, C¹ Moreau envelope of weakly convex functions"]
theorem hasGradientAt_moreauEnvelope_weaklyConvex [CompleteSpace H]
    {f : H → ℝ} {s : Set H} {J : H → H} {ρ lam : ℝ}
    (hf : IsWeaklyConvexOn ρ s f) (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1)
    (hJ : (subdifferentialOn (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s).IsResolvent
      (lam / (1 - lam * ρ)) J)
    (x : H) :
    J ((1 - lam * ρ)⁻¹ • x) ∈ proximalPoints lam f s x ∧
      HasGradientAt (moreauEnvelope lam f s)
        (lam⁻¹ • (x - J ((1 - lam * ρ)⁻¹ • x))) x := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  set γ : ℝ := lam / (1 - lam * ρ)
  have hγ : 0 < γ := div_pos hlam h1m
  set h : H → ℝ := fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2
  have hmem_prox : ∀ z : H, J ((1 - lam * ρ)⁻¹ • z) ∈ proximalPoints lam f s z := by
    intro z
    rw [proximalPoints_weaklyConvex_eq hlam hlam_ρ z,
      proximalPoints_eq_resolvent_subdifferentialOn hf hγ]
    exact hJ _
  have he_eq : ∀ z : H,
      moreauEnvelope lam f s z =
        moreauEnvelope γ h s ((1 - lam * ρ)⁻¹ • z) - (ρ / (2 * (1 - lam * ρ))) * ‖z‖ ^ 2 := by
    intro z
    have h1 := moreauEnvelope_eq_of_mem_proximalPoints (hmem_prox z)
    have hpz : J ((1 - lam * ρ)⁻¹ • z) ∈ proximalPoints γ h s ((1 - lam * ρ)⁻¹ • z) := by
      rw [proximalPoints_eq_resolvent_subdifferentialOn hf hγ]
      exact hJ _
    have h2 := moreauEnvelope_eq_of_mem_proximalPoints hpz
    rw [h1, h2]
    exact proximalObjective_weaklyConvex_eq hlam hlam_ρ z (J ((1 - lam * ρ)⁻¹ • z))
  have he_h : HasGradientAt (moreauEnvelope γ h s)
      (SetValuedOperator.yosida γ J ((1 - lam * ρ)⁻¹ • x)) ((1 - lam * ρ)⁻¹ • x) :=
    hasGradientAt_moreauEnvelope hf hγ hJ ((1 - lam * ρ)⁻¹ • x)
  have hscale : HasFDerivAt (fun z : H ↦ (1 - lam * ρ)⁻¹ • z)
      ((1 - lam * ρ)⁻¹ • ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).const_smul (1 - lam * ρ)⁻¹
  have hcomp : HasFDerivAt (fun z : H ↦ moreauEnvelope γ h s ((1 - lam * ρ)⁻¹ • z))
      (innerSL ℝ ((1 - lam * ρ)⁻¹ • SetValuedOperator.yosida γ J ((1 - lam * ρ)⁻¹ • x))) x := by
    have hclm : innerSL ℝ ((1 - lam * ρ)⁻¹ • SetValuedOperator.yosida γ J ((1 - lam * ρ)⁻¹ • x)) =
        (InnerProductSpace.toDual ℝ H) (SetValuedOperator.yosida γ J ((1 - lam * ρ)⁻¹ • x)) ∘SL
          ((1 - lam * ρ)⁻¹ • ContinuousLinearMap.id ℝ H) := by
      ext w
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_comm]
    rw [hclm]
    exact he_h.hasFDerivAt.comp x hscale
  have hnorm_sq : HasFDerivAt (fun z : H ↦ (ρ / (2 * (1 - lam * ρ))) * ‖z‖ ^ 2)
      (innerSL ℝ ((ρ / (1 - lam * ρ)) • x)) x := by
    have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / (2 * (1 - lam * ρ)))
    have hclm_n : innerSL ℝ ((ρ / (1 - lam * ρ)) • x) =
        (ρ / (2 * (1 - lam * ρ))) • (2 • innerSL ℝ x) := by
      ext w
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        innerSL_apply_apply, real_inner_smul_left]
      field_simp [h1m.ne']
    rw [hclm_n]
    exact hns
  have hsub := hcomp.sub hnorm_sq
  have hgrad_vec :
      (1 - lam * ρ)⁻¹ • SetValuedOperator.yosida γ J ((1 - lam * ρ)⁻¹ • x) -
        (ρ / (1 - lam * ρ)) • x =
      lam⁻¹ • (x - J ((1 - lam * ρ)⁻¹ • x)) := by
    dsimp [SetValuedOperator.yosida, γ]
    rw [inv_div]
    have hc1 : (1 - lam * ρ)⁻¹ * ((1 - lam * ρ) / lam) = lam⁻¹ := by
      field_simp [h1m.ne', hlam.ne']
    have hc2 : (1 - lam * ρ)⁻¹ * ((1 - lam * ρ) / lam) * (1 - lam * ρ)⁻¹ -
        ρ / (1 - lam * ρ) = lam⁻¹ := by
      field_simp [h1m.ne', hlam.ne']
    calc (1 - lam * ρ)⁻¹ • (((1 - lam * ρ) / lam) •
          ((1 - lam * ρ)⁻¹ • x - J ((1 - lam * ρ)⁻¹ • x))) - (ρ / (1 - lam * ρ)) • x
        = ((1 - lam * ρ)⁻¹ * ((1 - lam * ρ) / lam) * (1 - lam * ρ)⁻¹ -
            ρ / (1 - lam * ρ)) • x -
          ((1 - lam * ρ)⁻¹ * ((1 - lam * ρ) / lam)) • J ((1 - lam * ρ)⁻¹ • x) := by module
      _ = lam⁻¹ • (x - J ((1 - lam * ρ)⁻¹ • x)) := by
          rw [hc2, hc1]; module
  have hf_eq : moreauEnvelope lam f s =
      fun z ↦ moreauEnvelope γ h s ((1 - lam * ρ)⁻¹ • z) - (ρ / (2 * (1 - lam * ρ))) * ‖z‖ ^ 2 :=
    funext he_eq
  refine ⟨hmem_prox x, ?_⟩
  rw [hf_eq]
  change HasFDerivAt _ (innerSL ℝ (lam⁻¹ • (x - J ((1 - lam * ρ)⁻¹ • x)))) x
  have hclm_f : innerSL ℝ (lam⁻¹ • (x - J ((1 - lam * ρ)⁻¹ • x))) =
      innerSL ℝ ((1 - lam * ρ)⁻¹ • SetValuedOperator.yosida γ J ((1 - lam * ρ)⁻¹ • x)) -
        innerSL ℝ ((ρ / (1 - lam * ρ)) • x) := by
    ext w
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply,
      innerSL_apply_apply, ← inner_sub_left, hgrad_vec]
  rw [hclm_f]
  exact hsub

/-- **Near-stationarity of the weakly convex proximal point** `[drusvyatskiy2019]`:
if `f` is `ρ`-weakly convex on convex `s`, `0 < lam`, `lam * ρ < 1`, and
`xHat ∈ proximalPoints lam f s x`, then `lam⁻¹ • (x - xHat)` lies in the weak subdifferential
`weakSubdifferentialOn ρ f s xHat`, `‖xHat - x‖ = lam * ‖lam⁻¹ • (x - xHat)‖`, and
for `x ∈ s` we have `f xHat + (lam⁻¹ / 2) * ‖xHat - x‖ ^ 2 ≤ f x`. -/
@[main_result, cite drusvyatskiy2019 "Lemma 2.2 / near-stationarity of weakly convex prox"]
theorem proximalPoint_near_stationary {f : H → ℝ} {s : Set H} {ρ lam : ℝ} {x xHat : H}
    (_hs : Convex ℝ s) (hf : IsWeaklyConvexOn ρ s f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hmem : xHat ∈ proximalPoints lam f s x) :
    lam⁻¹ • (x - xHat) ∈ weakSubdifferentialOn ρ f s xHat ∧
      ‖xHat - x‖ = lam * ‖lam⁻¹ • (x - xHat)‖ ∧
      (x ∈ s → f xHat + lam⁻¹ / 2 * ‖xHat - x‖ ^ 2 ≤ f x) := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  set γ : ℝ := lam / (1 - lam * ρ)
  have hγ : 0 < γ := div_pos hlam h1m
  have hmem_h : xHat ∈ proximalPoints γ (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s
      ((1 - lam * ρ)⁻¹ • x) := by
    rw [← proximalPoints_weaklyConvex_eq hlam hlam_ρ x]
    exact hmem
  have hres : xHat ∈ (subdifferentialOn (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s).resolvent γ
      ((1 - lam * ρ)⁻¹ • x) := by
    rw [← proximalPoints_eq_resolvent_subdifferentialOn hf hγ]
    exact hmem_h
  have hsub_h : γ⁻¹ • ((1 - lam * ρ)⁻¹ • x - xHat) ∈
      subdifferentialOn (fun z ↦ f z + ρ / 2 * ‖z‖ ^ 2) s xHat :=
    (SetValuedOperator.mem_resolvent_iff hγ.ne').mp hres
  have hshift : γ⁻¹ • ((1 - lam * ρ)⁻¹ • x - xHat) = lam⁻¹ • (x - xHat) + ρ • xHat := by
    dsimp [γ]
    rw [inv_div, smul_sub, smul_smul, smul_sub]
    have hc1 : (1 - lam * ρ) / lam * (1 - lam * ρ)⁻¹ = lam⁻¹ := by
      field_simp [h1m.ne', hlam.ne']
    have hc2 : -(1 - lam * ρ) / lam = -lam⁻¹ + ρ := by
      field_simp [hlam.ne']
      ring
    rw [hc1]
    have hsm : ((1 - lam * ρ) / lam) • xHat = (lam⁻¹ - ρ) • xHat := by
      have hce : (1 - lam * ρ) / lam = lam⁻¹ - ρ := by field_simp [hlam.ne']
      rw [hce]
    rw [hsm, sub_smul]
    abel
  rw [hshift] at hsub_h
  have hweak : lam⁻¹ • (x - xHat) ∈ weakSubdifferentialOn ρ f s xHat :=
    weakSubdifferentialOn_iff_subdifferentialOn.mpr hsub_h
  have hdist : ‖xHat - x‖ = lam * ‖lam⁻¹ • (x - xHat)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev]
    field_simp [hlam.ne']
  refine ⟨hweak, hdist, fun hx ↦ ?_⟩
  have hmin_x : proximalObjective lam f x xHat ≤ proximalObjective lam f x x := hmem.2 hx
  dsimp only [proximalObjective] at hmin_x
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at hmin_x
  linarith

end WeaklyConvexMoreau

section WeaklyConvexSubgradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Firm nonexpansiveness of Euclidean projection onto a convex set `s` characterized via
minimizing `‖· - y‖ ^ 2` over `s`. -/
theorem isMinOn_distSq_nonexpansive {s : Set H} {y p z : H}
    (hs : Convex ℝ s) (hp : p ∈ s) (hz : z ∈ s)
    (hmin : IsMinOn (fun w ↦ ‖w - y‖ ^ 2) s p) :
    ‖p - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 - ‖p - y‖ ^ 2 := by
  have hinner : 0 ≤ ⟪p - y, z - p⟫_ℝ := by
    have hline : ∀ t ∈ Ioo (0 : ℝ) 1, ‖p - y‖ ^ 2 ≤ ‖(p + t • (z - p)) - y‖ ^ 2 := by
      intro t ht
      have hcomb : p + t • (z - p) = (1 - t) • p + t • z := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hmem : p + t • (z - p) ∈ s := by
        rw [hcomb]
        exact hs hp hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      exact hmin hmem
    have hineq_n : ∀ n : ℕ, 0 ≤ ⟪p - y, z - p⟫_ℝ + (1 / ((n : ℝ) + 2)) / 2 * ‖z - p‖ ^ 2 := by
      intro n
      set t : ℝ := 1 / ((n : ℝ) + 2)
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_lt1 : t < 1 := by
        dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle := hline t ⟨ht_pos, ht_lt1⟩
      have hexp : (p + t • (z - p)) - y = (p - y) + t • (z - p) := by abel
      rw [hexp, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at hle
      have hmul : 0 ≤ t * (2 * ⟪p - y, z - p⟫_ℝ + t * ‖z - p‖ ^ 2) := by linarith
      have hdiv : 0 ≤ 2 * ⟪p - y, z - p⟫_ℝ + t * ‖z - p‖ ^ 2 :=
        nonneg_of_mul_nonneg_right hmul ht_pos
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ ⟪p - y, z - p⟫_ℝ + (1 / ((n : ℝ) + 2)) / 2 * ‖z - p‖ ^ 2)
        atTop (𝓝 ⟪p - y, z - p⟫_ℝ) := by
      have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine h.congr fun n ↦ ?_
        simp
        ring
      have h1 := ((ht0.div_const 2).mul_const (‖z - p‖ ^ 2)).const_add ⟪p - y, z - p⟫_ℝ
      simpa only [zero_div, zero_mul, add_zero] using h1
    exact ge_of_tendsto hlim (Eventually.of_forall hineq_n)
  have hsq : ‖y - z‖ ^ 2 = ‖p - y‖ ^ 2 + 2 * ⟪p - y, z - p⟫_ℝ + ‖p - z‖ ^ 2 := by
    have heq : y - z = -(p - y) - (z - p) := by abel
    rw [heq, norm_sub_sq_real, norm_neg, inner_neg_left, norm_sub_rev z p]
    ring
  linarith

private lemma strongConvexOn_proximalObjective {f : H → ℝ} {s : Set H} {ρ lam : ℝ} {x : H}
    (hs : Convex ℝ s) (hf : IsWeaklyConvexOn ρ s f) (_hlam : 0 < lam) :
    StrongConvexOn s (lam⁻¹ - ρ) (proximalObjective lam f x) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun z : H ↦ proximalObjective lam f x z - (lam⁻¹ - ρ) / 2 * ‖z‖ ^ 2) =
      fun z : H ↦ (f z + ρ / 2 * ‖z‖ ^ 2) + (-lam⁻¹ * ⟪x, z⟫_ℝ + lam⁻¹ / 2 * ‖x‖ ^ 2) := by
    ext z
    dsimp only [proximalObjective]
    rw [norm_sub_sq_real, real_inner_comm z x]
    ring
  rw [heq]
  refine hf.add ?_
  refine ⟨hs, fun u _ v _ a b _ _ hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  ring_nf
  rfl

/-- **One-step Moreau envelope decrease for weakly convex subgradient descent** `[davis2019]`:
for `ρ`-weakly convex `f` on convex `s`, `0 < lam` with `lam * ρ < 1`, `xHat ∈ prox_{lam f}(x)`,
weak subgradient `g ∈ weakSubdifferentialOn ρ f s x`, and projected step
`x1 ∈ argmin_{w ∈ s} ‖w - (x - α • g)‖ ^ 2` (`0 ≤ α`), the Moreau envelope decreases by
`moreauEnvelope lam f s x1 ≤ moreauEnvelope lam f s x - α * (1 - lam * ρ) *
‖lam⁻¹ • (x - xHat)‖ ^ 2 + (lam⁻¹ / 2) * α ^ 2 * ‖g‖ ^ 2`. -/
@[main_result, cite davis2019 "Theorem 3.1 (one-step Moreau descent)"]
theorem subgradient_weakly_convex_moreau_one_step {f : H → ℝ} {s : Set H}
    {ρ lam α : ℝ} {x x1 xHat xHat1 g : H}
    (hs : Convex ℝ s) (hf : IsWeaklyConvexOn ρ s f)
    (hlam : 0 < lam) (_hlam_ρ : lam * ρ < 1) (hα : 0 ≤ α)
    (hprox : xHat ∈ proximalPoints lam f s x)
    (hprox1 : xHat1 ∈ proximalPoints lam f s x1)
    (hg : g ∈ weakSubdifferentialOn ρ f s x)
    (hx1_mem : x1 ∈ s)
    (hx1_proj : IsMinOn (fun w ↦ ‖w - (x - α • g)‖ ^ 2) s x1) :
    moreauEnvelope lam f s x1 ≤
      moreauEnvelope lam f s x -
        α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2 +
        (lam⁻¹ / 2) * α ^ 2 * ‖g‖ ^ 2 := by
  have hx_mem : x ∈ s := hg.1
  have hxHat_mem : xHat ∈ s := hprox.1
  have he_x : moreauEnvelope lam f s x = f xHat + lam⁻¹ * ‖xHat - x‖ ^ 2 / 2 :=
    moreauEnvelope_eq_of_mem_proximalPoints hprox
  have he_x1 : moreauEnvelope lam f s x1 ≤ f xHat + lam⁻¹ * ‖xHat - x1‖ ^ 2 / 2 := by
    rw [moreauEnvelope_eq_of_mem_proximalPoints hprox1]
    exact hprox1.2 hxHat_mem
  have hproj : ‖x1 - xHat‖ ^ 2 ≤ ‖(x - α • g) - xHat‖ ^ 2 := by
    have hne := isMinOn_distSq_nonexpansive hs hx1_mem hxHat_mem hx1_proj
    linarith [sq_nonneg ‖x1 - (x - α • g)‖]
  have hproj_exp : ‖xHat - x1‖ ^ 2 ≤
      ‖xHat - x‖ ^ 2 + 2 * α * ⟪g, xHat - x⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
    have h1 : (x - α • g) - xHat = -(xHat - x) - α • g := by abel
    rw [norm_sub_rev xHat x1]
    refine hproj.trans_eq ?_
    rw [h1, norm_sub_sq_real, norm_neg, inner_neg_left, real_inner_smul_right,
      real_inner_comm g (xHat - x), norm_smul, Real.norm_of_nonneg hα, mul_pow]
    ring
  have hweak_g : f xHat - f x ≥ ⟪g, xHat - x⟫_ℝ - (ρ / 2) * ‖xHat - x‖ ^ 2 := by
    have := hg.2 xHat hxHat_mem
    linarith
  have hstrong_prox : StrongConvexOn s (lam⁻¹ - ρ) (proximalObjective lam f x) :=
    strongConvexOn_proximalObjective hs hf hlam
  have h0_mem : (0 : H) ∈ subdifferentialOn (proximalObjective lam f x) s xHat :=
    zero_mem_subdifferentialOn_iff.mpr ⟨hxHat_mem, hprox.2⟩
  have hineq := subdifferentialOn_strongConvex_ineq hs hstrong_prox h0_mem x hx_mem
  rw [inner_zero_left, add_zero] at hineq
  dsimp only [proximalObjective] at hineq
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero,
    norm_sub_rev x xHat] at hineq
  have hgap : f xHat - f x + (ρ / 2) * ‖xHat - x‖ ^ 2 ≤ -(lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2 := by
    linarith
  have hdiff_moreau : moreauEnvelope lam f s x1 - moreauEnvelope lam f s x ≤
      (lam⁻¹ / 2) * (‖xHat - x1‖ ^ 2 - ‖xHat - x‖ ^ 2) := by
    linarith
  have hscaled_ineq : (lam⁻¹ / 2) * (‖xHat - x1‖ ^ 2 - ‖xHat - x‖ ^ 2) ≤
      lam⁻¹ * α * (f xHat - f x + (ρ / 2) * ‖xHat - x‖ ^ 2) + (lam⁻¹ / 2) * α ^ 2 * ‖g‖ ^ 2 := by
    have hmul : lam⁻¹ / 2 * (‖xHat - x1‖ ^ 2 - ‖xHat - x‖ ^ 2) ≤
        lam⁻¹ / 2 * (2 * α * ⟪g, xHat - x⟫_ℝ + α ^ 2 * ‖g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hproj_exp]) (by positivity)
    have hg_term : lam⁻¹ * α * ⟪g, xHat - x⟫_ℝ ≤
        lam⁻¹ * α * (f xHat - f x + (ρ / 2) * ‖xHat - x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hgrad_norm : (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2 =
      lam⁻¹ * (lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow, norm_sub_rev x xHat]
    field_simp [hlam.ne']
  have hmain_neg : lam⁻¹ * α * (-(lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2) =
      -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2) := by
    calc lam⁻¹ * α * (-(lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2)
        = -(α * (lam⁻¹ * (lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2)) := by ring
      _ = -(α * ((1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2)) := by rw [hgrad_norm]
      _ = -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2) := by ring
  have hfinal_mul : lam⁻¹ * α * (f xHat - f x + (ρ / 2) * ‖xHat - x‖ ^ 2) ≤
      -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2) := by
    calc lam⁻¹ * α * (f xHat - f x + (ρ / 2) * ‖xHat - x‖ ^ 2)
        ≤ lam⁻¹ * α * (-(lam⁻¹ - ρ) * ‖xHat - x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = -(α * (1 - lam * ρ) * ‖lam⁻¹ • (x - xHat)‖ ^ 2) := hmain_neg
  linarith

/-- **`O(N^{-1/2})` convergence rate for weakly convex subgradient descent** `[davis2019]`:
with constant step size `α > 0` and bounded subgradients `‖g k‖ ≤ L`, after `N > 0` steps
some iterate `k < N` has squared Moreau gradient norm bounded by
`(e(x 0) - lb) / (N * α * (1 - lam * ρ)) + (L ^ 2 * α) / (2 * lam * (1 - lam * ρ))`. -/
@[main_result,
  cite davis2019 "Theorem 3.1, O(1/ε⁴) Moreau stationarity for weakly convex subgradient"]
theorem subgradient_weakly_convex_moreau_rate {f : H → ℝ} {s : Set H}
    {x xHat g : ℕ → H} {ρ lam α L lb : ℝ} {N : ℕ}
    (hN : 0 < N) (hs : Convex ℝ s) (hf : IsWeaklyConvexOn ρ s f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (hα : 0 < α)
    (hprox : ∀ k, xHat k ∈ proximalPoints lam f s (x k))
    (hg : ∀ k, g k ∈ weakSubdifferentialOn ρ f s (x k))
    (hg_norm : ∀ k, ‖g k‖ ≤ L)
    (hx_proj : ∀ k, IsMinOn (fun w ↦ ‖w - (x k - α • g k)‖ ^ 2) s (x (k + 1)))
    (hlb : lb ≤ moreauEnvelope lam f s (x N)) :
    ∃ k < N, ‖lam⁻¹ • (x k - xHat k)‖ ^ 2 ≤
      (moreauEnvelope lam f s (x 0) - lb) / ((N : ℝ) * α * (1 - lam * ρ)) +
        (L ^ 2 * α) / (2 * lam * (1 - lam * ρ)) := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  have hstep : ∀ k : ℕ, α * (1 - lam * ρ) * ‖lam⁻¹ • (x k - xHat k)‖ ^ 2 ≤
      moreauEnvelope lam f s (x k) - moreauEnvelope lam f s (x (k + 1)) +
        (lam⁻¹ / 2) * α ^ 2 * L ^ 2 := by
    intro k
    have h1 := subgradient_weakly_convex_moreau_one_step hs hf hlam hlam_ρ hα.le
      (hprox k) (hprox (k + 1)) (hg k) (hg (k + 1)).1 (hx_proj k)
    have hgk_sq : ‖g k‖ ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hg_norm k) 2
    have hmul_g : (lam⁻¹ / 2) * α ^ 2 * ‖g k‖ ^ 2 ≤ (lam⁻¹ / 2) * α ^ 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left hgk_sq (by positivity)
    linarith
  have hteles : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (moreauEnvelope lam f s (x k) - moreauEnvelope lam f s (x (k + 1))) =
        moreauEnvelope lam f s (x 0) - moreauEnvelope lam f s (x m) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum :
      α * (1 - lam * ρ) * ∑ k ∈ Finset.range N, ‖lam⁻¹ • (x k - xHat k)‖ ^ 2 ≤
        moreauEnvelope lam f s (x 0) - lb + (N : ℝ) * ((lam⁻¹ / 2) * α ^ 2 * L ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range N, α * (1 - lam * ρ) * ‖lam⁻¹ • (x k - xHat k)‖ ^ 2
        ≤ ∑ k ∈ Finset.range N,
            (moreauEnvelope lam f s (x k) - moreauEnvelope lam f s (x (k + 1)) +
              (lam⁻¹ / 2) * α ^ 2 * L ^ 2) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (moreauEnvelope lam f s (x 0) - moreauEnvelope lam f s (x N)) +
            (N : ℝ) * ((lam⁻¹ / 2) * α ^ 2 * L ^ 2) := by
          rw [Finset.sum_add_distrib, hteles N, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ moreauEnvelope lam f s (x 0) - lb + (N : ℝ) * ((lam⁻¹ / 2) * α ^ 2 * L ^ 2) := by
          linarith
  by_contra hno
  push Not at hno
  have hgt :
      ∑ k ∈ Finset.range N,
        ((moreauEnvelope lam f s (x 0) - lb) / ((N : ℝ) * α * (1 - lam * ρ)) +
          (L ^ 2 * α) / (2 * lam * (1 - lam * ρ))) <
      ∑ k ∈ Finset.range N, ‖lam⁻¹ • (x k - xHat k)‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul_gt := mul_lt_mul_of_pos_left hgt (mul_pos hα h1m)
  have hsimpl :
      α * (1 - lam * ρ) *
        ((N : ℝ) * ((moreauEnvelope lam f s (x 0) - lb) / ((N : ℝ) * α * (1 - lam * ρ)) +
          (L ^ 2 * α) / (2 * lam * (1 - lam * ρ)))) =
        moreauEnvelope lam f s (x 0) - lb + (N : ℝ) * ((lam⁻¹ / 2) * α ^ 2 * L ^ 2) := by
    field_simp [hN_pos.ne', hα.ne', h1m.ne', hlam.ne']
  linarith

end WeaklyConvexSubgradient

section ProxLinear

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linearized prox-linear subproblem model for `Φ(y) = f (c y) + r y` around `x` with
proximal parameter `μ`. -/
noncomputable def proxLinearModel (f : F → ℝ) (c : H → F) (Dc : H → H →L[ℝ] F) (r : H → ℝ)
    (μ : ℝ) (x y : H) : ℝ :=
  f (c x + Dc x (y - x)) + r y + (μ / 2) * ‖y - x‖ ^ 2

/-- **Prox-linear quadratic upper bound** `[drusvyatskiy2019]`: if `f` is `Lf`-Lipschitz and
`Dc` is `Lc`-Lipschitz, then `f (c y) + r y ≤ proxLinearModel f c Dc r (Lf * Lc) x y`. -/
theorem proxLinear_quadratic_upper {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ}
    {Lf Lc : ℝ} (hLf : 0 ≤ Lf) (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ x y, ‖Dc x - Dc y‖ ≤ Lc * ‖x - y‖) (x y : H) :
    f (c y) + r y ≤ proxLinearModel f c Dc r (Lf * Lc) x y := by
  have herr := jacobian_lipschitz_taylor_bound hc hDc x y
  have hf_gap := (abs_le.mp (hf_lip (c y) (c x + Dc x (y - x)))).2
  have hsub : c y - (c x + Dc x (y - x)) = c y - c x - Dc x (y - x) := by abel
  rw [hsub] at hf_gap
  have hbound : f (c y) - f (c x + Dc x (y - x)) ≤ Lf * ((Lc / 2) * ‖y - x‖ ^ 2) :=
    hf_gap.trans (mul_le_mul_of_nonneg_left herr hLf)
  dsimp only [proxLinearModel]
  linarith

private lemma strongConvexOn_proxLinearModel {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F}
    {r : H → ℝ} {s : Set H} {μ : ℝ} (hs : Convex ℝ s)
    (hf_conv : ConvexOn ℝ univ f) (hr_conv : ConvexOn ℝ s r) (x : H) :
    StrongConvexOn s μ (proxLinearModel f c Dc r μ x) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun y : H ↦ proxLinearModel f c Dc r μ x y - μ / 2 * ‖y‖ ^ 2) =
      fun y : H ↦ f (c x + Dc x (y - x)) + r y + (-μ * ⟪x, y⟫_ℝ + μ / 2 * ‖x‖ ^ 2) := by
    ext y
    dsimp only [proxLinearModel]
    rw [norm_sub_sq_real, real_inner_comm y x]
    ring
  rw [heq]
  have hf_lin : ConvexOn ℝ s (fun y ↦ f (c x + Dc x (y - x))) := by
    refine ⟨hs, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have haff : c x + Dc x (((a • u + b • v) : H) - x) =
        a • (c x + Dc x (u - x)) + b • (c x + Dc x (v - x)) := by
      have h1 : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
        calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
          _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [h1, map_add, map_smul, map_smul]
      calc c x + (a • Dc x (u - x) + b • Dc x (v - x))
          = (a + b) • c x + (a • Dc x (u - x) + b • Dc x (v - x)) := by rw [hab, one_smul]
        _ = a • (c x + Dc x (u - x)) + b • (c x + Dc x (v - x)) := by
            rw [add_smul, smul_add, smul_add]; abel
    dsimp only
    rw [haff]
    exact hf_conv.2 trivial trivial ha hb hab
  have hquad : ConvexOn ℝ s (fun y : H ↦ -μ * ⟪x, y⟫_ℝ + μ / 2 * ‖x‖ ^ 2) := by
    refine ⟨hs, fun u _ v _ a b _ _ hab ↦ ?_⟩
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    ring_nf
    rfl
  exact (hf_lin.add hr_conv).add hquad

/-- **Prox-linear sufficient decrease** `[drusvyatskiy2019]`: if `x1 ∈ s` minimizes
`proxLinearModel f c Dc r μ x` over convex `s` (`x ∈ s`), then
`((2 * μ - Lf * Lc) / 2) * ‖x1 - x‖ ^ 2 ≤ (f (c x) + r x) - (f (c x1) + r x1)`. -/
@[main_result, cite drusvyatskiy2019 "Section 5, sufficient decrease of the prox-linear method"]
theorem proxLinear_sufficient_decrease {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F}
    {r : H → ℝ} {s : Set H} {Lf Lc μ : ℝ} {x x1 : H}
    (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ x y, ‖Dc x - Dc y‖ ≤ Lc * ‖x - y‖)
    (hr_conv : ConvexOn ℝ s r) (hx : x ∈ s) (hx1 : x1 ∈ s)
    (hmin : IsMinOn (proxLinearModel f c Dc r μ x) s x1) :
    ((2 * μ - Lf * Lc) / 2) * ‖x1 - x‖ ^ 2 ≤ (f (c x) + r x) - (f (c x1) + r x1) := by
  have hstrong : StrongConvexOn s μ (proxLinearModel f c Dc r μ x) :=
    strongConvexOn_proxLinearModel hs hf_conv hr_conv x
  have h0_mem : (0 : H) ∈ subdifferentialOn (proxLinearModel f c Dc r μ x) s x1 :=
    zero_mem_subdifferentialOn_iff.mpr ⟨hx1, hmin⟩
  have hineq := subdifferentialOn_strongConvex_ineq hs hstrong h0_mem x hx
  rw [inner_zero_left, add_zero, norm_sub_rev x x1] at hineq
  dsimp only [proxLinearModel] at hineq
  rw [sub_self, map_zero, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hineq
  have hup := proxLinear_quadratic_upper (r := r) hLf hf_lip hc hDc x x1
  dsimp only [proxLinearModel] at hup
  linarith

/-- **`O(1/N)` gradient-mapping residual rate for the prox-linear method** `[drusvyatskiy2019]`:
for `Lf * Lc < 2 * μ` and `μ > 0`, after `N > 0` steps with `lb ≤ f (c (x N)) + r (x N)`,
some iterate `k < N` has squared prox-linear step mapping bounded by
`(2 * μ ^ 2 / (2 * μ - Lf * Lc)) * ((f (c (x 0)) + r (x 0) - lb) / N)`. -/
@[main_result,
  cite drusvyatskiy2019 "Theorem 5.3, O(1/N) step-mapping residual rate for prox-linear"]
theorem proxLinear_step_mapping_rate {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F}
    {r : H → ℝ} {s : Set H} {Lf Lc μ lb : ℝ} {x : ℕ → H} {N : ℕ}
    (hN : 0 < N) (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ x y, ‖Dc x - Dc y‖ ≤ Lc * ‖x - y‖)
    (hr_conv : ConvexOn ℝ s r) (hμ_pos : 0 < μ) (hμ_lip : Lf * Lc < 2 * μ)
    (hx_mem : ∀ k, x k ∈ s)
    (hx_min : ∀ k, IsMinOn (proxLinearModel f c Dc r μ (x k)) s (x (k + 1)))
    (hlb : lb ≤ f (c (x N)) + r (x N)) :
    ∃ k < N, ‖μ • (x k - x (k + 1))‖ ^ 2 ≤
      (2 * μ ^ 2 / (2 * μ - Lf * Lc)) * ((f (c (x 0)) + r (x 0) - lb) / (N : ℝ)) := by
  have hdec : ∀ k : ℕ, ((2 * μ - Lf * Lc) / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      (f (c (x k)) + r (x k)) - (f (c (x (k + 1))) + r (x (k + 1))) :=
    fun k ↦ proxLinear_sufficient_decrease hs hf_conv hLf hf_lip hc hDc hr_conv
      (hx_mem k) (hx_mem (k + 1)) (hx_min k)
  have hteles : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ((f (c (x k)) + r (x k)) - (f (c (x (k + 1))) + r (x (k + 1)))) =
        (f (c (x 0)) + r (x 0)) - (f (c (x m)) + r (x m)) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum :
      ((2 * μ - Lf * Lc) / 2) * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
        (f (c (x 0)) + r (x 0)) - lb := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range N, ((2 * μ - Lf * Lc) / 2) * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N,
            ((f (c (x k)) + r (x k)) - (f (c (x (k + 1))) + r (x (k + 1)))) :=
          Finset.sum_le_sum fun k _ ↦ hdec k
      _ = (f (c (x 0)) + r (x 0)) - (f (c (x N)) + r (x N)) := hteles N
      _ ≤ (f (c (x 0)) + r (x 0)) - lb := by linarith
  by_contra hno
  push Not at hno
  have hstep_gt : ∀ k ∈ Finset.range N,
      (2 / (2 * μ - Lf * Lc)) * ((f (c (x 0)) + r (x 0) - lb) / (N : ℝ)) <
        ‖x (k + 1) - x k‖ ^ 2 := by
    intro k hk
    have h1 := hno k (Finset.mem_range.mp hk)
    rw [norm_smul, Real.norm_of_nonneg hμ_pos.le, mul_pow, norm_sub_rev] at h1
    have hdiv := div_lt_div_of_pos_right h1 (sq_pos_of_pos hμ_pos)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hμ_pos.ne')] at hdiv
    refine hdiv.trans_eq' ?_
    field_simp [hμ_pos.ne']
  have hgt :
      ∑ k ∈ Finset.range N,
        (2 / (2 * μ - Lf * Lc)) * ((f (c (x 0)) + r (x 0) - lb) / (N : ℝ)) <
      ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ hstep_gt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hc_pos : 0 < (2 * μ - Lf * Lc) / 2 := half_pos (sub_pos.mpr hμ_lip)
  have hmul_gt := mul_lt_mul_of_pos_left hgt hc_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiff_ne : 2 * μ - Lf * Lc ≠ 0 := (sub_pos.mpr hμ_lip).ne'
  have hsimpl :
      ((2 * μ - Lf * Lc) / 2) *
        ((N : ℝ) * ((2 / (2 * μ - Lf * Lc)) * ((f (c (x 0)) + r (x 0) - lb) / (N : ℝ)))) =
        f (c (x 0)) + r (x 0) - lb := by
    field_simp [hN_ne, hdiff_ne]
  linarith

end ProxLinear

end OptimizationDynamics
