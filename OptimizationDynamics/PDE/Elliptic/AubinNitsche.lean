/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Galerkin
public import OptimizationDynamics.PDE.Elliptic.Q1FEM2D
import OptimizationDynamics.Meta.Provenance

/-!
# Aubin–Nitsche `L²` Duality Lemma and `O(h²)` 2D `Q1` FEM Error Estimates

This module establishes the abstract Hilbert-space Aubin–Nitsche duality argument and instantiates
it for 2D bilinear (`Q1`) finite elements on uniform rectangular meshes (note: 1D `P1` FEM `L²`
error is already proved in `OptimizationDynamics.PDE.Elliptic.P1FEM.p1_galerkin_l2_error_le` and
is intentionally not duplicated here):

- **Abstract Aubin–Nitsche lemma**: `aubin_nitsche_abstract_error_le`,
  `aubin_nitsche_squared_rate` (combining with `galerkin_error_le`), and
  `aubin_nitsche_coercive_error_le` (constructing the adjoint solution automatically via
  Lax–Milgram on `a.flip`).
- **2D `Q1` FEM `O(h²)` `L²` duality estimate**: `q1_galerkin2D_l2_error_le` (chaining
  `aubin_nitsche_abstract_error_le`, `q1Interpolant2D_h1_err_le`, and `q1_galerkin2D_h1_error_le`)
  and `q1_aubin_nitsche_dyadic_rate` (`O(4^{-k})` under dyadic mesh refinement).

Standard background references include [evans2010], [brezis2011], and [boffi2013], together with
Ciarlet (1978) and Brenner–Scott (2008).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Elliptic

section AbstractAubinNitsche

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
/-- **Abstract Aubin–Nitsche duality lemma** for a continuous embedding `ι : V →L[ℝ] H`:
if the Galerkin error `e = u - u_h` satisfies Galerkin orthogonality `∀ w ∈ W, a e w = 0`, the
adjoint problem `∀ v : V, a v z = ⟪ι v, ι e⟫_H` admits a solution `z ∈ V`, and `z` is
approximable from `W` with `∃ w_h ∈ W, ‖z - w_h‖_V ≤ C_reg * ‖ι e‖_H`, then
`‖ι (u - u_h)‖_H ≤ ‖a‖ * C_reg * ‖u - u_h‖_V`. -/
@[main_result, folklore]
theorem aubin_nitsche_abstract_error_le
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (W : Submodule ℝ V)
    {u u_h z : V} {C_reg : ℝ} (hC : 0 ≤ C_reg)
    (horth : ∀ w ∈ W, a (u - u_h) w = 0)
    (hadj : ∀ v : V, a v z = ⟪ι v, ι (u - u_h)⟫_ℝ)
    (happrox : ∃ w_h ∈ W, ‖z - w_h‖ ≤ C_reg * ‖ι (u - u_h)‖) :
    ‖ι (u - u_h)‖ ≤ ‖a‖ * C_reg * ‖u - u_h‖ := by
  obtain ⟨w_h, hw_mem, hw_bd⟩ := happrox
  set e := u - u_h
  have hsq : ‖ι e‖ ^ 2 = a e (z - w_h) := by
    rw [← real_inner_self_eq_norm_sq, ← hadj e]
    have hsub : a e (z - w_h) = a e z - a e w_h := map_sub (a e) z w_h
    rw [hsub, horth w_h hw_mem, sub_zero]
  have hle : ‖ι e‖ ^ 2 ≤ ‖a‖ * ‖e‖ * (C_reg * ‖ι e‖) := by
    rw [hsq]
    calc a e (z - w_h) ≤ |a e (z - w_h)| := le_abs_self _
      _ ≤ ‖a e‖ * ‖z - w_h‖ := (a e).le_opNorm (z - w_h)
      _ ≤ (‖a‖ * ‖e‖) * ‖z - w_h‖ :=
          mul_le_mul_of_nonneg_right (a.le_opNorm e) (norm_nonneg _)
      _ ≤ (‖a‖ * ‖e‖) * (C_reg * ‖ι e‖) :=
          mul_le_mul_of_nonneg_left hw_bd (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases h0 : ι e = 0
  · rw [h0, norm_zero]; positivity
  · have hp : 0 < ‖ι e‖ := norm_pos_iff.mpr h0
    nlinarith

omit [CompleteSpace H] in
/-- **Abstract Aubin–Nitsche squared convergence rate** combining duality with Céa's lemma
(`galerkin_error_le`): for any `v_h ∈ W`,
`‖ι (u - u_h)‖_H ≤ (‖a‖ ^ 2 / c) * C_reg * ‖u - v_h‖_V`. -/
@[main_result, folklore]
theorem aubin_nitsche_squared_rate
    {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (ι : V →L[ℝ] H) (W : Submodule ℝ V)
    [CompleteSpace W] {c C_reg : ℝ} (hc : 0 < c) (hC : 0 ≤ C_reg)
    (hco : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ a v v)
    (ℓ : StrongDual ℝ V) {z : V}
    (hadj : ∀ v : V, a v z = ⟪ι v, ι (solutionOperator a ha ℓ -
      (galerkinSolutionOperator a ha W ℓ : V))⟫_ℝ)
    (happrox : ∃ w_h ∈ W, ‖z - w_h‖ ≤ C_reg *
      ‖ι (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha W ℓ : V))‖)
    (v_h : W) :
    ‖ι (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha W ℓ : V))‖ ≤
      (‖a‖ ^ 2 / c) * C_reg * ‖solutionOperator a ha ℓ - (v_h : V)‖ := by
  have hdu := aubin_nitsche_abstract_error_le a ι W hC
    (fun w hw ↦ galerkin_orthogonality a ha W ℓ ⟨w, hw⟩) hadj happrox
  have hcea := galerkin_error_le a ha W hc hco ℓ v_h
  calc ‖ι (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha W ℓ : V))‖
      ≤ ‖a‖ * C_reg * ‖solutionOperator a ha ℓ - (galerkinSolutionOperator a ha W ℓ : V)‖ := hdu
    _ ≤ ‖a‖ * C_reg * ((‖a‖ / c) * ‖solutionOperator a ha ℓ - (v_h : V)‖) :=
        mul_le_mul_of_nonneg_left hcea (mul_nonneg (norm_nonneg _) hC)
    _ = (‖a‖ ^ 2 / c) * C_reg * ‖solutionOperator a ha ℓ - (v_h : V)‖ := by ring

omit [CompleteSpace H] in
/-- Coercive Lax–Milgram wrapper for the abstract Aubin–Nitsche lemma: automatically constructs
the adjoint solution `z ∈ V` solving `a v z = ⟪ι v, ι (u - u_h)⟫_H`. -/
theorem aubin_nitsche_coercive_error_le
    {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (ι : V →L[ℝ] H) (W : Submodule ℝ V)
    [CompleteSpace W] {C_reg : ℝ} (hC : 0 ≤ C_reg)
    (ℓ : StrongDual ℝ V)
    (happrox : ∀ e : V, ∀ z : V, (∀ v : V, a v z = ⟪ι v, ι e⟫_ℝ) →
      ∃ w_h ∈ W, ‖z - w_h‖ ≤ C_reg * ‖ι e‖) :
    let u := solutionOperator a ha ℓ
    let u_h := (galerkinSolutionOperator a ha W ℓ : V)
    ‖ι (u - u_h)‖ ≤ ‖a‖ * C_reg * ‖u - u_h‖ := by
  intro u u_h
  have ha_flip : IsCoercive a.flip := by
    obtain ⟨c, hc, hco⟩ := ha
    exact ⟨c, hc, fun v ↦ by simpa [ContinuousLinearMap.flip_apply] using hco v⟩
  let g : StrongDual ℝ V := (innerSL ℝ (ι (u - u_h))).comp ι
  let z : V := solutionOperator a.flip ha_flip g
  have hadj : ∀ v : V, a v z = ⟪ι v, ι (u - u_h)⟫_ℝ := fun v ↦ by
    have h := solutionOperator_spec a.flip ha_flip g v
    rw [ContinuousLinearMap.flip_apply] at h
    change a v z = g v at h
    rw [h]
    simp only [g, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  exact aubin_nitsche_abstract_error_le a ι W hC
    (fun w hw ↦ galerkin_orthogonality a ha W ℓ ⟨w, hw⟩) hadj (happrox (u - u_h) z hadj)

end AbstractAubinNitsche

section Q1FEM2DAubinNitsche

/-- **Concrete `O(h²)` `L²` Aubin–Nitsche error estimate for 2D `Q1` FEM** on a rectangular domain
`boxDomain a b` with uniform mesh `N : Fin 2 → ℕ`:
chaining `aubin_nitsche_abstract_error_le`, `q1Interpolant2D_h1_err_le`, and
`q1_galerkin2D_h1_error_le` yields
`‖y - y_h‖_{L²} ≤ (‖aD‖² / c) * q1InterpConst² * C_H2 * h² * hessianL2(u)`. -/
@[main_result, folklore]
theorem q1_galerkin2D_l2_error_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    (κ_c c₀ : ℝ) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) (N : Fin 2 → ℕ)
    (ℓ : StrongDual ℝ (BoxH1Zero a b))
    {u z : BoxSpace 1 → ℝ} {C_H2 : ℝ}
    (hu : ContDiff ℝ (2 : ℕ∞) u) (hz : ContDiff ℝ (2 : ℕ∞) z)
    (hbd_u : ∀ x ∈ frontier (boxDomain a b), u x = 0)
    (hbd_z : ∀ x ∈ frontier (boxDomain a b), z x = 0)
    (hC_H2 : 0 ≤ C_H2) :
    let aD := ellipticDirichletForm a b (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const
      hκ.le hc₀ (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
    let haD := ellipticDirichletForm_isCoercive a b hab (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const
      hκ hκ.le hc₀ (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
      (Eventually.of_forall fun _ ↦ hc₀)
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
    let c := κ_c / (1 + (b 0 - a 0) ^ 2)
    let h := max (p1MeshSize (a 0) (b 0) (N 0)) (p1MeshSize (a 1) (b 1) (N 1))
    let y := solutionOperator aD haD ℓ
    let yh := galerkinSolutionOperator aD haD (q1Space2D a b hab N) ℓ
    let haD_flip : IsCoercive aD.flip := by
      obtain ⟨γ, hγ, hco⟩ := haD
      exact ⟨γ, hγ, fun v ↦ by simpa [ContinuousLinearMap.flip_apply] using hco v⟩
    let ζ : BoxH1Zero a b :=
      solutionOperator aD.flip haD_flip
        ((innerSL ℝ (h1ZeroVal a b (y - (yh : BoxH1Zero a b)))).comp (h1ZeroVal a b))
    (∀ k : Fin 2, (h1ZeroGrad a b k y : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] partialDeriv k u) →
    (∀ k : Fin 2, (h1ZeroGrad a b k ζ : BoxSpace 1 → ℝ) =ᵐ[boxMeasure a b] partialDeriv k z) →
    hessianL2 a b z ≤ C_H2 * ‖h1ZeroVal a b (y - (yh : BoxH1Zero a b))‖ →
    ‖h1ZeroVal a b (y - (yh : BoxH1Zero a b))‖ ≤
      (‖aD‖ ^ 2 / c) * (q1InterpConst a b) ^ 2 * C_H2 * h ^ 2 * hessianL2 a b u := by
  intro aD haD c h y yh haD_flip ζ hgrad_u hgrad_z hreg_z
  have hq1_adj := q1Interpolant2D_h1_err_le a b hab N (y := ζ) hz hbd_z hgrad_z
  have hK_nn : 0 ≤ q1InterpConst a b := q1InterpConst_nonneg a b
  have hCreg_nn : 0 ≤ q1InterpConst a b * h * C_H2 := by
    have hh_pos : 0 < h := lt_of_lt_of_le (p1MeshSize_pos (hab 0) (N 0)) (le_max_left _ _)
    positivity
  have happrox : ∃ w_h ∈ q1Space2D a b hab N,
      ‖ζ - w_h‖ ≤ (q1InterpConst a b * h * C_H2) * ‖h1ZeroVal a b (y - (yh : BoxH1Zero a b))‖ := by
    refine ⟨(q1Interpolant2D a b hab N z : BoxH1Zero a b), (q1Interpolant2D a b hab N z).2, ?_⟩
    calc ‖ζ - (q1Interpolant2D a b hab N z : BoxH1Zero a b)‖
        ≤ q1InterpConst a b * h * hessianL2 a b z := hq1_adj
      _ ≤ q1InterpConst a b * h * (C_H2 * ‖h1ZeroVal a b (y - (yh : BoxH1Zero a b))‖) := by
          have hh_pos : 0 < h := lt_of_lt_of_le (p1MeshSize_pos (hab 0) (N 0)) (le_max_left _ _)
          exact mul_le_mul_of_nonneg_left hreg_z (mul_nonneg hK_nn hh_pos.le)
      _ = (q1InterpConst a b * h * C_H2) * ‖h1ZeroVal a b (y - (yh : BoxH1Zero a b))‖ := by ring
  have hadj : ∀ v : BoxH1Zero a b,
      aD v ζ = ⟪h1ZeroVal a b v, h1ZeroVal a b (y - (yh : BoxH1Zero a b))⟫_ℝ := fun v ↦ by
    have hs := solutionOperator_spec aD.flip haD_flip
      ((innerSL ℝ (h1ZeroVal a b (y - (yh : BoxH1Zero a b)))).comp (h1ZeroVal a b)) v
    rw [ContinuousLinearMap.flip_apply] at hs
    change aD v ζ = _ at hs
    rw [hs, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hdu := aubin_nitsche_abstract_error_le aD (h1ZeroVal a b) (q1Space2D a b hab N) hCreg_nn
    (fun w hw ↦ galerkin_orthogonality aD haD (q1Space2D a b hab N) ℓ ⟨w, hw⟩)
    hadj happrox
  have hh1 := q1_galerkin2D_h1_error_le a b hab κ_c c₀ hκ hc₀ N ℓ hu hbd_u hgrad_u
  calc ‖h1ZeroVal a b (y - (yh : BoxH1Zero a b))‖
      ≤ ‖aD‖ * (q1InterpConst a b * h * C_H2) * ‖y - (yh : BoxH1Zero a b)‖ := hdu
    _ ≤ ‖aD‖ * (q1InterpConst a b * h * C_H2) *
          ((‖aD‖ / c) * q1InterpConst a b * h * hessianL2 a b u) :=
        mul_le_mul_of_nonneg_left hh1 (mul_nonneg (norm_nonneg _) hCreg_nn)
    _ = (‖aD‖ ^ 2 / c) * (q1InterpConst a b) ^ 2 * C_H2 * h ^ 2 * hessianL2 a b u := by ring

/-- **Dyadic `O(4^{-k})` `L²` convergence rate**: halving the 2D `Q1` mesh size `k` times
reduces the `L²` error bound by `4^k` (i.e., `h_k ^ 2 = h_0 ^ 2 / 4 ^ k`). -/
theorem q1_aubin_nitsche_dyadic_mesh_sq (α₀ β₀ : ℝ) (N₀ k : ℕ) :
    p1MeshSize α₀ β₀ (2 ^ k * (N₀ + 1) - 1) ^ 2 = p1MeshSize α₀ β₀ N₀ ^ 2 / (4 : ℝ) ^ k := by
  have hpos : 1 ≤ 2 ^ k * (N₀ + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos N₀)
  have hcast : ((2 ^ k * (N₀ + 1) - 1 : ℕ) : ℝ) + 1 = ((2 ^ k * (N₀ + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ k * (N₀ + 1) - 1 + 1 = 2 ^ k * (N₀ + 1))
  unfold p1MeshSize
  rw [hcast]
  push_cast
  have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : (N₀ : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h1, h2]
  rw [h4]

end Q1FEM2DAubinNitsche

end OptimizationDynamics.PDE.Elliptic
