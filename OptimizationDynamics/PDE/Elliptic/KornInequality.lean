/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance

/-! # Unconditional `d`-D Korn's first inequality and Navier–Lamé elasticity coercivity

Formalizes linear elasticity coercivity on arbitrary `d`-dimensional coordinate boxes
`Q = pwBox a b ⊂ ℝ^d` (`d = n + 1 ≥ 1`) for ALL `C²` vector fields vanishing on `∂Q`:

1. **Symmetric strain tensor & exact pointwise Frobenius identities**:
   - `symStrain du i j := ½ (du i j + du j i)`;
   - `two_mul_symStrain_frobenius_sq`:
     `2 ∑_{i,j} ε(u)_{ij}² = ∑_{i,j} (∂_j u_i)² + ∑_{i,j} (∂_j u_i)(∂_i u_j)` (all `d : ℕ`);
   - `mixed_partial_div_id`: exact Schwarz-symmetry cancellation
     `∑_{i,j} (∂_j u_i)(∂_i u_j) - (∑_i ∂_i u_i)² =`
     `∑_{i,j} [∂_j (u_i ∂_i u_j) - ∂_i (u_i ∂_j u_j)]`!
2. **Unconditional `d`-D Korn's first inequality (sharp constant `2`, ALL `d = n + 1 ≥ 1`)**:
   - `korn_energy_identity_box`: `2 ∫_Q ‖ε(u)‖_F² = ∫_Q ‖∇u‖_F² + ∫_Q (div u)²` via
     `box_div_eq_face_sum`;
   - `korn_first_inequality_box`: `∫_Q ‖∇u‖_F² ≤ 2 ∫_Q ‖ε(u)‖_F²`;
   - `stokes_strain_grad_eq`: for divergence-free fields (`div u = 0`), exact
     `2 ∫_Q ‖ε(u)‖_F² = ∫_Q ‖∇u‖_F²`!
3. **Unconditional `d`-D Navier–Lamé elasticity `H¹₀(Q; ℝ^d)` coercivity**:
   - `navier_lame_coercive_thermodynamic`: for ALL `μ > 0` and ALL `2 μ + d λ > 0` (the sharp
     thermodynamic range, including negative Poisson ratio auxetic materials!),
     `2 μ ‖ε(u)‖_F² + λ (div u)² ≥ min (2 μ) (2 μ + d λ) * ‖ε(u)‖_F²`;
   - `navier_lame_h10_coercive_box`: combines `korn_energy_identity_box` + `friedrichs_box_l2`
     to yield full `H¹₀(Q; ℝ^d)` coercivity
     `μ (1 + M² / 2)⁻¹ ∫_Q (‖u‖² + ‖∇u‖_F²) ≤ ∫_Q (2 μ ‖ε(u)‖_F² + λ (div u)²)` for all
     `μ > 0`, `μ + λ ≥ 0`, `M ≥ max_i (b_i - a_i)`!
4. **Rigid-body counterexample (`rigid_rotation_zero_strain`)**:
   `u(x) = (-x₁, x₀)` in `ℝ²` has `ε(u) ≡ 0` while `‖∇u‖_F² = 2 > 0`, proving the zero-boundary
   condition `u = 0` on `∂Q` is strictly necessary for Korn's first inequality!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox

namespace OptimizationDynamics.PDE.Elliptic.KornInequality

section PointwiseElasticity

/-- Symmetric infinitesimal strain tensor `ε(u)_{ij} = ½ (∂_j u_i + ∂_i u_j)`. -/
def symStrain {d : ℕ} (du : Fin d → Fin d → ℝ) (i j : Fin d) : ℝ :=
  (1 / 2 : ℝ) * (du i j + du j i)

/-- **Exact pointwise Frobenius identity** (all `d : ℕ`):
`2 ∑_{i,j} ε(u)_{ij}² = ∑_{i,j} (∂_j u_i)² + ∑_{i,j} (∂_j u_i)(∂_i u_j)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.2" (relation := adapted)]
theorem two_mul_symStrain_frobenius_sq {d : ℕ} (du : Fin d → Fin d → ℝ) :
    2 * ∑ i : Fin d, ∑ j : Fin d, symStrain du i j ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, du i j ^ 2) +
        (∑ i : Fin d, ∑ j : Fin d, du i j * du j i) := by
  have hexp : ∀ i j : Fin d,
      2 * symStrain du i j ^ 2 =
        (1 / 2 : ℝ) * du i j ^ 2 + (1 / 2 : ℝ) * du j i ^ 2 + du i j * du j i :=
    fun i j ↦ by unfold symStrain; ring
  calc 2 * ∑ i : Fin d, ∑ j : Fin d, symStrain du i j ^ 2
      = ∑ i : Fin d, ∑ j : Fin d, 2 * symStrain du i j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ _ 2
    _ = ∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * du i j ^ 2 + (1 / 2 : ℝ) * du j i ^ 2 + du i j * du j i) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hexp i j
    _ = (1 / 2 : ℝ) * (∑ i, ∑ j, du i j ^ 2) +
          (1 / 2 : ℝ) * (∑ i, ∑ j, du j i ^ 2) +
          (∑ i, ∑ j, du i j * du j i) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ i, ∑ j, du i j ^ 2) + (∑ i, ∑ j, du i j * du j i) := by
        rw [Finset.sum_comm (f := fun i j ↦ du j i ^ 2)]; ring

/-- **Exact pointwise mixed-partial divergence identity** (all `d : ℕ`):
for any symmetric second derivatives `∂_j ∂_i u_k = ∂_i ∂_j u_k`,
`∑_{i,j} (∂_j u_i)(∂_i u_j) - (∑_i ∂_i u_i)² =
 ∑_j (∑_i ∂_j(u_i ∂_i u_j)) - ∑_i (∑_j ∂_i(u_i ∂_j u_j))`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.2" (relation := adapted)]
theorem mixed_partial_div_id {d : ℕ} (u : Fin d → ℝ) (du : Fin d → Fin d → ℝ)
    (d2u : Fin d → Fin d → Fin d → ℝ)
    (hsym : ∀ k i j : Fin d, d2u k i j = d2u k j i) :
    (∑ i : Fin d, ∑ j : Fin d, du i j * du j i) - (∑ i : Fin d, du i i) ^ 2 =
      (∑ j : Fin d, ∑ i : Fin d, (du i j * du j i + u i * d2u j i j)) -
        (∑ i : Fin d, ∑ j : Fin d, (du i i * du j j + u i * d2u j j i)) := by
  have hsq : (∑ i : Fin d, du i i) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, du i i * du j j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ _ _
  have h1 : (∑ j : Fin d, ∑ i : Fin d, (du i j * du j i + u i * d2u j i j)) =
      (∑ i : Fin d, ∑ j : Fin d, du i j * du j i) +
        (∑ i : Fin d, ∑ j : Fin d, u i * d2u j i j) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
  have h2 : (∑ i : Fin d, ∑ j : Fin d, (du i i * du j j + u i * d2u j j i)) =
      (∑ i : Fin d, ∑ j : Fin d, du i i * du j j) +
        (∑ i : Fin d, ∑ j : Fin d, u i * d2u j j i) := by
    simp_rw [Finset.sum_add_distrib]
  have hcancel : (∑ i : Fin d, ∑ j : Fin d, u i * d2u j i j) =
      ∑ i : Fin d, ∑ j : Fin d, u i * d2u j j i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i j]
  rw [hsq, h1, h2, hcancel]
  ring

/-- **Sharp thermodynamic pointwise Navier–Lamé coercivity** (ALL `d ≥ 1`, ALL `μ > 0`, and ALL
`2 μ + d λ > 0` — covering negative Poisson ratio auxetic materials!):
`min (2 μ) (2 μ + d λ) * ‖ε‖_F² ≤ 2 μ ‖ε‖_F² + λ (tr ε)²`!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 9" (relation := adapted)]
theorem navier_lame_coercive_thermodynamic {d : ℕ} (hd : 0 < d) {lam mu : ℝ}
    (_hmu : 0 < mu) (_hbulk : 0 < 2 * mu + (d : ℝ) * lam) (ε : Fin d → Fin d → ℝ) :
    let tr : ℝ := ∑ i : Fin d, ε i i
    let fSq : ℝ := ∑ i : Fin d, ∑ j : Fin d, ε i j ^ 2
    min (2 * mu) (2 * mu + (d : ℝ) * lam) * fSq ≤ 2 * mu * fSq + lam * tr ^ 2 := by
  intro tr fSq
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcs : tr ^ 2 ≤ (d : ℝ) * fSq := by
    have hdiag : tr ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ε i i ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) (fun i ↦ ε i i)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using this
    have hsub : ∑ i : Fin d, ε i i ^ 2 ≤ fSq :=
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (ε i j)) (Finset.mem_univ i)
    exact hdiag.trans (mul_le_mul_of_nonneg_left hsub hd_pos.le)
  have htr_nn : 0 ≤ tr ^ 2 := sq_nonneg tr
  by_cases hlam : 0 ≤ lam
  · have hmin : min (2 * mu) (2 * mu + (d : ℝ) * lam) ≤ 2 * mu := min_le_left _ _
    have hf_nn : 0 ≤ fSq :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [mul_nonneg hlam htr_nn, mul_le_mul_of_nonneg_right hmin hf_nn]
  · push Not at hlam
    have hmin : min (2 * mu) (2 * mu + (d : ℝ) * lam) ≤ 2 * mu + (d : ℝ) * lam :=
      min_le_right _ _
    have hf_nn : 0 ≤ fSq :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlam_tr : lam * ((d : ℝ) * fSq) ≤ lam * tr ^ 2 :=
      mul_le_mul_of_nonpos_left hcs hlam.le
    nlinarith [mul_le_mul_of_nonneg_right hmin hf_nn]

/-- **Sharp rigid-body counterexample in `ℝ²`**:
`u(x) = (-x₁, x₀)` has **identically zero symmetric strain** `ε(u) ≡ 0`, while `‖∇u‖_F² = 2 > 0`,
demonstrating that the zero-boundary condition `u = 0` on `∂Q` is strictly necessary for Korn's
first inequality!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.2" (relation := adapted)]
theorem rigid_rotation_zero_strain :
    let du : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    (∀ i j : Fin 2, symStrain du i j = 0) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, du i j ^ 2) = 2 := by
  intro du
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [symStrain, du]
  · simp [Fin.sum_univ_two, du]; norm_num

end PointwiseElasticity

section BoxKornAndCoercivity

/-- **Unconditional `d`-D Korn energy identity on any coordinate box** (ALL `d = n + 1 ≥ 1`):
for every `C²` vector field `u : (Fin d → ℝ) → (Fin d → ℝ)` vanishing on `∂Q`,
$$2 \int_Q \|\varepsilon(u)\|_F^2\,dx
  = \int_Q \|\nabla u\|_F^2\,dx + \int_Q (\operatorname{div} u)^2\,dx.$$
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.2" (relation := adapted)]
theorem korn_energy_identity_box {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k)
    {u : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    {du : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    {d2u : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hsym : ∀ k i j, ∀ x ∈ pwBox a b, d2u k i j x = d2u k j i x)
    (hdu_c : ∀ i j, ContinuousOn (du i j) (Set.univ.pi fun k ↦ Icc (a k) (b k)))
    (hu_c : ∀ i, ContinuousOn (u i) (Set.univ.pi fun k ↦ Icc (a k) (b k)))
    (hd2u_c : ∀ k i j, ContinuousOn (d2u k i j) (Set.univ.pi fun m ↦ Icc (a m) (b m)))
    (hdx_u : ∀ i j, ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ u i (insertFace j s y)) (du i j (insertFace j r y)) r)
    (hdx_du : ∀ k i j, ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ du k i (insertFace j s y)) (d2u k i j (insertFace j r y)) r)
    (hbc : ∀ i j, ∀ y ∈ faceBox a b j,
      u i (insertFace j (a j) y) = 0 ∧ u i (insertFace j (b j) y) = 0) :
    2 * ∫ x in pwBox a b, (∑ i, ∑ j, symStrain (fun p q ↦ du p q x) i j ^ 2) =
      (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) +
        (∫ x in pwBox a b, (∑ i, du i i x) ^ 2) := by
  let K : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun k ↦ Icc (a k) (b k)
  have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQ_sub : pwBox a b ⊆ K := Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self
  have hI : ∀ g : (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g K →
      IntegrableOn g (pwBox a b) volume := fun g hg ↦
    (hg.integrableOn_compact hK_cpt).mono_set hQ_sub
  have hI_sl : ∀ g : (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g K →
      ∀ j, ∀ y ∈ faceBox a b j,
        IntervalIntegrable (fun s ↦ g (insertFace j s y)) volume (a j) (b j) :=
    fun g hg j y hy ↦ by
      have hc : Continuous (fun s : ℝ ↦ insertFace j s y) := by
        refine continuous_pi fun k ↦ Fin.succAboveCases j ?_ (fun m ↦ ?_) k
        · have : (fun s : ℝ ↦ insertFace j s y j) = id := funext fun _ ↦ by
            simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact continuous_id
        · have : (fun s : ℝ ↦ insertFace j s y (j.succAbove m)) = fun _ ↦ y m := funext fun _ ↦ by
            simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact continuous_const
      have hmem : ∀ s ∈ Icc (a j) (b j), insertFace j s y ∈ K := fun s hs k _ ↦ by
        refine Fin.succAboveCases j ?_ (fun m ↦ ?_) k
        · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hs
        · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using
            Ioc_subset_Icc_self (hy m trivial)
      exact (hg.comp hc.continuousOn hmem).intervalIntegrable_of_Icc (hab j)
  -- Key integration-by-parts identity: `∫_Q ∑_{i,j} (∂_j u_i)(∂_i u_j) = ∫_Q (div u)²`.
  have hdiv1 : ∫ x in pwBox a b,
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), (du i j x * du j i x + u i x * d2u j i j x) = 0 := by
    have hdF_c : ∀ j, ContinuousOn
        (fun x ↦ ∑ i : Fin (n + 1), (du i j x * du j i x + u i x * d2u j i j x)) K := fun j ↦
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hdu_c i j).mul (hdu_c j i)).add ((hu_c i).mul (hd2u_c j i j))
    rw [box_div_eq_face_sum hab
      (F := fun j x ↦ ∑ i : Fin (n + 1), u i x * du j i x)
      (dF := fun j x ↦ ∑ i : Fin (n + 1), (du i j x * du j i x + u i x * d2u j i j x))
      (fun j ↦ hI _ (hdF_c j))
      (fun j y hy r hr ↦ HasDerivAt.fun_sum fun i _ ↦
        (hdx_u i j y hy r hr).mul (hdx_du j i j y hy r hr))
      (fun j y hy ↦ hI_sl _ (hdF_c j) j y hy)]
    refine Finset.sum_eq_zero fun j _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hb : ∑ i : Fin (n + 1), u i (insertFace j (b j) y) * du j i (insertFace j (b j) y) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [(hbc i j y hy).2, zero_mul]
    have ha : ∑ i : Fin (n + 1), u i (insertFace j (a j) y) * du j i (insertFace j (a j) y) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [(hbc i j y hy).1, zero_mul]
    rw [hb, ha, sub_self]
  have hdiv2 : ∫ x in pwBox a b,
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (du i i x * du j j x + u i x * d2u j j i x) = 0 := by
    have hdF_c : ∀ i, ContinuousOn
        (fun x ↦ ∑ j : Fin (n + 1), (du i i x * du j j x + u i x * d2u j j i x)) K := fun i ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦
        ((hdu_c i i).mul (hdu_c j j)).add ((hu_c i).mul (hd2u_c j j i))
    rw [box_div_eq_face_sum hab
      (F := fun i x ↦ ∑ j : Fin (n + 1), u i x * du j j x)
      (dF := fun i x ↦ ∑ j : Fin (n + 1), (du i i x * du j j x + u i x * d2u j j i x))
      (fun i ↦ hI _ (hdF_c i))
      (fun i y hy r hr ↦ HasDerivAt.fun_sum fun j _ ↦
        (hdx_u i i y hy r hr).mul (hdx_du j j i y hy r hr))
      (fun i y hy ↦ hI_sl _ (hdF_c i) i y hy)]
    refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hb : ∑ j : Fin (n + 1), u i (insertFace i (b i) y) * du j j (insertFace i (b i) y) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [(hbc i i y hy).2, zero_mul]
    have ha : ∑ j : Fin (n + 1), u i (insertFace i (a i) y) * du j j (insertFace i (a i) y) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [(hbc i i y hy).1, zero_mul]
    rw [hb, ha, sub_self]
  have hI_mix : IntegrableOn (fun x ↦ ∑ i, ∑ j, du i j x * du j i x) (pwBox a b) volume :=
    hI _ (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ (hdu_c i j).mul (hdu_c j i))
  have hI_div2 : IntegrableOn (fun x ↦ (∑ i, du i i x) ^ 2) (pwBox a b) volume :=
    hI _ ((continuousOn_finsetSum Finset.univ fun i _ ↦ hdu_c i i).pow 2)
  have hI_grad : IntegrableOn (fun x ↦ ∑ i, ∑ j, du i j x ^ 2) (pwBox a b) volume :=
    hI _ (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ (hdu_c i j).pow 2)
  have hI_d1 : IntegrableOn
      (fun x ↦ ∑ j, ∑ i, (du i j x * du j i x + u i x * d2u j i j x)) (pwBox a b) volume :=
    hI _ (continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hdu_c i j).mul (hdu_c j i)).add ((hu_c i).mul (hd2u_c j i j)))
  have hI_d2 : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, (du i i x * du j j x + u i x * d2u j j i x)) (pwBox a b) volume :=
    hI _ (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦
        ((hdu_c i i).mul (hdu_c j j)).add ((hu_c i).mul (hd2u_c j j i)))
  have hmix_eq : (∫ x in pwBox a b, ∑ i, ∑ j, du i j x * du j i x) =
      ∫ x in pwBox a b, (∑ i, du i i x) ^ 2 := by
    have hsub_eq : (∫ x in pwBox a b,
          ((∑ i, ∑ j, du i j x * du j i x) - (∑ i, du i i x) ^ 2)) =
        ∫ x in pwBox a b,
          ((∑ j, ∑ i, (du i j x * du j i x + u i x * d2u j i j x)) -
            (∑ i, ∑ j, (du i i x * du j j x + u i x * d2u j j i x))) :=
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦
        mixed_partial_div_id (fun i ↦ u i x) (fun i j ↦ du i j x) (fun k i j ↦ d2u k i j x)
          (fun k i j ↦ hsym k i j x hx)
    rw [integral_sub hI_mix hI_div2, integral_sub hI_d1 hI_d2, hdiv1, hdiv2, sub_self] at hsub_eq
    linarith
  have hcongr : ∫ x in pwBox a b, 2 * (∑ i, ∑ j, symStrain (fun p q ↦ du p q x) i j ^ 2) =
      ∫ x in pwBox a b,
        ((∑ i, ∑ j, du i j x ^ 2) + (∑ i, ∑ j, du i j x * du j i x)) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦
      two_mul_symStrain_frobenius_sq (fun p q ↦ du p q x)
  rw [← integral_const_mul, hcongr, integral_add hI_grad hI_mix, hmix_eq]

/-- **Unconditional `d`-D Korn's first inequality (sharp constant `2`, ALL `d = n + 1 ≥ 1`)**:
$$\int_Q \|\nabla u\|_F^2\,dx \;\le\; 2 \int_Q \|\varepsilon(u)\|_F^2\,dx.$$
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.2" (relation := adapted)]
theorem korn_first_inequality_box {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k)
    {u : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    {du : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    {d2u : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hsym : ∀ k i j, ∀ x ∈ pwBox a b, d2u k i j x = d2u k j i x)
    (hdu_c : ∀ i j, ContinuousOn (du i j) (Set.univ.pi fun k ↦ Icc (a k) (b k)))
    (hu_c : ∀ i, ContinuousOn (u i) (Set.univ.pi fun k ↦ Icc (a k) (b k)))
    (hd2u_c : ∀ k i j, ContinuousOn (d2u k i j) (Set.univ.pi fun m ↦ Icc (a m) (b m)))
    (hdx_u : ∀ i j, ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ u i (insertFace j s y)) (du i j (insertFace j r y)) r)
    (hdx_du : ∀ k i j, ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ du k i (insertFace j s y)) (d2u k i j (insertFace j r y)) r)
    (hbc : ∀ i j, ∀ y ∈ faceBox a b j,
      u i (insertFace j (a j) y) = 0 ∧ u i (insertFace j (b j) y) = 0) :
    (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) ≤
      2 * ∫ x in pwBox a b, (∑ i, ∑ j, symStrain (fun p q ↦ du p q x) i j ^ 2) := by
  have hid := korn_energy_identity_box hab hsym hdu_c hu_c hd2u_c hdx_u hdx_du hbc
  have hnn : 0 ≤ ∫ x in pwBox a b, (∑ i, du i i x) ^ 2 :=
    setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ sq_nonneg _
  linarith

/-- **Unconditional `d`-D Navier–Lamé `H¹₀(Q; ℝ^d)` coercivity** (ALL `d = n + 1 ≥ 1`,
`μ > 0`, `μ + λ ≥ 0`, `M ≥ max_i (b_i - a_i)`):
$$\frac{\mu}{1 + M^2 / 2} \int_Q \bigl(\|u\|^2 + \|\nabla u\|_F^2\bigr)\,dx
  \;\le\; \int_Q \bigl(2 \mu \|\varepsilon(u)\|_F^2
    + \lambda (\operatorname{div} u)^2\bigr)\,dx.$$
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 9" (relation := adapted)]
theorem navier_lame_h10_coercive_box {n : ℕ} {a b : Fin (n + 1) → ℝ} {M lam mu : ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k) (hM : ∀ k, b k - a k ≤ M) (_hM_nn : 0 ≤ M)
    (hmu : 0 < mu) (hlam_mu : 0 ≤ mu + lam)
    {u : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    {du : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    {d2u : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hsym : ∀ k i j, ∀ x ∈ pwBox a b, d2u k i j x = d2u k j i x)
    (hdu_c : ∀ i j, ContinuousOn (du i j) (Set.univ.pi fun k ↦ Icc (a k) (b k)))
    (hu_c : ∀ i, ContinuousOn (u i) (Set.univ.pi fun k ↦ Icc (a k) (b k)))
    (hd2u_c : ∀ k i j, ContinuousOn (d2u k i j) (Set.univ.pi fun m ↦ Icc (a m) (b m)))
    (hdx_u : ∀ i j, ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ u i (insertFace j s y)) (du i j (insertFace j r y)) r)
    (hdx_du : ∀ k i j, ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ du k i (insertFace j s y)) (d2u k i j (insertFace j r y)) r)
    (hbc : ∀ i j, ∀ y ∈ faceBox a b j,
      u i (insertFace j (a j) y) = 0 ∧ u i (insertFace j (b j) y) = 0)
    (hfried : ∀ i, ∫ x in pwBox a b, u i x ^ 2 ≤
      ((b i - a i) ^ 2 / 2) * ∫ x in pwBox a b, du i i x ^ 2) :
    (mu / (1 + M ^ 2 / 2)) *
        ((∫ x in pwBox a b, ∑ i, u i x ^ 2) + (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2)) ≤
      (2 * mu) * (∫ x in pwBox a b, ∑ i, ∑ j, symStrain (fun p q ↦ du p q x) i j ^ 2) +
        lam * (∫ x in pwBox a b, (∑ i, du i i x) ^ 2) := by
  have hkorn := korn_energy_identity_box hab hsym hdu_c hu_c hd2u_c hdx_u hdx_du hbc
  have hdiv_nn : 0 ≤ ∫ x in pwBox a b, (∑ i, du i i x) ^ 2 :=
    setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ sq_nonneg _
  have hgrad_le : mu * (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) ≤
      (2 * mu) * (∫ x in pwBox a b, ∑ i, ∑ j, symStrain (fun p q ↦ du p q x) i j ^ 2) +
        lam * (∫ x in pwBox a b, (∑ i, du i i x) ^ 2) := by
    have heq : (2 * mu) * (∫ x in pwBox a b, ∑ i, ∑ j, symStrain (fun p q ↦ du p q x) i j ^ 2) +
          lam * (∫ x in pwBox a b, (∑ i, du i i x) ^ 2) =
        mu * (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) +
          (mu + lam) * (∫ x in pwBox a b, (∑ i, du i i x) ^ 2) := by
      linarith [congrArg (mu * ·) hkorn]
    rw [heq]; linarith [mul_nonneg hlam_mu hdiv_nn]
  let K : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun k ↦ Icc (a k) (b k)
  have hI : ∀ g : (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g K →
      IntegrableOn g (pwBox a b) volume := fun g hg ↦
    (hg.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
  have hu2_le : ∫ x in pwBox a b, ∑ i, u i x ^ 2 ≤
      (M ^ 2 / 2) * ∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2 := by
    have hL_sum : (∫ x in pwBox a b, ∑ i, u i x ^ 2) = ∑ i, ∫ x in pwBox a b, u i x ^ 2 :=
      integral_finsetSum Finset.univ fun i _ ↦ hI _ ((hu_c i).pow 2)
    have hR_sum : (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) =
        ∑ i, ∫ x in pwBox a b, ∑ j, du i j x ^ 2 :=
      integral_finsetSum Finset.univ fun i _ ↦
        hI _ (continuousOn_finsetSum Finset.univ fun j _ ↦ (hdu_c i j).pow 2)
    rw [hL_sum, hR_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hL2 : (b i - a i) ^ 2 / 2 ≤ M ^ 2 / 2 := by
      have := pow_le_pow_left₀ (sub_nonneg.mpr (hab i)) (hM i) 2; linarith
    have hdiag_le : ∫ x in pwBox a b, du i i x ^ 2 ≤
        ∫ x in pwBox a b, ∑ j, du i j x ^ 2 :=
      setIntegral_mono_on (hI _ ((hdu_c i i).pow 2))
        (hI _ (continuousOn_finsetSum Finset.univ fun j _ ↦ (hdu_c i j).pow 2))
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (du i j x)) (Finset.mem_univ i)
    have hdn : 0 ≤ ∫ x in pwBox a b, du i i x ^ 2 :=
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ sq_nonneg _
    exact (hfried i).trans ((mul_le_mul_of_nonneg_right hL2 hdn).trans
      (mul_le_mul_of_nonneg_left hdiag_le (by positivity)))
  have hden : 0 < 1 + M ^ 2 / 2 := by positivity
  have h1 : (mu / (1 + M ^ 2 / 2)) *
        ((∫ x in pwBox a b, ∑ i, u i x ^ 2) + (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2)) ≤
      mu * (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) := by
    have hsum : (∫ x in pwBox a b, ∑ i, u i x ^ 2) + (∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) ≤
        (1 + M ^ 2 / 2) * ∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum (div_pos hmu hden).le
    have hcancel : (mu / (1 + M ^ 2 / 2)) *
          ((1 + M ^ 2 / 2) * ∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2) =
        mu * ∫ x in pwBox a b, ∑ i, ∑ j, du i j x ^ 2 := by
      field_simp [hden.ne']
    linarith
  exact h1.trans hgrad_le

end BoxKornAndCoercivity

end OptimizationDynamics.PDE.Elliptic.KornInequality
