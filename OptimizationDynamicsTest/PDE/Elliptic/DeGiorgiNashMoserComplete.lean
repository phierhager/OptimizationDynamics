/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete

/-! # Tests for `OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete`

Instantiates the weak `W^{1,2}_loc` De Giorgi–Nash–Moser theorems on concrete 2D and 3D
elliptic operators (`A = I₂`, `A = I₃`) and constant nonnegative solutions, plus verifies
exact public signatures of the headline theorems and `C¹` compatibility corollaries.
-/

open MeasureTheory
open scoped Matrix
open OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
open OptimizationDynamics.PDE.Elliptic.MoserHarnack

@[expose] public section

namespace OptimizationDynamicsTest.PDE.Elliptic.DeGiorgiNashMoserComplete

private lemma id_ell {d : ℕ} (_ ξ : Fin d → ℝ) :
    (1 : ℝ) * euclNormSq ξ ≤ dotProduct ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ) ξ := by
  simp [euclNormSq, dotProduct, Matrix.one_mulVec, sq]

private lemma id_bd {d : ℕ} (_ ξ : Fin d → ℝ) :
    euclNormSq ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ) ≤ (1 : ℝ) ^ 2 * euclNormSq ξ := by
  simp [euclNormSq, Matrix.one_mulVec]

private lemma gradVec_const_one {d : ℕ} (x : Fin d → ℝ) :
    gradVec (fun _ : Fin d → ℝ ↦ (1 : ℝ)) x = 0 := by
  ext i; simp [gradVec, partialDeriv]

private lemma const_one_hsol {d : ℕ} (R : ℝ) :
    IsWeakEllipticSol (euclBall (0 : Fin d → ℝ) R)
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ (1 : ℝ))
      (gradVec (fun _ : Fin d → ℝ ↦ (1 : ℝ))) :=
  isWeakEllipticSol_of_contDiff (euclBall (0 : Fin d → ℝ) R) contDiff_const fun φ _ _ _ ↦ by
    simp_rw [gradVec_const_one, Matrix.mulVec_zero, zero_dotProduct, MeasureTheory.integral_zero]

/-- Concrete 2D instantiation of `moser_local_harnack_ball` on `A = I₂`, `u ≡ 1`. -/
theorem harnack_2d_const :
    ∀ᵐ _ ∂(volume.restrict (euclBall (0 : Fin 2 → ℝ) 1)),
      ∀ᵐ _ ∂(volume.restrict (euclBall (0 : Fin 2 → ℝ) 1)),
        (1 : ℝ) ≤ moserLocalHarnackConst 2 1 1 * 1 :=
  moser_local_harnack_ball (d := 2) (by omega)
    (A := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (lam := 1) (Lam := 1) (R := 1) 0
    zero_lt_one zero_lt_one zero_lt_one
    (fun _ _ ↦ measurable_const) (fun x _ ξ ↦ id_ell x ξ) (fun x _ ξ ↦ id_bd x ξ)
    (u := fun _ ↦ (1 : ℝ)) (g := gradVec (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)))
    (const_one_hsol (d := 2) (4 * 1)) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)

/-- Concrete 3D instantiation of `moser_local_harnack_ball` on `A = I₃`, `u ≡ 1`. -/
theorem harnack_3d_const :
    ∀ᵐ _ ∂(volume.restrict (euclBall (0 : Fin 3 → ℝ) 1)),
      ∀ᵐ _ ∂(volume.restrict (euclBall (0 : Fin 3 → ℝ) 1)),
        (1 : ℝ) ≤ moserLocalHarnackConst 3 1 1 * 1 :=
  moser_local_harnack_ball (d := 3) (by omega)
    (A := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (lam := 1) (Lam := 1) (R := 1) 0
    zero_lt_one zero_lt_one zero_lt_one
    (fun _ _ ↦ measurable_const) (fun x _ ξ ↦ id_ell x ξ) (fun x _ ξ ↦ id_bd x ξ)
    (u := fun _ ↦ (1 : ℝ)) (g := gradVec (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)))
    (const_one_hsol (d := 3) (4 * 1)) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)

/-- Concrete 2D instantiation of `moser_local_harnack_ball_c1` on `A = I₂`, `u ≡ 1`. -/
theorem harnack_2d_const_c1 (x y : Fin 2 → ℝ) (hx : x ∈ euclBall 0 1) (hy : y ∈ euclBall 0 1) :
    (1 : ℝ) ≤ moserLocalHarnackConst 2 1 1 * 1 :=
  moser_local_harnack_ball_c1 (d := 2) (by omega) (A := fun _ ↦ 1) 0
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ measurable_const) (fun z _ ξ ↦ id_ell z ξ) (fun z _ ξ ↦ id_bd z ξ)
    contDiff_const (fun _ _ ↦ by norm_num)
    (fun _ _ _ _ ↦ by
      simp_rw [gradVec_const_one, Matrix.mulVec_zero, zero_dotProduct, MeasureTheory.integral_zero])
    x hx y hy

/-- Concrete 2D instantiation of `moser_liouville_bddBelow_c1` on `A = I₂`, `u ≡ 5`. -/
theorem liouville_2d_const_c1 (x y : Fin 2 → ℝ) : (5 : ℝ) = 5 :=
  moser_liouville_bddBelow_c1 (d := 2) (by omega) (A := fun _ ↦ 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (m := 5)
    (fun _ _ ↦ measurable_const) id_ell id_bd
    contDiff_const (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp [gradVec, partialDeriv]) x y

/-- Signature check for `weak_sol_locally_bounded` (`d = 2`). -/
theorem locally_bounded_2d_sig {A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {u : (Fin 2 → ℝ) → ℝ} {g : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hA_m : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_e : ∀ x ∈ euclBall (0 : Fin 2 → ℝ) 2, ∀ ξ, (1 : ℝ) * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_b : ∀ x ∈ euclBall (0 : Fin 2 → ℝ) 2, ∀ ξ,
      euclNormSq (A x *ᵥ ξ) ≤ (2 : ℝ) ^ 2 * euclNormSq ξ)
    (hu : IsWeakEllipticSol (euclBall 0 2) A u g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume.restrict (euclBall 0 1)), |u x| ≤ M :=
  weak_sol_locally_bounded (d := 2) (by omega) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hA_m hA_e hA_b hu

/-- Signature check for `degiorgi_nash_moser_osc_decay` (`d = 3`). -/
theorem osc_decay_3d_sig {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {u : (Fin 3 → ℝ) → ℝ} {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hA_m : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_e : ∀ x ∈ euclBall (0 : Fin 3 → ℝ) 4, ∀ ξ, (1 : ℝ) * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_b : ∀ x ∈ euclBall (0 : Fin 3 → ℝ) 4, ∀ ξ,
      euclNormSq (A x *ᵥ ξ) ≤ (2 : ℝ) ^ 2 * euclNormSq ξ)
    (hu : IsWeakEllipticSol (euclBall 0 4) A u g) :
    let C := moserLocalHarnackConst 3 1 2
    let θ := (C - 1) / (C + 1)
    let α := -Real.log θ / Real.log 4
    0 < α ∧ ∀ x ∈ euclBall (0 : Fin 3 → ℝ) 1, ∀ r : ℝ, 0 < r → r ≤ 2 →
      essOsc u (euclBall x r) ≤ ((8 : ℝ) ^ α * essOsc u (euclBall 0 3)) * (r / 4) ^ α := by
  have h := degiorgi_nash_moser_osc_decay (d := 3) (by omega) (R := 4) 0
    (by norm_num) (by norm_num) (by norm_num) hA_m hA_e hA_b hu
  refine ⟨h.1, fun x hx r hr hr2 ↦ ?_⟩
  have hres := h.2 x (by simpa using hx) r hr (by linarith)
  simpa [show (3 : ℝ) * 4 / 4 = 3 by norm_num] using hres

end OptimizationDynamicsTest.PDE.Elliptic.DeGiorgiNashMoserComplete
