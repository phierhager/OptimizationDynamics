/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OptimizationDynamics.Dynamics.Popov

/-!
# Singular modes of bilinear saddle dynamics

For a bilinear payoff ⟪K y, x⟫, a singular pair of K identifies an invariant
rotation mode of the saddle field. The projection commutes with the
unconstrained optimistic-gradient recurrence.
-/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamics

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The complex coordinate along a pair of left and right singular vectors. -/
noncomputable def bilinearMode (a : X) (b : Y) : (X × Y) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ X Y)) +
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
      (Complex.ofRealCLM.comp ((innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ X Y)))

@[simp]
theorem bilinearMode_re (a : X) (b : Y) (p : X × Y) :
    (bilinearMode a b p).re = ⟪a, p.1⟫_ℝ := by
  simp [bilinearMode, Complex.mul_re]

@[simp]
theorem bilinearMode_im (a : X) (b : Y) (p : X × Y) :
    (bilinearMode a b p).im = ⟪b, p.2⟫_ℝ := by
  simp [bilinearMode, Complex.mul_im]

variable [CompleteSpace X] [CompleteSpace Y]

/-- The saddle vector field for the payoff ⟪K y, x⟫ with x minimizing and y maximizing. -/
noncomputable def bilinearSaddleField (K : Y →L[ℝ] X) (p : X × Y) : X × Y :=
  (K p.2, -(K.adjoint p.1))

/-- The two singular-vector relations turn the saddle field into a complex rotation. -/
theorem bilinearMode_saddleField {K : Y →L[ℝ] X} {a : X} {b : Y} {σ : ℝ}
    (hK : K b = σ • a) (hKa : K.adjoint a = σ • b) (p : X × Y) :
    bilinearMode a b (bilinearSaddleField K p) =
      (σ : ℂ) * (-Complex.I * bilinearMode a b p) := by
  apply Complex.ext
  · have h := K.adjoint_inner_left p.2 a
    rw [hKa, real_inner_smul_left] at h
    simpa [bilinearSaddleField, Complex.mul_re, Complex.mul_im] using h.symm
  · have h := K.adjoint_inner_left b p.1
    rw [hK, real_inner_smul_right] at h
    have h' : ⟪b, -(K.adjoint p.1)⟫_ℝ = -(σ * ⟪a, p.1⟫_ℝ) := by
      rw [inner_neg_right, real_inner_comm (K.adjoint p.1) b, h, real_inner_comm a p.1]
    simpa [bilinearSaddleField, Complex.mul_re, Complex.mul_im, mul_neg] using h'

/-- The OGDA iterate in a singular mode is the previously normalized unit rotation
with stepsize multiplied by the singular value. -/
theorem bilinearMode_optimisticGradient_iterate {K : Y →L[ℝ] X} {a : X} {b : Y} {σ : ℝ}
    (hK : K b = σ • a) (hKa : K.adjoint a = σ • b) (η : ℝ) (p : X × Y) (n : ℕ) :
    bilinearMode a b ((optimisticGradientStep η (bilinearSaddleField K))^[n] (p, p)).1 =
      ((optimisticGradientStep (η * σ) (fun w : ℂ ↦ -Complex.I * w))^[n]
        (bilinearMode a b p, bilinearMode a b p)).1 := by
  let L := bilinearMode a b
  let C := fun w : (X × Y) × (X × Y) ↦ (L w.1, L w.2)
  have hc : Function.Semiconj C (optimisticGradientStep η (bilinearSaddleField K))
      (optimisticGradientStep (η * σ) (fun w : ℂ ↦ -Complex.I * w)) := by
    intro w
    unfold C optimisticGradientStep
    simp only [map_add, map_sub, map_smul, L, bilinearMode_saddleField hK hKa,
      Prod.mk.injEq, and_true, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  exact congrArg Prod.fst (hc.iterate_right n (p, p))

alias bilinearMode_ogda_iterate := bilinearMode_optimisticGradient_iterate

end OptimizationDynamics
