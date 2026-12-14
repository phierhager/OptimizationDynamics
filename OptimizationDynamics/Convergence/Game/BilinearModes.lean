/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.BilinearModes
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.Game.OptimisticRotation

/-!
# Last-iterate convergence of OGDA in singular modes

On each paired singular mode, convergence depends on the product of its
singular value and the stepsize. Zero modes preserve their initial component.
A complete pair of orthonormal singular bases reassembles the vector limit.
-/

public section

open Filter Finset Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {K : Y →L[ℝ] X} {η : ℝ}

private theorem optimisticRotation_fixed (η : ℝ) (w : ℂ) (h : η = 0 ∨ w = 0) (n : ℕ) :
    ((optimisticGradientStep η (fun q : ℂ ↦ -Complex.I * q))^[n] (w, w)).1 = w := by
  have hw : optimisticGradientStep η (fun q : ℂ ↦ -Complex.I * q) (w, w) = (w, w) := by
    rcases h with h | h <;> simp [optimisticGradientStep, h]
  exact congrArg Prod.fst (Function.IsFixedPt.iterate hw n)

/-- With paired orthonormal singular bases, the OGDA orbit converges to the
initial kernel component precisely when every excited positive singular mode
satisfies the scalar stability inequality. This differs from [mokhtari2020]
by giving the exact modewise threshold with matching initial iterates. -/
@[main_result, cite mokhtari2020 "Theorem 3, singular-value analysis of bilinear OGDA"
  (relation := adapted),
  convergence (problem := bilinear) (algorithm := optimisticGradient) (mode := lastIterate)
    (rate := "exact modewise stability window 3(ησᵢ)² < 1 on excited positive modes")]
theorem ogda_bilinear_stability_iff
    {ι : Type*} [Fintype ι] (a : OrthonormalBasis ι ℝ X) (b : OrthonormalBasis ι ℝ Y)
    (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hK : ∀ i, K (b i) = σ i • a i) (hKa : ∀ i, K.adjoint (a i) = σ i • b i)
    (hη : 0 < η) (p q : X × Y)
    (hq : ∀ i, bilinearMode (a i) (b i) q =
      if σ i = 0 then bilinearMode (a i) (b i) p else 0) :
    Tendsto (fun n ↦ ((optimisticGradientStep η (bilinearSaddleField K))^[n] (p, p)).1)
      atTop (𝓝 q) ↔
      ∀ i, 0 < σ i → bilinearMode (a i) (b i) p ≠ 0 → 3 * (η * σ i) ^ 2 < 1 := by
  let w := fun n ↦ ((optimisticGradientStep η (bilinearSaddleField K))^[n] (p, p)).1
  let C := fun i ↦ bilinearMode (a i) (b i)
  have heq (i : ι) (n : ℕ) : C i (w n) =
      ((optimisticGradientStep (η * σ i) (fun r : ℂ ↦ -Complex.I * r))^[n] (C i p, C i p)).1 :=
    bilinearMode_optimisticGradient_iterate (hK i) (hKa i) η p n
  have htarget (i : ι) : C i q = if σ i = 0 then C i p else 0 := hq i
  change Tendsto w atTop (𝓝 q) ↔ ∀ i, 0 < σ i → C i p ≠ 0 → _
  constructor
  · intro hw i hi hiz
    have ht := ((C i).continuous.tendsto q).comp hw
    change Tendsto (fun n ↦ C i (w n)) atTop (𝓝 (C i q)) at ht
    exact (ogda_rotation_stability_iff (mul_pos hη hi) hiz).mp (by
      simpa only [heq, htarget i, ite_eq_right hi.ne'] using ht)
  · intro h
    have hm (i : ι) : Tendsto (fun n ↦ C i (w n)) atTop (𝓝 (C i q)) := by
      by_cases hi : σ i = 0
      · have hk (n : ℕ) := optimisticRotation_fixed (η * σ i) (C i p)
          (Or.inl (by rw [hi, mul_zero])) n
        simpa only [heq, hk, htarget i, ite_eq_left hi] using (tendsto_const_nhds (x := C i p))
      · by_cases hp : C i p = 0
        · have hk (n : ℕ) := optimisticRotation_fixed (η * σ i) (C i p) (Or.inr hp) n
          have hz (n : ℕ) : C i (w n) = 0 := (heq i n).trans ((hk n).trans hp)
          simp_rw [hz, htarget i, ite_eq_right hi]
          exact tendsto_const_nhds
        · have hs : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm hi)
          simpa only [heq, htarget i, ite_eq_right hi] using
            (ogda_rotation_stability_iff (mul_pos hη hs) hp).mpr (h i hs hp)
    have hX (i : ι) : Tendsto (fun n ↦ ⟪a i, (w n).1⟫_ℝ • a i)
        atTop (𝓝 (⟪a i, q.1⟫_ℝ • a i)) := by
      simpa only [C, bilinearMode_re, Function.comp_apply] using
        ((Complex.continuous_re.tendsto (C i q)).comp (hm i)).smul tendsto_const_nhds
    have hY (i : ι) : Tendsto (fun n ↦ ⟪b i, (w n).2⟫_ℝ • b i)
        atTop (𝓝 (⟪b i, q.2⟫_ℝ • b i)) := by
      simpa only [C, bilinearMode_im, Function.comp_apply] using
        ((Complex.continuous_im.tendsto (C i q)).comp (hm i)).smul tendsto_const_nhds
    have hx : Tendsto (fun n ↦ (w n).1) atTop (𝓝 q.1) := by
      simpa only [a.sum_repr'] using tendsto_finsetSum univ (fun i _ ↦ hX i)
    have hy : Tendsto (fun n ↦ (w n).2) atTop (𝓝 q.2) := by
      simpa only [b.sum_repr'] using tendsto_finsetSum univ (fun i _ ↦ hY i)
    exact hx.prodMk_nhds hy

@[deprecated (since := "2026-12-13")]
alias optimisticGradient_bilinear_tendsto_iff := ogda_bilinear_stability_iff

end OptimizationDynamics
