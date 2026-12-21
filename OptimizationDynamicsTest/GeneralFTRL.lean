/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.GeneralFTRL

/-!
# Regression tests for general FTRL, optimistic FTRL, and dual averaging (`11.10`–`11.12`)
-/

open Finset OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.GeneralFTRL

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {ϕ : ℕ → E → ℝ} {x : ℕ → E}
    (hx : ∀ t, x t ∈ K)
    (hmin : ∀ t, ∀ u ∈ K, ∑ k ∈ range t, ϕ k (x t) ≤ ∑ k ∈ range t, ϕ k u)
    (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, ϕ t (x t) - ∑ t ∈ range T, ϕ t u ≤
      ∑ t ∈ range T, (ϕ t (x t) - ϕ t (x (t + 1))) :=
  followTheLeader_regret_le hx hmin T hu

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {R f : ℕ → E → ℝ} {x : ℕ → E}
    (hx : ∀ t, x t ∈ K)
    (hR : ∀ t, ∀ u ∈ K, R t u ≤ R (t + 1) u)
    (hmin : ∀ t, ∀ u ∈ K, R t (x t) + ∑ k ∈ range t, f k (x t) ≤ R t u + ∑ k ∈ range t, f k u)
    (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, f t (x t) - ∑ t ∈ range T, f t u ≤
      R T u - R 0 (x 0) + ∑ t ∈ range T, (f t (x t) - f t (x (t + 1))) :=
  generalFTRL_regret_le hx hR hmin T hu

example (g : ℕ → StrongDual ℝ (Bool → ℝ)) {η : ℝ} (hη : 0 < η) (T : ℕ)
    {u : Bool → ℝ} (hu : u ∈ simplex Bool) :
    ∑ t ∈ range T, g t (linearizedFTRL (entropyMirrorMap Bool) 0 (fun k ↦ η • g k) t - u) ≤
      (entropyMirrorMap Bool).fenchelCoupling u 0 / η +
        η / (2 * (1 / 4)) * ∑ t ∈ range T, ‖g t‖ ^ 2 :=
  linearizedFTRL_regret_le (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (by norm_num) hη 0 g T hu

example (g m : ℕ → StrongDual ℝ (Bool → ℝ)) {η : ℝ} (hη : 0 < η) (T : ℕ)
    {u : Bool → ℝ} (hu : u ∈ simplex Bool) :
    let x := optimisticFTRL (entropyMirrorMap Bool) 0 (fun k ↦ η • g k) (fun k ↦ η • m k)
    ∑ t ∈ range T, g t (x t - u) ≤
      (entropyMirrorMap Bool).fenchelCoupling u 0 / η +
        η / (2 * (1 / 4)) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
          (1 / 4 : ℝ) / (4 * η) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2 :=
  optimisticFTRL_rvu_regret_le (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (by norm_num) hη 0 g m T hu

example (g : ℕ → StrongDual ℝ (Bool → ℝ)) {η : ℝ} (hη : 0 < η) (T : ℕ)
    {u : Bool → ℝ} (hu : u ∈ simplex Bool) :
    let m : ℕ → StrongDual ℝ (Bool → ℝ) := fun k ↦ match k with | 0 => 0 | k + 1 => g k
    ∑ t ∈ range T, g t (optimisticFTRL (entropyMirrorMap Bool) 0
        (fun k ↦ η • g k) (fun k ↦ η • m k) t - u) ≤
      (entropyMirrorMap Bool).fenchelCoupling u 0 / η +
        η / (4 * (1 / 4)) * ((if T = 0 then 0 else ‖g 0‖ ^ 2) +
          ∑ t ∈ range (T - 1), ‖g (t + 1) - g t‖ ^ 2) :=
  optimisticFTRL_variation_regret_le (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (by norm_num) hη 0 g T hu

/-- Continuous bilinear payoff corresponding to matching pennies on `Bool → ℝ`. -/
noncomputable def mpBilinear : (Bool → ℝ) →L[ℝ] (Bool → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ x false * y false - x false * y true - x true * y false + x true * y true
          map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun c a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun a b ↦ by
        apply LinearMap.ext; intro y
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]; ring
      map_smul' := fun c a ↦ by
        apply LinearMap.ext; intro y
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
    4 (fun x y ↦ by
      have hxf : |x false| ≤ ‖x‖ := norm_le_pi_norm x false
      have hxt : |x true| ≤ ‖x‖ := norm_le_pi_norm x true
      have hyf : |y false| ≤ ‖y‖ := norm_le_pi_norm y false
      have hyt : |y true| ≤ ‖y‖ := norm_le_pi_norm y true
      calc ‖x false * y false - x false * y true - x true * y false + x true * y true‖
          ≤ |x false * y false| + |x false * y true| + |x true * y false| + |x true * y true| := by
            rw [Real.norm_eq_abs]
            have h1 := abs_add_le
              (x false * y false - x false * y true - x true * y false) (x true * y true)
            have h2 := abs_sub (x false * y false - x false * y true) (x true * y false)
            have h3 := abs_sub (x false * y false) (x false * y true)
            linarith
        _ = |x false| * |y false| + |x false| * |y true| +
              |x true| * |y false| + |x true| * |y true| := by
            simp only [abs_mul]
        _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ := by
            gcongr
        _ = 4 * ‖x‖ * ‖y‖ := by ring)

example {T : ℕ} (hT : 0 < T) :
    let η : ℝ := 1 / 32
    let M := entropyMirrorMap Bool
    let x := optimisticBilinearX M M mpBilinear 0 0 η
    let y := optimisticBilinearY M M mpBilinear 0 0 η
    dualityGap (simplex Bool) (simplex Bool) (fun a b ↦ mpBilinear a b)
        ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤
      ((Real.log (Fintype.card Bool) + Real.log (Fintype.card Bool)) / η +
        η * (‖mpBilinear.flip (y 0)‖ ^ 2 / (2 * (1 / 4)) +
          ‖mpBilinear (x 0)‖ ^ 2 / (2 * (1 / 4)))) / T := by
  have hB : ‖mpBilinear‖ ≤ 4 := by
    apply LinearMap.mkContinuous₂_norm_le
    norm_num
  have hstep : 2 * (1 / 32 : ℝ) ^ 2 * ‖mpBilinear‖ ^ 2 ≤ (1 / 4 : ℝ) * (1 / 4) := by
    have hsq : ‖mpBilinear‖ ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
    linarith [hsq]
  exact optimisticFTRL_bilinear_ergodic_rate
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (by norm_num) (by norm_num) (by norm_num)
    mpBilinear hstep 0 0
    ⟨simplexBarycenter Bool, simplexBarycenter_mem_simplex⟩
    ⟨simplexBarycenter Bool, simplexBarycenter_mem_simplex⟩
    (fun _ hu ↦ entropyMirrorMap_fenchelCoupling_zero_le Bool hu)
    (fun _ hv ↦ entropyMirrorMap_fenchelCoupling_zero_le Bool hv) hT

example (g : ℕ → StrongDual ℝ (Bool → ℝ)) {α G : ℝ} (hα : 0 < α)
    (T : ℕ) {u : Bool → ℝ} (hu : u ∈ simplex Bool) (hg : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ range T, g t
        (anytimeDualAveraging (entropyMirrorMap Bool) (fun k ↦ α / Real.sqrt (k + 1)) g t - u) ≤
      Real.log (Fintype.card Bool) / α * Real.sqrt (T + 1) + 2 * α * G ^ 2 * Real.sqrt T :=
  simplexEntropyDualAveraging_regret_le Bool hα g T hu hg

end OptimizationDynamicsTest.GeneralFTRL
