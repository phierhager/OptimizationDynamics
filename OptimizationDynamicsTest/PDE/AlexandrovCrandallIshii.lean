/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.AlexandrovCrandallIshii

/-!
Smoke tests for `AlexandrovCrandallIshii.lean` on **genuinely non-smooth (non-`C¹`)** functions
where `CrandallIshiiLemma.lean`'s `C^{1,1}` theorems cannot apply:
1. **Alexandrov's theorem (`alexandrov_twice_diff_ae`)** on `f(x) = |x₀|` on `ℝ¹`.
2. **General Jensen lemma (`jensen_lemma_semiconvex`)** on `φ(x) = |x₀| - 2 x₀²` on
   `closedBall (1/4) (1/2)` (which contains the non-`C¹` kink at `0`!).
3. **Full Crandall–Ishii Theorem 3.2 (`crandall_ishii_semiconvex_semiconcave`)** on non-smooth
   `u(x) = |x₀| - 2 x₀²` and `v(y) = 2 y₀² - |y₀|` (neither is `C¹` globally!).
-/

open OptimizationDynamics.PDE.Viscosity MeasureTheory

private theorem abs_convex_fin1 : ConvexOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ |x 0|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    calc |a * x 0 + b * y 0|
        ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩

/-- **Alexandrov's theorem applies to non-smooth `f(x) = |x₀|` (not differentiable at `0`!).** -/
example :
    volume { x : Fin 1 → ℝ | ¬ ∃ (p : Fin 1 → ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ),
      H.PosSemidef ∧
      memSuperjet2 (fun z : Fin 1 → ℝ ↦ |z 0|) x p H ∧
      memSubjet2 (fun z : Fin 1 → ℝ ↦ |z 0|) x p H } = 0 :=
  alexandrov_twice_diff_ae abs_convex_fin1 (continuous_abs.comp (continuous_apply 0))

/-- **General Jensen's Lemma A.3 (zero `C^{1,1}`!) applies to non-smooth `φ(x) = |x₀| - 2 x₀²`
on `closedBall (1/4) (1/2)` containing the kink at `x = 0`!** -/
example :
    ∃ (x p : Fin 1 → ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ),
      x ∈ Metric.ball (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) ((1 / 2 : ℝ) / 3) ∧
      ‖p‖ < (1 / 10 : ℝ) ∧
      memSuperjet2 (fun z : Fin 1 → ℝ ↦ |z 0| - 2 * euclSq z) x p H ∧
      memSubjet2 (fun z : Fin 1 → ℝ ↦ |z 0| - 2 * euclSq z) x p H ∧
      ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - H).PosSemidef ∧
      (H + (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  have hconv : ConvexOn ℝ Set.univ
      (fun z : Fin 1 → ℝ ↦ (|z 0| - 2 * euclSq z) + (4 / 2 : ℝ) * euclSq z) := by
    have heq : (fun z : Fin 1 → ℝ ↦ (|z 0| - 2 * euclSq z) + (4 / 2 : ℝ) * euclSq z) =
        fun z : Fin 1 → ℝ ↦ |z 0| := by funext z; ring
    rw [heq]; exact abs_convex_fin1
  have hcont : Continuous (fun z : Fin 1 → ℝ ↦ |z 0| - 2 * euclSq z) :=
    (continuous_abs.comp (continuous_apply 0)).sub (continuous_const.mul (by
      unfold euclSq dotProduct; fun_prop))
  have hmax : ∀ y ∈ Metric.closedBall (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (1 / 2),
      |y 0| - 2 * euclSq y ≤
        |(1 / 4 : ℝ)| - 2 * euclSq (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) := fun y _ ↦ by
    have hsq : euclSq y = (y 0) ^ 2 := by simp [euclSq, dotProduct]; ring
    have hsq0 : euclSq (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) = (1 / 4 : ℝ) ^ 2 := by
      simp [euclSq, dotProduct]; ring
    rw [hsq, hsq0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hcomp : 2 * (|y 0| - 1 / 4) ^ 2 = 2 * (y 0) ^ 2 - |y 0| + 1 / 8 := by
      have : |y 0| ^ 2 = (y 0) ^ 2 := sq_abs (y 0)
      nlinarith
    nlinarith [sq_nonneg (|y 0| - 1 / 4)]
  exact jensen_lemma_semiconvex (c := 4) (r := 1 / 2) (γ := 1) (δ := 1 / 10)
    (by norm_num) (by norm_num) one_pos (by norm_num) hconv hcont hmax

/-- **Full Crandall–Ishii Theorem 3.2 (zero `C^{1,1}`!) applies to globally non-`C¹`
`u(x) = |x₀| - 2 x₀²` (`4`-semiconvex) and `v(y) = 2 y₀² - |y₀|` (`4`-semiconcave)!** -/
example :
    let u : (Fin 1 → ℝ) → ℝ := fun z ↦ |z 0| - 2 * euclSq z
    let v : (Fin 1 → ℝ) → ℝ := fun z ↦ 2 * euclSq z - |z 0|
    let x₀ : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    ∃ (X Y : Matrix (Fin 1) (Fin 1) ℝ),
      memSuperjet2Closure u x₀ ((1 : ℝ) • (x₀ - x₀)) X ∧
      memSubjet2Closure v x₀ ((1 : ℝ) • (x₀ - x₀)) Y ∧
      (Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-((1 : ℝ) • 1))
          (-((1 : ℝ) • 1)) ((1 : ℝ) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (Y - X).PosSemidef := by
  intro u v x₀
  have hconv_u : ConvexOn ℝ Set.univ (fun z : Fin 1 → ℝ ↦ u z + (4 / 2 : ℝ) * euclSq z) := by
    have : (fun z : Fin 1 → ℝ ↦ u z + (4 / 2 : ℝ) * euclSq z) = fun z ↦ |z 0| := by
      funext z; dsimp [u]; ring
    rw [this]; exact abs_convex_fin1
  have hconv_v : ConvexOn ℝ Set.univ (fun z : Fin 1 → ℝ ↦ -v z + (4 / 2 : ℝ) * euclSq z) := by
    have : (fun z : Fin 1 → ℝ ↦ -v z + (4 / 2 : ℝ) * euclSq z) = fun z ↦ |z 0| := by
      funext z; dsimp [v]; ring
    rw [this]; exact abs_convex_fin1
  have hcont_u : Continuous u :=
    (continuous_abs.comp (continuous_apply 0)).sub (continuous_const.mul (by
      unfold euclSq dotProduct; fun_prop))
  have hcont_v : Continuous v :=
    (continuous_const.mul (by unfold euclSq dotProduct; fun_prop)).sub
      (continuous_abs.comp (continuous_apply 0))
  have hmax : ∀ x y : Fin 1 → ℝ, dist x x₀ ≤ 1 → dist y x₀ ≤ 1 →
      u x - v y - (1 / 2 : ℝ) * euclSq (x - y) ≤ u x₀ - v x₀ - (1 / 2 : ℝ) * euclSq (x₀ - x₀) := by
    intro x y _ _
    have hx : euclSq x = (x 0) ^ 2 := by simp [euclSq, dotProduct]; ring
    have hy : euclSq y = (y 0) ^ 2 := by simp [euclSq, dotProduct]; ring
    have hx0 : euclSq x₀ = (1 / 4 : ℝ) ^ 2 := by simp [euclSq, dotProduct, x₀]; ring
    have h0 : euclSq (x₀ - x₀) = 0 := by simp [euclSq]
    have h1 : |x 0| - 2 * (x 0) ^ 2 ≤ 1 / 8 := by
      nlinarith [sq_nonneg (|x 0| - 1 / 4), sq_abs (x 0)]
    have h2 : |y 0| - 2 * (y 0) ^ 2 ≤ 1 / 8 := by
      nlinarith [sq_nonneg (|y 0| - 1 / 4), sq_abs (y 0)]
    dsimp [u, v]
    rw [hx, hy, hx0, h0, show x₀ 0 = 1 / 4 from rfl, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    nlinarith [euclSq_nonneg (x - y)]
  exact crandall_ishii_semiconvex_semiconcave (c := 4) (α := 1) (r := 1)
    (by norm_num) one_pos one_pos hconv_u hconv_v hcont_u hcont_v hmax
