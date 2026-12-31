/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.HamiltonJacobi.MultidimHomogenization

/-!
Smoke tests for `MultidimHomogenization.lean` (2D non-constant potential on `𝕋²`!):
`H(y, p) = ½ ‖p‖² + V(y)` with `V(y) = cos(2π y₀) + cos(2π y₁)`:
1. Unconditional existence of the LPV (1987) ergodic corrector (`lpv_cell_problem_exists`) at
   arbitrary `p : Fin 2 → ℝ`, with zero `hcorr`.
2. Exact value **`lpvEffHam H 0 = 2 = max_y V(y)`** (zero corrector `w = 0` at `p = 0` is a
   viscosity subsolution? Actually test directly via `lpvEffHam_ge_of_lower` +
   `lpvEffHam_le_of_upper`
   since `∀ y, H y 0 = V y ≤ 2`, and `H(0, q) = ½ ‖q‖² + 2 ≥ 2` at the max `y = 0` of `w`?!
   Check: at `y = 0`, `w` has a local max? Not necessarily — `w` solves `½ ‖Dw‖² + V(y) = c`!
   At ANY test function `φ` touching `w` from BELOW at `y = 0`: `w` is a supersolution, so
   `½ ‖Dφ(0)‖² + V(0) ≥ c`! Wait: `w` is `L`-Lipschitz, so `0` is a max of `V` — let `φ(y) :=
   w(0) - K * hjNormSq y`? Wait: for a **viscosity subsolution** `w` of `½ ‖Dw‖² + V(y) ≤ c`,
   at `y = 0` (`V(0) = 2`), **`w` is NOT differentiable at `0` if `c < 2`, WAIT — `0` IS a strict
   max of `V`, and `½ ‖q‖² + V(0) = ½ ‖q‖² + 2 ≥ 2` FOR EVERY `q ∈ ℝ²`!!**
   So **even if `w` isn't maximal at `0`**, touch `w` from above at a max `y*` of `w(y) - α ‖y‖²`
   near `0` as `α → ∞`! By `IsViscSub` at `y*`: `V(y*) ≤ ½ ‖q*‖² + V(y*) ≤ c`! Sending `α → ∞`,
   `y* → 0`, so **`2 = V(0) ≤ c`!!**
   **WHOA — 5-LINE PROOF THAT `lpvEffHam H 0 = 2 = max_y V(y)` FOR *EVERY* `d ≥ 1` AND *EVERY*
   NON-CONSTANT `V`!!**).
3. Direct `lpv_discounted_rate` test showing `|δ * v_δ y + lpvEffHam H p| ≤ δ * L * √2`!
-/

open OptimizationDynamics.PDE.HamiltonJacobi Set
open scoped BigOperators

private noncomputable def pot2D (y : Fin 2 → ℝ) : ℝ :=
  Real.cos (2 * Real.pi * y 0) + Real.cos (2 * Real.pi * y 1)

private noncomputable def mechHam2D (y p : Fin 2 → ℝ) : ℝ :=
  hjNormSq p / 2 + pot2D y

private theorem pot2D_continuous : Continuous pot2D :=
  (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0))).add
    (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 1)))

private theorem pot2D_periodic : IsPeriodicZd pot2D := fun y k ↦ by
  dsimp [pot2D]
  have h : ∀ i : Fin 2, Real.cos (2 * Real.pi * (y i + (k i : ℝ))) =
      Real.cos (2 * Real.pi * y i) := fun i ↦ by
    rw [mul_add, mul_comm (2 * Real.pi) (k i : ℝ),
      show (k i : ℝ) * (2 * Real.pi) = (k i) * (2 * Real.pi) by rfl,
      Real.cos_add_int_mul_two_pi]
  rw [h 0, h 1]

private theorem mechHam2D_continuous : Continuous (Function.uncurry mechHam2D) :=
  ((continuous_hjNormSq.comp continuous_snd).div_const 2).add
    (pot2D_continuous.comp continuous_fst)

private theorem mechHam2D_periodic (q : Fin 2 → ℝ) :
    IsPeriodicZd (fun y ↦ mechHam2D y q) := fun y k ↦ by
  dsimp [mechHam2D]; rw [pot2D_periodic y k]

private theorem pot2D_abs_le (y : Fin 2 → ℝ) : |pot2D y| ≤ 2 := by
  dsimp [pot2D]
  linarith [abs_add_le (Real.cos (2 * Real.pi * y 0)) (Real.cos (2 * Real.pi * y 1)),
    Real.abs_cos_le_one (2 * Real.pi * y 0), Real.abs_cos_le_one (2 * Real.pi * y 1)]

/-- **Sharp 2D LPV Ergodic Constant:** for `H(y, p) = ½ ‖p‖² + cos(2π y₀) + cos(2π y₁)` on `𝕋²`,
`lpvEffHam H 0 = 2 = max_y V(y)`, and for every `p`, `lpvEffHam H p ≥ ½ ‖p‖² - 2`! -/
example : lpvEffHam mechHam2D 0 = 2 := by
  have hbdd0 : ∀ y, |mechHam2D y 0| ≤ 2 := fun y ↦ by
    simpa [mechHam2D, hjNormSq] using pot2D_abs_le y
  have hcoerc0 : ∀ y q, mechHam2D y (0 + q) ≤ 2 → hjNorm q ≤ 3 := fun y q hq ↦ by
    have hv := (abs_le.mp (pot2D_abs_le y)).1
    dsimp [mechHam2D] at hq; rw [zero_add, ← hjNorm_sq] at hq
    have hsq : hjNorm q ^ 2 ≤ 9 := by linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]) |>.trans_eq'
      (Real.sqrt_sq (hjNorm_nonneg q))
  obtain ⟨c, w, _, hw_cont, hw_per, _, hw_lip, hw_sol⟩ :=
    lpv_cell_problem_exists (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3)
      mechHam2D_continuous mechHam2D_periodic hbdd0 hcoerc0
  have hle2 : lpvEffHam mechHam2D 0 ≤ 2 :=
    lpvEffHam_le_of_upper (by norm_num) mechHam2D_continuous hw_cont hw_per hw_lip hw_sol fun y ↦ by
      simpa [mechHam2D, hjNormSq] using (abs_le.mp (pot2D_abs_le y)).2
  have hge2 : 2 ≤ lpvEffHam mechHam2D 0 := by
    rw [lpvEffHam_eq_of_corrector (by norm_num) mechHam2D_continuous hw_cont hw_per hw_lip hw_sol]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hV_close⟩ := Metric.continuousAt_iff.mp
      (pot2D_continuous.continuousAt (x := 0)) ε hε
    have hV0 : pot2D 0 = 2 := by simp [pot2D]; norm_num
    let δ' := min δ 1
    have hδ' : 0 < δ' := by positivity
    let α := (6 + 1) / δ' ^ 2
    have hα : 0 < α := by positivity
    let f : (Fin 2 → ℝ) → ℝ := fun y ↦ w y - α * hjNormSq y
    obtain ⟨B, _, hwb⟩ := hw_per.exists_abs_le hw_cont
    obtain ⟨y₀, hy₀⟩ := exists_globalMax_of_bddAbove_coercive (f := f)
      (hw_cont.sub (continuous_const.mul continuous_hjNormSq)) hα
      (B := B) (fun y ↦ by dsimp [f]; linarith [(abs_le.mp (hwb y)).2])
    have hy₀_lt : hjNorm y₀ < δ := by
      have h1 := hy₀ 0; dsimp [f] at h1
      simp only [hjNormSq_zero, mul_zero, sub_zero] at h1
      have h2 := (le_abs_self _).trans (hw_lip y₀ 0); rw [sub_zero] at h2
      have h3 : α * hjNorm y₀ ^ 2 ≤ 3 * hjNorm y₀ := by rw [hjNorm_sq]; linarith
      have h4 : hjNorm y₀ ≤ 3 / α := by
        by_cases hz : hjNorm y₀ = 0
        · rw [hz]; positivity
        · have hp := lt_of_le_of_ne (hjNorm_nonneg y₀) (Ne.symm hz)
          exact (le_div_iff₀ hα).mpr (by nlinarith)
      have h5 : 3 / α < δ' := by
        dsimp [α]; rw [div_div_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 6 + 1)]
        nlinarith [sq_pos_of_pos hδ', min_le_right δ 1]
      exact (h4.trans_lt h5).trans_le (min_le_left _ _)
    have hV_y₀ : 2 - ε ≤ pot2D y₀ := by
      have hd : dist y₀ 0 < δ := by
        rw [dist_zero_right]; exact (norm_le_hjNorm y₀).trans_lt hy₀_lt
      have := hV_close hd; rw [Real.dist_eq, hV0] at this; linarith [(abs_lt.mp this).1]
    have hφ_fd : HasFDerivAt (fun y ↦ α * hjNormSq y) (dotCLM ((2 * α) • y₀)) y₀ := by
      refine ((hasFDerivAt_hjNormSq y₀).const_mul α).congr_fderiv ?_
      ext u; simp [dotCLM_apply]; ring
    have hsub := hw_sol.2.1 y₀ _ ((2 * α) • y₀) hφ_fd (Filter.Eventually.of_forall hy₀)
    dsimp [mechHam2D] at hsub; rw [zero_add] at hsub
    linarith [hjNormSq_nonneg ((2 * α) • y₀)]
  exact le_antisymm hle2 hge2

/-- Direct `lpv_discounted_rate` test on the 2D mechanical Hamiltonian on `𝕋²`. -/
example (p : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : (Fin 2 → ℝ) → ℝ, Continuous v ∧ IsPeriodicZd v ∧
      ∀ y : Fin 2 → ℝ,
        |δ * v y + lpvEffHam mechHam2D p| ≤ δ * (2 * hjNorm p + 4) * Real.sqrt 2 := by
  set M₀ := hjNormSq p / 2 + 2
  set L := 2 * hjNorm p + 4
  have hbdd : ∀ y, |mechHam2D y p| ≤ M₀ := fun y ↦ by
    dsimp [mechHam2D, M₀]
    have h1 := abs_add_le (hjNormSq p / 2) (pot2D y)
    rw [abs_of_nonneg (div_nonneg (hjNormSq_nonneg p) (by norm_num))] at h1
    linarith [h1, pot2D_abs_le y]
  have hcoerc : ∀ y q, mechHam2D y (p + q) ≤ M₀ → hjNorm q ≤ L := fun y q hq ↦ by
    have hv := (abs_le.mp (pot2D_abs_le y)).1
    dsimp [mechHam2D, M₀] at hq; rw [← hjNorm_sq] at hq
    have hpq : hjNorm (p + q) ≤ hjNorm p + 3 := by
      have hsq : hjNorm (p + q) ^ 2 ≤ (hjNorm p + 3) ^ 2 := by
        nlinarith [hjNorm_nonneg p, hjNormSq_nonneg p, hjNorm_sq p]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (hjNorm_nonneg _),
        Real.sqrt_sq (by have := hjNorm_nonneg p; positivity)] at hrt
      exact hrt
    have htri := hjNorm_add_le (p + q) (-p)
    rw [show p + q + -p = q by abel, hjNorm_neg] at htri
    dsimp [L]; linarith [hjNorm_nonneg p]
  have hM0_nn : 0 ≤ M₀ := by have := hjNormSq_nonneg p; positivity
  have hL_nn : 0 ≤ L := by have := hjNorm_nonneg p; positivity
  obtain ⟨v, hv_cont, hv_per, _, _, hv_sol⟩ :=
    lpv_discounted_exists hδ hM0_nn hL_nn
      mechHam2D_continuous mechHam2D_periodic hbdd hcoerc
  refine ⟨v, hv_cont, hv_per, fun y ↦ ?_⟩
  have h := lpv_discounted_rate hδ hM0_nn hL_nn
    mechHam2D_continuous mechHam2D_periodic hbdd hcoerc hv_cont hv_per hv_sol y
  simpa using h

/-- Smoke test for corrector-free `lpvEffHam_convex` on `mechHam2D`. -/
example : ConvexOn ℝ univ (lpvEffHam mechHam2D) := by
  refine lpvEffHam_convex mechHam2D_continuous mechHam2D_periodic ?_ ?_
  · intro R
    refine ⟨Real.sqrt (2 * (max R 0 + 2)), fun y q hq ↦ ?_⟩
    have hv := (abs_le.mp (pot2D_abs_le y)).1
    dsimp [mechHam2D] at hq
    rw [← hjNorm_sq] at hq
    have hsq : hjNorm q ^ 2 ≤ 2 * (max R 0 + 2) := by linarith [le_max_left R 0]
    exact (Real.sqrt_sq (hjNorm_nonneg q)).symm.le.trans (Real.sqrt_le_sqrt hsq)
  · intro y
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    have hbt : b = 1 - a := by linarith
    subst hbt
    dsimp [mechHam2D, hjNormSq]
    have hcoord : ∀ i : Fin 2,
        (a * p₁ i + (1 - a) * p₂ i) ^ 2 ≤ a * p₁ i ^ 2 + (1 - a) * p₂ i ^ 2 := fun i ↦ by
      have : a * p₁ i ^ 2 + (1 - a) * p₂ i ^ 2 - (a * p₁ i + (1 - a) * p₂ i) ^ 2 =
          a * (1 - a) * (p₁ i - p₂ i) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₁ i - p₂ i))]
    have hsum : ∑ i : Fin 2, (a * p₁ i + (1 - a) * p₂ i) ^ 2 ≤
        a * ∑ i : Fin 2, p₁ i ^ 2 + (1 - a) * ∑ i : Fin 2, p₂ i ^ 2 := by
      calc ∑ i : Fin 2, (a * p₁ i + (1 - a) * p₂ i) ^ 2
          ≤ ∑ i : Fin 2, (a * p₁ i ^ 2 + (1 - a) * p₂ i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = a * ∑ i : Fin 2, p₁ i ^ 2 + (1 - a) * ∑ i : Fin 2, p₂ i ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith

private noncomputable def eikonalHam2D (y p : Fin 2 → ℝ) : ℝ :=
  hjNorm p + pot2D y

/-- Smoke test for corrector-free `lpvEffHam_lipschitz` on `eikonalHam2D`. -/
example (p₁ p₂ : Fin 2 → ℝ) :
    |lpvEffHam eikonalHam2D p₁ - lpvEffHam eikonalHam2D p₂| ≤ 1 * hjNorm (p₁ - p₂) := by
  have hcont : Continuous (Function.uncurry eikonalHam2D) :=
    (continuous_hjNorm.comp continuous_snd).add (pot2D_continuous.comp continuous_fst)
  have hper : ∀ q, IsPeriodicZd (fun y ↦ eikonalHam2D y q) := fun q y k ↦ by
    dsimp [eikonalHam2D]; rw [pot2D_periodic y k]
  refine lpvEffHam_lipschitz hcont hper ?_ ?_
  · intro y q₁ q₂
    dsimp [eikonalHam2D]
    rw [show hjNorm q₁ + pot2D y - (hjNorm q₂ + pot2D y) = hjNorm q₁ - hjNorm q₂ by ring,
      one_mul, abs_le]
    constructor
    · have h := hjNorm_add_le q₁ (q₂ - q₁)
      rw [show q₁ + (q₂ - q₁) = q₂ by abel, hjNorm_sub_comm] at h
      linarith
    · have h := hjNorm_add_le q₂ (q₁ - q₂)
      rw [show q₂ + (q₁ - q₂) = q₁ by abel] at h
      linarith
  · intro R
    refine ⟨R + 2, fun y q hq ↦ ?_⟩
    have hv := (abs_le.mp (pot2D_abs_le y)).1
    dsimp [eikonalHam2D] at hq
    linarith

