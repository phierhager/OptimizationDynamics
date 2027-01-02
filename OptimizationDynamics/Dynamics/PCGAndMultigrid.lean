/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.Normed.Operator.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.Basic -- shake: keep
import Mathlib.Tactic.Positivity.Finset

/-!
# PCG Chebyshev Convergence and Hackbusch Two-Grid / W-Cycle Multigrid Contraction

This module formalizes two classical pillars of iterative linear solvers for SPD PDE systems
(Kelley 1995; Hackbusch 1985; Borzì–Schulz 2012):

1. **Chebyshev Polynomial Extremal Bounds & PCG Convergence**:
   - `chebyshevT_abs_le_one`: `|z| ≤ 1 ⇒ |(T ℝ k).eval z| ≤ 1`.
   - `chebyshevT_eq_half_pow_add_inv`: for `z ≥ 1` and `w = z + √(z² - 1)`,
     `(T ℝ k).eval z = (w^k + w^{-k}) / 2`.
   - `chebyshevT_ge_half_pow`: `(T ℝ k).eval z ≥ (1 / 2) * (z + √(z² - 1)) ^ k`.
   - `shifted_chebyshev_bound`: exact extremal bound on `[lam_min, lam_max]` with condition number
     `κ = lam_max / lam_min`: `∃ p ∈ ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
     ∀ lam ∈ [lam_min, lam_max], |p.eval lam| ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k`.
   - `cg_chebyshev_convergence`: sharp energy-norm CG/PCG convergence rate
     `‖e_k‖_A ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k * ‖e_0‖_A` for any spectral-energy Krylov-optimal
     iterate (including the degenerate `κ = 1` exact 1-step case).
   - `pcg_spectral_equiv_rate`: preconditioner spectral-equivalence monotonicity in `κ = c₂ / c₁`.
2. **Hackbusch Two-Grid & Recursive W-Cycle Multigrid Convergence**:
   - `hackbusch_twogrid_contraction`: exact operator factorization
     `S_nu (I - P A_c⁻¹ P^* A) = (S_nu A) (A⁻¹ - P A_c⁻¹ P^*)` yielding
     `‖T_TG‖ ≤ C_S * C_A / (ν + 1)` (strictly `< 1` for `ν + 1 > C_S * C_A`).
   - `hackbusch_wcycle_uniform_contraction`: for ANY `γ ≥ 2` and `ρ_TG ∈ [0, 1 / 2)`, the W-cycle
     recurrence `ρ (l + 1) ≤ ρ_TG + (1 - ρ_TG) * (ρ l) ^ γ` (`ρ 0 = 0`) satisfies the **exact
     level-independent bound** `ρ l ≤ ρ_TG / (1 - ρ_TG) < 1` for ALL `l : ℕ`!

Standard background references include [brezis2011] and [boffi2013], together with Hackbusch
(1985), Kelley (1995), and Borzì–Schulz (2012).
-/

@[expose] public section

noncomputable section

open Polynomial Polynomial.Chebyshev Set BigOperators
open scoped InnerProductSpace

namespace OptimizationDynamics.Dynamics.PCGMultigrid

section ChebyshevExtremal

/-- Trigonometric identity `(T ℝ k).eval (cos θ) = cos (k * θ)` for all `k : ℕ`, `θ : ℝ`. -/
lemma chebyshevT_eval_cos (k : ℕ) (θ : ℝ) :
    (T ℝ (k : ℤ)).eval (Real.cos θ) = Real.cos ((k : ℝ) * θ) := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [T_zero]
    | 1 => simp [T_one]
    | m + 2 =>
      have hrec : (T ℝ ((m + 2 : ℕ) : ℤ)).eval (Real.cos θ) =
          2 * Real.cos θ * (T ℝ ((m + 1 : ℕ) : ℤ)).eval (Real.cos θ) -
            (T ℝ (m : ℤ)).eval (Real.cos θ) := by
        have h := T_add_two ℝ (m : ℤ)
        have he := congrArg (Polynomial.eval (Real.cos θ)) h
        push_cast at he ⊢
        simpa only [eval_sub, eval_mul, eval_ofNat, eval_X] using he
      rw [hrec, ih (m + 1) (by omega), ih m (by omega)]
      have hadd := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) θ
      have hsub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) θ
      have h1 : ((m + 1 : ℕ) : ℝ) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : ((m + 1 : ℕ) : ℝ) * θ - θ = (m : ℝ) * θ := by push_cast; ring
      rw [h1] at hadd; rw [h2] at hsub
      linarith

/-- On `[-1, 1]`, the real Chebyshev polynomial satisfies `|(T ℝ k).eval z| ≤ 1`. -/
lemma chebyshevT_abs_le_one (k : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |(T ℝ (k : ℤ)).eval z| ≤ 1 := by
  have hcos : Real.cos (Real.arccos z) = z := by
    obtain ⟨h1, h2⟩ := abs_le.mp hz
    exact Real.cos_arccos h1 h2
  rw [← hcos, chebyshevT_eval_cos]
  exact Real.abs_cos_le_one _

/-- For `z ≥ 1`, `(T ℝ k).eval z = (w ^ k + w⁻¹ ^ k) / 2` where `w = z + √(z² - 1)`. -/
theorem chebyshevT_eq_half_pow_add_inv (k : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    let w := z + √(z ^ 2 - 1)
    (T ℝ (k : ℤ)).eval z = (w ^ k + w⁻¹ ^ k) / 2 := by
  intro w
  have hs_nn : 0 ≤ z ^ 2 - 1 := by nlinarith
  have hw_pos : 0 < w := by dsimp [w]; linarith [Real.sqrt_nonneg (z ^ 2 - 1)]
  have hw_inv : w⁻¹ = z - √(z ^ 2 - 1) := by
    have hprod : (z + √(z ^ 2 - 1)) * (z - √(z ^ 2 - 1)) = 1 := by
      have hsq : (√(z ^ 2 - 1)) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt hs_nn
      nlinarith
    exact eq_inv_of_mul_eq_one_right (by simpa [w] using hprod) |>.symm
  have hsum : w + w⁻¹ = 2 * z := by dsimp [w]; rw [hw_inv]; ring
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [T_zero]
    | 1 => simp [T_one]; linarith [hsum]
    | m + 2 =>
      have hrec : (T ℝ ((m + 2 : ℕ) : ℤ)).eval z =
          2 * z * (T ℝ ((m + 1 : ℕ) : ℤ)).eval z - (T ℝ (m : ℤ)).eval z := by
        have h := T_add_two ℝ (m : ℤ)
        have he := congrArg (Polynomial.eval z) h
        push_cast at he ⊢
        simpa only [eval_sub, eval_mul, eval_ofNat, eval_X] using he
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      rw [hrec, hm1, hm0]
      have hw_mul : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_pos.ne'
      have h2z : 2 * z = w + w⁻¹ := hsum.symm
      rw [h2z]
      calc (w + w⁻¹) * ((w ^ (m + 1) + w⁻¹ ^ (m + 1)) / 2) - (w ^ m + w⁻¹ ^ m) / 2
          = (w ^ (m + 2) + w ^ m * (w * w⁻¹) + w⁻¹ ^ m * (w * w⁻¹) + w⁻¹ ^ (m + 2) -
              w ^ m - w⁻¹ ^ m) / 2 := by ring
        _ = (w ^ (m + 2) + w⁻¹ ^ (m + 2)) / 2 := by rw [hw_mul]; ring

/-- Lower bound `(T ℝ k).eval z ≥ (1 / 2) * (z + √(z² - 1)) ^ k` for all `z ≥ 1`. -/
theorem chebyshevT_ge_half_pow (k : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (1 / 2 : ℝ) * (z + √(z ^ 2 - 1)) ^ k ≤ (T ℝ (k : ℤ)).eval z := by
  have heq := chebyshevT_eq_half_pow_add_inv k hz
  have hnn : 0 ≤ (z + √(z ^ 2 - 1))⁻¹ ^ k := by
    have hp : 0 ≤ z + √(z ^ 2 - 1) := by linarith [Real.sqrt_nonneg (z ^ 2 - 1)]
    positivity
  linarith

/-- Degree bound `(T ℝ k).natDegree ≤ k` for all `k : ℕ`. -/
lemma chebyshevT_natDegree_le (k : ℕ) : (T ℝ (k : ℤ)).natDegree ≤ k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [T_zero]
    | 1 => simp [T_one]
    | m + 2 =>
      have h := T_add_two ℝ (m : ℤ)
      have hcast : ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) := by omega
      have hcast1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by omega
      rw [← hcast, h, hcast1]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((ih m (by omega)).trans (by omega)))
      refine (natDegree_mul_le).trans ?_
      have h2X : (2 * (X : ℝ[X])).natDegree ≤ 1 := by
        refine natDegree_mul_le.trans ?_; simp
      have hm1 := ih (m + 1) (by omega)
      omega

/-- **Shifted Chebyshev extremal polynomial theorem**:
for `0 < lmin < lmax` and `κ = lmax / lmin`, there exists a polynomial `p ∈ ℝ[X]` with
`p.natDegree ≤ k`, `p.eval 0 = 1`, and
`∀ lam ∈ [lmin, lmax], |p.eval lam| ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k`. -/
@[main_result, folklore]
theorem shifted_chebyshev_bound {lmin lmax : ℝ} (hmin : 0 < lmin) (hgap : lmin < lmax) (k : ℕ) :
    let κ := lmax / lmin
    ∃ p : ℝ[X],
      p.natDegree ≤ k ∧
      p.eval 0 = 1 ∧
      ∀ lam ∈ Icc lmin lmax, |p.eval lam| ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k := by
  intro κ
  have hdiff : 0 < lmax - lmin := sub_pos.mpr hgap
  let a : ℝ := (lmax + lmin) / (lmax - lmin)
  let b : ℝ := -2 / (lmax - lmin)
  have ha_gt1 : 1 < a := by
    dsimp only [a]; rw [one_lt_div hdiff]; linarith
  let q : ℝ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
  let num : ℝ[X] := (T ℝ (k : ℤ)).comp q
  let denom : ℝ := (T ℝ (k : ℤ)).eval a
  have hκ_gt1 : 1 < κ := by dsimp [κ]; rw [one_lt_div hmin]; exact hgap
  have hsqκ_gt1 : 1 < √κ := by
    have : (1 : ℝ) ^ 2 < (√κ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg κ]
  have hw_eq : a + √(a ^ 2 - 1) = (√κ + 1) / (√κ - 1) := by
    have hsq_in : a ^ 2 - 1 = (2 * √κ / (κ - 1)) ^ 2 := by
      have hκ_eq : lmax = κ * lmin := by dsimp [κ]; field_simp [hmin.ne']
      have hsq : (√κ) ^ 2 = κ := Real.sq_sqrt (by linarith)
      rw [show a = (κ + 1) / (κ - 1) by
            dsimp only [a]; rw [hκ_eq]; field_simp [hmin.ne', (sub_pos.mpr hκ_gt1).ne']]
      field_simp [(sub_pos.mpr hκ_gt1).ne']
      nlinarith
    have hrt_nn : 0 ≤ 2 * √κ / (κ - 1) := div_nonneg (by positivity) (sub_pos.mpr hκ_gt1).le
    rw [hsq_in, Real.sqrt_sq hrt_nn]
    have hκ_eq : lmax = κ * lmin := by dsimp [κ]; field_simp [hmin.ne']
    rw [show a = (κ + 1) / (κ - 1) by
          dsimp only [a]; rw [hκ_eq]; field_simp [hmin.ne', (sub_pos.mpr hκ_gt1).ne']]
    have hsq : (√κ) ^ 2 = κ := Real.sq_sqrt (by linarith)
    field_simp [(sub_pos.mpr hκ_gt1).ne', (sub_pos.mpr hsqκ_gt1).ne']
    nlinarith
  have hdenom_lb : (1 / 2 : ℝ) * ((√κ + 1) / (√κ - 1)) ^ k ≤ denom := by
    rw [← hw_eq]; exact chebyshevT_ge_half_pow k ha_gt1.le
  have hdenom_pos : 0 < denom := by
    have : 0 < (1 / 2 : ℝ) * ((√κ + 1) / (√κ - 1)) ^ k := by
      have hp : 0 < (√κ + 1) / (√κ - 1) := div_pos (by linarith) (by linarith)
      positivity
    linarith
  let p : ℝ[X] := Polynomial.C denom⁻¹ * num
  refine ⟨p, ?_, ?_, fun lam hlam ↦ ?_⟩
  · refine natDegree_mul_le.trans ?_
    have hC : (Polynomial.C denom⁻¹).natDegree = 0 := natDegree_C _
    rw [hC, zero_add]
    refine natDegree_comp_le.trans ?_
    have hq_deg : q.natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_mul_le.trans (by simp)
    calc (T ℝ (k : ℤ)).natDegree * q.natDegree
        ≤ k * 1 := Nat.mul_le_mul (chebyshevT_natDegree_le k) hq_deg
      _ = k := mul_one k
  · dsimp only [p, num, q]
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_zero, add_zero]
    exact inv_mul_cancel₀ hdenom_pos.ne'
  · have hq_abs : |q.eval lam| ≤ 1 := by
      have hqv : q.eval lam = (lmax + lmin - 2 * lam) / (lmax - lmin) := by
        dsimp only [q, a, b]; simp only [eval_add, eval_C, eval_mul, eval_X]
        field_simp [hdiff.ne']; ring
      rw [hqv, abs_div, abs_of_pos hdiff, div_le_one hdiff, abs_le]
      constructor <;> linarith [hlam.1, hlam.2]
    have hnum_le : |num.eval lam| ≤ 1 := by
      dsimp only [num]; rw [eval_comp]
      exact chebyshevT_abs_le_one k hq_abs
    dsimp only [p]
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hdenom_pos)]
    calc denom⁻¹ * |num.eval lam|
        ≤ denom⁻¹ * 1 := mul_le_mul_of_nonneg_left hnum_le (inv_pos.mpr hdenom_pos).le
      _ = denom⁻¹ := mul_one _
      _ ≤ ((1 / 2 : ℝ) * ((√κ + 1) / (√κ - 1)) ^ k)⁻¹ := by
          have hp : 0 < (1 / 2 : ℝ) * ((√κ + 1) / (√κ - 1)) ^ k := by
            have : 0 < (√κ + 1) / (√κ - 1) := div_pos (by linarith) (by linarith)
            positivity
          exact inv_anti₀ hp hdenom_lb
      _ = 2 * ((√κ - 1) / (√κ + 1)) ^ k := by
          rw [mul_inv, inv_div, div_one, ← inv_pow, inv_div]

/-- **Sharp Conjugate Gradient / PCG Chebyshev Convergence Theorem**:
for any finite index set `ι` of eigenmodes with eigenvalues `lam i ∈ [lmin, lmax]`
(`0 < lmin ≤ lmax`, `κ = lmax / lmin`) and any Krylov-optimal iterate with energy norm
`err_k ≤ √(∑ i, (p.eval (lam i)) ^ 2 * w i)` for all `p ∈ ℝ[X]` with `p.natDegree ≤ k` and
`p.eval 0 = 1`, we have:
**`err_k ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k * √(∑ i, w i)`**! -/
@[main_result, folklore]
theorem cg_chebyshev_convergence {ι : Type*} [Fintype ι]
    {lam w : ι → ℝ} {lmin lmax : ℝ}
    (hmin : 0 < lmin) (hle : lmin ≤ lmax)
    (hspec : ∀ i, lam i ∈ Icc lmin lmax)
    (hw : ∀ i, 0 ≤ w i)
    {k : ℕ} {err_k : ℝ}
    (hopt : ∀ p : ℝ[X], p.natDegree ≤ k → p.eval 0 = 1 →
      err_k ≤ √(∑ i : ι, (p.eval (lam i)) ^ 2 * w i)) :
    let κ := lmax / lmin
    err_k ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k * √(∑ i : ι, w i) := by
  intro κ
  by_cases hgap : lmin < lmax
  · obtain ⟨p, hdeg, hp0, hbd⟩ := shifted_chebyshev_bound hmin hgap k
    let r : ℝ := 2 * ((√κ - 1) / (√κ + 1)) ^ k
    have hr_nn : 0 ≤ r := by
      have hκ_gt1 : 1 < κ := by dsimp [κ]; rw [one_lt_div hmin]; exact hgap
      have hsq : 1 < √κ := by
        have : (1 : ℝ) ^ 2 < (√κ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
        nlinarith [Real.sqrt_nonneg κ]
      exact mul_nonneg (by norm_num) (pow_nonneg (div_nonneg (by linarith) (by linarith)) k)
    calc err_k ≤ √(∑ i : ι, (p.eval (lam i)) ^ 2 * w i) := hopt p hdeg hp0
      _ ≤ √(∑ i : ι, r ^ 2 * w i) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hi : |p.eval (lam i)| ≤ r := hbd (lam i) (hspec i)
          have hsq : (p.eval (lam i)) ^ 2 ≤ r ^ 2 := by
            rw [← sq_abs (p.eval (lam i))]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
          exact mul_le_mul_of_nonneg_right hsq (hw i)
      _ = √(r ^ 2 * ∑ i : ι, w i) := by rw [Finset.mul_sum]
      _ = r * √(∑ i : ι, w i) := by
          rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_nn]
  · have heq : lmax = lmin := le_antisymm (le_of_not_gt hgap) hle
    have hκ1 : κ = 1 := by dsimp [κ]; rw [heq, div_self hmin.ne']
    rw [hκ1, Real.sqrt_one, sub_self, zero_div]
    cases k with
    | zero =>
      have h := hopt 1 (by simp) (by simp)
      simp only [eval_one, one_pow, one_mul, pow_zero, mul_one] at h ⊢
      linarith [Real.sqrt_nonneg (∑ i : ι, w i)]
    | succ m =>
      let p : ℝ[X] := 1 - Polynomial.C lmin⁻¹ * Polynomial.X
      have hp_deg : p.natDegree ≤ m + 1 := by
        refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        refine natDegree_mul_le.trans (by simp)
      have hp0 : p.eval 0 = 1 := by simp [p]
      have h := hopt p hp_deg hp0
      have hz : ∀ i, p.eval (lam i) = 0 := fun i ↦ by
        have hli : lam i = lmin := le_antisymm ((hspec i).2.trans heq.le) (hspec i).1
        simp [p, hli, inv_mul_cancel₀ hmin.ne']
      simp_rw [hz] at h
      simpa using h

/-- **PCG contraction-factor monotonicity**: if `κ₁ ≤ κ₂` (with `1 ≤ κ₁`), then
`(√κ₁ - 1) / (√κ₁ + 1) ≤ (√κ₂ - 1) / (√κ₂ + 1)`.
Consequently, any preconditioner giving spectral equivalence `c₁ P ≤ A ≤ c₂ P` yields the PCG
Chebyshev rate with `κ = c₂ / c₁`. -/
theorem pcg_factor_mono {κ₁ κ₂ : ℝ} (_h1 : 1 ≤ κ₁) (h12 : κ₁ ≤ κ₂) :
    (√κ₁ - 1) / (√κ₁ + 1) ≤ (√κ₂ - 1) / (√κ₂ + 1) := by
  have hs : √κ₁ ≤ √κ₂ := Real.sqrt_le_sqrt h12
  have hp1 : 0 < √κ₁ + 1 := by linarith [Real.sqrt_nonneg κ₁]
  have hp2 : 0 < √κ₂ + 1 := by linarith [Real.sqrt_nonneg κ₂]
  rw [div_le_div_iff₀ hp1 hp2]
  nlinarith

end ChebyshevExtremal

section HackbuschMultigrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hackbusch two-grid contraction theorem** (Hackbusch 1985, Theorem 6.1.7):
for the two-grid error propagator `T_TG = (I - P A_c⁻¹ P^* A) ∘ S_nu` factored as
`T_TG = (A⁻¹ - P A_c⁻¹ P^*) ∘ (A ∘ S_nu)`, the smoothing property
`‖A ∘ S_nu‖ ≤ C_S / (ν + 1)` and approximation property `‖A⁻¹ - P A_c⁻¹ P^*‖ ≤ C_A` imply
**`‖T_TG‖ ≤ C_S * C_A / (ν + 1)`** (strictly `< 1` for all `ν + 1 > C_S * C_A`!). -/
@[main_result, folklore]
theorem hackbusch_twogrid_contraction
    (A Ainv Snu approxErr : E →L[ℝ] E) {C_S C_A : ℝ} {ν : ℕ}
    (hinv : Ainv.comp A = ContinuousLinearMap.id ℝ E)
    (hsmooth : ‖A.comp Snu‖ ≤ C_S / ((ν : ℝ) + 1))
    (happrox : ‖Ainv - approxErr‖ ≤ C_A) :
    let T_TG : E →L[ℝ] E := (ContinuousLinearMap.id ℝ E - approxErr.comp A).comp Snu
    ‖T_TG‖ ≤ C_S * C_A / ((ν : ℝ) + 1) := by
  intro T_TG
  have hfac : T_TG = (Ainv - approxErr).comp (A.comp Snu) := by
    ext x
    simp only [T_TG, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply]
    have hAx : Ainv (A (Snu x)) = Snu x := by
      have := congrArg (fun f : E →L[ℝ] E ↦ f (Snu x)) hinv
      simpa using this
    rw [hAx]
  rw [hfac]
  calc ‖(Ainv - approxErr).comp (A.comp Snu)‖
      ≤ ‖Ainv - approxErr‖ * ‖A.comp Snu‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C_A * (C_S / ((ν : ℝ) + 1)) :=
        mul_le_mul happrox hsmooth (norm_nonneg _)
          ((norm_nonneg _).trans happrox)
    _ = C_S * C_A / ((ν : ℝ) + 1) := by ring

/-- **Hackbusch recursive W-cycle uniform contraction theorem** (Hackbusch 1985, Theorem 7.1.4):
for ANY recursion order `γ ≥ 2` and two-grid contraction factor `0 ≤ ρ_TG < 1 / 2`, every
sequence `ρ : ℕ → ℝ` with `ρ 0 = 0`, `0 ≤ ρ l`, and
`ρ (l + 1) ≤ ρ_TG + (1 - ρ_TG) * (ρ l) ^ γ` satisfies the **exact level-independent bound**
`ρ l ≤ ρ_TG / (1 - ρ_TG) < 1` for all `l : ℕ`! -/
@[main_result, folklore]
theorem hackbusch_wcycle_uniform_contraction {ρ : ℕ → ℝ} {ρ_TG : ℝ} {γ : ℕ}
    (hγ : 2 ≤ γ) (hρ_nn : 0 ≤ ρ_TG) (hρ_lt : ρ_TG < 1 / 2)
    (h0 : ρ 0 = 0)
    (hnn : ∀ l, 0 ≤ ρ l)
    (hrec : ∀ l, ρ (l + 1) ≤ ρ_TG + (1 - ρ_TG) * (ρ l) ^ γ) :
    ∀ l : ℕ, ρ l ≤ ρ_TG / (1 - ρ_TG) ∧ ρ_TG / (1 - ρ_TG) < 1 := by
  let rStar : ℝ := ρ_TG / (1 - ρ_TG)
  have h1m : 0 < 1 - ρ_TG := by linarith
  have hr_nn : 0 ≤ rStar := div_nonneg hρ_nn h1m.le
  have hr_lt1 : rStar < 1 := by dsimp [rStar]; rw [div_lt_one h1m]; linarith
  have hfix : ρ_TG + (1 - ρ_TG) * rStar ^ 2 = rStar := by
    dsimp [rStar]; field_simp [h1m.ne']; ring
  have hbound : ∀ l : ℕ, ρ l ≤ rStar := fun l ↦ by
    induction l with
    | zero => rw [h0]; exact hr_nn
    | succ m ih =>
      have hpow : (ρ m) ^ γ ≤ rStar ^ 2 := by
        calc (ρ m) ^ γ ≤ rStar ^ γ := pow_le_pow_left₀ (hnn m) ih γ
          _ ≤ rStar ^ 2 := pow_le_pow_of_le_one hr_nn hr_lt1.le hγ
      calc ρ (m + 1) ≤ ρ_TG + (1 - ρ_TG) * (ρ m) ^ γ := hrec m
        _ ≤ ρ_TG + (1 - ρ_TG) * rStar ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left hpow h1m.le]
        _ = rStar := hfix
  exact fun l ↦ ⟨hbound l, hr_lt1⟩

/-- Uniform geometric error decay after `m` W-cycle iterations at ANY grid level `l`. -/
theorem hackbusch_wcycle_error_decay {ρ : ℕ → ℝ} {ρ_TG : ℝ} {γ : ℕ}
    (hγ : 2 ≤ γ) (hρ_nn : 0 ≤ ρ_TG) (hρ_lt : ρ_TG < 1 / 2)
    (h0 : ρ 0 = 0) (hnn : ∀ l, 0 ≤ ρ l)
    (hrec : ∀ l, ρ (l + 1) ≤ ρ_TG + (1 - ρ_TG) * (ρ l) ^ γ)
    (l m : ℕ) {e₀ : ℝ} (he₀ : 0 ≤ e₀) :
    (ρ l) ^ m * e₀ ≤ (ρ_TG / (1 - ρ_TG)) ^ m * e₀ :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hnn l)
      (hackbusch_wcycle_uniform_contraction hγ hρ_nn hρ_lt h0 hnn hrec l).1 m)
    he₀

end HackbuschMultigrid

end OptimizationDynamics.Dynamics.PCGMultigrid
