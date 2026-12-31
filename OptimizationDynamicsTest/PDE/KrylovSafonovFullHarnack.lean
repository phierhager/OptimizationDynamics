/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.KrylovSafonovFullHarnack

/-!
Smoke tests for `KrylovSafonovFullHarnack.lean`:
1. **`krylov_safonov_liouville_c2` & `krylov_safonov_liouville_bddBelow_c2`** instantiated on
   any bounded entire solution of `tr(A D²u) = 0` (`n ≥ 1`, `A = I_n`, `β = 0`).
2. **Sharpness counterexample** `u(x) = x₀² - x₁²` on `ℝ²`: solves `Δu = 0` identically, is NOT
   constant (`u(1, 0) = 1 ≠ 0 = u(0, 0)`), and satisfies quadratic growth `R²` (`β = 2 ≥ α`).
3. **`krylov_safonov_full_harnack_c2` & `krylov_safonov_pointwise_holder_c2`** instantiated on
   the constant harmonic function `u(x) = a` (`n ≥ 1`, `A = I_n`, `f = 0`).
-/

open OptimizationDynamics.PDE.Viscosity Set MeasureTheory
open scoped ENNReal

/-- Bounded entire harmonic functions are constant by `krylov_safonov_liouville_c2` (`β = 0`). -/
example {n : ℕ} (hn : 0 < n) {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcont : Continuous u) (hgrad : ∀ x, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : Continuous g) (hH_symm : ∀ x, (H x).IsSymm)
    (hg_diff : ∀ x, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hu_meas : Measurable u) (hbdd : ∀ x, |u x| ≤ M)
    (hharm : ∀ x, Matrix.trace (H x) = 0) :
    ∀ x y : Fin n → ℝ, u x = u y := by
  have hI : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  have hI' : ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  exact krylov_safonov_liouville_c2 hn one_pos le_rfl (C_u := 2 * M) (by linarith)
    (ksFullHolderAlpha_pos n 1 1) (A := fun _ ↦ 1) hcont hgrad hg_cont hH_symm hg_diff
    (fun _ ↦ hI) (fun _ ↦ hI') hu_meas (fun x ↦ by simpa using hharm x)
    (fun R hR ↦ by
      have h1 : sSup (u '' euclBall 0 R) ≤ M :=
        csSup_le ⟨u 0, 0, mem_euclBall_self (by linarith), rfl⟩ fun _ ⟨x, _, hx⟩ ↦
          hx ▸ (abs_le.mp (hbdd x)).2
      have h2 : -M ≤ sInf (u '' euclBall 0 R) :=
        le_csInf ⟨u 0, 0, mem_euclBall_self (by linarith), rfl⟩ fun _ ⟨x, _, hx⟩ ↦
          hx ▸ (abs_le.mp (hbdd x)).1
      simp only [Real.rpow_zero, mul_one]; linarith)

/-- Sharpness witness for Liouville: `u(x) = x₀² - x₁²` solves `Δu = 0` on `ℝ²`, nonconstant. -/
example :
    let u : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 - x 1 ^ 2
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -2]
    Matrix.trace H = 0 ∧ u ![1, 0] ≠ u 0 := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · norm_num

/-- Direct instantiation of `krylov_safonov_full_harnack_c2` on constant `u(x) = a ≥ 0`. -/
example {n : ℕ} (hn : 0 < n) (z₀ : Fin n → ℝ) {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
      a ≤ ksHarnackConst n 1 1 *
        (a + R *
          (∫⁻ _ in euclBall z₀ R, ENNReal.ofReal (|(0 : ℝ)| ^ n)).toReal ^ (1 / (n : ℝ))) := by
  have hI : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  have hI' : ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  exact krylov_safonov_full_harnack_c2 hn one_pos le_rfl hR
    (u := fun _ ↦ a) (g := fun _ ↦ 0) (H := fun _ ↦ 0) (A := fun _ ↦ 1) (f := fun _ ↦ 0)
    continuousOn_const
    (fun x _ ↦ (hasFDerivAt_const a x).congr_fderiv (by ext v; simp [dotCLM]))
    continuousOn_const (fun _ _ ↦ Matrix.isSymm_zero)
    (fun x _ ↦ (hasFDerivAt_const (0 : Fin n → ℝ) x).congr_fderiv (by ext v i; simp))
    (fun _ _ ↦ hI) (fun _ _ ↦ hI') (fun _ _ ↦ ha) measurable_const
    (fun _ _ ↦ by simp) (by simp [zero_pow hn.ne'])

/-- Constant functions satisfy `IsPucciViscSol lam Lam Ω (fun _ ↦ a) (fun _ ↦ 0)`. -/
private lemma const_isPucciViscSol_fh {n : ℕ} {lam Lam a : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) :
    IsPucciViscSol lam Lam Ω (fun _ ↦ a) (fun _ ↦ 0) := by
  have hmk : ∀ c : ℝ, IsPucciViscSuper lam Lam Ω (fun _ ↦ c) (fun _ ↦ 0) := fun c ↦
    isPucciViscSuper_of_c2 hlam (Lam := Lam) (A := fun _ ↦ lam • 1)
      (u := fun _ ↦ c) (f := fun _ ↦ 0) (g := fun _ ↦ 0) (H := fun _ ↦ 0) hΩ
      (fun x _ ↦ (hasFDerivAt_const c x).congr_fderiv (by ext v; simp [dotCLM]))
      (fun _ _ ↦ Matrix.isSymm_zero)
      (fun x _ ↦ (hasFDerivAt_const (0 : Fin n → ℝ) x).congr_fderiv (by ext v i; simp))
      (fun _ _ ↦ by simp [Matrix.PosSemidef])
      (fun _ _ ↦ by
        have heq : Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - lam • 1 = (Lam - lam) • 1 := by
          ext i j; simp [Matrix.one_apply]; split_ifs <;> ring
        rw [heq]
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          exact Matrix.isSymm_one.smul _, fun v ↦ by
          rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
            smul_eq_mul]
          exact mul_nonneg (sub_nonneg.mpr hll) (euclSq_nonneg v)⟩)
      (fun _ _ ↦ by simp)
  exact ⟨continuousOn_const, hmk a, by simpa [Pi.neg_def] using (hmk (-a)).neg_sub hll⟩

/-- Smoke test: `krylov_safonov_full_harnack_visc` on constant `u(x) = a ≥ 0`. -/
example {n : ℕ} (hn : 0 < n) (z₀ : Fin n → ℝ) {lam Lam R a : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R) (ha : 0 ≤ a) :
    ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
      a ≤ ksHarnackConst n lam Lam *
        (a + R *
          (∫⁻ _ in euclBall z₀ R, ENNReal.ofReal (|(0 : ℝ)| ^ n)).toReal ^ (1 / (n : ℝ))) :=
  krylov_safonov_full_harnack_visc hn hlam hll hR continuousOn_const continuousOn_const
    (const_isPucciViscSol_fh hlam hll (isOpen_euclBall z₀ R)) (fun _ _ ↦ ha) measurable_const

/-- Smoke test: bounded-below viscosity Liouville (`krylov_safonov_liouville_bddBelow_visc`). -/
example {n : ℕ} (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam)
    {u : (Fin n → ℝ) → ℝ} (hcont : Continuous u)
    (hsol : IsPucciViscSol lam Lam univ u (fun _ ↦ 0))
    (hu_meas : Measurable u) (hbdd : BddBelow (Set.range u)) :
    ∀ x y : Fin n → ℝ, u x = u y :=
  krylov_safonov_liouville_bddBelow_visc hn hlam hll hcont hsol hu_meas hbdd

/-- Smoke test: sub-`C^{0,α}` viscosity Liouville (`krylov_safonov_liouville_visc`). -/
example {n : ℕ} (hn : 0 < n) {lam Lam M : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam) (hM : 0 ≤ M)
    {u : (Fin n → ℝ) → ℝ} (hcont : Continuous u)
    (hsol : IsPucciViscSol lam Lam univ u (fun _ ↦ 0))
    (hu_meas : Measurable u) (hbdd : ∀ x, |u x| ≤ M) :
    ∀ x y : Fin n → ℝ, u x = u y :=
  krylov_safonov_liouville_visc hn hlam hll (C_u := 2 * M) (by linarith)
    (ksFullHolderAlpha_pos n lam Lam) hcont hsol hu_meas
    (fun R hR ↦ by
      have h1 : sSup (u '' euclBall 0 R) ≤ M :=
        csSup_le ⟨u 0, 0, mem_euclBall_self (by linarith), rfl⟩ fun _ ⟨x, _, hx⟩ ↦
          hx ▸ (abs_le.mp (hbdd x)).2
      have h2 : -M ≤ sInf (u '' euclBall 0 R) :=
        le_csInf ⟨u 0, 0, mem_euclBall_self (by linarith), rfl⟩ fun _ ⟨x, _, hx⟩ ↦
          hx ▸ (abs_le.mp (hbdd x)).1
      simp only [Real.rpow_zero, mul_one]; linarith)

