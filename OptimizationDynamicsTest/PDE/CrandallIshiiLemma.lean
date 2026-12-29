/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.CrandallIshiiLemma

/-!
Smoke tests for the Crandall–Ishii lemma, sup-convolution, and Jensen's lemma:
1. **Exact sup-convolution** of the constant function `u ≡ c` equals `c`.
2. **Exact diagonal Crandall–Ishii jet extraction** on `u(x) = -x²/2, v(x) = x²/2` at `x₀ = 0`.
-/

open OptimizationDynamics.PDE.Viscosity

/-- **Sup-convolution of a constant is itself.** -/
example (c ε : ℝ) (hε : 0 < ε) (x : Fin 1 → ℝ) :
    supConv ε (fun _ : Fin 1 → ℝ ↦ c) x = c := by
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨y, rfl⟩
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * ε)) (euclSq_nonneg (x - y))])
  · exact le_supConv hε (M := c) (fun _ ↦ le_rfl) x

/-- **Diagonal Crandall–Ishii jet extraction** on `u(x) = -½ x₀², v(x) = ½ x₀²` at `x₀ = 0`. -/
example :
    ∃ (p : Fin 1 → ℝ) (X Y : Matrix (Fin 1) (Fin 1) ℝ),
      memSuperjet2Closure (fun x : Fin 1 → ℝ ↦ -euclSq x / 2) 0 p X ∧
      memSubjet2Closure (fun x : Fin 1 → ℝ ↦ euclSq x / 2) 0 p Y ∧
      (Y - X).PosSemidef := by
  have heucl_d : ∀ a : Fin 1 → ℝ,
      HasFDerivAt (euclSq : (Fin 1 → ℝ) → ℝ) (dotCLM ((2 : ℝ) • a)) a := fun a ↦ by
    have hp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt (x := a)
    have hmul := hp.mul hp
    have hf : (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) *
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))) = euclSq := by
      funext x; simp [euclSq, dotProduct]
    have hd : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) a) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) a) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) =
        dotCLM ((2 : ℝ) • a) := by
      ext h
      simp only [dotCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, ContinuousLinearMap.proj_apply]
      ring
    exact hf ▸ hd ▸ hmul
  exact crandall_ishii_diagonal_c11
    (gu := fun x ↦ -x) (gv := id) (Ku := 1) (Kv := 1)
    (fun x ↦ by
      have h := ((heucl_d x).neg).const_mul (1 / 2 : ℝ)
      have hf : (fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (-euclSq) y) = fun z ↦ -euclSq z / 2 := by
        funext z; change (1 / 2 : ℝ) * -euclSq z = -euclSq z / 2; ring
      have hd : (1 / 2 : ℝ) • -dotCLM ((2 : ℝ) • x) = dotCLM (-x) := by
        ext v; simp [dotCLM, dotProduct]; ring
      exact hf ▸ hd ▸ h)
    (fun y ↦ by
      have h := (heucl_d y).const_mul (1 / 2 : ℝ)
      have hf : (fun z : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * euclSq z) = fun z ↦ euclSq z / 2 := by
        funext z; ring
      have hd : (1 / 2 : ℝ) • dotCLM ((2 : ℝ) • y) = dotCLM (id y) := by
        ext v; simp [dotCLM, dotProduct]; ring
      exact hf ▸ hd ▸ h)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_neg_neg])
    LipschitzWith.id
    (Filter.Eventually.of_forall fun x ↦ by
      have := euclSq_nonneg x
      simp only [euclSq, zero_dotProduct, neg_zero, zero_div, sub_self] at this ⊢
      linarith)
