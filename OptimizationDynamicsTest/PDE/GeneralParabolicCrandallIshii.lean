/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.GeneralParabolicCrandallIshii

/-!
Smoke tests for `GeneralParabolicCrandallIshii.lean` (CIL 1992, Theorems 8.2 & 8.3):
1. **`parabolic_crandall_ishii_general`** on a **bounded, genuinely non-semiconvex AND
   non-`C¹`** space-time pair `(max (-1) (-|t| - |x₀|), min 1 (|s| + |y₀|))` on `ℝ × ℝ¹`.
2. **`parabolic_comparison_no_hCI_usc`** on the **1D heat equation** `u_t - c * Δu = 0`
   (`c ≥ 0`, **no strict properness `γ > 0`, no `hCI`, no `C^{1,1}`!**) comparing any bounded
   u.s.c. subsolution and bounded l.s.c. supersolution on `[0, T] × [a, b]`!
-/

open OptimizationDynamics.PDE.Viscosity Set

/-- **Parabolic Crandall–Ishii Theorem 8.3** on a bounded, non-semiconvex, non-`C¹` pair! -/
example :
    let u : ℝ → (Fin 1 → ℝ) → ℝ := fun t x ↦ max (-1) (-|t| - |x 0|)
    let v : ℝ → (Fin 1 → ℝ) → ℝ := fun s y ↦ min 1 (|s| + |y 0|)
    ∃ (X Y : Matrix (Fin 1) (Fin 1) ℝ),
      memParaSuperjet2Closure u 0 0 0 0 X ∧
      memParaSubjet2Closure v 0 0 0 0 Y ∧
      (Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-((3 : ℝ) • 1))
          (-((3 : ℝ) • 1)) ((3 : ℝ) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (X + (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
      ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Y).PosSemidef ∧
      (Y - X).PosSemidef := by
  intro u v
  have hu_bd : ∀ t (x : Fin 1 → ℝ), |u t x| ≤ 1 := fun t x ↦ by
    dsimp [u]; rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (by linarith [abs_nonneg t, abs_nonneg (x 0)])
  have hv_bd : ∀ s (y : Fin 1 → ℝ), |v s y| ≤ 1 := fun s y ↦ by
    dsimp [v]; rw [abs_le]; constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans
        (le_min (by norm_num) (add_nonneg (abs_nonneg s) (abs_nonneg (y 0))))
    · exact min_le_left _ _
  have hu_c : Continuous fun z : ℝ × (Fin 1 → ℝ) ↦ u z.1 z.2 :=
    continuous_const.max
      ((continuous_abs.comp continuous_fst).neg.sub
        (continuous_abs.comp ((continuous_apply 0).comp continuous_snd)))
  have hv_c : Continuous fun z : ℝ × (Fin 1 → ℝ) ↦ v z.1 z.2 :=
    continuous_const.min
      ((continuous_abs.comp continuous_fst).add
        (continuous_abs.comp ((continuous_apply 0).comp continuous_snd)))
  have hmax : ∀ t s (x y : Fin 1 → ℝ),
      u t x - v s y - (1 / 2 : ℝ) * ((t - s) ^ 2 + euclSq (x - y)) ≤
      u 0 0 - v 0 0 - (1 / 2 : ℝ) * ((0 - 0) ^ 2 + euclSq ((0 : Fin 1 → ℝ) - 0)) := by
    intro t s x y
    have h1 : u t x ≤ 0 := max_le (by norm_num) (by linarith [abs_nonneg t, abs_nonneg (x 0)])
    have h2 : 0 ≤ v s y := le_min (by norm_num) (add_nonneg (abs_nonneg s) (abs_nonneg (y 0)))
    have h0 : u 0 0 = 0 := by simp [u]
    have h0' : v 0 0 = 0 := by simp [v]
    have he0 : euclSq (0 : Fin 1 → ℝ) = 0 := by simp [euclSq]
    simp only [h0, h0', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      he0, add_zero, mul_zero]
    linarith [sq_nonneg (t - s), euclSq_nonneg (x - y)]
  obtain ⟨X, Y, h1, h2, h3, h4, h5, h6⟩ :=
    parabolic_crandall_ishii_general (M := 1) (α := 1) (δ := 1)
      zero_le_one one_pos one_pos hu_bd hv_bd hu_c.upperSemicontinuous hv_c.lowerSemicontinuous hmax
  norm_num at h1 h2 h3 h4 h5 h6
  exact ⟨X, Y, h1, h2, by convert h3, by convert h4, by convert h5, h6⟩

/-- **Unconditional Heat-Equation Comparison Principle (`u_t - c Δu = 0`, `c ≥ 0`):**
zero `hCI`, zero `C^{1,1}`, zero strict properness `γ > 0`! -/
example {n : ℕ} {c T M : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hM : 0 ≤ M)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v t x| ≤ M)
    (hu_usc : UpperSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2)
    (hv_lsc : LowerSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ v z.1 z.2)
    (hinit : ∀ x ∈ K, u 0 x ≤ v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hsub : IsParaVisc2Subsolution (fun _ _ _ _ X ↦ -c * Matrix.trace X) T (K \ Γ) u)
    (hsup : IsParaVisc2Supersolution (fun _ _ _ _ X ↦ -c * Matrix.trace X) T (K \ Γ) v) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ v t x := by
  refine parabolic_comparison_no_hCI_usc (ω := fun _ ↦ 0)
    (fun _ _ r₁ r₂ _ _ _ ↦ le_rfl)
    (by simp only [Matrix.trace, Matrix.diag]; fun_prop)
    continuousAt_const rfl ?_ hT hK hopen hM hu_bd hv_bd hu_usc hv_lsc hinit hbdy hsub hsup
  intro α _ _ _ _ _ X Y _ hblk
  have htr : Matrix.trace X ≤ Matrix.trace Y := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let s : Fin n ⊕ Fin n → ℝ := Sum.elim (Pi.single i 1) (Pi.single i 1)
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 s
    have hbeval : ∀ (P Q R S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
        dotProduct (Sum.elim a b) ((Matrix.fromBlocks P Q R S).mulVec (Sum.elim a b)) =
        dotProduct a (P.mulVec a) + dotProduct a (Q.mulVec b) +
          dotProduct b (R.mulVec a) + dotProduct b (S.mulVec b) := fun P Q R S a b ↦ by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        mul_add, Finset.sum_add_distrib]; ring
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hbeval, hbeval] at h
    simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul] at h
    have hXi : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ X.mulVec (Pi.single i 1) = X i i := by
      simp [Matrix.mulVec_single]
    have hYi : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Y.mulVec (Pi.single i 1) = Y i i := by
      simp [Matrix.mulVec_single]
    rw [hXi, hYi] at h
    simp only [Matrix.diag]; linarith
  nlinarith
