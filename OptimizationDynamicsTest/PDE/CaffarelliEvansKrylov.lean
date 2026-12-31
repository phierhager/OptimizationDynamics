/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.CaffarelliEvansKrylov

/-!
# Tests for Evans–Krylov / Caffarelli–Cabré Interior `C^{2,α}` Regularity

1. **Non-smooth 2D convex Bellman operator**
   `F_bell(M) = max (M 0 0 + 2 * M 1 1) (2 * M 0 0 + M 1 1)` on `2 × 2` symmetric matrices:
   - proves `IsUniformlyEllipticConvex F_bell 1 2`,
   - proves `HasEllipticSubgradient F_bell DF_bell 1 2`,
   - verifies `1 • 1 ⪯ DF_bell M ⪯ 2 • 1` via `elliptic_subgradient_bounds`,
   - verifies `F_bell (diag(1, -2)) = 0` (non-harmonic, genuinely nonlinear!).
2. **Caffarelli–Cabré Lemma 6.2** instantiated for `n = 2, lam = 1, Lam = 2`.
3. **End-to-end `evans_krylov_c2alpha` test** on the non-constant cubic harmonic polynomial
   `u(x₀, x₁) = x₀³ - 3 x₀ x₁²` (`H(x) = [[6 x₀, -6 x₁], [-6 x₁, -6 x₀]]`) solving
   `F_max(D²u) = max (tr D²u) (2 tr D²u) = 0` on `euclBall 0 1 ⊆ ℝ²`.
-/

@[expose] public section

namespace OptimizationDynamicsTest.PDE.EvansKrylov

open Set Filter Topology Finset
open scoped BigOperators Matrix
open OptimizationDynamics.PDE.Viscosity
open OptimizationDynamics.PDE.Viscosity.EvansKrylov

/-- Genuinely nonlinear, non-smooth 2D convex Bellman operator:
`F_bell(M) = max (M 0 0 + 2 * M 1 1) (2 * M 0 0 + M 1 1)`. -/
def F_bell (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (M 0 0 + 2 * M 1 1) (2 * M 0 0 + M 1 1)

/-- Supporting-plane subgradient matrix for `F_bell`. -/
noncomputable def DF_bell (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if M 0 0 ≤ M 1 1 then Matrix.diagonal ![1, 2] else Matrix.diagonal ![2, 1]

theorem F_bell_isUniformlyEllipticConvex : IsUniformlyEllipticConvex F_bell 1 2 where
  hlam := by norm_num
  hll := by norm_num
  elliptic := fun A N _ hN ↦ by
    have h0 : 0 ≤ N 0 0 := by
      have := hN.dotProduct_mulVec_nonneg ![1, 0]
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
    have h1 : 0 ≤ N 1 1 := by
      have := hN.dotProduct_mulVec_nonneg ![0, 1]
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
    have htr : Matrix.trace N = N 0 0 + N 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    dsimp only [F_bell, Matrix.add_apply]; rw [htr]
    constructor
    · rcases le_total (A 0 0 + 2 * A 1 1) (2 * A 0 0 + A 1 1) with hle | hge
      · rw [max_eq_right hle]
        exact (by linarith : 1 * (N 0 0 + N 1 1) ≤ (2 * (A 0 0 + N 0 0) + (A 1 1 + N 1 1)) -
          (2 * A 0 0 + A 1 1)).trans (sub_le_sub_right (le_max_right _ _) _)
      · rw [max_eq_left hge]
        exact (by linarith : 1 * (N 0 0 + N 1 1) ≤ ((A 0 0 + N 0 0) + 2 * (A 1 1 + N 1 1)) -
          (A 0 0 + 2 * A 1 1)).trans (sub_le_sub_right (le_max_left _ _) _)
    · have ha : (A 0 0 + N 0 0) + 2 * (A 1 1 + N 1 1) ≤
          max (A 0 0 + 2 * A 1 1) (2 * A 0 0 + A 1 1) + 2 * (N 0 0 + N 1 1) := by
        linarith [le_max_left (A 0 0 + 2 * A 1 1) (2 * A 0 0 + A 1 1)]
      have hb : 2 * (A 0 0 + N 0 0) + (A 1 1 + N 1 1) ≤
          max (A 0 0 + 2 * A 1 1) (2 * A 0 0 + A 1 1) + 2 * (N 0 0 + N 1 1) := by
        linarith [le_max_right (A 0 0 + 2 * A 1 1) (2 * A 0 0 + A 1 1)]
      linarith [max_le ha hb]
  convex := fun A B t _ _ ht0 ht1 ↦ by
    dsimp only [F_bell, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (A 0 0 + 2 * A 1 1) (2 * A 0 0 + A 1 1))
      (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (B 0 0 + 2 * B 1 1) (2 * B 0 0 + B 1 1)) ht0
    have h3 := mul_le_mul_of_nonneg_left (le_max_right (A 0 0 + 2 * A 1 1) (2 * A 0 0 + A 1 1))
      (sub_nonneg.mpr ht1)
    have h4 := mul_le_mul_of_nonneg_left (le_max_right (B 0 0 + 2 * B 1 1) (2 * B 0 0 + B 1 1)) ht0
    exact max_le (by linarith) (by linarith)

theorem DF_bell_hasEllipticSubgradient : HasEllipticSubgradient F_bell DF_bell 1 2 where
  symm := fun A _ ↦ by
    dsimp only [DF_bell]; split_ifs <;> exact Matrix.isSymm_diagonal _
  support := fun A B _ _ ↦ by
    dsimp only [F_bell, DF_bell]
    split_ifs with hle
    · have htr : Matrix.trace (Matrix.diagonal ![1, 2] * (B - A)) =
          (B 0 0 + 2 * B 1 1) - (A 0 0 + 2 * A 1 1) := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]; ring
      rw [htr, max_eq_left (by linarith : 2 * A 0 0 + A 1 1 ≤ A 0 0 + 2 * A 1 1)]
      linarith [le_max_left (B 0 0 + 2 * B 1 1) (2 * B 0 0 + B 1 1)]
    · have htr : Matrix.trace (Matrix.diagonal ![2, 1] * (B - A)) =
          (2 * B 0 0 + B 1 1) - (2 * A 0 0 + A 1 1) := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]; ring
      rw [htr, max_eq_right (by linarith : A 0 0 + 2 * A 1 1 ≤ 2 * A 0 0 + A 1 1)]
      linarith [le_max_right (B 0 0 + 2 * B 1 1) (2 * B 0 0 + B 1 1)]

/-- `F_bell` is genuinely nonlinear (not trace): `F_bell (diag(1, -2)) = 0` while `trace = -1`. -/
theorem F_bell_nonharmonic_zero :
    F_bell (Matrix.diagonal ![1, -2]) = 0 ∧ Matrix.trace (Matrix.diagonal ![1, -2]) = -1 := by
  constructor
  · simp [F_bell]; norm_num
  · simp [Matrix.trace, Fin.sum_univ_two]

/-- Automatic uniform ellipticity of `DF_bell M` for every symmetric `2 × 2` matrix `M`. -/
theorem DF_bell_uniformly_elliptic {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    (DF_bell M - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - DF_bell M).PosSemidef :=
  elliptic_subgradient_bounds F_bell_isUniformlyEllipticConvex DF_bell_hasEllipticSubgradient hM

/-- Non-smooth convex trace operator `F_max(M) = max (trace M) (2 * trace M)`. -/
def F_max (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := max (Matrix.trace M) (2 * Matrix.trace M)

noncomputable def DF_max (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if 0 ≤ Matrix.trace M then (2 : ℝ) • 1 else (1 : ℝ) • 1

theorem F_max_isUniformlyEllipticConvex : IsUniformlyEllipticConvex F_max 1 2 where
  hlam := by norm_num
  hll := by norm_num
  elliptic := fun A N _ hN ↦ by
    have htr_nn : 0 ≤ Matrix.trace N := by
      have h0 : 0 ≤ N 0 0 := by
        have := hN.dotProduct_mulVec_nonneg ![1, 0]
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
      have h1 : 0 ≤ N 1 1 := by
        have := hN.dotProduct_mulVec_nonneg ![0, 1]
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; linarith
    dsimp only [F_max]; rw [Matrix.trace_add]
    by_cases hA : 0 ≤ Matrix.trace A
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
    · push Not at hA
      rw [max_eq_left (by linarith : 2 * Matrix.trace A ≤ Matrix.trace A)]
      constructor
      · linarith [le_max_left (Matrix.trace A + Matrix.trace N)
          (2 * (Matrix.trace A + Matrix.trace N))]
      · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  convex := fun A B t _ _ ht0 ht1 ↦ by
    dsimp only [F_max]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (Matrix.trace A) (2 * Matrix.trace A))
      (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (Matrix.trace B) (2 * Matrix.trace B)) ht0
    have h3 := mul_le_mul_of_nonneg_left (le_max_right (Matrix.trace A) (2 * Matrix.trace A))
      (sub_nonneg.mpr ht1)
    have h4 := mul_le_mul_of_nonneg_left (le_max_right (Matrix.trace B) (2 * Matrix.trace B)) ht0
    exact max_le (by linarith) (by linarith)

theorem DF_max_hasEllipticSubgradient : HasEllipticSubgradient F_max DF_max 1 2 where
  symm := fun _ _ ↦ by dsimp only [DF_max]; split_ifs <;> exact Matrix.isSymm_one.smul _
  support := fun A B _ _ ↦ by
    dsimp only [F_max, DF_max]; split_ifs with hA
    · simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
      rw [max_eq_right (by linarith : Matrix.trace A ≤ 2 * Matrix.trace A)]
      linarith [le_max_right (Matrix.trace B) (2 * Matrix.trace B)]
    · push Not at hA
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
      rw [max_eq_left (by linarith : 2 * Matrix.trace A ≤ Matrix.trace A)]
      linarith [le_max_left (Matrix.trace B) (2 * Matrix.trace B)]

/-- **End-to-End 2D Evans–Krylov Test:** on the non-constant cubic harmonic polynomial
`u(x₀, x₁) = x₀³ - 3 x₀ x₁²`, its Hessian `H(x) = [[6 x₀, -6 x₁], [-6 x₁, -6 x₀]]` solves
`F_max (H x) = 0` on `euclBall 0 1 ⊆ ℝ²`, and `caffarelli_cabre_lemma_6_2` +
`evans_krylov_c2alpha` yield explicit `α ∈ (0, 1)` and `C > 0` with full directional-Hessian
`C^{0,α}` oscillation decay on `euclBall 0 r` for all `r ∈ (0, 1]`. -/
theorem cubic_harmonic_evans_krylov :
    let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ Matrix.of ![![6 * x 0, -6 * x 1], ![-6 * x 1, -6 * x 0]]
    ∃ (N : ℕ) (dirs : Fin N → (Fin 2 → ℝ)) (α C : ℝ),
      0 < N ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ r ∈ Ioc (0 : ℝ) 1,
        (∑ k : Fin N,
          (sSup ((fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) '' euclBall 0 r) -
           sInf ((fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) '' euclBall 0 r))) ≤
        C * 12 * r ^ α := by
  intro H
  obtain ⟨N, dirs, c₁, c₂, hc₁, hc₁₂, hunit, hstd, _, hdecomp⟩ :=
    caffarelli_cabre_lemma_6_2 (n := 2) (by norm_num) (lam := 1) (Lam := 2)
      (by norm_num) (by norm_num)
  have hN : 0 < N := by
    obtain ⟨k, _⟩ := hstd 0; exact Nat.pos_of_ne_zero fun h0 ↦ absurd k.2 (by simp [h0])
  let g_k : Fin N → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun k _ ↦
    ![6 * (dirs k 0 ^ 2 - dirs k 1 ^ 2), -12 * dirs k 0 * dirs k 1]
  have huk_eq : ∀ k x, star (dirs k) ⬝ᵥ (H x).mulVec (dirs k) =
      g_k k 0 0 * x 0 + g_k k 0 1 * x 1 := fun k x ↦ by
    simp [H, g_k, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have huk_bdd : ∀ k, ∀ x ∈ euclBall (0 : Fin 2 → ℝ) 1,
      |star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)| ≤ 12 := fun k x hx ↦ by
    have hsq : x 0 ^ 2 + x 1 ^ 2 < 1 := by
      have h1 : euclNorm (x - 0) < 1 := hx
      rw [sub_zero] at h1
      have h2 := pow_lt_pow_left₀ h1 (euclNorm_nonneg x) (by norm_num : 2 ≠ 0)
      rw [euclNorm_sq] at h2
      simpa [euclSq, dotProduct, Fin.sum_univ_two, sq] using h2
    have hx0 : |x 0| ≤ 1 := by nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
    have hx1 : |x 1| ≤ 1 := by nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
    have hdk : dirs k 0 ^ 2 + dirs k 1 ^ 2 = 1 := by
      simpa [euclSq, dotProduct, Fin.sum_univ_two, sq] using hunit k
    have hd0 : |dirs k 0| ≤ 1 := by nlinarith [sq_abs (dirs k 0), sq_nonneg (dirs k 1)]
    have hd1 : |dirs k 1| ≤ 1 := by nlinarith [sq_abs (dirs k 1), sq_nonneg (dirs k 0)]
    rw [huk_eq k x]
    have hg0 : |g_k k 0 0| ≤ 6 := by
      dsimp [g_k]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 : |dirs k 0 ^ 2 - dirs k 1 ^ 2| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (dirs k 0)], by nlinarith [sq_nonneg (dirs k 1)]⟩
      linarith only [h1]
    have hg1 : |g_k k 0 1| ≤ 6 := by
      dsimp [g_k]
      rw [show -12 * dirs k 0 * dirs k 1 = (-12) * (dirs k 0 * dirs k 1) by ring,
        abs_mul, abs_of_neg (by norm_num : (-12 : ℝ) < 0)]
      have hprod : 2 * |dirs k 0 * dirs k 1| ≤ 1 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|dirs k 0| - |dirs k 1|), sq_abs (dirs k 0),
          sq_abs (dirs k 1)]
      linarith
    have ht1 := abs_add_le (g_k k 0 0 * x 0) (g_k k 0 1 * x 1)
    rw [abs_mul, abs_mul] at ht1
    nlinarith [abs_nonneg (g_k k 0 0), abs_nonneg (g_k k 0 1), abs_nonneg (x 0), abs_nonneg (x 1)]
  obtain ⟨α, C, hα0, hα1, hC0, hosc⟩ :=
    evans_krylov_c2alpha (n := 2) (by norm_num) (lam := 1) (Lam := 2) (R := 1)
      (by norm_num) (by norm_num) zero_lt_one
      F_max_isUniformlyEllipticConvex DF_max_hasEllipticSubgradient
      hN hc₁ hc₁₂ hdecomp
      (z₀ := 0) (H := H) (g_k := g_k) (H_k := fun _ _ ↦ 0)
      (fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [H])
      (fun x _ ↦ by simp [F_max, H, Matrix.trace, Fin.sum_univ_two])
      (fun k ↦ by
        rw [show (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) =
            fun x ↦ g_k k 0 0 * x 0 + g_k k 0 1 * x 1 from funext (huk_eq k)]
        exact ((continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))).continuousOn)
      (fun k ↦ by
        rw [show (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) =
            fun x ↦ g_k k 0 0 * x 0 + g_k k 0 1 * x 1 from funext (huk_eq k)]
        exact ((continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))).measurable)
      (fun k x _ ↦ by
        have hlin : (fun y ↦ star (dirs k) ⬝ᵥ (H y).mulVec (dirs k)) =
            fun y ↦ dotCLM (g_k k 0) y := funext fun y ↦ by
          rw [huk_eq k y]; simp [dotCLM, dotProduct, Fin.sum_univ_two]
        rw [hlin]; exact (dotCLM (g_k k 0)).hasFDerivAt)
      (fun _ ↦ continuousOn_const)
      (fun _ _ _ ↦ Matrix.isSymm_zero)
      (fun k x _ ↦ by
        simpa using hasFDerivAt_const (𝕜 := ℝ) (g_k k 0) x)
      (fun _ _ _ ↦ by simp)
      (M_H := 12) (by norm_num) huk_bdd
  exact ⟨N, dirs, α, C, hN, hα0, hα1, hC0, fun r hr ↦ by simpa [div_one] using hosc r hr⟩

/-- **End-to-End Pairwise Entrywise Hessian `C^{2,α}` Test** on `u(x₀, x₁) = x₀³ - 3 x₀ x₁²`
over `euclBall 0 (1 / 2) ⊆ ℝ²`. -/
theorem cubic_harmonic_evans_krylov_pairwise :
    let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ !![6 * x 0, -6 * x 1; -6 * x 1, -6 * x 0]
    ∃ (α C : ℝ), 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ x ∈ euclBall 0 (1 / 2), ∀ y ∈ euclBall 0 (1 / 2), ∀ i j : Fin 2,
        |H x i j - H y i j| ≤ C * 12 * (euclNorm (x - y)) ^ α := by
  intro H
  obtain ⟨N, dirs, c₁, c₂, hc₁, hc₁₂, hunit, hstd, hdiag, hdecomp⟩ :=
    caffarelli_cabre_lemma_6_2 (n := 2) (by norm_num) (lam := 1) (Lam := 2)
      (by norm_num) (by norm_num)
  have hN : 0 < N := by
    obtain ⟨k, _⟩ := hstd 0; exact Nat.pos_of_ne_zero fun h0 ↦ absurd k.2 (by simp [h0])
  let g_k : Fin N → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun k _ ↦
    ![6 * (dirs k 0 ^ 2 - dirs k 1 ^ 2), -12 * dirs k 0 * dirs k 1]
  have huk_eq : ∀ (k : Fin N) (x : Fin 2 → ℝ),
      star (dirs k) ⬝ᵥ (H x).mulVec (dirs k) = g_k k 0 0 * x 0 + g_k k 0 1 * x 1 := fun k x ↦ by
    simp [H, g_k, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have huk_bdd : ∀ (k : Fin N), ∀ x ∈ euclBall (0 : Fin 2 → ℝ) 1,
      |star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)| ≤ 12 := fun k x hx ↦ by
    have hsq : x 0 ^ 2 + x 1 ^ 2 < 1 := by
      have h1 : euclNorm x < 1 := by
        have hx' : euclNorm (x - 0) < 1 := hx; simpa using hx'
      have h2 := pow_lt_pow_left₀ h1 (euclNorm_nonneg x) (by norm_num : 2 ≠ 0)
      rw [euclNorm_sq, one_pow] at h2
      simpa [euclSq, dotProduct, Fin.sum_univ_two, sq] using h2
    have hx0 : |x 0| ≤ 1 := by nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
    have hx1 : |x 1| ≤ 1 := by nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
    have hdk : dirs k 0 ^ 2 + dirs k 1 ^ 2 = 1 := by
      simpa [euclSq, dotProduct, Fin.sum_univ_two, sq] using hunit k
    have hd0 : |dirs k 0| ≤ 1 := by nlinarith [sq_abs (dirs k 0), sq_nonneg (dirs k 1)]
    have hd1 : |dirs k 1| ≤ 1 := by nlinarith [sq_abs (dirs k 1), sq_nonneg (dirs k 0)]
    rw [huk_eq k x]
    have hg0 : |g_k k 0 0| ≤ 6 := by
      dsimp [g_k]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 : |dirs k 0 ^ 2 - dirs k 1 ^ 2| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (dirs k 0)], by nlinarith [sq_nonneg (dirs k 1)]⟩
      linarith only [h1]
    have hg1 : |g_k k 0 1| ≤ 6 := by
      dsimp [g_k]
      rw [show -12 * dirs k 0 * dirs k 1 = (-12) * (dirs k 0 * dirs k 1) by ring,
        abs_mul, abs_of_neg (by norm_num : (-12 : ℝ) < 0)]
      have hprod : 2 * |dirs k 0 * dirs k 1| ≤ 1 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|dirs k 0| - |dirs k 1|), sq_abs (dirs k 0),
          sq_abs (dirs k 1)]
      linarith
    have ht1 := abs_add_le (g_k k 0 0 * x 0) (g_k k 0 1 * x 1)
    rw [abs_mul, abs_mul] at ht1
    nlinarith [abs_nonneg (g_k k 0 0), abs_nonneg (g_k k 0 1), abs_nonneg (x 0), abs_nonneg (x 1)]
  obtain ⟨α, C, hα0, hα1, hC0, hpair⟩ :=
    evans_krylov_c2alpha_pairwise (n := 2) (by norm_num) (lam := 1) (Lam := 2) (R := 1)
      (by norm_num) (by norm_num) zero_lt_one
      F_max_isUniformlyEllipticConvex DF_max_hasEllipticSubgradient
      hN hc₁ hc₁₂ hstd hdiag hdecomp
      (z₀ := 0) (H := H) (g_k := g_k) (H_k := fun _ _ ↦ 0)
      (fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [H])
      (fun x _ ↦ by simp [F_max, H, Matrix.trace, Fin.sum_univ_two])
      (fun k ↦ by
        rw [show (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) =
            fun x ↦ g_k k 0 0 * x 0 + g_k k 0 1 * x 1 from funext (huk_eq k)]
        exact ((continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))).continuousOn)
      (fun k ↦ by
        rw [show (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) =
            fun x ↦ g_k k 0 0 * x 0 + g_k k 0 1 * x 1 from funext (huk_eq k)]
        exact ((continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))).measurable)
      (fun k x _ ↦ by
        have hlin : (fun y ↦ star (dirs k) ⬝ᵥ (H y).mulVec (dirs k)) =
            fun y ↦ dotCLM (g_k k 0) y := funext fun y ↦ by
          rw [huk_eq k y]; simp [dotCLM, dotProduct, Fin.sum_univ_two]
        rw [hlin]; exact (dotCLM (g_k k 0)).hasFDerivAt)
      (fun _ ↦ continuousOn_const)
      (fun _ _ _ ↦ Matrix.isSymm_zero)
      (fun k x _ ↦ by simpa using hasFDerivAt_const (𝕜 := ℝ) (g_k k 0) x)
      (fun _ _ _ ↦ by simp)
      (M_H := 12) (by norm_num) huk_bdd
  exact ⟨α, C, hα0, hα1, hC0, fun x hx y hy i j ↦ by simpa [div_one] using hpair x hx y hy i j⟩

end OptimizationDynamicsTest.PDE.EvansKrylov
