/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.KrylovSafonovComplete
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Full Two-Sided Krylov–Safonov Harnack, Pointwise `C^{0,α}` Hölder & Liouville Theorems

This module crowns the Caffarelli–Cabré (1995) Chapter 4 / Krylov–Safonov (1979) theory on
`Fin n → ℝ` (arbitrary `n ≥ 1`, arbitrary `0 < lam ≤ Lam`, measurable and possibly discontinuous
uniformly elliptic `lam • 1 ⪯ A(x) ⪯ Lam • 1`, strictly standard axioms):

1. **Centered-Cube Weak `L^p` Harnack (`weak_harnack_centerCube_c2`):**
   - Translates and scales `krylov_safonov_weak_harnack_c2` to ANY centered cube `centerCube c s`
     inside `euclBall c (8 * √n * s)` (`c : Fin n → ℝ`, `s > 0`), with exact scale-invariant
     forcing `s * ‖f⁺‖_{L^n}` and volume factor `s^(n / p)`.
2. **Full Two-Sided Krylov–Safonov Harnack Inequality (`krylov_safonov_full_harnack_c2`,
   Caffarelli–Cabré Thm. 4.3):**
   - Zero `hcube`, zero `hshrink`, zero `hdiff`, zero `hCI`, zero smoothness on `A`:
     for ANY nonnegative `C²` solution of `tr(A(x) D²u(x)) = f(x)` on `euclBall z₀ R`
     (`f ∈ L^n(euclBall z₀ R)`), chains `weak_harnack_centerCube_c2` along straight segments to get
     a uniform local `L^p` tail bound on `B_{3R/4}`, then runs the Caffarelli–Cabré blow-up
     contradiction iteration to prove with an explicit constant `C_H := ksHarnackConst n lam Lam`:
     **`∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2), u x ≤ C_H * (u y + R * ‖f‖_{L^n})`**!
3. **Unconditional Bounded-Below Non-Divergence Liouville Theorem
   (`krylov_safonov_liouville_bddBelow_c2`):**
   - Any entire `C²` solution of `tr(A(x) D²u(x)) = 0` on `ℝⁿ` bounded below is constant!
4. **Explicit Uniform Pointwise Interior `C^{0,α}` Hölder Continuity
   (`krylov_safonov_pointwise_holder_c2`):**
   - Derives the exact shrink `ω(r/2) ≤ ((C_H - 1)/(C_H + 1)) ω(r) + 2 r ‖f‖_{L^n}` directly from
     `krylov_safonov_full_harnack_c2`, feeds into `holder_osc_continuous_decay` with explicit
     `α := ksFullHolderAlpha n lam Lam ∈ (0, 1)` depending ONLY on `(n, lam, Lam)`, and yields:
     **`∀ x y ∈ B_{R/2}(z₀), |u x - u y| ≤ C_pt * (osc_{B_R} u + R * ‖f‖_{L^n}) * (‖x-y‖/R)^α`**!
5. **Unconditional Sub-`C^{0,α}` Growth Liouville Theorem (`krylov_safonov_liouville_c2`):**
   - Any entire `C²` solution of `tr(A(x) D²u(x)) = 0` on `ℝⁿ` with `osc_{B_R(0)} u ≤ C_u * R^β`
     for some `β < ksFullHolderAlpha n lam Lam` (in particular, any bounded entire solution) is
     constant!

## References

* [evans2010], Chapters 6 and 9 (Krylov–Safonov Harnack inequality, Hölder, and Liouville).
* [crandallishii1992], Section 3.
-/

@[expose] public section

set_option linter.style.longFile 2700

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology MeasureTheory Finset
open scoped BigOperators ENNReal

section GeometryAndScaledWeakHarnack

variable {n : ℕ}

/-- Centered half-open cube of side length `s` centered at `c : Fin n → ℝ`. -/
def centerCube (c : Fin n → ℝ) (s : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i : Fin n ↦ Ico (c i - s / 2) (c i + s / 2)

theorem measurableSet_centerCube (c : Fin n → ℝ) (s : ℝ) : MeasurableSet (centerCube c s) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

theorem volume_centerCube (c : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume (centerCube c s) = ENNReal.ofReal (s ^ n) := by
  rw [centerCube, Real.volume_pi_Ico]
  have h1 : ∀ i : Fin n, ENNReal.ofReal ((c i + s / 2) - (c i - s / 2)) = ENNReal.ofReal s :=
    fun _ ↦ by congr 1; ring
  simp_rw [h1, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow hs]

theorem euclNorm_add_le (a b : Fin n → ℝ) :
    euclNorm (a + b) ≤ euclNorm a + euclNorm b := by
  have hsq : euclSq (a + b) ≤ (euclNorm a + euclNorm b) ^ 2 := by
    have hexp : euclSq (a + b) = euclSq a + 2 * dotProduct a b + euclSq b := by
      simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, ← euclNorm_sq a, ← euclNorm_sq b]
    nlinarith [(abs_le.mp (abs_dotProduct_le_euclNorm a b)).2]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (euclNorm_nonneg a) (euclNorm_nonneg b)))

theorem euclNorm_sub_le (a b c : Fin n → ℝ) :
    euclNorm (a - c) ≤ euclNorm (a - b) + euclNorm (b - c) := by
  have h : a - c = (a - b) + (b - c) := by abel
  rw [h]; exact euclNorm_add_le _ _

theorem euclNorm_neg (v : Fin n → ℝ) : euclNorm (-v) = euclNorm v := by
  unfold euclNorm
  have hsq : euclSq (-v) = euclSq v := by
    simp only [euclSq, dotProduct, Pi.neg_apply, neg_mul_neg]
  rw [hsq]

theorem euclBall_subset_centerCube (c : Fin n → ℝ) {r s : ℝ} (hrs : r ≤ s / 2) :
    euclBall c r ⊆ centerCube c s := fun x hx i _ ↦ by
  have hlt : euclNorm (x - c) < r := by simpa [euclBall] using hx
  have hci : |x i - c i| ≤ euclNorm (x - c) :=
    (norm_le_pi_norm (x - c) i).trans (norm_le_euclNorm _)
  have h := abs_lt.mp (hci.trans_lt (hlt.trans_le hrs))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem centerCube_subset_euclBall_big (hn : 0 < n) (c : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    centerCube c s ⊆ euclBall c (8 * Real.sqrt (n : ℝ) * s) := fun x hx ↦ by
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hcoord : ∀ i : Fin n, (x i - c i) ^ 2 ≤ (s / 2) ^ 2 := fun i ↦ by
    have hi : c i - s / 2 ≤ x i ∧ x i < c i + s / 2 := hx i (mem_univ i)
    nlinarith [hi.1, hi.2]
  have hsq : euclSq (x - c) ≤ (Real.sqrt (n : ℝ) * (s / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    unfold euclSq dotProduct
    calc ∑ i : Fin n, (x i - c i) * (x i - c i)
        = ∑ i : Fin n, (x i - c i) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _i : Fin n, (s / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (s / 2) ^ 2 := by simp
  have hle : euclNorm (x - c) ≤ Real.sqrt (n : ℝ) * (s / 2) :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  change euclNorm (x - c) < 8 * Real.sqrt (n : ℝ) * s
  nlinarith [hle, hsqn_pos, hs]

theorem centerCube_mono (c : Fin n → ℝ) {r s : ℝ} (hrs : r ≤ s) :
    centerCube c r ⊆ centerCube c s := fun x hx i _ ↦ by
  have hi : c i - r / 2 ≤ x i ∧ x i < c i + r / 2 := hx i (mem_univ i)
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Affine Jacobian helper for `Ψ(y) := c + s • (y - unitCenter n)`. -/
theorem lintegral_comp_affine_ball {c : Fin n → ℝ} {s R : ℝ} (hs : 0 < s)
    {S : Set (Fin n → ℝ)} (hS_meas : MeasurableSet S)
    (himg : (fun y ↦ c + s • (y - unitCenter n)) '' S =
      euclBall c R) (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in euclBall c R, g x =
      ENNReal.ofReal (s ^ n) * ∫⁻ y in S, g (c + s • (y - unitCenter n)) := by
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ c + s • (y - unitCenter n)
  have hΨ_fd : ∀ y, HasFDerivAt Ψ (s • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := fun y ↦ by
    have h1 := (hasFDerivAt_id y).sub (hasFDerivAt_const (𝕜 := ℝ) (unitCenter n) y)
    simpa [Ψ] using (hasFDerivAt_const (𝕜 := ℝ) c y).add (h1.const_smul s)
  have hinj : InjOn Ψ S := fun y₁ _ y₂ _ h ↦
    sub_left_injective (smul_right_injective _ hs.ne' (add_left_cancel h))
  have hdet : |(s • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = s ^ n := by
    change |(s • LinearMap.id (R := ℝ) (M := Fin n → ℝ)).det| = s ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hs n)]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    hS_meas (fun y _ ↦ (hΨ_fd y).hasFDerivWithinAt) hinj g
  rw [himg] at hcov
  simp_rw [hdet] at hcov
  rw [hcov, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Affine Jacobian helper for `centerCube c s`. -/
theorem lintegral_comp_affine_cube (c : Fin n → ℝ) {s : ℝ} (hs : 0 < s)
    (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in centerCube c s, g x =
      ENNReal.ofReal (s ^ n) * ∫⁻ y in unitCube n, g (c + s • (y - unitCenter n)) := by
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ c + s • (y - unitCenter n)
  have himg : Ψ '' unitCube n = centerCube c s := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩ i _
      have hi : 0 ≤ y i ∧ y i < 1 := hy i (mem_univ i)
      dsimp [Ψ, unitCenter]; constructor <;> nlinarith [hi.1, hi.2, hs]
    · intro hx
      refine ⟨unitCenter n + s⁻¹ • (x - c), fun i _ ↦ ?_, by
        dsimp [Ψ]; simp [smul_smul, hs.ne']⟩
      have hi : c i - s / 2 ≤ x i ∧ x i < c i + s / 2 := hx i (mem_univ i)
      dsimp [unitCenter]; constructor
      · have : -(1 / 2 : ℝ) ≤ s⁻¹ * (x i - c i) := by
          have := mul_le_mul_of_nonneg_left (show -(s / 2) ≤ x i - c i by linarith [hi.1])
            (inv_nonneg.mpr hs.le)
          have heq : s⁻¹ * -(s / 2) = -(1 / 2 : ℝ) := by field_simp [hs.ne']
          linarith
        linarith
      · have : s⁻¹ * (x i - c i) < 1 / 2 := by
          have := mul_lt_mul_of_pos_left (show x i - c i < s / 2 by linarith [hi.2])
            (inv_pos.mpr hs)
          have heq : s⁻¹ * (s / 2) = 1 / 2 := by field_simp [hs.ne']
          linarith
        linarith
  have hΨ_fd : ∀ y, HasFDerivAt Ψ (s • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := fun y ↦ by
    have h1 := (hasFDerivAt_id y).sub (hasFDerivAt_const (𝕜 := ℝ) (unitCenter n) y)
    simpa [Ψ] using (hasFDerivAt_const (𝕜 := ℝ) c y).add (h1.const_smul s)
  have hinj : InjOn Ψ (unitCube n) := fun y₁ _ y₂ _ h ↦
    sub_left_injective (smul_right_injective _ hs.ne' (add_left_cancel h))
  have hdet : |(s • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = s ^ n := by
    change |(s • LinearMap.id (R := ℝ) (M := Fin n → ℝ)).det| = s ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hs n)]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    (measurableSet_unitCube n) (fun y _ ↦ (hΨ_fd y).hasFDerivWithinAt) hinj g
  rw [himg] at hcov
  simp_rw [hdet] at hcov
  rw [hcov, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Explicit Krylov–Safonov exponent `p(n, lam, Lam) := ε / 2 > 0`. -/
noncomputable def ksExpP (n : ℕ) (lam Lam : ℝ) : ℝ :=
  (-Real.log (1 - ksEps n lam Lam) / Real.log (ksGrowthM n lam Lam)) / 2

/-- Explicit weak-Harnack constant `C_h(n, lam, Lam) := C_p * M_b ≥ 2`. -/
noncomputable def ksWeakHarnackC (n : ℕ) (lam Lam : ℝ) : ℝ :=
  let ε₁ := ksEps n lam Lam
  let M_b := ksGrowthM n lam Lam
  let p := ksExpP n lam Lam
  (1 + M_b ^ p / (1 - M_b ^ p * (1 - ε₁))) ^ (1 / p) * M_b

/-- Explicit forcing constant `c_f(n, lam) := 32 √n / (n ω_n^(1/n) lam) > 0`. -/
noncomputable def ksForceC (n : ℕ) (lam : ℝ) : ℝ :=
  32 * Real.sqrt (n : ℝ) / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam)

theorem ksExpP_pos (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam) :
    0 < ksExpP n lam Lam := by
  unfold ksExpP
  have h1 := ksEps_pos hn hlam hll
  have h2 := ksEps_lt_one n lam Lam
  have h3 : 1 < ksGrowthM n lam Lam := lt_of_lt_of_le (by norm_num) (ksGrowthM_ge_two n lam Lam)
  have hnum : 0 < -Real.log (1 - ksEps n lam Lam) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hden : 0 < Real.log (ksGrowthM n lam Lam) := Real.log_pos h3
  positivity

theorem ksExpP_lt_eps (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam) :
    ksExpP n lam Lam < -Real.log (1 - ksEps n lam Lam) / Real.log (ksGrowthM n lam Lam) := by
  have hp := ksExpP_pos hn hlam hll
  unfold ksExpP at hp ⊢; linarith

theorem ksWeakHarnackC_ge_two (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hll : lam ≤ Lam) :
    2 ≤ ksWeakHarnackC n lam Lam := by
  unfold ksWeakHarnackC
  set ε₁ := ksEps n lam Lam
  set M_b := ksGrowthM n lam Lam
  set p := ksExpP n lam Lam
  have hε₁_pos : 0 < ε₁ := ksEps_pos hn hlam hll
  have hε₁_lt1 : ε₁ < 1 := ksEps_lt_one n lam Lam
  have hMb_ge2 : 2 ≤ M_b := ksGrowthM_ge_two n lam Lam
  have hp : 0 < p := ksExpP_pos hn hlam hll
  have hp_lt : p < -Real.log (1 - ε₁) / Real.log M_b := ksExpP_lt_eps hn hlam hll
  have hr_lt : M_b ^ p * (1 - ε₁) < 1 := by
    have h1 : p * Real.log M_b < -Real.log (1 - ε₁) :=
      (lt_div_iff₀ (Real.log_pos (by linarith))).mp hp_lt
    have h2 : Real.log (M_b ^ p * (1 - ε₁)) < 0 := by
      rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) p).ne' (by linarith : 0 < 1 - ε₁).ne',
        Real.log_rpow (by linarith)]; linarith
    exact (Real.log_neg_iff (by positivity)).mp h2
  have hCp : 1 ≤ (1 + M_b ^ p / (1 - M_b ^ p * (1 - ε₁))) ^ (1 / p) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / p) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one (by
          have : 0 < 1 - M_b ^ p * (1 - ε₁) := sub_pos.mpr hr_lt
          linarith [div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ M_b) p) this.le])
          (by positivity)
  nlinarith

theorem ksForceC_pos (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) : 0 < ksForceC n lam := by
  unfold ksForceC
  have h1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h2 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h3 : 0 < unitBallVol n := unitBallVol_pos n
  positivity

/-- **Translated & Scale-Invariant Weak `L^p` Harnack on Any Centered Cube `centerCube c s`:**
directly wraps `krylov_safonov_weak_harnack_c2` via affine rescaling onto `unitCube n`.
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Scale-invariant Krylov-Safonov weak L^p Harnack on centered cubes"
  (relation := adapted)]
theorem weak_harnack_centerCube_c2 (hn : 0 < n) {lam Lam s b : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hs : 0 < s) (hb : 0 ≤ b)
    {c x₀ : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (euclBall c (8 * Real.sqrt (n : ℝ) * s)))
    (hgrad : ∀ x ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s), HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall c (8 * Real.sqrt (n : ℝ) * s)))
    (hH_symm : ∀ x ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s), (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s),
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s),
      (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s),
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s), 0 ≤ u x)
    (hu_meas : Measurable u)
    (hx₀ : x₀ ∈ centerCube c s) (hux₀ : u x₀ ≤ b)
    (hpde : ∀ x ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s), Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall c (8 * Real.sqrt (n : ℝ) * s),
      ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤) :
    let p := ksExpP n lam Lam
    let F_n := (∫⁻ x in euclBall c (8 * Real.sqrt (n : ℝ) * s),
      ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ))
    (∫⁻ x in centerCube c s, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p) ≤
      ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s * F_n)) * s ^ ((n : ℝ) / p) := by
  intro p F_n
  have hp : 0 < p := ksExpP_pos hn hlam hll
  have hp_lt := ksExpP_lt_eps hn hlam hll
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ c + s • (y - unitCenter n)
  have hΨ_cont : Continuous Ψ :=
    continuous_const.add ((continuous_id.sub continuous_const).const_smul s)
  have hΨ_fd : ∀ y, HasFDerivAt Ψ (s • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := fun y ↦ by
    have h1 := (hasFDerivAt_id y).sub (hasFDerivAt_const (𝕜 := ℝ) (unitCenter n) y)
    simpa [Ψ] using (hasFDerivAt_const (𝕜 := ℝ) c y).add (h1.const_smul s)
  have hΨ_mem : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      Ψ y ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s) := fun y hy ↦ by
    have hlt : euclNorm (y - unitCenter n) < 8 * Real.sqrt (n : ℝ) := by simpa [euclBall] using hy
    change euclNorm (c + s • (y - unitCenter n) - c) < 8 * Real.sqrt (n : ℝ) * s
    rw [add_sub_cancel_left, euclNorm_smul_nonneg hs.le]; nlinarith
  have himg_ball : Ψ '' euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)) =
      euclBall c (8 * Real.sqrt (n : ℝ) * s) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hΨ_mem y hy
    · intro hx
      refine ⟨unitCenter n + s⁻¹ • (x - c), ?_, by dsimp [Ψ]; simp [smul_smul, hs.ne']⟩
      change euclNorm (unitCenter n + s⁻¹ • (x - c) - unitCenter n) < 8 * Real.sqrt (n : ℝ)
      rw [add_sub_cancel_left, euclNorm_smul_nonneg (inv_nonneg.mpr hs.le)]
      have hx' : euclNorm (x - c) < 8 * Real.sqrt (n : ℝ) * s := by simpa [euclBall] using hx
      have h1 := mul_lt_mul_of_pos_left hx' (inv_pos.mpr hs)
      have heq : s⁻¹ * (8 * Real.sqrt (n : ℝ) * s) = 8 * Real.sqrt (n : ℝ) := by field_simp [hs.ne']
      linarith
  have hlint_f : (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      ENNReal.ofReal (max (s ^ 2 * f (Ψ y)) 0 ^ n)) =
      ENNReal.ofReal (s ^ n) *
        ∫⁻ x in euclBall c (8 * Real.sqrt (n : ℝ) * s), ENNReal.ofReal (max (f x) 0 ^ n) := by
    have hcov := lintegral_comp_affine_ball hs (measurableSet_euclBall _ _) himg_ball
      (fun x ↦ ENNReal.ofReal (max (f x) 0 ^ n))
    rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le n),
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hmax : max (s ^ 2 * f (Ψ y)) 0 = s ^ 2 * max (f (Ψ y)) 0 := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg s), mul_zero]
    rw [hmax, mul_pow, ← pow_mul, show 2 * n = n + n by omega, pow_add]
  have hfin_f : (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      ENNReal.ofReal (max (s ^ 2 * f (Ψ y)) 0 ^ n)) ≠ ⊤ := by
    rw [hlint_f]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin
  have hFn_eq : (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      ENNReal.ofReal (max (s ^ 2 * f (Ψ y)) 0 ^ n)).toReal ^ (1 / (n : ℝ)) = s * F_n := by
    rw [hlint_f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le n),
      Real.mul_rpow (pow_nonneg hs.le n) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le,
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  let y₀ := unitCenter n + s⁻¹ • (x₀ - c)
  have hy₀_mem : y₀ ∈ unitCube n := fun i _ ↦ by
    have hi : c i - s / 2 ≤ x₀ i ∧ x₀ i < c i + s / 2 := hx₀ i (mem_univ i)
    dsimp [y₀, unitCenter]; constructor
    · have := mul_le_mul_of_nonneg_left (show -(s / 2) ≤ x₀ i - c i by linarith [hi.1])
        (inv_nonneg.mpr hs.le)
      have heq : s⁻¹ * -(s / 2) = -(1 / 2 : ℝ) := by field_simp [hs.ne']
      linarith
    · have := mul_lt_mul_of_pos_left (show x₀ i - c i < s / 2 by linarith [hi.2])
        (inv_pos.mpr hs)
      have heq : s⁻¹ * (s / 2) = 1 / 2 := by field_simp [hs.ne']
      linarith
  have hΨ_y₀ : Ψ y₀ = x₀ := by dsimp [Ψ, y₀]; simp [smul_smul, hs.ne']
  have hwh := krylov_safonov_weak_harnack_c2 hn hlam hll hb hp hp_lt
    (u := fun y ↦ u (Ψ y)) (g := fun y ↦ s • g (Ψ y))
    (H := fun y ↦ s ^ 2 • H (Ψ y)) (A := fun y ↦ A (Ψ y))
    (f := fun y ↦ s ^ 2 * f (Ψ y)) (x₀ := y₀)
    (hcont.comp hΨ_cont.continuousOn hΨ_mem)
    (fun y hy ↦ by
      have hg1 : HasFDerivAt (fun w ↦ u (Ψ w)) (s • dotCLM (g (Ψ y))) y := by
        simpa [Function.comp_def] using (hgrad (Ψ y) (hΨ_mem y hy)).comp y (hΨ_fd y)
      exact hg1.congr_fderiv (by
        ext v; change s * dotProduct (g (Ψ y)) v = dotProduct (s • g (Ψ y)) v
        rw [smul_dotProduct, smul_eq_mul]))
    ((hg_cont.comp hΨ_cont.continuousOn hΨ_mem).const_smul s)
    (fun y hy ↦ (hH_symm (Ψ y) (hΨ_mem y hy)).smul (s ^ 2))
    (fun y hy ↦ by
      have hg1 : HasFDerivAt (fun w ↦ g (Ψ w))
          (s • (Matrix.toLin' (H (Ψ y))).toContinuousLinearMap) y := by
        simpa [Function.comp_def] using (hg_diff (Ψ y) (hΨ_mem y hy)).comp y (hΨ_fd y)
      exact (hg1.const_smul s).congr_fderiv (by
        ext v i; simp [Matrix.toLin'_apply, smul_smul, sq]))
    (fun y hy ↦ hA_lo (Ψ y) (hΨ_mem y hy))
    (fun y hy ↦ hA_hi (Ψ y) (hΨ_mem y hy))
    (fun y hy ↦ hu_nn (Ψ y) (hΨ_mem y hy))
    (hu_meas.comp hΨ_cont.measurable)
    hy₀_mem (by rw [hΨ_y₀]; exact hux₀)
    (fun y hy ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hpde (Ψ y) (hΨ_mem y hy)) (sq_nonneg s))
    hfin_f
  have hcube_eq : (∫⁻ x in centerCube c s, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p) =
      s ^ ((n : ℝ) / p) *
        (∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y)) 0 ^ p)).toReal ^ (1 / p) := by
    rw [lintegral_comp_affine_cube c hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.le n),
      Real.mul_rpow (pow_nonneg hs.le n) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le, mul_one_div]
  rw [hcube_eq]
  have hbound : (∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y)) 0 ^ p)).toReal ^ (1 / p) ≤
      ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s * F_n)) := by
    have hr := hwh.2.2.2
    rw [hFn_eq] at hr
    exact hr
  calc s ^ ((n : ℝ) / p) *
          (∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y)) 0 ^ p)).toReal ^ (1 / p)
      ≤ s ^ ((n : ℝ) / p) * (ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s * F_n))) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hs.le _)
    _ = ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s * F_n)) * s ^ ((n : ℝ) / p) := by ring

end GeometryAndScaledWeakHarnack

section FullHarnackHolderAndLiouville

variable {n : ℕ}

/-- Explicit chain-step cube side `s := 1 / (64 * √n)`. -/
noncomputable def ksChainSide (n : ℕ) : ℝ := 1 / (64 * Real.sqrt (n : ℝ))

/-- Explicit chain length `N := ⌈16 / ksChainSide n⌉`. -/
noncomputable def ksChainLen (n : ℕ) : ℕ := Nat.ceil (16 / ksChainSide n)

/-- Explicit one-step chaining multiplier `K_step(n, lam, Lam) ≥ 2`. -/
noncomputable def ksChainStep (n : ℕ) (lam Lam : ℝ) : ℝ :=
  max 1 (2 * ksWeakHarnackC n lam Lam *
    ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (-(1 / ksExpP n lam Lam)))

/-- Explicit uniform `L^p` tail constant `C_tail(n, lam, Lam)` on `B_{3/4}`. -/
noncomputable def ksTailConst (n : ℕ) (lam Lam : ℝ) : ℝ :=
  let b0 := max 1 (ksForceC n lam * ksChainSide n)
  let K := ksChainStep n lam Lam
  2 * ksWeakHarnackC n lam Lam * (2 * K) ^ ksChainLen n * b0

/-- Explicit full two-sided Krylov–Safonov Harnack constant `C_H(n, lam, Lam) ≥ 2`
(Caffarelli–Cabré Thm. 4.3). -/
noncomputable def ksHarnackConst (n : ℕ) (lam Lam : ℝ) : ℝ :=
  let p := ksExpP n lam Lam
  let s := ksChainSide n
  let C_h := ksWeakHarnackC n lam Lam
  let C_tail := ksTailConst n lam Lam
  let η := (1 / 2 : ℝ) ^ (1 / p) / C_h
  let θ1 := (1 + (1 - 3 * η / 4) / (1 - η)) / 2
  let q_geom := θ1 ^ (-(p / (n : ℝ)))
  let c_r := (4 * C_tail ^ p * s ^ n) ^ (1 / (n : ℝ))
  max 2 (max (2 * (2 * c_r / s) ^ ((n : ℝ) / p))
    (max (4 * ksForceC n lam * s / η)
      (2 * (32 * Real.sqrt (n : ℝ) * c_r / (1 - q_geom)) ^ ((n : ℝ) / p))))

/-- Explicit uniform interior Hölder exponent `α(n, lam, Lam) ∈ (0, 1)` from
`ksHarnackConst`. -/
noncomputable def ksFullHolderAlpha (n : ℕ) (lam Lam : ℝ) : ℝ :=
  let θ := 2 / (ksHarnackConst n lam Lam + 1)
  min (1 / 2 : ℝ) (-Real.log (1 - θ / 2) / Real.log 2)

/-- Explicit uniform pointwise Hölder constant `C_pt(n, lam, Lam) > 0`. -/
noncomputable def ksFullHolderConst (n : ℕ) (lam Lam : ℝ) : ℝ :=
  let C_H := ksHarnackConst n lam Lam
  let θ := 2 / (C_H + 1)
  let α := ksFullHolderAlpha n lam Lam
  (2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) * (2 : ℝ) ^ α

theorem ksHarnackConst_ge_two (n : ℕ) (lam Lam : ℝ) : 2 ≤ ksHarnackConst n lam Lam :=
  le_max_left _ _

theorem ksFullHolderAlpha_pos (n : ℕ) (lam Lam : ℝ) : 0 < ksFullHolderAlpha n lam Lam := by
  unfold ksFullHolderAlpha
  have hCH : 2 ≤ ksHarnackConst n lam Lam := ksHarnackConst_ge_two n lam Lam
  set θ := 2 / (ksHarnackConst n lam Lam + 1)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact lt_min (by norm_num) (div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
    (Real.log_pos (by norm_num)))

theorem ksFullHolderAlpha_lt_one (n : ℕ) (lam Lam : ℝ) : ksFullHolderAlpha n lam Lam < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

theorem ksFullHolderConst_pos (n : ℕ) (lam Lam : ℝ) : 0 < ksFullHolderConst n lam Lam := by
  unfold ksFullHolderConst
  have h1 : 0 < max (1 : ℝ) (2 / ((2 : ℝ) ^ (-ksFullHolderAlpha n lam Lam) -
      (1 - 2 / (ksHarnackConst n lam Lam + 1)))) := lt_of_lt_of_le one_pos (le_max_left _ _)
  positivity

set_option maxHeartbeats 1200000 in
-- Chaining and blow-up proof term for unit-ball Harnack needs extra heartbeats.
/-- Shared unit-ball chaining + Caffarelli–Cabré Thm. 4.3 blow-up engine for both `C²` and
viscosity full Harnack inequalities. -/
private theorem ks_full_harnack_unit_ball_core (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam)
    {w fw : (Fin n → ℝ) → ℝ} {x' y' : Fin n → ℝ}
    (hw_cont : ContinuousOn w (euclBall 0 1))
    (hw_nn : ∀ z ∈ euclBall 0 1, 0 ≤ w z)
    (hw_meas : Measurable w)
    (hfw_fin : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)) ≠ ⊤)
    (hfw_le1 : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)).toReal ^
      (1 / (n : ℝ)) ≤ 1)
    (hx'_mem : x' ∈ euclBall 0 (1 / 2)) (hy'_mem : y' ∈ euclBall 0 (1 / 2))
    (hwy' : w y' ≤ 1)
    (hwh_pos : ∀ (c q : Fin n → ℝ) (s b : ℝ), 0 < s → 0 ≤ b →
      euclBall c (8 * Real.sqrt (n : ℝ) * s) ⊆ euclBall 0 1 →
      q ∈ centerCube c s → w q ≤ b →
      (∫⁻ t in centerCube c s, ENNReal.ofReal (max (w t) 0 ^ ksExpP n lam Lam)).toReal ^
          (1 / ksExpP n lam Lam) ≤
        ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s *
          (∫⁻ t in euclBall c (8 * Real.sqrt (n : ℝ) * s),
            ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ)))) *
          s ^ ((n : ℝ) / ksExpP n lam Lam))
    (hwh_neg : ∀ (S : ℝ) (c q : Fin n → ℝ) (s b : ℝ), 0 < s → 0 ≤ b →
      euclBall c (8 * Real.sqrt (n : ℝ) * s) ⊆ euclBall 0 1 →
      (∀ z ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s), w z ≤ S) →
      q ∈ centerCube c s → S - w q ≤ b →
      (∫⁻ t in centerCube c s, ENNReal.ofReal (max (S - w t) 0 ^ ksExpP n lam Lam)).toReal ^
          (1 / ksExpP n lam Lam) ≤
        ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s *
          (∫⁻ t in euclBall c (8 * Real.sqrt (n : ℝ) * s),
            ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ)))) *
          s ^ ((n : ℝ) / ksExpP n lam Lam)) :
    w x' ≤ ksHarnackConst n lam Lam := by
  set C_H := ksHarnackConst n lam Lam
  have hCH_ge2 : 2 ≤ C_H := ksHarnackConst_ge_two n lam Lam
  -- Parameters for chaining and blow-up contradiction.
  set p := ksExpP n lam Lam
  set s := ksChainSide n
  set N := ksChainLen n
  set C_h := ksWeakHarnackC n lam Lam
  set c_f := ksForceC n lam
  set K_step := ksChainStep n lam Lam
  set b0 := max 1 (c_f * s)
  set C_tail := ksTailConst n lam Lam
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hω_pos : 0 < unitBallVol n := unitBallVol_pos n
  have hp : 0 < p := ksExpP_pos hn hlam hll
  have hs : 0 < s := by dsimp [s, ksChainSide]; positivity
  have h8sqn_s : 8 * Real.sqrt (n : ℝ) * s = 1 / 8 := by
    dsimp [s, ksChainSide]; field_simp [hsqn_pos.ne']; ring
  have hCh_ge2 : 2 ≤ C_h := ksWeakHarnackC_ge_two hn hlam hll
  have hcf_pos : 0 < c_f := ksForceC_pos hn hlam
  have hK_ge1 : 1 ≤ K_step := le_max_left _ _
  have hb0_ge1 : 1 ≤ b0 := le_max_left _ _
  have hCtail_pos : 0 < C_tail := by dsimp [C_tail, ksTailConst]; positivity
  -- Helper: uniform local `L^p` bound on `centerCube z s` for ANY `z ∈ euclBall 0 (3 / 4)`!
  have hsub_big : ∀ z : Fin n → ℝ, z ∈ euclBall 0 (3 / 4) →
      euclBall z (8 * Real.sqrt (n : ℝ) * s) ⊆ euclBall 0 1 :=
    fun z hz t ht ↦ by
      have hz' : euclNorm z < 3 / 4 := by simpa [euclBall] using hz
      have ht' : euclNorm (t - z) < 1 / 8 := by rw [h8sqn_s] at ht; simpa [euclBall] using ht
      have htri : euclNorm t ≤ euclNorm (t - z) + euclNorm z := by
        simpa using euclNorm_sub_le t z 0
      change euclNorm (t - 0) < 1; rw [sub_zero]; linarith
  have hlocal_lp : ∀ z : Fin n → ℝ, z ∈ euclBall 0 (3 / 4) →
      (∫⁻ t in centerCube z s, ENNReal.ofReal (max (w t) 0 ^ p)).toReal ^ (1 / p) ≤
        C_tail * s ^ ((n : ℝ) / p) := by
    intro z hz
    have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN_ge : 16 / s ≤ (N : ℝ) := Nat.le_ceil _
    let pj : ℕ → (Fin n → ℝ) := fun j ↦ y' + ((j : ℝ) / (N : ℝ)) • (z - y')
    have hpj_mem : ∀ j ≤ N, pj j ∈ euclBall 0 (3 / 4) := fun j hj ↦ by
      set t : ℝ := (j : ℝ) / (N : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hj)
      have heq : pj j = (1 - t) • y' + t • z := by dsimp [pj]; ext i; simp [t]; ring
      change euclNorm (pj j - 0) < 3 / 4; rw [sub_zero, heq]
      have htri := euclNorm_add_le ((1 - t) • y') (t • z)
      rw [euclNorm_smul_nonneg (by linarith), euclNorm_smul_nonneg ht0] at htri
      have hy' : euclNorm y' < 1 / 2 := by simpa [euclBall] using hy'_mem
      have hz' : euclNorm z < 3 / 4 := by simpa [euclBall] using hz
      by_cases ht_z : t = 0
      · rw [ht_z]; simp; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_z)
        have h1 : (1 - t) * euclNorm y' ≤ (1 - t) * (3 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : t * euclNorm z < t * (3 / 4) := mul_lt_mul_of_pos_left hz' ht_pos
        linarith
    have hstep_dist : ∀ j : ℕ, euclNorm (pj (j + 1) - pj j) < s / 8 := fun j ↦ by
      have heq : pj (j + 1) - pj j = (1 / (N : ℝ)) • (z - y') := by
        dsimp [pj]; ext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
      rw [heq, euclNorm_smul_nonneg (by positivity)]
      have hzy : euclNorm (z - y') < 5 / 4 := by
        have htri : euclNorm (z - y') ≤ euclNorm z + euclNorm y' := by
          have := euclNorm_sub_le z 0 y'
          simp only [sub_zero, zero_sub, euclNorm_neg] at this; exact this
        have hy' : euclNorm y' < 1 / 2 := by simpa [euclBall] using hy'_mem
        have hz' : euclNorm z < 3 / 4 := by simpa [euclBall] using hz
        linarith
      have h1 : (1 / (N : ℝ)) * (5 / 4) ≤ s / 8 := by
        have hNs : 16 ≤ (N : ℝ) * s := (div_le_iff₀ hs).mp hN_ge
        rw [one_div_mul_eq_div, div_le_div_iff₀ (Nat.cast_pos.mpr hN_pos) (by norm_num)]
        linarith
      nlinarith [mul_lt_mul_of_pos_left hzy (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    -- Induction along `j = 0, …, N`: `∃ q ∈ euclBall (pj j) (s / 4), w q ≤ (2 * K_step)^j * b0`.
    have hchain : ∀ j ≤ N, ∃ q ∈ euclBall (pj j) (s / 4),
        w q ≤ (2 * K_step) ^ j * b0 := by
      intro j; induction j with
      | zero =>
        intro _
        refine ⟨y', ?_, by simp only [pow_zero, one_mul]; exact hwy'.trans hb0_ge1⟩
        have h0 : pj 0 = y' := by dsimp [pj]; simp
        rw [h0]; exact mem_euclBall_self (by positivity)
      | succ j ih =>
        intro hj
        obtain ⟨qj, hqj_mem, hqj_le⟩ := ih (Nat.le_of_succ_le hj)
        have hBj := hsub_big (pj j) (hpj_mem j (Nat.le_of_succ_le hj))
        have hqj_cube : qj ∈ centerCube (pj j) s :=
          euclBall_subset_centerCube (pj j) (by linarith) hqj_mem
        have hwhj := hwh_pos (pj j) qj s ((2 * K_step) ^ j * b0) hs (by positivity)
          hBj hqj_cube hqj_le
        have hFj_le1 : (∫⁻ t in euclBall (pj j) (8 * Real.sqrt (n : ℝ) * s),
            ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤ 1 :=
          (Real.rpow_le_rpow ENNReal.toReal_nonneg
            (ENNReal.toReal_mono hfw_fin (lintegral_mono_set hBj))
            (by positivity)).trans hfw_le1
        have hlp_j : (∫⁻ t in centerCube (pj j) s, ENNReal.ofReal (max (w t) 0 ^ p)).toReal ^
            (1 / p) ≤ C_h * ((2 * K_step) ^ j * b0 + c_f * s) * s ^ ((n : ℝ) / p) := by
          refine hwhj.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le _))
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs.le hFj_le1) hcf_pos.le
        have hball_in_cube : euclBall (pj (j + 1)) (s / 4) ⊆ centerCube (pj j) s :=
          fun t ht i _ ↦ by
            have h1 : euclNorm (t - pj (j + 1)) < s / 4 := by simpa [euclBall] using ht
            have h2 := hstep_dist j
            have htri := euclNorm_sub_le t (pj (j + 1)) (pj j)
            have hci : |t i - pj j i| ≤ euclNorm (t - pj j) :=
              (norm_le_pi_norm (t - pj j) i).trans (norm_le_euclNorm _)
            have hab := abs_lt.mp (hci.trans_lt (by linarith : euclNorm (t - pj j) < s / 2))
            exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
        -- Markov: `∃ q ∈ B_{s/4}(p_{j+1})` with `w q ≤ (2 * K_step)^(j+1) * b0`.
        set T := (2 * K_step) ^ (j + 1) * b0
        have hT_pos : 0 < T := by positivity
        by_contra hnone; push Not at hnone
        have hbj_le : (2 * K_step) ^ j * b0 + c_f * s ≤ 2 * ((2 * K_step) ^ j * b0) := by
          have h1 : b0 ≤ (2 * K_step) ^ j * b0 := by
            have hge1 : 1 ≤ (2 * K_step) ^ j := one_le_pow₀ (by linarith)
            nlinarith [hb0_ge1]
          have h2 : c_f * s ≤ b0 := le_max_right _ _
          linarith
        set Bnext := euclBall (pj (j + 1)) (s / 4)
        have hBnext_meas : MeasurableSet Bnext := measurableSet_euclBall _ _
        have hBnext_vol : volume Bnext = ENNReal.ofReal ((s / 4) ^ n * unitBallVol n) := by
          rw [volume_euclBall_center, ← ENNReal.ofReal_toReal (volume_euclBall_lt_top _).ne,
            volume_euclBall_toReal (by positivity)]
        have hlint_lb : ENNReal.ofReal (T ^ p * ((s / 4) ^ n * unitBallVol n)) ≤
            ∫⁻ t in centerCube (pj j) s, ENNReal.ofReal (max (w t) 0 ^ p) := by
          rw [ENNReal.ofReal_mul (by positivity), ← hBnext_vol]
          calc ENNReal.ofReal (T ^ p) * volume Bnext
              = ∫⁻ t in centerCube (pj j) s,
                  Bnext.indicator (fun _ ↦ ENNReal.ofReal (T ^ p)) t := by
                rw [MeasureTheory.lintegral_indicator hBnext_meas, MeasureTheory.setLIntegral_const,
                  Measure.restrict_apply hBnext_meas, Set.inter_eq_left.mpr hball_in_cube]
            _ ≤ ∫⁻ t in centerCube (pj j) s, ENNReal.ofReal (max (w t) 0 ^ p) :=
                lintegral_mono_ae (μ := volume.restrict (centerCube (pj j) s))
                  ((ae_restrict_mem (measurableSet_centerCube _ _)).mono fun t _ ↦ by
                    by_cases ht : t ∈ Bnext
                    · rw [Set.indicator_of_mem ht]
                      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hT_pos.le
                        ((hnone t ht).le.trans (le_max_left _ _)) hp.le)
                    · rw [Set.indicator_of_notMem ht]; exact bot_le)
        -- Finite integral (`w` continuous on compact `closure (centerCube (pj j) s) ⊂ B_1`).
        have hw_fin_j : (∫⁻ t in centerCube (pj j) s, ENNReal.ofReal (max (w t) 0 ^ p)) ≠ ⊤ := by
          have hcl_sub : closure (centerCube (pj j) s) ⊆ euclBall 0 1 := by
            have h1 : centerCube (pj j) s ⊆ euclBall (pj j) (8 * Real.sqrt (n : ℝ) * s / 2) :=
              fun t ht ↦ by
                have hcoord : ∀ i : Fin n, (t i - pj j i) ^ 2 ≤ (s / 2) ^ 2 := fun i ↦ by
                  have hi : pj j i - s / 2 ≤ t i ∧ t i < pj j i + s / 2 := ht i (mem_univ i)
                  nlinarith [hi.1, hi.2]
                have hsq : euclSq (t - pj j) ≤ (Real.sqrt (n : ℝ) * (s / 2)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                  unfold euclSq dotProduct
                  calc ∑ i : Fin n, (t i - pj j i) * (t i - pj j i)
                      = ∑ i : Fin n, (t i - pj j i) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
                    _ ≤ ∑ _i : Fin n, (s / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
                    _ = (n : ℝ) * (s / 2) ^ 2 := by simp
                have hle : euclNorm (t - pj j) ≤ Real.sqrt (n : ℝ) * (s / 2) :=
                  (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
                change euclNorm (t - pj j) < 8 * Real.sqrt (n : ℝ) * s / 2
                nlinarith [hle, hsqn_pos, hs]
            have h2 := closure_minimal (h1.trans fun t ht ↦
              (by simpa [euclBall] using ht : euclNorm (t - pj j) < _).le)
              (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
                continuous_const)
            intro t ht
            exact hBj (by
              have hle : euclNorm (t - pj j) ≤ 8 * Real.sqrt (n : ℝ) * s / 2 := h2 ht
              change euclNorm (t - pj j) < 8 * Real.sqrt (n : ℝ) * s
              nlinarith [hle, hsqn_pos, hs])
          have hK_j : IsCompact (closure (centerCube (pj j) s)) :=
            (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset isClosed_closure
              fun t ht ↦ by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact (norm_le_euclNorm t).trans ((by simpa [euclBall] using hcl_sub ht :
                  euclNorm t < 1).le)
          obtain ⟨M_top, hM_top⟩ := hK_j.exists_bound_of_continuousOn (hw_cont.mono hcl_sub)
          have hub_int : ∫⁻ t in centerCube (pj j) s, ENNReal.ofReal (max (w t) 0 ^ p) ≤
              ENNReal.ofReal (max M_top 0 ^ p) * volume (centerCube (pj j) s) := by
            calc ∫⁻ t in centerCube (pj j) s, ENNReal.ofReal (max (w t) 0 ^ p)
                ≤ ∫⁻ _ in centerCube (pj j) s, ENNReal.ofReal (max M_top 0 ^ p) :=
                  lintegral_mono_ae (μ := volume.restrict (centerCube (pj j) s))
                    ((ae_restrict_mem (measurableSet_centerCube _ _)).mono fun t ht ↦
                      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
                        (max_le_max_right 0
                          ((le_abs_self _).trans (hM_top t (subset_closure ht))))
                        hp.le))
              _ = ENNReal.ofReal (max M_top 0 ^ p) * volume (centerCube (pj j) s) :=
                  MeasureTheory.setLIntegral_const _ _
          exact (hub_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [volume_centerCube _ hs.le]; exact ENNReal.ofReal_lt_top))).ne
        have hreal := ENNReal.toReal_mono hw_fin_j hlint_lb
        rw [ENNReal.toReal_ofReal (by positivity)] at hreal
        have hrt := Real.rpow_le_rpow (by positivity) hreal (by positivity : 0 ≤ 1 / p)
        have hcv_pos : 0 < (1 / 4 : ℝ) ^ n * unitBallVol n := by positivity
        have hL_eq : (T ^ p * ((s / 4) ^ n * unitBallVol n)) ^ (1 / p) =
            T * ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (1 / p) * s ^ ((n : ℝ) / p) := by
          have hs_eq : (s / 4) ^ n * unitBallVol n =
              ((1 / 4 : ℝ) ^ n * unitBallVol n) * s ^ n := by
            rw [div_pow, show (4 : ℝ) ^ n = (1 / 4 : ℝ)⁻¹ ^ n by norm_num, inv_pow, div_inv_eq_mul]
            ring
          calc (T ^ p * ((s / 4) ^ n * unitBallVol n)) ^ (1 / p)
              = (T ^ p) ^ (1 / p) *
                  (((1 / 4 : ℝ) ^ n * unitBallVol n) * s ^ n) ^ (1 / p) := by
                rw [hs_eq, Real.mul_rpow (Real.rpow_nonneg hT_pos.le p)
                  (mul_nonneg hcv_pos.le (pow_nonneg hs.le n))]
            _ = T * (((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (1 / p) * (s ^ n) ^ (1 / p)) := by
                rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one,
                  Real.mul_rpow hcv_pos.le (pow_nonneg hs.le n)]
            _ = T * ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (1 / p) * s ^ ((n : ℝ) / p) := by
                rw [← Real.rpow_natCast s n, ← Real.rpow_mul hs.le, mul_one_div, ← mul_assoc]
        rw [hL_eq] at hrt
        have hcomb := hrt.trans hlp_j
        have hcancel : T * ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (1 / p) ≤
            C_h * ((2 * K_step) ^ j * b0 + c_f * s) :=
          le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hs _)
        have hK_lb : 2 * C_h * ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (-(1 / p)) ≤ K_step :=
          le_max_right _ _
        have hK_mul : 2 * C_h ≤ K_step * ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (1 / p) := by
          have := mul_le_mul_of_nonneg_right hK_lb (Real.rpow_nonneg hcv_pos.le (1 / p))
          rw [mul_assoc, ← Real.rpow_add hcv_pos, neg_add_cancel, Real.rpow_zero, mul_one] at this
          exact this
        have hT_gt : 2 * C_h * ((2 * K_step) ^ j * b0) <
            T * ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (1 / p) := by
          have h1 : T = 2 * K_step * ((2 * K_step) ^ j * b0) := by dsimp [T]; rw [pow_succ']; ring
          have h2 : 0 < ((2 * K_step) ^ j * b0) := by positivity
          have h3 : 2 * C_h < 2 * (K_step * ((1 / 4 : ℝ) ^ n * unitBallVol n) ^ (1 / p)) := by
            linarith
          nlinarith [h1, h2, h3]
        have hRHS_le : C_h * ((2 * K_step) ^ j * b0 + c_f * s) ≤
            2 * C_h * ((2 * K_step) ^ j * b0) := by nlinarith [hCh_ge2, hbj_le]
        linarith
    obtain ⟨qz, hqz_mem, hqz_le⟩ := hchain N le_rfl
    have hBz := hsub_big z hz
    have hqz_cube : qz ∈ centerCube z s := by
      have hpN : pj N = z := by dsimp [pj]; simp [Nat.cast_ne_zero.mpr hN_pos.ne']
      rw [hpN] at hqz_mem
      exact euclBall_subset_centerCube z (by linarith) hqz_mem
    have hwhz := hwh_pos z qz s ((2 * K_step) ^ N * b0) hs (by positivity) hBz hqz_cube hqz_le
    have hFz_le1 : (∫⁻ t in euclBall z (8 * Real.sqrt (n : ℝ) * s),
        ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hfw_fin (lintegral_mono_set hBz))
        (by positivity)).trans hfw_le1
    have hcf_le : c_f * s ≤ (2 * K_step) ^ N * b0 := by
      have h1 : c_f * s ≤ b0 := le_max_right _ _
      have h2 : 1 ≤ (2 * K_step) ^ N := one_le_pow₀ (by linarith)
      nlinarith [hb0_ge1]
    refine hwhz.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le _))
    have hbr : (2 * K_step) ^ N * b0 + c_f * (s *
        (∫⁻ t in euclBall z (8 * Real.sqrt (n : ℝ) * s),
          ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ))) ≤
        2 * ((2 * K_step) ^ N * b0) := by
      have hmul1 : c_f * (s * (∫⁻ t in euclBall z (8 * Real.sqrt (n : ℝ) * s),
          ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ))) ≤ c_f * s :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs.le hFz_le1) hcf_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbr (show 0 ≤ C_h by linarith)
    calc C_h * ((2 * K_step) ^ N * b0 + c_f * (s *
            (∫⁻ t in euclBall z (8 * Real.sqrt (n : ℝ) * s),
              ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ))))
        ≤ C_h * (2 * ((2 * K_step) ^ N * b0)) := hmul
      _ = C_tail := by dsimp [C_tail, ksTailConst]; ring
  -- Now prove `w x' ≤ C_H` by the Caffarelli–Cabré Thm. 4.3 blow-up contradiction!
  by_contra hbig; push Not at hbig
  -- Set blow-up constants matching `ksHarnackConst`.
  set η := (1 / 2 : ℝ) ^ (1 / p) / C_h
  have hη_pos : 0 < η := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
  have hη_lt_half : η < 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ (1 / p) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [hCh_ge2, h1]
  set θ0 := (1 - 3 * η / 4) / (1 - η)
  have hθ0_gt1 : 1 < θ0 := (one_lt_div (by linarith)).mpr (by linarith)
  set θ1 := (1 + θ0) / 2
  have hθ1_gt1 : 1 < θ1 := by dsimp [θ1]; linarith
  have hθ1_lt : θ1 < θ0 := by dsimp [θ1]; linarith
  have hθ1_pos : 0 < θ1 := by linarith
  set q_geom := θ1 ^ (-(p / (n : ℝ)))
  have hqg_pos : 0 < q_geom := Real.rpow_pos_of_pos hθ1_pos _
  have hqg_lt1 : q_geom < 1 := by
    dsimp [q_geom]; rw [Real.rpow_neg hθ1_pos.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow hθ1_gt1 (div_pos hp hn_pos))
  set c_r := (4 * C_tail ^ p * s ^ n) ^ (1 / (n : ℝ))
  have hcr_pos : 0 < c_r := by positivity
  have hCH_r1 : 2 * (2 * c_r / s) ^ ((n : ℝ) / p) ≤ C_H :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCH_r2 : 4 * c_f * s / η ≤ C_H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCH_r3 : 2 * (32 * Real.sqrt (n : ℝ) * c_r / (1 - q_geom)) ^ ((n : ℝ) / p) ≤ C_H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Boundedness of `w` on compact `{z | euclNorm z ≤ 7 / 8} ⊂ euclBall 0 1`!
  have hK_eucl : IsCompact { z : Fin n → ℝ | euclNorm z ≤ 7 / 8 } :=
    (isCompact_closedBall (0 : Fin n → ℝ) (7 / 8)).of_isClosed_subset
      (isClosed_le continuous_euclNorm continuous_const) fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_euclNorm z).trans hz
  have heucl_sub : { z : Fin n → ℝ | euclNorm z ≤ 7 / 8 } ⊆ euclBall 0 1 := fun z hz ↦ by
    change euclNorm (z - 0) < 1; rw [sub_zero]; linarith [show euclNorm z ≤ 7 / 8 from hz]
  obtain ⟨W_max, hW_max⟩ := hK_eucl.exists_bound_of_continuousOn (hw_cont.mono heucl_sub)
  have hW_ge : ∀ z, euclNorm z ≤ 7 / 8 → w z ≤ W_max := fun z hz ↦
    (le_abs_self _).trans (hW_max z hz)
  -- Helper: radius `rad M := c_r * (M / 2) ^ (-(p / n))`
  let rad : ℝ → ℝ := fun M ↦ c_r * (M / 2) ^ (-(p / (n : ℝ)))
  have hrad_bound_s : ∀ M : ℝ, C_H ≤ M → rad M ≤ s / 2 := fun M hM ↦ by
    have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) hM
    have h1 : (2 * c_r / s) ^ ((n : ℝ) / p) ≤ M / 2 := by linarith [hCH_r1, hM]
    have h2 : 2 * c_r / s ≤ (M / 2) ^ (p / (n : ℝ)) := by
      have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ p / (n : ℝ))
      have hexp : ((n : ℝ) / p) * (p / (n : ℝ)) = 1 := by field_simp [hp.ne', hn_pos.ne']
      rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_one] at hr
      exact hr
    dsimp [rad]; rw [Real.rpow_neg (by positivity)]
    calc c_r * ((M / 2) ^ (p / (n : ℝ)))⁻¹
        ≤ c_r * (2 * c_r / s)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) hcr_pos.le
      _ = s / 2 := by field_simp [hcr_pos.ne', hs.ne']
  have hsum_dist_ub : ∀ k : ℕ, 8 * Real.sqrt (n : ℝ) * rad (θ1 ^ k * w x') ≤
      (1 / 4 : ℝ) * (1 - q_geom) * q_geom ^ k := fun k ↦ by
    have hwx_pos : 0 < w x' := lt_of_lt_of_le (by linarith) hbig.le
    have h1 : (32 * Real.sqrt (n : ℝ) * c_r / (1 - q_geom)) ^ ((n : ℝ) / p) ≤ w x' / 2 := by
      linarith [hCH_r3, hbig]
    have h2 : 32 * Real.sqrt (n : ℝ) * c_r / (1 - q_geom) ≤ (w x' / 2) ^ (p / (n : ℝ)) := by
      have hpos : 0 ≤ 32 * Real.sqrt (n : ℝ) * c_r / (1 - q_geom) :=
        div_nonneg (by positivity) (sub_nonneg.mpr hqg_lt1.le)
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 (by positivity : 0 ≤ p / (n : ℝ))
      have hexp : ((n : ℝ) / p) * (p / (n : ℝ)) = 1 := by field_simp [hp.ne', hn_pos.ne']
      rw [← Real.rpow_mul hpos, hexp, Real.rpow_one] at hr
      exact hr
    have hrad0 : 8 * Real.sqrt (n : ℝ) * rad (w x') ≤ (1 / 4 : ℝ) * (1 - q_geom) := by
      dsimp [rad]; rw [Real.rpow_neg (by positivity)]
      have hpos : 0 < 32 * Real.sqrt (n : ℝ) * c_r / (1 - q_geom) :=
        div_pos (by positivity) (sub_pos.mpr hqg_lt1)
      have hinv := inv_anti₀ hpos h2
      calc 8 * Real.sqrt (n : ℝ) * (c_r * ((w x' / 2) ^ (p / (n : ℝ)))⁻¹)
          ≤ 8 * Real.sqrt (n : ℝ) * (c_r * (32 * Real.sqrt (n : ℝ) * c_r / (1 - q_geom))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hcr_pos.le) (by positivity)
        _ = (1 / 4 : ℝ) * (1 - q_geom) := by
            field_simp [hsqn_pos.ne', hcr_pos.ne', (sub_pos.mpr hqg_lt1).ne']; ring
    have hradk : rad (θ1 ^ k * w x') = rad (w x') * q_geom ^ k := by
      dsimp [rad, q_geom]
      rw [show θ1 ^ k * w x' / 2 = θ1 ^ k * (w x' / 2) by ring,
        Real.mul_rpow (pow_nonneg hθ1_pos.le k) (by positivity),
        ← Real.rpow_natCast θ1 k, ← Real.rpow_mul hθ1_pos.le,
        mul_comm (k : ℝ), Real.rpow_mul hθ1_pos.le, Real.rpow_natCast]; ring
    rw [hradk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrad0 (pow_nonneg hqg_pos.le k)
  -- Blow-up sequence: `euclNorm x_k ≤ 1/2 + (1/4) * (1 - q_geom^k) < 3/4` and `w x_k ≥ θ1^k w x'`.
  have hwx_pos : 0 < w x' := lt_of_lt_of_le (by linarith) hbig.le
  have hblow : ∀ k : ℕ, ∃ xk : Fin n → ℝ,
      euclNorm xk ≤ 1 / 2 + (1 / 4 : ℝ) * (1 - q_geom ^ k) ∧
      θ1 ^ k * w x' ≤ w xk := by
    intro k; induction k with
    | zero =>
      refine ⟨x', ?_, by simp⟩
      have h : euclNorm x' < 1 / 2 := by simpa [euclBall] using hx'_mem
      simp; linarith
    | succ k ih =>
      obtain ⟨xk, hxk_norm, hxk_lb⟩ := ih
      have hxk_34 : xk ∈ euclBall 0 (3 / 4) := by
        change euclNorm (xk - 0) < 3 / 4; rw [sub_zero]
        have : 0 < q_geom ^ k := pow_pos hqg_pos k
        linarith
      set Mk := w xk
      have hMk_ge : θ1 ^ k * w x' ≤ Mk := hxk_lb
      have hMk_ge_CH : C_H ≤ Mk :=
        hbig.le.trans ((by
          calc w x' = 1 * w x' := (one_mul _).symm
            _ ≤ θ1 ^ k * w x' :=
                mul_le_mul_of_nonneg_right (one_le_pow₀ hθ1_gt1.le) hwx_pos.le
          : w x' ≤ θ1 ^ k * w x').trans hMk_ge)
      have hMk_pos : 0 < Mk := lt_of_lt_of_le (by linarith) hMk_ge_CH
      set rk := rad Mk
      have hrk_pos : 0 < rk := by dsimp [rk, rad]; positivity
      have hrk_le_s2 : rk ≤ s / 2 := hrad_bound_s Mk hMk_ge_CH
      have hrk_le_s : rk ≤ s := by linarith
      have hrk_mono : rk ≤ rad (θ1 ^ k * w x') := by
        dsimp [rk, rad]
        refine mul_le_mul_of_nonneg_left ?_ hcr_pos.le
        exact Real.rpow_le_rpow_of_nonpos
          (div_pos (mul_pos (pow_pos hθ1_pos k) hwx_pos) (by norm_num))
          (by linarith) (neg_nonpos.mpr (div_nonneg hp.le hn_pos.le))
      have hB_rk_sub : euclBall xk (8 * Real.sqrt (n : ℝ) * rk) ⊆
          { z : Fin n → ℝ | euclNorm z ≤ 7 / 8 } := fun z hz ↦ by
        have h1 : euclNorm (z - xk) < 8 * Real.sqrt (n : ℝ) * rk := by simpa [euclBall] using hz
        have h2 : 8 * Real.sqrt (n : ℝ) * rk ≤ 1 / 8 := by
          rw [← h8sqn_s]; exact mul_le_mul_of_nonneg_left hrk_le_s (by positivity)
        have htri : euclNorm z ≤ euclNorm (z - xk) + euclNorm xk := by
          simpa using euclNorm_sub_le z xk 0
        have hxk_lt : euclNorm xk < 3 / 4 := by
          have : euclNorm (xk - 0) < 3 / 4 := hxk_34; rwa [sub_zero] at this
        change euclNorm z ≤ 7 / 8; linarith
      have hB_rk_in_B1 : euclBall xk (8 * Real.sqrt (n : ℝ) * rk) ⊆ euclBall 0 1 :=
        hB_rk_sub.trans heucl_sub
      set Sk := sSup (w '' euclBall xk (8 * Real.sqrt (n : ℝ) * rk))
      have hne_k : (w '' euclBall xk (8 * Real.sqrt (n : ℝ) * rk)).Nonempty :=
        ⟨w xk, xk, mem_euclBall_self (by positivity), rfl⟩
      have hbdd_k : BddAbove (w '' euclBall xk (8 * Real.sqrt (n : ℝ) * rk)) :=
        ⟨W_max, by rintro _ ⟨z, hz, rfl⟩; exact hW_ge z (hB_rk_sub hz)⟩
      have hSk_ge : ∀ z ∈ euclBall xk (8 * Real.sqrt (n : ℝ) * rk), w z ≤ Sk :=
        fun z hz ↦ le_csSup hbdd_k ⟨z, hz, rfl⟩
      have hMk_le_Sk : Mk ≤ Sk := hSk_ge xk (mem_euclBall_self (by positivity))
      -- Measure of `{w ≥ Mk / 2} ∩ centerCube xk rk` is at most `(1 / 2) * rk^n`!
      set Qk := centerCube xk rk
      set S_hi := { z ∈ Qk | Mk / 2 ≤ w z }
      set S_lo := { z ∈ Qk | w z < Mk / 2 }
      have hShi_meas : MeasurableSet S_hi := (measurableSet_centerCube _ _).inter
        (hw_meas measurableSet_Ici)
      have hSlo_meas : MeasurableSet S_lo := (measurableSet_centerCube _ _).inter
        (hw_meas measurableSet_Iio)
      have hQk_sub_s : Qk ⊆ centerCube xk s := centerCube_mono xk hrk_le_s
      have hShi_sub_Qk : S_hi ⊆ Qk := fun _ hz ↦ hz.1
      have hSlo_sub_Qk : S_lo ⊆ Qk := fun _ hz ↦ hz.1
      have hlp_k := hlocal_lp xk hxk_34
      have htail_hi : (volume S_hi).toReal ≤ (1 / 4 : ℝ) * rk ^ n := by
        have hlint_lb : ENNReal.ofReal ((Mk / 2) ^ p) * volume S_hi ≤
            ∫⁻ t in centerCube xk s, ENNReal.ofReal (max (w t) 0 ^ p) := by
          calc ENNReal.ofReal ((Mk / 2) ^ p) * volume S_hi
              = ∫⁻ t in centerCube xk s,
                  S_hi.indicator (fun _ ↦ ENNReal.ofReal ((Mk / 2) ^ p)) t := by
                rw [MeasureTheory.lintegral_indicator hShi_meas, MeasureTheory.setLIntegral_const,
                  Measure.restrict_apply hShi_meas,
                  Set.inter_eq_left.mpr (hShi_sub_Qk.trans hQk_sub_s)]
            _ ≤ ∫⁻ t in centerCube xk s, ENNReal.ofReal (max (w t) 0 ^ p) :=
                lintegral_mono_ae (μ := volume.restrict (centerCube xk s))
                  ((ae_restrict_mem (measurableSet_centerCube _ _)).mono fun t _ ↦ by
                    by_cases ht : t ∈ S_hi
                    · rw [Set.indicator_of_mem ht]
                      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith)
                        (ht.2.trans (le_max_left _ _)) hp.le)
                    · rw [Set.indicator_of_notMem ht]; exact bot_le)
        have hfin_k : (∫⁻ t in centerCube xk s, ENNReal.ofReal (max (w t) 0 ^ p)) ≠ ⊤ := by
          have hub_int : ∫⁻ t in centerCube xk s, ENNReal.ofReal (max (w t) 0 ^ p) ≤
              ENNReal.ofReal (max W_max 0 ^ p) * volume (centerCube xk s) := by
            calc ∫⁻ t in centerCube xk s, ENNReal.ofReal (max (w t) 0 ^ p)
                ≤ ∫⁻ _ in centerCube xk s, ENNReal.ofReal (max W_max 0 ^ p) :=
                  lintegral_mono_ae (μ := volume.restrict (centerCube xk s))
                    ((ae_restrict_mem (measurableSet_centerCube _ _)).mono fun t ht ↦ by
                      have htb : euclNorm t ≤ 7 / 8 := by
                        have h1 : euclNorm (t - xk) < 1 / 8 := by
                          have := centerCube_subset_euclBall_big hn xk hs ht
                          rw [h8sqn_s] at this; simpa [euclBall] using this
                        have h2 : euclNorm xk < 3 / 4 := by simpa [euclBall] using hxk_34
                        have htri : euclNorm t ≤ euclNorm (t - xk) + euclNorm xk := by
                          simpa using euclNorm_sub_le t xk 0
                        linarith
                      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
                        (max_le_max_right 0 (hW_ge t htb)) hp.le))
              _ = ENNReal.ofReal (max W_max 0 ^ p) * volume (centerCube xk s) :=
                  MeasureTheory.setLIntegral_const _ _
          exact (hub_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [volume_centerCube _ hs.le]; exact ENNReal.ofReal_lt_top))).ne
        have hreal := ENNReal.toReal_mono hfin_k hlint_lb
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
        have hlp_pow : (∫⁻ t in centerCube xk s, ENNReal.ofReal (max (w t) 0 ^ p)).toReal ≤
            C_tail ^ p * s ^ n := by
          have hr := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hlp_k hp.le
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one,
            Real.mul_rpow hCtail_pos.le (Real.rpow_nonneg hs.le _),
            ← Real.rpow_mul hs.le, div_mul_cancel₀ _ hp.ne', Real.rpow_natCast] at hr
          exact hr
        have hcr_pow : c_r ^ n = 4 * C_tail ^ p * s ^ n := by
          dsimp [c_r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hn_pos.ne', Real.rpow_one]
        have hrk_pow : rk ^ n = 4 * C_tail ^ p * s ^ n * (Mk / 2) ^ (-p) := by
          dsimp [rk, rad]
          rw [mul_pow, hcr_pow]
          congr 1
          rw [← Real.rpow_natCast ((Mk / 2) ^ (-(p / (n : ℝ)))) n,
            ← Real.rpow_mul (by positivity),
            show -(p / (n : ℝ)) * (n : ℝ) = -p by field_simp [hn_pos.ne']]
        have hcancel : (volume S_hi).toReal ≤ C_tail ^ p * s ^ n * (Mk / 2) ^ (-p) := by
          rw [Real.rpow_neg (by positivity)]
          have h1 : (Mk / 2) ^ p * (volume S_hi).toReal ≤ C_tail ^ p * s ^ n :=
            hreal.trans hlp_pow
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
        linarith [hrk_pow]
      have hSlo_ge : (1 / 2 : ℝ) * rk ^ n ≤ (volume S_lo).toReal := by
        have hSlo_eq : S_lo = Qk \ S_hi := by
          ext z; simp only [S_lo, S_hi, Set.mem_sdiff, mem_ofPred_eq]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, h3⟩ ↦ not_lt_of_ge h3 h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_not_ge fun h3 ↦ h2 ⟨h1, h3⟩⟩
        have hQk_fin : volume Qk < ⊤ := by
          rw [volume_centerCube xk hrk_pos.le]; exact ENNReal.ofReal_lt_top
        have hsum : volume S_lo + volume S_hi = volume Qk := by
          rw [← measure_union (by rw [hSlo_eq]; exact disjoint_sdiff_self_left) hShi_meas,
            hSlo_eq, Set.sdiff_union_of_subset hShi_sub_Qk]
        have hSlo_fin : volume S_lo ≠ ⊤ := ((measure_mono hSlo_sub_Qk).trans_lt hQk_fin).ne
        have hShi_fin : volume S_hi ≠ ⊤ := ((measure_mono hShi_sub_Qk).trans_lt hQk_fin).ne
        have hsum_r : (volume S_lo).toReal + (volume S_hi).toReal = rk ^ n := by
          rw [← ENNReal.toReal_add hSlo_fin hShi_fin, hsum, volume_centerCube xk hrk_pos.le,
            ENNReal.toReal_ofReal (pow_nonneg hrk_pos.le n)]
        nlinarith [htail_hi, hsum_r, pow_nonneg hrk_pos.le n]
      -- Apply `hwh_neg` to `vk := Sk - w` on `centerCube xk rk`!
      have hwh_vk := hwh_neg Sk xk xk rk (Sk - Mk) hrk_pos
        (sub_nonneg.mpr hMk_le_Sk)
        hB_rk_in_B1 (fun z hz ↦ hSk_ge z hz)
        (fun i _ ↦ by dsimp; constructor <;> linarith [hrk_pos]) le_rfl
      have hFk_le1 : (∫⁻ t in euclBall xk (8 * Real.sqrt (n : ℝ) * rk),
          ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤ 1 :=
        (Real.rpow_le_rpow ENNReal.toReal_nonneg
          (ENNReal.toReal_mono hfw_fin (lintegral_mono_set hB_rk_in_B1))
          (by positivity)).trans hfw_le1
      have hSk_sub_pos : 0 ≤ Sk - Mk / 2 := by linarith
      have hvk_lb : (Sk - Mk / 2) * (1 / 2 : ℝ) ^ (1 / p) * rk ^ ((n : ℝ) / p) ≤
          (∫⁻ t in Qk, ENNReal.ofReal (max (Sk - w t) 0 ^ p)).toReal ^ (1 / p) := by
        have hlint : ENNReal.ofReal ((Sk - Mk / 2) ^ p) * volume S_lo ≤
            ∫⁻ t in Qk, ENNReal.ofReal (max (Sk - w t) 0 ^ p) := by
          calc ENNReal.ofReal ((Sk - Mk / 2) ^ p) * volume S_lo
              = ∫⁻ t in Qk, S_lo.indicator (fun _ ↦ ENNReal.ofReal ((Sk - Mk / 2) ^ p)) t := by
                rw [MeasureTheory.lintegral_indicator hSlo_meas, MeasureTheory.setLIntegral_const,
                  Measure.restrict_apply hSlo_meas, Set.inter_eq_left.mpr hSlo_sub_Qk]
            _ ≤ ∫⁻ t in Qk, ENNReal.ofReal (max (Sk - w t) 0 ^ p) :=
                lintegral_mono_ae (μ := volume.restrict Qk)
                  ((ae_restrict_mem (measurableSet_centerCube _ _)).mono fun t _ ↦ by
                    by_cases ht : t ∈ S_lo
                    · rw [Set.indicator_of_mem ht]
                      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hSk_sub_pos
                        ((by linarith [ht.2] : Sk - Mk / 2 ≤ Sk - w t).trans (le_max_left _ _))
                        hp.le)
                    · rw [Set.indicator_of_notMem ht]; exact bot_le)
        have hvk_fin : (∫⁻ t in Qk, ENNReal.ofReal (max (Sk - w t) 0 ^ p)) ≠ ⊤ := by
          have hub_int : ∫⁻ t in Qk, ENNReal.ofReal (max (Sk - w t) 0 ^ p) ≤
              ENNReal.ofReal (max Sk 0 ^ p) * volume Qk := by
            calc ∫⁻ t in Qk, ENNReal.ofReal (max (Sk - w t) 0 ^ p)
                ≤ ∫⁻ _ in Qk, ENNReal.ofReal (max Sk 0 ^ p) :=
                  lintegral_mono_ae (μ := volume.restrict Qk)
                    ((ae_restrict_mem (measurableSet_centerCube _ _)).mono fun t ht ↦
                      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
                        (max_le_max_right 0 (by linarith [hw_nn t (hB_rk_in_B1
                          (centerCube_subset_euclBall_big hn xk hrk_pos ht))])) hp.le))
              _ = ENNReal.ofReal (max Sk 0 ^ p) * volume Qk := MeasureTheory.setLIntegral_const _ _
          exact (hub_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [volume_centerCube xk hrk_pos.le]; exact ENNReal.ofReal_lt_top))).ne
        have hreal := ENNReal.toReal_mono hvk_fin hlint
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hSk_sub_pos p)] at hreal
        have h2 : (Sk - Mk / 2) ^ p * ((1 / 2 : ℝ) * rk ^ n) ≤
            (∫⁻ t in Qk, ENNReal.ofReal (max (Sk - w t) 0 ^ p)).toReal :=
          (mul_le_mul_of_nonneg_left hSlo_ge (Real.rpow_nonneg hSk_sub_pos p)).trans hreal
        have hrt := Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg hSk_sub_pos p) (by positivity))
          h2 (by positivity : 0 ≤ 1 / p)
        rw [Real.mul_rpow (Real.rpow_nonneg hSk_sub_pos p) (by positivity),
          Real.mul_rpow (by norm_num) (pow_nonneg hrk_pos.le n),
          ← Real.rpow_mul hSk_sub_pos, mul_one_div_cancel hp.ne', Real.rpow_one,
          ← Real.rpow_natCast rk n, ← Real.rpow_mul hrk_pos.le, mul_one_div, ← mul_assoc] at hrt
        exact hrt
      have hwh_ub : C_h * ((Sk - Mk) + c_f * (rk *
          (∫⁻ t in euclBall xk (8 * Real.sqrt (n : ℝ) * rk),
            ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ)))) * rk ^ ((n : ℝ) / p) ≤
          C_h * ((Sk - Mk) + c_f * rk) * rk ^ ((n : ℝ) / p) := by
        have h1 : rk * (∫⁻ t in euclBall xk (8 * Real.sqrt (n : ℝ) * rk),
            ENNReal.ofReal (max (fw t) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤ rk :=
          mul_le_of_le_one_right hrk_pos.le hFk_le1
        have h2 := add_le_add (le_refl (Sk - Mk)) (mul_le_mul_of_nonneg_left h1 hcf_pos.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by linarith)) (Real.rpow_nonneg hrk_pos.le _)
      have hcomb := hvk_lb.trans (hwh_vk.trans hwh_ub)
      have hcancel := le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hrk_pos _)
      have hη_ineq : η * (Sk - Mk / 2) ≤ (Sk - Mk) + c_f * rk := by
        have h1 : η * (Sk - Mk / 2) = (Sk - Mk / 2) * (1 / 2 : ℝ) ^ (1 / p) / C_h := by
          dsimp [η]; field_simp [(by linarith : 0 < C_h).ne']
        rw [h1, div_le_iff₀ (by linarith)]; linarith
      have hcf_rk_ub : c_f * rk ≤ (η / 4) * Mk :=
        calc c_f * rk ≤ c_f * s := mul_le_mul_of_nonneg_left hrk_le_s hcf_pos.le
          _ = (η / 4) * (4 * c_f * s / η) := by field_simp [hη_pos.ne']
          _ ≤ (η / 4) * C_H := mul_le_mul_of_nonneg_left hCH_r2 (by positivity)
          _ ≤ (η / 4) * Mk := mul_le_mul_of_nonneg_left hMk_ge_CH (by positivity)
      have hSk_lb : θ0 * Mk ≤ Sk := by
        have h1 : (1 - 3 * η / 4) * Mk ≤ (1 - η) * Sk := by linarith
        dsimp [θ0]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
      have hlt_sup : θ1 * Mk < Sk := (mul_lt_mul_of_pos_right hθ1_lt hMk_pos).trans_le hSk_lb
      obtain ⟨_, ⟨xk1, hxk1_mem, rfl⟩, hxk1_gt⟩ := exists_lt_of_lt_csSup hne_k hlt_sup
      refine ⟨xk1, ?_, ?_⟩
      · have hdist : euclNorm (xk1 - xk) < 8 * Real.sqrt (n : ℝ) * rk := by
          simpa [euclBall] using hxk1_mem
        have htri : euclNorm xk1 ≤ euclNorm (xk1 - xk) + euclNorm xk := by
          simpa using euclNorm_sub_le xk1 xk 0
        have hrad_k := hsum_dist_ub k
        have hstep_k : 8 * Real.sqrt (n : ℝ) * rk ≤ (1 / 4 : ℝ) * (1 - q_geom) * q_geom ^ k := by
          have : 8 * Real.sqrt (n : ℝ) * rk ≤ 8 * Real.sqrt (n : ℝ) * rad (θ1 ^ k * w x') :=
            mul_le_mul_of_nonneg_left hrk_mono (by positivity)
          linarith
        have hpow : 1 - q_geom ^ (k + 1) = (1 - q_geom ^ k) + (1 - q_geom) * q_geom ^ k := by
          rw [pow_succ]; ring
        linarith [htri, hdist, hstep_k, hxk_norm, hpow]
      · calc θ1 ^ (k + 1) * w x' = θ1 * (θ1 ^ k * w x') := by rw [pow_succ']; ring
          _ ≤ θ1 * Mk := mul_le_mul_of_nonneg_left hMk_ge hθ1_pos.le
          _ ≤ w xk1 := hxk1_gt.le
  -- Contradiction: `θ1^k * w x' ≤ W_max` for ALL `k : ℕ`, impossible since `θ1 > 1, w x' > 0`!
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hwx_pos
    (lt_of_lt_of_le one_pos (le_max_right W_max 1))) (inv_lt_one_iff₀.mpr (Or.inr hθ1_gt1))
  obtain ⟨xk, hxk_norm, hxk_lb⟩ := hblow k
  have hxk_le : w xk ≤ W_max := hW_ge xk (by
    have : 0 < q_geom ^ k := pow_pos hqg_pos k
    linarith)
  have hlt_w : max W_max 1 < θ1 ^ k * w x' := by
    rw [inv_pow] at hk
    have h1 := mul_lt_mul_of_pos_right hk (pow_pos hθ1_pos k)
    rw [inv_mul_cancel₀ (pow_pos hθ1_pos k).ne'] at h1
    have h2 := mul_lt_mul_of_pos_left h1 (lt_of_lt_of_le one_pos (le_max_right W_max 1))
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ (lt_of_lt_of_le one_pos (le_max_right W_max 1)).ne']
      at h2
    linarith
  linarith [le_max_left W_max 1]

set_option maxHeartbeats 800000 in
-- Chaining + blow-up compose `weak_harnack_centerCube_c2` across local `set` terms.
/-- **Unconditional Full Two-Sided Krylov–Safonov Harnack Inequality (Caffarelli–Cabré Thm. 4.3):**
ZERO `hcube`, ZERO `hshrink`, ZERO `hdiff`, ZERO `hCI`, ZERO smoothness on `A`!
For ANY `n ≥ 1`, `0 < lam ≤ Lam`, `z₀ : Fin n → ℝ`, `R > 0`, measurable (possibly discontinuous)
`lam • 1 ⪯ A(x) ⪯ Lam • 1`, and nonnegative `u ∈ C²(euclBall z₀ R)` solving `tr(A D²u) = f`
with `f ∈ L^n(euclBall z₀ R)`:
**`∀ x ∈ B_{R/2}(z₀), ∀ y ∈ B_{R/2}(z₀), u x ≤ C_H * (u y + R * ‖f‖_{L^n(B_R(z₀))})`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Unconditional full two-sided Krylov-Safonov Harnack inequality"
  (relation := adapted)]
theorem krylov_safonov_full_harnack_c2 (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {z₀ : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (euclBall z₀ R))
    (hgrad : ∀ x ∈ euclBall z₀ R, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall z₀ R))
    (hH_symm : ∀ x ∈ euclBall z₀ R, (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall z₀ R,
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall z₀ R, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall z₀ R, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ euclBall z₀ R, 0 ≤ u x)
    (hu_meas : Measurable u)
    (hpde : ∀ x ∈ euclBall z₀ R, Matrix.trace (A x * H x) = f x)
    (hf_fin : (∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n)) ≠ ⊤) :
    ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
      u x ≤ ksHarnackConst n lam Lam *
        (u y + R * (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ))) := by
  intro x_sup hx_sup y_inf hy_inf
  set F := (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ))
  have hF_nn : 0 ≤ F := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set C_H := ksHarnackConst n lam Lam
  have hCH_ge2 : 2 ≤ C_H := ksHarnackConst_ge_two n lam Lam
  -- Prove `u x_sup ≤ C_H * (u y_inf + R * F + δ)` for every `δ > 0`, then let `δ → 0⁺`.
  suffices hδ_all : ∀ δ > 0, u x_sup ≤ C_H * (u y_inf + R * F + δ) by
    by_contra hlt; push Not at hlt
    set δ := (u x_sup - C_H * (u y_inf + R * F)) / (2 * C_H)
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    have h1 := hδ_all δ hδ
    have h2 : C_H * δ = (u x_sup - C_H * (u y_inf + R * F)) / 2 := by
      dsimp [δ]; field_simp [(by linarith : 0 < C_H).ne']
    linarith
  intro δ hδ
  set a := u y_inf + R * F + δ
  have ha : 0 < a := by
    have h0 : 0 ≤ u y_inf := hu_nn y_inf (by
      have : euclNorm (y_inf - z₀) < R / 2 := by simpa [euclBall] using hy_inf
      change euclNorm (y_inf - z₀) < R; linarith)
    positivity
  -- Rescale `w(z) := u(z₀ + R • z) / a` onto `euclBall 0 1`!
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ z₀ + R • z
  have hΦ_cont : Continuous Φ := continuous_const.add (continuous_id.const_smul R)
  have hΦ_fd : ∀ z, HasFDerivAt Φ (R • ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := fun z ↦ by
    simpa [Φ] using (hasFDerivAt_const (𝕜 := ℝ) z₀ z).add ((hasFDerivAt_id z).const_smul R)
  have hΦ_mem : ∀ z ∈ euclBall 0 1, Φ z ∈ euclBall z₀ R := fun z hz ↦ by
    have hlt : euclNorm z < 1 := by simpa [euclBall] using hz
    change euclNorm (z₀ + R • z - z₀) < R
    rw [add_sub_cancel_left, euclNorm_smul_nonneg hR.le]; nlinarith
  let w : (Fin n → ℝ) → ℝ := fun z ↦ u (Φ z) / a
  let gw : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ (R / a) • g (Φ z)
  let Hw : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun z ↦ (R ^ 2 / a) • H (Φ z)
  let Aw : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun z ↦ A (Φ z)
  let fw : (Fin n → ℝ) → ℝ := fun z ↦ (R ^ 2 / a) * |f (Φ z)|
  have hw_cont : ContinuousOn w (euclBall 0 1) :=
    (hcont.comp hΦ_cont.continuousOn hΦ_mem).div_const a
  have hw_grad : ∀ z ∈ euclBall 0 1, HasFDerivAt w (dotCLM (gw z)) z := fun z hz ↦ by
    have hg1 : HasFDerivAt (fun v ↦ u (Φ v)) (R • dotCLM (g (Φ z))) z := by
      simpa [Function.comp_def] using (hgrad (Φ z) (hΦ_mem z hz)).comp z (hΦ_fd z)
    exact ((hg1.const_mul a⁻¹).congr_fderiv (by
      ext v; change a⁻¹ * (R * dotProduct (g (Φ z)) v) = dotProduct ((R / a) • g (Φ z)) v
      rw [smul_dotProduct, smul_eq_mul]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by dsimp [w]; ring)
  have hgw_cont : ContinuousOn gw (euclBall 0 1) :=
    (hg_cont.comp hΦ_cont.continuousOn hΦ_mem).const_smul (R / a)
  have hHw_symm : ∀ z ∈ euclBall 0 1, (Hw z).IsSymm := fun z hz ↦
    (hH_symm (Φ z) (hΦ_mem z hz)).smul (R ^ 2 / a)
  have hgw_diff : ∀ z ∈ euclBall 0 1,
      HasFDerivAt gw (Matrix.toLin' (Hw z)).toContinuousLinearMap z := fun z hz ↦ by
    have hg1 : HasFDerivAt (fun v ↦ g (Φ v))
        (R • (Matrix.toLin' (H (Φ z))).toContinuousLinearMap) z := by
      simpa [Function.comp_def] using (hg_diff (Φ z) (hΦ_mem z hz)).comp z (hΦ_fd z)
    exact (hg1.const_smul (R / a)).congr_fderiv (by
      ext v i
      change (R / a) * (R * (H (Φ z)).mulVec v i) = ((R ^ 2 / a) • H (Φ z)).mulVec v i
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring)
  have hAw_lo : ∀ z ∈ euclBall 0 1, (Aw z - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    fun z hz ↦ hA_lo (Φ z) (hΦ_mem z hz)
  have hAw_hi : ∀ z ∈ euclBall 0 1, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - Aw z).PosSemidef :=
    fun z hz ↦ hA_hi (Φ z) (hΦ_mem z hz)
  have hw_nn : ∀ z ∈ euclBall 0 1, 0 ≤ w z :=
    fun z hz ↦ div_nonneg (hu_nn (Φ z) (hΦ_mem z hz)) ha.le
  have hw_meas : Measurable w := (hu_meas.comp hΦ_cont.measurable).div_const a
  have hw_pde : ∀ z ∈ euclBall 0 1, Matrix.trace (Aw z * Hw z) ≤ fw z := fun z hz ↦ by
    dsimp [Aw, Hw, fw]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hpde (Φ z) (hΦ_mem z hz)]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hw_pde_neg : ∀ z ∈ euclBall 0 1, Matrix.trace (Aw z * (-Hw z)) ≤ fw z := fun z hz ↦ by
    dsimp [Aw, Hw, fw]
    rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      hpde (Φ z) (hΦ_mem z hz)]
    have hneg : -f (Φ z) ≤ |f (Φ z)| := neg_le_abs _
    calc -((R ^ 2 / a) * f (Φ z)) = (R ^ 2 / a) * (-f (Φ z)) := by ring
      _ ≤ (R ^ 2 / a) * |f (Φ z)| := mul_le_mul_of_nonneg_left hneg (by positivity)
  -- `L^n` bound on `fw`: `∫⁻_{B_1} (fw)^n = (R / a)^n * ∫⁻_{B_R} |f|^n ≤ 1`!
  have hfw_lint : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)) =
      ENNReal.ofReal ((R / a) ^ n) * ∫⁻ t in euclBall z₀ R, ENNReal.ofReal (|f t| ^ n) := by
    have himg : Φ '' euclBall 0 1 = euclBall z₀ R := by
      ext t; constructor
      · rintro ⟨z, hz, rfl⟩; exact hΦ_mem z hz
      · intro ht
        refine ⟨R⁻¹ • (t - z₀), ?_, by dsimp [Φ]; simp [smul_smul, hR.ne']⟩
        change euclNorm (R⁻¹ • (t - z₀) - 0) < 1; rw [sub_zero]
        rw [euclNorm_smul_nonneg (inv_nonneg.mpr hR.le)]
        have ht' : euclNorm (t - z₀) < R := by simpa [euclBall] using ht
        have := mul_lt_mul_of_pos_left ht' (inv_pos.mpr hR)
        rwa [inv_mul_cancel₀ hR.ne'] at this
    have hinj : InjOn Φ (euclBall 0 1) := fun y₁ _ y₂ _ h ↦
      smul_right_injective _ hR.ne' (add_left_cancel h)
    have hdet : |(R • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = R ^ n := by
      change |(R • LinearMap.id (R := ℝ) (M := Fin n → ℝ)).det| = R ^ n
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
        abs_of_pos (pow_pos hR n)]
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
      (measurableSet_euclBall 0 1) (fun z _ ↦ (hΦ_fd z).hasFDerivWithinAt) hinj
      (fun t ↦ ENNReal.ofReal (|f t| ^ n))
    rw [himg] at hcov; simp_rw [hdet] at hcov
    rw [hcov, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    dsimp [fw]; rw [max_eq_left (by positivity), mul_pow, div_pow, div_pow,
      show (R ^ 2) ^ n = R ^ n * R ^ n by rw [← pow_mul, show 2 * n = n + n by omega, pow_add]]
    ring
  have hfw_fin : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)) ≠ ⊤ := by
    rw [hfw_lint]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin
  have hfw_le1 : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)).toReal ^
      (1 / (n : ℝ)) ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hfw_lint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast (R / a) n, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    calc (R / a) * F = (R * F) / a := by ring
      _ ≤ 1 := (div_le_one ha).mpr (by
          dsimp [a]; linarith [hu_nn y_inf (by
            have : euclNorm (y_inf - z₀) < R / 2 := by simpa [euclBall] using hy_inf
            change euclNorm (y_inf - z₀) < R; linarith)])
  -- Rescaled anchor points `x', y' ∈ euclBall 0 (1 / 2)` with `w y' ≤ 1`.
  let x' := R⁻¹ • (x_sup - z₀)
  let y' := R⁻¹ • (y_inf - z₀)
  have hx'_mem : x' ∈ euclBall 0 (1 / 2) := by
    change euclNorm (R⁻¹ • (x_sup - z₀) - 0) < 1 / 2; rw [sub_zero]
    rw [euclNorm_smul_nonneg (inv_nonneg.mpr hR.le)]
    have h1 : euclNorm (x_sup - z₀) < R / 2 := by simpa [euclBall] using hx_sup
    have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hR)
    have heq : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
    linarith
  have hy'_mem : y' ∈ euclBall 0 (1 / 2) := by
    change euclNorm (R⁻¹ • (y_inf - z₀) - 0) < 1 / 2; rw [sub_zero]
    rw [euclNorm_smul_nonneg (inv_nonneg.mpr hR.le)]
    have h1 : euclNorm (y_inf - z₀) < R / 2 := by simpa [euclBall] using hy_inf
    have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hR)
    have heq : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
    linarith
  have hwy' : w y' ≤ 1 := by
    have hΦy : Φ y' = y_inf := by dsimp [Φ, y']; simp [smul_smul, hR.ne']
    dsimp [w]; rw [hΦy, div_le_one ha]; dsimp [a]; linarith [mul_nonneg hR.le hF_nn]
  have hwx' := ks_full_harnack_unit_ball_core hn hlam hll hw_cont hw_nn hw_meas
    hfw_fin hfw_le1 hx'_mem hy'_mem hwy'
    (fun c q s b hs hb hB hq hql ↦
      weak_harnack_centerCube_c2 hn hlam hll hs hb
        (hw_cont.mono hB) (fun t ht ↦ hw_grad t (hB ht)) (hgw_cont.mono hB)
        (fun t ht ↦ hHw_symm t (hB ht)) (fun t ht ↦ hgw_diff t (hB ht))
        (fun t ht ↦ hAw_lo t (hB ht)) (fun t ht ↦ hAw_hi t (hB ht))
        (fun t ht ↦ hw_nn t (hB ht)) hw_meas hq hql (fun t ht ↦ hw_pde t (hB ht))
        ((lintegral_mono_set hB).trans_lt hfw_fin.lt_top).ne)
    (fun S c q s b hs hb hB hSle hq hql ↦
      weak_harnack_centerCube_c2 hn hlam hll hs hb
        (c := c) (x₀ := q) (u := fun z ↦ S - w z) (g := fun z ↦ -gw z)
        (H := fun z ↦ -Hw z) (A := Aw) (f := fw)
        (continuousOn_const.sub (hw_cont.mono hB))
        (fun z hz ↦ ((hasFDerivAt_const (𝕜 := ℝ) S z).sub (hw_grad z (hB hz))).congr_fderiv
          (by ext v; change 0 - dotProduct (gw z) v = dotProduct (-gw z) v
              rw [zero_sub, neg_dotProduct]))
        (hgw_cont.mono hB).neg (fun z hz ↦ (hHw_symm z (hB hz)).neg)
        (fun z hz ↦ (hgw_diff z (hB hz)).neg.congr_fderiv (by ext v i; simp [Matrix.toLin'_apply]))
        (fun z hz ↦ hAw_lo z (hB hz)) (fun z hz ↦ hAw_hi z (hB hz))
        (fun z hz ↦ sub_nonneg.mpr (hSle z hz)) (measurable_const.sub hw_meas)
        hq hql (fun z hz ↦ hw_pde_neg z (hB hz))
        ((lintegral_mono_set hB).trans_lt hfw_fin.lt_top).ne)
  have hΦx : Φ x' = x_sup := by dsimp [Φ, x']; simp [smul_smul, hR.ne']
  rw [show w x' = u x_sup / a by dsimp [w]; rw [hΦx]] at hwx'
  exact (div_le_iff₀ ha).mp hwx'

/-- **Unconditional Bounded-Below Non-Divergence Liouville Theorem:**
any entire `C²` solution of `tr(A(x) D²u(x)) = 0` on `ℝⁿ` (with measurable, possibly discontinuous
uniformly elliptic `lam • 1 ⪯ A(x) ⪯ Lam • 1`) that is bounded below is constant!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Liouville theorem for bounded-below solutions of non-divergence elliptic PDEs"
  (relation := adapted)]
theorem krylov_safonov_liouville_bddBelow_c2 (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam)
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hcont : Continuous u)
    (hgrad : ∀ x : Fin n → ℝ, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : Continuous g)
    (hH_symm : ∀ x : Fin n → ℝ, (H x).IsSymm)
    (hg_diff : ∀ x : Fin n → ℝ, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x : Fin n → ℝ, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x : Fin n → ℝ, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_meas : Measurable u)
    (hu_bdd : BddBelow (Set.range u))
    (hpde : ∀ x : Fin n → ℝ, Matrix.trace (A x * H x) = 0) :
    ∀ x y : Fin n → ℝ, u x = u y := by
  set m := sInf (Set.range u)
  have hm_le : ∀ z : Fin n → ℝ, m ≤ u z := fun z ↦ csInf_le hu_bdd ⟨z, rfl⟩
  have hle_m : ∀ x : Fin n → ℝ, u x ≤ m := fun x ↦ by
    by_contra hlt; push Not at hlt
    set C_H := ksHarnackConst n lam Lam
    have hCH_pos : 0 < C_H := lt_of_lt_of_le (by norm_num) (ksHarnackConst_ge_two n lam Lam)
    set δ := (u x - m) / (2 * C_H)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    obtain ⟨_, ⟨y, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty u)
      (by linarith : m < m + δ)
    set R := 2 * (euclNorm x + euclNorm y + 1)
    have hR : 0 < R := by positivity [euclNorm_nonneg x, euclNorm_nonneg y]
    have hx_mem : x ∈ euclBall 0 (R / 2) := by
      change euclNorm (x - 0) < R / 2; simp only [sub_zero]; dsimp [R]
      linarith [euclNorm_nonneg y]
    have hy_mem : y ∈ euclBall 0 (R / 2) := by
      change euclNorm (y - 0) < R / 2; simp only [sub_zero]; dsimp [R]
      linarith [euclNorm_nonneg x]
    have hh := krylov_safonov_full_harnack_c2 hn hlam hll hR (z₀ := 0)
      (u := fun z ↦ u z - m) (g := g) (H := H) (A := A) (f := fun _ ↦ 0)
      (hcont.sub continuous_const).continuousOn
      (fun z _ ↦ (hgrad z).sub_const m)
      hg_cont.continuousOn (fun z _ ↦ hH_symm z) (fun z _ ↦ hg_diff z)
      (fun z _ ↦ hA_lo z) (fun z _ ↦ hA_hi z)
      (fun z _ ↦ sub_nonneg.mpr (hm_le z))
      (hu_meas.sub measurable_const)
      (fun z _ ↦ hpde z) (by simp [zero_pow hn.ne']) x hx_mem y hy_mem
    have h0 : (∫⁻ _ in euclBall (0 : Fin n → ℝ) R, ENNReal.ofReal (|(0 : ℝ)| ^ n)).toReal ^
        (1 / (n : ℝ)) = 0 := by
      simp [zero_pow hn.ne', Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]
    rw [h0, mul_zero, add_zero] at hh
    have hmul : C_H * δ = (u x - m) / 2 := by dsimp [δ]; field_simp [hCH_pos.ne']
    have h1 : C_H * (u y - m) < C_H * δ := mul_lt_mul_of_pos_left (by linarith) hCH_pos
    have hlt' : u x - m < (u x - m) / 2 := (hh.trans_lt h1).trans_eq hmul
    linarith
  intro x y; linarith [hm_le x, hle_m x, hm_le y, hle_m y]

/-- **Explicit Uniform Pointwise Interior `C^{0,α}` Hölder Continuity (Caffarelli–Cabré Thm.
4.3 ⇒ Prop. 4.10):**
exponent `α := ksFullHolderAlpha n lam Lam ∈ (0, 1)` and constant
`C_pt := ksFullHolderConst n lam Lam > 0` depend **ONLY** on `(n, lam, Lam)`!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Explicit uniform pointwise interior C^{0,alpha} Holder continuity"
  (relation := adapted)]
theorem krylov_safonov_pointwise_holder_c2 (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {z₀ : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (euclBall z₀ R))
    (hgrad : ∀ x ∈ euclBall z₀ R, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall z₀ R))
    (hH_symm : ∀ x ∈ euclBall z₀ R, (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall z₀ R,
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall z₀ R, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall z₀ R, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_meas : Measurable u)
    (hu_bdd_lo : BddBelow (u '' euclBall z₀ R))
    (hu_bdd_hi : BddAbove (u '' euclBall z₀ R))
    (hpde : ∀ x ∈ euclBall z₀ R, Matrix.trace (A x * H x) = f x)
    (hf_fin : (∫⁻ x in euclBall z₀ R, ENNReal.ofReal (|f x| ^ n)) ≠ ⊤) :
    let α := ksFullHolderAlpha n lam Lam
    let C_pt := ksFullHolderConst n lam Lam
    let oscR := sSup (u '' euclBall z₀ R) - sInf (u '' euclBall z₀ R)
    let F_R := (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ))
    ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
      |u x - u y| ≤ C_pt * (oscR + R * F_R) * (euclNorm (x - y) / R) ^ α := by
  intro α C_pt oscR F_R x hx y hy
  set C_H := ksHarnackConst n lam Lam
  have hCH_ge2 : 2 ≤ C_H := ksHarnackConst_ge_two n lam Lam
  set θ := 2 / (C_H + 1)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hα0 : 0 < α := ksFullHolderAlpha_pos n lam Lam
  have hα1 : α < 1 := ksFullHolderAlpha_lt_one n lam Lam
  have hgap : 1 - θ < (2 : ℝ) ^ (-α) := by
    have h1 : α * Real.log 2 ≤ -Real.log (1 - θ / 2) :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mp (min_le_right _ _)
    have h2 : Real.log (1 - θ / 2) ≤ -α * Real.log 2 := by linarith
    have h3 : 1 - θ / 2 ≤ (2 : ℝ) ^ (-α) := by
      rw [← Real.exp_log (by linarith : 0 < 1 - θ / 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact Real.exp_le_exp.mpr h2
    linarith
  have hF_nn : 0 ≤ F_R := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hoscR_nn : 0 ≤ oscR := by
    have h1 : sInf (u '' euclBall z₀ R) ≤ u z₀ := csInf_le hu_bdd_lo ⟨z₀, mem_euclBall_self hR, rfl⟩
    have h2 : u z₀ ≤ sSup (u '' euclBall z₀ R) := le_csSup hu_bdd_hi ⟨z₀, mem_euclBall_self hR, rfl⟩
    dsimp [oscR]; linarith
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (ksFullHolderConst_pos n lam Lam).le
      (add_nonneg hoscR_nn (mul_nonneg hR.le hF_nn)))
      (Real.rpow_nonneg (div_nonneg (euclNorm_nonneg _) hR.le) _)
  have hd_pos : 0 < euclNorm (x - y) := lt_of_le_of_ne (euclNorm_nonneg _) fun hz ↦
    hxy (sub_eq_zero.mp ((euclSq_eq_zero_iff (x - y)).mp (by rw [← euclNorm_sq, ← hz]; ring)))
  set Rh := R / 2
  have hRh : 0 < Rh := by positivity
  -- Apply `holder_osc_continuous_decay` on `euclBall x (R / 2) ⊆ euclBall z₀ R`.
  have hsub_Rh : euclBall x Rh ⊆ euclBall z₀ R := fun w hw ↦ by
    have h1 : euclNorm (w - x) < R / 2 := by simpa [euclBall, Rh] using hw
    have h2 : euclNorm (x - z₀) < R / 2 := by simpa [euclBall] using hx
    have htri := euclNorm_sub_le w x z₀
    change euclNorm (w - z₀) < R; linarith
  have hosc_bound : ∀ r ∈ Ioc 0 Rh,
      sSup (u '' euclBall x r) - sInf (u '' euclBall x r) ≤
        ((2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))) *
          (oscR + R * F_R) * (r / Rh) ^ α := by
    set ω : ℝ → ℝ := fun r ↦ sSup (u '' euclBall x r) - sInf (u '' euclBall x r)
    have hmono : MonotoneOn ω (Ioc 0 Rh) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
      have hsub1 : euclBall x r₁ ⊆ euclBall x r₂ := fun w hw ↦
        (by simpa [euclBall] using hw : euclNorm (w - x) < r₁).trans_le hle
      have hsub2 : euclBall x r₂ ⊆ euclBall z₀ R := fun w hw ↦
        hsub_Rh ((by simpa [euclBall] using hw : euclNorm (w - x) < r₂).trans_le hr₂.2)
      have hne1 : (u '' euclBall x r₁).Nonempty := ⟨u x, x, mem_euclBall_self hr₁.1, rfl⟩
      have h1 := csSup_le_csSup (hu_bdd_hi.mono (Set.image_mono hsub2)) hne1 (Set.image_mono hsub1)
      have h2 := csInf_le_csInf (hu_bdd_lo.mono (Set.image_mono hsub2)) hne1 (Set.image_mono hsub1)
      dsimp [ω]; linarith
    have hshrink : ∀ r ∈ Ioc 0 Rh, ω (r / 2) ≤ (1 - θ) * ω r + (2 * F_R) * r := fun r hr ↦ by
      have hsub_r : euclBall x r ⊆ euclBall z₀ R := fun w hw ↦
        hsub_Rh ((by simpa [euclBall] using hw : euclNorm (w - x) < r).trans_le hr.2)
      have hne_r : (u '' euclBall x r).Nonempty := ⟨u x, x, mem_euclBall_self hr.1, rfl⟩
      have hne_h : (u '' euclBall x (r / 2)).Nonempty :=
        ⟨u x, x, mem_euclBall_self (by linarith [hr.1]), rfl⟩
      have hbl := hu_bdd_lo.mono (Set.image_mono hsub_r)
      have hbh := hu_bdd_hi.mono (Set.image_mono hsub_r)
      set m_r := sInf (u '' euclBall x r)
      set M_r := sSup (u '' euclBall x r)
      set m' := sInf (u '' euclBall x (r / 2))
      set M' := sSup (u '' euclBall x (r / 2))
      have hFr : (∫⁻ w in euclBall x r, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ)) ≤ F_R :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg
          (ENNReal.toReal_mono hf_fin (lintegral_mono_set hsub_r)) (by positivity)
      have h1_all : ∀ a ∈ euclBall x (r / 2), ∀ b ∈ euclBall x (r / 2),
          u a - m_r ≤ C_H * (u b - m_r + r * F_R) := fun a ha b hb ↦ by
        have hh := krylov_safonov_full_harnack_c2 hn hlam hll hr.1 (z₀ := x)
          (u := fun w ↦ u w - m_r) (g := g) (H := H) (A := A) (f := f)
          ((hcont.mono hsub_r).sub continuousOn_const)
          (fun w hw ↦ (hgrad w (hsub_r hw)).sub_const m_r)
          (hg_cont.mono hsub_r) (fun w hw ↦ hH_symm w (hsub_r hw))
          (fun w hw ↦ hg_diff w (hsub_r hw))
          (fun w hw ↦ hA_lo w (hsub_r hw)) (fun w hw ↦ hA_hi w (hsub_r hw))
          (fun w hw ↦ sub_nonneg.mpr (csInf_le hbl ⟨w, hw, rfl⟩))
          (hu_meas.sub measurable_const) (fun w hw ↦ hpde w (hsub_r hw))
          ((lintegral_mono_set hsub_r).trans_lt hf_fin.lt_top).ne a ha b hb
        exact hh.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFr hr.1.le)) (by linarith))
      have h2_all : ∀ a ∈ euclBall x (r / 2), ∀ b ∈ euclBall x (r / 2),
          M_r - u a ≤ C_H * (M_r - u b + r * F_R) := fun a ha b hb ↦ by
        have hh := krylov_safonov_full_harnack_c2 hn hlam hll hr.1 (z₀ := x)
          (u := fun w ↦ M_r - u w) (g := fun w ↦ -g w) (H := fun w ↦ -H w) (A := A)
          (f := fun w ↦ -f w)
          (continuousOn_const.sub (hcont.mono hsub_r))
          (fun w hw ↦ ((hasFDerivAt_const (𝕜 := ℝ) M_r w).sub (hgrad w (hsub_r hw))).congr_fderiv
            (by ext v; change 0 - dotProduct (g w) v = dotProduct (-g w) v
                rw [zero_sub, neg_dotProduct]))
          (hg_cont.mono hsub_r).neg (fun w hw ↦ (hH_symm w (hsub_r hw)).neg)
          (fun w hw ↦ (hg_diff w (hsub_r hw)).neg.congr_fderiv
            (by ext v i; simp [Matrix.toLin'_apply]))
          (fun w hw ↦ hA_lo w (hsub_r hw)) (fun w hw ↦ hA_hi w (hsub_r hw))
          (fun w hw ↦ sub_nonneg.mpr (le_csSup hbh ⟨w, hw, rfl⟩))
          (measurable_const.sub hu_meas)
          (fun w hw ↦ by rw [Matrix.mul_neg, Matrix.trace_neg, hpde w (hsub_r hw)])
          (by simpa [abs_neg] using ((lintegral_mono_set hsub_r).trans_lt hf_fin.lt_top).ne)
          a ha b hb
        simp_rw [abs_neg] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFr hr.1.le)) (by linarith))
      have hsup_lo : M' - m_r ≤ C_H * (m' - m_r + r * F_R) := by
        by_contra hlt; push Not at hlt
        set ε := (M' - m_r - C_H * (m' - m_r + r * F_R)) / (2 * (C_H + 1))
        have hε : 0 < ε := div_pos (by linarith) (by linarith)
        obtain ⟨_, ⟨a, ha, rfl⟩, ha_gt⟩ := exists_lt_of_lt_csSup hne_h (by linarith : M' - ε < M')
        obtain ⟨_, ⟨b, hb, rfl⟩, hb_lt⟩ := exists_lt_of_csInf_lt hne_h (by linarith : m' + ε > m')
        have h := h1_all a ha b hb
        have heq : (C_H + 1) * ε = (M' - m_r - C_H * (m' - m_r + r * F_R)) / 2 := by
          dsimp [ε]; field_simp [(by linarith : 0 < C_H + 1).ne']
        nlinarith [h, ha_gt, hb_lt, heq]
      have hinf_hi : M_r - m' ≤ C_H * (M_r - M' + r * F_R) := by
        by_contra hlt; push Not at hlt
        set ε := (M_r - m' - C_H * (M_r - M' + r * F_R)) / (2 * (C_H + 1))
        have hε : 0 < ε := div_pos (by linarith) (by linarith)
        obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ := exists_lt_of_csInf_lt hne_h (by linarith : m' + ε > m')
        obtain ⟨_, ⟨b, hb, rfl⟩, hb_gt⟩ := exists_lt_of_lt_csSup hne_h (by linarith : M' - ε < M')
        have h := h2_all a ha b hb
        have heq : (C_H + 1) * ε = (M_r - m' - C_H * (M_r - M' + r * F_R)) / 2 := by
          dsimp [ε]; field_simp [(by linarith : 0 < C_H + 1).ne']
        nlinarith [h, ha_lt, hb_gt, heq]
      have hsum_ineq : (C_H + 1) * (M' - m') ≤ (C_H - 1) * (M_r - m_r) + 2 * C_H * (r * F_R) := by
        linarith [hsup_lo, hinf_hi]
      have h1_sub : 1 - θ = (C_H - 1) / (C_H + 1) := by
        dsimp [θ]; field_simp [(by linarith : 0 < C_H + 1).ne']; ring
      have hdiv := (le_div_iff₀ (by linarith : 0 < C_H + 1)).mpr (by linarith [hsum_ineq] :
        (M' - m') * (C_H + 1) ≤ (C_H - 1) * (M_r - m_r) + 2 * C_H * (r * F_R))
      have h2_le : 2 * C_H / (C_H + 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      dsimp [ω]; rw [h1_sub]
      calc M' - m' ≤ ((C_H - 1) * (M_r - m_r) + 2 * C_H * (r * F_R)) / (C_H + 1) := hdiv
        _ = (C_H - 1) / (C_H + 1) * (M_r - m_r) + (2 * C_H / (C_H + 1)) * (r * F_R) := by ring
        _ ≤ (C_H - 1) / (C_H + 1) * (M_r - m_r) + 2 * (r * F_R) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right h2_le (mul_nonneg hr.1.le hF_nn))
        _ = (C_H - 1) / (C_H + 1) * (M_r - m_r) + (2 * F_R) * r := by ring
    have hdec := holder_osc_continuous_decay hθ0 hθ1 hα0 hα1 hgap hRh (by positivity) hmono hshrink
    have hωRh_le : ω Rh ≤ oscR := by
      have hne_h : (u '' euclBall x Rh).Nonempty := ⟨u x, x, mem_euclBall_self hRh, rfl⟩
      have h1 := csSup_le_csSup hu_bdd_hi hne_h (Set.image_mono hsub_Rh)
      have h2 := csInf_le_csInf hu_bdd_lo hne_h (Set.image_mono hsub_Rh)
      dsimp [ω, oscR]; linarith
    have hωRh_nn : 0 ≤ ω Rh := by
      have h1 := csInf_le (hu_bdd_lo.mono (Set.image_mono hsub_Rh)) ⟨x, mem_euclBall_self hRh, rfl⟩
      have h2 := le_csSup (hu_bdd_hi.mono (Set.image_mono hsub_Rh)) ⟨x, mem_euclBall_self hRh, rfl⟩
      dsimp [ω]; linarith
    have hden : 0 < (2 : ℝ) ^ (-α) - (1 - θ) := sub_pos.mpr hgap
    set K := max (1 : ℝ) (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))
    have hmax_le : max (ω Rh) ((2 * F_R) * Rh / ((2 : ℝ) ^ (-α) - (1 - θ))) ≤
        K * (oscR + R * F_R) := by
      refine max_le ?_ ?_
      · calc ω Rh = 1 * ω Rh := (one_mul _).symm
          _ ≤ K * (oscR + R * F_R) :=
              mul_le_mul (le_max_left _ _) (by linarith [hωRh_le, mul_nonneg hR.le hF_nn])
                hωRh_nn (le_trans zero_le_one (le_max_left _ _))
      · calc (2 * F_R) * Rh / ((2 : ℝ) ^ (-α) - (1 - θ))
            = (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) * (Rh * F_R) := by ring
          _ ≤ K * (oscR + R * F_R) :=
              mul_le_mul (le_max_right _ _)
                (by dsimp [Rh]; linarith [hoscR_nn, mul_nonneg hR.le hF_nn])
                (mul_nonneg hRh.le hF_nn) (le_trans zero_le_one (le_max_left _ _))
    intro r hr
    calc ω r ≤ ((2 : ℝ) ^ α * max (ω Rh) ((2 * F_R) * Rh / ((2 : ℝ) ^ (-α) - (1 - θ)))) *
            (r / Rh) ^ α := hdec r hr
      _ ≤ ((2 : ℝ) ^ α * (K * (oscR + R * F_R))) * (r / Rh) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity))
            (Real.rpow_nonneg (div_nonneg hr.1.le hRh.le) α)
      _ = ((2 : ℝ) ^ α * K) * (oscR + R * F_R) * (r / Rh) ^ α := by ring
  -- Compare `|u x - u y|` directly against `osc (euclBall x r)`!
  by_cases hlt_Rh : euclNorm (x - y) < Rh
  · -- Take `r := euclNorm (x - y) + ε` and let `ε → 0⁺`!
    suffices hε_all : ∀ ε > 0, euclNorm (x - y) + ε ≤ Rh →
        |u x - u y| ≤ ((2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))) *
          (oscR + R * F_R) * ((euclNorm (x - y) + ε) / Rh) ^ α by
      have hlim_rhs : Tendsto (fun ε : ℝ ↦
          ((2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))) *
            (oscR + R * F_R) * ((euclNorm (x - y) + ε) / Rh) ^ α)
          (𝓝[>] 0) (𝓝 (((2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))) *
            (oscR + R * F_R) * (euclNorm (x - y) / Rh) ^ α)) := by
        have hcont_r : ContinuousAt (fun ε : ℝ ↦ ((euclNorm (x - y) + ε) / Rh) ^ α) 0 := by
          refine (Real.continuousAt_rpow_const _ _ (Or.inl ?_)).comp
            (((continuous_const.add continuous_id).div_const Rh).continuousAt)
          simp only [add_zero, ne_eq, div_eq_zero_iff, not_or]; exact ⟨hd_pos.ne', hRh.ne'⟩
        simpa using (hcont_r.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
      have hle_ev : ∀ᶠ ε in 𝓝[>] 0, |u x - u y| ≤
          ((2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))) *
            (oscR + R * F_R) * ((euclNorm (x - y) + ε) / Rh) ^ α := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt_Rh))] with ε hε1 hε2
        exact hε_all ε hε1 (by linarith [show ε < Rh - euclNorm (x - y) from hε2])
      have h1 := ge_of_tendsto hlim_rhs hle_ev
      have hrat : (euclNorm (x - y) / Rh) ^ α = (2 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α := by
        dsimp [Rh]; rw [show euclNorm (x - y) / (R / 2) = 2 * (euclNorm (x - y) / R) by ring,
          Real.mul_rpow (by norm_num) (div_nonneg hd_pos.le hR.le)]
      rw [hrat] at h1
      calc |u x - u y| ≤ _ := h1
        _ = C_pt * (oscR + R * F_R) * (euclNorm (x - y) / R) ^ α := by
            dsimp [C_pt, ksFullHolderConst]; ring
    intro ε hε hle_Rh
    set r := euclNorm (x - y) + ε
    have hy_in : y ∈ euclBall x r := by
      change euclNorm (y - x) < r
      rw [show y - x = -(x - y) by abel, euclNorm_neg]; linarith
    have hx_in : x ∈ euclBall x r := mem_euclBall_self (by linarith)
    have hsub_r : euclBall x r ⊆ euclBall z₀ R := fun w hw ↦
      hsub_Rh ((by simpa [euclBall] using hw : euclNorm (w - x) < r).trans_le hle_Rh)
    have h1 := csInf_le (hu_bdd_lo.mono (Set.image_mono hsub_r)) ⟨x, hx_in, rfl⟩
    have h2 := le_csSup (hu_bdd_hi.mono (Set.image_mono hsub_r)) ⟨x, hx_in, rfl⟩
    have h3 := csInf_le (hu_bdd_lo.mono (Set.image_mono hsub_r)) ⟨y, hy_in, rfl⟩
    have h4 := le_csSup (hu_bdd_hi.mono (Set.image_mono hsub_r)) ⟨y, hy_in, rfl⟩
    have habs : |u x - u y| ≤ sSup (u '' euclBall x r) - sInf (u '' euclBall x r) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans (hosc_bound r ⟨by linarith, hle_Rh⟩)
  · push Not at hlt_Rh
    have hx_R : x ∈ euclBall z₀ R := by
      have : euclNorm (x - z₀) < R / 2 := by simpa [euclBall] using hx
      change euclNorm (x - z₀) < R; linarith
    have hy_R : y ∈ euclBall z₀ R := by
      have : euclNorm (y - z₀) < R / 2 := by simpa [euclBall] using hy
      change euclNorm (y - z₀) < R; linarith
    have habs : |u x - u y| ≤ oscR := abs_le.mpr
      ⟨by linarith [csInf_le hu_bdd_lo ⟨x, hx_R, rfl⟩, le_csSup hu_bdd_hi ⟨y, hy_R, rfl⟩],
       by linarith [le_csSup hu_bdd_hi ⟨x, hx_R, rfl⟩, csInf_le hu_bdd_lo ⟨y, hy_R, rfl⟩]⟩
    have hrat_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (div_nonneg hd_pos.le hR.le)]
      exact Real.one_le_rpow (by
        have : Rh / R = 1 / 2 := by dsimp [Rh]; field_simp [hR.ne']
        rw [show 2 * (euclNorm (x - y) / R) = euclNorm (x - y) / Rh by dsimp [Rh]; ring]
        exact (one_le_div hRh).mpr hlt_Rh) hα0.le
    have hC1 : 1 ≤ (2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα0.le
      nlinarith [le_max_left (1 : ℝ) (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))]
    have hsum_nn : 0 ≤ oscR + R * F_R := add_nonneg hoscR_nn (mul_nonneg hR.le hF_nn)
    calc |u x - u y| ≤ oscR := habs
      _ ≤ oscR + R * F_R := by linarith [mul_nonneg hR.le hF_nn]
      _ = 1 * (oscR + R * F_R) * 1 := by ring
      _ ≤ ((2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ)))) * (oscR + R * F_R) *
            ((2 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC1 hsum_nn) hrat_ge1 zero_le_one
            (mul_nonneg (by linarith) hsum_nn)
      _ = C_pt * (oscR + R * F_R) * (euclNorm (x - y) / R) ^ α := by
          dsimp [C_pt, ksFullHolderConst]; ring

/-- **Unconditional Sub-`C^{0,α}` Growth Non-Divergence Liouville Theorem:**
for ANY entire `C²` solution `u` of `tr(A(x) D²u(x)) = 0` on `ℝⁿ` (with measurable, possibly
discontinuous uniformly elliptic `lam • 1 ⪯ A(x) ⪯ Lam • 1`) satisfying
`∀ R ≥ 1, osc_{B_R(0)} u ≤ C_u * R ^ β` for some `β < ksFullHolderAlpha n lam Lam`
(in particular, ANY bounded entire solution `β = 0`), **`∀ x y, u x = u y`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Sub-C^{0,alpha} Liouville theorem for non-divergence uniformly elliptic PDEs"
  (relation := adapted)]
theorem krylov_safonov_liouville_c2 (hn : 0 < n) {lam Lam C_u β : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (_hCu : 0 ≤ C_u)
    (hβ_lt : β < ksFullHolderAlpha n lam Lam)
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hcont : Continuous u)
    (hgrad : ∀ x : Fin n → ℝ, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : Continuous g)
    (hH_symm : ∀ x : Fin n → ℝ, (H x).IsSymm)
    (hg_diff : ∀ x : Fin n → ℝ, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x : Fin n → ℝ, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x : Fin n → ℝ, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_meas : Measurable u)
    (hpde : ∀ x : Fin n → ℝ, Matrix.trace (A x * H x) = 0)
    (hgrowth : ∀ R : ℝ, 1 ≤ R →
      sSup (u '' euclBall 0 R) - sInf (u '' euclBall 0 R) ≤ C_u * R ^ β) :
    ∀ x y : Fin n → ℝ, u x = u y := by
  intro x y
  set α := ksFullHolderAlpha n lam Lam
  set C_pt := ksFullHolderConst n lam Lam
  have hCpt_pos : 0 < C_pt := ksFullHolderConst_pos n lam Lam
  have hα0 : 0 < α := ksFullHolderAlpha_pos n lam Lam
  have hlim_zero : Tendsto (fun R : ℝ ↦
      C_pt * C_u * euclNorm (x - y) ^ α * R ^ (β - α)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ ↦ R ^ (β - α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(β - α)) |> fun h ↦ by
        simpa [neg_neg] using h
    simpa using hpow.const_mul (C_pt * C_u * euclNorm (x - y) ^ α)
  have hle_ev : ∀ᶠ R in atTop, |u x - u y| ≤
      C_pt * C_u * euclNorm (x - y) ^ α * R ^ (β - α) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * (euclNorm x + euclNorm y + 1)))]
      with R hR_ge
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR_ge
    have hR : 0 < R := by linarith
    have hR_big : 2 * (euclNorm x + euclNorm y + 1) ≤ R := (le_max_right _ _).trans hR_ge
    have hx_mem : x ∈ euclBall 0 (R / 2) := by
      change euclNorm (x - 0) < R / 2; simp only [sub_zero]; linarith [euclNorm_nonneg y]
    have hy_mem : y ∈ euclBall 0 (R / 2) := by
      change euclNorm (y - 0) < R / 2; simp only [sub_zero]; linarith [euclNorm_nonneg x]
    have hK : IsCompact { z : Fin n → ℝ | euclNorm z ≤ R } :=
      (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset
        (isClosed_le continuous_euclNorm continuous_const) fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_le_euclNorm z).trans hz
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    have hbdd_lo : BddBelow (u '' euclBall 0 R) := ⟨-B, by
      rintro _ ⟨z, hz, rfl⟩
      have h1 := hB z (by simpa [euclBall] using hz : euclNorm z < R).le
      linarith [(abs_le.mp h1).1]⟩
    have hbdd_hi : BddAbove (u '' euclBall 0 R) := ⟨B, by
      rintro _ ⟨z, hz, rfl⟩
      exact (le_abs_self _).trans (hB z (by simpa [euclBall] using hz : euclNorm z < R).le)⟩
    have hpt := krylov_safonov_pointwise_holder_c2 hn hlam hll hR (z₀ := 0)
      hcont.continuousOn (fun z _ ↦ hgrad z) hg_cont.continuousOn
      (fun z _ ↦ hH_symm z) (fun z _ ↦ hg_diff z)
      (fun z _ ↦ hA_lo z) (fun z _ ↦ hA_hi z)
      hu_meas hbdd_lo hbdd_hi (fun z _ ↦ hpde z) (by simp [zero_pow hn.ne']) x hx_mem y hy_mem
    have h0 : (∫⁻ _ in euclBall (0 : Fin n → ℝ) R, ENNReal.ofReal (|(0 : ℝ)| ^ n)).toReal ^
        (1 / (n : ℝ)) = 0 := by
      simp [zero_pow hn.ne', Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]
    rw [h0, mul_zero, add_zero] at hpt
    calc |u x - u y|
        ≤ C_pt * (sSup (u '' euclBall 0 R) - sInf (u '' euclBall 0 R)) *
            (euclNorm (x - y) / R) ^ α := hpt
      _ ≤ C_pt * (C_u * R ^ β) * (euclNorm (x - y) / R) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrowth R hR1) hCpt_pos.le)
            (Real.rpow_nonneg (div_nonneg (euclNorm_nonneg _) hR.le) α)
      _ = C_pt * C_u * euclNorm (x - y) ^ α * R ^ (β - α) := by
          rw [Real.div_rpow (euclNorm_nonneg _) hR.le,
            show C_pt * (C_u * R ^ β) * (euclNorm (x - y) ^ α / R ^ α) =
              C_pt * C_u * euclNorm (x - y) ^ α * (R ^ β / R ^ α) by ring,
            ← Real.rpow_sub hR]
  have habs : |u x - u y| ≤ 0 := ge_of_tendsto hlim_zero hle_ev
  linarith [abs_nonpos_iff.mp habs]

end FullHarnackHolderAndLiouville

/-! ## Section 4: Viscosity Full Harnack, Pointwise `C^{0,α}` Hölder & Liouville Theorems -/

section ViscosityFullHarnackHolderAndLiouville

variable {n : ℕ}

/-- **Translated & Scale-Invariant Viscosity Weak `L^p` Harnack on Centered Cubes:**
wraps `krylov_safonov_weak_harnack_visc` via affine rescaling onto `unitCube n` (zero `C²`!).
Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Theorem 4.8 (Weak Harnack inequality on centered cubes)"]
theorem weak_harnack_centerCube_visc (hn : 0 < n) {lam Lam s b : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hs : 0 < s) (hb : 0 ≤ b)
    {c x₀ : Fin n → ℝ} {u f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall c (8 * Real.sqrt (n : ℝ) * s))))
    (hf_cont : ContinuousOn f (closure (euclBall c (8 * Real.sqrt (n : ℝ) * s))))
    (hsuper : IsPucciViscSuper lam Lam (euclBall c (8 * Real.sqrt (n : ℝ) * s)) u f)
    (hu_nn : ∀ x ∈ closure (euclBall c (8 * Real.sqrt (n : ℝ) * s)), 0 ≤ u x)
    (hu_meas : Measurable u)
    (hx₀ : x₀ ∈ centerCube c s) (hux₀ : u x₀ ≤ b) :
    let p := ksExpP n lam Lam
    let F_n := (∫⁻ x in euclBall c (8 * Real.sqrt (n : ℝ) * s),
      ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ))
    (∫⁻ x in centerCube c s, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p) ≤
      ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s * F_n)) * s ^ ((n : ℝ) / p) := by
  intro p F_n
  have hp : 0 < p := ksExpP_pos hn hlam hll
  have hp_lt := ksExpP_lt_eps hn hlam hll
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ c + s • (y - unitCenter n)
  have hΨ_cont : Continuous Ψ :=
    continuous_const.add ((continuous_id.sub continuous_const).const_smul s)
  have hΨ_fd : ∀ y, HasFDerivAt Ψ (s • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := fun y ↦ by
    have h1 := (hasFDerivAt_id y).sub (hasFDerivAt_const (𝕜 := ℝ) (unitCenter n) y)
    simpa [Ψ] using (hasFDerivAt_const (𝕜 := ℝ) c y).add (h1.const_smul s)
  have hΨ_mem : ∀ y ∈ euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      Ψ y ∈ euclBall c (8 * Real.sqrt (n : ℝ) * s) := fun y hy ↦ by
    have hlt : euclNorm (y - unitCenter n) < 8 * Real.sqrt (n : ℝ) := by simpa [euclBall] using hy
    change euclNorm (c + s • (y - unitCenter n) - c) < 8 * Real.sqrt (n : ℝ) * s
    rw [add_sub_cancel_left, euclNorm_smul_nonneg hs.le]; nlinarith
  have hΨ_cl : ∀ y ∈ closure (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ))),
      Ψ y ∈ closure (euclBall c (8 * Real.sqrt (n : ℝ) * s)) := fun y hy ↦
    (isClosed_closure.preimage hΨ_cont).closure_subset_iff.mpr
      (fun z hz ↦ subset_closure (hΨ_mem z hz)) hy
  have hΨ_inj : InjOn Ψ univ := fun y₁ _ y₂ _ heq ↦ by
    dsimp [Ψ] at heq; exact sub_left_inj.mp (smul_right_injective _ hs.ne' (add_left_cancel heq))
  have hdet : |(s • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = s ^ n := by
    change |(s • LinearMap.id (R := ℝ) (M := Fin n → ℝ)).det| = s ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hs n)]
  let y₀ : Fin n → ℝ := unitCenter n + s⁻¹ • (x₀ - c)
  have hΨy₀ : Ψ y₀ = x₀ := by
    dsimp [Ψ, y₀]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul, add_sub_cancel]
  have hy₀_cube : y₀ ∈ unitCube n := fun i _ ↦ by
    have hi := hx₀ i (mem_univ i)
    have hlo : -1 / 2 ≤ s⁻¹ * (x₀ i - c i) := by
      have := mul_le_mul_of_nonneg_left (show -(s / 2) ≤ x₀ i - c i by linarith [hi.1])
        (inv_nonneg.mpr hs.le)
      have heq : s⁻¹ * -(s / 2) = -1 / 2 := by field_simp [hs.ne']
      linarith
    have hhi : s⁻¹ * (x₀ i - c i) < 1 / 2 := by
      have := mul_lt_mul_of_pos_left (show x₀ i - c i < s / 2 by linarith [hi.2])
        (inv_pos.mpr hs)
      have heq : s⁻¹ * (s / 2) = 1 / 2 := by field_simp [hs.ne']
      linarith
    exact ⟨by dsimp [y₀, unitCenter]; linarith, by dsimp [y₀, unitCenter]; linarith⟩
  have hsuper_v : IsPucciViscSuper lam Lam (euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))
      (fun y ↦ u (Ψ y)) (fun y ↦ s ^ 2 * f (Ψ y)) := by
    have h1 := hsuper.comp_affine hll one_pos hs (c := c - s • unitCenter n)
      (Ω' := euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))
      (fun y hy ↦ by
        have hψ : c - s • unitCenter n + s • y = Ψ y := by
          change c - s • unitCenter n + s • y = c + s • (y - unitCenter n)
          rw [smul_sub]; abel
        rw [hψ]
        exact hΨ_mem y hy)
    simpa [show ∀ y, (c - s • unitCenter n) + s • y = Ψ y from fun y ↦ by
      dsimp [Ψ]; module] using h1
  have hwh := krylov_safonov_weak_harnack_visc hn hlam hll hb hp hp_lt
    (u := fun y ↦ u (Ψ y)) (f := fun y ↦ s ^ 2 * f (Ψ y)) (x₀ := y₀)
    (hcont.comp hΨ_cont.continuousOn hΨ_cl)
    (continuousOn_const.mul (hf_cont.comp hΨ_cont.continuousOn hΨ_cl))
    hsuper_v (fun y hy ↦ hu_nn (Ψ y) (hΨ_cl y hy))
    (hu_meas.comp hΨ_cont.measurable) hy₀_cube (by rw [hΨy₀]; exact hux₀)
  have himg_cube : Ψ '' unitCube n = centerCube c s := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩ i _; have hi := hy i (mem_univ i)
      dsimp [Ψ, unitCenter]; constructor <;> nlinarith [hi.1, hi.2, hs]
    · intro hx; refine ⟨unitCenter n + s⁻¹ • (x - c), fun i _ ↦ ?_, ?_⟩
      · have hi := hx i (mem_univ i)
        have hlo : -1 / 2 ≤ s⁻¹ * (x i - c i) := by
          have := mul_le_mul_of_nonneg_left (show -(s / 2) ≤ x i - c i by linarith [hi.1])
            (inv_nonneg.mpr hs.le)
          have heq : s⁻¹ * -(s / 2) = -1 / 2 := by field_simp [hs.ne']
          linarith
        have hhi : s⁻¹ * (x i - c i) < 1 / 2 := by
          have := mul_lt_mul_of_pos_left (show x i - c i < s / 2 by linarith [hi.2])
            (inv_pos.mpr hs)
          have heq : s⁻¹ * (s / 2) = 1 / 2 := by field_simp [hs.ne']
          linarith
        exact ⟨by dsimp [unitCenter]; linarith, by dsimp [unitCenter]; linarith⟩
      · dsimp [Ψ]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne',
          one_smul, add_sub_cancel]
  have himg_ball : Ψ '' euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)) =
      euclBall c (8 * Real.sqrt (n : ℝ) * s) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hΨ_mem y hy
    · intro hx; refine ⟨unitCenter n + s⁻¹ • (x - c), ?_, ?_⟩
      · change euclNorm (unitCenter n + s⁻¹ • (x - c) - unitCenter n) < _
        rw [add_sub_cancel_left, euclNorm_smul_nonneg (inv_nonneg.mpr hs.le)]
        have ht : euclNorm (x - c) < 8 * Real.sqrt (n : ℝ) * s := by simpa [euclBall] using hx
        have heq : s⁻¹ * (8 * Real.sqrt (n : ℝ) * s) = 8 * Real.sqrt (n : ℝ) := by
          field_simp [hs.ne']
        nlinarith [inv_pos.mpr hs]
      · dsimp [Ψ]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne',
          one_smul, add_sub_cancel]
  have hlint_u : ∫⁻ x in centerCube c s, ENNReal.ofReal (max (u x) 0 ^ p) =
      ENNReal.ofReal (s ^ n) *
        ∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y)) 0 ^ p) := by
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_unitCube n) (fun y _ ↦ (hΨ_fd y).hasFDerivWithinAt)
      (hΨ_inj.mono (subset_univ _))
      (fun x ↦ ENNReal.ofReal (max (u x) 0 ^ p))
    rw [himg_cube] at hcov; simp_rw [hdet] at hcov
    rw [hcov, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hlint_f : ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      ENNReal.ofReal (max (s ^ 2 * f (Ψ y)) 0 ^ n) =
      ENNReal.ofReal (s ^ n) *
        ∫⁻ x in euclBall c (8 * Real.sqrt (n : ℝ) * s), ENNReal.ofReal (max (f x) 0 ^ n) := by
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)))
      (fun y _ ↦ (hΨ_fd y).hasFDerivWithinAt)
      (hΨ_inj.mono (subset_univ _)) (fun x ↦ ENNReal.ofReal (max (f x) 0 ^ n))
    rw [himg_ball] at hcov; simp_rw [hdet] at hcov
    have h1 : ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
        ENNReal.ofReal (max (s ^ 2 * f (Ψ y)) 0 ^ n) =
        ENNReal.ofReal ((s ^ 2) ^ n) *
          ∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
            ENNReal.ofReal (max (f (Ψ y)) 0 ^ n) := by
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 2; rw [mul_max_of_nonneg _ _ (sq_nonneg s), mul_zero]
    rw [h1, hcov, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [show (s ^ 2) ^ n = s ^ n * s ^ n by
      rw [← pow_mul, show 2 * n = n + n by omega, pow_add]]
  have hFu : (∫⁻ x in centerCube c s, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p) =
      s ^ ((n : ℝ) / p) *
        (∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y)) 0 ^ p)).toReal ^ (1 / p) := by
    rw [hlint_u, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le, mul_one_div]
  have hFf : (∫⁻ y in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
      ENNReal.ofReal (max (s ^ 2 * f (Ψ y)) 0 ^ n)).toReal ^ (1 / (n : ℝ)) = s * F_n := by
    rw [hlint_f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le,
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  rw [hFf] at hwh
  rw [hFu]
  calc s ^ ((n : ℝ) / p) *
          (∫⁻ y in unitCube n, ENNReal.ofReal (max (u (Ψ y)) 0 ^ p)).toReal ^ (1 / p)
      ≤ s ^ ((n : ℝ) / p) * (ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s * F_n))) :=
          mul_le_mul_of_nonneg_left hwh.2.2.2 (Real.rpow_nonneg hs.le _)
    _ = ksWeakHarnackC n lam Lam * (b + ksForceC n lam * (s * F_n)) * s ^ ((n : ℝ) / p) := by ring

/-- **Full Two-Sided Viscosity Krylov–Safonov Harnack Inequality (Caffarelli–Cabré Thm. 4.3):**
ZERO `C²` hypothesis, ZERO smoothness on `A`! For ANY nonnegative continuous viscosity solution
`u ∈ S(λ, Λ, f)` on `closure (euclBall z₀ R)` (`f` continuous on `closure (euclBall z₀ R)`):
**`∀ x y ∈ euclBall z₀ (R / 2), u x ≤ ksHarnackConst n lam Lam * (u y + R * ‖f‖_{L^n})`!**
Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Theorem 4.3 (Full Krylov-Safonov Harnack inequality)"]
theorem krylov_safonov_full_harnack_visc (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {z₀ : Fin n → ℝ} {u f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall z₀ R)))
    (hf_cont : ContinuousOn f (closure (euclBall z₀ R)))
    (hsol : IsPucciViscSol lam Lam (euclBall z₀ R) u f)
    (hu_nn : ∀ x ∈ closure (euclBall z₀ R), 0 ≤ u x)
    (hu_meas : Measurable u) :
    ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
      u x ≤ ksHarnackConst n lam Lam *
        (u y + R * (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ))) := by
  intro x_sup hx_sup y_inf hy_inf
  set F := (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ))
  have hF_nn : 0 ≤ F := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set C_H := ksHarnackConst n lam Lam
  have hCH_ge2 : 2 ≤ C_H := ksHarnackConst_ge_two n lam Lam
  have hK : IsCompact (closure (euclBall z₀ R)) :=
    (isCompact_closedBall z₀ R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_euclNorm _).trans (closure_minimal
        (fun z hz ↦ (by simpa [euclBall] using hz : euclNorm (z - z₀) < R).le)
        (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
          continuous_const) hx)
  obtain ⟨M_f, hMf_bd⟩ := hK.exists_bound_of_continuousOn hf_cont
  have hf_fin : (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)) ≠ ⊤ := by
    have h1 : ∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n) ≤
        ∫⁻ _w in euclBall z₀ R, ENNReal.ofReal (max M_f 0 ^ n) :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall z₀ R)).mono fun w hw ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ n)
        have := hMf_bd w (subset_closure hw); rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _))
    rw [setLIntegral_const] at h1
    have hvol : volume (euclBall z₀ R) < ⊤ := by
      have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) z₀
      have hpre : (fun y ↦ z₀ + y) ⁻¹' euclBall z₀ R = euclBall 0 R := by ext y; simp [euclBall]
      rw [← hmp.measure_preimage_emb (measurableEmbedding_addLeft z₀) _, hpre]
      exact volume_euclBall_lt_top R
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)).ne
  suffices hδ_all : ∀ δ > 0, u x_sup ≤ C_H * (u y_inf + R * F + δ) by
    by_contra hlt; push Not at hlt
    set δ := (u x_sup - C_H * (u y_inf + R * F)) / (2 * C_H)
    have h1 := hδ_all δ (div_pos (by linarith) (by linarith))
    have h2 : C_H * δ = (u x_sup - C_H * (u y_inf + R * F)) / 2 := by
      dsimp [δ]; field_simp [(by linarith : 0 < C_H).ne']
    linarith
  intro δ hδ
  set a := u y_inf + R * F + δ
  have ha : 0 < a := by
    have h0 : 0 ≤ u y_inf := hu_nn y_inf (subset_closure (by
      have : euclNorm (y_inf - z₀) < R / 2 := by simpa [euclBall] using hy_inf
      change euclNorm (y_inf - z₀) < R; linarith))
    positivity
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ z₀ + R • z
  have hΦ_cont : Continuous Φ := continuous_const.add (continuous_id.const_smul R)
  have hΦ_fd : ∀ z, HasFDerivAt Φ (R • ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := fun z ↦ by
    simpa [Φ] using (hasFDerivAt_const (𝕜 := ℝ) z₀ z).add ((hasFDerivAt_id z).const_smul R)
  have hΦ_mem : ∀ z ∈ euclBall 0 1, Φ z ∈ euclBall z₀ R := fun z hz ↦ by
    have hlt : euclNorm z < 1 := by simpa [euclBall] using hz
    change euclNorm (z₀ + R • z - z₀) < R
    rw [add_sub_cancel_left, euclNorm_smul_nonneg hR.le]; nlinarith
  have hΦ_cl : ∀ z ∈ closure (euclBall 0 1), Φ z ∈ closure (euclBall z₀ R) := fun z hz ↦
    (isClosed_closure.preimage hΦ_cont).closure_subset_iff.mpr
      (fun t ht ↦ subset_closure (hΦ_mem t ht)) hz
  let w : (Fin n → ℝ) → ℝ := fun z ↦ u (Φ z) / a
  let fw : (Fin n → ℝ) → ℝ := fun z ↦ (R ^ 2 / a) * |f (Φ z)|
  have hw_cont : ContinuousOn w (closure (euclBall 0 1)) :=
    (hcont.comp hΦ_cont.continuousOn hΦ_cl).div_const a
  have hfw_cont : ContinuousOn fw (closure (euclBall 0 1)) :=
    continuousOn_const.mul (hf_cont.comp hΦ_cont.continuousOn hΦ_cl).abs
  have hw_nn : ∀ z ∈ euclBall 0 1, 0 ≤ w z :=
    fun z hz ↦ div_nonneg (hu_nn (Φ z) (subset_closure (hΦ_mem z hz))) ha.le
  have hw_meas : Measurable w := (hu_meas.comp hΦ_cont.measurable).div_const a
  have hw_super : IsPucciViscSuper lam Lam (euclBall 0 1) w fw := by
    have h1 := hsol.2.1.comp_affine hll (inv_pos.mpr ha) hR (c := z₀) hΦ_mem
    intro z hz p H hH hj
    have h0 := h1 z hz p H hH (by simpa [w, Φ, div_eq_inv_mul] using hj)
    have hle : a⁻¹ * R ^ 2 * f (Φ z) ≤ fw z := by
      dsimp [fw]; rw [show a⁻¹ * R ^ 2 = R ^ 2 / a by ring]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    exact h0.trans hle
  have hw_neg_super : IsPucciViscSuper lam Lam (euclBall 0 1) (-w) fw := by
    have hneg := hsol.2.2.neg_super hll
    have h1 := hneg.comp_affine hll (inv_pos.mpr ha) hR (c := z₀) hΦ_mem
    intro z hz p H hH hj
    have h0 := h1 z hz p H hH (by
      have : (fun y ↦ a⁻¹ * (-u) (z₀ + R • y)) = -w := funext fun y ↦ by
        simp [w, Φ, div_eq_inv_mul]
      rwa [this])
    have hle : a⁻¹ * R ^ 2 * (-f (Φ z)) ≤ fw z := by
      dsimp [fw]; rw [show a⁻¹ * R ^ 2 = R ^ 2 / a by ring]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
    exact h0.trans hle
  have hfw_lint : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)) =
      ENNReal.ofReal ((R / a) ^ n) * ∫⁻ t in euclBall z₀ R, ENNReal.ofReal (|f t| ^ n) := by
    have himg : Φ '' euclBall 0 1 = euclBall z₀ R := by
      ext t; constructor
      · rintro ⟨z, hz, rfl⟩; exact hΦ_mem z hz
      · intro ht; refine ⟨R⁻¹ • (t - z₀), ?_, by dsimp [Φ]; simp [smul_smul, hR.ne']⟩
        change euclNorm (R⁻¹ • (t - z₀) - 0) < 1; rw [sub_zero]
        rw [euclNorm_smul_nonneg (inv_nonneg.mpr hR.le)]
        have ht' : euclNorm (t - z₀) < R := by simpa [euclBall] using ht
        have := mul_lt_mul_of_pos_left ht' (inv_pos.mpr hR)
        rwa [inv_mul_cancel₀ hR.ne'] at this
    have hinj : InjOn Φ (euclBall 0 1) := fun y₁ _ y₂ _ h ↦
      smul_right_injective _ hR.ne' (add_left_cancel h)
    have hdet : |(R • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = R ^ n := by
      change |(R • LinearMap.id (R := ℝ) (M := Fin n → ℝ)).det| = R ^ n
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
        abs_of_pos (pow_pos hR n)]
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
      (measurableSet_euclBall 0 1) (fun z _ ↦ (hΦ_fd z).hasFDerivWithinAt) hinj
      (fun t ↦ ENNReal.ofReal (|f t| ^ n))
    rw [himg] at hcov; simp_rw [hdet] at hcov
    rw [hcov, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    dsimp [fw]; rw [max_eq_left (by positivity), mul_pow, div_pow, div_pow,
      show (R ^ 2) ^ n = R ^ n * R ^ n by rw [← pow_mul, show 2 * n = n + n by omega, pow_add]]
    ring
  have hfw_fin : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)) ≠ ⊤ := by
    rw [hfw_lint]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin
  have hfw_le1 : (∫⁻ z in euclBall 0 1, ENNReal.ofReal (max (fw z) 0 ^ n)).toReal ^
      (1 / (n : ℝ)) ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hfw_lint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast (R / a) n, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    calc (R / a) * F = (R * F) / a := by ring
      _ ≤ 1 := (div_le_one ha).mpr (by
          dsimp [a]; linarith [hu_nn y_inf (subset_closure (by
            have : euclNorm (y_inf - z₀) < R / 2 := by simpa [euclBall] using hy_inf
            change euclNorm (y_inf - z₀) < R; linarith))])
  let x' := R⁻¹ • (x_sup - z₀)
  let y' := R⁻¹ • (y_inf - z₀)
  have hx'_mem : x' ∈ euclBall 0 (1 / 2) := by
    change euclNorm (R⁻¹ • (x_sup - z₀) - 0) < 1 / 2; rw [sub_zero]
    rw [euclNorm_smul_nonneg (inv_nonneg.mpr hR.le)]
    have h1 : euclNorm (x_sup - z₀) < R / 2 := by simpa [euclBall] using hx_sup
    have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hR)
    have heq : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
    linarith
  have hy'_mem : y' ∈ euclBall 0 (1 / 2) := by
    change euclNorm (R⁻¹ • (y_inf - z₀) - 0) < 1 / 2; rw [sub_zero]
    rw [euclNorm_smul_nonneg (inv_nonneg.mpr hR.le)]
    have h1 : euclNorm (y_inf - z₀) < R / 2 := by simpa [euclBall] using hy_inf
    have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hR)
    have heq : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
    linarith
  have hwy' : w y' ≤ 1 := by
    have hΦy : Φ y' = y_inf := by dsimp [Φ, y']; simp [smul_smul, hR.ne']
    dsimp [w]; rw [hΦy, div_le_one ha]; dsimp [a]; linarith [mul_nonneg hR.le hF_nn]
  have hwx' := ks_full_harnack_unit_ball_core hn hlam hll (w := w) (fw := fw)
    (hw_cont.mono subset_closure) hw_nn hw_meas hfw_fin hfw_le1 hx'_mem hy'_mem hwy'
    (fun c q s b hs hb hB hq hql ↦
      weak_harnack_centerCube_visc hn hlam hll hs hb
        (hw_cont.mono (closure_mono hB)) (hfw_cont.mono (closure_mono hB))
        (fun t ht p H hH hj ↦ hw_super t (hB ht) p H hH hj)
        (fun t ht ↦ div_nonneg (hu_nn (Φ t) (hΦ_cl t (closure_mono hB ht))) ha.le)
        hw_meas hq hql)
    (fun S c q s b hs hb hB hSle hq hql ↦
      weak_harnack_centerCube_visc hn hlam hll hs hb
        (continuousOn_const.sub (hw_cont.mono (closure_mono hB)))
        (hfw_cont.mono (closure_mono hB))
        (by
          have h1 := hw_neg_super.sub_const (-S)
          have heq_f : (fun z ↦ (-w) z - -S) = fun z ↦ S - w z := funext fun z ↦ by
            simp [Pi.neg_apply]; ring
          rw [heq_f] at h1
          exact fun t ht p H hH hj ↦ h1 t (hB ht) p H hH hj)
        (fun t ht ↦ by
          have : ∀ z ∈ closure (euclBall c (8 * Real.sqrt (n : ℝ) * s)), w z ≤ S := fun z hz ↦ by
            have hcl : euclNorm (z - c) ≤ 8 * Real.sqrt (n : ℝ) * s := closure_minimal
              (fun y hy ↦ (by simpa [euclBall] using hy : euclNorm (y - c) < _).le)
              (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
                continuous_const) hz
            have hlim : Tendsto (fun j : ℕ ↦ c + (1 - 1 / ((j : ℝ) + 2)) • (z - c))
                atTop (𝓝 z) := by
              have h1 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
                tendsto_const_nhds.sub
                  (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                    (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                      change 1 / (((j + 1 : ℕ) : ℝ) + 1) = 1 / ((j : ℝ) + 2)
                      push_cast; ring)
              have h2 := (tendsto_const_nhds (x := c)).add (h1.smul_const (z - c))
              simpa [sub_zero, one_smul, add_sub_cancel] using h2
            have hmem_j : ∀ j : ℕ, c + (1 - 1 / ((j : ℝ) + 2)) • (z - c) ∈
                euclBall c (8 * Real.sqrt (n : ℝ) * s) := fun j ↦ by
              change euclNorm (c + (1 - 1 / ((j : ℝ) + 2)) • (z - c) - c) < _
              rw [add_sub_cancel_left]
              have h1 : 0 < 1 / ((j : ℝ) + 2) := by positivity
              have h2 : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
              rw [euclNorm_smul_nonneg (by linarith)]
              by_cases h0 : euclNorm (z - c) = 0
              · rw [h0, mul_zero]; positivity
              · have := lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm h0); nlinarith
            exact le_of_tendsto (((hw_cont.mono (closure_mono hB)) z hz).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
                (Filter.Eventually.of_forall fun j ↦ subset_closure (hmem_j j))))
              (Filter.Eventually.of_forall fun j ↦ hSle _ (hmem_j j))
          linarith [this t ht])
        (measurable_const.sub hw_meas) hq hql)
  have hΦx : Φ x' = x_sup := by dsimp [Φ, x']; simp [smul_smul, hR.ne']
  rw [show w x' = u x_sup / a by dsimp [w]; rw [hΦx]] at hwx'
  exact (div_le_iff₀ ha).mp hwx'

/-- **Unconditional Bounded-Below Viscosity Liouville Theorem:**
any entire continuous viscosity solution `u ∈ S(λ, Λ, 0)` on `ℝⁿ` that is bounded below is
constant! Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Corollary 4.4 (Liouville theorem for bounded-below solutions)"]
theorem krylov_safonov_liouville_bddBelow_visc (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) {u : (Fin n → ℝ) → ℝ}
    (hcont : Continuous u) (hsol : IsPucciViscSol lam Lam univ u (fun _ ↦ 0))
    (hu_meas : Measurable u) (hu_bdd : BddBelow (Set.range u)) :
    ∀ x y : Fin n → ℝ, u x = u y := by
  set m := sInf (Set.range u)
  have hm_le : ∀ z : Fin n → ℝ, m ≤ u z := fun z ↦ csInf_le hu_bdd ⟨z, rfl⟩
  have hle_m : ∀ x : Fin n → ℝ, u x ≤ m := fun x ↦ by
    by_contra hlt; push Not at hlt
    set C_H := ksHarnackConst n lam Lam
    have hCH_pos : 0 < C_H := lt_of_lt_of_le (by norm_num) (ksHarnackConst_ge_two n lam Lam)
    set δ := (u x - m) / (2 * C_H)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    obtain ⟨_, ⟨y, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty u)
      (by linarith : m < m + δ)
    set R := 2 * (euclNorm x + euclNorm y + 1)
    have hR : 0 < R := by positivity [euclNorm_nonneg x, euclNorm_nonneg y]
    have hx_mem : x ∈ euclBall 0 (R / 2) := by
      change euclNorm (x - 0) < R / 2; simp only [sub_zero]; dsimp [R]
      linarith [euclNorm_nonneg y]
    have hy_mem : y ∈ euclBall 0 (R / 2) := by
      change euclNorm (y - 0) < R / 2; simp only [sub_zero]; dsimp [R]
      linarith [euclNorm_nonneg x]
    have hsol_sub : IsPucciViscSol lam Lam (euclBall 0 R) (fun z ↦ u z - m) (fun _ ↦ 0) :=
      ⟨(hcont.sub continuous_const).continuousOn,
       (fun z _ p H hH hj ↦ hsol.2.1.sub_const m z (mem_univ z) p H hH hj),
       (fun z _ p H hH hj ↦ hsol.2.2 z (mem_univ z) p H hH
         ⟨hH, fun ε hε ↦ (hj.2 ε hε).mono fun t ht ↦ by linarith⟩)⟩
    have hh := krylov_safonov_full_harnack_visc hn hlam hll hR (z₀ := 0)
      (hcont.sub continuous_const).continuousOn continuousOn_const hsol_sub
      (fun z _ ↦ sub_nonneg.mpr (hm_le z)) (hu_meas.sub measurable_const) x hx_mem y hy_mem
    have h0 : (∫⁻ _ in euclBall (0 : Fin n → ℝ) R, ENNReal.ofReal (|(0 : ℝ)| ^ n)).toReal ^
        (1 / (n : ℝ)) = 0 := by
      simp [zero_pow hn.ne', Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]
    rw [h0, mul_zero, add_zero] at hh
    have hmul : C_H * δ = (u x - m) / 2 := by dsimp [δ]; field_simp [hCH_pos.ne']
    have h1 : C_H * (u y - m) < C_H * δ := mul_lt_mul_of_pos_left (by linarith) hCH_pos
    have hlt' : u x - m < (u x - m) / 2 := (hh.trans_lt h1).trans_eq hmul
    linarith
  intro x y; linarith [hm_le x, hle_m x, hm_le y, hle_m y]

/-- **Explicit Uniform Pointwise Interior `C^{0,α}` Hölder Continuity for Viscosity Solutions
(Caffarelli–Cabré Thm. 4.3 ⇒ Prop. 4.10):**
exponent `α := ksFullHolderAlpha n lam Lam ∈ (0, 1)` and constant
`C_pt := ksFullHolderConst n lam Lam > 0` depend **ONLY** on `(n, lam, Lam)`!
Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Proposition 4.10 (Pointwise interior Holder regularity)"]
theorem krylov_safonov_pointwise_holder_visc (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {z₀ : Fin n → ℝ} {u f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall z₀ R)))
    (hf_cont : ContinuousOn f (closure (euclBall z₀ R)))
    (hsol : IsPucciViscSol lam Lam (euclBall z₀ R) u f)
    (hu_meas : Measurable u) :
    ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
      |u x - u y| ≤ ksFullHolderConst n lam Lam *
        ((sSup (u '' euclBall z₀ R) - sInf (u '' euclBall z₀ R)) +
          R * (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ))) *
        (euclNorm (x - y) / R) ^ ksFullHolderAlpha n lam Lam := by
  intro x hx y hy
  have hK : IsCompact (closure (euclBall z₀ R)) :=
    (isCompact_closedBall z₀ R).of_isClosed_subset isClosed_closure fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_euclNorm _).trans (closure_minimal
        (fun w hw ↦ (by simpa [euclBall] using hw : euclNorm (w - z₀) < R).le)
        (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
          continuous_const) hz)
  obtain ⟨M_u, hMu_bd⟩ := hK.exists_bound_of_continuousOn hcont
  have hu_bdd_lo : BddBelow (u '' euclBall z₀ R) :=
    ⟨-M_u, by rintro _ ⟨w, hw, rfl⟩; have := hMu_bd w (subset_closure hw)
              rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).1]⟩
  have hu_bdd_hi : BddAbove (u '' euclBall z₀ R) :=
    ⟨M_u, by rintro _ ⟨w, hw, rfl⟩; have := hMu_bd w (subset_closure hw)
             rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).2]⟩
  obtain ⟨M_f, hMf_bd⟩ := hK.exists_bound_of_continuousOn hf_cont
  have hf_fin : (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)) ≠ ⊤ := by
    have h1 : ∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n) ≤
        ∫⁻ _w in euclBall z₀ R, ENNReal.ofReal (max M_f 0 ^ n) :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_euclBall z₀ R)).mono fun w hw ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ n)
        have := hMf_bd w (subset_closure hw); rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _))
    rw [setLIntegral_const] at h1
    have hvol : volume (euclBall z₀ R) < ⊤ := by
      have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) z₀
      have hpre : (fun t ↦ z₀ + t) ⁻¹' euclBall z₀ R = euclBall 0 R := by ext t; simp [euclBall]
      rw [← hmp.measure_preimage_emb (measurableEmbedding_addLeft z₀) _, hpre]
      exact volume_euclBall_lt_top R
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)).ne
  set C_H := ksHarnackConst n lam Lam
  have hCH_ge2 : 2 ≤ C_H := ksHarnackConst_ge_two n lam Lam
  set θ := 2 / (C_H + 1)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set α := ksFullHolderAlpha n lam Lam
  have hα0 : 0 < α := ksFullHolderAlpha_pos n lam Lam
  have hα1 : α < 1 := ksFullHolderAlpha_lt_one n lam Lam
  have hgap : 1 - θ < (1 / 2 : ℝ) ^ α := by
    have h1 : α ≤ -Real.log (1 - θ / 2) / Real.log 2 := min_le_right _ _
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : Real.log (1 - θ / 2) ≤ α * Real.log (1 / 2) := by
      have := (le_div_iff₀ hlog2).mp h1
      rw [one_div, Real.log_inv]; linarith
    have h3 : 1 - θ / 2 ≤ (1 / 2 : ℝ) ^ α := by
      rw [← Real.exp_log (by linarith : 0 < 1 - θ / 2), Real.rpow_def_of_pos (by norm_num),
        mul_comm]
      exact Real.exp_le_exp.mpr h2
    linarith
  set F_all := (∫⁻ w in euclBall z₀ R, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ))
  have hFall_nn : 0 ≤ F_all := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set ω_R := sSup (u '' euclBall z₀ R) - sInf (u '' euclBall z₀ R)
  have hωR_nn : 0 ≤ ω_R := by
    have h1 := csInf_le hu_bdd_lo ⟨z₀, mem_euclBall_self hR, rfl⟩
    have h2 := le_csSup hu_bdd_hi ⟨z₀, mem_euclBall_self hR, rfl⟩
    dsimp [ω_R]; linarith
  by_cases hxy : euclNorm (x - y) = 0
  · have : x = y := sub_eq_zero.mp ((euclSq_eq_zero_iff _).mp (by
      rw [← euclNorm_sq, hxy, zero_pow two_ne_zero]))
    subst this
    have h0 : euclNorm (0 : Fin n → ℝ) = 0 := by simp [euclNorm, euclSq]
    rw [sub_self, abs_zero, sub_self, h0, zero_div, Real.zero_rpow hα0.ne', mul_zero]
  have hxy_pos : 0 < euclNorm (x - y) := lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm hxy)
  have hx_lt : euclNorm (x - z₀) < R / 2 := by simpa [euclBall] using hx
  have hy_lt : euclNorm (y - z₀) < R / 2 := by simpa [euclBall] using hy
  have hxy_lt_R : euclNorm (x - y) < R := by
    calc euclNorm (x - y) ≤ euclNorm (x - z₀) + euclNorm (z₀ - y) := euclNorm_sub_le x z₀ y
      _ = euclNorm (x - z₀) + euclNorm (y - z₀) := by
          rw [show z₀ - y = -(y - z₀) by abel, euclNorm_neg]
      _ < R := by linarith
  have hball_sub_R : ∀ r ∈ Ioc 0 (R / 2), euclBall x r ⊆ euclBall z₀ R := fun r hr w hw ↦ by
    have h1 : euclNorm (w - x) < r := by simpa [euclBall] using hw
    change euclNorm (w - z₀) < R
    calc euclNorm (w - z₀) ≤ euclNorm (w - x) + euclNorm (x - z₀) := euclNorm_sub_le w x z₀
      _ < R := by linarith [hr.2]
  set ω : ℝ → ℝ := fun r ↦ sSup (u '' euclBall x r) - sInf (u '' euclBall x r)
  have hmono : MonotoneOn ω (Ioc 0 (R / 2)) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have hsub : u '' euclBall x r₁ ⊆ u '' euclBall x r₂ :=
      Set.image_mono fun w hw ↦ (by simpa [euclBall] using hw : euclNorm (w - x) < r₁).trans_le hle
    have hne1 : (u '' euclBall x r₁).Nonempty := ⟨u x, x, mem_euclBall_self hr₁.1, rfl⟩
    dsimp [ω]
    linarith [csSup_le_csSup (hu_bdd_hi.mono (Set.image_mono (hball_sub_R r₂ hr₂))) hne1 hsub,
      csInf_le_csInf (hu_bdd_lo.mono (Set.image_mono (hball_sub_R r₂ hr₂))) hne1 hsub]
  have hshrink : ∀ r ∈ Ioc 0 (R / 2), ω ((1 / 2) * r) ≤ (1 - θ) * ω r + (2 * F_all) * r := by
    intro r hr
    have hBr : euclBall x r ⊆ euclBall z₀ R := hball_sub_R r hr
    have hBr_cl : closure (euclBall x r) ⊆ closure (euclBall z₀ R) := closure_mono hBr
    set m_r := sInf (u '' euclBall x r)
    set M_r := sSup (u '' euclBall x r)
    set m' := sInf (u '' euclBall x (r / 2))
    set M' := sSup (u '' euclBall x (r / 2))
    have hbdd_lo_r := hu_bdd_lo.mono (Set.image_mono hBr)
    have hbdd_hi_r := hu_bdd_hi.mono (Set.image_mono hBr)
    have hm_le : ∀ w ∈ euclBall x r, m_r ≤ u w := fun w hw ↦ csInf_le hbdd_lo_r ⟨w, hw, rfl⟩
    have hM_ge : ∀ w ∈ euclBall x r, u w ≤ M_r := fun w hw ↦ le_csSup hbdd_hi_r ⟨w, hw, rfl⟩
    have hcl_bounds : ∀ w ∈ closure (euclBall x r), m_r ≤ u w ∧ u w ≤ M_r := fun w hw ↦ by
      have hcl : euclNorm (w - x) ≤ r := closure_minimal
        (fun t ht ↦ (by simpa [euclBall] using ht : euclNorm (t - x) < r).le)
        (isClosed_le (continuous_euclNorm.comp (continuous_id.sub continuous_const))
          continuous_const) hw
      have hlim : Tendsto (fun j : ℕ ↦ x + (1 - 1 / ((j : ℝ) + 2)) • (w - x)) atTop (𝓝 w) := by
        have h1 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub
            (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)).congr fun j ↦ by
                change 1 / (((j + 1 : ℕ) : ℝ) + 1) = 1 / ((j : ℝ) + 2)
                push_cast; ring)
        have h2 := (tendsto_const_nhds (x := x)).add (h1.smul_const (w - x))
        simpa [sub_zero, one_smul, add_sub_cancel] using h2
      have hmem_j : ∀ j : ℕ, x + (1 - 1 / ((j : ℝ) + 2)) • (w - x) ∈ euclBall x r := fun j ↦ by
        change euclNorm (x + (1 - 1 / ((j : ℝ) + 2)) • (w - x) - x) < r
        rw [add_sub_cancel_left]
        have h1 : 0 < 1 / ((j : ℝ) + 2) := by positivity
        have h2 : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        rw [euclNorm_smul_nonneg (by linarith)]
        by_cases h0 : euclNorm (w - x) = 0
        · rw [h0, mul_zero]; exact hr.1
        · have := lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm h0); nlinarith
      have ht := ((hcont.mono hBr_cl) w hw).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall fun j ↦ subset_closure (hmem_j j)))
      exact ⟨ge_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ hm_le _ (hmem_j j)),
        le_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ hM_ge _ (hmem_j j))⟩
    have hFr_le : (∫⁻ w in euclBall x r, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ)) ≤
        F_all :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hf_fin (lintegral_mono_set hBr))
        (by positivity)
    have hne_h : (u '' euclBall x (r / 2)).Nonempty :=
      ⟨u x, x, mem_euclBall_self (by linarith [hr.1]), rfl⟩
    have h1_all : ∀ w₁ ∈ euclBall x (r / 2), ∀ w₂ ∈ euclBall x (r / 2),
        u w₁ - m_r ≤ C_H * (u w₂ - m_r + r * F_all) := fun w₁ hw₁ w₂ hw₂ ↦ by
      have hsol1 : IsPucciViscSol lam Lam (euclBall x r) (fun z ↦ u z - m_r) f :=
        ⟨((hcont.mono (subset_closure.trans hBr_cl)).sub continuousOn_const),
         (fun z hz p H hH hj ↦ hsol.2.1.sub_const m_r z (hBr hz) p H hH hj),
         (fun z hz p H hH hj ↦ hsol.2.2 z (hBr hz) p H hH
           ⟨hH, fun ε hε ↦ (hj.2 ε hε).mono fun t ht ↦ by linarith⟩)⟩
      have hh := krylov_safonov_full_harnack_visc hn hlam hll hr.1 (z₀ := x)
        ((hcont.mono hBr_cl).sub continuousOn_const) (hf_cont.mono hBr_cl) hsol1
        (fun z hz ↦ sub_nonneg.mpr (hcl_bounds z hz).1) (hu_meas.sub measurable_const)
        w₁ hw₁ w₂ hw₂
      exact hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFr_le hr.1.le))
        (by linarith))
    have h2_all : ∀ w₁ ∈ euclBall x (r / 2), ∀ w₂ ∈ euclBall x (r / 2),
        M_r - u w₁ ≤ C_H * (M_r - u w₂ + r * F_all) := fun w₁ hw₁ w₂ hw₂ ↦ by
      have hsol2 : IsPucciViscSol lam Lam (euclBall x r) (fun z ↦ M_r - u z) (-f) := by
        refine ⟨continuousOn_const.sub (hcont.mono (subset_closure.trans hBr_cl)), ?_, ?_⟩
        · have hneg := hsol.2.2.neg_super hll
          have hsh := hneg.sub_const (-M_r)
          have heq : (fun z ↦ (-u) z - -M_r) = fun z ↦ M_r - u z := funext fun z ↦ by
            simp [Pi.neg_apply]; ring
          rw [heq] at hsh; exact fun z hz p H hH hj ↦ hsh z (hBr hz) p H hH hj
        · have hneg := hsol.2.1.neg_sub hll
          intro z hz p H hH hj
          exact hneg z (hBr hz) p H hH ⟨hH, fun ε hε ↦ (hj.2 ε hε).mono fun t ht ↦ by
            simp [Pi.neg_apply] at ht ⊢; linarith⟩
      have hh := krylov_safonov_full_harnack_visc hn hlam hll hr.1 (z₀ := x)
        (continuousOn_const.sub (hcont.mono hBr_cl)) (hf_cont.mono hBr_cl).neg hsol2
        (fun z hz ↦ sub_nonneg.mpr (hcl_bounds z hz).2) (measurable_const.sub hu_meas)
        w₁ hw₁ w₂ hw₂
      have heq_f : (∫⁻ w in euclBall x r, ENNReal.ofReal (|(-f) w| ^ n)).toReal ^ (1 / (n : ℝ)) =
          (∫⁻ w in euclBall x r, ENNReal.ofReal (|f w| ^ n)).toReal ^ (1 / (n : ℝ)) := by
        congr 2; exact lintegral_congr fun w ↦ by simp [abs_neg]
      rw [heq_f] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFr_le hr.1.le))
        (by linarith))
    have hM'_ub : M' - m_r ≤ C_H * (m' - m_r + r * F_all) := by
      have h1 : M' - m_r ≤ C_H * (m' - m_r + r * F_all) := by
        suffices ∀ w₂ ∈ euclBall x (r / 2), M' - m_r ≤ C_H * (u w₂ - m_r + r * F_all) by
          by_contra hlt; push Not at hlt
          set δ := ((M' - m_r) - C_H * (m' - m_r + r * F_all)) / (2 * C_H)
          obtain ⟨_, ⟨w₂, hw₂, rfl⟩, hw₂_lt⟩ := exists_lt_of_csInf_lt hne_h
            (by linarith [div_pos (sub_pos.mpr hlt) (by linarith : 0 < 2 * C_H)] : m' < m' + δ)
          have hstep := this w₂ hw₂
          have hmul : C_H * (u w₂ - m_r + r * F_all) ≤
              C_H * (m' + δ - m_r + r * F_all) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have hδ_eq : C_H * δ = ((M' - m_r) - C_H * (m' - m_r + r * F_all)) / 2 := by
            dsimp [δ]; field_simp [(by linarith : 0 < C_H).ne']
          linarith
        intro w₂ hw₂
        have hle : M' ≤ C_H * (u w₂ - m_r + r * F_all) + m_r :=
          csSup_le hne_h (by rintro _ ⟨w₁, hw₁, rfl⟩; linarith [h1_all w₁ hw₁ w₂ hw₂])
        linarith
      exact h1
    have hm'_lb : M_r - m' ≤ C_H * (M_r - M' + r * F_all) := by
      suffices ∀ w₂ ∈ euclBall x (r / 2), M_r - m' ≤ C_H * (M_r - u w₂ + r * F_all) by
        by_contra hlt; push Not at hlt
        set δ := ((M_r - m') - C_H * (M_r - M' + r * F_all)) / (2 * C_H)
        obtain ⟨_, ⟨w₂, hw₂, rfl⟩, hw₂_gt⟩ := exists_lt_of_lt_csSup hne_h
          (by linarith [div_pos (sub_pos.mpr hlt) (by linarith : 0 < 2 * C_H)] : M' - δ < M')
        have hstep := this w₂ hw₂
        have hmul : C_H * (M_r - u w₂ + r * F_all) ≤
            C_H * (M_r - (M' - δ) + r * F_all) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hδ_eq : C_H * δ = ((M_r - m') - C_H * (M_r - M' + r * F_all)) / 2 := by
          dsimp [δ]; field_simp [(by linarith : 0 < C_H).ne']
        linarith
      intro w₂ hw₂
      have hge : M_r - C_H * (M_r - u w₂ + r * F_all) ≤ m' :=
        le_csInf hne_h (by rintro _ ⟨w₁, hw₁, rfl⟩; linarith [h2_all w₁ hw₁ w₂ hw₂])
      linarith
    have hsum : (M_r - m_r) + (M' - m') ≤ C_H * ((M_r - m_r) - (M' - m') + 2 * r * F_all) := by
      linarith [hM'_ub, hm'_lb]
    have h1θ : 1 - θ = (C_H - 1) / (C_H + 1) := by
      dsimp [θ]; field_simp [(by linarith : C_H + 1 ≠ 0)]; ring
    have hdiv : M' - m' ≤ (1 - θ) * (M_r - m_r) + (2 * C_H / (C_H + 1)) * (r * F_all) := by
      rw [h1θ]; rw [show (C_H - 1) / (C_H + 1) * (M_r - m_r) + (2 * C_H / (C_H + 1)) * (r * F_all) =
        ((C_H - 1) * (M_r - m_r) + 2 * C_H * (r * F_all)) / (C_H + 1) by ring]
      rw [le_div_iff₀ (by linarith : 0 < C_H + 1)]; linarith
    have hcoeff : 2 * C_H / (C_H + 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < C_H + 1)]; linarith
    rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
    change M' - m' ≤ (1 - θ) * (M_r - m_r) + (2 * F_all) * r
    have hlast := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hr.1.le hFall_nn)
    linarith [hdiv, hlast]
  have hdec := holder_osc_geom_decay (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hθ0 hθ1 hα0 hα1 hgap
    (half_pos hR) (by positivity : 0 ≤ 2 * F_all) hmono hshrink
  set Rh := R / 2
  have hRh : 0 < Rh := half_pos hR
  have hgap' : 0 < (1 / 2 : ℝ) ^ α - (1 - θ) := sub_pos.mpr hgap
  have h12eq : (1 / 2 : ℝ) ^ (-α) = (2 : ℝ) ^ α := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have h12pos : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have hω_sub : ω Rh ≤ ω_R := by
    have hne_h : (u '' euclBall x Rh).Nonempty :=
      ⟨u x, x, mem_euclBall_self hRh, rfl⟩
    have hsub := Set.image_mono (f := u) (hball_sub_R Rh ⟨hRh, le_rfl⟩)
    dsimp [ω, ω_R]
    linarith [csSup_le_csSup hu_bdd_hi hne_h hsub, csInf_le_csInf hu_bdd_lo hne_h hsub]
  have hmax_le : max (ω Rh) ((2 * F_all) * Rh / ((1 / 2 : ℝ) ^ α - (1 - θ))) ≤
      max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) * (ω_R + R * F_all) := by
    rw [← h12pos]
    refine max_le ?_ ?_
    · calc ω Rh ≤ 1 * (ω_R + R * F_all) := by linarith [mul_nonneg hR.le hFall_nn]
        _ ≤ max 1 (2 / ((1 / 2 : ℝ) ^ α - (1 - θ))) * (ω_R + R * F_all) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [mul_nonneg hR.le hFall_nn])
    · calc (2 * F_all) * Rh / ((1 / 2 : ℝ) ^ α - (1 - θ))
          = (1 / ((1 / 2 : ℝ) ^ α - (1 - θ))) * (R * F_all) := by dsimp [Rh]; ring
        _ ≤ (2 / ((1 / 2 : ℝ) ^ α - (1 - θ))) * (R * F_all) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) hgap'.le) (mul_nonneg hR.le hFall_nn)
        _ ≤ max 1 (2 / ((1 / 2 : ℝ) ^ α - (1 - θ))) * (ω_R + R * F_all) :=
            mul_le_mul (le_max_right _ _) (by linarith) (mul_nonneg hR.le hFall_nn)
              (le_trans zero_le_one (le_max_left _ _))
  by_cases hlt_Rh : euclNorm (x - y) < Rh
  · have hε_all : ∀ ε > 0, euclNorm (x - y) + ε ≤ Rh →
        |u x - u y| ≤ (2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) *
          (ω_R + R * F_all) * ((euclNorm (x - y) + ε) / Rh) ^ α := fun ε hε hle_Rh ↦ by
      set r := euclNorm (x - y) + ε
      have hr_mem : r ∈ Ioc 0 Rh := ⟨by linarith, hle_Rh⟩
      have hx_in : x ∈ euclBall x r := mem_euclBall_self hr_mem.1
      have hy_in : y ∈ euclBall x r := by
        change euclNorm (y - x) < r
        rw [show y - x = -(x - y) by abel, euclNorm_neg]; dsimp [r]; linarith
      have hb_lo := hu_bdd_lo.mono (Set.image_mono (hball_sub_R r hr_mem))
      have hb_hi := hu_bdd_hi.mono (Set.image_mono (hball_sub_R r hr_mem))
      have hux_sub : |u x - u y| ≤ ω r := by
        rw [abs_le]; constructor <;>
          linarith [csInf_le hb_lo ⟨x, hx_in, rfl⟩, le_csSup hb_hi ⟨x, hx_in, rfl⟩,
            csInf_le hb_lo ⟨y, hy_in, rfl⟩, le_csSup hb_hi ⟨y, hy_in, rfl⟩]
      calc |u x - u y| ≤ ω r := hux_sub
        _ ≤ (1 / 2 : ℝ) ^ (-α) *
              max (ω Rh) ((2 * F_all) * Rh / ((1 / 2 : ℝ) ^ α - (1 - θ))) *
              (r / Rh) ^ α := hdec r hr_mem
        _ ≤ (2 : ℝ) ^ α * (max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) * (ω_R + R * F_all)) *
              (r / Rh) ^ α := by
              rw [h12eq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg (by norm_num) α))
                (by positivity)
        _ = (2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) *
              (ω_R + R * F_all) * (r / Rh) ^ α := by ring
    have hlim_rhs : Tendsto (fun ε : ℝ ↦
        (2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) *
          (ω_R + R * F_all) * ((euclNorm (x - y) + ε) / Rh) ^ α) (𝓝[>] 0)
        (𝓝 ((2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) *
          (ω_R + R * F_all) * (euclNorm (x - y) / Rh) ^ α)) := by
      have hcont_r : ContinuousAt (fun ε : ℝ ↦ ((euclNorm (x - y) + ε) / Rh) ^ α) 0 := by
        refine ContinuousAt.rpow_const
          (((continuous_const.add continuous_id).div_const Rh).continuousAt) (Or.inl ?_)
        simp only [add_zero, ne_eq, div_eq_zero_iff, not_or]; exact ⟨hxy_pos.ne', hRh.ne'⟩
      simpa using (hcont_r.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
    have hle_ev : ∀ᶠ ε in 𝓝[>] 0, |u x - u y| ≤
        (2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - θ))) *
          (ω_R + R * F_all) * ((euclNorm (x - y) + ε) / Rh) ^ α := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt_Rh))] with ε hε1 hε2
      exact hε_all ε hε1 (by linarith [show ε < Rh - euclNorm (x - y) from hε2])
    have h1 := ge_of_tendsto hlim_rhs hle_ev
    have hrat : (euclNorm (x - y) / Rh) ^ α = (2 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α := by
      dsimp [Rh]; rw [show euclNorm (x - y) / (R / 2) = 2 * (euclNorm (x - y) / R) by ring,
        Real.mul_rpow (by norm_num) (div_nonneg hxy_pos.le hR.le)]
    rw [hrat] at h1
    calc |u x - u y| ≤ _ := h1
      _ = ksFullHolderConst n lam Lam * (ω_R + R * F_all) * (euclNorm (x - y) / R) ^ α := by
          dsimp [ksFullHolderConst, θ, C_H, α]; ring
  · push Not at hlt_Rh
    have hx_R : x ∈ euclBall z₀ R :=
      hball_sub_R Rh ⟨hRh, le_rfl⟩ (mem_euclBall_self hRh)
    have hy_R : y ∈ euclBall z₀ R :=
      (by simpa [euclBall] using hy : euclNorm (y - z₀) < R / 2).trans (by linarith)
    have hboundR : |u x - u y| ≤ ω_R := by
      rw [abs_le]; constructor <;>
        linarith [csInf_le hu_bdd_lo ⟨x, hx_R, rfl⟩, le_csSup hu_bdd_hi ⟨x, hx_R, rfl⟩,
          csInf_le hu_bdd_lo ⟨y, hy_R, rfl⟩, le_csSup hu_bdd_hi ⟨y, hy_R, rfl⟩]
    have hratio : 1 ≤ (2 * euclNorm (x - y) / R) ^ α := by
      rw [← Real.one_rpow α]
      exact Real.rpow_le_rpow zero_le_one
        (by rw [one_le_div hR]; dsimp [Rh] at hlt_Rh; linarith) hα0.le
    have h2eq : (2 * euclNorm (x - y) / R) ^ α = (2 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α := by
      rw [show 2 * euclNorm (x - y) / R = 2 * (euclNorm (x - y) / R) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have hC_ge2 : (2 : ℝ) ^ α ≤ ksFullHolderConst n lam Lam := by
      dsimp [ksFullHolderConst]
      have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ α := by
        calc (1 : ℝ) = (1 : ℝ) ^ α := (Real.one_rpow _).symm
          _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow zero_le_one (by norm_num) hα0.le
      have h3' : (1 : ℝ) ≤ max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - 2 / (C_H + 1)))) :=
        le_max_left _ _
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
      calc (2 : ℝ) ^ α = 1 * 1 * (2 : ℝ) ^ α := by ring
        _ ≤ (2 : ℝ) ^ α * max 1 (2 / ((2 : ℝ) ^ (-α) - (1 - 2 / (C_H + 1)))) * (2 : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul h2' h3' zero_le_one h2nn) h2nn
    have hmul : 1 ≤ ksFullHolderConst n lam Lam * (euclNorm (x - y) / R) ^ α := by
      calc (1 : ℝ) ≤ (2 * euclNorm (x - y) / R) ^ α := hratio
        _ = (2 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α := h2eq
        _ ≤ ksFullHolderConst n lam Lam * (euclNorm (x - y) / R) ^ α :=
            mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
    calc |u x - u y| ≤ ω_R := hboundR
      _ ≤ ω_R + R * F_all := by linarith [mul_nonneg hR.le hFall_nn]
      _ = 1 * (ω_R + R * F_all) := (one_mul _).symm
      _ ≤ (ksFullHolderConst n lam Lam * (euclNorm (x - y) / R) ^ α) * (ω_R + R * F_all) :=
          mul_le_mul_of_nonneg_right hmul (by linarith [mul_nonneg hR.le hFall_nn])
      _ = ksFullHolderConst n lam Lam * (ω_R + R * F_all) * (euclNorm (x - y) / R) ^ α := by ring

/-- **Unconditional Sub-`C^{0,α}` Growth Viscosity Liouville Theorem:**
if `u ∈ S(λ, Λ, 0)` on all of `ℝⁿ` satisfies `osc_{B_R(0)} u ≤ C_u * R^β` for some
`β < ksFullHolderAlpha n lam Lam` (in particular, any bounded entire viscosity solution),
then `u` is constant! Ref: [caffarellicabre1995]. -/
@[main_result, cite caffarellicabre1995
  "Corollary 4.4 (Liouville theorem under subcritical growth)"]
theorem krylov_safonov_liouville_visc (hn : 0 < n) {lam Lam C_u β : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (_hCu : 0 ≤ C_u)
    (hβ_lt : β < ksFullHolderAlpha n lam Lam) {u : (Fin n → ℝ) → ℝ}
    (hcont : Continuous u) (hsol : IsPucciViscSol lam Lam univ u (fun _ ↦ 0))
    (hu_meas : Measurable u)
    (hgrowth : ∀ R : ℝ, 1 ≤ R →
      sSup (u '' euclBall 0 R) - sInf (u '' euclBall 0 R) ≤ C_u * R ^ β) :
    ∀ x y : Fin n → ℝ, u x = u y := by
  intro x y
  set α := ksFullHolderAlpha n lam Lam
  set C_pt := ksFullHolderConst n lam Lam
  have hCpt_pos : 0 < C_pt := ksFullHolderConst_pos n lam Lam
  have hα0 : 0 < α := ksFullHolderAlpha_pos n lam Lam
  have hlim_zero : Tendsto (fun R : ℝ ↦
      C_pt * C_u * euclNorm (x - y) ^ α * R ^ (β - α)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ ↦ R ^ (β - α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(β - α)) |> fun h ↦ by simpa [neg_neg] using h
    simpa using hpow.const_mul (C_pt * C_u * euclNorm (x - y) ^ α)
  have hle_ev : ∀ᶠ R in atTop, |u x - u y| ≤
      C_pt * C_u * euclNorm (x - y) ^ α * R ^ (β - α) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * (euclNorm x + euclNorm y + 1)))]
      with R hR_ge
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR_ge
    have hR : 0 < R := by linarith
    have hR_big : 2 * (euclNorm x + euclNorm y + 1) ≤ R := (le_max_right _ _).trans hR_ge
    have hx_mem : x ∈ euclBall 0 (R / 2) := by
      change euclNorm (x - 0) < R / 2; simp only [sub_zero]; linarith [euclNorm_nonneg y]
    have hy_mem : y ∈ euclBall 0 (R / 2) := by
      change euclNorm (y - 0) < R / 2; simp only [sub_zero]; linarith [euclNorm_nonneg x]
    have hsol_R : IsPucciViscSol lam Lam (euclBall 0 R) u (fun _ ↦ 0) :=
      ⟨hcont.continuousOn, fun z _ ↦ hsol.2.1 z (mem_univ z), fun z _ ↦ hsol.2.2 z (mem_univ z)⟩
    have hpt := krylov_safonov_pointwise_holder_visc hn hlam hll hR (z₀ := 0)
      hcont.continuousOn continuousOn_const hsol_R hu_meas x hx_mem y hy_mem
    have h0 : (∫⁻ _ in euclBall (0 : Fin n → ℝ) R, ENNReal.ofReal (|(0 : ℝ)| ^ n)).toReal ^
        (1 / (n : ℝ)) = 0 := by
      simp [zero_pow hn.ne', Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]
    rw [h0, mul_zero, add_zero] at hpt
    calc |u x - u y|
        ≤ C_pt * (sSup (u '' euclBall 0 R) - sInf (u '' euclBall 0 R)) *
            (euclNorm (x - y) / R) ^ α := hpt
      _ ≤ C_pt * (C_u * R ^ β) * (euclNorm (x - y) / R) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrowth R hR1) hCpt_pos.le)
            (Real.rpow_nonneg (div_nonneg (euclNorm_nonneg _) hR.le) α)
      _ = C_pt * C_u * euclNorm (x - y) ^ α * R ^ (β - α) := by
          rw [Real.div_rpow (euclNorm_nonneg _) hR.le,
            show C_pt * (C_u * R ^ β) * (euclNorm (x - y) ^ α / R ^ α) =
              C_pt * C_u * euclNorm (x - y) ^ α * (R ^ β / R ^ α) by ring,
            ← Real.rpow_sub hR]
  have habs : |u x - u y| ≤ 0 := ge_of_tendsto hlim_zero hle_ev
  linarith [abs_nonpos_iff.mp habs]

end ViscosityFullHarnackHolderAndLiouville

end OptimizationDynamics.PDE.Viscosity
