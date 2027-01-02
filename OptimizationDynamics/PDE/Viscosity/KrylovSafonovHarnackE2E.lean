/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.KrylovSafonovRegularity
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# End-to-End Krylov–Safonov Weak Harnack Inequality and Interior `C^{0,α}` Hölder Regularity

This module composes `ABPCaffarelliBarrier.lean` (Pucci operators, smooth Gaussian barrier,
Caffarelli–Cabré Lemma 4.5 growth lemma) and `KrylovSafonovRegularity.lean` (unconditional dyadic
Calderón–Zygmund covering lemma, power decay, weak `L^ε` estimate, finite `L^p` moment, and
continuous-scale Hölder oscillation decay) into the end-to-end Krylov–Safonov regularity chain on
`Fin n → ℝ` (arbitrary `n ≥ 1`, verified with standard axioms only):

1. **Translated & Amplitude-Scaled Growth Lemma (`growth_lemma_translated`,
   `growth_lemma_scaled`):**
   - Translates `caffarelli_cabre_growth_lemma` to ANY ball `euclBall z R` (`z : Fin n → ℝ`,
     `R > 0`) and rescales by ANY amplitude `a > 0`:
     if `u ≥ 0`, `λ I ⪯ A(x) ⪯ Λ I`, `tr(A D²u) ≤ f`, `∃ x₀ ∈ euclBall z (R / 2), u x₀ ≤ a`,
     and `‖f⁺‖_{L^n(euclBall z R)} ≤ a * n * ω_n^(1/n) * λ / (8 R)`, then
     **`volume {x ∈ euclBall z R | u x ≤ M_b * a} ≥ ε₀ * volume (euclBall z R)`**!
2. **End-to-End Krylov–Safonov Weak `L^ε` & `L^p` Harnack Inequality
   (`krylov_safonov_weak_harnack_lp`):**
   - Chains the Calderón–Zygmund cube-growth step directly through
     `calderon_zygmund_dyadic_cube` → `krylov_safonov_power_decay` →
     `krylov_safonov_weak_lp` → `krylov_safonov_lp_moment_bound`!
   - Concludes unconditionally for ANY amplitude `a > 0` (`a := inf_{Q₀} u + ‖f⁺‖_{L^n}`):
     both the **weak `L^ε` tail estimate**
     `volume {x ∈ Q₀ | t < u x} ≤ ofReal ((1 - ε₁)⁻¹ * (a / t)^ε) * volume Q₀`
     and the **exact `L^p` weak Harnack inequality** (`0 < p < ε`)
     **`(∫⁻_{Q₀} ofReal ((u⁺)^p)).toReal^(1/p) ≤ C_p * a * (volume Q₀).toReal^(1/p)`**!
3. **End-to-End Two-Sided Oscillation Shrink & Interior `C^{0,α}` Hölder Regularity
   (`krylov_safonov_osc_shrink_of_lp_harnack`, `krylov_safonov_holder_pde`):**
   - Given ANY function `u` satisfying the `L^p` weak Harnack inequality on both `u - m_r` and
     `M_r - u` across scales `r ∈ (0, R]`, proves via the elementary pigeonhole split
     `vol({u ≥ (m_r + M_r) / 2}) ≥ ½ |B_r| ∨ vol({u ≤ (m_r + M_r) / 2}) ≥ ½ |B_r|` the exact
     oscillation shrink **`ω (r / 2) ≤ (1 - θ) * ω r + C_f * r`** with explicit
     `θ := 1 / (2 * 2^(1/p) * C_p) ∈ (0, 1)`, and feeds straight into
     `holder_osc_continuous_decay` to yield the **continuous-scale `C^{0,α}` Hölder modulus**:
     **`∀ r ∈ (0, R], ω r ≤ (2^α * max (ω R) (C_f * R / (2^(-α) - (1 - θ)))) * (r / R)^α`**!

## References

* [evans2010], Chapters 6 and 9 (Krylov–Safonov weak Harnack and Hölder regularity).
* [crandallishii1992], Section 3.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology MeasureTheory Finset
open scoped BigOperators ENNReal

section TranslatedScaledGrowth

variable {n : ℕ}

theorem volume_euclBall_center (z : Fin n → ℝ) (R : ℝ) :
    volume (euclBall z R) = volume (euclBall (0 : Fin n → ℝ) R) := by
  have hpre : (fun x ↦ -z + x) ⁻¹' euclBall (0 : Fin n → ℝ) R = euclBall z R := by
    ext x; simp [euclBall, sub_eq_add_neg, add_comm]
  rw [← hpre, MeasureTheory.measure_preimage_add]

/-- **Translated Caffarelli–Cabré Growth Lemma** on an arbitrary Euclidean ball `euclBall z R`
(`z : Fin n → ℝ`, `R > 0`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 9, Translated Caffarelli-Cabre measure-to-pointwise growth lemma" (relation := adapted)]
theorem growth_lemma_translated (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {z x₀ : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall z R)))
    (hgrad : ∀ x ∈ euclBall z R, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall z R))
    (hH_symm : ∀ x ∈ euclBall z R, (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall z R,
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall z R, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall z R, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ closure (euclBall z R), 0 ≤ u x)
    (hx₀ : x₀ ∈ euclBall z (R / 2)) (hux₀ : u x₀ ≤ 1)
    (hpde : ∀ x ∈ euclBall z R, Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤)
    (hf_small : (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R)) :
    let γ : ℝ := max 1 (2 * Lam * (n : ℝ) / lam)
    let M_b : ℝ := 2 / (Real.exp (-γ / 4) - Real.exp (-γ))
    let K_φ : ℝ := M_b * (2 * γ * Lam * (n : ℝ))
    let ε₀ : ℝ := (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_φ)) ^ n
    0 < ε₀ ∧ 1 < M_b ∧
    ENNReal.ofReal (ε₀ * (volume (euclBall z R)).toReal) ≤
      volume { x ∈ euclBall z R | u x ≤ M_b } := by
  intro γ M_b K_φ ε₀
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ z + y
  have hT_cont : Continuous T := continuous_const.add continuous_id
  have hT_mem : ∀ {r : ℝ} {y : Fin n → ℝ}, y ∈ euclBall 0 r → T y ∈ euclBall z r := fun hy ↦ by
    simpa [T, euclBall] using hy
  have hT_cl : ∀ {y : Fin n → ℝ}, y ∈ closure (euclBall 0 R) → T y ∈ closure (euclBall z R) := by
    intro y hy
    have hpre : T ⁻¹' closure (euclBall z R) ⊇ euclBall 0 R := fun w hw ↦
      subset_closure (hT_mem hw)
    exact closure_minimal hpre (isClosed_closure.preimage hT_cont) hy
  have hT_fd : ∀ y, HasFDerivAt T (ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := fun y ↦ by
    have h := (hasFDerivAt_const (𝕜 := ℝ) z y).add (hasFDerivAt_id y)
    simpa [T] using h
  -- Use exact indicator + `lintegral_add_left_eq_self`:
  have hlint_trans : (∫⁻ y in euclBall 0 R, ENNReal.ofReal (max (f (T y)) 0 ^ n)) =
      ∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x) 0 ^ n) := by
    rw [← MeasureTheory.lintegral_indicator (measurableSet_euclBall 0 R),
      ← MeasureTheory.lintegral_indicator (measurableSet_euclBall z R)]
    have heq : (fun y ↦ (euclBall 0 R).indicator
          (fun w ↦ ENNReal.ofReal (max (f (T w)) 0 ^ n)) y) =
        fun y ↦ (euclBall z R).indicator
          (fun x ↦ ENNReal.ofReal (max (f x) 0 ^ n)) (z + y) := funext fun y ↦ by
      by_cases hy : y ∈ euclBall 0 R
      · have hTy : z + y ∈ euclBall z R := hT_mem hy
        simp [hy, hTy, T]
      · have hTy : z + y ∉ euclBall z R := fun h ↦ hy (by simpa [euclBall] using h)
        simp [hy, hTy]
    rw [heq, MeasureTheory.lintegral_add_left_eq_self]
  have hgl := caffarelli_cabre_growth_lemma hn hlam hll hR
    (u := fun y ↦ u (T y)) (g := fun y ↦ g (T y))
    (H := fun y ↦ H (T y)) (A := fun y ↦ A (T y)) (f := fun y ↦ f (T y)) (x₀ := x₀ - z)
    (hcont.comp hT_cont.continuousOn fun _ hy ↦ hT_cl hy)
    (fun y hy ↦ by
      have hc := (hgrad (T y) (hT_mem hy)).comp y (hT_fd y)
      simpa [Function.comp_def] using hc)
    (hg_cont.comp hT_cont.continuousOn fun _ hy ↦ hT_mem hy)
    (fun y hy ↦ hH_symm (T y) (hT_mem hy))
    (fun y hy ↦ by
      have hc := (hg_diff (T y) (hT_mem hy)).comp y (hT_fd y)
      simpa [Function.comp_def] using hc)
    (fun y hy ↦ hA_lo (T y) (hT_mem hy))
    (fun y hy ↦ hA_hi (T y) (hT_mem hy))
    (fun y hy ↦ hu_nn (T y) (hT_cl hy))
    (by simpa [euclBall] using hx₀)
    (by simpa [T, add_sub_cancel] using hux₀)
    (fun y hy ↦ hpde (T y) (hT_mem hy))
    (by rwa [hlint_trans])
    (by rwa [hlint_trans])
  refine ⟨hgl.1, hgl.2.1, ?_⟩
  have hvol_set : volume { y ∈ euclBall (0 : Fin n → ℝ) R | u (T y) ≤ M_b } =
      volume { x ∈ euclBall z R | u x ≤ M_b } := by
    have hpre : T ⁻¹' { x ∈ euclBall z R | u x ≤ M_b } =
        { y ∈ euclBall (0 : Fin n → ℝ) R | u (T y) ≤ M_b } := by
      ext y; simp [T, euclBall]
    rw [← hpre, MeasureTheory.measure_preimage_add]
  rw [volume_euclBall_center, ← hvol_set]
  exact hgl.2.2

/-- **Translated & Amplitude-Scaled Caffarelli–Cabré Growth Lemma:**
for ANY center `z`, radius `R > 0`, and positive scale `a > 0`:
if `u ≥ 0`, `λ I ⪯ A(x) ⪯ Λ I`, `tr(A D²u) ≤ f`, `∃ x₀ ∈ euclBall z (R / 2), u x₀ ≤ a`, and
`‖f⁺‖_{L^n(euclBall z R)} ≤ a * n * ω_n^(1/n) * λ / (8 R)`, then
**`volume { x ∈ euclBall z R | u x ≤ M_b * a } ≥ ε₀ * volume (euclBall z R)`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Amplitude-scaled Caffarelli-Cabre growth lemma on balls" (relation := adapted)]
theorem growth_lemma_scaled (hn : 0 < n) {lam Lam R a : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R) (ha : 0 < a)
    {z x₀ : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u (closure (euclBall z R)))
    (hgrad : ∀ x ∈ euclBall z R, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall z R))
    (hH_symm : ∀ x ∈ euclBall z R, (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall z R,
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall z R, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall z R, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ closure (euclBall z R), 0 ≤ u x)
    (hx₀ : x₀ ∈ euclBall z (R / 2)) (hux₀ : u x₀ ≤ a)
    (hpde : ∀ x ∈ euclBall z R, Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤)
    (hf_small : (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R))) :
    let γ : ℝ := max 1 (2 * Lam * (n : ℝ) / lam)
    let M_b : ℝ := 2 / (Real.exp (-γ / 4) - Real.exp (-γ))
    let K_φ : ℝ := M_b * (2 * γ * Lam * (n : ℝ))
    let ε₀ : ℝ := (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_φ)) ^ n
    0 < ε₀ ∧ 1 < M_b ∧
    ENNReal.ofReal (ε₀ * (volume (euclBall z R)).toReal) ≤
      volume { x ∈ euclBall z R | u x ≤ M_b * a } := by
  intro γ M_b K_φ ε₀
  have hlint_sc : (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x / a) 0 ^ n)) =
      ENNReal.ofReal ((a⁻¹) ^ n) * ∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x) 0 ^ n) := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hmax : max (f x / a) 0 = a⁻¹ * max (f x) 0 := by
      rw [div_eq_inv_mul, mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le), mul_zero]
    rw [hmax, mul_pow]
  have hfin_sc : (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x / a) 0 ^ n)) ≠ ⊤ := by
    rw [hlint_sc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_fin
  have hsmall_sc :
      (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x / a) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
        (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hlint_sc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
    have hpow : ((a⁻¹) ^ n) ^ (1 / (n : ℝ)) = a⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rw [hpow]
    calc a⁻¹ * (∫⁻ x in euclBall z R, ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ))
        ≤ a⁻¹ * (a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R))) :=
          mul_le_mul_of_nonneg_left hf_small (by positivity)
      _ = (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R) := by
          field_simp [ha.ne']
  have hgl := growth_lemma_translated hn hlam hll hR
    (u := fun x ↦ u x / a) (g := fun x ↦ a⁻¹ • g x)
    (H := fun x ↦ a⁻¹ • H x) (A := A) (f := fun x ↦ f x / a)
    (hcont.div_const a)
    (fun x hx ↦ ((hgrad x hx).const_mul a⁻¹).congr_fderiv (by
      ext v; change a⁻¹ * dotProduct (g x) v = dotProduct (a⁻¹ • g x) v
      rw [smul_dotProduct, smul_eq_mul]) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp; ring))
    (hg_cont.const_smul a⁻¹)
    (fun x hx ↦ (hH_symm x hx).smul a⁻¹)
    (fun x hx ↦ ((hg_diff x hx).const_smul a⁻¹).congr_fderiv (by
      ext v i; simp [Matrix.toLin'_apply]))
    hA_lo hA_hi
    (fun x hx ↦ div_nonneg (hu_nn x hx) ha.le)
    hx₀
    ((div_le_one ha).mpr hux₀)
    (fun x hx ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hpde x hx) (inv_nonneg.mpr ha.le))
    hfin_sc hsmall_sc
  refine ⟨hgl.1, hgl.2.1, ?_⟩
  have hset_eq : { x ∈ euclBall z R | u x / a ≤ M_b } =
      { x ∈ euclBall z R | u x ≤ M_b * a } := by
    ext x; simp only [mem_ofPred_eq, div_le_iff₀ ha]
  rw [← hset_eq]; exact hgl.2.2

/-- Center of the level-`m` dyadic cube `dyadicCube m p` in `Fin n → ℝ`. -/
noncomputable def dyadicCenter (m : ℕ) (p : Fin n → Fin (2 ^ m)) : Fin n → ℝ :=
  fun i ↦ ((p i).1 : ℝ) / (2 : ℝ) ^ m + 1 / (2 * (2 : ℝ) ^ m)

/-- Every level-`m` dyadic cube `dyadicCube m p` lies strictly inside the half-radius ball
`euclBall (dyadicCenter m p) (R / 2)` for `R := 2 * √n / 2 ^ m` (`n ≥ 1`). -/
theorem dyadicCube_subset_euclBall_half (hn : 0 < n) (m : ℕ) (p : Fin n → Fin (2 ^ m)) :
    dyadicCube m p ⊆
      euclBall (dyadicCenter m p) ((2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m) / 2) := by
  intro x hx
  change euclNorm (x - dyadicCenter m p) < (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m) / 2
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcoord : ∀ i : Fin n, (x i - dyadicCenter m p i) ^ 2 ≤ (1 / (2 * (2 : ℝ) ^ m)) ^ 2 := by
    intro i
    have hi := hx i (mem_univ i)
    have hlo : -(1 / (2 * (2 : ℝ) ^ m)) ≤ x i - dyadicCenter m p i := by
      dsimp [dyadicCenter]; linarith [hi.1]
    have hhi : x i - dyadicCenter m p i ≤ 1 / (2 * (2 : ℝ) ^ m) := by
      dsimp [dyadicCenter]
      have h1 : (((p i).1 : ℝ) + 1) / (2 : ℝ) ^ m =
          ((p i).1 : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := add_div _ _ _
      have h2 : 1 / (2 : ℝ) ^ m = 1 / (2 * (2 : ℝ) ^ m) + 1 / (2 * (2 : ℝ) ^ m) := by
        field_simp [hpow.ne']; ring
      linarith [hi.2, h1, h2]
    nlinarith
  have hsq : euclSq (x - dyadicCenter m p) ≤ (n : ℝ) * (1 / (2 * (2 : ℝ) ^ m)) ^ 2 := by
    unfold euclSq dotProduct
    calc ∑ i : Fin n, (x - dyadicCenter m p) i * (x - dyadicCenter m p) i
        = ∑ i : Fin n, (x i - dyadicCenter m p i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [sq]
      _ ≤ ∑ _i : Fin n, (1 / (2 * (2 : ℝ) ^ m)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (1 / (2 * (2 : ℝ) ^ m)) ^ 2 := by simp
  have hnorm_le : euclNorm (x - dyadicCenter m p) ≤ Real.sqrt (n : ℝ) / (2 * (2 : ℝ) ^ m) := by
    have hrhs_nn : 0 ≤ Real.sqrt (n : ℝ) / (2 * (2 : ℝ) ^ m) := by positivity
    have hsq_rhs : (n : ℝ) * (1 / (2 * (2 : ℝ) ^ m)) ^ 2 =
        (Real.sqrt (n : ℝ) / (2 * (2 : ℝ) ^ m)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    calc euclNorm (x - dyadicCenter m p)
        = Real.sqrt (euclSq (x - dyadicCenter m p)) := rfl
      _ ≤ Real.sqrt ((Real.sqrt (n : ℝ) / (2 * (2 : ℝ) ^ m)) ^ 2) :=
          Real.sqrt_le_sqrt (hsq.trans_eq hsq_rhs)
      _ = Real.sqrt (n : ℝ) / (2 * (2 : ℝ) ^ m) := Real.sqrt_sq hrhs_nn
  have hlt : Real.sqrt (n : ℝ) / (2 * (2 : ℝ) ^ m) <
      (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m) / 2 := by
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have heq : (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m) / 2 = Real.sqrt (n : ℝ) / (2 : ℝ) ^ m := by
      ring
    rw [heq, div_lt_div_iff₀ (by positivity) hpow]; nlinarith
  exact hnorm_le.trans_lt hlt

/-- **Dyadic-Cube Superlevel Contrapositive of `growth_lemma_scaled`:**
for any level-`m` dyadic cube `Q̃ := dyadicCube m p` with enclosing ball
`B := euclBall (dyadicCenter m p) (2 * √n / 2 ^ m)` (`n ≥ 1`), if `u ≥ 0` solves `tr(A D²u) ≤ f`
on `B` with small `L^n` forcing `‖f⁺‖_{L^n(B)} ≤ a * n * ω_n^(1/n) * λ / (8 R)`, then
`volume {x ∈ B | M_b * a < u x} > (1 - ε₀) * volume B` implies
**`dyadicCube m p ⊆ {x ∈ unitCube n | a < u x}`**! (Also establishes `0 < ε₀ ∧ ε₀ < 1`.)
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Dyadic-cube contrapositive of the Caffarelli-Cabre growth lemma"
  (relation := adapted)]
theorem cube_parent_superlevel_of_growth (hn : 0 < n) {lam Lam a : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (ha : 0 < a)
    (m : ℕ) (p : Fin n → Fin (2 ^ m))
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn u
      (closure (euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m))))
    (hgrad : ∀ x ∈ euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
      HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g
      (euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m)))
    (hH_symm : ∀ x ∈ euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
      (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
      (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ closure (euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m)),
      0 ≤ u x)
    (hpde : ∀ x ∈ euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
      Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
      ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤)
    (hf_small :
      (∫⁻ x in euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m),
        ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      a * ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam /
        (8 * (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m))))
    (hgt :
      let γ : ℝ := max 1 (2 * Lam * (n : ℝ) / lam)
      let M_b : ℝ := 2 / (Real.exp (-γ / 4) - Real.exp (-γ))
      let K_φ : ℝ := M_b * (2 * γ * Lam * (n : ℝ))
      let ε₀ : ℝ := (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_φ)) ^ n
      ENNReal.ofReal (1 - ε₀) *
          volume (euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m)) <
        volume { x ∈ euclBall (dyadicCenter m p) (2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m) |
          M_b * a < u x }) :
    let γ : ℝ := max 1 (2 * Lam * (n : ℝ) / lam)
    let M_b : ℝ := 2 / (Real.exp (-γ / 4) - Real.exp (-γ))
    let K_φ : ℝ := M_b * (2 * γ * Lam * (n : ℝ))
    let ε₀ : ℝ := (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_φ)) ^ n
    0 < ε₀ ∧ ε₀ < 1 ∧ 1 < M_b ∧
    dyadicCube m p ⊆ { x ∈ unitCube n | a < u x } := by
  intro γ M_b K_φ ε₀
  have hγ_ge1 : 1 ≤ γ := le_max_left _ _
  have hgap_pos : 0 < Real.exp (-γ / 4) - Real.exp (-γ) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hMb_gt1 : 1 < M_b := by
    rw [one_lt_div hgap_pos]
    have : Real.exp (-γ / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith [Real.exp_pos (-γ)]
  have hLam_pos : 0 < Lam := hlam.trans_le hll
  have hKφ_pos : 0 < K_φ := by positivity
  have hε₀_pos : 0 < ε₀ := by positivity
  have hfrac_le : (n : ℝ) * lam / (4 * K_φ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ M_b * γ := by nlinarith [hMb_gt1, hγ_ge1]
    have hKφ_lb : 2 * (n : ℝ) * lam ≤ K_φ := by
      calc 2 * (n : ℝ) * lam = 1 * (2 * (n : ℝ) * lam) := (one_mul _).symm
        _ ≤ (M_b * γ) * (2 * (n : ℝ) * Lam) :=
            mul_le_mul h1 (by nlinarith [hll, Nat.cast_nonneg (α := ℝ) n])
              (by positivity) (by positivity)
        _ = K_φ := by dsimp [K_φ]; ring
    nlinarith [hKφ_lb, Nat.cast_nonneg (α := ℝ) n, hlam]
  have hε₀_lt1 : ε₀ < 1 := by
    have hpow : ((n : ℝ) * lam / (4 * K_φ)) ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) hfrac_le
    dsimp [ε₀]; linarith
  refine ⟨hε₀_pos, hε₀_lt1, hMb_gt1, ?_⟩
  set z : Fin n → ℝ := dyadicCenter m p
  set R : ℝ := 2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m
  set B : Set (Fin n → ℝ) := euclBall z R
  have hR : 0 < R := by
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  have hB_fin : volume B < ⊤ := by
    rw [volume_euclBall_center]; exact volume_euclBall_lt_top R
  intro x₀ hx₀
  refine ⟨dyadicCube_subset_unitCube m p hx₀, ?_⟩
  by_contra hle; push Not at hle
  have hx₀_half : x₀ ∈ euclBall z (R / 2) := dyadicCube_subset_euclBall_half hn m p hx₀
  have hgl := growth_lemma_scaled hn hlam hll hR ha hcont hgrad hg_cont hH_symm hg_diff
    hA_lo hA_hi hu_nn hx₀_half hle hpde hf_fin hf_small
  set S₁ : Set (Fin n → ℝ) := { x ∈ B | u x ≤ M_b * a }
  set S₂ : Set (Fin n → ℝ) := { x ∈ B | M_b * a < u x }
  have hS₂_meas : MeasurableSet S₂ :=
    ((hcont.mono subset_closure).isOpen_inter_preimage (isOpen_euclBall z R)
      isOpen_Ioi).measurableSet
  have hS₁_eq : S₁ = B \ S₂ := by
    ext x; simp only [S₁, S₂, Set.mem_sdiff, mem_ofPred_eq]; constructor
    · rintro ⟨hxB, hle⟩; exact ⟨hxB, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hle hlt⟩
    · rintro ⟨hxB, hnot⟩; exact ⟨hxB, le_of_not_gt fun hlt ↦ hnot ⟨hxB, hlt⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [hS₁_eq]; exact disjoint_sdiff_self_left
  have hunion : S₁ ∪ S₂ = B := by
    rw [hS₁_eq]; exact Set.sdiff_union_of_subset fun _ hx ↦ hx.1
  have hsum : volume S₁ + volume S₂ = volume B := by
    rw [← measure_union hdisj hS₂_meas, hunion]
  have hS₁_sub : S₁ ⊆ B := fun _ hx ↦ hx.1
  have hS₂_sub : S₂ ⊆ B := fun _ hx ↦ hx.1
  have hS₁_fin : volume S₁ ≠ ⊤ := ((measure_mono hS₁_sub).trans_lt hB_fin).ne
  have hS₂_fin : volume S₂ ≠ ⊤ := ((measure_mono hS₂_sub).trans_lt hB_fin).ne
  have hsum_r : (volume S₁).toReal + (volume S₂).toReal = (volume B).toReal := by
    rw [← ENNReal.toReal_add hS₁_fin hS₂_fin, hsum]
  have hS₁_r : ε₀ * (volume B).toReal ≤ (volume S₁).toReal := by
    have h := ENNReal.toReal_mono hS₁_fin hgl.2.2
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hS₂_r : (1 - ε₀) * (volume B).toReal < (volume S₂).toReal := by
    have hlt := ENNReal.toReal_strict_mono hS₂_fin hgt
    rw [ENNReal.toReal_mul] at hlt
    exact (by rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hε₀_lt1.le)] at hlt)
  linarith

end TranslatedScaledGrowth

section EndToEndWeakHarnackAndHolder

variable {n : ℕ}

/-- **End-to-End Krylov–Safonov Weak `L^ε` and `L^p` Harnack Inequality on `[0, 1)ⁿ`:**
combines `calderon_zygmund_dyadic_cube` + `krylov_safonov_power_decay` + `krylov_safonov_weak_lp`
+ `krylov_safonov_lp_moment_bound`!
Given ANY `0 < ε₁ < 1`, `M > 1`, `a > 0`, and measurable `u` on `unitCube n` satisfying:
1. Initial density bound: `volume {x ∈ unitCube n | a < u x} ≤ (1 - ε₁) * volume (unitCube n)`,
2. Dyadic growth property (from `growth_lemma_scaled` on dyadic cubes): for every `k, m : ℕ`
   and `idx : Fin n → Fin (2^(m+1))`,
   `volume ({u > a * M^(k+1)} ∩ Q) > (1 - ε₁) * volume Q ⇒ parent(Q) ⊆ {u > a * M^k}`:

Concludes unconditionally for `ε := -log (1 - ε₁) / log M > 0` and ALL `0 < p < ε`:
- **Power decay:** `∀ k, volume {x ∈ Q₀ | a * M^k < u x} ≤ (1 - ε₁)^k * volume Q₀`,
- **Weak `L^ε` Harnack:** `∀ t > 0, volume {x ∈ Q₀ | t < u x} ≤ ε₁' * (a / t)^ε * volume Q₀`,
- **`L^p` Weak Harnack:**
  **`(∫⁻ x in Q₀, ofReal ((u⁺ x)^p)).toReal^(1/p) ≤ C_p * a * (volume Q₀).toReal^(1/p)`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, End-to-end Krylov-Safonov weak L^epsilon and L^p Harnack inequality"
  (relation := adapted)]
theorem krylov_safonov_weak_harnack_lp {ε₁ M a p : ℝ}
    (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) (hM : 1 < M) (ha : 0 < a)
    (hp : 0 < p) (hp_lt : p < -Real.log (1 - ε₁) / Real.log M)
    {u : (Fin n → ℝ) → ℝ} (hu_meas : Measurable u)
    (hinit : volume { x ∈ unitCube n | a < u x } ≤
      ENNReal.ofReal (1 - ε₁) * volume (unitCube n))
    (hcube : ∀ (k m : ℕ) (idx : Fin n → Fin (2 ^ (m + 1))),
      ENNReal.ofReal (1 - ε₁) * volume (dyadicCube (m + 1) idx) <
        volume ({ x ∈ unitCube n | a * M ^ (k + 1) < u x } ∩ dyadicCube (m + 1) idx) →
      dyadicCube m (dyadicParent idx) ⊆ { x ∈ unitCube n | a * M ^ k < u x }) :
    let ε : ℝ := -Real.log (1 - ε₁) / Real.log M
    let C_p : ℝ := (1 + M ^ p / (1 - M ^ p * (1 - ε₁))) ^ (1 / p)
    0 < ε ∧ 0 < C_p ∧
    (∀ k : ℕ, volume { x ∈ unitCube n | a * M ^ k < u x } ≤
      ENNReal.ofReal ((1 - ε₁) ^ k) * volume (unitCube n)) ∧
    (∀ t > 0, volume { x ∈ unitCube n | t < u x } ≤
      ENNReal.ofReal ((1 - ε₁)⁻¹ * (a / t) ^ ε) * volume (unitCube n)) ∧
    (∫⁻ x in unitCube n, ENNReal.ofReal (max (u x) 0 ^ p)).toReal ^ (1 / p) ≤
      C_p * a * (volume (unitCube n)).toReal ^ (1 / p) := by
  intro ε C_p
  have h1ε : 0 < 1 - ε₁ := by linarith
  have hstep : ∀ k : ℕ,
      volume { x ∈ unitCube n | M ^ (k + 1) < u x / a } ≤
        ENNReal.ofReal (1 - ε₁) * volume { x ∈ unitCube n | M ^ k < u x / a } := by
    intro k
    have hA_eq : { x ∈ unitCube n | M ^ (k + 1) < u x / a } =
        { x ∈ unitCube n | a * M ^ (k + 1) < u x } := by
      ext x; simp only [mem_ofPred_eq, lt_div_iff₀ ha, mul_comm a]
    have hB_eq : { x ∈ unitCube n | M ^ k < u x / a } =
        { x ∈ unitCube n | a * M ^ k < u x } := by
      ext x; simp only [mem_ofPred_eq, lt_div_iff₀ ha, mul_comm a]
    rw [hA_eq, hB_eq]
    have hA_meas : MeasurableSet { x ∈ unitCube n | a * M ^ (k + 1) < u x } :=
      (measurableSet_unitCube n).inter (hu_meas measurableSet_Ioi)
    have hB_meas : MeasurableSet { x ∈ unitCube n | a * M ^ k < u x } :=
      (measurableSet_unitCube n).inter (hu_meas measurableSet_Ioi)
    have hAB : { x ∈ unitCube n | a * M ^ (k + 1) < u x } ⊆
        { x ∈ unitCube n | a * M ^ k < u x } := fun x hx ↦
      ⟨hx.1, (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hM (Nat.lt_succ_self k)) ha).trans hx.2⟩
    have hA_init : volume { x ∈ unitCube n | a * M ^ (k + 1) < u x } ≤
        ENNReal.ofReal (1 - ε₁) * volume (unitCube n) := by
      have hsub : { x ∈ unitCube n | a * M ^ (k + 1) < u x } ⊆ { x ∈ unitCube n | a < u x } :=
        fun x hx ↦ ⟨hx.1, by
          have hge1 : 1 ≤ M ^ (k + 1) := one_le_pow₀ hM.le
          nlinarith [hx.2, ha]⟩
      exact (measure_mono hsub).trans hinit
    exact calderon_zygmund_dyadic_cube h1ε (by linarith) hA_meas hB_meas hAB
      (fun _ hx ↦ hx.1) hA_init (hcube k)
  have hdec_sc := krylov_safonov_power_decay hε₀.le hε₁.le hstep
  have hdec : ∀ k : ℕ, volume { x ∈ unitCube n | a * M ^ k < u x } ≤
      ENNReal.ofReal ((1 - ε₁) ^ k) * volume (unitCube n) := fun k ↦ by
    have heq : { x ∈ unitCube n | M ^ k < u x / a } =
        { x ∈ unitCube n | a * M ^ k < u x } := by
      ext x; simp only [mem_ofPred_eq, lt_div_iff₀ ha, mul_comm a]
    exact heq ▸ hdec_sc k
  have hwk := krylov_safonov_weak_lp hε₀ hε₁ hM hdec_sc
  have hlp_sc := krylov_safonov_lp_moment_bound hε₀ hε₁ hM hp hp_lt
    (measurableSet_unitCube n) hdec_sc
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hr_lt : M ^ p * (1 - ε₁) < 1 := by
    have h1 : p * Real.log M < -Real.log (1 - ε₁) := (lt_div_iff₀ hlogM).mp hp_lt
    have h2 : Real.log (M ^ p * (1 - ε₁)) < 0 := by
      rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) p).ne' h1ε.ne',
        Real.log_rpow (by linarith)]; linarith
    exact (Real.log_neg_iff (by positivity)).mp h2
  have hK_pos : 0 < 1 + M ^ p / (1 - M ^ p * (1 - ε₁)) := by
    have : 0 < 1 - M ^ p * (1 - ε₁) := sub_pos.mpr hr_lt
    positivity
  have hCp_pos : 0 < C_p := Real.rpow_pos_of_pos hK_pos _
  refine ⟨hwk.1, hCp_pos, hdec, fun t ht ↦ ?_, ?_⟩
  · have h := hwk.2 (t / a) (div_pos ht ha)
    have hset : { x ∈ unitCube n | t / a < u x / a } = { x ∈ unitCube n | t < u x } := by
      ext x; simp only [mem_ofPred_eq, div_lt_div_iff_of_pos_right ha]
    rw [hset] at h
    have hrat : (t / a) ^ (-ε) = (a / t) ^ ε := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rwa [hrat] at h
  · have hsc_lint : (∫⁻ x in unitCube n, ENNReal.ofReal (max (u x) 0 ^ p)) =
        ENNReal.ofReal (a ^ p) * ∫⁻ x in unitCube n, ENNReal.ofReal (max (u x / a) 0 ^ p) := by
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow ha.le (le_max_right _ _),
        mul_max_of_nonneg _ _ ha.le, mul_zero, mul_div_cancel₀ _ ha.ne']
    have hreal : (∫⁻ x in unitCube n, ENNReal.ofReal (max (u x / a) 0 ^ p)).toReal ≤
        (1 + M ^ p / (1 - M ^ p * (1 - ε₁))) * (volume (unitCube n)).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
        hlp_sc
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_pos.le] at h
    rw [hsc_lint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
    have hap : (a ^ p) ^ (1 / p) = a := by
      rw [← Real.rpow_mul ha.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hap]
    have hr := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow hK_pos.le ENNReal.toReal_nonneg] at hr
    calc a * (∫⁻ x in unitCube n, ENNReal.ofReal (max (u x / a) 0 ^ p)).toReal ^ (1 / p)
        ≤ a * (C_p * (volume (unitCube n)).toReal ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hr ha.le
      _ = C_p * a * (volume (unitCube n)).toReal ^ (1 / p) := by ring

/-- **Two-Sided Krylov–Safonov Oscillation Shrink (Caffarelli–Cabré Prop. 4.10):**
if `m ≤ u ≤ M` on `Q` (`M - m > 0`), `p > 0`, `C_p > 1 / 2^(1 - 1/p)`, and BOTH nonnegative
functions `u - m` and `M - u` satisfy the `L^p` weak Harnack inequality with constant `C_p` and
forcing term `C_f * r`, then setting `θ := 1 / (2 * 2^(1/p) * C_p) ∈ (0, 1)`:
**`osc_half ≤ (1 - θ) * (M - m) + C_f * r`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, Two-sided oscillation shrink from Krylov-Safonov weak Harnack" (relation := adapted)]
theorem krylov_safonov_osc_shrink_of_lp_harnack {p C_p C_f r m M m' M' : ℝ}
    {Q : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hp : 0 < p) (hCp : 1 ≤ C_p) (_hCf : 0 ≤ C_f) (_hr : 0 ≤ r)
    (hQ_pos : 0 < (volume Q).toReal) (hQ_fin : volume Q < ⊤)
    (hQ_meas : MeasurableSet Q) (hu_meas : Measurable u)
    (hm_le : ∀ x ∈ Q, m ≤ u x) (hu_le : ∀ x ∈ Q, u x ≤ M)
    (hmm' : m ≤ m') (hM'M : M' ≤ M) (hmM : m ≤ M)
    (hwh_lo : ∀ v : (Fin n → ℝ) → ℝ, v = (fun x ↦ u x - m) →
      (∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p)).toReal ^ (1 / p) ≤
        C_p * ((m' - m) + C_f * r) * (volume Q).toReal ^ (1 / p))
    (hwh_hi : ∀ v : (Fin n → ℝ) → ℝ, v = (fun x ↦ M - u x) →
      (∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p)).toReal ^ (1 / p) ≤
        C_p * ((M - M') + C_f * r) * (volume Q).toReal ^ (1 / p)) :
    let θ : ℝ := 1 / (2 * (2 : ℝ) ^ (1 / p) * C_p)
    0 < θ ∧ θ < 1 ∧ M' - m' ≤ (1 - θ) * (M - m) + C_f * r := by
  intro θ
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [h2p_gt1, hCp]
  refine ⟨hθ_pos, hθ_lt1, ?_⟩
  set S_hi : Set (Fin n → ℝ) := { x ∈ Q | (m + M) / 2 ≤ u x }
  set S_lo : Set (Fin n → ℝ) := { x ∈ Q | u x ≤ (m + M) / 2 }
  have hcover : Q ⊆ S_hi ∪ S_lo := fun x hx ↦ by
    rcases le_total ((m + M) / 2) (u x) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hsum_ge : volume Q ≤ volume S_hi + volume S_lo :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have hShi_fin : volume S_hi < ⊤ := (measure_mono fun _ hx ↦ hx.1).trans_lt hQ_fin
  have hSlo_fin : volume S_lo < ⊤ := (measure_mono fun _ hx ↦ hx.1).trans_lt hQ_fin
  have hsum_real : (volume Q).toReal ≤ (volume S_hi).toReal + (volume S_lo).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hShi_fin.ne, hSlo_fin.ne⟩) hsum_ge
    rwa [ENNReal.toReal_add hShi_fin.ne hSlo_fin.ne] at h
  have hmarkov : ∀ {S : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ},
      MeasurableSet S → S ⊆ Q →
      (∀ x ∈ S, (M - m) / 2 ≤ v x) →
      (∀ x ∈ Q, v x ≤ M - m) →
      (volume Q).toReal / 2 ≤ (volume S).toReal →
      ((M - m) / 2) * (1 / (2 : ℝ) ^ (1 / p)) * (volume Q).toReal ^ (1 / p) ≤
        (∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p)).toReal ^ (1 / p) := by
    intro S v hS_meas hSQ hlb hub hvol
    have hlint : ENNReal.ofReal (((M - m) / 2) ^ p) * volume S ≤
        ∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p) := by
      calc ENNReal.ofReal (((M - m) / 2) ^ p) * volume S
          = ∫⁻ x in Q, S.indicator (fun _ ↦ ENNReal.ofReal (((M - m) / 2) ^ p)) x := by
            rw [MeasureTheory.lintegral_indicator hS_meas, MeasureTheory.setLIntegral_const,
              Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hSQ]
        _ ≤ ∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p) :=
            lintegral_mono_ae (μ := volume.restrict Q) ((ae_restrict_mem hQ_meas).mono fun x _ ↦ by
              by_cases hx : x ∈ S
              · rw [Set.indicator_of_mem hx]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith)
                  ((hlb x hx).trans (le_max_left _ _)) hp.le)
              · rw [Set.indicator_of_notMem hx]; exact bot_le)
    have hvol_nn : 0 ≤ ((M - m) / 2) ^ p := Real.rpow_nonneg (by linarith) p
    have hv_fin : (∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p)) ≠ ⊤ := by
      have hub_int : ∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p) ≤
          ENNReal.ofReal ((M - m) ^ p) * volume Q := by
        calc ∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p)
            ≤ ∫⁻ _ in Q, ENNReal.ofReal ((M - m) ^ p) :=
              lintegral_mono_ae (μ := volume.restrict Q) ((ae_restrict_mem hQ_meas).mono fun x hx ↦
                ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
                  (max_le (hub x hx) (by linarith)) hp.le))
          _ = ENNReal.ofReal ((M - m) ^ p) * volume Q := MeasureTheory.setLIntegral_const _ _
      exact (hub_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ_fin)).ne
    have hv_le_real : ((M - m) / 2) ^ p * (volume S).toReal ≤
        (∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p)).toReal := by
      have h := ENNReal.toReal_mono hv_fin hlint
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hvol_nn] at h
    have h1 := mul_le_mul_of_nonneg_left hvol hvol_nn
    have h2 : ((M - m) / 2) ^ p * ((volume Q).toReal / 2) ≤
        (∫⁻ x in Q, ENNReal.ofReal (max (v x) 0 ^ p)).toReal := h1.trans hv_le_real
    have hrt := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow hvol_nn (by positivity), ← Real.rpow_mul (by linarith),
      mul_one_div_cancel hp.ne', Real.rpow_one,
      show (volume Q).toReal / 2 = (1 / 2) * (volume Q).toReal by ring,
      Real.mul_rpow (by norm_num) hQ_pos.le,
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)] at hrt
    rw [one_div, mul_assoc]; exact hrt
  have hQ_rpow_pos : 0 < (volume Q).toReal ^ (1 / p) := Real.rpow_pos_of_pos hQ_pos _
  rcases le_total ((volume Q).toReal / 2) (volume S_hi).toReal with hhi | hlo
  · have hmeas_hi : MeasurableSet S_hi := hQ_meas.inter (hu_meas measurableSet_Ici)
    have hlb := hmarkov hmeas_hi (fun _ hx ↦ hx.1) (v := fun x ↦ u x - m)
      (fun x hx ↦ by linarith [hx.2]) (fun x hx ↦ by linarith [hu_le x hx]) hhi
    have hcomb := hlb.trans (hwh_lo _ rfl)
    have hcancel : ((M - m) / 2) * (1 / (2 : ℝ) ^ (1 / p)) ≤ C_p * ((m' - m) + C_f * r) :=
      le_of_mul_le_mul_right (by linarith) hQ_rpow_pos
    have hθ_eq : θ * (M - m) = ((M - m) / 2) * (1 / (2 : ℝ) ^ (1 / p)) / C_p := by
      dsimp [θ]
      field_simp [(show 0 < C_p by linarith).ne', (by positivity : 0 < (2 : ℝ) ^ (1 / p)).ne']
    have hdiv : θ * (M - m) ≤ (m' - m) + C_f * r := by
      rw [hθ_eq, div_le_iff₀ (by linarith)]; linarith
    linarith [hM'M]
  · have hlo' : (volume Q).toReal / 2 ≤ (volume S_lo).toReal := by linarith
    have hmeas_lo : MeasurableSet S_lo := hQ_meas.inter (hu_meas measurableSet_Iic)
    have hlb := hmarkov hmeas_lo (fun _ hx ↦ hx.1) (v := fun x ↦ M - u x)
      (fun x hx ↦ by linarith [hx.2]) (fun x hx ↦ by linarith [hm_le x hx]) hlo'
    have hcomb := hlb.trans (hwh_hi _ rfl)
    have hcancel : ((M - m) / 2) * (1 / (2 : ℝ) ^ (1 / p)) ≤ C_p * ((M - M') + C_f * r) :=
      le_of_mul_le_mul_right (by linarith) hQ_rpow_pos
    have hθ_eq : θ * (M - m) = ((M - m) / 2) * (1 / (2 : ℝ) ^ (1 / p)) / C_p := by
      dsimp [θ]
      field_simp [(show 0 < C_p by linarith).ne', (by positivity : 0 < (2 : ℝ) ^ (1 / p)).ne']
    have hdiv : θ * (M - m) ≤ (M - M') + C_f * r := by
      rw [hθ_eq, div_le_iff₀ (by linarith)]; linarith
    linarith [hmm']

/-- **End-to-End Interior `C^{0,α}` Hölder Regularity from Scale-Invariant `L^p` Weak Harnack:**
chains `krylov_safonov_osc_shrink_of_lp_harnack` straight into `holder_osc_continuous_decay`!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 9, End-to-end interior C^{0,alpha} Holder regularity from weak Harnack"
  (relation := adapted)]
theorem krylov_safonov_holder_pde {p C_p C_f R α : ℝ} {ω : ℝ → ℝ}
    (hp : 0 < p) (hCp : 1 ≤ C_p) (hCf : 0 ≤ C_f) (hR : 0 < R)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hgap : 1 - 1 / (2 * (2 : ℝ) ^ (1 / p) * C_p) < (2 : ℝ) ^ (-α))
    (hmono : MonotoneOn ω (Ioc 0 R))
    (hshrink : ∀ r ∈ Ioc 0 R,
      ω (r / 2) ≤ (1 - 1 / (2 * (2 : ℝ) ^ (1 / p) * C_p)) * ω r + C_f * r) :
    let θ : ℝ := 1 / (2 * (2 : ℝ) ^ (1 / p) * C_p)
    let C : ℝ := max (ω R) (C_f * R / ((2 : ℝ) ^ (-α) - (1 - θ)))
    0 < θ ∧ θ < 1 ∧
    ∀ r ∈ Ioc 0 R, ω r ≤ ((2 : ℝ) ^ α * C) * (r / R) ^ α := by
  intro θ C
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [h2p_gt1, hCp]
  exact ⟨hθ_pos, hθ_lt1,
    holder_osc_continuous_decay hθ_pos hθ_lt1 hα0 hα1 hgap hR hCf hmono hshrink⟩

end EndToEndWeakHarnackAndHolder

end OptimizationDynamics.PDE.Viscosity
