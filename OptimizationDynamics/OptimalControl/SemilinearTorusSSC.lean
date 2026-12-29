/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OptimizationDynamics.OptimalControl.SemilinearConeSSC
public import OptimizationDynamics.OptimalControl.SemilinearSSC
public import OptimizationDynamics.PDE.Elliptic.TorusSobolev
import Mathlib.Analysis.Real.Pi.Bounds
import OptimizationDynamics.Meta.Provenance

/-! # Multidimensional `𝕋^d` (`d ≤ 3`) semilinear elliptic control and critical-cone SSC

Lifts the abstract Hilbert-space SSC theory of `SemilinearSSC` and `SemilinearConeSSC` to the
multidimensional periodic torus `𝕋^d` (`d ∈ {1, 2, 3}`) using `TorusSobolev.lean`:

1. **Unconditional Sobolev–Wiener embedding `H²(𝕋^d) ↪ ℓ¹(ℤ^d) ↪ L^∞(𝕋^d)` for `d ≤ 3`**:
   - `summable_one_add_sq_rpow`: `Summable (fun k : ℤ ↦ ((1 + (k : ℝ) ^ 2)⁻¹) ^ p)` for `p > 1/2`;
   - `summable_torusWeight_neg_two`: proves unconditionally that
     `∑_{k ∈ ℤ^d} (torusWeight d (-2) k)² < ∞` for all `d ≤ 3` via elementary AM–GM product
     factorization (`p = 2` for `d = 1`, `p = 1` for `d = 2`, `p = 2/3` for `d = 3`, each `> 1/2`!);
   - `torusH2_l1_embedding`: Cauchy–Schwarz gives `∑' k |û(k)| ≤ C_d ‖u‖_{H²(𝕋^d)}` for all `d ≤ 3`
     (exact Wiener-algebra / `L^∞` bound `H²(𝕋^d) ↪ L^∞(𝕋^d)`!).
2. **Coercive `𝕋^d` elliptic control problem & exact Fréchet/SSC chain**:
   - `torusEllipticIsom`: reuses `TorusSobolev.torusElliptic_regularity` to obtain
     `H²(𝕋^d) ≃L[ℝ] L²(𝕋^d)` with exact inverse norm bound `(min c₀ κ_min)⁻¹`;
   - `torus_semilinear_ssc_quadratic_growth`: plugs directly into
     `SemilinearSSC.quadratic_growth_of_ssc_full` to yield strict local quadratic growth
     `(δ / 4) ‖u - ū‖_{L²(𝕋^d)}² ≤ J(u) - J(ū)` on any convex feasible set `K ⊆ L²(𝕋^d)`;
   - `torus_semilinear_critical_cone_ssc`: plugs directly into
     `SemilinearConeSSC.legendre_quadratic_growth_of_critical_cone` to yield Casas–Tröltzsch
     critical-cone quadratic growth on `L²(𝕋^d)` for arbitrary `d : ℕ` (including `d = 2, 3`)!
3. **Sharp dimension witness**: `torusH2_l1_embedding_2d` and
   `torusH2_l1_embedding_3d` instantiate `H²(𝕋²) ↪ L^∞(𝕋²)` and `H²(𝕋³) ↪ L^∞(𝕋³)`.

## References

* [evans2010]
* [brezis2011]
* [casasm1986]
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearSSC
open OptimizationDynamics.OptimalControl.SemilinearConeSSC

namespace OptimizationDynamics.OptimalControl.SemilinearTorusSSC

section TorusSobolevEmbedding

private lemma summable_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  hf.mul_of_nonneg hg hf0 hg0

/-- Summability of `((1 + k²)⁻¹)^p` over `ℤ` for every `p > 1 / 2` (since `(1 + k²)^p ≥ |k|^{2p}`
and `2 p > 1`). -/
lemma summable_one_add_int_sq_rpow {p : ℝ} (hp : 1 / 2 < p) :
    Summable (fun k : ℤ ↦ ((1 + (k : ℝ) ^ 2)⁻¹) ^ p) := by
  have hp_pos : 0 < p := by linarith
  have h2p : 1 < 2 * p := by linarith
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ) ^ 2)⁻¹) ^ p) := by
    rw [← summable_nat_add_iff 1]
    have hps : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * p)) :=
      (Real.summable_one_div_nat_rpow.mpr h2p).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) hps
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hbase : (1 + ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    calc ((1 + ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ p
        ≤ ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ p :=
          Real.rpow_le_rpow (by positivity) hbase hp_pos.le
      _ = 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * p) := by
          rw [Real.inv_rpow (by positivity), one_div,
            ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2,
            ← Real.rpow_mul hn_pos.le]
          norm_num
  have hneg : Summable (fun n : ℕ ↦ ((1 + ((-(n : ℤ) : ℤ) : ℝ) ^ 2)⁻¹) ^ p) := by
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩

/-- **Unconditional summability of `∑_{k ∈ ℤ^d} (torusWeight d (-2) k)²` for `d ≤ 3`**
(exact condition `2 * 2 = 4 > d`):
uses exact product factorization `∏_i (1 + k_i²)^{-2/d} ≥ (1 + ∑_i k_i²)^{-2}` via AM–GM! -/
@[main_result, cite brezis2011 "Chapter 9" (relation := adapted)]
theorem summable_torusWeight_neg_two (d : ℕ) (hd : d ≤ 3) :
    Summable (fun k : Fin d → ℤ ↦ torusWeight d (-2) k ^ 2) := by
  have hle_base : ∀ k : Fin d → ℤ,
      torusWeight d (-2) k ^ 2 ≤ (1 + ∑ i : Fin d, (k i : ℝ) ^ 2) ^ (-(2 : ℝ)) := fun k ↦ by
    have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hfreq : ∑ i : Fin d, (k i : ℝ) ^ 2 ≤ torusFreqSq d k := by
      unfold torusFreqSq
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := mul_le_mul_of_nonneg_right h2pi (sq_nonneg (k i : ℝ))
      linarith [show (2 * Real.pi * (k i : ℝ)) ^ 2 = (2 * Real.pi) ^ 2 * (k i : ℝ) ^ 2 by ring]
    rw [torusWeight_neg_two]
    have hpos1 : 0 < 1 + ∑ i : Fin d, (k i : ℝ) ^ 2 :=
      by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (k i : ℝ)]
    have hinv : (1 + torusFreqSq d k)⁻¹ ≤ (1 + ∑ i : Fin d, (k i : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ hpos1 (by linarith)
    calc ((1 + torusFreqSq d k)⁻¹) ^ 2
        ≤ ((1 + ∑ i : Fin d, (k i : ℝ) ^ 2)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (one_add_torusFreqSq_pos d k).le) hinv 2
      _ = (1 + ∑ i : Fin d, (k i : ℝ) ^ 2) ^ (-(2 : ℝ)) := by
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hpos1.le, Real.rpow_natCast, inv_pow]
  interval_cases d
  · exact summable_of_hasFiniteSupport (Set.toFinite _)
  · refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ (hle_base k).trans ?_)
      ((summable_one_add_int_sq_rpow (p := 2) (by norm_num)).comp_injective
        (i := fun k : Fin 1 → ℤ ↦ k 0)
        (fun a b h ↦ by ext i; fin_cases i; exact h))
    have hpos : 0 < 1 + (k 0 : ℝ) ^ 2 := by positivity
    simp only [Fin.sum_univ_one, Function.comp_apply]
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast, ← inv_pow]
    exact le_of_eq (Real.rpow_two _).symm
  · set f1 : ℤ → ℝ := fun z ↦ ((1 + (z : ℝ) ^ 2)⁻¹) ^ (1 : ℝ)
    have hf1_nn : ∀ z, 0 ≤ f1 z := fun z ↦ by
      dsimp only [f1]; exact Real.rpow_nonneg (by positivity) _
    have h1d : Summable f1 := summable_one_add_int_sq_rpow (p := 1) (by norm_num)
    have hprod : Summable (fun q : ℤ × ℤ ↦ f1 q.1 * f1 q.2) :=
      summable_prod_mul h1d h1d hf1_nn hf1_nn
    let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
      { toFun := fun k ↦ (k 0, k 1)
        invFun := fun q ↦ ![q.1, q.2]
        left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun q ↦ rfl }
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ (hle_base k).trans ?_)
      (hprod.comp_injective e.injective)
    simp only [Fin.sum_univ_two, Function.comp_apply, e, f1, Real.rpow_one]
    have hprod_le : (1 + (k 0 : ℝ) ^ 2) * (1 + (k 1 : ℝ) ^ 2) ≤
        (1 + ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg ((k 0 : ℝ) ^ 2 - (k 1 : ℝ) ^ 2),
        sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← mul_inv]
    exact inv_anti₀ (by positivity) hprod_le
  · set f3 : ℤ → ℝ := fun z ↦ ((1 + (z : ℝ) ^ 2)⁻¹) ^ ((2 : ℝ) / 3)
    have hf3_nn : ∀ z, 0 ≤ f3 z := fun z ↦ by
      dsimp only [f3]; exact Real.rpow_nonneg (by positivity) _
    have h1d : Summable f3 := summable_one_add_int_sq_rpow (p := 2 / 3) (by norm_num)
    have h2d : Summable (fun q : ℤ × ℤ ↦ f3 q.1 * f3 q.2) :=
      summable_prod_mul h1d h1d hf3_nn hf3_nn
    have h3d : Summable (fun q : ℤ × (ℤ × ℤ) ↦ f3 q.1 * (f3 q.2.1 * f3 q.2.2)) :=
      summable_prod_mul h1d h2d hf3_nn (fun q ↦ mul_nonneg (hf3_nn q.1) (hf3_nn q.2))
    let e : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun k ↦ (k 0, (k 1, k 2))
        invFun := fun q ↦ ![q.1, q.2.1, q.2.2]
        left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun q ↦ rfl }
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ (hle_base k).trans ?_)
      (h3d.comp_injective e.injective)
    simp only [Fin.sum_univ_three, Function.comp_apply, e]
    set s := 1 + ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)
    have hs : 0 < s := by dsimp only [s]; positivity
    have h0 : 1 + (k 0 : ℝ) ^ 2 ≤ s := by
      dsimp only [s]; linarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
    have h1 : 1 + (k 1 : ℝ) ^ 2 ≤ s := by
      dsimp only [s]; linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 2 : ℝ)]
    have h2 : 1 + (k 2 : ℝ) ^ 2 ≤ s := by
      dsimp only [s]; linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
    have hterm : ∀ z : ℤ, 1 + (z : ℝ) ^ 2 ≤ s → s ^ (-(2 : ℝ) / 3) ≤ f3 z := fun z hz ↦ by
      dsimp only [f3]
      have hzp : 0 < 1 + (z : ℝ) ^ 2 := by positivity
      rw [Real.inv_rpow hzp.le, ← Real.rpow_neg hzp.le,
        show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring]
      exact Real.rpow_le_rpow_of_nonpos hzp hz (by norm_num)
    calc s ^ (-(2 : ℝ))
        = s ^ (-(2 : ℝ) / 3) * (s ^ (-(2 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3)) := by
            rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
      _ ≤ f3 (k 0) * (f3 (k 1) * f3 (k 2)) :=
          mul_le_mul (hterm (k 0) h0)
            (mul_le_mul (hterm (k 1) h1) (hterm (k 2) h2)
              (Real.rpow_nonneg hs.le _) (hf3_nn (k 1)))
            (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hs.le _))
            (hf3_nn (k 0))

/-- **Unconditional Sobolev–Wiener `ℓ¹` embedding `H²(𝕋^d) ↪ ℓ¹(ℤ^d) ↪ L^∞(𝕋^d)` for `d ≤ 3`**:
for every `u : TorusHs d 2`, its embedded Fourier coefficients `torusEmbed d _ u` are
absolutely summable and satisfy `∑' k, ‖û(k)‖ ≤ √(∑' k, (torusWeight d (-2) k)²) * ‖u‖`. -/
@[main_result, cite brezis2011 "Chapter 9" (relation := adapted)]
theorem torusH2_l1_embedding (d : ℕ) (hd : d ≤ 3) (u : TorusHs d 2) :
    let u0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) u
    Summable (fun k : Fin d → ℤ ↦ ‖u0 k‖) ∧
    (∑' k : Fin d → ℤ, ‖u0 k‖) ≤
      Real.sqrt (∑' k : Fin d → ℤ, torusWeight d (-2) k ^ 2) * ‖u‖ := by
  intro u0
  have hw_sum := summable_torusWeight_neg_two d hd
  have hu_sum : Summable (fun k : Fin d → ℤ ↦ ‖u k‖ ^ 2) := by
    have := (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
  have htsum_u : ∑' k : Fin d → ℤ, ‖u k‖ ^ 2 = ‖u‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this.symm
  have hpt_eq : ∀ k : Fin d → ℤ, ‖u0 k‖ = torusWeight d (-2) k * ‖u k‖ := fun k ↦ by
    dsimp only [u0]
    rw [torusEmbed_apply, show (0 : ℝ) - 2 = -2 by norm_num, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (torusWeight_nonneg d (-2) k)]
  have hprod_sum : Summable (fun k : Fin d → ℤ ↦ ‖u0 k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hw_sum.add hu_sum).mul_left (1 / 2 : ℝ))
    rw [hpt_eq k]
    nlinarith [sq_nonneg (torusWeight d (-2) k - ‖u k‖)]
  refine ⟨hprod_sum, ?_⟩
  set W := ∑' k : Fin d → ℤ, torusWeight d (-2) k ^ 2
  set U := ∑' k : Fin d → ℤ, ‖u k‖ ^ 2
  set C := ∑' k : Fin d → ℤ, ‖u0 k‖
  have hW_nn : 0 ≤ W := tsum_nonneg fun _ ↦ sq_nonneg _
  have hU_nn : 0 ≤ U := tsum_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * W - 2 * t * C + U := fun t ↦ by
    have hnn : 0 ≤ ∑' k : Fin d → ℤ, (t * torusWeight d (-2) k - ‖u k‖) ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun k : Fin d → ℤ ↦ (t * torusWeight d (-2) k - ‖u k‖) ^ 2) =
        fun k ↦ (t ^ 2 * torusWeight d (-2) k ^ 2 - 2 * t * ‖u0 k‖) + ‖u k‖ ^ 2 := by
      ext k; rw [hpt_eq k]; ring
    rw [hexp, Summable.tsum_add ((hw_sum.mul_left _).sub (hprod_sum.mul_left _)) hu_sum,
      Summable.tsum_sub (hw_sum.mul_left _) (hprod_sum.mul_left _),
      tsum_mul_left, tsum_mul_left] at hnn
    exact hnn
  have hcs : C ^ 2 ≤ W * U := by
    by_cases hW0 : W = 0
    · by_contra hgt; push Not at hgt; rw [hW0, zero_mul] at hgt
      have hC_pos : 0 < C := by
        by_contra hle; push Not at hle; rw [le_antisymm hle hC_nn] at hgt; simp at hgt
      have := hquad ((U + 1) / (2 * C))
      rw [hW0, mul_zero, zero_sub] at this
      have hr : 2 * ((U + 1) / (2 * C)) * C = U + 1 := by field_simp [hC_pos.ne']
      linarith
    · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
      have := hquad (C / W)
      have hr : W * ((C / W) ^ 2 * W - 2 * (C / W) * C + U) = W * U - C ^ 2 := by
        field_simp [hW_pos.ne']; ring
      nlinarith [mul_nonneg hW_pos.le this]
  rw [htsum_u] at hcs
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hW_nn]
  exact (Real.le_sqrt hC_nn (mul_nonneg hW_nn (sq_nonneg _))).mpr hcs

end TorusSobolevEmbedding

section TorusSemilinearControlSSC

/-- **Bounded elliptic isomorphism `(-Δ + c₀) : H²(𝕋^d) ≃L[ℝ] L²(𝕋^d)`** (direct wrapper of
`TorusSobolev.torusElliptic_regularity` for arbitrary `d : ℕ`). -/
@[main_result, cite evans2010 "Chapter 6" (relation := adapted)]
theorem torus_h2_elliptic_isom (d : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ e : TorusHs d 2 ≃L[ℝ] TorusHs d 0,
      (e : TorusHs d 2 →L[ℝ] TorusHs d 0) = torusEllipticOp d (fun _ ↦ 1) c₀ 0 ∧
      ‖(e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)‖ ≤ (min c₀ 1)⁻¹ := by
  simpa only [zero_add] using torusElliptic_regularity d zero_lt_one (fun _ ↦ le_rfl) hc₀ 0

/-- **Multidimensional `𝕋^d` semilinear optimal control quadratic growth SSC**
(reusing `SemilinearSSC.quadratic_growth_of_ssc_full` directly on `U = TorusHs d 0 = L²(𝕋^d)`
for ALL `d : ℕ`, including `d = 2, 3`!):
if `uStar ∈ K` satisfies the first-order VI and strict second-order coercivity
`δ * ‖v - uStar‖² ≤ Hess (v - uStar) (v - uStar)` on the convex feasible set `K ⊆ L²(𝕋^d)`,
then there exists `ρ > 0` such that `(δ / 4) ‖u - uStar‖_{L²(𝕋^d)}² ≤ J u - J uStar`
for all `u ∈ K` with `‖u - uStar‖ < ρ`. -/
@[main_result, cite casasm1986 "Section 2" (relation := adapted)]
theorem torus_semilinear_ssc_quadratic_growth (d : ℕ)
    {J : TorusHs d 0 → ℝ} {Hess : TorusHs d 0 →L[ℝ] StrongDual ℝ (TorusHs d 0)}
    {K : Set (TorusHs d 0)} (hK : Convex ℝ K) {uStar : TorusHs d 0} (huStar : uStar ∈ K)
    (hJ_diff : ∀ᶠ u in 𝓝 uStar, DifferentiableAt ℝ J u)
    (hvi : ∀ v ∈ K, 0 ≤ fderiv ℝ J uStar (v - uStar))
    (hgrad : HasFDerivAt (fun u ↦ fderiv ℝ J u) Hess uStar)
    {δ : ℝ} (hδ : 0 < δ)
    (hssc : ∀ v ∈ K, δ * ‖v - uStar‖ ^ 2 ≤ Hess (v - uStar) (v - uStar)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ K, ‖u - uStar‖ < ρ →
      (δ / 4) * ‖u - uStar‖ ^ 2 ≤ J u - J uStar :=
  quadratic_growth_of_ssc_full hK huStar hJ_diff hvi hgrad hδ hssc

/-- **Multidimensional `𝕋^d` Casas–Tröltzsch critical-cone quadratic growth SSC**
(reusing `SemilinearConeSSC.legendre_quadratic_growth_of_critical_cone` directly on
`U = TorusHs d 0 = L²(𝕋^d)` for ALL `d : ℕ`, including `d = 2, 3`!):
a Legendre-split reduced Hessian `Hess h h = reg * ‖h‖² + Q h` (`reg > 0`, `Q` weakly
sequentially continuous with `Q 0 = 0`) that is strictly positive on nonzero directions of the
critical cone `criticalCone K uStar (fderiv ℝ J uStar)` yields strict local quadratic growth
`(δ / 4) ‖u - uStar‖_{L²(𝕋^d)}² ≤ J u - J uStar` on `K`. -/
@[main_result, cite casasm1986 "Section 2" (relation := adapted)]
theorem torus_semilinear_critical_cone_ssc (d : ℕ)
    {J : TorusHs d 0 → ℝ} {Hess : TorusHs d 0 →L[ℝ] StrongDual ℝ (TorusHs d 0)}
    {Q : TorusHs d 0 → ℝ} {reg : ℝ}
    {K : Set (TorusHs d 0)} (hK : Convex ℝ K) {uStar : TorusHs d 0} (huStar : uStar ∈ K)
    (hJ_diff : ∀ᶠ u in 𝓝 uStar, DifferentiableAt ℝ J u)
    (hvi : ∀ v ∈ K, 0 ≤ fderiv ℝ J uStar (v - uStar))
    (hgrad : HasFDerivAt (fun u ↦ fderiv ℝ J u) Hess uStar)
    (hreg : 0 < reg)
    (hsplit : ∀ h : TorusHs d 0, Hess h h = reg * ‖h‖ ^ 2 + Q h)
    (hQ_zero : Q 0 = 0)
    (hQ_wsc : ∀ (hSeq : ℕ → TorusHs d 0) (hLim : TorusHs d 0), (∀ n, ‖hSeq n‖ ≤ 1) →
      (∀ w : TorusHs d 0, Tendsto (fun n ↦ ⟪hSeq n, w⟫_ℝ) atTop (𝓝 ⟪hLim, w⟫_ℝ)) →
      Tendsto (fun n ↦ Q (hSeq n)) atTop (𝓝 (Q hLim)))
    (hssc : ∀ h ∈ criticalCone K uStar (fderiv ℝ J uStar), h ≠ 0 → 0 < Hess h h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ K, ‖u - uStar‖ < ρ →
      (δ / 4) * ‖u - uStar‖ ^ 2 ≤ J u - J uStar :=
  legendre_quadratic_growth_of_critical_cone hK huStar hJ_diff hvi hgrad hreg hsplit
    hQ_zero hQ_wsc hssc

/-- Concrete `d = 2` Sobolev–Wiener embedding `H²(𝕋²) ↪ ℓ¹(ℤ²) ↪ L^∞(𝕋²)`. -/
theorem torusH2_l1_embedding_2d (u : TorusHs 2 2) :
    let u0 := torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 2) u
    Summable (fun k : Fin 2 → ℤ ↦ ‖u0 k‖) ∧
    (∑' k : Fin 2 → ℤ, ‖u0 k‖) ≤
      Real.sqrt (∑' k : Fin 2 → ℤ, torusWeight 2 (-2) k ^ 2) * ‖u‖ :=
  torusH2_l1_embedding 2 (by norm_num) u

/-- Concrete `d = 3` Sobolev–Wiener embedding `H²(𝕋³) ↪ ℓ¹(ℤ³) ↪ L^∞(𝕋³)`. -/
theorem torusH2_l1_embedding_3d (u : TorusHs 3 2) :
    let u0 := torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2) u
    Summable (fun k : Fin 3 → ℤ ↦ ‖u0 k‖) ∧
    (∑' k : Fin 3 → ℤ, ‖u0 k‖) ≤
      Real.sqrt (∑' k : Fin 3 → ℤ, torusWeight 3 (-2) k ^ 2) * ‖u‖ :=
  torusH2_l1_embedding 3 (by norm_num) u

end TorusSemilinearControlSSC

end OptimizationDynamics.OptimalControl.SemilinearTorusSSC
