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
import Mathlib.Topology.MetricSpace.Contracting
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
* [troltzsch2010]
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
uses exact product factorization `∏_i (1 + k_i²)^{-2/d} ≥ (1 + ∑_i k_i²)^{-2}` via AM–GM!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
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
absolutely summable and satisfy `∑' k, ‖û(k)‖ ≤ √(∑' k, (torusWeight d (-2) k)²) * ‖u‖`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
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
`TorusSobolev.torusElliptic_regularity` for arbitrary `d : ℕ`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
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
for all `u ∈ K` with `‖u - uStar‖ < ρ`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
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
`(δ / 4) ‖u - uStar‖_{L²(𝕋^d)}² ≤ J u - J uStar` on `K`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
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

section SemilinearTorusPDEExistence

open scoped ENNReal NNReal

/-- **Unconditional global existence, uniqueness, and Lipschitz stability of the semilinear
elliptic PDE `(-Δ + c₀) y + N(y) = u` in `H²(𝕋^d)`** (all `d : ℕ`, all `c₀ > 0`, all `u ∈ L²(𝕋^d)`,
and any `L_N`-Lipschitz nonlinearity `N : L²(𝕋^d) → L²(𝕋^d)` with `L_N < min c₀ 1`) via the Banach
fixed-point theorem — **zero** assumed `hpde`, `L_isom`, or `hS_lip`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 9, Section 9.2" (relation := adapted)]
theorem torus_semilinear_pde_exists_unique (d : ℕ) {c₀ L_N : ℝ} (hc₀ : 0 < c₀)
    (hLN_nn : 0 ≤ L_N) (hLN_lt : L_N < min c₀ 1)
    (N : TorusHs d 0 → TorusHs d 0)
    (hN_lip : ∀ v w : TorusHs d 0, ‖N v - N w‖ ≤ L_N * ‖v - w‖) :
    let L := torusEllipticOp d (fun _ ↦ 1) c₀ 0
    let ι := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
    ∃ S : TorusHs d 0 → TorusHs d 2,
      (∀ u : TorusHs d 0, L (S u) + N (ι (S u)) = u) ∧
      (∀ (u : TorusHs d 0) (y : TorusHs d 2), L y + N (ι y) = u → y = S u) ∧
      (∀ u₁ u₂ : TorusHs d 0, ‖S u₁ - S u₂‖ ≤ (min c₀ 1 - L_N)⁻¹ * ‖u₁ - u₂‖) := by
  intro L ι
  obtain ⟨e, he_eq, he_norm⟩ := torus_h2_elliptic_isom d hc₀
  have hm_pos : 0 < min c₀ 1 := lt_min hc₀ zero_lt_one
  set q : ℝ := L_N * (min c₀ 1)⁻¹
  have hq_nn : 0 ≤ q := mul_nonneg hLN_nn (inv_nonneg.mpr hm_pos.le)
  have hq_lt : q < 1 := by
    dsimp only [q]
    rwa [mul_inv_lt_iff₀ hm_pos, one_mul]
  let T : TorusHs d 0 → TorusHs d 2 → TorusHs d 2 := fun u y ↦ e.symm (u - N (ι y))
  have hT_lip : ∀ u y₁ y₂, ‖T u y₁ - T u y₂‖ ≤ q * ‖y₁ - y₂‖ := fun u y₁ y₂ ↦ by
    dsimp only [T]
    rw [← map_sub, show u - N (ι y₁) - (u - N (ι y₂)) = -(N (ι y₁) - N (ι y₂)) by abel,
      map_neg, norm_neg]
    calc ‖e.symm (N (ι y₁) - N (ι y₂))‖
        ≤ ‖(e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)‖ * ‖N (ι y₁) - N (ι y₂)‖ :=
            (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm _
      _ ≤ (min c₀ 1)⁻¹ * (L_N * ‖ι y₁ - ι y₂‖) :=
            mul_le_mul he_norm (hN_lip _ _) (norm_nonneg _) (inv_nonneg.mpr hm_pos.le)
      _ = q * ‖ι (y₁ - y₂)‖ := by dsimp only [q]; rw [← map_sub]; ring
      _ ≤ q * (1 * ‖y₁ - y₂‖) :=
            mul_le_mul_of_nonneg_left
              ((ι.le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (torusEmbed_opNorm_le_one d (by norm_num))
                  (norm_nonneg _))) hq_nn
      _ = q * ‖y₁ - y₂‖ := by rw [one_mul]
  let qNN : ℝ≥0 := ⟨q, hq_nn⟩
  have hcontr : ∀ u, ContractingWith qNN (T u) := fun u ↦ by
    refine ⟨show (qNN : ℝ) < 1 from hq_lt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    rw [dist_eq_norm, dist_eq_norm, show (qNN : ℝ) = q from rfl]
    exact hT_lip u y₁ y₂
  have hfp : ∀ u, ∃ y : TorusHs d 2, Function.IsFixedPt (T u) y := fun u ↦
    let ⟨y, hy, _, _⟩ := (hcontr u).exists_fixedPoint (0 : TorusHs d 2) (edist_ne_top _ _)
    ⟨y, hy⟩
  choose S hS_fp using hfp
  have hLe : ∀ y : TorusHs d 2, L y = e y := fun y ↦
    by dsimp only [L]; rw [← he_eq]; rfl
  have hS_pde : ∀ u, L (S u) + N (ι (S u)) = u := fun u ↦ by
    have h1 : e (S u) = u - N (ι (S u)) := by
      have htmp := congrArg e (hS_fp u)
      simpa only [T, e.apply_symm_apply] using htmp.symm
    rw [hLe (S u), h1]; abel
  have hS_uniq : ∀ u y, L y + N (ι y) = u → y = S u := fun u y hy ↦ by
    have hfp_y : Function.IsFixedPt (T u) y := by
      dsimp only [Function.IsFixedPt, T]
      have hLy : e y = u - N (ι y) := by
        rw [← hLe y]; exact eq_sub_of_add_eq hy
      rw [← hLy, e.symm_apply_apply]
    exact ((hcontr u).fixedPoint_unique hfp_y).trans
      ((hcontr u).fixedPoint_unique (hS_fp u)).symm
  refine ⟨S, hS_pde, hS_uniq, fun u₁ u₂ ↦ ?_⟩
  have hdiff : S u₁ - S u₂ = e.symm ((u₁ - u₂) - (N (ι (S u₁)) - N (ι (S u₂)))) := by
    have h1 := hS_fp u₁
    have h2 := hS_fp u₂
    dsimp only [Function.IsFixedPt, T] at h1 h2
    calc S u₁ - S u₂
        = e.symm (u₁ - N (ι (S u₁))) - e.symm (u₂ - N (ι (S u₂))) := by
            conv_lhs => rw [← h1, ← h2]
      _ = e.symm ((u₁ - N (ι (S u₁))) - (u₂ - N (ι (S u₂)))) := (map_sub _ _ _).symm
      _ = e.symm ((u₁ - u₂) - (N (ι (S u₁)) - N (ι (S u₂)))) := by
            congr 1; abel
  have hι_lip : ‖ι (S u₁) - ι (S u₂)‖ ≤ ‖S u₁ - S u₂‖ := by
    rw [← map_sub]
    calc ‖ι (S u₁ - S u₂)‖ ≤ ‖ι‖ * ‖S u₁ - S u₂‖ := ι.le_opNorm _
      _ ≤ 1 * ‖S u₁ - S u₂‖ :=
          mul_le_mul_of_nonneg_right (torusEmbed_opNorm_le_one d (by norm_num)) (norm_nonneg _)
      _ = ‖S u₁ - S u₂‖ := one_mul _
  have hbd : ‖S u₁ - S u₂‖ ≤ (min c₀ 1)⁻¹ * ‖u₁ - u₂‖ + q * ‖S u₁ - S u₂‖ := by
    calc ‖S u₁ - S u₂‖
        = ‖e.symm ((u₁ - u₂) - (N (ι (S u₁)) - N (ι (S u₂))))‖ := by rw [hdiff]
      _ ≤ (min c₀ 1)⁻¹ * ‖(u₁ - u₂) - (N (ι (S u₁)) - N (ι (S u₂)))‖ :=
            ((e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _))
      _ ≤ (min c₀ 1)⁻¹ * (‖u₁ - u₂‖ + ‖N (ι (S u₁)) - N (ι (S u₂))‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (min c₀ 1)⁻¹ * (‖u₁ - u₂‖ + L_N * ‖ι (S u₁) - ι (S u₂)‖) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (hN_lip _ _)) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (min c₀ 1)⁻¹ * (‖u₁ - u₂‖ + L_N * ‖S u₁ - S u₂‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hι_lip hLN_nn))
              (inv_nonneg.mpr hm_pos.le)
      _ = (min c₀ 1)⁻¹ * ‖u₁ - u₂‖ + q * ‖S u₁ - S u₂‖ := by dsimp only [q]; ring
  have h1q : 0 < 1 - q := by linarith
  have hmul : (1 - q) * ‖S u₁ - S u₂‖ ≤ (min c₀ 1)⁻¹ * ‖u₁ - u₂‖ := by linarith
  have hdiv : ‖S u₁ - S u₂‖ ≤ (min c₀ 1)⁻¹ / (1 - q) * ‖u₁ - u₂‖ := by
    have := (le_div_iff₀' h1q).mpr hmul
    rwa [mul_div_right_comm] at this
  have hsimp : (min c₀ 1)⁻¹ / (1 - q) = (min c₀ 1 - L_N)⁻¹ := by
    have hsub_pos : 0 < min c₀ 1 - L_N := by linarith
    dsimp only [q]
    field_simp [hm_pos.ne', hsub_pos.ne']
  rwa [hsimp] at hdiv

/-- Discrete Fourier convolution `(a * b)(k) := ∑' j : ℤ^d, a(j) * b(k - j)`. -/
def torusConv (d : ℕ) (a b : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  fun k ↦ ∑' j : Fin d → ℤ, a j * b (k - j)

/-- Exact `ℓ¹(ℤ^d)` Banach algebra submultiplicativity of discrete Fourier convolution:
`∑' k, ‖(a * b) k‖ ≤ (∑' k, ‖a k‖) * (∑' k, ‖b k‖)`. -/
lemma torusConv_l1_summable_and_le (d : ℕ) {a b : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖)) (hb : Summable (fun k ↦ ‖b k‖)) :
    Summable (fun k ↦ ‖torusConv d a b k‖) ∧
    (∑' k : Fin d → ℤ, ‖torusConv d a b k‖) ≤
      (∑' k : Fin d → ℤ, ‖a k‖) * (∑' k : Fin d → ℤ, ‖b k‖) := by
  have hprod : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖a p.1‖ * ‖b p.2‖) :=
    ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let e : ((Fin d → ℤ) × (Fin d → ℤ)) ≃ ((Fin d → ℤ) × (Fin d → ℤ)) :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun p ↦ by ext i <;> simp
      right_inv := fun p ↦ by ext i <;> simp }
  have hprod_s : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖a p.1 * b (p.2 - p.1)‖) := by
    have := hprod.comp_injective e.symm.injective
    refine this.congr fun p ↦ ?_
    simp [e]
  have hrow : ∀ k : Fin d → ℤ, Summable (fun j : Fin d → ℤ ↦ ‖a j * b (k - j)‖) := fun k ↦
    (hprod_s.comp_injective (i := fun j ↦ (j, k)) (fun j₁ j₂ h ↦ congrArg Prod.fst h)).congr
      fun _ ↦ rfl
  have hpt : ∀ k : Fin d → ℤ, ‖torusConv d a b k‖ ≤ ∑' j : Fin d → ℤ, ‖a j * b (k - j)‖ :=
    fun k ↦ norm_tsum_le_tsum_norm (hrow k)
  let eSwap : ((Fin d → ℤ) × (Fin d → ℤ)) ≃ ((Fin d → ℤ) × (Fin d → ℤ)) :=
    Equiv.prodComm _ _
  have hprod_k : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖a p.2 * b (p.1 - p.2)‖) :=
    hprod_s.comp_injective eSwap.injective
  have hsum_row : Summable (fun k : Fin d → ℤ ↦ ∑' j : Fin d → ℤ, ‖a j * b (k - j)‖) :=
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod_k).2
  have hconv_sum : Summable (fun k : Fin d → ℤ ↦ ‖torusConv d a b k‖) :=
    hsum_row.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  refine ⟨hconv_sum, ?_⟩
  calc (∑' k : Fin d → ℤ, ‖torusConv d a b k‖)
      ≤ ∑' k : Fin d → ℤ, ∑' j : Fin d → ℤ, ‖a j * b (k - j)‖ :=
          hconv_sum.tsum_le_tsum hpt hsum_row
    _ = ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖a p.2 * b (p.1 - p.2)‖ :=
          (hprod_k.tsum_prod).symm
    _ = ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ‖a p.1‖ * ‖b p.2‖ := by
          have := (eSwap.trans e.symm).tsum_eq
            (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖a p.1‖ * ‖b p.2‖)
          simpa [eSwap, e, norm_mul] using this
    _ = (∑' k : Fin d → ℤ, ‖a k‖) * (∑' k : Fin d → ℤ, ‖b k‖) :=
          (ha.tsum_mul_tsum hb hprod).symm

/-- Continuous embedding `ℓ¹(ℤ^d) ↪ L²(𝕋^d) = TorusHs d 0` with norm `≤ 1`. -/
lemma memℓp_two_of_summable_norm (d : ℕ) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖)) :
    Memℓp a 2 ∧
    (∑' k : Fin d → ℤ, ‖a k‖ ^ 2) ≤ (∑' k : Fin d → ℤ, ‖a k‖) ^ 2 := by
  set S := ∑' k : Fin d → ℤ, ‖a k‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hpt : ∀ k : Fin d → ℤ, ‖a k‖ ^ 2 ≤ S * ‖a k‖ := fun k ↦ by
    have hle : ‖a k‖ ≤ S := ha.le_tsum k fun _ _ ↦ norm_nonneg _
    rw [sq]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hsq_sum : Summable (fun k : Fin d → ℤ ↦ ‖a k‖ ^ 2) :=
    (ha.mul_left S).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  have hmem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq_sum
  refine ⟨hmem, ?_⟩
  calc ∑' k : Fin d → ℤ, ‖a k‖ ^ 2
      ≤ ∑' k : Fin d → ℤ, S * ‖a k‖ := hsq_sum.tsum_le_tsum hpt (ha.mul_left S)
    _ = S ^ 2 := by rw [tsum_mul_left, sq]

lemma torusConv_comm (d : ℕ) (a b : (Fin d → ℤ) → ℂ) :
    torusConv d a b = torusConv d b a := by
  ext k
  unfold torusConv
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subLeft k
  have h := e.tsum_eq (fun j : Fin d → ℤ ↦ a j * b (k - j))
  rw [← h]
  refine tsum_congr fun j ↦ ?_
  change a (k - j) * b (k - (k - j)) = b j * a (k - j)
  rw [sub_sub_cancel, mul_comm]

lemma torusConv_sub_left (d : ℕ) {a₁ a₂ b : (Fin d → ℤ) → ℂ}
    (ha₁ : Summable (fun k ↦ ‖a₁ k‖)) (ha₂ : Summable (fun k ↦ ‖a₂ k‖))
    (hb : Summable (fun k ↦ ‖b k‖)) :
    torusConv d (a₁ - a₂) b = torusConv d a₁ b - torusConv d a₂ b := by
  have hb_bd : ∀ m : Fin d → ℤ, ‖b m‖ ≤ ∑' r, ‖b r‖ :=
    fun m ↦ hb.le_tsum m fun _ _ ↦ norm_nonneg _
  have h1 : ∀ k, Summable (fun j : Fin d → ℤ ↦ a₁ j * b (k - j)) := fun k ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb_bd (k - j)) (norm_nonneg _))
      (ha₁.mul_right (∑' m, ‖b m‖))
  have h2 : ∀ k, Summable (fun j : Fin d → ℤ ↦ a₂ j * b (k - j)) := fun k ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb_bd (k - j)) (norm_nonneg _))
      (ha₂.mul_right (∑' m, ‖b m‖))
  ext k; simp only [torusConv, Pi.sub_apply, sub_mul]
  exact (h1 k).tsum_sub (h2 k)

lemma torusConv_assoc (d : ℕ) {a b c : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖)) (hb : Summable (fun k ↦ ‖b k‖))
    (hc : Summable (fun k ↦ ‖c k‖)) :
    torusConv d (torusConv d a b) c = torusConv d a (torusConv d b c) := by
  ext k
  have hprod : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖a p.1 * b p.2 * c (k - p.1 - p.2)‖) := by
    have hB : ∀ m : Fin d → ℤ, ‖c m‖ ≤ ∑' r, ‖c r‖ :=
      fun m ↦ hc.le_tsum m fun _ _ ↦ norm_nonneg _
    exact ((ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right
      (∑' r, ‖c r‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hL : torusConv d (torusConv d a b) c k =
      ∑' p : (Fin d → ℤ) × (Fin d → ℤ), a p.1 * b p.2 * c (k - p.1 - p.2) := by
    unfold torusConv
    let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
      { toFun := fun p ↦ (p.1, p.1 + p.2)
        invFun := fun p ↦ (p.1, p.2 - p.1)
        left_inv := fun p ↦ by ext i <;> simp
        right_inv := fun p ↦ by ext i <;> simp }
    have hps : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
        a p.2 * b (p.1 - p.2) * c (k - p.1)) := by
      have h1 := (hprod.of_norm).comp_injective ((Equiv.prodComm _ _).trans e.symm).injective
      refine h1.congr fun p ↦ ?_
      simp [e, sub_sub]
    have h1 := hps.tsum_prod
    have h2 : ∑' x : Fin d → ℤ, (∑' y : Fin d → ℤ, a y * b (x - y)) * c (k - x) =
        ∑' x : Fin d → ℤ, ∑' y : Fin d → ℤ, a y * b (x - y) * c (k - x) :=
      tsum_congr fun x ↦ (tsum_mul_right).symm
    rw [h2, ← h1]
    have h3 := ((Equiv.prodComm _ _).trans e.symm).tsum_eq
      (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ a p.1 * b p.2 * c (k - p.1 - p.2))
    simpa [e, sub_sub] using h3
  have hR : torusConv d a (torusConv d b c) k =
      ∑' p : (Fin d → ℤ) × (Fin d → ℤ), a p.1 * b p.2 * c (k - p.1 - p.2) := by
    unfold torusConv
    have hps : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
        a p.1 * b p.2 * c (k - p.1 - p.2)) := hprod.of_norm
    rw [hps.tsum_prod]
    refine tsum_congr fun x ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun y ↦ by ring
  exact hL.trans hR.symm

/-- Cubic nonlinearity `y ↦ y³` as an explicit operator `H²(𝕋^d) → L²(𝕋^d)` for `d ≤ 3`,
defined via threefold Fourier convolution `ŷ * ŷ * ŷ`. -/
def torusCubicOp (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) : TorusHs d 0 :=
  let a := (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) y : (Fin d → ℤ) → ℂ)
  have ha := (torusH2_l1_embedding d hd y).1
  have ha2 := (torusConv_l1_summable_and_le d ha ha).1
  have ha3 := (torusConv_l1_summable_and_le d ha2 ha).1
  ⟨torusConv d (torusConv d a a) a, (memℓp_two_of_summable_norm d ha3).1⟩

/-- **Unconditional small-data Banach fixed-point existence and uniqueness for the cubic semilinear
elliptic PDE `(-Δ + c₀) y + y³ = u` in `H²(𝕋^d)` for ALL `d ≤ 3`** (including `d = 2, 3`, for
`‖u‖ ≤ m * R / 2` with `3 * C_d³ * R² ≤ m / 2`): zero assumed `hpde`, `L_isom`, or `hS_lip`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 9, Section 9.2" (relation := adapted)]
theorem torus_cubic_pde_exists_unique (d : ℕ) (hd : d ≤ 3) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let L := torusEllipticOp d (fun _ ↦ 1) c₀ 0
    let C_d := Real.sqrt (∑' k : Fin d → ℤ, torusWeight d (-2) k ^ 2)
    let m := min c₀ 1
    ∀ R : ℝ, 0 < R → 3 * C_d ^ 3 * R ^ 2 ≤ m / 2 →
      ∀ u : TorusHs d 0, ‖u‖ ≤ m * R / 2 →
        ∃! y : TorusHs d 2, ‖y‖ ≤ R ∧ L y + torusCubicOp d hd y = u := by
  intro L C_d m R hR hsmall u hu
  have hm_pos : 0 < m := lt_min hc₀ zero_lt_one
  have hCd_nn : 0 ≤ C_d := Real.sqrt_nonneg _
  obtain ⟨e, he_eq, he_norm⟩ := torus_h2_elliptic_isom d hc₀
  have hcub_norm : ∀ y : TorusHs d 2, ‖torusCubicOp d hd y‖ ≤ C_d ^ 3 * ‖y‖ ^ 3 := fun y ↦ by
    set a := (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) y : (Fin d → ℤ) → ℂ)
    have ⟨ha, ha_le⟩ := torusH2_l1_embedding d hd y
    have ⟨ha2, ha2_le⟩ := torusConv_l1_summable_and_le d ha ha
    have ⟨ha3, ha3_le⟩ := torusConv_l1_summable_and_le d ha2 ha
    have h2le := (memℓp_two_of_summable_norm d ha3).2
    have hnorm_sq : ‖torusCubicOp d hd y‖ ^ 2 ≤
        (∑' k, ‖torusConv d (torusConv d a a) a k‖) ^ 2 := by
      have hnr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
        (torusCubicOp d hd y)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnr
      rw [hnr]; exact h2le
    have h1 : ‖torusCubicOp d hd y‖ ≤ ∑' k, ‖torusConv d (torusConv d a a) a k‖ :=
      le_of_sq_le_sq hnorm_sq (tsum_nonneg fun _ ↦ norm_nonneg _)
    calc ‖torusCubicOp d hd y‖
        ≤ (∑' k, ‖torusConv d a a k‖) * (∑' k, ‖a k‖) := h1.trans ha3_le
      _ ≤ ((∑' k, ‖a k‖) * (∑' k, ‖a k‖)) * (∑' k, ‖a k‖) :=
            mul_le_mul_of_nonneg_right ha2_le (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ = (∑' k, ‖a k‖) ^ 3 := by ring
      _ ≤ (C_d * ‖y‖) ^ 3 :=
            pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) ha_le 3
      _ = C_d ^ 3 * ‖y‖ ^ 3 := mul_pow _ _ 3
  have hcub_lip : ∀ y₁ y₂ : TorusHs d 2, ‖y₁‖ ≤ R → ‖y₂‖ ≤ R →
      ‖torusCubicOp d hd y₁ - torusCubicOp d hd y₂‖ ≤ 3 * C_d ^ 3 * R ^ 2 * ‖y₁ - y₂‖ :=
    fun y₁ y₂ hy₁ hy₂ ↦ by
      set a := (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) y₁ : (Fin d → ℤ) → ℂ)
      set b := (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) y₂ : (Fin d → ℤ) → ℂ)
      have ⟨ha, ha_le⟩ := torusH2_l1_embedding d hd y₁
      have ⟨hb, hb_le⟩ := torusH2_l1_embedding d hd y₂
      have ⟨hab_d, hab_dle⟩ := torusH2_l1_embedding d hd (y₁ - y₂)
      have hab_eq : (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) (y₁ - y₂) : (Fin d → ℤ) → ℂ) =
          a - b := by
        ext k
        exact congrFun (congrArg Subtype.val
          (map_sub (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)) y₁ y₂)) k
      rw [hab_eq] at hab_d hab_dle
      have hA : ∑' k, ‖a k‖ ≤ C_d * R :=
        ha_le.trans (mul_le_mul_of_nonneg_left hy₁ hCd_nn)
      have hB : ∑' k, ‖b k‖ ≤ C_d * R :=
        hb_le.trans (mul_le_mul_of_nonneg_left hy₂ hCd_nn)
      have ⟨ha2, ha2_le⟩ := torusConv_l1_summable_and_le d ha ha
      have ⟨hb2, hb2_le⟩ := torusConv_l1_summable_and_le d hb hb
      have ⟨hab, hab_le⟩ := torusConv_l1_summable_and_le d ha hb
      have ⟨ht1, ht1_le⟩ := torusConv_l1_summable_and_le d hab_d ha2
      have ⟨ht2, ht2_le⟩ := torusConv_l1_summable_and_le d hab_d hab
      have ⟨ht3, ht3_le⟩ := torusConv_l1_summable_and_le d hab_d hb2
      have hfact : ∀ k, (torusCubicOp d hd y₁ - torusCubicOp d hd y₂) k =
          torusConv d (a - b) (torusConv d a a) k +
          torusConv d (a - b) (torusConv d a b) k +
          torusConv d (a - b) (torusConv d b b) k := fun k ↦ by
        have hsub1 : torusConv d (torusConv d a a) a - torusConv d (torusConv d b b) b =
            torusConv d (a - b) (torusConv d a a) +
            torusConv d (a - b) (torusConv d a b) +
            torusConv d (a - b) (torusConv d b b) := by
          have e2 := torusConv_sub_left d ha hb ha
          have e3 := torusConv_sub_left d ha hb hb
          have e4 := torusConv_assoc d hab_d ha ha
          have e5 := torusConv_assoc d hab_d ha hb
          have e6 := torusConv_assoc d hab_d hb hb
          have c2 : torusConv d (torusConv d a a) b = torusConv d (torusConv d a b) a := by
            calc torusConv d (torusConv d a a) b
                = torusConv d a (torusConv d a b) := torusConv_assoc d ha ha hb
              _ = torusConv d (torusConv d a b) a := torusConv_comm d _ _
          have hba : Summable (fun k ↦ ‖torusConv d b a k‖) := by
            rw [torusConv_comm d b a]; exact hab
          ext m
          have hstep1 : torusConv d (torusConv d a a) a m - torusConv d (torusConv d b b) b m =
              torusConv d (torusConv d (a - b) a) a m +
              torusConv d (torusConv d (a - b) a) b m +
              torusConv d (torusConv d (a - b) b) b m := by
            have f1 : torusConv d (torusConv d a a) a m - torusConv d (torusConv d b a) a m =
                torusConv d (torusConv d (a - b) a) a m := by
              rw [e2]; exact (congrFun (torusConv_sub_left d ha2 hba ha) m).symm
            have f2 : torusConv d (torusConv d a a) b m - torusConv d (torusConv d b a) b m =
                torusConv d (torusConv d (a - b) a) b m := by
              rw [e2]; exact (congrFun (torusConv_sub_left d ha2 hba hb) m).symm
            have f3 : torusConv d (torusConv d a b) b m - torusConv d (torusConv d b b) b m =
                torusConv d (torusConv d (a - b) b) b m := by
              rw [e3]; exact (congrFun (torusConv_sub_left d hab hb2 hb) m).symm
            have eq_ab1 : torusConv d (torusConv d b a) a m =
                torusConv d (torusConv d a a) b m := by
              rw [torusConv_comm d b a]; exact congrFun c2.symm m
            have eq_ab2 : torusConv d (torusConv d b a) b m =
                torusConv d (torusConv d a b) b m := by rw [torusConv_comm d b a]
            rw [← f1, ← f2, ← f3, eq_ab1, eq_ab2]; ring
          simp only [Pi.sub_apply, Pi.add_apply]
          rw [hstep1, congrFun e4 m, congrFun e5 m, congrFun e6 m]
        exact congrFun hsub1 k
      have hsum_t : Summable (fun k ↦ ‖(torusCubicOp d hd y₁ - torusCubicOp d hd y₂) k‖) :=
        ((ht1.add ht2).add ht3).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [hfact k]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hle_sum : ∑' k, ‖(torusCubicOp d hd y₁ - torusCubicOp d hd y₂) k‖ ≤
          3 * C_d ^ 3 * R ^ 2 * ‖y₁ - y₂‖ := by
        calc ∑' k, ‖(torusCubicOp d hd y₁ - torusCubicOp d hd y₂) k‖
            ≤ ∑' k, (‖torusConv d (a - b) (torusConv d a a) k‖ +
                ‖torusConv d (a - b) (torusConv d a b) k‖ +
                ‖torusConv d (a - b) (torusConv d b b) k‖) :=
                hsum_t.tsum_le_tsum (fun k ↦ by
                  rw [hfact k]
                  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
                  ((ht1.add ht2).add ht3)
          _ = (∑' k, ‖torusConv d (a - b) (torusConv d a a) k‖) +
                (∑' k, ‖torusConv d (a - b) (torusConv d a b) k‖) +
                (∑' k, ‖torusConv d (a - b) (torusConv d b b) k‖) := by
                rw [(ht1.add ht2).tsum_add ht3, ht1.tsum_add ht2]
          _ ≤ (∑' k, ‖(a - b) k‖) * ((∑' k, ‖a k‖) ^ 2 +
                (∑' k, ‖a k‖) * (∑' k, ‖b k‖) + (∑' k, ‖b k‖) ^ 2) := by
                have h1 := ht1_le.trans (mul_le_mul_of_nonneg_left ha2_le
                  (tsum_nonneg fun _ ↦ norm_nonneg _))
                have h2 := ht2_le.trans (mul_le_mul_of_nonneg_left hab_le
                  (tsum_nonneg fun _ ↦ norm_nonneg _))
                have h3 := ht3_le.trans (mul_le_mul_of_nonneg_left hb2_le
                  (tsum_nonneg fun _ ↦ norm_nonneg _))
                linarith
          _ ≤ (C_d * ‖y₁ - y₂‖) * ((C_d * R) ^ 2 + (C_d * R) * (C_d * R) + (C_d * R) ^ 2) :=
                mul_le_mul hab_dle (by
                  have hAn : 0 ≤ ∑' k : Fin d → ℤ, ‖a k‖ := tsum_nonneg fun _ ↦ norm_nonneg _
                  have hBn : 0 ≤ ∑' k : Fin d → ℤ, ‖b k‖ := tsum_nonneg fun _ ↦ norm_nonneg _
                  have hAA : (∑' k : Fin d → ℤ, ‖a k‖) ^ 2 ≤ (C_d * R) ^ 2 :=
                    pow_le_pow_left₀ hAn hA 2
                  have hBB : (∑' k : Fin d → ℤ, ‖b k‖) ^ 2 ≤ (C_d * R) ^ 2 :=
                    pow_le_pow_left₀ hBn hB 2
                  have hAB : (∑' k : Fin d → ℤ, ‖a k‖) * (∑' k : Fin d → ℤ, ‖b k‖) ≤
                      (C_d * R) * (C_d * R) :=
                    mul_le_mul hA hB hBn (mul_nonneg hCd_nn hR.le)
                  linarith)
                  (by positivity) (by positivity)
          _ = 3 * C_d ^ 3 * R ^ 2 * ‖y₁ - y₂‖ := by ring
      have h2le := (memℓp_two_of_summable_norm d hsum_t).2
      have hnr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
        (torusCubicOp d hd y₁ - torusCubicOp d hd y₂)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnr
      exact (le_of_sq_le_sq (by rw [hnr]; exact h2le) (tsum_nonneg fun _ ↦ norm_nonneg _)).trans
        hle_sum
  let B : Set (TorusHs d 2) := Metric.closedBall 0 R
  have hmaps : ∀ y ∈ B, e.symm (u - torusCubicOp d hd y) ∈ B := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    calc ‖e.symm (u - torusCubicOp d hd y)‖
        ≤ m⁻¹ * ‖u - torusCubicOp d hd y‖ :=
            ((e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _))
      _ ≤ m⁻¹ * (‖u‖ + ‖torusCubicOp d hd y‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ m⁻¹ * (m * R / 2 + C_d ^ 3 * R ^ 3) :=
            mul_le_mul_of_nonneg_left (add_le_add hu ((hcub_norm y).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 3) (by positivity))))
              (inv_nonneg.mpr hm_pos.le)
      _ ≤ m⁻¹ * (m * R / 2 + m * R / 2) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (by nlinarith [hsmall, hR]))
              (inv_nonneg.mpr hm_pos.le)
      _ = R := by field_simp [hm_pos.ne']; ring
  let T : B → B := fun y ↦ ⟨e.symm (u - torusCubicOp d hd y.1), hmaps y.1 y.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    have hy₁ : ‖y₁.1‖ ≤ R := mem_closedBall_zero_iff.mp y₁.2
    have hy₂ : ‖y₂.1‖ ≤ R := mem_closedBall_zero_iff.mp y₂.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num]
    change ‖e.symm (u - torusCubicOp d hd y₁.1) - e.symm (u - torusCubicOp d hd y₂.1)‖ ≤
      (1 / 2 : ℝ) * ‖y₁.1 - y₂.1‖
    rw [← map_sub,
      show u - torusCubicOp d hd y₁.1 - (u - torusCubicOp d hd y₂.1) =
        -(torusCubicOp d hd y₁.1 - torusCubicOp d hd y₂.1) by abel, map_neg, norm_neg]
    calc ‖e.symm (torusCubicOp d hd y₁.1 - torusCubicOp d hd y₂.1)‖
        ≤ m⁻¹ * ‖torusCubicOp d hd y₁.1 - torusCubicOp d hd y₂.1‖ :=
            ((e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _))
      _ ≤ m⁻¹ * (3 * C_d ^ 3 * R ^ 2 * ‖y₁.1 - y₂.1‖) :=
            mul_le_mul_of_nonneg_left (hcub_lip y₁.1 y₂.1 hy₁ hy₂) (inv_nonneg.mpr hm_pos.le)
      _ ≤ m⁻¹ * (m / 2 * ‖y₁.1 - y₂.1‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)) (inv_nonneg.mpr hm_pos.le)
      _ = (1 / 2 : ℝ) * ‖y₁.1 - y₂.1‖ := by field_simp [hm_pos.ne']
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let y0 : B := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have : Nonempty ↑B := ⟨y0⟩
  obtain ⟨y, hy_fp, _, _⟩ := hcontr.exists_fixedPoint y0 (edist_ne_top _ _)
  have hLe : ∀ z : TorusHs d 2, L z = e z := fun z ↦ by dsimp only [L]; rw [← he_eq]; rfl
  refine ⟨y.1, ⟨mem_closedBall_zero_iff.mp y.2, ?_⟩, ?_⟩
  · have h1 : e y.1 = u - torusCubicOp d hd y.1 := by
      have hfp : e.symm (u - torusCubicOp d hd y.1) = y.1 := congrArg Subtype.val hy_fp
      have htmp := congrArg e hfp
      simpa only [e.apply_symm_apply] using htmp.symm
    rw [hLe y.1, h1]; abel
  · rintro z ⟨hzR, hz_eq⟩
    have hzB : z ∈ B := mem_closedBall_zero_iff.mpr hzR
    have hz_fp : Function.IsFixedPt T ⟨z, hzB⟩ := by
      apply Subtype.ext
      change e.symm (u - torusCubicOp d hd z) = z
      rw [← eq_sub_of_add_eq hz_eq, hLe z, e.symm_apply_apply]
    exact congrArg Subtype.val
      ((hcontr.fixedPoint_unique hz_fp).trans (hcontr.fixedPoint_unique hy_fp).symm)

end SemilinearTorusPDEExistence

end OptimizationDynamics.OptimalControl.SemilinearTorusSSC
