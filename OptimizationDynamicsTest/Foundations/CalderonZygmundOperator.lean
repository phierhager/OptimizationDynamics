/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.CalderonZygmundOperator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regression tests for Calderón–Zygmund decomposition and Hörmander singular integrals

Verifies:
1. **1D Hilbert kernel** `K(x, y) = (x 0 - y 0)⁻¹`: Lipschitz kernel bound (`C_K = 2`) and exact
   Hörmander integral bound `B = 4` via `hormander_of_lip_kernel`.
2. **`d`-D Riesz-transform kernel** `K_i(x, y) = (x i - y i) / ‖x - y‖₂ ^ (d + 1)` (`∀ d ≥ 1`,
   `∀ i : Fin d`): exact Lipschitz kernel bound via 1D MVT along the segment `t ↦ y₀ + t (y - y₀)`
   and Hörmander integral bound via `hormander_of_lip_kernel`.
3. **Concrete `d = 2` Calderón–Zygmund decomposition** on `f = 4 · 1_{[0, 1)^2}` at `λ = 1`:
   verifies `calderon_zygmund_decomp` instantiates cleanly with exact `∫ ‖f‖ = 4`,
   `volume Ω ≤ 4`, `‖g‖ ≤ 4` a.e., `∫ ‖g‖² ≤ 16`, and `∑' p, ∫⁻ ‖b p‖ₑ ≤ 8`.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators
open OptimizationDynamics.Foundations.MeasureTheory.Integral.CalderonZygmundOperator

section CalderonZygmundTests

/-- **1D Hilbert kernel** `K(x, y) := (x 0 - y 0)⁻¹` on `Fin 1 → ℝ` satisfies the exact Hörmander
condition with constant `B = 4` (via `hormander_of_lip_kernel` with `C_K = 2`). -/
theorem hilbert_kernel_hormander (y y₀ : Fin 1 → ℝ) :
    ∫⁻ x in {x : Fin 1 → ℝ | 2 * ‖y - y₀‖ ≤ ‖x - y₀‖},
      ‖(x 0 - y 0)⁻¹ - (x 0 - y₀ 0)⁻¹‖ₑ ≤ ENNReal.ofReal 4 := by
  have hlip : ∀ a b x : Fin 1 → ℝ, 2 * ‖a - b‖ ≤ ‖x - b‖ →
      ‖(x 0 - a 0)⁻¹ - (x 0 - b 0)⁻¹‖ ≤ 2 * ‖a - b‖ / ‖x - b‖ ^ (1 + 1) := by
    intro a b x hxb
    have hnorm_eq : ∀ z : Fin 1 → ℝ, ‖z‖ = |z 0| := fun z ↦ by
      simp [Pi.norm_def]
    rw [hnorm_eq, hnorm_eq] at hxb ⊢
    simp only [Pi.sub_apply] at hxb ⊢
    by_cases h0 : a 0 = b 0
    · simp [h0]
    have hxb_pos : 0 < |x 0 - b 0| := by
      have hab_pos : 0 < |a 0 - b 0| := abs_pos.mpr (sub_ne_zero.mpr h0)
      linarith
    have hxa_ge : |x 0 - b 0| / 2 ≤ |x 0 - a 0| := by
      have htri : |x 0 - b 0| ≤ |x 0 - a 0| + |a 0 - b 0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x 0 - a 0) (a 0 - b 0)
      linarith
    have hxa_pos : 0 < |x 0 - a 0| := by linarith
    have hsub : (x 0 - a 0)⁻¹ - (x 0 - b 0)⁻¹ =
        (a 0 - b 0) / ((x 0 - a 0) * (x 0 - b 0)) := by
      field_simp [abs_pos.mp hxa_pos, abs_pos.mp hxb_pos]; ring
    rw [Real.norm_eq_abs, hsub, abs_div, abs_mul]
    calc |a 0 - b 0| / (|x 0 - a 0| * |x 0 - b 0|)
        ≤ |a 0 - b 0| / ((|x 0 - b 0| / 2) * |x 0 - b 0|) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hxa_ge hxb_pos.le)
      _ = 2 * |a 0 - b 0| / |x 0 - b 0| ^ (1 + 1) := by field_simp [hxb_pos.ne']
  have h := hormander_of_lip_kernel (d := 1) one_pos (by norm_num : (0 : ℝ) ≤ 2)
    (K := fun x y ↦ (x 0 - y 0)⁻¹) hlip y y₀
  norm_num at h ⊢
  exact h

/-- `d`-D Riesz-transform kernel `K_i(x, y) := (x i - y i) / (∑ j, (x j - y j)²)^((d + 1) / 2)`. -/
noncomputable def rieszKernel {d : ℕ} (i : Fin d) (x y : Fin d → ℝ) : ℝ :=
  (x i - y i) / (∑ j : Fin d, (x j - y j) ^ 2) ^ (((d : ℝ) + 1) / 2)

/-- **`d`-D Riesz-transform kernel satisfies the Hörmander condition (`∀ d ≥ 1`, `∀ i : Fin d`)**
via the Lipschitz criterion `hormander_of_lip_kernel`. -/
theorem riesz_kernel_hormander {d : ℕ} (hd : 0 < d) (i : Fin d) (y y₀ : Fin d → ℝ) :
    ∫⁻ x in {x : Fin d → ℝ | 2 * ‖y - y₀‖ ≤ ‖x - y₀‖},
      ‖rieszKernel i x y - rieszKernel i x y₀‖ₑ ≤
      ENNReal.ofReal (((d : ℝ) + 2) * (2 : ℝ) ^ (d + 1) * (d : ℝ) *
        (2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1)) := by
  let C_K : ℝ := ((d : ℝ) + 2) * (2 : ℝ) ^ (d + 1) * (d : ℝ)
  have hlip : ∀ a b x : Fin d → ℝ, 2 * ‖a - b‖ ≤ ‖x - b‖ →
      ‖rieszKernel i x a - rieszKernel i x b‖ ≤ C_K * ‖a - b‖ / ‖x - b‖ ^ (d + 1) := by
    intro a b x hxb
    by_cases hab : a = b
    · simp [hab]
    have hr_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hxb_pos : 0 < ‖x - b‖ := by linarith
    let e : Fin d → ℝ := a - b
    let S : ℝ → ℝ := fun t ↦ ∑ j : Fin d, (x j - (b j + t * e j)) ^ 2
    let p : ℝ := ((d : ℝ) + 1) / 2
    let γ : ℝ → ℝ := fun t ↦ (x i - (b i + t * e i)) * (S t) ^ (-p)
    have hS_lb : ∀ t ∈ Icc (0 : ℝ) 1, (‖x - b‖ / 2) ^ 2 ≤ S t := fun t ht ↦ by
      have hdist : ‖x - b‖ / 2 ≤ ‖x - (b + t • e)‖ := by
        have htri : ‖x - b‖ ≤ ‖x - (b + t • e)‖ + ‖t • e‖ := by
          have hsub : x - (b + t • e) + t • e = x - b := by abel
          simpa only [hsub] using norm_add_le (x - (b + t • e)) (t • e)
        have hte : ‖t • e‖ ≤ ‖e‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        linarith
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, ‖x - b‖ / 2 ≤ |x j₀ - (b j₀ + t * e j₀)| := by
        have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_max_image Finset.univ
          (fun j : Fin d ↦ |x j - (b j + t * e j)|) hne
        refine ⟨j₀, hdist.trans ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_)⟩
        simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          using hj₀_eq j (Finset.mem_univ j)
      calc (‖x - b‖ / 2) ^ 2 ≤ |x j₀ - (b j₀ + t * e j₀)| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hj₀ 2
        _ = (x j₀ - (b j₀ + t * e j₀)) ^ 2 := sq_abs _
        _ ≤ S t := Finset.single_le_sum (f := fun j : Fin d ↦ (x j - (b j + t * e j)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    have hγ_d : ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ D : ℝ, HasDerivAt γ D t ∧ |D| ≤ C_K * ‖a - b‖ / ‖x - b‖ ^ (d + 1) := fun t ht ↦ by
      have hSt_pos : 0 < S t := lt_of_lt_of_le (by positivity) (hS_lb t ht)
      have hS_d : HasDerivAt S (∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j)) t :=
        HasDerivAt.fun_sum fun j _ ↦ by
          have hl : HasDerivAt (fun s : ℝ ↦ x j - (b j + s * e j)) (-e j) t := by
            have := ((hasDerivAt_id t).mul_const (e j)).const_add (b j)
            simpa using this.const_sub (x j)
          exact (hl.pow 2).congr_deriv (by ring)
      have hpow_d : HasDerivAt (fun s : ℝ ↦ (S s) ^ (-p))
          ((-p) * (S t) ^ (-p - 1) * (∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j))) t :=
        ((Real.hasDerivAt_rpow_const (p := -p) (Or.inl hSt_pos.ne')).comp t hS_d).congr_deriv
          (by ring)
      have hnum_d : HasDerivAt (fun s : ℝ ↦ x i - (b i + s * e i)) (-e i) t := by
        have := ((hasDerivAt_id t).mul_const (e i)).const_add (b i)
        simpa using this.const_sub (x i)
      refine ⟨_, hnum_d.mul hpow_d, ?_⟩
      set s_n : ℝ := Real.sqrt (S t)
      have hsn_ge : ‖x - b‖ / 2 ≤ s_n := by
        have := Real.sqrt_le_sqrt (hS_lb t ht)
        rwa [Real.sqrt_sq (by positivity)] at this
      have hsn_pos : 0 < s_n := by linarith
      have hsn_sq : s_n ^ 2 = S t := Real.sq_sqrt hSt_pos.le
      have hei_le : |e i| ≤ ‖a - b‖ := by
        simpa [e, Real.norm_eq_abs] using norm_le_pi_norm (a - b) i
      have hxi_le : |x i - (b i + t * e i)| ≤ s_n := by
        have hsq : (x i - (b i + t * e i)) ^ 2 ≤ S t :=
          Finset.single_le_sum (f := fun j : Fin d ↦ (x j - (b j + t * e j)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs] at this
      have hSd_le : |∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j)| ≤
          2 * (d : ℝ) * s_n * ‖a - b‖ := by
        calc |∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j)|
            ≤ ∑ j : Fin d, |-(2 * (x j - (b j + t * e j)) * e j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, (2 * s_n * ‖a - b‖) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              have hj_le : |x j - (b j + t * e j)| ≤ s_n := by
                have hsq : (x j - (b j + t * e j)) ^ 2 ≤ S t :=
                  Finset.single_le_sum (f := fun l : Fin d ↦ (x l - (b l + t * e l)) ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
                have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs] at this
              have hej : |e j| ≤ ‖a - b‖ := by
                simpa [e, Real.norm_eq_abs] using norm_le_pi_norm (a - b) j
              exact mul_le_mul (mul_le_mul_of_nonneg_left hj_le (by norm_num)) hej
                (abs_nonneg _) (by positivity)
          _ = 2 * (d : ℝ) * s_n * ‖a - b‖ := by simp [Finset.sum_const]; ring
      have hSt_pow1 : (S t) ^ (-p) = (s_n ^ (d + 1))⁻¹ := by
        rw [← hsn_sq, ← Real.rpow_natCast s_n 2, ← Real.rpow_mul hsn_pos.le,
          show ((2 : ℕ) : ℝ) * (-p) = -((d + 1 : ℕ) : ℝ) by dsimp [p]; push_cast; ring,
          Real.rpow_neg hsn_pos.le, Real.rpow_natCast]
      have hSt_pow2 : (S t) ^ (-p - 1) = (s_n ^ (d + 3))⁻¹ := by
        rw [← hsn_sq, ← Real.rpow_natCast s_n 2, ← Real.rpow_mul hsn_pos.le,
          show ((2 : ℕ) : ℝ) * (-p - 1) = -((d + 3 : ℕ) : ℝ) by dsimp [p]; push_cast; ring,
          Real.rpow_neg hsn_pos.le, Real.rpow_natCast]
      have h1 : |(-e i) * (S t) ^ (-p)| ≤ ‖a - b‖ / s_n ^ (d + 1) := by
        rw [abs_mul, abs_neg, hSt_pow1, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hsn_pos.le _)),
          ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hei_le (by positivity)
      have h2 : |(x i - (b i + t * e i)) * ((-p) * (S t) ^ (-p - 1) *
            (∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j)))| ≤
          ((d : ℝ) + 1) * (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1) := by
        rw [abs_mul (x i - (b i + t * e i)), abs_mul ((-p) * (S t) ^ (-p - 1)),
          abs_mul (-p), abs_neg, abs_of_pos (by dsimp [p]; positivity : 0 < p),
          hSt_pow2, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hsn_pos.le _))]
        calc |x i - (b i + t * e i)| * (p * (s_n ^ (d + 3))⁻¹ *
                |∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j)|)
            ≤ s_n * (p * (s_n ^ (d + 3))⁻¹ * (2 * (d : ℝ) * s_n * ‖a - b‖)) :=
              mul_le_mul hxi_le (mul_le_mul_of_nonneg_left hSd_le (by positivity))
                (by positivity) hsn_pos.le
          _ = ((d : ℝ) + 1) * (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1) := by
              dsimp [p]; rw [show s_n ^ (d + 3) = s_n ^ (d + 1) * s_n ^ 2 by rw [← pow_add]]
              field_simp [hsn_pos.ne']
      have hsum_le : |(-e i) * (S t) ^ (-p) + (x i - (b i + t * e i)) *
            ((-p) * (S t) ^ (-p - 1) *
              (∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j)))| ≤
          ((d : ℝ) + 2) * (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1) := by
        have htri := abs_add_le ((-e i) * (S t) ^ (-p))
          ((x i - (b i + t * e i)) *
            ((-p) * (S t) ^ (-p - 1) *
              (∑ j : Fin d, -(2 * (x j - (b j + t * e j)) * e j))))
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        calc _ ≤ ‖a - b‖ / s_n ^ (d + 1) + ((d : ℝ) + 1) * (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1) :=
              htri.trans (add_le_add h1 h2)
          _ ≤ (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1) +
                ((d : ℝ) + 1) * (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1) :=
              add_le_add (div_le_div_of_nonneg_right
                (le_mul_of_one_le_left (norm_nonneg _) hd1) (by positivity)) le_rfl
          _ = ((d : ℝ) + 2) * (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1) := by ring
      refine hsum_le.trans ?_
      calc ((d : ℝ) + 2) * (d : ℝ) * ‖a - b‖ / s_n ^ (d + 1)
          ≤ ((d : ℝ) + 2) * (d : ℝ) * ‖a - b‖ / (‖x - b‖ / 2) ^ (d + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hsn_ge (d + 1))
        _ = C_K * ‖a - b‖ / ‖x - b‖ ^ (d + 1) := by
            dsimp [C_K]; rw [div_pow]; field_simp [hxb_pos.ne']
    choose D hD_deriv hD_bd using hγ_d
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ)
      (f' := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then D t ht else 0) (s := Icc (0 : ℝ) 1)
      (C := C_K * ‖a - b‖ / ‖x - b‖ ^ (d + 1))
      (fun t ht ↦ by
        rw [dite_eq_left ht]; exact (hD_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by rw [dite_eq_left ht, Real.norm_eq_abs]; exact hD_bd t ht)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hγ1 : γ 1 = rieszKernel i x a := by
      simp [γ, S, e, p, rieszKernel, div_eq_mul_inv, Real.rpow_neg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hγ0 : γ 0 = rieszKernel i x b := by
      simp [γ, S, p, rieszKernel, div_eq_mul_inv, Real.rpow_neg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa [hγ1, hγ0] using hmvt
  exact hormander_of_lip_kernel hd (by dsimp [C_K]; positivity) hlip y y₀

/-- Concrete `d = 2` Calderón–Zygmund decomposition test on `f = 4 · 1_{[0, 1)^2}` at `λ = 1`. -/
example :
    let f : (Fin 2 → ℝ) → ℝ := (czCube 0 (0 : Fin 2 → ℤ)).indicator fun _ ↦ 4
    ∃ (S : Set (ℤ × (Fin 2 → ℤ))) (g : (Fin 2 → ℝ) → ℝ) (b : S → (Fin 2 → ℝ) → ℝ),
      S.Countable ∧
      (∀ x, f x = g x + ∑' p : S, b p x) ∧
      (∀ᵐ x ∂volume, ‖g x‖ ≤ 4) ∧
      (∫ x, ‖g x‖ ^ 2 ≤ 16) ∧
      volume (⋃ p : S, czCube p.1.1 p.1.2) ≤ ENNReal.ofReal 4 ∧
      (∑' p : S, ∫⁻ x, ‖b p x‖ₑ ≤ ENNReal.ofReal 8) := by
  intro f
  have hf_int : Integrable f volume :=
    (integrableOn_const (hs := (volume_czCube_lt_top (0 : ℤ) (0 : Fin 2 → ℤ)).ne)
      ).integrable_indicator (measurableSet_czCube 0 0)
  have hf_l1 : ∫ x, ‖f x‖ = 4 := by
    have h1 : (fun x : Fin 2 → ℝ ↦ ‖f x‖) =
        (czCube 0 (0 : Fin 2 → ℤ)).indicator fun _ ↦ (4 : ℝ) := by
      funext x; by_cases hx : x ∈ czCube 0 (0 : Fin 2 → ℤ) <;> simp [f, hx]
    rw [h1, integral_indicator (measurableSet_czCube 0 0), setIntegral_const, Measure.real,
      volume_czCube]
    norm_num
  obtain ⟨S, g, b, hcnt, _, _, _, hdec, _, hgb, _, hg2, hvol, _, hbl1⟩ :=
    calderon_zygmund_decomp (d := 2) (by decide) hf_int (lam := 1) one_pos
  refine ⟨S, g, b, hcnt, hdec, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgb] with x hx; norm_num at hx; exact hx
  · rw [hf_l1] at hg2; linarith
  · rw [hf_l1] at hvol; exact hvol.trans_eq (by norm_num)
  · rw [hf_l1] at hbl1; exact hbl1.trans_eq (by norm_num)

end CalderonZygmundTests
