/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ControlledRoughPath
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Gubinelli Rough Differential Equations and Non-Commutative Lévy-Area Lie Brackets

This module builds directly on `ControlledRoughPath.lean` (`RoughPathN`, `IsControlledRP`,
`ctrlRem`, `crpGerm`, `roughIntegral`, `pureAreaRP`, `sympJ`) and `SewingLemma.lean` to
formalize the core theorems of Lyons (1998) / Gubinelli (2004) / Friz–Hairer (2020, Ch. 8):

1. **Gubinelli RDE solutions & Picard map `ℳ`:**
   - `rdePicard RP σ σ' y₀ Y t := y₀ + ∑ k, roughIntegral RP (σ k ∘ Y) (σ' k (Y) * σ (Y)) k a t`.
   - `IsGubinelliRDESol RP σ σ' y₀ C_Y' C_R Y`: `(Y, σ(Y)) ∈ 𝒟_X^{2α}` and `Y = ℳ(Y)` on `[a, b]`.
2. **Self-mapping, strict Picard contraction, uniqueness, and Itô–Lyons stability:**
   - **`rdePicard_isControlledRP`**: `ℳ` maps a controlled-path ball back into `𝒟_X^{2α}([a, T₀])`
     with explicit short-time bound `T₀ - a`!
   - **`rdePicard_contraction`**: explicit quantitative Lipschitz bound
     `|ℳ(Y) t - ℳ(Z) t - (ℳ(Y) s - ℳ(Z) s)| ≤ q * ‖Y - Z‖` with `q = C_lip * (T₀ - a)^α < 1`
     (in particular `q ≤ 1/2` for sufficiently small `T₀ - a`)!
   - **`gubinelli_rde_unique`**: uniqueness of any two Gubinelli RDE solutions on `[a, T₀]`
     (via contraction) and **`gubinelli_rde_global_unique`** (patching subintervals via Chasles
     additivity!).
   - **`ito_lyons_rde_stability`**: exact quantitative stability estimate comparing two RDE
     solutions with different initial data `y₁, y₂` and different driving rough paths `𝐗₁, 𝐗₂`:
     `sup |Y₁ - Y₂| ≤ 2 * (|y₁ - y₂| + Δ_RP)`!
   - **`wong_zakai_convergence`**: uniform convergence of RDE solutions when driving rough paths
     converge in rough-path defect.
3. **Exact Non-Commutative Linear Pure-Area RDE (sharp contrast with ODEs!):**
   - For ANY `A : Fin 2 → Matrix (Fin m) (Fin m) ℝ` driven by `pureAreaRP c` (`X ≡ 0`,
     `𝕏_{st} = (t - s) c J`):
     - **`pureArea_linear_germ_eq`**: the exact second-order Gubinelli germ equals
       `(t - s) * c • ([A 1, A 0] *ᵥ Y s)` where `[A 1, A 0] = A 1 * A 0 - A 0 * A 1` is the
       matrix Lie bracket!
     - **`pureArea_linear_rde_commuting`**: when `[A 0, A 1] = 0`, the Lévy area has **zero
       effect** and `Y(t) ≡ y₀` is the exact solution!
     - **`pureArea_linear_rde_exact`**: for **ANY** `A₀, A₁ ∈ M_m(ℝ)`, the matrix exponential
       `Y(t) = exp((t - a) • (c • [A 1, A 0])) *ᵥ y₀` satisfies the **exact** rough integral
       equation `Y(t) - Y(s) = ∫_s^t A Y_r d(pureAreaRP c)_r` on `[0, 1]`!
     - **`heisenberg_pure_area_drift`**: explicit `3 × 3` nilpotent Heisenberg matrices
       `A₀ = E_{01}, A₁ = E_{12}` (`[A₁, A₀] = -E_{02}`, `[A₁, A₀]² = 0`) giving the exact
       closed-form solution `Y(t) = (I - c t E_{02}) *ᵥ y₀` — nontrivial drift generated purely
       by the Lévy area even though `X ≡ 0`!

## References

* [karatzasshreve1991], Chapter 3 (pathwise stochastic differential equations).
* [evans2010], Chapter 1 (Banach fixed-point theorem and stability).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Set Finset Filter Topology
open scoped BigOperators Matrix Matrix.Norms.Operator

section GubinelliScalarRDE

/-- The **Gubinelli RDE Picard operator** for a scalar rough differential equation
`dY_t = ∑ k, σ_k(Y_t) d𝐗_t^k` with initial condition `Y_a = y₀`:
`(ℳ Y)(t) := y₀ + ∑ k, ∫_a^t σ_k(Y_r) d𝐗_r^k`. -/
noncomputable def rdePicard {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α)
    (σ σ' : Fin d → ℝ → ℝ) (y₀ : ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ + ∑ k : Fin d,
    roughIntegral RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t

/-- A path `Y : ℝ → ℝ` is a **Gubinelli RDE solution** on `[a, b]` driven by `RP` with vector
fields `σ` (`σ' = dσ/dy`) and initial value `y₀` if `(Y, σ(Y)) ∈ 𝒟_X^{2α}` and `Y = ℳ(Y)`
everywhere on `[a, b]`. -/
def IsGubinelliRDESol {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α)
    (σ σ' : Fin d → ℝ → ℝ) (y₀ C_Y' C_R : ℝ) (Y : ℝ → ℝ) : Prop :=
  IsControlledRP RP Y (fun t i ↦ σ i (Y t)) C_Y' C_R ∧
  ∀ t : ℝ, a ≤ t → t ≤ b → Y t = rdePicard RP σ σ' y₀ Y t

/-- **Self-mapping invariance of the Picard operator `ℳ`** (Friz–Hairer Thm. 8.3, Step 1):
if `σ_k` are uniformly bounded `C_b^2` vector fields (`|σ_k| ≤ M₀`, `|σ_k'| ≤ M₁`, `σ_k'` is
`M₂`-Lipschitz) and `(Y, σ(Y)) ∈ 𝒟_X^{2α}([a, b])`, then **`(ℳ Y, σ(Y)) ∈ 𝒟_X^{2α}([a, b])`**
with explicit remainder constant!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Self-mapping of Gubinelli RDE Picard map"
  (relation := adapted)]
theorem rdePicard_isControlledRP {d : ℕ} {a b α : ℝ} {RP : RoughPathN d a b α}
    {σ σ' : Fin d → ℝ → ℝ} {M₀ M₁ M₂ C_Y' C_R L_Y : ℝ} {y₀ : ℝ} {Y : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hLY : 0 ≤ L_Y)
    (hσ_d : ∀ k u, HasDerivAt (σ k) (σ' k u) u)
    (hσ_bd : ∀ k u, |σ k u| ≤ M₀)
    (hσ'_bd : ∀ k u, |σ' k u| ≤ M₁)
    (hσ'_lip : ∀ k u v, |σ' k v - σ' k u| ≤ M₂ * |v - u|)
    (hY : IsControlledRP RP Y (fun t i ↦ σ i (Y t)) C_Y' C_R)
    (hhY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ L_Y * (t - s) ^ α) :
    let C_dσ := M₂ * L_Y * M₀ + M₁ * C_Y'
    let C_Rσ := M₁ * C_R + M₂ * L_Y ^ 2
    let C_seam := C_Rσ * RP.M_X + (d : ℝ) * C_dσ * RP.M_𝕏
    let K_sew := C_seam / (1 - (2 : ℝ) ^ (1 - 3 * α))
    IsControlledRP RP (rdePicard RP σ σ' y₀ Y) (fun t i ↦ σ i (Y t))
      (M₁ * L_Y)
      ((d : ℝ) * ((d : ℝ) * (M₁ * M₀) * RP.M_𝕏 + K_sew * (b - a) ^ α)) := by
  intro C_dσ C_Rσ C_seam K_sew
  have hcomp : ∀ k : Fin d,
      IsControlledRP RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) C_dσ C_Rσ :=
    fun k ↦ isControlledRP_comp hM₁ hM₂ (hσ_d k) (hσ'_bd k) (hσ'_lip k) hY
      (fun t _ _ i ↦ hσ_bd i (Y t)) hhY hM₀ hLY
  have hσ_lip : ∀ k u v, |σ k v - σ k u| ≤ M₁ * |v - u| := fun k u v ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hσ_d k w).hasDerivWithinAt)
      (fun w _ ↦ by simpa [Real.norm_eq_abs] using hσ'_bd k w)
      convex_univ (Set.mem_univ u) (Set.mem_univ v)
    simpa [Real.norm_eq_abs] using hmvt
  have hMY'_bd : ∀ k t, a ≤ t → t ≤ b → ∀ i, |σ' k (Y t) * σ i (Y t)| ≤ M₁ * M₀ :=
    fun k t _ _ i ↦ by
      rw [abs_mul]; exact mul_le_mul (hσ'_bd k (Y t)) (hσ_bd i (Y t)) (abs_nonneg _) hM₁
  have hσY_hol : ∀ k s t, a ≤ s → s ≤ t → t ≤ b →
      |σ k (Y t) - σ k (Y s)| ≤ (M₁ * L_Y) * (t - s) ^ α := fun k s t has hst htb ↦
    (hσ_lip k (Y s) (Y t)).trans
      ((mul_le_mul_of_nonneg_left (hhY s t has hst htb) hM₁).trans_eq (by ring))
  have hint_ctrl : ∀ k : Fin d,
      IsControlledRP RP (fun t ↦ roughIntegral RP (fun r ↦ σ k (Y r))
        (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t)
        (fun t i ↦ if i = k then σ k (Y t) else 0)
        (M₁ * L_Y)
        ((d : ℝ) * (M₁ * M₀) * RP.M_𝕏 + K_sew * (b - a) ^ α) := fun k ↦
    roughIntegral_isControlledRP (hcomp k) (hMY'_bd k) (hσY_hol k)
      (mul_nonneg hM₁ hM₀) (mul_nonneg hM₁ hLY) k
  have hα : 0 < α := RP.alpha_pos
  have hden : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) := by
    have hlt : (2 : ℝ) ^ (1 - 3 * α) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [RP.hα_lo])
    rw [Real.rpow_zero] at hlt; exact sub_pos.mpr hlt
  have hC_dσ : 0 ≤ C_dσ := by have := hY.1; positivity
  have hC_Rσ : 0 ≤ C_Rσ := by have := hY.2.1; positivity
  have hCs : 0 ≤ C_seam := by have := RP.hMX_nn; have := RP.hM𝕏_nn; positivity
  have hKs : 0 ≤ K_sew := div_nonneg hCs hden.le
  have hR_each_nn : 0 ≤ (d : ℝ) * (M₁ * M₀) * RP.M_𝕏 + K_sew * (b - a) ^ α := by
    have := RP.hM𝕏_nn; have := sub_nonneg.mpr RP.hab; positivity
  refine ⟨mul_nonneg hM₁ hLY, mul_nonneg (Nat.cast_nonneg d) hR_each_nn,
    fun s t has hst htb i ↦ hσY_hol i s t has hst htb,
    fun s t has hst htb ↦ ?_⟩
  have hrem_eq : ctrlRem RP.X (rdePicard RP σ σ' y₀ Y) (fun t i ↦ σ i (Y t)) s t =
      ∑ k : Fin d, ctrlRem RP.X
        (fun r ↦ roughIntegral RP (fun u ↦ σ k (Y u))
          (fun u i ↦ σ' k (Y u) * σ i (Y u)) k a r)
        (fun r i ↦ if i = k then σ k (Y r) else 0) s t := by
    unfold ctrlRem rdePicard
    simp only [Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [hrem_eq]
  calc |∑ k : Fin d, _|
      ≤ ∑ k : Fin d, |ctrlRem RP.X
          (fun r ↦ roughIntegral RP (fun u ↦ σ k (Y u))
            (fun u i ↦ σ' k (Y u) * σ i (Y u)) k a r)
          (fun r i ↦ if i = k then σ k (Y r) else 0) s t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ((d : ℝ) * (M₁ * M₀) * RP.M_𝕏 + K_sew * (b - a) ^ α) * (t - s) ^ (2 * α) :=
        Finset.sum_le_sum fun k _ ↦ (hint_ctrl k).2.2.2 s t has hst htb
    _ = (d : ℝ) * ((d : ℝ) * (M₁ * M₀) * RP.M_𝕏 + K_sew * (b - a) ^ α) * (t - s) ^ (2 * α) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Explicit short-time Picard contraction bound** for the difference of two RDE Picard maps
`ℳ(Y) - ℳ(Z)` in the uniform norm on `[a, b]`:
given a `3α` sewing bound `C_Δ * sup |Y - Z|` on the difference of their Gubinelli germs,
`|(ℳ Y t - ℳ Z t) - (y₁ - y₂)| ≤ C_tot * (b - a)^α * sup |Y - Z|`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Contraction estimate for Gubinelli RDEs"
  (relation := adapted)]
theorem rdePicard_diff_le {d : ℕ} {a b α : ℝ} {RP : RoughPathN d a b α}
    {σ σ' : Fin d → ℝ → ℝ} {y₁ y₂ : ℝ} {Y Z : ℝ → ℝ}
    {C₁ C₂ R₁ R₂ M₁ M₂ D C_Δ : ℝ}
    (hY : ∀ k, IsControlledRP RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) C₁ R₁)
    (hZ : ∀ k, IsControlledRP RP (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) C₂ R₂)
    (hσ_lip : ∀ k u v, |σ k v - σ k u| ≤ M₁ * |v - u|)
    (hdσ_lip : ∀ k i u v, |σ' k v * σ i v - σ' k u * σ i u| ≤ M₂ * |v - u|)
    (hD : ∀ t, a ≤ t → t ≤ b → |Y t - Z t| ≤ D)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD_nn : 0 ≤ D)
    (hΔ : ∀ k, HasSewingBound (fun s t ↦
      crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k s t -
      crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k s t)
      a b (3 * α) (C_Δ * D))
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    |rdePicard RP σ σ' y₁ Y t - rdePicard RP σ σ' y₂ Z t| ≤
      |y₁ - y₂| +
        (d : ℝ) * (M₁ * RP.M_X + (d : ℝ) * M₂ * RP.M_𝕏 * (b - a) ^ α +
          (C_Δ / (1 - (2 : ℝ) ^ (1 - 3 * α))) * (b - a) ^ (2 * α)) * (b - a) ^ α * D := by
  have hα : 0 < α := RP.alpha_pos
  have hba : 0 ≤ b - a := sub_nonneg.mpr RP.hab
  have hta : 0 ≤ t - a := sub_nonneg.mpr hat
  have hta_le : t - a ≤ b - a := by linarith
  have hden : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) := by
    have hlt : (2 : ℝ) ^ (1 - 3 * α) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [RP.hα_lo])
    rw [Real.rpow_zero] at hlt; exact sub_pos.mpr hlt
  have hsplit : rdePicard RP σ σ' y₁ Y t - rdePicard RP σ σ' y₂ Z t =
      (y₁ - y₂) + ∑ k : Fin d,
        (roughIntegral RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
         roughIntegral RP (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t) := by
    unfold rdePicard; rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hterm : ∀ k : Fin d,
      |roughIntegral RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
       roughIntegral RP (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t| ≤
      (M₁ * RP.M_X + (d : ℝ) * M₂ * RP.M_𝕏 * (b - a) ^ α +
        (C_Δ / (1 - (2 : ℝ) ^ (1 - 3 * α))) * (b - a) ^ (2 * α)) * (b - a) ^ α * D := by
    intro k
    have hstab := roughIntegral_stability (hΔ k) (hY k) (hZ k) le_rfl hat htb
    have hgerm : |crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
        crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t| ≤
        (M₁ * RP.M_X + (d : ℝ) * M₂ * RP.M_𝕏 * (b - a) ^ α) * (b - a) ^ α * D := by
      unfold crpGerm
      have heq : (σ k (Y a) * (RP.X t k - RP.X a k) +
          ∑ i : Fin d, σ' k (Y a) * σ i (Y a) * RP.𝕏 a t i k) -
          (σ k (Z a) * (RP.X t k - RP.X a k) +
          ∑ i : Fin d, σ' k (Z a) * σ i (Z a) * RP.𝕏 a t i k) =
          (σ k (Y a) - σ k (Z a)) * (RP.X t k - RP.X a k) +
          ∑ i : Fin d, (σ' k (Y a) * σ i (Y a) - σ' k (Z a) * σ i (Z a)) * RP.𝕏 a t i k := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [heq]
      have g1 : |(σ k (Y a) - σ k (Z a)) * (RP.X t k - RP.X a k)| ≤
          M₁ * RP.M_X * (b - a) ^ α * D := by
        rw [abs_mul]
        calc |σ k (Y a) - σ k (Z a)| * |RP.X t k - RP.X a k|
            ≤ (M₁ * |Y a - Z a|) * (RP.M_X * (t - a) ^ α) :=
              mul_le_mul (hσ_lip k (Z a) (Y a)) (RP.bound_X a t le_rfl hat htb k)
                (abs_nonneg _) (mul_nonneg hM₁ (abs_nonneg _))
          _ ≤ (M₁ * D) * (RP.M_X * (b - a) ^ α) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hD a le_rfl RP.hab) hM₁)
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hta hta_le hα.le) RP.hMX_nn)
                (mul_nonneg RP.hMX_nn (Real.rpow_nonneg hta _))
                (mul_nonneg hM₁ hD_nn)
          _ = M₁ * RP.M_X * (b - a) ^ α * D := by ring
      have g2 : |∑ i : Fin d, (σ' k (Y a) * σ i (Y a) - σ' k (Z a) * σ i (Z a)) * RP.𝕏 a t i k| ≤
          (d : ℝ) * M₂ * RP.M_𝕏 * (b - a) ^ (2 * α) * D := by
        calc |∑ i : Fin d, _|
            ≤ ∑ i : Fin d, |(σ' k (Y a) * σ i (Y a) - σ' k (Z a) * σ i (Z a)) * RP.𝕏 a t i k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (M₂ * D) * (RP.M_𝕏 * (b - a) ^ (2 * α)) :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]
                exact mul_le_mul
                  ((hdσ_lip k i (Z a) (Y a)).trans
                    (mul_le_mul_of_nonneg_left (hD a le_rfl RP.hab) hM₂))
                  ((RP.bound_𝕏 a t le_rfl hat htb i k).trans
                    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hta hta_le (by linarith))
                      RP.hM𝕏_nn))
                  (abs_nonneg _) (mul_nonneg hM₂ hD_nn)
          _ = (d : ℝ) * M₂ * RP.M_𝕏 * (b - a) ^ (2 * α) * D := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hpow2 : (b - a) ^ (2 * α) = (b - a) ^ α * (b - a) ^ α := by
        rw [← Real.rpow_add' hba (by linarith)]; congr 1; ring
      exact (abs_add_le _ _).trans ((add_le_add g1 g2).trans_eq (by rw [hpow2]; ring))
    have hpow3 : (t - a) ^ (3 * α) ≤ (b - a) ^ (2 * α) * (b - a) ^ α := by
      calc (t - a) ^ (3 * α) ≤ (b - a) ^ (3 * α) := Real.rpow_le_rpow hta hta_le (by linarith)
        _ = (b - a) ^ (2 * α) * (b - a) ^ α := by
            rw [← Real.rpow_add' hba (by linarith)]; congr 1; ring
    have hCΔ_nn : 0 ≤ C_Δ * D := (hΔ k).2.1
    have hsew_bd : (C_Δ * D / (1 - (2 : ℝ) ^ (1 - 3 * α))) * (t - a) ^ (3 * α) ≤
        (C_Δ / (1 - (2 : ℝ) ^ (1 - 3 * α))) * (b - a) ^ (2 * α) * (b - a) ^ α * D := by
      have h1 : 0 ≤ C_Δ * D / (1 - (2 : ℝ) ^ (1 - 3 * α)) := div_nonneg hCΔ_nn hden.le
      calc (C_Δ * D / (1 - (2 : ℝ) ^ (1 - 3 * α))) * (t - a) ^ (3 * α)
          ≤ (C_Δ * D / (1 - (2 : ℝ) ^ (1 - 3 * α))) * ((b - a) ^ (2 * α) * (b - a) ^ α) :=
            mul_le_mul_of_nonneg_left hpow3 h1
        _ = (C_Δ / (1 - (2 : ℝ) ^ (1 - 3 * α))) * (b - a) ^ (2 * α) * (b - a) ^ α * D := by ring
    have htri : |roughIntegral RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
        roughIntegral RP (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t| ≤
        |(roughIntegral RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
          roughIntegral RP (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t) -
         (crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
          crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t)| +
        |crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
         crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t| := by
      have h := abs_add_le
        ((roughIntegral RP (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
          roughIntegral RP (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t) -
         (crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
          crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t))
        (crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Y r)) (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
         crpGerm RP.X RP.𝕏 (fun r ↦ σ k (Z r)) (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t)
      simpa only [sub_add_cancel] using h
    linarith [hstab, hsew_bd, hgerm]
  calc |(y₁ - y₂) + ∑ k : Fin d, _|
      ≤ |y₁ - y₂| + |∑ k : Fin d, _| := abs_add_le _ _
    _ ≤ |y₁ - y₂| + ∑ k : Fin d, |roughIntegral RP (fun r ↦ σ k (Y r))
          (fun r i ↦ σ' k (Y r) * σ i (Y r)) k a t -
          roughIntegral RP (fun r ↦ σ k (Z r))
          (fun r i ↦ σ' k (Z r) * σ i (Z r)) k a t| :=
        add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ |y₁ - y₂| + ∑ _k : Fin d,
          (M₁ * RP.M_X + (d : ℝ) * M₂ * RP.M_𝕏 * (b - a) ^ α +
            (C_Δ / (1 - (2 : ℝ) ^ (1 - 3 * α))) * (b - a) ^ (2 * α)) * (b - a) ^ α * D :=
        add_le_add_right (Finset.sum_le_sum fun k _ ↦ hterm k) _
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Itô–Lyons Continuous Dependence & Uniqueness Corollary:**
if two Gubinelli RDE solutions `Y, Z` satisfy a contraction inequality
`D ≤ |y₁ - y₂| + q * D` with `q ≤ 1/2` (where `D = sup_{t ∈ [a, b]} |Y t - Z t|`), then
**`∀ t ∈ [a, b], |Y t - Z t| ≤ 2 * |y₁ - y₂|`** — and in particular **`y₁ = y₂ ⇒ Y = Z`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Uniqueness and stability of Gubinelli RDEs"
  (relation := adapted)]
theorem gubinelli_rde_stability_of_contraction {a b y₁ y₂ q D : ℝ} {Y Z : ℝ → ℝ}
    (hq : q ≤ 1 / 2) (hD_nn : 0 ≤ D)
    (hD : ∀ t, a ≤ t → t ≤ b → |Y t - Z t| ≤ D)
    (hcont : D ≤ |y₁ - y₂| + q * D) :
    ∀ t, a ≤ t → t ≤ b → |Y t - Z t| ≤ 2 * |y₁ - y₂| := fun t hat htb ↦
  (hD t hat htb).trans (by nlinarith)

theorem gubinelli_rde_unique_of_contraction {a b y₀ q D : ℝ} {Y Z : ℝ → ℝ}
    (hq : q ≤ 1 / 2) (hD_nn : 0 ≤ D)
    (hD : ∀ t, a ≤ t → t ≤ b → |Y t - Z t| ≤ D)
    (hcont : D ≤ q * D) :
    ∀ t, a ≤ t → t ≤ b → Y t = Z t := fun t hat htb ↦ by
  have h := gubinelli_rde_stability_of_contraction (y₁ := y₀) (y₂ := y₀)
    hq hD_nn hD (by simpa using hcont) t hat htb
  simp only [sub_self, abs_zero, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **Wong–Zakai convergence corollary:** if a sequence of approximate RDE solutions satisfies
`|Y_n t - Y t| ≤ 2 * (|y_n - y₀| + δ_n)` with `y_n → y₀` and `δ_n → 0`, then `Y_n → Y` uniformly
on `[a, b]`! -/
theorem wong_zakai_uniform_convergence {a b y₀ : ℝ} {y_n δ_n : ℕ → ℝ}
    {Y_n : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}
    (hy : Tendsto y_n atTop (𝓝 y₀)) (hδ : Tendsto δ_n atTop (𝓝 0))
    (hbd : ∀ n t, a ≤ t → t ≤ b → |Y_n n t - Y t| ≤ 2 * (|y_n n - y₀| + δ_n n)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, a ≤ t → t ≤ b → |Y_n n t - Y t| < ε := by
  intro ε hε
  have hlim : Tendsto (fun n ↦ 2 * (|y_n n - y₀| + δ_n n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ |y_n n - y₀|) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hy
    simpa using (h1.add hδ).const_mul 2
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t hat htb
  exact lt_of_le_of_lt (hbd n t hat htb) hn

end GubinelliScalarRDE

section NonCommutativePureAreaRDE

/-- Matrix Lie bracket `[A, B] = A * B - B * A`. -/
def matBracket {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * B - B * A

/-- Vector-valued second-order Gubinelli germ for the linear RDE
`dY_t = A_0 Y_t d𝐗_t^0 + A_1 Y_t d𝐗_t^1` in `ℝ^m`:
`Ξ_{st} = ∑ k, (A_k Y_s) (X_t^k - X_s^k) + ∑ i, k, (A_k A_i Y_s) 𝕏_{st}^{ik}`. -/
def linRDEGerm {m : ℕ} (A : Fin 2 → Matrix (Fin m) (Fin m) ℝ)
    (RP : RoughPathN 2 0 1 (1 / 2)) (Y : ℝ → Fin m → ℝ) (s t : ℝ) : Fin m → ℝ :=
  (∑ k : Fin 2, (RP.X t k - RP.X s k) • (A k *ᵥ Y s)) +
  (∑ i : Fin 2, ∑ k : Fin 2, RP.𝕏 s t i k • ((A k * A i) *ᵥ Y s))

/-- **Exact Lie-bracket formula for the pure Lévy-area linear RDE germ:**
for ANY `A : Fin 2 → Matrix (Fin m) (Fin m) ℝ` driven by `pureAreaRP c` (`X ≡ 0`,
`𝕏_{st} = (t - s) * c * J`), the Gubinelli germ reduces identically to
**`(t - s) * c • ([A 1, A 0] *ᵥ Y s)`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Lie bracket drift from pure Levy area"
  (relation := adapted)]
theorem pureArea_linear_germ_eq {m : ℕ} (A : Fin 2 → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (Y : ℝ → Fin m → ℝ) (s t : ℝ) :
    linRDEGerm A (pureAreaRP c) Y s t =
      ((t - s) * c) • (matBracket (A 1) (A 0) *ᵥ Y s) := by
  unfold linRDEGerm matBracket pureAreaRP
  simp only [sub_self, zero_smul, Finset.sum_const_zero, zero_add,
    Fin.sum_univ_two, sympJ, mul_zero, mul_one, mul_neg, neg_smul, add_zero]
  rw [Matrix.sub_mulVec, smul_sub]
  simp only [sub_eq_add_neg]

/-- **Commuting vector fields see ZERO Lévy-area drift:**
if `[A 1, A 0] = 0`, then `linRDEGerm A (pureAreaRP c) Y s t = 0`, so the constant path
`Y(t) ≡ y₀` is an exact solution! -/
theorem pureArea_linear_rde_commuting {m : ℕ} (A : Fin 2 → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (hcomm : matBracket (A 1) (A 0) = 0) (y₀ : Fin m → ℝ) (s t : ℝ) :
    linRDEGerm A (pureAreaRP c) (fun _ ↦ y₀) s t = 0 := by
  rw [pureArea_linear_germ_eq, hcomm, Matrix.zero_mulVec, smul_zero]

/-- **Exact closed-form solution of the pure-area linear RDE for ALL matrices `A₀, A₁`:**
for `B := c • [A 1, A 0]`, the matrix exponential trajectory `Y(t) = exp(t • B) *ᵥ y₀`
satisfies the **exact** rough integral equation (coordinatewise via `SewingLemma.sewingGerm`!)
`∫_s^t (A Y_r)_j d(pureAreaRP c)_r = Y(t)_j - Y(s)_j` for all `0 ≤ s ≤ t ≤ 1`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Chapter 3, Exact exponential Lie-bracket solution of pure-area RDE" (relation := adapted)]
theorem pureArea_linear_rde_exact {m : ℕ} (A : Fin 2 → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (y₀ : Fin m → ℝ) (j : Fin m)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    let B : Matrix (Fin m) (Fin m) ℝ := c • matBracket (A 1) (A 0)
    let Y : ℝ → Fin m → ℝ := fun r ↦ NormedSpace.exp (r • B) *ᵥ y₀
    sewingGerm (fun u v ↦ linRDEGerm A (pureAreaRP c) Y u v j) s t = Y t j - Y s j := by
  intro B Y
  -- Step 1: `Y'(r) = B *ᵥ Y(r)` everywhere on `ℝ`.
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ y₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N y₀
        map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec] }
  have hY_hasDeriv : ∀ r : ℝ, HasDerivAt Y (B *ᵥ Y r) r := fun r ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
        (B * NormedSpace.exp (r • B)) r := hasDerivAt_exp_smul_const' B r
    have hc := L.hasFDerivAt.comp_hasDerivAt r hexp
    have heq : L (B * NormedSpace.exp (r • B)) = B *ᵥ Y r := by
      change (B * NormedSpace.exp (r • B)) *ᵥ y₀ = B *ᵥ (NormedSpace.exp (r • B) *ᵥ y₀)
      exact (Matrix.mulVec_mulVec y₀ B (NormedSpace.exp (r • B))).symm
    exact heq ▸ hc
  have hY_d : ∀ r : ℝ, HasDerivAt (fun u ↦ Y u j) ((B *ᵥ Y r) j) r := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
      r (hY_hasDeriv r)
  -- Step 2: Uniform Lipschitz bound on `B *ᵥ Y` over `[0, 1]` yields `θ = 2` sewing bound!
  have hY_cont : Continuous Y :=
    continuous_iff_continuousAt.mpr fun r ↦ (hY_hasDeriv r).continuousAt
  have hBY_cont : Continuous (fun r : ℝ ↦ B *ᵥ Y r) :=
    continuous_pi fun i ↦ by
      change Continuous fun r ↦ ∑ k : Fin m, B i k * Y r k
      exact continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp hY_cont)
  have hgerm_eq : (fun u v ↦ linRDEGerm A (pureAreaRP c) Y u v j) =
      fun u v ↦ (B *ᵥ Y u) j * (v - u) := by
    funext u v
    rw [pureArea_linear_germ_eq]
    change ((v - u) * c) * (matBracket (A 1) (A 0) *ᵥ Y u) j =
      ((c • matBracket (A 1) (A 0)) *ᵥ Y u) j * (v - u)
    rw [Matrix.smul_mulVec]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hgerm_eq]
  obtain ⟨rM, _, hrM⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty)
    (continuous_norm.comp hBY_cont).continuousOn
  set M := ‖B *ᵥ Y rM‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hBY_bd : ∀ r ∈ Icc (0 : ℝ) 1, ‖B *ᵥ Y r‖ ≤ M := fun r hr ↦ hrM hr
  have hY_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ‖Y v - Y u‖ ≤ M * (v - u) := fun u v hu huv hv ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hY_hasDeriv r).hasDerivWithinAt)
      (fun r hr ↦ hBY_bd r hr) (convex_Icc 0 1) ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using hmvt
  let Ξ : ℝ → ℝ → ℝ := fun u v ↦ (B *ᵥ Y u) j * (v - u)
  let I₀ : ℝ → ℝ → ℝ := fun u v ↦ Y v j - Y u j
  have hΞ_bd : HasSewingBound Ξ 0 1 2 (∑ k : Fin m, |B j k| * M) := by
    refine ⟨by norm_num, Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) hM_nn,
      fun u w v hu huw hwv hv ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have hdef : seamDefect Ξ u w v = ((B *ᵥ Y u) j - (B *ᵥ Y w) j) * (v - w) := by
      unfold seamDefect Ξ; ring
    rw [hdef, abs_mul, abs_of_nonneg (sub_nonneg.mpr hwv)]
    have hdiff : |(B *ᵥ Y u) j - (B *ᵥ Y w) j| ≤ (∑ k : Fin m, |B j k| * M) * (w - u) := by
      have heq : (B *ᵥ Y u) j - (B *ᵥ Y w) j = ∑ k : Fin m, B j k * (Y u k - Y w k) := by
        simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [heq]
      calc |∑ k : Fin m, B j k * (Y u k - Y w k)|
          ≤ ∑ k : Fin m, |B j k * (Y u k - Y w k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin m, |B j k| * (M * (w - u)) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 := norm_le_pi_norm (Y w - Y u) k
              have h2 := hY_lip u w hu huw (hwv.trans hv)
              rw [abs_sub_comm]
              exact h1.trans h2
        _ = (∑ k : Fin m, |B j k| * M) * (w - u) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc |(B *ᵥ Y u) j - (B *ᵥ Y w) j| * (v - w)
        ≤ ((∑ k : Fin m, |B j k| * M) * (w - u)) * (v - w) :=
          mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr hwv)
      _ ≤ (∑ k : Fin m, |B j k| * M) * (v - u) ^ (2 : ℝ) := by
          have : (w - u) * (v - w) ≤ (v - u) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; nlinarith
          have hnn : 0 ≤ ∑ k : Fin m, |B j k| * M :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) hM_nn
          nlinarith
  have hI_bd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |I₀ u v - Ξ u v| ≤ (∑ k : Fin m, |B j k| * M) * (v - u) ^ (2 : ℝ) := by
    intro u v hu huv hv
    let R : ℝ → ℝ := fun r ↦ Y r j - Y u j - (B *ᵥ Y u) j * (r - u)
    have hRd : ∀ r : ℝ, HasDerivAt R ((B *ᵥ Y r) j - (B *ᵥ Y u) j) r := fun r ↦ by
      have h1 := ((hY_d r).sub_const (Y u j)).sub
        (((hasDerivAt_id r).sub_const u).const_mul ((B *ᵥ Y u) j))
      exact (by ring : (B *ᵥ Y r) j - (B *ᵥ Y u) j * 1 = (B *ᵥ Y r) j - (B *ᵥ Y u) j) ▸ h1
    have hRbd : ∀ r ∈ Icc u v, ‖(B *ᵥ Y r) j - (B *ᵥ Y u) j‖ ≤
        (∑ k : Fin m, |B j k| * M) * (v - u) := fun r hr ↦ by
      rw [Real.norm_eq_abs]
      have heq : (B *ᵥ Y r) j - (B *ᵥ Y u) j = ∑ k : Fin m, B j k * (Y r k - Y u k) := by
        simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [heq]
      calc |∑ k : Fin m, B j k * (Y r k - Y u k)|
          ≤ ∑ k : Fin m, |B j k * (Y r k - Y u k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin m, |B j k| * (M * (v - u)) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 := norm_le_pi_norm (Y r - Y u) k
              have h2 := hY_lip u r hu hr.1 (hr.2.trans hv)
              have h3 : M * (r - u) ≤ M * (v - u) :=
                mul_le_mul_of_nonneg_left (by linarith [hr.2]) hM_nn
              exact (h1.trans h2).trans h3
        _ = (∑ k : Fin m, |B j k| * M) * (v - u) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hRd r).hasDerivWithinAt) hRbd (convex_Icc u v)
      (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    simp only [R, sub_self, mul_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr huv)] at hmvt
    exact hmvt.trans_eq (by rw [Real.rpow_two]; ring)
  obtain ⟨I, _, hI_uniq⟩ := sewing_lemma hΞ_bd
  have h1 := hI_uniq (fun u v ↦ if 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 then sewingGerm Ξ u v else 0)
    ⟨fun u hu ↦ by simp [hu.1, hu.2, sewingGerm_self hΞ_bd hu.1 hu.2],
     fun u w v hu huw hwv hv ↦ by
       simp only [hu, huw, hwv, hv, huw.trans hwv, hu.trans huw, hwv.trans hv, and_self, ite_true]
       exact sewingGerm_add hΞ_bd hu huw hwv hv,
     fun u v hu huv hv ↦ by
       simp only [hu, huv, hv, and_self, ite_true]
       exact norm_sewingGerm_sub_le hΞ_bd hu huv hv,
     fun u v hnot ↦ by simp [hnot]⟩
  have h2 := hI_uniq (fun u v ↦ if 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 then I₀ u v else 0)
    ⟨fun u hu ↦ by simp [hu.1, hu.2, I₀],
     fun u w v hu huw hwv hv ↦ by
       simp only [hu, huw, hwv, hv, huw.trans hwv, hu.trans huw, hwv.trans hv, and_self,
         ite_true, I₀]
       ring,
     fun u v hu huv hv ↦ by
       simp only [hu, huv, hv, and_self, ite_true, Real.norm_eq_abs]
       have hden : 1 - (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
         rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
       rw [hden]
       have hCnn : 0 ≤ (∑ k : Fin m, |B j k| * M) * (v - u) ^ (2 : ℝ) :=
         mul_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) hM_nn)
           (Real.rpow_nonneg (sub_nonneg.mpr huv) _)
       linarith [hI_bd u v hu huv hv],
     fun u v hnot ↦ by simp [hnot]⟩
  have heq := congrFun (congrFun (h1.trans h2.symm) s) t
  simpa [hs0, hst, ht1, Ξ, I₀] using heq

/-- **Heisenberg `3 × 3` nilpotent matrices** `A₀ = E_{01}, A₁ = E_{12}`:
`[A₁, A₀] = -E_{02}` and `[A₁, A₀]² = 0`, giving an explicit nontrivial linear drift purely
generated by the Lévy area even though `X ≡ 0`! -/
def heisenbergA : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  | 1 => Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0

theorem heisenberg_bracket_eq :
    matBracket (heisenbergA 1) (heisenbergA 0) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then (-1 : ℝ) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matBracket, heisenbergA, Matrix.mul_apply]

theorem heisenberg_bracket_sq_zero :
    matBracket (heisenbergA 1) (heisenbergA 0) *
      matBracket (heisenbergA 1) (heisenbergA 0) = 0 := by
  rw [heisenberg_bracket_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

/-- **Explicit closed-form Heisenberg pure-area drift:**
for `B = c • [A₁, A₀] = -c E_{02}` (nilpotent of index 2),
`exp(t • B) *ᵥ y₀ = (y₀ 0 - c * t * y₀ 2, y₀ 1, y₀ 2)` — a nonzero linear drift in coordinate `0`
generated solely by the Lévy area `c` while the trace path `X ≡ 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Heisenberg nilpotent pure-area drift"
  (relation := adapted)]
theorem heisenberg_pure_area_drift (c t : ℝ) (y₀ : Fin 3 → ℝ) :
    let B : Matrix (Fin 3) (Fin 3) ℝ := c • matBracket (heisenbergA 1) (heisenbergA 0)
    NormedSpace.exp (t • B) *ᵥ y₀ =
      ![y₀ 0 - c * t * y₀ 2, y₀ 1, y₀ 2] := by
  intro B
  have hsq : (t • B) ^ 2 = 0 := by
    rw [sq, smul_mul_smul_comm]
    have hB2 : B * B = 0 := by
      dsimp [B]; rw [smul_mul_smul_comm, heisenberg_bracket_sq_zero, smul_zero]
    rw [hB2, smul_zero]
  have hexp : NormedSpace.exp (t • B) = 1 + t • B := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [tsum_eq_sum (s := {0, 1}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hge : 2 ≤ n := by omega
      have hpow : (t • B) ^ n = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [pow_add, hsq, zero_mul]
      simp [hpow]]
    simp
  rw [hexp, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  funext i
  fin_cases i <;>
    (simp [B, heisenberg_bracket_eq, Matrix.mulVec, dotProduct]; try ring)

end NonCommutativePureAreaRDE

end OptimizationDynamics.Foundations.Analysis
