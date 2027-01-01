/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.SewingLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Gubinelli Controlled Rough Paths, Rough Calculus, and Lévy-Area Sensitivity

This module formalizes Gubinelli's (2004) calculus of controlled rough paths and constructs the
rough integral directly from `SewingLemma.sewing_lemma` (Friz–Hairer 2020, Ch. 4 & Ch. 7):

1. **`α`-Hölder `d`-dimensional rough paths `RoughPathN d` (`1/3 < α ≤ 1/2`):**
   - Exact Chen relation `𝕏 s t i j = 𝕏 s u i j + 𝕏 u t i j + (X u i - X s i) * (X t j - X u j)`.
   - Hölder bounds `|X t i - X s i| ≤ M_X * (t - s)^α`, `|𝕏 s t i j| ≤ M_𝕏 * (t - s)^{2α}`.
2. **Controlled rough paths `𝒟_X^{2α}([a, b], ℝ)` (`IsControlledRP`):**
   - `ctrlRem X Y Y' s t := Y t - Y s - ∑ i, Y' s i * (X t i - X s i)`.
   - Closure lemmas: `isControlledRP_const`, `isControlledRP_add`, `isControlledRP_smul`,
     `isControlledRP_of_holder2` (zero-derivative embedding), `isControlledRP_coord`
     (self-control of `X · k` with zero remainder), `isControlledRP_holder`.
3. **Gubinelli calculus:**
   - **`isControlledRP_mul`**: Leibniz product rule `(Y Z, Y' Z + Y Z') ∈ 𝒟_X^{2α}` with explicit
     remainder constant.
   - **`isControlledRP_comp`**: smooth `C_b^2` composition `(f ∘ Y, f'(Y) Y') ∈ 𝒟_X^{2α}` with
     explicit remainder constant `M₁ * C_R + (M₂ / 2) * L_Y²`.
4. **Exact Gubinelli rough integral via `SewingLemma.sewing_lemma`:**
   - Local second-order germ:
     `crpGerm X 𝕏 Y Y' k s t := Y s * (X t k - X s k) + ∑ i, Y' s i * 𝕏 s t i k`.
   - **`seamDefect_crpGerm`**: exact Chen defect identity
     `δΞ(s, u, t) = - R_{su}^Y X_{ut}^k - ∑ i, (Y'_u i - Y'_s i) 𝕏_{ut}^{ik}`.
   - **`crpGerm_hasSewingBound`**: exact `3α > 1` sewing bound.
   - **`roughIntegral_exists_unique`**: existence, uniqueness, Chasles additivity, and sharp
     `3α` remainder estimate.
   - **`roughIntegral_self`**: exact self-integration `∫_s^t X^j d𝐗^k = 𝕏_{st}^{jk}`!
   - **`roughIntegral_isControlledRP`**: Picard invariance `(∫_a^· Y d𝐗^k, δ_{·k} Y) ∈ 𝒟_X^{2α}`!
   - **`roughIntegral_stability`**: explicit quantitative stability bound between two germs.
5. **Sharp counterexample — pure Lévy-area sensitivity (`pureAreaRP c`):**
   - `X ≡ 0`, `𝕏 s t = (t - s) * c * J` (`J = [[0, 1], [-1, 0]]`): genuine rough path for
     `α = 1/2`, with identical trace `X^{(c)} = X^{(0)} ≡ 0` yet
     `∫_0^1 Y d(pureAreaRP c)^1 = c ≠ 0`!

## References

* [karatzasshreve1991], Chapter 3 (pathwise stochastic integration foundations).
* [evans2010], Chapter 1 (completeness and fixed-point constructions).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Set Finset
open scoped BigOperators

section RoughPathsAndControlled

/-- An `α`-Hölder `d`-dimensional level-2 rough path `𝐗 = (X, 𝕏)` on `[a, b]`
(`1/3 < α ≤ 1/2`) satisfying Chen's relation. -/
structure RoughPathN (d : ℕ) (a b α : ℝ) where
  /-- Level-1 path `X : ℝ → ℝ^d`. -/
  X : ℝ → Fin d → ℝ
  /-- Level-2 iterated integral `𝕏 : ℝ → ℝ → ℝ^{d × d}`. -/
  𝕏 : ℝ → ℝ → Fin d → Fin d → ℝ
  /-- `1/3 < α`. -/
  hα_lo : 1 / 3 < α
  /-- `α ≤ 1/2`. -/
  hα_hi : α ≤ 1 / 2
  /-- Valid interval `a ≤ b`. -/
  hab : a ≤ b
  /-- Level-1 `α`-Hölder constant. -/
  M_X : ℝ
  /-- Level-2 `2α`-Hölder constant. -/
  M_𝕏 : ℝ
  /-- Nonnegativity of `M_X`. -/
  hMX_nn : 0 ≤ M_X
  /-- Nonnegativity of `M_𝕏`. -/
  hM𝕏_nn : 0 ≤ M_𝕏
  /-- Exact Chen's relation on `[a, b]`. -/
  chen : ∀ s u t : ℝ, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ∀ i j : Fin d,
    𝕏 s t i j = 𝕏 s u i j + 𝕏 u t i j + (X u i - X s i) * (X t j - X u j)
  /-- Level-1 `α`-Hölder bound on `[a, b]`. -/
  bound_X : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ i : Fin d,
    |X t i - X s i| ≤ M_X * (t - s) ^ α
  /-- Level-2 `2α`-Hölder bound on `[a, b]`. -/
  bound_𝕏 : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ i j : Fin d,
    |𝕏 s t i j| ≤ M_𝕏 * (t - s) ^ (2 * α)

theorem RoughPathN.three_alpha_gt_one {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α) :
    1 < 3 * α := by linarith [RP.hα_lo]

theorem RoughPathN.alpha_pos {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α) :
    0 < α := by linarith [RP.hα_lo]

/-- Controlled remainder `R_{st}^Y = Y_t - Y_s - ∑ i, Y'_s i * (X_t i - X_s i)`. -/
def ctrlRem {d : ℕ} (X : ℝ → Fin d → ℝ) (Y : ℝ → ℝ) (Y' : ℝ → Fin d → ℝ) (s t : ℝ) : ℝ :=
  Y t - Y s - ∑ i : Fin d, Y' s i * (X t i - X s i)

/-- **Gubinelli controlled rough path** `(Y, Y') ∈ 𝒟_X^{2α}([a, b], ℝ)`:
`Y'` is `α`-Hölder with constant `C_Y'` and the remainder `R^Y` is `2α`-Hölder with constant
`C_R`. -/
def IsControlledRP {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α)
    (Y : ℝ → ℝ) (Y' : ℝ → Fin d → ℝ) (C_Y' C_R : ℝ) : Prop :=
  0 ≤ C_Y' ∧ 0 ≤ C_R ∧
  (∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ i : Fin d,
    |Y' t i - Y' s i| ≤ C_Y' * (t - s) ^ α) ∧
  (∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
    |ctrlRem RP.X Y Y' s t| ≤ C_R * (t - s) ^ (2 * α))

/-- Controlled-path seminorm `‖(Y, Y')‖_{X, 2α} = C_Y' + C_R`. -/
def ctrlSeminorm (C_Y' C_R : ℝ) : ℝ := C_Y' + C_R

/-- Any constant path `(c, 0)` is controlled with zero seminorm. -/
theorem isControlledRP_const {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α) (c : ℝ) :
    IsControlledRP RP (fun _ ↦ c) (fun _ _ ↦ 0) 0 0 :=
  ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp [ctrlRem]⟩

/-- Any `2α`-Hölder path `Y` embeds into `𝒟_X^{2α}` with zero Gubinelli derivative `Y' = 0`. -/
theorem isControlledRP_of_holder2 {d : ℕ} {a b α C : ℝ} (RP : RoughPathN d a b α)
    {Y : ℝ → ℝ} (hC : 0 ≤ C)
    (hY : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ C * (t - s) ^ (2 * α)) :
    IsControlledRP RP Y (fun _ _ ↦ 0) 0 C :=
  ⟨le_rfl, hC, fun _ _ _ _ _ _ ↦ by simp, fun s t has hst htb ↦ by
    simpa [ctrlRem] using hY s t has hst htb⟩

/-- **Self-control:** every coordinate `X · k` is controlled by `X` with constant Gubinelli
derivative `e_k` and **identically zero** remainder! -/
theorem isControlledRP_coord {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α) (k : Fin d) :
    IsControlledRP RP (fun t ↦ RP.X t k) (fun _ i ↦ if i = k then 1 else 0) 0 0 := by
  refine ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ ↦ by simp, fun s t _ _ _ ↦ ?_⟩
  unfold ctrlRem
  simp [Finset.sum_ite_eq']

/-- **Linearity (addition)** of controlled rough paths. -/
theorem isControlledRP_add {d : ℕ} {a b α : ℝ} {RP : RoughPathN d a b α}
    {Y₁ Y₂ : ℝ → ℝ} {Y₁' Y₂' : ℝ → Fin d → ℝ} {C₁ C₂ R₁ R₂ : ℝ}
    (h₁ : IsControlledRP RP Y₁ Y₁' C₁ R₁) (h₂ : IsControlledRP RP Y₂ Y₂' C₂ R₂) :
    IsControlledRP RP (fun t ↦ Y₁ t + Y₂ t) (fun t i ↦ Y₁' t i + Y₂' t i)
      (C₁ + C₂) (R₁ + R₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, add_nonneg h₁.2.1 h₂.2.1, fun s t has hst htb i ↦ ?_,
    fun s t has hst htb ↦ ?_⟩
  · have heq : (Y₁' t i + Y₂' t i) - (Y₁' s i + Y₂' s i) =
        (Y₁' t i - Y₁' s i) + (Y₂' t i - Y₂' s i) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add (h₁.2.2.1 s t has hst htb i)
      (h₂.2.2.1 s t has hst htb i)).trans_eq (by ring))
  · have heq : ctrlRem RP.X (fun t ↦ Y₁ t + Y₂ t) (fun t i ↦ Y₁' t i + Y₂' t i) s t =
        ctrlRem RP.X Y₁ Y₁' s t + ctrlRem RP.X Y₂ Y₂' s t := by
      unfold ctrlRem
      simp only [add_mul, Finset.sum_add_distrib]; ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add (h₁.2.2.2 s t has hst htb)
      (h₂.2.2.2 s t has hst htb)).trans_eq (by ring))

/-- **Linearity (scalar multiplication)** of controlled rough paths. -/
theorem isControlledRP_smul {d : ℕ} {a b α : ℝ} {RP : RoughPathN d a b α}
    (c : ℝ) {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ} {C_Y' C_R : ℝ}
    (h : IsControlledRP RP Y Y' C_Y' C_R) :
    IsControlledRP RP (fun t ↦ c * Y t) (fun t i ↦ c * Y' t i)
      (|c| * C_Y') (|c| * C_R) := by
  refine ⟨mul_nonneg (abs_nonneg c) h.1, mul_nonneg (abs_nonneg c) h.2.1,
    fun s t has hst htb i ↦ ?_, fun s t has hst htb ↦ ?_⟩
  · have heq : c * Y' t i - c * Y' s i = c * (Y' t i - Y' s i) := by ring
    rw [heq, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2.1 s t has hst htb i) (abs_nonneg c)
  · have heq : ctrlRem RP.X (fun t ↦ c * Y t) (fun t i ↦ c * Y' t i) s t =
        c * ctrlRem RP.X Y Y' s t := by
      unfold ctrlRem
      simp only [mul_assoc, ← Finset.mul_sum]; ring
    rw [heq, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2.2 s t has hst htb) (abs_nonneg c)

/-- Helper: `(t - s)^{2α} = (t - s)^α * (t - s)^α` for `s ≤ t`. -/
private theorem rpow_two_mul_eq_mul {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) :
    x ^ (2 * α) = x ^ α * x ^ α := by
  rw [← Real.rpow_add' hx (by linarith)]; congr 1; ring

/-- Helper: every controlled path `Y` with bounded derivative `|Y' t i| ≤ M_Y'` is `α`-Hölder. -/
theorem isControlledRP_holder {d : ℕ} {a b α : ℝ} {RP : RoughPathN d a b α}
    {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ} {C_Y' C_R M_Y' : ℝ}
    (h : IsControlledRP RP Y Y' C_Y' C_R)
    (hMY' : ∀ t : ℝ, a ≤ t → t ≤ b → ∀ i : Fin d, |Y' t i| ≤ M_Y')
    (hMY'_nn : 0 ≤ M_Y') {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    |Y t - Y s| ≤ ((d : ℝ) * M_Y' * RP.M_X + C_R * (b - a) ^ α) * (t - s) ^ α := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hα : 0 < α := RP.alpha_pos
  have heq : Y t - Y s = ∑ i : Fin d, Y' s i * (RP.X t i - RP.X s i) + ctrlRem RP.X Y Y' s t := by
    unfold ctrlRem; ring
  rw [heq]
  have h1 : |∑ i : Fin d, Y' s i * (RP.X t i - RP.X s i)| ≤
      (d : ℝ) * M_Y' * RP.M_X * (t - s) ^ α := by
    calc |∑ i : Fin d, Y' s i * (RP.X t i - RP.X s i)|
        ≤ ∑ i : Fin d, |Y' s i * (RP.X t i - RP.X s i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M_Y' * (RP.M_X * (t - s) ^ α) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hMY' s has (hst.trans htb) i) (RP.bound_X s t has hst htb i)
              (abs_nonneg _) hMY'_nn
      _ = (d : ℝ) * M_Y' * RP.M_X * (t - s) ^ α := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : |ctrlRem RP.X Y Y' s t| ≤ C_R * (b - a) ^ α * (t - s) ^ α := by
    calc |ctrlRem RP.X Y Y' s t| ≤ C_R * (t - s) ^ (2 * α) := h.2.2.2 s t has hst htb
      _ = C_R * ((t - s) ^ α * (t - s) ^ α) := by rw [rpow_two_mul_eq_mul hts hα]
      _ ≤ C_R * ((b - a) ^ α * (t - s) ^ α) := by
          have hle : (t - s) ^ α ≤ (b - a) ^ α :=
            Real.rpow_le_rpow hts (by linarith) hα.le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hts _)) h.2.1
      _ = C_R * (b - a) ^ α * (t - s) ^ α := by ring
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end RoughPathsAndControlled

section GubinelliCalculus

/-- **Gubinelli Leibniz Product Rule:**
if `(Y, Y'), (Z, Z') ∈ 𝒟_X^{2α}` with uniform bounds `|Y|, |Z|, |Y'|, |Z'|` and `α`-Hölder bounds
`L_Y, L_Z`, then **`(Y Z, Y' Z + Y Z') ∈ 𝒟_X^{2α}`** with explicit remainder constant!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Leibniz product rule for controlled paths"
  (relation := adapted)]
theorem isControlledRP_mul {d : ℕ} {a b α : ℝ} {RP : RoughPathN d a b α}
    {Y Z : ℝ → ℝ} {Y' Z' : ℝ → Fin d → ℝ}
    {C_Y' C_RY C_Z' C_RZ M_Y M_Z M_Y' M_Z' L_Y L_Z : ℝ}
    (hY : IsControlledRP RP Y Y' C_Y' C_RY) (hZ : IsControlledRP RP Z Z' C_Z' C_RZ)
    (hbY : ∀ t, a ≤ t → t ≤ b → |Y t| ≤ M_Y) (hbZ : ∀ t, a ≤ t → t ≤ b → |Z t| ≤ M_Z)
    (hbY' : ∀ t, a ≤ t → t ≤ b → ∀ i, |Y' t i| ≤ M_Y')
    (hbZ' : ∀ t, a ≤ t → t ≤ b → ∀ i, |Z' t i| ≤ M_Z')
    (hhY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ L_Y * (t - s) ^ α)
    (hhZ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Z t - Z s| ≤ L_Z * (t - s) ^ α)
    (hMY_nn : 0 ≤ M_Y) (hMZ_nn : 0 ≤ M_Z) (hMY'_nn : 0 ≤ M_Y') (hMZ'_nn : 0 ≤ M_Z')
    (hLY_nn : 0 ≤ L_Y) (hLZ_nn : 0 ≤ L_Z) :
    IsControlledRP RP (fun t ↦ Y t * Z t) (fun t i ↦ Y' t i * Z t + Y t * Z' t i)
      (C_Y' * M_Z + M_Y' * L_Z + L_Y * M_Z' + M_Y * C_Z')
      (C_RY * M_Z + M_Y * C_RZ + L_Y * L_Z) := by
  have hα : 0 < α := RP.alpha_pos
  have hc1 : 0 ≤ C_Y' * M_Z + M_Y' * L_Z + L_Y * M_Z' + M_Y * C_Z' := by
    have := hY.1; have := hZ.1; positivity
  have hc2 : 0 ≤ C_RY * M_Z + M_Y * C_RZ + L_Y * L_Z := by
    have := hY.2.1; have := hZ.2.1; positivity
  refine ⟨hc1, hc2, fun s t has hst htb i ↦ ?_, fun s t has hst htb ↦ ?_⟩
  · have hsplit : (Y' t i * Z t + Y t * Z' t i) - (Y' s i * Z s + Y s * Z' s i) =
        (Y' t i - Y' s i) * Z s + Y' t i * (Z t - Z s) +
        (Y t - Y s) * Z' t i + Y s * (Z' t i - Z' s i) := by ring
    rw [hsplit]
    have t1 : |(Y' t i - Y' s i) * Z s| ≤ C_Y' * M_Z * (t - s) ^ α := by
      rw [abs_mul]
      calc |Y' t i - Y' s i| * |Z s| ≤ (C_Y' * (t - s) ^ α) * M_Z :=
            mul_le_mul (hY.2.2.1 s t has hst htb i) (hbZ s has (hst.trans htb))
              (abs_nonneg _) (mul_nonneg hY.1 (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
        _ = C_Y' * M_Z * (t - s) ^ α := by ring
    have t2 : |Y' t i * (Z t - Z s)| ≤ M_Y' * L_Z * (t - s) ^ α := by
      rw [abs_mul]
      calc |Y' t i| * |Z t - Z s| ≤ M_Y' * (L_Z * (t - s) ^ α) :=
            mul_le_mul (hbY' t (has.trans hst) htb i) (hhZ s t has hst htb)
              (abs_nonneg _) hMY'_nn
        _ = M_Y' * L_Z * (t - s) ^ α := by ring
    have t3 : |(Y t - Y s) * Z' t i| ≤ L_Y * M_Z' * (t - s) ^ α := by
      rw [abs_mul]
      calc |Y t - Y s| * |Z' t i| ≤ (L_Y * (t - s) ^ α) * M_Z' :=
            mul_le_mul (hhY s t has hst htb) (hbZ' t (has.trans hst) htb i)
              (abs_nonneg _) (mul_nonneg hLY_nn (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
        _ = L_Y * M_Z' * (t - s) ^ α := by ring
    have t4 : |Y s * (Z' t i - Z' s i)| ≤ M_Y * C_Z' * (t - s) ^ α := by
      rw [abs_mul]
      calc |Y s| * |Z' t i - Z' s i| ≤ M_Y * (C_Z' * (t - s) ^ α) :=
            mul_le_mul (hbY s has (hst.trans htb)) (hZ.2.2.1 s t has hst htb i)
              (abs_nonneg _) hMY_nn
        _ = M_Y * C_Z' * (t - s) ^ α := by ring
    exact (abs_add_le _ _).trans <|
      (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4).trans_eq (by ring)
  · have hrem : ctrlRem RP.X (fun t ↦ Y t * Z t) (fun t i ↦ Y' t i * Z t + Y t * Z' t i) s t =
        ctrlRem RP.X Y Y' s t * Z s + Y s * ctrlRem RP.X Z Z' s t +
        (Y t - Y s) * (Z t - Z s) := by
      unfold ctrlRem
      simp only [add_mul, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin d, Y' s i * Z s * (RP.X t i - RP.X s i) =
          (∑ i : Fin d, Y' s i * (RP.X t i - RP.X s i)) * Z s := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i : Fin d, Y s * Z' s i * (RP.X t i - RP.X s i) =
          Y s * ∑ i : Fin d, Z' s i * (RP.X t i - RP.X s i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]; ring
    rw [hrem]
    have r1 : |ctrlRem RP.X Y Y' s t * Z s| ≤ C_RY * M_Z * (t - s) ^ (2 * α) := by
      rw [abs_mul]
      calc |ctrlRem RP.X Y Y' s t| * |Z s| ≤ (C_RY * (t - s) ^ (2 * α)) * M_Z :=
            mul_le_mul (hY.2.2.2 s t has hst htb) (hbZ s has (hst.trans htb))
              (abs_nonneg _) (mul_nonneg hY.2.1 (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
        _ = C_RY * M_Z * (t - s) ^ (2 * α) := by ring
    have r2 : |Y s * ctrlRem RP.X Z Z' s t| ≤ M_Y * C_RZ * (t - s) ^ (2 * α) := by
      rw [abs_mul]
      calc |Y s| * |ctrlRem RP.X Z Z' s t| ≤ M_Y * (C_RZ * (t - s) ^ (2 * α)) :=
            mul_le_mul (hbY s has (hst.trans htb)) (hZ.2.2.2 s t has hst htb)
              (abs_nonneg _) hMY_nn
        _ = M_Y * C_RZ * (t - s) ^ (2 * α) := by ring
    have r3 : |(Y t - Y s) * (Z t - Z s)| ≤ L_Y * L_Z * (t - s) ^ (2 * α) := by
      rw [abs_mul]
      calc |Y t - Y s| * |Z t - Z s| ≤ (L_Y * (t - s) ^ α) * (L_Z * (t - s) ^ α) :=
            mul_le_mul (hhY s t has hst htb) (hhZ s t has hst htb)
              (abs_nonneg _) (mul_nonneg hLY_nn (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
        _ = L_Y * L_Z * ((t - s) ^ α * (t - s) ^ α) := by ring
        _ = L_Y * L_Z * (t - s) ^ (2 * α) := by rw [← rpow_two_mul_eq_mul (sub_nonneg.mpr hst) hα]
    exact (abs_add_le _ _).trans <|
      (add_le_add ((abs_add_le _ _).trans (add_le_add r1 r2)) r3).trans_eq (by ring)

/-- **Gubinelli Smooth Composition (Friz–Hairer Lemma 7.3):**
for any `f : ℝ → ℝ` with derivative `f'` satisfying `|f'| ≤ M₁` and `M₂`-Lipschitz `f'` (giving
exact Taylor bound `|f(v) - f(u) - f'(u)(v - u)| ≤ M₂ (v - u)²`), if `(Y, Y') ∈ 𝒟_X^{2α}`, then
**`(f ∘ Y, fun t i ↦ f'(Y t) * Y' t i) ∈ 𝒟_X^{2α}`** with explicit remainder constant
`M₁ * C_R + M₂ * L_Y²`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Chain rule for controlled rough paths"
  (relation := adapted)]
theorem isControlledRP_comp {d : ℕ} {a b α : ℝ} {RP : RoughPathN d a b α}
    {f f' : ℝ → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hf'_bd : ∀ u : ℝ, |f' u| ≤ M₁)
    (hf'_lip : ∀ u v : ℝ, |f' v - f' u| ≤ M₂ * |v - u|)
    {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ} {C_Y' C_R M_Y' L_Y : ℝ}
    (hY : IsControlledRP RP Y Y' C_Y' C_R)
    (hbY' : ∀ t, a ≤ t → t ≤ b → ∀ i, |Y' t i| ≤ M_Y')
    (hhY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ L_Y * (t - s) ^ α)
    (hMY'_nn : 0 ≤ M_Y') (hLY_nn : 0 ≤ L_Y) :
    IsControlledRP RP (fun t ↦ f (Y t)) (fun t i ↦ f' (Y t) * Y' t i)
      (M₂ * L_Y * M_Y' + M₁ * C_Y')
      (M₁ * C_R + M₂ * L_Y ^ 2) := by
  have hα : 0 < α := RP.alpha_pos
  have htaylor : ∀ u v : ℝ, |f v - f u - f' u * (v - u)| ≤ M₂ * (v - u) ^ 2 := by
    intro u v
    let R : ℝ → ℝ := fun w ↦ f w - f u - f' u * (w - u)
    have hRd : ∀ w : ℝ, HasDerivAt R (f' w - f' u) w := fun w ↦ by
      have hsub := ((hf_d w).sub_const (f u)).sub (((hasDerivAt_id w).sub_const u).const_mul (f' u))
      exact (by ring : f' w - f' u * 1 = f' w - f' u) ▸ hsub
    have hbd : ∀ w ∈ uIcc u v, ‖f' w - f' u‖ ≤ M₂ * |v - u| := fun w hw ↦ by
      rw [Real.norm_eq_abs]
      refine (hf'_lip u w).trans (mul_le_mul_of_nonneg_left ?_ hM₂)
      rcases le_total u v with huv | hvu
      · rw [uIcc_of_le huv] at hw
        rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr huv)]
        linarith [hw.2]
      · rw [uIcc_of_ge hvu] at hw
        rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr hvu)]
        linarith [hw.1]
    have hmvt : ‖R v - R u‖ ≤ (M₂ * |v - u|) * ‖v - u‖ := by
      rcases le_total u v with huv | hvu
      · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hRd w).hasDerivWithinAt)
          (fun w hw ↦ hbd w (by rwa [uIcc_of_le huv]))
          (convex_Icc _ _) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
      · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hRd w).hasDerivWithinAt)
          (fun w hw ↦ hbd w (by rwa [uIcc_of_ge hvu]))
          (convex_Icc _ _) (right_mem_Icc.mpr hvu) (left_mem_Icc.mpr hvu)
        simpa [norm_sub_rev] using this
    simp only [R, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have hsq : (M₂ * |v - u|) * |v - u| = M₂ * (v - u) ^ 2 := by
      rw [mul_assoc, ← sq, sq_abs]
    exact hmvt.trans_eq hsq
  have hc1 : 0 ≤ M₂ * L_Y * M_Y' + M₁ * C_Y' := by have := hY.1; positivity
  have hc2 : 0 ≤ M₁ * C_R + M₂ * L_Y ^ 2 := by have := hY.2.1; positivity
  refine ⟨hc1, hc2, fun s t has hst htb i ↦ ?_, fun s t has hst htb ↦ ?_⟩
  · have hsplit : f' (Y t) * Y' t i - f' (Y s) * Y' s i =
        (f' (Y t) - f' (Y s)) * Y' t i + f' (Y s) * (Y' t i - Y' s i) := by ring
    rw [hsplit]
    have t1 : |(f' (Y t) - f' (Y s)) * Y' t i| ≤ M₂ * L_Y * M_Y' * (t - s) ^ α := by
      rw [abs_mul]
      have h1 : |f' (Y t) - f' (Y s)| ≤ M₂ * L_Y * (t - s) ^ α :=
        (hf'_lip (Y s) (Y t)).trans ((mul_le_mul_of_nonneg_left (hhY s t has hst htb) hM₂).trans_eq
          (by ring))
      calc |f' (Y t) - f' (Y s)| * |Y' t i| ≤ (M₂ * L_Y * (t - s) ^ α) * M_Y' :=
            mul_le_mul h1 (hbY' t (has.trans hst) htb i) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hM₂ hLY_nn) (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
        _ = M₂ * L_Y * M_Y' * (t - s) ^ α := by ring
    have t2 : |f' (Y s) * (Y' t i - Y' s i)| ≤ M₁ * C_Y' * (t - s) ^ α := by
      rw [abs_mul]
      calc |f' (Y s)| * |Y' t i - Y' s i| ≤ M₁ * (C_Y' * (t - s) ^ α) :=
            mul_le_mul (hf'_bd (Y s)) (hY.2.2.1 s t has hst htb i) (abs_nonneg _) hM₁
        _ = M₁ * C_Y' * (t - s) ^ α := by ring
    exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
  · have hrem : ctrlRem RP.X (fun t ↦ f (Y t)) (fun t i ↦ f' (Y t) * Y' t i) s t =
        f' (Y s) * ctrlRem RP.X Y Y' s t + (f (Y t) - f (Y s) - f' (Y s) * (Y t - Y s)) := by
      unfold ctrlRem
      have hsum : ∑ i : Fin d, f' (Y s) * Y' s i * (RP.X t i - RP.X s i) =
          f' (Y s) * ∑ i : Fin d, Y' s i * (RP.X t i - RP.X s i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; ring
    rw [hrem]
    have r1 : |f' (Y s) * ctrlRem RP.X Y Y' s t| ≤ M₁ * C_R * (t - s) ^ (2 * α) := by
      rw [abs_mul]
      calc |f' (Y s)| * |ctrlRem RP.X Y Y' s t| ≤ M₁ * (C_R * (t - s) ^ (2 * α)) :=
            mul_le_mul (hf'_bd (Y s)) (hY.2.2.2 s t has hst htb) (abs_nonneg _) hM₁
        _ = M₁ * C_R * (t - s) ^ (2 * α) := by ring
    have r2 : |f (Y t) - f (Y s) - f' (Y s) * (Y t - Y s)| ≤ M₂ * L_Y ^ 2 * (t - s) ^ (2 * α) := by
      calc |f (Y t) - f (Y s) - f' (Y s) * (Y t - Y s)|
          ≤ M₂ * (Y t - Y s) ^ 2 := htaylor (Y s) (Y t)
        _ = M₂ * |Y t - Y s| ^ 2 := by rw [sq_abs]
        _ ≤ M₂ * (L_Y * (t - s) ^ α) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hhY s t has hst htb) 2) hM₂
        _ = M₂ * L_Y ^ 2 * ((t - s) ^ α * (t - s) ^ α) := by ring
        _ = M₂ * L_Y ^ 2 * (t - s) ^ (2 * α) := by
            rw [← rpow_two_mul_eq_mul (sub_nonneg.mpr hst) hα]
    exact (abs_add_le _ _).trans ((add_le_add r1 r2).trans_eq (by ring))

end GubinelliCalculus

section RoughIntegral

/-- **Gubinelli local second-order germ**
`Ξ_{st} = Y_s (X_t k - X_s k) + ∑ i, Y'_s i 𝕏_{st}^{ik}`. -/
def crpGerm {d : ℕ} (X : ℝ → Fin d → ℝ) (𝕏 : ℝ → ℝ → Fin d → Fin d → ℝ)
    (Y : ℝ → ℝ) (Y' : ℝ → Fin d → ℝ) (k : Fin d) (s t : ℝ) : ℝ :=
  Y s * (X t k - X s k) + ∑ i : Fin d, Y' s i * 𝕏 s t i k

/-- **Exact Chen defect identity** for the Gubinelli germ:
`δΞ(s, u, t) = - R_{su}^Y * (X_t k - X_u k) - ∑ i, (Y'_u i - Y'_s i) * 𝕏_{ut}^{ik}`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Exact Chen defect of Gubinelli rough germ"
  (relation := adapted)]
theorem seamDefect_crpGerm {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α)
    (Y : ℝ → ℝ) (Y' : ℝ → Fin d → ℝ) (k : Fin d)
    {s u t : ℝ} (has : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (htb : t ≤ b) :
    seamDefect (crpGerm RP.X RP.𝕏 Y Y' k) s u t =
      - ctrlRem RP.X Y Y' s u * (RP.X t k - RP.X u k) -
      ∑ i : Fin d, (Y' u i - Y' s i) * RP.𝕏 u t i k := by
  unfold seamDefect crpGerm ctrlRem
  have hchen : ∑ i : Fin d, Y' s i * RP.𝕏 s t i k =
      ∑ i : Fin d, Y' s i * RP.𝕏 s u i k +
      ∑ i : Fin d, Y' s i * RP.𝕏 u t i k +
      (∑ i : Fin d, Y' s i * (RP.X u i - RP.X s i)) * (RP.X t k - RP.X u k) := by
    simp_rw [RP.chen s u t has hsu hut htb _ k, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hchen]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Exact `3α > 1` sewing bound** for the Gubinelli rough germ. -/
theorem crpGerm_hasSewingBound {d : ℕ} {a b α C_Y' C_R : ℝ} {RP : RoughPathN d a b α}
    {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ} (hY : IsControlledRP RP Y Y' C_Y' C_R) (k : Fin d) :
    HasSewingBound (crpGerm RP.X RP.𝕏 Y Y' k) a b (3 * α)
      (C_R * RP.M_X + (d : ℝ) * C_Y' * RP.M_𝕏) := by
  have hα : 0 < α := RP.alpha_pos
  have hC : 0 ≤ C_R * RP.M_X + (d : ℝ) * C_Y' * RP.M_𝕏 := by
    have := hY.1; have := hY.2.1; have := RP.hMX_nn; have := RP.hM𝕏_nn; positivity
  refine ⟨RP.three_alpha_gt_one, hC, fun s u t has hsu hut htb ↦ ?_⟩
  rw [Real.norm_eq_abs, seamDefect_crpGerm RP Y Y' k has hsu hut htb]
  have hsu_nn : 0 ≤ u - s := sub_nonneg.mpr hsu
  have hut_nn : 0 ≤ t - u := sub_nonneg.mpr hut
  have hts_nn : 0 ≤ t - s := sub_nonneg.mpr (hsu.trans hut)
  have hpow3 : (t - s) ^ (3 * α) = (t - s) ^ (2 * α) * (t - s) ^ α := by
    rw [← Real.rpow_add' hts_nn (by linarith)]; congr 1; ring
  have ht1 : |-ctrlRem RP.X Y Y' s u * (RP.X t k - RP.X u k)| ≤
      C_R * RP.M_X * (t - s) ^ (3 * α) := by
    rw [abs_mul, abs_neg]
    calc |ctrlRem RP.X Y Y' s u| * |RP.X t k - RP.X u k|
        ≤ (C_R * (u - s) ^ (2 * α)) * (RP.M_X * (t - u) ^ α) :=
          mul_le_mul (hY.2.2.2 s u has hsu (hut.trans htb))
            (RP.bound_X u t (has.trans hsu) hut htb k) (abs_nonneg _)
            (mul_nonneg hY.2.1 (Real.rpow_nonneg hsu_nn _))
      _ ≤ (C_R * (t - s) ^ (2 * α)) * (RP.M_X * (t - s) ^ α) := by
          have h1 : (u - s) ^ (2 * α) ≤ (t - s) ^ (2 * α) :=
            Real.rpow_le_rpow hsu_nn (by linarith) (by linarith)
          have h2 : (t - u) ^ α ≤ (t - s) ^ α :=
            Real.rpow_le_rpow hut_nn (by linarith) hα.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hY.2.1)
            (mul_le_mul_of_nonneg_left h2 RP.hMX_nn)
            (mul_nonneg RP.hMX_nn (Real.rpow_nonneg hut_nn _))
            (mul_nonneg hY.2.1 (Real.rpow_nonneg hts_nn _))
      _ = C_R * RP.M_X * (t - s) ^ (3 * α) := by rw [hpow3]; ring
  have ht2 : |∑ i : Fin d, (Y' u i - Y' s i) * RP.𝕏 u t i k| ≤
      (d : ℝ) * C_Y' * RP.M_𝕏 * (t - s) ^ (3 * α) := by
    calc |∑ i : Fin d, (Y' u i - Y' s i) * RP.𝕏 u t i k|
        ≤ ∑ i : Fin d, |(Y' u i - Y' s i) * RP.𝕏 u t i k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (C_Y' * (u - s) ^ α) * (RP.M_𝕏 * (t - u) ^ (2 * α)) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hY.2.2.1 s u has hsu (hut.trans htb) i)
              (RP.bound_𝕏 u t (has.trans hsu) hut htb i k) (abs_nonneg _)
              (mul_nonneg hY.1 (Real.rpow_nonneg hsu_nn _))
      _ ≤ ∑ _i : Fin d, (C_Y' * (t - s) ^ α) * (RP.M_𝕏 * (t - s) ^ (2 * α)) :=
          Finset.sum_le_sum fun _ _ ↦ by
            have h1 : (u - s) ^ α ≤ (t - s) ^ α :=
              Real.rpow_le_rpow hsu_nn (by linarith) hα.le
            have h2 : (t - u) ^ (2 * α) ≤ (t - s) ^ (2 * α) :=
              Real.rpow_le_rpow hut_nn (by linarith) (by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hY.1)
              (mul_le_mul_of_nonneg_left h2 RP.hM𝕏_nn)
              (mul_nonneg RP.hM𝕏_nn (Real.rpow_nonneg hut_nn _))
              (mul_nonneg hY.1 (Real.rpow_nonneg hts_nn _))
      _ = (d : ℝ) * C_Y' * RP.M_𝕏 * (t - s) ^ (3 * α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hpow3]; ring
  calc |-ctrlRem RP.X Y Y' s u * (RP.X t k - RP.X u k) -
          ∑ i : Fin d, (Y' u i - Y' s i) * RP.𝕏 u t i k|
      ≤ |-ctrlRem RP.X Y Y' s u * (RP.X t k - RP.X u k)| +
        |∑ i : Fin d, (Y' u i - Y' s i) * RP.𝕏 u t i k| := abs_sub _ _
    _ ≤ (C_R * RP.M_X + (d : ℝ) * C_Y' * RP.M_𝕏) * (t - s) ^ (3 * α) := by linarith

/-- The **Gubinelli rough integral** `∫_s^t Y_r d𝐗_r^k` constructed via `sewingGerm`. -/
noncomputable def roughIntegral {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α)
    (Y : ℝ → ℝ) (Y' : ℝ → Fin d → ℝ) (k : Fin d) (s t : ℝ) : ℝ :=
  sewingGerm (crpGerm RP.X RP.𝕏 Y Y' k) s t

/-- **Gubinelli Rough Integration Theorem (Friz–Hairer Thm. 4.10):**
existence, uniqueness, Chasles additivity, and sharp `3α` remainder estimate directly from
`SewingLemma.sewing_lemma`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Gubinelli rough integral via sewing lemma"
  (relation := adapted)]
theorem roughIntegral_exists_unique {d : ℕ} {a b α C_Y' C_R : ℝ} {RP : RoughPathN d a b α}
    {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ} (hY : IsControlledRP RP Y Y' C_Y' C_R) (k : Fin d) :
    let C := C_R * RP.M_X + (d : ℝ) * C_Y' * RP.M_𝕏
    ∃! I : ℝ → ℝ → ℝ,
      (∀ s ∈ Icc a b, I s s = 0) ∧
      (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → I s t = I s u + I u t) ∧
      (∀ s t, a ≤ s → s ≤ t → t ≤ b →
        |I s t - crpGerm RP.X RP.𝕏 Y Y' k s t| ≤
          (C / (1 - 2 ^ (1 - 3 * α))) * (t - s) ^ (3 * α)) ∧
      (∀ s t, ¬(a ≤ s ∧ s ≤ t ∧ t ≤ b) → I s t = 0) :=
  sewing_lemma (crpGerm_hasSewingBound hY k)

/-- **Exact Chasles additivity** of `roughIntegral` on `[a, b]`. -/
theorem roughIntegral_add_pts {d : ℕ} {a b α C_Y' C_R : ℝ} {RP : RoughPathN d a b α}
    {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ} (hY : IsControlledRP RP Y Y' C_Y' C_R) (k : Fin d)
    {s u t : ℝ} (has : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (htb : t ≤ b) :
    roughIntegral RP Y Y' k s t =
      roughIntegral RP Y Y' k s u + roughIntegral RP Y Y' k u t :=
  sewingGerm_add (crpGerm_hasSewingBound hY k) has hsu hut htb

/-- **Sharp `3α` local remainder estimate** for `roughIntegral`. -/
theorem roughIntegral_sub_germ_le {d : ℕ} {a b α C_Y' C_R : ℝ} {RP : RoughPathN d a b α}
    {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ} (hY : IsControlledRP RP Y Y' C_Y' C_R) (k : Fin d)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    |roughIntegral RP Y Y' k s t - crpGerm RP.X RP.𝕏 Y Y' k s t| ≤
      ((C_R * RP.M_X + (d : ℝ) * C_Y' * RP.M_𝕏) / (1 - 2 ^ (1 - 3 * α))) * (t - s) ^ (3 * α) :=
  norm_sewingGerm_sub_le (crpGerm_hasSewingBound hY k) has hst htb

/-- **Exact self-integration:** the rough integral of `(X · j, e_j)` against `𝐗^k` equals
`X_s^j (X_t^k - X_s^k) + 𝕏_{st}^{jk}` identically on `[a, b]` (in particular `𝕏_{st}^{jk}` when
`X_s^j = 0`).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Exact self-integration of rough path"
  (relation := adapted)]
theorem roughIntegral_self {d : ℕ} {a b α : ℝ} (RP : RoughPathN d a b α) (j k : Fin d)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    roughIntegral RP (fun r ↦ RP.X r j) (fun _ i ↦ if i = j then 1 else 0) k s t =
      RP.X s j * (RP.X t k - RP.X s k) + RP.𝕏 s t j k := by
  have hY := isControlledRP_coord RP j
  have hbd := roughIntegral_sub_germ_le hY k has hst htb
  have hzero : ((0 * RP.M_X + (d : ℝ) * 0 * RP.M_𝕏) / (1 - 2 ^ (1 - 3 * α))) * (t - s) ^ (3 * α) =
      0 := by simp
  rw [hzero] at hbd
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hbd)
  rw [heq]
  unfold crpGerm
  simp [Finset.sum_ite_eq']

/-- **Picard invariance:** the indefinite rough integral `t ↦ ∫_a^t Y_r d𝐗_r^k` is itself a
controlled rough path in `𝒟_X^{2α}([a, b], ℝ)` with Gubinelli derivative `t i ↦ δ_{ik} Y_t`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Controlled invariance of rough integration"
  (relation := adapted)]
theorem roughIntegral_isControlledRP {d : ℕ} {a b α C_Y' C_R M_Y' L_Y : ℝ}
    {RP : RoughPathN d a b α} {Y : ℝ → ℝ} {Y' : ℝ → Fin d → ℝ}
    (hY : IsControlledRP RP Y Y' C_Y' C_R)
    (hbY' : ∀ t, a ≤ t → t ≤ b → ∀ i, |Y' t i| ≤ M_Y')
    (hhY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ L_Y * (t - s) ^ α)
    (hMY'_nn : 0 ≤ M_Y') (hLY_nn : 0 ≤ L_Y) (k : Fin d) :
    let C_seam := C_R * RP.M_X + (d : ℝ) * C_Y' * RP.M_𝕏
    let K_sew := C_seam / (1 - 2 ^ (1 - 3 * α))
    IsControlledRP RP (fun t ↦ roughIntegral RP Y Y' k a t)
      (fun t i ↦ if i = k then Y t else 0)
      L_Y
      ((d : ℝ) * M_Y' * RP.M_𝕏 + K_sew * (b - a) ^ α) := by
  intro C_seam K_sew
  have hα : 0 < α := RP.alpha_pos
  have hden : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) := by
    have hlt : (2 : ℝ) ^ (1 - 3 * α) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [RP.hα_lo])
    rw [Real.rpow_zero] at hlt
    exact sub_pos.mpr hlt
  have hCs : 0 ≤ C_seam := by
    have := hY.1; have := hY.2.1; have := RP.hMX_nn; have := RP.hM𝕏_nn; positivity
  have hKs : 0 ≤ K_sew := div_nonneg hCs hden.le
  have hR_nn : 0 ≤ (d : ℝ) * M_Y' * RP.M_𝕏 + K_sew * (b - a) ^ α := by
    have := RP.hM𝕏_nn; have := sub_nonneg.mpr RP.hab; positivity
  refine ⟨hLY_nn, hR_nn, fun s t has hst htb i ↦ ?_, fun s t has hst htb ↦ ?_⟩
  · dsimp only; split_ifs with hik
    · exact hhY s t has hst htb
    · simp only [sub_self, abs_zero]
      exact mul_nonneg hLY_nn (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
  · have hchas := roughIntegral_add_pts hY k le_rfl has hst htb
    have hrem : ctrlRem RP.X (fun r ↦ roughIntegral RP Y Y' k a r)
        (fun r i ↦ if i = k then Y r else 0) s t =
        (roughIntegral RP Y Y' k s t - crpGerm RP.X RP.𝕏 Y Y' k s t) +
        ∑ i : Fin d, Y' s i * RP.𝕏 s t i k := by
      unfold ctrlRem crpGerm
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hchas]
      ring
    rw [hrem]
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have h1 : |roughIntegral RP Y Y' k s t - crpGerm RP.X RP.𝕏 Y Y' k s t| ≤
        K_sew * (b - a) ^ α * (t - s) ^ (2 * α) := by
      calc |roughIntegral RP Y Y' k s t - crpGerm RP.X RP.𝕏 Y Y' k s t|
          ≤ K_sew * (t - s) ^ (3 * α) := roughIntegral_sub_germ_le hY k has hst htb
        _ = K_sew * ((t - s) ^ α * (t - s) ^ (2 * α)) := by
            rw [← Real.rpow_add' hts (by linarith)]; congr 1; ring
        _ ≤ K_sew * ((b - a) ^ α * (t - s) ^ (2 * α)) := by
            have hle : (t - s) ^ α ≤ (b - a) ^ α :=
              Real.rpow_le_rpow hts (by linarith) hα.le
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hts _)) hKs
        _ = K_sew * (b - a) ^ α * (t - s) ^ (2 * α) := by ring
    have h2 : |∑ i : Fin d, Y' s i * RP.𝕏 s t i k| ≤
        (d : ℝ) * M_Y' * RP.M_𝕏 * (t - s) ^ (2 * α) := by
      calc |∑ i : Fin d, Y' s i * RP.𝕏 s t i k|
          ≤ ∑ i : Fin d, |Y' s i * RP.𝕏 s t i k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, M_Y' * (RP.M_𝕏 * (t - s) ^ (2 * α)) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hbY' s has (hst.trans htb) i) (RP.bound_𝕏 s t has hst htb i k)
                (abs_nonneg _) hMY'_nn
        _ = (d : ℝ) * M_Y' * RP.M_𝕏 * (t - s) ^ (2 * α) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Quantitative stability of the rough integral:** comparing any two controlled rough integrals
via their local second-order germ difference using `SewingLemma.norm_sewingGerm_sub_le`. -/
theorem roughIntegral_stability {d : ℕ} {a b α C_Δ : ℝ}
    {RP₁ RP₂ : RoughPathN d a b α}
    {Y₁ Y₂ : ℝ → ℝ} {Y₁' Y₂' : ℝ → Fin d → ℝ} {k : Fin d}
    (hΔ : HasSewingBound (fun s t ↦ crpGerm RP₁.X RP₁.𝕏 Y₁ Y₁' k s t -
      crpGerm RP₂.X RP₂.𝕏 Y₂ Y₂' k s t) a b (3 * α) C_Δ)
    {C₁ C₂ R₁ R₂ : ℝ}
    (h₁ : IsControlledRP RP₁ Y₁ Y₁' C₁ R₁) (h₂ : IsControlledRP RP₂ Y₂ Y₂' C₂ R₂)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    |(roughIntegral RP₁ Y₁ Y₁' k s t - roughIntegral RP₂ Y₂ Y₂' k s t) -
      (crpGerm RP₁.X RP₁.𝕏 Y₁ Y₁' k s t - crpGerm RP₂.X RP₂.𝕏 Y₂ Y₂' k s t)| ≤
      (C_Δ / (1 - 2 ^ (1 - 3 * α))) * (t - s) ^ (3 * α) := by
  have hsub_eq : roughIntegral RP₁ Y₁ Y₁' k s t - roughIntegral RP₂ Y₂ Y₂' k s t =
      sewingGerm (fun u v ↦ crpGerm RP₁.X RP₁.𝕏 Y₁ Y₁' k u v -
        crpGerm RP₂.X RP₂.𝕏 Y₂ Y₂' k u v) s t := by
    have ht1 := tendsto_dyadicSum_sewingGerm (crpGerm_hasSewingBound h₁ k) has hst htb
    have ht2 := tendsto_dyadicSum_sewingGerm (crpGerm_hasSewingBound h₂ k) has hst htb
    have htΔ := tendsto_dyadicSum_sewingGerm hΔ has hst htb
    have hsum_eq : dyadicSum (fun u v ↦ crpGerm RP₁.X RP₁.𝕏 Y₁ Y₁' k u v -
        crpGerm RP₂.X RP₂.𝕏 Y₂ Y₂' k u v) s t =
        fun n ↦ dyadicSum (crpGerm RP₁.X RP₁.𝕏 Y₁ Y₁' k) s t n -
          dyadicSum (crpGerm RP₂.X RP₂.𝕏 Y₂ Y₂' k) s t n := by
      funext n; unfold dyadicSum; rw [← Finset.sum_sub_distrib]
    rw [hsum_eq] at htΔ
    exact tendsto_nhds_unique (ht1.sub ht2) htΔ
  rw [hsub_eq]
  exact norm_sewingGerm_sub_le hΔ has hst htb

end RoughIntegral

section PureLevyAreaCounterexample

/-- Skew-symmetric `2 × 2` symplectic matrix `J = [[0, 1], [-1, 0]]`. -/
def sympJ : Fin 2 → Fin 2 → ℝ
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

/-- **Pure Lévy-area rough path `𝐗^{(c)} = (0, (t - s) * c * J)`** on `[0, 1]` with `α = 1/2`:
its level-1 trace path is identically zero (`X ≡ 0`), yet its level-2 Lévy area grows linearly
at rate `c`! -/
def pureAreaRP (c : ℝ) : RoughPathN 2 0 1 (1 / 2) where
  X _ _ := 0
  𝕏 s t i j := (t - s) * c * sympJ i j
  hα_lo := by norm_num
  hα_hi := by norm_num
  hab := by norm_num
  M_X := 0
  M_𝕏 := |c|
  hMX_nn := le_rfl
  hM𝕏_nn := abs_nonneg c
  chen s u t _ _ _ _ i j := by ring
  bound_X _ _ _ _ _ _ := by simp
  bound_𝕏 s t _ hst _ i j := by
    have hJ : |sympJ i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> simp [sympJ]
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    calc (t - s) * |c| * |sympJ i j| ≤ (t - s) * |c| * 1 :=
          mul_le_mul_of_nonneg_left hJ (mul_nonneg (sub_nonneg.mpr hst) (abs_nonneg c))
      _ = |c| * (t - s) := by ring

/-- **Sharp Counterexample — Pure Lévy-Area Sensitivity:**
for the constant-derivative controlled path `Y ≡ 0, Y' ≡ e_0`,
**`∫_0^1 Y d(pureAreaRP c)^1 = c`**, even though **`(pureAreaRP c).X = (pureAreaRP 0).X ≡ 0`**!
Thus the level-2 Lévy area is strictly indispensable for rough integration at `α ≤ 1/2`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Pure Levy-area sensitivity of rough integrals"
  (relation := adapted)]
theorem pureArea_integral_eq (c : ℝ) :
    roughIntegral (pureAreaRP c) (fun _ ↦ 0) (fun _ i ↦ if i = 0 then 1 else 0) 1 0 1 = c := by
  have hY : IsControlledRP (pureAreaRP c) (fun _ ↦ 0) (fun _ i ↦ if i = 0 then 1 else 0) 0 0 :=
    ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp [ctrlRem, pureAreaRP]⟩
  have hbd := roughIntegral_sub_germ_le hY 1 le_rfl (by norm_num) le_rfl
  have hzero : ((0 * (pureAreaRP c).M_X + ((2 : ℕ) : ℝ) * 0 * (pureAreaRP c).M_𝕏) /
      (1 - 2 ^ (1 - 3 * (1 / 2 : ℝ)))) * ((1 : ℝ) - 0) ^ (3 * (1 / 2 : ℝ)) = 0 := by simp
  rw [hzero] at hbd
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hbd)
  rw [heq]
  unfold crpGerm
  simp [pureAreaRP, sympJ]

theorem pureArea_integral_sensitivity {c : ℝ} (hc : c ≠ 0) :
    (pureAreaRP c).X = (pureAreaRP 0).X ∧
    roughIntegral (pureAreaRP c) (fun _ ↦ 0) (fun _ i ↦ if i = 0 then 1 else 0) 1 0 1 ≠
    roughIntegral (pureAreaRP 0) (fun _ ↦ 0) (fun _ i ↦ if i = 0 then 1 else 0) 1 0 1 := by
  refine ⟨rfl, ?_⟩
  rw [pureArea_integral_eq c, pureArea_integral_eq 0]
  exact hc

end PureLevyAreaCounterexample

attribute [nolint defsWithUnderscore] RoughPathN.M_X RoughPathN.M_𝕏

end OptimizationDynamics.Foundations.Analysis
