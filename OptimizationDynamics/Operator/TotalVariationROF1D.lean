/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# 1D Total-Variation (ROF) Denoising, Fenchel Dual, Contrast Loss, and Bregman Recovery

This module formalizes discrete 1D Rudin–Osher–Fatemi (ROF, 1992) total-variation denoising,
Chambolle's (2004) dual projection formulation, exact contrast loss, and 1-step Burger–Osher
(2004) Bregman contrast recovery on `Fin (n + 1) → ℝ`:

1. **Discrete 1D difference operator, negative divergence & exact adjointness**:
   - `diff1D u i = u i.succ - u i.castSucc`, `tv1D u = ∑ i, |diff1D u i|`.
   - `adjDiff1D p` with exact adjoint identity `diff1D_adjoint_eq` and `sum_adjDiff1D_eq_zero`.
2. **ROF variational objective & structural properties**:
   - `rofObj lam f u = (1 / 2) * ∑ j, (u j - f j)² + lam * tv1D u`.
   - `rof_minimizer_unique`: exact uniqueness via `1`-strong convexity.
   - `rof_mean_preservation`: `∑ j, u j = ∑ j, f j`.
   - `rof_tv_nonexpansive`: `tv1D u ≤ tv1D f` (for `lam > 0`).
   - `rof_max_principle`: `m ≤ f j ≤ M ⇒ m ≤ u j ≤ M`.
3. **Exact KKT / Fenchel–Rockafellar dual & Chambolle (2004) projection**:
   - `IsROFDual lam f u p`: `|p i| ≤ lam`, `u = f - D^* p`, `p i * (D u) i = lam * |(D u) i|`.
   - `rof_kkt_sufficient`: exact global primal optimality, **exact strong duality**
     `J_λ(u) = (1 / 2) ‖f‖² - (1 / 2) ‖D^* p - f‖²`, and **exact Chambolle dual optimality**!
   - `rof_extinction_iff`: constant-vector extinction iff `∃ p, |p| ≤ lam ∧ D^* p = f - c`.
4. **Closed-form solutions, Tikhonov comparison & exact 1-step Bregman recovery**:
   - `rof_two_pixel_exact` vs. `tikhonov_two_pixel_never_constant`: linear shrinkage and finite
     extinction threshold `λ = h / 2` for TV vs. never-constant quadratic Tikhonov.
   - `rof_pulse4_exact` (`f = ![0, 1, 1, 0]`): exact closed-form `u* = ![t, 1 - t, 1 - t, t]` with
     `t = min lam (1 / 2)` (exact contrast loss `2 lam`, total extinction at `λ_max = 1 / 2`!).
   - `bregman_pulse4_exact_recovery`: 1-step Burger–Osher Bregman iteration `f₁ = f + D^* p₀`
     recovers **`u₁ = ![0, 1, 1, 0] = f` exactly** for every `0 ≤ lam ≤ 1 / 2`!

Background references: [evans2010], Rudin–Osher–Fatemi (1992), Chambolle (2004), and
Burger–Osher (2004).
-/

@[expose] public section

noncomputable section

open BigOperators Finset

namespace OptimizationDynamics.Operator.TotalVariationROF1D

section DiscreteOperators

/-- Forward difference operator `(D u)_i = u_{i+1} - u_i` on `Fin (n + 1) → ℝ`. -/
def diff1D {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  u i.succ - u i.castSucc

/-- Discrete 1D isotropic total variation `TV(u) = ∑ i, |u_{i+1} - u_i|`. -/
def tv1D {n : ℕ} (u : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, |diff1D u i|

/-- Discrete negative divergence `D^* : (Fin n → ℝ) → (Fin (n + 1) → ℝ)` adjoint to `diff1D`
(with zero boundary fluxes `p(-1) = p(n) = 0`). -/
def adjDiff1D {n : ℕ} (p : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (if h : 0 < j.1 then p ⟨j.1 - 1, by omega⟩ else 0) -
  (if h : j.1 < n then p ⟨j.1, h⟩ else 0)

/-- **Exact discrete summation-by-parts / adjoint identity**:
`∑ i : Fin n, diff1D u i * p i = ∑ j : Fin (n + 1), u j * adjDiff1D p j`. -/
@[main_result, folklore]
theorem diff1D_adjoint_eq {n : ℕ} (u : Fin (n + 1) → ℝ) (p : Fin n → ℝ) :
    ∑ i : Fin n, diff1D u i * p i = ∑ j : Fin (n + 1), u j * adjDiff1D p j := by
  have h1 : ∑ j : Fin (n + 1),
      u j * (if h : 0 < j.1 then p ⟨j.1 - 1, by omega⟩ else 0) =
      ∑ i : Fin n, u i.succ * p i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
      Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
  have h2 : ∑ j : Fin (n + 1),
      u j * (if h : j.1 < n then p ⟨j.1, h⟩ else 0) =
      ∑ i : Fin n, u i.castSucc * p i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      mul_zero, add_zero, Fin.eta]
  calc ∑ i : Fin n, diff1D u i * p i
      = ∑ i : Fin n, (u i.succ * p i - u i.castSucc * p i) :=
        Finset.sum_congr rfl fun i _ ↦ by unfold diff1D; ring
    _ = ∑ i : Fin n, u i.succ * p i - ∑ i : Fin n, u i.castSucc * p i :=
        Finset.sum_sub_distrib _ _
    _ = ∑ j : Fin (n + 1), u j * (if h : 0 < j.1 then p ⟨j.1 - 1, by omega⟩ else 0) -
        ∑ j : Fin (n + 1), u j * (if h : j.1 < n then p ⟨j.1, h⟩ else 0) := by
        rw [h1, h2]
    _ = ∑ j : Fin (n + 1), u j * adjDiff1D p j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by unfold adjDiff1D; ring

/-- Exact zero-sum conservation property `∑ j, adjDiff1D p j = 0`. -/
lemma sum_adjDiff1D_eq_zero {n : ℕ} (p : Fin n → ℝ) :
    ∑ j : Fin (n + 1), adjDiff1D p j = 0 := by
  have h := diff1D_adjoint_eq (fun _ : Fin (n + 1) ↦ (1 : ℝ)) p
  have hl : ∑ i : Fin n, diff1D (fun _ ↦ (1 : ℝ)) i * p i = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [diff1D]
  simpa [hl] using h.symm

lemma tv1D_add_const {n : ℕ} (u : Fin (n + 1) → ℝ) (c : ℝ) :
    tv1D (fun j ↦ u j + c) = tv1D u := by
  unfold tv1D diff1D
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

lemma tv1D_nonneg {n : ℕ} (u : Fin (n + 1) → ℝ) : 0 ≤ tv1D u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma tv1D_convex {n : ℕ} (u v : Fin (n + 1) → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tv1D (fun j ↦ (1 - t) * u j + t * v j) ≤ (1 - t) * tv1D u + t * tv1D v := by
  unfold tv1D
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heq : diff1D (fun j ↦ (1 - t) * u j + t * v j) i =
      (1 - t) * diff1D u i + t * diff1D v i := by unfold diff1D; ring
  rw [heq]
  calc |(1 - t) * diff1D u i + t * diff1D v i|
      ≤ |(1 - t) * diff1D u i| + |t * diff1D v i| := abs_add_le _ _
    _ = (1 - t) * |diff1D u i| + t * |diff1D v i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]

end DiscreteOperators

section ROFVariational

/-- 1D Rudin–Osher–Fatemi (ROF) denoising objective:
`J_λ(u) = (1 / 2) * ∑ j, (u j - f j)² + lam * TV(u)`. -/
def rofObj {n : ℕ} (lam : ℝ) (f u : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin (n + 1), (u j - f j) ^ 2) + lam * tv1D u

/-- Predicate asserting `u` globally minimizes `rofObj lam f`. -/
def IsROFMin {n : ℕ} (lam : ℝ) (f u : Fin (n + 1) → ℝ) : Prop :=
  ∀ v : Fin (n + 1) → ℝ, rofObj lam f u ≤ rofObj lam f v

/-- **Uniqueness of the 1D ROF minimizer** (`1`-strong convexity of the fidelity term). -/
@[main_result, folklore]
theorem rof_minimizer_unique {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {f u v : Fin (n + 1) → ℝ} (hu : IsROFMin lam f u) (hv : IsROFMin lam f v) :
    u = v := by
  let m : Fin (n + 1) → ℝ := fun j ↦ (1 / 2 : ℝ) * u j + (1 / 2 : ℝ) * v j
  have hmid_tv : tv1D m ≤ (1 / 2 : ℝ) * tv1D u + (1 / 2 : ℝ) * tv1D v := by
    have h := tv1D_convex u v (t := 1 / 2) (by norm_num) (by norm_num)
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at h
    exact h
  have hfid : (1 / 2 : ℝ) * ∑ j : Fin (n + 1), (m j - f j) ^ 2 +
      (1 / 8 : ℝ) * ∑ j : Fin (n + 1), (u j - v j) ^ 2 =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), (u j - f j) ^ 2) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), (v j - f j) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [m]; ring
  have hle_m : rofObj lam f u ≤ rofObj lam f m := hu m
  have hle_uv : rofObj lam f u ≤ rofObj lam f v := hu v
  have hle_vu : rofObj lam f v ≤ rofObj lam f u := hv u
  have heq : rofObj lam f u = rofObj lam f v := le_antisymm hle_uv hle_vu
  have hsq_zero : ∑ j : Fin (n + 1), (u j - v j) ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ j : Fin (n + 1), (u j - v j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htv_mul := mul_le_mul_of_nonneg_left hmid_tv hlam
    unfold rofObj at hle_m heq
    linarith
  have hpt : ∀ j : Fin (n + 1), (u j - v j) ^ 2 = 0 := fun j ↦ by
    have := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (u k - v k)) |>.mp hsq_zero
    exact this j (Finset.mem_univ j)
  ext j
  have := sq_eq_zero_iff.mp (hpt j)
  linarith

/-- **Exact mean preservation**: every ROF minimizer has the exact same sum as the input `f`. -/
@[main_result, folklore]
theorem rof_mean_preservation {n : ℕ} {lam : ℝ} {f u : Fin (n + 1) → ℝ}
    (hu : IsROFMin lam f u) :
    ∑ j : Fin (n + 1), u j = ∑ j : Fin (n + 1), f j := by
  let c : ℝ := (∑ j : Fin (n + 1), f j - ∑ j : Fin (n + 1), u j) / ((n : ℝ) + 1)
  have hmin := hu (fun j ↦ u j + c)
  unfold rofObj at hmin
  rw [tv1D_add_const] at hmin
  have hexp : ∑ j : Fin (n + 1), (u j + c - f j) ^ 2 =
      ∑ j : Fin (n + 1), (u j - f j) ^ 2 +
      2 * c * (∑ j : Fin (n + 1), u j - ∑ j : Fin (n + 1), f j) +
      ((n : ℝ) + 1) * c ^ 2 := by
    have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := Fintype.card_fin (n + 1)
    calc ∑ j : Fin (n + 1), (u j + c - f j) ^ 2
        = ∑ j : Fin (n + 1), ((u j - f j) ^ 2 + 2 * c * (u j - f j) + c ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin (n + 1), (u j - f j) ^ 2 +
          2 * c * ∑ j : Fin (n + 1), (u j - f j) +
          ((n : ℝ) + 1) * c ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            hcard, Nat.cast_add, Nat.cast_one]
      _ = _ := by rw [Finset.sum_sub_distrib]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsimpl : 2 * c * (∑ j : Fin (n + 1), u j - ∑ j : Fin (n + 1), f j) +
      ((n : ℝ) + 1) * c ^ 2 = -((n : ℝ) + 1) * c ^ 2 := by
    dsimp [c]; field_simp [hpos.ne']; ring
  have hc2 : c ^ 2 ≤ 0 := by nlinarith
  have hc0 : c = 0 := by nlinarith
  have hnum : (∑ j : Fin (n + 1), f j - ∑ j : Fin (n + 1), u j) = 0 := by
    dsimp [c] at hc0
    exact (div_eq_zero_iff.mp hc0).resolve_right hpos.ne'
  linarith

/-- **TV non-expansiveness**: for `lam > 0`, `tv1D u ≤ tv1D f`. -/
theorem rof_tv_nonexpansive {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f u : Fin (n + 1) → ℝ} (hu : IsROFMin lam f u) :
    tv1D u ≤ tv1D f := by
  have h := hu f
  unfold rofObj at h
  simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero,
    zero_add] at h
  have hnn : 0 ≤ ∑ j : Fin (n + 1), (u j - f j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- **Discrete maximum principle**: if `m ≤ f j ≤ M` for all `j`, then `m ≤ u j ≤ M` for all `j`. -/
@[main_result, folklore]
theorem rof_max_principle {n : ℕ} {lam m M : ℝ} (hlam : 0 ≤ lam) (hmM : m ≤ M)
    {f u : Fin (n + 1) → ℝ} (hu : IsROFMin lam f u)
    (hlo : ∀ j, m ≤ f j) (hhi : ∀ j, f j ≤ M) (j : Fin (n + 1)) :
    m ≤ u j ∧ u j ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max m (min M t)
  let uc : Fin (n + 1) → ℝ := fun k ↦ clamp (u k)
  have hmax_lip : ∀ x y : ℝ, |max m x - max m y| ≤ |x - y| := fun x y ↦ by
    rw [abs_le]
    rcases le_total m x with hx | hx <;> rcases le_total m y with hy | hy <;>
      simp only [max_eq_right, max_eq_left, hx, hy]
    · exact abs_le.mp le_rfl
    · constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · simp [abs_nonneg]
  have hmin_lip : ∀ x y : ℝ, |min M x - min M y| ≤ |x - y| := fun x y ↦ by
    rw [abs_le]
    rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy]
    · simp [abs_nonneg]
    · constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · exact abs_le.mp le_rfl
  have hclamp_lip : ∀ a b : ℝ, |clamp a - clamp b| ≤ |a - b| := fun a b ↦
    (hmax_lip (min M a) (min M b)).trans (hmin_lip a b)
  have hfid_le : ∀ k : Fin (n + 1), (uc k - f k) ^ 2 ≤ (u k - f k) ^ 2 := fun k ↦ by
    have hfk : clamp (f k) = f k := by
      dsimp [clamp]; rw [min_eq_right (hhi k), max_eq_right (hlo k)]
    have h := hclamp_lip (u k) (f k)
    rw [hfk] at h
    dsimp [uc]
    nlinarith [sq_abs (clamp (u k) - f k), sq_abs (u k - f k),
      abs_nonneg (clamp (u k) - f k), abs_nonneg (u k - f k)]
  have htv_le : tv1D uc ≤ tv1D u :=
    Finset.sum_le_sum fun i _ ↦ hclamp_lip (u i.succ) (u i.castSucc)
  have huc_min : IsROFMin lam f uc := fun v ↦ by
    have hobj : rofObj lam f uc ≤ rofObj lam f u := by
      unfold rofObj
      linarith [Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hfid_le k,
        mul_le_mul_of_nonneg_left htv_le hlam]
    exact hobj.trans (hu v)
  have heq : u = uc := rof_minimizer_unique hlam hu huc_min
  rw [heq]; dsimp [uc, clamp]
  exact ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩

end ROFVariational

section FenchelDualAndChambolle

/-- **Exact KKT / Fenchel–Rockafellar dual optimality certificate** for 1D ROF:
1. Dual feasibility: `|p i| ≤ lam` for all `i`.
2. Primal recovery: `u j = f j - adjDiff1D p j` for all `j`.
3. Complementary slackness: `p i * diff1D u i = lam * |diff1D u i|` for all `i`. -/
structure IsROFDual {n : ℕ} (lam : ℝ) (f u : Fin (n + 1) → ℝ) (p : Fin n → ℝ) : Prop where
  dual_feas : ∀ i : Fin n, |p i| ≤ lam
  primal_eq : ∀ j : Fin (n + 1), u j = f j - adjDiff1D p j
  compl_slack : ∀ i : Fin n, p i * diff1D u i = lam * |diff1D u i|

/-- Chambolle (2004) dual projection objective `(1 / 2) * ∑ j, (adjDiff1D q j - f j)²`. -/
def chambolleDual {n : ℕ} (f : Fin (n + 1) → ℝ) (q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (n + 1), (adjDiff1D q j - f j) ^ 2

/-- **Exact KKT sufficiency, zero duality gap & Chambolle (2004) dual projection theorem**:
if `IsROFDual lam f u p`, then:
1. `u` is the global minimizer of `rofObj lam f`.
2. Exact zero duality gap:
   `rofObj lam f u = (1 / 2) * ∑ j, (f j)² - chambolleDual f p`.
3. `p` globally minimizes `chambolleDual f` over `{ q : ∀ i, |q i| ≤ lam }`. -/
@[main_result, folklore]
theorem rof_kkt_sufficient {n : ℕ} {lam : ℝ} {f u : Fin (n + 1) → ℝ} {p : Fin n → ℝ}
    (hkkt : IsROFDual lam f u p) :
    IsROFMin lam f u ∧
    rofObj lam f u = (1 / 2 : ℝ) * (∑ j : Fin (n + 1), (f j) ^ 2) - chambolleDual f p ∧
    (∀ q : Fin n → ℝ, (∀ i, |q i| ≤ lam) → chambolleDual f p ≤ chambolleDual f q) := by
  have hdiff_bound : ∀ (v : Fin (n + 1) → ℝ) (q : Fin n → ℝ),
      (∀ i, |q i| ≤ lam) → ∑ i : Fin n, diff1D v i * q i ≤ lam * tv1D v := by
    intro v q hq
    unfold tv1D; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc diff1D v i * q i ≤ |diff1D v i * q i| := le_abs_self _
      _ = |diff1D v i| * |q i| := abs_mul _ _
      _ ≤ |diff1D v i| * lam := mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
      _ = lam * |diff1D v i| := mul_comm _ _
  have hu_tv_eq : ∑ i : Fin n, diff1D u i * p i = lam * tv1D u := by
    unfold tv1D; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm, hkkt.compl_slack i]
  have hmin : IsROFMin lam f u := fun v ↦ by
    have hsq : ∑ j : Fin (n + 1), (v j - f j) ^ 2 =
        ∑ j : Fin (n + 1), (u j - f j) ^ 2 +
        ∑ j : Fin (n + 1), (v j - u j) ^ 2 +
        2 * ∑ j : Fin (n + 1), (v j - u j) * (u j - f j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hlin : ∑ j : Fin (n + 1), (v j - u j) * (u j - f j) =
        -(∑ i : Fin n, diff1D v i * p i) + lam * tv1D u := by
      calc ∑ j : Fin (n + 1), (v j - u j) * (u j - f j)
          = -(∑ j : Fin (n + 1), (v j - u j) * adjDiff1D p j) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hkkt.primal_eq j]; ring
        _ = -(∑ i : Fin n, diff1D (fun j ↦ v j - u j) i * p i) := by
            rw [← diff1D_adjoint_eq]
        _ = -(∑ i : Fin n, (diff1D v i * p i - diff1D u i * p i)) := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by unfold diff1D; ring
        _ = -(∑ i : Fin n, diff1D v i * p i) + ∑ i : Fin n, diff1D u i * p i := by
            rw [Finset.sum_sub_distrib]; ring
        _ = -(∑ i : Fin n, diff1D v i * p i) + lam * tv1D u := by rw [hu_tv_eq]
    have hnn : 0 ≤ ∑ j : Fin (n + 1), (v j - u j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbd := hdiff_bound v p hkkt.dual_feas
    unfold rofObj
    linarith
  have hgap : rofObj lam f u =
      (1 / 2 : ℝ) * (∑ j : Fin (n + 1), (f j) ^ 2) - chambolleDual f p := by
    have h1 : ∑ j : Fin (n + 1), (u j - f j) ^ 2 + 2 * ∑ j : Fin (n + 1), u j * adjDiff1D p j =
        ∑ j : Fin (n + 1), (f j) ^ 2 - ∑ j : Fin (n + 1), (adjDiff1D p j - f j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hkkt.primal_eq j]; ring
    have h2 : ∑ j : Fin (n + 1), u j * adjDiff1D p j = lam * tv1D u := by
      rw [← diff1D_adjoint_eq, hu_tv_eq]
    unfold rofObj chambolleDual
    linarith
  have hdual : ∀ q : Fin n → ℝ, (∀ i, |q i| ≤ lam) → chambolleDual f p ≤ chambolleDual f q := by
    intro q hq
    have hsq : ∑ j : Fin (n + 1), (adjDiff1D q j - f j) ^ 2 =
        ∑ j : Fin (n + 1), (adjDiff1D p j - f j) ^ 2 +
        ∑ j : Fin (n + 1), (adjDiff1D q j - adjDiff1D p j) ^ 2 +
        2 * ∑ j : Fin (n + 1), (adjDiff1D q j - adjDiff1D p j) * (adjDiff1D p j - f j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcross : ∑ j : Fin (n + 1), (adjDiff1D q j - adjDiff1D p j) * (adjDiff1D p j - f j) =
        lam * tv1D u - ∑ i : Fin n, diff1D u i * q i := by
      calc ∑ j : Fin (n + 1), (adjDiff1D q j - adjDiff1D p j) * (adjDiff1D p j - f j)
          = ∑ j : Fin (n + 1), u j * adjDiff1D p j - ∑ j : Fin (n + 1), u j * adjDiff1D q j := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hkkt.primal_eq j]; ring
        _ = ∑ i : Fin n, diff1D u i * p i - ∑ i : Fin n, diff1D u i * q i := by
            rw [← diff1D_adjoint_eq, ← diff1D_adjoint_eq]
        _ = lam * tv1D u - ∑ i : Fin n, diff1D u i * q i := by rw [hu_tv_eq]
    have hnn : 0 ≤ ∑ j : Fin (n + 1), (adjDiff1D q j - adjDiff1D p j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbd := hdiff_bound u q hq
    unfold chambolleDual
    linarith
  exact ⟨hmin, hgap, hdual⟩

end FenchelDualAndChambolle

section ExactSolutionsAndBregman

/-- **Exact 2-pixel TV step denoising**: for `f = ![0, h]` (`h ≥ 0`, `lam ≥ 0`), the unique
ROF minimizer is `u* = ![min lam (h / 2), h - min lam (h / 2)]` (exact linear shrinkage up to
extinction threshold `λ_max = h / 2`). -/
@[main_result, folklore]
theorem rof_two_pixel_exact {h lam : ℝ} (hh : 0 ≤ h) (hlam : 0 ≤ lam) :
    let t := min lam (h / 2)
    IsROFMin lam ![0, h] ![t, h - t] := by
  intro t
  have hcert : IsROFDual lam ![0, h] ![t, h - t] ![t] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i
      have ht0 : 0 ≤ t := le_min hlam (by linarith)
      change |t| ≤ lam
      rw [abs_of_nonneg ht0]
      exact min_le_left _ _
    · intro j; fin_cases j <;> simp [adjDiff1D]
    · intro i; fin_cases i
      change t * diff1D (![t, h - t] : Fin 2 → ℝ) 0 = lam * |diff1D (![t, h - t] : Fin 2 → ℝ) 0|
      have hd : diff1D (![t, h - t] : Fin 2 → ℝ) 0 = h - 2 * t := by
        simp [diff1D]; ring
      rw [hd, abs_of_nonneg (by linarith [min_le_right lam (h / 2)] : 0 ≤ h - 2 * t)]
      by_cases hle : lam ≤ h / 2
      · rw [show t = lam from min_eq_left hle]
      · push Not at hle
        rw [show t = h / 2 from min_eq_right hle.le]; ring
  exact (rof_kkt_sufficient hcert).1

/-- **Quadratic Tikhonov never reaches constant extinction** on `f = ![0, h]` (`h > 0`, `lam ≥ 0`):
its exact minimizer `![lam h / (1 + 2 lam), (1 + lam) h / (1 + 2 lam)]` has strictly positive
jump `h / (1 + 2 lam) > 0` for every finite `lam ≥ 0`. -/
theorem tikhonov_two_pixel_never_constant {h lam : ℝ} (hh : 0 < h) (hlam : 0 ≤ lam) :
    let u0 := lam * h / (1 + 2 * lam)
    let u1 := (1 + lam) * h / (1 + 2 * lam)
    u1 - u0 = h / (1 + 2 * lam) ∧ 0 < u1 - u0 := by
  have hd : 0 < 1 + 2 * lam := by linarith
  have heq : (1 + lam) * h / (1 + 2 * lam) - lam * h / (1 + 2 * lam) = h / (1 + 2 * lam) := by
    field_simp [hd.ne']; ring
  exact ⟨heq, heq ▸ div_pos hh hd⟩

/-- **Exact `n = 4` pulse denoising (`f = ![0, 1, 1, 0]`, contrast loss & extinction)**:
for every `lam ≥ 0`, the unique ROF minimizer is `u* = ![t, 1 - t, 1 - t, t]` with
`t = min lam (1 / 2)` — exact contrast loss `2 lam` for `0 ≤ lam ≤ 1 / 2`, and total collapse
to the constant mean `![1/2, 1/2, 1/2, 1/2]` for all `lam ≥ 1 / 2`! -/
@[main_result, folklore]
theorem rof_pulse4_exact {lam : ℝ} (hlam : 0 ≤ lam) :
    let t := min lam (1 / 2)
    IsROFMin lam ![0, 1, 1, 0] ![t, 1 - t, 1 - t, t] := by
  intro t
  have ht0 : 0 ≤ t := le_min hlam (by norm_num)
  have ht_le : t ≤ lam := min_le_left _ _
  have hcert : IsROFDual lam ![0, 1, 1, 0] ![t, 1 - t, 1 - t, t] ![t, 0, -t] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i
      · change |t| ≤ lam; rw [abs_of_nonneg ht0]; exact ht_le
      · change |(0 : ℝ)| ≤ lam; simp [hlam]
      · change |-t| ≤ lam; rw [abs_neg, abs_of_nonneg ht0]; exact ht_le
    · intro j; fin_cases j <;> simp [adjDiff1D]
    · intro i; fin_cases i
      · change t * diff1D (![t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 =
          lam * |diff1D (![t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0|
        have hd : diff1D (![t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 = 1 - 2 * t := by
          simp [diff1D]; ring
        rw [hd, abs_of_nonneg (by linarith [min_le_right lam (1 / 2)] : 0 ≤ 1 - 2 * t)]
        by_cases hle : lam ≤ 1 / 2
        · rw [show t = lam from min_eq_left hle]
        · push Not at hle; rw [show t = 1 / 2 from min_eq_right hle.le]; ring
      · simp [diff1D]
      · change (-t) * diff1D (![t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 =
          lam * |diff1D (![t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2|
        have hd : diff1D (![t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 = -(1 - 2 * t) := by
          simp [diff1D]; ring
        rw [hd, abs_neg, abs_of_nonneg (by linarith [min_le_right lam (1 / 2)] : 0 ≤ 1 - 2 * t)]
        by_cases hle : lam ≤ 1 / 2
        · rw [show t = lam from min_eq_left hle]; ring
        · push Not at hle; rw [show t = 1 / 2 from min_eq_right hle.le]; ring
  exact (rof_kkt_sufficient hcert).1

/-- **1-step Burger–Osher (2004) Bregman iteration restores exact full contrast**:
for `f = ![0, 1, 1, 0]` and every `0 ≤ lam ≤ 1 / 2`, updating the datum to
`f₁ = f + D^* p₀ = ![-lam, 1 + lam, 1 + lam, -lam]` yields exact ROF minimizer
**`u₁ = ![0, 1, 1, 0] = f`** (zero contrast loss!). -/
@[main_result, folklore]
theorem bregman_pulse4_exact_recovery {lam : ℝ} (hlam : 0 ≤ lam) :
    let f : Fin 4 → ℝ := ![0, 1, 1, 0]
    let p0 : Fin 3 → ℝ := ![lam, 0, -lam]
    let f1 : Fin 4 → ℝ := fun j ↦ f j + adjDiff1D p0 j
    IsROFMin lam f1 f := by
  intro f p0 f1
  have hcert : IsROFDual lam f1 f p0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [p0, abs_of_nonneg hlam, hlam]
    · intro j; dsimp [f1]; ring
    · intro i; fin_cases i <;> simp [p0, f, diff1D]
  exact (rof_kkt_sufficient hcert).1

end ExactSolutionsAndBregman

end OptimizationDynamics.Operator.TotalVariationROF1D
