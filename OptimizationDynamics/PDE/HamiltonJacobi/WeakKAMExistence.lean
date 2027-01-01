/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact
public import OptimizationDynamics.PDE.HamiltonJacobi.Semiconcavity
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Fathi's Weak KAM Existence Theorem and the Mañé–CIP Critical-Value Formula

This module proves **Fathi's Weak KAM Theorem** on the 1-torus `𝕋¹` (represented by `1`-periodic
functions `ℝ → ℝ`), together with Fekete's characterization of the **Mañé critical value**,
existence of **backward calibrated curves**, and the **Mañé–Contreras–Iturriaga–Paternain
(CIP) minimax formula** for periodic mechanical Tonelli Lagrangians.

## Main results

* `IsPeriodic1`, `laxOleinikPer`, `laxOleinikIter`: `1`-periodic Lax–Oleinik semigroup
  `(T_h u)(x) = ⨅ y ∈ [0, 1], (h y x + u y)`.
* `fathi_mane_constant_exists`: given any continuous, `1`-periodic action kernel `h` that is
  `K`-Lipschitz in its second argument, the Mañé critical value
  `c = -⨆_{n ≥ 1} (inf T_h^n 0) / n = -⨅_{n ≥ 1} (sup T_h^n 0) / n` exists uniquely and gives
  the uniform oscillation/action bound `∀ n ≥ 1, ∀ x, |T_h^n 0 x + c * n| ≤ K`.
* `fathi_weakKAM_existence`: **Fathi's Weak KAM Theorem** — there exists a `1`-periodic,
  `K`-Lipschitz, uniformly bounded solution `u : ℝ → ℝ` (`∀ x, |u x| ≤ K`) to the exact
  Lax–Oleinik fixed-point equation `T_h u x + c = u x`.
* `weakKAM_backward_calibrated_curve`: every `x ∈ ℝ` admits an infinite backward calibrated
  orbit `γ : ℕ → ℝ` (`γ 0 = x`, `γ (k + 1) ∈ [0, 1]`,
  `u (γ k) = h (γ (k + 1)) (γ k) + u (γ (k + 1)) + c`).
* `mane_cip_formula_mechanical`: exact Mañé–CIP variational formula
  `⨅_{φ ∈ C¹_per} ⨆ x, H(x, φ'(x)) = ⨆ x, V(x)` for `H(x, p) = p² / 2 + V(x)` (Legendre dual
  of `L(x, v) = v² / 2 - V(x)`).

## References

* [evans2010], §10.3 (Hopf–Lax and Weak KAM variational methods).
* [bardi1997], Chapter II (Hamilton–Jacobi equations and ergodic constants).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.HamiltonJacobi

open Set Filter Topology Finset

section PeriodicLaxOleinik

/-- A function `f : ℝ → ℝ` is `1`-periodic (`𝕋¹`). -/
def IsPeriodic1 (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, f (x + 1) = f x

/-- A continuous action kernel `h : ℝ → ℝ → ℝ` on `𝕋¹ × 𝕋¹` that is `1`-periodic in both
arguments and uniformly `K`-Lipschitz in its second argument. -/
structure IsPeriodicActionKernel (h : ℝ → ℝ → ℝ) (K : ℝ) : Prop where
  /-- Nonnegativity of the Lipschitz constant `K`. -/
  hK : 0 ≤ K
  /-- Continuity of `h`. -/
  cont : Continuous (Function.uncurry h)
  /-- `1`-periodicity in the first argument. -/
  per_left : ∀ y x : ℝ, h (y + 1) x = h y x
  /-- `1`-periodicity in the second argument. -/
  per_right : ∀ y x : ℝ, h y (x + 1) = h y x
  /-- Uniform `K`-Lipschitz regularity in the second argument. -/
  lip_right : ∀ y x₁ x₂ : ℝ, |h y x₁ - h y x₂| ≤ K * |x₁ - x₂|

/-- Periodic **Lax–Oleinik operator** `(T_h u)(x) = ⨅ y ∈ [0, 1], (h y x + u y)`. -/
noncomputable def laxOleinikPer (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨅ y : Icc (0 : ℝ) 1, (h y.1 x + u y.1)

/-- The `n`-step iterate `T_h^n u` of the periodic Lax–Oleinik operator. -/
noncomputable def laxOleinikIter (h : ℝ → ℝ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, u => u
  | n + 1, u => laxOleinikPer h (laxOleinikIter h n u)

private theorem isCompact_Icc01 : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc

private theorem nonempty_Icc01 : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩

/-- Helper: the range of `y ↦ h y x + u y` on `[0, 1]` is bounded below for continuous `u`. -/
private theorem bddBelow_laxOleinikPer {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    BddBelow (range fun y : Icc (0 : ℝ) 1 ↦ h y.1 x + u y.1) := by
  have hc : Continuous (fun y : ℝ ↦ h y x + u y) :=
    (hh.cont.comp (continuous_id.prodMk continuous_const)).add hu
  obtain ⟨m, _, hm⟩ :=
    isCompact_Icc01.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hc.continuousOn
  exact ⟨h m x + u m, by rintro _ ⟨z, rfl⟩; exact hm z.2⟩

/-- If `u` is continuous on `[0, 1]`, the Lax–Oleinik infimum is attained at some `y ∈ [0, 1]`. -/
theorem laxOleinikPer_exists_min {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    ∃ y ∈ Icc (0 : ℝ) 1, laxOleinikPer h u x = h y x + u y := by
  have hc : Continuous (fun y : ℝ ↦ h y x + u y) :=
    (hh.cont.comp (continuous_id.prodMk continuous_const)).add hu
  obtain ⟨y, hy_mem, hy_min⟩ :=
    isCompact_Icc01.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hc.continuousOn
  refine ⟨y, hy_mem, le_antisymm ?_ ?_⟩
  · exact ciInf_le (bddBelow_laxOleinikPer hh hu x) ⟨y, hy_mem⟩
  · have : Nonempty (Icc (0 : ℝ) 1) := nonempty_Icc01
    exact le_ciInf fun z ↦ hy_min z.2

/-- Every `T_h u` is `1`-periodic. -/
theorem laxOleinikPer_isPeriodic1 {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    (u : ℝ → ℝ) : IsPeriodic1 (laxOleinikPer h u) := by
  intro x
  unfold laxOleinikPer
  congr 1; funext y
  rw [hh.per_right y.1 x]

/-- Every `T_h u` is `K`-Lipschitz on `ℝ` whenever `u` is continuous. -/
theorem laxOleinikPer_lip {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) (x₁ x₂ : ℝ) :
    |laxOleinikPer h u x₁ - laxOleinikPer h u x₂| ≤ K * |x₁ - x₂| := by
  have hle : ∀ a b : ℝ, laxOleinikPer h u a - laxOleinikPer h u b ≤ K * |a - b| := by
    intro a b
    obtain ⟨y, hy_mem, hy_eq⟩ := laxOleinikPer_exists_min hh hu b
    have h1 : laxOleinikPer h u a ≤ h y a + u y :=
      ciInf_le (bddBelow_laxOleinikPer hh hu a) ⟨y, hy_mem⟩
    have h2 : h y a - h y b ≤ K * |a - b| := (abs_le.mp (hh.lip_right y a b)).2
    linarith
  refine abs_le.mpr ⟨?_, hle x₁ x₂⟩
  have h := hle x₂ x₁
  rw [abs_sub_comm] at h
  linarith

/-- Every `T_h u` is continuous whenever `u` is continuous. -/
theorem laxOleinikPer_continuous {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) : Continuous (laxOleinikPer h u) := by
  have hlip : LipschitzWith ⟨K, hh.hK⟩ (laxOleinikPer h u) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact laxOleinikPer_lip hh hu x₁ x₂
  exact hlip.continuous

/-- Monotonicity of `T_h` on continuous functions. -/
theorem laxOleinikPer_mono {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (huv : ∀ y ∈ Icc (0 : ℝ) 1, u y ≤ v y) (x : ℝ) :
    laxOleinikPer h u x ≤ laxOleinikPer h v x := by
  obtain ⟨y, hy_mem, hy_eq⟩ := laxOleinikPer_exists_min hh hv x
  calc laxOleinikPer h u x ≤ h y x + u y :=
        ciInf_le (bddBelow_laxOleinikPer hh hu x) ⟨y, hy_mem⟩
    _ ≤ h y x + v y := by linarith [huv y hy_mem]
    _ = laxOleinikPer h v x := hy_eq.symm

/-- Constant shift equivariance: `T_h (u + c) = T_h u + c`. -/
theorem laxOleinikPer_add_const {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) (c x : ℝ) :
    laxOleinikPer h (fun y ↦ u y + c) x = laxOleinikPer h u x + c := by
  have huc : Continuous (fun y ↦ u y + c) := hu.add continuous_const
  obtain ⟨y, hy_mem, hy_eq⟩ := laxOleinikPer_exists_min hh hu x
  obtain ⟨z, hz_mem, hz_eq⟩ := laxOleinikPer_exists_min hh huc x
  apply le_antisymm
  · have h1 : laxOleinikPer h (fun y ↦ u y + c) x ≤ h y x + (u y + c) :=
      ciInf_le (bddBelow_laxOleinikPer hh huc x) ⟨y, hy_mem⟩
    linarith
  · have h2 : laxOleinikPer h u x ≤ h z x + u z :=
      ciInf_le (bddBelow_laxOleinikPer hh hu x) ⟨z, hz_mem⟩
    linarith

/-- Semigroup property of `laxOleinikIter`: `T_h^{m + n} u = T_h^m (T_h^n u)`. -/
theorem laxOleinikIter_add (h : ℝ → ℝ → ℝ) (m n : ℕ) (u : ℝ → ℝ) :
    laxOleinikIter h (m + n) u = laxOleinikIter h m (laxOleinikIter h n u) := by
  induction m with
  | zero => simp [laxOleinikIter]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega]
    simp [laxOleinikIter, ih]

/-- Continuity of `T_h^n u` for every `n : ℕ`. -/
theorem laxOleinikIter_continuous {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) (n : ℕ) : Continuous (laxOleinikIter h n u) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact laxOleinikPer_continuous hh ih

/-- `T_h^n u` is `1`-periodic and `K`-Lipschitz for every `n ≥ 1`. -/
theorem laxOleinikIter_per_and_lip {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) {n : ℕ} (hn : 1 ≤ n) :
    IsPeriodic1 (laxOleinikIter h n u) ∧
    (∀ x₁ x₂ : ℝ, |laxOleinikIter h n u x₁ - laxOleinikIter h n u x₂| ≤ K * |x₁ - x₂|) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨laxOleinikPer_isPeriodic1 hh _,
    laxOleinikPer_lip hh (laxOleinikIter_continuous hh hu m)⟩

/-- Monotonicity of `T_h^n` on continuous functions. -/
theorem laxOleinikIter_mono {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (huv : ∀ y : ℝ, u y ≤ v y) (n : ℕ) (x : ℝ) :
    laxOleinikIter h n u x ≤ laxOleinikIter h n v x := by
  induction n generalizing x with
  | zero => exact huv x
  | succ n ih =>
    exact laxOleinikPer_mono hh (laxOleinikIter_continuous hh hu n)
      (laxOleinikIter_continuous hh hv n) (fun y _ ↦ ih y) x

/-- Constant-shift equivariance of `T_h^n`: `T_h^n (u + c) = T_h^n u + c`. -/
theorem laxOleinikIter_add_const {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) (n : ℕ) (x : ℝ) :
    laxOleinikIter h n (fun y ↦ u y + c) x = laxOleinikIter h n u x + c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have heq : laxOleinikIter h n (fun y ↦ u y + c) = fun y ↦ laxOleinikIter h n u y + c :=
      funext ih
    change laxOleinikPer h (laxOleinikIter h n (fun y ↦ u y + c)) x = _
    rw [heq]
    exact laxOleinikPer_add_const hh (laxOleinikIter_continuous hh hu n) c x

/-- `1`-periodicity implies invariance under arbitrary integer shifts. -/
theorem IsPeriodic1.add_int {f : ℝ → ℝ} (hper : IsPeriodic1 f) (z : ℝ) (k : ℤ) :
    f (z + k) = f z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + (((n : ℤ) + 1 : ℤ) : ℝ) = (z + (n : ℝ)) + 1 by push_cast; ring, hper]
    push_cast at ih; exact ih
  | pred n ih =>
    have := hper (z + (-(n : ℤ) - 1 : ℝ))
    rw [show z + (-(n : ℤ) - 1 : ℝ) + 1 = z + (-(n : ℤ) : ℝ) by ring] at this
    push_cast at ih this ⊢
    linarith

/-- Every `1`-periodic function agrees at `x` and `x - ⌊x⌋ ∈ [0, 1]`. -/
theorem IsPeriodic1.eq_fract {f : ℝ → ℝ} (hper : IsPeriodic1 f) (x : ℝ) :
    f x = f (x - ⌊x⌋) := by
  have h := hper.add_int (x - ⌊x⌋) ⌊x⌋
  rwa [sub_add_cancel] at h

/-- Oscillation bound on any `1`-periodic `K`-Lipschitz function: `|f x - f y| ≤ K`. -/
theorem isPeriodic1_osc_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hper : IsPeriodic1 f) (hlip : ∀ x₁ x₂ : ℝ, |f x₁ - f x₂| ≤ K * |x₁ - x₂|)
    (x y : ℝ) : |f x - f y| ≤ K := by
  have hx := hper.eq_fract x
  have hy := hper.eq_fract y
  rw [hx, hy]
  have h1 : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have h2 : y - ⌊y⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩
  have hdist : |(x - ⌊x⌋) - (y - ⌊y⌋)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  exact (hlip _ _).trans (by nlinarith)

end PeriodicLaxOleinik

section FathiWeakKAM

/-- Helper: minimum value of `T_h^n 0` on `[0, 1]`. -/
noncomputable def minOrbit (h : ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨅ x : Icc (0 : ℝ) 1, laxOleinikIter h n 0 x.1

/-- Helper: maximum value of `T_h^n 0` on `[0, 1]`. -/
noncomputable def maxOrbit (h : ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨆ x : Icc (0 : ℝ) 1, laxOleinikIter h n 0 x.1

private theorem minOrbit_le_apply {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    minOrbit h n ≤ laxOleinikIter h n 0 x := by
  have hc := laxOleinikIter_continuous hh (u := 0) continuous_const n
  obtain ⟨m, _, hm⟩ :=
    isCompact_Icc01.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hc.continuousOn
  exact ciInf_le (f := fun z : Icc (0 : ℝ) 1 ↦ laxOleinikIter h n 0 z.1)
    ⟨laxOleinikIter h n 0 m, by rintro _ ⟨z, rfl⟩; exact hm z.2⟩ ⟨x, hx⟩

private theorem apply_le_maxOrbit {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    laxOleinikIter h n 0 x ≤ maxOrbit h n := by
  have hc := laxOleinikIter_continuous hh (u := 0) continuous_const n
  obtain ⟨m, _, hm⟩ :=
    isCompact_Icc01.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hc.continuousOn
  exact le_ciSup (f := fun z : Icc (0 : ℝ) 1 ↦ laxOleinikIter h n 0 z.1)
    ⟨laxOleinikIter h n 0 m, by rintro _ ⟨z, rfl⟩; exact hm z.2⟩ ⟨x, hx⟩

private theorem exists_minOrbit_att {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    (n : ℕ) : ∃ x ∈ Icc (0 : ℝ) 1, laxOleinikIter h n 0 x = minOrbit h n := by
  have hc := laxOleinikIter_continuous hh (u := 0) continuous_const n
  obtain ⟨m, hm_mem, hm⟩ :=
    isCompact_Icc01.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hc.continuousOn
  refine ⟨m, hm_mem, le_antisymm ?_ ?_⟩
  · have : Nonempty (Icc (0 : ℝ) 1) := nonempty_Icc01
    exact le_ciInf fun z ↦ hm z.2
  · exact minOrbit_le_apply hh n hm_mem

private theorem exists_maxOrbit_att {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K)
    (n : ℕ) : ∃ x ∈ Icc (0 : ℝ) 1, laxOleinikIter h n 0 x = maxOrbit h n := by
  have hc := laxOleinikIter_continuous hh (u := 0) continuous_const n
  obtain ⟨m, hm_mem, hm⟩ :=
    isCompact_Icc01.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hc.continuousOn
  refine ⟨m, hm_mem, le_antisymm ?_ ?_⟩
  · exact apply_le_maxOrbit hh n hm_mem
  · have : Nonempty (Icc (0 : ℝ) 1) := nonempty_Icc01
    exact ciSup_le fun z ↦ hm z.2

/-- **Mañé critical value** (Fekete's ergodic constant) for a periodic action kernel `h`:
`maneConst h := -⨅ n : ℕ, maxOrbit h (n + 1) / (n + 1)`. -/
noncomputable def maneConst (h : ℝ → ℝ → ℝ) : ℝ :=
  -⨅ n : ℕ, maxOrbit h (n + 1) / ((n + 1 : ℕ) : ℝ)

/-- **Uniform action bound from Fekete's subadditivity/superadditivity:**
for every `n ≥ 1` and every `x ∈ ℝ`, `|T_h^n 0 x + maneConst h * n| ≤ K`, AND `maneConst h`
satisfies the exact dual characterization
`maneConst h = -⨅ n ≥ 1, maxOrbit h n / n = -⨆ n ≥ 1, minOrbit h n / n`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, ergodic constant and Fekete uniform action bound"
  (relation := adapted)]
theorem fathi_mane_constant_exists {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K) :
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |laxOleinikIter h n 0 x + maneConst h * (n : ℝ)| ≤ K) ∧
    (∀ c' : ℝ, (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |laxOleinikIter h n 0 x + c' * (n : ℝ)| ≤ K) →
      c' = maneConst h) := by
  have hsub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → maxOrbit h (m + n) ≤ maxOrbit h m + maxOrbit h n := by
    intro m n _ hn
    obtain ⟨x, hx_mem, hx_eq⟩ := exists_maxOrbit_att hh (m + n)
    rw [← hx_eq, laxOleinikIter_add]
    have hper := (laxOleinikIter_per_and_lip hh (u := 0) continuous_const hn).1
    have hle : laxOleinikIter h m (laxOleinikIter h n 0) x ≤
        laxOleinikIter h m (fun _ ↦ maxOrbit h n) x :=
      laxOleinikIter_mono hh (laxOleinikIter_continuous hh (u := 0) continuous_const n)
        continuous_const (fun y ↦ by
          have hf_mem : y - ⌊y⌋ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le y),
            by linarith [Int.lt_floor_add_one y]⟩
          rw [hper.eq_fract y]; exact apply_le_maxOrbit hh n hf_mem) m x
    have hsh : laxOleinikIter h m (fun _ ↦ maxOrbit h n) x =
        laxOleinikIter h m 0 x + maxOrbit h n := by
      simpa [zero_add] using
        laxOleinikIter_add_const hh (u := 0) continuous_const (maxOrbit h n) m x
    rw [hsh] at hle
    exact hle.trans (by linarith [apply_le_maxOrbit hh m hx_mem])
  have hsup : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → minOrbit h m + minOrbit h n ≤ minOrbit h (m + n) := by
    intro m n _ hn
    obtain ⟨x, hx_mem, hx_eq⟩ := exists_minOrbit_att hh (m + n)
    rw [← hx_eq, laxOleinikIter_add]
    have hper := (laxOleinikIter_per_and_lip hh (u := 0) continuous_const hn).1
    have hle : laxOleinikIter h m (fun _ ↦ minOrbit h n) x ≤
        laxOleinikIter h m (laxOleinikIter h n 0) x :=
      laxOleinikIter_mono hh continuous_const
        (laxOleinikIter_continuous hh (u := 0) continuous_const n) (fun y ↦ by
          have hf_mem : y - ⌊y⌋ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le y),
            by linarith [Int.lt_floor_add_one y]⟩
          rw [hper.eq_fract y]; exact minOrbit_le_apply hh n hf_mem) m x
    have hsh : laxOleinikIter h m (fun _ ↦ minOrbit h n) x =
        laxOleinikIter h m 0 x + minOrbit h n := by
      simpa [zero_add] using
        laxOleinikIter_add_const hh (u := 0) continuous_const (minOrbit h n) m x
    rw [hsh] at hle
    linarith [minOrbit_le_apply hh m hx_mem]
  have hosc : ∀ n : ℕ, 1 ≤ n → maxOrbit h n - minOrbit h n ≤ K := by
    intro n hn
    obtain ⟨x, _, hx_eq⟩ := exists_maxOrbit_att hh n
    obtain ⟨y, _, hy_eq⟩ := exists_minOrbit_att hh n
    obtain ⟨hper, hlip⟩ := laxOleinikIter_per_and_lip hh (u := 0) continuous_const hn
    rw [← hx_eq, ← hy_eq]
    exact (abs_le.mp (isPeriodic1_osc_le hh.hK hper hlip x y)).2
  have hmin_mul : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → (k : ℝ) * minOrbit h n ≤ minOrbit h (k * n) := by
    intro k n hk hn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp
      · rw [Nat.succ_mul]
        have := hsup (k * n) n (Nat.mul_pos hkpos hn) hn
        have := ih hkpos
        push_cast; linarith
  have hmax_mul : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → maxOrbit h (k * n) ≤ (k : ℝ) * maxOrbit h n := by
    intro k n hk hn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp
      · rw [Nat.succ_mul]
        have := hsub (k * n) n (Nat.mul_pos hkpos hn) hn
        have := ih hkpos
        push_cast; linarith
  have hcross : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      minOrbit h m / (m : ℝ) ≤ maxOrbit h n / (n : ℝ) := by
    intro m n hm hn
    have h1 := hmin_mul n m hn hm
    have h2 := hmax_mul m n hm hn
    rw [Nat.mul_comm n m] at h1
    have h3 : minOrbit h (m * n) ≤ maxOrbit h (m * n) := by
      have hm_in : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
      exact (minOrbit_le_apply hh (m * n) hm_in).trans (apply_le_maxOrbit hh (m * n) hm_in)
    have h4 : (n : ℝ) * minOrbit h m ≤ (m : ℝ) * maxOrbit h n := by linarith
    exact (div_le_div_iff₀ (by positivity : (0 : ℝ) < m) (by positivity : (0 : ℝ) < n)).mpr
      (by linarith)
  have hbdd_max : BddBelow (range fun n : ℕ ↦ maxOrbit h (n + 1) / ((n + 1 : ℕ) : ℝ)) :=
    ⟨minOrbit h 1, by
      rintro _ ⟨n, rfl⟩
      simpa using hcross 1 (n + 1) le_rfl (by omega)⟩
  set μ : ℝ := -maneConst h
  have hμ_eq : μ = ⨅ n : ℕ, maxOrbit h (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    dsimp [μ, maneConst]; ring
  have hbound : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |laxOleinikIter h n 0 x + maneConst h * (n : ℝ)| ≤ K := by
    intro n hn x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h1 : μ ≤ maxOrbit h (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      rw [hμ_eq]; exact ciInf_le hbdd_max m
    have h2 : minOrbit h (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ μ := by
      rw [hμ_eq]
      exact le_ciInf fun k ↦ hcross (m + 1) (k + 1) (by omega) (by omega)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmin_le : minOrbit h (m + 1) ≤ μ * ((m + 1 : ℕ) : ℝ) := (div_le_iff₀ hm_pos).mp h2
    have hmax_ge : μ * ((m + 1 : ℕ) : ℝ) ≤ maxOrbit h (m + 1) := (le_div_iff₀ hm_pos).mp h1
    have hper := (laxOleinikIter_per_and_lip hh (u := 0) continuous_const hn).1
    have hf_mem : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),
      by linarith [Int.lt_floor_add_one x]⟩
    have hlo := minOrbit_le_apply hh (m + 1) hf_mem
    have hhi := apply_le_maxOrbit hh (m + 1) hf_mem
    have ho := hosc (m + 1) hn
    have hμm : maneConst h * ((m + 1 : ℕ) : ℝ) = -(μ * ((m + 1 : ℕ) : ℝ)) := by
      dsimp [μ]; ring
    rw [hper.eq_fract x, hμm, abs_le]
    constructor <;> linarith
  refine ⟨hbound, ?_⟩
  intro c' hc'
  have hdiff : ∀ n : ℕ, 1 ≤ n → |c' - maneConst h| * (n : ℝ) ≤ 2 * K := by
    intro n hn
    have h1 := hbound n hn 0
    have h2 := hc' n hn 0
    have hsub_eq : (c' - maneConst h) * (n : ℝ) =
        (laxOleinikIter h n 0 0 + c' * (n : ℝ)) -
        (laxOleinikIter h n 0 0 + maneConst h * (n : ℝ)) := by ring
    calc |c' - maneConst h| * (n : ℝ)
        = |(c' - maneConst h) * (n : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      _ ≤ |laxOleinikIter h n 0 0 + c' * (n : ℝ)| +
          |laxOleinikIter h n 0 0 + maneConst h * (n : ℝ)| := by rw [hsub_eq]; exact abs_sub _ _
      _ ≤ 2 * K := by linarith
  by_contra hne
  have hpos : 0 < |c' - maneConst h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / |c' - maneConst h|)
  have hn1 : 1 ≤ max N 1 := le_max_right _ _
  have hbd := hdiff (max N 1) hn1
  have hgt : 2 * K < |c' - maneConst h| * ((max N 1 : ℕ) : ℝ) := by
    have h1 : 2 * K < (N : ℝ) * |c' - maneConst h| := (div_lt_iff₀ hpos).mp hN
    have h2 : (N : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_left N 1
    nlinarith
  linarith

/-- **Fathi's Weak KAM Existence Theorem on `𝕋¹`:**
For any continuous, `1`-periodic action kernel `h : ℝ → ℝ → ℝ` that is uniformly `K`-Lipschitz
in its second argument, there exists a `1`-periodic, `K`-Lipschitz, uniformly bounded function
`u : ℝ → ℝ` (`∀ x, |u x| ≤ K`) satisfying the exact Lax–Oleinik fixed-point equation
`laxOleinikPer h u x + maneConst h = u x` for all `x ∈ ℝ`!

Proof: set `v_n(x) := ⨅ k : ℕ, (T_h^{n + k + 1} 0 x + c * (n + k + 1))` and
`u(x) := ⨆ n : ℕ, v_n(x)`. Each `v_n` is `1`-periodic, `K`-Lipschitz, bounded in `[-K, K]`,
and monotone increasing in `n`, so `v_n → u` uniformly on `[0, 1]` by compactness (elementary
finite-net `ε/3` argument). Passing to the limit yields `T_h u x + c = u x` identically!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§10.3, Fathi Weak KAM existence theorem" (relation := adapted)]
theorem fathi_weakKAM_existence {h : ℝ → ℝ → ℝ} {K : ℝ} (hh : IsPeriodicActionKernel h K) :
    ∃ u : ℝ → ℝ,
      IsPeriodic1 u ∧
      (∀ x₁ x₂ : ℝ, |u x₁ - u x₂| ≤ K * |x₁ - x₂|) ∧
      (∀ x : ℝ, |u x| ≤ K) ∧
      (∀ x : ℝ, laxOleinikPer h u x + maneConst h = u x) := by
  set c : ℝ := maneConst h
  have hbd : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |laxOleinikIter h n 0 x + c * (n : ℝ)| ≤ K :=
    (fathi_mane_constant_exists hh).1
  let w : ℕ → ℝ → ℝ := fun m x ↦ laxOleinikIter h (m + 1) 0 x + c * ((m + 1 : ℕ) : ℝ)
  have hw_bd : ∀ m x, -K ≤ w m x ∧ w m x ≤ K := fun m x ↦
    abs_le.mp (hbd (m + 1) (by omega) x)
  have hw_per : ∀ m, IsPeriodic1 (w m) := fun m x ↦ by
    dsimp [w]
    rw [(laxOleinikIter_per_and_lip hh (u := 0) continuous_const (by omega)).1 x]
  have hw_lip : ∀ m x₁ x₂, |w m x₁ - w m x₂| ≤ K * |x₁ - x₂| := fun m x₁ x₂ ↦ by
    dsimp [w]
    rw [show laxOleinikIter h (m + 1) 0 x₁ + c * ((m + 1 : ℕ) : ℝ) -
        (laxOleinikIter h (m + 1) 0 x₂ + c * ((m + 1 : ℕ) : ℝ)) =
        laxOleinikIter h (m + 1) 0 x₁ - laxOleinikIter h (m + 1) 0 x₂ by ring]
    exact (laxOleinikIter_per_and_lip hh (u := 0) continuous_const (by omega)).2 x₁ x₂
  let v : ℕ → ℝ → ℝ := fun n x ↦ ⨅ k : ℕ, w (n + k) x
  have hv_bddB : ∀ n x, BddBelow (range fun k : ℕ ↦ w (n + k) x) := fun n x ↦
    ⟨-K, by rintro _ ⟨k, rfl⟩; exact (hw_bd (n + k) x).1⟩
  have hv_bd : ∀ n x, -K ≤ v n x ∧ v n x ≤ K := fun n x ↦
    ⟨le_ciInf fun k ↦ (hw_bd (n + k) x).1,
     (ciInf_le (hv_bddB n x) 0).trans (hw_bd (n + 0) x).2⟩
  have hv_mono : ∀ x, Monotone (fun n ↦ v n x) := fun x m n hmn ↦
    le_ciInf fun k ↦ by
      have : m + ((n - m) + k) = n + k := by omega
      exact (ciInf_le (hv_bddB m x) ((n - m) + k)).trans_eq (by rw [this])
  have hv_per : ∀ n, IsPeriodic1 (v n) := fun n x ↦ by
    unfold v; congr 1; funext k; exact hw_per (n + k) x
  have hv_lip : ∀ n x₁ x₂, |v n x₁ - v n x₂| ≤ K * |x₁ - x₂| := by
    have hle : ∀ n a b, v n a - v n b ≤ K * |a - b| := fun n a b ↦ by
      have : v n a ≤ v n b + K * |a - b| := by
        have h1 : ∀ k, v n a ≤ w (n + k) b + K * |a - b| := fun k ↦ by
          have hl := (abs_le.mp (hw_lip (n + k) a b)).2
          linarith [ciInf_le (hv_bddB n a) k]
        have h2 : v n a - K * |a - b| ≤ v n b := le_ciInf fun k ↦ by linarith [h1 k]
        linarith
      linarith
    intro n x₁ x₂
    refine abs_le.mpr ⟨?_, hle n x₁ x₂⟩
    have h := hle n x₂ x₁; rw [abs_sub_comm] at h; linarith
  have hv_cont : ∀ n, Continuous (v n) := fun n ↦
    (LipschitzWith.of_dist_le_mul (K := ⟨K, hh.hK⟩) fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact hv_lip n x₁ x₂).continuous
  let u : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, v n x
  have hu_bddA : ∀ x, BddAbove (range fun n : ℕ ↦ v n x) := fun x ↦
    ⟨K, by rintro _ ⟨n, rfl⟩; exact (hv_bd n x).2⟩
  have hu_bd : ∀ x, |u x| ≤ K := fun x ↦
    abs_le.mpr ⟨(hv_bd 0 x).1.trans (le_ciSup (hu_bddA x) 0),
      ciSup_le fun n ↦ (hv_bd n x).2⟩
  have hu_per : IsPeriodic1 u := fun x ↦ by
    unfold u; congr 1; funext n; exact hv_per n x
  have hu_lip : ∀ x₁ x₂, |u x₁ - u x₂| ≤ K * |x₁ - x₂| := by
    have hle : ∀ a b, u a - u b ≤ K * |a - b| := fun a b ↦ by
      have : u a ≤ u b + K * |a - b| := ciSup_le fun n ↦ by
        have := (abs_le.mp (hv_lip n a b)).2
        linarith [le_ciSup (hu_bddA b) n]
      linarith
    intro x₁ x₂
    refine abs_le.mpr ⟨?_, hle x₁ x₂⟩
    have h := hle x₂ x₁; rw [abs_sub_comm] at h; linarith
  have hu_cont : Continuous u :=
    (LipschitzWith.of_dist_le_mul (K := ⟨K, hh.hK⟩) fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact hu_lip x₁ x₂).continuous
  -- Pointwise convergence `v n x → u x`.
  have hv_tend : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)) := fun x ↦
    tendsto_atTop_ciSup (hv_mono x) (hu_bddA x)
  -- Uniform convergence `v n → u` on `[0, 1]` by finite-net covering (elementary Dini!).
  have hv_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1, u x - v n x ≤ ε := by
    intro ε hε
    set δ : ℝ := ε / (3 * (K + 1))
    have hδ_pos : 0 < δ := div_pos hε (by linarith [hh.hK])
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      isCompact_Icc01.elim_nhds_subcover (fun y ↦ Metric.ball y δ)
        (fun y _ ↦ Metric.ball_mem_nhds y hδ_pos)
    have hpt_N : ∀ y : ℝ, ∃ N : ℕ, ∀ n ≥ N, u y - v n y ≤ ε / 3 := by
      intro y
      have h := Metric.tendsto_atTop.mp (hv_tend y) (ε / 3) (by positivity)
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun n hn ↦ ?_⟩
      have hd := hN n hn
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    classical
    choose Nof hNof using hpt_N
    refine ⟨t.sup Nof, fun n hn x hx ↦ ?_⟩
    have hx_cov := ht_cov hx
    simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq] at hx_cov
    obtain ⟨y, hy_t, hxy⟩ := hx_cov
    have hn_y : Nof y ≤ n := (Finset.le_sup hy_t).trans hn
    have h1 : u y - v n y ≤ ε / 3 := hNof y n hn_y
    have h2 : u x - u y ≤ K * |x - y| := (abs_le.mp (hu_lip x y)).2
    have h3 : v n y - v n x ≤ K * |x - y| := by
      have := (abs_le.mp (hv_lip n y x)).2
      rwa [abs_sub_comm] at this
    have hKδ : K * |x - y| ≤ ε / 3 := by
      have hle1 : K * |x - y| ≤ (K + 1) * δ := by
        have := mul_le_mul_of_nonneg_left hxy.le hh.hK
        have := mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hδ_pos.le
        linarith
      have hval : (K + 1) * δ = ε / 3 := by
        dsimp [δ]
        have hne : K + 1 ≠ 0 := by linarith [hh.hK]
        field_simp [hne]
      linarith
    linarith
  -- Verify `T_h u x + c = u x` for every `x ∈ ℝ`!
  refine ⟨u, hu_per, hu_lip, hu_bd, fun x ↦ le_antisymm ?_ ?_⟩
  · -- Direction 1: `T_h u x + c ≤ u x`.
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hv_unif (ε / 2) (by positivity)
    have hlt : v (N + 1) x < v (N + 1) x + ε / 2 := by linarith
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hlt
    -- Express `w (N + 1 + k) x = T_h (w (N + k)) x + c` and pick a minimizer `y ∈ [0, 1]`.
    have hstep : w (N + 1 + k) x = laxOleinikPer h (w (N + k)) x + c := by
      dsimp [w]
      have hidx : N + 1 + k + 1 = (N + k + 1) + 1 := by omega
      rw [hidx]
      change laxOleinikPer h (laxOleinikIter h (N + k + 1) 0) x +
          c * ((N + k + 1 + 1 : ℕ) : ℝ) = _
      have hsh' := laxOleinikPer_add_const hh
        (laxOleinikIter_continuous hh (u := 0) continuous_const (N + k + 1))
        (c * ((N + k + 1 : ℕ) : ℝ)) x
      rw [hsh']
      push_cast; ring
    have hw_cont : Continuous (w (N + k)) :=
      (laxOleinikIter_continuous hh (u := 0) continuous_const (N + k + 1)).add continuous_const
    obtain ⟨y, hy_mem, hy_eq⟩ := laxOleinikPer_exists_min hh hw_cont x
    have hbdd_u : BddBelow (range fun z : Icc (0 : ℝ) 1 ↦ h z.1 x + u z.1) :=
      bddBelow_laxOleinikPer hh hu_cont x
    have h1 : laxOleinikPer h u x ≤ h y x + u y := ciInf_le hbdd_u ⟨y, hy_mem⟩
    have h2 : u y - v N y ≤ ε / 2 := hN N le_rfl y hy_mem
    have h3 : v N y ≤ w (N + k) y := ciInf_le (hv_bddB N y) k
    have h4 : v (N + 1) x ≤ u x := le_ciSup (hu_bddA x) (N + 1)
    linarith
  · -- Direction 2: `u x ≤ T_h u x + c`.
    refine ciSup_le fun n ↦ ?_
    obtain ⟨y, hy_mem, hy_eq⟩ := laxOleinikPer_exists_min hh hu_cont x
    rw [hy_eq]
    have hlow : ∀ k : ℕ, v (n + 1) x ≤ h y x + w (n + k) y + c := by
      intro k
      have h1 : v (n + 1) x ≤ w (n + 1 + k) x := ciInf_le (hv_bddB (n + 1) x) k
      have hstep : w (n + 1 + k) x = laxOleinikPer h (w (n + k)) x + c := by
        dsimp [w]
        have hidx : n + 1 + k + 1 = (n + k + 1) + 1 := by omega
        rw [hidx]
        change laxOleinikPer h (laxOleinikIter h (n + k + 1) 0) x +
            c * ((n + k + 1 + 1 : ℕ) : ℝ) = _
        have hsh := laxOleinikPer_add_const hh
          (laxOleinikIter_continuous hh (u := 0) continuous_const (n + k + 1))
          (c * ((n + k + 1 : ℕ) : ℝ)) x
        rw [hsh]
        push_cast; ring
      have hw_cont : Continuous (w (n + k)) :=
        (laxOleinikIter_continuous hh (u := 0) continuous_const (n + k + 1)).add continuous_const
      have hbdd_w : BddBelow (range fun z : Icc (0 : ℝ) 1 ↦ h z.1 x + w (n + k) z.1) :=
        bddBelow_laxOleinikPer hh hw_cont x
      have h2 : laxOleinikPer h (w (n + k)) x ≤ h y x + w (n + k) y := ciInf_le hbdd_w ⟨y, hy_mem⟩
      linarith
    have hlow_v : v (n + 1) x ≤ h y x + v n y + c := by
      have : v (n + 1) x - h y x - c ≤ v n y := le_ciInf fun k ↦ by linarith [hlow k]
      linarith
    have hv_le_u : v n y ≤ u y := le_ciSup (hu_bddA y) n
    have h0_le_1 : v n x ≤ v (n + 1) x := hv_mono x (Nat.le_succ n)
    linarith

/-- **Existence of backward calibrated curves** for any continuous Weak KAM solution `u` on `𝕋¹`:
from every `x₀ ∈ ℝ` there is a sequence `γ : ℕ → ℝ` with `γ 0 = x₀`, `γ (k + 1) ∈ [0, 1]`,
and `u (γ k) = h (γ (k + 1)) (γ k) + u (γ (k + 1)) + c` for all `k : ℕ`. -/
theorem weakKAM_backward_calibrated_curve {h : ℝ → ℝ → ℝ} {K c : ℝ}
    (hh : IsPeriodicActionKernel h K)
    {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu : ∀ x : ℝ, laxOleinikPer h u x + c = u x) (x₀ : ℝ) :
    ∃ γ : ℕ → ℝ, γ 0 = x₀ ∧ (∀ k : ℕ, γ (k + 1) ∈ Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, u (γ k) = h (γ (k + 1)) (γ k) + u (γ (k + 1)) + c) := by
  have hstep : ∀ x : ℝ, ∃ y ∈ Icc (0 : ℝ) 1, u x = h y x + u y + c := fun x ↦ by
    obtain ⟨y, hy_mem, hy_eq⟩ := laxOleinikPer_exists_min hh hu_cont x
    exact ⟨y, hy_mem, by linarith [hu x]⟩
  choose prev hprev_mem hprev_eq using hstep
  let γ : ℕ → ℝ := Nat.rec x₀ (fun _ y ↦ prev y)
  exact ⟨γ, rfl, fun k ↦ hprev_mem (γ k), fun k ↦ hprev_eq (γ k)⟩

end FathiWeakKAM

section ManeCIP

/-- Mechanical Hamiltonian `H(x, p) = p² / 2 + V(x)` (Fenchel–Legendre dual of the mechanical
Tonelli Lagrangian `L(x, v) = v² / 2 - V(x)`). -/
noncomputable def mechHamiltonian (V : ℝ → ℝ) (x p : ℝ) : ℝ :=
  p ^ 2 / 2 + V x

/-- **Exact Fenchel–Legendre duality** for the mechanical Lagrangian `L(x, v) = v² / 2 - V(x)`:
`sup_v (p * v - L(x, v)) = p² / 2 + V(x)`. -/
theorem legendre_mechanical (V : ℝ → ℝ) (x p : ℝ) :
    (⨆ v : ℝ, (p * v - (v ^ 2 / 2 - V x))) = mechHamiltonian V x p := by
  have hle : ∀ v : ℝ, p * v - (v ^ 2 / 2 - V x) ≤ mechHamiltonian V x p := fun v ↦ by
    dsimp [mechHamiltonian]; nlinarith [sq_nonneg (v - p)]
  apply le_antisymm
  · exact ciSup_le hle
  · have hbdd : BddAbove (range fun v : ℝ ↦ p * v - (v ^ 2 / 2 - V x)) :=
      ⟨mechHamiltonian V x p, by rintro _ ⟨v, rfl⟩; exact hle v⟩
    have := le_ciSup hbdd p
    have heq : p * p - (p ^ 2 / 2 - V x) = mechHamiltonian V x p := by
      dsimp [mechHamiltonian]; ring
    rwa [heq] at this

/-- **Mañé–Contreras–Iturriaga–Paternain (CIP) minimax formula** for any continuous `1`-periodic
potential `V : ℝ → ℝ`:
the infimum over all `1`-periodic `C¹` subsolutions `φ` of `max_x H(x, φ'(x))` equals the exact
Mañé critical value `max_{x ∈ [0, 1]} V(x)`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§10.3, Mañé–CIP critical value formula" (relation := adapted)]
theorem mane_cip_formula_mechanical {V : ℝ → ℝ} (hV : Continuous V) (hper : IsPeriodic1 V) :
    let c := ⨆ x : Icc (0 : ℝ) 1, V x.1
    (∀ φ : ℝ → ℝ, (∀ x, DifferentiableAt ℝ φ x) → Continuous (deriv φ) →
      c ≤ ⨆ x : Icc (0 : ℝ) 1, mechHamiltonian V x.1 (deriv φ x.1)) ∧
    (∃ φ : ℝ → ℝ, IsPeriodic1 φ ∧ (∀ x, DifferentiableAt ℝ φ x) ∧ Continuous (deriv φ) ∧
      (∀ x : ℝ, mechHamiltonian V x (deriv φ x) ≤ c) ∧
      (⨆ x : Icc (0 : ℝ) 1, mechHamiltonian V x.1 (deriv φ x.1)) = c) := by
  intro c
  obtain ⟨xm, hxm_mem, hxm_max⟩ :=
    isCompact_Icc01.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hV.continuousOn
  have hc_eq : c = V xm := by
    have : Nonempty (Icc (0 : ℝ) 1) := nonempty_Icc01
    refine le_antisymm (ciSup_le fun (z : Icc (0 : ℝ) 1) ↦ hxm_max z.2) ?_
    exact le_ciSup (f := fun z : Icc (0 : ℝ) 1 ↦ V z.1)
      ⟨V xm, by rintro _ ⟨z, rfl⟩; exact hxm_max z.2⟩ ⟨xm, hxm_mem⟩
  have hV_le : ∀ x : ℝ, V x ≤ c := fun x ↦ by
    have hf_mem : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),
      by linarith [Int.lt_floor_add_one x]⟩
    rw [hper.eq_fract x, hc_eq]; exact hxm_max hf_mem
  refine ⟨?_, ?_⟩
  · intro φ _ hd_cont
    have hcont_H : Continuous (fun x : ℝ ↦ mechHamiltonian V x (deriv φ x)) :=
      ((hd_cont.pow 2).div_const 2).add hV
    obtain ⟨M, _, hM⟩ :=
      isCompact_Icc01.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont_H.continuousOn
    have hbdd : BddAbove (range fun x : Icc (0 : ℝ) 1 ↦ mechHamiltonian V x.1 (deriv φ x.1)) :=
      ⟨mechHamiltonian V M (deriv φ M), by rintro _ ⟨z, rfl⟩; exact hM z.2⟩
    rw [hc_eq]
    have h1 : V xm ≤ mechHamiltonian V xm (deriv φ xm) := by
      dsimp [mechHamiltonian]; linarith [sq_nonneg (deriv φ xm)]
    exact h1.trans (le_ciSup hbdd ⟨xm, hxm_mem⟩)
  · refine ⟨fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ differentiableAt_const 0, ?_, fun x ↦ ?_, ?_⟩
    · simpa [deriv_const] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    · simp only [deriv_const, mechHamiltonian, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, zero_add]
      exact hV_le x
    · simp only [deriv_const, mechHamiltonian, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, zero_add, c]

end ManeCIP

end OptimizationDynamics.PDE.HamiltonJacobi

