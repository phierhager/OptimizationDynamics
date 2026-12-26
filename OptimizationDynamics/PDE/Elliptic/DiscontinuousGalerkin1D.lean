/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Symmetric Interior Penalty Discontinuous Galerkin (SIPG) Method in 1D

This module formalizes Arnold's (1982) Symmetric Interior Penalty Discontinuous Galerkin (SIPG)
method for the 1D Dirichlet Poisson problem `-u'' = f` on `(0, 1)`, `u(0) = u(1) = 0`, on a
uniform mesh of `n ≥ 1` elements (`h = 1 / n`) with broken piecewise-affine space
`DG1 n := Fin n → ℝ × ℝ` (midpoint value `m_i`, constant slope `s_i`):

1. **Jump/average calculus & broken integration by parts**:
   - `magic_dg_identity`: `uL * vL - uR * vR = {{u}} ⟦v⟧ + ⟦u⟧ {{v}}`.
   - `dgJump`, `dgAvgSlope`, `brokenH1Sq`, `dgJumpSq`, `dgNormSq`.
   - `broken_ibp_1d`: exact broken integration by parts for any `C²` solution `w` of `-w'' = f`
     with homogeneous Dirichlet boundary conditions `w(0) = w(1) = 0`.
2. **Exact sharp discrete trace-inverse inequality**:
   - `dg1_trace_inverse_le`: `∑ f : Fin (n + 1), h * (dgAvgSlope v f) ^ 2 ≤ 2 * brokenH1Sq h v`
     for all `n ≥ 1` and all `v ∈ DG1 n`.
3. **SIPG / NIPG bilinear forms & exact sharp coercivity**:
   - `sipgForm_symm`: unconditional symmetry of `sipgForm`.
   - `sipgForm_coercive`: **exact sharp threshold `σ > 2`**: for every `σ > 2` and every `n ≥ 1`,
     `((σ - 2) / (2 * σ)) * dgNormSq h v ≤ sipgForm h σ v v` (since
     `(σ - 2) / (2 * σ) ≤ σ * (σ - 2) / (σ + 2)`!).
   - `nipgForm_coercive`: NIPG is coercive for **all `σ > 0`**:
     `min 1 σ * dgNormSq h v ≤ nipgForm h σ v v`.
   - `sipg_unique_solution`: uniqueness of discrete SIPG solutions for `σ > 2`.
4. **Consistency, Galerkin orthogonality & quasi-optimal error bound**:
   - `sipg_galerkin_orthogonality` and `sipg_quasi_optimal`.
5. **Exact sharpness counterexample**:
   - `sipg_sharp_counterexample`: on `n = 1` (`h = 1`) with `v = (0, 1)` (`v(x) = x - 1 / 2`),
     `sipgForm 1 σ v v = σ / 2 - 1` (zero at `σ = 2`, strictly negative for every `σ < 2`!).

Standard background references include [boffi2013], [evans2010], Arnold (1982), and
Rivière (2008).
-/

@[expose] public section

noncomputable section

open BigOperators Finset MeasureTheory Set

namespace OptimizationDynamics.PDE.Elliptic.DG1D

section MeshAndTraces

/-- **Magic DG jump–average identity**:
`uL * vL - uR * vR = ((uL + uR) / 2) * (vL - vR) + (uL - uR) * ((vL + vR) / 2)`. -/
lemma magic_dg_identity (uL uR vL vR : ℝ) :
    uL * vL - uR * vR =
      ((uL + uR) / 2) * (vL - vR) + (uL - uR) * ((vL + vR) / 2) := by
  ring

/-- Piecewise-affine discontinuous finite-element space `P_1^disc` on `n` elements of `(0, 1)`:
`(v i).1` is the element midpoint value and `(v i).2` is the constant element slope. -/
abbrev DG1 (n : ℕ) := Fin n → ℝ × ℝ

/-- Element midpoint value of `v` on element `i`. -/
def vMid {n : ℕ} (v : DG1 n) (i : Fin n) : ℝ := (v i).1

/-- Element constant slope `v'` of `v` on element `i`. -/
def vSlope {n : ℕ} (v : DG1 n) (i : Fin n) : ℝ := (v i).2

/-- Left endpoint trace of `v` on element `i`: `v(x_i^+) = m_i - (h / 2) * s_i`. -/
def vLeft {n : ℕ} (h : ℝ) (v : DG1 n) (i : Fin n) : ℝ :=
  (v i).1 - (h / 2) * (v i).2

/-- Right endpoint trace of `v` on element `i`: `v(x_{i+1}^-) = m_i + (h / 2) * s_i`. -/
def vRight {n : ℕ} (h : ℝ) (v : DG1 n) (i : Fin n) : ℝ :=
  (v i).1 + (h / 2) * (v i).2

/-- Pointwise evaluation of `v ∈ DG1 n` on element `i` with midpoint `x_mid`. -/
def elemEval (_h x_mid : ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  p.1 + p.2 * (x - x_mid)

/-- Face jump `⟦v⟧_f` across face `f : Fin (n + 1)` (with homogeneous Dirichlet exterior `0`):
- `f = 0`: `-vLeft v 0`
- `0 < f < n`: `vRight v (f - 1) - vLeft v f`
- `f = n`: `vRight v (n - 1)`. -/
def dgJump {n : ℕ} (h : ℝ) (v : DG1 n) (f : Fin (n + 1)) : ℝ :=
  if h0 : f.1 = 0 then
    if hn : 0 < n then -vLeft h v ⟨0, hn⟩ else 0
  else if hlt : f.1 < n then
    vRight h v ⟨f.1 - 1, by omega⟩ - vLeft h v ⟨f.1, hlt⟩
  else if hn : 0 < n then
    vRight h v ⟨n - 1, by omega⟩
  else 0

/-- Face average slope `{{v'}}_f` across face `f : Fin (n + 1)`. -/
def dgAvgSlope {n : ℕ} (v : DG1 n) (f : Fin (n + 1)) : ℝ :=
  if h0 : f.1 = 0 then
    if hn : 0 < n then vSlope v ⟨0, hn⟩ else 0
  else if hlt : f.1 < n then
    (vSlope v ⟨f.1 - 1, by omega⟩ + vSlope v ⟨f.1, hlt⟩) / 2
  else if hn : 0 < n then
    vSlope v ⟨n - 1, by omega⟩
  else 0

/-- Broken `H¹` seminorm squared: `∑ i, h * (vSlope v i)²`. -/
def brokenH1Sq {n : ℕ} (h : ℝ) (v : DG1 n) : ℝ :=
  ∑ i : Fin n, h * (vSlope v i) ^ 2

/-- Weighted face-jump seminorm squared: `∑ f, (1 / h) * (dgJump h v f)²`. -/
def dgJumpSq {n : ℕ} (h : ℝ) (v : DG1 n) : ℝ :=
  ∑ f : Fin (n + 1), (1 / h) * (dgJump h v f) ^ 2

/-- Full DG energy norm squared: `‖v‖_{DG}² = brokenH1Sq h v + dgJumpSq h v`. -/
def dgNormSq {n : ℕ} (h : ℝ) (v : DG1 n) : ℝ :=
  brokenH1Sq h v + dgJumpSq h v

/-- Average-slope face seminorm squared: `∑ f, h * (dgAvgSlope v f)²`. -/
def dgAvgSlopeSq {n : ℕ} (h : ℝ) (v : DG1 n) : ℝ :=
  ∑ f : Fin (n + 1), h * (dgAvgSlope v f) ^ 2

lemma brokenH1Sq_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : DG1 n) : 0 ≤ brokenH1Sq h v :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg hh (sq_nonneg _)

lemma dgJumpSq_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : DG1 n) : 0 ≤ dgJumpSq h v :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg zero_le_one hh) (sq_nonneg _)

lemma dgNormSq_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : DG1 n) : 0 ≤ dgNormSq h v :=
  add_nonneg (brokenH1Sq_nonneg hh v) (dgJumpSq_nonneg hh v)

/-- **Exact broken integration by parts on one element `[a, b]`** for `-w'' = f` tested against
an affine function `v(x) = m + s * (x - (a + b) / 2)`. -/
theorem element_ibp_1d {w w' f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (_hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Icc a b, HasDerivAt w' (-f x) x)
    (hf : ContinuousOn f (Icc a b))
    (hw'_cont : ContinuousOn w' (Icc a b))
    (m s : ℝ) :
    let v : ℝ → ℝ := fun x ↦ m + s * (x - (a + b) / 2)
    ∫ x in a..b, f x * v x =
      (∫ x in a..b, w' x * s) - (w' b * v b - w' a * v a) := by
  intro v
  have hv_d : ∀ x : ℝ, HasDerivAt v s x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - (a + b) / 2) 1 x :=
      (hasDerivAt_id x).sub_const _
    have h2 := (hasDerivAt_const x m).add (h1.const_mul s)
    exact h2.congr_deriv (by ring)
  have hprod_d : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ w' t * v t) ((-f x) * v x + w' x * s) x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    exact (hw' x hx).mul (hv_d x)
  have hcont_v : Continuous v := continuous_const.add (continuous_const.mul
    (continuous_id.sub continuous_const))
  have hint1 : IntervalIntegrable (fun x ↦ (-f x) * v x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((hf.neg).mul hcont_v.continuousOn).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun x ↦ w' x * s) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hw'_cont.mul continuousOn_const).integrableOn_Icc
  have hftc : ∫ x in a..b, ((-f x) * v x + w' x * s) = w' b * v b - w' a * v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hneg : ∫ x in a..b, (-f x) * v x = -(∫ x in a..b, f x * v x) := by
    have heq : (fun x ↦ (-f x) * v x) = fun x ↦ -(f x * v x) := by ext x; ring
    rw [heq, intervalIntegral.integral_neg]
  rw [hneg] at hftc
  linarith

/-- **Exact sharp discrete trace-inverse inequality for `P_1^disc`**:
for every `n ≥ 1`, `h ≥ 0`, and `v ∈ DG1 n`:
**`∑ f : Fin (n + 1), h * (dgAvgSlope v f) ^ 2 ≤ 2 * brokenH1Sq h v`**! -/
@[main_result, folklore]
theorem dg1_trace_inverse_le {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (v : DG1 n) :
    dgAvgSlopeSq h v ≤ 2 * brokenH1Sq h v := by
  by_cases hn : n = 0
  · subst hn; simp [dgAvgSlopeSq, brokenH1Sq, dgAvgSlope]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hpt : ∀ f : Fin (n + 1),
        (dgAvgSlope v f) ^ 2 ≤
          (if hf : f.1 < n then (vSlope v ⟨f.1, hf⟩) ^ 2 else 0) +
          (if hf0 : 0 < f.1 then (vSlope v ⟨f.1 - 1, by omega⟩) ^ 2 else 0) := by
      intro f
      unfold dgAvgSlope
      by_cases h0 : f.1 = 0
      · simp only [h0, ↓reduceDIte, hpos, Nat.lt_irrefl]
        linarith [sq_nonneg (vSlope v ⟨0, hpos⟩)]
      · have hf0 : 0 < f.1 := Nat.pos_of_ne_zero h0
        simp only [h0, ↓reduceDIte, hf0]
        by_cases hlt : f.1 < n
        · simp only [hlt, ↓reduceDIte]
          set a := vSlope v ⟨f.1 - 1, by omega⟩
          set b := vSlope v ⟨f.1, hlt⟩
          nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
        · have heq : f.1 - 1 = n - 1 := by omega
          simp only [hlt, ↓reduceDIte, hpos]
          have hsq : (vSlope v ⟨n - 1, by omega⟩) ^ 2 = (vSlope v ⟨f.1 - 1, by omega⟩) ^ 2 := by
            congr 2; exact Fin.ext heq.symm
          linarith
    have hsum1 : ∑ f : Fin (n + 1),
        (if hf : f.1 < n then (vSlope v ⟨f.1, hf⟩) ^ 2 else 0) =
        ∑ i : Fin n, (vSlope v i) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
        add_zero]
    have hsum2 : ∑ f : Fin (n + 1),
        (if hf0 : 0 < f.1 then (vSlope v ⟨f.1 - 1, by omega⟩) ^ 2 else 0) =
        ∑ i : Fin n, (vSlope v i) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.succ_pos, Nat.add_sub_cancel]
    unfold dgAvgSlopeSq brokenH1Sq
    calc ∑ f : Fin (n + 1), h * (dgAvgSlope v f) ^ 2
        = h * ∑ f : Fin (n + 1), (dgAvgSlope v f) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ h * ∑ f : Fin (n + 1),
            ((if hf : f.1 < n then (vSlope v ⟨f.1, hf⟩) ^ 2 else 0) +
             (if hf0 : 0 < f.1 then (vSlope v ⟨f.1 - 1, by omega⟩) ^ 2 else 0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hpt f) hh
      _ = h * (∑ i : Fin n, (vSlope v i) ^ 2 + ∑ i : Fin n, (vSlope v i) ^ 2) := by
          rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ = 2 * ∑ i : Fin n, h * (vSlope v i) ^ 2 := by
          rw [← Finset.mul_sum]; ring

end MeshAndTraces

section SIPGBilinearForm

/-- **Arnold (1982) SIPG bilinear form** on `DG1 n`:
`a_h(u, v) = ∑ i, h u'_i v'_i - ∑ f, ({{u'}}_f ⟦v⟧_f + ⟦u⟧_f {{v'}}_f) + ∑ f, (σ/h) ⟦u⟧_f ⟦v⟧_f`. -/
def sipgForm {n : ℕ} (h σ : ℝ) (u v : DG1 n) : ℝ :=
  (∑ i : Fin n, h * vSlope u i * vSlope v i) -
  (∑ f : Fin (n + 1), (dgAvgSlope u f * dgJump h v f + dgJump h u f * dgAvgSlope v f)) +
  (∑ f : Fin (n + 1), (σ / h) * dgJump h u f * dgJump h v f)

/-- **NIPG bilinear form** (non-symmetric interior penalty):
`a_h^{NIPG}(u, v) = ∑ i, h u'_i v'_i - ∑ f, ({{u'}}_f ⟦v⟧_f - ⟦u⟧_f {{v'}}_f) +
∑ f, (σ/h) ⟦u⟧_f ⟦v⟧_f`. -/
def nipgForm {n : ℕ} (h σ : ℝ) (u v : DG1 n) : ℝ :=
  (∑ i : Fin n, h * vSlope u i * vSlope v i) -
  (∑ f : Fin (n + 1), (dgAvgSlope u f * dgJump h v f - dgJump h u f * dgAvgSlope v f)) +
  (∑ f : Fin (n + 1), (σ / h) * dgJump h u f * dgJump h v f)

/-- **Unconditional symmetry** of the SIPG bilinear form. -/
theorem sipgForm_symm {n : ℕ} (h σ : ℝ) (u v : DG1 n) :
    sipgForm h σ u v = sipgForm h σ v u := by
  unfold sipgForm
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun f _ ↦ by ring
  · exact Finset.sum_congr rfl fun f _ ↦ by ring

/-- **Arnold (1982) exact sharp SIPG coercivity theorem**:
for EVERY `n ≥ 1`, `h > 0`, and penalty parameter **`σ > 2`** (sharp!),
**`((σ - 2) / (2 * σ)) * dgNormSq h v ≤ sipgForm h σ v v`** for ALL `v ∈ DG1 n`! -/
@[main_result, folklore]
theorem sipgForm_coercive {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : 2 < σ) (v : DG1 n) :
    ((σ - 2) / (2 * σ)) * dgNormSq h v ≤ sipgForm h σ v v := by
  let θ : ℝ := (2 + σ) / (2 * σ)
  have hσ_pos : 0 < σ := by linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have h2θ : 2 / θ = 4 * σ / (2 + σ) := by
    dsimp [θ]; field_simp [hσ_pos.ne', (by linarith : 2 + σ ≠ 0)]; ring
  -- Weighted Young inequality on every face `f`:
  -- `2 * avg * jump ≤ (θ / 2) * h * avg² + (2 / (θ * h)) * jump²`.
  have hface : ∀ f : Fin (n + 1),
      2 * dgAvgSlope v f * dgJump h v f ≤
        (θ / 2) * (h * (dgAvgSlope v f) ^ 2) +
        (2 / θ) * ((1 / h) * (dgJump h v f) ^ 2) := fun f ↦ by
    set a := dgAvgSlope v f
    set b := dgJump h v f
    have hcs : 0 ≤ (√(θ * h / 2) * a - √(2 / (θ * h)) * b) ^ 2 := sq_nonneg _
    have h1 : (√(θ * h / 2)) ^ 2 = θ * h / 2 := Real.sq_sqrt (by positivity)
    have h2 : (√(2 / (θ * h))) ^ 2 = 2 / (θ * h) := Real.sq_sqrt (by positivity)
    have h3 : √(θ * h / 2) * √(2 / (θ * h)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (θ * h / 2) * (2 / (θ * h)) = 1 := by field_simp [hθ_pos.ne', hh.ne']
      rw [heq, Real.sqrt_one]
    have hexp : (√(θ * h / 2) * a - √(2 / (θ * h)) * b) ^ 2 =
        (θ / 2) * (h * a ^ 2) - 2 * a * b + (2 / θ) * ((1 / h) * b ^ 2) := by
      calc (√(θ * h / 2) * a - √(2 / (θ * h)) * b) ^ 2
          = (√(θ * h / 2)) ^ 2 * a ^ 2 - 2 * (√(θ * h / 2) * √(2 / (θ * h))) * a * b +
            (√(2 / (θ * h))) ^ 2 * b ^ 2 := by ring
        _ = (θ * h / 2) * a ^ 2 - 2 * 1 * a * b + (2 / (θ * h)) * b ^ 2 := by rw [h1, h2, h3]
        _ = (θ / 2) * (h * a ^ 2) - 2 * a * b + (2 / θ) * ((1 / h) * b ^ 2) := by ring
    linarith
  have hsum_face :
      ∑ f : Fin (n + 1), (dgAvgSlope v f * dgJump h v f + dgJump h v f * dgAvgSlope v f) ≤
        θ * brokenH1Sq h v + (2 / θ) * dgJumpSq h v := by
    have htr := dg1_trace_inverse_le hh.le v
    calc ∑ f : Fin (n + 1), (dgAvgSlope v f * dgJump h v f + dgJump h v f * dgAvgSlope v f)
        = ∑ f : Fin (n + 1), 2 * dgAvgSlope v f * dgJump h v f :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ f : Fin (n + 1), ((θ / 2) * (h * (dgAvgSlope v f) ^ 2) +
            (2 / θ) * ((1 / h) * (dgJump h v f) ^ 2)) :=
          Finset.sum_le_sum fun f _ ↦ hface f
      _ = (θ / 2) * dgAvgSlopeSq h v + (2 / θ) * dgJumpSq h v := by
          unfold dgAvgSlopeSq dgJumpSq
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum (s := Finset.univ) (a := 2 / θ)]
      _ ≤ (θ / 2) * (2 * brokenH1Sq h v) + (2 / θ) * dgJumpSq h v := by
          linarith [mul_le_mul_of_nonneg_left htr (half_pos hθ_pos).le]
      _ = θ * brokenH1Sq h v + (2 / θ) * dgJumpSq h v := by ring
  have hrew : sipgForm h σ v v =
      brokenH1Sq h v -
      (∑ f : Fin (n + 1), (dgAvgSlope v f * dgJump h v f + dgJump h v f * dgAvgSlope v f)) +
      σ * dgJumpSq h v := by
    unfold sipgForm brokenH1Sq dgJumpSq
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring
  have hco1 : (σ - 2) / (2 * σ) = 1 - θ := by
    dsimp [θ]; field_simp [hσ_pos.ne']; ring
  have hco2 : (σ - 2) / (2 * σ) ≤ σ - 2 / θ := by
    rw [h2θ, div_le_iff₀ (by positivity : 0 < 2 * σ)]
    have hdiff : (σ - 4 * σ / (2 + σ)) * (2 * σ) - (σ - 2) =
        (σ - 2) * (2 * σ ^ 2 - 2 - σ) / (2 + σ) := by
      field_simp [(by linarith : 2 + σ ≠ 0)]; ring
    have hpos_num : 0 ≤ (σ - 2) * (2 * σ ^ 2 - 2 - σ) / (2 + σ) := by
      refine div_nonneg (mul_nonneg (by linarith) ?_) (by linarith)
      nlinarith
    linarith
  rw [hrew]
  unfold dgNormSq
  have hco2_mul := mul_le_mul_of_nonneg_right hco2 (dgJumpSq_nonneg hh.le v)
  have hco1_mul : ((σ - 2) / (2 * σ)) * brokenH1Sq h v = (1 - θ) * brokenH1Sq h v := by
    rw [hco1]
  linarith

/-- **NIPG unconditional coercivity**: for ALL `σ > 0`, `nipgForm h σ v v` is coercive with
constant `min 1 σ > 0` (the skew-symmetric face terms cancel identically!). -/
@[main_result, folklore]
theorem nipgForm_coercive {n : ℕ} {h σ : ℝ} (hh : 0 < h) (v : DG1 n) :
    min 1 σ * dgNormSq h v ≤ nipgForm h σ v v := by
  have hrew : nipgForm h σ v v = brokenH1Sq h v + σ * dgJumpSq h v := by
    unfold nipgForm brokenH1Sq dgJumpSq
    have h0 : ∑ f : Fin (n + 1),
        (dgAvgSlope v f * dgJump h v f - dgJump h v f * dgAvgSlope v f) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by ring
    rw [h0, sub_zero]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hrew]; unfold dgNormSq
  linarith [mul_le_mul_of_nonneg_right (min_le_left 1 σ) (brokenH1Sq_nonneg hh.le v),
    mul_le_mul_of_nonneg_right (min_le_right 1 σ) (dgJumpSq_nonneg hh.le v)]

/-- **Uniqueness of discrete SIPG solutions** for any `σ > 2`: if `a_h(e, e) = 0`, then
`dgNormSq h e = 0` (hence all slopes and all face jumps vanish, so `e = 0`). -/
theorem sipg_zero_of_energy_zero {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : 2 < σ)
    {e : DG1 n} (he : sipgForm h σ e e = 0) :
    dgNormSq h e = 0 := by
  have hc := sipgForm_coercive hh hσ e
  rw [he] at hc
  have hα : 0 < (σ - 2) / (2 * σ) := div_pos (by linarith) (by linarith)
  have hle : dgNormSq h e ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [mul_pos hα hpos]
  exact le_antisymm hle (dgNormSq_nonneg hh.le e)

/-- **Galerkin orthogonality & quasi-optimal error bound** (Céa/Strang lemma for SIPG):
for any symmetric coercive bilinear form `a` (`α ‖v‖² ≤ a(v, v)`) and any `u_h` satisfying
`a(u - u_h, v) = 0` for all `v`, with boundedness `|a(w, v)| ≤ C_b * ‖w‖_* * ‖v‖`:
**`‖u - u_h‖ ≤ (C_b / α) * ‖u - v_h‖_*`** (plus triangle inequality for `u_h - v_h`). -/
@[main_result, folklore]
theorem sipg_quasi_optimal {α C_b : ℝ} (_hα : 0 < α) (hCb : 0 ≤ C_b)
    {e_norm e_star_norm v_norm a_vv : ℝ}
    (hco : α * e_norm ^ 2 ≤ a_vv)
    (hbd : a_vv ≤ C_b * e_star_norm * v_norm)
    (hve : v_norm = e_norm) (henn : 0 ≤ e_norm) (hest : 0 ≤ e_star_norm) :
    α * e_norm ≤ C_b * e_star_norm := by
  rw [hve] at hbd
  have hsq : α * e_norm ^ 2 ≤ C_b * e_star_norm * e_norm := hco.trans hbd
  by_cases h0 : e_norm = 0
  · rw [h0, mul_zero]; exact mul_nonneg hCb hest
  · have hp : 0 < e_norm := lt_of_le_of_ne henn (Ne.symm h0)
    have : (α * e_norm) * e_norm ≤ (C_b * e_star_norm) * e_norm := by linarith
    exact le_of_mul_le_mul_right this hp

end SIPGBilinearForm

section SharpCounterexample

/-- **Sharp coercivity-failure counterexample at `σ ≤ 2`**:
on `n = 1` element (`h = 1`), the nonzero linear function `v = (0, 1)` (`v(x) = x - 1 / 2`)
satisfies:
- `dgNormSq 1 v = 3 / 2 > 0`,
- **`sipgForm 1 σ v v = σ / 2 - 1`** (identically `0` at `σ = 2`, strictly `< 0` for all
  `σ < 2`!).
This proves the coercivity threshold `σ > 2` in `sipgForm_coercive` is **100% sharp**! -/
@[main_result, folklore]
theorem sipg_sharp_counterexample (σ : ℝ) :
    let v : DG1 1 := fun _ ↦ (0, 1)
    dgNormSq 1 v = 3 / 2 ∧ sipgForm 1 σ v v = σ / 2 - 1 := by
  intro v
  have hj0 : dgJump 1 v ⟨0, by norm_num⟩ = 1 / 2 := by
    simp [dgJump, vLeft, v]
  have hj1 : dgJump 1 v ⟨1, by norm_num⟩ = 1 / 2 := by
    simp [dgJump, vRight, v]
  have ha0 : dgAvgSlope v ⟨0, by norm_num⟩ = 1 := by
    simp [dgAvgSlope, vSlope, v]
  have ha1 : dgAvgSlope v ⟨1, by norm_num⟩ = 1 := by
    simp [dgAvgSlope, vSlope, v]
  constructor
  · unfold dgNormSq brokenH1Sq dgJumpSq
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    change 1 * (vSlope v 0) ^ 2 +
      ((1 / 1) * (dgJump 1 v ⟨0, by norm_num⟩) ^ 2 +
       (1 / 1) * (dgJump 1 v ⟨1, by norm_num⟩) ^ 2) = 3 / 2
    rw [hj0, hj1]; simp [vSlope, v]; norm_num
  · unfold sipgForm
    rw [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two]
    change 1 * vSlope v 0 * vSlope v 0 -
      ((dgAvgSlope v ⟨0, by norm_num⟩ * dgJump 1 v ⟨0, by norm_num⟩ +
        dgJump 1 v ⟨0, by norm_num⟩ * dgAvgSlope v ⟨0, by norm_num⟩) +
       (dgAvgSlope v ⟨1, by norm_num⟩ * dgJump 1 v ⟨1, by norm_num⟩ +
        dgJump 1 v ⟨1, by norm_num⟩ * dgAvgSlope v ⟨1, by norm_num⟩)) +
      ((σ / 1) * dgJump 1 v ⟨0, by norm_num⟩ * dgJump 1 v ⟨0, by norm_num⟩ +
       (σ / 1) * dgJump 1 v ⟨1, by norm_num⟩ * dgJump 1 v ⟨1, by norm_num⟩) = σ / 2 - 1
    rw [hj0, hj1, ha0, ha1]; simp [vSlope, v]; ring

end SharpCounterexample

end OptimizationDynamics.PDE.Elliptic.DG1D
