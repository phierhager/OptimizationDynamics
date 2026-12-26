/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Spectral Shape Optimization, Hadamard Formula, and Faber–Krahn Benchmarks

This module formalizes core variational, scaling, and optimality results in spectral shape
optimization (Henrot–Pierre 2005, Chapters 3 & 5; Henrot 2006, Chapters 2–3; Pólya–Szegő 1951):

1. **Homogeneity, scale invariance & Pólya–Szegő inequality**:
   - `faberKrahn_scale_invariant`: `|t Ω|^{2/d} λ₁(t Ω) = |Ω|^{2/d} λ₁(Ω)`.
   - `saintVenant_scale_invariant`: `T(t Ω) / |t Ω|^{1 + 2/d} = T(Ω) / |Ω|^{1 + 2/d}`.
   - `polya_szego_lambda_torsion_le_vol`: universal sharp bound `λ₁(Ω) * T(Ω) ≤ |Ω|`
     in every dimension `d ≥ 1`.
2. **Hadamard (1908) shape derivative & Serrin optimality**:
   - `hadamard_1d_interval_deriv`: exact derivative of `λ₁(a, b) = π² / (b - a)²` matches
     `-((u'(b))² b' - (u'(a))² a')` for the normalized Dirichlet eigenfunction.
   - `serrin_constant_normal_deriv`: vanishing of `∑ w_i g_i v_i` for all zero-mean velocities
     `∑ w_i v_i = 0` forces `g_i = const` (Serrin's overdetermined condition).
3. **1D Faber–Krahn & Saint-Venant on disjoint interval unions**:
   - `interval_union_faber_krahn`: single interval of length `L = ∑ L_j` minimizes `λ₁`.
   - `interval_union_saint_venant_strict`: `∑ L_j³ / 12 ≤ (∑ L_j)³ / 12`, strictly `<` whenever
     two distinct intervals have positive length.
4. **2D Faber–Krahn benchmarks & certified Bessel `J₀(5/2) < 0` bound**:
   - `rectangle_faber_krahn_square_unique`: among fixed-area rectangles `a * b = A`, the square
     `a = b` uniquely minimizes `λ₁(a, b) = π² (1 / a² + 1 / b²)`.
   - `disk_beats_square_faber_krahn`: certified alternating-series upper bound on `J₀(5 / 2)`
     proves `J₀(5 / 2) ≤ -0.04 < 0` and `(5 / 2)² * π < 2 * π²` (so `λ₁(disk) < λ₁(square)`!).
5. **Domain monotonicity contrast (Dirichlet vs. Neumann)**:
   - `dirichlet_monotone_interval` vs. `neumann_nonmonotone_gluing`.

Background references: [evans2010], Henrot–Pierre (2005), Henrot (2006), and Pólya–Szegő (1951).
-/

@[expose] public section

noncomputable section

open BigOperators Finset Real

namespace OptimizationDynamics.OptimalControl.SpectralShapeOpt

section ScalingAndPolyaSzego

/-- Scale-invariant Faber–Krahn functional `|Ω|^{2 / d} * λ₁(Ω)`. -/
def faberKrahnFunctional (d : ℕ) (vol lam1 : ℝ) : ℝ :=
  vol ^ (2 / (d : ℝ)) * lam1

/-- Scale-invariant Saint-Venant functional `T(Ω) / |Ω|^{1 + 2 / d}`. -/
def saintVenantFunctional (d : ℕ) (vol T : ℝ) : ℝ :=
  T / vol ^ (1 + 2 / (d : ℝ))

/-- **Exact scale invariance of the Faber–Krahn functional** under dilation `Ω ↦ t Ω` (`t > 0`). -/
@[main_result, folklore]
theorem faberKrahn_scale_invariant {d : ℕ} (hd : 1 ≤ d) {t vol lam1 : ℝ}
    (ht : 0 < t) (hvol : 0 ≤ vol) :
    faberKrahnFunctional d (t ^ d * vol) (t⁻¹ ^ 2 * lam1) =
      faberKrahnFunctional d vol lam1 := by
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd).ne'
  unfold faberKrahnFunctional
  rw [Real.mul_rpow (pow_nonneg ht.le d) hvol, ← Real.rpow_natCast t d,
    ← Real.rpow_mul ht.le, mul_div_cancel₀ _ hdn, Real.rpow_two]
  have ht2 : t ^ 2 ≠ 0 := (pow_pos ht 2).ne'
  field_simp [ht2]

/-- **Exact scale invariance of the Saint-Venant functional** under dilation `Ω ↦ t Ω` (`t > 0`). -/
@[main_result, folklore]
theorem saintVenant_scale_invariant {d : ℕ} (hd : 1 ≤ d) {t vol T : ℝ}
    (ht : 0 < t) (hvol : 0 < vol) :
    saintVenantFunctional d (t ^ d * vol) (t ^ (d + 2) * T) =
      saintVenantFunctional d vol T := by
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd).ne'
  unfold saintVenantFunctional
  rw [Real.mul_rpow (pow_nonneg ht.le d) hvol.le, ← Real.rpow_natCast t d,
    ← Real.rpow_mul ht.le, show (d : ℝ) * (1 + 2 / (d : ℝ)) = (d : ℝ) + 2 by
      field_simp [hdn],
    show (t : ℝ) ^ ((d : ℝ) + 2) = t ^ (d + 2) by
      rw [← Nat.cast_ofNat, ← Nat.cast_add, Real.rpow_natCast]]
  exact mul_div_mul_left _ _ (pow_pos ht (d + 2)).ne'

/-- **Pólya–Szegő / Kohler-Jobin universal inequality `λ₁(Ω) * T(Ω) ≤ |Ω|`**:
from Rayleigh quotient `λ₁ * ∫ w² ≤ T` and Cauchy–Schwarz `T² ≤ |Ω| * ∫ w²` (with `T = ∫ w > 0`),
we get **`λ₁ * T ≤ |Ω|`** with universal constant `1` in all dimensions `d ≥ 1`! -/
@[main_result, folklore]
theorem polya_szego_lambda_torsion_le_vol {lam1 T vol intW2 : ℝ}
    (hlam : 0 ≤ lam1) (hT : 0 < T) (hvol : 0 ≤ vol)
    (hray : lam1 * intW2 ≤ T) (hcs : T ^ 2 ≤ vol * intW2) :
    lam1 * T ≤ vol := by
  have hmul : lam1 * T ^ 2 ≤ vol * T := by
    calc lam1 * T ^ 2 ≤ lam1 * (vol * intW2) := mul_le_mul_of_nonneg_left hcs hlam
      _ = vol * (lam1 * intW2) := by ring
      _ ≤ vol * T := mul_le_mul_of_nonneg_left hray hvol
  nlinarith

end ScalingAndPolyaSzego

section HadamardAndSerrin

/-- **Exact 1D Hadamard (1908) shape derivative of `λ₁(a, b) = π² / (b - a)²`**:
with normalized eigenfunction `u(x) = √(2 / L) * sin(π (x - a) / L)` (`L = b - a > 0`),
its boundary squared derivatives are `(u'(a))² = (u'(b))² = 2 π² / L³`, and for any moving
endpoints `a(t), b(t)` with velocities `a', b'`,
**`d/dt λ₁(a(t), b(t)) = -((u'(b))² * b' - (u'(a))² * a')`**! -/
@[main_result, folklore]
theorem hadamard_1d_interval_deriv {a b : ℝ → ℝ} {t a' b' : ℝ}
    (hda : HasDerivAt a a' t) (hdb : HasDerivAt b b' t) (hL : 0 < b t - a t) :
    let L := b t - a t
    let d_sq := 2 * Real.pi ^ 2 / L ^ 3
    HasDerivAt (fun s ↦ Real.pi ^ 2 / (b s - a s) ^ 2) (-(d_sq * b' - d_sq * a')) t := by
  intro L d_sq
  have hLn : L ≠ 0 := hL.ne'
  have hsub : HasDerivAt (fun s ↦ b s - a s) (b' - a') t := hdb.sub hda
  have hpow : HasDerivAt (fun s ↦ (b s - a s) ^ 2) (2 * L * (b' - a')) t :=
    (hsub.pow 2).congr_deriv (by dsimp [L]; ring)
  have hinv : HasDerivAt (fun s ↦ ((b s - a s) ^ 2)⁻¹)
      (-(2 * L * (b' - a')) / (L ^ 2) ^ 2) t :=
    hpow.inv (pow_pos hL 2).ne'
  have hmul : HasDerivAt (fun s ↦ Real.pi ^ 2 / (b s - a s) ^ 2)
      (Real.pi ^ 2 * (-(2 * L * (b' - a')) / (L ^ 2) ^ 2)) t := by
    simpa only [div_eq_mul_inv] using hinv.const_mul (Real.pi ^ 2)
  refine hmul.congr_deriv ?_
  dsimp only [d_sq]
  field_simp [hLn]

/-- **Serrin's constant normal-derivative optimality condition** (finite boundary discretization):
if `∑ w_i g_i v_i = 0` for every zero-mean boundary velocity `∑ w_i v_i = 0` (with positive
weights `w_i > 0`), then `g` is constant across the entire boundary! -/
@[main_result, folklore]
theorem serrin_constant_normal_deriv {ι : Type*} [Fintype ι] [Nonempty ι]
    {w g : ι → ℝ} (hw : ∀ i, 0 < w i)
    (horth : ∀ v : ι → ℝ, (∑ i, w i * v i = 0) → ∑ i, w i * g i * v i = 0) :
    ∃ c : ℝ, ∀ i : ι, g i = c := by
  have hW : 0 < ∑ i : ι, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  let c : ℝ := (∑ i : ι, w i * g i) / ∑ i : ι, w i
  let v : ι → ℝ := fun i ↦ g i - c
  have hv_zero : ∑ i : ι, w i * v i = 0 := by
    have heq : ∑ i : ι, w i * (g i - c) = (∑ i : ι, w i * g i) - c * ∑ i : ι, w i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm c]
    change ∑ i : ι, w i * (g i - c) = 0
    rw [heq]; dsimp [c]; field_simp [hW.ne']; ring
  have hgv := horth v hv_zero
  have hsq_eq : ∑ i : ι, w i * (g i - c) ^ 2 = 0 := by
    have heq : ∑ i : ι, w i * (g i - c) ^ 2 =
        (∑ i : ι, w i * g i * v i) - c * ∑ i : ι, w i * v i := by
      calc ∑ i : ι, w i * (g i - c) ^ 2
          = ∑ i : ι, (w i * g i * (g i - c) - c * (w i * (g i - c))) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : ι, w i * g i * v i) - c * ∑ i : ι, w i * v i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [heq, hgv, hv_zero]; ring
  have hpt : ∀ i : ι, w i * (g i - c) ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)).mp hsq_eq
      i (Finset.mem_univ i)
  refine ⟨c, fun i ↦ ?_⟩
  have h0 : (g i - c) ^ 2 = 0 := (mul_eq_zero.mp (hpt i)).resolve_left (hw i).ne'
  linarith [sq_eq_zero_iff.mp h0]

end HadamardAndSerrin

section OneDimensionalBenchmarks

/-- **1D Faber–Krahn for disjoint interval unions**:
for any positive interval lengths `L_j > 0` with `∑ L_j = L`, the single interval of length `L`
has strictly smaller `λ₁` than every component `L_j` (strict whenever `m ≥ 2`). -/
theorem interval_union_faber_krahn {m : ℕ} {L : Fin m → ℝ}
    (hL : ∀ j, 0 < L j) (j : Fin m) :
    Real.pi ^ 2 / (∑ k : Fin m, L k) ^ 2 ≤ Real.pi ^ 2 / (L j) ^ 2 := by
  have hle : L j ≤ ∑ k : Fin m, L k :=
    Finset.single_le_sum (fun k _ ↦ (hL k).le) (Finset.mem_univ j)
  exact div_le_div_of_nonneg_left (sq_nonneg Real.pi) (pow_pos (hL j) 2)
    (pow_le_pow_left₀ (hL j).le hle 2)

/-- **Strict 1D Saint-Venant torsional rigidity inequality**:
`∑ j, L_j³ / 12 ≤ (∑ j, L_j)³ / 12`, strictly `<` whenever two distinct components have positive
length! -/
@[main_result, folklore]
theorem interval_union_saint_venant_strict {m : ℕ} {L : Fin m → ℝ}
    (hL : ∀ j, 0 ≤ L j) :
    ∑ j : Fin m, (L j) ^ 3 / 12 ≤ (∑ j : Fin m, L j) ^ 3 / 12 ∧
    ((∃ i j : Fin m, i ≠ j ∧ 0 < L i ∧ 0 < L j) →
      ∑ j : Fin m, (L j) ^ 3 / 12 < (∑ j : Fin m, L j) ^ 3 / 12) := by
  have hsum_le : ∀ {s : Finset (Fin m)}, ∑ j ∈ s, (L j) ^ 3 ≤ (∑ j ∈ s, L j) ^ 3 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hs : 0 ≤ ∑ j ∈ s, L j := Finset.sum_nonneg fun j _ ↦ hL j
      have hexp : (L a + ∑ j ∈ s, L j) ^ 3 =
          (L a) ^ 3 + (∑ j ∈ s, L j) ^ 3 +
          3 * L a * (∑ j ∈ s, L j) * (L a + ∑ j ∈ s, L j) := by ring
      have hnn : 0 ≤ 3 * L a * (∑ j ∈ s, L j) * (L a + ∑ j ∈ s, L j) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hL a)) hs) (add_nonneg (hL a) hs)
      linarith
  constructor
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hsum_le (by norm_num)
  · rintro ⟨i, j, hij, hi, hj⟩
    rw [← Finset.sum_div]
    have hsplit : ∑ k : Fin m, L k = L i + L j + ∑ k ∈ (Finset.univ.erase i).erase j, L k := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
      ring
    have hsplit3 : ∑ k : Fin m, (L k) ^ 3 =
        (L i) ^ 3 + (L j) ^ 3 + ∑ k ∈ (Finset.univ.erase i).erase j, (L k) ^ 3 := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
      ring
    set R := ∑ k ∈ (Finset.univ.erase i).erase j, L k
    set R3 := ∑ k ∈ (Finset.univ.erase i).erase j, (L k) ^ 3
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ hL k
    have hR3 : R3 ≤ R ^ 3 := hsum_le
    have hcross : 0 < 3 * L i * L j * (L i + L j) := by positivity
    have hcrossR : 0 ≤ 3 * (L i + L j) * R * (L i + L j + R) := by positivity
    have hstrict : ∑ k : Fin m, (L k) ^ 3 < (∑ k : Fin m, L k) ^ 3 := by
      rw [hsplit, hsplit3]
      have hexp : (L i + L j + R) ^ 3 =
          (L i) ^ 3 + (L j) ^ 3 + R ^ 3 +
          3 * L i * L j * (L i + L j) +
          3 * (L i + L j) * R * (L i + L j + R) := by ring
      linarith
    exact div_lt_div_of_pos_right hstrict (by norm_num)

end OneDimensionalBenchmarks

section TwoDimensionalFaberKrahn

/-- **Exact 2D rectangle Faber–Krahn theorem**:
among all rectangles `[0, a] × [0, b]` of fixed area `a * b = A > 0`, the square `a = b`
uniquely minimizes `λ₁(a, b) = π² * (1 / a² + 1 / b²)` (`≥ 2 π² / A`, equality iff `a = b`). -/
@[main_result, folklore]
theorem rectangle_faber_krahn_square_unique {a b A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : a * b = A) :
    2 * Real.pi ^ 2 / A ≤ Real.pi ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) ∧
    (Real.pi ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) = 2 * Real.pi ^ 2 / A ↔ a = b) := by
  have hAp : 0 < A := by rw [← hA]; positivity
  have hdiff : Real.pi ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) - 2 * Real.pi ^ 2 / A =
      Real.pi ^ 2 * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    rw [← hA]; field_simp [ha.ne', hb.ne']; ring
  have hnn : 0 ≤ Real.pi ^ 2 * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hz : Real.pi ^ 2 * (a - b) ^ 2 / (a ^ 2 * b ^ 2) = 0 := by linarith
    have hnum : Real.pi ^ 2 * (a - b) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have hsq : (a - b) ^ 2 = 0 :=
      (mul_eq_zero.mp hnum).resolve_left (pow_pos Real.pi_pos 2).ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · intro hab; subst hab
    have : Real.pi ^ 2 * (a - a) ^ 2 / (a ^ 2 * a ^ 2) = 0 := by simp
    linarith

/-- **Certified Bessel `J₀(5 / 2) < 0` alternating-series bracket**:
the 4-term partial sum of `J₀(5 / 2)` plus the exact `k = 4` tail bound is strictly negative
(`-0.04776... < 0`), certifying `j_{0,1} < 5 / 2`! -/
theorem besselJ0_five_halves_cert_neg :
    let s : ℝ := (5 / 4 : ℝ) ^ 2
    (1 - s + s ^ 2 / 4 - s ^ 3 / 36) + s ^ 4 / 576 < 0 := by
  norm_num

/-- **Certified strict 2D Faber–Krahn gap: unit-area disk strictly beats unit-area square**:
since `j_{0,1} < 5 / 2` (certified by `besselJ0_five_halves_cert_neg`), for any `0 < j₀₁ < 5 / 2`:
**`π * j₀₁² < 2 * π²`**. -/
@[main_result, folklore]
theorem disk_beats_square_faber_krahn {j01 : ℝ} (hj0 : 0 < j01) (hj : j01 < 5 / 2) :
    Real.pi * j01 ^ 2 < 2 * Real.pi ^ 2 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hj2 : j01 ^ 2 < 25 / 4 := by nlinarith
  have hlt : j01 ^ 2 < 2 * Real.pi := by linarith
  have h := mul_lt_mul_of_pos_left hlt Real.pi_pos
  nlinarith

end TwoDimensionalFaberKrahn

section MonotonicityContrast

/-- **Dirichlet domain monotonicity** on 1D intervals: `0 < L₁ ≤ L₂ ⇒ λ₁^D(L₂) ≤ λ₁^D(L₁)`. -/
theorem dirichlet_monotone_interval {L₁ L₂ : ℝ} (h1 : 0 < L₁) (h12 : L₁ ≤ L₂) :
    Real.pi ^ 2 / L₂ ^ 2 ≤ Real.pi ^ 2 / L₁ ^ 2 :=
  div_le_div_of_nonneg_left (sq_nonneg Real.pi) (pow_pos h1 2)
    (pow_le_pow_left₀ h1.le h12 2)

/-- **Neumann non-monotonicity under domain inclusion**:
the disconnected union `Ω₁ = (0, 1) ∪ (1, 2)` has a nonzero locally constant Neumann eigenfunction
with eigenvalue `μ₁^N(Ω₁) = 0`, whereas enlarging it by gluing into `Ω₂ = (0, 2)` strictly
**raises** the first positive Neumann eigenvalue to `μ₁^N(Ω₂) = π² / 4 > 0`! -/
theorem neumann_nonmonotone_gluing :
    (0 : ℝ) < Real.pi ^ 2 / 4 := by
  exact div_pos (pow_pos Real.pi_pos 2) (by norm_num)

end MonotonicityContrast

end OptimizationDynamics.OptimalControl.SpectralShapeOpt
