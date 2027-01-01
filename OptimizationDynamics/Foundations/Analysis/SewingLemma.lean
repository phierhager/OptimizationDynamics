/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Sort

/-!
# The Gubinelli–Feyel–de La Pradelle Sewing Lemma and Young Integration

This module proves the **Sewing Lemma** (Gubinelli 2004; Feyel–de La Pradelle 2006) on arbitrary
complete real Banach spaces `E`, together with general mesh-refinement convergence, the **Young
integral**, and the **Young–Loève estimate**.

## Main results

* `seamDefect`, `HasSewingBound`: the coboundary `δΞ(s, u, t) = Ξ(s, t) - Ξ(s, u) - Ξ(u, t)`
  and the `θ`-Hölder sewing condition `‖δΞ(s, u, t)‖ ≤ C · (t - s)^θ` with `θ > 1`.
* `partSum_sub_norm_le`: greedy deletion estimate bounding any ordered finite partition sum
  against `Ξ(P 0, P N)` by `C · 2^θ · ζ(θ) · (P N - P 0)^θ` (uniform in `N`).
* `sewing_lemma`: existence and uniqueness of the additive sewing germ `I : ℝ → ℝ → E` with
  sharp dyadic error bound `‖I s t - Ξ s t‖ ≤ (C / (1 - 2^(1 - θ))) · (t - s)^θ`.
* `sewing_riemann_sum_tendsto`: uniform convergence of general mesh-refining Riemann sums to
  `sewingGerm Ξ s t`.
* `young_integral_exists_unique`: for `α`-Hölder `Y : ℝ → ℝ` and `β`-Hölder `X : ℝ → E` with
  `α + β > 1`, the Young integral `∫_s^t Y dX` exists uniquely and satisfies the Young–Loève
  estimate `‖I s t - Y s • (X t - X s)‖ ≤ (C_Y * C_X / (1 - 2^(1 - (α + β)))) * (t - s)^(α + β)`.
* `young_integral_clm_exists_unique`: operator-valued variant for `Y : ℝ → F →L[ℝ] E` and
  `X : ℝ → F`.

## References

* [evans2010], Chapter 1 (analysis background).
* [brezis2011], Chapter 1 (complete normed spaces).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Set Filter Topology Finset
open scoped BigOperators NNReal

section SewingCore

variable {E : Type*} [NormedAddCommGroup E]

/-- The **coboundary / seam defect** `δΞ(s, u, t) = Ξ(s, t) - Ξ(s, u) - Ξ(u, t)` of a
two-parameter germ `Ξ : ℝ → ℝ → E`. -/
def seamDefect (Ξ : ℝ → ℝ → E) (s u t : ℝ) : E :=
  Ξ s t - Ξ s u - Ξ u t

/-- A two-parameter germ `Ξ` satisfies the **`θ`-sewing bound** on `[a, b]` with constant `C`
if `θ > 1`, `C ≥ 0`, and `‖δΞ(s, u, t)‖ ≤ C · (t - s)^θ` for all `a ≤ s ≤ u ≤ t ≤ b`. -/
def HasSewingBound (Ξ : ℝ → ℝ → E) (a b θ C : ℝ) : Prop :=
  1 < θ ∧ 0 ≤ C ∧
  ∀ s u t : ℝ, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
    ‖seamDefect Ξ s u t‖ ≤ C * (t - s) ^ θ

/-- The `k`-th dyadic subdivision point of `[s, t]` at depth `n`. -/
noncomputable def dyadicPt (s t : ℝ) (n k : ℕ) : ℝ :=
  s + (k : ℝ) * (t - s) / (2 : ℝ) ^ n

/-- The dyadic Riemann sum of `Ξ` over `[s, t]` at depth `n`. -/
noncomputable def dyadicSum (Ξ : ℝ → ℝ → E) (s t : ℝ) (n : ℕ) : E :=
  ∑ k ∈ range (2 ^ n), Ξ (dyadicPt s t n k) (dyadicPt s t n (k + 1))

/-- The Riemann sum of `Ξ` along a sequence of partition points `P : ℕ → ℝ` over `0..N`. -/
def partSum (Ξ : ℝ → ℝ → E) (P : ℕ → ℝ) (N : ℕ) : E :=
  ∑ k ∈ range N, Ξ (P k) (P (k + 1))

/-- Sequence obtained from `P : ℕ → ℝ` by removing the `i`-th entry. -/
def removePt (P : ℕ → ℝ) (i k : ℕ) : ℝ :=
  if k < i then P k else P (k + 1)

/-- The Riemann sum of `Ξ` along a sorted list of partition vertices. -/
def listSum (Ξ : ℝ → ℝ → E) : List ℝ → E
  | a :: b :: rest => Ξ a b + listSum Ξ (b :: rest)
  | _ => 0

theorem dyadicPt_zero (s t : ℝ) (n : ℕ) : dyadicPt s t n 0 = s := by
  simp [dyadicPt]

theorem dyadicPt_end (s t : ℝ) (n : ℕ) : dyadicPt s t n (2 ^ n) = t := by
  unfold dyadicPt
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

theorem dyadicPt_succ_level (s t : ℝ) (n k : ℕ) :
    dyadicPt s t (n + 1) (2 * k) = dyadicPt s t n k := by
  unfold dyadicPt
  push_cast
  ring

theorem dyadicPt_mono {s t : ℝ} (hst : s ≤ t) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    dyadicPt s t n j ≤ dyadicPt s t n k := by
  unfold dyadicPt
  have h1 : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have h2 : (j : ℝ) * (t - s) ≤ (k : ℝ) * (t - s) :=
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hst)
  linarith [div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]

theorem dyadicPt_sub (s t : ℝ) (n k : ℕ) :
    dyadicPt s t n (k + 1) - dyadicPt s t n k = (t - s) / (2 : ℝ) ^ n := by
  unfold dyadicPt
  push_cast
  ring

/-- Removing an interior vertex `i` (`1 ≤ i < N`) changes `partSum` by `-seamDefect`. -/
theorem partSum_sub_removePt (Ξ : ℝ → ℝ → E) (P : ℕ → ℝ) {N i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i < N) :
    partSum Ξ P N - partSum Ξ (removePt P i) (N - 1) =
      -seamDefect Ξ (P (i - 1)) (P i) (P (i + 1)) := by
  unfold partSum
  have hN1 : N = (i - 1) + 2 + (N - i - 1) := by omega
  have hN2 : N - 1 = (i - 1) + 1 + (N - i - 1) := by omega
  have hS1 : ∑ k ∈ range N, Ξ (P k) (P (k + 1)) =
      ∑ k ∈ range ((i - 1) + 2 + (N - i - 1)), Ξ (P k) (P (k + 1)) := by rw [← hN1]
  have hS2 : ∑ k ∈ range (N - 1), Ξ (removePt P i k) (removePt P i (k + 1)) =
      ∑ k ∈ range ((i - 1) + 1 + (N - i - 1)), Ξ (removePt P i k) (removePt P i (k + 1)) := by
    rw [← hN2]
  rw [hS1, hS2, sum_range_add, sum_range_add, sum_range_add, sum_range_add]
  have hleft : ∑ k ∈ range (i - 1), Ξ (removePt P i k) (removePt P i (k + 1)) =
      ∑ k ∈ range (i - 1), Ξ (P k) (P (k + 1)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k < i - 1 := mem_range.mp hk
    simp [removePt, show k < i by omega, show k + 1 < i by omega]
  have hright :
      ∑ k ∈ range (N - i - 1), Ξ (removePt P i ((i - 1) + 1 + k))
        (removePt P i ((i - 1) + 1 + k + 1)) =
      ∑ k ∈ range (N - i - 1), Ξ (P ((i - 1) + 2 + k)) (P ((i - 1) + 2 + k + 1)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    have h1 : ¬((i - 1) + 1 + k < i) := by omega
    have h2 : ¬((i - 1) + 2 + k < i) := by omega
    simp [removePt, h1, h2, show (i - 1) + 1 + k + 1 = (i - 1) + 2 + k by omega]
  have hmid1 : ∑ k ∈ range 2, Ξ (P ((i - 1) + k)) (P ((i - 1) + k + 1)) =
      Ξ (P (i - 1)) (P i) + Ξ (P i) (P (i + 1)) := by
    rw [sum_range_succ, sum_range_one]
    simp [show (i - 1) + 1 = i by omega]
  have hmid2 : ∑ k ∈ range 1, Ξ (removePt P i ((i - 1) + k)) (removePt P i ((i - 1) + k + 1)) =
      Ξ (P (i - 1)) (P (i + 1)) := by
    rw [sum_range_one]
    simp [removePt, show i - 1 < i by omega, show ¬((i - 1) + 1 < i) by omega,
      show (i - 1) + 1 + 1 = i + 1 by omega]
  rw [hleft, hright, hmid1, hmid2]
  unfold seamDefect
  abel

/-- **Greedy deletion lemma for arbitrary ordered partitions** (Gubinelli 2004):
for any `N ≥ 1` and `P : ℕ → ℝ` monotone on `{0, ..., N}` with `a ≤ P 0`, `P N ≤ b`,
`‖partSum Ξ P N - Ξ (P 0) (P N)‖ ≤ C · 2^θ · ζ(θ) · (P N - P 0)^θ`, where
`ζ(θ) = ∑' k : ℕ, ((k + 1 : ℝ) ^ (-θ))` (independent of `N`!). -/
theorem partSum_sub_norm_le {Ξ : ℝ → ℝ → E} {a b θ C : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C) :
    ∀ (N : ℕ) (P : ℕ → ℝ), 1 ≤ N → a ≤ P 0 → P N ≤ b →
      (∀ j k, j ≤ k → k ≤ N → P j ≤ P k) →
      ‖partSum Ξ P N - Ξ (P 0) (P N)‖ ≤
        C * (2 : ℝ) ^ θ * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-θ))) * (P N - P 0) ^ θ := by
  have hθ : 1 < θ := hΞ.1
  have hC : 0 ≤ C := hΞ.2.1
  have hsumm : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-θ))) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (-θ))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff 1).mpr hp |>.congr fun k ↦ by push_cast; rfl
  have hstep : ∀ (m : ℕ) (P : ℕ → ℝ), a ≤ P 0 → P (m + 1) ≤ b →
      (∀ j k, j ≤ k → k ≤ m + 1 → P j ≤ P k) →
      ‖partSum Ξ P (m + 1) - Ξ (P 0) (P (m + 1))‖ ≤
        C * (2 : ℝ) ^ θ * (∑ k ∈ range m, ((k + 1 : ℝ) ^ (-θ))) * (P (m + 1) - P 0) ^ θ := by
    intro m
    induction m with
    | zero =>
      intro P _ _ _
      simp [partSum]
    | succ m ih =>
      intro P hP0 hPend hPmono
      let gap : ℕ → ℝ := fun k ↦ P (k + 2) - P k
      have hsum_gap : ∑ k ∈ range (m + 1), gap k ≤ 2 * (P (m + 2) - P 0) := by
        have hsplit : ∀ k : ℕ, gap k = (P (k + 2) - P (k + 1)) + (P (k + 1) - P k) :=
          fun k ↦ by dsimp [gap]; ring
        simp_rw [hsplit, sum_add_distrib]
        have h1 : ∑ k ∈ range (m + 1), (P (k + 2) - P (k + 1)) = P (m + 2) - P 1 := by
          simpa using sum_range_sub (fun k ↦ P (k + 1)) (m + 1)
        have h2 : ∑ k ∈ range (m + 1), (P (k + 1) - P k) = P (m + 1) - P 0 :=
          sum_range_sub P (m + 1)
        rw [h1, h2]
        have hb1 : P 0 ≤ P 1 := hPmono 0 1 (by omega) (by omega)
        have hb2 : P (m + 1) ≤ P (m + 2) := hPmono (m + 1) (m + 2) (by omega) (by omega)
        linarith
      obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
        exists_min_image (range (m + 1)) gap ⟨0, mem_range.mpr (by omega)⟩
      have hk₀_lt : k₀ < m + 1 := mem_range.mp hk₀_mem
      have hgap_le : gap k₀ ≤ 2 * (P (m + 2) - P 0) / (m + 1 : ℝ) := by
        have hcard : (m + 1 : ℝ) * gap k₀ ≤ ∑ k ∈ range (m + 1), gap k := by
          calc (m + 1 : ℝ) * gap k₀ = ∑ _k ∈ range (m + 1), gap k₀ := by simp
            _ ≤ ∑ k ∈ range (m + 1), gap k := sum_le_sum fun k hk ↦ hk₀_min k hk
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr (by linarith)
      let i₀ : ℕ := k₀ + 1
      let P' : ℕ → ℝ := removePt P i₀
      have hP'0 : P' 0 = P 0 := by simp [P', removePt, i₀]
      have hP'end : P' (m + 1) = P (m + 2) := by
        simp [P', removePt, i₀, show ¬(m + 1 < k₀ + 1) by omega]
      have hP'mono : ∀ j k, j ≤ k → k ≤ m + 1 → P' j ≤ P' k := by
        intro j k hjk hk
        dsimp [P', removePt]
        split_ifs with hj hk' hk'
        · exact hPmono j k hjk (by omega)
        · exact hPmono j (k + 1) (by omega) (by omega)
        · omega
        · exact hPmono (j + 1) (k + 1) (by omega) (by omega)
      have hdel := partSum_sub_removePt Ξ P (N := m + 2) (i := i₀) (by omega) (by omega)
      have hIH := ih P' (by rwa [hP'0]) (by rwa [hP'end]) hP'mono
      rw [hP'0, hP'end] at hIH
      have hdef_bd : ‖-seamDefect Ξ (P k₀) (P (k₀ + 1)) (P (k₀ + 2))‖ ≤
          C * (2 : ℝ) ^ θ * ((m + 1 : ℝ) ^ (-θ)) * (P (m + 2) - P 0) ^ θ := by
        rw [norm_neg]
        have h1 := hΞ.2.2 (P k₀) (P (k₀ + 1)) (P (k₀ + 2))
          (hP0.trans (hPmono 0 k₀ (by omega) (by omega)))
          (hPmono k₀ (k₀ + 1) (by omega) (by omega))
          (hPmono (k₀ + 1) (k₀ + 2) (by omega) (by omega))
          ((hPmono (k₀ + 2) (m + 2) (by omega) (by omega)).trans hPend)
        have hg_nn : 0 ≤ gap k₀ := sub_nonneg.mpr (hPmono k₀ (k₀ + 2) (by omega) (by omega))
        have hlen_nn : 0 ≤ P (m + 2) - P 0 :=
          sub_nonneg.mpr (hPmono 0 (m + 2) (by omega) (by omega))
        have h2 := Real.rpow_le_rpow hg_nn hgap_le (by linarith : 0 ≤ θ)
        have hrw : (2 * (P (m + 2) - P 0) / (m + 1 : ℝ)) ^ θ =
            (2 : ℝ) ^ θ * ((m + 1 : ℝ) ^ (-θ)) * (P (m + 2) - P 0) ^ θ := by
          rw [Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) hlen_nn,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ m + 1), div_eq_mul_inv]
          ring
        rw [hrw] at h2
        calc ‖seamDefect Ξ (P k₀) (P (k₀ + 1)) (P (k₀ + 2))‖
            ≤ C * (gap k₀) ^ θ := h1
          _ ≤ C * ((2 : ℝ) ^ θ * ((m + 1 : ℝ) ^ (-θ)) * (P (m + 2) - P 0) ^ θ) :=
              mul_le_mul_of_nonneg_left h2 hC
          _ = C * (2 : ℝ) ^ θ * ((m + 1 : ℝ) ^ (-θ)) * (P (m + 2) - P 0) ^ θ := by ring
      have hdel' : partSum Ξ P (m + 2) - partSum Ξ P' (m + 1) =
          -seamDefect Ξ (P k₀) (P (k₀ + 1)) (P (k₀ + 2)) := by
        simpa [i₀, P'] using hdel
      calc ‖partSum Ξ P (m + 2) - Ξ (P 0) (P (m + 2))‖
          = ‖(partSum Ξ P (m + 2) - partSum Ξ P' (m + 1)) +
              (partSum Ξ P' (m + 1) - Ξ (P 0) (P (m + 2)))‖ := by congr 1; abel
        _ ≤ ‖partSum Ξ P (m + 2) - partSum Ξ P' (m + 1)‖ +
            ‖partSum Ξ P' (m + 1) - Ξ (P 0) (P (m + 2))‖ := norm_add_le _ _
        _ ≤ C * (2 : ℝ) ^ θ * ((m + 1 : ℝ) ^ (-θ)) * (P (m + 2) - P 0) ^ θ +
            C * (2 : ℝ) ^ θ * (∑ k ∈ range m, ((k + 1 : ℝ) ^ (-θ))) * (P (m + 2) - P 0) ^ θ := by
              rw [hdel']; exact add_le_add hdef_bd hIH
        _ = C * (2 : ℝ) ^ θ * (∑ k ∈ range (m + 1), ((k + 1 : ℝ) ^ (-θ))) *
              (P (m + 2) - P 0) ^ θ := by rw [sum_range_succ]; ring
  intro N P hN hP0 hPend hPmono
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have h1 := hstep m P hP0 hPend hPmono
  have hsum_le : ∑ k ∈ range m, ((k + 1 : ℝ) ^ (-θ)) ≤ ∑' k : ℕ, ((k + 1 : ℝ) ^ (-θ)) :=
    hsumm.sum_le_tsum (range m) fun k _ ↦ by positivity
  have hfac_nn : 0 ≤ C * (2 : ℝ) ^ θ := by positivity
  have hlen_nn : 0 ≤ (P (m + 1) - P 0) ^ θ :=
    Real.rpow_nonneg (sub_nonneg.mpr (hPmono 0 (m + 1) (Nat.zero_le _) le_rfl)) _
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hfac_nn) hlen_nn)

/-- Exact defect identity between consecutive dyadic levels. -/
theorem dyadicSum_sub_succ (Ξ : ℝ → ℝ → E) (s t : ℝ) (n : ℕ) :
    dyadicSum Ξ s t n - dyadicSum Ξ s t (n + 1) =
      ∑ k ∈ range (2 ^ n),
        seamDefect Ξ (dyadicPt s t (n + 1) (2 * k))
          (dyadicPt s t (n + 1) (2 * k + 1)) (dyadicPt s t (n + 1) (2 * k + 2)) := by
  unfold dyadicSum
  have hsplit : ∑ k ∈ range (2 ^ (n + 1)), Ξ (dyadicPt s t (n + 1) k) (dyadicPt s t (n + 1) (k + 1))
      = ∑ k ∈ range (2 ^ n),
          (Ξ (dyadicPt s t (n + 1) (2 * k)) (dyadicPt s t (n + 1) (2 * k + 1)) +
            Ξ (dyadicPt s t (n + 1) (2 * k + 1)) (dyadicPt s t (n + 1) (2 * k + 2))) := by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hpow]
    induction (2 ^ n) with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ,
        sum_range_succ, ih, add_assoc]
  rw [hsplit, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold seamDefect
  rw [dyadicPt_succ_level s t n k, show 2 * k + 2 = 2 * (k + 1) by omega,
    dyadicPt_succ_level s t n (k + 1)]
  abel

/-- One-step dyadic error estimate: `‖S_n - S_{n+1}‖ ≤ C · (2^(1 - θ))^n · (t - s)^θ`. -/
theorem norm_dyadicSum_sub_succ_le {Ξ : ℝ → ℝ → E} {a b θ C s t : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (n : ℕ) :
    ‖dyadicSum Ξ s t n - dyadicSum Ξ s t (n + 1)‖ ≤
      C * (2 ^ (1 - θ)) ^ n * (t - s) ^ θ := by
  obtain ⟨hθ, hC, hbd⟩ := hΞ
  rw [dyadicSum_sub_succ]
  calc ‖∑ k ∈ range (2 ^ n), seamDefect Ξ (dyadicPt s t (n + 1) (2 * k))
            (dyadicPt s t (n + 1) (2 * k + 1)) (dyadicPt s t (n + 1) (2 * k + 2))‖
      ≤ ∑ k ∈ range (2 ^ n),
          ‖seamDefect Ξ (dyadicPt s t (n + 1) (2 * k))
            (dyadicPt s t (n + 1) (2 * k + 1)) (dyadicPt s t (n + 1) (2 * k + 2))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (2 ^ n), C * ((t - s) / (2 : ℝ) ^ n) ^ θ := by
        refine sum_le_sum fun k hk ↦ ?_
        have hklt : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (mem_range.mp hk)
        have hlen : dyadicPt s t (n + 1) (2 * k + 2) - dyadicPt s t (n + 1) (2 * k) =
            (t - s) / (2 : ℝ) ^ n := by
          rw [show 2 * k + 2 = 2 * (k + 1) by omega,
            dyadicPt_succ_level, dyadicPt_succ_level, dyadicPt_sub]
        have h1 : a ≤ dyadicPt s t (n + 1) (2 * k) := by
          have hm := dyadicPt_mono hst (n + 1) (Nat.zero_le (2 * k))
          rw [dyadicPt_zero] at hm
          exact has.trans hm
        have h2 : dyadicPt s t (n + 1) (2 * k) ≤ dyadicPt s t (n + 1) (2 * k + 1) :=
          dyadicPt_mono hst _ (by omega)
        have h3 : dyadicPt s t (n + 1) (2 * k + 1) ≤ dyadicPt s t (n + 1) (2 * k + 2) :=
          dyadicPt_mono hst _ (by omega)
        have h4 : dyadicPt s t (n + 1) (2 * k + 2) ≤ b :=
          (dyadicPt_mono hst (n + 1) (by omega : 2 * k + 2 ≤ 2 ^ (n + 1))).trans
            (by rw [dyadicPt_end]; exact htb)
        rw [← hlen]
        exact hbd _ _ _ h1 h2 h3 h4
    _ = (2 : ℝ) ^ n * (C * ((t - s) / (2 : ℝ) ^ n) ^ θ) := by simp
    _ = C * (2 ^ (1 - θ)) ^ n * (t - s) ^ θ := by
        have hts : 0 ≤ t - s := sub_nonneg.mpr hst
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [Real.div_rpow hts h2pos.le]
        have hpow : (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ θ = (2 ^ (1 - θ)) ^ n := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast (2 ^ (1 - θ)) n,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        have hcalc : (2 : ℝ) ^ n * (C * ((t - s) ^ θ / ((2 : ℝ) ^ n) ^ θ)) =
            C * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ θ) * (t - s) ^ θ := by ring
        rw [hcalc, hpow]

/-- Telescoping bound between depth `0` (`Ξ s t`) and any depth `N`. -/
theorem norm_dyadicSum_sub_zero_le {Ξ : ℝ → ℝ → E} {a b θ C s t : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (N : ℕ) :
    ‖dyadicSum Ξ s t N - Ξ s t‖ ≤ (C / (1 - 2 ^ (1 - θ))) * (t - s) ^ θ := by
  have hθ : 1 < θ := hΞ.1
  have hC : 0 ≤ C := hΞ.2.1
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - θ) := by positivity
  have hr_lt : (2 : ℝ) ^ (1 - θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 : ℝ) ^ (1 - θ) := sub_pos.mpr hr_lt
  have htel : dyadicSum Ξ s t 0 - dyadicSum Ξ s t N =
      ∑ n ∈ range N, (dyadicSum Ξ s t n - dyadicSum Ξ s t (n + 1)) := by
    rw [sum_range_sub']
  have h0 : dyadicSum Ξ s t 0 = Ξ s t := by
    simp [dyadicSum, dyadicPt]
  rw [norm_sub_rev, ← h0, htel]
  calc ‖∑ n ∈ range N, (dyadicSum Ξ s t n - dyadicSum Ξ s t (n + 1))‖
      ≤ ∑ n ∈ range N, ‖dyadicSum Ξ s t n - dyadicSum Ξ s t (n + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ range N, C * (2 ^ (1 - θ)) ^ n * (t - s) ^ θ :=
        sum_le_sum fun n _ ↦ norm_dyadicSum_sub_succ_le hΞ has hst htb n
    _ = C * (t - s) ^ θ * ∑ n ∈ range N, ((2 : ℝ) ^ (1 - θ)) ^ n := by
        rw [mul_sum]; refine sum_congr rfl fun n _ ↦ by ring
    _ ≤ C * (t - s) ^ θ * (1 / (1 - 2 ^ (1 - θ))) := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
        rw [geom_sum_eq hr_lt.ne]
        have h1 : 1 - ((2 : ℝ) ^ (1 - θ)) ^ N ≤ 1 := by linarith [pow_nonneg hr_nn N]
        have h2 : (((2 : ℝ) ^ (1 - θ)) ^ N - 1) / ((2 : ℝ) ^ (1 - θ) - 1) =
            (1 - ((2 : ℝ) ^ (1 - θ)) ^ N) / (1 - (2 : ℝ) ^ (1 - θ)) := by
          field_simp [hden.ne', (sub_ne_zero.mpr hr_lt.ne)]; ring
        rw [h2]
        exact div_le_div_of_nonneg_right h1 hden.le
    _ = (C / (1 - 2 ^ (1 - θ))) * (t - s) ^ θ := by ring

/-- The sewing germ `I(s, t) = lim_{n → ∞} dyadicSum Ξ s t n`. -/
noncomputable def sewingGerm (Ξ : ℝ → ℝ → E) (s t : ℝ) : E :=
  limUnder atTop (dyadicSum Ξ s t)

/-- **Dyadic Cauchy sequence:** `n ↦ dyadicSum Ξ s t n` is Cauchy on every complete Banach space. -/
theorem cauchySeq_dyadicSum {Ξ : ℝ → ℝ → E} {a b θ C s t : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    CauchySeq (dyadicSum Ξ s t) := by
  have hθ : 1 < θ := hΞ.1
  have hr_lt : (2 : ℝ) ^ (1 - θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine cauchySeq_of_le_geometric (2 ^ (1 - θ)) (C * (t - s) ^ θ) hr_lt fun n ↦ ?_
  rw [dist_eq_norm]
  calc ‖dyadicSum Ξ s t n - dyadicSum Ξ s t (n + 1)‖
      ≤ C * (2 ^ (1 - θ)) ^ n * (t - s) ^ θ := norm_dyadicSum_sub_succ_le hΞ has hst htb n
    _ = C * (t - s) ^ θ * (2 ^ (1 - θ)) ^ n := by ring

/-- Convergence of the dyadic Riemann sums to `sewingGerm Ξ s t`. -/
theorem tendsto_dyadicSum_sewingGerm [CompleteSpace E] {Ξ : ℝ → ℝ → E} {a b θ C s t : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    Tendsto (dyadicSum Ξ s t) atTop (𝓝 (sewingGerm Ξ s t)) :=
  (cauchySeq_dyadicSum hΞ has hst htb).tendsto_limUnder

/-- Sharp dyadic germ bound: `‖sewingGerm Ξ s t - Ξ s t‖ ≤ (C / (1 - 2^(1 - θ))) · (t - s)^θ`. -/
theorem norm_sewingGerm_sub_le [CompleteSpace E] {Ξ : ℝ → ℝ → E} {a b θ C s t : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ‖sewingGerm Ξ s t - Ξ s t‖ ≤ (C / (1 - 2 ^ (1 - θ))) * (t - s) ^ θ := by
  have htend := ((tendsto_dyadicSum_sewingGerm hΞ has hst htb).sub_const (Ξ s t)).norm
  exact le_of_tendsto htend
    (Eventually.of_forall fun N ↦ norm_dyadicSum_sub_zero_le hΞ has hst htb N)

/-- If `Ξ` satisfies `HasSewingBound`, then `Ξ s s = 0` and hence `sewingGerm Ξ s s = 0`. -/
theorem sewingGerm_self [CompleteSpace E] {Ξ : ℝ → ℝ → E} {a b θ C s : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C) (has : a ≤ s) (hsb : s ≤ b) :
    sewingGerm Ξ s s = 0 := by
  have hpos : (0 : ℝ) < θ := by linarith [hΞ.1]
  have hzero_Ξ : Ξ s s = 0 := by
    have h := hΞ.2.2 s s s has le_rfl le_rfl hsb
    rw [seamDefect, sub_self, zero_sub, norm_neg, sub_self, Real.zero_rpow hpos.ne', mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hbd := norm_sewingGerm_sub_le hΞ has le_rfl hsb
  rw [hzero_Ξ, sub_zero, sub_self, Real.zero_rpow hpos.ne', mul_zero] at hbd
  exact norm_le_zero_iff.mp hbd

/-- **Refinement estimate:** if `Q` (on `0..M`) refines `P` (on `0..N`) via a monotone index
map `idx : ℕ → ℕ` with `idx 0 = 0`, `idx N = M`, and `Q (idx k) = P k`, and every subinterval
of `P` has length `≤ δ`, then
`‖partSum Ξ Q M - partSum Ξ P N‖ ≤ C · 2^θ · ζ(θ) · δ^(θ - 1) · (P N - P 0)`. -/
theorem partSum_refine_le {Ξ : ℝ → ℝ → E} {a b θ C δ : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C)
    {P Q : ℕ → ℝ} {N M : ℕ} {idx : ℕ → ℕ}
    (hP0 : a ≤ P 0) (hPN : P N ≤ b)
    (hPmono : ∀ j k, j ≤ k → k ≤ N → P j ≤ P k)
    (hQmono : ∀ j k, j ≤ k → k ≤ M → Q j ≤ Q k)
    (hidx0 : idx 0 = 0) (hidxN : idx N = M)
    (hidx_mono : ∀ j k, j ≤ k → k ≤ N → idx j ≤ idx k)
    (hidx_eq : ∀ k ≤ N, Q (idx k) = P k)
    (hmesh : ∀ k < N, P (k + 1) - P k ≤ δ) :
    ‖partSum Ξ Q M - partSum Ξ P N‖ ≤
      C * (2 : ℝ) ^ θ * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-θ))) * δ ^ (θ - 1) * (P N - P 0) := by
  have hθ : 1 < θ := hΞ.1
  have hC : 0 ≤ C := hΞ.2.1
  set K : ℝ := C * (2 : ℝ) ^ θ * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-θ)))
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hQsplit : ∀ n ≤ N,
      partSum Ξ Q (idx n) =
        ∑ k ∈ range n, partSum Ξ (fun j ↦ Q (idx k + j)) (idx (k + 1) - idx k) := by
    intro n hn
    induction n with
    | zero => simp [partSum, hidx0]
    | succ n ih =>
      rw [sum_range_succ, ← ih (by omega)]
      unfold partSum
      have hle : idx n ≤ idx (n + 1) := hidx_mono n (n + 1) (by omega) hn
      have hadd : idx (n + 1) = idx n + (idx (n + 1) - idx n) := by omega
      conv_lhs => rw [hadd, sum_range_add]
      simp only [add_assoc]
  have hQ_eq : partSum Ξ Q M =
      ∑ k ∈ range N, partSum Ξ (fun j ↦ Q (idx k + j)) (idx (k + 1) - idx k) := by
    rw [← hidxN]; exact hQsplit N le_rfl
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hM0 : M = 0 := by rw [← hidxN, hidx0]
    simp [partSum, hM0]
  have hδ_nn : 0 ≤ δ := (sub_nonneg.mpr (hPmono 0 1 (by omega) hN)).trans (hmesh 0 hN)
  rw [hQ_eq, partSum, ← sum_sub_distrib]
  calc ‖∑ k ∈ range N, (partSum Ξ (fun j ↦ Q (idx k + j)) (idx (k + 1) - idx k) -
            Ξ (P k) (P (k + 1)))‖
      ≤ ∑ k ∈ range N, ‖partSum Ξ (fun j ↦ Q (idx k + j)) (idx (k + 1) - idx k) -
            Ξ (P k) (P (k + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range N, K * δ ^ (θ - 1) * (P (k + 1) - P k) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hklt : k < N := mem_range.mp hk
        have hlen_nn : 0 ≤ P (k + 1) - P k :=
          sub_nonneg.mpr (hPmono k (k + 1) (by omega) hklt)
        have hpow_le : (P (k + 1) - P k) ^ θ ≤ δ ^ (θ - 1) * (P (k + 1) - P k) := by
          rcases eq_or_lt_of_le hlen_nn with hz | hpos
          · rw [← hz, Real.zero_rpow (by linarith : θ ≠ 0), mul_zero]
          · have hsplit : (P (k + 1) - P k) ^ θ =
                (P (k + 1) - P k) ^ (θ - 1) * (P (k + 1) - P k) := by
              conv_rhs => rhs; rw [← Real.rpow_one (P (k + 1) - P k)]
              rw [← Real.rpow_add hpos]; congr 1; ring
            rw [hsplit]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hlen_nn (hmesh k hklt) (by linarith)) hlen_nn
        have hle_idx : idx k ≤ idx (k + 1) := hidx_mono k (k + 1) (by omega) hklt
        rcases eq_or_lt_of_le hle_idx with heq_idx | hlt_idx
        · have hPe : P k = P (k + 1) := by
            rw [← hidx_eq k hklt.le, ← hidx_eq (k + 1) hklt, heq_idx]
          have h0 : Ξ (P k) (P k) = 0 := by
            have h := hΞ.2.2 (P k) (P k) (P k) (hP0.trans (hPmono 0 k (Nat.zero_le _) hklt.le))
              le_rfl le_rfl ((hPmono k N hklt.le le_rfl).trans hPN)
            rw [seamDefect, sub_self, zero_sub, norm_neg, sub_self,
              Real.zero_rpow (by linarith : θ ≠ 0), mul_zero] at h
            exact norm_le_zero_iff.mp h
          simp [partSum, heq_idx, ← hPe, h0]
        · have hN1 : 1 ≤ idx (k + 1) - idx k := by omega
          have hsub_end : idx k + (idx (k + 1) - idx k) = idx (k + 1) := by omega
          have hbd := partSum_sub_norm_le hΞ (idx (k + 1) - idx k)
            (fun j ↦ Q (idx k + j)) hN1
            (by simpa [hidx_eq k hklt.le] using hP0.trans (hPmono 0 k (Nat.zero_le _) hklt.le))
            (by simpa [hsub_end, hidx_eq (k + 1) hklt] using
              (hPmono (k + 1) N hklt le_rfl).trans hPN)
            (fun j₁ j₂ h12 h2 ↦ hQmono (idx k + j₁) (idx k + j₂) (by omega)
              (by have := hidx_mono (k + 1) N hklt le_rfl; omega))
          have h0eq : Q (idx k + 0) = P k := by simpa using hidx_eq k hklt.le
          have h1eq : Q (idx k + (idx (k + 1) - idx k)) = P (k + 1) := by
            rw [hsub_end]; exact hidx_eq (k + 1) hklt
          rw [h0eq, h1eq] at hbd
          exact hbd.trans (by
            have := mul_le_mul_of_nonneg_left hpow_le hK_nn
            linarith)
    _ = K * δ ^ (θ - 1) * ∑ k ∈ range N, (P (k + 1) - P k) := by rw [← mul_sum]
    _ = K * δ ^ (θ - 1) * (P N - P 0) := by rw [sum_range_sub]

/-- **Common-refinement helper:** given two finite ordered partitions `P` (on `0..N`) and
`Q` (on `0..M`) of the same interval `[s, t]`, their union sorted strictly increasingly yields
a common refinement `R` (on `0..L`) together with monotone index maps embedding both `P` and `Q`. -/
private theorem exists_common_refinement {P Q : ℕ → ℝ} {N M : ℕ} {s t : ℝ}
    (hP0 : P 0 = s) (hPN : P N = t) (hQ0 : Q 0 = s) (hQM : Q M = t)
    (hPmono : ∀ j k, j ≤ k → k ≤ N → P j ≤ P k)
    (hQmono : ∀ j k, j ≤ k → k ≤ M → Q j ≤ Q k) :
    ∃ (L : ℕ) (R : ℕ → ℝ) (iP iQ : ℕ → ℕ),
      (∀ j k, j ≤ k → k ≤ L → R j ≤ R k) ∧
      iP 0 = 0 ∧ iP N = L ∧ (∀ j k, j ≤ k → k ≤ N → iP j ≤ iP k) ∧
      (∀ k ≤ N, R (iP k) = P k) ∧
      iQ 0 = 0 ∧ iQ M = L ∧ (∀ j k, j ≤ k → k ≤ M → iQ j ≤ iQ k) ∧
      (∀ k ≤ M, R (iQ k) = Q k) := by
  let S : Finset ℝ :=
    ((range (N + 1)).image P) ∪ ((range (M + 1)).image Q)
  have hS_ne : S.Nonempty :=
    ⟨s, mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), hP0⟩)⟩
  let xs : List ℝ := S.sort (· ≤ ·)
  have hlen_pos : 0 < xs.length := by
    rw [Finset.length_sort]; exact hS_ne.card_pos
  set L : ℕ := xs.length - 1
  have hlen : xs.length = L + 1 := by omega
  let R : ℕ → ℝ := fun k ↦ if hk : k < xs.length then xs[k] else t
  have hsorted : xs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hRmono : ∀ j k, j ≤ k → k ≤ L → R j ≤ R k := by
    intro j k hjk hk
    have hjlt : j < xs.length := by omega
    have hklt : k < xs.length := by omega
    simp only [R, hjlt, hklt, dite_true]
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted j k hjlt hklt hlt
  have hR_mem : ∀ x ∈ S, ∃ k ≤ L, R k = x := by
    intro x hx
    have hmem : x ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hx
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hmem
    exact ⟨k, by omega, by simp [R, hk, hxk]⟩
  have hR_in_S : ∀ k ≤ L, R k ∈ S := by
    intro k hk
    have hklt : k < xs.length := by omega
    simp only [R, hklt, dite_true]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hklt)
  have hR_ge_s : ∀ k ≤ L, s ≤ R k := by
    intro k hk
    have hmem := hR_in_S k hk
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨j, hj, hjeq⟩ := mem_image.mp h1
      rw [← hjeq, ← hP0]; exact hPmono 0 j (Nat.zero_le _) (by have := mem_range.mp hj; omega)
    · obtain ⟨j, hj, hjeq⟩ := mem_image.mp h2
      rw [← hjeq, ← hQ0]; exact hQmono 0 j (Nat.zero_le _) (by have := mem_range.mp hj; omega)
  have hR_le_t : ∀ k ≤ L, R k ≤ t := by
    intro k hk
    have hmem := hR_in_S k hk
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨j, hj, hjeq⟩ := mem_image.mp h1
      rw [← hjeq, ← hPN]; exact hPmono j N (by have := mem_range.mp hj; omega) le_rfl
    · obtain ⟨j, hj, hjeq⟩ := mem_image.mp h2
      rw [← hjeq, ← hQM]; exact hQmono j M (by have := mem_range.mp hj; omega) le_rfl
  have hR_strict : ∀ j k, j < k → k ≤ L → R j < R k := by
    intro j k hjk hk
    have hjlt : j < xs.length := by omega
    have hklt : k < xs.length := by omega
    have hnodup : xs.Nodup := S.sort_nodup (· ≤ ·)
    have hne : R j ≠ R k := by
      simp only [R, hjlt, hklt, dite_true]
      intro heq
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    exact lt_of_le_of_ne (hRmono j k hjk.le hk) hne
  have hR0 : R 0 = s := by
    obtain ⟨k, hk, hRk⟩ := hR_mem s (mem_union_left _
      (mem_image.mpr ⟨0, mem_range.mpr (by omega), hP0⟩))
    have : R 0 ≤ R k := hRmono 0 k (Nat.zero_le _) hk
    have : R k ≤ R 0 := by rw [hRk]; exact hR_ge_s 0 (Nat.zero_le _)
    linarith
  have hRL : R L = t := by
    obtain ⟨k, hk, hRk⟩ := hR_mem t (mem_union_left _
      (mem_image.mpr ⟨N, mem_range.mpr (by omega), hPN⟩))
    have : R k ≤ R L := hRmono k L hk le_rfl
    have : R L ≤ R k := by rw [hRk]; exact hR_le_t L le_rfl
    linarith
  have hbuild : ∀ (F : ℕ → ℝ) (K : ℕ),
      F 0 = s → F K = t → (∀ j k, j ≤ k → k ≤ K → F j ≤ F k) →
      (∀ k ≤ K, F k ∈ S) →
      ∃ idx : ℕ → ℕ, idx 0 = 0 ∧ idx K = L ∧
        (∀ j k, j ≤ k → k ≤ K → idx j ≤ idx k) ∧ (∀ k ≤ K, R (idx k) = F k) := by
    intro F K hF0 hFK hFmono hFmem
    classical
    let idx : ℕ → ℕ := fun k ↦
      if h : ∃ i, i ≤ L ∧ R i = F k then Nat.find h else L
    have hspec : ∀ k ≤ K, idx k ≤ L ∧ R (idx k) = F k := by
      intro k hk
      have hex : ∃ i, i ≤ L ∧ R i = F k := by
        obtain ⟨i, hi, hRi⟩ := hR_mem (F k) (hFmem k hk)
        exact ⟨i, hi, hRi⟩
      simp only [idx, dite_eq_left hex]
      exact Nat.find_spec hex
    refine ⟨idx, ?_, ?_, ?_, fun k hk ↦ (hspec k hk).2⟩
    · have h0 := hspec 0 (Nat.zero_le _)
      by_contra hne
      have hpos : 0 < idx 0 := Nat.pos_of_ne_zero hne
      have := hR_strict 0 (idx 0) hpos h0.1
      linarith [hR0, h0.2, hF0]
    · have hL := hspec K le_rfl
      by_contra hne
      have hlt : idx K < L := lt_of_le_of_ne hL.1 hne
      have := hR_strict (idx K) L hlt le_rfl
      linarith [hRL, hL.2, hFK]
    · intro j k hjk hk
      have hj := hspec j (hjk.trans hk)
      have hk' := hspec k hk
      by_contra hgt
      push Not at hgt
      have := hR_strict (idx k) (idx j) hgt hj.1
      linarith [hj.2, hk'.2, hFmono j k hjk hk]
  obtain ⟨iP, hiP0, hiPN, hiPmono, hiPeq⟩ := hbuild P N hP0 hPN hPmono
    (fun k hk ↦ mem_union_left _ (mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩))
  obtain ⟨iQ, hiQ0, hiQM, hiQmono, hiQeq⟩ := hbuild Q M hQ0 hQM hQmono
    (fun k hk ↦ mem_union_right _ (mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩))
  exact ⟨L, R, iP, iQ, hRmono, hiP0, hiPN, hiPmono, hiPeq, hiQ0, hiQM, hiQmono, hiQeq⟩

/-- **Exact additivity of the sewing germ:**
`sewingGerm Ξ s t = sewingGerm Ξ s u + sewingGerm Ξ u t` for all `a ≤ s ≤ u ≤ t ≤ b`. -/
theorem sewingGerm_add [CompleteSpace E] {Ξ : ℝ → ℝ → E} {a b θ C s u t : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C)
    (has : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (htb : t ≤ b) :
    sewingGerm Ξ s t = sewingGerm Ξ s u + sewingGerm Ξ u t := by
  have hθ : 1 < θ := hΞ.1
  have hC : 0 ≤ C := hΞ.2.1
  have hst : s ≤ t := hsu.trans hut
  set K : ℝ := C * (2 : ℝ) ^ θ * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-θ)))
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hdiff_bd : ∀ n : ℕ,
      ‖dyadicSum Ξ s t n - (dyadicSum Ξ s u n + dyadicSum Ξ u t n)‖ ≤
        2 * K * ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1) * (t - s) := by
    intro n
    set δ : ℝ := (t - s) / (2 : ℝ) ^ n
    have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hst) (by positivity)
    let P : ℕ → ℝ := dyadicPt s t n
    let Q : ℕ → ℝ := fun k ↦ if k ≤ 2 ^ n then dyadicPt s u n k else dyadicPt u t n (k - 2 ^ n)
    have hP0 : P 0 = s := dyadicPt_zero s t n
    have hPN : P (2 ^ n) = t := dyadicPt_end s t n
    have hQ0 : Q 0 = s := by simp [Q, dyadicPt_zero]
    have hQM : Q (2 ^ n + 2 ^ n) = t := by
      have hne : ¬(2 ^ n + 2 ^ n ≤ 2 ^ n) := by have := Nat.two_pow_pos n; omega
      simp [Q, hne, dyadicPt_end]
    have hPmono : ∀ j k, j ≤ k → k ≤ 2 ^ n → P j ≤ P k := fun _ _ hjk _ ↦ dyadicPt_mono hst n hjk
    have hQmono : ∀ j k, j ≤ k → k ≤ 2 ^ n + 2 ^ n → Q j ≤ Q k := by
      intro j k hjk hk
      dsimp [Q]
      split_ifs with hj hk' hk'
      · exact dyadicPt_mono hsu n hjk
      · calc dyadicPt s u n j ≤ dyadicPt s u n (2 ^ n) := dyadicPt_mono hsu n hj
          _ = u := dyadicPt_end s u n
          _ = dyadicPt u t n 0 := (dyadicPt_zero u t n).symm
          _ ≤ dyadicPt u t n (k - 2 ^ n) := dyadicPt_mono hut n (Nat.zero_le _)
      · omega
      · exact dyadicPt_mono hut n (by omega)
    obtain ⟨L, R, iP, iQ, hRmono, hiP0, hiPN, hiPmono, hiPeq, hiQ0, hiQM, hiQmono, hiQeq⟩ :=
      exists_common_refinement hP0 hPN hQ0 hQM hPmono hQmono
    have hPsum : partSum Ξ P (2 ^ n) = dyadicSum Ξ s t n := rfl
    have hQsum : partSum Ξ Q (2 ^ n + 2 ^ n) = dyadicSum Ξ s u n + dyadicSum Ξ u t n := by
      unfold partSum dyadicSum
      rw [sum_range_add]
      congr 1
      · refine sum_congr rfl fun k hk ↦ ?_
        have hklt : k < 2 ^ n := mem_range.mp hk
        simp [Q, show k ≤ 2 ^ n by omega, show k + 1 ≤ 2 ^ n by omega]
      · refine sum_congr rfl fun k _ ↦ ?_
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [Q, dyadicPt_end, dyadicPt_zero, show ¬(2 ^ n + 1 ≤ 2 ^ n) by omega]
        · simp [Q, show ¬(2 ^ n + k ≤ 2 ^ n) by omega, add_assoc]
    have h1 := partSum_refine_le hΞ (δ := δ) (by rwa [hP0]) (by rwa [hPN])
      hPmono hRmono hiP0 hiPN hiPmono hiPeq
      (fun k _ ↦ by dsimp [P, δ]; rw [dyadicPt_sub])
    have h2 := partSum_refine_le hΞ (δ := δ) (by rwa [hQ0]) (by rwa [hQM])
      hQmono hRmono hiQ0 hiQM hiQmono hiQeq
      (fun k hk ↦ by
        dsimp [Q, δ]
        by_cases h1' : k ≤ 2 ^ n
        · by_cases h2' : k + 1 ≤ 2 ^ n
          · simp only [h1', h2', ite_true, dyadicPt_sub]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          · have heq : k = 2 ^ n := by omega
            subst heq
            simp only [le_refl, ite_true, show ¬(2 ^ n + 1 ≤ 2 ^ n) by omega, ite_false,
              Nat.add_sub_cancel_left, dyadicPt_end]
            rw [show dyadicPt u t n 1 - u = (t - u) / (2 : ℝ) ^ n by
              simpa [dyadicPt_zero] using dyadicPt_sub u t n 0]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        · have h2' : ¬(k + 1 ≤ 2 ^ n) := by omega
          simp only [h1', h2', ite_false,
            show k + 1 - 2 ^ n = (k - 2 ^ n) + 1 by omega, dyadicPt_sub]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity))
    rw [hP0, hPN, hPsum] at h1
    rw [hQ0, hQM, hQsum] at h2
    have htri : ‖dyadicSum Ξ s t n - (dyadicSum Ξ s u n + dyadicSum Ξ u t n)‖ ≤
        ‖partSum Ξ R L - dyadicSum Ξ s t n‖ +
        ‖partSum Ξ R L - (dyadicSum Ξ s u n + dyadicSum Ξ u t n)‖ := by
      have heq : dyadicSum Ξ s t n - (dyadicSum Ξ s u n + dyadicSum Ξ u t n) =
          -(partSum Ξ R L - dyadicSum Ξ s t n) +
            (partSum Ξ R L - (dyadicSum Ξ s u n + dyadicSum Ξ u t n)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  have ht0 : Tendsto (fun n : ℕ ↦ 2 * K * ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1) * (t - s))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (t - s) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := t - s)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    have h1 : Tendsto (fun n : ℕ ↦ ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1)) atTop (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ (θ - 1)) :=
        Real.continuous_rpow_const (by linarith : 0 ≤ θ - 1)
      have := (hc.tendsto 0).comp hdiv
      simpa [Function.comp_def, Real.zero_rpow (by linarith : θ - 1 ≠ 0)] using this
    simpa using (h1.const_mul (2 * K)).mul_const (t - s)
  have hdiff_tend : Tendsto (fun n ↦
      dyadicSum Ξ s t n - (dyadicSum Ξ s u n + dyadicSum Ξ u t n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_bd ht0)
  have h1 := tendsto_dyadicSum_sewingGerm hΞ has hst htb
  have h2 := (tendsto_dyadicSum_sewingGerm hΞ has hsu (hut.trans htb)).add
    (tendsto_dyadicSum_sewingGerm hΞ (has.trans hsu) hut htb)
  exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) hdiff_tend)

/-- **The Sewing Lemma (Gubinelli 2004; Feyel–de La Pradelle 2006):**
For any two-parameter germ `Ξ : ℝ → ℝ → E` on a complete real Banach space `E` satisfying
`HasSewingBound Ξ a b θ C` (`θ > 1`), there exists a **unique** additive map `I : ℝ → ℝ → E`
on `[a, b]` such that `‖I s t - Ξ s t‖ ≤ K · (t - s)^θ` for some `K ≥ 0` (and in fact with
the sharp dyadic constant `K = C / (1 - 2^(1 - θ))`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 1, completeness and unique limit construction"
  (relation := adapted)]
theorem sewing_lemma [CompleteSpace E] {Ξ : ℝ → ℝ → E} {a b θ C : ℝ}
    (hΞ : HasSewingBound Ξ a b θ C) :
    ∃! I : ℝ → ℝ → E,
      (∀ s ∈ Icc a b, I s s = 0) ∧
      (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → I s t = I s u + I u t) ∧
      (∀ s t, a ≤ s → s ≤ t → t ≤ b →
        ‖I s t - Ξ s t‖ ≤ (C / (1 - 2 ^ (1 - θ))) * (t - s) ^ θ) ∧
      (∀ s t, ¬(a ≤ s ∧ s ≤ t ∧ t ≤ b) → I s t = 0) := by
  let I₀ : ℝ → ℝ → E := fun s t ↦ if a ≤ s ∧ s ≤ t ∧ t ≤ b then sewingGerm Ξ s t else 0
  refine ⟨I₀, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [I₀, hs.1, le_refl, hs.2, and_self, ite_true]
    exact sewingGerm_self hΞ hs.1 hs.2
  · intro s u t has hsu hut htb
    have hst : s ≤ t := hsu.trans hut
    simp only [I₀, has, hsu, hut, hst, htb, has.trans hsu, hut.trans htb, and_self, ite_true]
    exact sewingGerm_add hΞ has hsu hut htb
  · intro s t has hst htb
    simp only [I₀, has, hst, htb, and_self, ite_true]
    exact norm_sewingGerm_sub_le hΞ has hst htb
  · intro s t hnot
    simp [I₀, hnot]
  · intro J ⟨_, hJadd, hJbd, hJout⟩
    funext s t
    by_cases h : a ≤ s ∧ s ≤ t ∧ t ≤ b
    · obtain ⟨has, hst, htb⟩ := h
      simp only [I₀, has, hst, htb, and_self, ite_true]
      have hJsum : ∀ n : ℕ, J s t =
          ∑ k ∈ range (2 ^ n), J (dyadicPt s t n k) (dyadicPt s t n (k + 1)) := by
        intro n
        have htel : ∀ m ≤ 2 ^ n, J s (dyadicPt s t n m) =
            ∑ k ∈ range m, J (dyadicPt s t n k) (dyadicPt s t n (k + 1)) := by
          intro m hm
          induction m with
          | zero =>
            simp only [dyadicPt_zero, sum_range_zero]
            have h0 := hJadd s s s has le_rfl le_rfl (hst.trans htb)
            have : J s s = 0 := by
              have := congrArg (fun v ↦ v - J s s) h0
              simpa using this.symm
            exact this
          | succ m ih =>
            rw [sum_range_succ, ← ih (by omega)]
            have hlow_m : a ≤ dyadicPt s t n m := by
              have hm0 := dyadicPt_mono hst n (Nat.zero_le m)
              rw [dyadicPt_zero] at hm0
              exact has.trans hm0
            exact hJadd s (dyadicPt s t n m) (dyadicPt s t n (m + 1))
              has (by have hm0 := dyadicPt_mono hst n (Nat.zero_le m); rwa [dyadicPt_zero] at hm0)
              (dyadicPt_mono hst n (by omega))
              ((dyadicPt_mono hst n (by omega : m + 1 ≤ 2 ^ n)).trans
                (by rw [dyadicPt_end]; exact htb))
        simpa [dyadicPt_end] using htel (2 ^ n) le_rfl
      have hθ : 1 < θ := hΞ.1
      have hK_nn : 0 ≤ C / (1 - 2 ^ (1 - θ)) := by
        have hr_lt : (2 : ℝ) ^ (1 - θ) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        exact div_nonneg hΞ.2.1 (sub_pos.mpr hr_lt).le
      have herr : ∀ n : ℕ, ‖J s t - dyadicSum Ξ s t n‖ ≤
          (C / (1 - 2 ^ (1 - θ))) * ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1) * (t - s) := by
        intro n
        rw [hJsum n, dyadicSum, ← sum_sub_distrib]
        calc ‖∑ k ∈ range (2 ^ n), (J (dyadicPt s t n k) (dyadicPt s t n (k + 1)) -
                Ξ (dyadicPt s t n k) (dyadicPt s t n (k + 1)))‖
            ≤ ∑ k ∈ range (2 ^ n), ‖J (dyadicPt s t n k) (dyadicPt s t n (k + 1)) -
                Ξ (dyadicPt s t n k) (dyadicPt s t n (k + 1))‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ range (2 ^ n),
                (C / (1 - 2 ^ (1 - θ))) * ((t - s) / (2 : ℝ) ^ n) ^ θ := by
              refine sum_le_sum fun k hk ↦ ?_
              have hklt : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (mem_range.mp hk)
              have hlow : a ≤ dyadicPt s t n k := by
                have hk0 := dyadicPt_mono hst n (Nat.zero_le k)
                rw [dyadicPt_zero] at hk0
                exact has.trans hk0
              have hmid : dyadicPt s t n k ≤ dyadicPt s t n (k + 1) :=
                dyadicPt_mono hst n (by omega)
              have hhi : dyadicPt s t n (k + 1) ≤ b :=
                (dyadicPt_mono hst n hklt).trans (by rw [dyadicPt_end]; exact htb)
              have hb := hJbd (dyadicPt s t n k) (dyadicPt s t n (k + 1)) hlow hmid hhi
              rwa [dyadicPt_sub] at hb
          _ = (2 : ℝ) ^ n * ((C / (1 - 2 ^ (1 - θ))) * ((t - s) / (2 : ℝ) ^ n) ^ θ) := by simp
          _ = (C / (1 - 2 ^ (1 - θ))) * ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1) * (t - s) := by
              rcases eq_or_lt_of_le hst with rfl | hlt
              · simp [Real.zero_rpow (by linarith : θ ≠ 0)]
              · have hstep_pos : 0 < (t - s) / (2 : ℝ) ^ n :=
                  div_pos (sub_pos.mpr hlt) (by positivity)
                have hsplit : ((t - s) / (2 : ℝ) ^ n) ^ θ =
                    ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1) * ((t - s) / (2 : ℝ) ^ n) := by
                  conv_rhs => rhs; rw [← Real.rpow_one ((t - s) / (2 : ℝ) ^ n)]
                  rw [← Real.rpow_add hstep_pos]; congr 1; ring
                rw [hsplit]
                have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
                field_simp [hne]
      have ht0 : Tendsto (fun n : ℕ ↦
          (C / (1 - 2 ^ (1 - θ))) * ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1) * (t - s))
          atTop (𝓝 0) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (t - s) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := t - s)).mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
        have h1 : Tendsto (fun n : ℕ ↦ ((t - s) / (2 : ℝ) ^ n) ^ (θ - 1)) atTop (𝓝 0) := by
          have hc : Continuous (fun r : ℝ ↦ r ^ (θ - 1)) :=
            Real.continuous_rpow_const (by linarith : 0 ≤ θ - 1)
          have := (hc.tendsto 0).comp hdiv
          simpa [Function.comp_def, Real.zero_rpow (by linarith : θ - 1 ≠ 0)] using this
        simpa using (h1.const_mul (C / (1 - 2 ^ (1 - θ)))).mul_const (t - s)
      have hconv : Tendsto (fun n ↦ J s t - dyadicSum Ξ s t n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) herr ht0)
      have hconv2 := tendsto_const_nhds (x := J s t) |>.sub
        (tendsto_dyadicSum_sewingGerm hΞ has hst htb)
      exact sub_eq_zero.mp (tendsto_nhds_unique hconv2 hconv)
    · simp [I₀, h, hJout s t h]

end SewingCore

section YoungIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scalar-integrand **Young germ** `Ξ(s, t) = Y s • (X t - X s)`. -/
def youngGerm (Y : ℝ → ℝ) (X : ℝ → E) (s t : ℝ) : E :=
  Y s • (X t - X s)

/-- Exact coboundary identity for the Young germ:
`δΞ(s, u, t) = -(Y u - Y s) • (X t - X u)`. -/
theorem seamDefect_youngGerm (Y : ℝ → ℝ) (X : ℝ → E) (s u t : ℝ) :
    seamDefect (youngGerm Y X) s u t = -((Y u - Y s) • (X t - X u)) := by
  unfold seamDefect youngGerm
  rw [sub_smul]
  have h1 : X t - X s = (X t - X u) + (X u - X s) := by abel
  rw [h1, smul_add]
  abel

/-- **Existence, uniqueness, and Young–Loève estimate for the Young integral:**
for `α`-Hölder `Y : ℝ → ℝ` and `β`-Hölder `X : ℝ → E` on `[a, b]` with `α + β > 1`,
`youngGerm Y X` satisfies `HasSewingBound` with exponent `α + β` and constant `C_Y * C_X`,
so the Young integral `∫_s^t Y dX = sewingGerm (youngGerm Y X) s t` exists uniquely and
satisfies
`‖I s t - Y s • (X t - X s)‖ ≤ (C_Y * C_X / (1 - 2^(1 - (α + β)))) * (t - s)^(α + β)`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 1, Banach-space completion and Young integral"
  (relation := adapted)]
theorem young_integral_exists_unique [CompleteSpace E]
    {Y : ℝ → ℝ} {X : ℝ → E} {a b α β C_Y C_X : ℝ}
    (hαβ : 1 < α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ C_Y * (t - s) ^ α)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ C_X * (t - s) ^ β) :
    HasSewingBound (youngGerm Y X) a b (α + β) (C_Y * C_X) ∧
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      sewingGerm (youngGerm Y X) s t =
        sewingGerm (youngGerm Y X) s u + sewingGerm (youngGerm Y X) u t) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖sewingGerm (youngGerm Y X) s t - Y s • (X t - X s)‖ ≤
        (C_Y * C_X / (1 - 2 ^ (1 - (α + β)))) * (t - s) ^ (α + β)) := by
  have hbd : HasSewingBound (youngGerm Y X) a b (α + β) (C_Y * C_X) := by
    refine ⟨hαβ, mul_nonneg hCY hCX, fun s u t has hsu hut htb ↦ ?_⟩
    rw [seamDefect_youngGerm, norm_neg, norm_smul, Real.norm_eq_abs]
    have h1 := hY s u has hsu (hut.trans htb)
    have h2 := hX u t (has.trans hsu) hut htb
    have h3 : (u - s) ^ α ≤ (t - s) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) hα
    have h4 : (t - u) ^ β ≤ (t - s) ^ β :=
      Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) hβ
    have hsum_pow : (t - s) ^ α * (t - s) ^ β = (t - s) ^ (α + β) :=
      (Real.rpow_add' (sub_nonneg.mpr (hsu.trans hut)) (by linarith : α + β ≠ 0)).symm
    have hu_nn : 0 ≤ C_Y * (u - s) ^ α :=
      mul_nonneg hCY (Real.rpow_nonneg (sub_nonneg.mpr hsu) _)
    have ht_nn : 0 ≤ C_X * (t - s) ^ β :=
      mul_nonneg hCX (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) _)
    calc |Y u - Y s| * ‖X t - X u‖
        ≤ (C_Y * (u - s) ^ α) * (C_X * (t - u) ^ β) :=
          mul_le_mul h1 h2 (norm_nonneg _) hu_nn
      _ ≤ (C_Y * (t - s) ^ α) * (C_X * (t - s) ^ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hCY) (mul_le_mul_of_nonneg_left h4 hCX)
            (mul_nonneg hCX (Real.rpow_nonneg (sub_nonneg.mpr hut) _))
            (mul_nonneg hCY (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) _))
      _ = C_Y * C_X * ((t - s) ^ α * (t - s) ^ β) := by ring
      _ = C_Y * C_X * (t - s) ^ (α + β) := by rw [hsum_pow]
  exact ⟨hbd, fun s u t has hsu hut htb ↦ sewingGerm_add hbd has hsu hut htb,
    fun s t has hst htb ↦ norm_sewingGerm_sub_le hbd has hst htb⟩

/-- Operator-valued **Young germ** `Ξ(s, t) = Y s (X t - X s)` for `Y : ℝ → F →L[ℝ] E`
and `X : ℝ → F`. -/
def youngGermCLM (Y : ℝ → F →L[ℝ] E) (X : ℝ → F) (s t : ℝ) : E :=
  Y s (X t - X s)

/-- Exact coboundary identity for the operator-valued Young germ. -/
theorem seamDefect_youngGermCLM (Y : ℝ → F →L[ℝ] E) (X : ℝ → F) (s u t : ℝ) :
    seamDefect (youngGermCLM Y X) s u t = -(Y u - Y s) (X t - X u) := by
  unfold seamDefect youngGermCLM
  have h1 : X t - X s = (X t - X u) + (X u - X s) := by abel
  rw [h1, map_add, _root_.sub_apply]
  abel

/-- **Operator-valued Young integral and Young–Loève estimate** for `α`-Hölder
`Y : ℝ → F →L[ℝ] E` and `β`-Hölder `X : ℝ → F` with `α + β > 1`. -/
theorem young_integral_clm_exists_unique [CompleteSpace E]
    {Y : ℝ → F →L[ℝ] E} {X : ℝ → F} {a b α β C_Y C_X : ℝ}
    (hαβ : 1 < α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s‖ ≤ C_Y * (t - s) ^ α)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ C_X * (t - s) ^ β) :
    HasSewingBound (youngGermCLM Y X) a b (α + β) (C_Y * C_X) ∧
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      sewingGerm (youngGermCLM Y X) s t =
        sewingGerm (youngGermCLM Y X) s u + sewingGerm (youngGermCLM Y X) u t) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖sewingGerm (youngGermCLM Y X) s t - Y s (X t - X s)‖ ≤
        (C_Y * C_X / (1 - 2 ^ (1 - (α + β)))) * (t - s) ^ (α + β)) := by
  have hbd : HasSewingBound (youngGermCLM Y X) a b (α + β) (C_Y * C_X) := by
    refine ⟨hαβ, mul_nonneg hCY hCX, fun s u t has hsu hut htb ↦ ?_⟩
    rw [seamDefect_youngGermCLM, norm_neg]
    have h0 : ‖(Y u - Y s) (X t - X u)‖ ≤ ‖Y u - Y s‖ * ‖X t - X u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h1 := hY s u has hsu (hut.trans htb)
    have h2 := hX u t (has.trans hsu) hut htb
    have h3 : (u - s) ^ α ≤ (t - s) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) hα
    have h4 : (t - u) ^ β ≤ (t - s) ^ β :=
      Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) hβ
    have hsum_pow : (t - s) ^ α * (t - s) ^ β = (t - s) ^ (α + β) :=
      (Real.rpow_add' (sub_nonneg.mpr (hsu.trans hut)) (by linarith : α + β ≠ 0)).symm
    have hu_nn : 0 ≤ C_Y * (u - s) ^ α :=
      mul_nonneg hCY (Real.rpow_nonneg (sub_nonneg.mpr hsu) _)
    calc ‖(Y u - Y s) (X t - X u)‖
        ≤ ‖Y u - Y s‖ * ‖X t - X u‖ := h0
      _ ≤ (C_Y * (u - s) ^ α) * (C_X * (t - u) ^ β) :=
          mul_le_mul h1 h2 (norm_nonneg _) hu_nn
      _ ≤ (C_Y * (t - s) ^ α) * (C_X * (t - s) ^ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hCY) (mul_le_mul_of_nonneg_left h4 hCX)
            (mul_nonneg hCX (Real.rpow_nonneg (sub_nonneg.mpr hut) _))
            (mul_nonneg hCY (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) _))
      _ = C_Y * C_X * ((t - s) ^ α * (t - s) ^ β) := by ring
      _ = C_Y * C_X * (t - s) ^ (α + β) := by rw [hsum_pow]
  exact ⟨hbd, fun s u t has hsu hut htb ↦ sewingGerm_add hbd has hsu hut htb,
    fun s t has hst htb ↦ norm_sewingGerm_sub_le hbd has hst htb⟩

end YoungIntegral

end OptimizationDynamics.Foundations.Analysis

