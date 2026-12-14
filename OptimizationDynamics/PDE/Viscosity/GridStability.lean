/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GridApproximation.HalfRelaxedLimit
public import OptimizationDynamics.Dynamics.GridApproximation.MonotoneScheme
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Half-relaxed-limit stability for monotone schemes

For first-order equations on a time–space strip, monotonicity and
consistency give the viscosity inequalities for the half-relaxed limits.
Comparison and the relevant boundary data then give uniform convergence
on the grid nodes. See [barlessouganidis1991].
-/

public section

namespace OptimizationDynamics.GridApproximation

open Set Filter Topology PDE.Viscosity

variable {a b T : ℝ} {N : ℕ → ℕ} {q : ℕ → ℕ → ℝ} {h : ℕ → ℝ}
  {V : ℕ → ℕ → ℕ → ℝ} {H : ℝ → ℝ → ℝ → ℝ} {step : ℕ → (ℕ → ℝ) → ℕ → ℝ}

private theorem subsolution_test_of_strict_contact
    (hg : IsRefiningGrid a b N q h) {R : ℝ}
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R)
    (hm : IsMonotoneStep N step) (hc : IsConsistentOn H (Ioc 0 T) (Ico a b) N q h step)
    (hstep : ∀ j n k, k ≤ N j → V j (n + 1) k = step j (V j n) k)
    {φ φt φx : ℝ → ℝ → ℝ}
    (hφt : ∀ s x, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s)
    (hφx : ∀ s x, HasDerivAt (fun y ↦ φ s y) (φx s x) x)
    (hφtc : Continuous (fun z : ℝ × ℝ ↦ φt z.1 z.2))
    (hφxc : Continuous (fun z : ℝ × ℝ ↦ φx z.1 z.2))
    {t x : ℝ} (ht : t ∈ Ioc 0 T) (hx : x ∈ Ico a b)
    (hstrict : ∀ z ∈ strip T a b,
      relaxedUpper N q h T V z.1 z.2 - φ z.1 z.2 + dist z (t, x) ^ 2 ≤
        relaxedUpper N q h T V t x - φ t x) :
    φt t x + H x (relaxedUpper N q h T V t x) (φx t x) ≤ 0 := by
  let U := relaxedUpper N q h T V t x
  have hz : (t, x) ∈ strip T a b := ⟨⟨ht.1.le, ht.2⟩, ⟨hx.1, hx.2.le⟩⟩
  have hφ := testFun_continuous hφt hφx hφtc hφxc
  have hex (i : ℕ) := exists_relaxedUpper_argmax hg hV hφ hz hstrict
    (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity) i
  choose j n k hj htime hk htn hxn hval hmax using hex
  have htl := tendsto_of_abs_sub_lt_one_div htn
  have hxl := tendsto_of_abs_sub_lt_one_div hxn
  have hvl : Tendsto (fun i ↦ V (j i) (n i) (k i)) atTop (𝓝 U) :=
    tendsto_of_abs_sub_lt_one_div hval
  let shift (i : ℕ) := V (j i) (n i) (k i) - φ (n i * h (j i)) (q (j i) (k i))
  have hs : Tendsto shift atTop (𝓝 (U - φ t x)) :=
    hvl.sub ((hφ.tendsto (t, x)).comp (htl.prodMk_nhds hxl))
  have hn : ∀ᶠ i in atTop, 0 < n i := by
    filter_upwards [htl.eventually_const_lt ht.1] with i hi
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hi
  have hlim := hc φ φt φx hφt hφx hφtc hφxc t ht x hx (U - φ t x) j n k shift
    (tendsto_atTop_mono hj tendsto_id)
    (hn.and (Eventually.of_forall hk)) htl hxl hs
  have hres : ∀ᶠ i in atTop, testResidual q h step φ (shift i) (j i) (n i) (k i) ≤ 0 := by
    filter_upwards [hn] with i hi
    have hprev : ∀ l ≤ N (j i), V (j i) (n i - 1) l ≤
        φ ((n i - 1 : ℕ) * h (j i)) (q (j i) l) + shift i := by
      intro l hl
      have hle : ((n i - 1 : ℕ) : ℝ) * h (j i) ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (n i) 1)
          (hg.step_pos (j i)).le).trans (htime i)
      have := hmax i (n i - 1) l hle hl
      dsimp [shift]
      linarith
    have hineq := hm (j i) hprev (k i) (hk i)
    rw [← hstep (j i) (n i - 1) (k i) (hk i), Nat.sub_add_cancel hi] at hineq
    apply div_nonpos_of_nonpos_of_nonneg ?_ (hg.step_pos (j i)).le
    dsimp [shift]
    linarith
  simpa [U] using le_of_tendsto hlim hres

/-- A stable, monotone and consistent one-step scheme has a viscosity subsolution as its
upper half-relaxed limit. This is the first-order time-marching case of the
half-relaxed-limit subsolution argument in [barlessouganidis1991]. -/
@[cite barlessouganidis1991 "Theorem 2.1, upper half-relaxed limit" (relation := specializes)]
theorem upperHalfRelaxedLimit_isSubsolution
    (hg : IsRefiningGrid a b N q h) (hV : IsStable N h T V)
    (hm : IsMonotoneStep N step) (hc : IsConsistentOn H (Ioc 0 T) (Ico a b) N q h step)
    (hstep : ∀ j n k, k ≤ N j → V j (n + 1) k = step j (V j n) k) :
    IsStripSubsolution H T a b (relaxedUpper N q h T V) := by
  obtain ⟨R, hR⟩ := hV
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  obtain ⟨hψt, hψx, hψtc, hψxc⟩ := testFun_add_penalty hφt hφx hφtc hφxc 1 t x
  have h := subsolution_test_of_strict_contact hg hR hm hc hstep hψt hψx hψtc hψxc ht hx ?_
  · simpa using h
  · intro z hz
    have hmz := hmax hz
    change relaxedUpper N q h T V z.1 z.2 - φ z.1 z.2 ≤
      relaxedUpper N q h T V t x - φ t x at hmz
    have hpen := dist_sq_le_penalty z t x
    simp
    linarith

/-- The lower half-relaxed limit satisfies the supersolution inequality, by applying the
upper-limit argument to the sign-reversed scheme and equation. See [barlessouganidis1991]. -/
@[cite barlessouganidis1991 "Theorem 2.1, lower half-relaxed limit" (relation := specializes)]
theorem lowerHalfRelaxedLimit_isSupersolution
    (hg : IsRefiningGrid a b N q h) (hV : IsStable N h T V)
    (hm : IsMonotoneStep N step) (hc : IsConsistentOn H (Ioc 0 T) (Ico a b) N q h step)
    (hstep : ∀ j n k, k ≤ N j → V j (n + 1) k = step j (V j n) k) :
    IsStripSupersolution H T a b (relaxedLower N q h T V) := by
  let W := fun j n k ↦ -V j n k
  let S (j : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ := -step j (fun l ↦ -v l) k
  let F := fun c z p ↦ -H c (-z) (-p)
  have hW : IsStable N h T W := by
    obtain ⟨R, hR⟩ := hV
    exact ⟨R, fun j n k hn hk ↦ by simpa [W] using hR j n k hn hk⟩
  have hmono : IsMonotoneStep N S := by
    intro j u v huv k hk
    exact neg_le_neg (hm j (fun l hl ↦ neg_le_neg (huv l hl)) k hk)
  have hcons : IsConsistentOn F (Ioc 0 T) (Ico a b) N q h S := by
    intro φ φt φx hφt hφx hφtc hφxc t ht x hx d j n k shift hj hnk htl hxl hs
    have hh := hc (fun t x ↦ -φ t x) (fun t x ↦ -φt t x) (fun t x ↦ -φx t x)
      (fun s y ↦ (hφt s y).neg) (fun s y ↦ (hφx s y).neg) hφtc.neg hφxc.neg
      t ht x hx (-d) j n k (fun i ↦ -shift i) hj hnk htl hxl hs.neg
    have hh' := hh.neg
    convert hh' using 1
    · funext i
      unfold testResidual S
      simp only [← neg_add, ← neg_div]
      ring
    · dsimp [F]
      ring_nf
  have hupdate (j n k : ℕ) (hk : k ≤ N j) : W j (n + 1) k = S j (W j n) k := by
    simp [W, S, hstep j n k hk]
  have hu := upperHalfRelaxedLimit_isSubsolution hg hW hmono hcons hupdate
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  have hmax : IsMaxOn
      (fun z : ℝ × ℝ ↦ relaxedUpper N q h T W z.1 z.2 - (-φ z.1 z.2)) (strip T a b) (t, x) := by
    intro z hz
    have hh := hmin hz
    change -relaxedUpper N q h T W t x - φ t x ≤
      -relaxedUpper N q h T W z.1 z.2 - φ z.1 z.2 at hh
    change relaxedUpper N q h T W z.1 z.2 - (-φ z.1 z.2) ≤
      relaxedUpper N q h T W t x - (-φ t x)
    linarith
  have hh := hu (fun t x ↦ -φ t x) (fun t x ↦ -φt t x) (fun t x ↦ -φx t x)
    t x ht hx (fun s c ↦ (hφt s c).neg) (fun s c ↦ (hφx s c).neg) hφtc.neg hφxc.neg hmax
  simp only [F, neg_neg] at hh
  change 0 ≤ φt t x + H x (-relaxedUpper N q h T W t x) (φx t x)
  linarith

/-- Uniform convergence on grid nodes once the two half-relaxed limits are ordered by
comparison. This compactness step also applies to schemes for singular equations for
which consistency must be shown separately at the admissible contacts. -/
theorem tendstoUniformlyOn_grid_of_relaxed_comparison
    (hg : IsRefiningGrid a b N q h) (hV : IsStable N h T V)
    (hcomp : ∀ z ∈ strip T a b,
      relaxedUpper N q h T V z.1 z.2 ≤ relaxedLower N q h T V z.1 z.2) :
    ContinuousOn (fun z : ℝ × ℝ ↦ relaxedUpper N q h T V z.1 z.2) (strip T a b) ∧
    ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j →
      |V j n k - relaxedUpper N q h T V (n * h j) (q j k)| < ε := by
  obtain ⟨R, hR⟩ := hV
  let u := relaxedUpper N q h T V
  have heq : ∀ z ∈ strip T a b, u z.1 z.2 = relaxedLower N q h T V z.1 z.2 := by
    intro z hz
    exact le_antisymm (hcomp z hz) (relaxedLower_le_relaxedUpper hg hR hz.1 hz.2)
  have huc : ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2) (strip T a b) := by
    rw [continuousOn_iff_lower_upperSemicontinuousOn]
    refine ⟨?_, relaxedUpper_upperSemicontinuousOn hg hR⟩
    intro z hz
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq
      ((relaxedLower_lowerSemicontinuousOn hg hR) z hz) hz
      (eventually_nhdsWithin_of_forall fun z' hz' ↦ (heq z' hz').symm)
  refine ⟨huc, fun ε hε ↦ ?_⟩
  obtain ⟨J₁, hJ₁⟩ := relaxedUpper_uniform hg hR (isCompact_strip T a b)
    subset_rfl huc (C := ε) (fun z _ ↦ by simpa [u] using hε)
  have hnR : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |-V j n k| ≤ R :=
    fun j n k hn hk ↦ by simpa using hR j n k hn hk
  obtain ⟨J₂, hJ₂⟩ := relaxedUpper_uniform hg hnR (isCompact_strip T a b)
    subset_rfl huc.neg (C := ε) (fun z hz ↦ by
      have hh := heq z hz
      change u z.1 z.2 = -relaxedUpper N q h T (fun j n k ↦ -V j n k) z.1 z.2 at hh
      change relaxedUpper N q h T (fun j n k ↦ -V j n k) z.1 z.2 - -u z.1 z.2 < ε
      linarith)
  refine ⟨max J₁ J₂, fun j hj n k hn hk ↦ ?_⟩
  have hx := hg.mem_box hn hk
  have h1 := hJ₁ j n k ((le_max_left _ _).trans hj) hn hk hx
  have h2 := hJ₂ j n k ((le_max_right _ _).trans hj) hn hk hx
  change -V j n k - -u (n * h j) (q j k) < ε at h2
  change |V j n k - u (n * h j) (q j k)| < ε
  rw [abs_lt]
  exact ⟨by linarith, h1⟩

end OptimizationDynamics.GridApproximation
