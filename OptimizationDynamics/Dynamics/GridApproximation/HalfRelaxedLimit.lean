/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GridApproximation.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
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
# Half-relaxed limits of stable grid families

The envelopes are defined on a fixed closed time–space horizon. Stability and
density give semicontinuity, recovery at strict contact points and uniform
eventual bounds on compact sets.
-/

@[expose] public section

namespace OptimizationDynamics.GridApproximation

open Set Filter Topology

open PDE.Viscosity

section Relaxed

/-- The bounds `y` that eventually dominate the grid values `V j n k` near `(t, c)`: for some
level `J` and radius `δ > 0`, `V j n k ≤ y` at all grid points `(n h_j, q j k)` of level
`j ≥ J` in `[0,T] × [a,b]` within `δ` of `(t,c)` in each coordinate. -/
def relaxedUpperSet (N : ℕ → ℕ) (q : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (T : ℝ)
    (V : ℕ → ℕ → ℕ → ℝ) (t c : ℝ) : Set ℝ :=
  {y | ∃ J : ℕ, ∃ δ > 0, ∀ j n k : ℕ, J ≤ j → (n : ℝ) * h j ≤ T → k ≤ N j →
    |(n : ℝ) * h j - t| < δ → |q j k - c| < δ → V j n k ≤ y}

/-- **The upper half-relaxed limit** `u⁺(t,c) = lim sup V j n k` as `j → ∞` and
`(n h_j, q j k) → (t,c)` within `[0,T] × [a,b]` (Barles–Souganidis), defined as the infimum of
the eventual upper bounds `relaxedUpperSet`. -/
noncomputable def relaxedUpper (N : ℕ → ℕ) (q : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (T : ℝ)
    (V : ℕ → ℕ → ℕ → ℝ) (t c : ℝ) : ℝ :=
  sInf (relaxedUpperSet N q h T V t c)

/-- **The lower half-relaxed limit** `u⁻ = lim inf V = −lim sup (−V)`. -/
noncomputable def relaxedLower (N : ℕ → ℕ) (q : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (T : ℝ)
    (V : ℕ → ℕ → ℕ → ℝ) (t c : ℝ) : ℝ :=
  -relaxedUpper N q h T (fun j n k ↦ -V j n k) t c

variable {a b : ℝ} {N : ℕ → ℕ} {q : ℕ → ℕ → ℝ} {h : ℕ → ℝ} {T R : ℝ} {V : ℕ → ℕ → ℕ → ℝ}

/-- The bound `R` of the grid values is an eventual upper bound. -/
theorem relaxedUpperSet_nonempty
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) (t c : ℝ) :
    (relaxedUpperSet N q h T V t c).Nonempty :=
  ⟨R, 0, 1, one_pos, fun j n k _ hn hk _ _ ↦ (le_abs_self _).trans (hV j n k hn hk)⟩

/-- At points of the box the eventual upper bounds are `≥ −R`. -/
theorem relaxedUpperSet_bddBelow (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) {t c : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc a b) :
    BddBelow (relaxedUpperSet N q h T V t c) := by
  refine ⟨-R, fun y ⟨J, δ, hδ, hJ⟩ ↦ ?_⟩
  obtain ⟨j, n, k, hj, hn, hk, h1, h2⟩ := hg.exists_near ht hc J hδ
  have h3 := hJ j n k hj hn hk h1 h2
  have h4 := neg_abs_le (V j n k)
  have h5 := hV j n k hn hk
  linarith

/-- An eventual upper bound bounds `u⁺`. -/
theorem relaxedUpper_le (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) {t c y : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc a b) (J : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hJ : ∀ j n k : ℕ, J ≤ j → (n : ℝ) * h j ≤ T → k ≤ N j →
      |(n : ℝ) * h j - t| < δ → |q j k - c| < δ → V j n k ≤ y) :
    relaxedUpper N q h T V t c ≤ y :=
  csInf_le (relaxedUpperSet_bddBelow hg hV ht hc) ⟨J, δ, hδ, hJ⟩

/-- **Above `u⁺` the grid values are eventually smaller.** -/
theorem relaxedUpper_lt (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R)
    {t c y : ℝ} (hy : relaxedUpper N q h T V t c < y) :
    ∃ J : ℕ, ∃ δ > 0, ∀ j n k : ℕ, J ≤ j → (n : ℝ) * h j ≤ T → k ≤ N j →
      |(n : ℝ) * h j - t| < δ → |q j k - c| < δ → V j n k < y := by
  obtain ⟨y', ⟨J, δ, hδ, hJ⟩, hy'⟩ := exists_lt_of_csInf_lt (relaxedUpperSet_nonempty hV t c) hy
  exact ⟨J, δ, hδ, fun j n k hj hn hk h1 h2 ↦ (hJ j n k hj hn hk h1 h2).trans_lt hy'⟩

/-- **Below `u⁺` the grid values are frequently larger**: at every level and radius there is a
grid point where they exceed the given value. -/
theorem exists_lt_of_lt_relaxedUpper (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) {t c y : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc a b) (hy : y < relaxedUpper N q h T V t c)
    (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j n k : ℕ, J ≤ j ∧ (n : ℝ) * h j ≤ T ∧ k ≤ N j ∧ |(n : ℝ) * h j - t| < δ ∧
      |q j k - c| < δ ∧ y < V j n k := by
  by_contra hcon
  push Not at hcon
  exact absurd (relaxedUpper_le hg hV ht hc J hδ hcon) (not_le.2 hy)

/-- **Upper bounds pass to `u⁺`**: if `V ≤ g` at the grid points and `g` is continuous within
the box at `(t,c)`, then `u⁺(t,c) ≤ g(t,c)`. -/
theorem relaxedUpper_le_of_le (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) {t c : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc a b) {g : ℝ × ℝ → ℝ}
    (hgc : ContinuousWithinAt g (strip T a b) (t, c))
    (hle : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → V j n k ≤ g ((n : ℝ) * h j, q j k)) :
    relaxedUpper N q h T V t c ≤ g (t, c) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 hgc (ε / 2) (by positivity)
  have := relaxedUpper_le hg hV ht hc (y := g (t, c) + ε / 2) 0 hδ
    (fun j n k _ hn hk h1 h2 ↦ by
      have hd := hδg (hg.mem_box hn hk) (dist_pair_lt h1 h2)
      rw [Real.dist_eq] at hd
      linarith [hle j n k hn hk, (abs_lt.1 hd).2])
  linarith

/-- **`u⁻ ≤ u⁺` on the box**: an eventual upper bound of `V` and one of `−V` hold
simultaneously at some grid point near `(t,c)`. -/
theorem relaxedLower_le_relaxedUpper (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) {t c : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc a b) :
    relaxedLower N q h T V t c ≤ relaxedUpper N q h T V t c := by
  have hneg : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |-V j n k| ≤ R :=
    fun j n k hn hk ↦ by rw [abs_neg]; exact hV j n k hn hk
  unfold relaxedLower relaxedUpper
  rw [neg_le]
  refine le_csInf (relaxedUpperSet_nonempty hneg t c) fun y' ⟨J', δ', hδ', hJ'⟩ ↦ ?_
  rw [neg_le]
  refine le_csInf (relaxedUpperSet_nonempty hV t c) fun y ⟨J, δ, hδ, hJ⟩ ↦ ?_
  obtain ⟨j, n, k, hj, hn, hk, h1, h2⟩ := hg.exists_near ht hc (max J J') (lt_min hδ hδ')
  have h3 := hJ j n k (le_of_max_le_left hj) hn hk (h1.trans_le (min_le_left _ _))
    (h2.trans_le (min_le_left _ _))
  have h4 := hJ' j n k (le_of_max_le_right hj) hn hk (h1.trans_le (min_le_right _ _))
    (h2.trans_le (min_le_right _ _))
  simp only at h4
  linarith

/-- **`u⁺` is upper semicontinuous on the box.** -/
theorem relaxedUpper_upperSemicontinuousOn (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) :
    UpperSemicontinuousOn (fun z : ℝ × ℝ ↦ relaxedUpper N q h T V z.1 z.2)
      (strip T a b) := by
  intro z _ y hy
  obtain ⟨y', hy'1, hy'2⟩ := exists_between hy
  obtain ⟨J, δ, hδ, hJ⟩ := relaxedUpper_lt hV hy'1
  filter_upwards [inter_mem_nhdsWithin (strip T a b)
    (Metric.ball_mem_nhds z (half_pos hδ))] with z' hz'
  obtain ⟨hz'box, hz'ball⟩ := hz'
  have hd := abs_lt_of_dist_pair_lt (a := z'.1) (b := z'.2) (t := z.1) (c := z.2) hz'ball
  have := relaxedUpper_le hg hV hz'box.1 hz'box.2 J (half_pos hδ)
    (fun j n k hj hn hk h1 h2 ↦ (hJ j n k hj hn hk
      (by linarith [abs_sub_le ((n : ℝ) * h j) z'.1 z.1, hd.1])
      (by linarith [abs_sub_le (q j k) z'.2 z.2, hd.2])).le)
  change relaxedUpper N q h T V z'.1 z'.2 < y
  linarith

/-- **Uniform eventual bound on compact sets.**  If `u⁺ − f < C` on a compact subset `K` of the
box (`f` continuous on the box), then for all large levels `V − f < C` at every grid point
in `K`.  (Finite subcover of the neighbourhoods given by `relaxedUpper_lt`.) -/
theorem relaxedUpper_uniform (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKbox : K ⊆ strip T a b) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (strip T a b)) {C : ℝ}
    (hlt : ∀ z ∈ K, relaxedUpper N q h T V z.1 z.2 - f z < C) :
    ∃ J : ℕ, ∀ j n k : ℕ, J ≤ j → (n : ℝ) * h j ≤ T → k ≤ N j →
      ((n : ℝ) * h j, q j k) ∈ K → V j n k - f ((n : ℝ) * h j, q j k) < C := by
  have hloc : ∀ z ∈ K, ∃ J : ℕ, ∃ δ > 0, ∀ j n k : ℕ, J ≤ j → (n : ℝ) * h j ≤ T → k ≤ N j →
      dist ((n : ℝ) * h j, q j k) z < δ → V j n k - f ((n : ℝ) * h j, q j k) < C := by
    intro z hz
    set g := C - (relaxedUpper N q h T V z.1 z.2 - f z) with hgdef
    have hg0 : 0 < g := by linarith [hlt z hz]
    obtain ⟨J, δ₁, hδ₁, hJ⟩ := relaxedUpper_lt (q := q) hV (t := z.1) (c := z.2)
      (y := relaxedUpper N q h T V z.1 z.2 + g / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hf₂⟩ :=
      Metric.continuousWithinAt_iff.1 (hf z (hKbox hz)) (g / 2) (by positivity)
    refine ⟨J, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun j n k hj hn hk hd ↦ ?_⟩
    have h12 := abs_lt_of_dist_pair_lt (t := z.1) (c := z.2) (hd.trans_le (min_le_left _ _))
    have hV' := hJ j n k hj hn hk h12.1 h12.2
    have hf' := hf₂ (hg.mem_box hn hk) (hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hf'
    linarith [(abs_lt.1 hf').1]
  choose! J δ hδ hJ using hloc
  obtain ⟨s, hsK, hcover⟩ := hK.elim_nhds_subcover (fun z ↦ Metric.ball z (δ z))
    (fun z hz ↦ Metric.ball_mem_nhds z (hδ z hz))
  refine ⟨s.sup J, fun j n k hj hn hk hP ↦ ?_⟩
  obtain ⟨z, hzs, hzball⟩ := mem_iUnion₂.1 (hcover hP)
  exact hJ z (hsK z hzs) j n k ((Finset.le_sup hzs).trans hj) hn hk hzball

/-- **`u⁻` is lower semicontinuous on the box.** -/
theorem relaxedLower_lowerSemicontinuousOn (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) :
    LowerSemicontinuousOn (fun z : ℝ × ℝ ↦ relaxedLower N q h T V z.1 z.2)
      (strip T a b) := by
  have husc := relaxedUpper_upperSemicontinuousOn (V := fun j n k ↦ -V j n k) hg
    (fun j n k hn hk ↦ by rw [abs_neg]; exact hV j n k hn hk)
  intro z hz y hy
  have hy' : relaxedUpper N q h T (fun j n k ↦ -V j n k) z.1 z.2 < -y := by
    simp only [relaxedLower] at hy
    linarith
  filter_upwards [husc z hz (-y) hy'] with z' hz'
  simp only [relaxedLower]
  linarith

/-- **Discrete maximisers near a strict maximum** (the compactness step of Barles–Souganidis).
Let `ψ` be continuous and let `u⁺ − ψ` have a strict maximum on the box at `z₀ = (t₀, c₀)`,
quantified by `u⁺(z) − ψ(z) + dist(z, z₀)² ≤ u⁺(z₀) − ψ(z₀)`.  Then for every `δ > 0` and every
level `J` there is a level `j ≥ J` and a maximiser `(n, k)` of `V j · · − ψ` over the whole
discrete box of level `j` whose grid point lies within `δ` of `z₀` and whose value lies within
`δ` of `u⁺(z₀)`. -/
theorem exists_relaxedUpper_argmax (hg : IsRefiningGrid a b N q h)
    (hV : ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R) {ψ : ℝ × ℝ → ℝ}
    (hψ : Continuous ψ) {t₀ c₀ : ℝ} (hz₀ : ((t₀, c₀) : ℝ × ℝ) ∈ strip T a b)
    (hstrict : ∀ z ∈ strip T a b, relaxedUpper N q h T V z.1 z.2 - ψ z + dist z (t₀, c₀) ^ 2
      ≤ relaxedUpper N q h T V t₀ c₀ - ψ (t₀, c₀))
    {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ∃ j n k : ℕ, J ≤ j ∧ (n : ℝ) * h j ≤ T ∧ k ≤ N j ∧ |(n : ℝ) * h j - t₀| < δ ∧
      |q j k - c₀| < δ ∧ |V j n k - relaxedUpper N q h T V t₀ c₀| < δ ∧
      ∀ n' k' : ℕ, (n' : ℝ) * h j ≤ T → k' ≤ N j →
        V j n' k' - ψ ((n' : ℝ) * h j, q j k') ≤ V j n k - ψ ((n : ℝ) * h j, q j k) := by
  set U := relaxedUpper N q h T V t₀ c₀ with hU
  set γ := δ / 4 with hγ
  have hγ0 : 0 < γ := by positivity
  -- eventual upper bound near `z₀`
  obtain ⟨J₂, δ₂, hδ₂, hJ₂⟩ := relaxedUpper_lt (q := q) hV (t := t₀) (c := c₀) (y := U + γ)
    (by linarith)
  -- continuity of `ψ` at `z₀`
  obtain ⟨δ₃, hδ₃, hψ₃⟩ := Metric.continuousAt_iff.1 (hψ.continuousAt (x := (t₀, c₀))) γ hγ0
  set r := min (min δ δ₂) δ₃ / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < min (min δ δ₂) δ₃ := lt_min (lt_min hδ hδ₂) hδ₃
    positivity
  have hrδ : r < δ := by
    have : min (min δ δ₂) δ₃ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hrδ₂ : r < δ₂ := by
    have : min (min δ δ₂) δ₃ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hrδ₃ : r < δ₃ := by
    have : min (min δ δ₂) δ₃ ≤ δ₃ := min_le_right _ _
    linarith
  set θ := min (r ^ 2) γ with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) hγ0
  have hθγ : θ ≤ γ := min_le_right _ _
  -- away from `z₀` the grid values stay below `U − ψ(z₀) − θ/2 + ψ`
  set K := strip T a b ∩ {z | r ≤ dist z (t₀, c₀)} with hK
  have hKc : IsCompact K := (isCompact_strip T a b).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hfar : ∀ z ∈ K, relaxedUpper N q h T V z.1 z.2 - ψ z < U - ψ (t₀, c₀) - θ / 2 := by
    intro z hz
    have h1 := hstrict z hz.1
    have h2 : r ^ 2 ≤ dist z (t₀, c₀) ^ 2 := pow_le_pow_left₀ hr0.le hz.2 2
    have h3 : θ ≤ r ^ 2 := min_le_left _ _
    linarith
  obtain ⟨J₁, hJ₁⟩ := relaxedUpper_uniform hg hV hKc inter_subset_left hψ.continuousOn hfar
  -- a grid point near `z₀` with a large value
  obtain ⟨δ₄, hδ₄, hψ₄⟩ :=
    Metric.continuousAt_iff.1 (hψ.continuousAt (x := (t₀, c₀))) (θ / 4) (by positivity)
  obtain ⟨j, n₀, k₀, hj, hn₀, hk₀, h1, h2, hV₀⟩ := exists_lt_of_lt_relaxedUpper hg hV hz₀.1 hz₀.2
    (y := U - θ / 4) (by linarith) (max J (max J₁ J₂)) (lt_min hr0 hδ₄)
  have hψP₀ := hψ₄ (dist_pair_lt (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)))
  rw [Real.dist_eq] at hψP₀
  -- the maximiser at level `j`
  obtain ⟨n, k, hn, hk, hmax⟩ := exists_grid_argmax (M := N j) (hg.step_pos j)
    (hz₀.1.1.trans hz₀.1.2) (fun n k ↦ V j n k - ψ ((n : ℝ) * h j, q j k))
  have hge := hmax n₀ k₀ hn₀ hk₀
  have hjJ : J ≤ j := (le_max_left _ _).trans hj
  have hjJ₁ : J₁ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have hjJ₂ : J₂ ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  have hnear : dist ((n : ℝ) * h j, q j k) (t₀, c₀) < r := by
    by_contra hcon
    push Not at hcon
    have := hJ₁ j n k hjJ₁ hn hk ⟨hg.mem_box hn hk, hcon⟩
    linarith [(abs_lt.1 hψP₀).2]
  have hab := abs_lt_of_dist_pair_lt hnear
  have hup := hJ₂ j n k hjJ₂ hn hk (hab.1.trans hrδ₂) (hab.2.trans hrδ₂)
  have hψP := hψ₃ (hnear.trans hrδ₃)
  rw [Real.dist_eq] at hψP
  refine ⟨j, n, k, hjJ, hn, hk, hab.1.trans hrδ, hab.2.trans hrδ, ?_, hmax⟩
  rw [abs_lt]
  constructor
  · linarith [(abs_lt.1 hψP₀).2, (abs_lt.1 hψP).1]
  · linarith

end Relaxed

section ContactSequences

/-- A sequence within `1/(i+1)` of `a₀` tends to `a₀`. -/
theorem tendsto_of_abs_sub_lt_one_div {a : ℕ → ℝ} {a₀ : ℝ}
    (h : ∀ i : ℕ, |a i - a₀| < 1 / ((i : ℝ) + 1)) : Tendsto a atTop (𝓝 a₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ by rw [Real.norm_eq_abs]; exact (h i).le) tendsto_one_div_add_atTop_nhds_zero_nat

end ContactSequences

section RelaxedLimits

/-- **Penalised test functions.**  Adding `a ((s − t₀)² + (y − c₀)²)` to a test function keeps
it a test function, with partial derivatives `φ_t + 2a (s − t₀)` and `φ_c + 2a (y − c₀)`. -/
theorem testFun_add_penalty {φ φt φc : ℝ → ℝ → ℝ}
    (hφt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s)
    (hφc : ∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x)
    (hφtc : Continuous (fun z : ℝ × ℝ ↦ φt z.1 z.2))
    (hφcc : Continuous (fun z : ℝ × ℝ ↦ φc z.1 z.2)) (a t₀ c₀ : ℝ) :
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x + a * ((σ - t₀) ^ 2 + (x - c₀) ^ 2))
      (φt s x + a * (2 * (s - t₀))) s) ∧
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y + a * ((s - t₀) ^ 2 + (y - c₀) ^ 2))
      (φc s x + a * (2 * (x - c₀))) x) ∧
    Continuous (fun z : ℝ × ℝ ↦ φt z.1 z.2 + a * (2 * (z.1 - t₀))) ∧
    Continuous (fun z : ℝ × ℝ ↦ φc z.1 z.2 + a * (2 * (z.2 - c₀))) := by
  refine ⟨fun s x ↦ ?_, fun s x ↦ ?_, hφtc.add (by fun_prop), hφcc.add (by fun_prop)⟩
  · have h1 : HasDerivAt (fun σ : ℝ ↦ (σ - t₀) ^ 2 + (x - c₀) ^ 2) (2 * (s - t₀)) s := by
      have := (((hasDerivAt_id s).sub_const t₀).pow 2).add_const ((x - c₀) ^ 2)
      simpa using this
    exact (hφt s x).add (h1.const_mul a)
  · have h1 : HasDerivAt (fun y : ℝ ↦ (s - t₀) ^ 2 + (y - c₀) ^ 2) (2 * (x - c₀)) x := by
      have := (((hasDerivAt_id x).sub_const c₀).pow 2).const_add ((s - t₀) ^ 2)
      simpa using this
    exact (hφc s x).add (h1.const_mul a)

/-- The squared distance in `ℝ × ℝ` is at most the sum of the squared coordinate distances. -/
theorem dist_sq_le_penalty (z : ℝ × ℝ) (t₀ c₀ : ℝ) :
    dist z (t₀, c₀) ^ 2 ≤ (z.1 - t₀) ^ 2 + (z.2 - c₀) ^ 2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases le_total |z.1 - t₀| |z.2 - c₀| with hle | hle
  · rw [max_eq_right hle, sq_abs]
    nlinarith [sq_nonneg (z.1 - t₀)]
  · rw [max_eq_left hle, sq_abs]
    nlinarith [sq_nonneg (z.2 - c₀)]

end RelaxedLimits

end OptimizationDynamics.GridApproximation
