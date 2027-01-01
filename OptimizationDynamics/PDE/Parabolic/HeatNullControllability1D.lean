/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance

/-!
# 1D Dirichlet heat semigroup, exponential-mode uniqueness, and Lebeau–Robbiano null controllability

On the Dirichlet sine-mode space `HeatState1D := lp (fun _ : ℕ ↦ ℝ) 2` for `u_t - u_xx = 0`
on `(0, π)` (eigenvalues `λ_k = (k + 1)²`):

1. **Analytic contraction semigroup `heatGroup1D`**:
   - `heatGroup1D_zero`, `heatGroup1D_add`: exact semigroup law on `[0, ∞)`.
   - `heatGroup1D_norm_le`: sharp exponential decay `‖S(t) a‖ ≤ exp(-t) * ‖a‖`.
   - `heatGroup1D_high_mode_decay`: sharp high-frequency damping
     `∑_{k ≥ N} (S(t) a k)² ≤ exp(-2 (N + 1)² t) * ‖a‖²`.
2. **Exact asymptotic mode-peeling uniqueness (infinite-horizon approximate observability)**:
   - `eq_zero_of_heat_exp_series_eq_zero`: if `∑' k, c k * exp(-(k + 1)² t) = 0` for all
     `t > 0` with `∑' |c k| < ∞`, then `c k = 0` for every `k : ℕ`.
   - `heat1D_boundary_trace_unique`: if the Dirichlet heat boundary normal-derivative trace
     `u_x(t, 0) = ∑' k, (k + 1) * a k * exp(-(k + 1)² t)` vanishes for all `t > 0`
     (with `∑' (k + 1) |a k| < ∞`), then `a = 0`.
3. **Lebeau–Robbiano (1995) telescoping null-controllability strategy**:
   - `lebeauRobbiano_time_sum_eq`: geometric block times `τ_j = (T / 4) * (1 / 2)^j` satisfy
     `∑' j, 2 * τ_j = T` for ANY prescribed horizon `T > 0`.
   - `lebeauRobbiano_null_controllability`: given any spectral-inequality-controlled parabolic
     system on `(τ_j, Λ_j)` with `Λ_j = A * 4^j` and `log C₀ < A * T / 2 - 2 * C₁ * √A`, proves
     super-exponential convergence `e_j ≤ exp(-μ * (2^j - 1)) * e_0 → 0` and finite total control
     energy `∑' j, u_j ≤ C₀ * exp(μ) / (1 - exp(M - μ)) * e_0`.
   - `exists_lebeauRobbiano_param`: for any `C₀ ≥ 1`, `C₁ ≥ 0`, and arbitrarily small `T > 0`,
     there exists an admissible `A > 0`.

## References

* [pazy1983] and [lions1979] provide parabolic semigroup and control context.
* Canonical sources for the Lebeau–Robbiano method (`lebeau1995`, `tucsnak2009`, `coron2007`,
  `zuazua2007`) are pending addition to `docs/references.bib`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.PDE.Parabolic

/-- Real `ℓ²(ℕ)` state space for the 1D Dirichlet heat equation `u_t - u_xx = 0` on `(0, π)`
in orthonormal Fourier sine coordinates (`λ_k = (k + 1)²`). -/
abbrev HeatState1D := lp (fun _ : ℕ ↦ ℝ) 2

/-- Squared `ℓ²` norm identity `‖a‖² = ∑' k, (a k)²`. -/
theorem heatState1D_norm_sq_eq_tsum (a : HeatState1D) :
    ‖a‖ ^ 2 = ∑' k : ℕ, (a k) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) a
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma summable_sq_heat (a : HeatState1D) : Summable (fun k : ℕ ↦ (a k) ^ 2) := by
  have h := (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma memℓp_two_heat_of_norm_le {f : ℕ → ℝ} {a : HeatState1D}
    (h : ∀ k, ‖f k‖ ≤ ‖a k‖) : Memℓp f 2 := by
  refine memℓp_gen ?_
  have ha := (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine ha.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  exact Real.rpow_le_rpow (norm_nonneg _) (h k) (by norm_num)

/-- Underlying function of the 1D Dirichlet heat semigroup on `ℓ²(ℕ; ℝ)`. -/
def heatGroupFun (t : ℝ) (ht : 0 ≤ t) (a : HeatState1D) : HeatState1D :=
  ⟨fun k ↦ Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) * a k,
    memℓp_two_heat_of_norm_le (a := a) fun k ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))⟩

theorem heatGroupFun_norm_le {t : ℝ} (ht : 0 ≤ t) (a : HeatState1D) :
    ‖heatGroupFun t ht a‖ ≤ Real.exp (-t) * ‖a‖ := by
  have hsq : ‖heatGroupFun t ht a‖ ^ 2 ≤ (Real.exp (-t) * ‖a‖) ^ 2 := by
    rw [mul_pow, heatState1D_norm_sq_eq_tsum, heatState1D_norm_sq_eq_tsum, ← tsum_mul_left]
    have hs_a := summable_sq_heat a
    have hs_rhs : Summable (fun k : ℕ ↦ Real.exp (-t) ^ 2 * (a k) ^ 2) := hs_a.mul_left _
    have hterm (k : ℕ) : (Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) * a k) ^ 2 ≤
        Real.exp (-t) ^ 2 * (a k) ^ 2 := by
      rw [mul_pow]
      have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hexp : Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) ≤ Real.exp (-t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) (sq_nonneg _)
    have hs_lhs : Summable (fun k : ℕ ↦ (Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) * a k) ^ 2) :=
      hs_rhs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
    exact hs_lhs.tsum_le_tsum hterm hs_rhs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp hsq

/-- Exact 1D Dirichlet heat semigroup `S(t) a k = exp(-(k + 1)² t) * a k` for `t ≥ 0`. -/
def heatGroup1D (t : ℝ) (ht : 0 ≤ t) : HeatState1D →L[ℝ] HeatState1D :=
  LinearMap.mkContinuous
    { toFun := heatGroupFun t ht
      map_add' := fun a b ↦ by
        ext k
        change Real.exp _ * (a k + b k) = Real.exp _ * a k + Real.exp _ * b k
        ring
      map_smul' := fun r a ↦ by
        ext k
        change Real.exp _ * (r * a k) = r * (Real.exp _ * a k)
        ring }
    (Real.exp (-t))
    (heatGroupFun_norm_le ht)

@[simp]
theorem heatGroup1D_apply (t : ℝ) (ht : 0 ≤ t) (a : HeatState1D) (k : ℕ) :
    heatGroup1D t ht a k = Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) * a k := rfl

theorem heatGroup1D_zero (a : HeatState1D) : heatGroup1D 0 le_rfl a = a := by
  ext k; simp [heatGroup1D_apply]

theorem heatGroup1D_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (a : HeatState1D) :
    heatGroup1D (s + t) (add_nonneg hs ht) a = heatGroup1D s hs (heatGroup1D t ht a) := by
  ext k
  simp only [heatGroup1D_apply, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Sharp exponential decay of the 1D Dirichlet heat semigroup: `‖S(t) a‖ ≤ exp(-t) * ‖a‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7, analytic parabolic decay" (relation := adapted)]
theorem heatGroup1D_norm_le {t : ℝ} (ht : 0 ≤ t) (a : HeatState1D) :
    ‖heatGroup1D t ht a‖ ≤ Real.exp (-t) * ‖a‖ :=
  heatGroupFun_norm_le ht a

/-- High-frequency parabolic smoothing bound: modes `k ≥ N` decay at rate `exp(-2 (N + 1)² t)`. -/
theorem heatGroup1D_high_mode_decay {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (a : HeatState1D) :
    ∑' k : ℕ, (heatGroup1D t ht a (k + N)) ^ 2 ≤
      Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) * ‖a‖ ^ 2 := by
  have hs_a := summable_sq_heat a
  have hs_shift : Summable (fun k : ℕ ↦ (a (k + N)) ^ 2) :=
    (summable_nat_add_iff N).mpr hs_a
  have hterm (k : ℕ) : (heatGroup1D t ht a (k + N)) ^ 2 ≤
      Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) * (a (k + N)) ^ 2 := by
    rw [heatGroup1D_apply, mul_pow, ← Real.exp_nat_mul]
    have hge : ((N : ℝ) + 1) ^ 2 ≤ (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
      have hk : (N : ℝ) + 1 ≤ ((k + N : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    push_cast at hge
    have hexp : Real.exp ((2 : ℕ) * -((((k + N : ℕ) : ℝ) + 1) ^ 2 * t)) ≤
        Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith)
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hs_rhs : Summable (fun k : ℕ ↦ Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) * (a (k + N)) ^ 2) :=
    hs_shift.mul_left _
  have hs_lhs : Summable (fun k : ℕ ↦ (heatGroup1D t ht a (k + N)) ^ 2) :=
    hs_rhs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
  calc ∑' k : ℕ, (heatGroup1D t ht a (k + N)) ^ 2
      ≤ ∑' k : ℕ, Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) * (a (k + N)) ^ 2 :=
        hs_lhs.tsum_le_tsum hterm hs_rhs
    _ = Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) * ∑' k : ℕ, (a (k + N)) ^ 2 := tsum_mul_left
    _ ≤ Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) * ∑' k : ℕ, (a k) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hsplit := hs_a.sum_add_tsum_nat_add N
        have hnn : 0 ≤ ∑ i ∈ Finset.range N, (a i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
    _ = Real.exp (-2 * ((N : ℝ) + 1) ^ 2 * t) * ‖a‖ ^ 2 := by rw [← heatState1D_norm_sq_eq_tsum]

/-- **Asymptotic mode-peeling uniqueness for Dirichlet heat exponential series**:
if `∑' k, c k * exp(-(k + 1)² t) = 0` for all `t > 0` with `∑' |c k| < ∞`, then `c k = 0`
for every `k : ℕ`. -/
@[main_result, folklore]
theorem eq_zero_of_heat_exp_series_eq_zero {c : ℕ → ℝ} (hc : Summable (fun k ↦ |c k|))
    (hzero : ∀ t : ℝ, 0 < t → ∑' k : ℕ, c k * Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) = 0) :
    ∀ k : ℕ, c k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let gap : ℕ → ℝ := fun k ↦ (((k + (n + 1) : ℕ) : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) ^ 2
    let tailFn : ℝ → ℝ := fun t ↦ ∑' k : ℕ, c (k + (n + 1)) * Real.exp (-(gap k * t))
    have htail : ∀ t : ℝ, 0 < t → c n + tailFn t = 0 := by
      intro t ht
      have hfull := hzero t ht
      have hs_t : Summable (fun k : ℕ ↦ c k * Real.exp (-(((k : ℝ) + 1) ^ 2 * t))) :=
        hc.of_norm_bounded fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      rw [← hs_t.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ] at hfull
      have hpre : ∑ i ∈ Finset.range n, c i * Real.exp (-(((i : ℝ) + 1) ^ 2 * t)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hpre, zero_add] at hfull
      have hmul := congrArg (fun x ↦ Real.exp (((n : ℝ) + 1) ^ 2 * t) * x) hfull
      simp only [mul_zero, mul_add] at hmul
      have hfirst : Real.exp (((n : ℝ) + 1) ^ 2 * t) *
          (c n * Real.exp (-(((n : ℝ) + 1) ^ 2 * t))) = c n := by
        rw [← mul_assoc, mul_comm (Real.exp _) (c n), mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]
      have hshift_s : Summable (fun k : ℕ ↦
          c (k + (n + 1)) * Real.exp (-((((k + (n + 1) : ℕ) : ℝ) + 1) ^ 2 * t))) :=
        (summable_nat_add_iff (n + 1)).mpr hs_t
      have hsecond : Real.exp (((n : ℝ) + 1) ^ 2 * t) *
          ∑' k : ℕ, c (k + (n + 1)) * Real.exp (-((((k + (n + 1) : ℕ) : ℝ) + 1) ^ 2 * t)) =
          tailFn t := by
        rw [← hshift_s.tsum_mul_left]
        dsimp only [tailFn]
        refine tsum_congr fun k ↦ ?_
        rw [← mul_assoc, mul_comm (Real.exp _) (c (k + (n + 1))), mul_assoc, ← Real.exp_add]
        congr 2; dsimp only [gap]; ring
      rw [hfirst, hsecond] at hmul
      exact hmul
    have hgap_ge (k : ℕ) : (1 : ℝ) ≤ gap k := by
      dsimp only [gap]
      have hk : (n : ℝ) + 2 ≤ ((k + (n + 1) : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : ((n : ℝ) + 2) ^ 2 ≤ (((k + (n + 1) : ℕ) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk 2
      have hdiff : ((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2 = 2 * (n : ℝ) + 3 := by ring
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs_tail : Summable (fun k : ℕ ↦ |c (k + (n + 1))|) :=
      hc.comp_injective (add_left_injective (n + 1))
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖tailFn t‖ ≤ Real.exp (-t) * ∑' k : ℕ, |c (k + (n + 1))| := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hterm (k : ℕ) :
          ‖c (k + (n + 1)) * Real.exp (-(gap k * t))‖ ≤
          Real.exp (-t) * |c (k + (n + 1))| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        have hg : t ≤ gap k * t := by
          have := mul_le_mul_of_nonneg_right (hgap_ge k) ht.le
          simpa only [one_mul] using this
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hg)) (abs_nonneg _)
      have hs_rhs : Summable (fun k : ℕ ↦ Real.exp (-t) * |c (k + (n + 1))|) :=
        hs_tail.mul_left _
      have hs_lhs : Summable (fun k : ℕ ↦ ‖c (k + (n + 1)) * Real.exp (-(gap k * t))‖) :=
        hs_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      calc ‖tailFn t‖
          ≤ ∑' k : ℕ, ‖c (k + (n + 1)) * Real.exp (-(gap k * t))‖ :=
            norm_tsum_le_tsum_norm hs_lhs
        _ ≤ ∑' k : ℕ, Real.exp (-t) * |c (k + (n + 1))| :=
            hs_lhs.tsum_le_tsum hterm hs_rhs
        _ = Real.exp (-t) * ∑' k : ℕ, |c (k + (n + 1))| := tsum_mul_left
    have hrem_zero : Tendsto tailFn atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      exact squeeze_zero_norm' hbound (by simpa only [zero_mul] using h1.mul_const _)
    have hconst_lim : Tendsto (fun t : ℝ ↦ c n + tailFn t) atTop (𝓝 (c n)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hrem_zero
    have hzero_lim : Tendsto (fun t : ℝ ↦ c n + tailFn t) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact (htail t ht).symm)
    exact tendsto_nhds_unique hconst_lim hzero_lim

/-- **Infinite-horizon boundary unique continuation (approximate observability) of the 1D
Dirichlet heat equation**: if the boundary flux `u_x(t, 0) = ∑' k, (k + 1) a k exp(-(k + 1)² t)`
vanishes for all `t > 0` (with `∑' (k + 1) |a k| < ∞`), then `a = 0`. -/
@[main_result, folklore]
theorem heat1D_boundary_trace_unique {a : ℕ → ℝ}
    (ha : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * |a k|))
    (htrace : ∀ t : ℝ, 0 < t →
      ∑' k : ℕ, ((k : ℝ) + 1) * a k * Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) = 0) :
    ∀ k : ℕ, a k = 0 := by
  have hc : Summable (fun k : ℕ ↦ |((k : ℝ) + 1) * a k|) :=
    ha.congr fun k ↦ by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
  intro k
  have hk := eq_zero_of_heat_exp_series_eq_zero hc htrace k
  have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
  exact (mul_eq_zero.mp hk).resolve_left hpos

/-- Geometric Lebeau–Robbiano block half-duration `τ_j = (T / 4) * (1 / 2)^j`. -/
def lrBlockHalfTime (T : ℝ) (j : ℕ) : ℝ := (T / 4) * (1 / 2 : ℝ) ^ j

/-- Exact finite-horizon budget: `∑' j, 2 * τ_j = T` for every `T : ℝ`. -/
theorem lebeauRobbiano_time_sum_eq (T : ℝ) :
    ∑' j : ℕ, 2 * lrBlockHalfTime T j = T := by
  have heq : (fun j : ℕ ↦ 2 * lrBlockHalfTime T j) = fun j ↦ (T / 2) * (1 / 2 : ℝ) ^ j := by
    ext j; dsimp only [lrBlockHalfTime]; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- Frequency cutoff schedule `Λ_j = A * 4^j` (so `√Λ_j = √A * 2^j`). -/
def lrCutoff (A : ℝ) (j : ℕ) : ℝ := A * (4 : ℝ) ^ j

/-- **Lebeau–Robbiano (1995) telescoping null-controllability theorem**:
for any alternating control/dissipation sequence `(e_j, u_j)` (where `e_j = ‖y(t_j)‖²` and
`u_j = ‖control_j‖²`) on the geometric block schedule `τ_j = (T / 4) * 2^{-j}` and frequency
cutoffs `Λ_j = A * 4^j` satisfying the spectral-inequality control bound
`u_j ≤ C₀ * exp(C₁ * √Λ_j) * e_j` and high-mode damping
`e_{j+1} ≤ exp(-2 * Λ_j * τ_j) * (C₀ * exp(C₁ * √Λ_j) * e_j)`
with `log C₀ < A * T / 2 - 2 * C₁ * √A`:

1. Super-exponential decay `e_j ≤ exp(-μ * (2^j - 1)) * e_0 → 0` at finite horizon `T`.
2. Summable control energy with explicit bound `∑' j, u_j ≤ C₀ exp(μ) / (1 - exp(M - μ)) * e_0`. -/
@[main_result, folklore]
theorem lebeauRobbiano_null_controllability
    {C₀ C₁ T A : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (_hT : 0 < T) (hA : 0 < A)
    {e u : ℕ → ℝ} (he_nn : ∀ j, 0 ≤ e j) (hu_nn : ∀ j, 0 ≤ u j)
    (hctrl : ∀ j, u j ≤ C₀ * Real.exp (C₁ * Real.sqrt (lrCutoff A j)) * e j)
    (hdamp : ∀ j, e (j + 1) ≤
      Real.exp (-2 * lrCutoff A j * lrBlockHalfTime T j) *
        (C₀ * Real.exp (C₁ * Real.sqrt (lrCutoff A j)) * e j))
    (hgap : Real.log C₀ < A * T / 2 - 2 * C₁ * Real.sqrt A) :
    let μ : ℝ := A * T / 2 - C₁ * Real.sqrt A - Real.log C₀
    let M : ℝ := C₁ * Real.sqrt A
    0 < μ ∧ M < μ ∧
    (∀ j : ℕ, e j ≤ Real.exp (-μ * ((2 : ℝ) ^ j - 1)) * e 0) ∧
    Tendsto e atTop (𝓝 0) ∧
    Summable u ∧
    ∑' j : ℕ, u j ≤ C₀ * Real.exp μ / (1 - Real.exp (M - μ)) * e 0 := by
  intro μ M
  have hMμ : M < μ := by dsimp only [M, μ]; linarith
  have hM_nn : 0 ≤ M := mul_nonneg hC₁ (Real.sqrt_nonneg _)
  have hμ : 0 < μ := lt_of_le_of_lt hM_nn hMμ
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hlin_pow (j : ℕ) : (j : ℝ) ≤ (2 : ℝ) ^ j - 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith
  have hsqrt_lr (j : ℕ) : Real.sqrt (lrCutoff A j) = Real.sqrt A * (2 : ℝ) ^ j := by
    dsimp only [lrCutoff]
    rw [Real.sqrt_mul hA.le, show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hstep_fac (j : ℕ) :
      Real.exp (-2 * lrCutoff A j * lrBlockHalfTime T j) *
        (C₀ * Real.exp (C₁ * Real.sqrt (lrCutoff A j))) ≤
      Real.exp (-μ * (2 : ℝ) ^ j) := by
    have h1 : -2 * lrCutoff A j * lrBlockHalfTime T j = -(A * T / 2) * (2 : ℝ) ^ j := by
      dsimp only [lrCutoff, lrBlockHalfTime]
      have hpow : (4 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ j := by
        rw [← mul_pow]; norm_num
      calc -2 * (A * (4 : ℝ) ^ j) * (T / 4 * (1 / 2 : ℝ) ^ j)
          = -(A * T / 2) * ((4 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) := by ring
        _ = -(A * T / 2) * (2 : ℝ) ^ j := by rw [hpow]
    have hlog : C₀ = Real.exp (Real.log C₀) := (Real.exp_log hC₀_pos).symm
    have hlog_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    rw [h1, hsqrt_lr, hlog, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [μ]; nlinarith)
  have hdecay : ∀ j : ℕ, e j ≤ Real.exp (-μ * ((2 : ℝ) ^ j - 1)) * e 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc e (j + 1)
          ≤ Real.exp (-2 * lrCutoff A j * lrBlockHalfTime T j) *
              (C₀ * Real.exp (C₁ * Real.sqrt (lrCutoff A j))) * e j := by
            have := hdamp j; linarith
        _ ≤ Real.exp (-μ * (2 : ℝ) ^ j) * e j :=
            mul_le_mul_of_nonneg_right (hstep_fac j) (he_nn j)
        _ ≤ Real.exp (-μ * (2 : ℝ) ^ j) * (Real.exp (-μ * ((2 : ℝ) ^ j - 1)) * e 0) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (-μ * ((2 : ℝ) ^ (j + 1) - 1)) * e 0 := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; rw [pow_succ]; ring
  have he_lim : Tendsto e atTop (𝓝 0) := by
    have hmaj : Tendsto (fun j : ℕ ↦ Real.exp (-μ * (j : ℝ)) * e 0) atTop (𝓝 0) := by
      have harg : Tendsto (fun j : ℕ ↦ -μ * (j : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
      have h1 : Tendsto (fun j : ℕ ↦ Real.exp (-μ * (j : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa only [zero_mul] using h1.mul_const (e 0)
    exact squeeze_zero he_nn (fun j ↦ (hdecay j).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hlin_pow j])) (he_nn 0)))
      hmaj
  have hbound_u (j : ℕ) :
      u j ≤ C₀ * Real.exp μ * e 0 * (Real.exp (M - μ)) ^ j := by
    have h1 : u j ≤ C₀ * Real.exp μ * e 0 * Real.exp ((M - μ) * (2 : ℝ) ^ j) := by
      calc u j ≤ C₀ * Real.exp (M * (2 : ℝ) ^ j) * e j := by
            have := hctrl j
            rw [hsqrt_lr, ← mul_assoc C₁] at this
            exact this
        _ ≤ C₀ * Real.exp (M * (2 : ℝ) ^ j) * (Real.exp (-μ * ((2 : ℝ) ^ j - 1)) * e 0) :=
            mul_le_mul_of_nonneg_left (hdecay j) (by positivity)
        _ = C₀ * Real.exp μ * e 0 * Real.exp ((M - μ) * (2 : ℝ) ^ j) := by
            rw [show C₀ * Real.exp (M * (2 : ℝ) ^ j) * (Real.exp (-μ * ((2 : ℝ) ^ j - 1)) * e 0) =
                C₀ * (Real.exp (M * (2 : ℝ) ^ j) * Real.exp (-μ * ((2 : ℝ) ^ j - 1))) * e 0 by
                  ring, ← Real.exp_add]
            rw [show M * (2 : ℝ) ^ j + -μ * ((2 : ℝ) ^ j - 1) =
                μ + (M - μ) * (2 : ℝ) ^ j by ring, Real.exp_add]
            ring
    have hcoeff_nn : 0 ≤ C₀ * Real.exp μ * e 0 :=
      mul_nonneg (mul_nonneg hC₀_pos.le (Real.exp_pos _).le) (he_nn 0)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hcoeff_nn)
    rw [← Real.exp_nat_mul]
    have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ j := by linarith [hlin_pow j]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hgeom : Summable (fun j : ℕ ↦ C₀ * Real.exp μ * e 0 * (Real.exp (M - μ)) ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have hu_sum : Summable u := hgeom.of_nonneg_of_le hu_nn hbound_u
  have hu_le : ∑' j : ℕ, u j ≤ C₀ * Real.exp μ / (1 - Real.exp (M - μ)) * e 0 := by
    calc ∑' j : ℕ, u j
        ≤ ∑' j : ℕ, C₀ * Real.exp μ * e 0 * (Real.exp (M - μ)) ^ j :=
          hu_sum.tsum_le_tsum hbound_u hgeom
      _ = C₀ * Real.exp μ * e 0 * ∑' j : ℕ, (Real.exp (M - μ)) ^ j := tsum_mul_left
      _ = C₀ * Real.exp μ * e 0 * (1 - Real.exp (M - μ))⁻¹ := by
          rw [tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith))]
      _ = C₀ * Real.exp μ / (1 - Real.exp (M - μ)) * e 0 := by ring
  exact ⟨hμ, hMμ, hdecay, he_lim, hu_sum, hu_le⟩

/-- **Existence of an admissible Lebeau–Robbiano frequency parameter `A > 0` for any horizon
`T > 0`**, establishing null controllability in arbitrarily short time `T > 0`. -/
theorem exists_lebeauRobbiano_param {C₀ C₁ T : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hT : 0 < T) :
    ∃ A > 0, Real.log C₀ < A * T / 2 - 2 * C₁ * Real.sqrt A := by
  let s : ℝ := max ((8 * C₁ + 2) / T) (Real.sqrt (4 * Real.log C₀ / T + 1))
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨s ^ 2, sq_pos_of_pos hs_pos, ?_⟩
  rw [Real.sqrt_sq hs_pos.le]
  have hs1 : (8 * C₁ + 2) / T ≤ s := le_max_left _ _
  have hs2 : Real.sqrt (4 * Real.log C₀ / T + 1) ≤ s := le_max_right _ _
  have hlog_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hsq : 4 * Real.log C₀ / T + 1 ≤ s ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs2 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hpart1 : 2 * C₁ * s ≤ s ^ 2 * T / 4 := by
    have h := (div_le_iff₀ hT).mp hs1
    nlinarith
  have hpart2 : Real.log C₀ < s ^ 2 * T / 4 := by
    have h := (div_le_iff₀ hT).mp (show 4 * Real.log C₀ / T ≤ s ^ 2 - 1 by linarith)
    nlinarith
  linarith

end OptimizationDynamics.PDE.Parabolic
