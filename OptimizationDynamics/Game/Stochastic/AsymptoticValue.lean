/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MatrixValue
public import OptimizationDynamics.Game.Stochastic.ZeroSum
public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneral
public import OptimizationDynamics.DecisionProcess.Finite.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import OptimizationDynamics.Meta.Provenance

/-!
# Asymptotic and Uniform Value Theory for Zero-Sum Stochastic Games

Links finite-horizon Cesàro values `v_n` and normalized discounted (Abel) values `v_λ` for
zero-sum stochastic games (cost-minimization convention: row minimizes, column maximizes):

1. `IsShapleyLikeOperator` (finite `S → ℝ`) and `IsShapleyLikeOperatorBM` (`BoundedMeasurable S`).
2. Discounted value uniform bound `‖v_λ‖ ≤ ‖Ψ 0‖`, monotonicity, and Lipschitz regularity
   `‖v_λ - v_μ‖ ≤ (2 * ‖Ψ 0‖ / max λ μ) * |λ - μ|`.
3. **Lehrer–Sorin uniform Tauberian theorem** (both directions) on both finite `S → ℝ` and
   `BoundedMeasurable S`, instantiated to `FiniteZeroSumDynamicGame`.
4. **Classical scalar Abelian theorem** (`abel_of_cesaro_tendsto`) for bounded sequences.
5. **Absorbing game foundations** (`IsAbsorbingGame`, scalar fixed-point reduction, and
   unique-root convergence of both `v_λ(s₀)` and `v_n(s₀)`) plus `HasUniformValue` verification.

## References
* `[shapley1953]`, `[maitra1996]`
* Missing keys for integrator: `lehrer1992`, `kohlberg1974`, `bewley1976`, `mertens1981`,
  `sorin2002`, `hardy1949`.
-/

@[expose] public section

open Finset Filter Topology
open scoped NNReal

namespace OptimizationDynamics

/-! ### Part 0: Shared elementary limit helper -/

/-- Limit of `l / (1 - (1 - l)^N)` as `l → 0⁺` equals `1 / N` for `N ≥ 1`. -/
private lemma tendsto_div_one_sub_pow {N : ℕ} (hN : 0 < N) :
    Tendsto (fun l : ℝ ↦ l / (1 - (1 - l) ^ N)) (𝓝[>] 0) (𝓝 ((N : ℝ)⁻¹)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : HasDerivAt (fun l : ℝ ↦ 1 - l) (-1) 0 := by
    have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    convert this using 1
    · rfl
    · ring
  have hderiv : HasDerivAt (fun l : ℝ ↦ (1 - l) ^ N) (-(N : ℝ)) 0 := by
    have hpow := h1.pow N
    convert hpow using 1; simp
  have hslope : Tendsto (fun l : ℝ ↦ l⁻¹ * ((1 - l) ^ N - 1)) (𝓝[>] 0) (𝓝 (-(N : ℝ))) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ hl ↦ ne_of_gt hl)
    exact hs.congr fun l ↦ by simp [smul_eq_mul]
  have hratio : Tendsto (fun l : ℝ ↦ (1 - (1 - l) ^ N) / l) (𝓝[>] 0) (𝓝 (N : ℝ)) := by
    simpa only [neg_neg] using hslope.neg.congr fun l ↦ by ring
  simpa only [inv_div] using hratio.inv₀ hN_pos.ne'

private lemma eventually_pos_and_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l < δ := by
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _,
    (min_le_left _ _).trans_lt (half_lt_self hδ)⟩

/-! ### Part 1: Abstract Shapley-like operators on finite state spaces -/

section AbstractShapley

variable {S : Type*} [Fintype S]

/-- A monotone, supremum-norm nonexpansive, constant-shift equivariant operator on `S → ℝ`. -/
structure IsShapleyLikeOperator (Ψ : (S → ℝ) → (S → ℝ)) : Prop where
  mono : Monotone Ψ
  add_const : ∀ (v : S → ℝ) (c : ℝ), Ψ (fun s ↦ v s + c) = fun s ↦ Ψ v s + c
  nonexpansive : ∀ v w : S → ℝ, ‖Ψ v - Ψ w‖ ≤ ‖v - w‖

namespace IsShapleyLikeOperator

variable {Ψ : (S → ℝ) → (S → ℝ)} (hΨ : IsShapleyLikeOperator Ψ)

/-- Discounted operator `T_λ(v) = Ψ((1 - λ) • v)`. -/
def discountedOp (l : ℝ) (v : S → ℝ) : S → ℝ := Ψ ((1 - l) • v)

include hΨ

theorem discountedOp_mono {l : ℝ} (hl1 : l ≤ 1) : Monotone (discountedOp (Ψ := Ψ) l) :=
  fun _ _ hvw ↦ hΨ.mono fun s ↦ mul_le_mul_of_nonneg_left (hvw s) (sub_nonneg.mpr hl1)

theorem discountedOp_add_const (l : ℝ) (v : S → ℝ) (c : ℝ) :
    discountedOp (Ψ := Ψ) l (fun s ↦ v s + c) =
      fun s ↦ discountedOp (Ψ := Ψ) l v s + (1 - l) * c := by
  have heq : (1 - l) • (fun s ↦ v s + c) = fun s ↦ ((1 - l) • v) s + (1 - l) * c := by
    funext s; simp [mul_add]
  change Ψ ((1 - l) • (fun s ↦ v s + c)) = _
  rw [heq, hΨ.add_const]; rfl

theorem discountedOp_contracting {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ContractingWith ⟨1 - l, sub_nonneg.mpr hl1⟩ (discountedOp (Ψ := Ψ) l) := by
  refine ⟨by change 1 - l < 1; linarith, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖Ψ ((1 - l) • v) - Ψ ((1 - l) • w)‖
      ≤ ‖(1 - l) • v - (1 - l) • w‖ := hΨ.nonexpansive _ _
    _ = ‖(1 - l) • (v - w)‖ := by rw [smul_sub]
    _ = (1 - l) * ‖v - w‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hl1)]

/-- Unique fixed point of the discounted Shapley-like operator. -/
noncomputable def discountedFixedPoint (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) : S → ℝ :=
  (hΨ.discountedOp_contracting hl hl1).fixedPoint (discountedOp (Ψ := Ψ) l)

theorem discountedFixedPoint_fixed {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    Ψ ((1 - l) • hΨ.discountedFixedPoint l hl hl1) = hΨ.discountedFixedPoint l hl hl1 :=
  (hΨ.discountedOp_contracting hl hl1).fixedPoint_isFixedPt

/-- Discounted (Abel) normalized value `λ · v_λ`. -/
noncomputable def abelValue (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) : S → ℝ :=
  l • hΨ.discountedFixedPoint l hl hl1

theorem discountedFixedPoint_le_of_supersolution {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    {u : S → ℝ} (hu : Ψ ((1 - l) • u) ≤ u) :
    hΨ.discountedFixedPoint l hl hl1 ≤ u := by
  have hiter : ∀ k : ℕ, (discountedOp (Ψ := Ψ) l)^[k] u ≤ u := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hΨ.discountedOp_mono hl1 ih).trans hu
  have htend := (hΨ.discountedOp_contracting hl hl1).tendsto_iterate_fixedPoint u
  intro s
  exact le_of_tendsto ((tendsto_pi_nhds.mp htend) s) (Eventually.of_forall fun k ↦ hiter k s)

theorem discountedFixedPoint_norm_le {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ‖hΨ.discountedFixedPoint l hl hl1‖ ≤ ‖Ψ 0‖ / l := by
  set x := hΨ.discountedFixedPoint l hl hl1
  have h1 : ‖x‖ ≤ (1 - l) * ‖x‖ + ‖Ψ 0‖ := by
    calc ‖x‖ = ‖Ψ ((1 - l) • x)‖ := by rw [hΨ.discountedFixedPoint_fixed hl hl1]
      _ = ‖(Ψ ((1 - l) • x) - Ψ 0) + Ψ 0‖ := by abel_nf
      _ ≤ ‖Ψ ((1 - l) • x) - Ψ 0‖ + ‖Ψ 0‖ := norm_add_le _ _
      _ ≤ ‖(1 - l) • x - 0‖ + ‖Ψ 0‖ := add_le_add (hΨ.nonexpansive _ _) le_rfl
      _ = (1 - l) * ‖x‖ + ‖Ψ 0‖ := by
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hl1)]
  rw [le_div_iff₀ hl]; linarith

theorem abelValue_norm_le {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ‖hΨ.abelValue l hl hl1‖ ≤ ‖Ψ 0‖ := by
  rw [abelValue, norm_smul, Real.norm_of_nonneg hl.le]
  have h := hΨ.discountedFixedPoint_norm_le hl hl1
  rw [le_div_iff₀ hl] at h; linarith

theorem abelValue_norm_sub_le {l μ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ‖hΨ.abelValue l hl hl1 - hΨ.abelValue μ hμ hμ1‖ ≤ (2 * ‖Ψ 0‖ / max l μ) * |l - μ| := by
  have hbound : ∀ {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1),
      ‖hΨ.abelValue a ha ha1 - hΨ.abelValue b hb hb1‖ ≤ (2 * ‖Ψ 0‖ / b) * |a - b| := by
    intro a b ha ha1 hb hb1
    set xa := hΨ.discountedFixedPoint a ha ha1
    set xb := hΨ.discountedFixedPoint b hb hb1
    have hxb : ‖xb‖ ≤ ‖Ψ 0‖ / b := hΨ.discountedFixedPoint_norm_le hb hb1
    have hdiff : ‖xa - xb‖ ≤ (1 - a) * ‖xa - xb‖ + |a - b| * ‖xb‖ := by
      calc ‖xa - xb‖
          = ‖Ψ ((1 - a) • xa) - Ψ ((1 - b) • xb)‖ := by
              rw [hΨ.discountedFixedPoint_fixed ha ha1, hΨ.discountedFixedPoint_fixed hb hb1]
        _ ≤ ‖(1 - a) • xa - (1 - b) • xb‖ := hΨ.nonexpansive _ _
        _ = ‖(1 - a) • (xa - xb) + (b - a) • xb‖ := by congr 1; ext s; simp; ring
        _ ≤ ‖(1 - a) • (xa - xb)‖ + ‖(b - a) • xb‖ := norm_add_le _ _
        _ = (1 - a) * ‖xa - xb‖ + |a - b| * ‖xb‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1),
                Real.norm_eq_abs, abs_sub_comm]
    have ha_diff : a * ‖xa - xb‖ ≤ |a - b| * ‖xb‖ := by linarith
    calc ‖a • xa - b • xb‖
        = ‖a • (xa - xb) + (a - b) • xb‖ := by congr 1; ext s; simp; ring
      _ ≤ ‖a • (xa - xb)‖ + ‖(a - b) • xb‖ := norm_add_le _ _
      _ = a * ‖xa - xb‖ + |a - b| * ‖xb‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
      _ ≤ 2 * (|a - b| * ‖xb‖) := by linarith
      _ ≤ 2 * (|a - b| * (‖Ψ 0‖ / b)) := by gcongr
      _ = (2 * ‖Ψ 0‖ / b) * |a - b| := by ring
  rcases le_total l μ with hlm | hml
  · rw [max_eq_right hlm]; exact hbound hl hl1 hμ hμ1
  · rw [max_eq_left hml, norm_sub_rev, abs_sub_comm]; exact hbound hμ hμ1 hl hl1

theorem norm_iterate_sub_le (n : ℕ) (v w : S → ℝ) :
    ‖Ψ^[n] v - Ψ^[n] w‖ ≤ ‖v - w‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hΨ.nonexpansive _ _).trans ih

theorem norm_discountedOp_iterate_zero_le {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) :
    ‖(discountedOp (Ψ := Ψ) l)^[n] 0‖ ≤ n * ‖Ψ 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
    calc ‖Ψ ((1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0)‖
        = ‖(Ψ ((1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0) - Ψ 0) + Ψ 0‖ := by abel_nf
      _ ≤ ‖Ψ ((1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0) - Ψ 0‖ + ‖Ψ 0‖ := norm_add_le _ _
      _ ≤ ‖(1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0 - 0‖ + ‖Ψ 0‖ :=
            add_le_add (hΨ.nonexpansive _ _) le_rfl
      _ = (1 - l) * ‖(discountedOp (Ψ := Ψ) l)^[n] 0‖ + ‖Ψ 0‖ := by
            rw [sub_zero, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hl1)]
      _ ≤ 1 * ‖(discountedOp (Ψ := Ψ) l)^[n] 0‖ + ‖Ψ 0‖ := by
            have := norm_nonneg ((discountedOp (Ψ := Ψ) l)^[n] 0)
            gcongr; linarith
      _ = ‖(discountedOp (Ψ := Ψ) l)^[n] 0‖ + ‖Ψ 0‖ := by ring
      _ ≤ n * ‖Ψ 0‖ + ‖Ψ 0‖ := add_le_add ih le_rfl

theorem norm_discountedOp_iterate_sub_horizon_le {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) :
    ‖(discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0‖ ≤
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * l * ‖Ψ 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep : ‖(1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0‖ ≤
        ‖(discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0‖ +
          l * ‖(discountedOp (Ψ := Ψ) l)^[n] 0‖ := by
      calc ‖(1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0‖
          = ‖((discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0) -
              l • (discountedOp (Ψ := Ψ) l)^[n] 0‖ := by congr 1; ext s; simp; ring
        _ ≤ ‖(discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0‖ +
              ‖l • (discountedOp (Ψ := Ψ) l)^[n] 0‖ := norm_sub_le _ _
        _ = ‖(discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0‖ +
              l * ‖(discountedOp (Ψ := Ψ) l)^[n] 0‖ := by
                rw [norm_smul, Real.norm_of_nonneg hl]
    calc ‖Ψ ((1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0) - Ψ (Ψ^[n] 0)‖
        ≤ ‖(1 - l) • (discountedOp (Ψ := Ψ) l)^[n] 0 - Ψ^[n] 0‖ := hΨ.nonexpansive _ _
      _ ≤ _ := hstep
      _ ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * l * ‖Ψ 0‖ + l * ((n : ℝ) * ‖Ψ 0‖) :=
            add_le_add ih
              (mul_le_mul_of_nonneg_left (hΨ.norm_discountedOp_iterate_zero_le hl hl1 n) hl)
      _ = (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * l * ‖Ψ 0‖ := by
            push_cast; ring

theorem discountedOp_iterate_add_const (l : ℝ) (n : ℕ) (v : S → ℝ) (c : ℝ) :
    (discountedOp (Ψ := Ψ) l)^[n] (fun s ↦ v s + c) =
      fun s ↦ (discountedOp (Ψ := Ψ) l)^[n] v s + (1 - l) ^ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hΨ.discountedOp_add_const]
    funext s; ring

private lemma discountedOp_iterate_contracting {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (N : ℕ)
    (hN : 0 < N) :
    ContractingWith ⟨(1 - l) ^ N, pow_nonneg (sub_nonneg.mpr hl1) N⟩
      ((discountedOp (Ψ := Ψ) l)^[N]) := by
  have hc1 := hΨ.discountedOp_contracting hl hl1
  refine ⟨pow_lt_one₀ (sub_nonneg.mpr hl1) (by linarith) hN.ne',
    LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist ((discountedOp (Ψ := Ψ) l)^[N] u) ((discountedOp (Ψ := Ψ) l)^[N] v) ≤
    (1 - l) ^ N * dist u v
  clear hN
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc dist (discountedOp (Ψ := Ψ) l ((discountedOp (Ψ := Ψ) l)^[k] u))
              (discountedOp (Ψ := Ψ) l ((discountedOp (Ψ := Ψ) l)^[k] v))
        ≤ (1 - l) * dist ((discountedOp (Ψ := Ψ) l)^[k] u) ((discountedOp (Ψ := Ψ) l)^[k] v) :=
          hc1.2.dist_le_mul _ _
      _ ≤ (1 - l) * ((1 - l) ^ k * dist u v) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hl1)
      _ = (1 - l) * (1 - l) ^ k * dist u v := by ring

/-- **Lehrer–Sorin uniform Tauberian theorem (finite state space).** -/
@[main_result, folklore]
theorem lehrer_sorin_tauberian_iff (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • Ψ^[n] 0) atTop (𝓝 (fun _ ↦ c)) ↔
      Tendsto (fun l : ℝ ↦
        if h : 0 < l ∧ l ≤ 1 then hΨ.abelValue l h.1 h.2 else 0) (𝓝[>] 0) (𝓝 (fun _ ↦ c)) := by
  constructor
  · intro hces
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hces) (ε / 2) (half_pos hε))
    set N : ℕ := max N₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_right N₀ 1)
    have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hN_dist : ∀ s : S, |(N : ℝ)⁻¹ * Ψ^[N] 0 s - c| ≤ ε / 2 := fun s ↦ by
      have hd := (hN₀ N (le_max_left N₀ 1)).le
      rw [dist_eq_norm] at hd
      have h1 : |(N : ℝ)⁻¹ * Ψ^[N] 0 s - c| ≤ ‖(N : ℝ)⁻¹ • Ψ^[N] 0 - (fun _ : S ↦ c)‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
          norm_le_pi_norm ((N : ℝ)⁻¹ • Ψ^[N] 0 - (fun _ : S ↦ c)) s
      exact h1.trans hd
    have hN_lo : ∀ s : S, (N : ℝ) * (c - ε / 2) ≤ Ψ^[N] 0 s := fun s ↦ by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp (hN_dist s)).1 hN_pos_r.le
      field_simp [hN_pos_r.ne'] at h; linarith
    have hN_hi : ∀ s : S, Ψ^[N] 0 s ≤ (N : ℝ) * (c + ε / 2) := fun s ↦ by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp (hN_dist s)).2 hN_pos_r.le
      field_simp [hN_pos_r.ne'] at h; linarith
    set K : ℝ := (N : ℝ) * ((N : ℝ) - 1) / 2 * ‖Ψ 0‖
    have hinv_ratio := tendsto_div_one_sub_pow hN_pos
    have hid0 : Tendsto (fun l : ℝ ↦ l) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    have hupper_lim : Tendsto
        (fun l : ℝ ↦ (l / (1 - (1 - l) ^ N)) * ((N : ℝ) * (c + ε / 2) + K * l))
        (𝓝[>] 0) (𝓝 (c + ε / 2)) := by
      have hlin : Tendsto (fun l : ℝ ↦ (N : ℝ) * (c + ε / 2) + K * l)
          (𝓝[>] 0) (𝓝 ((N : ℝ) * (c + ε / 2))) := by
        simpa using (tendsto_const_nhds (x := (N : ℝ) * (c + ε / 2))).add (hid0.const_mul K)
      simpa [hN_pos_r.ne'] using hinv_ratio.mul hlin
    have hlower_lim : Tendsto
        (fun l : ℝ ↦ (l / (1 - (1 - l) ^ N)) * ((N : ℝ) * (c - ε / 2) - K * l))
        (𝓝[>] 0) (𝓝 (c - ε / 2)) := by
      have hlin : Tendsto (fun l : ℝ ↦ (N : ℝ) * (c - ε / 2) - K * l)
          (𝓝[>] 0) (𝓝 ((N : ℝ) * (c - ε / 2))) := by
        simpa using (tendsto_const_nhds (x := (N : ℝ) * (c - ε / 2))).sub (hid0.const_mul K)
      simpa [hN_pos_r.ne'] using hinv_ratio.mul hlin
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hupper_lim.eventually (gt_mem_nhds (show c + ε / 2 < c + ε by linarith)),
      hlower_lim.eventually (lt_mem_nhds (show c - ε < c - ε / 2 by linarith))]
      with l hl_pos hl_le1 hup_lt hlo_gt
    have hl_mem : 0 < l ∧ l ≤ 1 := ⟨hl_pos, hl_le1⟩
    rw [dite_eq_left hl_mem, dist_eq_norm]
    have hα_lt : (1 - l) ^ N < 1 := pow_lt_one₀ (sub_nonneg.mpr hl_le1) (by linarith) hN_pos.ne'
    have h1mα_pos : 0 < 1 - (1 - l) ^ N := sub_pos.mpr hα_lt
    set dHi : ℝ := ((N : ℝ) * (c + ε / 2) + K * l) / (1 - (1 - l) ^ N)
    set dLo : ℝ := ((N : ℝ) * (c - ε / 2) - K * l) / (1 - (1 - l) ^ N)
    have hTN_err : ∀ s : S, |(discountedOp (Ψ := Ψ) l)^[N] 0 s - Ψ^[N] 0 s| ≤ K * l := fun s ↦ by
      have hn := hΨ.norm_discountedOp_iterate_sub_horizon_le hl_pos.le hl_le1 N
      have h1 : |(discountedOp (Ψ := Ψ) l)^[N] 0 s - Ψ^[N] 0 s| ≤
          ‖(discountedOp (Ψ := Ψ) l)^[N] 0 - Ψ^[N] 0‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          norm_le_pi_norm ((discountedOp (Ψ := Ψ) l)^[N] 0 - Ψ^[N] 0) s
      have hK_eq : ((N : ℝ) * ((N : ℝ) - 1) / 2) * l * ‖Ψ 0‖ = K * l := by dsimp [K]; ring
      linarith
    have hTN_mono : Monotone (discountedOp (Ψ := Ψ) l)^[N] := by
      clear hup_lt hlo_gt hTN_err hα_lt h1mα_pos
      induction N with
      | zero => exact monotone_id
      | succ k ih =>
        intro u v huv; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hΨ.discountedOp_mono hl_le1 (ih huv)
    have hct := hΨ.discountedOp_iterate_contracting hl_pos hl_le1 N hN_pos
    have hfixN : Function.IsFixedPt ((discountedOp (Ψ := Ψ) l)^[N])
        (hΨ.discountedFixedPoint l hl_pos hl_le1) :=
      Function.IsFixedPt.iterate
        (show Function.IsFixedPt (discountedOp (Ψ := Ψ) l) _ from
          hΨ.discountedFixedPoint_fixed hl_pos hl_le1) N
    have huniq : hΨ.discountedFixedPoint l hl_pos hl_le1 =
        hct.fixedPoint ((discountedOp (Ψ := Ψ) l)^[N]) := hct.fixedPoint_unique hfixN
    have hx_le : hΨ.discountedFixedPoint l hl_pos hl_le1 ≤ fun _ ↦ dHi := by
      have hsuper : (discountedOp (Ψ := Ψ) l)^[N] (fun _ ↦ dHi) ≤ fun _ ↦ dHi := fun s ↦ by
        have heq := congrFun (hΨ.discountedOp_iterate_add_const l N 0 dHi) s
        simp only [Pi.zero_apply, zero_add] at heq; rw [heq]
        have hmul : (1 - (1 - l) ^ N) * dHi = (N : ℝ) * (c + ε / 2) + K * l :=
          mul_div_cancel₀ _ h1mα_pos.ne'
        linarith [(abs_le.mp (hTN_err s)).2, hN_hi s]
      have hiter : ∀ k : ℕ, ((discountedOp (Ψ := Ψ) l)^[N])^[k] (fun _ ↦ dHi) ≤ fun _ ↦ dHi := by
        intro k; induction k with
        | zero => exact le_rfl
        | succ k ih => rw [Function.iterate_succ_apply']; exact (hTN_mono ih).trans hsuper
      rw [huniq]; intro s
      exact le_of_tendsto ((tendsto_pi_nhds.mp (hct.tendsto_iterate_fixedPoint (fun _ ↦ dHi))) s)
        (Eventually.of_forall fun k ↦ hiter k s)
    have hlo_le : (fun _ : S ↦ dLo) ≤ hΨ.discountedFixedPoint l hl_pos hl_le1 := by
      have hsub : (fun _ : S ↦ dLo) ≤ (discountedOp (Ψ := Ψ) l)^[N] (fun _ ↦ dLo) := fun s ↦ by
        have heq := congrFun (hΨ.discountedOp_iterate_add_const l N 0 dLo) s
        simp only [Pi.zero_apply, zero_add] at heq; rw [heq]
        have hmul : (1 - (1 - l) ^ N) * dLo = (N : ℝ) * (c - ε / 2) - K * l :=
          mul_div_cancel₀ _ h1mα_pos.ne'
        linarith [(abs_le.mp (hTN_err s)).1, hN_lo s]
      have hiter : ∀ k : ℕ,
          (fun _ : S ↦ dLo) ≤ ((discountedOp (Ψ := Ψ) l)^[N])^[k] (fun _ ↦ dLo) := by
        intro k; induction k with
        | zero => exact le_rfl
        | succ k ih => rw [Function.iterate_succ_apply']; exact hsub.trans (hTN_mono ih)
      rw [huniq]; intro s
      exact ge_of_tendsto ((tendsto_pi_nhds.mp (hct.tendsto_iterate_fixedPoint (fun _ ↦ dLo))) s)
        (Eventually.of_forall fun k ↦ hiter k s)
    apply (pi_norm_lt_iff hε).mpr
    intro s
    rw [Pi.sub_apply, Real.norm_eq_abs, abelValue, Pi.smul_apply, smul_eq_mul, abs_lt]
    have hhi_eq : l * dHi = (l / (1 - (1 - l) ^ N)) * ((N : ℝ) * (c + ε / 2) + K * l) := by
      dsimp [dHi]; ring
    have hlo_eq : l * dLo = (l / (1 - (1 - l) ^ N)) * ((N : ℝ) * (c - ε / 2) - K * l) := by
      dsimp [dLo]; ring
    have hhi_s : l * hΨ.discountedFixedPoint l hl_pos hl_le1 s < c + ε :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx_le s) hl_pos.le) (hhi_eq ▸ hup_lt)
    have hlo_s : c - ε < l * hΨ.discountedFixedPoint l hl_pos hl_le1 s :=
      lt_of_lt_of_le (hlo_eq ▸ hlo_gt) (mul_le_mul_of_nonneg_left (hlo_le s) hl_pos.le)
    exact ⟨by linarith, by linarith⟩
  · intro habel
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((Metric.tendsto_nhds.mp habel) (ε / 2) (half_pos hε))
    obtain ⟨l, hl_pos, hl_le1, hl_lt⟩ := eventually_pos_and_lt hδ_pos
    have hl_in : l ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hl_pos] using hl_lt, hl_pos⟩
    have hl_mem : 0 < l ∧ l ≤ 1 := ⟨hl_pos, hl_le1⟩
    have hnear : dist
        (if h : 0 < l ∧ l ≤ 1 then hΨ.abelValue l h.1 h.2 else 0) (fun _ ↦ c) < ε / 2 :=
      hδ_sub hl_in
    rw [dite_eq_left hl_mem, dist_eq_norm] at hnear
    set x := hΨ.discountedFixedPoint l hl_pos hl_le1
    have hband : ∀ s : S, c - ε / 2 ≤ l * x s ∧ l * x s ≤ c + ε / 2 := fun s ↦ by
      have hs : |l * x s - c| ≤ ε / 2 := by
        have h1 : |l * x s - c| ≤ ‖hΨ.abelValue l hl_pos hl_le1 - (fun _ : S ↦ c)‖ := by
          simpa only [abelValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using
            norm_le_pi_norm (hΨ.abelValue l hl_pos hl_le1 - (fun _ : S ↦ c)) s
        exact h1.trans hnear.le
      exact ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
    have h1step_lo : ∀ s : S, x s + (c - ε / 2) ≤ Ψ x s := fun s ↦ by
      have hfix := congrFun (hΨ.discountedFixedPoint_fixed hl_pos hl_le1) s
      have hmono := hΨ.mono (fun t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; linarith [(hband t).1] :
        (1 - l) • x ≤ fun t ↦ x t + -(c - ε / 2)) s
      have heq := congrFun (hΨ.add_const x (-(c - ε / 2))) s
      rw [heq, hfix] at hmono; linarith
    have h1step_hi : ∀ s : S, Ψ x s ≤ x s + (c + ε / 2) := fun s ↦ by
      have hfix := congrFun (hΨ.discountedFixedPoint_fixed hl_pos hl_le1) s
      have hmono := hΨ.mono (fun t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; linarith [(hband t).2] :
        (fun t ↦ x t + -(c + ε / 2)) ≤ (1 - l) • x) s
      have heq := congrFun (hΨ.add_const x (-(c + ε / 2))) s
      rw [heq, hfix] at hmono; linarith
    have hiter_lo : ∀ n : ℕ, ∀ s : S, x s + n * (c - ε / 2) ≤ Ψ^[n] x s := by
      intro n; induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s; rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
        have hmono := hΨ.mono ih s
        rw [congrFun (hΨ.add_const x (n * (c - ε / 2))) s] at hmono
        linarith [h1step_lo s]
    have hiter_hi : ∀ n : ℕ, ∀ s : S, Ψ^[n] x s ≤ x s + n * (c + ε / 2) := by
      intro n; induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s; rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
        have hmono := hΨ.mono ih s
        rw [congrFun (hΨ.add_const x (n * (c + ε / 2))) s] at hmono
        linarith [h1step_hi s]
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * ‖x‖ / ε)
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr
      (lt_of_lt_of_le Nat.one_pos ((le_max_right N 1).trans hn))
    have hn_big : 4 * ‖x‖ / ε < n :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
    have h2x_lt : 2 * ‖x‖ / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at hn_big; linarith
    rw [dist_eq_norm]
    apply (pi_norm_lt_iff hε).mpr
    intro s
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_lt]
    have hxs : |x s| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x s
    have hdiff_s : |Ψ^[n] 0 s - Ψ^[n] x s| ≤ ‖x‖ := by
      calc |Ψ^[n] 0 s - Ψ^[n] x s|
          ≤ ‖Ψ^[n] 0 - Ψ^[n] x‖ := by
            simpa only [Real.norm_eq_abs, Pi.sub_apply] using
              norm_le_pi_norm (Ψ^[n] 0 - Ψ^[n] x) s
        _ ≤ ‖0 - x‖ := hΨ.norm_iterate_sub_le n 0 x
        _ = ‖x‖ := by simp
    have hlo_n : (n : ℝ) * (c - ε / 2) - 2 * ‖x‖ ≤ Ψ^[n] 0 s := by
      linarith [hiter_lo n s, (abs_le.mp hdiff_s).1, (abs_le.mp hxs).1]
    have hhi_n : Ψ^[n] 0 s ≤ (n : ℝ) * (c + ε / 2) + 2 * ‖x‖ := by
      linarith [hiter_hi n s, (abs_le.mp hdiff_s).2, (abs_le.mp hxs).2]
    have hlo_div : c - ε / 2 - 2 * ‖x‖ / (n : ℝ) ≤ (n : ℝ)⁻¹ * Ψ^[n] 0 s := by
      have h := mul_le_mul_of_nonneg_left hlo_n (inv_nonneg.mpr hn_pos.le)
      field_simp [hn_pos.ne'] at h ⊢; linarith
    have hhi_div : (n : ℝ)⁻¹ * Ψ^[n] 0 s ≤ c + ε / 2 + 2 * ‖x‖ / (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hhi_n (inv_nonneg.mpr hn_pos.le)
      field_simp [hn_pos.ne'] at h ⊢; linarith
    exact ⟨by linarith, by linarith⟩

end IsShapleyLikeOperator

end AbstractShapley

/-! ### Part 2: Classical scalar Abelian theorem (Cesàro → Abel) -/

section ClassicalAbelian

/-- **Classical Abelian theorem** for bounded real sequences: Cesàro convergence implies Abel
convergence as `λ → 0⁺`. -/
@[main_result, folklore]
theorem abel_of_cesaro_tendsto {a : ℕ → ℝ} {L M : ℝ}
    (hb : ∀ n, |a n| ≤ M)
    (hces : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n, a k) atTop (𝓝 L)) :
    Tendsto (fun l : ℝ ↦ l * ∑' k : ℕ, (1 - l) ^ k * a k) (𝓝[>] 0) (𝓝 L) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (a 0)).trans (hb 0)
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, a k
  have hsk_le : ∀ n : ℕ, |s n| ≤ (n : ℝ) * M := fun n ↦ by
    calc |∑ j ∈ Finset.range n, a j|
        ≤ ∑ j ∈ Finset.range n, |a j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, M := Finset.sum_le_sum fun j _ ↦ hb j
      _ = (n : ℝ) * M := by simp
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hces) (ε / 2) (half_pos hε))
  set C_head : ℝ := ((N : ℝ) * (N : ℝ)) * (M + |L|)
  have hhead_lim : Tendsto (fun l : ℝ ↦ l ^ 2 * C_head) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun l : ℝ ↦ l ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h0.mul_const C_head
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hhead_lim.eventually (gt_mem_nhds (half_pos hε))]
    with l hl_pos hl_le1 hhead_lt
  set q : ℝ := 1 - l
  have hl_p : 0 < l := hl_pos
  have hq_nn : 0 ≤ q := sub_nonneg.mpr hl_le1
  have hq_lt1 : q < 1 := by linarith
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq_nn]; exact hq_lt1
  have hsum_geom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nn hq_lt1
  have hsum_k : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable
  have hsum_kgeom : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) :=
    (hsum_k.add hsum_geom).congr fun k ↦ by push_cast; ring
  have hval_kgeom : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k = l⁻¹ ^ 2 := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).tsum_eq
    have h2 := (hasSum_geometric_of_lt_one hq_nn hq_lt1).tsum_eq
    rw [show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) =
        fun k : ℕ ↦ (k : ℝ) * q ^ k + q ^ k from
      funext fun k ↦ by push_cast; ring, hsum_k.tsum_add hsum_geom, h1, h2]
    have h1mq : 1 - q = l := by dsimp [q]; ring
    rw [h1mq]; dsimp [q]; field_simp [hl_p.ne']; ring
  have hsum_s : Summable (fun k : ℕ ↦ q ^ k * s (k + 1)) :=
    Summable.of_norm_bounded (hsum_kgeom.mul_left M) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq_nn k)]
      calc q ^ k * |s (k + 1)| ≤ q ^ k * (((k + 1 : ℕ) : ℝ) * M) :=
            mul_le_mul_of_nonneg_left (hsk_le (k + 1)) (pow_nonneg hq_nn k)
        _ = M * (((k + 1 : ℕ) : ℝ) * q ^ k) := by ring
  have hsum_prev : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else q ^ k * s k) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa only [Nat.succ_ne_zero, ↓reduceIte, pow_succ] using
      (hsum_s.mul_left q).congr fun k ↦ by ring
  have htsum_prev : ∑' k : ℕ, (if k = 0 then (0 : ℝ) else q ^ k * s k) =
      q * ∑' k : ℕ, q ^ k * s (k + 1) := by
    rw [hsum_prev.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
    rw [show (fun k : ℕ ↦ q ^ (k + 1) * s (k + 1)) = fun k ↦ q * (q ^ k * s (k + 1)) from
      funext fun k ↦ by rw [pow_succ]; ring, tsum_mul_left]
  have habel_sbp : ∑' k : ℕ, q ^ k * a k = l * ∑' k : ℕ, q ^ k * s (k + 1) := by
    have hsplit : (fun k : ℕ ↦ q ^ k * a k) =
        fun k ↦ q ^ k * s (k + 1) - (if k = 0 then 0 else q ^ k * s k) := funext fun k ↦ by
      cases k with
      | zero => simp [s]
      | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte, s, Finset.sum_range_succ]; ring
    rw [hsplit, hsum_s.tsum_sub hsum_prev, htsum_prev]; dsimp [q]; ring
  have hL_eq : L = l ^ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k * L := by
    rw [tsum_mul_right, hval_kgeom]; field_simp [hl_p.ne']
  have hdiff_eq : l ^ 2 * ∑' k : ℕ, q ^ k * s (k + 1) - L =
      l ^ 2 * ∑' k : ℕ, q ^ k * (s (k + 1) - ((k + 1 : ℕ) : ℝ) * L) := by
    nth_rw 1 [hL_eq]
    rw [← mul_sub, ← hsum_s.tsum_sub (hsum_kgeom.mul_right L)]
    congr 1; exact tsum_congr fun k ↦ by ring
  rw [Real.dist_eq, habel_sbp, ← mul_assoc, ← pow_two, hdiff_eq, abs_mul,
    abs_of_pos (sq_pos_of_pos hl_p)]
  set term : ℕ → ℝ := fun k ↦ q ^ k * |s (k + 1) - ((k + 1 : ℕ) : ℝ) * L|
  have hterm_le : ∀ k : ℕ, term k ≤ (M + |L|) * (((k + 1 : ℕ) : ℝ) * q ^ k) := fun k ↦ by
    have htri : |s (k + 1) - ((k + 1 : ℕ) : ℝ) * L| ≤ ((k + 1 : ℕ) : ℝ) * (M + |L|) := by
      have ha1 := abs_sub (s (k + 1)) (((k + 1 : ℕ) : ℝ) * L)
      have hpos_k : |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_mul ((k + 1 : ℕ) : ℝ) L, hpos_k] at ha1
      linarith [hsk_le (k + 1)]
    dsimp [term]
    calc q ^ k * |s (k + 1) - ((k + 1 : ℕ) : ℝ) * L|
        ≤ q ^ k * (((k + 1 : ℕ) : ℝ) * (M + |L|)) :=
          mul_le_mul_of_nonneg_left htri (pow_nonneg hq_nn k)
      _ = (M + |L|) * (((k + 1 : ℕ) : ℝ) * q ^ k) := by ring
  have hsum_term : Summable term :=
    Summable.of_norm_bounded (hsum_kgeom.mul_left (M + |L|)) fun k ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq_nn k) (abs_nonneg _))]
      exact hterm_le k
  have hsum_raw : Summable (fun k : ℕ ↦ q ^ k * (s (k + 1) - ((k + 1 : ℕ) : ℝ) * L)) :=
    Summable.of_norm_bounded hsum_term fun k ↦ by
      dsimp [term]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq_nn k)]
  have habs_le : |∑' k : ℕ, q ^ k * (s (k + 1) - ((k + 1 : ℕ) : ℝ) * L)| ≤ ∑' k : ℕ, term k := by
    have hn : ‖∑' k : ℕ, q ^ k * (s (k + 1) - ((k + 1 : ℕ) : ℝ) * L)‖ ≤
        ∑' k : ℕ, ‖q ^ k * (s (k + 1) - ((k + 1 : ℕ) : ℝ) * L)‖ :=
      norm_tsum_le_tsum_norm hsum_raw.norm
    have heq : (fun k : ℕ ↦ ‖q ^ k * (s (k + 1) - ((k + 1 : ℕ) : ℝ) * L)‖) = term :=
      funext fun k ↦ by
        dsimp [term]
        rw [abs_mul, abs_of_nonneg (pow_nonneg hq_nn k)]
    rw [heq, Real.norm_eq_abs] at hn
    exact hn
  have hhd : ∑ k ∈ Finset.range N, term k ≤ C_head := by
    calc ∑ k ∈ Finset.range N, term k
        ≤ ∑ _k ∈ Finset.range N, ((N : ℝ) * (M + |L|)) := Finset.sum_le_sum fun k hk ↦ by
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hk)
            have hq1 : q ^ k ≤ 1 := pow_le_one₀ hq_nn hq_lt1.le
            exact (hterm_le k).trans (by
              calc (M + |L|) * (((k + 1 : ℕ) : ℝ) * q ^ k)
                  ≤ (M + |L|) * ((N : ℝ) * 1) := by gcongr
                _ = (N : ℝ) * (M + |L|) := by ring)
      _ = C_head := by simp [C_head]; ring
  have htl : ∑' k : ℕ, term (k + N) ≤
      (ε / 2) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k := by
    have hsub_sum : Summable (fun k : ℕ ↦ (ε / 2) * (((k + N + 1 : ℕ) : ℝ) * q ^ (k + N))) :=
      ((summable_nat_add_iff N).mpr hsum_kgeom).mul_left (ε / 2)
    have hpt : ∀ k : ℕ, term (k + N) ≤
        (ε / 2) * (((k + N + 1 : ℕ) : ℝ) * q ^ (k + N)) := fun k ↦ by
      have hpos : (0 : ℝ) < (k + N + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hnear := (hN (k + N + 1) (by omega)).le
      rw [Real.dist_eq] at hnear
      have habs_s : |s (k + N + 1) - ((k + N + 1 : ℕ) : ℝ) * L| ≤
          (ε / 2) * ((k + N + 1 : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hnear hpos.le
        have heq : ((k + N + 1 : ℕ) : ℝ) * |((k + N + 1 : ℕ) : ℝ)⁻¹ * s (k + N + 1) - L| =
            |s (k + N + 1) - ((k + N + 1 : ℕ) : ℝ) * L| := by
          calc ((k + N + 1 : ℕ) : ℝ) * |((k + N + 1 : ℕ) : ℝ)⁻¹ * s (k + N + 1) - L|
              = |((k + N + 1 : ℕ) : ℝ) * (((k + N + 1 : ℕ) : ℝ)⁻¹ * s (k + N + 1) - L)| := by
                rw [abs_mul, abs_of_pos hpos]
            _ = |s (k + N + 1) - ((k + N + 1 : ℕ) : ℝ) * L| := by
                congr 1; field_simp [hpos.ne']
        linarith
      dsimp [term]
      calc q ^ (k + N) * |s (k + N + 1) - ((k + N + 1 : ℕ) : ℝ) * L|
          ≤ q ^ (k + N) * ((ε / 2) * ((k + N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left habs_s (pow_nonneg hq_nn _)
        _ = (ε / 2) * (((k + N + 1 : ℕ) : ℝ) * q ^ (k + N)) := by ring
    have htail_le := ((summable_nat_add_iff N).mpr hsum_term).tsum_le_tsum hpt hsub_sum
    have hfull_le : ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) * q ^ (k + N) ≤
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k := by
      have hsp := hsum_kgeom.sum_add_tsum_nat_add N
      have hnn : 0 ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * q ^ k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_nn _)
      linarith
    rw [tsum_mul_left] at htail_le
    exact htail_le.trans (mul_le_mul_of_nonneg_left hfull_le (half_pos hε).le)
  have hsplit_term : ∑' k : ℕ, term k ≤
      C_head + (ε / 2) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k := by
    rw [← hsum_term.sum_add_tsum_nat_add N]; linarith
  calc l ^ 2 * |∑' k : ℕ, q ^ k * (s (k + 1) - ((k + 1 : ℕ) : ℝ) * L)|
      ≤ l ^ 2 * (C_head + (ε / 2) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k) :=
        mul_le_mul_of_nonneg_left (habs_le.trans hsplit_term) (sq_nonneg l)
    _ = l ^ 2 * C_head + ε / 2 := by rw [hval_kgeom]; field_simp [hl_p.ne']
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt le_rfl
    _ = ε := add_halves ε

end ClassicalAbelian

/-! ### Part 3: Finite zero-sum dynamic games, absorbing games, and uniform value -/

section FiniteZeroSumDynamic

variable (S A B : Type*) [Fintype S]

/-- A discount-free finite zero-sum stochastic game (row minimizes, column maximizes). -/
structure FiniteZeroSumDynamicGame extends FiniteControlledProcess S (fun _ ↦ A × B) where
  /-- Stage cost function. -/
  cost : S → A × B → ℝ

namespace FiniteZeroSumDynamicGame

variable {S A B}

/-- Updates the game's discount factor. -/
def withDiscount (G : FiniteZeroSumDynamicGame S A B) (γ : NNReal) (hγ : γ < 1) :
    FiniteZeroSumGame S A B where
  jointModel := {
    toFiniteControlledProcess := G.toFiniteControlledProcess
    cost := G.cost
    discount := γ
    discount_lt_one := hγ
  }

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : FiniteZeroSumDynamicGame S A B)

/-- One-stage undiscounted payoff matrix given continuation `v`. -/
def undiscountedActionMatrix (v : S → ℝ) (s : S) (a : A) (b : B) : ℝ :=
  G.cost s (a, b) + FiniteProbability.expectation (G.transition s (a, b)) v

/-- Undiscounted one-stage Shapley operator. -/
noncomputable def undiscountedShapleyOp (v : S → ℝ) : S → ℝ :=
  fun s ↦ Game.matrixValue (G.undiscountedActionMatrix v s)

theorem isShapleyLikeOperator_undiscounted :
    IsShapleyLikeOperator G.undiscountedShapleyOp where
  mono _ _ hvw s := Game.matrixValue_mono fun a b ↦
    add_le_add le_rfl (FiniteProbability.expectation_mono (G.transition_mem s (a, b)) hvw)
  add_const v c := by
    funext s
    have hmat : G.undiscountedActionMatrix (fun t ↦ v t + c) s =
        fun a b ↦ G.undiscountedActionMatrix v s a b + c := by
      funext a b
      change G.cost s (a, b) +
        FiniteProbability.expectation (G.transition s (a, b)) (v + fun _ ↦ c) = _
      rw [FiniteProbability.expectation_add,
        FiniteProbability.expectation_const (G.transition_mem s (a, b))]
      simp only [undiscountedActionMatrix, add_assoc]
    change Game.matrixValue (G.undiscountedActionMatrix (fun t ↦ v t + c) s) = _
    rw [hmat, Game.matrixValue_add_const]; rfl
  nonexpansive v w := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).mpr
    intro s
    change |Game.matrixValue (G.undiscountedActionMatrix v s) -
      Game.matrixValue (G.undiscountedActionMatrix w s)| ≤ ‖v - w‖
    apply Game.abs_matrixValue_sub_le
    intro a b
    have heq : G.undiscountedActionMatrix v s a b - G.undiscountedActionMatrix w s a b =
        FiniteProbability.expectation (G.transition s (a, b)) v -
          FiniteProbability.expectation (G.transition s (a, b)) w := by
      simp only [undiscountedActionMatrix]; ring
    rw [heq]
    exact FiniteProbability.abs_expectation_sub_le_norm (G.transition_mem s (a, b)) v w

/-- Discounted game value at discount parameter `l`. -/
noncomputable def discountedValue (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) : S → ℝ :=
  (G.withDiscount ⟨1 - l, sub_nonneg.mpr hl1⟩ (by change 1 - l < 1; linarith)).value

/-- Discounted (Abel) normalized value `λ · v_λ`. -/
noncomputable def abelValue (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) : S → ℝ :=
  l • G.discountedValue l hl hl1

/-- Finite-horizon `n`-stage game value. -/
noncomputable def horizonValue (n : ℕ) : S → ℝ := G.undiscountedShapleyOp^[n] 0

/-- Average (`n`-stage Cesàro) game value. -/
noncomputable def cesaroValue (n : ℕ) : S → ℝ := ((n : ℝ)⁻¹) • G.horizonValue n

theorem discountedValue_eq_fixedPoint {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    G.discountedValue l hl hl1 =
      G.isShapleyLikeOperator_undiscounted.discountedFixedPoint l hl hl1 := by
  symm
  let Gd := G.withDiscount ⟨1 - l, sub_nonneg.mpr hl1⟩ (by change 1 - l < 1; linarith)
  refine Gd.value_unique ?_
  funext s
  have hfix := congrFun (G.isShapleyLikeOperator_undiscounted.discountedFixedPoint_fixed hl hl1) s
  change Game.matrixValue (Gd.actionMatrix _ s) = _
  have hmat : Gd.actionMatrix
        (G.isShapleyLikeOperator_undiscounted.discountedFixedPoint l hl hl1) s =
      G.undiscountedActionMatrix
        ((1 - l) • G.isShapleyLikeOperator_undiscounted.discountedFixedPoint l hl hl1) s := by
    funext a b
    simp only [Gd, withDiscount, FiniteZeroSumGame.actionMatrix, FiniteMDP.actionValue,
      undiscountedActionMatrix]
    change G.cost s (a, b) + (1 - l) * FiniteProbability.expectation (G.transition s (a, b)) _ =
      G.cost s (a, b) + FiniteProbability.expectation (G.transition s (a, b))
        (fun t ↦ (1 - l) * _)
    rw [FiniteProbability.expectation_mul]
  rw [hmat]; exact hfix

theorem abelValue_eq_abstract {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    G.abelValue l hl hl1 =
      G.isShapleyLikeOperator_undiscounted.abelValue l hl hl1 := by
  simp only [abelValue, IsShapleyLikeOperator.abelValue, G.discountedValue_eq_fixedPoint hl hl1]

private lemma matrixValue_scale {c : ℝ} (hc : 0 ≤ c) (M : A → B → ℝ) :
    Game.matrixValue (fun a b ↦ c * M a b) = c * Game.matrixValue M := by
  let z := Game.matrixSaddle M
  let w : Game.MatrixSaddle (fun a b ↦ c * M a b) := {
    row := z.row
    col := z.col
    isSaddle := fun p hp q hq ↦ by
      have hs : ∀ p' q', Game.matrixPayoff (fun a b ↦ c * M a b) p' q' =
          c * Game.matrixPayoff M p' q' := fun p' q' ↦ by
        simp only [Game.matrixPayoff, FiniteProbability.expectation_mul]
      rw [hs, hs]; exact mul_le_mul_of_nonneg_left (z.isSaddle p hp q hq) hc
  }
  rw [← w.payoff_eq_value]
  simp only [Game.matrixPayoff, FiniteProbability.expectation_mul]
  exact congrArg (c * ·) z.payoff_eq_value

theorem abelValue_fixed {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (s : S) :
    G.abelValue l hl hl1 s =
      Game.matrixValue (fun a b ↦
        l * G.cost s (a, b) + (1 - l) * FiniteProbability.expectation (G.transition s (a, b))
          (G.abelValue l hl hl1)) := by
  let Gd := G.withDiscount ⟨1 - l, sub_nonneg.mpr hl1⟩ (by change 1 - l < 1; linarith)
  have hfix := congrFun Gd.value_fixed s
  have hmat : (fun a b ↦
      l * G.cost s (a, b) + (1 - l) * FiniteProbability.expectation (G.transition s (a, b))
        (G.abelValue l hl hl1)) =
      fun a b ↦ l * Gd.actionMatrix Gd.value s a b := by
    funext a b
    simp only [Gd, withDiscount, FiniteZeroSumGame.actionMatrix, FiniteMDP.actionValue, abelValue]
    change l * G.cost s (a, b) + (1 - l) * FiniteProbability.expectation (G.transition s (a, b))
        (fun t ↦ l * Gd.value t) =
      l * (G.cost s (a, b) + (1 - l) * FiniteProbability.expectation
        (G.transition s (a, b)) Gd.value)
    rw [FiniteProbability.expectation_mul]; ring
  rw [hmat, matrixValue_scale hl.le]
  change l * Gd.value s = l * Game.matrixValue (Gd.actionMatrix Gd.value s)
  rw [show Game.matrixValue (Gd.actionMatrix Gd.value s) = Gd.shapleyOperator Gd.value s from rfl,
    hfix]

theorem norm_undiscountedShapleyOp_zero_le [Nonempty S] {M : ℝ} (hM : ∀ s ab, |G.cost s ab| ≤ M) :
    ‖G.undiscountedShapleyOp 0‖ ≤ M := by
  have hM_nn : 0 ≤ M := by
    obtain ⟨s⟩ := ‹Nonempty S›; obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b⟩ := ‹Nonempty B›
    exact (abs_nonneg _).trans (hM s (a, b))
  apply (pi_norm_le_iff_of_nonneg hM_nn).mpr
  intro s
  change |Game.matrixValue (G.undiscountedActionMatrix 0 s)| ≤ M
  let z := Game.matrixSaddle (G.undiscountedActionMatrix 0 s)
  rw [← z.payoff_eq_value]
  apply FiniteProbability.abs_expectation_le z.row.2; intro a
  apply FiniteProbability.abs_expectation_le z.col.2; intro b
  simpa [undiscountedActionMatrix, FiniteProbability.expectation] using hM s (a, b)

/-- Formalized result `abelValue_norm_sub_le` ([maitra1996]; differs from the cited statement in
scope). -/
@[main_result, cite maitra1996 "Lipschitz regularity of discounted values" (relation := adapted)]
theorem abelValue_norm_sub_le [Nonempty S] {M l μ : ℝ} (hM : ∀ s ab, |G.cost s ab| ≤ M)
    (hl : 0 < l) (hl1 : l ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ‖G.abelValue l hl hl1 - G.abelValue μ hμ hμ1‖ ≤ (2 * M / max l μ) * |l - μ| := by
  rw [G.abelValue_eq_abstract hl hl1, G.abelValue_eq_abstract hμ hμ1]
  have h := G.isShapleyLikeOperator_undiscounted.abelValue_norm_sub_le hl hl1 hμ hμ1
  have h0 := G.norm_undiscountedShapleyOp_zero_le hM
  have hmax : 0 < max l μ := lt_max_of_lt_left hl
  exact h.trans (by gcongr)

theorem abelValue_mono_cost (G₁ G₂ : FiniteZeroSumDynamicGame S A B)
    (hproc : G₁.toFiniteControlledProcess = G₂.toFiniteControlledProcess)
    (hcost : ∀ s ab, G₁.cost s ab ≤ G₂.cost s ab)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    G₁.abelValue l hl hl1 ≤ G₂.abelValue l hl hl1 := by
  have hle : G₁.isShapleyLikeOperator_undiscounted.discountedFixedPoint l hl hl1 ≤
      G₂.isShapleyLikeOperator_undiscounted.discountedFixedPoint l hl hl1 :=
    G₁.isShapleyLikeOperator_undiscounted.discountedFixedPoint_le_of_supersolution hl hl1 fun t ↦ by
      have hfix := congrFun
        (G₂.isShapleyLikeOperator_undiscounted.discountedFixedPoint_fixed hl hl1) t
      refine (Game.matrixValue_mono fun a b ↦ ?_).trans_eq hfix
      simp only [undiscountedActionMatrix, hproc]
      exact add_le_add (hcost t (a, b)) le_rfl
  intro s
  rw [G₁.abelValue_eq_abstract hl hl1, G₂.abelValue_eq_abstract hl hl1]
  exact mul_le_mul_of_nonneg_left (hle s) hl.le

/-- **Lehrer–Sorin uniform Tauberian theorem for finite zero-sum stochastic games.**
Adapted from [maitra1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite maitra1996 "Tauberian equivalence for finite zero-sum stochastic games"
  (relation := adapted)]
theorem lehrer_sorin_tauberian_iff (c : ℝ) :
    Tendsto G.cesaroValue atTop (𝓝 (fun _ ↦ c)) ↔
      Tendsto (fun l : ℝ ↦
        if h : 0 < l ∧ l ≤ 1 then G.abelValue l h.1 h.2 else 0) (𝓝[>] 0) (𝓝 (fun _ ↦ c)) := by
  have h := G.isShapleyLikeOperator_undiscounted.lehrer_sorin_tauberian_iff c
  have hfn : (fun l : ℝ ↦ if h : 0 < l ∧ l ≤ 1 then G.abelValue l h.1 h.2 else 0) =
      fun l : ℝ ↦ if h : 0 < l ∧ l ≤ 1 then
        G.isShapleyLikeOperator_undiscounted.abelValue l h.1 h.2 else 0 :=
    funext fun l ↦ by
      by_cases hl : 0 < l ∧ l ≤ 1
      · rw [dite_eq_left hl, dite_eq_left hl, G.abelValue_eq_abstract hl.1 hl.2]
      · rw [dite_eq_right hl, dite_eq_right hl]
  rw [hfn]; exact h

/-! #### Absorbing game foundations -/

/-- An absorbing zero-sum game with unique non-absorbing state `s₀` and absorbing costs `r`. -/
def IsAbsorbingGame [DecidableEq S] (s₀ : S) (r : S → ℝ) : Prop :=
  ∀ s, s ≠ s₀ → ∀ a b,
    G.transition s (a, b) = (fun t ↦ if t = s then 1 else 0) ∧ G.cost s (a, b) = r s

/-- Probability of remaining in the absorbing state `s₀`. -/
def stayProb (s₀ : S) (a : A) (b : B) : ℝ := G.transition s₀ (a, b) s₀
/-- Probability of exiting state `s₀`. -/
def absorbProb (s₀ : S) (a : A) (b : B) : ℝ := 1 - G.stayProb s₀ a b
/-- One-stage absorption reward at state `s₀`. -/
def absorbReward [DecidableEq S] (s₀ : S) (r : S → ℝ) (a : A) (b : B) : ℝ :=
  ∑ s ∈ Finset.univ.erase s₀, G.transition s₀ (a, b) s * r s

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem absorbProb_nonneg (s₀ : S) (a : A) (b : B) : 0 ≤ G.absorbProb s₀ a b := by
  have hsum := Finset.single_le_sum (fun s _ ↦ (G.transition_mem s₀ (a, b)).1 s)
    (Finset.mem_univ s₀)
  have h1 := (G.transition_mem s₀ (a, b)).2
  simp only [absorbProb, stayProb]; linarith

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem stayProb_nonneg (s₀ : S) (a : A) (b : B) : 0 ≤ G.stayProb s₀ a b :=
  (G.transition_mem s₀ (a, b)).1 s₀

theorem abelValue_absorbing_state [DecidableEq S] {s₀ : S} {r : S → ℝ}
    (habs : G.IsAbsorbingGame s₀ r) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    {s : S} (hs : s ≠ s₀) :
    G.abelValue l hl hl1 s = r s := by
  have hfix := G.abelValue_fixed hl hl1 s
  have hmat : (fun a b ↦
      l * G.cost s (a, b) + (1 - l) * FiniteProbability.expectation (G.transition s (a, b))
        (G.abelValue l hl hl1)) =
      fun _ _ ↦ l * r s + (1 - l) * G.abelValue l hl hl1 s := by
    funext a b
    rw [(habs s hs a b).2, (habs s hs a b).1, FiniteProbability.expectation]
    simp
  rw [hmat] at hfix
  have hconst : Game.matrixValue (fun (_ : A) (_ : B) ↦
      l * r s + (1 - l) * G.abelValue l hl hl1 s) =
      l * r s + (1 - l) * G.abelValue l hl hl1 s := by
    let z := Game.matrixSaddle (fun (_ : A) (_ : B) ↦
      l * r s + (1 - l) * G.abelValue l hl hl1 s)
    rw [← z.payoff_eq_value]
    simp only [Game.matrixPayoff, FiniteProbability.expectation_const z.col.2,
      FiniteProbability.expectation_const z.row.2]
  rw [hconst] at hfix
  have : l * (G.abelValue l hl hl1 s - r s) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hl.ne')

/-- **Scalar fixed-point reduction for finite absorbing games.** -/
@[main_result, folklore]
theorem absorbing_discounted_value_eq_fixedPoint [DecidableEq S] {s₀ : S} {r : S → ℝ}
    (habs : G.IsAbsorbingGame s₀ r) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    G.abelValue l hl hl1 s₀ = Game.matrixValue (fun a b ↦
      l * G.cost s₀ (a, b) + (1 - l) *
        (G.absorbReward s₀ r a b + G.stayProb s₀ a b * G.abelValue l hl hl1 s₀)) := by
  conv_lhs => rw [G.abelValue_fixed hl hl1 s₀]
  congr 1; funext a b; congr 2
  rw [FiniteProbability.expectation, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), add_comm]
  simp only [stayProb, absorbReward]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [G.abelValue_absorbing_state habs hl hl1 (Finset.ne_of_mem_erase hs)]

/-- **Unique-root convergence for finite absorbing games** (both Abel `v_λ(s₀)` and Cesàro
`v_n(s₀)` converge to `x₀` with no constant-reward assumption across absorbing states). -/
@[main_result, folklore]
theorem absorbing_abel_and_cesaro_unique_root_tendsto [DecidableEq S] {s₀ : S} {r : S → ℝ}
    (habs : G.IsAbsorbingGame s₀ r) {x₀ : ℝ}
    (huniq : ∀ x : ℝ,
      Game.matrixValue (fun a b ↦ G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x) = 0 ↔
        x = x₀) :
    Tendsto (fun l : ℝ ↦
      if h : 0 < l ∧ l ≤ 1 then G.abelValue l h.1 h.2 s₀ else 0) (𝓝[>] 0) (𝓝 x₀) ∧
    Tendsto (fun n : ℕ ↦ G.cesaroValue n s₀) atTop (𝓝 x₀) := by
  set ψ : ℝ → ℝ := fun x ↦
    Game.matrixValue (fun a b ↦ G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x)
  have hψ_anti : Antitone ψ := fun x y hxy ↦ Game.matrixValue_mono fun a b ↦ by
    linarith [mul_le_mul_of_nonneg_left hxy (G.absorbProb_nonneg s₀ a b)]
  have hψ_zero : ψ x₀ = 0 := (huniq x₀).mpr rfl
  have hψ_pos : ∀ ε > 0, 0 < ψ (x₀ - ε) := fun ε hε ↦
    lt_of_le_of_ne (hψ_zero ▸ hψ_anti (by linarith)) fun h ↦ by
      have := (huniq (x₀ - ε)).mp h.symm; linarith
  have hψ_neg : ∀ ε > 0, ψ (x₀ + ε) < 0 := fun ε hε ↦
    lt_of_le_of_ne (hψ_zero ▸ hψ_anti (by linarith)) fun h ↦ by
      have := (huniq (x₀ + ε)).mp h; linarith
  set M_g : ℝ := (Finset.univ : Finset (A × B)).sup' Finset.univ_nonempty
    (fun ab ↦ |G.cost s₀ ab|)
  have hg_le : ∀ a b, |G.cost s₀ (a, b)| ≤ M_g := fun a b ↦
    Finset.le_sup' (fun ab : A × B ↦ |G.cost s₀ ab|) (Finset.mem_univ (a, b))
  constructor
  · rw [Metric.tendsto_nhds]; intro ε hε
    have hpPos : 0 < ψ (x₀ - ε / 2) := hψ_pos (ε / 2) (half_pos hε)
    have hpNeg : ψ (x₀ + ε / 2) < 0 := hψ_neg (ε / 2) (half_pos hε)
    have hphi_lim : ∀ x : ℝ, Tendsto
        (fun l : ℝ ↦ Game.matrixValue (fun a b ↦
          l * (G.cost s₀ (a, b) - x) +
            (1 - l) * (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x)))
        (𝓝[>] 0) (𝓝 (ψ x)) := fun x ↦ by
      set B_x : ℝ := (Finset.univ : Finset (A × B)).sup' Finset.univ_nonempty
        (fun ab ↦ |G.cost s₀ ab - x| +
          |G.absorbReward s₀ r ab.1 ab.2 - G.absorbProb s₀ ab.1 ab.2 * x|)
      rw [Metric.tendsto_nhds]; intro η hη
      have hlin : Tendsto (fun l : ℝ ↦ l * B_x) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const B_x
      filter_upwards [self_mem_nhdsWithin, hlin.eventually (gt_mem_nhds hη)] with l hl_pos hlt
      rw [Real.dist_eq]
      refine (Game.abs_matrixValue_sub_le fun a b ↦ ?_).trans_lt hlt
      have heq : l * (G.cost s₀ (a, b) - x) +
          (1 - l) * (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x) -
          (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x) =
          l * ((G.cost s₀ (a, b) - x) -
            (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x)) := by ring
      rw [heq, abs_mul, abs_of_pos hl_pos]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (Finset.le_sup' (f := fun ab : A × B ↦
          |G.cost s₀ ab - x| + |G.absorbReward s₀ r ab.1 ab.2 - G.absorbProb s₀ ab.1 ab.2 * x|)
          (Finset.mem_univ (a, b)))) hl_pos.le
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      (hphi_lim (x₀ - ε / 2)).eventually (lt_mem_nhds hpPos),
      (hphi_lim (x₀ + ε / 2)).eventually (gt_mem_nhds hpNeg)]
      with l hl_pos hl_le1 hgt hlt
    have hl_mem : 0 < l ∧ l ≤ 1 := ⟨hl_pos, hl_le1⟩
    rw [dite_eq_left hl_mem, Real.dist_eq]
    set v := G.abelValue l hl_pos hl_le1 s₀
    have hphi_v : Game.matrixValue (fun a b ↦
        l * (G.cost s₀ (a, b) - v) +
          (1 - l) * (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * v)) = 0 := by
      have hf := G.absorbing_discounted_value_eq_fixedPoint habs hl_pos hl_le1
      have hshift : (fun a b ↦
          l * (G.cost s₀ (a, b) - v) +
            (1 - l) * (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * v)) =
          fun a b ↦ (l * G.cost s₀ (a, b) + (1 - l) *
            (G.absorbReward s₀ r a b + G.stayProb s₀ a b * v)) + (-v) := by
        funext a b; simp only [absorbProb]; ring
      rw [hshift, Game.matrixValue_add_const, ← hf]; ring
    have hphi_anti : Antitone (fun x ↦ Game.matrixValue (fun a b ↦
        l * (G.cost s₀ (a, b) - x) +
          (1 - l) * (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x))) :=
      fun x y hxy ↦ Game.matrixValue_mono fun a b ↦ by
        have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left hxy (G.cost s₀ (a, b))) hl_pos.le
        have h2 := mul_le_mul_of_nonneg_left
          (show G.absorbReward s₀ r a b - G.absorbProb s₀ a b * y ≤
              G.absorbReward s₀ r a b - G.absorbProb s₀ a b * x by
            linarith [mul_le_mul_of_nonneg_left hxy (G.absorbProb_nonneg s₀ a b)])
          (sub_nonneg.mpr hl_le1)
        linarith
    have hlo : x₀ - ε / 2 ≤ v := by
      by_contra hlt'; push Not at hlt'; linarith [hphi_anti hlt'.le]
    have hhi : v ≤ x₀ + ε / 2 := by
      by_contra hlt'; push Not at hlt'; linarith [hphi_anti hlt'.le]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hV_abs : ∀ n : ℕ, ∀ s : S, s ≠ s₀ → G.horizonValue n s = (n : ℝ) * r s := by
      intro n; induction n with
      | zero => intro s _; simp [horizonValue]
      | succ n ih =>
        intro s hs; rw [horizonValue, Function.iterate_succ_apply']
        change Game.matrixValue (G.undiscountedActionMatrix (G.horizonValue n) s) = _
        have hmat : G.undiscountedActionMatrix (G.horizonValue n) s =
            fun _ _ ↦ ((n + 1 : ℕ) : ℝ) * r s := by
          funext a b
          simp only [undiscountedActionMatrix, (habs s hs a b).2, (habs s hs a b).1,
            FiniteProbability.expectation, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, ih s hs]
          push_cast; ring
        rw [hmat]
        let z := Game.matrixSaddle (fun (_ : A) (_ : B) ↦ ((n + 1 : ℕ) : ℝ) * r s)
        rw [← z.payoff_eq_value]
        simp only [Game.matrixPayoff, FiniteProbability.expectation_const z.col.2,
          FiniteProbability.expectation_const z.row.2]
    have hV_rec : ∀ n : ℕ, G.horizonValue (n + 1) s₀ =
        Game.matrixValue (fun a b ↦
          G.cost s₀ (a, b) + (n : ℝ) * G.absorbReward s₀ r a b +
            G.stayProb s₀ a b * G.horizonValue n s₀) := by
      intro n; rw [horizonValue, Function.iterate_succ_apply']
      change Game.matrixValue (G.undiscountedActionMatrix (G.horizonValue n) s₀) = _
      congr 1; funext a b
      simp only [undiscountedActionMatrix, absorbReward, stayProb, FiniteProbability.expectation,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), add_assoc]
      congr 1; rw [Finset.mul_sum, add_comm]; congr 1
      exact Finset.sum_congr rfl fun s hs ↦ by
        rw [hV_abs n s (Finset.ne_of_mem_erase hs)]; ring
    rw [Metric.tendsto_nhds]; intro ε hε
    set pPos := ψ (x₀ - ε / 2)
    set pNeg := ψ (x₀ + ε / 2)
    have hpPos : 0 < pPos := hψ_pos (ε / 2) (half_pos hε)
    have hpNeg : pNeg < 0 := hψ_neg (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt
      (max ((M_g + |x₀ + ε / 2|) / (-pNeg)) ((M_g + |x₀ - ε / 2|) / pPos))
    set C_hi : ℝ := max 0 (G.horizonValue N₁ s₀ - (N₁ : ℝ) * (x₀ + ε / 2))
    set C_lo : ℝ := max 0 ((N₁ : ℝ) * (x₀ - ε / 2) - G.horizonValue N₁ s₀)
    have hup_ind : ∀ k : ℕ,
        G.horizonValue (N₁ + k) s₀ ≤ ((N₁ + k : ℕ) : ℝ) * (x₀ + ε / 2) + C_hi := by
      intro k; induction k with
      | zero =>
        simp only [add_zero]
        linarith [le_max_right 0 (G.horizonValue N₁ s₀ - (N₁ : ℝ) * (x₀ + ε / 2))]
      | succ k ih =>
        set n := N₁ + k
        have hn_hi : (M_g + |x₀ + ε / 2|) / (-pNeg) ≤ (n : ℝ) :=
          ((le_max_left _ _).trans hN₁.le).trans (Nat.cast_le.mpr (Nat.le_add_right N₁ k))
        have hn_pneg : (n : ℝ) * pNeg + M_g ≤ x₀ + ε / 2 := by
          have := mul_le_mul_of_nonneg_right hn_hi (by linarith : 0 ≤ -pNeg)
          rw [div_mul_cancel₀ _ (by linarith : -pNeg ≠ 0)] at this
          linarith [neg_abs_le (x₀ + ε / 2)]
        have hstep : G.horizonValue (n + 1) s₀ ≤ ((n + 1 : ℕ) : ℝ) * (x₀ + ε / 2) + C_hi := by
          rw [hV_rec n]
          have hle1 : Game.matrixValue (fun a b ↦
              G.cost s₀ (a, b) + (n : ℝ) * G.absorbReward s₀ r a b +
                G.stayProb s₀ a b * G.horizonValue n s₀) ≤
              Game.matrixValue (fun a b ↦
                (n : ℝ) * (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * (x₀ + ε / 2)) +
                  (M_g + (n : ℝ) * (x₀ + ε / 2) + C_hi)) :=
            Game.matrixValue_mono fun a b ↦ by
              have hst := G.stayProb_nonneg s₀ a b
              have hst1 : G.stayProb s₀ a b ≤ 1 := by
                have := G.absorbProb_nonneg s₀ a b; simp only [absorbProb] at this; linarith
              have hCh : 0 ≤ C_hi := le_max_left _ _
              simp only [absorbProb]
              linarith [mul_le_mul_of_nonneg_left ih hst, mul_le_mul_of_nonneg_right hst1 hCh,
                (abs_le.mp (hg_le a b)).2]
          rw [Game.matrixValue_add_const, matrixValue_scale (Nat.cast_nonneg n)] at hle1
          push_cast; linarith
        simpa only [n, Nat.add_assoc] using hstep
    have hlo_ind : ∀ k : ℕ,
        ((N₁ + k : ℕ) : ℝ) * (x₀ - ε / 2) - C_lo ≤ G.horizonValue (N₁ + k) s₀ := by
      intro k; induction k with
      | zero =>
        simp only [add_zero]
        linarith [le_max_right 0 ((N₁ : ℝ) * (x₀ - ε / 2) - G.horizonValue N₁ s₀)]
      | succ k ih =>
        set n := N₁ + k
        have hn_lo : (M_g + |x₀ - ε / 2|) / pPos ≤ (n : ℝ) :=
          ((le_max_right _ _).trans hN₁.le).trans (Nat.cast_le.mpr (Nat.le_add_right N₁ k))
        have hn_ppos : x₀ - ε / 2 ≤ (n : ℝ) * pPos - M_g := by
          have := mul_le_mul_of_nonneg_right hn_lo hpPos.le
          rw [div_mul_cancel₀ _ hpPos.ne'] at this
          linarith [le_abs_self (x₀ - ε / 2)]
        have hstep : ((n + 1 : ℕ) : ℝ) * (x₀ - ε / 2) - C_lo ≤ G.horizonValue (n + 1) s₀ := by
          rw [hV_rec n]
          have hle1 : Game.matrixValue (fun a b ↦
                (n : ℝ) * (G.absorbReward s₀ r a b - G.absorbProb s₀ a b * (x₀ - ε / 2)) +
                  (-M_g + (n : ℝ) * (x₀ - ε / 2) - C_lo)) ≤
              Game.matrixValue (fun a b ↦
                G.cost s₀ (a, b) + (n : ℝ) * G.absorbReward s₀ r a b +
                  G.stayProb s₀ a b * G.horizonValue n s₀) :=
            Game.matrixValue_mono fun a b ↦ by
              have hst := G.stayProb_nonneg s₀ a b
              have hst1 : G.stayProb s₀ a b ≤ 1 := by
                have := G.absorbProb_nonneg s₀ a b; simp only [absorbProb] at this; linarith
              have hCl : 0 ≤ C_lo := le_max_left _ _
              simp only [absorbProb]
              linarith [mul_le_mul_of_nonneg_left ih hst, mul_le_mul_of_nonneg_right hst1 hCl,
                (abs_le.mp (hg_le a b)).1]
          rw [Game.matrixValue_add_const, matrixValue_scale (Nat.cast_nonneg n)] at hle1
          push_cast; linarith
        simpa only [n, Nat.add_assoc] using hstep
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * max C_hi C_lo / ε)
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn_ge1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn
    have hn_ge2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr
      (lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hn))
    have hhi_n : G.horizonValue n s₀ ≤ (n : ℝ) * (x₀ + ε / 2) + C_hi := by
      have := hup_ind (n - N₁); rwa [Nat.add_sub_cancel' hn_ge1] at this
    have hlo_n : (n : ℝ) * (x₀ - ε / 2) - C_lo ≤ G.horizonValue n s₀ := by
      have := hlo_ind (n - N₁); rwa [Nat.add_sub_cancel' hn_ge1] at this
    have hC_lt : max C_hi C_lo / (n : ℝ) < ε / 2 := by
      have hb2 : 2 * max C_hi C_lo / ε < n := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn_ge2)
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at hb2; linarith
    rw [Real.dist_eq, cesaroValue, Pi.smul_apply, smul_eq_mul, abs_lt]
    have hup_d : (n : ℝ)⁻¹ * G.horizonValue n s₀ ≤ x₀ + ε / 2 + C_hi / (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hhi_n (inv_nonneg.mpr hn_pos.le)
      field_simp [hn_pos.ne'] at h ⊢; linarith
    have hlo_d : x₀ - ε / 2 - C_lo / (n : ℝ) ≤ (n : ℝ)⁻¹ * G.horizonValue n s₀ := by
      have h := mul_le_mul_of_nonneg_left hlo_n (inv_nonneg.mpr hn_pos.le)
      field_simp [hn_pos.ne'] at h ⊢; linarith
    have hc1 := (div_le_div_of_nonneg_right (le_max_left C_hi C_lo) hn_pos.le).trans_lt hC_lt
    have hc2 := (div_le_div_of_nonneg_right (le_max_right C_hi C_lo) hn_pos.le).trans_lt hC_lt
    exact ⟨by linarith, by linarith⟩

/-! #### Uniform value (Mertens–Neyman) verification predicate -/

/-- Predicate stating that a stochastic game has uniform value `vStar`. -/
def HasUniformValue (vStar : S → ℝ) : Prop :=
  ∀ ε > 0, (∃ N : ℕ, ∀ n ≥ N, ∀ s, |G.cesaroValue n s - vStar s| ≤ ε) ∧
    (∃ δ > 0, ∀ l (hl : 0 < l) (hl1 : l ≤ 1), l < δ →
      ∀ s, |G.abelValue l hl hl1 s - vStar s| ≤ ε)

@[main_result, folklore]
theorem HasUniformValue.cesaro_and_abel_tendsto {G : FiniteZeroSumDynamicGame S A B}
    {vStar : S → ℝ} (h : G.HasUniformValue vStar) :
    Tendsto G.cesaroValue atTop (𝓝 vStar) ∧
    Tendsto (fun l : ℝ ↦
      if hl : 0 < l ∧ l ≤ 1 then G.abelValue l hl.1 hl.2 else 0) (𝓝[>] 0) (𝓝 vStar) := by
  constructor
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨⟨N, hN⟩, _⟩ := h (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun s ↦ by
      simpa [Real.norm_eq_abs] using hN n hn s) (half_lt_self hε)
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨δ, hδ_pos, hδ⟩⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)]
      with l hl_pos hl_le1 hl_lt
    have hl_mem : 0 < l ∧ l ≤ 1 := ⟨hl_pos, hl_le1⟩
    rw [dite_eq_left hl_mem, dist_eq_norm]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun s ↦ by
      simpa [Real.norm_eq_abs] using hδ l hl_pos hl_le1 hl_lt s) (half_lt_self hε)

end FiniteZeroSumDynamicGame

end FiniteZeroSumDynamic

end OptimizationDynamics
