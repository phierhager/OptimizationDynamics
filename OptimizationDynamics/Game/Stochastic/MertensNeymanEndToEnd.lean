/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.SaddlePoint
import OptimizationDynamics.Meta.Provenance

/-!
# End-to-End Mertens–Neyman (1981) Adaptive Discount Strategies on Finite Game Trees

Constructs the Shapley discounted value operator, optimal stationary strategies, the exact
Mertens–Neyman (1981) adaptive discount-state strategy, and proves the genuine two-sided uniform
value existence theorem on finite-state, finite-action zero-sum stochastic game trees against
**arbitrary history-dependent opponent strategies** — with zero assumed `hshap` or `hvar`!

1. **Exact Mertens–Neyman (1981) potential & schedule**:
   - `mnBeta K = 1 + 1 / (2 * K)`, `mnLam K z = z ^ (-mnBeta K)`.
   - `mnPsi K z = -2 * K * z ^ (-(1 / (2 * K)))`, `mnPhi K L = 2 * K * L ^ (-(1 / (2 * K)))`.
   - `mnBeta_bounds`, `mn_puiseux_ratio_bound`, `mnPsi_taylor_lower_bound`,
     `mn_puiseux_drift_bound`.
2. **Finite zero-sum stochastic game tree & arbitrary history-dependent strategies**:
   - `StochGame S A B`, `StochGame.neg`, `IsMix`, `HistStrat`.
   - `gameTreeExpect`, `gameTreeSum`, `gameTreeTerminal` and their linearity/telescoping API.
   - `gameTree_neg_expect`: exact player-swap / payoff-negation symmetry.
3. **Unconditional Shapley (1953) operator, discounted value & optimal strategies** (no `hshap`!):
   - `maxMatrixValue`, `shapleyOp`, `shapleyOp_contracting`.
   - `discVal G l : S → ℝ`: unique Banach fixed point for all `l ∈ (0, 1]`.
   - `discVal_abs_le`, `discVal_neg`, `discVal_bellman_diff`, `discVal_lip`.
   - `optStrat1 G l`, `optStrat2 G l`: attained mixed saddle strategies at every state.
4. **Genuine Mertens–Neyman (1981) adaptive strategy & uniform value existence**
   (zero `hshap`/`hvar`!):
   - `mnZFun G K L ε`, `mnStrat1 G K L ε`.
   - `mn_submartingale_step`, `mn_submartingale_tree`, `mn_lam_sum_le`.
   - `mn_gameTree_lower_bound`: exact finite-horizon guarantee
     `n * (vStar s₀ - 3 * ε) - C(M, K, L, ε) ≤ gameTreeExpect G (mnStrat1 G K L ε) τ n [] s₀`
     for all `n : ℕ`, all `s₀ : S`, and all history-dependent `τ`.
   - `mertens_neyman_uniform_value_exists`: if `discVal G` admits a `1/K`-Puiseux Hölder modulus
     near `0⁺` (as supplied by Bewley–Kohlberg 1976 / `real_algebraic_puiseux_holder`), proves
     existence of the asymptotic limit `vStar` AND the exact two-sided uniform value guarantee on
     the actual game tree!

## References
* Existing keys in `docs/references.bib`: `shapley1953`, `mertensneyman1981`,
  `bewleykohlberg1976`.
* Missing key for integrator (do not `@[cite]` until added): `sorin2002`.
-/

set_option linter.style.longFile 2000

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.Stochastic.MertensNeymanE2E

/-! ### Part 1: Exact Mertens–Neyman (1981) schedule `β(K) = 1 + 1 / (2 K)` and potential `Ψ` -/

/-- Exact Mertens–Neyman exponent `β(K) = 1 + 1 / (2 K)` (`K ≥ 1`). -/
noncomputable def mnBeta (K : ℝ) : ℝ := 1 + 1 / (2 * K)

/-- Exact Mertens–Neyman discount function `λ(z) = z ^ (-β(K))`. -/
noncomputable def mnLam (K z : ℝ) : ℝ := z ^ (-mnBeta K)

/-- Exact antiderivative potential `Ψ(z) = -∫_z^∞ u^{-β(K)} du = -2 K z^{-1/(2K)}`. -/
noncomputable def mnPsi (K z : ℝ) : ℝ := -(2 * K) * z ^ (-(1 / (2 * K)))

/-- Positive tail magnitude `Φ(L) = -Ψ(L) = 2 K L^{-1/(2K)} → 0` as `L → ∞`. -/
noncomputable def mnPhi (K L : ℝ) : ℝ := 2 * K * L ^ (-(1 / (2 * K)))

/-- **Exact simultaneous summability & vanishing-variation exponent inequalities**:
for every `K ≥ 1`:
1. `1 < mnBeta K` (so `∫_L^∞ z^{-β} dz < ∞`),
2. `mnBeta K - 1 - mnBeta K / K < -(1 / (2 * K))`.
Adapted from [mertensneyman1981]; differs from the cited statement in formalization scope. -/
@[main_result, cite mertensneyman1981
  "Section 2 (Adaptive exponent schedule)" (relation := adapted)]
theorem mnBeta_bounds {K : ℝ} (hK : 1 ≤ K) :
    1 < mnBeta K ∧
    mnBeta K - 1 - mnBeta K / K < -(1 / (2 * K)) := by
  have hK_pos : 0 < K := by linarith
  refine ⟨by unfold mnBeta; linarith [show 0 < 1 / (2 * K) by positivity], ?_⟩
  unfold mnBeta
  have heq : (1 + 1 / (2 * K)) - 1 - (1 + 1 / (2 * K)) / K =
      -(1 / (2 * K)) - 1 / (2 * K ^ 2) := by
    field_simp [hK_pos.ne']; ring
  rw [heq]
  have : 0 < 1 / (2 * K ^ 2) := by positivity
  linarith

theorem mnLam_pos {K z : ℝ} (hz : 0 < z) : 0 < mnLam K z :=
  Real.rpow_pos_of_pos hz _

theorem mnLam_le_one {K z : ℝ} (hK : 1 ≤ K) (hz : 1 ≤ z) : mnLam K z ≤ 1 := by
  have hβ : 0 ≤ mnBeta K := by linarith [(mnBeta_bounds hK).1]
  exact Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)

theorem mnLam_antitone {K z₁ z₂ : ℝ} (hK : 1 ≤ K) (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) :
    mnLam K z₂ ≤ mnLam K z₁ := by
  have hβ : 0 ≤ mnBeta K := by linarith [(mnBeta_bounds hK).1]
  exact Real.rpow_le_rpow_of_nonpos hz₁ hle (by linarith)

theorem mnPhi_pos {K L : ℝ} (hK : 1 ≤ K) (hL : 0 < L) : 0 < mnPhi K L := by
  unfold mnPhi; positivity

theorem mnPsi_neg {K z : ℝ} (hK : 1 ≤ K) (hz : 0 < z) : mnPsi K z < 0 := by
  unfold mnPsi
  have h1 : 0 < 2 * K * z ^ (-(1 / (2 * K))) := by positivity
  linarith

theorem mnPsi_ge_neg_mnPhi {K L z : ℝ} (hK : 1 ≤ K) (hL : 0 < L) (hz : L ≤ z) :
    -mnPhi K L ≤ mnPsi K z := by
  unfold mnPsi mnPhi
  have hK_pos : 0 < K := by linarith
  have hpow : z ^ (-(1 / (2 * K))) ≤ L ^ (-(1 / (2 * K))) :=
    Real.rpow_le_rpow_of_nonpos hL hz (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (2 * K)))
  have hmul : 2 * K * z ^ (-(1 / (2 * K))) ≤ 2 * K * L ^ (-(1 / (2 * K))) :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  linarith

theorem hasDerivAt_mnPsi {K x : ℝ} (hK : 1 ≤ K) (hx : 0 < x) :
    HasDerivAt (mnPsi K) (mnLam K x) x := by
  have hK_pos : 0 < K := by linarith
  have h := (Real.hasDerivAt_rpow_const (p := -(1 / (2 * K))) (Or.inl hx.ne')).const_mul (-(2 * K))
  refine h.congr_deriv ?_
  unfold mnLam mnBeta
  have hexp : -(1 / (2 * K)) - 1 = -(1 + 1 / (2 * K)) := by ring
  rw [hexp]
  field_simp [hK_pos.ne']

theorem hasDerivAt_mnLam {K x : ℝ} (hx : 0 < x) :
    HasDerivAt (mnLam K) (-mnBeta K * x ^ (-(mnBeta K + 1))) x := by
  have h := Real.hasDerivAt_rpow_const (p := -mnBeta K) (Or.inl hx.ne')
  refine h.congr_deriv ?_
  rw [show -mnBeta K - 1 = -(mnBeta K + 1) by ring]

/-- **Second-order Taylor lower bound for `mnPsi`**:
for `K ≥ 1`, `L ≥ 1`, `z, z' ≥ L`, `z ≤ 2 * z'`, and `|z' - z| ≤ Δ`:
`mnLam K z * (z' - z) - mnBeta K * 2 ^ (mnBeta K + 1) * Δ ^ 2 * z ^ (-1) * mnLam K z ≤`
`mnPsi K z' - mnPsi K z`. -/
theorem mnPsi_taylor_lower_bound {K L Δ z z' : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hz : L ≤ z) (hz' : L ≤ z') (hratio : z ≤ 2 * z') (hstep : |z' - z| ≤ Δ) :
    mnLam K z * (z' - z) -
      mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * Δ ^ 2 * z ^ (-1 : ℝ) * mnLam K z ≤
      mnPsi K z' - mnPsi K z := by
  have hL_pos : 0 < L := by linarith
  have hz_pos : 0 < z := lt_of_lt_of_le hL_pos hz
  have hz'_pos : 0 < z' := lt_of_lt_of_le hL_pos hz'
  have hβ_pos : 0 < mnBeta K := by linarith [(mnBeta_bounds hK).1]
  set m : ℝ := min z z'
  have hm_ge_L : L ≤ m := le_min hz hz'
  have hm_pos : 0 < m := lt_of_lt_of_le hL_pos hm_ge_L
  have hz_le_2m : z ≤ 2 * m := by
    rcases min_cases z z' with ⟨h, _⟩ | ⟨h, _⟩
    · change z ≤ 2 * min z z'; rw [h]; linarith
    · change z ≤ 2 * min z z'; rw [h]; linarith
  have hlam_diff : ∀ x ∈ Set.Icc m (max z z'),
      |mnLam K x - mnLam K z| ≤ mnBeta K * m ^ (-(mnBeta K + 1)) * |z' - z| := by
    intro x hx
    have hbd : ∀ u ∈ Set.Ici m,
        ‖-mnBeta K * u ^ (-(mnBeta K + 1))‖ ≤ mnBeta K * m ^ (-(mnBeta K + 1)) := fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hβ_pos,
        abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm_pos hu (by linarith)) hβ_pos.le
    have hmvt := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hasDerivAt_mnLam (lt_of_lt_of_le hm_pos hu)).hasDerivWithinAt)
      hbd (min_le_left z z') hx.1
    simp only [Real.norm_eq_abs] at hmvt
    have hxz : |x - z| ≤ |z' - z| := by
      rcases le_total z z' with hle | hle
      · have h1 : m = z := min_eq_left hle
        have h2 : max z z' = z' := max_eq_right hle
        rw [abs_of_nonneg (by linarith [hx.1, h1]), abs_of_nonneg (by linarith)]
        linarith [hx.2, h2]
      · have h1 : m = z' := min_eq_right hle
        have h2 : max z z' = z := max_eq_left hle
        rw [abs_of_nonpos (by linarith [hx.2, h2]), abs_of_nonpos (by linarith)]
        linarith [hx.1, h1]
    exact hmvt.trans (mul_le_mul_of_nonneg_left hxz (by positivity))
  let g : ℝ → ℝ := fun x ↦ mnPsi K x - mnLam K z * x
  have hg_d : ∀ x ∈ Set.Icc m (max z z'), HasDerivAt g (mnLam K x - mnLam K z) x := fun x hx ↦
    (hasDerivAt_mnPsi hK (lt_of_lt_of_le hm_pos hx.1)).sub
      ((hasDerivAt_id x).const_mul (mnLam K z) |>.congr_deriv (by ring))
  have hg_bd : ∀ x ∈ Set.Icc m (max z z'),
      ‖mnLam K x - mnLam K z‖ ≤ mnBeta K * m ^ (-(mnBeta K + 1)) * |z' - z| := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hlam_diff x hx
  have hgmvt := (convex_Icc m (max z z')).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hg_d x hx).hasDerivWithinAt) hg_bd
    ⟨min_le_left z z', le_max_left z z'⟩ ⟨min_le_right z z', le_max_right z z'⟩
  simp only [Real.norm_eq_abs, g] at hgmvt
  have hsub_abs : |mnPsi K z' - mnPsi K z - mnLam K z * (z' - z)| ≤
      mnBeta K * m ^ (-(mnBeta K + 1)) * Δ ^ 2 := by
    have heq : mnPsi K z' - mnLam K z * z' - (mnPsi K z - mnLam K z * z) =
        mnPsi K z' - mnPsi K z - mnLam K z * (z' - z) := by ring
    rw [heq] at hgmvt
    have hsq : |z' - z| * |z' - z| ≤ Δ ^ 2 := by
      have h0 : 0 ≤ |z' - z| := abs_nonneg _
      nlinarith
    calc |mnPsi K z' - mnPsi K z - mnLam K z * (z' - z)|
        ≤ mnBeta K * m ^ (-(mnBeta K + 1)) * |z' - z| * |z' - z| := hgmvt
      _ = mnBeta K * m ^ (-(mnBeta K + 1)) * (|z' - z| * |z' - z|) := by ring
      _ ≤ mnBeta K * m ^ (-(mnBeta K + 1)) * Δ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hm_pow : m ^ (-(mnBeta K + 1)) ≤
      (2 : ℝ) ^ (mnBeta K + 1) * z ^ (-1 : ℝ) * mnLam K z := by
    have h2 : m ^ (-(mnBeta K + 1)) ≤ (z / 2) ^ (-(mnBeta K + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : z / 2 ≤ m) (by linarith)
    refine h2.trans_eq ?_
    rw [Real.div_rpow hz_pos.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm, mul_assoc]
    congr 1
    unfold mnLam
    rw [← Real.rpow_add hz_pos]
    congr 1; ring
  have herr : mnBeta K * m ^ (-(mnBeta K + 1)) * Δ ^ 2 ≤
      mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * Δ ^ 2 * z ^ (-1 : ℝ) * mnLam K z := by
    calc mnBeta K * m ^ (-(mnBeta K + 1)) * Δ ^ 2
        ≤ mnBeta K * ((2 : ℝ) ^ (mnBeta K + 1) * z ^ (-1 : ℝ) * mnLam K z) * Δ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_pow hβ_pos.le) (sq_nonneg Δ)
      _ = mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * Δ ^ 2 * z ^ (-1 : ℝ) * mnLam K z := by ring
  linarith [(abs_le.mp hsub_abs).1]

/-- **Exact MVT bound on `(λ(z₁))⁻¹ * |λ(z₂)^{1/K} - λ(z₁)^{1/K}|`**:
for `K ≥ 1`, `L ≥ 1`, `z₁, z₂ ≥ L` with `z₁ ≤ 2 * z₂` and `|z₁ - z₂| ≤ Δ`:
`((1 - mnLam K z₁) / mnLam K z₁) * |mnLam K z₂ ^ (1 / K) - mnLam K z₁ ^ (1 / K)| ≤`
`(mnBeta K / K) * 2 ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K)))`.
Adapted from [mertensneyman1981]; differs from the cited statement in formalization scope. -/
@[main_result, cite mertensneyman1981
  "Section 2 (Puiseux potential ratio bound)" (relation := adapted)]
theorem mn_puiseux_ratio_bound {K L Δ z₁ z₂ : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hz₁ : L ≤ z₁) (hz₂ : L ≤ z₂) (hratio : z₁ ≤ 2 * z₂) (hstep : |z₁ - z₂| ≤ Δ) :
    ((1 - mnLam K z₁) / mnLam K z₁) *
      |mnLam K z₂ ^ (1 / K) - mnLam K z₁ ^ (1 / K)| ≤
      (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K))) := by
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := by linarith
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le hL_pos hz₁
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hL_pos hz₂
  set γ : ℝ := mnBeta K / K
  have hγ_pos : 0 < γ := div_pos (by linarith [(mnBeta_bounds hK).1]) hK_pos
  have hpow_eq : ∀ z : ℝ, 0 < z → mnLam K z ^ (1 / K) = z ^ (-γ) := fun z hz ↦ by
    unfold mnLam; rw [← Real.rpow_mul hz.le]; congr 1; dsimp [γ]; ring
  rw [hpow_eq z₁ hz₁_pos, hpow_eq z₂ hz₂_pos]
  set m : ℝ := min z₁ z₂
  have hm_ge_L : L ≤ m := le_min hz₁ hz₂
  have hm_pos : 0 < m := lt_of_lt_of_le hL_pos hm_ge_L
  have hmvt : |z₂ ^ (-γ) - z₁ ^ (-γ)| ≤ γ * m ^ (-(1 + γ)) * |z₂ - z₁| := by
    let f : ℝ → ℝ := fun x ↦ x ^ (-γ)
    have hf_d : ∀ x ∈ Set.Ici m, HasDerivAt f (-γ * x ^ (-γ - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos hx).ne')
    have hbd : ∀ x ∈ Set.Ici m, ‖-γ * x ^ (-γ - 1)‖ ≤ γ * m ^ (-(1 + γ)) := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hγ_pos,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _), show -γ - 1 = -(1 + γ) by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm_pos hx (by linarith)) hγ_pos.le
    simpa [Real.norm_eq_abs, f] using
      (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hf_d x hx).hasDerivWithinAt) hbd (min_le_left z₁ z₂) (min_le_right z₁ z₂)
  have hinv_le : (1 - mnLam K z₁) / mnLam K z₁ ≤ z₁ ^ mnBeta K := by
    have hlam_pos : 0 < mnLam K z₁ := mnLam_pos hz₁_pos
    have h1 : (1 - mnLam K z₁) / mnLam K z₁ ≤ 1 / mnLam K z₁ :=
      div_le_div_of_nonneg_right (by linarith) hlam_pos.le
    refine h1.trans_eq ?_
    unfold mnLam; rw [one_div, ← Real.rpow_neg hz₁_pos.le, neg_neg]
  have hz1_le_2m : z₁ ≤ 2 * m := by
    rcases min_cases z₁ z₂ with ⟨h, _⟩ | ⟨h, _⟩
    · change z₁ ≤ 2 * min z₁ z₂; rw [h]; linarith
    · change z₁ ≤ 2 * min z₁ z₂; rw [h]; linarith
  have hz1_pow : z₁ ^ mnBeta K * m ^ (-(1 + γ)) ≤
      (2 : ℝ) ^ (1 + γ) * L ^ (-(1 / (2 * K))) := by
    have hβ_pos : 0 < mnBeta K := by linarith [(mnBeta_bounds hK).1]
    have hstep1 : z₁ ^ mnBeta K * m ^ (-(1 + γ)) ≤
        (2 : ℝ) ^ (mnBeta K) * m ^ (mnBeta K - 1 - γ) := by
      calc z₁ ^ mnBeta K * m ^ (-(1 + γ))
          ≤ (2 * m) ^ mnBeta K * m ^ (-(1 + γ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hz₁_pos.le hz1_le_2m hβ_pos.le)
              (Real.rpow_pos_of_pos hm_pos _).le
        _ = (2 : ℝ) ^ mnBeta K * (m ^ mnBeta K * m ^ (-(1 + γ))) := by
            rw [Real.mul_rpow (by norm_num) hm_pos.le]; ring
        _ = (2 : ℝ) ^ mnBeta K * m ^ (mnBeta K - 1 - γ) := by
            rw [← Real.rpow_add hm_pos]; congr 2; ring
    have hexp_le : mnBeta K - 1 - γ ≤ -(1 / (2 * K)) := (mnBeta_bounds hK).2.le
    have hβ_le : mnBeta K ≤ 1 + γ := by
      have hpos : 0 < 1 / (2 * K) := by positivity
      have hlt : mnBeta K - 1 - γ < 0 := lt_trans (mnBeta_bounds hK).2 (by linarith)
      linarith
    have h2_le : (2 : ℝ) ^ mnBeta K ≤ (2 : ℝ) ^ (1 + γ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_le
    have hm_pow : m ^ (mnBeta K - 1 - γ) ≤ L ^ (-(1 / (2 * K))) := by
      have hpos : 0 < 1 / (2 * K) := by positivity
      calc m ^ (mnBeta K - 1 - γ)
          ≤ m ^ (-(1 / (2 * K))) :=
            Real.rpow_le_rpow_of_exponent_le (hL.trans hm_ge_L) hexp_le
        _ ≤ L ^ (-(1 / (2 * K))) :=
            Real.rpow_le_rpow_of_nonpos hL_pos hm_ge_L (by linarith)
    exact hstep1.trans (mul_le_mul h2_le hm_pow (Real.rpow_pos_of_pos hm_pos _).le
      (Real.rpow_pos_of_pos (by norm_num) _).le)
  have hstep_sym : |z₂ - z₁| ≤ Δ := by rwa [abs_sub_comm]
  calc ((1 - mnLam K z₁) / mnLam K z₁) * |z₂ ^ (-γ) - z₁ ^ (-γ)|
      ≤ z₁ ^ mnBeta K * (γ * m ^ (-(1 + γ)) * |z₂ - z₁|) :=
        mul_le_mul hinv_le hmvt (abs_nonneg _) (Real.rpow_pos_of_pos hz₁_pos _).le
    _ = γ * (z₁ ^ mnBeta K * m ^ (-(1 + γ))) * |z₂ - z₁| := by ring
    _ ≤ γ * ((2 : ℝ) ^ (1 + γ) * L ^ (-(1 / (2 * K)))) * Δ := by
        refine mul_le_mul ?_ hstep_sym (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hz1_pow hγ_pos.le
    _ = (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K))) := by
        dsimp [γ]; ring

/-- Direct drift form of `mn_puiseux_ratio_bound`: bounds `|λ(z₂)^{1/K} - λ(z₁)^{1/K}|`
by a decaying multiple of `λ(z₁)`. -/
theorem mn_puiseux_drift_bound {K L Δ z₁ z₂ : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hz₁ : L ≤ z₁) (hz₂ : L ≤ z₂) (hratio : z₁ ≤ 2 * z₂) (hstep : |z₁ - z₂| ≤ Δ) :
    |mnLam K z₂ ^ (1 / K) - mnLam K z₁ ^ (1 / K)| ≤
      (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K))) * mnLam K z₁ := by
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := by linarith
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le hL_pos hz₁
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hL_pos hz₂
  set γ : ℝ := mnBeta K / K
  have hγ_pos : 0 < γ := div_pos (by linarith [(mnBeta_bounds hK).1]) hK_pos
  have hpow_eq : ∀ z : ℝ, 0 < z → mnLam K z ^ (1 / K) = z ^ (-γ) := fun z hz ↦ by
    unfold mnLam; rw [← Real.rpow_mul hz.le]; congr 1; dsimp [γ]; ring
  rw [hpow_eq z₁ hz₁_pos, hpow_eq z₂ hz₂_pos]
  set m : ℝ := min z₁ z₂
  have hm_ge_L : L ≤ m := le_min hz₁ hz₂
  have hm_pos : 0 < m := lt_of_lt_of_le hL_pos hm_ge_L
  have hmvt : |z₂ ^ (-γ) - z₁ ^ (-γ)| ≤ γ * m ^ (-(1 + γ)) * |z₂ - z₁| := by
    let f : ℝ → ℝ := fun x ↦ x ^ (-γ)
    have hf_d : ∀ x ∈ Set.Ici m, HasDerivAt f (-γ * x ^ (-γ - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos hx).ne')
    have hbd : ∀ x ∈ Set.Ici m, ‖-γ * x ^ (-γ - 1)‖ ≤ γ * m ^ (-(1 + γ)) := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hγ_pos,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _), show -γ - 1 = -(1 + γ) by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm_pos hx (by linarith)) hγ_pos.le
    simpa [Real.norm_eq_abs, f] using
      (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hf_d x hx).hasDerivWithinAt) hbd (min_le_left z₁ z₂) (min_le_right z₁ z₂)
  have hz1_le_2m : z₁ ≤ 2 * m := by
    rcases min_cases z₁ z₂ with ⟨h, _⟩ | ⟨h, _⟩
    · change z₁ ≤ 2 * min z₁ z₂; rw [h]; linarith
    · change z₁ ≤ 2 * min z₁ z₂; rw [h]; linarith
  have hinv_pow : z₁ ^ mnBeta K * m ^ (-(1 + γ)) ≤
      (2 : ℝ) ^ (1 + γ) * L ^ (-(1 / (2 * K))) := by
    have hβ_pos : 0 < mnBeta K := by linarith [(mnBeta_bounds hK).1]
    have hstep1 : z₁ ^ mnBeta K * m ^ (-(1 + γ)) ≤
        (2 : ℝ) ^ (mnBeta K) * m ^ (mnBeta K - 1 - γ) := by
      calc z₁ ^ mnBeta K * m ^ (-(1 + γ))
          ≤ (2 * m) ^ mnBeta K * m ^ (-(1 + γ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hz₁_pos.le hz1_le_2m hβ_pos.le)
              (Real.rpow_pos_of_pos hm_pos _).le
        _ = (2 : ℝ) ^ mnBeta K * (m ^ mnBeta K * m ^ (-(1 + γ))) := by
            rw [Real.mul_rpow (by norm_num) hm_pos.le]; ring
        _ = (2 : ℝ) ^ mnBeta K * m ^ (mnBeta K - 1 - γ) := by
            rw [← Real.rpow_add hm_pos]; congr 2; ring
    have hexp_le : mnBeta K - 1 - γ ≤ -(1 / (2 * K)) := (mnBeta_bounds hK).2.le
    have hβ_le : mnBeta K ≤ 1 + γ := by
      have hpos : 0 < 1 / (2 * K) := by positivity
      have hlt : mnBeta K - 1 - γ < 0 := lt_trans (mnBeta_bounds hK).2 (by linarith)
      linarith
    exact hstep1.trans (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_le)
      ((Real.rpow_le_rpow_of_exponent_le (hL.trans hm_ge_L) hexp_le).trans
        (Real.rpow_le_rpow_of_nonpos hL_pos hm_ge_L
          (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (2 * K)))))
      (Real.rpow_pos_of_pos hm_pos _).le (Real.rpow_pos_of_pos (by norm_num) _).le)
  have hmul : z₁ ^ mnBeta K * mnLam K z₁ = 1 := by
    unfold mnLam; rw [← Real.rpow_add hz₁_pos, add_neg_cancel, Real.rpow_zero]
  have hstep_sym : |z₂ - z₁| ≤ Δ := by rwa [abs_sub_comm]
  calc |z₂ ^ (-γ) - z₁ ^ (-γ)|
      ≤ γ * m ^ (-(1 + γ)) * |z₂ - z₁| := hmvt
    _ = γ * (z₁ ^ mnBeta K * m ^ (-(1 + γ))) * |z₂ - z₁| * mnLam K z₁ := by
        calc γ * m ^ (-(1 + γ)) * |z₂ - z₁|
            = γ * m ^ (-(1 + γ)) * |z₂ - z₁| * (z₁ ^ mnBeta K * mnLam K z₁) := by
              rw [hmul, mul_one]
          _ = γ * (z₁ ^ mnBeta K * m ^ (-(1 + γ))) * |z₂ - z₁| * mnLam K z₁ := by ring
    _ ≤ γ * ((2 : ℝ) ^ (1 + γ) * L ^ (-(1 / (2 * K)))) * Δ * mnLam K z₁ := by
        refine mul_le_mul_of_nonneg_right ?_ (mnLam_pos hz₁_pos).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_pow hγ_pos.le) hstep_sym
          (abs_nonneg _) (by positivity)
    _ = (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K))) * mnLam K z₁ :=
        by dsimp [γ]; ring

/-! ### Part 2: Finite-state zero-sum stochastic game tree & arbitrary history strategies -/

/-- Finite-state, finite-action zero-sum stochastic game `(S, A, B, r, P)`.
Player 1 (actions `A`) maximizes reward `r`; Player 2 (actions `B`) minimizes it. -/
structure StochGame (S A B : Type*) [Fintype S] [Fintype A] [Fintype B] where
  /-- Stage reward function. -/
  reward : S → A → B → ℝ
  /-- Transition probability kernel. -/
  trans : S → A → B → S → ℝ
  trans_nonneg : ∀ s a b s', 0 ≤ trans s a b s'
  trans_sum : ∀ s a b, ∑ s' : S, trans s a b s' = 1

/-- Player-swapped, payoff-negated game `G.neg` (turns Player 2's upper value into Player 1's
lower value). -/
def StochGame.neg {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) : StochGame S B A where
  reward s b a := -G.reward s a b
  trans s b a s' := G.trans s a b s'
  trans_nonneg s b a s' := G.trans_nonneg s a b s'
  trans_sum s b a := G.trans_sum s a b

/-- Finite-action probability simplex predicate. -/
def IsMix {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : X, p x = 1

/-- Arbitrary history-dependent mixed strategy for a player choosing actions in `X`. -/
structure HistStrat (S A B X : Type*) [Fintype X] where
  /-- Strategy action probability given history, state, and move. -/
  act : List (S × A × B) → S → X → ℝ
  isMix : ∀ h s, IsMix (act h s)

/-- Swap the action order in a play history for `StochGame.neg`. -/
def swapHist {S A B : Type*} (h : List (S × A × B)) : List (S × B × A) :=
  h.map fun t ↦ (t.1, t.2.2, t.2.1)

/-- Convert a history-dependent strategy for Player 1 in `G.neg` to Player 2 in `G`. -/
def HistStrat.unswap {S A B : Type*} [Fintype B] (σ : HistStrat S B A B) : HistStrat S A B B where
  act h s := σ.act (swapHist h) s
  isMix h s := σ.isMix (swapHist h) s

/-- Convert a history-dependent strategy for Player 1 in `G` to Player 2 in `G.neg`. -/
def HistStrat.swap {S A B : Type*} [Fintype A] (σ : HistStrat S A B A) : HistStrat S B A A where
  act h s := σ.act (swapHist h) s
  isMix h s := σ.isMix (swapHist h) s

theorem swapHist_swapHist {S A B : Type*} (h : List (S × A × B)) :
    swapHist (swapHist h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    change (x.1, x.2.1, x.2.2) :: swapHist (swapHist xs) = x :: xs
    rw [ih]

/-- Exact finite-horizon game-tree expectation of the cumulative `n`-stage payoff starting at
history `h` and state `s`, under arbitrary history-dependent strategies `(σ, τ)`. -/
def gameTreeExpect {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B) :
    ℕ → List (S × A × B) → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s =>
    ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
      (G.reward s a b + ∑ s' : S, G.trans s a b s' *
        gameTreeExpect G σ τ n ((s, a, b) :: h) s')

/-- Exact negation symmetry: swapping players on `G.neg` negates `gameTreeExpect`. -/
theorem gameTree_neg_expect {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S B A B) :
    ∀ n h s,
      gameTreeExpect G.neg τ σ.swap n (swapHist h) s = -gameTreeExpect G σ τ.unswap n h s := by
  intro n; induction n with
  | zero => intro _ _; simp [gameTreeExpect]
  | succ n ih =>
    intro h s
    simp only [gameTreeExpect, StochGame.neg, HistStrat.swap, HistStrat.unswap, swapHist_swapHist]
    have hcons : ∀ a b, swapHist ((s, a, b) :: h) = (s, b, a) :: swapHist h := fun _ _ ↦ rfl
    have hswap : ∀ b a,
        -G.reward s a b +
          ∑ s', G.trans s a b s' * gameTreeExpect G.neg τ σ.swap n ((s, b, a) :: swapHist h) s' =
        -(G.reward s a b +
          ∑ s', G.trans s a b s' * gameTreeExpect G σ τ.unswap n ((s, a, b) :: h) s') :=
      fun b a ↦ by
        have : ∀ s', gameTreeExpect G.neg τ σ.swap n ((s, b, a) :: swapHist h) s' =
            -gameTreeExpect G σ τ.unswap n ((s, a, b) :: h) s' := fun s' ↦ by
          rw [← hcons a b]; exact ih ((s, a, b) :: h) s'
        simp_rw [this, mul_neg, sum_neg_distrib]; ring
    have hrhs_eq :
        ∑ b : B, τ.act (swapHist h) s b * ∑ a : A, σ.act h s a *
          (-G.reward s a b +
            ∑ s', G.trans s a b s' * gameTreeExpect G.neg τ σ.swap n ((s, b, a) :: swapHist h) s') =
        ∑ b : B, -(τ.act (swapHist h) s b * ∑ a : A, σ.act h s a *
          (G.reward s a b + ∑ s', G.trans s a b s' *
            gameTreeExpect G σ τ.unswap n ((s, a, b) :: h) s')) :=
      sum_congr rfl fun b _ ↦ by
        rw [show ∑ a : A, σ.act h s a *
            (-G.reward s a b +
              ∑ s', G.trans s a b s' *
                gameTreeExpect G.neg τ σ.swap n ((s, b, a) :: swapHist h) s') =
            -(∑ a : A, σ.act h s a *
              (G.reward s a b + ∑ s', G.trans s a b s' *
                gameTreeExpect G σ τ.unswap n ((s, a, b) :: h) s')) by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun a _ ↦ by rw [hswap b a]; ring]
        ring
    refine Eq.trans hrhs_eq ?_
    rw [sum_neg_distrib]; congr 1
    simp_rw [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
      dsimp only [HistStrat.unswap]; ring

/-- Exact finite-horizon game-tree expectation of an arbitrary stage-additive functional `φ`. -/
def gameTreeSum {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (φ : List (S × A × B) → S → A → B → S → ℝ) :
    ℕ → List (S × A × B) → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s =>
    ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
      ∑ s' : S, G.trans s a b s' *
        (φ h s a b s' + gameTreeSum G σ τ φ n ((s, a, b) :: h) s')

/-- Exact game-tree expectation of a terminal functional `W(h_n, s_n)`. -/
def gameTreeTerminal {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (W : List (S × A × B) → S → ℝ) :
    ℕ → List (S × A × B) → S → ℝ
  | 0, h, s => W h s
  | n + 1, h, s =>
    ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
      ∑ s' : S, G.trans s a b s' * gameTreeTerminal G σ τ W n ((s, a, b) :: h) s'

/-- Pointwise monotonicity of `gameTreeSum` across the full game tree. -/
theorem gameTreeSum_mono {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    {φ₁ φ₂ : List (S × A × B) → S → A → B → S → ℝ}
    (hle : ∀ h s a b s', φ₁ h s a b s' ≤ φ₂ h s a b s') :
    ∀ n h s, gameTreeSum G σ τ φ₁ n h s ≤ gameTreeSum G σ τ φ₂ n h s := by
  intro n; induction n with
  | zero => intro _ _; exact le_rfl
  | succ n ih =>
    intro h s; dsimp [gameTreeSum]
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ((σ.isMix h s).1 a)
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ ((τ.isMix h s).1 b)
    exact sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (add_le_add (hle h s a b s') (ih ((s, a, b) :: h) s'))
        (G.trans_nonneg s a b s')

theorem gameTreeSum_add {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (φ₁ φ₂ : List (S × A × B) → S → A → B → S → ℝ) :
    ∀ n h s, gameTreeSum G σ τ (fun h s a b s' ↦ φ₁ h s a b s' + φ₂ h s a b s') n h s =
      gameTreeSum G σ τ φ₁ n h s + gameTreeSum G σ τ φ₂ n h s := by
  intro n; induction n with
  | zero => intro _ _; simp [gameTreeSum]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum]
    simp_rw [ih]
    rw [← sum_add_distrib]; refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_add]; congr 1
    rw [← sum_add_distrib]; refine sum_congr rfl fun b _ ↦ ?_
    rw [← mul_add]; congr 1
    rw [← sum_add_distrib]; exact sum_congr rfl fun s' _ ↦ by ring

theorem gameTreeSum_sub {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (φ₁ φ₂ : List (S × A × B) → S → A → B → S → ℝ) :
    ∀ n h s, gameTreeSum G σ τ (fun h s a b s' ↦ φ₁ h s a b s' - φ₂ h s a b s') n h s =
      gameTreeSum G σ τ φ₁ n h s - gameTreeSum G σ τ φ₂ n h s := by
  intro n; induction n with
  | zero => intro _ _; simp [gameTreeSum]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum]
    simp_rw [ih]
    rw [← sum_sub_distrib]; refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub]; congr 1
    rw [← sum_sub_distrib]; refine sum_congr rfl fun b _ ↦ ?_
    rw [← mul_sub]; congr 1
    rw [← sum_sub_distrib]; exact sum_congr rfl fun s' _ ↦ by ring

theorem gameTreeSum_smul {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (c : ℝ) (φ : List (S × A × B) → S → A → B → S → ℝ) :
    ∀ n h s, gameTreeSum G σ τ (fun h s a b s' ↦ c * φ h s a b s') n h s =
      c * gameTreeSum G σ τ φ n h s := by
  intro n; induction n with
  | zero => intro _ _; simp [gameTreeSum]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum]
    simp_rw [ih]
    have hinner : ∀ a b,
        ∑ s', G.trans s a b s' *
          (c * φ h s a b s' + c * gameTreeSum G σ τ φ n ((s, a, b) :: h) s') =
        c * ∑ s', G.trans s a b s' *
          (φ h s a b s' + gameTreeSum G σ τ φ n ((s, a, b) :: h) s') := fun a b ↦ by
      rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
    simp_rw [hinner, mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      sum_congr rfl fun s' _ ↦ by ring

theorem gameTreeSum_nonneg {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    {φ : List (S × A × B) → S → A → B → S → ℝ}
    (hnn : ∀ h s a b s', 0 ≤ φ h s a b s') :
    ∀ n h s, 0 ≤ gameTreeSum G σ τ φ n h s := fun n h s ↦ by
  have h0 : gameTreeSum G σ τ (fun _ _ _ _ _ ↦ 0) n h s = 0 := by
    induction n generalizing h s with
    | zero => rfl
    | succ n ih => simp [gameTreeSum, ih]
  rw [← h0]; exact gameTreeSum_mono G σ τ hnn n h s

/-- Exact `gameTreeExpect` equals `gameTreeSum` of the stage reward `G.reward`. -/
theorem gameTreeExpect_eq_gameTreeSum {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B) :
    ∀ n h s, gameTreeExpect G σ τ n h s =
      gameTreeSum G σ τ (fun _ s a b _ ↦ G.reward s a b) n h s := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro h s; dsimp [gameTreeExpect, gameTreeSum]
    refine sum_congr rfl fun a _ ↦ congrArg (σ.act h s a * ·) ?_
    refine sum_congr rfl fun b _ ↦ congrArg (τ.act h s b * ·) ?_
    calc G.reward s a b + ∑ s', G.trans s a b s' * gameTreeExpect G σ τ n ((s, a, b) :: h) s'
        = (∑ s', G.trans s a b s') * G.reward s a b +
            ∑ s', G.trans s a b s' * gameTreeSum G σ τ (fun _ s a b _ ↦ G.reward s a b)
              n ((s, a, b) :: h) s' := by
          rw [G.trans_sum, one_mul]; congr 1
          exact sum_congr rfl fun s' _ ↦ by rw [ih]
      _ = ∑ s', G.trans s a b s' *
            (G.reward s a b + gameTreeSum G σ τ (fun _ s a b _ ↦ G.reward s a b)
              n ((s, a, b) :: h) s') := by
          rw [sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun s' _ ↦ by ring

/-- Exact game-tree expectation of a constant stage value `c`: `n * c`. -/
theorem gameTreeSum_const {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B) (c : ℝ) :
    ∀ n h s, gameTreeSum G σ τ (fun _ _ _ _ _ ↦ c) n h s = (n : ℝ) * c := by
  intro n; induction n with
  | zero => intro _ _; simp [gameTreeSum]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum]
    have hinner : ∀ a b, ∑ s', G.trans s a b s' * (c + (n : ℝ) * c) = ((n + 1 : ℕ) : ℝ) * c :=
      fun a b ↦ by rw [← sum_mul, G.trans_sum, one_mul]; push_cast; ring
    simp_rw [ih, hinner, ← sum_mul, (τ.isMix h s).2, one_mul]
    rw [(σ.isMix h s).2, one_mul]

/-- Pointwise monotonicity and upper/lower constant bounds for `gameTreeTerminal`. -/
theorem gameTreeTerminal_mono {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    {W₁ W₂ : List (S × A × B) → S → ℝ} (hle : ∀ h s, W₁ h s ≤ W₂ h s) :
    ∀ n h s, gameTreeTerminal G σ τ W₁ n h s ≤ gameTreeTerminal G σ τ W₂ n h s := by
  intro n; induction n with
  | zero => exact hle
  | succ n ih =>
    intro h s; dsimp [gameTreeTerminal]
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ((σ.isMix h s).1 a)
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ ((τ.isMix h s).1 b)
    exact sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (ih ((s, a, b) :: h) s') (G.trans_nonneg s a b s')

theorem gameTreeTerminal_const {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B) (c : ℝ) :
    ∀ n h s, gameTreeTerminal G σ τ (fun _ _ ↦ c) n h s = c := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro h s; dsimp [gameTreeTerminal]
    have h1 : ∀ a b, ∑ s', G.trans s a b s' * c = c := fun a b ↦ by
      rw [← sum_mul, G.trans_sum, one_mul]
    simp_rw [ih, h1, ← sum_mul, (τ.isMix h s).2, one_mul]
    rw [(σ.isMix h s).2, one_mul]

/-- Exact telescoping of any history-dependent potential `W(h, s)` on the full game tree. -/
theorem gameTreeSum_telescope {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (W : List (S × A × B) → S → ℝ) :
    ∀ n h s,
      gameTreeSum G σ τ (fun h s a b s' ↦ W ((s, a, b) :: h) s' - W h s) n h s =
        gameTreeTerminal G σ τ W n h s - W h s := by
  intro n; induction n with
  | zero => intro h s; simp [gameTreeSum, gameTreeTerminal]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum, gameTreeTerminal]
    have hstep : ∀ a b, ∑ s', G.trans s a b s' *
          ((W ((s, a, b) :: h) s' - W h s) +
           (gameTreeTerminal G σ τ W n ((s, a, b) :: h) s' - W ((s, a, b) :: h) s')) =
        (∑ s', G.trans s a b s' * gameTreeTerminal G σ τ W n ((s, a, b) :: h) s') - W h s :=
      fun a b ↦ by
        simp_rw [show ∀ s', (W ((s, a, b) :: h) s' - W h s) +
          (gameTreeTerminal G σ τ W n ((s, a, b) :: h) s' - W ((s, a, b) :: h) s') =
          gameTreeTerminal G σ τ W n ((s, a, b) :: h) s' - W h s from fun _ ↦ by ring,
          mul_sub, sum_sub_distrib, ← sum_mul, G.trans_sum, one_mul]
    simp_rw [ih, hstep, mul_sub, sum_sub_distrib, ← sum_mul, (τ.isMix h s).2, one_mul]
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, (σ.isMix h s).2, one_mul]

/-- Exact sum of next-state terminal expectations equals `gameTreeSum`. -/
theorem gameTreeSum_next_eq_sum_terminal {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (W : List (S × A × B) → S → ℝ) :
    ∀ n h s,
      gameTreeSum G σ τ (fun h s a b s' ↦ W ((s, a, b) :: h) s') n h s =
        ∑ t ∈ range n, gameTreeTerminal G σ τ W (t + 1) h s := by
  intro n; induction n with
  | zero => intro _ _; simp [gameTreeSum]
  | succ n ih =>
    intro h s
    rw [Finset.sum_range_succ', add_comm (∑ k ∈ range n, _)]
    change ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
        ∑ s' : S, G.trans s a b s' *
          (W ((s, a, b) :: h) s' +
           gameTreeSum G σ τ (fun h s a b s' ↦ W ((s, a, b) :: h) s') n ((s, a, b) :: h) s') =
      (∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
        ∑ s' : S, G.trans s a b s' * W ((s, a, b) :: h) s') +
      ∑ k ∈ range n, ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
        ∑ s' : S, G.trans s a b s' * gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s'
    simp_rw [ih]
    have hsplit : ∀ a b,
        ∑ s', G.trans s a b s' *
          (W ((s, a, b) :: h) s' +
           ∑ k ∈ range n, gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s') =
        (∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
        ∑ k ∈ range n, ∑ s', G.trans s a b s' *
          gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s' := fun a b ↦ by
      simp_rw [mul_add, sum_add_distrib, mul_sum]
      congr 1; exact sum_comm
    have hinner : ∀ a,
        σ.act h s a * ∑ b, τ.act h s b *
          ((∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
           ∑ k ∈ range n, ∑ s', G.trans s a b s' *
             gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s') =
        (σ.act h s a * ∑ b, τ.act h s b * ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
        ∑ k ∈ range n, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' * gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s' :=
      fun a ↦ by
        simp_rw [mul_add, sum_add_distrib]
        rw [mul_add]; congr 1
        simp_rw [mul_sum]
        rw [sum_comm (s := univ) (t := range n)]
    calc ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
            ∑ s' : S, G.trans s a b s' *
              (W ((s, a, b) :: h) s' +
               ∑ k ∈ range n, gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s')
        = ∑ a : A, ((σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
            ∑ k ∈ range n, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' * gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s') :=
          sum_congr rfl fun a _ ↦ by
            rw [show ∑ b, τ.act h s b *
                ∑ s', G.trans s a b s' *
                  (W ((s, a, b) :: h) s' +
                   ∑ k ∈ range n, gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s') =
                ∑ b, τ.act h s b *
                  ((∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
                   ∑ k ∈ range n, ∑ s', G.trans s a b s' *
                     gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s') from
              sum_congr rfl fun b _ ↦ congrArg (τ.act h s b * ·) (hsplit a b)]
            exact hinner a
      _ = (∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
            ∑ s' : S, G.trans s a b s' * W ((s, a, b) :: h) s') +
          ∑ k ∈ range n, ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
            ∑ s' : S, G.trans s a b s' * gameTreeTerminal G σ τ W (k + 1) ((s, a, b) :: h) s' :=
          by rw [sum_add_distrib, sum_comm (s := univ) (t := range n)]

/-! ### Part 3: Unconditional Shapley (1953) operator, discounted value & optimal strategies -/

section Shapley

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- Probability simplex `{p : X → ℝ | IsMix p}` (avoids deprecated `stdSimplex`). -/
def simplexSet (X : Type*) [Fintype X] : Set (X → ℝ) := {p | IsMix p}

theorem convex_simplexSet (X : Type*) [Fintype X] : Convex ℝ (simplexSet X) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2, hq.2]
  linarith

theorem isCompact_simplexSet (X : Type*) [Fintype X] : IsCompact (simplexSet X) := by
  have hsub : simplexSet X =
      (Set.univ.pi fun _ : X ↦ Set.Icc (0 : ℝ) 1) ∩ {p : X → ℝ | ∑ x : X, p x = 1} := by
    ext p; simp only [simplexSet, IsMix, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi,
      Set.mem_Icc]
    constructor
    · intro ⟨hnn, hsum⟩
      refine ⟨fun x ↦ ⟨hnn x, ?_⟩, hsum⟩
      calc p x ≤ ∑ y : X, p y := single_le_sum (fun y _ ↦ hnn y) (mem_univ x)
        _ = 1 := hsum
    · intro ⟨hI, hsum⟩; exact ⟨fun x ↦ (hI x).1, hsum⟩
  rw [hsub]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  exact isClosed_eq (continuous_finsetSum _ fun x _ ↦ continuous_apply x) continuous_const

/-- Bilinear expected payoff of a finite matrix game under independent mixed strategies. -/
def matPayoff (C : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  ∑ a : A, p a * ∑ b : B, q b * C a b

omit [Nonempty A] [Nonempty B] in
theorem matPayoff_mono {C D : A → B → ℝ} (h : ∀ a b, C a b ≤ D a b)
    {p : A → ℝ} {q : B → ℝ} (hp : p ∈ simplexSet A) (hq : q ∈ simplexSet B) :
    matPayoff C p q ≤ matPayoff D p q :=
  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h a b) (hq.1 b)) (hp.1 a)

omit [Nonempty A] [Nonempty B] in
theorem abs_matPayoff_sub_le {C D : A → B → ℝ} {ε : ℝ}
    (h : ∀ a b, |C a b - D a b| ≤ ε) {p : A → ℝ} {q : B → ℝ}
    (hp : p ∈ simplexSet A) (hq : q ∈ simplexSet B) :
    |matPayoff C p q - matPayoff D p q| ≤ ε := by
  have hsub : matPayoff C p q - matPayoff D p q =
      ∑ a : A, p a * ∑ b : B, q b * (C a b - D a b) := by
    unfold matPayoff; rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl fun b _ ↦ by ring
  rw [hsub]
  calc |∑ a, p a * ∑ b, q b * (C a b - D a b)|
      ≤ ∑ a, |p a * ∑ b, q b * (C a b - D a b)| := abs_sum_le_sum_abs _ _
    _ = ∑ a, p a * |∑ b, q b * (C a b - D a b)| :=
        sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hp.1 a)]
    _ ≤ ∑ a, p a * ε := sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
          calc |∑ b, q b * (C a b - D a b)|
              ≤ ∑ b, |q b * (C a b - D a b)| := abs_sum_le_sum_abs _ _
            _ = ∑ b, q b * |C a b - D a b| :=
                sum_congr rfl fun b _ ↦ by rw [abs_mul, abs_of_nonneg (hq.1 b)]
            _ ≤ ∑ b, q b * ε :=
                sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h a b) (hq.1 b)
            _ = ε := by rw [← sum_mul, hq.2, one_mul]) (hp.1 a)
    _ = ε := by rw [← sum_mul, hp.2, one_mul]

/-- Mixed saddle certificate for a finite matrix game (row minimizes, column maximizes). -/
structure MatSaddle (C : A → B → ℝ) where
  /-- Mixed strategy for the row player in the simplex. -/
  row : {p : A → ℝ // p ∈ simplexSet A}
  /-- Mixed strategy for the column player in the simplex. -/
  col : {q : B → ℝ // q ∈ simplexSet B}
  isSaddle : IsSaddlePointOn (simplexSet A) (simplexSet B) (matPayoff C) row.1 col.1

/-- Von Neumann minimax via Mathlib's `Sion.exists_isSaddlePointOn`. -/
theorem nonempty_matSaddle (C : A → B → ℝ) : Nonempty (MatSaddle C) := by
  classical
  have hneA : (simplexSet A).Nonempty :=
    ⟨Pi.single (Classical.arbitrary A) 1,
      fun a ↦ by by_cases h : a = Classical.arbitrary A <;> simp [h], by simp⟩
  have hneB : (simplexSet B).Nonempty :=
    ⟨Pi.single (Classical.arbitrary B) 1,
      fun b ↦ by by_cases h : b = Classical.arbitrary B <;> simp [h], by simp⟩
  let Bmap : (A → ℝ) →ₗ[ℝ] (B → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (matPayoff C)
      (fun p₁ p₂ q ↦ by
        unfold matPayoff; rw [← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by simp [add_mul])
      (fun r p q ↦ by
        unfold matPayoff; dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_sum]; exact sum_congr rfl fun a _ ↦ by ring)
      (fun p q₁ q₂ ↦ by
        unfold matPayoff; rw [← sum_add_distrib]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← mul_add, ← sum_add_distrib]
        congr 1; exact sum_congr rfl fun b _ ↦ by simp [add_mul])
      (fun r p q ↦ by
        unfold matPayoff; dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
        calc p a * ∑ b, r * q b * C a b
            = p a * (r * ∑ b, q b * C a b) := by
              congr 1; rw [mul_sum]; exact sum_congr rfl fun b _ ↦ by ring
          _ = r * (p a * ∑ b, q b * C a b) := by ring)
  obtain ⟨p, hp, q, hq, hsad⟩ := Sion.exists_isSaddlePointOn
    hneA (convex_simplexSet A) (isCompact_simplexSet A)
    (fun y _ ↦ (LinearMap.continuous_of_finiteDimensional (Bmap.flip y)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _)
    (fun y _ ↦ ((Bmap.flip y).convexOn (convex_simplexSet A)).quasiconvexOn)
    (convex_simplexSet B) hneB (isCompact_simplexSet B)
    (fun x _ ↦ (LinearMap.continuous_of_finiteDimensional (Bmap x)).upperSemicontinuous
      |>.upperSemicontinuousOn _)
    (fun x _ ↦ ((Bmap x).concaveOn (convex_simplexSet B)).quasiconcaveOn)
  exact ⟨⟨⟨p, hp⟩, ⟨q, hq⟩, hsad⟩⟩

/-- Selected mixed saddle point for `C`. -/
noncomputable def matSaddle (C : A → B → ℝ) : MatSaddle C :=
  Classical.choice (nonempty_matSaddle C)

/-- Unique mixed minimax value of `C` (row minimizes, column maximizes). -/
noncomputable def matValue (C : A → B → ℝ) : ℝ :=
  matPayoff C (matSaddle C).row.1 (matSaddle C).col.1

theorem MatSaddle.payoff_eq_value {C : A → B → ℝ} (z : MatSaddle C) :
    matPayoff C z.row.1 z.col.1 = matValue C := by
  let w := matSaddle C
  exact le_antisymm
    ((z.isSaddle w.row.1 w.row.2 z.col.1 z.col.2).trans
      (w.isSaddle w.row.1 w.row.2 z.col.1 z.col.2))
    ((w.isSaddle z.row.1 z.row.2 w.col.1 w.col.2).trans
      (z.isSaddle z.row.1 z.row.2 w.col.1 w.col.2))

theorem matValue_mono {C D : A → B → ℝ} (h : ∀ a b, C a b ≤ D a b) :
    matValue C ≤ matValue D := by
  let z := matSaddle C
  let w := matSaddle D
  exact (z.isSaddle w.row.1 w.row.2 z.col.1 z.col.2).trans
    ((matPayoff_mono h w.row.2 z.col.2).trans
      (w.isSaddle w.row.1 w.row.2 z.col.1 z.col.2))

theorem abs_matValue_sub_le {C D : A → B → ℝ} {ε : ℝ}
    (h : ∀ a b, |C a b - D a b| ≤ ε) : |matValue C - matValue D| ≤ ε := by
  let z := matSaddle C
  let w := matSaddle D
  apply abs_sub_le_iff.2
  constructor
  · have hε := (abs_sub_le_iff.1 (abs_matPayoff_sub_le h w.row.2 z.col.2)).1
    have hC := z.isSaddle w.row.1 w.row.2 z.col.1 z.col.2
    have hD := w.isSaddle w.row.1 w.row.2 z.col.1 z.col.2
    change matPayoff C z.row.1 z.col.1 - matPayoff D w.row.1 w.col.1 ≤ ε
    linarith
  · have hε := (abs_sub_le_iff.1 (abs_matPayoff_sub_le h z.row.2 w.col.2)).2
    have hC := z.isSaddle z.row.1 z.row.2 w.col.1 w.col.2
    have hD := w.isSaddle z.row.1 z.row.2 w.col.1 w.col.2
    change matPayoff D w.row.1 w.col.1 - matPayoff C z.row.1 z.col.1 ≤ ε
    linarith

/-- Row-maximizing finite matrix game value `max_{x ∈ Δ(A)} min_{y ∈ Δ(B)} x^T C y`. -/
noncomputable def maxMatrixValue (C : A → B → ℝ) : ℝ :=
  -matValue (fun a b ↦ -C a b)

theorem maxMatrixValue_mono {C D : A → B → ℝ} (h : ∀ a b, C a b ≤ D a b) :
    maxMatrixValue C ≤ maxMatrixValue D :=
  neg_le_neg (matValue_mono fun a b ↦ neg_le_neg (h a b))

theorem maxMatrixValue_const (c : ℝ) : maxMatrixValue (fun (_ : A) (_ : B) ↦ c) = c := by
  unfold maxMatrixValue
  let z := matSaddle (fun (_ : A) (_ : B) ↦ -c)
  change -matPayoff (fun _ _ ↦ -c) z.row.1 z.col.1 = c
  unfold matPayoff
  have hrow : ∑ a : A, z.row.1 a = 1 := z.row.2.2
  have hcol : ∑ b : B, z.col.1 b = 1 := z.col.2.2
  calc -(∑ a : A, z.row.1 a * ∑ b : B, z.col.1 b * -c)
      = -(∑ a : A, z.row.1 a * (-c)) := by simp_rw [← sum_mul, hcol, one_mul]
    _ = -(-c) := by rw [← sum_mul, hrow, one_mul]
    _ = c := neg_neg c

theorem abs_maxMatrixValue_sub_le {C D : A → B → ℝ} {ε : ℝ}
    (h : ∀ a b, |C a b - D a b| ≤ ε) :
    |maxMatrixValue C - maxMatrixValue D| ≤ ε := by
  unfold maxMatrixValue
  rw [show -matValue (fun a b ↦ -C a b) - -matValue (fun a b ↦ -D a b) =
      -(matValue (fun a b ↦ -C a b) - matValue (fun a b ↦ -D a b)) by ring,
    abs_neg]
  exact abs_matValue_sub_le fun a b ↦ by
    rw [show -C a b - -D a b = -(C a b - D a b) by ring, abs_neg]; exact h a b

/-- Discounted Shapley operator for a maximizing Player 1:
`(T_l v)(s) = max_{x} min_{y} E_{x,y}[l r(s,a,b) + (1 - l) E[v(s')]]`. -/
noncomputable def shapleyOp (G : StochGame S A B) (l : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  maxMatrixValue (fun a b ↦ l * G.reward s a b + (1 - l) * ∑ s' : S, G.trans s a b s' * v s')

/-- The Shapley operator `shapleyOp G l` is a `(1 - l)`-contraction in the sup norm
for every `l ∈ (0, 1]`. Ref: [shapley1953]. -/
@[main_result, cite shapley1953 "Discounted stochastic-game operator" (relation := specializes)]
theorem shapleyOp_contracting (G : StochGame S A B) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ContractingWith ⟨1 - l, sub_nonneg.mpr hl1⟩ (shapleyOp G l) := by
  refine ⟨by change 1 - l < 1; linarith, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hl1) (norm_nonneg _))).2 fun s ↦ ?_
  change |shapleyOp G l v s - shapleyOp G l w s| ≤ (1 - l) * ‖v - w‖
  refine abs_maxMatrixValue_sub_le fun a b ↦ ?_
  have hdiff : (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * v s') -
        (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * w s') =
      (1 - l) * ∑ s', G.trans s a b s' * (v s' - w s') := by
    have : ∑ s', G.trans s a b s' * (v s' - w s') =
        (∑ s', G.trans s a b s' * v s') - ∑ s', G.trans s a b s' * w s' := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun s' _ ↦ by ring
    rw [this]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl1)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hl1)
  calc |∑ s', G.trans s a b s' * (v s' - w s')|
      ≤ ∑ s', |G.trans s a b s' * (v s' - w s')| := abs_sum_le_sum_abs _ _
    _ = ∑ s', G.trans s a b s' * |v s' - w s'| :=
        sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (G.trans_nonneg s a b s')]
    _ ≤ ∑ s', G.trans s a b s' * ‖v - w‖ :=
        sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (v - w) s')
          (G.trans_nonneg s a b s')
    _ = ‖v - w‖ := by rw [← sum_mul, G.trans_sum, one_mul]

/-- The unique discounted Shapley value `v_l : S → ℝ` for any finite zero-sum stochastic game `G`
and discount factor `l ∈ (0, 1]`. -/
noncomputable def discVal (G : StochGame S A B) (l : ℝ) : S → ℝ :=
  if h : 0 < l ∧ l ≤ 1 then
    (shapleyOp_contracting G h.1 h.2).fixedPoint (shapleyOp G l)
  else 0

theorem discVal_fixed (G : StochGame S A B) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    shapleyOp G l (discVal G l) = discVal G l := by
  have h : discVal G l = (shapleyOp_contracting G hl0 hl1).fixedPoint (shapleyOp G l) := by
    unfold discVal; rw [dite_eq_left ⟨hl0, hl1⟩]
  rw [h]; exact (shapleyOp_contracting G hl0 hl1).fixedPoint_isFixedPt

theorem discVal_unique (G : StochGame S A B) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    {v : S → ℝ} (hv : shapleyOp G l v = v) : v = discVal G l := by
  have h : discVal G l = (shapleyOp_contracting G hl0 hl1).fixedPoint (shapleyOp G l) := by
    unfold discVal; rw [dite_eq_left ⟨hl0, hl1⟩]
  rw [h]; exact (shapleyOp_contracting G hl0 hl1).fixedPoint_unique hv

/-- Uniform bound `|discVal G l s| ≤ M` whenever `|G.reward s a b| ≤ M`. -/
theorem discVal_abs_le (G : StochGame S A B) {M l : ℝ} (hM : 0 ≤ M)
    (hrew : ∀ s a b, |G.reward s a b| ≤ M) (hl0 : 0 < l) (hl1 : l ≤ 1) (s : S) :
    |discVal G l s| ≤ M := by
  have hle : ‖discVal G l‖ ≤ M := by
    have hfp := discVal_fixed G hl0 hl1
    have hdiff : ‖discVal G l‖ ≤ l * M + (1 - l) * ‖discVal G l‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s' ↦ ?_
      change |discVal G l s'| ≤ l * M + (1 - l) * ‖discVal G l‖
      rw [← congrFun hfp s']
      have h0 : maxMatrixValue (fun (_ : A) (_ : B) ↦ (0 : ℝ)) = 0 := maxMatrixValue_const 0
      have hsub : |shapleyOp G l (discVal G l) s' -
          maxMatrixValue (fun (_ : A) (_ : B) ↦ (0 : ℝ))| ≤ l * M + (1 - l) * ‖discVal G l‖ :=
        abs_maxMatrixValue_sub_le fun a b ↦ by
          simp only [sub_zero]
          calc |l * G.reward s' a b + (1 - l) * ∑ s'', G.trans s' a b s'' * discVal G l s''|
              ≤ |l * G.reward s' a b| +
                |(1 - l) * ∑ s'', G.trans s' a b s'' * discVal G l s''| := abs_add_le _ _
            _ = l * |G.reward s' a b| +
                (1 - l) * |∑ s'', G.trans s' a b s'' * discVal G l s''| := by
                rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg (sub_nonneg.mpr hl1)]
            _ ≤ l * M + (1 - l) * ‖discVal G l‖ := by
                refine add_le_add (mul_le_mul_of_nonneg_left (hrew s' a b) hl0.le)
                  (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hl1))
                calc |∑ s'', G.trans s' a b s'' * discVal G l s''|
                    ≤ ∑ s'', |G.trans s' a b s'' * discVal G l s''| := abs_sum_le_sum_abs _ _
                  _ = ∑ s'', G.trans s' a b s'' * |discVal G l s''| :=
                      sum_congr rfl fun s'' _ ↦ by
                        rw [abs_mul, abs_of_nonneg (G.trans_nonneg s' a b s'')]
                  _ ≤ ∑ s'', G.trans s' a b s'' * ‖discVal G l‖ :=
                      sum_le_sum fun s'' _ ↦ mul_le_mul_of_nonneg_left
                        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (discVal G l) s'')
                        (G.trans_nonneg s' a b s'')
                  _ = ‖discVal G l‖ := by rw [← sum_mul, G.trans_sum, one_mul]
      rwa [h0, sub_zero] at hsub
    nlinarith
  have hle_s : |discVal G l s| ≤ ‖discVal G l‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (discVal G l) s
  exact hle_s.trans hle

/-- Exact Bellman–Shapley negation symmetry: `discVal G.neg l s = -discVal G l s`. -/
theorem discVal_neg (G : StochGame S A B) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (s : S) :
    discVal G.neg l s = -discVal G l s := by
  have hfix : shapleyOp G.neg l (fun s' ↦ -discVal G l s') = fun s' ↦ -discVal G l s' := by
    funext s'
    have hG := congrFun (discVal_fixed G hl0 hl1) s'
    rw [← hG]
    unfold shapleyOp maxMatrixValue StochGame.neg
    rw [neg_neg]
    set C : A → B → ℝ :=
      fun a b ↦ l * G.reward s' a b + (1 - l) * ∑ s'', G.trans s' a b s'' * discVal G l s''
    set D : B → A → ℝ :=
      fun b a ↦ -(l * -G.reward s' a b + (1 - l) * ∑ s'', G.trans s' a b s'' * -discVal G l s'')
    have hDC : ∀ b a, D b a = C a b := fun b a ↦ by
      dsimp [D, C]; simp_rw [mul_neg, sum_neg_distrib]; ring
    let z := matSaddle (fun a b ↦ -C a b)
    have hswap : ∀ (f : B → ℝ) (g : A → ℝ) (M : A → B → ℝ),
        ∑ b, f b * ∑ a, g a * M a b = ∑ a, g a * ∑ b, f b * M a b := fun f g M ↦ by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    let w : MatSaddle D := {
      row := z.col
      col := z.row
      isSaddle := fun q hq p hp ↦ by
        simp only [matPayoff, hDC]
        rw [hswap q z.row.1 C, hswap z.col.1 p C]
        have hs1 := z.isSaddle z.row.1 z.row.2 q hq
        have hs2 := z.isSaddle p hp z.col.1 z.col.2
        simp only [matPayoff, mul_neg, sum_neg_distrib] at hs1 hs2
        linarith
    }
    change -matValue D = matValue (fun a b ↦ -C a b)
    rw [← w.payoff_eq_value, ← z.payoff_eq_value]
    simp only [matPayoff, hDC, mul_neg, sum_neg_distrib]
    rw [hswap z.col.1 z.row.1 C]
  exact congrFun (discVal_unique G.neg hl0 hl1 hfix).symm s

/-- Optimal stationary mixed strategy for Player 1 extracted from `matSaddle` at `discVal`. -/
noncomputable def optStrat1 (G : StochGame S A B) (l : ℝ) (s : S) : A → ℝ :=
  (matSaddle (fun a b ↦
    -(l * G.reward s a b + (1 - l) * ∑ s' : S, G.trans s a b s' * discVal G l s'))).row.1

theorem optStrat1_isMix (G : StochGame S A B) (l : ℝ) (s : S) :
    IsMix (optStrat1 G l s) :=
  (matSaddle _).row.2

/-- **Unconditional Shapley Bellman inequality** for `optStrat1 G l` against every pure action `b`
(discharges `hshap` completely!). Ref: [shapley1953]. -/
@[main_result, cite shapley1953 "Stationary discounted optimality equations"
  (relation := specializes)]
theorem optStrat1_bellman_ge (G : StochGame S A B) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (s : S) (b : B) :
    discVal G l s ≤ ∑ a : A, optStrat1 G l s a *
      (l * G.reward s a b + (1 - l) * ∑ s' : S, G.trans s a b s' * discVal G l s') := by
  classical
  set C : A → B → ℝ :=
    fun a b' ↦ -(l * G.reward s a b' + (1 - l) * ∑ s' : S, G.trans s a b' s' * discVal G l s')
  let z := matSaddle C
  have hval : discVal G l s = -matPayoff C z.row.1 z.col.1 := by
    have hfix := congrFun (discVal_fixed G hl0 hl1) s
    rw [← hfix]; rfl
  have hpure : (Pi.single b (1 : ℝ) : B → ℝ) ∈ simplexSet B :=
    ⟨fun b' ↦ by by_cases h : b' = b <;> simp [h], by simp⟩
  have hsad := z.isSaddle z.row.1 z.row.2 (Pi.single b 1) hpure
  rw [hval]
  have hpay : matPayoff C z.row.1 (Pi.single b 1) =
      -(∑ a : A, optStrat1 G l s a *
        (l * G.reward s a b + (1 - l) * ∑ s' : S, G.trans s a b s' * discVal G l s')) := by
    simp only [matPayoff, optStrat1, C, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, z]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  linarith

/-- **Unconditional Bellman difference inequality** between any `l, μ ∈ (0, 1]`. -/
theorem discVal_bellman_diff (G : StochGame S A B) {M l μ : ℝ}
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (s : S) :
    |discVal G l s - discVal G μ s| ≤
      (1 - l) * ‖discVal G l - discVal G μ‖ + 2 * M * |l - μ| := by
  have hM : 0 ≤ M := by
    have := abs_nonneg (G.reward s (Classical.arbitrary A) (Classical.arbitrary B))
    exact this.trans (hrew s _ _)
  have hfixl := congrFun (discVal_fixed G hl0 hl1) s
  have hfixμ := congrFun (discVal_fixed G hμ0 hμ1) s
  rw [← hfixl, ← hfixμ]
  refine abs_maxMatrixValue_sub_le fun a b ↦ ?_
  have heq :
      (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * discVal G l s') -
      (μ * G.reward s a b + (1 - μ) * ∑ s', G.trans s a b s' * discVal G μ s') =
      (1 - l) * ∑ s', G.trans s a b s' * (discVal G l s' - discVal G μ s') +
      (l - μ) * (G.reward s a b - ∑ s', G.trans s a b s' * discVal G μ s') := by
    have : ∑ s', G.trans s a b s' * (discVal G l s' - discVal G μ s') =
        (∑ s', G.trans s a b s' * discVal G l s') - ∑ s', G.trans s a b s' * discVal G μ s' := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun s' _ ↦ by ring
    rw [this]; ring
  rw [heq]
  calc |(1 - l) * ∑ s', G.trans s a b s' * (discVal G l s' - discVal G μ s') +
        (l - μ) * (G.reward s a b - ∑ s', G.trans s a b s' * discVal G μ s')|
      ≤ |(1 - l) * ∑ s', G.trans s a b s' * (discVal G l s' - discVal G μ s')| +
        |(l - μ) * (G.reward s a b - ∑ s', G.trans s a b s' * discVal G μ s')| :=
        abs_add_le _ _
    _ = (1 - l) * |∑ s', G.trans s a b s' * (discVal G l s' - discVal G μ s')| +
        |l - μ| * |G.reward s a b - ∑ s', G.trans s a b s' * discVal G μ s'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl1)]
    _ ≤ (1 - l) * ‖discVal G l - discVal G μ‖ + |l - μ| * (2 * M) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hl1))
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        · calc |∑ s', G.trans s a b s' * (discVal G l s' - discVal G μ s')|
              ≤ ∑ s', |G.trans s a b s' * (discVal G l s' - discVal G μ s')| :=
                abs_sum_le_sum_abs _ _
            _ = ∑ s', G.trans s a b s' * |discVal G l s' - discVal G μ s'| :=
                sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (G.trans_nonneg s a b s')]
            _ ≤ ∑ s', G.trans s a b s' * ‖discVal G l - discVal G μ‖ :=
                sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
                  (by simpa [Real.norm_eq_abs, Pi.sub_apply] using
                    norm_le_pi_norm (discVal G l - discVal G μ) s')
                  (G.trans_nonneg s a b s')
            _ = ‖discVal G l - discVal G μ‖ := by rw [← sum_mul, G.trans_sum, one_mul]
        · have hvbd : |∑ s', G.trans s a b s' * discVal G μ s'| ≤ M := by
            calc |∑ s', G.trans s a b s' * discVal G μ s'|
                ≤ ∑ s', |G.trans s a b s' * discVal G μ s'| := abs_sum_le_sum_abs _ _
              _ = ∑ s', G.trans s a b s' * |discVal G μ s'| :=
                  sum_congr rfl fun s' _ ↦ by
                    rw [abs_mul, abs_of_nonneg (G.trans_nonneg s a b s')]
              _ ≤ ∑ s', G.trans s a b s' * M :=
                  sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
                    (discVal_abs_le G hM hrew hμ0 hμ1 s') (G.trans_nonneg s a b s')
              _ = M := by rw [← sum_mul, G.trans_sum, one_mul]
          calc |G.reward s a b - ∑ s', G.trans s a b s' * discVal G μ s'|
              ≤ |G.reward s a b| + |∑ s', G.trans s a b s' * discVal G μ s'| := abs_sub _ _
            _ ≤ M + M := add_le_add (hrew s a b) hvbd
            _ = 2 * M := by ring
    _ = (1 - l) * ‖discVal G l - discVal G μ‖ + 2 * M * |l - μ| := by ring

/-- **Unconditional discount-Lipschitz bound** for any finite zero-sum stochastic game `G`
on `(0, 1]` (zero assumed `hcontr_l`/`hcontr_m`!). Ref: [shapley1953]. -/
@[main_result, cite shapley1953
  "Lipschitz continuity of discounted value"]
theorem discVal_lip (G : StochGame S A B) {M l μ : ℝ}
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (s : S) :
    |discVal G l s - discVal G μ s| ≤ (2 * M / max l μ) * |l - μ| := by
  have hM : 0 ≤ M :=
    (abs_nonneg (G.reward s (Classical.arbitrary A) (Classical.arbitrary B))).trans (hrew s _ _)
  set d : ℝ := ‖discVal G l - discVal G μ‖
  have hbound : ∀ (a b : ℝ), 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ‖discVal G a - discVal G b‖ ≤ (2 * M / a) * |a - b| := fun a b ha0 ha1 hb0 hb1 ↦ by
    have hsup : ‖discVal G a - discVal G b‖ ≤
        (1 - a) * ‖discVal G a - discVal G b‖ + 2 * M * |a - b| :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s' ↦ by
        simpa [Real.norm_eq_abs, Pi.sub_apply] using
          discVal_bellman_diff G hrew ha0 ha1 hb0 hb1 s'
    have h1 : a * ‖discVal G a - discVal G b‖ ≤ 2 * M * |a - b| := by linarith
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' ha0).mpr h1
  have hle : |discVal G l s - discVal G μ s| ≤ d := by
    simpa [Real.norm_eq_abs, Pi.sub_apply, d] using norm_le_pi_norm (discVal G l - discVal G μ) s
  by_cases hlm : l ≤ μ
  · rw [max_eq_right hlm]
    have hsym : ‖discVal G μ - discVal G l‖ = d := by rw [norm_sub_rev]
    have hb := hbound μ l hμ0 hμ1 hl0 hl1
    rw [hsym, abs_sub_comm] at hb
    exact hle.trans hb
  · rw [max_eq_left (le_of_not_ge hlm)]
    exact hle.trans (hbound l μ hl0 hl1 hμ0 hμ1)

/-! ### Part 4: Genuine Mertens–Neyman (1981) adaptive strategy & uniform value existence -/

/-- Exact Mertens–Neyman adaptive state variable `z_t ≥ L` computed along the play history `h`. -/
noncomputable def mnZFun (G : StochGame S A B) (K L ε : ℝ) : List (S × A × B) → S → ℝ
  | [], _ => L
  | (s, a, b) :: h, s' =>
    max L (mnZFun G K L ε h s + G.reward s a b - discVal G (mnLam K (mnZFun G K L ε h s)) s' + ε)

theorem mnZFun_ge_floor (G : StochGame S A B) (K L ε : ℝ) :
    ∀ h s, L ≤ mnZFun G K L ε h s
  | [], _ => le_rfl
  | (_, _, _) :: _, _ => le_max_left _ _

theorem mnZFun_step_abs_le (G : StochGame S A B) {K L ε M : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (h : List (S × A × B)) (s : S) (a : A) (b : B) (s' : S) :
    |mnZFun G K L ε ((s, a, b) :: h) s' - mnZFun G K L ε h s| ≤ 2 * M + ε := by
  set z := mnZFun G K L ε h s
  have hz_ge_L : L ≤ z := mnZFun_ge_floor G K L ε h s
  have hlam0 : 0 < mnLam K z := mnLam_pos (by linarith)
  have hlam1 : mnLam K z ≤ 1 := mnLam_le_one hK (by linarith)
  have hr := abs_le.mp (hrew s a b)
  have hv := abs_le.mp (discVal_abs_le G hM hrew hlam0 hlam1 s')
  change |max L (z + G.reward s a b - discVal G (mnLam K z) s' + ε) - z| ≤ 2 * M + ε
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : z + G.reward s a b - discVal G (mnLam K z) s' + ε ≤
        max L (z + G.reward s a b - discVal G (mnLam K z) s' + ε) := le_max_right _ _
    linarith
  · have h2 : max L (z + G.reward s a b - discVal G (mnLam K z) s' + ε) ≤ z + (2 * M + ε) :=
      max_le (by linarith) (by linarith)
    linarith

/-- The exact Mertens–Neyman (1981) adaptive history-dependent strategy for Player 1:
at history `h` and state `s`, play a `mnLam K (mnZFun G K L ε h s)`-optimal Shapley action. -/
noncomputable def mnStrat1 (G : StochGame S A B) (K L ε : ℝ) : HistStrat S A B A where
  act h s := optStrat1 G (mnLam K (mnZFun G K L ε h s)) s
  isMix h s := optStrat1_isMix G (mnLam K (mnZFun G K L ε h s)) s

/-- **One-step submartingale inequality for the Mertens–Neyman potential**
`W(h, s) = mnPsi K (z h s) + discVal G (mnLam K (z h s)) s` (zero `hshap`, zero `hvar`!). -/
theorem mn_submartingale_step (G : StochGame S A B) {K L ε M C l₀ : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hε : 0 < ε) (hM : 0 ≤ M) (hC : 0 ≤ C) (hl₀1 : l₀ ≤ 1)
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (hlamL : mnLam K L ≤ l₀)
    (hpuiseux : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ → ∀ s : S,
      |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|)
    (hL_gap : 2 * (2 * M + ε) ≤ L)
    (hL_taylor : mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * (2 * M + ε) ^ 2 * L ^ (-1 : ℝ) ≤ ε / 4)
    (hL_var : C * (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * (2 * M + ε) *
      L ^ (-(1 / (2 * K))) ≤ ε / 4)
    (h : List (S × A × B)) (s : S) (b : B) :
    let z := mnZFun G K L ε
    let W : List (S × A × B) → S → ℝ :=
      fun h' s' ↦ mnPsi K (z h' s') + discVal G (mnLam K (z h' s')) s'
    W h s + (ε / 2) * mnLam K (z h s) ≤
      ∑ a : A, (mnStrat1 G K L ε).act h s a *
        ∑ s' : S, G.trans s a b s' * W ((s, a, b) :: h) s' := by
  intro z W
  set Δ : ℝ := 2 * M + ε
  set z₀ : ℝ := z h s
  have hz₀_ge : L ≤ z₀ := mnZFun_ge_floor G K L ε h s
  have hz₀_pos : 0 < z₀ := by linarith
  set l : ℝ := mnLam K z₀
  have hl_pos : 0 < l := mnLam_pos hz₀_pos
  have hl_le_l₀ : l ≤ l₀ := (mnLam_antitone hK (by linarith) hz₀_ge).trans hlamL
  have hl_le_1 : l ≤ 1 := hl_le_l₀.trans hl₀1
  have hpoint : ∀ a s',
      l * G.reward s a b + (1 - l) * discVal G l s' - discVal G l s + (ε / 2) * l ≤
        W ((s, a, b) :: h) s' - W h s := fun a s' ↦ by
    set z₁ : ℝ := z ((s, a, b) :: h) s'
    have hz₁_ge : L ≤ z₁ := mnZFun_ge_floor G K L ε ((s, a, b) :: h) s'
    have hz₁_pos : 0 < z₁ := by linarith
    set l₁ : ℝ := mnLam K z₁
    have hl₁_pos : 0 < l₁ := mnLam_pos hz₁_pos
    have hl₁_le_l₀ : l₁ ≤ l₀ := (mnLam_antitone hK (by linarith) hz₁_ge).trans hlamL
    have hstep_abs : |z₁ - z₀| ≤ Δ := mnZFun_step_abs_le G hK hL hε.le hM hrew h s a b s'
    have hstep_sym : |z₀ - z₁| ≤ Δ := by rwa [abs_sub_comm]
    have hratio : z₀ ≤ 2 * z₁ := by
      have := (abs_le.mp hstep_abs).1; linarith
    have htay := mnPsi_taylor_lower_bound hK hL hz₀_ge hz₁_ge hratio hstep_abs
    have htay_err :
        mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * Δ ^ 2 * z₀ ^ (-1 : ℝ) ≤ ε / 4 := by
      have hz_inv : z₀ ^ (-1 : ℝ) ≤ L ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hz₀_ge (by norm_num)
      have hβ_pos : 0 < mnBeta K := by linarith [(mnBeta_bounds hK).1]
      exact (mul_le_mul_of_nonneg_left hz_inv (by positivity)).trans hL_taylor
    have hpsi_lb : l * (z₁ - z₀) - (ε / 4) * l ≤ mnPsi K z₁ - mnPsi K z₀ := by
      have := mul_le_mul_of_nonneg_right htay_err hl_pos.le
      linarith
    have hmax_lb : G.reward s a b - discVal G l s' + ε ≤ z₁ - z₀ := by
      have h1 : z₀ + G.reward s a b - discVal G l s' + ε ≤ z₁ := le_max_right _ _
      linarith
    have hdrift := mn_puiseux_drift_bound hK hL hz₀_ge hz₁_ge hratio hstep_sym
    have hvar_lb : |discVal G l₁ s' - discVal G l s'| ≤ (ε / 4) * l := by
      calc |discVal G l₁ s' - discVal G l s'|
          ≤ C * |l₁ ^ (1 / K) - l ^ (1 / K)| :=
            hpuiseux l₁ l hl₁_pos hl₁_le_l₀ hl_pos hl_le_l₀ s'
        _ ≤ C * ((mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ *
              L ^ (-(1 / (2 * K))) * l) :=
            mul_le_mul_of_nonneg_left hdrift hC
        _ = (C * (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ *
              L ^ (-(1 / (2 * K)))) * l := by ring
        _ ≤ (ε / 4) * l := mul_le_mul_of_nonneg_right hL_var hl_pos.le
    have hdv_lb : -(ε / 4) * l ≤ discVal G l₁ s' - discVal G l s' := by
      linarith [(abs_le.mp hvar_lb).1]
    have hlm := mul_le_mul_of_nonneg_left hmax_lb hl_pos.le
    dsimp [W]; linarith
  have hbell := optStrat1_bellman_ge G hl_pos hl_le_1 s b
  have hsum_step :
      ∑ a : A, (mnStrat1 G K L ε).act h s a *
        ∑ s' : S, G.trans s a b s' *
          (l * G.reward s a b + (1 - l) * discVal G l s' - discVal G l s + (ε / 2) * l) ≤
      ∑ a : A, (mnStrat1 G K L ε).act h s a *
        ∑ s' : S, G.trans s a b s' * (W ((s, a, b) :: h) s' - W h s) :=
    sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hpoint a s') (G.trans_nonneg s a b s'))
      (((mnStrat1 G K L ε).isMix h s).1 a)
  have hlhs_eq :
      ∑ a : A, (mnStrat1 G K L ε).act h s a *
        ∑ s' : S, G.trans s a b s' *
          (l * G.reward s a b + (1 - l) * discVal G l s' - discVal G l s + (ε / 2) * l) =
      (∑ a : A, optStrat1 G l s a *
        (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * discVal G l s')) -
      discVal G l s + (ε / 2) * l := by
    have hin : ∀ a,
        ∑ s', G.trans s a b s' *
          (l * G.reward s a b + (1 - l) * discVal G l s' - discVal G l s + (ε / 2) * l) =
        (l * G.reward s a b + (1 - l) * ∑ s', G.trans s a b s' * discVal G l s') +
        (-discVal G l s + (ε / 2) * l) := fun a ↦ by
      have ht : ∑ s', G.trans s a b s' *
            (l * G.reward s a b - discVal G l s + (ε / 2) * l) =
          l * G.reward s a b - discVal G l s + (ε / 2) * l := by
        rw [← sum_mul, G.trans_sum, one_mul]
      have hre : ∀ s',
          G.trans s a b s' *
            (l * G.reward s a b + (1 - l) * discVal G l s' - discVal G l s + (ε / 2) * l) =
          G.trans s a b s' * (l * G.reward s a b - discVal G l s + (ε / 2) * l) +
          (1 - l) * (G.trans s a b s' * discVal G l s') := fun _ ↦ by ring
      simp_rw [hre, sum_add_distrib, ← mul_sum, ht]; ring
    simp_rw [hin, mul_add, sum_add_distrib, ← sum_mul, ((mnStrat1 G K L ε).isMix h s).2, one_mul]
    dsimp [mnStrat1, z₀, l]; ring
  have hrhs_eq :
      ∑ a : A, (mnStrat1 G K L ε).act h s a *
        ∑ s' : S, G.trans s a b s' * (W ((s, a, b) :: h) s' - W h s) =
      (∑ a : A, (mnStrat1 G K L ε).act h s a *
        ∑ s' : S, G.trans s a b s' * W ((s, a, b) :: h) s') - W h s := by
    have hin : ∀ a, ∑ s', G.trans s a b s' * (W ((s, a, b) :: h) s' - W h s) =
        (∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') - W h s := fun a ↦ by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, G.trans_sum, one_mul]
    simp_rw [hin, mul_sub, sum_sub_distrib, ← sum_mul, ((mnStrat1 G K L ε).isMix h s).2, one_mul]
  linarith

/-- **Game-tree submartingale inequality** summed over any horizon `n` against any history-dependent
opponent strategy `τ`. -/
theorem mn_submartingale_tree (G : StochGame S A B) {K L ε M C l₀ : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hε : 0 < ε) (hM : 0 ≤ M) (hC : 0 ≤ C) (hl₀1 : l₀ ≤ 1)
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (hlamL : mnLam K L ≤ l₀)
    (hpuiseux : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ → ∀ s : S,
      |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|)
    (hL_gap : 2 * (2 * M + ε) ≤ L)
    (hL_taylor : mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * (2 * M + ε) ^ 2 * L ^ (-1 : ℝ) ≤ ε / 4)
    (hL_var : C * (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * (2 * M + ε) *
      L ^ (-(1 / (2 * K))) ≤ ε / 4)
    (τ : HistStrat S A B B) :
    let σ := mnStrat1 G K L ε
    let z := mnZFun G K L ε
    let W : List (S × A × B) → S → ℝ :=
      fun h' s' ↦ mnPsi K (z h' s') + discVal G (mnLam K (z h' s')) s'
    ∀ n h s,
      W h s + (ε / 2) * gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n h s ≤
        gameTreeTerminal G σ τ W n h s := by
  intro σ z W n; induction n with
  | zero => intro h s; simp [gameTreeSum, gameTreeTerminal]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum, gameTreeTerminal]
    have hstep_b : ∀ b,
        W h s + (ε / 2) * mnLam K (z h s) ≤
          ∑ a, σ.act h s a * ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s' := fun b ↦
      mn_submartingale_step G hK hL hε hM hC hl₀1 hrew hlamL hpuiseux hL_gap hL_taylor hL_var
        h s b
    have hstep_avg :
        W h s + (ε / 2) * mnLam K (z h s) ≤
          ∑ a, σ.act h s a * ∑ b, τ.act h s b *
            ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s' := by
      calc W h s + (ε / 2) * mnLam K (z h s)
          = ∑ b, τ.act h s b * (W h s + (ε / 2) * mnLam K (z h s)) := by
            rw [← sum_mul, (τ.isMix h s).2, one_mul]
        _ ≤ ∑ b, τ.act h s b *
              ∑ a, σ.act h s a * ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s' :=
            sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hstep_b b) ((τ.isMix h s).1 b)
        _ = ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s' := by
            simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    have hih_avg :
        (∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
        (ε / 2) * ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' *
            gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s' ≤
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' * gameTreeTerminal G σ τ W n ((s, a, b) :: h) s' := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ ↦ ?_
      rw [mul_left_comm (ε / 2), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((σ.isMix h s).1 a)
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun b _ ↦ ?_
      rw [mul_left_comm (ε / 2), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((τ.isMix h s).1 b)
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun s' _ ↦ ?_
      rw [mul_left_comm (ε / 2), ← mul_add]
      exact mul_le_mul_of_nonneg_left (ih ((s, a, b) :: h) s') (G.trans_nonneg s a b s')
    have hsum_eq :
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' *
            (mnLam K (z h s) +
              gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s') =
        mnLam K (z h s) +
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' *
            gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s' := by
      have hin : ∀ a b,
          ∑ s', G.trans s a b s' *
            (mnLam K (z h s) +
              gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s') =
          mnLam K (z h s) +
          ∑ s', G.trans s a b s' *
            gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s' :=
        fun a b ↦ by simp_rw [mul_add, sum_add_distrib, ← sum_mul, G.trans_sum, one_mul]
      have hτ : ∀ _a : A, ∑ b, τ.act h s b * mnLam K (z h s) = mnLam K (z h s) := fun _ ↦ by
        rw [← sum_mul, (τ.isMix h s).2, one_mul]
      have hinner_a : ∀ a : A,
          σ.act h s a * ∑ b, τ.act h s b *
            (mnLam K (z h s) +
              ∑ s', G.trans s a b s' *
                gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s') =
          σ.act h s a * mnLam K (z h s) +
          σ.act h s a * ∑ b, τ.act h s b *
            ∑ s', G.trans s a b s' *
              gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s' :=
        fun a ↦ by
          simp_rw [mul_add, sum_add_distrib, hτ a]
          rw [mul_add]
      calc ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' *
                (mnLam K (z h s) +
                  gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s')
          = ∑ a, (σ.act h s a * mnLam K (z h s) +
              σ.act h s a * ∑ b, τ.act h s b *
                ∑ s', G.trans s a b s' *
                  gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s'))
                    n ((s, a, b) :: h) s') := sum_congr rfl fun a _ ↦ by
            simp_rw [hin a]; exact hinner_a a
        _ = mnLam K (z h s) + ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' *
                gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n ((s, a, b) :: h) s' :=
            by rw [sum_add_distrib, ← sum_mul, (σ.isMix h s).2, one_mul]
    rw [hsum_eq]
    linarith

/-- **Exact Mertens–Neyman (1981) finite-horizon lower-value guarantee on the actual game tree**:
for any `ε > 0` and sufficiently large `L`, playing `mnStrat1 G K L ε` guarantees
`n * (vStar s₀ - 3 * ε) - C(M, K, L, ε) ≤ gameTreeExpect G (mnStrat1 G K L ε) τ n [] s₀`
**simultaneously for ALL horizons `n : ℕ`, ALL states `s₀ : S`, and ALL arbitrary
history-dependent opponent strategies `τ`**! -/
theorem mn_gameTree_lower_bound (G : StochGame S A B) {K L ε M C l₀ : ℝ}
    (vStar : S → ℝ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hε : 0 < ε) (hM : 0 ≤ M) (hC : 0 ≤ C) (hl₀1 : l₀ ≤ 1)
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (hlamL : mnLam K L ≤ l₀)
    (hpuiseux : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ → ∀ s : S,
      |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|)
    (hclose : ∀ s : S, vStar s - ε ≤ discVal G (mnLam K L) s)
    (hphi : mnPhi K L ≤ ε)
    (hL_gap : 2 * (2 * M + ε) ≤ L)
    (hL_taylor : mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * (2 * M + ε) ^ 2 * L ^ (-1 : ℝ) ≤ ε / 4)
    (hL_var : C * (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * (2 * M + ε) *
      L ^ (-(1 / (2 * K))) ≤ ε / 4)
    (τ : HistStrat S A B B) (n : ℕ) (s₀ : S) :
    let Δ : ℝ := 2 * M + ε
    let B₀ : ℝ := (2 / ε) * (2 * M + mnPhi K L)
    (n : ℝ) * (vStar s₀ - 3 * ε) - (ε / 4 + Δ / mnLam K (L + Δ)) * B₀ ≤
      gameTreeExpect G (mnStrat1 G K L ε) τ n [] s₀ := by
  intro Δ B₀
  set σ := mnStrat1 G K L ε
  set z := mnZFun G K L ε
  set W : List (S × A × B) → S → ℝ :=
    fun h' s' ↦ mnPsi K (z h' s') + discVal G (mnLam K (z h' s')) s'
  have hlamL_pos : 0 < mnLam K L := mnLam_pos (by linarith)
  have hlamL_le1 : mnLam K L ≤ 1 := hlamL.trans hl₀1
  -- 1. Horizon-independent occupation bound `E[∑ λ(z_t)] ≤ B₀`.
  have hsub := mn_submartingale_tree G hK hL hε hM hC hl₀1 hrew hlamL hpuiseux
    hL_gap hL_taylor hL_var τ
  have hW_ub : ∀ h' s', W h' s' ≤ M := fun h' s' ↦ by
    have hz_ge : L ≤ z h' s' := mnZFun_ge_floor G K L ε h' s'
    have hpsi : mnPsi K (z h' s') < 0 := mnPsi_neg hK (by linarith)
    have hdv := (abs_le.mp (discVal_abs_le G hM hrew (mnLam_pos (by linarith))
      ((mnLam_antitone hK (by linarith) hz_ge).trans hlamL |>.trans hl₀1) s')).2
    dsimp [W]; linarith
  have hW0_lb : -mnPhi K L - M ≤ W [] s₀ := by
    have hpsi := mnPsi_ge_neg_mnPhi hK (by linarith) (le_rfl : L ≤ L)
    have hdv := (abs_le.mp (discVal_abs_le G hM hrew hlamL_pos hlamL_le1 s₀)).1
    dsimp [W, z, mnZFun]; linarith
  have hW0_vstar : vStar s₀ - 2 * ε ≤ W [] s₀ := by
    have hpsi := mnPsi_ge_neg_mnPhi hK (by linarith) (le_rfl : L ≤ L)
    have hcl := hclose s₀
    dsimp [W, z, mnZFun]; linarith
  have hlam_sum :
      gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n [] s₀ ≤ B₀ := by
    have hterm_ub : gameTreeTerminal G σ τ W n [] s₀ ≤ M :=
      (gameTreeTerminal_mono G σ τ hW_ub n [] s₀).trans_eq (gameTreeTerminal_const G σ τ M n [] s₀)
    have hs := hsub n [] s₀
    have h1 : (ε / 2) * gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n [] s₀ ≤
        2 * M + mnPhi K L := by linarith
    calc gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s')) n [] s₀
        ≤ (2 * M + mnPhi K L) / (ε / 2) := (le_div_iff₀' (by positivity)).mpr h1
      _ = B₀ := by dsimp [B₀]; ring
  -- 2. Expected value along play: `E[∑ v(λ_t, s_{t+1})] ≥ n(v*(s₀) - 2ε) - (ε/4) B₀`.
  have hnext_v_lb :
      (n : ℝ) * (vStar s₀ - 2 * ε) ≤
        gameTreeSum G σ τ (fun h' s' a b s'' ↦ discVal G (mnLam K (z ((s', a, b) :: h') s'')) s'')
          n [] s₀ := by
    rw [gameTreeSum_next_eq_sum_terminal G σ τ
      (fun h' s' ↦ discVal G (mnLam K (z h' s')) s') n [] s₀]
    calc (n : ℝ) * (vStar s₀ - 2 * ε)
        = ∑ _t ∈ range n, (vStar s₀ - 2 * ε) := by simp [mul_sub]
      _ ≤ ∑ t ∈ range n,
            gameTreeTerminal G σ τ (fun h' s' ↦ discVal G (mnLam K (z h' s')) s') (t + 1) [] s₀ :=
          sum_le_sum fun t _ ↦ by
            have hW_le_v : ∀ h' s', W h' s' ≤ discVal G (mnLam K (z h' s')) s' := fun h' s' ↦ by
              have hz_ge : L ≤ z h' s' := mnZFun_ge_floor G K L ε h' s'
              dsimp [W]; linarith [mnPsi_neg hK (by linarith : 0 < z h' s')]
            have hlam_nn : 0 ≤ gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s'))
                (t + 1) [] s₀ :=
              gameTreeSum_nonneg G σ τ (fun h' s' _ _ _ ↦
                (mnLam_pos (by linarith [mnZFun_ge_floor G K L ε h' s'])).le) (t + 1) [] s₀
            have h1 := hsub (t + 1) [] s₀
            have h2 := gameTreeTerminal_mono G σ τ hW_le_v (t + 1) [] s₀
            have h3 : 0 ≤ (ε / 2) * gameTreeSum G σ τ (fun h' s' _ _ _ ↦ mnLam K (z h' s'))
                (t + 1) [] s₀ := mul_nonneg (by linarith) hlam_nn
            linarith
  have hv_step_lb : ∀ h' s' a b s'',
      discVal G (mnLam K (z ((s', a, b) :: h') s'')) s'' - (ε / 4) * mnLam K (z h' s') ≤
        discVal G (mnLam K (z h' s')) s'' := fun h' s' a b s'' ↦ by
    set z₁ := z h' s'
    set z₂ := z ((s', a, b) :: h') s''
    have hz₁_ge : L ≤ z₁ := mnZFun_ge_floor G K L ε h' s'
    have hz₂_ge : L ≤ z₂ := mnZFun_ge_floor G K L ε ((s', a, b) :: h') s''
    have hstep_abs : |z₂ - z₁| ≤ Δ := mnZFun_step_abs_le G hK hL hε.le hM hrew h' s' a b s''
    have hstep_sym : |z₁ - z₂| ≤ Δ := by rwa [abs_sub_comm]
    have hratio : z₁ ≤ 2 * z₂ := by have := (abs_le.mp hstep_abs).1; linarith
    have hdrift := mn_puiseux_drift_bound hK hL hz₁_ge hz₂_ge hratio hstep_sym
    have hvar_lb : |discVal G (mnLam K z₂) s'' - discVal G (mnLam K z₁) s''| ≤
        (ε / 4) * mnLam K z₁ := by
      calc |discVal G (mnLam K z₂) s'' - discVal G (mnLam K z₁) s''|
          ≤ C * |mnLam K z₂ ^ (1 / K) - mnLam K z₁ ^ (1 / K)| :=
            hpuiseux (mnLam K z₂) (mnLam K z₁)
              (mnLam_pos (by linarith)) ((mnLam_antitone hK (by linarith) hz₂_ge).trans hlamL)
              (mnLam_pos (by linarith)) ((mnLam_antitone hK (by linarith) hz₁_ge).trans hlamL) s''
        _ ≤ C * ((mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ *
              L ^ (-(1 / (2 * K))) * mnLam K z₁) := mul_le_mul_of_nonneg_left hdrift hC
        _ = (C * (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ *
              L ^ (-(1 / (2 * K)))) * mnLam K z₁ := by ring
        _ ≤ (ε / 4) * mnLam K z₁ :=
            mul_le_mul_of_nonneg_right hL_var (mnLam_pos (by linarith)).le
    linarith [(abs_le.mp hvar_lb).2]
  -- 3. Floor-clipping slack bound `c_t ≤ (Δ / mnLam K (L + Δ)) * mnLam K z_t`.
  let c : List (S × A × B) → S → A → B → S → ℝ :=
    fun h' s' a b s'' ↦
      max 0 (L - (z h' s' + G.reward s' a b - discVal G (mnLam K (z h' s')) s'' + ε))
  have hc_ub : ∀ h' s' a b s'',
      c h' s' a b s'' ≤ (Δ / mnLam K (L + Δ)) * mnLam K (z h' s') := fun h' s' a b s'' ↦ by
    set z₁ := z h' s'
    have hz₁_ge : L ≤ z₁ := mnZFun_ge_floor G K L ε h' s'
    have hlam_d_pos : 0 < mnLam K (L + Δ) := mnLam_pos (by positivity)
    have hlam1_pos : 0 < mnLam K z₁ := mnLam_pos (by linarith)
    have hr := abs_le.mp (hrew s' a b)
    have hv := abs_le.mp (discVal_abs_le G hM hrew hlam1_pos
      ((mnLam_antitone hK (by linarith) hz₁_ge).trans hlamL |>.trans hl₀1) s'')
    dsimp [c]
    refine max_le (by positivity) ?_
    by_cases hhit : L - (z₁ + G.reward s' a b - discVal G (mnLam K z₁) s'' + ε) ≤ 0
    · exact hhit.trans (by positivity)
    · push Not at hhit
      have hsmall : z₁ ≤ L + Δ := by dsimp [Δ]; linarith
      have hgap : L - (z₁ + G.reward s' a b - discVal G (mnLam K z₁) s'' + ε) ≤ Δ := by
        dsimp [Δ]; linarith
      have hlam_ge : mnLam K (L + Δ) ≤ mnLam K z₁ := mnLam_antitone hK (by linarith) hsmall
      have h1 : 1 ≤ mnLam K z₁ / mnLam K (L + Δ) := (one_le_div hlam_d_pos).mpr hlam_ge
      calc L - (z₁ + G.reward s' a b - discVal G (mnLam K z₁) s'' + ε)
          ≤ Δ := hgap
        _ = Δ * 1 := by ring
        _ ≤ Δ * (mnLam K z₁ / mnLam K (L + Δ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Δ / mnLam K (L + Δ)) * mnLam K z₁ := by ring
  -- 4. Exact payoff decomposition and sum over `t < n`.
  have hrew_lb : ∀ h' s' a b s'',
      (z ((s', a, b) :: h') s'' - z h' s') +
        discVal G (mnLam K (z ((s', a, b) :: h') s'')) s'' - ε -
        (ε / 4 + Δ / mnLam K (L + Δ)) * mnLam K (z h' s') ≤
      G.reward s' a b := fun h' s' a b s'' ↦ by
    have hsplit : z ((s', a, b) :: h') s'' =
        (z h' s' + G.reward s' a b - discVal G (mnLam K (z h' s')) s'' + ε) +
        c h' s' a b s'' := by
      dsimp [z, mnZFun, c]
      rcases le_total L (z h' s' + G.reward s' a b - discVal G (mnLam K (z h' s')) s'' + ε)
        with hle | hle
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
    have hv := hv_step_lb h' s' a b s''
    have hc := hc_ub h' s' a b s''
    linarith
  have htree := gameTreeSum_mono G σ τ hrew_lb n [] s₀
  rw [← gameTreeExpect_eq_gameTreeSum] at htree
  rw [gameTreeSum_sub, gameTreeSum_sub, gameTreeSum_add, gameTreeSum_telescope,
    gameTreeSum_const, gameTreeSum_smul] at htree
  have hz_tel : 0 ≤ gameTreeTerminal G σ τ z n [] s₀ - z [] s₀ := by
    have hge : L ≤ gameTreeTerminal G σ τ z n [] s₀ := by
      rw [← gameTreeTerminal_const G σ τ L n [] s₀]
      exact gameTreeTerminal_mono G σ τ (mnZFun_ge_floor G K L ε) n [] s₀
    change 0 ≤ gameTreeTerminal G σ τ z n [] s₀ - L; linarith
  have hcoeff_nn : 0 ≤ ε / 4 + Δ / mnLam K (L + Δ) := by
    have := mnLam_pos (K := K) (z := L + Δ) (by positivity)
    positivity
  have hpen := mul_le_mul_of_nonneg_left hlam_sum hcoeff_nn
  linarith

/-- Helper: any `1/K`-Puiseux Hölder function on `(0, l₀]` converges as `l → 0⁺`. -/
theorem tendsto_of_puiseux_holder {K C l₀ : ℝ} {f : ℝ → ℝ}
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hl₀ : 0 < l₀)
    (hpuiseux : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ →
      |f l - f μ| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|) :
    ∃ vStar : ℝ, Tendsto f (𝓝[>] 0) (𝓝 vStar) ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ → |f l - vStar| ≤ C * l ^ (1 / K) := by
  have hK_pos : 0 < K := by linarith
  have hp_pos : 0 < 1 / K := by positivity
  have hcauchy : Cauchy (Filter.map f (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    set δ : ℝ := min l₀ ((ε / (C + 1)) ^ K)
    have hδ_pos : 0 < δ := lt_min hl₀ (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨f '' Set.Ioo 0 δ, Filter.image_mem_map (Ioo_mem_nhdsGT hδ_pos), ?_⟩
    rintro _ ⟨l, ⟨hl0, hlδ⟩, rfl⟩ _ ⟨μ, ⟨hμ0, hμδ⟩, rfl⟩
    rw [Real.dist_eq]
    have hlp : l ^ (1 / K) < ε / (C + 1) := by
      have h1 : l < (ε / (C + 1)) ^ K := hlδ.trans_le (min_le_right _ _)
      calc l ^ (1 / K) < ((ε / (C + 1)) ^ K) ^ (1 / K) :=
            Real.rpow_lt_rpow hl0.le h1 hp_pos
        _ = ε / (C + 1) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hK_pos.ne', Real.rpow_one]
    have hμp : μ ^ (1 / K) < ε / (C + 1) := by
      have h1 : μ < (ε / (C + 1)) ^ K := hμδ.trans_le (min_le_right _ _)
      calc μ ^ (1 / K) < ((ε / (C + 1)) ^ K) ^ (1 / K) :=
            Real.rpow_lt_rpow hμ0.le h1 hp_pos
        _ = ε / (C + 1) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hK_pos.ne', Real.rpow_one]
    have hdiff : |l ^ (1 / K) - μ ^ (1 / K)| < ε / (C + 1) := by
      have hln : 0 ≤ l ^ (1 / K) := Real.rpow_nonneg hl0.le _
      have hμn : 0 ≤ μ ^ (1 / K) := Real.rpow_nonneg hμ0.le _
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |f l - f μ|
        ≤ C * |l ^ (1 / K) - μ ^ (1 / K)| :=
          hpuiseux l μ hl0 (hlδ.le.trans (min_le_left _ _)) hμ0 (hμδ.le.trans (min_le_left _ _))
      _ ≤ (C + 1) * |l ^ (1 / K) - μ ^ (1 / K)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdiff (by positivity)
      _ = ε := by field_simp [(show (C + 1 : ℝ) ≠ 0 by positivity)]
  obtain ⟨vStar, hvStar⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  refine ⟨vStar, hvStar, fun l hl0' hl_le ↦ ?_⟩
  have hlim_lhs : Tendsto (fun μ : ℝ ↦ |f l - f μ|) (𝓝[>] 0) (𝓝 |f l - vStar|) :=
    (tendsto_const_nhds.sub hvStar).abs
  have hlim_rhs : Tendsto (fun μ : ℝ ↦ C * |l ^ (1 / K) - μ ^ (1 / K)|) (𝓝[>] 0)
      (𝓝 (C * |l ^ (1 / K) - 0|)) := by
    have hμ0 : Tendsto (fun μ : ℝ ↦ μ ^ (1 / K)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_rpow_const hp_pos.le).tendsto 0
      rw [Real.zero_rpow hp_pos.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.sub hμ0).abs).const_mul C
  have hev : ∀ᶠ μ in 𝓝[>] 0, |f l - f μ| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)| :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hl₀) fun μ hμ ↦
      hpuiseux l μ hl0' hl_le hμ.1 hμ.2.le
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  rwa [sub_zero, abs_of_pos (Real.rpow_pos_of_pos hl0' _)] at hle

/-- **Mertens–Neyman (1981) Uniform Lower-Value Theorem** (zero `hshap`, zero `hvar`!):
if the constructed Shapley discounted value `discVal G` admits a `1/K`-Puiseux Hölder modulus
on `(0, l₀]`, then:
1. `discVal G l s → vStar s` as `l → 0⁺`, and
2. for every `ε > 0`, there exist a **single** history-dependent strategy `σ` of Player 1 and a
   horizon `N : ℕ` such that for **ALL `n ≥ N`**, **ALL** history-dependent opponent strategies `τ`,
   and **ALL** initial states `s₀ : S`:
   `vStar s₀ - ε ≤ gameTreeExpect G σ τ n [] s₀ / n`!
Adapted from [mertensneyman1981]; differs from the cited statement in formalization scope. -/
@[main_result, cite mertensneyman1981
  "Main theorem (Uniform lower value guarantee)" (relation := adapted)]
theorem mertens_neyman_uniform_lower_value (G : StochGame S A B) {K C l₀ : ℝ}
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hl₀ : 0 < l₀) (hl₀1 : l₀ ≤ 1)
    (hpuiseux : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ → ∀ s : S,
      |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|) :
    ∃ vStar : S → ℝ,
      (∀ s : S, Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 (vStar s))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat S A B A, ∃ N : ℕ,
        ∀ n ≥ N, ∀ τ : HistStrat S A B B, ∀ s₀ : S,
          vStar s₀ - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) := by
  have hK_pos : 0 < K := by linarith
  have hlim_all : ∀ s : S, ∃ v : ℝ,
      Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 v) ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ → |discVal G l s - v| ≤ C * l ^ (1 / K) :=
    fun s ↦ tendsto_of_puiseux_holder hK hC hl₀
      (fun l μ hl hl' hμ hμ' ↦ hpuiseux l μ hl hl' hμ hμ' s)
  choose vStar hvTend hvRate using hlim_all
  refine ⟨vStar, hvTend, fun ε hε ↦ ?_⟩
  classical
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ s a b, |G.reward s a b| ≤ M := by
    refine ⟨∑ s : S, ∑ a : A, ∑ b : B, |G.reward s a b|,
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun s a b ↦ ?_⟩
    calc |G.reward s a b|
        ≤ ∑ b' : B, |G.reward s a b'| :=
          single_le_sum (f := fun b' : B ↦ |G.reward s a b'|) (fun _ _ ↦ abs_nonneg _) (mem_univ b)
      _ ≤ ∑ a' : A, ∑ b' : B, |G.reward s a' b'| :=
          single_le_sum (f := fun a' : A ↦ ∑ b' : B, |G.reward s a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ a)
      _ ≤ ∑ s' : S, ∑ a' : A, ∑ b' : B, |G.reward s' a' b'| :=
          single_le_sum (f := fun s' : S ↦ ∑ a' : A, ∑ b' : B, |G.reward s' a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s)
  obtain ⟨M, hM, hrew⟩ := hM_exists
  set η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  set Δ : ℝ := 2 * M + η
  set c₁ : ℝ := 2 * K
  set c₂ : ℝ := mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * Δ ^ 2
  set c₃ : ℝ := C * (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ
  set c₄ : ℝ := C
  set L : ℝ := max (max 1 (2 * Δ)) (max (l₀ ^ (-(1 / mnBeta K)))
    (max (4 * c₂ / η) (max ((4 * c₃ / η) ^ (2 * K))
      (max ((c₁ / η) ^ (2 * K)) ((c₄ / η) ^ (2 * K))))))
  -- Wait: for `C * l^{1/K} ≤ η`, we need `l^{1/K} = L^{-β/K} ≤ L^{-1/(2K)}`.
  have hL_ge_1 : 1 ≤ L := (le_max_left 1 (2 * Δ)).trans (le_max_left _ _)
  have hL_pos : 0 < L := by linarith
  have hL_gap : 2 * Δ ≤ L := (le_max_right 1 (2 * Δ)).trans (le_max_left _ _)
  have hβ_pos : 0 < mnBeta K := by linarith [(mnBeta_bounds hK).1]
  have hlamL : mnLam K L ≤ l₀ := by
    have h1 : l₀ ^ (-(1 / mnBeta K)) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    calc mnLam K L = L ^ (-mnBeta K) := rfl
      _ ≤ (l₀ ^ (-(1 / mnBeta K))) ^ (-mnBeta K) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hl₀ _) h1 (by linarith)
      _ = l₀ := by
          rw [← Real.rpow_mul hl₀.le,
            show -(1 / mnBeta K) * -mnBeta K = 1 by field_simp [hβ_pos.ne'], Real.rpow_one]
  have hL_tay : mnBeta K * (2 : ℝ) ^ (mnBeta K + 1) * Δ ^ 2 * L ^ (-1 : ℝ) ≤ η / 4 := by
    have h1 : 4 * c₂ / η ≤ L :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : c₂ ≤ (η / 4) * L := by
      have := (div_le_iff₀ hη).mp h1; linarith
    rw [Real.rpow_neg_one]
    change c₂ * L⁻¹ ≤ η / 4
    calc c₂ * L⁻¹ ≤ ((η / 4) * L) * L⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = η / 4 := by field_simp [hL_pos.ne']
  have hL_pow_bound : ∀ a : ℝ, 0 ≤ a → (a / η) ^ (2 * K) ≤ L →
      a * L ^ (-(1 / (2 * K))) ≤ η := fun a ha hle ↦ by
    have h1 : a / η ≤ L ^ (1 / (2 * K)) := by
      calc a / η = ((a / η) ^ (2 * K)) ^ (1 / (2 * K)) := by
            rw [← Real.rpow_mul (by positivity),
              mul_one_div_cancel (by linarith : (2 * K : ℝ) ≠ 0), Real.rpow_one]
        _ ≤ L ^ (1 / (2 * K)) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    have h2 : L ^ (-(1 / (2 * K))) * L ^ (1 / (2 * K)) = 1 := by
      rw [← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero]
    calc a * L ^ (-(1 / (2 * K)))
        = η * (a / η) * L ^ (-(1 / (2 * K))) := by field_simp [hη.ne']
      _ ≤ η * L ^ (1 / (2 * K)) * L ^ (-(1 / (2 * K))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hη.le) (by positivity)
      _ = η * (L ^ (-(1 / (2 * K))) * L ^ (1 / (2 * K))) := by ring
      _ = η := by rw [h2, mul_one]
  have hL_var : C * (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ *
      L ^ (-(1 / (2 * K))) ≤ η / 4 := by
    have h1 : (4 * c₃ / η) ^ (2 * K) ≤ L :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have := hL_pow_bound (4 * c₃) (by positivity) h1
    change c₃ * L ^ (-(1 / (2 * K))) ≤ η / 4; linarith
  have hphi : mnPhi K L ≤ η := by
    have h1 : (c₁ / η) ^ (2 * K) ≤ L :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    exact hL_pow_bound c₁ (by positivity) h1
  have hclose : ∀ s : S, vStar s - η ≤ discVal G (mnLam K L) s := fun s ↦ by
    have h1 : (c₄ / η) ^ (2 * K) ≤ L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hr := hvRate s (mnLam K L) (mnLam_pos hL_pos) hlamL
    have hexp : mnLam K L ^ (1 / K) ≤ L ^ (-(1 / (2 * K))) := by
      unfold mnLam
      rw [← Real.rpow_mul hL_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hL_ge_1 ?_
      have hb := (mnBeta_bounds hK).1
      rw [show -mnBeta K * (1 / K) = -(mnBeta K / K) by ring]
      have hgt : 1 / (2 * K) ≤ mnBeta K / K := by
        rw [div_le_div_iff₀ (by positivity) hK_pos]; nlinarith
      linarith
    have hbd : C * mnLam K L ^ (1 / K) ≤ η :=
      (mul_le_mul_of_nonneg_left hexp hC).trans (hL_pow_bound c₄ hC h1)
    linarith [(abs_le.mp hr).1]
  set B₀ : ℝ := (2 / η) * (2 * M + mnPhi K L)
  set K₀ : ℝ := (η / 4 + Δ / mnLam K (L + Δ)) * B₀
  obtain ⟨N, hN⟩ := exists_nat_gt (K₀ / η)
  refine ⟨mnStrat1 G K L η, max N 1, fun n hn τ s₀ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := le_of_max_le_right hn; omega)
  have hlb := mn_gameTree_lower_bound G vStar hK hL_ge_1 hη hM hC hl₀1 hrew hlamL hpuiseux
    hclose hphi hL_gap hL_tay hL_var τ n s₀
  have hKn : K₀ / n ≤ η := by
    rw [div_le_iff₀ hn_pos]
    have h1 : K₀ / η < (n : ℝ) := hN.trans_le (by exact_mod_cast le_of_max_le_left hn)
    have h2 : K₀ < (n : ℝ) * η := (div_lt_iff₀ hη).mp h1
    linarith
  have hdiv := div_le_div_of_nonneg_right hlb hn_pos.le
  refine le_trans ?_ hdiv
  have hrew_lhs : ((n : ℝ) * (vStar s₀ - 3 * η) - K₀) / n = vStar s₀ - 3 * η - K₀ / n := by
    field_simp [hn_pos.ne']
  rw [hrew_lhs]; dsimp [η] at hKn ⊢; linarith

/-- **Full two-sided Mertens–Neyman (1981) Uniform Value Existence Theorem**
(zero `hshap`, zero `hvar`!):
if `discVal G` admits a `1/K`-Puiseux Hölder modulus near `0⁺` (from Bewley–Kohlberg 1976 /
`real_algebraic_puiseux_holder`), then the uniform value `vStar : S → ℝ` exists, equals
`lim_{l → 0⁺} discVal G l s`, and BOTH players possess `ε`-optimal adaptive history-dependent
strategies on the actual finite game tree uniformly for all `n ≥ N(ε)`, all `s₀ : S`, and all
arbitrary history-dependent opponent strategies!
Adapted from [mertensneyman1981]; differs from the cited statement in formalization scope. -/
@[main_result, cite mertensneyman1981
  "Main theorem (Existence of uniform value)" (relation := adapted)]
theorem mertens_neyman_uniform_value_exists (G : StochGame S A B) {K C l₀ : ℝ}
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hl₀ : 0 < l₀) (hl₀1 : l₀ ≤ 1)
    (hpuiseux : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ → ∀ s : S,
      |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|) :
    ∃ vStar : S → ℝ,
      (∀ s : S, Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 (vStar s))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat S A B A, ∃ N₁ : ℕ,
        ∀ n ≥ N₁, ∀ τ : HistStrat S A B B, ∀ s₀ : S,
          vStar s₀ - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat S A B B, ∃ N₂ : ℕ,
        ∀ n ≥ N₂, ∀ σ : HistStrat S A B A, ∀ s₀ : S,
          gameTreeExpect G σ τ n [] s₀ / n ≤ vStar s₀ + ε) := by
  obtain ⟨vStar, hvTend, hlo⟩ := mertens_neyman_uniform_lower_value G hK hC hl₀ hl₀1 hpuiseux
  have hpuiseux_neg : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ → ∀ s : S,
      |discVal G.neg l s - discVal G.neg μ s| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)| :=
    fun l μ hl hl' hμ hμ' s ↦ by
      rw [discVal_neg G hl (hl'.trans hl₀1) s, discVal_neg G hμ (hμ'.trans hl₀1) s,
        show -discVal G l s - -discVal G μ s = -(discVal G l s - discVal G μ s) by ring, abs_neg]
      exact hpuiseux l μ hl hl' hμ hμ' s
  obtain ⟨vNeg, hvNegTend, hhi⟩ :=
    mertens_neyman_uniform_lower_value G.neg hK hC hl₀ hl₀1 hpuiseux_neg
  have hvNeg_eq : ∀ s : S, vNeg s = -vStar s := fun s ↦ by
    have h1 : Tendsto (fun l ↦ discVal G.neg l s) (𝓝[>] 0) (𝓝 (-vStar s)) :=
      ((hvTend s).neg).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hl₀) fun l hl ↦
        (discVal_neg G hl.1 (hl.2.le.trans hl₀1) s).symm)
    exact tendsto_nhds_unique (hvNegTend s) h1
  refine ⟨vStar, hvTend, hlo, fun ε hε ↦ ?_⟩
  obtain ⟨τ, N₂, hN₂⟩ := hhi ε hε
  refine ⟨τ.unswap, N₂, fun n hn σ s₀ ↦ ?_⟩
  have h := hN₂ n hn σ.swap s₀
  rw [hvNeg_eq s₀] at h
  have hneg := gameTree_neg_expect G σ τ n [] s₀
  have hsw : swapHist ([] : List (S × A × B)) = [] := rfl
  rw [hsw] at hneg
  rw [hneg, neg_div] at h
  linarith

/-! ### Part 5: Direct constant-value corollary (no `hshap`!) -/

/-- **Unconditional game-tree uniform lower bound for constant discount factor `λ`** (`εVar = 0`):
for any fixed `λ ∈ (0, 1]`, playing `optStrat1 G l` guarantees against **every** history-dependent
opponent `τ` and **every** horizon `n ≥ 1`:
`v_min - ((1 - λ) / (λ * n)) * (v_max - v_min) ≤ E[(1/n) ∑_{t < n} r_t]`!
Adapted from [shapley1953]; differs from the cited statement in formalization scope. -/
@[main_result, cite shapley1953
  "Finite-horizon guarantee of discounted strategy" (relation := adapted)]
theorem gameTree_constant_lam_lower_bound (G : StochGame S A B) {l vMin vMax : ℝ}
    (hl_pos : 0 < l) (hl_le : l ≤ 1)
    (hv_lo : ∀ s, vMin ≤ discVal G l s) (hv_hi : ∀ s, discVal G l s ≤ vMax)
    (τ : HistStrat S A B B) {n : ℕ} (hn : 1 ≤ n) (h₀ : List (S × A × B)) (s₀ : S) :
    let σ : HistStrat S A B A := ⟨fun _ s ↦ optStrat1 G l s, fun _ s ↦ optStrat1_isMix G l s⟩
    vMin - ((1 - l) / l) * (vMax - vMin) / n ≤ gameTreeExpect G σ τ n h₀ s₀ / n := by
  intro σ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_nn : 0 ≤ (1 - l) / l := div_nonneg (sub_nonneg.mpr hl_le) hl_pos.le
  set W : List (S × A × B) → S → ℝ := fun _ s ↦ ((1 - l) / l) * discVal G l s
  suffices hmain : ∀ (m : ℕ) h s,
      (m : ℝ) * vMin - (gameTreeTerminal G σ τ W m h s - W h s) ≤
        gameTreeExpect G σ τ m h s by
    have ht := hmain n h₀ s₀
    have hterm_ub : gameTreeTerminal G σ τ W n h₀ s₀ ≤ ((1 - l) / l) * vMax :=
      (gameTreeTerminal_mono G σ τ (fun _ s ↦ mul_le_mul_of_nonneg_left (hv_hi s) hc_nn)
        n h₀ s₀).trans_eq (gameTreeTerminal_const G σ τ _ n h₀ s₀)
    have hw0 : ((1 - l) / l) * vMin ≤ W h₀ s₀ := mul_le_mul_of_nonneg_left (hv_lo s₀) hc_nn
    have htot : (n : ℝ) * vMin - ((1 - l) / l) * (vMax - vMin) ≤
        gameTreeExpect G σ τ n h₀ s₀ := by linarith
    refine le_trans ?_ (div_le_div_of_nonneg_right htot hn_pos.le)
    field_simp [hn_pos.ne']; exact le_rfl
  intro m; induction m with
  | zero => intro h s; simp [gameTreeTerminal, gameTreeExpect]
  | succ m ih =>
    intro h s
    have hbell : ∀ b : B,
        discVal G l s + W h s ≤ ∑ a : A, σ.act h s a *
          (G.reward s a b + ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') := fun b ↦ by
      have h1 := div_le_div_of_nonneg_right (optStrat1_bellman_ge G hl_pos hl_le s b) hl_pos.le
      have hL : discVal G l s / l = discVal G l s + W h s := by
        dsimp [W]; field_simp [hl_pos.ne']; ring
      have hR : (∑ a, optStrat1 G l s a * (l * G.reward s a b +
            (1 - l) * ∑ s', G.trans s a b s' * discVal G l s')) / l =
          ∑ a, σ.act h s a * (G.reward s a b + ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') :=
        by
          dsimp [σ, W]
          rw [div_eq_mul_inv, sum_mul]; refine sum_congr rfl fun a _ ↦ ?_
          rw [← div_eq_mul_inv, mul_div_assoc]; congr 1
          rw [add_div, mul_div_cancel_left₀ _ hl_pos.ne', mul_div_right_comm, mul_sum]
          congr 1; exact sum_congr rfl fun s' _ ↦ by ring
      linarith
    have havg : discVal G l s + W h s ≤
        ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
          (G.reward s a b + ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') := by
      calc discVal G l s + W h s
          = ∑ b, τ.act h s b * (discVal G l s + W h s) := by
            rw [← sum_mul, (τ.isMix h s).2, one_mul]
        _ ≤ ∑ b, τ.act h s b * ∑ a, σ.act h s a *
              (G.reward s a b + ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') :=
            sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hbell b) ((τ.isMix h s).1 b)
        _ = ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              (G.reward s a b + ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') := by
            simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    dsimp [gameTreeExpect, gameTreeTerminal]
    have hstep :
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          (G.reward s a b + ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
        ((m : ℝ) * vMin - ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' * gameTreeTerminal G σ τ W m ((s, a, b) :: h) s') ≤
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          (G.reward s a b + ∑ s', G.trans s a b s' *
            gameTreeExpect G σ τ m ((s, a, b) :: h) s') := by
      have hm_eq : (m : ℝ) * vMin =
          ∑ a, σ.act h s a * ∑ b, τ.act h s b * ∑ s', G.trans s a b s' * ((m : ℝ) * vMin) := by
        have h1 : ∀ a b, ∑ s', G.trans s a b s' * ((m : ℝ) * vMin) = (m : ℝ) * vMin :=
          fun a b ↦ by rw [← sum_mul, G.trans_sum, one_mul]
        simp_rw [h1, ← sum_mul, (τ.isMix h s).2, one_mul]
        rw [(σ.isMix h s).2, one_mul]
      have hcomb : ∀ a b,
          (G.reward s a b + ∑ s', G.trans s a b s' * W ((s, a, b) :: h) s') +
          (∑ s', G.trans s a b s' * ((m : ℝ) * vMin) -
           ∑ s', G.trans s a b s' * gameTreeTerminal G σ τ W m ((s, a, b) :: h) s') =
          G.reward s a b + ∑ s', G.trans s a b s' *
            ((m : ℝ) * vMin - (gameTreeTerminal G σ τ W m ((s, a, b) :: h) s' -
              W ((s, a, b) :: h) s')) := fun a b ↦ by
        rw [add_assoc]; congr 1
        rw [← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun s' _ ↦ by ring
      rw [hm_eq, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun a _ ↦ ?_
      rw [← mul_sub, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((σ.isMix h s).1 a)
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun b _ ↦ ?_
      rw [← mul_sub, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((τ.isMix h s).1 b)
      rw [hcomb a b]
      refine add_le_add le_rfl (sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (ih ((s, a, b) :: h) s') (G.trans_nonneg s a b s'))
    have hlo_s := hv_lo s
    push_cast; linarith

end Shapley

end OptimizationDynamics.Game.Stochastic.MertensNeymanE2E
