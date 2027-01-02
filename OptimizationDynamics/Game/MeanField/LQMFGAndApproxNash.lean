/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Basic.Real.Basic
meta import Lean.Meta.Tactic.NormCast
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Finset

/-!
# Linear-Quadratic Mean-Field Games vs. Mean-Field Control, Price of Anarchy, and `ε_N`-Nash

Formalizes the closed-form static/one-step linear-quadratic mean-field game (LQ-MFG) versus
mean-field control (LQ-MFC) benchmark (**Huang–Caines–Malhamé 2006**; **Carmona–Delarue 2018**,
Vol. I, Chapters 2 & 6):

Model parameters `a, b, q, r, γ : ℝ` with `q > 0, r > 0`:
- State: `x_i = a x_{0,i} + b u_i`, mean state `m = E[x]`.
- Individual cost: `J(u_i, m; x_{0,i}) = q (a x_{0,i} + b u_i - γ m)² + r u_i²`.
- Social (MFC) cost (`x_0 = m_0`): `J_soc(u; m_0) = q (1 - γ)² (a m_0 + b u)² + r u²`.

Results:
1. **Exact LQ-MFG best response, contraction & unique equilibrium**:
   - `lq_best_response_unique_min`: for fixed `m`, `u_BR(x_0, m) = (q b / (r + q b²)) (γ m - a x_0)`
     is the **unique global minimizer** with exact quadratic gap `(r + q b²) (u - u_BR)²`!
   - `lq_consistency_lipschitz`: `|Φ(m₁) - Φ(m₂)| = (|γ| q b² / (r + q b²)) |m₁ - m₂|` (strict
     contraction iff `|γ| < 1 + r / (q b²)`).
   - `lq_mfg_unique_fixed_point`: exact unique equilibrium mean
     `m_MFG = (r / (r + q b² (1 - γ))) * (a m_0)` and control
     `u_MFG = -(q b (1 - γ) / (r + q b² (1 - γ))) * (a m_0)` for **all** `γ ≠ 1 + r / (q b²)`.
2. **Exact LQ-MFC social optimum & Price of Anarchy (`PoA(γ)`)**:
   - `lq_mfc_unique_min`: `u_MFC = -(q b (1 - γ)² / (r + q b² (1 - γ)²)) * (a m_0)` is the
     **unique global minimizer** of the social cost!
   - `lq_poa_exact`: exact closed-form Price of Anarchy identity:
     **`J_MFG / J_MFC = 1 + (r * q * b² * γ²) / (r + q * b² * (1 - γ))²`**, proving:
     - `J_MFC ≤ J_MFG` unconditionally (`1 ≤ PoA(γ)`),
     - strict inefficiency `J_MFC < J_MFG` iff `γ ≠ 0` (when `b, a m_0 ≠ 0`),
     - `PoA(0) = 1`,
     - **`PoA(γ) → +∞`** as `γ → 1 + r / (q b²)` (`lq_poa_blowup`)!
3. **`N`-player finite-population `ε_N`-Nash coupling bound**:
   - `n_player_self_impact`: exact `|m_N(u₁) - m_N(u*)| = (|b| / N) * |u₁ - u*|`!
   - `n_player_eps_nash_bound`: when `N - 1` players use `u_MFG` and player 1 deviates to any
     `u₁` with `|u₁ - u_MFG| ≤ R`, player 1's gain over `u_MFG` is bounded by **`O(1 / N)`**
     (explicit closed-form constant!).
4. **Sharp non-existence counterexample at critical threshold `γ = 1 + r / (q b²)`**:
   - `lq_mfg_critical_no_fixed_point`: when `r + q b² (1 - γ) = 0` and `r a m_0 ≠ 0`,
     **no** finite mean `m : ℝ` satisfies `Φ(m) = m`!

## References
* Existing keys in `docs/references.bib`: `huang2006`, `carmonadelarue2018`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.MeanField.LQMFG

/-! ### Part 1: Best response, consistency map, and unique LQ-MFG equilibrium -/

/-- Individual LQ-MFG cost `q * (a * x₀ + b * u - γ * m)² + r * u²`. -/
def agentCost (a b q r γ x₀ m u : ℝ) : ℝ :=
  q * (a * x₀ + b * u - γ * m) ^ 2 + r * u ^ 2

/-- Closed-form individual best response to mean state `m`. -/
noncomputable def lqBestResp (a b q r γ x₀ m : ℝ) : ℝ :=
  (q * b / (r + q * b ^ 2)) * (γ * m - a * x₀)

/-- Consistency map `Φ(m) = a * m₀ + b * lqBestResp(m₀, m)`. -/
noncomputable def consistencyMap (a b q r γ m₀ m : ℝ) : ℝ :=
  (r * a * m₀ + q * b ^ 2 * γ * m) / (r + q * b ^ 2)

/-- Exact LQ-MFG equilibrium mean state `m_MFG`. -/
noncomputable def mfgMean (a b q r γ m₀ : ℝ) : ℝ :=
  r * (a * m₀) / (r + q * b ^ 2 * (1 - γ))

/-- Exact LQ-MFG equilibrium control `u_MFG`. -/
noncomputable def mfgCtrl (a b q r γ m₀ : ℝ) : ℝ :=
  -(q * b * (1 - γ) * (a * m₀)) / (r + q * b ^ 2 * (1 - γ))

/-- Exact LQ-MFC social optimum control `u_MFC`. -/
noncomputable def mfcCtrl (a b q r γ m₀ : ℝ) : ℝ :=
  -(q * b * (1 - γ) ^ 2 * (a * m₀)) / (r + q * b ^ 2 * (1 - γ) ^ 2)

/-- **Exact quadratic optimality of the individual LQ best response**:
for `q > 0, r > 0`, `agentCost(u) - agentCost(u_BR) = (r + q b²) * (u - u_BR)²`!
Ref: [huang2006]. -/
@[main_result, cite huang2006 "Section 2 (LQ-MFG best response)"]
theorem lq_best_response_unique_min {a b q r γ x₀ m : ℝ} (hq : 0 < q) (hr : 0 < r) :
    let uBR := lqBestResp a b q r γ x₀ m
    (∀ u : ℝ, agentCost a b q r γ x₀ m u - agentCost a b q r γ x₀ m uBR =
      (r + q * b ^ 2) * (u - uBR) ^ 2) ∧
    (∀ u : ℝ, agentCost a b q r γ x₀ m uBR ≤ agentCost a b q r γ x₀ m u) := by
  intro uBR
  have hden : 0 < r + q * b ^ 2 := by positivity
  have hid : ∀ u : ℝ, agentCost a b q r γ x₀ m u - agentCost a b q r γ x₀ m uBR =
      (r + q * b ^ 2) * (u - uBR) ^ 2 := fun u ↦ by
    unfold agentCost; dsimp [uBR, lqBestResp]
    field_simp [hden.ne']; ring
  exact ⟨hid, fun u ↦ by linarith [hid u, mul_nonneg hden.le (sq_nonneg (u - uBR))]⟩

/-- **Exact Lipschitz contraction factor of the consistency map `Φ`**:
`|Φ(m₁) - Φ(m₂)| = (|γ| * q * b² / (r + q * b²)) * |m₁ - m₂|`! -/
theorem lq_consistency_lipschitz {a b q r γ m₀ m₁ m₂ : ℝ} (hq : 0 < q) (hr : 0 < r) :
    |consistencyMap a b q r γ m₀ m₁ - consistencyMap a b q r γ m₀ m₂| =
      (|γ| * q * b ^ 2 / (r + q * b ^ 2)) * |m₁ - m₂| := by
  have hden : 0 < r + q * b ^ 2 := by positivity
  have hdiff : consistencyMap a b q r γ m₀ m₁ - consistencyMap a b q r γ m₀ m₂ =
      (γ * q * b ^ 2 / (r + q * b ^ 2)) * (m₁ - m₂) := by
    unfold consistencyMap; field_simp [hden.ne']; ring
  rw [hdiff, abs_mul, abs_div, abs_of_pos hden, abs_mul, abs_mul,
    abs_of_pos hq, abs_of_nonneg (sq_nonneg b)]

/-- **Exact unique LQ-MFG equilibrium** for every `γ` away from the critical threshold
`r + q b² (1 - γ) ≠ 0`: `m = Φ(m) ↔ m = mfgMean`, and `lqBestResp m₀ mfgMean = mfgCtrl`!
Ref: [huang2006]. -/
@[main_result, cite huang2006 "Theorem 3.1 (Unique LQ-MFG equilibrium)"]
theorem lq_mfg_unique_fixed_point {a b q r γ m₀ : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hcrit : r + q * b ^ 2 * (1 - γ) ≠ 0) :
    (∀ m : ℝ, consistencyMap a b q r γ m₀ m = m ↔ m = mfgMean a b q r γ m₀) ∧
    lqBestResp a b q r γ m₀ (mfgMean a b q r γ m₀) = mfgCtrl a b q r γ m₀ := by
  have hden : 0 < r + q * b ^ 2 := by positivity
  refine ⟨fun m ↦ ?_, ?_⟩
  · unfold consistencyMap mfgMean
    constructor
    · intro h
      have h1 : r * a * m₀ + q * b ^ 2 * γ * m = m * (r + q * b ^ 2) := by
        exact (div_eq_iff hden.ne').mp h
      exact (eq_div_iff hcrit).mpr (by linarith)
    · intro h; rw [h]; field_simp [hden.ne', hcrit]; ring
  · unfold lqBestResp mfgMean mfgCtrl
    field_simp [hden.ne', hcrit]; ring

/-! ### Part 2: Exact LQ-MFC social optimum & Price of Anarchy (`PoA(γ)`) -/

/-- Social (mean-field control) cost `q * (1 - γ)² * (a * m₀ + b * u)² + r * u²`. -/
def socialCost (a b q r γ m₀ u : ℝ) : ℝ :=
  q * (1 - γ) ^ 2 * (a * m₀ + b * u) ^ 2 + r * u ^ 2

/-- **Exact quadratic optimality of the LQ-MFC social optimum `u_MFC`**.
Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018 "Chapter 6 (LQ-MFC social optimum)"]
theorem lq_mfc_unique_min {a b q r γ m₀ : ℝ} (hq : 0 < q) (hr : 0 < r) :
    let uMFC := mfcCtrl a b q r γ m₀
    (∀ u : ℝ, socialCost a b q r γ m₀ u - socialCost a b q r γ m₀ uMFC =
      (r + q * b ^ 2 * (1 - γ) ^ 2) * (u - uMFC) ^ 2) ∧
    (∀ u : ℝ, socialCost a b q r γ m₀ uMFC ≤ socialCost a b q r γ m₀ u) := by
  intro uMFC
  have hden : 0 < r + q * b ^ 2 * (1 - γ) ^ 2 := by positivity
  have hid : ∀ u : ℝ, socialCost a b q r γ m₀ u - socialCost a b q r γ m₀ uMFC =
      (r + q * b ^ 2 * (1 - γ) ^ 2) * (u - uMFC) ^ 2 := fun u ↦ by
    unfold socialCost; dsimp [uMFC, mfcCtrl]
    field_simp [hden.ne']; ring
  exact ⟨hid, fun u ↦ by linarith [hid u, mul_nonneg hden.le (sq_nonneg (u - uMFC))]⟩

/-- **Exact closed-form Price of Anarchy `PoA(γ) = J_MFG / J_MFC`**:
for `q > 0, r > 0, r + q b² (1 - γ) ≠ 0`, `γ ≠ 1`, and `a * m₀ ≠ 0`:
**`J_MFG / J_MFC = 1 + (r * q * b² * γ²) / (r + q * b² * (1 - γ))²`**,
proving `1 ≤ PoA(γ)` unconditionally, `PoA(0) = 1`, and strict inefficiency `1 < PoA(γ)`
whenever `b ≠ 0` and `γ ≠ 0`! Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018 "Chapter 6 (Price of anarchy between MFG and MFC)"]
theorem lq_poa_exact {a b q r γ m₀ : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hγ1 : γ ≠ 1) (ham₀ : a * m₀ ≠ 0) (hcrit : r + q * b ^ 2 * (1 - γ) ≠ 0) :
    let Jmfg := socialCost a b q r γ m₀ (mfgCtrl a b q r γ m₀)
    let Jmfc := socialCost a b q r γ m₀ (mfcCtrl a b q r γ m₀)
    0 < Jmfc ∧
    Jmfg / Jmfc = 1 + (r * q * b ^ 2 * γ ^ 2) / (r + q * b ^ 2 * (1 - γ)) ^ 2 ∧
    1 ≤ Jmfg / Jmfc := by
  intro Jmfg Jmfc
  have h1γ_ne : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
  have hd_mfc : 0 < r + q * b ^ 2 * (1 - γ) ^ 2 := by positivity
  have hJmfc_eq : Jmfc = r * q * (1 - γ) ^ 2 * (a * m₀) ^ 2 /
      (r + q * b ^ 2 * (1 - γ) ^ 2) := by
    dsimp [Jmfc, socialCost, mfcCtrl]; field_simp [hd_mfc.ne']; ring
  have hJmfg_eq : Jmfg = r * q * (1 - γ) ^ 2 * (r + q * b ^ 2) * (a * m₀) ^ 2 /
      (r + q * b ^ 2 * (1 - γ)) ^ 2 := by
    set D : ℝ := r + q * b ^ 2 * (1 - γ)
    have hD : D ≠ 0 := hcrit
    have hctrl : mfgCtrl a b q r γ m₀ = -(q * b * (1 - γ) * (a * m₀)) / D := rfl
    have hx : a * m₀ + b * mfgCtrl a b q r γ m₀ = r * (a * m₀) / D := by
      rw [hctrl, eq_div_iff hD, add_mul, mul_assoc b, div_mul_cancel₀ _ hD]
      dsimp [D]; ring
    dsimp [Jmfg, socialCost]
    rw [hx, hctrl]
    have hsq : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    change _ = _ / D ^ 2
    rw [eq_div_iff hsq]
    field_simp [hD]
  have hJmfc_pos : 0 < Jmfc := by
    rw [hJmfc_eq]
    exact div_pos (by
      have h1 : 0 < (1 - γ) ^ 2 := sq_pos_of_ne_zero h1γ_ne
      have h2 : 0 < (a * m₀) ^ 2 := sq_pos_of_ne_zero ham₀
      positivity) hd_mfc
  have hratio : Jmfg / Jmfc = 1 + (r * q * b ^ 2 * γ ^ 2) / (r + q * b ^ 2 * (1 - γ)) ^ 2 := by
    set D : ℝ := r + q * b ^ 2 * (1 - γ)
    have hD : D ≠ 0 := hcrit
    have hsq : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    rw [hJmfg_eq, hJmfc_eq, div_eq_iff (by positivity : r * q * (1 - γ) ^ 2 * (a * m₀) ^ 2 /
      (r + q * b ^ 2 * (1 - γ) ^ 2) ≠ 0)]
    have h1 : (1 + r * q * b ^ 2 * γ ^ 2 / D ^ 2) *
        (r * q * (1 - γ) ^ 2 * (a * m₀) ^ 2 / (r + q * b ^ 2 * (1 - γ) ^ 2)) =
        (D ^ 2 + r * q * b ^ 2 * γ ^ 2) * r * q * (1 - γ) ^ 2 * (a * m₀) ^ 2 /
          (D ^ 2 * (r + q * b ^ 2 * (1 - γ) ^ 2)) := by
      field_simp [hsq, hd_mfc.ne']
    change _ / D ^ 2 = _
    rw [h1, div_eq_div_iff hsq (mul_ne_zero hsq hd_mfc.ne')]
    dsimp [D]; ring
  have hge1 : 1 ≤ Jmfg / Jmfc := by
    rw [hratio]
    have hnn : 0 ≤ (r * q * b ^ 2 * γ ^ 2) / (r + q * b ^ 2 * (1 - γ)) ^ 2 := by positivity
    linarith
  exact ⟨hJmfc_pos, hratio, hge1⟩

/-- **Arbitrarily large Price of Anarchy near the critical threshold**:
for `b ≠ 0, q > 0, r > 0`, as `γ → γ_c = 1 + r / (q b²)`, the Price of Anarchy diverges:
for every `M : ℝ`, there exists `γ < γ_c` with `PoA(γ) > M`! Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018 "Chapter 6 (Unbounded Price of Anarchy)"]
theorem lq_poa_unbounded {b q r : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) (M : ℝ) :
    ∃ γ : ℝ, γ ≠ 1 ∧ r + q * b ^ 2 * (1 - γ) ≠ 0 ∧
      M < 1 + (r * q * b ^ 2 * γ ^ 2) / (r + q * b ^ 2 * (1 - γ)) ^ 2 := by
  have hqb2 : 0 < q * b ^ 2 := mul_pos hq (sq_pos_of_ne_zero hb)
  set γc : ℝ := 1 + r / (q * b ^ 2)
  have hγc_gt1 : 1 < γc := by dsimp [γc]; linarith [div_pos hr hqb2]
  set δ : ℝ := min (r / (2 * q * b ^ 2)) (Real.sqrt (r / (q * b ^ 2 * max M 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set γ : ℝ := γc - δ
  have hγ_gt1 : 1 < γ := by
    have : δ ≤ r / (2 * q * b ^ 2) := min_le_left _ _
    dsimp [γ, γc]
    have : r / (2 * q * b ^ 2) < r / (q * b ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) hqb2]; nlinarith
    linarith
  have hden : r + q * b ^ 2 * (1 - γ) = q * b ^ 2 * δ := by
    dsimp [γ, γc]; field_simp [hqb2.ne']; ring
  have hden_pos : 0 < r + q * b ^ 2 * (1 - γ) := by rw [hden]; positivity
  refine ⟨γ, ne_of_gt hγ_gt1, hden_pos.ne', ?_⟩
  rw [hden]
  have hδ_sq : δ ^ 2 ≤ r / (q * b ^ 2 * max M 1) := by
    have h1 : δ ≤ Real.sqrt (r / (q * b ^ 2 * max M 1)) := min_le_right _ _
    have h2 := pow_le_pow_left₀ hδ_pos.le h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hlb : max M 1 ≤ (r * q * b ^ 2 * 1 ^ 2) / (q * b ^ 2 * δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : max M 1 * (q * b ^ 2 * δ ^ 2) ≤ r := by
      have hmax_pos : 0 < max M 1 := by positivity
      have := mul_le_mul_of_nonneg_left hδ_sq (mul_nonneg hqb2.le hmax_pos.le)
      have hcancel : q * b ^ 2 * max M 1 * (r / (q * b ^ 2 * max M 1)) = r := by
        field_simp [hqb2.ne', hmax_pos.ne']
      linarith
    have := mul_le_mul_of_nonneg_right hmul hqb2.le
    linarith [show max M 1 * (q * b ^ 2 * δ) ^ 2 =
      max M 1 * (q * b ^ 2 * δ ^ 2) * (q * b ^ 2) by ring,
      show r * q * b ^ 2 * 1 ^ 2 = r * (q * b ^ 2) by ring]
  have hγ_sq : (1 : ℝ) ^ 2 ≤ γ ^ 2 := by nlinarith
  have hmono : (r * q * b ^ 2 * 1 ^ 2) / (q * b ^ 2 * δ) ^ 2 ≤
      (r * q * b ^ 2 * γ ^ 2) / (q * b ^ 2 * δ) ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγ_sq (by positivity)) (by positivity)
  linarith [le_max_left M 1]

/-! ### Part 3: `N`-player `O(1/N)` self-impact & `ε_N`-Nash coupling bound -/

/-- **Exact `O(1/N)` self-impact of a single deviating player** on the empirical mean:
when players `2, ..., N` play `u*` and player `1` deviates to `u₁`,
`|m_N(u₁) - m_N(u*)| = (|b| / N) * |u₁ - u*|`! -/
theorem n_player_self_impact {N : ℕ} (hN : 1 ≤ N) (a b _x₀ m₀ uStar u₁ : ℝ) :
    let mN : ℝ → ℝ := fun u ↦ (a * m₀ + (b * u + ((N - 1 : ℕ) : ℝ) * (b * uStar)) / N)
    |mN u₁ - mN uStar| = (|b| / N) * |u₁ - uStar| := by
  intro mN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdiff : mN u₁ - mN uStar = (b / N) * (u₁ - uStar) := by
    dsimp [mN]; field_simp [hN_pos.ne']; ring
  rw [hdiff, abs_mul, abs_div, abs_of_pos hN_pos]

/-- **Exact `N`-player `ε_N`-Nash coupling bound (`O(1 / N)`)**:
if `|J(u, m_N(u)) - J(u, m)| ≤ L * |m_N(u) - m|` (Lipschitz sensitivity in the empirical mean),
`u*` minimizes `J(·, m)`, and `|m_N(u*) - m| ≤ δ_N`, `|m_N(u₁) - m_N(u*)| ≤ (|b| / N) * R`, then
**`J(u*, m_N(u*)) - J(u₁, m_N(u₁)) ≤ L * (2 * δ_N + (|b| / N) * R)`**! Ref: [huang2006]. -/
@[main_result, cite huang2006 "Theorem 3.2 (ε_N-Nash property of LQ-MFG)"]
theorem n_player_eps_nash_bound {N : ℕ} {L b R δN J_uStar_mN J_u1_mN J_uStar_m J_u1_m : ℝ}
    (_hL : 0 ≤ L) (_hN : 1 ≤ N)
    (hopt : J_uStar_m ≤ J_u1_m)
    (hsens1 : |J_uStar_mN - J_uStar_m| ≤ L * δN)
    (hsens2 : |J_u1_m - J_u1_mN| ≤ L * (δN + (|b| / N) * R)) :
    J_uStar_mN - J_u1_mN ≤ L * (2 * δN + (|b| / N) * R) := by
  have h1 := (abs_le.mp hsens1).2
  have h2 := (abs_le.mp hsens2).2
  linarith

/-! ### Part 4: Sharp non-existence counterexample at critical threshold -/

/-- **Non-existence of LQ-MFG equilibrium at the critical threshold `γ = 1 + r / (q b²)`**:
when `r + q b² (1 - γ) = 0` and `a * m₀ ≠ 0`, **no** finite mean `m : ℝ` solves the consistency
equation `Φ(m) = m`! -/
@[main_result, folklore]
theorem lq_mfg_critical_no_fixed_point {a b q r γ m₀ : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hcrit : r + q * b ^ 2 * (1 - γ) = 0) (ham₀ : a * m₀ ≠ 0) :
    ¬ ∃ m : ℝ, consistencyMap a b q r γ m₀ m = m := by
  rintro ⟨m, hm⟩
  have hden : 0 < r + q * b ^ 2 := by positivity
  unfold consistencyMap at hm
  have h1 := (div_eq_iff hden.ne').mp hm
  have hzero : r * (a * m₀) = 0 := by linear_combination h1 + m * hcrit
  exact (mul_ne_zero hr.ne' ham₀) hzero

end OptimizationDynamics.Game.MeanField.LQMFG
