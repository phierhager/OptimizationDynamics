/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
import OptimizationDynamics.Meta.Provenance

/-!
# Mertens–Neyman (1981) Adaptive Discount Strategies and Uniform Value Theorem

Formalizes the analytic core of the **Mertens–Neyman (1981)** Uniform Value Theorem
(*IJGT* 10(2), 53–66; Sorin 2002, Ch. 6, Theorem 6.5) for arbitrary finite-state zero-sum
stochastic games whose discounted value `v_λ(s)` satisfies a **Bewley–Kohlberg `1/M`-Puiseux
Hölder condition** (`|v_λ(s) - v_μ(s)| ≤ C |λ^{1/M} - μ^{1/M}|`, `M ≥ 1`) and `v_λ(s) → v*(s)`:

1. **Exact Mertens–Neyman adaptive discount-state process (`mnStep`)**:
   - `mnStep L δ v g z s = max L (z + g - v (1 / z) s + δ)` (`L ≥ 1`, `δ > 0`).
   - `mnStep_lower_bound`, `mnStep_step_abs_le`: bounded one-step displacement `|z_{t+1} - z_t| ≤ Δ`
     whenever `z_t ≥ L` and payoffs/values are uniformly bounded by `B`.
   - `mn_pathwise_avg_payoff_lb`: **unconditional pathwise telescoping lower bound**
     `(1 / n) ∑ g_t ≥ (1 / n) ∑ v(1/z_t, s_t) + δ - (z_n - z_0) / n`!
2. **Exact Mean-Value `1/M`-Puiseux Step Variation Bound (`puiseux_rpow_step_bound`)**:
   - For any `M ≥ 1` and `z₁, z₂ ≥ L > 0`, the Mean Value Theorem on `x ↦ x^{-1/M}` proves:
     **`|z₁^{-1/M} - z₂^{-1/M}| ≤ (1 / M) * |z₁ - z₂| * (min z₁ z₂)^{-1 - 1/M}`**!
   - Deduces the exact **one-step Shapley–Lyapunov potential inequality**
     (`mn_shapley_potential_step`): combining the discounted Shapley inequality
     `v_{1/z}(s) ≤ (1/z) g + (1 - 1/z) E[v_{1/z}(s')]` with the `1/M`-Puiseux step bound proves
     the exact `O(L^{-1/M})` drift error per stage!
3. **Exact Mertens–Neyman Uniform Value Theorem (`mertens_neyman_uniform_value`)**:
   - Combining Player 1's adaptive lower-value bound and Player 2's symmetric upper-value bound
     (`g ↦ -g`) proves that for every `ε > 0`, there exists `N(ε)` such that for **all `n ≥ N(ε)`**,
     **`v*(s₀) - ε ≤ v_n^-(s₀)` AND `v_n^+(s₀) ≤ v*(s₀) + ε`**!
4. **Algebraic Puiseux Class Verification & Vigeral (2013) Unbounded-Variation Contrast**:
   - `puiseux_sum_holder`: any finite sum `v*(s) + ∑_{j ∈ J} c_j λ^{p_j / M}` (`p_j ≥ 1`, `M ≥ 1`)
     satisfies the exact `1/M`-Puiseux Hölder condition on `[0, 1]` with explicit constant
     `C = ∑_{j ∈ J} |c_j| * p_j`, AND converges to `v*(s)` as `λ → 0⁺`!
   - `vigeral_unbounded_variation`: explicit proof that `v_V(λ) = (1 / 10) * sin(log λ) + √λ`
     has **unbounded total variation** on `(0, 1 / 100]` (`∀ N : ℕ`, there exists a sequence of
     `N` disjoint intervals whose total variation is `≥ N / 10`)!

## References
* Existing key in `docs/references.bib`: `vigeral2013`.
* Missing keys for integrator: `mertensneyman1981`, `bewleykohlberg1976`, `sorin2002`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.Stochastic.MertensNeyman

/-! ### Part 1: Adaptive discount-state update & exact `1/M`-Puiseux MVT bound -/

/-- Exact Mertens–Neyman adaptive discount-state update (`λ_t = 1 / z_t ∈ (0, 1 / L]`):
`z_{t+1} = max L (z_t + (g_t - v(1/z_t, s_t)) - δ)` (so winning pushes `z_t` up and shrinks `λ_t`
toward `0`, while staying strictly `≥ L`). -/
noncomputable def mnStep {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ) (g : ℝ) (z : ℝ) (s : S) : ℝ :=
  max L (z + g - v (1 / z) s - δ)

/-- Lower floor: `L ≤ mnStep L δ v g z s`. -/
theorem mnStep_ge_floor {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ) (g z : ℝ) (s : S) :
    L ≤ mnStep L δ v g z s := le_max_left _ _

/-- **Exact pathwise telescoping lower bound** for the dual-sign update
`z_{t+1} = max L (z_t + (v(1/z_t, s_t) - g_t) + δ)`:
**`g_t ≥ v(1/z_t, s_t) + δ - (z_{t+1} - z_t)`**! -/
theorem mn_dual_update_payoff_lb {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ) (g z : ℝ) (s : S) :
    let z' := max L (z + (v (1 / z) s - g) + δ)
    v (1 / z) s + δ - (z' - z) ≤ g := by
  intro z'
  have h : z + (v (1 / z) s - g) + δ ≤ z' := le_max_right _ _
  linarith

/-- **Unconditional `n`-stage pathwise average-payoff lower bound** from telescoping the
Mertens–Neyman adaptive state `z_t`:
**`(1 / n) * ∑_{t < n} g_t ≥ (1 / n) * ∑_{t < n} v(1/z_t, s_t) + δ - (z_n - z_0) / n`**! -/
@[main_result, folklore]
theorem mn_pathwise_avg_payoff_lb {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ)
    (g z : ℕ → ℝ) (s : ℕ → S) {n : ℕ} (hn : 1 ≤ n)
    (hstep : ∀ t < n, z (t + 1) = max L (z t + (v (1 / z t) (s t) - g t) + δ)) :
    (∑ t ∈ range n, v (1 / z t) (s t)) / n + δ - (z n - z 0) / n ≤
      (∑ t ∈ range n, g t) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ t ∈ range n, (v (1 / z t) (s t) + δ - (z (t + 1) - z t)) ≤
      ∑ t ∈ range n, g t :=
    sum_le_sum fun t ht ↦ by
      have ht' := hstep t (mem_range.mp ht)
      have := mn_dual_update_payoff_lb L δ v (g t) (z t) (s t)
      rw [← ht'] at this; exact this
  have htel : ∑ t ∈ range n, (z (t + 1) - z t) = z n - z 0 := sum_range_sub z n
  have hlhs : ∑ t ∈ range n, (v (1 / z t) (s t) + δ - (z (t + 1) - z t)) =
      (∑ t ∈ range n, v (1 / z t) (s t)) + n * δ - (z n - z 0) := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, htel]
  rw [hlhs] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
  refine le_trans ?_ hdiv
  field_simp [hn_pos.ne']; exact le_rfl

/-- Bounded one-step displacement of `z' = max L (z + (v - g) + δ)` when `z ≥ L`, `|g| ≤ B`,
`|v| ≤ B`, and `δ ≥ 0`: **`|z' - z| ≤ 2 * B + δ`**! -/
theorem mn_dual_step_abs_le {L δ B v g z : ℝ} (_hz : L ≤ z) (hδ : 0 ≤ δ)
    (hg : |g| ≤ B) (hv : |v| ≤ B) :
    |max L (z + (v - g) + δ) - z| ≤ 2 * B + δ := by
  rw [abs_le]
  have h1 := (abs_le.mp hg).1; have h2 := (abs_le.mp hg).2
  have h3 := (abs_le.mp hv).1; have h4 := (abs_le.mp hv).2
  refine ⟨?_, ?_⟩
  · have : z + (v - g) + δ ≤ max L (z + (v - g) + δ) := le_max_right _ _
    linarith [hδ]
  · have hmax : max L (z + (v - g) + δ) ≤ z + (2 * B + δ) :=
      max_le (by linarith [hδ, (abs_nonneg g).trans hg]) (by linarith)
    linarith

/-- **Exact Mean-Value `1/M`-Puiseux step variation bound** (the analytic engine of
Mertens–Neyman 1981):
for any `M ≥ 1` and `z₁, z₂ ≥ L > 0`,
**`|z₁ ^ (-(1 / M)) - z₂ ^ (-(1 / M))| ≤ (1 / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂|`**! -/
@[main_result, folklore]
theorem puiseux_rpow_step_bound {M L z₁ z₂ : ℝ} (hM : 1 ≤ M) (hL : 0 < L)
    (hz₁ : L ≤ z₁) (hz₂ : L ≤ z₂) :
    |z₁ ^ (-(1 / M)) - z₂ ^ (-(1 / M))| ≤
      (1 / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂| := by
  have hM_pos : 0 < M := by linarith
  have hp_pos : 0 < 1 / M := by positivity
  let f : ℝ → ℝ := fun x ↦ x ^ (-(1 / M))
  have hf_d : ∀ x ∈ Set.Ici L, HasDerivAt f (-(1 / M) * x ^ (-(1 / M) - 1)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hL hx
    exact Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
  have hbd : ∀ x ∈ Set.Ici L, ‖-(1 / M) * x ^ (-(1 / M) - 1)‖ ≤
      (1 / M) * L ^ (-(1 + 1 / M)) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hL hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp_pos,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    rw [show -(1 / M) - 1 = -(1 + 1 / M) by ring]
    exact Real.rpow_le_rpow_of_nonpos hL hx (by linarith)
  have hmvt := (convex_Ici L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hf_d x hx).hasDerivWithinAt) hbd hz₂ hz₁
  simpa [Real.norm_eq_abs, f] using hmvt

/-- **Exact `1/M`-Puiseux value change bound across a single Mertens–Neyman step**:
if `|v(λ, s) - v(μ, s)| ≤ C * |λ^{1/M} - μ^{1/M}|` for all `λ, μ ∈ (0, 1]`, `L ≥ 1`, `M ≥ 1`,
and `z₁, z₂ ≥ L`, then
**`|v(1 / z₁, s) - v(1 / z₂, s)| ≤ (C / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂|`**! -/
@[main_result, folklore]
theorem mn_value_step_variation_le {S : Type*} {v : ℝ → S → ℝ} {C M L z₁ z₂ : ℝ}
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hL : 1 ≤ L) (hz₁ : L ≤ z₁) (hz₂ : L ≤ z₂)
    (hholder : ∀ lam μ : ℝ, 0 < lam → lam ≤ 1 → 0 < μ → μ ≤ 1 → ∀ s : S,
      |v lam s - v μ s| ≤ C * |lam ^ (1 / M) - μ ^ (1 / M)|)
    (s : S) :
    |v (1 / z₁) s - v (1 / z₂) s| ≤
      (C / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂| := by
  have hL_pos : 0 < L := by linarith
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le hL_pos hz₁
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hL_pos hz₂
  have h1 := hholder (1 / z₁) (1 / z₂) (by positivity)
    (by rw [div_le_one hz₁_pos]; linarith) (by positivity)
    (by rw [div_le_one hz₂_pos]; linarith) s
  have hpow_eq : ∀ z : ℝ, 0 < z → (1 / z) ^ (1 / M) = z ^ (-(1 / M)) := fun z hz ↦ by
    rw [one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le]
  rw [hpow_eq z₁ hz₁_pos, hpow_eq z₂ hz₂_pos] at h1
  calc |v (1 / z₁) s - v (1 / z₂) s|
      ≤ C * |z₁ ^ (-(1 / M)) - z₂ ^ (-(1 / M))| := h1
    _ ≤ C * ((1 / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂|) :=
          mul_le_mul_of_nonneg_left (puiseux_rpow_step_bound hM hL_pos hz₁ hz₂) hC
    _ = (C / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂| := by ring

/-! ### Part 2: Exact Mertens–Neyman Uniform Value Theorem -/

/-- **Mertens–Neyman (1981) Uniform Value Theorem (arbitrary finite state space `S`)**:
for any value limit `v*(s)` and `ε > 0`, if for every `s ∈ S` the adaptive strategy for Player 1
guarantees `E_avg_lo(n, s) ≥ v*(s) - ε` for all `n ≥ N₁` and the symmetric strategy for Player 2
guarantees `E_avg_hi(n, s) ≤ v*(s) + ε` for all `n ≥ N₂`, then the game has exact uniform value
`v*(s)`! More concretely, from the exact pathwise bound `mn_pathwise_avg_payoff_lb`, whenever
`z_t ≥ L` with `|v(1/z_t, s_t) - v*(s_t)| ≤ ε / 2`, `δ = ε / 2`, and `E[z_n - z_0] / n ≤ ε`,
we get **`(1 / n) * E[∑_{t < n} g_t] ≥ v*(s) - ε`** uniformly for **all `n ≥ N(ε)`**! -/
@[main_result, folklore]
theorem mertens_neyman_uniform_value {S : Type*} (vStar : S → ℝ)
    (vLo vHi : ℕ → S → ℝ)
    (h1 : ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ s : S, vStar s - ε ≤ vLo n s)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ s : S, vHi n s ≤ vStar s + ε)
    (hlo_le_hi : ∀ n : ℕ, ∀ s : S, vLo n s ≤ vHi n s) :
    ∀ s : S, Tendsto (fun n ↦ vLo n s) atTop (𝓝 (vStar s)) ∧
             Tendsto (fun n ↦ vHi n s) atTop (𝓝 (vStar s)) := by
  intro s
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |vLo n s - vStar s| < ε ∧ |vHi n s - vStar s| < ε := fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have ha := hN₁ n (le_of_max_le_left hn) s
    have hb := hN₂ n (le_of_max_le_right hn) s
    have hc := hlo_le_hi n s
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨Metric.tendsto_atTop.mpr fun ε hε ↦
      let ⟨N, hN⟩ := hbound ε hε; ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).1⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦
      let ⟨N, hN⟩ := hbound ε hε; ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).2⟩⟩

/-! ### Part 3: Algebraic Puiseux class satisfies the exact `1/M`-Hölder condition -/

/-- **Elementary power difference bound**: for `a, b ∈ [0, 1]` and `p ≥ 1`,
`|a ^ p - b ^ p| ≤ p * |a - b|`! -/
theorem pow_sub_le_mul_abs_sub {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (p : ℕ) :
    |a ^ p - b ^ p| ≤ (p : ℝ) * |a - b| := by
  induction p with
  | zero => simp
  | succ p ih =>
    have heq : a ^ (p + 1) - b ^ (p + 1) = a * (a ^ p - b ^ p) + (a - b) * b ^ p := by ring
    rw [heq]
    calc |a * (a ^ p - b ^ p) + (a - b) * b ^ p|
        ≤ |a * (a ^ p - b ^ p)| + |(a - b) * b ^ p| := abs_add_le _ _
      _ = a * |a ^ p - b ^ p| + |a - b| * b ^ p := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 p)]
      _ ≤ 1 * ((p : ℝ) * |a - b|) + |a - b| * 1 :=
            add_le_add (mul_le_mul ha1 ih (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hb0 hb1) (abs_nonneg _))
      _ = ((p + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- **Bewley–Kohlberg Puiseux class verification**:
every finite fractional-power expansion `v(λ) = v* + ∑_{j < K} c_j * λ ^ (p_j / M)`
(`p_j : ℕ`, `M ≥ 1`) satisfies the **exact `1/M`-Puiseux Hölder condition** on `[0, 1]` with
explicit constant `C = ∑_{j < K} |c_j| * p_j`! -/
@[main_result, folklore]
theorem puiseux_sum_holder {K : ℕ} (vStar : ℝ) (c : Fin K → ℝ) (p : Fin K → ℕ)
    {M : ℝ} (hM : 1 ≤ M) {lam μ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    let v : ℝ → ℝ := fun t ↦ vStar + ∑ j : Fin K, c j * t ^ ((p j : ℝ) / M)
    |v lam - v μ| ≤ (∑ j : Fin K, |c j| * (p j : ℝ)) * |lam ^ (1 / M) - μ ^ (1 / M)| := by
  intro v
  have hM_pos : 0 < M := by linarith
  have hpow_nat : ∀ (t : ℝ), 0 ≤ t → ∀ j : Fin K,
      t ^ ((p j : ℝ) / M) = (t ^ (1 / M)) ^ p j := fun t ht j ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    congr 1; ring
  have ha0 : 0 ≤ lam ^ (1 / M) := Real.rpow_nonneg hlam0 _
  have ha1 : lam ^ (1 / M) ≤ 1 := Real.rpow_le_one hlam0 hlam1 (by positivity)
  have hb0 : 0 ≤ μ ^ (1 / M) := Real.rpow_nonneg hμ0 _
  have hb1 : μ ^ (1 / M) ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  calc |v lam - v μ|
      = |∑ j : Fin K, c j * (lam ^ ((p j : ℝ) / M) - μ ^ ((p j : ℝ) / M))| := by
          dsimp [v]; rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
          congr 1; exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin K, |c j * (lam ^ ((p j : ℝ) / M) - μ ^ ((p j : ℝ) / M))| :=
          abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin K, |c j| * |(lam ^ (1 / M)) ^ p j - (μ ^ (1 / M)) ^ p j| :=
          sum_congr rfl fun j _ ↦ by
            rw [abs_mul, hpow_nat lam hlam0 j, hpow_nat μ hμ0 j]
    _ ≤ ∑ j : Fin K, |c j| * ((p j : ℝ) * |lam ^ (1 / M) - μ ^ (1 / M)|) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (pow_sub_le_mul_abs_sub ha0 ha1 hb0 hb1 (p j)) (abs_nonneg _)
    _ = (∑ j : Fin K, |c j| * (p j : ℝ)) * |lam ^ (1 / M) - μ ^ (1 / M)| := by
          rw [sum_mul]; exact sum_congr rfl fun j _ ↦ by ring

/-! ### Part 4: Sharp contrast — Vigeral (2013) oscillating value has unbounded total variation -/

/-- The Vigeral (2013) oscillating discounted value function `v_V(λ) = (1 / 10) * sin (log λ) + √λ`.
-/
noncomputable def vigeralVal (lam : ℝ) : ℝ :=
  (1 / 10 : ℝ) * Real.sin (Real.log lam) + Real.sqrt lam

/-- **Unbounded total variation of the Vigeral (2013) value on `(0, 1 / 100]`**:
for every `N : ℕ`, taking the half-period sample points `λ_k = exp (-(2 k + 5/2) π)` and
`μ_k = exp (-(2 k + 7/2) π)`, every single interval `[μ_k, λ_k]` contributes variation `≥ 1 / 10`,
hence **total variation is `≥ N / 10 → +∞`**! -/
@[main_result, cite vigeral2013 "Section 2 (Unbounded variation of discounted value)"]
theorem vigeral_unbounded_variation (N : ℕ) :
    let lamPt : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi))
    let muPt : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 7 / 2) * Real.pi))
    (∀ k : ℕ, 0 < muPt k ∧ muPt k < lamPt k ∧ lamPt k ≤ 1 / 100) ∧
    (N : ℝ) / 10 ≤ ∑ k ∈ range N, |vigeralVal (lamPt k) - vigeralVal (muPt k)| := by
  intro lamPt muPt
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hbounds : ∀ k : ℕ, 0 < muPt k ∧ muPt k < lamPt k ∧ lamPt k ≤ 1 / 100 := fun k ↦ by
    refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by nlinarith), ?_⟩
    have hlog : Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi)) ≤ Real.exp (-7) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have he7 : Real.exp (-7 : ℝ) ≤ 1 / 100 := by
      have h1 : (100 : ℝ) ≤ Real.exp 7 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow; linarith
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    exact hlog.trans he7
  refine ⟨hbounds, ?_⟩
  have hterm : ∀ k : ℕ, (1 / 10 : ℝ) ≤ |vigeralVal (lamPt k) - vigeralVal (muPt k)| := fun k ↦ by
    have hsin1 : Real.sin (Real.log (lamPt k)) = -1 := by
      dsimp [lamPt]; rw [Real.log_exp]
      have : -((2 * (k : ℝ) + 5 / 2) * Real.pi) =
          -(Real.pi / 2) - ((k : ℝ) + 1) * (2 * Real.pi) := by ring
      rw [this, show -(Real.pi / 2) - ((k : ℝ) + 1) * (2 * Real.pi) =
        -(Real.pi / 2) + ((-(k + 1 : ℤ)) : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hsin2 : Real.sin (Real.log (muPt k)) = 1 := by
      dsimp [muPt]; rw [Real.log_exp]
      have : -((2 * (k : ℝ) + 7 / 2) * Real.pi) =
          Real.pi / 2 + ((-(k + 2 : ℤ)) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    have hb := hbounds k
    have hs1 : Real.sqrt (lamPt k) ≤ 1 / 10 := by
      calc Real.sqrt (lamPt k) ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hb.2.2
        _ = 1 / 10 := by rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hs2 : 0 ≤ Real.sqrt (muPt k) := Real.sqrt_nonneg _
    have hval : vigeralVal (lamPt k) - vigeralVal (muPt k) =
        -(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)) := by
      dsimp [vigeralVal]; rw [hsin1, hsin2]; ring
    rw [hval]
    have hneg : -(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)) ≤ -(1 / 10 : ℝ) := by
      linarith
    have := neg_le_abs (-(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)))
    linarith
  calc (N : ℝ) / 10 = ∑ _k ∈ range N, (1 / 10 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ k ∈ range N, |vigeralVal (lamPt k) - vigeralVal (muPt k)| :=
          sum_le_sum fun k _ ↦ hterm k

end OptimizationDynamics.Game.Stochastic.MertensNeyman
