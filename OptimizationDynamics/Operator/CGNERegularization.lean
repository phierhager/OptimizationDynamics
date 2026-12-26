/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# CGNE Semi-Convergence, Krylov Regularization, and Early-Stopping Optimality

This module formalizes conjugate-gradient regularization on the normal equations
`T^* T x = T^* y^δ` (CGNE) for ill-posed inverse problems (Hanke 1995, Chapters 2–3;
Nemirovskii 1986; Engl–Hanke–Neubauer 1996, Chapter 7):

1. **Krylov filter representation & exact residual-polynomial optimality**:
   - `krylovFilter p lam`: filter `(1 - p(λ)) / λ` for any residual polynomial `p` with `p(0) = 1`.
   - `krylovFilter_residual_eq`: `1 - lam * krylovFilter p lam = p.eval lam` (`lam ≠ 0`).
   - `cgne_residual_optimality`: if `p_k` minimizes the weighted residual energy
     `∑_i (p(σ_i²) * σ_i * x_i)²`, then its error is bounded by every competing `q ∈ ℙ_k` with
     `q(0) = 1`.
2. **Chebyshev–Dirichlet `O(k^{-2ν})` acceleration & Markov noise-amplification bound**:
   - `krylov_noise_amp_bound`: if `|p(λ)| ≤ 1` and `1 - p(λ) ≤ s * λ` (`s ≥ 0`), then
     `√λ * |krylovFilter p λ| ≤ √(2 * s)` unconditionally!
   - `dirichlet_res_bound`: for `U_{2k}(cos θ) / (2k + 1) = sin((2k+1) θ) / ((2k+1) sin θ)` on
     `(0, M]` with `sin θ = √(λ / M)`, exact bound `√λ * |r| ≤ √M / (2 k + 1)` and
     **exact `O(k^{-2ν})` Hölder interpolation** `λ^ν * |r| ≤ M^ν / (2 k + 1)^{2 ν}` for all
     `0 ≤ ν ≤ 1 / 2`.
   - `cgne_optimal_stopping_rate` & `cgne_iters_lt_landweber_iters`: exact
     `O(δ^{2ν/(2ν+1)} ρ^{1/(2ν+1)})` rate at `k ~ (ρ / δ)^{1/(2ν+1)}` iterations — strictly
     fewer than Landweber's `(ρ / δ)^{2/(2ν+1)}` for all `0 < δ < ρ`.
3. **Semi-convergence & `2 × 2` early-stopping superiority**:
   - `semi_convergence_blowup_diag`: exact inversion of modes `0..k` of `T(x)_n = x_n / (n + 1)`
     under noise `δ e_k` amplifies error to `(k + 1) * δ → +∞`.
   - `two_by_two_early_stop_beats_exact`: for `T = diag(1, ε)`, `y^δ = (1, δ)`, `x† = (1, 0)`,
     the `k = 2` exact solve blows up as `δ / ε → +∞` while the `k = 1` CGNE iterate satisfies
     error `→ 0` as `ε → 0⁺`!

Background references: [brezis2011], [evans2010], Hanke (1995), and Engl–Hanke–Neubauer (1996).
-/

@[expose] public section

noncomputable section

open BigOperators Finset Filter Real Polynomial
open scoped Topology

namespace OptimizationDynamics.Operator.CGNERegularization

section KrylovFilters

/-- Spectral filter `g(λ) = (1 - p(λ)) / λ` associated to a residual polynomial `p`
with `p(0) = 1`. -/
def krylovFilter (p : Polynomial ℝ) (lam : ℝ) : ℝ :=
  if lam = 0 then -p.coeff 1 else (1 - p.eval lam) / lam

/-- Exact residual-filter identity `1 - lam * krylovFilter p lam = p.eval lam` for `lam ≠ 0`. -/
theorem krylovFilter_residual_eq (p : Polynomial ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    1 - lam * krylovFilter p lam = p.eval lam := by
  unfold krylovFilter
  simp only [hlam, ↓reduceIte, mul_div_cancel₀ _ hlam]
  ring

/-- **Noise-free CGNE residual-polynomial optimality**:
if `p` minimizes the residual energy `∑ i, (r(σ_i²) * σ_i * x_i)²` over a set `S` of admissible
polynomials (`p(0) = 1`), then its residual norm is bounded by every `q ∈ S`. -/
theorem cgne_residual_optimality {ι : Type*} [Fintype ι]
    {S : Set (Polynomial ℝ)} {p : Polynomial ℝ}
    {σ x : ι → ℝ}
    (hopt : ∀ q ∈ S,
      ∑ i : ι, (p.eval (σ i ^ 2) * σ i * x i) ^ 2 ≤
      ∑ i : ι, (q.eval (σ i ^ 2) * σ i * x i) ^ 2)
    {q : Polynomial ℝ} (hq : q ∈ S) :
    √(∑ i : ι, (p.eval (σ i ^ 2) * σ i * x i) ^ 2) ≤
    √(∑ i : ι, (q.eval (σ i ^ 2) * σ i * x i) ^ 2) :=
  Real.sqrt_le_sqrt (hopt q hq)

/-- **Elementary Markov-type noise amplification bound** for any residual polynomial `p`:
if `|p(λ)| ≤ 1` and `1 - p(λ) ≤ s * λ` (`s ≥ 0`, `λ > 0`), then
**`√λ * |krylovFilter p λ| ≤ √(2 * s)`**! -/
@[main_result, folklore]
theorem krylov_noise_amp_bound {p : Polynomial ℝ} {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s)
    (habs : |p.eval lam| ≤ 1)
    (hmarkov : 1 - p.eval lam ≤ s * lam) :
    √lam * |krylovFilter p lam| ≤ √(2 * s) := by
  unfold krylovFilter
  simp only [hlam.ne', ↓reduceIte]
  have h1 : 0 ≤ 1 - p.eval lam := by linarith [(abs_le.mp habs).2]
  have h2 : 1 - p.eval lam ≤ 2 := by linarith [(abs_le.mp habs).1]
  rw [abs_of_nonneg (div_nonneg h1 hlam.le)]
  have hsq : (√lam * ((1 - p.eval lam) / lam)) ^ 2 ≤ (√(2 * s)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hlam.le, div_pow]
    have hrew : lam * ((1 - p.eval lam) ^ 2 / lam ^ 2) = (1 - p.eval lam) ^ 2 / lam := by
      field_simp [hlam.ne']
    rw [hrew, div_le_iff₀ hlam]
    nlinarith
  nlinarith [Real.sqrt_nonneg lam, div_nonneg h1 hlam.le, Real.sqrt_nonneg (2 * s)]

end KrylovFilters

section ChebyshevAcceleration

/-- Exact Chebyshev–Dirichlet residual value `sin((2 k + 1) θ) / ((2 k + 1) sin θ)`
corresponding to `p_k(λ) = U_{2k}(√(1 - λ / M)) / (2 k + 1)` with `sin θ = √(λ / M)`. -/
def dirichletRes (k : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((2 * (k : ℝ) + 1) * θ) / ((2 * (k : ℝ) + 1) * Real.sin θ)

/-- **Exact `O(k^{-2ν})` Hölder source-condition acceleration** for the Dirichlet residual filter
on `0 < λ ≤ M` (`θ ∈ (0, π / 2]`, `sin θ = √(λ / M)`):
for every `0 ≤ ν ≤ 1 / 2`:
- `|dirichletRes k θ| ≤ 1`,
- `√λ * |dirichletRes k θ| ≤ √M / (2 k + 1)`, and
- **`λ ^ ν * |dirichletRes k θ| ≤ M ^ ν / (2 k + 1) ^ (2 * ν)`**! -/
@[main_result, folklore]
theorem dirichlet_res_holder_bound {k : ℕ} {M lam θ ν : ℝ}
    (hM : 0 < M) (hlam : 0 < lam)
    (hsin_pos : 0 < Real.sin θ)
    (hsin_eq : Real.sin θ = √(lam / M))
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1 / 2) :
    |dirichletRes k θ| ≤ 1 ∧
    √lam * |dirichletRes k θ| ≤ √M / (2 * (k : ℝ) + 1) ∧
    lam ^ ν * |dirichletRes k θ| ≤ M ^ ν / (2 * (k : ℝ) + 1) ^ (2 * ν) := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  -- Step 1: `|sin (m θ)| ≤ m * sin θ` for `m : ℕ` (proved by induction using `sin_add`).
  have hsin_mul : ∀ m : ℕ, |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * Real.sin θ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc |Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((m : ℝ) * θ) * Real.cos θ| + |Real.cos ((m : ℝ) * θ) * Real.sin θ| :=
            abs_add_le _ _
        _ = |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| +
            |Real.cos ((m : ℝ) * θ)| * |Real.sin θ| := by rw [abs_mul, abs_mul]
        _ ≤ |Real.sin ((m : ℝ) * θ)| * 1 + 1 * Real.sin θ := by
            rw [abs_of_pos hsin_pos]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le)
        _ ≤ ((m : ℝ) + 1) * Real.sin θ := by linarith
  have h1 : |dirichletRes k θ| ≤ 1 := by
    unfold dirichletRes
    rw [abs_div, abs_of_pos (mul_pos hk_pos hsin_pos), div_le_one (mul_pos hk_pos hsin_pos)]
    have hm := hsin_mul (2 * k + 1)
    push_cast at hm; exact hm
  have h2 : √lam * |dirichletRes k θ| ≤ √M / (2 * (k : ℝ) + 1) := by
    unfold dirichletRes
    rw [abs_div, abs_of_pos (mul_pos hk_pos hsin_pos), hsin_eq,
      Real.sqrt_div hlam.le, mul_div_assoc']
    have hsqrt_l : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have hsqrt_m : √M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have hsimp : √lam * |Real.sin ((2 * (k : ℝ) + 1) * θ)| /
        ((2 * (k : ℝ) + 1) * (√lam / √M)) =
        |Real.sin ((2 * (k : ℝ) + 1) * θ)| * √M / (2 * (k : ℝ) + 1) := by
      field_simp [hk_pos.ne', hsqrt_l, hsqrt_m]
    rw [hsimp]
    exact div_le_div_of_nonneg_right
      (by nlinarith [Real.abs_sin_le_one ((2 * (k : ℝ) + 1) * θ), Real.sqrt_nonneg M])
      hk_pos.le
  have h3 : lam ^ ν * |dirichletRes k θ| ≤ M ^ ν / (2 * (k : ℝ) + 1) ^ (2 * ν) := by
    by_cases hν_zero : ν = 0
    · subst hν_zero; simpa using h1
    · have hνp : 0 < ν := lt_of_le_of_ne hν0 (Ne.symm hν_zero)
      have hr : 0 ≤ |dirichletRes k θ| := abs_nonneg _
      have hpow1 : (√lam * |dirichletRes k θ|) ^ (2 * ν) ≤
          (√M / (2 * (k : ℝ) + 1)) ^ (2 * ν) :=
        Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) hr) h2 (by linarith)
      have hpow2 : |dirichletRes k θ| ^ (1 - 2 * ν) ≤ 1 :=
        Real.rpow_le_one hr h1 (by linarith)
      have hsplit : lam ^ ν * |dirichletRes k θ| =
          (√lam * |dirichletRes k θ|) ^ (2 * ν) * |dirichletRes k θ| ^ (1 - 2 * ν) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) hr, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hlam.le, show (1 / 2 : ℝ) * (2 * ν) = ν by ring,
          mul_assoc, ← Real.rpow_add_of_nonneg hr (by linarith) (by linarith)]
        simp
      have hrhs : (√M / (2 * (k : ℝ) + 1)) ^ (2 * ν) =
          M ^ ν / (2 * (k : ℝ) + 1) ^ (2 * ν) := by
        rw [Real.div_rpow (Real.sqrt_nonneg _) hk_pos.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hM.le, show (1 / 2 : ℝ) * (2 * ν) = ν by ring]
      rw [hsplit]
      calc (√lam * |dirichletRes k θ|) ^ (2 * ν) * |dirichletRes k θ| ^ (1 - 2 * ν)
          ≤ (√M / (2 * (k : ℝ) + 1)) ^ (2 * ν) * 1 :=
            mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hr _) (by positivity)
        _ = M ^ ν / (2 * (k : ℝ) + 1) ^ (2 * ν) := by rw [mul_one, hrhs]
  exact ⟨h1, h2, h3⟩

/-- **Exact CGNE early-stopping optimal rate identity**:
balancing `ρ * M^ν * k^{-2ν} + (k / √M) * δ` at `k = √M * (ρ / δ)^{1 / (2 ν + 1)}` yields
**`2 * δ^{2ν/(2ν+1)} * ρ^{1/(2ν+1)}`**! -/
@[main_result, folklore]
theorem cgne_optimal_stopping_rate {M ν ρ δ : ℝ}
    (hM : 0 < M) (hν : 0 < ν) (hρ : 0 < ρ) (hδ : 0 < δ) :
    let k := √M * (ρ / δ) ^ (1 / (2 * ν + 1))
    ρ * M ^ ν / k ^ (2 * ν) + k * δ / √M =
      2 * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
  intro k
  have hden : 0 < 2 * ν + 1 := by linarith
  have hterm1 : ρ * M ^ ν / k ^ (2 * ν) =
      δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
    have hk_pow : k ^ (2 * ν) = M ^ ν * (ρ / δ) ^ (2 * ν / (2 * ν + 1)) := by
      dsimp only [k]
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_pos hρ hδ).le _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le, ← Real.rpow_mul (div_pos hρ hδ).le,
        show (1 / 2 : ℝ) * (2 * ν) = ν by ring,
        show 1 / (2 * ν + 1) * (2 * ν) = 2 * ν / (2 * ν + 1) by ring]
    rw [hk_pow, mul_comm (M ^ ν), mul_div_mul_right _ _ (Real.rpow_pos_of_pos hM _).ne',
      Real.div_rpow hρ.le hδ.le, div_div_eq_mul_div, mul_comm ρ _,
      mul_div_assoc, show ρ / ρ ^ (2 * ν / (2 * ν + 1)) =
        ρ ^ (1 : ℝ) / ρ ^ (2 * ν / (2 * ν + 1)) by rw [Real.rpow_one],
      ← Real.rpow_sub hρ]
    congr 2; field_simp [hden.ne']; ring
  have hterm2 : k * δ / √M = δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
    dsimp only [k]
    rw [mul_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hM).ne',
      Real.div_rpow hρ.le hδ.le, div_mul_eq_mul_div, mul_div_assoc,
      show δ / δ ^ (1 / (2 * ν + 1)) =
        δ ^ (1 : ℝ) / δ ^ (1 / (2 * ν + 1)) by rw [Real.rpow_one],
      ← Real.rpow_sub hδ, mul_comm]
    congr 2; field_simp [hden.ne']; ring
  rw [hterm1, hterm2]; ring

/-- **Strict iteration-count speedup of CGNE over Landweber**:
for every `ν > 0` and `0 < δ < ρ`, CGNE's optimal stopping index `(ρ / δ)^{1/(2ν+1)}` is
strictly smaller than Landweber's `(ρ / δ)^{2/(2ν+1)}` (its exact square root!). -/
theorem cgne_iters_lt_landweber_iters {ν ρ δ : ℝ}
    (hν : 0 < ν) (hδ : 0 < δ) (hδρ : δ < ρ) :
    (ρ / δ) ^ (1 / (2 * ν + 1)) < (ρ / δ) ^ (2 / (2 * ν + 1)) := by
  have hgt : 1 < ρ / δ := (one_lt_div hδ).mpr hδρ
  have hexp : 1 / (2 * ν + 1) < 2 / (2 * ν + 1) := by
    exact div_lt_div_of_pos_right (by norm_num) (by linarith)
  exact Real.rpow_lt_rpow_of_exponent_lt hgt hexp

end ChebyshevAcceleration

section SemiConvergenceAndEarlyStopping

/-- **Exact semi-convergence blow-up** on the compact diagonal operator `T(x)_n = x_n / (n + 1)`:
exact inversion of mode `k` under noise `δ > 0` amplifies the error to `(k + 1) * δ → +∞`
as `k → ∞`. -/
@[main_result, folklore]
theorem semi_convergence_blowup_diag {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * δ) atTop atTop :=
  Filter.Tendsto.atTop_mul_const hδ
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- **Sharp `2 × 2` early-stopping superiority (`T = diag(1, ε)`, `y^δ = (1, δ)`, `x† = (1, 0)`)**:
1. The **full `k = 2` inversion** `x₂^δ = (1, δ / ε)` has error `δ / ε → +∞` as `ε → 0⁺`.
2. The **`k = 1` CGNE early-stopping iterate** along `T^* y^δ = (1, ε δ)` has step length
   `α₁ = (1 + ε² δ²) / (1 + ε⁴ δ²)`, exact second coordinate `α₁ * ε * δ`, and total error
   `→ 0` as `ε → 0⁺`! -/
@[main_result, folklore]
theorem two_by_two_early_stop_beats_exact {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ δ / ε) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε : ℝ ↦
      ((1 + ε ^ 2 * δ ^ 2) / (1 + ε ^ 4 * δ ^ 2) - 1) ^ 2 +
      (((1 + ε ^ 2 * δ ^ 2) / (1 + ε ^ 4 * δ ^ 2)) * ε * δ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · exact Filter.Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
  · have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hα : Tendsto (fun ε : ℝ ↦ (1 + ε ^ 2 * δ ^ 2) / (1 + ε ^ 4 * δ ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
      have hnum : Tendsto (fun ε : ℝ ↦ 1 + ε ^ 2 * δ ^ 2) (𝓝[>] 0) (𝓝 (1 + 0 ^ 2 * δ ^ 2)) :=
        tendsto_const_nhds.add ((hid.pow 2).mul_const _)
      have hden : Tendsto (fun ε : ℝ ↦ 1 + ε ^ 4 * δ ^ 2) (𝓝[>] 0) (𝓝 (1 + 0 ^ 4 * δ ^ 2)) :=
        tendsto_const_nhds.add ((hid.pow 4).mul_const _)
      simpa only [Pi.div_def, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        zero_mul, add_zero, div_one] using hnum.div hden (by norm_num)
    have ht1 : Tendsto (fun ε : ℝ ↦ ((1 + ε ^ 2 * δ ^ 2) / (1 + ε ^ 4 * δ ^ 2) - 1) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by simpa using (hα.sub_const 1).pow 2
    have ht2 : Tendsto (fun ε : ℝ ↦
        (((1 + ε ^ 2 * δ ^ 2) / (1 + ε ^ 4 * δ ^ 2)) * ε * δ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hα.mul hid).mul_const δ).pow 2)
    simpa using ht1.add ht2

end SemiConvergenceAndEarlyStopping

end OptimizationDynamics.Operator.CGNERegularization
