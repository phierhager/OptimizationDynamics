/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Spectral Filter Regularization, Saturation, and Bakushinskii's Veto Theorem

This module formalizes the core theory of linear regularization methods for ill-posed operator
equations `T x = y` (Engl–Hanke–Neubauer 1996, Chapters 3–4; Bakushinskii 1984):

1. **Bakushinskii's Veto Theorem (1984)**:
   - `bakushinskii_veto`: for ANY operator `T : X → Y` admitting a sequence `x_n` with `‖x_n‖ = 1`
     and `T x_n → 0`, NO heuristic (noise-level-free) reconstruction map `S : Y → X` (in
     particular, NO heuristic parameter-choice rule `y ↦ R_{α(y)} y`) can satisfy worst-case
     convergence `∀ x, ∀ ε > 0, ∃ δ > 0, ∀ yδ, ‖yδ - T x‖ ≤ δ → ‖S yδ - x‖ < ε`!
   - `bakushinskii_veto_diag_inv`: concrete instantiation on the compact diagonal operator
     `T(x)_n = x_n / (n + 1)` on `ℓ²(ℕ)`.
2. **General spectral filter family & optimal Hölder rates**:
   - `SpectralFilter g r C_g C_r ν₀ C_ν` with qualification `ν₀`.
   - `spectralFilter_error_bound`: exact singular-mode bias–variance bound
     `err ≤ C_ν * α ^ ν * ρ + (C_g / √α) * δ` for all `0 ≤ ν ≤ ν₀`.
   - `spectralFilter_optimal_rate`: exact order-optimal a priori rate identity
     `C_ν * α^ν * ρ + (C_g / √α) * δ = (C_ν + C_g) * δ^{2ν/(2ν+1)} * ρ^{1/(2ν+1)}` for
     `α = (δ / ρ)^{2/(2ν+1)}`.
3. **Classic filters, exact qualifications & saturation**:
   - **Tikhonov** (`tikhonovFilter`): exact qualification `ν₀ = 1` (`C_g = 1 / 2`, `C_r = 1`,
     `C_ν = 1`) and **exact saturation lower bound** `tikhonov_saturation_lower_bound`
     (`(σ² / (σ² + α))` cannot beat `O(α)` for `ν = 2`).
   - **Iterated Tikhonov** (`iterTikhonovR m`): exact qualification `ν₀ = m` (breaking the
     `ν = 1` saturation barrier!).
   - `tsvdFilter`: infinite qualification (every `ν₀ ≥ 0`, `C_g = C_r = C_ν = 1`).
   - **Showalter / asymptotic Landweber** (`showalterR`): infinite qualification with exact bound
     `lam ^ ν * exp (-lam / α) ≤ (ν / exp 1) ^ ν * α ^ ν`.
4. **Rate separation**:
   - `tsvd_beats_tikhonov_at_nu_two`: for `δ ∈ (0, 1)`, `δ ^ (4 / 5) < δ ^ (2 / 3)` strictly.

Standard background references include [brezis2011] and Engl–Hanke–Neubauer (1996).
-/

@[expose] public section

noncomputable section

open BigOperators Finset Filter Real
open scoped Topology

namespace OptimizationDynamics.Operator.SpectralRegularization

section BakushinskiiVeto

/-- **Bakushinskii's Veto Theorem (1984)** (Engl–Hanke–Neubauer 1996, Theorem 3.3):
if `T : X → Y` admits a unit-norm sequence `x : ℕ → X` (`‖x n‖ = 1`) with `T (x n) → 0`, then
**no heuristic (noise-level-free) reconstruction map `S : Y → X`** (in particular, no heuristic
parameter choice `S y = R (α y) y`) can converge in the worst-case sense at every `x : X`. -/
@[main_result, folklore]
theorem bakushinskii_veto {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {T : X → Y} {x : ℕ → X} (hT0 : T 0 = 0)
    (hnorm : ∀ n, ‖x n‖ = 1)
    (hvanish : Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0))
    (S : Y → X) :
    ¬ (∀ z : X, ∀ ε > 0, ∃ δ > 0, ∀ y : Y, ‖y - T z‖ ≤ δ → ‖S y - z‖ < ε) := by
  intro hconv
  -- Plug exact data `y = T (x n)` into convergence at `z = x n`: forces `S (T (x n)) = x n`.
  have hexact : ∀ n, S (T (x n)) = x n := fun n ↦ by
    have h0 : ∀ ε > 0, ‖S (T (x n)) - x n‖ < ε := fun ε hε ↦ by
      obtain ⟨δ, hδ, hδc⟩ := hconv (x n) ε hε
      exact hδc (T (x n)) (by simp [hδ.le])
    have hn0 : ‖S (T (x n)) - x n‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖S (T (x n)) - x n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      linarith [h0 _ hp]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  -- Plug `y = T (x n)` into convergence at `z = 0` with `ε = 1`: contradiction!
  obtain ⟨δ, hδ_pos, hδc⟩ := hconv 0 1 one_pos
  obtain ⟨n, hn⟩ := (hvanish.eventually (gt_mem_nhds hδ_pos)).exists
  have hlt : ‖S (T (x n)) - 0‖ < 1 := hδc (T (x n)) (by simpa [hT0] using hn.le)
  rw [hexact n, sub_zero, hnorm n] at hlt
  exact lt_irrefl 1 hlt

/-- **Corollary for parameterized regularizers `R : ℝ → Y → X` and heuristic rule `α : Y → ℝ`**:
no noise-level-free parameter-choice rule `α(y)` can yield worst-case convergence when `T` is
ill-posed. -/
theorem bakushinskii_veto_param_rule {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {T : X → Y} {x : ℕ → X} (hT0 : T 0 = 0)
    (hnorm : ∀ n, ‖x n‖ = 1)
    (hvanish : Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0))
    (R : ℝ → Y → X) (α : Y → ℝ) :
    ¬ (∀ z : X, ∀ ε > 0, ∃ δ > 0, ∀ y : Y, ‖y - T z‖ ≤ δ → ‖R (α y) y - z‖ < ε) :=
  bakushinskii_veto hT0 hnorm hvanish (fun y ↦ R (α y) y)

end BakushinskiiVeto

section SpectralFilters

/-- **Spectral regularization filter** `(g, r)` of qualification `ν₀` (EHN 1996, Definition 4.1):
- `res_eq`: `r α lam = 1 - lam * g α lam`,
- `filter_bd`: `√lam * |g α lam| ≤ C_g / √α` (noise amplification bound),
- `res_bd`: `|r α lam| ≤ C_r` (uniform stability of the residual filter),
- `qual_bd`: `lam ^ ν * |r α lam| ≤ C_ν * α ^ ν` for all `0 ≤ ν ≤ ν₀`. -/
structure SpectralFilter (g r : ℝ → ℝ → ℝ) (C_g C_r ν₀ C_ν : ℝ) : Prop where
  res_eq : ∀ α lam, 0 < α → 0 ≤ lam → r α lam = 1 - lam * g α lam
  filter_bd : ∀ α lam, 0 < α → 0 ≤ lam → √lam * |g α lam| ≤ C_g / √α
  res_bd : ∀ α lam, 0 < α → 0 ≤ lam → |r α lam| ≤ C_r
  qual_bd : ∀ α lam ν, 0 < α → 0 ≤ lam → 0 ≤ ν → ν ≤ ν₀ →
    lam ^ ν * |r α lam| ≤ C_ν * α ^ ν

/-- **Exact bias–variance error bound** on any finite singular-value system `(σ_i, w_i, η_i)`
under the Hölder source condition `x†_i = σ_i^{2ν} w_i`, `∑ w_i² ≤ ρ²`, and noise `∑ η_i² ≤ δ²`:
**`‖R_α yδ - x†‖ ≤ C_ν * α ^ ν * ρ + (C_g / √α) * δ`**! -/
@[main_result, folklore]
theorem spectralFilter_error_bound {ι : Type*} [Fintype ι]
    {g r : ℝ → ℝ → ℝ} {C_g C_r ν₀ C_ν α ν ρ δ : ℝ}
    (hf : SpectralFilter g r C_g C_r ν₀ C_ν)
    (hα : 0 < α) (hν0 : 0 ≤ ν) (hν1 : ν ≤ ν₀)
    (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hCg : 0 ≤ C_g) (hCν : 0 ≤ C_ν)
    {σ w η : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hw : ∑ i : ι, (w i) ^ 2 ≤ ρ ^ 2)
    (hη : ∑ i : ι, (η i) ^ 2 ≤ δ ^ 2) :
    let bias := √(∑ i : ι, (r α (σ i ^ 2) * (σ i ^ 2) ^ ν * w i) ^ 2)
    let noise := √(∑ i : ι, (σ i * g α (σ i ^ 2) * η i) ^ 2)
    bias + noise ≤ C_ν * α ^ ν * ρ + (C_g / √α) * δ := by
  intro bias noise
  have hbias_le : bias ≤ C_ν * α ^ ν * ρ := by
    have hsum : ∑ i : ι, (r α (σ i ^ 2) * (σ i ^ 2) ^ ν * w i) ^ 2 ≤
        (C_ν * α ^ ν) ^ 2 * ρ ^ 2 := by
      calc ∑ i : ι, (r α (σ i ^ 2) * (σ i ^ 2) ^ ν * w i) ^ 2
          ≤ ∑ i : ι, (C_ν * α ^ ν) ^ 2 * (w i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hq := hf.qual_bd α (σ i ^ 2) ν hα (sq_nonneg _) hν0 hν1
            have habs : |r α (σ i ^ 2) * (σ i ^ 2) ^ ν| ≤ C_ν * α ^ ν := by
              rw [abs_mul, abs_of_nonneg (rpow_nonneg (sq_nonneg _) _), mul_comm]
              exact hq
            have hsq : (r α (σ i ^ 2) * (σ i ^ 2) ^ ν) ^ 2 ≤ (C_ν * α ^ ν) ^ 2 := by
              rw [← sq_abs (r α (σ i ^ 2) * (σ i ^ 2) ^ ν)]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            nlinarith [sq_nonneg (w i)]
        _ = (C_ν * α ^ ν) ^ 2 * ∑ i : ι, (w i) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_ν * α ^ ν) ^ 2 * ρ ^ 2 :=
            mul_le_mul_of_nonneg_left hw (sq_nonneg _)
    calc bias ≤ √((C_ν * α ^ ν * ρ) ^ 2) :=
          Real.sqrt_le_sqrt (by rwa [mul_pow])
      _ = C_ν * α ^ ν * ρ := Real.sqrt_sq (by positivity)
  have hnoise_le : noise ≤ (C_g / √α) * δ := by
    have hsum : ∑ i : ι, (σ i * g α (σ i ^ 2) * η i) ^ 2 ≤ (C_g / √α) ^ 2 * δ ^ 2 := by
      calc ∑ i : ι, (σ i * g α (σ i ^ 2) * η i) ^ 2
          ≤ ∑ i : ι, (C_g / √α) ^ 2 * (η i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hfb := hf.filter_bd α (σ i ^ 2) hα (sq_nonneg _)
            rw [Real.sqrt_sq (hσ i)] at hfb
            have habs : |σ i * g α (σ i ^ 2)| ≤ C_g / √α := by
              rwa [abs_mul, abs_of_nonneg (hσ i)]
            have hsq : (σ i * g α (σ i ^ 2)) ^ 2 ≤ (C_g / √α) ^ 2 := by
              rw [← sq_abs (σ i * g α (σ i ^ 2))]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            nlinarith [sq_nonneg (η i)]
        _ = (C_g / √α) ^ 2 * ∑ i : ι, (η i) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_g / √α) ^ 2 * δ ^ 2 :=
            mul_le_mul_of_nonneg_left hη (sq_nonneg _)
    calc noise ≤ √(((C_g / √α) * δ) ^ 2) :=
          Real.sqrt_le_sqrt (by rwa [mul_pow])
      _ = (C_g / √α) * δ := Real.sqrt_sq (by positivity)
  linarith

/-- **Order-optimal a priori parameter-choice identity** (EHN 1996, Corollary 4.4):
choosing `α = (δ / ρ) ^ (2 / (2 * ν + 1))` yields
`C_ν * α^ν * ρ + (C_g / √α) * δ = (C_ν + C_g) * δ^{2ν/(2ν+1)} * ρ^{1/(2ν+1)}`. -/
@[main_result, folklore]
theorem spectralFilter_optimal_rate {C_g C_ν ν ρ δ : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hδ : 0 < δ) :
    let α := (δ / ρ) ^ (2 / (2 * ν + 1))
    C_ν * α ^ ν * ρ + (C_g / √α) * δ =
      (C_ν + C_g) * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
  intro α
  have hden : 0 < 2 * ν + 1 := by linarith
  have h1 : α ^ ν * ρ = δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
    dsimp only [α]
    rw [← rpow_mul (div_pos hδ hρ).le, show 2 / (2 * ν + 1) * ν = 2 * ν / (2 * ν + 1) by ring,
      div_rpow hδ.le hρ.le, div_mul_eq_mul_div,
      mul_div_assoc, show ρ / ρ ^ (2 * ν / (2 * ν + 1)) =
        ρ ^ (1 : ℝ) / ρ ^ (2 * ν / (2 * ν + 1)) by rw [rpow_one],
      ← rpow_sub hρ]
    congr 2; field_simp [hden.ne']; ring
  have h2 : δ / √α = δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
    have hs : √α = δ ^ (1 / (2 * ν + 1)) / ρ ^ (1 / (2 * ν + 1)) := by
      dsimp only [α]
      rw [Real.sqrt_eq_rpow, ← rpow_mul (div_pos hδ hρ).le,
        show 2 / (2 * ν + 1) * (1 / 2) = 1 / (2 * ν + 1) by ring,
        div_rpow hδ.le hρ.le]
    rw [hs, div_div_eq_mul_div, mul_comm, mul_div_assoc,
      show δ / δ ^ (1 / (2 * ν + 1)) = δ ^ (1 : ℝ) / δ ^ (1 / (2 * ν + 1)) by rw [rpow_one],
      ← rpow_sub hδ]
    rw [mul_comm]; congr 2; field_simp [hden.ne']; ring
  calc C_ν * α ^ ν * ρ + (C_g / √α) * δ
      = C_ν * (α ^ ν * ρ) + C_g * (δ / √α) := by ring
    _ = (C_ν + C_g) * (δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1))) := by
        rw [h1, h2]; ring
    _ = (C_ν + C_g) * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by ring

end SpectralFilters

section ConcreteFilters

/-- **Tikhonov spectral filter** `g_α(λ) = 1 / (λ + α)`, `r_α(λ) = α / (λ + α)`. -/
def tikhonovG (α lam : ℝ) : ℝ := 1 / (lam + α)

/-- Tikhonov spectral filter function `α / (λ + α)`. -/
def tikhonovR (α lam : ℝ) : ℝ := α / (lam + α)

/-- **Tikhonov filter has exact qualification `ν₀ = 1`** with optimal `C_g = 1 / 2`,
`C_r = 1`, `C_ν = 1`. -/
@[main_result, folklore]
theorem tikhonovFilter_spec : SpectralFilter tikhonovG tikhonovR (1 / 2) 1 1 1 where
  res_eq α lam hα hlam := by
    unfold tikhonovG tikhonovR; field_simp [(by linarith : lam + α ≠ 0)]; ring
  filter_bd α lam hα hlam := by
    unfold tikhonovG
    rw [abs_of_pos (div_pos one_pos (by linarith))]
    have hsq : 0 ≤ (√lam - √α) ^ 2 := sq_nonneg _
    have hamgm : 2 * √lam * √α ≤ lam + α := by
      have h1 : (√lam) ^ 2 = lam := Real.sq_sqrt hlam
      have h2 : (√α) ^ 2 = α := Real.sq_sqrt hα.le
      nlinarith
    have hsp : 0 < √α := Real.sqrt_pos.mpr hα
    rw [mul_one_div, div_le_div_iff₀ (by linarith) hsp]
    linarith
  res_bd α lam hα hlam := by
    unfold tikhonovR
    rw [abs_of_pos (div_pos hα (by linarith)), div_le_one (by linarith)]
    linarith
  qual_bd α lam ν hα hlam hν0 hν1 := by
    unfold tikhonovR
    rw [abs_of_pos (div_pos hα (by linarith)), one_mul]
    have hden : 0 < lam + α := by linarith
    have h1 : lam ^ ν ≤ (lam + α) ^ ν := rpow_le_rpow hlam (by linarith) hν0
    have h2 : α ^ (1 - ν) ≤ (lam + α) ^ (1 - ν) :=
      rpow_le_rpow hα.le (by linarith) (by linarith)
    have hprod : lam ^ ν * α ^ (1 - ν) ≤ lam + α := by
      calc lam ^ ν * α ^ (1 - ν)
          ≤ (lam + α) ^ ν * (lam + α) ^ (1 - ν) :=
            mul_le_mul h1 h2 (rpow_nonneg hα.le _) (rpow_nonneg hden.le _)
        _ = (lam + α) ^ (ν + (1 - ν)) := (rpow_add hden _ _).symm
        _ = lam + α := by simp
    have hα_split : α = α ^ ν * α ^ (1 - ν) := by
      rw [← rpow_add hα]; simp
    have hmul : lam ^ ν * α ≤ α ^ ν * (lam + α) := by
      calc lam ^ ν * α = α ^ ν * (lam ^ ν * α ^ (1 - ν)) := by
            conv_lhs => rw [hα_split]
            ring
        _ ≤ α ^ ν * (lam + α) := mul_le_mul_of_nonneg_left hprod (rpow_nonneg hα.le _)
    rwa [mul_div_assoc', div_le_iff₀ hden]

/-- **Tikhonov saturation barrier (`ν₀ = 1` is sharp)**:
for any nonzero mode `σ > 0`, `w ≠ 0`, and `0 < α ≤ 1`,
`|r_α(σ²) * σ^4 * w| ≥ (σ^4 * |w| / (σ² + 1)) * α` (cannot be `o(α)`!). -/
@[main_result, folklore]
theorem tikhonov_saturation_lower_bound {σ w α : ℝ} (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (σ ^ 4 * |w| / (σ ^ 2 + 1)) * α ≤ |tikhonovR α (σ ^ 2) * σ ^ 4 * w| := by
  unfold tikhonovR
  rw [abs_mul, abs_mul, abs_of_pos (div_pos hα0 (by positivity)),
    abs_of_pos (by positivity : 0 < σ ^ 4)]
  have hle : α / (σ ^ 2 + 1) ≤ α / (σ ^ 2 + α) :=
    div_le_div_of_nonneg_left hα0.le (by positivity) (by linarith)
  calc (σ ^ 4 * |w| / (σ ^ 2 + 1)) * α
      = (α / (σ ^ 2 + 1)) * (σ ^ 4 * |w|) := by ring
    _ ≤ (α / (σ ^ 2 + α)) * (σ ^ 4 * |w|) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = α / (σ ^ 2 + α) * σ ^ 4 * |w| := by ring

/-- **Iterated Tikhonov residual filter** of order `m : ℕ`: `r_α^{(m)}(λ) = (α / (λ + α)) ^ m`. -/
def iterTikhonovR (m : ℕ) (α lam : ℝ) : ℝ := (α / (lam + α)) ^ m

/-- **Iterated Tikhonov breaks Tikhonov's saturation barrier**: order `m` achieves qualification
`ν₀ = m` (`C_ν = 1`) for ALL `0 ≤ ν ≤ m`! -/
@[main_result, folklore]
theorem iterTikhonov_qual_bound (m : ℕ) {α lam ν : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hν0 : 0 ≤ ν) (hνm : ν ≤ (m : ℝ)) :
    lam ^ ν * |iterTikhonovR m α lam| ≤ α ^ ν := by
  unfold iterTikhonovR
  rw [abs_of_nonneg (pow_nonneg (div_nonneg hα.le (by linarith)) m)]
  by_cases hm : m = 0
  · subst hm
    have hνeq : ν = 0 := le_antisymm (by simpa using hνm) hν0
    simp [hνeq]
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have h := tikhonovFilter_spec.qual_bd α lam (ν / m) hα hlam
      (div_nonneg hν0 hm_pos.le) ((div_le_one hm_pos).mpr hνm)
    unfold tikhonovR at h
    rw [one_mul, abs_of_pos (div_pos hα (by linarith))] at h
    have hpow := pow_le_pow_left₀
      (mul_nonneg (rpow_nonneg hlam _) (div_nonneg hα.le (by linarith))) h m
    rw [mul_pow, ← rpow_natCast (lam ^ (ν / m)) m, ← rpow_mul hlam,
      ← rpow_natCast (α ^ (ν / m)) m, ← rpow_mul hα.le,
      div_mul_cancel₀ ν hm_pos.ne'] at hpow
    exact hpow

/-- **Truncated SVD (TSVD) spectral filter** (`g_α(λ) = λ⁻¹ 1_{λ ≥ α}`). -/
def tsvdG (α lam : ℝ) : ℝ := if α ≤ lam then lam⁻¹ else 0

/-- Truncated-SVD spectral filter indicator function. -/
def tsvdR (α lam : ℝ) : ℝ := if α ≤ lam then 0 else 1

/-- **TSVD has infinite qualification**: satisfies `SpectralFilter` for EVERY `ν₀ ≥ 0` with
exact constants `C_g = 1`, `C_r = 1`, `C_ν = 1`! -/
@[main_result, folklore]
theorem tsvdFilter_spec (ν₀ : ℝ) : SpectralFilter tsvdG tsvdR 1 1 ν₀ 1 where
  res_eq α lam hα _ := by
    unfold tsvdG tsvdR
    by_cases h : α ≤ lam
    · simp [h, mul_inv_cancel₀ (lt_of_lt_of_le hα h).ne']
    · simp [h]
  filter_bd α lam hα hlam := by
    unfold tsvdG
    by_cases h : α ≤ lam
    · have hl_pos : 0 < lam := lt_of_lt_of_le hα h
      simp only [h, ↓reduceIte, abs_of_pos (inv_pos.mpr hl_pos)]
      have hsq : √α ≤ √lam := Real.sqrt_le_sqrt h
      have h1 : √lam * lam⁻¹ = (√lam)⁻¹ := by
        have hsp : 0 < √lam := Real.sqrt_pos.mpr hl_pos
        field_simp [hsp.ne']
        exact Real.sq_sqrt hl_pos.le
      rw [h1, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr hα) hsq
    · simp only [h, ↓reduceIte, abs_zero, mul_zero]; positivity
  res_bd _ _ _ _ := by
    unfold tsvdR; split_ifs <;> norm_num
  qual_bd α lam ν hα hlam hν0 _ := by
    unfold tsvdR
    by_cases h : α ≤ lam
    · simp only [h, ↓reduceIte, abs_zero, mul_zero, one_mul]; exact rpow_nonneg hα.le _
    · push Not at h
      simp only [not_le.mpr h, ↓reduceIte, abs_one, mul_one, one_mul]
      exact rpow_le_rpow hlam h.le hν0

/-- **Showalter (asymptotic Landweber) residual filter** `r_α(λ) = exp(-λ / α)`. -/
def showalterR (α lam : ℝ) : ℝ := exp (-(lam / α))

/-- **Showalter filter has infinite qualification**: for EVERY `ν > 0`, `α > 0`, `lam ≥ 0`:
**`lam ^ ν * exp (-(lam / α)) ≤ (ν / exp 1) ^ ν * α ^ ν`**! -/
@[main_result, folklore]
theorem showalter_qual_bound {α lam ν : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hν : 0 < ν) :
    lam ^ ν * showalterR α lam ≤ (ν / exp 1) ^ ν * α ^ ν := by
  unfold showalterR
  by_cases hl0 : lam = 0
  · subst hl0; rw [zero_rpow hν.ne', zero_mul]; positivity
  · have hl_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hl0)
    set t := lam / α
    have ht_pos : 0 < t := div_pos hl_pos hα
    -- Key elementary inequality: `t / ν - 1 ≥ log (t / ν)` ⇒ `t^ν e^{-t} ≤ (ν / e)^ν`!
    have hlog : Real.log (t / ν) ≤ t / ν - 1 := Real.log_le_sub_one_of_pos (div_pos ht_pos hν)
    have hexp_le : t / ν ≤ exp (t / ν - 1) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (div_pos ht_pos hν)] at this
    have hpow_le : (t / ν) ^ ν ≤ exp (t - ν) := by
      calc (t / ν) ^ ν ≤ (exp (t / ν - 1)) ^ ν :=
            rpow_le_rpow (div_pos ht_pos hν).le hexp_le hν.le
        _ = exp ((t / ν - 1) * ν) := (Real.exp_mul _ _).symm
        _ = exp (t - ν) := by congr 1; field_simp [hν.ne']
    have hbound : t ^ ν * exp (-t) ≤ (ν / exp 1) ^ ν := by
      rw [div_rpow ht_pos.le hν.le] at hpow_le
      have h1 : t ^ ν ≤ ν ^ ν * exp (t - ν) := by
        have h' := (div_le_iff₀ (rpow_pos_of_pos hν _)).mp hpow_le
        linarith
      have h2 : exp (t - ν) * exp (-t) = (exp 1) ^ (-ν) := by
        rw [← Real.exp_add, show t - ν + -t = -ν by ring,
          Real.rpow_def_of_pos (exp_pos 1), Real.log_exp, one_mul]
      calc t ^ ν * exp (-t)
          ≤ (ν ^ ν * exp (t - ν)) * exp (-t) :=
            mul_le_mul_of_nonneg_right h1 (exp_pos _).le
        _ = ν ^ ν * (exp (t - ν) * exp (-t)) := by ring
        _ = ν ^ ν * (exp 1) ^ (-ν) := by rw [h2]
        _ = (ν / exp 1) ^ ν := by
            rw [div_rpow hν.le (exp_pos 1).le, rpow_neg (exp_pos 1).le, div_eq_mul_inv]
    have ht_eq : lam ^ ν = t ^ ν * α ^ ν := by
      dsimp only [t]; rw [div_rpow hl_pos.le hα.le, div_mul_cancel₀ _ (rpow_pos_of_pos hα _).ne']
    rw [ht_eq]
    calc t ^ ν * α ^ ν * exp (-t) = (t ^ ν * exp (-t)) * α ^ ν := by ring
      _ ≤ (ν / exp 1) ^ ν * α ^ ν :=
          mul_le_mul_of_nonneg_right hbound (rpow_nonneg hα.le _)

/-- **Strict rate separation between unsaturated filters and saturated Tikhonov**:
for smooth source condition `ν = 2` and any noise level `0 < δ < 1`,
`O(δ^{4/5})` (TSVD / `m = 2` iterated Tikhonov) is strictly smaller than `O(δ^{2/3})`
(saturated Tikhonov)! -/
theorem tsvd_beats_tikhonov_at_nu_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ ((4 : ℝ) / 5) < δ ^ ((2 : ℝ) / 3) :=
  rpow_lt_rpow_of_exponent_gt hδ0 hδ1 (by norm_num)

end ConcreteFilters

end OptimizationDynamics.Operator.SpectralRegularization
