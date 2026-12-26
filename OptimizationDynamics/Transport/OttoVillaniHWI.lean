/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance

/-!
# Otto–Villani HWI Inequality, Log-Sobolev, Talagrand `T_2`, and Sharpness

Formalizes the **Otto–Villani (2000)** functional-inequality chain for `λ`-geodesically convex
relative entropy (Villani 2003 Ch. 9; Villani 2009 Ch. 22; Bakry–Émery 1985; Otto–Villani 2000):

1. **Abstract `λ`-convexity → HWI → LSI → Talagrand `T_2` → Poincaré & Bobkov–Götze**:
   - `hwi_of_geodesic_convexity`:
     `H ≤ W * √I - (λ / 2) * W²` (sending `t → 0⁺` in `λ`-geodesic convexity!).
   - `lsi_of_hwi`: for `λ > 0`, `H ≤ I / (2 * λ)` (completing the square / Young).
   - `talagrand_of_lsi_flow`: **exact Otto–Villani gradient-flow proof** of `LSI(λ) ⇒ T_2(λ)`
     via monotonicity of `Φ(t) = W(t) + √(2 H(t) / λ)` along `H'(t) = -I(t)`, `W'(t) ≤ √I(t)`.
   - `poincare_of_lsi_linearization`: exact `LSI(λ) ⇒ Poincaré(λ)` (`Var ≤ Dir / λ`) via
     second-order `(1 + ε f)` linearization as `ε → 0⁺`.
   - `bobkov_gotze_subgaussian`: exact sub-Gaussian variational bound `c * m - H ≤ c² / (2 * λ)`
     from `T_2(λ)` and `1`-Lipschitz Kantorovich–Rubinstein duality (`m ≤ W`).
2. **Exact 1D Gaussian `N(m, τ²)` vs `N(0, σ²)` (`λ = 1 / σ²`) & Simultaneous Sharpness**:
   - `gaussKL`, `gaussFisher`, `gaussW2Sq`.
   - `gauss_hwi`, `gauss_lsi`, `gauss_talagrand`: all three hold for **all** `σ, τ > 0`, `m ∈ ℝ`.
   - `gauss_simultaneous_sharpness`: at `τ = σ`, **all three** hold with **exact equality**!
3. **Laplace heavy-tail counterexample (`laplace_fails_lsi`)**:
   - For the 1D symmetric Laplace measure with exponential tilt `μ_c`, `H(μ_c | ν) / I(μ_c | ν)`
     diverges to `+∞` as `c → 1⁻`, proving **no** `λ > 0` satisfies `LSI(λ)`!

## References
* Missing keys for integrator: `ottovillani2000`, `bakryemery1985`.
-/

@[expose] public section

open Filter Topology

namespace OptimizationDynamics.Transport.OttoVillani

/-! ### Part 1: Abstract Otto–Villani chain (HWI → LSI → `T_2` → Poincaré & Bobkov–Götze) -/

/-- **Otto–Villani HWI inequality from `λ`-geodesic convexity**:
if `h : ℝ → ℝ` satisfies `h(0) = H`, `h(1) = 0`, `λ`-convexity
`h(t) + (λ/2) t (1 - t) W² ≤ (1 - t) h(0) + t h(1)` on `(0, 1]`, and the initial slope lower bound
`h(t) - h(0) ≥ - t * W * √I` on `(0, 1]`, then
**`H ≤ W * √I - (λ / 2) * W²`**! -/
@[main_result, folklore]
theorem hwi_of_geodesic_convexity {H W I lam : ℝ} {h : ℝ → ℝ}
    (h0 : h 0 = H) (h1 : h 1 = 0)
    (hconv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      h t + (lam / 2) * t * (1 - t) * W ^ 2 ≤ (1 - t) * h 0 + t * h 1)
    (hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -t * (W * Real.sqrt I) ≤ h t - h 0) :
    H ≤ W * Real.sqrt I - (lam / 2) * W ^ 2 := by
  have hineq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      H ≤ W * Real.sqrt I - (lam / 2) * (1 - t) * W ^ 2 := fun t ht ↦ by
    have hc := hconv t ht
    have hs := hslope t ht
    rw [h0, h1, mul_zero, add_zero] at hc
    rw [h0] at hs
    have hmul : t * H ≤ t * (W * Real.sqrt I - (lam / 2) * (1 - t) * W ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have htend : Tendsto (fun t : ℝ ↦ W * Real.sqrt I - (lam / 2) * (1 - t) * W ^ 2)
      (𝓝[>] 0) (𝓝 (W * Real.sqrt I - (lam / 2) * W ^ 2)) := by
    have hc : Continuous fun t : ℝ ↦ W * Real.sqrt I - (lam / 2) * (1 - t) * W ^ 2 := by
      continuity
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact hineq t ht

/-- **HWI implies Bakry–Émery Log-Sobolev Inequality (`LSI(λ)`)** for `λ > 0`:
`H ≤ W √I - (λ/2) W²` implies `H ≤ I / (2 λ)` by completing the square! -/
@[main_result, folklore]
theorem lsi_of_hwi {H W I lam : ℝ} (hlam : 0 < lam) (hI : 0 ≤ I)
    (hhwi : H ≤ W * Real.sqrt I - (lam / 2) * W ^ 2) :
    H ≤ I / (2 * lam) := by
  have hsq : 0 ≤ (Real.sqrt (lam / 2) * W - Real.sqrt I / Real.sqrt (2 * lam)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (lam / 2) ^ 2 = lam / 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (2 * lam) ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (lam / 2) * (Real.sqrt I / Real.sqrt (2 * lam)) = Real.sqrt I / 2 := by
    have hprod : Real.sqrt (lam / 2) / Real.sqrt (2 * lam) = 1 / 2 := by
      rw [← Real.sqrt_div (by positivity), show (lam / 2) / (2 * lam) = (1 / 2 : ℝ) ^ 2 by
        field_simp [hlam.ne'], Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (lam / 2) * (Real.sqrt I / Real.sqrt (2 * lam))
        = (Real.sqrt (lam / 2) / Real.sqrt (2 * lam)) * Real.sqrt I := by ring
      _ = (1 / 2 : ℝ) * Real.sqrt I := by rw [hprod]
      _ = Real.sqrt I / 2 := by ring
  have hexp : (Real.sqrt (lam / 2) * W - Real.sqrt I / Real.sqrt (2 * lam)) ^ 2 =
      (lam / 2) * W ^ 2 - W * Real.sqrt I + I / (2 * lam) := by
    calc (Real.sqrt (lam / 2) * W - Real.sqrt I / Real.sqrt (2 * lam)) ^ 2
        = Real.sqrt (lam / 2) ^ 2 * W ^ 2 -
            2 * W * (Real.sqrt (lam / 2) * (Real.sqrt I / Real.sqrt (2 * lam))) +
            Real.sqrt I ^ 2 / Real.sqrt (2 * lam) ^ 2 := by ring
      _ = (lam / 2) * W ^ 2 - W * Real.sqrt I + I / (2 * lam) := by
            rw [h1, h2, h3, Real.sq_sqrt hI]; ring
  linarith

/-- **Otto–Villani (2000) Theorem 1: `LSI(λ) ⇒ Talagrand T_2(λ)` via gradient-flow Lyapunov**:
along any differentiable trajectory `t ↦ (H t, W t)` on `[0, T]` with `W 0 = 0`, `H t > 0`,
`H'(t) = -I(t)`, `W'(t) ≤ √I(t)`, and `LSI(λ)` (`2 λ H(t) ≤ I(t)`), the Lyapunov function
`Φ(t) = W(t) + √(2 H(t) / λ)` is nonincreasing, yielding
**`W(T) ≤ √(2 H(0) / λ)`** (equivalently `W(T)² ≤ (2 / λ) * H(0)`)! -/
@[main_result, folklore]
theorem talagrand_of_lsi_flow {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    {H W I : ℝ → ℝ}
    (hW0 : W 0 = 0) (hWT_nn : 0 ≤ W T)
    (hHpos : ∀ t ∈ Set.Icc 0 T, 0 < H t)
    (hI_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ I t)
    (hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt H (-I t) t)
    (hW_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt W (deriv W t) t)
    (hW_speed : ∀ t ∈ Set.Icc 0 T, deriv W t ≤ Real.sqrt (I t))
    (hLSI : ∀ t ∈ Set.Icc 0 T, 2 * lam * H t ≤ I t) :
    W T ^ 2 ≤ (2 / lam) * H 0 := by
  let Φ : ℝ → ℝ := fun t ↦ W t + Real.sqrt (2 * H t / lam)
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt Φ (deriv W t - I t / (lam * Real.sqrt (2 * H t / lam))) t := fun t ht ↦ by
    have hpos : 0 < 2 * H t / lam := div_pos (mul_pos two_pos (hHpos t ht)) hlam
    have hsq_pos : 0 < Real.sqrt (2 * H t / lam) := Real.sqrt_pos.mpr hpos
    have hlin : HasDerivAt (fun s ↦ 2 * H s / lam) (-(2 * I t / lam)) t := by
      have := ((hH_deriv t ht).const_mul 2).div_const lam
      refine this.congr_deriv ?_; ring
    have heq : ∀ᶠ s in 𝓝 t, Real.sqrt (2 * H s / lam) = (2 * H s / lam) ^ (1 / 2 : ℝ) :=
      Eventually.of_forall fun s ↦ Real.sqrt_eq_rpow _
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * H s / lam))
        (-I t / (lam * Real.sqrt (2 * H t / lam))) t := by
      have hr := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')).comp t hlin
      refine (hr.congr_of_eventuallyEq heq).congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
        ← Real.sqrt_eq_rpow]
      field_simp [hlam.ne', hsq_pos.ne']
    exact ((hW_deriv t ht).add hsqrt).congr_deriv (by ring)
  have hanti : AntitoneOn Φ (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hΦ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hΦ_deriv t ht').deriv]
        have hsq_pos : 0 < Real.sqrt (2 * H t / lam) :=
          Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (hHpos t ht')) hlam)
        have hlsi := hLSI t ht'
        have hbound : Real.sqrt (I t) ≤ I t / (lam * Real.sqrt (2 * H t / lam)) := by
          rw [le_div_iff₀ (mul_pos hlam hsq_pos)]
          have hsq_le : (Real.sqrt (I t) * (lam * Real.sqrt (2 * H t / lam))) ^ 2 ≤ I t ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (hI_nn t ht'),
              Real.sq_sqrt (div_pos (mul_pos two_pos (hHpos t ht')) hlam).le]
            have : I t * (lam ^ 2 * (2 * H t / lam)) = I t * (2 * lam * H t) := by
              field_simp [hlam.ne']
            rw [this]; nlinarith [hI_nn t ht']
          exact le_of_sq_le_sq hsq_le (hI_nn t ht')
        linarith [hW_speed t ht']
  have hΦ_le : Φ T ≤ Φ 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hWT_le : W T ≤ Real.sqrt (2 * H 0 / lam) := by
    have hnn : 0 ≤ Real.sqrt (2 * H T / lam) := Real.sqrt_nonneg _
    dsimp [Φ] at hΦ_le; rw [hW0, zero_add] at hΦ_le; linarith
  have hsq_final := pow_le_pow_left₀ hWT_nn hWT_le 2
  rw [Real.sq_sqrt (div_pos (mul_pos two_pos (hHpos 0 ⟨le_rfl, hT⟩)) hlam).le] at hsq_final
  linarith [show 2 * H 0 / lam = (2 / lam) * H 0 by ring]

/-- **Exact `LSI(λ) ⇒ Poincaré(λ)` linearization**:
if `H(ε) ≤ I(ε) / (2 λ)` for all `ε > 0`, with `H(ε) / ε² → Var / 2` and `I(ε) / ε² → Dir` as
`ε → 0⁺`, then **`Var ≤ Dir / λ`**! -/
@[main_result, folklore]
theorem poincare_of_lsi_linearization {lam Var Dir : ℝ} (_hlam : 0 < lam)
    {H I : ℝ → ℝ}
    (hLSI : ∀ ε > 0, H ε ≤ I ε / (2 * lam))
    (hH : Tendsto (fun ε : ℝ ↦ H ε / ε ^ 2) (𝓝[>] 0) (𝓝 (Var / 2)))
    (hI : Tendsto (fun ε : ℝ ↦ I ε / ε ^ 2) (𝓝[>] 0) (𝓝 Dir)) :
    Var ≤ Dir / lam := by
  have hI' : Tendsto (fun ε : ℝ ↦ (I ε / ε ^ 2) / (2 * lam)) (𝓝[>] 0) (𝓝 (Dir / (2 * lam))) :=
    hI.div_const (2 * lam)
  have hle : Var / 2 ≤ Dir / (2 * lam) := by
    refine le_of_tendsto_of_tendsto hH hI' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    calc H ε / ε ^ 2 ≤ (I ε / (2 * lam)) / ε ^ 2 :=
            div_le_div_of_nonneg_right (hLSI ε hε) hε2.le
      _ = (I ε / ε ^ 2) / (2 * lam) := by ring
  have : Dir / (2 * lam) = (Dir / lam) / 2 := by ring
  linarith

/-- **Sub-Gaussian Bobkov–Götze variational bound from `T_2(λ)`**:
if `|m| ≤ W` (`1`-Lipschitz Kantorovich–Rubinstein duality) and `W² ≤ (2 / λ) H` (`T_2(λ)`), then
for **every** `c ∈ ℝ`, **`c * m - H ≤ c² / (2 * λ)`**! -/
@[main_result, folklore]
theorem bobkov_gotze_subgaussian {lam m W H : ℝ} (hlam : 0 < lam)
    (hm : |m| ≤ W) (hT2 : W ^ 2 ≤ (2 / lam) * H) (c : ℝ) :
    c * m - H ≤ c ^ 2 / (2 * lam) := by
  have h1 : c * m ≤ |c| * W :=
    (le_abs_self (c * m)).trans ((abs_mul c m).symm ▸
      mul_le_mul_of_nonneg_left hm (abs_nonneg c))
  have hsq : 0 ≤ (|c| / Real.sqrt (2 * lam) - Real.sqrt (lam / 2) * W) ^ 2 := sq_nonneg _
  have ha : (|c| / Real.sqrt (2 * lam)) ^ 2 = c ^ 2 / (2 * lam) := by
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hb : (Real.sqrt (lam / 2) * W) ^ 2 = (lam / 2) * W ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hab : (|c| / Real.sqrt (2 * lam)) * (Real.sqrt (lam / 2) * W) = |c| * W / 2 := by
    have hrat : Real.sqrt (lam / 2) / Real.sqrt (2 * lam) = 1 / 2 := by
      rw [← Real.sqrt_div (by positivity), show (lam / 2) / (2 * lam) = (1 / 2 : ℝ) ^ 2 by
        field_simp [hlam.ne'], Real.sqrt_sq (by norm_num)]
    calc (|c| / Real.sqrt (2 * lam)) * (Real.sqrt (lam / 2) * W)
        = |c| * W * (Real.sqrt (lam / 2) / Real.sqrt (2 * lam)) := by ring
      _ = |c| * W / 2 := by rw [hrat]; ring
  have h3 : (lam / 2) * W ^ 2 ≤ H := by
    have := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ lam / 2 by positivity)
    have heq : (lam / 2) * ((2 / lam) * H) = H := by field_simp [hlam.ne']
    linarith
  nlinarith

/-! ### Part 2: Exact 1D Gaussian HWI, Gross LSI, Talagrand `T_2`, and Sharpness -/

/-- Exact KL divergence `H(N(m, τ²) | N(0, σ²))`. -/
noncomputable def gaussKL (σ m τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (τ ^ 2 / σ ^ 2 - 1 - Real.log (τ ^ 2 / σ ^ 2) + m ^ 2 / σ ^ 2)

/-- Exact relative Fisher information `I(N(m, τ²) | N(0, σ²))`. -/
noncomputable def gaussFisher (σ m τ : ℝ) : ℝ :=
  (τ ^ 2 / σ ^ 2 - 1) ^ 2 / τ ^ 2 + m ^ 2 / σ ^ 4

/-- Exact squared Wasserstein-2 distance `W_2(N(m, τ²), N(0, σ²))²`. -/
def gaussW2Sq (σ m τ : ℝ) : ℝ := m ^ 2 + (τ - σ) ^ 2

/-- **Exact 1D Gaussian Gross Log-Sobolev Inequality** (`λ = 1 / σ²`):
`H(N(m, τ²) | N(0, σ²)) ≤ (σ² / 2) * I(N(m, τ²) | N(0, σ²))` for ALL `σ, τ > 0`, `m ∈ ℝ`! -/
@[main_result, folklore]
theorem gauss_lsi {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m : ℝ) :
    gaussKL σ m τ ≤ (σ ^ 2 / 2) * gaussFisher σ m τ := by
  unfold gaussKL gaussFisher
  have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hτ))
  rw [Real.log_div (sq_pos_of_pos hσ).ne' (sq_pos_of_pos hτ).ne',
    show Real.log (σ ^ 2) - Real.log (τ ^ 2) = -Real.log (τ ^ 2 / σ ^ 2) by
      rw [Real.log_div (sq_pos_of_pos hτ).ne' (sq_pos_of_pos hσ).ne']; ring] at hlog
  have hdiff : (σ ^ 2 / 2) * ((τ ^ 2 / σ ^ 2 - 1) ^ 2 / τ ^ 2 + m ^ 2 / σ ^ 4) -
      (1 / 2 : ℝ) * (τ ^ 2 / σ ^ 2 - 1 - Real.log (τ ^ 2 / σ ^ 2) + m ^ 2 / σ ^ 2) =
      (1 / 2 : ℝ) * (σ ^ 2 / τ ^ 2 - 1 + Real.log (τ ^ 2 / σ ^ 2)) := by
    field_simp [hσ.ne', hτ.ne']; ring
  linarith

/-- **Exact 1D Gaussian Talagrand `T_2` inequality** (`λ = 1 / σ²`):
`W_2(N(m, τ²), N(0, σ²))² ≤ 2 * σ² * H(N(m, τ²) | N(0, σ²))` for ALL `σ, τ > 0`, `m ∈ ℝ`! -/
@[main_result, folklore]
theorem gauss_talagrand {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m : ℝ) :
    gaussW2Sq σ m τ ≤ 2 * σ ^ 2 * gaussKL σ m τ := by
  unfold gaussW2Sq gaussKL
  have hlog := Real.log_le_sub_one_of_pos (div_pos hτ hσ)
  have hlog_sq : Real.log (τ ^ 2 / σ ^ 2) = 2 * Real.log (τ / σ) := by
    rw [show τ ^ 2 / σ ^ 2 = (τ / σ) ^ 2 by ring, Real.log_pow]; norm_num
  have hdiff : 2 * σ ^ 2 * ((1 / 2 : ℝ) * (τ ^ 2 / σ ^ 2 - 1 - Real.log (τ ^ 2 / σ ^ 2) +
        m ^ 2 / σ ^ 2)) - (m ^ 2 + (τ - σ) ^ 2) =
      2 * σ ^ 2 * (τ / σ - 1 - Real.log (τ / σ)) := by
    rw [hlog_sq]; field_simp [hσ.ne']; ring
  have hnn : 0 ≤ 2 * σ ^ 2 * (τ / σ - 1 - Real.log (τ / σ)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- **Exact 1D Gaussian HWI inequality** (`λ = 1 / σ²`):
`H(N(m, τ²) | N(0, σ²)) ≤ √(W_2² * I) - (1 / (2 σ²)) * W_2²` for ALL `σ, τ > 0`, `m ∈ ℝ`! -/
@[main_result, folklore]
theorem gauss_hwi {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m : ℝ) :
    gaussKL σ m τ ≤
      Real.sqrt (gaussW2Sq σ m τ * gaussFisher σ m τ) -
      (1 / (2 * σ ^ 2)) * gaussW2Sq σ m τ := by
  have hcs : |τ - σ| * (|τ ^ 2 / σ ^ 2 - 1| / τ) + m ^ 2 / σ ^ 2 ≤
      Real.sqrt (gaussW2Sq σ m τ * gaussFisher σ m τ) := by
    have hsq : (|τ - σ| * (|τ ^ 2 / σ ^ 2 - 1| / τ) + m ^ 2 / σ ^ 2) ^ 2 ≤
        gaussW2Sq σ m τ * gaussFisher σ m τ := by
      unfold gaussW2Sq gaussFisher
      have hsub : (|τ - σ| * (|τ ^ 2 / σ ^ 2 - 1| / τ) + m ^ 2 / σ ^ 2) ^ 2 ≤
          ((τ - σ) ^ 2 + m ^ 2) * ((τ ^ 2 / σ ^ 2 - 1) ^ 2 / τ ^ 2 + m ^ 2 / σ ^ 4) := by
        have hcs_id : ((τ - σ) ^ 2 + m ^ 2) * ((τ ^ 2 / σ ^ 2 - 1) ^ 2 / τ ^ 2 + m ^ 2 / σ ^ 4) -
            (|τ - σ| * (|τ ^ 2 / σ ^ 2 - 1| / τ) + m ^ 2 / σ ^ 2) ^ 2 =
            (|τ - σ| * (m / σ ^ 2) - m * (|τ ^ 2 / σ ^ 2 - 1| / τ)) ^ 2 := by
          have hs1 : |τ - σ| ^ 2 = (τ - σ) ^ 2 := sq_abs _
          have hs2 : |τ ^ 2 / σ ^ 2 - 1| ^ 2 = (τ ^ 2 / σ ^ 2 - 1) ^ 2 := sq_abs _
          rw [← hs1, ← hs2]; field_simp [hσ.ne', hτ.ne']; ring
        linarith [sq_nonneg (|τ - σ| * (m / σ ^ 2) - m * (|τ ^ 2 / σ ^ 2 - 1| / τ))]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hpart : (1 / 2 : ℝ) * (τ ^ 2 / σ ^ 2 - 1 - Real.log (τ ^ 2 / σ ^ 2)) +
      (τ - σ) ^ 2 / (2 * σ ^ 2) ≤ |τ - σ| * (|τ ^ 2 / σ ^ 2 - 1| / τ) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hσ hτ)
    have hlog_eq : -Real.log (τ ^ 2 / σ ^ 2) = 2 * Real.log (σ / τ) := by
      rw [show τ ^ 2 / σ ^ 2 = (σ / τ)⁻¹ ^ 2 by field_simp [hσ.ne', hτ.ne'],
        Real.log_pow, Real.log_inv]; norm_num
    have hprod_eq : |τ - σ| * (|τ ^ 2 / σ ^ 2 - 1| / τ) =
        (τ - σ) ^ 2 * (τ + σ) / (σ ^ 2 * τ) := by
      have hfac : τ ^ 2 / σ ^ 2 - 1 = (τ - σ) * (τ + σ) / σ ^ 2 := by
        field_simp [hσ.ne']; ring
      rw [hfac, abs_div, abs_mul, abs_of_pos (by positivity : 0 < τ + σ),
        abs_of_pos (sq_pos_of_pos hσ)]
      calc |τ - σ| * (|τ - σ| * (τ + σ) / σ ^ 2 / τ)
          = |τ - σ| ^ 2 * (τ + σ) / (σ ^ 2 * τ) := by ring
        _ = (τ - σ) ^ 2 * (τ + σ) / (σ ^ 2 * τ) := by rw [sq_abs]
    rw [hprod_eq]
    have hdiff : (τ - σ) ^ 2 * (τ + σ) / (σ ^ 2 * τ) -
        ((1 / 2 : ℝ) * (τ ^ 2 / σ ^ 2 - 1 - Real.log (τ ^ 2 / σ ^ 2)) +
          (τ - σ) ^ 2 / (2 * σ ^ 2)) =
        σ / τ - 1 - Real.log (σ / τ) := by
      rw [sub_eq_add_neg (τ ^ 2 / σ ^ 2 - 1), hlog_eq]
      field_simp [hσ.ne', hτ.ne']; ring
    linarith
  have hsum : gaussKL σ m τ + (1 / (2 * σ ^ 2)) * gaussW2Sq σ m τ =
      ((1 / 2 : ℝ) * (τ ^ 2 / σ ^ 2 - 1 - Real.log (τ ^ 2 / σ ^ 2)) +
        (τ - σ) ^ 2 / (2 * σ ^ 2)) + m ^ 2 / σ ^ 2 := by
    unfold gaussKL gaussW2Sq; field_simp [hσ.ne']; ring
  linarith

/-- **Simultaneous sharpness of HWI, Gross LSI, and Talagrand `T_2`** on shifted Gaussians
`μ = N(m, σ²)` vs `ν = N(0, σ²)`: all three inequalities become **exact equalities**! -/
@[main_result, folklore]
theorem gauss_simultaneous_sharpness {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    gaussKL σ m σ = m ^ 2 / (2 * σ ^ 2) ∧
    gaussFisher σ m σ = m ^ 2 / σ ^ 4 ∧
    gaussW2Sq σ m σ = m ^ 2 ∧
    gaussKL σ m σ = (σ ^ 2 / 2) * gaussFisher σ m σ ∧
    gaussW2Sq σ m σ = 2 * σ ^ 2 * gaussKL σ m σ ∧
    gaussKL σ m σ = Real.sqrt (gaussW2Sq σ m σ * gaussFisher σ m σ) -
      (1 / (2 * σ ^ 2)) * gaussW2Sq σ m σ := by
  have hK : gaussKL σ m σ = m ^ 2 / (2 * σ ^ 2) := by
    simp [gaussKL, div_self (sq_pos_of_pos hσ).ne']; ring
  have hF : gaussFisher σ m σ = m ^ 2 / σ ^ 4 := by
    simp [gaussFisher, div_self (sq_pos_of_pos hσ).ne']
  have hW : gaussW2Sq σ m σ = m ^ 2 := by simp [gaussW2Sq]
  refine ⟨hK, hF, hW, ?_, ?_, ?_⟩
  · rw [hK, hF]; field_simp [hσ.ne']
  · rw [hK, hW]; field_simp [hσ.ne']
  · rw [hK, hF, hW]
    have hprod : m ^ 2 * (m ^ 2 / σ ^ 4) = (m ^ 2 / σ ^ 2) ^ 2 := by
      field_simp [hσ.ne']
    rw [hprod, Real.sqrt_sq (by positivity)]; ring

/-! ### Part 3: Sharp counterexample — symmetric Laplace tail fails LSI for every `λ > 0` -/

/-- Exact KL divergence of the tilted Laplace measure `μ_c(dx) = (1 - c²) e^{cx} · ½ e^{-|x|} dx`
with respect to the standard Laplace measure `ν(dx) = ½ e^{-|x|} dx` (`0 < c < 1`). -/
noncomputable def laplaceTiltKL (c : ℝ) : ℝ :=
  2 * c ^ 2 / (1 - c ^ 2) + Real.log (1 - c ^ 2)

/-- Exact Fisher information `I(μ_c | ν) = c²` of the tilted Laplace measure. -/
def laplaceTiltFisher (c : ℝ) : ℝ := c ^ 2

/-- **Laplace heavy-tail failure of Log-Sobolev**: for EVERY `λ > 0`, there exists a tilt
`c ∈ (0, 1)` where the symmetric Laplace measure violates `LSI(λ)`:
`I(μ_c | ν) / (2 λ) < H(μ_c | ν)`! -/
@[main_result, folklore]
theorem laplace_fails_lsi {lam : ℝ} (hlam : 0 < lam) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      laplaceTiltFisher c / (2 * lam) < laplaceTiltKL c := by
  set M : ℝ := 1 / lam + 8
  have hM_pos : 0 < M := by positivity
  set ε : ℝ := min (1 / 16) (1 / M)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 16 := min_le_left _ _
  have hε_le_M : ε ≤ 1 / M := min_le_right _ _
  have hε_lt1 : ε < 1 := by linarith
  set c : ℝ := Real.sqrt (1 - ε)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_lt1 : c < 1 :=
    (Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - ε < 1)).trans_eq Real.sqrt_one
  have hc2 : c ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  refine ⟨c, ⟨hc_pos, hc_lt1⟩, ?_⟩
  unfold laplaceTiltFisher laplaceTiltKL
  rw [hc2, show 1 - (1 - ε) = ε by ring]
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsqrt_le : Real.sqrt ε ≤ 1 / 4 :=
    (Real.sqrt_le_sqrt hε_le).trans_eq (by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hlog_lb : -(2 / Real.sqrt ε) ≤ Real.log ε := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    have h2 : Real.log (Real.sqrt ε)⁻¹ = -(1 / 2 : ℝ) * Real.log ε := by
      rw [Real.log_inv, Real.log_sqrt hε_pos.le]; ring
    rw [h2, one_div] at h1
    rw [show -(2 / Real.sqrt ε) = -2 * (Real.sqrt ε)⁻¹ by ring]
    linarith
  have h2_le_inv : 2 / Real.sqrt ε ≤ 1 / (2 * ε) := by
    rw [div_le_div_iff₀ hsqrt_pos (by positivity)]
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    calc 2 * (2 * ε) = (4 * Real.sqrt ε) * Real.sqrt ε := by
          rw [mul_assoc, hsq]; ring
      _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
  have hinv_ge : M ≤ 1 / ε := by
    rw [le_div_iff₀ hε_pos]
    have := mul_le_mul_of_nonneg_left hε_le_M hM_pos.le
    rwa [mul_one_div_cancel hM_pos.ne'] at this
  have hhalf : 1 / (2 * ε) = (1 / 2 : ℝ) * (1 / ε) := by ring
  have hgap : (1 / 2 : ℝ) * M ≤ 1 / ε - 1 / (2 * ε) := by linarith
  have hM_half : 1 / (2 * lam) < (1 / 2 : ℝ) * M := by
    dsimp [M]; have : (1 / 2 : ℝ) * (1 / lam) = 1 / (2 * lam) := by ring
    linarith
  have hlhs_le : (1 - ε) / (2 * lam) ≤ 1 / (2 * lam) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2c : 1 / ε ≤ 2 * (1 - ε) / ε := by
    rw [div_le_div_iff₀ hε_pos hε_pos]; nlinarith
  linarith

end OptimizationDynamics.Transport.OttoVillani
