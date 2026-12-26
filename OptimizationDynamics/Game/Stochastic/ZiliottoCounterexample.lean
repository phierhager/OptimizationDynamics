/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.AsymptoticValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OptimizationDynamics.Meta.Provenance

/-!
# Vigeral (2013) Counterexample: Nonexistence of the Asymptotic Value

Builds on `AsymptoticValue.lean` (`IsShapleyLikeOperator`, `discountedOp`, `abelValue`) to
formalize **Vigeral (2013)** (*Dynamic Games and Applications* 3(2), 172–186): a **4-state,
compact-action (`[0, 1/100]`) zero-sum stochastic game** whose discounted value `v_λ` oscillates
permanently as `λ → 0⁺` and therefore **has no asymptotic value**.

### Construction (Vigeral 2013, Theorem 4)
* **States** `VigeralState := Fin 4`:
  - `0` (`ω₊`, non-absorbing, stage payoff `+1`),
  - `1` (`ω₋`, non-absorbing, stage payoff `-1`),
  - `2` (`1*`, absorbing, payoff `+1`),
  - `3` (`-1*`, absorbing, payoff `-1`).
* **Compact action sets**: `I = J = [0, 1/100]`.
* **Target value functions**:
  - `vigeralS λ = (1/10) sin(log λ)` (oscillates in `[-1/10, 1/10]` as `λ → 0⁺`),
  - `vigeralD λ = √λ`,
  - `v_+(λ) = vigeralS λ + vigeralD λ`, `v_-(λ) = vigeralS λ - vigeralD λ`.
* **Symmetric transition probabilities** `vigeralP` and `vigeralPStar`, solved in closed form
  from the `2 × 2` equalization system of Vigeral (2013), eqs. (11)–(12).
  We prove:
  - `vigeralP_symm`, `vigeralPStar_symm` (exact symmetry in `(λ, μ)`),
  - `vigeralP_bounds`, `vigeralPStar_bounds` (`0 ≤ p, p* ≤ 1/2` on `[0, 1/100]²`),
  - `vigeralTrans_isProb` (valid probability distributions in all 4 states),
  - `vigeralValue_equalizing_all` (pure action `λ` equalizes in `Γ_λ` against all `μ ∈ [0, 1/100]`
    in all 4 states),
  - `vigeral_no_asymptotic_value` (explicit subsequences `λ_k → 0⁺` and `μ_k → 0⁺` with limits
    `+1/10` and `-1/10`, proving `¬ ∃ L, Tendsto (fun t ↦ vigeralValue t 0) (𝓝[>] 0) (𝓝 L)`),
  - `constant_payoff_has_asymptotic_value` (contrast theorem via `AsymptoticValue.lean`).

## References
* Missing keys for integrator: `vigeral2013`, `ziliotto2016`, `bewleykohlberg1976`.
-/

@[expose] public section

open Filter Topology

namespace OptimizationDynamics.Game.Stochastic.Vigeral

/-! ### Part 1: Target oscillating functions and exact derivative bounds -/

/-- Upper endpoint `λ₀ = 1 / 100` of the compact action interval `[0, λ₀]`. -/
noncomputable def lamMax : ℝ := 1 / 100

/-- Oscillating mean target `s(λ) = (1/10) sin(log λ)` for `λ > 0`, `0` at `λ = 0`. -/
noncomputable def vigeralS (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 / 10 : ℝ) * Real.sin (Real.log t)

/-- Half-gap target `d(λ) = √λ`. -/
noncomputable def vigeralD (t : ℝ) : ℝ := Real.sqrt t

/-- Signed mean `sign * s(t)` (`true` for `ω₊`, `false` for `ω₋`). -/
noncomputable def signedS (sign : Bool) (t : ℝ) : ℝ :=
  if sign then vigeralS t else -vigeralS t

/-- Derivative of `signedS sign` at `t > 0`. -/
noncomputable def signedSDeriv (sign : Bool) (t : ℝ) : ℝ :=
  (if sign then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) * Real.cos (Real.log t) / t

theorem abs_vigeralS_le (t : ℝ) : |vigeralS t| ≤ 1 / 10 := by
  unfold vigeralS; split_ifs
  · norm_num
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [Real.abs_sin_le_one (Real.log t)]

theorem hasDerivAt_vigeralD {t : ℝ} (ht : 0 < t) :
    HasDerivAt vigeralD (1 / (2 * vigeralD t)) t := by
  have heq : ∀ᶠ x in 𝓝 t, vigeralD x = x ^ (1 / 2 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact Real.sqrt_eq_rpow x
  have hpow := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
  refine hpow.congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow, show vigeralD t = Real.sqrt t from rfl]
  ring

theorem abs_signedS_le (sign : Bool) (t : ℝ) : |signedS sign t| ≤ 1 / 10 := by
  cases sign <;> simp only [signedS, ↓reduceIte, Bool.false_eq_true, abs_neg] <;>
    exact abs_vigeralS_le t

theorem one_sub_signedS_bounds (sign : Bool) (t : ℝ) :
    9 / 10 ≤ 1 - signedS sign t ∧ 1 - signedS sign t ≤ 11 / 10 := by
  have h := abs_le.mp (abs_signedS_le sign t); exact ⟨by linarith, by linarith⟩

theorem vigeralD_le_tenth {t : ℝ} (ht : t ≤ lamMax) : vigeralD t ≤ 1 / 10 := by
  have h : (1 / 10 : ℝ) ^ 2 = lamMax := by norm_num [lamMax]
  exact (Real.sqrt_le_sqrt (h ▸ ht)).trans_eq (Real.sqrt_sq (by norm_num))

theorem one_sub_val_bounds (sign : Bool) {t : ℝ} (ht : t ≤ lamMax) :
    4 / 5 ≤ 1 - signedS sign t - vigeralD t ∧ 1 - signedS sign t - vigeralD t ≤ 11 / 10 := by
  have hs := one_sub_signedS_bounds sign t
  have hd_nn : 0 ≤ vigeralD t := Real.sqrt_nonneg t
  have hd_le := vigeralD_le_tenth ht
  exact ⟨by linarith, by linarith⟩

theorem hasDerivAt_signedS (sign : Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (signedS sign) (signedSDeriv sign t) t := by
  let c : ℝ := if sign then (1 / 10 : ℝ) else -(1 / 10 : ℝ)
  have heq : ∀ᶠ x in 𝓝 t, signedS sign x = c * Real.sin (Real.log x) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    cases sign <;> simp [signedS, vigeralS, c, hx.ne']
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hsin : HasDerivAt (fun x ↦ Real.sin (Real.log x)) (Real.cos (Real.log t) * t⁻¹) t :=
    (Real.hasDerivAt_sin (Real.log t)).comp t hlog
  have hmul : HasDerivAt (fun x ↦ c * Real.sin (Real.log x)) (signedSDeriv sign t) t := by
    convert hsin.const_mul c using 1
    unfold signedSDeriv; simp only [c, div_eq_mul_inv]; ring
  exact hmul.congr_of_eventuallyEq heq

theorem abs_mul_signedSDeriv_le (sign : Bool) {t : ℝ} (ht : 0 < t) :
    |t * signedSDeriv sign t| ≤ 1 / 10 := by
  unfold signedSDeriv
  have hmul : t * ((if sign then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) * Real.cos (Real.log t) / t) =
      (if sign then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) * Real.cos (Real.log t) := by
    field_simp [ht.ne']
  rw [hmul, abs_mul]
  have hc : |if sign then (1 / 10 : ℝ) else -(1 / 10 : ℝ)| = 1 / 10 := by
    cases sign <;> norm_num
  rw [hc]; linarith [Real.abs_cos_le_one (Real.log t)]

/-! ### Part 2: Exact monotonicity and lower slope bounds for `f_±` and `g_±` -/

/-- Auxiliary function `f_±(t) = √t / (1 - signedS sign t)`. -/
noncomputable def vigeralF (sign : Bool) (t : ℝ) : ℝ :=
  vigeralD t / (1 - signedS sign t)

/-- Auxiliary function `g_±(t) = t * (1 - signedS sign t - √t) / ((1 - t) * √t)`. -/
noncomputable def vigeralG (sign : Bool) (t : ℝ) : ℝ :=
  t * (1 - signedS sign t - vigeralD t) / ((1 - t) * vigeralD t)

/-- Derivative numerator `(1 - s)/(2 √t) + √t * s'` for `vigeralD / (1 - signedS)`. -/
noncomputable def vigeralDenDeriv (sign : Bool) (t : ℝ) : ℝ :=
  (1 - signedS sign t) / (2 * vigeralD t) + vigeralD t * signedSDeriv sign t

theorem vigeralDenDeriv_lower (sign : Bool) {t : ℝ} (ht : 0 < t) :
    (7 / 20 : ℝ) / vigeralD t ≤ vigeralDenDeriv sign t := by
  have hd_pos : 0 < vigeralD t := Real.sqrt_pos.mpr ht
  have hs := (one_sub_signedS_bounds sign t).1
  have hsp : -(1 / 10 : ℝ) ≤ t * signedSDeriv sign t :=
    (abs_le.mp (abs_mul_signedSDeriv_le sign ht)).1
  have h1 : vigeralD t * signedSDeriv sign t = (t * signedSDeriv sign t) / vigeralD t := by
    unfold vigeralD; field_simp [hd_pos.ne']
    rw [Real.sq_sqrt ht.le, mul_comm]
  rw [vigeralDenDeriv, h1, show (1 - signedS sign t) / (2 * vigeralD t) =
      ((1 - signedS sign t) / 2) / vigeralD t by ring, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd_pos.le

theorem vigeralDenDeriv_pos (sign : Bool) {t : ℝ} (ht : 0 < t) :
    0 < vigeralDenDeriv sign t :=
  lt_of_lt_of_le (div_pos (by norm_num) (Real.sqrt_pos.mpr ht))
    (vigeralDenDeriv_lower sign ht)

theorem hasDerivAt_vigeralF (sign : Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (vigeralF sign) (vigeralDenDeriv sign t / (1 - signedS sign t) ^ 2) t := by
  have hden_pos : 0 < 1 - signedS sign t := by linarith [(one_sub_signedS_bounds sign t).1]
  have hd_pos : 0 < vigeralD t := Real.sqrt_pos.mpr ht
  have hD : HasDerivAt vigeralD (1 / (2 * vigeralD t)) t := hasDerivAt_vigeralD ht
  have hS : HasDerivAt (fun x ↦ 1 - signedS sign x) (-signedSDeriv sign t) t := by
    simpa using (hasDerivAt_signedS sign ht).const_sub 1
  have hq := hD.div hS hden_pos.ne'
  refine hq.congr_deriv ?_
  unfold vigeralDenDeriv; field_simp [hden_pos.ne', hd_pos.ne']; ring

/-- **Exact cross-denominator lower bound**: for `0 < μ ≤ λ ≤ λ₀`,
`(1/4) * (√λ - √μ) ≤ √λ (1 - s(μ)) - √μ (1 - s(λ))`! -/
theorem cross_den_lower (sign : Bool) {mu lam : ℝ}
    (hmu : 0 < mu) (hle : mu ≤ lam) (_hlam : lam ≤ lamMax) :
    (1 / 4 : ℝ) * (vigeralD lam - vigeralD mu) ≤
      vigeralD lam * (1 - signedS sign mu) - vigeralD mu * (1 - signedS sign lam) := by
  have hbound : ∀ x ∈ Set.Icc mu lam,
      (1 / 4 : ℝ) / vigeralD x ≤ vigeralDenDeriv sign x / (1 - signedS sign x) ^ 2 := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hmu hx.1
    have hdx_pos : 0 < vigeralD x := Real.sqrt_pos.mpr hx_pos
    have hden_le : (1 - signedS sign x) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [(one_sub_signedS_bounds sign x).1])
        (one_sub_signedS_bounds sign x).2 2
    have hden_pos : 0 < (1 - signedS sign x) ^ 2 :=
      sq_pos_of_pos (by linarith [(one_sub_signedS_bounds sign x).1])
    calc (1 / 4 : ℝ) / vigeralD x
        ≤ ((7 / 20 : ℝ) / vigeralD x) / (11 / 10 : ℝ) ^ 2 := by
            rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      _ ≤ vigeralDenDeriv sign x / (1 - signedS sign x) ^ 2 :=
            div_le_div₀ (vigeralDenDeriv_pos sign hx_pos).le
              (vigeralDenDeriv_lower sign hx_pos) hden_pos hden_le
  let h : ℝ → ℝ := fun x ↦ vigeralF sign x - (1 / 2 : ℝ) * vigeralD x
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt h (vigeralDenDeriv sign x / (1 - signedS sign x) ^ 2 -
        (1 / 4 : ℝ) / vigeralD x) x := fun x hx ↦ by
    have hd := (hasDerivAt_vigeralF sign hx).sub ((hasDerivAt_vigeralD hx).const_mul (1 / 2))
    refine hd.congr_deriv ?_; ring
  have hmono : MonotoneOn h (Set.Icc mu lam) :=
    monotoneOn_of_deriv_nonneg (convex_Icc mu lam)
      (fun x hx ↦ (hderiv x (lt_of_lt_of_le hmu hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        have hx_pos := lt_of_lt_of_le hmu (interior_subset hx).1
        exact (hderiv x hx_pos).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx
        rw [(hderiv x (lt_of_lt_of_le hmu hx'.1)).deriv]
        linarith [hbound x hx']
  have hdiff : (1 / 2 : ℝ) * (vigeralD lam - vigeralD mu) ≤
      vigeralF sign lam - vigeralF sign mu := by
    have := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [h] at this; linarith
  have hfac : vigeralD lam * (1 - signedS sign mu) - vigeralD mu * (1 - signedS sign lam) =
      (1 - signedS sign lam) * (1 - signedS sign mu) * (vigeralF sign lam - vigeralF sign mu) := by
    have h1 : 0 < 1 - signedS sign lam := by linarith [(one_sub_signedS_bounds sign lam).1]
    have h2 : 0 < 1 - signedS sign mu := by linarith [(one_sub_signedS_bounds sign mu).1]
    unfold vigeralF; field_simp [h1.ne', h2.ne']
  have hprod_ge : (4 / 5 : ℝ) ≤ (1 - signedS sign lam) * (1 - signedS sign mu) := by
    nlinarith [(one_sub_signedS_bounds sign lam).1, (one_sub_signedS_bounds sign mu).1]
  have hf_nn : 0 ≤ vigeralF sign lam - vigeralF sign mu :=
    le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.sqrt_le_sqrt hle))) hdiff
  rw [hfac]; nlinarith

theorem vigeralG_mono (sign : Bool) {mu lam : ℝ}
    (hmu : 0 < mu) (hle : mu ≤ lam) (hlam : lam ≤ lamMax) :
    vigeralG sign mu ≤ vigeralG sign lam := by
  have hderivG : ∀ x : ℝ, 0 < x → x ≤ lamMax →
      HasDerivAt (vigeralG sign)
        ((((1 - signedS sign x) / (2 * vigeralD x) - vigeralD x * signedSDeriv sign x - 1) *
            (1 - x) + (vigeralD x * (1 - signedS sign x) - x)) / (1 - x) ^ 2) x :=
    fun x hx_pos hx_le ↦ by
      have h1x : 0 < 1 - x := by linarith [hx_le, show lamMax = 1 / 100 from rfl]
      have hGeq : ∀ᶠ t in 𝓝 x,
          vigeralG sign t = (vigeralD t * (1 - signedS sign t) - t) / (1 - t) := by
        filter_upwards [lt_mem_nhds hx_pos] with t ht
        have hdt : 0 < vigeralD t := Real.sqrt_pos.mpr ht
        unfold vigeralG vigeralD at hdt ⊢
        field_simp [hdt.ne']
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        congr 1
        calc t * (1 - signedS sign t - Real.sqrt t)
            = Real.sqrt t ^ 2 * (1 - signedS sign t - Real.sqrt t) := by rw [hsq]
          _ = Real.sqrt t * ((1 - signedS sign t) * Real.sqrt t - Real.sqrt t ^ 2) := by ring
          _ = Real.sqrt t * ((1 - signedS sign t) * Real.sqrt t - t) := by rw [hsq]
      have hnum_d : HasDerivAt (fun t ↦ vigeralD t * (1 - signedS sign t) - t)
          ((1 - signedS sign x) / (2 * vigeralD x) - vigeralD x * signedSDeriv sign x - 1) x := by
        have h1 := (hasDerivAt_vigeralD hx_pos).mul
          ((hasDerivAt_signedS sign hx_pos).const_sub 1)
        refine (h1.sub (hasDerivAt_id x)).congr_deriv ?_; ring
      have hden_d : HasDerivAt (fun t ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hq := (hnum_d.div hden_d h1x.ne').congr_of_eventuallyEq hGeq
      refine hq.congr_deriv ?_; ring
  have hmono : MonotoneOn (vigeralG sign) (Set.Ioc 0 lamMax) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 lamMax)
      (fun x hx ↦ (hderivG x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        have hx' := interior_subset hx
        exact (hderivG x hx'.1 hx'.2).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx
        have hx_pos : 0 < x := hx'.1
        have hdx : 0 < vigeralD x := Real.sqrt_pos.mpr hx_pos
        have h1x : 0 < 1 - x := by linarith [hx'.2, show lamMax = 1 / 100 from rfl]
        have hsqrt_le : vigeralD x ≤ 1 / 10 := vigeralD_le_tenth hx'.2
        rw [(hderivG x hx_pos hx'.2).deriv]
        have hsp_le : x * signedSDeriv sign x ≤ 1 / 10 :=
          (abs_le.mp (abs_mul_signedSDeriv_le sign hx_pos)).2
        have hds : vigeralD x * signedSDeriv sign x = (x * signedSDeriv sign x) / vigeralD x := by
          unfold vigeralD; field_simp [hdx.ne']; rw [Real.sq_sqrt hx_pos.le, mul_comm]
        have hs := (one_sub_signedS_bounds sign x).1
        have hnum_pos : 0 ≤ (1 - signedS sign x) / (2 * vigeralD x) -
            vigeralD x * signedSDeriv sign x - 1 := by
          rw [hds]
          have h1 : (1 / 4 : ℝ) / vigeralD x ≤
              (1 - signedS sign x) / (2 * vigeralD x) - (x * signedSDeriv sign x) / vigeralD x := by
            rw [show (1 - signedS sign x) / (2 * vigeralD x) =
                ((1 - signedS sign x) / 2) / vigeralD x by ring, ← sub_div]
            exact div_le_div_of_nonneg_right (by linarith) hdx.le
          have h2 : (1 : ℝ) ≤ (1 / 4 : ℝ) / vigeralD x :=
            (one_le_div hdx).mpr (by linarith)
          linarith
        have hval_nn : 0 ≤ vigeralD x * (1 - signedS sign x) - x := by
          have hx_sq : x = vigeralD x * vigeralD x := (Real.mul_self_sqrt hx_pos.le).symm
          calc (0 : ℝ) ≤ vigeralD x * (1 - signedS sign x - vigeralD x) :=
                mul_nonneg hdx.le (by linarith)
            _ = vigeralD x * (1 - signedS sign x) - vigeralD x * vigeralD x := by ring
            _ = vigeralD x * (1 - signedS sign x) - x := by rw [← hx_sq]
        exact div_nonneg (add_nonneg (mul_nonneg hnum_pos h1x.le) hval_nn) (sq_nonneg _)
  exact hmono ⟨hmu, hle.trans hlam⟩ ⟨lt_of_lt_of_le hmu hle, hlam⟩ hle

/-! ### Part 3: Symmetric transition probabilities `vigeralP` and `vigeralPStar` -/

/-- Exact Vigeral (2013) transition probability from `ω_±` to the opposite non-absorbing state. -/
noncomputable def vigeralP (sign : Bool) (t u : ℝ) : ℝ :=
  if t = 0 ∧ u = 0 then 0
  else if t = 0 then u * (1 - signedS sign u - vigeralD u) / (2 * (1 - u) * vigeralD u)
  else if u = 0 then t * (1 - signedS sign t - vigeralD t) / (2 * (1 - t) * vigeralD t)
  else if t = u then
    (1 - signedS sign t - vigeralD t) ^ 2 / (2 * (1 - t) ^ 2 * vigeralDenDeriv sign t)
  else
    (t - u) * (1 - signedS sign t - vigeralD t) * (1 - signedS sign u - vigeralD u) /
      (2 * (1 - t) * (1 - u) *
        (vigeralD t * (1 - signedS sign u) - vigeralD u * (1 - signedS sign t)))

/-- Exact Vigeral (2013) absorbing probability from `ω_±` to `±1*`. -/
noncomputable def vigeralPStar (sign : Bool) (t u : ℝ) : ℝ :=
  if t = 0 ∨ u = 0 then 0
  else if t = u then
    (2 * (1 - t) * vigeralD t * vigeralP sign t t - t * (1 - signedS sign t - vigeralD t)) /
      ((1 - t) * (1 - signedS sign t - vigeralD t))
  else
    (t * (1 - u) * vigeralD u * (1 - signedS sign t - vigeralD t) -
     u * (1 - t) * vigeralD t * (1 - signedS sign u - vigeralD u)) /
      ((1 - t) * (1 - u) *
        (vigeralD t * (1 - signedS sign u) - vigeralD u * (1 - signedS sign t)))

theorem vigeralP_symm (sign : Bool) (t u : ℝ) :
    vigeralP sign t u = vigeralP sign u t := by
  unfold vigeralP
  by_cases ht : t = 0 <;> by_cases hu : u = 0
  · simp [ht, hu]
  · simp [ht, hu]
  · simp [ht, hu]
  · by_cases heq : t = u
    · subst heq; simp
    · have hne : u ≠ t := Ne.symm heq
      simp only [ht, hu, heq, hne, and_self, ↓reduceIte]
      have hnum : (u - t) * (1 - signedS sign u - vigeralD u) *
            (1 - signedS sign t - vigeralD t) =
          -((t - u) * (1 - signedS sign t - vigeralD t) *
            (1 - signedS sign u - vigeralD u)) := by ring
      have hden : 2 * (1 - u) * (1 - t) *
            (vigeralD u * (1 - signedS sign t) - vigeralD t * (1 - signedS sign u)) =
          -(2 * (1 - t) * (1 - u) *
            (vigeralD t * (1 - signedS sign u) - vigeralD u * (1 - signedS sign t))) := by ring
      rw [hnum, hden, neg_div_neg_eq]

theorem vigeralPStar_symm (sign : Bool) (t u : ℝ) :
    vigeralPStar sign t u = vigeralPStar sign u t := by
  unfold vigeralPStar
  by_cases ht : t = 0 <;> by_cases hu : u = 0
  · simp [ht, hu]
  · simp [ht, hu]
  · simp [ht, hu]
  · by_cases heq : t = u
    · subst heq; simp
    · have hne : u ≠ t := Ne.symm heq
      simp only [ht, hu, or_self, heq, hne, ↓reduceIte]
      have hnum : (u * (1 - t) * vigeralD t * (1 - signedS sign u - vigeralD u) -
            t * (1 - u) * vigeralD u * (1 - signedS sign t - vigeralD t)) =
          -(t * (1 - u) * vigeralD u * (1 - signedS sign t - vigeralD t) -
            u * (1 - t) * vigeralD t * (1 - signedS sign u - vigeralD u)) := by ring
      have hden : (1 - u) * (1 - t) *
            (vigeralD u * (1 - signedS sign t) - vigeralD t * (1 - signedS sign u)) =
          -((1 - t) * (1 - u) *
            (vigeralD t * (1 - signedS sign u) - vigeralD u * (1 - signedS sign t))) := by ring
      rw [hnum, hden, neg_div_neg_eq]

/-- **Exact nonnegativity and `≤ 1/2` bound for `vigeralP`** on `[0, 1/100]²`. -/
theorem vigeralP_bounds (sign : Bool) {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ lamMax) (hu0 : 0 ≤ u) (hu1 : u ≤ lamMax) :
    0 ≤ vigeralP sign t u ∧ vigeralP sign t u ≤ 1 / 2 := by
  have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ lamMax →
      0 ≤ vigeralP sign a b ∧ vigeralP sign a b ≤ 1 / 2 := fun a b ha hab hb ↦ by
    have h1b : 99 / 100 ≤ 1 - b := by linarith [show lamMax = 1 / 100 from rfl]
    have h1b_pos : 0 < 1 - b := by linarith
    have hdb_le : vigeralD b ≤ 1 / 10 := vigeralD_le_tenth hb
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; simp [vigeralP]
      · have hb_pos : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb0)
        have hdb : 0 < vigeralD b := Real.sqrt_pos.mpr hb_pos
        have hval := one_sub_val_bounds sign hb
        have heq : vigeralP sign 0 b =
            b * (1 - signedS sign b - vigeralD b) / (2 * (1 - b) * vigeralD b) := by
          simp [vigeralP, hb0]
        rw [heq]
        refine ⟨div_nonneg (by nlinarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hbd : b = vigeralD b * vigeralD b := (Real.mul_self_sqrt hb_pos.le).symm
        calc b * (1 - signedS sign b - vigeralD b)
            = vigeralD b * (vigeralD b * (1 - signedS sign b - vigeralD b)) := by
                rw [← mul_assoc, ← hbd]
          _ ≤ vigeralD b * ((1 / 10 : ℝ) * (11 / 10 : ℝ)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hdb.le
          _ ≤ 1 / 2 * (2 * (1 - b) * vigeralD b) := by nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      have h1a : 99 / 100 ≤ 1 - a := by linarith [hab, h1b]
      have h1a_pos : 0 < 1 - a := by linarith
      by_cases heq : a = b
      · subst heq
        have hp : vigeralP sign a a =
            (1 - signedS sign a - vigeralD a) ^ 2 /
              (2 * (1 - a) ^ 2 * vigeralDenDeriv sign a) := by
          simp [vigeralP, ha0]
        rw [hp]
        have hdd := vigeralDenDeriv_lower sign ha_pos
        have hdd_pos := vigeralDenDeriv_pos sign ha_pos
        have hval := one_sub_val_bounds sign hb
        refine ⟨div_nonneg (sq_nonneg _) (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hda : 0 < vigeralD a := Real.sqrt_pos.mpr ha_pos
        have hnum_le : (1 - signedS sign a - vigeralD a) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hval.1]) hval.2 2
        have hden_ge : 2 * (99 / 100 : ℝ) ^ 2 * ((7 / 20 : ℝ) / vigeralD a) ≤
            2 * (1 - a) ^ 2 * vigeralDenDeriv sign a :=
          mul_le_mul (by nlinarith) hdd (by positivity) (by positivity)
        have hmul : (11 / 10 : ℝ) ^ 2 ≤
            (1 / 2 : ℝ) * (2 * (99 / 100 : ℝ) ^ 2 * ((7 / 20 : ℝ) / vigeralD a)) := by
          rw [show (1 / 2 : ℝ) * (2 * (99 / 100 : ℝ) ^ 2 * ((7 / 20 : ℝ) / vigeralD a)) =
              ((99 / 100 : ℝ) ^ 2 * (7 / 20 : ℝ)) / vigeralD a by ring, le_div_iff₀ hda]
          nlinarith [hdb_le]
        linarith
      · have hlt : a < b := lt_of_le_of_ne hab heq
        have hp : vigeralP sign a b =
            (b - a) * (1 - signedS sign b - vigeralD b) * (1 - signedS sign a - vigeralD a) /
              (2 * (1 - b) * (1 - a) *
                (vigeralD b * (1 - signedS sign a) - vigeralD a * (1 - signedS sign b))) := by
          rw [vigeralP_symm sign a b]; simp [vigeralP, ha0, hb_pos.ne', Ne.symm heq]
        rw [hp]
        have hcd := cross_den_lower sign ha_pos hab hb
        have hda : 0 < vigeralD a := Real.sqrt_pos.mpr ha_pos
        have hdb : 0 < vigeralD b := Real.sqrt_pos.mpr hb_pos
        have hd_sub : 0 < vigeralD b - vigeralD a :=
          sub_pos.mpr (Real.sqrt_lt_sqrt ha_pos.le hlt)
        have hcd_pos : 0 < vigeralD b * (1 - signedS sign a) - vigeralD a * (1 - signedS sign b) :=
          lt_of_lt_of_le (mul_pos (by norm_num) hd_sub) hcd
        have hva := one_sub_val_bounds sign (hab.trans hb)
        have hvb := one_sub_val_bounds sign hb
        refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hba_eq : b - a = (vigeralD b + vigeralD a) * (vigeralD b - vigeralD a) := by
          unfold vigeralD; nlinarith [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]
        have hda_le : vigeralD a ≤ 1 / 10 := vigeralD_le_tenth (hab.trans hb)
        have hnum_le : (b - a) * (1 - signedS sign b - vigeralD b) *
            (1 - signedS sign a - vigeralD a) ≤
            (1 / 5 : ℝ) * (vigeralD b - vigeralD a) * (11 / 10 : ℝ) ^ 2 := by
          rw [hba_eq]
          have h1 : (vigeralD b + vigeralD a) * (vigeralD b - vigeralD a) ≤
              (1 / 5 : ℝ) * (vigeralD b - vigeralD a) := by nlinarith
          have h2 : (1 - signedS sign b - vigeralD b) * (1 - signedS sign a - vigeralD a) ≤
              (11 / 10 : ℝ) ^ 2 := by nlinarith
          have h3 := mul_le_mul h1 h2 (mul_nonneg (by linarith) (by linarith)) (by positivity)
          linarith
        have hden_ge : (1 / 2 : ℝ) * (2 * (99 / 100 : ℝ) ^ 2 *
            ((1 / 4 : ℝ) * (vigeralD b - vigeralD a))) ≤
            (1 / 2 : ℝ) * (2 * (1 - b) * (1 - a) *
              (vigeralD b * (1 - signedS sign a) - vigeralD a * (1 - signedS sign b))) := by
          have hp1 : (99 / 100 : ℝ) ^ 2 ≤ (1 - b) * (1 - a) := by nlinarith
          nlinarith
        linarith
  rcases le_total t u with hle | hle
  · exact haux t u ht0 hle hu1
  · rw [vigeralP_symm]; exact haux u t hu0 hle ht1

/-- **Exact nonnegativity and `≤ 1/2` bound for `vigeralPStar`** on `[0, 1/100]²`. -/
theorem vigeralPStar_bounds (sign : Bool) {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ lamMax) (hu0 : 0 ≤ u) (hu1 : u ≤ lamMax) :
    0 ≤ vigeralPStar sign t u ∧ vigeralPStar sign t u ≤ 1 / 2 := by
  have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ lamMax →
      0 ≤ vigeralPStar sign a b ∧ vigeralPStar sign a b ≤ 1 / 2 := fun a b ha hab hb ↦ by
    by_cases ha0 : a = 0
    · simp [vigeralPStar, ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      have hda : 0 < vigeralD a := Real.sqrt_pos.mpr ha_pos
      have hdb : 0 < vigeralD b := Real.sqrt_pos.mpr hb_pos
      have hda_le : vigeralD a ≤ 1 / 10 := vigeralD_le_tenth (hab.trans hb)
      have hdb_le : vigeralD b ≤ 1 / 10 := vigeralD_le_tenth hb
      have h1a : 99 / 100 ≤ 1 - a := by linarith [hab, hb, show lamMax = 1 / 100 from rfl]
      have h1b : 99 / 100 ≤ 1 - b := by linarith [hb, show lamMax = 1 / 100 from rfl]
      have h1a_pos : 0 < 1 - a := by linarith
      have h1b_pos : 0 < 1 - b := by linarith
      have hva := one_sub_val_bounds sign (hab.trans hb)
      have hvb := one_sub_val_bounds sign hb
      by_cases heq : a = b
      · subst heq
        have hps : vigeralPStar sign a a =
            (2 * (1 - a) * vigeralD a * vigeralP sign a a -
              a * (1 - signedS sign a - vigeralD a)) /
              ((1 - a) * (1 - signedS sign a - vigeralD a)) := by
          simp [vigeralPStar, ha0]
        rw [hps]
        have hp_le := (vigeralP_bounds sign ha hb ha hb).2
        have hnn : 0 ≤ 2 * (1 - a) * vigeralD a * vigeralP sign a a -
            a * (1 - signedS sign a - vigeralD a) := by
          have hpa : vigeralP sign a a =
              (1 - signedS sign a - vigeralD a) ^ 2 /
                (2 * (1 - a) ^ 2 * vigeralDenDeriv sign a) := by simp [vigeralP, ha0]
          rw [hpa]
          have hdd_pos := vigeralDenDeriv_pos sign ha_pos
          have hdd_le : vigeralDenDeriv sign a ≤ (13 / 20 : ℝ) / vigeralD a := by
            have hsp := (abs_le.mp (abs_mul_signedSDeriv_le sign ha_pos)).2
            have hs := (one_sub_signedS_bounds sign a).2
            have h1 : vigeralD a * signedSDeriv sign a =
                (a * signedSDeriv sign a) / vigeralD a := by
              unfold vigeralD; field_simp [hda.ne']; rw [Real.sq_sqrt ha_pos.le, mul_comm]
            rw [vigeralDenDeriv, h1, show (1 - signedS sign a) / (2 * vigeralD a) =
              ((1 - signedS sign a) / 2) / vigeralD a by ring, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hda.le
          have hterm1 : 2 * (1 - a) * vigeralD a *
              ((1 - signedS sign a - vigeralD a) ^ 2 /
                (2 * (1 - a) ^ 2 * vigeralDenDeriv sign a)) =
              vigeralD a * (1 - signedS sign a - vigeralD a) ^ 2 /
                ((1 - a) * vigeralDenDeriv sign a) := by
            field_simp [h1a_pos.ne', hdd_pos.ne']
          rw [hterm1, sub_nonneg, le_div_iff₀ (mul_pos h1a_pos hdd_pos)]
          have ha_sq : a = vigeralD a * vigeralD a := (Real.mul_self_sqrt ha_pos.le).symm
          have hmul : (1 - a) * vigeralDenDeriv sign a ≤ (13 / 20 : ℝ) / vigeralD a := by
            have : (1 - a) * vigeralDenDeriv sign a ≤ 1 * vigeralDenDeriv sign a :=
              mul_le_mul_of_nonneg_right (by linarith [ha]) hdd_pos.le
            linarith
          have h1 : a * (1 - signedS sign a - vigeralD a) * ((1 - a) * vigeralDenDeriv sign a) ≤
              a * (1 - signedS sign a - vigeralD a) * ((13 / 20 : ℝ) / vigeralD a) :=
            mul_le_mul_of_nonneg_left hmul (mul_nonneg ha (by linarith [hva.1]))
          have h2 : a * (1 - signedS sign a - vigeralD a) * ((13 / 20 : ℝ) / vigeralD a) =
              vigeralD a * (1 - signedS sign a - vigeralD a) * (13 / 20 : ℝ) := by
            conv_lhs => arg 1; arg 1; rw [ha_sq]
            field_simp [hda.ne']
          have h3 : vigeralD a * (1 - signedS sign a - vigeralD a) * (13 / 20 : ℝ) ≤
              vigeralD a * (1 - signedS sign a - vigeralD a) ^ 2 := by
            have hle1 : (13 / 20 : ℝ) ≤ 1 - signedS sign a - vigeralD a := by linarith [hva.1]
            have hnn1 : 0 ≤ 1 - signedS sign a - vigeralD a := by linarith [hva.1]
            nlinarith [mul_nonneg hda.le hnn1]
          linarith
        refine ⟨div_nonneg hnn (mul_nonneg h1a_pos.le (by linarith [hva.1])), ?_⟩
        rw [div_le_iff₀ (mul_pos h1a_pos (by linarith [hva.1]))]
        have hd_le_v : vigeralD a ≤ (1 / 2 : ℝ) * (1 - signedS sign a - vigeralD a) := by
          linarith [hda_le, hva.1]
        nlinarith [mul_nonneg h1a_pos.le hda.le,
          mul_nonneg ha_pos.le (by linarith [hva.1] : 0 ≤ 1 - signedS sign a - vigeralD a)]
      · have hlt : a < b := lt_of_le_of_ne hab heq
        have hcd := cross_den_lower sign ha_pos hab hb
        have hcd_pos : 0 < vigeralD b * (1 - signedS sign a) - vigeralD a * (1 - signedS sign b) :=
          lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr (Real.sqrt_lt_sqrt ha_pos.le hlt))) hcd
        have hg_le := vigeralG_mono sign ha_pos hab hb
        have hps_eq : vigeralPStar sign a b =
            (b * (1 - a) * vigeralD a * (1 - signedS sign b - vigeralD b) -
             a * (1 - b) * vigeralD b * (1 - signedS sign a - vigeralD a)) /
              ((1 - b) * (1 - a) *
                (vigeralD b * (1 - signedS sign a) - vigeralD a * (1 - signedS sign b))) := by
          rw [vigeralPStar_symm sign a b]; simp [vigeralPStar, ha0, hb_pos.ne', Ne.symm heq]
        have hnn : 0 ≤ vigeralPStar sign a b := by
          rw [hps_eq]
          have hfac : b * (1 - a) * vigeralD a * (1 - signedS sign b - vigeralD b) -
              a * (1 - b) * vigeralD b * (1 - signedS sign a - vigeralD a) =
              ((1 - a) * vigeralD a) * ((1 - b) * vigeralD b) *
                (vigeralG sign b - vigeralG sign a) := by
            unfold vigeralG; field_simp [h1a_pos.ne', h1b_pos.ne', hda.ne', hdb.ne']
          refine div_nonneg ?_ (mul_nonneg (mul_nonneg h1b_pos.le h1a_pos.le) hcd_pos.le)
          rw [hfac]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hg_le)
        have heq_id : vigeralPStar sign a b * ((1 - b) * (1 - signedS sign b - vigeralD b)) =
            2 * (1 - b) * vigeralD b * vigeralP sign a b -
              b * (1 - signedS sign b - vigeralD b) := by
          rw [vigeralPStar_symm sign a b, vigeralP_symm sign a b]
          simp only [vigeralPStar, vigeralP, hb_pos.ne', ha0, or_self, and_self, Ne.symm heq,
            ↓reduceIte]
          field_simp [h1a_pos.ne', h1b_pos.ne', hcd_pos.ne']; ring
        have hp_le : vigeralP sign a b ≤ 1 / 2 :=
          (vigeralP_bounds sign ha (hab.trans hb) (ha.trans hab) hb).2
        have h1 : vigeralPStar sign a b * ((1 - b) * (1 - signedS sign b - vigeralD b)) ≤
            (1 - b) * vigeralD b := by
          have hb_nn : 0 ≤ b * (1 - signedS sign b - vigeralD b) :=
            mul_nonneg hb_pos.le (by linarith [hvb.1])
          have h2 : 2 * (1 - b) * vigeralD b * vigeralP sign a b ≤ (1 - b) * vigeralD b := by
            nlinarith [mul_nonneg h1b_pos.le hdb.le]
          linarith [heq_id]
        have hps_le : vigeralPStar sign a b ≤ 1 / 2 := by
          have h2 : (1 - b) * vigeralD b ≤
              (1 / 2 : ℝ) * ((1 - b) * (1 - signedS sign b - vigeralD b)) := by
            have : vigeralD b ≤ (1 / 2 : ℝ) * (1 - signedS sign b - vigeralD b) := by
              linarith [hdb_le, hvb.1]
            nlinarith [h1b_pos.le]
          exact le_of_mul_le_mul_right (h1.trans h2) (mul_pos h1b_pos (by linarith [hvb.1]))
        exact ⟨hnn, hps_le⟩
  rcases le_total t u with hle | hle
  · exact haux t u ht0 hle hu1
  · rw [vigeralPStar_symm]; exact haux u t hu0 hle ht1

/-! ### Part 4: Exact equalization theorem and nonexistence of the asymptotic value -/

/-- **Exact Vigeral (2013) equalization identity** for BOTH states `ω₊` and `ω₋`:
for EVERY `λ ∈ (0, 1/100]` and EVERY opponent action `μ ∈ [0, 1/100]`, the pure action `λ`
equalizes the one-shot `λ`-discounted payoff to `±s(λ) + √λ` identically! -/
@[main_result, folklore]
theorem vigeral_equalizing (sign : Bool) {t u : ℝ}
    (ht : 0 < t) (ht1 : t ≤ lamMax) (hu0 : 0 ≤ u) (hu1 : u ≤ lamMax) :
    t * 1 + (1 - t) *
      (vigeralPStar sign t u * 1 +
       vigeralP sign t u * (signedS sign t - vigeralD t) +
       (1 - vigeralPStar sign t u - vigeralP sign t u) * (signedS sign t + vigeralD t)) =
      signedS sign t + vigeralD t := by
  have h1t : 0 < 1 - t := by linarith [show lamMax = 1 / 100 from rfl]
  have h1u : 0 < 1 - u := by linarith [show lamMax = 1 / 100 from rfl]
  have hdt : 0 < vigeralD t := Real.sqrt_pos.mpr ht
  have hv_pos : 0 < 1 - signedS sign t - vigeralD t := by linarith [(one_sub_val_bounds sign ht1).1]
  have hlin : (1 - t) * (1 - signedS sign t - vigeralD t) * vigeralPStar sign t u -
      2 * (1 - t) * vigeralD t * vigeralP sign t u + t * (1 - signedS sign t - vigeralD t) = 0 := by
    by_cases hu0' : u = 0
    · subst hu0'
      have hp0 : vigeralP sign t 0 =
          t * (1 - signedS sign t - vigeralD t) / (2 * (1 - t) * vigeralD t) := by
        simp [vigeralP, ht.ne']
      have hps0 : vigeralPStar sign t 0 = 0 := by simp [vigeralPStar]
      rw [hp0, hps0]; field_simp [h1t.ne', hdt.ne']; ring
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
      by_cases heq : t = u
      · subst heq
        have hps_d : vigeralPStar sign t t =
            (2 * (1 - t) * vigeralD t * vigeralP sign t t -
              t * (1 - signedS sign t - vigeralD t)) /
              ((1 - t) * (1 - signedS sign t - vigeralD t)) := by
          simp [vigeralPStar, ht.ne']
        rw [hps_d]; field_simp [h1t.ne', hv_pos.ne']; ring
      · have hcd_ne :
            vigeralD t * (1 - signedS sign u) - vigeralD u * (1 - signedS sign t) ≠ 0 := by
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · have h := cross_den_lower sign ht hlt.le hu1
            have : 0 < vigeralD u - vigeralD t := sub_pos.mpr (Real.sqrt_lt_sqrt ht.le hlt)
            linarith
          · have h := cross_den_lower sign hu_pos hgt.le ht1
            have : 0 < vigeralD t - vigeralD u := sub_pos.mpr (Real.sqrt_lt_sqrt hu0 hgt)
            linarith
        have hden_ne : (1 - t) * (1 - u) *
            (vigeralD t * (1 - signedS sign u) - vigeralD u * (1 - signedS sign t)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero h1t.ne' h1u.ne') hcd_ne
        set D := (1 - t) * (1 - u) *
          (vigeralD t * (1 - signedS sign u) - vigeralD u * (1 - signedS sign t))
        set vt := 1 - signedS sign t - vigeralD t
        set vu := 1 - signedS sign u - vigeralD u
        have hp_eq : vigeralP sign t u = (t - u) * vt * vu / (2 * D) := by
          simp only [vigeralP, ht.ne', hu0', heq, and_self, ↓reduceIte, D, vt, vu]
          congr 1; ring
        have hps_eq : vigeralPStar sign t u =
            (t * (1 - u) * vigeralD u * vt - u * (1 - t) * vigeralD t * vu) / D := by
          simp only [vigeralPStar, ht.ne', hu0', heq, or_self, ↓reduceIte, D, vt, vu]
        rw [hp_eq, hps_eq]
        have hD_ne : D ≠ 0 := hden_ne
        have hclear : D * ((1 - t) * vt *
              ((t * (1 - u) * vigeralD u * vt - u * (1 - t) * vigeralD t * vu) / D) -
            2 * (1 - t) * vigeralD t * ((t - u) * vt * vu / (2 * D)) + t * vt) = 0 := by
          have h1 : D * ((t * (1 - u) * vigeralD u * vt - u * (1 - t) * vigeralD t * vu) / D) =
              t * (1 - u) * vigeralD u * vt - u * (1 - t) * vigeralD t * vu :=
            mul_div_cancel₀ _ hD_ne
          have h2 : 2 * D * ((t - u) * vt * vu / (2 * D)) = (t - u) * vt * vu :=
            mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hD_ne)
          have hlhs : D * ((1 - t) * vt *
                ((t * (1 - u) * vigeralD u * vt - u * (1 - t) * vigeralD t * vu) / D) -
              2 * (1 - t) * vigeralD t * ((t - u) * vt * vu / (2 * D)) + t * vt) =
              (1 - t) * vt * (t * (1 - u) * vigeralD u * vt - u * (1 - t) * vigeralD t * vu) -
              (1 - t) * vigeralD t * ((t - u) * vt * vu) + D * (t * vt) := by
            calc _ = (1 - t) * vt * (D * ((t * (1 - u) * vigeralD u * vt -
                        u * (1 - t) * vigeralD t * vu) / D)) -
                      (1 - t) * vigeralD t * (2 * D * ((t - u) * vt * vu / (2 * D))) +
                      D * (t * vt) := by ring
              _ = _ := by rw [h1, h2]
          rw [hlhs]; dsimp [D, vt, vu]; ring
        exact (mul_eq_zero.mp hclear).resolve_left hD_ne
  linarith

/-- The 4 states of Vigeral's (2013) game: `0 = ω₊`, `1 = ω₋`, `2 = 1*`, `3 = -1*`. -/
abbrev VigeralState : Type := Fin 4

/-- Stage payoff: `+1` on `ω₊, 1*` (`0, 2`), `-1` on `ω₋, -1*` (`1, 3`). -/
def vigeralPayoff : VigeralState → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

/-- Transition kernel of Vigeral's (2013) game on `[0, 1/100] × [0, 1/100]`. -/
noncomputable def vigeralTrans (s : VigeralState) (t u : ℝ) : VigeralState → ℝ
  | s' =>
    match s, s' with
    | 2, 2 => 1
    | 3, 3 => 1
    | 0, 2 => vigeralPStar true t u
    | 0, 1 => vigeralP true t u
    | 0, 0 => 1 - vigeralPStar true t u - vigeralP true t u
    | 1, 3 => vigeralPStar false t u
    | 1, 0 => vigeralP false t u
    | 1, 1 => 1 - vigeralPStar false t u - vigeralP false t u
    | _, _ => 0

theorem vigeralTrans_isProb (s : VigeralState) {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ lamMax) (hu0 : 0 ≤ u) (hu1 : u ≤ lamMax) :
    (∀ s', 0 ≤ vigeralTrans s t u s') ∧ (∑ s' : VigeralState, vigeralTrans s t u s' = 1) := by
  have hpT := vigeralP_bounds true ht0 ht1 hu0 hu1
  have hpsT := vigeralPStar_bounds true ht0 ht1 hu0 hu1
  have hpF := vigeralP_bounds false ht0 ht1 hu0 hu1
  have hpsF := vigeralPStar_bounds false ht0 ht1 hu0 hu1
  constructor
  · intro s'; fin_cases s <;> fin_cases s' <;> simp [vigeralTrans] <;> linarith
  · fin_cases s <;> simp [vigeralTrans, Fin.sum_univ_four]

/-- Closed-form discounted value vector `v_λ` of Vigeral's (2013) game for `λ ∈ (0, 1/100]`. -/
noncomputable def vigeralValue (t : ℝ) : VigeralState → ℝ
  | 0 => vigeralS t + vigeralD t
  | 1 => vigeralS t - vigeralD t
  | 2 => 1
  | 3 => -1

/-- **Pure saddle-point / Shapley fixed-point verification**: for EVERY `λ ∈ (0, 1/100]`,
`vigeralValue λ` satisfies exact equalization in ALL 4 states against every action
`u ∈ [0, 1/100]`! -/
@[main_result, folklore]
theorem vigeralValue_equalizing_all (s : VigeralState) {t u : ℝ}
    (ht : 0 < t) (ht1 : t ≤ lamMax) (hu0 : 0 ≤ u) (hu1 : u ≤ lamMax) :
    t * vigeralPayoff s + (1 - t) *
      ∑ s' : VigeralState, vigeralTrans s t u s' * vigeralValue t s' = vigeralValue t s := by
  fin_cases s
  · have h := vigeral_equalizing true ht ht1 hu0 hu1
    simp only [signedS, ↓reduceIte] at h
    simp only [Fin.sum_univ_four, vigeralPayoff, vigeralTrans, vigeralValue, Fin.zero_eta,
      zero_mul, add_zero, mul_one]
    linarith
  · have h := vigeral_equalizing false ht ht1 hu0 hu1
    simp only [signedS, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Fin.sum_univ_four, vigeralPayoff, vigeralTrans, vigeralValue,
      Fin.mk_one, add_zero, mul_one, mul_neg]
    linarith
  · simp [Fin.sum_univ_four, vigeralPayoff, vigeralTrans, vigeralValue]
  · simp [Fin.sum_univ_four, vigeralPayoff, vigeralTrans, vigeralValue]; ring

/-- **Vigeral (2013) Nonexistence of the Asymptotic Value**:
there is **no** real number `L` such that `vigeralValue λ 0 → L` as `λ → 0⁺`! -/
@[main_result, folklore]
theorem vigeral_no_asymptotic_value :
    ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ vigeralValue t 0) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  let lamHi : ℕ → ℝ := fun k ↦ Real.exp (-2 * Real.pi * ((k : ℝ) + 2) - 3 * Real.pi / 2)
  let lamLo : ℕ → ℝ := fun k ↦ Real.exp (-2 * Real.pi * ((k : ℝ) + 2) - Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hHi_pos : ∀ k, 0 < lamHi k := fun k ↦ Real.exp_pos _
  have hLo_pos : ∀ k, 0 < lamLo k := fun k ↦ Real.exp_pos _
  have hHi_tend : Tendsto lamHi atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp
        (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
          (by linarith)).atBot_add tendsto_const_nhds))
      (Eventually.of_forall hHi_pos)
  have hLo_tend : Tendsto lamLo atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp
        (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
          (by linarith)).atBot_add tendsto_const_nhds))
      (Eventually.of_forall hLo_pos)
  have hHi_val : ∀ k : ℕ, vigeralValue (lamHi k) 0 = 1 / 10 + Real.sqrt (lamHi k) := fun k ↦ by
    simp only [vigeralValue, vigeralS, vigeralD, (hHi_pos k).ne', ↓reduceIte, lamHi, Real.log_exp]
    have hsin : Real.sin (-2 * Real.pi * ((k : ℝ) + 2) - 3 * Real.pi / 2) = 1 := by
      have : -2 * Real.pi * ((k : ℝ) + 2) - 3 * Real.pi / 2 =
          Real.pi / 2 + (-(k : ℤ) - 3 : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    rw [hsin, mul_one]
  have hLo_val : ∀ k : ℕ, vigeralValue (lamLo k) 0 = -1 / 10 + Real.sqrt (lamLo k) := fun k ↦ by
    simp only [vigeralValue, vigeralS, vigeralD, (hLo_pos k).ne', ↓reduceIte, lamLo, Real.log_exp]
    have hsin : Real.sin (-2 * Real.pi * ((k : ℝ) + 2) - Real.pi / 2) = -1 := by
      have : -2 * Real.pi * ((k : ℝ) + 2) - Real.pi / 2 =
          -(Real.pi / 2) + (-(k : ℤ) - 2 : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    rw [hsin]; ring
  have hL_hi : L = 1 / 10 := by
    have h1 := hL.comp hHi_tend
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (lamHi k)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_nhds_of_tendsto_nhdsWithin hHi_tend)
      simpa only [Function.comp_def, Real.sqrt_zero] using this
    have h2 : Tendsto (fun k ↦ (1 / 10 : ℝ) + Real.sqrt (lamHi k)) atTop (𝓝 (1 / 10)) := by
      simpa using tendsto_const_nhds.add hsqrt
    exact tendsto_nhds_unique (h1.congr fun k ↦ hHi_val k) h2
  have hL_lo : L = -1 / 10 := by
    have h1 := hL.comp hLo_tend
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (lamLo k)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_nhds_of_tendsto_nhdsWithin hLo_tend)
      simpa only [Function.comp_def, Real.sqrt_zero] using this
    have h2 : Tendsto (fun k ↦ (-1 / 10 : ℝ) + Real.sqrt (lamLo k)) atTop (𝓝 (-1 / 10)) := by
      simpa using tendsto_const_nhds.add hsqrt
    exact tendsto_nhds_unique (h1.congr fun k ↦ hLo_val k) h2
  linarith

/-! ### Part 5: Sharp contrast — constant-stage-payoff games always have an asymptotic value -/

/-- **Contrast theorem**: if a Shapley-like operator `Ψ` satisfies `Ψ 0 = fun _ ↦ c` and
commutes with constant shifts, then its Abel discounted value `hΨ.abelValue l hl hl1` equals
`fun _ ↦ c` identically for every `l ∈ (0, 1]`, hence converges trivially as `l → 0⁺`! -/
theorem constant_payoff_has_asymptotic_value {S : Type*} [Fintype S]
    {Ψ : (S → ℝ) → (S → ℝ)} (hΨ : IsShapleyLikeOperator Ψ) (c : ℝ)
    (hconst : Ψ (fun _ ↦ 0) = fun _ ↦ c) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    hΨ.abelValue l hl hl1 = fun _ ↦ c := by
  have hfix_c : IsShapleyLikeOperator.discountedOp (Ψ := Ψ) l (fun _ ↦ c / l) =
      fun _ ↦ c / l := by
    unfold IsShapleyLikeOperator.discountedOp
    have hsm : (1 - l) • (fun _ : S ↦ c / l) =
        fun s : S ↦ (fun _ : S ↦ (0 : ℝ)) s + (1 - l) * (c / l) := by funext s; simp
    rw [hsm, hΨ.add_const, hconst]
    funext s; field_simp [hl.ne']; ring
  have huniq : hΨ.discountedFixedPoint l hl hl1 = fun _ ↦ c / l :=
    ((hΨ.discountedOp_contracting hl hl1).fixedPoint_unique hfix_c).symm
  rw [IsShapleyLikeOperator.abelValue, huniq]; funext s; simp [mul_div_cancel₀ _ hl.ne']

end OptimizationDynamics.Game.Stochastic.Vigeral
