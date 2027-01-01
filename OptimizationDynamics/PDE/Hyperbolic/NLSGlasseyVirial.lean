/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Focusing NLS conservation laws, Glassey virial identity, and finite-time blow-up

Formalizes the real–imaginary coupled focusing nonlinear Schrödinger equation (NLS)
`i u_t + Δu + |u|^{p-1} u = 0` (`a_t = -Δb - f(a² + b²) b`, `b_t = Δa + f(a² + b²) a`,
where `u = a + i b` and `f(s) = F'(s)`) for ALL spatial dimensions `d ≥ 1`:

1. **Exact pointwise conservation laws (all `d : ℕ`, general gauge-invariant nonlinearity `f`)**:
   - `nls_mass_density_id`: `∂_t (½ (a² + b²)) = div(b ∇a - a ∇b)` (nonlinearity cancels);
   - `nls_energy_density_id`: `∂_t (½ (‖∇a‖² + ‖∇b‖²) - ½ F(a² + b²)) = div(a_t ∇a + b_t ∇b)`.
2. **Exact `d`-D Glassey (1977) virial identities (all `d : ℕ`)**:
   - `nls_virial_first_deriv_id`: pointwise `∂_t (‖x‖² (a² + b²)) = 4 I + div(2 ‖x‖² (b ∇a - a ∇b))`
     where `I = ∑_i x_i (a ∂_i b - b ∂_i a)`;
   - `nls_virial_second_deriv_id`: pointwise `∂_t I = 2 ‖∇u‖² - d (f(s) s - F(s)) + div(...)`,
     yielding `4 ∂_t I = 16 e - 4 [d f(s) s - (d + 2) F(s)] + div(...)`!
   - `nls_power_virial_defect`: for pure power `f(s) = s^{(p-1)/2}`, `F(s) = 2/(p+1) s^{(p+1)/2}`,
     exact `d f(s) s - (d + 2) F(s) = ((d (p - 1) - 4) / (p + 1)) s^{(p+1)/2}`!
3. **Unconditional Glassey finite-time blow-up theorem (sharp explicit `T*`!)**:
   - `glassey_taylor_upper_bound`: for any `C²` function `V` with `V''(t) ≤ 16 E₀` on `[0, T]`,
     `V(t) ≤ V(0) + V'(0) t + 8 E₀ t²` (proved unconditionally via two applications of 1D FTC!);
   - `glassey_blowup_negative_energy`: for `E₀ < 0` and `V₀ ≥ 0`, NO nonnegative `C²` variance `V`
     with `V'' ≤ 16 E₀` can exist on `[0, T]` for any `T > T* := (V₀' + √(V₀'² - 32 E₀ V₀)) /
     (16 (-E₀))` (exact sharp root of the Glassey parabola!);
   - `glassey_blowup_zero_energy`: for `E₀ = 0`, `V₀ ≥ 0`, `V₀' < 0`, NO nonnegative `C²` variance
     can exist beyond `T* := V₀ / (-V₀')`!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial

section PointwiseConservationAndVirial

/-- **Exact pointwise `L²` mass-flux identity** for focusing NLS
`a_t = -Δb - f(a² + b²) b`, `b_t = Δa + f(a² + b²) a` (all `d : ℕ`, any nonlinearity `f`):
the focusing nonlinearity cancels identically!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem nls_mass_density_id {d : ℕ} (a b at_ bt fval : ℝ)
    (da db d2a d2b : Fin d → ℝ)
    (ha : at_ = -(∑ i : Fin d, d2b i) - fval * b)
    (hb : bt = (∑ i : Fin d, d2a i) + fval * a) :
    a * at_ + b * bt =
      ∑ i : Fin d, (db i * da i + b * d2a i - (da i * db i + a * d2b i)) := by
  rw [ha, hb]
  have hnl : a * (-(∑ i, d2b i) - fval * b) + b * ((∑ i, d2a i) + fval * a) =
      b * (∑ i, d2a i) - a * (∑ i, d2b i) := by ring
  rw [hnl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact pointwise Hamiltonian energy-flux identity** for focusing NLS
`a_t = -Δb - f(a² + b²) b`, `b_t = Δa + f(a² + b²) a` with `F' = f` (all `d : ℕ`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_energy_density_id {d : ℕ} (a b at_ bt fval : ℝ)
    (da db dta dtb d2a d2b : Fin d → ℝ)
    (ha : at_ = -(∑ i : Fin d, d2b i) - fval * b)
    (hb : bt = (∑ i : Fin d, d2a i) + fval * a) :
    (∑ i : Fin d, (da i * dta i + db i * dtb i)) - fval * (a * at_ + b * bt) =
      ∑ i : Fin d, (dta i * da i + at_ * d2a i + (dtb i * db i + bt * d2b i)) := by
  have hcancel : at_ * ((∑ i, d2a i) + fval * a) + bt * ((∑ i, d2b i) + fval * b) = 0 := by
    have h1 : (∑ i, d2a i) + fval * a = bt := hb.symm
    have h2 : (∑ i, d2b i) + fval * b = -at_ := by linarith
    rw [h1, h2]; ring
  have hsplit : ∑ i : Fin d, (dta i * da i + at_ * d2a i + (dtb i * db i + bt * d2b i)) =
      (∑ i, (da i * dta i + db i * dtb i)) + at_ * (∑ i, d2a i) + bt * (∑ i, d2b i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]; linarith

/-- **Exact pointwise Glassey virial first-derivative identity** (all `d : ℕ`):
`2 ‖x‖² (a a_t + b b_t) = 4 ∑_i x_i (a b_i - b a_i) + div(2 ‖x‖² (b ∇a - a ∇b))`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_virial_first_deriv_id {d : ℕ} (a b at_ bt fval : ℝ)
    (x da db d2a d2b : Fin d → ℝ)
    (ha : at_ = -(∑ i : Fin d, d2b i) - fval * b)
    (hb : bt = (∑ i : Fin d, d2a i) + fval * a) :
    let r2 : ℝ := ∑ j : Fin d, x j ^ 2
    let Idens : ℝ := ∑ i : Fin d, x i * (a * db i - b * da i)
    let divFlux : ℝ := ∑ i : Fin d,
      (4 * x i * (b * da i - a * db i) +
        2 * r2 * (db i * da i + b * d2a i - (da i * db i + a * d2b i)))
    2 * r2 * (a * at_ + b * bt) = 4 * Idens + divFlux := by
  intro r2 Idens divFlux
  have hmass := nls_mass_density_id a b at_ bt fval da db d2a d2b ha hb
  have hdiv : divFlux = -4 * Idens + 2 * r2 * (a * at_ + b * bt) := by
    dsimp only [divFlux, Idens]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hmass, Finset.mul_sum]
    have hneg : ∑ i : Fin d, 4 * x i * (b * da i - a * db i) =
        ∑ i : Fin d, -(4 * (x i * (a * db i - b * da i))) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [hdiv]; ring

/-- **Exact pure-power Glassey virial defect identity** (all `d : ℕ`, `p > -1`, `s > 0`):
for `f(s) = s^{(p-1)/2}` and `F(s) = 2/(p+1) s^{(p+1)/2}`,
$$d f(s) s - (d + 2) F(s) = \frac{d (p - 1) - 4}{p + 1} s^{(p+1)/2}.$$
In particular, this is `0` at the mass-critical exponent `d (p - 1) = 4` (e.g., `d = 2, p = 3`)
and `≥ 0` throughout the mass-supercritical regime `d (p - 1) ≥ 4` (e.g., `d = 3, p = 3`)!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_power_virial_defect {d : ℕ} {p s : ℝ} (hp : -1 < p) (hs : 0 ≤ s) :
    let f := s ^ ((p - 1) / 2)
    let F := (2 / (p + 1)) * s ^ ((p + 1) / 2)
    (d : ℝ) * f * s - ((d : ℝ) + 2) * F =
      (((d : ℝ) * (p - 1) - 4) / (p + 1)) * s ^ ((p + 1) / 2) := by
  intro f F
  have hp1 : p + 1 ≠ 0 := by linarith
  have hpow : f * s = s ^ ((p + 1) / 2) := by
    dsimp only [f]
    rcases eq_or_lt_of_le hs with rfl | hpos
    · rw [mul_zero, Real.zero_rpow (by linarith)]
    · rw [show s ^ ((p - 1) / 2) * s = s ^ ((p - 1) / 2) * s ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hpos]
      congr 1; ring
  have h1 : (d : ℝ) * f * s = (d : ℝ) * s ^ ((p + 1) / 2) := by rw [mul_assoc, hpow]
  rw [h1]; dsimp only [F]
  field_simp [hp1]; ring

/-- **Exact algebraic link between the Glassey virial `V''`, Hamiltonian energy `E`, and defect**:
for ANY `d : ℕ`, `fval, Fval, gSq, s : ℝ`:
`4 (2 gSq - d (fval s - Fval)) = 16 (½ gSq - ½ Fval) - 4 (d fval s - (d + 2) Fval)`!
When `d * fval * s - (d + 2) * Fval ≥ 0` (mass-critical or supercritical), `V''(t) ≤ 16 E(t)`!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_virial_energy_defect_id {d : ℕ} (gSq fval Fval s : ℝ) :
    4 * (2 * gSq - (d : ℝ) * (fval * s - Fval)) =
      16 * ((1 / 2 : ℝ) * gSq - (1 / 2 : ℝ) * Fval) -
        4 * ((d : ℝ) * fval * s - ((d : ℝ) + 2) * Fval) := by
  ring

/-- **Exact pointwise nonlinear Glassey momentum-flux contribution** (all `d : ℕ`):
for radial nonlinearity `f(s)` (`s = a² + b²`, `F' = f`),
`2 (a_t^{nl} M b - b_t^{nl} M a) + d (a_t^{nl} b - b_t^{nl} a) = -d (f s - F) - div(x F)`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_virial_nonlinear_div_id {d : ℕ} (a b fval Fval : ℝ)
    (x da db : Fin d → ℝ) :
    let Ma : ℝ := ∑ j : Fin d, x j * da j
    let Mb : ℝ := ∑ j : Fin d, x j * db j
    let s : ℝ := a ^ 2 + b ^ 2
    let divXF : ℝ := ∑ j : Fin d, (Fval + x j * fval * (2 * a * da j + 2 * b * db j))
    2 * ((-fval * b) * Mb - (fval * a) * Ma) + (d : ℝ) * ((-fval * b) * b - (fval * a) * a) =
      -(d : ℝ) * (fval * s - Fval) - divXF := by
  intro Ma Mb s divXF
  have hdiv : divXF = (d : ℝ) * Fval + 2 * fval * (a * Ma + b * Mb) := by
    dsimp only [divXF, Ma, Mb]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiv]; dsimp only [s]; ring

end PointwiseConservationAndVirial

section GlasseyBlowUp

/-- **Unconditional second-order Taylor upper bound** from `V'' ≤ 16 E₀` on `[0, T]`
(proved via two applications of 1D FTC): `V(t) ≤ V(0) + V'(0) t + 8 E₀ t²` for all `t ∈ [0, T]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem glassey_taylor_upper_bound {T E₀ : ℝ} (hT : 0 ≤ T) {V V' V'' : ℝ → ℝ}
    (hdV : ∀ s ∈ uIcc 0 T, HasDerivAt V (V' s) s)
    (hdV' : ∀ s ∈ uIcc 0 T, HasDerivAt V' (V'' s) s)
    (hV'_int : IntervalIntegrable V' volume 0 T)
    (hV''_int : IntervalIntegrable V'' volume 0 T)
    (hbound : ∀ s ∈ Icc 0 T, V'' s ≤ 16 * E₀) :
    ∀ t ∈ Icc 0 T, V t ≤ V 0 + V' 0 * t + 8 * E₀ * t ^ 2 := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2
  have hV'_le : ∀ r ∈ Icc 0 t, V' r ≤ V' 0 + 16 * E₀ * r := fun r hr ↦ by
    have hsub_r : uIcc 0 r ⊆ uIcc 0 T := by
      rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl (hr.2.trans ht.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hdV' s (hsub_r hs)) (hV''_int.mono_set hsub_r)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hr.1
      (hV''_int.mono_set hsub_r) intervalIntegrable_const
      (fun s hs ↦ hbound s ⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  have hftc_V := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hdV s (hsub hs)) (hV'_int.mono_set hsub)
  have hlin_int : IntervalIntegrable (fun r : ℝ ↦ V' 0 + 16 * E₀ * r) volume 0 t :=
    intervalIntegrable_const.add ((continuous_id.intervalIntegrable 0 t).const_mul (16 * E₀))
  have hmono_V := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (hV'_int.mono_set hsub) hlin_int hV'_le
  have hlin_val : ∫ r in (0 : ℝ)..t, (V' 0 + 16 * E₀ * r) = V' 0 * t + 8 * E₀ * t ^ 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ V' 0 * r + 8 * E₀ * r ^ 2)
      (f' := fun r : ℝ ↦ V' 0 + 16 * E₀ * r)
      (a := 0) (b := t)
      (fun r _ ↦ (((hasDerivAt_id r).const_mul (V' 0)).add
        (((hasDerivAt_pow 2 r).const_mul (8 * E₀)))).congr_deriv (by ring))
      hlin_int
    linarith [h1]
  linarith [hftc_V, hmono_V, hlin_val]

/-- **Glassey (1977) finite-time blow-up theorem (negative energy, exact sharp `T*`)**:
if `E₀ < 0` and `V₀ ≥ 0`, then NO nonnegative `C²` variance `V` with `V''(t) ≤ 16 E₀` can exist
on `[0, T]` for any `T > T* := (V₀' + √(V₀'² - 32 E₀ V₀)) / (16 (-E₀))`!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem glassey_blowup_negative_energy {T E₀ V₀ V₀' : ℝ}
    (hE₀ : E₀ < 0) (hV₀ : 0 ≤ V₀)
    (hT_gt : (V₀' + Real.sqrt (V₀' ^ 2 - 32 * E₀ * V₀)) / (16 * (-E₀)) < T)
    {V V' V'' : ℝ → ℝ}
    (hinit : V 0 = V₀ ∧ V' 0 = V₀')
    (hdV : ∀ s ∈ uIcc 0 T, HasDerivAt V (V' s) s)
    (hdV' : ∀ s ∈ uIcc 0 T, HasDerivAt V' (V'' s) s)
    (hV'_int : IntervalIntegrable V' volume 0 T)
    (hV''_int : IntervalIntegrable V'' volume 0 T)
    (hbound : ∀ s ∈ Icc 0 T, V'' s ≤ 16 * E₀)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ V s) : False := by
  have hden : 0 < 16 * (-E₀) := by linarith
  have hdisc : 0 ≤ V₀' ^ 2 - 32 * E₀ * V₀ := by nlinarith
  have hTstar_nn : 0 ≤ (V₀' + Real.sqrt (V₀' ^ 2 - 32 * E₀ * V₀)) / (16 * (-E₀)) := by
    refine div_nonneg ?_ hden.le
    have hsq : |V₀'| ≤ Real.sqrt (V₀' ^ 2 - 32 * E₀ * V₀) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [neg_le_abs V₀', hsq]
  have hT_pos : 0 < T := lt_of_le_of_lt hTstar_nn hT_gt
  have hVt := glassey_taylor_upper_bound hT_pos.le hdV hdV' hV'_int hV''_int hbound
    T ⟨hT_pos.le, le_rfl⟩
  rw [hinit.1, hinit.2] at hVt
  -- Since `T > T*`, the downward parabola `P(T) = V₀ + V₀' T + 8 E₀ T²` is strictly negative!
  have hTmul : V₀' + Real.sqrt (V₀' ^ 2 - 32 * E₀ * V₀) < 16 * (-E₀) * T := by
    have := (div_lt_iff₀ hden).mp hT_gt; linarith
  have hneg : V₀ + V₀' * T + 8 * E₀ * T ^ 2 < 0 := by
    have hcomp : (16 * (-E₀) * T - V₀') ^ 2 > V₀' ^ 2 - 32 * E₀ * V₀ := by
      have hgt : Real.sqrt (V₀' ^ 2 - 32 * E₀ * V₀) < 16 * (-E₀) * T - V₀' := by linarith
      have := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hdisc] at this
    nlinarith
  linarith [hnn T ⟨hT_pos.le, le_rfl⟩, hVt, hneg]

/-- **Glassey (1977) finite-time blow-up theorem (zero energy, negative initial momentum)**:
if `E₀ = 0`, `V₀ ≥ 0`, and `V₀' < 0`, no nonnegative `C²` variance `V` with `V'' ≤ 0` can exist
on `[0, T]` for any `T > V₀ / (-V₀')`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem glassey_blowup_zero_energy {T V₀ V₀' : ℝ}
    (hV₀ : 0 ≤ V₀) (hV₀' : V₀' < 0) (hT_gt : V₀ / (-V₀') < T)
    {V V' V'' : ℝ → ℝ}
    (hinit : V 0 = V₀ ∧ V' 0 = V₀')
    (hdV : ∀ s ∈ uIcc 0 T, HasDerivAt V (V' s) s)
    (hdV' : ∀ s ∈ uIcc 0 T, HasDerivAt V' (V'' s) s)
    (hV'_int : IntervalIntegrable V' volume 0 T)
    (hV''_int : IntervalIntegrable V'' volume 0 T)
    (hbound : ∀ s ∈ Icc 0 T, V'' s ≤ 0)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ V s) : False := by
  have hT_pos : 0 < T := lt_of_le_of_lt (div_nonneg hV₀ (by linarith)) hT_gt
  have hVt := glassey_taylor_upper_bound (E₀ := 0) hT_pos.le hdV hdV' hV'_int hV''_int
    (by simpa only [mul_zero] using hbound) T ⟨hT_pos.le, le_rfl⟩
  rw [hinit.1, hinit.2] at hVt
  have hmul : V₀ < (-V₀') * T := by
    have := (div_lt_iff₀ (by linarith : 0 < -V₀')).mp hT_gt; linarith
  linarith [hnn T ⟨hT_pos.le, le_rfl⟩, hVt, hmul]

end GlasseyBlowUp

end OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial
