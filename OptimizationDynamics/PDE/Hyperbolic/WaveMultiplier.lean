/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Komornik–Lions wave multiplier observability and exponential boundary damping

Formalizes the Lions–Komornik multiplier method for the linear wave equation (Evans §7.2,
Pazy Ch. 7):

1. **Exact 1D wave multiplier divergence identity** (`wave1D_multiplier_identity`):
   for `u_{tt} - u_{xx} = 0` and multiplier `m(x) = x - x₀`, proves pointwise that
   `∂_t (u_t m u_x) - ∂_x (m (u_t² + u_x²) / 2) = m u_x (u_{tt} - u_{xx}) - (u_t² + u_x²) / 2`.
2. **Exact 1D boundary observability inequalities**:
   - `wave1D_energy_conserved`: conservation `E(t) = E(0)` under Dirichlet BCs.
   - `wave1D_multiplier_observability_right`: one-sided Lions observability
     `2 (T - 2 L) E(0) ≤ L ∫₀ᵀ u_x(t, b)² dt` (exact sharp threshold `T > 2 L`).
   - `wave1D_multiplier_observability_two_sided`: centered-multiplier two-sided observability
     `2 (T - L) E(0) ≤ (L / 2) ∫₀ᵀ (u_x(t, b)² + u_x(t, a)²) dt` (sharp threshold `T > L`).
3. **Exact `n`-D radial wave multiplier identity** (`waveND_radial_multiplier_identity`):
   for EVERY dimension `n : ℕ` with radial field `m_i(x) = x_i - x₀_i`, proves the exact
   equipartition-augmented divergence identity yielding `-½ (|∇u|² + u_t²)` identically,
   plus the integrated boundary observability estimate (`waveND_radial_observability_bound`).
4. **Komornik exponential boundary-damping stabilization**
   (`wave1D_komornik_lyapunov_equiv`, `wave1D_boundary_damping_exp_stable`):
   for `u_{tt} - u_{xx} = 0` on `[a, b]` with `u(t, a) = 0` and dissipative feedback
   `u_t(t, b) = -k u_x(t, b)` (`k > 0`), constructs the perturbed Lyapunov functional
   `V_ε(t) = E(t) + ε ∫_a^b (x - a) u_t u_x dx` and proves uniform exponential decay
   `E(t) ≤ 3 exp(-ω t) E(0)` with explicit rate
   `ω = (2 / 3) min (1 / (2 L)) (2 k / (L (k² + 1)))`.

## References

* [evans2010]
* [pazy1983]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace OptimizationDynamics.PDE.Hyperbolic.WaveMultiplier

section OneDimMultiplier

/-- **Exact 1D wave multiplier pointwise divergence identity**:
with `m(x) = x - x₀` (`m' = 1`),
`∂_t (m u_t u_x) - ∂_x (m (u_t² + u_x²) / 2) = m u_x (u_{tt} - u_{xx}) - (u_t² + u_x²) / 2`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem wave1D_multiplier_identity (x x₀ ut ux utt uxx uxt : ℝ) :
    let m := x - x₀
    let d_t := m * (utt * ux + ut * uxt)
    let d_x := (ut ^ 2 + ux ^ 2) / 2 + m * (ut * uxt + ux * uxx)
    d_t - d_x = m * ux * (utt - uxx) - (ut ^ 2 + ux ^ 2) / 2 := by
  intro m d_t d_x
  dsimp only [d_t, d_x]
  ring

/-- **1D wave energy conservation** under homogeneous Dirichlet boundary conditions
`u_t(t, a) = u_t(t, b) = 0`: `E(t) = E(0)` for all `t ∈ [0, T]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 2" (relation := adapted)]
theorem wave1D_energy_conserved {a b T : ℝ} {u_t u_x : ℝ → ℝ → ℝ}
    (hE_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t s x ^ 2 + u_x s x ^ 2))
        (u_t t b * u_x t b - u_t t a * u_x t a) t)
    (hbc_a : ∀ t ∈ Icc 0 T, u_t t a = 0)
    (hbc_b : ∀ t ∈ Icc 0 T, u_t t b = 0) :
    ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * ∫ x in a..b, (u_t t x ^ 2 + u_x t x ^ 2) =
      (1 / 2 : ℝ) * ∫ x in a..b, (u_t 0 x ^ 2 + u_x 0 x ^ 2) := by
  let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t t x ^ 2 + u_x t x ^ 2)
  have hzero : ∀ t ∈ Icc 0 T, HasDerivAt E 0 t := fun t ht ↦ by
    have hd := hE_d t ht
    rw [hbc_a t ht, hbc_b t ht, zero_mul, zero_mul, sub_self] at hd
    exact hd
  intro t ht
  have hanti : AntitoneOn E (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hzero s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hzero s ⟨(interior_subset hs).1,
        (interior_subset hs).2.trans ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hzero s ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩).deriv])
  have hmono : MonotoneOn E (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hzero s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hzero s ⟨(interior_subset hs).1,
        (interior_subset hs).2.trans ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hzero s ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩).deriv])
  exact le_antisymm
    (hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    (hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)

/-- Elementary Cauchy–Schwarz bound for the wave multiplier momentum term:
for `|x - x₀| ≤ R` on `[a, b]`,
`|∫_a^b (x - x₀) u_t(x) u_x(x) dx| ≤ R · E` where `E = ½ ∫_a^b (u_t² + u_x²) dx`. -/
lemma wave1D_momentum_abs_le {a b x₀ R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hm : ∀ x ∈ Icc a b, |x - x₀| ≤ R)
    {ut ux : ℝ → ℝ}
    (hi_m : IntervalIntegrable (fun x ↦ (x - x₀) * (ut x * ux x)) volume a b)
    (hi_e : IntervalIntegrable (fun x ↦ ut x ^ 2 + ux x ^ 2) volume a b) :
    |∫ x in a..b, (x - x₀) * (ut x * ux x)| ≤
      R * ((1 / 2 : ℝ) * ∫ x in a..b, (ut x ^ 2 + ux x ^ 2)) := by
  have h1 : |∫ x in a..b, (x - x₀) * (ut x * ux x)| ≤
      ∫ x in a..b, |(x - x₀) * (ut x * ux x)| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun x ↦ (x - x₀) * (ut x * ux x)) hab
  have h2 : ∫ x in a..b, |(x - x₀) * (ut x * ux x)| ≤
      ∫ x in a..b, (R / 2) * (ut x ^ 2 + ux x ^ 2) := by
    refine intervalIntegral.integral_mono_on (μ := volume) hab hi_m.norm (hi_e.const_mul _)
      fun x hx ↦ ?_
    rw [abs_mul, abs_mul]
    have hcs : |ut x| * |ux x| ≤ (ut x ^ 2 + ux x ^ 2) / 2 := by
      have := sq_nonneg (|ut x| - |ux x|)
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    calc |x - x₀| * (|ut x| * |ux x|)
        ≤ R * ((ut x ^ 2 + ux x ^ 2) / 2) :=
          mul_le_mul (hm x hx) hcs (by positivity) hR
      _ = (R / 2) * (ut x ^ 2 + ux x ^ 2) := by ring
  rw [intervalIntegral.integral_const_mul] at h2
  linarith

/-- **One-sided Lions wave multiplier boundary observability** (sharp threshold `T > 2 L`):
for `u_{tt} - u_{xx} = 0` on `[a, b]` (`L = b - a`) with Dirichlet BCs `u_t(t, a) = u_t(t, b) = 0`,
`2 (T - 2 L) E(0) ≤ L ∫₀ᵀ u_x(t, b)² dt`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem wave1D_multiplier_observability_right {a b T E₀ : ℝ} (hab : a ≤ b)
    {u_t u_x : ℝ → ℝ → ℝ}
    (hE_const : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * (∫ x in a..b, (u_t t x ^ 2 + u_x t x ^ 2)) = E₀)
    (hmult_int :
      (∫ x in a..b, (x - a) * (u_t T x * u_x T x)) -
        (∫ x in a..b, (x - a) * (u_t 0 x * u_x 0 x)) -
        ((b - a) / 2) * (∫ t in (0 : ℝ)..T, u_x t b ^ 2) = -T * E₀)
    (hT : 0 ≤ T)
    (hi_m0 : IntervalIntegrable (fun x ↦ (x - a) * (u_t 0 x * u_x 0 x)) volume a b)
    (hi_mT : IntervalIntegrable (fun x ↦ (x - a) * (u_t T x * u_x T x)) volume a b)
    (hi_e0 : IntervalIntegrable (fun x ↦ u_t 0 x ^ 2 + u_x 0 x ^ 2) volume a b)
    (hi_eT : IntervalIntegrable (fun x ↦ u_t T x ^ 2 + u_x T x ^ 2) volume a b) :
    2 * (T - 2 * (b - a)) * E₀ ≤ (b - a) * ∫ t in (0 : ℝ)..T, u_x t b ^ 2 := by
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab
  have hm_bd : ∀ x ∈ Icc a b, |x - a| ≤ b - a := fun x hx ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
  have hb0 := wave1D_momentum_abs_le hab hL hm_bd hi_m0 hi_e0
  have hbT := wave1D_momentum_abs_le hab hL hm_bd hi_mT hi_eT
  rw [hE_const 0 ⟨le_rfl, hT⟩] at hb0
  rw [hE_const T ⟨hT, le_rfl⟩] at hbT
  have h0_le := (abs_le.mp hb0).2
  have hT_le := (abs_le.mp hbT).1
  linarith

/-- **Sharp two-sided Lions wave multiplier observability** (sharp threshold `T > L`):
using the centered multiplier `m(x) = x - (a + b) / 2` (`|m(x)| ≤ L / 2`), proves
`2 (T - L) E(0) ≤ (L / 2) ∫₀ᵀ (u_x(t, b)² + u_x(t, a)²) dt`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem wave1D_multiplier_observability_two_sided {a b T E₀ : ℝ} (hab : a ≤ b)
    {u_t u_x : ℝ → ℝ → ℝ}
    (hE_const : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * (∫ x in a..b, (u_t t x ^ 2 + u_x t x ^ 2)) = E₀)
    (hmult_int :
      (∫ x in a..b, (x - (a + b) / 2) * (u_t T x * u_x T x)) -
        (∫ x in a..b, (x - (a + b) / 2) * (u_t 0 x * u_x 0 x)) -
        ((b - a) / 4) * (∫ t in (0 : ℝ)..T, (u_x t b ^ 2 + u_x t a ^ 2)) = -T * E₀)
    (hT : 0 ≤ T)
    (hi_m0 : IntervalIntegrable (fun x ↦ (x - (a + b) / 2) * (u_t 0 x * u_x 0 x)) volume a b)
    (hi_mT : IntervalIntegrable (fun x ↦ (x - (a + b) / 2) * (u_t T x * u_x T x)) volume a b)
    (hi_e0 : IntervalIntegrable (fun x ↦ u_t 0 x ^ 2 + u_x 0 x ^ 2) volume a b)
    (hi_eT : IntervalIntegrable (fun x ↦ u_t T x ^ 2 + u_x T x ^ 2) volume a b) :
    2 * (T - (b - a)) * E₀ ≤ ((b - a) / 2) * ∫ t in (0 : ℝ)..T, (u_x t b ^ 2 + u_x t a ^ 2) := by
  have hR : 0 ≤ (b - a) / 2 := by linarith
  have hm_bd : ∀ x ∈ Icc a b, |x - (a + b) / 2| ≤ (b - a) / 2 := fun x hx ↦
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb0 := wave1D_momentum_abs_le hab hR hm_bd hi_m0 hi_e0
  have hbT := wave1D_momentum_abs_le hab hR hm_bd hi_mT hi_eT
  rw [hE_const 0 ⟨le_rfl, hT⟩] at hb0
  rw [hE_const T ⟨hT, le_rfl⟩] at hbT
  have h0_le := (abs_le.mp hb0).2
  have hT_le := (abs_le.mp hbT).1
  linarith

end OneDimMultiplier

section MultiDimRadialMultiplier

/-- **Exact `n`-D radial wave multiplier identity** (Lions–Komornik, arbitrary dimension `n : ℕ`):
for radial field `m_i = x_i - x₀_i`, gradient `g_i = u_{x_i}`, time derivative `ut`,
second derivatives `utt`, `g_ti = u_{t x_i}`, and Hessian `H_{ij} = u_{x_i x_j}` (`Δu = ∑ H_{ii}`),
the equipartition-augmented multiplier `M = m · ∇u + ((n - 1) / 2) u` satisfies the exact
pointwise divergence identity:
`∂_t (ut M) - div (M ∇u - ½ (|∇u|² - ut²) m) = (utt - Δu) M - ½ (|∇u|² + ut²)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem waveND_radial_multiplier_identity (n : ℕ)
    (m g g_t : Fin n → ℝ) (H : Fin n → Fin n → ℝ) (u ut utt : ℝ) :
    let mDotG := ∑ i, m i * g i
    let mDotGt := ∑ i, m i * g_t i
    let gradSq := ∑ i, g i ^ 2
    let lap := ∑ i, H i i
    let M := mDotG + (((n : ℝ) - 1) / 2) * u
    let d_t := utt * M + ut * (mDotGt + (((n : ℝ) - 1) / 2) * ut)
    let cross := ∑ i, ∑ j, m j * g i * H i j
    let div_Mgrad := M * lap + gradSq + cross + (((n : ℝ) - 1) / 2) * gradSq
    let div_half := ((n : ℝ) / 2) * (gradSq - ut ^ 2) + cross - ut * mDotGt
    d_t - (div_Mgrad - div_half) = (utt - lap) * M - (gradSq + ut ^ 2) / 2 := by
  intro mDotG mDotGt gradSq lap M d_t cross div_Mgrad div_half
  dsimp only [d_t, div_Mgrad, div_half]
  ring

/-- **Integrated `n`-D radial wave boundary observability inequality**:
if the integrated multiplier identity gives `T E₀ = B_Γ - (M_T - M_0)` with momentum bound
`|M_t| ≤ C_M E₀` and boundary flux bound `B_Γ ≤ C_Γ I_Γ`, then
`(T - 2 C_M) E₀ ≤ C_Γ I_Γ`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem waveND_radial_observability_bound {T E₀ M₀ MT BΓ C_M C_Γ I_Γ : ℝ}
    (hident : MT - M₀ - BΓ = -T * E₀)
    (hM0 : |M₀| ≤ C_M * E₀) (hMT : |MT| ≤ C_M * E₀)
    (hB : BΓ ≤ C_Γ * I_Γ) :
    (T - 2 * C_M) * E₀ ≤ C_Γ * I_Γ := by
  have h0 := (abs_le.mp hM0).2
  have hT := (abs_le.mp hMT).1
  linarith

end MultiDimRadialMultiplier

section BoundaryDamping

/-- **Komornik Lyapunov equivalence** for `V_ε(t) = E(t) + ε ∫_a^b (x - a) u_t u_x dx`
(`L = b - a ≥ 0`, `ε ≥ 0`): `(1 - L ε) E ≤ V_ε ≤ (1 + L ε) E`. -/
lemma wave1D_komornik_lyapunov_equiv {a b ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    {ut ux : ℝ → ℝ}
    (hi_m : IntervalIntegrable (fun x ↦ (x - a) * (ut x * ux x)) volume a b)
    (hi_e : IntervalIntegrable (fun x ↦ ut x ^ 2 + ux x ^ 2) volume a b) :
    let E := (1 / 2 : ℝ) * ∫ x in a..b, (ut x ^ 2 + ux x ^ 2)
    let V := E + ε * ∫ x in a..b, (x - a) * (ut x * ux x)
    (1 - (b - a) * ε) * E ≤ V ∧ V ≤ (1 + (b - a) * ε) * E := by
  intro E V
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab
  have hm_bd : ∀ x ∈ Icc a b, |x - a| ≤ b - a := fun x hx ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
  have hb := wave1D_momentum_abs_le hab hL hm_bd hi_m hi_e
  have h1 := (abs_le.mp hb).1
  have h2 := (abs_le.mp hb).2
  constructor
  · dsimp only [V, E]; nlinarith
  · dsimp only [V, E]; nlinarith

/-- **Komornik exponential boundary-damping stabilization of the 1D wave equation**:
for `u_{tt} - u_{xx} = 0` on `[a, b]` (`L = b - a > 0`) with left Dirichlet BC `u(t, a) = 0`
and right dissipative boundary feedback `u_t(t, b) = -k u_x(t, b)` (`k > 0`), the wave energy
`E(t) = ½ ∫_a^b (u_t² + u_x²) dx` decays uniformly exponentially:
`E(t) ≤ 3 exp(-ω t) E(0)` with explicit decay rate
`ω = (2 / 3) min (1 / (2 L)) (2 k / (L (k² + 1)))`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem wave1D_boundary_damping_exp_stable {a b k T : ℝ}
    (hab : a < b) (hk : 0 < k) (hT : 0 ≤ T)
    {u_t u_x : ℝ → ℝ → ℝ}
    (hbc_a : ∀ t ∈ Icc 0 T, u_t t a = 0)
    (hbc_b : ∀ t ∈ Icc 0 T, u_t t b = -k * u_x t b)
    (hi_m : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun x ↦ (x - a) * (u_t t x * u_x t x)) volume a b)
    (hi_e : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun x ↦ u_t t x ^ 2 + u_x t x ^ 2) volume a b)
    (hE_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t s x ^ 2 + u_x s x ^ 2))
        (u_t t b * u_x t b - u_t t a * u_x t a) t)
    (hM_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ∫ x in a..b, (x - a) * (u_t s x * u_x s x))
        (((b - a) / 2) * (u_t t b ^ 2 + u_x t b ^ 2) -
          (1 / 2 : ℝ) * ∫ x in a..b, (u_t t x ^ 2 + u_x t x ^ 2)) t) :
    let L := b - a
    let ε := min (1 / (2 * L)) (2 * k / (L * (k ^ 2 + 1)))
    let ω := (2 / 3 : ℝ) * ε
    let E := fun t ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t t x ^ 2 + u_x t x ^ 2)
    E T ≤ 3 * Real.exp (-ω * T) * E 0 := by
  intro L ε ω E
  have hL : 0 < L := sub_pos.mpr hab
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_half : L * ε ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_left (1 / (2 * L)) (2 * k / (L * (k ^ 2 + 1)))) hL.le
    calc L * ε ≤ L * (1 / (2 * L)) := h1
      _ = 1 / 2 := by field_simp [hL.ne']
  have hε_damp : ε * (L / 2) * (k ^ 2 + 1) ≤ k := by
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_right (1 / (2 * L)) (2 * k / (L * (k ^ 2 + 1))))
      (show 0 ≤ (L / 2) * (k ^ 2 + 1) by positivity)
    calc ε * (L / 2) * (k ^ 2 + 1)
        = ε * ((L / 2) * (k ^ 2 + 1)) := by ring
      _ ≤ (2 * k / (L * (k ^ 2 + 1))) * ((L / 2) * (k ^ 2 + 1)) := h1
      _ = k := by field_simp [hL.ne', show k ^ 2 + 1 ≠ 0 by positivity]
  have hω_pos : 0 < ω := by positivity
  let V : ℝ → ℝ := fun t ↦ E t + ε * ∫ x in a..b, (x - a) * (u_t t x * u_x t x)
  have hV_eq : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * E t ≤ V t ∧ V t ≤ (3 / 2 : ℝ) * E t := fun t ht ↦ by
    have h := wave1D_komornik_lyapunov_equiv hab.le hε_pos.le (hi_m t ht) (hi_e t ht)
    dsimp only at h
    have hE_nn : 0 ≤ E t :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity)
    dsimp only [V, E] at h hE_nn ⊢
    dsimp only [L] at hε_half
    exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have hV_d : ∀ t ∈ Icc 0 T,
      HasDerivAt V (-k * u_x t b ^ 2 +
        ε * (((b - a) / 2) * (k ^ 2 + 1) * u_x t b ^ 2 - E t)) t := fun t ht ↦ by
    have hd := (hE_d t ht).add ((hM_d t ht).const_mul ε)
    refine hd.congr_deriv ?_
    rw [hbc_a t ht, hbc_b t ht]
    dsimp only [E]; ring
  let g : ℝ → ℝ := fun t ↦ Real.exp (ω * t) * V t
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (ω * t) * (ω * V t +
        (-k * u_x t b ^ 2 + ε * (((b - a) / 2) * (k ^ 2 + 1) * u_x t b ^ 2 - E t)))) t :=
    fun t ht ↦ by
      have he : HasDerivAt (fun s ↦ Real.exp (ω * s)) (ω * Real.exp (ω * t)) t :=
        ((Real.hasDerivAt_exp (ω * t)).comp t
          ((hasDerivAt_id' t).const_mul ω)).congr_deriv (by ring)
      exact (he.mul (hV_d t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_mem := interior_subset ht
        rw [(hg_d t ht_mem).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hbdry : (-k + ε * (L / 2) * (k ^ 2 + 1)) * u_x t b ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        have hbulk : ω * V t - ε * E t ≤ 0 := by
          have hv := (hV_eq t ht_mem).2
          dsimp only [ω]
          nlinarith
        dsimp only [L] at hbdry
        linarith)
  have hle : g T ≤ g 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hvT := (hV_eq T ⟨hT, le_rfl⟩).1
  have hv0 := (hV_eq 0 ⟨le_rfl, hT⟩).2
  have hexp_inv : Real.exp (-ω * T) * Real.exp (ω * T) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hVT : V T ≤ Real.exp (-ω * T) * V 0 := by
    calc V T = Real.exp (-ω * T) * (Real.exp (ω * T) * V T) := by
          rw [← mul_assoc, hexp_inv, one_mul]
      _ ≤ Real.exp (-ω * T) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  calc E T ≤ 2 * V T := by linarith
    _ ≤ 2 * (Real.exp (-ω * T) * V 0) := by linarith
    _ ≤ 2 * (Real.exp (-ω * T) * ((3 / 2 : ℝ) * E 0)) := by
        have := mul_le_mul_of_nonneg_left hv0 (Real.exp_pos (-ω * T)).le
        linarith
    _ = 3 * Real.exp (-ω * T) * E 0 := by ring

end BoundaryDamping

end OptimizationDynamics.PDE.Hyperbolic.WaveMultiplier
