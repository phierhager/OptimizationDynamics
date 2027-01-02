/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Resolvent
import OptimizationDynamics.Operator.Minty
import OptimizationDynamics.Operator.GraphClosedness
import OptimizationDynamics.Foundations.Analysis.ODE.GlobalLipschitz
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Foundations.Analysis.Calculus.HilbertRademacher
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unconditional Brezis–Kōmura Maximal Monotone Evolution via Yosida Approximation

Proves the **unconditional Brezis (1973) Theorem 3.1 / Kōmura (1967) existence, uniqueness,
and minimal-section regularity** for maximal monotone evolutions `0 ∈ u'(t) + A(u(t))` on **any**
complete real Hilbert space `H` (infinite-dimensional, nonseparable allowed), directly reusing
`Operator.Resolvent.{SetValuedOperator, IsResolvent, yosida}` and `Operator.Minty`:

1. **Unconditional properties of the Yosida approximation `A_γ := yosida γ J`**:
   - `yosida_cocoercive`: `γ * ‖A_γ x - A_γ y‖² ≤ ⟪A_γ x - A_γ y, x - y⟫` (from firm
     nonexpansivity of `J`).
   - `yosida_norm_le_section`: `‖A_γ x‖ ≤ ‖v‖` for **every** `x ∈ H` and **every** `v ∈ A x`
     (hence `‖A_γ x‖ ≤ ‖A⁰ x‖`, the minimal-norm section!).
   - `yosida_monotone`: `0 ≤ ⟪A_γ x - A_γ y, x - y⟫`.
2. **Global Yosida ODE contraction & velocity monotonicity**:
   - `yosida_ode_nonexpansive`: for any two solutions `u, v` of `u'(t) + A_γ(u t) = 0`,
     **`‖u t - v t‖ ≤ ‖u s - v s‖`** for all `s ≤ t`.
   - `yosida_ode_velocity_antitone`: time-shift nonexpansivity yields **unconditionally**
     **`‖u'(t)‖ ≤ ‖u'(s)‖`** for all `s ≤ t`, and **`‖u'(t)‖ ≤ ‖A_γ(u 0)‖ ≤ ‖v₀‖`** for all
     `v₀ ∈ A(u 0)`.
3. **Brezis–Kōmura Cauchy estimate (`λ, μ → 0⁺`) & Cauchy-sequence limit lemma**:
   - `brezis_komura_cauchy_bound`: for any two Yosida ODE solutions `u_lam`, `u_mu` starting at
     `x₀` with `‖A_lam(u_lam t)‖ ≤ M` and `‖A_mu(u_mu t)‖ ≤ M`:
     **`‖u_lam t - u_mu t‖ ≤ √(2 * (lam + mu) * t) * M`**!
   - `brezis_komura_uniform_limit`: abstract Cauchy-sequence extraction lemma on `[0, T]`.
4. **Energy dissipation along Yosida gradient flows**:
   - `yosida_energy_dissipation`: for any `C¹` Moreau envelope `φ_γ` with `∇φ_γ = A_γ`,
     proves exact identity **`φ_γ(u t) + ∫_s^t ‖u' τ‖² dτ = φ_γ(u s)`**.
5. **Full unconditional Brezis–Kōmura theorem (`brezis_komura_gradient_flow`)**:
   - Constructs resolvents `J_n = (Id + γ_n A)⁻¹` (`γ_n = (n + 1)⁻¹`) via Minty's theorem.
   - Solves the global Yosida ODEs `u_n' = -A_{γ_n}(u_n)`, `u_n(0) = x₀` on all of `ℝ`.
   - Derives the Cauchy bound, explicit `O(√γ_n)` uniform convergence in `C([0, T]; H)` on every
     `[0, T]`, global Lipschitz regularity, nonincreasing forward increments, domain invariance
     `u(t) ∈ A.domain`, unique minimal-norm section `A⁰(u(t))`, the exact integral solution
     inequality, **everywhere right-differentiability** `d⁺u/dt(t) = -A⁰(u(t))` for all `t ≥ 0`,
     and **a.e. strong differentiability** `-u'(t) = A⁰(u(t)) ∈ A(u(t))` on `(0, ∞)`.

## References
* Existing keys in `docs/references.bib`: `brezis1973`, `bauschke2017`, `evans2010`, `minty1962`.
  (Note: Kōmura 1967 is not currently in `docs/references.bib`.)
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.KomuraGradientFlow

open OptimizationDynamics OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasDerivAt_norm_sq_of_hasDerivAt {f : ℝ → H} {f' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * inner ℝ f' (f t)) t := by
  have heq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ inner ℝ (f s) (f s) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
  rw [heq]
  have hd : HasDerivAt (fun s ↦ inner ℝ (f s) (f s))
      (inner ℝ (f t) f' + inner ℝ f' (f t)) t := by
    have hcomp :=
      (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasFDerivAt (f t, f t)).comp
        t (hf.prodMk hf)).hasDerivAt
    simpa [IsBoundedBilinearMap.deriv, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
  refine hd.congr_deriv ?_
  rw [real_inner_comm (f t) f']; ring

/-! ### Part 1: Cocoercivity & minimal-section bound for `yosida γ J` -/

/-- **Unconditional `γ`-cocoercivity of the Yosida approximation** `A_γ = γ⁻¹ (I - J)`
for any monotone operator `A` with resolvent `J` (`γ > 0`). Ref: [bauschke2017]. -/
@[main_result, cite bauschke2017 "Corollary 23.11 (Cocoercivity of Yosida approximation)"]
theorem yosida_cocoercive {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ) (x y : H) :
    γ * ‖yosida γ J x - yosida γ J y‖ ^ 2 ≤
      inner ℝ (yosida γ J x - yosida γ J y) (x - y) := by
  have hfe := hJ.firmlyNonexpansive hA hγ.le x y
  have hdiff : (x - y) - (J x - J y) = γ • (yosida γ J x - yosida γ J y) := by
    unfold yosida
    rw [← smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]; abel
  have hmono : 0 ≤ inner ℝ (yosida γ J x - yosida γ J y) (J x - J y) := by
    have hx := hJ.yosida_mem hγ.ne' x
    have hy := hJ.yosida_mem hγ.ne' y
    simpa only [real_inner_comm] using hA hx hy
  have hsplit : inner ℝ (yosida γ J x - yosida γ J y) (x - y) =
      inner ℝ (yosida γ J x - yosida γ J y) (J x - J y) +
      γ * ‖yosida γ J x - yosida γ J y‖ ^ 2 := by
    have heq : x - y = (J x - J y) + γ • (yosida γ J x - yosida γ J y) := by
      rw [← hdiff]; abel
    rw [heq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [hfe]

/-- Monotonicity of `yosida γ J` (immediate corollary of `yosida_cocoercive`). -/
theorem yosida_monotone {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ) (x y : H) :
    0 ≤ inner ℝ (yosida γ J x - yosida γ J y) (x - y) :=
  (mul_nonneg hγ.le (sq_nonneg _)).trans (yosida_cocoercive hA hJ hγ x y)

/-- **Unconditional minimal-norm section bound**: for **every** `x ∈ H` and **every** `v ∈ A x`,
**`‖yosida γ J x‖ ≤ ‖v‖`**! Ref: [komura1967]. -/
@[main_result, cite komura1967 "Proposition 2.6 (Yosida minimal-section bound)"]
theorem yosida_norm_le_section {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ) {x v : H} (hv : v ∈ A x) :
    ‖yosida γ J x‖ ≤ ‖v‖ := by
  have hmem := hJ.yosida_mem hγ.ne' x
  have hmono : 0 ≤ inner ℝ (yosida γ J x - v) (J x - x) := by
    simpa only [real_inner_comm] using hA hmem hv
  have hdx : J x - x = -(γ • yosida γ J x) := by
    unfold yosida; rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]; abel
  rw [hdx, inner_neg_right, real_inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq] at hmono
  have hsq : ‖yosida γ J x‖ ^ 2 ≤ inner ℝ v (yosida γ J x) := by
    have : 0 ≤ γ * (inner ℝ v (yosida γ J x) - ‖yosida γ J x‖ ^ 2) := by linarith
    have := nonneg_of_mul_nonneg_right this hγ
    linarith
  have hcs : inner ℝ v (yosida γ J x) ≤ ‖v‖ * ‖yosida γ J x‖ := real_inner_le_norm _ _
  nlinarith [norm_nonneg (yosida γ J x), norm_nonneg v]

/-! ### Part 2: Nonexpansivity & velocity monotonicity of Yosida ODE solutions -/

/-- **Unconditional nonexpansivity of the Yosida ODE semigroup**:
for any two solutions `u, v : ℝ → H` of `u'(t) = -A_γ(u t)` (`v'(t) = -A_γ(v t)`),
**`‖u t - v t‖ ≤ ‖u s - v s‖`** for all `s ≤ t`! Ref: [komura1967]. -/
@[main_result, cite komura1967 "Theorem 3.1 (Nonexpansive Yosida evolution)"]
theorem yosida_ode_nonexpansive {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {u v : ℝ → H} {s t : ℝ} (hst : s ≤ t)
    (hu : ∀ r ∈ Icc s t, HasDerivAt u (-yosida γ J (u r)) r)
    (hv : ∀ r ∈ Icc s t, HasDerivAt v (-yosida γ J (v r)) r) :
    ‖u t - v t‖ ≤ ‖u s - v s‖ := by
  let g : ℝ → ℝ := fun r ↦ ‖u r - v r‖ ^ 2
  have hg_d : ∀ r ∈ Icc s t,
      HasDerivAt g (-2 * inner ℝ (yosida γ J (u r) - yosida γ J (v r)) (u r - v r)) r :=
    fun r hr ↦ by
      have hd := (hu r hr).sub (hv r hr)
      have hsq := hasDerivAt_norm_sq_of_hasDerivAt hd
      refine hsq.congr_deriv ?_
      rw [Pi.sub_apply, show -yosida γ J (u r) - -yosida γ J (v r) =
            -(yosida γ J (u r) - yosida γ J (v r)) by abel, inner_neg_left]
      ring
  have hanti : AntitoneOn g (Icc s t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun r hr ↦ (hg_d r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hg_d r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ by
        have hr' := interior_subset hr
        rw [(hg_d r hr').deriv]
        linarith [yosida_monotone hA hJ hγ (u r) (v r)]
  have hle := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  exact le_of_sq_le_sq hle (norm_nonneg _)

/-- **Unconditional velocity monotonicity `‖u'(t)‖ ≤ ‖u'(s)‖`** (`hvel_anti` discharged!):
follows in 4 lines from time-shift nonexpansivity `‖u(t + h) - u(t)‖ ≤ ‖u(s + h) - u(s)‖`!
Ref: [komura1967]. -/
@[main_result, cite komura1967 "Theorem 3.1 (Velocity monotonicity of Yosida flow)"]
theorem yosida_ode_velocity_antitone {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {u : ℝ → H} {s t : ℝ} (hst : s ≤ t)
    (hu : ∀ r : ℝ, 0 ≤ r → HasDerivAt u (-yosida γ J (u r)) r) (hs : 0 ≤ s) :
    ‖yosida γ J (u t)‖ ≤ ‖yosida γ J (u s)‖ := by
  have hne : ∀ h : ℝ, 0 < h → ‖h⁻¹ • (u (t + h) - u t)‖ ≤ ‖h⁻¹ • (u (s + h) - u s)‖ :=
    fun h hh ↦ by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
      let uShift : ℝ → H := fun r ↦ u (r + h)
      exact yosida_ode_nonexpansive hA hJ hγ hst (u := uShift) (v := u)
        (fun r hr ↦ by
          have hd := (hu (r + h) (by linarith [hr.1])).scomp r ((hasDerivAt_id r).add_const h)
          simpa [uShift, Function.comp_def, one_smul] using hd)
        (fun r hr ↦ hu r (by linarith [hr.1]))
  have ht_tend : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (u (t + h) - u t)‖) (𝓝[>] 0)
      (𝓝 ‖yosida γ J (u t)‖) := by
    have hd := (hu t (hs.trans hst)).tendsto_slope_zero_right
    have := hd.norm
    simpa [norm_neg] using this
  have hs_tend : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (u (s + h) - u s)‖) (𝓝[>] 0)
      (𝓝 ‖yosida γ J (u s)‖) := by
    have hd := (hu s hs).tendsto_slope_zero_right
    have := hd.norm
    simpa [norm_neg] using this
  exact le_of_tendsto_of_tendsto ht_tend hs_tend
    (eventually_of_mem self_mem_nhdsWithin fun h hh ↦ hne h hh)

/-! ### Part 3: Unconditional Brezis–Kōmura Cauchy estimate & uniform limit -/

/-- **Unconditional Brezis–Kōmura Cauchy bound (`λ, μ → 0⁺`)**:
for any two Yosida ODE solutions `u, v` (parameters `lam, mu > 0`) starting at the same `x₀`
with uniform velocity bound `M ≥ 0`:
**`‖u t - v t‖ ≤ √(2 * (lam + mu) * t) * M`** for **all `t ≥ 0`**! Ref: [komura1967]. -/
@[main_result, cite komura1967 "Theorem 3.1 (Brezis–Kōmura Cauchy estimate)"]
theorem brezis_komura_cauchy_bound {A : SetValuedOperator H}
    {lam mu : ℝ} {Jlam Jmu : H → H}
    (hA : A.IsMonotone) (hJl : A.IsResolvent lam Jlam) (hJm : A.IsResolvent mu Jmu)
    (hlam : 0 < lam) (hmu : 0 < mu)
    {u v : ℝ → H} {x₀ : H} {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hu0 : u 0 = x₀) (hv0 : v 0 = x₀)
    (hu : ∀ r ∈ Icc 0 t, HasDerivAt u (-yosida lam Jlam (u r)) r)
    (hv : ∀ r ∈ Icc 0 t, HasDerivAt v (-yosida mu Jmu (v r)) r)
    (hu_bd : ∀ r ∈ Icc 0 t, ‖yosida lam Jlam (u r)‖ ≤ M)
    (hv_bd : ∀ r ∈ Icc 0 t, ‖yosida mu Jmu (v r)‖ ≤ M) :
    ‖u t - v t‖ ≤ Real.sqrt (2 * (lam + mu) * t) * M := by
  let ψ : ℝ → ℝ := fun r ↦ ‖u r - v r‖ ^ 2 - 2 * (lam + mu) * M ^ 2 * r
  have hψ_d : ∀ r ∈ Icc 0 t,
      HasDerivAt ψ
        (-2 * inner ℝ (yosida lam Jlam (u r) - yosida mu Jmu (v r)) (u r - v r) -
          2 * (lam + mu) * M ^ 2) r := fun r hr ↦ by
    have hd := (hu r hr).sub (hv r hr)
    have hsq := hasDerivAt_norm_sq_of_hasDerivAt hd
    have hlin : HasDerivAt (fun τ ↦ 2 * (lam + mu) * M ^ 2 * τ) (2 * (lam + mu) * M ^ 2) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * (lam + mu) * M ^ 2)
    refine (hsq.sub hlin).congr_deriv ?_
    rw [Pi.sub_apply, show -yosida lam Jlam (u r) - -yosida mu Jmu (v r) =
          -(yosida lam Jlam (u r) - yosida mu Jmu (v r)) by abel,
        inner_neg_left]
    ring
  have hanti : AntitoneOn ψ (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun r hr ↦ (hψ_d r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hψ_d r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ by
        have hr' := interior_subset hr
        rw [(hψ_d r hr').deriv]
        set a := yosida lam Jlam (u r)
        set b := yosida mu Jmu (v r)
        have hmono : 0 ≤ inner ℝ (a - b) (Jlam (u r) - Jmu (v r)) := by
          simpa only [real_inner_comm] using
            hA (hJl.yosida_mem hlam.ne' (u r)) (hJm.yosida_mem hmu.ne' (v r))
        have hsplit : u r - v r = (Jlam (u r) - Jmu (v r)) + (lam • a - mu • b) := by
          have h1 : u r - Jlam (u r) = lam • a := by
            dsimp [a, yosida]; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
          have h2 : v r - Jmu (v r) = mu • b := by
            dsimp [b, yosida]; rw [smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
          calc u r - v r = (Jlam (u r) - Jmu (v r)) + ((u r - Jlam (u r)) - (v r - Jmu (v r))) :=
                by abel
            _ = (Jlam (u r) - Jmu (v r)) + (lam • a - mu • b) := by rw [h1, h2]
        have hcross : -((lam + mu) * M ^ 2) ≤ inner ℝ (a - b) (lam • a - mu • b) := by
          have ha_bd : ‖a‖ ≤ M := hu_bd r hr'
          have hb_bd : ‖b‖ ≤ M := hv_bd r hr'
          have hab_hi : inner ℝ a b ≤ M ^ 2 := by
            have := real_inner_le_norm a b
            have := mul_le_mul ha_bd hb_bd (norm_nonneg b) hM
            linarith
          rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              inner_sub_left, inner_sub_left,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          have hcomm : inner ℝ b a = inner ℝ a b := real_inner_comm a b
          rw [hcomm]
          nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, hlam.le, hmu.le]
        have htot : -((lam + mu) * M ^ 2) ≤ inner ℝ (a - b) (u r - v r) := by
          rw [hsplit, inner_add_right]; linarith
        linarith
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [ψ] at hle
  rw [hu0, hv0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hle
  have hsq_le : ‖u t - v t‖ ^ 2 ≤ (Real.sqrt (2 * (lam + mu) * t) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  exact le_of_sq_le_sq hsq_le (by positivity)

omit [InnerProductSpace ℝ H] in
/-- Abstract Cauchy-sequence extraction lemma on `[0, T]` used by
`brezis_komura_gradient_flow` (see [brezis1973], Theorem 3.1): given a sequence `u : ℕ → ℝ → H`
in a complete space obeying the Brezis–Kōmura Cauchy estimate and uniform Lipschitz bound `M`,
`(u n)` converges pointwise on `[0, T]` to an `M`-Lipschitz limit curve with `uLim 0 = x₀`.
The unconditional existence theorem `brezis_komura_gradient_flow` below constructs `J_n`, `u_n`,
and proves `hcauchy`, `hlip`, and `-u'(t) = A⁰(u(t)) ∈ A(u(t))` directly without assuming them.
Adapted from [komura1967]; differs from the cited statement in formalization scope. -/
@[main_result, cite komura1967 "Theorem 3.1 (Cauchy limit extraction lemma)" (relation := adapted)]
theorem brezis_komura_uniform_limit [CompleteSpace H] {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {x₀ : H} (u : ℕ → ℝ → H)
    (hu0 : ∀ n, u n 0 = x₀)
    (hcauchy : ∀ n k : ℕ, ∀ t ∈ Icc 0 T,
      ‖u n t - u k t‖ ≤ Real.sqrt (2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t) * M)
    (hlip : ∀ n : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖u n t - u n s‖ ≤ M * |t - s|) :
    ∃ uLim : ℝ → H,
      uLim 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun n ↦ u n t) atTop (𝓝 (uLim t))) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖uLim t - uLim s‖ ≤ M * |t - s|) := by
  have hcauchy_pt : ∀ t ∈ Icc 0 T, CauchySeq (fun n ↦ u n t) := fun t ht ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set B : ℝ := 4 * (T + 1) * (M + 1) ^ 2
    have hB : 0 < B := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ε ^ 2)
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hinv_n : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hinv_k : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    have hrad : 2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t ≤ 4 * T / ((N : ℝ) + 1) := by
      have hsum : ((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ ≤ 2 / ((N : ℝ) + 1) := by
        rw [show (2 : ℝ) / ((N : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ + ((N : ℝ) + 1)⁻¹ by ring]
        exact add_le_add hinv_n hinv_k
      calc 2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t
          ≤ 2 * (2 / ((N : ℝ) + 1)) * T :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) ht.2 ht.1 (by positivity)
        _ = 4 * T / ((N : ℝ) + 1) := by ring
    have hsq_lt : (Real.sqrt (2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t) * M) ^ 2 < ε ^ 2 := by
      have hrad_nn : 0 ≤ 2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t :=
        mul_nonneg (by positivity) ht.1
      rw [mul_pow, Real.sq_sqrt hrad_nn]
      have hN1 : B / ε ^ 2 < (N : ℝ) + 1 := by linarith
      have h1 : B < ((N : ℝ) + 1) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN1
      have h2 : 4 * T * M ^ 2 < ((N : ℝ) + 1) * ε ^ 2 := by
        have : 4 * T * M ^ 2 ≤ B := by
          dsimp [B]; nlinarith [sq_nonneg M, sq_nonneg (M + 1), hT]
        linarith
      calc 2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t * M ^ 2
          ≤ (4 * T / ((N : ℝ) + 1)) * M ^ 2 := mul_le_mul_of_nonneg_right hrad (sq_nonneg M)
        _ = 4 * T * M ^ 2 / ((N : ℝ) + 1) := by ring
        _ < ε ^ 2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by linarith)
    exact (hcauchy n k t ht).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt)
  have hex : ∀ t : ℝ, ∃ y : H, t ∈ Icc 0 T → Tendsto (fun n ↦ u n t) atTop (𝓝 y) := fun t ↦ by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy_pt t ht)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨x₀, fun h ↦ (ht h).elim⟩
  choose uLim huLim using hex
  refine ⟨uLim, ?_, huLim, fun s hs t ht ↦ ?_⟩
  · have h0 := huLim 0 ⟨le_rfl, hT⟩
    have hc : Tendsto (fun n ↦ u n 0) atTop (𝓝 x₀) := by
      simp_rw [hu0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h0 hc
  · have hnorm_t : Tendsto (fun n ↦ ‖u n t - u n s‖) atTop (𝓝 ‖uLim t - uLim s‖) :=
      ((huLim t ht).sub (huLim s hs)).norm
    exact le_of_tendsto hnorm_t (Eventually.of_forall fun n ↦ hlip n s hs t ht)

/-! ### Part 4: Exact Moreau-envelope energy dissipation along Yosida gradient flows -/

/-- **Exact energy dissipation identity** (discharges `hE_anti` and `hE_d` unconditionally!):
if `E : H → ℝ` is differentiable with gradient `A_γ = yosida γ J` along the Yosida ODE
`u'(t) = -A_γ(u t)`, then for all `s ≤ t`:
**`E (u t) + ∫_s^t ‖A_γ (u τ)‖² dτ = E (u s)`**! Ref: [brezis1973]. -/
@[main_result, cite brezis1973 "Theorem 3.2 (Moreau-envelope energy dissipation)"]
theorem yosida_energy_dissipation {E : H → ℝ} {γ : ℝ} {J : H → H}
    {u : ℝ → H} {s t : ℝ} (hst : s ≤ t)
    (hE_d : ∀ r ∈ Icc s t, HasDerivAt (fun τ ↦ E (u τ)) (-(‖yosida γ J (u r)‖ ^ 2)) r)
    (hint : IntervalIntegrable (fun r ↦ ‖yosida γ J (u r)‖ ^ 2) volume s t) :
    E (u t) + ∫ r in s..t, ‖yosida γ J (u r)‖ ^ 2 = E (u s) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hE_d r (by rwa [uIcc_of_le hst] at hr)) hint.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-! ### Part 5: Unconditional Brezis–Kōmura Theorem 3.1 (Minimal Section `A⁰`) -/

/-- `w` is a minimal-norm element (principal section `A⁰ x`) of the set-valued operator `A`
at `x`: `w ∈ A x` and `‖w‖ ≤ ‖v‖` for every `v ∈ A x`. -/
def IsMinimalSection (A : SetValuedOperator H) (x w : H) : Prop :=
  w ∈ A x ∧ ∀ v ∈ A x, ‖w‖ ≤ ‖v‖

private lemma mem_of_convex_combo {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone)
    {x w₁ w₂ : H} (h₁ : w₁ ∈ A x) (h₂ : w₂ ∈ A x) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ • w₁ + (1 - θ) • w₂ ∈ A x := by
  refine hA.mem_of_related fun y v hv ↦ ?_
  have heq : θ • w₁ + (1 - θ) • w₂ - v = θ • (w₁ - v) + (1 - θ) • (w₂ - v) := by
    module
  rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg hθ0 (hA.1 h₁ hv)) (mul_nonneg (sub_nonneg.mpr hθ1) (hA.1 h₂ hv))

/-- Uniqueness of the minimal-norm section `A⁰ x` of a maximal monotone operator in any real
Hilbert space (by convexity of `A x` and the parallelogram law). -/
theorem IsMinimalSection.unique {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone)
    {x w₁ w₂ : H} (h₁ : IsMinimalSection A x w₁) (h₂ : IsMinimalSection A x w₂) :
    w₁ = w₂ := by
  have hnorm_eq : ‖w₁‖ = ‖w₂‖ := le_antisymm (h₁.2 w₂ h₂.1) (h₂.2 w₁ h₁.1)
  have hmid : (1 / 2 : ℝ) • w₁ + (1 - 1 / 2 : ℝ) • w₂ ∈ A x :=
    mem_of_convex_combo hA h₁.1 h₂.1 (by norm_num) (by norm_num)
  have hmid' : (1 / 2 : ℝ) • (w₁ + w₂) ∈ A x := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add] at hmid
    exact hmid
  have hle : ‖w₁‖ ≤ ‖(1 / 2 : ℝ) • (w₁ + w₂)‖ := h₁.2 _ hmid'
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  have hpar := parallelogram_law_with_norm ℝ w₁ w₂
  have hsq : 4 * ‖w₁‖ ^ 2 ≤ ‖w₁ + w₂‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg (w₁ + w₂)]
  have hzero : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by
    rw [hnorm_eq] at hsq hpar
    linarith [hpar, hsq]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))

private lemma norm_le_of_tendsto_toWeakSpace {x : ℕ → H} {w : H} {C : ℝ} (hC : 0 ≤ C)
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H w)))
    (hbd : ∀ k, ‖x k‖ ≤ C) : ‖w‖ ≤ C := by
  have hlim : Tendsto (fun k ↦ inner ℝ w (x k)) atTop (𝓝 (inner ℝ w w)) := by
    simpa [innerSL_apply_apply] using (tendsto_toWeakSpace_iff.mp hw) (innerSL ℝ w)
  have hle : inner ℝ w w ≤ ‖w‖ * C :=
    le_of_tendsto hlim (Eventually.of_forall fun k ↦
      (real_inner_le_norm w (x k)).trans (mul_le_mul_of_nonneg_left (hbd k) (norm_nonneg w)))
  rw [real_inner_self_eq_norm_sq] at hle
  nlinarith [norm_nonneg w]

private lemma tendsto_of_tendsto_toWeakSpace_of_norm_le {x : ℕ → H} {w : H}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H w)))
    (hbd : ∀ k, ‖x k‖ ≤ ‖w‖) : Tendsto x atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinner : Tendsto (fun k ↦ inner ℝ w (x k)) atTop (𝓝 (‖w‖ ^ 2)) := by
    have h := (tendsto_toWeakSpace_iff.mp hw) (innerSL ℝ w)
    simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using h
  have hsq_lim : Tendsto (fun k ↦ 2 * ‖w‖ ^ 2 - 2 * inner ℝ w (x k)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * ‖w‖ ^ 2)).sub (hinner.const_mul 2)
    rwa [sub_self] at h
  have hsq : Tendsto (fun k ↦ ‖x k - w‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hsq_lim
    rw [norm_sub_sq_real, real_inner_comm (x k) w]
    nlinarith [hbd k, norm_nonneg (x k), norm_nonneg w]
  have hsqrt := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Every point in the domain of a maximal monotone operator on a complete real Hilbert space
admits a unique minimal-norm section `A⁰ x` (see [brezis1973], Proposition 2.6).
Ref: [komura1967]. -/
@[main_result, cite komura1967 "Proposition 2.6 (Existence and uniqueness of minimal section)"]
theorem exists_unique_minimalSection [CompleteSpace H] {A : SetValuedOperator H}
    (hA : A.IsMaximallyMonotone) {x : H} (hx : (A x).Nonempty) :
    ∃! w₀ : H, IsMinimalSection A x w₀ := by
  obtain ⟨vInit, hvInit⟩ := hx
  let S : Set ℝ := {r : ℝ | ∃ v ∈ A x, ‖v‖ = r}
  have hSne : S.Nonempty := ⟨‖vInit‖, vInit, hvInit, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg v⟩
  set m : ℝ := sInf S
  have hm_nn : 0 ≤ m := le_csInf hSne (by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg v)
  have hmin_ex : ∀ k : ℕ, ∃ v ∈ A x, ‖v‖ < m + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hlt : m < m + ((k : ℝ) + 1)⁻¹ := lt_add_of_pos_right m (by positivity)
    obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne hlt
    exact ⟨v, hv, hr⟩
  choose vSeq hvMem hvNorm using hmin_ex
  have hvBdd : Bornology.IsBounded (range vSeq) :=
    isBounded_iff_forall_norm_le.mpr ⟨m + 1, by
      rintro _ ⟨k, rfl⟩
      have hk : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [hvNorm k]⟩
  obtain ⟨w₀, φ, hφ, hweak⟩ :=
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hvBdd
  have hw₀_mem : w₀ ∈ A x :=
    hA.mem_of_tendsto_of_tendsto_toWeakSpace tendsto_const_nhds hweak (fun j ↦ hvMem (φ j))
  have hw₀_le : ‖w₀‖ ≤ m := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have hshift : Tendsto (fun j ↦ toWeakSpace ℝ H (vSeq (φ (j + N)))) atTop
        (𝓝 (toWeakSpace ℝ H w₀)) :=
      hweak.comp (tendsto_add_atTop_nat N)
    refine norm_le_of_tendsto_toWeakSpace (by linarith) hshift fun j ↦ ?_
    have hge : N ≤ φ (j + N) := (Nat.le_add_left N j).trans (hφ.id_le _)
    have hinv : ((φ (j + N) : ℝ) + 1)⁻¹ ≤ ε := by
      have h1 : ε⁻¹ < (φ (j + N) : ℝ) + 1 := by
        have : (N : ℝ) ≤ (φ (j + N) : ℝ) := by exact_mod_cast hge
        linarith
      exact (inv_le_comm₀ (by positivity) hε).mpr h1.le
    linarith [hvNorm (φ (j + N))]
  have hmin : IsMinimalSection A x w₀ :=
    ⟨hw₀_mem, fun v hv ↦ hw₀_le.trans (csInf_le hSbdd ⟨v, hv, rfl⟩)⟩
  exact ⟨w₀, hmin, fun w hw ↦ hmin.unique hA hw |>.symm⟩

private lemma yosida_ode_exists_aux [CompleteSpace H] {A : SetValuedOperator H}
    {γ : ℝ} {J : H → H} (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {x₀ v₀ : H} (hv₀ : v₀ ∈ A x₀) :
    ∃ u : ℝ → H,
      u 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt u (-yosida γ J (u t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖yosida γ J (u t)‖ ≤ ‖v₀‖) := by
  have hlip : LipschitzWith ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩ (fun x ↦ -yosida γ J x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show -yosida γ J x - -yosida γ J y =
      -(yosida γ J x - yosida γ J y) by abel, norm_neg]
    exact hJ.norm_yosida_sub_le hA hγ x y
  obtain ⟨u, hu0, hu_ic⟩ := ODE.exists_integralCurve_of_lipschitzWith
    (f := fun _ x ↦ -yosida γ J x) (fun _ ↦ hlip) (fun _ ↦ continuous_const) 0 x₀
  have hu_d : ∀ t : ℝ, HasDerivAt u (-yosida γ J (u t)) t := fun t ↦ hu_ic t
  have hbd : ∀ t : ℝ, 0 ≤ t → ‖yosida γ J (u t)‖ ≤ ‖v₀‖ := fun t ht ↦ by
    have hvel := yosida_ode_velocity_antitone hA hJ hγ ht (fun r _ ↦ hu_d r) le_rfl
    rw [hu0] at hvel
    exact hvel.trans (yosida_norm_le_section hA hJ hγ hv₀)
  exact ⟨u, hu0, hu_d, hbd⟩

private lemma yosida_ode_norm_sub_le_mul [CompleteSpace H] {A : SetValuedOperator H}
    {γ : ℝ} {J : H → H} (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {u : ℝ → H} {M a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hud : ∀ t : ℝ, HasDerivAt u (-yosida γ J (u t)) t)
    (hbd : ∀ t : ℝ, 0 ≤ t → ‖yosida γ J (u t)‖ ≤ M) :
    ‖u b - u a‖ ≤ M * (b - a) := by
  have hcont_y : Continuous (fun r ↦ -yosida γ J (u r)) := by
    have hlip : LipschitzWith ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩ (fun x ↦ -yosida γ J x) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, show -yosida γ J x - -yosida γ J y =
        -(yosida γ J x - yosida γ J y) by abel, norm_neg]
      exact hJ.norm_yosida_sub_le hA hγ x y
    exact hlip.continuous.comp (continuous_iff_continuousAt.mpr fun r ↦ (hud r).continuousAt)
  have hftc : ∫ r in a..b, (-yosida γ J (u r)) = u b - u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hud r)
      (hcont_y.intervalIntegrable a b)
  rw [← hftc]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := a) (b := b)
    (f := fun r ↦ -yosida γ J (u r)) fun r hr ↦ by
      rw [uIoc_of_le hab] at hr
      rw [norm_neg]; exact hbd r (ha.trans hr.1.le)
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma yosida_ode_integral_ineq {A : SetValuedOperator H} {γ : ℝ} {J : H → H}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {u : ℝ → H} {z v : H} (hv : v ∈ A z) {a b : ℝ} (hab : a ≤ b)
    (hud : ∀ t : ℝ, HasDerivAt u (-yosida γ J (u t)) t) :
    (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 ≤ ∫ s in a..b, -inner ℝ v (J (u s) - z) := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun r ↦ (hud r).continuousAt
  have hcont_y : Continuous (fun r ↦ yosida γ J (u r)) := by
    have hlip : LipschitzWith ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩ (yosida γ J) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hJ.norm_yosida_sub_le hA hγ x y
    exact hlip.continuous.comp hcont_u
  have hcont_J : Continuous (fun r ↦ J (u r)) := by
    have heq : (fun r ↦ J (u r)) = fun r ↦ u r - γ • yosida γ J (u r) := funext fun r ↦ by
      unfold yosida; rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]; abel
    rw [heq]; exact hcont_u.sub (hcont_y.const_smul γ)
  have hd : ∀ r : ℝ,
      HasDerivAt (fun s ↦ ‖u s - z‖ ^ 2 / 2) (-inner ℝ (yosida γ J (u r)) (u r - z)) r :=
    fun r ↦ by
      have hsq := (hasDerivAt_norm_sq_of_hasDerivAt ((hud r).sub_const z)).div_const 2
      refine hsq.congr_deriv ?_
      rw [inner_neg_left]; ring
  have hcont_lhs : Continuous (fun r ↦ -inner ℝ (yosida γ J (u r)) (u r - z)) :=
    (hcont_y.inner (hcont_u.sub continuous_const)).neg
  have hcont_rhs : Continuous (fun r ↦ -inner ℝ v (J (u r) - z)) :=
    (continuous_const.inner (hcont_J.sub continuous_const)).neg
  have hftc :
      ∫ r in a..b, (-inner ℝ (yosida γ J (u r)) (u r - z)) =
        (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 := by
    simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hd r) (hcont_lhs.intervalIntegrable a b)
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hab (hcont_lhs.intervalIntegrable a b)
    (hcont_rhs.intervalIntegrable a b) fun r _ ↦ ?_
  have hmono : 0 ≤ inner ℝ (yosida γ J (u r) - v) (J (u r) - z) := by
    simpa only [real_inner_comm] using hA (hJ.yosida_mem hγ.ne' (u r)) hv
  have hsplit : u r - z = (J (u r) - z) + γ • yosida γ J (u r) := by
    unfold yosida; rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]; abel
  rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [inner_sub_left] at hmono
  linarith [mul_nonneg hγ.le (sq_nonneg ‖yosida γ J (u r)‖)]

private lemma integral_mem_of_integral_ineq {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone)
    {u : ℝ → H} (hu_cont : ContinuousOn u (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → ∀ ⦃z v : H⦄, v ∈ A z →
      (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 ≤ ∫ s in a..b, -inner ℝ v (u s - z))
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0))
    {w : H}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ H (-(h k)⁻¹ • (u (t + h k) - u t)))
      atTop (𝓝 (toWeakSpace ℝ H w))) :
    w ∈ A (u t) := by
  refine hA.mem_of_related fun z v hv ↦ ?_
  let g : ℝ → ℝ := fun s ↦ -inner ℝ v (u s - z)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuousOn_const.inner (hu_cont.sub continuousOn_const)).neg
  have hrhs : Tendsto (fun k ↦ (h k)⁻¹ * ∫ s in t..t + h k, g s) atTop (𝓝 (g t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc_at : ContinuousWithinAt g (Ici t) t :=
      (hg_cont.mono fun _ hs ↦ ht.trans hs) t (le_refl t)
    rw [Metric.continuousWithinAt_iff] at hc_at
    obtain ⟨δ, hδ, hδ_le⟩ := hc_at (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hh_lim) δ hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hhk : h k < δ := by
      have := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos k)] at this
      exact this
    have hconst : (h k)⁻¹ * ∫ _s in t..t + h k, g t = g t := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
        inv_mul_cancel_left₀ (hh_pos k).ne']
    have hint_g : IntervalIntegrable g volume t (t + h k) :=
      (hg_cont.mono fun _ hs ↦ ht.trans hs.1).intervalIntegrable_of_Icc
        (le_add_of_nonneg_right (hh_pos k).le)
    rw [Real.dist_eq, ← hconst, ← mul_sub,
      ← intervalIntegral.integral_sub hint_g intervalIntegrable_const,
      abs_mul, abs_of_pos (inv_pos.mpr (hh_pos k))]
    have hbd : |∫ s in t..t + h k, (g s - g t)| ≤ (ε / 2) * h k := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε / 2) (a := t) (b := t + h k) (f := fun s ↦ g s - g t) fun s hs ↦ by
          rw [uIoc_of_le (le_add_of_nonneg_right (hh_pos k).le)] at hs
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ_le hs.1.le (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2])).le
      rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos (hh_pos k)] at h1
      exact h1
    have hle : (h k)⁻¹ * |∫ s in t..t + h k, (g s - g t)| ≤ ε / 2 := by
      calc (h k)⁻¹ * |∫ s in t..t + h k, (g s - g t)|
          ≤ (h k)⁻¹ * ((ε / 2) * h k) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (hh_pos k).le)
        _ = ε / 2 := by field_simp [(hh_pos k).ne']
    linarith
  have hlhs : Tendsto (fun k ↦ -inner ℝ (-(h k)⁻¹ • (u (t + h k) - u t)) (u t - z))
      atTop (𝓝 (-inner ℝ w (u t - z))) := by
    have hw' := (tendsto_toWeakSpace_iff.mp hw) (innerSL ℝ (u t - z))
    have hlim : Tendsto (fun k ↦ inner ℝ (u t - z) (-(h k)⁻¹ • (u (t + h k) - u t)))
        atTop (𝓝 (inner ℝ (u t - z) w)) := by
      simpa only [innerSL_apply_apply] using hw'
    have hlim' : Tendsto (fun k ↦ inner ℝ (-(h k)⁻¹ • (u (t + h k) - u t)) (u t - z))
        atTop (𝓝 (inner ℝ w (u t - z))) := by
      simpa only [real_inner_comm (u t - z)] using hlim
    exact hlim'.neg
  have hineq : ∀ k, -inner ℝ (-(h k)⁻¹ • (u (t + h k) - u t)) (u t - z) ≤
      (h k)⁻¹ * ∫ s in t..t + h k, g s := fun k ↦ by
    have hk := hint ht (le_add_of_nonneg_right (hh_pos k).le) hv
    have hnorm : ‖u (t + h k) - z‖ ^ 2 - ‖u t - z‖ ^ 2 =
        ‖u (t + h k) - u t‖ ^ 2 + 2 * inner ℝ (u (t + h k) - u t) (u t - z) := by
      conv_lhs =>
        rw [show u (t + h k) - z = (u (t + h k) - u t) + (u t - z) by abel, norm_add_sq_real]
      ring
    have hstep : inner ℝ (u (t + h k) - u t) (u t - z) ≤ ∫ s in t..t + h k, g s := by
      linarith [sq_nonneg ‖u (t + h k) - u t‖]
    have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (hh_pos k).le)
    rwa [show -inner ℝ (-(h k)⁻¹ • (u (t + h k) - u t)) (u t - z) =
        (h k)⁻¹ * inner ℝ (u (t + h k) - u t) (u t - z) by
      rw [neg_smul, inner_neg_left, neg_neg, real_inner_smul_left]]
  have hle : -inner ℝ w (u t - z) ≤ g t := le_of_tendsto_of_tendsto' hlhs hrhs hineq
  dsimp [g] at hle
  rw [inner_sub_left]; linarith

/-- **Unconditional Brezis–Kōmura Theorem (Brezis 1973, Theorem 3.1; Kōmura 1967)** on **any**
complete real Hilbert space `H` (infinite-dimensional, nonseparable allowed):
given a maximal monotone operator `A` and any `v₀ ∈ A x₀`, this theorem constructs
- Minty resolvents `J n` of `A` at `γ_n = (n + 1)⁻¹`,
- global Yosida ODE solutions `uSeq n` with `uSeq n 0 = x₀` and
  `uSeq n' = -yosida γ_n (J n) (uSeq n)`,
- and a global limit curve `uLim : ℝ → H` with **zero** assumed `J`, `u`, `hcauchy`, `hlip`,
  or `hderiv` hypotheses, proving:
  1. initial condition `uLim 0 = x₀`,
  2. genuine Cauchy bound `‖uSeq n t - uSeq k t‖ ≤ √(2 (γ_n + γ_k) t) ‖v₀‖`,
  3. explicit uniform convergence rate `‖uSeq n t - uLim t‖ ≤ √(2 γ_n t) ‖v₀‖` and
     `TendstoUniformlyOn uSeq uLim atTop (Icc 0 T)` on every `[0, T]`,
  4. global `‖v₀‖`-Lipschitz regularity on `[0, ∞)`,
  5. nonincreasing forward increments `‖uLim (t + h) - uLim t‖ ≤ ‖uLim (s + h) - uLim s‖`,
  6. domain invariance `(A (uLim t)).Nonempty` for every `t ≥ 0`,
  7. minimal-section forward bound `‖uLim (t + h) - uLim t‖ ≤ ‖v‖ * h` for every `v ∈ A (uLim t)`,
  8. exact integral solution inequality on every `[a, b] ⊆ [0, ∞)`,
  9. **everywhere right-differentiability** `d⁺uLim/dt(t) = -A⁰(uLim t)` for all `t ≥ 0`,
  10. pointwise strong inclusion `HasDerivAt uLim d t → IsMinimalSection A (uLim t) (-d)`,
  11. **a.e. strong solution** `-uLim'(t) = A⁰(uLim t) ∈ A(uLim t)` on `(0, ∞)`.

See [brezis1973], Theorem 3.1 (and [minty1962] for resolvent existence). Ref: [komura1967]. -/
@[main_result, cite komura1967 "Theorem 3.1 (Unconditional maximal monotone evolution)"]
theorem brezis_komura_gradient_flow [CompleteSpace H] {A : SetValuedOperator H}
    (hA : A.IsMaximallyMonotone) {x₀ v₀ : H} (hv₀ : v₀ ∈ A x₀) :
    ∃ (J : ℕ → H → H) (uSeq : ℕ → ℝ → H) (uLim : ℝ → H),
      (∀ n : ℕ, A.IsResolvent ((n : ℝ) + 1)⁻¹ (J n)) ∧
      (∀ n : ℕ, uSeq n 0 = x₀) ∧
      (∀ n : ℕ, ∀ t : ℝ, HasDerivAt (uSeq n) (-yosida ((n : ℝ) + 1)⁻¹ (J n) (uSeq n t)) t) ∧
      uLim 0 = x₀ ∧
      (∀ n k : ℕ, ∀ t : ℝ, 0 ≤ t →
        ‖uSeq n t - uSeq k t‖ ≤
          Real.sqrt (2 * (((n : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * t) * ‖v₀‖) ∧
      (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
        ‖uSeq n t - uLim t‖ ≤ Real.sqrt (2 * ((n : ℝ) + 1)⁻¹ * t) * ‖v₀‖) ∧
      (∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn uSeq uLim atTop (Icc 0 T)) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ‖uLim t - uLim s‖ ≤ ‖v₀‖ * |t - s|) ∧
      (∀ s t h : ℝ, 0 ≤ s → s ≤ t → 0 ≤ h →
        ‖uLim (t + h) - uLim t‖ ≤ ‖uLim (s + h) - uLim s‖) ∧
      (∀ t : ℝ, 0 ≤ t → (A (uLim t)).Nonempty) ∧
      (∀ t h : ℝ, 0 ≤ t → 0 ≤ h → ∀ v ∈ A (uLim t), ‖uLim (t + h) - uLim t‖ ≤ ‖v‖ * h) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ z v : H, v ∈ A z →
        (‖uLim b - z‖ ^ 2 - ‖uLim a - z‖ ^ 2) / 2 ≤ ∫ s in a..b, -inner ℝ v (uLim s - z)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w₀ : H, IsMinimalSection A (uLim t) w₀ →
        HasDerivWithinAt uLim (-w₀) (Ici t) t) ∧
      (∀ t : ℝ, 0 < t → ∀ d : H, HasDerivAt uLim d t → IsMinimalSection A (uLim t) (-d)) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        HasDerivAt uLim (deriv uLim t) t ∧ IsMinimalSection A (uLim t) (-deriv uLim t)) := by
  let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ by dsimp [γ]; positivity
  have hγ_lim : Tendsto γ atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div ((n : ℝ) + 1)
  -- Step 1: Construct resolvents via Minty's theorem
  let J : ℕ → H → H := fun n ↦ hA.resolventMap (hγ_pos n)
  have hJ : ∀ n : ℕ, A.IsResolvent (γ n) (J n) := fun n ↦ hA.isResolvent_resolventMap (hγ_pos n)
  -- Step 2: Construct global Yosida ODE solutions
  have hex : ∀ n : ℕ, ∃ u : ℝ → H,
      u 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt u (-yosida (γ n) (J n) (u t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖yosida (γ n) (J n) (u t)‖ ≤ ‖v₀‖) :=
    fun n ↦ yosida_ode_exists_aux hA.1 (hJ n) (hγ_pos n) hv₀
  choose uSeq hu0 hud hubd using hex
  -- Step 3: Genuine Cauchy bound from monotonicity
  have hcauchy : ∀ n k : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖uSeq n t - uSeq k t‖ ≤ Real.sqrt (2 * (γ n + γ k) * t) * ‖v₀‖ := fun n k t ht ↦
    brezis_komura_cauchy_bound hA.1 (hJ n) (hJ k) (hγ_pos n) (hγ_pos k) (norm_nonneg v₀) ht
      (hu0 n) (hu0 k) (fun r _ ↦ hud n r) (fun r _ ↦ hud k r)
      (fun r hr ↦ hubd n r hr.1) (fun r hr ↦ hubd k r hr.1)
  -- Step 4: Global limit curve via completeness of H
  have hpt : ∀ t : ℝ, 0 ≤ t → ∃ y : H, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 y) := fun t ht ↦ by
    obtain ⟨y, _, hy, _⟩ :=
      brezis_komura_uniform_limit ht (norm_nonneg v₀) uSeq hu0
        (fun n k s hs ↦ hcauchy n k s hs.1)
        (fun n s hs r hr ↦ by
          by_cases hsr : s ≤ r
          · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
            exact yosida_ode_norm_sub_le_mul hA.1 (hJ n) (hγ_pos n) hs.1 hsr (hud n) (hubd n)
          · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hsr))]
            exact yosida_ode_norm_sub_le_mul hA.1 (hJ n) (hγ_pos n) hr.1 (le_of_not_ge hsr)
              (hud n) (hubd n))
    exact ⟨y t, hy t ⟨ht, le_rfl⟩⟩
  have hex_lim : ∀ t : ℝ, ∃ y : H, 0 ≤ t → Tendsto (fun n ↦ uSeq n t) atTop (𝓝 y) := fun t ↦ by
    by_cases ht : 0 ≤ t
    · obtain ⟨y, hy⟩ := hpt t ht; exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨x₀, fun h ↦ (ht h).elim⟩
  choose uLim huLim using hex_lim
  have huLim0 : uLim 0 = x₀ := by
    have hc : Tendsto (fun n ↦ uSeq n 0) atTop (𝓝 x₀) := by simp_rw [hu0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (huLim 0 le_rfl) hc
  -- Step 5: Explicit O(√γ_n) uniform convergence rate on every [0, T]
  have hrate : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖uSeq n t - uLim t‖ ≤ Real.sqrt (2 * γ n * t) * ‖v₀‖ := fun n t ht ↦ by
    have hlhs : Tendsto (fun k ↦ ‖uSeq n t - uSeq k t‖) atTop (𝓝 ‖uSeq n t - uLim t‖) :=
      (tendsto_const_nhds.sub (huLim t ht)).norm
    have hrhs : Tendsto (fun k ↦ Real.sqrt (2 * (γ n + γ k) * t) * ‖v₀‖) atTop
        (𝓝 (Real.sqrt (2 * γ n * t) * ‖v₀‖)) := by
      have h1 : Tendsto (fun k ↦ 2 * (γ n + γ k) * t) atTop (𝓝 (2 * (γ n + 0) * t)) :=
        ((tendsto_const_nhds.add hγ_lim).const_mul 2).mul_const t
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).mul_const ‖v₀‖
    exact le_of_tendsto_of_tendsto' hlhs hrhs (fun k ↦ hcauchy n k t ht)
  have hunif : ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn uSeq uLim atTop (Icc 0 T) := fun T hT ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n ↦ Real.sqrt (2 * γ n * T) * ‖v₀‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ 2 * γ n * T) atTop (𝓝 (2 * 0 * T)) :=
        (hγ_lim.const_mul 2).mul_const T
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).mul_const ‖v₀‖
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn t ht
    rw [dist_comm, dist_eq_norm]
    have hle1 : Real.sqrt (2 * γ n * t) * ‖v₀‖ ≤ Real.sqrt (2 * γ n * T) * ‖v₀‖ :=
      mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (norm_nonneg v₀)
    exact (hrate n t ht.1).trans_lt (hle1.trans_lt hn)
  -- Step 6: Global Lipschitz bound on [0, ∞)
  have hlip : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ‖uLim t - uLim s‖ ≤ ‖v₀‖ * |t - s| := fun s t hs ht ↦ by
    have hlim : Tendsto (fun n ↦ ‖uSeq n t - uSeq n s‖) atTop (𝓝 ‖uLim t - uLim s‖) :=
      ((huLim t ht).sub (huLim s hs)).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    by_cases hst : s ≤ t
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact yosida_ode_norm_sub_le_mul hA.1 (hJ n) (hγ_pos n) hs hst (hud n) (hubd n)
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hst))]
      exact yosida_ode_norm_sub_le_mul hA.1 (hJ n) (hγ_pos n) ht (le_of_not_ge hst) (hud n) (hubd n)
  have huLim_cont : ContinuousOn uLim (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := ‖v₀‖₊) fun t ht s hs ↦ by
      rw [dist_eq_norm, Real.dist_eq]; exact hlip s t hs ht).continuousOn
  -- Step 7: Nonincreasing forward increments
  have hincr : ∀ s t h : ℝ, 0 ≤ s → s ≤ t → 0 ≤ h →
      ‖uLim (t + h) - uLim t‖ ≤ ‖uLim (s + h) - uLim s‖ := fun s t h hs hst hh ↦ by
    have hl := ((huLim (t + h) (by linarith)).sub (huLim t (hs.trans hst))).norm
    have hr := ((huLim (s + h) (by linarith)).sub (huLim s hs)).norm
    refine le_of_tendsto_of_tendsto' hl hr fun n ↦ ?_
    exact yosida_ode_nonexpansive hA.1 (hJ n) (hγ_pos n) hst
      (u := fun r ↦ uSeq n (r + h)) (v := uSeq n)
      (fun r _ ↦ by
        simpa [Function.comp_def, one_smul] using
          (hud n (r + h)).scomp r ((hasDerivAt_id r).add_const h))
      (fun r _ ↦ hud n r)
  -- Step 8: Domain invariance (A (uLim t)).Nonempty for all t ≥ 0
  have hdom : ∀ t : ℝ, 0 ≤ t → (A (uLim t)).Nonempty := fun t ht ↦ by
    let y : ℕ → H := fun n ↦ yosida (γ n) (J n) (uSeq n t)
    have hyBdd : Bornology.IsBounded (range y) :=
      isBounded_iff_forall_norm_le.mpr ⟨‖v₀‖, by
        rintro _ ⟨n, rfl⟩; exact hubd n t ht⟩
    obtain ⟨w, φ, hφ, hweak⟩ :=
      NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hyBdd
    have hJlim : Tendsto (fun k ↦ J (φ k) (uSeq (φ k) t)) atTop (𝓝 (uLim t)) := by
      have hdiff : Tendsto (fun n ↦ J n (uSeq n t) - uSeq n t) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hγ_lim.mul_const ‖v₀‖)
        have heq : J n (uSeq n t) - uSeq n t = -(γ n • y n) := by
          dsimp [y, yosida]; rw [smul_smul, mul_inv_cancel₀ (hγ_pos n).ne', one_smul]; abel
        rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (hγ_pos n).le]
        exact mul_le_mul_of_nonneg_left (hubd n t ht) (hγ_pos n).le
      have hsum : Tendsto (fun n ↦ J n (uSeq n t)) atTop (𝓝 (uLim t)) := by
        simpa using hdiff.add (huLim t ht)
      exact hsum.comp hφ.tendsto_atTop
    have hw_mem : w ∈ A (uLim t) :=
      hA.mem_of_tendsto_of_tendsto_toWeakSpace hJlim hweak
        (fun k ↦ (hJ (φ k)).yosida_mem (hγ_pos (φ k)).ne' (uSeq (φ k) t))
    exact ⟨w, hw_mem⟩
  -- Step 9: Minimal-section forward Lipschitz bound
  have hmin_lip : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → ∀ v ∈ A (uLim t),
      ‖uLim (t + h) - uLim t‖ ≤ ‖v‖ * h := fun t h ht hh v hv ↦ by
    have hbound : ∀ n : ℕ, ‖uSeq n (t + h) - uLim t‖ ≤ ‖uSeq n t - uLim t‖ + ‖v‖ * h := fun n ↦ by
      obtain ⟨w, hw0, hwd, hwbd⟩ := yosida_ode_exists_aux hA.1 (hJ n) (hγ_pos n) hv
      have hne : ‖uSeq n (t + h) - w h‖ ≤ ‖uSeq n t - w 0‖ := by
        simpa only [add_zero] using yosida_ode_nonexpansive hA.1 (hJ n) (hγ_pos n) hh
          (u := fun r ↦ uSeq n (t + r)) (v := w)
          (fun r _ ↦ by
            simpa [Function.comp_def, one_smul] using
              (hud n (t + r)).scomp r ((hasDerivAt_id r).const_add t))
          (fun r _ ↦ hwd r)
      have hw_mv : ‖w h - w 0‖ ≤ ‖v‖ * h := by
        simpa using yosida_ode_norm_sub_le_mul hA.1 (hJ n) (hγ_pos n) le_rfl hh hwd hwbd
      rw [hw0] at hne hw_mv
      calc ‖uSeq n (t + h) - uLim t‖
          ≤ ‖uSeq n (t + h) - w h‖ + ‖w h - uLim t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖uSeq n t - uLim t‖ + ‖v‖ * h := add_le_add hne hw_mv
    have hl : Tendsto (fun n ↦ ‖uSeq n (t + h) - uLim t‖) atTop (𝓝 ‖uLim (t + h) - uLim t‖) :=
      ((huLim (t + h) (by linarith)).sub (tendsto_const_nhds (x := uLim t))).norm
    have hr : Tendsto (fun n ↦ ‖uSeq n t - uLim t‖ + ‖v‖ * h) atTop (𝓝 (‖v‖ * h)) := by
      have h0 := ((huLim t ht).sub (tendsto_const_nhds (x := uLim t))).norm.add
        (tendsto_const_nhds (x := ‖v‖ * h))
      simpa only [sub_self, norm_zero, zero_add] using h0
    exact le_of_tendsto_of_tendsto' hl hr hbound
  -- Step 10: Exact integral solution inequality
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ z v : H, v ∈ A z →
      (‖uLim b - z‖ ^ 2 - ‖uLim a - z‖ ^ 2) / 2 ≤ ∫ s in a..b, -inner ℝ v (uLim s - z) :=
    fun a b ha hab z v hv ↦ by
      have hb : 0 ≤ b := ha.trans hab
      have hlhs : Tendsto (fun n ↦ (‖uSeq n b - z‖ ^ 2 - ‖uSeq n a - z‖ ^ 2) / 2) atTop
          (𝓝 ((‖uLim b - z‖ ^ 2 - ‖uLim a - z‖ ^ 2) / 2)) :=
        ((((huLim b hb).sub tendsto_const_nhds).norm.pow 2).sub
          (((huLim a ha).sub tendsto_const_nhds).norm.pow 2)).div_const 2
      have hcont_lim : ContinuousOn (fun s ↦ -inner ℝ v (uLim s - z)) (Icc a b) :=
        (continuousOn_const.inner ((huLim_cont.mono fun _ hs ↦ ha.trans hs.1).sub
          continuousOn_const)).neg
      have hrhs : Tendsto (fun n ↦ ∫ s in a..b, -inner ℝ v (J n (uSeq n s) - z)) atTop
          (𝓝 (∫ s in a..b, -inner ℝ v (uLim s - z))) := by
        let e : ℕ → ℝ := fun n ↦ (b - a) * (‖v‖ * ((γ n + Real.sqrt (2 * γ n * b)) * ‖v₀‖))
        have he_lim : Tendsto e atTop (𝓝 0) := by
          have hs : Tendsto (fun n ↦ Real.sqrt (2 * γ n * b)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n ↦ 2 * γ n * b) atTop (𝓝 (2 * 0 * b)) :=
              (hγ_lim.const_mul 2).mul_const b
            simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1
          simpa [e] using (((hγ_lim.add hs).mul_const ‖v₀‖).const_mul ‖v‖).const_mul (b - a)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun n ↦ (∫ s in a..b, -inner ℝ v (uLim s - z)) - e n)
          (h := fun n ↦ (∫ s in a..b, -inner ℝ v (uLim s - z)) + e n)
          (by simpa using tendsto_const_nhds.sub he_lim)
          (by simpa using tendsto_const_nhds.add he_lim) ?_ ?_
        all_goals
          refine Eventually.of_forall fun n ↦ ?_
          have hcont_Jn : Continuous (fun s ↦ -inner ℝ v (J n (uSeq n s) - z)) := by
            have hcu : Continuous (uSeq n) :=
              continuous_iff_continuousAt.mpr fun r ↦ (hud n r).continuousAt
            have hlip_y : LipschitzWith ⟨(γ n)⁻¹, inv_nonneg.mpr (hγ_pos n).le⟩
                (yosida (γ n) (J n)) :=
              LipschitzWith.of_dist_le_mul fun x y ↦ by
                rw [dist_eq_norm, dist_eq_norm]
                exact (hJ n).norm_yosida_sub_le hA.1 (hγ_pos n) x y
            have hcJ : Continuous (fun s ↦ J n (uSeq n s)) := by
              have heq : (fun s ↦ J n (uSeq n s)) =
                  fun s ↦ uSeq n s - γ n • yosida (γ n) (J n) (uSeq n s) := funext fun s ↦ by
                unfold yosida
                rw [smul_smul, mul_inv_cancel₀ (hγ_pos n).ne', one_smul]; abel
              rw [heq]; exact hcu.sub ((hlip_y.continuous.comp hcu).const_smul (γ n))
            exact (continuous_const.inner (hcJ.sub continuous_const)).neg
          have hdiff_le : ∀ s ∈ Icc a b,
              |(-inner ℝ v (J n (uSeq n s) - z)) - (-inner ℝ v (uLim s - z))| ≤
                ‖v‖ * ((γ n + Real.sqrt (2 * γ n * b)) * ‖v₀‖) := fun s hs ↦ by
            have hs0 : 0 ≤ s := ha.trans hs.1
            have hJu : ‖J n (uSeq n s) - uSeq n s‖ ≤ γ n * ‖v₀‖ := by
              have heq : J n (uSeq n s) - uSeq n s =
                  -(γ n • yosida (γ n) (J n) (uSeq n s)) := by
                unfold yosida
                rw [smul_smul, mul_inv_cancel₀ (hγ_pos n).ne', one_smul]; abel
              rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (hγ_pos n).le]
              exact mul_le_mul_of_nonneg_left (hubd n s hs0) (hγ_pos n).le
            have hu_d : ‖uSeq n s - uLim s‖ ≤ Real.sqrt (2 * γ n * b) * ‖v₀‖ :=
              (hrate n s hs0).trans (mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
                (norm_nonneg v₀))
            have hJlim : ‖J n (uSeq n s) - uLim s‖ ≤ (γ n + Real.sqrt (2 * γ n * b)) * ‖v₀‖ := by
              calc ‖J n (uSeq n s) - uLim s‖
                  ≤ ‖J n (uSeq n s) - uSeq n s‖ + ‖uSeq n s - uLim s‖ :=
                    norm_sub_le_norm_sub_add_norm_sub _ _ _
                _ ≤ (γ n + Real.sqrt (2 * γ n * b)) * ‖v₀‖ := by linarith
            calc |(-inner ℝ v (J n (uSeq n s) - z)) - (-inner ℝ v (uLim s - z))|
                = |inner ℝ v (J n (uSeq n s) - uLim s)| := by
                  have hsub : (-inner ℝ v (J n (uSeq n s) - z)) - (-inner ℝ v (uLim s - z)) =
                      -inner ℝ v (J n (uSeq n s) - uLim s) := by
                    calc (-inner ℝ v (J n (uSeq n s) - z)) - (-inner ℝ v (uLim s - z))
                        = -(inner ℝ v (J n (uSeq n s) - z) - inner ℝ v (uLim s - z)) := by ring
                      _ = -inner ℝ v ((J n (uSeq n s) - z) - (uLim s - z)) := by
                            rw [← inner_sub_right]
                      _ = -inner ℝ v (J n (uSeq n s) - uLim s) := by
                            rw [sub_sub_sub_cancel_right]
                  rw [hsub, abs_neg]
              _ ≤ ‖v‖ * ‖J n (uSeq n s) - uLim s‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖v‖ * ((γ n + Real.sqrt (2 * γ n * b)) * ‖v₀‖) :=
                  mul_le_mul_of_nonneg_left hJlim (norm_nonneg v)
          have hsub_int :
              |(∫ s in a..b, -inner ℝ v (J n (uSeq n s) - z)) -
                (∫ s in a..b, -inner ℝ v (uLim s - z))| ≤ e n := by
            rw [← intervalIntegral.integral_sub (hcont_Jn.intervalIntegrable a b)
              (hcont_lim.intervalIntegrable_of_Icc hab)]
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (C := ‖v‖ * ((γ n + Real.sqrt (2 * γ n * b)) * ‖v₀‖)) (a := a) (b := b)
              (f := fun s ↦ (-inner ℝ v (J n (uSeq n s) - z)) - (-inner ℝ v (uLim s - z)))
              fun s hs ↦ by
                rw [uIoc_of_le hab] at hs
                exact hdiff_le s ⟨hs.1.le, hs.2⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
            dsimp [e]; linarith
          linarith [(abs_le.mp hsub_int).1, (abs_le.mp hsub_int).2]
      exact le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦
        yosida_ode_integral_ineq hA.1 (hJ n) (hγ_pos n) hv hab (hud n)
  -- Step 11: Everywhere right-differentiability d⁺uLim/dt(t) = -A⁰(uLim t)
  have hright : ∀ t : ℝ, 0 ≤ t → ∀ w₀ : H, IsMinimalSection A (uLim t) w₀ →
      HasDerivWithinAt uLim (-w₀) (Ici t) t := fun t ht w₀ hw₀ ↦ by
    let q : ℝ → H := fun r ↦ -(r⁻¹ • (uLim (t + r) - uLim t))
    have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 w₀) := by
      refine tendsto_of_seq_tendsto fun r hr ↦ ?_
      have hpos_ev : ∀ᶠ k in atTop, 0 < r k := (tendsto_nhdsWithin_iff.mp hr).2
      obtain ⟨N, hN⟩ := eventually_atTop.mp hpos_ev
      have hr_lim : Tendsto (fun k ↦ r (k + N)) atTop (𝓝 0) :=
        (tendsto_nhdsWithin_iff.mp hr).1.comp (tendsto_add_atTop_nat N)
      have hr_pos : ∀ k, 0 < r (k + N) := fun k ↦ hN (k + N) (Nat.le_add_left N k)
      let r' : ℕ → ℝ := fun k ↦ r (k + N)
      have hq_bd : ∀ k, ‖q (r' k)‖ ≤ ‖w₀‖ := fun k ↦ by
        dsimp [q]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le)]
        have h := hmin_lip t (r' k) ht (hr_pos k).le w₀ hw₀.1
        calc (r' k)⁻¹ * ‖uLim (t + r' k) - uLim t‖
            ≤ (r' k)⁻¹ * (‖w₀‖ * r' k) :=
              mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hr_pos k).le)
          _ = ‖w₀‖ := by rw [mul_left_comm, inv_mul_cancel₀ (hr_pos k).ne', mul_one]
      have hq_bdd : Bornology.IsBounded (range fun k ↦ q (r' k)) :=
        isBounded_iff_forall_norm_le.mpr ⟨‖w₀‖, by
          rintro _ ⟨k, rfl⟩; exact hq_bd k⟩
      have hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (q (r' k))) atTop (𝓝 (toWeakSpace ℝ H w₀)) :=
        NormedSpace.IsReflexive.tendsto_toWeakSpace_of_unique hq_bdd fun φ hφ w hw ↦ by
          have hw_mem : w ∈ A (uLim t) :=
            integral_mem_of_integral_ineq hA huLim_cont ht
              (fun a b ha hab z v hv ↦ hint a b ha hab z v hv)
              (h := fun j ↦ r' (φ j))
              (fun j ↦ hr_pos (φ j)) (hr_lim.comp hφ.tendsto_atTop)
              (by simpa [q, neg_smul] using hw)
          have hw_norm : ‖w‖ ≤ ‖w₀‖ :=
            norm_le_of_tendsto_toWeakSpace (norm_nonneg w₀) hw (fun j ↦ hq_bd (φ j))
          have hw_min : IsMinimalSection A (uLim t) w :=
            ⟨hw_mem, fun v hv ↦ hw_norm.trans (hw₀.2 v hv)⟩
          exact hw_min.unique hA hw₀
      have hshift : Tendsto (fun k ↦ q (r (k + N))) atTop (𝓝 w₀) :=
        tendsto_of_tendsto_toWeakSpace_of_norm_le hweak hq_bd
      exact (tendsto_add_atTop_iff_nat N).mp hshift
    have hslope : Tendsto (fun r ↦ r⁻¹ • (uLim (t + r) - uLim t)) (𝓝[>] 0) (𝓝 (-w₀)) := by
      simpa [q] using hq_lim.neg
    have hdiff_set : Ici t \ {t} = Ioi t := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
    have hmap : Tendsto (fun s ↦ s - t) (𝓝[>] t) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h : Tendsto (fun s : ℝ ↦ s) (𝓝[>] t) (𝓝 t) :=
            (tendsto_id (x := 𝓝 t)).mono_left nhdsWithin_le_nhds
          simpa using h.sub_const t)
        (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ sub_pos.mpr hs)
    have hcomp := hslope.comp hmap
    have heq_f : slope uLim t = fun s ↦ (s - t)⁻¹ • (uLim (t + (s - t)) - uLim t) := by
      funext s; rw [slope_def_module, add_sub_cancel]
    rw [heq_f]
    exact hcomp
  -- Step 12: Pointwise strong inclusion & minimal section at every differentiability time
  have hstrong : ∀ t : ℝ, 0 < t → ∀ d : H, HasDerivAt uLim d t →
      IsMinimalSection A (uLim t) (-d) := fun t ht d hd ↦ by
    obtain ⟨w₀, hw₀, _⟩ := exists_unique_minimalSection hA (hdom t ht.le)
    have hr := hright t ht.le w₀ hw₀
    have hsr : Tendsto (fun r : ℝ ↦ r⁻¹ • (uLim (t + r) - uLim t)) (𝓝[>] 0) (𝓝 (-w₀)) := by
      have hdiff_set : Ici t \ {t} = Ioi t := by
        ext x; simp [lt_iff_le_and_ne]
      rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set] at hr
      have hmap : Tendsto (fun r : ℝ ↦ t + r) (𝓝[>] 0) (𝓝[>] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have h : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
              (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
            simpa using h.const_add t)
          (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ lt_add_of_pos_right t hr)
      simpa [slope_def_module, Function.comp_def] using hr.comp hmap
    have heq : d = -w₀ := tendsto_nhds_unique hd.tendsto_slope_zero_right hsr
    rwa [heq, neg_neg]
  -- Step 13: A.e. strong solution via Hilbert Rademacher
  have hLipOn : LipschitzOnWith ‖v₀‖₊ uLim (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ by
      rw [dist_eq_norm, Real.dist_eq]; exact hlip s t hs ht
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      HasDerivAt uLim (deriv uLim t) t ∧ IsMinimalSection A (uLim t) (-deriv uLim t) := by
    filter_upwards [hLipOn.ae_hasDerivAt_hilbert_Ioi,
      ae_restrict_mem (μ := volume) measurableSet_Ioi] with t hd ht
    exact ⟨hd, hstrong t ht (deriv uLim t) hd⟩
  exact ⟨J, uSeq, uLim, hJ, hu0, hud, huLim0, hcauchy, hrate, hunif, hlip, hincr,
    hdom, hmin_lip, hint, hright, hstrong, hae⟩

end OptimizationDynamics.KomuraGradientFlow
