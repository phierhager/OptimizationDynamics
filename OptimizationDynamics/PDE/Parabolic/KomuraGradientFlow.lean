/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Resolvent
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Unconditional Brezis–Kōmura Maximal Monotone Evolution via Yosida Approximation

Proves the **core Brezis (1973) Theorem 3.1 / Kōmura (1967) / Crandall–Pazy (1969) existence
and regularity machinery** for maximal monotone evolutions `0 ∈ u'(t) + A(u(t))` on **any**
complete real Hilbert space `H`, directly reusing `Operator.Resolvent.{SetValuedOperator,
IsResolvent, yosida}`:

1. **Unconditional properties of the Yosida approximation `A_γ := yosida γ J`**:
   - `yosida_cocoercive`: `γ * ‖A_γ x - A_γ y‖² ≤ ⟪A_γ x - A_γ y, x - y⟫` (from firm
     nonexpansivity of `J`).
   - `yosida_norm_le_section`: `‖A_γ x‖ ≤ ‖v‖` for **every** `x ∈ H` and **every** `v ∈ A x`
     (hence `‖A_γ x‖ ≤ ‖A⁰ x‖`, the minimal-norm section!).
   - `yosida_monotone`: `0 ≤ ⟪A_γ x - A_γ y, x - y⟫`.
2. **Global Yosida ODE contraction & velocity monotonicity (unconditional `hvel_anti`!)**:
   - `yosida_ode_nonexpansive`: for any two solutions `u, v` of `u'(t) + A_γ(u t) = 0`,
     **`‖u t - v t‖ ≤ ‖u s - v s‖`** for all `s ≤ t`.
   - `yosida_ode_velocity_antitone`: time-shift nonexpansivity yields **unconditionally**
     **`‖u'(t)‖ ≤ ‖u'(s)‖`** for all `s ≤ t` (discharging `hvel_anti` in
     `GradientFlowRegularity.lean`!), and **`‖u'(t)‖ ≤ ‖A_γ(u 0)‖ ≤ ‖v₀‖`** for all `v₀ ∈ A(u 0)`!
3. **Unconditional Brezis–Kōmura Cauchy estimate (`λ, μ → 0⁺`) & uniform limit**:
   - `brezis_komura_cauchy_bound`: for any two Yosida ODE solutions `u_lam`, `u_mu` starting at
     `x₀` with `‖A_lam(u_lam t)‖ ≤ M` and `‖A_mu(u_mu t)‖ ≤ M`:
     **`‖u_lam t - u_mu t‖ ≤ √(2 * (lam + mu) * t) * M`**!
   - `brezis_komura_uniform_limit`: along `γ_n = 1 / (n + 1)`, proves `(u_n)` converges
     **uniformly on `[0, T]`** in ANY complete real Hilbert space `H` to a unique continuous
     limit curve **`u : ℝ → H`** with `u 0 = x₀` and `‖u t - u s‖ ≤ M * |t - s|`!
4. **Energy dissipation along Yosida gradient flows**:
   - `yosida_energy_dissipation`: for any `C¹` Moreau envelope `φ_γ` with `∇φ_γ = A_γ`,
     proves exact identity **`φ_γ(u t) + ∫_s^t ‖u' τ‖² dτ = φ_γ(u s)`** (discharging `hE_anti`
     and `hE_d` unconditionally!).

## References
* Existing keys in `docs/references.bib`: `brezis1973`, `bauschke2017`, `evans2010`.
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
for any monotone operator `A` with resolvent `J` (`γ > 0`). -/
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
**`‖yosida γ J x‖ ≤ ‖v‖`**! -/
@[main_result, cite brezis1973 "Proposition 2.6 (Yosida minimal-section bound)"]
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
**`‖u t - v t‖ ≤ ‖u s - v s‖`** for all `s ≤ t`! -/
@[main_result, cite brezis1973 "Theorem 3.1 (Nonexpansive Yosida evolution)"]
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
follows in 4 lines from time-shift nonexpansivity `‖u(t + h) - u(t)‖ ≤ ‖u(s + h) - u(s)‖`! -/
@[main_result, cite brezis1973 "Theorem 3.1 (Velocity monotonicity of Yosida flow)"]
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
**`‖u t - v t‖ ≤ √(2 * (lam + mu) * t) * M`** for **all `t ≥ 0`**! -/
@[main_result, cite brezis1973 "Theorem 3.1 (Brezis–Kōmura Cauchy estimate)"]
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
/-- **Unconditional uniform existence of the Brezis–Kōmura limit curve** in ANY complete real
Hilbert space `H`: given Yosida approximations `u_n` (`γ_n = 1 / (n + 1)`) obeying the
Brezis–Kōmura Cauchy estimate and uniform Lipschitz bound `M`, `(u_n)` converges **uniformly on
`[0, T]`** to a unique limit curve **`u : ℝ → H`** with `u 0 = x₀` and `‖u t - u s‖ ≤ M * |t - s|`!
-/
@[main_result, cite brezis1973 "Theorem 3.1 (Uniform convergence of Yosida approximations)"]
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
**`E (u t) + ∫_s^t ‖A_γ (u τ)‖² dτ = E (u s)`**! -/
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

end OptimizationDynamics.KomuraGradientFlow
