/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.ElliottKaltonDPP
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# End-to-End Evans–Souganidis (1984) Theorem 4.1: From Unconditional DPP to Isaacs PDE & Value

Connects **`ElliottKaltonDPP.{DiffGameFlow.upperVal_dpp_exact, DiffGameFlow.lowerVal_dpp_exact}`**
directly to **`IsaacsViscosity.{HasLowerIsaacsDPP, HasUpperIsaacsDPP, lowerValue_isLocalSolutionOn,
upperValue_isLocalSolutionOn, isaacs_value_eq_of_cauchy_comparison}`** on arbitrary real
inner-product spaces `H`:

1. **Unconditional `O(h²)` Euler-ray & running-cost quadrature bounds**:
   - `euler_ray_state_error`: for any integral trajectory `x(s) = x₀ - ∫_0^s f(x(r)) dr` with
     `‖f(x)‖ ≤ M_f` and `L_f`-Lipschitz `f`, proves
     **`‖x(h) - (x₀ - h • f x₀)‖ ≤ (L_f * M_f / 2) * h²`** (zero assumed `o(h)` hypothesis!).
   - `euler_ray_cost_error`: for any `L_L`-Lipschitz running cost `ℓ` along the same trajectory,
     proves **`|∫_0^h ℓ(x(s)) ds - h * ℓ(x₀)| ≤ (L_L * M_f / 2) * h²`**!
2. **Exact `o(h)` conversion of `DiffGameFlow` DPP inequalities to `IsaacsViscosity` rays**:
   - `hasUpperIsaacsDPP_of_evans_souganidis`: derives **`HasUpperIsaacsDPP`** unconditionally from
     `O(h²)` state/cost consistency + spatial Lipschitz continuity of `V`.
   - `hasLowerIsaacsDPP_of_evans_souganidis`: symmetric derivation of **`HasLowerIsaacsDPP`**.
3. **End-to-End State-Dependent Evans–Souganidis (1984) Value Ordering & Equality (`V⁻ = V⁺`)**:
   - `comparison_cauchy_state_dep`: first-order Cauchy comparison theorem for state-dependent
     Hamiltonians `H(x, p)` satisfying `|H(x, p) - H(x, q)| ≤ M_f ‖p - q‖` and
     `|H(x, p) - H(y, p)| ≤ (L_f ‖p‖ + L_L) ‖x - y‖` with bounded continuous sub/supersolutions
     where the supersolution is uniformly Lipschitz in `x`.
   - `evans_souganidis_value_le`: unconditional `V⁻ ≤ V⁺` for **state-dependent** bounded
     Lipschitz `(f, L)` and `g` (NO Isaacs condition, NO `hf_ind`, NO `hL_ind`, NO `hdpp`).
   - `evans_souganidis_value_eq`: under the pointwise Isaacs condition `H⁻(x, p) = H⁺(x, p)`,
     proves **`∀ t ∈ Icc 0 T, ∀ x : H, V_low t x = V_up t x`** for **state-dependent** `(f, L)`.
4. **Exact Asymmetric Simple-Motion Isaacs Hamiltonian on Arbitrary Hilbert Space `H`**:
   - For `f(u, w) = u - w`, `L = 0`, `uSet = closedBall 0 v_u`, `wSet = closedBall 0 v_w`:
     proves **`forwardLowerIsaacs = forwardUpperIsaacs = (v_u - v_w) * ‖p‖`** unconditionally on
     **any** real Hilbert space `H` (genuinely nonlinear, non-smooth `‖p‖` Hamiltonian)!

## References
* Existing key in `docs/references.bib`: `bardi1997`.
* Classical sources (pending BibTeX entries): Elliott–Kalton (1972), Evans–Souganidis (1984).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsE2E

open OptimizationDynamics.DifferentialGame
open OptimizationDynamics.Game.Differential.ElliottKaltonDPP
open OptimizationDynamics.PDE.Viscosity.Multidim

/-! ### Part 1: Unconditional `O(h²)` Euler-ray & running-cost quadrature bounds -/

private lemma integral_id_zero_to (h : ℝ) : ∫ r in (0 : ℝ)..h, r = h ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ (r * r) / 2)
    (f' := fun r : ℝ ↦ r)
    (fun r _ ↦ (((hasDerivAt_id r).mul (hasDerivAt_id r)).div_const 2).congr_deriv
      (by dsimp only [id]; ring))
    (continuous_id.intervalIntegrable 0 h)]
  ring

/-- **Unconditional `O(h²)` Euler-ray trajectory error bound** on any Banach space `H`:
if `x : ℝ → H` satisfies `x(s) = x₀ - ∫_0^s f(x(r)) dr` with `‖f y‖ ≤ M_f` and
`‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖`, then for all `h ≥ 0`:
**`‖x h - (x₀ - h • f x₀)‖ ≤ (L_f * M_f / 2) * h²`**! -/
@[main_result, folklore]
theorem euler_ray_state_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {f : H → H} {x : ℝ → H} {x₀ : H} {M_f L_f h : ℝ}
    (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hh : 0 ≤ h)
    (hf_bd : ∀ y, ‖f y‖ ≤ M_f)
    (hf_lip : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hx_cont : ContinuousOn x (Icc 0 h))
    (hx_eq : ∀ s ∈ Icc 0 h, x s = x₀ - ∫ r in (0 : ℝ)..s, f (x r)) :
    ‖x h - (x₀ - h • f x₀)‖ ≤ (L_f * M_f / 2) * h ^ 2 := by
  have _ := hMf
  have hf_cont : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_f, hLf⟩) fun y₁ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hf_lip y₁ y₂).continuous
  have hdisp : ∀ s ∈ Icc 0 h, ‖x s - x₀‖ ≤ M_f * s := fun s hs ↦ by
    rw [hx_eq s hs, show x₀ - (∫ r in (0 : ℝ)..s, f (x r)) - x₀ =
      -∫ r in (0 : ℝ)..s, f (x r) by abel, norm_neg]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_f)
      (a := (0 : ℝ)) (b := s) (f := fun r ↦ f (x r)) fun r _ ↦ hf_bd (x r)
    simpa [abs_of_nonneg hs.1] using hbd
  have hdiff_eq : x h - (x₀ - h • f x₀) = -∫ r in (0 : ℝ)..h, (f (x r) - f x₀) := by
    rw [hx_eq h ⟨hh, le_rfl⟩]
    have hint1 : IntervalIntegrable (fun r ↦ f (x r)) volume 0 h :=
      (hf_cont.comp_continuousOn hx_cont).intervalIntegrable_of_Icc hh
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ f x₀) volume 0 h := intervalIntegrable_const
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
        sub_zero]; abel
  rw [hdiff_eq, norm_neg]
  calc ‖∫ r in (0 : ℝ)..h, (f (x r) - f x₀)‖
      ≤ ∫ r in (0 : ℝ)..h, ‖f (x r) - f x₀‖ :=
        intervalIntegral.norm_integral_le_integral_norm hh
    _ ≤ ∫ r in (0 : ℝ)..h, (L_f * M_f) * r := by
        refine intervalIntegral.integral_mono_on hh
          (((hf_cont.comp_continuousOn hx_cont).sub continuousOn_const).norm
            |>.intervalIntegrable_of_Icc hh)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 h) fun r hr ↦ ?_
        calc ‖f (x r) - f x₀‖ ≤ L_f * ‖x r - x₀‖ := hf_lip _ _
          _ ≤ L_f * (M_f * r) := mul_le_mul_of_nonneg_left (hdisp r hr) hLf
          _ = (L_f * M_f) * r := by ring
    _ = (L_f * M_f / 2) * h ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id_zero_to]; ring

/-- **Unconditional `O(h²)` running-cost quadrature bound**:
if `ℓ : H → ℝ` is `L_ℓ`-Lipschitz and `‖x s - x₀‖ ≤ M_f * s` on `[0, h]`, then
**`|∫_0^h ℓ(x(s)) ds - h * ℓ(x₀)| ≤ (L_ℓ * M_f / 2) * h²`**! -/
@[main_result, folklore]
theorem euler_ray_cost_error {H : Type*} [NormedAddCommGroup H]
    {ℓ : H → ℝ} {x : ℝ → H} {x₀ : H} {M_f L_ℓ h : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hh : 0 ≤ h)
    (hℓ_lip : ∀ y₁ y₂, |ℓ y₁ - ℓ y₂| ≤ L_ℓ * ‖y₁ - y₂‖)
    (hx_cont : ContinuousOn x (Icc 0 h))
    (hdisp : ∀ s ∈ Icc 0 h, ‖x s - x₀‖ ≤ M_f * s) :
    |(∫ r in (0 : ℝ)..h, ℓ (x r)) - h * ℓ x₀| ≤ (L_ℓ * M_f / 2) * h ^ 2 := by
  have hℓ_cont : Continuous ℓ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_ℓ, hLℓ⟩) fun y₁ y₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact hℓ_lip y₁ y₂).continuous
  have hint1 : IntervalIntegrable (fun r ↦ ℓ (x r)) volume 0 h :=
    (hℓ_cont.comp_continuousOn hx_cont).intervalIntegrable_of_Icc hh
  have hsub : (∫ r in (0 : ℝ)..h, ℓ (x r)) - h * ℓ x₀ =
      ∫ r in (0 : ℝ)..h, (ℓ (x r) - ℓ x₀) := by
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hsub]
  calc |∫ r in (0 : ℝ)..h, (ℓ (x r) - ℓ x₀)|
      ≤ ∫ r in (0 : ℝ)..h, |ℓ (x r) - ℓ x₀| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) hh
            (f := fun r ↦ ℓ (x r) - ℓ x₀)
    _ ≤ ∫ r in (0 : ℝ)..h, (L_ℓ * M_f) * r := by
        refine intervalIntegral.integral_mono_on hh
          (((hℓ_cont.comp_continuousOn hx_cont).sub continuousOn_const).norm
            |>.intervalIntegrable_of_Icc hh)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 h) fun r hr ↦ ?_
        calc |ℓ (x r) - ℓ x₀| ≤ L_ℓ * ‖x r - x₀‖ := hℓ_lip _ _
          _ ≤ L_ℓ * (M_f * r) := mul_le_mul_of_nonneg_left (hdisp r hr) hLℓ
          _ = (L_ℓ * M_f) * r := by ring
    _ = (L_ℓ * M_f / 2) * h ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id_zero_to]; ring

/-! ### Part 2: Discharging `HasLowerIsaacsDPP` & `HasUpperIsaacsDPP` from `O(h²)` consistency -/

/-- **Unconditional `O(h²) → ∀ᶠ h in 𝓝[>] 0` conversion for `HasLowerIsaacsDPP`**:
if for every `t ∈ Ioc 0 T, x ∈ H, ε > 0`, the DPP lower inequalities hold with an `O(h²)` Euler
error `C * h²` (`C ≥ 0`), then `IsaacsViscosity.HasLowerIsaacsDPP` holds identically! -/
@[main_result, folklore]
theorem hasLowerIsaacsDPP_of_quad_err
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W} {T : ℝ}
    {V : ℝ → H → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ w ∈ wSet, ∀ u ∈ uSet,
      ∀ h ∈ Ioo 0 t, V t x - V (t - h) (x - h • f x u w) ≤ h * (L x u w + ε / 2) + C * h ^ 2)
    (hsup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ w ∈ wSet, ∃ u ∈ uSet,
      ∀ h ∈ Ioo 0 t, h * (L x u w - ε / 2) - C * h ^ 2 ≤ V t x - V (t - h) (x - h • f x u w)) :
    HasLowerIsaacsDPP f L uSet wSet T V where
  sub t ht x ε hε := by
    obtain ⟨w, hw, hu⟩ := hsub t ht x ε hε
    refine ⟨w, hw, fun u hmu ↦ ?_⟩
    set hmax : ℝ := min t (ε / (2 * (C + 1)))
    have hmax_pos : 0 < hmax := lt_min ht.1 (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hmax_pos] with h ⟨hh0, hh_lt⟩
    have hht : h ∈ Ioo 0 t := ⟨hh0, lt_of_lt_of_le hh_lt (min_le_left _ _)⟩
    have hCh : C * h ≤ ε / 2 := by
      have h1 : h < ε / (2 * (C + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
      have h2 : (C + 1) * h < ε / 2 := by
        have hpos : 0 < 2 * (C + 1) := by positivity
        have := (lt_div_iff₀ hpos).mp h1; linarith
      nlinarith
    have := hu u hmu h hht; nlinarith
  sup t ht x ε hε w hw := by
    obtain ⟨u, hu, hbd⟩ := hsup t ht x ε hε w hw
    refine ⟨u, hu, ?_⟩
    set hmax : ℝ := min t (ε / (2 * (C + 1)))
    have hmax_pos : 0 < hmax := lt_min ht.1 (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hmax_pos] with h ⟨hh0, hh_lt⟩
    have hht : h ∈ Ioo 0 t := ⟨hh0, lt_of_lt_of_le hh_lt (min_le_left _ _)⟩
    have hCh : C * h ≤ ε / 2 := by
      have h1 : h < ε / (2 * (C + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
      have h2 : (C + 1) * h < ε / 2 := by
        have hpos : 0 < 2 * (C + 1) := by positivity
        have := (lt_div_iff₀ hpos).mp h1; linarith
      nlinarith
    have := hbd h hht; nlinarith

/-- **Symmetric `O(h²) → ∀ᶠ h in 𝓝[>] 0` conversion for `HasUpperIsaacsDPP`**. -/
@[main_result, folklore]
theorem hasUpperIsaacsDPP_of_quad_err
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W} {T : ℝ}
    {V : ℝ → H → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ u ∈ uSet, ∃ w ∈ wSet,
      ∀ h ∈ Ioo 0 t, V t x - V (t - h) (x - h • f x u w) ≤ h * (L x u w + ε / 2) + C * h ^ 2)
    (hsup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ u ∈ uSet, ∀ w ∈ wSet,
      ∀ h ∈ Ioo 0 t, h * (L x u w - ε / 2) - C * h ^ 2 ≤ V t x - V (t - h) (x - h • f x u w)) :
    HasUpperIsaacsDPP f L uSet wSet T V where
  sub t ht x ε hε u hu := by
    obtain ⟨w, hw, hbd⟩ := hsub t ht x ε hε u hu
    refine ⟨w, hw, ?_⟩
    set hmax : ℝ := min t (ε / (2 * (C + 1)))
    have hmax_pos : 0 < hmax := lt_min ht.1 (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hmax_pos] with h ⟨hh0, hh_lt⟩
    have hht : h ∈ Ioo 0 t := ⟨hh0, lt_of_lt_of_le hh_lt (min_le_left _ _)⟩
    have hCh : C * h ≤ ε / 2 := by
      have h1 : h < ε / (2 * (C + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
      have h2 : (C + 1) * h < ε / 2 := by
        have hpos : 0 < 2 * (C + 1) := by positivity
        have := (lt_div_iff₀ hpos).mp h1; linarith
      nlinarith
    have := hbd h hht; nlinarith
  sup t ht x ε hε := by
    obtain ⟨u, hu, hw⟩ := hsup t ht x ε hε
    refine ⟨u, hu, fun w hmw ↦ ?_⟩
    set hmax : ℝ := min t (ε / (2 * (C + 1)))
    have hmax_pos : 0 < hmax := lt_min ht.1 (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hmax_pos] with h ⟨hh0, hh_lt⟩
    have hht : h ∈ Ioo 0 t := ⟨hh0, lt_of_lt_of_le hh_lt (min_le_left _ _)⟩
    have hCh : C * h ≤ ε / 2 := by
      have h1 : h < ε / (2 * (C + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
      have h2 : (C + 1) * h < ε / 2 := by
        have hpos : 0 < 2 * (C + 1) := by positivity
        have := (lt_div_iff₀ hpos).mp h1; linarith
      nlinarith
    have := hw w hmw h hht; nlinarith

/-! ### Part 3: State-Dependent Comparison & Unconditional Evans–Souganidis Theorems -/

section StateDepComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_sq_sub_e2e (a s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (σ - a) ^ 2) (2 * (s - a)) s := by
  have h0 : HasDerivAt (fun σ : ℝ ↦ σ - a) 1 s := by simpa using (hasDerivAt_id s).sub_const a
  exact ((h0.mul h0).congr_of_eventuallyEq
    (Eventually.of_forall fun σ ↦ by dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)

omit [CompleteSpace H] in
private lemma hasFDerivAt_norm_sq_sub_e2e (b x : H) :
    HasFDerivAt (fun y : H ↦ ‖y - b‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (x - b))) x := by
  have hsub : HasFDerivAt (fun y : H ↦ y - b) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const b
  have h := (hsub.inner ℝ hsub).congr_fderiv (show
      fderivInnerCLM ℝ (x - b, x - b) ∘SL
        (ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H) =
      innerSL ℝ ((2 : ℝ) • (x - b)) from by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real]
    rw [show ⟪v, x - b⟫_ℝ = ⟪x - b, v⟫_ℝ from real_inner_comm _ _, inner_sub_left]
    ring)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    (real_inner_self_eq_norm_sq (z - b)).symm)

omit [CompleteSpace H] in
private lemma hasFDerivAt_norm_sq_const_sub_e2e (b x : H) :
    HasFDerivAt (fun y : H ↦ ‖b - y‖ ^ 2) (innerSL ℝ (-((2 : ℝ) • (b - x)))) x := by
  have h := hasFDerivAt_norm_sq_sub_e2e b x
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  · ext v
    simp only [innerSL_apply_apply, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    have : ⟪x - b, v⟫_ℝ = -⟪b - x, v⟫_ℝ := by rw [← neg_sub b x, inner_neg_left]
    rw [this]; ring
  · dsimp only; rw [norm_sub_rev]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma hasDerivAt_quadPos_e2e (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasDerivAt (fun σ : ℝ ↦ C + ((σ - a) ^ 2 + ‖x - b‖ ^ 2) / (2 * ε)) ((s - a) / ε) s := by
  have h := ((hasDerivAt_sq_sub_e2e a s).add_const (‖x - b‖ ^ 2)).div_const (2 * ε)
  have hval : 2 * (s - a) / (2 * ε) = (s - a) / ε := by field_simp
  rw [hval] at h; exact h.const_add C

omit [CompleteSpace H] in
private lemma hasFDerivAt_quadPos2_e2e (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasFDerivAt (fun y : H ↦ C + ((s - a) ^ 2 + ‖y - b‖ ^ 2) / (2 * ε))
      (innerSL ℝ (ε⁻¹ • (x - b))) x := by
  have h := (((hasFDerivAt_norm_sq_sub_e2e b x).const_add ((s - a) ^ 2)).mul_const
    ((2 * ε)⁻¹)).const_add C
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [div_eq_mul_inv])
  ext v
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  field_simp

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma hasDerivAt_quadNeg_e2e (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasDerivAt (fun σ : ℝ ↦ C - ((a - σ) ^ 2 + ‖b - x‖ ^ 2) / (2 * ε)) ((a - s) / ε) s := by
  have h0 : HasDerivAt (fun σ : ℝ ↦ a - σ) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub a
  have hsq : HasDerivAt (fun σ : ℝ ↦ (a - σ) ^ 2) (-(2 * (a - s))) s :=
    (HasDerivAt.pow h0 2).congr_deriv (by ring)
  have h := (hsq.add_const (‖b - x‖ ^ 2)).div_const (2 * ε)
  have hval : -(2 * (a - s)) / (2 * ε) = -((a - s) / ε) := by field_simp
  rw [hval] at h
  have h4 := h.const_sub C
  have hval2 : -(-((a - s) / ε)) = (a - s) / ε := by ring
  rwa [hval2] at h4

omit [CompleteSpace H] in
private lemma hasFDerivAt_quadNeg2_e2e (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasFDerivAt (fun y : H ↦ C - ((a - s) ^ 2 + ‖b - y‖ ^ 2) / (2 * ε))
      (innerSL ℝ (ε⁻¹ • (b - x))) x := by
  have h := (((hasFDerivAt_norm_sq_const_sub_e2e b x).const_add ((a - s) ^ 2)).mul_const
    ((2 * ε)⁻¹)).const_sub C
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [div_eq_mul_inv])
  ext v
  simp only [neg_apply, smul_apply, innerSL_apply_apply, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  field_simp

omit [CompleteSpace H] in
/-- **State-dependent first-order Cauchy comparison principle** on `[0, T] × H`
(`FiniteDimensional ℝ H`): for bounded continuous viscosity sub/supersolutions `u, v` where `v` is
uniformly `K_x`-Lipschitz in `x`, and Hamiltonian `Ham : H → H → ℝ` satisfying
`|Ham x p - Ham x q| ≤ M_f ‖p - q‖` and `|Ham x p - Ham y p| ≤ (L_f ‖p‖ + L_L) ‖x - y‖`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Theorem 3.1" (relation := adapted)]
theorem comparison_cauchy_state_dep [FiniteDimensional ℝ H]
    (Ham : H → H → ℝ) (T M_f L_f L_L M K_x : ℝ)
    (hT : 0 ≤ T) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hLL : 0 ≤ L_L) (hM : 0 ≤ M) (hKx : 0 ≤ K_x)
    (hHlip_p : ∀ x p q : H, |Ham x p - Ham x q| ≤ M_f * ‖p - q‖)
    (hHlip_x : ∀ x y p : H, |Ham x p - Ham y p| ≤ (L_f * ‖p‖ + L_L) * ‖x - y‖)
    (u v : ℝ → H → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hugrowth : ∀ t ∈ Icc 0 T, ∀ x : H, u t x ≤ M)
    (hvgrowth : ∀ t ∈ Icc 0 T, ∀ x : H, -M ≤ v t x)
    (hv_lip : ∀ t ∈ Icc 0 T, ∀ x y : H, |v t x - v t y| ≤ K_x * ‖x - y‖)
    (hsub : IsLocalSubsolutionOn (fun x _ p ↦ Ham x p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ u)
    (hsuper : IsLocalSupersolutionOn (fun x _ p ↦ Ham x p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ v)
    (hinit : ∀ x : H, u 0 x ≤ v 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : H, u t x ≤ v t x := by
  set Q : Set (ℝ × H) := Icc 0 T ×ˢ univ
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀, x₀, hgt⟩ := hcon
  set σ₀ : ℝ := u t₀ x₀ - v t₀ x₀
  have hσ₀ : 0 < σ₀ := sub_pos.mpr hgt
  set η : ℝ := σ₀ / (8 * (T + 1))
  have hη : 0 < η := by positivity
  set lam : ℝ := 2 * M_f + 1
  have hlam : 0 < lam := by linarith
  set δ : ℝ := σ₀ / (8 * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2))
  have hδ : 0 < δ := by positivity
  let B : ℝ → H → ℝ := fun t x ↦ δ * Real.exp (lam * t) * (1 + ‖x‖ ^ 2)
  have hB_pos : ∀ t x, 0 < B t x := fun t x ↦ by dsimp [B]; positivity
  have hB_t : ∀ s y, HasDerivAt (fun σ ↦ B σ y) (lam * B s y) s := fun s y ↦ by
    have h1 : HasDerivAt (fun σ : ℝ ↦ lam * σ) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    have h2 : HasDerivAt (fun σ : ℝ ↦ Real.exp (lam * σ)) (Real.exp (lam * s) * lam) s :=
      (Real.hasDerivAt_exp _).comp s h1
    exact ((h2.const_mul δ).mul_const (1 + ‖y‖ ^ 2)).congr_deriv (by dsimp [B]; ring)
  have hB_x : ∀ s y, HasFDerivAt (fun z ↦ B s z)
      (innerSL ℝ ((2 * δ * Real.exp (lam * s)) • y)) y := fun s y ↦ by
    have h0 := (hasFDerivAt_norm_sq_sub_e2e (0 : H) y).const_add 1
    have h := h0.const_mul (δ * Real.exp (lam * s))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [B, sub_zero])
    ext w
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      smul_eq_mul, sub_zero]
    ring
  have hB_cont : Continuous (Function.uncurry B) := by dsimp [B]; fun_prop
  have hgap0 : σ₀ / 2 ≤ u t₀ x₀ - v t₀ x₀ - B t₀ x₀ - η * t₀ := by
    have h1 : B t₀ x₀ ≤ σ₀ / 8 := by
      dsimp [B]
      have hexp : Real.exp (lam * t₀) ≤ Real.exp (lam * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀.2 hlam.le)
      calc δ * Real.exp (lam * t₀) * (1 + ‖x₀‖ ^ 2)
          ≤ δ * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hδ.le) (by positivity)
        _ = σ₀ / 8 := by dsimp [δ]; field_simp
    have h2 : η * t₀ ≤ σ₀ / 8 := by
      dsimp [η]
      calc σ₀ / (8 * (T + 1)) * t₀
          ≤ σ₀ / (8 * (T + 1)) * (T + 1) := by gcongr; linarith [ht₀.2]
        _ = σ₀ / 8 := by field_simp
    linarith
  set R : ℝ := (2 * M + 1) / δ + 1
  have houtside : ∀ t ∈ Icc 0 T, ∀ x : H, R < ‖x‖ →
      u t x - v t x - B t x - η * t ≤ 0 := fun t ht x hx ↦ by
    have h1 : u t x - v t x ≤ 2 * M := by linarith [hugrowth t ht x, hvgrowth t ht x]
    have h2 : δ * (1 + ‖x‖ ^ 2) ≤ B t x := by
      dsimp [B]
      have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam.le ht.1)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h3 : 2 * M ≤ δ * (1 + ‖x‖ ^ 2) := by
      have hRx : (2 * M + 1) / δ ≤ ‖x‖ := by dsimp [R] at hx; linarith
      have hdx : 2 * M + 1 ≤ δ * ‖x‖ := by have := (div_le_iff₀ hδ).mp hRx; linarith
      have h1x : 1 ≤ ‖x‖ := by
        have : 1 ≤ R := by dsimp [R]; linarith [show 0 ≤ (2 * M + 1) / δ by positivity]
        linarith
      nlinarith [norm_nonneg x]
    have h4 : 0 ≤ η * t := mul_nonneg hη.le ht.1
    linarith
  set R₁ : ℝ := R + 1
  set K : Set (ℝ × H) := Icc 0 T ×ˢ Metric.closedBall (0 : H) R₁
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R₁)
  let G : ℝ → ℝ → H → ℝ → H → ℝ := fun ε_val t x s y ↦
    u t x - v s y - ((t - s) ^ 2 + ‖x - y‖ ^ 2) / (2 * ε_val) - B t x - η * t
  set ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hεtend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx₀_in_K : (t₀, x₀) ∈ K := by
    refine ⟨ht₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    have := houtside t₀ ht₀ x₀ (by dsimp [R₁] at hlt; linarith); linarith
  have hKK_ne : (K ×ˢ K).Nonempty := ⟨((t₀, x₀), (t₀, x₀)), ⟨hx₀_in_K, hx₀_in_K⟩⟩
  have hmax_ex : ∀ n : ℕ, ∃ w ∈ K ×ˢ K,
      IsMaxOn (fun z : (ℝ × H) × (ℝ × H) ↦ G (ε n) z.1.1 z.1.2 z.2.1 z.2.2) (K ×ˢ K) w := by
    intro n
    have hcont : ContinuousOn
        (fun z : (ℝ × H) × (ℝ × H) ↦ G (ε n) z.1.1 z.1.2 z.2.1 z.2.2) (K ×ˢ K) := by
      have huK : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ u z.1.1 z.1.2) (K ×ˢ K) :=
        (hu.mono (prod_mono_right (subset_univ _))).comp continuous_fst.continuousOn
          fun z hz ↦ hz.1
      have hvK : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ v z.2.1 z.2.2) (K ×ˢ K) :=
        (hv.mono (prod_mono_right (subset_univ _))).comp continuous_snd.continuousOn
          fun z hz ↦ hz.2
      have hB1 : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ B z.1.1 z.1.2) (K ×ˢ K) :=
        (hB_cont.comp continuous_fst).continuousOn
      have hpen : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦
          ((z.1.1 - z.2.1) ^ 2 + ‖z.1.2 - z.2.2‖ ^ 2) / (2 * ε n)) (K ×ˢ K) := by fun_prop
      have hlin : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ η * z.1.1) (K ×ˢ K) := by fun_prop
      exact (((huK.sub hvK).sub hpen).sub hB1).sub hlin
    exact (hKc.prod hKc).exists_isMaxOn hKK_ne hcont
  choose W hWK hWmax using hmax_ex
  have hDbd : ∀ p ∈ K, ∀ q ∈ K, u p.1 p.2 - v q.1 q.2 - B p.1 p.2 - η * p.1 ≤ 2 * M :=
    fun p hp q hq ↦ by
      have h1 := hugrowth p.1 hp.1 p.2
      have h2 := hvgrowth q.1 hq.1 q.2
      have h3 := hB_pos p.1 p.2
      have h4 : 0 ≤ η * p.1 := mul_nonneg hη.le hp.1.1
      linarith
  have hGge : ∀ n, σ₀ / 2 ≤ G (ε n) (W n).1.1 (W n).1.2 (W n).2.1 (W n).2.2 := fun n ↦ by
    have h := hWmax n (show ((t₀, x₀), (t₀, x₀)) ∈ K ×ˢ K from ⟨hx₀_in_K, hx₀_in_K⟩)
    have hdiag : G (ε n) t₀ x₀ t₀ x₀ = u t₀ x₀ - v t₀ x₀ - B t₀ x₀ - η * t₀ := by simp [G]
    exact hgap0.trans (hdiag ▸ h)
  have hpen : ∀ n,
      ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2 ≤ 4 * M * ε n := fun n ↦ by
    have hge := hGge n
    have hbd := hDbd (W n).1 (hWK n).1 (W n).2 (hWK n).2
    have hεn : 0 < 2 * ε n := by linarith [hεpos n]
    dsimp [G] at hge
    have hle : ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2 ≤
        (2 * M) * (2 * ε n) := by rw [← div_le_iff₀ hεn]; linarith
    linarith
  have hdtend : Tendsto
      (fun n ↦ ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) hpen (by simpa using hεtend.const_mul (4 * M))
  obtain ⟨A, hAK, ρ, hρmono, hρtend⟩ := (hKc.prod hKc).tendsto_subseq hWK
  have hA1 : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝 A.1) := (continuous_fst.tendsto _).comp hρtend
  have hA2 : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.2) := (continuous_snd.tendsto _).comp hρtend
  have hd0 : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
      + ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) atTop (𝓝 0) :=
    hdtend.comp hρmono.tendsto_atTop
  have hAeq : A.1 = A.2 := by
    have h1 : A.1.1 = A.2.1 := by
      have hsq : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun n ↦ by linarith [sq_nonneg ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖]) hd0
      have hzero : Tendsto (fun n ↦ (W (ρ n)).1.1 - (W (ρ n)).2.1) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (((continuous_fst.tendsto _).comp hA1).sub ((continuous_fst.tendsto _).comp hA2)) hzero)
    have h2 : A.1.2 = A.2.2 := by
      have hsq : Tendsto (fun n ↦ ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun n ↦ by linarith [sq_nonneg ((W (ρ n)).1.1 - (W (ρ n)).2.1)]) hd0
      have hzero : Tendsto (fun n ↦ (W (ρ n)).1.2 - (W (ρ n)).2.2) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt)
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (((continuous_snd.tendsto _).comp hA1).sub ((continuous_snd.tendsto _).comp hA2)) hzero)
    exact Prod.ext h1 h2
  have hA_gap : σ₀ / 2 ≤ u A.1.1 A.1.2 - v A.1.1 A.1.2 - B A.1.1 A.1.2 - η * A.1.1 := by
    have hlim : Tendsto
        (fun n ↦ u (W (ρ n)).1.1 (W (ρ n)).1.2 - v (W (ρ n)).2.1 (W (ρ n)).2.2
          - B (W (ρ n)).1.1 (W (ρ n)).1.2 - η * (W (ρ n)).1.1)
        atTop (𝓝 (u A.1.1 A.1.2 - v A.1.1 A.1.2 - B A.1.1 A.1.2 - η * A.1.1)) := by
      have huA : Tendsto (fun n ↦ u (W (ρ n)).1.1 (W (ρ n)).1.2) atTop (𝓝 (u A.1.1 A.1.2)) :=
        (hu A.1 ⟨hAK.1.1, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA1
            (Eventually.of_forall fun n ↦ ⟨(hWK (ρ n)).1.1, mem_univ _⟩))
      have hvA : Tendsto (fun n ↦ v (W (ρ n)).2.1 (W (ρ n)).2.2) atTop (𝓝 (v A.1.1 A.1.2)) :=
        (hv A.1 ⟨hAK.1.1, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hAeq.symm ▸ hA2)
            (Eventually.of_forall fun n ↦ ⟨(hWK (ρ n)).2.1, mem_univ _⟩))
      have hBA : Tendsto (fun n ↦ B (W (ρ n)).1.1 (W (ρ n)).1.2) atTop (𝓝 (B A.1.1 A.1.2)) :=
        (hB_cont.tendsto _).comp hA1
      have hlinA : Tendsto (fun n ↦ η * (W (ρ n)).1.1) atTop (𝓝 (η * A.1.1)) :=
        ((continuous_const.mul continuous_fst).tendsto _).comp hA1
      exact ((huA.sub hvA).sub hBA).sub hlinA
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hge := hGge (ρ n)
    have hpn : 0 ≤ (((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
        + ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) / (2 * ε (ρ n)) := by
      have := hεpos (ρ n); positivity
    dsimp [G] at hge; linarith
  have hAt_pos : 0 < A.1.1 := by
    rcases eq_or_lt_of_le hAK.1.1.1 with h0 | hpos
    · have hi := hinit A.1.2; rw [← h0] at hA_gap
      have hB0 : 0 < B 0 A.1.2 := hB_pos 0 A.1.2; linarith
    · exact hpos
  have hAx_lt : ‖A.1.2‖ < R₁ := by
    by_contra hge; push Not at hge
    have hout := houtside A.1.1 hAK.1.1 A.1.2 (by dsimp [R₁] at hge; linarith); linarith
  have hA2' : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.1) := hAeq.symm ▸ hA2
  have ht1 : ∀ᶠ n in atTop, 0 < (W (ρ n)).1.1 :=
    ((continuous_fst.tendsto _).comp hA1).eventually (Ioi_mem_nhds hAt_pos)
  have ht2 : ∀ᶠ n in atTop, 0 < (W (ρ n)).2.1 :=
    ((continuous_fst.tendsto _).comp hA2').eventually (Ioi_mem_nhds hAt_pos)
  have hx1 : ∀ᶠ n in atTop, ‖(W (ρ n)).1.2‖ < R₁ :=
    (((continuous_snd.tendsto _).comp hA1).norm).eventually (Iio_mem_nhds hAx_lt)
  have hx2 : ∀ᶠ n in atTop, ‖(W (ρ n)).2.2‖ < R₁ :=
    (((continuous_snd.tendsto _).comp hA2').norm).eventually (Iio_mem_nhds hAx_lt)
  set C_err : ℝ := (L_f * (2 * K_x) + L_L) * (2 * K_x)
  have hsmall : ∀ᶠ n in atTop, C_err * ε (ρ n) < η :=
    (((hεtend.comp hρmono.tendsto_atTop).const_mul C_err).eventually
      (Iio_mem_nhds (by simpa using hη)))
  obtain ⟨n, htn1, htn2, hxn1, hxn2, herr_n⟩ :=
    (ht1.and (ht2.and (hx1.and (hx2.and hsmall)))).exists
  set m : ℕ := ρ n
  set tb : ℝ := (W m).1.1
  set cb : H := (W m).1.2
  set sb : ℝ := (W m).2.1
  set xb : H := (W m).2.2
  have htb_mem : tb ∈ Ioc 0 T := ⟨htn1, (hWK m).1.1.2⟩
  have hsb_mem : sb ∈ Ioc 0 T := ⟨htn2, (hWK m).2.1.2⟩
  have hεm_pos : 0 < ε m := hεpos m
  have hεm : ε m ≠ 0 := hεm_pos.ne'
  -- Key Lipschitz gradient bound: comparing `(tb, cb, sb, cb) ∈ K × K` with `(tb, cb, sb, xb)`!
  have hcb_xb_le : ‖cb - xb‖ ≤ 2 * K_x * ε m := by
    have hsbcb_K : (sb, cb) ∈ K := ⟨(hWK m).2.1, (hWK m).1.2⟩
    have hm := hWmax m (show ((W m).1, (sb, cb)) ∈ K ×ˢ K from ⟨(hWK m).1, hsbcb_K⟩)
    change G (ε m) tb cb sb cb ≤ G (ε m) tb cb sb xb at hm
    dsimp [G] at hm
    have hsq : ‖cb - xb‖ ^ 2 / (2 * ε m) ≤ v sb cb - v sb xb := by
      rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, add_div] at hm
      linarith
    have hvl := (le_abs_self _).trans (hv_lip sb (hWK m).2.1 cb xb)
    have hmul : ‖cb - xb‖ ^ 2 ≤ 2 * K_x * ε m * ‖cb - xb‖ := by
      have hpos : 0 < 2 * ε m := by linarith
      have := (div_le_iff₀ hpos).mp (hsq.trans hvl)
      linarith
    by_cases h0 : ‖cb - xb‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖cb - xb‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  set r₁ : ℝ := min (R₁ - ‖cb‖) (R₁ - ‖xb‖)
  have hr₁ : 0 < r₁ := lt_min (sub_pos.mpr hxn1) (sub_pos.mpr hxn2)
  have hball_sub_1 : ∀ q : ℝ × H, q ∈ Q ∩ Metric.ball (tb, cb) r₁ → q ∈ K := by
    rintro ⟨t, x⟩ ⟨hqQ, hqB⟩
    refine ⟨hqQ.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖x - cb‖ < r₁ := by
      have hmem : dist (t, x) (tb, cb) < r₁ := Metric.mem_ball.mp hqB
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hmem
      exact lt_of_le_of_lt (le_max_right _ _) hmem
    have htri : ‖x‖ ≤ ‖cb‖ + ‖x - cb‖ := by simpa [add_comm] using norm_add_le (x - cb) cb
    linarith [min_le_left (R₁ - ‖cb‖) (R₁ - ‖xb‖)]
  have hball_sub_2 : ∀ q : ℝ × H, q ∈ Q ∩ Metric.ball (sb, xb) r₁ → q ∈ K := by
    rintro ⟨s, y⟩ ⟨hqQ, hqB⟩
    refine ⟨hqQ.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖y - xb‖ < r₁ := by
      have hmem : dist (s, y) (sb, xb) < r₁ := Metric.mem_ball.mp hqB
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hmem
      exact lt_of_le_of_lt (le_max_right _ _) hmem
    have htri : ‖y‖ ≤ ‖xb‖ + ‖y - xb‖ := by simpa [add_comm] using norm_add_le (y - xb) xb
    linarith [min_le_right (R₁ - ‖cb‖) (R₁ - ‖xb‖)]
  set p : H := (ε m)⁻¹ • (cb - xb)
  set gB : H := (2 * δ * Real.exp (lam * tb)) • cb
  have hp_norm : ‖p‖ ≤ 2 * K_x := by
    dsimp [p]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hεm_pos.le)]
    calc (ε m)⁻¹ * ‖cb - xb‖ ≤ (ε m)⁻¹ * (2 * K_x * ε m) :=
          mul_le_mul_of_nonneg_left hcb_xb_le (inv_nonneg.mpr hεm_pos.le)
      _ = 2 * K_x := by field_simp
  have hsub_ineq : (tb - sb) / ε m + lam * B tb cb + η + Ham cb (p + gB) ≤ 0 := by
    refine hsub
      (fun t x ↦ v sb xb + ((t - sb) ^ 2 + ‖x - xb‖ ^ 2) / (2 * ε m) + B t x + η * t)
      (fun t x ↦ (t - sb) / ε m + lam * B t x + η)
      (fun t x ↦ (ε m)⁻¹ • (x - xb) + (2 * δ * Real.exp (lam * t)) • x)
      tb cb htb_mem (mem_univ cb) ?_ ?_ ?_ ?_ ⟨r₁, hr₁, ?_⟩
    · intro s y
      exact ((hasDerivAt_quadPos_e2e sb xb (ε m) (v sb xb) s hεm y).add (hB_t s y)).add
        (by simpa using (hasDerivAt_id s).const_mul η)
    · intro s y
      refine (((hasFDerivAt_quadPos2_e2e sb xb (ε m) (v sb xb) s hεm y).add (hB_x s y)).add_const
        (η * s)).congr_fderiv ?_
      ext w; simp [innerSL_apply_apply]
    · dsimp [B]; fun_prop
    · fun_prop
    · intro q hq
      have hqK := hball_sub_1 q hq
      have hm := hWmax m (show (q, (W m).2) ∈ K ×ˢ K from ⟨hqK, (hWK m).2⟩)
      change G (ε m) q.1 q.2 sb xb ≤ G (ε m) tb cb sb xb at hm
      dsimp [G] at hm
      change u q.1 q.2 - (v sb xb + ((q.1 - sb) ^ 2 + ‖q.2 - xb‖ ^ 2) / (2 * ε m)
          + B q.1 q.2 + η * q.1)
        ≤ u tb cb - (v sb xb + ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m)
          + B tb cb + η * tb)
      linarith
  have hsuper_ineq : 0 ≤ (tb - sb) / ε m + Ham xb p := by
    refine hsuper
      (fun s y ↦ u tb cb - ((tb - s) ^ 2 + ‖cb - y‖ ^ 2) / (2 * ε m) - B tb cb - η * tb)
      (fun s _ ↦ (tb - s) / ε m)
      (fun _ y ↦ (ε m)⁻¹ • (cb - y))
      sb xb hsb_mem (mem_univ xb) ?_ ?_ (by fun_prop) (by fun_prop) ⟨r₁, hr₁, ?_⟩
    · intro s y
      exact ((hasDerivAt_quadNeg_e2e tb cb (ε m) (u tb cb) s hεm y).sub_const (B tb cb)).sub_const
        (η * tb)
    · intro s y
      exact ((hasFDerivAt_quadNeg2_e2e tb cb (ε m) (u tb cb) s hεm y).sub_const (B tb cb)).sub_const
        (η * tb)
    · intro q hq
      have hqK := hball_sub_2 q hq
      have hm := hWmax m (show ((W m).1, q) ∈ K ×ˢ K from ⟨(hWK m).1, hqK⟩)
      change G (ε m) tb cb q.1 q.2 ≤ G (ε m) tb cb sb xb at hm
      dsimp [G] at hm
      change v sb xb - (u tb cb - ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m)
          - B tb cb - η * tb)
        ≤ v q.1 q.2 - (u tb cb - ((tb - q.1) ^ 2 + ‖cb - q.2‖ ^ 2) / (2 * ε m)
          - B tb cb - η * tb)
      linarith
  have hdiff_p : Ham cb p - Ham cb (p + gB) ≤ M_f * ‖gB‖ := by
    have h := hHlip_p cb p (p + gB)
    rw [show ‖p - (p + gB)‖ = ‖gB‖ by simp] at h
    exact (le_abs_self _).trans h
  have hdiff_x : Ham xb p - Ham cb p ≤ C_err * ε m := by
    calc Ham xb p - Ham cb p ≤ |Ham xb p - Ham cb p| := le_abs_self _
      _ ≤ (L_f * ‖p‖ + L_L) * ‖xb - cb‖ := hHlip_x xb cb p
      _ = (L_f * ‖p‖ + L_L) * ‖cb - xb‖ := by rw [norm_sub_rev]
      _ ≤ (L_f * (2 * K_x) + L_L) * (2 * K_x * ε m) :=
          mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hp_norm hLf) le_rfl)
            hcb_xb_le (norm_nonneg _) (by positivity)
      _ = C_err * ε m := by dsimp [C_err]; ring
  have hgB_le : ‖gB‖ ≤ 2 * B tb cb := by
    dsimp [gB, B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hquad : ‖cb‖ ≤ 1 + ‖cb‖ ^ 2 := by nlinarith [sq_nonneg (‖cb‖ - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_left hquad
      (show 0 ≤ 2 * δ * Real.exp (lam * tb) by positivity)
    linarith
  have hlamB : M_f * ‖gB‖ ≤ lam * B tb cb := by
    have hB0 : 0 ≤ B tb cb := (hB_pos tb cb).le
    calc M_f * ‖gB‖ ≤ M_f * (2 * B tb cb) := mul_le_mul_of_nonneg_left hgB_le hMf
      _ = (2 * M_f) * B tb cb := by ring
      _ ≤ (2 * M_f + 1) * B tb cb := mul_le_mul_of_nonneg_right (by linarith) hB0
      _ = lam * B tb cb := rfl
  have h1 : Ham xb p - Ham cb (p + gB) ≤ lam * B tb cb + C_err * ε m := by
    linarith [hdiff_p, hdiff_x, hlamB]
  have h2 : η + (Ham cb (p + gB) - Ham xb p) + lam * B tb cb ≤ 0 := by
    linarith [hsub_ineq, hsuper_ineq]
  linarith [h1, h2, herr_n]

end StateDepComparison

private lemma sSup_sub_sSup_le_of_forall_abs_sub_le {ι : Type*} {s : Set ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hfb : BddAbove (f '' s)) (hgb : BddAbove (g '' s))
    (hfg : ∀ i ∈ s, |f i - g i| ≤ C) :
    |sSup (f '' s) - sSup (g '' s)| ≤ C := by
  have h1 : sSup (f '' s) - sSup (g '' s) ≤ C := by
    have hle : sSup (f '' s) ≤ sSup (g '' s) + C := csSup_le (hs.image _) <| by
      rintro _ ⟨i, hi, rfl⟩
      linarith [(abs_le.mp (hfg i hi)).2, le_csSup hgb ⟨i, hi, rfl⟩]
    linarith
  have h2 : sSup (g '' s) - sSup (f '' s) ≤ C := by
    have hle : sSup (g '' s) ≤ sSup (f '' s) + C := csSup_le (hs.image _) <| by
      rintro _ ⟨i, hi, rfl⟩
      linarith [(abs_le.mp (hfg i hi)).1, le_csSup hfb ⟨i, hi, rfl⟩]
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma sInf_sub_sInf_le_of_forall_abs_sub_le {ι : Type*} {s : Set ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hfb : BddBelow (f '' s)) (hgb : BddBelow (g '' s))
    (hfg : ∀ i ∈ s, |f i - g i| ≤ C) :
    |sInf (f '' s) - sInf (g '' s)| ≤ C := by
  have h1 : sInf (f '' s) - sInf (g '' s) ≤ C := by
    have hle : sInf (f '' s) - C ≤ sInf (g '' s) := le_csInf (hs.image _) <| by
      rintro _ ⟨i, hi, rfl⟩
      linarith [(abs_le.mp (hfg i hi)).2, csInf_le hfb ⟨i, hi, rfl⟩]
    linarith
  have h2 : sInf (g '' s) - sInf (f '' s) ≤ C := by
    have hle : sInf (g '' s) - C ≤ sInf (f '' s) := le_csInf (hs.image _) <| by
      rintro _ ⟨i, hi, rfl⟩
      linarith [(abs_le.mp (hfg i hi)).1, csInf_le hgb ⟨i, hi, rfl⟩]
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma forwardLowerIsaacs_lipschitz_x
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData H U W) (x y p : H) :
    |forwardLowerIsaacs G.f G.L G.uSet G.wSet x p -
      forwardLowerIsaacs G.f G.L G.uSet G.wSet y p| ≤ (G.L_f * ‖p‖ + G.L_L) * ‖x - y‖ := by
  have hC : 0 ≤ (G.L_f * ‖p‖ + G.L_L) * ‖x - y‖ := by
    have := G.hLf; have := G.hLL; positivity
  have hker : ∀ u ∈ G.uSet, ∀ w ∈ G.wSet,
      |isaacsKernel G.f G.L x p u w - isaacsKernel G.f G.L y p u w| ≤
        (G.L_f * ‖p‖ + G.L_L) * ‖x - y‖ := fun u hu w hw ↦ by
    have heq : isaacsKernel G.f G.L x p u w - isaacsKernel G.f G.L y p u w =
        inner ℝ p (G.f x u w - G.f y u w) - (G.L x u w - G.L y u w) := by
      dsimp [isaacsKernel]; rw [inner_sub_right]; ring
    rw [heq]
    have h1 : |inner ℝ p (G.f x u w - G.f y u w)| ≤ ‖p‖ * (G.L_f * ‖x - y‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (G.hf_lip x y u hu w hw) (norm_nonneg p))
    have h2 : |G.L x u w - G.L y u w| ≤ G.L_L * ‖x - y‖ := G.hL_lip x y u hu w hw
    have ha := abs_sub (inner ℝ p (G.f x u w - G.f y u w)) (G.L x u w - G.L y u w)
    linarith
  have hba : ∀ z : H, ∀ w ∈ G.wSet,
      BddAbove ((fun u ↦ isaacsKernel G.f G.L z p u w) '' G.uSet) := fun z w hw ↦
    ⟨‖p‖ * G.M_f + G.M_L, by
      rintro _ ⟨u, hu, rfl⟩; dsimp [isaacsKernel]
      have h1 := (real_inner_le_norm p (G.f z u w)).trans
        (mul_le_mul_of_nonneg_left (G.hf_bd z u hu w hw) (norm_nonneg p))
      have h2 := (abs_le.mp (G.hL_bd z u hu w hw)).1
      linarith⟩
  have hbb : ∀ z : H,
      BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel G.f G.L z p u w) '' G.uSet)) '' G.wSet) :=
    fun z ↦ ⟨-(‖p‖ * G.M_f + G.M_L), by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u₀, hu₀⟩ := G.uSet_ne
      have h1 := (abs_le.mp ((abs_real_inner_le_norm p (G.f z u₀ w)).trans
        (mul_le_mul_of_nonneg_left (G.hf_bd z u₀ hu₀ w hw) (norm_nonneg p)))).1
      have h2 := (abs_le.mp (G.hL_bd z u₀ hu₀ w hw)).2
      exact (show -(‖p‖ * G.M_f + G.M_L) ≤ isaacsKernel G.f G.L z p u₀ w by
        dsimp [isaacsKernel]; linarith).trans (le_csSup (hba z w hw) ⟨u₀, hu₀, rfl⟩)⟩
  unfold forwardLowerIsaacs
  exact sInf_sub_sInf_le_of_forall_abs_sub_le G.wSet_ne hC (hbb x) (hbb y) fun w hw ↦
    sSup_sub_sSup_le_of_forall_abs_sub_le G.uSet_ne hC (hba x w hw) (hba y w hw)
      fun u hu ↦ hker u hu w hw

/-- **Unconditional Evans–Souganidis (1984) weak value ordering (`V⁻ ≤ V⁺`)** on any
finite-dimensional real inner-product space `H` with **state-dependent** bounded Lipschitz dynamics
`(f, L)` and bounded Lipschitz terminal payoff `g` (NO Isaacs condition, NO `hf_ind`, NO `hL_ind`,
NO assumed `hdpp`, NO assumed `hl_sub`/`hl_sup`/`hu_sub`/`hu_sup`, NO assumed continuity/growth/
initial condition!). Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.5" (relation := exact)]
theorem evans_souganidis_value_le
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData H U W) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, ∀ x : H, G.ekLowerVal t x ≤ G.ekUpperVal t x := by
  let Ham : H → H → ℝ := fun x p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet x p
  have hba : ∀ x p : H, ∀ w ∈ G.wSet,
      BddAbove ((fun u ↦ isaacsKernel G.f G.L x p u w) '' G.uSet) := fun x p w hw ↦
    ⟨‖p‖ * G.M_f + G.M_L, by
      rintro _ ⟨u, hu, rfl⟩; dsimp [isaacsKernel]
      have h1 := (real_inner_le_norm p (G.f x u w)).trans
        (mul_le_mul_of_nonneg_left (G.hf_bd x u hu w hw) (norm_nonneg p))
      have h2 := (abs_le.mp (G.hL_bd x u hu w hw)).1
      linarith⟩
  have hbb : ∀ x p : H, ∀ u ∈ G.uSet,
      BddBelow ((fun w ↦ isaacsKernel G.f G.L x p u w) '' G.wSet) := fun x p u hu ↦
    ⟨-(‖p‖ * G.M_f + G.M_L), by
      rintro _ ⟨w, hw, rfl⟩; dsimp [isaacsKernel]
      have h1 := (abs_le.mp ((abs_real_inner_le_norm p (G.f x u w)).trans
        (mul_le_mul_of_nonneg_left (G.hf_bd x u hu w hw) (norm_nonneg p)))).1
      have h2 := (abs_le.mp (G.hL_bd x u hu w hw)).2
      linarith⟩
  have hH_le : ∀ x p : H, forwardUpperIsaacs G.f G.L G.uSet G.wSet x p ≤ Ham x p := fun x p ↦
    forwardUpperIsaacs_le_forwardLowerIsaacs G.uSet_ne G.wSet_ne (hba x p) (hbb x p)
  have hH_lip_p : ∀ x p q : H, |Ham x p - Ham x q| ≤ G.M_f * ‖p - q‖ := fun x p q ↦
    forwardLowerIsaacs_lipschitz_p G.uSet_ne G.wSet_ne
      (fun u hu w hw ↦ G.hf_bd x u hu w hw) (fun u hu w hw ↦ G.hL_bd x u hu w hw)
  have hH_lip_x : ∀ x y p : H, |Ham x p - Ham y p| ≤ (G.L_f * ‖p‖ + G.L_L) * ‖x - y‖ :=
    fun x y p ↦ forwardLowerIsaacs_lipschitz_x G x y p
  have hVl_sol := G.ekLowerVal_isLocalSolutionOn T
  have hVu_sol := G.ekUpperVal_isLocalSolutionOn T
  have hVu_sup : IsLocalSupersolutionOn (fun x _ p ↦ Ham x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekUpperVal := by
    intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    have h1 := hVu_sol.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    have h2 := hH_le x (φx t x)
    dsimp only [Ham] at h1 ⊢
    linarith
  set M : ℝ := G.M_L * T + G.M_g
  have hM : 0 ≤ M := by have := G.hML; have := G.hMg; positivity
  set K_x : ℝ := (G.L_L * T + G.L_g) * Real.exp (G.L_f * T)
  have hKx : 0 ≤ K_x := by have := G.hLL; have := G.hLg; positivity
  exact comparison_cauchy_state_dep Ham T G.M_f G.L_f G.L_L M K_x hT G.hMf G.hLf G.hLL hM hKx
    hH_lip_p hH_lip_x G.ekLowerVal G.ekUpperVal G.ekLowerVal_continuousOn G.ekUpperVal_continuousOn
    (fun t ht x ↦ (abs_le.mp (G.ekLowerVal_abs_le ht.1 x)).2.trans (by
      have := G.hML; nlinarith [ht.2]))
    (fun t ht x ↦ by
      have h1 := (abs_le.mp (G.ekUpperVal_abs_le ht.1 x)).1
      have := G.hML; nlinarith [ht.2])
    (fun t ht x y ↦ (G.ekUpperVal_lipschitz_x ht.1 x y).trans (by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left ht.2 G.hLL) le_rfl)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 G.hLf))
        (Real.exp_nonneg _) (by have := G.hLL; have := G.hLg; nlinarith [ht.1, ht.2])))
    hVl_sol.1 hVu_sup (fun x ↦ by rw [G.ekLowerVal_zero, G.ekUpperVal_zero])

/-- **Unconditional Evans–Souganidis (1984) Theorem 4.1 (`V⁻ = V⁺`)**!
For any `G : ODEGameData H U W` on a finite-dimensional real inner-product space `H` with
**state-dependent** bounded Lipschitz dynamics `(f, L)` and bounded Lipschitz terminal payoff `g`
satisfying the pointwise Isaacs condition `H⁻(x, p) = H⁺(x, p)`:
1. **`∀ t ∈ Icc 0 T, ∀ x : H, G.ekLowerVal t x = G.ekUpperVal t x`** (existence of value);
2. **`G.ekLowerVal` is a viscosity solution of `∂ₜV + H⁻(x, DV) = 0`** on `[0, T] × H`;
3. **`G.ekLowerVal` is jointly continuous on `[0, T] × H`** and **`G.ekLowerVal 0 x = G.g x`**.
**ZERO `hf_ind`, ZERO `hL_ind`, ZERO `hdpp`, ZERO `hsub`/`hsup`, ZERO `hl_sub`/`hl_sup`/`hu_sub`/
`hu_sup`, ZERO assumed continuity, growth, or initial-condition hypotheses!** Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.5" (relation := exact)]
theorem evans_souganidis_value_eq
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData H U W) {T : ℝ} (hT : 0 ≤ T)
    (hisaacs : ∀ x p : H,
      SatisfiesForwardIsaacsCondition G.f G.L G.uSet G.wSet x p) :
    (∀ t ∈ Icc 0 T, ∀ x : H, G.ekLowerVal t x = G.ekUpperVal t x) ∧
    IsLocalSolutionOn (fun x _ p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal ∧
    ContinuousOn (Function.uncurry G.ekLowerVal) (Icc 0 T ×ˢ univ) ∧
    (∀ x : H, G.ekLowerVal 0 x = G.g x) := by
  let Ham : H → H → ℝ := fun x p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet x p
  have hH_lip_p : ∀ x p q : H, |Ham x p - Ham x q| ≤ G.M_f * ‖p - q‖ := fun x p q ↦
    forwardLowerIsaacs_lipschitz_p G.uSet_ne G.wSet_ne
      (fun u hu w hw ↦ G.hf_bd x u hu w hw) (fun u hu w hw ↦ G.hL_bd x u hu w hw)
  have hH_lip_x : ∀ x y p : H, |Ham x p - Ham y p| ≤ (G.L_f * ‖p‖ + G.L_L) * ‖x - y‖ :=
    fun x y p ↦ forwardLowerIsaacs_lipschitz_x G x y p
  have hVl_sol := G.ekLowerVal_isLocalSolutionOn T
  have hVu_sol' := G.ekUpperVal_isLocalSolutionOn T
  have hVu_sub : IsLocalSubsolutionOn (fun x _ p ↦ Ham x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekUpperVal :=
    fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmax ↦ by
      have h := hVu_sol'.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
      dsimp only [Ham] at h ⊢
      rw [hisaacs x (φx t x)] at h
      exact h
  set M : ℝ := G.M_L * T + G.M_g
  have hM : 0 ≤ M := by have := G.hML; have := G.hMg; positivity
  set K_x : ℝ := (G.L_L * T + G.L_g) * Real.exp (G.L_f * T)
  have hKx : 0 ≤ K_x := by have := G.hLL; have := G.hLg; positivity
  have hle := evans_souganidis_value_le G hT
  have hge : ∀ t ∈ Icc 0 T, ∀ x : H, G.ekUpperVal t x ≤ G.ekLowerVal t x :=
    comparison_cauchy_state_dep Ham T G.M_f G.L_f G.L_L M K_x hT G.hMf G.hLf G.hLL hM hKx
      hH_lip_p hH_lip_x G.ekUpperVal G.ekLowerVal
      G.ekUpperVal_continuousOn G.ekLowerVal_continuousOn
      (fun t ht x ↦ (abs_le.mp (G.ekUpperVal_abs_le ht.1 x)).2.trans (by
        have := G.hML; nlinarith [ht.2]))
      (fun t ht x ↦ by
        have h1 := (abs_le.mp (G.ekLowerVal_abs_le ht.1 x)).1
        have := G.hML; nlinarith [ht.2])
      (fun t ht x y ↦ (G.ekLowerVal_lipschitz_x ht.1 x y).trans (by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left ht.2 G.hLL) le_rfl)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 G.hLf))
          (Real.exp_nonneg _) (by have := G.hLL; have := G.hLg; nlinarith [ht.1, ht.2])))
      hVu_sub hVl_sol.2 (fun x ↦ by rw [G.ekLowerVal_zero, G.ekUpperVal_zero])
  exact ⟨fun t ht x ↦ le_antisymm (hle t ht x) (hge t ht x), hVl_sol,
    G.ekLowerVal_continuousOn, G.ekLowerVal_zero⟩

/-! ### Part 4: Exact nonlinear Isaacs Hamiltonian on arbitrary real Hilbert space `H` -/

/-- **Exact asymmetric simple-motion Isaacs condition on any real inner-product space `H`**:
for `f(u, w) = u - w`, `L = 0`, `uSet = closedBall 0 v_u`, `wSet = closedBall 0 v_w`
(`v_u ≥ 0, v_w ≥ 0`):
**`forwardLowerIsaacs = (v_u - v_w) * ‖p‖ = forwardUpperIsaacs`**! Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII (Exact Isaacs condition for simple motion)"]
theorem simple_motion_isaacs_condition {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v_u v_w : ℝ} (hvu : 0 ≤ v_u) (hvw : 0 ≤ v_w) (x p : H) :
    let uSet := Metric.closedBall (0 : H) v_u
    let wSet := Metric.closedBall (0 : H) v_w
    let f : H → H → H → H := fun _ u w ↦ u - w
    let L : H → H → H → ℝ := fun _ _ _ ↦ 0
    forwardLowerIsaacs f L uSet wSet x p = (v_u - v_w) * ‖p‖ ∧
    forwardUpperIsaacs f L uSet wSet x p = (v_u - v_w) * ‖p‖ := by
  intro uSet wSet f L
  have hsSup_add : ∀ (s : Set ℝ) (c : ℝ), s.Nonempty → BddAbove s →
      sSup ((fun t ↦ t + c) '' s) = sSup s + c := fun s c hne hbd ↦
    le_antisymm
      (csSup_le (hne.image _) fun _ ⟨t, ht, he⟩ ↦ by rw [← he]; linarith [le_csSup hbd ht])
      (by
        have : sSup s ≤ sSup ((fun t ↦ t + c) '' s) - c :=
          csSup_le hne fun t ht ↦ by
            have hbd' : BddAbove ((fun t ↦ t + c) '' s) := by
              obtain ⟨M, hM⟩ := hbd
              exact ⟨M + c, fun _ ⟨r, hr, he⟩ ↦ by rw [← he]; linarith [hM hr]⟩
            linarith [le_csSup hbd' ⟨t, ht, rfl⟩]
        linarith)
  have hsInf_add : ∀ (s : Set ℝ) (c : ℝ), s.Nonempty → BddBelow s →
      sInf ((fun t ↦ t + c) '' s) = sInf s + c := fun s c hne hbd ↦
    le_antisymm
      (by
        have : sInf ((fun t ↦ t + c) '' s) - c ≤ sInf s :=
          le_csInf hne fun t ht ↦ by
            have hbd' : BddBelow ((fun t ↦ t + c) '' s) := by
              obtain ⟨M, hM⟩ := hbd
              exact ⟨M + c, fun _ ⟨r, hr, he⟩ ↦ by rw [← he]; linarith [hM hr]⟩
            linarith [csInf_le hbd' ⟨t, ht, rfl⟩]
        linarith)
      (le_csInf (hne.image _) fun _ ⟨t, ht, he⟩ ↦ by rw [← he]; linarith [csInf_le hbd ht])
  have hsup_ball : ∀ (r : ℝ), 0 ≤ r →
      sSup ((fun u : H ↦ inner ℝ p u) '' Metric.closedBall (0 : H) r) = r * ‖p‖ := fun r hr ↦ by
    apply le_antisymm
    · refine csSup_le ⟨0, 0, Metric.mem_closedBall_self hr, by simp⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hun : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      calc inner ℝ p u ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
        _ ≤ ‖p‖ * r := mul_le_mul_of_nonneg_left hun (norm_nonneg p)
        _ = r * ‖p‖ := mul_comm _ _
    · by_cases hp : p = 0
      · subst hp
        rw [norm_zero, mul_zero]
        exact le_csSup ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
          ⟨0, Metric.mem_closedBall_self hr, by simp⟩
      · have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
        let uStar : H := (r / ‖p‖) • p
        have hu_mem : uStar ∈ Metric.closedBall (0 : H) r := by
          rw [Metric.mem_closedBall, dist_zero_right]
          dsimp [uStar]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpn.le), div_mul_cancel₀ _ hpn.ne']
        have hval : inner ℝ p uStar = r * ‖p‖ := by
          dsimp [uStar]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hpn.ne']
        have hbdd : BddAbove ((fun u : H ↦ inner ℝ p u) '' Metric.closedBall (0 : H) r) :=
          ⟨r * ‖p‖, by
            rintro _ ⟨u, hu, rfl⟩
            have hun : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
            calc inner ℝ p u ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
              _ ≤ ‖p‖ * r := mul_le_mul_of_nonneg_left hun (norm_nonneg p)
              _ = r * ‖p‖ := mul_comm _ _⟩
        rw [← hval]; exact le_csSup hbdd ⟨uStar, hu_mem, rfl⟩
  have hinf_ball : ∀ (r : ℝ), 0 ≤ r →
      sInf ((fun w : H ↦ -inner ℝ p w) '' Metric.closedBall (0 : H) r) = -(r * ‖p‖) := fun r hr ↦ by
    have hset : (fun w : H ↦ -inner ℝ p w) '' Metric.closedBall (0 : H) r =
        -((fun w : H ↦ inner ℝ p w) '' Metric.closedBall (0 : H) r) := by
      ext a; simp only [Set.mem_image, Set.mem_neg]
      constructor <;> rintro ⟨w, hw, he⟩ <;> exact ⟨w, hw, by linarith⟩
    rw [hset, Real.sInf_neg, hsup_ball r hr]
  have hk : ∀ u w : H, isaacsKernel f L x p u w = inner ℝ p u - inner ℝ p w := fun u w ↦ by
    dsimp [isaacsKernel, f, L]; rw [inner_sub_right]; ring
  constructor
  · unfold forwardLowerIsaacs
    have hinner : ∀ w : H,
        sSup ((fun u ↦ isaacsKernel f L x p u w) '' uSet) = v_u * ‖p‖ - inner ℝ p w := fun w ↦ by
      have heq : (fun u ↦ isaacsKernel f L x p u w) '' uSet =
          (fun t ↦ t + (-inner ℝ p w)) '' ((fun u ↦ inner ℝ p u) '' uSet) := by
        rw [Set.image_image]; ext a; simp only [Set.mem_image]
        constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u, hu, by rw [hk]; ring⟩
      have hbd : BddAbove ((fun u ↦ inner ℝ p u) '' uSet) :=
        ⟨v_u * ‖p‖, by
          rintro _ ⟨u, hu, rfl⟩
          have hun : ‖u‖ ≤ v_u := by simpa [uSet, Metric.mem_closedBall, dist_zero_right] using hu
          calc inner ℝ p u ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
            _ ≤ ‖p‖ * v_u := mul_le_mul_of_nonneg_left hun (norm_nonneg p)
            _ = v_u * ‖p‖ := mul_comm _ _⟩
      rw [heq, hsSup_add _ _ (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hvu⟩) hbd,
        hsup_ball v_u hvu]; ring
    have houter : (fun w ↦ sSup ((fun u ↦ isaacsKernel f L x p u w) '' uSet)) '' wSet =
        (fun t ↦ t + v_u * ‖p‖) '' ((fun w ↦ -inner ℝ p w) '' wSet) := by
      rw [Set.image_image]; ext a; simp only [Set.mem_image]
      constructor <;> rintro ⟨w, hw, rfl⟩ <;> exact ⟨w, hw, by rw [hinner w]; ring⟩
    have hbd : BddBelow ((fun w ↦ -inner ℝ p w) '' wSet) :=
      ⟨-(v_w * ‖p‖), by
        rintro _ ⟨w, hw, rfl⟩
        have hwn : ‖w‖ ≤ v_w := by simpa [wSet, Metric.mem_closedBall, dist_zero_right] using hw
        have := (real_inner_le_norm p w).trans (mul_le_mul_of_nonneg_left hwn (norm_nonneg p))
        linarith⟩
    rw [houter, hsInf_add _ _ (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hvw⟩) hbd,
      hinf_ball v_w hvw]; ring
  · unfold forwardUpperIsaacs
    have hinner : ∀ u : H,
        sInf ((fun w ↦ isaacsKernel f L x p u w) '' wSet) = inner ℝ p u - v_w * ‖p‖ := fun u ↦ by
      have heq : (fun w ↦ isaacsKernel f L x p u w) '' wSet =
          (fun t ↦ t + inner ℝ p u) '' ((fun w ↦ -inner ℝ p w) '' wSet) := by
        rw [Set.image_image]; ext a; simp only [Set.mem_image]
        constructor <;> rintro ⟨w, hw, rfl⟩ <;> exact ⟨w, hw, by rw [hk]; ring⟩
      have hbd : BddBelow ((fun w ↦ -inner ℝ p w) '' wSet) :=
        ⟨-(v_w * ‖p‖), by
          rintro _ ⟨w, hw, rfl⟩
          have hwn : ‖w‖ ≤ v_w := by simpa [wSet, Metric.mem_closedBall, dist_zero_right] using hw
          have := (real_inner_le_norm p w).trans (mul_le_mul_of_nonneg_left hwn (norm_nonneg p))
          linarith⟩
      rw [heq, hsInf_add _ _ (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hvw⟩) hbd,
        hinf_ball v_w hvw]; ring
    have houter : (fun u ↦ sInf ((fun w ↦ isaacsKernel f L x p u w) '' wSet)) '' uSet =
        (fun t ↦ t + (-(v_w * ‖p‖))) '' ((fun u ↦ inner ℝ p u) '' uSet) := by
      rw [Set.image_image]; ext a; simp only [Set.mem_image]
      constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u, hu, by rw [hinner u]; ring⟩
    have hbd : BddAbove ((fun u ↦ inner ℝ p u) '' uSet) :=
      ⟨v_u * ‖p‖, by
        rintro _ ⟨u, hu, rfl⟩
        have hun : ‖u‖ ≤ v_u := by simpa [uSet, Metric.mem_closedBall, dist_zero_right] using hu
        calc inner ℝ p u ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
          _ ≤ ‖p‖ * v_u := mul_le_mul_of_nonneg_left hun (norm_nonneg p)
          _ = v_u * ‖p‖ := mul_comm _ _⟩
    rw [houter, hsSup_add _ _ (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hvu⟩) hbd,
      hsup_ball v_u hvu]; ring

/-- **End-to-end asymmetric simple-motion game value existence on any finite-dimensional real
Hilbert space `H`**: for `f(x, u, w) = u - w`, `L = 0`, compact control balls
`uSet = closedBall 0 v_u`, `wSet = closedBall 0 v_w` (`v_u, v_w ≥ 0`), and ANY bounded Lipschitz
terminal payoff `g : H → ℝ`, constructs the exact `ODEGameData`, verifies the nonlinear Isaacs
condition `H⁻(p) = H⁺(p) = (v_u - v_w) * ‖p‖`, and proves unconditionally that `V⁻ = V⁺` solves
`∂ₜV + (v_u - v_w) * ‖DV‖ = 0` on `[0, T] × H` with `V(0, x) = g x`! Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII (Unconditional simple-motion game value)"]
theorem simple_motion_value_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {v_u v_w M_g L_g T : ℝ} (hvu : 0 ≤ v_u) (hvw : 0 ≤ v_w)
    (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g) (hT : 0 ≤ T)
    (g : H → ℝ) (hg_bd : ∀ x, |g x| ≤ M_g) (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) :
    ∃ G : ODEGameData H H H,
      G.uSet = Metric.closedBall (0 : H) v_u ∧
      G.wSet = Metric.closedBall (0 : H) v_w ∧
      G.f = (fun _ u w ↦ u - w) ∧
      G.L = (fun _ _ _ ↦ 0) ∧
      G.g = g ∧
      (∀ t ∈ Icc 0 T, ∀ x : H, G.ekLowerVal t x = G.ekUpperVal t x) ∧
      IsLocalSolutionOn (fun _ _ p ↦ (v_u - v_w) * ‖p‖)
        (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal ∧
      ContinuousOn (Function.uncurry G.ekLowerVal) (Icc 0 T ×ˢ univ) ∧
      (∀ x : H, G.ekLowerVal 0 x = g x) := by
  let G : ODEGameData H H H := {
    uSet := Metric.closedBall (0 : H) v_u
    wSet := Metric.closedBall (0 : H) v_w
    uSet_ne := ⟨0, Metric.mem_closedBall_self hvu⟩
    wSet_ne := ⟨0, Metric.mem_closedBall_self hvw⟩
    uSet_compact := isCompact_closedBall (0 : H) v_u
    wSet_compact := isCompact_closedBall (0 : H) v_w
    f := fun _ u w ↦ u - w
    L := fun _ _ _ ↦ 0
    g := g
    M_f := v_u + v_w
    L_f := 0
    M_L := 0
    L_L := 0
    M_g := M_g
    L_g := L_g
    hMf := by linarith
    hLf := le_rfl
    hML := le_rfl
    hLL := le_rfl
    hMg := hMg
    hLg := hLg
    hf_bd := fun _ u hu w hw ↦ by
      have hun : ‖u‖ ≤ v_u := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hwn : ‖w‖ ≤ v_w := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      calc ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
        _ ≤ v_u + v_w := add_le_add hun hwn
    hf_lip := fun _ _ _ _ _ _ ↦ by simp
    hL_bd := fun _ _ _ _ _ ↦ by simp
    hL_lip := fun _ _ _ _ _ _ ↦ by simp
    hg_bd := hg_bd
    hg_lip := hg_lip
    hf_cont := fun _ ↦ (continuous_fst.sub continuous_snd).continuousOn
    hL_cont := fun _ ↦ continuousOn_const
  }
  have hisaacs : ∀ x p : H, SatisfiesForwardIsaacsCondition G.f G.L G.uSet G.wSet x p :=
    fun x p ↦ by
      have h := simple_motion_isaacs_condition (H := H) hvu hvw x p
      exact h.2.trans h.1.symm
  obtain ⟨heq, hsol, hcont, hinit⟩ := evans_souganidis_value_eq G hT hisaacs
  have hham : ∀ x p : H, forwardLowerIsaacs G.f G.L G.uSet G.wSet x p = (v_u - v_w) * ‖p‖ :=
    fun x p ↦ (simple_motion_isaacs_condition (H := H) hvu hvw x p).1
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, heq, ?_, hcont, hinit⟩
  refine ⟨fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmax ↦ ?_,
          fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmin ↦ ?_⟩
  · simpa [hham x (φx t x)] using hsol.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  · simpa [hham x (φx t x)] using hsol.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin

end OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsE2E
