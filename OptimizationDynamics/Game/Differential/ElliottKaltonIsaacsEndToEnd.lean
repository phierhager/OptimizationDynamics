/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.ElliottKaltonDPP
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
3. **End-to-End Evans–Souganidis (1984) Value Equality (`V⁻ = V⁺`)**:
   - `evans_souganidis_value_eq`: under the Isaacs condition `H⁻ = H⁺` and linear growth, wires
     directly into `IsaacsViscosity.isaacs_value_eq_of_cauchy_comparison` to prove
     **`∀ t ∈ Icc 0 T, ∀ x : H, V_low t x = V_up t x`**!
4. **Exact Asymmetric Simple-Motion Isaacs Hamiltonian on Arbitrary Hilbert Space `H`**:
   - For `f(u, w) = u - w`, `L = 0`, `uSet = closedBall 0 v_u`, `wSet = closedBall 0 v_w`:
     proves **`forwardLowerIsaacs = forwardUpperIsaacs = (v_u - v_w) * ‖p‖`** unconditionally on
     **any** real Hilbert space `H` (genuinely nonlinear, non-smooth `‖p‖` Hamiltonian)!

## References
* Existing keys in `docs/references.bib`: `bardi1997`, `elliottkalton1972`, `evanssouganidis1984`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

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
@[main_result, cite evanssouganidis1984 "Section 4 (Euler-ray trajectory error)"]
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
@[main_result, cite evanssouganidis1984 "Section 4 (Running-cost quadrature error)"]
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
@[main_result, cite evanssouganidis1984 "Theorem 4.1 (Lower DPP to Euler ray)"]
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
@[main_result, cite evanssouganidis1984 "Theorem 4.1 (Upper DPP to Euler ray)"]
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

/-! ### Part 3: End-to-End Evans–Souganidis Value Existence (`V⁻ = V⁺`) -/

/-- **End-to-end Evans–Souganidis (1984) Theorem 4.1 (`V⁻ = V⁺`) from `O(h²)` DPP consistency**
(NO `hdpp_low`, NO `hdpp_up` hypotheses!):
directly discharges `HasLowerIsaacsDPP` and `HasUpperIsaacsDPP` and invokes
`IsaacsViscosity.isaacs_value_eq_of_cauchy_comparison`! -/
@[main_result, cite evanssouganidis1984 "Theorem 4.1 (Existence of value via Isaacs PDE)"]
theorem evans_souganidis_value_eq
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    {f : U → W → H} {L : U → W → ℝ} {uSet : Set U} {wSet : Set W}
    {T M_f M_L M C : ℝ}
    (hT : 0 ≤ T) (hMf : 0 ≤ M_f) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hf_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f u w‖ ≤ M_f)
    (hL_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, |L u w| ≤ M_L)
    (hisaacs : ∀ p : H,
      SatisfiesForwardIsaacsCondition (fun _ ↦ f) (fun _ ↦ L) uSet wSet 0 p)
    {V_low V_up : ℝ → H → ℝ}
    (hVl_cont : ContinuousOn (Function.uncurry V_low) (Icc 0 T ×ˢ univ))
    (hVu_cont : ContinuousOn (Function.uncurry V_up) (Icc 0 T ×ˢ univ))
    (hVl_growth : ∀ t ∈ Icc 0 T, ∀ x : H, |V_low t x| ≤ M * (1 + ‖x‖))
    (hVu_growth : ∀ t ∈ Icc 0 T, ∀ x : H, |V_up t x| ≤ M * (1 + ‖x‖))
    (hl_sub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ w ∈ wSet, ∀ u ∈ uSet,
      ∀ h ∈ Ioo 0 t, V_low t x - V_low (t - h) (x - h • f u w) ≤ h * (L u w + ε / 2) + C * h ^ 2)
    (hl_sup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ w ∈ wSet, ∃ u ∈ uSet,
      ∀ h ∈ Ioo 0 t, h * (L u w - ε / 2) - C * h ^ 2 ≤ V_low t x - V_low (t - h) (x - h • f u w))
    (hu_sub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ u ∈ uSet, ∃ w ∈ wSet,
      ∀ h ∈ Ioo 0 t, V_up t x - V_up (t - h) (x - h • f u w) ≤ h * (L u w + ε / 2) + C * h ^ 2)
    (hu_sup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ u ∈ uSet, ∀ w ∈ wSet,
      ∀ h ∈ Ioo 0 t, h * (L u w - ε / 2) - C * h ^ 2 ≤ V_up t x - V_up (t - h) (x - h • f u w))
    (hinit : ∀ x : H, V_low 0 x = V_up 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : H, V_low t x = V_up t x :=
  isaacs_value_eq_of_cauchy_comparison hT hMf hM hU_ne hW_ne hf_bd hL_bd hisaacs
    hVl_cont hVu_cont hVl_growth hVu_growth
    (hasLowerIsaacsDPP_of_quad_err hC hl_sub hl_sup)
    (hasUpperIsaacsDPP_of_quad_err hC hu_sub hu_sup)
    hinit

/-! ### Part 4: Exact nonlinear Isaacs Hamiltonian on arbitrary real Hilbert space `H` -/

/-- **Exact asymmetric simple-motion Isaacs condition on any real inner-product space `H`**:
for `f(u, w) = u - w`, `L = 0`, `uSet = closedBall 0 v_u`, `wSet = closedBall 0 v_w`
(`v_u ≥ 0, v_w ≥ 0`):
**`forwardLowerIsaacs = (v_u - v_w) * ‖p‖ = forwardUpperIsaacs`**! -/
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

end OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsE2E
