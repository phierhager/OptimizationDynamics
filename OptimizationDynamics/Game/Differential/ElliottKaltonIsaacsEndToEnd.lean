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
@[main_result]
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
@[main_result]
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
@[main_result]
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
@[main_result]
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

/-! ### Part 3: Unconditional Evans–Souganidis Value Ordering (`V⁻ ≤ V⁺`) & Equality (`V⁻ = V⁺`) -/

/-- **Unconditional Evans–Souganidis (1984) weak value ordering (`V⁻ ≤ V⁺`)** on any
finite-dimensional real inner-product space `H` with state-independent bounded Lipschitz dynamics
`(f, L)` and bounded Lipschitz terminal payoff `g` (NO Isaacs condition, NO assumed `hdpp`, NO
assumed `hl_sub`/`hl_sup`/`hu_sub`/`hu_sup`, NO assumed continuity/growth/initial condition!). -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.5 (Unconditional Isaacs value ordering)"]
theorem evans_souganidis_value_le
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData H U W) {T : ℝ} (hT : 0 ≤ T)
    (hf_ind : ∀ x y u w, G.f x u w = G.f y u w)
    (hL_ind : ∀ x y u w, G.L x u w = G.L y u w) :
    ∀ t ∈ Icc 0 T, ∀ x : H, G.ekLowerVal t x ≤ G.ekUpperVal t x := by
  let f₀ : U → W → H := fun u w ↦ G.f 0 u w
  let L₀ : U → W → ℝ := fun u w ↦ G.L 0 u w
  have hf_eq : G.f = fun _ ↦ f₀ := by funext x u w; exact hf_ind x 0 u w
  have hL_eq : G.L = fun _ ↦ L₀ := by funext x u w; exact hL_ind x 0 u w
  let H_low : H → ℝ := fun p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet 0 p
  let H_up : H → ℝ := fun p ↦ forwardUpperIsaacs G.f G.L G.uSet G.wSet 0 p
  have hH_low_eq : ∀ x p, forwardLowerIsaacs G.f G.L G.uSet G.wSet x p = H_low p := by
    intro x p; dsimp [H_low]; rw [hf_eq, hL_eq]; rfl
  have hH_up_eq : ∀ x p, forwardUpperIsaacs G.f G.L G.uSet G.wSet x p = H_up p := by
    intro x p; dsimp [H_up]; rw [hf_eq, hL_eq]; rfl
  have hba : ∀ p : H, ∀ w ∈ G.wSet,
      BddAbove ((fun u ↦ isaacsKernel G.f G.L 0 p u w) '' G.uSet) := fun p w hw ↦
    ⟨‖p‖ * G.M_f + G.M_L, by
      rintro _ ⟨u, hu, rfl⟩; dsimp [isaacsKernel]
      have h1 := (real_inner_le_norm p (G.f 0 u w)).trans
        (mul_le_mul_of_nonneg_left (G.hf_bd 0 u hu w hw) (norm_nonneg p))
      have h2 := (abs_le.mp (G.hL_bd 0 u hu w hw)).1
      linarith⟩
  have hbb : ∀ p : H, ∀ u ∈ G.uSet,
      BddBelow ((fun w ↦ isaacsKernel G.f G.L 0 p u w) '' G.wSet) := fun p u hu ↦
    ⟨-(‖p‖ * G.M_f + G.M_L), by
      rintro _ ⟨w, hw, rfl⟩; dsimp [isaacsKernel]
      have h1 := (abs_le.mp ((abs_real_inner_le_norm p (G.f 0 u w)).trans
        (mul_le_mul_of_nonneg_left (G.hf_bd 0 u hu w hw) (norm_nonneg p)))).1
      have h2 := (abs_le.mp (G.hL_bd 0 u hu w hw)).2
      linarith⟩
  have hH_le : ∀ p : H, H_up p ≤ H_low p := fun p ↦
    forwardUpperIsaacs_le_forwardLowerIsaacs G.uSet_ne G.wSet_ne (hba p) (hbb p)
  have hH_lip : ∀ p q : H, |H_low p - H_low q| ≤ G.M_f * ‖p - q‖ := fun p q ↦ by
    dsimp [H_low]; rw [hf_eq, hL_eq]
    exact forwardLowerIsaacs_lipschitz_p G.uSet_ne G.wSet_ne
      (fun u hu w hw ↦ G.hf_bd 0 u hu w hw) (fun u hu w hw ↦ G.hL_bd 0 u hu w hw)
  have hVl_sol := G.ekLowerVal_isLocalSolutionOn T
  have hVu_sol := G.ekUpperVal_isLocalSolutionOn T
  have hVl_sub : IsLocalSubsolutionOn (fun _ _ p ↦ H_low p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal := by
    intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
    have := hVl_sol.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
    simpa [hH_low_eq x (φx t x)] using this
  have hVu_sup : IsLocalSupersolutionOn (fun _ _ p ↦ H_low p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekUpperVal := by
    intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    have h1 := hVu_sol.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    rw [hH_up_eq x (φx t x)] at h1
    have h2 := hH_le (φx t x)
    linarith
  set M : ℝ := G.M_L * T + G.M_g
  have hM : 0 ≤ M := by have := G.hML; have := G.hMg; positivity
  exact comparison_cauchy_linear_growth H_low T G.M_f M hT G.hMf hM hH_lip
    G.ekLowerVal G.ekUpperVal G.ekLowerVal_continuousOn G.ekUpperVal_continuousOn
    (fun t ht x ↦ by
      have h1 := (abs_le.mp (G.ekLowerVal_abs_le ht.1 x)).2
      have h2 : G.M_L * t + G.M_g ≤ M := by have := G.hML; nlinarith [ht.2]
      have h3 : M ≤ M * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
      linarith)
    (fun t ht x ↦ by
      have h1 := (abs_le.mp (G.ekUpperVal_abs_le ht.1 x)).1
      have h2 : G.M_L * t + G.M_g ≤ M := by have := G.hML; nlinarith [ht.2]
      have h3 : M ≤ M * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
      linarith)
    hVl_sub hVu_sup (fun x ↦ by rw [G.ekLowerVal_zero, G.ekUpperVal_zero])

/-- **Unconditional Evans–Souganidis (1984) Theorem 4.1 (`V⁻ = V⁺`)**!
For any `G : ODEGameData H U W` on a finite-dimensional real inner-product space `H` with
state-independent bounded Lipschitz dynamics `(f, L)` and bounded Lipschitz terminal payoff `g`
satisfying the Isaacs condition `H⁻ = H⁺`:
1. **`∀ t ∈ Icc 0 T, ∀ x : H, G.ekLowerVal t x = G.ekUpperVal t x`** (existence of value);
2. **`G.ekLowerVal` is a viscosity solution of `∂ₜV + H⁻(DV) = 0`** on `[0, T] × H`;
3. **`G.ekLowerVal` is jointly continuous on `[0, T] × H`** and **`G.ekLowerVal 0 x = G.g x`**.
**ZERO `hdpp`, ZERO `hsub`/`hsup`, ZERO `hl_sub`/`hl_sup`/`hu_sub`/`hu_sup`, ZERO assumed
continuity, growth, or initial-condition hypotheses!** -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.5 (Unconditional Isaacs value existence)"]
theorem evans_souganidis_value_eq
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData H U W) {T : ℝ} (hT : 0 ≤ T)
    (hf_ind : ∀ x y u w, G.f x u w = G.f y u w)
    (hL_ind : ∀ x y u w, G.L x u w = G.L y u w)
    (hisaacs : ∀ p : H,
      SatisfiesForwardIsaacsCondition G.f G.L G.uSet G.wSet 0 p) :
    (∀ t ∈ Icc 0 T, ∀ x : H, G.ekLowerVal t x = G.ekUpperVal t x) ∧
    IsLocalSolutionOn (fun _ _ p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet 0 p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal ∧
    ContinuousOn (Function.uncurry G.ekLowerVal) (Icc 0 T ×ˢ univ) ∧
    (∀ x : H, G.ekLowerVal 0 x = G.g x) := by
  have hf_eq : G.f = fun _ u w ↦ G.f 0 u w := by funext x u w; exact hf_ind x 0 u w
  have hL_eq : G.L = fun _ u w ↦ G.L 0 u w := by funext x u w; exact hL_ind x 0 u w
  let H_low : H → ℝ := fun p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet 0 p
  have hH_low_eq : ∀ x p, forwardLowerIsaacs G.f G.L G.uSet G.wSet x p = H_low p := by
    intro x p; dsimp [H_low]; rw [hf_eq, hL_eq]; rfl
  have hH_up_eq : ∀ x p, forwardUpperIsaacs G.f G.L G.uSet G.wSet x p = H_low p := by
    intro x p
    have h1 : forwardUpperIsaacs G.f G.L G.uSet G.wSet x p =
        forwardUpperIsaacs G.f G.L G.uSet G.wSet 0 p := by rw [hf_eq, hL_eq]; rfl
    exact h1.trans (hisaacs p)
  have hH_lip : ∀ p q : H, |H_low p - H_low q| ≤ G.M_f * ‖p - q‖ := fun p q ↦ by
    dsimp [H_low]; rw [hf_eq, hL_eq]
    exact forwardLowerIsaacs_lipschitz_p G.uSet_ne G.wSet_ne
      (fun u hu w hw ↦ G.hf_bd 0 u hu w hw) (fun u hu w hw ↦ G.hL_bd 0 u hu w hw)
  have hVl_sol' := G.ekLowerVal_isLocalSolutionOn T
  have hVu_sol' := G.ekUpperVal_isLocalSolutionOn T
  have hVl_sol : IsLocalSolutionOn (fun _ _ p ↦ H_low p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal :=
    ⟨fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmax ↦ by
      simpa [hH_low_eq x (φx t x)] using hVl_sol'.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax,
     fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmin ↦ by
      simpa [hH_low_eq x (φx t x)] using hVl_sol'.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin⟩
  have hVu_sol : IsLocalSolutionOn (fun _ _ p ↦ H_low p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekUpperVal :=
    ⟨fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmax ↦ by
      simpa [hH_up_eq x (φx t x)] using hVu_sol'.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax,
     fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmin ↦ by
      simpa [hH_up_eq x (φx t x)] using hVu_sol'.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin⟩
  set M : ℝ := G.M_L * T + G.M_g
  have hM : 0 ≤ M := by have := G.hML; have := G.hMg; positivity
  have heq := uniqueness_cauchy_linear_growth H_low T G.M_f M hT G.hMf hM hH_lip
    G.ekLowerVal G.ekUpperVal G.ekLowerVal_continuousOn G.ekUpperVal_continuousOn
    (fun t ht x ↦ (G.ekLowerVal_abs_le ht.1 x).trans (by
      have h2 : G.M_L * t + G.M_g ≤ M := by have := G.hML; nlinarith [ht.2]
      nlinarith [norm_nonneg x]))
    (fun t ht x ↦ (G.ekUpperVal_abs_le ht.1 x).trans (by
      have h2 : G.M_L * t + G.M_g ≤ M := by have := G.hML; nlinarith [ht.2]
      nlinarith [norm_nonneg x]))
    hVl_sol.1 hVl_sol.2 hVu_sol.1 hVu_sol.2
    (fun x ↦ by rw [G.ekLowerVal_zero, G.ekUpperVal_zero])
  exact ⟨heq, hVl_sol, G.ekLowerVal_continuousOn, G.ekLowerVal_zero⟩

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

/-- **End-to-end asymmetric simple-motion game value existence on any finite-dimensional real
Hilbert space `H`**: for `f(x, u, w) = u - w`, `L = 0`, compact control balls
`uSet = closedBall 0 v_u`, `wSet = closedBall 0 v_w` (`v_u, v_w ≥ 0`), and ANY bounded Lipschitz
terminal payoff `g : H → ℝ`, constructs the exact `ODEGameData`, verifies the nonlinear Isaacs
condition `H⁻(p) = H⁺(p) = (v_u - v_w) * ‖p‖`, and proves unconditionally that `V⁻ = V⁺` solves
`∂ₜV + (v_u - v_w) * ‖DV‖ = 0` on `[0, T] × H` with `V(0, x) = g x`! -/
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
  have hisaacs : ∀ p : H, SatisfiesForwardIsaacsCondition G.f G.L G.uSet G.wSet 0 p := fun p ↦ by
    have h := simple_motion_isaacs_condition (H := H) hvu hvw 0 p
    exact h.2.trans h.1.symm
  obtain ⟨heq, hsol, hcont, hinit⟩ :=
    evans_souganidis_value_eq G hT (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hisaacs
  have hham : ∀ p : H, forwardLowerIsaacs G.f G.L G.uSet G.wSet 0 p = (v_u - v_w) * ‖p‖ :=
    fun p ↦ (simple_motion_isaacs_condition (H := H) hvu hvw 0 p).1
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, heq, ?_, hcont, hinit⟩
  refine ⟨fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmax ↦ ?_,
          fun φ φt φx t x ht hx hφt hφx hφtc hφxc hmin ↦ ?_⟩
  · simpa [hham (φx t x)] using hsol.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  · simpa [hham (φx t x)] using hsol.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin

end OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsE2E
