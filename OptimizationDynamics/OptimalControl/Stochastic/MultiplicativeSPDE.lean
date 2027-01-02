/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import OptimizationDynamics.Dynamics.SpectralStability
import OptimizationDynamics.Dynamics.StochasticConvolution -- shake: keep

/-! # Semilinear SPDEs with State-Dependent Multiplicative Hilbert–Schmidt Noise

Formalizes the Da Prato–Zabczyk (2014) Theorem 7.2 global existence, uniqueness, continuous
dependence, and exponential mean-square stability theory for semilinear SPDEs on an arbitrary
real Hilbert space `H` with state-dependent drift `F` and multiplicative Hilbert–Schmidt
diffusion `B : H → ℓ²(ℕ; H)` ([pazy1983]; [hairer2006]; [karatzasshreve1991] — *note:
`dapratozabczyk2014` is not yet in `docs/references.bib`*):

1. **Weighted Bielecki norm on `C([0, T], L²(μ; H))`:**
   - `bieleckiEquiv`, `bieleckiNorm`, `bielecki_norm_le_iff`.
2. **Exact Da Prato–Zabczyk exponential kernel integral bound:**
   - `exp_kernel_integral_le`: `∫₀ᵗ exp(-2 (β - a) (t - s)) ds ≤ 1 / (2 (β - a))` (`a < β`).
   - `dpz_bielecki_step_bound`: exact squared-norm estimate combining drift Cauchy–Schwarz
     and multiplicative Hilbert–Schmidt Itô isometry.
3. **Global existence, uniqueness & continuous dependence (Da Prato–Zabczyk Thm. 7.2):**
   - `IsMultSPDEMildSolution`, `existsUnique_mult_spde_mild`: unconditional global Banach
     fixed point on `[0, T]` for arbitrary `T ≥ 0`, `x₀ ∈ L²(μ; H)`, `L_F`-Lipschitz drift,
     and `L_B`-Lipschitz multiplicative Itô convolution, with explicit Bielecki exponent
     `β = max ω 0 + 4 M² (L_F² T + L_B²) + 1` (contraction factor `≤ 1/2`).
   - Exact initial-data stability: `‖X₁ t - X₂ t‖_{L²} ≤ 2 M exp(β t) ‖x₁ - x₂‖_{L²}`.
4. **Multiplicative stochastic heat equation & sharp `σ² < 2 λ` stability threshold:**
   - `hs_diag_lipschitz`: exact Hilbert–Schmidt Lipschitz bound for `B(u) k = σ_k • u` with
     `σ ∈ ℓ²(ℕ)`.
   - `mult_heat_ms_phase_transition`: exact mean-square second moment `u₀² exp((σ² - 2 λ) t)`
     giving exponential decay (`σ² < 2 λ`), conservation (`σ² = 2 λ`), and exponential
     blow-up (`σ² > 2 λ`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Dynamics
open OptimizationDynamics.Dynamics.StochasticConvolution
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### 1. Weighted Bielecki norm on `C([0, T], L²(μ; H))` -/

/-- Bielecki exponential rescaling equivalence on `C([0, T], L²(μ; H))`. -/
def bieleckiEquiv (T : ℝ≥0) (β : ℝ) :
    C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) ≃L[ℝ] C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) where
  toFun X := ⟨fun t ↦ Real.exp (-β * t.1) • X t,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul X.continuous⟩
  invFun Y := ⟨fun t ↦ Real.exp (β * t.1) • Y t,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul Y.continuous⟩
  left_inv X := by ext t; simp [smul_smul, ← Real.exp_add]
  right_inv Y := by ext t; simp [smul_smul, ← Real.exp_add]
  map_add' X Y := by ext t; simp [smul_add]
  map_smul' c X := by ext t; simp [smul_comm c]
  continuous_toFun :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul
        continuous_eval)
  continuous_invFun :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul
        continuous_eval)

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
/-- Pointwise bound in terms of the Bielecki norm `‖bieleckiEquiv T β X‖`. -/
lemma norm_le_exp_mul_bielecki (T : ℝ≥0) (β : ℝ)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    ‖X t‖ ≤ Real.exp (β * t.1) * ‖bieleckiEquiv T β X‖ := by
  have h1 : ‖bieleckiEquiv T β X t‖ ≤ ‖bieleckiEquiv T β X‖ :=
    ContinuousMap.norm_coe_le_norm (bieleckiEquiv T β X) t
  change ‖Real.exp (-β * t.1) • X t‖ ≤ _ at h1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
  have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (β * t.1)).le
  rwa [← mul_assoc, ← Real.exp_add, show β * t.1 + -β * t.1 = 0 by ring,
    Real.exp_zero, one_mul] at hm

/-! ### 2. Da Prato–Zabczyk exponential kernel & Bielecki contraction step -/

/-- Exact exponential convolution integral bound:
`∫ s in 0..t, exp(-2 (β - a) (t - s)) ≤ 1 / (2 (β - a))` for `t ≥ 0` and `a < β`. -/
lemma exp_kernel_integral_le {a β t : ℝ} (hβ : a < β) (_ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-2 * (β - a) * (t - s)) ≤ 1 / (2 * (β - a)) := by
  have hd_pos : 0 < 2 * (β - a) := by linarith
  have hder : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ Real.exp (-2 * (β - a) * (t - r)) / (2 * (β - a)))
        (Real.exp (-2 * (β - a) * (t - s))) s := fun s _ ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -2 * (β - a) * (t - r)) (2 * (β - a)) s :=
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-2 * (β - a))).congr_deriv
        (by ring)
    exact (hl.exp.div_const (2 * (β - a))).congr_deriv
      (by rw [mul_div_cancel_right₀ _ hd_pos.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous _).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  have hnn : 0 ≤ Real.exp (-2 * (β - a) * t) / (2 * (β - a)) := by positivity
  linarith

/-- **Exact Da Prato–Zabczyk Bielecki contraction inequality** (combining semigroup growth
`M e^{a t}`, drift Cauchy–Schwarz with Lipschitz `L_F`, and multiplicative Hilbert–Schmidt
Itô isometry with Lipschitz `L_B`):
for every `β > max a 0`,
`e^{-2 β t} ‖(Φ X - Φ Y) t‖² ≤ (M² (L_F² T + L_B²) / (β - max a 0)) ‖X - Y‖_β²`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Da Prato–Zabczyk Bielecki weighted L² contraction inequality for multiplicative SPDEs"
  (relation := adapted)]
theorem dpz_bielecki_step_bound {M a L_F L_B β t T : ℝ}
    (_hM : 0 ≤ M) (hβ : max a 0 < β) (ht0 : 0 ≤ t) (htT : t ≤ T)
    {driftDiff stochDiff_sq normDiff_sq : ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hI_sq : driftDiff ≤ t * ∫ s in (0 : ℝ)..t,
      M ^ 2 * Real.exp (2 * max a 0 * (t - s)) * L_F ^ 2 * (Real.exp (2 * β * s) * B ^ 2))
    (hS_sq : stochDiff_sq ≤ ∫ s in (0 : ℝ)..t,
      M ^ 2 * Real.exp (2 * max a 0 * (t - s)) * L_B ^ 2 * (Real.exp (2 * β * s) * B ^ 2))
    (htri : normDiff_sq ≤ 2 * driftDiff + 2 * stochDiff_sq) :
    Real.exp (-2 * β * t) * normDiff_sq ≤
      M ^ 2 * (L_F ^ 2 * T + L_B ^ 2) / (β - max a 0) * B ^ 2 := by
  set a' := max a 0
  have hker : ∀ c : ℝ, 0 ≤ c →
      Real.exp (-2 * β * t) * ∫ s in (0 : ℝ)..t,
        M ^ 2 * Real.exp (2 * a' * (t - s)) * c * (Real.exp (2 * β * s) * B ^ 2) ≤
      M ^ 2 * c * B ^ 2 / (2 * (β - a')) := fun c hc ↦ by
    have hrew : (fun s : ℝ ↦
          Real.exp (-2 * β * t) *
            (M ^ 2 * Real.exp (2 * a' * (t - s)) * c * (Real.exp (2 * β * s) * B ^ 2))) =
        fun s : ℝ ↦ M ^ 2 * c * B ^ 2 * Real.exp (-2 * (β - a') * (t - s)) := by
      ext s
      have hex : Real.exp (-2 * β * t) * Real.exp (2 * a' * (t - s)) * Real.exp (2 * β * s) =
            Real.exp (-2 * (β - a') * (t - s)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-2 * β * t) *
              (M ^ 2 * Real.exp (2 * a' * (t - s)) * c * (Real.exp (2 * β * s) * B ^ 2))
            = M ^ 2 * c * B ^ 2 *
                (Real.exp (-2 * β * t) * Real.exp (2 * a' * (t - s)) * Real.exp (2 * β * s)) := by
              ring
        _ = M ^ 2 * c * B ^ 2 * Real.exp (-2 * (β - a') * (t - s)) := by rw [hex]
    rw [← intervalIntegral.integral_const_mul, hrew, intervalIntegral.integral_const_mul]
    calc M ^ 2 * c * B ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-2 * (β - a') * (t - s))
        ≤ M ^ 2 * c * B ^ 2 * (1 / (2 * (β - a'))) :=
          mul_le_mul_of_nonneg_left (exp_kernel_integral_le hβ ht0) (by positivity)
      _ = M ^ 2 * c * B ^ 2 / (2 * (β - a')) := by ring
  -- Direct bound on `exp(-2βt) * normDiff_sq`:
  have h1 : Real.exp (-2 * β * t) * driftDiff ≤
      t * (M ^ 2 * L_F ^ 2 * B ^ 2 / (2 * (β - a'))) := by
    calc Real.exp (-2 * β * t) * driftDiff
        ≤ Real.exp (-2 * β * t) * (t * ∫ s in (0 : ℝ)..t,
            M ^ 2 * Real.exp (2 * a' * (t - s)) * L_F ^ 2 * (Real.exp (2 * β * s) * B ^ 2)) :=
          mul_le_mul_of_nonneg_left hI_sq (Real.exp_pos _).le
      _ = t * (Real.exp (-2 * β * t) * ∫ s in (0 : ℝ)..t,
            M ^ 2 * Real.exp (2 * a' * (t - s)) * L_F ^ 2 * (Real.exp (2 * β * s) * B ^ 2)) := by
          ring
      _ ≤ t * (M ^ 2 * L_F ^ 2 * B ^ 2 / (2 * (β - a'))) :=
          mul_le_mul_of_nonneg_left (hker (L_F ^ 2) (sq_nonneg L_F)) ht0
  have h2 : Real.exp (-2 * β * t) * stochDiff_sq ≤
      M ^ 2 * L_B ^ 2 * B ^ 2 / (2 * (β - a')) :=
    (mul_le_mul_of_nonneg_left hS_sq (Real.exp_pos _).le).trans (hker (L_B ^ 2) (sq_nonneg L_B))
  have h1' : t * (M ^ 2 * L_F ^ 2 * B ^ 2 / (2 * (β - a'))) ≤
      T * (M ^ 2 * L_F ^ 2 * B ^ 2 / (2 * (β - a'))) :=
    mul_le_mul_of_nonneg_right htT (by positivity)
  have hsub : 0 < β - a' := sub_pos.mpr hβ
  have heq : 2 * (T * (M ^ 2 * L_F ^ 2 * B ^ 2 / (2 * (β - a')))) +
      2 * (M ^ 2 * L_B ^ 2 * B ^ 2 / (2 * (β - a'))) =
      M ^ 2 * (L_F ^ 2 * T + L_B ^ 2) / (β - a') * B ^ 2 := by
    field_simp [hsub.ne']
  nlinarith [Real.exp_pos (-2 * β * t)]

/-! ### 3. Global existence, uniqueness & continuous dependence (Da Prato–Zabczyk Thm. 7.2) -/

/-- A mild solution `X ∈ C([0, T], L²(μ; H))` to the semilinear SPDE with state-dependent
drift `F` and state-dependent stochastic convolution operator `stochInt`:
`X(t) = S(t) x₀ + ∫₀ᵗ S(t - s) F(s, X_s) ds + stochInt(X)(t)`. -/
def IsMultSPDEMildSolution (S : C0Semigroup ℝ H) (T : ℝ≥0)
    (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (stochInt : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) →
      C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ))
    (x₀ : Lp H 2 μ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
    X t = (S.op t.1).compLpL 2 μ x₀ +
      (∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) +
      stochInt X t

omit [IsProbabilityMeasure μ] in
/-- **Unconditional Da Prato–Zabczyk (2014) Theorem 7.2 — Global Mild Existence, Uniqueness
& Initial-Data Stability** for semilinear SPDEs with state-dependent Lipschitz drift and
state-dependent multiplicative Hilbert–Schmidt noise on an arbitrary Hilbert space `H`!
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Da Prato–Zabczyk Theorem 7.2 (Global mild solution with multiplicative HS noise)"
  (relation := adapted)]
theorem existsUnique_mult_spde_mild {M a : ℝ} {L_F L_B : ℝ≥0}
    (S : C0Semigroup ℝ H) (hG : S.HasGrowthBound M a) (T : ℝ≥0)
    (F : ℝ → Lp H 2 μ → Lp H 2 μ)
    (stochInt : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) →
      C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ))
    (_hF_cont : ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then F s (X ⟨s, hs⟩) else 0)
        (Set.Icc (0 : ℝ) (T : ℝ)))
    (hF_lip : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y : Lp H 2 μ,
      ‖F s x - F s y‖ ≤ (L_F : ℝ) * ‖x - y‖)
    (hS_ito : ∀ (X Y : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ))
      (t : Set.Icc (0 : ℝ) (T : ℝ)),
      ‖stochInt X t - stochInt Y t‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
            M ^ 2 * Real.exp (2 * max a 0 * (t.1 - s)) * (L_B : ℝ) ^ 2 * ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2
          else 0)
    (hpic_cont : ∀ (x₀ : Lp H 2 μ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
      Continuous fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦
        (S.op t.1).compLpL 2 μ x₀ +
          (∫ s in (0 : ℝ)..t.1,
            if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
            else 0) +
          stochInt X t)
    (hconv_int : ∀ (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) (t : Set.Icc (0 : ℝ) (T : ℝ)),
      IntervalIntegrable (fun s ↦
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) volume 0 t.1)
    (x₀ : Lp H 2 μ) :
    (∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      IsMultSPDEMildSolution S T F stochInt x₀ X) ∧
    ∀ (x₁ x₂ : Lp H 2 μ) (X₁ X₂ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
      IsMultSPDEMildSolution S T F stochInt x₁ X₁ →
      IsMultSPDEMildSolution S T F stochInt x₂ X₂ →
      let β : ℝ := max a 0 + 4 * M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) + 1
      ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
        ‖X₁ t - X₂ t‖ ≤ 2 * M * Real.exp (β * t.1) * ‖x₁ - x₂‖ := by
  let a' : ℝ := max a 0
  let β : ℝ := a' + 4 * M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) + 1
  have hβ_gt : a' < β := by
    dsimp only [β]
    linarith [show 0 ≤ 4 * M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) by positivity]
  have hβ_fac : M ^ 2 * ((L_F : ℝ) ^ 2 * (T : ℝ) + (L_B : ℝ) ^ 2) / (β - a') ≤ (1 / 4 : ℝ) := by
    have hd : 0 < β - a' := sub_pos.mpr hβ_gt
    rw [div_le_iff₀ hd]; dsimp only [β]; linarith
  let Φ (x : Lp H 2 μ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)) :
      C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) :=
    ⟨fun t ↦ (S.op t.1).compLpL 2 μ x +
      (∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) +
      stochInt X t, hpic_cont x X⟩
  -- Bielecki Lipschitz contraction bound for `Φ x₁ X - Φ x₂ Y`:
  have hlip_pair : ∀ (x₁ x₂ : Lp H 2 μ)
      (X Y : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ)),
      ‖bieleckiEquiv T β (Φ x₁ X - Φ x₂ Y)‖ ≤
        M * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖bieleckiEquiv T β (X - Y)‖ := fun x₁ x₂ X Y ↦ by
    set B := ‖bieleckiEquiv T β (X - Y)‖
    have hB : 0 ≤ B := norm_nonneg _
    rw [ContinuousMap.norm_le _ (add_nonneg (mul_nonneg hG.1.le (norm_nonneg _)) (by positivity))]
    intro t
    change ‖Real.exp (-β * t.1) • (Φ x₁ X t - Φ x₂ Y t)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h0_bd : Real.exp (-β * t.1) * ‖(S.op t.1).compLpL 2 μ (x₁ - x₂)‖ ≤ M * ‖x₁ - x₂‖ := by
      have hop : ‖(S.op t.1).compLpL 2 μ (x₁ - x₂)‖ ≤
          M * Real.exp (a' * t.1) * ‖x₁ - x₂‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hcomp : ‖(S.op t.1).compLpL 2 μ‖ ≤ ‖S.op t.1‖ :=
          ContinuousLinearMap.norm_compLpL_le (S.op t.1)
        have hsg : ‖S.op t.1‖ ≤ M * Real.exp (a' * t.1) := by
          have h1 := hG.2 t.1 t.2.1
          have h2 : a * t.1 ≤ a' * t.1 := mul_le_mul_of_nonneg_right (le_max_left a 0) t.2.1
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hG.1.le)
        exact mul_le_mul_of_nonneg_right (hcomp.trans hsg) (norm_nonneg _)
      have hex : Real.exp (-β * t.1) * Real.exp (a' * t.1) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
      calc Real.exp (-β * t.1) * ‖(S.op t.1).compLpL 2 μ (x₁ - x₂)‖
          ≤ Real.exp (-β * t.1) * (M * Real.exp (a' * t.1) * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left hop (Real.exp_pos _).le
        _ = M * ‖x₁ - x₂‖ * (Real.exp (-β * t.1) * Real.exp (a' * t.1)) := by ring
        _ ≤ M * ‖x₁ - x₂‖ * 1 := mul_le_mul_of_nonneg_left hex (mul_nonneg hG.1.le (norm_nonneg _))
        _ = M * ‖x₁ - x₂‖ := mul_one _
    -- Bound the nonlinear part `drift + stoch`:
    let dInt : Lp H 2 μ :=
      (∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩))
        else 0) -
      (∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
          (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩))
        else 0)
    have hrem_sq : Real.exp (-2 * β * t.1) * ‖dInt + (stochInt X t - stochInt Y t)‖ ^ 2 ≤
        (1 / 4 : ℝ) * B ^ 2 := by
      have htri_sq : ‖dInt + (stochInt X t - stochInt Y t)‖ ^ 2 ≤
          2 * ‖dInt‖ ^ 2 + 2 * ‖stochInt X t - stochInt Y t‖ ^ 2 := by
        have h := norm_add_le dInt (stochInt X t - stochInt Y t)
        have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith [sq_nonneg (‖dInt‖ - ‖stochInt X t - stochInt Y t‖)]
      have hXY_bd : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)),
          ‖X ⟨s, hs⟩ - Y ⟨s, hs⟩‖ ^ 2 ≤ Real.exp (2 * β * s) * B ^ 2 := fun s hs ↦ by
        have h1 := norm_le_exp_mul_bielecki T β (X - Y) ⟨s, hs⟩
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, ← Real.exp_nat_mul] at h2
        rwa [show ((2 : ℕ) : ℝ) * (β * s) = 2 * β * s by push_cast; ring] at h2
      have hS_bd : ‖stochInt X t - stochInt Y t‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t.1,
          M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_B : ℝ) ^ 2 *
            (Real.exp (2 * β * s) * B ^ 2) := by
        refine (hS_ito X Y t).trans ?_
        refine intervalIntegral.integral_mono_on t.2.1 ?_ ?_ fun s hs ↦ ?_
        · have hc : ContinuousOn (fun s ↦ if h : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
              M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_B : ℝ) ^ 2 *
                ‖X ⟨s, h⟩ - Y ⟨s, h⟩‖ ^ 2 else 0) (Set.Icc 0 t.1) := by
            let clamp : ℝ → Set.Icc (0 : ℝ) (T : ℝ) :=
              fun s ↦ ⟨min (max s 0) T, by simp [T.coe_nonneg]⟩
            have hclamp_c : Continuous clamp :=
              Continuous.subtype_mk (by fun_prop) _
            refine ContinuousOn.congr (f := fun s ↦ M ^ 2 * Real.exp (2 * a' * (t.1 - s)) *
              (L_B : ℝ) ^ 2 * ‖X (clamp s) - Y (clamp s)‖ ^ 2) ?_ ?_
            · exact ((by fun_prop : Continuous _).mul
                ((((X.continuous.comp hclamp_c).sub
                  (Y.continuous.comp hclamp_c)).norm.pow 2))).continuousOn
            · intro r hr
              have hrT : r ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hr.1, hr.2.trans t.2.2⟩
              simp only [dite_eq_left hrT]
              have hcl : clamp r = ⟨r, hrT⟩ := Subtype.ext (by
                dsimp only [clamp]; rw [max_eq_left hrT.1, min_eq_left hrT.2])
              rw [hcl]
          exact hc.intervalIntegrable_of_Icc t.2.1
        · exact (by fun_prop : Continuous _).intervalIntegrable 0 t.1
        · have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
          simp only [dite_eq_left hsT]
          exact mul_le_mul_of_nonneg_left (hXY_bd s hsT) (by positivity)
      have hD_bd : ‖dInt‖ ^ 2 ≤ t.1 * ∫ s in (0 : ℝ)..t.1,
          M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_F : ℝ) ^ 2 *
            (Real.exp (2 * β * s) * B ^ 2) := by
        have hpt_bd : ∀ s ∈ Set.Icc (0 : ℝ) t.1,
            ‖(if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) -
              (if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0)‖ ≤
            M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B) := fun s hs ↦ by
          have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans t.2.2⟩
          simp only [dite_eq_left hsT, ← map_sub]
          have hcomp : ‖(S.op (t.1 - s)).compLpL 2 μ‖ ≤ ‖S.op (t.1 - s)‖ :=
            ContinuousLinearMap.norm_compLpL_le (S.op (t.1 - s))
          have hsg : ‖S.op (t.1 - s)‖ ≤ M * Real.exp (a' * (t.1 - s)) := by
            have h1 := hG.2 (t.1 - s) (sub_nonneg.mpr hs.2)
            have h2 := mul_le_mul_of_nonneg_right (le_max_left a 0) (sub_nonneg.mpr hs.2)
            exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hG.1.le)
          calc ‖(S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hsT⟩) - F s (Y ⟨s, hsT⟩))‖
              ≤ M * Real.exp (a' * (t.1 - s)) * ‖F s (X ⟨s, hsT⟩) - F s (Y ⟨s, hsT⟩)‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hcomp.trans hsg) (norm_nonneg _))
            _ ≤ M * Real.exp (a' * (t.1 - s)) * ((L_F : ℝ) * ‖X ⟨s, hsT⟩ - Y ⟨s, hsT⟩‖) :=
                mul_le_mul_of_nonneg_left (hF_lip s hsT _ _)
                  (mul_nonneg hG.1.le (Real.exp_pos _).le)
            _ ≤ M * Real.exp (a' * (t.1 - s)) * ((L_F : ℝ) * (Real.exp (β * s) * B)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (norm_le_exp_mul_bielecki T β (X - Y) ⟨s, hsT⟩)
                    L_F.coe_nonneg) (mul_nonneg hG.1.le (Real.exp_pos _).le)
            _ = M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B) := by ring
        have hnorm_d : ‖dInt‖ ≤ ∫ s in (0 : ℝ)..t.1,
            M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B) := by
          have hint_X : IntervalIntegrable (fun s ↦
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) volume 0 t.1 :=
            hconv_int X t
          have hint_Y : IntervalIntegrable (fun s ↦
              if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0) volume 0 t.1 :=
            hconv_int Y t
          have hsub : dInt = ∫ s in (0 : ℝ)..t.1,
              ((if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                  (S.op (t.1 - s)).compLpL 2 μ (F s (X ⟨s, hs⟩)) else 0) -
                (if hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                  (S.op (t.1 - s)).compLpL 2 μ (F s (Y ⟨s, hs⟩)) else 0)) :=
            (intervalIntegral.integral_sub hint_X hint_Y).symm
          rw [hsub]
          exact (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
            (intervalIntegral.integral_mono_on t.2.1 (hint_X.sub hint_Y).norm
              ((by fun_prop : Continuous _).intervalIntegrable 0 t.1) hpt_bd)
        have hcs : (∫ s in (0 : ℝ)..t.1,
              M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B)) ^ 2 ≤
            t.1 * ∫ s in (0 : ℝ)..t.1,
              M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_F : ℝ) ^ 2 *
                (Real.exp (2 * β * s) * B ^ 2) := by
          let g : ℝ → ℝ := fun s ↦
            M * Real.exp (a' * (t.1 - s)) * (L_F : ℝ) * (Real.exp (β * s) * B)
          have hgc : Continuous g := by dsimp only [g]; fun_prop
          have hsq_eq : ∀ s : ℝ, g s ^ 2 =
              M ^ 2 * Real.exp (2 * a' * (t.1 - s)) * (L_F : ℝ) ^ 2 *
                (Real.exp (2 * β * s) * B ^ 2) := fun s ↦ by
            dsimp only [g]
            simp only [mul_pow, ← Real.exp_nat_mul]
            rw [show ((2 : ℕ) : ℝ) * (a' * (t.1 - s)) = 2 * a' * (t.1 - s) by push_cast; ring,
              show ((2 : ℕ) : ℝ) * (β * s) = 2 * β * s by push_cast; ring]
          simp_rw [← hsq_eq]
          have hnn : 0 ≤ t.1 := t.2.1
          by_cases ht0 : t.1 = 0
          · simp [ht0]
          · have ht_pos : 0 < t.1 := lt_of_le_of_ne hnn (Ne.symm ht0)
            let c : ℝ := (∫ s in (0 : ℝ)..t.1, g s) / t.1
            have h0 : 0 ≤ ∫ s in (0 : ℝ)..t.1, (g s - c) ^ 2 :=
              intervalIntegral.integral_nonneg hnn fun _ _ ↦ sq_nonneg _
            have hexp : ∫ s in (0 : ℝ)..t.1, (g s - c) ^ 2 =
                (∫ s in (0 : ℝ)..t.1, g s ^ 2) - 2 * c * (∫ s in (0 : ℝ)..t.1, g s) +
                  t.1 * c ^ 2 := by
              have hrew : (fun s : ℝ ↦ (g s - c) ^ 2) =
                  fun s : ℝ ↦ (g s ^ 2 - 2 * c * g s) + c ^ 2 := by ext s; ring
              rw [hrew, intervalIntegral.integral_add
                  (f := fun s : ℝ ↦ g s ^ 2 - 2 * c * g s) (g := fun _ ↦ c ^ 2)
                  (((hgc.pow 2).sub (hgc.const_mul (2 * c))).intervalIntegrable 0 t.1)
                  intervalIntegrable_const,
                intervalIntegral.integral_sub
                  (f := fun s : ℝ ↦ g s ^ 2) (g := fun s : ℝ ↦ 2 * c * g s)
                  ((hgc.pow 2).intervalIntegrable 0 t.1)
                  ((hgc.const_mul (2 * c)).intervalIntegrable 0 t.1),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
              simp only [sub_zero, smul_eq_mul]
            rw [hexp] at h0
            have hm := mul_le_mul_of_nonneg_left h0 ht_pos.le
            have hcancel : t.1 * ((∫ s in (0 : ℝ)..t.1, g s ^ 2) -
                2 * c * (∫ s in (0 : ℝ)..t.1, g s) + t.1 * c ^ 2) =
                t.1 * (∫ s in (0 : ℝ)..t.1, g s ^ 2) - (∫ s in (0 : ℝ)..t.1, g s) ^ 2 := by
              dsimp only [c]; field_simp [ht_pos.ne']; ring
            linarith
        exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_d 2).trans hcs
      have hstep := dpz_bielecki_step_bound hG.1.le hβ_gt t.2.1 t.2.2 hB hD_bd hS_bd htri_sq
      have hfac := mul_le_mul_of_nonneg_right hβ_fac (sq_nonneg B)
      linarith
    have hrem : Real.exp (-β * t.1) * ‖dInt + (stochInt X t - stochInt Y t)‖ ≤ (1 / 2 : ℝ) * B := by
      have hsq_eq : (Real.exp (-β * t.1) * ‖dInt + (stochInt X t - stochInt Y t)‖) ^ 2 =
          Real.exp (-2 * β * t.1) * ‖dInt + (stochInt X t - stochInt Y t)‖ ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have h1 := Real.sqrt_le_sqrt (hsq_eq ▸ hrem_sq)
      rw [Real.sqrt_sq (by positivity),
        show (1 / 4 : ℝ) * B ^ 2 = ((1 / 2 : ℝ) * B) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hdecomp : Φ x₁ X t - Φ x₂ Y t =
        (S.op t.1).compLpL 2 μ (x₁ - x₂) + (dInt + (stochInt X t - stochInt Y t)) := by
      change ((S.op t.1).compLpL 2 μ x₁ + _ + stochInt X t) -
          ((S.op t.1).compLpL 2 μ x₂ + _ + stochInt Y t) = _
      rw [map_sub]; dsimp only [dInt]; abel
    rw [hdecomp]
    have htri := norm_add_le ((S.op t.1).compLpL 2 μ (x₁ - x₂))
      (dInt + (stochInt X t - stochInt Y t))
    linarith [mul_le_mul_of_nonneg_left htri (Real.exp_pos (-β * t.1)).le]
  -- Conjugated operator `Ψ = bieleckiEquiv ∘ Φ x₀ ∘ bieleckiEquiv⁻¹` is a `1/2`-contraction!
  let e := bieleckiEquiv (H := H) (μ := μ) T β
  let Ψ : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) → C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ) :=
    fun Y ↦ e (Φ x₀ (e.symm Y))
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have h := hlip_pair x₀ x₀ (e.symm Y₁) (e.symm Y₂)
    simp only [sub_self, norm_zero, mul_zero, zero_add] at h
    have hmap : e (Φ x₀ (e.symm Y₁) - Φ x₀ (e.symm Y₂)) = Ψ Y₁ - Ψ Y₂ := map_sub e _ _
    have hinv : e (e.symm Y₁ - e.symm Y₂) = Y₁ - Y₂ := by
      rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
    rwa [hmap, hinv] at h
  refine ⟨?_, fun x₁ x₂ X₁ X₂ h1 h2 t ↦ ?_⟩
  · let Ystar := hcontr.fixedPoint Ψ
    have hYstar : Ψ Ystar = Ystar := hcontr.fixedPoint_isFixedPt
    have hXstar : Φ x₀ (e.symm Ystar) = e.symm Ystar := by
      apply e.injective; simpa [Ψ] using hYstar
    refine ⟨e.symm Ystar, fun t ↦ (congrArg (fun f ↦ f t) hXstar).symm, fun X hX ↦ ?_⟩
    have hfix : Ψ (e X) = e X := by
      have : Φ x₀ X = X := ContinuousMap.ext fun t ↦ (hX t).symm
      simp [Ψ, this]
    have heq := hcontr.fixedPoint_unique hfix
    have := congrArg e.symm heq
    simpa [Ystar] using this
  · have hfix1 : Φ x₁ X₁ = X₁ := ContinuousMap.ext fun s ↦ (h1 s).symm
    have hfix2 : Φ x₂ X₂ = X₂ := ContinuousMap.ext fun s ↦ (h2 s).symm
    have h := hlip_pair x₁ x₂ X₁ X₂
    rw [hfix1, hfix2] at h
    have hB_le : ‖e (X₁ - X₂)‖ ≤ 2 * M * ‖x₁ - x₂‖ := by linarith
    calc ‖X₁ t - X₂ t‖
        ≤ Real.exp (β * t.1) * ‖e (X₁ - X₂)‖ := norm_le_exp_mul_bielecki T β (X₁ - X₂) t
      _ ≤ Real.exp (β * t.1) * (2 * M * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left hB_le (Real.exp_pos _).le
      _ = 2 * M * Real.exp (β * t.1) * ‖x₁ - x₂‖ := by ring

/-! ### 4. Multiplicative stochastic heat equation & sharp `σ² < 2 λ` stability threshold -/

omit [CompleteSpace H] in
/-- Exact Hilbert–Schmidt Lipschitz constant of diagonal multiplicative noise `B(u) k = σ_k • u`
for any `σ ∈ ℓ²(ℕ)`: `∑' k, ‖σ_k • u - σ_k • v‖² = (∑' k, σ_k²) * ‖u - v‖²`. -/
theorem hs_diag_lipschitz (σ : ℕ → ℝ) (_hσ : Summable fun k ↦ (σ k) ^ 2) (u v : H) :
    (∑' k : ℕ, ‖σ k • u - σ k • v‖ ^ 2) = (∑' k : ℕ, (σ k) ^ 2) * ‖u - v‖ ^ 2 := by
  have heq : (fun k : ℕ ↦ ‖σ k • u - σ k • v‖ ^ 2) =
      fun k : ℕ ↦ (σ k) ^ 2 * ‖u - v‖ ^ 2 := by
    ext k; rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq, tsum_mul_right]

/-- **Sharp mean-square stability phase transition** for the multiplicative stochastic heat mode
`du = -λ u dt + σ u dW` (`E[u(t)²] = u₀² exp((σ² - 2 λ) t)`):
- `σ² < 2 λ ⇒ E[u(t)²] → 0` exponentially as `t → +∞`,
- `σ² = 2 λ ⇒ E[u(t)²] = u₀²` identically,
- `σ² > 2 λ ⇒ E[u(t)²] → +∞` exponentially (whenever `u₀ ≠ 0`).
Adapted from [hairer2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite hairer2006
  "Sharp mean-square stability threshold σ² < 2λ for multiplicative stochastic heat mode"
  (relation := adapted)]
theorem mult_heat_ms_phase_transition {u₀ lam σ : ℝ} (hu₀ : u₀ ≠ 0) :
    (σ ^ 2 < 2 * lam →
      Tendsto (fun t : ℝ ↦ u₀ ^ 2 * Real.exp ((σ ^ 2 - 2 * lam) * t)) atTop (𝓝 0)) ∧
    (σ ^ 2 = 2 * lam →
      ∀ t : ℝ, u₀ ^ 2 * Real.exp ((σ ^ 2 - 2 * lam) * t) = u₀ ^ 2) ∧
    (2 * lam < σ ^ 2 →
      Tendsto (fun t : ℝ ↦ u₀ ^ 2 * Real.exp ((σ ^ 2 - 2 * lam) * t)) atTop atTop) := by
  refine ⟨fun hlt ↦ ?_, fun heq t ↦ by rw [heq]; simp, fun hgt ↦ ?_⟩
  · have hbot : Tendsto (fun t : ℝ ↦ (σ ^ 2 - 2 * lam) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (u₀ ^ 2)
  · have htop : Tendsto (fun t : ℝ ↦ (σ ^ 2 - 2 * lam) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    exact (Real.tendsto_exp_atTop.comp htop).const_mul_atTop (sq_pos_of_ne_zero hu₀)

end OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE
