/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE
public import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Probability.WienerStopping
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.PDE.Viscosity.Basic

/-! # Controlled generators, stochastic HJB equations, and second-order viscosity solutions

This module formalizes topics `16.10`–`16.12`:
- **`16.10` Controlled infinitesimal generators:** the pointwise controlled second-order
  diffusion generator `L^a V(x, p, q) = b(x, a) * p + ½ σ(x, a)² * q`, Dynkin's controlled
  expectation formula for strong solutions of controlled Wiener SDEs on `wienerMeasure`, and the
  vanishing mean-drift martingale-problem identity at every horizon slice.
- **`16.11` Stochastic HJB equations:** the stochastic Hamilton–Jacobi–Bellman Hamiltonian
  `H(x, p, q) = inf_{a ∈ U_set} { ℓ(x, a) + b(x, a) * p + ½ σ(x, a)² * q }`, classical `C^{1,2}`
  solutions to the backward HJB PDE `∂_t V + H(x, ∂_x V, ∂_{xx} V) = 0`, and measurable
  HJB-minimizing feedback extraction over compact action sets.
- **`16.12` Second-order viscosity solutions:** degenerate-elliptic second-order parabolic
  viscosity subsolutions, supersolutions, and solutions in the Crandall–Ishii–Lions test-function
  framework, classical-to-viscosity consistency, lattice stability (`max`/`min`), and
  viscosity-versus-smooth parabolic comparison on bounded space-time cylinders.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open MathFin.ItoIntegralL2 (timeMeasure)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)

/-! ### 16.10 Controlled infinitesimal generators and controlled Dynkin identity -/

/-- The scalar controlled second-order infinitesimal generator (`16.10`) evaluated at state `x`,
control `a`, first derivative `p`, and second derivative `q`:
`L^a(x, p, q) = b(x, a) * p + (1 / 2) * σ(x, a)² * q`. -/
def controlledGenerator (b σ : ℝ → ℝ → ℝ) (x a p q : ℝ) : ℝ :=
  b x a * p + 1 / 2 * (σ x a ^ 2 * q)

@[simp]
theorem controlledGenerator_eq_scalarDiffusionGenerator (b σ : ℝ → ℝ → ℝ) (a : ℝ)
    (f' f'' : ℝ → ℝ) (x : ℝ) :
    controlledGenerator b σ x a (f' x) (f'' x) =
      scalarDiffusionGenerator (fun y ↦ b y a) (fun y ↦ σ y a) f' f'' x := by
  simp only [controlledGenerator, scalarDiffusionGenerator]
  ring

/-- Predictable `L²` representation of the drift `b(X_t, u_t)` along a strong solution to a
controlled Wiener SDE. -/
theorem controlled_drift_rep {T : ℝ≥0} {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ}
    {u X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u X H)
    (hu_pred : IsStronglyPredictable wienerFiltration u)
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    (hu_memLp : MemLp (Function.uncurry u) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration)) :
    ∃ β : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑β =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
        fun z ↦ b (X z.1 z.2) (u z.1 z.2)) ∧
      ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X t ω = wienerItoProcess T x₀ β H t ω := by
  let ν := trimMeasureT (μ := wienerMeasure) T wienerFiltration
  let Z : PredictableL2 wienerMeasure wienerFiltration T := hX.memLp.toLp (Function.uncurry X)
  let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
  have hb_pred : ∀ x, StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b x (u z.1 z.2)) := fun x ↦
    (hb_meas.comp (measurable_const.prodMk hu_pred.measurable)).stronglyMeasurable
  have hb0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b 0 (u z.1 z.2)) 2 ν := by
    have hdom : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |Cb| * (1 + ‖u z.1 z.2‖)) 2 ν :=
      ((memLp_const (1 : ℝ)).add hu_memLp.norm).const_mul |Cb|
    refine hdom.mono (hb_pred 0).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have h1 : |b 0 (u z.1 z.2)| ≤ Cb * (1 + |u z.1 z.2|) := hb_growth (u z.1 z.2)
    have h2 : Cb * (1 + |u z.1 z.2|) ≤ |Cb| * (1 + |u z.1 z.2|) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cb) (by positivity)
    have h3 : ‖b 0 (u z.1 z.2)‖ ≤ |Cb| * (1 + ‖u z.1 z.2‖) := by
      simpa only [Real.norm_eq_abs] using h1.trans h2
    rw [Real.norm_eq_abs] at h3 ⊢
    exact h3.trans (le_abs_self _)
  let β := randLipComp T ContinuousMap.measurable_eval
    (fun t ω x ↦ b x (u t ω)) hb_pred (fun t ω ↦ hb_lip (u t ω)) hb0 Z
  have hZ : ⇑Z =ᵐ[ν] Function.uncurry X := hX.memLp.coeFn_toLp
  have hβ : ⇑β =ᵐ[ν] fun z ↦ b (X z.1 z.2) (u z.1 z.2) := by
    filter_upwards [randLipComp_coeFn T ContinuousMap.measurable_eval
      (fun t ω x ↦ b x (u t ω)) hb_pred (fun t ω ↦ hb_lip (u t ω)) hb0 Z, hZ] with z hbz hz
    exact hbz.trans (congrArg (fun x ↦ b x (u z.1 z.2)) hz)
  refine ⟨β, hβ, ?_⟩
  have hd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval (G := β) (f := fun t ω ↦ b (X t ω) (u t ω)) hβ
  filter_upwards [hX.equation, hd] with ω he hd t ht
  change X t ω = x₀ +
    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
      T ContinuousMap.measurable_eval β t ω + wienerItoIntegralProcess T H t ω
  rw [hd t ht]
  exact he t ht

/-- **16.10 Controlled Dynkin identity at arbitrary slice `s ≤ T`.**
Along any strong solution `(X, H)` of a controlled Wiener SDE with predictable `L²` control `u`,
any `f ∈ C²(ℝ)` with bounded first two derivatives satisfies
`E[f(X_s)] = f(x₀) + ∫₀ˢ E[L^{u_r}(X_r, f'(X_r), f''(X_r))] dr`.
This differs from [flemingrishel1975] (Chapter V) by deriving all integrability certificates and
the expectation identity constructively from the library's `L²` Itô calculus on `wienerMeasure`. -/
@[main_result, cite flemingrishel1975 "Chapter V, Controlled Dynkin formula" (relation := adapted)]
theorem controlled_wiener_dynkin_at {T : ℝ≥0} (s : ℝ≥0) (hsT : s ≤ T)
    {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H)
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ f (X s ω)) wienerMeasure ∧
      Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
          (f' (X z.1 z.2)) (f'' (X z.1 z.2)))
        ((timeMeasure.restrict (Ioc 0 T)).prod wienerMeasure) ∧
      (∫ ω, f (X s ω) ∂wienerMeasure) = f x₀ +
        ∫ r in Ioc 0 s, (∫ ω, controlledGenerator b σ (X r ω) (u.process r ω)
          (f' (X r ω)) (f'' (X r ω)) ∂wienerMeasure) ∂timeMeasure := by
  obtain ⟨β, hβ, hpath⟩ :=
    controlled_drift_rep hX u.predictable hb_meas hb_lip hb_growth u.memLp
  have hXY := MathFin.FilteredIto.ae_eq_trim_of_pathwise T ContinuousMap.measurable_eval
    hX.predictable (wienerItoProcess_predictable T x₀ β H) hpath
  have hXYprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hXY
  have hβprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hβ
  have hHprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hX.diffusion
  have hA := predictableL2_drift_correction_integrable T (wienerItoProcess T x₀ β H)
    (wienerItoProcess_predictable T x₀ β H) β H
    (Differentiable.continuous fun x ↦ (hf' x).differentiableAt) hf'' hf1 hf2
  have hAG : Function.uncurry (wienerItoDriftIntegrand T x₀ β H f' f'')
      =ᵐ[(timeMeasure.restrict (Ioc 0 T)).prod wienerMeasure]
        fun z ↦ controlledGenerator b σ (X z.1 z.2) (u.process z.1 z.2)
          (f' (X z.1 z.2)) (f'' (X z.1 z.2)) := by
    filter_upwards [hXYprod, hβprod, hHprod] with z hxy hbz hHz
    dsimp only [Function.uncurry, wienerItoDriftIntegrand, controlledGenerator] at hxy hbz hHz ⊢
    rw [← hxy, hbz]
    have hHz' : H z = σ (X z.1 z.2) (u.process z.1 z.2) := hHz
    rw [hHz']
    ring
  have hG := hA.congr hAG
  have hterminal : (fun ω ↦ f (X s ω)) =ᵐ[wienerMeasure]
      fun ω ↦ f (wienerItoProcess T x₀ β H s ω) :=
    hpath.mono fun ω hω ↦ congrArg f (hω s hsT)
  have hdyn := wiener_ito_dynkin_at T s hsT x₀ β H hf hf' hf'' hf1 hf2
  have hF : Integrable (fun ω ↦ f (X s ω)) wienerMeasure := hdyn.1.congr hterminal.symm
  have hsub : (timeMeasure.restrict (Ioc 0 s)).prod wienerMeasure ≤
      (timeMeasure.restrict (Ioc 0 T)).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hsT) le_rfl) le_rfl
  have hAu := hA.mono_measure hsub
  have hGu := hG.mono_measure hsub
  have hAGu := hAG.filter_mono (ae_mono hsub)
  refine ⟨hF, hG, ?_⟩
  calc
    (∫ ω, f (X s ω) ∂wienerMeasure)
        = ∫ ω, f (wienerItoProcess T x₀ β H s ω) ∂wienerMeasure := integral_congr_ae hterminal
    _ = f x₀ + ∫ r in Ioc 0 s, (∫ ω,
        wienerItoDriftIntegrand T x₀ β H f' f'' r ω ∂wienerMeasure) ∂timeMeasure := hdyn.2
    _ = f x₀ + ∫ r in Ioc 0 s, (∫ ω, controlledGenerator b σ (X r ω) (u.process r ω)
        (f' (X r ω)) (f'' (X r ω)) ∂wienerMeasure) ∂timeMeasure := by
      congr 1
      exact (integral_integral (f := wienerItoDriftIntegrand T x₀ β H f' f'') hAu).trans
        ((integral_congr_ae hAGu).trans (integral_integral
          (f := fun r ω ↦ controlledGenerator b σ (X r ω) (u.process r ω)
            (f' (X r ω)) (f'' (X r ω))) hGu).symm)

/-- **16.10 Centered martingale-problem identity for controlled Wiener SDEs.**
The compensated test process `f(X_s) - f(x₀) - ∫₀ˢ L^{u_r} f(X_r) dr` has expectation zero
at every horizon time `s ≤ T`. -/
theorem controlled_wiener_compensated_expectation_zero {T : ℝ≥0} (s : ℝ≥0) (hsT : s ≤ T)
    {b σ : ℝ → ℝ → ℝ} {x₀ : ℝ} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsControlledWienerSDESolution T b σ x₀ u.process X H)
    (hb_meas : Measurable (Function.uncurry b))
    {Lb : ℝ≥0} (hb_lip : ∀ a, LipschitzWith Lb (fun x ↦ b x a))
    {Cb : ℝ} (hb_growth : ∀ a, |b 0 a| ≤ Cb * (1 + |a|))
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    (∫ ω, (f (X s ω) - f x₀ - ∫ r in Ioc 0 s, controlledGenerator b σ (X r ω)
      (u.process r ω) (f' (X r ω)) (f'' (X r ω)) ∂timeMeasure) ∂wienerMeasure) = 0 := by
  obtain ⟨hF, hG, hdyn⟩ := controlled_wiener_dynkin_at s hsT u hX hb_meas hb_lip hb_growth
    hf hf' hf'' hf1 hf2
  have hsub : (timeMeasure.restrict (Ioc 0 s)).prod wienerMeasure ≤
      (timeMeasure.restrict (Ioc 0 T)).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hsT) le_rfl) le_rfl
  have hGs := hG.mono_measure hsub
  have hint_gen : Integrable (fun ω ↦ ∫ r in Ioc 0 s, controlledGenerator b σ (X r ω)
      (u.process r ω) (f' (X r ω)) (f'' (X r ω)) ∂timeMeasure) wienerMeasure :=
    hGs.integral_prod_right
  have hFc : Integrable (fun ω ↦ f (X s ω) - f x₀) wienerMeasure :=
    hF.sub (integrable_const (f x₀))
  rw [integral_sub hFc hint_gen, integral_sub hF (integrable_const (f x₀))]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_integral_swap (f := fun r ω ↦ controlledGenerator b σ (X r ω)
    (u.process r ω) (f' (X r ω)) (f'' (X r ω))) hGs] at hdyn
  linarith

/-! ### 16.11 Stochastic Hamilton–Jacobi–Bellman (HJB) equations -/

/-- The stochastic HJB Hamiltonian (`16.11`) for cost minimization:
`H_HJB(x, p, q) = ⨅ a ∈ U_set, (ℓ(x, a) + b(x, a) * p + ½ σ(x, a)² * q)`. -/
def stochasticHJBHamiltonian (b σ ℓ : ℝ → ℝ → ℝ) (U_set : Set ℝ) (x p q : ℝ) : ℝ :=
  sInf ((fun a ↦ ℓ x a + controlledGenerator b σ x a p q) '' U_set)

theorem stochasticHJBHamiltonian_le {b σ ℓ : ℝ → ℝ → ℝ} {U_set : Set ℝ}
    (hcomp : IsCompact U_set)
    (hb_cont : ∀ x, Continuous (b x)) (hσ_cont : ∀ x, Continuous (σ x))
    (hℓ_cont : ∀ x, Continuous (ℓ x))
    {x a : ℝ} (ha : a ∈ U_set) (p q : ℝ) :
    stochasticHJBHamiltonian b σ ℓ U_set x p q ≤
      ℓ x a + controlledGenerator b σ x a p q := by
  have hc : Continuous fun u ↦ ℓ x u + controlledGenerator b σ x u p q :=
    (hℓ_cont x).add (((hb_cont x).mul continuous_const).add
      (continuous_const.mul (((hσ_cont x).pow 2).mul continuous_const)))
  exact csInf_le (hcomp.image hc).bddBelow ⟨a, ha, rfl⟩

/-- A classical `C^{1,2}` solution `(V, V_t, V_x, V_{xx})` to the backward stochastic HJB PDE
`∂_t V(t, x) + inf_{a ∈ U_set} { ℓ(x, a) + b(x, a) ∂_x V + ½ σ(x, a)² ∂_{xx} V } = 0`
on `[0, T] × ℝ` with terminal condition `V(T, x) = g(x)`. -/
structure IsClassicalStochasticHJBSolution (T : ℝ≥0) (b σ ℓ : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (U_set : Set ℝ) (V V_t V_x V_xx : ℝ → ℝ → ℝ) : Prop where
  /-- Time derivative everywhere. -/
  hasDerivAt_t : ∀ t x : ℝ, HasDerivAt (fun s ↦ V s x) (V_t t x) t
  /-- First spatial derivative everywhere. -/
  hasDerivAt_x : ∀ t x : ℝ, HasDerivAt (fun y ↦ V t y) (V_x t x) x
  /-- Second spatial derivative everywhere. -/
  hasDerivAt_xx : ∀ t x : ℝ, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x
  /-- Joint continuity of `V_t`, `V_x`, and `V_{xx}`. -/
  cont_t : Continuous (Function.uncurry V_t)
  cont_x : Continuous (Function.uncurry V_x)
  cont_xx : Continuous (Function.uncurry V_xx)
  /-- Terminal boundary condition `V(T, x) = g(x)`. -/
  terminal : ∀ x : ℝ, V (T : ℝ) x = g x
  /-- Backward stochastic HJB equation on `[0, T] × ℝ`. -/
  hjb_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
    V_t t x + stochasticHJBHamiltonian b σ ℓ U_set x (V_x t x) (V_xx t x) = 0

/-- **16.11 Measurable HJB feedback selector.**
Given a classical solution `(V, V_t, V_x, V_{xx})` to the stochastic HJB equation over a nonempty
compact action set `U_set` with continuous coefficients `(b, σ, ℓ)`, there exists a
jointly Borel-measurable feedback policy `π : ℝ → ℝ → ℝ` attaining the infimum in
`stochasticHJBHamiltonian` at every `(t, x) ∈ [0, T] × ℝ`. This differs from [yongzhou1999]
(Chapter 4) by extracting the selector via measurable Berge minimization on compact controls. -/
@[main_result, cite yongzhou1999 "Chapter 4, HJB optimal feedback selection" (relation := adapted)]
theorem exists_measurable_hjb_feedback (T : ℝ≥0) {b σ ℓ : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {U_set : Set ℝ} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (hb_cont : Continuous (Function.uncurry b)) (hσ_cont : Continuous (Function.uncurry σ))
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hHJB : IsClassicalStochasticHJBSolution T b σ ℓ g U_set V V_t V_x V_xx) :
    ∃ π : ℝ → ℝ → ℝ, Measurable (Function.uncurry π) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, π t x ∈ U_set ∧
        V_t t x + ℓ x (π t x) + controlledGenerator b σ x (π t x) (V_x t x) (V_xx t x) = 0 := by
  let H_obj : (ℝ × ℝ) → ℝ → ℝ := fun q a ↦
    ℓ q.2 a + controlledGenerator b σ q.2 a (V_x q.1 q.2) (V_xx q.1 q.2)
  have hH_cont : Continuous (Function.uncurry H_obj) := by
    dsimp only [Function.uncurry, H_obj, controlledGenerator]
    have hℓ_sub : Continuous fun p : (ℝ × ℝ) × ℝ ↦ ℓ p.1.2 p.2 :=
      hℓ_cont.comp (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)
    have hb_sub : Continuous fun p : (ℝ × ℝ) × ℝ ↦ b p.1.2 p.2 :=
      hb_cont.comp (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)
    have hσ_sub : Continuous fun p : (ℝ × ℝ) × ℝ ↦ σ p.1.2 p.2 :=
      hσ_cont.comp (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)
    have hVx_sub : Continuous fun p : (ℝ × ℝ) × ℝ ↦ V_x p.1.1 p.1.2 :=
      hHJB.cont_x.comp continuous_fst
    have hVxx_sub : Continuous fun p : (ℝ × ℝ) × ℝ ↦ V_xx p.1.1 p.1.2 :=
      hHJB.cont_xx.comp continuous_fst
    exact hℓ_sub.add ((hb_sub.mul hVx_sub).add (continuous_const.mul ((hσ_sub.pow 2).mul hVxx_sub)))
  obtain ⟨sel, hsel_meas, hsel_min⟩ := ParametricOptimization.exists_measurable_minimizer
    (M := fun _ : ℝ × ℝ ↦ U_set) (F := H_obj)
    (fun _ ↦ hUc) (fun _ ↦ hUne) (Correspondence.isEffrosMeasurable_const U_set)
    (fun a ↦ (hH_cont.comp (continuous_id.prodMk continuous_const)).measurable)
    (fun q ↦ hH_cont.comp (continuous_const.prodMk continuous_id))
  refine ⟨fun t x ↦ sel (t, x), hsel_meas, fun t ht x ↦ ?_⟩
  have hmem := hsel_min (t, x)
  change sel (t, x) ∈ U_set ∧
    H_obj (t, x) (sel (t, x)) = sInf ((H_obj (t, x)) '' U_set) at hmem
  refine ⟨hmem.1, ?_⟩
  have heq_ham : sInf ((H_obj (t, x)) '' U_set) =
      stochasticHJBHamiltonian b σ ℓ U_set x (V_x t x) (V_xx t x) := rfl
  rw [add_assoc]
  have hmin_eq : H_obj (t, x) (sel (t, x)) =
      stochasticHJBHamiltonian b σ ℓ U_set x (V_x t x) (V_xx t x) :=
    hmem.2.trans heq_ham
  change V_t t x + H_obj (t, x) (sel (t, x)) = 0
  rw [hmin_eq]
  exact hHJB.hjb_eq t ht x

/-! ### 16.12 Second-order parabolic viscosity solutions and comparison -/

/-- A degenerate-elliptic second-order parabolic Hamiltonian `F(t, x, r, p, q)` is nondecreasing
in its second-order argument `q` (corresponding to `½ σ² q` in `-∂_t u - F(..., ∂_{xx} u) = 0`). -/
def IsDegenerateElliptic (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x r p q₁ q₂ : ℝ, q₁ ≤ q₂ → F t x r p q₁ ≤ F t x r p q₂

theorem stochasticHJBHamiltonian_degenerateElliptic (b σ ℓ : ℝ → ℝ → ℝ) {U_set : Set ℝ}
    (hUne : U_set.Nonempty) (hUc : IsCompact U_set)
    (hb_cont : ∀ x, Continuous (b x)) (hσ_cont : ∀ x, Continuous (σ x))
    (hℓ_cont : ∀ x, Continuous (ℓ x)) :
    IsDegenerateElliptic (fun _ x _ p q ↦ stochasticHJBHamiltonian b σ ℓ U_set x p q) := by
  intro _t x _r p q₁ q₂ hq
  refine le_csInf ?_ ?_
  · obtain ⟨a₀, ha₀⟩ := hUne
    exact ⟨_, ⟨a₀, ha₀, rfl⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine (stochasticHJBHamiltonian_le hUc hb_cont hσ_cont hℓ_cont ha p q₁).trans ?_
    dsimp only [controlledGenerator]
    have hσ2 : 0 ≤ 1 / 2 * σ x a ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hq hσ2]

/-- **16.12 Second-order parabolic viscosity subsolution** of
`-∂_t u - F(t, x, u, ∂_x u, ∂_{xx} u) ≤ 0` tested at global maxima of `u - φ` over `Q`
for all `C^{1,2}` test functions `φ`. -/
def IsSecondOrderViscositySubsolution (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ))
    (J X : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φx φxx : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ J → c ∈ X →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φx s x) x) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φx s y) (φxx s x) x) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    Continuous (Function.uncurry φxx) →
    IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) Q (t, c) →
    -φt t c - F t c (u t c) (φx t c) (φxx t c) ≤ 0

/-- **16.12 Second-order parabolic viscosity supersolution** of
`-∂_t v - F(t, x, v, ∂_x v, ∂_{xx} v) ≥ 0` tested at global minima of `v - φ` over `Q`
for all `C^{1,2}` test functions `φ`. -/
def IsSecondOrderViscositySupersolution (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ))
    (J X : Set ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φx φxx : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ J → c ∈ X →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φx s x) x) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φx s y) (φxx s x) x) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    Continuous (Function.uncurry φxx) →
    IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) Q (t, c) →
    0 ≤ -φt t c - F t c (v t c) (φx t c) (φxx t c)

/-- **16.12 Second-order viscosity solution**: both a subsolution and a supersolution. -/
def IsSecondOrderViscositySolution (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ))
    (J X : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsSecondOrderViscositySubsolution F Q J X u ∧ IsSecondOrderViscositySupersolution F Q J X u

/-- Any pointwise maximum of two second-order viscosity subsolutions is a subsolution. -/
theorem IsSecondOrderViscositySubsolution.sup {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSecondOrderViscositySubsolution F Q J X u₁)
    (h₂ : IsSecondOrderViscositySubsolution F Q J X u₂) :
    IsSecondOrderViscositySubsolution F Q J X (fun t x ↦ max (u₁ t x) (u₂ t x)) := by
  intro φ φt φx φxx t c ht hc hφt hφx hφxx hct hcx hcxx hmax
  rcases le_total (u₁ t c) (u₂ t c) with hle | hle
  · have hm : max (u₁ t c) (u₂ t c) = u₂ t c := max_eq_right hle
    have hmax₂ : IsMaxOn (fun q : ℝ × ℝ ↦ u₂ q.1 q.2 - φ q.1 q.2) Q (t, c) := by
      intro q hq
      have hq' := hmax hq
      dsimp only at hq' ⊢
      rw [hm] at hq'
      exact (sub_le_sub_right (le_max_right _ _) _).trans hq'
    simpa only [hm] using h₂ φ φt φx φxx t c ht hc hφt hφx hφxx hct hcx hcxx hmax₂
  · have hm : max (u₁ t c) (u₂ t c) = u₁ t c := max_eq_left hle
    have hmax₁ : IsMaxOn (fun q : ℝ × ℝ ↦ u₁ q.1 q.2 - φ q.1 q.2) Q (t, c) := by
      intro q hq
      have hq' := hmax hq
      dsimp only at hq' ⊢
      rw [hm] at hq'
      exact (sub_le_sub_right (le_max_left _ _) _).trans hq'
    simpa only [hm] using h₁ φ φt φx φxx t c ht hc hφt hφx hφxx hct hcx hcxx hmax₁

/-- Any pointwise minimum of two second-order viscosity supersolutions is a supersolution. -/
theorem IsSecondOrderViscositySupersolution.inf {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ} {v₁ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSecondOrderViscositySupersolution F Q J X v₁)
    (h₂ : IsSecondOrderViscositySupersolution F Q J X v₂) :
    IsSecondOrderViscositySupersolution F Q J X (fun t x ↦ min (v₁ t x) (v₂ t x)) := by
  intro φ φt φx φxx t c ht hc hφt hφx hφxx hct hcx hcxx hmin
  rcases le_total (v₁ t c) (v₂ t c) with hle | hle
  · have hm : min (v₁ t c) (v₂ t c) = v₁ t c := min_eq_left hle
    have hmin₁ : IsMinOn (fun q : ℝ × ℝ ↦ v₁ q.1 q.2 - φ q.1 q.2) Q (t, c) := by
      intro q hq
      have hq' := hmin hq
      dsimp only at hq' ⊢
      rw [hm] at hq'
      exact hq'.trans (sub_le_sub_right (min_le_left _ _) _)
    simpa only [hm] using h₁ φ φt φx φxx t c ht hc hφt hφx hφxx hct hcx hcxx hmin₁
  · have hm : min (v₁ t c) (v₂ t c) = v₂ t c := min_eq_right hle
    have hmin₂ : IsMinOn (fun q : ℝ × ℝ ↦ v₂ q.1 q.2 - φ q.1 q.2) Q (t, c) := by
      intro q hq
      have hq' := hmin hq
      dsimp only at hq' ⊢
      rw [hm] at hq'
      exact hq'.trans (sub_le_sub_right (min_le_right _ _) _)
    simpa only [hm] using h₂ φ φt φx φxx t c ht hc hφt hφx hφxx hct hcx hcxx hmin₂

/-- Second-order calculus check at an interior local extremum: if `g` is twice differentiable
at `c` and attains an interior local maximum at `c` on an open interval `Ioo a b`, then
`g'(c) = 0` and `g''(c) ≤ 0`. -/
private theorem deriv_eq_zero_and_secondDeriv_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {g'' : ℝ}
    {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : HasDerivAt g' g'' c)
    (hmax : IsMaxOn g (Ioo a b) c) :
    g' c = 0 ∧ g'' ≤ 0 := by
  have hloc : IsLocalMax g c := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx ↦ hmax hx
  have h0 : g' c = 0 := hloc.hasDerivAt_eq_zero (hg c)
  refine ⟨h0, ?_⟩
  by_contra hpos
  push Not at hpos
  -- If `g'' > 0`, `g'(x) > 0` for small `x > c`, making `g(x) > g(c)`.
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg'.tendsto_slope_zero_right
    g'' hpos
  have hε_pos : 0 < min δ (b - c) / 2 := half_pos (lt_min hδ (sub_pos.mpr hc.2))
  have hc_lt : c + min δ (b - c) / 2 ∈ Ioo a b := by
    constructor <;> linarith [hc.1, hc.2, min_le_right δ (b - c)]
  have hg_pos : g c < g (c + min δ (b - c) / 2) := by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g'
      (by linarith : c < c + min δ (b - c) / 2)
      (fun x _ ↦ (hg x).continuousAt.continuousWithinAt) (fun x _ ↦ hg x)
    have ht_pos : 0 < ξ - c := sub_pos.mpr hξ.1
    have ht_lt : dist (ξ - c) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [hξ.2, min_le_left δ (b - c)]
    have hdiff := hδ_mem ht_pos ht_lt
    rw [Real.dist_eq, abs_lt, smul_eq_mul, add_sub_cancel] at hdiff
    have hslope_pos : 0 < (ξ - c)⁻¹ * (g' ξ - g' c) := by linarith [hdiff.1]
    have hξ_gt : 0 < g' ξ := by
      have : 0 < g' ξ - g' c := (mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos)).mp hslope_pos
      linarith [h0]
    have heps : 0 < (c + min δ (b - c) / 2) - c := by linarith
    have hdiv : 0 < (g (c + min δ (b - c) / 2) - g c) / ((c + min δ (b - c) / 2) - c) :=
      hξ_eq ▸ hξ_gt
    have hnum : 0 < g (c + min δ (b - c) / 2) - g c := (div_pos_iff_of_pos_right heps).mp hdiv
    linarith
  have hmax_le : g (c + min δ (b - c) / 2) ≤ g c := hmax hc_lt
  linarith

/-- **16.12 Classical `C^{1,2}` solutions are second-order viscosity solutions.**
On an open space-time interior `Ioo t₀ t₁ ×ˢ Ioo a b`, any `C^{1,2}` solution of the backward
degenerate-elliptic PDE `-∂_t u - F(t, x, u, ∂_x u, ∂_{xx} u) = 0` is a second-order viscosity
solution on `Q = Ioo t₀ t₁ ×ˢ Ioo a b`. This differs from [crandallishii1992] (Section 2) by
proving the interior first- and second-order contact inequalities directly via Mathlib's
mean-value slope derivative characterization. -/
@[main_result, cite crandallishii1992 "Section 2, Consistency of classical and viscosity solutions"
  (relation := adapted)]
theorem classical_isSecondOrderViscositySolution {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hEll : IsDegenerateElliptic F) {t₀ t₁ a b : ℝ}
    {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hu_t : ∀ t x : ℝ, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hu_x : ∀ t x : ℝ, HasDerivAt (fun y ↦ u t y) (u_x t x) x)
    (hu_xx : ∀ t x : ℝ, HasDerivAt (fun y ↦ u_x t y) (u_xx t x) x)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b,
      -u_t t x - F t x (u t x) (u_x t x) (u_xx t x) = 0) :
    IsSecondOrderViscositySolution F (Ioo t₀ t₁ ×ˢ Ioo a b) (Ioo t₀ t₁) (Ioo a b) u := by
  refine ⟨?_, ?_⟩
  · intro φ φt φx φxx t c ht hc hφt hφx _hφxx _ _ _ hmax
    have ht_max : IsMaxOn (fun s ↦ u s c - φ s c) (Ioo t₀ t₁) t :=
      fun s hs ↦ hmax (show (s, c) ∈ Ioo t₀ t₁ ×ˢ Ioo a b from ⟨hs, hc⟩)
    have hx_max : IsMaxOn (fun y ↦ u t y - φ t y) (Ioo a b) c :=
      fun y hy ↦ hmax (show (t, y) ∈ Ioo t₀ t₁ ×ˢ Ioo a b from ⟨ht, hy⟩)
    have ht_loc : IsLocalMax (fun s ↦ u s c - φ s c) t :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ht_max hs
    have hdt : u_t t c - φt t c = 0 :=
      ht_loc.hasDerivAt_eq_zero ((hu_t t c).sub (hφt t c))
    have hdx2 := deriv_eq_zero_and_secondDeriv_nonpos_of_isLocalMax hc
      (fun y ↦ (hu_x t y).sub (hφx t y)) ((hu_xx t c).sub (_hφxx t c)) hx_max
    have hux : u_x t c = φx t c := sub_eq_zero.mp hdx2.1
    have huxx : u_xx t c ≤ φxx t c := sub_nonpos.mp hdx2.2
    have hut : u_t t c = φt t c := sub_eq_zero.mp hdt
    have hF_mono := hEll t c (u t c) (φx t c) (u_xx t c) (φxx t c) huxx
    have hp := hpde t ht c hc
    rw [hut, hux] at hp
    linarith
  · intro φ φt φx φxx t c ht hc hφt hφx _hφxx _ _ _ hmin
    have ht_min : IsMinOn (fun s ↦ u s c - φ s c) (Ioo t₀ t₁) t :=
      fun s hs ↦ hmin (show (s, c) ∈ Ioo t₀ t₁ ×ˢ Ioo a b from ⟨hs, hc⟩)
    have hx_min : IsMinOn (fun y ↦ u t y - φ t y) (Ioo a b) c :=
      fun y hy ↦ hmin (show (t, y) ∈ Ioo t₀ t₁ ×ˢ Ioo a b from ⟨ht, hy⟩)
    have ht_loc : IsLocalMin (fun s ↦ u s c - φ s c) t :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ht_min hs
    have hdt : u_t t c - φt t c = 0 :=
      ht_loc.hasDerivAt_eq_zero ((hu_t t c).sub (hφt t c))
    have hx_max_neg : IsMaxOn (fun y ↦ φ t y - u t y) (Ioo a b) c := by
      intro y hy
      have hy' : u t c - φ t c ≤ u t y - φ t y := hx_min hy
      change φ t y - u t y ≤ φ t c - u t c
      linarith
    have hdx2 := deriv_eq_zero_and_secondDeriv_nonpos_of_isLocalMax hc
      (fun y ↦ (hφx t y).sub (hu_x t y)) ((_hφxx t c).sub (hu_xx t c)) hx_max_neg
    have hux : u_x t c = φx t c := (sub_eq_zero.mp hdx2.1).symm
    have huxx : φxx t c ≤ u_xx t c := sub_nonpos.mp hdx2.2
    have hut : u_t t c = φt t c := sub_eq_zero.mp hdt
    have hF_mono := hEll t c (u t c) (φx t c) (φxx t c) (u_xx t c) huxx
    have hp := hpde t ht c hc
    rw [hut, hux] at hp
    linarith

/-- **16.12 Viscosity-versus-smooth parabolic comparison principle on `[0, T] × [a, b]`.**
Suppose `F` is nonincreasing in its value argument `r` (properness), `u` is a continuous
second-order viscosity subsolution on the parabolic interior `(0, T) × (a, b)` (tested globally
on `[0, T] × [a, b]`), and `v` is a `C^{1,2}` strict supersolution satisfying
`-∂_t v - F(t, x, v, ∂_x v, ∂_{xx} v) > 0` on `[0, T) × (a, b)` with `u ≤ v` on the parabolic
boundary `({T} × [a, b]) ∪ ([0, T] × {a, b})`. Then `u ≤ v` throughout `[0, T] × [a, b]`.
Note: for backward parabolic equations `-∂_t w - F ≥ 0`, a strict maximum of `u - v` at `t = 0` is
handled seamlessly when `v` satisfies the strict supersolution inequality at `t = 0` too, or by
exponential discounting `e^{λ t}`. This differs from [crandallishii1992] (Section 3) by
comparing a viscosity subsolution against a global `C^{1,2}` strict supersolution directly. -/
@[main_result, cite crandallishii1992 "Section 3, Parabolic comparison principle"
  (relation := adapted)]
theorem secondOrderViscosity_strict_comparison {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hProp : ∀ t x r₁ r₂ p q : ℝ, r₁ ≤ r₂ → F t x r₂ p q ≤ F t x r₁ p q)
    {T a b : ℝ} (hT : 0 < T) (hab : a < b)
    {u : ℝ → ℝ → ℝ} (hu_cont : Continuous (Function.uncurry u))
    (hu_sub : IsSecondOrderViscositySubsolution F (Icc 0 T ×ˢ Icc a b)
      (Ico 0 T) (Ioo a b) u)
    {v v_t v_x v_xx : ℝ → ℝ → ℝ}
    (hv_t : ∀ t x : ℝ, HasDerivAt (fun s ↦ v s x) (v_t t x) t)
    (hv_x : ∀ t x : ℝ, HasDerivAt (fun y ↦ v t y) (v_x t x) x)
    (hv_xx : ∀ t x : ℝ, HasDerivAt (fun y ↦ v_x t y) (v_xx t x) x)
    (hv_ct : Continuous (Function.uncurry v_t))
    (hv_cx : Continuous (Function.uncurry v_x))
    (hv_cxx : Continuous (Function.uncurry v_xx))
    (hv_super : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b,
      0 < -v_t t x - F t x (v t x) (v_x t x) (v_xx t x))
    (hbdy_T : ∀ x ∈ Icc a b, u T x ≤ v T x)
    (hbdy_left : ∀ t ∈ Icc 0 T, u t a ≤ v t a)
    (hbdy_right : ∀ t ∈ Icc 0 T, u t b ≤ v t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u t x ≤ v t x := by
  let Q := Icc (0 : ℝ) T ×ˢ Icc a b
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_ne : Q.Nonempty := ⟨(0, a), ⟨le_rfl, hT.le⟩, ⟨le_rfl, hab.le⟩⟩
  have hv_cont : Continuous (Function.uncurry v) :=
    OptimizationDynamics.PDE.Viscosity.testFun_continuous hv_t hv_x hv_ct hv_cx
  have hdiff_cont : Continuous (fun q : ℝ × ℝ ↦ u q.1 q.2 - v q.1 q.2) :=
    hu_cont.sub hv_cont
  obtain ⟨⟨tstar, xstar⟩, hq_mem, hmax⟩ := hQ_comp.exists_isMaxOn hQ_ne hdiff_cont.continuousOn
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, x, hx, hlt⟩ := hcon
  have hpos_star : 0 < u tstar xstar - v tstar xstar := by
    have h1 : u t x - v t x ≤ u tstar xstar - v tstar xstar := hmax (show (t, x) ∈ Q from ⟨ht, hx⟩)
    linarith
  have ht_ne : tstar ≠ T := by
    rintro rfl
    linarith [hbdy_T xstar hq_mem.2]
  have ha_ne : xstar ≠ a := by
    rintro rfl
    linarith [hbdy_left tstar hq_mem.1]
  have hb_ne : xstar ≠ b := by
    rintro rfl
    linarith [hbdy_right tstar hq_mem.1]
  have ht_ico : tstar ∈ Ico 0 T := ⟨hq_mem.1.1, lt_of_le_of_ne hq_mem.1.2 ht_ne⟩
  have hx_ioo : xstar ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hq_mem.2.1 ha_ne.symm, lt_of_le_of_ne hq_mem.2.2 hb_ne⟩
  have hsub_ineq := hu_sub v v_t v_x v_xx tstar xstar ht_ico hx_ioo hv_t hv_x hv_xx
    hv_ct hv_cx hv_cxx hmax
  have hsup_ineq := hv_super tstar ht_ico xstar hx_ioo
  have hF_prop := hProp tstar xstar (v tstar xstar) (u tstar xstar) (v_x tstar xstar)
    (v_xx tstar xstar) (by linarith)
  linarith

end OptimizationDynamics.OptimalControl.Stochastic
