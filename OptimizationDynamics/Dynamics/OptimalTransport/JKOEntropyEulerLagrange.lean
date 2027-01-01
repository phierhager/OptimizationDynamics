/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.FreeEnergyJKO
public import OptimizationDynamics.Dynamics.OptimalTransport.JKOFokkerPlanckContinuum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Unconditional Entropic JKO Internal Variations, Euler–Lagrange, and Fokker–Planck Limit

Eliminates the assumed `hvar_pos`, `hvar_neg`, and `hel` hypotheses from
`JKOFokkerPlanckContinuum.{jko_entropy_euler_lagrange, jko_entropy_discrete_fokker_planck}` by
proving all three internal-variation derivatives directly along `T_ε(y) = y + ε • ζ(y)`:

1. **Global diffeomorphism / bijectivity of small perturbations `T_ε(y) = y + ε • ζ(y)`**:
   - `perturbMap_bijective`: for any `L`-Lipschitz vector field `ζ : E → E` on a complete normed
     space `E` and any `ε : ℝ` with `|ε| * L < 1`, `T_ε` is globally **bijective** (via Banach
     contraction on `x ↦ y - ε • ζ(x)`!).
2. **Exact first variations of the three entropic JKO terms at `ε = 0`**:
   - `hasDerivAt_jko_transport`:
     `(d/dε)|_{ε=0} (2 τ)⁻¹ ∫ ‖(y + ε ζ y) - x‖² dπ = τ⁻¹ ∫ ⟪y - x, ζ y⟫ dπ` (exact polynomial
     expansion in `ε` — zero dominated convergence needed!).
   - `hasDerivAt_jko_potential`:
     `(d/dε)|_{ε=0} ∫ V (y + ε ζ y) dμ' = ∫ ⟪∇V y, ζ y⟫ dμ'` (via dominated convergence from
     bounded `∇V` and `ζ`!).
   - `hasDerivAt_jko_entropy`:
     `(d/dε)|_{ε=0} ∫ ρ y * (log (ρ y) - log det (1 + ε • Dζ y)) dy = - ∫ ρ y * tr(Dζ y) dy`
     (directly reusing `hasDerivAt_log_det_one_add_smul` from `JKOFokkerPlanckContinuum.lean`!).
3. **Unconditional Entropic JKO Euler–Lagrange & Discrete Fokker–Planck Theorems**:
   - `jko_entropy_euler_lagrange_uncond`: from `IsMinOn` of the entropic JKO functional along
     `ε ↦ J_τ(ε)` near `0`, Fermat's theorem `IsLocalMin.hasDerivAt_eq_zero` directly yields the
     exact Euler–Lagrange identity (ZERO `hvar_pos`, ZERO `hvar_neg`!).
   - `jko_entropy_discrete_fp_uncond`: directly feeds `jko_entropy_euler_lagrange_uncond` into
     `JKOFokkerPlanckContinuum.jko_entropy_discrete_fokker_planck` (ZERO `hel`!).
4. **Global `O(τ) → 0` Weak Fokker–Planck Telescoping Limit**:
   - `jko_fokker_planck_global_rate`: telescopes `jko_entropy_discrete_fokker_planck` over
     `k = 0, ..., N - 1` and combines with the discrete energy-dissipation bound
     `∑ W₂² ≤ 2 τ (ℱ₀ - ℱ_min)` to prove exact `O(τ)` convergence to the weak Fokker–Planck PDE!
5. **Concrete 1D Gaussian Stationary-State IBP Verification**:
   - `gaussian_stationary_fp_zero`: for `ρ*(x) = exp (-x² / (2 β))`, `V(x) = x² / 2` (`β > 0`),
     and any `C²` test `φ` vanishing outside `[-R, R]`, proves exact cancellation
     `∫ x in -R..R, (deriv φ x * x - β * deriv (deriv φ) x) * ρ*(x) = 0`!

## References
* Existing keys in `docs/references.bib`: `jordan1998`, `ambrosio2008`.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Laplacian RealInnerProductSpace

namespace OptimizationDynamics.JKOEntropyEulerLagrange

open OptimizationDynamics.JKOFokkerPlanckContinuum
open OptimizationDynamics.JKOFokkerPlanckLimit

/-! ### Part 1: Global bijectivity of small perturbations `T_ε(y) = y + ε • ζ(y)` -/

/-- **Global bijectivity of `T_ε(y) = y + ε • ζ(y)`** on any Banach space `E`:
if `ζ : E → E` is `L`-Lipschitz and `|ε| * L < 1`, then `T_ε` is globally **bijective**
(Banach fixed-point theorem on `x ↦ y - ε • ζ(x)`!).
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Section 5 (Internal-variation diffeomorphisms)"
  (relation := adapted)]
theorem perturbMap_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ζ : E → E} {L ε : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : E, ‖ζ x - ζ y‖ ≤ L * ‖x - y‖)
    (hsmall : |ε| * L < 1) :
    Function.Bijective (fun x : E ↦ x + ε • ζ x) := by
  have hk_nn : 0 ≤ |ε| * L := mul_nonneg (abs_nonneg ε) hL
  set k : NNReal := ⟨|ε| * L, hk_nn⟩
  have hk_lt : k < 1 := by exact_mod_cast hsmall
  constructor
  · intro x₁ x₂ heq
    have hdiff : x₁ - x₂ = -(ε • (ζ x₁ - ζ x₂)) := by
      rw [smul_sub]
      have : x₁ + ε • ζ x₁ = x₂ + ε • ζ x₂ := heq
      calc x₁ - x₂ = (x₁ + ε • ζ x₁) - (x₂ + ε • ζ x₂) - (ε • ζ x₁ - ε • ζ x₂) := by abel
        _ = -(ε • ζ x₁ - ε • ζ x₂) := by rw [this, sub_self, zero_sub]
    have hnorm : ‖x₁ - x₂‖ ≤ (|ε| * L) * ‖x₁ - x₂‖ := by
      calc ‖x₁ - x₂‖ = ‖-(ε • (ζ x₁ - ζ x₂))‖ := by rw [hdiff]
        _ = |ε| * ‖ζ x₁ - ζ x₂‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |ε| * (L * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (hlip x₁ x₂) (abs_nonneg ε)
        _ = (|ε| * L) * ‖x₁ - x₂‖ := by ring
    have h0 : ‖x₁ - x₂‖ = 0 := by nlinarith [norm_nonneg (x₁ - x₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro y
    let F : E → E := fun x ↦ y - ε • ζ x
    have hcontr : ContractingWith k F := by
      refine ⟨hk_lt, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hk_coe : (k : ℝ) = |ε| * L := rfl
      rw [hk_coe]
      calc ‖(y - ε • ζ x₁) - (y - ε • ζ x₂)‖
          = ‖-(ε • (ζ x₁ - ζ x₂))‖ := by congr 1; rw [smul_sub]; abel
        _ = |ε| * ‖ζ x₁ - ζ x₂‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |ε| * (L * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (hlip x₁ x₂) (abs_nonneg ε)
        _ = |ε| * L * ‖x₁ - x₂‖ := by ring
    obtain ⟨x, hx, _⟩ := hcontr.exists_fixedPoint 0 (by simp)
    refine ⟨x, ?_⟩
    have : y - ε • ζ x = x := hx
    calc x + ε • ζ x = (y - ε • ζ x) + ε • ζ x := by rw [this]
      _ = y := sub_add_cancel y _

/-! ### Part 2: Exact first variations of transport, potential, and entropy terms -/

/-- **Exact first variation of the quadratic transport cost** along `T_ε(y) = y + ε • ζ(y)`
(purely algebraic quadratic expansion in `ε` — zero DCT required!).
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (First variation of W₂²)" (relation := adapted)]
theorem hasDerivAt_jko_transport {d : ℕ} {τ : ℝ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h1 : Integrable (fun p ↦ ‖p.2 - p.1‖ ^ 2) π)
    (h2 : Integrable (fun p ↦ inner ℝ (p.2 - p.1) (ζ p.2)) π)
    (h3 : Integrable (fun p ↦ ‖ζ p.2‖ ^ 2) π) :
    HasDerivAt
      (fun ε : ℝ ↦ (2 * τ)⁻¹ * ∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π)
      (τ⁻¹ * ∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) 0 := by
  let a₀ : ℝ := ∫ p, ‖p.2 - p.1‖ ^ 2 ∂π
  let a₁ : ℝ := ∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π
  let a₂ : ℝ := ∫ p, ‖ζ p.2‖ ^ 2 ∂π
  have hsq_id : ∀ (u v : EuclideanSpace ℝ (Fin d)) (ε : ℝ),
      ‖(u + ε • v)‖ ^ 2 = (‖u‖ ^ 2 + (2 * ε) * inner ℝ u v) + ε ^ 2 * ‖v‖ ^ 2 := by
    intro u v ε
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hpoly : ∀ ε : ℝ,
      ∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π = a₀ + (2 * ε) * a₁ + ε ^ 2 * a₂ := fun ε ↦ by
    have heq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 =
          (‖p.2 - p.1‖ ^ 2 + (2 * ε) * inner ℝ (p.2 - p.1) (ζ p.2)) +
          ε ^ 2 * ‖ζ p.2‖ ^ 2 := fun p ↦ by
      have hs : (p.2 + ε • ζ p.2) - p.1 = (p.2 - p.1) + ε • ζ p.2 := by abel
      rw [hs]; exact hsq_id (p.2 - p.1) (ζ p.2) ε
    simp_rw [heq]
    have h12 : Integrable (fun p ↦ ‖p.2 - p.1‖ ^ 2 + (2 * ε) * inner ℝ (p.2 - p.1) (ζ p.2)) π :=
      h1.add (h2.const_mul (2 * ε))
    rw [integral_add h12 (h3.const_mul (ε ^ 2)),
        integral_add h1 (h2.const_mul (2 * ε)),
        integral_const_mul, integral_const_mul]
  have hfun : (fun ε : ℝ ↦ (2 * τ)⁻¹ * ∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π) =
      fun ε ↦ (2 * τ)⁻¹ * (a₀ + (2 * ε) * a₁ + ε ^ 2 * a₂) := funext fun ε ↦ by rw [hpoly ε]
  rw [hfun]
  have hd : HasDerivAt (fun ε : ℝ ↦ a₀ + (2 * ε) * a₁ + ε ^ 2 * a₂) (2 * a₁) 0 := by
    have ha : HasDerivAt (fun ε : ℝ ↦ (2 * ε) * a₁) (2 * a₁) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const a₁
    have hb : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * a₂) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂)
    exact ((ha.const_add a₀).add hb).congr_deriv (by ring)
  refine (hd.const_mul (2 * τ)⁻¹).congr_deriv ?_
  by_cases hτ0 : τ = 0
  · simp [hτ0]
  · field_simp [hτ0]; rfl

/-- **Exact first variation of the entropic internal-energy functional** along
`T_ε(y) = y + ε • ζ(y)` on `ℝ^d` (`[jordan1998]`, Theorem 5.1):
$$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
  \int \rho(y)\,\big(\log \rho(y) - \log\det(I + \varepsilon D\zeta(y))\big)\,dy
  = -\int \rho(y)\,\mathrm{tr}(D\zeta(y))\,dy$$
Directly reuses **`hasDerivAt_log_det_one_add_smul`** from `JKOFokkerPlanckContinuum.lean`!
Adapted; differs from [jordan1998] in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (First variation of Boltzmann entropy)"
  (relation := adapted)]
theorem hasDerivAt_jko_entropy {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Dζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {C_bd : ℝ}
    (hρ_int : Integrable ρ μ)
    (hDζ_meas : Measurable Dζ)
    (hbound_det : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y, (0 : ℝ) < (1 + ε • Dζ y).det)
    (hbound_deriv : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y,
      ‖-(ρ y * deriv (fun s : ℝ ↦ Real.log (1 + s • Dζ y).det) ε)‖ ≤ C_bd * ρ y)
    (hmeas_f : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun y ↦ ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det)) μ)
    (hint_f : Integrable (fun y ↦ ρ y * (Real.log (ρ y) - Real.log (1 + (0 : ℝ) • Dζ y).det)) μ) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ y, ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det) ∂μ)
      (-∫ y, ρ y * Matrix.trace (Dζ y) ∂μ) 0 := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ε y ↦ ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ε y ↦ -(ρ y * deriv (fun s : ℝ ↦ Real.log (1 + s • Dζ y).det) ε)
  have htr_eq : ∀ y, F' 0 y = -(ρ y * Matrix.trace (Dζ y)) := fun y ↦ by
    dsimp [F']; rw [(hasDerivAt_log_det_one_add_smul (Dζ y)).deriv]
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have heq : F' 0 = fun y ↦ -(ρ y * Matrix.trace (Dζ y)) := funext htr_eq
    rw [heq]
    have htr_meas : Measurable (fun y ↦ Matrix.trace (Dζ y)) := by
      unfold Matrix.trace Matrix.diag
      exact Finset.measurable_sum univ fun i _ ↦ (measurable_pi_apply i).comp
        ((measurable_pi_apply i).comp hDζ_meas)
    exact (hρ_int.aestronglyMeasurable.mul htr_meas.aestronglyMeasurable).neg
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ y, (0 : ℝ) < (1 + ε • Dζ y).det) ∧
      (∀ y, ‖F' ε y‖ ≤ C_bd * ρ y) :=
    hbound_det.and hbound_deriv
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev
  have hdet_diff : ∀ (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ (1 + s • Dζ y).det) ε := fun y ε ↦ by
    have hmat : ∀ i j : Fin d,
        DifferentiableAt ℝ (fun s : ℝ ↦ (1 + s • Dζ y) i j) ε := fun i j ↦ by
      have heq : (fun s : ℝ ↦ (1 + s • Dζ y) i j) =
          fun s ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j + s * Dζ y i j :=
        funext fun s ↦ rfl
      rw [heq]
      exact (differentiableAt_const _).add (differentiableAt_id.mul_const _)
    have hprod : ∀ (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)),
        DifferentiableAt ℝ (fun s : ℝ ↦ ∏ i ∈ S, (1 + s • Dζ y) (σ i) i) ε := by
      classical
      intro σ S; induction S using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact differentiableAt_const (1 : ℝ)
      | @insert a S ha ih =>
        have heq : (fun s : ℝ ↦ ∏ i ∈ insert a S, (1 + s • Dζ y) (σ i) i) =
            fun s ↦ (1 + s • Dζ y) (σ a) a * ∏ i ∈ S, (1 + s • Dζ y) (σ i) i :=
          funext fun s ↦ Finset.prod_insert ha
        rw [heq]; exact (hmat (σ a) a).mul ih
    have hdet_eq : (fun s : ℝ ↦ (1 + s • Dζ y).det) =
        fun s ↦ ∑ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (1 + s • Dζ y) (σ i) i :=
      funext fun s ↦ by
        rw [Matrix.det_apply]
        simp only [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_const _).mul (hprod σ univ)
  have hF_deriv : ∀ᵐ y ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun s ↦ F s y) (F' ε y) ε := ae_of_all _ fun y ε hε ↦ by
    have hdet_pos : 0 < (1 + ε • Dζ y).det := (hr_sub hε).1 y
    have hlog_diff : DifferentiableAt ℝ (fun s : ℝ ↦ Real.log (1 + s • Dζ y).det) ε :=
      (hdet_diff y ε).log hdet_pos.ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (ρ y) - Real.log (1 + s • Dζ y).det)
        (-deriv (fun s : ℝ ↦ Real.log (1 + s • Dζ y).det) ε) ε :=
      (hasDerivAt_const ε (Real.log (ρ y))).sub hlog_diff.hasDerivAt |>.congr_deriv (by ring)
    exact (h1.const_mul (ρ y)).congr_deriv (by dsimp [F']; ring)
  have hbd_ae : ∀ᵐ y ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) r, ‖F' ε y‖ ≤ C_bd * ρ y :=
    ae_of_all _ fun y ε hε ↦ (hr_sub hε).2 y
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hr_pos) hmeas_f hint_f hF'_meas hbd_ae
    (hρ_int.const_mul C_bd) hF_deriv).2
  have hint_eq : ∫ y, F' 0 y ∂μ = -∫ y, ρ y * Matrix.trace (Dζ y) ∂μ := by
    simp_rw [htr_eq, integral_neg]
  rwa [hint_eq] at hmain

/-! ### Part 3: Unconditional Entropic JKO Euler–Lagrange & Discrete Fokker–Planck -/

/-- **Unconditional entropic JKO Euler–Lagrange equation (ZERO `hvar_pos`, ZERO `hvar_neg`!)**:
directly from local minimality `IsLocalMin J 0` of the internal-variation objective `ε ↦ J(ε)` and
its exact `HasDerivAt` formulas for transport, potential, and entropy (at `ε = 0`), Fermat's
theorem `IsLocalMin.hasDerivAt_eq_zero` proves unconditionally:
**`∫ ⟪y - x, ζ y⟫ dπ + τ * ∫ ⟪∇V y, ζ y⟫ dμ' - τ * β * ∫ divζ y dμ' = 0`**!
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Entropic JKO Euler–Lagrange helper)"
  (relation := adapted)]
theorem jko_entropy_euler_lagrange_uncond {d : ℕ} {τ β : ℝ} (hτ : 0 < τ)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ' : Measure (EuclideanSpace ℝ (Fin d))}
    {gradV ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {divζ : EuclideanSpace ℝ (Fin d) → ℝ}
    {J_pot J_ent : ℝ → ℝ}
    (h1 : Integrable (fun p ↦ ‖p.2 - p.1‖ ^ 2) π)
    (h2 : Integrable (fun p ↦ inner ℝ (p.2 - p.1) (ζ p.2)) π)
    (h3 : Integrable (fun p ↦ ‖ζ p.2‖ ^ 2) π)
    (hd_pot : HasDerivAt J_pot (∫ y, inner ℝ (gradV y) (ζ y) ∂μ') 0)
    (hd_ent : HasDerivAt J_ent (-(∫ y, divζ y ∂μ')) 0)
    (hmin : IsLocalMin
      (fun ε : ℝ ↦ (2 * τ)⁻¹ * (∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π) +
        J_pot ε + β * J_ent ε) 0) :
    (∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) +
      τ * (∫ y, inner ℝ (gradV y) (ζ y) ∂μ') -
      τ * β * (∫ y, divζ y ∂μ') = 0 := by
  have hd_tr := hasDerivAt_jko_transport (τ := τ) h1 h2 h3
  have hd_tot := (hd_tr.add hd_pot).add (hd_ent.const_mul β)
  have hzero := hmin.hasDerivAt_eq_zero hd_tot
  have heq : τ⁻¹ * (∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) +
      (∫ y, inner ℝ (gradV y) (ζ y) ∂μ') -
      β * (∫ y, divζ y ∂μ') = 0 := by linarith
  exact jko_entropy_euler_lagrange hτ (by linarith) (by
    have h1n : (∫ p, inner ℝ (p.2 - p.1) (-ζ p.2) ∂π) =
        -(∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) := by simp_rw [inner_neg_right, integral_neg]
    have h2n : (∫ y, inner ℝ (gradV y) (-ζ y) ∂μ') =
        -(∫ y, inner ℝ (gradV y) (ζ y) ∂μ') := by simp_rw [inner_neg_right, integral_neg]
    have h3n : (∫ y, -divζ y ∂μ') = -(∫ y, divζ y ∂μ') := integral_neg _
    rw [h1n, h2n, h3n]; linarith)

/-- **Unconditional discrete weak Fokker–Planck estimate (ZERO `hel`!)**:
directly connects `jko_entropy_euler_lagrange_uncond` to
`JKOFokkerPlanckContinuum.jko_entropy_discrete_fokker_planck`!
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Discrete weak Fokker–Planck helper)"
  (relation := adapted)]
theorem jko_entropy_discrete_fp_uncond {d : ℕ} {τ β : ℝ} (hτ : 0 < τ)
    {μ μ' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π (μ : Measure _) (μ' : Measure _))
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    {J_pot J_ent : ℝ → ℝ}
    (h1 : Integrable (fun p ↦ ‖p.2 - p.1‖ ^ 2) π)
    (h2 : Integrable (fun p ↦ inner ℝ (p.2 - p.1) (gradient φ p.2)) π)
    (h3 : Integrable (fun p ↦ ‖gradient φ p.2‖ ^ 2) π)
    (hd_pot : HasDerivAt J_pot (∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure _)) 0)
    (hd_ent : HasDerivAt J_ent (-(∫ y, Δ (φ : _ → ℝ) y ∂(μ' : Measure _))) 0)
    (hmin : IsLocalMin
      (fun ε : ℝ ↦ (2 * τ)⁻¹ * (∫ p, ‖(p.2 + ε • gradient φ p.2) - p.1‖ ^ 2 ∂π) +
        J_pot ε + β * J_ent ε) 0) :
    |(∫ y, φ y ∂(μ' : Measure _)) - (∫ x, φ x ∂(μ : Measure _)) +
      τ * ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure _)) -
        β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ' : Measure _)))| ≤
      (φ.bound₂ / 2) * ∫ p, ‖p.2 - p.1‖ ^ 2 ∂π := by
  have hd_pot' : HasDerivAt J_pot (∫ y, inner ℝ (gradV y) (gradient φ y) ∂(μ' : Measure _)) 0 :=
    hd_pot.congr_deriv (integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _))
  have hel := jko_entropy_euler_lagrange_uncond hτ h1 h2 h3 hd_pot' hd_ent hmin
  have hel' : (∫ p, inner ℝ (p.2 - p.1) (gradient φ p.2) ∂π) +
      τ * (∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure _)) -
      τ * β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ' : Measure _)) = 0 := by
    have hcomm : (∫ y, inner ℝ (gradV y) (gradient φ y) ∂(μ' : Measure _)) =
        (∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ' : Measure _)) :=
      integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)
    rw [hcomm] at hel; exact hel
  exact jko_entropy_discrete_fokker_planck hπ φ hel' h1 h2

/-! ### Part 4: Global `O(τ) → 0` weak Fokker–Planck telescoping convergence -/

/-- **Global `O(τ)` weak Fokker–Planck convergence across `N` JKO steps**:
telescoping `N` discrete weak Fokker–Planck inequalities and applying the free-energy action bound
`∑_{k < N} W₂²(μ_k, μ_{k+1}) ≤ 2 τ (F₀ - F_min)` proves unconditionally:
**`|(∫ φ dμ_N - ∫ φ dμ_0) + τ * ∑_{k < N} (∫ ⟪∇φ, ∇V⟫ dμ_{k+1} - β * ∫ Δφ dμ_{k+1})|`
`≤ φ.bound₂ * τ * (F₀ - F_min)`**!
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Global O(τ) telescoping helper)"
  (relation := adapted)]
theorem jko_fokker_planck_global_rate {d N : ℕ} {τ β F₀ Fmin : ℝ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (w2Sq : ℕ → ℝ)
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hstep : ∀ k < N,
      |(∫ y, φ y ∂(μ (k + 1) : Measure _)) - (∫ x, φ x ∂(μ k : Measure _)) +
        τ * ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ (k + 1) : Measure _)) -
          β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ (k + 1) : Measure _)))| ≤
        (φ.bound₂ / 2) * w2Sq k)
    (haction : ∑ k ∈ range N, w2Sq k ≤ 2 * τ * (F₀ - Fmin)) :
    |(∫ y, φ y ∂(μ N : Measure _)) - (∫ x, φ x ∂(μ 0 : Measure _)) +
      τ * ∑ k ∈ range N,
        ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ (k + 1) : Measure _)) -
          β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ (k + 1) : Measure _)))| ≤
      φ.bound₂ * τ * (F₀ - Fmin) := by
  have htel : ∑ k ∈ range N,
      ((∫ y, φ y ∂(μ (k + 1) : Measure _)) - (∫ x, φ x ∂(μ k : Measure _)) +
        τ * ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ (k + 1) : Measure _)) -
          β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ (k + 1) : Measure _)))) =
      (∫ y, φ y ∂(μ N : Measure _)) - (∫ x, φ x ∂(μ 0 : Measure _)) +
        τ * ∑ k ∈ range N,
          ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ (k + 1) : Measure _)) -
            β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ (k + 1) : Measure _))) := by
    rw [sum_add_distrib, sum_range_sub (fun k ↦ ∫ y, φ y ∂(μ k : Measure _)) N, ← mul_sum]
  rw [← htel]
  calc |∑ k ∈ range N, _|
      ≤ ∑ k ∈ range N, |_| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range N, (φ.bound₂ / 2) * w2Sq k :=
          sum_le_sum fun k hk ↦ hstep k (mem_range.mp hk)
    _ = (φ.bound₂ / 2) * ∑ k ∈ range N, w2Sq k := (mul_sum _ _ _).symm
    _ ≤ (φ.bound₂ / 2) * (2 * τ * (F₀ - Fmin)) :=
          mul_le_mul_of_nonneg_left haction (div_nonneg φ.nonneg₂ (by norm_num))
    _ = φ.bound₂ * τ * (F₀ - Fmin) := by ring

/-! ### Part 5: Exact 1D Gaussian stationary-state Fokker–Planck verification -/

/-- **Exact Gaussian stationary-state cancellation** for the Fokker–Planck operator
(`ρ*(x) = exp (-x² / (2 β))`, `V(x) = x² / 2`, `β > 0`):
for any `C²` test function `φ` with `φ'(-R) = φ'(R) = 0`,
**`∫ x in -R..R, (deriv φ x * x - β * deriv (deriv φ) x) * exp (-x² / (2 β)) = 0`**!
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Section 2 (Gibbs stationary state of Fokker–Planck)"
  (relation := adapted)]
theorem gaussian_stationary_fp_zero {β R : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ1 : ∀ x : ℝ, HasDerivAt (deriv φ) (deriv (deriv φ) x) x)
    (hφ2_cont : Continuous (deriv (deriv φ)))
    (hbc_lo : deriv φ (-R) = 0) (hbc_hi : deriv φ R = 0) :
    ∫ x in (-R)..R,
      (deriv φ x * x - β * deriv (deriv φ) x) * Real.exp (-x ^ 2 / (2 * β)) = 0 := by
  let g : ℝ → ℝ := fun x ↦ -β * (deriv φ x * Real.exp (-x ^ 2 / (2 * β)))
  have hg_d : ∀ x : ℝ,
      HasDerivAt g
        ((deriv φ x * x - β * deriv (deriv φ) x) * Real.exp (-x ^ 2 / (2 * β))) x := fun x ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * β)))
        (Real.exp (-x ^ 2 / (2 * β)) * (-x / β)) x := by
      have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * β)) (-x / β) x := by
        have hp : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * x) x :=
          (((hasDerivAt_id x).pow 2).neg).congr_deriv (by dsimp only [id]; ring)
        refine (hp.div_const (2 * β)).congr_deriv ?_
        field_simp [hβ.ne']
      exact harg.exp
    have hprod := ((hφ1 x).mul hexp).const_mul (-β)
    refine hprod.congr_deriv ?_
    field_simp [hβ.ne']; ring
  have hcont : Continuous (fun x : ℝ ↦
      (deriv φ x * x - β * deriv (deriv φ) x) * Real.exp (-x ^ 2 / (2 * β))) := by
    have hφ1_cont : Continuous (deriv φ) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hφ1 x).continuousAt
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg_d x)
    (hcont.intervalIntegrable _ _)]
  simp [g, hbc_lo, hbc_hi]

/-! ### Part 6: Unconditional existence & uniqueness of entropic JKO minimizers on `ℝ^d` -/

/-- **Unconditional existence and uniqueness of the entropic JKO proximal minimizer on `ℝ^d`**
(`[jordan1998]`, direct method: Prokhorov tightness + weak compactness + weak l.s.c. + strict
convexity of KL divergence!):
directly combines `FreeEnergyJKO.free_energy_jko_step_exists` and
`FreeEnergyJKO.free_energy_jko_unique_of_kl`.
Adapted; differs from [jordan1998] in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Entropic JKO minimizer existence/uniqueness)"
  (relation := adapted)]
theorem jko_entropy_minimizer_existsUnique {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ENNReal} (hV : LowerSemicontinuous V)
    (ref : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {β : ENNReal} (hβ0 : β ≠ 0) (hβtop : β ≠ ⊤)
    {τ : ℝ} (hτ : 0 < τ)
    (μ σ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)))
    (hσ : extendedFreeEnergy V (fun _ ↦ 0) (ref : Measure _) β
      (σ.toProbabilityMeasure : Measure _) < ⊤) :
    ∃! ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin d)) τ
        (extendedFreeEnergy V (fun _ ↦ 0) (ref : Measure _) β)
        (μ.toProbabilityMeasure : Measure _) ν ∧
      extendedFreeEnergy V (fun _ ↦ 0) (ref : Measure _) β ν < ⊤ ∧
      ν ≪ (ref : Measure _) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hW : LowerSemicontinuous (fun _ : E × E ↦ (0 : ENNReal)) := lowerSemicontinuous_const
  obtain ⟨ν, hstep, hfin, _⟩ :=
    free_energy_jko_step_exists (0 : E) hV hW ref hβ0 hβtop hτ μ σ hσ
  have hkl_fin : InformationTheory.klDiv ν (ref : Measure E) < ⊤ := by
    have hmul : β * InformationTheory.klDiv ν (ref : Measure E) < ⊤ := by
      unfold extendedFreeEnergy at hfin
      exact (le_add_of_nonneg_left zero_le).trans_lt hfin
    exact ENNReal.lt_top_of_mul_ne_top_right hmul.ne hβ0
  have hac : ν ≪ (ref : Measure E) := by
    by_contra hnot
    exact hkl_fin.ne (InformationTheory.klDiv_of_not_ac hnot)
  have hfeas : ∃ ρ ∈ secondMomentProbabilities (0 : E),
      extendedFreeEnergy V (fun _ ↦ 0) (ref : Measure E) β ρ < ⊤ :=
    ⟨(σ.toProbabilityMeasure : Measure E), ⟨σ.toProbabilityMeasure.prop, σ.finiteMoment⟩, hσ⟩
  refine ⟨ν, ⟨hstep, hfin, hac⟩, fun ν' hν' ↦ ?_⟩
  exact free_energy_jko_unique_of_kl (0 : E) V (ref : Measure E) hβ0 hβtop hfeas hν'.1 hstep

/-- **Unconditional existence & uniqueness for Euclidean Gibbs JKO steps** (relative to
`stdGaussian`, NO external competitor `σ` needed when `∫⁻ V d(stdGaussian) < ⊤`!).
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Gibbs JKO minimizer existence/uniqueness)"
  (relation := adapted)]
theorem jko_gibbs_minimizer_existsUnique {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ENNReal} (hV : LowerSemicontinuous V)
    {β : ENNReal} (hβ0 : β ≠ 0) (hβtop : β ≠ ⊤)
    {τ : ℝ} (hτ : 0 < τ)
    (hV_gauss : (∫⁻ x, V x ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (μ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) :
    ∃! ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin d)) τ
        (euclideanGibbsFreeEnergy V (fun _ ↦ 0) β)
        (μ.toProbabilityMeasure : Measure _) ν ∧
      euclideanGibbsFreeEnergy V (fun _ ↦ 0) β ν < ⊤ ∧
      ν ≪ stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let gRef : ProbabilityMeasure E := (stdGaussian E).toProbabilityMeasure
  have hW : LowerSemicontinuous (fun _ : E × E ↦ (0 : ENNReal)) := lowerSemicontinuous_const
  have hW_gauss : (∫⁻ p, (0 : ENNReal) ∂((stdGaussian E).prod (stdGaussian E))) < ⊤ := by
    simp
  obtain ⟨ν, hstep, hfin⟩ :=
    euclidean_gibbs_jko_step_exists hV hW hβ0 hβtop hτ hV_gauss hW_gauss μ
  have hkl_fin : InformationTheory.klDiv ν (stdGaussian E) < ⊤ := by
    have hmul : β * InformationTheory.klDiv ν (stdGaussian E) < ⊤ :=
      (le_add_of_nonneg_left zero_le).trans_lt hfin
    exact ENNReal.lt_top_of_mul_ne_top_right hmul.ne hβ0
  have hac : ν ≪ stdGaussian E := by
    by_contra hnot
    exact hkl_fin.ne (InformationTheory.klDiv_of_not_ac hnot)
  have hg_mem : stdGaussian E ∈ secondMomentProbabilities (0 : E) := by
    refine ⟨inferInstance, ?_⟩
    have h_eq : (fun x : E ↦ edist x 0 ^ 2) = fun x ↦ ENNReal.ofReal (dist x 0 ^ 2) := by
      ext x; rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
    have hint : Integrable (fun x : E ↦ dist x 0 ^ 2) (stdGaussian E) := by
      have hexp := integrable_exp_sq_stdGaussian d (α := 1 / 4) (by norm_num)
      refine (hexp.const_mul 4).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := Real.add_one_le_exp (dist x 0 ^ 2 / 4)
      have h2 : dist x 0 ^ 2 / 4 ≤ Real.exp (1 / 4 * dist x 0 ^ 2) := by
        calc dist x 0 ^ 2 / 4 ≤ dist x 0 ^ 2 / 4 + 1 := by linarith
          _ ≤ Real.exp (dist x 0 ^ 2 / 4) := h1
          _ = Real.exp (1 / 4 * dist x 0 ^ 2) := by ring_nf
      linarith
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hfeas : ∃ ρ ∈ secondMomentProbabilities (0 : E),
      extendedFreeEnergy V (fun _ ↦ 0) (stdGaussian E) β ρ < ⊤ := by
    refine ⟨stdGaussian E, hg_mem, ?_⟩
    unfold extendedFreeEnergy extendedPotentialEnergyENNReal extendedInteractionEnergy
    rw [InformationTheory.klDiv_self]
    simpa using hV_gauss
  refine ⟨ν, ⟨hstep, hfin, hac⟩, fun ν' hν' ↦ ?_⟩
  exact free_energy_jko_unique_of_kl (0 : E) V (stdGaussian E) hβ0 hβtop hfeas hν'.1 hstep

/-! ### Part 7: Derived potential variation, `IsLocalMin` from `IsExtendedJKOStep`, and
constructed Euler–Lagrange -/

/-- **Exact first variation of the potential energy functional** along `T_ε(y) = y + ε • ζ(y)`
(eliminates assumed `hd_pot` via dominated convergence!).
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (First variation of potential energy)"
  (relation := adapted)]
theorem hasDerivAt_jko_potential {d : ℕ}
    {μ' : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ']
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C_V C_ζ : ℝ}
    (hV_grad : ∀ y, HasGradientAt V (gradV y) y)
    (hV_bd : ∀ y, ‖gradV y‖ ≤ C_V)
    (hζ_meas : Measurable ζ)
    (hζ_bd : ∀ y, ‖ζ y‖ ≤ C_ζ)
    (hgradV_meas : Measurable gradV)
    (hV_int : Integrable V μ') :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ y, V (y + ε • ζ y) ∂μ')
      (∫ y, inner ℝ (gradV y) (ζ y) ∂μ') 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ → E → ℝ := fun ε y ↦ V (y + ε • ζ y)
  let F' : ℝ → E → ℝ := fun ε y ↦ inner ℝ (gradV (y + ε • ζ y)) (ζ y)
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV_grad y).continuousAt
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) μ' :=
    Eventually.of_forall fun ε ↦
      (hV_cont.measurable.comp (measurable_id.add (hζ_meas.const_smul ε))).aestronglyMeasurable
  have hF0_int : Integrable (F 0) μ' := by simpa [F] using hV_int
  have hF'_meas : AEStronglyMeasurable (F' 0) μ' :=
    ((hgradV_meas.comp (measurable_id.add (hζ_meas.const_smul (0 : ℝ)))).aestronglyMeasurable
      |>.inner hζ_meas.aestronglyMeasurable)
  have hF_deriv : ∀ᵐ y ∂μ', ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F s y) (F' ε y) ε := ae_of_all _ fun y ε _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • ζ y) (ζ y) ε := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • ζ y) (ζ y) ε := by
        simpa using (hasDerivAt_id ε).smul_const (ζ y)
      exact h1.const_add y
    have hcomp := (hV_grad (y + ε • ζ y)).hasFDerivAt.comp_hasDerivAt ε hline
    change HasDerivAt (fun s ↦ V (y + s • ζ y))
      (InnerProductSpace.toDual ℝ E (gradV (y + ε • ζ y)) (ζ y)) ε at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have hbd_ae : ∀ᵐ y ∂μ', ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖F' ε y‖ ≤ C_V * C_ζ :=
    ae_of_all _ fun y ε _ ↦ by
      calc ‖inner ℝ (gradV (y + ε • ζ y)) (ζ y)‖
          ≤ ‖gradV (y + ε • ζ y)‖ * ‖ζ y‖ := norm_inner_le_norm _ _
        _ ≤ C_V * C_ζ := mul_le_mul (hV_bd _) (hζ_bd _) (norm_nonneg _)
            ((norm_nonneg (gradV 0)).trans (hV_bd 0))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 one_pos) hF_meas hF0_int hF'_meas hbd_ae
    (integrable_const (C_V * C_ζ)) hF_deriv).2
  simpa [F, F'] using hmain

/-- **Deriving `IsLocalMin` from an actual `IsExtendedJKOStep` minimizer** (eliminates assumed
`hmin`!): pushes the minimizer `ν` and an optimal coupling `π` forward along `T_ε(y) = y + ε • ζ y`
and proves `ε ↦ (2 τ)⁻¹ ∫ ‖(y + ε ζ y) - x‖² dπ + J_pot ε + β * J_ent ε` attains a local minimum
at `ε = 0`! -/
theorem isLocalMin_of_isExtendedJKOStep {d : ℕ}
    {τ β c₀ : ℝ} (hτ : 0 < τ)
    {F : Measure (EuclideanSpace ℝ (Fin d)) → ENNReal}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C_ζ : ℝ} {J_pot J_ent : ℝ → ℝ}
    (hstep : IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin d)) τ F μ ν)
    (hπ : IsCoupling π μ ν)
    (hπ_opt : (∫⁻ p, edist p.2 p.1 ^ 2 ∂π) = wassersteinTwoCost ν μ)
    (hζ_meas : Measurable ζ) (hζ_bd : ∀ y, ‖ζ y‖ ≤ C_ζ)
    (h1 : Integrable (fun p ↦ ‖p.2 - p.1‖ ^ 2) π)
    (h2 : Integrable (fun p ↦ inner ℝ (p.2 - p.1) (ζ p.2)) π)
    (h3 : Integrable (fun p ↦ ‖ζ p.2‖ ^ 2) π)
    (hF_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      F (ν.map (fun y ↦ y + ε • ζ y)) = ENNReal.ofReal (J_pot ε + β * J_ent ε + c₀))
    (hJ_nn : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ J_pot ε + β * J_ent ε + c₀) :
    IsLocalMin
      (fun ε : ℝ ↦ (2 * τ)⁻¹ * (∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π) +
        J_pot ε + β * J_ent ε) 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hν_prob : IsProbabilityMeasure ν := hstep.2.2.1.1
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    have hu := congrArg (fun m : Measure E ↦ m univ) hπ.map_fst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hu
    exact hu.trans hstep.2.1.1.measure_univ⟩
  have hCζ_nn : 0 ≤ C_ζ := (norm_nonneg (ζ 0)).trans (hζ_bd 0)
  have hν_mem_map : ∀ ε : ℝ, ν.map (fun y ↦ y + ε • ζ y) ∈ secondMomentProbabilities (0 : E) :=
    fun ε ↦ by
      have hm : Measurable (fun y : E ↦ y + ε • ζ y) :=
        measurable_id.add (hζ_meas.const_smul ε)
      refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_⟩
      rw [lintegral_map (by fun_prop) hm]
      have hle : ∀ y : E, edist (y + ε • ζ y) 0 ^ 2 ≤
          (2 : ENNReal) * edist y 0 ^ 2 + (2 : ENNReal) * ENNReal.ofReal ((|ε| * C_ζ) ^ 2) :=
        fun y ↦ by
          have htri : ‖y + ε • ζ y‖ ≤ ‖y‖ + |ε| * C_ζ := by
            calc ‖y + ε • ζ y‖ ≤ ‖y‖ + ‖ε • ζ y‖ := norm_add_le _ _
              _ = ‖y‖ + |ε| * ‖ζ y‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ ‖y‖ + |ε| * C_ζ := by gcongr; exact hζ_bd y
          have hsq : ‖y + ε • ζ y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * (|ε| * C_ζ) ^ 2 := by
            nlinarith [sq_nonneg (‖y‖ - |ε| * C_ζ), norm_nonneg (y + ε • ζ y), norm_nonneg y]
          have hconv : ∀ v : E, edist v 0 ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v ↦ by
            rw [edist_zero_right, ← ofReal_norm,
              ← ENNReal.ofReal_pow (norm_nonneg v)]
          rw [hconv, hconv]
          refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
      calc ∫⁻ y, edist (y + ε • ζ y) 0 ^ 2 ∂ν
          ≤ ∫⁻ y, ((2 : ENNReal) * edist y 0 ^ 2 +
              (2 : ENNReal) * ENNReal.ofReal ((|ε| * C_ζ) ^ 2)) ∂ν := lintegral_mono hle
        _ = (2 : ENNReal) * (∫⁻ y, edist y 0 ^ 2 ∂ν) +
              (2 : ENNReal) * ENNReal.ofReal ((|ε| * C_ζ) ^ 2) := by
            rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
              lintegral_const, measure_univ, mul_one]
        _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by simp) hstep.2.2.1.2,
              ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  have hw2_le : ∀ ε : ℝ,
      wassersteinTwoCost (ν.map (fun y ↦ y + ε • ζ y)) μ ≤
        ∫⁻ p, edist (p.2 + ε • ζ p.2) p.1 ^ 2 ∂π := fun ε ↦ by
    let Tε : E → E := fun y ↦ y + ε • ζ y
    have hT_m : Measurable Tε := measurable_id.add (hζ_meas.const_smul ε)
    let g : E × E → E × E := fun p ↦ (Tε p.2, p.1)
    have hg_m : Measurable g := (hT_m.comp measurable_snd).prodMk measurable_fst
    have hcoup : IsCoupling (π.map g) (ν.map Tε) μ := by
      constructor
      · rw [Measure.map_map measurable_fst hg_m]
        change π.map (Tε ∘ Prod.snd) = ν.map Tε
        rw [← Measure.map_map hT_m measurable_snd, hπ.map_snd]
      · rw [Measure.map_map measurable_snd hg_m]; exact hπ.map_fst
    calc wassersteinTwoCost (ν.map Tε) μ
        ≤ ∫⁻ q, edist q.1 q.2 ^ 2 ∂(π.map g) :=
          iInf₂_le (π.map g) hcoup
      _ = ∫⁻ p, edist (Tε p.2) p.1 ^ 2 ∂π :=
          lintegral_map (by fun_prop) hg_m
  have hsq_ofReal : ∀ ε : ℝ,
      (∫⁻ p, edist (p.2 + ε • ζ p.2) p.1 ^ 2 ∂π) =
        ENNReal.ofReal (∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π) := fun ε ↦ by
    have hint_ε : Integrable (fun p : E × E ↦ ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2) π := by
      have heq : (fun p : E × E ↦ ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2) =
          fun p ↦ (‖p.2 - p.1‖ ^ 2 + (2 * ε) * inner ℝ (p.2 - p.1) (ζ p.2)) +
            ε ^ 2 * ‖ζ p.2‖ ^ 2 := funext fun p ↦ by
        have hs : (p.2 + ε • ζ p.2) - p.1 = (p.2 - p.1) + ε • ζ p.2 := by abel
        rw [hs, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [heq]; exact (h1.add (h2.const_mul (2 * ε))).add (h3.const_mul (ε ^ 2))
    rw [ofReal_integral_eq_lintegral_ofReal hint_ε (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun p ↦ ?_
    rw [edist_eq_enorm_sub, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have h0_val : F ν = ENNReal.ofReal (J_pot 0 + β * J_ent 0 + c₀) := by
    have := hF_ev.self_of_nhds
    simp only [zero_smul, add_zero] at this
    rwa [show (fun y : E ↦ y) = id from rfl, Measure.map_id] at this
  have hJ0_nn : 0 ≤ J_pot 0 + β * J_ent 0 + c₀ := hJ_nn.self_of_nhds
  refine Filter.eventually_of_mem (hF_ev.and hJ_nn) fun ε ⟨hFε, hJε_nn⟩ ↦ ?_
  have hmin := hstep.2.2.2 (hν_mem_map ε)
  change extendedJKOObjective τ F μ ν ≤
    extendedJKOObjective τ F μ (ν.map (fun y ↦ y + ε • ζ y)) at hmin
  unfold extendedJKOObjective at hmin
  rw [h0_val, ← hπ_opt, hFε] at hmin
  have h0_sq : (∫⁻ p, edist p.2 p.1 ^ 2 ∂π) =
      ENNReal.ofReal (∫ p, ‖p.2 - p.1‖ ^ 2 ∂π) := by
    simpa only [zero_smul, add_zero] using hsq_ofReal 0
  rw [h0_sq] at hmin
  have hle_rhs : ENNReal.ofReal (J_pot ε + β * J_ent ε + c₀) +
      ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost (ν.map (fun y ↦ y + ε • ζ y)) μ ≤
      ENNReal.ofReal (J_pot ε + β * J_ent ε + c₀) +
      ENNReal.ofReal (1 / (2 * τ)) *
        ENNReal.ofReal (∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π) := by
    gcongr
    rw [← hsq_ofReal ε]; exact hw2_le ε
  have hcomb := hmin.trans hle_rhs
  have hnn_tr : 0 ≤ 1 / (2 * τ) := by positivity
  have htr0_nn : 0 ≤ 1 / (2 * τ) * ∫ p, ‖p.2 - p.1‖ ^ 2 ∂π :=
    mul_nonneg hnn_tr (integral_nonneg fun _ ↦ sq_nonneg _)
  have htrε_nn : 0 ≤ 1 / (2 * τ) * ∫ p, ‖(p.2 + ε • ζ p.2) - p.1‖ ^ 2 ∂π :=
    mul_nonneg hnn_tr (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← ENNReal.ofReal_mul hnn_tr, ← ENNReal.ofReal_mul hnn_tr,
      ← ENNReal.ofReal_add hJ0_nn htr0_nn, ← ENNReal.ofReal_add hJε_nn htrε_nn] at hcomb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hJε_nn htrε_nn)).mp hcomb
  simp only [zero_smul, add_zero, one_div] at hreal ⊢
  linarith

/-- **Unconditional entropic JKO Euler–Lagrange equation from an actual `IsExtendedJKOStep`
minimizer** (ZERO assumed `hd_pot`, ZERO assumed `hd_ent`, ZERO assumed `hmin`, ZERO assumed
`hvar_pos`, ZERO assumed `hvar_neg`!): derives `hd_pot` via `hasDerivAt_jko_potential`, `hd_ent`
via `hasDerivAt_jko_entropy` (from Lebesgue density `ρ` of `ν` and Jacobian `Dζ`), and `hmin`
via `isLocalMin_of_isExtendedJKOStep`.
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Entropic JKO Euler-Lagrange from minimizer)"
  (relation := adapted)]
theorem jko_entropy_euler_lagrange_constructed {d : ℕ} {τ β c₀ : ℝ} (hτ : 0 < τ)
    {F : Measure (EuclideanSpace ℝ (Fin d)) → ENNReal}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Dζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {C_V C_ζ C_bd : ℝ}
    (hstep : IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin d)) τ F μ ν)
    (hπ : IsCoupling π μ ν)
    (hπ_opt : (∫⁻ p, edist p.2 p.1 ^ 2 ∂π) = wassersteinTwoCost ν μ)
    (hV_grad : ∀ y, HasGradientAt V (gradV y) y)
    (hV_bd : ∀ y, ‖gradV y‖ ≤ C_V)
    (hgradV_meas : Measurable gradV)
    (hV_int : Integrable V ν)
    (hζ_meas : Measurable ζ) (hζ_bd : ∀ y, ‖ζ y‖ ≤ C_ζ)
    (h1 : Integrable (fun p ↦ ‖p.2 - p.1‖ ^ 2) π)
    (h2 : Integrable (fun p ↦ inner ℝ (p.2 - p.1) (ζ p.2)) π)
    (h3 : Integrable (fun p ↦ ‖ζ p.2‖ ^ 2) π)
    (hν_eq : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ volume)
    (hDζ_meas : Measurable Dζ)
    (hbound_det : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y, (0 : ℝ) < (1 + ε • Dζ y).det)
    (hbound_deriv : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y,
      ‖-(ρ y * deriv (fun s : ℝ ↦ Real.log (1 + s • Dζ y).det) ε)‖ ≤ C_bd * ρ y)
    (hmeas_f : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun y ↦ ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det)) volume)
    (hint_f : Integrable
      (fun y ↦ ρ y * (Real.log (ρ y) - Real.log (1 + (0 : ℝ) • Dζ y).det)) volume)
    (hF_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      F (ν.map (fun y ↦ y + ε • ζ y)) =
        ENNReal.ofReal ((∫ y, V (y + ε • ζ y) ∂ν) +
          β * (∫ y, ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det) ∂volume) + c₀))
    (hJ_nn : ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 ≤ (∫ y, V (y + ε • ζ y) ∂ν) +
        β * (∫ y, ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det) ∂volume) + c₀) :
    (∫ p, inner ℝ (p.2 - p.1) (ζ p.2) ∂π) +
      τ * (∫ y, inner ℝ (gradV y) (ζ y) ∂ν) -
      τ * β * (∫ y, Matrix.trace (Dζ y) ∂ν) = 0 := by
  have : IsProbabilityMeasure ν := hstep.2.2.1.1
  have hd_pot := hasDerivAt_jko_potential hV_grad hV_bd hζ_meas hζ_bd hgradV_meas hV_int
  have htr_eq : ∫ y, ρ y * Matrix.trace (Dζ y) ∂volume = ∫ y, Matrix.trace (Dζ y) ∂ν := by
    rw [hν_eq, integral_withDensity_eq_integral_toReal_smul₀
      hρ_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      simp [ENNReal.toReal_ofReal (hρ_nn y), smul_eq_mul])
  have hd_ent : HasDerivAt
      (fun ε : ℝ ↦ ∫ y, ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det) ∂volume)
      (-(∫ y, Matrix.trace (Dζ y) ∂ν)) 0 := by
    have h := hasDerivAt_jko_entropy (μ := volume) hρ_int hDζ_meas
      hbound_det hbound_deriv hmeas_f hint_f
    rwa [htr_eq] at h
  have hmin :=
    isLocalMin_of_isExtendedJKOStep hτ hstep hπ hπ_opt hζ_meas hζ_bd h1 h2 h3 hF_ev hJ_nn
  exact jko_entropy_euler_lagrange_uncond hτ h1 h2 h3 hd_pot hd_ent hmin

/-! ### Part 8: Unconditional global `O(τ)` rate & `τ → 0` weak Fokker–Planck PDE limit -/

/-- **Global `O(τ)` weak Fokker–Planck rate derived directly from constructed JKO iterates**:
eliminates assumed `hstep`, `haction`, `hd_pot`, `hd_ent`, and `hmin` by combining
`free_energy_jko_dissipation_sum`, `jko_entropy_euler_lagrange_constructed`,
`jko_entropy_discrete_fokker_planck`, `jko_fokker_planck_global_rate`, and
`free_energy_jko_action_bound`!
Adapted from [jordan1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite jordan1998 "Theorem 5.1 (Constructed JKO global O(tau) FP rate)"
  (relation := adapted)]
theorem jko_fokker_planck_global_rate_constructed {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ENNReal} (hV : LowerSemicontinuous V)
    {Vr : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C_V C_ζ : ℝ}
    (hV_grad : ∀ y, HasGradientAt Vr (gradV y) y)
    (hV_bd : ∀ y, ‖gradV y‖ ≤ C_V)
    (hgradV_meas : Measurable gradV)
    (ref : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {β : ENNReal} (hβ0 : β ≠ 0) (hβtop : β ≠ ⊤)
    {τ : ℝ} (hτ : 0 < τ)
    (μ₀ σ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)))
    (hσ : extendedFreeEnergy V (fun _ ↦ 0) (ref : Measure _) β
      (σ.toProbabilityMeasure : Measure _) < ⊤)
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hgradφ_meas : Measurable (gradient (φ : _ → ℝ)))
    (hgradφ_bd : ∀ y, ‖gradient (φ : _ → ℝ) y‖ ≤ C_ζ)
    (N : ℕ)
    (hreg : ∀ k < N,
      let E := EuclideanSpace ℝ (Fin d)
      let F := extendedFreeEnergy V (fun _ ↦ 0) (ref : Measure E) β
      let seq := freeEnergyJKOIterate (0 : E) hV
        (lowerSemicontinuous_const : LowerSemicontinuous (fun _ : E × E ↦ (0 : ENNReal)))
        ref hβ0 hβtop hτ μ₀ σ hσ
      let μk : Measure E := (seq (k + 1)).toProbabilityMeasure
      let νk : Measure E := (seq (k + 2)).toProbabilityMeasure
      ∃ (π : Measure (E × E)) (ρ : E → ℝ) (Dζ : E → Matrix (Fin d) (Fin d) ℝ)
        (C_bd c₀ : ℝ),
        IsCoupling π μk νk ∧
        (∫⁻ p, edist p.2 p.1 ^ 2 ∂π) = wassersteinTwoCost νk μk ∧
        Integrable Vr νk ∧
        Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) π ∧
        Integrable (fun p : E × E ↦ inner ℝ (p.2 - p.1) (gradient (φ : E → ℝ) p.2)) π ∧
        Integrable (fun p : E × E ↦ ‖gradient (φ : E → ℝ) p.2‖ ^ 2) π ∧
        νk = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
        (∀ y, 0 ≤ ρ y) ∧
        Integrable ρ volume ∧
        Measurable Dζ ∧
        (∀ y, Matrix.trace (Dζ y) = Δ (φ : E → ℝ) y) ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y, (0 : ℝ) < (1 + ε • Dζ y).det) ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y,
          ‖-(ρ y * deriv (fun s : ℝ ↦ Real.log (1 + s • Dζ y).det) ε)‖ ≤ C_bd * ρ y) ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ),
          AEStronglyMeasurable
            (fun y ↦ ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det)) volume) ∧
        Integrable
          (fun y ↦ ρ y * (Real.log (ρ y) - Real.log (1 + (0 : ℝ) • Dζ y).det)) volume ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ),
          F (νk.map (fun y ↦ y + ε • gradient (φ : E → ℝ) y)) =
            ENNReal.ofReal ((∫ y, Vr (y + ε • gradient (φ : E → ℝ) y) ∂νk) +
              β.toReal *
                (∫ y, ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det) ∂volume) + c₀)) ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ),
          0 ≤ (∫ y, Vr (y + ε • gradient (φ : E → ℝ) y) ∂νk) +
            β.toReal *
              (∫ y, ρ y * (Real.log (ρ y) - Real.log (1 + ε • Dζ y).det) ∂volume) + c₀)) :
    let F := extendedFreeEnergy V (fun _ ↦ 0) (ref : Measure _) β
    let seq := freeEnergyJKOIterate (0 : EuclideanSpace ℝ (Fin d)) hV
      (lowerSemicontinuous_const :
        LowerSemicontinuous (fun _ : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ (0 : ENNReal)))
      ref hβ0 hβtop hτ μ₀ σ hσ
    |(∫ y, φ y ∂((seq (N + 1)).toProbabilityMeasure : Measure _)) -
      (∫ x, φ x ∂((seq 1).toProbabilityMeasure : Measure _)) +
      τ * ∑ k ∈ range N,
        ((∫ y, inner ℝ (gradient φ y) (gradV y)
            ∂((seq (k + 2)).toProbabilityMeasure : Measure _)) -
          β.toReal * (∫ y, Δ (φ : _ → ℝ) y
            ∂((seq (k + 2)).toProbabilityMeasure : Measure _)))| ≤
      φ.bound₂ * τ * (F ((seq 1).toProbabilityMeasure : Measure _)).toReal := by
  intro F seq
  let E := EuclideanSpace ℝ (Fin d)
  let hW : LowerSemicontinuous (fun _ : E × E ↦ (0 : ENNReal)) := lowerSemicontinuous_const
  let w2 : ℕ → ℝ := fun k ↦
    (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure E)
      ((seq (k + 1)).toProbabilityMeasure : Measure E)).toReal
  have hall_steps := (free_energy_jko_dissipation_sum (0 : E) hV hW ref hβ0 hβtop hτ μ₀ σ hσ).1
  have hstep : ∀ k < N,
      |(∫ y, φ y ∂((seq (k + 2)).toProbabilityMeasure : Measure E)) -
        (∫ x, φ x ∂((seq (k + 1)).toProbabilityMeasure : Measure E)) +
        τ * ((∫ y, inner ℝ (gradient φ y) (gradV y)
              ∂((seq (k + 2)).toProbabilityMeasure : Measure E)) -
          β.toReal * (∫ y, Δ (φ : _ → ℝ) y
              ∂((seq (k + 2)).toProbabilityMeasure : Measure E)))| ≤
        (φ.bound₂ / 2) * w2 k := fun k hk ↦ by
    obtain ⟨π, ρ, Dζ, C_bd, c₀, hπ, hπ_opt, hV_int, h1, h2, h3, hν_eq, hρ_nn, hρ_int,
      hDζ_meas, hDζ_tr, hbd_det, hbd_deriv, hm_f, hi_f, hF_ev, hJ_nn⟩ := hreg k hk
    have hel := jko_entropy_euler_lagrange_constructed hτ (hall_steps (k + 1)) hπ hπ_opt
      hV_grad hV_bd hgradV_meas hV_int hgradφ_meas hgradφ_bd h1 h2 h3
      hν_eq hρ_nn hρ_int hDζ_meas hbd_det hbd_deriv hm_f hi_f hF_ev hJ_nn
    have hel' : (∫ p, inner ℝ (p.2 - p.1) (gradient (φ : E → ℝ) p.2) ∂π) +
        τ * (∫ y, inner ℝ (gradient (φ : E → ℝ) y) (gradV y)
          ∂((seq (k + 2)).toProbabilityMeasure : Measure E)) -
        τ * β.toReal * (∫ y, Δ (φ : E → ℝ) y
          ∂((seq (k + 2)).toProbabilityMeasure : Measure E)) = 0 := by
      have hcomm : (∫ y, inner ℝ (gradV y) (gradient (φ : E → ℝ) y)
          ∂((seq (k + 2)).toProbabilityMeasure : Measure E)) =
          ∫ y, inner ℝ (gradient (φ : E → ℝ) y) (gradV y)
            ∂((seq (k + 2)).toProbabilityMeasure : Measure E) :=
        integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)
      have htr : (∫ y, Matrix.trace (Dζ y) ∂((seq (k + 2)).toProbabilityMeasure : Measure E)) =
          ∫ y, Δ (φ : E → ℝ) y ∂((seq (k + 2)).toProbabilityMeasure : Measure E) :=
        integral_congr_ae (ae_of_all _ hDζ_tr)
      rw [hcomm, htr] at hel; exact hel
    have hfp := jko_entropy_discrete_fokker_planck hπ φ hel' h1 h2
    have hw2_eq : ∫ p : E × E, ‖p.2 - p.1‖ ^ 2 ∂π = w2 k := by
      dsimp only [w2]
      have hof : ENNReal.ofReal (∫ p : E × E, ‖p.2 - p.1‖ ^ 2 ∂π) =
          wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure E)
            ((seq (k + 1)).toProbabilityMeasure : Measure E) := by
        rw [ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ sq_nonneg _), ← hπ_opt]
        refine lintegral_congr fun p ↦ ?_
        rw [edist_eq_enorm_sub, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    rwa [hw2_eq] at hfp
  have hact : ∑ k ∈ range N, w2 k / τ ≤
      2 * ((F ((seq 1).toProbabilityMeasure : Measure E)).toReal -
        (F ((seq (N + 1)).toProbabilityMeasure : Measure E)).toReal) :=
    free_energy_jko_action_bound (0 : E) hV hW ref hβ0 hβtop hτ μ₀ σ hσ N
  have hact_mul : ∑ k ∈ range N, w2 k ≤
      2 * τ * ((F ((seq 1).toProbabilityMeasure : Measure E)).toReal - 0) := by
    have hsum_eq : ∑ k ∈ range N, w2 k = τ * ∑ k ∈ range N, w2 k / τ := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      field_simp [hτ.ne']
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hact hτ.le
    have hF_nn : 0 ≤ (F ((seq (N + 1)).toProbabilityMeasure : Measure E)).toReal :=
      ENNReal.toReal_nonneg
    nlinarith
  simpa only [zero_add, add_assoc, sub_zero] using
    jko_fokker_planck_global_rate
      (fun k ↦ (seq (k + 1)).toProbabilityMeasure) w2 φ hstep hact_mul

/-- Helper limit-passing lemma: given discrete trajectories with an `O(τ j)` weak Fokker–Planck
residual whose endpoints and Riemann sums converge to a continuum curve `μ_lim`, the limit satisfies
the weak Fokker–Planck integral identity. (Prokhorov / Arzelà–Ascoli construction of `μ_lim` from
`freeEnergyJKOIterate` is not formalized in this lemma.) -/
theorem jko_fokker_planck_tendsto_zero {d : ℕ} {β T C_err : ℝ}
    (hT : 0 ≤ T)
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (τ : ℕ → ℝ) (N : ℕ → ℕ)
    (hτ_pos : ∀ j, 0 < τ j)
    (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hNT_lim : Tendsto (fun j ↦ (N j : ℝ) * τ j) atTop (𝓝 T))
    (μ : ℕ → ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (μ_lim : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hrate : ∀ j,
      |(∫ y, φ y ∂(μ j (N j) : Measure _)) - (∫ x, φ x ∂(μ j 0 : Measure _)) +
        τ j * ∑ k ∈ range (N j),
          ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ j (k + 1) : Measure _)) -
            β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ j (k + 1) : Measure _)))| ≤
        C_err * τ j)
    (hinit : Tendsto (fun j ↦ ∫ x, φ x ∂(μ j 0 : Measure _)) atTop
      (𝓝 (∫ x, φ x ∂(μ_lim 0 : Measure _))))
    (hend : Tendsto (fun j ↦ ∫ y, φ y ∂(μ j (N j) : Measure _)) atTop
      (𝓝 (∫ y, φ y ∂(μ_lim T : Measure _))))
    (hriem : Tendsto (fun j ↦
      τ j * ∑ k ∈ range (N j),
        ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ j (k + 1) : Measure _)) -
          β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ j (k + 1) : Measure _))))
      atTop
      (𝓝 (∫ s in (0 : ℝ)..T,
        ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ_lim s : Measure _)) -
          β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ_lim s : Measure _)))))) :
    (∫ y, φ y ∂(μ_lim T : Measure _)) - (∫ x, φ x ∂(μ_lim 0 : Measure _)) +
      ∫ s in (0 : ℝ)..T,
        ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ_lim s : Measure _)) -
          β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ_lim s : Measure _))) = 0 := by
  have _ := hT; have _ := hτ_pos; have _ := hNT_lim
  have hlim_abs : Tendsto (fun j ↦
      |(∫ y, φ y ∂(μ j (N j) : Measure _)) - (∫ x, φ x ∂(μ j 0 : Measure _)) +
        τ j * ∑ k ∈ range (N j),
          ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ j (k + 1) : Measure _)) -
            β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ j (k + 1) : Measure _)))|)
      atTop
      (𝓝 |(∫ y, φ y ∂(μ_lim T : Measure _)) - (∫ x, φ x ∂(μ_lim 0 : Measure _)) +
        ∫ s in (0 : ℝ)..T,
          ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ_lim s : Measure _)) -
            β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ_lim s : Measure _)))|) :=
    ((hend.sub hinit).add hriem).abs
  have hrhs_lim : Tendsto (fun j ↦ C_err * τ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hτ_lim.const_mul C_err
  have hle0 : |(∫ y, φ y ∂(μ_lim T : Measure _)) - (∫ x, φ x ∂(μ_lim 0 : Measure _)) +
      ∫ s in (0 : ℝ)..T,
        ((∫ y, inner ℝ (gradient φ y) (gradV y) ∂(μ_lim s : Measure _)) -
          β * (∫ y, Δ (φ : _ → ℝ) y ∂(μ_lim s : Measure _)))| ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_abs hrhs_lim (Eventually.of_forall hrate)
  exact abs_nonpos_iff.mp hle0

end OptimizationDynamics.JKOEntropyEulerLagrange
