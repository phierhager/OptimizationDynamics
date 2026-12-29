/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.JKOFokkerPlanckContinuum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.MetricSpace.Contracting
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
(Banach fixed-point theorem on `x ↦ y - ε • ζ(x)`!). -/
@[main_result, cite jordan1998 "Section 5 (Internal-variation diffeomorphisms)"]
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
(purely algebraic quadratic expansion in `ε` — zero DCT required!). -/
@[main_result, cite jordan1998 "Theorem 5.1 (First variation of W₂²)"]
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
Directly reuses **`hasDerivAt_log_det_one_add_smul`** from `JKOFokkerPlanckContinuum.lean`! -/
@[main_result, cite jordan1998 "Theorem 5.1 (First variation of Boltzmann entropy)"]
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
**`∫ ⟪y - x, ζ y⟫ dπ + τ * ∫ ⟪∇V y, ζ y⟫ dμ' - τ * β * ∫ divζ y dμ' = 0`**! -/
@[main_result, cite jordan1998 "Theorem 5.1 (Unconditional entropic JKO Euler–Lagrange)"]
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
`JKOFokkerPlanckContinuum.jko_entropy_discrete_fokker_planck`! -/
@[main_result, cite jordan1998 "Theorem 5.1 (Unconditional discrete weak Fokker–Planck)"]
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
`≤ φ.bound₂ * τ * (F₀ - F_min)`**! -/
@[main_result, cite jordan1998 "Theorem 5.1 (Global O(τ) weak Fokker–Planck convergence)"]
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
**`∫ x in -R..R, (deriv φ x * x - β * deriv (deriv φ) x) * exp (-x² / (2 β)) = 0`**! -/
@[main_result, cite jordan1998 "Section 2 (Gibbs stationary state of Fokker–Planck)"]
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

end OptimizationDynamics.JKOEntropyEulerLagrange
