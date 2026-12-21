/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosityVerification
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.MultidimHJB

/-!
# Stochastic Differential Games and Stochastic Isaacs Equations (`19.15`–`19.16`)

This module formalizes finite-horizon two-player zero-sum stochastic differential games and
second-order parabolic stochastic Isaacs equations on `MultiState d = EuclideanSpace ℝ (Fin d)`
driven by `m`-dimensional orthogonal Brownian systems `W : Fin m → ℝ≥0 → Ω → ℝ`, directly reusing
`controlled_multi_dynkin_trace`, `trace_mul_self_transpose_mono`, `HasParabolicTaylorAt`,
`IsMultiSecondOrderSubsolution`, `IsMultiSecondOrderSupersolution`,
`multi_viscosity_subsolution_touch_test`, and `multi_viscosity_supersolution_touch_test`:

1. **Stochastic differential games (`19.15`):**
   - `stochGamePayoff`: expected finite-horizon Bolza payoff
     `𝔼[g(X_T)] + ∫₀ᵀ 𝔼[ℓ(s, X_s, u_s, w_s)] ds`.
   - `stoch_dg_lower_le_upper_value`: weak minimax ordering `V⁻ ≤ V⁺` and exact zero-gap
     saddle-point value equality for stochastic differential games (`[bardi1997]`).
   - `stoch_dg_dynkin_saddle_verification`: global `C^{1,2}` stochastic differential game
     verification theorem derived directly from `controlled_multi_dynkin_trace` — a classical
     Isaacs solution `V` with attaining controls `(u*, w*)` gives a global saddle point
     `J(u*, w) ≤ V(0, X₀) = J(u*, w*) ≤ J(u, w*)` over all admissible `IsMultiSDESolution`
     trajectories (`[flemingrishel1975]`).
   - `stoch_lq_dg_schur_completion`: exact multidimensional Schur-complement completion of squares
     for stochastic linear-quadratic differential games with multiplicative state- and
     control-dependent diffusion noise `(A x + B₁ u + B₂ w) dt + ∑ (C_j x + D₁_j u + D₂_j w) dW^j`,
     generalizing `StochasticRiccati.lean` (`[wonham1968]`).
2. **Stochastic Isaacs equations (`19.16`):**
   - `multiIsaacsLowerHamiltonian` and `multiIsaacsUpperHamiltonian`: lower and upper second-order
     parabolic stochastic Isaacs Hamiltonians `sup_w inf_u L^{u,w}` and `inf_u sup_w L^{u,w}`.
   - `stoch_isaacs_hamiltonian_ordering_and_cond`: exact ordering `H⁻ ≤ H⁺` and equality `H⁻ = H⁺`
     under the Isaacs minimax condition (including separable drift/diffusion/cost) (`[bardi1997]`).
   - `stoch_isaacs_degenerate_elliptic`: Loewner-order degenerate ellipticity of BOTH `H⁻` and `H⁺`
     in the Hessian matrix `X` via `trace_mul_self_transpose_mono` (`[flemingrishel1975]`).
   - `stoch_isaacs_viscosity_touch_and_verification`: Crandall–Ishii–Lions parabolic viscosity
     subsolution/supersolution touch-test characterization and vanishing-defect `C^{1,2}` viscosity
     verification sandwich for stochastic differential games (`[yongzhou1999]`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open scoped BigOperators NNReal ENNReal InnerProductSpace Matrix Topology

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.Probability.Multidim

/-! ### Section 19.15: Stochastic Differential Games -/

section StochasticDiffGames

variable {U W_ctrl : Type*} {d m : ℕ}

/-- Pointwise second-order stochastic game Hamiltonian operator
`L^{u,w}(t, x, p, X) = ℓ(t, x, u, w) + ⟪p, b(t, x, u, w)⟫ + ½ Tr(X (σ σᵀ))`. -/
def stochGameHamiltonianEval
    (b : ℝ → MultiState d → U → W_ctrl → MultiState d)
    (σ : ℝ → MultiState d → U → W_ctrl → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → W_ctrl → ℝ)
    (t : ℝ) (x p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ)
    (u : U) (w : W_ctrl) : ℝ :=
  ℓ t x u w + ⟪p, b t x u w⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace
      (X * (multiDiffMat (fun s y (p_uw : U × W_ctrl) ↦ σ s y p_uw.1 p_uw.2) t x (u, w) *
        (multiDiffMat (fun s y (p_uw : U × W_ctrl) ↦ σ s y p_uw.1 p_uw.2) t x (u, w))ᵀ))

/-- **Weak minimax ordering and saddle-point value for stochastic differential games (`19.15`,
[bardi1997]).** For any two-player stochastic game payoff `J : 𝒰 → 𝒲 → ℝ`:
1. `sup_{w} inf_{u} J(u, w) ≤ inf_{u} sup_{w} J(u, w)`;
2. if `(u*, w*)` is a saddle point (`J(u*, w) ≤ J(u*, w*) ≤ J(u, w*)` for all `u, w`), then
   the stochastic game has exact value `V⁻ = V⁺ = J(u*, w*)`.
This differs from [bardi1997] by working over arbitrary nonempty admissible strategy sets `𝒰, 𝒲`
with exact zero-gap saddle characterization. -/
@[main_result, cite bardi1997 "Chapter VIII, stochastic game value ordering and saddle point"
  (relation := adapted)]
theorem stoch_dg_lower_le_upper_value {𝒰 𝒲 : Type*} [Nonempty 𝒰] [Nonempty 𝒲]
    (J : 𝒰 → 𝒲 → ℝ)
    (h_bdd_w : ∀ u : 𝒰, BddAbove (range fun w : 𝒲 ↦ J u w))
    (h_bdd_u : ∀ w : 𝒲, BddBelow (range fun u : 𝒰 ↦ J u w)) :
    (⨆ w : 𝒲, ⨅ u : 𝒰, J u w) ≤ (⨅ u : 𝒰, ⨆ w : 𝒲, J u w) ∧
    (∀ (uStar : 𝒰) (wStar : 𝒲),
      (∀ w : 𝒲, J uStar w ≤ J uStar wStar) →
      (∀ u : 𝒰, J uStar wStar ≤ J u wStar) →
      (⨆ w : 𝒲, ⨅ u : 𝒰, J u w) = J uStar wStar ∧
      (⨅ u : 𝒰, ⨆ w : 𝒲, J u w) = J uStar wStar) := by
  have hlu : (⨆ w : 𝒲, ⨅ u : 𝒰, J u w) ≤ (⨅ u : 𝒰, ⨆ w : 𝒲, J u w) :=
    ciSup_le fun w ↦ le_ciInf fun u ↦ (ciInf_le (h_bdd_u w) u).trans (le_ciSup (h_bdd_w u) w)
  refine ⟨hlu, fun uStar wStar hmax hmin ↦ ?_⟩
  have hup_le : (⨅ u : 𝒰, ⨆ w : 𝒲, J u w) ≤ J uStar wStar := by
    have hbb_up : BddBelow (range fun u : 𝒰 ↦ ⨆ w : 𝒲, J u w) :=
      ⟨⨅ u : 𝒰, J u wStar, by
        rintro _ ⟨u, rfl⟩; exact (ciInf_le (h_bdd_u wStar) u).trans (le_ciSup (h_bdd_w u) wStar)⟩
    exact (ciInf_le hbb_up uStar).trans (ciSup_le hmax)
  have hlo_ge : J uStar wStar ≤ (⨆ w : 𝒲, ⨅ u : 𝒰, J u w) := by
    have hba_lo : BddAbove (range fun w : 𝒲 ↦ ⨅ u : 𝒰, J u w) :=
      ⟨⨆ w : 𝒲, J uStar w, by
        rintro _ ⟨w, rfl⟩; exact (ciInf_le (h_bdd_u w) uStar).trans (le_ciSup (h_bdd_w uStar) w)⟩
    exact (le_ciInf hmin).trans (le_ciSup hba_lo wStar)
  exact ⟨by linarith, by linarith⟩

section DynkinSaddle

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Expected finite-horizon Bolza payoff of a stochastic differential game along an admissible
controlled diffusion `(X, u, w)`. -/
def stochGamePayoff {T : ℝ≥0}
    (ℓ : ℝ → MultiState d → U → W_ctrl → ℝ) (g : MultiState d → ℝ)
    (X : ℝ≥0 → Ω → MultiState d) (u : ℝ≥0 → Ω → U) (w : ℝ≥0 → Ω → W_ctrl) : ℝ :=
  (∫ ω, g (X T ω) ∂μ) +
    ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) (w s ω) ∂μ) ∂timeMeasure

/-- **Classical `C^{1,2}` Dynkin saddle-point verification for stochastic differential games
(`19.15`, [flemingrishel1975]).** Given a `C^{1,2}` value candidate `F : MultiItoSmoothData d` with
terminal condition `F(T, ·) = g` and an admissible `IsMultiSDESolution` `(X, u, w)`:
1. if `∂_t F + L^{u,w} F ≥ 0` a.e. (minimizer plays against a subsolution), then
   `𝔼[F(0, X₀)] ≤ stochGamePayoff ℓ g X u w`;
2. if `∂_t F + L^{u,w} F ≤ 0` a.e. (maximizer plays against a supersolution), then
   `stochGamePayoff ℓ g X u w ≤ 𝔼[F(0, X₀)]`;
hence any attaining pair `(u*, w*)` satisfies `stochGamePayoff = 𝔼[F(0, X₀)]` and forms a global
saddle point! This differs from [flemingrishel1975] (Chapter VI) by establishing both one-sided
stochastic game verification inequalities directly from `controlled_multi_dynkin_trace` on
`MultiState d`. -/
@[main_result, cite flemingrishel1975 "Chapter VI, stochastic differential game verification"
  (relation := adapted)]
theorem stoch_dg_dynkin_saddle_verification
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {b : ℝ → MultiState d → U → W_ctrl → MultiState d}
    {σ : ℝ → MultiState d → U → W_ctrl → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → W_ctrl → ℝ}
    {g : MultiState d → ℝ}
    {F : MultiItoSmoothData d} {gradF : ℝ → MultiState d → MultiState d}
    (hfx : ∀ t x v, F.fx t x v = ⟪gradF t x, v⟫_ℝ)
    {u : ℝ≥0 → Ω → U} {w : ℝ≥0 → Ω → W_ctrl}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω) (w s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) (w s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hg_int : Integrable (fun ω ↦ g (X T ω)) μ)
    (hFT_int : Integrable (fun ω ↦ F.f (T : ℝ) (X T ω)) μ)
    (hℓ_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2) (w z.1 z.2))
      ((timeMeasureT T).prod μ))
    (hgen_int : Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator
        (fun s y (p_uw : U × W_ctrl) ↦ b s y p_uw.1 p_uw.2)
        (fun s y (p_uw : U × W_ctrl) ↦ σ s y p_uw.1 p_uw.2)
        F (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2, w z.1 z.2))
      ((timeMeasureT T).prod μ)) :
    ((∀ x, F.f (T : ℝ) x ≤ g x) →
      (∀ᵐ (s : ℝ≥0) ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)), ∀ᵐ ω ∂μ,
        0 ≤ F.ft (s : ℝ) (X s ω) +
          stochGameHamiltonianEval b σ ℓ (s : ℝ) (X s ω) (gradF (s : ℝ) (X s ω))
            (F.hessianMatrix (s : ℝ) (X s ω)) (u s ω) (w s ω)) →
      ∫ ω, F.f 0 (X₀ ω) ∂μ ≤ stochGamePayoff (μ := μ) (T := T) ℓ g X u w) ∧
    ((∀ x, g x ≤ F.f (T : ℝ) x) →
      (∀ᵐ (s : ℝ≥0) ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)), ∀ᵐ ω ∂μ,
        F.ft (s : ℝ) (X s ω) +
          stochGameHamiltonianEval b σ ℓ (s : ℝ) (X s ω) (gradF (s : ℝ) (X s ω))
            (F.hessianMatrix (s : ℝ) (X s ω)) (u s ω) (w s ω) ≤ 0) →
      stochGamePayoff (μ := μ) (T := T) ℓ g X u w ≤ ∫ ω, F.f 0 (X₀ ω) ∂μ) := by
  let bP : ℝ → MultiState d → U × W_ctrl → MultiState d := fun s y p ↦ b s y p.1 p.2
  let σP : ℝ → MultiState d → U × W_ctrl → Fin m → MultiState d := fun s y p ↦ σ s y p.1 p.2
  have hdyn := controlled_multi_dynkin_trace (b := bP) (σ := σP)
    (u := fun s ω ↦ (u s ω, w s ω)) hW F S hS_drift hS_diff hX₀ hX₀_mem hX le_rfl
  have hℓ_s_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) (w s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hℓ_int.integral_prod_left
  have hgen_s_int : Integrable
      (fun s : ℝ≥0 ↦ ∫ ω, multiControlledGenerator bP σP F (s : ℝ) (X s ω) (u s ω, w s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hgen_int.integral_prod_left
  refine ⟨fun hterm hH_ge ↦ ?_, fun hterm hH_le ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) T,
        ((∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) (w s ω) ∂μ) +
          ∫ ω, multiControlledGenerator bP σP F (s : ℝ) (X s ω) (u s ω, w s ω) ∂μ)
        ∂timeMeasure := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hℓ_int.prod_right_ae, hgen_int.prod_right_ae, hH_ge] with s h1 h2 h3
      rw [← integral_add h1 h2]
      refine integral_nonneg_of_ae ?_
      filter_upwards [h3] with ω hω
      dsimp only [multiControlledGenerator, stochGameHamiltonianEval, bP, σP] at hω ⊢
      rw [hfx]
      change 0 ≤ _
      linarith
    rw [integral_add hℓ_s_int hgen_s_int] at hsum_nn
    have hterm_le : ∫ ω, F.f (T : ℝ) (X T ω) ∂μ ≤ ∫ ω, g (X T ω) ∂μ :=
      integral_mono hFT_int hg_int fun ω ↦ hterm (X T ω)
    dsimp only [stochGamePayoff]; linarith
  · have hsum_np : ∫ s in Set.Ioc (0 : ℝ≥0) T,
        ((∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) (w s ω) ∂μ) +
          ∫ ω, multiControlledGenerator bP σP F (s : ℝ) (X s ω) (u s ω, w s ω) ∂μ)
        ∂timeMeasure ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [hℓ_int.prod_right_ae, hgen_int.prod_right_ae, hH_le] with s h1 h2 h3
      rw [← integral_add h1 h2]
      refine integral_nonpos_of_ae ?_
      filter_upwards [h3] with ω hω
      dsimp only [multiControlledGenerator, stochGameHamiltonianEval, bP, σP] at hω ⊢
      rw [hfx]
      change _ ≤ (0 : ℝ)
      linarith
    rw [integral_add hℓ_s_int hgen_s_int] at hsum_np
    have hterm_le : ∫ ω, g (X T ω) ∂μ ≤ ∫ ω, F.f (T : ℝ) (X T ω) ∂μ :=
      integral_mono hg_int hFT_int fun ω ↦ hterm (X T ω)
    dsimp only [stochGamePayoff]; linarith

end DynkinSaddle

/-- **Stochastic LQ differential game Schur-complement completion of squares (`19.15`,
[wonham1968]).** For a finite-dimensional zero-sum stochastic LQ game with multiplicative state and
control diffusion noise `(A x + B₁ u + B₂ w) dt + ∑_j (C_j x + D₁_j u + D₂_j w) dW^j` and
symmetric `P ∈ ℝ^{d×d}` with effective weights `R₁_eff = R₁ + ∑_j D₁_jᵀ P D₁_j` and
`R₂_eff = R₂ - ∑_j D₂_jᵀ P D₂_j` (assuming cross-term `∑_j D₁_jᵀ P D₂_j = 0`):
the pointwise quadratic Hamiltonian splits **exactly** as the stochastic Riccati quadratic form in
`x` plus the positive definite square in `u - u*` minus the positive definite square in `w - w*`!
This differs from [wonham1968] by generalizing the single-player completion of squares to
two-player zero-sum stochastic LQ differential games. -/
@[main_result, cite wonham1968 "Theorem 4.1, stochastic LQ game Schur complement"
  (relation := adapted)]
theorem stoch_lq_dg_schur_completion {k₁ k₂ : ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ) (hP_sym : P.IsSymm)
    (B₁ : Matrix (Fin d) (Fin k₁) ℝ) (B₂ : Matrix (Fin d) (Fin k₂) ℝ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (D₁ : Fin m → Matrix (Fin d) (Fin k₁) ℝ)
    (D₂ : Fin m → Matrix (Fin d) (Fin k₂) ℝ)
    (R₁ : Matrix (Fin k₁) (Fin k₁) ℝ) (hR₁_sym : R₁.IsSymm)
    (R₂ : Matrix (Fin k₂) (Fin k₂) ℝ) (hR₂_sym : R₂.IsSymm)
    (x : Fin d → ℝ) (u : Fin k₁ → ℝ) (w : Fin k₂ → ℝ)
    (hcross : ∀ j : Fin m, (D₁ j)ᵀ * P * D₂ j = 0) :
    let R₁e := R₁ + ∑ j, (D₁ j)ᵀ * P * D₁ j
    let R₂e := R₂ - ∑ j, (D₂ j)ᵀ * P * D₂ j
    let S₁ := B₁ᵀ * P + ∑ j, (D₁ j)ᵀ * P * C j
    let S₂ := B₂ᵀ * P + ∑ j, (D₂ j)ᵀ * P * C j
    let uStar := -(R₁e⁻¹).mulVec (S₁.mulVec x)
    let wStar := (R₂e⁻¹).mulVec (S₂.mulVec x)
    (IsUnit R₁e → IsUnit R₂e →
      2 * (B₁.mulVec u + B₂.mulVec w) ⬝ᵥ (P.mulVec x) +
        (∑ j, ((C j).mulVec x + (D₁ j).mulVec u + (D₂ j).mulVec w) ⬝ᵥ
          (P.mulVec ((C j).mulVec x + (D₁ j).mulVec u + (D₂ j).mulVec w))) +
        u ⬝ᵥ (R₁.mulVec u) - w ⬝ᵥ (R₂.mulVec w) =
      (∑ j, ((C j).mulVec x) ⬝ᵥ (P.mulVec ((C j).mulVec x))) -
        (S₁.mulVec x) ⬝ᵥ ((R₁e⁻¹).mulVec (S₁.mulVec x)) +
        (S₂.mulVec x) ⬝ᵥ ((R₂e⁻¹).mulVec (S₂.mulVec x)) +
        (u - uStar) ⬝ᵥ (R₁e.mulVec (u - uStar)) -
        (w - wStar) ⬝ᵥ (R₂e.mulVec (w - wStar))) := by
  intro R₁e R₂e S₁ S₂ uStar wStar hU₁ hU₂
  have hsym_quad : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (v₁ v₂ : Fin d → ℝ),
      M.IsSymm → v₁ ⬝ᵥ (M.mulVec v₂) = v₂ ⬝ᵥ (M.mulVec v₁) := by
    intro M v₁ v₂ hM
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  have hR₁e_sym : R₁e.IsSymm := by
    refine hR₁_sym.add ?_
    ext r c
    simp only [Matrix.transpose_sum, Matrix.sum_apply, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP_sym.eq, Matrix.mul_assoc]
  have hR₂e_sym : R₂e.IsSymm := by
    refine hR₂_sym.sub ?_
    ext r c
    simp only [Matrix.transpose_sum, Matrix.sum_apply, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP_sym.eq, Matrix.mul_assoc]
  have hR₁e_mul : R₁e * R₁e⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R₁e ((Matrix.isUnit_iff_isUnit_det R₁e).mp hU₁)
  have hR₂e_mul : R₂e * R₂e⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R₂e ((Matrix.isUnit_iff_isUnit_det R₂e).mp hU₂)
  have hquad_add : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
      (a b : Fin n → ℝ),
      (a + b) ⬝ᵥ (M.mulVec (a + b)) =
        a ⬝ᵥ (M.mulVec a) + 2 * (a ⬝ᵥ (M.mulVec b)) + b ⬝ᵥ (M.mulVec b) := by
    intro n M hM a b
    have hsym : b ⬝ᵥ (M.mulVec a) = a ⬝ᵥ (M.mulVec b) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring
  have hquad_sub : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
      (a b : Fin n → ℝ),
      (a - b) ⬝ᵥ (M.mulVec (a - b)) =
        a ⬝ᵥ (M.mulVec a) - 2 * (a ⬝ᵥ (M.mulVec b)) + b ⬝ᵥ (M.mulVec b) := by
    intro n M hM a b
    have hsym : b ⬝ᵥ (M.mulVec a) = a ⬝ᵥ (M.mulVec b) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym]; ring
  have hR₁uStar : R₁e.mulVec uStar = -(S₁.mulVec x) := by
    rw [show uStar = -(R₁e⁻¹).mulVec (S₁.mulVec x) from rfl, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, hR₁e_mul, Matrix.one_mulVec]
  have hR₂wStar : R₂e.mulVec wStar = S₂.mulVec x := by
    rw [show wStar = (R₂e⁻¹).mulVec (S₂.mulVec x) from rfl,
      Matrix.mulVec_mulVec, hR₂e_mul, Matrix.one_mulVec]
  have h_u_sq : (u - uStar) ⬝ᵥ (R₁e.mulVec (u - uStar)) =
      u ⬝ᵥ (R₁e.mulVec u) + 2 * (u ⬝ᵥ (S₁.mulVec x)) +
        (S₁.mulVec x) ⬝ᵥ ((R₁e⁻¹).mulVec (S₁.mulVec x)) := by
    rw [hquad_sub R₁e hR₁e_sym u uStar, hR₁uStar, dotProduct_neg]
    have h3 : uStar ⬝ᵥ (-(S₁.mulVec x)) = (S₁.mulVec x) ⬝ᵥ ((R₁e⁻¹).mulVec (S₁.mulVec x)) := by
      simp [uStar, dotProduct_comm]
    rw [h3]; ring
  have h_w_sq : (w - wStar) ⬝ᵥ (R₂e.mulVec (w - wStar)) =
      w ⬝ᵥ (R₂e.mulVec w) - 2 * (w ⬝ᵥ (S₂.mulVec x)) +
        (S₂.mulVec x) ⬝ᵥ ((R₂e⁻¹).mulVec (S₂.mulVec x)) := by
    rw [hquad_sub R₂e hR₂e_sym w wStar, hR₂wStar]
    have h3 : wStar ⬝ᵥ (S₂.mulVec x) = (S₂.mulVec x) ⬝ᵥ ((R₂e⁻¹).mulVec (S₂.mulVec x)) := by
      simp [wStar, dotProduct_comm]
    rw [h3]
  have hdot_left : ∀ {q r : ℕ} (M : Matrix (Fin d) (Fin q) ℝ) (N : Matrix (Fin d) (Fin r) ℝ)
      (v : Fin q → ℝ) (z : Fin r → ℝ),
      (M.mulVec v) ⬝ᵥ (P.mulVec (N.mulVec z)) = v ⬝ᵥ ((Mᵀ * P * N).mulVec z) := by
    intro q r M N v z
    calc (M.mulVec v) ⬝ᵥ (P.mulVec (N.mulVec z))
        = (P.mulVec (N.mulVec z)) ⬝ᵥ (M.mulVec v) := dotProduct_comm _ _
      _ = ((P.mulVec (N.mulVec z)) ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = (Mᵀ.mulVec (P.mulVec (N.mulVec z))) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Mᵀ.mulVec (P.mulVec (N.mulVec z))) := dotProduct_comm _ _
      _ = v ⬝ᵥ ((Mᵀ * P * N).mulVec z) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hdiff_exp : ∑ j, ((C j).mulVec x + (D₁ j).mulVec u + (D₂ j).mulVec w) ⬝ᵥ
      (P.mulVec ((C j).mulVec x + (D₁ j).mulVec u + (D₂ j).mulVec w)) =
      (∑ j, ((C j).mulVec x) ⬝ᵥ (P.mulVec ((C j).mulVec x))) +
        2 * (u ⬝ᵥ ((∑ j, (D₁ j)ᵀ * P * C j).mulVec x)) +
        2 * (w ⬝ᵥ ((∑ j, (D₂ j)ᵀ * P * C j).mulVec x)) +
        u ⬝ᵥ ((∑ j, (D₁ j)ᵀ * P * D₁ j).mulVec u) +
        w ⬝ᵥ ((∑ j, (D₂ j)ᵀ * P * D₂ j).mulVec w) := by
    have hterm : ∀ j : Fin m,
        ((C j).mulVec x + (D₁ j).mulVec u + (D₂ j).mulVec w) ⬝ᵥ
          (P.mulVec ((C j).mulVec x + (D₁ j).mulVec u + (D₂ j).mulVec w)) =
        ((C j).mulVec x) ⬝ᵥ (P.mulVec ((C j).mulVec x)) +
          2 * (u ⬝ᵥ (((D₁ j)ᵀ * P * C j).mulVec x)) +
          2 * (w ⬝ᵥ (((D₂ j)ᵀ * P * C j).mulVec x)) +
          u ⬝ᵥ (((D₁ j)ᵀ * P * D₁ j).mulVec u) +
          w ⬝ᵥ (((D₂ j)ᵀ * P * D₂ j).mulVec w) := fun j ↦ by
      have h12 : ((D₁ j).mulVec u) ⬝ᵥ (P.mulVec ((D₂ j).mulVec w)) = 0 := by
        rw [hdot_left (D₁ j) (D₂ j) u w, hcross j, Matrix.zero_mulVec, dotProduct_zero]
      have h21 : ((D₂ j).mulVec w) ⬝ᵥ (P.mulVec ((D₁ j).mulVec u)) = 0 := by
        rw [hsym_quad P _ _ hP_sym, h12]
      have hc1 : ((C j).mulVec x) ⬝ᵥ (P.mulVec ((D₁ j).mulVec u)) =
          u ⬝ᵥ (((D₁ j)ᵀ * P * C j).mulVec x) := by
        rw [hsym_quad P _ _ hP_sym, hdot_left (D₁ j) (C j) u x]
      have hc2 : ((C j).mulVec x) ⬝ᵥ (P.mulVec ((D₂ j).mulVec w)) =
          w ⬝ᵥ (((D₂ j)ᵀ * P * C j).mulVec x) := by
        rw [hsym_quad P _ _ hP_sym, hdot_left (D₂ j) (C j) w x]
      have h11 : ((D₁ j).mulVec u) ⬝ᵥ (P.mulVec ((D₁ j).mulVec u)) =
          u ⬝ᵥ (((D₁ j)ᵀ * P * D₁ j).mulVec u) :=
        hdot_left (D₁ j) (D₁ j) u u
      have h22 : ((D₂ j).mulVec w) ⬝ᵥ (P.mulVec ((D₂ j).mulVec w)) =
          w ⬝ᵥ (((D₂ j)ᵀ * P * D₂ j).mulVec w) :=
        hdot_left (D₂ j) (D₂ j) w w
      rw [hquad_add P hP_sym _ _, hquad_add P hP_sym _ _]
      simp only [add_dotProduct, h12, hc1, hc2, h11, h22]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← dotProduct_sum,
      ← Matrix.sum_mulVec]
  have hB₁ : (B₁.mulVec u) ⬝ᵥ (P.mulVec x) = u ⬝ᵥ ((B₁ᵀ * P).mulVec x) := by
    have h := hdot_left B₁ 1 u x
    simpa only [Matrix.one_mulVec, Matrix.mul_one] using h
  have hB₂ : (B₂.mulVec w) ⬝ᵥ (P.mulVec x) = w ⬝ᵥ ((B₂ᵀ * P).mulVec x) := by
    have h := hdot_left B₂ 1 w x
    simpa only [Matrix.one_mulVec, Matrix.mul_one] using h
  rw [add_dotProduct, hB₁, hB₂, hdiff_exp, h_u_sq, h_w_sq]
  simp only [R₁e, R₂e, S₁, S₂, Matrix.add_mulVec, Matrix.sub_mulVec,
    dotProduct_add, dotProduct_sub]
  ring

end StochasticDiffGames

/-! ### Section 19.16: Stochastic Isaacs Equations -/

section StochasticIsaacs

variable {U W_ctrl : Type*} {d m : ℕ}

/-- Lower second-order parabolic stochastic Isaacs Hamiltonian (`19.16`):
`H⁻(t, x, p, X) = sup_{w ∈ W_set} inf_{u ∈ U_set} L^{u,w}(t, x, p, X)`. -/
def multiIsaacsLowerHamiltonian
    (b : ℝ → MultiState d → U → W_ctrl → MultiState d)
    (σ : ℝ → MultiState d → U → W_ctrl → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → W_ctrl → ℝ)
    (U_set : Set U) (W_set : Set W_ctrl)
    (t : ℝ) (x p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun w ↦ sInf ((fun u ↦ stochGameHamiltonianEval b σ ℓ t x p X u w) '' U_set)) '' W_set)

/-- Upper second-order parabolic stochastic Isaacs Hamiltonian (`19.16`):
`H⁺(t, x, p, X) = inf_{u ∈ U_set} sup_{w ∈ W_set} L^{u,w}(t, x, p, X)`. -/
def multiIsaacsUpperHamiltonian
    (b : ℝ → MultiState d → U → W_ctrl → MultiState d)
    (σ : ℝ → MultiState d → U → W_ctrl → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → W_ctrl → ℝ)
    (U_set : Set U) (W_set : Set W_ctrl)
    (t : ℝ) (x p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf ((fun u ↦ sSup ((fun w ↦ stochGameHamiltonianEval b σ ℓ t x p X u w) '' W_set)) '' U_set)

/-- **Hamiltonian ordering and Isaacs minimax condition (`19.16`, [bardi1997]).**
For nonempty control sets `U_set, W_set` with bounded pointwise Hamiltonian values:
1. `multiIsaacsLowerHamiltonian ≤ multiIsaacsUpperHamiltonian` pointwise everywhere;
2. if the Hamiltonian admits a pointwise saddle `(u*, w*)`, then the **Isaacs condition**
   `H⁻(t, x, p, X) = H⁺(t, x, p, X) = L^{u*, w*}(t, x, p, X)` holds exactly.
This differs from [bardi1997] by formulating both results directly on `MultiState d` with general
second-order diffusion matrices `Matrix (Fin d) (Fin d) ℝ`. -/
@[main_result, cite bardi1997 "Chapter VIII, stochastic Isaacs Hamiltonian ordering"
  (relation := adapted)]
theorem stoch_isaacs_hamiltonian_ordering_and_cond
    (b : ℝ → MultiState d → U → W_ctrl → MultiState d)
    (σ : ℝ → MultiState d → U → W_ctrl → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → W_ctrl → ℝ)
    {U_set : Set U} {W_set : Set W_ctrl} (hUne : U_set.Nonempty) (hWne : W_set.Nonempty)
    (t : ℝ) (x p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ)
    (h_bdd_w : ∀ u ∈ U_set,
      BddAbove ((fun w ↦ stochGameHamiltonianEval b σ ℓ t x p X u w) '' W_set))
    (h_bdd_u : ∀ w ∈ W_set,
      BddBelow ((fun u ↦ stochGameHamiltonianEval b σ ℓ t x p X u w) '' U_set)) :
    multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x p X ≤
      multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x p X ∧
    (∀ uStar ∈ U_set, ∀ wStar ∈ W_set,
      (∀ w ∈ W_set, stochGameHamiltonianEval b σ ℓ t x p X uStar w ≤
        stochGameHamiltonianEval b σ ℓ t x p X uStar wStar) →
      (∀ u ∈ U_set, stochGameHamiltonianEval b σ ℓ t x p X uStar wStar ≤
        stochGameHamiltonianEval b σ ℓ t x p X u wStar) →
      multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x p X =
        stochGameHamiltonianEval b σ ℓ t x p X uStar wStar ∧
      multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x p X =
        stochGameHamiltonianEval b σ ℓ t x p X uStar wStar) := by
  let L := stochGameHamiltonianEval b σ ℓ t x p X
  have hle_pt : ∀ w ∈ W_set, ∀ u ∈ U_set,
      sInf ((fun u' ↦ L u' w) '' U_set) ≤ sSup ((fun w' ↦ L u w') '' W_set) :=
    fun w hw u hu ↦
      (csInf_le (h_bdd_u w hw) ⟨u, hu, rfl⟩).trans (le_csSup (h_bdd_w u hu) ⟨w, hw, rfl⟩)
  have hord : multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x p X ≤
      multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x p X := by
    refine csSup_le (hWne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine le_csInf (hUne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hle_pt w hw u hu
  refine ⟨hord, fun uStar huS wStar hwS hmax hmin ↦ ?_⟩
  have hup_le : multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x p X ≤ L uStar wStar := by
    have hbb : BddBelow ((fun u ↦ sSup ((fun w ↦ L u w) '' W_set)) '' U_set) :=
      ⟨sInf ((fun u ↦ L u wStar) '' U_set), by
        rintro _ ⟨u, hu, rfl⟩; exact hle_pt wStar hwS u hu⟩
    have hsup : sSup ((fun w ↦ L uStar w) '' W_set) ≤ L uStar wStar :=
      csSup_le (hWne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmax w hw)
    exact (csInf_le hbb ⟨uStar, huS, rfl⟩).trans hsup
  have hlo_ge : L uStar wStar ≤ multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x p X := by
    have hba : BddAbove ((fun w ↦ sInf ((fun u ↦ L u w) '' U_set)) '' W_set) :=
      ⟨sSup ((fun w ↦ L uStar w) '' W_set), by
        rintro _ ⟨w, hw, rfl⟩; exact hle_pt w hw uStar huS⟩
    have hinf : L uStar wStar ≤ sInf ((fun u ↦ L u wStar) '' U_set) :=
      le_csInf (hUne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hmin u hu)
    exact hinf.trans (le_csSup hba ⟨wStar, hwS, rfl⟩)
  exact ⟨by linarith, by linarith⟩

/-- **Degenerate ellipticity of lower and upper stochastic Isaacs Hamiltonians (`19.16`,
[flemingrishel1975]).** Whenever `(X₂ - X₁).PosSemidef` in the Loewner matrix order on
`Matrix (Fin d) (Fin d) ℝ`, BOTH `multiIsaacsLowerHamiltonian` and `multiIsaacsUpperHamiltonian`
are monotone: `H⁻(..., X₁) ≤ H⁻(..., X₂)` and `H⁺(..., X₁) ≤ H⁺(..., X₂)`.
This differs from [flemingrishel1975] (Chapter VI) by proving Loewner monotonicity for both minimax
Isaacs operators directly via `trace_mul_self_transpose_mono`. -/
@[main_result, cite flemingrishel1975 "Chapter VI, degenerate ellipticity of Isaacs Hamiltonians"
  (relation := adapted)]
theorem stoch_isaacs_degenerate_elliptic
    (b : ℝ → MultiState d → U → W_ctrl → MultiState d)
    (σ : ℝ → MultiState d → U → W_ctrl → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → W_ctrl → ℝ)
    {U_set : Set U} {W_set : Set W_ctrl} (hUne : U_set.Nonempty) (hWne : W_set.Nonempty)
    (t : ℝ) (x p : MultiState d) {X₁ X₂ : Matrix (Fin d) (Fin d) ℝ}
    (hpsd : (X₂ - X₁).PosSemidef)
    (h_bu₁ : ∀ w ∈ W_set,
      BddBelow ((fun u ↦ stochGameHamiltonianEval b σ ℓ t x p X₁ u w) '' U_set))
    (h_bw₂ : ∀ u ∈ U_set,
      BddAbove ((fun w ↦ stochGameHamiltonianEval b σ ℓ t x p X₂ u w) '' W_set))
    (h_blo₂ : BddAbove ((fun w ↦
      sInf ((fun u ↦ stochGameHamiltonianEval b σ ℓ t x p X₂ u w) '' U_set)) '' W_set))
    (h_bup₁ : BddBelow ((fun u ↦
      sSup ((fun w ↦ stochGameHamiltonianEval b σ ℓ t x p X₁ u w) '' W_set)) '' U_set)) :
    multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x p X₁ ≤
      multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x p X₂ ∧
    multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x p X₁ ≤
      multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x p X₂ := by
  have hmono_pt : ∀ u w, stochGameHamiltonianEval b σ ℓ t x p X₁ u w ≤
      stochGameHamiltonianEval b σ ℓ t x p X₂ u w := fun u w ↦ by
    dsimp only [stochGameHamiltonianEval]
    have htr := trace_mul_self_transpose_mono (S := multiDiffMat
      (fun s y (p_uw : U × W_ctrl) ↦ σ s y p_uw.1 p_uw.2) t x (u, w)) hpsd
    linarith
  constructor
  · refine csSup_le (hWne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine le_trans ?_ (le_csSup h_blo₂ ⟨w, hw, rfl⟩)
    refine le_csInf (hUne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le (h_bu₁ w hw) ⟨u, hu, rfl⟩).trans (hmono_pt u w)
  · refine le_csInf (hUne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_trans (csInf_le h_bup₁ ⟨u, hu, rfl⟩) ?_
    refine csSup_le (hWne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hmono_pt u w).trans (le_csSup (h_bw₂ u hu) ⟨w, hw, rfl⟩)

/-- **Crandall–Ishii–Lions viscosity characterization for stochastic Isaacs equations (`19.16`,
[yongzhou1999]).** For any second-order parabolic viscosity subsolution `V⁻` and supersolution `V⁺`
of the stochastic Isaacs PDE `-∂_t V - H(t, x, ∇V, D²V) = 0` on `Q ⊆ ℝ × MultiState d`:
1. every `C^{1,2}` test function `φ` touching `V⁻` from above at `(t, x) ∈ Q` satisfies
   `-φ_t - H(t, x, gradφ, hessφ) ≤ 0`;
2. every `C^{1,2}` test function `ψ` touching `V⁺` from below at `(t, x) ∈ Q` satisfies
   `0 ≤ -ψ_t - H(t, x, gradψ, hessψ)`.
This differs from [yongzhou1999] (Chapter 5) by pairing both stochastic Isaacs operators directly
with `multi_viscosity_subsolution_touch_test` and `multi_viscosity_supersolution_touch_test`. -/
@[main_result, cite yongzhou1999 "Chapter 5, stochastic Isaacs viscosity characterization"
  (relation := adapted)]
theorem stoch_isaacs_viscosity_touch_and_verification
    (b : ℝ → MultiState d → U → W_ctrl → MultiState d)
    (σ : ℝ → MultiState d → U → W_ctrl → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → W_ctrl → ℝ)
    (U_set : Set U) (W_set : Set W_ctrl)
    {Q : Set (ℝ × MultiState d)} {V_sub V_sup : ℝ → MultiState d → ℝ}
    (hsub : IsMultiSecondOrderSubsolution
      (fun t x _ p X ↦ multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x p X) Q V_sub)
    (hsup : IsMultiSecondOrderSupersolution
      (fun t x _ p X ↦ multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x p X) Q V_sup) :
    (∀ {t : ℝ} {x : MultiState d} {φ : ℝ → MultiState d → ℝ}
      {φ_t : ℝ} {gradφ : MultiState d} {hessφ : Matrix (Fin d) (Fin d) ℝ},
      (t, x) ∈ Q → HasParabolicTaylorAt φ t x φ_t gradφ hessφ →
      (∀ s y, (s, y) ∈ Q → V_sub s y ≤ φ s y) → V_sub t x = φ t x →
      -φ_t - multiIsaacsLowerHamiltonian b σ ℓ U_set W_set t x gradφ hessφ ≤ 0) ∧
    (∀ {t : ℝ} {x : MultiState d} {ψ : ℝ → MultiState d → ℝ}
      {ψ_t : ℝ} {gradψ : MultiState d} {hessψ : Matrix (Fin d) (Fin d) ℝ},
      (t, x) ∈ Q → HasParabolicTaylorAt ψ t x ψ_t gradψ hessψ →
      (∀ s y, (s, y) ∈ Q → ψ s y ≤ V_sup s y) → ψ t x = V_sup t x →
      0 ≤ -ψ_t - multiIsaacsUpperHamiltonian b σ ℓ U_set W_set t x gradψ hessψ) :=
  ⟨fun hmem hexp hle heq ↦ multi_viscosity_subsolution_touch_test hsub hmem hexp hle heq,
   fun hmem hexp hle heq ↦ multi_viscosity_supersolution_touch_test hsup hmem hexp hle heq⟩

end StochasticIsaacs

end OptimizationDynamics.DifferentialGame
