/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosity
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGenerator

/-! # Multidimensional Smooth and Viscosity Stochastic Verification (`16.13`)

Connects the multidimensional controlled diffusion Dynkin formula (`MultidimGenerator.lean`),
the multidimensional stochastic HJB Hamiltonian (`MultidimHJB.lean`), and the Crandall–Ishii–Lions
second-order parabolic semijet framework (`MultidimViscosity.lean`) to prove smooth and
viscosity stochastic verification theorems on `MultiState d` (`[yongzhou1999]`, Chapter 5;
`[flemingrishel1975]`, Chapter VI; `[zhou1997]`):

* `multi_smooth_touch_above_mem_superjet` and `multi_smooth_touch_below_mem_subjet`:
  if a `C^{1,2}` test function `φ : MultiItoSmoothData d` touches `V` from above (resp. below) at
  `(t, x) ∈ Q`, then `(∂_t φ, ∇φ, D²φ)` belongs to `𝒫^{2,+}_Q V(t, x)` (resp. `𝒫^{2,-}_Q V(t, x)`).
* `multi_hjb_verification_supersolution`: classical `C^{1,2}` supersolution upper bound
  `𝔼[g(X_T)] + ∫₀ᵀ 𝔼[ℓ(s, X_s, u_s)] ds ≤ 𝔼[F(0, X₀)]` along any admissible `IsMultiSDESolution`
  satisfying the pointwise HJB inequality `∂_t F + ℓ + L^u F ≤ 0` a.e.
* `multi_viscosity_approx_subsolution_lower_bound`: **nonsmooth viscosity verification lower
  bound** — if `V` is approximated in `L¹` initial expectation by a sequence of `C^{1,2}`
  `ε_k`-approximate HJB subsolutions (`0 ≤ ∂_t φ_k + ℓ + L^u φ_k + ε_k`, `ε_k → 0⁺`,
  `φ_k(T, ·) ≤ g`), then `𝔼[V(0, X₀)] ≤ J(u)` for every admissible `IsMultiSDESolution` `(X, u)`.
* `multi_viscosity_verification_optimality`: combines
  `multi_viscosity_approx_subsolution_lower_bound` and `multi_hjb_verification_supersolution` for
  `IsMultiSDESolution` trajectories with an attaining control `u*` satisfying the HJB equality along
  its state process to establish global optimality of `u*` and exact value identification
  `V(0, x₀) = sInf_u J(u)`.
* `multi_viscosity_subsolution_touch_test` and `multi_viscosity_supersolution_touch_test`:
  pointwise Hamiltonian inequalities for any `C^{1,2}` test function touching a second-order
  viscosity subsolution or supersolution from above or below at `(t, x) ∈ Q`.
* `multi_dpp_is_viscosity_subsolution_const_ctrl`: direct derivation of the Crandall–Ishii–Lions
  viscosity subsolution inequality for a continuous value function from the backward stochastic
  dynamic programming principle and `controlled_multi_dynkin_trace` along constant controls.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section SmoothTouchAndSemijets

variable {d : ℕ}

/-- A `C^{1,2}` test function `φ` admits a second-order parabolic Taylor expansion around
`(t, x)` with time derivative `φ_t`, Riesz gradient `gradφ`, and symmetric Hessian `hessφ`. -/
def HasParabolicTaylorAt (φ : ℝ → MultiState d → ℝ) (t : ℝ) (x : MultiState d)
    (φ_t : ℝ) (gradφ : MultiState d) (hessφ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  hessφ.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ (s : ℝ) (y : MultiState d),
    dist (s, y) (t, x) < δ →
      |φ s y - (φ t x + φ_t * (s - t) + ⟪gradφ, y - x⟫_ℝ +
        (1 / 2 : ℝ) * matQuad hessφ (y - x))| ≤ ε * (|s - t| + ‖y - x‖ ^ 2)

/-- **16.13 Smooth test touching from above lies in the parabolic superjet.**
If `φ` has a second-order parabolic Taylor expansion `(φ_t, gradφ, hessφ)` at `(t, x)` and
touches `V` from above on `Q` (`V ≤ φ` on `Q`, `V t x = φ t x`), then
`(φ_t, gradφ, hessφ) ∈ 𝒫^{2,+}_Q V(t, x)`. -/
lemma multi_smooth_touch_above_mem_superjet {Q : Set (ℝ × MultiState d)}
    {V φ : ℝ → MultiState d → ℝ} {t : ℝ} {x : MultiState d}
    {φ_t : ℝ} {gradφ : MultiState d} {hessφ : Matrix (Fin d) (Fin d) ℝ}
    (hexp : HasParabolicTaylorAt φ t x φ_t gradφ hessφ)
    (htouch_le : ∀ s y, (s, y) ∈ Q → V s y ≤ φ s y)
    (htouch_eq : V t x = φ t x) :
    IsMultiParabolicSuperjet Q V t x φ_t gradφ hessφ := by
  refine ⟨hexp.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbd⟩ := hexp.2 ε hε
  refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
  have h1 := (abs_le.mp (hbd s y hd)).2
  have h2 := htouch_le s y hq
  rw [htouch_eq]
  linarith

/-- **16.13 Smooth test touching from below lies in the parabolic subjet.**
If `φ` has a second-order parabolic Taylor expansion `(φ_t, gradφ, hessφ)` at `(t, x)` and
touches `V` from below on `Q` (`φ ≤ V` on `Q`, `φ t x = V t x`), then
`(φ_t, gradφ, hessφ) ∈ 𝒫^{2,-}_Q V(t, x)`. -/
lemma multi_smooth_touch_below_mem_subjet {Q : Set (ℝ × MultiState d)}
    {V φ : ℝ → MultiState d → ℝ} {t : ℝ} {x : MultiState d}
    {φ_t : ℝ} {gradφ : MultiState d} {hessφ : Matrix (Fin d) (Fin d) ℝ}
    (hexp : HasParabolicTaylorAt φ t x φ_t gradφ hessφ)
    (htouch_le : ∀ s y, (s, y) ∈ Q → φ s y ≤ V s y)
    (htouch_eq : φ t x = V t x) :
    IsMultiParabolicSubjet Q V t x φ_t gradφ hessφ := by
  refine ⟨hexp.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbd⟩ := hexp.2 ε hε
  refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
  have h1 := (abs_le.mp (hbd s y hd)).1
  have h2 := htouch_le s y hq
  rw [← htouch_eq]
  linarith

/-- **16.13 Viscosity subsolution inequality for a smooth test touching from above.** -/
lemma multi_viscosity_subsolution_touch_test
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q : Set (ℝ × MultiState d)} {V φ : ℝ → MultiState d → ℝ}
    (hsub : IsMultiSecondOrderSubsolution F Q V)
    {t : ℝ} {x : MultiState d} (hmem : (t, x) ∈ Q)
    {φ_t : ℝ} {gradφ : MultiState d} {hessφ : Matrix (Fin d) (Fin d) ℝ}
    (hexp : HasParabolicTaylorAt φ t x φ_t gradφ hessφ)
    (htouch_le : ∀ s y, (s, y) ∈ Q → V s y ≤ φ s y)
    (htouch_eq : V t x = φ t x) :
    -φ_t - F t x (V t x) gradφ hessφ ≤ 0 :=
  hsub t x φ_t gradφ hessφ hmem
    (multi_smooth_touch_above_mem_superjet hexp htouch_le htouch_eq)

/-- **16.13 Viscosity supersolution inequality for a smooth test touching from below.** -/
lemma multi_viscosity_supersolution_touch_test
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q : Set (ℝ × MultiState d)} {V φ : ℝ → MultiState d → ℝ}
    (hsup : IsMultiSecondOrderSupersolution F Q V)
    {t : ℝ} {x : MultiState d} (hmem : (t, x) ∈ Q)
    {φ_t : ℝ} {gradφ : MultiState d} {hessφ : Matrix (Fin d) (Fin d) ℝ}
    (hexp : HasParabolicTaylorAt φ t x φ_t gradφ hessφ)
    (htouch_le : ∀ s y, (s, y) ∈ Q → φ s y ≤ V s y)
    (htouch_eq : φ t x = V t x) :
    0 ≤ -φ_t - F t x (V t x) gradφ hessφ :=
  hsup t x φ_t gradφ hessφ hmem
    (multi_smooth_touch_below_mem_subjet hexp htouch_le htouch_eq)

end SmoothTouchAndSemijets

section StochasticVerification

variable {U : Type*} {d m : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- **16.13 Classical `C^{1,2}` supersolution upper bound** for multidimensional controlled
diffusions. If `F : MultiItoSmoothData d` satisfies `g x ≤ F.f T x` and an admissible controlled
SDE solution `(X, u)` satisfies `∂_t F + ℓ + L^u F ≤ 0` a.e. on `(0, T] × Ω`, then
`𝔼[g(X_T)] + ∫₀ᵀ 𝔼[ℓ(s, X_s, u_s)] ds ≤ 𝔼[F(0, X₀)]`.
This differs from [yongzhou1999] (Chapter 4) by establishing the global supersolution upper bound
directly from `controlled_multi_dynkin_trace` on `MultiState d`. -/
@[main_result, cite yongzhou1999 "Chapter 4, HJB supersolution upper bound" (relation := adapted)]
theorem multi_hjb_verification_supersolution
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {g : MultiState d → ℝ}
    {F : MultiItoSmoothData d} {gradF : ℝ → MultiState d → MultiState d}
    (hfx : ∀ t x v, F.fx t x v = ⟪gradF t x, v⟫_ℝ)
    (hterm : ∀ x : MultiState d, g x ≤ F.f (T : ℝ) x)
    {u : ℝ≥0 → Ω → U}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hH_le : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)), ∀ᵐ ω ∂μ,
      F.ft (s : ℝ) (X s ω) + ℓ (s : ℝ) (X s ω) (u s ω) +
        ⟪gradF (s : ℝ) (X s ω), b (s : ℝ) (X s ω) (u s ω)⟫_ℝ +
          (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix (s : ℝ) (X s ω) *
            (multiDiffMat σ (s : ℝ) (X s ω) (u s ω) *
              (multiDiffMat σ (s : ℝ) (X s ω) (u s ω))ᵀ)) ≤ 0)
    (hg_int : Integrable (fun ω ↦ g (X T ω)) μ)
    (hFT_int : Integrable (fun ω ↦ F.f (T : ℝ) (X T ω)) μ)
    (hℓ_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ))
    (hgen_int : Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator b σ F (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ)) :
    (∫ ω, g (X T ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure ≤
      ∫ ω, F.f 0 (X₀ ω) ∂μ := by
  have hdyn := controlled_multi_dynkin_trace hW F S hS_drift hS_diff hX₀ hX₀_mem hX le_rfl
  have hℓ_s_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hℓ_int.integral_prod_left
  have hgen_s_int : Integrable
      (fun s : ℝ≥0 ↦ ∫ ω, multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hgen_int.integral_prod_left
  have hsum_np : ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ +
        ∫ ω, multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂μ)
      ∂timeMeasure ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hℓ_int.prod_right_ae, hgen_int.prod_right_ae, hH_le] with s h1 h2 h3
    rw [← integral_add h1 h2]
    refine integral_nonpos_of_ae ?_
    filter_upwards [h3] with ω hω
    dsimp only [multiControlledGenerator]
    rw [hfx]
    change _ ≤ (0 : ℝ)
    linarith
  rw [integral_add hℓ_s_int hgen_s_int] at hsum_np
  have hterm_le : ∫ ω, g (X T ω) ∂μ ≤ ∫ ω, F.f (T : ℝ) (X T ω) ∂μ :=
    integral_mono hg_int hFT_int fun ω ↦ hterm (X T ω)
  linarith

/-- **16.13 Nonsmooth viscosity verification lower bound via approximate `C^{1,2}` subsolutions.**
For a possibly nonsmooth value function candidate `V : ℝ → MultiState d → ℝ`, suppose there exists
a sequence of `C^{1,2}` approximate HJB subsolutions `(F_k, gradF_k)` with vanishing defects
`ε_k → 0⁺` such that:
1. `𝔼[F_k(0, X₀)] → 𝔼[V(0, X₀)]`,
2. `F_k(T, x) ≤ g(x) + ε_k` for all `x ∈ MultiState d`,
3. `0 ≤ ∂_t F_k(t, x) + ℓ(t, x, a) + ⟪gradF_k(t, x), b(t, x, a)⟫ + ½ Tr(D²F_k (σ σᵀ)) + ε_k`
   for all `(t, x, a) ∈ [0, T] × ℝ^d × U_set`.
Then for every admissible controlled `IsMultiSDESolution` `(X, u)`,
`𝔼[V(0, X₀)] ≤ 𝔼[g(X_T)] + ∫₀ᵀ 𝔼[ℓ(s, X_s, u_s)] ds`.
This differs from [zhou1997] (Theorem 3.1) by replacing the single-path superjet Dynkin
inequality with a vanishing-defect `C^{1,2}` subsolution approximation along arbitrary
`d`-dimensional `IsMultiSDESolution` trajectories. -/
@[main_result, cite zhou1997 "Theorem 3.1, Stochastic viscosity verification"
  (relation := adapted)]
theorem multi_viscosity_approx_subsolution_lower_bound
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {g : MultiState d → ℝ} {U_set : Set U}
    (V : ℝ → MultiState d → ℝ)
    (F : ℕ → MultiItoSmoothData d) (gradF : ℕ → ℝ → MultiState d → MultiState d)
    (ε : ℕ → ℝ) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hfx : ∀ k t x v, (F k).fx t x v = ⟪gradF k t x, v⟫_ℝ)
    (hH_le : ∀ k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : MultiState d, ∀ a ∈ U_set,
      0 ≤ (F k).ft t x + ℓ t x a + ⟪gradF k t x, b t x a⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace ((F k).hessianMatrix t x *
          (multiDiffMat σ t x a * (multiDiffMat σ t x a)ᵀ)) + ε k)
    (hterm : ∀ k, ∀ x : MultiState d, (F k).f (T : ℝ) x ≤ g x + ε k)
    {u : ℝ≥0 → Ω → U} (hu_in : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ ω, u s ω ∈ U_set)
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hV0_lim : Tendsto (fun k ↦ ∫ ω, (F k).f 0 (X₀ ω) ∂μ) atTop (𝓝 (∫ ω, V 0 (X₀ ω) ∂μ)))
    (hFT_int : ∀ k, Integrable (fun ω ↦ (F k).f (T : ℝ) (X T ω)) μ)
    (hg_int : Integrable (fun ω ↦ g (X T ω)) μ)
    (hℓ_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ))
    (hgen_int : ∀ k, Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator b σ (F k) (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ)) :
    (∫ ω, V 0 (X₀ ω) ∂μ) ≤ (∫ ω, g (X T ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure := by
  have hk_le : ∀ k : ℕ, (∫ ω, (F k).f 0 (X₀ ω) ∂μ) ≤
      (∫ ω, g (X T ω) ∂μ) +
        (∫ s in Set.Ioc (0 : ℝ≥0) T,
          (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure) +
        (1 + (T : ℝ)) * ε k := fun k ↦ by
    have hdyn := controlled_multi_dynkin_trace hW (F k) S hS_drift hS_diff hX₀ hX₀_mem hX le_rfl
    have hℓ_s_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ)
        (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hℓ_int.integral_prod_left
    have hgen_s_int : Integrable
        (fun s : ℝ≥0 ↦ ∫ ω, multiControlledGenerator b σ (F k) (s : ℝ) (X s ω) (u s ω) ∂μ)
        (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := (hgen_int k).integral_prod_left
    have hfin : timeMeasure (Set.Ioc (0 : ℝ≥0) T) ≠ ⊤ := by
      rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top
    have hsum_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) T,
        ((∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ +
          ∫ ω, multiControlledGenerator b σ (F k) (s : ℝ) (X s ω) (u s ω) ∂μ) + ε k)
        ∂timeMeasure := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hℓ_int.prod_right_ae, (hgen_int k).prod_right_ae,
        ae_restrict_mem measurableSet_Ioc] with s h1 h2 hs
      have hconst : ∫ _ω : Ω, ε k ∂μ = ε k := by
        rw [integral_const, probReal_univ, one_smul]
      have h12 : Integrable (fun ω ↦ ℓ (s : ℝ) (X s ω) (u s ω) +
          multiControlledGenerator b σ (F k) (s : ℝ) (X s ω) (u s ω)) μ := h1.add h2
      rw [← hconst, ← integral_add h1 h2, ← integral_add h12 (integrable_const (ε k))]
      refine integral_nonneg fun ω ↦ ?_
      have h := hH_le k (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (X s ω) (u s ω)
        (hu_in s hs ω)
      dsimp only [multiControlledGenerator]
      rw [hfx k]
      change 0 ≤ _
      linarith
    have hi_12 : Integrable (fun s : ℝ≥0 ↦
        (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) +
          ∫ ω, multiControlledGenerator b σ (F k) (s : ℝ) (X s ω) (u s ω) ∂μ)
        (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hℓ_s_int.add hgen_s_int
    rw [integral_add hi_12 (integrableOn_const (hs := hfin)),
      integral_add hℓ_s_int hgen_s_int, setIntegral_const, smul_eq_mul, Measure.real,
      timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal T.coe_nonneg] at hsum_nn
    have hterm_le : ∫ ω, (F k).f (T : ℝ) (X T ω) ∂μ ≤ (∫ ω, g (X T ω) ∂μ) + ε k := by
      have h1 := integral_mono (hFT_int k) (hg_int.add (integrable_const (ε k)))
        fun ω ↦ hterm k (X T ω)
      have h2 : ∫ ω, (g (X T ω) + ε k) ∂μ = (∫ ω, g (X T ω) ∂μ) + ε k := by
        rw [integral_add hg_int (integrable_const (ε k)), integral_const, probReal_univ, one_smul]
      exact h1.trans_eq h2
    linarith
  have hrhs_lim : Tendsto (fun k ↦
      (∫ ω, g (X T ω) ∂μ) +
        (∫ s in Set.Ioc (0 : ℝ≥0) T,
          (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure) +
        (1 + (T : ℝ)) * ε k) atTop
      (𝓝 ((∫ ω, g (X T ω) ∂μ) +
        ∫ s in Set.Ioc (0 : ℝ≥0) T,
          (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure)) := by
    have h1 := hε_lim.const_mul (1 + (T : ℝ))
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add h1
  exact le_of_tendsto_of_tendsto hV0_lim hrhs_lim (Eventually.of_forall hk_le)

/-- **16.13 Viscosity verification optimality theorem for controlled diffusions.**
Suppose `V : ℝ → MultiState d → ℝ` admits a vanishing-defect sequence of `C^{1,2}` approximate
HJB subsolutions `(F_k, gradF_k)` with `F_k(0, x₀) → V(0, x₀)` (yielding the viscosity lower bound
against every admissible `IsMultiSDESolution` trajectory), and suppose a candidate admissible
control `u*` with state `X*` starting at `x₀` satisfies the matching supersolution condition with
a `C^{1,2}` function `G` having `G(0, x₀) = V(0, x₀)`, `g ≤ G(T, ·)`, and `∂_t G + ℓ + L^{u*} G ≤ 0`
a.e. along `X*`. Then `u*` achieves the global minimum cost over all admissible controlled
diffusions starting at `x₀`, and `V(0, x₀) = J(u*)`.
This differs from [flemingrishel1975] (Chapter VI) by pairing nonsmooth approximate-subsolution
verification with a classical supersolution witness on `MultiState d` `IsMultiSDESolution` paths. -/
@[main_result, cite flemingrishel1975 "Chapter VI, Verification optimality criterion"
  (relation := adapted)]
theorem multi_viscosity_verification_optimality
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {g : MultiState d → ℝ} {U_set : Set U}
    (V : ℝ → MultiState d → ℝ) {x₀ : MultiState d}
    (F : ℕ → MultiItoSmoothData d) (gradF : ℕ → ℝ → MultiState d → MultiState d)
    (ε : ℕ → ℝ) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hfxF : ∀ k t x v, (F k).fx t x v = ⟪gradF k t x, v⟫_ℝ)
    (hH_sub : ∀ k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : MultiState d, ∀ a ∈ U_set,
      0 ≤ (F k).ft t x + ℓ t x a + ⟪gradF k t x, b t x a⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace ((F k).hessianMatrix t x *
          (multiDiffMat σ t x a * (multiDiffMat σ t x a)ᵀ)) + ε k)
    (htermF : ∀ k, ∀ x : MultiState d, (F k).f (T : ℝ) x ≤ g x + ε k)
    (hV0_lim : Tendsto (fun k ↦ (F k).f 0 x₀) atTop (𝓝 (V 0 x₀)))
    (G : MultiItoSmoothData d) (gradG : ℝ → MultiState d → MultiState d)
    (hfxG : ∀ t x v, G.fx t x v = ⟪gradG t x, v⟫_ℝ)
    (hG0 : G.f 0 x₀ = V 0 x₀)
    (htermG : ∀ x : MultiState d, g x ≤ G.f (T : ℝ) x)
    {uStar : ℝ≥0 → Ω → U} (huStar_in : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ ω, uStar s ω ∈ U_set)
    (SStar : NonautonomousMultiSDEData ℱ μ d m)
    (hSStar_drift : ∀ s ω x, SStar.drift s ω x = b (s : ℝ) x (uStar s ω))
    (hSStar_diff : ∀ s ω x j, SStar.diff s ω x j = σ (s : ℝ) x (uStar s ω) j)
    {XStar : ℝ≥0 → Ω → MultiState d}
    {bZStar : Fin d → PredictableL2 μ ℱ T} {HZStar : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hXStar : IsMultiSDESolution hW T SStar (fun _ ↦ x₀) XStar bZStar HZStar)
    (hH_sup : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)), ∀ᵐ ω ∂μ,
      G.ft (s : ℝ) (XStar s ω) + ℓ (s : ℝ) (XStar s ω) (uStar s ω) +
        ⟪gradG (s : ℝ) (XStar s ω), b (s : ℝ) (XStar s ω) (uStar s ω)⟫_ℝ +
          (1 / 2 : ℝ) * Matrix.trace (G.hessianMatrix (s : ℝ) (XStar s ω) *
            (multiDiffMat σ (s : ℝ) (XStar s ω) (uStar s ω) *
              (multiDiffMat σ (s : ℝ) (XStar s ω) (uStar s ω))ᵀ)) ≤ 0)
    (hgStar_int : Integrable (fun ω ↦ g (XStar T ω)) μ)
    (hFTStar_int : ∀ k, Integrable (fun ω ↦ (F k).f (T : ℝ) (XStar T ω)) μ)
    (hGTStar_int : Integrable (fun ω ↦ G.f (T : ℝ) (XStar T ω)) μ)
    (hℓStar_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (XStar z.1 z.2) (uStar z.1 z.2))
      ((timeMeasureT T).prod μ))
    (hgenFStar_int : ∀ k, Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator b σ (F k) (z.1 : ℝ) (XStar z.1 z.2) (uStar z.1 z.2))
      ((timeMeasureT T).prod μ))
    (hgenGStar_int : Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator b σ G (z.1 : ℝ) (XStar z.1 z.2) (uStar z.1 z.2))
      ((timeMeasureT T).prod μ)) :
    let cost := fun (X : ℝ≥0 → Ω → MultiState d) (u : ℝ≥0 → Ω → U) ↦
      (∫ ω, g (X T ω) ∂μ) +
        ∫ s in Set.Ioc (0 : ℝ≥0) T, (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure
    cost XStar uStar = V 0 x₀ ∧
      ∀ (u : ℝ≥0 → Ω → U), (∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ ω, u s ω ∈ U_set) →
      ∀ (S : NonautonomousMultiSDEData ℱ μ d m),
        (∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω)) →
        (∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j) →
      ∀ (X : ℝ≥0 → Ω → MultiState d)
        (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T),
        IsMultiSDESolution hW T S (fun _ ↦ x₀) X bZ HZ →
        (∀ k, Integrable (fun ω ↦ (F k).f (T : ℝ) (X T ω)) μ) →
        Integrable (fun ω ↦ g (X T ω)) μ →
        Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
          ((timeMeasureT T).prod μ) →
        (∀ k, Integrable (fun z : ℝ≥0 × Ω ↦
          multiControlledGenerator b σ (F k) (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
          ((timeMeasureT T).prod μ)) →
        cost XStar uStar ≤ cost X u := by
  intro cost
  have hconst_lim : Tendsto (fun k ↦ ∫ _ω : Ω, (F k).f 0 x₀ ∂μ) atTop
      (𝓝 (∫ _ω : Ω, V 0 x₀ ∂μ)) := by
    simpa [integral_const, probReal_univ] using hV0_lim
  have hV_eq_int : ∫ _ω : Ω, V 0 x₀ ∂μ = V 0 x₀ := by
    rw [integral_const, probReal_univ, one_smul]
  have hG_eq_int : ∫ _ω : Ω, G.f 0 x₀ ∂μ = V 0 x₀ := by
    rw [integral_const, probReal_univ, one_smul, hG0]
  have hlow_all : ∀ (u : ℝ≥0 → Ω → U), (∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ ω, u s ω ∈ U_set) →
      ∀ (S : NonautonomousMultiSDEData ℱ μ d m),
        (∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω)) →
        (∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j) →
      ∀ (X : ℝ≥0 → Ω → MultiState d)
        (bZ : Fin d → PredictableL2 μ ℱ T) (HZ : Fin d → Fin m → PredictableL2 μ ℱ T),
        IsMultiSDESolution hW T S (fun _ ↦ x₀) X bZ HZ →
        (∀ k, Integrable (fun ω ↦ (F k).f (T : ℝ) (X T ω)) μ) →
        Integrable (fun ω ↦ g (X T ω)) μ →
        Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
          ((timeMeasureT T).prod μ) →
        (∀ k, Integrable (fun z : ℝ≥0 × Ω ↦
          multiControlledGenerator b σ (F k) (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
          ((timeMeasureT T).prod μ)) →
        V 0 x₀ ≤ cost X u := fun u hu S hSd hSs X bZ HZ hX hFT hg hℓ hgen ↦ by
    have h := multi_viscosity_approx_subsolution_lower_bound hW V F gradF ε hε_lim hfxF hH_sub
      htermF hu S hSd hSs stronglyMeasurable_const (memLp_const x₀) hX hconst_lim hFT hg hℓ hgen
    rwa [hV_eq_int] at h
  have hstar_lo : V 0 x₀ ≤ cost XStar uStar :=
    hlow_all uStar huStar_in SStar hSStar_drift hSStar_diff XStar bZStar HZStar hXStar
      hFTStar_int hgStar_int hℓStar_int hgenFStar_int
  have hstar_hi : cost XStar uStar ≤ V 0 x₀ := by
    have h := multi_hjb_verification_supersolution hW hfxG htermG SStar hSStar_drift hSStar_diff
      stronglyMeasurable_const (memLp_const x₀) hXStar hH_sup hgStar_int hGTStar_int hℓStar_int
      hgenGStar_int
    rwa [hG_eq_int] at h
  have hcost_eq : cost XStar uStar = V 0 x₀ := le_antisymm hstar_hi hstar_lo
  refine ⟨hcost_eq, fun u hu S hSd hSs X bZ HZ hX hFT hg hℓ hgen ↦ ?_⟩
  rw [hcost_eq]
  exact hlow_all u hu S hSd hSs X bZ HZ hX hFT hg hℓ hgen

/-- **16.13 Multidimensional dynamic programming principle implies the second-order viscosity
subsolution inequality.**
Suppose `V : ℝ → MultiState d → ℝ` satisfies the backward dynamic programming inequality
`V 0 x ≤ 𝔼[V(h, X_h^a)] + ∫₀^h 𝔼[ℓ(s, X_s^a, a)] ds` along a constant control `a ∈ U` for a
controlled diffusion starting at `X₀^a = x` on `[0, h₀]`. For any `C^{1,2}` test function
`φ : MultiItoSmoothData d` touching `V` from above at `(0, x)` (`V ≤ φ`, `φ 0 x = V 0 x`) such
that `h⁻¹ ∫₀^h 𝔼[ℓ(s, X_s^a, a) + multiControlledGenerator b σ φ s (X_s^a) a] ds` converges as
`h → 0⁺`, `controlled_multi_dynkin_trace` yields the exact backward stochastic HJB subsolution
inequality `0 ≤ ∂_t φ(0, x) + ℓ(0, x, a) + ⟪∇φ(0, x), b(0, x, a)⟫ + ½ Tr(D²φ (σ σᵀ))`.
This differs from [yongzhou1999] (Chapter 5, Theorem 5.2) by deriving the right-limit Dynkin
inequality directly from `controlled_multi_dynkin_trace` on `MultiState d`. -/
@[main_result, cite yongzhou1999 "Chapter 5, DPP to HJB viscosity subsolution"
  (relation := adapted)]
theorem multi_dpp_is_viscosity_subsolution_const_ctrl
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {h₀ : ℝ≥0} (hh₀ : 0 < h₀)
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {V : ℝ → MultiState d → ℝ}
    (φ : MultiItoSmoothData d) (gradφ : ℝ → MultiState d → MultiState d)
    (hfx : ∀ s y v, φ.fx s y v = ⟪gradφ s y, v⟫_ℝ)
    {x : MultiState d} {a : U}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω y, S.drift s ω y = b (s : ℝ) y a)
    (hS_diff : ∀ s ω y j, S.diff s ω y j = σ (s : ℝ) y a j)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ h₀} {HZ : Fin d → Fin m → PredictableL2 μ ℱ h₀}
    (hX : IsMultiSDESolution hW h₀ S (fun _ ↦ x) X bZ HZ)
    (htouch_le : ∀ s ≤ h₀, ∀ y : MultiState d, V (s : ℝ) y ≤ φ.f (s : ℝ) y)
    (htouch_eq : φ.f 0 x = V 0 x)
    (hdpp : ∀ h ≤ h₀, V 0 x ≤ (∫ ω, V (h : ℝ) (X h ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) h, (∫ ω, ℓ (s : ℝ) (X s ω) a ∂μ) ∂timeMeasure)
    (hV_int : ∀ h ≤ h₀, Integrable (fun ω ↦ V (h : ℝ) (X h ω)) μ)
    (hφ_int : ∀ h ≤ h₀, Integrable (fun ω ↦ φ.f (h : ℝ) (X h ω)) μ)
    (hℓ_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) a)
      ((timeMeasureT h₀).prod μ))
    (hgen_int : Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator b σ φ (z.1 : ℝ) (X z.1 z.2) a)
      ((timeMeasureT h₀).prod μ))
    (hlim : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) h,
        ((∫ ω, ℓ (s : ℝ) (X s ω) a ∂μ) +
          ∫ ω, multiControlledGenerator b σ φ (s : ℝ) (X s ω) a ∂μ) ∂timeMeasure)
      (𝓝[>] 0)
      (𝓝 (ℓ 0 x a + multiControlledGenerator b σ φ 0 x a))) :
    0 ≤ φ.ft 0 x + ℓ 0 x a + ⟪gradφ 0 x, b 0 x a⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace (φ.hessianMatrix 0 x *
        (multiDiffMat σ 0 x a * (multiDiffMat σ 0 x a)ᵀ)) := by
  have hge_zero : ∀ h ∈ Ioc (0 : ℝ≥0) h₀,
      0 ≤ (h : ℝ)⁻¹ * ∫ s in Set.Ioc (0 : ℝ≥0) h,
        ((∫ ω, ℓ (s : ℝ) (X s ω) a ∂μ) +
          ∫ ω, multiControlledGenerator b σ φ (s : ℝ) (X s ω) a ∂μ) ∂timeMeasure := by
    intro h hh
    have hdyn := controlled_multi_dynkin_trace hW φ S hS_drift hS_diff
      stronglyMeasurable_const (memLp_const x) hX hh.2
    have hφ0 : ∫ ω, φ.f 0 x ∂μ = V 0 x := by
      rw [integral_const, probReal_univ, one_smul, htouch_eq]
    have hsub : Measure.restrict timeMeasure (Set.Ioc (0 : ℝ≥0) h) ≤
        Measure.restrict timeMeasure (Set.Ioc (0 : ℝ≥0) h₀) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right hh.2) le_rfl
    have hℓ_s : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ℓ (s : ℝ) (X s ω) a ∂μ)
        (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) h)) :=
      (hℓ_int.mono_measure (Measure.prod_mono hsub le_rfl)).integral_prod_left
    have hgen_s : Integrable (fun s : ℝ≥0 ↦
        ∫ ω, multiControlledGenerator b σ φ (s : ℝ) (X s ω) a ∂μ)
        (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) h)) :=
      (hgen_int.mono_measure (Measure.prod_mono hsub le_rfl)).integral_prod_left
    have hcomp : ∫ ω, V (h : ℝ) (X h ω) ∂μ ≤ ∫ ω, φ.f (h : ℝ) (X h ω) ∂μ :=
      integral_mono (hV_int h hh.2) (hφ_int h hh.2) fun ω ↦ htouch_le h hh.2 (X h ω)
    have hpos_int : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) h,
        ((∫ ω, ℓ (s : ℝ) (X s ω) a ∂μ) +
          ∫ ω, multiControlledGenerator b σ φ (s : ℝ) (X s ω) a ∂μ) ∂timeMeasure := by
      rw [integral_add hℓ_s hgen_s]
      linarith [hdpp h hh.2, hdyn, hφ0, hcomp]
    exact mul_nonneg (inv_nonneg.mpr h.coe_nonneg) hpos_int
  have hlim_nn : 0 ≤ ℓ 0 x a + multiControlledGenerator b σ φ 0 x a := by
    have h1 : ∀ᶠ (h : ℝ≥0) in 𝓝[>] (0 : ℝ≥0), 0 ≤ (h : ℝ)⁻¹ * ∫ s in Set.Ioc (0 : ℝ≥0) h,
        ((∫ ω, ℓ (s : ℝ) (X s ω) a ∂μ) +
          ∫ ω, multiControlledGenerator b σ φ (s : ℝ) (X s ω) a ∂μ) ∂timeMeasure := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hh₀)] with h hpos hlt
      exact hge_zero h ⟨hpos, hlt.le⟩
    exact ge_of_tendsto hlim h1
  dsimp only [multiControlledGenerator] at hlim_nn
  rw [hfx] at hlim_nn
  linarith

end StochasticVerification

end OptimizationDynamics.OptimalControl.Stochastic
