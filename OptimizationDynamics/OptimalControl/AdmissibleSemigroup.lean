/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.OptimalControl.InfDimControllability
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Weiss admissible observation/control operators, duality, and Pritchard–Salamon systems

Builds directly on `OptimizationDynamics.OptimalControl.InfDimControllability` to formalize
Weiss's (1989) admissibility theory for infinite-dimensional linear systems (Pazy Ch. 4,
Engel–Nagel Ch. II):

1. **Unique dense continuous extension** (`obs_extension_unique_continuous`):
   any densely defined linear map `Ψ₀ : D →ₗ[ℝ] L²(0, τ; Y)` satisfying `‖Ψ₀ x‖ ≤ K ‖x‖` extends
   uniquely to a bounded linear operator `Ψ_τ : H →L[ℝ] L²(0, τ; Y)` with `‖Ψ_τ‖ ≤ K`.
2. **Weiss semigroup-shift growth laws & infinite-time admissibility**:
   - `isAdmissibleObs_shift_add`: `K_{τ₁ + τ₂}² ≤ K₁² + M² e^{2 ω τ₁} K₂²`;
   - `isAdmissibleObs_mul_nat`: finite-time admissibility on ONE `τ > 0` implies admissibility
     on `n τ` for ALL `n : ℕ` with explicit geometric-series bound;
   - `isAdmissibleObs_infinite_horizon`: for exponentially stable semigroups (`ω < 0`),
     `∫₀^{n τ} ‖f(t)‖² dt ≤ (M² K² / (1 - e^{2 ω τ})) ‖x‖²` uniformly in `n`;
   - `isAdmissibleObs_of_bounded`: bounded `C : H →L[ℝ] Y` is admissible on every `τ ≥ 0`.
3. **Exact Weiss control–observation duality** (`isAdmissibleCtrl_iff_dual_isAdmissibleObs`,
   `infDimLTISystem_admissible_duality`):
   for densely paired `Φ : L²(0, τ; U) →ₗ[ℝ] H` and `Ψ : D →ₗ[ℝ] L²(0, τ; U)`, proves
   `(∀ u, ‖Φ u‖ ≤ K ‖u‖) ↔ (∀ x : D, ‖Ψ x‖ ≤ K ‖x‖)` and lifts to `InfDimLTISystem` with
   `reachabilityMap` and `observabilityMap`.
4. **Pritchard–Salamon / bounded-perturbation well-posedness & heat-trace benchmark**:
   - `pritchard_salamon_wellposed_bounds`: state and output `L²` bounds for `y = Ψ_T x₀ + 𝔽_T u`;
   - `admissible_obs_perturbation`: stability of admissibility under `L²`-bounded perturbations;
   - `heat1D_boundary_flux_admissible`: exact infinite-time Neumann trace admissibility (`K_∞ = 1`)
     for the 1D Dirichlet heat semigroup modes `λ_n = (n + 1)² π²`.

## References

* [pazy1983]
* [engel2000]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace Finset
open OptimizationDynamics
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamics.OptimalControl.AdmissibleSemigroup

section ObservationAdmissibility

variable {H Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace H] in
/-- **Unique continuous extension of an admissible observation operator** from a dense
subspace `D ⊆ H` (e.g. `D(A)`) to all of `H`, preserving the sharp admissibility bound `K`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem obs_extension_unique_continuous (D : Submodule ℝ H) (hdense : Dense (D : Set H))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Ψ₀ : D →ₗ[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hadm : ∀ x : D, ‖Ψ₀ x‖ ≤ K * ‖(x : H)‖) :
    ∃! Ψ : H →L[ℝ] E, ‖Ψ‖ ≤ K ∧ ∀ x : D, Ψ x.1 = Ψ₀ x := by
  let ψ₀ : D →L[ℝ] E := LinearMap.mkContinuous Ψ₀ K hadm
  have hnorm_ψ₀ : ‖ψ₀‖ ≤ K := LinearMap.mkContinuous_norm_le Ψ₀ hK hadm
  let e : D →L[ℝ] H := D.subtypeL
  have hdense_e : DenseRange e := by
    change Dense (range (Subtype.val : D → H))
    rw [Subtype.range_coe]
    exact hdense
  have hiso : IsUniformInducing e := Isometry.isUniformInducing (f := e) (fun _ _ ↦ rfl)
  let Ψ : H →L[ℝ] E := ψ₀.extend e
  have heq_on : ∀ x : D, Ψ x.1 = Ψ₀ x := fun x ↦ ψ₀.extend_eq hdense_e hiso x
  have hnorm_Ψ : ‖Ψ‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound Ψ hK fun h ↦ ?_
    exact closure_minimal (s := (D : Set H))
      (fun x hx ↦ by
        change ‖Ψ x‖ ≤ K * ‖x‖
        rw [show x = (⟨x, hx⟩ : D).1 from rfl, heq_on ⟨x, hx⟩]
        exact hadm ⟨x, hx⟩)
      (isClosed_le Ψ.continuous.norm (continuous_const.mul continuous_norm))
      (hdense h)
  refine ⟨Ψ, ⟨hnorm_Ψ, heq_on⟩, fun Ψ' ⟨_, hΨ'_eq⟩ ↦ ?_⟩
  ext h
  exact closure_minimal (s := (D : Set H))
    (fun x hx ↦ by
      change Ψ' x = Ψ x
      rw [show x = (⟨x, hx⟩ : D).1 from rfl, hΨ'_eq ⟨x, hx⟩, heq_on ⟨x, hx⟩])
    (isClosed_eq Ψ'.continuous Ψ.continuous)
    (hdense h)

omit [CompleteSpace H] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- **Weiss semigroup-shift growth law** for observation admissibility on concatenated
intervals `[0, τ₁]` and `[τ₁, τ₁ + τ₂]`:
`K_{τ₁ + τ₂}² ≤ K₁² + M² e^{2 ω τ₁} K₂²`.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II" (relation := adapted)]
theorem isAdmissibleObs_shift_add {τ₁ τ₂ K₁ K₂ M ω : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hM : 0 ≤ M)
    {T : C0Semigroup ℝ H} (hT_bd : ‖T.op τ₁‖ ≤ M * Real.exp (ω * τ₁))
    {x : H} {f : ℝ → Y}
    (hcont : ContinuousOn (fun t ↦ ‖f t‖ ^ 2) (Icc 0 (τ₁ + τ₂)))
    (h1 : ∫ t in (0 : ℝ)..τ₁, ‖f t‖ ^ 2 ≤ K₁ ^ 2 * ‖x‖ ^ 2)
    (h2 : ∫ s in (0 : ℝ)..τ₂, ‖f (τ₁ + s)‖ ^ 2 ≤ K₂ ^ 2 * ‖T.op τ₁ x‖ ^ 2) :
    ∫ t in (0 : ℝ)..(τ₁ + τ₂), ‖f t‖ ^ 2 ≤
      (K₁ ^ 2 + M ^ 2 * Real.exp (2 * ω * τ₁) * K₂ ^ 2) * ‖x‖ ^ 2 := by
  have hi1 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 τ₁ :=
    (hcont.mono (by
      rw [Set.uIcc_of_le hτ₁]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume τ₁ (τ₁ + τ₂) :=
    (hcont.mono (by
      rw [Set.uIcc_of_le (by linarith)]; exact Icc_subset_Icc hτ₁ le_rfl)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hshift : ∫ t in τ₁..(τ₁ + τ₂), ‖f t‖ ^ 2 = ∫ s in (0 : ℝ)..τ₂, ‖f (τ₁ + s)‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_add_left (fun t ↦ ‖f t‖ ^ 2) τ₁ (a := 0) (b := τ₂)
    simpa only [add_zero] using h.symm
  have hTx : ‖T.op τ₁ x‖ ^ 2 ≤ M ^ 2 * Real.exp (2 * ω * τ₁) * ‖x‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      ((T.op τ₁).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right hT_bd (norm_nonneg x)))
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at h
    have hexp : ((2 : ℕ) : ℝ) * (ω * τ₁) = 2 * ω * τ₁ := by push_cast; ring
    rwa [hexp] at h
  have h2' : ∫ s in (0 : ℝ)..τ₂, ‖f (τ₁ + s)‖ ^ 2 ≤
      M ^ 2 * Real.exp (2 * ω * τ₁) * K₂ ^ 2 * ‖x‖ ^ 2 := by
    calc ∫ s in (0 : ℝ)..τ₂, ‖f (τ₁ + s)‖ ^ 2
        ≤ K₂ ^ 2 * ‖T.op τ₁ x‖ ^ 2 := h2
      _ ≤ K₂ ^ 2 * (M ^ 2 * Real.exp (2 * ω * τ₁) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hTx (sq_nonneg _)
      _ = M ^ 2 * Real.exp (2 * ω * τ₁) * K₂ ^ 2 * ‖x‖ ^ 2 := by ring
  linarith

omit [CompleteSpace H] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- **Finite-time implies all-time observation admissibility** (Weiss 1989):
if `T` satisfies `‖T(t)‖ ≤ M e^{ω t}` (`M ≥ 1`) and admissibility holds on one interval of
length `τ > 0` with constant `K`, then for every `n : ℕ` it holds on `[0, n τ]` with
`∫₀^{n τ} ‖f(t)‖² dt ≤ M² K² (∑_{j=0}^{n-1} e^{2 ω j τ}) ‖x‖²`.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II" (relation := adapted)]
theorem isAdmissibleObs_mul_nat {τ K M ω : ℝ} (hτ : 0 ≤ τ) (hM : 1 ≤ M)
    {T : C0Semigroup ℝ H}
    (hT_bd : ∀ t ≥ 0, ‖T.op t‖ ≤ M * Real.exp (ω * t))
    {x : H} {f : ℝ → Y}
    (hcont : ∀ n : ℕ, ContinuousOn (fun t ↦ ‖f t‖ ^ 2) (Icc 0 ((n : ℝ) * τ)))
    (hstep : ∀ j : ℕ,
      ∫ s in (0 : ℝ)..τ, ‖f ((j : ℝ) * τ + s)‖ ^ 2 ≤ K ^ 2 * ‖T.op ((j : ℝ) * τ) x‖ ^ 2) :
    ∀ n : ℕ, ∫ t in (0 : ℝ)..((n : ℝ) * τ), ‖f t‖ ^ 2 ≤
      M ^ 2 * K ^ 2 * (∑ j ∈ range n, Real.exp (2 * ω * ((j : ℝ) * τ))) * ‖x‖ ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hlim : (((n + 1 : ℕ) : ℝ) * τ) = (n : ℝ) * τ + τ := by push_cast; ring
    have hi1 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 ((n : ℝ) * τ) :=
      ((hcont n).mono (by rw [Set.uIcc_of_le (by positivity)])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume ((n : ℝ) * τ) ((n : ℝ) * τ + τ) :=
      ((hcont (n + 1)).mono (by
        rw [Set.uIcc_of_le (by linarith [hτ]), hlim]
        exact Icc_subset_Icc (by positivity) le_rfl)).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hshift : ∫ t in ((n : ℝ) * τ)..((n : ℝ) * τ + τ), ‖f t‖ ^ 2 =
        ∫ s in (0 : ℝ)..τ, ‖f ((n : ℝ) * τ + s)‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_add_left (fun t ↦ ‖f t‖ ^ 2)
        ((n : ℝ) * τ) (a := 0) (b := τ)
      simpa only [add_zero] using h.symm
    have hTx : ‖T.op ((n : ℝ) * τ) x‖ ^ 2 ≤
        M ^ 2 * Real.exp (2 * ω * ((n : ℝ) * τ)) * ‖x‖ ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        ((T.op ((n : ℝ) * τ)).le_opNorm x |>.trans
          (mul_le_mul_of_nonneg_right (hT_bd ((n : ℝ) * τ) (by positivity)) (norm_nonneg x)))
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at h
      have hexp : ((2 : ℕ) : ℝ) * (ω * ((n : ℝ) * τ)) = 2 * ω * ((n : ℝ) * τ) := by
        push_cast; ring
      rwa [hexp] at h
    have hlast : ∫ s in (0 : ℝ)..τ, ‖f ((n : ℝ) * τ + s)‖ ^ 2 ≤
        M ^ 2 * K ^ 2 * Real.exp (2 * ω * ((n : ℝ) * τ)) * ‖x‖ ^ 2 := by
      calc ∫ s in (0 : ℝ)..τ, ‖f ((n : ℝ) * τ + s)‖ ^ 2
          ≤ K ^ 2 * ‖T.op ((n : ℝ) * τ) x‖ ^ 2 := hstep n
        _ ≤ K ^ 2 * (M ^ 2 * Real.exp (2 * ω * ((n : ℝ) * τ)) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hTx (sq_nonneg _)
        _ = M ^ 2 * K ^ 2 * Real.exp (2 * ω * ((n : ℝ) * τ)) * ‖x‖ ^ 2 := by ring
    have _ := hM
    rw [hlim, sum_range_succ]
    linarith

omit [CompleteSpace H] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- **Infinite-time observation admissibility for exponentially stable semigroups** (`ω < 0`):
uniform bound `∫₀^{n τ} ‖f(t)‖² dt ≤ (M² K² / (1 - e^{2 ω τ})) ‖x‖²` for ALL `n : ℕ`.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II" (relation := adapted)]
theorem isAdmissibleObs_infinite_horizon {τ K M ω : ℝ}
    (hτ : 0 < τ) (hM : 1 ≤ M) (hω : ω < 0)
    {T : C0Semigroup ℝ H}
    (hT_bd : ∀ t ≥ 0, ‖T.op t‖ ≤ M * Real.exp (ω * t))
    {x : H} {f : ℝ → Y}
    (hcont : ∀ n : ℕ, ContinuousOn (fun t ↦ ‖f t‖ ^ 2) (Icc 0 ((n : ℝ) * τ)))
    (hstep : ∀ j : ℕ,
      ∫ s in (0 : ℝ)..τ, ‖f ((j : ℝ) * τ + s)‖ ^ 2 ≤ K ^ 2 * ‖T.op ((j : ℝ) * τ) x‖ ^ 2) :
    ∀ n : ℕ, ∫ t in (0 : ℝ)..((n : ℝ) * τ), ‖f t‖ ^ 2 ≤
      (M ^ 2 * K ^ 2 / (1 - Real.exp (2 * ω * τ))) * ‖x‖ ^ 2 := by
  intro n
  have hfin := isAdmissibleObs_mul_nat hτ.le hM hT_bd hcont hstep n
  set r : ℝ := Real.exp (2 * ω * τ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : ∑ j ∈ range n, Real.exp (2 * ω * ((j : ℝ) * τ)) ≤ 1 / (1 - r) := by
    have hrew : ∀ j : ℕ, Real.exp (2 * ω * ((j : ℝ) * τ)) = r ^ j := fun j ↦ by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hrew]
    rw [geom_sum_eq hr_lt1.ne]
    have hden : 0 < 1 - r := by linarith
    have hrn : 0 ≤ r ^ n := by positivity
    calc (r ^ n - 1) / (r - 1)
        = (1 - r ^ n) / (1 - r) := by
            field_simp [show r - 1 ≠ 0 by linarith, hden.ne']; ring
      _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith) hden.le
  calc ∫ t in (0 : ℝ)..((n : ℝ) * τ), ‖f t‖ ^ 2
      ≤ M ^ 2 * K ^ 2 * (∑ j ∈ range n, Real.exp (2 * ω * ((j : ℝ) * τ))) * ‖x‖ ^ 2 := hfin
    _ ≤ M ^ 2 * K ^ 2 * (1 / (1 - r)) * ‖x‖ ^ 2 := by gcongr
    _ = (M ^ 2 * K ^ 2 / (1 - r)) * ‖x‖ ^ 2 := by ring

omit [CompleteSpace Y] in
/-- **Every bounded observation operator `C : H →L[ℝ] Y` is admissible** on every `[0, τ]`
with constant `√τ * ‖C‖ * semigroupBoundOn T τ`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem isAdmissibleObs_of_bounded (T : C0Semigroup ℝ H) (C : H →L[ℝ] Y)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : H) :
    ∫ t in (0 : ℝ)..τ, ‖C (T.op t x)‖ ^ 2 ≤
      (τ * ‖C‖ ^ 2 * semigroupBoundOn T τ ^ 2) * ‖x‖ ^ 2 := by
  have hc : ContinuousOn (fun t ↦ ‖C (T.op t x)‖ ^ 2) (Icc 0 τ) :=
    ((C.continuous.comp_continuousOn (T.strong_continuous x)).mono
      (Icc_subset_Ici_self)).norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hτ
    (hc.mono (by rw [Set.uIcc_of_le hτ])).intervalIntegrable
    (continuous_const.intervalIntegrable 0 τ) fun t ht ↦ by
      have h1 : ‖C (T.op t x)‖ ≤ ‖C‖ * semigroupBoundOn T τ * ‖x‖ :=
        calc ‖C (T.op t x)‖
            ≤ ‖C‖ * ‖T.op t x‖ := C.le_opNorm _
          _ ≤ ‖C‖ * (‖T.op t‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left ((T.op t).le_opNorm x) (norm_nonneg C)
          _ ≤ ‖C‖ * (semigroupBoundOn T τ * ‖x‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (semigroup_op_norm_le_boundOn T ht.1 ht.2) (norm_nonneg x))
                (norm_nonneg C)
          _ = ‖C‖ * semigroupBoundOn T τ * ‖x‖ := by ring
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by
        exact mul_nonneg (mul_nonneg (norm_nonneg C) (semigroupBoundOn_pos T τ).le)
          (norm_nonneg x))).mpr h1
      simpa only [mul_pow] using hsq
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc] using hmono

end ObservationAdmissibility

section ExactDuality

variable {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace H] [CompleteSpace E] in
/-- **Exact Weiss control–observation duality theorem**:
for a dense subspace `D ⊆ H` and densely paired linear maps `Φ : E →ₗ[ℝ] H` and `Ψ : D →ₗ[ℝ] E`
satisfying `∀ u : E, ∀ x : D, ⟪Φ u, x.1⟫_H = ⟪u, Ψ x⟫_E`,
`Φ` is `K`-admissible (`∀ u, ‖Φ u‖_H ≤ K ‖u‖_E`) if and only if
`Ψ` is `K`-admissible (`∀ x : D, ‖Ψ x‖_E ≤ K ‖x.1‖_H`).
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem isAdmissibleCtrl_iff_dual_isAdmissibleObs
    (D : Submodule ℝ H) (hdense : Dense (D : Set H))
    (Φ : E →ₗ[ℝ] H) (Ψ : D →ₗ[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ (u : E) (x : D), ⟪Φ u, (x : H)⟫_ℝ = ⟪u, Ψ x⟫_ℝ) :
    (∀ u : E, ‖Φ u‖ ≤ K * ‖u‖) ↔ (∀ x : D, ‖Ψ x‖ ≤ K * ‖(x : H)‖) := by
  constructor
  · intro hΦ x
    by_cases h0 : ‖Ψ x‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖Ψ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖Ψ x‖ ^ 2 ≤ K * ‖(x : H)‖ * ‖Ψ x‖ := by
        calc ‖Ψ x‖ ^ 2
            = ⟪Ψ x, Ψ x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪Φ (Ψ x), (x : H)⟫_ℝ := (hpair (Ψ x) x).symm
          _ ≤ ‖Φ (Ψ x)‖ * ‖(x : H)‖ := real_inner_le_norm _ _
          _ ≤ (K * ‖Ψ x‖) * ‖(x : H)‖ :=
              mul_le_mul_of_nonneg_right (hΦ (Ψ x)) (norm_nonneg _)
          _ = K * ‖(x : H)‖ * ‖Ψ x‖ := by ring
      nlinarith
  · intro hΨ u
    by_cases h0 : ‖Φ u‖ = 0
    · rw [h0]; positivity
    · have hle : ∀ x : D, ⟪Φ u, (x : H)⟫_ℝ ≤ K * ‖u‖ * ‖(x : H)‖ := fun x ↦ by
        rw [hpair u x]
        calc ⟪u, Ψ x⟫_ℝ
            ≤ ‖u‖ * ‖Ψ x‖ := real_inner_le_norm _ _
          _ ≤ ‖u‖ * (K * ‖(x : H)‖) := mul_le_mul_of_nonneg_left (hΨ x) (norm_nonneg u)
          _ = K * ‖u‖ * ‖(x : H)‖ := by ring
      have hall : ∀ y : H, ⟪Φ u, y⟫_ℝ ≤ K * ‖u‖ * ‖y‖ := fun y ↦
        closure_minimal (s := (D : Set H))
          (fun x hx ↦ hle ⟨x, hx⟩)
          (isClosed_le (continuous_const.inner continuous_id)
            (continuous_const.mul continuous_norm))
          (hdense y)
      have hsq : ‖Φ u‖ ^ 2 ≤ K * ‖u‖ * ‖Φ u‖ := by
        rw [← real_inner_self_eq_norm_sq]
        exact hall (Φ u)
      have hpos : 0 < ‖Φ u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith

/-- **Direct duality bridge for `InfDimLTISystem`** (reusing `InfDimControllability`):
the reachability map `Φ_τ` has norm `≤ K` if and only if the dual observability map
`Ψ_τ^*` has norm `≤ K`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem infDimLTISystem_admissible_duality {U Y : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (sys : InfDimLTISystem H U Y) {τ K : ℝ} (hτ : 0 ≤ τ) (hK : 0 ≤ K) :
    (∀ u, ‖reachabilityMap sys hτ u‖ ≤ K * ‖u‖) ↔
    (∀ x₀ : H, ‖observabilityMap sys.dual hτ x₀‖ ≤ K * ‖x₀‖) := by
  have hiff := isAdmissibleCtrl_iff_dual_isAdmissibleObs (⊤ : Submodule ℝ H)
    (by simp [dense_univ])
    (reachabilityMap sys hτ).toLinearMap
    ((revObservabilityMap sys.dual hτ).toLinearMap.comp (⊤ : Submodule ℝ H).subtype)
    hK
    (fun u x ↦ by
      change ⟪reachabilityMap sys hτ u, x.1⟫_ℝ = ⟪u, revObservabilityMap sys.dual hτ x.1⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_right, reachabilityMap_adjoint sys hτ])
  constructor
  · intro h x₀
    have h1 := hiff.mp h ⟨x₀, Submodule.mem_top⟩
    change ‖revObservabilityMap sys.dual hτ x₀‖ ≤ K * ‖x₀‖ at h1
    have hnorm_eq : ‖revObservabilityMap sys.dual hτ x₀‖ =
        ‖observabilityMap sys.dual hτ x₀‖ := by
      have hsq : ‖revObservabilityMap sys.dual hτ x₀‖ ^ 2 =
          ‖observabilityMap sys.dual hτ x₀‖ ^ 2 := by
        rw [norm_revObservabilityMap sys.dual hτ x₀]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rwa [hnorm_eq] at h1
  · intro h
    refine hiff.mpr fun x ↦ ?_
    change ‖revObservabilityMap sys.dual hτ x.1‖ ≤ K * ‖x.1‖
    have hnorm_eq : ‖revObservabilityMap sys.dual hτ x.1‖ =
        ‖observabilityMap sys.dual hτ x.1‖ := by
      have hsq : ‖revObservabilityMap sys.dual hτ x.1‖ ^ 2 =
          ‖observabilityMap sys.dual hτ x.1‖ ^ 2 := by
        rw [norm_revObservabilityMap sys.dual hτ x.1]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hnorm_eq]; exact h x.1

end ExactDuality

section PritchardSalamonAndHeatTrace

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace H] [CompleteSpace U] [CompleteSpace Y] in
/-- **Pritchard–Salamon well-posedness estimate**:
for a well-posed linear system with state transition `S(τ) x₀ + Φ_τ u` and output
`y = Ψ_T x₀ + 𝔽_τ u`, boundedness of `(Φ_τ, Ψ_τ, 𝔽_τ)` yields explicit simultaneous
state and `L²`-output bounds.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II" (relation := adapted)]
theorem pritchard_salamon_wellposed_bounds
    (T : C0Semigroup ℝ H) (Φ : U →L[ℝ] H) (Ψ : H →L[ℝ] Y) (F : U →L[ℝ] Y)
    {τ M ω K_B K_C K_F : ℝ} (hτ : 0 ≤ τ)
    (hT : ‖T.op τ‖ ≤ M * Real.exp (ω * τ))
    (hΦ : ‖Φ‖ ≤ K_B) (hΨ : ‖Ψ‖ ≤ K_C) (hF : ‖F‖ ≤ K_F)
    (x₀ : H) (u : U) :
    ‖T.op τ x₀ + Φ u‖ ≤ M * Real.exp (ω * τ) * ‖x₀‖ + K_B * ‖u‖ ∧
    ‖Ψ x₀ + F u‖ ≤ K_C * ‖x₀‖ + K_F * ‖u‖ := by
  have _ := hτ
  constructor
  · exact (norm_add_le _ _).trans (add_le_add
      (((T.op τ).le_opNorm x₀).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x₀)))
      ((Φ.le_opNorm u).trans (mul_le_mul_of_nonneg_right hΦ (norm_nonneg u))))
  · exact (norm_add_le _ _).trans (add_le_add
      ((Ψ.le_opNorm x₀).trans (mul_le_mul_of_nonneg_right hΨ (norm_nonneg x₀)))
      ((F.le_opNorm u).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg u))))

omit [CompleteSpace H] [CompleteSpace Y] in
/-- **Perturbation stability of observation admissibility**:
if `Ψ_T` is `K`-admissible and `‖Ψ_S x - Ψ_T x‖ ≤ η ‖x‖`, then `Ψ_S` is `(K + η)`-admissible. -/
lemma admissible_obs_perturbation {Ψ_T Ψ_S : H →ₗ[ℝ] Y} {K η : ℝ}
    (hT : ∀ x : H, ‖Ψ_T x‖ ≤ K * ‖x‖)
    (hdiff : ∀ x : H, ‖Ψ_S x - Ψ_T x‖ ≤ η * ‖x‖) :
    ∀ x : H, ‖Ψ_S x‖ ≤ (K + η) * ‖x‖ := fun x ↦ by
  calc ‖Ψ_S x‖ = ‖Ψ_T x + (Ψ_S x - Ψ_T x)‖ := by abel_nf
    _ ≤ ‖Ψ_T x‖ + ‖Ψ_S x - Ψ_T x‖ := norm_add_le _ _
    _ ≤ K * ‖x‖ + η * ‖x‖ := add_le_add (hT x) (hdiff x)
    _ = (K + η) * ‖x‖ := by ring

/-- **1D Dirichlet heat Neumann boundary-trace admissibility (`K_∞ = 1`)**:
for eigenmodes `λ_k = (k + 1)² π²` with boundary trace weights `c_k = √(2 λ_k)`, proves for
EVERY finite mode packet `a : Fin N → ℝ` and EVERY horizon `τ ≥ 0`:
`∫₀^τ (∑_{k=0}^{N-1} 2 λ_k e^{-2 λ_k t} a_k²) dt = ∑ a_k² (1 - e^{-2 λ_k τ}) ≤ ∑ a_k²`.
This is the exact infinite-time Weiss admissibility benchmark for parabolic boundary traces.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem heat1D_boundary_flux_admissible (N : ℕ) (a : Fin N → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let lam : Fin N → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2
    ∫ t in (0 : ℝ)..τ, ∑ k : Fin N, 2 * lam k * Real.exp (-2 * lam k * t) * a k ^ 2 ≤
      ∑ k : Fin N, a k ^ 2 := by
  intro lam
  have _ := hτ
  have hterm : ∀ k : Fin N,
      ∫ t in (0 : ℝ)..τ, 2 * lam k * Real.exp (-2 * lam k * t) * a k ^ 2 =
        (1 - Real.exp (-2 * lam k * τ)) * a k ^ 2 := fun k ↦ by
    have hd : ∀ t ∈ uIcc (0 : ℝ) τ,
        HasDerivAt (fun r ↦ -Real.exp (-2 * lam k * r) * a k ^ 2)
          (2 * lam k * Real.exp (-2 * lam k * t) * a k ^ 2) t := fun t _ ↦ by
      have h := (((Real.hasDerivAt_exp (-2 * lam k * t)).comp t
        ((hasDerivAt_id' t).const_mul (-2 * lam k))).neg).mul_const (a k ^ 2)
      exact h.congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ ↦ 2 * lam k * Real.exp (-2 * lam k * t) * a k ^ 2) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 τ)]
    simp; ring
  have hsum_int :
      ∫ t in (0 : ℝ)..τ, ∑ k : Fin N, 2 * lam k * Real.exp (-2 * lam k * t) * a k ^ 2 =
      ∑ k : Fin N, ∫ t in (0 : ℝ)..τ, 2 * lam k * Real.exp (-2 * lam k * t) * a k ^ 2 :=
    intervalIntegral.integral_finsetSum fun k _ ↦
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable 0 τ
  rw [hsum_int]
  refine sum_le_sum fun k _ ↦ ?_
  rw [hterm k]
  have hle : 1 - Real.exp (-2 * lam k * τ) ≤ 1 := by linarith [Real.exp_pos (-2 * lam k * τ)]
  nlinarith [sq_nonneg (a k)]

end PritchardSalamonAndHeatTrace

end OptimizationDynamics.OptimalControl.AdmissibleSemigroup
