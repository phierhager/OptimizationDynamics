/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Meta.Provenance

/-!
# Shared-Constraint Game Dynamics (`10.07`)

Dynamic algorithms and convergence guarantees for **non-Rosen** shared-constraint games on
arbitrary complete real Hilbert spaces `H, Y` (no finite-dimensionality, no potential structure,
and no diagonal strict concavity required for primal–dual dynamics):

1. **Projected gradient play (`sharedProjectedGrad_linear_rate`)**: exact geometric convergence
   for strongly monotone, Lipschitz pseudo-gradients over any nonempty closed convex coupled set.
2. **Primal–dual operator for shared affine constraints `A x - b ∈ -K` (or `A x = b`)**:
   `G(x, μ) = (F x + A† μ, b - A x)` on `WithLp 2 (H × Y)` is monotone whenever `F` is merely
   monotone (`isMonotoneOn_sharedConstraintPDMap`) and `(L + ‖A‖)`-Lipschitz
   (`lipschitzOn_sharedConstraintPDMap`), and every VI solution `(x*, μ*)` yields a
   shared-constraint variational equilibrium with a **common shadow-price multiplier `μ*`**
   (`sharedConstraint_pd_vi_implies_kkt`).
3. **Primal–dual extragradient dynamics** (`sharedPDExtragradientStep`, `[facchinei2007]`):
   * Master one-step inequality (`sharedConstraint_pd_extragradient_master`).
   * Fejér monotonicity (`sharedConstraint_pd_extragradient_fejer`).
   * `O(1/N)` best-iterate squared-residual rate
     (`sharedConstraint_pd_extragradient_residual_rate`).
   * Weak convergence of `(x_k, μ_k)` to a shared-constraint variational equilibrium and common
     multiplier `(x*, μ*)` on arbitrary complete real Hilbert spaces
     (`sharedConstraint_pd_extragradient_weak_convergence`).
   * `O(1/N)` ergodic primal–dual gap (`sharedConstraint_pd_extragradient_ergodic_gap`) and
     explicit `O(1/N)` equality-constraint feasibility violation
     (`sharedConstraint_pd_extragradient_eq_feasibility_rate`).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

section ProjectedGradientPlay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One step of shared-constraint projected gradient play: `P_C(x - α • F x)`. -/
noncomputable def sharedProjectedGradStep (C : Set H) (F : H → H) (α : ℝ) (x : H) : H :=
  metricProjection C (x - α • F x)

/-- Projected gradient play iterate sequence starting at `x₀`. -/
noncomputable def sharedProjectedGradSeq (C : Set H) (F : H → H) (α : ℝ) (x₀ : H) (k : ℕ) : H :=
  (sharedProjectedGradStep C F α)^[k] x₀

/-- **Linear convergence of shared-constraint projected gradient play (`10.07`, [facchinei2007]).**
For any non-Rosen, non-potential `μ`-strongly monotone and `L`-Lipschitz pseudo-gradient `F` on a
nonempty closed convex coupled set `C` in an arbitrary complete real Hilbert space `H`, projected
gradient play contracts linearly at rate `√(1 - 2αμ + α²L²)` toward the unique variational
equilibrium `x*`. This differs from [facchinei2007] by operating on arbitrary complete real Hilbert
spaces without finite-dimensionality or potential assumptions. -/
@[main_result, convergence (problem := stronglyMonotone) (algorithm := projectedGradient)
    (mode := lastIterate) (rate := "linear"),
  cite facchinei2007 "Section 6, projected gradient play for shared-constraint games"
    (relation := adapted)]
theorem sharedProjectedGrad_linear_rate {C : Set H} {F : H → H} {α μ L : ℝ} {x₀ xStar : H}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hα : 0 < α)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hL2 : 0 ≤ 1 - 2 * α * μ + α ^ 2 * L ^ 2)
    (hx₀ : x₀ ∈ C)
    (hvi : xStar ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F xStar, y - xStar⟫_ℝ) (k : ℕ) :
    ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ ≤
      Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) ^ k * ‖x₀ - xStar‖ := by
  have hP : IsMetricProjection C (metricProjection C) :=
    isMetricProjection_metricProjection hCne hCclosed.isComplete hCconv
  have hfix : sharedProjectedGradStep C F α xStar = xStar := by
    refine hP.eq_of_inner_le_zero (a := xStar - α • F xStar) hvi.1 fun u hu ↦ ?_
    have h1 := hvi.2 u hu
    have he : xStar - α • F xStar - xStar = -(α • F xStar) := by abel
    rw [he, inner_neg_left, real_inner_smul_left]
    nlinarith
  have hPne : ∀ u v, ‖metricProjection C u - metricProjection C v‖ ≤ ‖u - v‖ := fun u v ↦ by
    have h1 := hP.firmlyNonexpansive u v
    have h2 : ⟪metricProjection C u - metricProjection C v, u - v⟫_ℝ ≤
        ‖metricProjection C u - metricProjection C v‖ * ‖u - v‖ := real_inner_le_norm _ _
    by_cases h0 : ‖metricProjection C u - metricProjection C v‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hp : 0 < ‖metricProjection C u - metricProjection C v‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hmem : ∀ n, sharedProjectedGradSeq C F α x₀ n ∈ C := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n _ => rw [sharedProjectedGradSeq, Function.iterate_succ_apply']; exact (hP _).1
  induction k with
  | zero => simp [sharedProjectedGradSeq]
  | succ k ih =>
    have hxk := hmem k
    have hsq : ‖(sharedProjectedGradSeq C F α x₀ k - α • F (sharedProjectedGradSeq C F α x₀ k)) -
        (xStar - α • F xStar)‖ ^ 2 ≤
        (1 - 2 * α * μ + α ^ 2 * L ^ 2) * ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ ^ 2 := by
      have hre : (sharedProjectedGradSeq C F α x₀ k - α • F (sharedProjectedGradSeq C F α x₀ k)) -
          (xStar - α • F xStar) =
          (sharedProjectedGradSeq C F α x₀ k - xStar) -
            α • (F (sharedProjectedGradSeq C F α x₀ k) - F xStar) := by
        rw [smul_sub]; abel
      rw [hre, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le,
        mul_pow]
      have hf2 := hLip _ hxk xStar hvi.1
      have hf2_sq : ‖F (sharedProjectedGradSeq C F α x₀ k) - F xStar‖ ^ 2 ≤
          L ^ 2 * ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ ^ 2 := by
        have h0 := norm_nonneg (F (sharedProjectedGradSeq C F α x₀ k) - F xStar)
        have h1 := norm_nonneg (sharedProjectedGradSeq C F α x₀ k - xStar)
        nlinarith [sq_nonneg (L * ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ -
          ‖F (sharedProjectedGradSeq C F α x₀ k) - F xStar‖)]
      have hm1 : μ * ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ ^ 2 ≤
          ⟪sharedProjectedGradSeq C F α x₀ k - xStar,
            F (sharedProjectedGradSeq C F α x₀ k) - F xStar⟫_ℝ := by
        rw [real_inner_comm]; exact hmono _ hxk xStar hvi.1
      nlinarith [sq_nonneg α]
    have hstep : ‖sharedProjectedGradSeq C F α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) *
          ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ := by
      calc ‖sharedProjectedGradSeq C F α x₀ (k + 1) - xStar‖
        _ = ‖sharedProjectedGradStep C F α (sharedProjectedGradSeq C F α x₀ k) -
              sharedProjectedGradStep C F α xStar‖ := by
            rw [hfix, sharedProjectedGradSeq, Function.iterate_succ_apply']; rfl
        _ ≤ ‖(sharedProjectedGradSeq C F α x₀ k - α • F (sharedProjectedGradSeq C F α x₀ k)) -
              (xStar - α • F xStar)‖ := hPne _ _
        _ ≤ Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) *
              ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ := by
            have hs := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hL2,
              Real.sqrt_sq (norm_nonneg _)] at hs
    calc ‖sharedProjectedGradSeq C F α x₀ (k + 1) - xStar‖
      _ ≤ Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) *
            ‖sharedProjectedGradSeq C F α x₀ k - xStar‖ := hstep
      _ ≤ Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) *
            (Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) ^ k * ‖x₀ - xStar‖) := by
          gcongr
      _ = Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) ^ (k + 1) * ‖x₀ - xStar‖ := by
          rw [pow_succ']; ring

end ProjectedGradientPlay

section PrimalDualExtragradient

variable {H Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Product Hilbert space `H ×₂ Y` for primal–dual shared-constraint game dynamics. -/
abbrev SharedPD (H Y : Type*) := WithLp 2 (H × Y)

/-- Feasible primal–dual set `C ×₂ K` inside `WithLp 2 (H × Y)`. -/
def sharedPDSet (C : Set H) (K : Set Y) : Set (SharedPD H Y) :=
  {z | z.fst ∈ C ∧ z.snd ∈ K}

/-- Primal–dual saddle operator `G(x, μ) = (F x + A† μ, b - A x)` for a shared-constraint game with
affine coupling `A x - b ∈ K°` (or `A x = b` when `K = Set.univ`). -/
noncomputable def sharedConstraintPDMap (F : H → H) (A : H →L[ℝ] Y) (b : Y)
    (z : SharedPD H Y) : SharedPD H Y :=
  WithLp.toLp 2 (F z.fst + A.adjoint z.snd, b - A z.fst)

/-- **Monotonicity of `sharedConstraintPDMap` for merely monotone (non-Rosen) games.** -/
@[folklore, nolint taxonomy]
theorem isMonotoneOn_sharedConstraintPDMap {C : Set H} {K : Set Y} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ) :
    ∀ z₁ ∈ sharedPDSet C K, ∀ z₂ ∈ sharedPDSet C K,
      0 ≤ ⟪sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂, z₁ - z₂⟫_ℝ := by
  intro z₁ hz₁ z₂ hz₂
  rw [WithLp.prod_inner_apply]
  change ⟪(sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).fst,
      (z₁ - z₂).fst⟫_ℝ +
    ⟪(sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).snd,
      (z₁ - z₂).snd⟫_ℝ ≥ 0
  have h1 : (sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).fst =
      (F z₁.fst - F z₂.fst) + A.adjoint (z₁.snd - z₂.snd) := by
    change (F z₁.fst + A.adjoint z₁.snd) - (F z₂.fst + A.adjoint z₂.snd) = _
    rw [map_sub]; abel
  have h2 : (sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).snd =
      -(A (z₁.fst - z₂.fst)) := by
    change (b - A z₁.fst) - (b - A z₂.fst) = _
    rw [map_sub]; abel
  have h3 : (z₁ - z₂).fst = z₁.fst - z₂.fst := rfl
  have h4 : (z₁ - z₂).snd = z₁.snd - z₂.snd := rfl
  rw [h1, h2, h3, h4, inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have hc : ⟪z₁.snd - z₂.snd, A (z₁.fst - z₂.fst)⟫_ℝ = ⟪A (z₁.fst - z₂.fst), z₁.snd - z₂.snd⟫_ℝ :=
    real_inner_comm _ _
  linarith [hmono z₁.fst hz₁.1 z₂.fst hz₂.1]

/-- **Lipschitz continuity of `sharedConstraintPDMap` with constant `L + ‖A‖`.** -/
@[folklore, nolint taxonomy]
theorem lipschitzOn_sharedConstraintPDMap {C : Set H} {K : Set Y} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∀ z₁ ∈ sharedPDSet C K, ∀ z₂ ∈ sharedPDSet C K,
      ‖sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂‖ ≤
        (L + ‖A‖) * ‖z₁ - z₂‖ := by
  intro z₁ hz₁ z₂ hz₂
  have h1 : (sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).fst =
      (F z₁.fst - F z₂.fst) + A.adjoint (z₁.snd - z₂.snd) := by
    change (F z₁.fst + A.adjoint z₁.snd) - (F z₂.fst + A.adjoint z₂.snd) = _
    rw [map_sub]; abel
  have h2 : (sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).snd =
      -(A (z₁.fst - z₂.fst)) := by
    change (b - A z₁.fst) - (b - A z₂.fst) = _
    rw [map_sub]; abel
  have hfst : ‖(sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).fst‖ ≤
      L * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖ := by
    rw [h1]
    calc ‖(F z₁.fst - F z₂.fst) + A.adjoint (z₁.snd - z₂.snd)‖
      _ ≤ ‖F z₁.fst - F z₂.fst‖ + ‖A.adjoint (z₁.snd - z₂.snd)‖ := norm_add_le _ _
      _ ≤ L * ‖z₁.fst - z₂.fst‖ + ‖A.adjoint‖ * ‖z₁.snd - z₂.snd‖ := by
          gcongr
          · exact hLip z₁.fst hz₁.1 z₂.fst hz₂.1
          · exact A.adjoint.le_opNorm _
      _ = L * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
  have hsnd : ‖(sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).snd‖ ≤
      ‖A‖ * ‖z₁.fst - z₂.fst‖ := by
    rw [h2, norm_neg]; exact A.le_opNorm _
  have hsq : ‖sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂‖ ^ 2 ≤
      ((L + ‖A‖) * ‖z₁ - z₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h3 : (z₁ - z₂).fst = z₁.fst - z₂.fst := rfl
    have h4 : (z₁ - z₂).snd = z₁.snd - z₂.snd := rfl
    rw [h3, h4]
    have hf_sq : ‖(sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).fst‖ ^ 2 ≤
        (L * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfst 2
    have hs_sq : ‖(sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂).snd‖ ^ 2 ≤
        (‖A‖ * ‖z₁.fst - z₂.fst‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsnd 2
    have hcs : 2 * ‖z₁.fst - z₂.fst‖ * ‖z₁.snd - z₂.snd‖ ≤
        ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z₁.fst - z₂.fst‖ - ‖z₁.snd - z₂.snd‖)]
    have hmul : 2 * L * ‖A‖ * ‖z₁.fst - z₂.fst‖ * ‖z₁.snd - z₂.snd‖ ≤
        L * ‖A‖ * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
      have hLA : 0 ≤ L * ‖A‖ := mul_nonneg hL (norm_nonneg A)
      nlinarith
    have hexp : (L * ‖z₁.fst - z₂.fst‖ + ‖A‖ * ‖z₁.snd - z₂.snd‖) ^ 2 +
        (‖A‖ * ‖z₁.fst - z₂.fst‖) ^ 2 ≤
        (L + ‖A‖) ^ 2 * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
      have ha : 0 ≤ L * ‖A‖ * ‖z₁.fst - z₂.fst‖ ^ 2 := by positivity
      have hb : 0 ≤ L * ‖A‖ * ‖z₁.snd - z₂.snd‖ ^ 2 := by positivity
      have hc : 0 ≤ L ^ 2 * ‖z₁.snd - z₂.snd‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖z₁.fst - z₂.fst‖, sq_nonneg ‖z₁.snd - z₂.snd‖]
    linarith
  have hL0 : 0 ≤ L + ‖A‖ := add_nonneg hL (norm_nonneg A)
  have hrhs0 : 0 ≤ (L + ‖A‖) * ‖z₁ - z₂‖ := mul_nonneg hL0 (norm_nonneg _)
  nlinarith [norm_nonneg (sharedConstraintPDMap F A b z₁ - sharedConstraintPDMap F A b z₂)]

/-- **Common KKT shadow-price interpretation of primal–dual VI solutions (`10.07`).**
Any solution `z* = (x*, μ*)` to `VI(sharedConstraintPDMap F A b, C ×₂ K)` satisfies joint primal
stationarity with common multiplier `μ*`, primal feasibility `A x* - b ∈ K°`, and complementarity
`⟪μ*, A x* - b⟫ = 0` when `K` is a convex cone; for equality constraints (`K = univ`), `A x* = b`.
-/
@[folklore, nolint taxonomy]
theorem sharedConstraint_pd_vi_implies_kkt {C : Set H} {K : Set Y} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) {zStar : SharedPD H Y}
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ μ ∈ K, c • μ ∈ K)
    (hadd : ∀ μ₁ ∈ K, ∀ μ₂ ∈ K, μ₁ + μ₂ ∈ K)
    (hvi : zStar ∈ sharedPDSet C K ∧
      ∀ z ∈ sharedPDSet C K, 0 ≤ ⟪sharedConstraintPDMap F A b zStar, z - zStar⟫_ℝ) :
    (∀ y ∈ C, 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, y - zStar.fst⟫_ℝ) ∧
    (∀ μ ∈ K, ⟪μ, A zStar.fst - b⟫_ℝ ≤ 0) ∧
    ⟪zStar.snd, A zStar.fst - b⟫_ℝ = 0 := by
  refine ⟨fun y hy ↦ ?_, fun μ hμ ↦ ?_, ?_⟩
  · have h := hvi.2 (WithLp.toLp 2 (y, zStar.snd)) ⟨hy, hvi.1.2⟩
    rw [WithLp.prod_inner_apply] at h
    change 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, y - zStar.fst⟫_ℝ +
      ⟪b - A zStar.fst, zStar.snd - zStar.snd⟫_ℝ at h
    simpa only [sub_self, inner_zero_right, add_zero] using h
  · have h2 := hvi.2 (WithLp.toLp 2 (zStar.fst, zStar.snd + μ))
      ⟨hvi.1.1, hadd _ hvi.1.2 _ hμ⟩
    rw [WithLp.prod_inner_apply] at h2
    change 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, zStar.fst - zStar.fst⟫_ℝ +
      ⟪b - A zStar.fst, (zStar.snd + μ) - zStar.snd⟫_ℝ at h2
    simp only [sub_self, inner_zero_right, zero_add, add_sub_cancel_left] at h2
    have he : ⟪μ, A zStar.fst - b⟫_ℝ = -⟪b - A zStar.fst, μ⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  · have h0 := hvi.2 (WithLp.toLp 2 (zStar.fst, 0))
      ⟨hvi.1.1, by simpa using hcone 0 le_rfl _ hvi.1.2⟩
    have h2 := hvi.2 (WithLp.toLp 2 (zStar.fst, (2 : ℝ) • zStar.snd))
      ⟨hvi.1.1, hcone 2 (by norm_num) _ hvi.1.2⟩
    rw [WithLp.prod_inner_apply] at h0 h2
    change 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, zStar.fst - zStar.fst⟫_ℝ +
      ⟪b - A zStar.fst, 0 - zStar.snd⟫_ℝ at h0
    change 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, zStar.fst - zStar.fst⟫_ℝ +
      ⟪b - A zStar.fst, (2 : ℝ) • zStar.snd - zStar.snd⟫_ℝ at h2
    simp only [sub_self, inner_zero_right, zero_add, zero_sub, inner_neg_right] at h0 h2
    have he : (2 : ℝ) • zStar.snd - zStar.snd = zStar.snd := by rw [two_smul]; abel
    rw [he] at h2
    have hrev : ⟪zStar.snd, A zStar.fst - b⟫_ℝ = -⟪b - A zStar.fst, zStar.snd⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith

/-- One Korpelevich primal–dual extragradient step on `S` for operator `G` and step size `α`. -/
noncomputable def sharedPDExtragradientStep (S : Set (SharedPD H Y))
    (G : SharedPD H Y → SharedPD H Y) (α : ℝ) (z : SharedPD H Y) :
    SharedPD H Y × SharedPD H Y :=
  let y := metricProjection S (z - α • G z)
  (y, metricProjection S (z - α • G y))

/-- Primal–dual extragradient sequence `(z_k, y_k)` starting at `z₀`. -/
noncomputable def sharedPDExtragradientSeq (S : Set (SharedPD H Y))
    (G : SharedPD H Y → SharedPD H Y) (α : ℝ) (z₀ : SharedPD H Y) (k : ℕ) : SharedPD H Y :=
  (fun z ↦ (sharedPDExtragradientStep S G α z).2)^[k] z₀

/-- Extrapolated primal–dual sequence `y_k = P_S(z_k - α G z_k)`. -/
noncomputable def sharedPDExtragradientMid (S : Set (SharedPD H Y))
    (G : SharedPD H Y → SharedPD H Y) (α : ℝ) (z₀ : SharedPD H Y) (k : ℕ) : SharedPD H Y :=
  (sharedPDExtragradientStep S G α (sharedPDExtragradientSeq S G α z₀ k)).1

/-- **Master one-step Korpelevich inequality on arbitrary complete real Hilbert spaces.** -/
@[folklore, nolint taxonomy]
theorem sharedConstraint_pd_extragradient_master {S : Set (SharedPD H Y)}
    {G : SharedPD H Y → SharedPD H Y} {α L : ℝ} {z₀ z : SharedPD H Y}
    (hSne : S.Nonempty) (hSclosed : IsClosed S) (hSconv : Convex ℝ S)
    (hα : 0 < α) (_hL : 0 ≤ L)
    (hLip : ∀ u ∈ S, ∀ v ∈ S, ‖G u - G v‖ ≤ L * ‖u - v‖)
    (hz₀ : z₀ ∈ S) (hz : z ∈ S) (k : ℕ) :
    let zk := sharedPDExtragradientSeq S G α z₀ k
    let yk := sharedPDExtragradientMid S G α z₀ k
    let znext := sharedPDExtragradientSeq S G α z₀ (k + 1)
    2 * α * ⟪G yk, yk - z⟫_ℝ + (1 - α ^ 2 * L ^ 2) * ‖yk - zk‖ ^ 2 ≤
      ‖zk - z‖ ^ 2 - ‖znext - z‖ ^ 2 := by
  intro zk yk znext
  have hP := isMetricProjection_metricProjection hSne hSclosed.isComplete hSconv
  have hzk_mem : zk ∈ S := by
    change sharedPDExtragradientSeq S G α z₀ k ∈ S
    induction k with
    | zero => exact hz₀
    | succ k _ => rw [sharedPDExtragradientSeq, Function.iterate_succ_apply']; exact (hP _).1
  have hyk_mem : yk ∈ S := (hP _).1
  have hzn_eq : znext = metricProjection S (zk - α • G yk) := by
    dsimp only [znext, sharedPDExtragradientSeq]
    rw [Function.iterate_succ_apply']; rfl
  have hzn_mem : znext ∈ S := hzn_eq ▸ (hP _).1
  have h1 := (hP (zk - α • G yk)).2 hz
  have h2 := (hP (zk - α • G zk)).2 hzn_mem
  rw [← hzn_eq] at h1
  change ⟪zk - α • G yk - znext, z - znext⟫_ℝ ≤ 0 at h1
  change ⟪zk - α • G zk - yk, znext - yk⟫_ℝ ≤ 0 at h2
  have ha : 2 * α * ⟪G yk, znext - z⟫_ℝ ≤ ‖zk - z‖ ^ 2 - ‖znext - z‖ ^ 2 - ‖zk - znext‖ ^ 2 := by
    have he1 : ⟪zk - α • G yk - znext, z - znext⟫_ℝ =
        ⟪zk - znext, z - znext⟫_ℝ + α * ⟪G yk, znext - z⟫_ℝ := by
      have : zk - α • G yk - znext = (zk - znext) - α • G yk := by abel
      rw [this, inner_sub_left, real_inner_smul_left]
      have hneg : ⟪G yk, z - znext⟫_ℝ = -⟪G yk, znext - z⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [hneg]; ring
    have he2 : ‖zk - z‖ ^ 2 = ‖zk - znext‖ ^ 2 + ‖znext - z‖ ^ 2 -
        2 * ⟪zk - znext, z - znext⟫_ℝ := by
      have : zk - z = (zk - znext) - (z - znext) := by abel
      rw [this, norm_sub_sq_real, norm_sub_rev z znext]
      ring
    linarith
  have hb : 2 * α * ⟪G yk, yk - znext⟫_ℝ ≤
      2 * α * L * ‖yk - zk‖ * ‖yk - znext‖ + 2 * ⟪zk - yk, yk - znext⟫_ℝ := by
    have he1 : ⟪zk - α • G zk - yk, znext - yk⟫_ℝ =
        -(⟪zk - yk, yk - znext⟫_ℝ) + α * ⟪G zk, yk - znext⟫_ℝ := by
      have : zk - α • G zk - yk = (zk - yk) - α • G zk := by abel
      rw [this, inner_sub_left, real_inner_smul_left]
      have hr1 : ⟪zk - yk, znext - yk⟫_ℝ = -⟪zk - yk, yk - znext⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hr2 : ⟪G zk, znext - yk⟫_ℝ = -⟪G zk, yk - znext⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [hr1, hr2]; ring
    have hsplit : ⟪G yk, yk - znext⟫_ℝ =
        ⟪G yk - G zk, yk - znext⟫_ℝ + ⟪G zk, yk - znext⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hcs : ⟪G yk - G zk, yk - znext⟫_ℝ ≤ L * ‖yk - zk‖ * ‖yk - znext‖ :=
      (real_inner_le_norm _ _).trans (by gcongr; exact hLip yk hyk_mem zk hzk_mem)
    nlinarith
  have hnorm : ‖zk - znext‖ ^ 2 =
      ‖yk - zk‖ ^ 2 + ‖yk - znext‖ ^ 2 + 2 * ⟪zk - yk, yk - znext⟫_ℝ := by
    have he : zk - znext = (zk - yk) + (yk - znext) := by abel
    rw [he, norm_add_sq_real, norm_sub_rev zk yk]
    ring
  have hsum : ⟪G yk, yk - z⟫_ℝ = ⟪G yk, yk - znext⟫_ℝ + ⟪G yk, znext - z⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hsum2 : 2 * α * ⟪G yk, yk - z⟫_ℝ =
      2 * α * ⟪G yk, yk - znext⟫_ℝ + 2 * α * ⟪G yk, znext - z⟫_ℝ := by
    rw [hsum]; ring
  have hamgm : 2 * (α * L * ‖yk - zk‖) * ‖yk - znext‖ ≤
      α ^ 2 * L ^ 2 * ‖yk - zk‖ ^ 2 + ‖yk - znext‖ ^ 2 := by
    nlinarith [sq_nonneg (α * L * ‖yk - zk‖ - ‖yk - znext‖)]
  linarith

/-- **Fejér monotonicity of shared-constraint primal–dual extragradient (`10.07`,
[facchinei2007]).** Holds for merely monotone (non-Rosen) games on arbitrary complete real Hilbert
spaces `H, Y` for any step size `0 < α < 1 / (L + ‖A‖)`. This differs from [facchinei2007] by
proving exact Fejér descent on arbitrary complete real Hilbert spaces without diagonal strict
concavity. -/
@[main_result, convergence (problem := monotone) (algorithm := extragradient) (mode := lastIterate),
  cite facchinei2007 "Section 6, primal-dual extragradient Fejér descent" (relation := adapted)]
theorem sharedConstraint_pd_extragradient_fejer {C : Set H} {K : Set Y} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) {α L : ℝ} {z₀ zStar : SharedPD H Y}
    (_hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (_hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hα : 0 < α) (hL : 0 ≤ L) (_hαL : α * (L + ‖A‖) ≤ 1)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hz₀ : z₀ ∈ sharedPDSet C K)
    (hvi : zStar ∈ sharedPDSet C K ∧
      ∀ z ∈ sharedPDSet C K, 0 ≤ ⟪sharedConstraintPDMap F A b zStar, z - zStar⟫_ℝ)
    (k : ℕ) :
    let S := sharedPDSet C K
    let G := sharedConstraintPDMap F A b
    let zk := sharedPDExtragradientSeq S G α z₀ k
    let yk := sharedPDExtragradientMid S G α z₀ k
    let znext := sharedPDExtragradientSeq S G α z₀ (k + 1)
    ‖znext - zStar‖ ^ 2 ≤ ‖zk - zStar‖ ^ 2 - (1 - α ^ 2 * (L + ‖A‖) ^ 2) * ‖yk - zk‖ ^ 2 := by
  intro S G zk yk znext
  have hSne : S.Nonempty := ⟨z₀, hz₀⟩
  have hSclosed : IsClosed S :=
    (hCclosed.preimage (@WithLp.continuous_fst 2 H Y _ _)).inter
      (hKclosed.preimage (@WithLp.continuous_snd 2 H Y _ _))
  have hSconv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦
    ⟨hCconv hu.1 hv.1 ha hb hab, hKconv hu.2 hv.2 ha hb hab⟩
  have hGlip := lipschitzOn_sharedConstraintPDMap (K := K) A b hL hLip
  have hm := sharedConstraint_pd_extragradient_master hSne hSclosed hSconv hα (by positivity) hGlip
    hz₀ hvi.1 k
  have hP := isMetricProjection_metricProjection hSne hSclosed.isComplete hSconv
  have hyk_mem : yk ∈ S := (hP _).1
  have hGmono := isMonotoneOn_sharedConstraintPDMap (K := K) A b hmono yk hyk_mem zStar hvi.1
  have hGz : 0 ≤ ⟪G zStar, yk - zStar⟫_ℝ := hvi.2 yk hyk_mem
  have hGy : 0 ≤ ⟪G yk, yk - zStar⟫_ℝ := by
    have : ⟪G yk - G zStar, yk - zStar⟫_ℝ =
        ⟪G yk, yk - zStar⟫_ℝ - ⟪G zStar, yk - zStar⟫_ℝ := inner_sub_left _ _ _
    linarith
  nlinarith

/-- **`O(1/N)` best-iterate squared-residual rate for shared-constraint primal–dual extragradient
(`10.07`, [facchinei2007]).** This differs from [facchinei2007] by proving the explicit finite-time
rate on arbitrary complete real Hilbert spaces for merely monotone games. -/
@[main_result, convergence (problem := monotone) (algorithm := extragradient) (mode := bestIterate)
    (rate := "O(1/N)"),
  cite facchinei2007 "Section 6, primal-dual extragradient residual rate" (relation := adapted)]
theorem sharedConstraint_pd_extragradient_residual_rate {C : Set H} {K : Set Y} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) {α L : ℝ} {z₀ zStar : SharedPD H Y} {N : ℕ}
    (hN : 0 < N)
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hα : 0 < α) (hL : 0 ≤ L) (hαL : α * (L + ‖A‖) < 1)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hz₀ : z₀ ∈ sharedPDSet C K)
    (hvi : zStar ∈ sharedPDSet C K ∧
      ∀ z ∈ sharedPDSet C K, 0 ≤ ⟪sharedConstraintPDMap F A b zStar, z - zStar⟫_ℝ) :
    let S := sharedPDSet C K
    let G := sharedConstraintPDMap F A b
    ∃ k < N, ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2 ≤
      ‖z₀ - zStar‖ ^ 2 / ((1 - α ^ 2 * (L + ‖A‖) ^ 2) * (N : ℝ)) := by
  intro S G
  have hcoef : 0 < 1 - α ^ 2 * (L + ‖A‖) ^ 2 := by
    have : (α * (L + ‖A‖)) ^ 2 < 1 := by
      nlinarith [mul_nonneg hα.le (add_nonneg hL (norm_nonneg A))]
    nlinarith
  have hstep : ∀ k, (1 - α ^ 2 * (L + ‖A‖) ^ 2) *
      ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2 ≤
      ‖sharedPDExtragradientSeq S G α z₀ k - zStar‖ ^ 2 -
        ‖sharedPDExtragradientSeq S G α z₀ (k + 1) - zStar‖ ^ 2 := fun k ↦ by
    have hf := sharedConstraint_pd_extragradient_fejer A b hCne hCclosed hCconv hKne hKclosed hKconv
      hα hL hαL.le hmono hLip hz₀ hvi k
    linarith
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 - α ^ 2 * (L + ‖A‖) ^ 2) *
      ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2 ≤
      ‖z₀ - zStar‖ ^ 2 - ‖sharedPDExtragradientSeq S G α z₀ n - zStar‖ ^ 2 := by
    intro n; induction n with
    | zero => simp [sharedPDExtragradientSeq]
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep n]
  have hsum : ∑ k ∈ Finset.range N,
      ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2 ≤
      ‖z₀ - zStar‖ ^ 2 / (1 - α ^ 2 * (L + ‖A‖) ^ 2) := by
    rw [le_div_iff₀' hcoef, Finset.mul_sum]
    linarith [htel N, sq_nonneg ‖sharedPDExtragradientSeq S G α z₀ N - zStar‖]
  by_contra hno; push Not at hno
  have hgt : ∑ k ∈ Finset.range N,
      ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2 >
      (N : ℝ) * (‖z₀ - zStar‖ ^ 2 / ((1 - α ^ 2 * (L + ‖A‖) ^ 2) * (N : ℝ))) := by
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne')
      fun k hk ↦ hno k (Finset.mem_range.mp hk)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlt
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have heq : (N : ℝ) * (‖z₀ - zStar‖ ^ 2 / ((1 - α ^ 2 * (L + ‖A‖) ^ 2) * (N : ℝ))) =
      ‖z₀ - zStar‖ ^ 2 / (1 - α ^ 2 * (L + ‖A‖) ^ 2) := by field_simp
  linarith

/-- **Ergodic `O(1/N)` primal–dual gap for shared-constraint extragradient (`10.07`,
[facchinei2007]).** For any reference pair `z = (x, μ) ∈ C ×₂ K`, the averaged extrapolated
iterate `bar_y_N = (1/N) ∑_{k<N} y_k` satisfies `⟪G z, bar_y_N - z⟫ ≤ ‖z₀ - z‖² / (2αN)`. This
differs from [facchinei2007] by proving the ergodic gap bound in arbitrary complete real Hilbert
spaces without diagonal strict concavity. -/
@[main_result, convergence (problem := monotone) (algorithm := extragradient) (mode := ergodic)
    (rate := "O(1/N)"),
  cite facchinei2007 "Section 6, ergodic primal-dual gap rate" (relation := adapted)]
theorem sharedConstraint_pd_extragradient_ergodic_gap {C : Set H} {K : Set Y} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) {α L : ℝ} {z₀ z : SharedPD H Y} {N : ℕ}
    (hN : 0 < N)
    (_hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (_hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hα : 0 < α) (hL : 0 ≤ L) (hαL : α * (L + ‖A‖) ≤ 1)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hz₀ : z₀ ∈ sharedPDSet C K) (hz : z ∈ sharedPDSet C K) :
    let S := sharedPDSet C K
    let G := sharedConstraintPDMap F A b
    let yAvg := (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, sharedPDExtragradientMid S G α z₀ k
    ⟪G z, yAvg - z⟫_ℝ ≤ ‖z₀ - z‖ ^ 2 / (2 * α * (N : ℝ)) := by
  intro S G yAvg
  have hSne : S.Nonempty := ⟨z₀, hz₀⟩
  have hSclosed : IsClosed S :=
    (hCclosed.preimage (@WithLp.continuous_fst 2 H Y _ _)).inter
      (hKclosed.preimage (@WithLp.continuous_snd 2 H Y _ _))
  have hSconv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦
    ⟨hCconv hu.1 hv.1 ha hb hab, hKconv hu.2 hv.2 ha hb hab⟩
  have hGlip := lipschitzOn_sharedConstraintPDMap (K := K) A b hL hLip
  have hP := isMetricProjection_metricProjection hSne hSclosed.isComplete hSconv
  have hcoef : 0 ≤ 1 - α ^ 2 * (L + ‖A‖) ^ 2 := by
    have : (α * (L + ‖A‖)) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hα.le (add_nonneg hL (norm_nonneg A))]
    nlinarith
  have hstep : ∀ k, 2 * α * ⟪G z, sharedPDExtragradientMid S G α z₀ k - z⟫_ℝ ≤
      ‖sharedPDExtragradientSeq S G α z₀ k - z‖ ^ 2 -
        ‖sharedPDExtragradientSeq S G α z₀ (k + 1) - z‖ ^ 2 := by
    intro k
    have hm := sharedConstraint_pd_extragradient_master hSne hSclosed hSconv hα (by positivity)
      hGlip hz₀ hz k
    have hGmono := isMonotoneOn_sharedConstraintPDMap (K := K) A b hmono
      (sharedPDExtragradientMid S G α z₀ k) (hP _).1 z hz
    have hle : ⟪G z, sharedPDExtragradientMid S G α z₀ k - z⟫_ℝ ≤
        ⟪G (sharedPDExtragradientMid S G α z₀ k), sharedPDExtragradientMid S G α z₀ k - z⟫_ℝ := by
      rw [inner_sub_left] at hGmono; linarith
    nlinarith [sq_nonneg ‖sharedPDExtragradientMid S G α z₀ k -
      sharedPDExtragradientSeq S G α z₀ k‖]
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      2 * α * ⟪G z, sharedPDExtragradientMid S G α z₀ k - z⟫_ℝ ≤
      ‖z₀ - z‖ ^ 2 - ‖sharedPDExtragradientSeq S G α z₀ n - z‖ ^ 2 := by
    intro n; induction n with
    | zero => simp [sharedPDExtragradientSeq]
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep n]
  have hsum : 2 * α * ∑ k ∈ Finset.range N, ⟪G z, sharedPDExtragradientMid S G α z₀ k - z⟫_ℝ ≤
      ‖z₀ - z‖ ^ 2 := by
    rw [Finset.mul_sum]; linarith [htel N, sq_nonneg ‖sharedPDExtragradientSeq S G α z₀ N - z‖]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have havg_sub : yAvg - z = (N : ℝ)⁻¹ •
      ∑ k ∈ Finset.range N, (sharedPDExtragradientMid S G α z₀ k - z) := by
    dsimp only [yAvg]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hNr.ne', one_smul]
  rw [havg_sub, real_inner_smul_right, inner_sum, le_div_iff₀ (by positivity)]
  have hfin : (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ⟪G z, sharedPDExtragradientMid S G α z₀ k - z⟫_ℝ) *
      (2 * α * (N : ℝ)) =
      2 * α * ∑ k ∈ Finset.range N, ⟪G z, sharedPDExtragradientMid S G α z₀ k - z⟫_ℝ := by
    field_simp
  linarith

/-- **Explicit `O(1/N)` primal feasibility violation for shared linear equality constraints
(`10.07`, [facchinei2007]).** Setting `K = Set.univ` for `A x = b`, the averaged primal iterate
`bar_x_N` satisfies `‖A bar_x_N - b‖ ≤ (‖x₀ - x*‖² + (‖μ₀ - μ*‖ + 1)²) / (2 * α * N)`. This
differs from [facchinei2007] by proving the explicit equality-constraint feasibility rate in
arbitrary complete real Hilbert spaces. -/
@[main_result, convergence (problem := monotone) (algorithm := extragradient) (mode := ergodic)
    (rate := "O(1/N)"),
  cite facchinei2007 "Section 6, ergodic feasibility violation rate" (relation := adapted)]
theorem sharedConstraint_pd_extragradient_eq_feasibility_rate {C : Set H} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) {α L : ℝ} {z₀ zStar : SharedPD H Y} {N : ℕ}
    (hN : 0 < N)
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hα : 0 < α) (hL : 0 ≤ L) (hαL : α * (L + ‖A‖) ≤ 1)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hz₀ : z₀ ∈ sharedPDSet C Set.univ)
    (hvi : zStar ∈ sharedPDSet C Set.univ ∧
      ∀ z ∈ sharedPDSet C Set.univ, 0 ≤ ⟪sharedConstraintPDMap F A b zStar, z - zStar⟫_ℝ) :
    let S := sharedPDSet C (Set.univ : Set Y)
    let G := sharedConstraintPDMap F A b
    let yAvg := (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, sharedPDExtragradientMid S G α z₀ k
    ‖A yAvg.fst - b‖ ≤
      (‖z₀.fst - zStar.fst‖ ^ 2 + (‖z₀.snd - zStar.snd‖ + 1) ^ 2) / (2 * α * (N : ℝ)) := by
  intro S G yAvg
  by_cases h0 : ‖A yAvg.fst - b‖ = 0
  · rw [h0]; positivity
  have hpos : 0 < ‖A yAvg.fst - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hfeas : A zStar.fst = b := by
    let r := b - A zStar.fst
    have h := hvi.2 (WithLp.toLp 2 (zStar.fst, zStar.snd - r)) ⟨hvi.1.1, mem_univ _⟩
    rw [WithLp.prod_inner_apply] at h
    change 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, zStar.fst - zStar.fst⟫_ℝ +
      ⟪b - A zStar.fst, (zStar.snd - r) - zStar.snd⟫_ℝ at h
    simp only [sub_self, inner_zero_right, zero_add, sub_sub_cancel_left, inner_neg_right] at h
    have hr0 : ‖r‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg r]))).symm
  let d : Y := ‖A yAvg.fst - b‖⁻¹ • (A yAvg.fst - b)
  have hd_norm : ‖d‖ = 1 := by
    dsimp only [d]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  let zTest : SharedPD H Y := WithLp.toLp 2 (zStar.fst, zStar.snd + d)
  have hzTest : zTest ∈ S := ⟨hvi.1.1, mem_univ _⟩
  have hgap := sharedConstraint_pd_extragradient_ergodic_gap A b hN hCne hCclosed hCconv
    ⟨0, mem_univ _⟩ isClosed_univ convex_univ hα hL hαL hmono hLip hz₀ hzTest
  have hprimal : 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, yAvg.fst - zStar.fst⟫_ℝ := by
    have hP := isMetricProjection_metricProjection ⟨z₀, hz₀⟩
      ((hCclosed.preimage (@WithLp.continuous_fst 2 H Y _ _)).inter
        (isClosed_univ.preimage (@WithLp.continuous_snd 2 H Y _ _))).isComplete
      (fun u hu v hv a b ha hb hab ↦ ⟨hCconv hu.1 hv.1 ha hb hab, mem_univ _⟩)
    have havg_mem : yAvg ∈ S := by
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      refine ⟨?_, mem_univ _⟩
      have he : yAvg.fst = ∑ k ∈ Finset.range N, (N : ℝ)⁻¹ •
          (sharedPDExtragradientMid S G α z₀ k).fst := by
        dsimp only [yAvg]
        have hf : ∀ m : ℕ, (∑ k ∈ Finset.range m, sharedPDExtragradientMid S G α z₀ k).fst =
            ∑ k ∈ Finset.range m, (sharedPDExtragradientMid S G α z₀ k).fst := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact congrArg (· + _) ih
        change (N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, sharedPDExtragradientMid S G α z₀ k).fst = _
        rw [hf N, Finset.smul_sum]
      rw [he]
      exact hCconv.sum_mem (fun _ _ ↦ by positivity)
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNr.ne'])
        (fun k _ ↦ (hP _).1.1)
    have h := hvi.2 (WithLp.toLp 2 (yAvg.fst, zStar.snd)) ⟨havg_mem.1, mem_univ _⟩
    rw [WithLp.prod_inner_apply] at h
    change 0 ≤ ⟪F zStar.fst + A.adjoint zStar.snd, yAvg.fst - zStar.fst⟫_ℝ +
      ⟪b - A zStar.fst, zStar.snd - zStar.snd⟫_ℝ at h
    simpa only [sub_self, inner_zero_right, add_zero] using h
  have hlhs : ‖A yAvg.fst - b‖ ≤ ⟪G zTest, yAvg - zTest⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    change ‖A yAvg.fst - b‖ ≤
      ⟪F zStar.fst + A.adjoint (zStar.snd + d), yAvg.fst - zStar.fst⟫_ℝ +
        ⟪b - A zStar.fst, yAvg.snd - (zStar.snd + d)⟫_ℝ
    simp only [hfeas, sub_self, inner_zero_left, add_zero, map_add]
    have hre : ⟪F zStar.fst + (A.adjoint zStar.snd + A.adjoint d), yAvg.fst - zStar.fst⟫_ℝ =
        ⟪F zStar.fst + A.adjoint zStar.snd, yAvg.fst - zStar.fst⟫_ℝ +
          ⟪d, A yAvg.fst - b⟫_ℝ := by
      have he1 : F zStar.fst + (A.adjoint zStar.snd + A.adjoint d) =
          (F zStar.fst + A.adjoint zStar.snd) + A.adjoint d := by abel
      rw [he1, inner_add_left, ContinuousLinearMap.adjoint_inner_left, map_sub, hfeas]
    have hd_ip : ⟪d, A yAvg.fst - b⟫_ℝ = ‖A yAvg.fst - b‖ := by
      dsimp only [d]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [hre, hd_ip]; linarith
  have hrhs : ‖z₀ - zTest‖ ^ 2 ≤
      ‖z₀.fst - zStar.fst‖ ^ 2 + (‖z₀.snd - zStar.snd‖ + 1) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z₀.fst - zStar.fst‖ ^ 2 + ‖z₀.snd - (zStar.snd + d)‖ ^ 2 ≤ _
    have hsnd : ‖z₀.snd - (zStar.snd + d)‖ ≤ ‖z₀.snd - zStar.snd‖ + 1 := by
      have he : z₀.snd - (zStar.snd + d) = (z₀.snd - zStar.snd) - d := by abel
      rw [he]; exact (norm_sub_le _ _).trans (by rw [hd_norm])
    have hsnd2 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
    linarith
  exact hlhs.trans (hgap.trans (div_le_div_of_nonneg_right hrhs (by positivity)))

/-- **Weak convergence of shared-constraint primal–dual extragradient (`10.07`,
[facchinei2007]).** On arbitrary complete real Hilbert spaces `H, Y` (no finite dimension, no
Rosen diagonal strict concavity, no strong monotonicity), for `0 < α < 1 / (L + ‖A‖)`, the
extragradient sequence `z_k = (x_k, μ_k)` converges **weakly** to a solution `z* = (x*, μ*)` of the
shared-constraint primal–dual VI. This differs from [facchinei2007] by proving weak convergence in
arbitrary infinite-dimensional Hilbert spaces via Opial's lemma and Minty equivalence. -/
@[main_result, convergence (problem := monotone) (algorithm := extragradient) (mode := lastIterate),
  cite facchinei2007 "Section 6, primal-dual extragradient weak convergence" (relation := adapted)]
theorem sharedConstraint_pd_extragradient_weak_convergence {C : Set H} {K : Set Y} {F : H → H}
    (A : H →L[ℝ] Y) (b : Y) {α L : ℝ} {z₀ : SharedPD H Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hα : 0 < α) (hL : 0 ≤ L) (hαL : α * (L + ‖A‖) < 1)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hz₀ : z₀ ∈ sharedPDSet C K)
    (hSolNe : ∃ zStar ∈ sharedPDSet C K,
      ∀ z ∈ sharedPDSet C K, 0 ≤ ⟪sharedConstraintPDMap F A b zStar, z - zStar⟫_ℝ) :
    let S := sharedPDSet C K
    let G := sharedConstraintPDMap F A b
    ∃ zStar ∈ S, (∀ z ∈ S, 0 ≤ ⟪G zStar, z - zStar⟫_ℝ) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (SharedPD H Y) (sharedPDExtragradientSeq S G α z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (SharedPD H Y) zStar)) := by
  intro S G
  let Sol : Set (SharedPD H Y) := {z | z ∈ S ∧ ∀ u ∈ S, 0 ≤ ⟪G z, u - z⟫_ℝ}
  have hSclosed : IsClosed S :=
    (hCclosed.preimage (@WithLp.continuous_fst 2 H Y _ _)).inter
      (hKclosed.preimage (@WithLp.continuous_snd 2 H Y _ _))
  have hSconv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦
    ⟨hCconv hu.1 hv.1 ha hb hab, hKconv hu.2 hv.2 ha hb hab⟩
  have hGlip := lipschitzOn_sharedConstraintPDMap (K := K) A b hL hLip
  have hGmono := isMonotoneOn_sharedConstraintPDMap (K := K) A b hmono
  have hcoef : 0 < 1 - α ^ 2 * (L + ‖A‖) ^ 2 := by
    have : (α * (L + ‖A‖)) ^ 2 < 1 := by
      nlinarith [mul_nonneg hα.le (add_nonneg hL (norm_nonneg A))]
    nlinarith
  have hfejer : FejerMonotone (sharedPDExtragradientSeq S G α z₀) Sol := fun z hz k ↦ by
    have hf := sharedConstraint_pd_extragradient_fejer A b hCne hCclosed hCconv hKne hKclosed hKconv
      hα hL hαL.le hmono hLip hz₀ hz k
    have hsq : ‖sharedPDExtragradientSeq S G α z₀ (k + 1) - z‖ ^ 2 ≤
        ‖sharedPDExtragradientSeq S G α z₀ k - z‖ ^ 2 := by
      nlinarith [sq_nonneg ‖sharedPDExtragradientMid S G α z₀ k -
        sharedPDExtragradientSeq S G α z₀ k‖]
    nlinarith [norm_nonneg (sharedPDExtragradientSeq S G α z₀ (k + 1) - z),
      norm_nonneg (sharedPDExtragradientSeq S G α z₀ k - z)]
  obtain ⟨zref, hzref⟩ := hSolNe
  have hres_zero : Tendsto
      (fun k ↦ ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖)
      atTop (𝓝 0) := by
    have hsum : ∀ n, ∑ k ∈ Finset.range n,
        ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2 ≤
        ‖z₀ - zref‖ ^ 2 / (1 - α ^ 2 * (L + ‖A‖) ^ 2) := by
      intro n
      rw [le_div_iff₀' hcoef, Finset.mul_sum]
      have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 - α ^ 2 * (L + ‖A‖) ^ 2) *
          ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2 ≤
          ‖z₀ - zref‖ ^ 2 - ‖sharedPDExtragradientSeq S G α z₀ m - zref‖ ^ 2 := by
        intro m; induction m with
        | zero => simp [sharedPDExtragradientSeq]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hf := sharedConstraint_pd_extragradient_fejer A b hCne hCclosed hCconv hKne
            hKclosed hKconv hα hL hαL.le hmono hLip hz₀ hzref m
          linarith
      linarith [htel n, sq_nonneg ‖sharedPDExtragradientSeq S G α z₀ n - zref‖]
    have hsumm : Summable
        (fun k ↦ ‖sharedPDExtragradientMid S G α z₀ k - sharedPDExtragradientSeq S G α z₀ k‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum
    have hsq := hsumm.tendsto_atTop_zero
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have hP := isMetricProjection_metricProjection ⟨z₀, hz₀⟩ hSclosed.isComplete hSconv
  have hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : SharedPD H Y,
      Tendsto (fun k ↦ toWeakSpace ℝ (SharedPD H Y) (sharedPDExtragradientSeq S G α z₀ (φ k)))
        atTop (𝓝 (toWeakSpace ℝ (SharedPD H Y) p)) → p ∈ Sol := by
    intro φ hφ p hp
    have hmem_z : ∀ k, sharedPDExtragradientSeq S G α z₀ k ∈ S := fun k ↦ by
      induction k with
      | zero => exact hz₀
      | succ k _ => rw [sharedPDExtragradientSeq, Function.iterate_succ_apply']; exact (hP _).1
    have hpS : p ∈ S := hSconv.mem_of_tendsto_toWeakSpace hSclosed
      (Eventually.of_forall fun k ↦ hmem_z (φ k)) hp
    -- Minty pass-through: for every `u ∈ S`, `0 ≤ ⟪G u, u - p⟫_ℝ`
    have hminty : ∀ u ∈ S, 0 ≤ ⟪G u, u - p⟫_ℝ := by
      intro u hu
      have hy_weak : Tendsto
          (fun k ↦ toWeakSpace ℝ (SharedPD H Y) (sharedPDExtragradientMid S G α z₀ (φ k)))
          atTop (𝓝 (toWeakSpace ℝ (SharedPD H Y) p)) := by
        rw [tendsto_toWeakSpace_iff_forall_tendsto_inner] at hp ⊢
        intro v
        have hdiff : Tendsto (fun k ↦ ⟪sharedPDExtragradientMid S G α z₀ (φ k) -
            sharedPDExtragradientSeq S G α z₀ (φ k), v⟫_ℝ) atTop (𝓝 0) :=
          squeeze_zero_norm (fun k ↦ (abs_real_inner_le_norm _ _))
            (by
              have hmul : Tendsto (fun k ↦
                  ‖sharedPDExtragradientMid S G α z₀ (φ k) -
                    sharedPDExtragradientSeq S G α z₀ (φ k)‖ * ‖v‖) atTop (𝓝 (0 * ‖v‖)) :=
                (hres_zero.comp hφ.tendsto_atTop).mul_const ‖v‖
              simpa only [zero_mul] using hmul)
        have hadd := hdiff.add (hp v)
        simpa only [inner_sub_left, sub_add_cancel, zero_add] using hadd
      have hGu_lim : Tendsto (fun k ↦ ⟪G u, u - sharedPDExtragradientMid S G α z₀ (φ k)⟫_ℝ)
          atTop (𝓝 ⟪G u, u - p⟫_ℝ) := by
        have h1 := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hy_weak (G u)
        have h2 : Tendsto (fun k ↦ ⟪G u, sharedPDExtragradientMid S G α z₀ (φ k)⟫_ℝ)
            atTop (𝓝 ⟪G u, p⟫_ℝ) := by
          simpa only [real_inner_comm] using h1
        simpa only [inner_sub_right] using tendsto_const_nhds.sub h2
      have hstep_lb : ∀ k, -(1 + α * (L + ‖A‖)) *
          ‖sharedPDExtragradientMid S G α z₀ (φ k) - sharedPDExtragradientSeq S G α z₀ (φ k)‖ *
          ‖u - sharedPDExtragradientMid S G α z₀ (φ k)‖ ≤
          α * ⟪G u, u - sharedPDExtragradientMid S G α z₀ (φ k)⟫_ℝ := by
        intro k
        let zk := sharedPDExtragradientSeq S G α z₀ (φ k)
        let yk := sharedPDExtragradientMid S G α z₀ (φ k)
        have hpr := (hP (zk - α • G zk)).2 hu
        change ⟪zk - α • G zk - yk, u - yk⟫_ℝ ≤ 0 at hpr
        have h1 : α * ⟪G zk, u - yk⟫_ℝ ≥ ⟪zk - yk, u - yk⟫_ℝ := by
          have : zk - α • G zk - yk = (zk - yk) - α • G zk := by abel
          rw [this, inner_sub_left, real_inner_smul_left] at hpr; linarith
        have hm := hGmono u hu yk (hP _).1
        have h2 : ⟪G u, u - yk⟫_ℝ ≥ ⟪G yk, u - yk⟫_ℝ := by
          rw [inner_sub_left] at hm; linarith
        have h3 : ⟪G yk - G zk, u - yk⟫_ℝ ≥ -((L + ‖A‖) * ‖yk - zk‖ * ‖u - yk‖) := by
          have hcs := abs_real_inner_le_norm (G yk - G zk) (u - yk)
          have hlb := (abs_le.mp hcs).1
          have hg := hGlip yk (hP _).1 zk (hmem_z (φ k))
          nlinarith [norm_nonneg (u - yk)]
        have h4 : ⟪zk - yk, u - yk⟫_ℝ ≥ -(‖yk - zk‖ * ‖u - yk‖) := by
          have hcs := abs_real_inner_le_norm (zk - yk) (u - yk)
          have hlb := (abs_le.mp hcs).1
          rw [norm_sub_rev zk yk] at hlb
          linarith
        have hsplit : ⟪G yk, u - yk⟫_ℝ = ⟪G yk - G zk, u - yk⟫_ℝ + ⟪G zk, u - yk⟫_ℝ := by
          rw [inner_sub_left]; ring
        nlinarith
      have hbd : ∀ k, ‖u - sharedPDExtragradientMid S G α z₀ (φ k)‖ ≤
          ‖u - zref‖ + ‖z₀ - zref‖ +
            ‖sharedPDExtragradientMid S G α z₀ (φ k) -
              sharedPDExtragradientSeq S G α z₀ (φ k)‖ := by
        intro k
        have he : u - sharedPDExtragradientMid S G α z₀ (φ k) =
            (u - zref) + (zref - sharedPDExtragradientSeq S G α z₀ (φ k)) -
            (sharedPDExtragradientMid S G α z₀ (φ k) -
              sharedPDExtragradientSeq S G α z₀ (φ k)) :=
          by abel
        rw [he]
        have hf := hfejer.antitone_norm_sub hzref (Nat.zero_le (φ k))
        have hsub : ‖zref - sharedPDExtragradientSeq S G α z₀ (φ k)‖ ≤ ‖z₀ - zref‖ := by
          rwa [norm_sub_rev]
        calc ‖(u - zref) + (zref - sharedPDExtragradientSeq S G α z₀ (φ k)) -
              (sharedPDExtragradientMid S G α z₀ (φ k) - sharedPDExtragradientSeq S G α z₀ (φ k))‖
          _ ≤ ‖(u - zref) + (zref - sharedPDExtragradientSeq S G α z₀ (φ k))‖ +
                ‖sharedPDExtragradientMid S G α z₀ (φ k) -
                  sharedPDExtragradientSeq S G α z₀ (φ k)‖ := norm_sub_le _ _
          _ ≤ ‖u - zref‖ + ‖zref - sharedPDExtragradientSeq S G α z₀ (φ k)‖ +
                ‖sharedPDExtragradientMid S G α z₀ (φ k) -
                  sharedPDExtragradientSeq S G α z₀ (φ k)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ _ := by linarith
      have hlhs_zero : Tendsto (fun k ↦ -(1 + α * (L + ‖A‖)) *
          ‖sharedPDExtragradientMid S G α z₀ (φ k) - sharedPDExtragradientSeq S G α z₀ (φ k)‖ *
          (‖u - zref‖ + ‖z₀ - zref‖ +
            ‖sharedPDExtragradientMid S G α z₀ (φ k) - sharedPDExtragradientSeq S G α z₀ (φ k)‖))
          atTop (𝓝 0) := by
        have hr := hres_zero.comp hφ.tendsto_atTop
        simpa using ((hr.const_mul (-(1 + α * (L + ‖A‖)))).mul
          (tendsto_const_nhds.add hr))
      have hge0 : 0 ≤ α * ⟪G u, u - p⟫_ℝ :=
        le_of_tendsto_of_tendsto hlhs_zero (hGu_lim.const_mul α) (Eventually.of_forall fun k ↦ by
          have h1 := hstep_lb k
          have h2 := hbd k
          have hnn : 0 ≤ (1 + α * (L + ‖A‖)) *
              ‖sharedPDExtragradientMid S G α z₀ (φ k) -
                sharedPDExtragradientSeq S G α z₀ (φ k)‖ := by positivity
          nlinarith)
      nlinarith
    -- Minty → Stampacchia along line segments `p + t (u - p)` using Lipschitz continuity of `G`
    refine ⟨hpS, fun u hu ↦ ?_⟩
    by_contra hneg; push Not at hneg
    have hcont : ContinuousOn (fun t : ℝ ↦ ⟪G (p + t • (u - p)), u - p⟫_ℝ) (Set.Icc 0 1) := by
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • (u - p) ∈ S := fun t ht ↦ by
        have he : p + t • (u - p) = (1 - t) • p + t • u := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [he]; exact hSconv hpS hu (by linarith [ht.2]) ht.1 (by ring)
      have hGlip_c : ContinuousOn G S :=
        (LipschitzOnWith.of_dist_le_mul (K := ⟨L + ‖A‖, by positivity⟩) fun x hx y hy ↦ by
          rw [dist_eq_norm, dist_eq_norm]
          exact hGlip x hx y hy).continuousOn
      exact (hGlip_c.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        hseg).inner continuous_const.continuousOn
    have h0 : ⟪G (p + (0 : ℝ) • (u - p)), u - p⟫_ℝ < 0 := by simpa using hneg
    have hlt := hcont.continuousWithinAt (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    have hev : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] 0, ⟪G (p + t • (u - p)), u - p⟫_ℝ < 0 :=
      hlt.tendsto.eventually (Iio_mem_nhds h0)
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 0 :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo Set.Ioo_subset_Icc_self)
    obtain ⟨t, ht_neg, ht_pos, ht_lt⟩ := (Filter.Eventually.and (hle hev) hIoo).exists
    have hpt_mem : p + t • (u - p) ∈ S := by
      have he : p + t • (u - p) = (1 - t) • p + t • u := by rw [sub_smul, one_smul, smul_sub]; abel
      rw [he]; exact hSconv hpS hu (by linarith) ht_pos.le (by ring)
    have hm := hminty (p + t • (u - p)) hpt_mem
    have he : (p + t • (u - p)) - p = t • (u - p) := by abel
    rw [he, real_inner_smul_right] at hm
    nlinarith
  obtain ⟨zStar, hzS, hzlim⟩ := hfejer.weak_convergence ⟨zref, hzref⟩ hlim
  exact ⟨zStar, hzS.1, hzS.2, hzlim⟩

end PrimalDualExtragradient

end OptimizationDynamics.Game
