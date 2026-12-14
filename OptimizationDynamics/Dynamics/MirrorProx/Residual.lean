/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.Basic
public import OptimizationDynamics.VI.Gap
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Residuals of mirror-prox

The extrapolation step `z = prox_x (η F x)` of mirror-prox certifies an approximate solution of the
variational inequality at `z`: by first-order optimality, `n = -(η F x + ψ' z - ψ' x)` is normal to
the feasible set at `z`, so `η F z + n = η (F z - F x) - (ψ' z - ψ' x)` is a small element of
`η (F z + N(z))` when `z` is close to `x`. This file turns this into gap bounds at the extrapolated
point and transfers them to the iterate.

## Main definitions

* `ProxOracle.proxResidual P F η x`: the scaled displacement `‖η⁻¹ • (x - z)‖`; it vanishes exactly
  at the fixed points of the extrapolation step, which solve the variational inequality.
* `ProxOracle.graphResidual P F η x`: `‖η • (F z - F x) - (ψ' z - ψ' x)‖ / η`, the size of the
  element of `F z + N(z)` produced by the extrapolation step.

## Main results

* `ProxOracle.isVISolution_of_extrapolate_eq`: fixed points of the extrapolation step solve the
  variational inequality.
* `ProxOracle.neg_mul_le_apply_extrapolate`: `-(r ‖u - z‖) ≤ F z (u - z)` for every feasible `u`,
  with `r` the graph residual.
* `ProxOracle.gapLE_extrapolate`: gap bounds on sets of bounded diameter (through
  `gapLE_of_mem_normalCone`, `OptimizationDynamics.VI.NormalConeCharacterization`).
* `ProxOracle.graphResidual_le`: `r ≤ (η L + L_J) / η ‖z - x‖` for `L`-Lipschitz `F` and
  `L_J`-Lipschitz `ψ'`.

The transfer of gap bounds (`GapLE.of_lipschitzOnWith`, `OptimizationDynamics.VI.Gap`) and the
identification of limits of approximate solutions
(`isVISolution_of_tendsto_toWeakSpace_of_tendsto_apply`, `tendsto_of_isVISolution_unique`,
`OptimizationDynamics.VI.Residual`) are stated at the level of variational inequalities.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped NNReal

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ProxOracle

variable (P : ProxOracle E) (F : E → StrongDual ℝ E) (η : ℝ)

/-- The *prox residual* `‖η⁻¹ • (x - prox_x (η F x))‖` of the extrapolation step, a scaled
displacement. For the Euclidean oracle it is the natural residual divided by `|η|`. -/
noncomputable def proxResidual (x : E) : ℝ :=
  ‖η⁻¹ • (x - P.extrapolate F η x)‖

/-- The *graph residual* `‖η • (F z - F x) - (ψ' z - ψ' x)‖ / η` of the extrapolation step
`z = prox_x (η F x)`: the norm of an element of `F z + N(z)`
(`ProxOracle.neg_mul_le_apply_extrapolate`). -/
noncomputable def graphResidual (x : E) : ℝ :=
  ‖η • (F (P.extrapolate F η x) - F x) -
      (P.regularizer.gradient (P.extrapolate F η x) - P.regularizer.gradient x)‖ / η

variable {P F η} {x u : E}

theorem proxResidual_nonneg : 0 ≤ P.proxResidual F η x := norm_nonneg _

/-- The prox residual vanishes exactly at the fixed points of the extrapolation step. -/
theorem proxResidual_eq_zero_iff (hη : η ≠ 0) :
    P.proxResidual F η x = 0 ↔ P.extrapolate F η x = x := by
  simp only [proxResidual, norm_eq_zero, smul_eq_zero, inv_eq_zero, hη, false_or, sub_eq_zero]
  exact eq_comm

theorem proxResidual_eq (x : E) :
    P.proxResidual F η x = |η|⁻¹ * ‖x - P.extrapolate F η x‖ := by
  rw [proxResidual, norm_smul, norm_inv, Real.norm_eq_abs]

/-- **Fixed points of the extrapolation step solve the variational inequality.** -/
theorem isVISolution_of_extrapolate_eq (hP : P.FirstOrderOptimal) (hx : x ∈ P.feasible)
    (hη : 0 < η) (h : P.extrapolate F η x = x) : IsVISolution F P.feasible x := by
  refine ⟨hx, fun u hu ↦ ?_⟩
  have := hP hx (η • F x) hu
  rw [show P.prox x (η • F x) = x from h] at this
  simp only [add_sub_cancel_right, smul_apply, smul_eq_mul] at this
  exact nonneg_of_mul_nonneg_right this hη

/-- The prox residual vanishes at feasible fixed points of the extrapolation step, which solve the
variational inequality. -/
theorem isVISolution_of_proxResidual_eq_zero (hP : P.FirstOrderOptimal) (hx : x ∈ P.feasible)
    (hη : 0 < η) (h : P.proxResidual F η x = 0) : IsVISolution F P.feasible x :=
  isVISolution_of_extrapolate_eq hP hx hη ((proxResidual_eq_zero_iff hη.ne').mp h)

theorem graphResidual_nonneg (hη : 0 ≤ η) : 0 ≤ P.graphResidual F η x :=
  div_nonneg (norm_nonneg _) hη

/-- **The extrapolation step certifies an approximate solution.** For feasible `u`,
`-(r ‖u - z‖) ≤ F z (u - z)`, with `z = prox_x (η F x)` and `r` the graph residual. -/
theorem neg_mul_le_apply_extrapolate (hP : P.FirstOrderOptimal) (hx : x ∈ P.feasible)
    (hη : 0 < η) (hu : u ∈ P.feasible) :
    -(P.graphResidual F η x * ‖u - P.extrapolate F η x‖) ≤
      F (P.extrapolate F η x) (u - P.extrapolate F η x) := by
  set z := P.extrapolate F η x
  set v : StrongDual ℝ E := η • (F z - F x) - (P.regularizer.gradient z - P.regularizer.gradient x)
  have hopt : 0 ≤ (η • F x + P.regularizer.gradient z - P.regularizer.gradient x) (u - z) :=
    hP hx (η • F x) hu
  have hv : -(‖v‖ * ‖u - z‖) ≤ v (u - z) :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using v.le_opNorm (u - z))).1
  have hsplit : η * F z (u - z) = v (u - z) +
      (η • F x + P.regularizer.gradient z - P.regularizer.gradient x) (u - z) := by
    simp only [v, sub_apply, smul_apply, smul_eq_mul, add_apply]
    ring
  have hr : P.graphResidual F η x * ‖u - z‖ = ‖v‖ * ‖u - z‖ / η := by
    rw [graphResidual, div_mul_eq_mul_div]
  rw [hr, neg_le, le_div_iff₀ hη]
  linarith

/-- **Gap bound at the extrapolated point.** If the feasible set has diameter at most `R`, the
gap of `F` over the feasible set at `z = prox_x (η F x)` is at most `R r`, `r` the graph
residual. -/
theorem gapLE_extrapolate (hP : P.FirstOrderOptimal) (hx : x ∈ P.feasible) (hη : 0 < η) {R : ℝ}
    (hdiam : ∀ ⦃y⦄, y ∈ P.feasible → ∀ ⦃w⦄, w ∈ P.feasible → ‖y - w‖ ≤ R) :
    GapLE F P.feasible (P.extrapolate F η x) (R * P.graphResidual F η x) := by
  rw [gapLE_iff_forall_neg_le]
  intro u hu
  refine le_trans ?_ (neg_mul_le_apply_extrapolate hP hx hη hu)
  rw [neg_le_neg_iff, mul_comm R]
  exact mul_le_mul_of_nonneg_left (hdiam hu (extrapolate_mem hx)) (graphResidual_nonneg hη.le)

/-- **The graph residual is controlled by the extrapolation displacement.** If `F` is
`L`-Lipschitz and `ψ'` is `L_J`-Lipschitz on the feasible set and `η > 0`, then
`r ≤ (η L + L_J) / η ‖z - x‖`. -/
theorem graphResidual_le {L LJ : ℝ≥0} (hF : LipschitzOnWith L F P.feasible)
    (hψ : LipschitzOnWith LJ P.regularizer.gradient P.feasible) (hx : x ∈ P.feasible)
    (hη : 0 < η) :
    P.graphResidual F η x ≤ (η * L + LJ) / η * ‖P.extrapolate F η x - x‖ := by
  rw [graphResidual, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hη.le
  have hz := extrapolate_mem (F := F) (η := η) hx
  calc _ ≤ ‖η • (F (P.extrapolate F η x) - F x)‖ +
        ‖P.regularizer.gradient (P.extrapolate F η x) - P.regularizer.gradient x‖ :=
        norm_sub_le _ _
    _ ≤ η * (L * ‖P.extrapolate F η x - x‖) + LJ * ‖P.extrapolate F η x - x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη.le]
        gcongr
        · exact hF.norm_sub_le hz hx
        · exact hψ.norm_sub_le hz hx
    _ = (η * L + LJ) * ‖P.extrapolate F η x - x‖ := by ring

end ProxOracle

variable {F : E → StrongDual ℝ E} {s : Set E}

end OptimizationDynamics
