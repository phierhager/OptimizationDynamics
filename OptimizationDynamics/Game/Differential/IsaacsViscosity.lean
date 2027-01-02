/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.IsaacsAndHJI
public import OptimizationDynamics.PDE.Viscosity.MultidimComparison
import OptimizationDynamics.Meta.Provenance

/-!
# Multidimensional Hamilton–Jacobi–Isaacs viscosity theory

This module connects zero-sum differential games on real inner-product spaces `H` (with
control sets `uSet ⊆ U` for the minimizing player and `wSet ⊆ W` for the maximizing player)
directly to the multidimensional forward Cauchy viscosity framework in
`OptimizationDynamics.PDE.Viscosity.{Multidim,MultidimComparison}`:

`∂ₜV + H(x, DV) = 0` on `(0, T] × H`, `V(0, x) = g(x)`,

where `t ∈ [0, T]` denotes remaining time to the terminal horizon.

## Sign convention and bridge to `Game.Differential.IsaacsAndHJI`

For dynamics `f : H → U → W → H` and running cost `L : H → U → W → ℝ`, the forward
pre-Hamiltonian is `isaacsKernel f L x p u w = ⟪p, f x u w⟫_ℝ - L x u w`.

* The **lower** forward Isaacs Hamiltonian (associated with `V⁻`, where `w` moves first and `u`
  reacts) is `H⁻(x, p) = inf_{w ∈ wSet} sup_{u ∈ uSet} (⟪p, f x u w⟫_ℝ - L x u w)`.
* The **upper** forward Isaacs Hamiltonian (associated with `V⁺`, where `u` moves first and `w`
  reacts) is `H⁺(x, p) = sup_{u ∈ uSet} inf_{w ∈ wSet} (⟪p, f x u w⟫_ℝ - L x u w)`.

By weak minimax duality, `H⁺(x, p) ≤ H⁻(x, p)` everywhere, matching the backward Hamiltonians
of `Game.Differential.IsaacsAndHJI` by exact sign reversal (`forwardLowerIsaacs = -H⁻_bwd`,
`forwardUpperIsaacs = -H⁺_bwd`).

## Main results

* `forwardUpperIsaacs_le_forwardLowerIsaacs`: weak minimax ordering `H⁺ ≤ H⁻`.
* `forwardLowerIsaacs_lipschitz_p`, `forwardUpperIsaacs_lipschitz_p`: global `M_f`-Lipschitz
  continuity in `p` from uniform velocity bounds `‖f x u w‖ ≤ M_f`.
* `forwardLowerIsaacs_lipschitz_x`, `forwardUpperIsaacs_lipschitz_x`: spatial Lipschitz
  continuity from uniform dynamics/cost Lipschitz bounds.
* `forwardIsaacs_eq_of_separable`, `forwardIsaacs_eq_of_saddle`: exact Isaacs condition.
* `lowerValue_isLocalSolutionOn`, `upperValue_isLocalSolutionOn`: forward Elliott–Kalton DPP
  implies `Multidim.IsLocalSolutionOn` for `∂ₜV + H±(x, DV) = 0`.
* `isaacs_value_le_of_cauchy_comparison`, `isaacs_value_eq_of_cauchy_comparison`: whole-space
  ordering `V⁻ ≤ V⁺` and value existence/uniqueness `V⁻ = V⁺` for unbounded linear-growth
  solutions via `Multidim.comparison_cauchy_linear_growth`.
* `isaacs_value_eq_of_compact_comparison`: state-dependent value existence on compact `Q ⊆ ℝ × H`
  via `Multidim.comparison_of_bounded_range`.

## References

* [bardi1997], Chapter VIII, §§1–3 (Theorem 3.2 & Theorem 3.5).
* [crandallishii1992], Section 3 (comparison principle via doubling of variables).
* [evans2010], §10.2 (uniqueness for first-order Hamilton–Jacobi equations).
-/

@[expose] public section

namespace OptimizationDynamics.DifferentialGame

open Set Filter Topology
open scoped InnerProductSpace
open OptimizationDynamics.PDE.Viscosity.Multidim

section IsaacsHamiltonians

variable {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward-in-remaining-time Isaacs pre-Hamiltonian kernel
`⟪p, f x u w⟫_ℝ - L x u w` (player `u` minimizes payoff, player `w` maximizes payoff). -/
def isaacsKernel (f : H → U → W → H) (L : H → U → W → ℝ)
    (x p : H) (u : U) (w : W) : ℝ :=
  ⟪p, f x u w⟫_ℝ - L x u w

/-- Lower forward Isaacs Hamiltonian:
`H⁻(x, p) = inf_{w ∈ wSet} sup_{u ∈ uSet} (⟪p, f x u w⟫_ℝ - L x u w)`. -/
noncomputable def forwardLowerIsaacs (f : H → U → W → H) (L : H → U → W → ℝ)
    (uSet : Set U) (wSet : Set W) (x p : H) : ℝ :=
  sInf ((fun w ↦ sSup ((fun u ↦ isaacsKernel f L x p u w) '' uSet)) '' wSet)

/-- Upper forward Isaacs Hamiltonian:
`H⁺(x, p) = sup_{u ∈ uSet} inf_{w ∈ wSet} (⟪p, f x u w⟫_ℝ - L x u w)`. -/
noncomputable def forwardUpperIsaacs (f : H → U → W → H) (L : H → U → W → ℝ)
    (uSet : Set U) (wSet : Set W) (x p : H) : ℝ :=
  sSup ((fun u ↦ sInf ((fun w ↦ isaacsKernel f L x p u w) '' wSet)) '' uSet)

/-- The forward Isaacs minimax condition `H⁺(x, p) = H⁻(x, p)`. -/
def SatisfiesForwardIsaacsCondition (f : H → U → W → H) (L : H → U → W → ℝ)
    (uSet : Set U) (wSet : Set W) (x p : H) : Prop :=
  forwardUpperIsaacs f L uSet wSet x p = forwardLowerIsaacs f L uSet wSet x p

/-- Exact sign-reversal bridge to `Game.Differential.IsaacsAndHJI.isaacsLowerHamiltonian`:
`forwardLowerIsaacs = -isaacsLowerHamiltonian` for autonomous data. -/
theorem forwardLowerIsaacs_eq_neg_isaacsLowerHamiltonian
    (f : H → U → W → H) (L : H → U → W → ℝ) (uSet : Set U) (wSet : Set W)
    (t : ℝ) (x p : H) :
    forwardLowerIsaacs f L uSet wSet x p =
      -isaacsLowerHamiltonian (fun _ y c ↦ f y c.1 c.2) (fun _ y c ↦ L y c.1 c.2)
        uSet wSet t x (-p) := by
  unfold forwardLowerIsaacs isaacsLowerHamiltonian isaacsKernel isaacsPreHamiltonian
  have hinner : ∀ u w, ⟪p, f x u w⟫_ℝ - L x u w = -(⟪-p, f x u w⟫_ℝ + L x u w) := by
    intro u w
    rw [inner_neg_left]
    ring
  simp_rw [hinner]
  rw [← Real.sInf_neg]
  congr 1
  ext r
  simp only [Set.mem_neg, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [← Real.sInf_neg]
    congr 1
    ext s
    simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨u, hu, he⟩; exact ⟨u, hu, by linarith⟩
    · rintro ⟨u, hu, he⟩; exact ⟨u, hu, by linarith⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    rw [show r = -sInf ((fun a ↦ ⟪-p, f x a w⟫_ℝ + L x a w) '' uSet) by linarith, ← Real.sSup_neg]
    congr 1
    ext s
    simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨u, hu, he⟩; exact ⟨u, hu, by linarith⟩
    · rintro ⟨u, hu, he⟩; exact ⟨u, hu, by linarith⟩

/-- Exact sign-reversal bridge to `Game.Differential.IsaacsAndHJI.isaacsUpperHamiltonian`:
`forwardUpperIsaacs = -isaacsUpperHamiltonian` for autonomous data. -/
theorem forwardUpperIsaacs_eq_neg_isaacsUpperHamiltonian
    (f : H → U → W → H) (L : H → U → W → ℝ) (uSet : Set U) (wSet : Set W)
    (t : ℝ) (x p : H) :
    forwardUpperIsaacs f L uSet wSet x p =
      -isaacsUpperHamiltonian (fun _ y c ↦ f y c.1 c.2) (fun _ y c ↦ L y c.1 c.2)
        uSet wSet t x (-p) := by
  unfold forwardUpperIsaacs isaacsUpperHamiltonian isaacsKernel isaacsPreHamiltonian
  have hinner : ∀ u w, ⟪p, f x u w⟫_ℝ - L x u w = -(⟪-p, f x u w⟫_ℝ + L x u w) := by
    intro u w
    rw [inner_neg_left]
    ring
  simp_rw [hinner]
  rw [← Real.sSup_neg]
  congr 1
  ext r
  simp only [Set.mem_neg, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [← Real.sSup_neg]
    congr 1
    ext s
    simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨w, hw, he⟩; exact ⟨w, hw, by linarith⟩
    · rintro ⟨w, hw, he⟩; exact ⟨w, hw, by linarith⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, ?_⟩
    rw [show r = -sSup ((fun a ↦ ⟪-p, f x u a⟫_ℝ + L x u a) '' wSet) by linarith, ← Real.sInf_neg]
    congr 1
    ext s
    simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨w, hw, he⟩; exact ⟨w, hw, by linarith⟩
    · rintro ⟨w, hw, he⟩; exact ⟨w, hw, by linarith⟩

/-- **Weak minimax duality** for the forward Isaacs Hamiltonians:
`H⁺(x, p) ≤ H⁻(x, p)` whenever the control sets are nonempty and inner slices are bounded. -/
theorem forwardUpperIsaacs_le_forwardLowerIsaacs
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W} {x p : H}
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hba : ∀ w ∈ wSet, BddAbove ((fun u ↦ isaacsKernel f L x p u w) '' uSet))
    (hbb : ∀ u ∈ uSet, BddBelow ((fun w ↦ isaacsKernel f L x p u w) '' wSet)) :
    forwardUpperIsaacs f L uSet wSet x p ≤ forwardLowerIsaacs f L uSet wSet x p := by
  refine csSup_le (hU_ne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine le_csInf (hW_ne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (csInf_le (hbb u hu) ⟨w, hw, rfl⟩).trans (le_csSup (hba w hw) ⟨u, hu, rfl⟩)

private theorem kernel_abs_le {f : H → U → W → H} {L : H → U → W → ℝ}
    {x r : H} {u : U} {w : W} {M_f M_L : ℝ}
    (hf : ‖f x u w‖ ≤ M_f) (hL : |L x u w| ≤ M_L) :
    |isaacsKernel f L x r u w| ≤ ‖r‖ * M_f + M_L := by
  dsimp [isaacsKernel]
  have h1 : |⟪r, f x u w⟫_ℝ| ≤ ‖r‖ * ‖f x u w‖ := abs_real_inner_le_norm r (f x u w)
  have h2 : ‖r‖ * ‖f x u w‖ ≤ ‖r‖ * M_f := mul_le_mul_of_nonneg_left hf (norm_nonneg r)
  linarith [abs_sub ⟪r, f x u w⟫_ℝ (L x u w)]

/-- **Global `M_f`-Lipschitz continuity in slope `p`** for the lower forward Isaacs Hamiltonian
under uniform velocity and cost bounds. -/
theorem forwardLowerIsaacs_lipschitz_p
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W}
    {x p q : H} {M_f M_L : ℝ}
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hf_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f x u w‖ ≤ M_f)
    (hL_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, |L x u w| ≤ M_L) :
    |forwardLowerIsaacs f L uSet wSet x p - forwardLowerIsaacs f L uSet wSet x q| ≤
      M_f * ‖p - q‖ := by
  have hdiff : ∀ (r₁ r₂ : H), ∀ u ∈ uSet, ∀ w ∈ wSet,
      isaacsKernel f L x r₁ u w ≤ isaacsKernel f L x r₂ u w + M_f * ‖r₁ - r₂‖ := by
    intro r₁ r₂ u hu w hw
    dsimp [isaacsKernel]
    have h1 : ⟪r₁ - r₂, f x u w⟫_ℝ ≤ ‖r₁ - r₂‖ * ‖f x u w‖ :=
      real_inner_le_norm (r₁ - r₂) (f x u w)
    have h2 : ‖r₁ - r₂‖ * ‖f x u w‖ ≤ ‖r₁ - r₂‖ * M_f :=
      mul_le_mul_of_nonneg_left (hf_bd u hu w hw) (norm_nonneg _)
    have h3 : ⟪r₁, f x u w⟫_ℝ - ⟪r₂, f x u w⟫_ℝ = ⟪r₁ - r₂, f x u w⟫_ℝ :=
      (inner_sub_left r₁ r₂ _).symm
    linarith
  have hhalf : ∀ r₁ r₂ : H,
      forwardLowerIsaacs f L uSet wSet x r₁ ≤
        forwardLowerIsaacs f L uSet wSet x r₂ + M_f * ‖r₁ - r₂‖ := by
    intro r₁ r₂
    have hba1 : ∀ w ∈ wSet, BddAbove ((fun u ↦ isaacsKernel f L x r₁ u w) '' uSet) :=
      fun w hw ↦ ⟨‖r₁‖ * M_f + M_L, by
        rintro _ ⟨u, hu, rfl⟩
        exact (le_abs_self _).trans (kernel_abs_le (hf_bd u hu w hw) (hL_bd u hu w hw))⟩
    have hba2 : ∀ w ∈ wSet, BddAbove ((fun u ↦ isaacsKernel f L x r₂ u w) '' uSet) :=
      fun w hw ↦ ⟨‖r₂‖ * M_f + M_L, by
        rintro _ ⟨u, hu, rfl⟩
        exact (le_abs_self _).trans (kernel_abs_le (hf_bd u hu w hw) (hL_bd u hu w hw))⟩
    have hbb1 :
        BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel f L x r₁ u w) '' uSet)) '' wSet) := by
      obtain ⟨u₀, hu₀⟩ := hU_ne
      refine ⟨-(‖r₁‖ * M_f + M_L), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hlo := (abs_le.mp (kernel_abs_le (r := r₁) (hf_bd u₀ hu₀ w hw) (hL_bd u₀ hu₀ w hw))).1
      exact (by linarith : -(‖r₁‖ * M_f + M_L) ≤ isaacsKernel f L x r₁ u₀ w).trans
        (le_csSup (hba1 w hw) ⟨u₀, hu₀, rfl⟩)
    rw [← sub_le_iff_le_add]
    refine le_csInf (hW_ne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hinner : sSup ((fun u ↦ isaacsKernel f L x r₁ u w) '' uSet) ≤
        sSup ((fun u ↦ isaacsKernel f L x r₂ u w) '' uSet) + M_f * ‖r₁ - r₂‖ := by
      refine csSup_le (hU_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have h1 := hdiff r₁ r₂ u hu w hw
      have h2 := le_csSup (hba2 w hw) ⟨u, hu, rfl⟩
      dsimp only at h2 ⊢
      linarith
    have hinf := csInf_le hbb1 ⟨w, hw, rfl⟩
    dsimp only at hinf ⊢
    change forwardLowerIsaacs f L uSet wSet x r₁ ≤ _ at hinf
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hhalf q p
    rw [norm_sub_rev] at h
    linarith
  · linarith [hhalf p q]

/-- **Global `M_f`-Lipschitz continuity in slope `p`** for the upper forward Isaacs Hamiltonian
under uniform velocity and cost bounds. -/
theorem forwardUpperIsaacs_lipschitz_p
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W}
    {x p q : H} {M_f M_L : ℝ}
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hf_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f x u w‖ ≤ M_f)
    (hL_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, |L x u w| ≤ M_L) :
    |forwardUpperIsaacs f L uSet wSet x p - forwardUpperIsaacs f L uSet wSet x q| ≤
      M_f * ‖p - q‖ := by
  have hdiff : ∀ (r₁ r₂ : H), ∀ u ∈ uSet, ∀ w ∈ wSet,
      isaacsKernel f L x r₁ u w ≤ isaacsKernel f L x r₂ u w + M_f * ‖r₁ - r₂‖ := by
    intro r₁ r₂ u hu w hw
    dsimp [isaacsKernel]
    have h1 : ⟪r₁ - r₂, f x u w⟫_ℝ ≤ ‖r₁ - r₂‖ * ‖f x u w‖ :=
      real_inner_le_norm (r₁ - r₂) (f x u w)
    have h2 : ‖r₁ - r₂‖ * ‖f x u w‖ ≤ ‖r₁ - r₂‖ * M_f :=
      mul_le_mul_of_nonneg_left (hf_bd u hu w hw) (norm_nonneg _)
    have h3 : ⟪r₁, f x u w⟫_ℝ - ⟪r₂, f x u w⟫_ℝ = ⟪r₁ - r₂, f x u w⟫_ℝ :=
      (inner_sub_left r₁ r₂ _).symm
    linarith
  have hhalf : ∀ r₁ r₂ : H,
      forwardUpperIsaacs f L uSet wSet x r₁ ≤
        forwardUpperIsaacs f L uSet wSet x r₂ + M_f * ‖r₁ - r₂‖ := by
    intro r₁ r₂
    have hbb1 : ∀ u ∈ uSet, BddBelow ((fun w ↦ isaacsKernel f L x r₁ u w) '' wSet) :=
      fun u hu ↦ ⟨-(‖r₁‖ * M_f + M_L), by
        rintro _ ⟨w, hw, rfl⟩
        linarith [(abs_le.mp (kernel_abs_le (r := r₁) (hf_bd u hu w hw) (hL_bd u hu w hw))).1]⟩
    have hbb2 : ∀ u ∈ uSet, BddBelow ((fun w ↦ isaacsKernel f L x r₂ u w) '' wSet) :=
      fun u hu ↦ ⟨-(‖r₂‖ * M_f + M_L), by
        rintro _ ⟨w, hw, rfl⟩
        linarith [(abs_le.mp (kernel_abs_le (r := r₂) (hf_bd u hu w hw) (hL_bd u hu w hw))).1]⟩
    have hba2 :
        BddAbove ((fun u ↦ sInf ((fun w ↦ isaacsKernel f L x r₂ u w) '' wSet)) '' uSet) := by
      obtain ⟨w₀, hw₀⟩ := hW_ne
      refine ⟨‖r₂‖ * M_f + M_L, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (csInf_le (hbb2 u hu) ⟨w₀, hw₀, rfl⟩).trans
        ((le_abs_self _).trans (kernel_abs_le (r := r₂) (hf_bd u hu w₀ hw₀) (hL_bd u hu w₀ hw₀)))
    refine csSup_le (hU_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hinner : sInf ((fun w ↦ isaacsKernel f L x r₁ u w) '' wSet) ≤
        sInf ((fun w ↦ isaacsKernel f L x r₂ u w) '' wSet) + M_f * ‖r₁ - r₂‖ := by
      rw [← sub_le_iff_le_add]
      refine le_csInf (hW_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      linarith [hdiff r₁ r₂ u hu w hw, csInf_le (hbb1 u hu) ⟨w, hw, rfl⟩]
    have hsup := le_csSup hba2 ⟨u, hu, rfl⟩
    dsimp only at hsup ⊢
    change _ ≤ forwardUpperIsaacs f L uSet wSet x r₂ at hsup
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hhalf q p
    rw [norm_sub_rev] at h
    linarith
  · linarith [hhalf p q]

/-- **Spatial Lipschitz continuity** of the lower forward Isaacs Hamiltonian under uniform
dynamics and running-cost Lipschitz bounds in `x`. -/
theorem forwardLowerIsaacs_lipschitz_x
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W}
    {x y p : H} {L_f L_L M_f M_L : ℝ}
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hf_bd : ∀ z, ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f z u w‖ ≤ M_f)
    (hL_bd : ∀ z, ∀ u ∈ uSet, ∀ w ∈ wSet, |L z u w| ≤ M_L)
    (hf_lip : ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f x u w - f y u w‖ ≤ L_f * ‖x - y‖)
    (hL_lip : ∀ u ∈ uSet, ∀ w ∈ wSet, |L x u w - L y u w| ≤ L_L * ‖x - y‖) :
    |forwardLowerIsaacs f L uSet wSet x p - forwardLowerIsaacs f L uSet wSet y p| ≤
      (L_f * ‖p‖ + L_L) * ‖x - y‖ := by
  have hdiff : ∀ z₁ z₂, (∀ u ∈ uSet, ∀ w ∈ wSet, ‖f z₁ u w - f z₂ u w‖ ≤ L_f * ‖z₁ - z₂‖) →
      (∀ u ∈ uSet, ∀ w ∈ wSet, |L z₁ u w - L z₂ u w| ≤ L_L * ‖z₁ - z₂‖) →
      forwardLowerIsaacs f L uSet wSet z₁ p ≤
        forwardLowerIsaacs f L uSet wSet z₂ p + (L_f * ‖p‖ + L_L) * ‖z₁ - z₂‖ := by
    intro z₁ z₂ hfl hLl
    have hba1 : ∀ w ∈ wSet, BddAbove ((fun u ↦ isaacsKernel f L z₁ p u w) '' uSet) :=
      fun w hw ↦ ⟨‖p‖ * M_f + M_L, by
        rintro _ ⟨u, hu, rfl⟩
        exact (le_abs_self _).trans (kernel_abs_le (hf_bd z₁ u hu w hw) (hL_bd z₁ u hu w hw))⟩
    have hba2 : ∀ w ∈ wSet, BddAbove ((fun u ↦ isaacsKernel f L z₂ p u w) '' uSet) :=
      fun w hw ↦ ⟨‖p‖ * M_f + M_L, by
        rintro _ ⟨u, hu, rfl⟩
        exact (le_abs_self _).trans (kernel_abs_le (hf_bd z₂ u hu w hw) (hL_bd z₂ u hu w hw))⟩
    have hbb1 :
        BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel f L z₁ p u w) '' uSet)) '' wSet) := by
      obtain ⟨u₀, hu₀⟩ := hU_ne
      refine ⟨-(‖p‖ * M_f + M_L), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hlo := (abs_le.mp (kernel_abs_le (r := p) (hf_bd z₁ u₀ hu₀ w hw)
        (hL_bd z₁ u₀ hu₀ w hw))).1
      exact (by linarith : -(‖p‖ * M_f + M_L) ≤ isaacsKernel f L z₁ p u₀ w).trans
        (le_csSup (hba1 w hw) ⟨u₀, hu₀, rfl⟩)
    rw [← sub_le_iff_le_add]
    refine le_csInf (hW_ne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hinner : sSup ((fun u ↦ isaacsKernel f L z₁ p u w) '' uSet) ≤
        sSup ((fun u ↦ isaacsKernel f L z₂ p u w) '' uSet) + (L_f * ‖p‖ + L_L) * ‖z₁ - z₂‖ := by
      refine csSup_le (hU_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hk : isaacsKernel f L z₁ p u w - isaacsKernel f L z₂ p u w ≤
          (L_f * ‖p‖ + L_L) * ‖z₁ - z₂‖ := by
        dsimp [isaacsKernel]
        have hi : ⟪p, f z₁ u w⟫_ℝ - ⟪p, f z₂ u w⟫_ℝ ≤ ‖p‖ * ‖f z₁ u w - f z₂ u w‖ := by
          rw [← inner_sub_right]
          exact real_inner_le_norm p _
        have hf' := mul_le_mul_of_nonneg_left (hfl u hu w hw) (norm_nonneg p)
        have hL' := (abs_le.mp (hLl u hu w hw)).1
        linarith
      linarith [le_csSup (hba2 w hw) ⟨u, hu, rfl⟩]
    have hinf := csInf_le hbb1 ⟨w, hw, rfl⟩
    dsimp only at hinf ⊢
    change forwardLowerIsaacs f L uSet wSet z₁ p ≤ _ at hinf
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hdiff y x
      (fun u hu w hw ↦ by rw [norm_sub_rev, norm_sub_rev y x]; exact hf_lip u hu w hw)
      (fun u hu w hw ↦ by rw [abs_sub_comm, norm_sub_rev y x]; exact hL_lip u hu w hw)
    rw [norm_sub_rev] at h
    linarith
  · linarith [hdiff x y hf_lip hL_lip]

/-- **Saddle point implies the forward Isaacs condition.** -/
theorem forwardIsaacs_eq_of_saddle
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W} {x p : H}
    {u₀ : U} {w₀ : W} (hu₀ : u₀ ∈ uSet) (hw₀ : w₀ ∈ wSet)
    (hsaddle : (∀ u ∈ uSet, isaacsKernel f L x p u w₀ ≤ isaacsKernel f L x p u₀ w₀) ∧
      (∀ w ∈ wSet, isaacsKernel f L x p u₀ w₀ ≤ isaacsKernel f L x p u₀ w))
    (hba : ∀ w ∈ wSet, BddAbove ((fun u ↦ isaacsKernel f L x p u w) '' uSet))
    (hbb : ∀ u ∈ uSet, BddBelow ((fun w ↦ isaacsKernel f L x p u w) '' wSet)) :
    SatisfiesForwardIsaacsCondition f L uSet wSet x p := by
  have hle := forwardUpperIsaacs_le_forwardLowerIsaacs ⟨u₀, hu₀⟩ ⟨w₀, hw₀⟩ hba hbb
  refine le_antisymm hle ?_
  have hinf_ge : isaacsKernel f L x p u₀ w₀ ≤
      sInf ((fun w ↦ isaacsKernel f L x p u₀ w) '' wSet) :=
    le_csInf ⟨_, ⟨w₀, hw₀, rfl⟩⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hsaddle.2 w hw)
  have hsup_le : sSup ((fun u ↦ isaacsKernel f L x p u w₀) '' uSet) ≤
      isaacsKernel f L x p u₀ w₀ :=
    csSup_le ⟨_, ⟨u₀, hu₀, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hsaddle.1 u hu)
  have hba_outer :
      BddAbove ((fun u ↦ sInf ((fun w ↦ isaacsKernel f L x p u w) '' wSet)) '' uSet) :=
    ⟨sSup ((fun u ↦ isaacsKernel f L x p u w₀) '' uSet), by
      rintro _ ⟨u, hu, rfl⟩
      exact (csInf_le (hbb u hu) ⟨w₀, hw₀, rfl⟩).trans (le_csSup (hba w₀ hw₀) ⟨u, hu, rfl⟩)⟩
  have hbb_outer :
      BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel f L x p u w) '' uSet)) '' wSet) :=
    ⟨sInf ((fun w ↦ isaacsKernel f L x p u₀ w) '' wSet), by
      rintro _ ⟨w, hw, rfl⟩
      exact (csInf_le (hbb u₀ hu₀) ⟨w, hw, rfl⟩).trans (le_csSup (hba w hw) ⟨u₀, hu₀, rfl⟩)⟩
  exact (csInf_le hbb_outer ⟨w₀, hw₀, rfl⟩).trans
    ((hsup_le.trans hinf_ge).trans (le_csSup hba_outer ⟨u₀, hu₀, rfl⟩))

/-- **Separable dynamics and running cost always satisfy the forward Isaacs condition.** -/
theorem forwardIsaacs_eq_of_separable
    {f₁ : H → U → H} {f₂ : H → W → H} {L₁ : H → U → ℝ} {L₂ : H → W → ℝ}
    {uSet : Set U} {wSet : Set W} {x p : H}
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (h1 : BddAbove ((fun u ↦ ⟪p, f₁ x u⟫_ℝ - L₁ x u) '' uSet))
    (h2 : BddBelow ((fun w ↦ ⟪p, f₂ x w⟫_ℝ - L₂ x w) '' wSet)) :
    SatisfiesForwardIsaacsCondition (fun y u w ↦ f₁ y u + f₂ y w)
      (fun y u w ↦ L₁ y u + L₂ y w) uSet wSet x p := by
  have hsplit : ∀ u w,
      isaacsKernel (fun y u w ↦ f₁ y u + f₂ y w) (fun y u w ↦ L₁ y u + L₂ y w) x p u w =
        (⟪p, f₁ x u⟫_ℝ - L₁ x u) + (⟪p, f₂ x w⟫_ℝ - L₂ x w) := by
    intro u w
    dsimp [isaacsKernel]
    rw [inner_add_right]
    ring
  set A := sSup ((fun u ↦ ⟪p, f₁ x u⟫_ℝ - L₁ x u) '' uSet)
  set B := sInf ((fun w ↦ ⟪p, f₂ x w⟫_ℝ - L₂ x w) '' wSet)
  have hba : ∀ w ∈ wSet,
      BddAbove ((fun u ↦ (⟪p, f₁ x u⟫_ℝ - L₁ x u) + (⟪p, f₂ x w⟫_ℝ - L₂ x w)) '' uSet) :=
    fun w _ ↦ by
      obtain ⟨M, hM⟩ := h1
      exact ⟨M + (⟪p, f₂ x w⟫_ℝ - L₂ x w), by
        rintro _ ⟨u, hu, rfl⟩; linarith [hM ⟨u, hu, rfl⟩]⟩
  have hbb : ∀ u ∈ uSet,
      BddBelow ((fun w ↦ (⟪p, f₁ x u⟫_ℝ - L₁ x u) + (⟪p, f₂ x w⟫_ℝ - L₂ x w)) '' wSet) :=
    fun u _ ↦ by
      obtain ⟨m, hm⟩ := h2
      exact ⟨(⟪p, f₁ x u⟫_ℝ - L₁ x u) + m, by
        rintro _ ⟨w, hw, rfl⟩; linarith [hm ⟨w, hw, rfl⟩]⟩
  have hU_eq : forwardUpperIsaacs (fun y u w ↦ f₁ y u + f₂ y w) (fun y u w ↦ L₁ y u + L₂ y w)
      uSet wSet x p = A + B := by
    unfold forwardUpperIsaacs
    simp_rw [hsplit]
    have hcongr :
        (fun u ↦ sInf ((fun w ↦ (⟪p, f₁ x u⟫_ℝ - L₁ x u) + (⟪p, f₂ x w⟫_ℝ - L₂ x w)) ''
          wSet)) '' uSet = (fun u ↦ (⟪p, f₁ x u⟫_ℝ - L₁ x u) + B) '' uSet := by
      refine image_congr fun u hu ↦ ?_
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hW_ne.image _)
          (show B < B + ε by linarith)
        linarith [csInf_le (hbb u hu) ⟨w, hw, rfl⟩]
      · exact le_csInf (hW_ne.image _) (by
          rintro _ ⟨w, hw, rfl⟩; linarith [csInf_le h2 ⟨w, hw, rfl⟩])
    rw [hcongr]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hU_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩; linarith [le_csSup h1 ⟨u, hu, rfl⟩]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hU_ne.image _)
        (show A - ε < A by linarith)
      obtain ⟨M, hM⟩ := h1
      have hba' : BddAbove ((fun u ↦ (⟪p, f₁ x u⟫_ℝ - L₁ x u) + B) '' uSet) :=
        ⟨M + B, by rintro _ ⟨v, hv, rfl⟩; linarith [hM ⟨v, hv, rfl⟩]⟩
      linarith [le_csSup hba' ⟨u, hu, rfl⟩]
  have hL_eq : forwardLowerIsaacs (fun y u w ↦ f₁ y u + f₂ y w) (fun y u w ↦ L₁ y u + L₂ y w)
      uSet wSet x p = A + B := by
    unfold forwardLowerIsaacs
    simp_rw [hsplit]
    have hcongr :
        (fun w ↦ sSup ((fun u ↦ (⟪p, f₁ x u⟫_ℝ - L₁ x u) + (⟪p, f₂ x w⟫_ℝ - L₂ x w)) ''
          uSet)) '' wSet = (fun w ↦ A + (⟪p, f₂ x w⟫_ℝ - L₂ x w)) '' wSet := by
      refine image_congr fun w hw ↦ ?_
      refine le_antisymm ?_ ?_
      · refine csSup_le (hU_ne.image _) ?_
        rintro _ ⟨u, hu, rfl⟩; linarith [le_csSup h1 ⟨u, hu, rfl⟩]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hU_ne.image _)
          (show A - ε < A by linarith)
        linarith [le_csSup (hba w hw) ⟨u, hu, rfl⟩]
    rw [hcongr]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hW_ne.image _)
        (show B < B + ε by linarith)
      obtain ⟨m, hm⟩ := h2
      have hbb' : BddBelow ((fun w ↦ A + (⟪p, f₂ x w⟫_ℝ - L₂ x w)) '' wSet) :=
        ⟨A + m, by rintro _ ⟨v, hv, rfl⟩; linarith [hm ⟨v, hv, rfl⟩]⟩
      linarith [csInf_le hbb' ⟨w, hw, rfl⟩]
    · refine le_csInf (hW_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩; linarith [csInf_le h2 ⟨w, hw, rfl⟩]
  rw [SatisfiesForwardIsaacsCondition, hU_eq, hL_eq]

end IsaacsHamiltonians

section ElliottKaltonViscosity

variable {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward-in-remaining-time **Elliott–Kalton dynamic programming inequalities** for the
lower value function `V⁻` of a zero-sum differential game on `(0, T] × H` (where player `w`
moves first and player `u` reacts via a nonanticipative strategy `α[w]`).

* `sub`: `∃ w ∈ wSet, ∀ u ∈ uSet, V⁻(t, x) - V⁻(t - h, x - h f(x, u, w)) ≤ h (L + ε)`.
* `sup`: `∀ w ∈ wSet, ∃ u ∈ uSet, h (L - ε) ≤ V⁻(t, x) - V⁻(t - h, x - h f(x, u, w))`. -/
structure HasLowerIsaacsDPP (f : H → U → W → H) (L : H → U → W → ℝ)
    (uSet : Set U) (wSet : Set W) (T : ℝ) (V : ℝ → H → ℝ) : Prop where
  /-- Lower DPP subsolution inequality (yields `∂ₜV⁻ + inf_w sup_u (⟪DV⁻, f⟫ - L) ≤ 0`). -/
  sub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ w ∈ wSet, ∀ u ∈ uSet,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), V t x - V (t - h) (x - h • f x u w) ≤ h * (L x u w + ε)
  /-- Lower DPP supersolution inequality (yields `0 ≤ ∂ₜV⁻ + inf_w sup_u (⟪DV⁻, f⟫ - L)`). -/
  sup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ w ∈ wSet, ∃ u ∈ uSet,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h * (L x u w - ε) ≤ V t x - V (t - h) (x - h • f x u w)

/-- Forward-in-remaining-time **Elliott–Kalton dynamic programming inequalities** for the
upper value function `V⁺` of a zero-sum differential game on `(0, T] × H` (where player `u`
moves first and player `w` reacts via a nonanticipative strategy `β[u]`).

* `sub`: `∀ u ∈ uSet, ∃ w ∈ wSet, V⁺(t, x) - V⁺(t - h, x - h f(x, u, w)) ≤ h (L + ε)`.
* `sup`: `∃ u ∈ uSet, ∀ w ∈ wSet, h (L - ε) ≤ V⁺(t, x) - V⁺(t - h, x - h f(x, u, w))`. -/
structure HasUpperIsaacsDPP (f : H → U → W → H) (L : H → U → W → ℝ)
    (uSet : Set U) (wSet : Set W) (T : ℝ) (V : ℝ → H → ℝ) : Prop where
  /-- Upper DPP subsolution inequality (yields `∂ₜV⁺ + sup_u inf_w (⟪DV⁺, f⟫ - L) ≤ 0`). -/
  sub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ u ∈ uSet, ∃ w ∈ wSet,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), V t x - V (t - h) (x - h • f x u w) ≤ h * (L x u w + ε)
  /-- Upper DPP supersolution inequality (yields `0 ≤ ∂ₜV⁺ + sup_u inf_w (⟪DV⁺, f⟫ - L)`). -/
  sup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ u ∈ uSet, ∀ w ∈ wSet,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h * (L x u w - ε) ≤ V t x - V (t - h) (x - h • f x u w)

/-- **Elliott–Kalton lower value solves `∂ₜV⁻ + H⁻(x, DV⁻) = 0` in the multidimensional
viscosity sense** (`Multidim.IsLocalSolutionOn`) on `[0, T] × H`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2, lower value HJI viscosity solution"
  (relation := adapted)]
theorem lowerValue_isLocalSolutionOn
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W} {T : ℝ}
    {V : ℝ → H → ℝ}
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hdpp : HasLowerIsaacsDPP f L uSet wSet T V)
    (hba : ∀ x p : H, ∀ w ∈ wSet, BddAbove ((fun u ↦ isaacsKernel f L x p u w) '' uSet))
    (hbb_out : ∀ x p : H,
      BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel f L x p u w) '' uSet)) '' wSet)) :
    IsLocalSolutionOn (fun x _ p ↦ forwardLowerIsaacs f L uSet wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ V := by
  constructor
  · intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
    have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
    suffices hgoal : forwardLowerIsaacs f L uSet wSet x (φx t x) ≤ -φt t x by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨w, hw, hall_u⟩ := hdpp.sub t ht x ε hε
    have hu_bd : ∀ u ∈ uSet, isaacsKernel f L x (φx t x) u w ≤ -φt t x + ε := by
      intro u hu
      have hdp := hall_u u hu
      have hray := hasDerivAt_backward_ray (q := f x u w) hφ_fd
      have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • f x u w)) := by fun_prop
      have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • f x u w)) (𝓝[>] 0) (𝓝 (t, x)) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          φ t x - φ (t - h) (x - h • f x u w) ≤ h * (L x u w + ε) := by
        filter_upwards [hdp, htend.eventually (Metric.ball_mem_nhds (t, x) hr),
          Ioo_mem_nhdsGT ht.1] with h hh hd ⟨_, hlt⟩
        have hm := hmax ⟨⟨⟨(sub_pos.mpr hlt).le, by linarith [ht.2]⟩, mem_univ _⟩, hd⟩
        change V (t - h) (x - h • f x u w) - φ (t - h) (x - h • f x u w) ≤
          V t x - φ t x at hm
        linarith
      have hle := le_of_hasDerivAt_zero_right_le hray (by simp) hbd
      dsimp [isaacsKernel]
      linarith
    have hsup_le : sSup ((fun u ↦ isaacsKernel f L x (φx t x) u w) '' uSet) ≤ -φt t x + ε :=
      csSup_le (hU_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hu_bd u hu)
    exact (csInf_le (hbb_out x (φx t x)) ⟨w, hw, rfl⟩).trans hsup_le
  · intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hmin⟩
    have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
    suffices hgoal : -φt t x ≤ forwardLowerIsaacs f L uSet wSet x (φx t x) by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hall_w : ∀ w ∈ wSet,
        -φt t x - ε ≤ sSup ((fun u ↦ isaacsKernel f L x (φx t x) u w) '' uSet) := by
      intro w hw
      obtain ⟨u, hu, hdp⟩ := hdpp.sup t ht x ε hε w hw
      have hray := hasDerivAt_backward_ray (q := f x u w) hφ_fd
      have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • f x u w)) := by fun_prop
      have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • f x u w)) (𝓝[>] 0) (𝓝 (t, x)) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          h * (L x u w - ε) ≤ φ t x - φ (t - h) (x - h • f x u w) := by
        filter_upwards [hdp, htend.eventually (Metric.ball_mem_nhds (t, x) hr),
          Ioo_mem_nhdsGT ht.1] with h hh hd ⟨_, hlt⟩
        have hm := hmin ⟨⟨⟨(sub_pos.mpr hlt).le, by linarith [ht.2]⟩, mem_univ _⟩, hd⟩
        change V t x - φ t x ≤
          V (t - h) (x - h • f x u w) - φ (t - h) (x - h • f x u w) at hm
        linarith
      have hge := ge_of_hasDerivAt_zero_right_ge hray (by simp) hbd
      have hk : -φt t x - ε ≤ isaacsKernel f L x (φx t x) u w := by
        dsimp [isaacsKernel]; linarith
      exact hk.trans (le_csSup (hba x (φx t x) w hw) ⟨u, hu, rfl⟩)
    have hinf_ge : -φt t x - ε ≤ forwardLowerIsaacs f L uSet wSet x (φx t x) :=
      le_csInf (hW_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hall_w w hw)
    linarith

/-- **Elliott–Kalton upper value solves `∂ₜV⁺ + H⁺(x, DV⁺) = 0` in the multidimensional
viscosity sense** (`Multidim.IsLocalSolutionOn`) on `[0, T] × H`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2, upper value HJI viscosity solution"
  (relation := adapted)]
theorem upperValue_isLocalSolutionOn
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W} {T : ℝ}
    {V : ℝ → H → ℝ}
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hdpp : HasUpperIsaacsDPP f L uSet wSet T V)
    (hbb : ∀ x p : H, ∀ u ∈ uSet, BddBelow ((fun w ↦ isaacsKernel f L x p u w) '' wSet))
    (hba_out : ∀ x p : H,
      BddAbove ((fun u ↦ sInf ((fun w ↦ isaacsKernel f L x p u w) '' wSet)) '' uSet)) :
    IsLocalSolutionOn (fun x _ p ↦ forwardUpperIsaacs f L uSet wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ V := by
  constructor
  · intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
    have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
    suffices hgoal : forwardUpperIsaacs f L uSet wSet x (φx t x) ≤ -φt t x by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hall_u : ∀ u ∈ uSet,
        sInf ((fun w ↦ isaacsKernel f L x (φx t x) u w) '' wSet) ≤ -φt t x + ε := by
      intro u hu
      obtain ⟨w, hw, hdp⟩ := hdpp.sub t ht x ε hε u hu
      have hray := hasDerivAt_backward_ray (q := f x u w) hφ_fd
      have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • f x u w)) := by fun_prop
      have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • f x u w)) (𝓝[>] 0) (𝓝 (t, x)) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          φ t x - φ (t - h) (x - h • f x u w) ≤ h * (L x u w + ε) := by
        filter_upwards [hdp, htend.eventually (Metric.ball_mem_nhds (t, x) hr),
          Ioo_mem_nhdsGT ht.1] with h hh hd ⟨_, hlt⟩
        have hm := hmax ⟨⟨⟨(sub_pos.mpr hlt).le, by linarith [ht.2]⟩, mem_univ _⟩, hd⟩
        change V (t - h) (x - h • f x u w) - φ (t - h) (x - h • f x u w) ≤
          V t x - φ t x at hm
        linarith
      have hle := le_of_hasDerivAt_zero_right_le hray (by simp) hbd
      have hk : isaacsKernel f L x (φx t x) u w ≤ -φt t x + ε := by
        dsimp [isaacsKernel]; linarith
      exact (csInf_le (hbb x (φx t x) u hu) ⟨w, hw, rfl⟩).trans hk
    exact csSup_le (hU_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hall_u u hu)
  · intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hmin⟩
    have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
    suffices hgoal : -φt t x ≤ forwardUpperIsaacs f L uSet wSet x (φx t x) by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hall_w⟩ := hdpp.sup t ht x ε hε
    have hw_bd : ∀ w ∈ wSet, -φt t x - ε ≤ isaacsKernel f L x (φx t x) u w := by
      intro w hw
      have hdp := hall_w w hw
      have hray := hasDerivAt_backward_ray (q := f x u w) hφ_fd
      have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • f x u w)) := by fun_prop
      have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • f x u w)) (𝓝[>] 0) (𝓝 (t, x)) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          h * (L x u w - ε) ≤ φ t x - φ (t - h) (x - h • f x u w) := by
        filter_upwards [hdp, htend.eventually (Metric.ball_mem_nhds (t, x) hr),
          Ioo_mem_nhdsGT ht.1] with h hh hd ⟨_, hlt⟩
        have hm := hmin ⟨⟨⟨(sub_pos.mpr hlt).le, by linarith [ht.2]⟩, mem_univ _⟩, hd⟩
        change V t x - φ t x ≤
          V (t - h) (x - h • f x u w) - φ (t - h) (x - h • f x u w) at hm
        linarith
      have hge := ge_of_hasDerivAt_zero_right_ge hray (by simp) hbd
      dsimp [isaacsKernel]; linarith
    have hinf_ge : -φt t x - ε ≤ sInf ((fun w ↦ isaacsKernel f L x (φx t x) u w) '' wSet) :=
      le_csInf (hW_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hw_bd w hw)
    have hsup_ge := le_csSup (hba_out x (φx t x)) ⟨u, hu, rfl⟩
    dsimp only at hsup_ge
    change _ ≤ forwardUpperIsaacs f L uSet wSet x (φx t x) at hsup_ge
    linarith

section ValueExistence

variable [FiniteDimensional ℝ H]

/-- **Whole-space ordering `V⁻ ≤ V⁺` for unbounded linear-growth differential game values**
(without assuming the Isaacs condition), deduced directly from weak minimax duality
`H⁺ ≤ H⁻` and `Multidim.comparison_cauchy_linear_growth`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.5, Isaacs value ordering"
  (relation := adapted)]
theorem isaacs_value_le_of_cauchy_comparison
    {f : U → W → H} {L : U → W → ℝ} {uSet : Set U} {wSet : Set W}
    {T M_f M_L M : ℝ}
    (hT : 0 ≤ T) (hMf : 0 ≤ M_f) (hM : 0 ≤ M)
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hf_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f u w‖ ≤ M_f)
    (hL_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, |L u w| ≤ M_L)
    {V_low V_up : ℝ → H → ℝ}
    (hVl_cont : ContinuousOn (Function.uncurry V_low) (Icc 0 T ×ˢ univ))
    (hVu_cont : ContinuousOn (Function.uncurry V_up) (Icc 0 T ×ˢ univ))
    (hVl_growth : ∀ t ∈ Icc 0 T, ∀ x : H, V_low t x ≤ M * (1 + ‖x‖))
    (hVu_growth : ∀ t ∈ Icc 0 T, ∀ x : H, -M * (1 + ‖x‖) ≤ V_up t x)
    (hdpp_low : HasLowerIsaacsDPP (fun _ ↦ f) (fun _ ↦ L) uSet wSet T V_low)
    (hdpp_up : HasUpperIsaacsDPP (fun _ ↦ f) (fun _ ↦ L) uSet wSet T V_up)
    (hinit : ∀ x : H, V_low 0 x ≤ V_up 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : H, V_low t x ≤ V_up t x := by
  let H_low : H → ℝ := fun p ↦ forwardLowerIsaacs (fun _ ↦ f) (fun _ ↦ L) uSet wSet 0 p
  let H_up : H → ℝ := fun p ↦ forwardUpperIsaacs (fun _ ↦ f) (fun _ ↦ L) uSet wSet 0 p
  have hba : ∀ x p : H, ∀ w ∈ wSet,
      BddAbove ((fun u ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) '' uSet) :=
    fun x p w hw ↦ ⟨‖p‖ * M_f + M_L, by
      rintro _ ⟨u, hu, rfl⟩
      exact (le_abs_self _).trans
        (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
          (hf_bd u hu w hw) (hL_bd u hu w hw))⟩
  have hbb : ∀ x p : H, ∀ u ∈ uSet,
      BddBelow ((fun w ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) '' wSet) :=
    fun x p u hu ↦ ⟨-(‖p‖ * M_f + M_L), by
      rintro _ ⟨w, hw, rfl⟩
      linarith [(abs_le.mp (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
        (hf_bd u hu w hw) (hL_bd u hu w hw))).1]⟩
  have hbb_out : ∀ x p : H,
      BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) ''
        uSet)) '' wSet) := fun x p ↦ by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    refine ⟨-(‖p‖ * M_f + M_L), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hlo := (abs_le.mp (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
      (hf_bd u₀ hu₀ w hw) (hL_bd u₀ hu₀ w hw))).1
    exact (by linarith : -(‖p‖ * M_f + M_L) ≤ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u₀ w).trans
      (le_csSup (hba x p w hw) ⟨u₀, hu₀, rfl⟩)
  have hba_out : ∀ x p : H,
      BddAbove ((fun u ↦ sInf ((fun w ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) ''
        wSet)) '' uSet) := fun x p ↦ by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    refine ⟨‖p‖ * M_f + M_L, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le (hbb x p u hu) ⟨w₀, hw₀, rfl⟩).trans
      ((le_abs_self _).trans
        (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
          (hf_bd u hu w₀ hw₀) (hL_bd u hu w₀ hw₀)))
  have hVl_sol := lowerValue_isLocalSolutionOn hU_ne hW_ne hdpp_low hba hbb_out
  have hVu_sol := upperValue_isLocalSolutionOn hU_ne hW_ne hdpp_up hbb hba_out
  have hH_le : ∀ p : H, H_up p ≤ H_low p := fun p ↦
    forwardUpperIsaacs_le_forwardLowerIsaacs hU_ne hW_ne (hba 0 p) (hbb 0 p)
  have hVu_sup_low : IsLocalSupersolutionOn (fun _ _ p ↦ H_low p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ V_up := by
    intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    have h1 := hVu_sol.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    have h2 : H_up (φx t x) ≤ H_low (φx t x) := hH_le (φx t x)
    dsimp [H_up, H_low, forwardUpperIsaacs, forwardLowerIsaacs, isaacsKernel] at h1 h2 ⊢
    linarith
  have hH_lip : ∀ p q : H, |H_low p - H_low q| ≤ M_f * ‖p - q‖ := fun p q ↦
    forwardLowerIsaacs_lipschitz_p hU_ne hW_ne hf_bd hL_bd
  exact comparison_cauchy_linear_growth H_low T M_f M hT hMf hM hH_lip
    V_low V_up hVl_cont hVu_cont hVl_growth hVu_growth hVl_sol.1 hVu_sup_low hinit

/-- **Isaacs condition implies existence of the differential game value (`V⁻ = V⁺`)** and
uniqueness among all continuous linear-growth viscosity solutions on `[0, T] × H`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.5, Isaacs condition implies value exists"
  (relation := adapted)]
theorem isaacs_value_eq_of_cauchy_comparison
    {f : U → W → H} {L : U → W → ℝ} {uSet : Set U} {wSet : Set W}
    {T M_f M_L M : ℝ}
    (hT : 0 ≤ T) (hMf : 0 ≤ M_f) (hM : 0 ≤ M)
    (hU_ne : uSet.Nonempty) (hW_ne : wSet.Nonempty)
    (hf_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f u w‖ ≤ M_f)
    (hL_bd : ∀ u ∈ uSet, ∀ w ∈ wSet, |L u w| ≤ M_L)
    (hisaacs : ∀ p : H,
      SatisfiesForwardIsaacsCondition (fun _ ↦ f) (fun _ ↦ L) uSet wSet 0 p)
    {V_low V_up : ℝ → H → ℝ}
    (hVl_cont : ContinuousOn (Function.uncurry V_low) (Icc 0 T ×ˢ univ))
    (hVu_cont : ContinuousOn (Function.uncurry V_up) (Icc 0 T ×ˢ univ))
    (hVl_growth : ∀ t ∈ Icc 0 T, ∀ x : H, |V_low t x| ≤ M * (1 + ‖x‖))
    (hVu_growth : ∀ t ∈ Icc 0 T, ∀ x : H, |V_up t x| ≤ M * (1 + ‖x‖))
    (hdpp_low : HasLowerIsaacsDPP (fun _ ↦ f) (fun _ ↦ L) uSet wSet T V_low)
    (hdpp_up : HasUpperIsaacsDPP (fun _ ↦ f) (fun _ ↦ L) uSet wSet T V_up)
    (hinit : ∀ x : H, V_low 0 x = V_up 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : H, V_low t x = V_up t x := by
  let H_low : H → ℝ := fun p ↦ forwardLowerIsaacs (fun _ ↦ f) (fun _ ↦ L) uSet wSet 0 p
  have hba : ∀ x p : H, ∀ w ∈ wSet,
      BddAbove ((fun u ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) '' uSet) :=
    fun x p w hw ↦ ⟨‖p‖ * M_f + M_L, by
      rintro _ ⟨u, hu, rfl⟩
      exact (le_abs_self _).trans
        (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
          (hf_bd u hu w hw) (hL_bd u hu w hw))⟩
  have hbb : ∀ x p : H, ∀ u ∈ uSet,
      BddBelow ((fun w ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) '' wSet) :=
    fun x p u hu ↦ ⟨-(‖p‖ * M_f + M_L), by
      rintro _ ⟨w, hw, rfl⟩
      linarith [(abs_le.mp (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
        (hf_bd u hu w hw) (hL_bd u hu w hw))).1]⟩
  have hbb_out : ∀ x p : H,
      BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) ''
        uSet)) '' wSet) := fun x p ↦ by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    refine ⟨-(‖p‖ * M_f + M_L), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hlo := (abs_le.mp (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
      (hf_bd u₀ hu₀ w hw) (hL_bd u₀ hu₀ w hw))).1
    exact (by linarith : -(‖p‖ * M_f + M_L) ≤ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u₀ w).trans
      (le_csSup (hba x p w hw) ⟨u₀, hu₀, rfl⟩)
  have hba_out : ∀ x p : H,
      BddAbove ((fun u ↦ sInf ((fun w ↦ isaacsKernel (fun _ ↦ f) (fun _ ↦ L) x p u w) ''
        wSet)) '' uSet) := fun x p ↦ by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    refine ⟨‖p‖ * M_f + M_L, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le (hbb x p u hu) ⟨w₀, hw₀, rfl⟩).trans
      ((le_abs_self _).trans
        (kernel_abs_le (f := fun _ ↦ f) (L := fun _ ↦ L) (x := x) (r := p)
          (hf_bd u hu w₀ hw₀) (hL_bd u hu w₀ hw₀)))
  have hVl_sol := lowerValue_isLocalSolutionOn hU_ne hW_ne hdpp_low hba hbb_out
  have hVu_sol := upperValue_isLocalSolutionOn hU_ne hW_ne hdpp_up hbb hba_out
  have hH_eq : (fun (_ : H) (_ : ℝ) (p : H) ↦
      forwardUpperIsaacs (fun _ ↦ f) (fun _ ↦ L) uSet wSet 0 p) =
      (fun _ _ p ↦ H_low p) := by
    funext _ _ p
    exact hisaacs p
  have hVu_sol' : IsLocalSolutionOn (fun _ _ p ↦ H_low p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ V_up := by
    constructor
    · intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
      have h1 := hVu_sol.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
      have h2 := hisaacs (φx t x)
      dsimp only [H_low, SatisfiesForwardIsaacsCondition, forwardUpperIsaacs,
        forwardLowerIsaacs, isaacsKernel] at h1 h2 ⊢
      linarith
    · intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
      have h1 := hVu_sol.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
      have h2 := hisaacs (φx t x)
      dsimp only [H_low, SatisfiesForwardIsaacsCondition, forwardUpperIsaacs,
        forwardLowerIsaacs, isaacsKernel] at h1 h2 ⊢
      linarith
  have hH_lip : ∀ p q : H, |H_low p - H_low q| ≤ M_f * ‖p - q‖ := fun p q ↦
    forwardLowerIsaacs_lipschitz_p hU_ne hW_ne hf_bd hL_bd
  exact uniqueness_cauchy_linear_growth H_low T M_f M hT hMf hM hH_lip
    V_low V_up hVl_cont hVu_cont hVl_growth hVu_growth
    hVl_sol.1 hVl_sol.2 hVu_sol'.1 hVu_sol'.2 hinit

omit [FiniteDimensional ℝ H] in
/-- **Compact-domain value existence (`V⁻ = V⁺`)** for state-dependent zero-sum differential
games under the Isaacs condition and a local spatial modulus, deduced directly from
`Multidim.comparison_of_bounded_range`. -/
theorem isaacs_value_eq_of_compact_comparison
    {f : H → U → W → H} {L : H → U → W → ℝ} {uSet : Set U} {wSet : Set W}
    {T R : ℝ} {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H}
    (hQc : IsCompact Q) (hopen : TestDomainIsRelativelyOpen Q J X)
    (hQtime : ∀ q ∈ Q, q.1 ∈ Icc 0 T) (hJtime : ∀ t ∈ J, 0 ≤ t)
    (htest : J ×ˢ X ⊆ Q) (hR : 0 ≤ R)
    (hmod : HasLocalSpatialModulus
      (fun x _ p ↦ forwardLowerIsaacs f L uSet wSet x p) X (fun z ↦ |z| ≤ R))
    (hisaacs : ∀ x ∈ X, ∀ p : H, SatisfiesForwardIsaacsCondition f L uSet wSet x p)
    {V_low V_up : ℝ → H → ℝ}
    (hVl_cont : ContinuousOn (Function.uncurry V_low) Q)
    (hVu_cont : ContinuousOn (Function.uncurry V_up) Q)
    (hVl_bdd : ∀ q ∈ Q, |V_low q.1 q.2| ≤ R)
    (hVu_bdd : ∀ q ∈ Q, |V_up q.1 q.2| ≤ R)
    (hVl_sol : IsSolutionOn (fun x _ p ↦ forwardLowerIsaacs f L uSet wSet x p) Q J X V_low)
    (hVu_sol : IsSolutionOn (fun x _ p ↦ forwardUpperIsaacs f L uSet wSet x p) Q J X V_up)
    (hboundary : ∀ q ∈ Q, q ∉ J ×ˢ X → V_low q.1 q.2 = V_up q.1 q.2) :
    ∀ q ∈ Q, V_low q.1 q.2 = V_up q.1 q.2 := by
  have hVu_sol' : IsSolutionOn (fun x _ p ↦ forwardLowerIsaacs f L uSet wSet x p) Q J X V_up := by
    constructor
    · intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
      dsimp only
      rw [← hisaacs x hx (φx t x)]
      exact hVu_sol.1 φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
    · intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
      dsimp only
      rw [← hisaacs x hx (φx t x)]
      exact hVu_sol.2 φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  intro q hq
  exact le_antisymm
    (comparison_of_bounded_range (fun x _ p ↦ forwardLowerIsaacs f L uSet wSet x p) T R
      hQc hopen hQtime hJtime htest hR
      (fun _ _ _ _ _ _ _ _ ↦ le_rfl) hmod
      V_low V_up hVl_cont.upperSemicontinuousOn hVu_cont.lowerSemicontinuousOn
      hVl_bdd hVu_bdd hVl_sol.1 hVu_sol'.2 (fun z hz hzb ↦ (hboundary z hz hzb).le) q hq)
    (comparison_of_bounded_range (fun x _ p ↦ forwardLowerIsaacs f L uSet wSet x p) T R
      hQc hopen hQtime hJtime htest hR
      (fun _ _ _ _ _ _ _ _ ↦ le_rfl) hmod
      V_up V_low hVu_cont.upperSemicontinuousOn hVl_cont.lowerSemicontinuousOn
      hVu_bdd hVl_bdd hVu_sol'.1 hVl_sol.2 (fun z hz hzb ↦ (hboundary z hz hzb).ge) q hq)

end ValueExistence

end ElliottKaltonViscosity

end OptimizationDynamics.DifferentialGame
