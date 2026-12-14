/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Mul
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Prox.SmoothPerturbation

/-!
# Exact ADMM and Douglas–Rachford splitting on the dual

We minimize f(x) + g(z) under A x + B z = c and use the multiplier of
⟪m, A x + B z - c⟫. The two dual objectives are the conjugates
f*(-A* m) + ⟪m,c⟫ and g*(-B* m). The dual graphs use primal witnesses.
The shadow variable for Douglas–Rachford, in the order second dual term then first dual term,
is m - γ B z.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Real values of the dual affine minorants, with the primal effective domain built in. -/
def dualObjectiveValues (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X) (c m : Y) : Set ℝ :=
  (fun x ↦ ⟪m, c - L x⟫_ℝ - f x) '' s

/-- Finite domain of the dual conjugate term f*(-L* m) + ⟪m,c⟫. -/
def dualConjugateDomain (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X) (c : Y) : Set Y :=
  {m | (dualObjectiveValues L f s c m).Nonempty ∧ BddAbove (dualObjectiveValues L f s c m)}

/-- Real restriction of the dual conjugate term to its effective domain. -/
noncomputable def dualConjugateOn (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X) (c m : Y) : ℝ :=
  sSup (dualObjectiveValues L f s c m)

/-- The dual subgradient graph witnessed by primal minimizers of f(x) + ⟪m,Lx⟫. -/
def dualSubgradientImage (L : X →L[ℝ] Y) (f : X → ℝ) (s : Set X) (c : Y) :
    SetValuedOperator Y :=
  fun m ↦ {w | ∃ x, -(L.adjoint m) ∈ subdifferentialOn f s x ∧ w = c - L x}

/-- A primal witness gives a supporting affine function of the conjugate on its finite domain. -/
theorem dualSubgradientImage_le_subdifferentialOn (L : X →L[ℝ] Y)
    (f : X → ℝ) (s : Set X) (c : Y) :
    dualSubgradientImage L f s c ≤
      subdifferentialOn (dualConjugateOn L f s c) (dualConjugateDomain L f s c) := by
  intro m w hw
  obtain ⟨x, ⟨hx, hsub⟩, rfl⟩ := hw
  let a := ⟪m, c - L x⟫_ℝ - f x
  have ha : a ∈ dualObjectiveValues L f s c m := ⟨x, hx, rfl⟩
  have hupper : a ∈ upperBounds (dualObjectiveValues L f s c m) := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hsub z hz
    rw [inner_neg_left, L.adjoint_inner_left, map_sub, inner_sub_right] at h
    dsimp [a]
    rw [inner_sub_right, inner_sub_right]
    linarith
  have hvalue : dualConjugateOn L f s c m = a := csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨a, ha⟩ hupper (fun b hb ↦ ⟨a, ha, hb⟩)
  refine ⟨⟨⟨a, ha⟩, ⟨a, hupper⟩⟩, fun μ hμ ↦ ?_⟩
  have h := le_csSup hμ.2 (show ⟪μ, c - L x⟫_ℝ - f x ∈ dualObjectiveValues L f s c μ
    from ⟨x, hx, rfl⟩)
  rw [hvalue, ← real_inner_comm (c - L x) (μ - m), inner_sub_left]
  change _ ≤ dualConjugateOn L f s c μ at h
  dsimp [a]
  linarith

/-- One block objective for the exact alternating direction method of multipliers. -/
noncomputable def admmBlockObjective (L : X →L[ℝ] Y) (f : X → ℝ) (γ : ℝ) (b : Y) (x : X) : ℝ :=
  f x + (γ / 2) * ‖L x + b‖ ^ 2

/-- A block minimizer is characterized by the adjoint of the affine residual. -/
theorem isMinOn_admmBlockObjective_iff (L : X →L[ℝ] Y)
    {f : X → ℝ} {s : Set X} {γ : ℝ} {b : Y} {x : X}
    (hf : ConvexOn ℝ s f) (hγ : 0 ≤ γ) (hx : x ∈ s) :
    IsMinOn (admmBlockObjective L f γ b) s x ↔
      -(L.adjoint (γ • (L x + b))) ∈ subdifferentialOn f s x := by
  let a : X →ᵃ[ℝ] Y := L.toLinearMap.toAffineMap + AffineMap.const ℝ X b
  have ha (u : X) : a u = L u + b := rfl
  have hn : ConvexOn ℝ (univ : Set Y) (fun u ↦ ‖u‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun {_} _ ↦ norm_nonneg _) 2
  have hconv : ConvexOn ℝ s (fun u ↦ (γ / 2) * ‖L u + b‖ ^ 2) := by
    have h := ((hn.comp_affineMap a).smul (div_nonneg hγ zero_le_two)).subset
      (by simp : s ⊆ a ⁻¹' univ) hf.1
    simpa only [Function.comp_apply, ha, smul_eq_mul] using h
  have hd : HasFDerivAt (fun u ↦ (γ / 2) * ‖L u + b‖ ^ 2)
      (innerSL ℝ (L.adjoint (γ • (L x + b)))) x := by
    have h := (((L.hasFDerivAt (x := x)).add_const b).norm_sq).const_mul (γ / 2)
    convert h using 1
    ext u
    simp only [innerSL_apply_apply, L.adjoint_inner_left, real_inner_smul_left, smul_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply]
    ring
  exact isMinOn_add_iff_neg_mem_subdifferentialOn hf hconv hd hx

/-- An exact ADMM transition from multiplier m and second block z to m', z'.
The auxiliary variable x' is the first block updated by the transition. -/
structure IsADMMUpdate (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (f : X → ℝ) (g : Z → ℝ) (s : Set X) (t : Set Z) (γ : ℝ)
    (z : Z) (m : Y) (x' : X) (z' : Z) (m' : Y) : Prop where
  first_mem : x' ∈ s
  second_mem : z' ∈ t
  first_min : IsMinOn (admmBlockObjective A f γ (B z - c + γ⁻¹ • m)) s x'
  second_min : IsMinOn (admmBlockObjective B g γ (A x' - c + γ⁻¹ • m)) t z'
  multiplier : m' = m + γ • (A x' + B z' - c)

namespace IsADMMUpdate

variable {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
  {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z} {γ : ℝ}
  {z z' : Z} {m m' : Y} {x' : X}

omit [CompleteSpace Z] in
/-- The first block provides the subgradient at the intermediate multiplier. -/
theorem first_subgradient (h : IsADMMUpdate A B c f g s t γ z m x' z' m')
    (hf : ConvexOn ℝ s f) (hγ : 0 < γ) :
    -(A.adjoint (m + γ • (A x' + B z - c))) ∈ subdifferentialOn f s x' := by
  have hd := (isMinOn_admmBlockObjective_iff A hf hγ.le h.first_mem).mp h.first_min
  rw [show γ • (A x' + (B z - c + γ⁻¹ • m)) = m + γ • (A x' + B z - c) by
    rw [show A x' + (B z - c + γ⁻¹ • m) = (A x' + B z - c) + γ⁻¹ • m by abel,
      smul_add, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, add_comm]] at hd
  exact hd

omit [CompleteSpace X] in
/-- The second block satisfies dual consistency at the new multiplier. -/
theorem second_subgradient (h : IsADMMUpdate A B c f g s t γ z m x' z' m')
    (hg : ConvexOn ℝ t g) (hγ : 0 < γ) :
    -(B.adjoint m') ∈ subdifferentialOn g t z' := by
  have hd := (isMinOn_admmBlockObjective_iff B hg hγ.le h.second_mem).mp h.second_min
  rw [show γ • (B z' + (A x' - c + γ⁻¹ • m)) = m' by
    rw [h.multiplier, show B z' + (A x' - c + γ⁻¹ • m) =
      (A x' + B z' - c) + γ⁻¹ • m by abel,
      smul_add, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, add_comm]] at hd
  exact hd

/-- An exact ADMM transition is one Douglas–Rachford step on the two dual subdifferentials,
    as in [eckstein1992]. A consistent starting pair supplies the first resolvent value. The
    subsequent pair is always consistent by the second block's optimality condition. -/
@[main_result, cite eckstein1992 "ADMM as Douglas–Rachford splitting on the dual"
  (relation := specializes)]
theorem admm_eq_douglasRachfordStep (h : IsADMMUpdate A B c f g s t γ z m x' z' m')
    (hf : ConvexOn ℝ s f) (hγ : 0 < γ)
    (hstart : -(B.adjoint m) ∈ subdifferentialOn g t z)
    {JF JG : Y → Y}
    (hJF : (subdifferentialOn (dualConjugateOn A f s c)
      (dualConjugateDomain A f s c)).IsResolvent γ JF)
    (hJG : (subdifferentialOn (dualConjugateOn B g t 0)
      (dualConjugateDomain B g t 0)).IsResolvent γ JG) :
    douglasRachfordStep JG JF (m - γ • B z) = m' - γ • B z' := by
  let w := m - γ • B z
  let q := m + γ • (A x' + B z - c)
  have hresG : γ⁻¹ • (w - m) ∈ dualSubgradientImage B g t 0 m := by
    refine ⟨z, hstart, ?_⟩
    rw [show w - m = γ • (-B z) by dsimp [w]; simp only [smul_neg]; abel,
      smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, zero_sub]
  have hG := (hJG.eq_of_residual_mem (isMonotone_subdifferentialOn _ _) hγ
    (dualSubgradientImage_le_subdifferentialOn B g t 0 _ hresG)).symm
  have href : reflected JG w = m + γ • B z := by
    rw [reflected, hG]
    dsimp [w]
    module
  have hresF : γ⁻¹ • (reflected JG w - q) ∈ dualSubgradientImage A f s c q := by
    refine ⟨x', h.first_subgradient hf hγ, ?_⟩
    rw [href, show m + γ • B z - q = γ • (c - A x') by dsimp [q]; module,
      smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  have hF := (hJF.eq_of_residual_mem (isMonotone_subdifferentialOn _ _) hγ
    (dualSubgradientImage_le_subdifferentialOn A f s c _ hresF)).symm
  change douglasRachfordStep JG JF w = _
  rw [douglasRachfordStep, hF, hG, h.multiplier]
  dsimp [w, q]
  module

end IsADMMUpdate

/-- From a consistent initialization, the ADMM shadow trajectory is the iteration of the
    dual Douglas–Rachford operator. -/
theorem admm_shadow_eq_douglasRachfordIterate
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z} {γ : ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g) (hγ : 0 < γ)
    {x : ℕ → X} {z : ℕ → Z} {m : ℕ → Y}
    (hstep : ∀ n, IsADMMUpdate A B c f g s t γ (z n) (m n) (x (n + 1)) (z (n + 1)) (m (n + 1)))
    (hstart : -(B.adjoint (m 0)) ∈ subdifferentialOn g t (z 0))
    {JF JG : Y → Y}
    (hJF : (subdifferentialOn (dualConjugateOn A f s c)
      (dualConjugateDomain A f s c)).IsResolvent γ JF)
    (hJG : (subdifferentialOn (dualConjugateOn B g t 0)
      (dualConjugateDomain B g t 0)).IsResolvent γ JG) (n : ℕ) :
    m n - γ • B (z n) = (douglasRachfordStep JG JF)^[n] (m 0 - γ • B (z 0)) := by
  have hconsistent (k : ℕ) : -(B.adjoint (m k)) ∈ subdifferentialOn g t (z k) :=
    match k with
    | 0 => hstart
    | k + 1 => (hstep k).second_subgradient hg hγ
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih,
      (hstep n).admm_eq_douglasRachfordStep hf hγ (hconsistent n) hJF hJG]

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

export Splitting (dualObjectiveValues dualConjugateDomain dualConjugateOn dualSubgradientImage
  dualSubgradientImage_le_subdifferentialOn admmBlockObjective isMinOn_admmBlockObjective_iff
  IsADMMUpdate admm_shadow_eq_douglasRachfordIterate)

namespace IsADMMUpdate
export Splitting.IsADMMUpdate (first_subgradient second_subgradient admm_eq_douglasRachfordStep)
end IsADMMUpdate

@[deprecated (since := "2026-12-13")]
alias Splitting.IsADMMUpdate.douglasRachford_eq :=
  Splitting.IsADMMUpdate.admm_eq_douglasRachfordStep

@[deprecated (since := "2026-12-13")]
alias Splitting.admm_shadow_eq_iterate_douglasRachford :=
  Splitting.admm_shadow_eq_douglasRachfordIterate

@[deprecated (since := "2026-12-13")]
alias IsADMMUpdate.douglasRachford_eq := Splitting.IsADMMUpdate.admm_eq_douglasRachfordStep

@[deprecated (since := "2026-12-13")]
alias admm_shadow_eq_iterate_douglasRachford := Splitting.admm_shadow_eq_douglasRachfordIterate

end OptimizationDynamics
