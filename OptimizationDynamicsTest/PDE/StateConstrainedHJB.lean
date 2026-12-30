/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.StateConstrainedHJB
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for State-Constrained HJB Equations (Soner 1986)

1. **Exact 1D constrained control solution on `[0, 1]`**:
   `ẋ = a ∈ [-1, 1]`, discount `λ = 1`, running cost `l(x, a) = x` (reward `r = -x`).
   The exact reward value function `W(x) = 1 - x - e^{-x}` (equivalently cost
   `V(x) = x - 1 + e^{-x}`) is proved to be a constrained viscosity solution of
   `W - |W'| + x = 0` on `[0, 1]`, and `soner_uniqueness_convex` forces every continuous
   constrained viscosity solution to equal `W` on `[0, 1]` with **no boundary condition**.
2. **2D closed unit ball `closedBall 0 1`**: verifies `hasInwardCone_closedBall` and
   `soner_comparison_bounded` directly.
3. **Outward-boundary counterexample (`f = +1` on `[0, 1]`)**:
   - `W₀(x) = -x - 1` and `W₁(x) = -x - 1 + e^x` are two distinct classical solutions of
     `W - W' + x = 0` on `(0, 1)` when the boundary subsolution condition at `x = 1` is dropped.
   - No `C¹` function on `[0, 1]` can satisfy `IsConstrainedSubsol` at `x = 1` for
     `W - W' + x = 0`.
-/

@[expose] public section

namespace OptimizationDynamicsTest.PDE.StateConstrained

open Set Filter Topology
open OptimizationDynamics.PDE.HamiltonJacobi
open OptimizationDynamics.PDE.Viscosity.StateConstrained

def Ω1 : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 1}

private theorem Ω1_isCompact : IsCompact Ω1 := by
  have heq : Ω1 = Set.univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) 1 := by
    ext x; simp [Ω1, Pi.le_def]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem Ω1_convex : Convex ℝ Ω1 := fun x hx y hy a b ha hb hab ↦ by
  dsimp [Ω1] at hx hy ⊢
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

private theorem Ω1_interior_ne : (interior Ω1).Nonempty := by
  refine ⟨fun _ ↦ 1 / 2, mem_interior.mpr ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1}, ?_, ?_, ?_⟩⟩
  · intro x hx; exact ⟨hx.1.le, hx.2.le⟩
  · exact isOpen_lt continuous_const (continuous_apply 0) |>.inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  · constructor <;> norm_num

/-- Exact reward value function `W(x) = 1 - x - e^{-x}` on `[0, 1]`. -/
noncomputable def exactW (x : Fin 1 → ℝ) : ℝ := 1 - x 0 - Real.exp (-x 0)

def ham1D (x p : Fin 1 → ℝ) : ℝ := -|p 0| + x 0

private theorem exactW_hasFDerivAt (x : Fin 1 → ℝ) :
    HasFDerivAt exactW (dotCLM (fun _ ↦ Real.exp (-x 0) - 1)) x := by
  have h0 : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0) (dotCLM (Pi.single (0 : Fin 1) (1 : ℝ))) x :=
    (dotCLM (Pi.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [dotCLM_apply])
  have h1 : HasFDerivAt (fun z : Fin 1 → ℝ ↦ 1 - z 0)
      (-dotCLM (Pi.single (0 : Fin 1) (1 : ℝ))) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub h0).congr_fderiv (by ext w; simp)
  have h2 : HasFDerivAt (fun z : Fin 1 → ℝ ↦ Real.exp (-z 0))
      (Real.exp (-x 0) • (-dotCLM (Pi.single (0 : Fin 1) (1 : ℝ)))) x :=
    HasFDerivAt.exp h0.neg
  refine (h1.sub h2).congr_fderiv ?_
  ext w; simp [dotCLM_apply]; ring

/-- `exactW(x) = 1 - x - e^{-x}` is a constrained viscosity solution of `W - |W'| + x = 0`
on `[0, 1]` with **no boundary condition prescribed**. -/
theorem exactW_isConstrainedViscSol :
    IsConstrainedViscSol Ω1 (fun x r q ↦ 1 * r + ham1D x q) exactW := by
  have hcont : ContinuousOn exactW Ω1 :=
    ((continuous_const.sub (continuous_apply 0)).sub
      (Real.continuous_exp.comp (continuous_apply 0).neg)).continuousOn
  have hcl : IsClosed Ω1 := Ω1_isCompact.isClosed
  refine ⟨hcont, ?_, ?_⟩
  · -- Constrained subsolution on ALL of `[0, 1]` (including `x = 0` and `x = 1`!).
    intro x₀ hx₀ φ q hφ hmax
    rw [hcl.closure_eq] at hx₀
    dsimp only [exactW, ham1D]
    by_cases hx0 : x₀ 0 = 0
    · rw [hx0]; simp [abs_nonneg (q 0)]
    have hxpos : 0 < x₀ 0 := lt_of_le_of_ne hx₀.1 (Ne.symm hx0)
    have hD_neg : q 0 ≤ Real.exp (-x₀ 0) - 1 := by
      have hfd := (exactW_hasFDerivAt x₀).sub hφ
      have heq0 : (fun _ : Fin 1 ↦ x₀ 0 + (0 : ℝ)) = x₀ := by
        funext i; fin_cases i; simp
      have hlin : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ x₀ 0 + t)) (fun _ ↦ 1) 0 := by
        have hf : HasFDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ x₀ 0 + t))
            (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 :=
          (hasFDerivAt_pi (𝕜 := ℝ)).mpr fun _ ↦
            ((hasFDerivAt_const (𝕜 := ℝ) (x₀ 0) 0).add (hasFDerivAt_id (𝕜 := ℝ) 0))
              |>.congr_fderiv (by ext; simp)
        exact hf.hasDerivAt.congr_deriv (by funext; simp)
      have h1d : HasDerivAt (fun t : ℝ ↦ exactW (fun _ ↦ x₀ 0 + t) - φ (fun _ ↦ x₀ 0 + t))
          ((Real.exp (-x₀ 0) - 1) - q 0) 0 := by
        have hcomp := (heq0.symm ▸ hfd).comp_hasDerivAt 0 hlin
        exact hcomp.congr_deriv (by simp [dotCLM_apply])
      by_contra hlt; push Not at hlt
      have hslope := hasDerivAt_iff_tendsto_slope.mp h1d
      have hneg_sl : ∀ᶠ t in 𝓝[<] (0 : ℝ), (exactW (fun _ ↦ x₀ 0 + t) -
          φ (fun _ ↦ x₀ 0 + t) - (exactW x₀ - φ x₀)) / t < 0 := by
        have hlt_ev := (hslope.mono_left
          (nhdsWithin_mono 0 (fun t (ht : t < 0) ↦ ht.ne))).eventually
          (gt_mem_nhds (sub_neg.mpr hlt))
        filter_upwards [hlt_ev] with t ht
        have heq_f : exactW (fun _ ↦ x₀ 0 + 0) - φ (fun _ ↦ x₀ 0 + 0) = exactW x₀ - φ x₀ := by
          rw [heq0]
        simpa only [slope_def_field, sub_zero, heq_f] using ht
      have hnonpos : ∀ᶠ t in 𝓝[<] (0 : ℝ), exactW (fun _ ↦ x₀ 0 + t) -
          φ (fun _ ↦ x₀ 0 + t) - (exactW x₀ - φ x₀) ≤ 0 := by
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmax
        have hε : 0 < min ρ (x₀ 0) := lt_min hρ hxpos
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)] with t ht
        have hmem : (fun _ : Fin 1 ↦ x₀ 0 + t) ∈ Metric.ball x₀ ρ ∩ Ω1 := by
          refine ⟨?_, ⟨by linarith [ht.1, min_le_right ρ (x₀ 0)],
            by linarith [hx₀.2, ht.2]⟩⟩
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]; intro i; fin_cases i
          have hsub : x₀ 0 + t - x₀ 0 = t := by ring
          change |x₀ 0 + t - x₀ 0| < ρ
          rw [hsub, abs_of_neg ht.2]; linarith [ht.1, min_le_left ρ (x₀ 0)]
        have := hball hmem
        change exactW (fun _ ↦ x₀ 0 + t) - φ (fun _ ↦ x₀ 0 + t) ≤ exactW x₀ - φ x₀ at this
        linarith
      obtain ⟨t, ht0, hns, htnp⟩ :=
        (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0)
          (hneg_sl.and hnonpos)).exists
      have hge0 : 0 ≤ (exactW (fun _ ↦ x₀ 0 + t) - φ (fun _ ↦ x₀ 0 + t) -
          (exactW x₀ - φ x₀)) / t := div_nonneg_of_nonpos htnp (le_of_lt ht0)
      linarith
    have hexp : Real.exp (-x₀ 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx₀.1])
    have habs : |q 0| = -q 0 := abs_of_nonpos (by linarith)
    rw [habs]; linarith
  · -- Classical supersolution on `interior Ω1`!
    refine isConstrainedSupersol_of_hasFDerivAt
      (fun x _ ↦ exactW_hasFDerivAt x) (fun x hx ↦ ?_)
    have hx_nn : 0 ≤ x 0 := (interior_subset hx).1
    have hexp : Real.exp (-x 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp only [exactW, ham1D]
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Uniqueness on `[0, 1]` with **zero boundary condition** via `soner_uniqueness_convex`. -/
theorem exactW_is_unique_constrained_sol {W' : (Fin 1 → ℝ) → ℝ}
    (hW' : IsConstrainedViscSol Ω1 (fun x r q ↦ 1 * r + ham1D x q) W') :
    ∀ x ∈ Ω1, W' x = exactW x :=
  soner_uniqueness_convex Ω1_isCompact Ω1_convex Ω1_interior_ne
    (lam := 1) (L_x := 1) (L_p := 1) zero_lt_one zero_le_one zero_le_one
    (fun x _ y _ p ↦ by
      dsimp only [ham1D]
      have h1 : |-|p 0| + x 0 - (-|p 0| + y 0)| = |x 0 - y 0| := by
        rw [show -|p 0| + x 0 - (-|p 0| + y 0) = x 0 - y 0 by ring]
      rw [h1]
      exact (abs_le_norm_pi (x - y) 0).trans ((norm_le_hjNorm _).trans
        (by nlinarith [hjNorm_nonneg p, hjNorm_nonneg (x - y)])))
    (fun x _ p q ↦ by
      dsimp only [ham1D]
      have h1 : |-|p 0| + x 0 - (-|q 0| + x 0)| = abs (|q 0| - |p 0|) := by
        rw [show -|p 0| + x 0 - (-|q 0| + x 0) = |q 0| - |p 0| by ring]
      rw [h1, one_mul]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans
        (by rw [abs_sub_comm]; exact (abs_le_norm_pi (p - q) 0).trans (norm_le_hjNorm _)))
    hW' exactW_isConstrainedViscSol

/-- **2D closed unit ball test:** `closedBall 0 1 ⊆ ℝ²` satisfies `HasInwardCone` and
`soner_comparison_bounded` applies directly (e.g., `u ≤ v` for constant sub/supersolutions). -/
example {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContinuousOn u (Metric.closedBall 0 1))
    (hv : ContinuousOn v (Metric.closedBall 0 1))
    (hsub : IsConstrainedSubsol (Metric.closedBall 0 1) (fun _ r q ↦ r + hjNorm q) u)
    (hsup : IsConstrainedSupersol (Metric.closedBall 0 1) (fun _ r q ↦ r + hjNorm q) v) :
    ∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1, u x ≤ v x :=
  soner_comparison_bounded (H := fun _ q ↦ hjNorm q)
    (isCompact_closedBall 0 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (hasInwardCone_closedBall 0 zero_lt_one)
    (lam := 1) (L_x := 0) (L_p := 1) zero_lt_one le_rfl zero_le_one
    (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ p q ↦ by
      rw [one_mul]
      have h1 := hjNorm_add_le (p - q) q; rw [sub_add_cancel] at h1
      have h2 := hjNorm_add_le (q - p) p; rw [sub_add_cancel, hjNorm_sub_comm] at h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩)
    hu hv (by simpa using hsub) (by simpa using hsup)

/-- **Counterexample (outward-pushing dynamics `f(x, a) = +1` on `[0, 1]`):**
Without the boundary subsolution condition at `x = 1`, the HJB equation `W - W' + x = 0`
has **two distinct classical solutions** on `(0, 1)`: `W₀(x) = -x - 1` and
`W₁(x) = -x - 1 + e^x`. -/
theorem outward_nonunique_on_interior :
    let W₀ : ℝ → ℝ := fun x ↦ -x - 1
    let W₁ : ℝ → ℝ := fun x ↦ -x - 1 + Real.exp x
    (∀ x : ℝ, W₀ x - deriv W₀ x + x = 0) ∧
    (∀ x : ℝ, W₁ x - deriv W₁ x + x = 0) ∧
    W₀ (1 / 2) ≠ W₁ (1 / 2) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have h : HasDerivAt (fun t : ℝ ↦ -t - 1) (-1) x := (hasDerivAt_id x).neg.sub_const 1
    rw [h.deriv]; ring
  · have h : HasDerivAt (fun t : ℝ ↦ -t - 1 + Real.exp t) (-1 + Real.exp x) x :=
      ((hasDerivAt_id x).neg.sub_const 1).add (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  · dsimp; linarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Counterexample (no constrained subsolution exists at an outward boundary):**
For `W - W' + x = 0` on `[0, 1]`, **no** continuous function `W` that is differentiable
from the left at `x = 1` (or even Lipschitz near `x = 1`!) can satisfy
`IsConstrainedSubsol Ω1 (fun x r q ↦ r - q 0 + x 0) W`. -/
theorem outward_no_constrained_subsol {W : (Fin 1 → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Ω1, W x - W (fun _ ↦ 1) ≤ L * (1 - x 0)) :
    ¬ IsConstrainedSubsol Ω1 (fun x r q ↦ r - q 0 + x 0) W := by
  intro hsub
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hx₁ : x₁ ∈ closure Ω1 := subset_closure ⟨zero_le_one, le_rfl⟩
  let q₀ : ℝ := -(max (-(W x₁ + 1)) 0 + L + 1)
  let φ : (Fin 1 → ℝ) → ℝ := fun x ↦ q₀ * (x 0 - 1)
  have hφ : HasFDerivAt φ (dotCLM (fun _ ↦ q₀)) x₁ := by
    have h0 : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0 - 1)
        (dotCLM (Pi.single (0 : Fin 1) (1 : ℝ))) x₁ :=
      (((dotCLM (Pi.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [dotCLM_apply])).sub
          (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x₁)).congr_fderiv (by ext w; simp)
    refine (h0.const_mul q₀).congr_fderiv ?_
    ext w; simp [dotCLM_apply]
  have hmax : ∀ᶠ x in 𝓝[Ω1] x₁, W x - φ x ≤ W x₁ - φ x₁ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h1 := hlip x hx
    dsimp only [φ, x₁]
    have hq_le : q₀ ≤ -L := by
      dsimp [q₀]; linarith [le_max_right (-(W (fun _ ↦ 1) + 1)) 0]
    have hdx : 0 ≤ 1 - x 0 := by linarith [hx.2]
    nlinarith
  have hres := hsub x₁ hx₁ φ (fun _ ↦ q₀) hφ hmax
  dsimp only [x₁, q₀] at hres
  linarith [le_max_left (-(W (fun _ ↦ 1) + 1)) 0, hL]

end OptimizationDynamicsTest.PDE.StateConstrained
