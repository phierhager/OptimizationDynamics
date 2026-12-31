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

open Set Filter Topology MeasureTheory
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

/-- **Closed unbounded domain test:** half-line `Ω_half = [0, ∞) ⊆ ℝ` satisfies
`HasUniformInwardCone` and `soner_comparison_closed` applies to arbitrary bounded continuous
subsolutions and bounded uniformly continuous supersolutions (no compactness, no boundary data). -/
def Ω_half : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}

theorem hasUniformInwardCone_halfLine : HasUniformInwardCone Ω_half := by
  refine ⟨1, 1 / 2, 1, zero_lt_one, by norm_num, zero_le_one, fun _ _ ↦ ?_⟩
  refine ⟨fun _ ↦ 1, by simp [hjNorm, hjNormSq], fun x hx _ t ht w hw ↦ ?_⟩
  refine mem_interior.mpr ⟨{y : Fin 1 → ℝ | 0 < y 0},
    fun _ hy ↦ by change (0 : ℝ) ≤ _; exact le_of_lt hy,
    isOpen_lt continuous_const (continuous_apply 0), ?_⟩
  change 0 < x 0 + t * 1 + w 0
  have hwt : |w 0| < t * (1 / 2) := by
    have h1 : |w 0| ≤ hjNorm w := (abs_le_norm_pi w 0).trans (norm_le_hjNorm w)
    exact h1.trans_lt hw
  have hwx : 0 ≤ x 0 := hx
  linarith [(abs_lt.mp hwt).1, ht.1]

theorem halfLine_comparison {u v : (Fin 1 → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_cont : ContinuousOn u Ω_half) (hv_uc : UniformContinuousOn v Ω_half)
    (hu_bdd : ∀ x ∈ Ω_half, |u x| ≤ M) (hv_bdd : ∀ x ∈ Ω_half, |v x| ≤ M)
    (hsub : IsConstrainedSubsol Ω_half (fun _ r q ↦ 1 * r + hjNorm q) u)
    (hsup : IsConstrainedSupersol Ω_half (fun _ r q ↦ 1 * r + hjNorm q) v) :
    ∀ x ∈ Ω_half, u x ≤ v x :=
  soner_comparison_closed (H := fun _ q ↦ hjNorm q)
    (isClosed_le continuous_const (continuous_apply 0))
    ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩ hasUniformInwardCone_halfLine
    zero_lt_one le_rfl zero_le_one hM
    (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ p q ↦ by
      rw [one_mul]
      have h1 := hjNorm_add_le (p - q) q; rw [sub_add_cancel] at h1
      have h2 := hjNorm_add_le (q - p) p; rw [sub_add_cancel, hjNorm_sub_comm] at h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩)
    hu_cont hv_uc hu_bdd hv_bdd hsub hsup

/-- **End-to-End 1D State-Constrained Control Verification:**
for `ẋ = a ∈ [-1, 1]` on `Ω1 = [0, 1]`, `λ = 1`, `r(x, a) = -x 0`,
`ctrlValue Ω1 f1 r1 1` equals `exactW(x) = 1 - x - e^{-x}` everywhere on `[0, 1]`
via `ctrlValue_isConstrainedViscSol` — with **no** `hconcat`, **no** `hconst`, **no** `hW_cont`,
and **no** boundary condition prescribed! -/
theorem exactW_eq_ctrlValue :
    let A1 := Icc (-1 : ℝ) 1
    let f1 : (Fin 1 → ℝ) → A1 → (Fin 1 → ℝ) := fun _ a ↦ fun _ ↦ (a : ℝ)
    let r1 : (Fin 1 → ℝ) → A1 → ℝ := fun x _ ↦ -x 0
    ∀ x ∈ Ω1, ctrlValue Ω1 f1 r1 1 x = exactW x := by
  intro A1 f1 r1
  have : CompactSpace A1 := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty A1 := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hstay : ∀ x ∈ Ω1, Nonempty (ViableTraj Ω1 f1 x) := fun x hx ↦
    ⟨{ x := fun _ ↦ x
       α := fun _ ↦ ⟨0, by norm_num, by norm_num⟩
       cont_x := continuousOn_const
       meas_f := aestronglyMeasurable_const
       meas_α := fun _ _ ↦ aestronglyMeasurable_const
       init := rfl
       ode := fun _ _ ↦ by
         have hz : (fun _ : ℝ ↦ f1 x ⟨0, by norm_num, by norm_num⟩) = fun _ ↦ (0 : Fin 1 → ℝ) :=
           rfl
         rw [hz, integral_zero, add_zero]
       viable := fun _ _ ↦ hx }⟩
  have hsteer : ∀ x ∈ Ω1, ∀ y ∈ Ω1,
      ∃ τ : ViableTraj Ω1 f1 x, τ.x |x 0 - y 0| = y := fun x hx y hy ↦ by
    let T : ℝ := |x 0 - y 0|
    have hT_nn : 0 ≤ T := abs_nonneg _
    let dir : ℝ := if x 0 ≤ y 0 then 1 else -1
    have hdir_mem : dir ∈ A1 := by
      dsimp only [dir, A1]; split_ifs <;> constructor <;> norm_num
    have hdir_T : dir * T = y 0 - x 0 := by
      dsimp only [dir, T]; split_ifs with hxy
      · rw [abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_pos (by linarith)]; ring
    have hlin_mem : ∀ t ∈ Icc (0 : ℝ) T, (fun _ : Fin 1 ↦ x 0 + dir * t) ∈ Ω1 := fun t ht ↦ by
      change x 0 + dir * t ∈ Icc (0 : ℝ) 1
      by_cases hxy : x 0 ≤ y 0
      · have hd : dir = 1 := by dsimp [dir]; exact ite_eq_left hxy
        rw [hd] at hdir_T ⊢; constructor <;> linarith [hx.1, hy.2, ht.1, ht.2, hdir_T]
      · have hd : dir = -1 := by dsimp [dir]; exact ite_eq_right hxy
        rw [hd] at hdir_T ⊢; constructor <;> linarith [hx.2, hy.1, ht.1, ht.2, hdir_T]
    have hcont_seg : ContinuousOn (fun t : ℝ ↦ if t ≤ T then (fun _ : Fin 1 ↦ x 0 + dir * t)
        else y) (Ici 0) := by
      refine ContinuousOn.if ?_
        (continuous_pi fun _ ↦
          continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        continuousOn_const
      intro t ht
      have h1 : t ∈ frontier (Iic T) := by
        simpa only [show {s : ℝ | s ≤ T} = Iic T from rfl] using ht.2
      have hteq : t = T := le_antisymm
        (isClosed_Iic.closure_subset_iff.mpr Subset.rfl h1.1)
        (isClosed_Ici.closure_subset_iff.mpr (fun s hs ↦ le_of_lt (not_le.mp hs))
          (by have h1' : t ∈ frontier (Iic T)ᶜ := by rwa [frontier_compl]
              exact h1'.1))
      subst hteq; funext i; fin_cases i; change x 0 + dir * T = y 0; linarith [hdir_T]
    let a_fn : ℝ → A1 := fun t ↦ if t ≤ T then ⟨dir, hdir_mem⟩ else ⟨0, by norm_num, by norm_num⟩
    have hf_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ f1 (if t ≤ T then (fun _ ↦ x 0 + dir * t) else y) (a_fn t))
        (volume.restrict (Ici 0)) := by
      have hm : Measurable (fun t : ℝ ↦ (if t ≤ T then dir else (0 : ℝ))) :=
        Measurable.ite measurableSet_Iic measurable_const measurable_const
      have : (fun t : ℝ ↦ f1 (if t ≤ T then (fun _ ↦ x 0 + dir * t) else y) (a_fn t)) =
          fun t ↦ fun _ ↦ if t ≤ T then dir else 0 := by
        funext t i; dsimp only [f1, a_fn]; split_ifs <;> rfl
      rw [this]
      exact (Measurable.of_eval fun _ ↦ hm).aestronglyMeasurable
    have hα_meas : ∀ (l : (Fin 1 → ℝ) → A1 → ℝ), Continuous (Function.uncurry l) →
        AEStronglyMeasurable
          (fun t : ℝ ↦ l (if t ≤ T then (fun _ ↦ x 0 + dir * t) else y) (a_fn t))
          (volume.restrict (Ici 0)) := fun l hl ↦ by
      have hsplit : (volume.restrict (Ici (0 : ℝ))) =
          volume.restrict (Icc 0 T) + volume.restrict (Ioi T) := by
        rw [← Measure.restrict_union (Iic_disjoint_Ioi le_rfl |>.mono_left Icc_subset_Iic_self)
          measurableSet_Ioi, Icc_union_Ioi_eq_Ici hT_nn]
      rw [hsplit]
      refine AEStronglyMeasurable.add_measure ?_ ?_
      · have hc : ContinuousOn (fun t : ℝ ↦ l (fun _ ↦ x 0 + dir * t) ⟨dir, hdir_mem⟩)
            (Icc 0 T) :=
          hl.comp_continuousOn
            ((continuous_pi fun _ ↦ continuous_const.add
              (continuous_const.mul continuous_id)).continuousOn.prodMk continuousOn_const)
        refine (hc.aestronglyMeasurable measurableSet_Icc).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        dsimp only [a_fn]; simp only [ht.2, ↓reduceIte]
      · refine (aestronglyMeasurable_const (b := l y ⟨0, by norm_num, by norm_num⟩)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        dsimp only [a_fn]; simp only [not_le.mpr ht, ↓reduceIte]
    refine ⟨{
      x := fun t ↦ if t ≤ T then (fun _ ↦ x 0 + dir * t) else y
      α := a_fn
      cont_x := hcont_seg
      meas_f := hf_meas
      meas_α := hα_meas
      init := by funext i; fin_cases i; simp [hT_nn]
      ode := fun t ht ↦ by
        have hm_dir : ∀ s ∈ Ioc (0 : ℝ) t,
            f1 (if s ≤ T then (fun _ ↦ x 0 + dir * s) else y) (a_fn s) =
              fun _ : Fin 1 ↦ (if s ≤ T then dir else (0 : ℝ)) := fun s _ ↦ by
          funext i; dsimp only [f1, a_fn]; split_ifs <;> rfl
        rw [setIntegral_congr_fun measurableSet_Ioc hm_dir]
        have hint_r : IntegrableOn (fun s : ℝ ↦ if s ≤ T then dir else (0 : ℝ))
            (Ioc 0 t) volume :=
          (integrableOn_const (C := 1) (by exact measure_Ioc_lt_top.ne)).mono'
            ((Measurable.ite measurableSet_Iic measurable_const measurable_const)
              |>.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun s ↦ by
              rw [Real.norm_eq_abs]; split_ifs
              · dsimp [dir]; split_ifs <;> norm_num
              · norm_num)
        have hint_pi : IntegrableOn
            (fun s : ℝ ↦ fun _ : Fin 1 ↦ if s ≤ T then dir else (0 : ℝ)) (Ioc 0 t) volume :=
          (integrableOn_const (C := 1) (by exact measure_Ioc_lt_top.ne)).mono'
            ((Measurable.of_eval fun _ ↦
              Measurable.ite measurableSet_Iic measurable_const measurable_const)
                |>.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun s ↦ by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; fin_cases j
              change |if s ≤ T then dir else (0 : ℝ)| ≤ 1; split_ifs
              · dsimp [dir]; split_ifs <;> norm_num
              · norm_num)
        have heval : (∫ s in Ioc (0 : ℝ) t,
              (fun _ : Fin 1 ↦ if s ≤ T then dir else (0 : ℝ)) ∂volume) 0 =
            ∫ s in Ioc (0 : ℝ) t, (if s ≤ T then dir else (0 : ℝ)) ∂volume :=
          ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).integral_comp_comm hint_pi).symm
        funext i; fin_cases i
        change (if t ≤ T then (fun _ : Fin 1 ↦ x 0 + dir * t) else y) 0 =
          x 0 + (∫ s in Ioc (0 : ℝ) t,
            (fun _ : Fin 1 ↦ if s ≤ T then dir else (0 : ℝ)) ∂volume) 0
        rw [heval]
        by_cases hth : t ≤ T
        · simp only [hth, ↓reduceIte]
          have hc : ∫ s in Ioc (0 : ℝ) t, (if s ≤ T then dir else (0 : ℝ)) ∂volume = dir * t := by
            rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ dir) (fun s hs ↦ by
              simp only [hs.2.trans hth, ↓reduceIte]),
              setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm]
          linarith only [hc]
        · push Not at hth
          simp only [not_le.mpr hth, ↓reduceIte]
          have hunion : Ioc (0 : ℝ) t = Ioc 0 T ∪ Ioc T t :=
            (Ioc_union_Ioc_eq_Ioc hT_nn hth.le).symm
          have hsum : ∫ s in Ioc (0 : ℝ) t, (if s ≤ T then dir else (0 : ℝ)) ∂volume = dir * T := by
            rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hint_r.mono_set (Ioc_subset_Ioc_right hth.le))
              (hint_r.mono_set (Ioc_subset_Ioc_left hT_nn))]
            have h1 : ∫ s in Ioc (0 : ℝ) T, (if s ≤ T then dir else (0 : ℝ)) ∂volume = dir * T := by
              rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ dir) (fun s hs ↦ by
                simp only [hs.2, ↓reduceIte]),
                setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal hT_nn, smul_eq_mul, mul_comm]
            have h2 : ∫ s in Ioc T t, (if s ≤ T then dir else (0 : ℝ)) ∂volume = 0 := by
              rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ by
                simp only [not_le.mpr hs.1, ↓reduceIte]), integral_zero]
            rw [h1, h2, add_zero]
          linarith only [hsum, hdir_T]
      viable := fun t ht ↦ by
        by_cases hth : t ≤ T
        · simp only [hth, ↓reduceIte]; exact hlin_mem t ⟨ht, hth⟩
        · simp only [hth, ↓reduceIte]; exact hy
    }, by
      funext i; fin_cases i
      dsimp only; rw [ite_eq_left (le_refl T)]
      change x 0 + dir * T = y 0; linarith [hdir_T]⟩
  have hstlc : ∀ x₀ ∈ Ω1, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω1, hjNorm (x - x₀) < δ →
      (∃ T₁ ∈ Icc (0 : ℝ) ε, ∃ τ₁ : ViableTraj Ω1 f1 x, τ₁.x T₁ = x₀) ∧
      (∃ T₂ ∈ Icc (0 : ℝ) ε, ∃ τ₂ : ViableTraj Ω1 f1 x₀, τ₂.x T₂ = x) := fun x₀ hx₀ ε hε ↦ by
    refine ⟨ε, hε, fun x hx hdist ↦ ?_⟩
    have hT_le : |x 0 - x₀ 0| ≤ ε :=
      ((abs_le_norm_pi (x - x₀) 0).trans (norm_le_hjNorm _)).trans hdist.le
    obtain ⟨τ₁, hτ₁⟩ := hsteer x hx x₀ hx₀
    obtain ⟨τ₂, hτ₂⟩ := hsteer x₀ hx₀ x hx
    exact ⟨⟨|x 0 - x₀ 0|, ⟨abs_nonneg _, hT_le⟩, τ₁, hτ₁⟩,
      ⟨|x₀ 0 - x 0|, ⟨abs_nonneg _, by rwa [abs_sub_comm]⟩, τ₂, hτ₂⟩⟩
  have hV_sol := ctrlValue_isConstrainedViscSol (Ω := Ω1) (f := f1) (r := r1)
    (lam := 1) (M_f := 1) (M_r := 1) (L_f := 0)
    Ω1_isCompact.isClosed zero_lt_one zero_le_one zero_le_one le_rfl
    (continuous_pi fun _ ↦ continuous_subtype_val.comp continuous_snd)
    (continuous_apply 0 |>.comp continuous_fst).neg
    (fun _ _ a ↦ by
      have hna : hjNorm (fun _ : Fin 1 ↦ (a : ℝ)) = |(a : ℝ)| := by
        simp [hjNorm, hjNormSq, Real.sqrt_sq_eq_abs]
      change hjNorm (fun _ : Fin 1 ↦ (a : ℝ)) ≤ 1
      rw [hna]; exact abs_le.mpr a.2)
    (fun _ _ _ _ _ ↦ by simp [f1])
    (fun x hx _ ↦ by change |-x 0| ≤ 1; rw [abs_neg, abs_of_nonneg hx.1]; exact hx.2)
    hstay hstlc
  have hham : (fun x s q ↦ (1 : ℝ) * s + ctrlHamMax f1 r1 x q) =
      fun x s q ↦ (1 : ℝ) * s + ham1D x q := by
    funext x s q; congr 1
    dsimp only [ctrlHamMax, ham1D, f1, r1]
    have ha_mul : ∀ a : A1, (a : ℝ) * q 0 ≤ |q 0| := fun a ↦
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg (q 0)) (abs_le.mpr a.2))
    have hbdd : BddBelow ((fun a : A1 ↦ -dotProduct (fun _ : Fin 1 ↦ (a : ℝ)) q - -x 0) '' univ) :=
      ⟨-|q 0| + x 0, by
        rintro _ ⟨a, _, rfl⟩
        simp only [dotProduct, Fin.sum_univ_one]
        linarith [ha_mul a]⟩
    simp only [dotProduct, Fin.sum_univ_one, sub_neg_eq_add] at hbdd ⊢
    refine le_antisymm ?_ (le_csInf (univ_nonempty.image _) ?_)
    · by_cases hq : 0 ≤ q 0
      · have hle := csInf_le hbdd ⟨⟨1, by norm_num, by norm_num⟩, mem_univ _, rfl⟩
        simp only [one_mul] at hle
        rw [abs_of_nonneg hq]; linarith
      · push Not at hq
        have hle := csInf_le hbdd ⟨⟨-1, by norm_num, by norm_num⟩, mem_univ _, rfl⟩
        simp only [neg_mul, one_mul, neg_neg] at hle
        rw [abs_of_neg hq]; linarith
    · rintro _ ⟨a, _, rfl⟩
      linarith [ha_mul a]
  rw [hham] at hV_sol
  exact exactW_is_unique_constrained_sol hV_sol

end OptimizationDynamicsTest.PDE.StateConstrained
