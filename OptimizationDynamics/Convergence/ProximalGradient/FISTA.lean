/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FISTA
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.Splitting.Basic
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Dynamics.Splitting.ProximalGradient

/-!
# The FISTA objective rate

The proximal model inequality is applied at the extrapolated point. Its
comparator is a convex combination of the previous proximal point and a
minimizer. The FISTA weight identity then telescopes the resulting estimate.
-/

public section

open Set

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → ℝ} {F J : H → H} {s : Set H} {L : NNReal} {γ : ℝ} {x₀ u : H}

/-- **FISTA objective rate.** For a globally convex smooth objective term and a
convex proximal term with a total subdifferential resolvent, constant-step FISTA
has objective gap at most `2 ‖x₀ - u‖² / (γ (n + 1)²)` at proximal iterate `n ≥ 1`.
The step satisfies `0 < γ` and `γ L ≤ 1`, where `L` is the gradient's Lipschitz
constant. This differs from [beckt2009], Theorem 4.4, by expressing the
constant-step argument for possibly infinite-dimensional Hilbert spaces. -/
@[main_result, cite beckt2009 "Theorem 4.4, constant-step FISTA" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := fista) (mode := lastIterate)
    (rate := "O(1/n²) objective gap")]
theorem _root_.OptimizationDynamics.fista_objective_gap_le
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hx₀ : x₀ ∈ s)
    (hu : u ∈ s) (hmin : IsMinOn (fun x ↦ f x + g x) s u) (n : ℕ) :
    let x := (fistaIterate (forwardBackwardStep γ F J) x₀ (n + 1)).1
    (f x + g x) - (f u + g u) ≤ 2 * ‖x₀ - u‖ ^ 2 / (γ * ((n : ℝ) + 2) ^ 2) := by
  dsimp only
  let T := forwardBackwardStep γ F J
  let x := fun k ↦ (fistaIterate T x₀ k).1
  let y := fun k ↦ (fistaIterate T x₀ k).2
  let t := fistaWeight
  let G := fun v ↦ f v + g v
  let z := fun k ↦ t k • y k - (t k - 1) • x k - u
  let E := fun k ↦ γ * (t k ^ 2 - t k) * (G (x k) - G u) + ‖z k‖ ^ 2 / 2
  have hxs (k : ℕ) : x (k + 1) = T (y k) := rfl
  have hxt (k : ℕ) : x k ∈ s := by
    cases k with
    | zero => exact hx₀
    | succ k =>
      rw [hxs]
      exact ((SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ (y k - γ • F (y k)))).1
  have hG : ConvexOn ℝ s G := (hf.subset (subset_univ s) hg.1).add hg
  have hdec : Antitone E := by
    apply antitone_nat_of_succ_le
    intro k
    let a := (t k)⁻¹
    let v := (1 - a) • x k + a • u
    have ht : 0 < t k := zero_lt_one.trans_le (one_le_fistaWeight k)
    have ht' : 0 < t (k + 1) := zero_lt_one.trans_le (one_le_fistaWeight (k + 1))
    have ha : 0 ≤ a := inv_nonneg.mpr ht.le
    have ha' : 0 ≤ 1 - a := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_fistaWeight k))
    have hv : v ∈ s := hg.1 (hxt k) hu ha' ha (sub_add_cancel _ _)
    have hconv := hG.2 (hxt k) hu ha' ha (sub_add_cancel _ _)
    change G v ≤ (1 - a) * G (x k) + a * G u at hconv
    have hmodel := proximalGradient_three_point hf (subset_univ s)
      (fun w _ ↦ hF w) hL.lipschitzOnWith hJ hγ hstep (mem_univ (y k)) hv
    change γ * (G (x (k + 1)) - G v) ≤
      (‖y k - v‖ ^ 2 - ‖x (k + 1) - v‖ ^ 2) / 2 at hmodel
    have hascale : t k * a = 1 := mul_inv_cancel₀ ht.ne'
    have he (w : H) : t k • (w - v) = t k • w - (t k - 1) • x k - u := by
      dsimp only [v]
      rw [smul_sub, smul_add, smul_smul, smul_smul, hascale, one_smul,
        mul_sub, mul_one, hascale, sub_sub]
    have hzn : z (k + 1) = t k • x (k + 1) - (t k - 1) • x k - u := by
      have hys : y (k + 1) = x (k + 1) +
          ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := rfl
      have hcoef : t (k + 1) * ((t k - 1) / t (k + 1)) = t k - 1 := by
        field_simp [ht'.ne']
      change t (k + 1) • y (k + 1) - (t (k + 1) - 1) • x (k + 1) - u = _
      rw [hys, smul_add, smul_smul, hcoef]
      module
    have hnorm (w : H) : ‖t k • (w - v)‖ ^ 2 = t k ^ 2 * ‖w - v‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    have hn₁ : t k ^ 2 * ‖y k - v‖ ^ 2 = ‖z k‖ ^ 2 := (hnorm _).symm.trans (by rw [he])
    have hn₂ : t k ^ 2 * ‖x (k + 1) - v‖ ^ 2 = ‖z (k + 1)‖ ^ 2 :=
      (hnorm _).symm.trans (by rw [he, ← hzn])
    have hbound := mul_le_mul_of_nonneg_left hmodel (sq_nonneg (t k))
    have hcompare := mul_le_mul_of_nonneg_left hconv (mul_nonneg hγ.le (sq_nonneg (t k)))
    have hscale : t k ^ 2 * a = t k := by
      rw [pow_two, mul_assoc, hascale, mul_one]
    have hcmp : γ * t k ^ 2 * G v ≤
        γ * (t k ^ 2 - t k) * G (x k) + γ * t k * G u := by
      calc
        _ ≤ _ := hcompare
        _ = _ := by linear_combination -(γ * G (x k) - γ * G u) * hscale
    change γ * (t (k + 1) ^ 2 - t (k + 1)) * (G (x (k + 1)) - G u) + ‖z (k + 1)‖ ^ 2 / 2 ≤
      γ * (t k ^ 2 - t k) * (G (x k) - G u) + ‖z k‖ ^ 2 / 2
    rw [show t (k + 1) ^ 2 - t (k + 1) = t k ^ 2 from fistaWeight_sq_sub k]
    nlinarith only [hbound, hcmp, hn₁, hn₂]
  have h := hdec (Nat.zero_le (n + 1))
  have hzero : z 0 = x₀ - u := by simp [z, y, x, t]
  change γ * (t (n + 1) ^ 2 - t (n + 1)) * (G (x (n + 1)) - G u) + ‖z (n + 1)‖ ^ 2 / 2 ≤
    γ * (t 0 ^ 2 - t 0) * (G (x 0) - G u) + ‖z 0‖ ^ 2 / 2 at h
  rw [hzero, show t 0 = 1 from fistaWeight_zero, one_pow, sub_self, mul_zero, zero_mul,
    zero_add, show t (n + 1) ^ 2 - t (n + 1) = t n ^ 2 from fistaWeight_sq_sub n] at h
  have hgap : 0 ≤ G (x (n + 1)) - G u := sub_nonneg.mpr (hmin (hxt _))
  have hweight := (sq_le_sq₀ (by positivity) (le_trans zero_le_one (one_le_fistaWeight n))).mpr
    (le_fistaWeight n)
  have hr := mul_le_mul_of_nonneg_right hweight (mul_nonneg hγ.le hgap)
  change G (x (n + 1)) - G u ≤ _
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hr, h, sq_nonneg ‖z (n + 1)‖]

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Splitting.fista_objective_sub_le_div_sq := fista_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias fista_sub_le_div_sq := fista_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias fista_objectiveGap_le := OptimizationDynamics.fista_objective_gap_le

end OptimizationDynamics
