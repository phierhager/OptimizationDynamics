/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Baire.CompleteMetrizable
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Robinson–Ursescu theorem and stability of generalized equations (`2.01`)

Proves the fundamental Banach-space open mapping, metric regularity, and nonlinear
generalized-equation stability theorems (`[robinson1976]`) for closed-graph convex multivalued
mappings:

* **`robinson_ursescu_open_mapping`**: if `F : X → Set Y` between real Banach spaces has closed
  convex graph and `y₀` lies in the algebraic core of `⋃ x, F x`, then for every `δ > 0`,
  `y₀ ∈ interior (⋃ x ∈ closedBall x₀ δ, F x)`.
* **`robinson_ursescu_metric_regularity`**: explicit quantitative metric regularity bound
  `∃ x', y ∈ F x' ∧ ‖x - x'‖ ≤ (2 * (‖x - x₀‖ + δ) / r) * ‖y - y'‖` for any `y' ∈ F x` and
  `y ∈ closedBall y₀ (r / 2)`.
* **`robinson_generalized_equation_stability`**: local existence, nonlinear metric regularity,
  and Aubin stability of the perturbed nonlinear generalized equation `p - f x ∈ G x` on real
  Banach spaces under the linearized Robinson constraint qualification.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace OptimizationDynamics.ConvexAnalysis

section RobinsonUrsescu

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Algebraic interior (core) condition `y₀ ∈ core S`: `y₀ ∈ S` and every ray from `y₀` meets
`S` at a positive step. -/
def IsAlgebraicInterior (S : Set Y) (y₀ : Y) : Prop :=
  y₀ ∈ S ∧ ∀ d : Y, ∃ t : ℝ, 0 < t ∧ y₀ + t • d ∈ S

private lemma robinson_origin_case {F : X → Set Y}
    (hclosed : IsClosed {p : X × Y | p.2 ∈ F p.1})
    (hconv : Convex ℝ {p : X × Y | p.2 ∈ F p.1})
    (h0 : (0 : Y) ∈ F 0)
    (hcore : IsAlgebraicInterior (⋃ x, F x) 0) :
    ∃ r > 0, Metric.closedBall (0 : Y) r ⊆ ⋃ x ∈ Metric.closedBall (0 : X) 1, F x := by
  let C : Set Y := ⋃ x ∈ Metric.closedBall (0 : X) 1, F x
  have hCconv : Convex ℝ C := by
    refine convex_iff_forall_pos.mpr fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_
    rcases mem_iUnion₂.mp hy₁ with ⟨x₁, hx₁, hy₁F⟩
    rcases mem_iUnion₂.mp hy₂ with ⟨x₂, hx₂, hy₂F⟩
    have hx_comb : a • x₁ + b • x₂ ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx₁ hx₂ ⊢
      calc ‖a • x₁ + b • x₂‖
          ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
        _ = a * ‖x₁‖ + b * ‖x₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
    have hp := hconv (show (x₁, y₁) ∈ {p : X × Y | p.2 ∈ F p.1} from hy₁F)
      (show (x₂, y₂) ∈ {p : X × Y | p.2 ∈ F p.1} from hy₂F) ha.le hb.le hab
    exact mem_biUnion hx_comb hp
  have hcov : (⋃ n : ℕ, closure (((n : ℝ) + 1) • C)) = univ := by
    refine eq_univ_of_forall fun d ↦ ?_
    obtain ⟨t, htpos, htd⟩ := hcore.2 d
    rw [zero_add] at htd
    rcases mem_iUnion.mp htd with ⟨x, hxF⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t) (‖x‖ / t))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht1 : 1 / t < (n : ℝ) + 1 := (le_max_left _ _).trans_lt (hn.trans (by linarith))
    have ht2 : ‖x‖ / t < (n : ℝ) + 1 := (le_max_right _ _).trans_lt (hn.trans (by linarith))
    let α : ℝ := 1 / (((n : ℝ) + 1) * t)
    have hα_pos : 0 < α := by positivity
    have hα_le : α ≤ 1 := by
      dsimp only [α]
      rw [div_le_one (by positivity)]
      calc 1 = t * (1 / t) := by field_simp [htpos.ne']
        _ ≤ t * ((n : ℝ) + 1) := by gcongr
        _ = ((n : ℝ) + 1) * t := by ring
    have hp := hconv (show (0, (0 : Y)) ∈ {p : X × Y | p.2 ∈ F p.1} from h0)
      (show (x, t • d) ∈ {p : X × Y | p.2 ∈ F p.1} from hxF)
      (sub_nonneg.mpr hα_le) hα_pos.le (by ring)
    have hsmul_x : (1 - α) • (0 : X) + α • x = α • x := by simp
    have hsmul_y : (1 - α) • (0 : Y) + α • (t • d) = (1 / ((n : ℝ) + 1)) • d := by
      simp only [smul_zero, zero_add, smul_smul]
      congr 1
      dsimp only [α]
      field_simp [htpos.ne', hn_pos.ne']
    have hx_ball : α • x ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hα_pos.le]
      dsimp only [α]
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      have hmul : ‖x‖ ≤ ((n : ℝ) + 1) * t := by
        calc ‖x‖ = t * (‖x‖ / t) := by field_simp [htpos.ne']
          _ ≤ t * ((n : ℝ) + 1) := by gcongr
          _ = ((n : ℝ) + 1) * t := by ring
      linarith
    have hdC : (1 / ((n : ℝ) + 1)) • d ∈ C := by
      refine mem_biUnion hx_ball ?_
      rw [← hsmul_x, ← hsmul_y]
      exact hp
    have hd_mem : d ∈ ((n : ℝ) + 1) • C := by
      refine ⟨(1 / ((n : ℝ) + 1)) • d, hdC, ?_⟩
      dsimp only
      rw [smul_smul, mul_one_div, div_self hn_pos.ne', one_smul]
    exact mem_iUnion.mpr ⟨n, subset_closure hd_mem⟩
  obtain ⟨n₀, hn₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcov
  have hcl_int : (interior (closure C)).Nonempty := by
    obtain ⟨z, hz⟩ := hn₀
    have hn_pos : (0 : ℝ) < (n₀ : ℝ) + 1 := by positivity
    let hsmul : Y ≃ₜ Y := Homeomorph.smulOfNeZero ((n₀ : ℝ) + 1) hn_pos.ne'
    have himg : closure (((n₀ : ℝ) + 1) • C) = hsmul '' closure C := by
      have hset : ((n₀ : ℝ) + 1) • C = hsmul '' C := by
        ext u; simp [hsmul, Set.mem_smul_set]
      rw [hset, hsmul.image_closure]
    rw [himg, ← hsmul.image_interior] at hz
    rcases hz with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  obtain ⟨y₁, hy₁⟩ := hcl_int
  have hr₁_ex : ∃ r₁ > 0, Metric.closedBall y₁ r₁ ⊆ closure C := by
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp isOpen_interior y₁ hy₁
    refine ⟨ε / 2, half_pos hεpos, ?_⟩
    exact (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans (hε.trans interior_subset)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := hr₁_ex
  obtain ⟨t₁, ht₁_pos, ht₁_mem⟩ := hcore.2 (-y₁)
  rw [zero_add] at ht₁_mem
  rcases mem_iUnion.mp ht₁_mem with ⟨x₁, hx₁F⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / t₁) (‖x₁‖ / t₁))
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let α₁ : ℝ := 1 / (((m : ℝ) + 1) * t₁)
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₁_le : α₁ ≤ 1 := by
    have hlt : 1 / t₁ < (m : ℝ) + 1 := (le_max_left _ _).trans_lt (hm.trans (by linarith))
    dsimp only [α₁]
    rw [div_le_one (by positivity)]
    calc 1 = t₁ * (1 / t₁) := by field_simp [ht₁_pos.ne']
      _ ≤ t₁ * ((m : ℝ) + 1) := by gcongr
      _ = ((m : ℝ) + 1) * t₁ := by ring
  have hneg_y₁ : (-(1 / ((m : ℝ) + 1))) • y₁ ∈ C := by
    have hp := hconv (show (0, (0 : Y)) ∈ {p : X × Y | p.2 ∈ F p.1} from h0)
      (show (x₁, t₁ • (-y₁)) ∈ {p : X × Y | p.2 ∈ F p.1} from hx₁F)
      (sub_nonneg.mpr hα₁_le) hα₁_pos.le (by ring)
    have hsmul_x : (1 - α₁) • (0 : X) + α₁ • x₁ = α₁ • x₁ := by simp
    have hsmul_y : (1 - α₁) • (0 : Y) + α₁ • (t₁ • (-y₁)) =
        (-(1 / ((m : ℝ) + 1))) • y₁ := by
      simp only [smul_zero, zero_add, smul_smul, smul_neg, neg_smul]
      congr 1
      dsimp only [α₁]
      field_simp [ht₁_pos.ne', hm_pos.ne']
    have hx₁_ball : α₁ • x₁ ∈ Metric.closedBall (0 : X) 1 := by
      have hlt : ‖x₁‖ / t₁ < (m : ℝ) + 1 := (le_max_right _ _).trans_lt (hm.trans (by linarith))
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hα₁_pos.le]
      dsimp only [α₁]
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      have hmul : ‖x₁‖ ≤ ((m : ℝ) + 1) * t₁ := by
        calc ‖x₁‖ = t₁ * (‖x₁‖ / t₁) := by field_simp [ht₁_pos.ne']
          _ ≤ t₁ * ((m : ℝ) + 1) := by gcongr
          _ = ((m : ℝ) + 1) * t₁ := by ring
      linarith
    refine mem_biUnion hx₁_ball ?_
    rw [← hsmul_x, ← hsmul_y]
    exact hp
  let θ : ℝ := 1 / ((m : ℝ) + 2)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (by positivity)]
    linarith
  let r₀ : ℝ := θ * r₁
  have hr₀_pos : 0 < r₀ := mul_pos hθ_pos hr₁_pos
  have hr₀_sub : Metric.closedBall (0 : Y) r₀ ⊆ closure C := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    let w : Y := y₁ + (1 / θ) • z
    have hw_ball : w ∈ Metric.closedBall y₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm, show w - y₁ = (1 / θ) • z by simp [w],
        norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [one_div, inv_mul_le_iff₀ hθ_pos]
      simpa [r₀] using hz
    have hcomb : (1 - θ) • ((-(1 / ((m : ℝ) + 1))) • y₁) + θ • w = z := by
      dsimp only [w]
      rw [smul_add, smul_smul, smul_smul, mul_one_div, div_self hθ_pos.ne', one_smul]
      have hcoeff : (1 - θ) * (-(1 / ((m : ℝ) + 1))) + θ = 0 := by
        dsimp only [θ]
        field_simp [hm_pos.ne']
        ring
      have hcombine : ((1 - θ) * (-(1 / ((m : ℝ) + 1)))) • y₁ + θ • y₁ =
          ((1 - θ) * (-(1 / ((m : ℝ) + 1))) + θ) • y₁ := by
        rw [add_smul]
      rw [← add_assoc, hcombine, hcoeff, zero_smul, zero_add]
    rw [← hcomb]
    exact hCconv.closure (subset_closure hneg_y₁) (hr₁_ball hw_ball)
      (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (by ring)
  refine ⟨r₀ / 2, half_pos hr₀_pos, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  let PState := Σ' (x_k : X) (z_k : Y), x_k ∈ Metric.closedBall (0 : X) 1 ∧ z_k ∈ F x_k
  let StepState (n : ℕ) := Σ' (seq : Fin n → PState),
    ‖y - ∑ j : Fin n, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • (seq j).2.1‖ ≤
      ((1 / 2 : ℝ) ^ (n + 1)) * r₀
  have hnext : ∀ (n : ℕ) (st : StepState n),
      ∃ p : PState, ‖y - (∑ j : Fin n, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • (st.1 j).2.1 +
        ((1 / 2 : ℝ) ^ (n + 1)) • p.2.1)‖ ≤ ((1 / 2 : ℝ) ^ (n + 2)) * r₀ := by
    intro n st
    let rem : Y := y - ∑ j : Fin n, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • (st.1 j).2.1
    have hrem : ‖rem‖ ≤ ((1 / 2 : ℝ) ^ (n + 1)) * r₀ := st.2
    let target : Y := ((2 : ℝ) ^ (n + 1)) • rem
    have htarget : target ∈ Metric.closedBall (0 : Y) r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2 : ℝ) ^ (n + 1) * ‖rem‖
          ≤ (2 : ℝ) ^ (n + 1) * (((1 / 2 : ℝ) ^ (n + 1)) * r₀) := by gcongr
        _ = ((2 : ℝ) * (1 / 2)) ^ (n + 1) * r₀ := by rw [← mul_assoc, ← mul_pow]
        _ = r₀ := by norm_num
    obtain ⟨z, hzC, hz_dist⟩ := Metric.mem_closure_iff.mp (hr₀_sub htarget) (r₀ / 2)
      (half_pos hr₀_pos)
    rcases mem_iUnion₂.mp hzC with ⟨x, hx_ball, hzF⟩
    refine ⟨⟨x, z, hx_ball, hzF⟩, ?_⟩
    have hsub : y - (∑ j : Fin n, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • (st.1 j).2.1 +
        ((1 / 2 : ℝ) ^ (n + 1)) • z) =
        ((1 / 2 : ℝ) ^ (n + 1)) • (target - z) := by
      have hrem_eq : y - (∑ j : Fin n, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • (st.1 j).2.1 +
          ((1 / 2 : ℝ) ^ (n + 1)) • z) = rem - ((1 / 2 : ℝ) ^ (n + 1)) • z := by
        dsimp only [rem]; abel
      rw [hrem_eq, smul_sub]
      dsimp only [target]
      rw [smul_smul]
      have hpow : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hpow, one_smul]
    rw [dist_eq_norm] at hz_dist
    change ‖y - (∑ j : Fin n, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • (st.1 j).2.1 +
        ((1 / 2 : ℝ) ^ (n + 1)) • z)‖ ≤ ((1 / 2 : ℝ) ^ (n + 2)) * r₀
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((1 / 2 : ℝ) ^ (n + 1)) * ‖target - z‖
        ≤ ((1 / 2 : ℝ) ^ (n + 1)) * (r₀ / 2) := by gcongr
      _ = ((1 / 2 : ℝ) ^ (n + 2)) * r₀ := by
        rw [pow_succ]; ring
  let seq_step : ∀ n : ℕ, StepState n → StepState (n + 1) := fun n st ↦
    let p := (hnext n st).choose
    ⟨@Fin.snoc n (fun _ ↦ PState) st.1 p, by
      have hfin : (∑ j : Fin (n + 1), ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) •
          (@Fin.snoc n (fun _ ↦ PState) st.1 p j).2.1) =
          (∑ j : Fin n, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • (st.1 j).2.1) +
            ((1 / 2 : ℝ) ^ (n + 1)) • p.2.1 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fin.val_castSucc]
          exact congrArg (fun q : PState ↦ ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • q.2.1)
            (@Fin.snoc_castSucc n (fun _ ↦ PState) p st.1 j)
        · rw [Fin.val_last]
          exact congrArg (fun q : PState ↦ ((1 / 2 : ℝ) ^ (n + 1)) • q.2.1)
            (@Fin.snoc_last n (fun _ ↦ PState) p st.1)
      rw [hfin]
      exact (hnext n st).choose_spec⟩
  let states : ∀ n : ℕ, StepState n := Nat.rec
    ⟨Fin.elim0, by simpa [div_eq_inv_mul] using hy⟩ seq_step
  have hcompat : ∀ (n : ℕ) (j : Fin n),
      (states (n + 1)).1 j.castSucc = (states n).1 j := fun n j ↦ by
    change (@Fin.snoc n (fun _ ↦ PState) (states n).1 _ j.castSucc) = _
    exact Fin.snoc_castSucc _ _ _
  have hstable : ∀ (k m : ℕ) (hk : k < m),
      (states m).1 ⟨k, hk⟩ = (states (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ := by
    intro k m hk
    induction m with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (hcompat m ⟨k, hlt⟩).trans (ih hlt)
      · rfl
  let xs : ℕ → X := fun k ↦ (states (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ |>.1
  let zs : ℕ → Y := fun k ↦ (states (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ |>.2.1
  have hxs_ball : ∀ k, ‖xs k‖ ≤ 1 := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (states (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ |>.2.2.1
  have hzs_F : ∀ k, zs k ∈ F (xs k) := fun k ↦
    (states (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ |>.2.2.2
  have hgeom_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hgeom_tsum : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    have h1 := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
      simp_rw [pow_succ', tsum_mul_left]
    rw [h2, h1]
    norm_num
  have hsum_xs : Summable (fun k ↦ ((1 / 2 : ℝ) ^ (k + 1)) • xs k) := by
    refine Summable.of_norm_bounded hgeom_sum fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) ^ (k + 1) * ‖xs k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 := by gcongr; exact hxs_ball k
      _ = (1 / 2 : ℝ) ^ (k + 1) := mul_one _
  have hsum_xs_norm : Summable (fun k ↦ ‖((1 / 2 : ℝ) ^ (k + 1)) • xs k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom_sum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hxs_ball k)
  let xStar : X := ∑' k, ((1 / 2 : ℝ) ^ (k + 1)) • xs k
  have hxStar_ball : xStar ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖xStar‖
        ≤ ∑' k, ‖((1 / 2 : ℝ) ^ (k + 1)) • xs k‖ := norm_tsum_le_tsum_norm hsum_xs_norm
      _ ≤ ∑' k, (1 / 2 : ℝ) ^ (k + 1) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_xs_norm hgeom_sum
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hxs_ball k)
      _ = 1 := hgeom_tsum
  let s : ℕ → X := fun N ↦ ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ (j + 1)) • xs j
  let t : ℕ → Y := fun N ↦ ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ (j + 1)) • zs j
  have hgeom_fin : ∀ N : ℕ,
      (1 / 2 : ℝ) ^ N + ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) = 1 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hst_mem : ∀ N : ℕ, (s N, t N) ∈ {p : X × Y | p.2 ∈ F p.1} := by
    intro N
    let w : ℕ → ℝ := fun j ↦ if j = N then (1 / 2 : ℝ) ^ N else (1 / 2 : ℝ) ^ (j + 1)
    let pts : ℕ → X × Y := fun j ↦ if j = N then (0, 0) else (xs j, zs j)
    have hw_nn : ∀ j ∈ insert N (Finset.range N), 0 ≤ w j := fun j _ ↦ by
      dsimp only [w]; split_ifs <;> positivity
    have hw_sum : ∑ j ∈ insert N (Finset.range N), w j = 1 := by
      rw [Finset.sum_insert Finset.notMem_range_self]
      have hself : w N = (1 / 2 : ℝ) ^ N := by simp [w]
      have hrest : ∑ j ∈ Finset.range N, w j = ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [w, (Finset.mem_range.mp hj).ne]
      rw [hself, hrest]
      exact hgeom_fin N
    have hpts_mem : ∀ j ∈ insert N (Finset.range N), pts j ∈ {p : X × Y | p.2 ∈ F p.1} := by
      intro j _
      dsimp only [pts]
      split_ifs
      · exact h0
      · exact hzs_F j
    have hcomb := hconv.sum_mem hw_nn hw_sum hpts_mem
    have hcomb_eq : (∑ j ∈ insert N (Finset.range N), w j • pts j) = (s N, t N) := by
      rw [Finset.sum_insert Finset.notMem_range_self]
      have h0_term : w N • pts N = 0 := by simp [pts]
      rw [h0_term, zero_add]
      have hsum_eq : ∑ j ∈ Finset.range N, w j • pts j =
          ∑ j ∈ Finset.range N, (((1 / 2 : ℝ) ^ (j + 1)) • xs j,
            ((1 / 2 : ℝ) ^ (j + 1)) • zs j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjN : j ≠ N := (Finset.mem_range.mp hj).ne
        simp [w, pts, hjN, Prod.smul_mk]
      rw [hsum_eq]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, s, t]
    rwa [← hcomb_eq]
  have hs_lim : Tendsto s atTop (𝓝 xStar) := hsum_xs.hasSum.tendsto_sum_nat
  have ht_lim : Tendsto t atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht_bound : ∀ N : ℕ, ‖y - t N‖ ≤ ((1 / 2 : ℝ) ^ (N + 1)) * r₀ := by
      intro N
      have hst := (states N).2
      have hteq : t N = ∑ j : Fin N, ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • ((states N).1 j).2.1 := by
        dsimp only [t]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstj := hstable j.1 N j.isLt
        dsimp only [zs]
        exact congrArg (fun p : PState ↦ ((1 / 2 : ℝ) ^ ((j : ℕ) + 1)) • p.2.1) hstj.symm
      rwa [hteq]
    have hpow_lim : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ) ^ (N + 1)) * r₀) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa only [zero_mul] using h0.mul_const r₀
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have h1 := ht_bound N
    have h2 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    rw [dist_comm, dist_eq_norm]
    exact h1.trans_lt h2
  have hlim_pair : Tendsto (fun N ↦ (s N, t N)) atTop (𝓝 (xStar, y)) := hs_lim.prodMk_nhds ht_lim
  have hmem_pair : (xStar, y) ∈ {p : X × Y | p.2 ∈ F p.1} :=
    hclosed.mem_of_tendsto hlim_pair (Eventually.of_forall hst_mem)
  exact mem_biUnion hxStar_ball hmem_pair

/-- **Robinson–Ursescu Open Mapping Theorem** `[robinson1976]`:
let `F : X → Set Y` be a multivalued mapping between real Banach spaces whose graph is closed
and convex, and suppose `y₀ ∈ F x₀` lies in the algebraic core of `⋃ x, F x`. Then for every
`δ > 0`, `y₀` lies in the interior of `⋃ x ∈ Metric.closedBall x₀ δ, F x`. -/
@[main_result, cite robinson1976 "Theorem 1, Robinson–Ursescu open mapping theorem"]
theorem robinson_ursescu_open_mapping {F : X → Set Y}
    (hclosed : IsClosed {p : X × Y | p.2 ∈ F p.1})
    (hconv : Convex ℝ {p : X × Y | p.2 ∈ F p.1})
    {x₀ : X} {y₀ : Y} (hy₀ : y₀ ∈ F x₀)
    (hcore : IsAlgebraicInterior (⋃ x, F x) y₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, Metric.closedBall y₀ r ⊆ ⋃ x ∈ Metric.closedBall x₀ δ, F x := by
  let F' : X → Set Y := fun u ↦ {v | y₀ + v ∈ F (x₀ + δ • u)}
  let shift : X × Y → X × Y := fun p ↦ (x₀ + δ • p.1, y₀ + p.2)
  have hshift_cont : Continuous shift :=
    (continuous_const.add (continuous_const.smul continuous_fst)).prodMk
      (continuous_const.add continuous_snd)
  have hclosed' : IsClosed {p : X × Y | p.2 ∈ F' p.1} := by
    have heq : {p : X × Y | p.2 ∈ F' p.1} = shift ⁻¹' {q : X × Y | q.2 ∈ F q.1} := rfl
    rw [heq]
    exact hclosed.preimage hshift_cont
  have hconv' : Convex ℝ {p : X × Y | p.2 ∈ F' p.1} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hp := hconv (show (x₀ + δ • p₁.1, y₀ + p₁.2) ∈ {p : X × Y | p.2 ∈ F p.1} from hp₁)
      (show (x₀ + δ • p₂.1, y₀ + p₂.2) ∈ {p : X × Y | p.2 ∈ F p.1} from hp₂) ha hb hab
    have hx_eq : x₀ + δ • (a • p₁.1 + b • p₂.1) =
        a • (x₀ + δ • p₁.1) + b • (x₀ + δ • p₂.1) := by
      have : (a + b) • x₀ = x₀ := by rw [hab, one_smul]
      calc x₀ + δ • (a • p₁.1 + b • p₂.1)
          = (a + b) • x₀ + (a • (δ • p₁.1) + b • (δ • p₂.1)) := by
            rw [this, smul_add, smul_comm δ a, smul_comm δ b]
        _ = a • (x₀ + δ • p₁.1) + b • (x₀ + δ • p₂.1) := by
            rw [add_smul, smul_add, smul_add]; abel
    have hy_eq : y₀ + (a • p₁.2 + b • p₂.2) =
        a • (y₀ + p₁.2) + b • (y₀ + p₂.2) := by
      have : (a + b) • y₀ = y₀ := by rw [hab, one_smul]
      calc y₀ + (a • p₁.2 + b • p₂.2)
          = (a + b) • y₀ + (a • p₁.2 + b • p₂.2) := by rw [this]
        _ = a • (y₀ + p₁.2) + b • (y₀ + p₂.2) := by
            rw [add_smul, smul_add, smul_add]; abel
    change y₀ + (a • p₁.2 + b • p₂.2) ∈ F (x₀ + δ • (a • p₁.1 + b • p₂.1))
    rw [hx_eq, hy_eq]
    exact hp
  have h0' : (0 : Y) ∈ F' 0 := by simpa [F'] using hy₀
  have hcore' : IsAlgebraicInterior (⋃ u, F' u) 0 := by
    refine ⟨mem_iUnion.mpr ⟨0, h0'⟩, fun d ↦ ?_⟩
    obtain ⟨t, htpos, htd⟩ := hcore.2 d
    rcases mem_iUnion.mp htd with ⟨x, hxF⟩
    refine ⟨t, htpos, mem_iUnion.mpr ⟨(1 / δ) • (x - x₀), ?_⟩⟩
    change y₀ + (0 + t • d) ∈ F (x₀ + δ • ((1 / δ) • (x - x₀)))
    rw [zero_add, smul_smul, mul_one_div, div_self hδ.ne', one_smul, add_sub_cancel]
    exact hxF
  obtain ⟨r, hr_pos, hr_sub⟩ := robinson_origin_case hclosed' hconv' h0' hcore'
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  have hy' : y - y₀ ∈ Metric.closedBall (0 : Y) r := by
    simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hy
  rcases mem_iUnion₂.mp (hr_sub hy') with ⟨u, hu_ball, huF'⟩
  refine mem_iUnion₂.mpr ⟨x₀ + δ • u, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]
    rw [Metric.mem_closedBall, dist_zero_right] at hu_ball
    exact mul_le_of_le_one_right hδ.le hu_ball
  · simpa [F'] using huF'

/-- **Robinson–Ursescu Metric Regularity Theorem** `[robinson1976]`:
for a closed convex multifunction `F : X → Set Y` between real Banach spaces with
`y₀ ∈ F x₀` in the algebraic core of `⋃ x, F x`, and any `δ > 0`, there exists `r > 0` such that
every `(x, y') ∈ graph F` and every `y ∈ closedBall y₀ (r / 2)` satisfy the quantitative error bound
`∃ x', y ∈ F x' ∧ ‖x - x'‖ ≤ (2 * (‖x - x₀‖ + δ) / r) * ‖y - y'‖`. -/
@[main_result, cite robinson1976 "Theorem 1 / Corollary 1.1, Robinson–Ursescu metric regularity"]
theorem robinson_ursescu_metric_regularity {F : X → Set Y}
    (hclosed : IsClosed {p : X × Y | p.2 ∈ F p.1})
    (hconv : Convex ℝ {p : X × Y | p.2 ∈ F p.1})
    {x₀ : X} {y₀ : Y} (hy₀ : y₀ ∈ F x₀)
    (hcore : IsAlgebraicInterior (⋃ x, F x) y₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ (x : X) (y' y : Y),
      y' ∈ F x → y ∈ Metric.closedBall y₀ (r / 2) →
      ∃ x' : X, y ∈ F x' ∧ ‖x - x'‖ ≤ (2 * (‖x - x₀‖ + δ) / r) * ‖y - y'‖ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := robinson_ursescu_open_mapping hclosed hconv hy₀ hcore hδ
  refine ⟨r, hr_pos, fun x y' y hy' hy_ball ↦ ?_⟩
  by_cases hy_eq : y = y'
  · subst hy_eq
    refine ⟨x, hy', ?_⟩
    simp only [sub_self, norm_zero, mul_zero, le_refl]
  let α : ℝ := ‖y - y'‖
  have hα_pos : 0 < α := norm_pos_iff.mpr (sub_ne_zero.mpr hy_eq)
  let lam : ℝ := α / (r / 2 + α)
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 := by
    dsimp only [lam]
    rw [div_lt_one (by positivity)]
    linarith
  let w : Y := y + ((r / 2) / α) • (y - y')
  have hw_ball : w ∈ Metric.closedBall y₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy_ball ⊢
    calc ‖w - y₀‖
        = ‖(w - y) + (y - y₀)‖ := by abel_nf
      _ ≤ ‖w - y‖ + ‖y - y₀‖ := norm_add_le _ _
      _ = ((r / 2) / α) * α + ‖y - y₀‖ := by
          rw [show w - y = ((r / 2) / α) • (y - y') by simp [w], norm_smul,
            Real.norm_of_nonneg (by positivity)]
      _ = r / 2 + ‖y - y₀‖ := by field_simp [hα_pos.ne']
      _ ≤ r / 2 + r / 2 := by gcongr
      _ = r := by ring
  rcases mem_iUnion₂.mp (hr_sub hw_ball) with ⟨xtilde, hxtilde_ball, hwF⟩
  let x' : X := (1 - lam) • x + lam • xtilde
  have hy_comb : (1 - lam) • y' + lam • w = y := by
    dsimp only [w]
    rw [smul_add, smul_smul]
    have h1mlam : 1 - lam = (r / 2) / (r / 2 + α) := by
      dsimp only [lam]
      field_simp
      ring
    have hcoeff : lam * ((r / 2) / α) = 1 - lam := by
      rw [h1mlam]
      dsimp only [lam]
      field_simp [hα_pos.ne']
    rw [hcoeff, smul_sub]
    have hadd : (1 - lam) • y' + lam • y + ((1 - lam) • y - (1 - lam) • y') =
        ((1 - lam) + lam) • y := by
      rw [add_smul]; abel
    rw [← add_assoc, hadd, sub_add_cancel, one_smul]
  have hp := hconv (show (x, y') ∈ {p : X × Y | p.2 ∈ F p.1} from hy')
    (show (xtilde, w) ∈ {p : X × Y | p.2 ∈ F p.1} from hwF)
    (sub_nonneg.mpr hlam_lt.le) hlam_pos.le (by ring)
  refine ⟨x', ?_, ?_⟩
  · rw [← hy_comb]
    exact hp
  · have hx_diff : x - x' = lam • (x - xtilde) := by
      dsimp only [x']
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hx_diff, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hx_dist : ‖x - xtilde‖ ≤ ‖x - x₀‖ + δ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hxtilde_ball
      calc ‖x - xtilde‖
          = ‖(x - x₀) + (x₀ - xtilde)‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀ - xtilde‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖xtilde - x₀‖ := by rw [norm_sub_rev x₀ xtilde]
        _ ≤ ‖x - x₀‖ + δ := by gcongr
    have hlam_le : lam ≤ (2 / r) * α := by
      dsimp only [lam]
      rw [div_le_iff₀ (by positivity)]
      calc α = (2 / r) * α * (r / 2) := by field_simp [hr_pos.ne']
        _ ≤ (2 / r) * α * (r / 2 + α) := by gcongr; linarith
    calc lam * ‖x - xtilde‖
        ≤ ((2 / r) * α) * (‖x - x₀‖ + δ) := by gcongr
      _ = (2 * (‖x - x₀‖ + δ) / r) * ‖y - y'‖ := by dsimp only [α]; ring

/-- **Stability and Aubin metric regularity of nonlinear generalized equations** `[robinson1976]`:
consider the perturbed generalized equation `p - f x ∈ G x` on real Banach spaces where `G` has
closed convex graph, `-f x₀ ∈ G x₀`, `f : X → Y` is strictly Fréchet differentiable at `x₀` with
derivative `Df : X →L[ℝ] Y`, and the linearized Robinson constraint qualification holds at
`(x₀, 0)`: `0 ∈ core (⋃ x, {y | y - (f x₀ + Df (x - x₀)) ∈ G x})`. Then there exist `ρ > 0`
and `κ > 0` such that for any trial point `u₀ ∈ closedBall x₀ ρ`, residual `q₀ ∈ closedBall 0 ρ`
with `q₀ - f u₀ ∈ G u₀`, and target `p ∈ closedBall 0 ρ`, there exists an actual solution
`xStar` satisfying `p - f xStar ∈ G xStar` and `‖xStar - u₀‖ ≤ κ * ‖p - q₀‖`. -/
@[main_result, cite robinson1976 "Theorem 2, Stability of generalized equations under Robinson CQ"]
theorem robinson_generalized_equation_stability {f : X → Y} {Df : X →L[ℝ] Y} {G : X → Set Y}
    {x₀ : X} (hGclosed : IsClosed {p : X × Y | p.2 ∈ G p.1})
    (hGconv : Convex ℝ {p : X × Y | p.2 ∈ G p.1})
    (h0G : -f x₀ ∈ G x₀)
    (hf : HasStrictFDerivAt f Df x₀)
    (hcore : IsAlgebraicInterior
      (⋃ x, {y | y - (f x₀ + Df (x - x₀)) ∈ G x}) 0) :
    ∃ ρ > 0, ∃ κ > 0, ∀ (u₀ : X) (q₀ p : Y),
      u₀ ∈ Metric.closedBall x₀ ρ → q₀ - f u₀ ∈ G u₀ →
      q₀ ∈ Metric.closedBall (0 : Y) ρ → p ∈ Metric.closedBall (0 : Y) ρ →
      ∃ xStar : X, p - f xStar ∈ G xStar ∧ ‖xStar - u₀‖ ≤ κ * ‖p - q₀‖ := by
  let L : X → Set Y := fun x ↦ {y | y - (f x₀ + Df (x - x₀)) ∈ G x}
  let mapL : X × Y → X × Y := fun p ↦ (p.1, p.2 - (f x₀ + Df (p.1 - x₀)))
  have hmapL_cont : Continuous mapL :=
    continuous_fst.prodMk
      (continuous_snd.sub (continuous_const.add (Df.continuous.comp (continuous_fst.sub
        continuous_const))))
  have hLclosed : IsClosed {p : X × Y | p.2 ∈ L p.1} := by
    have heq : {p : X × Y | p.2 ∈ L p.1} = mapL ⁻¹' {q : X × Y | q.2 ∈ G q.1} := rfl
    rw [heq]
    exact hGclosed.preimage hmapL_cont
  have hLconv : Convex ℝ {p : X × Y | p.2 ∈ L p.1} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hp := hGconv (show (p₁.1, p₁.2 - (f x₀ + Df (p₁.1 - x₀))) ∈
        {q : X × Y | q.2 ∈ G q.1} from hp₁)
      (show (p₂.1, p₂.2 - (f x₀ + Df (p₂.1 - x₀))) ∈
        {q : X × Y | q.2 ∈ G q.1} from hp₂) ha hb hab
    have hlin : (a • p₁.2 + b • p₂.2) - (f x₀ + Df ((a • p₁.1 + b • p₂.1) - x₀)) =
        a • (p₁.2 - (f x₀ + Df (p₁.1 - x₀))) + b • (p₂.2 - (f x₀ + Df (p₂.1 - x₀))) := by
      have hx_comb : (a • p₁.1 + b • p₂.1) - x₀ = a • (p₁.1 - x₀) + b • (p₂.1 - x₀) := by
        have hx0 : (a + b) • x₀ = x₀ := by rw [hab, one_smul]
        calc (a • p₁.1 + b • p₂.1) - x₀
            = (a • p₁.1 + b • p₂.1) - (a + b) • x₀ := by rw [hx0]
          _ = a • (p₁.1 - x₀) + b • (p₂.1 - x₀) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      have hf0 : (a + b) • f x₀ = f x₀ := by rw [hab, one_smul]
      rw [hx_comb, map_add, map_smul, map_smul]
      calc (a • p₁.2 + b • p₂.2) - (f x₀ + (a • Df (p₁.1 - x₀) + b • Df (p₂.1 - x₀)))
          = (a • p₁.2 + b • p₂.2) - ((a + b) • f x₀ +
              (a • Df (p₁.1 - x₀) + b • Df (p₂.1 - x₀))) := by rw [hf0]
        _ = a • (p₁.2 - (f x₀ + Df (p₁.1 - x₀))) + b • (p₂.2 - (f x₀ + Df (p₂.1 - x₀))) := by
            simp only [add_smul, smul_add, smul_sub]; abel
    change (a • p₁.2 + b • p₂.2) - (f x₀ + Df ((a • p₁.1 + b • p₂.1) - x₀)) ∈
      G (a • p₁.1 + b • p₂.1)
    rw [hlin]
    exact hp
  have h0L : (0 : Y) ∈ L x₀ := by
    change 0 - (f x₀ + Df (x₀ - x₀)) ∈ G x₀
    simpa only [sub_self, map_zero, add_zero, zero_sub] using h0G
  obtain ⟨r₀, hr₀_pos, hreg⟩ :=
    robinson_ursescu_metric_regularity hLclosed hLconv h0L hcore one_pos
  let κ₀ : ℝ := 4 / r₀
  have hκ₀_pos : 0 < κ₀ := by positivity
  let ε : ℝ := 1 / (2 * κ₀)
  have hε_pos : 0 < ε := by positivity
  have hstrict := (hf.isLittleO.def hε_pos)
  rw [Metric.eventually_nhds_iff] at hstrict
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := hstrict
  let R : ℝ := min (1 / 2) (δ₁ / 2)
  have hR_pos : 0 < R := lt_min (by norm_num) (half_pos hδ₁_pos)
  let ρ : ℝ := min (R / 2) (min (r₀ / 8) (R / (8 * κ₀)))
  have hρ_pos : 0 < ρ := lt_min (half_pos hR_pos) (lt_min (by positivity) (by positivity))
  refine ⟨ρ, hρ_pos, 2 * κ₀, by positivity, fun u₀ q₀ p hu₀_ball hq₀G hq₀_ball hp_ball ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hu₀_ball
  rw [Metric.mem_closedBall, dist_zero_right] at hq₀_ball hp_ball
  have hρ_le_R2 : ρ ≤ R / 2 := min_le_left _ _
  have hρ_le_r08 : ρ ≤ r₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le_Rκ : ρ ≤ R / (8 * κ₀) := (min_le_right _ _).trans (min_le_right _ _)
  have hlip_err : ∀ u v : X, u ∈ Metric.closedBall x₀ R → v ∈ Metric.closedBall x₀ R →
      ‖(f u - f v) - Df (u - v)‖ ≤ ε * ‖u - v‖ := by
    intro u v hu hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hu hv
    have huv_dist : dist (u, v) (x₀, x₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hR_lt : R < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
      exact ⟨by rw [dist_eq_norm]; exact hu.trans_lt hR_lt,
        by rw [dist_eq_norm]; exact hv.trans_lt hR_lt⟩
    have hspec := hδ₁_spec huv_dist
    simpa only [Real.norm_eq_abs] using hspec
  have herr_bnd : ∀ u : X, u ∈ Metric.closedBall x₀ R →
      ‖f u - f x₀ - Df (u - x₀)‖ ≤ r₀ / 16 := by
    intro u hu
    have h1 := hlip_err u x₀ hu (Metric.mem_closedBall_self hR_pos.le)
    have huR : ‖u - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    calc ‖f u - f x₀ - Df (u - x₀)‖
        ≤ ε * ‖u - x₀‖ := h1
      _ ≤ ε * R := by gcongr
      _ ≤ (1 / (2 * κ₀)) * (1 / 2) := by
          gcongr
          exact min_le_left _ _
      _ = r₀ / 16 := by dsimp only [ε, κ₀]; field_simp [hr₀_pos.ne']; norm_num
  let res : X → Y → Y := fun u q ↦ q - (f u - f x₀ - Df (u - x₀))
  have hres_ball : ∀ u q, u ∈ Metric.closedBall x₀ R → ‖q‖ ≤ ρ →
      res u q ∈ Metric.closedBall (0 : Y) (r₀ / 2) := by
    intro u q hu hq
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖res u q‖
        ≤ ‖q‖ + ‖f u - f x₀ - Df (u - x₀)‖ := norm_sub_le _ _
      _ ≤ ρ + r₀ / 16 := add_le_add hq (herr_bnd u hu)
      _ ≤ r₀ / 8 + r₀ / 16 := by gcongr
      _ ≤ r₀ / 2 := by linarith
  have hres_mem : ∀ u q, q - f u ∈ G u → res u q ∈ L u := by
    intro u q hq
    change (q - (f u - f x₀ - Df (u - x₀))) - (f x₀ + Df (u - x₀)) ∈ G u
    have heq : (q - (f u - f x₀ - Df (u - x₀))) - (f x₀ + Df (u - x₀)) = q - f u := by abel
    rwa [heq]
  have hκ_step : ∀ u ∈ Metric.closedBall x₀ R, 2 * (‖u - x₀‖ + 1) / r₀ ≤ κ₀ := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hR1 : R ≤ 1 / 2 := min_le_left _ _
    dsimp only [κ₀]
    gcongr
    linarith
  have hu₀_R : u₀ ∈ Metric.closedBall x₀ R :=
    Metric.closedBall_subset_closedBall (hρ_le_R2.trans (half_le_self hR_pos.le))
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₀_ball)
  let target₀ : Y := res u₀ p
  have hres₀_mem : res u₀ q₀ ∈ L u₀ := hres_mem u₀ q₀ hq₀G
  have htarget₀_ball : target₀ ∈ Metric.closedBall (0 : Y) (r₀ / 2) :=
    hres_ball u₀ p hu₀_R hp_ball
  obtain ⟨u₁, hu₁L, hu₁_dist⟩ :=
    hreg u₀ (res u₀ q₀) target₀ hres₀_mem htarget₀_ball
  have hu₁_sub : ‖u₁ - u₀‖ ≤ κ₀ * ‖p - q₀‖ := by
    rw [norm_sub_rev u₁ u₀]
    have hdiff : target₀ - res u₀ q₀ = p - q₀ := by dsimp only [target₀, res]; abel
    rw [hdiff] at hu₁_dist
    exact hu₁_dist.trans (mul_le_mul_of_nonneg_right (hκ_step u₀ hu₀_R) (norm_nonneg _))
  have h2κ_bound : 2 * ‖u₁ - u₀‖ ≤ R / 2 := by
    have hpq : ‖p - q₀‖ ≤ 2 * ρ := by
      calc ‖p - q₀‖ ≤ ‖p‖ + ‖q₀‖ := norm_sub_le _ _
        _ ≤ ρ + ρ := add_le_add hp_ball hq₀_ball
        _ = 2 * ρ := by ring
    calc 2 * ‖u₁ - u₀‖
        ≤ 2 * (κ₀ * ‖p - q₀‖) := by gcongr
      _ ≤ 2 * (κ₀ * (2 * ρ)) := by gcongr
      _ = (4 * κ₀) * ρ := by ring
      _ ≤ (4 * κ₀) * (R / (8 * κ₀)) := by gcongr
      _ = R / 2 := by field_simp [hκ₀_pos.ne']; ring
  have hu₁_R : u₁ ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖u₁ - x₀‖
        = ‖(u₁ - u₀) + (u₀ - x₀)‖ := by abel_nf
      _ ≤ ‖u₁ - u₀‖ + ‖u₀ - x₀‖ := norm_add_le _ _
      _ ≤ R / 4 + ρ := by linarith
      _ ≤ R / 4 + R / 2 := by gcongr
      _ ≤ R := by linarith
  let PicardState (n : ℕ) := Σ' (u_curr : X) (u_prev : X),
    (u_curr ∈ Metric.closedBall x₀ R) ∧
    (u_prev ∈ Metric.closedBall x₀ R) ∧
    (res u_prev p ∈ L u_curr) ∧
    (‖u_curr - u_prev‖ ≤ ((1 / 2 : ℝ) ^ n) * ‖u₁ - u₀‖) ∧
    (‖u_curr - u₀‖ ≤ (2 - (1 / 2 : ℝ) ^ n) * ‖u₁ - u₀‖)
  let picard_step : ∀ (n : ℕ) (st : PicardState n), PicardState (n + 1) := fun n st ↦ by
    let ucurr := st.1
    let uprev := st.2.1
    let hcurr_R := st.2.2.1
    let hprev_R := st.2.2.2.1
    let hmem_L := st.2.2.2.2.1
    let hstep_le := st.2.2.2.2.2.1
    let hdist_u0 := st.2.2.2.2.2.2
    have htarget_ball : res ucurr p ∈ Metric.closedBall (0 : Y) (r₀ / 2) :=
      hres_ball ucurr p hcurr_R hp_ball
    let hex := hreg ucurr (res uprev p) (res ucurr p) hmem_L htarget_ball
    let unext := hex.choose
    have hunext_L : res ucurr p ∈ L unext := hex.choose_spec.1
    have hunext_dist : ‖unext - ucurr‖ ≤
        (2 * (‖ucurr - x₀‖ + 1) / r₀) * ‖res ucurr p - res uprev p‖ := by
      rw [norm_sub_rev]
      exact hex.choose_spec.2
    have hdiff_res : ‖res ucurr p - res uprev p‖ ≤ ε * ‖ucurr - uprev‖ := by
      have hsub : res ucurr p - res uprev p = -((f ucurr - f uprev) - Df (ucurr - uprev)) := by
        dsimp only [res]; simp only [map_sub]; abel
      rw [hsub, norm_neg]
      exact hlip_err ucurr uprev hcurr_R hprev_R
    have hstep_next : ‖unext - ucurr‖ ≤ ((1 / 2 : ℝ) ^ (n + 1)) * ‖u₁ - u₀‖ := by
      have hκe : κ₀ * ε = 1 / 2 := by dsimp only [ε]; field_simp [hκ₀_pos.ne']
      calc ‖unext - ucurr‖
          ≤ κ₀ * ‖res ucurr p - res uprev p‖ :=
            hunext_dist.trans (mul_le_mul_of_nonneg_right (hκ_step ucurr hcurr_R) (norm_nonneg _))
        _ ≤ κ₀ * (ε * ‖ucurr - uprev‖) := by gcongr
        _ = (1 / 2 : ℝ) * ‖ucurr - uprev‖ := by rw [← mul_assoc, hκe]
        _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n) * ‖u₁ - u₀‖) := by gcongr
        _ = ((1 / 2 : ℝ) ^ (n + 1)) * ‖u₁ - u₀‖ := by rw [pow_succ']; ring
    have hdist_next : ‖unext - u₀‖ ≤ (2 - (1 / 2 : ℝ) ^ (n + 1)) * ‖u₁ - u₀‖ := by
      calc ‖unext - u₀‖
          = ‖(unext - ucurr) + (ucurr - u₀)‖ := by abel_nf
        _ ≤ ‖unext - ucurr‖ + ‖ucurr - u₀‖ := norm_add_le _ _
        _ ≤ ((1 / 2 : ℝ) ^ (n + 1)) * ‖u₁ - u₀‖ + (2 - (1 / 2 : ℝ) ^ n) * ‖u₁ - u₀‖ :=
            add_le_add hstep_next hdist_u0
        _ = (2 - (1 / 2 : ℝ) ^ (n + 1)) * ‖u₁ - u₀‖ := by rw [pow_succ]; ring
    have hunext_R : unext ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h2le : 2 - (1 / 2 : ℝ) ^ (n + 1) ≤ 2 := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith
      have hdist_R2 : ‖unext - u₀‖ ≤ R / 2 := by
        calc ‖unext - u₀‖
            ≤ (2 - (1 / 2 : ℝ) ^ (n + 1)) * ‖u₁ - u₀‖ := hdist_next
          _ ≤ 2 * ‖u₁ - u₀‖ := by gcongr
          _ ≤ R / 2 := h2κ_bound
      calc ‖unext - x₀‖
          = ‖(unext - u₀) + (u₀ - x₀)‖ := by abel_nf
        _ ≤ ‖unext - u₀‖ + ‖u₀ - x₀‖ := norm_add_le _ _
        _ ≤ R / 2 + ρ := add_le_add hdist_R2 hu₀_ball
        _ ≤ R / 2 + R / 2 := by gcongr
        _ = R := by ring
    exact ⟨unext, ucurr, hunext_R, hcurr_R, hunext_L, hstep_next, hdist_next⟩
  let picard : ∀ n : ℕ, PicardState n := Nat.rec
    ⟨u₁, u₀, hu₁_R, hu₀_R, hu₁L, by simp, by norm_num⟩ picard_step
  let u_seq : ℕ → X := fun n ↦ (picard n).1
  have hu_prev_eq : ∀ n : ℕ, (picard (n + 1)).2.1 = u_seq n := fun _ ↦ rfl
  have hstep_seq : ∀ n : ℕ, ‖u_seq (n + 1) - u_seq n‖ ≤ ((1 / 2 : ℝ) ^ (n + 1)) * ‖u₁ - u₀‖ :=
    fun n ↦ by
      have h := (picard (n + 1)).2.2.2.2.2.1
      rwa [hu_prev_eq] at h
  have hcauchy : CauchySeq u_seq := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 / 2 * ‖u₁ - u₀‖) (by norm_num) fun n ↦ ?_
    rw [dist_comm, dist_eq_norm]
    have hpow : (1 / 2 : ℝ) ^ (n + 1) * ‖u₁ - u₀‖ =
        (1 / 2 * ‖u₁ - u₀‖) * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ']; ring
    rw [← hpow]
    exact hstep_seq n
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_dist : ‖xStar - u₀‖ ≤ (2 * κ₀) * ‖p - q₀‖ := by
    have hbound : ∀ n : ℕ, ‖u_seq n - u₀‖ ≤ 2 * ‖u₁ - u₀‖ := fun n ↦ by
      have h := (picard n).2.2.2.2.2.2
      have h2le : 2 - (1 / 2 : ℝ) ^ n ≤ 2 := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      exact h.trans (mul_le_mul_of_nonneg_right h2le (norm_nonneg _))
    have hlim_norm : Tendsto (fun n ↦ ‖u_seq n - u₀‖) atTop (𝓝 ‖xStar - u₀‖) :=
      (hxStar_lim.sub tendsto_const_nhds).norm
    have h1 : ‖xStar - u₀‖ ≤ 2 * ‖u₁ - u₀‖ :=
      le_of_tendsto hlim_norm (Eventually.of_forall hbound)
    calc ‖xStar - u₀‖ ≤ 2 * ‖u₁ - u₀‖ := h1
      _ ≤ 2 * (κ₀ * ‖p - q₀‖) := by gcongr
      _ = (2 * κ₀) * ‖p - q₀‖ := by ring
  have hxStar_R : xStar ∈ Metric.closedBall x₀ R :=
    Metric.isClosed_closedBall.mem_of_tendsto hxStar_lim
      (Eventually.of_forall fun n ↦ (picard n).2.2.1)
  have hf_lim : Tendsto (fun n ↦ f (u_seq n)) atTop (𝓝 (f xStar)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hlim_norm : Tendsto (fun n ↦ (‖Df‖ + ε) * ‖u_seq n - xStar‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ‖u_seq n - xStar‖) atTop (𝓝 ‖xStar - xStar‖) :=
        (hxStar_lim.sub tendsto_const_nhds).norm
      rw [sub_self, norm_zero] at h0
      simpa only [mul_zero] using h0.const_mul (‖Df‖ + ε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_norm) η hη
    refine ⟨N, fun n hn ↦ ?_⟩
    have herr := hlip_err (u_seq n) xStar (picard n).2.2.1 hxStar_R
    have hbound : ‖f (u_seq n) - f xStar‖ ≤ (‖Df‖ + ε) * ‖u_seq n - xStar‖ := by
      calc ‖f (u_seq n) - f xStar‖
          = ‖(f (u_seq n) - f xStar - Df (u_seq n - xStar)) + Df (u_seq n - xStar)‖ := by abel_nf
        _ ≤ ‖f (u_seq n) - f xStar - Df (u_seq n - xStar)‖ + ‖Df (u_seq n - xStar)‖ :=
            norm_add_le _ _
        _ ≤ ε * ‖u_seq n - xStar‖ + ‖Df‖ * ‖u_seq n - xStar‖ :=
            add_le_add herr (Df.le_opNorm _)
        _ = (‖Df‖ + ε) * ‖u_seq n - xStar‖ := by ring
    have hN' := hN n hn
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hN'
    rw [dist_eq_norm]
    exact hbound.trans_lt hN'
  have hres_lim : Tendsto (fun n ↦ res (u_seq n) p) atTop (𝓝 (res xStar p)) := by
    refine tendsto_const_nhds.sub ((hf_lim.sub tendsto_const_nhds).sub ?_)
    exact (Df.continuous.continuousAt.tendsto).comp (hxStar_lim.sub tendsto_const_nhds)
  have hpair_lim : Tendsto (fun n ↦ (u_seq (n + 1), res (u_seq n) p)) atTop
      (𝓝 (xStar, res xStar p)) :=
    (hxStar_lim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds hres_lim
  have hpair_mem : ∀ n : ℕ, (u_seq (n + 1), res (u_seq n) p) ∈ {q : X × Y | q.2 ∈ L q.1} :=
    fun n ↦ (picard (n + 1)).2.2.2.2.1
  have hxStar_L : res xStar p ∈ L xStar :=
    hLclosed.mem_of_tendsto hpair_lim (Eventually.of_forall hpair_mem)
  refine ⟨xStar, ?_, hxStar_dist⟩
  change (p - (f xStar - f x₀ - Df (xStar - x₀))) - (f x₀ + Df (xStar - x₀)) ∈ G xStar at hxStar_L
  have heq : (p - (f xStar - f x₀ - Df (xStar - x₀))) - (f x₀ + Df (xStar - x₀)) =
      p - f xStar := by abel
  rwa [heq] at hxStar_L

end RobinsonUrsescu

end OptimizationDynamics.ConvexAnalysis
