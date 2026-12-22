/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Dynamics.ProjectedFlow.Nonmonotone
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.HilbertRademacher
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import OptimizationDynamics.Dynamics.ProjectedFlow
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Continuous nonmonotone and pseudomonotone projected dynamical systems

Extends `OptimizationDynamics.Dynamics.ProjectedFlow` to **general continuous (possibly
nonmonotone or pseudomonotone) vector fields with linear growth** on nonempty closed convex
sets in finite-dimensional real inner product spaces (`[ProperSpace H]`), using piecewise-constant
forced projected flows (`G = 0`), discrete Grönwall bounds, Arzelà–Ascoli compactness, and
the Minty integral-inequality limit.

Main results:
- `exists_continuous_projected_dynamical_solution_on`: finite-horizon existence, feasibility,
  native absolute continuity, Lipschitz bound, and exact metric-projection derivative a.e.
- `exists_continuous_projected_dynamical_solution`: global existence on `[0, ∞)` by unit-step
  concatenation.
- `pseudomonotone_projected_dist_antitone`: Fejér / Lyapunov distance descent along any
  projected solution of a pseudomonotone field toward any variational-inequality equilibrium.
-/

public section

open Filter Function MeasureTheory Metric Set
open OptimizationDynamics.VariationalAnalysis
open scoped Topology InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A vector field `F : H → H` is pseudomonotone on `C` (in the Karamardian sense) if
`0 ≤ ⟪F x, y - x⟫ → 0 ≤ ⟪F y, y - x⟫` for all `x, y ∈ C`. -/
@[expose, folklore]
def IsFieldPseudomonotoneOn (C : Set H) (F : H → H) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪F x, y - x⟫_ℝ → 0 ≤ ⟪F y, y - x⟫_ℝ

private lemma isMonotone_zero_fn :
    (SetValuedOperator.ofFunction (fun _ : H ↦ (0 : H))).IsMonotone :=
  by rintro x y _ _ rfl rfl; simp

private lemma lipschitzOnWith_glue_Icc_cont {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {K : NNReal} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : LipschitzOnWith K f (Icc a b)) (hr : LipschitzOnWith K f (Icc b c)) :
    LipschitzOnWith K f (Icc a c) :=
  LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    suffices hh : ∀ {x y : ℝ}, x ∈ Icc a c → y ∈ Icc a c → x ≤ y →
        dist (f x) (f y) ≤ (K : ℝ) * dist x y by
      rcases le_total u v with huv | hvu
      · exact hh hu hv huv
      · rw [dist_comm, dist_comm u v]; exact hh hv hu hvu
    intro x y hx hy hxy
    by_cases hxb : x ≤ b
    · by_cases hyb : y ≤ b
      · exact hl.dist_le_mul x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
      · have h1 := hl.dist_le_mul x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
        have h2 := hr.dist_le_mul b ⟨le_rfl, hbc⟩ y ⟨le_of_not_ge hyb, hy.2⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxb), neg_sub] at h1
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hyb)), neg_sub] at h2
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
        linarith [dist_triangle (f x) (f b) (f y)]
    · exact hr.dist_le_mul x ⟨le_of_not_ge hxb, hx.2⟩
        y ⟨(le_of_not_ge hxb).trans hxy, hy.2⟩

/-- **Finite-horizon projected dynamical systems for continuous nonmonotone fields with linear
growth.** On any nonempty closed convex set `C` in a finite-dimensional real inner product space,
a continuous field `F` satisfying `‖F x‖ ≤ K * (1 + ‖x‖)` on `C` admits a feasible, natively
absolutely continuous solution on `[0, T]` with the exact tangent-cone metric-projection
derivative a.e.
Adapted from [dupuis1993] (differs from the source theorem by working with continuous linear-growth
fields via piecewise-constant projected Euler steps and Minty integral inequalities). -/
@[main_result, cite dupuis1993 "Projected dynamical systems on convex sets"
  (relation := adapted)]
theorem exists_continuous_projected_dynamical_solution_on [ProperSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hcont : ContinuousOn F C) {K : ℝ} (hK : 0 ≤ K)
    (hgrowth : ∀ x ∈ C, ‖F x‖ ≤ K * (1 + ‖x‖))
    {p : H} (hp : p ∈ C) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u : ℝ → H, u 0 = p ∧ (∀ t ∈ Icc 0 T, u t ∈ C) ∧
      AbsolutelyContinuousOnInterval u 0 T ∧
      (∃ M : NNReal, LipschitzOnWith M u (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt u (metricProjection (posTangentConeAt C (u t)) (-F (u t))) t) := by
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨fun _ ↦ p, rfl, fun t ht ↦ by rwa [le_antisymm ht.2 ht.1],
      (LipschitzWith.const p).lipschitzOnWith.absolutelyContinuousOnInterval,
      ⟨0, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        simp [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]⟩, by simp⟩
  have hT_pos : 0 < T := hT.lt_of_ne' hT0
  let flow0 (c : H) : ℝ → H → H :=
    projectedEvolution hne hclosed hconv (mono_sub_const isMonotone_zero_fn c)
      (continuous_const.sub continuous_const)
  have hflow0_spec (c : H) {q : H} (hq : q ∈ C) :
      flow0 c 0 q = q ∧ (∀ t ≥ 0, flow0 c t q ∈ C) ∧
        LipschitzOnWith ‖c‖₊ (fun t ↦ flow0 c t q) (Ici 0) := by
    obtain ⟨h0, ⟨hmem, _, _⟩, hlip⟩ := projectedEvolution_hilbert_spec hne hclosed hconv
      (mono_sub_const isMonotone_zero_fn c) (continuous_const.sub continuous_const) hq
    refine ⟨h0, hmem, ?_⟩
    change LipschitzOnWith ‖0 - c‖₊ (fun t ↦ flow0 c t q) (Ici 0) at hlip
    rwa [zero_sub, nnnorm_neg] at hlip
  let step (n : ℕ) : ℝ := T / ((n : ℝ) + 1)
  have hstep_pos (n : ℕ) : 0 < step n := div_pos hT_pos (by positivity)
  have hstep_zero : Tendsto step atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by dsimp only [step]; ring
  have hEqT (n : ℕ) : ((n + 1 : ℕ) : ℝ) * step n = T := by
    dsimp only [step]; push_cast; field_simp
  let node (n : ℕ) : ℕ → {q : H // q ∈ C} :=
    Nat.rec ⟨p, hp⟩ fun _ q ↦
      ⟨flow0 (-F q.1) (step n) q.1, (hflow0_spec (-F q.1) q.2).2.1 (step n) (hstep_pos n).le⟩
  let gn (n : ℕ) : ℝ → H := fun r ↦ -F (node n ⌊r / step n⌋₊).1
  let un (n : ℕ) : ℝ → H := fun r ↦
    if r ≤ 0 then p
    else let k := ⌊r / step n⌋₊; flow0 (-F (node n k).1) (r - (k : ℝ) * step n) (node n k).1
  have hun_0 (n : ℕ) : un n 0 = p := by simp [un]
  have hun_cell (n k : ℕ) {r : ℝ}
      (h1 : (k : ℝ) * step n ≤ r) (h2 : r ≤ ((k + 1 : ℕ) : ℝ) * step n) :
      un n r = flow0 (-F (node n k).1) (r - (k : ℝ) * step n) (node n k).1 := by
    by_cases hr0 : r ≤ 0
    · have hreq : r = 0 := le_antisymm hr0
        ((mul_nonneg (Nat.cast_nonneg k) (hstep_pos n).le).trans h1)
      have hk0 : k = 0 := by
        by_contra hk
        have : 0 < (k : ℝ) * step n := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
          (hstep_pos n)
        linarith
      subst hk0; subst hreq
      rw [hun_0 n, Nat.cast_zero, zero_mul, sub_self]
      have h0 : flow0 (-F (node n 0).1) 0 (node n 0).1 = (node n 0).1 :=
        (hflow0_spec (-F (node n 0).1) (node n 0).2).1
      rw [h0]; rfl
    · have hgt : 0 < r := lt_of_not_ge hr0
      dsimp only [un]; rw [ite_eq_right hr0]
      by_cases hrt : r = ((k + 1 : ℕ) : ℝ) * step n
      · have hfl : ⌊r / step n⌋₊ = k + 1 := by
          rw [hrt, mul_div_cancel_right₀ _ (hstep_pos n).ne', Nat.floor_natCast]
        have h0 : flow0 (-F (node n (k + 1)).1) 0 (node n (k + 1)).1 = (node n (k + 1)).1 :=
          (hflow0_spec _ (node n (k + 1)).2).1
        rw [hfl, hrt, sub_self, h0]
        have hdiff : ((k + 1 : ℕ) : ℝ) * step n - (k : ℝ) * step n = step n := by
          push_cast; ring
        rw [hdiff]
      · have hfl : ⌊r / step n⌋₊ = k :=
          (Nat.floor_eq_iff (div_nonneg hgt.le (hstep_pos n).le)).mpr
          ⟨(le_div_iff₀ (hstep_pos n)).mpr h1,
            (div_lt_iff₀ (hstep_pos n)).mpr (by
              have := h2.lt_of_ne hrt; push_cast at this; linarith)⟩
        rw [hfl]
  -- Discrete Grönwall bound on nodes yields a uniform Lipschitz constant `M`.
  have hnode_gron (n k : ℕ) :
      1 + ‖(node n k).1‖ ≤ (1 + ‖p‖) * Real.exp (K * ((k : ℝ) * step n)) := by
    induction k with
    | zero => simp [node]
    | succ k ih =>
      have hl := (hflow0_spec (-F (node n k).1) (node n k).2).2.2.dist_le_mul
        (step n) (hstep_pos n).le 0 le_rfl
      rw [(hflow0_spec (-F (node n k).1) (node n k).2).1, dist_eq_norm, coe_nnnorm, norm_neg,
        Real.dist_eq, sub_zero, abs_of_pos (hstep_pos n)] at hl
      have hg := hgrowth (node n k).1 (node n k).2
      have htri : ‖(node n (k + 1)).1‖ ≤
          ‖(node n k).1‖ + ‖(node n (k + 1)).1 - (node n k).1‖ := by
        simpa only [add_sub_cancel] using norm_add_le (node n k).1
          ((node n (k + 1)).1 - (node n k).1)
      have hstep_b : 1 + ‖(node n (k + 1)).1‖ ≤
          (1 + K * step n) * (1 + ‖(node n k).1‖) := by
        have h1 : ‖(node n (k + 1)).1 - (node n k).1‖ ≤
            K * (1 + ‖(node n k).1‖) * step n :=
          hl.trans (mul_le_mul_of_nonneg_right hg (hstep_pos n).le)
        nlinarith
      have hexp := Real.add_one_le_exp (K * step n)
      calc 1 + ‖(node n (k + 1)).1‖
          ≤ (1 + K * step n) * (1 + ‖(node n k).1‖) := hstep_b
        _ ≤ Real.exp (K * step n) * ((1 + ‖p‖) * Real.exp (K * ((k : ℝ) * step n))) :=
            mul_le_mul (by linarith) ih (by positivity) (Real.exp_pos _).le
        _ = (1 + ‖p‖) * Real.exp (K * (((k + 1 : ℕ) : ℝ) * step n)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  set M : ℝ := K * ((1 + ‖p‖) * Real.exp (K * T))
  have hM_nn : 0 ≤ M := by positivity
  have hF_node_le (n k : ℕ) (hk : k ≤ n + 1) : ‖F (node n k).1‖ ≤ M := by
    have hkT : (k : ℝ) * step n ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hstep_pos n).le).trans_eq (hEqT n)
    calc ‖F (node n k).1‖ ≤ K * (1 + ‖(node n k).1‖) := hgrowth _ (node n k).2
      _ ≤ K * ((1 + ‖p‖) * Real.exp (K * ((k : ℝ) * step n))) :=
          mul_le_mul_of_nonneg_left (hnode_gron n k) hK
      _ ≤ M := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT hK))
            (by positivity)) hK
  have hun_mem (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : un n t ∈ C := by
    set k := ⌊t / step n⌋₊
    have h1 : (k : ℝ) * step n ≤ t :=
      (le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg ht.1 (hstep_pos n).le))
    have h2 : t ≤ ((k + 1 : ℕ) : ℝ) * step n :=
      (div_le_iff₀ (hstep_pos n)).mp (by push_cast; exact (Nat.lt_floor_add_one (t / step n)).le)
    rw [hun_cell n k h1 h2]
    exact (hflow0_spec (-F (node n k).1) (node n k).2).2.1 (t - (k : ℝ) * step n) (by linarith)
  have hun_lip (n : ℕ) : LipschitzOnWith M.toNNReal (un n) (Icc 0 T) := by
    have hprefix (m : ℕ) (hm : m ≤ n + 1) :
        LipschitzOnWith M.toNNReal (un n) (Icc 0 ((m : ℝ) * step n)) := by
      induction m with
      | zero =>
        exact LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
          simp [le_antisymm (by simpa using ha.2) ha.1, le_antisymm (by simpa using hb.2) hb.1]
      | succ m ih =>
        apply lipschitzOnWith_glue_Icc_cont (mul_nonneg (Nat.cast_nonneg m) (hstep_pos n).le)
          (by push_cast; linarith [hstep_pos n]) (ih (Nat.le_of_succ_le hm))
        refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
        rw [hun_cell n m ha.1 ha.2, hun_cell n m hb.1 hb.2]
        have hF_le : ‖-F (node n m).1‖₊ ≤ M.toNNReal := by
          change (‖-F (node n m).1‖ : ℝ) ≤ (M.toNNReal : ℝ)
          rw [norm_neg, Real.coe_toNNReal M hM_nn]
          exact hF_node_le n m (Nat.le_of_succ_le hm)
        have hL := (hflow0_spec (-F (node n m).1) (node n m).2).2.2.weaken hF_le
        have hd := hL.dist_le_mul (a - (m : ℝ) * step n) (sub_nonneg.mpr ha.1)
          (b - (m : ℝ) * step n) (sub_nonneg.mpr hb.1)
        simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hd
    simpa only [hEqT n] using hprefix (n + 1) le_rfl
  -- Extract a uniformly convergent subsequence via Arzelà–Ascoli.
  let f : ℕ → C(Icc 0 T, H) := fun n ↦
    ⟨fun t ↦ un n t.1, (hun_lip n).continuousOn.domRestrict⟩
  have hMnn : (M.toNNReal : ℝ) = M := Real.coe_toNNReal M hM_nn
  have hmem_ball (n : ℕ) (t : Icc 0 T) : f n t ∈ closedBall p (M * T) := by
    rw [mem_closedBall]; change dist (un n t.1) p ≤ M * T
    rw [← hun_0 n]
    have hl := (hun_lip n).dist_le_mul t.1 t.2 0 (left_mem_Icc.mpr hT)
    rw [hMnn, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left t.2.2 hM_nn)
  have heq_cont : Equicontinuous (fun n ↦ ⇑(f n)) := fun t ↦ by
    rw [Metric.equicontinuousAt_iff]; intro δ hδ
    refine ⟨δ / (M + 1), div_pos hδ (by positivity), fun s hs n ↦ ?_⟩
    have hl := (hun_lip n).dist_le_mul t.1 t.2 s.1 s.2
    rw [hMnn] at hl
    calc dist (f n t) (f n s) = dist (un n t.1) (un n s.1) := rfl
      _ ≤ M * dist t.1 s.1 := hl
      _ ≤ (M + 1) * dist s t := by
          have hd : dist t.1 s.1 = dist s t := by rw [dist_comm]; rfl
          rw [hd]; nlinarith [dist_nonneg (x := s) (y := t)]
      _ < (M + 1) * (δ / (M + 1)) := mul_lt_mul_of_pos_left hs (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hcomp := ContinuousMap.isCompact_closure_range_of_equicontinuous
    (isCompact_closedBall p (M * T)) heq_cont hmem_ball
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let u : ℝ → H := IccExtend hT g
  have hu_lim (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun k ↦ un (φ k) t) atTop (𝓝 (u t)) := by
    have h1 := (continuous_eval_const (⟨t, ht⟩ : Icc 0 T)).continuousAt.tendsto.comp hφ_lim
    rw [show u t = g ⟨t, ht⟩ from IccExtend_of_mem hT g ht]
    exact h1
  have hu_unif : TendstoUniformlyOn (fun k ↦ un (φ k)) u atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim δ hδ
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    rw [show u t = g ⟨t, ht⟩ from IccExtend_of_mem hT g ht, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := f (φ k)) (g := g) ⟨t, ht⟩).trans_lt (hN k hk)
  have hu_0 : u 0 = p := tendsto_nhds_unique (hu_lim 0 (left_mem_Icc.mpr hT))
    (tendsto_const_nhds.congr fun k ↦ (hun_0 (φ k)).symm)
  have hu_mem (t : ℝ) (ht : t ∈ Icc 0 T) : u t ∈ C :=
    hclosed.mem_of_tendsto (hu_lim t ht) (.of_forall fun k ↦ hun_mem (φ k) t ht)
  have hu_lip : LipschitzOnWith M.toNNReal u (Icc 0 T) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦
      le_of_tendsto ((hu_lim a ha).dist (hu_lim b hb))
        (.of_forall fun k ↦ (hun_lip (φ k)).dist_le_mul a ha b hb)
  have hAC : AbsolutelyContinuousOnInterval u 0 T := by
    have hu_uIcc : LipschitzOnWith M.toNNReal u (uIcc 0 T) := by
      simpa only [uIcc_of_le hT] using hu_lip
    exact hu_uIcc.absolutelyContinuousOnInterval
  -- Uniform convergence `gn (φ k) → -F ∘ u` on `[0, T]` via uniform continuity on a compact set.
  have hS_cpt : IsCompact (C ∩ closedBall p (M * T)) :=
    (isCompact_closedBall p (M * T)).inter_left hclosed
  have hF_unif := hS_cpt.uniformContinuousOn_of_continuous (hcont.mono inter_subset_left)
  have hgn_unif :
      TendstoUniformlyOn (fun k ↦ gn (φ k)) (fun r ↦ -F (u r)) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_unif ε hε
    have hstep_φ : Tendsto (fun k ↦ step (φ k)) atTop (𝓝 0) :=
      hstep_zero.comp hφ_mono.tendsto_atTop
    have hMstep : Tendsto (fun k ↦ M * step (φ k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hstep_φ.const_mul M
    filter_upwards [hMstep.eventually (gt_mem_nhds (half_pos hδ_pos)),
      Metric.tendstoUniformlyOn_iff.mp hu_unif (δ / 2) (half_pos hδ_pos)] with k hk1 hk2 r hr
    set m := ⌊r / step (φ k)⌋₊
    set rm := (m : ℝ) * step (φ k)
    have hrm_le : rm ≤ r :=
      (le_div_iff₀ (hstep_pos (φ k))).mp (Nat.floor_le (div_nonneg hr.1 (hstep_pos (φ k)).le))
    have hrm_gt : r - step (φ k) < rm := by
      have := (div_lt_iff₀ (hstep_pos (φ k))).mp (Nat.lt_floor_add_one (r / step (φ k)))
      dsimp only [rm]; linarith
    have hrm_I : rm ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg m) (hstep_pos (φ k)).le,
      hrm_le.trans hr.2⟩
    have hnode_eq : (node (φ k) m).1 = un (φ k) rm := by
      rw [hun_cell (φ k) m le_rfl (by push_cast; linarith [hstep_pos (φ k)]),
        sub_self, (hflow0_spec _ (node (φ k) m).2).1]
    have hdist_r : dist (u r) (node (φ k) m).1 < δ := by
      rw [hnode_eq]
      have h1 : dist (u r) (un (φ k) r) < δ / 2 := hk2 r hr
      have h2 : dist (un (φ k) r) (un (φ k) rm) ≤ M * step (φ k) := by
        have hl := (hun_lip (φ k)).dist_le_mul r hr rm hrm_I
        rw [hMnn, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrm_le)] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left (by linarith) hM_nn)
      linarith [dist_triangle (u r) (un (φ k) r) (un (φ k) rm)]
    have hu_in : u r ∈ C ∩ closedBall p (M * T) :=
      ⟨hu_mem r hr, (isClosed_closedBall.mem_of_tendsto (hu_lim r hr)
        (.of_forall fun j ↦ hmem_ball (φ j) ⟨r, hr⟩))⟩
    have hnd_in : (node (φ k) m).1 ∈ C ∩ closedBall p (M * T) :=
      ⟨(node (φ k) m).2, hnode_eq ▸ hmem_ball (φ k) ⟨rm, hrm_I⟩⟩
    rw [dist_eq_norm]; dsimp only [gn]
    rw [show -F (u r) - -F (node (φ k) m).1 = -(F (u r) - F (node (φ k) m).1) by abel,
      norm_neg, ← dist_eq_norm]
    exact hδ (u r) hu_in (node (φ k) m).1 hnd_in hdist_r
  -- Minty integral inequality for `u` with `G = 0`, `g = -F ∘ u`.
  have hgn_aestrong (n : ℕ) : AEStronglyMeasurable (gn n) (volume.restrict (Icc 0 T)) := by
    let gsum : ℝ → H := fun r ↦
      ∑ k ∈ Finset.range (n + 1),
        (Ico ((k : ℝ) * step n) (((k + 1 : ℕ) : ℝ) * step n)).indicator
          (fun _ ↦ -F (node n k).1) r
    have hsm : StronglyMeasurable gsum :=
      Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        stronglyMeasurable_const.indicator measurableSet_Ico
    refine hsm.aestronglyMeasurable.congr ?_
    have hneT : ∀ᵐ r : ℝ, r ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hneT] with r hr hrT
    have hr_lt : r < T := hr.2.lt_of_ne hrT
    set k₀ := ⌊r / step n⌋₊
    have hk₀_mem : k₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr
      ((Nat.floor_lt (div_nonneg hr.1 (hstep_pos n).le)).mpr
        (by rw [div_lt_iff₀ (hstep_pos n)]; linarith [hEqT n]))
    have hr_in : r ∈ Ico ((k₀ : ℝ) * step n) (((k₀ + 1 : ℕ) : ℝ) * step n) :=
      ⟨(le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg hr.1 (hstep_pos n).le)),
        (div_lt_iff₀ (hstep_pos n)).mp (by push_cast; exact Nat.lt_floor_add_one (r / step n))⟩
    dsimp only [gsum, gn]
    rw [Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem hr_in]
    · intro k _ hk
      refine Set.indicator_of_notMem (fun hmem ↦ hk ?_) _
      have hfl : ⌊r / step n⌋₊ = k :=
        (Nat.floor_eq_iff (div_nonneg hr.1 (hstep_pos n).le)).mpr
          ⟨(le_div_iff₀ (hstep_pos n)).mpr hmem.1,
            (div_lt_iff₀ (hstep_pos n)).mpr (by push_cast at hmem; linarith [hmem.2])⟩
      exact hfl.symm
    · intro h; exact absurd hk₀_mem h
  have hu_ineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ C,
      (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 ≤
        ∫ r in a..b, ⟪-F (u r) - (0 : H), u r - z⟫_ℝ := by
    intro a b ha hab hb z hz
    have hcell_ineq (n k : ℕ) {p₁ p₂ : ℝ}
        (h1 : (k : ℝ) * step n ≤ p₁) (h12 : p₁ ≤ p₂)
        (h2 : p₂ ≤ ((k + 1 : ℕ) : ℝ) * step n) :
        (‖un n p₂ - z‖ ^ 2 - ‖un n p₁ - z‖ ^ 2) / 2 ≤
          ∫ r in p₁..p₂, ⟪gn n r, un n r - z⟫_ℝ := by
      have hh := const_forced_integral_ineq hne hclosed hconv isMonotone_zero_fn continuous_const
        (-F (node n k).1) (node n k).2 (sub_nonneg.mpr h1) (sub_le_sub_right h12 _) hz
      dsimp only at hh
      change (‖flow0 (-F (node n k).1) (p₂ - (k : ℝ) * step n) (node n k).1 - z‖ ^ 2 -
        ‖flow0 (-F (node n k).1) (p₁ - (k : ℝ) * step n) (node n k).1 - z‖ ^ 2) / 2 ≤
          ∫ r in (p₁ - (k : ℝ) * step n)..(p₂ - (k : ℝ) * step n),
            ⟪-F (node n k).1 - 0, flow0 (-F (node n k).1) r (node n k).1 - z⟫_ℝ at hh
      rw [← hun_cell n k h1 (h12.trans h2), ← hun_cell n k (h1.trans h12) h2] at hh
      refine hh.trans_eq ?_
      have hshift : ∫ r in (p₁ - (k : ℝ) * step n)..(p₂ - (k : ℝ) * step n),
          ⟪-F (node n k).1 - 0, flow0 (-F (node n k).1) r (node n k).1 - z⟫_ℝ =
          ∫ r in p₁..p₂,
            ⟪-F (node n k).1 - 0,
              flow0 (-F (node n k).1) (r - (k : ℝ) * step n) (node n k).1 - z⟫_ℝ := by
        simpa only [sub_eq_add_neg] using
          (intervalIntegral.integral_comp_sub_right
            (fun r ↦ ⟪-F (node n k).1 - 0, flow0 (-F (node n k).1) r (node n k).1 - z⟫_ℝ)
            ((k : ℝ) * step n) (a := p₁) (b := p₂)).symm
      rw [hshift]
      refine intervalIntegral.integral_congr_ae ?_
      have hne2 : ∀ᵐ r : ℝ, r ≠ ((k + 1 : ℕ) : ℝ) * step n := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne2] with r hr hmem
      rw [uIoc_of_le h12] at hmem
      have hfl : ⌊r / step n⌋₊ = k := (Nat.floor_eq_iff (div_nonneg
        ((mul_nonneg (Nat.cast_nonneg k) (hstep_pos n).le).trans (h1.trans hmem.1.le))
        (hstep_pos n).le)).mpr
        ⟨(le_div_iff₀ (hstep_pos n)).mpr (h1.trans hmem.1.le),
          (div_lt_iff₀ (hstep_pos n)).mpr (by
            have := (hmem.2.trans h2).lt_of_ne hr; push_cast at this; linarith)⟩
      rw [sub_zero, ← hun_cell n k (h1.trans hmem.1.le) (hmem.2.trans h2)]
      dsimp only [gn]; rw [hfl]
    have hgn_int_sub (n : ℕ) (p₁ p₂ : ℝ)
        (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ T) :
        IntervalIntegrable (fun r ↦ ⟪gn n r, un n r - z⟫_ℝ) volume p₁ p₂ := by
      have hm1 := (hgn_aestrong n).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc hp₁ hp₂) le_rfl)
      have hc2 : ContinuousOn (fun r ↦ un n r - z) (Icc p₁ p₂) :=
        ((hun_lip n).continuousOn.mono (Icc_subset_Icc hp₁ hp₂)).sub continuousOn_const
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hp₁₂]
      refine IntegrableOn.of_bound measure_Icc_lt_top
        (continuous_inner.comp_aestronglyMeasurable
          (hm1.prodMk (hc2.aestronglyMeasurable measurableSet_Icc)))
        (M * (M * T + ‖p - z‖)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (show ∀ᵐ r : ℝ, r ≠ T by simp [ae_iff, measure_singleton])]
        with r hr hrT
      have hk_le : ⌊r / step n⌋₊ ≤ n + 1 := Nat.le_of_lt
        ((Nat.floor_lt (div_nonneg (hp₁.trans hr.1) (hstep_pos n).le)).mpr
          (by rw [div_lt_iff₀ (hstep_pos n)]; linarith [(hr.2.trans hp₂).lt_of_ne hrT, hEqT n]))
      have h1 : ‖gn n r‖ ≤ M := by
        dsimp only [gn]; rw [norm_neg]; exact hF_node_le n _ hk_le
      have h2 : ‖un n r - z‖ ≤ M * T + ‖p - z‖ := by
        have hb1 := hmem_ball n ⟨r, hp₁.trans hr.1, hr.2.trans hp₂⟩
        rw [mem_closedBall] at hb1; change dist (un n r) p ≤ M * T at hb1
        rw [dist_eq_norm] at hb1
        have htri := norm_add_le (un n r - p) (p - z)
        rw [sub_add_sub_cancel] at htri; linarith
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hM_nn)
    have hsum_ineq (k : ℕ) :
        (‖un (φ k) b - z‖ ^ 2 - ‖un (φ k) a - z‖ ^ 2) / 2 ≤
          ∫ r in a..b, ⟪gn (φ k) r, un (φ k) r - z⟫_ℝ := by
      set n := φ k
      have hgrid (m : ℕ) (hm : m ≤ n + 1) :
          ∀ p₁ p₂, p₁ ∈ Icc 0 ((m : ℝ) * step n) →
            p₂ ∈ Icc 0 ((m : ℝ) * step n) →
            p₁ ≤ p₂ →
            (‖un n p₂ - z‖ ^ 2 - ‖un n p₁ - z‖ ^ 2) / 2 ≤
              ∫ r in p₁..p₂, ⟪gn n r, un n r - z⟫_ℝ := by
        induction m with
        | zero =>
          intro p₁ p₂ hp₁ hp₂ hp₁₂
          have e1 : p₁ = 0 := le_antisymm (by simpa using hp₁.2) hp₁.1
          have e2 : p₂ = 0 := le_antisymm (by simpa using hp₂.2) hp₂.1
          subst e1; subst e2; simp
        | succ m ih =>
          intro p₁ p₂ hp₁ hp₂ hp₁₂
          set tm := (m : ℝ) * step n
          have hmT : tm ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_succ_le hm))
              (hstep_pos n).le).trans_eq (hEqT n)
          have hp₂T : p₂ ≤ T :=
            hp₂.2.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
              (hstep_pos n).le).trans_eq (hEqT n))
          by_cases h1 : p₂ ≤ tm
          · exact ih (Nat.le_of_succ_le hm) p₁ p₂
              ⟨hp₁.1, hp₁₂.trans h1⟩ ⟨hp₂.1, h1⟩ hp₁₂
          · by_cases h2 : tm ≤ p₁
            · exact hcell_ineq n m h2 hp₁₂ hp₂.2
            · have hi1 := ih (Nat.le_of_succ_le hm) p₁ tm ⟨hp₁.1, (lt_of_not_ge h2).le⟩
                ⟨mul_nonneg (Nat.cast_nonneg m) (hstep_pos n).le, le_rfl⟩ (lt_of_not_ge h2).le
              have hi2 := hcell_ineq n m le_rfl (lt_of_not_ge h1).le hp₂.2
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (hgn_int_sub n p₁ tm hp₁.1 (lt_of_not_ge h2).le hmT)
                (hgn_int_sub n tm p₂ (mul_nonneg (Nat.cast_nonneg m) (hstep_pos n).le)
                  (lt_of_not_ge h1).le hp₂T)]
              linarith
      exact hgrid (n + 1) le_rfl a b ⟨ha, (hab.trans hb).trans_eq (hEqT n).symm⟩
        ⟨ha.trans hab, hb.trans_eq (hEqT n).symm⟩ hab
    have hlhs : Tendsto (fun k ↦ (‖un (φ k) b - z‖ ^ 2 - ‖un (φ k) a - z‖ ^ 2) / 2)
        atTop (𝓝 ((‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2)) :=
      (((((hu_lim b ⟨ha.trans hab, hb⟩).sub tendsto_const_nhds).norm).pow 2).sub
        ((((hu_lim a ⟨ha, hab.trans hb⟩).sub tendsto_const_nhds).norm).pow 2)).div_const 2
    have hfc_u : ContinuousOn (fun r ↦ ⟪-F (u r) - 0, u r - z⟫_ℝ) (Icc 0 T) :=
      (((hcont.comp hu_lip.continuousOn hu_mem).neg).sub continuousOn_const).inner
        (hu_lip.continuousOn.sub continuousOn_const)
    have hint_u : IntervalIntegrable (fun r ↦ ⟪-F (u r) - 0, u r - z⟫_ℝ) volume a b :=
      (hfc_u.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    have hrhs : Tendsto (fun k ↦ ∫ r in a..b, ⟪gn (φ k) r, un (φ k) r - z⟫_ℝ)
        atTop (𝓝 (∫ r in a..b, ⟪-F (u r) - 0, u r - z⟫_ℝ)) := by
      set Mu : ℝ := M * T + ‖p - z‖
      have hMu_nn : 0 ≤ Mu := by positivity
      rw [Metric.tendsto_nhds]; intro ε hε
      set δ : ℝ := ε / (2 * (b - a + 1) * (M + Mu + 1))
      have hδ_pos : 0 < δ := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hgn_unif δ hδ_pos,
        Metric.tendstoUniformlyOn_iff.mp hu_unif δ hδ_pos] with k hg_k hu_k
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hgn_int_sub (φ k) a b ha hab hb) hint_u,
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_lt ?_
      have hpt : ∀ r ∈ Icc a b,
          ‖⟪gn (φ k) r, un (φ k) r - z⟫_ℝ - ⟪-F (u r) - 0, u r - z⟫_ℝ‖ ≤
            δ * (M + Mu) := fun r hr ↦ by
        have hrI : r ∈ Icc 0 T := ⟨ha.trans hr.1, hr.2.trans hb⟩
        have hdg : ‖gn (φ k) r - (-F (u r))‖ ≤ δ := by
          rw [← dist_eq_norm, dist_comm]; exact (hg_k r hrI).le
        have hdu : ‖un (φ k) r - u r‖ ≤ δ := by
          rw [← dist_eq_norm, dist_comm]; exact (hu_k r hrI).le
        have hFr : ‖F (u r)‖ ≤ M := by
          have := hgrowth (u r) (hu_mem r hrI)
          have hub : ‖u r‖ ≤ ‖p‖ + M * T := by
            have hd := hu_lip.dist_le_mul r hrI 0 (left_mem_Icc.mpr hT)
            rw [hu_0, hMnn, dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg hrI.1] at hd
            have htri := norm_add_le (u r - p) p; rw [sub_add_cancel] at htri
            linarith [mul_le_mul_of_nonneg_left hrI.2 hM_nn]
          have h1 : 1 + ‖u r‖ ≤ (1 + ‖p‖) * Real.exp (K * T) := by
            have := hu_lim r hrI
            have hbd : ∀ j : ℕ,
                1 + ‖un (φ j) r‖ ≤ (1 + ‖p‖) * Real.exp (K * T) := fun j ↦ by
              set m := ⌊r / step (φ j)⌋₊
              have hrm_le : (m : ℝ) * step (φ j) ≤ r :=
                (le_div_iff₀ (hstep_pos (φ j))).mp
                  (Nat.floor_le (div_nonneg hrI.1 (hstep_pos (φ j)).le))
              have hrm_gt : r ≤ ((m + 1 : ℕ) : ℝ) * step (φ j) :=
                (div_le_iff₀ (hstep_pos (φ j))).mp
                  (by push_cast; exact (Nat.lt_floor_add_one (r / step (φ j))).le)
              have hm_le : m ≤ φ j + 1 := by
                by_contra h
                have : ((φ j + 1 : ℕ) : ℝ) * step (φ j) ≤ (m : ℝ) * step (φ j) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_not_ge h))
                    (hstep_pos (φ j)).le
                have hgt := hrm_le.trans hrI.2
                have := (hEqT (φ j))
                have hlt : ((φ j + 1 : ℕ) : ℝ) < (m : ℝ) := by
                  exact_mod_cast (lt_of_not_ge h)
                nlinarith [hstep_pos (φ j)]
              have hm1_le : m + 1 ≤ φ j + 1 → True := fun _ ↦ trivial
              have hf1 := hF_node_le (φ j) m hm_le
              rw [hun_cell (φ j) m hrm_le hrm_gt]
              have hstep_l := (hflow0_spec (-F (node (φ j) m).1) (node (φ j) m).2).2.2.dist_le_mul
                (r - (m : ℝ) * step (φ j)) (sub_nonneg.mpr hrm_le) 0 le_rfl
              rw [(hflow0_spec _ (node (φ j) m).2).1, dist_eq_norm, coe_nnnorm, norm_neg,
                Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hrm_le)] at hstep_l
              have htri := norm_add_le
                (flow0 (-F (node (φ j) m).1) (r - (m : ℝ) * step (φ j)) (node (φ j) m).1 -
                  (node (φ j) m).1) (node (φ j) m).1
              rw [sub_add_cancel] at htri
              have hdt : r - (m : ℝ) * step (φ j) ≤ step (φ j) := by
                push_cast at hrm_gt; linarith
              have hg_m := hgrowth (node (φ j) m).1 (node (φ j) m).2
              have hstep_b : 1 + ‖flow0 (-F (node (φ j) m).1)
                    (r - (m : ℝ) * step (φ j)) (node (φ j) m).1‖ ≤
                  (1 + K * (r - (m : ℝ) * step (φ j))) * (1 + ‖(node (φ j) m).1‖) := by
                have : ‖flow0 (-F (node (φ j) m).1)
                    (r - (m : ℝ) * step (φ j)) (node (φ j) m).1 - (node (φ j) m).1‖ ≤
                    K * (1 + ‖(node (φ j) m).1‖) * (r - (m : ℝ) * step (φ j)) :=
                  hstep_l.trans (mul_le_mul_of_nonneg_right hg_m (sub_nonneg.mpr hrm_le))
                nlinarith
              have hexp_step : 1 + K * (r - (m : ℝ) * step (φ j)) ≤
                  Real.exp (K * (r - (m : ℝ) * step (φ j))) := by
                linarith [Real.add_one_le_exp (K * (r - (m : ℝ) * step (φ j)))]
              calc 1 + ‖flow0 (-F (node (φ j) m).1)
                      (r - (m : ℝ) * step (φ j)) (node (φ j) m).1‖
                  ≤ Real.exp (K * (r - (m : ℝ) * step (φ j))) *
                      ((1 + ‖p‖) * Real.exp (K * ((m : ℝ) * step (φ j)))) :=
                    hstep_b.trans (mul_le_mul hexp_step (hnode_gron (φ j) m) (by positivity)
                      (Real.exp_pos _).le)
                _ = (1 + ‖p‖) * Real.exp (K * r) := by
                    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
                _ ≤ (1 + ‖p‖) * Real.exp (K * T) :=
                    mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrI.2 hK)) (by positivity)
            exact le_of_tendsto (tendsto_const_nhds.add (hu_lim r hrI).norm) (.of_forall hbd)
          exact this.trans (mul_le_mul_of_nonneg_left h1 hK)
        have hu_z : ‖un (φ k) r - z‖ ≤ Mu := by
          have hb1 := hmem_ball (φ k) ⟨r, hrI⟩
          rw [mem_closedBall] at hb1; change dist (un (φ k) r) p ≤ M * T at hb1
          rw [dist_eq_norm] at hb1
          have htri := norm_add_le (un (φ k) r - p) (p - z)
          rw [sub_add_sub_cancel] at htri; linarith
        rw [sub_zero, show ⟪gn (φ k) r, un (φ k) r - z⟫_ℝ - ⟪-F (u r), u r - z⟫_ℝ =
            ⟪gn (φ k) r - (-F (u r)), un (φ k) r - z⟫_ℝ +
            ⟪-F (u r), un (φ k) r - u r⟫_ℝ by
          have : un (φ k) r - u r = (un (φ k) r - z) - (u r - z) := by abel
          rw [this, inner_sub_left,
            inner_sub_right (-F (u r)) (un (φ k) r - z) (u r - z)]
          ring, Real.norm_eq_abs]
        have b1 := (abs_real_inner_le_norm (gn (φ k) r - (-F (u r))) (un (φ k) r - z)).trans
          (mul_le_mul hdg hu_z (norm_nonneg _) hδ_pos.le)
        have b2 := (abs_real_inner_le_norm (-F (u r)) (un (φ k) r - u r)).trans
          (mul_le_mul (by rwa [norm_neg]) hdu (norm_nonneg _) hM_nn)
        exact (abs_add_le _ _).trans (by linarith)
      have hmono := intervalIntegral.integral_mono_on hab
        ((hgn_int_sub (φ k) a b ha hab hb).sub hint_u).norm intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      refine hmono.trans_lt ?_
      dsimp only [δ]
      have hden : (0 : ℝ) < 2 * (b - a + 1) * (M + Mu + 1) := by positivity
      calc (b - a) * (ε / (2 * (b - a + 1) * (M + Mu + 1)) * (M + Mu))
          = ε * ((b - a) * (M + Mu)) / (2 * (b - a + 1) * (M + Mu + 1)) := by ring
        _ < ε := by
            rw [div_lt_iff₀ hden]
            nlinarith
    exact le_of_tendsto_of_tendsto hlhs hrhs (.of_forall hsum_ineq)
  -- Extract metric-projection derivative a.e. via Hilbert Rademacher + Minty trick.
  have hder : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt u (metricProjection (posTangentConeAt C (u t)) (-F (u t))) t := by
    have hrad : ∀ᵐ t ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ u t := by
      have hlip_ext : LipschitzWith M.toNNReal (IccExtend hT fun s : Icc 0 T ↦ u s.1) := by
        have hcomp := (LipschitzWith.of_dist_le_mul
          fun s t : Icc 0 T ↦ hu_lip.dist_le_mul s.1 s.2 t.1 t.2).comp (LipschitzWith.projIcc hT)
        exact mul_one M.toNNReal ▸ hcomp
      filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        (hlip_ext.ae_hasDerivAt_hilbert_Icc hT),
        ae_restrict_mem measurableSet_Ioo] with t hd ht
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (IccExtend_of_mem hT (fun s : Icc 0 T ↦ u s.1)
          (Ioo_subset_Icc_self hs)).symm)).differentiableAt
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hrad, ae_restrict_mem measurableSet_Ioo] with t hdt ht
    have hproj := metricProjection_of_forced_minty_integral_ineq (G := fun _ ↦ (0 : H))
      (g := fun r ↦ -F (u r)) hconv hu_mem continuous_const
      (hcont.comp hu_lip.continuousOn hu_mem).neg hu_lip.continuousOn hu_ineq ht hdt.hasDerivAt
    rw [sub_zero] at hproj
    exact hdt.hasDerivAt.congr_deriv hproj.symm
  exact ⟨u, hu_0, hu_mem, hAC, ⟨M.toNNReal, hu_lip⟩, hder⟩

/-- **Global projected dynamical systems for continuous nonmonotone fields with linear growth.**
Concatenates unit-horizon solutions from `exists_continuous_projected_dynamical_solution_on`
to produce a global feasible, natively locally absolutely continuous solution `γ : ℝ → H` of
`γ' = P_{T_C(γ)}(-F(γ))` a.e. on `(0, ∞)`.
Adapted from [dupuis1993] (differs from the source theorem by proving global existence for
continuous linear-growth fields via piecewise-constant projected Euler concatenation). -/
@[main_result, cite dupuis1993 "Projected dynamical systems on convex sets"
  (relation := adapted)]
theorem exists_continuous_projected_dynamical_solution [ProperSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hcont : ContinuousOn F C) {K : ℝ} (hK : 0 ≤ K)
    (hgrowth : ∀ x ∈ C, ‖F x‖ ≤ K * (1 + ‖x‖))
    {p : H} (hp : p ∈ C) :
    ∃ γ : ℝ → H, γ 0 = p ∧ IsProjectedSolution C F γ := by
  have hstep (q : {x : H // x ∈ C}) :=
    exists_continuous_projected_dynamical_solution_on hne hclosed hconv hcont hK hgrowth q.2
      zero_le_one
  let seg (q : {x : H // x ∈ C}) : ℝ → H := (hstep q).choose
  have hseg (q : {x : H // x ∈ C}) := (hstep q).choose_spec
  let node : ℕ → {x : H // x ∈ C} :=
    Nat.rec ⟨p, hp⟩ fun _ q ↦ ⟨seg q 1, (hseg q).2.1 1 (right_mem_Icc.mpr zero_le_one)⟩
  let γ : ℝ → H := fun t ↦
    if t ≤ 0 then p else seg (node ⌊t⌋₊) (t - (⌊t⌋₊ : ℝ))
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_cell (k : ℕ) {t : ℝ} (h1 : (k : ℝ) ≤ t) (h2 : t ≤ ((k + 1 : ℕ) : ℝ)) :
      γ t = seg (node k) (t - (k : ℝ)) := by
    by_cases ht0 : t ≤ 0
    · have hteq : t = 0 := le_antisymm ht0 ((Nat.cast_nonneg k).trans h1)
      have hk0 : k = 0 := by
        by_contra hk
        have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        linarith
      subst hk0; subst hteq
      rw [hγ0]
      have h0 : seg (node 0) 0 = (node 0).1 := (hseg (node 0)).1
      simp only [Nat.cast_zero, sub_zero]
      rw [h0]; rfl
    · have hgt : 0 < t := lt_of_not_ge ht0
      dsimp only [γ]; rw [ite_eq_right ht0]
      by_cases hrt : t = ((k + 1 : ℕ) : ℝ)
      · have h0 : seg (node (k + 1)) 0 = (node (k + 1)).1 := (hseg (node (k + 1))).1
        rw [hrt, Nat.floor_natCast, sub_self, h0]
        have hd : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [hd]
      · have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff hgt.le).mpr
          ⟨h1, by have := h2.lt_of_ne hrt; push_cast at this; linarith⟩
        rw [hfl]
  have hγ_mem (t : ℝ) (ht : 0 ≤ t) : γ t ∈ C := by
    set k := ⌊t⌋₊
    have h1 : (k : ℝ) ≤ t := Nat.floor_le ht
    have h2 : t ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t).le
    rw [hγ_cell k h1 h2]
    exact (hseg (node k)).2.1 (t - (k : ℝ)) ⟨by linarith, by push_cast at h2; linarith⟩
  have hprefix_lip (m : ℕ) : ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 (m : ℝ)) := by
    induction m with
    | zero =>
      exact ⟨0, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        simp [le_antisymm (by simpa using ha.2) ha.1, le_antisymm (by simpa using hb.2) hb.1]⟩
    | succ m ih =>
      obtain ⟨L₁, hL₁⟩ := ih
      obtain ⟨Lm, hLm⟩ := (hseg (node m)).2.2.2.1
      set L₂ : NNReal := L₁ + Lm
      refine ⟨L₂, lipschitzOnWith_glue_Icc_cont (Nat.cast_nonneg m) (by push_cast; linarith)
        (hL₁.weaken (le_add_of_nonneg_right (by positivity))) ?_⟩
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [hγ_cell m ha.1 ha.2, hγ_cell m hb.1 hb.2]
      have hd := (hLm.weaken (le_add_of_nonneg_left (by positivity) : Lm ≤ L₂)).dist_le_mul
        (a - (m : ℝ)) ⟨by linarith [ha.1], by push_cast at ha; linarith [ha.2]⟩
        (b - (m : ℝ)) ⟨by linarith [hb.1], by push_cast at hb; linarith [hb.2]⟩
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hd
  have hγ_AC (T : ℝ) (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval γ 0 T := by
    obtain ⟨m, hm⟩ := exists_nat_ge T
    obtain ⟨L, hL⟩ := hprefix_lip m
    have hLu : LipschitzOnWith L γ (uIcc 0 T) := by
      simpa only [uIcc_of_le hT] using hL.mono (Icc_subset_Icc_right hm)
    exact hLu.absolutelyContinuousOnInterval
  have hcell_der (k : ℕ) :
      ∀ᵐ r ∂volume.restrict (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)),
        HasDerivAt γ (metricProjection (posTangentConeAt C (γ r)) (-F (γ r))) r := by
    have hmap := measurePreserving_add_right volume (-(k : ℝ))
    have hpre : (· + (-(k : ℝ))) ⁻¹' Icc (0 : ℝ) 1 =
        Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      ext r; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
        exact ⟨by push_cast at *; linarith [h.1], by push_cast at *; linarith [h.2]⟩
    have hres := (hmap.restrict_preimage measurableSet_Icc).quasiMeasurePreserving.ae
      (hseg (node k)).2.2.2.2
    rw [hpre] at hres
    have hne1 : ∀ᵐ r : ℝ, r ≠ (k : ℝ) := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ r : ℝ, r ≠ ((k + 1 : ℕ) : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [hres, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne1, ae_restrict_of_ae hne2] with r hr hrm hr1 hr2
    have hroo : r ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      ⟨hrm.1.lt_of_ne' hr1, hrm.2.lt_of_ne hr2⟩
    have hcomp := hr.scomp r ((hasDerivAt_id r).sub_const (k : ℝ))
    simp only [Function.comp_def, one_smul, id_eq] at hcomp
    rw [← sub_eq_add_neg] at hcomp
    change HasDerivAt (fun x ↦ seg (node k) (x - (k : ℝ)))
      (metricProjection (posTangentConeAt C (seg (node k) (r - (k : ℝ))))
        (-F (seg (node k) (r - (k : ℝ))))) r at hcomp
    rw [← hγ_cell k hrm.1 hrm.2] at hcomp
    exact hcomp.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hroo.1 hroo.2] with s hs
      exact hγ_cell k hs.1.le hs.2.le)
  have hγ_der : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt γ (metricProjection (posTangentConeAt C (γ r)) (-F (γ r))) r := by
    let bad : Set ℝ := {r | ¬HasDerivAt γ
      (metricProjection (posTangentConeAt C (γ r)) (-F (γ r))) r}
    have hsub : bad ∩ Ioi (0 : ℝ) ⊆
        ⋃ k : ℕ, bad ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun r ⟨hb, hr⟩ ↦
      mem_iUnion.mpr ⟨⌊r⌋₊, hb, Nat.floor_le hr.le,
        by push_cast; exact (Nat.lt_floor_add_one r).le⟩
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    have hk := ae_iff.mp (hcell_der k)
    rwa [Measure.restrict_apply' measurableSet_Icc] at hk
  exact ⟨γ, hγ0, hγ_mem, hγ_AC, hγ_der⟩

/-- **Fejér / Lyapunov distance descent for pseudomonotone projected dynamical systems.**
Along any projected solution `γ` of a pseudomonotone field `F` on a convex set `C ⊆ H`,
the distance `t ↦ dist (γ t) xstar` to any variational-inequality equilibrium `xstar ∈ C`
is nonincreasing on `[0, ∞)` (arbitrary real Hilbert space).
Adapted from [dupuis1993] (differs from the source theorem by proving Fejér monotonicity
for arbitrary Hilbert-space pseudomonotone projected solutions without finite dimension). -/
@[main_result, cite dupuis1993 "Projected dynamical systems on convex sets"
  (relation := adapted)]
theorem pseudomonotone_projected_dist_antitone [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C) {F : H → H} (hF : IsFieldPseudomonotoneOn C F)
    {xstar : H} (hxstar : xstar ∈ C) (hvi : ∀ z ∈ C, 0 ≤ ⟪F xstar, z - xstar⟫_ℝ)
    {γ : ℝ → H} (hγ : IsProjectedSolution C F γ) :
    AntitoneOn (fun t ↦ dist (γ t) xstar) (Ici 0) := by
  intro a ha b hb hab
  have hsq_ac : AbsolutelyContinuousOnInterval (fun r ↦ ‖γ r - xstar‖ ^ 2) a b :=
    ((hγ.2.1 b hb).mono (by rw [uIcc_of_le hab, uIcc_of_le hb]; exact Icc_subset_Icc_left ha)
      |>.sub (LipschitzWith.const xstar).lipschitzOnWith.absolutelyContinuousOnInterval)
      |>.comp_of_contDiffAt (φ := fun x : H ↦ ‖x‖ ^ 2)
        fun _ _ ↦ (contDiff_norm_sq ℝ (n := 1) (E := H)).contDiffAt
  have hder_nonpos : ∀ᵐ r ∂volume.restrict (Icc a b),
      deriv (fun s ↦ ‖γ s - xstar‖ ^ 2) r ≤ 0 := by
    have hsub : Ioc a b ⊆ Ioi 0 := fun _ hr ↦ ha.trans_lt hr.1
    have hder := ae_mono (Measure.restrict_mono hsub le_rfl) hγ.2.2
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hder
    filter_upwards [hder, ae_restrict_mem measurableSet_Icc] with r hr hrm
    set d := metricProjection (posTangentConeAt C (γ r)) (-F (γ r))
    have hsq_d : HasDerivAt (fun s ↦ ‖γ s - xstar‖ ^ 2) (2 * ⟪γ r - xstar, d⟫_ℝ) r :=
      (hr.sub_const xstar).norm_sq
    rw [hsq_d.deriv]
    have hconv_T : Convex ℝ (posTangentConeAt C (γ r)) := by
      rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC (hγ.1 r (ha.trans hrm.1))]
      exact convex_distClarkeTangentCone C (γ r)
    have hP := isMetricProjection_metricProjection
      ⟨0, zero_mem_posTangentConeAt_of_mem (hγ.1 r (ha.trans hrm.1))⟩
      (isClosed_posTangentConeAt C (γ r)).isComplete hconv_T (-F (γ r))
    have hpolar : ∀ w ∈ posTangentConeAt C (γ r),
        ⟪-F (γ r) - d, w⟫_ℝ ≤ 0 := fun w hw ↦ by
      have hsum : d + w ∈ posTangentConeAt C (γ r) := by
        have h1 : d ∈ posTangentConeAt C (γ r) := hP.1
        rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC (hγ.1 r (ha.trans hrm.1))]
          at h1 hw ⊢
        exact add_mem_distClarkeTangentCone h1 hw
      have h := hP.2 hsum
      change ⟪-F (γ r) - d, d + w - d⟫_ℝ ≤ 0 at h
      simpa only [add_sub_cancel_left] using h
    have htan : xstar - γ r ∈ posTangentConeAt C (γ r) := by
      rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC (hγ.1 r (ha.trans hrm.1))]
      exact sub_mem_distClarkeTangentCone_of_convex hC (hγ.1 r (ha.trans hrm.1)) hxstar
    have hp1 : ⟪-F (γ r) - d, xstar - γ r⟫_ℝ ≤ 0 := hpolar (xstar - γ r) htan
    have hpm : 0 ≤ ⟪F (γ r), γ r - xstar⟫_ℝ :=
      hF xstar hxstar (γ r) (hγ.1 r (ha.trans hrm.1)) (hvi (γ r) (hγ.1 r (ha.trans hrm.1)))
    have heq : ⟪-F (γ r) - d, xstar - γ r⟫_ℝ =
        ⟪F (γ r), γ r - xstar⟫_ℝ + ⟪γ r - xstar, d⟫_ℝ := by
      rw [show xstar - γ r = -(γ r - xstar) by abel, inner_neg_right, inner_sub_left,
        inner_neg_left, real_inner_comm d (γ r - xstar)]
      ring
    linarith
  have hint := intervalIntegral.integral_mono_ae_restrict hab
    hsq_ac.intervalIntegrable_deriv intervalIntegrable_const hder_nonpos
  rw [hsq_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
  have hsq_le : ‖γ b - xstar‖ ^ 2 ≤ ‖γ a - xstar‖ ^ 2 := by linarith
  change dist (γ b) xstar ≤ dist (γ a) xstar
  rw [dist_eq_norm, dist_eq_norm]
  have := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

end OptimizationDynamics
