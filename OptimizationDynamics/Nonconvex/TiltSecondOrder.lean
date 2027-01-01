/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Nonconvex.ProxRegularityAndTilt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance

/-!
# Mordukhovich Second-Order Subdifferential Calculus and `C²` Tilt Stability

Formalizes exact calculus rules for the Fréchet and limiting Mordukhovich second-order
subdifferentials and the Poliquin–Rockafellar exact characterization of tilt stability for `C²`
functions on real Hilbert spaces:

- **Exact coderivative of `C¹` maps**: `frechetCoderivative_singleton_eq_of_hasFDerivAt` and
  `limitingCoderivative_singleton_eq_of_c1`.
- **Exact `C²` second-order subdifferential**: `subdiffMap_eq_singleton_of_hasFDerivAt`,
  `frechetSecondOrderSubdiff_eq_of_c2`, and `secondOrderSubdiff_eq_of_c2`, showing
  `z* ∈ ∂²f(x₀, ∇f(x₀))(y*) ↔ z* = y* ∘ D²f(x₀)` ([mordukhovich2006]).
- **Exact `C²` perturbation sum rules**: `mem_frechetSecondOrderSubdiff_add_c2_iff` and
  `mem_secondOrderSubdiff_add_c2_iff`, proving
  `∂²(f + φ)(x₀, v₀ + ∇φ(x₀))(y*) = ∂²f(x₀, v₀)(y*) + y* ∘ D²φ(x₀)` ([mordukhovich2006]).
- **Poliquin–Rockafellar `C²` tilt stability equivalence**:
  - `tiltStable_implies_hessian_lower_bound`: sharp lower bound `κ⁻¹ ‖d‖² ≤ ⟪D²f(x₀) d, d⟫` on
    any real Hilbert space `H`.
  - `tiltStable_c2_iff_exists_hessian_coercive`: exact Hilbert-space equivalence between tilt
    stability and uniform positive definiteness of `D²f(x₀)`.
  - `tiltStable_c2_iff_pos_def_of_finite_dim`: exact finite-dimensional equivalence with strict
    positive definiteness `∀ d ≠ 0, 0 < ⟪D²f(x₀) d, d⟫`.
  - `tiltStable_c2_iff_secondOrderSubdiff_coercive`: exact Mordukhovich second-order
    subdifferential criterion (`∀ u z*, z* ∈ ∂²f(x₀, 0)(u) → c ‖u‖² ≤ z* u`).
  - `tiltStable_implies_local_solution_lipschitz`: single-valued `κ`-Lipschitz inverse stability
    of the perturbed variational inclusion `v ∈ ∂f(x)`.
-/

@[expose] public section

open Filter Metric Set Topology
open OptimizationDynamics.VariationalAnalysis OptimizationDynamics.ConvexAnalysis
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section C1Coderivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact Fréchet coderivative of a Fréchet differentiable single-valued map** `g : H → H`:
`D̂*g(x₀)(y*) = {y* ∘ Dg(x₀)}`.
Adapted from [mordukhovich2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite mordukhovich2006 "Theorem 1.38, coderivative of strictly differentiable maps"
  (relation := adapted)]
theorem frechetCoderivative_singleton_eq_of_hasFDerivAt
    {g : H → H} {L : H →L[ℝ] H} {x₀ : H} (hg : HasFDerivAt g L x₀)
    (yStar : StrongDual ℝ H) :
    frechetCoderivative (fun x ↦ {g x}) x₀ (g x₀) yStar = {yStar.comp L} := by
  ext xStar
  simp only [mem_singleton_iff, frechetCoderivative, mem_ofPred_eq, frechetNormalCone_def]
  constructor
  · rintro ⟨_, hnorm⟩
    have hdir : ∀ h : H, (xStar - yStar.comp L) h ≤ 0 := by
      intro h
      by_contra hpos
      push Not at hpos
      set a : ℝ := (xStar - yStar.comp L) h
      have hdenom : 0 < 3 * ‖h‖ + ‖L h‖ + 1 := by positivity
      let ε : ℝ := a / (2 * (3 * ‖h‖ + ‖L h‖ + 1))
      have hε : 0 < ε := by positivity
      let δ : ℝ := min 1 (ε / (‖yStar‖ + 1))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      have hnbd := hnorm ε hε
      have hseq : Tendsto (fun n : ℕ ↦ (x₀ + ((1 : ℝ) / ((n : ℝ) + 1)) • h,
          g (x₀ + ((1 : ℝ) / ((n : ℝ) + 1)) • h))) atTop
          (𝓝[setGraph (fun x ↦ {g x})] (x₀, g x₀)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun _ ↦ rfl)
        have hx : Tendsto (fun n : ℕ ↦ x₀ + ((1 : ℝ) / ((n : ℝ) + 1)) • h) atTop (𝓝 x₀) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const h)
        exact hx.prodMk_nhds (hg.continuousAt.tendsto.comp hx)
      have hrem_ev : ∀ᶠ n : ℕ in atTop,
          ‖g (x₀ + ((1 : ℝ) / ((n : ℝ) + 1)) • h) - g x₀ -
            L (((1 : ℝ) / ((n : ℝ) + 1)) • h)‖ ≤
            δ * ((1 : ℝ) / ((n : ℝ) + 1)) * ‖h‖ := by
        have hlo := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg) hδ
        have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • h) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const h
        filter_upwards [ht.eventually hlo] with n hn
        have hpos_t : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        rw [norm_smul, Real.norm_of_nonneg hpos_t.le] at hn
        linarith
      obtain ⟨n, hnn, hrem⟩ := ((hseq.eventually hnbd).and hrem_ev).exists
      let t : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have h1 : xStar (t • h) - yStar (g (x₀ + t • h) - g x₀) ≤
          ε * ‖(t • h, g (x₀ + t • h) - g x₀)‖ := by
        dsimp only [t]
        simpa [ContinuousLinearMap.coprod_apply, add_sub_cancel_left, sub_eq_add_neg] using hnn
      have hnorm_pair : ‖(t • h, g (x₀ + t • h) - g x₀)‖ ≤
          t * (‖h‖ + ‖L h‖ + δ * ‖h‖) := by
        have hgd : ‖g (x₀ + t • h) - g x₀‖ ≤ t * (‖L h‖ + δ * ‖h‖) := by
          have htri := norm_add_le (g (x₀ + t • h) - g x₀ - L (t • h)) (L (t • h))
          rw [sub_add_cancel, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
          have hrem' : ‖g (x₀ + t • h) - g x₀ - t • L h‖ ≤ δ * t * ‖h‖ := by
            simpa only [map_smul] using hrem
          linarith
        calc ‖(t • h, g (x₀ + t • h) - g x₀)‖
            = max ‖t • h‖ ‖g (x₀ + t • h) - g x₀‖ := Prod.norm_def _
          _ ≤ max (t * ‖h‖) (t * (‖L h‖ + δ * ‖h‖)) := by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              exact max_le_max le_rfl hgd
          _ ≤ t * (‖h‖ + ‖L h‖ + δ * ‖h‖) := by
              refine max_le ?_ ?_ <;> nlinarith [norm_nonneg h, norm_nonneg (L h),
                mul_nonneg hδ.le (norm_nonneg h)]
      have hy_err : yStar (g (x₀ + t • h) - g x₀ - L (t • h)) ≤
          ‖yStar‖ * (δ * t * ‖h‖) := by
        calc yStar (g (x₀ + t • h) - g x₀ - L (t • h))
            ≤ ‖yStar (g (x₀ + t • h) - g x₀ - L (t • h))‖ := le_abs_self _
          _ ≤ ‖yStar‖ * ‖g (x₀ + t • h) - g x₀ - L (t • h)‖ := yStar.le_opNorm _
          _ ≤ ‖yStar‖ * (δ * t * ‖h‖) := mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      have hlhs : t * a = xStar (t • h) - yStar (L (t • h)) := by
        simp [a, sub_apply, map_smul, smul_eq_mul]; ring
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_le2 : δ ≤ ε / (‖yStar‖ + 1) := min_le_right _ _
      have hcomb : t * a ≤ t * (ε * (‖h‖ + ‖L h‖ + δ * ‖h‖) + ‖yStar‖ * δ * ‖h‖) := by
        have hlin : yStar (g (x₀ + t • h) - g x₀ - L (t • h)) =
            yStar (g (x₀ + t • h) - g x₀) - yStar (L (t • h)) := map_sub yStar _ _
        rw [hlin] at hy_err
        have hεp := mul_le_mul_of_nonneg_left hnorm_pair hε.le
        linarith
      have hcancel : a ≤ ε * (‖h‖ + ‖L h‖ + δ * ‖h‖) + ‖yStar‖ * δ * ‖h‖ :=
        le_of_mul_le_mul_left hcomb ht_pos
      have h_err_bd : ‖yStar‖ * δ ≤ ε := by
        calc ‖yStar‖ * δ ≤ ‖yStar‖ * (ε / (‖yStar‖ + 1)) :=
              mul_le_mul_of_nonneg_left hδ_le2 (norm_nonneg _)
          _ ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg yStar]
      have hε_eq : ε * (3 * ‖h‖ + ‖L h‖ + 1) = a / 2 := by
        dsimp only [ε]; field_simp [hdenom.ne']
      have h1d : ε * (‖h‖ + ‖L h‖ + δ * ‖h‖) ≤ ε * (2 * ‖h‖ + ‖L h‖) :=
        mul_le_mul_of_nonneg_left
          (by linarith [mul_le_of_le_one_left (norm_nonneg h) hδ_le1]) hε.le
      have h2d : ‖yStar‖ * δ * ‖h‖ ≤ ε * ‖h‖ :=
        mul_le_mul_of_nonneg_right h_err_bd (norm_nonneg h)
      linarith [hε.le]
    ext h
    have h1 := hdir h
    have h2 := hdir (-h)
    rw [map_neg] at h2
    simp only [sub_apply] at h1 h2
    linarith
  · rintro rfl
    refine ⟨rfl, fun ε hε ↦ ?_⟩
    have hδ : 0 < ε / (‖yStar‖ + 1) := by positivity
    have hlo := (hasFDerivAt_iff_isLittleO.mp hg)
    have hev : ∀ᶠ x in 𝓝 x₀,
        ‖g x - g x₀ - L (x - x₀)‖ ≤ (ε / (‖yStar‖ + 1)) * ‖x - x₀‖ :=
      Asymptotics.isLittleO_iff.mp hlo hδ
    have hev_prod : ∀ᶠ p : H × H in 𝓝[setGraph (fun x ↦ {g x})] (x₀, g x₀),
        p.2 = g p.1 ∧ ‖g p.1 - g x₀ - L (p.1 - x₀)‖ ≤ (ε / (‖yStar‖ + 1)) * ‖p.1 - x₀‖ := by
      refine (eventually_nhdsWithin_of_forall fun p hp ↦ hp).and ?_
      have hfst : Tendsto (Prod.fst : H × H → H) (𝓝[setGraph (fun x ↦ {g x})] (x₀, g x₀))
          (𝓝 x₀) :=
        (continuous_fst.continuousAt (x := (x₀, g x₀))).tendsto.mono_left nhdsWithin_le_nhds
      exact hfst.eventually hev
    refine hev_prod.mono fun p ⟨hp2, hrem⟩ ↦ ?_
    change yStar (L (p.1 - x₀)) + (-yStar) (p.2 - g x₀) ≤ ε * ‖p - (x₀, g x₀)‖
    rw [hp2, neg_apply, ← sub_eq_add_neg, ← map_sub]
    calc yStar (L (p.1 - x₀) - (g p.1 - g x₀))
        = -yStar (g p.1 - g x₀ - L (p.1 - x₀)) := by
            rw [← map_neg]; congr 1; abel
      _ ≤ ‖yStar (g p.1 - g x₀ - L (p.1 - x₀))‖ := neg_le_abs _
      _ ≤ ‖yStar‖ * ‖g p.1 - g x₀ - L (p.1 - x₀)‖ := yStar.le_opNorm _
      _ ≤ ‖yStar‖ * ((ε / (‖yStar‖ + 1)) * ‖p.1 - x₀‖) :=
            mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      _ ≤ ε * ‖p.1 - x₀‖ := by
            have hfrac : ‖yStar‖ * (ε / (‖yStar‖ + 1)) ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg yStar]
            nlinarith [norm_nonneg (p.1 - x₀)]
      _ ≤ ε * ‖p - (x₀, g x₀)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            exact le_max_left _ _

/-- **Exact limiting (Mordukhovich) coderivative of a `C¹` single-valued map** `g : H → H`:
`D*g(x₀)(y*) = {y* ∘ Dg(x₀)}` ([mordukhovich2006]).
Adapted; differs from [mordukhovich2006] in formalization scope. -/
@[main_result, cite mordukhovich2006 "Theorem 1.38, coderivative of strictly differentiable maps"
  (relation := adapted)]
theorem limitingCoderivative_singleton_eq_of_c1
    {g : H → H} {B : H → H →L[ℝ] H} {x₀ : H} {r : ℝ} (hr : 0 < r)
    (hg : ∀ x ∈ ball x₀ r, HasFDerivAt g (B x) x)
    (hB_cont : ContinuousAt B x₀)
    (yStar : StrongDual ℝ H) :
    limitingCoderivative (fun x ↦ {g x}) x₀ (g x₀) yStar = {yStar.comp (B x₀)} := by
  ext xStar
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨p, η, hη, hp_lim, hη_lim⟩
    have hp1_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x₀) :=
      continuous_fst.continuousAt.tendsto.comp hp_lim
    let xS : ℕ → StrongDual ℝ H := fun n ↦
      (η n).comp (ContinuousLinearMap.inl ℝ H H)
    let yS : ℕ → StrongDual ℝ H := fun n ↦
      -((η n).comp (ContinuousLinearMap.inr ℝ H H))
    have hcoprod : ∀ n, (xS n).coprod (-(yS n)) = η n := fun n ↦ by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp [xS, yS]
    have hxS_lim : Tendsto xS atTop (𝓝 xStar) := by
      have hc : Continuous (fun ℓ : (H × H) →L[ℝ] ℝ ↦
          ℓ.comp (ContinuousLinearMap.inl ℝ H H)) := by fun_prop
      have h0 := hc.continuousAt.tendsto.comp hη_lim
      have heq : (xStar.coprod (-yStar)).comp (ContinuousLinearMap.inl ℝ H H) = xStar := by
        ext u; simp
      rwa [heq] at h0
    have hyS_lim : Tendsto yS atTop (𝓝 yStar) := by
      have hc : Continuous (fun ℓ : (H × H) →L[ℝ] ℝ ↦
          -(ℓ.comp (ContinuousLinearMap.inr ℝ H H))) := by fun_prop
      have h0 := hc.continuousAt.tendsto.comp hη_lim
      have heq : -((xStar.coprod (-yStar)).comp (ContinuousLinearMap.inr ℝ H H)) = yStar := by
        ext v; simp
      rwa [heq] at h0
    have hev_eq : ∀ᶠ n in atTop, xS n = (yS n).comp (B (p n).1) := by
      filter_upwards [hp1_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))] with n hn
      have hp2 : (p n).2 = g (p n).1 := (hη n).1
      have hpeq : p n = ((p n).1, g (p n).1) := Prod.ext rfl hp2
      have hmem : xS n ∈ frechetCoderivative (fun x ↦ {g x}) (p n).1 (g (p n).1) (yS n) := by
        change (xS n).coprod (-(yS n)) ∈
          frechetNormalCone (setGraph (fun x ↦ {g x})) ((p n).1, g (p n).1)
        rw [hcoprod n, ← hpeq]
        exact hη n
      rw [frechetCoderivative_singleton_eq_of_hasFDerivAt (hg _ hn)] at hmem
      exact hmem
    have hrhs_lim : Tendsto (fun n ↦ (yS n).comp (B (p n).1)) atTop
        (𝓝 (yStar.comp (B x₀))) := by
      have hB_lim : Tendsto (fun n ↦ B (p n).1) atTop (𝓝 (B x₀)) :=
        hB_cont.tendsto.comp hp1_lim
      exact (ContinuousLinearMap.compL ℝ H H ℝ).continuous₂.continuousAt.tendsto.comp
        (hyS_lim.prodMk_nhds hB_lim)
    exact tendsto_nhds_unique hxS_lim (hrhs_lim.congr' (hev_eq.mono fun _ h ↦ h.symm))
  · rintro rfl
    have hmem : yStar.comp (B x₀) ∈
        frechetCoderivative (fun x ↦ {g x}) x₀ (g x₀) yStar := by
      rw [frechetCoderivative_singleton_eq_of_hasFDerivAt (hg x₀ (mem_ball_self hr)) yStar]
      exact mem_singleton _
    exact frechetNormalCone_subset_limitingNormalCone _ _ hmem

end C1Coderivative

section SecondOrderCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a `C¹` real function `f` on `ball x₀ r`, its limiting subdifferential map satisfies
`subdiffMap (fun y ↦ (f y : EReal)) x = {g x}` for every `x ∈ ball x₀ r`. -/
theorem subdiffMap_eq_singleton_of_c1
    {f : H → ℝ} {g : H → H} {x₀ : H} {r : ℝ}
    (hf : ∀ x ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_cont : ContinuousOn g (ball x₀ r))
    {x : H} (hx : x ∈ ball x₀ r) :
    subdiffMap (fun y ↦ (f y : EReal)) x = {g x} := by
  ext v
  simp only [subdiffMap, mem_ofPred_eq, mem_singleton_iff]
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ (hf y hy).differentiableAt
  have hcont : ContinuousAt (fderiv ℝ f) x := by
    have heq : fderiv ℝ f =ᶠ[𝓝 x] fun y ↦ innerSL ℝ (g y) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ (hf y hy).fderiv
    exact ((innerSL ℝ).continuous.continuousAt.comp
      ((hg_cont x hx).continuousAt (isOpen_ball.mem_nhds hx))).congr heq.symm
  have hiff := mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
    (φ := fun _ : H ↦ (0 : EReal)) (g := f) (g' := innerSL ℝ (g x))
    (x := x) (ξ := innerSL ℝ v) (hf x hx) hdiff hcont
  have h0_eq : (fun y : H ↦ (0 : EReal) + (f y : EReal)) = fun y ↦ (f y : EReal) := by
    ext y; simp
  rw [h0_eq] at hiff
  rw [hiff]
  have hzero : ∀ ξ : StrongDual ℝ H, ξ ∈ limitingSubdiff (fun _ : H ↦ (0 : EReal)) x ↔ ξ = 0 := by
    intro ξ
    have heq_fr : limitingSubdiff (fun _ : H ↦ (0 : EReal)) x =
        frechetSubdiff (fun _ : H ↦ (0 : EReal)) x :=
      limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph
        (by
          intro p hp q hq a b ha hb hab
          change (0 : EReal) ≤ p.2 at hp
          change (0 : EReal) ≤ q.2 at hq
          change (0 : EReal) ≤ (a • p + b • q).2
          have hp2 : 0 ≤ p.2 := by simpa using hp
          have hq2 : 0 ≤ q.2 := by simpa using hq
          exact EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ha hp2) (mul_nonneg hb hq2)))
    rw [heq_fr]
    constructor
    · intro hmem
      have hsub : ∀ y : H, ξ (y - x) ≤ 0 := by
        intro y
        by_contra hpos
        push Not at hpos
        let ε : ℝ := ξ (y - x) / (2 * (‖y - x‖ + 1))
        have hε : 0 < ε := div_pos hpos (by positivity)
        have hev := hmem.2.2 ε hε
        have hdir : Tendsto (fun n : ℕ ↦ x + ((1 : ℝ) / ((n : ℝ) + 1)) • (y - x)) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (y - x))
        obtain ⟨n, hn⟩ := (hdir.eventually hev).exists
        let t : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
        have ht_pos : 0 < t := by dsimp only [t]; positivity
        simp only [EReal.toReal_zero, zero_add] at hn
        rw [show (x + t • (y - x)) - x = t • (y - x) by abel, map_smul, norm_smul,
          Real.norm_of_nonneg ht_pos.le, smul_eq_mul] at hn
        have hn' : t * ξ (y - x) - ε * (t * ‖y - x‖) ≤ 0 := by
          exact EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_sub, EReal.coe_mul] using hn)
        have h1 : t * ξ (y - x) ≤ t * (ε * ‖y - x‖) := by linarith
        have h2 : ξ (y - x) ≤ ε * ‖y - x‖ := le_of_mul_le_mul_left h1 ht_pos
        have h3 : ε * ‖y - x‖ < ξ (y - x) / 2 := by
          dsimp only [ε]; rw [div_mul_eq_mul_div]
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith [norm_nonneg (y - x)]
        linarith
      ext w
      have h1 := hsub (x + w)
      have h2 := hsub (x - w)
      rw [add_sub_cancel_left] at h1
      rw [show x - w - x = -w by abel, map_neg] at h2
      rw [zero_apply]; linarith
    · rintro rfl
      refine mem_frechetSubdiff_of_subgradient (EReal.coe_ne_bot _) (EReal.coe_ne_top _) fun _ ↦ ?_
      simp
  rw [hzero]
  constructor
  · intro h
    have hin : ⟪v - g x, v - g x⟫_ℝ = 0 := by
      have := congrArg (fun ℓ : StrongDual ℝ H ↦ ℓ (v - g x)) h
      simpa only [sub_apply, innerSL_apply_apply, zero_apply, ← inner_sub_left] using this
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hin)
  · rintro rfl; simp

/-- **Exact Fréchet second-order subdifferential of a `C²` function**:
`∂̂²f(x₀, ∇f(x₀))(y*) = {y* ∘ D²f(x₀)}` ([mordukhovich2006]).
Adapted; differs from [mordukhovich2006] in formalization scope. -/
@[main_result, cite mordukhovich2006 "Section 1.3.5, second-order subdifferential of C² functions"
  (relation := adapted)]
theorem frechetSecondOrderSubdiff_eq_of_c2
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {x₀ : H} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x ∈ ball x₀ r, HasFDerivAt g (B x) x)
    (yStar : StrongDual ℝ H) :
    frechetSecondOrderSubdiff (fun y ↦ (f y : EReal)) x₀ (g x₀) yStar =
      {yStar.comp (B x₀)} := by
  have hg_cont : ContinuousOn g (ball x₀ r) := fun x hx ↦
    (hg x hx).continuousAt.continuousWithinAt
  have heq_gph : ∀ p : H × H, p.1 ∈ ball x₀ r →
      (p ∈ setGraph (subdiffMap (fun y ↦ (f y : EReal))) ↔ p ∈ setGraph (fun x ↦ {g x})) := by
    intro p hp
    change p.2 ∈ subdiffMap (fun y ↦ (f y : EReal)) p.1 ↔ p.2 = g p.1
    rw [subdiffMap_eq_singleton_of_c1 hf hg_cont hp, mem_singleton_iff]
  have hnc : frechetNormalCone (setGraph (subdiffMap (fun y ↦ (f y : EReal)))) (x₀, g x₀) =
      frechetNormalCone (setGraph (fun x ↦ {g x})) (x₀, g x₀) := by
    ext ξ
    simp only [frechetNormalCone_def, mem_ofPred_eq]
    rw [heq_gph (x₀, g x₀) (mem_ball_self hr)]
    refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
    have hnbd : {p : H × H | p.1 ∈ ball x₀ r} ∈ 𝓝 (x₀, g x₀) :=
      (isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hr)
    constructor <;> intro h
    · rw [eventually_nhdsWithin_iff] at h ⊢
      filter_upwards [h, hnbd] with p hp hpr hm
      exact hp ((heq_gph p hpr).mpr hm)
    · rw [eventually_nhdsWithin_iff] at h ⊢
      filter_upwards [h, hnbd] with p hp hpr hm
      exact hp ((heq_gph p hpr).mp hm)
  change {xStar : StrongDual ℝ H | xStar.coprod (-yStar) ∈
      frechetNormalCone (setGraph (subdiffMap (fun y ↦ (f y : EReal)))) (x₀, g x₀)} = _
  rw [hnc]
  exact frechetCoderivative_singleton_eq_of_hasFDerivAt (hg x₀ (mem_ball_self hr)) yStar

/-- **Exact limiting (Mordukhovich) second-order subdifferential of a `C²` function**:
`∂²f(x₀, ∇f(x₀))(y*) = {y* ∘ D²f(x₀)}` ([mordukhovich2006]).
Adapted; differs from [mordukhovich2006] in formalization scope. -/
@[main_result, cite mordukhovich2006 "Section 1.3.5, second-order subdifferential of C² functions"
  (relation := adapted)]
theorem secondOrderSubdiff_eq_of_c2
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {x₀ : H} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x ∈ ball x₀ r, HasFDerivAt g (B x) x)
    (hB_cont : ContinuousAt B x₀)
    (yStar : StrongDual ℝ H) :
    secondOrderSubdiff (fun y ↦ (f y : EReal)) x₀ (g x₀) yStar =
      {yStar.comp (B x₀)} := by
  have hg_cont : ContinuousOn g (ball x₀ r) := fun x hx ↦
    (hg x hx).continuousAt.continuousWithinAt
  have heq_gph : ∀ p : H × H, p.1 ∈ ball x₀ r →
      (p ∈ setGraph (subdiffMap (fun y ↦ (f y : EReal))) ↔ p ∈ setGraph (fun x ↦ {g x})) := by
    intro p hp
    change p.2 ∈ subdiffMap (fun y ↦ (f y : EReal)) p.1 ↔ p.2 = g p.1
    rw [subdiffMap_eq_singleton_of_c1 hf hg_cont hp, mem_singleton_iff]
  have hnc : limitingNormalCone (setGraph (subdiffMap (fun y ↦ (f y : EReal)))) (x₀, g x₀) =
      limitingNormalCone (setGraph (fun x ↦ {g x})) (x₀, g x₀) := by
    ext ξ
    simp only [limitingNormalCone_def, mem_ofPred_eq]
    constructor <;> rintro ⟨u, η, hη, hu_lim, hη_lim⟩
    · have hu1 : ∀ᶠ n in atTop, (u n).1 ∈ ball x₀ r :=
        (continuous_fst.continuousAt.tendsto.comp hu_lim).eventually
          (isOpen_ball.mem_nhds (mem_ball_self hr))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu1
      refine ⟨fun k ↦ u (k + N), fun k ↦ η (k + N), fun k ↦ ?_,
        hu_lim.comp (tendsto_add_atTop_nat N), hη_lim.comp (tendsto_add_atTop_nat N)⟩
      have hpr := hN (k + N) (Nat.le_add_left N k)
      have hnbd : {p : H × H | p.1 ∈ ball x₀ r} ∈ 𝓝 (u (k + N)) :=
        (isOpen_ball.preimage continuous_fst).mem_nhds hpr
      have hk := hη (k + N)
      rw [frechetNormalCone_def] at hk ⊢
      refine ⟨(heq_gph _ hpr).mp hk.1, fun ε hε ↦ ?_⟩
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.mp (hk.2 ε hε), hnbd] with p hp hpp hm
      exact hp ((heq_gph p hpp).mpr hm)
    · have hu1 : ∀ᶠ n in atTop, (u n).1 ∈ ball x₀ r :=
        (continuous_fst.continuousAt.tendsto.comp hu_lim).eventually
          (isOpen_ball.mem_nhds (mem_ball_self hr))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu1
      refine ⟨fun k ↦ u (k + N), fun k ↦ η (k + N), fun k ↦ ?_,
        hu_lim.comp (tendsto_add_atTop_nat N), hη_lim.comp (tendsto_add_atTop_nat N)⟩
      have hpr := hN (k + N) (Nat.le_add_left N k)
      have hnbd : {p : H × H | p.1 ∈ ball x₀ r} ∈ 𝓝 (u (k + N)) :=
        (isOpen_ball.preimage continuous_fst).mem_nhds hpr
      have hk := hη (k + N)
      rw [frechetNormalCone_def] at hk ⊢
      refine ⟨(heq_gph _ hpr).mpr hk.1, fun ε hε ↦ ?_⟩
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.mp (hk.2 ε hε), hnbd] with p hp hpp hm
      exact hp ((heq_gph p hpp).mp hm)
  change {xStar : StrongDual ℝ H | xStar.coprod (-yStar) ∈
      limitingNormalCone (setGraph (subdiffMap (fun y ↦ (f y : EReal)))) (x₀, g x₀)} = _
  rw [hnc]
  exact limitingCoderivative_singleton_eq_of_c1 hr hg hB_cont yStar

end SecondOrderCalculus

section TiltStabilityC2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Sharp `C²` necessary condition for tilt stability** (Poliquin–Rockafellar 1998):
if `x₀` is a tilt-stable local minimum of a `C²` function `f` with modulus `κ > 0`, then
`κ⁻¹ * ‖d‖ ^ 2 ≤ ⟪D²f(x₀) d, d⟫_ℝ` for every `d ∈ H`. -/
@[main_result, folklore]
theorem tiltStable_implies_hessian_lower_bound
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x₀ : H} {r κ : ℝ} (hr : 0 < r) (hgrad : g x₀ = 0)
    (hf : ∀ y ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y ∈ ball x₀ r, HasFDerivAt g (B y) y)
    (hB_cont : ContinuousAt B x₀)
    (hts : IsTiltStableLocalMinAt (fun x ↦ (f x : EReal)) x₀ κ) :
    ∀ d : H, κ⁻¹ * ‖d‖ ^ 2 ≤ ⟪B x₀ d, d⟫_ℝ := by
  have hqg := tiltStable_implies_uniformQuadraticGrowth hts
  obtain ⟨hc, _, _, δv, hδv, δx, hδx, hspec⟩ := hqg
  obtain ⟨x_0, _, hx0_eq, _, _, hmin⟩ := hspec 0 (mem_ball_self hδv)
  have hx0 : x_0 = x₀ := hx0_eq rfl
  rw [hx0] at hmin
  intro d
  by_cases hd : d = 0
  · simp [hd]
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (κ⁻¹ * ‖d‖ ^ 2 - ⟪B x₀ d, d⟫_ℝ) / (2 * ‖d‖ ^ 2)
  have hε : 0 < ε := by
    have : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    exact div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hB_cont ε hε
  let ρ : ℝ := min (min r δx) δ₁
  have hρ_pos : 0 < ρ := lt_min (lt_min hr hδx) hδ₁_pos
  let t : ℝ := ρ / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos hρ_pos (by positivity [norm_pos_iff.mpr hd])
  have hseg : ∀ s ∈ Icc (0 : ℝ) t, x₀ + s • d ∈ ball x₀ ρ := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖d‖ ≤ t * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ρ / 2 := by dsimp only [t]; field_simp [norm_ne_zero_iff.mpr hd]
      _ < ρ := half_lt_self hρ_pos
  have hlo : f x₀ + (κ⁻¹ / 2) * ‖t • d‖ ^ 2 ≤ f (x₀ + t • d) := by
    have h0 := hmin (x₀ + t • d) (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
      (hseg t ⟨ht_pos.le, le_rfl⟩))
    simp only [inner_zero_left, EReal.coe_zero, sub_zero, add_sub_cancel_left,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
    exact h0
  have hcurv : ∀ s ∈ Icc (0 : ℝ) t, ⟪B (x₀ + s • d) d, d⟫_ℝ ≤ ⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2 := by
    intro s hs
    have hdist : dist (x₀ + s • d) x₀ < δ₁ :=
      (mem_ball.mp (hseg s hs)).trans_le (min_le_right _ _)
    have hBn : ‖B (x₀ + s • d) - B x₀‖ ≤ ε :=
      (show dist (B (x₀ + s • d)) (B x₀) < ε from hδ₁ hdist).le.trans_eq' (dist_eq_norm _ _)
    have hdiff : ⟪(B (x₀ + s • d) - B x₀) d, d⟫_ℝ ≤ ε * ‖d‖ ^ 2 := by
      calc ⟪(B (x₀ + s • d) - B x₀) d, d⟫_ℝ
          ≤ ‖(B (x₀ + s • d) - B x₀) d‖ * ‖d‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (‖B (x₀ + s • d) - B x₀‖ * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right ((B (x₀ + s • d) - B x₀).le_opNorm d) (norm_nonneg d)
        _ ≤ (ε * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBn (norm_nonneg d))
              (norm_nonneg d)
        _ = ε * ‖d‖ ^ 2 := by ring
    rw [_root_.sub_apply, inner_sub_left] at hdiff
    linarith
  have hup : f (x₀ + t • d) ≤ f x₀ + ((⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2) / 2) * t ^ 2 := by
    let φ : ℝ → ℝ := fun s ↦
      f (x₀ + s • d) - f x₀ - ((⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2) / 2) * s ^ 2
    let φ' : ℝ → ℝ := fun s ↦
      ⟪g (x₀ + s • d), d⟫_ℝ - (⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2) * s
    have hline : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ x₀ + u • d) d s := fun s ↦ by
      have hd1 := (ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt.hasDerivAt (x := s)
      have hfn : ⇑(ContinuousLinearMap.toSpanSingleton ℝ d) = fun u : ℝ ↦ u • d :=
        funext fun u ↦ ContinuousLinearMap.toSpanSingleton_apply ℝ d u
      rw [hfn] at hd1; dsimp only at hd1; rw [one_smul] at hd1
      exact hd1.const_add x₀
    have hφ_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt φ (φ' s) s := fun s hs ↦ by
      have hf_s := (hf _ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
        (hseg s hs))).comp_hasDerivAt s (hline s)
      have hsq : HasDerivAt (fun u : ℝ ↦ ((⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2) / 2) * u ^ 2)
          ((⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2) * s) s := by
        refine ((hasDerivAt_pow 2 s).const_mul _).congr_deriv ?_; ring
      exact ((hf_s.sub (hasDerivAt_const s (f x₀))).sub hsq).congr_deriv (by
        simp [φ', innerSL_apply_apply])
    have hφ'_d : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt φ' (⟪B (x₀ + s • d) d, d⟫_ℝ - (⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2)) s := fun s hs ↦ by
      have hg_s := (hg _ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
        (hseg s hs))).comp_hasDerivAt s (hline s)
      have hin_s : HasDerivAt (fun u : ℝ ↦ ⟪g (x₀ + u • d), d⟫_ℝ) ⟪B (x₀ + s • d) d, d⟫_ℝ s := by
        have h0 := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt s hg_s
        refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          simp [real_inner_comm])).congr_deriv ?_
        simp [innerSL_apply_apply, real_inner_comm]
      have hlin : HasDerivAt (fun u : ℝ ↦ (⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2) * u)
          (⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2)
      exact hin_s.sub hlin
    have hφ'_anti : AntitoneOn φ' (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (hφ'_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hφ'_d s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs ↦ by linarith [hcurv s (interior_subset hs)])
    have hφ_anti : AntitoneOn φ (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (hφ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hφ_d s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs ↦ by
          have hs' := interior_subset hs
          have h0 := hφ'_anti ⟨le_rfl, ht_pos.le⟩ hs' hs'.1
          have hφ0 : φ' 0 = 0 := by simp [φ', hgrad]
          linarith)
    have hle := hφ_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    dsimp only [φ] at hle
    simp only [zero_smul, add_zero, sub_self, zero_pow two_ne_zero, mul_zero] at hle
    linarith
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hlo
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hcmp : κ⁻¹ * ‖d‖ ^ 2 ≤ ⟪B x₀ d, d⟫_ℝ + ε * ‖d‖ ^ 2 := by nlinarith
  have hε_eq : ε * ‖d‖ ^ 2 = (κ⁻¹ * ‖d‖ ^ 2 - ⟪B x₀ d, d⟫_ℝ) / 2 := by
    have : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
    dsimp only [ε]; field_simp [this]
  linarith

/-- **Poliquin–Rockafellar exact `C²` characterization of tilt stability** on complete real
Hilbert spaces: `x₀` is tilt-stable for some modulus `κ > 0` if and only if the Hessian `D²f(x₀)`
is uniformly positive definite (`∃ c > 0, ∀ d, c ‖d‖² ≤ ⟪D²f(x₀) d, d⟫`). -/
@[main_result, folklore]
theorem tiltStable_c2_iff_exists_hessian_coercive [CompleteSpace H]
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x₀ : H} {r : ℝ} (hr : 0 < r) (hgrad : g x₀ = 0)
    (hf : ∀ y ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y ∈ ball x₀ r, HasFDerivAt g (B y) y)
    (hB_cont : ContinuousAt B x₀) :
    (∃ κ > 0, IsTiltStableLocalMinAt (fun x ↦ (f x : EReal)) x₀ κ) ↔
      ∃ c > 0, ∀ d : H, c * ‖d‖ ^ 2 ≤ ⟪B x₀ d, d⟫_ℝ := by
  constructor
  · rintro ⟨κ, hκ, hts⟩
    exact ⟨κ⁻¹, inv_pos.mpr hκ,
      tiltStable_implies_hessian_lower_bound hr hgrad hf hg hB_cont hts⟩
  · rintro ⟨c, hc, hpos⟩
    exact ⟨2 / c, by positivity,
      tiltStable_of_stronglyConvex_c2 hr hc hgrad hf hg hB_cont hpos⟩

/-- **Finite-dimensional Poliquin–Rockafellar `C²` tilt stability theorem**:
in any finite-dimensional real inner-product space `H`, a stationary point `x₀` of a `C²` function
`f` is tilt-stable if and only if its Hessian `D²f(x₀)` is strictly positive definite
(`∀ d ≠ 0, 0 < ⟪D²f(x₀) d, d⟫`). -/
@[main_result, folklore]
theorem tiltStable_c2_iff_pos_def_of_finite_dim [FiniteDimensional ℝ H]
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x₀ : H} {r : ℝ} (hr : 0 < r) (hgrad : g x₀ = 0)
    (hf : ∀ y ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y ∈ ball x₀ r, HasFDerivAt g (B y) y)
    (hB_cont : ContinuousAt B x₀) :
    (∃ κ > 0, IsTiltStableLocalMinAt (fun x ↦ (f x : EReal)) x₀ κ) ↔
      ∀ d : H, d ≠ 0 → 0 < ⟪B x₀ d, d⟫_ℝ := by
  rw [tiltStable_c2_iff_exists_hessian_coercive hr hgrad hf hg hB_cont]
  constructor
  · rintro ⟨c, hc, hpos⟩ d hd
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hd))).trans_le (hpos d)
  · intro hpd
    by_cases hnt : Nontrivial H
    · obtain ⟨v, hv⟩ := exists_ne (0 : H)
      have hS_ne : (sphere (0 : H) 1).Nonempty :=
        ⟨(‖v‖⁻¹) • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      have hS_comp : IsCompact (sphere (0 : H) 1) := isCompact_sphere 0 1
      have hq_cont : Continuous (fun d : H ↦ ⟪B x₀ d, d⟫_ℝ) :=
        ((B x₀).continuous).inner continuous_id
      obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
      have hd₀_n : ‖d₀‖ = 1 := mem_sphere_zero_iff_norm.mp hd₀_mem
      have hd₀_ne : d₀ ≠ 0 := fun h ↦ by simp [h] at hd₀_n
      refine ⟨⟪B x₀ d₀, d₀⟫_ℝ, hpd d₀ hd₀_ne, fun d ↦ ?_⟩
      by_cases hd : d = 0
      · simp [hd]
      · have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd
        have hu_mem : ‖d‖⁻¹ • d ∈ sphere (0 : H) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hnd.ne']
        have hle : ⟪B x₀ d₀, d₀⟫_ℝ ≤ ⟪B x₀ (‖d‖⁻¹ • d), ‖d‖⁻¹ • d⟫_ℝ := hd₀_min hu_mem
        rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖d‖)
        have hc : (‖d‖⁻¹ * (‖d‖⁻¹ * ⟪B x₀ d, d⟫_ℝ)) * ‖d‖ ^ 2 = ⟪B x₀ d, d⟫_ℝ := by
          field_simp [hnd.ne']
        linarith
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨1, one_pos, fun d ↦ ?_⟩
      have : d = 0 := Subsingleton.elim d 0
      simp [this]

/-- **Mordukhovich second-order subdifferential criterion for `C²` tilt stability**
(Poliquin–Rockafellar 1998): `x₀` is tilt-stable for some `κ > 0` iff
`∃ c > 0, ∀ u z*, z* ∈ ∂²f(x₀, 0)(u) → c ‖u‖² ≤ z* u`.
Adapted from [mordukhovich2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite mordukhovich2006 "Theorem 1.3, tilt stability via second-order subdifferential"
  (relation := adapted)]
theorem tiltStable_c2_iff_secondOrderSubdiff_coercive [CompleteSpace H]
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x₀ : H} {r : ℝ} (hr : 0 < r) (hgrad : g x₀ = 0)
    (hf : ∀ y ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y ∈ ball x₀ r, HasFDerivAt g (B y) y)
    (hB_cont : ContinuousAt B x₀) :
    (∃ κ > 0, IsTiltStableLocalMinAt (fun x ↦ (f x : EReal)) x₀ κ) ↔
      ∃ c > 0, ∀ (u : H) (zStar : StrongDual ℝ H),
        zStar ∈ secondOrderSubdiff (fun x ↦ (f x : EReal)) x₀ 0 (innerSL ℝ u) →
          c * ‖u‖ ^ 2 ≤ zStar u := by
  rw [tiltStable_c2_iff_exists_hessian_coercive hr hgrad hf hg hB_cont]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  have hsd : ∀ u : H,
      secondOrderSubdiff (fun x ↦ (f x : EReal)) x₀ 0 (innerSL ℝ u) =
        {(innerSL ℝ u).comp (B x₀)} := fun u ↦ by
    simpa [hgrad] using secondOrderSubdiff_eq_of_c2 hr hf hg hB_cont (innerSL ℝ u)
  constructor
  · intro hpos u zStar hz
    rw [hsd u, mem_singleton_iff] at hz
    subst hz
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using hpos u
  · intro h u
    have hmem : (innerSL ℝ u).comp (B x₀) ∈
        secondOrderSubdiff (fun x ↦ (f x : EReal)) x₀ 0 (innerSL ℝ u) := by
      rw [hsd u, mem_singleton_iff]
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using
      h u _ hmem

end TiltStabilityC2

end OptimizationDynamics.Nonconvex
