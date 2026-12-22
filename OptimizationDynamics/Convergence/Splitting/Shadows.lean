/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Convergence.FixedPoint.InexactPicard
import OptimizationDynamics.Dynamics.Splitting.DavisYin
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Weak shadow convergence with summable splitting errors

Davis–Yin's residual forces the two resolvent evaluations to agree in the
limit. Monotonicity then closes the paired graphs under separate weak limits
because their summed dual evaluations converge strongly. Douglas–Rachford is
the zero-forward-field case. An additive summable error in the auxiliary step
covers summably inaccurate evaluations of the three constituent maps.
-/

public section

open Filter Function Set Topology Bornology
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A B : SetValuedOperator H} {JA JB C : H → H} {γ β : ℝ} {x e : ℕ → H}

omit [CompleteSpace H] in
private theorem inner_tendsto_zero_of_norm_tendsto_zero_of_bounded
    {v w : ℕ → H} (hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 0)) (hw : IsBounded (range w)) :
    Tendsto (fun n ↦ ⟪v n, w n⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hw.exists_norm_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hR _ (mem_range_self n)) (norm_nonneg _)))
    (by simpa only [zero_mul] using hv.mul_const R)

private theorem paired_graph_limit
    {p q a b : ℕ → H} {z u v : H} (hA : A.IsMaximallyMonotone)
    (hB : B.IsMaximallyMonotone) (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hγ : 0 < γ) (ha : ∀ n, a n ∈ A (p n)) (hb : ∀ n, b n ∈ B (q n))
    (hq : Tendsto (fun n ↦ toWeakSpace ℝ H (q n)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (a n)) atTop (𝓝 (toWeakSpace ℝ H u)))
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ H (b n)) atTop (𝓝 (toWeakSpace ℝ H v)))
    (hr : Tendsto (fun n ↦ ‖p n - q n‖) atTop (𝓝 0))
    (hs : Tendsto (fun n ↦ ‖a n + b n - (u + v)‖) atTop (𝓝 0)) :
    u ∈ A z ∧ v ∈ B z := by
  have hpq (y w y' w' : H) (hw : w ∈ A y) (hw' : w' ∈ B y') :
      0 ≤ ⟪u - w, z - y⟫_ℝ + ⟪v - w', z - y'⟫_ℝ := by
    let s := fun n ↦ ⟪a n + b n - (u + v), q n⟫_ℝ
    let t := fun n ↦ ⟪p n - q n, a n - w⟫_ℝ
    have hs₀ : Tendsto s atTop (𝓝 0) :=
      inner_tendsto_zero_of_norm_tendsto_zero_of_bounded hs
        (isBounded_range_of_tendsto_toWeakSpace hq)
    have ht₀ : Tendsto t atTop (𝓝 0) := by
      have hh := hu.sub (tendsto_const_nhds (x := toWeakSpace ℝ H w))
      change Tendsto (fun n ↦ toWeakSpace ℝ H (a n - w)) atTop (𝓝 (toWeakSpace ℝ H (u - w))) at hh
      exact inner_tendsto_zero_of_norm_tendsto_zero_of_bounded hr
        (isBounded_range_of_tendsto_toWeakSpace hh)
    have hq' := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq (u + v - (w + w'))
    have ha' := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hu y
    have hb' := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hv y'
    have hlim := ((((hs₀.add ht₀).add hq').sub (ha'.sub_const ⟪w, y⟫_ℝ)).sub
      (hb'.sub_const ⟪w', y'⟫_ℝ))
    have heq (n : ℕ) :
        s n + t n + ⟪q n, u + v - (w + w')⟫_ℝ - (⟪a n, y⟫_ℝ - ⟪w, y⟫_ℝ) -
        (⟪b n, y'⟫_ℝ - ⟪w', y'⟫_ℝ) =
          ⟪a n - w, p n - y⟫_ℝ + ⟪b n - w', q n - y'⟫_ℝ := by
      rw [show t n = ⟪a n - w, p n - q n⟫_ℝ from real_inner_comm _ _,
        real_inner_comm (u + v - (w + w')) (q n)]
      simp only [s, inner_sub_left, inner_add_left, inner_sub_right]
      ring
    have hn : 0 ≤ ⟪z, u + v - (w + w')⟫_ℝ - (⟪u, y⟫_ℝ - ⟪w, y⟫_ℝ) -
        (⟪v, y'⟫_ℝ - ⟪w', y'⟫_ℝ) := by
      apply ge_of_tendsto' (by simpa only [zero_add] using hlim)
      intro n
      rw [heq n]
      exact add_nonneg (hA.isMonotone (ha n) hw) (hB.isMonotone (hb n) hw')
    rw [real_inner_comm (u + v - (w + w')) z] at hn
    simp only [inner_sub_left, inner_add_left, inner_sub_right] at hn ⊢
    linarith
  have htest (J : H → H) (d : H) :
      ⟪d - γ⁻¹ • (z + γ • d - J (z + γ • d)), z - J (z + γ • d)⟫_ℝ ≤ 0 := by
    let w := J (z + γ • d)
    change ⟪d - γ⁻¹ • (z + γ • d - w), z - w⟫_ℝ ≤ 0
    rw [show z + γ • d - w = z - w + γ • d by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul,
      show d - (γ⁻¹ • (z - w) + d) = -(γ⁻¹ • (z - w)) by abel,
      inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg _))
  constructor
  · apply hA.mem_of_related
    intro y w hw
    have h := hpq y w _ _ hw (hJB.yosida_mem hγ.ne' (z + γ • v))
    unfold SetValuedOperator.yosida at h
    linarith only [h, htest JB v]
  · apply hB.mem_of_related
    intro y w hw
    have h := hpq _ _ y w (hJA.yosida_mem hγ.ne' (z + γ • u)) hw
    unfold SetValuedOperator.yosida at h
    linarith only [h, htest JA u]

/-- Summably inexact Davis–Yin iterates converge weakly along with both resolvent
shadows, and the forward evaluations converge in norm. This differs from
[davis2017] by allowing summable additive errors in the outer iteration. -/
@[main_result, cite davis2017 "Weak convergence of the two resolvent sequences"
  (relation := adapted),
  convergence (problem := cocoercive) (algorithm := davisYin) (mode := lastIterate)
    (rate := "weak shadow convergence with summable errors and norm convergence of forward values")]
theorem davisYin_inexact_shadows_weak_convergence (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hC : IsCocoerciveOn β (fun y ↦ innerSL ℝ (C y)) univ) (hγ : 0 < γ) (hstep : γ < 2 * β)
    (hzero : ((A.add B).add (SetValuedOperator.ofFunction C)).zeros.Nonempty)
    (hx : ∀ n, x (n + 1) = davisYinStep γ JA JB C (x n) + e n) (he : Summable fun n ↦ ‖e n‖) :
    ∃ z ∈ fixedPoints (davisYinStep γ JA JB C),
      JB z ∈ ((A.add B).add (SetValuedOperator.ofFunction C)).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (JB (x n))) atTop (𝓝 (toWeakSpace ℝ H (JB z))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (JA (reflected JB (x n) - γ • C (JB (x n)))))
        atTop (𝓝 (toWeakSpace ℝ H (JB z))) ∧
      Tendsto (fun n ↦ C (JB (x n))) atTop (𝓝 (C (JB z))) := by
  let T := davisYinStep γ JA JB C
  let q := fun n ↦ JB (x n)
  let p := fun n ↦ JA (reflected JB (x n) - γ • C (q n))
  obtain ⟨w, hw⟩ := hzero
  obtain ⟨w', hw', -⟩ := exists_davisYin_eq_self_of_mem_zeros hA hB hJA hJB hγ hw
  obtain ⟨⟨z, hz, hlim⟩, hr⟩ :=
    (isAveraged_davisYin hA hB hJA hJB hC hγ hstep).inexact_weak_convergence ⟨w', hw'⟩ hx he
  have hz' : T z = z := mem_fixedPoints_iff.mp hz
  have hr' : Tendsto (fun n ↦ ‖p n - q n‖) atTop (𝓝 0) := by
    have heq (n : ℕ) : p n - q n = -(x n - T (x n)) := by dsimp [T, p, q, davisYinStep]; abel
    simpa only [heq, norm_neg] using hr
  have hβ : 0 < β := by linarith
  have hCstrong : Tendsto (fun n ↦ C (q n)) atTop (𝓝 (C (JB z))) := by
    obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto_toWeakSpace hlim).subset_closedBall z
    have hf : 0 ≤ ((1 + γ / β) / (γ * β)) := by positivity
    have hlim₂ : Tendsto (fun n ↦ ‖C (q n) - C (JB z)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ ((1 + γ / β) / (γ * β)) * (‖x n - T (x n)‖ * R))
        (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) ?_
      · have hb := davisYin_forward_sq_le_residual_mul hA hB hJA hJB hC hβ hγ (x n) z
        rw [show davisYinStep γ JA JB C z = z from hz', sub_self, sub_zero] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hR (mem_range_self n))
          (norm_nonneg _)) hf)
      · simpa only [zero_mul, mul_zero] using (hr.mul_const R).const_mul ((1 + γ / β) / (γ * β))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim₂.sqrt
  let b := fun n ↦ γ⁻¹ • (x n - q n)
  let a := fun n ↦ γ⁻¹ • (reflected JB (x n) - γ • C (q n) - p n)
  have ha (n : ℕ) : a n ∈ A (p n) := hJA.yosida_mem hγ.ne' _
  have hb (n : ℕ) : b n ∈ B (q n) := hJB.yosida_mem hγ.ne' _
  have hab (n : ℕ) : a n = -(b n) - C (q n) - γ⁻¹ • (p n - q n) := by
    have hh : reflected JB (x n) - γ • C (q n) - p n =
        -(x n - q n) - γ • C (q n) - (p n - q n) := by dsimp [reflected, q]; module
    change γ⁻¹ • (reflected JB (x n) - γ • C (q n) - p n) = _
    rw [hh]
    simp only [smul_sub, smul_neg, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, b]
  have hr₀ : Tendsto (fun n ↦ p n - q n) atTop (𝓝 (0 : H)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hr')
  have hq : Tendsto (fun n ↦ toWeakSpace ℝ H (q n)) atTop (𝓝 (toWeakSpace ℝ H (JB z))) := by
    apply NormedSpace.IsReflexive.tendsto_toWeakSpace_of_unique
    · have hJ := (hJB.firmlyNonexpansive hB hγ.le).lipschitzWith_one
      rw [show range q = JB '' range x from range_comp JB x]
      exact hJ.isBounded_image (isBounded_range_of_tendsto_toWeakSpace hlim)
    intro φ hφ w hqφ
    let v := γ⁻¹ • (z - w)
    let u := -v - C (JB z)
    have hv : Tendsto (fun n ↦ toWeakSpace ℝ H (b (φ n))) atTop (𝓝 (toWeakSpace ℝ H v)) := by
      have hl := hlim.comp hφ.tendsto_atTop
      exact (hl.sub hqφ).const_smul γ⁻¹
    have hc := (hCstrong.comp hφ.tendsto_atTop).toWeakSpace (𝕜 := ℝ)
    have hd := ((hr₀.comp hφ.tendsto_atTop).const_smul γ⁻¹).toWeakSpace (𝕜 := ℝ)
    have hu : Tendsto (fun n ↦ toWeakSpace ℝ H (a (φ n))) atTop (𝓝 (toWeakSpace ℝ H u)) := by
      have hh := (hv.neg.sub hc).sub hd
      simp only [smul_zero, map_zero, sub_zero, Function.comp_apply] at hh
      exact hh.congr fun n ↦ (congrArg (toWeakSpace ℝ H) (hab (φ n))).symm
    have hsum : Tendsto (fun n ↦ ‖a (φ n) + b (φ n) - (u + v)‖) atTop (𝓝 0) := by
      have hh := ((hCstrong.comp hφ.tendsto_atTop).neg.sub
        ((hr₀.comp hφ.tendsto_atTop).const_smul γ⁻¹)).sub_const (- C (JB z))
      simp only [smul_zero, sub_zero, sub_self] at hh
      simpa only [norm_zero] using hh.norm.congr (fun n ↦ by
        dsimp only [u, Function.comp_apply]
        rw [hab]
        congr 1
        abel)
    have hh := paired_graph_limit
      (hA.isMaximallyMonotone_of_isResolvent hγ hJA)
      (hB.isMaximallyMonotone_of_isResolvent hγ hJB)
      hJA hJB hγ (fun n ↦ ha (φ n)) (fun n ↦ hb (φ n)) hqφ hu hv
      (hr'.comp hφ.tendsto_atTop) hsum
    exact hJB.eq_of_residual_mem hB hγ hh.2
  have hp : Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H (JB z))) := by
    have hh := hr₀.toWeakSpace (𝕜 := ℝ) |>.add hq
    simpa only [map_sub, map_zero, zero_add, sub_add_cancel] using hh
  exact ⟨z, hz, davisYin_shadow_mem_zeros hJA hJB hγ hz', hlim, hq, hp, hCstrong⟩

/-- Both Douglas–Rachford shadows converge weakly to the same zero of the sum
with summably inexact auxiliary steps. This is the shadow conclusion of
[bauschke2017], here stated with summable errors in the outer map. -/
@[main_result, cite bauschke2017 "Douglas–Rachford weak convergence of the shadow sequences"
  (relation := specializes),
  convergence (problem := monotone) (algorithm := douglasRachford) (mode := lastIterate)
    (rate := "weak convergence of both shadows with summable additive errors")]
theorem douglasRachford_inexact_shadows_weak_convergence
    (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB) (hγ : 0 < γ)
    (hzero : (A.add B).zeros.Nonempty)
    (hx : ∀ n, x (n + 1) = douglasRachfordStep JA JB (x n) + e n) (he : Summable fun n ↦ ‖e n‖) :
    ∃ z ∈ fixedPoints (douglasRachfordStep JA JB), JA z ∈ (A.add B).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (JA (x n))) atTop (𝓝 (toWeakSpace ℝ H (JA z))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (JB (reflected JA (x n))))
        atTop (𝓝 (toWeakSpace ℝ H (JA z))) := by
  have hC : IsCocoerciveOn γ (fun _ : H ↦ innerSL ℝ (0 : H)) univ := by
    intro x hx y hy
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_apply, le_rfl]
  have hT : davisYinStep γ JB JA (fun _ ↦ 0) = douglasRachfordStep JA JB := by
    funext y
    simp only [davisYinStep, douglasRachfordStep, smul_zero, sub_zero]
  have hsum : ((B.add A).add (SetValuedOperator.ofFunction (fun _ : H ↦ 0))).zeros.Nonempty := by
    obtain ⟨z, a, ha, b, hb, hab⟩ := hzero
    exact ⟨z, b + a, ⟨b, hb, a, ha, rfl⟩, 0, mem_singleton _, by rwa [add_zero, add_comm]⟩
  obtain ⟨z, hz, _, hlim, hJ1, hJ2, _⟩ :=
    davisYin_inexact_shadows_weak_convergence hB hA hJB hJA hC hγ (by linarith) hsum
      (by rwa [hT]) he
  rw [hT] at hz
  exact ⟨z, hz, douglasRachford_shadow_mem_zeros hJA hJB hγ (mem_fixedPoints_iff.mp hz),
    hlim, hJ1, by simpa only [smul_zero, sub_zero] using hJ2⟩

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias davisYin_inexact_shadow_convergence :=
  Splitting.davisYin_inexact_shadows_weak_convergence

@[deprecated (since := "2026-12-13")]
alias douglasRachford_inexact_shadow_convergence :=
  Splitting.douglasRachford_inexact_shadows_weak_convergence

alias Splitting.davisYin_inexactShadowConvergence :=
  Splitting.davisYin_inexact_shadows_weak_convergence

alias Splitting.douglasRachford_inexactShadowConvergence :=
  Splitting.douglasRachford_inexact_shadows_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.davisYin_shadows_tendsto_weak_of_summable_errors :=
  OptimizationDynamics.Splitting.davisYin_inexact_shadows_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.douglasRachford_shadows_tendsto_weak_of_summable_errors :=
  OptimizationDynamics.Splitting.douglasRachford_inexact_shadows_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.davisYin_inexactShadows_weakConvergence :=
  OptimizationDynamics.Splitting.davisYin_inexact_shadows_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.douglasRachford_inexactShadows_weakConvergence :=
  OptimizationDynamics.Splitting.douglasRachford_inexact_shadows_weak_convergence

end OptimizationDynamics
