/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import Mathlib.Analysis.InnerProductSpace.Dual
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.Measurability.Init
import OptimizationDynamics.Foundations.Analysis.Calculus.BorweinPreiss
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import OptimizationDynamics.Foundations.Analysis.Calculus.FuzzyFrechetSum

/-!
# Weak-star limiting calculus, sum rules, and normal cone intersections

This file develops the sequential weak-star limiting subdifferential `weakStarLimitingSubdiff`
and weak-star limiting normal cone `weakStarLimitingNormalCone`, proves they coincide with the
norm limiting subdifferential and normal cone in finite dimensions, lie inside the Clarke
subdifferential, and obey infinite-dimensional Hilbert-space calculus rules:

* `weakStarLimitingSubdiff_add_subset`: sum rule for a locally Lipschitz function plus a
  lower semicontinuous extended-real function (`mordukhovich2006`, Theorem 3.36).
* `limitingNormalCone_inter_subset` and `weakStarLimitingNormalCone_inter_subset_of_errorBound`:
  normal cone intersection rules in finite dimensions under normal qualification and in
  separable Hilbert spaces under a local metric error bound (`mordukhovich2006`, Theorem 3.4).

See `WeakStarLimitingChainRule` for the weak-star limiting chain rule (`mordukhovich2006`,
Theorem 3.41).
-/

@[expose] public section

namespace OptimizationDynamics.VariationalAnalysis

open Filter Topology Pointwise

section WeakStarDefinitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential weak-star limiting (Mordukhovich) subdifferential of `φ : E → EReal` at `x`:
weak-star limits of Fréchet subgradients `ηₙ ∈ ∂̂φ(uₙ)` along `φ`-attentive sequences
`uₙ → x` with `(φ (uₙ)).toReal → (φ x).toReal`. -/
def weakStarLimitingSubdiff (φ : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {ξ | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
    ∃ (u : ℕ → E) (η : ℕ → StrongDual ℝ E),
      (∀ n, η n ∈ frechetSubdiff φ (u n)) ∧
      Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal) ∧
      ∀ v : E, Tendsto (fun n ↦ η n v) atTop (𝓝 (ξ v))}

/-- Sequential weak-star limiting normal cone to `S : Set E` at `x`:
weak-star limits of Fréchet normals `ηₙ ∈ N̂(S; uₙ)` along sequences `uₙ → x`. -/
def weakStarLimitingNormalCone (S : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {ξ | ∃ (u : ℕ → E) (η : ℕ → StrongDual ℝ E),
    (∀ n, η n ∈ frechetNormalCone S (u n)) ∧
    Tendsto u atTop (𝓝 x) ∧
    ∀ v : E, Tendsto (fun n ↦ η n v) atTop (𝓝 (ξ v))}

lemma limitingSubdiff_subset_weakStarLimitingSubdiff (φ : E → EReal) (x : E) :
    limitingSubdiff φ x ⊆ weakStarLimitingSubdiff φ x := by
  rintro ξ ⟨hbot, htop, u, η, hη, hu, hφ, hlim⟩
  exact ⟨hbot, htop, u, η, hη, hu, hφ,
    fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ξ).comp hlim⟩

lemma limitingNormalCone_subset_weakStarLimitingNormalCone (S : Set E) (x : E) :
    limitingNormalCone S x ⊆ weakStarLimitingNormalCone S x := by
  rintro ξ ⟨u, η, hη, hu, hlim⟩
  exact ⟨u, η, hη, hu,
    fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ξ).comp hlim⟩

lemma weakStarLimitingSubdiff_subset_clarkeSubdiff (f : E → ℝ) (x : E) :
    weakStarLimitingSubdiff (fun z ↦ (f z : EReal)) x ⊆ clarkeSubdiff f x := by
  rintro ξ ⟨_, _, u, η, hη, hu, _, hlim⟩
  refine mem_clarkeSubdiff_of_tendsto_apply hu ?_ hlim
  exact Filter.Eventually.of_forall fun n ↦
    frechetSubdiff_coe_subset_clarkeSubdiff f (u n) (hη n)

lemma mem_weakStarLimitingSubdiff_indicator_iff_of_isClosed {S : Set E} (hS : IsClosed S)
    {x : E} {ξ : StrongDual ℝ E} :
    ξ ∈ weakStarLimitingSubdiff (Sᶜ.indicator fun _ ↦ (⊤ : EReal)) x ↔
      ξ ∈ weakStarLimitingNormalCone S x := by
  constructor
  · rintro ⟨_, _, u, η, hη, hu, _, hlim⟩
    exact ⟨u, η, fun n ↦
      mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone.mp (hη n), hu, hlim⟩
  · rintro ⟨u, η, hη, hu, hlim⟩
    have hxS : x ∈ S :=
      hS.mem_of_tendsto hu (Filter.Eventually.of_forall fun n ↦ (hη n).1)
    have hbot : (Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) x) ≠ ⊥ := by
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS)]
    have htop : (Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) x) ≠ ⊤ := by
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS)]
    refine ⟨hbot, htop, u, η, fun n ↦
      mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone.mpr (hη n), hu, ?_, hlim⟩
    have hzero : (fun n ↦ (Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) (u n)).toReal) = fun _ ↦ 0 := by
      ext n
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hη n).1)]
    rw [hzero, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS)]
    exact tendsto_const_nhds

end WeakStarDefinitions

section WeakStarCompactness

private lemma tendsto_strongDual_of_forall_apply_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {η : ℕ → StrongDual ℝ E} {ξ : StrongDual ℝ E}
    (h : ∀ v : E, Tendsto (fun n ↦ η n v) atTop (𝓝 (ξ v))) :
    Tendsto η atTop (𝓝 ξ) := by
  let b := Module.finBasis ℝ E
  let ι := Fin (Module.finrank ℝ E)
  let M : ℝ := ‖(b.equivFunL : E ≃L[ℝ] (ι → ℝ)).toContinuousLinearMap‖
  let K : ℝ := (Fintype.card ι : ℝ) * M + 1
  have hK : 0 < K := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcoord : ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N, |η n (b i) - ξ (b i)| ≤ ε / (2 * K) := by
    intro i
    have hi := Metric.tendsto_atTop.mp (h (b i)) (ε / (2 * K)) (by positivity)
    exact ⟨hi.choose, fun n hn ↦ le_of_lt (by simpa [Real.dist_eq] using hi.choose_spec n hn)⟩
  choose N hN using hcoord
  refine Filter.eventually_atTop.mpr ⟨Finset.univ.sup N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm : ‖η n - ξ‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_sum : v = ∑ i : ι, (b.equivFun v i) • b i := (b.sum_equivFun v).symm
    have hval : (η n - ξ) v = ∑ i : ι, (b.equivFun v i) * (η n (b i) - ξ (b i)) := by
      conv_lhs => rw [hv_sum]
      simp only [sub_apply, map_sum, map_smul, smul_eq_mul]
    have hcoord_le : ∀ i : ι, |b.equivFun v i| ≤ M * ‖v‖ := fun i ↦ by
      have hi_norm : ‖b.equivFun v i‖ ≤ ‖b.equivFunL v‖ := norm_le_pi_norm (b.equivFun v) i
      exact hi_norm.trans (b.equivFunL.toContinuousLinearMap.le_opNorm v)
    calc
      ‖(η n - ξ) v‖ = |∑ i : ι, (b.equivFun v i) * (η n (b i) - ξ (b i))| := by
        rw [Real.norm_eq_abs, hval]
      _ ≤ ∑ i : ι, |b.equivFun v i * (η n (b i) - ξ (b i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, (M * ‖v‖) * (ε / (2 * K)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (hcoord_le i) (hN i n (le_trans (Finset.le_sup (Finset.mem_univ i)) hn))
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg v))
      _ = ((Fintype.card ι : ℝ) * M) * (ε / (2 * K)) * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ K * (ε / (2 * K)) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact mul_le_mul_of_nonneg_right (by linarith [le_refl ((Fintype.card ι : ℝ) * M)])
          (by positivity)
      _ = (ε / 2) * ‖v‖ := by field_simp [hK.ne']
  linarith

lemma opNorm_le_of_tendsto_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {η : ℕ → StrongDual ℝ E} {ξ : StrongDual ℝ E}
    (h : ∀ v : E, Tendsto (fun n ↦ η n v) atTop (𝓝 (ξ v))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖η n‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := η) fun v ↦ by
    obtain ⟨Cᵥ, hCᵥ⟩ := (Metric.isBounded_range_of_tendsto _ (h v)).subset_closedBall 0
    refine ⟨Cᵥ, fun n ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hCᵥ ⟨n, rfl⟩
  exact ⟨max C 0, le_max_right _ _, fun n ↦ (hC n).trans (le_max_left _ _)⟩

lemma exists_subseq_weakStar_tendsto_of_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {η : ℕ → StrongDual ℝ E} {C : ℝ}
    (hC : ∀ n, ‖η n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (ξ : StrongDual ℝ E), StrictMono φ ∧ ‖ξ‖ ≤ C ∧
      ∀ v : E, Tendsto (fun k ↦ η (φ k) v) atTop (𝓝 (ξ v)) := by
  have hcomp : IsSeqCompact (⇑(WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ E) C) :=
    WeakDual.isSeqCompact_closedBall ℝ E 0 C
  let w : ℕ → WeakDual ℝ E := fun n ↦ WeakDual.toStrongDual.symm (η n)
  have hw : ∀ n, w n ∈ ⇑(WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ E) C := by
    intro n
    simp only [Set.mem_preimage, LinearEquiv.apply_symm_apply, w, Metric.mem_closedBall,
      dist_zero_right]
    exact hC n
  obtain ⟨ξw, hξw_mem, φ, hφ, hlim⟩ := hcomp hw
  refine ⟨φ, WeakDual.toStrongDual ξw, hφ, ?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hξw_mem
  · intro v
    have heval : Continuous (fun z : WeakDual ℝ E ↦ z v) := WeakDual.eval_continuous v
    exact (heval.tendsto ξw).comp hlim

lemma weakStarLimitingSubdiff_eq_limitingSubdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : E → EReal) (x : E) :
    weakStarLimitingSubdiff φ x = limitingSubdiff φ x := by
  refine Set.Subset.antisymm ?_ (limitingSubdiff_subset_weakStarLimitingSubdiff φ x)
  rintro ξ ⟨hbot, htop, u, η, hη, hu, hφ, hlim⟩
  exact ⟨hbot, htop, u, η, hη, hu, hφ, tendsto_strongDual_of_forall_apply_tendsto hlim⟩

lemma weakStarLimitingNormalCone_eq_limitingNormalCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Set E) (x : E) :
    weakStarLimitingNormalCone S x = limitingNormalCone S x := by
  refine Set.Subset.antisymm ?_ (limitingNormalCone_subset_weakStarLimitingNormalCone S x)
  rintro ξ ⟨u, η, hη, hu, hlim⟩
  exact ⟨u, η, hη, hu, tendsto_strongDual_of_forall_apply_tendsto hlim⟩

end WeakStarCompactness

section SumRule

lemma norm_le_of_mem_frechetSubdiff_isLocallyLipschitzWithAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {K : ℝ} {y : E}
    (hLip : IsLocallyLipschitzWithAt K f y) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ frechetSubdiff (fun z ↦ (f z : EReal)) y) :
    ‖ξ‖ ≤ K := by
  rcases hLip with ⟨hK, U, hU, hbound⟩
  obtain ⟨_, _, hfre⟩ := hξ
  refine ContinuousLinearMap.opNorm_le_bound ξ hK fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdir : ∀ w : E, ‖w‖ = ‖v‖ → ξ w ≤ K * ‖v‖ := by
    intro w hw_norm
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ U ∧ (f y + ξ (z - y) - (ε / ‖v‖) * ‖z - y‖ ≤ f z) := by
      filter_upwards [hU, hfre (ε / ‖v‖) (div_pos hε hvpos)] with z hzU hzf
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hzf
      exact ⟨hzU, hzf⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnear
    let t : ℝ := r / (2 * ‖v‖)
    have ht : 0 < t := by positivity
    have hzt : y + t • w ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        hw_norm]
      calc
        t * ‖v‖ = r / 2 := by simp [t]; field_simp [hvpos.ne']
        _ < r := by linarith
    have hy0 : y ∈ Metric.ball y r := Metric.mem_ball_self hr
    have h1 := (hrsub hzt).2
    have h2 := hbound (y + t • w) (hrsub hzt).1 y (hrsub hy0).1
    have hfz : f (y + t • w) - f y ≤ K * (t * ‖v‖) := by
      calc
        f (y + t • w) - f y ≤ |f (y + t • w) - f y| := le_abs_self _
        _ ≤ K * ‖(y + t • w) - y‖ := h2
        _ = K * (t * ‖v‖) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hw_norm]
    have h3 : ξ (t • w) - (ε / ‖v‖) * (t * ‖v‖) ≤ K * (t * ‖v‖) := by
      have hsub : (y + t • w) - y = t • w := add_sub_cancel_left y (t • w)
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, hw_norm] at h1
      linarith
    have h4 : ξ w * t ≤ (K * ‖v‖ + ε) * t := by
      rw [map_smul, smul_eq_mul] at h3
      have hcancel : (ε / ‖v‖) * (t * ‖v‖) = ε * t := by field_simp [hvpos.ne']
      linarith
    exact le_of_mul_le_mul_right h4 ht
  have h1 := hdir v rfl
  have h2 := hdir (-v) (norm_neg v)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [show ξ (-v) = -ξ v from map_neg ξ v], h1⟩

private lemma isLocallyLipschitzAt_of_ball {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {x₀ : E} (hf : IsLocallyLipschitzAt f x₀) :
    ∃ (K : ℝ) (r : ℝ), 0 ≤ K ∧ 0 < r ∧
      (∀ y ∈ Metric.ball x₀ r, IsLocallyLipschitzWithAt K f y) ∧
      ContinuousOn f (Metric.ball x₀ r) := by
  rcases hf with ⟨K, hK, U, hU, hbound⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨K, r, hK, hr, ?_, ?_⟩
  · exact fun y hy ↦ ⟨hK, Metric.ball x₀ r, Metric.isOpen_ball.mem_nhds hy,
      fun z hz w hw ↦ hbound z (hrsub hz) w (hrsub hw)⟩
  · intro y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (K + 1), by positivity, fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |f z - f y| ≤ K * ‖z - y‖ := hbound z (hrsub hz) y (hrsub hy)
      _ ≤ K * (ε / (K + 1)) :=
        mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hdist.le) hK
      _ < (K + 1) * (ε / (K + 1)) := by nlinarith [show 0 < ε / (K + 1) by positivity]
      _ = ε := by field_simp

private lemma ereal_coe_add_toReal {a : ℝ} {b : EReal} (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    ((a : EReal) + b).toReal = a + b.toReal := by
  cases b using EReal.rec with
  | bot => exact absurd rfl hb_bot
  | top => exact absurd rfl hb_top
  | coe r => simp [← EReal.coe_add]

private lemma strongDual_eq_of_approx_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ → StrongDual ℝ E} {a_lim b_lim c_lim : StrongDual ℝ E}
    (ha : ∀ v, Tendsto (fun k ↦ a k v) atTop (𝓝 (a_lim v)))
    (hb : ∀ v, Tendsto (fun k ↦ b k v) atTop (𝓝 (b_lim v)))
    (hc : ∀ v, Tendsto (fun k ↦ c k v) atTop (𝓝 (c_lim v)))
    (hdiff : Tendsto (fun k ↦ ‖a k - (b k + c k)‖) atTop (𝓝 0)) :
    a_lim = b_lim + c_lim := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : Tendsto (fun k ↦ (a k - (b k + c k)) v) atTop (𝓝 ((a_lim - (b_lim + c_lim)) v)) := by
    simpa [sub_apply, add_apply] using (ha v).sub ((hb v).add (hc v))
  have h2 : Tendsto (fun k ↦ (a k - (b k + c k)) v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (a k - (b k + c k)).le_opNorm v) ?_
    simpa using hdiff.mul_const ‖v‖
  have hzero : (a_lim - (b_lim + c_lim)) v = 0 := tendsto_nhds_unique h1 h2
  simpa [sub_eq_zero] using hzero

/-- Weak-star limiting subdifferential sum rule on a separable Hilbert space
([mordukhovich2006]): if `f` is locally Lipschitz near `x₀` and `φ` is lower semicontinuous
with `∀ y, φ y ≠ ⊥`, then `∂(f + φ)(x₀) ⊆ ∂f(x₀) + ∂φ(x₀)`. -/
@[main_result, cite mordukhovich2006 "Theorem 3.36, Weak-star limiting subdifferential sum rule"]
theorem weakStarLimitingSubdiff_add_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {f : H → ℝ} {φ : H → EReal} {x₀ : H}
    (hf : IsLocallyLipschitzAt f x₀) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_bot : ∀ y, φ y ≠ ⊥) :
    weakStarLimitingSubdiff (fun y ↦ (f y : EReal) + φ y) x₀ ⊆
      weakStarLimitingSubdiff (fun y ↦ (f y : EReal)) x₀ + weakStarLimitingSubdiff φ x₀ := by
  rintro ζ ⟨_, htop_sum, u, η, hη, hu, hval, hlim⟩
  have hx₀_bot : φ x₀ ≠ ⊥ := hφ_bot x₀
  have hx₀_top : φ x₀ ≠ ⊤ := by
    intro htop
    apply htop_sum
    simp [htop]
  obtain ⟨K, r, hK, hr, hloc, hf_cont⟩ := isLocallyLipschitzAt_of_ball hf
  obtain ⟨C, hC_nonneg, hC⟩ := opNorm_le_of_tendsto_apply hlim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu (r / 2) (by positivity)
  let u' : ℕ → H := fun n ↦ u (n + N₀)
  let η' : ℕ → StrongDual ℝ H := fun n ↦ η (n + N₀)
  have hu'_ball : ∀ n, u' n ∈ Metric.ball x₀ (r / 2) :=
    fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hu'_lim : Tendsto u' atTop (𝓝 x₀) := hu.comp (tendsto_add_atTop_nat N₀)
  have hval' : Tendsto (fun n ↦ ((f (u' n) : EReal) + φ (u' n)).toReal) atTop
      (𝓝 ((f x₀ : EReal) + φ x₀).toReal) :=
    hval.comp (tendsto_add_atTop_nat N₀)
  have hη'_lim : ∀ v, Tendsto (fun n ↦ η' n v) atTop (𝓝 (ζ v)) :=
    fun v ↦ (hlim v).comp (tendsto_add_atTop_nat N₀)
  have happrox : ∀ n, ∃ x₁ x₂, ∃ ξ₁ ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x₁,
      ∃ ξ₂ ∈ frechetSubdiff φ x₂,
        ‖x₁ - u' n‖ < min (r / 4) (1 / (n + 1 : ℝ)) ∧
        ‖x₂ - u' n‖ < min (r / 4) (1 / (n + 1 : ℝ)) ∧
        |(φ x₂).toReal - (φ (u' n)).toReal| < 1 / (n + 1 : ℝ) ∧
        ‖η' n - (ξ₁ + ξ₂)‖ < 1 / (n + 1 : ℝ) := by
    intro n
    have hε : 0 < min (r / 4) (1 / (n + 1 : ℝ)) := by positivity
    have hf_u : IsLocallyLipschitzAt f (u' n) :=
      ⟨K, hloc (u' n) (Metric.ball_subset_ball (by linarith) (hu'_ball n))⟩
    obtain ⟨x₁, x₂, ξ₁, hξ₁, ξ₂, hξ₂, hx₁, hx₂, _, hφx₂, hξ⟩ :=
      frechetSubdiff_fuzzy_sum_hilbert hf_u hφ_lsc hφ_bot (hη (n + N₀))
        (min (r / 4) (1 / (n + 1 : ℝ))) hε
    refine ⟨x₁, x₂, ξ₁, hξ₁, ξ₂, hξ₂, hx₁, hx₂,
      hφx₂.trans_le (min_le_right _ _), hξ.trans_le (min_le_right _ _)⟩
  choose x₁ x₂ ξ₁ hξ₁ ξ₂ hξ₂ hx₁ hx₂ hφx₂ hξ using happrox
  have hx₁_ball : ∀ n, x₁ n ∈ Metric.ball x₀ r := by
    intro n
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖x₁ n - u' n‖ < r / 4 := (hx₁ n).trans_le (min_le_left _ _)
    have h2 : ‖u' n - x₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu'_ball n
    calc
      ‖x₁ n - x₀‖ = ‖(x₁ n - u' n) + (u' n - x₀)‖ := by abel_nf
      _ ≤ ‖x₁ n - u' n‖ + ‖u' n - x₀‖ := norm_add_le _ _
      _ < r / 4 + r / 2 := add_lt_add h1 h2
      _ < r := by linarith
  have hξ₁_bdd : ∀ n, ‖ξ₁ n‖ ≤ K := fun n ↦
    norm_le_of_mem_frechetSubdiff_isLocallyLipschitzWithAt (hloc (x₁ n) (hx₁_ball n)) (hξ₁ n)
  have hξ₂_bdd : ∀ n, ‖ξ₂ n‖ ≤ C + K + 1 := by
    intro n
    have hη_n : ‖η' n‖ ≤ C := hC (n + N₀)
    have hdiff_n : ‖η' n - (ξ₁ n + ξ₂ n)‖ ≤ 1 :=
      (hξ n).le.trans (by
        have hle : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
        exact div_le_one_of_le₀ hle (by positivity))
    calc
      ‖ξ₂ n‖ = ‖η' n - ξ₁ n - (η' n - (ξ₁ n + ξ₂ n))‖ := by abel_nf
      _ ≤ ‖η' n - ξ₁ n‖ + ‖η' n - (ξ₁ n + ξ₂ n)‖ := norm_sub_le _ _
      _ ≤ ‖η' n‖ + ‖ξ₁ n‖ + 1 := add_le_add (norm_sub_le _ _) hdiff_n
      _ ≤ C + K + 1 := by linarith [hξ₁_bdd n]
  obtain ⟨ψ₁, ζ₁, hψ₁, _, hζ₁⟩ := exists_subseq_weakStar_tendsto_of_bdd hξ₁_bdd
  obtain ⟨ψ₂, ζ₂, hψ₂, _, hζ₂⟩ :=
    exists_subseq_weakStar_tendsto_of_bdd (fun k ↦ hξ₂_bdd (ψ₁ k))
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψ_tend : Tendsto ψ atTop atTop := (hψ₁.comp hψ₂).tendsto_atTop
  have hinv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx₁_lim : Tendsto (fun k ↦ x₁ (ψ k)) atTop (𝓝 x₀) := by
    have hdiff : Tendsto (fun k ↦ x₁ (ψ k) - u' (ψ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ((hx₁ (ψ k)).le.trans (min_le_right _ _))) (hinv_tend.comp hψ_tend)
    simpa using (hu'_lim.comp hψ_tend).add hdiff
  have hx₂_lim : Tendsto (fun k ↦ x₂ (ψ k)) atTop (𝓝 x₀) := by
    have hdiff : Tendsto (fun k ↦ x₂ (ψ k) - u' (ψ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ((hx₂ (ψ k)).le.trans (min_le_right _ _))) (hinv_tend.comp hψ_tend)
    simpa using (hu'_lim.comp hψ_tend).add hdiff
  have hf_u_lim : Tendsto (fun k ↦ f (u' (ψ k))) atTop (𝓝 (f x₀)) := by
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
    have hcont_at : ContinuousAt f x₀ :=
      hf_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
    exact hcont_at.tendsto.comp (hu'_lim.comp hψ_tend)
  have hφ_u_lim : Tendsto (fun k ↦ (φ (u' (ψ k))).toReal) atTop (𝓝 (φ x₀).toReal) := by
    have h_eq : (fun k ↦ (φ (u' (ψ k))).toReal) =
        fun k ↦ ((f (u' (ψ k)) : EReal) + φ (u' (ψ k))).toReal - f (u' (ψ k)) := by
      ext k
      have hk_bot : φ (u' (ψ k)) ≠ ⊥ := hφ_bot _
      have hk_top : φ (u' (ψ k)) ≠ ⊤ := by
        intro htop
        apply (hη (ψ k + N₀)).2.1
        simp [u', htop]
      rw [ereal_coe_add_toReal hk_bot hk_top]
      ring
    rw [h_eq]
    have hval_sub := (hval'.comp hψ_tend).sub hf_u_lim
    rw [ereal_coe_add_toReal hx₀_bot hx₀_top] at hval_sub
    simpa using hval_sub
  have hφ_x₂_lim : Tendsto (fun k ↦ (φ (x₂ (ψ k))).toReal) atTop (𝓝 (φ x₀).toReal) := by
    have hdiff : Tendsto (fun k ↦ (φ (x₂ (ψ k))).toReal - (φ (u' (ψ k))).toReal) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa [Real.norm_eq_abs] using (hφx₂ (ψ k)).le) (hinv_tend.comp hψ_tend)
    simpa using hφ_u_lim.add hdiff
  have hf_x₁_lim :
      Tendsto (fun k ↦ ((f (x₁ (ψ k)) : EReal)).toReal) atTop (𝓝 ((f x₀ : EReal)).toReal) := by
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
    have hcont_at : ContinuousAt f x₀ :=
      hf_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
    have hlim_f : Tendsto (fun k ↦ f (x₁ (ψ k))) atTop (𝓝 (f x₀)) := hcont_at.tendsto.comp hx₁_lim
    simpa [EReal.toReal_coe] using hlim_f
  have hζ₁_mem : ζ₁ ∈ weakStarLimitingSubdiff (fun y ↦ (f y : EReal)) x₀ :=
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun k ↦ x₁ (ψ k), fun k ↦ ξ₁ (ψ k),
      fun k ↦ hξ₁ (ψ k), hx₁_lim, hf_x₁_lim, fun v ↦ (hζ₁ v).comp hψ₂.tendsto_atTop⟩
  have hζ₂_mem : ζ₂ ∈ weakStarLimitingSubdiff φ x₀ :=
    ⟨hx₀_bot, hx₀_top, fun k ↦ x₂ (ψ k), fun k ↦ ξ₂ (ψ k),
      fun k ↦ hξ₂ (ψ k), hx₂_lim, hφ_x₂_lim, hζ₂⟩
  have hζ_eq : ζ = ζ₁ + ζ₂ := by
    refine strongDual_eq_of_approx_tendsto (a := fun k ↦ η' (ψ k))
      (b := fun k ↦ ξ₁ (ψ k)) (c := fun k ↦ ξ₂ (ψ k))
      (fun v ↦ (hη'_lim v).comp hψ_tend)
      (fun v ↦ (hζ₁ v).comp hψ₂.tendsto_atTop)
      hζ₂ ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hξ (ψ k)).le) (hinv_tend.comp hψ_tend)
  rw [hζ_eq]
  exact Set.add_mem_add hζ₁_mem hζ₂_mem

end SumRule

section NormalConeIntersection

private lemma indicator_inter_eq_add {E : Type*} (C₁ C₂ : Set E) :
    (C₁ ∩ C₂)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) =
      fun y ↦ C₁ᶜ.indicator (fun _ ↦ (⊤ : EReal)) y + C₂ᶜ.indicator (fun _ ↦ (⊤ : EReal)) y := by
  ext y
  by_cases h1 : y ∈ C₁ <;> by_cases h2 : y ∈ C₂ <;> simp [h1, h2]

/-- Finite-dimensional limiting normal cone intersection rule ([mordukhovich2006]):
for closed sets `C₁, C₂` and `x₀ ∈ C₁ ∩ C₂` satisfying the normal qualification condition
`N(C₁; x₀) ∩ (-N(C₂; x₀)) = {0}`, we have `N(C₁ ∩ C₂; x₀) ⊆ N(C₁; x₀) + N(C₂; x₀)`. -/
@[main_result, cite mordukhovich2006
  "Theorem 3.4, Finite-dimensional limiting normal intersection rule"]
theorem limitingNormalCone_inter_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C₁ C₂ : Set E} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    {x₀ : E} (_hx₀ : x₀ ∈ C₁ ∩ C₂)
    (hqual : ∀ ν ∈ limitingNormalCone C₁ x₀, -ν ∈ limitingNormalCone C₂ x₀ → ν = 0) :
    limitingNormalCone (C₁ ∩ C₂) x₀ ⊆ limitingNormalCone C₁ x₀ + limitingNormalCone C₂ x₀ := by
  rintro ζ hζ
  rw [← mem_limitingSubdiff_indicator_compl_top_iff_mem_limitingNormalCone_of_isClosed
    (hC₁.inter hC₂)] at hζ
  obtain ⟨_, _, u, η, hη, hu, _, hlim⟩ := hζ
  rw [indicator_inter_eq_add] at hη
  have h1_lsc := lowerSemicontinuous_indicator_compl_of_isClosed hC₁
  have h2_lsc := lowerSemicontinuous_indicator_compl_of_isClosed hC₂
  have h1_bot : ∀ y : E, C₁ᶜ.indicator (fun _ ↦ (⊤ : EReal)) y ≠ ⊥ := fun y ↦ by
    by_cases hy : y ∈ C₁ <;> simp [hy]
  have h2_bot : ∀ y : E, C₂ᶜ.indicator (fun _ ↦ (⊤ : EReal)) y ≠ ⊥ := fun y ↦ by
    by_cases hy : y ∈ C₂ <;> simp [hy]
  have happrox : ∀ n, ∃ y₁ y₂, ∃ ν₁ ∈ frechetNormalCone C₁ y₁,
      ∃ ν₂ ∈ frechetNormalCone C₂ y₂,
        ‖y₁ - u n‖ < 1 / (n + 1 : ℝ) ∧
        ‖y₂ - u n‖ < 1 / (n + 1 : ℝ) ∧
        ‖η n - (ν₁ + ν₂)‖ < 1 / (n + 1 : ℝ) := by
    intro n
    obtain ⟨y₁, y₂, ν₁, hν₁, ν₂, hν₂, hy₁, hy₂, _, _, hdiff⟩ :=
      frechetSubdiff_fuzzy_sum_finiteDimensional h1_lsc h2_lsc h1_bot h2_bot (hη n)
        (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨y₁, y₂, ν₁, mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone.mp hν₁,
      ν₂, mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone.mp hν₂,
      hy₁, hy₂, hdiff⟩
  choose y₁ y₂ ν₁ hν₁ ν₂ hν₂ hy₁ hy₂ hdiff using happrox
  have hη_bdd : ∃ C : ℝ, ∀ n, ‖η n‖ ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact ⟨C, fun n ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := hη_bdd
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hy₁_lim : Tendsto y₁ atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun n ↦ y₁ n - u n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hy₁ n).le) hinv
    simpa using hu.add h0
  have hy₂_lim : Tendsto y₂ atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun n ↦ y₂ n - u n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hy₂ n).le) hinv
    simpa using hu.add h0
  by_cases hbdd : ∃ B : ℝ, ∃ᶠ n in atTop, ‖ν₁ n‖ ≤ B
  · obtain ⟨B, hfreq⟩ := hbdd
    obtain ⟨ψ₀, hψ₀, hBψ₀⟩ := extraction_of_frequently_atTop hfreq
    have hν₂_bdd : ∀ k, ‖ν₂ (ψ₀ k)‖ ≤ B + C + 1 := by
      intro k
      have hdiff_k : ‖η (ψ₀ k) - (ν₁ (ψ₀ k) + ν₂ (ψ₀ k))‖ ≤ 1 :=
        (hdiff (ψ₀ k)).le.trans (by
          have hle : (1 : ℝ) ≤ ψ₀ k + 1 := by exact_mod_cast Nat.succ_pos (ψ₀ k)
          exact div_le_one_of_le₀ hle (by positivity))
      calc
        ‖ν₂ (ψ₀ k)‖ = ‖η (ψ₀ k) - ν₁ (ψ₀ k) - (η (ψ₀ k) - (ν₁ (ψ₀ k) + ν₂ (ψ₀ k)))‖ := by abel_nf
        _ ≤ ‖η (ψ₀ k) - ν₁ (ψ₀ k)‖ + ‖η (ψ₀ k) - (ν₁ (ψ₀ k) + ν₂ (ψ₀ k))‖ := norm_sub_le _ _
        _ ≤ ‖η (ψ₀ k)‖ + ‖ν₁ (ψ₀ k)‖ + 1 := add_le_add (norm_sub_le _ _) hdiff_k
        _ ≤ B + C + 1 := by linarith [hC (ψ₀ k), hBψ₀ k]
    obtain ⟨ψ₁, ζ₁, hψ₁, _, hζ₁_app⟩ :=
      exists_subseq_weakStar_tendsto_of_bdd (η := fun k ↦ ν₁ (ψ₀ k)) hBψ₀
    obtain ⟨ψ₂, ζ₂, hψ₂, _, hζ₂_app⟩ :=
      exists_subseq_weakStar_tendsto_of_bdd (η := fun m ↦ ν₂ (ψ₀ (ψ₁ m))) (fun m ↦ hν₂_bdd (ψ₁ m))
    let ψ : ℕ → ℕ := fun m ↦ ψ₀ (ψ₁ (ψ₂ m))
    have hψ_strict : StrictMono ψ := hψ₀.comp (hψ₁.comp hψ₂)
    have hψ_tend : Tendsto ψ atTop atTop := hψ_strict.tendsto_atTop
    have hζ₁_norm : Tendsto (fun m ↦ ν₁ (ψ m)) atTop (𝓝 ζ₁) :=
      tendsto_strongDual_of_forall_apply_tendsto fun v ↦ (hζ₁_app v).comp hψ₂.tendsto_atTop
    have hζ₂_norm : Tendsto (fun m ↦ ν₂ (ψ m)) atTop (𝓝 ζ₂) :=
      tendsto_strongDual_of_forall_apply_tendsto hζ₂_app
    have hζ₁_mem : ζ₁ ∈ limitingNormalCone C₁ x₀ :=
      ⟨fun m ↦ y₁ (ψ m), fun m ↦ ν₁ (ψ m), fun m ↦ hν₁ (ψ m), hy₁_lim.comp hψ_tend, hζ₁_norm⟩
    have hζ₂_mem : ζ₂ ∈ limitingNormalCone C₂ x₀ :=
      ⟨fun m ↦ y₂ (ψ m), fun m ↦ ν₂ (ψ m), fun m ↦ hν₂ (ψ m), hy₂_lim.comp hψ_tend, hζ₂_norm⟩
    have hζ_eq : ζ = ζ₁ + ζ₂ := by
      refine strongDual_eq_of_approx_tendsto (a := fun m ↦ η (ψ m))
        (b := fun m ↦ ν₁ (ψ m)) (c := fun m ↦ ν₂ (ψ m))
        (fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ζ).comp
          (hlim.comp hψ_tend))
        (fun v ↦ (hζ₁_app v).comp hψ₂.tendsto_atTop)
        hζ₂_app ?_
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hdiff (ψ m)).le)
        (hinv.comp hψ_tend)
    rw [hζ_eq]
    exact Set.add_mem_add hζ₁_mem hζ₂_mem
  · exfalso
    have hlarge : ∀ B : ℝ, ∀ᶠ n in atTop, B < ‖ν₁ n‖ := by
      intro B
      by_contra hnot
      refine hbdd ⟨B, fun hev ↦ hnot ?_⟩
      filter_upwards [hev] with n hn
      exact lt_of_not_ge hn
    let r : ℕ → ℝ := fun n ↦ max ‖ν₁ n‖ ‖ν₂ n‖
    have hr_pos : ∀ᶠ n in atTop, 1 ≤ r n := by
      filter_upwards [hlarge 1] with n hn
      exact le_trans hn.le (le_max_left _ _)
    let μ₁ : ℕ → StrongDual ℝ E := fun n ↦ (r n)⁻¹ • ν₁ n
    let μ₂ : ℕ → StrongDual ℝ E := fun n ↦ (r n)⁻¹ • ν₂ n
    have hμ₁_bdd : ∀ n, ‖μ₁ n‖ ≤ 1 := fun n ↦ by
      have hr0_le : 0 ≤ r n := le_trans (norm_nonneg _) (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0_le)]
      by_cases hr0 : r n = 0
      · have h0 : ν₁ n = 0 := norm_eq_zero.mp (le_antisymm (hr0 ▸ le_max_left _ _) (norm_nonneg _))
        simp [h0]
      have hrpos : 0 < r n := lt_of_le_of_ne hr0_le (Ne.symm hr0)
      rw [inv_mul_le_iff₀ hrpos, mul_one]
      exact le_max_left _ _
    have hμ₂_bdd : ∀ n, ‖μ₂ n‖ ≤ 1 := fun n ↦ by
      have hr0_le : 0 ≤ r n := le_trans (norm_nonneg _) (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0_le)]
      by_cases hr0 : r n = 0
      · have h0 : ν₂ n = 0 := norm_eq_zero.mp (le_antisymm (hr0 ▸ le_max_right _ _) (norm_nonneg _))
        simp [h0]
      have hrpos : 0 < r n := lt_of_le_of_ne hr0_le (Ne.symm hr0)
      rw [inv_mul_le_iff₀ hrpos, mul_one]
      exact le_max_right _ _
    obtain ⟨ψ₁, μ₁_lim, hψ₁, _, hμ₁_app⟩ := exists_subseq_weakStar_tendsto_of_bdd hμ₁_bdd
    obtain ⟨ψ₂, μ₂_lim, hψ₂, _, hμ₂_app⟩ :=
      exists_subseq_weakStar_tendsto_of_bdd (η := fun k ↦ μ₂ (ψ₁ k)) (fun k ↦ hμ₂_bdd (ψ₁ k))
    let ψ : ℕ → ℕ := fun m ↦ ψ₁ (ψ₂ m)
    have hψ_strict : StrictMono ψ := hψ₁.comp hψ₂
    have hψ_tend : Tendsto ψ atTop atTop := hψ_strict.tendsto_atTop
    have hμ₁_norm : Tendsto (fun m ↦ μ₁ (ψ m)) atTop (𝓝 μ₁_lim) :=
      tendsto_strongDual_of_forall_apply_tendsto fun v ↦ (hμ₁_app v).comp hψ₂.tendsto_atTop
    have hμ₂_norm : Tendsto (fun m ↦ μ₂ (ψ m)) atTop (𝓝 μ₂_lim) :=
      tendsto_strongDual_of_forall_apply_tendsto hμ₂_app
    have hμ₁_mem : μ₁_lim ∈ limitingNormalCone C₁ x₀ :=
      ⟨fun m ↦ y₁ (ψ m), fun m ↦ μ₁ (ψ m),
        fun m ↦ smul_mem_frechetNormalCone
          (inv_nonneg.mpr (le_trans (norm_nonneg _) (le_max_left _ _))) (hν₁ (ψ m)),
        hy₁_lim.comp hψ_tend, hμ₁_norm⟩
    have hμ₂_mem : μ₂_lim ∈ limitingNormalCone C₂ x₀ :=
      ⟨fun m ↦ y₂ (ψ m), fun m ↦ μ₂ (ψ m),
        fun m ↦ smul_mem_frechetNormalCone
          (inv_nonneg.mpr (le_trans (norm_nonneg _) (le_max_left _ _))) (hν₂ (ψ m)),
        hy₂_lim.comp hψ_tend, hμ₂_norm⟩
    have hsum0 : Tendsto (fun m ↦ μ₁ (ψ m) + μ₂ (ψ m)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrbig : Tendsto (fun m ↦ r (ψ m)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlarge B)
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hψ_tend.eventually (eventually_ge_atTop N))
        exact ⟨M, fun m hm ↦ (hN (ψ m) (hM m hm)).le.trans (le_max_left _ _)⟩
      have hbound : ∀ᶠ m in atTop, ‖μ₁ (ψ m) + μ₂ (ψ m)‖ ≤ (r (ψ m))⁻¹ * (C + 1) := by
        filter_upwards [hψ_tend.eventually hr_pos] with m hm1
        have hrpos : 0 < r (ψ m) := lt_of_lt_of_le zero_lt_one hm1
        have hadd : μ₁ (ψ m) + μ₂ (ψ m) = (r (ψ m))⁻¹ • (ν₁ (ψ m) + ν₂ (ψ m)) := by
          simp [μ₁, μ₂, smul_add]
        rw [hadd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hrpos.le)
        have hdiff_m : ‖η (ψ m) - (ν₁ (ψ m) + ν₂ (ψ m))‖ ≤ 1 :=
          (hdiff (ψ m)).le.trans (by
            have hle : (1 : ℝ) ≤ ψ m + 1 := by exact_mod_cast Nat.succ_pos (ψ m)
            exact div_le_one_of_le₀ hle (by positivity))
        calc
          ‖ν₁ (ψ m) + ν₂ (ψ m)‖ = ‖η (ψ m) - (η (ψ m) - (ν₁ (ψ m) + ν₂ (ψ m)))‖ := by abel_nf
          _ ≤ ‖η (ψ m)‖ + ‖η (ψ m) - (ν₁ (ψ m) + ν₂ (ψ m))‖ := norm_sub_le _ _
          _ ≤ C + 1 := add_le_add (hC (ψ m)) hdiff_m
      have hlim_rhs : Tendsto (fun m ↦ (r (ψ m))⁻¹ * (C + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hrbig).mul_const (C + 1)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    have hμ_sum0 : μ₁_lim + μ₂_lim = 0 := tendsto_nhds_unique (hμ₁_norm.add hμ₂_norm) hsum0
    have hμ₁_zero : μ₁_lim = 0 := hqual μ₁_lim hμ₁_mem (by
      have hneg : -μ₁_lim = μ₂_lim := by
        rw [eq_neg_of_add_eq_zero_left hμ_sum0, neg_neg]
      simpa [hneg] using hμ₂_mem)
    have hμ₂_zero : μ₂_lim = 0 := by
      have hneg : μ₂_lim = -μ₁_lim := eq_neg_of_add_eq_zero_right hμ_sum0
      simpa [hμ₁_zero] using hneg
    have hmax1 : ∀ᶠ m in atTop, max ‖μ₁ (ψ m)‖ ‖μ₂ (ψ m)‖ = 1 := by
      filter_upwards [hψ_tend.eventually hr_pos] with m hm1
      have hrpos : 0 < r (ψ m) := lt_of_lt_of_le zero_lt_one hm1
      simp only [μ₁, μ₂, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
      have hmax : (r (ψ m))⁻¹ * max ‖ν₁ (ψ m)‖ ‖ν₂ (ψ m)‖ =
          max ((r (ψ m))⁻¹ * ‖ν₁ (ψ m)‖) ((r (ψ m))⁻¹ * ‖ν₂ (ψ m)‖) :=
        mul_max_of_nonneg _ _ (inv_nonneg.mpr hrpos.le)
      change max ((r (ψ m))⁻¹ * ‖ν₁ (ψ m)‖) ((r (ψ m))⁻¹ * ‖ν₂ (ψ m)‖) = 1
      rw [← hmax]
      exact inv_mul_cancel₀ hrpos.ne'
    have hmax0 : Tendsto (fun m ↦ max ‖μ₁ (ψ m)‖ ‖μ₂ (ψ m)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ ‖μ₁ (ψ m)‖) atTop (𝓝 0) := by
        simpa [hμ₁_zero] using hμ₁_norm.norm
      have h2 : Tendsto (fun m ↦ ‖μ₂ (ψ m)‖) atTop (𝓝 0) := by
        simpa [hμ₂_zero] using hμ₂_norm.norm
      simpa using h1.max h2
    have h01 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hmax1.mono fun _ h ↦ h.symm)) hmax0
    norm_num at h01

private lemma frechetNormalCone_subset_frechetSubdiff_infDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {u : E} {M : ℝ} {ν : StrongDual ℝ E} (hM : ‖ν‖ ≤ M)
    (hν : ν ∈ frechetNormalCone C u) :
    ν ∈ frechetSubdiff (fun x ↦ ↑(M * Metric.infDist x C)) u := by
  have huC : u ∈ C := hν.1
  have hC_ne : C.Nonempty := ⟨u, huC⟩
  have hM0 : 0 ≤ M := (norm_nonneg ν).trans hM
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hν.2 (ε' / 4) (by positivity))
  have hδ_spec : ∀ {p : E}, p ∈ C → dist p u < δ → ν (p - u) ≤ (ε' / 4) * ‖p - u‖ :=
    fun hp hpu ↦ hδ_sub ⟨hpu, hp⟩
  refine Metric.eventually_nhds_iff.mpr ⟨δ / 3, div_pos hδ zero_lt_three, fun x hx ↦ ?_⟩
  have hu_dist : Metric.infDist u C = 0 := Metric.infDist_zero_of_mem huC
  rw [EReal.toReal_coe, hu_dist, mul_zero, zero_add, EReal.coe_le_coe_iff]
  by_cases hxu : x = u
  · subst hxu; simp [hu_dist]
  have hxu_pos : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
  let tol : ℝ := min (δ / 3) ((ε' / (4 * (M + 1))) * ‖x - u‖)
  have htol : 0 < tol := by positivity
  obtain ⟨p, hpC, hxp⟩ := (Metric.infDist_lt_iff hC_ne).mp (lt_add_of_pos_right _ htol)
  have hinf_le : Metric.infDist x C ≤ ‖x - u‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem huC
  have hpu_dist : dist p u < δ := by
    calc
      dist p u ≤ dist p x + dist x u := dist_triangle p x u
      _ = dist x p + dist x u := by rw [dist_comm p x]
      _ < (Metric.infDist x C + tol) + (δ / 3) := add_lt_add hxp hx
      _ ≤ (dist x u + δ / 3) + δ / 3 := by
        linarith [show Metric.infDist x C ≤ dist x u from Metric.infDist_le_dist_of_mem huC,
          show tol ≤ δ / 3 from min_le_left _ _]
      _ < δ / 3 + δ / 3 + δ / 3 := by linarith [show dist x u < δ / 3 from hx]
      _ = δ := by ring
  have hν_p : ν (p - u) ≤ (ε' / 4) * ‖p - u‖ := by
    by_cases hpu : p = u
    · subst hpu; simp
    exact hδ_spec hpC hpu_dist
  have hxp_le : dist x p ≤ (5 / 4 : ℝ) * ‖x - u‖ := by
    have hquot : ε' / (4 * (M + 1)) ≤ 1 / 4 := by
      have hε'1 : ε' ≤ 1 := min_le_right _ _
      have hM1 : 1 ≤ M + 1 := by linarith
      calc
        ε' / (4 * (M + 1)) ≤ 1 / (4 * (M + 1)) :=
          div_le_div_of_nonneg_right hε'1 (by positivity)
        _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
    calc
      dist x p ≤ Metric.infDist x C + tol := hxp.le
      _ ≤ ‖x - u‖ + (ε' / (4 * (M + 1))) * ‖x - u‖ := add_le_add hinf_le (min_le_right _ _)
      _ ≤ ‖x - u‖ + (1 / 4 : ℝ) * ‖x - u‖ := by gcongr
      _ = (5 / 4 : ℝ) * ‖x - u‖ := by ring
  have hpu_norm : ‖p - u‖ ≤ (9 / 4 : ℝ) * ‖x - u‖ := by
    calc
      ‖p - u‖ = ‖(p - x) + (x - u)‖ := by abel_nf
      _ ≤ ‖p - x‖ + ‖x - u‖ := norm_add_le _ _
      _ = dist x p + ‖x - u‖ := by rw [dist_comm x p, dist_eq_norm]
      _ ≤ (5 / 4 : ℝ) * ‖x - u‖ + ‖x - u‖ := by gcongr
      _ = (9 / 4 : ℝ) * ‖x - u‖ := by ring
  have hν_xp : ν (x - p) ≤ M * dist x p := by
    calc
      ν (x - p) ≤ ‖ν (x - p)‖ := Real.le_norm_self _
      _ ≤ ‖ν‖ * ‖x - p‖ := ν.le_opNorm _
      _ ≤ M * dist x p := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  have hM_xp : M * dist x p ≤ M * Metric.infDist x C + (ε' / 4) * ‖x - u‖ := by
    have hM_div_le : M * ((ε' / (4 * (M + 1))) * ‖x - u‖) ≤ (ε' / 4) * ‖x - u‖ := by
      have hM_div : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hM1 : M + 1 ≠ 0 := by linarith
      calc
        M * ((ε' / (4 * (M + 1))) * ‖x - u‖) = (M / (M + 1)) * ((ε' / 4) * ‖x - u‖) := by
          field_simp [hM1]
        _ ≤ 1 * ((ε' / 4) * ‖x - u‖) :=
          mul_le_mul_of_nonneg_right hM_div (by positivity)
        _ = (ε' / 4) * ‖x - u‖ := one_mul _
    calc
      M * dist x p ≤ M * (Metric.infDist x C + tol) := mul_le_mul_of_nonneg_left hxp.le hM0
      _ = M * Metric.infDist x C + M * tol := by ring
      _ ≤ M * Metric.infDist x C + M * ((ε' / (4 * (M + 1))) * ‖x - u‖) := by
        have htol_r : tol ≤ (ε' / (4 * (M + 1))) * ‖x - u‖ := min_le_right _ _
        gcongr
      _ ≤ M * Metric.infDist x C + (ε' / 4) * ‖x - u‖ := by gcongr
  have hdecomp : ν (x - u) = ν (x - p) + ν (p - u) := by
    rw [← map_add]
    congr 1
    abel
  have htot : ν (x - u) ≤ M * Metric.infDist x C + ε' * ‖x - u‖ := by
    rw [hdecomp]
    calc
      ν (x - p) + ν (p - u) ≤ (M * Metric.infDist x C + (ε' / 4) * ‖x - u‖) +
          (ε' / 4) * ‖p - u‖ := add_le_add (hν_xp.trans hM_xp) hν_p
      _ ≤ (M * Metric.infDist x C + (ε' / 4) * ‖x - u‖) +
          (ε' / 4) * ((9 / 4 : ℝ) * ‖x - u‖) := by gcongr
      _ ≤ M * Metric.infDist x C + ε' * ‖x - u‖ := by
        nlinarith [hε'.le, hxu_pos.le]
  have hε_le : ε' * ‖x - u‖ ≤ ε * ‖x - u‖ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  linarith

private lemma hasFDerivAt_norm_sub_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y p : H) (hp : p ≠ y) :
    HasFDerivAt (fun z ↦ ‖y - z‖) (- (‖y - p‖⁻¹ • innerSL ℝ (y - p))) p := by
  have hsub : HasFDerivAt (fun z ↦ y - z) (0 - ContinuousLinearMap.id ℝ H) p :=
    (hasFDerivAt_const y p).sub (hasFDerivAt_id p)
  have hsub' : HasFDerivAt (fun z ↦ y - z) (-ContinuousLinearMap.id ℝ H) p := by
    simpa only [zero_sub] using hsub
  have hsq : HasFDerivAt (fun z ↦ ‖y - z‖ ^ 2)
      ((2 • innerSL ℝ (y - p)).comp (-ContinuousLinearMap.id ℝ H)) p :=
    (hasStrictFDerivAt_norm_sq (y - p)).hasFDerivAt.comp p hsub'
  have hne : ‖y - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.symm))
  have hsqrt := (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt p hsq
  have hfn : ((fun x ↦ √x) ∘ fun z ↦ ‖y - z‖ ^ 2) = fun z ↦ ‖y - z‖ := by
    ext z; exact Real.sqrt_sq (norm_nonneg _)
  have hd : (1 / (2 * √(‖y - p‖ ^ 2))) •
      ((2 • innerSL ℝ (y - p)).comp (-ContinuousLinearMap.id ℝ H)) =
      -(‖y - p‖⁻¹ • innerSL ℝ (y - p)) := by
    ext v
    have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
    simp only [neg_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, map_neg, Real.sqrt_sq (norm_nonneg _),
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hpos.ne']
  rw [hfn, hd] at hsqrt
  exact hsqrt

private lemma hasFDerivAt_add_frechetSubdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : StrongDual ℝ E} {φ : E → EReal} {x : E}
    (hg : HasFDerivAt g g' x) (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hmin : 0 ∈ frechetSubdiff (fun z ↦ (g z : EReal) + φ z) x) :
    -g' ∈ frechetSubdiff φ x := by
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  have hg_o : (fun z ↦ g z - g x - g' (z - x)) =o[𝓝 x] (fun z ↦ z - x) :=
    hasFDerivAt_iff_isLittleO.mp hg
  have h1 := hg_o.bound (by positivity : 0 < ε / 2)
  have h2 := hmin.2.2 (ε / 2) (by positivity)
  filter_upwards [h1, h2] with z hz1 hz2
  have hle_g : g z - g x - g' (z - x) ≤ (ε / 2) * ‖z - x‖ := by
    have := Real.le_norm_self (g z - g x - g' (z - x))
    exact (this.trans (by simpa [Real.norm_eq_abs] using hz1)).trans (le_refl _)
  cases hφx : φ x using EReal.rec with
  | bot => exact absurd hφx hbot
  | top => exact absurd hφx htop
  | coe rx =>
    cases hφz : φ z using EReal.rec with
    | top => simp only [le_top]
    | bot =>
      exfalso
      rw [hφz] at hz2
      simp only [EReal.add_bot] at hz2
      exact not_le_of_gt (EReal.bot_lt_coe _) hz2
    | coe rz =>
      rw [hφx, hφz] at hz2
      simp only [← EReal.coe_add, EReal.toReal_coe, zero_apply, add_zero,
        EReal.coe_le_coe_iff] at hz2
      simp only [EReal.toReal_coe, neg_apply, EReal.coe_le_coe_iff]
      linarith

private lemma frechetSubdiff_infDist_approx_frechetNormalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hC : IsClosed C) (hC_ne : C.Nonempty) {M : ℝ} (hM : 0 < M)
    {y : H} {ξ : StrongDual ℝ H}
    (hξ : ξ ∈ frechetSubdiff (fun x ↦ ↑(M * Metric.infDist x C)) y) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ C, ∃ ν ∈ frechetNormalCone C p,
      ‖p - y‖ ≤ 2 * Metric.infDist y C ∧ ‖ξ - ν‖ < ε := by
  by_cases hyC : y ∈ C
  · refine ⟨y, hyC, ξ, ⟨hyC, fun δ hδ ↦ ?_⟩, ?_, by simp [hε]⟩
    · filter_upwards [nhdsWithin_le_nhds (hξ.2.2 δ hδ), self_mem_nhdsWithin] with z hz hzC
      have hy0 : Metric.infDist y C = 0 := Metric.infDist_zero_of_mem hyC
      have hz0 : Metric.infDist z C = 0 := Metric.infDist_zero_of_mem hzC
      rw [EReal.toReal_coe, hy0, hz0, mul_zero, zero_add, EReal.coe_le_coe_iff] at hz
      linarith
    · simp [Metric.infDist_zero_of_mem hyC]
  have hd_pos : 0 < Metric.infDist y C := (hC.notMem_iff_infDist_pos hC_ne).mp hyC
  let d : ℝ := Metric.infDist y C
  have hd : 0 < d := hd_pos
  have hLip : IsLocallyLipschitzWithAt M (fun x ↦ M * Metric.infDist x C) y := by
    refine ⟨hM.le, Set.univ, Filter.univ_mem, fun a _ b _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq, dist_eq_norm] using (Metric.lipschitz_infDist_pt C).dist_le_mul a b)
      hM.le
  have hξ_norm : ‖ξ‖ ≤ M := norm_le_of_mem_frechetSubdiff_isLocallyLipschitzWithAt hLip hξ
  let η : ℝ := min 1 (min (ε / 4) ((ε ^ 2) / (32 * (M + 1))))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.mp (hξ.2.2 η hη)
  let t : ℝ := min (1 / 2) (δ₁ / (4 * d))
  have ht_pos : 0 < t := by positivity
  let εbp : ℝ := min (η * t * d) (min (η * d / 88) (M * d / 2))
  have hεbp : 0 < εbp := by positivity
  obtain ⟨p₀, hp₀C, hp₀_dist⟩ :=
    (Metric.infDist_lt_iff hC_ne).mp
      (by change d < d + εbp / M; exact lt_add_of_pos_right d (div_pos hεbp hM))
  let φ : H → EReal := fun p ↦ ↑(M * ‖y - p‖) + Cᶜ.indicator (fun _ ↦ (⊤ : EReal)) p
  have hφ_lsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_coe_add_indicator_compl hC
      ((continuous_const.mul (continuous_const.sub continuous_id).norm).continuousOn)
  have hφ_bot : ∀ p, φ p ≠ ⊥ := fun p ↦ by
    by_cases hp : p ∈ C
    · dsimp [φ]
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero]
      exact EReal.coe_ne_bot _
    · dsimp [φ]
      rw [Set.indicator_of_mem (Set.mem_compl hp), ← EReal.coe_mul,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp
  have hφ_p₀ : φ p₀ ≠ ⊤ := by
    dsimp [φ]
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp₀C), add_zero]
    exact EReal.coe_ne_top _
  have hφ_inf : ∀ p, ↑(M * d) ≤ φ p := by
    intro p
    by_cases hp : p ∈ C
    · simp only [φ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero,
        EReal.coe_le_coe_iff]
      refine mul_le_mul_of_nonneg_left ?_ hM.le
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hp
    · dsimp [φ]
      rw [Set.indicator_of_mem (Set.mem_compl hp)]
      have hne : (M : EReal) * (‖y - p‖ : EReal) ≠ ⊥ := by simp [EReal.mul_eq_bot]
      rw [EReal.add_top_of_ne_bot hne]
      exact le_top
  have hφ_approx : ∀ p, ↑((φ p₀).toReal) - ↑εbp ≤ φ p := by
    intro p
    have hp₀_val : (φ p₀).toReal = M * ‖y - p₀‖ := by
      dsimp [φ]
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp₀C), add_zero, ← EReal.coe_mul,
        EReal.toReal_coe]
    have h1 : (φ p₀).toReal - εbp ≤ M * d := by
      rw [hp₀_val]
      have hdist_p₀ : ‖y - p₀‖ < d + εbp / M := by simpa [dist_eq_norm] using hp₀_dist
      have : M * ‖y - p₀‖ < M * d + εbp := by
        calc
          M * ‖y - p₀‖ < M * (d + εbp / M) := mul_lt_mul_of_pos_left hdist_p₀ hM
          _ = M * d + εbp := by field_simp [hM.ne']
      linarith
    have h2 : (↑((φ p₀).toReal) - ↑εbp : EReal) ≤ ↑(M * d) := by
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact h1
    exact h2.trans (hφ_inf p)
  obtain ⟨p, Δ, Δ', _, hp_bot, hp_top, hp_le, hΔ, hΔ'_norm, _, hmin⟩ :=
    borwein_preiss_smooth_variational hεbp (by positivity : 0 < d / 4)
      hφ_lsc hφ_bot hφ_p₀ ⟨M * d, hφ_inf⟩ hφ_approx
  have hpC : p ∈ C := by
    by_contra hpnot
    apply hp_top
    dsimp [φ]
    rw [Set.indicator_of_mem (Set.mem_compl hpnot), ← EReal.coe_mul,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hpy_ne : p ≠ y := fun h ↦ hyC (h ▸ hpC)
  have hp_norm_ge : d ≤ ‖y - p‖ := by
    simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem hpC
  have hp_norm_lt : M * ‖y - p‖ < M * d + εbp := by
    have hle' : M * ‖y - p‖ ≤ M * ‖y - p₀‖ := by
      simp only [φ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpC),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp₀C), add_zero,
        EReal.coe_le_coe_iff] at hp_le
      exact hp_le
    have hdist_p₀ : ‖y - p₀‖ < d + εbp / M := by simpa [dist_eq_norm] using hp₀_dist
    have : M * ‖y - p₀‖ < M * d + εbp := by
      calc
        M * ‖y - p₀‖ < M * (d + εbp / M) := mul_lt_mul_of_pos_left hdist_p₀ hM
        _ = M * d + εbp := by field_simp [hM.ne']
    linarith
  have hp_sub_le : ‖p - y‖ ≤ 2 * d := by
    rw [norm_sub_rev]
    have hbp_half : εbp ≤ M * d / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have : M * ‖y - p‖ < M * (2 * d) := by linarith
    exact (lt_of_mul_lt_mul_left this hM.le).le
  have hp_zero_min : 0 ∈ frechetSubdiff
      (fun z ↦ ↑(M * ‖y - z‖ + Δ z) + Cᶜ.indicator (fun _ ↦ (⊤ : EReal)) z) p := by
    refine zero_mem_frechetSubdiff_of_isLocalMin ?_ ?_ (IsMinOn.isLocalMin ?_ Filter.univ_mem)
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpC), add_zero]
      exact EReal.coe_ne_bot _
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpC), add_zero]
      exact EReal.coe_ne_top _
    · intro z _
      simpa [φ, EReal.coe_add, add_right_comm] using hmin z
  let u : StrongDual ℝ H := (M * ‖y - p‖⁻¹) • innerSL ℝ (y - p)
  have hg : HasFDerivAt (fun z ↦ M * ‖y - z‖ + Δ z) (-u + Δ') p := by
    have h1 := ((hasFDerivAt_norm_sub_right y p hpy_ne).const_mul M).add hΔ
    convert h1 using 1
    ext v
    simp [u, smul_smul, neg_apply, smul_apply]
  have hsub_normal : -(-u + Δ') ∈ frechetSubdiff (Cᶜ.indicator fun _ ↦ (⊤ : EReal)) p :=
    hasFDerivAt_add_frechetSubdiff hg
      (by simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpC)])
      (by simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpC)])
      hp_zero_min
  let ν : StrongDual ℝ H := u - Δ'
  have hν_eq : ν = -(-u + Δ') := by ext v; simp [ν]; ring
  have hν_cone : ν ∈ frechetNormalCone C p :=
    mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone.mp (hν_eq ▸ hsub_normal)
  have hΔ'_le : ‖Δ'‖ ≤ η / 2 := by
    have hεbp_le : εbp ≤ η * d / 88 := (min_le_right _ _).trans (min_le_left _ _)
    calc
      ‖Δ'‖ ≤ 11 * εbp / (d / 4) := hΔ'_norm
      _ = 44 * εbp / d := by ring
      _ ≤ 44 * (η * d / 88) / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hεbp_le (by positivity)) hd_pos.le
      _ = η / 2 := by field_simp [hd.ne']; ring
  let xt : H := y + t • (p - y)
  have hxt_ball : dist xt y < δ₁ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_d : t ≤ δ₁ / (4 * d) := min_le_right _ _
    calc
      t * ‖p - y‖ ≤ (δ₁ / (4 * d)) * (2 * d) :=
        mul_le_mul ht_d hp_sub_le (norm_nonneg _) (by positivity)
      _ = δ₁ / 2 := by field_simp [hd.ne']; ring
      _ < δ₁ := by linarith
  have hξ_xt := hδ₁_spec hxt_ball
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hξ_xt
  have hxt_inf : Metric.infDist xt C ≤ (1 - t) * ‖y - p‖ := by
    have hdist_xt_p : dist xt p = (1 - t) * ‖y - p‖ := by
      have hsub : xt - p = (1 - t) • (y - p) := by
        dsimp [xt]
        simp only [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by
        have ht_half : t ≤ 1 / 2 := min_le_left _ _
        linarith)]
    exact (Metric.infDist_le_dist_of_mem hpC).trans hdist_xt_p.le
  have h_gap : M * ‖y - p‖ - M * d ≤ η * t * ‖y - p‖ := by
    have h1 : εbp ≤ η * t * d := min_le_left _ _
    have h2 : M * ‖y - p‖ - M * d < εbp := by linarith
    have h3 : η * t * d ≤ η * t * ‖y - p‖ :=
      mul_le_mul_of_nonneg_left hp_norm_ge (by positivity)
    linarith
  have hξ_yp : (M - 2 * η) * ‖y - p‖ ≤ ξ (y - p) := by
    have hsub : xt - y = t • (p - y) := add_sub_cancel_left y _
    rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, smul_eq_mul] at hξ_xt
    have hineq : M * d + t * ξ (p - y) - η * (t * ‖p - y‖) ≤ M * ((1 - t) * ‖y - p‖) :=
      hξ_xt.trans (mul_le_mul_of_nonneg_left hxt_inf hM.le)
    have hp_rev : ‖p - y‖ = ‖y - p‖ := norm_sub_rev p y
    have hneg : ξ (p - y) = - ξ (y - p) := by rw [← neg_sub y p, map_neg]
    rw [hp_rev, hneg] at hineq
    have hmul : t * ξ (y - p) ≥ t * ((M - 2 * η) * ‖y - p‖) := by linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  have hyp_pos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpy_ne.symm)
  let z₁ : H := (InnerProductSpace.toDual ℝ H).symm ξ
  let z₂ : H := (M * ‖y - p‖⁻¹) • (y - p)
  have hz₁_norm : ‖z₁‖ = ‖ξ‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map ξ
  have hz₂_norm : ‖z₂‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hyp_pos.ne',
      mul_one]
  have hz_inner : inner ℝ z₁ z₂ ≥ M * (M - 2 * η) := by
    have htoDual : (InnerProductSpace.toDual ℝ H) z₁ = ξ :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ
    have h_eq : inner ℝ z₁ z₂ = ξ z₂ := by
      change (InnerProductSpace.toDual ℝ H z₁) z₂ = ξ z₂
      rw [htoDual]
    rw [h_eq]
    simp only [z₂, map_smul, smul_eq_mul]
    have hdiv : (M - 2 * η) ≤ ‖y - p‖⁻¹ * ξ (y - p) := by
      rw [inv_mul_eq_div, le_div_iff₀ hyp_pos]
      exact hξ_yp
    calc
      M * (M - 2 * η) ≤ M * (‖y - p‖⁻¹ * ξ (y - p)) :=
        mul_le_mul_of_nonneg_left hdiv hM.le
      _ = M * ‖y - p‖⁻¹ * ξ (y - p) := by ring
  have hzu_sq : ‖z₁ - z₂‖ ^ 2 ≤ 6 * M * η + η ^ 2 := by
    rw [norm_sub_sq_real]
    have h1 : ‖z₁‖ ^ 2 ≤ (M + η) ^ 2 := by
      have hξM : ‖ξ‖ ≤ M + η := hξ_norm.trans (by linarith)
      rw [hz₁_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) hξM 2
    have h2 : ‖z₂‖ ^ 2 = M ^ 2 := by rw [hz₂_norm]
    nlinarith
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_eps : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_sq : η ≤ ε ^ 2 / (32 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hzu_lt : ‖z₁ - z₂‖ < ε / 2 := by
    have hsq_lt : ‖z₁ - z₂‖ ^ 2 < (ε / 2) ^ 2 := by
      have h1 : 6 * M * η + η ^ 2 ≤ (6 * M + 1) * η := by nlinarith
      have h2 : (6 * M + 1) * η ≤ (6 * M + 1) * (ε ^ 2 / (32 * (M + 1))) :=
        mul_le_mul_of_nonneg_left hη_sq (by positivity)
      have h3 : (6 * M + 1) * (ε ^ 2 / (32 * (M + 1))) < (ε / 2) ^ 2 := by
        have hpos1 : 0 < 32 * (M + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos1]
        nlinarith [sq_pos_of_pos hε, hM]
      exact hzu_sq.trans_lt (h1.trans_lt (h2.trans_lt h3))
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hξu_norm : ‖ξ - u‖ = ‖z₁ - z₂‖ := by
    have hu_eq : u = InnerProductSpace.toDual ℝ H z₂ := by
      ext v
      simp [u, z₂, InnerProductSpace.toDual_apply_apply]
    rw [hu_eq, ← (InnerProductSpace.toDual ℝ H).symm.norm_map]
    simp [z₁]
  refine ⟨p, hpC, ν, hν_cone, hp_sub_le, ?_⟩
  have hξu_lt : ‖ξ - u‖ < ε / 2 := hξu_norm.symm ▸ hzu_lt
  calc
    ‖ξ - ν‖ = ‖(ξ - u) + Δ'‖ := by congr 1; simp [ν]; abel
    _ ≤ ‖ξ - u‖ + ‖Δ'‖ := norm_add_le _ _
    _ < ε / 2 + η / 2 := add_lt_add_of_lt_of_le hξu_lt hΔ'_le
    _ ≤ ε / 2 + ε / 8 := by linarith
    _ < ε := by linarith

/-- Weak-star limiting normal cone intersection rule on a separable Hilbert space under a
local metric error bound ([mordukhovich2006]): if `C₁, C₂` are closed, `x₀ ∈ C₁ ∩ C₂`, and
`d(x, C₁ ∩ C₂) ≤ κ (d(x, C₁) + d(x, C₂))` near `x₀`, then
`N(C₁ ∩ C₂; x₀) ⊆ N(C₁; x₀) + N(C₂; x₀)`. -/
@[main_result, cite mordukhovich2006
  "Theorem 3.4, Hilbert weak-star normal intersection rule under metric error bound"]
theorem weakStarLimitingNormalCone_inter_subset_of_errorBound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {C₁ C₂ : Set H} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    {x₀ : H} (hx₀ : x₀ ∈ C₁ ∩ C₂)
    (hEB : ∃ r > 0, ∃ κ > 0, ∀ x ∈ Metric.ball x₀ r,
      Metric.infDist x (C₁ ∩ C₂) ≤ κ * (Metric.infDist x C₁ + Metric.infDist x C₂)) :
    weakStarLimitingNormalCone (C₁ ∩ C₂) x₀ ⊆
      weakStarLimitingNormalCone C₁ x₀ + weakStarLimitingNormalCone C₂ x₀ := by
  rintro ζ ⟨u, η, hη, hu, hlim⟩
  obtain ⟨r, hr, κ, hκ, hEB_bound⟩ := hEB
  obtain ⟨C, hC_nonneg, hC⟩ := opNorm_le_of_tendsto_apply hlim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu (r / 2) (by positivity)
  let u' : ℕ → H := fun n ↦ u (n + N₀)
  let η' : ℕ → StrongDual ℝ H := fun n ↦ η (n + N₀)
  have hu'_ball : ∀ n, u' n ∈ Metric.ball x₀ (r / 2) :=
    fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hu'_lim : Tendsto u' atTop (𝓝 x₀) := hu.comp (tendsto_add_atTop_nat N₀)
  have hη'_lim : ∀ v, Tendsto (fun n ↦ η' n v) atTop (𝓝 (ζ v)) :=
    fun v ↦ (hlim v).comp (tendsto_add_atTop_nat N₀)
  let M : ℝ := κ * (C + 1)
  have hM : 0 < M := by positivity
  have hsum_fre : ∀ n, η' n ∈ frechetSubdiff
      (fun x ↦ ↑(M * Metric.infDist x C₁) + ↑(M * Metric.infDist x C₂)) (u' n) := by
    intro n
    have hη_n : η' n ∈ frechetSubdiff (fun x ↦ ↑((C + 1) * Metric.infDist x (C₁ ∩ C₂))) (u' n) :=
      frechetNormalCone_subset_frechetSubdiff_infDist ((hC (n + N₀)).trans (by linarith))
        (hη (n + N₀))
    have hu_inter : u' n ∈ C₁ ∩ C₂ := (hη (n + N₀)).1
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    have hball_nhds : Metric.ball x₀ r ∈ 𝓝 (u' n) :=
      Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) (hu'_ball n))
    filter_upwards [hη_n.2.2 ε hε, hball_nhds] with x hx hxr
    have hu1 : Metric.infDist (u' n) C₁ = 0 := Metric.infDist_zero_of_mem hu_inter.1
    have hu2 : Metric.infDist (u' n) C₂ = 0 := Metric.infDist_zero_of_mem hu_inter.2
    have hu12 : Metric.infDist (u' n) (C₁ ∩ C₂) = 0 := Metric.infDist_zero_of_mem hu_inter
    rw [← EReal.coe_add, EReal.toReal_coe, ← EReal.coe_add, hu1, hu2, mul_zero, add_zero,
      zero_add, EReal.coe_le_coe_iff]
    rw [EReal.toReal_coe, hu12, mul_zero, zero_add, EReal.coe_le_coe_iff] at hx
    have h_eb := hEB_bound x hxr
    have h_scale : (C + 1) * Metric.infDist x (C₁ ∩ C₂) ≤
        M * Metric.infDist x C₁ + M * Metric.infDist x C₂ := by
      calc
        (C + 1) * Metric.infDist x (C₁ ∩ C₂)
            ≤ (C + 1) * (κ * (Metric.infDist x C₁ + Metric.infDist x C₂)) :=
          mul_le_mul_of_nonneg_left h_eb (by positivity)
        _ = M * Metric.infDist x C₁ + M * Metric.infDist x C₂ := by simp [M]; ring
    exact hx.trans h_scale
  have h1_lip_at : ∀ y : H, IsLocallyLipschitzWithAt M (fun x ↦ M * Metric.infDist x C₁) y :=
    fun y ↦ by
      refine ⟨hM.le, Set.univ, Filter.univ_mem, fun a _ b _ ↦ ?_⟩
      rw [← mul_sub, abs_mul, abs_of_pos hM]
      exact mul_le_mul_of_nonneg_left
        (by
          simpa [Real.dist_eq, dist_eq_norm] using (Metric.lipschitz_infDist_pt C₁).dist_le_mul a b)
        hM.le
  have h2_lip_at : ∀ y : H, IsLocallyLipschitzWithAt M (fun x ↦ M * Metric.infDist x C₂) y :=
    fun y ↦ by
      refine ⟨hM.le, Set.univ, Filter.univ_mem, fun a _ b _ ↦ ?_⟩
      rw [← mul_sub, abs_mul, abs_of_pos hM]
      exact mul_le_mul_of_nonneg_left
        (by
          simpa [Real.dist_eq, dist_eq_norm] using (Metric.lipschitz_infDist_pt C₂).dist_le_mul a b)
        hM.le
  have h1_lip : ∀ y : H, IsLocallyLipschitzAt (fun x ↦ M * Metric.infDist x C₁) y :=
    fun y ↦ ⟨M, h1_lip_at y⟩
  have h2_lip : ∀ y : H, IsLocallyLipschitzAt (fun x ↦ M * Metric.infDist x C₂) y := fun y ↦ by
    refine ⟨M, hM.le, Set.univ, Filter.univ_mem, fun a _ b _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq, dist_eq_norm] using (Metric.lipschitz_infDist_pt C₂).dist_le_mul a b)
      hM.le
  have h2_lsc : LowerSemicontinuous (fun x ↦ (↑(M * Metric.infDist x C₂) : EReal)) :=
    (EReal.continuous_coe_iff.mpr
      (continuous_const.mul (Metric.continuous_infDist_pt C₂))).lowerSemicontinuous
  have h2_bot : ∀ y : H, (↑(M * Metric.infDist y C₂) : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hfuzzy : ∀ n, ∃ y₁ y₂,
      ∃ ξ₁ ∈ frechetSubdiff (fun x ↦ ↑(M * Metric.infDist x C₁)) y₁,
      ∃ ξ₂ ∈ frechetSubdiff (fun x ↦ ↑(M * Metric.infDist x C₂)) y₂,
        ‖y₁ - u' n‖ < 1 / (2 * (n + 1 : ℝ)) ∧
        ‖y₂ - u' n‖ < 1 / (2 * (n + 1 : ℝ)) ∧
        ‖η' n - (ξ₁ + ξ₂)‖ < 1 / (2 * (n + 1 : ℝ)) := by
    intro n
    obtain ⟨y₁, y₂, ξ₁, hξ₁, ξ₂, hξ₂, hy₁, hy₂, _, _, hdiff⟩ :=
      frechetSubdiff_fuzzy_sum_hilbert (h1_lip (u' n)) h2_lsc h2_bot (hsum_fre n)
        (1 / (2 * (n + 1 : ℝ))) (by positivity)
    exact ⟨y₁, y₂, ξ₁, hξ₁, ξ₂, hξ₂, hy₁, hy₂, hdiff⟩
  choose y₁ y₂ ξ₁ hξ₁ ξ₂ hξ₂ hy₁ hy₂ hdiff using hfuzzy
  have hC₁_ne : C₁.Nonempty := ⟨x₀, hx₀.1⟩
  have hC₂_ne : C₂.Nonempty := ⟨x₀, hx₀.2⟩
  have happrox₁ : ∀ n, ∃ p₁ ∈ C₁, ∃ ν₁ ∈ frechetNormalCone C₁ p₁,
      ‖p₁ - y₁ n‖ ≤ 2 * Metric.infDist (y₁ n) C₁ ∧ ‖ξ₁ n - ν₁‖ < 1 / (4 * (n + 1 : ℝ)) :=
    fun n ↦ frechetSubdiff_infDist_approx_frechetNormalCone hC₁ hC₁_ne hM (hξ₁ n) (by positivity)
  have happrox₂ : ∀ n, ∃ p₂ ∈ C₂, ∃ ν₂ ∈ frechetNormalCone C₂ p₂,
      ‖p₂ - y₂ n‖ ≤ 2 * Metric.infDist (y₂ n) C₂ ∧ ‖ξ₂ n - ν₂‖ < 1 / (4 * (n + 1 : ℝ)) :=
    fun n ↦ frechetSubdiff_infDist_approx_frechetNormalCone hC₂ hC₂_ne hM (hξ₂ n) (by positivity)
  choose p₁ _ ν₁ hν₁ hp₁_dist hν₁_err using happrox₁
  choose p₂ _ ν₂ hν₂ hp₂_dist hν₂_err using happrox₂
  have hξ₁_bdd : ∀ n, ‖ξ₁ n‖ ≤ M := fun n ↦
    norm_le_of_mem_frechetSubdiff_isLocallyLipschitzWithAt (h1_lip_at (y₁ n)) (hξ₁ n)
  have hξ₂_bdd : ∀ n, ‖ξ₂ n‖ ≤ M := fun n ↦
    norm_le_of_mem_frechetSubdiff_isLocallyLipschitzWithAt (h2_lip_at (y₂ n)) (hξ₂ n)
  have hν₁_bdd : ∀ n, ‖ν₁ n‖ ≤ M + 1 := fun n ↦ by
    have herr : ‖ξ₁ n - ν₁ n‖ ≤ 1 := (hν₁_err n).le.trans (by
      have hle : (1 : ℝ) ≤ 4 * (n + 1 : ℝ) := by
        have : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
        linarith
      exact div_le_one_of_le₀ hle (by positivity))
    calc
      ‖ν₁ n‖ = ‖ξ₁ n - (ξ₁ n - ν₁ n)‖ := by abel_nf
      _ ≤ ‖ξ₁ n‖ + ‖ξ₁ n - ν₁ n‖ := norm_sub_le _ _
      _ ≤ M + 1 := add_le_add (hξ₁_bdd n) herr
  have hν₂_bdd : ∀ n, ‖ν₂ n‖ ≤ M + 1 := fun n ↦ by
    have herr : ‖ξ₂ n - ν₂ n‖ ≤ 1 := (hν₂_err n).le.trans (by
      have hle : (1 : ℝ) ≤ 4 * (n + 1 : ℝ) := by
        have : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
        linarith
      exact div_le_one_of_le₀ hle (by positivity))
    calc
      ‖ν₂ n‖ = ‖ξ₂ n - (ξ₂ n - ν₂ n)‖ := by abel_nf
      _ ≤ ‖ξ₂ n‖ + ‖ξ₂ n - ν₂ n‖ := norm_sub_le _ _
      _ ≤ M + 1 := add_le_add (hξ₂_bdd n) herr
  obtain ⟨ψ₁, ζ₁, hψ₁, _, hζ₁⟩ := exists_subseq_weakStar_tendsto_of_bdd hν₁_bdd
  obtain ⟨ψ₂, ζ₂, hψ₂, _, hζ₂⟩ :=
    exists_subseq_weakStar_tendsto_of_bdd (fun k ↦ hν₂_bdd (ψ₁ k))
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψ_tend : Tendsto ψ atTop atTop := (hψ₁.comp hψ₂).tendsto_atTop
  have hinv_half : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n + 1 : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (by simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div, mul_inv, mul_comm] using hinv.const_mul (1 / 2 : ℝ)
  have hy₁_lim : Tendsto y₁ atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun n ↦ y₁ n - u' n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hy₁ n).le) hinv_half
    simpa using hu'_lim.add h0
  have hy₂_lim : Tendsto y₂ atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun n ↦ y₂ n - u' n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hy₂ n).le) hinv_half
    simpa using hu'_lim.add h0
  have hp₁_lim : Tendsto (fun k ↦ p₁ (ψ k)) atTop (𝓝 x₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖p₁ (ψ k) - x₀‖ ≤ 3 * ‖y₁ (ψ k) - x₀‖ := fun k ↦ by
      have hinf : Metric.infDist (y₁ (ψ k)) C₁ ≤ ‖y₁ (ψ k) - x₀‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀.1
      calc
        ‖p₁ (ψ k) - x₀‖ = ‖(p₁ (ψ k) - y₁ (ψ k)) + (y₁ (ψ k) - x₀)‖ := by abel_nf
        _ ≤ ‖p₁ (ψ k) - y₁ (ψ k)‖ + ‖y₁ (ψ k) - x₀‖ := norm_add_le _ _
        _ ≤ 2 * Metric.infDist (y₁ (ψ k)) C₁ + ‖y₁ (ψ k) - x₀‖ := by
          have := hp₁_dist (ψ k); gcongr
        _ ≤ 3 * ‖y₁ (ψ k) - x₀‖ := by linarith
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using ((hy₁_lim.comp hψ_tend).sub (tendsto_const_nhds (x := x₀))).norm.const_mul 3
  have hp₂_lim : Tendsto (fun k ↦ p₂ (ψ k)) atTop (𝓝 x₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖p₂ (ψ k) - x₀‖ ≤ 3 * ‖y₂ (ψ k) - x₀‖ := fun k ↦ by
      have hinf : Metric.infDist (y₂ (ψ k)) C₂ ≤ ‖y₂ (ψ k) - x₀‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀.2
      calc
        ‖p₂ (ψ k) - x₀‖ = ‖(p₂ (ψ k) - y₂ (ψ k)) + (y₂ (ψ k) - x₀)‖ := by abel_nf
        _ ≤ ‖p₂ (ψ k) - y₂ (ψ k)‖ + ‖y₂ (ψ k) - x₀‖ := norm_add_le _ _
        _ ≤ 2 * Metric.infDist (y₂ (ψ k)) C₂ + ‖y₂ (ψ k) - x₀‖ := by
          have := hp₂_dist (ψ k); gcongr
        _ ≤ 3 * ‖y₂ (ψ k) - x₀‖ := by linarith
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using ((hy₂_lim.comp hψ_tend).sub (tendsto_const_nhds (x := x₀))).norm.const_mul 3
  have hζ₁_mem : ζ₁ ∈ weakStarLimitingNormalCone C₁ x₀ :=
    ⟨fun k ↦ p₁ (ψ k), fun k ↦ ν₁ (ψ k), fun k ↦ hν₁ (ψ k), hp₁_lim,
      fun v ↦ (hζ₁ v).comp hψ₂.tendsto_atTop⟩
  have hζ₂_mem : ζ₂ ∈ weakStarLimitingNormalCone C₂ x₀ :=
    ⟨fun k ↦ p₂ (ψ k), fun k ↦ ν₂ (ψ k), fun k ↦ hν₂ (ψ k), hp₂_lim, hζ₂⟩
  have hζ_eq : ζ = ζ₁ + ζ₂ := by
    refine strongDual_eq_of_approx_tendsto (a := fun k ↦ η' (ψ k))
      (b := fun k ↦ ν₁ (ψ k)) (c := fun k ↦ ν₂ (ψ k))
      (fun v ↦ (hη'_lim v).comp hψ_tend)
      (fun v ↦ (hζ₁ v).comp hψ₂.tendsto_atTop)
      hζ₂ ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (by simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hbound : ∀ k, ‖η' (ψ k) - (ν₁ (ψ k) + ν₂ (ψ k))‖ ≤ 1 / ((ψ k : ℝ) + 1) := by
      intro k
      calc
        ‖η' (ψ k) - (ν₁ (ψ k) + ν₂ (ψ k))‖
            = ‖(η' (ψ k) - (ξ₁ (ψ k) + ξ₂ (ψ k))) + (ξ₁ (ψ k) - ν₁ (ψ k)) +
                (ξ₂ (ψ k) - ν₂ (ψ k))‖ := by abel_nf
        _ ≤ ‖η' (ψ k) - (ξ₁ (ψ k) + ξ₂ (ψ k))‖ + ‖ξ₁ (ψ k) - ν₁ (ψ k)‖ +
              ‖ξ₂ (ψ k) - ν₂ (ψ k)‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ 1 / (2 * ((ψ k : ℝ) + 1)) + 1 / (4 * ((ψ k : ℝ) + 1)) +
              1 / (4 * ((ψ k : ℝ) + 1)) :=
          add_le_add (add_le_add (hdiff (ψ k)).le (hν₁_err (ψ k)).le) (hν₂_err (ψ k)).le
        _ = 1 / ((ψ k : ℝ) + 1) := by
          have hk : (0 : ℝ) < (ψ k : ℝ) + 1 := by positivity
          field_simp [hk.ne']
          ring
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hinv.comp hψ_tend)
  rw [hζ_eq]
  exact Set.add_mem_add hζ₁_mem hζ₂_mem

end NormalConeIntersection


end OptimizationDynamics.VariationalAnalysis
