/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
public import OptimizationDynamics.Dynamics.CyclicBlockCoordinate
public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
import OptimizationDynamics.Convergence.BlockCoordinate.CyclicBasic
import OptimizationDynamics.Convergence.BlockCoordinate.CyclicDescent
import OptimizationDynamics.Convergence.Descent.CompactKL
import OptimizationDynamics.Convergence.Descent.KLRate
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Constructed exact cyclic KL convergence and rates

Compact initial sublevels construct the actual path. Slice curvature and derivative
regularity derive its descent and new-gradient relative error before intrinsic KL is used.
-/

@[expose] public section

open Filter Set Topology
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

private lemma derivative_mem_limiting_coe {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {F : H → ℝ} {p : H} (hd : DifferentiableAt ℝ F p) :
    fderiv ℝ F p ∈ limitingSubdiff (fun z ↦ (F z : EReal)) p := by
  have hzero : (0 : H →L[ℝ] ℝ) ∈ frechetSubdiff (fun _ : H ↦ (0 : EReal)) p :=
    zero_mem_frechetSubdiff_of_isLocalMin
      (by simp) (by simp) (Eventually.of_forall fun _ ↦ le_rfl)
  have hreg : fderiv ℝ F p ∈
      frechetSubdiff (fun z ↦ (0 : EReal) + (F z : EReal)) p :=
    (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hd.hasFDerivAt).mpr
      (by simpa only [sub_self] using hzero)
  apply frechetSubdiff_subset_limitingSubdiff
  simpa only [zero_add] using hreg

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

private lemma cyclic_descent_bounds
    {F : (∀ i, E i) → ℝ} (hd : Differentiable ℝ F) (p₀ : ∀ i, E i)
    {μ L : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ (p : ∀ i, E i) (i : Fin (m + 1)),
      StrongConvexOn univ μ (fun u ↦ F (Function.update p i u)))
    (hL : 0 ≤ L)
    (hLip : ∀ p ∈ {z | F z ≤ F p₀}, ∀ q ∈ {z | F z ≤ F p₀},
      ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖)
    {x : ℕ → ∀ i, E i}
    (hx : IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun z ↦ (F z : EReal)) x)
    (hmem : ∀ n, F (x n) ≤ F p₀) :
    (∀ n, μ / 2 * dist (x n) (x (n + 1)) ^ 2 ≤ F (x n) - F (x (n + 1))) ∧
      ∀ n, ‖fderiv ℝ F (x (n + 1))‖ ≤
        ((m + 1 : ℝ) * (L + 1)) * dist (x n) (x (n + 1)) := by
  have hprefix : ∀ n r, r ≤ m + 1 →
      cyclicBlockPrefix (x n) (x (n + 1)) r ∈ {z | F z ≤ F p₀} := by
    intro n r hr
    exact (EReal.coe_le_coe_iff.mp (hx.prefix_bounds n hr).2).trans (hmem n)
  refine ⟨fun n ↦ cyclicBlockCoordinate_sufficient_decrease hμ.le hstrong hx n, fun n ↦ ?_⟩
  refine (cyclicBlockCoordinate_gradient_relative_error hd hL hLip hx hprefix n).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : L ≤ L + 1) (by positivity)) dist_nonneg

private lemma derivative_zero_of_finite_length
    {F : (∀ i, E i) → ℝ} {K : Set (∀ i, E i)} {L b : ℝ}
    (hLip : ∀ p ∈ K, ∀ q ∈ K, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖)
    {x : ℕ → ∀ i, E i} {z : ∀ i, E i}
    (hxK : ∀ n, x n ∈ K) (hzK : z ∈ K) (hx : Tendsto x atTop (𝓝 z))
    (hsum : Summable (fun n ↦ dist (x n) (x (n + 1))))
    (herr : ∀ n, ‖fderiv ℝ F (x (n + 1))‖ ≤ b * dist (x n) (x (n + 1))) :
    fderiv ℝ F z = 0 := by
  have htail : Tendsto (fun n ↦ fderiv ℝ F (x (n + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) herr
      (by simpa using hsum.tendsto_atTop_zero.const_mul b)
  have hzero : Tendsto (fun n ↦ fderiv ℝ F (x n)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp htail
  have hnorm : Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hx.sub_const z).norm
  have hdiff : Tendsto (fun n ↦ fderiv ℝ F (x n) - fderiv ℝ F z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hLip _ (hxK n) _ hzK)
      (by simpa using hnorm.const_mul L)
  have hlim : Tendsto (fun n ↦ fderiv ℝ F (x n)) atTop (𝓝 (fderiv ℝ F z)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const (fderiv ℝ F z)
  exact tendsto_nhds_unique hlim hzero

/-- **Constructed finite cyclic KL convergence.** One compact initial sublevel, uniform
strong slice curvature, and a derivative Lipschitz bound on that sublevel construct the
whole exact cyclic path, finite length, and an ordinary critical limit under local KL.
This differs from [attouch2013] by deriving the actual path, subgradients, decrease and
relative error from finite block minimization, without a supplied level or limit and
without finite-dimensionality, ambient completeness, or joint strong convexity. -/
@[main_result, cite attouch2013 "Exact cyclic KL convergence" (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed finite length and ordinary critical limit from compact initial sublevel")]
theorem cyclicBlockCoordinate_trajectory_tendsto_of_compact_sublevel
    {F : (∀ i, E i) → ℝ} (hd : Differentiable ℝ F) (p₀ : ∀ i, E i)
    (hK : IsCompact {z | F z ≤ F p₀}) {μ L : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ (p : ∀ i, E i) (i : Fin (m + 1)),
      StrongConvexOn univ μ (fun u ↦ F (Function.update p i u)))
    (hL : 0 ≤ L)
    (hLip : ∀ p ∈ {z | F z ≤ F p₀}, ∀ q ∈ {z | F z ≤ F p₀},
      ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖)
    (hkl : ∀ z, (0 : (∀ i, E i) →L[ℝ] ℝ) ∈
      limitingSubdiff (fun p ↦ (F p : EReal)) z →
        HasLocalSubdiffKLAt (fun p ↦ (F p : EReal)) z) :
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧
      IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun p ↦ (F p : EReal)) x ∧
      (∀ n, F (x n) ≤ F p₀) ∧ Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ {z | F z ≤ F p₀}, Tendsto x atTop (𝓝 z) ∧ fderiv ℝ F z = 0 ∧
        (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ limitingSubdiff (fun p ↦ (F p : EReal)) z ∧
        Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F z)) := by
  obtain ⟨x, hx, hseq, hmid⟩ := cyclicBlockCoordinate_trajectory_exists
    (X := fun _ ↦ univ) (Φ := fun p ↦ (F p : EReal)) p₀ (by simp)
    (continuous_coe_real_ereal.comp hd.continuous).lowerSemicontinuous (by simpa using hK)
  have hmem : ∀ n, F (x n) ≤ F p₀ := by
    intro n
    have hm := (hmid n 0 (Nat.zero_le (m + 1))).2
    simpa only [cyclicBlockPrefix_zero, EReal.coe_le_coe_iff] using hm
  obtain ⟨hdec, herr⟩ := cyclic_descent_bounds hd p₀ hμ hstrong hL hLip hseq hmem
  have ha : 0 < μ / 2 := by positivity
  have hb : 0 < (m + 1 : ℝ) * (L + 1) := by positivity
  obtain ⟨_, _, hsum, z, hz, hlim, hcrit⟩ :=
    subdiffKL_critical_convergence_of_compact_descent
      (φ := fun p ↦ (F p : EReal)) hK (Eventually.of_forall hmem) ha hb
      (fun n ↦ derivative_mem_limiting_coe (hd (x n)))
      (fun n ↦ by simpa only [EReal.toReal_coe] using hdec n) herr
      (fun p σ _ hσ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, by
        simpa only [EReal.toReal_coe, Function.comp_def] using
          (hd.continuous.tendsto p).comp hσ⟩) hkl
  have hzK := trajectoryLimitSet_subset (l := atTop) hK.isClosed
    (Eventually.of_forall hmem) hz
  refine ⟨x, hx, hseq, hmem, hsum, z, hzK, hlim,
    derivative_zero_of_finite_length hLip hmem hzK hlim hsum herr, hcrit, ?_⟩
  simpa only [Function.comp_def] using (hd.continuous.tendsto z).comp hlim


/-- **Constructed exact cyclic KL exponent rates.** Local power KL properties at critical
points give finite termination at zero, geometric objective and distance envelopes up to
one half, and their standard polynomial exponents above one half for the actual path.
This differs from [attouch2013] by constructing the exact finite-block path and its critical
limit, and deriving both descent and actual gradient relative error before applying the
shared exponent bounds. Joint strong convexity and ambient completeness are not assumed. -/
@[main_result, cite attouch2013 "Exact cyclic KL exponent rates" (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed finite, geometric, or polynomial objective and distance KL rates")]
theorem cyclicBlockCoordinate_trajectory_rate_trichotomy
    {F : (∀ i, E i) → ℝ} (hd : Differentiable ℝ F) (p₀ : ∀ i, E i)
    (hK : IsCompact {z | F z ≤ F p₀}) {μ L θ : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ (p : ∀ i, E i) (i : Fin (m + 1)),
      StrongConvexOn univ μ (fun u ↦ F (Function.update p i u)))
    (hL : 0 ≤ L)
    (hLip : ∀ p ∈ {z | F z ≤ F p₀}, ∀ q ∈ {z | F z ≤ F p₀},
      ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖)
    (hθ : θ ∈ Ico 0 1)
    (hpower : ∀ z, (0 : (∀ i, E i) →L[ℝ] ℝ) ∈
      limitingSubdiff (fun p ↦ (F p : EReal)) z →
      ∃ U ∈ 𝓝 z, ∃ η A, 0 < A ∧ SatisfiesSubdiffKLOn
        (fun p ↦ (F p : EReal)) U (F z) η (lojasiewiczProfile A θ)) :
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧
      IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun p ↦ (F p : EReal)) x ∧
      Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ {z | F z ≤ F p₀}, Tendsto x atTop (𝓝 z) ∧ fderiv ℝ F z = 0 ∧
        (θ = 0 → ∃ N, ∀ n, x (N + n) = z) ∧
        (θ ∈ Ioc 0 (1 / 2) →
          (∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N,
            ∀ n, F (x (N + n)) - F z ≤ K * q ^ n) ∧
          (∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N,
            ∀ n, dist (x (N + n)) z ≤ K * q ^ n)) ∧
        (θ ∈ Ioo (1 / 2) 1 →
          (∃ K > (0 : ℝ), ∃ N, ∀ n,
            F (x (N + n)) - F z ≤ K * ((n : ℝ) + 1) ^ (-(1 / (2 * θ - 1)))) ∧
          (∃ K > (0 : ℝ), ∃ N, ∀ n,
            dist (x (N + n)) z ≤ K * ((n : ℝ) + 1) ^ (-((1 - θ) / (2 * θ - 1))))) := by
  have hlocal : ∀ z, (0 : (∀ i, E i) →L[ℝ] ℝ) ∈
      limitingSubdiff (fun p ↦ (F p : EReal)) z →
      HasLocalSubdiffKLAt (fun p ↦ (F p : EReal)) z := by
    intro z hz
    obtain ⟨U, hU, η, A, _, hkl⟩ := hpower z hz
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, U, hU, η, lojasiewiczProfile A θ,
      by simpa only [EReal.toReal_coe] using hkl⟩
  obtain ⟨x, hx, hseq, hmem, hsum, z, hzK, hlim, hzero, hcrit, hcost⟩ :=
    cyclicBlockCoordinate_trajectory_tendsto_of_compact_sublevel
      hd p₀ hK hμ hstrong hL hLip hlocal
  obtain ⟨hdec, herr⟩ := cyclic_descent_bounds hd p₀ hμ hstrong hL hLip hseq hmem
  have ha : 0 < μ / 2 := by positivity
  have hb : 0 < (m + 1 : ℝ) * (L + 1) := by positivity
  obtain ⟨U, hU, η, A, hA, hKL⟩ := hpower z hcrit
  let G : ℕ → ℝ := fun n ↦ F (x n) - F z
  have hanti : Antitone (fun n ↦ F (x n)) := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  have hgap : ∀ n, 0 ≤ G n := fun n ↦ sub_nonneg.mpr (le_of_tendsto hcost
    ((eventually_ge_atTop n).mono fun _ hk ↦ hanti hk))
  have hGlim : Tendsto G atTop (𝓝 0) := by
    simpa only [sub_self] using hcost.sub_const (F z)
  have hdecG : ∀ n, μ / 2 * dist (x n) (x (n + 1)) ^ 2 ≤ G n - G (n + 1) := by
    intro n
    simpa only [G, sub_sub_sub_cancel_right] using hdec n
  have htail : ∀ᶠ n in atTop, G (n + 1) < η ∧
      (0 < G (n + 1) →
        1 ≤ deriv (lojasiewiczProfile A θ) (G (n + 1)) * ‖fderiv ℝ F (x (n + 1))‖) := by
    have hnear := (hlim.comp (tendsto_add_atTop_nat 1)).eventually hU
    have hval := (hcost.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_lt_nhds (lt_add_of_pos_right (F z) hKL.1.eta_pos))
    filter_upwards [hnear, hval] with n hn hv
    change F (x (n + 1)) < F z + η at hv
    refine ⟨by dsimp only [G]; linarith, fun hp ↦ ?_⟩
    have hlo : F z < F (x (n + 1)) := by dsimp only [G] at hp; linarith
    have hbound := hKL.2 (x (n + 1)) hn (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      ⟨by simpa only [EReal.toReal_coe] using hlo,
        by simpa only [EReal.toReal_coe] using hv⟩
      (fderiv ℝ F (x (n + 1))) (derivative_mem_limiting_coe (hd (x (n + 1))))
    simpa only [EReal.toReal_coe] using hbound
  have hobj := kurdykaLojasiewicz_objective_rate_trichotomy
    (slope := fun n ↦ ‖fderiv ℝ F (x n)‖) ha hb hA hθ hgap hGlim hdecG herr htail
  have hdist := kurdykaLojasiewicz_rate_trichotomy
    (slope := fun n ↦ ‖fderiv ℝ F (x n)‖) ha hb hA hθ hgap hGlim hdecG herr hlim htail
  exact ⟨x, hx, hseq, hsum, z, hzK, hlim, hzero, hdist.1,
    fun hreg ↦ ⟨hobj.2.1 hreg, hdist.2.1 hreg⟩,
    fun hreg ↦ ⟨hobj.2.2 hreg, hdist.2.2 hreg⟩⟩

end OptimizationDynamics
